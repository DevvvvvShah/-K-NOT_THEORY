"""Tests of attest.py (FORKS.md, section 5), the credit and conflict rules of transition, the runner
block of the campaign and the two new CLI commands."""
import json
import unittest
from dataclasses import replace

from tests.util import NOW, TempDirCase, make_campaign, make_part
from volunteer import attest, campaign as camp, cli, transition as tr
from volunteer.campaign import wu_parts
from volunteer.ledger import Ledger

FORK = "Alice/-K-NOT_THEORY"
RUN = "123456789"
ASSIGN = "ab" * 16
COMMIT = "c" * 40
MIN = "b" * 40
SRC = "d" * 40
BIN = "e" * 64


def campaign():
    return replace(make_campaign(M=6, wu_size=2),
                   runner={"source_commit": SRC, "min_commit": MIN, "max_jobs": 20, "assignment_wus": 3, "deadline_hours": 6})


def result_doc(c, wus=(0, 1), drop=(), **over):
    parts = [make_part(c, R).to_json() for w in wus for R in wu_parts(c, w) if R not in drop]
    doc = {"v": 1, "campaign": c.id, "assignment": ASSIGN, "fork": FORK, "run_id": RUN,
           "source_commit": SRC, "check42_sha256": BIN, "wus": list(wus), "parts": parts}
    doc.update(over)
    return doc


def to_bytes(doc):
    return json.dumps(doc, sort_keys=True).encode()


def att_for(data, **cert_over):
    """The shape of one entry of `gh attestation verify --format json`."""
    cert = {"sourceRepositoryURI": f"https://github.com/{FORK}",
            "buildConfigURI": f"https://github.com/{FORK}/.github/workflows/vol-run.yml@refs/heads/main",
            "buildSignerURI": f"https://github.com/{FORK}/.github/workflows/vol-run.yml@refs/heads/main",
            "runnerEnvironment": "github-hosted", "sourceRepositoryDigest": COMMIT,
            "githubWorkflowSHA": COMMIT,
            "runInvocationURI": f"https://github.com/{FORK}/actions/runs/{RUN}/attempts/1"}
    cert.update(cert_over)
    return [{"attestation": {"bundle": {"mediaType": "test-bundle", "n": 1}},
             "verificationResult": {"statement": {"subject": [{"name": "result.json",
                                                               "digest": {"sha256": attest.sha256_bytes(data)}}]},
                                    "signature": {"certificate": cert}}}]


class TestCollect(TempDirCase):
    def setUp(self):
        super().setUp()
        self.c = campaign()
        self.L = Ledger(self.tmp / "ledger", self.c.id)

    def run_collect(self, doc=None, status="behind", cert=None, data=None, min_status="ahead", **kw):
        data = data if data is not None else to_bytes(doc if doc is not None else result_doc(self.c))
        args = dict(result_bytes=data, attestation=att_for(data, **(cert or {})), fork=FORK, run_id=RUN,
                    assignment=ASSIGN, compare_status=status,
                    min_status=min_status, assigned_wus=[0, 1, 2])
        args.update(kw)
        return attest.collect(self.c, self.L, **args)

    def assertRefused(self, out, text=""):
        self.assertFalse(out.accepted, out)
        self.assertIn(text, out.reason)
        self.assertEqual(self.L.trusted(), {})
        self.assertEqual(self.L.credit(), [])

    def test_good_result_is_accepted(self):
        out = self.run_collect()
        self.assertTrue(out.accepted, out.reason)
        self.assertEqual(out.wus_accepted, [0, 1])
        tr_ = self.L.trusted()
        self.assertEqual(sorted(tr_), [0, 1, 2, 3])
        self.assertEqual(tr_[2], make_part(self.c, 2).canon())
        rec = self.L.trusted_records()[0]
        self.assertEqual(rec["provenance"]["how"], "attested")
        self.assertEqual(rec["provenance"]["fork"], FORK)
        self.assertEqual(rec["provenance"]["source_commit"], COMMIT)
        self.assertEqual(rec["provenance"]["check42_sha256"], BIN)
        att_sha = rec["provenance"]["attestation"]
        bundle_file = self.L.dir / "attestations" / att_sha[:2] / f"{att_sha}.json"
        self.assertTrue(bundle_file.exists())
        self.assertEqual([r["account"] for r in self.L.credit()], ["alice", "alice"])

    def test_identical_status_is_accepted(self):
        self.assertTrue(self.run_collect(status="identical").accepted)

    def test_wrong_workflow_path(self):
        bad = f"https://github.com/{FORK}/.github/workflows/other.yml@refs/heads/main"
        self.assertRefused(self.run_collect(cert={"buildConfigURI": bad, "buildSignerURI": bad}), "workflow")

    def test_self_hosted_runner(self):
        self.assertRefused(self.run_collect(cert={"runnerEnvironment": "self-hosted"}), "runner environment")

    def test_wrong_repository_in_certificate(self):
        self.assertRefused(self.run_collect(cert={"sourceRepositoryURI": "https://github.com/bob/x"}),
                           "source repository")

    def test_wrong_run_id_in_certificate(self):
        uri = f"https://github.com/{FORK}/actions/runs/999/attempts/1"
        self.assertRefused(self.run_collect(cert={"runInvocationURI": uri}), "run is")

    def assertStale(self, out, text=""):
        """A fork that is out of date is an error of kind "stale", not a refusal: it is not suspended."""
        self.assertFalse(out.accepted, out)
        self.assertTrue(out.error)
        self.assertEqual(out.kind, "stale")
        self.assertIn(text, out.reason)
        self.assertEqual(out.to_json()["kind"], "stale")
        self.assertEqual(self.L.trusted(), {})

    def test_commit_diverged(self):
        self.assertStale(self.run_collect(status="diverged"), "not an ancestor")

    def test_commit_ahead(self):
        self.assertStale(self.run_collect(status="ahead"), "not an ancestor")

    def test_commit_older_than_min_commit_is_stale(self):
        # compare min_commit...S says "behind" when S is an ancestor of min_commit, "diverged" on a side branch
        for st in ("behind", "diverged", "not-found"):
            self.assertStale(self.run_collect(min_status=st), "min_commit")

    def test_stale_does_not_hide_a_bad_attestation(self):
        out = self.run_collect(status="diverged", cert={"runnerEnvironment": "self-hosted"})
        self.assertRefused(out, "runner environment")
        self.assertEqual(out.kind, "")

    def test_work_units_not_assigned_are_refused(self):
        # the fork picks its own workflow inputs, so it can ask for work units it was never given
        self.assertRefused(self.run_collect(assigned_wus=[0]), "not given to this assignment")
        self.assertRefused(self.run_collect(assigned_wus=[]), "not given to this assignment")
        out = self.run_collect(assigned_wus=[1, 0, 2])      # a superset, in any order, is fine
        self.assertTrue(out.accepted, out.reason)

    def test_commit_equal_to_min_commit_is_accepted(self):
        self.assertTrue(self.run_collect(min_status="identical").accepted)

    def test_min_compare_call_failed_is_our_error(self):
        out = self.run_collect(min_status="error")
        self.assertTrue(out.error)
        self.assertEqual(self.L.trusted(), {})

    def test_compare_not_found_is_stale(self):
        self.assertStale(self.run_collect(status="not-found"), "not an ancestor")

    def test_compare_call_failed_is_our_error_not_a_refusal(self):
        for st in (None, "error"):
            out = self.run_collect(status=st)
            self.assertFalse(out.accepted)
            self.assertTrue(out.error)
            self.assertEqual(self.L.trusted(), {})

    def test_attestation_for_another_file(self):
        data = to_bytes(result_doc(self.c))
        other = att_for(b"other file")
        self.assertRefused(self.run_collect(data=data, attestation=other), "no verified attestation")

    def test_wrong_source_commit_in_file(self):
        self.assertRefused(self.run_collect(doc=result_doc(self.c, source_commit="f" * 40)), "pinned")

    def test_wrong_assignment_fork_run_campaign(self):
        self.assertRefused(self.run_collect(doc=result_doc(self.c, assignment="cd" * 16)), "assignment")
        self.assertRefused(self.run_collect(doc=result_doc(self.c, fork="eve/x")), "fork")
        self.assertRefused(self.run_collect(doc=result_doc(self.c, run_id="5")), "run_id")
        self.assertRefused(self.run_collect(doc=result_doc(self.c, campaign="OTHER")), "campaign")

    def test_part_outside_the_assignment(self):
        doc = result_doc(self.c, wus=(0,))
        doc["parts"].append(make_part(self.c, 4).to_json())
        self.assertRefused(self.run_collect(doc=doc), "not in the work units")

    def test_wrong_N_or_P(self):
        for field, value in (("N", 26), ("P", 1)):
            doc = result_doc(self.c)
            doc["parts"][0][field] = value
            self.assertRefused(self.run_collect(doc=doc), "campaign has")

    def test_bad_part_format(self):
        doc = result_doc(self.c)
        doc["parts"][1]["stdout"] = "enws\n"
        self.assertRefused(self.run_collect(doc=doc), "part 1")

    def test_part_with_nonzero_exit(self):
        doc = result_doc(self.c)
        doc["parts"][0]["exit"] = 1
        self.assertRefused(self.run_collect(doc=doc), "exit status")

    def test_duplicate_part(self):
        doc = result_doc(self.c)
        doc["parts"].append(doc["parts"][0])
        self.assertRefused(self.run_collect(doc=doc), "twice")

    def test_missing_part_leaves_wu_unfinished(self):
        out = self.run_collect(doc=result_doc(self.c, drop=(3,)))
        self.assertTrue(out.accepted)
        self.assertEqual(out.wus_accepted, [0])
        self.assertEqual(out.wus_unfinished, [1])
        self.assertEqual(sorted(self.L.trusted()), [0, 1])
        self.assertEqual([r["wu"] for r in self.L.credit()], [0])

    def test_not_json_and_bad_names(self):
        self.assertRefused(self.run_collect(data=b"{not json"), "not JSON")
        self.assertRefused(self.run_collect(fork="../x"), "bad fork")
        self.assertRefused(self.run_collect(assignment="zz"), "bad assignment")
        self.assertRefused(self.run_collect(run_id="1;rm"), "bad run id")

    def test_conflict_with_trusted_canon(self):
        self.L.append_trusted(1, make_part(self.c, 1, nodes=7).canon(), "audit-run")
        out = self.run_collect()
        self.assertTrue(out.accepted)
        self.assertEqual(out.wus_disputed, [0])
        self.assertEqual(out.wus_accepted, [1])
        self.assertEqual(self.L.trusted()[1], make_part(self.c, 1, nodes=7).canon())  # not overwritten
        self.assertNotIn(0, self.L.trusted())                                          # nothing of WU 0 written
        conflicts = self.L.conflicts()
        self.assertEqual([(x["wu"], x["R"]) for x in conflicts], [(0, 1)])
        state, status = tr.decide(self.c, [], self.L.trusted(), {}, None, NOW, self.L.credit(), conflicts)
        self.assertEqual(state["wus"][0]["status"], "disputed")
        self.assertEqual(status["disputed"], [0])
        self.assertEqual(state["wus"][1]["status"], "accepted")

    def test_same_canon_already_trusted_is_not_a_conflict(self):
        self.L.append_trusted(0, make_part(self.c, 0).canon(), "audit-run")
        out = self.run_collect()
        self.assertEqual(out.wus_disputed, [])
        self.assertEqual(out.wus_accepted, [0, 1])


class TestTransitionCredit(unittest.TestCase):
    def test_credit_merges_into_status(self):
        c = campaign()
        trusted = {R: make_part(c, R).canon() for R in range(4)}
        rows = [{"wu": 0, "account": "alice", "run_id": "1"}, {"wu": 0, "account": "alice", "run_id": "2"},
                {"wu": 1, "account": "alice", "run_id": "1"}, {"wu": 2, "account": "bob", "run_id": "3"}]
        state, status = tr.decide(c, [], trusted, {}, None, NOW, rows, [])
        self.assertEqual(status["credit"], {"alice": 2})       # once per work unit; WU 2 is not accepted
        self.assertEqual(state["wus"][0]["accounts"], ["alice"])
        self.assertEqual(status["accepted"], 2)

    def test_old_signature_still_works(self):
        c = campaign()
        state, status = tr.decide(c, [], {}, {}, None, NOW)
        self.assertEqual(status["accepted"], 0)


class TestRunnerBlock(TempDirCase):
    def good(self):
        return {"source_commit": SRC, "min_commit": MIN, "max_jobs": 20, "assignment_wus": 3, "deadline_hours": 6}

    def test_valid_and_absent(self):
        camp._validate(replace(make_campaign(), runner=self.good()))
        camp._validate(make_campaign())   # old campaigns have no runner block

    def test_invalid(self):
        for key, bad in (("source_commit", "abc"), ("source_commit", "D" * 40), ("min_commit", "abc"), ("min_commit", None), ("max_jobs", 0),
                         ("max_jobs", 21), ("assignment_wus", 0), ("deadline_hours", 0),
                         ("deadline_hours", 25), ("max_jobs", True)):
            r = dict(self.good(), **{key: bad})
            with self.assertRaises(ValueError, msg=(key, bad)):
                camp._validate(replace(make_campaign(), runner=r))

    def test_round_trip_and_real_campaign_loads(self):
        c = replace(make_campaign(), runner=self.good())
        camp.save(c, self.tmp / "c.json")
        self.assertEqual(camp.load(self.tmp / "c.json").runner, self.good())
        for p in cli.VOLUNTEER_DIR.glob("campaigns/*/campaign.json"):
            camp.load(p)


class TestSpeedFields(TempDirCase):
    """runner.parts_per_job and runner.check42, the pinned binary (FORKS.md, sections 4.1 and 4.2)."""
    def url(self, c, tail="check42-dddddddddddd/check42-dddddddddddd"):
        return f"https://github.com/{c.repo}/releases/download/{tail}"

    def runner(self, **over):
        return dict(TestRunnerBlock().good(), **over)

    def test_valid(self):
        c = make_campaign()
        camp._validate(replace(c, runner=self.runner(parts_per_job=4, check42={"url": self.url(c), "sha256": BIN})))

    def test_invalid(self):
        c = make_campaign()
        bads = [{"parts_per_job": 0}, {"parts_per_job": 9}, {"parts_per_job": True},
                {"check42": {"url": self.url(c)}},
                {"check42": {"url": self.url(c), "sha256": "E" * 64}},
                {"check42": {"url": "https://github.com/other/repo/releases/download/t/f", "sha256": BIN}},
                {"check42": {"url": self.url(c, "t/../f"), "sha256": BIN}},
                {"check42": {"url": self.url(c, "t/f/g"), "sha256": BIN}},
                {"check42": {"url": self.url(c), "sha256": BIN, "extra": 1}}]
        for over in bads:
            with self.assertRaises(ValueError, msg=over):
                camp._validate(replace(c, runner=self.runner(**over)))

    def test_collect_refuses_another_binary_when_one_is_pinned(self):
        c = campaign()
        pinned = replace(c, runner=dict(c.runner, check42={"url": self.url(c), "sha256": "f" * 64}))
        errs = attest.check_result(result_doc(pinned), pinned, FORK, ASSIGN, RUN)[0]
        self.assertTrue(any("not the pinned binary" in e for e in errs), errs)
        ok = attest.check_result(result_doc(pinned, check42_sha256="f" * 64), pinned, FORK, ASSIGN, RUN)[0]
        self.assertEqual(ok, [])


class TestPlaneRule(unittest.TestCase):
    def test_plane_test_refused_with_composite_targets(self):
        targets = [{"name": "5_2", "L": 36}, {"name": "3_1#3_1", "L": 40}]
        with self.assertRaises(ValueError) as cm:
            camp._validate(replace(make_campaign(), P=1, targets=targets))
        self.assertIn("composite", str(cm.exception))
        self.assertIn("3_1#3_1", str(cm.exception))

    def test_plane_test_allowed_with_prime_targets_and_composites_with_P0(self):
        camp._validate(replace(make_campaign(), P=1, targets=[{"name": "5_2", "L": 36}]))
        camp._validate(replace(make_campaign(), P=0, targets=[{"name": "3_1#3_1", "L": 40}]))


class TestCli(TempDirCase):
    def test_attest_collect_end_to_end(self):
        c = campaign()
        camp.save(c, self.tmp / "campaign.json")
        data = to_bytes(result_doc(c))
        (self.tmp / "result.json").write_bytes(data)
        (self.tmp / "att.json").write_text(json.dumps(att_for(data)))
        (self.tmp / "cmp.json").write_text(json.dumps({"status": "behind"}))
        (self.tmp / "cmp_min.json").write_text(json.dumps({"status": "ahead"}))
        common = ["--result", str(self.tmp / "result.json"), "--attestation", str(self.tmp / "att.json")]
        self.assertEqual(cli.main(["attest-commit"] + common), 0)
        argv = ["attest-collect", "--campaign", str(self.tmp / "campaign.json"), "--ledger", str(self.tmp / "L"),
                "--compare", str(self.tmp / "cmp.json"), "--compare-min", str(self.tmp / "cmp_min.json"),
                "--fork", FORK, "--run-id", RUN,
                "--assignment", ASSIGN, "--wus", "0,1,2", "--out", str(self.tmp / "out.json")] + common
        self.assertEqual(cli.main(argv), 0)
        out = json.loads((self.tmp / "out.json").read_text())
        self.assertEqual(out["wus_accepted"], [0, 1])
        # attest-collect writes the rows only; the transition step writes status.json
        self.assertFalse((self.tmp / "L" / c.id / "status.json").exists())
        self.assertEqual(cli.main(["transition", "--campaign", str(self.tmp / "campaign.json"), "--ledger", str(self.tmp / "L")]), 0)
        status = json.loads((self.tmp / "L" / c.id / "status.json").read_text())
        self.assertEqual(status["credit"], {"alice": 2})
        self.assertEqual(status["accepted"], 2)

    def test_attest_collect_refused_exit_3(self):
        c = campaign()
        camp.save(c, self.tmp / "campaign.json")
        data = to_bytes(result_doc(c))
        (self.tmp / "result.json").write_bytes(data)
        (self.tmp / "att.json").write_text(json.dumps(att_for(data)))
        (self.tmp / "cmp.json").write_text(json.dumps({"status": "diverged"}))
        (self.tmp / "cmp_min.json").write_text(json.dumps({"status": "ahead"}))
        argv = ["attest-collect", "--campaign", str(self.tmp / "campaign.json"), "--ledger", str(self.tmp / "L"),
                "--compare", str(self.tmp / "cmp.json"), "--compare-min", str(self.tmp / "cmp_min.json"),
                "--fork", FORK, "--run-id", RUN,
                "--assignment", ASSIGN, "--wus", "0,1", "--out", str(self.tmp / "out.json"),
                "--result", str(self.tmp / "result.json"), "--attestation", str(self.tmp / "att.json")]
        self.assertEqual(cli.main(argv), 4)       # a diverged fork is "stale": an error, not a refusal
        out = json.loads((self.tmp / "out.json").read_text())
        self.assertFalse(out["accepted"])
        self.assertEqual(out["kind"], "stale")
        self.assertFalse((self.tmp / "L" / c.id / "trusted.ndjson").exists())

    def test_attest_collect_refuses_work_units_not_assigned_exit_3(self):
        c = campaign()
        camp.save(c, self.tmp / "campaign.json")
        data = to_bytes(result_doc(c))
        (self.tmp / "result.json").write_bytes(data)
        (self.tmp / "att.json").write_text(json.dumps(att_for(data)))
        (self.tmp / "cmp.json").write_text(json.dumps({"status": "behind"}))
        (self.tmp / "cmp_min.json").write_text(json.dumps({"status": "ahead"}))
        argv = ["attest-collect", "--campaign", str(self.tmp / "campaign.json"), "--ledger", str(self.tmp / "L"),
                "--compare", str(self.tmp / "cmp.json"), "--compare-min", str(self.tmp / "cmp_min.json"),
                "--fork", FORK, "--run-id", RUN,
                "--assignment", ASSIGN, "--wus", "2", "--out", str(self.tmp / "out.json"),
                "--result", str(self.tmp / "result.json"), "--attestation", str(self.tmp / "att.json")]
        self.assertEqual(cli.main(argv), 3)
        self.assertIn("not given", json.loads((self.tmp / "out.json").read_text())["reason"])
        self.assertFalse((self.tmp / "L" / c.id / "trusted.ndjson").exists())


class TestRangeModePR1(TempDirCase):
    def range_campaign(self, open_=True, **runner_over):
        r = {
            "source_commit": SRC, "min_commit": MIN, "max_jobs": 20, "assignment_wus": 8, "deadline_hours": 6,
            "check42": {"url": "https://github.com/owner/repo/releases/download/check42-x/check42-x", "sha256": BIN},
            "u2rs": {"url": "https://github.com/owner/repo/releases/download/u2rs-x/u2rs-x", "sha256": "1" * 64},
        }
        r.update(runner_over)
        return replace(make_campaign(M=1, wu_size=1), open=open_, mode="range", total_tasks=100, runner=r)

    def range_doc(self, c, ranges, **over):
        doc = {
            "v": 1, "mode": "range", "campaign": c.id, "assignment": ASSIGN, "fork": FORK, "run_id": RUN,
            "source_commit": SRC, "check42_sha256": BIN, "u2rs_sha256": "1" * 64, "total_tasks": 100,
            "perm": "identity", "assigned_ranges": ["0:50"], "ranges": ranges,
        }
        doc.update(over)
        return doc

    def range_rec(self, c, lo, hi, ok=True, total=100, stdout=""):
        targets = camp.expected_targets(c)
        stderr = "CFG rcMain\n" + "".join(
            f"RESULT n={c.N} lo={lo} hi={hi} total={total} target={t} ok={'true' if ok or i > 0 else 'false'}\n"
            for i, t in enumerate(targets)
        ) + f"N={c.N} range={lo}..{hi}/{total} nodes=42 words=0 gwCalls=0 gwDead=0 gwStates=0\n"
        return {"N": c.N, "P": c.P, "lo": lo, "hi": hi, "exit": 0, "stdout": stdout, "stderr": stderr}

    def run_range(self, c, doc, assigned=((0, 50),), expected_campaign=None):
        data = to_bytes(doc)
        L = Ledger(self.tmp / "ledger", c.id)
        return L, attest.collect(
            c, L, result_bytes=data, attestation=att_for(data), fork=FORK, run_id=RUN,
            assignment=ASSIGN, compare_status="behind", min_status="ahead",
            assigned_wus=[], assigned_ranges=list(assigned), expected_campaign=expected_campaign,
        )

    def test_cross_campaign_and_closed_campaign_rejected(self):
        c = self.range_campaign()
        doc = self.range_doc(c, [self.range_rec(c, 0, 10)])
        _, out = self.run_range(c, doc, expected_campaign="OTHER")
        self.assertFalse(out.accepted)
        self.assertIn("does not match expected", out.reason)
        c_closed = self.range_campaign(open_=False)
        _, out2 = self.run_range(c_closed, doc)
        self.assertFalse(out2.accepted)
        self.assertIn("closed", out2.reason)

    def test_u2rs_sha_total_tasks_overlap_and_empty(self):
        c = self.range_campaign()
        # wrong u2rs_sha256
        _, out = self.run_range(c, self.range_doc(c, [self.range_rec(c, 0, 10)], u2rs_sha256="2" * 64))
        self.assertFalse(out.accepted)
        self.assertIn("u2rs_sha256", out.reason)
        # wrong total_tasks
        _, out = self.run_range(c, self.range_doc(c, [self.range_rec(c, 0, 10)], total_tasks=99))
        self.assertFalse(out.accepted)
        self.assertIn("total_tasks", out.reason)
        # overlapping intervals
        _, out = self.run_range(c, self.range_doc(c, [self.range_rec(c, 0, 20), self.range_rec(c, 15, 30)]))
        self.assertFalse(out.accepted)
        self.assertIn("overlapping", out.reason)
        # empty ranges is neutral accept with 0 tasks
        L, out = self.run_range(c, self.range_doc(c, []))
        self.assertTrue(out.accepted)
        self.assertEqual(out.tasks_accepted, 0)
        self.assertEqual(L.ranges(), [])

    def test_witness_quarantine(self):
        c = self.range_campaign()
        doc = self.range_doc(c, [self.range_rec(c, 0, 10, ok=False, stdout="enws\n")])
        L, out = self.run_range(c, doc)
        self.assertFalse(out.accepted)
        self.assertTrue(out.witness)
        self.assertEqual(out.to_json()["status"], "witness")
        self.assertEqual(L.ranges(), [])
        ws = L.witnesses()
        self.assertEqual(len(ws), 1)
        self.assertEqual(ws[0]["words"], ["enws"])

    def test_idempotent_range_collection(self):
        c = self.range_campaign()
        doc = self.range_doc(c, [self.range_rec(c, 0, 10), self.range_rec(c, 10, 25)])
        data = to_bytes(doc)
        L = Ledger(self.tmp / "ledger", c.id)
        out1 = attest.collect(
            c, L, result_bytes=data, attestation=att_for(data), fork=FORK, run_id=RUN,
            assignment=ASSIGN, compare_status="behind", min_status="ahead",
            assigned_wus=[], assigned_ranges=[(0, 50)],
        )
        out2 = attest.collect(
            c, L, result_bytes=data, attestation=att_for(data), fork=FORK, run_id=RUN,
            assignment=ASSIGN, compare_status="behind", min_status="ahead",
            assigned_wus=[], assigned_ranges=[(0, 50)],
        )
        self.assertTrue(out1.accepted and out2.accepted)
        self.assertEqual(out1.tasks_accepted, 25)
        self.assertEqual(out2.tasks_accepted, 25)
        self.assertEqual(len(L.ranges()), 2)

    def test_decide_ranges_bisect_credit_and_coverage(self):
        c = self.range_campaign()
        rows = [
            {"lo": 10, "hi": 30, "account": "alice", "nodes": 1000, "elapsed_s": 12.5},
            {"lo": 20, "hi": 40, "account": "bob", "nodes": 500, "elapsed_s": 6.0},    # overlaps [20, 30) -> gains 10
            {"lo": 0, "hi": 10, "account": "carol", "nodes": 200, "elapsed_s": 2.0},   # adjacent left -> gains 10
            {"lo": 5, "hi": 35, "account": "dave", "nodes": 999, "elapsed_s": 9.0},    # fully covered -> gains 0
            {"lo": 30, "hi": 50, "account": "eve", "nodes": 300, "elapsed_s": 3.5},    # overlaps [30, 40) -> gains 10
        ]
        state, status = tr.decide_ranges(c, rows, NOW)
        self.assertEqual(state["covered"], [[0, 50]])
        self.assertEqual(state["remaining"], [[50, 100]])
        self.assertEqual(status["covered_tasks"], 50)
        self.assertEqual(status["credit"], {"alice": 20, "bob": 10, "carol": 10, "eve": 10})
        self.assertEqual(status["nodes"], {"alice": 1000, "bob": 500, "carol": 200, "eve": 300})
        self.assertEqual(status["elapsed_s"], {"alice": 12.5, "bob": 6.0, "carol": 2.0, "eve": 3.5})


if __name__ == "__main__":
    unittest.main()
