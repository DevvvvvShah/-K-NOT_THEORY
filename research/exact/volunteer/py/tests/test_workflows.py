"""Tests of the shell parts of the workflows: the input checks (a newline must not slip through),
the hash check of vol-run, and push_ledger.sh (the push of vol-collect).  Real bash and real git."""
import hashlib
import json
import os
import subprocess
import unittest
from pathlib import Path

import yaml

from tests.util import TempDirCase

PY = Path(__file__).resolve().parents[1]
WORKFLOWS = Path(__file__).resolve().parents[4].parent / ".github" / "workflows"
PUSH = PY / "push_ledger.sh"
GIT_ENV = {"GIT_AUTHOR_NAME": "t", "GIT_AUTHOR_EMAIL": "t@example.org",
           "GIT_COMMITTER_NAME": "t", "GIT_COMMITTER_EMAIL": "t@example.org"}


def step_script(workflow: str, name: str) -> str:
    doc = yaml.safe_load((WORKFLOWS / workflow).read_text(encoding="utf-8"))
    for job in doc["jobs"].values():
        for step in job["steps"]:
            if step.get("name") == name:
                return step["run"]
    raise KeyError(name)


def bash(script: str, env: dict, cwd: Path | None = None) -> subprocess.CompletedProcess:
    full = {"PATH": os.environ["PATH"], "HOME": os.environ.get("HOME", "/tmp"), **env}
    return subprocess.run(["bash", "-c", script], env=full, cwd=cwd, capture_output=True, text=True)


class TestInputChecks(TempDirCase):
    GOOD_COLLECT = {"IN_FORK": "alice/-K-NOT_THEORY", "IN_CAMPAIGN": "N36-pilot", "IN_RUN": "123", "IN_ASSIGNMENT": "ab" * 16, "IN_WUS": "0,1,2"}
    GOOD_RUN = {"IN_ASSIGNMENT": "ab" * 16, "IN_CAMPAIGN": "N36-pilot", "IN_WUS": "0,1,2",
                "IN_CONTROLLER": "https://c.example.workers.dev", "IN_ORDER": "5,3,4"}

    def run_check(self, workflow, env):
        out = self.tmp / "out"
        out.write_text("")
        r = bash(step_script(workflow, "check the inputs"), {**env, "GITHUB_OUTPUT": str(out)})
        return r.returncode, out.read_text()

    def test_good_inputs_pass(self):
        code, out = self.run_check("vol-collect.yml", self.GOOD_COLLECT)
        self.assertEqual(code, 0)
        self.assertIn("wus=0,1,2", out)
        self.assertEqual(self.run_check("vol-run.yml", self.GOOD_RUN)[0], 0)

    def test_a_good_line_followed_by_a_bad_one_is_refused(self):
        # grep -Eq '^...$' on "good\nbad" passes because one line matches
        for workflow, good in (("vol-collect.yml", self.GOOD_COLLECT), ("vol-run.yml", self.GOOD_RUN)):
            for key in good:
                bad = dict(good)
                bad[key] = good[key] + "\nevil; rm -rf /"
                code, out = self.run_check(workflow, bad)
                self.assertNotEqual(code, 0, (workflow, key))
                self.assertEqual(out, "", (workflow, key))
                bad[key] = "evil\n" + good[key]
                self.assertNotEqual(self.run_check(workflow, bad)[0], 0, (workflow, key))

    def test_other_bad_values_are_refused(self):
        for key, value in (("IN_FORK", "../x/y"), ("IN_RUN", "12a"), ("IN_ASSIGNMENT", "AB" * 16), ("IN_WUS", "1,,2")):
            self.assertNotEqual(self.run_check("vol-collect.yml", {**self.GOOD_COLLECT, key: value})[0], 0, key)


def fake_tools(tmp: Path, campaign: dict | None = None, asset: bytes | None = None) -> str:
    """A PATH with a fake curl (it serves campaign.json, the pinned asset, and swallows progress
    posts), so that the workflow steps run offline."""
    tools = tmp / "tools"
    tools.mkdir(exist_ok=True)
    if campaign is not None:
        (tmp / "served-campaign.json").write_text(json.dumps(campaign))
    if asset is not None:
        (tmp / "served-asset").write_bytes(asset)
    (tools / "curl").write_text(f"""#!/bin/bash
out=""; url=""
while [ $# -gt 0 ]; do case "$1" in -o) out="$2"; shift 2;; -*) shift;; *) url="$1"; shift;; esac; done
case "$url" in
  *campaign.json) cp {tmp}/served-campaign.json "$out";;
  *releases/download/*) cp {tmp}/served-asset "$out";;
  *) echo '{{"value":"tok"}}';;
esac
""")
    (tools / "curl").chmod(0o755)
    return f"{tools}:{os.environ['PATH']}"


FAKE_CHECK42 = "#!/bin/bash\nsleep 1\necho \"N=$1 part=$2 nodes=$((7 * $2))\" >&2\necho ok $2\n[ \"$2\" != 13 ]\n"


def put_binary(tmp: Path, body: str = FAKE_CHECK42) -> None:
    (tmp / "bin").mkdir()
    (tmp / "bin" / "check42").write_text(body)
    digest = subprocess.run(["sha256sum", str(tmp / "bin" / "check42")], capture_output=True, text=True).stdout[:64]
    (tmp / "bin" / "check42.sha256").write_text(digest + "\n")


RUN_ENV = {"ASSIGNMENT": "ab" * 16, "CONTROLLER": "https://c.example", "N": "24", "P": "0",
           "ACTIONS_ID_TOKEN_REQUEST_URL": "https://t.example/?x=1", "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "t"}


class TestRunParts(TempDirCase):
    def run_step(self, parts):
        return bash(step_script("vol-run.yml", "verify and run the parts"),
                    {**RUN_ENV, "PARTS": parts, "PATH": fake_tools(self.tmp)}, cwd=self.tmp)

    def test_wrong_binary_hash_fails_the_step(self):
        put_binary(self.tmp)
        (self.tmp / "bin" / "check42.sha256").write_text("0" * 64 + "\n")
        r = self.run_step("0")
        self.assertEqual(r.returncode, 1, r.stderr)
        self.assertIn("does not match its hash", r.stderr)
        self.assertFalse((self.tmp / "out").exists())

    def test_a_bin_runs_its_parts_side_by_side(self):
        # each part notes when it starts and ends
        log = self.tmp / "times"
        put_binary(self.tmp, FAKE_CHECK42.replace("sleep 1\n", f"date +%s.%N >> {log}.start\nsleep 1\ndate +%s.%N >> {log}.end\n"))
        r = self.run_step("3 7 11 13")
        self.assertEqual(r.returncode, 0, r.stderr)
        recs = {int(p.stem.split("-")[1]): json.loads(p.read_text()) for p in (self.tmp / "out").glob("part-*.json")}
        self.assertEqual(sorted(recs), [3, 7, 11, 13])
        self.assertEqual(recs[7]["stdout"], "ok 7\n")
        self.assertIn("nodes=49", recs[7]["stderr"])
        self.assertEqual((recs[3]["exit"], recs[13]["exit"]), (0, 1))
        self.assertEqual((recs[3]["N"], recs[3]["P"]), (24, 0))
        # on at least two cores, some part starts before the first one has ended.  (The step's wall time
        # says nothing: it polls for its jobs every 5 seconds.)
        starts = sorted(float(x) for x in Path(f"{log}.start").read_text().split())
        ends = sorted(float(x) for x in Path(f"{log}.end").read_text().split())
        if os.cpu_count() and os.cpu_count() >= 2:
            self.assertLess(starts[1], ends[0])

    def test_a_bad_parts_list_is_refused(self):
        put_binary(self.tmp)
        for bad in ("1;x", "1\n2", "", "a"):
            self.assertNotEqual(self.run_step(bad).returncode, 0, bad)


class TestCampaignStep(TempDirCase):
    def campaign(self, **runner):
        r = {"source_commit": "d" * 40, "min_commit": "b" * 40, "max_jobs": 20, "assignment_wus": 8, "deadline_hours": 6}
        r.update(runner)
        return {"M": 64, "wu_size": 8, "N": 36, "P": 0, "runner": r}

    def run_step(self, campaign, wus, order=""):
        out = self.tmp / "out.txt"
        out.write_text("")
        r = bash(step_script("vol-run.yml", "read the campaign and list the parts"),
                 {"CAMPAIGN": "C", "WUS": wus, "ORDER": order, "OURS": "chai314/-K-NOT_THEORY", "GITHUB_OUTPUT": str(out),
                  "PATH": fake_tools(self.tmp, campaign)}, cwd=self.tmp)
        return r, dict(line.split("=", 1) for line in out.read_text().splitlines() if "=" in line)

    def test_few_work_units_give_one_part_per_vm(self):
        r, o = self.run_step(self.campaign(), "0,1")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(json.loads(o["bins"]), [[R] for R in range(16)])
        self.assertEqual(o["pinned"], "0")

    def test_at_most_twenty_vms(self):
        r, o = self.run_step(self.campaign(), "0,1,2")
        bins = json.loads(o["bins"])
        self.assertEqual(len(bins), 20)
        self.assertEqual(sorted(R for b in bins for R in b), list(range(24)))

    def test_twenty_or_more_work_units_stay_whole(self):
        c = self.campaign()
        c.update(M=256, wu_size=8)
        r, o = self.run_step(c, ",".join(str(w) for w in range(22)))
        bins = json.loads(o["bins"])
        self.assertEqual(len(bins), 20)
        for b in bins:
            for R in b:
                self.assertTrue({R - R % 8 + i for i in range(8)} <= set(b), (R, b))

    def test_an_order_hint_is_accepted(self):
        r, o = self.run_step(self.campaign(), "0", order="7,6,5,4,3,2,1,0")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(sorted(R for b in json.loads(o["bins"]) for R in b), list(range(8)))

    def test_an_order_with_other_parts_is_refused(self):
        for bad in ("7,6,5,4,3,2,1", "7,6,5,4,3,2,1,9", "7,6,5,4,3,2,1,1"):
            r, _ = self.run_step(self.campaign(), "0", order=bad)
            self.assertNotEqual(r.returncode, 0, bad)

    def test_parts_per_job_out_of_range_is_refused(self):
        r, _ = self.run_step(self.campaign(parts_per_job=9), "2")
        self.assertNotEqual(r.returncode, 0)

    def test_pinned_binary(self):
        url = "https://github.com/chai314/-K-NOT_THEORY/releases/download/check42-dddddddddddd/check42-dddddddddddd"
        r, o = self.run_step(self.campaign(check42={"url": url, "sha256": "a" * 64}), "0")
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual((o["pinned"], o["pin_url"], o["pin_sha256"]), ("1", url, "a" * 64))
        for bad in ("https://github.com/someone/else/releases/download/t/f", url + "/../x", url.replace("https", "http")):
            r, _ = self.run_step(self.campaign(check42={"url": bad, "sha256": "a" * 64}), "0")
            self.assertNotEqual(r.returncode, 0, bad)


class TestPinnedDownload(TempDirCase):
    URL = "https://github.com/chai314/-K-NOT_THEORY/releases/download/t/f"

    def run_step(self, asset, sha):
        return bash(step_script("vol-run.yml", "download the pinned check42"),
                    {"URL": self.URL, "SHA": sha, "PATH": fake_tools(self.tmp, asset=asset)}, cwd=self.tmp)

    def test_matching_asset_is_kept(self):
        data = b"binary bytes"
        r = self.run_step(data, hashlib.sha256(data).hexdigest())
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual((self.tmp / "out" / "check42.sha256").read_text().strip(), hashlib.sha256(data).hexdigest())

    def test_other_bytes_are_refused(self):
        r = self.run_step(b"tampered", hashlib.sha256(b"binary bytes").hexdigest())
        self.assertEqual(r.returncode, 1)
        self.assertIn("not the pinned", r.stderr)


def git(cwd, *args, check=True):
    return subprocess.run(["git", *args], cwd=cwd, env={**os.environ, **GIT_ENV}, capture_output=True, text=True, check=check)


class TestPushLedger(TempDirCase):
    BRANCH = "vol/ledger"

    def setUp(self):
        super().setUp()
        self.remote = self.tmp / "remote.git"
        git(self.tmp, "init", "-q", "--bare", "-b", self.BRANCH, str(self.remote))
        seed = self.tmp / "seed"
        git(self.tmp, "clone", "-q", str(self.remote), str(seed))
        (seed / "ledger" / "C").mkdir(parents=True)
        (seed / "ledger" / "C" / "results.ndjson").write_text('{"n": 0}\n')
        (seed / "ledger" / "C" / "status.json").write_text("1\n")
        git(seed, "add", "-A")
        git(seed, "commit", "-q", "-m", "seed")
        git(seed, "push", "-q", "origin", f"HEAD:{self.BRANCH}")

    def clone(self, name, shallow=True):
        d = self.tmp / name
        extra = ["--depth", "1"] if shallow else []
        git(self.tmp, "clone", "-q", *extra, f"file://{self.remote}", str(d), "-b", self.BRANCH)
        return d

    def append(self, d, n):
        with open(d / "ledger" / "C" / "results.ndjson", "a") as f:
            f.write(f'{{"n": {n}}}\n')
        (d / "ledger" / "C" / "status.json").write_text(f"stale-{n}\n")

    def push(self, d, extra_env=None, regen=True):
        # the regeneration writes the number of result lines into status.json, like the transition does
        cmd = ["sh", "-c", "wc -l < ledger/C/results.ndjson | tr -d ' ' > ledger/C/status.json"]
        argv = ["bash", str(PUSH), str(d), self.BRANCH, "vol: test", "ledger/C"] + (["--"] + cmd if regen else [])
        env = {**os.environ, **GIT_ENV, "PUSH_PAUSE": "0", **(extra_env or {})}
        return subprocess.run(argv, env=env, capture_output=True, text=True)

    def remote_lines(self):
        d = self.tmp / "check"
        if d.exists():
            git(d, "pull", "-q")
        else:
            git(self.tmp, "clone", "-q", f"file://{self.remote}", str(d), "-b", self.BRANCH)
        rows = (d / "ledger" / "C" / "results.ndjson").read_text().splitlines()
        return rows, (d / "ledger" / "C" / "status.json").read_text().strip()

    def test_plain_push(self):
        a = self.clone("a")
        self.append(a, 1)
        r = self.push(a)
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertEqual(self.remote_lines()[0], ['{"n": 0}', '{"n": 1}'])

    def test_nothing_to_commit_is_success(self):
        a = self.clone("a")
        r = self.push(a)
        self.assertEqual(r.returncode, 0)
        self.assertIn("nothing to commit", r.stdout)

    def test_two_pushes_at_the_same_time_both_land(self):
        # both clones start from the same tip; the second push is refused, then rebased by union
        a, b, c = self.clone("a"), self.clone("b"), self.clone("c", shallow=False)
        self.append(a, 1)
        self.append(b, 2)
        self.append(c, 3)
        for d in (a, b, c):
            r = self.push(d)
            self.assertEqual(r.returncode, 0, r.stderr)
        rows, status = self.remote_lines()
        self.assertEqual(sorted(rows), sorted(['{"n": 0}', '{"n": 1}', '{"n": 2}', '{"n": 3}']))
        self.assertEqual(status, "4")      # regenerated from the merged ledger, not "stale-N"

    def test_job_fails_when_the_push_never_succeeds(self):
        hook = self.remote / "hooks" / "pre-receive"
        hook.write_text("#!/bin/sh\necho refused >&2\nexit 1\n")
        hook.chmod(0o755)
        a = self.clone("a")
        self.append(a, 1)
        r = self.push(a, {"PUSH_TRIES": "3"})
        self.assertEqual(r.returncode, 1)
        self.assertIn("did not succeed after 3 attempts", r.stderr)
        self.assertEqual(self.remote_lines()[0], ['{"n": 0}'])


if __name__ == "__main__":
    unittest.main()


class TestCampaignWorkflow(TempDirCase):
    """vol-campaign.yml: the request is one JSON input; only known fields of the right shape pass."""
    def run_spec(self, spec: dict | str):
        W = self.tmp
        (W / "code" / "research" / "exact").mkdir(parents=True, exist_ok=True)
        for name, target in (("volunteer", PY.parent), ("lean44", PY.parents[1] / "lean44")):
            link = W / "code" / "research" / "exact" / name
            if not link.exists():
                link.symlink_to(target)
        (W / "ledger" / "research" / "exact" / "volunteer" / "campaigns").mkdir(parents=True, exist_ok=True)
        out = W / "out"
        out.write_text("")
        r = bash(step_script("vol-campaign.yml", "make or change the campaign"),
                 {"GITHUB_WORKSPACE": str(W), "VOLUNTEER": "research/exact/volunteer", "REPO": "o/r",
                  "GITHUB_OUTPUT": str(out), "SPEC": spec if isinstance(spec, str) else json.dumps(spec)})
        return r, out.read_text()

    def test_new_then_update(self):
        r, out = self.run_spec({"action": "new", "id": "DRY-N24", "N": 24, "wu_size": 1, "source_commit": "d" * 40})
        self.assertEqual(r.returncode, 0, r.stderr)
        self.assertIn("id=DRY-N24", out)
        path = self.tmp / "ledger/research/exact/volunteer/campaigns/DRY-N24/campaign.json"
        self.assertEqual(json.loads(path.read_text())["runner"]["assignment_wus"], 8)
        r, _ = self.run_spec({"action": "update", "id": "DRY-N24", "min_commit": "b" * 40, "open": "no"})
        self.assertEqual(r.returncode, 0, r.stderr)
        d = json.loads(path.read_text())
        self.assertEqual((d["runner"]["min_commit"], d["open"]), ("b" * 40, False))
        r, _ = self.run_spec({"action": "new", "id": "DRY-N24", "N": 24, "wu_size": 1, "source_commit": "d" * 40})
        self.assertNotEqual(r.returncode, 0)   # exists already

    def test_bad_requests_are_refused(self):
        for spec in ({"action": "new", "id": "X", "N": 24, "wu_size": 1, "source_commit": "d" * 40, "evil": 1},
                     {"action": "update", "id": "../x"}, {"action": "delete", "id": "X"},
                     {"action": "new", "id": "X", "N": "24; rm -rf /", "wu_size": 1, "source_commit": "d" * 40},
                     {"action": "new", "id": "X", "N": 24, "wu_size": 1, "source_commit": "d" * 40, "check42_url": "http://x"},
                     "[1, 2]", "not json"):
            r, out = self.run_spec(spec)
            self.assertNotEqual(r.returncode, 0, spec)
            self.assertEqual(out, "", spec)


# A fake u2rs that does the first 3 tasks of the range it is given, and a fake check42 that echoes.
FAKE_U2RS = """#!/bin/bash
while [ $# -gt 0 ]; do if [ "$1" = -range ]; then lo=$2; hi=$3; fi; shift; done
done_hi=$(( lo + 3 < hi ? lo + 3 : hi ))
printf 'ewns%s\\n' "$lo" > words.tmp
cat words.tmp
echo "RANGE lo=$lo hi=$done_hi target_hi=$hi total_tasks=10 elapsed_s=1 nodes=5 words_sha256=$(sha256sum words.tmp | cut -c1-64) perm=identity perm_a=1 prefix_nodes=9 words_sum256=$(printf %064d 7)" >&2
echo "fulltests=1 N=24 nodes=5 closed=0" >&2
"""


class TestRunRange(TempDirCase):
    def test_result_fields_and_words_files(self):
        put_binary(self.tmp, "#!/bin/bash\ncat\necho 'RESULT n=24 lo=0 hi=3 total=10 target=x ok=true' >&2\n")
        (self.tmp / "bin" / "u2rs").write_text(FAKE_U2RS)
        digest = hashlib.sha256((self.tmp / "bin" / "u2rs").read_bytes()).hexdigest()
        (self.tmp / "bin" / "u2rs.sha256").write_text(digest + "\n")
        r = bash(step_script("vol-run.yml", "verify and run the parts"),
                 {**RUN_ENV, "PARTS": "0:7", "MODE": "range", "TOTAL_TASKS": "10", "USE_U2RS": "1", "PERM": "identity",
                  "PATH": fake_tools(self.tmp)}, cwd=self.tmp)
        self.assertEqual(r.returncode, 0, r.stderr)
        recs = [json.loads(p.read_text()) for p in sorted((self.tmp / "out").glob("range-*.json"))]
        self.assertEqual([(x["lo"], x["hi"], x["nodes"]) for x in recs], [(0, 3, 5), (3, 6, 5), (6, 7, 5)])
        for x in recs:
            self.assertEqual(x["words_sum256"], "%064d" % 7)
            data = (self.tmp / "words" / f"{x['words_sha256']}.txt").read_bytes()
            self.assertEqual(hashlib.sha256(data).hexdigest(), x["words_sha256"])
