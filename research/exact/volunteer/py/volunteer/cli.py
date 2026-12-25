"""Command line: python3 -m volunteer <command> (run from research/exact/volunteer/py).

Secrets come from the environment, never from arguments:
  VOL_SECRET       the 32-byte secret in hex (transition: optional; audit-queue, audit-record: required)
Exit codes: 0 success; 1 failure; 2 missing secret or bad usage; 3 attest-collect refused the result;
4 attest-collect found the fork out of date.
"""
from __future__ import annotations

import argparse
import json
import os
import sys
from dataclasses import asdict
from datetime import datetime, timezone
from pathlib import Path

from volunteer import attest, audit, campaign as camp, transition
from volunteer.formats import PartResult
from volunteer.ledger import Ledger
from volunteer.targets import read_targets

VOLUNTEER_DIR = Path(__file__).resolve().parents[2]   # .../research/exact/volunteer
TARGETS_LEAN = VOLUNTEER_DIR.parent / "lean44" / "L42" / "Targets.lean"


def _now() -> datetime:
    return datetime.now(timezone.utc)


def _parse_iso(s: str) -> datetime:
    dt = datetime.fromisoformat(s.replace("Z", "+00:00"))
    if dt.tzinfo is None:
        raise ValueError("timestamp needs a time zone, e.g. 2026-12-02T10:00:00Z")
    return dt


class MissingSecret(Exception):
    """A required environment secret is not set (exit status 2)."""


def _secret_from_env(required: bool) -> str | None:
    s = os.environ.get("VOL_SECRET", "")
    if not s:
        if required:
            raise MissingSecret("VOL_SECRET is not set")
        return None
    return s


def cmd_campaign_new(a: argparse.Namespace) -> int:
    out = Path(a.out) / a.id / "campaign.json"
    if out.exists():
        print(f"error: {out} already exists", file=sys.stderr)
        return 1
    runner = None
    if a.source_commit:
        runner = {"source_commit": a.source_commit, "min_commit": a.min_commit or a.source_commit,
                  "max_jobs": a.max_jobs, "assignment_wus": a.assignment_wus, "deadline_hours": a.deadline_hours}
        if a.check42_url or a.check42_sha256:
            runner["check42"] = {"url": a.check42_url, "sha256": a.check42_sha256}
        if a.u2rs_url or a.u2rs_sha256:
            runner["u2rs"] = {"url": a.u2rs_url, "sha256": a.u2rs_sha256}
        if a.perm:
            runner["perm"] = a.perm
    c = camp.new(a.id, a.N, a.P, a.wu_size, a.targets, a.repo, runner=runner,
                 mode=a.mode, total_tasks=a.total_tasks)
    camp.save(c, out)
    print(f"wrote {out}", file=sys.stderr)
    print(json.dumps({"id": c.id, "N": c.N, "P": c.P, "M": c.M, "wu_size": c.wu_size, "runner": runner is not None}))
    return 0


def cmd_campaign_pin(a: argparse.Namespace) -> int:
    """Make the campaigns of a pin file (pins/rcfast.json): one per N, all on the same pinned binaries.

    A length with no target above it has nothing to search and gets no campaign.  A campaign that exists is
    left alone if it has the pinned source and binaries; otherwise nothing is written.
    """
    pin = json.loads(Path(a.pin).read_text(encoding="utf-8"))
    made, kept = [], []
    # check42 knows the targets it was built with, so a pin needs one built from the same Targets.lean
    if not (pin["runner"].get("check42") or {}).get("sha256"):
        print("error: the pin has no check42 yet: build it from this commit (vol-build), then put its url and sha256 "
              "into the pin file", file=sys.stderr)
        return 1
    for key, cid in sorted(pin["campaigns"].items(), key=lambda kv: int(kv[0])):
        N = int(key)
        runner = dict(pin["runner"])
        own = pin.get("by_n", {}).get(key)        # this length has binaries of its own
        if own:
            if not all(own[k].get("sha256") for k in own):
                print(f"note: no campaign {cid}: the pin lacks {' and '.join(k for k in own if not own[k].get('sha256'))}"
                      f" for N = {N} (build with vol-build)", file=sys.stderr)
                continue
            runner.update(own)
        if a.min_commit:
            runner["min_commit"] = a.min_commit   # forks need the vol-run.yml that passes -split
        if key in pin.get("split", {}):
            runner["split"] = pin["split"][key]
        c = camp.new(cid, N, pin["P"], pin["wu_size"], a.targets, a.repo, runner=runner,
                     mode="range", total_tasks=pin["total_tasks"][key])
        if not (own and "check42" in own):
            # a checker reports only the targets it was built with, and the collector wants all that are listed
            c.targets = [t for t in c.targets if t["L"] <= pin.get("check42_max_L", t["L"])]
        if not camp.expected_targets(c):
            continue
        out = Path(a.out) / cid / "campaign.json"
        if not out.exists():
            made.append((c, out))
            continue
        old = camp.load(out)
        same = ((old.N, old.P, old.mode, old.total_tasks) == (N, c.P, "range", c.total_tasks)
                and all((old.runner or {}).get(k) == runner.get(k)
                        for k in ("source_commit", "preset", "perm", "split", "u2rs")))   # a campaign keeps its own check42
        if not same:
            print(f"error: {cid} exists and does not match the pin; give it another name in the pin file",
                  file=sys.stderr)
            return 1
        kept.append(cid)
    for c, out in made:
        camp.save(c, out)
    ids = [cid for _, cid in sorted(pin["campaigns"].items(), key=lambda kv: int(kv[0]))
           if cid in kept or cid in [c.id for c, _ in made]]
    print(json.dumps({"made": [c.id for c, _ in made], "kept": kept, "queue": ",".join(ids)}))
    return 0


def _decide(c: camp.Campaign, ledger: Ledger, secret: str | None) -> tuple[dict, dict]:
    return transition.decide_ledger(c, ledger, secret, _now())


def cmd_campaign_update(a: argparse.Namespace) -> int:
    """Change the runner block of a campaign (the panel's "Move min_commit" and "Pin check42")."""
    path = Path(a.campaign)
    c = camp.load(path)
    runner = dict(c.runner or {})
    if not runner and not a.source_commit:
        print("error: the campaign has no runner block; give --source-commit", file=sys.stderr)
        return 1
    for key, val in (("source_commit", a.source_commit), ("min_commit", a.min_commit),
                     ("assignment_wus", a.assignment_wus), ("max_jobs", a.max_jobs), ("deadline_hours", a.deadline_hours)):
        if val not in (None, ""):
            runner[key] = val
    runner.setdefault("min_commit", runner["source_commit"])
    runner.setdefault("max_jobs", 20)
    runner.setdefault("assignment_wus", 8)
    runner.setdefault("deadline_hours", 6)
    if a.check42_url or a.check42_sha256:
        runner["check42"] = {"url": a.check42_url, "sha256": a.check42_sha256}
    elif a.source_commit and a.source_commit != (c.runner or {}).get("source_commit"):
        runner.pop("check42", None)   # a binary pinned for another commit would be refused by vol-run
    if a.u2rs_url or a.u2rs_sha256:
        runner["u2rs"] = {"url": a.u2rs_url, "sha256": a.u2rs_sha256}
    if a.perm:
        runner["perm"] = a.perm
    if a.open is not None:
        c.open = a.open == "yes"
    if a.mode is not None:
        c.mode = a.mode
    if a.total_tasks is not None:
        c.total_tasks = a.total_tasks
    if a.repo:
        c.repo = a.repo
    if a.targets:
        targets = read_targets(a.targets)
        if c.P == 1:
            targets = [t for t in targets if "#" not in t["name"]]
        c.targets = targets
    c.runner = runner
    camp.save(c, path)      # validates
    print(json.dumps({"id": c.id, "open": c.open, "runner": runner}, sort_keys=True))
    return 0


def cmd_transition(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    if a.compact_if_needed and c.mode == "range":
        from volunteer import epochs
        sealed = epochs.seal_epoch_if_needed(
            ledger.dir, epoch_size=a.epoch_size, tail=epochs.is_complete(ledger.dir, int(c.total_tasks)),
            words_dir=Path(a.words_dir) if a.words_dir else None,
            archive_dir=Path(a.archive_dir) if a.archive_dir else None)
        if sealed:
            print(f"sealed {len(sealed)} epoch(s) up to {sealed[-1]['epoch']}", file=sys.stderr)
    state, status = _decide(c, ledger, _secret_from_env(required=False))
    ledger.write_state(state)
    ledger.write_status(status)
    if c.mode == "range":
        snap = transition.metrics_snapshot(status)
        existing = ledger.metrics()
        key = lambda m: (m.get("done"), m.get("remaining_intervals"), m.get("chunks"), m.get("total_nodes"))
        if a.record_metrics or not existing or key(existing[-1]) != key(snap):
            ledger.append_metrics(snap)
    print(json.dumps(status, sort_keys=True))
    return 0


def cmd_sealable(a: argparse.Namespace) -> int:
    """Print how many rows are to be sealed now."""
    from volunteer import epochs
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    print(epochs.sealable(ledger.dir, int(c.total_tasks)) if c.mode == "range" else 0)
    return 0


def cmd_range_audit(a: argparse.Namespace) -> int:
    """Run random chunks of the open range campaigns again (range_audit.py).  Writes audits.ndjson and --out;
    exit 1 if a chunk gave another answer or stopped, or a build failed."""
    from volunteer import range_audit
    camps = []
    for p in sorted(Path(a.campaigns).glob("*/campaign.json")):
        c = camp.load(p)
        pinned = ((c.runner or {}).get("u2rs") or {}).get("sha256")
        if c.open and c.mode == "range" and pinned and a.only in ("", c.id) and (Path(a.ledger) / c.id).is_dir():
            camps.append(c)
    res = range_audit.run(camps, Path(a.ledger), Path(a.repo), Path(a.work), minutes=a.minutes, hard_minutes=a.hard_minutes,
                          max_chunks=a.max_chunks, run_id=a.run_id)
    Path(a.out).write_text(json.dumps(res, sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(res, sort_keys=True))
    return 1 if res["bad"] or res["errors"] else 0


def cmd_words_collect(a: argparse.Namespace) -> int:
    """Keep the words files of a run that match the attested hashes of its result.json."""
    from volunteer import words_archive
    result = _read_json(a.result)
    kept, missing = words_archive.collect_words(result.get("ranges") or [], Path(a.zip) if a.zip else None, Path(a.out))
    print(json.dumps({"kept": kept, "missing": missing}))
    return 0


def cmd_words_pack(a: argparse.Namespace) -> int:
    from volunteer import words_archive
    print(words_archive.pack_dir(Path(a.dir), Path(a.out)))
    return 0


def cmd_words_unpack(a: argparse.Namespace) -> int:
    from volunteer import words_archive
    print(sum(words_archive.unpack_zip(Path(z), Path(a.out)) for z in a.zips))
    return 0


def cmd_words_spent(a: argparse.Namespace) -> int:
    """Print the names of the staged zips whose words are all of rows in sealed epochs."""
    from volunteer import epochs, words_archive
    c = camp.load(a.campaign)
    sealed = epochs.sealed_word_hashes(Path(a.ledger) / c.id)
    for z in a.zips:
        if words_archive.member_hashes(Path(z)) <= sealed:
            print(Path(z).name)
    return 0


def cmd_audit_queue(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    secret = _secret_from_env(required=True)
    state, _status = _decide(c, ledger, secret)
    for R in transition.audit_queue(c, state, ledger.trusted(), ledger.ringers(), secret):
        print(R)
    return 0


def cmd_audit_record(a: argparse.Namespace) -> int:
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    secret = _secret_from_env(required=True)
    part = PartResult(c.N, a.R, c.P, a.exit,
                      Path(a.stdout).read_bytes().decode("utf-8"),
                      Path(a.stderr).read_bytes().decode("utf-8"))
    audit.record(c, ledger, secret, a.R, part, a.run_id)
    return 0


def _read_json(path: str):
    return json.loads(Path(path).read_bytes().decode("utf-8"))


def cmd_attest_commit(a: argparse.Namespace) -> int:
    """Print the source commit S of the verified attestation (the workflow then asks GitHub whether
    S is part of our main)."""
    data = Path(a.result).read_bytes()
    S = attest.source_commit_of(_read_json(a.attestation), attest.sha256_bytes(data))
    if S is None:
        print("error: no source commit in the attestation", file=sys.stderr)
        return 1
    print(S)
    return 0


def cmd_attest_collect(a: argparse.Namespace) -> int:
    """Verify one fork run and write the ledger rows (not state.json and status.json: run `transition`
    next).  Writes the outcome to --out; exit 0 if the result was accepted (even if some work units are
    unfinished), 3 if it was refused, 4 if we failed or the fork is out of date (kind "stale")."""
    c = camp.load(a.campaign)
    ledger = Ledger(Path(a.ledger), c.id)
    def status_of(path):
        try:
            return _read_json(path).get("status") if path else None
        except (ValueError, OSError, AttributeError):
            return None

    status, min_status = status_of(a.compare), status_of(a.compare_min)
    if c.mode == "range":
        assigned_ranges = []
        for tok in a.wus.split(","):
            lo_s, hi_s = tok.split(":")
            assigned_ranges.append((int(lo_s), int(hi_s)))
        wus = []
    else:
        assigned_ranges = None
        wus = [int(x) for x in a.wus.split(",")]   # a bad list is a ValueError: exit status 1
    outcome = attest.collect(
        c, ledger, result_bytes=Path(a.result).read_bytes(), attestation=_read_json(a.attestation),
        fork=a.fork, run_id=a.run_id, assignment=a.assignment, compare_status=status,
        min_status=min_status, assigned_wus=wus, assigned_ranges=assigned_ranges,
        expected_campaign=a.expected_campaign)
    # state.json and status.json are written by the next workflow step (the transition command).
    Path(a.out).write_text(json.dumps(outcome.to_json(), sort_keys=True) + "\n", encoding="utf-8")
    print(json.dumps(outcome.to_json(), sort_keys=True))
    if outcome.witness:
        return 5
    return 0 if outcome.accepted else (4 if outcome.error else 3)


def build_parser() -> argparse.ArgumentParser:
    p = argparse.ArgumentParser(prog="volunteer", description=__doc__.split("\n")[0])
    sub = p.add_subparsers(dest="command", required=True)

    s = sub.add_parser("campaign-new", help="make a campaign (and its runner block, given --source-commit)")
    s.add_argument("--id", required=True)
    s.add_argument("--N", type=int, required=True)
    s.add_argument("--P", type=int, default=0, choices=[0, 1])
    s.add_argument("--wu-size", type=int, required=True)
    s.add_argument("--targets", default=str(TARGETS_LEAN), help="L42/Targets.lean to read the targets from")
    s.add_argument("--repo", required=True)
    s.add_argument("--source-commit", help="runner.source_commit (40 hex); without it there is no runner block")
    s.add_argument("--min-commit", help="runner.min_commit (default: the source commit)")
    s.add_argument("--max-jobs", type=int, default=20)
    s.add_argument("--assignment-wus", type=int, default=8)
    s.add_argument("--deadline-hours", type=int, default=6)
    s.add_argument("--check42-url", help="the release asset printed by vol-build")
    s.add_argument("--check42-sha256", help="its sha256")
    s.add_argument("--u2rs-url", help="the u2rs release asset printed by vol-build")
    s.add_argument("--u2rs-sha256", help="its sha256")
    s.add_argument("--perm", choices=["identity", "affine-phi-v1"], help="u2rs task permutation mode")
    s.add_argument("--mode", choices=["wu", "range"], help="campaign mode (wu or range)")
    s.add_argument("--total-tasks", type=int, help="total prefix tasks T (for mode=range)")
    s.add_argument("--out", required=True, help="directory; the campaign goes to DIR/<id>/campaign.json")
    s.set_defaults(func=cmd_campaign_new)

    s = sub.add_parser("campaign-pin", help="make the campaigns of a pin file")
    s.add_argument("--pin", required=True)
    s.add_argument("--min-commit", help="runner.min_commit of the campaigns made (default: the pin's)")
    s.add_argument("--targets", default=str(TARGETS_LEAN))
    s.add_argument("--repo", required=True)
    s.add_argument("--out", required=True)
    s.set_defaults(func=cmd_campaign_pin)

    s = sub.add_parser("campaign-update", help="change the runner block of a campaign")
    s.add_argument("--campaign", required=True)
    s.add_argument("--repo")
    s.add_argument("--source-commit")
    s.add_argument("--min-commit")
    s.add_argument("--assignment-wus", type=int)
    s.add_argument("--max-jobs", type=int)
    s.add_argument("--deadline-hours", type=int)
    s.add_argument("--check42-url")
    s.add_argument("--check42-sha256")
    s.add_argument("--u2rs-url")
    s.add_argument("--u2rs-sha256")
    s.add_argument("--perm", choices=["identity", "affine-phi-v1"])
    s.add_argument("--mode", choices=["wu", "range"])
    s.add_argument("--total-tasks", type=int)
    s.add_argument("--targets", help="optional L42/Targets.lean to refresh campaign targets when pinning a new check42")
    s.add_argument("--open", choices=["yes", "no"])
    s.set_defaults(func=cmd_campaign_update)

    s = sub.add_parser("transition", help="decide every work unit; write state.json and status.json")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.add_argument("--record-metrics", action="store_true", help="force-append a metrics.ndjson snapshot")
    s.add_argument("--compact-if-needed", action="store_true", help="seal full Merkle epochs from active.ndjson")
    s.add_argument("--epoch-size", type=int, default=2000, help="rows per sealed Merkle epoch (default: 2000)")
    s.add_argument("--words-dir", help="with --archive-dir: words files <words_sha256>.txt of the unsealed rows")
    s.add_argument("--archive-dir", help="where the words archive of each sealed epoch is written")
    s.set_defaults(func=cmd_transition)

    s = sub.add_parser("sealable", help="print how many rows are to be sealed now")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.set_defaults(func=cmd_sealable)

    s = sub.add_parser("range-audit", help="run random chunks of the open range campaigns again")
    s.add_argument("--campaigns", required=True, help="directory with <id>/campaign.json")
    s.add_argument("--ledger", required=True)
    s.add_argument("--repo", required=True, help="git checkout (origin = our repository) that u2rs is built from")
    s.add_argument("--work", required=True)
    s.add_argument("--only", default="", help="audit only this campaign")
    s.add_argument("--minutes", type=float, default=120, help="start no chunk after this time")
    s.add_argument("--hard-minutes", type=float, default=320, help="stop a running chunk after this time")
    s.add_argument("--max-chunks", type=int, default=20, help="per campaign")
    s.add_argument("--run-id", default="")
    s.add_argument("--out", required=True)
    s.set_defaults(func=cmd_range_audit)

    s = sub.add_parser("words-collect", help="check a run's words files against its result.json")
    s.add_argument("--result", required=True)
    s.add_argument("--zip", help="the words artifact (absent: every chunk is missing)")
    s.add_argument("--out", required=True)
    s.set_defaults(func=cmd_words_collect)

    s = sub.add_parser("words-spent", help="print the staged zips that sealed epochs no longer need")
    s.add_argument("zips", nargs="*")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.set_defaults(func=cmd_words_spent)

    s = sub.add_parser("words-pack", help="zip a directory of words files")
    s.add_argument("--dir", required=True)
    s.add_argument("--out", required=True)
    s.set_defaults(func=cmd_words_pack)

    s = sub.add_parser("words-unpack", help="unzip words files, keeping those that match their names")
    s.add_argument("zips", nargs="*")
    s.add_argument("--out", required=True)
    s.set_defaults(func=cmd_words_unpack)

    s = sub.add_parser("audit-queue", help="print the part numbers to run now (needs VOL_SECRET)")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.set_defaults(func=cmd_audit_queue)

    s = sub.add_parser("audit-record", help="store a natively run part (needs VOL_SECRET)")
    s.add_argument("--campaign", required=True)
    s.add_argument("--ledger", required=True)
    s.add_argument("--R", type=int, required=True)
    s.add_argument("--stdout", required=True)
    s.add_argument("--stderr", required=True)
    s.add_argument("--exit", type=int, required=True)
    s.add_argument("--run-id", required=True)
    s.set_defaults(func=cmd_audit_record)

    s = sub.add_parser("attest-commit", help="print the source commit of a verified attestation")
    s.add_argument("--result", required=True)
    s.add_argument("--attestation", required=True, help="output of gh attestation verify --format json")
    s.set_defaults(func=cmd_attest_commit)

    s = sub.add_parser("attest-collect", help="verify one fork run and record its parts as trusted")
    s.add_argument("--campaign", required=True)
    s.add_argument("--expected-campaign", help="expected campaign id (from controller, never from unverified result.json)")
    s.add_argument("--ledger", required=True)
    s.add_argument("--result", required=True)
    s.add_argument("--attestation", required=True)
    s.add_argument("--compare", help="output of the compare API for S...main (its status field is used)")
    s.add_argument("--compare-min", help="output of the compare API for min_commit...S (its status field is used)")
    s.add_argument("--fork", required=True)
    s.add_argument("--run-id", required=True)
    s.add_argument("--assignment", required=True)
    s.add_argument("--wus", required=True, help="the work units the controller gave this assignment, comma separated")
    s.add_argument("--out", required=True, help="file for the outcome JSON")
    s.set_defaults(func=cmd_attest_collect)

    return p


def main(argv: list[str] | None = None) -> int:
    a = build_parser().parse_args(argv)
    try:
        return a.func(a)
    except MissingSecret as e:
        print(f"error: {e}", file=sys.stderr)
        return 2
    except (ValueError, OSError, KeyError) as e:
        print(f"error: {e}", file=sys.stderr)
        return 1
