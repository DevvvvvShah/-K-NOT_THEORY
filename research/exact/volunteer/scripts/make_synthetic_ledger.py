#!/usr/bin/env python3
"""Make a SYNTHETIC range-mode bundle at small N from real u2rs and check42 output.

The search output is real; the campaign, the accounts, the run ids and the attestation are invented,
so the bundle is a test input for verify_paper_bundle.py and paper_tables.py and nothing else. Each
chunk is run the way the range step of vol-run.yml runs it and recorded with volunteer.attest.collect.

    python3 make_synthetic_ledger.py --u2rs U2RS --check42 CHECK42 --n 28 --chunks 6 --out DIR

writes DIR/campaign.json, DIR/ledger/SYNTHETIC-N<N>/, DIR/words/<sha>.txt and, when zstd is
installed, DIR/archives/epoch-NNNN-words.bin.zst.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import io
import json
import re
import shutil
import subprocess
import sys
from pathlib import Path

_HERE = Path(__file__).resolve()
_PY_ROOT = _HERE.parents[1] / "py"
if str(_PY_ROOT) not in sys.path:
    sys.path.insert(0, str(_PY_ROOT))

from volunteer import attest, campaign as camp, cli, epochs  # noqa: E402
from volunteer.ledger import Ledger  # noqa: E402
from volunteer.targets import read_targets  # noqa: E402

TARGETS_LEAN = _HERE.parents[2] / "lean44" / "L42" / "Targets.lean"
COMMIT = "0" * 40  # not a real commit: the bundle is synthetic
REPO = "synthetic/synthetic"


def _sha(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def _last(pattern: str, text: str) -> str:
    found = re.findall(pattern, text)
    return found[-1] if found else "0"


def _first(pattern: str, text: str) -> str:
    found = re.findall(pattern, text)
    return found[0] if found else "0"


def run_chunk(u2rs: Path, check42: Path, n: int, lo: int, hi: int, total: int, threads: int) -> tuple[dict, list[str]]:
    """One record of result.json["ranges"] and the words of the chunk."""
    p = subprocess.run(
        [str(u2rs), str(n), "--preset", "rcMain", "-range", str(lo), str(hi), "-perm", "affine-phi-v1",
         "-threads", str(threads)], capture_output=True, text=True, check=True)
    err = p.stderr
    if int(_last(r"total_tasks=(\d+)", err)) != total or int(_last(r"RANGE lo=\d+ hi=(\d+)", err)) != hi:
        raise RuntimeError(f"u2rs did not finish [{lo}, {hi}): {err.splitlines()[:1]}")
    nodes = _last(r"(?<![_a-z])nodes=(\d+)", err)
    gw = [_first(rf"{key}=(\d+)", err) for key in ("calls", "dead", "states")]
    c = subprocess.run(
        [str(check42), "--sep-range", str(n), str(lo), str(hi), str(total), "0", nodes, *gw],
        input=p.stdout, capture_output=True, text=True, check=True)
    targets = re.findall(r"^RESULT .* target=(\S+) ok=(true|false)$", c.stderr, re.M)
    ok_names = sorted(t for t, ok in targets if ok == "true")
    words = [ln for ln in c.stdout.splitlines() if ln.strip()]
    elapsed = int(_last(r"elapsed_s=(\d+)", err))
    witness = any(ok != "true" for _, ok in targets)
    rec = {
        "N": n, "P": 0, "lo": lo, "hi": hi, "exit": 0, "nodes": int(nodes), "elapsed_s": elapsed,
        "threads": threads, "core_s": elapsed * threads, "check42_s": 0.0,
        "gw_calls": int(gw[0]), "gw_dead": int(gw[1]), "gw_states": int(gw[2]),
        "perm": "affine-phi-v1", "perm_a": attest.affine_multiplier(total), "runner_cpu": "synthetic",
        "targets_count": len(ok_names),
        "targets_sha256": hashlib.sha256("\n".join(ok_names).encode()).hexdigest() if ok_names else "",
        "words_count": len(words), "words_sha256": _last(r"words_sha256=([0-9a-f]{64})", err),
        "stderr": c.stderr, "stdout": c.stdout if witness else "",
    }
    if witness:
        rec["words"] = words
    return rec, words


def _attestation(data: bytes, fork: str, run_id: str) -> list[dict]:
    """A stand-in for the output of `gh attestation verify`. It is not signed by anyone."""
    wf = f"https://github.com/{fork}/.github/workflows/vol-run.yml@refs/heads/main"
    return [{
        "verificationResult": {
            "statement": {"subject": [{"digest": {"sha256": hashlib.sha256(data).hexdigest()}}]},
            "signature": {"certificate": {
                "sourceRepositoryURI": f"https://github.com/{fork}", "buildConfigURI": wf,
                "buildSignerURI": wf, "runnerEnvironment": "github-hosted",
                "runInvocationURI": f"https://github.com/{fork}/actions/runs/{run_id}",
                "sourceRepositoryDigest": COMMIT}},
        },
        "attestation": {"bundle": {"synthetic": True, "run": run_id}},
    }]


def make(out: Path, u2rs: Path, check42: Path, n: int = 28, chunks: int = 6, epoch_size: int = 4,
         threads: int = 2) -> dict:
    u2rs, check42, out = u2rs.resolve(), check42.resolve(), out.resolve()
    count = subprocess.run([str(u2rs), str(n), "--preset", "rcMain", "-count-tasks", "-threads", "1"],
                           capture_output=True, text=True, check=True)
    total = int(_last(r"TASKS=(\d+)", count.stdout + count.stderr))
    cid = f"SYNTHETIC-N{n}"
    rel = lambda name: {"url": f"https://github.com/{REPO}/releases/download/synthetic/{name}"}
    c = camp.new(
        cid, N=n, P=0, wu_size=1, targets_lean=TARGETS_LEAN, repo=REPO, mode="range", total_tasks=total,
        runner={"source_commit": COMMIT, "min_commit": COMMIT, "max_jobs": 20, "assignment_wus": 1,
                "deadline_hours": 6, "perm": "affine-phi-v1",
                "u2rs": {**rel("u2rs"), "sha256": _sha(u2rs)},
                "check42": {**rel("check42"), "sha256": _sha(check42)}})
    if out.exists() and any(out.iterdir()):
        raise ValueError(f"{out} is not empty")
    words_dir, archives = out / "words", out / "archives"
    words_dir.mkdir(parents=True, exist_ok=True)
    camp.save(c, out / "campaign.json")
    ledger = Ledger(out / "ledger", cid)
    cuts = [total * i // chunks for i in range(chunks + 1)]
    for i, (lo, hi) in enumerate(zip(cuts, cuts[1:])):
        rec, words = run_chunk(u2rs, check42, n, lo, hi, total, threads)
        sha = rec["words_sha256"]
        if hashlib.sha256("".join(w + "\n" for w in sorted(words)).encode()).hexdigest() != sha:
            raise RuntimeError(f"[{lo}, {hi}): the words do not have the hash that u2rs printed")
        (words_dir / f"{sha}.txt").write_text("".join(w + "\n" for w in words), "ascii")
        account = f"synthetic-{i % 2 + 1}"
        fork, run_id, assignment = f"{account}/synthetic", str(i + 1), f"{i + 1:032x}"
        doc = {"v": 1, "campaign": cid, "assignment": assignment, "fork": fork, "run_id": run_id,
               "source_commit": COMMIT, "check42_sha256": _sha(check42), "u2rs_sha256": _sha(u2rs),
               "total_tasks": total, "perm": "affine-phi-v1", "perm_a": attest.affine_multiplier(total),
               "ranges": [rec]}
        data = json.dumps(doc).encode()
        res = attest.collect(c, ledger, result_bytes=data, attestation=_attestation(data, fork, run_id),
                             fork=fork, run_id=run_id, assignment=assignment, compare_status="identical",
                             min_status="identical", assigned_wus=[], assigned_ranges=[(lo, hi)],
                             expected_campaign=cid)
        if not res.accepted or res.ranges_accepted != [[lo, hi]]:
            raise RuntimeError(f"collect refused [{lo}, {hi}): {res.reason}")
    zstd = shutil.which("zstd") is not None
    sealed = epochs.seal_epoch_if_needed(ledger.dir, epoch_size=epoch_size,
                                         words_dir=words_dir if zstd else None,
                                         archive_dir=archives if zstd else None)
    (ledger.dir / "SYNTHETIC.txt").write_text(
        "Synthetic test data made by make_synthetic_ledger.py. No campaign ran.\n", "utf-8")
    with contextlib.redirect_stdout(io.StringIO()):  # transition prints the status
        rc = cli.main(["transition", "--campaign", str(out / "campaign.json"), "--ledger", str(out / "ledger"),
                       "--record-metrics"])
    if rc != 0:
        raise RuntimeError(f"transition exited with {rc}")
    return {"campaign": cid, "total_tasks": total, "chunks": chunks, "epochs": len(sealed),
            "ledger_dir": str(ledger.dir), "campaign_json": str(out / "campaign.json"),
            "archives": str(archives) if zstd else None}


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--u2rs", required=True, type=Path)
    p.add_argument("--check42", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    p.add_argument("--n", type=int, default=28)
    p.add_argument("--chunks", type=int, default=6)
    p.add_argument("--epoch-size", type=int, default=4)
    p.add_argument("--threads", type=int, default=2)
    a = p.parse_args()
    info = make(a.out, a.u2rs, a.check42, a.n, a.chunks, a.epoch_size, a.threads)
    print(json.dumps(info, indent=2), file=sys.stderr)


if __name__ == "__main__":
    main()
