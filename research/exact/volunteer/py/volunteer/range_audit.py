"""The random audit of range campaigns (vol-audit.yml): run recorded chunks again and compare.

The chunks are run by u2rs built here from the campaign's runner.source_commit with overflow checks
on, not by the fleet's binary: a wrapped integer then stops the run (exit status != 0) instead of
going unnoticed.  Same preset, split, permutation and range as the campaign, so words_sha256, the
number of words and the node count must be those of the ledger row.  The checks take 2.0 to 2.3 times
the CPU time (N = 36, measured).  No secret is needed.
"""
from __future__ import annotations

import gzip
import json
import os
import random
import re
import subprocess
import sys
import tempfile
import time
from pathlib import Path

from volunteer import audit
from volunteer.campaign import Campaign
from volunteer.ledger import Ledger

U2RS_DIR = "research/exact/u2rs"
RUSTFLAGS = "-C overflow-checks=on"
PRESETS = ("rcMain", "rcPlane", "rcFull", "rcFast")


def all_rows(ledger_dir: Path) -> list[dict]:
    """Every chunk of a campaign: sealed epochs (with their number under "_epoch") and unsealed rows."""
    rows: list[dict] = []
    for p in sorted((ledger_dir / "epochs").glob("epoch-*.ndjson.gz")):
        n = int(p.name.split("-")[1].split(".")[0])
        rows += [dict(json.loads(ln), _epoch=n) for ln in gzip.decompress(p.read_bytes()).splitlines() if ln.strip()]
    for name in ("ranges.ndjson", "active.ndjson"):
        rows += Ledger._read_ndjson(ledger_dir / name)
    return rows


def choose(c: Campaign, ledger: Ledger, limit: int, seed: int | None = None) -> list[tuple[str, dict]]:
    """Chunks of the pinned binary that were not audited yet, in the order they are run.  The time may
    end before the list does, so random chunks (weighted by nodes) alternate with the conspicuous ones."""
    pin = ((c.runner or {}).get("u2rs") or {}).get("sha256")
    rows = [r for r in all_rows(ledger.dir) if not r.get("u2rs_sha256") or r["u2rs_sha256"] == pin]
    seen = {(int(a["lo"]), int(a["hi"]), str(a.get("orig_words_sha256"))) for a in ledger.audits()}
    picked = audit.select_range_audit_sample(rows, rate=limit / max(1, len(rows)), already_audited=seen, seed=seed)
    rand = [p for p in picked if p[0] == "pps"]
    odd = [p for p in picked if p[0] != "pps"]
    random.Random(seed).shuffle(odd)
    out: list[tuple[str, dict]] = []
    while (rand or odd) and len(out) < limit:
        for part in (rand, odd):
            if part:
                out.append(part.pop(0))
    return out[:limit]


def build(repo: Path, commit: str, out: Path) -> Path:
    """u2rs of `commit` with overflow checks, built from a clean copy of its sources."""
    binary = out / commit / U2RS_DIR / "target" / "release" / "u2rs"
    if binary.exists():
        return binary
    src = out / commit
    src.mkdir(parents=True, exist_ok=True)
    if subprocess.run(["git", "cat-file", "-e", f"{commit}^{{commit}}"], cwd=repo, stderr=subprocess.DEVNULL).returncode:
        subprocess.run(["git", "fetch", "-q", "--depth", "1", "origin", commit], cwd=repo, check=True)
    tar = subprocess.run(["git", "archive", commit, U2RS_DIR], cwd=repo, check=True, stdout=subprocess.PIPE).stdout
    subprocess.run(["tar", "-x", "-C", str(src)], input=tar, check=True)
    subprocess.run(["cargo", "build", "--release", "--locked"], cwd=src / U2RS_DIR, check=True,
                   env=dict(os.environ, RUSTFLAGS=RUSTFLAGS))
    return binary


def command(c: Campaign, binary: Path, row: dict, threads: int) -> list[str]:
    r = c.runner or {}
    preset = r.get("preset") or ("rcPlane" if c.P == 1 else "rcMain")
    if preset not in PRESETS:
        raise ValueError(f"unsupported preset {preset!r}")
    cmd = [str(binary), str(c.N), "--preset", preset, "-threads", str(threads),
           "-perm", str(row.get("perm") or "identity"), "-range", str(row["lo"]), str(row["hi"])]
    return cmd + (["-split", str(int(r["split"]))] if r.get("split") is not None else [])


def rerun(c: Campaign, binary: Path, row: dict, threads: int, timeout: float) -> dict | None:
    """{"exit", "words_sha256", "nodes", "words_count", "stderr"} of the chunk, or None if time ran out."""
    with tempfile.TemporaryFile() as out:
        try:
            p = subprocess.run(command(c, binary, row, threads), stdout=out, stderr=subprocess.PIPE, timeout=timeout)
        except subprocess.TimeoutExpired:
            return None
        out.seek(0)
        n_words = sum(1 for _ in out)
    err = p.stderr.decode("utf-8", "replace")
    m = re.search(r"^RANGE lo=(\d+) hi=(\d+) .*?\bnodes=(\d+) words_sha256=([0-9a-f]{64})", err, re.M)
    ok = p.returncode == 0 and m is not None and (int(m[1]), int(m[2])) == (int(row["lo"]), int(row["hi"]))
    return {"exit": p.returncode, "words_sha256": m[4] if ok else "", "nodes": int(m[3]) if ok else 0,
            "words_count": n_words if ok else 0, "stderr": err}


def run(campaigns: list[Campaign], ledger_root: Path, repo: Path, work: Path, *, minutes: float, hard_minutes: float,
        max_chunks: int, threads: int = 4, run_id: str = "", seed: int | None = None) -> dict:
    """Audit the campaigns one after the other; each gets an equal part of the time that is left.  No chunk is
    started after `minutes`; one that runs at `hard_minutes` is stopped and not counted.
    {"checked": {id: n}, "bad": {id: n}, "errors": [..]}: bad counts mismatches and stopped runs."""
    t0 = time.monotonic()
    spent = lambda: (time.monotonic() - t0) / 60
    res: dict = {"checked": {}, "bad": {}, "errors": []}
    say = lambda msg: print(msg, file=sys.stderr, flush=True)
    for i, c in enumerate(campaigns):
        until = spent() + max(0.0, minutes - spent()) / (len(campaigns) - i)
        ledger = Ledger(ledger_root, c.id)
        sample = choose(c, ledger, max_chunks, seed)
        if not sample:
            say(f"range audit {c.id}: no chunk of the pinned binary to audit")
            continue
        try:
            binary = build(repo, c.runner["source_commit"], work)
            command(c, binary, sample[0][1], threads)
        except (subprocess.CalledProcessError, OSError, ValueError) as e:
            res["errors"].append(f"{c.id}: {e}")
            continue
        for k, (stratum, row) in enumerate(sample):
            if spent() >= until and (k > 0 or spent() >= minutes):
                break
            where = f"{c.id} [{row['lo']}, {row['hi']})"
            start = time.monotonic()
            got = rerun(c, binary, row, threads, max(1.0, (hard_minutes - spent()) * 60))
            if got is None:
                say(f"range audit {where}: stopped, the time is over (not counted)")
                break
            rec = audit.record_range_audit(
                c, ledger, row, stratum=stratum, audit_words_sha256=got["words_sha256"], audit_nodes=got["nodes"],
                audit_words_count=got["words_count"], audit_run_id=run_id, epoch=row.get("_epoch"),
                audit_exit=got["exit"], audit_build=f"{c.runner['source_commit']} {RUSTFLAGS}")
            res["checked"][c.id] = res["checked"].get(c.id, 0) + 1
            if rec["match"]:
                say(f"range audit OK {where} {stratum}, {time.monotonic() - start:.0f} s")
            else:
                res["bad"][c.id] = res["bad"].get(c.id, 0) + 1
                say(f"range audit FAILED {where}: exit {got['exit']}, words {got['words_sha256'] or '-'} (ledger "
                    f"{row.get('words_sha256')}), nodes {got['nodes']} (ledger {row.get('nodes')})\n{got['stderr'][-2000:]}")
    return res
