"""Concurrent vol-collect runs against one local bare repository.

Each worker is a separate clone that runs the "check the result", "commit the ledger and push it" and
"seal Merkle epoch if needed" steps taken verbatim from .github/workflows/vol-collect.yml (so with
push_ledger.sh). The rows and attestations are invented; the ledger starts just below the 2000 rows
at which the seal step acts."""
from __future__ import annotations

import collections
import concurrent.futures
import gzip
import hashlib
import json
import os
import shutil
import unittest
from pathlib import Path

from tests.test_mission_de import SHA_A, SHA_B, SHA_C, _make_att, _make_range_campaign
from tests.test_workflows import GIT_ENV, PY, bash, git, step_script
from tests.util import TempDirCase
from volunteer import attest, campaign as camp, epochs

VOLUNTEER = "research/exact/volunteer"
BRANCH = "vol/ledger"
CID = "TEST-RANGE"
TOTAL = 4000
SEAL_AT = 2000  # hardcoded in the workflow


class CollectRace(TempDirCase):
    def seed(self, rows: int) -> None:
        """A bare remote whose campaign has `rows` unsealed rows, one task each: [i, i+1)."""
        self.remote = self.tmp / "remote.git"
        git(self.tmp, "init", "-q", "--bare", "-b", BRANCH, str(self.remote))
        seed = self.tmp / "seed"
        git(self.tmp, "clone", "-q", str(self.remote), str(seed))
        self.campaign = _make_range_campaign(total_tasks=TOTAL)
        camp.save(self.campaign, seed / VOLUNTEER / "campaigns" / CID / "campaign.json")
        ldir = seed / VOLUNTEER / "ledger" / CID
        ldir.mkdir(parents=True)
        (ldir / "active.ndjson").write_bytes(b"".join(
            epochs.canon_bytes({"lo": i, "hi": i + 1, "account": "seed", "nodes": 1}) + b"\n" for i in range(rows)))
        git(seed, "add", "-A")
        git(seed, "commit", "-q", "-m", "seed")
        git(seed, "push", "-q", "origin", f"HEAD:{BRANCH}")

    def worker(self, k: int, lo: int) -> dict:
        """A runner's workspace for one collect of the range [lo, lo+1): a fresh shallow clone."""
        W = self.tmp / f"w{k}"
        (W / "code" / "research" / "exact").mkdir(parents=True)
        (W / "code" / VOLUNTEER).symlink_to(PY.parent)
        git(self.tmp, "clone", "-q", "--depth", "1", "-b", BRANCH, f"file://{self.remote}", str(W / "ledger"))
        (W / "work" / "res").mkdir(parents=True)
        fork, run_id, assignment = f"user{k}/-K-NOT_THEORY", str(1000 + k), f"{k + 1:032x}"
        perm_a = attest.affine_multiplier(TOTAL)
        stderr = "".join(f"RESULT n=48 lo={lo} hi={lo + 1} total={TOTAL} target={t} ok=true\n" for t in ("8_1", "8_2"))
        doc = {"v": 1, "campaign": CID, "assignment": assignment, "fork": fork, "run_id": run_id,
               "source_commit": self.campaign.runner["source_commit"], "check42_sha256": SHA_A,
               "u2rs_sha256": SHA_B, "total_tasks": TOTAL, "perm": "affine-phi-v1", "perm_a": perm_a,
               "ranges": [{"N": 48, "P": 0, "lo": lo, "hi": lo + 1, "exit": 0, "nodes": 1, "words_count": 0,
                           "words_sha256": SHA_C, "stdout": "", "stderr": stderr}]}
        data = json.dumps(doc).encode()
        (W / "work" / "res" / "result.json").write_bytes(data)
        (W / "work" / "attestation.json").write_text(json.dumps(_make_att(data, fork, run_id)))
        for name in ("compare.json", "compare_min.json"):
            (W / "work" / name).write_text('{"status": "identical"}')
        return {**os.environ, **GIT_ENV, "GITHUB_WORKSPACE": str(W), "VOLUNTEER": VOLUNTEER, "FORK": fork,
                "RUN_ID": run_id, "ASSIGNMENT": assignment, "CAMPAIGN": CID, "WUS": f"{lo}:{lo + 1}",
                "PUSH_TRIES": "40", "PUSH_PAUSE": "0.05", "VOL_SECRET": ""}

    def step(self, env: dict, name: str) -> str:
        r = bash(step_script("vol-collect.yml", name), env, cwd=Path(env["GITHUB_WORKSPACE"]))
        self.assertEqual(r.returncode, 0, f"{name}: {r.stdout}{r.stderr}")
        return r.stdout

    def collect(self, env: dict) -> None:
        self.step(env, "check the result and write the ledger")
        outcome = json.loads((Path(env["GITHUB_WORKSPACE"]) / "work" / "outcome.json").read_text())
        self.assertTrue(outcome["accepted"], outcome)

    def publish(self, env: dict) -> None:
        self.step(env, "transition (state.json and status.json)")
        self.step(env, "commit the ledger and push it")
        self.step(env, "seal Merkle epoch if needed")

    def assert_ledger(self, want_los: set[int]) -> int:
        """Every expected row exactly once, one unbroken chain, status.json in step. Returns the epoch count."""
        d = self.tmp / "final"
        git(self.tmp, "clone", "-q", "-b", BRANCH, f"file://{self.remote}", str(d))
        ldir = d / VOLUNTEER / "ledger" / CID
        manifest = epochs._read_ndjson(ldir / "epochs" / "manifest.ndjson")
        rows = []
        for m in manifest:
            raw = gzip.decompress((ldir / "epochs" / f"epoch-{m['epoch']:04d}.ndjson.gz").read_bytes())
            rows += [json.loads(ln) for ln in raw.splitlines()]
        rows += epochs._read_ndjson(ldir / "active.ndjson")
        seen = collections.Counter(int(r["lo"]) for r in rows)
        dup = sorted(lo for lo, n in seen.items() if n > 1)
        self.assertEqual(len(dup), 0, f"{len(dup)} rows are in the ledger twice, e.g. lo={dup[:5]}")
        self.assertEqual(sorted(want_los - set(seen)), [], "rows lost")
        self.assertEqual(set(seen), want_los)
        epochs.verify_all_epochs(ldir)  # sequence numbers, prev hashes, header/gzip/Merkle hashes
        status = json.loads((ldir / "status.json").read_text())
        self.assertEqual(status["total_chunks"], len(want_los))
        self.assertEqual(status["head_epoch_sha256"], manifest[-1]["epoch_sha256"] if manifest else epochs.GENESIS_PREV)
        return len(manifest)


@unittest.skipUnless(shutil.which("jq") and shutil.which("git"), "needs git and jq")
class TestConcurrentCollect(CollectRace):
    def test_concurrent_collects_without_a_seal(self) -> None:
        self.seed(10)
        envs = [self.worker(k, 10 + k) for k in range(6)]  # all from the same tip
        for env in envs:
            self.collect(env)
        with concurrent.futures.ThreadPoolExecutor(len(envs)) as pool:
            list(pool.map(self.publish, envs))
        self.assertEqual(self.assert_ledger(set(range(16))), 0)

    def test_concurrent_collects_across_the_seal_threshold(self) -> None:
        """Appends, pushes and seals all race: some runs push after another has sealed."""
        self.seed(SEAL_AT - 3)
        envs = [self.worker(k, SEAL_AT - 3 + k) for k in range(8)]
        for env in envs:
            self.collect(env)
        with concurrent.futures.ThreadPoolExecutor(len(envs)) as pool:
            list(pool.map(self.publish, envs))
        self.assertEqual(self.assert_ledger(set(range(SEAL_AT + 5))), 1)

    def test_concurrent_seal_steps(self) -> None:
        """All appends are on the branch before the seal steps race each other."""
        self.seed(SEAL_AT - 3)
        envs = [self.worker(k, SEAL_AT - 3 + k) for k in range(5)]
        for env in envs:
            self.collect(env)
            self.step(env, "transition (state.json and status.json)")
            self.step(env, "commit the ledger and push it")
        with concurrent.futures.ThreadPoolExecutor(len(envs)) as pool:
            list(pool.map(lambda e: self.step(e, "seal Merkle epoch if needed"), envs))
        self.assertEqual(self.assert_ledger(set(range(SEAL_AT + 2))), 1)

    def test_collect_that_started_before_a_seal(self) -> None:
        """The second run cloned before the first one sealed: its push is refused and it is replayed."""
        self.seed(SEAL_AT - 1)
        early, late = self.worker(0, SEAL_AT - 1), self.worker(1, SEAL_AT)
        self.collect(late)
        self.collect(early)
        self.publish(early)  # appends row 2000 and seals epoch 1
        self.publish(late)
        self.assertEqual(self.assert_ledger(set(range(SEAL_AT + 1))), 1)


if __name__ == "__main__":
    unittest.main()
