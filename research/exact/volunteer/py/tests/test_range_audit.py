"""The range audit end to end: the steps of vol-audit.yml with real git and a fake cargo, without VOL_SECRET."""
import json
import os
import shutil
import unittest
from pathlib import Path

from tests.test_mission_de import SHA_B, _make_range_campaign
from tests.test_workflows import GIT_ENV, PY, bash, git, step_script
from tests.util import TempDirCase
from volunteer import campaign as camp, epochs, range_audit, words_archive

VOLUNTEER = "research/exact/volunteer"
U2RS = "research/exact/u2rs"

# The "build": a u2rs that knows the words of every task (one word per even task, 10 nodes per task).
FAKE_CARGO = r"""#!/bin/bash
echo "cargo $* | $RUSTFLAGS | $(cat src/main.rs)" >> "$CARGO_LOG"
mkdir -p target/release
cat > target/release/u2rs <<'PY'
#!/usr/bin/env python3
import hashlib, sys
a = sys.argv
lo, hi = int(a[a.index("-range") + 1]), int(a[a.index("-range") + 2])
assert a[1:4] == ["48", "--preset", "rcFast"] and a[a.index("-split") + 1] == "10" and a[a.index("-perm") + 1] == "affine-phi-v1", a
if lo <= 70 < hi:
    sys.stderr.write("thread panicked at search.rs: attempt to add with overflow\n"); sys.exit(134)
words = "".join("ewns%04d\n" % t for t in range(lo, hi) if t % 2 == 0)
sys.stdout.write(words)
print("RANGE lo=%d hi=%d target_hi=%d total_tasks=100 elapsed_s=0 nodes=%d words_sha256=%s perm=affine-phi-v1 perm_a=61" % (
    lo, hi, hi, 10 * (hi - lo), hashlib.sha256(words.encode()).hexdigest()), file=sys.stderr)
PY
chmod +x target/release/u2rs
"""


def row(lo: int, hi: int, **over) -> dict:
    words = ["ewns%04d" % t for t in range(lo, hi) if t % 2 == 0]
    return {"lo": lo, "hi": hi, "account": "a", "fork": "a/k", "run_id": "1", "perm": "affine-phi-v1", "u2rs_sha256": SHA_B,
            "words_sha256": words_archive.words_sha256(words), "words_count": len(words), "nodes": 10 * (hi - lo), **over}


@unittest.skipUnless(shutil.which("jq"), "needs jq")
class RangeAudit(TempDirCase):
    def setUp(self):
        super().setUp()
        # our repository: the sources of u2rs, then a later main that has others
        src = self.tmp / "src"
        git(self.tmp, "init", "-q", "-b", "main", str(src))
        (src / U2RS / "src").mkdir(parents=True)
        (src / U2RS / "src" / "main.rs").write_text("pinned")
        git(src, "add", "-A"), git(src, "commit", "-q", "-m", "pinned")
        self.commit = git(src, "rev-parse", "HEAD").stdout.strip()
        (src / U2RS / "src" / "main.rs").write_text("newer")
        git(src, "commit", "-qam", "newer")
        git(src, "config", "uploadpack.allowAnySHA1InWant", "true")
        self.src = src

    def ledger(self, sealed: list, active: list, legacy: list = ()):
        c = _make_range_campaign(total_tasks=100)
        c.runner.update(source_commit=self.commit, preset="rcFast", split=10)
        self.remote = self.tmp / "ledger.git"
        git(self.tmp, "init", "-q", "--bare", "-b", "vol/ledger", str(self.remote))
        seed = self.tmp / "seed"
        git(self.tmp, "clone", "-q", str(self.remote), str(seed))
        camp.save(c, seed / VOLUNTEER / "campaigns" / c.id / "campaign.json")
        d = seed / VOLUNTEER / "ledger" / c.id
        d.mkdir(parents=True)
        dump = lambda name, rows: (d / name).write_text("".join(json.dumps(r) + "\n" for r in rows))
        if sealed:
            dump("active.ndjson", sealed)
            epochs.seal_epoch_if_needed(d, epoch_size=len(sealed))
        dump("active.ndjson", active)
        if legacy:
            dump("ranges.ndjson", legacy)
        git(seed, "add", "-A"), git(seed, "commit", "-q", "-m", "seed"), git(seed, "push", "-q", "origin", "HEAD:vol/ledger")

    def audit(self) -> tuple:
        """Run the steps of the job; (exit status of the last one, audits.ndjson, status.json, alerts)."""
        W = self.tmp / "run"
        W.mkdir()
        git(self.tmp, "clone", "-q", "--depth", "1", f"file://{self.src}", str(W / "code"))
        (W / "code" / VOLUNTEER).mkdir(parents=True)
        (W / "code" / VOLUNTEER / "py").symlink_to(PY)
        git(self.tmp, "clone", "-q", "--depth", "1", "-b", "vol/ledger", f"file://{self.remote}", str(W / "ledger"))
        tools = self.tmp / "tools"
        tools.mkdir()
        (tools / "cargo").write_text(FAKE_CARGO)
        (tools / "curl").write_text(f'#!/bin/bash\ncat work/alert.json >> {self.tmp}/alerts\n')
        for t in tools.iterdir():
            t.chmod(0o755)
        env = {**os.environ, **GIT_ENV, "PATH": f"{tools}:{os.environ['PATH']}", "CARGO_LOG": str(self.tmp / "cargo.log"),
               "GITHUB_OUTPUT": str(self.tmp / "out"), "GITHUB_RUN_ID": "77", "IN_CAMPAIGN": "", "IN_MAX_MIN": "", "IN_MAX_CHUNKS": "",
               "CONTROLLER_URL": "https://c.example", "TOKEN": "t"}
        env.pop("VOL_SECRET", None)
        for name in ("run random chunks of the open range campaigns again", "record the audits", "tell the controller about a chunk that failed"):
            r = bash(step_script("vol-audit.yml", name), env, cwd=W)
            self.assertEqual(r.returncode, 0, f"{name}: {r.stdout}{r.stderr}")
        code = (self.tmp / "out").read_text().strip().split("=")[1]
        r = bash(step_script("vol-audit.yml", "fail if a chunk failed"), {**env, "CODE": code}, cwd=W)
        final = self.tmp / "final"
        git(self.tmp, "clone", "-q", "-b", "vol/ledger", f"file://{self.remote}", str(final))
        d = final / VOLUNTEER / "ledger" / "TEST-RANGE"
        alerts = self.tmp / "alerts"
        return (r.returncode, epochs._read_ndjson(d / "audits.ndjson"), json.loads((d / "status.json").read_text()),
                alerts.read_text() if alerts.exists() else "")

    def test_sealed_unsealed_and_legacy_rows_are_audited_with_the_checked_build(self):
        self.ledger([row(0, 10), row(10, 20)], [row(20, 30)], [row(30, 40)])
        code, audits, status, alerts = self.audit()
        self.assertEqual(code, 0)
        self.assertEqual((self.tmp / "cargo.log").read_text(), "cargo build --release --locked | -C overflow-checks=on | pinned\n")
        self.assertTrue(audits and all(a["match"] for a in audits), audits)
        self.assertEqual((status["chunks_audited"], status["audit_mismatches"], alerts), (len(audits), 0, ""))
        self.assertIn("overflow-checks=on", audits[0]["audit_build"])

    def test_every_kind_of_row_can_be_chosen(self):
        self.ledger([row(0, 10), row(10, 20)], [row(20, 30)], [row(30, 40)])
        c = camp.load(self.tmp / "seed" / VOLUNTEER / "campaigns" / "TEST-RANGE" / "campaign.json")
        from volunteer.ledger import Ledger
        ledger = Ledger(self.tmp / "seed" / VOLUNTEER / "ledger", c.id)
        picked = {r["lo"] for s in range(40) for _, r in range_audit.choose(c, ledger, 1, s)}
        self.assertEqual(picked, {0, 10, 20, 30})

    def test_another_answer_fails_the_job_and_reaches_the_controller(self):
        for over in ({"words_sha256": "c" * 64}, {"nodes": 99}):
            with self.subTest(over):
                self.ledger([], [row(0, 10, **over)])
                code, audits, status, alerts = self.audit()
                self.assertEqual((code, [a["match"] for a in audits], status["audit_mismatches"]), (1, [False], 1))
                self.assertEqual(json.loads(alerts), {"audit": {"campaign": "TEST-RANGE", "mismatches": 1}})
            for p in ("run", "seed", "final", "tools", "ledger.git"):
                shutil.rmtree(self.tmp / p)
            for p in ("alerts", "out"):
                (self.tmp / p).unlink()

    def test_an_overflow_fails_the_job(self):
        self.ledger([], [row(65, 75)])
        code, audits, status, alerts = self.audit()
        self.assertEqual((code, audits[0]["match"], audits[0]["audit_exit"], status["audit_mismatches"]), (1, False, 134, 1))
        self.assertTrue(alerts)

    def test_time_over_is_no_failure(self):
        c = _make_range_campaign(total_tasks=100)
        slow = self.tmp / "slow"
        slow.write_text("#!/bin/sh\nexec sleep 30\n")
        slow.chmod(0o755)
        self.assertIsNone(range_audit.rerun(c, slow, row(0, 10), 1, 0.2))


if __name__ == "__main__":
    unittest.main()
