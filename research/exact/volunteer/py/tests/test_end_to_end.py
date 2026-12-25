"""A small campaign from the first dispatch to the words archive: the real Worker (controller/devserver.mjs), and the
shell steps of vol-run.yml and vol-collect.yml as they are.  Only GitHub, the binaries and the signature are fakes."""
import json
import os
import shutil
import subprocess
import time
import unittest
import zipfile
from pathlib import Path

from tests.test_mission_de import COMMIT, _make_att, _make_range_campaign
from tests.test_push_concurrency import BRANCH, FAKE_GH, VOLUNTEER
from tests.test_workflows import GIT_ENV, PY, bash, git, step_script
from tests.util import TempDirCase
from volunteer import campaign as camp, epochs, words_archive

TOTAL = 150
FORKS = ("alice/-K-NOT_THEORY", "bob/-K-NOT_THEORY")

# u2rs with one thread, 0.02 s a task and a word for every third one; it stops at -max-secs like the real one.
# Task 40 is a heavy one.
FAKE_U2RS = """#!/usr/bin/env python3
import hashlib, os, sys, time
a = sys.argv
lo, hi, lim = int(a[a.index("-range") + 1]), int(a[a.index("-range") + 2]), int(a[a.index("-max-secs") + 1])
assert a[a.index("-threads") + 1] == "1", a
t0, t, words = time.monotonic(), lo, []
while t < hi and (t == lo or time.monotonic() - t0 < lim):
    time.sleep(float(os.environ.get("HEAVY_S", "2")) if t == 40 else float(os.environ.get("TASK_S", "0.02")))
    if t % 3 == 0:
        words.append("".join("ewnsud"[(t // 6 ** i) % 6] for i in range(48)))
    t += 1
words.sort()
sys.stdout.write("".join(w + "\\n" for w in words))
s = sum(int.from_bytes(hashlib.sha256(w.encode()).digest(), "big") for w in words) % 2 ** 256
print("RANGE lo=%d hi=%d target_hi=%d total_tasks=150 elapsed_s=%d nodes=%d words_sha256=%s perm=affine-phi-v1 perm_a=%s prefix_nodes=1 words_sum256=%064x"
      % (lo, t, hi, time.monotonic() - t0, 7 * (t - lo), hashlib.sha256("".join(w + "\\n" for w in words).encode()).hexdigest(), "PERM_A", s), file=sys.stderr)
"""
FAKE_CHECK42 = """#!/bin/bash
# --sep-range N lo hi total ...
cat
for t in 8_1 8_2; do echo "RESULT n=$2 lo=$3 hi=$4 total=$5 target=$t ok=true" >&2; done
"""


@unittest.skipUnless(shutil.which("node") and shutil.which("jq") and shutil.which("zstd") and shutil.which("curl"),
                     "needs node, jq, zstd and curl")
class EndToEnd(TempDirCase):
    def setUp(self):
        super().setUp()
        from volunteer.attest import affine_multiplier
        self.perm_a = affine_multiplier(TOTAL)
        self.led = self.tmp / "led"
        self.led.mkdir()
        # binaries and campaign
        self.bin = self.tmp / "bin"
        self.bin.mkdir()
        sha = {}
        for name, text in (("u2rs", FAKE_U2RS.replace("PERM_A", str(self.perm_a))), ("check42", FAKE_CHECK42)):
            (self.bin / name).write_text(text)
            sha[name] = subprocess.run(["sha256sum", str(self.bin / name)], capture_output=True, text=True).stdout[:64]
            (self.bin / f"{name}.sha256").write_text(sha[name] + "\n")
        self.c = _make_range_campaign(total_tasks=TOTAL)
        self.c.runner["u2rs"]["sha256"], self.c.runner["check42"]["sha256"] = sha["u2rs"], sha["check42"]
        camp.save(self.c, self.led / "campaign.json")
        # the ledger branch
        self.remote = self.tmp / "remote.git"
        git(self.tmp, "init", "-q", "--bare", "-b", BRANCH, str(self.remote))
        seed = self.tmp / "seed"
        git(self.tmp, "clone", "-q", str(self.remote), str(seed))
        camp.save(self.c, seed / VOLUNTEER / "campaigns" / self.c.id / "campaign.json")
        subprocess.run(["python3", "-I", str(PY / "vol_cli.py"), "transition", "--campaign",
                        str(seed / VOLUNTEER / "campaigns" / self.c.id / "campaign.json"), "--ledger", str(seed / VOLUNTEER / "ledger")],
                       check=True, capture_output=True)
        git(seed, "add", "-A"), git(seed, "commit", "-q", "-m", "seed"), git(seed, "push", "-q", "origin", f"HEAD:{BRANCH}")
        shutil.copy(seed / VOLUNTEER / "ledger" / self.c.id / "status.json", self.led / "status.json")
        # the controller
        self.server = subprocess.Popen(["node", "--no-warnings", str(PY.parent / "controller" / "devserver.mjs"), str(self.led)],
                                       stdout=subprocess.PIPE, text=True)
        self.addCleanup(self.stop)
        self.url = f"http://127.0.0.1:{self.server.stdout.readline().strip()}"
        # curl reaches it under the addresses of the workflow; gh is the fake of test_push_concurrency
        self.tools = self.tmp / "tools"
        self.tools.mkdir()
        (self.tools / "curl").write_text(f"""#!/bin/bash
args=()
for x in "$@"; do
  x="${{x/#https:\\/\\/c.example/{self.url}}}"
  case "$x" in https://t.example/*) x="{self.url}/test/token?repo=$FORK";; esac
  args+=("$x")
done
exec {shutil.which("curl")} --noproxy '*' "${{args[@]}}"
""")
        (self.tools / "gh").write_text(FAKE_GH)
        for t in self.tools.iterdir():
            t.chmod(0o755)
        (self.tmp / "gh").mkdir()
        self.env = {**os.environ, **GIT_ENV, "PATH": f"{self.tools}:{os.environ['PATH']}", "CONTROLLER": "https://c.example",
                    "ACTIONS_ID_TOKEN_REQUEST_URL": "https://t.example/?x=1", "ACTIONS_ID_TOKEN_REQUEST_TOKEN": "t",
                    "OURS": "chai314/-K-NOT_THEORY", "VOLUNTEER": VOLUNTEER, "FAKE_GH": str(self.tmp / "gh"), "GH_TOKEN": "t",
                    "FORK_TOKEN": "t", "VOL_SECRET": "", "PUSH_PAUSE": "0.05"}

    def stop(self):
        self.server.kill()
        self.server.wait()
        self.server.stdout.close()

    def api(self, method, path):
        r = subprocess.run([shutil.which("curl"), "--noproxy", "*", "-sS", "-X", method, self.url + path], capture_output=True, text=True, check=True)
        return json.loads(r.stdout)

    def step(self, wf, name, env, cwd):
        r = bash(step_script(wf, name), {**self.env, **env}, cwd=cwd)
        self.assertEqual(r.returncode, 0, f"{wf}: {name}: {r.stdout[-3000:]}{r.stderr[-3000:]}")
        return r

    def start_run(self, fork, inputs, **more):
        """The build job, then the VMs side by side: [(directory, process)]."""
        d = self.tmp / f"run-{fork.split('/')[0]}"
        d.mkdir()
        env = {"FORK": fork, "ASSIGNMENT": inputs["assignment"], "MODE": "range", "GITHUB_OUTPUT": str(d / "out")}
        (d / "out").write_text("")
        self.step("vol-run.yml", "tell the controller that the build is done", env, d)
        self.assertIn("claim_mode=1", (d / "out").read_text())
        tasks = sum(int(t.split(":")[1]) - int(t.split(":")[0]) for t in inputs["wus"].split(","))
        vms = []
        for i in range(min(3, (tasks + 3) // 4)):     # three VMs are enough here
            w = d / f"vm{i}"
            w.mkdir()
            shutil.copytree(self.bin, w / "bin")
            e = {**self.env, **env, "N": "48", "P": "0", "M": "16384", "USE_U2RS": "1", "TOTAL_TASKS": str(TOTAL), "PERM": "affine-phi-v1",
                 "PRESET": "rcFast", "SPLIT": "", "CLAIM_MODE": "1", "PARTS": inputs["wus"].replace(",", " "), "VM_IDX": str(i), "POLL_S": "1", **more}
            log = open(w / "log", "w")
            vms.append((w, subprocess.Popen(["bash", "-c", step_script("vol-run.yml", "verify and run the parts")], env=e, cwd=w, stdout=log, stderr=log)))
            log.close()
        return d, vms

    def finish_run(self, fork, inputs, d, vms, run_id):
        """The result job; returns result.json and leaves the words artifact where the fake gh finds it."""
        res = d / "result"
        res.mkdir()
        shutil.copytree(self.bin, res / "bin")
        words = zipfile.ZipFile(self.tmp / "gh" / "words.zip", "w")
        names = set()
        for i, (w, p) in enumerate(vms):
            self.assertEqual(p.wait(timeout=90), 0, (w / "log").read_text()[-3000:])
            shutil.copytree(w / "out", res / "parts" / f"parts-{i}")
            for f in (w / "words").glob("*.txt"):
                if f.name not in names:
                    names.add(f.name)
                    words.write(f, f.name)
        words.close()
        self.step("vol-run.yml", "build result.json", {
            "ASSIGNMENT": inputs["assignment"], "CAMPAIGN": self.c.id, "WUS": json.dumps(inputs["wus"].split(",")), "MODE": "range",
            "TOTAL_TASKS": str(TOTAL), "PERM": "affine-phi-v1", "PRESET": "rcFast", "SOURCE_COMMIT": COMMIT, "FORK": fork, "RUN_ID": run_id}, res)
        return res / "result.json"

    def collect(self, fork, result, run_id, assignment):
        """The steps of vol-collect with the ranges that the controller has for the assignment."""
        a = next(x for x in self.api("GET", "/test/state")["assignments"] if x["id"] == assignment)
        out = subprocess.run(["node", "--no-warnings", "--input-type=module", "-e",
                              f"import {{collectable}} from '{PY.parent}/controller/lib/alloc.mjs'; console.log(collectable({json.dumps(a)}).join(','))"],
                             capture_output=True, text=True, check=True).stdout.strip()
        W = self.tmp / f"collect-{run_id}"
        (W / "code" / "research" / "exact").mkdir(parents=True)
        (W / "code" / VOLUNTEER).symlink_to(PY.parent)
        git(self.tmp, "clone", "-q", "--depth", "1", "-b", BRANCH, f"file://{self.remote}", str(W / "ledger"))
        (W / "work" / "res").mkdir(parents=True)
        shutil.copy(result, W / "work" / "res" / "result.json")
        (W / "work" / "attestation.json").write_text(json.dumps(_make_att(result.read_bytes(), fork, run_id)))
        for name in ("compare.json", "compare_min.json"):
            (W / "work" / name).write_text('{"status": "identical"}')
        env = {"GITHUB_WORKSPACE": str(W), "FORK": fork, "RUN_ID": run_id, "ASSIGNMENT": assignment, "CAMPAIGN": self.c.id, "WUS": out,
               "GITHUB_OUTPUT": str(W / "out"), "IN_FORK": fork, "IN_RUN": run_id, "IN_ASSIGNMENT": assignment, "IN_CAMPAIGN": self.c.id, "IN_WUS": out,
               "CONTROLLER_URL": "https://c.example", "TOKEN": "c", "JOB_STATUS": "success"}
        for name in ("check the inputs", "check the result and write the ledger", "transition (state.json and status.json)",
                     "check the words files and stage them", "commit the ledger and push it", "seal Merkle epoch if needed"):
            self.step("vol-collect.yml", name, env, W)
        self.assertTrue(json.loads((W / "work" / "outcome.json").read_text())["accepted"], (W / "work" / "outcome.json").read_text())
        shutil.copy(W / "ledger" / VOLUNTEER / "ledger" / self.c.id / "status.json", self.led / "status.json")
        self.step("vol-collect.yml", "report the outcome to the controller", env, W)

    def test_a_lane_stuck_in_a_long_task_is_stopped_and_gives_back_the_rest(self):
        self.api("POST", f"/test/fork?repo={FORKS[0]}")
        self.api("POST", "/test/pass")
        d = self.api("GET", "/test/state")["dispatches"][0]
        run, vms = self.start_run(FORKS[0], d["inputs"], HEAVY_S="60", TEST_SOFT_S="14", TEST_HARD_S="18")
        result = self.finish_run(FORKS[0], d["inputs"], run, vms, "900")
        ranges = json.loads(result.read_text())["ranges"]
        done = {t for r in ranges for t in range(r["lo"], r["hi"])}
        self.assertNotIn(40, done)
        self.assertTrue(done)          # how many depends on the machine
        # all that was given out was done or came back, so the collector accepts the result
        a = self.api("GET", "/test/state")["assignments"][0]
        order = [t for tok in json.loads(a["wus"]) for t in range(*map(int, tok.split(":")))]
        self.assertEqual(set(order[:a["claim_cursor"]]), done)
        self.assertEqual(subprocess.run(["pgrep", "-f", str(self.tmp)], capture_output=True, text=True).stdout.split(),
                         [str(self.server.pid)], "a search is still running")
        self.collect(FORKS[0], result, "900", d["inputs"]["assignment"])

    def test_the_vms_go_on_while_the_database_refuses(self):
        self.api("POST", f"/test/fork?repo={FORKS[0]}")
        self.api("POST", "/test/pass")
        d = self.api("GET", "/test/state")["dispatches"][0]
        run, vms = self.start_run(FORKS[0], d["inputs"], TASK_S="0.5", HEAVY_S="0.5")
        count = lambda: len(list(run.glob("vm*/out/range-*.json")))
        for _ in range(120):
            if count() >= 6:       # past the first small claims: now the VMs hold more
                break
            time.sleep(0.25)
        self.api("POST", "/test/down?on=1")
        time.sleep(1.5)
        before = count()
        for _ in range(80):
            if count() > before:
                break
            time.sleep(0.5)
        self.assertGreater(count(), before, "no VM went on")
        self.api("POST", "/test/down?on=0")
        result = self.finish_run(FORKS[0], d["inputs"], run, vms, "900")
        done = [t for r in json.loads(result.read_text())["ranges"] for t in range(r["lo"], r["hi"])]
        self.assertEqual(sorted(done), list(range(TOTAL)))
        self.collect(FORKS[0], result, "900", d["inputs"]["assignment"])

    def test_two_forks_share_a_small_campaign_and_its_words_are_archived(self):
        for f in FORKS:
            self.api("POST", f"/test/fork?repo={f}")
        self.api("POST", "/test/pass")
        sent = self.api("GET", "/test/state")["dispatches"]
        runs = []
        for i, d in enumerate(sent):
            fork = d["url"].split("/repos/")[1].split("/actions")[0]
            runs.append((fork, d["inputs"], str(900 + i), *self.start_run(fork, d["inputs"])))
        self.assertEqual({r[0] for r in runs}, set(FORKS))
        for fork, inputs, run_id, d, vms in runs:
            result = self.finish_run(fork, inputs, d, vms, run_id)
            if json.loads(result.read_text())["ranges"]:
                self.collect(fork, result, run_id, inputs["assignment"])

        final = self.tmp / "final"
        git(self.tmp, "clone", "-q", "-b", BRANCH, f"file://{self.remote}", str(final))
        led = final / VOLUNTEER / "ledger" / self.c.id
        status = json.loads((led / "status.json").read_text())
        self.assertTrue(status["complete"], status["remaining"])
        heads = epochs._read_ndjson(led / "epochs" / "manifest.ndjson")
        rows = [r for h in heads for r in epochs._epoch_rows(led, h["epoch"])]
        self.assertEqual(sum(r["hi"] - r["lo"] for r in rows), TOTAL, "a task was run twice")
        self.assertEqual({r["threads"] for r in rows}, {1})
        epochs.verify_all_epochs(led)
        # fewer than 2000 rows: the last epoch is sealed because the campaign is complete, with all words
        release = self.tmp / "gh" / "releases" / f"ledger-{self.c.id}-words"
        self.assertEqual(sorted(p.name for p in release.iterdir()), [f"epoch-{h['epoch']:04d}-words.bin.zst" for h in heads])
        archived = []
        for h in heads:
            blob = (release / f"epoch-{h['epoch']:04d}-words.bin.zst").read_bytes()
            epochs.verify_words_archive(h, epochs._epoch_rows(led, h["epoch"]), blob)
            self.assertEqual(h["words_missing"], 0)
            archived += [w for _, ws in words_archive.decode(blob) for w in ws]
        want = ["".join("ewnsud"[(t // 6 ** i) % 6] for i in range(48)) for t in range(0, TOTAL, 3)]
        self.assertEqual(sorted(archived), sorted(want))
        states = {a["state"] for a in self.api("GET", "/test/state")["assignments"] if a["repo"] in FORKS}
        self.assertLessEqual(states, {"done", "draining"})


if __name__ == "__main__":
    unittest.main()
