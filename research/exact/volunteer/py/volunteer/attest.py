"""Verification of one fork run (FORKS.md, section 5).  Pure logic: nothing here uses the network.

A fork run ends with a file result.json, signed by GitHub's artifact attestation.  The workflow
vol-collect has already run `gh attestation verify`, so the signature is known to be good.  What is
left, and what this module decides, is whether the signed statement means what we need:

  1. the certificate says that the file was made by .github/workflows/vol-run.yml of the fork, on a
     GitHub-hosted runner, in the run we were told about, at a commit that is part of our `main`;
  2. the file says that it holds the parts of this campaign, built from the pinned source commit,
     and each part passes the format checks of checks.check_part;
  3. the work units in the file are among those the controller gave this assignment (a fork
     chooses its own workflow inputs, so it could otherwise attest any work unit).

If the signed commit is not between min_commit and main, the fork is out of date.  That is not the
fork's fault: the outcome is an error of kind "stale" and the fork is asked to sync.  If anything
else fails, the whole result is refused and nothing is written.  If it holds, every work
unit whose parts are all present is recorded as trusted.  If a part differs from a trusted part
that is already there, nothing is overwritten: the conflict is written down and the work unit is
disputed (transition.decide reads conflicts.ndjson).
"""
from __future__ import annotations

import hashlib
import json
import math
import re
from dataclasses import dataclass, field

from volunteer.campaign import Campaign, n_wus, wu_parts
from volunteer.checks import check_part
from volunteer.formats import PartResult
from volunteer.ledger import ACCOUNT_RE, Ledger

WORKFLOW_PATH = ".github/workflows/vol-run.yml"
FORK_RE = re.compile(r"^[A-Za-z0-9-]{1,39}/[A-Za-z0-9._-]{1,100}$")
ASSIGNMENT_RE = re.compile(r"^[0-9a-f]{32}$")
SHA256_RE = re.compile(r"^[0-9a-f]{64}$")
COMMIT_RE = re.compile(r"^[0-9a-f]{40}$")
MAX_RESULT_BYTES = 64 * 1024 * 1024
# What the compare API says about main...S when S is part of main (S is behind main, or is main).
ANCESTOR_STATUSES = ("behind", "identical")
# What it says about min_commit...S when S is not older than min_commit (S is ahead of it, or is it).
NOT_OLDER_STATUSES = ("ahead", "identical")


def sha256_bytes(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def affine_multiplier(total: int) -> int:
    """Deterministic coprime multiplier A nearest to floor(T / phi) for affine-phi-v1.
    Matches u2rs/src/driver.rs exactly (searches 0, +1, -1, +2, -2, ...)."""
    if total <= 1:
        return 0
    phi = (1.0 + math.sqrt(5.0)) / 2.0
    base = math.floor(float(total) / phi)
    off = 0
    while off <= total:
        if off == 0:
            if 0 < base < total and math.gcd(base, total) == 1:
                return base
        else:
            hi = base + off
            if 0 < hi < total and math.gcd(hi, total) == 1:
                return hi
            lo = base - off
            if 0 < lo < total and math.gcd(lo, total) == 1:
                return lo
        off += 1
    return 1


def bundle_hash(bundle: dict) -> str:
    """The hash that names a stored bundle: sha256 of its JSON with sorted keys and no spaces."""
    return sha256_bytes(json.dumps(bundle, sort_keys=True, separators=(",", ":")).encode("utf-8"))


def _entry_digest(entry: dict) -> str | None:
    try:
        return entry["verificationResult"]["statement"]["subject"][0]["digest"]["sha256"]
    except (KeyError, IndexError, TypeError):
        return None


def pick_entry(att: object, result_sha256: str) -> dict | None:
    """The entry of the `gh attestation verify --format json` output whose subject is our file.
    The output is a list with one entry per verified attestation."""
    entries = att if isinstance(att, list) else [att]
    for e in entries:
        if isinstance(e, dict) and _entry_digest(e) == result_sha256:
            return e
    return None


def _cert(entry: dict) -> dict:
    try:
        cert = entry["verificationResult"]["signature"]["certificate"]
    except (KeyError, TypeError):
        return {}
    return cert if isinstance(cert, dict) else {}


def source_commit_of(att: object, result_sha256: str) -> str | None:
    """The commit S that the verified certificate names (sourceRepositoryDigest), or None."""
    e = pick_entry(att, result_sha256)
    s = _cert(e).get("sourceRepositoryDigest") if e else None
    return s if isinstance(s, str) and COMMIT_RE.match(s) else None


def check_certificate(att: object, result_sha256: str, fork: str, run_id: str,
                      compare_status: str | None, min_status: str | None = None
                      ) -> tuple[list[str], str | None, list[str]]:
    """Check what the verified certificate says.  Returns (errors, S, stale).

    errors are bad attestations (the fork is blamed).  stale lists the reasons why S is not between
    min_commit and main: the fork is out of date, which is not a bad attestation.

    S must lie between runner.min_commit and our main.  "S is part of main" alone would also accept
    an old commit with an early, buggy vol-run.yml.  min_status is the "status" of
    GET /repos/<ours>/compare/<min_commit>...S: "ahead" or "identical" means S is not older.

    compare_status is the "status" field of GET /repos/<ours>/compare/main...S ("not-found" if GitHub
    answered 404).  collect() handles a failed call (None, "error") before it gets here.  The attestation is accepted only if S is an ancestor of our main (status "behind" or
    "identical").  Testing "the commit exists in our repository" would be wrong: GitHub serves the
    commits of forks under the parent's URL as well.
    """
    errors: list[str] = []
    stale: list[str] = []
    e = pick_entry(att, result_sha256)
    if e is None:
        return ["no verified attestation has result.json as its subject"], None, stale
    cert = _cert(e)
    if not cert:
        return ["the attestation has no certificate"], None, stale
    base = f"https://github.com/{fork}".lower()
    repo_uri = str(cert.get("sourceRepositoryURI", "")).lower()
    if repo_uri != base:
        errors.append(f"source repository is {cert.get('sourceRepositoryURI')!r}, expected {base!r}")
    config = str(cert.get("buildConfigURI", ""))
    want_prefix = f"https://github.com/{fork}/{WORKFLOW_PATH}@".lower()
    if not config.lower().startswith(want_prefix):
        errors.append(f"workflow is {config!r}, expected {WORKFLOW_PATH} of {fork}")
    signer = str(cert.get("buildSignerURI", ""))
    if signer and not signer.lower().startswith(want_prefix):
        errors.append(f"signer workflow is {signer!r}, expected {WORKFLOW_PATH} of {fork}")
    if cert.get("runnerEnvironment") != "github-hosted":
        errors.append(f"runner environment is {cert.get('runnerEnvironment')!r}, expected 'github-hosted'")
    m = re.fullmatch(r"https://github\.com/([^/]+/[^/]+)/actions/runs/(\d+)(?:/attempts/\d+)?",
                     str(cert.get("runInvocationURI", "")))
    if not m or m.group(1).lower() != fork.lower() or m.group(2) != run_id:
        errors.append(f"run is {cert.get('runInvocationURI')!r}, expected run {run_id} of {fork}")
    S = cert.get("sourceRepositoryDigest")
    if not (isinstance(S, str) and COMMIT_RE.match(S)):
        errors.append("the certificate has no source commit")
        return errors, None, stale
    if cert.get("githubWorkflowSHA") not in (None, S):
        errors.append("the workflow file was read at a different commit than the source commit")
    if compare_status not in ANCESTOR_STATUSES:
        stale.append(f"commit {S} is not an ancestor of our main (compare status {compare_status!r})")
    if min_status not in NOT_OLDER_STATUSES:
        stale.append(f"commit {S} is older than the campaign's min_commit (compare status {min_status!r})")
    return errors, S, stale


def _is_int(x: object) -> bool:
    return isinstance(x, int) and not isinstance(x, bool)


def check_result(result: object, c: Campaign, fork: str, assignment: str, run_id: str
                 ) -> tuple[list[str], dict[int, PartResult], list[int]]:
    """Check result.json.  Returns (errors, parts by R, work units of the assignment).

    The parts are meaningful only when errors is empty."""
    errors: list[str] = []
    if not isinstance(result, dict):
        return ["result.json is not an object"], {}, []
    if result.get("v") != 1:
        errors.append(f"version {result.get('v')!r}, expected 1")
    if result.get("campaign") != c.id:
        errors.append(f"campaign {result.get('campaign')!r}, expected {c.id!r}")
    if result.get("assignment") != assignment:
        errors.append("assignment in the file differs from the one we were told")
    if str(result.get("fork", "")).lower() != fork.lower():
        errors.append(f"fork in the file is {result.get('fork')!r}, expected {fork!r}")
    if str(result.get("run_id", "")) != run_id:
        errors.append(f"run_id in the file is {result.get('run_id')!r}, expected {run_id!r}")
    want_commit = (c.runner or {}).get("source_commit")
    if want_commit is None:
        errors.append("the campaign has no runner block")
    elif result.get("source_commit") != want_commit:
        errors.append(f"source_commit {result.get('source_commit')!r} is not the pinned {want_commit!r}")
    if not (isinstance(result.get("check42_sha256"), str) and SHA256_RE.match(result["check42_sha256"])):
        errors.append("check42_sha256 is not 64 hex digits")
    else:
        pin = ((c.runner or {}).get("check42") or {}).get("sha256")
        if pin is not None and result["check42_sha256"] != pin:
            errors.append(f"check42_sha256 {result['check42_sha256']} is not the pinned binary {pin}")
    wus = result.get("wus")
    if not (isinstance(wus, list) and wus and all(_is_int(w) and 0 <= w < n_wus(c) for w in wus)
            and len(set(wus)) == len(wus)):
        errors.append("wus must be a non-empty list of distinct work units of the campaign")
        return errors, {}, []
    allowed = {R for w in wus for R in wu_parts(c, w)}
    raw_parts = result.get("parts")
    if not isinstance(raw_parts, list):
        errors.append("parts must be a list")
        return errors, {}, list(wus)
    parts: dict[int, PartResult] = {}
    for i, raw in enumerate(raw_parts):
        try:
            p = PartResult.from_json(raw)
        except (KeyError, TypeError, ValueError):
            errors.append(f"part {i} is not a part record")
            continue
        if p.R in parts:
            errors.append(f"part {p.R} appears twice")
            continue
        if p.N != c.N or p.P != c.P:
            errors.append(f"part {p.R}: N={p.N}, P={p.P}; the campaign has N={c.N}, P={c.P}")
            continue
        if p.R not in allowed:
            errors.append(f"part {p.R} is not in the work units {wus} of the assignment")
            continue
        for msg in check_part(p, c, p.R)[0]:
            errors.append(f"part {p.R}: {msg}")
        parts[p.R] = p
    return errors, parts, list(wus)


@dataclass
class Outcome:
    """What vol-collect reports to the controller."""
    accepted: bool
    reason: str = ""
    error: bool = False   # not a refusal: our own failure (e.g. the compare call failed) or an out-of-date fork
    kind: str = ""        # "stale" when the fork is out of date (error is then True); else empty
    wus_accepted: list[int] = field(default_factory=list)    # recorded as trusted and credited
    wus_unfinished: list[int] = field(default_factory=list)  # some part missing; nothing recorded
    wus_disputed: list[int] = field(default_factory=list)    # a part differs from a trusted part
    tasks_accepted: int = 0                                  # range mode: total tasks covered in this run
    ranges_accepted: list[list[int]] = field(default_factory=list)  # range mode: [[lo, hi], ...]
    telemetry: dict | None = None                            # range mode: {tasks, nodes, core_s, vm_cv, mean_eff}
    witness: bool = False                                    # valid attested run reported ok=false (quarantined)

    def to_json(self) -> dict:
        d = {"accepted": self.accepted, "error": self.error, "kind": self.kind, "reason": self.reason,
             "wus_accepted": self.wus_accepted, "wus_unfinished": self.wus_unfinished, "wus_disputed": self.wus_disputed}
        if self.tasks_accepted or self.ranges_accepted:
            d["tasks_accepted"] = self.tasks_accepted
            d["ranges_accepted"] = self.ranges_accepted
        if self.telemetry is not None:
            d["telemetry"] = self.telemetry
        if self.witness:
            d["witness"] = True
            d["status"] = "witness"
        return d


def refuse(errors: list[str]) -> Outcome:
    more = f" (and {len(errors) - 5} more)" if len(errors) > 5 else ""
    return Outcome(False, "; ".join(errors[:5]) + more)


def _in_assigned_ranges(lo: int, hi: int, assigned: list[tuple[int, int]]) -> bool:
    """True iff [lo, hi) is completely contained in the union of assigned intervals."""
    if hi <= lo:
        return False
    cur = lo
    for a, b in sorted(assigned):
        if b <= cur:
            continue
        if a > cur:
            return False
        cur = max(cur, b)
        if cur >= hi:
            return True
    return cur >= hi


def _check_range_result(result: object, c: Campaign, fork: str, assignment: str, run_id: str,
                        assigned_ranges: list[tuple[int, int]], expected_campaign: str | None = None
                        ) -> tuple[list[str], list[dict], list[dict]]:
    """Validate result.json for a liquid range-mode campaign.
    Returns (errors, verified_ranges, witness_ranges).
    Valid attested runs with ok=false are quarantined into witness_ranges (never refused as bad)."""
    from volunteer.campaign import expected_targets
    errors: list[str] = []
    want_camp = expected_campaign or c.id
    if not isinstance(result, dict):
        return ["result.json is not an object"], [], []
    if result.get("v") != 1:
        errors.append(f"version {result.get('v')!r}, expected 1")
    if result.get("campaign") != want_camp or c.id != want_camp:
        errors.append(f"campaign {result.get('campaign')!r}, expected {want_camp!r}")
    if result.get("assignment") != assignment:
        errors.append("assignment in the file differs from the one we were told")
    if str(result.get("fork", "")).lower() != fork.lower():
        errors.append(f"fork in the file is {result.get('fork')!r}, expected {fork!r}")
    if str(result.get("run_id", "")) != run_id:
        errors.append(f"run_id in the file is {result.get('run_id')!r}, expected {run_id!r}")
    want_commit = (c.runner or {}).get("source_commit")
    if want_commit is None:
        errors.append("the campaign has no runner block")
    elif result.get("source_commit") != want_commit:
        errors.append(f"source_commit {result.get('source_commit')!r} is not the pinned {want_commit!r}")
    if not (isinstance(result.get("check42_sha256"), str) and SHA256_RE.match(result["check42_sha256"])):
        errors.append("check42_sha256 is not 64 hex digits")
    else:
        pin = ((c.runner or {}).get("check42") or {}).get("sha256")
        if pin is not None and result["check42_sha256"] != pin:
            errors.append(f"check42_sha256 {result['check42_sha256']} is not the pinned binary {pin}")
    # Range mode requires u2rs pinned and matched on result.json.
    upin = ((c.runner or {}).get("u2rs") or {}).get("sha256")
    if not (isinstance(upin, str) and SHA256_RE.match(upin)):
        errors.append("range-mode campaign must pin runner.u2rs.sha256")
    elif not (isinstance(result.get("u2rs_sha256"), str) and SHA256_RE.match(result["u2rs_sha256"])):
        errors.append("u2rs_sha256 is missing or not 64 hex digits")
    elif result["u2rs_sha256"] != upin:
        errors.append(f"u2rs_sha256 {result['u2rs_sha256']} is not the pinned binary {upin}")
    total = int(c.total_tasks or 0)
    if not _is_int(result.get("total_tasks")) or int(result["total_tasks"]) != total:
        errors.append(f"total_tasks {result.get('total_tasks')!r} does not match campaign total_tasks={total}")
    perm = str(result.get("perm") or "identity")
    # [lo, hi) names different tasks under another permutation, so the campaign decides it
    want_perm = str((c.runner or {}).get("perm") or "identity")
    if perm != want_perm:
        errors.append(f"perm {perm!r} is not the campaign's {want_perm!r}")
    expected_a = affine_multiplier(total) if perm == "affine-phi-v1" else 1
    top_perm_a = result.get("perm_a")
    if perm == "affine-phi-v1" and top_perm_a is not None:
        if not _is_int(top_perm_a) or int(top_perm_a) != expected_a:
            errors.append(f"perm_a {top_perm_a!r} does not match expected {expected_a} for affine-phi-v1 (T={total})")
    raw_ranges = result.get("ranges")
    if not isinstance(raw_ranges, list):
        errors.append("ranges must be a list")
        return errors, [], []
    if not raw_ranges:
        return errors, [], []
    want_targets = expected_targets(c)
    verified: list[dict] = []
    witnesses: list[dict] = []
    seen_bounds: list[tuple[int, int]] = []
    for i, rec in enumerate(raw_ranges):
        if not isinstance(rec, dict):
            errors.append(f"range {i} is not an object")
            continue
        lo, hi = rec.get("lo"), rec.get("hi")
        if not (_is_int(lo) and _is_int(hi) and 0 <= lo < hi <= total):
            errors.append(f"range {i} has invalid bounds [{lo}, {hi}) for total_tasks={total}")
            continue
        if not _in_assigned_ranges(lo, hi, assigned_ranges):
            errors.append(f"range [{lo}, {hi}) is outside the assigned ranges")
            continue
        if rec.get("N") != c.N or rec.get("P") != c.P or rec.get("exit") != 0:
            errors.append(f"range [{lo}, {hi}): bad N/P/exit")
            continue
        rec_perm = str(rec.get("perm") or perm)
        rec_perm_a = rec.get("perm_a")
        if rec_perm != want_perm:
            errors.append(f"range [{lo}, {hi}): perm {rec_perm!r} is not the campaign's {want_perm!r}")
            continue
        if rec_perm == "affine-phi-v1" and rec_perm_a is not None:
            if not _is_int(rec_perm_a) or int(rec_perm_a) != expected_a:
                errors.append(f"range [{lo}, {hi}): perm_a {rec_perm_a!r} != expected {expected_a}")
                continue
        if top_perm_a is not None and rec_perm_a is not None and int(top_perm_a) != int(rec_perm_a):
            errors.append(f"range [{lo}, {hi}): perm_a {rec_perm_a!r} != result perm_a {top_perm_a!r}")
            continue
        stderr = str(rec.get("stderr", ""))
        stdout = str(rec.get("stdout", ""))
        seen_t: list[str] = []
        bad_targets: list[str] = []
        hdr_bad = False
        for line in stderr.splitlines():
            m = re.fullmatch(r"RESULT n=(\d+) lo=(\d+) hi=(\d+) total=(\d+) target=(\S+) ok=(true|false)", line.strip())
            if m:
                if (int(m.group(1)), int(m.group(2)), int(m.group(3)), int(m.group(4))) != (c.N, lo, hi, total):
                    errors.append(f"range [{lo}, {hi}): RESULT header mismatch")
                    hdr_bad = True
                elif m.group(6) != "true":
                    bad_targets.append(m.group(5))
                seen_t.append(m.group(5))
        if hdr_bad:
            continue
        if seen_t != want_targets:
            errors.append(f"range [{lo}, {hi}): targets {seen_t} != expected {want_targets}")
            continue
        seen_bounds.append((lo, hi))
        canon = sha256_bytes((stdout + "\n---\n" + stderr).encode("utf-8"))
        words_raw = rec.get("words") if isinstance(rec.get("words"), list) else [ln for ln in stdout.splitlines() if ln.strip()]
        words_count = int(rec["words_count"]) if _is_int(rec.get("words_count")) else len(words_raw)
        m_nodes = re.search(r"nodes=(\d+)", stderr)
        nodes = int(rec["nodes"]) if _is_int(rec.get("nodes")) else (int(m_nodes.group(1)) if m_nodes else 0)
        elapsed_s = float(rec["elapsed_s"]) if isinstance(rec.get("elapsed_s"), (int, float)) and not isinstance(rec.get("elapsed_s"), bool) else 0.0
        threads = int(rec["threads"]) if _is_int(rec.get("threads")) and int(rec["threads"]) >= 1 else 1
        core_s = float(rec["core_s"]) if isinstance(rec.get("core_s"), (int, float)) and not isinstance(rec.get("core_s"), bool) else round(elapsed_s * threads, 2)
        check42_s = float(rec["check42_s"]) if isinstance(rec.get("check42_s"), (int, float)) and not isinstance(rec.get("check42_s"), bool) else 0.0
        m_calls = re.search(r"calls=(\d+)", stderr)
        m_dead = re.search(r"dead=(\d+)", stderr)
        m_states = re.search(r"states=(\d+)", stderr)
        gw_calls = int(rec["gw_calls"]) if _is_int(rec.get("gw_calls")) else (int(m_calls.group(1)) if m_calls else 0)
        gw_dead = int(rec["gw_dead"]) if _is_int(rec.get("gw_dead")) else (int(m_dead.group(1)) if m_dead else 0)
        gw_states = int(rec["gw_states"]) if _is_int(rec.get("gw_states")) else (int(m_states.group(1)) if m_states else 0)
        runner_cpu = str(rec.get("runner_cpu") or "")[:120]
        ok_sorted = sorted(t for t in seen_t if t not in bad_targets)
        targets_count = int(rec["targets_count"]) if _is_int(rec.get("targets_count")) else len(ok_sorted)
        t_sha = rec.get("targets_sha256")
        if not (isinstance(t_sha, str) and SHA256_RE.match(t_sha)):
            t_sha = sha256_bytes("\n".join(ok_sorted).encode("utf-8")) if ok_sorted else ""
        w_sha = rec.get("words_sha256") if isinstance(rec.get("words_sha256"), str) and SHA256_RE.match(rec["words_sha256"]) else ""
        # optional: forks with an older vol-run.yml or u2rs binary send none
        w_sum = rec.get("words_sum256")
        if w_sum not in (None, "") and not (isinstance(w_sum, str) and SHA256_RE.match(w_sum)):
            errors.append(f"range [{lo}, {hi}): words_sum256 is not 64 hex digits")
            continue
        eff_perm_a = int(rec_perm_a) if _is_int(rec_perm_a) else (int(top_perm_a) if _is_int(top_perm_a) else expected_a)
        tel_fields = {
            "perm": rec_perm, "perm_a": eff_perm_a,
            "gw_calls": gw_calls, "gw_dead": gw_dead, "gw_states": gw_states,
            "threads": threads, "core_s": round(core_s, 2), "check42_s": round(check42_s, 2),
            "runner_cpu": runner_cpu, "targets_count": targets_count, "targets_sha256": t_sha,
        }
        if w_sum:
            tel_fields["words_sum256"] = w_sum
        if bad_targets:
            witnesses.append({
                "lo": lo, "hi": hi, "canon": canon, "words_count": words_count,
                "words_sha256": w_sha, "nodes": nodes, "elapsed_s": elapsed_s,
                "bad_targets": bad_targets, "words": words_raw, "raw": rec,
                **tel_fields,
            })
        else:
            verified.append({
                "lo": lo, "hi": hi, "canon": canon, "words": words_count,
                "words_count": words_count, "words_sha256": w_sha,
                "nodes": nodes, "elapsed_s": elapsed_s,
                **tel_fields,
            })
    # Check pairwise non-overlap across all reported intervals.
    seen_bounds.sort()
    for (a1, b1), (a2, b2) in zip(seen_bounds, seen_bounds[1:]):
        if a2 < b1:
            errors.append(f"overlapping ranges [{a1}, {b1}) and [{a2}, {b2})")
    return errors, verified, witnesses


def collect(c: Campaign, ledger: Ledger, *, result_bytes: bytes, attestation: object, fork: str,
            run_id: str, assignment: str, compare_status: str | None,
            min_status: str | None = None, assigned_wus: list[int],
            assigned_ranges: list[tuple[int, int]] | None = None,
            expected_campaign: str | None = None) -> Outcome:
    """Verify one run and write the ledger files (not state.json and status.json: the caller runs
    transition afterwards).  attestation is the parsed output of `gh attestation verify --format json`.
    assigned_wus are the work units the controller gave this assignment; the result may not hold others.
    """
    if expected_campaign is not None and c.id != expected_campaign:
        return refuse([f"campaign {c.id!r} does not match expected {expected_campaign!r}"])
    if not c.open:      # closed while the run was going on: not the fork's fault
        return Outcome(False, f"campaign {c.id} is closed", error=True)
    if not FORK_RE.match(fork):
        return refuse(["bad fork name"])
    if not re.fullmatch(r"[0-9]{1,20}", run_id):
        return refuse(["bad run id"])
    if not ASSIGNMENT_RE.match(assignment):
        return refuse(["bad assignment id"])
    if len(result_bytes) > MAX_RESULT_BYTES:
        return refuse([f"result.json is larger than {MAX_RESULT_BYTES} bytes"])
    owner = fork.split("/")[0].lower()
    if not ACCOUNT_RE.match(owner):
        return refuse([f"bad fork owner {owner!r}"])
    digest = sha256_bytes(result_bytes)
    if compare_status in (None, "error") or min_status in (None, "error"):
        # We could not ask GitHub.  That is our failure, so the fork must not be punished for it.
        return Outcome(False, "the compare call to GitHub failed", error=True)
    errors, S, stale = check_certificate(attestation, digest, fork, run_id, compare_status, min_status)
    if errors:
        return refuse(errors)
    if stale:
        # The fork is behind (or beside) our main.  Its owner can fix that by syncing, so it is not suspended.
        return Outcome(False, "; ".join(stale), error=True, kind="stale")
    try:
        result = json.loads(result_bytes.decode("utf-8"))
    except (UnicodeDecodeError, json.JSONDecodeError):
        return refuse(["result.json is not JSON"])
    if expected_campaign is not None and isinstance(result, dict) and result.get("campaign") != expected_campaign:
        return refuse([f"campaign {result.get('campaign')!r} in result.json does not match expected {expected_campaign!r}"])
    if c.mode == "range":
        if not assigned_ranges:
            return refuse(["no assigned ranges for range-mode campaign"])
        errors, verified, witnesses = _check_range_result(result, c, fork, assignment, run_id, assigned_ranges, expected_campaign)
        if errors:
            return refuse(errors)
        entry = pick_entry(attestation, digest)
        bundle = entry.get("attestation", {}).get("bundle") if entry else None
        if not isinstance(bundle, dict):
            return refuse(["the verification output has no bundle"])
        bhash = bundle_hash(bundle)
        if witnesses:
            for w in witnesses:
                ledger.append_witness({
                    "lo": w["lo"], "hi": w["hi"], "canon": w["canon"],
                    "account": owner, "fork": fork, "run_id": run_id, "assignment": assignment,
                    "source_commit": S, "check42_sha256": result["check42_sha256"],
                    "u2rs_sha256": result["u2rs_sha256"], "result_sha256": digest,
                    "attestation_sha256": bhash, "bad_targets": w["bad_targets"],
                    "words_count": w["words_count"], "words_sha256": w["words_sha256"],
                    "nodes": w["nodes"], "elapsed_s": w["elapsed_s"],
                    "perm": w["perm"], "perm_a": w["perm_a"],
                    "gw_calls": w["gw_calls"], "gw_dead": w["gw_dead"], "gw_states": w["gw_states"],
                    "threads": w["threads"], "core_s": w["core_s"], "check42_s": w["check42_s"],
                    "runner_cpu": w["runner_cpu"], "targets_count": w["targets_count"],
                    "targets_sha256": w["targets_sha256"],
                    "words": w["words"], "range": w["raw"],
                    **({"words_sum256": w["words_sum256"]} if "words_sum256" in w else {}),
                })
            ledger.write_attestation(bhash, bundle)
            names = sorted({t for w in witnesses for t in w["bad_targets"]})
            return Outcome(False, f"counterexample witness reported for {', '.join(names)} across {len(witnesses)} range(s)",
                           kind="witness", witness=True)
        # Idempotency guard: if this exact (assignment, run_id, attestation_sha256) was already collected,
        # return the previously recorded ranges without duplicating rows in ranges.ndjson.
        prior = ledger.has_range_submission(assignment, run_id, bhash)
        if prior:
            out = Outcome(True, "already collected (idempotent)")
            for r in prior:
                lo, hi = int(r["lo"]), int(r["hi"])
                out.tasks_accepted += (hi - lo)
                out.ranges_accepted.append([lo, hi])
            return out
        if not verified:
            return Outcome(True, "no ranges completed")
        out = Outcome(True)
        recs: list[dict] = []
        for v in verified:
            recs.append({
                "lo": v["lo"], "hi": v["hi"], "canon": v["canon"],
                "account": owner, "fork": fork, "run_id": run_id, "assignment": assignment,
                "source_commit": S, "check42_sha256": result["check42_sha256"],
                "u2rs_sha256": result["u2rs_sha256"], "result_sha256": digest,
                "attestation": bhash, "attestation_sha256": bhash,
                "nodes": v["nodes"], "elapsed_s": v["elapsed_s"],
                "words": v["words"], "words_count": v["words_count"],
                "words_sha256": v["words_sha256"],
                "perm": v["perm"], "perm_a": v["perm_a"],
                "gw_calls": v["gw_calls"], "gw_dead": v["gw_dead"], "gw_states": v["gw_states"],
                "threads": v["threads"], "core_s": v["core_s"], "check42_s": v["check42_s"],
                "runner_cpu": v["runner_cpu"], "targets_count": v["targets_count"],
                "targets_sha256": v["targets_sha256"],
                **({"words_sum256": v["words_sum256"]} if "words_sum256" in v else {}),
            })
            out.tasks_accepted += (v["hi"] - v["lo"])
            out.ranges_accepted.append([v["lo"], v["hi"]])
        ledger.append_ranges(recs)
        raw_tel = result.get("telemetry")
        if isinstance(raw_tel, dict) and isinstance(raw_tel.get("core_s"), (int, float)):
            vm_cv = raw_tel.get("vm_cv")
            mean_eff = raw_tel.get("mean_eff")
            out.telemetry = {
                "tasks": out.tasks_accepted,
                "nodes": sum(int(v["nodes"]) for v in verified),
                "core_s": round(sum(float(v["core_s"]) for v in verified), 2),
                "vm_cv": float(vm_cv) if isinstance(vm_cv, (int, float)) and not isinstance(vm_cv, bool) else None,
                "mean_eff": float(mean_eff) if isinstance(mean_eff, (int, float)) and not isinstance(mean_eff, bool) else None,
            }
        else:
            out.telemetry = {
                "tasks": out.tasks_accepted,
                "nodes": sum(int(v["nodes"]) for v in verified),
                "core_s": round(sum(float(v["core_s"]) for v in verified), 2),
                "vm_cv": None,
                "mean_eff": None,
            }
        if out.ranges_accepted:
            ledger.append_seen_run(assignment, run_id, bhash, out.ranges_accepted)
            ledger.write_attestation(bhash, bundle)
        return out
    errors, parts, wus = check_result(result, c, fork, assignment, run_id)
    if not errors and not set(wus) <= set(assigned_wus):
        extra = sorted(set(wus) - set(assigned_wus))
        errors.append(f"work units {extra} were not given to this assignment")
    if errors:
        return refuse(errors)
    entry = pick_entry(attestation, digest)
    bundle = entry.get("attestation", {}).get("bundle") if entry else None
    if not isinstance(bundle, dict):
        return refuse(["the verification output has no bundle"])
    bhash = bundle_hash(bundle)

    out = Outcome(True)
    trusted = ledger.trusted()
    for w in sorted(wus):
        Rs = wu_parts(c, w)
        if not all(R in parts for R in Rs):
            out.wus_unfinished.append(w)
            continue
        clash = [R for R in Rs if R in trusted and trusted[R] != parts[R].canon()]
        if clash:
            for R in clash:
                ledger.append_conflict({"wu": w, "R": R, "trusted": trusted[R], "new": parts[R].canon(),
                                        "fork": fork, "run_id": run_id, "assignment": assignment})
            out.wus_disputed.append(w)
            continue
        for R in Rs:
            if R not in trusted:
                ledger.append_trusted(R, parts[R].canon(), run_id, {
                    "how": "attested", "fork": fork, "run_id": run_id, "assignment": assignment,
                    "source_commit": S, "check42_sha256": result["check42_sha256"], "attestation": bhash})
        ledger.append_credit(w, owner, run_id)
        out.wus_accepted.append(w)
    if out.wus_accepted:
        ledger.write_attestation(bhash, bundle)
    return out
