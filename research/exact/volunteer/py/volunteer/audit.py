"""Audit: store a part that Actions has run natively.

A part is either public or hidden:
  * a ringer part that is not needed for the public record is hidden: its keyed canon goes to
    ringers.json, so that volunteers can be checked against it without learning the answer;
  * every other part is public: it goes to trusted.ndjson, with its canon.
A ringer part is kept public when it is needed for a disputed work unit, or for an audited work
unit.  The reason is that the public record must be able to decide those work units.
"""
from __future__ import annotations

import math
import random
import re
from datetime import datetime, timezone

from volunteer.campaign import Campaign, wu_parts
from volunteer.formats import PartResult
from volunteer.ledger import Ledger
from volunteer.secrets_ import audit_parts, audit_pick, hmac_canon, hmac_id, is_ringer

SHA256_RE = re.compile(r"^[0-9a-f]{64}$")


def _needed_public(c: Campaign, ledger: Ledger, secret: str, R: int) -> bool:
    """True when part R belongs to a disputed work unit, or to an audit set of an audited work unit.
    The decision comes from the last state.json (written by transition).  No state means False."""
    state = ledger.read_state()
    if state is None or R >= c.M:
        return False
    w = R // c.wu_size
    entry = state["wus"][w]
    if entry["status"] == "disputed":
        return True
    if entry["status"] == "accepted" and entry["how"] == "quorum" and \
            audit_pick(secret, c.id, w, c.audit_rate):
        return R in audit_parts(secret, c.id, w, wu_parts(c, w), c.audit_parts)
    return False


def record(c: Campaign, ledger: Ledger, secret: str, R: int, part: PartResult, run_id: str) -> None:
    """Store part R, run on Actions.  Computes its canon, then either hides it as a ringer or
    appends it to the public trusted file (see the module docstring)."""
    if not secret:
        raise ValueError("audit needs the secret (VOL_SECRET)")
    if part.R != R or part.N != c.N or part.P != c.P:
        raise ValueError(f"part header (N={part.N}, R={part.R}, P={part.P}) does not match the campaign")
    canon = part.canon()
    if is_ringer(secret, c.id, R, c.ringer_rate) and not _needed_public(c, ledger, secret, R):
        ledger.set_ringer(hmac_id(secret, c.id, R), hmac_canon(secret, c.id, R, canon))
    else:
        ledger.append_trusted(R, canon, run_id)


def _median_and_sigma(vals: list[float]) -> tuple[float, float]:
    s = sorted(vals)
    n = len(s)
    med = s[n // 2] if n % 2 == 1 else 0.5 * (s[n // 2 - 1] + s[n // 2])
    mean = sum(s) / n
    var = sum((x - mean) ** 2 for x in s) / n
    return med, math.sqrt(var)


def select_range_audit_sample(
    rows: list[dict],
    rate: float = 0.02,
    already_audited: set[tuple[int, int, str]] | None = None,
    seed: int | None = None,
) -> list[tuple[str, dict]]:
    """Two-part stratified range audit selection (returns list of (stratum, row)):
      - Stratum 1 ('outlier'): chunks with node density or survivor density > 3σ from median
        (when len >= 10 and std > 0).
      - Stratum 1 ('top1pct'): top 1% highest-node chunks (when len >= 20).
      - Stratum 2 ('pps'): remaining chunks sampled PPS weighted by max(1, nodes) at `rate`.
    """
    eligible = [
        r for r in rows
        if isinstance(r.get("words_sha256"), str) and SHA256_RE.match(r["words_sha256"])
        and int(r.get("hi", 0)) > int(r.get("lo", 0))
    ]
    if already_audited:
        eligible = [
            r for r in eligible
            if (int(r["lo"]), int(r["hi"]), str(r["words_sha256"])) not in already_audited
        ]
    if not eligible:
        return []
    picked: list[tuple[str, dict]] = []
    picked_idx: set[int] = set()

    if len(eligible) >= 10:
        node_dens = [float(r.get("nodes") or 0) / max(1, int(r["hi"]) - int(r["lo"])) for r in eligible]
        word_dens = [
            float(r.get("words_count") if r.get("words_count") is not None else (r.get("words") or 0))
            / max(1, int(r["hi"]) - int(r["lo"]))
            for r in eligible
        ]
        n_med, n_sig = _median_and_sigma(node_dens)
        w_med, w_sig = _median_and_sigma(word_dens)
        for i in range(len(eligible)):
            bad_n = n_sig > 0 and abs(node_dens[i] - n_med) > 3.0 * n_sig
            bad_w = w_sig > 0 and abs(word_dens[i] - w_med) > 3.0 * w_sig
            if bad_n or bad_w:
                picked.append(("outlier", eligible[i]))
                picked_idx.add(i)

    if len(eligible) >= 20:
        top_k = max(1, math.ceil(len(eligible) * 0.01))
        by_nodes = sorted(range(len(eligible)), key=lambda i: int(eligible[i].get("nodes") or 0), reverse=True)
        for i in by_nodes[:top_k]:
            if i not in picked_idx:
                picked.append(("top1pct", eligible[i]))
                picked_idx.add(i)

    rem_idx = [i for i in range(len(eligible)) if i not in picked_idx]
    target_pps = max(1 if not picked else 0, int(round(len(eligible) * max(0.0, min(1.0, rate)))))
    target_pps = min(target_pps, len(rem_idx))
    if target_pps > 0 and rem_idx:
        rng = random.Random(seed)
        pool = list(rem_idx)
        weights = [max(1.0, float(eligible[i].get("nodes") or 0)) for i in pool]
        for _ in range(target_pps):
            total_w = sum(weights)
            r_draw = rng.random() * total_w
            acc = 0.0
            chosen_pos = len(pool) - 1
            for pos, w in enumerate(weights):
                acc += w
                if r_draw <= acc:
                    chosen_pos = pos
                    break
            i = pool.pop(chosen_pos)
            weights.pop(chosen_pos)
            picked.append(("pps", eligible[i]))
            picked_idx.add(i)
    return picked


def record_range_audit(
    c: Campaign,
    ledger: Ledger,
    orig: dict,
    *,
    stratum: str,
    audit_words_sha256: str,
    audit_nodes: int,
    audit_words_count: int,
    audit_cpu: str = "",
    audit_run_id: str = "",
    audit_attestation_sha256: str = "",
    merkle_proof: list | None = None,
    epoch: int | None = None,
    audit_exit: int = 0,
    audit_build: str = "",
) -> dict:
    """Append a range audit record to audits.ndjson and log a conflict on mismatch."""
    orig_wsha = str(orig.get("words_sha256") or "")
    orig_nodes = int(orig.get("nodes") or 0)
    orig_wc = int(orig.get("words_count") if orig.get("words_count") is not None else (orig.get("words") or 0))
    match = (
        audit_exit == 0
        and orig_wsha == audit_words_sha256
        and orig_nodes == int(audit_nodes)
        and orig_wc == int(audit_words_count)
    )
    rec: dict = {
        "v": 1,
        "campaign": c.id,
        "lo": int(orig["lo"]),
        "hi": int(orig["hi"]),
        "perm": str(orig.get("perm") or "identity"),
        "perm_a": orig.get("perm_a"),
        "stratum": stratum,
        "orig_fork": str(orig.get("fork") or ""),
        "orig_run_id": str(orig.get("run_id") or ""),
        "orig_words_sha256": orig_wsha,
        "audit_words_sha256": audit_words_sha256,
        "orig_nodes": orig_nodes,
        "audit_nodes": int(audit_nodes),
        "orig_words_count": orig_wc,
        "audit_words_count": int(audit_words_count),
        "match": match,
        "orig_cpu": str(orig.get("runner_cpu") or ""),
        "audit_cpu": str(audit_cpu or ""),
        "audit_run_id": str(audit_run_id or ""),
        "audit_attestation_sha256": str(audit_attestation_sha256 or ""),
        "at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
    }
    if audit_exit:
        rec["audit_exit"] = int(audit_exit)      # the run stopped, for example on an arithmetic overflow
    if audit_build:
        rec["audit_build"] = audit_build
    if epoch is not None:
        rec["epoch"] = int(epoch)
    if merkle_proof is not None:
        rec["merkle_proof"] = merkle_proof
    ledger.append_audit(rec)
    if not match:
        ledger.append_conflict({
            "kind": "range_audit_mismatch",
            "campaign": c.id,
            "lo": int(orig["lo"]),
            "hi": int(orig["hi"]),
            "orig_fork": rec["orig_fork"],
            "orig_run_id": rec["orig_run_id"],
            "orig_words_sha256": orig_wsha,
            "audit_words_sha256": audit_words_sha256,
            "orig_nodes": orig_nodes,
            "audit_nodes": int(audit_nodes),
            "orig_words_count": orig_wc,
            "audit_words_count": int(audit_words_count),
            "audit_run_id": rec["audit_run_id"],
        })
    return rec
