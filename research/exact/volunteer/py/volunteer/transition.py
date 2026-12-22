"""Transition: turn the ledger's results into a decision for every work unit.

decide() is deterministic: the same inputs give the same state and status.  It never writes files.
The caller (the CLI transition command, or vol-collect.yml through it) writes state.json and status.json.

Per work unit the outcome is one of:
  accepted  (how "trusted": every part of the unit is already public; how "quorum": at least
             c.quorum distinct accounts agree on the same canonical hash of the unit)
  disputed  (no quorum, and at least two different answers; or an attested part conflicts with the
             trusted one, see conflicts)
  need      (no quorum and at most one answer; the answer's accounts are listed)
"""
from __future__ import annotations

from bisect import bisect_right
from datetime import datetime, timezone

from .campaign import range_quorum_of
from volunteer.campaign import Campaign, n_wus, wu_parts
from volunteer.formats import sha256_hex
from volunteer.secrets_ import audit_parts, audit_pick, hmac_canon, hmac_id, is_ringer


def _iso_utc(dt: datetime) -> str:
    return dt.astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")


def _canon_wu(canons: list[str]) -> str:
    """The canonical hash of a work unit from the canon of each part, in increasing R.
    Same formula as formats.canon_wu."""
    return sha256_hex("".join(c + "\n" for c in canons).encode())


def decide(c: Campaign, results: list[dict], trusted: dict[int, str], ringers: dict[str, str],
           secret: str | None, now: datetime, credit_rows: list[dict] | None = None,
           conflicts: list[dict] | None = None) -> tuple[dict, dict]:
    """Return (state, status).

    1. Strikes.  An account is struck when one of its parts disagrees with the public answer:
         * "part R disagrees with trusted": R is in trusted and the account's canon for R differs;
         * "ringer R": secret is given, hmac_id(R) is in ringers, and hmac_canon(R, its canon)
           differs from that ringers entry.
       Without a secret the ringer check is skipped.  The first reason found is kept.
    2. Per work unit, using only the results of accounts that are not struck (see above).
    3. The status for the page (read by the page /compute/).

    credit_rows (credit.ndjson) are the work units delivered by attested fork runs.  An account in
    it gets credit for a work unit that is accepted, once per work unit, and is added to the
    accounts of that unit.  conflicts (conflicts.ndjson) lists attested parts that disagree with a
    trusted part.  A work unit in it is disputed, whatever else the ledger says about it.
    """
    disputed_by_conflict = {int(x["wu"]) for x in (conflicts or [])}
    struck: dict[str, str] = {}
    for r in results:
        acc = r["account"]
        if acc in struck:
            continue
        for R, canon in zip(wu_parts(c, int(r["wu"])), r["canon_parts"]):
            reason = None
            if R in trusted and trusted[R] != canon:
                reason = f"part {R} disagrees with trusted"
            elif secret is not None and ringers:
                hid = hmac_id(secret, c.id, R)
                if hid in ringers and hmac_canon(secret, c.id, R, canon) != ringers[hid]:
                    reason = f"ringer {R}"
            if reason is not None:
                struck[acc] = reason
                break

    live = [r for r in results if r["account"] not in struck]
    wus: list[dict] = []
    for w in range(n_wus(c)):
        Rs = wu_parts(c, w)
        if w in disputed_by_conflict:
            wus.append({"status": "disputed", "how": None, "canon_wu": None, "accounts": []})
            continue
        if all(R in trusted for R in Rs):
            cw = _canon_wu([trusted[R] for R in Rs])
            accounts = sorted({r["account"] for r in live if int(r["wu"]) == w and r["canon_wu"] == cw})
            wus.append({"status": "accepted", "how": "trusted", "canon_wu": cw, "accounts": accounts})
            continue
        groups: dict[str, set[str]] = {}
        for r in live:
            if int(r["wu"]) == w:
                groups.setdefault(r["canon_wu"], set()).add(r["account"])
        qualifying = sorted(cw for cw, accs in groups.items() if len(accs) >= c.quorum)
        if len(qualifying) == 1:
            cw = qualifying[0]
            wus.append({"status": "accepted", "how": "quorum", "canon_wu": cw, "accounts": sorted(groups[cw])})
        elif len(qualifying) > 1 or len(groups) >= 2:
            # Two answers each have a quorum, or there are two answers and no quorum: no automatic decision.
            wus.append({"status": "disputed", "how": None, "canon_wu": None, "accounts": []})
        elif len(groups) == 1:
            cw, accs = next(iter(groups.items()))
            wus.append({"status": "need", "how": None, "canon_wu": cw, "accounts": sorted(accs)})
        else:
            wus.append({"status": "need", "how": None, "canon_wu": None, "accounts": []})

    for row in credit_rows or []:
        w, acc = int(row["wu"]), str(row["account"])
        if 0 <= w < len(wus) and wus[w]["status"] == "accepted" and acc not in wus[w]["accounts"]:
            wus[w]["accounts"] = sorted(wus[w]["accounts"] + [acc])

    accepted = [w for w, e in enumerate(wus) if e["status"] == "accepted"]
    need0 = [w for w, e in enumerate(wus) if e["status"] == "need" and not e["accounts"]]
    need1 = sorted([w, a] for w, e in enumerate(wus) if e["status"] == "need" for a in e["accounts"])
    disputed = [w for w, e in enumerate(wus) if e["status"] == "disputed"]
    credit: dict[str, int] = {}
    for w in accepted:
        for a in wus[w]["accounts"]:
            credit[a] = credit.get(a, 0) + 1

    state = {"wus": wus, "struck": dict(sorted(struck.items()))}
    status = {
        "campaign": c.id,
        "generated": _iso_utc(now),
        "n_wus": n_wus(c),
        "accepted": len(accepted),
        "need0": need0,
        "need1": need1,
        "disputed": disputed,
        "credit": dict(sorted(credit.items())),
    }
    return state, status


def audit_queue(c: Campaign, state: dict, trusted: dict[int, str], ringers: dict[str, str],
                secret: str | None) -> list[int]:
    """The part numbers R that Actions must run now, sorted.  Needs the secret.

    The queue contains:
      * the ringer parts: is_ringer(R), whose hmac_id is not yet in ringers, and R not yet in trusted
        (an unbuilt ringer);
      * for each accepted-by-quorum work unit that audit_pick selects, its audit_parts not in trusted;
      * all parts of each disputed work unit that are not in trusted.

    The output must never be written to a file: it reveals which parts are ringers.
    """
    if secret is None:
        raise ValueError("the audit queue needs the secret (VOL_SECRET)")
    queue: set[int] = set()
    for R in range(c.M):
        if R in trusted or not is_ringer(secret, c.id, R, c.ringer_rate):
            continue
        if hmac_id(secret, c.id, R) not in ringers:
            queue.add(R)
    for w, entry in enumerate(state["wus"]):
        Rs = wu_parts(c, w)
        if entry["status"] == "accepted" and entry["how"] == "quorum" and \
                audit_pick(secret, c.id, w, c.audit_rate):
            queue.update(R for R in audit_parts(secret, c.id, w, Rs, c.audit_parts) if R not in trusted)
        if entry["status"] == "disputed":
            queue.update(R for R in Rs if R not in trusted)
    return sorted(queue)


def merge_intervals(ivs: list[tuple[int, int]]) -> list[list[int]]:
    """Merge overlapping or adjacent [lo, hi) intervals into sorted disjoint [[lo, hi], ...]."""
    clean = sorted((int(a), int(b)) for a, b in ivs if int(b) > int(a))
    if not clean:
        return []
    out: list[list[int]] = [[clean[0][0], clean[0][1]]]
    for a, b in clean[1:]:
        if a <= out[-1][1]:
            if b > out[-1][1]:
                out[-1][1] = b
        else:
            out.append([a, b])
    return out


def subtract_intervals(total: int, covered: list[list[int]]) -> list[list[int]]:
    """Return sorted disjoint uncovered intervals of [0, total)."""
    rem: list[list[int]] = []
    cur = 0
    for a, b in covered:
        a = max(0, min(total, int(a)))
        b = max(0, min(total, int(b)))
        if a > cur:
            rem.append([cur, a])
        if b > cur:
            cur = b
    if cur < total:
        rem.append([cur, total])
    return rem


def decide_ranges(c: Campaign, range_rows: list[dict], now: datetime,
                  audit_rows: list[dict] | None = None) -> tuple[dict, dict]:
    """Build (state, status) for a liquid range-mode campaign."""
    from volunteer.attest import affine_multiplier
    total = int(c.total_tasks or 0)
    covered = merge_intervals([(int(r["lo"]), int(r["hi"])) for r in range_rows])
    remaining = subtract_intervals(total, covered)
    covered_tasks = sum(b - a for a, b in covered)
    credit: dict[str, int] = {}
    nodes_by_account: dict[str, int] = {}
    elapsed_by_account: dict[str, float] = {}
    core_s_by_account: dict[str, float] = {}
    totals = {
        "nodes": 0, "words": 0, "core_s": 0.0, "check42_s": 0.0,
        "gw_calls": 0, "gw_dead": 0, "gw_states": 0,
    }
    perm = (c.runner or {}).get("perm") or "identity"
    perm_a = affine_multiplier(total) if perm == "affine-phi-v1" else 1
    # Credit each account for the non-overlapping tasks it contributed (in submission order)
    # using sorted disjoint interval maintenance + bisect (O(log k) lookup per entry).
    starts: list[int] = []
    ends: list[int] = []
    for r in range_rows:
        acc = str(r.get("account", ""))
        lo, hi = max(0, min(total, int(r["lo"]))), max(0, min(total, int(r["hi"])))
        if hi <= lo:
            continue
        nd = int(r.get("nodes") or 0)
        el = float(r.get("elapsed_s") or 0.0)
        th = int(r.get("threads") or 1)
        cs = float(r["core_s"]) if r.get("core_s") is not None else round(el * th, 2)
        c42_s = float(r.get("check42_s") or 0.0)
        wc = int(r.get("words_count") if r.get("words_count") is not None else (r.get("words") or 0))
        totals["nodes"] += nd
        totals["words"] += wc
        totals["core_s"] = round(totals["core_s"] + cs, 2)
        totals["check42_s"] = round(totals["check42_s"] + c42_s, 2)
        totals["gw_calls"] += int(r.get("gw_calls") or 0)
        totals["gw_dead"] += int(r.get("gw_dead") or 0)
        totals["gw_states"] += int(r.get("gw_states") or 0)
        if not acc:
            continue
        i = bisect_right(starts, lo)
        if i > 0 and ends[i - 1] >= lo:
            i -= 1
        j = i
        overlap = 0
        new_lo, new_hi = lo, hi
        while j < len(starts) and starts[j] <= hi:
            if ends[j] > lo and starts[j] < hi:
                ov_lo = max(lo, starts[j])
                ov_hi = min(hi, ends[j])
                if ov_hi > ov_lo:
                    overlap += ov_hi - ov_lo
            if starts[j] < new_lo:
                new_lo = starts[j]
            if ends[j] > new_hi:
                new_hi = ends[j]
            j += 1
        gained = (hi - lo) - overlap
        starts[i:j] = [new_lo]
        ends[i:j] = [new_hi]
        if gained > 0:
            credit[acc] = credit.get(acc, 0) + gained
            nodes_by_account[acc] = nodes_by_account.get(acc, 0) + nd
            elapsed_by_account[acc] = round(elapsed_by_account.get(acc, 0.0) + el, 3)
            core_s_by_account[acc] = round(core_s_by_account.get(acc, 0.0) + cs, 2)
    auds = audit_rows or []
    chunks_audited = len(auds)
    audit_mismatches = sum(1 for a in auds if not a.get("match", False))
    state = {"mode": "range", "total_tasks": total, "covered": covered, "remaining": remaining,
             "credit": dict(sorted(credit.items())), "nodes": dict(sorted(nodes_by_account.items())),
             "elapsed_s": dict(sorted(elapsed_by_account.items())),
             "core_s": dict(sorted(core_s_by_account.items())),
             "totals": totals, "entries": len(range_rows)}
    status = {
        "campaign": c.id,
        "mode": "range",
        "generated": _iso_utc(now),
        "total_tasks": total,
        "covered_tasks": covered_tasks,
        "done": covered_tasks,
        "complete": covered_tasks >= total and not remaining,
        "open": bool(c.open),
        "quorum": c.quorum,
        "perm": perm,
        "perm_a": perm_a,
        "remaining": remaining,
        "remaining_intervals": len(remaining),
        "chunks_accepted": len(range_rows),
        "total_chunks": len(range_rows),
        "chunks_audited": chunks_audited,
        "audit_mismatches": audit_mismatches,
        "total_nodes": totals["nodes"],
        "total_words": totals["words"],
        "total_core_s": totals["core_s"],
        "total_check42_s": totals["check42_s"],
        "total_gw_calls": totals["gw_calls"],
        "total_gw_dead": totals["gw_dead"],
        "total_gw_states": totals["gw_states"],
        "totals": totals,
        "n_wus": total,
        "accepted": covered_tasks,
        "need0": [],
        "need1": [],
        "disputed": [],
        "credit": dict(sorted(credit.items())),
        "nodes": dict(sorted(nodes_by_account.items())),
        "elapsed_s": dict(sorted(elapsed_by_account.items())),
        "core_s": dict(sorted(core_s_by_account.items())),
    }
    return state, status


def metrics_snapshot(status: dict) -> dict:
    """Compact 1-line metrics.ndjson snapshot derived from a range-mode status.json."""
    return {
        "at": status["generated"],
        "done": int(status.get("done", status.get("covered_tasks", 0))),
        "total_tasks": int(status.get("total_tasks", 0)),
        "remaining_intervals": int(status.get("remaining_intervals", len(status.get("remaining") or []))),
        "chunks": int(status.get("chunks_accepted", status.get("total_chunks", 0))),
        "total_nodes": int(status.get("total_nodes", (status.get("totals") or {}).get("nodes", 0))),
        "total_core_s": round(float(status.get("total_core_s", (status.get("totals") or {}).get("core_s", 0.0))), 2),
        "active_accounts": len(status.get("credit") or {}),
    }


def decide_ledger(c: Campaign, ledger, secret: str | None, now: datetime) -> tuple[dict, dict]:
    """decide() on everything a ledger holds: results, trusted parts, ringers, credit and conflicts.

    Every caller that writes state.json and status.json (cli transition, vol-collect) must
    use this one function, so that none of them forgets the credit or the conflicts.
    """
    if c.mode == "range":
        auds = ledger.audits() if hasattr(ledger, "audits") else []
        if (range_quorum_of(vars(c)) >= 2 or (ledger.dir / "epochs" / "manifest.ndjson").exists()
                or (ledger.dir / "active.ndjson").exists()):
            from volunteer.epochs import decide_compacted
            perm = (c.runner or {}).get("perm") or "identity"
            from volunteer.attest import affine_multiplier
            perm_a = affine_multiplier(int(c.total_tasks or 0)) if perm == "affine-phi-v1" else 1
            camp_dict = {
                "id": c.id, "total_tasks": c.total_tasks, "open": c.open,
                "quorum": c.quorum, "perm": perm, "perm_a": perm_a,
                "range_quorum": c.range_quorum,
            }
            status = decide_compacted(ledger.dir, camp_dict, now=now, audit_rows=auds)
            state = {
                "mode": "range",
                "total_tasks": status["total_tasks"],
                "remaining": status["remaining"],
                "credit": status["credit"],
                "nodes": status["nodes"],
                "elapsed_s": status["elapsed_s"],
                "core_s": status["core_s"],
                "totals": status["totals"],
                "entries": status["total_chunks"],
                "head_epoch": status["head_epoch"],
                "head_epoch_sha256": status["head_epoch_sha256"],
            }
            return state, status
        return decide_ranges(c, ledger.ranges(), now, auds)
    return decide(c, ledger.results(), ledger.trusted(), ledger.ringers(), secret, now,
                  ledger.credit(), ledger.conflicts())
