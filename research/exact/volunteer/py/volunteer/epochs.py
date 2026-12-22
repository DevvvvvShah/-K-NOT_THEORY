"""Verifiable domain-separated Merkle-epoch compaction & O(log K) interval merge.

Format invariants:
  * Leaves:   SHA256(b"\\x00" + canon_bytes(row))
  * Internal: SHA256(b"\\x01" + left + right)  (odd node promoted without duplication)
  * Header:   SHA256(b"\\x02" + canon_bytes(header_without_epoch_sha256))
  * Sealed epochs are immutable write-once `epochs/epoch-NNNN.ndjson.gz` files (gzip mtime=0).
  * Hot-path `decide_compacted()` reads ONLY `epochs/manifest.ndjson` + `active.ndjson`
    (plus legacy `ranges.ndjson` if not yet migrated).
"""
from __future__ import annotations

from bisect import bisect_left
from datetime import datetime, timezone
import gzip
import hashlib
import json
from pathlib import Path
from typing import Any, Dict, List, Sequence, Tuple

from .campaign import range_quorum_of
from volunteer import quorum, words_archive

EPOCH_SIZE = 2000
GENESIS_PREV = "0" * 64


def canon_bytes(obj: Any) -> bytes:
    return json.dumps(obj, sort_keys=True, separators=(",", ":"), ensure_ascii=True).encode("utf-8")


def leaf_hash(row: Dict[str, Any]) -> bytes:
    return hashlib.sha256(b"\x00" + canon_bytes(row)).digest()


def merkle_root_and_proof(
    hashes: Sequence[bytes], proof_idx: int | None = None
) -> Tuple[str, List[Tuple[str, str]]]:
    if not hashes:
        return hashlib.sha256(b"\x01").hexdigest(), []
    level = list(hashes)
    idx = proof_idx
    proof: List[Tuple[str, str]] = []
    while len(level) > 1:
        nxt: List[bytes] = []
        for i in range(0, len(level), 2):
            if i + 1 < len(level):
                if idx is not None:
                    if i == idx:
                        proof.append(("R", level[i + 1].hex()))
                    elif i + 1 == idx:
                        proof.append(("L", level[i].hex()))
                nxt.append(hashlib.sha256(b"\x01" + level[i] + level[i + 1]).digest())
            else:
                nxt.append(level[i])  # promote unpaired odd node (no leaf duplication)
        if idx is not None:
            idx //= 2
        level = nxt
    return level[0].hex(), proof


def verify_merkle_proof(row: Dict[str, Any], proof: Sequence[Tuple[str, str]], root_hex: str) -> bool:
    cur = leaf_hash(row)
    for side, sib_hex in proof:
        sib = bytes.fromhex(sib_hex)
        cur = hashlib.sha256(b"\x01" + (cur + sib if side == "R" else sib + cur)).digest()
    return cur.hex() == root_hex


def insert_interval_bisect(merged: List[List[int]], lo: int, hi: int) -> int:
    """Insert half-open [lo, hi) into sorted disjoint `merged` in O(log K + overlaps).
    Returns the exact number of newly covered (non-overlapping) tasks."""
    if hi <= lo:
        return 0
    i = bisect_left(merged, [lo, -1])
    if i > 0 and merged[i - 1][1] >= lo:
        i -= 1
    new_lo, new_hi = lo, hi
    gained = hi - lo
    j = i
    while j < len(merged) and merged[j][0] <= new_hi:
        ov = min(hi, merged[j][1]) - max(lo, merged[j][0])
        if ov > 0:
            gained -= ov
        if merged[j][0] < new_lo:
            new_lo = merged[j][0]
        if merged[j][1] > new_hi:
            new_hi = merged[j][1]
        j += 1
    merged[i:j] = [[new_lo, new_hi]]
    return max(0, gained)


def subtract_from_total(total_tasks: int, covered: Sequence[Sequence[int]]) -> List[List[int]]:
    rem: List[List[int]] = []
    cur = 0
    for lo, hi in covered:
        if lo > cur:
            rem.append([cur, min(lo, total_tasks)])
        cur = max(cur, hi)
        if cur >= total_tasks:
            break
    if cur < total_tasks:
        rem.append([cur, total_tasks])
    return rem


def _read_ndjson(path: Path) -> List[Dict[str, Any]]:
    if not path.exists():
        return []
    return [json.loads(ln) for ln in path.read_text("utf-8").splitlines() if ln.strip()]


def _write_ndjson_bytes(path: Path, rows: Sequence[Dict[str, Any]]) -> None:
    path.write_bytes(b"".join(canon_bytes(r) + b"\n" for r in rows))


def migrate_legacy_ranges(camp_dir: Path) -> int:
    """Transparently move rows from legacy `ranges.ndjson` into `active.ndjson`.
    Returns the number of migrated rows. Safe to call when `ranges.ndjson` does not exist."""
    legacy_path = camp_dir / "ranges.ndjson"
    if not legacy_path.exists():
        return 0
    legacy_rows = _read_ndjson(legacy_path)
    if not legacy_rows:
        legacy_path.unlink(missing_ok=True)
        return 0
    active_path = camp_dir / "active.ndjson"
    camp_dir.mkdir(parents=True, exist_ok=True)
    with active_path.open("ab") as f:
        for r in legacy_rows:
            f.write(canon_bytes(r) + b"\n")
    legacy_path.unlink(missing_ok=True)
    return len(legacy_rows)


def _words_archive(rows: Sequence[Dict[str, Any]], words_dir: Path) -> Tuple[bytes, int, int]:
    """(archive, chunks archived, chunks without a words file) for the rows of one epoch.
    `words_dir/<words_sha256>.txt` holds the words of a chunk, one per line."""
    chunks: List[List[str]] = []
    seen = set()
    missing = 0
    for r in rows:
        sha = str(r.get("words_sha256") or "")
        if sha in seen:
            continue
        seen.add(sha)
        if sha == words_archive.words_sha256([]):
            chunks.append([])      # no words: nothing to look for
            continue
        path = words_dir / f"{sha}.txt"
        if len(sha) != 64 or not path.is_file():
            missing += 1
            continue
        words = path.read_text("ascii").split()
        if words_archive.words_sha256(words) != sha:
            raise ValueError(f"words file {path.name} does not match its name")
        chunks.append(words)
    return words_archive.encode(chunks), len(chunks), missing


def verify_words_archive(header: Dict[str, Any], rows: Sequence[Dict[str, Any]], blob: bytes) -> int:
    """Check an epoch's words archive against its header and rows; returns the number of words."""
    if hashlib.sha256(blob).hexdigest() != header.get("words_archive_sha256"):
        raise ValueError("words archive hash mismatch")
    chunks = words_archive.decode(blob)
    wanted = {str(r.get("words_sha256") or "") for r in rows}
    if any(sha not in wanted for sha, _ in chunks) or len(chunks) != header.get("words_chunks"):
        raise ValueError("words archive does not match the rows of the epoch")
    if len(wanted) - len(chunks) != header.get("words_missing"):
        raise ValueError("words archive: wrong number of missing chunks")
    return sum(len(w) for _, w in chunks)


# --- range_quorum = 2 ------------------------------------------------------------------------------
# Only confirmed rows are sealed; an epoch of confirmed rows says so in its header.  Rows that wait
# for their second run stay in active.ndjson.

PENDING_PER_OWNER = 100      # status.json lists only this much of the second-run work at a time
PENDING_SHOWN = 400


def _epoch_rows(camp_dir: Path, epoch_id: int) -> List[Dict[str, Any]]:
    raw = gzip.decompress((camp_dir / "epochs" / f"epoch-{epoch_id:04d}.ndjson.gz").read_bytes())
    return [json.loads(ln) for ln in raw.splitlines() if ln.strip()]


def quorum_view(
    camp_dir: Path, manifest: Sequence[Dict[str, Any]], active: Sequence[Dict[str, Any]]
) -> Tuple[List[List[int]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """(confirmed, pending, conflicts) of the whole ledger.  Sealed epochs are opened only where
    unsealed rows overlap them: a late run of a sealed range must still agree, and an epoch sealed
    without quorum still needs its second run."""
    open_cover = quorum.merge((r["lo"], r["hi"]) for r in active)
    sealed: List[List[int]] = []
    rows: List[Dict[str, Any]] = []
    for m in manifest:
        confirmed_epoch = m.get("range_quorum") == 2
        if confirmed_epoch:
            for lo, hi in m["covered"]:
                quorum.add(sealed, int(lo), int(hi))
        if not confirmed_epoch or any(quorum.inside(open_cover, int(lo), int(hi)) for lo, hi in m["covered"]):
            rows.extend(_epoch_rows(camp_dir, int(m["epoch"])))
    ok, pending, conflicts = quorum.judge(rows + list(active), known=sealed)
    for lo, hi in ok:
        quorum.add(sealed, lo, hi)
    confirmed = quorum.subtract(sealed, quorum.merge((c["lo"], c["hi"]) for c in conflicts))
    return confirmed, pending, conflicts


def _confirmed_rows(active: Sequence[Dict[str, Any]], confirmed: List[List[int]]) -> List[List[int]]:
    """The groups of overlapping rows (by index into active) that are confirmed as a whole.  A group
    is sealed or kept as one, so the two runs of a range are never separated."""
    groups: List[List[int]] = []
    end = -1
    for i in sorted(range(len(active)), key=lambda i: (int(active[i]["lo"]), int(active[i]["hi"]))):
        lo, hi = int(active[i]["lo"]), int(active[i]["hi"])
        if lo >= end:
            groups.append([])
        groups[-1].append(i)
        end = max(end, hi)
    ready = [
        sorted(g) for g in groups
        if not quorum.outside(confirmed, int(active[g[0]]["lo"]), max(int(active[i]["hi"]) for i in g))
    ]
    return sorted(ready)


def sealed_word_hashes(camp_dir: Path) -> set:
    return {str(r.get("words_sha256") or "") for m in _read_ndjson(camp_dir / "epochs" / "manifest.ndjson")
            for r in _epoch_rows(camp_dir, int(m["epoch"]))}


def sealable(camp_dir: Path, range_quorum: int = 1) -> int:
    """How many unsealed rows could be sealed now."""
    active = _read_ndjson(camp_dir / "ranges.ndjson") + _read_ndjson(camp_dir / "active.ndjson")
    if range_quorum < 2:
        return len(active)
    confirmed, _, _ = quorum_view(camp_dir, _read_ndjson(camp_dir / "epochs" / "manifest.ndjson"), active)
    return sum(len(g) for g in _confirmed_rows(active, confirmed))


def _quorum_covered(manifest: Sequence[Dict[str, Any]]) -> List[List[int]]:
    """What the epochs of confirmed rows cover: both runs of it are credited in their headers."""
    return quorum.merge(iv for m in manifest if m.get("range_quorum") == 2 for iv in m["covered"])


def seal_epoch_if_needed(
    camp_dir: Path, epoch_size: int = EPOCH_SIZE, words_dir: Path | None = None, archive_dir: Path | None = None,
    range_quorum: int = 1,
) -> List[Dict[str, Any]]:
    """Seal full `epoch_size`-row prefixes of `active.ndjson` (migrating legacy `ranges.ndjson`
    first if present) into immutable deterministic gzipped epochs.
    With range_quorum 2 only confirmed rows are sealed, in whole groups (so an epoch may hold a few
    more than `epoch_size` rows), and the header carries "range_quorum": 2.
    With `words_dir` and `archive_dir`, each new epoch also gets `archive_dir/epoch-NNNN-words.bin.zst`
    (to be uploaded as a release asset, not committed) and pins its hash in the header.
    Returns the list of newly sealed manifest headers."""
    migrate_legacy_ranges(camp_dir)
    active_path = camp_dir / "active.ndjson"
    epochs_dir = camp_dir / "epochs"
    manifest_path = epochs_dir / "manifest.ndjson"

    active = _read_ndjson(active_path)
    if len(active) < epoch_size:
        return []

    epochs_dir.mkdir(parents=True, exist_ok=True)
    manifest = _read_ndjson(manifest_path)

    cum_covered: List[List[int]] = []
    for m in manifest:
        for lo, hi in m["covered"]:
            insert_interval_bisect(cum_covered, int(lo), int(hi))

    sealed_new: List[Dict[str, Any]] = []
    while len(active) >= epoch_size:
        if range_quorum < 2:
            batch = active[:epoch_size]
            active = active[epoch_size:]
        else:
            confirmed, _, _ = quorum_view(camp_dir, manifest, active)
            chosen: List[int] = []
            for group in _confirmed_rows(active, confirmed):
                if len(chosen) >= epoch_size:
                    break
                chosen.extend(group)
            if len(chosen) < epoch_size:
                break
            taken = set(chosen)
            batch = [active[i] for i in sorted(taken)]
            active = [r for i, r in enumerate(active) if i not in taken]

        epoch_id = (manifest[-1]["epoch"] + 1) if manifest else 1
        prev_sha = manifest[-1]["epoch_sha256"] if manifest else GENESIS_PREV

        raw_lines = [canon_bytes(r) for r in batch]
        raw_blob = b"\n".join(raw_lines) + b"\n"
        gz_blob = gzip.compress(raw_blob, compresslevel=6, mtime=0)

        l_hashes = [hashlib.sha256(b"\x00" + ln).digest() for ln in raw_lines]
        m_root, _ = merkle_root_and_proof(l_hashes)

        epoch_covered: List[List[int]] = []
        delta_credit: Dict[str, int] = {}
        delta_nodes: Dict[str, int] = {}
        delta_core_s: Dict[str, float] = {}
        delta_elapsed_s: Dict[str, float] = {}
        agg = {
            "nodes": 0, "words": 0, "core_s": 0.0, "check42_s": 0.0,
            "gw_calls": 0, "gw_dead": 0, "gw_states": 0,
        }

        gains = quorum.credit(batch, _quorum_covered(manifest)) if range_quorum >= 2 else None
        for i, r in enumerate(batch):
            acc = str(r.get("account", ""))
            lo, hi = int(r["lo"]), int(r["hi"])
            insert_interval_bisect(epoch_covered, lo, hi)
            gained = insert_interval_bisect(cum_covered, lo, hi)
            if gains is not None:
                gained = gains[i]
            nd = int(r.get("nodes") or 0)
            el = float(r.get("elapsed_s") or 0.0)
            th = int(r.get("threads") or 1)
            cs = float(r["core_s"]) if r.get("core_s") is not None else round(el * th, 2)
            wc = int(r.get("words_count") if r.get("words_count") is not None else (r.get("words") or 0))
            if gained > 0 and acc:
                delta_credit[acc] = delta_credit.get(acc, 0) + gained
                delta_nodes[acc] = delta_nodes.get(acc, 0) + nd
                delta_core_s[acc] = round(delta_core_s.get(acc, 0.0) + cs, 2)
                delta_elapsed_s[acc] = round(delta_elapsed_s.get(acc, 0.0) + el, 3)
            agg["nodes"] += nd
            agg["words"] += wc
            agg["core_s"] = round(agg["core_s"] + cs, 2)
            agg["check42_s"] = round(agg["check42_s"] + float(r.get("check42_s") or 0.0), 2)
            agg["gw_calls"] += int(r.get("gw_calls") or 0)
            agg["gw_dead"] += int(r.get("gw_dead") or 0)
            agg["gw_states"] += int(r.get("gw_states") or 0)

        gz_path = epochs_dir / f"epoch-{epoch_id:04d}.ndjson.gz"
        gz_path.write_bytes(gz_blob)

        header: Dict[str, Any] = {
            "v": 2,
            "epoch": epoch_id,
            "prev_epoch_sha256": prev_sha,
            "leaf_count": len(batch),
            "merkle_root": m_root,
            "raw_sha256": hashlib.sha256(raw_blob).hexdigest(),
            "gzip_sha256": hashlib.sha256(gz_blob).hexdigest(),
            "covered": epoch_covered,
            "agg": agg,
            "delta_credit": delta_credit,
            "delta_nodes": delta_nodes,
            "delta_core_s": delta_core_s,
            "delta_elapsed_s": delta_elapsed_s,
            "sealed_at": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        if range_quorum >= 2:
            header["range_quorum"] = 2
        if words_dir is not None and archive_dir is not None:
            blob, n_chunks, n_missing = _words_archive(batch, words_dir)
            archive_dir.mkdir(parents=True, exist_ok=True)
            (archive_dir / f"epoch-{epoch_id:04d}-words.bin.zst").write_bytes(blob)
            header["words_archive_sha256"] = hashlib.sha256(blob).hexdigest()
            header["words_chunks"] = n_chunks
            header["words_missing"] = n_missing
        header["epoch_sha256"] = hashlib.sha256(b"\x02" + canon_bytes(header)).hexdigest()
        manifest.append(header)
        sealed_new.append(header)

    with manifest_path.open("a", encoding="utf-8") as f:
        for h in sealed_new:
            f.write(canon_bytes(h).decode("utf-8") + "\n")
    _write_ndjson_bytes(active_path, active)
    return sealed_new


def decide_compacted(
    camp_dir: Path,
    campaign: Dict[str, Any],
    now: datetime | None = None,
    audit_rows: Sequence[Dict[str, Any]] | None = None,
) -> Dict[str, Any]:
    """Hot-path O(E + A log K) status.json builder (<100 ms even at 200,000+ chunks).
    Transparently includes legacy `ranges.ndjson` rows if not yet migrated."""
    from volunteer.attest import affine_multiplier

    total_tasks = int(campaign["total_tasks"])
    manifest = _read_ndjson(camp_dir / "epochs" / "manifest.ndjson")
    active = _read_ndjson(camp_dir / "active.ndjson")
    legacy = _read_ndjson(camp_dir / "ranges.ndjson")
    tail = legacy + active

    covered: List[List[int]] = []
    credit: Dict[str, int] = {}
    nodes_by_acc: Dict[str, int] = {}
    core_s_by_acc: Dict[str, float] = {}
    elapsed_by_acc: Dict[str, float] = {}
    totals = {
        "nodes": 0, "words": 0, "core_s": 0.0, "check42_s": 0.0,
        "gw_calls": 0, "gw_dead": 0, "gw_states": 0,
    }
    total_chunks = 0

    for m in manifest:
        total_chunks += int(m["leaf_count"])
        for lo, hi in m["covered"]:
            insert_interval_bisect(covered, int(lo), int(hi))
        for acc, v in (m.get("delta_credit") or {}).items():
            credit[acc] = credit.get(acc, 0) + int(v)
        for acc, v in (m.get("delta_nodes") or {}).items():
            nodes_by_acc[acc] = nodes_by_acc.get(acc, 0) + int(v)
        for acc, v in (m.get("delta_core_s") or {}).items():
            core_s_by_acc[acc] = round(core_s_by_acc.get(acc, 0.0) + float(v), 2)
        for acc, v in (m.get("delta_elapsed_s") or {}).items():
            elapsed_by_acc[acc] = round(elapsed_by_acc.get(acc, 0.0) + float(v), 3)
        agg = m.get("agg") or {}
        for k in totals:
            if isinstance(totals[k], float):
                totals[k] = round(totals[k] + float(agg.get(k, 0.0)), 2)
            else:
                totals[k] += int(agg.get(k, 0))

    two = range_quorum_of(campaign) >= 2
    gains = None
    if two:
        gains = quorum.credit(tail, _quorum_covered(manifest))

    for i, r in enumerate(tail):
        total_chunks += 1
        acc = str(r.get("account", ""))
        lo, hi = max(0, min(total_tasks, int(r["lo"]))), max(0, min(total_tasks, int(r["hi"])))
        if hi <= lo:
            continue
        gained = insert_interval_bisect(covered, lo, hi)
        if gains is not None:
            gained = gains[i]
        nd = int(r.get("nodes") or 0)
        el = float(r.get("elapsed_s") or 0.0)
        th = int(r.get("threads") or 1)
        cs = float(r["core_s"]) if r.get("core_s") is not None else round(el * th, 2)
        wc = int(r.get("words_count") if r.get("words_count") is not None else (r.get("words") or 0))
        if gained > 0 and acc:
            credit[acc] = credit.get(acc, 0) + gained
            nodes_by_acc[acc] = nodes_by_acc.get(acc, 0) + nd
            core_s_by_acc[acc] = round(core_s_by_acc.get(acc, 0.0) + cs, 2)
            elapsed_by_acc[acc] = round(elapsed_by_acc.get(acc, 0.0) + el, 3)
        totals["nodes"] += nd
        totals["words"] += wc
        totals["core_s"] = round(totals["core_s"] + cs, 2)
        totals["check42_s"] = round(totals["check42_s"] + float(r.get("check42_s") or 0.0), 2)
        totals["gw_calls"] += int(r.get("gw_calls") or 0)
        totals["gw_dead"] += int(r.get("gw_dead") or 0)
        totals["gw_states"] += int(r.get("gw_states") or 0)

    done = sum(hi - lo for lo, hi in covered)
    remaining = subtract_from_total(total_tasks, covered)
    perm = str(campaign.get("perm") or "identity")
    perm_a = campaign.get("perm_a")
    if perm_a is None:
        perm_a = affine_multiplier(total_tasks) if perm == "affine-phi-v1" else 1
    auds = audit_rows if audit_rows is not None else _read_ndjson(camp_dir / "audits.ndjson")
    chunks_audited = len(auds)
    audit_mismatches = sum(1 for a in auds if not a.get("match", False))
    gen = (now or datetime.now(timezone.utc)).astimezone(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")
    status = {
        "v": 2,
        "campaign": campaign["id"],
        "mode": "range",
        "generated": gen,
        "total_tasks": total_tasks,
        "covered_tasks": done,
        "done": done,
        "complete": done >= total_tasks and not remaining,
        "open": bool(campaign.get("open", True)),
        "quorum": int(campaign.get("quorum", 2)),
        "perm": perm,
        "perm_a": perm_a,
        "head_epoch": manifest[-1]["epoch"] if manifest else 0,
        "head_epoch_sha256": manifest[-1]["epoch_sha256"] if manifest else GENESIS_PREV,
        "active_rows": len(tail),
        "total_chunks": total_chunks,
        "chunks_accepted": total_chunks,
        "chunks_audited": chunks_audited,
        "audit_mismatches": audit_mismatches,
        "total_nodes": totals["nodes"],
        "total_words": totals["words"],
        "total_core_s": totals["core_s"],
        "total_check42_s": totals["check42_s"],
        "total_gw_calls": totals["gw_calls"],
        "total_gw_dead": totals["gw_dead"],
        "total_gw_states": totals["gw_states"],
        "remaining_intervals": len(remaining),
        "remaining": remaining,
        "totals": totals,
        "n_wus": total_tasks,
        "accepted": done,
        "need0": [],
        "need1": [],
        "disputed": [],
        "credit": dict(sorted(credit.items())),
        "nodes": dict(sorted(nodes_by_acc.items())),
        "elapsed_s": dict(sorted(elapsed_by_acc.items())),
        "core_s": dict(sorted(core_s_by_acc.items())),
    }
    if two:
        confirmed, pending, conflicts = quorum_view(camp_dir, manifest, tail)
        n_ok = quorum.length(confirmed)
        shown: List[List[Any]] = []
        per_owner: Dict[str, int] = {}
        for p in pending:
            if len(shown) < PENDING_SHOWN and per_owner.get(p["owner"], 0) < PENDING_PER_OWNER:
                per_owner[p["owner"]] = per_owner.get(p["owner"], 0) + 1
                shown.append([p["lo"], p["hi"], p["owner"]])
        # done = confirmed.  covered_tasks (run at least once) and remaining (never run) keep
        # their meaning.
        status.update({
            "range_quorum": 2, "done": n_ok, "accepted": n_ok, "confirmed_tasks": n_ok,
            "complete": n_ok >= total_tasks,
            "pending_tasks": quorum.length(quorum.subtract(covered, confirmed)),
            "pending": shown,
            "conflict_count": len(conflicts),
            "range_conflicts": conflicts[:50],
        })
    return status


def _require(ok: bool, message: str) -> None:
    """Like `assert`, but still there under `python -O`."""
    if not ok:
        raise AssertionError(message)


def verify_all_epochs(camp_dir: Path) -> Tuple[int, str, List[List[int]]]:
    """Full offline cryptographic verification of every sealed epoch + hash chain + active tail."""
    epochs_dir = camp_dir / "epochs"
    manifest = _read_ndjson(epochs_dir / "manifest.ndjson")
    prev = GENESIS_PREV
    cum_covered: List[List[int]] = []
    total_leaves = 0

    for idx, m in enumerate(manifest, start=1):
        _require(m["epoch"] == idx, f"Non-sequential epoch {m['epoch']} != {idx}")
        _require(m["prev_epoch_sha256"] == prev, f"Broken hash chain at epoch {idx}")

        header_copy = {k: v for k, v in m.items() if k != "epoch_sha256"}
        expected_sha = hashlib.sha256(b"\x02" + canon_bytes(header_copy)).hexdigest()
        _require(m["epoch_sha256"] == expected_sha, f"Epoch header hash mismatch at epoch {idx}")

        gz_blob = (epochs_dir / f"epoch-{idx:04d}.ndjson.gz").read_bytes()
        _require(hashlib.sha256(gz_blob).hexdigest() == m["gzip_sha256"], f"gzip SHA mismatch at epoch {idx}")
        raw_blob = gzip.decompress(gz_blob)
        _require(hashlib.sha256(raw_blob).hexdigest() == m["raw_sha256"], f"raw SHA mismatch at epoch {idx}")

        raw_lines = [ln for ln in raw_blob.splitlines() if ln]
        _require(len(raw_lines) == m["leaf_count"], f"leaf_count mismatch at epoch {idx}")
        root, _ = merkle_root_and_proof([hashlib.sha256(b"\x00" + ln).digest() for ln in raw_lines])
        _require(root == m["merkle_root"], f"Merkle root mismatch at epoch {idx}")

        ep_cov: List[List[int]] = []
        for ln in raw_lines:
            r = json.loads(ln)
            insert_interval_bisect(ep_cov, int(r["lo"]), int(r["hi"]))
            insert_interval_bisect(cum_covered, int(r["lo"]), int(r["hi"]))
        _require(ep_cov == m["covered"], f"covered intervals mismatch at epoch {idx}")

        total_leaves += len(raw_lines)
        prev = m["epoch_sha256"]

    for fname in ("ranges.ndjson", "active.ndjson"):
        for r in _read_ndjson(camp_dir / fname):
            insert_interval_bisect(cum_covered, int(r["lo"]), int(r["hi"]))
            total_leaves += 1

    return total_leaves, prev, cum_covered
