"""Agreement between two independent runs of the same range chunks (quorum 2).

A chunk [lo, hi) is confirmed when two rows with exactly these ends, from two different owners,
report the same words_sha256 and nodes.  Two such rows that disagree are a conflict.  The second
run replays the ends of the first: chunk ends depend on timing, so they are not comparable otherwise.
This module only judges rows; it does not schedule the second run.
"""
from __future__ import annotations

from typing import Any, Dict, List, Sequence, Tuple


def _owner(row: Dict[str, Any]) -> str:
    return str(row.get("account", "")).lower()


def judge(rows: Sequence[Dict[str, Any]]) -> Tuple[List[List[int]], List[Dict[str, Any]], List[Dict[str, Any]]]:
    """(confirmed, pending, conflicts).

    confirmed: sorted [lo, hi] of the chunks with two agreeing owners.
    pending:   {"lo", "hi", "owner"} of the chunks reported by one owner only; the second run must
               go to a different owner.
    conflicts: {"lo", "hi", "owners"} of the chunks with differing answers.  A conflicting chunk is
               never confirmed, whatever else agrees on it.
    """
    by_chunk: Dict[Tuple[int, int], Dict[Tuple[str, int], set]] = {}
    for r in rows:
        sha, owner = str(r.get("words_sha256") or ""), _owner(r)
        if not sha or not owner or r.get("nodes") is None:
            continue
        key = (int(r["lo"]), int(r["hi"]))
        by_chunk.setdefault(key, {}).setdefault((sha, int(r["nodes"])), set()).add(owner)

    confirmed: List[List[int]] = []
    pending: List[Dict[str, Any]] = []
    conflicts: List[Dict[str, Any]] = []
    for (lo, hi), answers in sorted(by_chunk.items()):
        owners = sorted(set().union(*answers.values()))
        if len(answers) > 1:
            conflicts.append({"lo": lo, "hi": hi, "owners": owners})
        elif len(owners) >= 2:
            confirmed.append([lo, hi])
        else:
            pending.append({"lo": lo, "hi": hi, "owner": owners[0]})
    return confirmed, pending, conflicts
