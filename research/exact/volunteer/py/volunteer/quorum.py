"""Agreement between two independent runs of range tasks (campaign field range_quorum = 2).

u2rs ends a chunk where its time limit (-max-secs) happens to fall, so the second run of a task range
rarely cuts it where the first one did.  Two things confirm a range [lo, hi):

  * rows with exactly these ends from two different owners that report the same words_sha256 and nodes;
  * a row of one owner, and rows of other owners that tile it exactly, whose words_sum256 (the sum
    mod 2^256 of the SHA-256 of each word) and nodes add up to those of the row.  Both are additive
    over disjoint task ranges, so the two runs found the same words with the same number of nodes.

A comparison that disagrees is a conflict: its range is never confirmed, whatever else agrees on it.
This module only judges rows; the controller schedules the second run.

Intervals are half open.  An "interval list" is sorted and disjoint: [[lo, hi], ...].
"""
from __future__ import annotations

from bisect import bisect_left, bisect_right, insort
from typing import Any, Dict, Iterable, List, Optional, Sequence, Set, Tuple

MOD = 1 << 256
Row = Dict[str, Any]
Intervals = List[List[int]]


# --- interval lists -------------------------------------------------------------------------------

def merge(ivs: Iterable[Sequence[int]]) -> Intervals:
    out: Intervals = []
    for lo, hi in sorted((int(a), int(b)) for a, b in ivs):
        if hi <= lo:
            continue
        if out and lo <= out[-1][1]:
            out[-1][1] = max(out[-1][1], hi)
        else:
            out.append([lo, hi])
    return out


def add(ivs: Intervals, lo: int, hi: int) -> None:
    """Add [lo, hi) to the interval list, in place."""
    if hi <= lo:
        return
    i = bisect_left(ivs, [lo, -1])
    if i > 0 and ivs[i - 1][1] >= lo:
        i -= 1
    j = i
    while j < len(ivs) and ivs[j][0] <= hi:
        lo, hi = min(lo, ivs[j][0]), max(hi, ivs[j][1])
        j += 1
    ivs[i:j] = [[lo, hi]]


def inside(ivs: Intervals, lo: int, hi: int) -> Intervals:
    """The parts of [lo, hi) that are in the interval list."""
    i = max(0, bisect_right(ivs, [lo, hi]) - 1)
    out: Intervals = []
    while i < len(ivs) and ivs[i][0] < hi:
        a, b = max(lo, ivs[i][0]), min(hi, ivs[i][1])
        if a < b:
            out.append([a, b])
        i += 1
    return out


def outside(ivs: Intervals, lo: int, hi: int) -> Intervals:
    """The parts of [lo, hi) that are not in the interval list."""
    out: Intervals = []
    cur = lo
    for a, b in inside(ivs, lo, hi):
        if a > cur:
            out.append([cur, a])
        cur = b
    if cur < hi:
        out.append([cur, hi])
    return out


def subtract(a: Intervals, b: Intervals) -> Intervals:
    return [seg for lo, hi in a for seg in outside(b, lo, hi)]


def length(ivs: Iterable[Sequence[int]]) -> int:
    return sum(hi - lo for lo, hi in ivs)


# --- judging --------------------------------------------------------------------------------------

def owner_of(row: Row) -> str:
    return str(row.get("account", "")).lower()


def _sum_of(row: Row) -> Optional[int]:
    s = str(row.get("words_sum256") or "")
    return int(s, 16) if len(s) == 64 else None


def judge(rows: Sequence[Row], known: Sequence[Sequence[int]] = ()
          ) -> Tuple[Intervals, List[Dict[str, Any]], List[Dict[str, Any]]]:
    """(confirmed, pending, conflicts).

    confirmed: interval list of the task ranges that two different owners agree on.
    pending:   {"lo", "hi", "owner"}: ranges that still need a run by someone other than owner.
               Entries overlap only where rows overlap without nesting.
    conflicts: {"lo", "hi", "owners"}: ranges with differing answers.

    known: ranges confirmed before (sealed); a row inside them asks for no further run.
    """
    usable = [r for r in rows if owner_of(r) and r.get("nodes") is not None and r.get("words_sha256")
              and int(r["hi"]) > int(r["lo"])]
    ok: Intervals = []
    bad: Dict[Tuple[int, int], Set[str]] = {}

    # identical ends
    same: Dict[Tuple[int, int], List[Row]] = {}
    for r in usable:
        same.setdefault((int(r["lo"]), int(r["hi"])), []).append(r)
    for (lo, hi), group in same.items():
        sums = {s for s in (_sum_of(r) for r in group) if s is not None}
        owners = {owner_of(r) for r in group}
        if len({(str(r["words_sha256"]), int(r["nodes"])) for r in group}) > 1 or len(sums) > 1:
            bad.setdefault((lo, hi), set()).update(owners)
        elif len(owners) >= 2:
            add(ok, lo, hi)

    # one row against an exact tiling by rows of other owners
    pieces = sorted(((int(r["lo"]), int(r["hi"]), owner_of(r), _sum_of(r), int(r["nodes"]))
                     for r in usable if _sum_of(r) is not None))
    starts = [p[0] for p in pieces]

    def has_sum(r: Row) -> bool:
        return _sum_of(r) is not None and bool(r.get("words_sha256")) and r.get("nodes") is not None

    def contained(lo: int, hi: int, owner: str):
        """Rows of other owners inside [lo, hi), in the order of their lower end."""
        for k in range(bisect_left(starts, lo), bisect_left(starts, hi)):
            p = pieces[k]
            if p[1] <= hi and p[2] != owner:
                yield p

    for a, b, owner, s, nodes in pieces:
        # sums[p]: the (sum, nodes) of the tilings of [a, p).  Two distinct values are enough: adding
        # the same later pieces keeps them distinct, so at least one of them differs from the row.
        sums: Dict[int, Dict[Tuple[int, int], Set[str]]] = {a: {(0, 0): set()}}
        for lo, hi, other, ps, pn in contained(a, b, owner):
            for (cs, cn), who in list(sums.get(lo, {}).items()):
                slot = sums.setdefault(hi, {})
                key = ((cs + ps) % MOD, cn + pn)
                if key in slot or len(slot) < 2:
                    slot.setdefault(key, set()).update(who | {other})
        for key, who in sums.get(b, {}).items():
            if key == (s, nodes):
                add(ok, a, b)
            else:
                bad.setdefault((a, b), set()).update(who | {owner})

    conflicted = merge(bad)
    confirmed = subtract(ok, conflicted)
    conflicts = [{"lo": lo, "hi": hi, "owners": sorted(o)} for (lo, hi), o in sorted(bad.items())]

    # What still needs a second run.  Rows with a words_sum256 come first, longest first; a row inside
    # an earlier one is a piece of its second run, not something to check by itself.  A row without a
    # sum can only be checked by identical ends, so it absorbs nothing.
    refs: List[Tuple[int, int]] = []               # of rows with a sum, sorted
    summed: Intervals = []                         # their union
    seen: Set[Tuple[int, int]] = set()
    pending: List[Dict[str, Any]] = []
    widest = 0
    settled = merge(confirmed + [list(iv) for iv in known])
    # every row asks, also one without a hash: else its range would never be run again
    asking = [r for r in rows if owner_of(r) and int(r["hi"]) > int(r["lo"])]
    for r in sorted(asking, key=lambda r: (not has_sum(r), int(r["lo"]) - int(r["hi"]), int(r["lo"]), owner_of(r))):
        lo, hi, owner = int(r["lo"]), int(r["hi"]), owner_of(r)
        if not outside(settled, lo, hi) or (lo, hi) in seen or not outside(conflicted, lo, hi):
            continue
        reached = lo                               # how far a tiling by other owners has got
        if not has_sum(r):
            if not outside(summed, lo, hi):
                continue
        else:
            k = bisect_left(refs, (lo - widest, 0))
            while k < len(refs) and refs[k][0] <= lo and refs[k][1] < hi:
                k += 1
            if k < len(refs) and refs[k][0] <= lo:
                continue
            insort(refs, (lo, hi))
            add(summed, lo, hi)
            widest = max(widest, hi - lo)
            ends = {lo}
            for plo, phi, _, _, _ in contained(lo, hi, owner):
                if plo in ends:
                    ends.add(phi)
                    reached = max(reached, phi)
        seen.add((lo, hi))
        # not cut down by what is confirmed already: only a run from `reached` to hi completes the tiling
        if reached < hi:
            pending.append({"lo": reached, "hi": hi, "owner": owner})
    pending.sort(key=lambda p: (p["lo"], p["hi"], p["owner"]))
    return confirmed, pending, conflicts


def credit(rows: Sequence[Row], exclude: Intervals) -> List[int]:
    """Tasks credited to each row, in submission order: every task counts for the first two different
    owners that ran it.  Ranges in `exclude` (sealed before) count for nobody."""
    once: Intervals = []
    twice: Intervals = [list(iv) for iv in exclude]
    own: Dict[str, Intervals] = {}
    out: List[int] = []
    for r in rows:
        lo, hi, mine = int(r["lo"]), int(r["hi"]), own.setdefault(owner_of(r), [])
        gain = 0
        for a, b in outside(mine, lo, hi):
            for c, d in outside(twice, a, b):
                gain += d - c
                for e, f in inside(once, c, d):
                    add(twice, e, f)
                add(once, c, d)
        add(mine, lo, hi)
        out.append(gain)
    return out
