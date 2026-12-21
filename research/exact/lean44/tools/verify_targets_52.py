#!/usr/bin/env python3
"""
tools/verify_targets_52.py — Standalone linear-quandle verifier & Lean 4 Target generator.

Compatible with research/exact/lean44/tools/quandle_counts.py (uses its exact `diagram`
projection for lattice words, and adds general (Z/p)^k matrix quandles for k >= 1,
PD-code parsing, Artin braid closures, Seifert matrices, and connected sums).

Usage:
  python3 tools/verify_targets_52.py --verify          # verify all L<=52 targets & print Lean
  python3 tools/verify_targets_52.py --seeds path.json # also cross-check lattice words in JSON
"""
from __future__ import annotations
import argparse, json, sys
from pathlib import Path
from typing import Dict, List, Sequence, Tuple

# Reuse exact lattice-word projection from tools/quandle_counts.py when available
sys.path.insert(0, str(Path(__file__).resolve().parent))
try:
    from quandle_counts import diagram as lattice_diagram
except ImportError:
    lattice_diagram = None

MatrixInt = List[List[int]]
MatTuple = Tuple[Tuple[int, ...], ...]

# ------------------------------------------------------------------------------
# 1. Exact linear algebra over F_p (zero external dependencies)
# ------------------------------------------------------------------------------

def nullity_mod_p(A: Sequence[Sequence[int]], p: int) -> int:
    if not A:
        return 0
    M = [[x % p for x in row] for row in A]
    m, n = len(M), len(M[0])
    r = 0
    for c in range(n):
        piv = next((i for i in range(r, m) if M[i][c] != 0), None)
        if piv is None:
            continue
        M[r], M[piv] = M[piv], M[r]
        inv = pow(M[r][c], p - 2, p)
        if inv != 1:
            M[r] = [(x * inv) % p for x in M[r]]
        row_r = M[r]
        for i in range(m):
            if i != r and M[i][c] != 0:
                f = M[i][c]
                row_i = M[i]
                M[i] = [(row_i[j] - f * row_r[j]) % p for j in range(n)]
        r += 1
    return n - r


def mat_inv_mod_p(T: Sequence[Sequence[int]], p: int) -> MatrixInt:
    k = len(T)
    A = [[T[i][j] % p for j in range(k)] + [1 if i == j else 0 for j in range(k)] for i in range(k)]
    for c in range(k):
        piv = next((i for i in range(c, k) if A[i][c] != 0), None)
        if piv is None:
            raise ValueError(f"Singular matrix mod {p}: {T}")
        A[c], A[piv] = A[piv], A[c]
        inv = pow(A[c][c], p - 2, p)
        A[c] = [(x * inv) % p for x in A[c]]
        for i in range(k):
            if i != c and A[i][c] != 0:
                f = A[i][c]
                A[i] = [(A[i][j] - f * A[c][j]) % p for j in range(2 * k)]
    return [row[k:] for row in A]


# ------------------------------------------------------------------------------
# 2. Coloring counters for ALL 4 representations (lattice word, PD, braid, Seifert)
# ------------------------------------------------------------------------------

def count_rels_matrix(narcs: int, rels: Sequence[Tuple[int, int, int, int]], p: int, T: MatrixInt) -> int:
    """Exact |Col(D, ((Z/p)^k, T))| for crossing relations (in_arc, out_arc, over_arc, sign)."""
    k = len(T)
    if not rels:
        return p ** k
    N = narcs * k
    ImT = [[((1 if i == j else 0) - T[i][j]) % p for j in range(k)] for i in range(k)]
    M = []
    for a, b, o, sg in rels:
        u_in, u_out = (a, b) if sg > 0 else (b, a)
        for ri in range(k):
            row = [0] * N
            row[u_out * k + ri] = (row[u_out * k + ri] + 1) % p
            for cj in range(k):
                row[u_in * k + cj] = (row[u_in * k + cj] - T[ri][cj]) % p
                row[o * k + cj] = (row[o * k + cj] - ImT[ri][cj]) % p
            M.append(row)
    return p ** nullity_mod_p(M, p)


def pd_to_rels(pd: Sequence[Tuple[int, int, int, int]]) -> Tuple[int, List[Tuple[int, int, int, int]]]:
    """Convert standard Knot Atlas PD code [[a,b,c,d], ...] (1-indexed edges, under-in a -> under-out c)
    into (narcs, [(in_arc, out_arc, over_arc, sign), ...])."""
    if not pd:
        return 1, []
    edges = sorted({e for x in pd for e in x})
    parent = {e: e for e in edges}
    def find(x):
        while parent[x] != x:
            parent[x] = parent[parent[x]]
            x = parent[x]
        return x
    for a, b, c, d in pd:
        ra, rb = find(b), find(d)
        if ra != rb:
            parent[rb] = ra
    roots = sorted({find(e) for e in edges})
    arc_id = {r: i for i, r in enumerate(roots)}
    n_edges = len(edges)
    rels = []
    for a, b, c, d in pd:
        sg = 1 if (b % n_edges) == (d - 1) % n_edges else -1
        rels.append((arc_id[find(a)], arc_id[find(c)], arc_id[find(b)], sg))
    return len(roots), rels


def count_seifert(V: Sequence[Sequence[int]], p: int, T: MatrixInt) -> int:
    k = len(T)
    if not V:
        return p ** k
    g = len(V)
    N = g * k
    M = [[0] * N for _ in range(N)]
    for i in range(g):
        for j in range(g):
            vt, vv = V[j][i] % p, V[i][j] % p
            if vt:
                for a in range(k):
                    for b in range(k):
                        M[i * k + a][j * k + b] = (M[i * k + a][j * k + b] + vt * T[a][b]) % p
            if vv:
                for a in range(k):
                    M[i * k + a][j * k + a] = (M[i * k + a][j * k + a] - vv) % p
    return p ** (k + nullity_mod_p(M, p))


def count_braid(strands: int, word: Sequence[int], p: int, T: MatrixInt) -> int:
    k = len(T)
    Tinv = mat_inv_mod_p(T, p)
    N = strands * k
    state = [
        [[1 if (a == bk and s == bs) else 0 for bs in range(strands) for bk in range(k)] for a in range(k)]
        for s in range(strands)
    ]
    def mm(A, B):
        out = [[0] * N for _ in range(k)]
        for i in range(k):
            for l in range(k):
                ail = A[i][l]
                if ail:
                    Bl, oi = B[l], out[i]
                    for j in range(N):
                        oi[j] = (oi[j] + ail * Bl[j]) % p
        return out
    ImT = [[((1 if i == j else 0) - T[i][j]) % p for j in range(k)] for i in range(k)]
    ImTi = [[((1 if i == j else 0) - Tinv[i][j]) % p for j in range(k)] for i in range(k)]
    for g in word:
        idx = abs(g) - 1
        x, y = state[idx], state[idx + 1]
        if g > 0:
            Tx, ImTy = mm(T, x), mm(ImT, y)
            state[idx], state[idx + 1] = y, [[(Tx[i][j] + ImTy[i][j]) % p for j in range(N)] for i in range(k)]
        else:
            Tiy, ImTix = mm(Tinv, y), mm(ImTi, x)
            state[idx], state[idx + 1] = [[(Tiy[i][j] + ImTix[i][j]) % p for j in range(N)] for i in range(k)], x
    M = []
    for s in range(strands):
        for a in range(k):
            row = state[s][a][:]
            row[s * k + a] = (row[s * k + a] - 1) % p
            M.append(row)
    return p ** nullity_mod_p(M, p)


def count_word(word: str, p: int, T: MatrixInt) -> List[int]:
    if lattice_diagram is None:
        raise RuntimeError("Run from research/exact/lean44/tools so quandle_counts.py is importable")
    na, rels = lattice_diagram(word)
    Tinv = mat_inv_mod_p(T, p)
    return sorted({count_rels_matrix(na, rels, p, T), count_rels_matrix(na, rels, p, Tinv)})


def block_diag(*mats: MatrixInt) -> MatrixInt:
    n = sum(len(m) for m in mats)
    out = [[0] * n for _ in range(n)]
    off = 0
    for m in mats:
        k = len(m)
        for i in range(k):
            for j in range(k):
                out[off + i][off + j] = m[i][j]
        off += k
    return out


# ------------------------------------------------------------------------------
# 3. Verified Knot Library (Seifert matrices <= 9_49 + Knot Atlas braids 10_124..161)
# ------------------------------------------------------------------------------

SEIFERT: Dict[str, MatrixInt] = {
    "0_1": [],
    "3_1": [[-1, 0], [-1, -1]],
    "4_1": [[1, 0], [-1, -1]],
    "5_1": [[-1,-1,0,-1],[0,-1,0,0],[-1,-1,-1,-1],[0,-1,0,-1]],
    "5_2": [[-1,-1],[0,-2]],
    "6_1": [[1,0],[1,-2]],
    "6_2": [[1,0,0,0],[-1,-1,-1,-1],[-1,0,-1,0],[-1,0,-1,-1]],
    "6_3": [[-1,0,0,0],[-1,-1,0,0],[-1,-1,1,1],[0,0,0,1]],
    "7_1": [[-1,-1,-1,0,-1,-1],[0,-1,-1,0,0,-1],[0,0,-1,0,0,0],[-1,-1,-1,-1,-1,-1],[0,-1,-1,0,-1,-1],[0,0,-1,0,0,-1]],
    "7_2": [[-1,1],[0,-3]],
    "7_3": [[-1,-1,-1,-1],[0,-1,0,-1],[0,-1,-1,-1],[0,0,0,-2]],
    "7_4": [[-2,0],[-1,-2]],
    "7_5": [[-1,0,-1,0],[0,-1,-1,0],[0,0,-2,0],[0,-1,-1,-1]],
    "7_6": [[-1,0,0,0],[-1,-1,0,0],[-1,-1,1,-1],[0,0,0,-1]],
    "7_7": [[1,0,0,0],[-1,-1,0,-1],[0,0,1,0],[-1,0,-1,-1]],
    "8_1": [[1,0],[-1,-3]],
    "8_2": [[1,0,0,0,0,0],[-1,-1,-1,-1,-1,-1],[-1,0,-1,-1,0,-1],[-1,0,0,-1,0,0],[-1,0,-1,-1,-1,-1],[-1,0,0,-1,0,-1]],
    "8_3": [[2,0],[-1,-2]],
    "8_4": [[1,0,0,0],[1,1,1,0],[1,0,1,0],[1,1,1,-2]],
    "8_5": [[-1,0,0,-1,-1,-1],[0,1,0,0,0,0],[-1,0,-1,-1,-1,-1],[0,-1,0,-1,-1,-1],[0,-1,0,0,-1,0],[0,-1,0,0,-1,-1]],
    "8_6": [[1,0,0,0],[0,-1,0,-1],[1,-1,-2,-1],[0,0,0,-1]],
    "8_7": [[-1,0,0,0,0,0],[0,1,0,0,1,0],[-1,0,-1,0,0,0],[-1,1,-1,1,1,1],[0,0,0,0,1,0],[0,1,0,0,1,1]],
    "8_8": [[-1,0,0,0],[-1,-1,0,0],[0,0,1,0],[1,1,-1,2]],
    "8_9": [[1,0,0,0,0,0],[1,1,0,0,1,0],[-1,-1,-1,-1,-1,-1],[-1,-1,0,-1,-1,0],[1,0,0,0,1,0],[-1,-1,0,-1,-1,-1]],
    "8_10": [[-1,0,0,0,0,0],[-1,-1,0,0,0,0],[-1,-1,1,0,1,0],[-1,-1,1,1,1,1],[0,0,0,0,1,0],[-1,-1,1,0,1,1]],
    "8_11": [[1,0,0,0],[-1,-1,1,-1],[1,0,-2,1],[-1,0,0,-1]],
    "8_12": [[-1,-1,0,0],[0,1,0,0],[-1,0,1,-1],[0,0,0,-1]],
    "8_13": [[-1,0,0,0],[0,2,0,0],[-1,0,-1,0],[-1,-1,-1,1]],
    "8_14": [[1,0,0,0],[-1,-1,0,1],[0,0,-1,-1],[1,0,0,-2]],
    "8_15": [[-1,-1,-1,-1],[0,-2,-1,-2],[0,-1,-2,-1],[0,-1,-1,-2]],
    "8_16": [[1,0,0,0,-1,0],[0,-1,0,0,0,0],[1,0,1,0,-1,0],[1,-1,1,1,-1,1],[0,-1,0,0,-1,0],[1,-1,1,0,-1,1]],
    "8_17": [[1,0,0,0,0,0],[1,1,0,1,0,0],[-1,-1,-1,-1,-1,-1],[1,0,0,1,0,0],[0,-1,0,0,-1,0],[0,-1,0,0,-1,-1]],
    "8_18": [[1,0,0,0,-1,0],[0,-1,0,0,0,0],[0,-1,-1,0,0,0],[1,-1,-1,1,-1,1],[0,-1,-1,0,-1,0],[1,0,-1,0,-1,1]],
    "8_19": [[-1,0,0,0,0,0],[-1,-1,0,0,0,0],[-1,-1,-1,-1,0,-1],[-1,-1,0,-1,0,0],[0,0,-1,-1,-1,-1],[-1,-1,0,-1,0,-1]],
    "8_20": [[-1,-1,-1,-1],[0,0,-1,-1],[0,-1,0,-1],[0,0,-1,0]],
    "8_21": [[-1,-1,-1,-1],[0,-2,-1,-2],[0,-1,0,-1],[0,-1,-1,-2]],
    "9_42": [[1,0,0,0],[-1,0,1,-1],[1,1,-2,1],[-1,0,1,0]],
    "9_43": [[-1,-1,-1,-1,0,0],[0,-1,-1,0,0,0],[0,0,1,0,0,0],[0,-1,-1,-1,0,0],[0,-1,0,-1,-1,0],[0,0,0,0,-1,-1]],
    "9_44": [[-1,-1,0,-1],[0,0,0,-1],[0,0,1,0],[0,-1,1,-2]],
    "9_45": [[0,2,-1,-1],[1,1,1,0],[0,0,1,0],[0,1,-1,0]],
    "9_46": [[3,2],[1,0]],
    "9_47": [[-1,0,-1,-1,0,0],[-1,-1,-1,-1,0,0],[0,0,-1,-1,-1,0],[0,0,0,1,0,0],[0,0,0,1,1,0],[-1,0,-1,0,0,-1]],
    "9_48": [[1,0,0,0],[0,1,0,0],[1,0,1,1],[-1,-1,0,-1]],
    "9_49": [[-1,1,-1,1],[0,-2,0,-1],[0,0,-1,1],[0,-1,0,-2]],
}
for cname, parts in [
    ("3_1#3_1", ("3_1", "3_1")), ("3_1#-3_1", ("3_1", "3_1")),
    ("3_1#4_1", ("3_1", "4_1")), ("3_1#5_1", ("3_1", "5_1")),
    ("3_1#-5_1", ("3_1", "5_1")), ("3_1#-5_2", ("3_1", "5_2")),
    ("3_1#5_2", ("3_1", "5_2")), ("4_1#4_1", ("4_1", "4_1")),
]:
    SEIFERT[cname] = block_diag(*(SEIFERT[p] for p in parts))

BRAIDS: Dict[str, Tuple[int, List[int]]] = {
    "10_124": (3, [1,1,1,1,1,2,1,1,1,2]),
    "10_125": (3, [1,1,1,1,1,-2,-1,-1,-1,-2]),
    "10_128": (4, [1,1,1,2,1,1,2,2,3,-2,3]),
    "10_132": (4, [1,1,1,-2,-1,-1,-2,-3,2,-3,-3]),
    "10_136": (5, [1,-2,1,-2,-3,2,2,4,-3,4]),
    "10_139": (3, [1,1,1,1,2,1,1,1,2,2]),
    "10_140": (4, [1,1,1,-2,-1,-1,-1,-2,-3,2,-3]),
    "10_145": (4, [-1,-1,-2,1,-2,-1,-3,-2,1,-2,-3]),
    "10_152": (3, [-1,-1,-1,-2,-2,-1,-1,-2,-2,-2]),
    "10_153": (4, [-1,-1,-1,-2,-1,-1,3,2,2,2,3]),
    "10_155": (3, [1,1,1,2,-1,-1,2,-1,-1,2]),
    "10_161": (3, [-1,-1,-1,-2,1,-2,-1,-1,-2,-2]),
}

def knot_counts(name: str, p: int, T: MatrixInt) -> List[int]:
    Tinv = mat_inv_mod_p(T, p)
    if name in SEIFERT:
        return sorted({count_seifert(SEIFERT[name], p, T), count_seifert(SEIFERT[name], p, Tinv)})
    s, w = BRAIDS[name]
    return sorted({count_braid(s, w, p, T), count_braid(s, w, p, Tinv)})

# Target catalog to verify (L = 46, 48, 50, 52)
TARGETS_46_52 = [
    ("7_2", 46, [(23, [[7]], [529]), (31, [[4]], [961])]),
    ("7_5", 46, [(17, [[16]], [289]), (23, [[4]], [529])]),
    ("7_6", 46, [(19, [[18]], [361]), (31, [[22]], [961])]),
    ("8_21", 46, [(5, [[4]], [25]), (7, [[3]], [49])]),
    ("3_1#4_1", 46, [(5, [[4]], [25]), (7, [[3]], [49])]),
    ("8_3", 48, [(43, [[25]], [1849]), (47, [[6]], [2209])]),
    ("8_7", 48, [(23, [[22]], [529]), (59, [[19]], [3481])]),
    ("9_42", 48, [(17, [[5]], [289]), (23, [[13]], [529])]),
    ("8_1", 50, [(43, [[5]], [1849]), (29, [[14]], [841])]),
    ("8_2", 50, [(71, [[16]], [5041]), (73, [[5]], [5329])]),
    ("8_4", 50, [(59, [[3]], [3481]), (67, [[52]], [4489])]),
    ("8_5", 50, [(7, [[3]], [49]), (7, [[6]], [49])]),
    ("8_6", 50, [(37, [[12]], [1369]), (47, [[3]], [2209])]),
    ("8_8", 50, [(29, [[18]], [841]), (37, [[7]], [1369])]),
    ("8_9", 50, [(5, [[4]], [25]), (11, [[3]], [121])]),
    ("8_10", 50, [(3, [[2]], [9]), (7, [[3, 1, 0], [0, 3, 1], [0, 0, 3]], [117649])]),
    ("8_11", 50, [(7, [[3]], [49]), (5, [[2]], [25])]),
    ("8_13", 50, [(29, [[28]], [841]), (53, [[3]], [2809])]),
    ("8_14", 50, [(31, [[30]], [961]), (71, [[25]], [5041])]),
    ("8_16", 50, [(43, [[5]], [1849]), (59, [[33]], [3481])]),
    ("9_47", 50, [(37, [[22]], [1369]), (43, [[20]], [1849])]),
    ("3_1#5_1", 50, [(3, [[2]], [9]), (11, [[7]], [121])]),
    ("3_1#-5_1", 50, [(3, [[2]], [9]), (11, [[7]], [121])]),
    ("3_1#-5_2", 50, [(3, [[2]], [9]), (11, [[3]], [121])]),
    ("8_12", 52, [(19, [[7]], [361]), (79, [[9]], [6241])]),
    ("8_15", 52, [(3, [[2]], [9]), (11, [[10]], [121])]),
    ("8_17", 52, [(37, [[36]], [1369]), (47, [[4]], [2209])]),
    ("8_18", 52, [(3, [[2]], [27]), (5, [[4]], [25])]),
    ("4_1#4_1", 52, [(11, [[5]], [1331]), (19, [[6]], [6859])]),
]

CONFIRMED_LEN = {
    "0_1": 4, "3_1": 24, "4_1": 30, "5_1": 34, "5_2": 36,
    "6_1": 40, "6_2": 40, "6_3": 40, "3_1#3_1": 40, "3_1#-3_1": 40, "8_19": 42,
    "7_1": 44, "7_3": 44, "7_4": 44, "7_7": 44, "8_20": 44,
    "7_2": 46, "7_5": 46, "7_6": 46, "8_21": 46, "3_1#4_1": 46,
    "8_3": 48, "8_7": 48, "9_42": 48,
    "8_1": 50, "8_2": 50, "8_4": 50, "8_5": 50, "8_6": 50, "8_8": 50, "8_9": 50,
    "8_10": 50, "8_11": 50, "8_13": 50, "8_14": 50, "8_16": 50, "9_47": 50,
    "3_1#5_1": 50, "3_1#-5_1": 50, "3_1#-5_2": 50,
    "8_12": 52, "8_15": 52, "8_17": 52, "8_18": 52, "4_1#4_1": 52,
}
DEFENSIVE_9_10 = ["9_43","9_44","9_45","9_46","9_48","9_49"] + list(BRAIDS.keys())

def main() -> None:
    ap = argparse.ArgumentParser()
    ap.add_argument("--verify", action="store_true", help="verify counts & strict separation")
    ap.add_argument("--seeds", type=str, default=None, help="optional seeds.json of lattice words to cross-check")
    args = ap.parse_args()

    seeds = json.loads(Path(args.seeds).read_text()) if args.seeds else {}

    for name, L, qs in TARGETS_46_52:
        blockers = [k for k, lk in CONFIRMED_LEN.items() if lk < L]
        if L >= 50:
            blockers += [k for k in DEFENSIVE_9_10 if k != name]
        for p, T, exp in qs:
            got = knot_counts(name, p, T)
            assert got == exp, f"Count mismatch on {name} p={p} T={T}: got {got}, exp {exp}"
            assert got[0] > p ** len(T), f"Trivial count on {name} p={p}"
            if name in seeds:
                got_w = count_word(seeds[name], p, T)
                assert got_w == exp, f"Seed word mismatch on {name}: word={got_w}, exp={exp}"
        for b in blockers:
            ok = any(not (set(knot_counts(b, p, T)) & set(exp)) for p, T, exp in qs)
            assert ok, f"SEPARATION FAILURE: {name} (L={L}) not separated from {b}"
        q_lean = ", ".join(f"(⟨{p}, {len(T)}, {T}⟩, {exp})" for p, T, exp in qs)
        print(f'  ⟨"{name}", {L}, [{q_lean}]⟩,')

    print(f"\nOK: Verified all {len(TARGETS_46_52)} targets (0 count mismatches, 0 blocker collisions).", file=sys.stderr)

if __name__ == "__main__":
    main()
