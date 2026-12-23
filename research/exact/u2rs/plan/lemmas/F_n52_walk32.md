# Item F: `N = 52` (32-Step Walk & Length Bounds `≤ 52`, `L ≤ 54`)

- **Status**: Free.
  - **Part A** (`walk_hi ≤ 32`) can start immediately after **Item C** (in parallel with Item D!).
  - **Part D** (`50 → 52`, `L ≤ 54`) touches `Rel.lean` (full rebuild) and should run **once**, after Items D, E, and Part A have merged.
  - **Parts B & C** from `../05_n52_smallN.md` are **skipped** per `SPEC.md` (`N >= 36` only) and `HANDOFF.md`: `L42/SP/Len8.lean` (`survive_len8`) is already merged on `claude/issues` and used in `Bridge/Campaign.lean`, and `Opts.walk_hi_n` already accepts `rcFast` for all `16 ≤ N ≤ 52` (and `N = 8..14` if run with `walk_hi < 8`).
- **Reference plan**: `../05_n52_smallN.md` (Parts A & D).

---

## 1. Part A — Why `walk_hi = 32` Works Without Changing 5-Bit Packing

In `w3_dfsc`, the 3 axis step counts `(ax, ay, az)` are packed into 5 bits each (`< 32`).
Currently `ValidNode.hdepth : P.depth ≤ env.w_r` (`Sound.lean:274`) with `env.hwr_le : w_r ≤ 31` (`Common.lean:304`) gives `ax, ay, az ≤ 31`.

At `N = 52`, `rcFast` sets `walk_hi = 52 / 2 + 6 = 32`. You **cannot** raise `31 → 32` by arithmetic alone because `depth = 32` overflows 5 bits.
Instead, sharpen the lower bound by 1 bit:
- Every non-target cell `r ≠ tl` has `w_h(r, mask) ≥ 1`.
- `w3_dfsc` only pushes a child at depth `d + 1` when `r ≠ tl` (`hr_ne_tl` at `Sound.lean:829`) and `d + 1 + h ≤ w_r`.
- Therefore `d + 1 ≤ w_r - h ≤ w_r - 1 < w_r` (`≤ 31` when `w_r ≤ 32`)!

### Exact 6-Link Lemma Chain (Audited Against `claude/issues`)

```mermaid
flowchart LR
    L1["1. WalkFinish/WhNonneg.lean<br/>ent_dist_pos : 1 <= d.val<br/>w_h_pos : q != tl -> 1 <= h.val"] --> L2["2. WalkTables/Heuristic.lean:841,906<br/>HcCacheOk s (Lo : Nat -> Int) Bound<br/>w_hc_le preserves Lo (key/1024)"]
    L2 --> L3["3. WalkFinish/{Env,WitInv}.lean<br/>Lo q := if q = env.tl then 0 else 1<br/>WhOk, WhBound, CacheInv, hc_inv"]
    L3 --> L4["4. WalkFinish/GapWalk.lean:465,507<br/>hbound: w_h_pos + cx/cy/cz injectivity<br/>hP0.hdepth: 0 < env.w_r from hR8"]
    L4 --> L5["5. WalkDfs/{Common,Sound}.lean<br/>hwr_le : w_r <= 32 (Common:304)<br/>ValidNode.hdepth : P.depth < env.w_r (Sound:274)<br/>Sound:873 hpos + Sound:829 hr_ne_tl"]
    L5 --> L6["6. Exact 5 remaining 31 -> 32 sites<br/>GapSite:82, Gwalk3:436,<br/>Node, Step:397-399, Top:424-451"]
```

### Concrete Oracle Tips for Part A
1. **`WalkFinish/WhNonneg.lean`**:
   - `ent_dist_pos : ent_dist s x y z = ok d → 1 ≤ d.val` (returns `1`, `WINF = 16000`, or `best + 2` with `best ≥ 0`; keep `ent_dist_nonneg` as a 1-line corollary).
   - `w_h_pos`: when `0 ≤ q < 131072` and `(w_tx, w_ty, w_tz) ≠ (cx q, cy q, cz q)`, `w_h s q mask = ok (h, s') → 1 ≤ h.val` (vector branch via `ent_dist_pos`; scalar branch via `|dx| + |dy| + |dz| ≥ 1`, invariant `1 ≤ m`).
2. **`WalkTables/Heuristic.lean` (lines 841, 906)**:
   - Change `HcCacheOk (s : Srch) (Lo : Nat → Int) (Bound : Nat → Nat → Int)` to `Lo (key / 1024) ≤ (e % 256 : Int) ∧ (e % 256 : Int) ≤ Bound (key / 1024) (key % 1024)`.
   - Add `(hLo : ∀ q, Lo q ≤ 1)` to `w_hc_le`. **Tactic tip**: on cache write (`min h 255`), feed `hLo _`, `Lo r ≤ h.val`, and `h1.val = min ...` as separate facts to `omega` without unfolding `Lo`.
3. **`WalkFinish/{Env,WitInv}.lean`**:
   - Fix `Lo q := if q = env.tl then 0 else 1` (keep `Lo` on `Nat`, convert `r.val = (r.val.toNat : Int)` once).
   - `cache_fresh` (`Env.lean:92`) holds for any `Lo` without change (`absurd`).
   - Add `(r.val ≠ (env.tl : Int) → 1 ≤ h.val)` to `WhOk`, `WhBound`, `hc_inv`. `wit_pass_inv` uses only `(hc_inv ..).1`.
4. **`WalkFinish/GapWalk.lean` (lines 465, 507)**:
   - In `hbound`, apply `w_h_pos` using `Tx.htx/hty/htz` from `scratch_T`; if `(cx r, cy r, cz r) = (cx tlE, cy tlE, cz tlE)` with both `< 131072`, `unfold L42.cx L42.cy L42.cz; omega` gives `r = tlE`.
   - At line 507 (`hP0.hdepth`), `0 < env.w_r` follows from `hR8` (`8 ≤ R`).
5. **`WalkDfs/{Common,Sound}.lean`**:
   - `Common.lean:304`: `hwr_le : w_r ≤ 32`. `Sound.lean:274`: `ValidNode.hdepth : P.depth < env.w_r`.
   - At `Sound.lean:873`, destructure the new `hpos` from `hEc.hhc` and apply it to existing `hr_ne_tl` (`Sound.lean:829`) → `1 ≤ h.val` → `P.depth + 1 < env.w_r`. All 5-bit checks (`Sound.lean:613–615, 919, 1395`) close automatically!
6. **Exact 5 remaining `31 → 32` sites** (audited via `git grep -nw 31`):
   - `WalkFinish/GapSite.lean:82` (`gapLen ≤ 32`), `WalkDfs/Gwalk3.lean:436` (`walk_hi ≤ 32`), `Refine/Node.lean` (`Opts.walk_hi`, `AtWalk.range`), `Refine/Step.lean:397–399`, `Refine/Top.lean:424–451`.
   - **Do NOT touch**: `WalkDfs/Memo.lean` (`31#u32` 5-bit masks), `Refine/StartNode.lean:95` (`≤ 31`), `WalkDfs/Common.lean:93` (`2 ^ 31`).

---

## 2. Part D — Exact Audit for `50 → 52` and `t.L ≤ 54`

Run once after Items D, E, and Part A merge (touches `Rel.lean` → full rebuild):

| Layer | Exact Files & Lines | Change |
|---|---|---|
| **Rule `len50` structs (3)** | `Face/Base.lean:37`, `Lib/Node.lean:26`, `Travel/Common.lean:18` | Rename `len50 → len52` (`w.length ≤ 52`) + delete redundant `TNode.len52` (`Travel/Common.lean:32`); search-and-replace `.len50 → .len52` across `Face/*`, `Lib/*`, `Travel/*`, `Refine/{Enter,GapOK}` |
| **Other rule/base files** | `Rel` (`n_rng`, `hHT`), `Child`, `Cheap`, `Curt2` & `Psi` (`49 → 51`), `Update2`, `WalkTablesPrep/Entries`, `Main`, `Plane/NodeInv`, `Tau/{Dec,Leaf,Node,Upd,Ray}`, `Refine/{Upd2,Rel2,Body,Tree,Node,Top}`, `WalkFinish/*` | Bump `50 → 52` (`Geo.lean` already bumped in Item C; keep `MAXN = 56`, `58`, `60`, `224`, `131072` unchanged) |
| **`lean44/L42/` (6 sites)** | `Final.lean` (155, 186), `MathPath/Capstone.lean` (30, 58), `MathPath/Main.lean` (22), `MathPath/NoPrime.lean` (46) | Bump `hL : t.L ≤ 52 → 54` (evenness gives `w.length < 54 → w.length ≤ 52`; zero copies in `bridge/port`) |
| **`bridge`** | `Bridge/{Copies,Join,Bound}.lean` | Bump `w.length ≤ 52`, `t.L ≤ 54` (`Bridge/Campaign.lean:95` **already has `t.L ≤ 54`**!) |

- **Timeout trap**: In `Curt2` and `Psi`, keep `N ≤ 52` as a hypothesis rather than substituting literal `52` into `omega`.
- **Sanity check**: Add `Opts` example for `rcFast` at `N = 52` (`walk_hi = 32`, `gwk = 9`, `split = 12`) in `Refine/Top.lean`.
