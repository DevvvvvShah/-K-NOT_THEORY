# Item F: `N = 52` (32-Step Walk & Length Bounds `≤ 52`, `L ≤ 54`)

- **Status**: Free.
  - **Part A** (`walk_hi ≤ 32`) can start immediately after **Item C** (in parallel with Item D!).
  - **Part D** (`50 → 52`, `L ≤ 54`) touches `Rel.lean` (full rebuild) and should run **once**, after Items D, E, and Part A have merged.
  - **Parts B & C** from `../05_n52_smallN.md` are **skipped** per `SPEC.md` (`N >= 36` only) and `HANDOFF.md`: `L42/SP/Len8.lean` (`survive_len8`) is already merged on `claude/issues` and used in `Bridge/Campaign.lean`, and `Opts.walk_hi_n` already accepts `walk_hi = N/2 + 6` for all `16 ≤ N ≤ 52` (and accepts `N = 8..14` if run with `walk_hi < 8`).
- **Reference plan**: `../05_n52_smallN.md` (Parts A & D).

---

## 1. Part A — Why `walk_hi = 32` Works Without Changing 5-Bit Packing

In `w3_dfsc`, the 3 axis step counts `(ax, ay, az)` are packed into 5 bits each (`< 32`).
Previously, the proof carried `ValidNode.hdepth : P.depth ≤ env.w_r` with `env.w_r ≤ 31`, giving `ax, ay, az ≤ P.depth ≤ 31`.

At `N = 52`, `rcFast` sets `walk_hi = 52 / 2 + 6 = 32`. You **cannot** raise `31 → 32` by arithmetic alone because `depth = 32` overflows 5 bits.
Instead, the mathematical invariant is **strict**:
- Every non-target cell `r ≠ tl` has `w_h(r, mask) ≥ 1`.
- `w3_dfsc` only pushes a child at depth `d + 1` when `r ≠ tl` and `d + 1 + h ≤ w_r`.
- Therefore `d + 1 ≤ w_r - h ≤ w_r - 1 < w_r` (`≤ 31` when `w_r ≤ 32`)!

### Lemma Dependency Chain for Part A

```mermaid
flowchart LR
    ED["WhNonneg.lean<br/>ent_dist_pos : 1 <= d.val"] --> WH["WhNonneg.lean<br/>w_h_pos : q != tl -> 1 <= h.val"]
    WH --> HC["WalkTables/Heuristic.lean<br/>HcCacheOk s Lo Bound<br/>w_hc_le preserves Lo (key/1024)"]
    HC --> EV["WalkFinish/{Env,WitInv}.lean<br/>Lo q := if q = env.tl then 0 else 1<br/>WhOk, WhBound, CacheInv, hc_inv"]
    EV --> GW["WalkFinish/GapWalk.lean<br/>hbound proves r != tl -> 1 <= h<br/>via w_h_pos + cx/cy/cz injectivity"]
    GW --> EM["WalkDfs/Common & Sound<br/>hwr_le : w_r <= 32<br/>EnvMatch.hhc adds r != tl -> 1 <= h<br/>ValidNode.hdepth : P.depth < env.w_r"]
    EM --> NUM["GapSite, Gwalk3, Refine/{Node,Step}<br/>bump walk_hi / gapLen 31 -> 32"]
```

### Key Lemmas in Part A
1. **`WalkFinish/WhNonneg.lean`**:
   - `ent_dist_pos : ent_dist s x y z = ok d → 1 ≤ d.val` (returns `1`, `WINF = 16000`, or `best + 2` with `best ≥ 0`; keep `ent_dist_nonneg` as a 1-line corollary).
   - `w_h_pos`: when `0 ≤ q < 131072` and `(w_tx, w_ty, w_tz) ≠ (cx q, cy q, cz q)`, `w_h s q mask = ok (h, s') → 1 ≤ h.val` (vector branch via `ent_dist_pos`; scalar branch via `|dx| + |dy| + |dz| ≥ 1` preserved by the loop).
2. **`WalkTables/Heuristic.lean`**:
   - Parameterize `HcCacheOk (s : Srch) (Lo : Nat → Int) (Bound : Nat → Nat → Int)` with `Lo (key / 1024) ≤ (e % 256 : Int) ≤ Bound (key / 1024) (key % 1024)`.
   - Thread `(hLo : ∀ q, Lo q ≤ 1)` into `w_hc_le`; on cache write, `min h 255 ≥ Lo r` follows from `Lo r ≤ 1 ≤ 255` and `Lo r ≤ h`.
3. **`WalkFinish/{Env,WitInv,GapWalk}.lean`**:
   - Fix `Lo q := if q = env.tl then 0 else 1` in `CacheInv`, `WhOk`, `WhBound`, `hc_inv`.
   - In `GapWalk.lean` (`hbound`), apply `w_h_pos` using `scratch_T` (`Tx.htx`, `hty`, `htz`) and injectivity of `(cx, cy, cz)` on `< 131072`.
   - At `hP0` (root depth = 0): `0 < env.w_r` follows from `8 ≤ R`.
4. **`WalkDfs/{Common,Sound,Gwalk3}.lean` & `Refine/{Node,Step}.lean` & `WalkFinish/GapSite.lean`**:
   - `DfsEnv.hwr_le : w_r ≤ 32`; `ValidNode.hdepth : P.depth < env.w_r`.
   - In `Sound.lean`, combine `hr_ne_tl` (`(P.q : Int) + stepDelta k ≠ env.tl`) with the new `EnvMatch.hhc` lower bound to get `1 ≤ h.val`, hence `P.depth + 1 < env.w_r`. All `< 32` packing checks (`P.ax ≤ 31`, `Y.ax < 32`, `packA_unpack`) close unchanged.
   - Bump `31 → 32` in `GapSite.lean`, `Gwalk3.lean`, `Refine/Node.lean` (`Opts.walk_hi`, `AtWalk.range`), and `Refine/Step.lean`. (Leave 5-bit masks `31` in `Memo.lean` and `2^31` untouched.)

---

## 2. Part D — Sweeping Length Bounds `50 → 52` and Target Bound `L ≤ 54`

Run as a single clean sweep after Items D, E, and Part A merge:

| Layer | Files | Change |
|---|---|---|
| **Rule files** | `Face/Base`, `Lib/Node`, `Travel/{Common,AotRc,Plane}`, `Tau/{Dec,Leaf,Node,Upd}`, `Plane/NodeInv` | Rename `len50` → `len52`, bump `≤ 50` → `≤ 52` (delete redundant `TNode.len52` theorem) |
| **Base & Refine** | `Rel` (`n_rng`, `hHT`), `Geo`, `Child`, `Cheap`, `Curt2` & `Psi` (`49 → 51`), `Update2`, `WalkTablesPrep/Entries`, `Main`, `Refine/{Upd2,Rel2,Body,Tree,Node,Top}`, `WalkFinish/*` | Bump `50 → 52` (keep `MAXN = 56`, `58`, `60`, `224`, `131072` unchanged) |
| **`lean44`** | `L42/Final.lean`, `L42/MathPath/{Capstone,Main,NoPrime}.lean` | Bump `hL : t.L ≤ 54` (evenness gives `w.length < 54 → w.length ≤ 52`; verify no stale copy in `bridge/port`) |
| **`bridge`** | `Bridge/{Copies,Join,Bound}.lean` | Bump `w.length ≤ 52`, `t.L ≤ 54` (`Campaign.lean` already has `hL : t.L ≤ 54`) |

- **Sanity check**: `Opts` example for `rcFast` at `N = 52` (`walk_hi = 32`, `gwk = 9`, `split = 12`).
- **Trap**: In `Curt2` / `Psi`, keep `N ≤ 52` as a hypothesis rather than substituting the literal `52` into `omega` to avoid tactic timeouts.
