# W7: N = 52 and small N

Goal: the top theorem for every even `4 ≤ N ≤ 52`, with `walk_hi = N/2 + 6` (32 at N = 52) and target length L up to 54.
Paths as in 04. Starts after W5 is merged. Attached: `05_Len8.lean`.

Four independent parts. A and B change WalkFinish/GapWalk.lean, so one agent does A, then B. C and D can go to a second agent; D last.

| Part | Files | Lines |
|---|---|---|
| A. walk of 32 steps | WalkTables/Heuristic, WalkFinish/{WhNonneg, Env, WitInv, GapWalk, GapSite}, WalkDfs/{Common, Sound, Gwalk3}, Refine/{Node, Step} | 200-300 |
| B. empty tail at depth 1 | WalkFinish/{TablesProof, GapWalk}, Refine/{Node, StartNode, Tree, Body, Step} | 50-80 |
| C. at least 8 letters | L42/SP/Len8.lean (new), Refine/Node, Refine/LeafNode, bridge/Copies | 60 (40 done) |
| D. bounds 50 → 52, L ≤ 54 | listed below | 40-60 |

W6 (prime wiring) also edits Refine/Node.lean, Tree, Body and Step. If it runs at the same time, do A and C first and merge W6 before B and D.

## A. `walk_hi ≤ 32`

### Why the bound 31 is there, and why 32 is still true
The search packs the three step counts into 5 bits each, so each must be below 32. The proof has "a pushed node has depth ≤ w_r" and `w_r ≤ 31`.
For `w_r = 32` it needs "depth **<** w_r". A child is pushed only if `d + 1 + h ≤ w_r`, so `h ≥ 1` is enough. `h ≥ 1` holds for every cell except
the end `tl`, and the search calls `w_hc` only for `r ≠ tl`.

Without `h ≥ 1` the statement is false: do not try to raise 31 to 32 by arithmetic alone.
Evidence: an instrumented binary with `assert!(h >= 1 && d + 1 < w_r)` ran 200 s at N = 52 without a failure (not a proof).

### A1. WhNonneg.lean: `w_h` is positive away from the end
1. `ent_dist_nonneg` → `ent_dist_pos : ent_dist s x y z = ok d → 1 ≤ d.val`. It returns 1, or 16000, or `best + 2` with `best ≥ 0`. The present proof
   carries through; only the final inequality changes. Keep `ent_dist_nonneg` as a corollary.
2. New:
```lean
theorem w_h_pos (s : Srch) (q : Std.I32) (mask : Std.U32) {h : Std.I32} {s' : Srch}
    (h0 : 0 ≤ q.val) (h1 : q.val < 131072)
    (hne : ¬ (s.gw.w_tx.val = L42.cx q.val.toNat ∧ s.gw.w_ty.val = L42.cy q.val.toNat ∧
      s.gw.w_tz.val = L42.cz q.val.toNat))
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) : 1 ≤ h.val
```
   Copy the proof of `w_h_frame_nonneg`. Vector branch: the result is `ent_dist` or something larger. Scalar branch: use `Geometry.cx_spec`, `cy_spec`,
   `cz_spec` for the three coordinates; the first value `h1` is |dx| + |dy| + |dz| ≥ 1; the loop only increases it (the invariant `0 ≤ m` becomes `1 ≤ m`).

### A2. Heuristic.lean: the cache keeps the lower bound
`HcCacheOk` stores an upper bound only. Add a lower one as a parameter:
```lean
def HcCacheOk (s : Srch) (Lo : Nat → Int) (Bound : Nat → Nat → Int) : Prop :=
  ∀ idx < .., .. → key < 131072 * 1024 →
    Lo (key / 1024) ≤ (e % 256 : Int) ∧ (e % 256 : Int) ≤ Bound (key / 1024) (key % 1024)
```
`w_hc_le` gets `(hLo : ∀ q, Lo q ≤ 1)`, its hypothesis on `w_h` gets `Lo r.val.toNat ≤ h.val`, and its conclusion gets `Lo r.val.toNat ≤ h.val`.
Four places in the proof:
- both returns after a miss: pass the new fact on;
- the new entry: `min h 255 ≥ Lo r`, because `Lo r ≤ 1 ≤ 255` and `Lo r ≤ h`;
- the hit: take the first component of `hc`. The key matches, so it is the bound for this `r`.

No separate statement about keys is needed, because the invariant is indexed by the key already.

### A3. Env.lean and WitInv.lean: carry it to `EnvMatch`
Fix `Lo q := if q = env.tl then 0 else 1`.
- `WhOk`, `WhBound`: add the conclusion `(r.val ≠ (env.tl : Int) → 1 ≤ h.val)`.
- `CacheInv.cache : HcCacheOk s1 (fun q => if q = env.tl then 0 else 1) (fun q m => env.H q m)`.
- `hc_inv`: the same new conclusion. `cache_fresh` holds for any `Lo` (its proof is `absurd`).
- `EnvMatch.hhc` (Sound.lean 242): after `0 ≤ h.val` add `(r.val ≠ (env.tl : Int) → 1 ≤ h.val)`. The two constructors (`envMatch_of_tables`, `envMatch_of_inv`)
  get it from `hc_inv`.
- `wit_pass_inv` uses only `(hc_inv ..).1`; its text stays the same.

### A4. GapWalk.lean `hbound` (line 465): prove the new conclusion of `WhBound`
`scratch_T x hx` gives `Tx : GapT ..` with `Tx.htx : w_tx = L42.cx st.tlE`, `hty`, `htz`. Apply `w_h_pos`. If all three coordinates of `r` and `st.tlE`
agree and both are below 131072, then `r = st.tlE`: unfold `L42.cx L42.cy L42.cz`, then `omega`. `st.tlE < 131072` is `hlt R` with `hde`.

### A5. Common.lean and Sound.lean
- Common.lean 304: `hwr_le : w_r ≤ 32`.
- Sound.lean 274: `ValidNode.hdepth : P.depth < env.w_r`.
- 613-615 (`P.ax ≤ 31`), 918 (`Y.ax < 32`), 1395 (`d.val < 32`): the `omega` calls go through with the strict bound.
- 873: destructure the new component `hpos` of `hhc`. Before `hd1_le` (891) add
  `have h1h : 1 ≤ h.val := hpos (by <r ≠ tl>)`. The fact is `hr_ne_tl` (829): `(P.q : Int) + stepDelta k ≠ env.tl`, together with the equation for `r`.
  Then `hd1_lt : P.depth + 1 < env.w_r` from `P.depth + 1 + h ≤ w_r`.
- 941: `hdepth := by rw [hY_d]; exact hd1_lt`.
- the memo lemmas and `packA_unpack` need only `< 32` and do not change.

### A6. The numbers above the search
- GapWalk.lean 507: root depth: `by rw [depth 0 (by omega)]; omega` (needs `0 < R`, and `hR8` gives 8).
- GapSite.lean 80-82: `gapLen ≤ 32`. Refine/Node.lean: `Opts.walk_hi ≤ 32`, `AtWalk.range` `≤ 32`. Refine/Step.lean 397-399: `≤ 32`. WalkDfs/Gwalk3.lean 436: `≤ 32`.
- `grep -nw 31` over WalkDfs, WalkFinish, Refine: the rest must be the 5-bit masks of Memo.lean and `2 ^ 31`.
- The statistics array `w3r` has 57 rows: 32 fits.

Test: an `example` that builds `Opts` for the rcFast configuration at n = 52 (`walk_hi := 32`, `gwk := 9`), by the script used for the others in Top.lean.

## B. The walk may run when the tail is empty
With rcFast and N = 10, 12, 14 the walk runs at depth 1 (`8 ≤ N - 1 ≤ N/2 + 6`), where the head has one letter and the tail none. W1 excluded this with
`Opts.walk_hi_n`. The walk is correct there: the state then has `w3_t0 = -1` (no letter after the end), and `rustT0_neg` is proved.

1. `NodeInv.ends : (1 ≤ st.H + st.T → 1 ≤ st.H) ∧ (2 ≤ st.H + st.T → 1 ≤ st.T)`. This is true: the first letter goes to the head, and a tail step needs
   `1 ≤ H + T`. StartNode: `H + T = 0`, both by `simp`. Head step: `H + 1 ≥ 1`. Tail step: `T + 1 ≥ 1`, and `1 ≤ H` from the old node.
   Users: Tree.lean 168, 181, 246, Step.lean 237, 345, 411, LeafNode.lean 429, Body.lean 164, 250. Give the old form back as a lemma:
   `NodeInv.ends2 : 2 ≤ st.H + st.T → 1 ≤ st.H ∧ 1 ≤ st.T`, so most users change by one name.
2. `AtWalk.ends : 1 ≤ st.H`. In Step.lean 411: from `h1le : 1 ≤ st1.H + st1.T`. Delete `Opts.walk_hi_n`.
3. TablesProof.lean 50-55: remove `hT1` and the argument `hT` of `gap_inj`. Its indices are below `gapLen`, so all positions are at most `N - T - 1`. With
   `1 ≤ H`, no two of them are 0 and N, so the third case of `Pv_inj` closes by `omega`.
4. GapWalk.lean:
   - 28: delete `hT1`.
   - 170-180 `ht0v`: `rcases Nat.eq_zero_or_pos st.T`. Positive: the present proof. Zero: `rw [if_neg ..] at h`, the result is the constant -1, and
     `WalkGap.rustT0_neg hS hN' hG hrel' hT` closes it. Read the generated `else` branch for the exact constant.
   - 240 `ht0lt`: the same two cases, as in `ht1lt` directly below it.
   - 254: `gap_inj` without the last argument.
   - the step with `¬ blocked` uses the tail lemmas of WalkGap.lean, which already split on `st.T`.
5. If another file asks for `1 ≤ st.T` at the walk, first look whether it holds with `t0 = -1` (Rust tests `t0 >= 0` before every use). If one place really
   needs it, stop and report: that would be a finding about N = 10, 12, 14.

## C. A representative word has at least 8 letters
Copy `05_Len8.lean` to `L/L42/SP/Len8.lean`. It proves
```lean
theorem L42.SP.survive_len8 {w : List Nat} (hS : Survive w) (hN : w.length ≤ 52) : 8 ≤ w.length
```
Checked on Lean 4.36.0 and 4.25.2 (15 s; two `decide +kernel` over the letters). Length 4 contradicts `noU1`/`noU2`. Length 6 leaves the hexagons `a b c a' b' c'`, which fail the
curtain condition at i = 0, k = 2. The `ci` glob `L42.SP.+` and the bridge pick the file up without an edit; import it where it is used.

Use:
1. `Opts.n : 4 ≤ c.n.val ∧ c.n.val ≤ 52`. Where a proof needs `6 ≤ n` or `8 ≤ n` (LeafNode: `reducible_representative`, `6 ≤ n ≤ 56`), take it from
   `survive_len8 hS hN'` with `w.length = c.n`.
2. `LibWord.len8` stays a field; `bridge/Copies.lean` and `Join.lean` fill it from `survive_len8`. Remove the exception `c.lib = true → 8 ≤ c.n` if W1 left one.
3. For n = 4 and n = 6 the theorem is then vacuous, and that is correct: no word qualifies. The square is treated by `sep_square` in `Bridge/Bound.lean`.
   Say this in PROOF_STATUS.md, so that nobody reads "every even N from 4" as a claim about the runs at 4 and 6.

## D. The bounds
1. Rule files, `50 → 52`: Face/Base (`FaceWord.len50`), Lib/Node (`LibWord.len50`), Travel/Common (`TNode.len50`), Travel/AotRc (3), Travel/Plane, Tau/Dec (2),
   Tau/Leaf (2), Tau/Node, Tau/Upd. Rename the fields to `len52` with a plain search and replace; `TNode.len52` exists as a theorem, delete it.
2. Base files (changed 48 → 50 by W1), `50 → 52`: Rel (`n_rng`, `hHT`), Geo, Child, Cheap, Curt2 and Psi (49 → 51), Update2, WalkTablesPrep/Entries, Main, Refine/Upd2, Rel2, Body, Tree,
   Node, WalkFinish. Take the list from `git show 29b2a605` and from the later any-N commits.
   Array sizes suffice: `dirs` 57, `pos` and rows 58, `w3r` 57, MAXN 56.
3. Bounds that must stay: 56 (MAXN), 58, 60 (centre of `pb`, `lb`), 224, 131072.
4. A bound that turns out to be false at 52 is a finding: report it with the Rust line. The candidates are `u32` keys. The key of `w_hc` is
   `r * 1024 + m2 < 2^27`, independent of N.
5. lean44, L up to 54. Both proofs derive `heven` before `hN`, so `w.length < 54` and even gives `≤ 52`:
   - `L/L42/Final.lean` 155 and 186: `hL : t.L ≤ 54`.
   - `L/L42/MathPath/Capstone.lean` 30 and 58, `Main.lean` 22, `NoPrime.lean` 46: `hL : t.L ≤ 54`.
   - The target files give `hL` by `decide`; they stay valid.
   None of these files has a copy in `bridge/port` (check again with `find`). If one has, change the copy in the same way and compare with `diff`.
6. Bridge: `Copies.lean`, `Join.lean`, `Bound.lean`: `w.length ≤ 52` and `t.L ≤ 54`. In `Bound.lean` the evenness of w is available (`h2`), as in step 5.

## Order, checks, failure points
Agent 1: A1, A2, A3 (each a file of its own; `lf.py check`), A5, A4, A6, build, commit; then B. Agent 2: C, then D after A and B are merged.
D touches Rel.lean and rebuilds everything: do it once, alone.

| Failure | Action |
|---|---|
| A2: `omega` fails on the new entry | give it `hpk_hv`, `hLo _`, and `h1.val = min ..` as separate facts; do not unfold `Lo` before |
| A3: `Lo` compares Nat with Int | state `Lo` on Nat (`q = env.tl`), and convert once with `r.val = (r.val.toNat : Int)` |
| A5: `hr_ne_tl` out of scope | it is defined in the same branch at 829; if the W5 edit moved it, get `r ≠ tl` again from the negated `if r == self.tl` |
| B4: the `else` branch has a cast | `t0` is the literal `-1#i32`; `decide` or `rfl` for its value |
| D2: time-out in Psi or Curt2 | the bounds enter `omega` as literals; replace them by a hypothesis `N ≤ 52` as W1 did |

## Definition of done
1. `Opts` has `n : 4 ≤ .. ≤ 52`, `walk_hi ≤ 32`, no `walk_hi_n`. Examples check for rcFast at n = 10, 14, 48, 50, 52 and rcFull at 48.
2. `U2rs` and the bridge build; the axioms are the three standard ones.
3. `grep -rnw 50` over the proof files shows only comments and unrelated numbers.
4. `no_short2`, `no_short3`, `no_short6`, `lower_bound` and the bridge theorem accept `t.L ≤ 54`.
5. PROGRESS.md and PROOF_STATUS.md updated.

Not part of this package: `split` other than 12 (W1 or W9 makes it symbolic up to 21), and termination.
