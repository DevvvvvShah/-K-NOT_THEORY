Here is a distilled field guide of the highest-leverage observations, proof-engineering techniques, and pitfalls uncovered across Chunks 1–4a (Aeneas Lean 4.36 + Mathlib + L42 refinement).

---

### 1. Core Proof-Architecture Breakthroughs

1. **`= ok` Partial Correctness (`loop_ok_decr_nat`) Beats Total `WP.spec` for Imperative Search Loops**
   - In Surface D (`gwalk3`), Rust updates U64 telemetry counters (`w3ray += 1`, `w3full += 1`, `w3dead += 1`) and iterates over all 6 grid neighbors of `tl` and `c`. Proving total termination/non-overflow for irrelevant counters or dead branches wastes hundreds of lines.
   - Instead, prove a 20-line universal combinator `loop_ok_decr_nat` from `Aeneas.Std.loop.eq_1` + `bind_eq_ok` + ordinary `Nat` induction on a decreasing measure.
   - **Key synergy (`ok_of_spec`):** Inside an `= ok` proof, whenever you *do* know a step's preconditions (e.g., `i < 64`, `a < 224`), wrap Aeneas's existing `@[step]` lemmas via:
     ```lean
     theorem ok_of_spec {e : Result α} {P : α → Prop} {r : α}
         (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r
     ```
     This lets you extract `Array.index_usize`, `Array.update`, `Array.index_mut_usize`, `Vec.index`, and scalar arithmetic postconditions with `ok_of_spec (by step)` **without ever unfolding internal Aeneas `Array`/`Vec` definitions**.

2. **Lifting Single-Witness `WP.spec` to Universal Postconditions Without Re-Proving (`wp_spec_to_exists` + `wp_spec_of_ok`)**
   - `multi_need_le` in `Aot.lean` proves an upper bound for *one* fixed site `v`. Instead of modifying or duplicating that 110-line proof to get `∀ v, ...`, apply `wp_spec_to_exists` once on a witness `v0` (giving `e = ok r`) and once on any `v` (giving `e = ok r'`), unify `r = r'` by `Result.ok.inj`, and re-wrap with `wp_spec_of_ok`. Result: `multi_need_le_all` in 10 lines.

3. **Taming Aeneas's Flattened 47-Field Structs & 50-Tuple Loops (`packCollect` + Structure Eta)**
   - Aeneas flattens mutated `Search` fields into giant tuple returns (e.g., `gw_collect_loop1_loop0` returns a 50-tuple).
   - Define a tiny constructor `packCollect (s : Srch) (m status b) := (s.c, ..., s.scr, m, status, b)`.
   - In the inner loop's `done` branch, the tuple matches `packCollect` by **`rfl`**. In the outer loop, `rw [hpack]; dsimp only [packCollect]` collapses all 47 destructured variables so the reconstructed `{ c := s1.c, ..., gw := g1 }` becomes **definitionally equal (`rfl`)** to `{ s1 with gw := g1 }` via Lean 4 structure eta.
   - **Rule of thumb:** Always `subst` or `clear` large struct equalities (`s' = { s with ... }`) *before* invoking `simp` or `scalar_tac`, or heartbeats will explode.

4. **Framing and Compositional Assembly (`Update2Frame`, `WalkFrame`, `GwPrepFrame`, `Update2Split`)**
   - Splitting large `do`-blocks with `rfl`-equal helpers (`Update2Split.lean`: `upd2Tail`, `upd2Mid`, `update2Split2`) keeps goals small and modular.
   - Design frame structures with `.refl`, `.trans`, and direct projections to downstream consumers (`Update2Frame.to_push_pop` for `Push.push_pop_head/tail`, `WalkFrame.to_update2Frame`, `WalkFrame.inv`, `GwPrepFrame.cinfClean`).
   - Crucially, `gwalk3` needs a *stronger* frame (`WalkFrame`: `obs`, `nobs`, `pend`, `npend`, `aot_l` unchanged) than `Update2Frame`, otherwise `PendRel` on row `t` would not survive `gwalk3`!

5. **Threading Postconditions Across Independent Chunks (`AotP : Srch → Prop`)**
   - In `Update2.lean`, parameterizing `AotHyp` and `WalkHyp` by an abstract predicate `AotP : Srch → Prop` (requiring only `AotP s' → AotP { s' with nwit := a2 }`) cleanly threads Surface B's `AotLow` output directly into Surface D's `gwalk3` input without creating circular imports or premature coupling between chunks.

---

### 2. Mathematical & Domain Shortcuts Specific to `u2rs` / `L42`

1. **Singleton `rm` Trick for `Aot.axis_bound`**
   - Instead of building a Rust list of multi-site obligations to feed into `axis_bound`, invoke `axis_bound` *one obligation at a time* with `rm = [(best.val, C.map (axCoord j))]` (where `C ∈ pl` is the corresponding L42 obligation). Every hypothesis of `axis_bound` discharges in 2–4 lines.

2. **Non-Negativity for Free in `need3_multi`**
   - `need3_multi` initializes `tq := t0 = need3_trav ... ≥ 0` and only updates `tq[q]` when `best > tq[q]`. Carrying `t0[q] ≤ tq[q] ≤ min 1000 (axNeed ...)` gives both `0 ≤ tq[q]` and the overflow bound `≤ 1000` in one invariant—no need to prove `0 ≤ multi_need` separately.

3. **`allowedB` (`|x|,|y| ≤ 24`) vs `allowedR` (`|x|,|y| ≤ 27`) Monotonicity**
   - Because Rust's allowed box is strictly *wider* (`allowedR_of_B`), Rust's free-neighbor bitmask `w_f` is a *superset* of L42's `fmask`.
   - Proving `legD_mono_fmask` and `and_ne_mono` shows that extra free-neighbor bits only *decrease* the `legD` / `legHalf` penalty—so Rust's Held-Karp table `D` and heuristic `w_hv` remain sound lower bounds on the gap walk!
   - Bonus geometry fact (`allowedR_nb_in_range`): every `allowedR` cell satisfies `|cx|, |cy| ≤ 27` and `0 ≤ cz ≤ 24` (via `lexgt`), which forces **all 6 grid neighbors** `c - DELTA[k]` strictly inside `[0, 131072)`—discharging `cinf` bounds in `gw_entry2_from` in 5 lines.

4. **Overshoot-Tolerant `trav` Bounds for `wc_pass`**
   - Along the gap walk, `wc_l[rem]` and `wc_h[rem]` are *not* necessarily attained with `=`—the walk visits sites satisfying `co(q_{ml}) ≤ wc_l` and `wc_h ≤ co(q_{mh})`.
   - Combining `L42.SP.trav_le` with `trav_mono` (`gapRemCnt_ge_trav`), plus clamping against `[min q_j tl, max q_j tl]` (`gapRemCnt_ge_trav_clamped`), handles both `rem = 0` (sentinels like `1000`) and `rem ≠ 0` uniformly in one lemma.

5. **`CinfClean` Restoration via `CinfTracked`**
   - Tracking `CinfTracked cinf0 s` ("bit 7 equals `cinf0` everywhere, and every modified cell appears in `w_cl[0..w_ncl)`") proves `cinf_clear_restores_clean`: clearing the low 7 bits (`&&& 128#u8`) along `w_cl` restores `s_out.cinf = cinf0` **identically** (not just `CinfClean`), which is exactly what `push_pop_head/tail` requires!

---

### 3. Critical Bugs & Subtle Edge Cases Caught (Watch Out for These!)

1. **Off-by-one in `Psi.lean` (`upd_psi_head`)**
   - `Psi.lean`'s `upd_psi_head` currently expects `(hnxp : (s.pb.val[(60 + (st.H : Int)).toNat]!).val = (nx : Int))`, whereas `step_push` (`PushPostA`) writes `nx` to `pb[60 + st.H + 1]` (`pb[60 + st.H]` is the *previous* head `st.hp[0]!`).
   - Meanwhile, `upd_psi_tail` correctly uses `60 - (st.T + 1)`. Fix `60 + st.H` to `60 + st.H + 1` in `Psi.lean` during integration!

2. **Missing Invariant `PendLtNobs` for `AddPost`**
   - `Curt2.AddPost` only guarantees `s'.obs[o] = s.obs[o]` for `o ≠ s.nobs.val`. Without carrying `PendLtNobs` (`∀ k < nn, (pent pend t k).toNat < s.nobs.val`), existing pending obligations in row `t` could alias slot `s.nobs.val` and be clobbered by `upd_curtain` / `upd_psi`.

3. **`L42.SP.box_Pv` Fails at `T = 0` for the Closing Vertex**
   - `L42.SP.box_Pv` requires strict `p < w.length`, which excludes `v_{N - T} = v_N` when `T = 0`.
   - Extend to `box_Pv_le` (`p ≤ w.length`) using `hS.1.2.2.1` (`vtx w w.length = 0`) + `ORG_eq` + `box_ORG`.

4. **Direction of `U2rs.gb`**
   - `U2rs.gb l i h` has type **`l[i]! = l[i]'h`** (bang on the left, proof-indexed on the right). Rewriting an Aeneas `Array.index_usize` postcondition `r = a.val[i]'h` into `a.val[i]!` requires `← gb` (or `(gb _ _ h).symm`).

5. **Namespace Shadowing of `Array`**
   - `open Aeneas.Std` brings `Aeneas.Std.Array` (2 args) into scope alongside `_root_.Array` (1 arg, used by `L42`'s `occ : Array Bool`).
   - Either open only `open Aeneas` (without `.Std`) in pure-math files like `WalkGap.lean`, or write `_root_.Array Bool` explicitly when `Aeneas.Std` is open.

---

### 4. Defensive Lean 4.36 & Aeneas Tactic Tricks (Zero `sorry`, Zero `bv_decide`, Zero `native_decide`)

1. **Bitwise & Two's-Complement Arithmetic Without `bv_decide`**
   - **Closed / small-domain values** (`DELTA[0..5]`, `GWKU = 6`, `x ^^^ 1#i32` for `0 ≤ x < 6`, `~~~ 1#i32`): case-split into literals (`six_cases` or `x.val = 0 ∨ ...`) and close with **pure kernel `decide`** (instant and axiom-free).
   - **Symbolic bit-level proofs** (`(x + 1) & !1 = evenUp x` for `Std.I32`, `u8_clear_low7_eq`): use `BitVec.eq_of_getLsbD_eq` + `Nat.testBit_zero`/`Nat.testBit_succ`/`Nat.testBit_two_pow_sub_one` + `@BitVec.toInt_eq_toNat_cond 32` + `Nat.and_two_pow_sub_one_eq_mod`. Instant, tiny, and kernel-checked.
   - Remember that Aeneas `<=` in a `Bool` position (e.g., `ok (i3 <= self2.c.n, ...)`) is definitionally `decide (i3 ≤ self2.c.n)`, bridged via `of_decide_eq_true` / `decide_eq_true` + `scalar_tac`.

2. **`partial_fixpoint` Unfolding Without Loops**
   - Unfold a `partial_fixpoint` function (`pad_lanes`, `keep_shift`) **once** with `rw [f] at hok` (never `simp [f]`), and drive recursion via plain `Nat` induction on the remaining steps (`32 - z.val`, `(b.val + 1).toNat`).
   - For the mutually recursive `w3_dfsc` in D4, follow `SPRINT.md`'s guidance (`dspec` + `dspec_induction` + `dspec_func_admissible`), combined with `WalkAbs.node_dead` / `pop_ok` / `no_walk`.

3. **Writing Implementation-Order-Agnostic Proofs for Unseen Helpers**
   - When a helper's internal branching or conjunct order is unseen (`imax`, `coord`, `freeC`, `addCurtain`, `addCorner`, `upd_tau`):
     - For `coord` on `a ∈ {0, 1, 2}`: case-split `a = 0#i32 ∨ 1#i32 ∨ 2#i32` *before* `unfold`, then `dsimp only; repeat split` and dispatch dead branches with `exfalso; simp_all` / `exfalso; scalar_tac`.
     - For boolean conjunctions (`freeC`): `simp only [Bool.and_eq_true, Bool.not_eq_true', bne_iff_ne, beq_eq_false_iff_ne, beq_iff_eq, ne_eq, decide_eq_true_eq] at h` followed by **`tauto`** extracts each conjunct regardless of order or nesting.
     - For `List` lemmas that vary across Lean 4 releases: prefer `List.mem_map.mpr ⟨p, hp, rfl⟩` over `List.mem_map_of_mem` (whose `f` argument explicitness changed), and prove `drop`/`take` splits by induction using `take_drop_succ` rather than relying on `List.drop_drop` argument order.

4. **Safe `step` Habits**
   - For pair-returning calls (`let (a, b) ← f ...`), prefer `apply WP.spec_bind (...); rintro ⟨a, b⟩ h; dsimp only` over `step with ... as ⟨a, b, h⟩` to avoid binder-splitting ambiguity.
   - For `lift x`: `simp only [lift, bind_ok]` collapses `lift` cleanly; for `Array.index_usize` at concrete literals `0#usize, 1#usize, 2#usize`, `rw [hi, U2rs.gb _ _ (by scalar_tac)]; rfl` (or `← gb`) avoids `(0#usize).val` vs `0` mismatches.
   - Always check existing file tails before appending (e.g., `Aot.lean` already contained `widen_hi_spec` and `need3_hi_loop_spec`) to avoid duplicate-declaration failures on `lake build`.