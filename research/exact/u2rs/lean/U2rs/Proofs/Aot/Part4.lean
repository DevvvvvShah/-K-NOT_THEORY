import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
import U2rs.Proofs.Aot.Part3

/-! Part 4 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

theorem mem_sglList_iff (sg : Nat → Option Int) (n : Nat) (v : Int) :
    v ∈ sglList sg n ↔ ∃ k < n, sg k = some v := by
  induction n with
  | zero => simp [sglList]
  | succ n ih =>
    simp only [sglList, List.mem_append]
    cases h : sg n with
    | none =>
      simp [Option.toList, ih]
      constructor
      · rintro ⟨k, hk, hsg⟩
        exact ⟨k, by omega, hsg⟩
      · rintro ⟨k, hk, hsg⟩
        by_cases hkn : k = n
        · subst hkn; rw [h] at hsg; cases hsg
        · exact ⟨k, by omega, hsg⟩
    | some w =>
      simp [Option.toList, ih]
      constructor
      · rintro (⟨k, hk, hsg⟩ | rfl)
        · exact ⟨k, by omega, hsg⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨k, hk, hsg⟩
        by_cases hkn : k = n
        · subst hkn; rw [h] at hsg; exact Or.inr (Option.some.inj hsg).symm
        · exact Or.inl ⟨k, by omega, hsg⟩

theorem foldr_min_le_init (L : List Int) (c : Int) : L.foldr min c ≤ c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact le_trans (min_le_right _ _) ih

theorem init_le_foldr_max (L : List Int) (c : Int) : c ≤ L.foldr max c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

theorem rLo_le_left (ca cb : Int) (rs : List Int) : rLo ca cb rs ≤ ca :=
  le_trans (foldr_min_le_init rs (min ca cb)) (min_le_left ca cb)

theorem rLo_le_right (ca cb : Int) (rs : List Int) : rLo ca cb rs ≤ cb :=
  le_trans (foldr_min_le_init rs (min ca cb)) (min_le_right ca cb)

theorem left_le_rHi (ca cb : Int) (rs : List Int) : ca ≤ rHi ca cb rs :=
  le_trans (le_max_left ca cb) (init_le_foldr_max rs (max ca cb))

theorem right_le_rHi (ca cb : Int) (rs : List Int) : cb ≤ rHi ca cb rs :=
  le_trans (le_max_right ca cb) (init_le_foldr_max rs (max ca cb))

theorem wp_spec_to_exists {α : Type} {e : Result α} {P : α → Prop} (h : WP.spec e P) :
    ∃ r, e = ok r ∧ P r := by
  cases e with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis err k => exact ((WP.spec_vis err k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem wp_spec_of_ok {α : Type} {e : Result α} {r : α} {P : α → Prop}
    (he : e = ok r) (hr : P r) : WP.spec e P := by
  rw [he]
  simp only [WP.spec_ok]
  exact hr

/-- `cfg::imax` is the maximum. -/
theorem imax_spec (a b : Std.I32) : u2rs.cfg.imax a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold u2rs.cfg.imax
  split
  · simp only [WP.spec_ok]
    first
    | have h : b.val ≤ a.val := (by scalar_tac); omega
    | have h : a.val ≤ b.val := (by scalar_tac); omega
  · simp only [WP.spec_ok]
    first
    | have h : b.val ≤ a.val := (by scalar_tac); omega
    | have h : a.val ≤ b.val := (by scalar_tac); omega

/-- `cfg::coord a p` returns axis `a` of point `p` (for `a ∈ {0, 1, 2}` and `0 ≤ p < 131072`). -/
theorem coord_spec (a p : Std.I32) (ha0 : 0 ≤ a.val) (ha3 : a.val < 3)
    (hp0 : 0 ≤ p.val) (hp1 : p.val < 131072) :
    u2rs.cfg.coord a p ⦃ r => r.val = axCoord a.val.toNat p.val.toNat ⦄ := by
  have hcases : a = 0#i32 ∨ a = 1#i32 ∨ a = 2#i32 := by
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
    · exact Or.inl (IScalar.eq_of_val_eq h)
    · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
    · exact Or.inr (Or.inr (IScalar.eq_of_val_eq h))
  rcases hcases with rfl | rfl | rfl
  · unfold u2rs.cfg.coord
    simp only [↓reduceIte, show ((0#i32).val : Int).toNat = 0 by decide]
    exact WP.spec_mono (Geometry.cx_spec p hp0) (fun _ hr => hr.1)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((1#i32 : Std.I32) = 0#i32) by decide, ↓reduceIte,
      show ((1#i32).val : Int).toNat = 1 by decide]
    exact WP.spec_mono (Geometry.cy_spec p hp0) (fun _ hr => hr.1)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((2#i32 : Std.I32) = 0#i32) by decide,
      show ¬ ((2#i32 : Std.I32) = 1#i32) by decide, ↓reduceIte,
      show ((2#i32).val : Int).toNat = 2 by decide]
    exact WP.spec_mono (Geometry.cz_spec p hp0 hp1) (fun _ hr => hr.1)

theorem usize_hcast_i32_val (q : Std.Usize) (hq : q.val < 3) :
    (UScalar.hcast IScalarTy.I32 q).val = (q.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

/-- Clearing bit 0 of a non-negative `i32` (`x & !1`) rounds down to an even integer. -/
theorem i32_and_not_one_val (x : Std.I32) (hx0 : 0 ≤ x.val) :
    (x &&& ~~~ 1#i32).val = x.val - x.val % 2 := by
  have hnot : (~~~ (1#i32)).bv = BitVec.ofNat 32 (2 * (2 ^ 31 - 1)) := by decide
  have hx_lt : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have hx_cond := @BitVec.toInt_eq_toNat_cond 32 x.bv
  have hx_val : x.val = x.bv.toInt := rfl
  have hx_nat : x.bv.toNat < 2 ^ 31 ∧ x.val = (x.bv.toNat : Int) := by
    rw [hx_val, hx_cond] at hx0 ⊢
    split_ifs at hx0 ⊢ <;> omega
  set m : Nat := 2 * (x.bv.toNat / 2) with hm
  have hm_lt : m < 2 ^ 31 := by omega
  have hbv : (x &&& ~~~ 1#i32).bv = BitVec.ofNat 32 m := by
    have hand : (x &&& ~~~ 1#i32).bv = BitVec.and x.bv (~~~ (1#i32)).bv := rfl
    rw [hand, hnot]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change (x.bv &&& BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).getLsbD j = (BitVec.ofNat 32 m).getLsbD j
    rw [BitVec.getLsbD_and]
    have hnot_bit : (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).getLsbD j = decide (0 < j) := by
      show Nat.testBit (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).toNat j = decide (0 < j)
      have htn : (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).toNat = 2 * (2 ^ 31 - 1) := by
        rw [BitVec.toNat_ofNat]
        norm_num
      rw [htn]
      cases j with
      | zero => decide
      | succ k =>
        rw [Nat.testBit_succ]
        have hdiv : 2 * (2 ^ 31 - 1) / 2 = 2 ^ 31 - 1 := by norm_num
        rw [hdiv, Nat.testBit_two_pow_sub_one]
        simp only [decide_eq_decide]
        omega
    have hm_bit : (BitVec.ofNat 32 m).getLsbD j = (x.bv.getLsbD j && decide (0 < j)) := by
      show Nat.testBit (BitVec.ofNat 32 m).toNat j = (Nat.testBit x.bv.toNat j && decide (0 < j))
      have htn : (BitVec.ofNat 32 m).toNat = m := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htn]
      cases j with
      | zero =>
        simp [Nat.testBit_zero]
        omega
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : m / 2 = x.bv.toNat / 2 := by omega
        rw [hdiv]
        simp
    rw [hnot_bit, hm_bit]
  have hr_val : (x &&& ~~~ 1#i32).val = (x &&& ~~~ 1#i32).bv.toInt := rfl
  rw [hr_val, hbv, @BitVec.toInt_eq_toNat_cond 32 (BitVec.ofNat 32 m)]
  have htn : (BitVec.ofNat 32 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn]
  split_ifs <;> omega

/-- Rust's `(x + 1) & !1` equals L42's `evenUp x` for non-negative `x`. -/
theorem evenUp_eq_and_not_one (x i4 : Std.I32) (hx0 : 0 ≤ x.val) (hi4 : i4.val = x.val + 1) :
    (i4 &&& ~~~ 1#i32).val = L42.evenUp x.val := by
  rw [i32_and_not_one_val i4 (by omega), hi4]
  unfold L42.evenUp
  omega

/-- Lift `multi_need_le` from a witness site `v0` to all sites whose bit is set in `m`. -/
theorem multi_need_le_all (m : Std.U64) (c0 ct l h t0 : Std.I32)
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -32 ≤ l.val) (hlh : l.val ≤ h.val) (hh : h.val ≤ 31)
    (ht0 : t0.val = L42.trav c0.val ct.val l.val h.val)
    (v0 : Int) (hv01 : -32 ≤ v0) (hv02 : v0 ≤ 31) (hbit0 : m.bv.getLsbD (v0 + 32).toNat = true) :
    u2rs.search.Search.multi_need m c0 ct l h t0 ⦃ r =>
      ∀ v : Int, -32 ≤ v → v ≤ 31 → m.bv.getLsbD (v + 32).toNat = true →
        r.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) ⦄ := by
  obtain ⟨r, hok, _⟩ :=
    wp_spec_to_exists (multi_need_le m c0 ct l h t0 hc0 hct hl hlh hh ht0 v0 hv01 hv02 hbit0)
  refine wp_spec_of_ok hok ?_
  intro v hv1 hv2 hbit
  obtain ⟨r', hok', hle'⟩ :=
    wp_spec_to_exists (multi_need_le m c0 ct l h t0 hc0 hct hl hlh hh ht0 v hv1 hv2 hbit)
  have hrr' : r = r' := by
    have h : ok r = ok r' := hok.symm.trans hok'
    have heq : r' = r := (WP.spec_ok (p := fun x => r' = x) r).mp
      (by rw [h]; exact (WP.spec_ok (p := fun x => r' = x) r').mpr rfl)
    exact heq.symm
  rw [hrr']
  exact hle'

/-! ## 11. Pending-obligation relation `PendRel` and `AotLow` postcondition -/

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

/-- Refinement relation between row `li` (of length `np`) of `s.pend` and the L42 pending list `pl`:
every Rust pending entry is valid (in-bounds, not the ray obligation, valid sites, `MaskOk`, accurate
`c1` for single-site obligations) and has an L42 obligation in `pl` whose sites are a subset of its
Rust sites; and `pl` satisfies `PendNodup`. -/
structure PendRel (s : Srch) (li np : Std.Usize) (pl : List L42.Ob) : Prop where
  hli : li.val < s.pend.val.length
  hnp : np.val ≤ 224
  nodup : PendNodup pl
  hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  no_ray : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val
  ob_cnt_le : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≤ 56
  ob_site_ok : ∀ k < np.val,
    ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val < 131072
  ob_c1_ok : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 →
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[0]!).val =
        L42.cx ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[1]!).val =
        L42.cy ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[2]!).val =
        L42.cz ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat
  ob_mask_ok : ∀ k < np.val,
    MaskOk (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!)
  ob_sub : ∀ k < np.val,
    ∃ C ∈ pl, ∀ p ∈ C,
      ∃ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
        ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val.toNat = p

/-- Postcondition on `s'.aot_l` after `aot_ok`: each axis lower bound stored in `aot_l` is
non-negative, even, at least `s'.cnt`, and at most L42's `evenUp (c_q + axNeed_q)`. -/
def AotLow (s' : Srch) (c : L42.Cnt) (a b : Nat) (pl : List L42.Ob) : Prop :=
  (∀ j < 3, 0 ≤ (s'.aot_l.val[j]!).val ∧ (s'.aot_l.val[j]!).val % 2 = 0 ∧
    (s'.cnt.val[j]!).val ≤ (s'.aot_l.val[j]!).val) ∧
  (s'.aot_l.val[0]!).val ≤ L42.evenUp ((c.x : Int) + L42.axNeed L42.cx a b pl) ∧
  (s'.aot_l.val[1]!).val ≤ L42.evenUp ((c.y : Int) + L42.axNeed L42.cy a b pl) ∧
  (s'.aot_l.val[2]!).val ≤ L42.evenUp ((c.z : Int) + L42.axNeed L42.cz a b pl)

theorem entryOb_eq (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (hpr : PendRel s li np pl) (k : Nat) (hk : k < np.val) :
    entryOb s li.val k = some (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!) := by
  unfold entryOb
  have hlt := hpr.hoi1 k hk
  rw [List.getElem?_eq_getElem hlt, U2rs.gb s.obs.val _ hlt]

theorem sglList_hrs {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRel s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgOf s li.val j) np.val, ∃ p, [p] ∈ pl ∧ axCoord j p = v := by
  intro v hv
  obtain ⟨k, hk, hsg⟩ := (mem_sglList_iff _ _ _).mp hv
  unfold sgOf at hsg
  rw [entryOb_eq s li np pl hpr k hk] at hsg
  dsimp only at hsg
  set ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
  by_cases hcnt : ob.cnt.val = 1
  · rw [if_pos hcnt] at hsg
    have hv_eq : (ob.c1.val[j]!).val = v := Option.some.inj hsg
    obtain ⟨hc0, hc1, hc2⟩ := hpr.ob_c1_ok k hk hcnt
    obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
    obtain ⟨hC_ne, hC_nd⟩ := hpr.nodup C hC_mem
    have hall : ∀ x ∈ C, x = (ob.site.val[0]!).val.toNat := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := hC_sub x hx
      have hu0 : u = 0 := by rw [hcnt] at hu; omega
      subst hu0
      exact hux.symm
    have hCs : C = [(ob.site.val[0]!).val.toNat] :=
      nodup_all_eq_singleton C (ob.site.val[0]!).val.toNat hC_ne hC_nd hall
    subst hCs
    refine ⟨(ob.site.val[0]!).val.toNat, hC_mem, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hv_eq]; exact hc0.symm
    · rw [← hv_eq]; exact hc1.symm
    · rw [← hv_eq]; exact hc2.symm
  · rw [if_neg hcnt] at hsg
    cases hsg

theorem sglList_bounds {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRel s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgOf s li.val j) np.val, -32 ≤ v ∧ v ≤ 31 := by
  intro v hv
  obtain ⟨k, hk, hsg⟩ := (mem_sglList_iff _ _ _).mp hv
  unfold sgOf at hsg
  rw [entryOb_eq s li np pl hpr k hk] at hsg
  dsimp only at hsg
  set ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
  by_cases hcnt : ob.cnt.val = 1
  · rw [if_pos hcnt] at hsg
    have hv_eq : (ob.c1.val[j]!).val = v := Option.some.inj hsg
    obtain ⟨hc0, hc1, hc2⟩ := hpr.ob_c1_ok k hk hcnt
    have hs0 := hpr.ob_site_ok k hk 0 (by rw [hcnt]; omega)
    have hs0_0 : 0 ≤ (ob.site.val[0]!).val := hs0.1
    have hs0_1 : (ob.site.val[0]!).val < 131072 := hs0.2
    have hp_lt : (ob.site.val[0]!).val.toNat < 131072 := by omega
    have hb := axCoord_bounds j (ob.site.val[0]!).val.toNat hp_lt
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hv_eq, hc0]; exact hb
    · rw [← hv_eq, hc1]; exact hb
    · rw [← hv_eq, hc2]; exact hb
  · rw [if_neg hcnt] at hsg
    cases hsg

/-! ## 12. `need3_lo`, `need3_hi`, `need3_multi_any`, `need3_loop`, `need3_trav` -/

theorem need3_lo_spec (s : Srch) (li np : Std.Usize)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgOf s li.val j) np.val).foldr min (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_lo
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_lo_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1 hr) ?_
  intro r hr' j hj
  rw [hr' j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, hi]
  · simp [Array.make, axCoord, hi1]
  · simp [Array.make, axCoord, hi2]

theorem need3_hi_spec (s : Srch) (li np : Std.Usize)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgOf s li.val j) np.val).foldr max (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_hi
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_hi_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1 hr) ?_
  intro r hr' j hj
  rw [hr' j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, hi]
  · simp [Array.make, axCoord, hi1]
  · simp [Array.make, axCoord, hi2]

end Aot
end U2rs
