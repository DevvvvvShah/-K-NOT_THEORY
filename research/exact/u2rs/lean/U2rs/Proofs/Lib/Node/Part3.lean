import U2rs.Proofs.Lib.Table
import U2rs.Proofs.Pend
import U2rs.Proofs.Geo
import L42.SP.State
import U2rs.Proofs.Lib.Node.Part2

/-! Part 3 of 4 of `U2rs.Proofs.Lib.Node` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Lib

theorem lib_obs_from_spec {w : List Nat} {H T : Nat} (hw : LibWord w) (base key : Std.I32) (t : Std.Usize)
    (i0 m : Nat) (hi0 : i0 < w.length) (hbase : base.val = (Pv w i0 : Int))
    (hm : m ≤ 6) (hkey : key.val = (m * 46656 + codeL (arc w i0 m) : Nat)) :
    ∀ (j : Nat) (i : Std.Usize), 232 - i.val = j → ∀ (s : Srch) (nn : Std.Usize), LibNode s w H T →
      t.val < s.pend.val.length → 224 ≤ s.obs.val.length → s.nobs.val ≤ 224 → nn.val ≤ 224 →
      u2rs.search.Search.lib_obs_from s i key base t nn ⦃ p =>
        p.1.1 = true ∧ Added w H T s p.2 t.val nn.val p.1.2.val ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i hi s nn _ _ _ _ _
    rw [u2rs.search.Search.lib_obs_from]
    have : i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_true, WP.spec_ok]
    exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
  | succ j ih =>
    intro i hi s nn hL ht hobs hnobs hnn
    rw [u2rs.search.Search.lib_obs_from]
    have hil : i.val < 232 := by omega
    have : ¬ i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_false]
    have hkl : i.val < u2rs.libtab.LIB_KEY.val.length := by simp; omega
    step as ⟨i1, hi1⟩
    by_cases hk : i1 != key
    · simp only [hk, ite_true, WP.spec_ok]
      exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
    · simp only [hk, Bool.false_eq_true, ite_false]
      have hk' : i1 = key := Std.IScalar.eq_of_val_eq (by simpa using hk)
      obtain ⟨e, he⟩ := lib_table_match i.val hil
      have hea : e.1 = arc w i0 m := by
        refine he.arc_eq _ (arc_small hw _ _) (by simpa using hm) ?_
        rw [gb _ _ hkl, ← hi1, hk', hkey]; simp
      have harc : e.1 = (rotN i0 w).take e.1.length := by
        rw [hea, length_arc]; exact arc_take w i0 m (by have := hw.len8; omega)
      step as ⟨i2, hi2⟩
      rw [PW_eq, bind_ok]
      have h3 : (224#usize : Std.Usize).val = 224 := by simp
      by_cases h2 : i2 ≥ 224#usize
      · simp only [h2, ite_true, WP.spec_ok]
        exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
      · simp only [h2, ite_false]
        have h2' : s.nobs.val + 1 < 224 := by
          have : ¬ 224 ≤ i2.val := fun h => h2 (by show (224#usize : Std.Usize).val ≤ i2.val; rw [h3]; exact h)
          have : (1#usize : Std.Usize).val = 1 := by simp
          omega
        step as ⟨i4, hi4⟩
        by_cases h4 : i4 ≥ 224#usize
        · simp only [h4, ite_true, WP.spec_ok]
          exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
        · simp only [h4, ite_false]
          have h4v : i4.val = nn.val + 1 := by
            have : (1#usize : Std.Usize).val = 1 := by simp
            omega
          have h4' : nn.val + 1 < 224 := by
            have : ¬ 224 ≤ i4.val := fun h => h4 (by show (224#usize : Std.Usize).val ≤ i4.val; rw [h3]; exact h)
            omega
          refine WP.spec_bind (lib_row_spec hw hL base i s.nobs i0 hi0 hbase e he hil harc (by omega)) ?_
          rintro ⟨r, s1⟩ hrow
          dsimp only at hrow ⊢
          simp only [Std.uncurry_apply_pair]
          have hres := hrow.res
          have hfr := hrow.frame
          have hn1 : s1.nobs = s.nobs := by rw [hfr]
          have hp1 : s1.pend = s.pend := by rw [hfr]
          have hL1 : LibNode s1 w H T := hL.congr (by
            conv => lhs; rw [hfr]
            rw [hn1, hp1])
          have hrne : r ≠ (-1)#i32 := by
            intro h
            have : r.val = -1 := by rw [h]; rfl
            rcases hres with h' | ⟨h', _⟩ <;> omega
          simp only [hrne, ite_false]
          by_cases hr0 : r = 0#i32
          · simp only [hr0, ite_true]
            have hnew : NewOb w H T (s1.obs.val[s.nobs.val]!) := by
              rcases hres with h' | ⟨_, h'⟩
              · rw [hr0] at h'; simp at h'
              · exact h'
            have htl : t.val < s1.pend.val.length := by rw [hp1]; exact ht
            refine WP.spec_bind (alloc.vec.Vec.index_mut_usize_spec s1.pend t
              (by simp only [alloc.vec.Vec.length]; omega)) ?_
            intro x hx
            obtain ⟨a, back⟩ := x
            have hx1 : a = s1.pend.val[t.val]'htl := hx.1
            have hx2 : back = s1.pend.set t := hx.2
            simp only [Std.uncurry_apply_pair]
            step as ⟨i5, hi5⟩
            have h5 : i5.val = s.nobs.val := by
              rw [hi5, hn1]
              have hmax : IScalar.max .I32 = 2147483647 := by simp [IScalar.max, I32.max, I32.numBits]
              have hc := UScalar.hcast_inBounds_spec .I32 s.nobs (by rw [hmax]; omega)
              unfold lift at hc
              simpa only [WP.spec_ok] using hc
            step as ⟨a1, ha1⟩
            step as ⟨i6, hi6⟩
            step as ⟨i7, hi7⟩
            have h6 : i6.val = s.nobs.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have h7 : i7.val = i.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have hv : (back a1).val = s.pend.val.set t.val a1 := by
              rw [hx2, alloc.vec.Vec.set_val_eq, hp1]
            have hrowt : (back a1).val[t.val]! = a1 := by rw [hv]; exact gs_self _ _ _ ht
            have ha : a = s.pend.val[t.val]! := by rw [hx1, ← gb _ _ htl, hp1]
            have hold : ∀ k, k ≠ nn.val → pent (back a1) t.val k = pent s.pend t.val k := by
              intro k hk
              unfold pent; rw [hrowt, ha1, Std.Array.set_val_eq, gs_ne _ _ _ _ hk, ha]
            have hat : pent (back a1) t.val nn.val = s.nobs.val := by
              unfold pent; rw [hrowt, ha1, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega), h5]
            have one : Added w H T s { s1 with nobs := i6, pend := back a1 } t.val nn.val i4.val := by
              refine ⟨?_, hrow.len, by show (back a1).val.length = _; rw [hv]; simp,
                ⟨by show s.nobs.val ≤ i6.val; omega, by show i6.val ≤ _; omega⟩, ⟨by omega, by omega⟩,
                fun q hq => hrow.other q (by omega), fun r hr => ?_, fun k hk => hold k (by omega),
                fun k hk1 hk2 => ?_⟩
              · show ({ s1 with nobs := i6, pend := back a1 } : Srch) =
                  { s with obs := s1.obs, pend := back a1, nobs := i6 }
                conv => lhs; rw [hfr]
              · show (back a1).val[r]! = _
                rw [hv, gs_ne _ _ _ _ hr]
              · have hk : k = nn.val := by omega
                subst hk
                show (s.nobs.val : Int) ≤ pent (back a1) t.val nn.val ∧ pent (back a1) t.val nn.val < i6.val ∧
                  (pent (back a1) t.val nn.val).toNat < s1.obs.val.length ∧
                  NewOb w H T (s1.obs.val[(pent (back a1) t.val nn.val).toNat]!)
                rw [hat, Int.toNat_natCast]
                exact ⟨le_refl _, by omega, by rw [hrow.len]; omega, hnew⟩
            have hL2 : LibNode { s1 with nobs := i6, pend := back a1 } w H T := hL.congr one.frame
            refine WP.spec_mono (ih i7 (by omega) { s1 with nobs := i6, pend := back a1 } i4 hL2
              (by show t.val < (back a1).val.length; rw [hv]; simpa using ht)
              (by show 224 ≤ s1.obs.val.length; rw [hrow.len]; exact hobs)
              (by show i6.val ≤ 224; omega) (by omega)) ?_
            rintro p ⟨h1, h2⟩
            exact ⟨h1, one.trans h2⟩
          · simp only [hr0, ite_false]
            step as ⟨i5, hi5⟩
            have h5 : i5.val = i.val + 1 := by
              have : (1#usize : Std.Usize).val = 1 := by simp
              have e1 : s1.nobs.val = s.nobs.val := by rw [hn1]
              omega
            have one : Added w H T s s1 t.val nn.val nn.val := by
              refine ⟨by conv => lhs; rw [hfr]
                         rw [hn1, hp1], hrow.len, by rw [hp1], ⟨by rw [hn1], by rw [hn1]; omega⟩,
                ⟨le_refl _, by omega⟩, fun q hq => hrow.other q (by omega), fun r _ => by rw [hp1],
                fun k _ => by rw [hp1], fun k h1 h2 => by omega⟩
            refine WP.spec_mono (ih i5 (by omega) s1 nn hL1 (by rw [hp1]; exact ht)
              (by rw [hrow.len]; exact hobs) (by rw [hn1]; exact hnobs) hnn) ?_
            rintro p ⟨h1, h2⟩
            exact ⟨h1, one.trans h2⟩

/-! ## `upd_lib` -/

/-- invariant of the loop of `upd_lib`: the state, `ok`, `nn`, `code`, `pw`, `m`, `go` -/
structure UpdInv (w : List Nat) (H T : Nat) (s : Srch) (side li : Int) (t nn0 : Nat) (s' : Srch) (ok1 : Bool)
    (nn code pw m : Nat) (go : Bool) : Prop where
  added : Added w H T s s' t nn0 nn
  ok_true : ok1 = true
  m_rng : 1 ≤ m ∧ m ≤ 7
  head : side = 0 → go = true → (2 ≤ m → li ≤ H - 1) ∧ pw = 6 ^ (m - 1) ∧
    (2 ≤ m → -(T : Int) ≤ li - m + 2) ∧ code = codeL (arc w (idx w (li - m + 2)) (m - 1))
  tail : side ≠ 0 → go = true → (2 ≤ m → -(T : Int) ≤ li) ∧ pw = 1 ∧
    (2 ≤ m → li + m - 2 ≤ H - 1) ∧ code = codeL (arc w (idx w li) (m - 1))

end Lib
end U2rs
