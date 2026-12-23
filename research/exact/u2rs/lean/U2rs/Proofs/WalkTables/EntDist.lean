import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 2. `ent_dist`: entry-1 and entry-2 distance lower bound -/

theorem ent_dist_loop0_spec (g : u2rs.gw3.Gw) (xq yq zq : Std.I16) {g' : u2rs.gw3.Gw} {hit : Bool}
    (hok : u2rs.gw3.Search.ent_dist_loop0 g xq yq zq false 0#usize = ok (g', hit)) :
    g' = g ∧ (hit = true ↔ ∃ l < 16, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!) := by
  unfold u2rs.gw3.Search.ent_dist_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ 16 ∧ (p.1 = true ↔ ∃ l < p.2.val, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!))
    (fun r => r.1 = g ∧ (r.2 = true ↔ ∃ l < 16, xq = g.w_ex.val[l]! ∧ yq = g.w_ey.val[l]! ∧ zq = g.w_ez.val[l]!))
    ?_ (false, 0#usize) (g', hit) ⟨by simp, by simp⟩ hok
  rintro ⟨h1, l⟩ cf ⟨hle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.ent_dist_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨ix, hix, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iy, hiy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iz, hiz, hbody⟩ := bind_eq_ok hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hixe : ix = g.w_ex.val[l.val]! := by
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize g.w_ex l ⦃ r => r = g.w_ex.val[l.val]'(by simp; omega) ⦄) hix, ← gb _ _ (by simp; omega)]
    have hiye : iy = g.w_ey.val[l.val]! := by
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize g.w_ey l ⦃ r => r = g.w_ey.val[l.val]'(by simp; omega) ⦄) hiy, ← gb _ _ (by simp; omega)]
    have hize : iz = g.w_ez.val[l.val]! := by
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize g.w_ez l ⦃ r => r = g.w_ez.val[l.val]'(by simp; omega) ⦄) hiz, ← gb _ _ (by simp; omega)]
    have hl1v : l1.val = l.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : l + 1#usize ⦃ r => r.val = l.val + 1 ⦄) hl1 :)
    try dsimp only
    refine ⟨by omega, ?_⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, hinv, hixe, hiye, hize]
    constructor
    · rintro (⟨idx, hidx, h⟩ | ⟨⟨hx, hy⟩, hz⟩)
      · exact ⟨idx, by omega, h⟩
      · exact ⟨l.val, by omega, hx, hy, hz⟩
    · rintro ⟨idx, hidx, h⟩
      by_cases hidx_eq : idx = l.val
      · subst hidx_eq; exact Or.inr ⟨⟨h.1, h.2.1⟩, h.2.2⟩
      · exact Or.inl ⟨idx, by omega, h⟩
  · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    rw [hleq] at hinv; (try dsimp only); exact ⟨rfl, hinv⟩

theorem ent_dist_loop1_loop0_spec
    (fx fy fz : Array (Array Std.I16 16#usize) 2#usize) (xq yq zq best0 : Std.I16)
    (c : Std.Usize) (hc : c.val < 2) {best1 : Std.I16}
    (hok : u2rs.gw3.Search.ent_dist_loop1_loop0 fx fy fz xq yq zq best0 c 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    (0 ≤ best0.val → 0 ≤ best1.val) ∧
    ∀ l < 16, best1.val ≤
      |xq.val - ((fx.val[c.val]!).val[l]!).val| +
      |yq.val - ((fy.val[c.val]!).val[l]!).val| +
      |zq.val - ((fz.val[c.val]!).val[l]!).val| := by
  unfold u2rs.gw3.Search.ent_dist_loop1_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ 16 ∧ p.1.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ p.1.val) ∧
      ∀ l < p.2.val, p.1.val ≤
        |xq.val - ((fx.val[c.val]!).val[l]!).val| +
        |yq.val - ((fy.val[c.val]!).val[l]!).val| +
        |zq.val - ((fz.val[c.val]!).val[l]!).val|)
    (fun r => r.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ r.val) ∧
      ∀ l < 16, r.val ≤
        |xq.val - ((fx.val[c.val]!).val[l]!).val| +
        |yq.val - ((fy.val[c.val]!).val[l]!).val| +
        |zq.val - ((fz.val[c.val]!).val[l]!).val|)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun h => h, fun _ h => by simp at h⟩ hok
  rintro ⟨b, l⟩ cf ⟨hle, hble, hb0, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.ent_dist_loop1_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i, hi, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i5, hi5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i8, hi8, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i10, hi10, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hie : i = (fx.val[c.val]!).val[l.val]! := by
      have h1 : a3 = fx.val[c.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize fx c ⦃ r => r = fx.val[c.val]'(by simp; omega) ⦄) ha3, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize a3 l ⦃ r => r = a3.val[l.val]'(by simp; omega) ⦄) hi, ← gb _ _ (by simp; omega), h1]
    have hi3e : i3 = (fy.val[c.val]!).val[l.val]! := by
      have h1 : a4 = fy.val[c.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize fy c ⦃ r => r = fy.val[c.val]'(by simp; omega) ⦄) ha4, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize a4 l ⦃ r => r = a4.val[l.val]'(by simp; omega) ⦄) hi3, ← gb _ _ (by simp; omega), h1]
    have hi7e : i7 = (fz.val[c.val]!).val[l.val]! := by
      have h1 : a5 = fz.val[c.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize fz c ⦃ r => r = fz.val[c.val]'(by simp; omega) ⦄) ha5, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize a5 l ⦃ r => r = a5.val[l.val]'(by simp; omega) ⦄) hi7, ← gb _ _ (by simp; omega), h1]
    have i16_sub_ok : ∀ (p q r : Std.I16), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I16 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
    have i16_add_ok : ∀ (p q r : Std.I16), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I16 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
    have hi1v := i16_sub_ok _ _ _ hi1
    have hi4v := i16_sub_ok _ _ _ hi4
    have hi8v := i16_sub_ok _ _ _ hi8
    have hi2v := i16_abs_eq_ok hi2
    have hi5v := i16_abs_eq_ok hi5
    have hi9v := i16_abs_eq_ok hi9
    have hi6v := i16_add_ok _ _ _ hi6
    have hi10v := i16_add_ok _ _ _ hi10
    have hl1v : l1.val = l.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : l + 1#usize ⦃ r => r.val = l.val + 1 ⦄) hl1 :)
    have hmin := ordI16_min_val b i10
    have hi10e : i10.val = |xq.val - i.val| + |yq.val - i3.val| + |zq.val - i7.val| := by
      rw [hi10v, hi6v, hi2v, hi5v, hi9v, hi1v, hi4v, hi8v]
    have hi10_nonneg : 0 ≤ i10.val := by rw [hi10e]; positivity
    try dsimp only
    refine ⟨by omega, by omega, fun h0 => by have := hb0 h0; omega, fun idx hidx => ?_⟩
    by_cases hidx_eq : idx = l.val
    · subst hidx_eq; rw [← hie, ← hi3e, ← hi7e, ← hi10e]; omega
    · have := hinv idx (by omega); omega
  · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    rw [hleq] at hinv; (try dsimp only); exact ⟨hble, hb0, hinv⟩

theorem ent_dist_loop1_spec
    (fx fy fz : Array (Array Std.I16 16#usize) 2#usize) (xq yq zq best0 : Std.I16)
    (nc : Std.Usize) (hnc : nc.val ≤ 2) {best1 : Std.I16}
    (hok : u2rs.gw3.Search.ent_dist_loop1 fx fy fz xq yq zq nc best0 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    (0 ≤ best0.val → 0 ≤ best1.val) ∧
    ∀ c < nc.val, ∀ l < 16, best1.val ≤
      |xq.val - ((fx.val[c]!).val[l]!).val| +
      |yq.val - ((fy.val[c]!).val[l]!).val| +
      |zq.val - ((fz.val[c]!).val[l]!).val| := by
  unfold u2rs.gw3.Search.ent_dist_loop1 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ nc.val ∧ p.1.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ p.1.val) ∧
      ∀ c < p.2.val, ∀ l < 16, p.1.val ≤
        |xq.val - ((fx.val[c]!).val[l]!).val| +
        |yq.val - ((fy.val[c]!).val[l]!).val| +
        |zq.val - ((fz.val[c]!).val[l]!).val|)
    (fun r => r.val ≤ best0.val ∧ (0 ≤ best0.val → 0 ≤ r.val) ∧
      ∀ c < nc.val, ∀ l < 16, r.val ≤
        |xq.val - ((fx.val[c]!).val[l]!).val| +
        |yq.val - ((fy.val[c]!).val[l]!).val| +
        |zq.val - ((fz.val[c]!).val[l]!).val|)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun h => h, fun _ h => by simp at h⟩ hok
  rintro ⟨b, c⟩ cf ⟨hcle, hble, hb0, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.ent_dist_loop1.body at hbody
  by_cases hlt : c < nc
  · simp only [hlt, ite_true] at hbody
    have hlt' : c.val < nc.val := by scalar_tac
    obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    obtain ⟨hb1_le, hb1_nn, hb1_all⟩ := ent_dist_loop1_loop0_spec fx fy fz xq yq zq b c (by omega) hb1
    have hc1v : c1.val = c.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : c + 1#usize ⦃ r => r.val = c.val + 1 ⦄) hc1 :)
    try dsimp only
    refine ⟨by omega, by omega, fun h0 => hb1_nn (hb0 h0), fun c' hc' l hl => ?_⟩
    by_cases hceq : c' = c.val
    · subst hceq; exact hb1_all l hl
    · exact le_trans hb1_le (hinv c' (by omega) l hl)
  · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hceq : c.val = nc.val := by scalar_tac
    rw [← hceq]; exact ⟨hble, hb0, hinv⟩

/-- `ent_dist` is a sound non-negative lower bound on `R_rem` whenever either `q_cell` is in
`w_ex/y/z[0..16)` (entry-1) or `w_fx/y/z` holds an entry-2 cell `c2` with `mdist q_cell c2 + 2 ≤ R_rem`. -/
theorem ent_dist_le (s : Srch) (x y z : Std.I32) (q_cell R_rem : Nat)
    (hq : q_cell < 131072)
    (hx : x.val = L42.cx q_cell) (hy : y.val = L42.cy q_cell) (hz : z.val = L42.cz q_cell)
    (hwinf : 0 ≤ u2rs.gw3.WINF.val)
    (hR1 : 1 ≤ R_rem)
    (h_ent :
      (∃ l < 16, (s.gw.w_ex.val[l]!).val = L42.cx q_cell ∧
        (s.gw.w_ey.val[l]!).val = L42.cy q_cell ∧ (s.gw.w_ez.val[l]!).val = L42.cz q_cell) ∨
      (0 < s.gw.w_ne2.val ∧ s.gw.w_ne2.val ≤ 32 ∧
        ∃ idx < s.gw.w_ne2.val, ∃ c2 < 131072,
          ((s.gw.w_fx.val[idx / 16]!).val[idx % 16]!).val = L42.cx c2 ∧
          ((s.gw.w_fy.val[idx / 16]!).val[idx % 16]!).val = L42.cy c2 ∧
          ((s.gw.w_fz.val[idx / 16]!).val[idx % 16]!).val = L42.cz c2 ∧
          (L42.mdist q_cell c2 + 2 : Int) ≤ (R_rem : Int)))
    {d : Std.I32} (hok : u2rs.gw3.Search.ent_dist s x y z = ok d) :
    0 ≤ d.val ∧ d.val ≤ (R_rem : Int) := by
  unfold u2rs.gw3.Search.ent_dist at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨⟨g, hit⟩, hloop0, hok⟩ := bind_eq_ok hok
  obtain ⟨hg, hhit⟩ := ent_dist_loop0_spec s.gw (IScalar.cast .I16 x) (IScalar.cast .I16 y)
    (IScalar.cast .I16 z) hloop0
  subst hg
  have hxb : -32768 ≤ x.val ∧ x.val ≤ 32767 := by rw [hx]; try unfold L42.cx; omega
  have hyb : -32768 ≤ y.val ∧ y.val ≤ 32767 := by rw [hy]; try unfold L42.cy; omega
  have hzb : -32768 ≤ z.val ∧ z.val ≤ 32767 := by rw [hz]; try unfold L42.cz; omega
  have hxq := i32_cast_i16_val x hxb.1 hxb.2
  have hyq := i32_cast_i16_val y hyb.1 hyb.2
  have hzq := i32_cast_i16_val z hzb.1 hzb.2
  cases hit with
  | true =>
    okinj hok
    exact ⟨by decide, by show (1 : Int) ≤ (R_rem : Int); omega⟩
  | false =>
    try dsimp only at hok
    try simp only [Bool.false_eq_true, ite_false] at hok
    have hno1 : ¬ ∃ l < 16, (s.gw.w_ex.val[l]!).val = L42.cx q_cell ∧
        (s.gw.w_ey.val[l]!).val = L42.cy q_cell ∧ (s.gw.w_ez.val[l]!).val = L42.cz q_cell := by
      rintro ⟨l, hl, h1, h2, h3⟩
      have hT : false = true := hhit.mpr ⟨l, hl,
        IScalar.eq_of_val_eq (by rw [hxq, hx, h1]),
        IScalar.eq_of_val_eq (by rw [hyq, hy, h2]),
        IScalar.eq_of_val_eq (by rw [hzq, hz, h3])⟩
      cases hT
    rcases h_ent with h1 | ⟨hne_pos, hne_le, idx, hidx, c2, hc2, hfx, hfy, hfz, hmd⟩
    · exact absurd h1 hno1
    · have hnz : ¬ (s.gw.w_ne2 = 0#usize) := fun h0 => by
        have : s.gw.w_ne2.val = 0 := by rw [h0]; rfl
        omega
      change (if s.gw.w_ne2 = 0#usize then _ else _) = _ at hok
      try simp only [hnz, ite_false] at hok
      obtain ⟨nc, hnc, hok⟩ := bind_eq_ok hok
      obtain ⟨best, hbest, hok⟩ := bind_eq_ok hok
      try simp only [lift, bind_ok] at hok
      have hnc_props : nc.val ≤ 2 ∧ idx / 16 < nc.val := by
        by_cases h16 : s.gw.w_ne2 > 16#usize
        · simp only [h16, ite_true, ok.injEq] at hnc; subst hnc
          exact ⟨by decide, by show _ < 2; omega⟩
        · simp only [h16, Bool.false_eq_true, ite_false, ok.injEq] at hnc; subst hnc
          have hle16 : s.gw.w_ne2.val ≤ 16 := by scalar_tac
          exact ⟨by decide, by show _ < 1; omega⟩
      obtain ⟨_, hb_nn, hb_all⟩ := ent_dist_loop1_spec s.gw.w_fx s.gw.w_fy s.gw.w_fz
        (IScalar.cast .I16 x) (IScalar.cast .I16 y) (IScalar.cast .I16 z)
        u2rs.gw3.WINF nc hnc_props.1 hbest
      have hb_le := hb_all (idx / 16) hnc_props.2 (idx % 16) (by omega)
      rw [hxq, hyq, hzq, hx, hy, hz, hfx, hfy, hfz, ← mdist_eq_abs_coords hq hc2] at hb_le
      have hcast := i16_cast_i32_val best
      have hd_val : d.val = (IScalar.cast .I32 best).val + 2 := by
        have hbnd := IScalar.hBounds best
        simp only [IScalarTy.numBits, Nat.reduceSub, Int.reducePow] at hbnd
        have hs : (IScalar.cast .I32 best) + 2#i32 ⦃ r => r.val = (IScalar.cast .I32 best).val + 2 ⦄ := by
          step; all_goals (first | assumption | omega | (simp; omega) | simp_all)
        exact (ok_of_spec hs hok :)
      have hnn := hb_nn hwinf
      omega

end U2rs.WalkTables
