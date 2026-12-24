import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.BvTable

/-! Part 1 of 3 of `U2rs.Proofs.WalkTables.Heuristic` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkTables
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 4. Goal 2: `w_hv_le`, `w_h_le`, and `w_hc_le` -/

theorem w_hv_loop0_loop0_spec
    (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (xq yq zq penon : Std.I16) (br : Array (Array Std.I16 16#usize) 4#usize)
    (c : Std.Usize) (hc : c.val < 4) (best0 : Std.I16)
    (hpen : penon = 0#i16 ∨ penon = 2#i16)
    (hwf_bit : ∀ d < 6, ∀ l < 16,
      ((wf.val[d]!).val[c.val]!).val[l]! = 0#i16 ∨ ((wf.val[d]!).val[c.val]!).val[l]! = 1#i16)
    {best1 : Std.I16}
    (hok : u2rs.gw3.Search.w_hv_loop0_loop0 wx wy wz wf xq yq zq penon br best0 c 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
      ((wx.val[c.val]!).val[l]!).val = L42.cx v →
      ((wy.val[c.val]!).val[l]!).val = L42.cy v →
      ((wz.val[c.val]!).val[l]!).val = L42.cz v →
      xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
      best1.val ≤ (L42.mdist u v : Int) +
        (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
        ((br.val[c.val]!).val[l]!).val := by
  unfold u2rs.gw3.Search.w_hv_loop0_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ 16 ∧ p.1.val ≤ best0.val ∧
      ∀ l < p.2.val, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c.val]!).val[l]!).val = L42.cx v →
        ((wy.val[c.val]!).val[l]!).val = L42.cy v →
        ((wz.val[c.val]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        p.1.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c.val]!).val[l]!).val)
    (fun r => r.val ≤ best0.val ∧
      ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c.val]!).val[l]!).val = L42.cx v →
        ((wy.val[c.val]!).val[l]!).val = L42.cy v →
        ((wz.val[c.val]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        r.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c.val l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c.val]!).val[l]!).val)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun _ h => by simp at h⟩ hok
  rintro ⟨b, l⟩ cf ⟨hle, hble, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_hv_loop0_loop0.body at hbody
  by_cases hlt : l < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : l.val < 16 := by scalar_tac
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨ix, hix, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dx, hdx, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iy, hiy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dy, hdy, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a6, ha6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨iz, hiz, hbody⟩ := bind_eq_ok hbody
    obtain ⟨dz, hdz, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a7, ha7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a8, ha8, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f0, hf0, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a9, ha9, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a10, ha10, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f1, hf1, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a11, ha11, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a12, ha12, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f2, hf2, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a13, ha13, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a14, ha14, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f3, hf3, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a15, ha15, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a16, ha16, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f4, hf4, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a17, ha17, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a18, ha18, hbody⟩ := bind_eq_ok hbody
    obtain ⟨f5, hf5, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i25, hi25, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i26, hi26, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i27, hi27, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i28, hi28, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i29, hi29, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i31, hi31, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i32, hi32, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a19, ha19, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i33, hi33, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i34, hi34, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨l1, hl1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hidx16 : ∀ (arr : Array (Array Std.I16 16#usize) 4#usize) (a' : Array Std.I16 16#usize) (v' : Std.I16),
        Array.index_usize arr c = ok a' → Array.index_usize a' l = ok v' → v' = (arr.val[c.val]!).val[l.val]! := by
      intro arr a' v' h1 h2
      have ha' : a' = arr.val[c.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize arr c ⦃ r => r = arr.val[c.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize a' l ⦃ r => r = a'.val[l.val]'(by simp; omega) ⦄) h2, ← gb _ _ (by simp; omega), ha']
    have hidx6 : ∀ (d : Std.Usize) (hd : d.val < 6) (a' : Array (Array Std.I16 16#usize) 4#usize)
        (a'' : Array Std.I16 16#usize) (v' : Std.I16),
        Array.index_usize wf d = ok a' → Array.index_usize a' c = ok a'' → Array.index_usize a'' l = ok v' →
        v' = ((wf.val[d.val]!).val[c.val]!).val[l.val]! := by
      intro d hd a' a'' v' h1 h2 h3
      have ha' : a' = wf.val[d.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize wf d ⦃ r => r = wf.val[d.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
      rw [hidx16 a' a'' v' h2 h3, ha']
    have hixe := hidx16 wx a4 ix ha4 hix
    have hiye := hidx16 wy a5 iy ha5 hiy
    have hize := hidx16 wz a6 iz ha6 hiz
    have hbre := hidx16 br a19 i33 ha19 hi33
    have hf0e : f0 = ((wf.val[0]!).val[c.val]!).val[l.val]! := hidx6 0#usize (by decide) a7 a8 f0 ha7 ha8 hf0
    have hf1e : f1 = ((wf.val[1]!).val[c.val]!).val[l.val]! := hidx6 1#usize (by decide) a9 a10 f1 ha9 ha10 hf1
    have hf2e : f2 = ((wf.val[2]!).val[c.val]!).val[l.val]! := hidx6 2#usize (by decide) a11 a12 f2 ha11 ha12 hf2
    have hf3e : f3 = ((wf.val[3]!).val[c.val]!).val[l.val]! := hidx6 3#usize (by decide) a13 a14 f3 ha13 ha14 hf3
    have hf4e : f4 = ((wf.val[4]!).val[c.val]!).val[l.val]! := hidx6 4#usize (by decide) a15 a16 f4 ha15 ha16 hf4
    have hf5e : f5 = ((wf.val[5]!).val[c.val]!).val[l.val]! := hidx6 5#usize (by decide) a17 a18 f5 ha17 ha18 hf5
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
    have i16_mul_ok : ∀ (p q r : Std.I16), p * q = ok r → r.val = p.val * q.val := by
      intro p q r hmul
      by_cases hb : IScalar.inBounds .I16 (p.val * q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p * q = ok w := hw; rw [this] at hmul; replace hmul := Aeneas.Std.Result.ok_injective hmul; subst hmul; exact hwv
      · have : p * q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hmul; simp at hmul
    have hdxv := i16_sub_ok _ _ _ hdx
    have hdyv := i16_sub_ok _ _ _ hdy
    have hdzv := i16_sub_ok _ _ _ hdz
    have hi25v := i16_abs_eq_ok hi25
    have hi26v := i16_abs_eq_ok hi26
    have hi28v := i16_abs_eq_ok hi28
    have hi27v := i16_add_ok _ _ _ hi27
    have hi29v := i16_add_ok _ _ _ hi29
    have hi31v := i16_mul_ok _ _ _ hi31
    have hi32v := i16_add_ok _ _ _ hi32
    have hi34v := i16_add_ok _ _ _ hi34
    have hl1v : l1.val = l.val + 1 := by
      have := UScalar.add_equiv l 1#usize; rw [hl1] at this; exact this.2.1
    have hmin := ordI16_min_val b i34
    try dsimp only
    refine ⟨by omega, by omega, fun idx hidx v u hv hu hcxv hcyv hczv hcxu hcyu hczu => ?_⟩
    by_cases hidx_eq : idx = l.val
    · subst hidx_eq
      rw [hixe] at hdxv; rw [hiye] at hdyv; rw [hize] at hdzv
      have hok_spec := hv_ok_flag_spec wf c.val l.val v u hv hu (fun d hd => hwf_bit d hd l.val hlt')
        dx dy dz (by omega) (by omega) (by omega)
      rw [hf0e, hf1e, hf2e, hf3e, hf4e, hf5e] at hi31v
      have hmd := mdist_eq_abs_coords hu hv
      have hpen_term : i31.val ≤ if (wfMask wf c.val l.val &&& L42.tw v u != 0) = true then 0 else penon.val := by
        by_cases htw : (wfMask wf c.val l.val &&& L42.tw v u != 0) = true
        · rw [if_pos htw]
          have h1 := hok_spec.2 htw
          rw [h1] at hi31v
          have hxor : (1#i16 ^^^ 1#i16).val = 0 := by decide
          rw [hxor] at hi31v; omega
        · rw [if_neg htw]
          rcases hok_spec.1 with h0 | h1
          · rw [h0] at hi31v
            have hxor : (0#i16 ^^^ 1#i16).val = 1 := by decide
            rw [hxor] at hi31v; omega
          · rw [h1] at hi31v
            have hxor : (1#i16 ^^^ 1#i16).val = 0 := by decide
            rw [hxor] at hi31v
            rcases hpen with rfl | rfl <;> (have : (0#i16).val = 0 := rfl; have : (2#i16).val = 2 := rfl; omega)
      rw [hbre] at hi34v
      have ex : |dx.val| = |L42.cx u - L42.cx v| := by
        rw [show dx.val = L42.cx v - L42.cx u by omega]; exact abs_sub_comm _ _
      have ey : |dy.val| = |L42.cy u - L42.cy v| := by
        rw [show dy.val = L42.cy v - L42.cy u by omega]; exact abs_sub_comm _ _
      have ez : |dz.val| = |L42.cz u - L42.cz v| := by
        rw [show dz.val = L42.cz v - L42.cz u by omega]; exact abs_sub_comm _ _
      omega
    · have := hinv idx (by omega) v u hv hu hcxv hcyv hczv hcxu hcyu hczu
      omega
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have hleq : l.val = 16 := by scalar_tac
    exact ⟨hble, fun l' hl' => hinv l' (by omega)⟩

theorem w_hv_loop0_spec
    (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wf : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize)
    (nv : Std.Usize) (hnv : nv.val ≤ 4)
    (xq yq zq penon : Std.I16) (br : Array (Array Std.I16 16#usize) 4#usize)
    (best0 : Std.I16) (hpen : penon = 0#i16 ∨ penon = 2#i16)
    (hwf_bit : ∀ d < 6, ∀ c < 4, ∀ l < 16,
      ((wf.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((wf.val[d]!).val[c]!).val[l]! = 1#i16)
    {best1 : Std.I16}
    (hok : u2rs.gw3.Search.w_hv_loop0 wx wy wz wf nv xq yq zq penon br best0 0#usize = ok best1) :
    best1.val ≤ best0.val ∧
    ∀ c < nv.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
      ((wx.val[c]!).val[l]!).val = L42.cx v →
      ((wy.val[c]!).val[l]!).val = L42.cy v →
      ((wz.val[c]!).val[l]!).val = L42.cz v →
      xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
      best1.val ≤ (L42.mdist u v : Int) +
        (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
        ((br.val[c]!).val[l]!).val := by
  unfold u2rs.gw3.Search.w_hv_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ nv.val ∧ p.1.val ≤ best0.val ∧
      ∀ c < p.2.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c]!).val[l]!).val = L42.cx v →
        ((wy.val[c]!).val[l]!).val = L42.cy v →
        ((wz.val[c]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        p.1.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c]!).val[l]!).val)
    (fun r => r.val ≤ best0.val ∧
      ∀ c < nv.val, ∀ l < 16, ∀ v u : Nat, v < 131072 → u < 131072 →
        ((wx.val[c]!).val[l]!).val = L42.cx v →
        ((wy.val[c]!).val[l]!).val = L42.cy v →
        ((wz.val[c]!).val[l]!).val = L42.cz v →
        xq.val = L42.cx u → yq.val = L42.cy u → zq.val = L42.cz u →
        r.val ≤ (L42.mdist u v : Int) +
          (if (wfMask wf c l &&& L42.tw v u != 0) = true then 0 else penon.val) +
          ((br.val[c]!).val[l]!).val)
    ?_ (best0, 0#usize) best1 ⟨by simp, le_refl _, fun _ h => by simp at h⟩ hok
  rintro ⟨b, c⟩ cf ⟨hcle, hble, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_hv_loop0.body at hbody
  by_cases hlt : c < nv
  · simp only [hlt, ite_true] at hbody
    have hlt' : c.val < nv.val := by scalar_tac
    obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    obtain ⟨hb1_le, hb1_all⟩ := w_hv_loop0_loop0_spec wx wy wz wf xq yq zq penon br c (by omega) b
      hpen (fun d hd l hl => hwf_bit d hd c.val (by omega) l hl) hb1
    have hc1v : c1.val = c.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : c + 1#usize ⦃ r => r.val = c.val + 1 ⦄) hc1 :)
    try dsimp only
    refine ⟨by omega, by omega, fun c' hc' l hl v u hv hu h1 h2 h3 h4 h5 h6 => ?_⟩
    by_cases hceq : c' = c.val
    · subst hceq; exact hb1_all l hl v u hv hu h1 h2 h3 h4 h5 h6
    · exact le_trans hb1_le (hinv c' (by omega) l hl v u hv hu h1 h2 h3 h4 h5 h6)
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have hceq : c.val = nv.val := by scalar_tac
    exact ⟨hble, fun c' hc' => hinv c' (by omega)⟩

end WalkTables
end U2rs
