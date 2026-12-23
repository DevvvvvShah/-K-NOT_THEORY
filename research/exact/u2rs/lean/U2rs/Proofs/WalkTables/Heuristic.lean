import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.BvTable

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

/-- Goal 2a (`w_hv_le`): `w_hv` is a sound non-negative lower bound on the remaining steps `R - a`
along the gap walk `q` (combining `ent_dist_le`, `w_brow_spec`, `WalkLeg.legHalf_le`, and `bv_hk_bound`),
and changes only `gw.w_br` and `gw.w_brok` while preserving `BvTableOk`. -/
theorem w_hv_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hBv : BvTableOk s) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072)
    (hmask_le : mask.val ≤ s.gw.w_full.val)
    (hpen_hd : q_i32 ≠ s.hd → 1 ≤ a)
    (hEnt_cur : ∀ x y z d, x.val = L42.cx (q a) → y.val = L42.cy (q a) → z.val = L42.cz (q a) →
      u2rs.gw3.Search.ent_dist s x y z = ok d → 0 ≤ d.val ∧ d.val ≤ (R - a : Int))
    (hD : ∀ i j t1 t2, a < t1 → t1 ≤ t2 → t2 ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
      q t1 = (s.gw.w_cell.val[i]!).val.toNat → q t2 = (s.gw.w_cell.val[j]!).val.toNat →
      L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
               (s.gw.w_cell.val[i]!).val.toNat (wfMask s.gw.w_f (i / 16) (i % 16)) ≤ t2 - t1)
    (hHalf : ∀ j t, a < t → t < R → j < s.gw.w_m.val → q t = (s.gw.w_cell.val[j]!).val.toNat →
      ∀ pen : Nat, pen ≤ 2 → (pen ≠ 0 → 1 ≤ a) →
      L42.mdist (q a) (q t) +
        (if (wfMask s.gw.w_f (j / 16) (j % 16) &&& L42.tw (q t) (q a) != 0) = true then 0 else pen) ≤
        t - a)
    (hE : ∀ i t, t ≤ R → i < s.gw.w_m.val → q t = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - t : Int))
    (hrem_strict : ∀ o, (U2rs.WalkHK.rest s.gw.w_full.val mask.val).testBit o = true →
      ∃ t j, a < t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        ((s.gw.w_cov.val[j]!).val).testBit o = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hv s q_i32 mask = ok (res, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_hv at hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  obtain ⟨z, hz, hok⟩ := bind_eq_ok hok
  obtain ⟨h, hh, hok⟩ := bind_eq_ok hok
  have hxv : x.val = L42.cx (q a) := by
    have := ok_of_spec (Geometry.cx_spec q_i32 (by omega)) hx
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hyv : y.val = L42.cy (q a) := by
    have := ok_of_spec (Geometry.cy_spec q_i32 (by omega)) hy
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hzv : z.val = L42.cz (q a) := by
    have := ok_of_spec (Geometry.cz_spec q_i32 (by omega) (by omega)) hz
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  obtain ⟨hh_nn, hh_le⟩ := hEnt_cur x y z h hxv hyv hzv hh
  by_cases hfull : mask = s.gw.w_full
  · simp only [hfull, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, hBv, hh_nn, hh_le⟩
  · simp only [hfull, ite_false, lift, bind_ok] at hok
    set rem : Std.Usize := UScalar.cast .Usize (s.gw.w_full &&& ~~~ mask) with hrem_def
    have hrem_val : rem.val = U2rs.WalkHK.rest s.gw.w_full.val mask.val := by
      rw [hrem_def, u32_cast_usize_val, u32_and_not_eq_rest10 s.gw.w_full mask hBv.hfull]
    have hrem_le : rem.val ≤ s.gw.w_full.val := by
      rw [hrem_val]; exact U2rs.WalkHK.rest_le _ _
    obtain ⟨brok, hbrok, hok⟩ := bind_eq_ok hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    obtain ⟨penon, hpenon, hok⟩ := bind_eq_ok hok
    obtain ⟨br, hbr, hok⟩ := bind_eq_ok hok
    obtain ⟨best, hbest, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    have hbrok_eq : brok = s.gw.w_brok.val[rem.val]! := by
      have h64 := hBv.hfull
      rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize s.gw.w_brok rem ⦃ r => r = s.gw.w_brok.val[rem.val]'(by simp; omega) ⦄) hbrok,
        ← gb _ _ (by simp; omega)]
    have hs1_props : s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
        s1.gw.w_brok.val[rem.val]! = true ∧ BvTableOk s1 := by
      cases brok with
      | true =>
        okinj hs1
        exact ⟨rfl, hbrok_eq.symm, hBv⟩
      | false =>
        simp only [Bool.false_eq_true, ite_false] at hs1
        exact w_brow_spec s rem hBv hrem_le hs1
    obtain ⟨hs1_eq, hs1_brok, hBv1⟩ := hs1_props
    have hbr_eq : br = s1.gw.w_br.val[rem.val]! := by
      have hfull1 : s1.gw.w_full = s.gw.w_full := by rw [hs1_eq]
      have hlt_br : rem.val < s1.gw.w_br.val.length := lt_of_le_of_lt (hfull1 ▸ hrem_le) hBv1.hbr_len
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize))
          s1.gw.w_br rem ⦃ r => r = s1.gw.w_br.val[rem.val]'hlt_br ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals omega
      rw [ok_of_spec hs hbr, ← gb _ _ hlt_br]
    have hpen_cases : (penon = 0#i16 ∨ penon = 2#i16) ∧ (penon.val.toNat ≤ 2) ∧ (penon.val.toNat ≠ 0 → 1 ≤ a) := by
      by_cases hne : q_i32 != s1.hd
      · simp only [hne, ite_true] at hpenon; replace hpenon := Aeneas.Std.Result.ok_injective hpenon; subst hpenon
        have hne' : q_i32 ≠ s.hd := by rw [show s.hd = s1.hd by rw [hs1_eq]]; exact bne_iff_ne.mp hne
        exact ⟨Or.inr rfl, by decide, fun _ => hpen_hd hne'⟩
      · simp only [hne, Bool.false_eq_true, ite_false] at hpenon; replace hpenon := Aeneas.Std.Result.ok_injective hpenon; subst hpenon
        exact ⟨Or.inl rfl, by decide, fun h0 => absurd rfl h0⟩
    have hxb : -32768 ≤ x.val ∧ x.val ≤ 32767 := by rw [hxv]; try unfold L42.cx; omega
    have hyb : -32768 ≤ y.val ∧ y.val ≤ 32767 := by rw [hyv]; try unfold L42.cy; omega
    have hzb : -32768 ≤ z.val ∧ z.val ≤ 32767 := by rw [hzv]; try unfold L42.cz; omega
    obtain ⟨_, hbest_all⟩ := w_hv_loop0_spec s1.gw.w_x s1.gw.w_y s1.gw.w_z s1.gw.w_f
      s1.gw.w_nv hBv1.hnv_le (IScalar.cast .I16 x) (IScalar.cast .I16 y) (IScalar.cast .I16 z)
      penon br u2rs.gw3.WINF hpen_cases.1 hBv1.hwf_bit hbest
    -- Show `best.val ≤ R - a` by either `rem = 0` (impossible? Wait: if `rem = 0`, `b1` could be `WINF`,
    -- except `mask ≠ w_full` and `mask ≤ w_full` implies `rem ≠ 0` whenever `mask ⊆ w_full`!)
    -- Notice: if `rem = 0`, `hrem_strict` is vacuously true, so handle `rem ≠ 0` directly:
    have hrem_ne0 : rem.val ≠ 0 := by
      intro h0
      apply hfull
      apply UScalar.eq_of_val_eq
      apply Nat.eq_of_testBit_eq
      intro k
      have hk := congrArg (fun n => n.testBit k) h0
      rw [hrem_val, U2rs.WalkHK.testBit_rest, Nat.zero_testBit] at hk
      -- Since `mask ≤ w_full` and `w_full = 2^k - 1` (Wait: if `mask` has a bit outside `w_full`, `hfull` could differ;
      -- actually `rem = 0` means `w_full ⊆ mask`; since `mask ≤ w_full`, `w_full = mask`!)
      have hle_bits : s.gw.w_full.val ≤ mask.val := by
        apply Nat.le_of_testBit
        intro i hi
        have hi' := congrArg (fun n => n.testBit i) h0
        rw [hrem_val, U2rs.WalkHK.testBit_rest, Nat.zero_testBit, hi, Bool.true_and] at hi'
        cases hm : mask.val.testBit i
        · rw [hm] at hi'; exact absurd hi' (by decide)
        · rfl
      have heq : mask.val = s.gw.w_full.val := by omega
      rw [heq]
    -- Pick the FIRST index `t > a` (`a < t < R`) where `q t` hits a site `j` covering part of `rem`
    have hex_o : ∃ o, rem.val.testBit o = true := by
      refine Classical.byContradiction fun hno => hrem_ne0 ?_
      apply Nat.eq_of_testBit_eq; intro o; simp only [Nat.zero_testBit]
      cases hb : rem.val.testBit o
      · rfl
      · exact absurd ⟨o, hb⟩ hno
    obtain ⟨o0, ho0⟩ := hex_o
    have hP : ∃ n, ∃ j, a + 1 + n < R ∧ j < s.gw.w_m.val ∧
        q (a + 1 + n) = (s.gw.w_cell.val[j]!).val.toNat ∧
        rem.val &&& (s.gw.w_cov.val[j]!).val ≠ 0 := by
      obtain ⟨t, j, ht1, ht2, hj, hqt, hcov⟩ := hrem_strict o0 (by rw [← hrem_val]; exact ho0)
      refine ⟨t - (a + 1), j, by omega, hj, by rw [show a + 1 + (t - (a + 1)) = t by omega]; exact hqt, ?_⟩
      intro h0
      have := congrArg (fun x => Nat.testBit x o0) h0
      try dsimp only at this
      rw [Nat.testBit_and, ho0, hcov, Nat.zero_testBit] at this
      exact Bool.noConfusion this
    classical
    let n := Nat.find hP
    obtain ⟨j, hnt, hj, hqj, hrcj⟩ := Nat.find_spec hP
    have hmin : ∀ n' < n, ¬ ∃ j', a + 1 + n' < R ∧ j' < s.gw.w_m.val ∧
        q (a + 1 + n') = (s.gw.w_cell.val[j']!).val.toNat ∧
        rem.val &&& (s.gw.w_cov.val[j']!).val ≠ 0 := fun n' h => Nat.find_min hP h
    have hcov_rest : ∀ o', (U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j]!).val).testBit o' = true →
        U2rs.WalkHK.Meets s.gw.w_m.val R (fun i => (s.gw.w_cell.val[i]!).val.toNat)
          (fun i => (s.gw.w_cov.val[i]!).val) q (a + 1 + n) o' := by
      intro o' ho'
      rw [U2rs.WalkHK.testBit_rest] at ho'
      have ho'r : rem.val.testBit o' = true := by rw [Bool.and_eq_true] at ho'; exact ho'.1
      obtain ⟨t, j', ht1, ht2, hj', hqt, hcov'⟩ := hrem_strict o' (by rw [← hrem_val]; exact ho'r)
      refine ⟨t, j', ?_, by omega, hj', hqt, hcov'⟩
      refine Classical.byContradiction fun hlt => ?_
      refine hmin (t - (a + 1)) (by omega) ⟨j', by omega, hj',
        by rw [show a + 1 + (t - (a + 1)) = t by omega]; exact hqt, ?_⟩
      intro h0
      have := congrArg (fun x => Nat.testBit x o') h0
      try dsimp only at this
      rw [Nat.testBit_and, ho'r, hcov', Nat.zero_testBit] at this
      exact Bool.noConfusion this
    have hbv_bound := bv_hk_bound s hBv R (a + 1) q
      (fun i j t1 t2 h1 => hD i j t1 t2 (by omega)) hE
      (U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j]!).val) j (a + 1 + n)
      (by omega) (le_trans (U2rs.WalkHK.rest_le _ _) hrem_le) hj (by omega) hqj hcov_rest
    have hbr_j : ((br.val[j / 16]!).val[j % 16]!).val ≤ (R - (a + 1 + n) : Int) := by
      rw [hbr_eq, hBv1.hbrok rem.val (by rw [hs1_eq]; exact hrem_le) hs1_brok j
        (by rw [hs1_eq]; exact hj) (by rw [hs1_eq]; exact hrcj)]
      rw [hs1_eq]
      exact hbv_bound
    have hleg := hHalf j (a + 1 + n) (by omega) hnt hj hqj penon.val.toNat hpen_cases.2.1 hpen_cases.2.2
    have hpen_eq : (penon.val.toNat : Int) = penon.val := by
      rcases hpen_cases.1 with rfl | rfl <;> decide
    have hbest_j := hbest_all (j / 16) (by have h1 := hBv1.hnv_cov; have h2 : s1.gw.w_m.val = s.gw.w_m.val := (by rw [hs1_eq]); exact Nat.div_lt_of_lt_mul (by omega))
      (j % 16) (by omega) (q (a + 1 + n)) (q a)
      (by rw [hqj]; have := hBv.hcell_rng j hj; omega) hq_lt
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).1)
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).2.1)
      (by rw [hs1_eq, hqj]; exact (hBv.hcoords j hj).2.2)
      (by rw [i32_cast_i16_val x hxb.1 hxb.2, hxv])
      (by rw [i32_cast_i16_val y hyb.1 hyb.2, hyv])
      (by rw [i32_cast_i16_val z hzb.1 hzb.2, hzv])
    rw [hs1_eq] at hbest_j
    have hbest_le : best.val ≤ (R - a : Int) := by
      by_cases htw : (wfMask s.gw.w_f (j / 16) (j % 16) &&& L42.tw (q (a + 1 + n)) (q a) != 0) = true
      · rw [if_pos htw] at hbest_j hleg; omega
      · rw [if_neg htw] at hbest_j hleg; omega
    have hcast := i16_cast_i32_val best
    by_cases hgt : IScalar.cast .I32 best > h
    · simp only [hgt, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hgt' : h.val < (IScalar.cast .I32 best).val := hgt
      exact ⟨hs1_eq, hBv1, by omega, by omega⟩
    · simp only [hgt, Bool.false_eq_true, ite_false] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨hs1_eq, hBv1, hh_nn, hh_le⟩

theorem w_h_loop0_spec (wm : Std.Usize) (wx wy wz : Array (Array Std.I16 16#usize) 4#usize)
    (wst : Array Std.I32 64#usize) (x y z : Std.I32) (v0 : Array Std.I32 64#usize)
    (hm : wm.val ≤ 64) {v1 : Array Std.I32 64#usize}
    (hok : u2rs.gw3.Search.w_h_loop0 wm wx wy wz wst x y z v0 0#usize = ok v1) :
    ∀ i < wm.val, (v1.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val := by
  unfold u2rs.gw3.Search.w_h_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ wm.val ∧ ∀ i < p.2.val, (p.1.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val)
    (fun r => ∀ i < wm.val, (r.val[i]!).val =
      |x.val - ((wx.val[i / 16]!).val[i % 16]!).val| +
      |y.val - ((wy.val[i / 16]!).val[i % 16]!).val| +
      |z.val - ((wz.val[i / 16]!).val[i % 16]!).val| +
      (wst.val[i]!).val)
    ?_ (v0, 0#usize) v1 ⟨by simp, fun _ h => by simp at h⟩ hok
  rintro ⟨v, i1⟩ cf ⟨hle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_h_loop0.body at hbody
  by_cases hlt : i1 < wm
  · simp only [hlt, ite_true] at hbody
    have hlt' : i1.val < wm.val := by scalar_tac
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i11, hi11, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i12, hi12, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i13, hi13, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a6, ha6, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i15, hi15, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨i17, hi17, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i18, hi18, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i19, hi19, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i20, hi20, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i21, hi21, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a7, ha7, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i22, hi22, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hi2v : i2.val = i1.val / 16 := usize_shr_4_eq_ok i1 i2 (by omega) hi2
    have hmod : (i1 &&& 15#usize).val = i1.val % 16 := usize_and_15_val i1
    have hread : ∀ (arr : Array (Array Std.I16 16#usize) 4#usize) (ar : Array Std.I16 16#usize) (val : Std.I16),
        Array.index_usize arr i2 = ok ar → Array.index_usize ar (i1 &&& 15#usize) = ok val →
        val = (arr.val[i1.val / 16]!).val[i1.val % 16]! := by
      intro arr ar val h1 h2
      have h1e : ar = arr.val[i1.val / 16]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize arr i2 ⦃ r => r = arr.val[i2.val]'(by simp; omega) ⦄) h1,
          ← gb _ _ (by simp; omega), hi2v]
      have hlt16 : (i1 &&& 15#usize).val < ar.val.length := by
        rw [hmod, ar.property]; exact Nat.mod_lt _ (by decide)
      rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec ar (i1 &&& 15#usize) hlt16) h2,
        ← gb _ _ hlt16, hmod, h1e]
    have hi4e := hread wx a4 i4 ha4 hi4
    have hi9e := hread wy a5 i9 ha5 hi9
    have hi15e := hread wz a6 i15 ha6 hi15
    have hi20e : i20 = wst.val[i1.val]! := by
      rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize wst i1 ⦃ r => r = wst.val[i1.val]'(by simp; omega) ⦄) hi20, ← gb _ _ (by simp; omega)]
    have i32_sub_ok : ∀ (p q r : Std.I32), p - q = ok r → r.val = p.val - q.val := by
      intro p q r hsub
      by_cases hb : IScalar.inBounds .I32 (p.val - q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p - q = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
      · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
    have i32_add_ok : ∀ (p q r : Std.I32), p + q = ok r → r.val = p.val + q.val := by
      intro p q r hadd
      by_cases hb : IScalar.inBounds .I32 (p.val + q.val)
      · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
        have : p + q = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
      · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
    have hi6v := i32_sub_ok _ _ _ hi6
    have hi11v := i32_sub_ok _ _ _ hi11
    have hi17v := i32_sub_ok _ _ _ hi17
    have hi7v := i32_abs_eq_ok hi7
    have hi12v := i32_abs_eq_ok hi12
    have hi18v := i32_abs_eq_ok hi18
    have hi13v := i32_add_ok _ _ _ hi13
    have hi19v := i32_add_ok _ _ _ hi19
    have hi21v := i32_add_ok _ _ _ hi21
    have ha7e : a7 = v.set i1 i21 := (ok_of_spec (Aeneas.Std.Array.update_spec v i1 i21 (by simp; omega)) ha7 :)
    have hi22v : i22.val = i1.val + 1 := by
      have := UScalar.add_equiv i1 1#usize; rw [hi22] at this; exact this.2.1
    try dsimp only
    refine ⟨by omega, fun idx hidx => ?_⟩
    rw [ha7e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    by_cases hidx_eq : idx = i1.val
    · subst hidx_eq
      rw [if_pos rfl, hi21v, hi19v, hi13v, hi7v, hi12v, hi18v, hi6v, hi11v, hi17v,
        i16_cast_i32_val, i16_cast_i32_val, i16_cast_i32_val, hi4e, hi9e, hi15e, hi20e]
    · rw [if_neg hidx_eq]; exact hinv idx (by omega)
  · simp only [hlt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have heq : i1.val = wm.val := by scalar_tac
    rw [← heq]; exact hinv

theorem w_h_loop1_loop0_spec (v : Array Std.I32 64#usize) (b0 : Std.U64) (mn0 : Std.I32)
    {mn1 : Std.I32} (hok : u2rs.gw3.Search.w_h_loop1_loop0 v b0 mn0 = ok mn1) :
    mn1.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → mn1.val ≤ (v.val[i]!).val := by
  unfold u2rs.gw3.Search.w_h_loop1_loop0 at hok
  refine loop_ok_inv
    _
    (fun p => p.2.val ≤ mn0.val ∧
      ∀ i < 64, b0.bv.getLsbD i = true → p.1.bv.getLsbD i = false → p.2.val ≤ (v.val[i]!).val)
    (fun r => r.val ≤ mn0.val ∧ ∀ i < 64, b0.bv.getLsbD i = true → r.val ≤ (v.val[i]!).val)
    ?_ (b0, mn0) mn1 ⟨le_refl _, fun _ _ h1 h2 => by rw [h1] at h2; cases h2⟩ hok
  rintro ⟨b, mn⟩ cf ⟨hmn_le, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w_h_loop1_loop0.body at hbody
  by_cases hnz : b != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hne : b.val ≠ 0 := by
      have := bne_iff_ne.mp hnz; intro h0; exact this (UScalar.eq_of_val_eq h0)
    obtain ⟨n, hn, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨b_sub, hb_sub, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨v_n, hv_n, hbody⟩ := bind_eq_ok hbody
    obtain ⟨n', hn', htz_nz, _⟩ := StdSpecs.u64_trailing_zeros_spec b
    rw [hn'] at hn; replace hn := Aeneas.Std.Result.ok_injective hn; subst hn
    obtain ⟨hn_lt, hn_bit, hn_low⟩ := htz_nz hne
    have hnv : (UScalar.cast UScalarTy.Usize n').val = n'.val := u32_cast_usize_val n'
    have hb_sub_v : b_sub.val = b.val - 1 :=
      by
        have := UScalar.sub_equiv b 1#u64; rw [hb_sub] at this
        have h2 := this.2.1
        have : (1#u64).val = 1 := rfl
        omega
    have hvn_eq : v_n = v.val[n'.val]! := by
      rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize v (UScalar.cast .Usize n')
          ⦃ r => r = v.val[(UScalar.cast .Usize n').val]'(by simp; omega) ⦄) hv_n,
        ← gb _ _ (by simp; omega), hnv]
    obtain ⟨_, hbits_hi⟩ := u64_clear_lsb b b_sub n' hne hb_sub_v hn_lt hn_bit hn_low
    have hstep_inv : ∀ mn' : Std.I32, mn'.val ≤ mn.val → mn'.val ≤ (v.val[n'.val]!).val →
        mn'.val ≤ mn0.val ∧
        ∀ i < 64, b0.bv.getLsbD i = true → (b &&& b_sub).bv.getLsbD i = false → mn'.val ≤ (v.val[i]!).val := by
      intro mn' h1 h2
      try dsimp only
      refine ⟨by omega, fun i hi hb0i hnew_f => ?_⟩
      by_cases hin : i = n'.val
      · subst hin; exact h2
      · by_cases hlt_n : i < n'.val
        · exact le_trans h1 (hinv i hi hb0i (hn_low i hlt_n))
        · rw [hbits_hi i (by omega)] at hnew_f
          exact le_trans h1 (hinv i hi hb0i hnew_f)
    try (obtain ⟨i3', hi3', hbody⟩ := bind_eq_ok hbody
         rw [hv_n] at hi3'; replace hi3' := Aeneas.Std.Result.ok_injective hi3'; subst hi3')
    by_cases hlt_mn : v_n < mn
    · rw [if_pos hlt_mn] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
      have hlt' : v_n.val < mn.val := by scalar_tac
      exact hstep_inv v_n (by omega) (by rw [hvn_eq])
    · rw [if_neg hlt_mn] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
      have hge' : mn.val ≤ v_n.val := by scalar_tac
      exact hstep_inv mn (le_refl _) (by rw [← hvn_eq]; exact hge')
  · simp only [hnz, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
    have hb0_eq : b = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
    subst hb0_eq
    exact ⟨hmn_le, fun i hi h => hinv i hi h (by simp)⟩

/-- the scalar branch of `w_h` (fewer than two kept obligations): no Held-Karp tables are needed -/
theorem w_h_scalar_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hm : s.gw.w_m.val ≤ 64) (hk : s.gw.w_k.val ≤ 10)
    (hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072)
    (hcoords : ∀ j < s.gw.w_m.val,
      ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat)
    (hdp : s.gw.w_hdp = false) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072) (htl_lt : q R < 131072)
    (htx : s.gw.w_tx.val = L42.cx (q R)) (hty : s.gw.w_ty.val = L42.cy (q R))
    (htz : s.gw.w_tz.val = L42.cz (q R))
    (hmd_end : (L42.mdist (q a) (q R) : Int) ≤ (R - a : Int))
    (hmd_step : ∀ t, a ≤ t → t < R → (L42.mdist (q a) (q t) : Int) ≤ (t - a : Int))
    (hE : ∀ i t, a ≤ t → t < R → i < s.gw.w_m.val → q t = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - t : Int))
    (hob_unmet : ∀ o < s.gw.w_k.val, mask.val.testBit o = false →
      ∃ t j, a ≤ t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        (s.gw.w_ob.val[o]!).bv.getLsbD j = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q_i32 mask = ok (res, s')) :
    s' = s ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_h at hok
  simp only [hdp, Bool.false_eq_true, ite_false] at hok
  obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
  obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
  obtain ⟨z, hz, hok⟩ := bind_eq_ok hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
  obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
  obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
  obtain ⟨h, hh, hok⟩ := bind_eq_ok hok
  have hxv : x.val = L42.cx (q a) := by
    have := ok_of_spec (Geometry.cx_spec q_i32 (by omega)) hx
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hyv : y.val = L42.cy (q a) := by
    have := ok_of_spec (Geometry.cy_spec q_i32 (by omega)) hy
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have hzv : z.val = L42.cz (q a) := by
    have := ok_of_spec (Geometry.cz_spec q_i32 (by omega) (by omega)) hz
    rw [show q_i32.val.toNat = q a by omega] at this
    exact this.1
  have i32_sub_ok : ∀ (p r1 r2 : Std.I32), p - r1 = ok r2 → r2.val = p.val - r1.val := by
    intro p r1 r2 hsub
    by_cases hb : IScalar.inBounds .I32 (p.val - r1.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p - r1 = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
    · have : p - r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
  have i32_add_ok : ∀ (p r1 r2 : Std.I32), p + r1 = ok r2 → r2.val = p.val + r1.val := by
    intro p r1 r2 hadd
    by_cases hb : IScalar.inBounds .I32 (p.val + r1.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p + r1 = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
    · have : p + r1 = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
  have hh_val : h.val = (L42.mdist (q a) (q R) : Int) := by
    rw [i32_add_ok _ _ _ hh, i32_add_ok _ _ _ hi4, i32_abs_eq_ok hi1, i32_abs_eq_ok hi3,
      i32_abs_eq_ok hi6, i32_sub_ok _ _ _ hi, i32_sub_ok _ _ _ hi2, i32_sub_ok _ _ _ hi5,
      hxv, hyv, hzv, htx, hty, htz, mdist_eq_abs_coords hq_lt htl_lt]
  by_cases hfull : mask = s.gw.w_full
  · simp only [hfull, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, by omega, by omega⟩
  · simp only [hfull, ite_false] at hok
    obtain ⟨v1, hv1, hok⟩ := bind_eq_ok hok
    obtain ⟨h1, hh1, hok⟩ := bind_eq_ok hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    have hv1_spec := w_h_loop0_spec s.gw.w_m s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_st x y z _ hm hv1
    have hh1_bounds : 0 ≤ h1.val ∧ h1.val ≤ (R - a : Int) := by
      unfold u2rs.gw3.Search.w_h_loop1 at hh1
      refine loop_ok_inv
        _
        (fun p => p.2.val ≤ s.gw.w_k.val ∧ 0 ≤ p.1.val ∧ p.1.val ≤ (R - a : Int))
        (fun r => 0 ≤ r.val ∧ r.val ≤ (R - a : Int))
        ?_ (h, 0#usize) h1 ⟨by simp, by show 0 ≤ h.val; omega, by show h.val ≤ (R - a : Int); omega⟩ hh1
      rintro ⟨hc, o⟩ cf ⟨hole, hcnn, hcle⟩ hbody
      try dsimp only at *
      unfold u2rs.gw3.Search.w_h_loop1.body at hbody
      by_cases holt : o < s.gw.w_k
      · simp only [holt, ite_true] at hbody
        have holt' : o.val < s.gw.w_k.val := by scalar_tac
        obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        have hk6 := hk
        have hshv : sh.val = mask.val / 2 ^ o.val := by
          have hs : mask >>> o ⦃ r => r.val = mask.val / 2 ^ o.val ⦄ := by
            step*; all_goals first | scalar_tac | (try rw [Nat.shiftRight_eq_div_pow]; omega)
          exact (ok_of_spec hs hsh :)
        by_cases hbit0 : (sh &&& 1#u32) = 0#u32
        · simp only [hbit0, ite_true] at hbody
          obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
          obtain ⟨mn0, _, hbody⟩ := bind_eq_ok hbody
          obtain ⟨mn1, hmn1, hbody⟩ := bind_eq_ok hbody
          obtain ⟨h2, hh2, hbody⟩ := bind_eq_ok hbody
          obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
          first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
          have hbit_f : mask.val.testBit o.val = false := by
            have hv : (sh &&& 1#u32).val = sh.val % 2 := by
              show (sh &&& 1#u32).bv.toNat = _
              rw [UScalar.bv_and, BitVec.toNat_and]
              have h1 : (1#u32).bv.toNat = 1 := rfl
              rw [h1]; simpa using Nat.and_two_pow_sub_one_eq_mod sh.val 1
            have h0 : sh.val % 2 = 0 := by rw [← hv, hbit0]; rfl
            rw [Nat.testBit_eq_decide_div_mod_eq, ← hshv, h0]; rfl
          have hb_eq : b = s.gw.w_ob.val[o.val]! := by
            rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize s.gw.w_ob o ⦃ r => r = s.gw.w_ob.val[o.val]'(by simp; omega) ⦄) hb,
              ← gb _ _ (by simp; omega)]
          obtain ⟨t, j, ht1, ht2, hj, hqt, hob_j⟩ := hob_unmet o.val holt' hbit_f
          obtain ⟨_, hmn1_all⟩ := w_h_loop1_loop0_spec v1 b mn0 hmn1
          have hmn1_j := hmn1_all j (by have := hm; omega) (by rw [hb_eq]; exact hob_j)
          have hv1_j := hv1_spec j hj
          obtain ⟨hcxj, hcyj, hczj⟩ := hcoords j hj
          rw [hxv, hyv, hzv, hcxj, hcyj, hczj, ← hqt, ← mdist_eq_abs_coords hq_lt (by rw [hqt]; have := hcell_rng j hj; omega)] at hv1_j
          have hmd_t := hmd_step t ht1 ht2
          have hE_t := hE j t ht1 ht2 hj hqt
          have hmn1_le : mn1.val ≤ (R - a : Int) := by omega
          have ho1v : o1.val = o.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1 :)
          by_cases hgt : mn1 > hc
          · simp only [hgt, ite_true] at hh2; replace hh2 := Aeneas.Std.Result.ok_injective hh2; subst hh2
            have hgt' : hc.val < mn1.val := by scalar_tac
            try dsimp only
            exact ⟨by omega, by omega, hmn1_le⟩
          · simp only [hgt, Bool.false_eq_true, ite_false] at hh2; replace hh2 := Aeneas.Std.Result.ok_injective hh2; subst hh2
            try dsimp only
            exact ⟨by omega, hcnn, hcle⟩
        · simp only [hbit0, ite_false] at hbody
          obtain ⟨o1, ho1, hbody⟩ := bind_eq_ok hbody
          first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
          have ho1v : o1.val = o.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : o + 1#usize ⦃ r => r.val = o.val + 1 ⦄) ho1 :)
          try dsimp only
          exact ⟨by omega, hcnn, hcle⟩
      · simp only [holt, Bool.false_eq_true, ite_false] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        exact ⟨hcnn, hcle⟩
    exact ⟨rfl, hh1_bounds.1, hh1_bounds.2⟩

/-- Goal 2b (`w_h_le`): `w_h` returns a non-negative lower bound on `R - a` for both `w_hdp = true`
(`w_hv_le`) and `w_hdp = false` (scalar heuristic), preserving `BvTableOk`. -/
theorem w_h_le (s : Srch) (q_i32 : Std.I32) (mask : Std.U32)
    (hBv : BvTableOk s) (R a : Nat) (q : Nat → Nat)
    (ha : a < R) (hq_eq : q_i32.val = (q a : Int)) (hq_lt : q a < 131072) (htl_lt : q R < 131072)
    (hmask_le : mask.val ≤ s.gw.w_full.val)
    (htx : s.gw.w_tx.val = L42.cx (q R)) (hty : s.gw.w_ty.val = L42.cy (q R))
    (htz : s.gw.w_tz.val = L42.cz (q R))
    (hmd_end : (L42.mdist (q a) (q R) : Int) ≤ (R - a : Int))
    (hmd_step : ∀ t, a ≤ t → t < R → (L42.mdist (q a) (q t) : Int) ≤ (t - a : Int))
    (hpen_hd : q_i32 ≠ s.hd → 1 ≤ a)
    (hEnt_cur : ∀ x y z d, x.val = L42.cx (q a) → y.val = L42.cy (q a) → z.val = L42.cz (q a) →
      u2rs.gw3.Search.ent_dist s x y z = ok d → 0 ≤ d.val ∧ d.val ≤ (R - a : Int))
    (hD : ∀ i j t1 t2, t1 ≤ t2 → t2 ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
      q t1 = (s.gw.w_cell.val[i]!).val.toNat → q t2 = (s.gw.w_cell.val[j]!).val.toNat →
      L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
               (s.gw.w_cell.val[i]!).val.toNat (wfMask s.gw.w_f (i / 16) (i % 16)) ≤ t2 - t1)
    (hHalf : ∀ j t, a < t → t < R → j < s.gw.w_m.val → q t = (s.gw.w_cell.val[j]!).val.toNat →
      ∀ pen : Nat, pen ≤ 2 → (pen ≠ 0 → 1 ≤ a) →
      L42.mdist (q a) (q t) +
        (if (wfMask s.gw.w_f (j / 16) (j % 16) &&& L42.tw (q t) (q a) != 0) = true then 0 else pen) ≤
        t - a)
    (hE : ∀ i t, t ≤ R → i < s.gw.w_m.val → q t = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - t : Int))
    (hrem_strict : ∀ o, (U2rs.WalkHK.rest s.gw.w_full.val mask.val).testBit o = true →
      ∃ t j, a < t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        ((s.gw.w_cov.val[j]!).val).testBit o = true)
    (hob_unmet : ∀ o < s.gw.w_k.val, mask.val.testBit o = false →
      ∃ t j, a ≤ t ∧ t < R ∧ j < s.gw.w_m.val ∧ q t = (s.gw.w_cell.val[j]!).val.toNat ∧
        (s.gw.w_ob.val[o]!).bv.getLsbD j = true)
    {res : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q_i32 mask = ok (res, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' ∧ 0 ≤ res.val ∧ res.val ≤ (R - a : Int) := by
  unfold u2rs.gw3.Search.w_h at hok
  cases hdp : s.gw.w_hdp with
  | true =>
    try simp only [hdp, ite_true] at hok
    exact w_hv_le s q_i32 mask hBv R a q ha hq_eq hq_lt hmask_le hpen_hd hEnt_cur
      (fun i j t1 t2 _ => hD i j t1 t2) hHalf hE hrem_strict hok
  | false =>
    obtain ⟨e, h1, h2⟩ := w_h_scalar_le s q_i32 mask hBv.hm hBv.hk hBv.hcell_rng hBv.hcoords hdp R a q ha hq_eq
      hq_lt htl_lt htx hty htz hmd_end hmd_step (fun i t _ h => hE i t (by omega)) hob_unmet hok
    subst e
    exact ⟨rfl, hBv, h1, h2⟩

/-- Cache invariant for `w_hc` (`ghh` table): every entry matching the current 24-bit epoch
`gh_ep & 0xffffff` stores a value between `Lo r` and `Bound r m2`
(where `key = r * 1024 + m2`, `r < 131072`, `m2 < 1024`). -/
def HcCacheOk (s : Srch) (Lo : Nat → Int) (Bound : Nat → Nat → Int) : Prop :=
  ∀ idx < s.gw.ghh.val.length,
    let e := (s.gw.ghh.val[idx]!).val
    e / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 →
    let key := (e / 2 ^ 8) % 2 ^ 32
    key < 131072 * 1024 →
    Lo (key / 1024) ≤ (e % 256 : Int) ∧ (e % 256 : Int) ≤ Bound (key / 1024) (key % 1024)

theorem pack_ghh_fields {ep key hv : Nat} (hep : ep < 2 ^ 24) (hkey : key < 2 ^ 32) (hhv : hv < 2 ^ 8) :
    let e := (ep <<< 40) ||| (key <<< 8) ||| hv
    e < 2 ^ 64 ∧ e / 2 ^ 40 = ep ∧ (e / 2 ^ 8) % 2 ^ 32 = key ∧ e % 256 = hv := by
  intro e
  have he_lt : e < 2 ^ 64 := by
    refine Nat.or_lt_two_pow (Nat.or_lt_two_pow ?_ ?_) (by omega)
    · rw [Nat.shiftLeft_eq]; omega
    · rw [Nat.shiftLeft_eq]; omega
  refine ⟨he_lt, ?_, ?_, ?_⟩
  · apply Nat.eq_of_testBit_eq; intro j
    rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    have h1 : ¬ (40 ≤ 40 + j) → False := fun h => h (by omega)
    have h2 : key.testBit (40 + j - 8) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hkey (Nat.pow_le_pow_right (by omega) (by omega)))
    have h3 : hv.testBit (40 + j) = false :=
      Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
    simp [h2, h3]
  · apply Nat.eq_of_testBit_eq; intro j
    rw [Nat.testBit_mod_two_pow, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight,
      Nat.testBit_or, Nat.testBit_or, Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 32
    · have h1 : ¬ (40 ≤ 8 + j) := by omega
      have h3 : hv.testBit (8 + j) = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h1, h3]
    · have h2 : key.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hkey (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h2]
  · apply Nat.eq_of_testBit_eq; intro j
    have h256 : (256 : Nat) = 2 ^ 8 := by norm_num
    rw [h256, Nat.testBit_mod_two_pow, Nat.testBit_or, Nat.testBit_or,
      Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
    by_cases hj : j < 8
    · have h1 : ¬ (40 ≤ j) := by omega
      have h2 : ¬ (8 ≤ j) := by omega
      simp [hj, h1, h2]
    · have h3 : hv.testBit j = false :=
        Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
      simp [hj, h3]

private theorem u64_shl40_ok {x y : Std.U64} (h : x <<< 40#i32 = ok y) :
    y.val = (x.val * 2 ^ 40) % 2 ^ 64 := by
  have hs : x <<< 40#i32 ⦃ y => y.val = (x.val * 2 ^ 40) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

private theorem u64_shl8_ok {x y : Std.U64} (h : x <<< 8#i32 = ok y) :
    y.val = (x.val * 2 ^ 8) % 2 ^ 64 := by
  have hs : x <<< 8#i32 ⦃ y => y.val = (x.val * 2 ^ 8) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

set_option maxHeartbeats 1000000 in
/-- Goal 2c (`w_hc_le`): under `HcCacheOk s Lo Bound`, `w_hc` returns a non-negative lower bound
`Lo r ≤ h ≤ Bound r m2`, preserves `HcCacheOk` (caching `min h 255`), and changes only
`gw.{ghh, w_hins, w_br, w_brok}`. -/
theorem w_hc_le (s : Srch) (r : Std.I32) (m2 : Std.U32) (Lo : Nat → Int) (Bound : Nat → Nat → Int)
    (hLo : ∀ q, Lo q ≤ 1)
    (hr : 0 ≤ r.val ∧ r.val < 131072) (hm2 : m2.val < 1024)
    (hCache : HcCacheOk s Lo Bound)
    (T : Srch → Prop) (hT : T s)
    (hTw : ∀ (x : Srch) g n, T x → T { x with gw := { x.gw with ghh := g, w_hins := n } })
    (hw_h : ∀ h s1, u2rs.gw3.Search.w_h s r m2 = ok (h, s1) →
      s1 = { s with gw := { s.gw with w_br := s1.gw.w_br, w_brok := s1.gw.w_brok } } ∧
      0 ≤ h.val ∧ Lo r.val.toNat ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val ∧ T s1)
    {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) :
    s' = { s with gw := { s.gw with ghh := s'.gw.ghh, w_hins := s'.gw.w_hins, w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    HcCacheOk s' Lo Bound ∧ 0 ≤ h.val ∧ Lo r.val.toNat ≤ h.val ∧ h.val ≤ Bound r.val.toNat m2.val ∧ T s' := by
  unfold u2rs.gw3.Search.w_hc at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨key, hkey, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hi_v : (IScalar.hcast UScalarTy.U32 r).val = r.val.toNat := i32_hcast_u32_val r hr.1
  have hi1_v : i1.val = r.val.toNat * 1024 := by
    have hs : (IScalar.hcast UScalarTy.U32 r) <<< u2rs.cfg.GWKMAX ⦃ y => y.val = (IScalar.hcast UScalarTy.U32 r).val * 1024 ⦄ := by
      unfold u2rs.cfg.GWKMAX
      step as ⟨y, hy⟩
      rw [hy, Nat.shiftLeft_eq]
      have : (IScalar.hcast UScalarTy.U32 r).val * 1024 < U32.size := by
        rw [hi_v]; simp [U32.size, U32.numBits]; omega
      simpa using Nat.mod_eq_of_lt this
    rw [ok_of_spec hs hi1, hi_v]
  have hkey_v : key.val = r.val.toNat * 1024 + m2.val := by
    have hs : i1 + m2 ⦃ y => y.val = i1.val + m2.val ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
    rw [ok_of_spec hs hkey, hi1_v]
  have hep_v : (UScalar.cast UScalarTy.U64 (s.gw.gh_ep &&& 16777215#u32)).val =
      s.gw.gh_ep.val &&& 16777215 := by
    rw [u32_cast_u64_val]
    show (s.gw.gh_ep &&& 16777215#u32).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and]
    rfl
  have hep_lt : (s.gw.gh_ep.val &&& 16777215) < 2 ^ 24 := by
    have h1 : s.gw.gh_ep.val &&& 16777215 ≤ 16777215 := Nat.and_le_right
    omega
  have hloop_spec : ∃ h_out s_out, res = (h_out, packSearch s_out) ∧
      s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins, w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
      HcCacheOk s_out Lo Bound ∧ 0 ≤ h_out.val ∧ Lo r.val.toNat ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val ∧ T s_out := by
    unfold u2rs.gw3.Search.w_hc_loop at hloop
    refine loop_ok_inv
      (fun hsh1 => u2rs.gw3.Search.w_hc_loop.body s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
        s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out
        s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm
        s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on
        s.collected s.gw.gh_ep s.gw.ghh s.gw.gct s.gw.w_m s.gw.w_k s.gw.w_r s.gw.w_tx s.gw.w_ty
        s.gw.w_tz s.gw.w_full s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st s.gw.w_cov
        s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv
        s.gw.w_br s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey s.gw.w_ez s.gw.w_ne2
        s.gw.w_fx s.gw.w_fy s.gw.w_fz s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx
        s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead s.gw.wi_ok s.gw.cand_row
        s.gw.cand_off s.gw.cand_len s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl
        s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr r m2 key
        (UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)) hsh1)
      (fun _ => True)
      (fun p => ∃ h_out s_out, p = (h_out, packSearch s_out) ∧
        s_out = { s with gw := { s.gw with ghh := s_out.gw.ghh, w_hins := s_out.gw.w_hins, w_br := s_out.gw.w_br, w_brok := s_out.gw.w_brok } } ∧
        HcCacheOk s_out Lo Bound ∧ 0 ≤ h_out.val ∧ Lo r.val.toNat ≤ h_out.val ∧ h_out.val ≤ Bound r.val.toNat m2.val ∧ T s_out)
      ?_ (UScalar.cast .Usize i3) res trivial hloop
    intro hsh1 cf _ hbody
    unfold u2rs.gw3.Search.w_hc_loop.body at hbody
    obtain ⟨e, he, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i35, hi35, hbody⟩ := bind_eq_ok hbody
    have he_lt : hsh1.val < s.gw.ghh.val.length := by
      by_contra hge
      have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1 = fail .arrayOutOfBounds := by
        have hnone : s.gw.ghh.val[hsh1.val]? = none := List.getElem?_eq_none (by omega)
        have hn2 : (s.gw.ghh.slice)[hsh1.val]? = none := hnone
        simp only [alloc.vec.Vec.index, Slice.index_usize, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index]
        try unfold Slice.index_usize
        try simp only [Slice.getElem?_Usize_eq, Slice.getElem?_Nat_eq]
        rw [show (s.gw.ghh.slice.val)[hsh1.val]? = none from hn2]
      rw [hfail] at he; simp at he
    have he_eq : e = s.gw.ghh.val[hsh1.val]! := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U64) s.gw.ghh hsh1
          ⦃ y => y = s.gw.ghh.val[hsh1.val]'he_lt ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact he_lt | assumption | omega | simp_all)
      rw [ok_of_spec hs he, ← gb _ _ he_lt]
    have hi35v : i35.val = e.val / 2 ^ 40 := u64_shr_eq_ok e i35 40#i32 (by decide) hi35
    by_cases hmiss : i35 != UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)
    · simp only [hmiss, ite_true] at hbody
      obtain ⟨⟨h_val, s1⟩, hh_call, hbody⟩ := bind_eq_ok hbody
      obtain ⟨hins1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨cap4, _, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      obtain ⟨hs1_eq, hh_nn, hh_lo, hh_le, hT1⟩ := hw_h h_val s1 hh_call
      obtain ⟨br', brok', hs1_eq'⟩ : ∃ br' brok',
          s1 = { s with gw := { s.gw with w_br := br', w_brok := brok' } } := ⟨_, _, hs1_eq⟩
      clear hs1_eq
      have hs1_eq := hs1_eq'
      clear hs1_eq'
      by_cases hover : hins1 > UScalar.hcast .I32 cap4
      · simp only [hover, ite_true] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        refine ⟨h_val, { s1 with gw := { s1.gw with w_hins := hins1 } }, rfl, by rw [hs1_eq], ?_, hh_nn, hh_lo, hh_le,
          hTw s1 s1.gw.ghh hins1 hT1⟩
        intro idx hidx; dsimp only at hidx ⊢; rw [hs1_eq] at hidx ⊢; exact hCache idx hidx
      · simp only [hover, ite_false] at hbody
        obtain ⟨h1, hh1, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        obtain ⟨i40, hi40, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i42, hi42, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        have hh1_props : 0 ≤ h1.val ∧ h1.val ≤ 255 ∧ h1.val ≤ h_val.val := by
          by_cases h255 : h_val > 255#i32
          · rw [if_pos h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            have : 255 < h_val.val := by scalar_tac
            exact ⟨by decide, by decide, by show (255 : Int) ≤ h_val.val; omega⟩
          · rw [if_neg h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            have : h_val.val ≤ 255 := by scalar_tac
            exact ⟨hh_nn, this, le_refl _⟩
        have hh1_lo : Lo r.val.toNat ≤ h1.val := by
          have hl1 := hLo r.val.toNat
          by_cases h255 : h_val > 255#i32
          · rw [if_pos h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            show Lo r.val.toNat ≤ 255
            omega
          · rw [if_neg h255] at hh1; replace hh1 := Aeneas.Std.Result.ok_injective hh1; subst hh1
            exact hh_lo
        have hhv_v : (IScalar.hcast UScalarTy.U64 h1).val = h1.val.toNat := i32_hcast_u64_val h1 hh1_props.1
        have hi40_v : i40.val = (s.gw.gh_ep.val &&& 16777215) <<< 40 := by
          have h := u64_shl40_ok hi40
          rw [hep_v, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have hi42_v : i42.val = key.val <<< 8 := by
          have hkv : (UScalar.cast UScalarTy.U64 key).val = key.val := u32_cast_u64_val key
          have hkl : key.val < 2 ^ 32 := key.bv.isLt
          have h := u64_shl8_ok hi42
          rw [hkv, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have hent_val : ((i40 ||| i42) ||| IScalar.hcast .U64 h1).val =
            ((s.gw.gh_ep.val &&& 16777215) <<< 40) ||| (key.val <<< 8) ||| h1.val.toNat := by
          show (((i40 ||| i42) ||| IScalar.hcast .U64 h1).bv.toNat) = _
          rw [UScalar.bv_or, UScalar.bv_or, BitVec.toNat_or, BitVec.toNat_or]
          show (i40.val ||| i42.val) ||| (IScalar.hcast .U64 h1).val = _
          rw [hi40_v, hi42_v, hhv_v]
        have hfb_eq : fb ((i40 ||| i42) ||| IScalar.hcast .U64 h1) =
            s1.gw.ghh.set hsh1 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) := by
          have hlen1 : hsh1.val < s1.gw.ghh.val.length := by rw [hs1_eq]; exact he_lt
          have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U64) s1.gw.ghh hsh1
              ⦃ p => p.2 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) = s1.gw.ghh.set hsh1 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) ⦄ := by
            step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hlen1 | omega | rw [p_post1])
          exact (ok_of_spec hs hfb :)
        obtain ⟨_, _, hpk_key, hpk_hv⟩ := pack_ghh_fields hep_lt (show key.val < 2 ^ 32 from key.bv.isLt) (by omega : h1.val.toNat < 2 ^ 8)
        refine ⟨h_val, { s1 with gw := { s1.gw with ghh := fb _, w_hins := hins1 } }, rfl,
          by rw [hs1_eq], ?_, hh_nn, hh_lo, hh_le, hTw s1 _ hins1 hT1⟩
        intro idx hidx
        dsimp only at hidx ⊢
        rw [hfb_eq, alloc.vec.Vec.set_val_eq] at hidx ⊢
        rw [List.length_set] at hidx
        rw [gsetv _ _ _ _ (by rw [hs1_eq]; exact he_lt)]
        by_cases hidx_eq : idx = hsh1.val
        · subst hidx_eq
          rw [if_pos rfl, hent_val, hpk_key, hkey_v]
          intro _ _
          have h3 := congrArg (Nat.cast : Nat → Int) hpk_hv
          rw [hkey_v] at h3
          push_cast at h3 ⊢
          rw [h3]
          rw [show (r.val.toNat * 1024 + m2.val) / 1024 = r.val.toNat by omega,
            show (r.val.toNat * 1024 + m2.val) % 1024 = m2.val by omega]
          exact ⟨by omega, by omega⟩
        · rw [if_neg hidx_eq]
          rw [hs1_eq] at hidx ⊢
          exact hCache idx hidx
    · simp only [hmiss, ite_false] at hbody
      have hep_eq : e.val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 := by
        have h0 : i35 = UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32) := by
          by_contra hc; exact hmiss (bne_iff_ne.mpr hc)
        rw [← hi35v, h0, hep_v]
      obtain ⟨i36, hi36, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      have hi36v : i36.val = e.val / 2 ^ 8 := u64_shr_eq_ok e i36 8#i32 (by decide) hi36
      have hkey_ext : (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64)).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
        have hand_v : (i36 &&& 4294967295#u64).val = (e.val / 2 ^ 8) % 2 ^ 32 := by
          show (i36 &&& 4294967295#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and]
          show i36.val &&& (4294967295#u64).bv.toNat = _
          rw [hi36v]
          have hmask : (4294967295#u64).bv.toNat = 2 ^ 32 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
        have hs : lift (UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64))
            ⦃ y => y.val = (i36 &&& 4294967295#u64).val % 2 ^ 32 ⦄ := by
          simp only [lift, WP.spec_ok]; rw [UScalar.cast_val_eq]; simp [UScalarTy.numBits]
        rw [ok_of_spec hs rfl, hand_v, Nat.mod_mod]
      by_cases hhit : UScalar.cast UScalarTy.U32 (i36 &&& 4294967295#u64) = key
      · simp only [hhit, ite_true, lift, bind_ok] at hbody; replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        have hkey_match : (e.val / 2 ^ 8) % 2 ^ 32 = r.val.toNat * 1024 + m2.val := by
          rw [← hkey_ext, hhit, hkey_v]
        have hv_val : (e &&& 255#u64).val = e.val % 256 := by
          show (e &&& 255#u64).bv.toNat = _
          rw [UScalar.bv_and, BitVec.toNat_and]
          have hmask : (255#u64).bv.toNat = 2 ^ 8 - 1 := by decide
          rw [hmask, Nat.and_two_pow_sub_one_eq_mod]
          rfl
        have hh_v : (UScalar.hcast IScalarTy.I32 (e &&& 255#u64)).val = (e.val % 256 : Int) := by
          rw [u64_hcast_i32_val _ (by rw [hv_val]; omega), hv_val]
          omega
        have hc := hCache hsh1.val he_lt (by rw [← he_eq]; exact hep_eq)
          (by rw [← he_eq, hkey_match]; omega)
        rw [← he_eq, hkey_match, show (r.val.toNat * 1024 + m2.val) / 1024 = r.val.toNat by omega,
          show (r.val.toNat * 1024 + m2.val) % 1024 = m2.val by omega] at hc
        exact ⟨UScalar.hcast .I32 (e &&& 255#u64), s, rfl, rfl, hCache, by omega, by rw [hh_v]; exact hc.1,
          by rw [hh_v]; exact hc.2, hT⟩
      · simp only [hhit, ite_false] at hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        replace hbody := Aeneas.Std.Result.ok_injective hbody; subst hbody
        trivial
  obtain ⟨h_out, s_out, hres_eq, hs_out, hC_out, hnn_out, hle_out, hT_out⟩ := hloop_spec
  rw [hres_eq] at hok
  dsimp only [packSearch] at hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  exact ⟨hs_out, hC_out, hnn_out, hle_out, hT_out⟩

end U2rs.WalkTables
