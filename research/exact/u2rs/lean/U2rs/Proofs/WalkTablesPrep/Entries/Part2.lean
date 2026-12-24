import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common
import U2rs.Proofs.WalkTablesPrep.Dominate
import U2rs.Proofs.WalkTablesPrep.Entries.Part1

/-! Part 2 of 2 of `U2rs.Proofs.WalkTablesPrep.Entries` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkTablesPrep
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-- Goal 3 (`gw_entries_spec`): whenever a valid entry-1 cell exists (e.g. `q_{r1-1}` from D1),
`gw_entries` returns `dead = false`, populates `w_ex/y/z[0..w_ne)` (with `1000` padding),
populates `w_f2[0..w_ne2)` and `w_fx/y/z` (with lane-0 padding up to 32) containing every valid
entry-2 cell (e.g. `q_{r1-2}` when `r1 ≥ 2`), and preserves `GwPrepFrame` (and hence `CinfClean`). -/
theorem gw_entries_spec (s : Srch)
    (hlt_spec : LtSpec)
    (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ maxN%)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    (hfree_nb : ∀ c : Std.I32, 0 ≤ c.val → c.val < 131072 →
      ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 →
      ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (h_ent1 : ∀ t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) →
      ∃ d c, IsEntry1 s t1 d c)
    {dead : Bool} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entries s = ok (dead, s')) :
    dead = false ∧
    GwPrepFrame s s' ∧
    1 ≤ s'.gw.w_ne.val ∧ s'.gw.w_ne.val ≤ 6 ∧
    s'.gw.w_ne2.val ≤ 30 ∧
    (∃ t0 t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) ∧
      t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) ∧
      (∀ d c, IsEntry1 s t1 d c → ∃ idx < s'.gw.w_ne.val,
        (s'.gw.w_ex.val[idx]!).val = L42.cx c.val.toNat ∧
        (s'.gw.w_ey.val[idx]!).val = L42.cy c.val.toNat ∧
        (s'.gw.w_ez.val[idx]!).val = L42.cz c.val.toNat) ∧
      (∀ idx, s'.gw.w_ne.val ≤ idx → idx < 16 → (s'.gw.w_ex.val[idx]!).val = 1000 ∧
        (s'.gw.w_ey.val[idx]!).val = 1000 ∧ (s'.gw.w_ez.val[idx]!).val = 1000) ∧
      (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
        ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2 ∧
          ((s'.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2.val.toNat ∧
          ((s'.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2.val.toNat ∧
          ((s'.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2.val.toNat) ∧
      (0 < s'.gw.w_ne2.val → ∀ z, s'.gw.w_ne2.val ≤ z → z < 32 →
        (s'.gw.w_fx.val[z / 16]!).val[z % 16]! = (s'.gw.w_fx.val[0]!).val[0]! ∧
        (s'.gw.w_fy.val[z / 16]!).val[z % 16]! = (s'.gw.w_fy.val[0]!).val[0]! ∧
        (s'.gw.w_fz.val[z / 16]!).val[z % 16]! = (s'.gw.w_fz.val[0]!).val[0]!)) := by
  unfold u2rs.gw3.Search.gw_entries at hok
  obtain ⟨t1, ht1, hok⟩ := bind_eq_ok hok
  have ht1_val : t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) := by
    by_cases hnt2 : s.nt >= 2#i32
    · simp only [hnt2, ite_true] at ht1
      have h2 : 2 ≤ s.nt.val := by scalar_tac
      obtain ⟨i, hi, ht1⟩ := bind_eq_ok ht1
      obtain ⟨i1, hi1, ht1⟩ := bind_eq_ok ht1
      have hiv : i.val = -s.nt.val := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : -. s.nt ⦃ r => r.val = -s.nt.val ⦄) hi :)
      have hi1v : i1.val = -s.nt.val + 1 := by
        have hs : i + 1#i32 ⦃ r => r.val = i.val + 1 ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs hi1, hiv]
      have hlt := ok_of_spec (hlt_spec s i1 (by omega) (by omega)) ht1
      rw [if_pos h2, hlt, show (60 + i1.val).toNat = (60 - s.nt.val + 1).toNat by omega]
    · simp only [hnt2, Bool.false_eq_true, ite_false, ok.injEq] at ht1; subst ht1
      have hlt2 : ¬ (2 ≤ s.nt.val) := by scalar_tac
      rw [if_neg hlt2]; decide
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨hF1, hgw1, hne1_6, hent1, hpad1⟩ := gw_entry1_spec s t1 hcinf htl_nb hs1
  obtain ⟨d0, c0, hE0⟩ := h_ent1 t1 ht1_val
  obtain ⟨idx0, hidx0, -⟩ := hent1 d0 c0 hE0
  have hne1_pos : 1 ≤ s1.gw.w_ne.val := by omega
  have hne1_nz : ¬ (s1.gw.w_ne = 0#usize) := fun h0 => by
    have : s1.gw.w_ne.val = 0 := by rw [h0]; rfl
    omega
  try simp only [hne1_nz, ite_false] at hok
  obtain ⟨t0, ht0, hok⟩ := bind_eq_ok hok
  have ht0_val : t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) := by
    by_cases hnt1 : s1.nt >= 1#i32
    · simp only [hnt1, ite_true] at ht0
      have h1 : 1 ≤ s.nt.val := by
        have h1' : 1 ≤ s1.nt.val := by clear hgw1; scalar_tac
        rw [hF1.nt] at h1'; exact h1'
      obtain ⟨i, hi, ht0⟩ := bind_eq_ok ht0
      have hiv : i.val = -s.nt.val := by
        have hnt_eq := hF1.nt
        have hnt_b : 0 ≤ s1.nt.val ∧ s1.nt.val ≤ maxN% := by rw [hnt_eq]; exact hnt
        have hs : -. s1.nt ⦃ r => r.val = -s1.nt.val ⦄ := by step; omega
        rw [ok_of_spec hs hi, hnt_eq]
      have hlt := ok_of_spec (hlt_spec s1 i (by omega) (by omega)) ht0
      rw [if_pos h1, hlt, hF1.lb, show (60 + i.val).toNat = (60 - s.nt.val).toNat by omega]
    · simp only [hnt1, ite_false, ok.injEq] at ht0; subst ht0
      have hlt1 : ¬ (1 ≤ s.nt.val) := by
        have h1' : ¬ (1 ≤ s1.nt.val) := by clear hgw1; scalar_tac
        rw [hF1.nt] at h1'; exact h1'
      rw [if_neg hlt1]; decide
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  let s1' : Srch := { s1 with gw := { s1.gw with w_ne2 := 0#usize } }
  have hF1' : GwPrepFrame s s1' :=
    hF1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinv0 : F2Inv s1' := ⟨by show (0 : Nat) ≤ 30; omega, fun _ h => by simp [s1'] at h⟩
  obtain ⟨hF2, hgw2, hF2_2, hent2⟩ := gw_entry2_spec s1' t0 t1
    (by rw [hF1'.cinf]; exact hcinf) (by rw [hF1'.tl]; exact htl_nb)
    (by rw [hF1'.cinf]; exact hfree_nb) hinv0 hs2
  have hF12 : GwPrepFrame s s2 := hF1'.trans hF2
  have hne_eq2 : s2.gw.w_ne = s1.gw.w_ne ∧ s2.gw.w_ex = s1.gw.w_ex ∧
      s2.gw.w_ey = s1.gw.w_ey ∧ s2.gw.w_ez = s1.gw.w_ez := by
    rw [hgw2]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hE2_lift : ∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 → IsEntry2 s1' t0 t1 i k2 c c2 := by
    intro i k2 c c2 hE
    unfold IsEntry2 IsEntry1 at hE ⊢
    rw [hF1'.hd, hF1'.tl, hF1'.cinf]; exact hE
  by_cases hne2_pos : s2.gw.w_ne2 > 0#usize
  · simp only [hne2_pos, ite_true] at hok
    have hne2_gt : 0 < s2.gw.w_ne2.val := by clear hgw1 hgw2; scalar_tac
    obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
    obtain ⟨x0, hx0, hok⟩ := bind_eq_ok hok
    obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
    obtain ⟨y0, hy0, hok⟩ := bind_eq_ok hok
    obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
    obtain ⟨z0, hz0, hok⟩ := bind_eq_ok hok
    obtain ⟨s3, hpad, hok⟩ := bind_eq_ok hok
    simp only [ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hdead_f, hs3_eq⟩ := hok
    subst hdead_f hs3_eq
    have hx0e : x0 = (s2.gw.w_fx.val[0]!).val[0]! := by
      have hae : a = s2.gw.w_fx.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fx 0#usize ⦃ r => r = s2.gw.w_fx.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha, ← gb _ _ (by simp)]
      have hs : Array.index_usize a 0#usize ⦃ r => r = a.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hx0, ← gb _ _ (by simp), hae]
    have hy0e : y0 = (s2.gw.w_fy.val[0]!).val[0]! := by
      have hae : a1 = s2.gw.w_fy.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fy 0#usize ⦃ r => r = s2.gw.w_fy.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha1, ← gb _ _ (by simp)]
      have hs : Array.index_usize a1 0#usize ⦃ r => r = a1.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hy0, ← gb _ _ (by simp), hae]
    have hz0e : z0 = (s2.gw.w_fz.val[0]!).val[0]! := by
      have hae : a2 = s2.gw.w_fz.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fz 0#usize ⦃ r => r = s2.gw.w_fz.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha2, ← gb _ _ (by simp)]
      have hs : Array.index_usize a2 0#usize ⦃ r => r = a2.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hz0, ← gb _ _ (by simp), hae]
    obtain ⟨hF3, hgw3, hkeep3, hpad3⟩ := pad_lanes_spec (32 - s2.gw.w_ne2.val) s2 s2.gw.w_ne2 x0 y0 z0
      (le_refl _) (by have := hF2_2.1; omega) hpad
    have hne_eq3 : s3.gw.w_ne = s1.gw.w_ne ∧ s3.gw.w_ex = s1.gw.w_ex ∧
        s3.gw.w_ey = s1.gw.w_ey ∧ s3.gw.w_ez = s1.gw.w_ez ∧
        s3.gw.w_ne2 = s2.gw.w_ne2 ∧ s3.gw.w_f2 = s2.gw.w_f2 := by
      rw [hgw3]; exact ⟨hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2, rfl, rfl⟩
    refine ⟨rfl, hF12.trans hF3, by rw [hne_eq3.1]; exact hne1_pos,
      by rw [hne_eq3.1]; exact hne1_6, by rw [hne_eq3.2.2.2.2.1]; exact hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, ?_⟩
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hent1
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, hzf2⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      obtain ⟨_, _, hfx, hfy, hfz⟩ := hF2_2.2 z hz
      obtain ⟨k1, k2', k3⟩ := hkeep3 z hz
      refine ⟨z, by rw [hne_eq3.2.2.2.2.1]; exact hz, by rw [hne_eq3.2.2.2.2.2]; exact hzf2,
        by rw [k1, hfx, hzf2], by rw [k2', hfy, hzf2], by rw [k3, hfz, hzf2]⟩
    · intro _ z hz1 hz2
      rw [hne_eq3.2.2.2.2.1] at hz1
      obtain ⟨p1, p2, p3⟩ := hpad3 z hz1 hz2
      obtain ⟨k01, k02, k03⟩ := hkeep3 0 hne2_gt
      simp only [Nat.zero_div, Nat.zero_mod] at k01 k02 k03
      rw [p1, p2, p3, k01, k02, k03, hx0e, hy0e, hz0e]
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hne2_pos, ite_false, ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hdead_f, hs2_eq⟩ := hok
    subst hdead_f hs2_eq
    have hne2_0 : s2.gw.w_ne2.val = 0 := by
      have : ¬ (s2.gw.w_ne2.val > 0) := by exact hne2_pos
      omega
    refine ⟨rfl, hF12, by rw [hne_eq2.1]; exact hne1_pos,
      by rw [hne_eq2.1]; exact hne1_6, hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, fun h => by omega⟩
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hent1
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, _⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      omega

end WalkTablesPrep
end U2rs
