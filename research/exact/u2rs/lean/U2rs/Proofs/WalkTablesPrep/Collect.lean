import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-! ## 2. Goal 1: `find_cell`, `ray_full_check`, and `gw_collect` -/

theorem find_cell_loop_spec (cell : Array Std.I32 64#usize) (m : Std.Usize) (s : Std.I32)
    (hm : m.val ≤ 64) {f : Std.I32}
    (hok : u2rs.gw3.Search.find_cell_loop cell m s (-1)#i32 0#usize = ok f) :
    (f.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
    (0 ≤ f.val → f.val.toNat < m.val ∧ cell.val[f.val.toNat]! = s) := by
  unfold u2rs.gw3.Search.find_cell_loop at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.find_cell_loop.body cell m s p.1 p.2)
    (fun p => m.val - p.2.val)
    (fun p => p.2.val ≤ m.val ∧
      (p.1.val < 0 ↔ ∀ j < p.2.val, cell.val[j]! ≠ s) ∧
      (0 ≤ p.1.val → p.1.val.toNat < p.2.val ∧ cell.val[p.1.val.toNat]! = s))
    (fun r => (r.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
      (0 ≤ r.val → r.val.toNat < m.val ∧ cell.val[r.val.toNat]! = s))
    ?_ ((-1)#i32, 0#usize) f ?_ hok
  · rintro ⟨f1, i⟩ cf ⟨hle, hneg, hpos⟩ hbody
    unfold u2rs.gw3.Search.find_cell_loop.body at hbody
    by_cases hilt : i < m
    · simp only [hilt, ite_true] at hbody
      have hilt' : i.val < m.val := by scalar_tac
      by_cases hfl : f1 < 0#i32
      · simp only [hfl, ite_true] at hbody
        have hfl' : f1.val < 0 := by scalar_tac
        obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
        obtain ⟨f2, hf2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
        try simp only [ok.injEq] at hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        have hi1_eq : i1 = cell.val[i.val]! := by
          have hs : Array.index_usize cell i ⦃ r => r = cell.val[i.val]'(by simp; omega) ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [ok_of_spec hs hi1, gb _ _ (by simp; omega)]
        have hi2_val : i2.val = i.val + 1 := by
          have hs : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [hi2] at hs
          simpa [WP.spec_ok] using hs
        try dsimp only at *
        refine ⟨⟨by omega, ?_, ?_⟩, by omega⟩
        · by_cases heq : i1 = s
          · simp only [heq, ite_true, ok.injEq] at hf2
            subst hf2
            have hf2v : (UScalar.hcast IScalarTy.I32 i).val = (i.val : Int) :=
              usize_hcast_i32_val i (by omega)
            constructor
            · intro hlt; omega
            · intro hall; exfalso; exact hall i.val (by omega) (hi1_eq ▸ heq)
          · simp only [heq, ite_false, ok.injEq] at hf2
            subst hf2
            constructor
            · intro _ j hj
              by_cases hji : j = i.val
              · subst hji; rw [← hi1_eq]; exact heq
              · exact hneg.mp hfl' j (by omega)
            · intro _; exact hfl'
        · by_cases heq : i1 = s
          · simp only [heq, ite_true, ok.injEq] at hf2
            subst hf2
            have hf2v : (UScalar.hcast IScalarTy.I32 i).val = (i.val : Int) :=
              usize_hcast_i32_val i (by omega)
            intro _
            try dsimp only at *
            refine ⟨by omega, ?_⟩
            rw [show (UScalar.hcast IScalarTy.I32 i).val.toNat = i.val by omega, ← hi1_eq]
            exact heq
          · simp only [heq, ite_false, ok.injEq] at hf2
            subst hf2
            intro hge; omega
      · simp only [hfl, ite_false, ok.injEq] at hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        have hfge : 0 ≤ f1.val := by scalar_tac
        obtain ⟨hft, hcell⟩ := hpos hfge
        try dsimp only at *
        refine ⟨⟨fun hlt => absurd hlt (by omega), fun hall => absurd hcell (hall _ (by omega))⟩,
          fun _ => ⟨by omega, hcell⟩⟩
    · simp only [hilt, ite_false, ok.injEq] at hbody
      first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
      have hieq : i.val = m.val := by scalar_tac
      rw [← hieq]
      exact ⟨hneg, hpos⟩
  · refine ⟨by simp, ⟨fun _ j hj => by simp at hj, fun _ => by decide⟩, fun h => by exfalso; scalar_tac⟩

theorem find_cell_spec (cell : Array Std.I32 64#usize) (m : Std.Usize) (s : Std.I32)
    (hm : m.val ≤ 64) {f : Std.I32}
    (hok : u2rs.gw3.Search.find_cell cell m s = ok f) :
    (f.val < 0 ↔ ∀ j < m.val, cell.val[j]! ≠ s) ∧
    (0 ≤ f.val → f.val.toNat < m.val ∧ cell.val[f.val.toNat]! = s) :=
  find_cell_loop_spec cell m s hm hok

theorem ray_full_check_loop0_frame (s : Srch) (li nn : Std.Usize) (r1 : Std.I32)
    (c2 : Array Std.I32 64#usize) (m2 : Std.Usize) (full2 : Bool) (a2 : Std.Usize)
    (ha2 : a2.val ≤ nn.val) {res : Srch × Bool}
    (hok : u2rs.gw3.Search.ray_full_check_loop0 s li nn r1 c2 m2 full2 a2 = ok res) :
    res.1 = s := by
  unfold u2rs.gw3.Search.ray_full_check_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.ray_full_check_loop0.body s li nn r1 p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => nn.val - p.2.2.2.val)
    (fun p => p.2.2.2.val ≤ nn.val)
    (fun r => r.1 = s)
    ?_ (c2, m2, full2, a2) res ha2 hok
  rintro ⟨c2', m2', full2', a2'⟩ cf hle hbody
  unfold u2rs.gw3.Search.ray_full_check_loop0.body at hbody
  by_cases ha : a2' < nn
  · simp only [ha, ite_true] at hbody
    have ha' : a2'.val < nn.val := by scalar_tac
    cases full2' with
    | true =>
      try simp only [ite_true, ok.injEq] at hbody
      subst hbody; rfl
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a21, ha21, hbody⟩ := bind_eq_ok hbody
      have ha21v : a21.val = a2'.val + 1 := by
        have hs : a2' + 1#usize ⦃ r => r.val = a2'.val + 1 ⦄ := by
          step
          all_goals (first | assumption | omega | simp_all)
        rw [ha21] at hs
        simpa [WP.spec_ok] using hs
      split at hbody
      · obtain ⟨⟨c21, m21, full21⟩, _, hbody⟩ := bind_eq_ok hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        try dsimp only
        exact ⟨by omega, by omega⟩
      · have h' := ok.injEq.mp hbody; subst h'
        try dsimp only
        exact ⟨by omega, by omega⟩
  · simp only [ha, ite_false, ok.injEq] at hbody
    subst hbody; rfl

theorem ray_full_check_frame (s : Srch) (li nn : Std.Usize) (r1 : Std.I32) {s' : Srch}
    (hok : u2rs.gw3.Search.ray_full_check s li nn r1 = ok s') :
    GwPrepFrame s s' ∧ s'.gw = s.gw := by
  unfold u2rs.gw3.Search.ray_full_check at hok
  obtain ⟨⟨s1, full2⟩, hloop, hrest⟩ := bind_eq_ok hok
  have hs1 : s1 = s := ray_full_check_loop0_frame s li nn r1 _ 0#usize false 0#usize (by simp) hloop
  replace hs1 : s1 = s := hs1
  subst s1
  cases full2 with
  | true =>
    simp only [ite_true, ok.injEq] at hrest
    first | subst hrest | (have h' := ok.injEq.mp hrest; subst h')
    exact ⟨GwPrepFrame.refl s, rfl⟩
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hrest
    obtain ⟨i, _, hrest⟩ := bind_eq_ok hrest
    simp only [ok.injEq] at hrest
    first | subst hrest | (have h' := ok.injEq.mp hrest; subst h')
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩

theorem gw_collect_loop0_frame (s : Srch) (li nn : Std.Usize) {res : Srch × Bool}
    (hok : u2rs.gw3.Search.gw_collect_loop0 s li nn false 0#usize = ok res) :
    GwPrepFrame s res.1 ∧ res.1.gw = s.gw := by
  unfold u2rs.gw3.Search.gw_collect_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop0.body li nn p.1 p.2.1 p.2.2)
    (fun p => nn.val - p.2.2.val)
    (fun p => p.2.2.val ≤ nn.val ∧ GwPrepFrame s p.1 ∧ p.1.gw = s.gw)
    (fun r => GwPrepFrame s r.1 ∧ r.1.gw = s.gw)
    ?_ (s, false, 0#usize) res ⟨by simp, GwPrepFrame.refl s, rfl⟩ hok
  rintro ⟨s1, ray, a⟩ cf ⟨hle, hF, hgw⟩ hbody
  unfold u2rs.gw3.Search.gw_collect_loop0.body at hbody
  by_cases ha : a < nn
  · simp only [ha, ite_true] at hbody
    have ha' : a.val < nn.val := by scalar_tac
    cases ray with
    | true =>
      simp only [ite_true, ok.injEq] at hbody; subst hbody; exact ⟨hF, hgw⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨⟨st', ray1⟩, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
      first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
      have ha2v : a2.val = a.val + 1 := by
        have hs : a + 1#usize ⦃ r => r.val = a.val + 1 ⦄ := by
          step
          all_goals (first | assumption | omega | simp_all)
        rw [ha2] at hs
        simpa [WP.spec_ok] using hs
      have hF' : GwPrepFrame s1 { s1 with st := st' } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl⟩
      try dsimp only
      exact ⟨⟨by omega, hF.trans hF', hgw⟩, by omega⟩
  · simp only [ha, ite_false, ok.injEq] at hbody; subst hbody; exact ⟨hF, hgw⟩

/-- Pack a `Search` state together with `(m, status, b)` into the 50-tuple returned by
`gw_collect_loop1_loop0`. -/
def packCollect (s : Srch) (m : Std.Usize) (status : Std.I32) (b : Std.U64) :=
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw, s.scr, m, status, b)

set_option maxHeartbeats 2000000 in
/-- Inner loop of `gw_collect`: collects reachable sites of obligation `oi` into `cell_c` and
sets their bits in `b`. -/
theorem gw_collect_loop1_loop0_spec (s : Srch) (r1 : Std.I32) (li nn m0 : Std.Usize)
    (raypend : Bool) (oi : Std.Usize)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hm0 : m0.val ≤ 64) (hoi : oi.val < s.obs.val.length)
    (hcnt : (s.obs.val[oi.val]!).cnt.val ≤ 56)
    (hsite : ∀ u < (s.obs.val[oi.val]!).cnt.val,
      0 ≤ ((s.obs.val[oi.val]!).site.val[u]!).val ∧ ((s.obs.val[oi.val]!).site.val[u]!).val < 131072)
    {res}
    (hok : u2rs.gw3.Search.gw_collect_loop1_loop0 s r1 li nn m0 raypend 0#i32 oi 0#u64 0#usize = ok res) :
    let o := s.obs.val[oi.val]!
    ∃ s1 m1 st1 b1, res = packCollect s1 m1 st1 b1 ∧
      m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧
      s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)) := by
  intro o
  have hcnt_o : o.cnt.val ≤ 56 := hcnt
  unfold u2rs.gw3.Search.gw_collect_loop1_loop0 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop1_loop0.body r1 li nn raypend oi
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => o.cnt.val - p.2.2.2.2.val)
    (fun p =>
      let s1 := p.1; let m1 := p.2.1; let st1 := p.2.2.1; let b1 := p.2.2.2.1; let u1 := p.2.2.2.2
      u1.val ≤ o.cnt.val ∧ m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < u1.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < u1.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)))
    (fun r => ∃ s1 m1 st1 b1, r = packCollect s1 m1 st1 b1 ∧
      m0.val ≤ m1.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c } ∧
      (∀ j < m0.val, s1.gw.cell_c.val[j]! = s.gw.cell_c.val[j]!) ∧
      (st1.val = 0 →
        (∀ j, b1.bv.getLsbD j = true → j < m1.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧ b1.bv.getLsbD j = true)))
    ?_ (s, m0, 0#i32, 0#u64, 0#usize) res ?_ hok
  · rintro ⟨s1, m1, st1, b1, u1⟩ cf ⟨hu1, hm01, hm1, hst1, hF, hgw, hcc0, hinv⟩ hbody
    unfold u2rs.gw3.Search.gw_collect_loop1_loop0.body at hbody
    obtain ⟨o', ho', hbody⟩ := bind_eq_ok hbody
    have ho'_eq : o' = o := by
      have hoi1 : oi.val < s1.obs.val.length := by rw [hF.obs]; exact hoi
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.Ob) s1.obs oi
          ⦃ r => r = s1.obs.val[oi.val]'hoi1 ⦄ := by
        step; all_goals (first | assumption | omega | (simp only [alloc.vec.Vec.length]; omega) | simp_all)
      rw [ok_of_spec hs ho', ← gb _ _ hoi1, hF.obs]
    subst ho'_eq
    by_cases hult : u1 < o.cnt
    · simp only [hult, ite_true] at hbody
      have hult' : u1.val < o.cnt.val := hult
      by_cases hst0 : st1 = 0#i32
      · simp only [hst0, ite_true] at hbody
        have hst0v : st1.val = 0 := by rw [hst0]; rfl
        obtain ⟨hinv_b, hinv_c⟩ := hinv hst0v
        obtain ⟨s_site, hs_site, hbody⟩ := bind_eq_ok hbody
        obtain ⟨u2, hu2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d1, hd1, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d2, hd2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨d12, hd12, hbody⟩ := bind_eq_ok hbody
        have hs_eq : s_site = o.site.val[u1.val]! := by
          have hs : Array.index_usize o.site u1 ⦃ r => r = o.site.val[u1.val]'(by simp; omega) ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [ok_of_spec hs hs_site, ← gb _ _ (by simp; omega)]
        have hu2v : u2.val = u1.val + 1 := by
          have hs : u1 + 1#usize ⦃ r => r.val = u1.val + 1 ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [hu2] at hs
          simpa [WP.spec_ok] using hs
        have hsrng := hsite u1.val hult'
        rw [← hs_eq] at hsrng
        have hd1v : d1.val = (L42.mdist s.hd.val.toNat s_site.val.toNat : Int) := by
          have hs := hmd s1.hd s_site (by rw [hF.hd]; exact hhd.1) (by rw [hF.hd]; exact hhd.2)
            hsrng.1 hsrng.2
          rw [ok_of_spec hs hd1, hF.hd]
        have hd2v : d2.val = (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) := by
          have hs := hmd s_site s1.tl hsrng.1 hsrng.2
            (by rw [hF.tl]; exact htl.1) (by rw [hF.tl]; exact htl.2)
          rw [ok_of_spec hs hd2, hF.tl]
        have hd12v : d12.val = d1.val + d2.val := by
          have hd1_b : 0 ≤ d1.val ∧ d1.val ≤ 200 := by
            rw [hd1v]
            have hh : s.hd.val.toNat < 131072 := by omega
            have hs' : s_site.val.toNat < 131072 := by omega
            unfold L42.mdist L42.absd; split <;> split <;> split <;> omega
          have hd2_b : 0 ≤ d2.val ∧ d2.val ≤ 200 := by
            rw [hd2v]
            have hh : s.tl.val.toNat < 131072 := by omega
            have hs' : s_site.val.toNat < 131072 := by omega
            unfold L42.mdist L42.absd; split <;> split <;> split <;> omega
          have hs : d1 + d2 ⦃ r => r.val = d1.val + d2.val ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [hd12] at hs
          simpa [WP.spec_ok] using hs
        by_cases hreach : d12 <= r1
        · simp only [hreach, ite_true] at hbody
          have hreach' : (L42.mdist s.hd.val.toNat s_site.val.toNat : Int) +
              (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) ≤ r1.val := by
            have : d12.val ≤ r1.val := by clear hgw; scalar_tac
            omega
          obtain ⟨f, hf, hbody⟩ := bind_eq_ok hbody
          obtain ⟨hf_neg, hf_pos⟩ := find_cell_spec s1.gw.cell_c m1 s_site hm1 hf
          obtain ⟨⟨s2, m2, st2, f1⟩, hbranch, hbody⟩ := bind_eq_ok hbody
          by_cases hf0 : f < 0#i32
          · simp only [hf0, ite_true] at hbranch
            by_cases hm64 : m1 >= 64#usize
            · simp only [hm64, ite_true] at hbranch
              obtain ⟨i3, _, hbranch⟩ := bind_eq_ok hbranch
              obtain ⟨s_full, hs_full, hbranch⟩ := bind_eq_ok hbranch
              simp only [ok.injEq] at hbranch
              simp only [Prod.mk.injEq] at hbranch
              obtain ⟨h_s, h_m, h_st, h_f⟩ := hbranch
              subst s2 m2 st2 f1
              have hF_full : GwPrepFrame s1 s_full ∧ s_full.gw = s1.gw := by
                cases raypend with
                | true =>
                  simp only [ite_true] at hs_full
                  obtain ⟨hF1, hgw1⟩ := ray_full_check_frame _ li nn r1 hs_full
                  refine ⟨GwPrepFrame.trans ?_ hF1, hgw1⟩
                  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
                | false =>
                  simp only [Bool.false_eq_true, ite_false, ok.injEq] at hs_full
                  subst hs_full
                  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
              try simp only [show (1#i32 = 0#i32) = False by decide, ite_false, ok.injEq] at hbody
              first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
              try dsimp only at *
              refine ⟨⟨by omega, hm01, hm1, Or.inr rfl, hF.trans hF_full.1, ?_, ?_, fun h => by exfalso; exact absurd h (by decide)⟩, by omega⟩
              · rw [hF_full.2]; exact hgw
              · intro j hj; rw [hF_full.2]; exact hcc0 j hj
            · simp only [hm64, ite_false] at hbranch
              have hm_lt : m1.val < 64 := by clear hgw; scalar_tac
              obtain ⟨a_cc, ha_cc, hbranch⟩ := bind_eq_ok hbranch
              simp only [lift, bind_ok] at hbranch
              obtain ⟨m2', hm2', hbranch⟩ := bind_eq_ok hbranch
              simp only [ok.injEq] at hbranch
              simp only [Prod.mk.injEq] at hbranch
              obtain ⟨h_s, h_m, h_st, h_f⟩ := hbranch
              subst s2 m2 st2 f1
              have hm2v : m2'.val = m1.val + 1 := by
                have hs : m1 + 1#usize ⦃ r => r.val = m1.val + 1 ⦄ := by
                  step
                  all_goals (first | assumption | omega | simp_all)
                have h' := ok_of_spec hs hm2'
                exact h'
              have ha_eq : a_cc = s1.gw.cell_c.set m1 s_site := by
                have hs : Array.update s1.gw.cell_c m1 s_site ⦃ r => r = s1.gw.cell_c.set m1 s_site ⦄ := by
                  step
                  all_goals (first | assumption | omega | simp_all)
                rw [ha_cc] at hs
                simpa [WP.spec_ok] using hs
              have ha_get : ∀ j, a_cc.val[j]! = if j = m1.val then s_site else s1.gw.cell_c.val[j]! := by
                intro j; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
              try simp only [hst0, ite_true] at hbody
              obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
              try simp only [lift, bind_ok, ok.injEq] at hbody
              first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
              have hf2v : (UScalar.hcast IScalarTy.I32 m1).val = (m1.val : Int) :=
                usize_hcast_i32_val m1 (by omega)
              have hsh_bv : sh.bv = 1#64 <<< m1.val := by
                have hs : 1#u64 <<< (UScalar.hcast IScalarTy.I32 m1) ⦃ r => r.bv = 1#64 <<< m1.val ⦄ := by
                  step as ⟨r, _, hrbv⟩
                  rw [hrbv, hf2v]; rfl
                rw [hsh] at hs
                simpa [WP.spec_ok] using hs
              have hF2 : GwPrepFrame s { s1 with gw := { s1.gw with cell_c := a_cc } } :=
                hF.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
              have hgw2 : ({ s1 with gw := { s1.gw with cell_c := a_cc } } : Srch).gw =
                  { s.gw with cell_c := a_cc } := by
                (try dsimp only); rw [hgw]
              try dsimp only at *
              refine ⟨⟨by omega, by omega, by omega, Or.inl (by first | exact hst0v | simp), hF2, hgw2,
                fun j hj => by (try dsimp only); rw [ha_get, if_neg (by omega)]; exact hcc0 j hj,
                fun _ => ⟨?_, ?_⟩⟩, by omega⟩
              · intro j hj
                change (b1 ||| sh).bv.getLsbD j = true at hj
                rw [or_bit, show U64.bv sh = _ from hsh_bv, one_shl_bit m1.val j hm_lt, Bool.or_eq_true, decide_eq_true_eq] at hj
                rcases hj with hj | rfl
                · obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
                  try dsimp only at *
                  refine ⟨by omega, u, by omega, ?_, hmd_u⟩
                  (try dsimp only); rw [ha_get, if_neg (by omega)]; exact hcu
                · refine ⟨by omega, u1.val, by omega, ?_, by rw [← hs_eq]; exact hreach'⟩
                  (try dsimp only); rw [ha_get, if_pos rfl, hs_eq]
              · intro u hu hmd_u
                by_cases hu_eq : u = u1.val
                · subst hu_eq
                  try dsimp only at *
                  refine ⟨m1.val, by omega, ?_, ?_⟩
                  · (try dsimp only); rw [ha_get, if_pos rfl, hs_eq]
                  · change (b1 ||| sh).bv.getLsbD m1.val = true
                    rw [or_bit, show U64.bv sh = _ from hsh_bv, one_shl_bit m1.val m1.val hm_lt]; simp
                · obtain ⟨j, hjm, hcu, hjb⟩ := hinv_c u (by omega) hmd_u
                  try dsimp only at *
                  refine ⟨j, by omega, ?_, ?_⟩
                  · (try dsimp only); rw [ha_get, if_neg (by omega)]; exact hcu
                  · rw [or_bit, hjb]; rfl
          · simp only [hf0, ite_false, ok.injEq] at hbranch
            simp only [Prod.mk.injEq] at hbranch
            obtain ⟨h_s, h_m, h_st, h_f⟩ := hbranch
            subst s2 m2 st2 f1
            have hfge : 0 ≤ f.val := by clear hgw; scalar_tac
            obtain ⟨hfm, hfcell⟩ := hf_pos hfge
            try simp only [hst0, ite_true] at hbody
            obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
            try simp only [lift, bind_ok, ok.injEq] at hbody
            first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
            have hsh_bv : sh.bv = 1#64 <<< f.val.toNat := by
              have hs : 1#u64 <<< f ⦃ r => r.bv = 1#64 <<< f.val.toNat ⦄ := by
                step as ⟨r, _, hrbv⟩
                exact hrbv
              rw [hsh] at hs
              simpa [WP.spec_ok] using hs
            try dsimp only at *
            refine ⟨⟨by omega, hm01, hm1, Or.inl (by first | exact hst0v | simp), hF, hgw, hcc0, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
            · intro j hj
              change (b1 ||| sh).bv.getLsbD j = true at hj
              rw [or_bit, show U64.bv sh = _ from hsh_bv, one_shl_bit f.val.toNat j (by omega), Bool.or_eq_true,
                decide_eq_true_eq] at hj
              rcases hj with hj | rfl
              · obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
                exact ⟨hjm, u, by omega, hcu, hmd_u⟩
              · exact ⟨hfm, u1.val, by omega, by rw [← hs_eq, hfcell], by rw [← hs_eq]; exact hreach'⟩
            · intro u hu hmd_u
              by_cases hu_eq : u = u1.val
              · subst hu_eq
                try dsimp only at *
                refine ⟨f.val.toNat, hfm, by rw [← hs_eq]; exact hfcell, ?_⟩
                change (b1 ||| sh).bv.getLsbD f.val.toNat = true
                rw [or_bit, show U64.bv sh = _ from hsh_bv, one_shl_bit f.val.toNat f.val.toNat (by omega)]; simp
              · obtain ⟨j, hjm, hcu, hjb⟩ := hinv_c u (by omega) hmd_u
                exact ⟨j, hjm, hcu, by rw [or_bit, hjb]; rfl⟩
        · simp only [hreach, ite_false, ok.injEq] at hbody
          first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
          have hnot_reach : ¬ ((L42.mdist s.hd.val.toNat s_site.val.toNat : Int) +
              (L42.mdist s_site.val.toNat s.tl.val.toNat : Int) ≤ r1.val) := by
            have : r1.val < d12.val := by clear hgw; scalar_tac
            omega
          try dsimp only at *
          refine ⟨⟨by omega, hm01, hm1, Or.inl (by first | exact hst0v | simp), hF, hgw, hcc0, fun _ => ⟨?_, ?_⟩⟩, by omega⟩
          · intro j hj
            obtain ⟨hjm, u, hu, hcu, hmd_u⟩ := hinv_b j hj
            exact ⟨hjm, u, by omega, hcu, hmd_u⟩
          · intro u hu hmd_u
            by_cases hu_eq : u = u1.val
            · subst hu_eq; rw [← hs_eq] at hmd_u; exact absurd hmd_u hnot_reach
            · exact hinv_c u (by omega) hmd_u
      · simp only [hst0, ite_false, ok.injEq] at hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        have hst1_ne : st1.val ≠ 0 := fun h0 => hst0 (IScalar.eq_of_val_eq h0)
        exact ⟨s1, m1, st1, b1, rfl, hm01, hm1, hst1, hF, hgw, hcc0, fun h0 => absurd h0 hst1_ne⟩
    · simp only [hult, ite_false, ok.injEq] at hbody
      first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
      have hu_eq : u1.val = o.cnt.val := by clear hgw; scalar_tac
      rw [← hu_eq]
      exact ⟨s1, m1, st1, b1, rfl, hm01, hm1, hst1, hF, hgw, hcc0, hinv⟩
  · refine ⟨by simp, le_refl _, hm0, Or.inl rfl, GwPrepFrame.refl s, rfl, fun _ _ => rfl, fun _ => ⟨?_, ?_⟩⟩
    · intro j hj; exfalso; dsimp only at hj
      have : (0#u64).bv.getLsbD j = false := by simp
      rw [this] at hj; cases hj
    · intro u hu; simp at hu

/-- Outer loop of `gw_collect` (`gw_collect_loop1`): under `gap_obl_site` (every pending obligation
has a reachable site with `mdist hd s + mdist s tl ≤ r1`), `status ≠ 2`, and when `status = 0`,
every reachable site of every obligation `a < nn` is present in `cell_c` with its bit set in `msk[a]`. -/
theorem gw_collect_loop1_spec (s : Srch) (r1 : Std.I32) (li nn : Std.Usize) (raypend : Bool)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hoi0 : ∀ a < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[a]!).val)
    (hoi1 : ∀ a < nn.val, ((s.pend.val[li.val]!).val[a]!).val.toNat < s.obs.val.length)
    (hcnt : ∀ a < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val ≤ 56)
    (hsite : ∀ a < nn.val, ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val < 131072)
    (hgap_obl : ∀ a < nn.val,
      let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
      ∃ u < o.cnt.val,
        (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
        (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val)
    {res : Srch × Std.Usize × Std.Usize × Std.I32}
    (hok : u2rs.gw3.Search.gw_collect_loop1 s r1 li nn 0#usize 0#usize raypend 0#i32 0#usize = ok res) :
    let s2 := res.1; let m := res.2.1; let k := res.2.2.1; let status := res.2.2.2
    status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
    GwPrepFrame s s2 ∧
    s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
    (status.val = 0 → k.val = nn.val ∧
      ∀ a < nn.val,
        let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
        (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
            (s2.gw.msk.val[a]!).bv.getLsbD j = true)) := by
  unfold u2rs.gw3.Search.gw_collect_loop1 at hok
  refine loop_ok_decr_nat
    (fun p => u2rs.gw3.Search.gw_collect_loop1.body r1 li nn raypend
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => nn.val - p.2.2.2.2.val)
    (fun p =>
      let s1 := p.1; let m1 := p.2.1; let k1 := p.2.2.1; let st1 := p.2.2.2.1; let a1 := p.2.2.2.2
      a1.val ≤ nn.val ∧ m1.val ≤ 64 ∧ (st1.val = 0 ∨ st1.val = 1) ∧
      GwPrepFrame s s1 ∧ s1.gw = { s.gw with cell_c := s1.gw.cell_c, msk := s1.gw.msk } ∧
      (st1.val = 0 → k1.val = a1.val ∧
        ∀ idx < a1.val,
          let o := s.obs.val[((s.pend.val[li.val]!).val[idx]!).val.toNat]!
          (∀ j, (s1.gw.msk.val[idx]!).bv.getLsbD j = true → j < m1.val ∧
            ∃ u < o.cnt.val, o.site.val[u]! = s1.gw.cell_c.val[j]! ∧
              (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
              (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
          (∀ u < o.cnt.val,
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
            ∃ j < m1.val, s1.gw.cell_c.val[j]! = o.site.val[u]! ∧
              (s1.gw.msk.val[idx]!).bv.getLsbD j = true)))
    (fun r =>
      let s2 := r.1; let m := r.2.1; let k := r.2.2.1; let status := r.2.2.2
      status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
      GwPrepFrame s s2 ∧
      s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
      (status.val = 0 → k.val = nn.val ∧
        ∀ a < nn.val,
          let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
          (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
            ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
              (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
              (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
          (∀ u < o.cnt.val,
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
            ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
              (s2.gw.msk.val[a]!).bv.getLsbD j = true)))
    ?_ (s, 0#usize, 0#usize, 0#i32, 0#usize) res ?_ hok
  · rintro ⟨s1, m1, k1, st1, a1⟩ cf ⟨ha1, hm1, hst1, hF, hgw, hinv⟩ hbody
    unfold u2rs.gw3.Search.gw_collect_loop1.body at hbody
    by_cases halt : a1 < nn
    · simp only [halt, ite_true] at hbody
      have halt' : a1.val < nn.val := halt
      by_cases hst0 : st1 = 0#i32
      · simp only [hst0, ite_true] at hbody
        have hst0v : st1.val = 0 := by rw [hst0]; rfl
        obtain ⟨hk1, hinv_prev⟩ := hinv hst0v
        obtain ⟨row, hrow, hbody⟩ := bind_eq_ok hbody
        obtain ⟨oi_i, hoi_i, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok] at hbody
        have hrow_eq : row = s.pend.val[li.val]! := by
          have hli1 : li.val < s1.pend.val.length := by rw [hF.pend]; exact hli
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32 224#usize))
              s1.pend li ⦃ r => r = s1.pend.val[li.val]'hli1 ⦄ := by
            step; all_goals (first | assumption | omega | (simp only [alloc.vec.Vec.length]; omega) | simp_all)
          rw [ok_of_spec hs hrow, ← gb _ _ hli1, hF.pend]
        have hoi_iv : oi_i.val = ((s.pend.val[li.val]!).val[a1.val]!).val := by
          have hs : Array.index_usize row a1 ⦃ r => r = row.val[a1.val]'(by simp; omega) ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [ok_of_spec hs hoi_i, ← gb _ _ (by simp; omega), hrow_eq]
        have hoi_val : (IScalar.hcast UScalarTy.Usize oi_i).val =
            ((s.pend.val[li.val]!).val[a1.val]!).val.toNat := by
          rw [i32_hcast_usize_val oi_i (by rw [hoi_iv]; exact hoi0 a1.val halt'), hoi_iv]
        obtain ⟨inner_res, hinner, hbody⟩ := bind_eq_ok hbody
        have hspec_in := gw_collect_loop1_loop0_spec s1 r1 li nn m1 raypend
          (IScalar.hcast UScalarTy.Usize oi_i) hmd
          (by rw [hF.hd]; exact hhd) (by rw [hF.tl]; exact htl) hm1
          (by rw [hF.obs, hoi_val]; exact hoi1 a1.val halt')
          (by rw [hF.obs, hoi_val]; exact hcnt a1.val halt')
          (by rw [hF.obs, hoi_val]; exact hsite a1.val halt')
          (by exact hinner)
        obtain ⟨s2, m2, st2, b2, hpack, hm12, hm2, hst2, hF12, hgw12, hcc_keep, hinner_post⟩ := hspec_in
        rw [hpack] at hbody
        dsimp only [packCollect] at hbody
        obtain ⟨⟨st_new, g_new, k2, st_out⟩, hupd, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
        try simp only [ok.injEq] at hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        have ha2v : a2.val = a1.val + 1 := by
          have hs : a1 + 1#usize ⦃ r => r.val = a1.val + 1 ⦄ := by
            step
            all_goals (first | assumption | omega | simp_all)
          rw [ha2] at hs
          simpa [WP.spec_ok] using hs
        by_cases hst2_0 : st2 = 0#i32
        · simp only [hst2_0, ite_true] at hupd
          have hst2v : st2.val = 0 := by rw [hst2_0]; rfl
          obtain ⟨hb2_sound, hb2_comp⟩ := hinner_post hst2v
          have hb2_ne : b2 ≠ 0#u64 := by
            obtain ⟨u0, hu0, hmd0⟩ := hgap_obl a1.val halt'
            have hmd0' : (L42.mdist s1.hd.val.toNat
                ((s1.obs.val[(IScalar.hcast UScalarTy.Usize oi_i).val]!).site.val[u0]!).val.toNat : Int) +
                (L42.mdist ((s1.obs.val[(IScalar.hcast UScalarTy.Usize oi_i).val]!).site.val[u0]!).val.toNat
                  s1.tl.val.toNat : Int) ≤ r1.val := by
              rw [hF.hd, hF.tl, hF.obs, hoi_val]; exact hmd0
            obtain ⟨j0, _, _, hj0b⟩ := hb2_comp u0 (by rw [hF.obs, hoi_val]; exact hu0) hmd0'
            intro h0
            rw [h0] at hj0b
            have : (0#u64).bv.getLsbD j0 = false := by simp
            rw [this] at hj0b; cases hj0b
          simp only [hb2_ne, ite_false] at hupd
          obtain ⟨a_msk, ha_msk, hupd⟩ := bind_eq_ok hupd
          obtain ⟨k2', hk2', hupd⟩ := bind_eq_ok hupd
          simp only [ok.injEq] at hupd
          simp only [Prod.mk.injEq] at hupd
          obtain ⟨h1u, h2u, h3u, h4u⟩ := hupd
          subst st_new g_new k2 st_out
          have ha_msk_eq : a_msk = s2.gw.msk.set k1 b2 := by
            have hs : Array.update s2.gw.msk k1 b2 ⦃ r => r = s2.gw.msk.set k1 b2 ⦄ := by
              step
              all_goals (first | assumption | omega | simp_all)
            rw [ha_msk] at hs
            simpa [WP.spec_ok] using hs
          have hk2v : k2'.val = k1.val + 1 := by
            have hs : k1 + 1#usize ⦃ r => r.val = k1.val + 1 ⦄ := by
              step
              all_goals (first | assumption | omega | simp_all)
            have h' := ok_of_spec hs hk2'
            exact h'
          have hF_out : GwPrepFrame s { s2 with gw := { s2.gw with msk := a_msk } } :=
            (hF.trans hF12).trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
          have hgw_out : ({ s2 with gw := { s2.gw with msk := a_msk } } : Srch).gw =
              { s.gw with cell_c := s2.gw.cell_c, msk := a_msk } := by
            (try dsimp only); rw [hgw12, hgw]
          have hmsk_get : ∀ idx, a_msk.val[idx]! = if idx = a1.val then b2 else s1.gw.msk.val[idx]! := by
            intro idx
            rw [ha_msk_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hk1]; simp; omega), hk1]
            by_cases hidx : idx = a1.val
            · rw [if_pos hidx, if_pos hidx]
            · rw [if_neg hidx, if_neg hidx, hgw12]
          try dsimp only at *
          refine ⟨⟨by omega, hm2, Or.inl (by first | exact hst2v | simp), hF_out, hgw_out, fun _ => ⟨by omega, ?_⟩⟩, by omega⟩
          intro idx hidx
          by_cases hcur : idx = a1.val
          · subst hcur
            try dsimp only
            rw [hmsk_get a1.val, if_pos rfl]
            constructor
            · intro j hj
              obtain ⟨hjm, u, hu, hcu, hmdu⟩ := hb2_sound j hj
              rw [hF.obs, hoi_val] at hu hcu hmdu
              rw [hF.hd, hF.tl] at hmdu
              exact ⟨hjm, u, hu, hcu, hmdu⟩
            · intro u hu hmdu
              have := hb2_comp u (by rw [hF.obs, hoi_val]; exact hu)
                (by rw [hF.hd, hF.tl, hF.obs, hoi_val]; exact hmdu)
              obtain ⟨j, hjm, hcu, hjb⟩ := this
              rw [hF.obs, hoi_val] at hcu
              exact ⟨j, hjm, hcu, hjb⟩
          · obtain ⟨hprev_s, hprev_c⟩ := hinv_prev idx (by omega)
            try dsimp only
            rw [hmsk_get idx, if_neg hcur]
            constructor
            · intro j hj
              obtain ⟨hjm, u, hu, hcu, hmdu⟩ := hprev_s j hj
              exact ⟨by omega, u, hu, by rw [hcc_keep j hjm]; exact hcu, hmdu⟩
            · intro u hu hmdu
              obtain ⟨j, hjm, hcu, hjb⟩ := hprev_c u hu hmdu
              exact ⟨j, by omega, by rw [hcc_keep j hjm]; exact hcu, hjb⟩
        · simp only [hst2_0, ite_false, ok.injEq] at hupd
          simp only [Prod.mk.injEq] at hupd
          obtain ⟨h1u, h2u, h3u, h4u⟩ := hupd
          subst st_new g_new k2 st_out
          have hst2_ne : st2.val ≠ 0 := fun h0 => hst2_0 (IScalar.eq_of_val_eq h0)
          have hgw_out : s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } := by
            rw [hgw12, hgw]
          try dsimp only
          exact ⟨⟨by omega, hm2, hst2, hF.trans hF12, hgw_out,
            fun h0 => absurd h0 hst2_ne⟩, by omega⟩
      · simp only [hst0, ite_false, ok.injEq] at hbody
        first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
        have hst1_ne : st1.val ≠ 0 := fun h0 => hst0 (IScalar.eq_of_val_eq h0)
        try dsimp only
        try dsimp only
        exact ⟨by rcases hst1 with h | h <;> rw [h] <;> decide, hst1, hm1, hF, hgw, fun h0 => absurd h0 hst1_ne⟩
    · simp only [halt, ite_false, ok.injEq] at hbody
      first | subst hbody | (have h' := ok.injEq.mp hbody; subst h')
      have ha_eq : a1.val = nn.val := by clear hgw; scalar_tac
      rw [← ha_eq]
      try dsimp only
      try dsimp only
      exact ⟨by rcases hst1 with h | h <;> rw [h] <;> decide, hst1, hm1, hF, hgw, hinv⟩
  · exact ⟨by simp, by simp, Or.inl rfl, GwPrepFrame.refl s, rfl, fun _ => ⟨rfl, fun _ h => by simp at h⟩⟩

/-- Goal 1 (`gw_collect_spec`): under `gap_obl_site`, `gw_collect` never returns status `2` (dead),
preserves `GwPrepFrame` (and hence `CinfClean`), and when `status = 0` records all reachable sites
of all `nn` pending obligations into `cell_c[0..m)` and `msk[0..k)`. -/
theorem gw_collect_spec (s : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hmd : MdistSpec)
    (hhd : 0 ≤ s.hd.val ∧ s.hd.val < 131072) (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hoi0 : ∀ a < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[a]!).val)
    (hoi1 : ∀ a < nn.val, ((s.pend.val[li.val]!).val[a]!).val.toNat < s.obs.val.length)
    (hcnt : ∀ a < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val ≤ 56)
    (hsite : ∀ a < nn.val, ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val < 131072)
    (hgap_obl : ∀ a < nn.val,
      let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
      ∃ u < o.cnt.val,
        (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
        (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val)
    {status : Std.I32} {m k : Std.Usize} {raypend : Bool} {s2 : Srch}
    (hok : u2rs.gw3.Search.gw_collect s r1 li nn = ok ((status, m, k, raypend), s2)) :
    status.val ≠ 2 ∧ (status.val = 0 ∨ status.val = 1) ∧ m.val ≤ 64 ∧
    GwPrepFrame s s2 ∧
    s2.gw = { s.gw with cell_c := s2.gw.cell_c, msk := s2.gw.msk } ∧
    (status.val = 0 → k.val = nn.val ∧
      ∀ a < nn.val,
        let o := s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!
        (∀ j, (s2.gw.msk.val[a]!).bv.getLsbD j = true → j < m.val ∧
          ∃ u < o.cnt.val, o.site.val[u]! = s2.gw.cell_c.val[j]! ∧
            (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
            (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val) ∧
        (∀ u < o.cnt.val,
          (L42.mdist s.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
          (L42.mdist (o.site.val[u]!).val.toNat s.tl.val.toNat : Int) ≤ r1.val →
          ∃ j < m.val, s2.gw.cell_c.val[j]! = o.site.val[u]! ∧
            (s2.gw.msk.val[a]!).bv.getLsbD j = true)) := by
  unfold u2rs.gw3.Search.gw_collect at hok
  obtain ⟨⟨s1, ray1⟩, hloop0, hok⟩ := bind_eq_ok hok
  obtain ⟨hF0, hgw0⟩ := gw_collect_loop0_frame s li nn hloop0
  obtain ⟨⟨s2', m', k', st'⟩, hloop1, hok⟩ := bind_eq_ok hok
  have hok' := ok.injEq.mp hok
  simp only [Prod.mk.injEq] at hok'
  rcases hok' with ⟨⟨rfl, rfl, rfl, rfl⟩, rfl⟩
  have h1 := gw_collect_loop1_spec s1 r1 li nn ray1 hmd
    (by rw [hF0.hd]; exact hhd) (by rw [hF0.tl]; exact htl)
    (by rw [hF0.pend]; exact hli) hnn
    (by rw [hF0.pend]; exact hoi0) (by rw [hF0.pend, hF0.obs]; exact hoi1)
    (by rw [hF0.pend, hF0.obs]; exact hcnt) (by rw [hF0.pend, hF0.obs]; exact hsite)
    (by rw [hF0.pend, hF0.obs, hF0.hd, hF0.tl]; exact hgap_obl) hloop1
  obtain ⟨hne2, hst, hm, hF1, hgw1, hpost⟩ := h1
  try dsimp only at *
  refine ⟨hne2, hst, hm, hF0.trans hF1, by rw [hgw1, hgw0], fun h0 => ?_⟩
  obtain ⟨hk, hall⟩ := hpost h0
  try dsimp only at *
  refine ⟨hk, fun a ha => ?_⟩
  have h := hall a ha
  rw [hF0.pend, hF0.obs, hF0.hd, hF0.tl] at h
  exact h

end U2rs.WalkTablesPrep
