import U2rs.Proofs.Tau.Node
import U2rs.Proofs.Plane.FaceStep
import U2rs.Proofs.Refine.GapOK
import U2rs.Proofs.Refine.Upd2
/-! # The ray obligation in the node invariant, and `update2` with `-tau 1` -/
set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result
open Lean42.Spec L42 L42.SP
namespace U2rs.Tau
open U2rs U2rs.Plane U2rs.Refine U2rs.Travel U2rs.Aot

local instance instInhabitedObRay : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-- a polygon with the two-sided face rule is not flat -/
theorem up_of_plane4 {w : List Nat} (hs : Survive w) (h6 : 6 ≤ w.length) (h4 : Plane4OK w) :
    ∃ t, t < w.length ∧ 0 < (vtx w t).z := by
  by_contra hc
  have flat : ∀ k, k < w.length → (vtx w k).z = 0 := by
    intro k hk
    have h1 : ¬ 0 < (vtx w k).z := fun h => hc ⟨k, hk, h⟩
    by_cases hk0 : k = 0
    · subst hk0; rw [L42.SP.vtx_zero]; rfl
    · rcases hs.2.1 k (by omega) hk with h | ⟨h, -⟩ <;> omega
  have hclosed : vtx w w.length = 0 := hs.1.2.2.1
  have hlast : L42.Face.l1 (vtx w 0) (vtx w (w.length - 1)) ≤ 1 := by
    have h1 := vtx_dist' (w := w) (a := w.length - 1) (b := w.length) (by omega) (le_refl _)
    rw [hclosed] at h1
    have e : w.length - (w.length - 1) = 1 := by omega
    rw [e] at h1
    rw [L42.SP.vtx_zero]
    unfold L42.Face.l1
    omega
  have lv : ∀ k, k ≤ w.length - 1 → crd 2 (vtx w k) = crd 2 (vtx w 0) := by
    intro k hk
    show (vtx w k).z = (vtx w 0).z
    rw [flat k (by omega), flat 0 (by omega)]
  have r := h4 2 (by omega) 0 0 (w.length - 1) (by omega) (by simp) (by simp; omega)
    (fun k _ hk => by simpa using lv k hk) (by simp only [Function.iterate_zero, id_eq]; omega)
  simp only [Function.iterate_zero, id_eq] at r
  obtain ⟨⟨k, hk, hlt⟩, -⟩ := r
  have e1 : crd 2 (vtx w k) = 0 := flat k hk
  have e2 : crd 2 (vtx w 0) = 0 := flat 0 (by omega)
  omega

/-- the ray obligation, if there is one, is below `nobs` and lies on the line y = z = 0 -/
structure RayOk (s : Srch) : Prop where
  rng : s.rayidx.val = -1 ∨ (0 ≤ s.rayidx.val ∧ s.rayidx.val < s.nobs.val)
  line : 0 ≤ s.rayidx.val → ∀ u < (s.obs.val[s.rayidx.val.toNat]!).cnt.val,
    L42.cy ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0 ∧
    L42.cz ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0
  c1 : 0 ≤ s.rayidx.val → ((s.obs.val[s.rayidx.val.toNat]!).c1.val[1]!).val = 0 ∧
    ((s.obs.val[s.rayidx.val.toNat]!).c1.val[2]!).val = 0

theorem RayOk.mono {s s' : Srch} (h : RayOk s) (e : s'.rayidx = s.rayidx) (hn : s.nobs.val ≤ s'.nobs.val)
    (ho : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!) : RayOk s' := by
  have key : 0 ≤ s.rayidx.val → s'.obs.val[s.rayidx.val.toNat]! = s.obs.val[s.rayidx.val.toNat]! := fun h0 =>
    ho _ (by rcases h.rng with h1 | h1 <;> omega)
  refine ⟨by rw [e]; rcases h.rng with h1 | h1 <;> omega, ?_, ?_⟩
  · rw [e]; intro h0; rw [key h0]; exact h.line h0
  · rw [e]; intro h0; rw [key h0]; exact h.c1 h0

theorem rayOk_added {s : Srch} {w : List Nat} {H T t nn : Nat} {p : (Bool × Std.Usize) × Srch}
    (h : Added s w H T t nn p) : RayOk p.2 := by
  have e : p.2.rayidx.val.toNat = s.nobs.val := by rw [h.rayidx]; simp
  refine ⟨Or.inr (by rw [h.rayidx, h.nobs]; omega), ?_, ?_⟩
  · intro _; rw [e]; exact h.ob.line
  · intro _; rw [e]; exact ⟨h.ob.c1y, h.ob.c1z⟩

/-- `Refine.gapOK` with a ray obligation allowed -/
theorem gapOK_ray {s : Srch} {w : List Nat} {H T : Nat} {li np : Std.Usize} {P : List (List Nat)}
    (hN : U2rs.Travel.TNode s w H T) (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hR : PendRel s.obs s.pend li.val np.val P)
    (hG : ∀ ob ∈ P, ∃ x ∈ ob, ∃ p, H ≤ p ∧ p ≤ w.length - T ∧ x = Pv w p)
    (hray : RayOk s) : U2rs.Travel.PreOK s w H T li np ∧ U2rs.Travel.MultiOK s w H T li np := by

  have ent : ∀ k, ((s.pend.val[li.val]!).val[k]!).val = pent s.pend li.val k := fun _ => rfl
  -- a site of each obligation that is a vertex of the closed gap
  have site : ∀ k < np.val, ∃ h : (pent s.pend li.val k).toNat < s.obs.val.length,
      s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]! = s.obs.val[(pent s.pend li.val k).toNat]'h ∧
      ObWF (s.obs.val[(pent s.pend li.val k).toNat]'h) ∧
      ∃ u p, u < (s.obs.val[(pent s.pend li.val k).toNat]'h).cnt.val ∧ H ≤ p ∧ p ≤ w.length - T ∧
        ((s.obs.val[(pent s.pend li.val k).toNat]'h).site.val[u]!).val = (Pv w p : Int) := by
    intro k hk
    obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hR k hk
    obtain ⟨x, hx, p, hp1, hp2, hxp⟩ := hG ob hob
    obtain ⟨u, hu, e⟩ := hs x hx
    refine ⟨hl, ?_, hwf, u, p, hu, hp1, hp2, by rw [e, hxp]⟩
    rw [List.getElem!_eq_getElem?_getD, ent, List.getElem?_eq_getElem hl]; rfl
  -- the coordinates of that site
  have coords : ∀ p ≤ w.length, ∀ q < 3, ∀ c : Int, c = (Pv w p : Int) →
      axCoord q c.toNat = crd q (vtx w p) := by
    intro p hp q hq c hc
    rw [hc, Int.toNat_natCast, hN.axCoord_Pv hp hq]
  refine ⟨⟨hli, hnp, fun k hk => (hR k hk).1, fun k hk => (hR k hk).2.1, ?_, ?_⟩, ?_⟩
  · intro k hk h1 q hq
    obtain ⟨hl, e, hwf, u, p, hu, hp1, hp2, hsite⟩ := site k hk
    rw [e] at h1 ⊢
    have hu0 : u = 0 := by omega
    subst hu0
    refine ⟨p, hp1, hp2, ?_⟩
    have c := coords p (by omega) q hq _ hsite
    obtain ⟨c0, c1, c2⟩ := hwf.mask.2
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · rw [c0]; exact c.symm
    · rw [c1]; exact c.symm
    · rw [c2]; exact c.symm
  · intro k hk _ heq q hq hq0
    obtain ⟨hl, e, hwf, u, p, hu, hp1, hp2, hsite⟩ := site k hk
    have h0 := (hR k hk).1
    have hr0 : 0 ≤ s.rayidx.val := by rw [← heq, ent]; exact h0
    have eidx : ((s.pend.val[li.val]!).val[k]!).val.toNat = s.rayidx.val.toNat := by rw [heq]
    have eob : s.obs.val[s.rayidx.val.toNat]! = s.obs.val[(pent s.pend li.val k).toNat]'hl := by
      rw [← eidx]; exact e
    have line := hray.line hr0 u (by rw [eob]; exact hu)
    have c1 := hray.c1 hr0
    rw [eob, hsite, Int.toNat_natCast] at line
    rw [eidx, eob]
    rw [eob] at c1
    refine ⟨p, hp1, hp2, ?_⟩
    have c := coords p (by omega) q hq _ rfl
    rw [Int.toNat_natCast] at c
    rcases (show q = 1 ∨ q = 2 by omega) with rfl | rfl
    · rw [c1.1, ← c]; exact line.1
    · rw [c1.2, ← c]; exact line.2
  · intro k hk _
    obtain ⟨hl, e, hwf, u, p, hu, hp1, hp2, hsite⟩ := site k hk
    rw [e]
    refine ⟨p, hp1, hp2, fun q hq => ?_⟩
    have c := coords p (by omega) q hq _ hsite
    obtain ⟨b0, b1, b2⟩ := hwf.mask.1 u hu
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · rw [← c]; exact b0
    · rw [← c]; exact b1
    · rw [← c]; exact b2


/-! ## `update2` with `-tau 1` -/

/-- the plane hypotheses read none of the tables `update2` and `upd_tau` write besides those of the z planes -/
theorem zrHyp_frame {s s' : Srch} {w : List Nat} {H T : Nat} (h : ZrHyp s w H T)
    (e : s' = { s with obs := s'.obs, nobs := s'.nobs, pend := s'.pend, gw := s'.gw, tst := s'.tst, tk := s'.tk,
                       st := s'.st, rayidx := s'.rayidx }) : ZrHyp s' w H T := by
  obtain ⟨up, ⟨a, b, c, d, ⟨lo, hi⟩, f⟩, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hcd⟩⟩ := h
  generalize s'.obs = x1 at e
  generalize s'.nobs = x2 at e
  generalize s'.pend = x3 at e
  generalize s'.gw = x4 at e
  generalize s'.tst = x5 at e
  generalize s'.tk = x6 at e
  generalize s'.st = x7 at e
  generalize s'.rayidx = x8 at e
  subst e
  exact ⟨up, ⟨a, b, c, d, ⟨lo, hi⟩, f⟩, ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, hcd⟩⟩

/-- `Update2Frame` is kept when the tau fields of both states are taken from the same state -/
theorem tauPut_frame {s x : Srch} {t : Nat} (y : Srch) (h : Update2Frame s x t) :
    Update2Frame (tauPut s y) (tauPut x y) t :=
  { c := h.c, allowed := h.allowed, occ := h.occ, cinf := h.cinf, cobl := h.cobl, pb := h.pb, lb := h.lb
    nh := h.nh, nt := h.nt, cnt := h.cnt, fa := h.fa, la := h.la, hd := h.hd, tl := h.tl
    cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := h.nlo, nhi := rfl
    obs_len := h.obs_len, obs_old := h.obs_old, nobs_ge := h.nobs_ge, pend_len := h.pend_len
    pend_old := h.pend_old, npend_old := h.npend_old }

/-- the obligations below `nobs` of the old state, in `[·]!` form -/
theorem obs_old_bang {s s' : Srch} {t : Nat} (h : Update2Frame s s' t) (hn : s.nobs.val ≤ s.obs.val.length) :
    ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]! := by
  intro q hq
  have h2 : q < s.obs.val.length := by omega
  have h1 : q < s'.obs.val.length := by rw [h.obs_len]; exact h2
  rw [U2rs.gb _ _ h1, U2rs.gb _ _ h2]
  exact h.obs_old q h1 h2 hq

/-- rows of `pend` with the same entries are equal -/
theorem row_eq_of_pent {p p' : alloc.vec.Vec (Std.Array Std.I32 224#usize)} {j : Nat}
    (hl : p'.val.length = p.val.length) (h : ∀ k, pent p' j k = pent p j k) : p'.val[j]! = p.val[j]! := by
  by_cases hj : j < p.val.length
  · apply Std.Array.ext
    have l1 : (p'.val[j]!).val.length = 224 := by simp
    have l2 : (p.val[j]!).val.length = 224 := by simp
    refine List.ext_getElem (by rw [l1, l2]) (fun k k1 k2 => ?_)
    refine IScalar.eq_of_val_eq ?_
    rw [← U2rs.gb _ _ k1, ← U2rs.gb _ _ k2]
    exact h k
  · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega),
      List.getElem?_eq_none (by omega)]

/-- `Refine.upd2Rest` with `-tau 1`: the frame is relative to `tauPut s s5` -/
theorem upd2Rest_tau (s self2 : Srch) (side li e : Std.I32) (t nn2 : Std.Usize) (r1 : Std.I32) (w : List Nat) (H T : Nat)
    (P2 : List (List Nat)) (hI2 : Inv self2) (hFr2 : Update2Frame s self2 t.val)
    (hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw })
    (hPR2 : PendRel self2.obs self2.pend t.val nn2.val P2)
    (hLt2 : PendLtNobs self2.pend t.val nn2.val self2.nobs.val)
    (hobl : self2.obs.val.length = 224) (ht : t.val < self2.pend.val.length) (hnn2 : nn2.val ≤ 224)
    (hT : TauNode s w H T) (hs : Survive w) (hτ : TauOK w) (hlen : w.length ≤ 50) (htHT : t.val = H + T)
    (hr1 : r1.val = (w.length - H - T : Int)) (hzr : s.c.tauz = true → s.c.stair = true → ZrHyp s w H T) (hray : RayOk s)
    (hcw : s.c.crank = true → U2rs.Face.FaceWord w)
    (hlw : s.c.lib = true → U2rs.Lib.LibWord w ∧ U2rs.Lib.LibNode s w H T)
    (hstep : (side.val = 0 ∧ li.val = (H : Int) - 1 ∧ 1 ≤ H) ∨ (side.val = 1 ∧ li.val = -(T : Int) ∧ 1 ≤ T))
    (hli : -60 ≤ li.val ∧ li.val ≤ 60) (he : e = s.lb.val[(60 + li.val).toNat]!) :
    PSpec (do
      let ((ok3, nn3), self3) ← u2rs.search.Search.upd_crank self2 side li t nn2 e
      if ok3
      then
        let ((ok4, nn4), self4) ← u2rs.search.Search.upd_tau self3 t r1 nn3
        if ok4
        then
          upd2Tail self4 side li t nn4 r1
        else ok (false, self4)
      else ok (false, self3))
    (fun r => ∃ (s5 : Srch) (nn5 : Std.Usize) (Q : List (List Nat)), upd2Tail0 s5 t nn5 r1 = ok r ∧ Inv s5 ∧
      Update2Frame (tauPut s s5) s5 t.val ∧ PendRel s5.obs s5.pend t.val nn5.val (P2 ++ Q) ∧
      PendLtNobs s5.pend t.val nn5.val s5.nobs.val ∧ nn5.val ≤ 224 ∧
      s5 = { tauPut self2 s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend } ∧
      RayOk s5 ∧ (s.c.tauz = true → s.c.stair = true → ZrHyp s5 w H T) ∧
      (¬ (s.c.tauz = true ∧ s.c.stair = true) → s5.zr4 = s.zr4 ∧ s5.nhi = s.nhi ∧ s5.cdef = s.cdef) ∧
      ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x) := by
  have hg := hT.gap
  have ht1 : 1 ≤ t.val := by rcases hstep with ⟨-, -, h⟩ | ⟨-, -, h⟩ <;> omega
  have e2obs := hself2
  -- `-crank`
  have crank : PSpec (u2rs.search.Search.upd_crank self2 side li t nn2 e) (fun p => p.1.1 = true ∧
      ∃ Qc, Inv p.2 ∧ Update2Frame s p.2 t.val ∧ PendRel p.2.obs p.2.pend t.val p.1.2.val (P2 ++ Qc) ∧
        PendLtNobs p.2.pend t.val p.1.2.val p.2.nobs.val ∧ p.1.2.val ≤ 224 ∧ p.2.obs.val.length = 224 ∧
        t.val < p.2.pend.val.length ∧ p.2 = { self2 with obs := p.2.obs, nobs := p.2.nobs, pend := p.2.pend } ∧
        ∀ ob ∈ Qc, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x) := by
    by_cases hc : s.c.crank = true
    swap
    · refine PSpec.of_spec (WP.spec_mono (upd_crank_off self2 side li t nn2 e (by rw [hFr2.c]; simpa using hc)) ?_)
      rintro _ rfl
      exact ⟨rfl, [], hI2, hFr2, by simpa using hPR2, hLt2, hnn2, hobl, ht, rfl, by simp⟩
    have hw := hcw hc
    have hL := hT.toFaceNode
    have hL2 : U2rs.Face.FaceNode self2 w H T :=
      ⟨by rw [hFr2.c]; exact hL.hn, by rw [hFr2.nh]; exact hL.hH, by rw [hFr2.nt]; exact hL.hT, hL.gap,
        by rw [hFr2.lb]; exact hL.letters, by rw [hFr2.pb]; exact hL.pos, by rw [hFr2.occ]; exact hL.occ_len,
        by rw [hFr2.allowed]; exact hL.allowed_len, by rw [hFr2.occ]; exact hL.occR,
        by rw [hFr2.allowed]; exact hL.alw⟩
    refine (U2rs.Face.upd_crank_spec hw hL2 side li e t nn2 hstep (by rw [hFr2.lb]; exact he) ht (by omega)).mono ?_
    rintro ⟨⟨ok3, nn3⟩, self3⟩ ⟨hok, hA, -, hm⟩
    dsimp only at hok hA hm ⊢
    have hn := hA.nobs
    have hAle := hA.le
    have hnew : ∀ k, nn2.val ≤ k → k < nn3.val → 0 ≤ pent self3.pend t.val k ∧
        pent self3.pend t.val k < self3.nobs.val ∧ (pent self3.pend t.val k).toNat < self3.obs.val.length ∧
        U2rs.Lib.NewOb w H T (self3.obs.val[(pent self3.pend t.val k).toNat]!) := by
      intro k h1 h2
      obtain ⟨e1, e2⟩ := hA.new k h1 h2
      have e3 : (pent self3.pend t.val k).toNat = self2.nobs.val + (k - nn2.val) := by rw [e1]; omega
      rw [e3]
      have hrng : self2.nobs.val + (k - nn2.val) < self3.obs.val.length := by
        by_contra hc'
        have h1' := e2.1.1
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)] at h1'
        exact absurd h1' (by decide)
      exact ⟨by rw [e1]; omega, by rw [e1]; omega, hrng, e2⟩
    have hnobs3 : self3.nobs.val ≤ 224 := by
      by_cases h : nn2.val < nn3.val
      · obtain ⟨-, h2, h3, -⟩ := hnew (nn3.val - 1) (by omega) (by omega)
        have e1 := (hA.new (nn3.val - 1) (by omega) (by omega)).1
        rw [e1] at h3
        have := hA.obs_len
        simp at h3
        omega
      · have := hI2.nobs_rng
        omega
    obtain ⟨Q, q1, q2, q3⟩ := pendRel_gap (s' := self3) (w := w) (H := H) (T := T) (nn' := nn3.val)
      hPR2 hLt2 hA.obs_len (by omega) hA.row_old hA.obs_old hnew
    have hFr3 : Update2Frame self2 self3 t.val :=
      frame_of hA.frame hA.obs_len hA.pend_len (by omega) hA.obs_old hA.pend_other
    have hI3 : Inv self3 := by
      have hf := hA.frame
      generalize self3.obs = o at hf
      generalize self3.pend = q at hf
      generalize hn3 : self3.nobs = n at hf
      rw [hf]
      exact
        { occ_len := hI2.occ_len, cinf_len := hI2.cinf_len, allowed_len := hI2.allowed_len
          n_rng := hI2.n_rng, nh_rng := hI2.nh_rng, nt_rng := hI2.nt_rng, nht_rng := hI2.nht_rng
          cnt_rng := hI2.cnt_rng, pos_ok := hI2.pos_ok, pos_dist := hI2.pos_dist
          nobs_rng := by show n.val ≤ 224; rw [← hn3]; exact hnobs3 }
    exact ⟨hok, Q, hI3, hFr2.trans hFr3, q1, q2, by omega, by rw [hA.obs_len]; exact hobl,
      by rw [hA.pend_len]; exact ht, hA.frame, q3⟩
  refine PSpec.bind (fun x hx => ?_)
  have h3 := crank x hx
  obtain ⟨⟨ok3, nn3⟩, self3⟩ := x
  obtain ⟨hok3, Qc, hI3, hFr3, hPR3, hLt3, hnn3, hobl3, ht3, hf3, hQc⟩ := h3
  dsimp only at hok3 hI3 hFr3 hPR3 hLt3 hnn3 hobl3 ht3 hf3
  subst hok3
  simp only [Std.uncurry_apply_pair, ite_true]
  -- `-tau`
  have e3 : self3 = { s with obs := self3.obs, nobs := self3.nobs, pend := self3.pend, gw := self3.gw } := by
    have a := hf3
    have b := hself2
    generalize self3.obs = y1 at a ⊢
    generalize self3.nobs = y2 at a ⊢
    generalize self3.pend = y3 at a ⊢
    generalize self2.obs = x1 at a b
    generalize self2.nobs = x2 at a b
    generalize self2.pend = x3 at a b
    generalize self2.gw = x4 at a b
    subst a b
    rfl
  have hT3 : TauNode self3 w H T :=
    { hn := by rw [hFr3.c]; exact hT.hn
      hH := by rw [hFr3.nh]; exact hT.hH
      hT := by rw [hFr3.nt]; exact hT.hT
      gap := hT.gap
      letters := by rw [hFr3.lb]; exact hT.letters
      pos := by rw [hFr3.pb]; exact hT.pos
      occ_len := by rw [hFr3.occ]; exact hT.occ_len
      allowed_len := by rw [hFr3.allowed]; exact hT.allowed_len
      occR := by rw [hFr3.occ]; exact hT.occR
      alw := by rw [hFr3.allowed]; exact hT.alw
      hd := by rw [hFr3.hd]; exact hT.hd
      tl := by rw [hFr3.tl]; exact hT.tl }
  have hzr3 : s.c.tauz = true → s.c.stair = true → ZrHyp self3 w H T := by
    intro a b
    refine zrHyp_frame (hzr a b) ?_
    have q := e3
    generalize self3.obs = y1 at q ⊢
    generalize self3.nobs = y2 at q ⊢
    generalize self3.pend = y3 at q ⊢
    generalize self3.gw = y4 at q ⊢
    subst q
    rfl
  have hnobs3' : self3.nobs.val ≤ self3.obs.val.length := by rw [hobl3]; exact hI3.nobs_rng
  have hray3 : RayOk self3 :=
    hray.mono hFr3.rayidx hFr3.nobs_ge (obs_old_bang hFr3 (by
      have := hFr3.nobs_ge
      have := hFr3.obs_len
      omega))
  refine PSpec.bind (fun y hy => ?_)
  have h4 := upd_tau_pspec self3 w H T t r1 nn3 hT3 hs hτ hlen htHT ht1 hr1 hnn3 hobl3 hI3.nobs_rng ht3
    (fun a b => hzr3 (by rw [← hFr3.c]; exact a) (by rw [← hFr3.c]; exact b)) y hy
  obtain ⟨⟨ok4, nn4⟩, self4⟩ := y
  obtain ⟨hok4, hP, hnn4, hnobs4⟩ := h4
  dsimp only at hok4 hnn4 hnobs4
  subst hok4
  simp only [Std.uncurry_apply_pair, ite_true]
  have hfr4 : self4 = { tauPut self3 self4 with obs := self4.obs, pend := self4.pend, nobs := self4.nobs } := hP.frame
  -- the two cases of the tau stage
  have tau : ∃ Qt, Update2Frame (tauPut self3 self4) self4 t.val ∧
      PendRel self4.obs self4.pend t.val nn4.val (P2 ++ Qc ++ Qt) ∧
      PendLtNobs self4.pend t.val nn4.val self4.nobs.val ∧ RayOk self4 ∧
      (s.c.tauz = true → s.c.stair = true → ZrHyp self4 w H T) ∧
      (¬ (s.c.tauz = true ∧ s.c.stair = true) → self4.zr4 = s.zr4 ∧ self4.nhi = s.nhi ∧ self4.cdef = s.cdef) ∧
      ∀ ob ∈ Qt, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x := by
    rcases hP.cases with hq | hA
    · have hsame : self4 = { self3 with tst := self4.tst, tk := self4.tk, st := self4.st } := hq.same
      have hc : nn4 = nn3 := hq.count
      have o1 : self4.obs = self3.obs := by rw [hsame]
      have o2 : self4.pend = self3.pend := by rw [hsame]
      have o3 : self4.nobs = self3.nobs := by rw [hsame]
      have o4 : self4.rayidx = self3.rayidx := by rw [hsame]
      have o5 : self4.zr4 = self3.zr4 := by rw [hsame]
      have o6 : self4.nhi = self3.nhi := by rw [hsame]
      have o7 : self4.cdef = self3.cdef := by rw [hsame]
      refine ⟨[], ?_, ?_, ?_, ?_, ?_, ?_, by simp⟩
      · exact frame_of hfr4 (by show self4.obs.val.length = self3.obs.val.length; rw [o1])
          (by show self4.pend.val.length = self3.pend.val.length; rw [o2])
          (by show self3.nobs.val ≤ self4.nobs.val; rw [o3])
          (fun q _ => by show self4.obs.val[q]! = self3.obs.val[q]!; rw [o1])
          (fun j _ => by show self4.pend.val[j]! = self3.pend.val[j]!; rw [o2])
      · rw [o1, o2, hc, List.append_nil]; exact hPR3
      · rw [o2, o3, hc]; exact hLt3
      · exact hray3.mono o4 (by rw [o3]) (fun q _ => by rw [o1])
      · intro a b
        refine zrHyp_frame (hzr3 a b) ?_
        have q := hsame
        generalize self4.tst = y1 at q ⊢
        generalize self4.tk = y2 at q ⊢
        generalize self4.st = y3 at q ⊢
        subst q
        rfl
      · intro _
        exact ⟨o5.trans hFr3.zr4, o6.trans hFr3.nhi, o7.trans hFr3.cdef⟩
    · have hcount : nn4.val = nn3.val + 1 := hA.count
      have hn4 : self4.nobs.val = self3.nobs.val + 1 := hA.nobs
      have holen : self4.obs.val.length = self3.obs.val.length := hA.obs_len
      have hplen : self4.pend.val.length = self3.pend.val.length := hA.pend_len
      have hent : pent self4.pend t.val nn3.val = (self3.nobs.val : Int) := hA.entry
      have hoth : ∀ q < self3.nobs.val, self4.obs.val[q]! = self3.obs.val[q]! := fun q hq => hA.other q (by omega)
      have hlt : self3.nobs.val < self4.obs.val.length := by omega
      obtain ⟨Q, q1, q2, q3⟩ := pendRel_gap (s := self3) (s' := self4) (w := w) (H := H) (T := T) (nn' := nn4.val)
        hPR3 hLt3 holen (by omega) (fun k hk => hA.keep t.val k (Or.inr (by omega))) hoth (fun k k1 k2 => by
          have ek : k = nn3.val := by omega
          subst ek
          have en : (pent self4.pend t.val nn3.val).toNat = self3.nobs.val := by rw [hent]; simp
          rw [en]
          exact ⟨by rw [hent]; omega, by rw [hent]; omega, hlt, hA.ob.new⟩)
      refine ⟨Q, ?_, q1, q2, rayOk_added hA, ?_, ?_, q3⟩
      · exact frame_of hfr4 holen hplen (by show self3.nobs.val ≤ self4.nobs.val; omega) hoth
          (fun j hj => row_eq_of_pent hplen (fun k => hA.keep j k (Or.inl hj)))
      · intro a b
        exact (hA.zr (by rw [hFr3.c]; exact a) (by rw [hFr3.c]; exact b)).2
      · intro h
        obtain ⟨a, b, c⟩ := hA.nozr (by rw [hFr3.c]; exact h)
        exact ⟨a.trans hFr3.zr4, b.trans hFr3.nhi, c.trans hFr3.cdef⟩
  obtain ⟨Qt, hFr4', hPR4, hLt4, hray4, hzr4, hno4, hQt⟩ := tau
  have hFr4 : Update2Frame (tauPut s self4) self4 t.val := (tauPut_frame self4 hFr3).trans hFr4'
  have c4 : self4.c = s.c := hFr4.c
  have ht4 : t.val < self4.pend.val.length := by rw [hFr4'.pend_len]; exact ht3
  have hobl4 : self4.obs.val.length = 224 := by rw [hFr4'.obs_len]; exact hobl3
  have hI4 : Inv self4 := by
    have hf := hfr4
    unfold tauPut at hf
    generalize self4.obs = o at hf
    generalize self4.pend = q at hf
    generalize hn : self4.nobs = n at hf
    generalize self4.tst = x1 at hf
    generalize self4.tk = x2 at hf
    generalize self4.st = x3 at hf
    generalize self4.rayidx = x4 at hf
    generalize self4.zr4 = x5 at hf
    generalize self4.nhi = x6 at hf
    generalize self4.cdef = x7 at hf
    rw [hf]
    exact
      { occ_len := hI3.occ_len, cinf_len := hI3.cinf_len, allowed_len := hI3.allowed_len
        n_rng := hI3.n_rng, nh_rng := hI3.nh_rng, nt_rng := hI3.nt_rng, nht_rng := hI3.nht_rng
        cnt_rng := hI3.cnt_rng, pos_ok := hI3.pos_ok, pos_dist := hI3.pos_dist
        nobs_rng := by show n.val ≤ 224; rw [← hn]; exact hnobs4 }
  unfold upd2Tail
  -- `-lib`
  have lib : PSpec (u2rs.search.Search.upd_lib self4 side li t nn4) (fun p => p.1.1 = true ∧
      ∃ Ql, Inv p.2 ∧ Update2Frame (tauPut s self4) p.2 t.val ∧
        PendRel p.2.obs p.2.pend t.val p.1.2.val (P2 ++ Qc ++ Qt ++ Ql) ∧
        PendLtNobs p.2.pend t.val p.1.2.val p.2.nobs.val ∧ p.1.2.val ≤ 224 ∧
        p.2 = { self4 with obs := p.2.obs, nobs := p.2.nobs, pend := p.2.pend } ∧ RayOk p.2 ∧
        ∀ ob ∈ Ql, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x) := by
    by_cases hc : s.c.lib = true
    swap
    · refine PSpec.of_spec ?_
      rw [upd_lib_off self4 side li t nn4 (by rw [c4]; simpa using hc), WP.spec_ok]
      exact ⟨rfl, [], hI4, hFr4, by simpa using hPR4, hLt4, hnn4, rfl, hray4, by simp⟩
    obtain ⟨hw, hL⟩ := hlw hc
    have hL4 : U2rs.Lib.LibNode self4 w H T :=
      ⟨by rw [c4]; exact hL.hn, by rw [hFr4.nh]; exact hL.hH, by rw [hFr4.nt]; exact hL.hT, hL.gap,
        by rw [hFr4.lb]; exact hL.letters, by rw [hFr4.pb]; exact hL.pos, by rw [hFr4.occ]; exact hL.occ_len,
        by rw [hFr4.allowed]; exact hL.allowed_len, by rw [hFr4.occ]; exact hL.occR,
        by rw [hFr4.allowed]; exact hL.alw⟩
    refine PSpec.of_spec (WP.spec_mono (U2rs.Lib.upd_lib_spec hw hL4 side li hli t nn4 ht4 (by omega)
      hI4.nobs_rng hnn4) ?_)
    rintro ⟨⟨ok5, nn5⟩, self5⟩ ⟨hok, hA⟩
    dsimp only at hok hA ⊢
    have h1 := hA.nobs_le
    have h2 := hA.nn_le
    have h3' := hI4.nobs_rng
    obtain ⟨Q, q1, q2, q3⟩ := pendRel_gap (s' := self5) (w := w) (H := H) (T := T) (nn' := nn5.val)
      hPR4 hLt4 hA.obs_len h1.1 hA.row_old hA.obs_old (fun k hk1 hk2 => by
        obtain ⟨c1, c2, c3, c4⟩ := hA.new k hk1 hk2
        exact ⟨by omega, c2, c3, c4⟩)
    have hFr5 : Update2Frame self4 self5 t.val :=
      frame_of hA.frame hA.obs_len hA.pend_len h1.1 hA.obs_old hA.row_other
    have hI5 : Inv self5 := by
      have hf := hA.frame
      generalize self5.obs = o at hf
      generalize self5.pend = q at hf
      have hn5 : self5.nobs.val ≤ 224 := by omega
      generalize hn3 : self5.nobs = n at hf hn5
      rw [hf]
      exact
        { occ_len := hI4.occ_len, cinf_len := hI4.cinf_len, allowed_len := hI4.allowed_len
          n_rng := hI4.n_rng, nh_rng := hI4.nh_rng, nt_rng := hI4.nt_rng, nht_rng := hI4.nht_rng
          cnt_rng := hI4.cnt_rng, pos_ok := hI4.pos_ok, pos_dist := hI4.pos_dist
          nobs_rng := hn5 }
    exact ⟨hok, Q, hI5, hFr4.trans hFr5, q1, q2, by omega, hA.frame,
      hray4.mono hFr5.rayidx hFr5.nobs_ge hA.obs_old, q3⟩
  refine PSpec.bind (fun z hz => ?_)
  have h5 := lib z hz
  obtain ⟨⟨ok5, nn5⟩, self5⟩ := z
  obtain ⟨hok5, Ql, hI5, hFr5, hPR5, hLt5, hnn5, hf5, hray5, hQl⟩ := h5
  dsimp only at hok5 hI5 hFr5 hPR5 hLt5 hnn5 hf5 hray5
  subst hok5
  simp only [Std.uncurry_apply_pair, ite_true]
  intro r hr
  -- the fields of `self5` that the tau stage wrote are those of `self4`
  have w1 : self5.tst = self4.tst := by rw [hf5]
  have w2 : self5.tk = self4.tk := by rw [hf5]
  have w3 : self5.st = self4.st := by rw [hf5]
  have w4 : self5.rayidx = self4.rayidx := by rw [hf5]
  have w5 : self5.zr4 = self4.zr4 := by rw [hf5]
  have w6 : self5.nhi = self4.nhi := by rw [hf5]
  have w7 : self5.cdef = self4.cdef := by rw [hf5]
  have eput : ∀ x : Srch, tauPut x self5 = tauPut x self4 := by
    intro x; unfold tauPut; rw [w1, w2, w3, w4, w5, w6, w7]
  refine ⟨self5, nn5, Qc ++ Qt ++ Ql, hr, hI5, by rw [eput]; exact hFr5,
    by simpa only [List.append_assoc] using hPR5, hLt5, hnn5, ?_, hray5, ?_, ?_, ?_⟩
  · rw [eput]
    have a := hf3
    have b := hfr4
    have c := hf5
    unfold tauPut at b ⊢
    generalize self5.obs = z1 at c ⊢
    generalize self5.nobs = z2 at c ⊢
    generalize self5.pend = z3 at c ⊢
    generalize self4.tst = x1 at b ⊢
    generalize self4.tk = x2 at b ⊢
    generalize self4.st = x3 at b ⊢
    generalize self4.rayidx = x4 at b ⊢
    generalize self4.zr4 = x5 at b ⊢
    generalize self4.nhi = x6 at b ⊢
    generalize self4.cdef = x7 at b ⊢
    generalize self4.obs = y1 at b
    generalize self4.nobs = y2 at b
    generalize self4.pend = y3 at b
    generalize self3.obs = u1 at a b
    generalize self3.nobs = u2 at a b
    generalize self3.pend = u3 at a b
    subst c b a
    rfl
  · intro a b
    refine zrHyp_frame (hzr4 a b) ?_
    have q := hf5
    generalize self5.obs = z1 at q ⊢
    generalize self5.nobs = z2 at q ⊢
    generalize self5.pend = z3 at q ⊢
    subst q
    rfl
  · intro h
    obtain ⟨a, b, c⟩ := hno4 h
    exact ⟨w5.trans a, w6.trans b, w7.trans c⟩
  · intro ob hob
    rcases List.mem_append.1 hob with h | h
    · rcases List.mem_append.1 h with h | h
      · exact hQc ob h
      · exact hQt ob h
    · exact hQl ob h


/-- the ray obligation is a new obligation in the sense of `pendRel_gap` -/
example {w H T ob} (h : RayOb w H T ob) : U2rs.Lib.NewOb w H T ob := h.new

end U2rs.Tau
