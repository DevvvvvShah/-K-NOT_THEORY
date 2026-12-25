import U2rs.Proofs.Plane.Undo
import U2rs.Proofs.Plane.FaceStep
import U2rs.Proofs.Plane.StairSound
import U2rs.Proofs.Travel.Ax1d
import U2rs.Proofs.Refine.Rel2
import U2rs.Proofs.Face.FaceCheck
/-! # The plane bookkeeping is true of the representative word

`PlaneAt w s H T` is what the node invariant of the search says of the plane fields, with `-prime` on or off.
It holds at the root (`planeInv_root`) and is kept by the face test (`planeAt_face`) and by every step of `w`
(`planeAt_step`, which also says that `step_prime_in` does not cut). -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## The chain of the word -/

theorem chainOf_head {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (h : H + T + 2 ≤ w.length) :
    chainOf w a (H + 1) T = chainOf w a H T ++ [crd a (vtx w (H + 1))] := by
  unfold chainOf
  rw [show H + 1 + T + 1 = (H + T + 1) + 1 by omega, List.range_succ, List.map_append, List.map_singleton]
  unfold Gw
  rw [show w.length - T + (H + T + 1) = (H + 1) + w.length by omega, Nat.add_mod_right,
    Nat.mod_eq_of_lt (by omega)]

theorem chainOf_tail {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (h : H + T + 2 ≤ w.length) :
    chainOf w a H (T + 1) = crd a (vtx w (w.length - T - 1)) :: chainOf w a H T := by
  unfold chainOf
  rw [show H + (T + 1) + 1 = (H + T + 1) + 1 by omega, List.range_succ_eq_map, List.map_cons, List.map_map]
  congr 1
  · unfold Gw
    rw [show w.length - (T + 1) + 0 = w.length - T - 1 by omega, Nat.mod_eq_of_lt (by omega)]
  · apply List.map_congr_left
    intro i _
    show Gw w a (w.length - (T + 1) + (i + 1)) = _
    rw [show w.length - (T + 1) + (i + 1) = w.length - T + i by omega]

/-! ## The vertices that the state shows -/

theorem pb_val {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (hS : Survive w)
    (hR : Rel s occ st N) (hG : Good w occ st) {k : Int} (h1 : -(st.T : Int) ≤ k) (h2 : k ≤ st.H) :
    (s.pb.val[(60 + k).toNat]!).val = (Pv w (((w.length : Int) + k).toNat % w.length) : Int) := by
  have hgap := hG.gap
  obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
  · rw [show (60 + (n : Int)).toNat = 60 + n by omega, hR.hp n (by omega),
      show (((w.length : Int) + n).toNat) = n + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega), hG.hp]
    unfold hpW
    rw [List.getElem!_eq_getElem?_getD, gmr, if_pos (by omega)]
    simp only [Option.getD_some]
    rw [show st.H + 1 - 1 - (st.H - n) = n by omega]
  · by_cases h0 : n = 0
    · subst h0
      rw [show (60 + -((0 : Nat) : Int)).toNat = 60 - 0 by omega, hR.tp 0 (by omega),
        show (((w.length : Int) + -((0 : Nat) : Int)).toNat) = w.length by omega, Nat.mod_self, hG.tp]
      unfold tpW
      rw [List.getElem!_eq_getElem?_getD, gm, if_pos (by omega)]
      simp only [Option.getD_some]
      rw [show w.length - st.T + (st.T - 0) = w.length by omega]
      rw [show Pv w w.length = Pv w 0 by unfold Pv; rw [SP.vtx_zero, hS.1.2.2.1]]
    · rw [show (60 + -(n : Int)).toNat = 60 - n by omega, hR.tp n (by omega),
        show (((w.length : Int) + -(n : Int)).toNat) = w.length - n by omega,
        Nat.mod_eq_of_lt (by omega), hG.tp]
      unfold tpW
      rw [List.getElem!_eq_getElem?_getD, gm, if_pos (by omega)]
      simp only [Option.getD_some]
      rw [show w.length - st.T + (st.T - n) = w.length - n by omega]

/-- a vertex of w: its cell and its coordinates -/
theorem vtx_cell {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {m : Nat} (hm : m ≤ w.length) :
    4096 ≤ Pv w m ∧ Pv w m < 131072 ∧ ∀ a, a < 3 →
      axC a (Pv w m) = crd a (vtx w m) ∧ -(maxCoord% : Int) ≤ crd a (vtx w m) ∧ crd a (vtx w m) ≤ maxCoord% := by
  have h := vtx_VB hS hN hm
  unfold VB at h
  refine ⟨?_, ?_, fun a ha => ⟨axC_pk hS hN ha hm, ?_⟩⟩
  · unfold Pv pk; omega
  · unfold Pv pk; omega
  · have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
    rcases ha' with rfl | rfl | rfl <;> simp only [crd, ↓reduceIte, Nat.one_ne_zero, OfNat.ofNat_ne_zero,
      OfNat.ofNat_ne_one] <;> omega

theorem posN_eq {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat}
    (hS : Survive w) (hR : Rel s occ st N) (hG : Good w occ st) {k : Int} (h1 : -(st.T : Int) ≤ k) (h2 : k ≤ st.H) :
    posN s k = Pv w (((w.length : Int) + k).toNat % w.length) := by
  unfold posN
  rw [pb_val hS hR hG h1 h2, Int.toNat_natCast]

theorem shows_of_rel {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (hS : Survive w)
    (hN : w.length ≤ maxN%) (hR : Rel s occ st N) (hG : Good w occ st) : Shows s w st.H st.T := by
  have hgap := hG.gap
  refine ⟨hR.hH, hR.hT, fun k h1 h2 a ha => ?_⟩
  rw [posN_eq hS hR hG h1 h2]
  exact ((vtx_cell hS hN (Nat.le_of_lt (Nat.mod_lt _ (by omega)))).2.2 a ha).1

theorem faceRng_of_rel {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (hS : Survive w)
    (hN : w.length ≤ maxN%) (hR : Rel s occ st N) (hG : Good w occ st) {kn dir : Int}
    (hd : (dir = 1 ∧ kn = s.nh.val) ∨ (dir = -1 ∧ kn = -s.nt.val)) : FaceRng s kn dir := by
  have hgap := hG.gap
  have nh := hR.hH
  have nt := hR.hT
  have cell : ∀ k : Int, Pv w (((w.length : Int) + k).toNat % w.length) < 131072 ∧ ∀ a, a < 3 →
      -(maxCoord% : Int) ≤ axC a (Pv w (((w.length : Int) + k).toNat % w.length)) ∧
      axC a (Pv w (((w.length : Int) + k).toNat % w.length)) ≤ maxCoord% := by
    intro k
    have h := vtx_cell hS (by omega) (Nat.le_of_lt (Nat.mod_lt (((w.length : Int) + k).toNat) (by omega : 0 < w.length)))
    refine ⟨h.2.1, fun a ha => ?_⟩
    have := h.2.2 a ha
    omega
  refine ⟨by omega, by omega, by omega, fun k h1 h2 => ?_, fun a ha => ?_, hd⟩
  · rw [pb_val hS hR hG (by omega) (by omega)]
    have := (cell k).1
    omega
  · have hk : -(st.T : Int) ≤ kn ∧ kn ≤ st.H := by rcases hd with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
    rw [posN_eq hS hR hG hk.1 hk.2]
    have := (cell kn).2 a ha
    omega

/-! ## The invariant -/

/-- the word hypotheses of the plane rules -/
structure PrimeWord (w : List Nat) : Prop where
  surv : Survive w
  plane : PlaneOK w
  outer : OuterRulesP w
  plane4 : Plane4OK w

/-- the plane bookkeeping of `s` is true of the node `(H, T)` of `w` -/
structure PlaneInv (w : List Nat) (s : Srch) (H T : Nat) : Prop where
  book : Book s (chainS s) (H + T)
  stairB : StairB s (H + T)
  stairW : StairW s w H T
  rep : Rep s w

/-- `Book` reads only these fields -/
theorem book_frame {s s' : Srch} {L L' : Nat → List Int} {n : Nat} (h : Book s L n) (hL : ∀ a, L' a = L a)
    (e1 : s'.c.stair = s.c.stair) (e2 : s'.zr4 = s.zr4) (e3 : s'.crs = s.crs) (e4 : s'.cmn = s.cmn)
    (e5 : s'.cmx = s.cmx) (e6 : s'.cdef = s.cdef) (e7 : s'.nlo = s.nlo) (e8 : s'.nhi = s.nhi)
    (e9 : s'.badl = s.badl) : Book s' L' n := by
  obtain rfl : L' = L := funext hL
  have o : ∀ a, owedS s' a = owedS s a := by
    intro a
    have c1 : crF s' a = crF s a := by funext p; unfold crF; rw [e3]
    have c2 : badF s' a = badF s a := by funext p; unfold badF; rw [e9]
    unfold owedS
    rw [c1, c2, e1, e2]
    unfold mnF mxF
    rw [e4, e5, e7, e8]
  refine ⟨⟨h.n_le, h.len, h.rng, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha p h1 h2; unfold crF; rw [e3]; exact h.cr a ha p h1 h2
  · intro a ha; rw [e4]; exact h.mn a ha
  · intro a ha; rw [e5]; exact h.mx a ha
  · intro a ha; rw [e7]; exact h.nlo a ha
  · intro a ha; rw [e8]; exact h.nhi a ha
  · intro a ha; rw [e6, o]; exact h.cdef a ha

theorem stairB_frame {s s' : Srch} {n : Nat} (h : StairB s n) (e1 : s'.runm = s.runm) (e2 : s'.badl = s.badl) :
    StairB s' n :=
  ⟨by rw [e1]; exact h.run, fun j hj i hi => by unfold badN; rw [e2]; exact h.bad j hj i hi⟩

theorem stairW_frame {s s' : Srch} {w : List Nat} {H T : Nat} (h : StairW s w H T) (e1 : s'.runm = s.runm)
    (e2 : s'.badl = s.badl) : StairW s' w H T := by
  have c1 : ∀ sd j, runN s' sd j = runN s sd j := by intro sd j; unfold runN; rw [e1]
  have c2 : ∀ a p, badF s' a p = badF s a p := by intro a p; unfold badF; rw [e2]
  exact ⟨fun b hb e he hh => h.head b hb e he (by rwa [c1] at hh),
    fun b hb e he hh => h.tail b hb e he (by rwa [c1] at hh),
    fun b hb c h1 h2 hh => h.bad b hb c h1 h2 (by rwa [c2] at hh)⟩

theorem rep_frame {s s' : Srch} {w : List Nat} (h : Rep s w) (e1 : s'.c.stair = s.c.stair) (e2 : s'.zr4 = s.zr4)
    (e7 : s'.nlo = s.nlo) (e8 : s'.nhi = s.nhi) (e9 : s'.badl = s.badl) : Rep s' w := by
  have c2 : ∀ a p, badF s' a p = badF s a p := by intro a p; unfold badF; rw [e9]
  exact ⟨h.poly, h.plane, by rw [e1]; exact h.outer, by rw [e2]; exact h.tau, Reach_frame h.reach e7 e8,
    by rw [e1]; exact fun hs a ha c h1 h2 hh => h.bad hs a ha c h1 h2 (by rwa [c2] at hh)⟩

theorem planeInv_congr {w s s' H T} (h : PlaneInv w s H T)
    (e : (s'.c.stair, s'.zr4, s'.nh, s'.nt, s'.crs, s'.cmn, s'.cmx, s'.cdef, s'.nlo, s'.nhi, s'.badl, s'.runm) =
      (s.c.stair, s.zr4, s.nh, s.nt, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm))
    (hnh : s.nh.val = H) (hnt : s.nt.val = T) (hT : T ≤ 60)
    (hpb : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → s'.pb.val[(60 + k).toNat]! = s.pb.val[(60 + k).toNat]!) :
    PlaneInv w s' H T := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9, e10, e11, e12⟩ := e
  have ch : ∀ a, chainS s' a = chainS s a := by
    intro a
    unfold chainS
    rw [e3, e4]
    apply List.map_congr_left
    intro i hi
    have hi' := List.mem_range.1 hi
    have := hpb ((i : Int) - T) (by omega) (by omega)
    rw [show 60 - s.nt.val.toNat + i = (60 + ((i : Int) - T)).toNat by omega, this]
  exact ⟨book_frame h.book ch e1 e2 e5 e6 e7 e8 e9 e10 e11, stairB_frame h.stairB e12 e11,
    stairW_frame h.stairW e12 e11, rep_frame h.rep e1 e2 e9 e10 e11⟩

/-! ## What the other tests read -/

theorem cdef_le {w : List Nat} {s : Srch} {H T : Nat} (h : PlaneInv w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) {q : Nat} (hq : q < 3) :
    (s.cdef.val[q]!).val ≤ U2rs.Travel.gq w H T q := by
  rw [h.book.cdef q hq]
  have hb := h.book.toBookC
  have hrng := hb.rngO hq
  have h1 := hrng.lo
  have h2 := hrng.hi
  refine owedP_le h.rep.poly hq hH _ _ _ _ _ _ ?_ ?_
  · intro p hp1 hp2
    rw [← hc q hq]
    exact hb.cr q hq p (by omega) (by omega)
  · intro p hp1 hp2
    refine owed_req hb h.rep hq (fun x hx => ?_) p hp1 hp2
    rw [hc q hq] at hx
    exact chainOf_vertex (by omega) hx

theorem planeState_of_inv {w : List Nat} {s : Srch} {H T : Nat} (h : PlaneInv w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) {q : Nat} (hq : q < 3) :
    U2rs.Travel.PlaneState s w H T q := by
  have hb := h.book.toBookC
  have hrng := hb.rngO hq
  have h1 : -32 ≤ U2rs.Travel.mnS s q := hrng.lo
  have h2 : U2rs.Travel.mxS s q ≤ 31 := hrng.hi
  have hne := hb.ne hq
  have hle : U2rs.Travel.mnS s q ≤ U2rs.Travel.mxS s q := by
    have m1 := lmin_le_mem _ _ (lmin_mem _ hne)
    have m2 := lmin_le_mem _ _ (lmax_mem _ hne)
    have a1 : U2rs.Travel.mnS s q ≤ lmin (chainS s q) := by
      unfold U2rs.Travel.mnS; rw [hb.mn q hq]; omega
    have a2 : lmax (chainS s q) ≤ U2rs.Travel.mxS s q := by
      unfold U2rs.Travel.mxS; rw [hb.mx q hq]; omega
    omega
  refine ⟨h1, by omega, by omega, h2, ?_, ?_⟩
  · intro p hp1 hp2
    have := hb.cr q hq p (by omega) (by omega)
    show crF s q p = _
    rw [this, hc q hq]
    exact congrArg Int.ofNat (crossL_range (Gw w q) p (H + T) (w.length - T))
  · intro p hp1 hp2
    have e : U2rs.Travel.req s q p (U2rs.Travel.mnS s q) (U2rs.Travel.mxS s q) =
        reqB s.c.stair s.zr4.val q (badF s q) (mnF s q) (mxF s q) p := by
      show _ = reqB s.c.stair s.zr4.val q (badF s q) (U2rs.Travel.mnS s q) (U2rs.Travel.mxS s q) p
      have hbad : ∀ c, (badF s q c = true) = U2rs.Travel.badB s q c := by
        intro c; unfold badF U2rs.Travel.badB; rw [decide_eq_true_eq]
      unfold U2rs.Travel.req reqB
      simp only [hbad]
      split_ifs <;> first | rfl | omega
    rw [e]
    refine owed_req hb h.rep hq (fun x hx => ?_) p hp1 hp2
    rw [hc q hq] at hx
    exact chainOf_vertex (by omega) hx

/-! ## The face test -/

theorem planeInv_face {w : List Nat} (hw : PrimeWord w) (hN : w.length ≤ maxN%) {s : Srch} {occ : _root_.Array Bool}
    {st : L42.St} {side r : Std.I32} {x} (hp : s.c.prime = true) (hside : side = 0#i32 ∨ side = 1#i32)
    (hR : Rel s occ st w.length) (hG : Good w occ st) (hI : PlaneInv w s st.H st.T)
    (hr : r.val = (w.length - st.H - st.T : Int) + 1)
    (h : u2rs.search.Search.step_face s side r = ok x) : x.1.1 = true ∧ PlaneInv w x.2 st.H st.T := by
  have hgap := hG.gap
  have nh := hR.hH
  have nt := hR.hT
  have main : ∀ kn dir : Std.I32, (side.val = 1 → kn.val = -s.nt.val ∧ dir.val = -1) →
      (side.val ≠ 1 → kn = s.nh ∧ dir.val = 1) → x.1.1 = true ∧ PlaneInv w x.2 st.H st.T := by
    intro kn dir h1 h0
    have hd : (dir.val = 1 ∧ kn.val = s.nh.val) ∨ (dir.val = -1 ∧ kn.val = -s.nt.val) := by
      by_cases hs : side.val = 1
      · exact Or.inr ⟨(h1 hs).2, (h1 hs).1⟩
      · exact Or.inl ⟨(h0 hs).2, by rw [(h0 hs).1]⟩
    have hz : ∀ t, t < w.length → 0 ≤ (vtx w t).z := by
      intro t ht
      have := vtx_VB hw.surv (by omega) (Nat.le_of_lt ht)
      exact this.2
    have hs := face_sound s side r kn dir h1 h0 (faceRng_of_rel hw.surv hN hR hG hd) hp (by omega) w hI.rep
      hw.plane4 hz st.H st.T (st.H + st.T) hgap rfl (by omega) (shows_of_rel hw.surv (by omega) hR hG) hI.book
    rw [h, WP.spec_ok] at hs
    obtain ⟨a, b, c⟩ := hs
    refine ⟨a, ?_⟩
    obtain ⟨nlo, nhi, cdef, e, -⟩ := face_frame_any h
    refine ⟨book_frame c (fun a => ?_) rfl rfl rfl rfl rfl rfl rfl rfl rfl,
      stairB_frame hI.stairB (by rw [e]) (by rw [e]), stairW_frame hI.stairW (by rw [e]) (by rw [e]), b⟩
    rw [e]; rfl
  rcases hside with hs | hs
  · have e : side.val ≠ 1 := by rw [hs]; decide
    exact main s.nh 1#i32 (fun h => absurd h e) (fun _ => ⟨rfl, rfl⟩)
  · have e : side.val = 1 := by rw [hs]; rfl
    obtain ⟨kn, hkn⟩ : ∃ kn : Std.I32, kn.val = -s.nt.val := by
      refine ⟨⟨BitVec.ofInt 32 (-s.nt.val)⟩, ?_⟩
      show (BitVec.ofInt 32 (-s.nt.val)).toInt = _
      rw [BitVec.toInt_ofInt]
      exact Int.bmod_eq_of_le (by omega) (by omega)
    exact main kn (-1)#i32 (fun _ => ⟨hkn, rfl⟩) (fun h => absurd e h)

/-! ## A step of the word -/

theorem step_from_val {s : Srch} {side p : Std.I32} (h : u2rs.search.Search.step_from s side = ok p)
    (h0 : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56) (h1 : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56) :
    p = s.pb.val[(60 + (if side = 1#i32 then -s.nt.val else s.nh.val)).toNat]! := by
  have pp : ∀ k : Std.I32, -56 ≤ k.val → u2rs.search.Search.pp s k = ok p → p = s.pb.val[(60 + k.val).toNat]! := by
    intro k hk h
    unfold u2rs.search.Search.pp at h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
    simp only [lift, bind_ok] at h
    obtain ⟨l, e⟩ := arr_index_inv h
    have v := iadd_inv hi1
    rw [OFS_inv hi] at v
    have l' : (IScalar.hcast UScalarTy.Usize i1).val < 122 := by simpa using l
    obtain ⟨-, c⟩ := hcast_idx_inv i1 (by omega)
    rw [e, c, v]
  unfold u2rs.search.Search.step_from at h
  by_cases hs : side = 1#i32
  · rw [if_pos hs] at h
    rw [if_pos hs]
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    have v := neg_inv hi
    rw [pp i (by omega) h, v]
  · rw [if_neg hs] at h
    rw [if_neg hs]
    exact pp _ (by omega) h

theorem crd_rev : ∀ d < 6, ∀ a < 3, crd a (unit (rev d)) = -crd a (unit d) := by decide

theorem planeInv_step {w : List Nat} (hw : PrimeWord w) (hN : w.length ≤ maxN%) {s s1 s2 : Srch}
    {occ : _root_.Array Bool} {st : L42.St} {side d t r from_p nx : Std.I32} {au : Std.Usize}
    {pv : u2rs.search.PrimeSave} {sv : u2rs.search.StepSave} (x : u2rs.search.Stats)
    (hp : s.c.prime = true) (hst : s.c.stair = true) (hR : Rel s occ st w.length) (hG : Good w occ st)
    (hol : s.occ.val.length = 131072) (hcl : s.cinf.val.length = 131072)
    (hI : PlaneInv w s st.H st.T) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hr : r.val = (w.length - st.H - st.T : Int)) {H T : Nat}
    (hstep : (side = 0#i32 ∧ H = st.H + 1 ∧ T = st.T ∧ dir w st.H = d.val.toNat) ∨
      (side = 1#i32 ∧ H = st.H ∧ T = st.T + 1 ∧ dir w (w.length - st.T - 1) = rev d.val.toNat))
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hnx : nx.val = from_p.val + Geometry.delta d.val.toNat)
    (hin : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    pv.ok = true ∧ (u2rs.search.Search.step_push { s1 with st := x } side d t nx au = ok (sv, s2) →
      PlaneInv w s2 H T) := by
  have nh := hR.hH
  have nt := hR.hT
  have hn : st.H + st.T < 56 := by omega
  have hd6 : d.val.toNat < 6 := by omega
  have hsv : side.val = 0 ∨ side.val = 1 := by
    rcases hstep with h | h
    · exact Or.inl (by rw [h.1]; rfl)
    · exact Or.inr (by rw [h.1]; rfl)
  -- the start of the edge is the vertex m of w
  obtain ⟨m, hm, hfm, hcase⟩ : ∃ m, m ≤ w.length ∧ from_p.val = (Pv w m : Int) ∧
      ((side = 0#i32 ∧ m = st.H) ∨ (side = 1#i32 ∧ m = w.length - st.T)) := by
    have e := step_from_val hfrom (by omega) (by omega)
    rcases hstep with ⟨h0, -⟩ | ⟨h0, -⟩
    · have h0' : ¬ side = 1#i32 := by rw [h0]; decide
      rw [if_neg h0', nh] at e
      refine ⟨st.H, by omega, ?_, Or.inl ⟨h0, rfl⟩⟩
      rw [e, pb_val hw.surv hR hG (by omega) (by omega),
        show ((w.length : Int) + st.H).toNat = st.H + w.length by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    · rw [if_pos h0, nt] at e
      refine ⟨w.length - st.T, by omega, ?_, Or.inr ⟨h0, rfl⟩⟩
      rw [e, pb_val hw.surv hR hG (by omega) (by omega),
        show ((w.length : Int) + -(st.T : Int)).toNat = w.length - st.T by omega]
      by_cases hT0 : st.T = 0
      · rw [hT0, Nat.sub_zero, Nat.mod_self,
          show Pv w w.length = Pv w 0 by unfold Pv; rw [SP.vtx_zero, hw.surv.1.2.2.1]]
      · rw [Nat.mod_eq_of_lt (by omega)]
  have cell := vtx_cell hw.surv (by omega) hm
  have hfn : from_p.val.toNat = Pv w m := by omega
  have hfax : ∀ a, a < 3 → axC a from_p.val.toNat = crd a (vtx w m) := by
    intro a ha; rw [hfn]; exact (cell.2.2 a ha).1
  have hmid : Mid from_p := by
    refine ⟨by have := cell.1; omega, by have := cell.2.1; omega, fun a ha => ?_⟩
    have := cell.2.2 a ha
    rw [hfax a ha]; omega
  have hend : ∀ a, a < 3 → axC a from_p.val.toNat = endL side.val (chainS s a) := by
    intro a ha
    have e := step_from_val hfrom (by omega) (by omega)
    rcases hcase with ⟨h0, -⟩ | ⟨h0, -⟩
    · have h0' : ¬ side = 1#i32 := by rw [h0]; decide
      rw [if_neg h0'] at e
      rw [show side.val = 0 by rw [h0]; rfl, chainS_end_head s a (by omega), e,
        show (60 + s.nh.val).toNat = 60 + s.nh.val.toNat by omega]
    · rw [if_pos h0] at e
      rw [chainS_end_tail s a side.val (by rw [h0]; decide), e,
        show (60 + -s.nt.val).toNat = 60 - s.nt.val.toNat by omega]
  have hnxB : ∀ a, a < 3 → -30 ≤ axC a nx.val.toNat ∧ axC a nx.val.toNat ≤ 30 := by
    intro a ha
    rw [axC_step from_p nx d hmid hd hnx a ha, hfax a ha]
    have := cell.2.2 a ha
    split
    · split <;> omega
    · omega
  -- the new vertex is the next vertex of w on that side
  have hnxa : ∀ a, a < 3 → axC a nx.val.toNat = crd a (vtx w m) + crd a (unit d.val.toNat) := by
    intro a ha
    rw [axC_step from_p nx d hmid hd hnx a ha, hfax a ha, crd_unit _ hd6 a ha]
    congr 1
    have e1 : (d.val % 2 = 1) = (d.val.toNat % 2 = 1) := propext (by omega)
    simp only [e1]
  have hext : ∀ a, a < 3 → extL side.val (axC a nx.val.toNat) (chainS s a) = chainOf w a H T := by
    intro a ha
    have hch := chain_of_rel hR hG hw.surv (by omega) ha
    rcases hstep with ⟨h0, hH', hT', hdir⟩ | ⟨h0, hH', hT', hdir⟩
    · have hm' : m = st.H := by
        rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [h0] at h; exact absurd h (by decide)
      rw [hH', hT', chainOf_head hw.surv.1 hge, hch]
      unfold extL
      rw [if_pos (show side.val = 0 by rw [h0]; rfl), hnxa a ha, hm']
      congr 2
      rw [SP.vtx_succ (by omega), (isCoord_crd ha).add, hdir]
    · have hm' : m = w.length - st.T := by
        rcases hcase with ⟨h, -⟩ | ⟨-, h⟩
        · rw [h0] at h; exact absurd h (by decide)
        · exact h
      rw [hH', hT', chainOf_tail hw.surv.1 hge, hch]
      unfold extL
      rw [if_neg (show ¬ side.val = 0 by rw [h0]; decide), hnxa a ha, hm']
      congr 1
      have hv := SP.vtx_succ (w := w) (j := w.length - st.T - 1) (by omega)
      rw [show w.length - st.T - 1 + 1 = w.length - st.T by omega] at hv
      rw [hv, (isCoord_crd ha).add, hdir, crd_rev _ hd6 a ha]
      omega
  have hr' : -1000 ≤ r.val ∧ r.val ≤ 1000 := by omega
  have hHT : H + T = st.H + st.T + 1 := by rcases hstep with h | h <;> omega
  have hstep' : (side.val = 0 ∧ H = st.H + 1 ∧ T = st.T ∧ dir w st.H = d.val.toNat ∧
        ∀ a, a < 3 → axC a from_p.val.toNat = crd a (vtx w st.H)) ∨
      (side.val = 1 ∧ H = st.H ∧ T = st.T + 1 ∧ dir w (w.length - st.T - 1) = rev d.val.toNat ∧
        ∀ a, a < 3 → axC a from_p.val.toNat = crd a (vtx w (w.length - st.T))) := by
    rcases hstep with ⟨h0, hH', hT', hdir⟩ | ⟨h0, hH', hT', hdir⟩
    · have hm' : m = st.H := by
        rcases hcase with ⟨-, h⟩ | ⟨h, -⟩
        · exact h
        · rw [h0] at h; exact absurd h (by decide)
      exact Or.inl ⟨by rw [h0]; rfl, hH', hT', hdir, hm' ▸ hfax⟩
    · have hm' : m = w.length - st.T := by
        rcases hcase with ⟨h, -⟩ | ⟨-, h⟩
        · rw [h0] at h; exact absurd h (by decide)
        · exact h
      exact Or.inr ⟨by rw [h0]; rfl, hH', hT', hdir, hm' ▸ hfax⟩
  have S := prime_sound_stair s (st.H + st.T) hI.book hI.stairB hn hp hst side d au from_p nx r hd hau hmid hend
    hnx hnxB hr' w hI.rep.poly hw.plane hw.outer hI.rep.tau hI.rep.reach (by omega) st.H st.T H T hI.stairW
    (by omega) hHT hstep' hext
  rw [hin, WP.spec_ok] at S
  obtain ⟨hok, hW⟩ := S
  refine ⟨hok, fun hpush => ?_⟩
  have M := prime_in_stair_spec s (st.H + st.T) hI.book hI.stairB hn hp hst side hsv d au from_p nx r hd hau hmid
    hend hnx hnxB hr'
  rw [hin, WP.spec_ok] at M
  obtain ⟨s1', M⟩ := M
  have es : s1 = s1' := (M.keep hok).2.1
  subst s1'
  obtain ⟨crs, cmn, cmx, cdef, badl, runm, e⟩ := M.frame
  have f : s1.c = s.c ∧ s1.zr4 = s.zr4 ∧ s1.nlo = s.nlo ∧ s1.nhi = s.nhi ∧ s1.nh = s.nh ∧ s1.nt = s.nt ∧
      s1.pb = s.pb ∧ s1.occ = s.occ ∧ s1.cinf = s.cinf := by
    rw [e]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9⟩ := f
  have P := push_inv { s1 with st := x } side d t nx au (by show s1.occ.val.length = _; rw [f8]; exact hol)
    (by show s1.cinf.val.length = _; rw [f9]; exact hcl) hpush
  have F : s2.c = s1.c ∧ s2.zr4 = s1.zr4 ∧ s2.crs = s1.crs ∧ s2.cmn = s1.cmn ∧ s2.cmx = s1.cmx ∧
      s2.cdef = s1.cdef ∧ s2.nlo = s1.nlo ∧ s2.nhi = s1.nhi ∧ s2.badl = s1.badl ∧ s2.runm = s1.runm := by
    have pf := P.frame
    unfold PushFrame at pf
    rw [show s2 = _ from pf]
    exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10⟩ := F
  -- the chain after the push is the chain extended
  have hch : ∀ a, chainS s2 a = extL side.val (axC a nx.val.toNat) (chainS s a) := by
    intro a
    have base : chainS ({ s1 with st := x } : Srch) a = chainS s a := by
      unfold chainS
      show (List.range (s1.nh.val.toNat + s1.nt.val.toNat + 1)).map _ = _
      rw [f5, f6]
      show (List.range (s.nh.val.toNat + s.nt.val.toNat + 1)).map (fun i =>
        axC a (s1.pb.val[60 - s.nt.val.toNat + i]!).val.toNat) = _
      rw [f7]
    have h0nh : 0 ≤ ({ s1 with st := x } : Srch).nh.val := by show 0 ≤ s1.nh.val; rw [f5]; omega
    have h0nt : 0 ≤ ({ s1 with st := x } : Srch).nt.val := by show 0 ≤ s1.nt.val; rw [f6]; omega
    have lnh : ({ s1 with st := x } : Srch).nh.val.toNat ≤ 60 := by show s1.nh.val.toNat ≤ 60; rw [f5]; omega
    have lnt : ({ s1 with st := x } : Srch).nt.val.toNat < 60 := by show s1.nt.val.toNat < 60; rw [f6]; omega
    rw [← base]
    rcases hstep with ⟨h0, -⟩ | ⟨h0, -⟩
    · obtain ⟨-, -, q3, q4, -, q6⟩ := (P.head h0).1
      rw [show side.val = 0 by rw [h0]; rfl]
      exact chainS_head _ s2 nx a h0nh h0nt ⟨lnh, by omega⟩ q3 q4 q6
    · have hne : side ≠ 0#i32 := by rw [h0]; decide
      obtain ⟨-, -, q3, q4, -, q6, -⟩ := (P.tail hne).1
      exact chainS_tail _ s2 nx a side.val (by rw [h0]; decide) h0nh h0nt ⟨lnh, lnt⟩ q4 q3 (by rw [q6]; congr 2; omega)
  have hn1 : st.H + st.T + 1 = H + T := by omega
  refine ⟨?_, ?_, stairW_frame hW g10 g9, ?_⟩
  · rw [← hn1]
    exact book_frame M.book hch (by rw [g1]) g2 g3 g4 g5 g6 g7 g8 g9
  · rw [← hn1]
    exact stairB_frame M.stair g10 g9
  · have R1 : Rep s1 w := by
      refine ⟨hI.rep.poly, hI.rep.plane, by rw [f1]; exact hI.rep.outer, by rw [f2]; exact hI.rep.tau,
        Reach_frame hI.rep.reach f3 f4, fun _ => hW.bad⟩
    exact rep_frame R1 (by rw [g1]) g2 g7 g8 g9

/-! ## The root -/

theorem start_plane {s s' : Srch} (h : u2rs.search.Search.start s = ok s') :
    (∀ a, a < 3 → ∀ i, i < 64 → ((s'.crs.val[a]!).val[i]!).val = 0) ∧
    (∀ a, a < 3 → ∀ i, i < 64 → badN s' a i = 0) ∧
    (∀ a, a < 3 → (s'.cmn.val[a]!).val = 0 ∧ (s'.cmx.val[a]!).val = 0 ∧ (s'.cdef.val[a]!).val = 0 ∧
      (s'.nlo.val[a]!).val = 1000 ∧ (s'.nhi.val[a]!).val = -1000) ∧
    (∀ sd, sd < 2 → ∀ b, b < 3 → ((s'.runm.val[sd]!).val[b]!).val = 0) ∧ s'.zr4.val = 0 := by
  unfold u2rs.search.Search.start at h
  obtain ⟨⟨v, b⟩, -, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  obtain ⟨a, -, h⟩ := ok_bind_inv h
  obtain ⟨a1, -, h⟩ := ok_bind_inv h
  obtain ⟨a2, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, hl, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  obtain ⟨i, -, h⟩ := ok_bind_inv h
  simp only [lift, bind_ok] at h
  obtain ⟨i2, -, h⟩ := ok_bind_inv h
  obtain ⟨a15, -, h⟩ := ok_bind_inv h
  obtain ⟨p, -, h⟩ := ok_bind_inv h
  try simp only [Std.uncurry_apply_pair] at h
  obtain ⟨v1, -, h⟩ := ok_bind_inv h
  have hs' := Aeneas.Std.Result.ok_injective h
  let P (k : Nat) (crs : Std.Array (Std.Array Std.I32 64#usize) 3#usize) (cmn cmx cdef nlo nhi : Std.Array Std.I32 3#usize)
      (badl : Std.Array (Std.Array Std.U8 64#usize) 3#usize) : Prop :=
    ∀ j, j < k → (∀ i, i < 64 → ((crs.val[j]!).val[i]!).val = 0) ∧ (∀ i, i < 64 → ((badl.val[j]!).val[i]!).val = 0) ∧
      (cmn.val[j]!).val = 0 ∧ (cmx.val[j]!).val = 0 ∧ (cdef.val[j]!).val = 0 ∧ (nlo.val[j]!).val = 1000 ∧
      (nhi.val[j]!).val = -1000
  have L : P 3 a6 a7 a8 a9 a10 a11 a12 := by
    unfold u2rs.search.Search.start_loop at hl
    refine U2rs.Main.loop_ok_inv _
      (fun q => q.2.2.2.2.2.2.2.2.2.2.val ≤ 3 ∧ P q.2.2.2.2.2.2.2.2.2.2.val q.2.2.2.1 q.2.2.2.2.1 q.2.2.2.2.2.1
        q.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.1 q.2.2.2.2.2.2.2.2.2.1)
      (fun r => P 3 r.2.2.2.1 r.2.2.2.2.1 r.2.2.2.2.2.1 r.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.1
        r.2.2.2.2.2.2.2.2.2) ?_ _ (a3, a4, a5, a6, a7, a8, a9, a10, a11, a12)
      ⟨by simp, fun j hj => by simp at hj⟩ hl
    rintro ⟨b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, k⟩ cf ⟨hk, hinv⟩ hb
    dsimp only at hk hinv hb
    unfold u2rs.search.Search.start_loop.body at hb
    split at hb
    swap
    · rw [← Aeneas.Std.Result.ok_injective hb]
      have : 3 ≤ k.val := by scalar_tac
      exact fun j hj => hinv j (by omega)
    rename_i hlt
    have hk3 : k.val < 3 := by scalar_tac
    obtain ⟨c11, -, hb⟩ := ok_bind_inv hb
    obtain ⟨n, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c12, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c13, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c15, h15, hb⟩ := ok_bind_inv hb
    obtain ⟨c17, h17, hb⟩ := ok_bind_inv hb
    obtain ⟨c18, h18, hb⟩ := ok_bind_inv hb
    obtain ⟨c19, h19, hb⟩ := ok_bind_inv hb
    obtain ⟨c20, h20, hb⟩ := ok_bind_inv hb
    obtain ⟨c21, h21, hb⟩ := ok_bind_inv hb
    obtain ⟨c22, h22, hb⟩ := ok_bind_inv hb
    obtain ⟨c23, h23, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    have ek := usize_succ_inv h23
    refine ⟨show c23.val ≤ 3 by omega, ?_⟩
    show P c23.val c15 c18 c19 c20 c21 c22 c17
    intro j hj
    have l : ∀ {α : Type} (y : Std.Array α 3#usize), k.val < y.val.length := by intro α y; simp; omega
    have get : ∀ {α : Type} [Inhabited α] (y z : Std.Array α 3#usize) (v : α),
        Std.Array.update y k v = ok z → z.val[j]! = if j = k.val then v else y.val[j]! := by
      intro α _ y z v h
      rw [(arr_update_inv h).2, arr_get_set _ _ _ _ (l _)]
    rw [get _ _ _ h15, get _ _ _ h17, get _ _ _ h18, get _ _ _ h19, get _ _ _ h20, get _ _ _ h21, get _ _ _ h22]
    by_cases hjk : j = k.val
    · simp only [if_pos hjk]
      refine ⟨fun i hi => ?_, fun i hi => ?_, rfl, rfl, rfl, rfl, rfl⟩
      · rw [gb _ _ (by simp; omega)]; show ((List.replicate 64 0#i32)[i]'(by simpa using hi)).val = 0; rw [List.getElem_replicate]; rfl
      · rw [gb _ _ (by simp; omega)]; show ((List.replicate 64 0#u8)[i]'(by simpa using hi)).val = 0; rw [List.getElem_replicate]; rfl
    · simp only [if_neg hjk]
      exact hinv j (by omega)
  rw [← hs']
  dsimp only
  refine ⟨fun a ha i hi => (L a ha).1 i hi, fun a ha i hi => (L a ha).2.1 i hi, fun a ha => (L a ha).2.2, ?_, rfl⟩
  intro sd hsd b hb
  have h2 : sd = 0 ∨ sd = 1 := by omega
  have h3 : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases h2 with rfl | rfl <;> rcases h3 with rfl | rfl | rfl <;> rfl

theorem planeInv_root {w : List Nat} (hw : PrimeWord w) {s s' : Srch} (h : u2rs.search.Search.start s = ok s')
    (hnh : s'.nh.val = 0) (hnt : s'.nt.val = 0) (hpb : (s'.pb.val[60]!).val = 14368) : PlaneInv w s' 0 0 := by
  obtain ⟨hcrs, hbad, h3, hrun, hz⟩ := start_plane h
  have hbf : ∀ a, a < 3 → ∀ c : Int, -32 ≤ c → c ≤ 31 → badF s' a c = false := by
    intro a ha c h1 h2
    have := hbad a ha (c + 32).toNat (by omega)
    unfold badN at this
    unfold badF
    exact decide_eq_false (by omega)
  have hW : StairW s' w 0 0 :=
    stairW_root s' w (fun sd hsd b hb => by unfold runN; rw [hrun sd hsd b hb]; rfl) hbad
  refine ⟨?_, ?_, hW, ?_⟩
  · exact book_root s' hpb hnh hnt hcrs (fun a ha => (h3 a ha).1) (fun a ha => (h3 a ha).2.1)
      (fun a ha => (h3 a ha).2.2.1) (fun a ha => (h3 a ha).2.2.2.1) (fun a ha => (h3 a ha).2.2.2.2)
  · exact ⟨fun sd hsd j hj => by rw [hrun sd hsd j hj]; omega, fun j hj i hi => by rw [hbad j hj i hi]⟩
  · refine ⟨hw.surv.1, hw.plane, fun _ => hw.outer, fun h => absurd hz h, ⟨?_, ?_⟩,
      fun _ a ha c h1 h2 hh => by rw [hbf a ha c h1 h2] at hh; exact absurd hh (by simp)⟩
    · intro a ha h; rw [(h3 a ha).2.2.2.1] at h; omega
    · intro a ha h; rw [(h3 a ha).2.2.2.2] at h; omega

/-! ## With `-prime` on or off -/

/-- what the node invariant says of the plane fields, for every option -/
def PlaneAt (w : List Nat) (s : Srch) (H T : Nat) : Prop :=
  (s.c.prime = false → ∀ q < 3, (s.cdef.val[q]!).val ≤ 0) ∧ (s.c.prime = true → PlaneInv w s H T)

theorem planeAt_congr {w s s' H T} (h : PlaneAt w s H T) (hp : s'.c.prime = s.c.prime)
    (e : (s'.c.stair, s'.zr4, s'.nh, s'.nt, s'.crs, s'.cmn, s'.cmx, s'.cdef, s'.nlo, s'.nhi, s'.badl, s'.runm) =
      (s.c.stair, s.zr4, s.nh, s.nt, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm))
    (hnh : s.nh.val = H) (hnt : s.nt.val = T) (hT : T ≤ 60)
    (hpb : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → s'.pb.val[(60 + k).toNat]! = s.pb.val[(60 + k).toNat]!) :
    PlaneAt w s' H T := by
  refine ⟨fun h0 => ?_, fun h1 => planeInv_congr (h.2 (by rwa [hp] at h1)) e hnh hnt hT hpb⟩
  simp only [Prod.mk.injEq] at e
  obtain ⟨-, -, -, -, -, -, -, e8, -⟩ := e
  rw [e8]
  exact h.1 (by rwa [hp] at h0)

theorem planeAt_cdef {w s H T} (h : PlaneAt w s H T) (hH : H + T < w.length)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : ∀ q < 3, (s.cdef.val[q]!).val ≤ U2rs.Travel.gq w H T q := by
  intro q hq
  cases hp : s.c.prime with
  | false =>
    have := h.1 hp q hq
    have : (0 : Int) ≤ U2rs.Travel.gq w H T q := Int.natCast_nonneg _
    omega
  | true => exact cdef_le (h.2 hp) hH hc hq

theorem planeAt_step {w : List Nat} (hN : w.length ≤ maxN%) {s s1 s2 : Srch}
    {occ : _root_.Array Bool} {st : L42.St} {side d t r from_p nx : Std.I32} {au : Std.Usize}
    {pv : u2rs.search.PrimeSave} {sv : u2rs.search.StepSave} (x : u2rs.search.Stats)
    (hw : s.c.prime = true → PrimeWord w) (hst : s.c.prime = true → s.c.stair = true)
    (hR : Rel s occ st w.length) (hG : Good w occ st)
    (hol : s.occ.val.length = 131072) (hcl : s.cinf.val.length = 131072)
    (hI : PlaneAt w s st.H st.T) (hge : st.H + st.T + 2 ≤ w.length)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hr : r.val = (w.length - st.H - st.T : Int)) {H T : Nat}
    (hstep : (side = 0#i32 ∧ H = st.H + 1 ∧ T = st.T ∧ dir w st.H = d.val.toNat) ∨
      (side = 1#i32 ∧ H = st.H ∧ T = st.T + 1 ∧ dir w (w.length - st.T - 1) = rev d.val.toNat))
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hnx : nx.val = from_p.val + Geometry.delta d.val.toNat)
    (hin : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    pv.ok = true ∧ PlaneOnly s s1 ∧
      (u2rs.search.Search.step_push { s1 with st := x } side d t nx au = ok (sv, s2) → PlaneAt w s2 H T) := by
  have po : PlaneOnly s s1 := (prime_in_inv hin).1
  cases hp : s.c.prime with
  | true =>
    obtain ⟨hok, hpush⟩ := planeInv_step (t := t) (sv := sv) (s2 := s2) (hw hp) hN x hp (hst hp) hR hG hol hcl
      (hI.2 hp) hge hd hau hr hstep hfrom hnx hin
    refine ⟨hok, po, fun h => ?_⟩
    have f : s1.c = s.c ∧ s1.occ = s.occ ∧ s1.cinf = s.cinf := by rw [po]; exact ⟨rfl, rfl, rfl⟩
    have P := push_inv { s1 with st := x } side d t nx au (by show s1.occ.val.length = _; rw [f.2.1]; exact hol)
      (by show s1.cinf.val.length = _; rw [f.2.2]; exact hcl) h
    have ec : s2.c = s1.c := by
      have pf := P.frame
      unfold PushFrame at pf
      rw [show s2 = _ from pf]
    refine ⟨fun h0 => ?_, fun _ => hpush h⟩
    rw [ec, f.1, hp] at h0
    exact absurd h0 (by simp)
  | false =>
    have S := prime_off s hp side d au from_p r
    rw [hin, WP.spec_ok] at S
    obtain ⟨hok, es, -⟩ := S
    change s1 = s at es
    refine ⟨hok, po, fun h => ?_⟩
    rw [es] at h
    have P := push_inv { s with st := x } side d t nx au hol hcl h
    have f : s2.c = s.c ∧ s2.cdef = s.cdef := by
      have pf := P.frame
      unfold PushFrame at pf
      rw [show s2 = _ from pf]; exact ⟨rfl, rfl⟩
    refine ⟨fun _ => by rw [f.2]; exact hI.1 hp, fun h1 => ?_⟩
    rw [f.1, hp] at h1
    exact absurd h1 (by simp)

theorem planeAt_face {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {s : Srch} {occ : _root_.Array Bool}
    {st : L42.St} {side r : Std.I32} {x} (hwf : s.c.face = true → U2rs.Face.FaceWord w)
    (hw : s.c.prime = true → PrimeWord w) (h4 : s.c.plane4 = s.c.prime) (hside : side = 0#i32 ∨ side = 1#i32)
    (hR : Rel s occ st w.length) (hInv : Inv s) (hG : Good w occ st) (hI : PlaneAt w s st.H st.T)
    (hr : r.val = (w.length - st.H - st.T : Int) + 1)
    (h : u2rs.search.Search.step_face s side r = ok x) : x.1.1 = true ∧ PlaneAt w x.2 st.H st.T := by
  obtain ⟨nlo, nhi, cdef, e, -⟩ := face_frame_any h
  have ec : x.2.c = s.c := by rw [e]
  cases hp : s.c.prime with
  | true =>
    obtain ⟨a, b⟩ := planeInv_face (hw hp) hN hp hside hR hG (hI.2 hp) hr h
    refine ⟨a, fun h0 => ?_, fun _ => b⟩
    rw [ec, hp] at h0
    exact absurd h0 (by simp)
  | false =>
    have key : x.1.1 = true ∧ x.2.cdef = s.cdef := by
      by_cases hf : s.c.face = true
      · have hs := U2rs.Face.step_face_spec (hwf hf) (U2rs.Face.faceNode_of_rel hR hInv hG rfl) side r hp
        rw [h, WP.spec_ok] at hs
        exact ⟨hs.1, by rw [hs.2.frame]⟩
      · unfold u2rs.search.Search.step_face at h
        rw [if_neg hf, if_neg (show ¬ s.c.plane4 = true by rw [h4, hp]; simp)] at h
        rw [← Aeneas.Std.Result.ok_injective h]
        exact ⟨rfl, rfl⟩
    refine ⟨key.1, fun _ => by rw [key.2]; exact hI.1 hp, fun h1 => ?_⟩
    rw [ec, hp] at h1
    exact absurd h1 (by simp)
end U2rs.Plane
