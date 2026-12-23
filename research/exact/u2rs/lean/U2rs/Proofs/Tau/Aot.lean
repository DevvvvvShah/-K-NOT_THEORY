import U2rs.Proofs.Aot
import U2rs.Proofs.Tau.Node
/-! # `-tauax`: the travel bound `aot_ok` with the ray obligation pending

With `-tauax` the ray obligation (index `rayidx`) widens the box of `need3` on the axes y, z although it has
several sites.  `Proofs/Aot.lean` excludes it (`PendRel.no_ray`).  Here the L42 list `pl` may instead hold,
for that entry, a one-site obligation `[p]` whose y and z are `c1[1]`, `c1[2]` (`PendRelR.ray`): a vertex of the
gap on the ray (`ray_site` gives it from `RayOb`).  Then the Rust bounds are still at most the L42 `axNeed`
of `pl`, so the Rust test accepts whenever `L42.aotOk N c a b pl` does.

The theorems from `need3_lo_loop_spec` on are those of `Proofs/Aot.lean` with `sgOf`, `PendRel` replaced by
`sgR`, `PendRelR` (generated from that file). -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result

namespace U2rs.AotRay
open U2rs.Aot

theorem widen_from_any (s : u2rs.search.Search) (cnt : Std.Usize) (oi : Std.I32) :
    u2rs.search.Search.widen_from s cnt oi ⦃ q => q.val =
      if cnt.val = 1 then 0 else if s.c.tauax = true ∧ oi.val = s.rayidx.val then 1 else 3 ⦄ := by
  unfold u2rs.search.Search.widen_from
  split
  · rename_i h1
    have hv : cnt.val = 1 := by rw [h1]; rfl
    simp only [WP.spec_ok, hv, if_true]; rfl
  · rename_i h1
    have hv : cnt.val ≠ 1 := fun h => h1 (by scalar_tac)
    rw [if_neg hv]
    split
    · rename_i htx
      split
      · rename_i e
        simp only [WP.spec_ok]
        rw [if_pos ⟨htx, by rw [e]⟩]; rfl
      · rename_i e
        simp only [WP.spec_ok]
        rw [if_neg (fun h => e (IScalar.eq_of_val_eq h.2))]; rfl
    · rename_i htx
      simp only [WP.spec_ok]
      rw [if_neg (fun h => htx h.1)]; rfl

/-- the axes on which an obligation with `cnt` sites and index `oi` widens the box -/
def axes (s : u2rs.search.Search) (cnt : Nat) (oi : Int) : List Nat :=
  (List.range 3).filter fun j => decide
    ((if cnt = 1 then 0 else if s.c.tauax = true ∧ oi = s.rayidx.val then 1 else 3) ≤ j)

/-- the value of entry `k` on axis `j`: `c1[j]` when the entry widens that axis -/
def sgR (s : u2rs.search.Search) (li j k : Nat) : Option Int :=
  match entryOb s li k with
  | some ob => if j ∈ axes s ob.cnt.val ((s.pend.val[li]!).val[k]!).val then some (ob.c1.val[j]!).val else none
  | none => none

/-- the first loop of `need3_lo` over the pending list `li`, starting from `lo`, computes the fold of `min` over the
one-site values (`widen_lo` lowers each axis to the coordinate of every one-site obligation) -/
theorem need3_lo_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_lo_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgR s li.val j) np.val).foldr min (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_lo_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgR s li.val j) p.2.val).foldr min (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_lo_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      step with widen_from_any s o.cnt oi as ⟨q0, hq0⟩
      have hq03 : q0.val ≤ 3 := by rw [hq0]; split_ifs <;> omega
      step with widen_lo_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgR s li.val j a.val = if j ∈ axes s o.cnt.val oi.val then some (o.c1.val[j]!).val else none := by
        unfold sgR; rw [hent]; simp only [hoiv]
      have hmem : j ∈ axes s o.cnt.val oi.val ↔ q0.val ≤ j := by
        unfold axes; rw [hq0]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨hj, h⟩
      rw [sglList_fold_succ, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : j ∈ axes s o.cnt.val oi.val
      · simp only [hc, if_true, if_pos (hmem.1 hc)]
        exact min_comm _ _
      · simp only [hc, if_false, if_neg (fun h => hc (hmem.2 h))]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩

theorem need3_hi_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_hi_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgR s li.val j) np.val).foldr max (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_hi_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgR s li.val j) p.2.val).foldr max (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_hi_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      step with widen_from_any s o.cnt oi as ⟨q0, hq0⟩
      have hq03 : q0.val ≤ 3 := by rw [hq0]; split_ifs <;> omega
      step with widen_hi_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgR s li.val j a.val = if j ∈ axes s o.cnt.val oi.val then some (o.c1.val[j]!).val else none := by
        unfold sgR; rw [hent]; simp only [hoiv]
      have hmem : j ∈ axes s o.cnt.val oi.val ↔ q0.val ≤ j := by
        unfold axes; rw [hq0]; simp only [List.mem_filter, List.mem_range, decide_eq_true_eq]
        constructor
        · exact fun h => h.2
        · exact fun h => ⟨hj, h⟩
      rw [sglList_fold_succ_max, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : j ∈ axes s o.cnt.val oi.val
      · simp only [hc, if_true, if_pos (hmem.1 hc)]
        exact max_comm _ _
      · simp only [hc, if_false, if_neg (fun h => hc (hmem.2 h))]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩


theorem need3_lo_spec (s : Srch) (li np : Std.Usize)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_lo s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgR s li.val j) np.val).foldr min (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_lo
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_lo_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1) ?_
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
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_hi s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgR s li.val j) np.val).foldr max (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_hi
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_hi_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1) ?_
  intro r hr' j hj
  rw [hr' j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, hi]
  · simp [Array.make, axCoord, hi1]
  · simp [Array.make, axCoord, hi2]


/-- `PendRel` of `Proofs/Aot.lean` with the ray obligation allowed -/
structure PendRelR (s : Srch) (li np : Std.Usize) (pl : List L42.Ob) : Prop where
  hli : li.val < s.pend.val.length
  hnp : np.val ≤ 224
  nodup : PendNodup pl
  hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  /-- the ray obligation: `pl` holds one vertex with the y and z of its first site -/
  ray : ∀ k < np.val, s.c.tauax = true → ((s.pend.val[li.val]!).val[k]!).val = s.rayidx.val →
    ∃ p, p < 131072 ∧ [p] ∈ pl ∧ ∀ j, 1 ≤ j → j < 3 →
      axCoord j p = ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[j]!).val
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

theorem entryOb_eqR (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (hpr : PendRelR s li np pl) (k : Nat) (hk : k < np.val) :
    entryOb s li.val k = some (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!) := by
  unfold entryOb
  have hlt := hpr.hoi1 k hk
  rw [List.getElem?_eq_getElem hlt, U2rs.gb s.obs.val _ hlt]

/-- each value of an entry is the coordinate of the site of a one-site L42 obligation, and is a coordinate -/
theorem sglR_site {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRelR s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgR s li.val j) np.val, ∃ p, p < 131072 ∧ [p] ∈ pl ∧ axCoord j p = v := by
  intro v hv
  obtain ⟨k, hk, hsg⟩ := (mem_sglList_iff _ _ _).mp hv
  unfold sgR at hsg
  rw [entryOb_eqR s li np pl hpr k hk] at hsg
  dsimp only at hsg
  split at hsg
  swap
  · cases hsg
  rename_i hax
  have hv_eq := Option.some.inj hsg
  unfold axes at hax
  simp only [List.mem_filter, List.mem_range, decide_eq_true_eq] at hax
  by_cases hcnt : (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1
  · obtain ⟨hc0, hc1, hc2⟩ := hpr.ob_c1_ok k hk hcnt
    obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
    obtain ⟨hC_ne, hC_nd⟩ := hpr.nodup C hC_mem
    have hs0 := hpr.ob_site_ok k hk 0 (by rw [hcnt]; omega)
    have hall : ∀ x ∈ C, x = ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := hC_sub x hx
      have hu0 : u = 0 := by rw [hcnt] at hu; omega
      subst hu0
      exact hux.symm
    have hCs := nodup_all_eq_singleton C _ hC_ne hC_nd hall
    subst hCs
    refine ⟨_, by omega, hC_mem, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hv_eq]; exact hc0.symm
    · rw [← hv_eq]; exact hc1.symm
    · rw [← hv_eq]; exact hc2.symm
  · rw [if_neg hcnt] at hax
    by_cases hr : s.c.tauax = true ∧ ((s.pend.val[li.val]!).val[k]!).val = s.rayidx.val
    · rw [if_pos hr] at hax
      obtain ⟨p, hp, hpl, hc⟩ := hpr.ray k hk hr.1 hr.2
      exact ⟨p, hp, hpl, by rw [hc j hax.2 hj, hv_eq]⟩
    · rw [if_neg hr] at hax; omega

theorem sglList_hrsR {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRelR s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgR s li.val j) np.val, ∃ p, [p] ∈ pl ∧ axCoord j p = v := by
  intro v hv
  obtain ⟨p, _, h1, h2⟩ := sglR_site hpr j hj v hv
  exact ⟨p, h1, h2⟩

theorem sglList_boundsR {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRelR s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgR s li.val j) np.val, -32 ≤ v ∧ v ≤ 31 := by
  intro v hv
  obtain ⟨p, hp, _, rfl⟩ := sglR_site hpr j hj v hv
  exact axCoord_bounds j p hp

/-- Per-obligation upper bound: `multi_need` on any obligation of row `li` is bounded by both
`1000` (preventing overflow) and L42's `axNeed` on that axis. -/
theorem multi_ob_bound (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRelR s li np pl)
    (c0 ct l h t0 : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (k : Nat) (hk : k < np.val) (j : Nat) (hj : j < 3) :
    let ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
    u2rs.search.Search.multi_need (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
      (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
        best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  intro ob
  have hca_b := axCoord_bounds j from_p hfrom
  have hcb_b := axCoord_bounds j tl_p htl
  have hrs_b := sglList_boundsR hpr j hj
  have hl_ge : -32 ≤ (l.val[j]!).val := by
    rw [hl j hj]; unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs_b v hv).1)
  have hh_le : (h.val[j]!).val ≤ 31 := by
    rw [hh j hj]; unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs_b v hv).2)
  have hl_le_ca : (l.val[j]!).val ≤ axCoord j from_p := by
    rw [hl j hj]; exact rLo_le_left _ _ _
  have hca_le_h : axCoord j from_p ≤ (h.val[j]!).val := by
    rw [hh j hj]; exact left_le_rHi _ _ _
  have hlh : (l.val[j]!).val ≤ (h.val[j]!).val := by omega
  obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
  obtain ⟨hC_ne, _⟩ := hpr.nodup C hC_mem
  have hC_bit : ∀ p ∈ C, -32 ≤ axCoord j p ∧ axCoord j p ≤ 31 ∧
      (ob.cm.val[j]!).bv.getLsbD (axCoord j p + 32).toNat = true := by
    intro p hp
    obtain ⟨u, hu, hup⟩ := hC_sub p hp
    have hsu := hpr.ob_site_ok k hk u hu
    have hp_lt : p < 131072 := by omega
    have hpb := axCoord_bounds j p hp_lt
    obtain ⟨hm0, hm1, hm2⟩ := (hpr.ob_mask_ok k hk).1 u hu
    unfold cbit at hm0 hm1 hm2
    refine ⟨hpb.1, hpb.2, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hup]; exact hm0
    · rw [← hup]; exact hm1
    · rw [← hup]; exact hm2
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ C := by
    cases C with
    | nil => exact absurd rfl hC_ne
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨hp0_lo, hp0_hi, hp0_bit⟩ := hC_bit p0 hp0
  have hc0_b : -100 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 100 := by
    rw [hc0 j hj]; omega
  have hct_b : -100 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 100 := by
    rw [hct j hj]; omega
  refine WP.spec_mono (multi_need_le_all (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
    (l.val[j]!) (h.val[j]!) (t0.val[j]!) hc0_b hct_b hl_ge hlh hh_le (ht0 j hj)
    (axCoord j p0) hp0_lo hp0_hi hp0_bit) ?_
  intro best hbest
  have hle1000 : best.val ≤ 1000 := by
    have h1 := hbest (axCoord j p0) hp0_lo hp0_hi hp0_bit
    rw [hc0 j hj, hct j hj] at h1
    have h2 : L42.trav (axCoord j from_p) (axCoord j tl_p)
        (min (l.val[j]!).val (axCoord j p0)) (max (h.val[j]!).val (axCoord j p0)) ≤ 1000 :=
      trav_le_1000 _ _ _ _ hca_b hcb_b (by omega) (by omega)
    omega
  have hle_ax : best.val ≤ L42.axNeed (axCoord j) from_p tl_p pl := by
    rw [axNeed_eq]
    have hab := axis_bound (axCoord j) (axCoord j from_p) (axCoord j tl_p) pl
      (sglList (sgR s li.val j) np.val) [(best.val, C.map (axCoord j))]
      (sglList_hrsR hpr j hj)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨C, hC_mem, hC_ne, fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        omega)
      (by
        intro q hq v hv
        simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hp_lo, hp_hi, hp_bit⟩ := hC_bit p hp
        have h1 := hbest (axCoord j p) hp_lo hp_hi hp_bit
        rw [hc0 j hj, hct j hj, hl j hj, hh j hj] at h1
        exact h1)
    exact hab.2 (best.val, C.map (axCoord j)) (by simp)
  exact le_min hle1000 hle_ax

theorem need3_multi_loop0_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRelR s li np pl)
    (c0 ct l h t0 tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (t0.val[j]!).val ≤ (tq.val[j]!).val ∧
      (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi_loop0 s c0 ct l h li np t0 tq 0#usize ⦃ r =>
      ∀ j < 3, (t0.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  unfold u2rs.search.Search.need3_multi_loop0
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (t0.val[j]!).val ≤ (p.1.val[j]!).val ∧
      (p.1.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl))
  · rintro ⟨tq1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0.body
    by_cases ha : a < np
    · simp only [ha, ite_true]
      have ha' : a.val < np.val := by scalar_tac
      have h0 := hpr.hoi0 a.val ha'
      have h1 := hpr.hoi1 a.val ha'
      have hli := hpr.hli
      have hnp := hpr.hnp
      step as ⟨a1, ha1⟩
      step as ⟨i, hi⟩
      have hiv : i.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hi, ha1, ← U2rs.gb s.pend.val li.val hli,
          ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      have hi0 : 0 ≤ i.val := by omega
      step as ⟨oi, hoi⟩
      have hk : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hoi_lt : oi.val < s.obs.length := by
        simp only [alloc.vec.Vec.length]; omega
      step as ⟨o, ho⟩
      have ho_eq : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
        rw [ho, ← U2rs.gb s.obs.val oi.val (by omega), hk]
      split
      · have hmn : ∀ j < 3, u2rs.search.Search.multi_need (o.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
            (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
              best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
          intro j hj
          rw [ho_eq]
          exact multi_ob_bound s li np pl from_p tl_p hfrom htl hpr c0 ct l h t0
            hc0 hct hl hh ht0 a.val ha' j hj
        step with need3_multi_loop0_loop0_spec c0 ct l h t0 tq1 o.cm
          (fun j => min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) hinv hmn as ⟨tq2, htq2⟩
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, htq2, by omega⟩
      · step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [ha, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, htq⟩

theorem need3_multi_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRelR s li np pl)
    (c0 ct l h tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgR s li.val j) np.val))
    (ht0 : ∀ j < 3, (tq.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi s c0 ct l h tq li np ⦃ r =>
      ∀ j < 3, (tq.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ :=
  need3_multi_loop0_spec s li np pl from_p tl_p hfrom htl hpr c0 ct l h tq tq
    hc0 hct hl hh ht0 (fun j hj => ⟨le_refl _, htq j hj⟩)

theorem need3_spec (s : Srch) (from_p : Std.I32) (li np : Std.Usize) (pl : List L42.Ob)
    (hax1d : s.c.ax1d = false)
    (hfrom0 : 0 ≤ from_p.val) (hfrom1 : from_p.val < 131072)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hpr : PendRelR s li np pl) :
    u2rs.search.Search.need3 s from_p li np ⦃ r =>
      r.2 = s ∧ ∀ j < 3,
        0 ≤ (r.1.1.val[j]!).val ∧
        (r.1.1.val[j]!).val ≤ 1000 ∧
        (r.1.1.val[j]!).val ≤ L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl ⦄ := by
  unfold u2rs.search.Search.need3
  let* ⟨i, hi⟩ ← Geometry.cx_spec from_p hfrom0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec from_p hfrom0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec from_p hfrom0 hfrom1
  let* ⟨i3, hi3⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i4, hi4⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i5, hi5⟩ ← Geometry.cz_spec s.tl htl0 htl1
  step with need3_lo_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 as ⟨lo, hlo⟩
  step with need3_hi_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 as ⟨hi_arr, hhi⟩
  step with need3_multi_any_spec s li np hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 as ⟨multi, _⟩
  set c0 := Array.make 3#usize [i, i1, i2]
  set ct := Array.make 3#usize [i3, i4, i5]
  apply WP.spec_bind (need3_loop_spec c0 lo hi_arr (Array.repeat 3#usize 0#i32) (Array.repeat 3#usize 0#i32))
  rintro ⟨l1, h1⟩ hlh
  have hfrom_lt : from_p.val.toNat < 131072 := by omega
  have htl_lt : s.tl.val.toNat < 131072 := by omega
  have hc0_eq : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [c0, Array.make, axCoord, hi]
    · simp [c0, Array.make, axCoord, hi1]
    · simp [c0, Array.make, axCoord, hi2]
  have hct_eq : ∀ j < 3, (ct.val[j]!).val = axCoord j s.tl.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [ct, Array.make, axCoord, hi3]
    · simp [ct, Array.make, axCoord, hi4]
    · simp [ct, Array.make, axCoord, hi5]
  have hl1_eq : ∀ j < 3, (l1.val[j]!).val =
      rLo (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgR s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).1, hlo j hj, hc0_eq j hj, min_comm, ← foldr_min_shift]
    rfl
  have hh1_eq : ∀ j < 3, (h1.val[j]!).val =
      rHi (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgR s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).2, hhi j hj, hc0_eq j hj, max_comm, ← foldr_max_shift]
    rfl
  have hc0_b : ∀ j < 3, -32 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 31 := fun j hj => by
    rw [hc0_eq j hj]; exact axCoord_bounds j _ hfrom_lt
  have hct_b : ∀ j < 3, -32 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 31 := fun j hj => by
    rw [hct_eq j hj]; exact axCoord_bounds j _ htl_lt
  have hl1_b : ∀ j < 3, -32 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hl1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_boundsR hpr j hj
    refine ⟨?_, le_trans (rLo_le_left _ _ _) hca.2⟩
    unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs v hv).1)
  have hh1_b : ∀ j < 3, -32 ≤ (h1.val[j]!).val ∧ (h1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hh1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_boundsR hpr j hj
    refine ⟨le_trans hca.1 (left_le_rHi _ _ _), ?_⟩
    unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs v hv).2)
  step with need3_trav_spec c0 ct l1 h1
    (fun j hj => by have := hc0_b j hj; omega)
    (fun j hj => by have := hct_b j hj; omega)
    (fun j hj => by have := hl1_b j hj; omega)
    (fun j hj => by have := hh1_b j hj; omega) as ⟨tq, htq⟩
  have htq_nonneg : ∀ j < 3, 0 ≤ (tq.val[j]!).val := by
    intro j hj
    rw [htq j hj, hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj]
    exact trav_nonneg _ _ _ _ (rLo_le_left _ _ _) (left_le_rHi _ _ _)
      (rLo_le_right _ _ _) (right_le_rHi _ _ _)
  have htq_le : ∀ j < 3, (tq.val[j]!).val ≤
      min 1000 (L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl) := by
    intro j hj
    rw [htq j hj]
    apply le_min
    · exact trav_le_1000 _ _ _ _ (hc0_b j hj) (hct_b j hj) (hl1_b j hj) (hh1_b j hj)
    · rw [hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj, axNeed_eq]
      exact (axis_bound (axCoord j) (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) pl
        (sglList (sgR s li.val j) np.val) [] (sglList_hrsR hpr j hj)
        (by simp) (by simp) (by simp)).1
  have hax1d' : ¬ (s.c.ax1d = true) := by rw [hax1d]; decide
  by_cases haotm : s.c.aotm = true
  · by_cases hmul : multi = true
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false]
      step with need3_multi_spec s li np pl from_p.val.toNat s.tl.val.toNat
        hfrom_lt htl_lt hpr c0 ct l1 h1 tq hc0_eq hct_eq hl1_eq hh1_eq htq htq_le as ⟨tq1, htq1⟩
      try simp only [WP.spec_ok]
      refine fun j hj => ?_
      have h1 := htq_nonneg j hj
      have h2 := htq1 j hj
      exact ⟨by omega, le_trans h2.2 (min_le_left _ _), le_trans h2.2 (min_le_right _ _)⟩
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj =>
        ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
          le_trans (htq_le j hj) (min_le_right _ _)⟩⟩
  · simp only [haotm, hax1d', Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, fun j hj =>
      ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
        le_trans (htq_le j hj) (min_le_right _ _)⟩⟩

/-- Full WP specification of `aot_ok`: updates only `aot_l`, establishes `AotLow`, characterizes
the boolean return value via `accTest`, and proves that L42 acceptance (`L42.aotOk`) implies
Rust acceptance (`r.1 = true`). -/
theorem aot_ok_spec (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat)
    (a b : Nat) (li nn : Std.Usize) (pl : List L42.Ob)
    (hinv : Inv s) (hrel : Rel s occ st N) (hpr : PendRelR s li nn pl)
    (hax1d : s.c.ax1d = false) (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd : s.hd.val = (a : Int)) (ha : a < 131072)
    (htl : s.tl.val = (b : Int)) (hb : b < 131072) :
    u2rs.search.Search.aot_ok s li nn ⦃ r =>
      (∃ l1, r.2 = { s with aot_l := l1 }) ∧
      AotLow r.2 st.c a b pl ∧
      (r.1 = true ↔ accTest (N : Int) (r.2.aot_l.val[0]!).val
        (r.2.aot_l.val[1]!).val (r.2.aot_l.val[2]!).val) ∧
      (L42.aotOk N st.c a b pl = true → r.1 = true) ⦄ := by
  unfold u2rs.search.Search.aot_ok
  have hhd0 : 0 ≤ s.hd.val := by omega
  have hhd1 : s.hd.val < 131072 := by omega
  have htl0 : 0 ≤ s.tl.val := by omega
  have htl1 : s.tl.val < 131072 := by omega
  have hhd_nat : s.hd.val.toNat = a := by omega
  have htl_nat : s.tl.val.toNat = b := by omega
  apply WP.spec_bind (need3_spec s s.hd li nn pl hax1d hhd0 hhd1 htl0 htl1 hpr)
  rintro ⟨⟨tq, lo, hi⟩, self1⟩ ⟨hself1, htq⟩
  rw [show self1 = s from hself1]
  have hcnt : ∀ j < 3, 0 ≤ (s.cnt.val[j]!).val ∧ (s.cnt.val[j]!).val ≤ 1000 := by
    intro j hj
    have hlen : s.cnt.val.length = 3 := s.cnt.property
    have hj' : j < s.cnt.val.length := by omega
    have h := hinv.cnt_rng j hj'
    rwa [← U2rs.gb s.cnt.val j hj'] at h
  apply WP.spec_bind (aot_ok_loop_spec s tq lo hi (Array.repeat 3#usize 0#i32)
    haotc haotp hhd0 hhd1 htl0 htl1 hcnt (fun j hj => ⟨(htq j hj).1, (htq j hj).2.1⟩))
  rintro ⟨self2, l1⟩ ⟨hself2, hl1⟩
  rw [show self2 = s from hself2]
  have ll1 : l1.val.length = 3 := l1.property
  have hl1_props : ∀ j < 3, 0 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 2002 ∧
      (l1.val[j]!).val % 2 = 0 ∧ (s.cnt.val[j]!).val ≤ (l1.val[j]!).val := by
    intro j hj
    rw [hl1 j hj]
    have h1 := hcnt j hj
    have h2 := htq j hj
    have h2_0 : 0 ≤ (tq.val[j]!).val := h2.1
    have h2_1 : (tq.val[j]!).val ≤ 1000 := h2.2.1
    unfold L42.evenUp
    omega
  step as ⟨z, hz⟩
  have hzv : z.val = (l1.val[2]!).val := by rw [hz, U2rs.gb _ _ (by scalar_tac)]
  step as ⟨i, hi_eq⟩
  have hiv : i.val = (l1.val[1]!).val := by rw [hi_eq, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i z as ⟨y, hy⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (l1.val[0]!).val := by rw [hi1, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i1 y as ⟨x, hx⟩
  have h0 := hl1_props 0 (by omega)
  have h1 := hl1_props 1 (by omega)
  have h2 := hl1_props 2 (by omega)
  have hz_rng : 0 ≤ z.val ∧ z.val ≤ 2002 := by omega
  have hy_rng : 0 ≤ y.val ∧ y.val ≤ 2002 := by omega
  have hx_rng : 0 ≤ x.val ∧ x.val ≤ 2002 := by omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  try simp only [WP.spec_ok]
  have hL0 : (l1.val[0]!).val ≤ L42.evenUp ((st.c.x : Int) + L42.axNeed L42.cx a b pl) := by
    rw [hl1 0 (by omega), hrel.cx]
    have ht := (htq 0 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL1 : (l1.val[1]!).val ≤ L42.evenUp ((st.c.y : Int) + L42.axNeed L42.cy a b pl) := by
    rw [hl1 1 (by omega), hrel.cy]
    have ht := (htq 1 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL2 : (l1.val[2]!).val ≤ L42.evenUp ((st.c.z : Int) + L42.axNeed L42.cz a b pl) := by
    rw [hl1 2 (by omega), hrel.cz]
    have ht := (htq 2 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hi3_val : i3.val =
      max (l1.val[0]!).val (max (l1.val[1]!).val (l1.val[2]!).val) +
      max (l1.val[1]!).val (l1.val[2]!).val + (l1.val[2]!).val := by
    omega
  have hiff : (decide (i3.val ≤ s.c.n.val)) = true ↔
      accTest (N : Int) (l1.val[0]!).val (l1.val[1]!).val (l1.val[2]!).val := by
    unfold accTest
    have hN := hrel.hN
    rw [decide_eq_true_eq]
    omega
  refine ⟨⟨l1, rfl⟩, ⟨fun j hj => ⟨(hl1_props j hj).1, (hl1_props j hj).2.2.1, (hl1_props j hj).2.2.2⟩,
    hL0, hL1, hL2⟩, ?_, fun haot => ?_⟩
  · have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff
  · have hacc := accTest_of_le hL0 hL1 hL2 ((aotOk_iff N st.c a b pl).mp haot)
    have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff.mpr hacc


/-- the gap vertex of a `RayOb` supplies the field `PendRelR.ray` -/
theorem ray_site {w : List Nat} {H T : Nat} {ob : u2rs.search.Ob} (h : U2rs.Tau.RayOb w H T ob) :
    ∃ m, H < m ∧ m < w.length - T ∧ siteOf ob (L42.SP.Pv w m) ∧
      ∀ j, 1 ≤ j → j < 3 → axCoord j (L42.SP.Pv w m) = (ob.c1.val[j]!).val := by
  obtain ⟨-, m, h1, h2, hs⟩ := h.new
  refine ⟨m, h1, h2, hs, fun j hj1 hj3 => ?_⟩
  obtain ⟨u, hu, hv⟩ := hs
  have hl := h.line u hu
  rw [show (ob.site.val[u]!).val.toNat = L42.SP.Pv w m by omega] at hl
  rcases (show j = 1 ∨ j = 2 by omega) with rfl | rfl
  · rw [h.c1y]; exact hl.1
  · rw [h.c1z]; exact hl.2

end U2rs.AotRay
