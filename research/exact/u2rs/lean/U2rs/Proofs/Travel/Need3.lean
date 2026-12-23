import U2rs.Proofs.Travel.Pre1
/-! # `need3` at the node of a representative word, the ray obligation of `-tauax` included

`need3_gap_spec`: without `-ax1d`, the travel need that `need3` returns on an axis is at most the letters of
that axis in the gap, and its box corners `lo`, `hi` are levels of the gap. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

/-- every obligation with other than one site has a site that the gap visits: the bit of that vertex is set in
the mask of each axis -/
def MultiOK (s : Srch) (w : List Nat) (H T : Nat) (li np : Std.Usize) : Prop :=
  ∀ k < np.val, (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1 →
    ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ ∀ q < 3,
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cm.val[q]!).bv.getLsbD
        (crd q (vtx w t) + 32).toNat = true

theorem widen_from_q0 (s : Srch) (cnt : Std.Usize) (oi : Std.I32) :
    u2rs.search.Search.widen_from s cnt oi ⦃ q0 => q0.val ≤ 3 ∧
      (q0.val < 3 → cnt.val = 1 ∨ (s.c.tauax = true ∧ oi = s.rayidx ∧ 1 ≤ q0.val)) ⦄ := by
  unfold u2rs.search.Search.widen_from
  split
  · rename_i h1
    rw [WP.spec_ok]
    exact ⟨by simp, fun _ => Or.inl (by rw [h1]; simp)⟩
  · split
    · rename_i htx
      split
      · rename_i h2
        rw [WP.spec_ok]
        exact ⟨by simp, fun _ => Or.inr ⟨htx, h2, by simp⟩⟩
      · rw [WP.spec_ok]
        exact ⟨by simp, fun h => absurd h (by simp)⟩
    · rw [WP.spec_ok]
      exact ⟨by simp, fun h => absurd h (by simp)⟩

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

/-- the coordinates of the tail end as an array -/
def TailArr (w : List Nat) (T : Nat) (a : Array Std.I32 3#usize) : Prop :=
  ∀ q < 3, (a.val[q]!).val = crd q (vtx w (w.length - T))

theorem tail_coords (i i1 i2 : Std.I32) (h0 : i.val = cx s.tl.val.toNat) (h1 : i1.val = cy s.tl.val.toNat)
    (h2 : i2.val = cz s.tl.val.toNat) : TailArr w T (Array.make 3#usize [i, i1, i2]) := by
  intro q hq
  have := hN.gap
  rw [← hN.axCoord_Pv (by omega : w.length - T ≤ w.length) hq, ← hN.tl_nat]
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, h0]
  · simp [Array.make, axCoord, h1]
  · simp [Array.make, axCoord, h2]

omit hN in
theorem c1_level {li np : Std.Usize} (hp : PreOK s w H T li np) {k : Nat} (hk : k < np.val) {q0 q : Nat}
    (h : q0 < 3 → (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 ∨
      (s.c.tauax = true ∧ (s.pend.val[li.val]!).val[k]! = s.rayidx ∧ 1 ≤ q0))
    (hq : q < 3) (hle : q0 ≤ q) :
    GapLevel w H T q ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[q]!).val := by
  rcases h (by omega) with h1 | ⟨h1, h2, h3⟩
  · exact hp.single k hk h1 q hq
  · exact hp.ray k hk h1 h2 q hq (by omega)

/-- the lower corner of the box is made of levels of the gap, at or below the tail end -/
theorem need3_lo_gap (li np : Std.Usize) (hp : PreOK s w H T li np) :
    u2rs.search.Search.need3_lo s li np ⦃ r => ∀ q < 3,
      GapLevel w H T q (r.val[q]!).val ∧ (r.val[q]!).val ≤ crd q (vtx w (w.length - T)) ⦄ := by
  unfold u2rs.search.Search.need3_lo
  have htl := hN.tl0
  have hgap := hN.gap
  step with Geometry.cx_spec s.tl htl.1 as ⟨i, hi⟩
  step with Geometry.cy_spec s.tl htl.1 as ⟨i1, hi1⟩
  step with Geometry.cz_spec s.tl htl.1 htl.2 as ⟨i2, hi2⟩
  set lo := Array.make 3#usize [i, i1, i2] with hlod
  have hlo := tail_coords hN i i1 i2 hi hi1 hi2
  rw [← hlod] at hlo
  have init : ∀ q < 3, GapLevel w H T q (lo.val[q]!).val ∧ (lo.val[q]!).val ≤ crd q (vtx w (w.length - T)) :=
    fun q hq => by
      rw [hlo q hq]
      exact ⟨⟨w.length - T, by omega, le_refl _, rfl⟩, le_refl _⟩
  unfold u2rs.search.Search.need3_lo_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ q < 3,
      GapLevel w H T q (p.1.val[q]!).val ∧ (p.1.val[q]!).val ≤ crd q (vtx w (w.length - T)))
  · rintro ⟨lo1, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv ⊢
    unfold u2rs.search.Search.need3_lo_loop.body
    by_cases hlt : a < np
    · simp only [hlt, ite_true]
      have hk : a.val < np.val := by scalar_tac
      have hli : li.val < s.pend.val.length := hp.hli
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
      intro row hrow
      have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
      have lrow : row.val.length = 224 := row.property
      have hnp := hp.hnp
      have hka : a.val < row.val.length := by omega
      apply WP.spec_bind (Array.index_usize_spec row a (by scalar_tac))
      intro oi hoi
      have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka, hoi]
      have h0 := hp.hoi0 _ hk
      have h1 := hp.hoi1 _ hk
      rw [eoi] at h0 h1
      have hco := fun q0 h q hq hle => c1_level (H := H) (T := T) (w := w) hp hk (q0 := q0) (q := q) h hq hle
      rw [eoi] at hco
      apply WP.spec_bind (hcast_usize oi h0)
      intro i11 hi11'
      have hi11 : i11.val = oi.val.toNat := by rw [← hi11', Int.toNat_natCast]
      have ho : i11.val < s.obs.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i11 (by simpa [alloc.vec.Vec.length] using ho))
      intro ob hob
      have eob : s.obs.val[oi.val.toNat]! = ob := by rw [← hi11, U2rs.gb _ _ ho, hob]
      apply WP.spec_bind (hcast_usize oi h0)
      intro i12 hi12'
      have hi12 : i12.val = oi.val.toNat := by rw [← hi12', Int.toNat_natCast]
      have ho' : i12.val < s.obs.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i12 (by simpa [alloc.vec.Vec.length] using ho'))
      intro ob' hob'
      have eob' : ob' = ob := by rw [← eob, ← hi12, U2rs.gb _ _ ho', hob']
      rw [eob]  at hco
      refine WP.spec_bind (widen_from_q0 _ ob.cnt oi) ?_
      intro q0 ⟨hq0, hq0'⟩
      unfold u2rs.search.Search.widen_lo
      rw [eob']
      apply WP.spec_bind (widen_lo_spec ob.c1 lo1 q0 hq0)
      intro lo2 hlo2
      apply WP.spec_bind (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      intro a' ha'
      rw [WP.spec_ok]
      dsimp only
      have h1u : (1#usize).val = 1 := by simp
      refine ⟨⟨by omega, fun q hq => ?_⟩, by omega⟩
      rw [hlo2 q hq]
      split
      · rename_i hle
        have lev := hco q0.val hq0' q hq hle
        refine ⟨?_, le_trans (min_le_left _ _) (hinv q hq).2⟩
        rcases le_total (lo1.val[q]!).val (ob.c1.val[q]!).val with e | e
        · rw [min_eq_left e]; exact (hinv q hq).1
        · rw [min_eq_right e]; exact lev
      · exact hinv q hq
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, init⟩

theorem need3_hi_gap (li np : Std.Usize) (hp : PreOK s w H T li np) :
    u2rs.search.Search.need3_hi s li np ⦃ r => ∀ q < 3,
      GapLevel w H T q (r.val[q]!).val ∧ crd q (vtx w (w.length - T)) ≤ (r.val[q]!).val ⦄ := by
  unfold u2rs.search.Search.need3_hi
  have htl := hN.tl0
  have hgap := hN.gap
  step with Geometry.cx_spec s.tl htl.1 as ⟨i, hi⟩
  step with Geometry.cy_spec s.tl htl.1 as ⟨i1, hi1⟩
  step with Geometry.cz_spec s.tl htl.1 htl.2 as ⟨i2, hi2⟩
  set lo := Array.make 3#usize [i, i1, i2] with hlod
  have hlo := tail_coords hN i i1 i2 hi hi1 hi2
  rw [← hlod] at hlo
  have init : ∀ q < 3, GapLevel w H T q (lo.val[q]!).val ∧ crd q (vtx w (w.length - T)) ≤ (lo.val[q]!).val :=
    fun q hq => by
      rw [hlo q hq]
      exact ⟨⟨w.length - T, by omega, le_refl _, rfl⟩, le_refl _⟩
  unfold u2rs.search.Search.need3_hi_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ q < 3,
      GapLevel w H T q (p.1.val[q]!).val ∧ crd q (vtx w (w.length - T)) ≤ (p.1.val[q]!).val)
  · rintro ⟨lo1, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv ⊢
    unfold u2rs.search.Search.need3_hi_loop.body
    by_cases hlt : a < np
    · simp only [hlt, ite_true]
      have hk : a.val < np.val := by scalar_tac
      have hli : li.val < s.pend.val.length := hp.hli
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
      intro row hrow
      have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
      have lrow : row.val.length = 224 := row.property
      have hnp := hp.hnp
      have hka : a.val < row.val.length := by omega
      apply WP.spec_bind (Array.index_usize_spec row a (by scalar_tac))
      intro oi hoi
      have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka, hoi]
      have h0 := hp.hoi0 _ hk
      have h1 := hp.hoi1 _ hk
      rw [eoi] at h0 h1
      have hco := fun q0 h q hq hle => c1_level (H := H) (T := T) (w := w) hp hk (q0 := q0) (q := q) h hq hle
      rw [eoi] at hco
      apply WP.spec_bind (hcast_usize oi h0)
      intro i11 hi11'
      have hi11 : i11.val = oi.val.toNat := by rw [← hi11', Int.toNat_natCast]
      have ho : i11.val < s.obs.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i11 (by simpa [alloc.vec.Vec.length] using ho))
      intro ob hob
      have eob : s.obs.val[oi.val.toNat]! = ob := by rw [← hi11, U2rs.gb _ _ ho, hob]
      apply WP.spec_bind (hcast_usize oi h0)
      intro i12 hi12'
      have hi12 : i12.val = oi.val.toNat := by rw [← hi12', Int.toNat_natCast]
      have ho' : i12.val < s.obs.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i12 (by simpa [alloc.vec.Vec.length] using ho'))
      intro ob' hob'
      have eob' : ob' = ob := by rw [← eob, ← hi12, U2rs.gb _ _ ho', hob']
      rw [eob]  at hco
      refine WP.spec_bind (widen_from_q0 _ ob.cnt oi) ?_
      intro q0 ⟨hq0, hq0'⟩
      unfold u2rs.search.Search.widen_hi
      rw [eob']
      apply WP.spec_bind (widen_hi_spec ob.c1 lo1 q0 hq0)
      intro lo2 hlo2
      apply WP.spec_bind (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
      intro a' ha'
      rw [WP.spec_ok]
      dsimp only
      have h1u : (1#usize).val = 1 := by simp
      refine ⟨⟨by omega, fun q hq => ?_⟩, by omega⟩
      rw [hlo2 q hq]
      split
      · rename_i hle
        have lev := hco q0.val hq0' q hq hle
        refine ⟨?_, le_trans (hinv q hq).2 (le_max_left _ _)⟩
        rcases le_total (lo1.val[q]!).val (ob.c1.val[q]!).val with e | e
        · rw [max_eq_right e]; exact lev
        · rw [max_eq_left e]; exact (hinv q hq).1
      · exact hinv q hq
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, init⟩

/-- the levels of a node lie in the site window -/
theorem TNode.crd_bnd {t q : Nat} (ht : t ≤ w.length) (hq : q < 3) :
    -30 ≤ crd q (vtx w t) ∧ crd q (vtx w t) ≤ 30 := by
  have := hN.inB ht
  unfold InB at this
  unfold crd
  split
  · omega
  · split <;> omega

theorem TNode.gapLevel_bnd {q : Nat} (hq : q < 3) {v : Int} (h : GapLevel w H T q v) : -30 ≤ v ∧ v ≤ 30 := by
  obtain ⟨t, _, ht, rfl⟩ := h
  exact hN.crd_bnd (by omega) hq

/-- the box handed to the multi-site bound: the two ends and the levels `l`, `h` of the gap around them -/
structure Box (w : List Nat) (H T : Nat) (c0 ct l h : Array Std.I32 3#usize) : Prop where
  h0 : ∀ q < 3, (c0.val[q]!).val = crd q (vtx w H)
  ht : ∀ q < 3, (ct.val[q]!).val = crd q (vtx w (w.length - T))
  hl : ∀ q < 3, GapLevel w H T q (l.val[q]!).val
  hh : ∀ q < 3, GapLevel w H T q (h.val[q]!).val
  l0 : ∀ q < 3, (l.val[q]!).val ≤ (c0.val[q]!).val
  h0' : ∀ q < 3, (c0.val[q]!).val ≤ (h.val[q]!).val
  lt : ∀ q < 3, (l.val[q]!).val ≤ (ct.val[q]!).val
  ht' : ∀ q < 3, (ct.val[q]!).val ≤ (h.val[q]!).val

theorem box_trav {c0 ct l h : Array Std.I32 3#usize} (b : Box w H T c0 ct l h) {q : Nat} (hq : q < 3)
    {v : Int} (hv : GapLevel w H T q v) :
    L42.trav (c0.val[q]!).val (ct.val[q]!).val (min (l.val[q]!).val v) (max (h.val[q]!).val v)
      ≤ gq w H T q := by
  have a := b.l0 q hq
  have a' := b.h0' q hq
  have c := b.lt q hq
  have c' := b.ht' q hq
  have e0 := b.h0 q hq
  have et := b.ht q hq
  have hlm : GapLevel w H T q (min (l.val[q]!).val v) := by
    rcases le_total (l.val[q]!).val v with e | e
    · rw [min_eq_left e]; exact b.hl q hq
    · rw [min_eq_right e]; exact hv
  have hhm : GapLevel w H T q (max (h.val[q]!).val v) := by
    rcases le_total (h.val[q]!).val v with e | e
    · rw [max_eq_right e]; exact hv
    · rw [max_eq_left e]; exact b.hh q hq
  rw [e0, et]
  exact hN.trav_le_gap hq hlm hhm (by rw [← e0]; exact le_trans (min_le_left _ _) a)
    (by rw [← e0]; exact le_trans a' (le_max_left _ _))
    (by rw [← et]; exact le_trans (min_le_left _ _) c)
    (by rw [← et]; exact le_trans c' (le_max_left _ _))

theorem need3_multi_gap (li np : Std.Usize) (hp : PreOK s w H T li np) (hm : MultiOK s w H T li np)
    (c0 ct l h t0 : Array Std.I32 3#usize) (b : Box w H T c0 ct l h)
    (ht0 : ∀ q < 3, (t0.val[q]!).val =
      L42.trav (c0.val[q]!).val (ct.val[q]!).val (l.val[q]!).val (h.val[q]!).val)
    (htq : ∀ q < 3, (t0.val[q]!).val ≤ gq w H T q) :
    u2rs.search.Search.need3_multi s c0 ct l h t0 li np ⦃ r =>
      ∀ q < 3, (t0.val[q]!).val ≤ (r.val[q]!).val ∧ (r.val[q]!).val ≤ gq w H T q ⦄ := by
  have hgap := hN.gap
  unfold u2rs.search.Search.need3_multi u2rs.search.Search.need3_multi_loop0
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ q < 3, (t0.val[q]!).val ≤ (p.1.val[q]!).val ∧
      (p.1.val[q]!).val ≤ gq w H T q)
  · rintro ⟨tq1, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0.body
    by_cases hlt : a < np
    · simp only [hlt, ite_true]
      have hk : a.val < np.val := by scalar_tac
      have hli : li.val < s.pend.val.length := hp.hli
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
      intro row hrow
      have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
      have lrow : row.val.length = 224 := row.property
      have hnp := hp.hnp
      have hka : a.val < row.val.length := by omega
      apply WP.spec_bind (Array.index_usize_spec row a (by scalar_tac))
      intro oi hoi
      have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka, hoi]
      have h0 := hp.hoi0 _ hk
      have h1 := hp.hoi1 _ hk
      have hmk := hm _ hk
      rw [eoi] at h0 h1 hmk
      apply WP.spec_bind (hcast_usize oi h0)
      intro i11 hi11'
      have hi11 : i11.val = oi.val.toNat := by rw [← hi11', Int.toNat_natCast]
      have ho : i11.val < s.obs.val.length := by omega
      apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i11 (by simpa [alloc.vec.Vec.length] using ho))
      intro ob hob
      have eob : s.obs.val[oi.val.toNat]! = ob := by rw [← hi11, U2rs.gb _ _ ho, hob]
      rw [eob] at hmk
      split
      · rename_i hgt
        have hne : ob.cnt.val ≠ 1 := by scalar_tac
        obtain ⟨t, t1, t2, tb⟩ := hmk hne
        have hmn : ∀ q < 3, u2rs.search.Search.multi_need (ob.cm.val[q]!) (c0.val[q]!) (ct.val[q]!)
            (l.val[q]!) (h.val[q]!) (t0.val[q]!) ⦃ best => best.val ≤ gq w H T q ⦄ := by
          intro q hq
          have hv : GapLevel w H T q (crd q (vtx w t)) := ⟨t, t1, t2, rfl⟩
          have vb := hN.gapLevel_bnd hq hv
          have lb := hN.gapLevel_bnd hq (b.hl q hq)
          have hb := hN.gapLevel_bnd hq (b.hh q hq)
          have c0b := hN.crd_bnd (t := H) (by omega) hq
          rw [← b.h0 q hq] at c0b
          have ctb := hN.crd_bnd (t := w.length - T) (by omega) hq
          rw [← b.ht q hq] at ctb
          have := b.l0 q hq
          have := b.h0' q hq
          refine WP.spec_mono (multi_need_le _ _ _ _ _ _ (by omega) (by omega) (by omega) (by omega)
            (by omega) (ht0 q hq) (crd q (vtx w t)) (by omega) (by omega) (tb q hq)) ?_
          intro best hbest
          exact le_trans hbest (box_trav hN b hq hv)
        step with need3_multi_loop0_loop0_spec c0 ct l h t0 tq1 ob.cm (gq w H T) hinv hmn as ⟨tq2, htq2⟩
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, htq2, by omega⟩
      · step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, fun q hq => ⟨le_refl _, htq q hq⟩⟩

/-- what `need3` from the head end gives at the node: `lo`, `hi` around the tail end, levels of the gap -/
def Corners (w : List Nat) (H T : Nat) (lo hi : Array Std.I32 3#usize) : Prop :=
  ∀ q < 3, GapLevel w H T q (lo.val[q]!).val ∧ GapLevel w H T q (hi.val[q]!).val ∧
    (lo.val[q]!).val ≤ crd q (vtx w (w.length - T)) ∧ crd q (vtx w (w.length - T)) ≤ (hi.val[q]!).val

/-- **`need3`**, with the `-ax1d` branch as the hypothesis `hax1` (proved in `Ax1d.lean`). -/
theorem need3_gap_spec (li np : Std.Usize) (hp : PreOK s w H T li np) (hm : MultiOK s w H T li np)
    (hax1 : s.c.ax1d = true → ∀ (c0 ct l h tq : Array Std.I32 3#usize), Box w H T c0 ct l h →
      (∀ q < 3, 0 ≤ (tq.val[q]!).val ∧ (tq.val[q]!).val ≤ gq w H T q) →
      u2rs.search.Search.need3_ax1d s c0 ct l h tq li np ⦃ r => (∃ d, r.2 = { s with scr := d }) ∧
        ∀ q < 3, 0 ≤ (r.1.val[q]!).val ∧ (r.1.val[q]!).val ≤ gq w H T q ⦄) :
    u2rs.search.Search.need3 s s.hd li np ⦃ r => (∃ d, r.2 = { s with scr := d }) ∧ Corners w H T r.1.2.1 r.1.2.2 ∧
      ∀ q < 3, 0 ≤ (r.1.1.val[q]!).val ∧ (r.1.1.val[q]!).val ≤ gq w H T q ⦄ := by
  unfold u2rs.search.Search.need3
  have hhd := hN.hd0
  have htl := hN.tl0
  have hgap := hN.gap
  step with Geometry.cx_spec s.hd hhd.1 as ⟨i, hi⟩
  step with Geometry.cy_spec s.hd hhd.1 as ⟨i1, hi1⟩
  step with Geometry.cz_spec s.hd hhd.1 hhd.2 as ⟨i2, hi2⟩
  step with Geometry.cx_spec s.tl htl.1 as ⟨i3, hi3⟩
  step with Geometry.cy_spec s.tl htl.1 as ⟨i4, hi4⟩
  step with Geometry.cz_spec s.tl htl.1 htl.2 as ⟨i5, hi5⟩
  apply WP.spec_bind (need3_lo_gap hN li np hp)
  intro lo hlo
  apply WP.spec_bind (need3_hi_gap hN li np hp)
  intro hi_ hhi
  apply WP.spec_bind (need3_multi_any_spec s li np hp.hli hp.hnp hp.hoi0 hp.hoi1)
  intro multi _
  set c0 := Array.make 3#usize [i, i1, i2] with hc0d
  set ct := Array.make 3#usize [i3, i4, i5] with hctd
  have hc0 : ∀ q < 3, (c0.val[q]!).val = crd q (vtx w H) := by
    intro q hq
    rw [← hN.axCoord_Pv (by omega : H ≤ w.length) hq, ← hN.hd_nat]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · simp [c0, Array.make, axCoord, hi]
    · simp [c0, Array.make, axCoord, hi1]
    · simp [c0, Array.make, axCoord, hi2]
  have hct : ∀ q < 3, (ct.val[q]!).val = crd q (vtx w (w.length - T)) := by
    have := tail_coords hN i3 i4 i5 hi3 hi4 hi5
    exact this
  apply WP.spec_bind (need3_loop_spec c0 lo hi_ (Array.repeat 3#usize 0#i32) (Array.repeat 3#usize 0#i32))
  rintro ⟨l1, h1⟩ hlh
  dsimp only at hlh ⊢
  have box : Box w H T c0 ct l1 h1 := by
    refine ⟨hc0, hct, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_, fun q hq => ?_,
      fun q hq => ?_⟩
    · rw [(hlh q hq).1]
      rcases le_total (lo.val[q]!).val (c0.val[q]!).val with e | e
      · rw [min_eq_left e]; exact (hlo q hq).1
      · rw [min_eq_right e, hc0 q hq]; exact ⟨H, le_refl _, by omega, rfl⟩
    · rw [(hlh q hq).2]
      rcases le_total (hi_.val[q]!).val (c0.val[q]!).val with e | e
      · rw [max_eq_right e, hc0 q hq]; exact ⟨H, le_refl _, by omega, rfl⟩
      · rw [max_eq_left e]; exact (hhi q hq).1
    · rw [(hlh q hq).1]; exact min_le_right _ _
    · rw [(hlh q hq).2]; exact le_max_right _ _
    · rw [(hlh q hq).1, hct q hq]; exact le_trans (min_le_left _ _) (hlo q hq).2
    · rw [(hlh q hq).2, hct q hq]; exact le_trans (hhi q hq).2 (le_max_left _ _)
  have bnd : ∀ (a : Array Std.I32 3#usize), (∀ q < 3, GapLevel w H T q (a.val[q]!).val) →
      ∀ q < 3, -100 ≤ (a.val[q]!).val ∧ (a.val[q]!).val ≤ 100 := by
    intro a ha q hq
    have := hN.gapLevel_bnd hq (ha q hq)
    omega
  have gc0 : ∀ q < 3, GapLevel w H T q (c0.val[q]!).val := fun q hq => by
    rw [hc0 q hq]; exact ⟨H, le_refl _, by omega, rfl⟩
  have gct : ∀ q < 3, GapLevel w H T q (ct.val[q]!).val := fun q hq => by
    rw [hct q hq]; exact ⟨w.length - T, by omega, le_refl _, rfl⟩
  apply WP.spec_bind (need3_trav_spec c0 ct l1 h1 (bnd _ gc0) (bnd _ gct) (bnd _ box.hl) (bnd _ box.hh))
  intro tq htq
  have htq0 : ∀ q < 3, 0 ≤ (tq.val[q]!).val := by
    intro q hq
    rw [htq q hq]
    have := box.l0 q hq
    have := box.h0' q hq
    have := box.lt q hq
    have := box.ht' q hq
    unfold L42.trav; omega
  have htq1 : ∀ q < 3, (tq.val[q]!).val ≤ gq w H T q := by
    intro q hq
    have key := box_trav hN box hq (gc0 q hq)
    rw [min_eq_left (box.l0 q hq), max_eq_left (box.h0' q hq)] at key
    rw [htq q hq]; exact key
  have corners : Corners w H T lo hi_ := fun q hq =>
    ⟨(hlo q hq).1, (hhi q hq).1, (hlo q hq).2, (hhi q hq).2⟩
  have plain : ∀ q < 3, 0 ≤ (tq.val[q]!).val ∧ (tq.val[q]!).val ≤ gq w H T q :=
    fun q hq => ⟨htq0 q hq, htq1 q hq⟩
  have multiS : u2rs.search.Search.need3_multi s c0 ct l1 h1 tq li np ⦃ r =>
      ∀ q < 3, 0 ≤ (r.val[q]!).val ∧ (r.val[q]!).val ≤ gq w H T q ⦄ :=
    WP.spec_mono (need3_multi_gap hN li np hp hm c0 ct l1 h1 tq box htq htq1)
      (fun r hr q hq => ⟨le_trans (htq0 q hq) (hr q hq).1, (hr q hq).2⟩)
  have same : ∃ d, s = { s with scr := d } := ⟨s.scr, rfl⟩
  by_cases haotm : s.c.aotm = true
  · by_cases hmul : multi = true
    · by_cases hax : s.c.ax1d = true
      · simp only [haotm, hmul, hax, ite_true]
        apply WP.spec_bind (hax1 hax c0 ct l1 h1 tq box plain)
        rintro ⟨tq1, self1⟩ ⟨hs1, htq1'⟩
        dsimp only at hs1 htq1'
        show WP.spec (ok ((tq1, lo, hi_), self1)) _
        rw [WP.spec_ok]
        exact ⟨hs1, corners, htq1'⟩
      · simp only [haotm, hmul, hax, Bool.false_eq_true, ite_true, ite_false]
        apply WP.spec_bind multiS
        intro tq1 htq1'
        rw [WP.spec_ok]
        exact ⟨same, corners, htq1'⟩
    · simp only [haotm, hmul, Bool.false_eq_true, ite_true, ite_false]
      rw [WP.spec_ok]; exact ⟨same, corners, plain⟩
  · simp only [haotm, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨same, corners, plain⟩

end

end U2rs.Travel
