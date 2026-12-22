import U2rs.Proofs.Refine.EpGen
import U2rs.Proofs.Refine.WalkLive

/-! # The memo of the walk search is fresh at every walk

Every memo entry has an epoch at most `gh_ep` in every memory that a run can hold (`gwReach_ep`), and `gwalk3_body`
raises the epoch: so no entry of an earlier walk is read (`fresh_atEntries`), the hypothesis `hfresh` of
`WalkDfs.w3_dfsc_root_not_zero`. -/

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace U2rs.Ep
open U2rs.Main

/-- no entry is newer than the epoch -/
def Le (x : Srch) : Prop := ∀ i < x.gw.gct.val.length, (x.gw.gct.val[i]!).ep.val ≤ x.gw.gh_ep.val

/-- no entry is of the epoch -/
def Fresh (x : Srch) : Prop := ∀ i < x.gw.gct.val.length, (x.gw.gct.val[i]!).ep ≠ x.gw.gh_ep

theorem le_cl : Cl Le := by
  intro a b ha hb
  unfold H at hb; simp only [Prod.mk.injEq] at hb
  unfold Le; rw [hb.1, hb.2]; exact ha

theorem fresh_cl : Cl Fresh := by
  intro a b ha hb
  unfold H at hb; simp only [Prod.mk.injEq] at hb
  unfold Fresh; rw [hb.1, hb.2]; exact ha

theorem le_clm : ClM Le := by
  intro s s' i x hs hx he j hj
  simp only [Prod.mk.injEq] at he
  rw [he.1] at hj ⊢
  rw [he.2]
  rw [alloc.vec.Vec.set_val_eq] at hj ⊢
  rw [List.length_set] at hj
  by_cases hij : j = i.val
  · rw [hij] at hj ⊢
    rw [gsetv _ _ _ _ hj, if_pos rfl, hx]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hij e.symm), ← List.getElem!_eq_getElem?_getD]
    exact hs j hj

/-- raising the epoch -/
theorem raise {s s' : Srch} {i4 : Std.U32} (h : Le s) (h4 : s.gw.gh_ep.val < i4.val)
    (e : (s'.gw.gct, s'.gw.gh_ep) = (s.gw.gct, i4)) : Le s' ∧ Fresh s' := by
  simp only [Prod.mk.injEq] at e
  constructor
  · intro i hi; rw [e.1] at hi ⊢; rw [e.2]; exact le_trans (h i hi) (le_of_lt h4)
  · intro i hi hc; rw [e.1] at hi hc; rw [e.2] at hc
    have := h i hi; rw [hc] at this; omega

theorem uadd32 {p q : Std.U32} (h : p + 1#u32 = Aeneas.Std.Result.ok q) : q.val = p.val + 1 := by
  have := UScalar.add_equiv p 1#u32
  rw [h] at this
  exact this.2.1

/-- the new epoch of `gwalk3_body` -/
theorem ep_raised {g : u2rs.gw3.Gw} {i2 i3 i4 : Std.U32} {v2 : alloc.vec.Vec Std.U64}
    (h2 : g.gh_ep + 1#u32 = Aeneas.Std.Result.ok i2)
    (h4 : (if i3 = 0#u32 then do
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut g.ghh)
            let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
            let i5 ← i2 + 1#u32
            ok (i5, deref_mut_back s1)
          else ok (i2, g.ghh)) = Aeneas.Std.Result.ok (i4, v2)) : g.gh_ep.val < i4.val := by
  have e2 := uadd32 h2
  split at h4
  · obtain ⟨⟨s, b⟩, -, h4⟩ := ok_bind_inv h4
    obtain ⟨s1, -, h4⟩ := ok_bind_inv h4
    obtain ⟨i5, h5, h4⟩ := ok_bind_inv h4
    have h' := Aeneas.Std.Result.ok_injective h4
    rw [Prod.mk.injEq] at h'
    have := uadd32 h5
    rw [← h'.1]; omega
  · have h' := Aeneas.Std.Result.ok_injective h4
    rw [Prod.mk.injEq] at h'
    rw [← h'.1]; omega

theorem ghInit_le {s : Srch} {v : alloc.vec.Vec Std.U64} {v1 : alloc.vec.Vec search.XE} (h : Le s)
    (hv : WalkDfs.ghInit s = Aeneas.Std.Result.ok (v, v1)) :
    ∀ i < v1.val.length, (v1.val[i]!).ep.val ≤ s.gw.gh_ep.val := by
  unfold WalkDfs.ghInit at hv
  obtain ⟨b, -, hv⟩ := ok_bind_inv hv
  split at hv
  · obtain ⟨i, -, hv⟩ := ok_bind_inv hv
    obtain ⟨i1, -, hv⟩ := ok_bind_inv hv
    obtain ⟨v2, -, hv⟩ := ok_bind_inv hv
    obtain ⟨v3, h3, hv⟩ := ok_bind_inv hv
    have h' := Aeneas.Std.Result.ok_injective hv
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]
    intro j hj
    have e : v3.val = List.replicate i.val { ep := 0#u32, key := 0#u32, dm := 0#u32 } := by
      exact (Refine.ok_post' (alloc.vec.from_elem_global_spec search.XE.Insts.CoreCloneClone _ i rfl) h3).1
    rw [e] at hj ⊢
    rw [List.length_replicate] at hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
    simp
  · have h' := Aeneas.Std.Result.ok_injective hv
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]; exact h

theorem body_le (self : Srch) (r1 : Std.I32) (li nn : Std.Usize) (h_self : Le self) :
    G (Kp.K Le) (gw3.Search.gwalk3_body self r1 li nn) := by
  unfold gw3.Search.gwalk3_body
  have key : ∀ (x : Srch) (tt : Std.Usize) (used_loop : Std.Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64),
      Le x → G (Kp.K (α := Bool × Srch) Le) ((do
      let ((status, m, k, raypend), self1) ← u2rs.gw3.Search.gw_collect x r1 li nn
      if status = 1#i32 then ok (false, self1)
      else if status = 2#i32 then ok (true, self1)
      else
        let (kk, self2) ← u2rs.gw3.Search.gw_dominate self1 k
        let i2 ← self2.gw.gh_ep + 1#u32
        let i3 ← lift (i2 &&& 16777215#u32)
        let (i4, v2) ←
          if i3 = 0#u32 then do
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self2.gw.ghh)
            let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
            let i5 ← i2 + 1#u32
            ok (i5, deref_mut_back s1)
          else ok (i2, self2.gw.ghh)
        let i5 ← 1#u32 <<< kk
        let i6 ← i5 - 1#u32
        let i7 ← u2rs.cfg.cx self2.tl
        let i8 ← u2rs.cfg.cy self2.tl
        let i9 ← u2rs.cfg.cz self2.tl
        let used ← used_loop self2.gw.keep kk 0#u64 0#usize
        let (b1, self3) ← u2rs.gw3.Search.gw_entries
          { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
        if b1 then ok (true, self3)
        else
          let self4 ← u2rs.gw3.Search.gw_sites self3 m kk used
          u2rs.gw3.Search.gw_finish self4 r1 tt kk raypend) : Result (Bool × Srch)) := by
    intro x tt used_loop hx
    refine G.bind (gw3_Search_gw_collect_k le_cl _ _ _ _ hx) ?_
    rintro ⟨⟨status, m, k, raypend⟩, self1⟩ ⟨-, hs1⟩
    replace hs1 : Le self1 := hs1
    refine G.ite (G.ok ⟨trivial, hs1⟩) (G.ite (G.ok ⟨trivial, hs1⟩) ?_)
    refine G.bind (gw3_Search_gw_dominate_k le_cl _ _ hs1) ?_
    rintro ⟨kk, self2⟩ ⟨-, hs2⟩
    replace hs2 : Le self2 := hs2
    refine G.pure (fun i2 h2 => ?_)
    refine G.pure (fun i3 _ => ?_)
    refine G.pure ?_
    rintro ⟨i4, v2⟩ h4
    have hup := ep_raised h2 h4
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.bind (gw3_Search_gw_entries_k le_cl _ (raise hs2 hup rfl).1) ?_
    rintro ⟨b1, self3⟩ ⟨-, hs3⟩
    replace hs3 : Le self3 := hs3
    refine G.ite (G.ok ⟨trivial, hs3⟩) ?_
    refine G.bind (gw3_Search_gw_sites_k le_cl self3 m kk _ hs3) (fun self4 hs4 => ?_)
    exact gw3_Search_gw_finish_k le_cl le_clm self4 r1 tt kk raypend hs4
  refine G.pure (fun b hb0 => ?_)
  refine G.pure ?_
  rintro ⟨v, v1⟩ hv
  have hinit : WalkDfs.ghInit self = Aeneas.Std.Result.ok (v, v1) := by
    unfold WalkDfs.ghInit
    rw [hb0, bind_ok]; exact hv
  have hv1 := ghInit_le h_self hinit
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun tt _ => ?_)
  have hb : ∀ (x : Srch), (x.gw.gct, x.gw.gh_ep) = (v1, self.gw.gh_ep) → Le x := by
    intro x hx
    simp only [Prod.mk.injEq] at hx
    unfold Le; rw [hx.1, hx.2]; exact hv1
  refine G.ite (G.ite ?_ ?_) ?_
  · refine G.pure (fun _ _ => ?_)
    refine G.ite ?_ ?_
    · refine G.bind (gw3_Search_wit_genuine_k le_cl _ _ _ _ _ _ _ (hb _ rfl)) ?_
      rintro ⟨b1, self1⟩ ⟨-, hs1⟩
      replace hs1 : Le self1 := hs1
      refine G.ite ?_ (key self1 tt _ hs1)
      refine G.pure (fun _ _ => ?_)
      refine G.bind (Q := Le) (gw3_Search_copy_walk_from_cand_k le_cl _ tt (le_cl self1 _ hs1 rfl)) (fun self2 hs2 => ?_)
      exact G.ok ⟨trivial, (le_cl self2 _ hs2 rfl)⟩
    · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)

theorem gwalk3_le (self : Srch) (r1 : Std.I32) (li nn : Std.Usize) (h : Le self) :
    G (Kp.K Le) (gw3.Search.gwalk3 self r1 li nn) := by
  have hb := body_le self r1 li nn h
  have hR := le_cl
  unfold gw3.Search.gwalk3
  generalize Le = R at hb hR h ⊢
  frm R (first
    | (refine G.bind hb (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gwalk3_loop_k hR _ _ (by (kk; done))) (fun _ _ => ?_)))

end U2rs.Ep

namespace U2rs.Refine
open U2rs.Main

/-- in every memory that a run can hold, no memo entry is newer than the epoch -/
theorem gwReach_ep {g : u2rs.gw3.Gw} (h : GwReach g) :
    ∀ i < g.gct.val.length, (g.gct.val[i]!).ep.val ≤ g.gh_ep.val := by
  induction h with
  | new h =>
    unfold u2rs.gw3.Gw.new at h
    iterate 12 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
    rw [← Aeneas.Std.Result.ok_injective h]
    intro i hi
    exact absurd hi (by simp [alloc.vec.Vec.new])
  | mark _ _ ih => exact ih
  | cand _ _ _ _ _ ih => exact ih
  | walk _ _ hw ih => exact (Ep.gwalk3_le _ _ _ _ ih _ hw).2

/-- **the memo is fresh when the tables of a walk are made** -/
theorem fresh_atEntries {s x : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray : Bool} (hg : GwReach s.gw)
    (h : WalkDfs.AtEntries s r1 li nn m ray kk x) : Ep.Fresh x := by
  obtain ⟨s_in, status, k, s1, s2, hE, hc, -, hd, hp⟩ := h
  have base : ∀ sb, WalkDfs.Base s sb → Ep.Le sb := by
    rintro sb ⟨v, v1, i, hv, -, rfl⟩; exact Ep.ghInit_le (gwReach_ep hg) hv
  have a : Ep.Le s_in := by
    rcases hE with h | ⟨sb, hb, hw⟩
    · exact base _ h
    · exact (Ep.gw3_Search_wit_genuine_k Ep.le_cl sb _ _ _ _ _ _ (base sb hb) _ hw).2
  have a1 : Ep.Le s1 := (Ep.gw3_Search_gw_collect_k Ep.le_cl s_in _ _ _ a _ hc).2
  have a2 : Ep.Le s2 := (Ep.gw3_Search_gw_dominate_k Ep.le_cl s1 _ a1 _ hd).2
  unfold WalkDfs.prep at hp
  obtain ⟨i2, h2, hp⟩ := ok_bind_inv hp
  obtain ⟨i3, -, hp⟩ := ok_bind_inv hp
  obtain ⟨⟨i4, v2⟩, h4, hp⟩ := ok_bind_inv hp
  have hup := Ep.ep_raised h2 h4
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  rw [← Aeneas.Std.Result.ok_injective hp]
  exact (Ep.raise a2 hup rfl).2

/-- and still fresh when `gw_finish` starts -/
theorem fresh_finish {s s2 s3 s4 : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray b : Bool} {used : Std.U64} (hg : GwReach s.gw)
    (h : WalkDfs.AtEntries s r1 li nn m ray kk s2) (h3 : u2rs.gw3.Search.gw_entries s2 = ok (b, s3))
    (h4 : u2rs.gw3.Search.gw_sites s3 m kk used = ok s4) : Ep.Fresh s4 := by
  have a := (Ep.gw3_Search_gw_entries_k Ep.fresh_cl s2 (fresh_atEntries hg h) _ h3).2
  exact Ep.gw3_Search_gw_sites_k Ep.fresh_cl s3 m kk used a _ h4

end U2rs.Refine
