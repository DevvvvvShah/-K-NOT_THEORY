import U2rs.Proofs.Refine.HcWalk
import U2rs.Proofs.Refine.Fresh

/-! # The cache `ghh` of the walk search has no entry of the current epoch at any walk

The `ghh` counterpart of `Refine/Fresh.lean` (which treats the memo `gct`). Every entry has an epoch at most
`gh_ep & 0xffffff` in every memory that a run can hold (`gwReach_hc`), and `gwalk3_body` raises the epoch, clearing
the cache when the low 24 bits wrap (`fresh_hc_atEntries`). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace U2rs.Hc
open U2rs.Main

/-- no entry is newer than the epoch -/
def Le (x : Srch) : Prop :=
  ∀ i < x.gw.ghh.val.length, (x.gw.ghh.val[i]!).val / 2 ^ 40 ≤ x.gw.gh_ep.val &&& 16777215

/-- no entry is of the epoch -/
def Fresh (x : Srch) : Prop :=
  ∀ i < x.gw.ghh.val.length, (x.gw.ghh.val[i]!).val / 2 ^ 40 ≠ x.gw.gh_ep.val &&& 16777215

theorem le_cl : Cl Le := by
  intro a b ha hb
  unfold H at hb; simp only [Prod.mk.injEq] at hb
  unfold Le; rw [hb.1, hb.2]; exact ha

theorem fresh_cl : Cl Fresh := by
  intro a b ha hb
  unfold H at hb; simp only [Prod.mk.injEq] at hb
  unfold Fresh; rw [hb.1, hb.2]; exact ha

theorem le_clh : ClH Le := by
  intro s s' i v hs hv he j hj
  simp only [Prod.mk.injEq] at he
  rw [he.1] at hj ⊢
  rw [he.2]
  rw [alloc.vec.Vec.set_val_eq] at hj ⊢
  rw [List.length_set] at hj
  by_cases hij : j = i.val
  · subst hij
    rw [gsetv _ _ _ _ hj, if_pos rfl, hv]
  · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hij e.symm), ← List.getElem!_eq_getElem?_getD]
    exact hs j hj

theorem mask24 (n : Nat) : n &&& 16777215 = n % 2 ^ 24 := by
  rw [← Nat.and_two_pow_sub_one_eq_mod]

/-- the new epoch and cache of `gwalk3_body`: nothing in the cache is of the new epoch -/
theorem raised {s s' : Srch} {i2 i3 i4 : Std.U32} {v2 : alloc.vec.Vec Std.U64} (h : Le s)
    (h2 : s.gw.gh_ep + 1#u32 = Aeneas.Std.Result.ok i2) (h3 : i3 = i2 &&& 16777215#u32)
    (h4 : (if i3 = 0#u32 then do
            let (s0, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.gw.ghh)
            let s1 ← core.slice.Slice.fill core.clone.CloneU64 s0 0#u64
            let i5 ← i2 + 1#u32
            ok (i5, deref_mut_back s1)
          else ok (i2, s.gw.ghh)) = Aeneas.Std.Result.ok (i4, v2))
    (e : (s'.gw.ghh, s'.gw.gh_ep) = (v2, i4)) : Le s' ∧ Fresh s' := by
  have e2 := Ep.uadd32 h2
  have h3v : i3.val = i2.val % 2 ^ 24 := by
    rw [h3, UScalar.val_and]; exact mask24 _
  simp only [Prod.mk.injEq] at e
  have key : ∀ j < v2.val.length, (v2.val[j]!).val / 2 ^ 40 < i4.val &&& 16777215 := by
    split at h4
    · rename_i h0
      obtain ⟨⟨sl, back⟩, hd, h4⟩ := ok_bind_inv h4
      obtain ⟨s1, hf, h4⟩ := ok_bind_inv h4
      obtain ⟨i5, h5, h4⟩ := ok_bind_inv h4
      have h' := Aeneas.Std.Result.ok_injective h4
      rw [Prod.mk.injEq] at h'
      have e5 := Ep.uadd32 h5
      have hi2 : i2.val % 2 ^ 24 = 0 := by rw [← h3v, h0]; rfl
      have hF := core.slice.Slice.fill.spec core.clone.CloneU64 sl 0#u64
        (by show (ok 0#u64 : Result Std.U64) ⦃ fun v' => v' = 0#u64 ⦄; simp)
      rw [hf] at hF
      obtain ⟨-, hrep⟩ := (WP.spec_ok _).mp hF
      have hv2 : v2.val = s1.val := by
        have hd' := Aeneas.Std.Result.ok_injective hd
        have : back = fun x => (alloc.vec.Vec.deref_mut s.gw.ghh).2 x := by
          have := congrArg Prod.snd hd'
          exact this.symm
        rw [← h'.2, this]
        rfl
      intro j hj
      rw [hv2] at hj ⊢
      rw [hrep] at hj ⊢
      rw [List.length_replicate] at hj
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
      have : i4.val &&& 16777215 = 1 := by rw [mask24, ← h'.1]; omega
      simp [this]
    · rename_i h0
      have h' := Aeneas.Std.Result.ok_injective h4
      rw [Prod.mk.injEq] at h'
      have hne : i2.val % 2 ^ 24 ≠ 0 := by
        intro hz
        exact h0 (UScalar.eq_of_val_eq (by rw [h3v, hz]; rfl))
      intro j hj
      rw [← h'.2] at hj ⊢
      have := h j hj
      rw [mask24] at this
      rw [mask24, ← h'.1]
      omega
  constructor
  · intro j hj; rw [e.1] at hj ⊢; rw [e.2]; exact le_of_lt (key j hj)
  · intro j hj; rw [e.1] at hj ⊢; rw [e.2]; exact ne_of_lt (key j hj)

theorem ghInit_le {s : Srch} {v : alloc.vec.Vec Std.U64} {v1 : alloc.vec.Vec search.XE} (h : Le s)
    (hv : WalkDfs.ghInit s = Aeneas.Std.Result.ok (v, v1)) :
    ∀ i < v.val.length, (v.val[i]!).val / 2 ^ 40 ≤ s.gw.gh_ep.val &&& 16777215 := by
  unfold WalkDfs.ghInit at hv
  obtain ⟨b, -, hv⟩ := ok_bind_inv hv
  split at hv
  · obtain ⟨i, -, hv⟩ := ok_bind_inv hv
    obtain ⟨i1, -, hv⟩ := ok_bind_inv hv
    obtain ⟨v2, h2, hv⟩ := ok_bind_inv hv
    obtain ⟨v3, -, hv⟩ := ok_bind_inv hv
    have h' := Aeneas.Std.Result.ok_injective hv
    rw [Prod.mk.injEq] at h'
    rw [← h'.1]
    intro j hj
    have e : v2.val = List.replicate i1.val 0#u64 := by
      exact (U2rs.Refine.ok_post' (alloc.vec.from_elem_global_spec core.clone.CloneU64 0#u64 i1 rfl) h2).1
    rw [e] at hj ⊢
    rw [List.length_replicate] at hj
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos hj]
    simp
  · have h' := Aeneas.Std.Result.ok_injective hv
    rw [Prod.mk.injEq] at h'
    rw [← h'.1]; exact h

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
    refine G.pure (fun i3 h3 => ?_)
    have h3' : i3 = i2 &&& 16777215#u32 := (Aeneas.Std.Result.ok_injective h3).symm
    refine G.pure ?_
    rintro ⟨i4, v2⟩ h4
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.bind (gw3_Search_gw_entries_k le_cl _ (raised hs2 h2 h3' h4 rfl).1) ?_
    rintro ⟨b1, self3⟩ ⟨-, hs3⟩
    replace hs3 : Le self3 := hs3
    refine G.ite (G.ok ⟨trivial, hs3⟩) ?_
    refine G.bind (gw3_Search_gw_sites_k le_cl self3 m kk _ hs3) (fun self4 hs4 => ?_)
    exact gw3_Search_gw_finish_k le_cl le_clh self4 r1 tt kk raypend hs4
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
  have hb : ∀ (x : Srch), (x.gw.ghh, x.gw.gh_ep) = (v, self.gw.gh_ep) → Le x := by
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
    G (Kp.K Le) (gw3.Search.gwalk3 self r1 li nn) :=
  gwalk3_of_body le_cl self r1 li nn (body_le self r1 li nn h)

end U2rs.Hc

namespace U2rs.WalkFinish
open U2rs.Main U2rs.Refine

/-- in every memory that a run can hold, no cache entry is newer than the epoch -/
theorem gwReach_hc {g : u2rs.gw3.Gw} (h : GwReach g) :
    ∀ i < g.ghh.val.length, (g.ghh.val[i]!).val / 2 ^ 40 ≤ g.gh_ep.val &&& 16777215 := by
  induction h with
  | new h =>
    unfold u2rs.gw3.Gw.new at h
    iterate 12 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
    rw [← Aeneas.Std.Result.ok_injective h]
    intro i hi
    exact absurd hi (by simp [alloc.vec.Vec.new])
  | mark _ _ ih => exact ih
  | cand _ _ _ _ _ ih => exact ih
  | walk _ _ hw ih => exact (Hc.gwalk3_le _ _ _ _ ih _ hw).2

/-- **the cache is fresh when the tables of a walk are made** -/
theorem fresh_hc_atEntries {s x : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray : Bool} (hg : GwReach s.gw)
    (h : WalkDfs.AtEntries s r1 li nn m ray kk x) : Hc.Fresh x := by
  obtain ⟨s_in, status, k, s1, s2, hE, hc, -, hd, hp⟩ := h
  have base : ∀ sb, WalkDfs.Base s sb → Hc.Le sb := by
    rintro sb ⟨v, v1, i, hv, -, rfl⟩; exact Hc.ghInit_le (s := s) (gwReach_hc hg) hv
  have a : Hc.Le s_in := by
    rcases hE with h | ⟨sb, hb, hw⟩
    · exact base _ h
    · exact (Hc.gw3_Search_wit_genuine_k Hc.le_cl sb _ _ _ _ _ _ (base sb hb) _ hw).2
  have a1 : Hc.Le s1 := (Hc.gw3_Search_gw_collect_k Hc.le_cl s_in _ _ _ a _ hc).2
  have a2 : Hc.Le s2 := (Hc.gw3_Search_gw_dominate_k Hc.le_cl s1 _ a1 _ hd).2
  unfold WalkDfs.prep at hp
  obtain ⟨i2, h2, hp⟩ := ok_bind_inv hp
  obtain ⟨i3, h3, hp⟩ := ok_bind_inv hp
  obtain ⟨⟨i4, v2⟩, h4, hp⟩ := ok_bind_inv hp
  have h3' : i3 = i2 &&& 16777215#u32 := (Aeneas.Std.Result.ok_injective h3).symm
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  rw [← Aeneas.Std.Result.ok_injective hp]
  exact (Hc.raised a2 h2 h3' h4 rfl).2

/-- and still fresh when `gw_finish` starts -/
theorem fresh_hc_finish {s s2 s3 s4 : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray b : Bool} {used : Std.U64}
    (hg : GwReach s.gw) (h : WalkDfs.AtEntries s r1 li nn m ray kk s2)
    (h3 : u2rs.gw3.Search.gw_entries s2 = ok (b, s3))
    (h4 : u2rs.gw3.Search.gw_sites s3 m kk used = ok s4) : Hc.Fresh s4 := by
  have a := (Hc.gw3_Search_gw_entries_k Hc.fresh_cl s2 (fresh_hc_atEntries hg h) _ h3).2
  exact Hc.gw3_Search_gw_sites_k Hc.fresh_cl s3 m kk used a _ h4

end U2rs.WalkFinish
