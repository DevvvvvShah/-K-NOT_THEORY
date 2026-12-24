import U2rs.Proofs.Refine.CleanSites

/-! # `WalkAlive` from three stage facts

`gwalk3` answers "dead" in three places: `gw_collect` (status 2), `gw_entries`, `gw_finish`.  `WalkStages` says that none
of them does at a node of a surviving word, and what `gw_finish` may record.  It replaces `WalkDfs.Gwalk3PipelineHyps`:
all the frame facts of that structure are proved in this folder, its `finish` and `sites` speak of any `used` (false:
with `used = 0` no site is marked, the walk never sees a full mask, and `gw_finish` answers "dead"), and it does not
speak of the letters recorded as dead. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Rows
open U2rs.Main u2rs

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 100000 in
/-- what `gwalk3_body` leaves in the witness rows is what `gwalk3` leaves -/
theorem gwalk3_of_body {R : Srch → Prop} (hR : Cl R) (self : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hb : G (Kp.K R) (gw3.Search.gwalk3_body self r1 li nn)) :
    G (Kp.K R) (gw3.Search.gwalk3 self r1 li nn) := by
  unfold gw3.Search.gwalk3
  frm R (first
    | (refine G.bind hb (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gwalk3_loop_k hR _ _ (by exact And.right ‹Kp.K R (_ : Bool × Srch)›)) (fun _ _ => ?_)))
  -- `Node` brings more of the generated `frm`/`kk` macros into scope, and the `kk` picked here need not be that of
  -- `Rows`: close what is left by hand
  all_goals
    refine G.ok ⟨trivial, ?_⟩
    apply hR
    · assumption
    · rfl

end U2rs.Rows

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the union of the kept masks, as `gwalk3_body` computes it (one loop, extracted once for each branch) -/
def UsedOk (s : Srch) (kk : Std.Usize) (used : Std.U64) : Prop :=
  u2rs.gw3.Search.gwalk3_body_loop0 s.gw.keep kk 0#u64 0#usize = ok used ∨
  u2rs.gw3.Search.gwalk3_body_loop1 s.gw.keep kk 0#u64 0#usize = ok used

/-- **What is left to prove about the walk search**, for the calls that `gwalk3` makes at a node of `w`. -/
structure WalkStages : Prop where
  collect : ∀ w s occ st r1 li nn s_in status m k ray s2, AtWalk w s occ st r1 li nn →
    WalkDfs.PipeEntry s r1 li nn s_in →
    u2rs.gw3.Search.gw_collect s_in r1 li nn = ok ((status, m, k, ray), s2) → status ≠ 2#i32
  entries : ∀ w s occ st r1 li nn m ray kk s2 b s3, AtWalk w s occ st r1 li nn →
    WalkDfs.AtEntries s r1 li nn m ray kk s2 → u2rs.gw3.Search.gw_entries s2 = ok (b, s3) → b = false
  finish : ∀ w s occ st r1 li nn m ray kk s2 s3 used s4 tt b s5, AtWalk w s occ st r1 li nn →
    WalkDfs.AtEntries s r1 li nn m ray kk s2 → u2rs.gw3.Search.gw_entries s2 = ok (false, s3) → UsedOk s2 kk used →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 → tt.val = st.H + st.T →
    u2rs.gw3.Search.gw_finish s4 r1 tt kk ray = ok (b, s5) →
    b = false ∧ (s5.gw.wi_ok.val[tt.val]! = true →
      (s5.gw.wi_dead.val[tt.val]!).val.testBit (Lean42.Spec.dir w st.H) = false)

/-- the flag of row `T` is not set -/
def Off (T : Nat) (x : Srch) : Prop := x.gw.wi_ok.val[T]! = false

theorem off_cl (T : Nat) : Rows.Cl (Off T) := by
  intro a b ha hb
  unfold Rows.H at hb
  simp only [Prod.mk.injEq] at hb
  show b.gw.wi_ok.val[T]! = false
  rw [hb.2.2.1]; exact ha

theorem Off.wiOk {w : List Nat} {H T : Nat} {x : Srch} (h : Off T x) : WiOk w H T x.gw := by
  intro h'; unfold Off at h; rw [h] at h'; exact absurd h' (by decide)

theorem pipeline_alive (S : WalkStages) {w : List Nat} {occ : _root_.Array Bool} {st : L42.St} (s0 s_in : Srch) (r1 : Std.I32) (li nn tt : Std.Usize)
    (used_loop : Std.Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64)
    (hU : used_loop = u2rs.gw3.Search.gwalk3_body_loop0 ∨ used_loop = u2rs.gw3.Search.gwalk3_body_loop1)
    (hA : AtWalk w s0 occ st r1 li nn) (hE : WalkDfs.PipeEntry s0 r1 li nn s_in) (hoff : Off (st.H + st.T) s_in)
    (htt : tt.val = st.H + st.T) {dead : Bool} {s_out : Srch}
    (hok : (do
      let ((status, m, k, raypend), self1) ← u2rs.gw3.Search.gw_collect s_in r1 li nn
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
          u2rs.gw3.Search.gw_finish self4 r1 tt kk raypend) = ok (dead, s_out)) :
    dead = false ∧ WiOk w st.H (st.H + st.T) s_out.gw := by
  have hR := off_cl (st.H + st.T)
  obtain ⟨⟨⟨status, m, k, raypend⟩, self1⟩, hcol, hok⟩ := bind_eq_ok hok
  have hne2 := S.collect _ _ _ _ _ _ _ _ _ _ _ _ _ hA hE hcol
  have o1 : Off (st.H + st.T) self1 := (Rows.gw3_Search_gw_collect_k hR _ _ _ _ hoff _ hcol).2
  by_cases hs1 : status = 1#i32
  · change (if status = 1#i32 then _ else _) = _ at hok
    simp only [hs1, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨rfl, o1.wiOk⟩
  · change (if status = 1#i32 then _ else _) = _ at hok
    simp only [hs1, ite_false, hne2] at hok
    obtain ⟨⟨kk, self2⟩, hdom, hok⟩ := bind_eq_ok hok
    obtain ⟨i2, h2, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    obtain ⟨⟨i4, v2⟩, h4, hok⟩ := bind_eq_ok hok
    obtain ⟨i5, h5, hok⟩ := bind_eq_ok hok
    obtain ⟨i6, h6, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, h7, hok⟩ := bind_eq_ok hok
    obtain ⟨i8, h8, hok⟩ := bind_eq_ok hok
    obtain ⟨i9, h9, hok⟩ := bind_eq_ok hok
    obtain ⟨used, hused, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨b1, self3⟩, hent, hok⟩ := bind_eq_ok hok
    let self2' : Srch := { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
    have hprep : WalkDfs.prep self2 r1 kk = ok self2' := by
      unfold WalkDfs.prep
      simp only [h2, lift, bind_ok, h4, h5, h6, h7, h8, h9]
      rfl
    have hAt : WalkDfs.AtEntries s0 r1 li nn m raypend kk self2' :=
      ⟨s_in, status, k, self1, self2, hE, hcol, hs1, hdom, hprep⟩
    have hb1_f := S.entries _ _ _ _ _ _ _ _ _ _ _ _ _ hA hAt hent
    subst hb1_f
    try simp only [Bool.false_eq_true, ite_false] at hok
    obtain ⟨self4, hsites, hok⟩ := bind_eq_ok hok
    have hu : UsedOk self2' kk used := by
      rcases hU with h | h
      · left; rw [h] at hused; exact hused
      · right; rw [h] at hused; exact hused
    obtain ⟨hd, hwi⟩ := S.finish _ _ _ _ _ _ _ _ _ _ _ _ _ _ tt _ _ hA hAt hent hu hsites htt hok
    rw [htt] at hwi
    exact ⟨hd, hwi⟩

/-- the row that `copy_walk_from_cand` writes has no dead letter -/
theorem copy_wi {w : List Nat} {H : Nat} {s s' : Srch} {tt : Std.Usize} (h : u2rs.gw3.Search.copy_walk_from_cand s tt = ok s') :
    WiOk w H tt.val s'.gw := by
  unfold u2rs.gw3.Search.copy_walk_from_cand at h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨_, -, h⟩ := ok_bind_inv h
  obtain ⟨a, ha, h⟩ := ok_bind_inv h
  obtain ⟨b, -, h⟩ := ok_bind_inv h
  rw [← Aeneas.Std.Result.ok_injective h]
  intro _
  show (a.val[tt.val]!).val.testBit _ = false
  obtain ⟨l, e⟩ := arr_update_inv ha
  rw [e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simpa using l), if_pos rfl]
  exact Nat.zero_testBit _

theorem body_alive (S : WalkStages) {w : List Nat} {occ : _root_.Array Bool} {st : L42.St} {s s1 : Srch} {r1 : Std.I32}
    {li nn : Std.Usize} {dead : Bool} (hA : AtWalk w s occ st r1 li nn)
    (hok : u2rs.gw3.Search.gwalk3_body s r1 li nn = ok (dead, s1)) :
    dead = false ∧ WiOk w st.H (st.H + st.T) s1.gw := by
  have hR := off_cl (st.H + st.T)
  unfold u2rs.gw3.Search.gwalk3_body at hok
  obtain ⟨b0, hb0, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨v, v1⟩, hv, hok⟩ := bind_eq_ok hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  have htt : (IScalar.hcast UScalarTy.Usize i1).val = st.H + st.T := by
    have e := iadd_inv hi1
    rw [hA.rel.hH, hA.rel.hT] at e
    have hs : lift (IScalar.hcast UScalarTy.Usize i1) ⦃ r => r.val = i1.val.toNat ⦄ := by step*; omega
    rw [lift, WP.spec_ok] at hs; rw [hs]; omega
  try simp only [lift, bind_ok] at hok
  let s_base : Srch := { s with st := { s.st with w3calls := i }, gw := { s.gw with ghh := v, gct := v1 } }
  have hB : WalkDfs.Base s s_base := by
    refine ⟨v, v1, i, ?_, hi, rfl⟩
    unfold WalkDfs.ghInit
    rw [hb0, bind_ok]
    exact hv
  have o0 : Off (st.H + st.T) s_base := hA.wi
  have hw3 : s.c.w3inc >= 2#i32 := by rw [hA.cfg.w3inc]
  have haot : s.c.aot = true := hA.cfg.aot
  simp only [hw3, ite_true] at hok
  simp only [haot, ite_true, lift, bind_ok] at hok
  by_cases hct : s.gw.cand_t = UScalar.hcast .I32 (IScalar.hcast .Usize i1)
  · simp only [if_pos hct] at hok
    obtain ⟨⟨b1, self1⟩, hwit, hok⟩ := bind_eq_ok hok
    have o1 : Off (st.H + st.T) self1 := (Rows.gw3_Search_wit_genuine_k hR s_base _ _ _ _ _ _ o0 _ hwit).2
    change (if b1 = true then _ else _) = _ at hok
    cases b1 with
    | true =>
      try simp only [ite_true] at hok
      obtain ⟨i3, _, hok⟩ := bind_eq_ok hok
      obtain ⟨self2, hcp, hok⟩ := bind_eq_ok hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have := copy_wi (w := w) (H := st.H) hcp
      rw [htt] at this
      exact ⟨rfl, this⟩
    | false =>
      try simp only [Bool.false_eq_true, ite_false] at hok
      refine pipeline_alive S s self1 r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop0 (Or.inl rfl)
        hA (Or.inr ⟨s_base, hB, hwit⟩) o1 htt ?_
      simpa only [lift, bind_ok] using hok
  · simp only [if_neg hct] at hok
    refine pipeline_alive S s s_base r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop1 (Or.inr rfl)
      hA (Or.inl hB) o0 htt ?_
    simpa only [lift, bind_ok] using hok

/-- **`WalkAlive` follows from the three stage facts.** -/
theorem walkAlive_of_stages (S : WalkStages) : WalkAlive := by
  intro w s occ st r1 li nn b s' hA h
  have hR : Rows.Cl (fun x => WiOk w st.H (st.H + st.T) x.gw) := by
    intro a c ha hc
    unfold Rows.H at hc
    simp only [Prod.mk.injEq] at hc
    show WiOk w st.H (st.H + st.T) c.gw
    unfold WiOk; rw [hc.2.2.1, hc.2.2.2]; exact ha
  refine ⟨?_, (Rows.gwalk3_of_body hR s r1 li nn (fun y hy => ⟨trivial, (body_alive S hA hy).2⟩) (b, s') h).2⟩
  unfold u2rs.gw3.Search.gwalk3 at h
  obtain ⟨⟨r, s1⟩, hb, h⟩ := ok_bind_inv h
  obtain ⟨y, -, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  rw [Prod.mk.injEq] at h'
  rw [← h'.1]
  exact (body_alive S hA hb).1

end U2rs.Refine
