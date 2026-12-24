import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Main.Part2

/-! Part 3 of 5 of `U2rs.Proofs.Main` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Main

/-- `step_pop` undoes `step_push` (with the tests and the subtree in between), from `push_pop_head` /
`push_pop_tail`. The new vertex `nx` must be free and have bit 7 of `cinf` clear. -/
theorem push_pop_restore (s1 : Srch) (side d t nx : Std.I32) (au : Std.Usize) (sv : u2rs.search.StepSave)
    (s2 : Srch) (fchg : Bool) (s3 s4 s5 : Srch)
    (hside : side = 0#i32 ∨ side = 1#i32) (hN : NodeOk s1)
    (hfree : s1.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s1.cinf.val[nx.val.toNat]!).val < 128)
    (hpush : u2rs.search.Search.step_push s1 side d t nx au = ok (sv, s2))
    (hT : TestsFrame s2 sv fchg s3) (h34 : DfsRestore s3 s4)
    (hpop : u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5) :
    DfsRestore s1 s5 := by
  have P := push_inv s1 side d t nx au hN.occ_len hN.cinf_len hpush
  have hlen2 : s2.occ.val.length = 131072 ∧ s2.cinf.val.length = 131072 := by
    rcases hside with hs | hs
    · have A := (P.head hs).1
      exact ⟨by rw [A.1, List.length_set]; exact hN.occ_len,
        by rw [A.2.1, List.length_set]; exact hN.cinf_len⟩
    · have A := (P.tail (by rw [hs]; decide)).1
      exact ⟨by rw [A.1, List.length_set]; exact hN.occ_len,
        by rw [A.2.1, List.length_set]; exact hN.cinf_len⟩
  obtain ⟨hPop, hFr⟩ := pop_inv s4 side au nx sv fchg
    (by rw [h34.occ, hT.occ]; exact hlen2.1) (by rw [h34.cinf, hT.cinf]; exact hlen2.2) hpop
  have hs2 : s4.occ = s2.occ ∧ s4.cinf = s2.cinf ∧ s4.nh = s2.nh ∧ s4.nt = s2.nt ∧ s4.cnt = s2.cnt ∧
      s4.fa = s2.fa ∧ s4.la = s2.la :=
    ⟨h34.occ.trans hT.occ, h34.cinf.trans hT.cinf, h34.nh.trans hT.nh, h34.nt.trans hT.nt,
     h34.cnt.trans hT.cnt, h34.fa.trans hT.fa, h34.la.trans hT.la⟩
  have core : s5.occ = s1.occ ∧ s5.cinf = s1.cinf ∧ s5.nh = s1.nh ∧ s5.nt = s1.nt ∧ s5.cnt = s1.cnt ∧
      s5.fa = s1.fa ∧ s5.la = s1.la := by
    rcases hside with hs | hs
    · obtain ⟨A, B, -⟩ := P.head hs
      exact push_pop_head s1 s2 s4 s5 sv d nx au fchg hN.occ_len hN.cinf_len P.nx_rng P.au_lt A B hs2
        (hs ▸ hPop) hfree hcin
    · have hs' : side ≠ 0#i32 := by rw [hs]; decide
      exact push_pop_tail s1 s2 s4 s5 sv d nx au fchg side hs' hN.occ_len hN.cinf_len P.nx_rng P.au_lt
        (P.tail hs').1 hs2 hPop hfree hcin
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := core
  obtain ⟨-, -, -, -, -, -, -, q1, q2, q3, q4, q5, q6⟩ := hPop
  have f2 := P.frame
  have hnh := hN.nh0
  have hnt := hN.nt0
  obtain ⟨sv1, sv2, sv3, sv4, sv5, sv6⟩ := P.save
  dsimp only at sv1 sv2 sv3 sv4 sv5 sv6 f2
  -- the fields that neither push nor pop writes
  have k : ∀ {α : Type} (g : Srch → α), g s5 = g s4 → g s2 = g s1 → g s4 = g s3 → g s3 = g s2 → g s5 = g s1 :=
    fun g a b c d => a.trans (c.trans (d.trans b))
  have fc : s2.c = s1.c := by rw [f2]
  have fal : s2.allowed = s1.allowed := by rw [f2]
  have frl : s2.replay_len = s1.replay_len := by rw [f2]
  have fre : s2.replay = s1.replay := by rw [f2]
  have fco : s2.collect_on = s1.collect_on := by rw [f2]
  have fsd : s2.split_depth = s1.split_depth := by rw [f2]
  have fobs : s2.obs = s1.obs := by rw [f2]
  have fpend : s2.pend = s1.pend := by rw [f2]
  have fnpend : s2.npend = s1.npend := by rw [f2]
  have fout : s2.out = s1.out := by rw [f2]
  have gc : s5.c = s4.c := by rw [hFr]
  have gal : s5.allowed = s4.allowed := by rw [hFr]
  have grl : s5.replay_len = s4.replay_len := by rw [hFr]
  have gre : s5.replay = s4.replay := by rw [hFr]
  have gco : s5.collect_on = s4.collect_on := by rw [hFr]
  have gsd : s5.split_depth = s4.split_depth := by rw [hFr]
  have gobs : s5.obs = s4.obs := by rw [hFr]
  have gpend : s5.pend = s4.pend := by rw [hFr]
  have gnpend : s5.npend = s4.npend := by rw [hFr]
  have gpb : s5.pb = s4.pb := by rw [hFr]
  have glb : s5.lb = s4.lb := by rw [hFr]
  have gout : s5.out = s4.out := by rw [hFr]
  have hnh2 : s1.nh.val ≤ s2.nh.val ∧ s1.nt.val ≤ s2.nt.val ∧ s2.nh.val + s2.nt.val = s1.nh.val + s1.nt.val + 1 := by
    rcases hside with hs | hs
    · have A := (P.head hs).1
      have e1 := A.2.2.1; have e2 := A.2.2.2.1
      dsimp only at e1 e2
      rw [e2]; omega
    · have A := (P.tail (by rw [hs]; decide)).1
      have e1 := A.2.2.1; have e2 := A.2.2.2.1
      dsimp only at e1 e2
      rw [e2]; omega
  have hpblb : (∀ k : Int, -s1.nt.val ≤ k → k ≤ s1.nh.val → s2.pb.val[(60 + k).toNat]! = s1.pb.val[(60 + k).toNat]!) ∧
      (∀ k : Int, -s1.nt.val ≤ k → k < s1.nh.val → s2.lb.val[(60 + k).toNat]! = s1.lb.val[(60 + k).toNat]!) := by
    rcases hside with hs | hs
    · obtain ⟨A, -, h0, e, hlb⟩ := P.head hs
      have hpb := A.2.2.2.2.2
      dsimp only at hpb hlb
      refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
      · rw [hpb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      · rw [hlb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    · obtain ⟨A, h0, e, hlb⟩ := P.tail (by rw [hs]; decide)
      have hpb := A.2.2.2.2.2.1
      dsimp only at hpb hlb
      refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
      · rw [hpb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      · rw [hlb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
  refine
    { c := k (·.c) gc fc h34.c hT.c
      allowed := k (·.allowed) gal fal h34.allowed hT.allowed
      occ := c1, cinf := c2, nh := c3, nt := c4, cnt := c5, fa := c6, la := c7
      cobl := k (·.cobl) (by rw [hFr]) (by rw [f2]) h34.cobl hT.cobl
      nobs := q3.trans sv1
      zr4 := q4.trans sv5
      rayidx := q5.trans sv6
      cdef := ?_
      nlo := q1.trans sv2
      nhi := q2.trans sv3
      replay_len := k (·.replay_len) grl frl h34.replay_len hT.replay_len
      replay := k (·.replay) gre fre h34.replay hT.replay
      collect_on := k (·.collect_on) gco fco h34.collect_on hT.collect_on
      split_depth := k (·.split_depth) gsd fsd h34.split_depth hT.split_depth
      obs_len := ?_, obs_old := ?_, pend_len := ?_, pend_old := ?_, npend_old := ?_, pb_old := ?_, lb_old := ?_,
      out_mono := ?_ }
  · rw [q6]
    split
    · exact sv4
    · rename_i hn
      have hf : fchg = false := by
        cases fchg
        · rfl
        · exact absurd (Or.inl rfl) hn
      have hz : s4.zr4 = sv.szr4 := by
        by_contra hz; exact hn (Or.inr hz)
      rw [h34.cdef, hT.cdef hf (h34.zr4 ▸ hz), sv4]
  · rw [gobs, h34.obs_len, hT.obs_len, fobs]
  · intro o a1 a2 a3
    have e5 : s5.obs.val.length = s4.obs.val.length := by rw [gobs]
    have l3 : s3.obs.val.length = s1.obs.val.length := by rw [hT.obs_len, fobs]
    have b4 : o < s4.obs.val.length := by omega
    have b3 : o < s3.obs.val.length := by omega
    have b2 : o < s2.obs.val.length := by rw [fobs]; exact a2
    have o3 : o < s3.nobs.val := by
      have := hT.nobs_mono; rw [sv1] at this; omega
    have E1 := h34.obs_old o b4 b3 o3
    have E2 := hT.obs_old o b3 b2 (by rw [sv1]; exact a3)
    simp only [gobs, E1, E2, fobs]
  · rw [gpend, h34.pend_len, hT.pend_len, fpend]
  · intro j hj
    rw [gpend, h34.pend_old j (by rw [hT.nh, hT.nt]; omega), hT.pend_old j (by omega), fpend]
  · intro j hj
    rw [gnpend, h34.npend_old j (by rw [hT.nh, hT.nt]; omega), hT.npend_old j (by omega), fnpend]
  · intro k' a1 a2
    rw [gpb, h34.pb_old k' (by rw [hT.nt]; omega) (by rw [hT.nh]; omega), hT.pb, hpblb.1 k' a1 a2]
  · intro k' a1 a2
    rw [glb, h34.lb_old k' (by rw [hT.nt]; omega) (by rw [hT.nh]; omega), hT.lb, hpblb.2 k' a1 a2]
  · intro v hv
    rw [gout]
    exact h34.out_mono v (hT.out_mono v (by rw [fout]; exact hv))

/-- A step that passes `step_prune` goes to a free allowed cell. -/
theorem prune_free (s : Srch) (side d t r from_p i1 nx : Std.I32) (i : Std.Usize)
    (hp : u2rs.search.Search.step_prune s side d t r = ok true)
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hi : lift (IScalar.hcast .Usize d) = ok i)
    (hi1 : Std.Array.index_usize u2rs.cfg.DELTA i = ok i1)
    (hnx : from_p + i1 = ok nx)
    (hocc : s.occ.val.length = 131072) :
    nx.val.toNat < 131072 ∧ s.occ.val[nx.val.toNat]! = 0#u8 ∧ (s.allowed.val[nx.val.toNat]!).val ≠ 0 := by
  have hg : u2rs.search.Search.step_geom_ok s side d t r = ok true := by
    unfold u2rs.search.Search.step_prune at hp
    obtain ⟨b1, _, hp⟩ := bind_eq_ok hp
    obtain ⟨b2, h2, hp⟩ := bind_eq_ok hp
    obtain ⟨b3, h3, hp⟩ := bind_eq_ok hp
    cases b3 with
    | false => simp at hp
    | true =>
      cases b2 with
      | false => simp at h3
      | true =>
        cases b1 with
        | false => simp at h2
        | true => simpa using h2
  unfold u2rs.search.Search.step_geom_ok at hg
  rw [hfrom, bind_ok] at hg
  obtain ⟨other, _, hg⟩ := bind_eq_ok hg
  rw [hi, bind_ok, hi1, bind_ok, hnx, bind_ok] at hg
  obtain ⟨b, hb, hg⟩ := bind_eq_ok hg
  obtain ⟨o1, ho1, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨o2, ho2, hg⟩ := bind_eq_ok hg
  have h2t : o2 = true := by
    split at hg
    · split at hg
      · simp at hg
      · exact Aeneas.Std.Result.ok_injective hg
    · exact Aeneas.Std.Result.ok_injective hg
  subst h2t
  have h1t : o1 = true := by
    split at ho2
    · simp at ho2
    · exact Aeneas.Std.Result.ok_injective ho2
  subst h1t
  cases b with
  | true => simp at ho1
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ho1
    obtain ⟨b1, hb1, ho1⟩ := bind_eq_ok ho1
    have hb1t : b1 = true := by
      cases b1
      · simp at ho1
      · rfl
    subst hb1t
    unfold u2rs.search.Search.occupied at hb
    unfold u2rs.search.Search.is_allowed at hb1
    simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index] at hb hb1
    obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
    obtain ⟨y, hy, hb1⟩ := bind_eq_ok hb1
    have inv : ∀ (v : alloc.vec.Vec Std.U8) (j : Std.Usize) (z : Std.U8),
        alloc.vec.Vec.index_usize v j = ok z → j.val < v.val.length ∧ z = v.val[j.val]! := by
      intro v j z h
      unfold alloc.vec.Vec.index_usize at h
      split at h
      · simp at h
      · rename_i w hw
        have h' := Aeneas.Std.Result.ok_injective h
        subst h'
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hw
        exact ⟨hlt, by rw [gb _ _ hlt, he]⟩
    obtain ⟨l1, e1⟩ := inv _ _ _ hx
    obtain ⟨l2, e2⟩ := inv _ _ _ hy
    have en : (IScalar.hcast UScalarTy.Usize nx).val = nx.val.toNat :=
      (hcast_idx_inv nx (by rw [hocc] at l1; omega)).2
    rw [en] at e1 e2
    have hx0 : x = 0#u8 := by
      have := Aeneas.Std.Result.ok_injective hb
      simpa using this
    have hy0 : y ≠ 0#u8 := by
      have := Aeneas.Std.Result.ok_injective hb1
      simpa using this
    refine ⟨by omega, by rw [← e1, hx0], ?_⟩
    rw [← e2]
    intro h0
    apply hy0
    apply UScalar.eq_of_val_eq
    simpa using h0

end Main
end U2rs
