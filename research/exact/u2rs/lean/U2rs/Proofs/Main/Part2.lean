import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Main.Part1

/-! Part 2 of 5 of `U2rs.Proofs.Main` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Main

/-- Every `ok` call to `search.Search.leaf` (under `-tau 0`; any `-cycleaf`, `-lib`, `-noreduce` or not) preserves
`DfsRestore` (never mutates any active walk field, and `out` only grows). -/
theorem leaf_keeps (s : Srch) (c : Std.I32)
    (htau : s.c.tau.val = 0)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' ∧ (s'.gw, s'.collected, s'.code) = (s.gw, s.collected, s.code) := by
  unfold u2rs.search.Search.leaf at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨b, _, hok⟩ := bind_eq_ok hok
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  have closed : ∀ (i : Std.U64) (a : Std.Array Std.I32 57#usize) (p : Std.Array Std.I32 58#usize),
      DfsRestore s { s with st := { s.st with closed := i }, dirs := a, pos := p } ∧
        (s.gw, s.collected, s.code) = (s.gw, s.collected, s.code) := fun _ _ _ =>
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ h => h⟩, rfl⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ h => h⟩, rfl⟩
  | true =>
    simp only [ite_true, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
    repeat
      any_goals
        first
          | (obtain ⟨⟨_, _⟩, _, hok⟩ := bind_eq_ok hok)
          | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
          | (split at hok)
          | (simp only [lift, bind_ok] at hok)
          | (dsimp only at hok)
          | (simp only [Std.uncurry_apply_pair, Std.uncurry] at hok)
    all_goals
      try simp only [ok.injEq] at hok
      subst hok
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun x hx => ?_⟩, rfl⟩
      first
        | exact hx
        | (dsimp only
           rw [push_ok_val (by assumption)]
           exact List.mem_append_left _ hx)

theorem leaf_restore (s : Srch) (c : Std.I32)
    (htau : s.c.tau.val = 0)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' := (leaf_keeps s c htau hok).1

set_option maxHeartbeats 2000000 in
/-- Goal 2 (`leaf_sound`): under the in-scope options (`-cycleaf` off, `-tau 0`, `-noreduce`),
whenever `leafOk` accepts `w = st.hd.reverse ++ cn :: st.td`, `search.Search.leaf s c` preserves
`DfsRestore` and emits `encodeWord w` into `s'.out`. -/
theorem leaf_sound (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N cn : Nat) (c : Std.I32)
    (hlib : s.c.lib = false)
    (hR : Rel s occ st N) (hT : L42.TreeL42.TInv st) (hO : U2rsLeaf.OInv occ st)
    (hlen : st.H + st.T + 1 = N) (hN3 : 3 ≤ N)
    (hc : c.val = (cn : Int)) (hc6 : cn < 6) (hmv : L42.mv st.hdE cn = st.tlE)
    (hleafOk : L42.leafOk occ (st.hd.reverse ++ cn :: st.td)
      (st.hp.reverse ++ st.tp.dropLast).toArray = true)
    (hcyc : s.c.cycleaf = false) (htau : s.c.tau.val = 0) (hred : s.c.reduce = false)
    (hH : LeafHyps s occ st N c)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' ∧ wordInOut (st.hd.reverse ++ cn :: st.td) s' := by
  have hRest := leaf_restore s c htau hok
  refine ⟨hRest, ?_⟩
  let w := st.hd.reverse ++ cn :: st.td
  let pos := (st.hp.reverse ++ st.tp.dropLast).toArray
  have hw_len : w.length = N := by
    simp only [w, List.length_append, List.length_reverse, List.length_cons, hR.hd_len, hR.td_len]; omega
  have hwalk := U2rsLeaf.leaf_walk occ st cn hT hO hmv
  have hP_len : (st.hp.reverse ++ st.tp.dropLast).length = w.length := by
    rw [hw_len, List.length_append, List.length_reverse, List.length_dropLast, hR.hp_len, hR.tp_len]; omega
  have hP_nodup : (st.hp.reverse ++ st.tp.dropLast).Nodup := by
    have hnd := hO.2.2.1
    have hrev : (st.hp.reverse ++ st.tp.dropLast).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      exact ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1, fun x hx => hnd.2.2 x (List.mem_reverse.mp hx)⟩
    exact hrev
  have hP_ge : ∀ x ∈ st.hp.reverse ++ st.tp.dropLast, 4096 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hO.2.2.2.1 x (List.mem_append_left _ (List.mem_reverse.mp hx))).1
    · exact (hO.2.2.2.1 x (List.mem_append_right _ (List.mem_of_mem_dropLast hx))).1
  have hW6 : ∀ x ∈ w, x < 6 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hR.hd_small x (List.mem_reverse.mp hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hc6
      · exact hR.td_small x hx
  obtain ⟨hNoAdj, hNoU⟩ := U2rsLeaf.noAdj_noU (st.hp.reverse ++ st.tp.dropLast) w hP_len hP_nodup
    hP_ge hW6 (by omega) hwalk
  obtain ⟨hdmon4, hcnts, hnoback, hpair⟩ := U2rsLeaf.full_ok_model_of_leafOk occ w pos hleafOk hNoU hNoAdj
  have hpsi := U2rsLeaf.psi_of_leafOk occ w pos hleafOk
  unfold u2rs.search.Search.leaf at hok
  obtain ⟨i, _, hok⟩ := bind_eq_ok hok
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
  obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨b, hb, hok⟩ := bind_eq_ok hok
  have hnh_u : (IScalar.hcast UScalarTy.Usize s.nh).val = st.H := by
    have hs : lift (IScalar.hcast UScalarTy.Usize s.nh) ⦃ r => r.val = s.nh.val.toNat ⦄ := by
      step*; all_goals (have := hR.hH; omega)
    rw [ok_of_spec hs rfl, hR.hH]; omega
  have ha1e : a1 = a.set (IScalar.hcast .Usize s.nh) c := by
    have := hR.hHT
    have hb : (IScalar.hcast UScalarTy.Usize s.nh).val < a.length := by
      have := hR.hHT
      have hl : a.length = 57 := by simp
      rw [hnh_u, hl]; omega
    have hs : Array.update a (IScalar.hcast .Usize s.nh) c
        ⦃ r => r = a.set (IScalar.hcast .Usize s.nh) c ⦄ := by
      step; all_goals (first | assumption | exact hb)
    have h' := ok_of_spec hs ha1
    exact h'
  have hdirs : ∀ j < N, (a2.val[j]!).val = (w.getD j 0 : Int) := by
    obtain ⟨h1_pre, h1_tail⟩ := hH.loop1 i a1 a2 ha2
    have h0 := hH.loop0 i a ha
    refine leaf_dirs_eq hR hlen (fun j hj => ?_) ?_ h1_tail
    · rw [h1_pre j (by omega), ha1e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hnh_u]; have := hR.hHT; simp; omega),
        hnh_u, if_neg (by omega), h0 j hj]
    · rw [h1_pre st.H (le_refl _), ha1e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hnh_u]; have := hR.hHT; simp; omega),
        hnh_u, if_pos rfl, hc]
  have horg : i2.val = (L42.ORG : Int) := by
    have hs : u2rs.cfg.ORG ⦃ r => r.val = (L42.ORG : Int) ⦄ := by
      unfold u2rs.cfg.ORG
      step*
      all_goals (simp [L42.ORG]; omega)
    have h' := ok_of_spec hs hi2
    exact h'
  have ha3e : a3 = s.pos.set 0#usize i2 := by
    have hs : Array.update s.pos 0#usize i2 ⦃ r => r = s.pos.set 0#usize i2 ⦄ := by
      step; all_goals (first | assumption | (simp; omega) | omega)
    have h' := ok_of_spec hs ha3
    exact h'
  have hn_u : (IScalar.hcast UScalarTy.Usize s.c.n).val = N := by
    have hs : lift (IScalar.hcast UScalarTy.Usize s.c.n) ⦃ r => r.val = s.c.n.val.toNat ⦄ := by
      step*; all_goals (have := hR.hN; omega)
    rw [ok_of_spec hs rfl, hR.hN]; omega
  have ha6e : a6 = a5.set (IScalar.hcast .Usize s.c.n) i2 := by
    have := hR.hHT
    have hb : (IScalar.hcast UScalarTy.Usize s.c.n).val < a5.length := by
      have := hR.hHT
      have hl : a5.length = 58 := by simp
      rw [hn_u, hl]; omega
    have hs : Array.update a5 (IScalar.hcast .Usize s.c.n) i2
        ⦃ r => r = a5.set (IScalar.hcast .Usize s.c.n) i2 ⦄ := by
      step; all_goals (first | assumption | exact hb)
    have h' := ok_of_spec hs ha6
    exact h'
  have hpos : ∀ j < N, (a6.val[j]!).val = (pos.getD j 0 : Int) := by
    obtain ⟨h2_0, h2_hd⟩ := hH.loop2 i a2 a3 a4 ha4
    obtain ⟨h3_pre, h3_tl⟩ := hH.loop3 i a2 a4 a5 ha5
    have hlt58 : N < 58 := by have := hR.hHT; omega
    have ha6_get : ∀ j < N, a6.val[j]! = a5.val[j]! := fun j hj => by
      rw [ha6e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hn_u]; simp; omega), hn_u, if_neg (by omega)]
    refine leaf_pos_eq hR hT hlen ?_ (fun j h1 h2 => ?_) (fun k hk => ?_)
    · rw [ha6_get 0 (by omega), h3_pre 0 (by omega), h2_0, ha3e, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp), if_pos (by simp), horg]
    · rw [ha6_get j (by omega), h3_pre j h2, h2_hd j h1 h2]
    · rw [ha6_get (st.H + 1 + k) (by omega), h3_tl k hk]
  have hb_true : b = true :=
    hH.full_ok_complete i a2 a6 b w pos hw_len hdirs hpos hdmon4 hcnts hnoback hpair hpsi hb
  subst hb_true
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  simp only [ite_true, hcyc, hred, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
  try rw [lib_leaf_ok_off _ (by exact hlib)] at hok
  try simp only [bind_ok, ite_true, hred, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨w1, hw1, hok⟩ := bind_eq_ok hok
  obtain ⟨v, hv, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  have hv_push : v.val = s.out.val ++ [w1] := push_ok_val hv
  have hw1_enc : w1.val = encodeWord w := hH.loop21 a2 _ w1 w hw_len hdirs hw1
  exact ⟨w1, by dsimp only; rw [hv_push]; simp, hw1_enc⟩

/-! ## 4. Goal 1: `step_body` restoration (`dfs_restore_sound`) and `step_body_head` / `step_body_tail` -/

/-- The options that the restoration proof restricts: none (`leaf` is framed for every value of the options). -/
def InScope (_ : u2rs.cfg.Cfg) : Prop := True

/-- What `step_push` / `step_pop` need of a node in order to undo each other: a free allowed cell has
bit 7 of `cinf` clear (part of `Rel.cinfR`), the counters are non-negative, and the options are in scope. -/
structure NodeOk (s : Srch) : Prop where
  occ_len : s.occ.val.length = 131072
  cinf_len : s.cinf.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  clear : ∀ p < 131072, s.occ.val[p]! = 0#u8 → (s.allowed.val[p]!).val ≠ 0 → (s.cinf.val[p]!).val < 128
  /-- the walk's scratch bits are zero (`gwalk3` restores only a clean `cinf`) -/
  clean : ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0
  nh0 : 0 ≤ s.nh.val
  nt0 : 0 ≤ s.nt.val
  scope : InScope s.c

theorem NodeOk.congr {s s' : Srch} (h : NodeOk s) (ho : s'.occ = s.occ) (hc : s'.cinf = s.cinf)
    (ha : s'.allowed = s.allowed) (hh : s'.nh = s.nh) (ht : s'.nt = s.nt) (hcf : s'.c = s.c) : NodeOk s' :=
  ⟨by rw [ho]; exact h.occ_len, by rw [hc]; exact h.cinf_len, by rw [ha]; exact h.allowed_len,
   by rw [ho, hc, ha]; exact h.clear, by rw [hc]; exact h.clean,
   by rw [hh]; exact h.nh0, by rw [ht]; exact h.nt0, by rw [hcf]; exact h.scope⟩

theorem NodeOk.restore {s s' : Srch} (h : NodeOk s) (hR : DfsRestore s s') : NodeOk s' :=
  h.congr hR.occ hR.cinf hR.allowed hR.nh hR.nt hR.c

theorem u8_lt128_of_and (x : Std.U8) (h : (x.val &&& 128) = 0) : x.val < 128 := by
  have h8 : ∀ b : BitVec 8, b.toNat &&& 128 = 0 → b.toNat < 128 := by decide +kernel
  exact h8 x.bv h

theorem u8_low7_or128 (x : Std.U8) (h : x.val &&& 127 = 0) : (x ||| 128#u8).val &&& 127 = 0 := by
  have h8 : ∀ b : BitVec 8, b.toNat &&& 127 = 0 → (b ||| 128#8).toNat &&& 127 = 0 := by decide +kernel
  exact h8 x.bv h

/-- `Inv`, `Rel` and a clean `cinf` give `NodeOk`. -/
theorem NodeOk.of_rel {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat}
    (hI : Inv s) (hR : Rel s occ st N) (hs : InScope s.c)
    (hcl : ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0) : NodeOk s := by
  refine ⟨hI.occ_len, hI.cinf_len, hI.allowed_len, fun p hp ho ha => ?_, hcl, hI.nh_rng, hI.nt_rng, hs⟩
  apply u8_lt128_of_and
  by_contra hne
  rcases (hR.cinfR p hp).mp hne with h | h
  · exact h (by rw [ho]; rfl)
  · exact ha h

/-- What the tests (`step_tests`) between `step_push` and the recursion leave unchanged, relative to the
state `s` after the push and the saved values `sv`. -/
structure TestsFrame (s : Srch) (sv : u2rs.search.StepSave) (fchg : Bool) (s' : Srch) : Prop where
  c : s'.c = s.c
  allowed : s'.allowed = s.allowed
  occ : s'.occ = s.occ
  cinf : s'.cinf = s.cinf
  cobl : s'.cobl = s.cobl
  nh : s'.nh = s.nh
  nt : s'.nt = s.nt
  cnt : s'.cnt = s.cnt
  fa : s'.fa = s.fa
  la : s'.la = s.la
  replay_len : s'.replay_len = s.replay_len
  replay : s'.replay = s.replay
  collect_on : s'.collect_on = s.collect_on
  split_depth : s'.split_depth = s.split_depth
  nobs_mono : sv.nobs.val ≤ s'.nobs.val
  obs_len : s'.obs.val.length = s.obs.val.length
  obs_old : ∀ o (h1 : o < s'.obs.val.length) (h2 : o < s.obs.val.length), o < sv.nobs.val → s'.obs.val[o] = s.obs.val[o]
  pend_len : s'.pend.val.length = s.pend.val.length
  pend_old : ∀ j < (s.nh.val + s.nt.val).toNat, s'.pend.val[j]! = s.pend.val[j]!
  npend_old : ∀ j < (s.nh.val + s.nt.val).toNat, s'.npend.val[j]! = s.npend.val[j]!
  pb : s'.pb = s.pb
  lb : s'.lb = s.lb
  out_mono : ∀ v ∈ s.out.val, v ∈ s'.out.val
  cdef : fchg = false → s'.zr4 = sv.szr4 → s'.cdef = sv.svcd

/-- ASSUMED facts about the helpers of `step_body` and `dfs`. None of the three is proved.
`tests_frame` speaks only of states made by `step_push` from a `NodeOk` state (for arbitrary `sv` it is
false); `prime_in_out` claims `DfsRestore s s1` only when the step is cut (with `-prime`, a successful
`step_prime_in` changes `cdef`). -/
structure SearchStepHyps : Prop where
  closing_restore : ∀ s s', NodeOk s → u2rs.search.Search.closing s = ok s' → DfsRestore s s'
  prime_in_out : ∀ s side d au from_p r pv s1, NodeOk s →
    u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1) →
    (pv.ok = false → DfsRestore s s1) ∧
    (s1.occ = s.occ ∧ s1.cinf = s.cinf ∧ s1.allowed = s.allowed ∧ s1.nh = s.nh ∧ s1.nt = s.nt ∧ s1.c = s.c) ∧
    (∀ s2 s3, DfsRestore s1 s2 → u2rs.search.Search.step_prime_out s2 side au pv = ok s3 → DfsRestore s s3)
  tests_frame : ∀ s1 side d t r nx au sv s2 ok1 fchg s3,
    (side = 0#i32 ∨ side = 1#i32) → NodeOk s1 →
    u2rs.search.Search.step_push s1 side d t nx au = ok (sv, s2) →
    u2rs.search.Search.step_tests s2 side d t r nx sv = ok ((ok1, fchg), s3) →
    TestsFrame s2 sv fchg s3

theorem collect_word_loop_state (s : Srch) (t : Std.I32) (v0 : alloc.vec.Vec Std.I32) (i0 : Std.I32)
    {r : Srch × alloc.vec.Vec Std.I32} (h : u2rs.search.Search.collect_word_loop s t v0 i0 = ok r) : r.1 = s := by
  unfold u2rs.search.Search.collect_word_loop at h
  refine loop_ok_inv _ (fun _ => True) (fun r => r.1 = s) ?_ (v0, i0) r trivial h
  rintro ⟨v, i⟩ cf - hb
  unfold u2rs.search.Search.collect_word_loop.body at hb
  dsimp only at hb
  split at hb
  · obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    have h' := Aeneas.Std.Result.ok_injective hb
    subst h'; trivial
  · have h' := Aeneas.Std.Result.ok_injective hb
    subst h'; rfl

theorem collect_restore (s : Srch) (t : Std.I32) (s' : Srch)
    (h : u2rs.search.Search.collect_word s t = ok s') : DfsRestore s s' := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨i, _, h1⟩ := bind_eq_ok h
  obtain ⟨i1, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨s1, v1⟩, hl, h3⟩ := bind_eq_ok h2
  have e : s1 = s := collect_word_loop_state _ _ _ _ hl
  change (Bind.bind (alloc.vec.Vec.push s1.collected v1) _) = ok s' at h3
  obtain ⟨c, _, h4⟩ := bind_eq_ok h3
  have h' := Aeneas.Std.Result.ok_injective h4
  subst h' e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ h => h⟩

end Main
end U2rs
