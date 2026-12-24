import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Main.Part3

/-! Part 4 of 5 of `U2rs.Proofs.Main` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Main

/-- Global restoration theorem (proved by mutual fixpoint induction on `step_body`, `dfs`,
`dfs_from`): EVERY `ok` run of `step_body`, `dfs`, or `dfs_from` — including Rust-only subtrees —
restores `DfsRestore s s'` and preserves `out` monotonically. -/
theorem dfs_restore_sound (hH : SearchStepHyps) :
    (∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s') ∧
    (∀ s s', NodeOk s → u2rs.search.Search.dfs s = ok s' → DfsRestore s s') ∧
    (∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      u2rs.search.Search.dfs_from s side t r d = ok s' → DfsRestore s s') := by
  let M1 (f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → f1 s side d t r = ok s' → DfsRestore s s'
  let M2 (f2 : Srch → Result Srch) : Prop :=
    ∀ s s', NodeOk s → f2 s = ok s' → DfsRestore s s'
  let M3 (f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → f3 s side t r d = ok s' → DfsRestore s s'
  have hadm1 : Lean.Order.admissible M1 := by
    have h : Lean.Order.admissible (fun f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side d t r y, f1 s side d t r = ok y → (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun d => Lean.Order.admissible_pi_apply _ fun t =>
      Lean.Order.admissible_pi_apply _ fun r =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s s')
    intro c hc hP s side d t r y hside hN hok
    exact h c hc (fun f hf s side d t r y hok hside hN => hP f hf s side d t r y hside hN hok) s side d t r y hok hside hN
  have hadm2 : Lean.Order.admissible M2 := by
    have h : Lean.Order.admissible (fun f2 : Srch → Result Srch =>
        ∀ s y, f2 s = ok y → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => admissible_result_ok (fun s' => NodeOk s → DfsRestore s s')
    intro c hc hP s y hN hok
    exact h c hc (fun f hf s y hok hN => hP f hf s y hN hok) s y hok hN
  have hadm3 : Lean.Order.admissible M3 := by
    have h : Lean.Order.admissible (fun f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side t r d y, f3 s side t r d = ok y → (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun t => Lean.Order.admissible_pi_apply _ fun r =>
      Lean.Order.admissible_pi_apply _ fun d =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s s')
    intro c hc hP s side t r d y hside hN hok
    exact h c hc (fun f hf s side t r d y hok hside hN => hP f hf s side t r d y hside hN hok) s side t r d y hok hside hN
  refine u2rs.search.Search.step_body.mutual_fixpoint_induct M1 M2 M3 hadm1 hadm2 hadm3 ?_ ?_ ?_
  · -- Step 1: `step_body`
    intro f2 ihDfs s side d t r s' hside hN hok
    obtain ⟨b, hprune, hok⟩ := bind_eq_ok hok
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
      exact DfsRestore.refl s
    | true =>
      try simp only [ite_true] at hok
      obtain ⟨from_p, hfrom, hok⟩ := bind_eq_ok hok
      obtain ⟨i0, hi0, hok⟩ := bind_eq_ok hok
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨nx, hnx, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, _, hok⟩ := bind_eq_ok hok
      try simp only [lift, bind_ok] at hok
      obtain ⟨⟨pv, s1⟩, hpin, hok⟩ := bind_eq_ok hok
      change (if pv.ok = true then _ else ok s1) = ok s' at hok
      obtain ⟨hFp_in, ⟨po, pc, pa, ph, pt, pcf⟩, hFp_out⟩ :=
        hH.prime_in_out s side d (IScalar.hcast .Usize i2) from_p r pv s1 hN hpin
      obtain ⟨hnxlt, hfree, hallow⟩ := prune_free s side d t r from_p i1 nx i0 hprune hfrom hi0 hi1 hnx hN.occ_len
      cases hpv : pv.ok with
      | false =>
        simp only [hpv, Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
        exact hFp_in hpv
      | true =>
        try simp only [hpv, ite_true] at hok
        obtain ⟨st_n, _, hok⟩ := bind_eq_ok hok
        obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := bind_eq_ok hok
        try dsimp only at hok
        obtain ⟨⟨⟨ok1, fchg⟩, s3⟩, htests, hok⟩ := bind_eq_ok hok
        try dsimp only at hok
        obtain ⟨s4, hrec, hok⟩ := bind_eq_ok hok
        obtain ⟨s5, hpop, hok⟩ := bind_eq_ok hok
        have hN1 : NodeOk { s1 with st := st_n } :=
          (hN.congr po pc pa ph pt pcf).congr rfl rfl rfl rfl rfl rfl
        have hfree1 : s1.occ.val[nx.val.toNat]! = 0#u8 := by rw [po]; exact hfree
        have hcin1 : (s1.cinf.val[nx.val.toNat]!).val < 128 := by
          rw [pc]; exact hN.clear _ hnxlt hfree hallow
        have hT := hH.tests_frame { s1 with st := st_n } side d t r nx (IScalar.hcast .Usize i2) sv s2 ok1 fchg s3
          hside hN1 hpush htests
        have P := push_inv { s1 with st := st_n } side d t nx (IScalar.hcast .Usize i2) hN1.occ_len hN1.cinf_len hpush
        have hN3 : NodeOk s3 := by
          have hf := P.frame
          have hal : s2.allowed = s1.allowed := by rw [show s2 = _ from hf]
          have hcc : s2.c = s1.c := by rw [show s2 = _ from hf]
          have key : s2.occ.val = s1.occ.val.set nx.val.toNat 1#u8 ∧
              s2.cinf.val = s1.cinf.val.set nx.val.toNat (s1.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
              0 ≤ s2.nh.val ∧ 0 ≤ s2.nt.val := by
            have h0 := hN1.nh0; have h1 := hN1.nt0
            rcases hside with hs | hs
            · have A := (P.head hs).1
              obtain ⟨a1, a2, a3, a4, -⟩ := A
              dsimp only at a1 a2 a3 a4 h0 h1
              exact ⟨a1, a2, by omega, by rw [a4]; exact h1⟩
            · have A := (P.tail (by rw [hs]; decide)).1
              obtain ⟨a1, a2, a3, a4, -⟩ := A
              dsimp only at a1 a2 a3 a4 h0 h1
              exact ⟨a1, a2, by rw [a4]; exact h0, by omega⟩
          obtain ⟨ko, kc, kh, kt⟩ := key
          refine ⟨by rw [hT.occ, ko, List.length_set, po]; exact hN.occ_len,
            by rw [hT.cinf, kc, List.length_set, pc]; exact hN.cinf_len,
            by rw [hT.allowed, hal, pa]; exact hN.allowed_len, ?_, ?_,
            by rw [hT.nh]; exact kh, by rw [hT.nt]; exact kt, by rw [hT.c, hcc, pcf]; exact hN.scope⟩
          intro p hp h0 ha
          rw [hT.occ, ko] at h0
          rw [hT.allowed, hal] at ha
          rw [hT.cinf, kc]
          by_cases hpn : p = nx.val.toNat
          · subst hpn
            rw [gsetv _ _ _ _ (by rw [po, hN.occ_len]; exact hp), if_pos rfl] at h0
            exact absurd h0 (by decide)
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
              ← List.getElem!_eq_getElem?_getD] at h0 ⊢
            rw [po] at h0; rw [pa] at ha; rw [pc]
            exact hN.clear p hp h0 ha
          · intro p hp
            rw [hT.cinf, kc, pc]
            by_cases hpn : p = nx.val.toNat
            · subst hpn
              rw [gsetv _ _ _ _ (by rw [hN.cinf_len]; exact hp), if_pos rfl]
              exact u8_low7_or128 _ (hN.clean _ hp)
            · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
                ← List.getElem!_eq_getElem?_getD]
              exact hN.clean p hp
        have hF34 : DfsRestore s3 s4 := by
          cases ok1 with
          | false =>
            simp only [Bool.false_eq_true, ite_false, ok.injEq] at hrec; subst hrec
            exact DfsRestore.refl s3
          | true =>
            try simp only [ite_true] at hrec
            obtain ⟨i3, _, hrec⟩ := bind_eq_ok hrec
            split at hrec
            · split at hrec
              · exact collect_restore s3 t s4 hrec
              · exact ihDfs s3 s4 hN3 hrec
            · exact ihDfs s3 s4 hN3 hrec
        have hF_st : DfsRestore s1 { s1 with st := st_n } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
           fun _ _ _ => rfl, fun _ h => h⟩
        have hF_pop := push_pop_restore { s1 with st := st_n } side d t nx
          (IScalar.hcast .Usize i2) sv s2 fchg s3 s4 s5 hside hN1 hfree1 hcin1 hpush hT hF34 hpop
        exact hFp_out s5 s' (hF_st.trans hF_pop) hok
  · -- Step 2: `dfs`
    intro f3 ihFrom s s' hN hok
    obtain ⟨t, _, hok⟩ := bind_eq_ok hok
    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
    by_cases hr1 : r = 1#i32
    · simp only [hr1, ite_true] at hok
      exact hH.closing_restore s s' hN hok
    · simp only [hr1, ite_false] at hok
      obtain ⟨side, hside, hok⟩ := bind_eq_ok hok
      have hside01 : side = 0#i32 ∨ side = 1#i32 := by
        split at hside
        · simp only [lift, bind_ok] at hside
          split at hside <;> (simp only [ok.injEq] at hside; subst hside; simp)
        · simp only [ok.injEq] at hside; subst hside; left; rfl
      by_cases had : s.c.adapt = 1#i32
      · simp only [had, ite_true] at hok
        by_cases halt : t >= s.c.alt
        · simp only [halt, ite_true] at hok
          by_cases ht2 : t >= 2#i32
          · simp only [ht2, ite_true] at hok
            obtain ⟨c0, _, hok⟩ := bind_eq_ok hok
            obtain ⟨c1, _, hok⟩ := bind_eq_ok hok
            by_cases hc0 : c0 = 0#i32
            · simp only [hc0, ite_true, ok.injEq] at hok; subst hok; exact DfsRestore.refl s
            · simp only [hc0, ite_false] at hok
              by_cases hc1 : c1 = 0#i32
              · simp only [hc1, ite_true, ok.injEq] at hok; subst hok; exact DfsRestore.refl s
              · simp only [hc1, ite_false] at hok
                obtain ⟨side1, hside1, hok⟩ := bind_eq_ok hok
                have hside1_01 : side1 = 0#i32 ∨ side1 = 1#i32 := by
                  split at hside1 <;> (simp only [ok.injEq] at hside1; subst hside1; simp)
                exact ihFrom s side1 t r 0#i32 s' hside1_01 hN hok
          · simp only [ht2, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
        · simp only [halt, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
      · simp only [had, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
  · -- Step 3: `dfs_from`
    intro f1 f3 ihBody ihFrom s side t r d s' hside hN hok
    by_cases hd6 : d < 6#i32
    · simp only [hd6, ite_true] at hok
      obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
      obtain ⟨d1, _, hok⟩ := bind_eq_ok hok
      have hF1 : DfsRestore s s1 := by
        by_cases hrep : t < s.replay_len
        · simp only [hrep, ite_true, lift, bind_ok] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · simp only [ok.injEq] at hs1; subst hs1; exact DfsRestore.refl s
          · exact ihBody s side d t r s1 hside hN hs1
        · simp only [hrep, ite_false] at hs1
          exact ihBody s side d t r s1 hside hN hs1
      exact hF1.trans (ihFrom s1 side t r d1 s' hside (hN.restore hF1) hok)
    · simp only [hd6, ite_false, ok.injEq] at hok; subst hok
      exact DfsRestore.refl s

/-- ASSUMED simulation facts (not proved, and not proved satisfiable) for a target word `w`: the invariant
`NodeInv` of the Rust states at L42 nodes, the leaf (`closing_sound`) and the simulation of one child step
(`step_enter`). -/
structure RefinementHyps (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) : Prop where
  step_hyps : SearchStepHyps
  node_rel : ∀ s occ st, NodeInv s occ st → Rel s occ st cfg.N ∧ Inv s ∧ L42.TreeL42.TInv st
  /-- the invariant survives a child step taken from the node (it does not survive arbitrary `DfsRestore`
  successors: `Inv` bounds the walk epochs, which `DfsRestore` does not mention) -/
  node_restore : ∀ s s' occ st (side d t r : Std.I32), NodeInv s occ st → (side = 0#i32 ∨ side = 1#i32) →
    u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s' → NodeInv s' occ st
  node_scope : ∀ s occ st, NodeInv s occ st → InScope s.c ∧ ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0
  node_cfg : ∀ s occ st, NodeInv s occ st →
    s.c.alt.val = 4 ∧ s.c.adapt.val = 1 ∧ s.c.n.val = cfg.N ∧ cfg.N ≤ maxN% ∧
    (s.nh.val + s.nt.val ≥ 4 → 1 ≤ st.H ∧ 1 ≤ st.T)
  closing_sound : ∀ s occ st s', NodeInv s occ st → st.H + st.T + 1 = cfg.N →
    w ∈ (L42.closeLeaf occ st L42.TreeL42.emptyAcc).out →
    u2rs.search.Search.closing s = ok s' → wordInOut w s'
  step_enter : ∀ s occ st (side d_l42 f : Nat) st' (d_r t r : Std.I32),
    NodeInv s occ st → (side = 0 ∨ side = 1) → d_l42 < 6 →
    d_r.val = (if side = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)) →
    t.val = (st.H + st.T : Int) → r.val = (f + 1 : Int) → st.H + st.T + (f + 1) = cfg.N →
    ¬ (st.H + st.T = 0 ∧ d_l42 = 4) →
    L42.TreeL42.stepOpt cfg side f occ st d_l42 = some st' →
    w ∈ (L42.TreeL42.childRes cfg f (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out →
    ∀ (s_out : Srch),
      u2rs.search.Search.step_body s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok s_out →
      ∃ s_child s_after,
        NodeInv s_child (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' ∧
        s_child.replay_len = s.replay_len ∧ s_child.replay = s.replay ∧
        s_child.collect_on = s.collect_on ∧ s_child.split_depth = s.split_depth ∧
        (s_child.collect_on = false ∨ t.val + 1 ≠ s_child.split_depth.val →
          u2rs.search.Search.dfs s_child = ok s_after ∧
          (∀ v ∈ s_after.out.val, v ∈ s_out.out.val))

/-- Goal 1 (`step_body_head` / `step_body_tail`): if L42 accepts a head (side 0) or tail (side 1)
step into `st'` and `dfs` emits `w` from `st'`, then Rust's `step_body` emits `encodeWord w` and
restores `DfsRestore`. -/
theorem RefinementHyps.nodeOk {cfg : L42.Cfg} {w : List Nat}
    {NodeInv : Srch → _root_.Array Bool → L42.St → Prop} (hRef : RefinementHyps cfg w NodeInv)
    {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv s occ st) : NodeOk s :=
  let ⟨hR, hI, _⟩ := hRef.node_rel s occ st h
  NodeOk.of_rel hI hR (hRef.node_scope s occ st h).1 (hRef.node_scope s occ st h).2

theorem step_body_contains {cfg : L42.Cfg} {w : List Nat}
    {NodeInv : Srch → _root_.Array Bool → L42.St → Prop}
    (hRef : RefinementHyps cfg w NodeInv)
    {s s_out : Srch} {occ : _root_.Array Bool} {st st' : L42.St}
    {side d_l42 f : Nat} {d_r t r : Std.I32}
    (hInv : NodeInv s occ st) (hside : side = 0 ∨ side = 1) (hd6 : d_l42 < 6)
    (hdr : d_r.val = (if side = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)))
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (f + 1 : Int))
    (hlen : st.H + st.T + (f + 1) = cfg.N)
    (hno4 : ¬ (st.H + st.T = 0 ∧ d_l42 = 4))
    (hcol_off : s.collect_on = false ∨ t.val + 1 ≠ s.split_depth.val)
    (hstep : L42.TreeL42.stepOpt cfg side f occ st d_l42 = some st')
    (hw_child : w ∈ (L42.TreeL42.childRes cfg f
      (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out)
    (ih : ∀ s_c s_a, NodeInv s_c (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' →
      s_c.replay_len = s.replay_len → s_c.replay = s.replay →
      s_c.collect_on = s.collect_on → s_c.split_depth = s.split_depth →
      u2rs.search.Search.dfs s_c = ok s_a → wordInOut w s_a)
    (hok : u2rs.search.Search.step_body s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok s_out) :
    DfsRestore s s_out ∧ wordInOut w s_out := by
  have hside_i32 : (if side = 0 then (0#i32 : Std.I32) else 1#i32) = 0#i32 ∨
      (if side = 0 then (0#i32 : Std.I32) else 1#i32) = 1#i32 := by
    rcases hside with rfl | rfl <;> simp
  have hRest := (dfs_restore_sound hRef.step_hyps).1 s _ d_r t r s_out hside_i32 (hRef.nodeOk hInv) hok
  obtain ⟨s_child, s_after, hInv_c, hrl, hrp, hco, hsd, hrec⟩ :=
    hRef.step_enter s occ st side d_l42 f st' d_r t r hInv hside hd6 hdr ht hr hlen hno4 hstep hw_child s_out hok
  obtain ⟨hdfs_ok, hout_sub⟩ := hrec (by rw [hco, hsd]; exact hcol_off)
  obtain ⟨v, hv_in, hv_eq⟩ := ih s_child s_after hInv_c hrl hrp hco hsd hdfs_ok
  exact ⟨hRest, v, hout_sub v hv_in, hv_eq⟩

/-! ## 5. Goal 3: `dfs_head_preserved` and `dfs_contains_L42` -/

/-- Pure L42 helper: once `st.hd` is non-empty, every word emitted by `L42.dfs` starts with
`st.hd.getLast?.getD 0` (used to rule out `d = 4` at `t = 0` via `TreeL42.searchPart_no4`). -/
theorem dfs_head_preserved (cfg : L42.Cfg) :
    ∀ f occ (st : L42.St) acc w,
      L42.TreeL42.TInv st → st.hd ≠ [] →
      w ∈ (L42.dfs cfg f occ st acc).2.out →
      w ∈ acc.out ∨ w.headD 0 = st.hd.getLast?.getD 0
  | 0, _, _, _, _, _, _, h => Or.inl h
  | f + 1, occ, st, acc, w, hT, hne, h => by
    have h0 := h
    rw [L42.TreeL42.dfs_succ] at h
    by_cases hf : f = 0
    · subst hf
      simp only [beq_self_eq_true, ite_true] at h
      unfold L42.closeLeaf at h
      dsimp only at h
      split at h
      · exact Or.inl h
      · rename_i c hc
        try dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with rfl | h'
          · right
            have hrev : st.hd.reverse ≠ [] := by simp [hne]
            cases hr : st.hd.reverse with
            | nil => exact absurd hr hrev
            | cons a rest =>
              have hgl : st.hd.getLast? = some a := by
                have := congrArg List.head? hr
                rw [List.head?_reverse] at this
                simpa using this
              simp [hgl]
          · exact Or.inl h'
        · exact Or.inl h
    · have hf_b : (f == 0) = false := beq_false_of_ne hf
      simp only [hf_b, Bool.false_eq_true, ite_false] at h
      by_cases hs2 : L42.chooseSide occ cfg.N st (f + 1) = 2
      · simp only [hs2, beq_self_eq_true, ite_true] at h; exact Or.inl h
      · rw [L42.TreeL42.dfs_children cfg f occ st acc w hf hs2] at h0
        rcases h0 with h | ⟨d, hd, hstep⟩
        · exact Or.inl h
        · right
          have hd6 : d < 6 := by simp at hd; omega
          unfold L42.TreeL42.dfsStep at hstep
          cases hso : L42.TreeL42.stepOpt cfg (L42.chooseSide occ cfg.N st (f + 1)) f occ st d with
          | none => simp [hso, L42.TreeL42.emptyAcc] at hstep
          | some st' =>
            simp only [hso] at hstep
            split at hstep
            · simp [L42.TreeL42.emptyAcc] at hstep
            · have hT' := L42.TreeL42.stepOpt_TInv hT hd6 hso
              have hhd' : st'.hd ≠ [] ∧ st'.hd.getLast? = st.hd.getLast? := by
                unfold L42.TreeL42.stepOpt at hso
                split at hso
                · obtain ⟨_, _, _, _, hhd_eq, _, _, _⟩ := L42.TreeL42.headStep_spec hso
                  rw [hhd_eq]
                  exact ⟨List.cons_ne_nil _ _, L42.TreeL42.cons_getLast d st.hd hne⟩
                · obtain ⟨_, _, _, _, hhd_eq, _, _, _⟩ := L42.TreeL42.tailStep_spec hso
                  rw [hhd_eq]; exact ⟨hne, rfl⟩
              unfold L42.TreeL42.childRes at hstep
              try dsimp only at hstep
              repeat' split at hstep
              all_goals first
                | (simp [L42.TreeL42.emptyAcc] at hstep; done)
                | (rcases dfs_head_preserved cfg f _ st' _ w hT' hhd'.1 hstep with h' | h'
                   · simp [L42.TreeL42.emptyAcc] at h'
                   · rw [h', hhd'.2])

/-- `dfs_from` visits every Rust direction `d ∈ [d0..5]` (when `t ≥ replay_len`) and preserves
all previously emitted words via `dfs_restore_sound`. -/
theorem dfs_from_visits_dir (hH : SearchStepHyps) (side : Std.I32) (hside : side = 0#i32 ∨ side = 1#i32)
    (t r : Std.I32) (d_target : Nat) (hdt : d_target < 6) (P : Srch → Prop) (hPN : ∀ s, P s → NodeOk s)
    (hPstep : ∀ s s' d, P s → u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s' → P s') :
    ∀ n (s s_out : Srch) (d0 : Std.I32),
      6 - d0.val.toNat ≤ n → 0 ≤ d0.val → d0.val.toNat ≤ d_target →
      s.replay_len.val ≤ t.val → P s →
      u2rs.search.Search.dfs_from s side t r d0 = ok s_out →
      ∃ (s_pre s_post : Srch) (d_i32 : Std.I32),
        d_i32.val = (d_target : Int) ∧
        DfsRestore s s_pre ∧ P s_pre ∧
        u2rs.search.Search.step_body s_pre side d_i32 t r = ok s_post ∧
        DfsRestore s_post s_out := by
  intro n
  induction n with
  | zero =>
    intro s s_out d0 hn h0 hle _ _ _
    omega
  | succ n ih =>
    intro s s_out d0 hn h0 hle hrep hPs hok
    rw [u2rs.search.Search.dfs_from] at hok
    have hdlt : d0 < 6#i32 := by scalar_tac
    simp only [hdlt, ite_true] at hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    obtain ⟨d1, hd1, hok⟩ := bind_eq_ok hok
    have hnot_rep : ¬ (t < s.replay_len) := by scalar_tac
    simp only [hnot_rep, ite_false] at hs1
    have hd1v : d1.val = d0.val + 1 := by
      have hs : d0 + 1#i32 ⦃ y => y.val = d0.val + 1 ⦄ := by
        step; all_goals omega
      have h' := ok_of_spec hs hd1
      exact h'
    have hF1 : DfsRestore s s1 := (dfs_restore_sound hH).1 s side d0 t r s1 hside (hPN s hPs) hs1
    have hPs1 : P s1 := hPstep s s1 d0 hPs hs1 hF1
    have hF2 : DfsRestore s1 s_out :=
      (dfs_restore_sound hH).2.2 s1 side t r d1 s_out hside (hPN s1 hPs1) hok
    by_cases heq : d0.val.toNat = d_target
    · exact ⟨s, s1, d0, by omega, DfsRestore.refl s, hPs, hs1, hF2⟩
    · obtain ⟨s_pre, s_post, d_i32, hd_v, hF_pre, hP_pre, hstep, hF_post⟩ :=
        ih s1 s_out d1 (by omega) (by omega) (by omega) (by rw [hF1.replay_len]; exact hrep) hPs1 hok
      exact ⟨s_pre, s_post, d_i32, hd_v, hF1.trans hF_pre, hP_pre, hstep, hF_post⟩

end Main
end U2rs
