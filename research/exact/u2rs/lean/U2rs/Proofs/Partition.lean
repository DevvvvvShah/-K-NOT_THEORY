import U2rs.Proofs.PartitionFrame

/-! # The split into tasks: `collect_prefixes` finds the prefix of every L42 word, `run_prefix` replays it

`partitionBridge` discharges `Main.PartitionBridge`, given that the two runs return `ok`.
Nothing here says anything about the hand-written driver; see `PartitionCampaign`. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Main

/-- ASSUMED, besides `RefinementHyps`: what one L42-accepted step does in Rust, stated about the state
`s3` between the tests and the recursion, so that it covers the collect run (which does not recurse at
the split depth).  `RefinementHyps.step_enter` speaks only of the recursing case, hence this. -/
structure AcceptHyps (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) :
    Prop where
  prime_off : ∀ s occ st, NodeInv s occ st → s.c.prime = false
  step_accept : ∀ s occ st (side d_l42 f : Nat) st' (d_r t r : Std.I32),
    NodeInv s occ st → (side = 0 ∨ side = 1) → d_l42 < 6 →
    d_r.val = (if side = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)) →
    t.val = (st.H + st.T : Int) → r.val = (f + 1 : Int) → st.H + st.T + (f + 1) = cfg.N →
    ¬ (st.H + st.T = 0 ∧ d_l42 = 4) →
    L42.TreeL42.stepOpt cfg side f occ st d_l42 = some st' →
    w ∈ (L42.TreeL42.childRes cfg f (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st'
      L42.TreeL42.emptyAcc).2.out →
    ∀ s_out, u2rs.search.Search.step_body s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok s_out →
      u2rs.search.Search.step_prune s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok true ∧
      ∀ nx au sv s2 x fchg s3,
        Pushed s (if side = 0 then 0#i32 else 1#i32) d_r t r nx au sv s2 x fchg s3 →
        x = true ∧ NodeInv s3 (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st'

/-- The child of `(occ, st)` by the L42 direction `d`, on the side L42 chooses, that contains `w`; `d_r`
is the letter Rust uses for it. -/
structure Child (cfg : L42.Cfg) (w : List Nat) (f : Nat) (occ : _root_.Array Bool) (st : L42.St)
    (d_l42 : Nat) (st' : L42.St) (d_r : Std.I32) : Prop where
  live : L42.chooseSide occ cfg.N st (f + 1) ≠ 2
  side : L42.chooseSide occ cfg.N st (f + 1) = 0 ∨ L42.chooseSide occ cfg.N st (f + 1) = 1
  d_lt : d_l42 < 6
  letter : d_r.val = (if L42.chooseSide occ cfg.N st (f + 1) = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int))
  no4 : ¬ (st.H + st.T = 0 ∧ d_l42 = 4)
  step : L42.TreeL42.stepOpt cfg (L42.chooseSide occ cfg.N st (f + 1)) f occ st d_l42 = some st'
  out : w ∈ (L42.TreeL42.childRes cfg f
    (occ.set! (if L42.chooseSide occ cfg.N st (f + 1) == 0 then st'.hdE else st'.tlE) true) st'
    L42.TreeL42.emptyAcc).2.out
  out_dfs : w ∈ (L42.dfs cfg f
    (occ.set! (if L42.chooseSide occ cfg.N st (f + 1) == 0 then st'.hdE else st'.tlE) true) st'
    L42.TreeL42.emptyAcc).2.out
  len : st'.H + st'.T = st.H + st.T + 1

/-- The occupancy of the child. -/
def childOcc (cfg : L42.Cfg) (f : Nat) (occ : _root_.Array Bool) (st st' : L42.St) : _root_.Array Bool :=
  occ.set! (if L42.chooseSide occ cfg.N st (f + 1) == 0 then st'.hdE else st'.tlE) true

/-- The Rust side of the node. -/
def sideOf (cfg : L42.Cfg) (f : Nat) (occ : _root_.Array Bool) (st : L42.St) : Std.I32 :=
  if L42.chooseSide occ cfg.N st (f + 1) = 0 then 0#i32 else 1#i32

theorem sideOf_01 (cfg : L42.Cfg) (f : Nat) (occ : _root_.Array Bool) (st : L42.St) :
    sideOf cfg f occ st = 0#i32 ∨ sideOf cfg f occ st = 1#i32 := by
  unfold sideOf; split <;> simp

theorem chooseSide_cases (occ : _root_.Array Bool) (N : Nat) (st : L42.St) (r : Nat)
    (h : L42.chooseSide occ N st r ≠ 2) : L42.chooseSide occ N st r = 0 ∨ L42.chooseSide occ N st r = 1 := by
  have e : L42.chooseSide occ N st r = L42.TreeL42.sideRule (st.H + st.T)
      ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ N st d r)
      ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ N st d r) := rfl
  unfold L42.TreeL42.sideRule at e
  split at e
  · omega
  · split at e
    · exact absurd e h
    · split at e <;> simp [e]

/-- An L42 word below an inner node lies in one of its children. -/
theorem pick_child (cfg : L42.Cfg) (w : List Nat) (hw_no4 : w.headD 0 ≠ 4) (f : Nat) (hf0 : f ≠ 0)
    (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (hRel : Rel s occ st cfg.N) (hT : L42.TreeL42.TInv st)
    (hw : w ∈ (L42.dfs cfg (f + 1) occ st L42.TreeL42.emptyAcc).2.out) :
    ∃ d_l42 st' d_r, Child cfg w f occ st d_l42 st' d_r := by
  have hw0 := hw
  rw [L42.TreeL42.dfs_succ] at hw
  have hf_b : (f == 0) = false := beq_false_of_ne hf0
  simp only [hf_b, Bool.false_eq_true, ite_false] at hw
  have hs2 : L42.chooseSide occ cfg.N st (f + 1) ≠ 2 := by
    intro h
    simp only [h, beq_self_eq_true, ite_true, L42.TreeL42.emptyAcc] at hw
    cases hw
  have h01 := chooseSide_cases _ _ _ _ hs2
  rw [L42.TreeL42.dfs_children cfg f occ st L42.TreeL42.emptyAcc w hf0 hs2] at hw0
  rcases hw0 with hw_empty | ⟨d, hd_mem, hw_step⟩
  · cases hw_empty
  have hd6 : d < 6 := by simp at hd_mem; omega
  unfold L42.TreeL42.dfsStep at hw_step
  cases hso : L42.TreeL42.stepOpt cfg (L42.chooseSide occ cfg.N st (f + 1)) f occ st d with
  | none => simp [hso, L42.TreeL42.emptyAcc] at hw_step
  | some st' =>
    simp only [hso] at hw_step
    split at hw_step
    · simp [L42.TreeL42.emptyAcc] at hw_step
    have hcr : w ∈ (L42.TreeL42.childRes cfg f
        (childOcc cfg f occ st st') st' L42.TreeL42.emptyAcc).2.out := by
      have e := L42.TreeL42.childRes_out cfg f (L42.TreeL42.dfs_out_append cfg f)
        (childOcc cfg f occ st st') st' { L42.TreeL42.emptyAcc with nodes := 1 }
      have h2 : w ∈ (L42.TreeL42.childRes cfg f (childOcc cfg f occ st st') st'
          { L42.TreeL42.emptyAcc with nodes := 1 }).2.out := hw_step
      rw [e] at h2
      simpa [L42.TreeL42.emptyAcc] using h2
    have hdfs_w : w ∈ (L42.dfs cfg f (childOcc cfg f occ st st') st' L42.TreeL42.emptyAcc).2.out := by
      have h3 := hcr
      unfold L42.TreeL42.childRes at h3
      dsimp only at h3
      generalize childOcc cfg f occ st st' = o1 at h3 ⊢
      repeat' split at h3
      all_goals first
        | exact h3
        | (simp [L42.TreeL42.emptyAcc] at h3; done)
        | (rw [L42.TreeL42.dfs_out_append] at h3
           simpa [L42.TreeL42.emptyAcc] using h3)
    have hno4_d : ¬ (st.H + st.T = 0 ∧ d = 4) := by
      rintro ⟨ht0, rfl⟩
      have hs0 : L42.chooseSide occ cfg.N st (f + 1) = 0 := by
        have e : L42.chooseSide occ cfg.N st (f + 1) = L42.TreeL42.sideRule (st.H + st.T)
            ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))
            ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) := rfl
        rw [e]; unfold L42.TreeL42.sideRule; simp [ht0]
      rw [hs0] at hso
      unfold L42.TreeL42.stepOpt at hso
      simp only [beq_self_eq_true, ite_true] at hso
      have hT' := L42.TreeL42.inv_headStep hT (by decide) hso
      obtain ⟨_, _, _, _, hhd', _, _, _⟩ := L42.TreeL42.headStep_spec hso
      have hhd_nil : st.hd = [] := List.eq_nil_of_length_eq_zero (by rw [hRel.hd_len]; omega)
      rw [hhd_nil] at hhd'
      have hhw : w ∈ (L42.dfs cfg f (occ.set! st'.hdE true) st' L42.TreeL42.emptyAcc).2.out := by
        simpa [childOcc, hs0] using hdfs_w
      rcases dfs_head_preserved cfg f _ st' L42.TreeL42.emptyAcc w hT' (by rw [hhd']; simp) hhw with he | he
      · cases he
      · rw [hhd'] at he; exact hw_no4 he
    have hrv6 : (if L42.chooseSide occ cfg.N st (f + 1) = 0 then d else L42.rv d) < 6 := by
      split; exact hd6; exact U2rsLeaf.rv_lt6 d hd6
    obtain ⟨d_r, hdr⟩ : ∃ d_r : Std.I32,
        d_r.val = ((if L42.chooseSide occ cfg.N st (f + 1) = 0 then d else L42.rv d : Nat) : Int) :=
      ⟨IScalar.ofInt _ (by scalar_tac), IScalar.ofInt_val_eq _⟩
    exact ⟨d, st', d_r, hs2, h01, hd6, by rw [hdr]; split <;> rfl, hno4_d, hso, hcr, hdfs_w,
      U2rsLeaf.stepOpt_len cfg _ f occ st st' d hso⟩

/-- At an inner node with a live side, `dfs` runs `dfs_from` on the side L42 chooses. -/
theorem dfs_side (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (f : Nat) (hf0 : f ≠ 0) (s s_out : Srch)
    (occ : _root_.Array Bool) (st : L42.St) (hInv : NodeInv s occ st) (hlen : st.H + st.T + (f + 1) = cfg.N)
    (hs2 : L42.chooseSide occ cfg.N st (f + 1) ≠ 2) (hok : u2rs.search.Search.dfs s = ok s_out) :
    ∃ t r : Std.I32, t.val = (st.H + st.T : Int) ∧ r.val = (f + 1 : Int) ∧
      u2rs.search.Search.dfs_from s (sideOf cfg f occ st) t r 0#i32 = ok s_out := by
  obtain ⟨hRel, hI, hT⟩ := hRef.node_rel s occ st hInv
  obtain ⟨halt4, had1, hN_eq, hN48, hHT_ge4⟩ := hRef.node_cfg s occ st hInv
  rw [u2rs.search.Search.dfs] at hok
  obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
  obtain ⟨r, hr, hok⟩ := bind_eq_ok hok
  have htv : t.val = (st.H + st.T : Int) := by
    have h := IScalar.add_equiv s.nh s.nt
    rw [ht] at h
    rw [h.2.1, hRel.hH, hRel.hT]
  have hrv : r.val = (f + 1 : Int) := by
    have h := IScalar.sub_equiv s.c.n t
    rw [hr] at h
    have := h.2.1
    omega
  refine ⟨t, r, htv, hrv, ?_⟩
  have hr_ne1 : ¬ (r = 1#i32) := fun h => by
    have := congrArg IScalar.val h
    have h1 : (1#i32).val = 1 := by simp
    omega
  simp only [hr_ne1, ite_false] at hok
  obtain ⟨side0, hside0, hok⟩ := bind_eq_ok hok
  unfold sideOf
  set side_L := L42.chooseSide occ cfg.N st (f + 1) with hside_L_def
  have hside_L_eq : side_L = L42.TreeL42.sideRule (st.H + st.T)
      ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))
      ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) := rfl
  have had1' : s.c.adapt = 1#i32 := IScalar.eq_of_val_eq had1
  simp only [had1', ite_true] at hok
  by_cases ht4 : st.H + st.T < 4
  · have hlt_alt : t < s.c.alt := by scalar_tac
    have hnot_ge : ¬ (t >= s.c.alt) := by scalar_tac
    simp only [hlt_alt, ite_true, lift, bind_ok] at hside0
    simp only [hnot_ge, ite_false] at hok
    have hside0_eq : side0 = if side_L = 0 then 0#i32 else 1#i32 := by
      have hrule : side_L = (st.H + st.T) % 2 := by
        rw [hside_L_eq]; unfold L42.TreeL42.sideRule; rw [if_pos ht4]
      have ht_lit : t = 0#i32 ∨ t = 1#i32 ∨ t = 2#i32 ∨ t = 3#i32 := by
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 by omega) with h | h | h | h
        · exact Or.inl (IScalar.eq_of_val_eq h)
        · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
        · exact Or.inr (Or.inr (Or.inl (IScalar.eq_of_val_eq h)))
        · exact Or.inr (Or.inr (Or.inr (IScalar.eq_of_val_eq h)))
      rcases ht_lit with h0 | h1 | h2 | h3
      · rw [h0] at hside0 htv; simp only [show (0#i32 &&& 1#i32 != 0#i32) = false by decide,
          Bool.false_eq_true, ite_false, ok.injEq] at hside0
        have : side_L = 0 := by simp at htv; omega
        rw [← hside0, if_pos this]
      · rw [h1] at hside0 htv; simp only [show (1#i32 &&& 1#i32 != 0#i32) = true by decide,
          ite_true, ok.injEq] at hside0
        have : side_L = 1 := by simp at htv; omega
        rw [← hside0, if_neg (by omega)]
      · rw [h2] at hside0 htv; simp only [show (2#i32 &&& 1#i32 != 0#i32) = false by decide,
          Bool.false_eq_true, ite_false, ok.injEq] at hside0
        have : side_L = 0 := by simp at htv; omega
        rw [← hside0, if_pos this]
      · rw [h3] at hside0 htv; simp only [show (3#i32 &&& 1#i32 != 0#i32) = true by decide,
          ite_true, ok.injEq] at hside0
        have : side_L = 1 := by simp at htv; omega
        rw [← hside0, if_neg (by omega)]
    rw [← hside0_eq]; exact hok
  · have hge4 : 4 ≤ st.H + st.T := by omega
    have hge_alt : t >= s.c.alt := by scalar_tac
    have hge2 : t >= 2#i32 := by scalar_tac
    simp only [hge_alt, hge2, ite_true] at hok
    obtain ⟨c0, hc0, hok⟩ := bind_eq_ok hok
    obtain ⟨c1, hc1, hok⟩ := bind_eq_ok hok
    obtain ⟨hH1, hT1⟩ := hHT_ge4 (by rw [hRel.hH, hRel.hT]; omega)
    have hc0v : c0.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1) : Nat) : Int) := by
      have hs := count_children_L42 hRel hI 0#i32 r (Or.inl rfl) (by omega) (by omega) hN48 hH1 hT1
      have h := ok_of_spec hs hc0
      simpa [show r.val.toNat = f + 1 by omega] using h
    have hc1v : c1.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1) : Nat) : Int) := by
      have hs := count_children_L42 hRel hI 1#i32 r (Or.inr rfl) (by omega) (by omega) hN48 hH1 hT1
      have h := ok_of_spec hs hc1
      simpa [show r.val.toNat = f + 1 by omega] using h
    have hndead : ¬ ([0, 1, 2, 3, 4, 5].countP (fun d => L42.headCheap occ cfg.N st d (f + 1)) = 0 ∨
        [0, 1, 2, 3, 4, 5].countP (fun d => L42.tailCheap occ cfg.N st d (f + 1)) = 0) := by
      intro hd
      exact hs2 ((L42.TreeL42.chooseSide_eq_two_iff occ cfg.N st (f + 1)).mpr ⟨hge4, hd⟩)
    have hc0_nz : ¬ (c0 = 0#i32) := fun h0 => hndead (Or.inl (by have := congrArg IScalar.val h0; simp at this; omega))
    have hc1_nz : ¬ (c1 = 0#i32) := fun h0 => hndead (Or.inr (by have := congrArg IScalar.val h0; simp at this; omega))
    simp only [hc0_nz, hc1_nz, ite_false] at hok
    obtain ⟨side1, hside1, hok⟩ := bind_eq_ok hok
    have hside1_eq : side1 = if side_L = 0 then 0#i32 else 1#i32 := by
      rw [hside_L_eq]; unfold L42.TreeL42.sideRule
      rw [if_neg (show ¬ st.H + st.T < 4 by omega)]
      have hzero_b : (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1)) == 0 ||
          ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) == 0) = false := by
        simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact not_or.mp hndead
      rw [if_neg (ne_true_of_eq_false hzero_b)]
      by_cases hlt_c : c1 < c0
      · simp only [hlt_c, ite_true, ok.injEq] at hside1; subst hside1
        have : ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) <
            ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1)) := by
          have : c1.val < c0.val := by scalar_tac
          omega
        simp [this]
      · simp only [hlt_c, ite_false, ok.injEq] at hside1; subst hside1
        have : ¬ (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) <
            ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))) := by
          have : c0.val ≤ c1.val := by scalar_tac
          omega
        simp [this]
    rw [← hside1_eq]; exact hok

section
variable {cfg : L42.Cfg} {w : List Nat} {NodeInv : Srch → _root_.Array Bool → L42.St → Prop}
  (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
include hRef hAcc hF

/-- One `step_body` along `w`: the node `s3` it enters, and the recursion it runs there. -/
theorem enter_child {f : Nat} {s s_post : Srch} {occ : _root_.Array Bool} {st st' : L42.St} {d_l42 : Nat}
    {d_r t r : Std.I32} (hInv : NodeInv s occ st) (hC : Child cfg w f occ st d_l42 st' d_r)
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (f + 1 : Int)) (hlen : st.H + st.T + (f + 1) = cfg.N)
    (hok : u2rs.search.Search.step_body s (sideOf cfg f occ st) d_r t r = ok s_post) :
    ∃ s3 s4, NodeInv s3 (childOcc cfg f occ st st') st' ∧ recurse u2rs.search.Search.dfs s3 t = ok s4 ∧
      s_post.out = s4.out ∧ s_post.collected = s4.collected ∧
      s3.code.val = s.code.val.set t.val.toNat d_r ∧ t.val.toNat < s.code.val.length ∧
      s3.replay = s.replay ∧ s3.replay_len = s.replay_len ∧ s3.collect_on = s.collect_on ∧
      s3.split_depth = s.split_depth := by
  have hH := hRef.step_hyps
  have hN := hRef.nodeOk hInv
  have hp := hAcc.prime_off _ _ _ hInv
  have ht0 : 0 ≤ t.val := by omega
  obtain ⟨hprune, hacc⟩ := hAcc.step_accept s occ st _ d_l42 f st' d_r t r hInv hC.side hC.d_lt
    hC.letter ht hr hlen hC.no4 hC.step hC.out s_post hok
  have hG := (dfs_keep hH hF).2.1
  rw [step_body_eq] at hok
  rcases step_body_cases hH hG (sideOf_01 cfg f occ st) hN hp ht0 hok with ⟨h, -⟩ |
    ⟨-, nx, au, sv, s2, x, fchg, s3, s4, hPu, hrec, h34, -, hpop, -⟩
  · unfold sideOf at h; rw [hprune] at h; simp at h
  obtain ⟨hx, hInv3⟩ := hacc nx au sv s2 x fchg s3 hPu
  subst hx
  simp only [ite_true] at hrec
  obtain ⟨hN3, hT, -, hcc, hrp, hrl, hco, hsd, -, -⟩ :=
    pushed_child hH (sideOf_01 cfg f occ st) hN hprune hPu
  have hFr := (pop_inv s4 _ au nx sv fchg (by rw [h34.occ]; exact hN3.occ_len)
    (by rw [h34.cinf]; exact hN3.cinf_len) hpop).2
  obtain ⟨st_n, -, hpush⟩ := hPu.push
  obtain ⟨hpc, hpl⟩ := push_code _ _ _ _ _ _ hpush
  dsimp only at hpc hpl
  rw [hcast_usize_nonneg t ht0] at hpc hpl
  have hp2 : s2.c.prime = false := by rw [hcc]; exact hp
  have d3 := (hF.tests_frame s2 _ _ _ _ _ _ _ s3 hp2 hPu.tests).2
  exact ⟨s3, s4, hInv3, hrec, by rw [show s_post = _ from hFr], by rw [show s_post = _ from hFr],
    by rw [d3, hpc], hpl, hT.replay.trans hrp, hT.replay_len.trans hrl, hT.collect_on.trans hco,
    hT.split_depth.trans hsd⟩

/-- `dfs_from` without replay reaches the direction `d` from a restored copy of the node. -/
theorem visit {f : Nat} {occ : _root_.Array Bool} {st : L42.St} {d_r t r : Std.I32}
    (ht : t.val = (st.H + st.T : Int)) (hd0 : 0 ≤ d_r.val) (hd6 : d_r.val < 6)
    {side : Std.I32} (hside : side = 0#i32 ∨ side = 1#i32) :
    ∀ (n : Nat) (s s_out : Srch) (d0 : Std.I32), (d_r.val - d0.val).toNat = n → 0 ≤ d0.val →
      d0.val ≤ d_r.val → s.replay_len.val ≤ t.val → NodeInv s occ st →
      u2rs.search.Search.dfs_from s side t r d0 = ok s_out →
      ∃ s_pre s_post, DfsRestore s s_pre ∧ NodeInv s_pre occ st ∧
        (∀ i < t.val.toNat, s_pre.code.val[i]! = s.code.val[i]!) ∧
        u2rs.search.Search.step_body s_pre side d_r t r = ok s_post ∧
        DfsRestore s_post s_out ∧ s_post.collected.val <+: s_out.collected.val := by
  have hH := hRef.step_hyps
  have ht0 : 0 ≤ t.val := by omega
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro s s_out d0 hn h0 hle hrep hInv hok
    have hN := hRef.nodeOk hInv
    have hp := hAcc.prime_off _ _ _ hInv
    rw [u2rs.search.Search.dfs_from] at hok
    have hdlt : d0 < 6#i32 := by scalar_tac
    simp only [hdlt, ite_true] at hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    obtain ⟨d1, hd1, hok⟩ := bind_eq_ok hok
    have hnot_rep : ¬ (t < s.replay_len) := by scalar_tac
    simp only [hnot_rep, ite_false] at hs1
    have hd1v : d1.val = d0.val + 1 := by
      have h := IScalar.add_equiv d0 1#i32
      rw [hd1] at h
      exact h.2.1
    have hF1 : DfsRestore s s1 := (dfs_restore_sound hH).1 s side d0 t r s1 hside hN hs1
    have hInv1 : NodeInv s1 occ st := hRef.node_restore s s1 occ st side d0 t r hInv hside hs1 hF1
    have hRel := (hRef.node_rel _ _ _ hInv).1
    have hRel1 := (hRef.node_rel _ _ _ hInv1).1
    have hdepth : t.val ≤ s.nh.val + s.nt.val := by rw [hRel.hH, hRel.hT]; omega
    have hdepth1 : t.val ≤ s1.nh.val + s1.nt.val := by rw [hF1.nh, hF1.nt]; exact hdepth
    have hk : ((t.val.toNat : Nat) : Int) ≤ t.val := by omega
    by_cases heq : d0.val = d_r.val
    · have e : d0 = d_r := IScalar.eq_of_val_eq heq
      subst e
      obtain ⟨hR, hK⟩ := (dfs_keep hH hF).2.2 s1 side t r d1 s_out hside (hN.restore hF1)
        (by rw [hF1.c]; exact hp) ht0 hok
      exact ⟨s, s1, DfsRestore.refl s, hInv, fun _ _ => rfl, hs1, hR,
        (hK t.val.toNat hk (by omega)).collected⟩
    · obtain ⟨s_pre, s_post, hR, hI, hc, hs, hR', hcol⟩ :=
        ih (d_r.val - d1.val).toNat (by omega) s1 s_out d1 rfl (by omega) (by omega)
          (by rw [hF1.replay_len]; exact hrep) hInv1 hok
      have hK1 := ((dfs_keep hH hF).1 s side d0 t r s1 hside hN hp ht0 hs1).2 t.val.toNat hk (by omega)
      exact ⟨s_pre, s_post, hF1.trans hR, hI, fun i hi => (hc i hi).trans (hK1.code i hi), hs, hR', hcol⟩

/-! ## The collect run -/

/-- The collect run stores, at the split depth, the letters of an L42 path to `w`. -/
inductive Path (cfg : L42.Cfg) (w : List Nat) :
    Nat → _root_.Array Bool → L42.St → List Std.I32 → Prop
  | nil {f occ st} : w ∈ (L42.dfs cfg f occ st L42.TreeL42.emptyAcc).2.out → Path cfg w f occ st []
  | cons {f occ st d_l42 st' d_r p} : f ≠ 0 → Child cfg w f occ st d_l42 st' d_r →
      Path cfg w f (childOcc cfg f occ st st') st' p → Path cfg w (f + 1) occ st (d_r :: p)

theorem collect_path (hw_no4 : w.headD 0 ≠ 4) :
    ∀ m f occ st (s s_out : Srch), NodeInv s occ st → st.H + st.T + f = cfg.N → 1 ≤ m → m < f →
      st.H + st.T + f ≤ 57 → s.collect_on = true → s.split_depth.val = (st.H + st.T + m : Int) →
      s.replay_len.val ≤ (st.H + st.T : Int) →
      w ∈ (L42.dfs cfg f occ st L42.TreeL42.emptyAcc).2.out →
      u2rs.search.Search.dfs s = ok s_out →
      ∃ p, p.length = m ∧ (∀ d ∈ p, 0 ≤ d.val ∧ d.val < 6) ∧ Path cfg w f occ st p ∧
        ∃ v ∈ s_out.collected.val,
          v.val = (List.range (st.H + st.T)).map (fun i => s.code.val[i]!) ++ p := by
  intro m
  induction m with
  | zero => intros; omega
  | succ m ih =>
    intro f occ st s s_out hInv hlen _ hmf h57 hcol hsplit hrep hw hok
    obtain ⟨f, rfl⟩ : ∃ g, f = g + 1 := ⟨f - 1, by omega⟩
    have hf0 : f ≠ 0 := by omega
    obtain ⟨hRel, hI, hT⟩ := hRef.node_rel s occ st hInv
    obtain ⟨d_l42, st', d_r, hC⟩ := pick_child cfg w hw_no4 f hf0 s occ st hRel hT hw
    obtain ⟨t, r, ht, hr, hfrom⟩ := dfs_side cfg w NodeInv hRef f hf0 s s_out occ st hInv hlen hC.live hok
    have hd0 : 0 ≤ d_r.val ∧ d_r.val < 6 := by
      rw [hC.letter]; split
      · have := hC.d_lt; omega
      · have := U2rsLeaf.rv_lt6 d_l42 hC.d_lt; omega
    obtain ⟨s_pre, s_post, hR, hInv_pre, hcode_pre, hstep, -, hpref⟩ :=
      visit hRef hAcc hF (f := f) ht hd0.1 hd0.2 (sideOf_01 cfg f occ st) _ s s_out 0#i32
        rfl (by simp) (by simp; omega) (by omega) hInv hfrom
    obtain ⟨s3, s4, hInv3, hrec, -, hcl, hcode, htlen, -, hrl, hco, hsd⟩ :=
      enter_child hRef hAcc hF hInv_pre hC ht hr hlen hstep
    have htn : t.val.toNat = st.H + st.T := by omega
    have hsplit3 : s3.split_depth.val = (st.H + st.T + (m + 1) : Int) := by
      rw [hsd, hR.split_depth, hsplit]; omega
    have hco3 : s3.collect_on = true := by rw [hco, hR.collect_on]; exact hcol
    -- the letters of the child
    have hletters : (List.range (st.H + st.T + 1)).map (fun i => s3.code.val[i]!) =
        (List.range (st.H + st.T)).map (fun i => s.code.val[i]!) ++ [d_r] := by
      rw [List.range_succ, List.map_append, List.map_singleton]
      congr 1
      · apply List.map_congr_left
        intro i hi
        rw [List.mem_range] at hi
        rw [hcode, ← hcode_pre i (by omega), List.getElem!_eq_getElem?_getD,
          List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      · rw [hcode, htn, List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega)]
        rfl
    have hlen' : st'.H + st'.T + f = cfg.N := by have := hC.len; omega
    unfold recurse at hrec
    obtain ⟨i, hi, hrec⟩ := bind_eq_ok hrec
    have hiv : i.val = t.val + 1 := by
      have h := IScalar.add_equiv t 1#i32
      rw [hi] at h
      exact h.2.1
    cases m with
    | zero =>
      have e : i = s3.split_depth := IScalar.eq_of_val_eq (by omega)
      simp only [e, ite_true, hco3] at hrec
      obtain ⟨-, v, hv, hvv⟩ := collect_word_spec s3 t (by omega) hrec
      refine ⟨[d_r], rfl, by simpa using hd0, .cons hf0 hC (.nil hC.out_dfs), v, ?_, ?_⟩
      · exact hpref.subset (by rw [hcl, hv]; simp)
      · rw [hvv, htn]; exact hletters
    | succ m =>
      have e : ¬ (i = s3.split_depth) := fun e => by
        have := congrArg IScalar.val e
        omega
      simp only [e, ite_false] at hrec
      obtain ⟨p, hpl, hpd, hpath, v, hv, hvv⟩ := ih f _ st' s3 s4 hInv3 hlen' (by omega) (by omega)
        (by have := hC.len; omega) hco3 (by rw [hsplit3]; have := hC.len; omega)
        (by rw [hrl, hR.replay_len]; have := hC.len; omega) hC.out_dfs hrec
      refine ⟨d_r :: p, by simp [hpl], ?_, .cons hf0 hC hpath, v, ?_, ?_⟩
      · intro d hd
        rcases List.mem_cons.mp hd with rfl | hd
        exacts [hd0, hpd d hd]
      · exact hpref.subset (by rw [hcl]; exact hv)
      · rw [hvv, show st'.H + st'.T = st.H + st.T + 1 from hC.len, hletters]
        simp

/-! ## The replay run -/

omit hAcc hF in
/-- While replaying, `dfs_from` skips to the replayed letter. -/
theorem replay_visit {side t r d_r : Std.I32} (hd6 : d_r.val < 6) (s s_out : Srch)
    (hrep : t.val < s.replay_len.val) (ht : 0 ≤ t.val) (hlt : t.val.toNat < s.replay.val.length)
    (hlet : s.replay.val[t.val.toNat]! = d_r) :
    ∀ (n : Nat) (d0 : Std.I32), (d_r.val - d0.val).toNat = n → 0 ≤ d0.val →
      u2rs.search.Search.dfs_from s side t r d0 = ok s_out → d0.val ≤ d_r.val →
      ∃ s_post d1, u2rs.search.Search.step_body s side d_r t r = ok s_post ∧
        u2rs.search.Search.dfs_from s_post side t r d1 = ok s_out := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro d0 hn h0 hok hle
    rw [u2rs.search.Search.dfs_from] at hok
    have hdlt : d0 < 6#i32 := by scalar_tac
    have hlt' : t < s.replay_len := by scalar_tac
    simp only [hdlt, hlt', ite_true] at hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    obtain ⟨d1, hd1, hok⟩ := bind_eq_ok hok
    have hd1v : d1.val = d0.val + 1 := by
      have h := IScalar.add_equiv d0 1#i32
      rw [hd1] at h
      exact h.2.1
    simp only [lift, bind_ok] at hs1
    obtain ⟨i1, hi1, hs1⟩ := bind_eq_ok hs1
    have hi1e : i1 = d_r := by
      rw [alloc.vec.Vec.index_slice_index] at hi1
      unfold alloc.vec.Vec.index_usize at hi1
      split at hi1
      · simp at hi1
      · rename_i y hy
        simp only [ok.injEq] at hi1; subst hi1
        change s.replay.val[(IScalar.hcast .Usize t).val]? = some y at hy
        rw [hcast_usize_nonneg t ht] at hy
        rw [← hlet, List.getElem!_eq_getElem?_getD, hy]; rfl
    subst i1
    by_cases heq : d0 = d_r
    · subst heq
      simp only [bne_self_eq_false, Bool.false_eq_true, ite_false] at hs1
      exact ⟨s1, d1, hs1, hok⟩
    · have hb : (d0 != d_r) = true := by simpa using heq
      simp only [hb, ite_true, ok.injEq] at hs1
      subst s1
      have hv : d0.val ≠ d_r.val := fun h => heq (IScalar.eq_of_val_eq h)
      exact ih (d_r.val - d1.val).toNat (by omega) d1 rfl (by omega) hok (by omega)

/-- Replaying the letters of a path reaches its end node, and runs the whole subtree of that node. -/
theorem replay_path (hw_no4 : w.headD 0 ≠ 4) :
    ∀ p f occ st (s s_out : Srch) (pre : List Std.I32), Path cfg w f occ st p →
      (∀ d ∈ p, 0 ≤ d.val ∧ d.val < 6) → NodeInv s occ st → st.H + st.T + f = cfg.N →
      s.collect_on = false → pre.length = st.H + st.T → s.replay.val = pre ++ p →
      s.replay_len.val = (st.H + st.T + p.length : Int) → u2rs.search.Search.dfs s = ok s_out →
      ∃ s_pre s_sub occ_pre st_pre f_rem,
        NodeInv s_pre occ_pre st_pre ∧ st_pre.H + st_pre.T + f_rem = cfg.N ∧ s_pre.collect_on = false ∧
        s_pre.replay_len.val ≤ (st_pre.H + st_pre.T : Int) ∧
        w ∈ (L42.dfs cfg f_rem occ_pre st_pre L42.TreeL42.emptyAcc).2.out ∧
        u2rs.search.Search.dfs s_pre = ok s_sub ∧ (∀ v ∈ s_sub.out.val, v ∈ s_out.out.val) := by
  have hH := hRef.step_hyps
  intro p
  induction p with
  | nil =>
    intro f occ st s s_out pre hpath _ hInv hlen hcol _ _ hrl hok
    cases hpath with
    | nil hw => exact ⟨s, s_out, occ, st, f, hInv, hlen, hcol, by simp at hrl; omega, hw, hok, fun _ h => h⟩
  | cons d_r p ih =>
    intro f occ st s s_out pre hpath hpd hInv hlen hcol hpre hrp hrl hok
    cases hpath with
    | @cons f _ _ d_l42 st' _ _ hf0 hC htail =>
      have hd0 := hpd d_r (by simp)
      obtain ⟨t, r, ht, hr, hfrom⟩ := dfs_side cfg w NodeInv hRef f hf0 s s_out occ st hInv hlen hC.live hok
      have htn : t.val.toNat = st.H + st.T := by omega
      obtain ⟨s_post, d1, hstep, hrest⟩ := replay_visit hRef hd0.2 s s_out
        (by rw [hrl]; simp; omega) (by omega) (by rw [hrp, htn]; simp; omega)
        (by rw [hrp, htn, ← hpre, List.getElem!_eq_getElem?_getD]; simp)
        _ 0#i32 rfl (by simp) hfrom (by simp; omega)
      obtain ⟨s3, s4, hInv3, hrec, hout, -, -, -, hrp3, hrl3, hco3, -⟩ :=
        enter_child hRef hAcc hF hInv hC ht hr hlen hstep
      have hco3' : s3.collect_on = false := by rw [hco3]; exact hcol
      have hrec' : u2rs.search.Search.dfs s3 = ok s4 := by
        unfold recurse at hrec
        obtain ⟨i, _, hrec⟩ := bind_eq_ok hrec
        split at hrec
        · simpa [hco3'] using hrec
        · exact hrec
      have hN := hRef.nodeOk hInv
      have hFs : DfsRestore s s_post :=
        (dfs_restore_sound hH).1 s _ d_r t r s_post (sideOf_01 cfg f occ st) hN hstep
      have hF2 : DfsRestore s_post s_out :=
        (dfs_restore_sound hH).2.2 s_post _ t r d1 s_out (sideOf_01 cfg f occ st) (hN.restore hFs) hrest
      obtain ⟨s_pre, s_sub, occ_pre, st_pre, f_rem, h1, h2, h3, h4, h5, h6, h7⟩ :=
        ih f _ st' s3 s4 (pre ++ [d_r]) htail (fun d hd => hpd d (List.mem_cons_of_mem _ hd)) hInv3
          (by have := hC.len; omega) hco3' (by simp [hpre, hC.len]) (by rw [hrp3, hrp]; simp)
          (by rw [hrl3, hrl]; have := hC.len; simp; omega) hrec'
      exact ⟨s_pre, s_sub, occ_pre, st_pre, f_rem, h1, h2, h3, h4, h5, h6,
        fun v hv => hF2.out_mono v (by rw [hout]; exact h7 v hv)⟩

end

/-! ## From the root -/

/-- `start` turns replaying and collecting off. -/
theorem start_flags (s s1 : Srch) (h : u2rs.search.Search.start s = ok s1) :
    s1.replay_len = 0#i32 ∧ s1.collect_on = false ∧ s1.replay.val = [] := by
  unfold u2rs.search.Search.start at h
  obtain ⟨⟨v, b⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨_, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨_, _⟩, -, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  simp only [ok.injEq] at h
  subst h
  refine ⟨rfl, rfl, ?_⟩
  simp [alloc.vec.Vec.clear] at hv1
  rw [← hv1]; rfl

/-- The L42 root. -/
def rootOcc : _root_.Array Bool := (_root_.Array.replicate L42.NS false).set! L42.ORG true
/-- The L42 root state. -/
def rootSt : L42.St := ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩

@[simp] theorem rootSt_H : rootSt.H = 0 := rfl
@[simp] theorem rootSt_T : rootSt.T = 0 := rfl

theorem deref_val {α} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by
  simp [alloc.vec.Vec.deref]

/-- ASSUMED: after `start` on the state `s` the root invariant holds, whatever the split/replay fields. -/
def RootInv (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) (s : Srch) : Prop :=
  ∀ s1, u2rs.search.Search.start s = ok s1 → ∀ sd co col rl rp,
    NodeInv { s1 with split_depth := sd, collect_on := co, collected := col, replay_len := rl, replay := rp }
      rootOcc rootSt

theorem searchPart_head_ne4 (cfg : L42.Cfg) (w : List Nat) (hw : w ∈ (L42.searchPart cfg).out) :
    w.headD 0 ≠ 4 := by
  have h := L42.TreeL42.searchPart_no4 cfg w hw
  cases w with
  | nil => simp
  | cons a rest => simpa using h

/-- `collect_prefixes` collects the split-depth prefix of every L42 word. -/
theorem collect_complete (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
    (hw : w ∈ (L42.searchPart cfg).out) (s0 s_col : Srch) (split : Std.I32) (hroot : RootInv NodeInv s0)
    (h1 : 1 ≤ split.val) (h2 : split.val < cfg.N) (hN : cfg.N ≤ 57)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col) :
    ∃ v ∈ s_col.collected.val, (v.val.length : Int) = split.val ∧ (∀ d ∈ v.val, 0 ≤ d.val ∧ d.val < 6) ∧
      Path cfg w cfg.N rootOcc rootSt v.val := by
  unfold u2rs.search.Search.collect_prefixes at hcol
  obtain ⟨s1, hs1, hcol⟩ := bind_eq_ok hcol
  obtain ⟨c0, -, hcol⟩ := bind_eq_ok hcol
  obtain ⟨s2, hs2, hcol⟩ := bind_eq_ok hcol
  simp only [ok.injEq] at hcol
  subst hcol
  obtain ⟨hrl, -, -⟩ := start_flags _ _ hs1
  have hInv := hroot s1 hs1 split true c0 s1.replay_len s1.replay
  have h0 : rootSt.H + rootSt.T = 0 := rfl
  have h0' : (rootSt.H : Int) + rootSt.T = 0 := by simp
  obtain ⟨p, hpl, hpd, hpath, v, hv, hvv⟩ := collect_path hRef hAcc hF (searchPart_head_ne4 cfg w hw)
    split.val.toNat cfg.N rootOcc rootSt _ s2 hInv (by rw [h0]; omega) (by omega) (by omega)
    (by rw [h0]; omega) rfl (by change split.val = _; simp; omega)
    (by change s1.replay_len.val ≤ _; rw [hrl]; simp) hw hs2
  rw [h0] at hvv
  simp only [List.range_zero, List.map_nil, List.nil_append] at hvv
  exact ⟨v, hv, by rw [hvv, hpl]; omega, by rw [hvv]; exact hpd, by rw [hvv]; exact hpath⟩

/-- `run_prefix` on such a prefix, from any state for which `start` gives the root, reaches the end node
of the path and runs its whole subtree. -/
theorem replay_complete (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
    (hw : w ∈ (L42.searchPart cfg).out) (s s_run : Srch) (hroot : RootInv NodeInv s) (pre : Slice Std.I32)
    (hpath : Path cfg w cfg.N rootOcc rootSt pre.val) (hpd : ∀ d ∈ pre.val, 0 ≤ d.val ∧ d.val < 6)
    (hlen : pre.val.length ≤ 57)
    (hrun : u2rs.search.Search.run_prefix s pre = ok s_run) :
    ∃ s_pre s_sub occ_pre st_pre f_rem,
      NodeInv s_pre occ_pre st_pre ∧ st_pre.H + st_pre.T + f_rem = cfg.N ∧ s_pre.collect_on = false ∧
      s_pre.replay_len.val ≤ (st_pre.H + st_pre.T : Int) ∧
      w ∈ (L42.dfs cfg f_rem occ_pre st_pre L42.TreeL42.emptyAcc).2.out ∧
      u2rs.search.Search.dfs s_pre = ok s_sub ∧ (∀ v ∈ s_sub.out.val, v ∈ s_run.out.val) := by
  unfold u2rs.search.Search.run_prefix at hrun
  obtain ⟨s1, hs1, hrun⟩ := bind_eq_ok hrun
  obtain ⟨c0, hc0, hrun⟩ := bind_eq_ok hrun
  obtain ⟨v1, hv1, hrun⟩ := bind_eq_ok hrun
  obtain ⟨i1, hi1, hrun⟩ := bind_eq_ok hrun
  obtain ⟨-, hco, -⟩ := start_flags _ _ hs1
  have hc0v : c0.val = [] := by
    simp [alloc.vec.Vec.clear] at hc0
    rw [← hc0]; rfl
  have hv1v := run_prefix_loop_spec pre c0 hc0v hv1
  have hi1v : i1.val = (pre.val.length : Int) := by
    simp only [lift, ok.injEq] at hi1
    subst hi1
    rw [UScalar.hcast_val_eq]
    have e : (Slice.len pre).val = pre.val.length := by simp
    rw [e]
    simp only [IScalarTy.I32_numBits_eq]
    rw [Int.bmod_eq_of_le] <;> omega
  have hInv := hroot s1 hs1 s1.split_depth s1.collect_on s1.collected i1 v1
  have h0 : rootSt.H + rootSt.T = 0 := rfl
  exact replay_path hRef hAcc hF (searchPart_head_ne4 cfg w hw) pre.val cfg.N rootOcc rootSt _ s_run []
    hpath hpd hInv (by rw [h0]; omega) hco (by rw [h0]; rfl) hv1v
    (by change i1.val = _; rw [hi1v]; simp) hrun

/-- `PartitionBridge`, discharged: given that `collect_prefixes` and the `run_prefix` of every task return
`ok` (termination and freedom from panics are not proved). -/
theorem partitionBridge (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
    (hw : w ∈ (L42.searchPart cfg).out) (s0 s_col : Srch) (split : Std.I32) (hroot : RootInv NodeInv s0)
    (h1 : 1 ≤ split.val) (h2 : split.val < cfg.N) (hN : cfg.N ≤ 57)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    (hrun : ∀ t < s_col.collected.val.length, ∃ s_run,
      u2rs.search.Search.run_prefix s0 (alloc.vec.Vec.deref (s_col.collected.val[t]!)) = ok s_run) :
    PartitionBridge cfg s0 split w NodeInv := by
  obtain ⟨v, hv, hvl, hvd, hpath⟩ :=
    collect_complete cfg w NodeInv hRef hAcc hF hw s0 s_col split hroot h1 h2 hN hcol
  obtain ⟨t, ht, hget⟩ := List.getElem_of_mem hv
  obtain ⟨s_run, hr⟩ := hrun t ht
  have e : s_col.collected.val[t]! = v := by
    rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem ht, hget]; rfl
  have hr' := hr
  rw [e] at hr'
  obtain ⟨s_pre, s_sub, occ_pre, st_pre, f_rem, a1, a2, a3, a4, a5, a6, a7⟩ :=
    replay_complete cfg w NodeInv hRef hAcc hF hw s0 s_run hroot (alloc.vec.Vec.deref v)
      (by rw [deref_val]; exact hpath) (by rw [deref_val]; exact hvd) (by rw [deref_val]; omega) hr'
  exact ⟨s_col, hcol, t, ht, s_run, s_pre, s_sub, occ_pre, st_pre, f_rem, hr, a1, a2, a3, a4, a5, a6, a7⟩

end U2rs.Main
