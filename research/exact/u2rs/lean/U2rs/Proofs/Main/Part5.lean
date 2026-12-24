import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Main.Part4

/-! Part 5 of 5 of `U2rs.Proofs.Main` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Main

/-- Goal 3 (`dfs_contains_L42`): by induction on L42 fuel `f`, whenever `collect_on = false` and
`replay_len ≤ st.H + st.T`, every L42 word `w` (with `w.headD 0 ≠ 4`) emitted by `L42.dfs cfg f`
is emitted by Rust's `search.Search.dfs`. -/
theorem dfs_contains_L42 (cfg : L42.Cfg) (w : List Nat) (hw_no4 : w.headD 0 ≠ 4)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) :
    ∀ f s s_out occ st,
      NodeInv s occ st →
      st.H + st.T + f = cfg.N →
      s.collect_on = false →
      s.replay_len.val ≤ (st.H + st.T : Int) →
      w ∈ (L42.dfs cfg f occ st L42.TreeL42.emptyAcc).2.out →
      u2rs.search.Search.dfs s = ok s_out →
      wordInOut w s_out := by
  intro f
  induction f with
  | zero =>
    intro _ _ _ _ _ _ _ _ hw _
    simp [L42.dfs, L42.TreeL42.emptyAcc] at hw
  | succ f ih =>
    intro s s_out occ st hInv hlen hcol hrep hw hok
    obtain ⟨hRel, hI, hT⟩ := hRef.node_rel s occ st hInv
    obtain ⟨halt4, had1, hN_eq, hN48, hHT_ge4⟩ := hRef.node_cfg s occ st hInv
    rw [u2rs.search.Search.dfs] at hok
    obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
    obtain ⟨r, hr, hok⟩ := bind_eq_ok hok
    have htv : t.val = (st.H + st.T : Int) := by
      have hs : s.nh + s.nt ⦃ y => y.val = s.nh.val + s.nt.val ⦄ := by
        step; all_goals (have := hRel.hH; have := hRel.hT; have := hRel.hHT; first | omega | scalar_tac | (simp_all; done) | (simp_all; omega))
      rw [ok_of_spec hs ht, hRel.hH, hRel.hT]
    have hrv : r.val = (f + 1 : Int) := by
      have hs : s.c.n - t ⦃ y => y.val = s.c.n.val - t.val ⦄ := by
        step; all_goals (have := hRel.hH; have := hRel.hT; have := hRel.hHT; have := htv; have := hN_eq; scalar_tac)
      rw [ok_of_spec hs hr, hN_eq, htv]; omega
    have hw0 := hw
    rw [L42.TreeL42.dfs_succ] at hw
    by_cases hf0 : f = 0
    · subst hf0
      simp only [beq_self_eq_true, ite_true] at hw
      have hr1 : r = 1#i32 := IScalar.eq_of_val_eq (by simp; omega)
      simp only [hr1, ite_true] at hok
      exact hRef.closing_sound s occ st s_out hInv (by omega) hw hok
    · have hf_b : (f == 0) = false := beq_false_of_ne hf0
      simp only [hf_b, Bool.false_eq_true, ite_false] at hw
      have hr_ne1 : ¬ (r = 1#i32) := fun h => by
        have := congrArg IScalar.val h
        have h1 : (1#i32).val = 1 := by simp
        omega
      simp only [hr_ne1, ite_false] at hok
      obtain ⟨side0, hside0, hok⟩ := bind_eq_ok hok
      -- Show Rust enters `dfs_from s side_r t r 0#i32` with `side_r` matching `L42.chooseSide`
      by_cases hs2 : L42.chooseSide occ cfg.N st (f + 1) = 2
      · simp only [hs2, beq_self_eq_true, ite_true, L42.TreeL42.emptyAcc] at hw
        cases hw
      · rw [L42.TreeL42.dfs_children cfg f occ st L42.TreeL42.emptyAcc w hf0 hs2] at hw0
        rcases hw0 with hw_empty | ⟨d_l42, hd_mem, hw_step⟩
        · cases hw_empty
        · have hd6 : d_l42 < 6 := by simp at hd_mem; omega
          set side_L := L42.chooseSide occ cfg.N st (f + 1) with hside_L_def
          have hside_L_eq : side_L = L42.TreeL42.sideRule (st.H + st.T)
              ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))
              ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) := rfl
          have hside_01 : side_L = 0 ∨ side_L = 1 := by
            unfold L42.TreeL42.sideRule at hside_L_eq
            split at hside_L_eq
            · omega
            · split at hside_L_eq
              · exact absurd hside_L_eq hs2
              · split at hside_L_eq <;> simp [hside_L_eq]
          -- Extract `dfs_from s (if side_L = 0 then 0#i32 else 1#i32) t r 0#i32 = ok s_out`
          have hdfs_from : u2rs.search.Search.dfs_from s (if side_L = 0 then 0#i32 else 1#i32) t r 0#i32 = ok s_out := by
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
          -- Unpack `hw_step` to get `stepOpt ... d_l42 = some st'` and `w ∈ childRes ...`
          unfold L42.TreeL42.dfsStep at hw_step
          cases hso : L42.TreeL42.stepOpt cfg side_L f occ st d_l42 with
          | none => simp [hso, L42.TreeL42.emptyAcc] at hw_step
          | some st' =>
            simp only [hso] at hw_step
            split at hw_step
            · simp [L42.TreeL42.emptyAcc] at hw_step
            · have hcr : w ∈ (L42.TreeL42.childRes cfg f
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out := by
                have e := L42.TreeL42.childRes_out cfg f (L42.TreeL42.dfs_out_append cfg f)
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                  { L42.TreeL42.emptyAcc with nodes := 1 }
                have h2 : w ∈ (L42.TreeL42.childRes cfg f
                    (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                    { L42.TreeL42.emptyAcc with nodes := 1 }).2.out := hw_step
                rw [e] at h2
                simpa [L42.TreeL42.emptyAcc] using h2
              have hdfs_w : w ∈ (L42.dfs cfg f
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out := by
                have h3 := hcr
                unfold L42.TreeL42.childRes at h3
                dsimp only at h3
                generalize (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) = o1 at h3 ⊢
                repeat' split at h3
                all_goals first
                  | exact h3
                  | (simp [L42.TreeL42.emptyAcc] at h3; done)
                  | (rw [L42.TreeL42.dfs_out_append] at h3
                     simpa [L42.TreeL42.emptyAcc] using h3)
              have hno4_d : ¬ (st.H + st.T = 0 ∧ d_l42 = 4) := by
                rintro ⟨ht0, rfl⟩
                have hs0 : side_L = 0 := by rw [hside_L_eq]; unfold L42.TreeL42.sideRule; simp [ht0]
                rw [hs0] at hso
                unfold L42.TreeL42.stepOpt at hso
                simp only [beq_self_eq_true, ite_true] at hso
                have hT' := L42.TreeL42.inv_headStep hT (by decide) hso
                obtain ⟨_, _, _, _, hhd', _, _, _⟩ := L42.TreeL42.headStep_spec hso
                have hhd_nil : st.hd = [] := List.eq_nil_of_length_eq_zero (by rw [hRel.hd_len]; omega)
                rw [hhd_nil] at hhd'
                have hhw : w ∈ (L42.dfs cfg f (occ.set! st'.hdE true) st' L42.TreeL42.emptyAcc).2.out := by
                  simpa [hs0] using hdfs_w
                rcases dfs_head_preserved cfg f _ st' L42.TreeL42.emptyAcc w hT' (by rw [hhd']; simp) hhw with he | he
                · cases he
                · rw [hhd'] at he; exact hw_no4 he
              -- Rust's direction is `d_rust = if side_L = 0 then d_l42 else L42.rv d_l42`
              let d_rust : Nat := if side_L = 0 then d_l42 else L42.rv d_l42
              have hdr_lt6 : d_rust < 6 := by
                dsimp only [d_rust]; split; exact hd6; exact U2rsLeaf.rv_lt6 d_l42 hd6
              have hside_i : (if side_L = 0 then (0#i32 : Std.I32) else 1#i32) = 0#i32 ∨
                  (if side_L = 0 then (0#i32 : Std.I32) else 1#i32) = 1#i32 := by
                rcases hside_01 with h | h <;> simp [h]
              obtain ⟨s_pre, s_post, d_i32, hd_v, hF_pre, hInv_pre, hsb_ok, hF_post⟩ :=
                dfs_from_visits_dir hRef.step_hyps (if side_L = 0 then 0#i32 else 1#i32) hside_i
                  t r d_rust hdr_lt6 (fun s => NodeInv s occ st) (fun _ h => hRef.nodeOk h)
                  (fun a b d h hsb hR => hRef.node_restore a b occ st _ d t r h hside_i hsb hR)
                  6 s s_out 0#i32 (by decide) (by decide) (by simp)
                  (by omega) hInv hdfs_from
              have hlen' : st'.H + st'.T + f = cfg.N := by
                have := U2rsLeaf.stepOpt_len cfg side_L f occ st st' d_l42 hso; omega
              have hw_dfs' := hdfs_w
              have hw_cr := hcr
              have hd_v' : d_i32.val = (if side_L = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)) := by
                rw [hd_v]; dsimp only [d_rust]; split <;> rfl
              obtain ⟨_, hw_post⟩ := step_body_contains hRef hInv_pre hside_01 hd6 hd_v' htv hrv hlen
                hno4_d (Or.inl (by rw [hF_pre.collect_on]; exact hcol)) hso hw_cr
                (fun s_c s_a hInv_c hrl _ hco _ hdfs_c =>
                  ih s_c s_a (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                    hInv_c hlen' (by rw [hco, hF_pre.collect_on]; exact hcol)
                    (by rw [hrl, hF_pre.replay_len]; omega) hw_dfs' hdfs_c)
                hsb_ok
              exact hF_post.wordInOut hw_post

/-! ## 6. Goal 4: `start`, `run_prefix`, `collect_prefixes`, and `rust_contains_L42_conditional` -/

/-- `run_prefix_loop` copies `pre[0..pre.len)` into `replay`. -/
theorem run_prefix_loop_spec (pre : Slice Std.I32) (v0 : alloc.vec.Vec Std.I32) (hv0 : v0.val = [])
    {v1 : alloc.vec.Vec Std.I32}
    (hok : u2rs.search.Search.run_prefix_loop v0 pre 0#usize = ok v1) :
    v1.val = pre.val := by
  unfold u2rs.search.Search.run_prefix_loop at hok
  refine loop_ok_inv
    (fun p => u2rs.search.Search.run_prefix_loop.body pre p.1 p.2)
    (fun p => p.2.val ≤ pre.val.length ∧ p.1.val = pre.val.take p.2.val)
    (fun r => r.val = pre.val)
    ?_ (v0, 0#usize) v1 ⟨by simp, by simp [hv0]⟩ hok
  rintro ⟨v, i⟩ cf ⟨hle, htake⟩ hbody
  unfold u2rs.search.Search.run_prefix_loop.body at hbody
  by_cases hilt : i < Slice.len pre
  · simp only [hilt, ite_true] at hbody
    have hilt' : i.val < pre.val.length := by scalar_tac
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨v', hv', hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hi2e : i2 = pre.val[i.val]'hilt' := by
      have hs : Slice.index_usize pre i ⦃ y => y = pre.val[i.val]'hilt' ⦄ := by
        step; all_goals (first | assumption | (simp; omega) | omega)
      have h' := ok_of_spec hs hi2
      exact h'
    have hv'e : v'.val = v.val ++ [i2] := push_ok_val hv'
    have hi3v : i3.val = i.val + 1 := by
      have hs : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄ := by
        step; all_goals (first | assumption | (simp; omega) | omega)
      have h' := ok_of_spec hs hi3
      exact h'
    dsimp only at hle htake ⊢
    refine ⟨by omega, ?_⟩
    rw [hv'e, htake, hi2e, hi3v, List.take_succ, List.getElem?_eq_getElem hilt']
    simp
  · simp only [hilt, ite_false, ok.injEq] at hbody; subst hbody
    dsimp only at hle htake ⊢
    have hieq : i.val = pre.val.length := by scalar_tac
    rw [htake, hieq, List.take_length]

/-- Top-level unsplit containment theorem: running Rust's `dfs` from the started root state
(with `collect_on = false`, `replay_len = 0`) emits every word of `L42.searchPart cfg`. -/
theorem rust_dfs_contains_L42_conditional (cfg : L42.Cfg) (s_init s_start s_final : Srch)
    (w : List Nat) (hw : w ∈ (L42.searchPart cfg).out)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv)
    (hstart : u2rs.search.Search.start s_init = ok s_start)
    (hinit_inv : NodeInv s_start ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
      ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩)
    (hstart_flags : s_start.collect_on = false ∧ s_start.replay_len.val = 0)
    (hdfs : u2rs.search.Search.dfs s_start = ok s_final) :
    wordInOut w s_final := by
  have hno4_head : w.head? ≠ some 4 := L42.TreeL42.searchPart_no4 cfg w hw
  have hno4 : w.headD 0 ≠ 4 := by
    cases hw_c : w with
    | nil => simp
    | cons a rest =>
      rw [hw_c] at hno4_head
      simpa using hno4_head
  exact dfs_contains_L42 cfg w hno4 NodeInv hRef cfg.N s_start s_final
    ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
    ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩
    hinit_inv (by simp) hstart_flags.1 (by omega) hw hdfs

/-- Partitioned Rust search output (union over all parts `r < M`, matching `src/driver.rs` `run`):
`rustOut s_init split M` is the set of encoded words emitted by `run_prefix` over all task prefixes
collected by `collect_prefixes s_init split` (each task index `t` belongs to part `r = t % M`). -/
def rustOut (s_init : Srch) (split : Std.I32) (M : Nat) (wb : List Std.U8) : Prop :=
  ∃ s_col tasks,
    u2rs.search.Search.collect_prefixes s_init split = ok s_col ∧
    tasks = s_col.collected.val ∧
    ∃ r < M, ∃ t < tasks.length, t % M = r ∧
      ∃ s_run, u2rs.search.Search.run_prefix s_init (alloc.vec.Vec.deref (tasks[t]!)) = ok s_run ∧
        ∃ v ∈ s_run.out.val, v.val = wb

/-- Replay/partition bridge hypothesis (matching `driver.rs` `collect_prefixes` + `run_prefix`):
for a word `w` found in L42, `collect_prefixes` collects its depth-`split` Rust task prefix `pre`
at some index `t`, and replaying `pre` via `run_prefix` reaches the depth-`split` node `(s_pre, occ_pre, st_pre)`
with `NodeInv` and `w` in `L42.dfs` from that node. -/
structure PartitionBridge (cfg : L42.Cfg) (s_init : Srch) (split : Std.I32) (w : List Nat)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) : Prop where
  collected : ∃ s_col,
    u2rs.search.Search.collect_prefixes s_init split = ok s_col ∧
    ∃ t < s_col.collected.val.length,
      ∃ s_run s_pre s_sub occ_pre st_pre f_rem,
        u2rs.search.Search.run_prefix s_init (alloc.vec.Vec.deref (s_col.collected.val[t]!)) = ok s_run ∧
        NodeInv s_pre occ_pre st_pre ∧
        st_pre.H + st_pre.T + f_rem = cfg.N ∧
        s_pre.collect_on = false ∧
        s_pre.replay_len.val ≤ (st_pre.H + st_pre.T : Int) ∧
        w ∈ (L42.dfs cfg f_rem occ_pre st_pre L42.TreeL42.emptyAcc).2.out ∧
        u2rs.search.Search.dfs s_pre = ok s_sub ∧
        (∀ v ∈ s_sub.out.val, v ∈ s_run.out.val)

/-- CONDITIONAL form of Goal 4: containment over all parts `r < M` (`PROOF_PLAN.md` Target) GIVEN the
unproved bundles `RefinementHyps` (which contains `SearchStepHyps`) and `PartitionBridge`. Neither is
proved satisfiable, so this is not a proof that the Rust search outputs the L42 words.

    w ∈ (L42.searchPart cfg).out  →  encodeWord w ∈ rustOut s_init split M

-/
theorem rust_contains_L42_conditional (cfg : L42.Cfg) (s_init : Srch) (split : Std.I32) (M : Nat)
    (hM : 0 < M) (w : List Nat) (hw : w ∈ (L42.searchPart cfg).out)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv)
    (hPart : PartitionBridge cfg s_init split w NodeInv) :
    rustOut s_init split M (encodeWord w) := by
  have hno4_head : w.head? ≠ some 4 := L42.TreeL42.searchPart_no4 cfg w hw
  have hno4 : w.headD 0 ≠ 4 := by
    cases hw_c : w with
    | nil => simp
    | cons a rest =>
      rw [hw_c] at hno4_head
      simpa using hno4_head
  obtain ⟨s_col, hcol, t, ht, s_run, s_pre, s_sub, occ_pre, st_pre, f_rem,
    hrun, hInv_pre, hlen_pre, hcol_f, hrep_le, hw_sub, hdfs_sub, hout_sub⟩ := hPart.collected
  obtain ⟨v, hv_in, hv_eq⟩ :=
    dfs_contains_L42 cfg w hno4 NodeInv hRef f_rem s_pre s_sub occ_pre st_pre
      hInv_pre hlen_pre hcol_f hrep_le hw_sub hdfs_sub
  exact ⟨s_col, s_col.collected.val, hcol, rfl, t % M, Nat.mod_lt t hM, t, ht, rfl,
    s_run, hrun, v, hout_sub v hv_in, hv_eq⟩

end Main
end U2rs
