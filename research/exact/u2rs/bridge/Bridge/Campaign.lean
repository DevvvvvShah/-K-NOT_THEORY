import Bridge.Bound
import U2rs.Proofs.RangeCover
import L42.SP.Len8

/-! # Range campaigns at every even length give the lower bound

`lower_bound_of_campaigns`: if at every even `n` from 8 to `t.L - 2` the ranges of a campaign cover the task list
(`FinishedRange`), no polygon of the knot type of the reference is shorter than `t.L`.  The calls of one campaign may
have different options (`threads`): the task found by one call can be run by any other (`KernelFinds`).

The statement about the translated kernel enters as the hypothesis `FinishedRange.kernel`.  It is still to be proved
from `Opts` for every `n` (plan/07_top.md, step 1); until then these theorems are conditional on it. -/

set_option autoImplicit false

namespace U2rsBridge
open Aeneas Aeneas.Std Result
open Lean42 Lean42.Spec Lean42.LemmaM Lean42.MathPath L42 L42.SP L42.Col
open U2rs U2rs.Refine

/-- what the code theorem gives for one configuration, in two halves.  The task is described by `IsTask`, which does not
mention the configuration; so the task found by one call can be run by another call (they differ in `threads`). -/
structure KernelFinds (c : u2rs.cfg.Cfg) (k : Nat) : Prop where
  lists : ∀ s0 s_col, u2rs.search.Search.new c = ok s0 → u2rs.search.Search.collect_prefixes s0 c.split = ok s_col →
    ∀ w, AllRules w → (w.length : Int) = c.n.val → (∃ T : List Nat → Prop, KnotClass T ∧ T w) →
      ∃ v ∈ s_col.collected.val, IsTask w k v.val
  runs : ∀ s_w pre s_run, Worker c s_w → u2rs.search.Search.run_prefix s_w pre = ok s_run →
    ∀ w, AllRules w → (w.length : Int) = c.n.val → (∃ T : List Nat → Prop, KnotClass T ∧ T w) →
      IsTask w k pre.val → U2rs.Main.wordInOut w s_run

/-- one accepted call `u2rs N --preset .. -range lo target -perm affine-phi-v1`, reported as `[lo, hi)`.
`L` is the task list and `A` the multiplier, the same for all calls of the campaign. -/
structure RangeCall (L : List (List Std.I32)) (A : Nat) (n : Nat) (t : Target) where
  c : u2rs.cfg.Cfg
  lo : Nat
  hi : Nat
  hn : c.n.val = (n : Int)
  /-- the call built the task list `L` -/
  tasks : ∃ s0 s_col, u2rs.search.Search.new c = ok s0 ∧
    u2rs.search.Search.collect_prefixes s0 c.split = ok s_col ∧ s_col.collected.val.map (·.val) = L
  /-- every index of the range ran to its end on some worker, and every word it output is separated -/
  ran : ∀ i, lo ≤ i → i < hi → (h : i < L.length) →
    ∃ s_w pre s_run, Worker c s_w ∧ pre.val = L[(A * i) % L.length]'(Nat.mod_lt _ (by omega)) ∧
      u2rs.search.Search.run_prefix s_w pre = ok s_run ∧
      ∀ w, IsPolygon w → w.length = n → U2rs.Main.wordInOut w s_run → sepW t w = true

/-- a finished range campaign at length `n` for the target `t` -/
structure FinishedRange (n : Nat) (t : Target) where
  L : List (List Std.I32)
  A : Nat
  /-- the split depth, the same for all calls -/
  k : Nat
  calls : List (RangeCall L A n t)
  kernel : ∀ r ∈ calls, KernelFinds r.c k
  coprime : Nat.Coprime A L.length
  cover : RangeCover.coversCheck L.length (calls.map fun r => ⟨r.lo, r.hi⟩) = true

theorem sep_of_sepW {t : Target} {w : List Nat} (h : sepW t w = true) : Sep t w := by
  obtain ⟨qa, hqa, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨D, hDm, hD⟩ := List.any_eq_true.1 h1.2
  unfold sepCheckD at hD
  split at hD
  · simp at hD
  · rename_i cs hcs
    refine ⟨qa, hqa, D, hDm, cs, hcs, ?_⟩
    split at hD
    · simp at hD
    · rename_i v hv
      rw [countCert_sound qa.1 cs v h1.1 hv]
      simpa using hD

/-- a finished range campaign separates every word with all rules -/
theorem sep_of_finishedRange {n : Nat} {t : Target} (F : FinishedRange n t) {w : List Nat} (h : AllRules w)
    (hl : w.length = n) (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) (hne : F.L ≠ []) : Sep t w := by
  have hT : 0 < F.L.length := List.length_pos_iff.2 hne
  -- some call lists a task `v` of `w`; it is entry `j` of the common list
  obtain ⟨iv0, hiv0, -⟩ := RangeCover.coversCheck_sound _ _ F.cover 0 hT
  obtain ⟨r0, hr0, -⟩ := List.mem_map.1 hiv0
  obtain ⟨s0, s_col, h0, hcol, hL⟩ := r0.tasks
  obtain ⟨v, hv, hv2⟩ := (F.kernel r0 hr0).lists s0 s_col h0 hcol w h (by rw [r0.hn, hl]) hk
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (show v.val ∈ F.L by rw [← hL]; exact List.mem_map_of_mem hv)
  -- `j` is the image of a logical index `i`, and `i` lies in a finished call
  obtain ⟨⟨i, hi⟩, hij⟩ := RangeCover.affinePerm_surjective hT F.coprime ⟨j, hj⟩
  have hij' : (F.A * i) % F.L.length = j := congrArg Fin.val hij
  obtain ⟨iv, hiv, hlo, hhi⟩ := RangeCover.coversCheck_sound _ _ F.cover i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hiv
  obtain ⟨s_w, pre, s_run, hW, hpre, hrun, hsep⟩ := r.ran i hlo hhi hi
  have hpv : pre.val = v.val := by rw [hpre]; simp only [hij']; exact hjv
  exact sep_of_sepW (hsep w h.1 hl
    ((F.kernel r hr).runs s_w pre s_run hW hrun w h (by rw [r.hn, hl]) hk (by rw [hpv]; exact hv2)))

/-- **The lower bound from finished campaigns.** -/
theorem lower_bound_of_campaigns (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ []) (hL : t.L ≤ 54)
    (H : ∀ n, 8 ≤ n → n < t.L → n % 2 = 0 → ∃ F : FinishedRange n t, F.L ≠ []) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  refine lower_bound_of_lengths t w0 hw0 hP href hq fun n h6 hn he w hw hall hl => ?_
  have h8 : 8 ≤ n := hl ▸ survive_len8 hall.2.1.1.1 (by omega)
  obtain ⟨F, hF⟩ := H n h8 hn he
  exact sep_of_finishedRange F hall hl ⟨KnotType (wpoly w0), knotClass _, hw⟩ hF

#print axioms sep_of_finishedRange
#print axioms lower_bound_of_campaigns

end U2rsBridge
