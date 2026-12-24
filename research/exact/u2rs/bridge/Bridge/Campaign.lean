import Bridge.Bound
import Bridge.Kernel
import U2rs.Proofs.RangeCover
import L42.SP.Len8

/-! # Range campaigns at every even length give the lower bound

`lower_bound_of_search`: if at every even length below `L` the campaigns ran to the end and returned no word of the
knot, no polygon of the knot is shorter than `L`.  `lower_bound_of_campaigns`: if at every even `n` from 8 to `t.L - 2` the ranges of a campaign cover the task list
(`FinishedRange`), no polygon of the knot type of the reference is shorter than `t.L`.  The calls of one campaign may
have different options (`threads`): the task found by one call can be run by any other (`KernelFinds`).

The statement about the translated kernel is `kernelFinds` (`Bridge/Kernel.lean`): it is proved for every call
whose options satisfy `Opts`, so the theorems here assume nothing about the kernel.  What they still assume is that the
listed calls ran (`RangeCall.tasks`, `RangeCall.ran`). -/

set_option autoImplicit false

namespace U2rsBridge
open Aeneas Aeneas.Std Result
open Lean42 Lean42.Spec Lean42.LemmaM Lean42.MathPath L42 L42.SP L42.Col
open U2rs U2rs.Refine

/-- one accepted call `u2rs N --preset .. -range lo target -perm affine-phi-v1`, reported as `[lo, hi)`.
`L` is the task list and `A` the multiplier, the same for all calls of the campaign. -/
structure RangeCall (L : List (List Std.I32)) (A : Nat) (n : Nat) (Q : List Nat → Prop) where
  c : u2rs.cfg.Cfg
  lo : Nat
  hi : Nat
  hn : c.n.val = (n : Int)
  /-- the call built the task list `L` -/
  tasks : ∃ s0 s_col, u2rs.search.Search.new c = ok s0 ∧
    u2rs.search.Search.collect_prefixes s0 c.split = ok s_col ∧ s_col.collected.val.map (·.val) = L
  /-- every index of the range ran to its end on some worker, and every word it output satisfies `Q` -/
  ran : ∀ i, lo ≤ i → i < hi → (h : i < L.length) →
    ∃ s_w pre s_run, Worker c s_w ∧ pre.val = L[(A * i) % L.length]'(Nat.mod_lt _ (by omega)) ∧
      u2rs.search.Search.run_prefix s_w pre = ok s_run ∧
      ∀ w, IsPolygon w → w.length = n → U2rs.Main.wordInOut w s_run → Q w

/-- a finished range campaign at length `n` whose outputs all satisfy `Q` -/
structure FinishedRange (n : Nat) (Q : List Nat → Prop) where
  L : List (List Std.I32)
  A : Nat
  /-- the split depth, the same for all calls -/
  k : Nat
  calls : List (RangeCall L A n Q)
  /-- every call ran with options the code theorem covers, at split depth `k` -/
  opts : ∀ r ∈ calls, Opts r.c ∧ r.c.split.val = (k : Int)
  k1 : 1 ≤ k
  kn : k + 1 ≤ n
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

/-- a finished range campaign outputs every word with all rules, so every such word satisfies `Q` -/
theorem of_finishedRange {n : Nat} {Q : List Nat → Prop} (F : FinishedRange n Q) {w : List Nat} (h : AllRules w)
    (hl : w.length = n) (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) (hne : F.L ≠ []) : Q w := by
  have hT : 0 < F.L.length := List.length_pos_iff.2 hne
  have h8 : 8 ≤ n := hl ▸ survive_len8 h.2.1.1.1 (by
    obtain ⟨iv, hiv, -⟩ := RangeCover.coversCheck_sound _ _ F.cover 0 hT
    obtain ⟨r, hr, -⟩ := List.mem_map.1 hiv
    have := (F.opts r hr).1.n.2
    have := r.hn
    omega)
  have kernel : ∀ r ∈ F.calls, KernelFinds r.c F.k := fun r hr =>
    kernelFinds (F.opts r hr).1 (F.opts r hr).2 F.k1 (by rw [r.hn]; exact_mod_cast F.kn) (fun _ => by rw [r.hn]; exact_mod_cast h8)
  -- some call lists a task `v` of `w`; it is entry `j` of the common list
  obtain ⟨iv0, hiv0, -⟩ := RangeCover.coversCheck_sound _ _ F.cover 0 hT
  obtain ⟨r0, hr0, -⟩ := List.mem_map.1 hiv0
  obtain ⟨s0, s_col, h0, hcol, hL⟩ := r0.tasks
  obtain ⟨v, hv, hv2⟩ := (kernel r0 hr0).lists s0 s_col h0 hcol w h (by rw [r0.hn, hl]) hk
  obtain ⟨j, hj, hjv⟩ := List.getElem_of_mem (show v.val ∈ F.L by rw [← hL]; exact List.mem_map_of_mem hv)
  -- `j` is the image of a logical index `i`, and `i` lies in a finished call
  obtain ⟨⟨i, hi⟩, hij⟩ := RangeCover.affinePerm_surjective hT F.coprime ⟨j, hj⟩
  have hij' : (F.A * i) % F.L.length = j := congrArg Fin.val hij
  obtain ⟨iv, hiv, hlo, hhi⟩ := RangeCover.coversCheck_sound _ _ F.cover i hi
  obtain ⟨r, hr, rfl⟩ := List.mem_map.1 hiv
  obtain ⟨s_w, pre, s_run, hW, hpre, hrun, hsep⟩ := r.ran i hlo hhi hi
  have hpv : pre.val = v.val := by rw [hpre]; simp only [hij']; exact hjv
  exact hsep w h.1 hl
    ((kernel r hr).runs s_w pre s_run hW hrun w h (by rw [r.hn, hl]) hk (by rw [hpv]; exact hv2))

/-- **The lower bound from finished campaigns.** -/
theorem lower_bound_of_campaigns (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ []) (hL : t.L ≤ maxL%)
    (H : ∀ n, 8 ≤ n → n < t.L → n % 2 = 0 → ∃ F : FinishedRange n (fun w => sepW t w = true), F.L ≠ []) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  refine lower_bound_of_lengths t w0 hw0 hP href hq fun n h6 hn he w hw hall hl => ?_
  have h8 : 8 ≤ n := hl ▸ survive_len8 hall.2.1.1.1 (by omega)
  obtain ⟨F, hF⟩ := H n h8 hn he
  exact sep_of_sepW (of_finishedRange F hall hl ⟨KnotType (wpoly w0), knotClass _, hw⟩ hF)

/-- **If no search finds the knot, it has no short polygon.**  `P` is a prime knot (`PlanePrime`) that a unit square
does not make (not the unknot), and `L ≤ maxL`.  If at every even `n` from 8 to `L - 2` a range campaign ran to the end
and none of its output words denotes the knot of `P` or of its mirror image, then every polygon of that knot has
length at least `L`. -/
theorem lower_bound_of_search (P : List Pt) (hP : PlanePrime P) (hnt : ∀ u, KnotType P u → u.length ≠ 4)
    (L : Nat) (hL : L ≤ maxL%)
    (H : ∀ n, 8 ≤ n → n < L → n % 2 = 0 → ∃ F : FinishedRange n (fun w => ¬ KnotType P w), F.L ≠ []) :
    ∀ u, KnotType P u → L ≤ u.length := by
  intro u hu
  obtain ⟨w, hw, -, hmin, hr⟩ := rcFast_survivor P hP u hu
  refine Nat.le_trans ?_ (hmin u hu)
  apply Classical.byContradiction; intro hlt
  rcases hr with h4 | ⟨hall, -⟩
  · exact hnt w hw h4
  have h1 := hw.1.1
  have h2 := Lean42.Spec.isPolygon_length_even w hw.1
  have h8 : 8 ≤ w.length := survive_len8 hall.2.1.1.1 (by have := hnt w hw; omega)
  obtain ⟨F, hF⟩ := H w.length h8 (by omega) h2
  exact of_finishedRange F hall rfl ⟨KnotType P, knotClass P, hw⟩ hF hw

#print axioms of_finishedRange
#print axioms lower_bound_of_search
#print axioms lower_bound_of_campaigns

end U2rsBridge
