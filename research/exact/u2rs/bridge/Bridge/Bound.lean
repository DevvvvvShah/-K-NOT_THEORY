import Bridge.Join

/-! What a finished campaign proves about the minimum lattice length: the colour-count step
(`lower_bound_pruned` / `hsep` of `L42/MathPath/Pruned.lean`, of which `U2rs` has no copy) joined to the code
theorem.  The Rust kernel only outputs words; the separation of the outputs by colour counts is a hypothesis
here (`Sep`, stated with the definitions of `L42.Col`). -/

set_option autoImplicit false

namespace U2rsBridge
open Aeneas Aeneas.Std Result
open Lean42 Lean42.Spec Lean42.LemmaM Lean42.MathPath L42 L42.SP L42.Col
open U2rs U2rs.Refine

/-- the word `w` is not a polygon of the target: along some direction its diagram is regular and its colour
count is not allowed -/
def Sep (t : Target) (w : List Nat) : Prop :=
  ∃ qa ∈ t.qs, ∃ D ∈ colDirs, ∃ cs, diagram D w = some cs ∧ colCount qa.1 cs ∉ qa.2

/-- the reference polygon `w0` and the quandle table of the target -/
def RefOK (t : Target) (w0 : List Nat) : Prop :=
  ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v

/-- a unit square has a diagram without crossings -/
theorem square_diagram {w : List Nat} (hw : IsPolygon w) (h4 : w.length = 4) :
    (diagram ⟨7, 13, 31⟩ w).map List.length = some 0 := by
  obtain ⟨a, b, c, d, rfl⟩ : ∃ a b c d, w = [a, b, c, d] := by
    match w, h4 with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have key : ∀ a b c d : Fin 6, vtx [a.1, b.1, c.1, d.1] 4 = 0 → (vset [a.1, b.1, c.1, d.1]).Nodup →
      (diagram ⟨7, 13, 31⟩ [a.1, b.1, c.1, d.1]).map List.length = some 0 := by decide +kernel
  exact key ⟨a, hw.2.1 a (by simp)⟩ ⟨b, hw.2.1 b (by simp)⟩ ⟨c, hw.2.1 c (by simp)⟩ ⟨d, hw.2.1 d (by simp)⟩
    hw.2.2.1 hw.2.2.2

theorem sep_square {t : Target} {w0 w : List Nat} (href : RefOK t w0) (hq : t.qs ≠ []) (hw : IsPolygon w)
    (h4 : w.length = 4) : Sep t w := by
  obtain ⟨qa, hqa⟩ := List.exists_mem_of_ne_nil _ hq
  obtain ⟨⟨hp, -⟩, -, hbig⟩ := href qa hqa
  have h := square_diagram hw h4
  obtain ⟨cs, hcs, hl⟩ := Option.map_eq_some_iff.1 h
  have : cs = [] := List.length_eq_zero_iff.1 hl
  subst this
  refine ⟨qa, hqa, _, by simp [colDirs], [], hcs, fun hm => ?_⟩
  rw [colCount_nil] at hm
  have := hbig 1 hm
  have : 0 < qa.1.p ^ qa.1.k := Nat.pow_pos (by omega)
  omega

/-- **The colour step, for any way of covering each length.**  If at every even length `6 ≤ n < t.L` every
word with all rules (shortest in the knot type of the reference) is separated, the knot type has no word
shorter than `t.L`. -/
theorem lower_bound_of_lengths (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ [])
    (H : ∀ n, 6 ≤ n → n < t.L → n % 2 = 0 →
      ∀ w, KnotType (wpoly w0) w → AllRules w → w.length = n → Sep t w) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  intro u hu
  obtain ⟨w, hw, -, hmin, hr⟩ := rcFast_survivor _ hP u hu
  refine Nat.le_trans ?_ (hmin u hu)
  apply Classical.byContradiction; intro hlt
  have hpoly : IsPolygon w := hw.1
  have hsep : Sep t w := by
    rcases hr with h4 | ⟨hall, -⟩
    · exact sep_square href hq hpoly h4
    by_cases h4 : w.length = 4
    · exact sep_square href hq hpoly h4
    have h1 := hpoly.1
    have h2 := Lean42.Spec.isPolygon_length_even w hpoly
    exact H w.length (by omega) (by omega) h2 w hw hall rfl
  obtain ⟨qa, hqa, D, hD, cs, hcs, hnot⟩ := hsep
  exact hnot (colour_invariant t w0 hw0 href qa hqa D hD w cs hw hcs)

/-- a finished campaign at length `n = c.n` with the split `split`: every task listed by `collect_prefixes split` has a
run that returned, and every word of `n` letters in its output is separated -/
def Finished (c : u2rs.cfg.Cfg) (split : Std.I32) (t : Target) : Prop :=
  ∃ s0 s_col, u2rs.search.Search.new c = ok s0 ∧
    u2rs.search.Search.collect_prefixes s0 split = ok s_col ∧
    ∀ v ∈ s_col.collected.val, ∃ s_w pre s_run, Worker c s_w ∧ pre.val = v.val ∧
      u2rs.search.Search.run_prefix s_w pre = ok s_run ∧
      ∀ w, IsPolygon w → (w.length : Int) = c.n.val → U2rs.Main.wordInOut w s_run → Sep t w

theorem sep_of_finished {c : u2rs.cfg.Cfg} (hc : Opts c) {split : Std.I32} (hs1 : 1 ≤ split.val)
    (hs2 : split.val + 1 ≤ c.n.val) {t : Target} (hf : Finished c split t)
    {w : List Nat} (h : AllRules w) (hl : (w.length : Int) = c.n.val) (h8 : c.lib = true → 8 ≤ w.length)
    (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) : Sep t w := by
  obtain ⟨s0, s_col, h0, hcol, hrun⟩ := hf
  obtain ⟨v, hv, hout⟩ := campaign_finds_allRules hc h0 hs1 hs2 hcol h hl h8 hk
  obtain ⟨s_w, pre, s_run, hW, hpre, hr, hsep⟩ := hrun v hv
  exact hsep w h.1 hl (hout s_w pre s_run hW hpre hr)

/-- **What finished campaigns prove.**  If for every even length `6 ≤ n < t.L` there is a finished `u2rs` campaign
(options `Opts`, a split from 1 to `n - 1`, with `-lib` only when `8 ≤ n`), the knot type has no word shorter than
`t.L`. Nothing else is assumed about the lengths. -/
theorem lower_bound_of_campaigns (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ [])
    (H : ∀ n : Nat, 6 ≤ n → n < t.L → n % 2 = 0 → ∃ (c : u2rs.cfg.Cfg) (split : Std.I32), Opts c ∧
      c.n.val = (n : Int) ∧ (c.lib = true → 8 ≤ n) ∧ 1 ≤ split.val ∧ split.val + 1 ≤ n ∧ Finished c split t) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  refine lower_bound_of_lengths t w0 hw0 hP href hq fun n h6 hn he w hw hall hl => ?_
  obtain ⟨c, split, hc, hcn, h8, hs1, hs2, hf⟩ := H n h6 hn he
  exact sep_of_finished hc hs1 (by omega) hf hall (by omega) (fun e => by have := h8 e; omega)
    ⟨KnotType (wpoly w0), knotClass _, hw⟩

#print axioms campaign_finds_prime_knot
#print axioms lower_bound_of_lengths
#print axioms lower_bound_of_campaigns
#print axioms plane4OK_of_allRules
#print axioms outerRulesP_iff
#print axioms routeStmt_iff

end U2rsBridge
