import Bridge.Join

/-! # `KernelFinds` from `Opts`

`KernelFinds c k`: the task list built with `c.split` contains the task of every surviving word of length `c.n`,
and running that task on any worker that has `c` outputs the word.  Proved for every configuration that `Opts`
allows, so it widens as `Opts` does. -/

set_option autoImplicit false

namespace U2rsBridge
open Aeneas Aeneas.Std Result
open Lean42 Lean42.Spec Lean42.LemmaM Lean42.MathPath L42 L42.SP
open U2rs U2rs.Refine U2rs.WalkFinish

/-- what the code theorem gives for one configuration, in two halves.  The task is described by `IsTask`, which does
not mention the configuration; so the task found by one call can be run by another (they differ in `threads`). -/
structure KernelFinds (c : u2rs.cfg.Cfg) (k : Nat) : Prop where
  lists : ∀ s0 s_col, u2rs.search.Search.new c = ok s0 → u2rs.search.Search.collect_prefixes s0 c.split = ok s_col →
    ∀ w, AllRules w → (w.length : Int) = c.n.val → (∃ T : List Nat → Prop, KnotClass T ∧ T w) →
      ∃ v ∈ s_col.collected.val, IsTask w k v.val
  runs : ∀ s_w pre s_run, Worker c s_w → u2rs.search.Search.run_prefix s_w pre = ok s_run →
    ∀ w, AllRules w → (w.length : Int) = c.n.val → (∃ T : List Nat → Prop, KnotClass T ∧ T w) →
      IsTask w k pre.val → U2rs.Main.wordInOut w s_run

/-- the walk search misses no walk: the finishing argument with its tables proved -/
theorem walkAlive : WalkAlive :=
  walkAlive_of_finish (walkFinish_of_tables (finishHyps_of_tables U2rs.WalkFinish.tableHyps))

theorem kernelFinds {c : u2rs.cfg.Cfg} (hc : Opts c) {k : Nat} (hk : c.split.val = (k : Int)) (h1 : 1 ≤ k)
    (h2 : (k : Int) + 1 ≤ c.n.val) (h8 : c.lib = true → 8 ≤ c.n.val) : KernelFinds c k := by
  have hn50 := hc.n.2
  have hsplit : c.split.val.toNat = k := by omega
  refine ⟨fun s0 s_col h0 hcol w hall hl hkn => ?_, fun s_w pre s_run hw hrun w hall hl hkn ht => ?_⟩
  all_goals
    have hS := hall.2.1.1.1
    have hτ := hall.2.1.1.2
    have hw50 : w.length ≤ maxN% := by omega
    have hW := wordHyps_of_allRules c hall (fun e => by have := h8 e; omega) hw50 hkn
  · have hr := ready_new hc h0
    have := collect_finds walkAlive (split := c.split) hr.1 (by omega) (by rw [hr.2]; omega) hcol hS hw50
      (by rw [hr.2]; exact hl) hτ (by rw [hr.2]; exact hW)
    rwa [hsplit] at this
  · have hr := hw.ready hc hS hl hW
    exact run_prefix_finds walkAlive (k := k) hr.1 hrun hS hw50 (by rw [hr.2]; exact hl) hτ (by omega) ht
      (by rw [hr.2]; exact hW)

#print axioms kernelFinds

end U2rsBridge
