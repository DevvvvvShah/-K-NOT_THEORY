import U2rs.Proofs.Refine.Top
import U2rs.Proofs.Refine.WalkLive

/-! # The campaign (any N from 6 to `maxN`) misses no surviving word, given `WalkFinish` only -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- One unsplit run (`new`, `start`, `dfs`) that returns outputs every surviving word of length `n` (6 to `maxN`). -/
theorem search_misses_nothing (W : WalkFinish) {c : u2rs.cfg.Cfg} {s s1 s2 : Srch} (hc : Opts c)
    (h0 : u2rs.search.Search.new c = ok s) (h1 : u2rs.search.Search.start s = ok s1)
    (h2 : u2rs.search.Search.dfs s1 = ok s2) {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val)
    (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : wordInOut w s2 :=
  search_finds (walkAlive_of_finish W) hc h0 h1 h2 hS hNc hτ hW

/-- The campaign: `collect_prefixes split` lists a task such that every run of it that returns, on a worker that has
run any tasks before, outputs `w`. -/
theorem campaign_misses_nothing (W : WalkFinish) {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0) {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run :=
  campaign_finds (walkAlive_of_finish W) hc h0 hs1 hs2 hcol hS hNc hτ hW

end U2rs.Refine
