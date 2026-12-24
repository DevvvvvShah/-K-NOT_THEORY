import Bridge.Copies
import U2rs.Proofs.WalkFinish.GapWalk

/-! The two halves joined: for a prime knot type whose shortest length is 48, a shortest word that satisfies
every rule of `rcFast_survivor` is output by the translated Rust search. -/

set_option autoImplicit false

namespace U2rsBridge
open Aeneas Aeneas.Std Result
open Lean42 Lean42.Spec Lean42.LemmaM Lean42.MathPath L42 L42.SP
open U2rs U2rs.Refine

/-- every word hypothesis of the top theorem, for any options, follows from `AllRules` -/
theorem wordHyps_of_allRules (c : u2rs.cfg.Cfg) {w : List Nat} (h : AllRules w) (h8 : c.lib = true → 8 ≤ w.length)
    (hl : w.length ≤ maxN%) (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) : WordHyps c w :=
  ⟨fun _ => faceWord_of_allRules h hl, fun _ => ⟨h.1, h.2.1.2.1⟩, fun _ => faceWord_of_allRules h hl,
    fun _ => faceWord_of_allRules h hl, fun e => ⟨h.2.1.1.1, hk, h.2.1.2.1, h8 e, hl⟩,
    fun _ => ⟨h.2.1.1.1, planeOK_of_allRules h, outerRulesP_of_allRules h, plane4OK_of_allRules h⟩⟩

/-- a word with all rules, of length `n` (6 to `maxN`), is output by some task of the campaign (any split from 1 to `n - 1`) -/
theorem campaign_finds_allRules {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0) {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (h : AllRules w) (hl : (w.length : Int) = c.n.val) (h8 : c.lib = true → 8 ≤ w.length)
    (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) :
    ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → U2rs.Main.wordInOut w s_run :=
  campaign_misses_nothing_opts hc h0 hs1 hs2 hcol h.2.1.1.1 hl h.2.1.1.2
    (wordHyps_of_allRules c h h8 (by have := hc.n.2; omega) hk)

/-- **The joined theorem.**  `P` is a prime knot whose shortest lattice length is `c.n` (an even number from 6 to `maxN`).
Then there is a word of that knot type, of that length, satisfying every rule, and a task listed by
`collect_prefixes split` such that every run of it that returns outputs the word. -/
theorem campaign_finds_prime_knot {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0) {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    (P : List Pt) (hP : PlanePrime P) (hex : ∃ u, KnotType P u ∧ (u.length : Int) = c.n.val)
    (hmin : ∀ u, KnotType P u → c.n.val ≤ u.length) (h8 : c.lib = true → 8 ≤ c.n.val) :
    ∃ w, KnotType P w ∧ (w.length : Int) = c.n.val ∧ AllRules w ∧
      ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
        u2rs.search.Search.run_prefix s_w pre = ok s_run → U2rs.Main.wordInOut w s_run := by
  obtain ⟨u, hu, hun⟩ := hex
  obtain ⟨w, hw, hle, -, hr⟩ := rcFast_survivor P hP u hu
  have hge := hmin w hw
  have hwn : (w.length : Int) = c.n.val := by omega
  rcases hr with h4 | ⟨hall, -⟩
  · have := hc.n.1; omega
  exact ⟨w, hw, hwn, hall, campaign_finds_allRules hc h0 hs1 hs2 hcol hall hwn
    (fun e => by have := h8 e; omega) ⟨KnotType P, knotClass P, hw⟩⟩

end U2rsBridge
