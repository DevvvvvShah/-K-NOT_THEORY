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
theorem wordHyps_of_allRules (c : u2rs.cfg.Cfg) {w : List Nat} (h : AllRules w) (h8 : 8 ≤ w.length)
    (hl : w.length ≤ 48) (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) : WordHyps c w :=
  ⟨fun _ => faceWord_of_allRules h hl, fun _ => ⟨h.1, h.2.1.2.1⟩, fun _ => faceWord_of_allRules h hl,
    fun _ => faceWord_of_allRules h hl, fun _ => ⟨h.2.1.1.1, hk, h.2.1.2.1, h8, hl⟩⟩

/-- a word of 48 letters with all rules is output by some task of the campaign -/
theorem campaign_finds_allRules {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0)
    (hcol : u2rs.search.Search.collect_prefixes s0 12#i32 = ok s_col)
    {w : List Nat} (h : AllRules w) (hl : w.length = 48) (hk : ∃ T : List Nat → Prop, KnotClass T ∧ T w) :
    ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → U2rs.Main.wordInOut w s_run :=
  campaign_misses_nothing_opts hc h0 hcol h.2.1.1.1 hl h.2.1.1.2 (wordHyps_of_allRules c h (by omega) (by omega) hk)

/-- **The joined theorem.**  `P` is a prime knot whose shortest lattice length is 48.  Then there is a word of
that knot type, of length 48, satisfying every rule, and a task listed by `collect_prefixes 12` such that every
run of it that returns outputs the word. -/
theorem campaign_finds_prime_knot {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0)
    (hcol : u2rs.search.Search.collect_prefixes s0 12#i32 = ok s_col)
    (P : List Pt) (hP : PlanePrime P) (h48 : ∃ u, KnotType P u ∧ u.length = 48)
    (hmin : ∀ u, KnotType P u → 48 ≤ u.length) :
    ∃ w, KnotType P w ∧ w.length = 48 ∧ AllRules w ∧
      ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
        u2rs.search.Search.run_prefix s_w pre = ok s_run → U2rs.Main.wordInOut w s_run := by
  obtain ⟨u, hu, hu48⟩ := h48
  obtain ⟨w, hw, hle, -, hr⟩ := rcFast_survivor P hP u hu
  have hge := hmin w hw
  have h48 : w.length = 48 := by omega
  rcases hr with h4 | ⟨hall, -⟩
  · omega
  exact ⟨w, hw, h48, hall, campaign_finds_allRules hc h0 hcol hall h48 ⟨KnotType P, knotClass P, hw⟩⟩

end U2rsBridge
