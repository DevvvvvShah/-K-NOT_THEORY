/-
  L42.Final — the lower bounds of the second paper.

  For a knot class T (closed under the elementary moves, `KnotClass`; `KnotType P` is one by
  `Lean42.knotClass`) and a target t (a claimed bound t.L and quandles with the colouring counts of the
  knot), the theorem `no_short2` says: if
  * `TopHypQ T t`: every regular diagram of every polygon of T has, for each quandle q of t, a colouring
    count in the list given for q (the invariance of quandle colourings, Joyce 1982, applied to the
    counts of the knot; see L42/Col/Diagram.lean), and
  * `CompCert2 t rc`: every word of length 4 that is a polygon, and every word that the search returns
    for an even length 4 <= n < t.L (every part of the run configuration rc), passes the separation test
    `sepW t` (some quandle of t, some direction: a regular diagram whose count is not in the list),
  then every word of T has at least t.L letters.

  Proof.  Take a word w0 of T with fewer than t.L letters.  The normal form (`exists_survivor2`, DMON1-
  DMON8) gives a word w of T, not longer and of least length in T, that has 4 letters or `Survive2`.  In the second case the search
  for length |w| returns w in one of its parts (`search_complete`, the PanDMONium theorem).  In both
  cases w passes `sepW t`, so some regular diagram of w has a count outside the list (`sepCheck_sound`),
  against `TopHypQ`.

  The computation `CompCert2` is one Boolean per (length, part): `checkPart2 t rc n r`
  (`compCert2_of_checks`), evaluated by the executable `search42` with the `check` option.
-/
import L42.SP.Main
import L42.Col.Check

namespace L42
open Lean42.Spec L42.SP L42.Col

/-- a target knot: the claimed bound `L` and a list of quandles, each with the allowed counts -/
structure Target where
  name : String
  L : Nat
  qs : List (LQ × List Nat)
  /-- the knot is prime; Lemma 3 (`PlaneHyp`) is only claimed for prime knots -/
  isPrime : Bool

/-- the topological hypothesis: the counts of every regular diagram of every polygon of T are allowed -/
def TopHypQ (T : List Nat → Prop) (t : Target) : Prop :=
  ∀ qa ∈ t.qs, ∀ (D : V3) (w : List Nat) (cs : List Crossing), T w → diagram D w = some cs →
    colCount qa.1 cs ∈ qa.2

/-- the separation test: for some quandle of t (with p > 0), some direction gives a regular diagram of w
    whose count is not allowed -/
def sepW (t : Target) (w : List Nat) : Bool :=
  t.qs.any fun qa => decide (0 < qa.1.p) && sepCheck qa.1 qa.2 w

theorem sepW_sound (T : List Nat → Prop) (t : Target) (hTop : TopHypQ T t) (w : List Nat) (hw : T w)
    (h : sepW t w = true) : False := by
  obtain ⟨qa, hqa, h1⟩ := List.any_eq_true.1 h
  simp only [Bool.and_eq_true, decide_eq_true_eq] at h1
  obtain ⟨D, cs, hcs, hnot⟩ := sepCheck_sound qa.1 qa.2 w h1.1 h1.2
  exact hnot (hTop qa hqa D w cs hw hcs)

/-- how the search was split for each length: split depth, number of parts, GW3 window, budget, and
    the lengths with the DMON9 plane test (off unless given) -/
structure RunCfg where
  split : Nat → Nat
  parts : Nat → Nat
  lo : Nat → Nat
  hi : Nat → Nat
  lim : Nat
  plane : Nat → Bool := fun _ => false
  /-- the lengths with the per-plane travel test (U2 `-aotp`); it needs no hypothesis on the knot class -/
  aotp : Nat → Bool := fun _ => false
  /-- the lengths with the face test (U2 `-face`, lemma F1); it needs no hypothesis on the knot class -/
  face : Nat → Bool := fun _ => false

/-- part r of the search for length n -/
def runPart (rc : RunCfg) (n r : Nat) : Acc :=
  searchPart (cfgOf n (rc.split n) (rc.parts n) r (rc.lo n) (rc.hi n) rc.lim (rc.plane n) (rc.aotp n) (rc.face n))

instance (w : List Nat) : Decidable (IsPolygon w) := by unfold IsPolygon; infer_instance

/-- every 4-letter polygon passes the separation test -/
def squareCheck (t : Target) : Bool := (allVecs 4 6).all fun w => !decide (IsPolygon w) || sepW t w

/-- the finite computation for target t -/
def CompCert2 (t : Target) (rc : RunCfg) : Prop :=
  squareCheck t = true ∧
    ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 → ∀ r, r < rc.parts n → ∀ w ∈ (runPart rc n r).out, sepW t w = true

/-- one part of the computation, as a closed Boolean term -/
def checkPart2 (t : Target) (rc : RunCfg) (n r : Nat) : Bool := (runPart rc n r).out.all (sepW t)

theorem compCert2_of_checks (t : Target) (rc : RunCfg) (hsq : squareCheck t = true)
    (h : ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 → ∀ r, r < rc.parts n → checkPart2 t rc n r = true) :
    CompCert2 t rc :=
  ⟨hsq, fun n h6 hL he r hr w hw => List.all_eq_true.1 (h n h6 hL he r hr) w hw⟩

/-- An interval `[lo, hi)` of part or task indices. -/
abbrev Interval := Nat × Nat

/-- The list of intervals `ivs` covers every natural number `r < M` (for any `M`, not just powers of 2). -/
def Covers (ivs : List Interval) (M : Nat) : Prop :=
  ∀ r, r < M → ∃ iv ∈ ivs, iv.1 ≤ r ∧ r < iv.2

/-- Decidable check that `ivs` covers `[0, M)`. -/
def coversCheck (ivs : List Interval) (M : Nat) : Bool :=
  (List.range M).all fun r => ivs.any fun iv => decide (iv.1 ≤ r ∧ r < iv.2)

theorem covers_of_check (ivs : List Interval) (M : Nat) (h : coversCheck ivs M = true) :
    Covers ivs M := by
  intro r hr
  have h1 := List.all_eq_true.1 h r (List.mem_range.2 hr)
  obtain ⟨iv, hiv, hdec⟩ := List.any_eq_true.1 h1
  exact ⟨iv, hiv, of_decide_eq_true hdec⟩

/-- Checking a single interval `[lo, hi)` of parts for length `n`. -/
def checkInterval2 (t : Target) (rc : RunCfg) (n : Nat) (iv : Interval) : Bool :=
  ((List.range (iv.2 - iv.1)).map (iv.1 + ·)).all fun r => checkPart2 t rc n r

/-- Contiguous/arbitrary interval covering theorem for `CompCert2`:
for any list of intervals `ivs n` covering `[0, rc.parts n)` (any `rc.parts n > 0`), if every part
`r` in every interval passes `checkPart2 t rc n r`, then `CompCert2 t rc` holds. -/
theorem compCert2_of_intervals (t : Target) (rc : RunCfg) (ivs : Nat → List Interval)
    (hsq : squareCheck t = true)
    (hcov : ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 → Covers (ivs n) (rc.parts n))
    (hchk : ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 →
      ∀ iv ∈ ivs n, ∀ r, iv.1 ≤ r → r < iv.2 → checkPart2 t rc n r = true) :
    CompCert2 t rc := by
  refine compCert2_of_checks t rc hsq ?_
  intro n h4 hL he r hr
  obtain ⟨iv, hiv, hlo, hhi⟩ := hcov n h4 hL he r hr
  exact hchk n h4 hL he iv hiv r hlo hhi

/-- Boolean-checked variant of `compCert2_of_intervals`. -/
theorem compCert2_of_intervalChecks (t : Target) (rc : RunCfg) (ivs : Nat → List Interval)
    (hsq : squareCheck t = true)
    (hcov : ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 → coversCheck (ivs n) (rc.parts n) = true)
    (hchk : ∀ n, 4 ≤ n → n < t.L → n % 2 = 0 →
      ∀ iv ∈ ivs n, checkInterval2 t rc n iv = true) :
    CompCert2 t rc := by
  refine compCert2_of_intervals t rc ivs hsq
    (fun n h4 hL he => covers_of_check _ _ (hcov n h4 hL he)) ?_
  intro n h4 hL he iv hiv r hlo hhi
  have hall := List.all_eq_true.1 (hchk n h4 hL he iv hiv) r
  apply hall
  refine List.mem_map.2 ⟨r - iv.1, List.mem_range.2 (by omega), by omega⟩

/-- Generic prefix-interval covering theorem: for any task list `tasks`, predicate `P`, and
covering list of intervals `ivs`, if every task at index `lo ≤ i < hi` satisfies `P`, then every
task in `tasks` satisfies `P`. -/
theorem forall_of_interval_cover {α : Type} (tasks : List α) (P : α → Prop)
    (ivs : List Interval) (hcov : Covers ivs tasks.length)
    (h : ∀ iv ∈ ivs, ∀ i (hi : i < tasks.length), iv.1 ≤ i → i < iv.2 → P tasks[i]) :
    ∀ x ∈ tasks, P x := by
  intro x hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  obtain ⟨iv, hiv, hlo, hhi⟩ := hcov i hi
  exact h iv hiv i hi hlo hhi

/-- **the lower bound**, for run configurations that use the DMON9 plane test at some lengths: then
    Lemma 3 is a hypothesis (`PlaneHyp T`, needed only if some length below t.L uses the test) -/
theorem no_short3 (T : List Nat → Prop) (hT : KnotClass T) (t : Target) (hL : t.L ≤ maxL%)
    (hTop : TopHypQ T t) (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc)
    (hPl : ∀ n, n < t.L → rc.plane n = true → PlaneHyp T) :
    ∀ w, T w → t.L ≤ w.length := by
  intro w0 h0
  refine Nat.le_of_not_lt fun hlt => ?_
  obtain ⟨w, hTw, hle, hmin, h4 | ⟨hS, hτ⟩⟩ := exists_survivor2 T hT w0 h0
  · -- a square
    have hp := hT.polygon w hTw
    have hmem : w ∈ allVecs 4 6 := (mem_allVecs 6 4 w).2 ⟨h4, hp.2.1⟩
    have := List.all_eq_true.1 hComp.1 w hmem
    simp only [Bool.or_eq_true, Bool.not_eq_true'] at this
    rcases this with h | h
    · exact absurd (decide_eq_true hp) (by rw [h]; simp)
    · exact sepW_sound T t hTop w hTw h
  · -- a survivor: the search returns it
    have hp := hS.1
    have heven := isPolygon_length_even w hp
    have hN : w.length ≤ maxN% := by omega
    have hnf : NoFace w := fun i j hf => by
      obtain ⟨u, huT, hlt⟩ := L42.Face.faceHyp_of hT w i j hTw hf
      exact absurd (hmin u huT) (by omega)
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN hτ
      (cfgOf w.length (rc.split w.length) (rc.parts w.length) 0 (rc.lo w.length) (rc.hi w.length) rc.lim
        (rc.plane w.length) (rc.aotp w.length) (rc.face w.length))
      (hpos _) rfl (gwSound hS hN rc.lim) (fun h => hPl w.length (by omega) h w hTw hmin)
      (fun _ => hnf)
    exact sepW_sound T t hTop w hTw (hComp.2 w.length hp.1 (by omega) heven r hr w hmem)

/-- **the lower bound**, for run configurations without the plane test: no hypothesis beyond
    `TopHypQ` -/
theorem no_short2 (T : List Nat → Prop) (hT : KnotClass T) (t : Target) (hL : t.L ≤ maxL%)
    (hTop : TopHypQ T t) (rc : RunCfg) (hpos : ∀ n, 0 < rc.parts n) (hComp : CompCert2 t rc)
    (hnp : ∀ n, rc.plane n = false) :
    ∀ w, T w → t.L ≤ w.length :=
  no_short3 T hT t hL hTop rc hpos hComp (fun n _ h => absurd h (by rw [hnp n]; simp))

end L42
