/-! # The memo of the walk search, in the abstract (surface D, item 8 of `SPRINT.md`)

Rust's walk search `w3_dfsc` is a depth-first search over *states* with a memo. The memo is written when a
state is *entered* (not when it is found dead, as in L42's `gwDfs`), and a state is skipped when the memo
holds a state that *dominates* it. So a state can be skipped because of a state that is still being searched
(an ancestor on the stack). This file proves, for any transition system, that such a search is still
complete: if the search at the root answers "no walk", there is no walk.

Nothing here mentions Rust. The system is given by
* `step X Y`: the search may go from state `X` to state `Y` (all tests of one step pass);
* `close X`: the search may end at state `X` (the last step reaches the end cell);
* `dom A Z`: `A` dominates `Z`: whatever the search can do from `Z`, it can do from `A`
  (conditions `dom_close`, `dom_step`), and domination is transitive.

A *walk* from `X` is a list `X :: L` of states, each a step from the one before, the last one closing.
The two lemmas the Rust proof uses are `node_dead` (one node of the search) and `pop_ok` (the memo
invariant survives when the node is left).
-/

namespace U2rs.WalkAbs

structure Sys (S : Type) where
  step : S → S → Prop
  close : S → Prop
  dom : S → S → Prop
  dom_refl : ∀ X, dom X X
  dom_trans : ∀ {A B C}, dom A B → dom B C → dom A C
  dom_close : ∀ {A Z}, dom A Z → close Z → close A
  dom_step : ∀ {A Z Z'}, dom A Z → step Z Z' → ∃ A', step A A' ∧ dom A' Z'

variable {S : Type} (sys : Sys S)

/-- `Walk (X :: L)`: a walk that starts at `X`, steps through `L` and closes at its last state -/
def Walk : List S → Prop
  | [] => False
  | [X] => sys.close X
  | X :: Y :: L => sys.step X Y ∧ Walk (Y :: L)

/-- `Hit B L`: some state of `L` is dominated by some state of `B` -/
def Hit (B : List S) (L : List S) : Prop := ∃ Z ∈ L, ∃ A ∈ B, sys.dom A Z

/-- pointwise domination of two lists -/
def Dom2 : List S → List S → Prop
  | [], [] => True
  | A :: As, Z :: Zs => sys.dom A Z ∧ Dom2 As Zs
  | _, _ => False

theorem Dom2.length : ∀ {As Zs : List S}, Dom2 sys As Zs → As.length = Zs.length
  | [], [], _ => rfl
  | _ :: As, _ :: Zs, h => by rw [List.length_cons, List.length_cons, Dom2.length h.2]
  | [], _ :: _, h => h.elim
  | _ :: _, [], h => h.elim

/-- a walk from `Z` gives a walk from any `A` that dominates `Z`, of the same length, state by state
    dominating the old one -/
theorem transfer : ∀ (L : List S) {A Z : S}, sys.dom A Z → Walk sys (Z :: L) →
    ∃ L', Walk sys (A :: L') ∧ Dom2 sys L' L
  | [], A, Z, hd, hw => ⟨[], sys.dom_close hd hw, trivial⟩
  | Y :: L, A, Z, hd, hw => by
    obtain ⟨A', hs, hd'⟩ := sys.dom_step hd hw.1
    obtain ⟨L', hw', h2⟩ := transfer L hd' hw.2
    exact ⟨A' :: L', ⟨hs, hw'⟩, ⟨hd', h2⟩⟩

/-- if every state of `Zs` is dominated by the matching state of `As`, a hit in `As` is a hit in `Zs` -/
theorem hit_of_dom2 {B : List S} : ∀ {As Zs : List S}, Dom2 sys As Zs → Hit sys B As → Hit sys B Zs
  | [], [], _, ⟨_, hz, _⟩ => by simp at hz
  | A :: As, Z :: Zs, h, ⟨X, hx, C, hc, hcx⟩ => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Z, List.mem_cons_self, C, hc, sys.dom_trans hcx h.1⟩
    · obtain ⟨Y, hy, D, hd, hdy⟩ := hit_of_dom2 h.2 ⟨X, hx, C, hc, hcx⟩
      exact ⟨Y, List.mem_cons_of_mem _ hy, D, hd, hdy⟩
  | [], _ :: _, h, _ => h.elim
  | _ :: _, [], h, _ => h.elim

theorem hit_mono {B B' : List S} (hB : ∀ A ∈ B, A ∈ B') {L : List S} (h : Hit sys B L) : Hit sys B' L := by
  obtain ⟨Z, hz, A, ha, had⟩ := h
  exact ⟨Z, hz, A, hB A ha, had⟩

theorem hit_append_right {B L M : List S} (h : Hit sys B M) : Hit sys B (L ++ M) := by
  obtain ⟨Z, hz, A, ha, had⟩ := h
  exact ⟨Z, List.mem_append_right _ hz, A, ha, had⟩

theorem hit_cons {B L : List S} {X : S} (h : Hit sys B L) : Hit sys B (X :: L) := by
  obtain ⟨Z, hz, A, ha, had⟩ := h
  exact ⟨Z, List.mem_cons_of_mem _ hz, A, ha, had⟩

/-- the suffix of a walk that starts at one of its states is a walk -/
theorem walk_drop : ∀ (P : List S) {M : List S} {Z : S}, Walk sys (P ++ Z :: M) → Walk sys (Z :: M)
  | [], _, _, h => h
  | [_], _, _, h => h.2
  | _ :: Y :: P, _, _, h => walk_drop (Y :: P) h.2

/-- **The cut.** If a walk from `P` passes through a state dominated by `P` itself, there is a shorter walk
    from `P`, whose states dominate the states of the original walk after that point. -/
theorem cut {P Z : S} {L1 L2 : List S} (hw : Walk sys (P :: L1 ++ Z :: L2)) (hd : sys.dom P Z) :
    ∃ L', Walk sys (P :: L') ∧ Dom2 sys L' L2 := by
  have hz : Walk sys (Z :: L2) := walk_drop sys (P :: L1) (by simpa using hw)
  exact transfer sys L2 hd hz

/-- **One node of the search.** `P` is the node, `B` its strict ancestors (the stack below it). Suppose
    `P` does not close, and every step `P → Y` is excluded: every walk from `Y` hits a state dominated by
    `P :: B` (either because a memo entry that dominates `Y` has this property, or because the search
    below `Y` answered "no walk", by induction). Then every walk from `P` hits, after `P`, a state dominated
    by `B`. This is the claim C of `SPRINT.md`. -/
theorem node_dead {P : S} {B : List S} (hc : ¬ sys.close P)
    (hY : ∀ Y, sys.step P Y → ∀ L, Walk sys (Y :: L) → Hit sys (P :: B) (Y :: L)) :
    ∀ L, Walk sys (P :: L) → Hit sys B L := by
  suffices H : ∀ n L, L.length ≤ n → Walk sys (P :: L) → Hit sys B L from fun L => H L.length L (Nat.le_refl _)
  intro n
  induction n with
  | zero =>
    intro L hl hw
    match L, hw with
    | [], hw => exact absurd hw hc
    | _ :: _, _ => simp at hl
  | succ n ih =>
    intro L hl hw
    match L, hw with
    | [], hw => exact absurd hw hc
    | Y :: L, hw =>
      obtain ⟨Z, hz, A, ha, had⟩ := hY Y hw.1 L hw.2
      rcases List.mem_cons.1 ha with rfl | ha
      · -- the hit is by `P` itself: cut the walk at `Z` and use the induction hypothesis
        obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hz
        have hw' : Walk sys (A :: L1 ++ Z :: L2) := by rw [List.cons_append, ← hsplit]; exact hw
        obtain ⟨L', hwL, h2⟩ := cut sys hw' had
        have hlen : L'.length ≤ n := by
          have h3 := congrArg List.length hsplit
          simp at h3 hl
          rw [Dom2.length sys h2]; omega
        have := hit_of_dom2 sys h2 (ih L' hlen hwL)
        rw [hsplit]
        exact hit_append_right sys (hit_cons sys this)
      · exact ⟨Z, hz, A, ha, had⟩

/-- **Leaving a node.** When the search leaves `P` (answer "no walk"), the memo invariant for the stack
    `P :: B` becomes the invariant for `B`: a state whose walks all hit `P :: B` has walks that all hit `B`. -/
theorem pop_ok {P : S} {B : List S} (hP : ∀ L, Walk sys (P :: L) → Hit sys B L) {E : S}
    (hE : ∀ L, Walk sys (E :: L) → Hit sys (P :: B) (E :: L)) :
    ∀ L, Walk sys (E :: L) → Hit sys B (E :: L) := by
  intro L hw
  obtain ⟨Z, hz, A, ha, had⟩ := hE L hw
  rcases List.mem_cons.1 ha with rfl | ha
  · obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hz
    have hw2 : Walk sys (Z :: L2) := walk_drop sys L1 (by rw [← hsplit]; exact hw)
    obtain ⟨L', hwL, h2⟩ := transfer sys L2 had hw2
    have := hit_of_dom2 sys h2 (hP L' hwL)
    rw [hsplit]
    exact hit_append_right sys (hit_cons sys this)
  · exact ⟨Z, hz, A, ha, had⟩

/-- **The root.** With an empty stack, "every walk hits a state dominated by the stack" means: no walk. -/
theorem no_walk {P : S} (h : ∀ L, Walk sys (P :: L) → Hit sys [] L) : ∀ L, ¬ Walk sys (P :: L) := by
  intro L hw
  obtain ⟨_, _, _, ha, _⟩ := h L hw
  simp at ha

end U2rs.WalkAbs
