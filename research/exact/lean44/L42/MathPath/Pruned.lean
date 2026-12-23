/-
  Completeness of the pruned two-ended search, for every pruning rule and every choice of the end to extend.

  A node is a pair (h, t): the first letters and the last letters of a word of length N.  `cut` is any predicate on nodes and
  `side` any choice of the end to extend.  If a cut node never has an extension that passes all rules (`SoundCut`), the
  search reaches every word that passes all rules (`reaches`).  By `one_word_all_rules` one shortest word of a prime
  knot type passes them, so the search finds it (`pruned_search_finds`), and a search that finds no candidate proves
  the lower bound (`lower_bound_pruned`).

  `gap_obligations`, `gap_route` and `gap_tree` turn the pending obligations of a node into sound cuts: every open obligation is met
  inside the gap, so the gap is at least as long as the best route, or the best tree, through one cell of each.
-/
import L42.MathPath.Main

set_option autoImplicit false

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM L42 L42.Col L42.SP

/-- all rules at once, as in `one_word_all_rules` -/
def AllRules (w : List ℕ) : Prop :=
  IsPolygon w ∧ (Survive2 w ∧ Irred w ∧ L42.SP.NoFace w ∧ CrankOK w) ∧ PlaneOK w ∧ OuterRules w ∧
  (∀ (A : ℕ) (σ : ℤ), A < 3 → (σ = 1 ∨ σ = -1) → ∀ a i j, ¬ FaceArcG (rotate1^[a] w) A σ i j)

/-- what a cut may use about the word: it is a shortest word of the knot type P and passes all rules -/
def Good (P : List Pt) (w : List ℕ) : Prop := KnotType P w ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧ AllRules w

/-- w starts with h and ends with t, without overlap -/
def Extends (h t w : List ℕ) : Prop := ∃ m, w = h ++ (m ++ t)

/-- the nodes that the search for length N visits and does not cut -/
inductive Reached (side : List ℕ → List ℕ → Bool) (cut : List ℕ → List ℕ → Prop) (N : ℕ) : List ℕ → List ℕ → Prop
  | root : Reached side cut N [] []
  | head {h t : List ℕ} (d : ℕ) : Reached side cut N h t → h.length + t.length < N → side h t = true → d < 6 →
      ¬ cut (h ++ [d]) t → Reached side cut N (h ++ [d]) t
  | tail {h t : List ℕ} (d : ℕ) : Reached side cut N h t → h.length + t.length < N → side h t = false → d < 6 →
      ¬ cut h (d :: t) → Reached side cut N h (d :: t)

/-- a cut node has no extension of length N that passes all rules -/
def SoundCut (G : List ℕ → Prop) (cut : List ℕ → List ℕ → Prop) (N : ℕ) : Prop :=
  ∀ h t, cut h t → ∀ w, G w → w.length = N → ¬ Extends h t w

/-- any number of sound rules together are sound -/
theorem SoundCut.or {G : List ℕ → Prop} {c1 c2 : List ℕ → List ℕ → Prop} {N : ℕ} (h1 : SoundCut G c1 N)
    (h2 : SoundCut G c2 N) : SoundCut G (fun h t => c1 h t ∨ c2 h t) N :=
  fun h t hc w hw hl => hc.elim (fun c => h1 h t c w hw hl) fun c => h2 h t c w hw hl

theorem reaches {G : List ℕ → Prop} {side : List ℕ → List ℕ → Bool} {cut : List ℕ → List ℕ → Prop} {N : ℕ}
    (hs : SoundCut G cut N) {w : List ℕ} (hw : G w) (h6 : ∀ d ∈ w, d < 6) (hN : w.length = N) :
    ∃ h t, Reached side cut N h t ∧ w = h ++ t := by
  have key : ∀ n, n ≤ N → ∃ h m t, Reached side cut N h t ∧ w = h ++ (m ++ t) ∧ h.length + t.length = n := by
    intro n
    induction n with
    | zero => intro _; exact ⟨[], w, [], .root, by simp, rfl⟩
    | succ n ih =>
      intro hn
      obtain ⟨h, m, t, hR, he, hl⟩ := ih (by omega)
      have hmpos : 0 < m.length := by
        have := congrArg List.length he
        simp only [List.length_append] at this
        omega
      cases hsd : side h t with
      | true =>
        cases m with
        | nil => simp at hmpos
        | cons d m =>
          have he' : w = (h ++ [d]) ++ (m ++ t) := by rw [he]; simp
          refine ⟨h ++ [d], m, t, ?_, he', by simp; omega⟩
          exact .head d hR (by omega) hsd (h6 d (by rw [he]; simp)) fun hc => hs _ _ hc w hw hN ⟨m, he'⟩
      | false =>
        rcases List.eq_nil_or_concat m with rfl | ⟨m', d, rfl⟩
        · simp at hmpos
        · have he' : w = h ++ (m' ++ d :: t) := by rw [he]; simp
          refine ⟨h, m', d :: t, ?_, he', by simp; omega⟩
          exact .tail d hR (by omega) hsd (h6 d (by rw [he]; simp)) fun hc => hs _ _ hc w hw hN ⟨m', he'⟩
  obtain ⟨h, m, t, hR, he, hl⟩ := key N le_rfl
  have : m = [] := by
    have := congrArg List.length he
    simp only [List.length_append] at this
    exact List.length_eq_zero_iff.1 (by omega)
  subst this
  exact ⟨h, t, hR, by simpa using he⟩

/-- **The pruned search finds a shortest word of every prime knot type.** -/
theorem pruned_search_finds (P : List Pt) (hP : PlanePrime P) (w0 : List ℕ) (h0 : KnotType P w0)
    (side : List ℕ → List ℕ → Bool) (cut : ℕ → List ℕ → List ℕ → Prop) (hs : ∀ N, SoundCut (Good P) (cut N) N) :
    ∃ w, KnotType P w ∧ w.length ≤ w0.length ∧ (∀ u, KnotType P u → w.length ≤ u.length) ∧
      (w.length = 4 ∨ ∃ h t, Reached side (cut w.length) w.length h t ∧ w = h ++ t) := by
  obtain ⟨w, hw, hl, hmin, hnf, hpl, hout, hf⟩ := one_word_all_rules P hP w0 h0
  refine ⟨w, hw, hl, hmin, hnf.imp id fun hn => ?_⟩
  exact reaches (hs _) (w := w) ⟨hw, hmin, hw.1, hn, hpl, hout, hf⟩ hw.1.2.1 rfl

/-- **Lower bound from the pruned search.** If every word shorter than L that the search reaches (or that has 4 letters) has a
    colour count that the target knot does not allow, every word of the knot type has at least L letters. -/
theorem lower_bound_pruned (t : Target) (w0 : List ℕ) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : ∀ qa ∈ t.qs, LQValid qa.1 ∧ refCheck qa.1 qa.2 w0 = true ∧ ∀ v ∈ qa.2, qa.1.p ^ qa.1.k < v)
    (side : List ℕ → List ℕ → Bool) (cut : ℕ → List ℕ → List ℕ → Prop) (hs : ∀ N, SoundCut (Good (wpoly w0)) (cut N) N)
    (hsep : ∀ w, IsPolygon w → w.length < t.L →
      (w.length = 4 ∨ ∃ h u, Reached side (cut w.length) w.length h u ∧ w = h ++ u) →
      ∃ qa ∈ t.qs, ∃ D ∈ colDirs, ∃ cs, diagram D w = some cs ∧ colCount qa.1 cs ∉ qa.2) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length := by
  intro u hu
  obtain ⟨w, hw, -, hmin, hr⟩ := pruned_search_finds _ hP u hu side cut hs
  refine le_trans ?_ (hmin u hu)
  by_contra hlt
  obtain ⟨qa, hqa, D, hD, cs, hcs, hnot⟩ := hsep w hw.1 (by omega) hr
  exact hnot (colour_invariant t w0 hw0 href qa hqa D hD w cs hw hcs)

/-! ## Obligations give sound cuts -/

/-- the walk through the gap between the first H and the last T letters -/
def gapWalk (w : List ℕ) (H : ℕ) (i : ℕ) : V3 := vtx w (H + i)

theorem gap_uwalk {w : List ℕ} (hw : IsPolygon w) {H T : ℕ} (hHT : H + T ≤ w.length) :
    UWalk (gapWalk w H) (w.length - H - T) := by
  intro i hi
  unfold gapWalk
  rw [← add_assoc, LemmaM.vtx_succ w (H + i) (by omega)]
  exact le_of_eq (Tauz.unit_step _ (dir_lt6 hw _) _)

/-- an obligation (a set of cells of which the polygon visits one) with no cell among the placed vertices is met in the gap -/
theorem gap_obligations {w : List ℕ} {H T : ℕ} (hHT : H + T ≤ w.length) (ob : List V3) (hob : ∃ x ∈ ob, x ∈ vset w)
    (hfree : ∀ x ∈ ob, ∀ i, i < w.length → (i ≤ H ∨ w.length - T ≤ i) → vtx w i ≠ x) :
    ∃ x ∈ ob, ∃ i, i ≤ w.length - H - T ∧ gapWalk w H i = x := by
  obtain ⟨x, hx, hv⟩ := hob
  obtain ⟨i, hi, he⟩ := (Lean42.Spec.mem_vset _ _).1 hv
  refine ⟨x, hx, i - H, ?_, ?_⟩
  · by_contra hc
    exact hfree x hx i hi (Or.inr (by omega)) he
  · unfold gapWalk
    by_cases hiH : i ≤ H
    · exact absurd he (hfree x hx i hi (Or.inl hiH))
    · rw [show H + (i - H) = i by omega]; exact he

theorem choose_cells {w : List ℕ} {H n : ℕ} : ∀ (obs : List (List V3)),
    (∀ ob ∈ obs, ∃ x ∈ ob, ∃ i, i ≤ n ∧ gapWalk w H i = x) →
    ∃ S : List V3, List.Forall₂ (fun x ob => x ∈ ob) S obs ∧ ∀ s ∈ S, ∃ i, i ≤ n ∧ gapWalk w H i = s := by
  intro obs
  induction obs with
  | nil => intro _; exact ⟨[], .nil, by simp⟩
  | cons ob obs ih =>
    intro h
    obtain ⟨x, hx, hi⟩ := h ob List.mem_cons_self
    obtain ⟨S, hS, hv⟩ := ih fun o ho => h o (List.mem_cons_of_mem _ ho)
    refine ⟨x :: S, .cons hx hS, ?_⟩
    intro s hs
    rcases List.mem_cons.1 hs with rfl | hs
    · exact hi
    · exact hv s hs

/-- Held-Karp cut: some choice of one cell per obligation and some order has a route no longer than the gap.  So a node
    where every choice and every order is longer has no extension. -/
theorem gap_route {w : List ℕ} (hw : IsPolygon w) {H T : ℕ} (hHT : H + T ≤ w.length) (obs : List (List V3))
    (hob : ∀ ob ∈ obs, ∃ x ∈ ob, x ∈ vset w)
    (hfree : ∀ ob ∈ obs, ∀ x ∈ ob, ∀ i, i < w.length → (i ≤ H ∨ w.length - T ≤ i) → vtx w i ≠ x) :
    ∃ S : List V3, List.Forall₂ (fun x ob => x ∈ ob) S obs ∧ ∃ S', S'.Perm S ∧
      pathLen (vtx w H :: (S' ++ [vtx w (w.length - T)])) ≤ (w.length - H - T : ℕ) := by
  obtain ⟨S, hS, hv⟩ := choose_cells obs fun ob ho => gap_obligations hHT ob (hob ob ho) (hfree ob ho)
  obtain ⟨S', hp, hl⟩ := route (gapWalk w H) _ S (gap_uwalk hw hHT) hv
  refine ⟨S, hS, S', hp, ?_⟩
  have e1 : gapWalk w H (w.length - H - T) = vtx w (w.length - T) := by
    unfold gapWalk; rw [show H + (w.length - H - T) = w.length - T by omega]
  rw [e1] at hl
  exact hl

/-- spanning-tree cut: for the cells chosen, a tree on the head, the cells and the tail is no longer than the gap -/
theorem gap_tree {w : List ℕ} (hw : IsPolygon w) {H T : ℕ} (hHT : H + T ≤ w.length) (obs : List (List V3))
    (hob : ∀ ob ∈ obs, ∃ x ∈ ob, x ∈ vset w)
    (hfree : ∀ ob ∈ obs, ∀ x ∈ ob, ∀ i, i < w.length → (i ≤ H ∨ w.length - T ≤ i) → vtx w i ≠ x) :
    ∃ S : List V3, List.Forall₂ (fun x ob => x ∈ ob) S obs ∧
      ∃ par : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ S.length + 1 → par i ≤ S.length + 1 ∧ ∃ r, par^[r] i = 0) ∧
        treeLen (fun i => (vtx w H :: (S ++ [vtx w (w.length - T)])).getD i 0) par (S.length + 1) ≤
          (w.length - H - T : ℕ) := by
  obtain ⟨S, hS, hv⟩ := choose_cells obs fun ob ho => gap_obligations hHT ob (hob ob ho) (hfree ob ho)
  refine ⟨S, hS, tree (gapWalk w H) _ _ _ (gap_uwalk hw hHT) ?_⟩
  intro i hi
  have hlt : i < (vtx w H :: (S ++ [vtx w (w.length - T)])).length := by simp; omega
  have hmem : (vtx w H :: (S ++ [vtx w (w.length - T)])).getD i 0 ∈ vtx w H :: (S ++ [vtx w (w.length - T)]) := by
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt, Option.getD_some]; exact List.getElem_mem hlt
  rcases List.mem_cons.1 hmem with h | h
  · exact ⟨0, Nat.zero_le _, by rw [h]; rfl⟩
  · rcases List.mem_append.1 h with h | h
    · exact hv _ h
    · refine ⟨w.length - H - T, le_rfl, ?_⟩
      rw [List.mem_singleton.1 h]; unfold gapWalk
      rw [show H + (w.length - H - T) = w.length - T by omega]

#print axioms pruned_search_finds
#print axioms lower_bound_pruned
#print axioms gap_route
#print axioms gap_tree

end Lean42.MathPath
