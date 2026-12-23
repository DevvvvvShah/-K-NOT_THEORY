/-
  Lean42.Surgery -- surgery on sorted event lists (DELTA_TO_R.md, 2.2).

  All the code of an edge is `sortPar` of its events.  When the keys are different, `sortPar l` is the unique strictly
  sorted permutation of `l` (`sortPar_eq_of_SS_perm`).  The two tools used by the case lemmas are
  * `sortPar_map_mono`: a map that is strictly increasing on the keys commutes with sorting;
  * `gap`: if some events are replaced by other events and no other event has a key between them, the sorted lists
    differ only at that place.
-/
import Lean42.Xing

namespace Lean42

/-- strictly increasing keys -/
def SS {β : Type} (l : List (ℚ × β)) : Prop := l.Pairwise fun x y => x.1 < y.1

theorem SS_nodup {β : Type} {l : List (ℚ × β)} (h : SS l) : (l.map Prod.fst).Nodup := by
  unfold SS at h
  unfold List.Nodup
  rw [List.pairwise_map]
  exact h.imp fun h => ne_of_lt h

theorem sortPar_ss {β : Type} (l : List (ℚ × β)) (hnd : (l.map Prod.fst).Nodup) : SS (sortPar l) := by
  have h1 := sortPar_pairwise l
  have hn : ((sortPar l).map Prod.fst).Nodup := ((sortPar_perm l).map Prod.fst).nodup_iff.2 hnd
  unfold List.Nodup at hn
  rw [List.pairwise_map] at hn
  unfold SS
  refine (h1.and hn).imp ?_
  intro x y ⟨h, h'⟩
  simp only [decide_eq_true_eq] at h
  exact lt_of_le_of_ne h h'

/-- a strictly sorted permutation of `l` is `sortPar l` -/
theorem sortPar_eq_of_SS_perm {β : Type} {l l' : List (ℚ × β)} (hs : SS l') (hp : l'.Perm l) : sortPar l = l' := by
  have hnd : (l'.map Prod.fst).Nodup := SS_nodup hs
  have h1 : sortPar l' = l' := by
    unfold sortPar
    apply List.mergeSort_of_pairwise
    exact (show l'.Pairwise fun x y => x.1 < y.1 from hs).imp fun h => by simpa using h.le
  have h2 := sortPar_eq_of_perm hp hnd
  rw [← h2, h1]

/-- a map that is strictly increasing on the keys commutes with sorting -/
theorem sortPar_map_mono {β γ : Type} (f : ℚ × β → ℚ × γ) (l : List (ℚ × β)) (hnd : (l.map Prod.fst).Nodup)
    (hmono : ∀ x ∈ l, ∀ y ∈ l, x.1 < y.1 → (f x).1 < (f y).1) :
    sortPar (l.map f) = (sortPar l).map f := by
  apply sortPar_eq_of_SS_perm
  · have h := sortPar_ss l hnd
    unfold SS at h ⊢
    rw [List.pairwise_map]
    refine h.imp_of_mem ?_
    intro x y hx hy hxy
    exact hmono x ((sortPar_perm l).subset hx) y ((sortPar_perm l).subset hy) hxy
  · exact (sortPar_perm l).map f

open Classical in
/-- **The gap lemma.**  Two lists of events `N`, `N'` that lie in the same gap of the other events `F` (no event of `F` has
    a key between the keys of `N ∪ N'`) are sorted into the same place. -/
theorem gap {β : Type} (F N N' : List (ℚ × β)) (hF : (F.map Prod.fst).Nodup) (hN : SS N) (hN' : SS N')
    (hsep : ∀ z ∈ F, ((∀ n ∈ N, z.1 < n.1) ∧ (∀ n ∈ N', z.1 < n.1)) ∨ ((∀ n ∈ N, n.1 < z.1) ∧ (∀ n ∈ N', n.1 < z.1))) :
    ∃ A C : List (ℚ × β), (∀ x ∈ A ++ C, x ∈ F) ∧ sortPar (F ++ N) = A ++ N ++ C ∧ sortPar (F ++ N') = A ++ N' ++ C := by
  set low : ℚ × β → Bool := fun z => decide (∀ n ∈ N ++ N', z.1 < n.1) with hlow
  set A := sortPar (F.filter low) with hA
  set C := sortPar (F.filter fun z => !low z) with hC
  have hFl : ((F.filter low).map Prod.fst).Nodup := by
    unfold List.Nodup at hF ⊢; rw [List.pairwise_map] at hF ⊢; exact hF.sublist (List.filter_sublist)
  have hFh : ((F.filter fun z => !low z).map Prod.fst).Nodup := by
    unfold List.Nodup at hF ⊢; rw [List.pairwise_map] at hF ⊢; exact hF.sublist (List.filter_sublist)
  have hAs : SS A := sortPar_ss _ hFl
  have hCs : SS C := sortPar_ss _ hFh
  have hAm : ∀ a ∈ A, a ∈ F ∧ ∀ n ∈ N ++ N', a.1 < n.1 := by
    intro a ha
    have := (sortPar_perm _).subset ha
    rw [List.mem_filter] at this
    exact ⟨this.1, by simpa [hlow] using this.2⟩
  have hCm : ∀ c ∈ C, c ∈ F ∧ ∀ n ∈ N ++ N', n.1 < c.1 := by
    intro c hc
    have := (sortPar_perm _).subset hc
    rw [List.mem_filter] at this
    have hnl : ¬ ∀ n ∈ N ++ N', c.1 < n.1 := by simpa [hlow] using this.2
    refine ⟨this.1, ?_⟩
    rcases hsep c this.1 with h | h
    · exact absurd (fun n hn => by rcases List.mem_append.1 hn with hn | hn; exact h.1 n hn; exact h.2 n hn) hnl
    · intro n hn; rcases List.mem_append.1 hn with hn | hn; exact h.1 n hn; exact h.2 n hn
  have hperm : F.Perm (A ++ C) := by
    have := List.filter_append_perm low F
    exact (this.symm.trans ((sortPar_perm _).symm.append (sortPar_perm _).symm))
  have hAC : ∀ a ∈ A, ∀ c ∈ C, a.1 < c.1 := by
    intro a ha c hc
    by_cases hne : N ++ N' = []
    · exfalso
      have := hCm c hc
      have hl : low c = true := by simp [hlow, hne]
      have h2 := (sortPar_perm _).subset hc
      rw [List.mem_filter] at h2
      simp [hl] at h2
    · obtain ⟨n, hn⟩ := List.exists_mem_of_ne_nil _ hne
      exact lt_trans ((hAm a ha).2 n hn) ((hCm c hc).2 n hn)
  have key : ∀ M : List (ℚ × β), SS M → (∀ m ∈ M, m ∈ N ++ N') → SS (A ++ M ++ C) ∧ (A ++ M ++ C).Perm (F ++ M) := by
    intro M hM hMm
    refine ⟨?_, ?_⟩
    · unfold SS at hAs hCs hM ⊢
      rw [List.pairwise_append, List.pairwise_append]
      refine ⟨⟨hAs, hM, fun a ha m hm => (hAm a ha).2 m (hMm m hm)⟩, hCs, ?_⟩
      intro x hx c hc
      rcases List.mem_append.1 hx with hx | hx
      · exact hAC x hx c hc
      · exact (hCm c hc).2 x (hMm x hx)
    · have h1 : (A ++ M ++ C).Perm (A ++ C ++ M) := by
        rw [List.append_assoc, List.append_assoc]
        exact List.Perm.append_left _ List.perm_append_comm
      exact h1.trans (hperm.symm.append_right M)
  refine ⟨A, C, ?_, ?_, ?_⟩
  · intro x hx
    rcases List.mem_append.1 hx with h | h
    · exact (hAm x h).1
    · exact (hCm x h).1
  · exact sortPar_eq_of_SS_perm (key N hN (fun m hm => List.mem_append_left _ hm)).1 (key N hN (fun m hm => List.mem_append_left _ hm)).2
  · exact sortPar_eq_of_SS_perm (key N' hN' (fun m hm => List.mem_append_right _ hm)).1 (key N' hN' (fun m hm => List.mem_append_right _ hm)).2

end Lean42
