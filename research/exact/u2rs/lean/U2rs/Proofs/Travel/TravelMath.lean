import Mathlib
import U2rs.Proofs.Travel.Req
/-! # The route and spanning-tree bounds: verbatim copy of `MathPath/Travel.lean` (and its definitions)

`l42ci` does not build `L42.MathPath`, so `route : RouteStmt` and `tree : TreeStmt` are copied here. -/

set_option maxRecDepth 20000
open Lean42 Lean42.Spec L42 L42.SP

namespace U2rs.Travel

/-- unit-step walk of n steps (|step| ≤ 1 in the Manhattan metric) -/
def UWalk (f : ℕ → V3) (n : ℕ) : Prop := ∀ t, t < n → dist1 (f (t + 1)) (f t) ≤ 1

/-- length of a path through a list of points -/
def pathLen : List V3 → ℤ
  | a :: b :: l => dist1 a b + pathLen (b :: l)
  | _ => 0

/-- Held-Karp bound: a walk that visits all sites is at least as long as the shortest route from its start through
    the sites, in some order, to its end -/
def RouteStmt : Prop :=
  ∀ (f : ℕ → V3) (n : ℕ) (S : List V3), UWalk f n → (∀ s ∈ S, ∃ t, t ≤ n ∧ f t = s) →
    ∃ S', S'.Perm S ∧ pathLen (f 0 :: (S' ++ [f n])) ≤ n

/-- a spanning tree given by a parent function on 0..m, rooted at 0 -/
def treeLen (p : ℕ → V3) (par : ℕ → ℕ) (m : ℕ) : ℤ :=
  ((List.range m).map fun i => dist1 (p (i + 1)) (p (par (i + 1)))).sum

/-- spanning-tree bound: there is a tree on the start, the sites and the end that is no longer than the walk -/
def TreeStmt : Prop :=
  ∀ (f : ℕ → V3) (n m : ℕ) (p : ℕ → V3), UWalk f n → (∀ i, i ≤ m → ∃ t, t ≤ n ∧ f t = p i) →
    ∃ par : ℕ → ℕ, (∀ i, 1 ≤ i → i ≤ m → par i ≤ m ∧ ∃ r, par^[r] i = 0) ∧ treeLen p par m ≤ n

theorem tr_dist_comm (u v : V3) : dist1 u v = dist1 v u := by
  unfold dist1
  rw [abs_sub_comm u.x, abs_sub_comm u.y, abs_sub_comm u.z]

theorem tr_dist_tri (u v w : V3) : dist1 u w ≤ dist1 u v + dist1 v w := by
  unfold dist1
  have h1 := abs_sub_le u.x v.x w.x
  have h2 := abs_sub_le u.y v.y w.y
  have h3 := abs_sub_le u.z v.z w.z
  linarith

theorem tr_dist_nonneg (u v : V3) : 0 ≤ dist1 u v := by
  unfold dist1; positivity

theorem tr_walk_bound (f : ℕ → V3) (n : ℕ) (hf : UWalk f n) (τ : ℕ) :
    ∀ t, τ ≤ t → t ≤ n → dist1 (f τ) (f t) ≤ (t:ℤ) - (τ:ℤ) := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => intro _; simp [dist1]
  | succ t hτt ih =>
    intro hsn
    have h1 := ih (by omega)
    have h2 : dist1 (f t) (f (t+1)) ≤ 1 := by
      rw [tr_dist_comm]; exact hf t (by omega)
    have h3 := tr_dist_tri (f τ) (f t) (f (t+1))
    push_cast
    linarith

theorem tr_path_cons_le (a s : V3) (l : List V3) :
    pathLen (a :: l) ≤ dist1 a s + pathLen (s :: l) := by
  cases l with
  | nil => simp [pathLen, tr_dist_nonneg]
  | cons b l =>
    simp only [pathLen]
    have := tr_dist_tri a s b
    linarith

theorem rt_aux (f : ℕ → V3) (n : ℕ) (hf : UWalk f n) :
    ∀ (k τ : ℕ) (a : V3) (S : List V3), S.length = k → τ ≤ n → f τ = a →
      (∀ s ∈ S, ∃ t, τ ≤ t ∧ t ≤ n ∧ f t = s) →
      ∃ S', S'.Perm S ∧ pathLen (a :: (S' ++ [f n])) ≤ (n:ℤ) - (τ:ℤ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro τ a S hlen hτ ha _
    have hS : S = [] := List.length_eq_zero_iff.mp hlen
    subst hS
    refine ⟨[], List.Perm.refl _, ?_⟩
    have := tr_walk_bound f n hf τ n hτ le_rfl
    subst ha
    simp only [List.nil_append, pathLen]
    linarith
  | succ k ih =>
    intro τ a S hlen hτ ha hvis
    obtain ⟨s, hs⟩ : ∃ s, s ∈ S := by
      cases S with
      | nil => simp at hlen
      | cons s r => exact ⟨s, List.mem_cons_self⟩
    obtain ⟨t1, ht1τ, ht1n, hft1⟩ := hvis s hs
    have hex : ∃ t, τ ≤ t ∧ t ≤ n ∧ ∃ s ∈ S, f t = s :=
      ⟨t1, ht1τ, ht1n, s, hs, hft1⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ t, τ ≤ t → t ≤ n → (∃ s ∈ S, f t = s) → Nat.find hex ≤ t :=
      fun t h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩
    obtain ⟨hτ0, hn0, s0, hs0, hfs0⟩ := hspec
    set t0 := Nat.find hex with ht0def
    have hR_len : (S.erase s0).length = k := by
      rw [List.length_erase_of_mem hs0, hlen]; simp
    have hRvis : ∀ x ∈ S.erase s0, ∃ t, t0 ≤ t ∧ t ≤ n ∧ f t = x := by
      intro x hx
      obtain ⟨t, h1, h2, h3⟩ := hvis x (List.mem_of_mem_erase hx)
      exact ⟨t, hmin t h1 h2 ⟨x, List.mem_of_mem_erase hx, h3⟩, h2, h3⟩
    obtain ⟨R', hR'perm, hR'len⟩ := ih t0 (s0) (S.erase s0) hR_len hn0 hfs0 hRvis
    refine ⟨s0 :: R', ?_, ?_⟩
    · exact (List.Perm.cons s0 hR'perm).trans (List.perm_cons_erase hs0).symm
    · have hd := tr_walk_bound f n hf τ t0 hτ0 hn0
      rw [hfs0, ha] at hd
      have hc : (s0 :: R') ++ [f n] = s0 :: (R' ++ [f n]) := rfl
      rw [hc]
      simp only [pathLen] at ⊢
      linarith

theorem route : RouteStmt := by
  intro f n S hf hS
  obtain ⟨S', hperm, hlen⟩ := rt_aux f n hf S.length 0 (f 0) S rfl (Nat.zero_le _) rfl
    (fun s hs => by
      obtain ⟨t, htn, hft⟩ := hS s hs
      exact ⟨t, Nat.zero_le _, htn, hft⟩)
  refine ⟨S', hperm, ?_⟩
  simpa using hlen

theorem tr_transfer (par par1 : ℕ → ℕ) (S : List ℕ) (ρ : ℕ)
    (hagree : ∀ i ∈ S, par i = par1 i) (hcl : ∀ i ∈ S, par1 i ∈ ρ :: S)
    (hreach : ∀ i ∈ S, ∃ j, par1^[j] i = ρ) : ∀ i ∈ S, ∃ j, par^[j] i = ρ := by
  classical
  intro i hi
  obtain ⟨j0, hj0⟩ := hreach i hi
  have hspec : ∃ j, par1^[j] i = ρ := ⟨j0, hj0⟩
  have hmin : ∀ j, j < Nat.find hspec → par1^[j] i ≠ ρ :=
    fun j hj => Nat.find_min hspec hj
  have hfind : par1^[Nat.find hspec] i = ρ := Nat.find_spec hspec
  have key : ∀ k, k ≤ Nat.find hspec → par^[k] i = par1^[k] i ∧ (k < Nat.find hspec → par1^[k] i ∈ S) := by
    intro k
    induction k with
    | zero => intro _; exact ⟨rfl, fun _ => hi⟩
    | succ k ih =>
      intro hk
      obtain ⟨h1, h2⟩ := ih (by omega)
      have hmem : par1^[k] i ∈ S := h2 (by omega)
      have heq : par^[k+1] i = par1^[k+1] i := by
        rw [Function.iterate_succ_apply', Function.iterate_succ_apply', h1, hagree _ hmem]
      refine ⟨heq, fun hlt => ?_⟩
      have hc := hcl _ hmem
      rw [← Function.iterate_succ_apply' par1] at hc
      rcases List.mem_cons.mp hc with h | h
      · exact absurd h (hmin (k+1) hlt)
      · exact h
  have := (key (Nat.find hspec) le_rfl).1
  exact ⟨Nat.find hspec, by rw [this, hfind]⟩

theorem tr_ta (p : ℕ → V3) (f : ℕ → V3) (n : ℕ) (hf : UWalk f n) :
    ∀ (k τ r : ℕ) (S : List ℕ), S.length = k → S.Nodup → τ ≤ n → f τ = p r →
      (∀ i ∈ S, ∃ t, τ ≤ t ∧ t ≤ n ∧ f t = p i) →
      ∃ par : ℕ → ℕ, (∀ i ∈ S, par i ∈ r :: S ∧ ∃ j, par^[j] i = r) ∧
        (S.map (fun i => dist1 (p i) (p (par i)))).sum ≤ (n:ℤ) - (τ:ℤ) := by
  classical
  intro k
  induction k with
  | zero =>
    intro τ r S hlen _ hτ _ _
    have hS : S = [] := List.length_eq_zero_iff.mp hlen
    subst hS
    refine ⟨fun _ => r, by simp, ?_⟩
    have : (τ:ℤ) ≤ (n:ℤ) := by exact_mod_cast hτ
    simp
    linarith
  | succ k ih =>
    intro τ r S hlen hnd hτ hfr hvis
    obtain ⟨s, hs⟩ : ∃ s, s ∈ S := by
      cases S with
      | nil => simp at hlen
      | cons s r => exact ⟨s, List.mem_cons_self⟩
    obtain ⟨t1, ht1τ, ht1n, hft1⟩ := hvis s hs
    have hex : ∃ t, τ ≤ t ∧ t ≤ n ∧ ∃ s ∈ S, f t = p s :=
      ⟨t1, ht1τ, ht1n, s, hs, hft1⟩
    have hspec := Nat.find_spec hex
    have hmin : ∀ t, τ ≤ t → t ≤ n → (∃ s ∈ S, f t = p s) → Nat.find hex ≤ t :=
      fun t h1 h2 h3 => Nat.find_min' hex ⟨h1, h2, h3⟩
    obtain ⟨hτ0, hn0, s0, hs0, hfs0⟩ := hspec
    set t0 := Nat.find hex with ht0def
    have hR_len : (S.erase s0).length = k := by
      rw [List.length_erase_of_mem hs0, hlen]; simp
    have hRnd : (S.erase s0).Nodup := hnd.erase s0
    have hRvis : ∀ x ∈ S.erase s0, ∃ t, t0 ≤ t ∧ t ≤ n ∧ f t = p x := by
      intro x hx
      obtain ⟨t, h1, h2, h3⟩ := hvis x (List.mem_of_mem_erase hx)
      exact ⟨t, hmin t h1 h2 ⟨x, List.mem_of_mem_erase hx, h3⟩, h2, h3⟩
    obtain ⟨par', hpar'1, hpar'2⟩ := ih t0 s0 (S.erase s0) hR_len hRnd hn0 hfs0 hRvis
    have hne : ∀ x ∈ S.erase s0, x ≠ s0 := fun x hx => ((hnd.mem_erase_iff).mp hx).1
    have hagree : ∀ x ∈ S.erase s0, Function.update par' s0 r x = par' x := by
      intro x hx
      rw [Function.update_apply, if_neg (hne x hx)]
    have hsr : Function.update par' s0 r s0 = r := by simp
    have hsub : ∀ y ∈ s0 :: S.erase s0, y ∈ r :: S := by
      intro y hy
      rcases List.mem_cons.mp hy with h | h
      · exact List.mem_cons_of_mem _ (h ▸ hs0)
      · exact List.mem_cons_of_mem _ (List.mem_of_mem_erase h)
    refine ⟨Function.update par' s0 r, ?_, ?_⟩
    · intro i hi
      by_cases his : i = s0
      · rw [his]
        refine ⟨by rw [hsr]; simp, 1, ?_⟩
        rw [Function.iterate_one, hsr]
      · have hiR : i ∈ S.erase s0 := List.mem_erase_of_ne his |>.mpr hi
        have hcl : ∀ x ∈ S.erase s0, par' x ∈ s0 :: S.erase s0 := fun x hx => (hpar'1 x hx).1
        obtain ⟨j, hj⟩ := tr_transfer (Function.update par' s0 r) par' (S.erase s0) s0
          (fun x hx => (hagree x hx).symm ▸ rfl) hcl (fun x hx => (hpar'1 x hx).2) i hiR
        refine ⟨?_, j+1, ?_⟩
        · rw [hagree i hiR]
          exact hsub _ (hcl i hiR)
        · rw [Function.iterate_succ_apply', hj, hsr]
    · have hperm : S.Perm (s0 :: S.erase s0) := List.perm_cons_erase hs0
      have hw := tr_walk_bound f n hf τ t0 hτ0 hn0
      rw [hfs0, hfr] at hw
      have hF : ∀ a ∈ S.erase s0, dist1 (p a) (p (Function.update par' s0 r a)) = dist1 (p a) (p (par' a)) := by
        intro a ha
        rw [hagree a ha]
      rw [(hperm.map _).sum_eq, List.map_cons, List.sum_cons, List.map_congr_left hF, hsr]
      rw [tr_dist_comm] at hw
      linarith

theorem tree : TreeStmt := by
  classical
  intro f n m p hf hvis
  obtain ⟨t0, ht0n, hft0⟩ := hvis 0 (Nat.zero_le _)
  let L0 := List.range' 1 m
  have hmemL0 : ∀ x, x ∈ L0 ↔ 1 ≤ x ∧ x ≤ m := by
    intro x; simp only [L0, List.mem_range'_1]; omega
  have hndL0 : L0.Nodup := List.nodup_range'
  let P : ℕ → Prop := fun i => ∃ t, t0 ≤ t ∧ t ≤ n ∧ f t = p i
  let S1 := L0.filter (fun i => decide (P i))
  let S2 := L0.filter (fun i => !decide (P i))
  have hperm : (S1 ++ S2).Perm L0 := List.filter_append_perm _ _
  have hS1mem : ∀ x ∈ S1, P x ∧ 1 ≤ x ∧ x ≤ m := by
    intro x hx
    simp only [S1, List.mem_filter, decide_eq_true_eq] at hx
    exact ⟨hx.2, (hmemL0 x).1 hx.1⟩
  have hS2mem : ∀ x ∈ S2, ¬ P x ∧ 1 ≤ x ∧ x ≤ m := by
    intro x hx
    simp only [S2, List.mem_filter, Bool.not_eq_true', decide_eq_false_iff_not] at hx
    exact ⟨hx.2, (hmemL0 x).1 hx.1⟩
  have hnd1 : S1.Nodup := hndL0.filter _
  have hnd2 : S2.Nodup := hndL0.filter _
  -- forward chain from the visit at time t0
  obtain ⟨par1, h1a, h1b⟩ := tr_ta p f n hf S1.length t0 0 S1 rfl hnd1 ht0n hft0
    (fun i hi => (hS1mem i hi).1)
  -- backward chain: the walk read backwards from t0
  let g : ℕ → V3 := fun t => f (t0 - t)
  have hg : UWalk g t0 := by
    intro t ht
    have h := hf (t0 - (t+1)) (by omega)
    have e : t0 - (t+1) + 1 = t0 - t := by omega
    rw [e] at h
    show dist1 (f (t0 - (t+1))) (f (t0 - t)) ≤ 1
    rw [tr_dist_comm]; exact h
  have hg0 : g 0 = p 0 := by
    show f (t0 - 0) = p 0
    rw [Nat.sub_zero]; exact hft0
  obtain ⟨par2, h2a, h2b⟩ := tr_ta p g t0 hg S2.length 0 0 S2 rfl hnd2 (Nat.zero_le _) hg0
    (by
      intro i hi
      obtain ⟨hnP, h1, h2⟩ := hS2mem i hi
      obtain ⟨t, htn, hft⟩ := hvis i h2
      have htlt : t < t0 := by
        by_contra hc
        exact hnP ⟨t, by omega, htn, hft⟩
      exact ⟨t0 - t, Nat.zero_le _, by omega, by
        show f (t0 - (t0 - t)) = p i
        rw [show t0 - (t0 - t) = t by omega]; exact hft⟩)
  -- combine the two chains
  let par : ℕ → ℕ := fun x => if x ∈ S1 then par1 x else par2 x
  have hag1 : ∀ x ∈ S1, par x = par1 x := fun x hx => by simp [par, hx]
  have hdisj : ∀ x ∈ S2, x ∉ S1 := by
    intro x hx hx1
    exact (hS2mem x hx).1 (hS1mem x hx1).1
  have hag2 : ∀ x ∈ S2, par x = par2 x := fun x hx => by simp [par, hdisj x hx]
  have hr1 := tr_transfer par par1 S1 0 hag1 (fun i hi => (h1a i hi).1) (fun i hi => (h1a i hi).2)
  have hr2 := tr_transfer par par2 S2 0 hag2 (fun i hi => (h2a i hi).1) (fun i hi => (h2a i hi).2)
  refine ⟨par, ?_, ?_⟩
  · intro i hi1 hi2
    have hi : i ∈ L0 := (hmemL0 i).2 ⟨hi1, hi2⟩
    by_cases hP : P i
    · have hiS1 : i ∈ S1 := List.mem_filter.mpr ⟨hi, by simp [hP]⟩
      refine ⟨?_, hr1 i hiS1⟩
      rw [hag1 i hiS1]
      rcases List.mem_cons.mp (h1a i hiS1).1 with h | h
      · omega
      · exact (hS1mem _ h).2.2
    · have hiS2 : i ∈ S2 := List.mem_filter.mpr ⟨hi, by simp [hP]⟩
      refine ⟨?_, hr2 i hiS2⟩
      rw [hag2 i hiS2]
      rcases List.mem_cons.mp (h2a i hiS2).1 with h | h
      · omega
      · exact (hS2mem _ h).2.2
  · unfold treeLen
    have hrange : ∀ q : ℕ, ((List.range q).map (fun i => dist1 (p (i+1)) (p (par (i+1))))).sum
        = ((List.range' 1 q).map (fun x => dist1 (p x) (p (par x)))).sum := by
      intro q
      induction q with
      | zero => rfl
      | succ q ih =>
        rw [List.range_succ, List.map_append, List.sum_append, ih, List.range'_concat]
        simp [Nat.add_comm]
    rw [hrange]
    have hsum := (hperm.map (fun x => dist1 (p x) (p (par x)))).sum_eq
    rw [List.map_append, List.sum_append] at hsum
    have e1 : (S1.map (fun x => dist1 (p x) (p (par x)))).sum
        = (S1.map (fun x => dist1 (p x) (p (par1 x)))).sum := by
      apply congrArg
      apply List.map_congr_left
      intro x hx
      rw [hag1 x hx]
    have e2 : (S2.map (fun x => dist1 (p x) (p (par x)))).sum
        = (S2.map (fun x => dist1 (p x) (p (par2 x)))).sum := by
      apply congrArg
      apply List.map_congr_left
      intro x hx
      rw [hag2 x hx]
    have hb1 := h1b
    have hb2 := h2b
    simp only [L0] at hsum
    linarith

end U2rs.Travel
