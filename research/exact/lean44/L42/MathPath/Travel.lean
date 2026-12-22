import L42.MathPath.Defs

namespace Lean42.MathPath
open Lean42 Lean42.Spec Lean42.LemmaM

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

theorem tr_moves_zero (g : ℕ → ℤ) : moves g 0 = 0 := by
  unfold moves; simp

theorem tr_moves_succ (g : ℕ → ℤ) (t : ℕ) :
    moves g (t+1) = moves g t + (if g (t+1) ≠ g t then 1 else 0) := by
  unfold moves
  rw [List.range_succ, List.filter_append]
  by_cases h : g (t+1) ≠ g t <;> simp [h]

theorem tr_step_bound (g : ℕ → ℤ) (t : ℕ) (hs : |g (t+1) - g t| ≤ 1) :
    |g (t+1) - g t| ≤ (moves g (t+1) : ℤ) - (moves g t : ℤ) := by
  rw [tr_moves_succ]
  by_cases h : g (t+1) = g t
  · simp [h]
  · rw [if_pos h]; push_cast; linarith

theorem tr_var (g : ℕ → ℤ) (n : ℕ) (hstep : ∀ t, t < n → |g (t+1) - g t| ≤ 1) :
    ∀ a b, a ≤ b → b ≤ n → |g b - g a| ≤ (moves g b : ℤ) - (moves g a : ℤ) := by
  intro a b hab
  induction b, hab using Nat.le_induction with
  | base => intro _; simp
  | succ b hab ih =>
    intro hbn
    have h1 := ih (by omega)
    have hs := tr_step_bound g b (hstep b (by omega))
    have h3 := abs_sub_le (g (b+1)) (g b) (g a)
    linarith

theorem tr_trav_le (g : ℕ → ℤ) (n : ℕ) (hstep : ∀ t, t < n → |g (t+1) - g t| ≤ 1)
    (l2 h2 : ℤ) (x y : ℕ) (hx : x ≤ n) (hy : y ≤ n) (hgx : g x ≤ l2) (hgy : h2 ≤ g y) :
    trav (g 0) (g n) l2 h2 ≤ moves g n := by
  unfold trav
  have z := tr_moves_zero g
  rcases le_total x y with hxy | hyx
  · have c1 := tr_var g n hstep 0 x (Nat.zero_le _) hx
    have c2 := tr_var g n hstep x y hxy hy
    have c3 := tr_var g n hstep y n hy le_rfl
    have e1 : g 0 - g x ≤ |g x - g 0| := by rw [abs_sub_comm]; exact le_abs_self _
    have e2 : g y - g x ≤ |g y - g x| := le_abs_self _
    have e3 : g y - g n ≤ |g n - g y| := by rw [abs_sub_comm]; exact le_abs_self _
    have e4 : (moves g n : ℤ) - moves g n = 0 := by ring
    refine le_trans (min_le_left _ _) ?_
    linarith
  · have c1 := tr_var g n hstep 0 y (Nat.zero_le _) hy
    have c2 := tr_var g n hstep y x hyx hx
    have c3 := tr_var g n hstep x n hx le_rfl
    have e1 : g y - g 0 ≤ |g y - g 0| := le_abs_self _
    have e2 : g y - g x ≤ |g x - g y| := by rw [abs_sub_comm]; exact le_abs_self _
    have e3 : g n - g x ≤ |g n - g x| := le_abs_self _
    refine le_trans (min_le_right _ _) ?_
    linarith

theorem window : WindowStmt := by
  classical
  intro g n k l h b a hstep hl0 h0h hln hnh hlow hhigh _hl hmono hob
  obtain ⟨tm, htm, hmin⟩ := Finset.exists_min_image (Finset.range (n+1)) g ⟨0, by simp⟩
  have htm' : tm ≤ n := by have := Finset.mem_range.mp htm; omega
  have hmin' : ∀ t, t ≤ n → g tm ≤ g t := fun t ht =>
    hmin t (Finset.mem_range.mpr (by omega))
  obtain ⟨tl, htln, hgtl⟩ := hlow
  have hMl : g tm ≤ l := le_trans (hmin' tl htln) hgtl
  -- the split index: the first obligation whose lower level is not reached
  have hQ : ∃ m, m = k ∨ (m < k ∧ b m < g tm) := ⟨k, Or.inl rfl⟩
  have hi_spec := Nat.find_spec hQ
  have hi_le : Nat.find hQ ≤ k := Nat.find_min' hQ (Or.inl rfl)
  have hup : ∀ j, Nat.find hQ ≤ j → j < k → b j < g tm := by
    intro j hij hjk
    rcases hi_spec with h1 | ⟨h1, h2⟩
    · omega
    · exact lt_of_le_of_lt (hmono _ j hij hjk) h2
  have hl2 : g tm ≤ (if Nat.find hQ = 0 then l else b (Nat.find hQ - 1)) := by
    split_ifs with hi0
    · exact hMl
    · have hnQ := Nat.find_min hQ (show Nat.find hQ - 1 < Nat.find hQ by omega)
      have hnb : ¬ (b (Nat.find hQ - 1) < g tm) := by
        intro hb'
        exact hnQ (Or.inr ⟨by omega, hb'⟩)
      exact le_of_not_gt hnb
  -- the level above, covering the obligations from the split on
  obtain ⟨h2v, hh2a, hh2b, hh2c, y, hy, hgy⟩ : ∃ h2 : ℤ, h ≤ h2 ∧
      (∀ j, Nat.find hQ ≤ j → j < k → a j ≤ h2) ∧
      (h2 = h ∨ ∃ j, Nat.find hQ ≤ j ∧ j < k ∧ h2 = a j) ∧
      ∃ y, y ≤ n ∧ h2 ≤ g y := by
    by_cases hne : (Finset.Ico (Nat.find hQ) k).Nonempty
    · obtain ⟨js, hjs, hjsmax⟩ := Finset.exists_max_image (Finset.Ico (Nat.find hQ) k) a hne
      have hjs' := Finset.mem_Ico.mp hjs
      refine ⟨max h (a js), le_max_left _ _, ?_, ?_, ?_⟩
      · intro j hj1 hj2
        exact le_trans (hjsmax j (Finset.mem_Ico.mpr ⟨hj1, hj2⟩)) (le_max_right _ _)
      · rcases max_choice h (a js) with hc | hc
        · left; exact hc
        · right; exact ⟨js, hjs'.1, hjs'.2, hc⟩
      · rcases max_choice h (a js) with hc | hc
        · obtain ⟨y, hy, hgy⟩ := hhigh
          exact ⟨y, hy, by rw [hc]; exact hgy⟩
        · obtain ⟨y, hy, hg⟩ := hob js hjs'.2
          rcases hg with hg | hg
          · exfalso
            have := hup js hjs'.1 hjs'.2
            have := hmin' y hy
            linarith
          · exact ⟨y, hy, by rw [hc]; exact hg⟩
    · refine ⟨h, le_refl _, ?_, Or.inl rfl, ?_⟩
      · intro j hj1 hj2
        exact absurd ⟨j, Finset.mem_Ico.mpr ⟨hj1, hj2⟩⟩ hne
      · obtain ⟨y, hy, hgy⟩ := hhigh
        exact ⟨y, hy, hgy⟩
  exact ⟨Nat.find hQ, hi_le, _, h2v, rfl, hh2a, hh2b, hh2c,
    tr_trav_le g n hstep _ h2v tm y htm' hy hl2 hgy⟩
