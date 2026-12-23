/-
  Lemma M, Runs.lean: `theorem runs : RunsStmt` (see LEMMA_M_PLAN.md, Runs section).
-/
import L42.LemmaM.Defs
import L42.SP.Plane

namespace Lean42.LemmaM
open Lean42 Lean42.Spec L42.SP


theorem ecr_side {G : Nat → Int} (h1 : Step1 G) (p : Int) (c : Nat) (h : ecr G p c = 1) :
    (G c ≤ p ↔ ¬ G (c + 1) ≤ p) := by
  have := h1 c
  unfold ecr at h
  split_ifs at h with hc <;> omega

theorem stay {G : Nat → Int} (h1 : Step1 G) (p : Int) (a n : Nat) (h : crS G p a n = 0) :
    (G a ≤ p ↔ G (a + n) ≤ p) := by
  have := crS_par h1 p a n
  rw [h] at this
  unfold side at this
  split_ifs at this <;> omega

theorem exists_ecr (G : Nat → Int) (p : Int) (a : Nat) : ∀ n, 1 ≤ crS G p a n →
    ∃ j, j < n ∧ ecr G p (a + j) = 1
  | 0, h => by simp [crS] at h
  | n + 1, h => by
    by_cases hn : 1 ≤ crS G p a n
    · obtain ⟨j, hj, hj'⟩ := exists_ecr G p a n hn
      exact ⟨j, by omega, hj'⟩
    · refine ⟨n, by omega, ?_⟩
      have e : crS G p a (n + 1) = crS G p a n + ecr G p (a + n) := rfl
      unfold ecr at e ⊢
      split_ifs at e ⊢ <;> omega

theorem core (G : Nat → Int) (N : Nat) (hP : Per G N) (hN : 0 < N) (h1 : Step1 G) (p : Int)
    (b : Nat) (hb : G b ≤ p) (hb1 : p < G (b + 1)) (hc : crS G p b N = 2) :
    ∃ m, m + 2 ≤ N ∧ ∀ t, t < N → (p < G (b + 1 + t) ↔ t ≤ m) := by
  have hstep : ecr G p b = 1 := by
    have := h1 b
    unfold ecr
    split_ifs with h <;> omega
  have e := crS_one_add G p b (N - 1)
  rw [show 1 + (N - 1) = N by omega, hc, hstep] at e
  have hc1 : crS G p (b + 1) (N - 1) = 1 := by omega
  obtain ⟨j, hj, hcj⟩ := exists_ecr G p (b + 1) (N - 1) (by omega)
  have e2 := crS_add G p (b + 1) j (N - 1 - j)
  rw [show j + (N - 1 - j) = N - 1 by omega] at e2
  have e3 := crS_one_add G p (b + 1 + j) (N - 2 - j)
  rw [show 1 + (N - 2 - j) = N - 1 - j by omega, hcj] at e3
  rw [e3, hc1] at e2
  have hA : crS G p (b + 1) j = 0 := by omega
  have hB : crS G p (b + 1 + j + 1) (N - 2 - j) = 0 := by omega
  have hhigh : ∀ t, t ≤ j → p < G (b + 1 + t) := by
    intro t ht
    have e4 := crS_add G p (b + 1) t (j - t)
    rw [show t + (j - t) = j by omega, hA] at e4
    have z : crS G p (b + 1) t = 0 := by omega
    have := stay h1 p (b + 1) t z
    omega
  have hcj1 : p < G (b + 1 + j) := by
    have := stay h1 p (b + 1) j hA
    omega
  have hlow1 : G (b + 1 + j + 1) ≤ p := by
    have := ecr_side h1 p (b + 1 + j) hcj
    omega
  have hlow : ∀ t, j < t → t < N → G (b + 1 + t) ≤ p := by
    intro t ht1 ht2
    have e5 := crS_add G p (b + 1 + j + 1) (t - j - 1) (N - 2 - j - (t - j - 1))
    rw [show t - j - 1 + (N - 2 - j - (t - j - 1)) = N - 2 - j by omega, hB] at e5
    have z : crS G p (b + 1 + j + 1) (t - j - 1) = 0 := by omega
    have := stay h1 p (b + 1 + j + 1) (t - j - 1) z
    rw [show b + 1 + j + 1 + (t - j - 1) = b + 1 + t by omega] at this
    omega
  refine ⟨j, by omega, fun t ht => ⟨fun h => ?_, fun h => ?_⟩⟩
  · by_contra hk
    have := hlow t (by omega) ht
    omega
  · exact hhigh t h


theorem exists_up (G : Nat → Int) (N : Nat) (hP : Per G N) (hN : 0 < N) (p : Int) (t0 t1 : Nat)
    (hlo : G t0 ≤ p) (hhi : p < G t1) : ∃ b, G b ≤ p ∧ p < G (b + 1) := by
  by_contra hne
  push_neg at hne
  have hall : ∀ n, G (t0 + n) ≤ p := by
    intro n
    induction n with
    | zero => simpa using hlo
    | succ k ih =>
      show G (t0 + k + 1) ≤ p
      exact hne (t0 + k) ih
  have hy := hall (t1 + N * t0 - t0)
  have hyy : t0 + (t1 + N * t0 - t0) = t1 + N * t0 := by
    have : t0 ≤ N * t0 := Nat.le_mul_of_pos_left t0 hN
    omega
  rw [hyy, per_mul hP t1 t0] at hy
  omega

theorem runs : RunsStmt := by
  intro w hpoly A p hA ⟨t0, ht0, hlo⟩ ⟨t1, ht1, hhi⟩ hcc
  have hn : 0 < w.length := by have := hpoly.1; omega
  have h1 : Step1 (Gw w A) := Gw_step hpoly hA
  have hP : Per (Gw w A) w.length := Gw_per
  have hcc' : crossCount w A p = crS (Gw w A) p 0 w.length := crossCount_eq hpoly p
  have hev := total_even h1 hP p
  have hlo' : Gw w A t0 ≤ p := by rw [Gw_eq (A := A) hpoly (by omega)]; exact hlo
  have hhi' : p < Gw w A t1 := by rw [Gw_eq (A := A) hpoly (by omega)]; omega
  have hpos := total_pos h1 hP hn p hlo' hhi'
  have h2 : crossCount w A p = 2 := by omega
  have hcrs : crS (Gw w A) p 0 w.length = 2 := by omega
  obtain ⟨b, hb, hb1⟩ := exists_up (Gw w A) w.length hP hn p t0 t1 hlo' hhi'
  have hcrs_b : crS (Gw w A) p b w.length = 2 := by rw [crS_shift hP p b]; exact hcrs
  obtain ⟨m, hm2, hm⟩ := core (Gw w A) w.length hP hn h1 p b hb hb1 hcrs_b
  have hiff : ∀ s, p < Gw w A (b + 1 + s) ↔ s % w.length ≤ m := by
    intro s
    have e : Gw w A (b + 1 + s) = Gw w A (b + 1 + s % w.length) := by
      rw [← per_mul hP (b + 1 + s % w.length) (s / w.length)]
      congr 1
      have := Nat.mod_add_div s w.length
      omega
    rw [e]
    exact hm (s % w.length) (Nat.mod_lt _ hn)
  have hcvG : ∀ c x, crd A (cv w (c % w.length) x) = Gw w A (c + x) := by
    intro c x
    simp only [cv, Gw, Nat.mod_add_mod]
  have hG1 : Gw w A (b + 1) = p + 1 := by
    have := h1 b
    omega
  have hG0 : Gw w A b = p := by
    have := h1 b
    omega
  -- the high run (levels above p) is b+1, ..., b+1+m
  have hmhigh : p < Gw w A (b + 1 + m) := (hm m (by omega)).2 le_rfl
  have hlowm : Gw w A (b + 1 + m + 1) ≤ p := by
    have := hm (m + 1) (by omega)
    rw [show b + 1 + (m + 1) = b + 1 + m + 1 by omega] at this
    by_contra hc
    have := this.1 (by omega)
    omega
  have hGm : Gw w A (b + 1 + m) = p + 1 := by
    have := h1 (b + 1 + m)
    omega
  refine ⟨h2, ⟨(b + 1) % w.length, m, Nat.mod_lt _ hn, hm2, ?_, ?_, ?_⟩,
    ⟨(b + m + 2) % w.length, w.length - m - 2, Nat.mod_lt _ hn, by omega, ?_, ?_, ?_⟩⟩
  · rw [hcvG, Nat.add_zero, hG1]
  · rw [hcvG, hGm]
  · intro t ht
    rw [hcvG]
    have hh := hm t ht
    constructor
    · intro h
      exact hh.1 (by omega)
    · intro h
      have := hh.2 h
      omega
  · have hl : Gw w A (b + m + 2) ≤ p := by
      have := hm (m + 1) (by omega)
      rw [show b + 1 + (m + 1) = b + m + 2 by omega] at this
      by_contra hc
      have := this.1 (by omega)
      omega
    rw [hcvG]
    have hgm : Gw w A (b + m + 2) = Gw w A (b + 1 + m + 1) := by
      congr 1
      omega
    have hfin := h1 (b + 1 + m)
    show Gw w A (b + m + 2) = p
    omega
  · rw [hcvG, show b + m + 2 + (w.length - m - 2) = b + w.length by omega, hP b, hG0]
  · intro t ht
    rw [hcvG, show b + m + 2 + t = b + 1 + (m + 1 + t) by omega, ← not_lt, hiff]
    by_cases hk : m + 1 + t < w.length
    · rw [Nat.mod_eq_of_lt hk]
      constructor
      · intro h; omega
      · intro h; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      constructor
      · intro h; omega
      · intro h; omega

end Lean42.LemmaM
