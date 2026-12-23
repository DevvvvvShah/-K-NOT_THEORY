import L42.LemmaM.Defs
import Lean42.SimpleRev
open Lean42 Lean42.Spec
namespace Lean42.LemmaM
open Lean42

def ez : Pt := ![0, 0, 1]

def UV (d : Pt) : Prop :=
  d = ![1, 0, 0] ∨ d = ![-1, 0, 0] ∨ d = ![0, 1, 0] ∨ d = ![0, -1, 0] ∨ d = ![0, 0, 1] ∨ d = ![0, 0, -1]

theorem pb (x p : ℚ) (hx : 0 ≤ x) (hp : 0 ≤ p) (hp' : p ≤ 1/2) : 0 ≤ x * p ∧ x * p ≤ x / 2 :=
  ⟨mul_nonneg hx hp, by linarith [mul_le_mul_of_nonneg_left hp' hx]⟩





theorem e3_two : e3 2 = ez := by
  ext i; fin_cases i <;> simp [e3_apply, ez]

theorem lift_eq (δ : Pt → ℚ) (p : Pt) : lift δ p = p + δ p • ez := by
  simp only [lift, e3_two]

theorem lift_inj {q q' : Pt} {r r' : ℚ} (hq : IsLat q) (hq' : IsLat q') (hr : 0 ≤ r) (hr1 : r < 1/2)
    (hr' : 0 ≤ r') (hr1' : r' < 1/2) (h : q + r • ez = q' + r' • ez) : q = q' := by
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  have h2 := congrFun h 2
  simp [ez, e3_apply] at h0 h1 h2
  obtain ⟨m, hm⟩ := hq 2
  obtain ⟨m', hm'⟩ := hq' 2
  have hmm : m = m' := by
    have a1 : ((m - m' : ℤ) : ℚ) < 1 := by push_cast; linarith
    have a2 : (-1 : ℚ) < ((m - m' : ℤ) : ℚ) := by push_cast; linarith
    have b1 : m - m' < 1 := by exact_mod_cast a1
    have b2 : -1 < m - m' := by exact_mod_cast a2
    omega
  funext i
  fin_cases i
  · simp [h0]
  · simp [h1]
  · show q 2 = q' 2; rw [hm, hm', hmm]

theorem simple_rotate {L : List Pt} (h : Simple L) (k : ℕ) : Simple (L.rotate k) := by
  obtain ⟨h3, hnd, hp⟩ := h
  refine ⟨by simpa using h3, (List.nodup_rotate).2 hnd, ?_⟩
  intro e he e' he' hne
  exact hp e ((mem_edges_rotate_iter k).1 he) e' ((mem_edges_rotate_iter k).1 he') hne

theorem pset_rotate (L : List Pt) (k : ℕ) : pset (L.rotate k) = pset L := by
  ext x
  simp only [pset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, hx⟩; exact ⟨e, (mem_edges_rotate_iter k).1 he, hx⟩
  · rintro ⟨e, he, hx⟩; exact ⟨e, (mem_edges_rotate_iter k).2 he, hx⟩

theorem edges_four (a b c : Pt) (R : List Pt) :
    edges (a :: b :: c :: R) = (a, b) :: (b, c) :: chain (c :: (R ++ [a])) := by
  simp [edges_cons_cons, chain]

theorem mem_pset_four (a b c : Pt) (R : List Pt) (x : Pt) :
    x ∈ pset (a :: b :: c :: R) ↔
      x ∈ seg a b ∨ x ∈ seg b c ∨ ∃ e ∈ chain (c :: (R ++ [a])), x ∈ seg e.1 e.2 := by
  simp only [pset, edges_four, List.mem_cons, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he | he | he, hx⟩
    · subst he; exact Or.inl hx
    · subst he; exact Or.inr (Or.inl hx)
    · exact Or.inr (Or.inr ⟨e, he, hx⟩)
  · rintro (h | h | ⟨e, he, h⟩)
    · exact ⟨_, Or.inl rfl, h⟩
    · exact ⟨_, Or.inr (Or.inl rfl), h⟩
    · exact ⟨e, Or.inr (Or.inr he), h⟩

/-- the far edges of a simple polygon a b c R: a point of an edge not at a, b, c lies on no
edge (a,b) or (b,c) at a point that is not an endpoint. -/
theorem far_pairOK {a b c : Pt} {R : List Pt} (h : Simple (a :: b :: c :: R)) {e : Pt × Pt}
    (he : e ∈ chain (c :: (R ++ [a]))) {x : Pt} (hx : x ∈ seg e.1 e.2) {e0 : Pt × Pt}
    (he0 : e0 = (a, b) ∨ e0 = (b, c)) (hx0 : x ∈ seg e0.1 e0.2) :
    (x = e0.1 ∨ x = e0.2) ∧ (x = e.1 ∨ x = e.2) := by
  obtain ⟨_, hnd, hp⟩ := h
  have hmem : ∀ y, y ∈ chain (c :: (R ++ [a])) → y.1 ∈ c :: (R ++ [a]) ∧ y.2 ∈ c :: (R ++ [a]) :=
    fun y hy => chain_mem _ hy
  have hb : b ∉ c :: (R ++ [a]) := by
    intro hm
    simp only [List.mem_cons, List.mem_append, List.mem_singleton] at hm
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    tauto
  have hE0 : e0 ∈ edges (a :: b :: c :: R) := by
    rw [edges_four]; rcases he0 with rfl | rfl <;> simp
  have hE : e ∈ edges (a :: b :: c :: R) := by
    rw [edges_four]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  have hne : e0 ≠ e := by
    intro heq
    rcases he0 with h0 | h0
    · have h2 : e.2 = b := by rw [← heq, h0]
      exact hb (h2 ▸ (hmem e he).2)
    · have h2 : e.1 = b := by rw [← heq, h0]
      exact hb (h2 ▸ (hmem e he).1)
  exact hp e0 hE0 e hE hne x hx0 hx


set_option maxHeartbeats 1000000 in
theorem coord_T1N (t d1 d2 : Pt) (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez)
    (H2 : d1 ≠ -ez) (a c η u v l : ℚ) (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2)
    (hη : 0 < η) (hη' : η < 1/2) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (hl0 : 0 ≤ l)
    (h : (t + d1 + a • ez) + u • (t - (t + d1 + a • ez)) + v • ((t + η • ez) - (t + d1 + a • ez))
      = t + l • (d2 + c • ez)) :
    (1 - u - v) * (1 + a) = 0 ∧ v * η = 0 := by
  have hμ : 0 ≤ 1 - u - v := by linarith
  have hE0 := congrFun h 0
  have hE1 := congrFun h 1
  have hE2 := congrFun h 2
  clear h
  obtain ⟨q1, q2⟩ := pb (1 - u - v) a hμ ha ha'.le
  obtain ⟨r1, r2⟩ := pb v η hv hη.le hη'.le
  obtain ⟨s1, s2⟩ := pb l c hl0 hc hc'.le
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ez, Matrix.vecHead, Matrix.vecTail] at hE0 hE1 hE2 hne H1 H2 <;>
    refine ⟨?_, ?_⟩ <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem coord_T2P (t d1 d2 : Pt) (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez)
    (H2 : d1 ≠ -ez) (a c η u v l : ℚ) (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2)
    (hη : 0 < η) (hη' : η < 1/2) (hu : 0 ≤ u) (hv : 0 ≤ v) (huv : u + v ≤ 1) (hl0 : 0 ≤ l)
    (hl1 : l ≤ 1)
    (h : (t + η • ez) + u • ((t + d2 + c • ez) - (t + η • ez)) + v • (t - (t + η • ez))
      = (t + η • ez) + l • ((t + d1 + a • ez) - (t + η • ez))) :
    u * (1 + η - c) = 0 ∧ v * η = 0 := by
  have hμ : 0 ≤ 1 - u - v := by linarith
  have hE0 := congrFun h 0
  have hE1 := congrFun h 1
  have hE2 := congrFun h 2
  clear h
  obtain ⟨q1, q2⟩ := pb u η hu hη.le hη'.le
  obtain ⟨q3, q4⟩ := pb u c hu hc hc'.le
  obtain ⟨r1, r2⟩ := pb v η hv hη.le hη'.le
  obtain ⟨s1, s2⟩ := pb l η hl0 hη.le hη'.le
  obtain ⟨s3, s4⟩ := pb l a hl0 ha ha'.le
  obtain ⟨s5, s6⟩ := pb l c hl0 hc hc'.le
  have m1 : 0 ≤ l * (1 + a - η) := mul_nonneg hl0 (by linarith)
  have m2 : 0 ≤ u * (1 + η - c) := mul_nonneg hu (by linarith)
  have m3 : 0 ≤ l * (1 - c) := mul_nonneg hl0 (by linarith)
  have m4 : 0 ≤ (1 - u - v) * η := mul_nonneg hμ hη.le
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ez, Matrix.vecHead, Matrix.vecTail] at hE0 hE1 hE2 hne H1 H2 <;>
    refine ⟨?_, ?_⟩ <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem coord_QA (t d1 d2 : Pt) (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez)
    (H2 : d1 ≠ -ez) (a c η l1 l2 : ℚ) (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2)
    (hη : 0 < η) (hη' : η < 1/2) (hl1 : 0 ≤ l1) (hl1' : l1 ≤ 1) (hl2 : 0 ≤ l2) (hl2' : l2 ≤ 1)
    (h : (t + η • ez) + l1 • ((t + d1 + a • ez) - (t + η • ez)) = t + l2 • ((t + d2 + c • ez) - t)) :
    False := by
  have hE0 := congrFun h 0
  have hE1 := congrFun h 1
  have hE2 := congrFun h 2
  clear h
  obtain ⟨q1, q2⟩ := pb l1 a hl1 ha ha'.le
  obtain ⟨q3, q4⟩ := pb l1 η hl1 hη.le hη'.le
  obtain ⟨q5, q6⟩ := pb l2 c hl2 hc hc'.le
  obtain ⟨q7, q8⟩ := pb l2 η hl2 hη.le hη'.le
  have m1 : 0 ≤ l1 * (1 + a - η) := mul_nonneg hl1 (by linarith)
  have m2 : 0 ≤ l2 * (1 - c) := mul_nonneg hl2 (by linarith)
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ez, Matrix.vecHead, Matrix.vecTail] at hE0 hE1 hE2 hne H1 H2 <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem coord_QB (t d1 : Pt) (hd1 : UV d1) (H2 : d1 ≠ -ez) (a η l1 κ : ℚ) (ha : 0 ≤ a)
    (ha' : a < 1/2) (hη : 0 < η) (hη' : η < 1/2) (hl1 : 0 ≤ l1) (hl1' : l1 ≤ 1) (hκ : 0 ≤ κ)
    (hκ' : κ ≤ 1)
    (h : (t + η • ez) + l1 • ((t + d1 + a • ez) - (t + η • ez)) = (t + η • ez) + κ • (t - (t + η • ez))) :
    l1 * (1 + a - η) = 0 := by
  have hE0 := congrFun h 0
  have hE1 := congrFun h 1
  have hE2 := congrFun h 2
  clear h
  obtain ⟨q1, q2⟩ := pb l1 a hl1 ha ha'.le
  obtain ⟨q3, q4⟩ := pb l1 η hl1 hη.le hη'.le
  obtain ⟨q5, q6⟩ := pb κ η hκ hη.le hη'.le
  have m1 : 0 ≤ l1 * (1 + a - η) := mul_nonneg hl1 (by linarith)
  have m2 : 0 ≤ κ * η := mul_nonneg hκ hη.le
  have m3 : κ * η ≤ η := by nlinarith
  rcases hd1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ez, Matrix.vecHead, Matrix.vecTail] at hE0 hE1 hE2 H2 <;>
    linarith

set_option maxHeartbeats 1000000 in
theorem coord_QC (t d2 : Pt) (hd2 : UV d2) (H1 : d2 ≠ ez) (c η l2 κ : ℚ) (hc : 0 ≤ c)
    (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2) (hl2 : 0 ≤ l2) (hl2' : l2 ≤ 1) (hκ : 0 ≤ κ)
    (hκ' : κ ≤ 1)
    (h : t + l2 • ((t + d2 + c • ez) - t) = (t + η • ez) + κ • (t - (t + η • ez))) :
    l2 = 0 := by
  have hE0 := congrFun h 0
  have hE1 := congrFun h 1
  have hE2 := congrFun h 2
  clear h
  obtain ⟨q5, q6⟩ := pb l2 c hl2 hc hc'.le
  obtain ⟨q7, q8⟩ := pb κ η hκ hη.le hη'.le
  have m2 : 0 ≤ l2 * (1 - c) := mul_nonneg hl2 (by linarith)
  have m3 : κ * η ≤ η := by nlinarith
  rcases hd2 with rfl | rfl | rfl | rfl | rfl | rfl <;>
    simp [ez, Matrix.vecHead, Matrix.vecTail] at hE0 hE1 hE2 H1 <;>
    linarith


theorem edges_five (a b c d : Pt) (R : List Pt) :
    edges (a :: b :: c :: d :: R) = (a, b) :: (b, c) :: (c, d) :: chain (d :: (R ++ [a])) := by
  simp [edges_cons_cons, chain]

theorem pairOK_symm {e e' : Pt × Pt} (h : PairOK e e') : PairOK e' e :=
  fun x h1 h2 => ⟨(h x h2 h1).2, (h x h2 h1).1⟩

theorem mem_of_F {t d1 d2 : Pt} {RT : List Pt} {a c : ℚ} {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]))) :
    e.1 ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT ∧
    e.2 ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT := by
  obtain ⟨h1, h2⟩ := chain_mem _ he
  constructor <;>
  · simp only [List.mem_cons, List.mem_append, List.mem_singleton] at h1 h2 ⊢
    tauto

/-- far edges meet the segment from the apex `P` to a raised `t` only at `P` -/
theorem farA {t d1 d2 : Pt} {RT : List Pt} {a c : ℚ}
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    {r : ℚ} (hr : 0 ≤ r) (hr' : r < 1/2) {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])))
    {x : Pt} (hx : x ∈ seg e.1 e.2) (hx0 : x ∈ seg (t + d1 + a • ez) (t + r • ez)) :
    x = t + d1 + a • ez := by
  have h := far_pairOK (hS r hr hr') he hx (e0 := (t + d1 + a • ez, t + r • ez)) (Or.inl rfl) hx0
  obtain ⟨h1, h2⟩ := h
  rcases h1 with h1 | h1
  · exact h1
  · exfalso
    obtain ⟨m1, m2⟩ := mem_of_F he
    rcases h2 with h2 | h2
    · exact hnot _ m1 r hr hr' (h2.symm.trans h1)
    · exact hnot _ m2 r hr hr' (h2.symm.trans h1)

/-- far edges meet the segment from a raised `t` to `N` only at `N` -/
theorem farB {t d1 d2 : Pt} {RT : List Pt} {a c : ℚ}
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    {r : ℚ} (hr : 0 ≤ r) (hr' : r < 1/2) {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])))
    {x : Pt} (hx : x ∈ seg e.1 e.2) (hx0 : x ∈ seg (t + r • ez) (t + d2 + c • ez)) :
    x = t + d2 + c • ez := by
  have h := far_pairOK (hS r hr hr') he hx (e0 := (t + r • ez, t + d2 + c • ez)) (Or.inr rfl) hx0
  obtain ⟨h1, h2⟩ := h
  rcases h1 with h1 | h1
  · exfalso
    obtain ⟨m1, m2⟩ := mem_of_F he
    rcases h2 with h2 | h2
    · exact hnot _ m1 r hr hr' (h2.symm.trans h1)
    · exact hnot _ m2 r hr hr' (h2.symm.trans h1)
  · exact h1

/-- a far edge contains no point of the column of `t` -/
theorem colFar {t d1 d2 : Pt} {RT : List Pt} {a c : ℚ}
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    {r : ℚ} (hr : 0 ≤ r) (hr' : r < 1/2) {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])))
    {x : Pt} (hx : x ∈ seg e.1 e.2) (hxr : x = t + r • ez) : False := by
  have h := farA hS hnot hr hr' he hx (x := x) (by rw [hxr]; exact right_mem_seg _ _)
  exact hnot (t + d1 + a • ez) (by simp) r hr hr' (h.symm.trans (by rw [hxr]) |>.symm ▸ rfl)


theorem ne_of_eta {t : Pt} {η : ℚ} (hη : 0 < η) : t + η • ez ≠ t := by
  intro h
  have := congrFun h 2
  simp [ez] at this
  linarith

/-- the triangle over the edge (P, t) with apex t + η ez meets the polygon only in the edge -/
theorem tri_T1 {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez) (H2 : d1 ≠ -ez)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    {x : Pt} (hx : x ∈ tri (t + d1 + a • ez) t (t + η • ez))
    (hx2 : x ∈ pset ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT)) :
    x ∈ seg (t + d1 + a • ez) t := by
  have hS0 : Simple ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    have := hS 0 le_rfl (by norm_num)
    simpa only [zero_smul, add_zero] using this
  rw [mem_pset_four] at hx2
  obtain ⟨u, v, hu, hv, huv, hxuv⟩ := mem_tri.1 hx
  rcases hx2 with h | h | ⟨e, he, h⟩
  · exact h
  · obtain ⟨l, hl0, hl1, hxl⟩ := mem_seg.1 h
    have e1 : (t + d2 + c • ez) - t = d2 + c • ez := by abel
    rw [e1] at hxl
    have hc1 := coord_T1N t d1 d2 hd1 hd2 hne H1 H2 a c η u v l ha ha' hc hc' hη hη' hu hv huv hl0
      (hxuv.symm.trans hxl)
    obtain ⟨h1, h2⟩ := hc1
    have hμ : 1 - u - v = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    have hv0 : v = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · linarith
    have hu1 : u = 1 := by linarith
    have hxt : x = t := by
      rw [hxuv, hu1, hv0]; simp
    rw [hxt]; exact right_mem_seg _ _
  · by_cases hs : u + v = 0
    · have hu0 : u = 0 := by linarith
      have hv0 : v = 0 := by linarith
      have hxP : x = t + d1 + a • ez := by rw [hxuv, hu0, hv0]; simp
      rw [hxP]; exact left_mem_seg _ _
    · have hs' : 0 < u + v := lt_of_le_of_ne (by linarith) (Ne.symm hs)
      set r : ℚ := v * η / (u + v) with hr_def
      have hr0 : 0 ≤ r := by positivity
      have hrη : r ≤ η := by
        rw [hr_def, div_le_iff₀ hs']; nlinarith
      have hx0 : x ∈ seg (t + d1 + a • ez) (t + r • ez) := by
        refine mem_seg.2 ⟨u + v, by linarith, huv, ?_⟩
        have key : u • (t - (t + d1 + a • ez)) + v • (t + η • ez - (t + d1 + a • ez))
            = (u + v) • (t + r • ez - (t + d1 + a • ez)) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hr_def, ez]
          field_simp
          ring
        rw [hxuv, add_assoc, key]
      have hxP := farA hS hnot hr0 (by linarith) he h hx0
      rw [hxP]; exact left_mem_seg _ _


/-- the triangle over the edge (t + η ez, N) with apex t meets the polygon only in that edge -/
theorem tri_T2 {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez) (H2 : d1 ≠ -ez)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    {x : Pt} (hx : x ∈ tri (t + η • ez) (t + d2 + c • ez) t)
    (hx2 : x ∈ pset ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT)) :
    x ∈ seg (t + η • ez) (t + d2 + c • ez) := by
  rw [mem_pset_four] at hx2
  obtain ⟨u, v, hu, hv, huv, hxuv⟩ := mem_tri.1 hx
  rcases hx2 with h | h | ⟨e, he, h⟩
  · obtain ⟨l, hl0, hl1, hxl⟩ := mem_seg.1 h
    have hxl' : x = (t + η • ez) + (1 - l) • ((t + d1 + a • ez) - (t + η • ez)) := by
      rw [hxl]; module
    obtain ⟨h1, h2⟩ := coord_T2P t d1 d2 hd1 hd2 hne H1 H2 a c η u v (1 - l) ha ha' hc hc' hη hη'
      hu hv huv (by linarith) (by linarith) (hxuv.symm.trans hxl')
    have hu0 : u = 0 := by
      rcases mul_eq_zero.1 h1 with h | h
      · exact h
      · linarith
    have hv0 : v = 0 := by
      rcases mul_eq_zero.1 h2 with h | h
      · exact h
      · linarith
    have hxT : x = t + η • ez := by rw [hxuv, hu0, hv0]; simp
    rw [hxT]; exact left_mem_seg _ _
  · exact h
  · by_cases hu1 : u = 1
    · have hv0 : v = 0 := by linarith
      have hxN : x = t + d2 + c • ez := by rw [hxuv, hu1, hv0]; simp
      rw [hxN]; exact right_mem_seg _ _
    · have hu1' : u < 1 := lt_of_le_of_ne (by linarith) hu1
      have hs' : 0 < 1 - u := by linarith
      set r : ℚ := (1 - u - v) * η / (1 - u) with hr_def
      have hr0 : 0 ≤ r := div_nonneg (mul_nonneg (by linarith) hη.le) hs'.le
      have hrη : r ≤ η := by
        rw [hr_def, div_le_iff₀ hs']; nlinarith
      have hx0 : x ∈ seg (t + r • ez) (t + d2 + c • ez) := by
        refine mem_seg.2 ⟨u, hu, by linarith, ?_⟩
        have key : (t + η • ez) + u • ((t + d2 + c • ez) - (t + η • ez)) + v • (t - (t + η • ez))
            = (t + r • ez) + u • ((t + d2 + c • ez) - (t + r • ez)) := by
          ext i
          simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, hr_def, ez]
          field_simp
          ring
        rw [hxuv, key]
      have hxN := farB hS hnot hr0 (by linarith) he h hx0
      rw [hxN]; exact right_mem_seg _ _


theorem pairAB {t d1 : Pt} {a η : ℚ}
    (hd1 : UV d1) (H2 : d1 ≠ -ez) (ha : 0 ≤ a) (ha' : a < 1/2) (hη : 0 < η) (hη' : η < 1/2) :
    PairOK ((t + d1 + a • ez), (t + η • ez)) ((t + η • ez), t) := by
  intro x hxA hxB
  change x ∈ seg (t + d1 + a • ez) (t + η • ez) at hxA
  change x ∈ seg (t + η • ez) t at hxB
  obtain ⟨l, hl0, hl1, hxl⟩ := mem_seg.1 hxA
  obtain ⟨κ, hκ0, hκ1, hxκ⟩ := mem_seg.1 hxB
  have hxl' : x = (t + η • ez) + (1 - l) • ((t + d1 + a • ez) - (t + η • ez)) := by
    rw [hxl]; module
  have hc := coord_QB t d1 hd1 H2 a η (1 - l) κ ha ha' hη hη' (by linarith) (by linarith) hκ0 hκ1
    (hxl'.symm.trans hxκ)
  have hl : 1 - l = 0 := by
    rcases mul_eq_zero.1 hc with h | h
    · exact h
    · linarith
  have hxT : x = t + η • ez := by rw [hxl', hl]; simp
  exact ⟨Or.inr hxT, Or.inl hxT⟩

theorem pairAC_false {t d1 d2 : Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez) (H2 : d1 ≠ -ez)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    {x : Pt} (hxA : x ∈ seg (t + d1 + a • ez) (t + η • ez))
    (hxC : x ∈ seg t (t + d2 + c • ez)) : False := by
  obtain ⟨l, hl0, hl1, hxl⟩ := mem_seg.1 hxA
  obtain ⟨l2, hl20, hl21, hxl2⟩ := mem_seg.1 hxC
  have hxl' : x = (t + η • ez) + (1 - l) • ((t + d1 + a • ez) - (t + η • ez)) := by
    rw [hxl]; module
  exact coord_QA t d1 d2 hd1 hd2 hne H1 H2 a c η (1 - l) l2 ha ha' hc hc' hη hη'
    (by linarith) (by linarith) hl20 hl21 (hxl'.symm.trans hxl2)

theorem pairBC {t d2 : Pt} {c η : ℚ} (hd2 : UV d2) (H1 : d2 ≠ ez)
    (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2) :
    PairOK ((t + η • ez), t) (t, (t + d2 + c • ez)) := by
  intro x hxB hxC
  change x ∈ seg (t + η • ez) t at hxB
  change x ∈ seg t (t + d2 + c • ez) at hxC
  obtain ⟨κ, hκ0, hκ1, hxκ⟩ := mem_seg.1 hxB
  obtain ⟨l2, hl20, hl21, hxl2⟩ := mem_seg.1 hxC
  have hl := coord_QC t d2 hd2 H1 c η l2 κ hc hc' hη hη' hl20 hl21 hκ0 hκ1 (hxl2.symm.trans hxκ)
  have hxT : x = t := by rw [hxl2, hl]; simp
  exact ⟨Or.inr hxT, Or.inl hxT⟩

theorem pairAF_ok {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    (hη : 0 < η) (hη' : η < 1/2) {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]))) :
    PairOK ((t + d1 + a • ez), (t + η • ez)) e := by
  have hSη := hS η hη.le hη'
  have hA : ((t + d1 + a • ez), (t + η • ez)) ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) := by
    rw [edges_four]; simp
  have hE : e ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) := by
    rw [edges_four]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  have hne : ((t + d1 + a • ez), (t + η • ez)) ≠ e := by
    intro h
    have h2 : e.2 = t + η • ez := (congrArg Prod.snd h).symm
    exact hnot e.2 (mem_of_F he).2 η hη.le hη' h2
  exact hSη.2.2 _ hA e hE hne


theorem pairBF_false {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez)
    (hη : 0 < η) (hη' : η < 1/2) {e : Pt × Pt}
    (he : e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])))
    {x : Pt} (hxB : x ∈ seg (t + η • ez) t) (hxe : x ∈ seg e.1 e.2) : False := by
  obtain ⟨κ, hκ0, hκ1, hxκ⟩ := mem_seg.1 hxB
  have hxr : x = t + ((1 - κ) * η) • ez := by
    rw [hxκ]
    ext i
    fin_cases i <;> simp [ez, Matrix.vecHead, Matrix.vecTail] <;> try ring
  have h0 : 0 ≤ (1 - κ) * η := mul_nonneg (by linarith) hη.le
  have h1 : (1 - κ) * η < 1/2 := by nlinarith
  exact colFar hS hnot h0 h1 he hxe hxr

theorem simple_Q1 {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez) (H2 : d1 ≠ -ez)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez) :
    Simple ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) := by
  have hS0 : Simple ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    have := hS 0 le_rfl (by norm_num)
    simpa only [zero_smul, add_zero] using this
  have hnd : ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT).Nodup := by
    obtain ⟨hPnot, hrest⟩ := List.nodup_cons.1 hS0.2.1
    have hPT : (t + d1 + a • ez) ≠ t + η • ez := hnot _ (by simp) η hη.le hη'
    have key : ∀ q ∈ (t + d2 + c • ez) :: RT, q ≠ t + η • ez :=
      fun q hq => hnot q (List.mem_cons_of_mem _ hq) η hη.le hη'
    have hTt : t + η • ez ≠ t := ne_of_eta hη
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hrest⟩⟩
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact hPT h
      · exact hPnot h
    · intro h
      rcases List.mem_cons.1 h with h | h
      · exact hTt h
      · exact key _ h rfl
  have ht_out : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, q ≠ t := fun q hq h =>
    hnot q hq 0 le_rfl (by norm_num) (by rw [zero_smul, add_zero]; exact h)
  have hA : ((t + d1 + a • ez), (t + η • ez)) ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    rw [edges_five]; simp
  have hB : ((t + η • ez), t) ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    rw [edges_five]; simp
  have hC : (t, (t + d2 + c • ez)) ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    rw [edges_five]; simp
  have hF : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])),
      e ∈ edges ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    intro e he
    rw [edges_five]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hAB : PairOK ((t + d1 + a • ez), (t + η • ez)) ((t + η • ez), t) := pairAB hd1 H2 ha ha' hη hη'
  have hBC : PairOK ((t + η • ez), t) (t, (t + d2 + c • ez)) := pairBC hd2 H1 hc hc' hη hη'
  have hAC : ∀ x, x ∈ seg (t + d1 + a • ez) (t + η • ez) → x ∈ seg t (t + d2 + c • ez) → False :=
    fun x h1 h2 => pairAC_false hd1 hd2 hne H1 H2 ha ha' hc hc' hη hη' h1 h2
  have hAF : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])),
      PairOK ((t + d1 + a • ez), (t + η • ez)) e := fun e he => pairAF_ok hS hnot hη hη' he
  have hBF : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])), ∀ x,
      x ∈ seg (t + η • ez) t → x ∈ seg e.1 e.2 → False :=
    fun e he x h1 h2 => pairBF_false hS hnot hη hη' he h1 h2
  have hF0 : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])),
      e ∈ edges ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    intro e he
    rw [edges_four]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  have hC0 : (t, (t + d2 + c • ez)) ∈ edges ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    rw [edges_four]; simp
  have hCF : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])),
      PairOK (t, (t + d2 + c • ez)) e := by
    intro e he
    have hne0 : (t, (t + d2 + c • ez)) ≠ e := by
      intro h
      have h1 : e.1 = t := (congrArg Prod.fst h).symm
      exact ht_out _ (mem_of_F he).1 h1
    exact hS0.2.2 _ hC0 e (hF0 e he) hne0
  have hFF : ∀ e ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])), ∀ e' ∈ chain ((t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])), e ≠ e' → PairOK e e' := by
    intro e he e' he' hne'
    exact hS0.2.2 e (hF0 e he) e' (hF0 e' he') hne'
  refine ⟨by simp, hnd, ?_⟩
  intro e he e' he' hne'
  rw [edges_five] at he he'
  simp only [List.mem_cons] at he he'
  rcases he with h1 | h1 | h1 | h1 <;> rcases he' with h2 | h2 | h2 | h2
  · exact absurd (h1.trans h2.symm) hne'
  · rw [h1, h2]; exact hAB
  · rw [h1, h2]; exact fun x hx1 hx2 => (hAC x hx1 hx2).elim
  · rw [h1]; exact hAF e' h2
  · rw [h1, h2]; exact pairOK_symm hAB
  · exact absurd (h1.trans h2.symm) hne'
  · rw [h1, h2]; exact hBC
  · rw [h1]; exact fun x hx1 hx2 => (hBF e' h2 x hx1 hx2).elim
  · rw [h1, h2]; exact fun x hx1 hx2 => (hAC x hx2 hx1).elim
  · rw [h1, h2]; exact pairOK_symm hBC
  · exact absurd (h1.trans h2.symm) hne'
  · rw [h1]; exact hCF e' h2
  · rw [h2]; exact pairOK_symm (hAF e h1)
  · rw [h2]; exact fun x hx1 hx2 => (hBF e h1 x hx2 hx1).elim
  · rw [h2]; exact pairOK_symm (hCF e h1)
  · exact hFF e h1 e' h2 hne'


theorem geoA {t d1 d2 : Pt} {RT : List Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2) (H1 : d2 ≠ ez) (H2 : d1 ≠ -ez)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      Simple ((t + d1 + a • ez) :: (t + r • ez) :: (t + d2 + c • ez) :: RT))
    (hnot : ∀ q ∈ (t + d1 + a • ez) :: (t + d2 + c • ez) :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 →
      q ≠ t + r • ez) :
    Equiv ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT)
      ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) := by
  have hS0 : Simple ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT) := by
    have := hS 0 le_rfl (by norm_num)
    simpa only [zero_smul, add_zero] using this
  have hSη := hS η hη.le hη'
  have hQ := simple_Q1 hd1 hd2 hne H1 H2 ha ha' hc hc' hη hη' hS hnot
  have step1 : DeltaMove ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT)
      ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) :=
    deltaMove_mk hS0 hQ (fun x hx hx2 => tri_T1 hd1 hd2 hne H1 H2 ha ha' hc hc' hη hη' hS hnot hx hx2)
  have eq1 : ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT).rotate 1
      = (t + η • ez) :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]) := rfl
  have eq2 : ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT).rotate 1
      = (t + η • ez) :: t :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]) := rfl
  have eq3 : ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT).rotate 1
      = (t + η • ez) :: t :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]) := rfl
  have hrotS : Simple ((t + η • ez) :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])) := by
    have := simple_rotate hSη 1
    rw [eq1] at this; exact this
  have hrotQ : Simple ((t + η • ez) :: t :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])) := by
    have := simple_rotate hQ 1
    rw [eq2] at this; exact this
  have epset : pset ((t + η • ez) :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]))
      = pset ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) := by
    rw [← eq1, pset_rotate]
  have step2 : DeltaMove ((t + η • ez) :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]))
      ((t + η • ez) :: t :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])) :=
    deltaMove_mk hrotS hrotQ (fun x hx hx2 => by
      rw [epset] at hx2
      exact tri_T2 hd1 hd2 hne H1 H2 ha ha' hc hc' hη hη' hS hnot hx hx2)
  have e1 := Equiv.of_delta step1
  have e2 : Equiv ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT)
      ((t + η • ez) :: t :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez])) := by
    have := Equiv.rotate ((t + d1 + a • ez) :: (t + η • ez) :: t :: (t + d2 + c • ez) :: RT) 1
    rw [eq3] at this; exact this
  have e3 := (Equiv.of_delta step2).symm
  have e4 : Equiv ((t + η • ez) :: (t + d2 + c • ez) :: (RT ++ [t + d1 + a • ez]))
      ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) := by
    have := Equiv.rotate ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT) 1
    rw [eq1] at this; exact Equiv.symm this
  exact e1.trans (e2.trans (e3.trans e4))


theorem rot_form (L : List Pt) (t : Pt) (ht : t ∈ L) (hlen : 3 ≤ L.length) :
    ∃ k p n R, L.rotate k = p :: t :: n :: R := by
  obtain ⟨X, Y, rfl⟩ := List.append_of_mem ht
  have h1 : (X ++ t :: Y).rotate X.length = t :: (Y ++ X) := by
    rw [List.rotate_eq_drop_append_take (by simp)]
    simp
  have hW : Y ++ X ≠ [] := by
    intro h
    have := congrArg List.length h
    simp only [List.length_append, List.length_cons, List.length_nil] at this hlen
    omega
  obtain ⟨W1, q, hWq⟩ : ∃ W1 q, Y ++ X = W1 ++ [q] :=
    ⟨(Y ++ X).dropLast, (Y ++ X).getLast hW, (List.dropLast_append_getLast hW).symm⟩
  have hW1 : W1 ≠ [] := by
    intro h
    subst h
    have := congrArg List.length hWq
    simp only [List.length_append, List.length_cons, List.length_nil, zero_add] at this hlen
    omega
  obtain ⟨n, R, hnR⟩ : ∃ n R, W1 = n :: R := by
    cases W1 with
    | nil => exact absurd rfl hW1
    | cons n R => exact ⟨n, R, rfl⟩
  refine ⟨X.length + (W1.length + 1), q, n, R, ?_⟩
  rw [← List.rotate_rotate, h1, hWq, hnR]
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

theorem uv_of_ustep {a b : Pt} (h : UStep a b) : UV (b - a) ∧ UV (a - b) := by
  obtain ⟨k, s, hs, hb⟩ := h
  have hba : b - a = s • e3 k := by rw [hb]; abel
  have hab : a - b = (-s) • e3 k := by rw [hb]; module
  have uv : ∀ (k : Fin 3) (s : ℚ), (s = 1 ∨ s = -1) → UV (s • e3 k) := by
    intro k s hs
    rcases hs with rfl | rfl <;> fin_cases k <;> simp [UV, e3] <;> decide
  refine ⟨?_, ?_⟩
  · rw [hba]; exact uv k s hs
  · rw [hab]; exact uv k (-s) (by rcases hs with rfl | rfl <;> simp)

theorem rev_form (a b c : Pt) (R : List Pt) :
    (a :: b :: c :: R).reverse.rotate R.length = c :: b :: a :: R.reverse := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp


theorem ez_ne_neg : ez ≠ -ez := by
  intro h
  have h2 := congrFun h 2
  have a1 : ez 2 = 1 := by simp [ez]
  have a2 : (-ez) 2 = -1 := by simp [ez]
  rw [a1, a2] at h2
  norm_num at h2

theorem geoAny {t P N : Pt} {RT : List Pt} {d1 d2 : Pt} {a c η : ℚ}
    (hd1 : UV d1) (hd2 : UV d2) (hne : d1 ≠ d2)
    (ha : 0 ≤ a) (ha' : a < 1/2) (hc : 0 ≤ c) (hc' : c < 1/2) (hη : 0 < η) (hη' : η < 1/2)
    (hP : P = t + d1 + a • ez) (hN : N = t + d2 + c • ez)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 → Simple (P :: (t + r • ez) :: N :: RT))
    (hnot : ∀ q ∈ P :: N :: RT, ∀ r : ℚ, 0 ≤ r → r < 1/2 → q ≠ t + r • ez) :
    Equiv (P :: t :: N :: RT) (P :: (t + η • ez) :: N :: RT) := by
  subst hP hN
  by_cases hc2 : d2 ≠ ez ∧ d1 ≠ -ez
  · exact geoA hd1 hd2 hne hc2.1 hc2.2 ha ha' hc hc' hη hη' hS hnot
  · have H1' : d1 ≠ ez ∧ d2 ≠ -ez := by
      by_cases h2 : d2 = ez
      · refine ⟨fun h1 => hne (h1.trans h2.symm), ?_⟩
        intro h
        rw [h2] at h
        exact ez_ne_neg h
      · have h1 : d1 = -ez := by
          by_contra h1
          exact hc2 ⟨h2, h1⟩
        refine ⟨?_, ?_⟩
        · intro h
          rw [h1] at h
          exact ez_ne_neg h.symm
        · intro h
          exact hne (h1.trans h.symm)
    have hS' : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
        Simple ((t + d2 + c • ez) :: (t + r • ez) :: (t + d1 + a • ez) :: RT.reverse) := by
      intro r hr0 hr1
      have hs := simple_rotate (Simple.reverse (hS r hr0 hr1)) RT.length
      rw [rev_form] at hs
      exact hs
    have hnot' : ∀ q ∈ (t + d2 + c • ez) :: (t + d1 + a • ez) :: RT.reverse,
        ∀ r : ℚ, 0 ≤ r → r < 1/2 → q ≠ t + r • ez := by
      intro q hq r hr0 hr1
      apply hnot q _ r hr0 hr1
      simp only [List.mem_cons, List.mem_reverse] at hq ⊢
      tauto
    have hA := geoA hd2 hd1 hne.symm H1'.1 H1'.2 hc hc' ha ha' hη hη' hS' hnot'
    have e1 := Equiv.reverse ((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT)
    have e2 : Equiv (((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT).reverse)
        ((t + d2 + c • ez) :: t :: (t + d1 + a • ez) :: RT.reverse) := by
      have := Equiv.rotate (((t + d1 + a • ez) :: t :: (t + d2 + c • ez) :: RT).reverse) RT.length
      rw [rev_form] at this
      exact this
    have e4 : Equiv ((t + d2 + c • ez) :: (t + η • ez) :: (t + d1 + a • ez) :: RT.reverse)
        (((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT).reverse) := by
      have := Equiv.rotate (((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT).reverse) RT.length
      rw [rev_form] at this
      exact Equiv.symm this
    have e5 := Equiv.symm (Equiv.reverse ((t + d1 + a • ez) :: (t + η • ez) :: (t + d2 + c • ez) :: RT))
    exact e1.trans (e2.trans (hA.trans (e4.trans e5)))

theorem valid_update {f : Pt → ℚ} {t : Pt} {s : ℚ} (hf : ∀ v, 0 ≤ f v ∧ f v < 1/2)
    (hs0 : 0 ≤ s) (hs1 : s < 1/2) : ∀ v, 0 ≤ Function.update f t s v ∧ Function.update f t s v < 1/2 := by
  intro v
  by_cases hv : v = t
  · rw [hv, Function.update_self]; exact ⟨hs0, hs1⟩
  · rw [Function.update_of_ne hv]; exact hf v

theorem stage (L : List Pt) (hL : LatPoly L) (t : Pt) (ht : t ∈ L) (δ : Pt → ℚ)
    (hδ : ∀ v, 0 ≤ δ v ∧ δ v < 1/2) (h0 : δ t = 0) (η : ℚ) (hη : 0 ≤ η) (hη' : η < 1/2)
    (hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 → Simple (L.map (lift (Function.update δ t r)))) :
    Equiv (L.map (lift δ)) (L.map (lift (Function.update δ t η))) := by
  rcases hη.eq_or_lt with rfl | hηpos
  · have hu : Function.update δ t 0 = δ := (Function.update_eq_self_iff).2 h0.symm
    rw [hu]
    exact Equiv.refl _
  · obtain ⟨k, p, n, R, hk⟩ := rot_form L t ht (by have := hL.1; omega)
    have hnd : (p :: t :: n :: R).Nodup := by
      rw [← hk]; exact List.nodup_rotate.2 hL.2.1
    have hmemL : ∀ v ∈ p :: t :: n :: R, v ∈ L := by
      intro v hv
      rw [← List.mem_rotate (n := k), hk]
      exact hv
    have hpt : p ≠ t := fun h => by simp [h] at hnd
    have hpn : p ≠ n := fun h => by simp [h] at hnd
    have hnt : n ≠ t := fun h => by simp [h] at hnd
    have htR : t ∉ R := fun h => by simp [h] at hnd
    have hRt : ∀ u ∈ R, u ≠ t := fun u hu h => htR (h ▸ hu)
    have hdv : ∀ v ∈ L, IsLat v := hL.2.2.1
    have hpt_e : (p, t) ∈ edges (p :: t :: n :: R) := by
      rw [edges_cons_cons]; simp
    have hnt_e : (t, n) ∈ edges (p :: t :: n :: R) := by
      rw [edges_cons_cons]; simp [chain]
    have hpt_L : (p, t) ∈ edges L := by
      have : (p, t) ∈ edges (L.rotate k) := by rw [hk]; exact hpt_e
      exact (mem_edges_rotate_iter k).1 this
    have hnt_L : (t, n) ∈ edges L := by
      have : (t, n) ∈ edges (L.rotate k) := by rw [hk]; exact hnt_e
      exact (mem_edges_rotate_iter k).1 this
    have hu1 := hL.2.2.2 _ hpt_L
    have hu2 := hL.2.2.2 _ hnt_L
    have hdp : UV (p - t) := (uv_of_ustep hu1).2
    have hdn : UV (n - t) := (uv_of_ustep hu2).1
    have hdpn : p - t ≠ n - t := fun h => hpn (sub_left_inj.1 h)
    have hlift_t : lift δ t = t := by rw [lift_eq, h0]; simp
    have hlift_tη : lift (Function.update δ t η) t = t + η • ez := by
      rw [lift_eq, Function.update_self]
    have hR' : ∀ r : ℚ, R.map (lift (Function.update δ t r)) = R.map (lift δ) := by
      intro r
      apply List.map_congr_left
      intro u hu
      rw [lift_eq, lift_eq, Function.update_of_ne (hRt u hu)]
    have hnot : ∀ q ∈ lift δ p :: lift δ n :: R.map (lift δ), ∀ r : ℚ, 0 ≤ r → r < 1/2 →
        q ≠ t + r • ez := by
      intro q hq r hr0 hr1 hqt
      have key : ∀ v ∈ L, v ≠ t → lift δ v ≠ t + r • ez := by
        intro v hv hvt h
        rw [lift_eq] at h
        exact hvt (lift_inj (hdv v hv) (hdv t ht) (hδ v).1 (hδ v).2 hr0 hr1 h)
      simp only [List.mem_cons, List.mem_map] at hq
      rcases hq with rfl | rfl | ⟨u, hu, rfl⟩
      · exact key p (hmemL p (by simp)) hpt hqt
      · exact key n (hmemL n (by simp)) hnt hqt
      · exact key u (hmemL u (by simp [hu])) (hRt u hu) hqt
    have hSp : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
        Simple (lift δ p :: (t + r • ez) :: lift δ n :: R.map (lift δ)) := by
      intro r hr0 hr1
      have hs := simple_rotate (hS r hr0 hr1) k
      rw [← List.map_rotate, hk] at hs
      simp only [List.map_cons] at hs
      have e_p : lift (Function.update δ t r) p = lift δ p := by
        rw [lift_eq, lift_eq, Function.update_of_ne hpt]
      have e_n : lift (Function.update δ t r) n = lift δ n := by
        rw [lift_eq, lift_eq, Function.update_of_ne hnt]
      have e_t : lift (Function.update δ t r) t = t + r • ez := by
        rw [lift_eq, Function.update_self]
      rw [e_p, e_t, e_n, hR' r] at hs
      exact hs
    have hgeo := geoAny (t := t) (P := lift δ p) (N := lift δ n) (RT := R.map (lift δ))
      (d1 := p - t) (d2 := n - t) (a := δ p) (c := δ n) (η := η) hdp hdn hdpn
      (hδ p).1 (hδ p).2 (hδ n).1 (hδ n).2 hηpos hη'
      (by rw [lift_eq]; abel) (by rw [lift_eq]; abel) hSp hnot
    have hX : (L.map (lift δ)).rotate k = lift δ p :: t :: lift δ n :: R.map (lift δ) := by
      rw [← List.map_rotate, hk]
      simp only [List.map_cons, hlift_t]
    have hY : (L.map (lift (Function.update δ t η))).rotate k
        = lift δ p :: (t + η • ez) :: lift δ n :: R.map (lift δ) := by
      rw [← List.map_rotate, hk]
      have e_p : lift (Function.update δ t η) p = lift δ p := by
        rw [lift_eq, lift_eq, Function.update_of_ne hpt]
      have e_n : lift (Function.update δ t η) n = lift δ n := by
        rw [lift_eq, lift_eq, Function.update_of_ne hnt]
      simp only [List.map_cons, hlift_tη, e_p, e_n, hR' η]
    have h1 := Equiv.rotate (L.map (lift δ)) k
    rw [hX] at h1
    have h2 := Equiv.rotate (L.map (lift (Function.update δ t η))) k
    rw [hY] at h2
    exact h1.trans (hgeo.trans h2.symm)

theorem claim (L : List Pt) (hL : LatPoly L) (h : TiltSimpleStmt) (T : List Pt) :
    ∀ δ : Pt → ℚ, (∀ v, 0 ≤ δ v ∧ δ v < 1/2) → (∀ v, v ∉ T → δ v = 0) →
      Equiv (L.map (lift δ)) L := by
  induction T with
  | nil =>
    intro δ hδ hsupp
    have hid : L.map (lift δ) = L.map id := by
      apply List.map_congr_left
      intro v _
      rw [lift_eq, hsupp v (by simp), zero_smul, add_zero]
      rfl
    rw [hid, List.map_id]
    exact Equiv.refl L
  | cons t T ih =>
    intro δ hδ hsupp
    have hδ0 := valid_update (t := t) hδ (le_refl (0 : ℚ)) (by norm_num : (0 : ℚ) < 1/2)
    have hsupp' : ∀ v, v ∉ T → Function.update δ t 0 v = 0 := by
      intro v hv
      by_cases hvt : v = t
      · rw [hvt, Function.update_self]
      · rw [Function.update_of_ne hvt]
        exact hsupp v (by simp [hvt, hv])
    have IH := ih (Function.update δ t 0) hδ0 hsupp'
    have st : Equiv (L.map (lift δ)) (L.map (lift (Function.update δ t 0))) := by
      by_cases htL : t ∈ L
      · have hup : Function.update (Function.update δ t 0) t (δ t) = δ := by
          rw [Function.update_idem, Function.update_eq_self]
        have hS : ∀ r : ℚ, 0 ≤ r → r < 1/2 →
            Simple (L.map (lift (Function.update (Function.update δ t 0) t r))) := by
          intro r hr0 hr1
          rw [Function.update_idem]
          exact h L (Function.update δ t r) hL (valid_update hδ hr0 hr1)
        have := stage L hL t htL (Function.update δ t 0) hδ0 (Function.update_self _ _ _)
          (δ t) (hδ t).1 (hδ t).2 hS
        rw [hup] at this
        exact this.symm
      · have hm : L.map (lift δ) = L.map (lift (Function.update δ t 0)) := by
          apply List.map_congr_left
          intro v hv
          have hne : v ≠ t := fun e => htL (e ▸ hv)
          rw [lift_eq, lift_eq, Function.update_of_ne hne]
        rw [hm]
        exact Equiv.refl _
    exact st.trans IH

theorem tiltEquiv (h : TiltSimpleStmt) : TiltEquivStmt := by
  intro L δ hL hδ
  classical
  have hv0 : ∀ v, 0 ≤ (if v ∈ L then δ v else 0) ∧ (if v ∈ L then δ v else 0) < 1/2 := by
    intro v
    by_cases hv : v ∈ L
    · rw [if_pos hv]; exact hδ v
    · rw [if_neg hv]; norm_num
  have e0 := claim L hL h L (fun v => if v ∈ L then δ v else 0) hv0
    (fun v hv => by simp [hv])
  have e1 : L.map (lift δ) = L.map (lift (fun v => if v ∈ L then δ v else 0)) := by
    apply List.map_congr_left
    intro v hv
    rw [lift_eq, lift_eq, if_pos hv]
  rw [e1]
  exact e0.symm

end Lean42.LemmaM
