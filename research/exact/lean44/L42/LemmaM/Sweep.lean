import L42.LemmaM.Defs
import Lean42.Delta
import Lean42.Chain

namespace Lean42.LemmaM
open Lean42 Lean42.Spec

theorem hz_lin (a b : Pt) (t : ℚ) : hz (a + t • (b - a)) = hz a + t * (hz b - hz a) := by
  simp [hz]

theorem hz_seg_le {a b x : Pt} {H : ℚ} (ha : hz a ≤ H) (hb : hz b ≤ H) (hx : x ∈ seg a b) :
    hz x ≤ H := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 hx
  rw [hz_lin]; nlinarith

theorem hz_seg_ge {a b x : Pt} {H : ℚ} (ha : H ≤ hz a) (hb : H ≤ hz b) (hx : x ∈ seg a b) :
    H ≤ hz x := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 hx
  rw [hz_lin]; nlinarith

theorem hz_seg_lt {a b x : Pt} {H : ℚ} (ha : hz a < H) (hb : hz b < H) (hx : x ∈ seg a b) :
    hz x < H :=
  lt_of_le_of_lt (hz_seg_le (le_max_left _ _) (le_max_right _ _) hx) (max_lt ha hb)

theorem pset_le {L : List Pt} {H : ℚ} (hL : ∀ p ∈ L, hz p ≤ H) {x : Pt} (hx : x ∈ pset L) :
    hz x ≤ H := by
  obtain ⟨e, he, hxe⟩ := hx
  exact hz_seg_le (hL _ (mem_edges_fst he)) (hL _ (mem_edges_snd he)) hxe

theorem level_pt {p q x : Pt} {H : ℚ} (hp : hz p ≤ H) (hq : hz q ≤ H)
    (hpq : hz p < H ∨ hz q < H) (hx : x ∈ seg p q) (hxH : hz x = H) : x = p ∨ x = q := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 hx
  rw [hz_lin] at hxH
  rcases hpq with h | h
  · right
    have : t = 1 := by
      by_contra ht
      have ht' : t < 1 := lt_of_le_of_ne h1 ht
      nlinarith [mul_pos (sub_pos.2 ht') (sub_pos.2 h), mul_nonneg h0 (sub_nonneg.2 hp)]
    subst this; simp
  · left
    have : t = 0 := by
      by_contra ht
      have ht' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
      nlinarith [mul_pos ht' (sub_pos.2 h), mul_nonneg (sub_nonneg.2 h1) (sub_nonneg.2 hp)]
    subst this; simp

theorem seg_level_eq {p q x : Pt} {H : ℚ} (hp : hz p = H) (hq : hz q < H) (hx : x ∈ seg p q)
    (hxH : hz x = H) : x = p := by
  rcases level_pt (le_of_eq hp) (le_of_lt hq) (Or.inr hq) hx hxH with h | h
  · exact h
  · exfalso; rw [h] at hxH; linarith

theorem tri_hz_ge {a b c y : Pt} {H : ℚ} (ha : H ≤ hz a) (hb : H ≤ hz b) (hc : H ≤ hz c)
    (hy : y ∈ tri a b c) : H ≤ hz y := by
  obtain ⟨u, v, h0, h1, h2, rfl⟩ := mem_tri.1 hy
  simp only [hz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at ha hb hc ⊢
  nlinarith

/-- a point of a triangle at its lowest level is the lowest vertex, when the other vertices are higher -/
theorem tri_level {a b c y : Pt} (hb : hz a < hz b) (hc : hz a < hz c)
    (hy : y ∈ tri a b c) (hyH : hz y = hz a) : y = a := by
  obtain ⟨u, v, h0, h1, h2, rfl⟩ := mem_tri.1 hy
  simp only [hz, Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hb hc hyH
  have hu : u = 0 := by nlinarith
  have hv : v = 0 := by nlinarith
  subst hu; subst hv; simp

theorem hz_comb (a b c : Pt) (α β : ℚ) :
    hz (a + α • (b - a) + β • (c - a)) = hz a + α * (hz b - hz a) + β * (hz c - hz a) := by
  simp [hz]

theorem pairOK_symm {e e' : Pt × Pt} (h : PairOK e e') : PairOK e' e := by
  intro x hx hx'
  obtain ⟨h1, h2⟩ := h x hx' hx
  exact ⟨h2, h1⟩

theorem seg_mono_r {u v x : Pt} (hx : x ∈ seg u v) {y : Pt} (hy : y ∈ seg u x) : y ∈ seg u v := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  obtain ⟨l, hl0, hl1, rfl⟩ := mem_seg.1 hy
  apply mem_seg.2
  refine ⟨l * s, mul_nonneg hl0 hs0, by nlinarith, ?_⟩
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem right_in_seg_eq {u v x : Pt} (huv : u ≠ v) (hx : x ∈ seg u v) (hy : v ∈ seg u x) :
    x = v := by
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx
  obtain ⟨l, hl0, hl1, hvl⟩ := mem_seg.1 hy
  rw [hxs] at hvl
  have hne : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have key : (1 - l * s) • (v - u) = 0 := by
    ext i
    have := congrFun hvl i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination this
  rcases smul_eq_zero.1 key with h | h
  · have hls : l * s = 1 := by linarith
    have hs : s = 1 := by nlinarith [mul_nonneg hs0 (sub_nonneg.2 hl1)]
    simp [hxs, hs]
  · exact absurd h hne

theorem left_in_seg_eq {u v x : Pt} (huv : u ≠ v) (hx : x ∈ seg u v) (hy : u ∈ seg x v) :
    x = u := by
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx
  obtain ⟨l, hl0, hl1, hul⟩ := mem_seg.1 hy
  rw [hxs] at hul
  have hne : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have key : (s + l * (1 - s)) • (v - u) = 0 := by
    ext i
    have := congrFun hul i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at this ⊢
    linear_combination -this
  rcases smul_eq_zero.1 key with h | h
  · have hs : s = 0 := by nlinarith [mul_nonneg hl0 (sub_nonneg.2 hs1)]
    rw [hxs, hs]; simp
  · exact absurd h hne

/-- a point of the segment from `u` to `v` whose height is that of `u` and `v` (equal heights) -/
theorem tri_seg_of_level {u v t y : Pt} {H : ℚ} (hu : hz u = H) (hv : hz v = H) (ht : H < hz t)
    (hy : y ∈ tri u v t) (hyH : hz y = H) : y ∈ seg u v := by
  obtain ⟨α, β, h0, h1, h2, rfl⟩ := mem_tri.1 hy
  rw [hz_comb, hu, hv] at hyH
  have hβ : β = 0 := by
    by_contra hb
    have hbp : 0 < β := lt_of_le_of_ne h1 (Ne.symm hb)
    nlinarith [mul_pos hbp (sub_pos.2 ht)]
  subst hβ
  apply mem_seg.2
  refine ⟨α, h0, by linarith, ?_⟩
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, zero_smul, Pi.zero_apply, add_zero]

theorem tri_sub_seg {u v x : Pt} (hx : x ∈ seg u v) : tri u v x ⊆ seg u v := by
  intro y hy
  obtain ⟨α, β, h0, h1, h2, rfl⟩ := mem_tri.1 hy
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx
  apply mem_seg.2
  refine ⟨α + β * s, by positivity, by nlinarith, ?_⟩
  rw [hxs]
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem chain_R_aux (u : Pt) : ∀ (R : List Pt), R ≠ [] → ∀ e ∈ chain (R ++ [u]), e.1 ∈ R ∨ e.2 ∈ R := by
  intro R
  induction R with
  | nil => intro h; exact absurd rfl h
  | cons r R' ih =>
    intro _ e he
    cases R' with
    | nil =>
      simp [chain] at he
      subst he; simp
    | cons r2 R'' =>
      have hc : chain (r :: r2 :: R'' ++ [u]) = (r, r2) :: chain (r2 :: R'' ++ [u]) := rfl
      rw [hc] at he
      rcases List.mem_cons.1 he with h | he'
      · subst h; simp
      · rcases ih (by simp) e he' with h | h
        · left; exact List.mem_cons_of_mem _ h
        · right; exact List.mem_cons_of_mem _ h

theorem chain_R_v (u v : Pt) (R : List Pt) (hR : R ≠ []) :
    ∀ e ∈ chain (v :: (R ++ [u])), e.1 ∈ R ∨ e.2 ∈ R := by
  cases R with
  | nil => exact absurd rfl hR
  | cons r R' =>
    intro e he
    have hc : chain (v :: (r :: R' ++ [u])) = (v, r) :: chain (r :: R' ++ [u]) := rfl
    rw [hc] at he
    rcases List.mem_cons.1 he with h | he'
    · subst h; simp
    · rcases chain_R_aux u (r :: R') (by simp) e he' with h | h
      · left; exact h
      · right; exact h

theorem pairOK_top {u v : Pt} {R : List Pt} {H : ℚ} (hR : R ≠ []) (hu : hz u = H) (hv : hz v = H)
    (hRl : ∀ r ∈ R, hz r < H) {e : Pt × Pt} (he : e ∈ chain (v :: (R ++ [u]))) :
    PairOK (u, v) e := by
  have hall : ∀ p ∈ v :: (R ++ [u]), hz p ≤ H := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hv.le
    rcases List.mem_append.1 hp with hp | hp
    · exact (hRl p hp).le
    · rw [List.mem_singleton.1 hp]; exact hu.le
  have hlev : ∀ p ∈ v :: (R ++ [u]), hz p = H → p = u ∨ p = v := by
    intro p hp hpH
    rcases List.mem_cons.1 hp with rfl | hp
    · exact Or.inr rfl
    rcases List.mem_append.1 hp with hp | hp
    · exact absurd hpH (ne_of_lt (hRl p hp))
    · rw [List.mem_singleton.1 hp]; exact Or.inl rfl
  have hmem := chain_mem _ he
  have hpq : hz e.1 < H ∨ hz e.2 < H := by
    rcases chain_R_v u v R hR e he with h | h
    · exact Or.inl (hRl _ h)
    · exact Or.inr (hRl _ h)
  intro x hx1 hx2
  have hx1' : x ∈ seg u v := hx1
  have hxH : hz x = H := le_antisymm (hz_seg_le hu.le hv.le hx1') (hz_seg_ge hu.ge hv.ge hx1')
  have hl := level_pt (hall _ hmem.1) (hall _ hmem.2) hpq hx2 hxH
  rcases hl with h | h
  · have hh := hlev e.1 hmem.1 (by rw [← h]; exact hxH)
    refine ⟨?_, Or.inl h⟩
    rcases hh with h' | h'
    · left; exact h.trans h'
    · right; exact h.trans h'
  · have hh := hlev e.2 hmem.2 (by rw [← h]; exact hxH)
    refine ⟨?_, Or.inr h⟩
    rcases hh with h' | h'
    · left; exact h.trans h'
    · right; exact h.trans h'

theorem seg_mono_l {u v x : Pt} (hx : x ∈ seg u v) {y : Pt} (hy : y ∈ seg x v) : y ∈ seg u v := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  obtain ⟨m, hm0, hm1, rfl⟩ := mem_seg.1 hy
  apply mem_seg.2
  refine ⟨s + m * (1 - s), by nlinarith, by nlinarith, ?_⟩
  ext i; simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring

theorem seg_meet_eq {u v x y : Pt} (huv : u ≠ v) (hxu : x ≠ u) (hx : x ∈ seg u v)
    (hy1 : y ∈ seg u x) (hy2 : y ∈ seg x v) : y = x := by
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx
  obtain ⟨l, hl0, hl1, hyl⟩ := mem_seg.1 hy1
  obtain ⟨m, hm0, hm1, hym⟩ := mem_seg.1 hy2
  have hne : v - u ≠ 0 := sub_ne_zero.2 (Ne.symm huv)
  have hspos : 0 < s := by
    rcases eq_or_lt_of_le hs0 with h | h
    · exfalso; apply hxu; rw [hxs, ← h]; simp
    · exact h
  have key : (l * s - s - m * (1 - s)) • (v - u) = 0 := by
    ext i
    have h1 := congrFun hyl i
    have h2 := congrFun hym i
    rw [hxs] at h1 h2
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at h1 h2 ⊢
    linear_combination h2 - h1
  rcases smul_eq_zero.1 key with h | h
  · have hls : l * s = s + m * (1 - s) := by linarith
    have hms : m * (1 - s) = 0 := by nlinarith [mul_nonneg hm0 (sub_nonneg.2 hs1), mul_nonneg (sub_nonneg.2 hl1) hs0]
    have hl : l = 1 := by
      have : (l - 1) * s = 0 := by nlinarith
      rcases mul_eq_zero.1 this with h' | h'
      · linarith
      · linarith
    rw [hyl, hl, hxs]; simp
  · exact absurd h hne

theorem nodup_helper {u v : Pt} {R : List Pt} (hnd : (u :: v :: R).Nodup) :
    u ≠ v ∧ u ∉ R ∧ v ∉ R ∧ R.Nodup := by
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
  exact ⟨hnd.1.1, hnd.1.2, hnd.2.1, hnd.2.2⟩

theorem bisect {u v x : Pt} {R : List Pt} (hS : Simple (u :: v :: R)) (hx : x ∈ seg u v)
    (hxu : x ≠ u) (hxv : x ≠ v) :
    Simple (u :: x :: v :: R) ∧ DeltaMove (u :: v :: R) (u :: x :: v :: R) := by
  have hSimp := hS
  obtain ⟨h3, hnd, hp⟩ := hS
  obtain ⟨huv, huR, hvR, hRnd⟩ := nodup_helper hnd
  have hR : R ≠ [] := by
    rintro rfl; simp at h3
  have hT : ∀ e ∈ chain (v :: (R ++ [u])), e ∈ edges (u :: v :: R) := by
    intro e he; rw [edges_cons_cons]; exact List.mem_cons_of_mem _ he
  have hTne : ∀ e ∈ chain (v :: (R ++ [u])), e ≠ (u, v) := by
    intro e he heq
    subst heq
    rcases chain_R_v u v R hR _ he with h | h
    · exact huR h
    · exact hvR h
  have hPT : ∀ e ∈ chain (v :: (R ++ [u])), PairOK (u, v) e := by
    intro e he
    exact hp (u, v) (by rw [edges_cons_cons]; simp) e (hT e he) (fun h => hTne e he h.symm)
  have hE : edges (u :: x :: v :: R) = (u, x) :: (x, v) :: chain (v :: (R ++ [u])) := by
    rw [edges_cons_cons]; rfl
  have hxR : x ∉ R := by
    intro hxR
    have hmem : x ∈ (edges (u :: v :: R)).map Prod.fst := by
      rw [edges_fst]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hxR)
    obtain ⟨e, he, he1⟩ := List.mem_map.1 hmem
    rw [edges_cons_cons] at he
    rcases List.mem_cons.1 he with heq | he'
    · subst heq
      have hxu' : x = u := he1.symm
      subst hxu'
      exact huR hxR
    · have hxe : x ∈ seg e.1 e.2 := by rw [he1]; exact left_mem_seg _ _
      obtain ⟨h1, _⟩ := hPT e he' x hx hxe
      rcases h1 with h | h
      · exact hxu h
      · exact hxv h
  have hxnd : (u :: x :: v :: R).Nodup := by
    refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨hvR, hRnd⟩⟩⟩
    · simp only [List.mem_cons, not_or]; exact ⟨fun h => hxu h.symm, huv, huR⟩
    · simp only [List.mem_cons, not_or]; exact ⟨hxv, hxR⟩
  have hlen : 3 ≤ (u :: x :: v :: R).length := by
    have := List.length_pos_of_ne_nil hR
    simp only [List.length_cons]; omega
  have P2 : PairOK (u, x) (x, v) := fun y hy1 hy2 => by
    have h := seg_meet_eq huv hxu hx hy1 hy2
    exact ⟨Or.inr h, Or.inl h⟩
  have key1 : ∀ e ∈ chain (v :: (R ++ [u])), PairOK (u, x) e := by
    intro e he y hy1 hy2
    have hy1' : y ∈ seg u v := seg_mono_r hx hy1
    obtain ⟨h1, h2⟩ := hPT e he y hy1' hy2
    refine ⟨Or.inl ?_, h2⟩
    rcases h1 with h | h
    · exact h
    · exfalso
      have h' : y = v := h
      have hv' : v ∈ seg u x := by rw [← h']; exact hy1
      exact hxv (right_in_seg_eq huv hx hv')
  have key2 : ∀ e ∈ chain (v :: (R ++ [u])), PairOK (x, v) e := by
    intro e he y hy1 hy2
    have hy1' : y ∈ seg u v := seg_mono_l hx hy1
    obtain ⟨h1, h2⟩ := hPT e he y hy1' hy2
    refine ⟨Or.inr ?_, h2⟩
    rcases h1 with h | h
    · exfalso
      have h' : y = u := h
      have hu' : u ∈ seg x v := by rw [← h']; exact hy1
      exact hxu (left_in_seg_eq huv hx hu')
    · have h' : y = v := h
      exact h'
  have hS2 : Simple (u :: x :: v :: R) := by
    refine ⟨hlen, hxnd, ?_⟩
    intro e he e' he' hne
    rw [hE] at he he'
    simp only [List.mem_cons] at he he'
    rcases he with rfl | rfl | he <;> rcases he' with rfl | rfl | he'
    · exact absurd rfl hne
    · exact P2
    · exact key1 _ he'
    · exact pairOK_symm P2
    · exact absurd rfl hne
    · exact key2 _ he'
    · exact pairOK_symm (key1 _ he)
    · exact pairOK_symm (key2 _ he)
    · exact hp _ (hT _ he) _ (hT _ he') hne
  refine ⟨hS2, deltaMove_mk hSimp hS2 ?_⟩
  intro y hy _
  exact tri_sub_seg hx hy

theorem cap {u t v : Pt} {R : List Pt} (hS : Simple (u :: t :: v :: R)) (hR : R ≠ [])
    (hH : hz u = hz v) (ht : hz u < hz t) (hRl : ∀ r ∈ R, hz r < hz u) :
    Simple (u :: v :: R) ∧ DeltaMove (u :: v :: R) (u :: t :: v :: R) := by
  have hSimp := hS
  obtain ⟨h3, hnd, hp⟩ := hS
  have hnd2 : (u :: v :: R).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    tauto
  obtain ⟨huv, huR, hvR, hRnd⟩ := nodup_helper hnd2
  have hT : ∀ e ∈ chain (v :: (R ++ [u])), e ∈ edges (u :: t :: v :: R) := by
    intro e he
    have hE : edges (u :: t :: v :: R) = (u, t) :: (t, v) :: chain (v :: (R ++ [u])) := by
      rw [edges_cons_cons]; rfl
    rw [hE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  have hlen : 3 ≤ (u :: v :: R).length := by
    have := List.length_pos_of_ne_nil hR
    simp only [List.length_cons]; omega
  have hle : ∀ p ∈ u :: v :: R, hz p ≤ hz u := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact le_rfl
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hH.ge
    · exact (hRl p hp).le
  have hSU : Simple (u :: v :: R) := by
    refine ⟨hlen, hnd2, ?_⟩
    intro e he e' he' hne
    rw [edges_cons_cons] at he he'
    simp only [List.mem_cons] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · exact absurd rfl hne
    · exact pairOK_top hR rfl hH.symm hRl he'
    · exact pairOK_symm (pairOK_top hR rfl hH.symm hRl he)
    · exact hp _ (hT _ he) _ (hT _ he') hne
  refine ⟨hSU, deltaMove_mk hSU hSimp ?_⟩
  intro y hy1 hy2
  have hy := le_antisymm (pset_le hle hy2) (tri_hz_ge le_rfl hH.le ht.le hy1)
  exact tri_seg_of_level rfl hH.symm ht hy1 hy

theorem seg_low_eq {p q x : Pt} {H : ℚ} (hp : hz p = H) (hq : H < hz q) (hx : x ∈ seg p q)
    (hxH : hz x = H) : x = p := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 hx
  rw [hz_lin, hp] at hxH
  have ht : t = 0 := by
    by_contra ht
    have ht' : 0 < t := lt_of_le_of_ne h0 (Ne.symm ht)
    nlinarith [mul_pos ht' (sub_pos.2 hq)]
  subst ht; simp

/-- crossing: the edge from `b` to `b'` cannot cross the triangle `a' b a` except at `b` -/
theorem crossing_contra {a' a b b' : Pt} {q s : ℚ} (hs : 0 < s) (hq : 0 ≤ q)
    (hid : s • (b' - a') = q • (a - b)) (hPO : PairOK (a', a) (b, b')) (hne : a' ≠ b')
    (hne2 : a' ≠ a) : False := by
  have hsq : 0 < s + q := by linarith
  have hτ0 : 0 ≤ q / (s + q) := div_nonneg hq hsq.le
  have hτ1 : q / (s + q) ≤ 1 := by rw [div_le_one hsq]; linarith
  have hσ0 : 0 ≤ s / (s + q) := div_nonneg hs.le hsq.le
  have hσ1 : s / (s + q) ≤ 1 := by rw [div_le_one hsq]; linarith
  have hz1 : a' + (q / (s + q)) • (a - a') ∈ seg a' a :=
    mem_seg.2 ⟨q / (s + q), hτ0, hτ1, rfl⟩
  have hz2 : a' + (q / (s + q)) • (a - a') ∈ seg b b' := by
    apply mem_seg.2
    refine ⟨s / (s + q), hσ0, hσ1, ?_⟩
    have hsq' : s + q ≠ 0 := hsq.ne'
    ext i
    have hi := congrFun hid i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at hi ⊢
    field_simp
    linear_combination -hi
  obtain ⟨h1, _⟩ := hPO _ hz1 hz2
  rcases h1 with h | h
  · -- z = a'
    have h0 : (q / (s + q)) • (a - a') = 0 := by
      exact add_eq_left.1 h
    rcases smul_eq_zero.1 h0 with h0 | h0
    · have hq0 : q = 0 := by
        rcases div_eq_zero_iff.1 h0 with h' | h'
        · exact h'
        · linarith
      subst hq0
      have hb : s • (b' - a') = 0 := by rw [hid]; simp
      rcases smul_eq_zero.1 hb with hb | hb
      · linarith
      · exact hne (sub_eq_zero.1 hb).symm
    · exact hne2 (sub_eq_zero.1 h0).symm
  · -- z = a
    have h0 : (1 - q / (s + q)) • (a - a') = 0 := by
      have := h
      have e : (1 - q / (s + q)) • (a - a') = a - (a' + (q / (s + q)) • (a - a')) := by
        rw [sub_smul, one_smul]; abel
      rw [e, this, sub_self]
    rcases smul_eq_zero.1 h0 with h0 | h0
    · have : s / (s + q) = 0 := by
        have e2 : s / (s + q) = 1 - q / (s + q) := by
          field_simp; ring
        rw [e2, h0]
      rcases div_eq_zero_iff.1 this with h' | h'
      · linarith
      · linarith
    · exact hne2 (sub_eq_zero.1 h0).symm

theorem tri_edge_ok {a' a b b' y : Pt} {H K : ℚ} (ha' : hz a' = H) (hb' : hz b' = H)
    (hb : hz b = K) (ha : hz a = K) (hHK : H < K) (hne : a' ≠ b') (hne2 : a' ≠ a)
    (hPO : PairOK (a', a) (b, b')) (hy : y ∈ tri a' b a) (hyb : y ∈ seg b b') : y ∈ seg a' b := by
  obtain ⟨p, q, hp0, hq0, hpq, hyeq⟩ := mem_tri.1 hy
  obtain ⟨s, hs0, hs1, hyb'⟩ := mem_seg.1 hyb
  by_cases hs : s = 0
  · have hyb_eq : y = b := by rw [hyb', hs]; simp
    rw [hyb_eq]; exact right_mem_seg _ _
  · exfalso
    have hspos : 0 < s := lt_of_le_of_ne hs0 (Ne.symm hs)
    have hH1 := congrArg hz hyeq
    have hH2 := congrArg hz hyb'
    rw [hz_comb, ha', hb, ha] at hH1
    rw [hz_lin, hb, hb'] at hH2
    have hsum : p + q = 1 - s := by
      have h : (K - H) * (p + q - 1 + s) = 0 := by linear_combination hH2 - hH1
      rcases mul_eq_zero.1 h with h | h
      · linarith
      · linarith
    have hp : p = 1 - s - q := by linarith
    have hid : s • (b' - a') = q • (a - b) := by
      ext i
      have e1 := congrFun hyeq i
      have e2 := congrFun hyb' i
      simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul] at e1 e2 ⊢
      rw [hp] at e1
      linear_combination e1 - e2
    exact crossing_contra hspos hq0 hid hPO hne hne2

theorem seg_meet_bb {a' b b' x : Pt} {H K : ℚ} (ha' : hz a' = H) (hb' : hz b' = H)
    (hb : hz b = K) (hHK : H ≠ K) (hne : a' ≠ b') (hx1 : x ∈ seg a' b) (hx2 : x ∈ seg b b') :
    x = b := by
  obtain ⟨τ, hτ0, hτ1, hx1e⟩ := mem_seg.1 hx1
  obtain ⟨σ, hσ0, hσ1, hx2e⟩ := mem_seg.1 hx2
  have hh1 := congrArg hz hx1e
  have hh2 := congrArg hz hx2e
  rw [hz_lin, ha', hb] at hh1
  rw [hz_lin, hb, hb'] at hh2
  have hsum : σ = 1 - τ := by
    have h : (K - H) * (τ + σ - 1) = 0 := by linear_combination hh2 - hh1
    rcases mul_eq_zero.1 h with h | h
    · exact absurd (show H = K by linarith) hHK
    · linarith
  subst hsum
  have key : (1 - τ) • (b' - a') = 0 := by
    ext i
    have e1 := congrFun hx1e i
    have e2 := congrFun hx2e i
    simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at e1 e2 ⊢
    linear_combination e1 - e2
  rcases smul_eq_zero.1 key with h | h
  · have hτ : τ = 1 := by linarith
    subst hτ
    rw [hx1e]; simp
  · exact absurd (sub_eq_zero.1 h) (Ne.symm hne)


theorem ladderPre {a' a b b' : Pt} {R : List Pt} (hS : Simple (a' :: a :: b :: b' :: R))
    (hR : R ≠ []) (hH : hz a' = hz b') (hlt : hz a' < hz a) (heq : hz a = hz b)
    (hRl : ∀ r ∈ R, hz r < hz a') :
    Simple (a' :: b :: b' :: R) ∧ DeltaMove (a' :: b :: b' :: R) (a' :: a :: b :: b' :: R) := by
  have hSimp := hS
  obtain ⟨h3, hnd, hp⟩ := hS
  have hnd2 : (a' :: b :: b' :: R).Nodup := by
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd ⊢
    tauto
  have hab' : a' ≠ b' := by
    intro h; have := hnd; simp [h] at this
  have hab : a' ≠ b := by
    intro h; have := hnd; simp [h] at this
  have haa : a' ≠ a := by
    intro h; have := hnd; simp [h] at this
  have hQE : edges (a' :: a :: b :: b' :: R)
      = (a', a) :: (a, b) :: (b, b') :: chain (b' :: (R ++ [a'])) := by
    rw [edges_cons_cons]; rfl
  have hPE : edges (a' :: b :: b' :: R) = (a', b) :: (b, b') :: chain (b' :: (R ++ [a'])) := by
    rw [edges_cons_cons]; rfl
  have hTQ : ∀ e ∈ chain (b' :: (R ++ [a'])), e ∈ edges (a' :: a :: b :: b' :: R) := by
    intro e he; rw [hQE]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
  have hmemQ1 : (a', a) ∈ edges (a' :: a :: b :: b' :: R) := by rw [hQE]; simp
  have hmemQ2 : (b, b') ∈ edges (a' :: a :: b :: b' :: R) := by rw [hQE]; simp
  have hallT : ∀ p ∈ b' :: (R ++ [a']), hz p ≤ hz a' := by
    intro p hp
    rcases List.mem_cons.1 hp with rfl | hp
    · exact hH.symm.le
    rcases List.mem_append.1 hp with hp | hp
    · exact (hRl p hp).le
    · rw [List.mem_singleton.1 hp]
  have hlb : hz a' < hz b := hlt.trans_eq heq
  have hPOT : ∀ e ∈ chain (b' :: (R ++ [a'])), PairOK (a', b) e := by
    intro e he x hx1 hx2
    have hmem := chain_mem _ he
    have hpq : hz e.1 < hz a' ∨ hz e.2 < hz a' := by
      rcases chain_R_v a' b' R hR e he with h | h
      · exact Or.inl (hRl _ h)
      · exact Or.inr (hRl _ h)
    have hxH : hz x = hz a' :=
      le_antisymm (hz_seg_le (hallT _ hmem.1) (hallT _ hmem.2) hx2)
        (hz_seg_ge le_rfl hlb.le hx1)
    have hxa : x = a' := seg_low_eq rfl hlb hx1 hxH
    have hl := level_pt (hallT _ hmem.1) (hallT _ hmem.2) hpq hx2 hxH
    exact ⟨Or.inl hxa, hl⟩
  have PO1 : PairOK (a', b) (b, b') := fun x hx1 hx2 => by
    have h := seg_meet_bb (H := hz a') (K := hz b) rfl (hH.symm) rfl hlb.ne hab' hx1 hx2
    exact ⟨Or.inr h, Or.inl h⟩
  have hSP : Simple (a' :: b :: b' :: R) := by
    refine ⟨by simp, hnd2, ?_⟩
    intro e he e' he' hne
    rw [hPE] at he he'
    simp only [List.mem_cons] at he he'
    rcases he with rfl | rfl | he <;> rcases he' with rfl | rfl | he'
    · exact absurd rfl hne
    · exact PO1
    · exact hPOT _ he'
    · exact pairOK_symm PO1
    · exact absurd rfl hne
    · exact hp _ hmemQ2 _ (hTQ _ he') hne
    · exact pairOK_symm (hPOT _ he)
    · exact hp _ (hTQ _ he) _ hmemQ2 hne
    · exact hp _ (hTQ _ he) _ (hTQ _ he') hne
  refine ⟨hSP, deltaMove_mk hSP hSimp ?_⟩
  intro y hy1 hy2
  obtain ⟨e, he, hye⟩ := hy2
  rw [hPE] at he
  simp only [List.mem_cons] at he
  rcases he with rfl | rfl | he
  · exact hye
  · have hPO : PairOK (a', a) (b, b') := hp _ hmemQ1 _ hmemQ2 (by
      intro h; apply hab; exact (Prod.mk.inj h).1)
    exact tri_edge_ok (H := hz a') (K := hz b) rfl hH.symm rfl heq hlb hab' haa hPO hy1 hye
  · have hyH : hz y ≤ hz a' := hz_seg_le (hallT _ (chain_mem _ he).1) (hallT _ (chain_mem _ he).2) hye
    have hyH' : hz a' ≤ hz y := tri_hz_ge le_rfl hlb.le (hlt.le) hy1
    have : hz y = hz a' := le_antisymm hyH hyH'
    rw [tri_level hlb hlt hy1 this]
    exact left_mem_seg _ _

theorem ladder {a' a b b' : Pt} {R : List Pt} (hS : Simple (a' :: a :: b :: b' :: R))
    (hR : R ≠ []) (hH : hz a' = hz b') (hlt : hz a' < hz a) (heq : hz a = hz b)
    (hRl : ∀ r ∈ R, hz r < hz a') :
    Simple (a' :: b' :: R) ∧ Equiv (a' :: a :: b :: b' :: R) (a' :: b' :: R) := by
  obtain ⟨hSP, hD⟩ := ladderPre hS hR hH hlt heq hRl
  obtain ⟨hSB, hD2⟩ := cap hSP hR hH (hlt.trans_eq heq) hRl
  refine ⟨hSB, Equiv.symm ((Equiv.of_delta hD2).trans (Equiv.of_delta hD))⟩



theorem rot_eq_app (W Y : List Pt) : (W ++ Y).rotate W.length = Y ++ W := by
  rw [List.rotate_eq_drop_append_take (by simp)]; simp

theorem simple_rotk {L : List Pt} (h : Simple L) (k : ℕ) : Simple (L.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih =>
    rw [← List.rotate_rotate]
    exact ih.rotate

theorem simple_rot {W Y : List Pt} (h : Simple (W ++ Y)) : Simple (Y ++ W) := by
  rw [← rot_eq_app]; exact simple_rotk h _

theorem equiv_rot (W Y : List Pt) : Equiv (W ++ Y) (Y ++ W) := by
  have := Equiv.rotate (W ++ Y) W.length
  rwa [rot_eq_app] at this


theorem ctxCap {W R' : List Pt} {u t v : Pt} (hS : Simple (W ++ u :: t :: v :: R'))
    (hne : R' ++ W ≠ []) (hH : hz u = hz v) (ht : hz u < hz t) (hRl : ∀ r ∈ R' ++ W, hz r < hz u) :
    Simple (W ++ u :: v :: R') ∧ Equiv (W ++ u :: t :: v :: R') (W ++ u :: v :: R') := by
  have hS' : Simple (u :: t :: v :: (R' ++ W)) := by
    have := simple_rot hS
    simpa using this
  obtain ⟨h1, h2⟩ := cap hS' hne hH ht hRl
  have e1 := equiv_rot W (u :: t :: v :: R')
  have e2 := equiv_rot W (u :: v :: R')
  have hX : (u :: t :: v :: R') ++ W = u :: t :: v :: (R' ++ W) := by simp
  have hY : (u :: v :: R') ++ W = u :: v :: (R' ++ W) := by simp
  rw [hX] at e1
  rw [hY] at e2
  refine ⟨?_, e1.trans ((Equiv.of_delta h2).symm.trans e2.symm)⟩
  apply simple_rot (W := u :: v :: R') (Y := W)
  rw [hY]; exact h1

theorem ctxBisect {W R' : List Pt} {u v x : Pt} (hS : Simple (W ++ u :: v :: R'))
    (hx : x ∈ seg u v) (hxu : x ≠ u) (hxv : x ≠ v) :
    Simple (W ++ u :: x :: v :: R') ∧ Equiv (W ++ u :: v :: R') (W ++ u :: x :: v :: R') := by
  have hS' : Simple (u :: v :: (R' ++ W)) := by
    have := simple_rot hS
    simpa using this
  obtain ⟨h1, h2⟩ := bisect hS' hx hxu hxv
  have e1 := equiv_rot W (u :: v :: R')
  have e2 := equiv_rot W (u :: x :: v :: R')
  have hX : (u :: v :: R') ++ W = u :: v :: (R' ++ W) := by simp
  have hY : (u :: x :: v :: R') ++ W = u :: x :: v :: (R' ++ W) := by simp
  rw [hX] at e1
  rw [hY] at e2
  refine ⟨?_, e1.trans ((Equiv.of_delta h2).trans e2.symm)⟩
  apply simple_rot (W := u :: x :: v :: R') (Y := W)
  rw [hY]; exact h1

theorem ctxLadder {W R' : List Pt} {a' a b b' : Pt} (hS : Simple (W ++ a' :: a :: b :: b' :: R'))
    (hne : R' ++ W ≠ []) (hH : hz a' = hz b') (hlt : hz a' < hz a) (heq : hz a = hz b)
    (hRl : ∀ r ∈ R' ++ W, hz r < hz a') :
    Simple (W ++ a' :: b' :: R') ∧ Equiv (W ++ a' :: a :: b :: b' :: R') (W ++ a' :: b' :: R') := by
  have hS' : Simple (a' :: a :: b :: b' :: (R' ++ W)) := by
    have := simple_rot hS
    simpa using this
  obtain ⟨h1, h2⟩ := ladder hS' hne hH hlt heq hRl
  have e1 := equiv_rot W (a' :: a :: b :: b' :: R')
  have e2 := equiv_rot W (a' :: b' :: R')
  have hX : (a' :: a :: b :: b' :: R') ++ W = a' :: a :: b :: b' :: (R' ++ W) := by simp
  have hY : (a' :: b' :: R') ++ W = a' :: b' :: (R' ++ W) := by simp
  rw [hX] at e1
  rw [hY] at e2
  refine ⟨?_, e1.trans (h2.trans e2.symm)⟩
  apply simple_rot (W := a' :: b' :: R') (Y := W)
  rw [hY]; exact h1

theorem exists_mid {lo hi : Pt} {h : ℚ} (hlo : hz lo < h) (hhi : h < hz hi) :
    ∃ q ∈ seg lo hi, hz q = h ∧ q ≠ lo ∧ q ≠ hi := by
  have hd : 0 < hz hi - hz lo := by linarith
  have hne : hz hi - hz lo ≠ 0 := hd.ne'
  have hl0 : 0 ≤ (h - hz lo) / (hz hi - hz lo) := div_nonneg (by linarith) hd.le
  have hl1 : (h - hz lo) / (hz hi - hz lo) ≤ 1 := by rw [div_le_one hd]; linarith
  have hq : hz (lo + ((h - hz lo) / (hz hi - hz lo)) • (hi - lo)) = h := by
    rw [hz_lin, div_mul_cancel₀ _ hne]; ring
  refine ⟨_, mem_seg.2 ⟨_, hl0, hl1, rfl⟩, hq, ?_, ?_⟩
  · intro h'; rw [h'] at hq; linarith
  · intro h'; rw [h'] at hq; linarith

theorem seg_comm' {a b : Pt} : seg a b = seg b a := by
  unfold seg; rw [Set.pair_comm]


/-- the hypothesis form of the sweep statement for one arc -/
def GoodArc (a0 b0 : Pt) (up down R : List Pt) : Prop :=
  Simple (a0 :: (up ++ (down ++ b0 :: R))) → R ≠ [] → hz a0 = hz b0 → (∀ x ∈ R, hz x < hz a0) →
    List.Pairwise (fun x y => hz x < hz y) (a0 :: up) →
    List.Pairwise (fun x y => hz y < hz x) (down ++ [b0]) →
    Simple (a0 :: b0 :: R) ∧ Equiv (a0 :: (up ++ (down ++ b0 :: R))) (a0 :: b0 :: R)

theorem eqv_of_eq {P Q : List Pt} (h : P = Q) : Equiv P Q := by
  subst h; exact Equiv.refl _

theorem ne_nil_app_R {E R W : List Pt} (hR : R ≠ []) : (E ++ R) ++ W ≠ [] := by
  intro h
  exact hR ((List.append_eq_nil_iff.1 ((List.append_eq_nil_iff.1 h).1)).2)

theorem flatStep (sz : ℕ)
    (ih : ∀ m < sz, ∀ (c0 d0 : Pt) (u v r : List Pt), u.length + v.length = m → GoodArc c0 d0 u v r)
    (a0 b0 a b : Pt) (U X R : List Pt) (hsz : U.length + X.length + 2 = sz)
    (hS : Simple (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R)))) (hR : R ≠ []) (hh : hz a0 = hz b0)
    (hRl : ∀ x ∈ R, hz x < hz a0)
    (hPw : List.Pairwise (fun x y => hz x < hz y) (a0 :: (U ++ [a])))
    (hQw : List.Pairwise (fun x y => hz y < hz x) ((b :: X) ++ [b0]))
    (hflat : hz a = hz b) :
    Simple (a0 :: b0 :: R) ∧ Equiv (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R))) (a0 :: b0 :: R) := by
  obtain ⟨W, a', hU⟩ : ∃ W a', a0 :: U = W ++ [a'] := by
    rcases List.eq_nil_or_concat (a0 :: U) with h | ⟨W, a', h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact ⟨W, a', by simpa [List.concat_eq_append] using h⟩
  obtain ⟨b', E, hD⟩ : ∃ b' E, X ++ [b0] = b' :: E := by
    obtain ⟨b', E, h⟩ := List.exists_cons_of_ne_nil (show X ++ [b0] ≠ [] by simp)
    exact ⟨b', E, h⟩
  have hA : a0 :: (U ++ [a]) = W ++ [a', a] := by
    rw [← List.cons_append, hU]; simp
  have hPw2 : List.Pairwise (fun x y => hz x < hz y) (W ++ [a', a]) := hA ▸ hPw
  have hpairs := List.pairwise_append.1 hPw2
  have hpa : hz a' < hz a := by
    have := hpairs.2.1
    simpa using this
  have hWa' : ∀ x ∈ W, hz x < hz a' := fun x hx => hpairs.2.2 x hx a' (by simp)
  have ha0 : hz a0 ≤ hz a' := by
    have hm : a0 ∈ W ++ [a'] := by rw [← hU]; exact List.mem_cons_self
    rcases List.mem_append.1 hm with h | h
    · exact (hWa' a0 h).le
    · rw [List.mem_singleton.1 h]
  have hRl' : ∀ x ∈ R, hz x < hz a' := fun x hx => lt_of_lt_of_le (hRl x hx) ha0
  have hQ2 : List.Pairwise (fun x y => hz y < hz x) (b :: (b' :: E)) := by
    have h1 : (b :: X) ++ [b0] = b :: (b' :: E) := by rw [List.cons_append, hD]
    rw [← h1]; exact hQw
  have hbb' : hz b' < hz b := (List.pairwise_cons.1 hQ2).1 b' (by simp)
  have hQX : List.Pairwise (fun x y => hz y < hz x) (X ++ [b0]) := by
    rw [hD]; exact (List.pairwise_cons.1 hQ2).2
  have hE : ∀ y ∈ E, hz y < hz b' := fun y hy =>
    (List.pairwise_cons.1 (List.pairwise_cons.1 hQ2).2).1 y hy
  have hPwU : List.Pairwise (fun x y => hz x < hz y) (W ++ [a']) := by
    have h := hPw2
    rw [show W ++ [a', a] = (W ++ [a']) ++ [a] by simp] at h
    exact (List.pairwise_append.1 h).1
  have hXR : X ++ b0 :: R = b' :: (E ++ R) := by
    have h := congrArg (fun l => l ++ R) hD
    simpa using h
  have hpoly : a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R)) = W ++ a' :: a :: b :: b' :: (E ++ R) := by
    have h1 : a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R))
        = (a0 :: (U ++ [a])) ++ (b :: (X ++ b0 :: R)) := by simp
    rw [h1, hA, hXR]; simp
  have hS' : Simple (W ++ a' :: a :: b :: b' :: (E ++ R)) := hpoly ▸ hS
  have E1 : Equiv (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R))) (W ++ a' :: a :: b :: b' :: (E ++ R)) :=
    eqv_of_eq hpoly
  have E1' := E1
  rcases lt_trichotomy (hz a') (hz b') with hlt2 | heqb | hgt2
  · -- F2: hz a' < hz b' : insert q on [a', a] at height hz b', then ladder (q, a, b, b')
    obtain ⟨q, hq, hqh, hqa', hqa⟩ := exists_mid (lo := a') (hi := a) (h := hz b') hlt2 (by linarith)
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := W) (R' := b :: b' :: (E ++ R)) hS' hq hqa' hqa
    have hWq : W ++ a' :: q :: a :: b :: b' :: (E ++ R) = (W ++ [a']) ++ q :: a :: b :: b' :: (E ++ R) := by simp
    rw [hWq] at hB1 eB1
    have hlt3 : hz q < hz a := by rw [hqh]; linarith
    have hRl2 : ∀ r ∈ (E ++ R) ++ (W ++ [a']), hz r < hz q := by
      intro r hr
      rw [hqh]
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h | h
        · exact hE r h
        · exact lt_trans (hRl' r h) hlt2
      · rcases List.mem_append.1 h with h | h
        · exact lt_trans (hWa' r h) hlt2
        · rw [List.mem_singleton.1 h]; exact hlt2
    obtain ⟨hL, eL⟩ := ctxLadder (W := W ++ [a']) (R' := E ++ R) (a' := q) (a := a) (b := b)
      (b' := b') hB1 (ne_nil_app_R hR) hqh hlt3 hflat hRl2
    have hPwN : List.Pairwise (fun x y => hz x < hz y) (a0 :: (U ++ [q])) := by
      have h1 : a0 :: (U ++ [q]) = (W ++ [a']) ++ [q] := by
        rw [← List.cons_append, hU]
      rw [h1]
      apply List.pairwise_append.2
      refine ⟨hPwU, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      rw [List.mem_singleton.1 hy, hqh]
      rcases List.mem_append.1 hx with h | h
      · exact lt_trans (hWa' x h) hlt2
      · rw [List.mem_singleton.1 h]; exact hlt2
    have hEqN : a0 :: ((U ++ [q]) ++ (X ++ b0 :: R)) = (W ++ [a']) ++ q :: b' :: (E ++ R) := by
      have h1 : a0 :: ((U ++ [q]) ++ (X ++ b0 :: R)) = (a0 :: (U ++ [q])) ++ (X ++ b0 :: R) := by
        simp
      rw [h1, hXR, show a0 :: (U ++ [q]) = (W ++ [a']) ++ [q] from by rw [← List.cons_append, hU]]
      simp
    have hSN : Simple (a0 :: ((U ++ [q]) ++ (X ++ b0 :: R))) := by rw [hEqN]; exact hL
    have hlen : (U ++ [q]).length + X.length < sz := by simp; omega
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 (U ++ [q]) X R rfl hSN hR hh hRl hPwN hQX
    exact ⟨hI1, E1.trans (eB1.trans (eL.trans ((eqv_of_eq hEqN.symm).trans hI2)))⟩
  · -- F0: hz a' = hz b' : ladder directly
    have hRl3 : ∀ r ∈ (E ++ R) ++ W, hz r < hz a' := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h | h
        · rw [heqb]; exact hE r h
        · exact hRl' r h
      · exact hWa' r h
    obtain ⟨hL, eL⟩ := ctxLadder (W := W) (R' := E ++ R) (a' := a') (a := a) (b := b) (b' := b')
      hS' (ne_nil_app_R hR) heqb hpa hflat hRl3
    have hEqN : a0 :: (U ++ (X ++ b0 :: R)) = W ++ a' :: b' :: (E ++ R) := by
      rw [hXR, ← List.cons_append, hU]; simp
    have hSN : Simple (a0 :: (U ++ (X ++ b0 :: R))) := by rw [hEqN]; exact hL
    have hlen : U.length + X.length < sz := by omega
    have hPwU' : List.Pairwise (fun x y => hz x < hz y) (a0 :: U) := by rw [hU]; exact hPwU
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 U X R rfl hSN hR hh hRl hPwU' hQX
    exact ⟨hI1, E1.trans (eL.trans ((eqv_of_eq hEqN.symm).trans hI2))⟩
  · -- F1: hz b' < hz a' : insert q on [b, b'] at height hz a', then ladder (a', a, b, q)
    obtain ⟨q, hq0, hqh, hqb', hqb⟩ := exists_mid (lo := b') (hi := b) (h := hz a') hgt2 (by linarith)
    have hq : q ∈ seg b b' := by rw [seg_comm']; exact hq0
    have hS1 : Simple ((W ++ [a', a]) ++ (b :: (b' :: (E ++ R)))) := by simpa using hS'
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := W ++ [a', a]) (R' := E ++ R) hS1 hq hqb hqb'
    have hWa1 : (W ++ [a', a]) ++ b :: b' :: (E ++ R) = W ++ a' :: a :: b :: b' :: (E ++ R) := by simp
    have hWa2 : (W ++ [a', a]) ++ b :: q :: b' :: (E ++ R) = W ++ a' :: a :: b :: q :: b' :: (E ++ R) := by simp
    rw [hWa1, hWa2] at eB1
    rw [hWa2] at hB1
    have hS2 : Simple (W ++ a' :: a :: b :: q :: (b' :: (E ++ R))) := hB1
    have hne' : (b' :: (E ++ R)) ++ W ≠ [] := by simp
    have hRl4 : ∀ r ∈ (b' :: (E ++ R)) ++ W, hz r < hz a' := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_cons.1 h with rfl | h
        · exact hgt2
        · rcases List.mem_append.1 h with h | h
          · exact lt_trans (hE r h) hgt2
          · exact hRl' r h
      · exact hWa' r h
    obtain ⟨hL, eL⟩ := ctxLadder (W := W) (R' := b' :: (E ++ R)) (a' := a') (a := a) (b := b)
      (b' := q) hS2 hne' hqh.symm hpa hflat hRl4
    have hQN : List.Pairwise (fun x y => hz y < hz x) ((q :: X) ++ [b0]) := by
      rw [List.cons_append, hD]
      refine List.pairwise_cons.2 ⟨?_, (List.pairwise_cons.1 hQ2).2⟩
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · rw [hqh]; exact hgt2
      · rw [hqh]; exact lt_trans (hE y hy) hgt2
    have hEqN : a0 :: (U ++ ((q :: X) ++ b0 :: R)) = W ++ a' :: q :: (b' :: (E ++ R)) := by
      have h1 : a0 :: (U ++ ((q :: X) ++ b0 :: R)) = (a0 :: U) ++ (q :: (X ++ b0 :: R)) := by
        simp
      rw [h1, hU, hXR]; simp
    have hSN : Simple (a0 :: (U ++ ((q :: X) ++ b0 :: R))) := by rw [hEqN]; exact hL
    have hPwU' : List.Pairwise (fun x y => hz x < hz y) (a0 :: U) := by rw [hU]; exact hPwU
    have hlen : U.length + (q :: X).length < sz := by simp; omega
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 U (q :: X) R rfl hSN hR hh hRl hPwU' hQN
    exact ⟨hI1, E1.trans (eB1.trans (eL.trans ((eqv_of_eq hEqN.symm).trans hI2)))⟩

theorem caseA (sz : ℕ)
    (ih : ∀ m < sz, ∀ (c0 d0 : Pt) (u v r : List Pt), u.length + v.length = m → GoodArc c0 d0 u v r)
    (a0 b0 a b : Pt) (U down Q1 R : List Pt) (hQ : down ++ [b0] = b :: Q1)
    (hsz : U.length + 1 + down.length = sz)
    (hS : Simple (a0 :: ((U ++ [a]) ++ (down ++ b0 :: R)))) (hR : R ≠ []) (hh : hz a0 = hz b0)
    (hRl : ∀ x ∈ R, hz x < hz a0)
    (hPw : List.Pairwise (fun x y => hz x < hz y) (a0 :: (U ++ [a])))
    (hQw : List.Pairwise (fun x y => hz y < hz x) (down ++ [b0]))
    (hAb : hz b < hz a) :
    Simple (a0 :: b0 :: R) ∧ Equiv (a0 :: ((U ++ [a]) ++ (down ++ b0 :: R))) (a0 :: b0 :: R) := by
  obtain ⟨W, a', hU⟩ : ∃ W a', a0 :: U = W ++ [a'] := by
    rcases List.eq_nil_or_concat (a0 :: U) with h | ⟨W, a', h⟩
    · exact absurd h (List.cons_ne_nil _ _)
    · exact ⟨W, a', by simpa [List.concat_eq_append] using h⟩
  have hA : a0 :: (U ++ [a]) = W ++ [a', a] := by rw [← List.cons_append, hU]; simp
  have hPw2 : List.Pairwise (fun x y => hz x < hz y) (W ++ [a', a]) := hA ▸ hPw
  have hpairs := List.pairwise_append.1 hPw2
  have hpa : hz a' < hz a := by
    have := hpairs.2.1
    simpa using this
  have hWa' : ∀ x ∈ W, hz x < hz a' := fun x hx => hpairs.2.2 x hx a' (by simp)
  have ha0 : hz a0 ≤ hz a' := by
    have hm : a0 ∈ W ++ [a'] := by rw [← hU]; exact List.mem_cons_self
    rcases List.mem_append.1 hm with h | h
    · exact (hWa' a0 h).le
    · rw [List.mem_singleton.1 h]
  have hRl' : ∀ x ∈ R, hz x < hz a' := fun x hx => lt_of_lt_of_le (hRl x hx) ha0
  have hPwU : List.Pairwise (fun x y => hz x < hz y) (W ++ [a']) := by
    rw [← hU]; exact hPw.sublist (List.Sublist.cons₂ _ (List.sublist_append_left U [a]))
  have hQ1 : ∀ y ∈ Q1, hz y < hz b := by
    have h := hQw
    rw [hQ] at h
    exact (List.pairwise_cons.1 h).1
  have hb0 : hz b0 ≤ hz b := by
    have hm : b0 ∈ b :: Q1 := by rw [← hQ]; simp
    rcases List.mem_cons.1 hm with h | h
    · rw [h]
    · exact (hQ1 b0 h).le
  have hXR : down ++ b0 :: R = b :: (Q1 ++ R) := by
    have h := congrArg (fun l => l ++ R) hQ
    simpa using h
  have hpoly : a0 :: ((U ++ [a]) ++ (down ++ b0 :: R)) = W ++ a' :: a :: b :: (Q1 ++ R) := by
    rw [show a0 :: ((U ++ [a]) ++ (down ++ b0 :: R)) = (a0 :: (U ++ [a])) ++ (down ++ b0 :: R) by simp,
      hA, hXR]
    simp
  have hS' : Simple (W ++ a' :: a :: b :: (Q1 ++ R)) := by rw [← hpoly]; exact hS
  have E1 : Equiv (a0 :: ((U ++ [a]) ++ (down ++ b0 :: R))) (W ++ a' :: a :: b :: (Q1 ++ R)) :=
    eqv_of_eq hpoly
  rcases lt_trichotomy (hz a') (hz b) with hl | he | hg
  · -- A3: hz a' < hz b
    cases down with
    | nil =>
      exfalso
      obtain ⟨hbb, -⟩ : b0 = b ∧ Q1 = [] := by simpa using hQ
      have hbh : hz b = hz a0 := by rw [← hbb, hh]
      linarith
    | cons d X =>
      have hQd : d = b ∧ X ++ [b0] = Q1 := by simpa using hQ
      obtain ⟨hdb, hXQ⟩ := hQd
      subst hdb
      obtain ⟨q, hq, hqh, hqa', hqa⟩ := exists_mid (lo := a') (hi := a) (h := hz d) hl hAb
      obtain ⟨hB1, eB1⟩ := ctxBisect (W := W) (R' := d :: (Q1 ++ R)) hS' hq hqa' hqa
      have hWq : W ++ a' :: q :: a :: d :: (Q1 ++ R) = (W ++ [a']) ++ q :: a :: d :: (Q1 ++ R) := by
        simp
      rw [hWq] at hB1 eB1
      have hlt2 : hz q < hz a := by rw [hqh]; exact hAb
      have hRl3 : ∀ r ∈ (Q1 ++ R) ++ (W ++ [a']), hz r < hz q := by
        intro r hr
        rw [hqh]
        rcases List.mem_append.1 hr with h | h
        · rcases List.mem_append.1 h with h' | h'
          · exact hQ1 r h'
          · exact lt_trans (hRl' r h') hl
        · rcases List.mem_append.1 h with h' | h'
          · exact lt_trans (hWa' r h') hl
          · rw [List.mem_singleton.1 h']; exact hl
      obtain ⟨hL, eL⟩ := ctxCap (W := W ++ [a']) (R' := Q1 ++ R) (u := q) (t := a) (v := d)
        hB1 (ne_nil_app_R hR) hqh hlt2 hRl3
      have hEqQ : a0 :: ((U ++ [q]) ++ ((d :: X) ++ b0 :: R)) = W ++ [a'] ++ q :: d :: (Q1 ++ R) := by
        have h1 : a0 :: ((U ++ [q]) ++ ((d :: X) ++ b0 :: R)) = (a0 :: U) ++ (q :: ((d :: X) ++ b0 :: R)) := by
          simp
        rw [h1, hU, hXR]
      have hS3 : Simple (a0 :: ((U ++ [q]) ++ ((d :: X) ++ b0 :: R))) := by rw [hEqQ]; exact hL
      have hPwq : List.Pairwise (fun x y => hz x < hz y) (a0 :: (U ++ [q])) := by
        have h1 : a0 :: (U ++ [q]) = (a0 :: U) ++ [q] := by simp
        rw [h1, hU]
        apply List.pairwise_append.2
        refine ⟨hPwU, List.pairwise_singleton _ _, ?_⟩
        intro x hx y hy
        show hz x < hz y
        rw [List.mem_singleton.1 hy, hqh]
        rcases List.mem_append.1 hx with h | h
        · exact lt_trans (hWa' x h) hl
        · rw [List.mem_singleton.1 h]; exact hl
      have hsz2 : U.length + X.length + 2 = sz := by simp at hsz; omega
      obtain ⟨hF1, hF2⟩ := flatStep sz ih a0 b0 q d U X R hsz2 hS3 hR hh hRl hPwq hQw hqh
      exact ⟨hF1, E1.trans (eB1.trans (eL.trans ((eqv_of_eq hEqQ.symm).trans hF2)))⟩
  · -- A1: hz a' = hz b
    have hRl3 : ∀ r ∈ (Q1 ++ R) ++ W, hz r < hz a' := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h' | h'
        · rw [he]; exact hQ1 r h'
        · exact hRl' r h'
      · exact hWa' r h
    obtain ⟨hL, eL⟩ := ctxCap (W := W) (R' := Q1 ++ R) (u := a') (t := a) (v := b)
      hS' (ne_nil_app_R hR) he hpa hRl3
    have hEqN : a0 :: (U ++ (down ++ b0 :: R)) = W ++ a' :: b :: (Q1 ++ R) := by
      have h1 : a0 :: (U ++ (down ++ b0 :: R)) = (a0 :: U) ++ (down ++ b0 :: R) := by simp
      rw [h1, hU, hXR]; simp
    have hSN : Simple (a0 :: (U ++ (down ++ b0 :: R))) := by rw [hEqN]; exact hL
    have hPwU' : List.Pairwise (fun x y => hz x < hz y) (a0 :: U) := by rw [hU]; exact hPwU
    have hlen : U.length + down.length < sz := by omega
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 U down R rfl hSN hR hh hRl hPwU' hQw
    exact ⟨hI1, E1.trans (eL.trans ((eqv_of_eq hEqN.symm).trans hI2))⟩
  · -- A2: hz b < hz a'
    have hUne : U ≠ [] := by
      rintro rfl
      have h1 : a' = a0 := by simpa using congrArg List.getLast? hU.symm
      rw [h1] at hg
      linarith
    obtain ⟨Uf, a'', hUf⟩ : ∃ Uf a'', U = Uf ++ [a''] := by
      rcases List.eq_nil_or_concat U with h | ⟨Uf, a'', h⟩
      · exact absurd h hUne
      · exact ⟨Uf, a'', by simpa [List.concat_eq_append] using h⟩
    have hlast : a'' = a' := by
      have h1 : (a0 :: U).getLast? = some a' := by rw [hU]; simp
      have h2 : (a0 :: U).getLast? = some a'' := by
        rw [hUf, ← List.cons_append, List.getLast?_concat]
      rw [h1] at h2
      exact (Option.some.inj h2).symm
    have hPU : List.Pairwise (fun x y => hz x < hz y) (a0 :: U) :=
      hPw.sublist (List.Sublist.cons₂ _ (List.sublist_append_left U [a]))
    have hPUf : List.Pairwise (fun x y => hz x < hz y) (a0 :: (Uf ++ [a''])) := by
      rw [← hUf]; exact hPU
    have hsz' : Uf.length + down.length + 2 = sz := by
      rw [hUf] at hsz; simp at hsz; omega
    obtain ⟨q, hq0, hqh, hqb, hqa⟩ := exists_mid (lo := b) (hi := a) (h := hz a') hg hpa
    have hq : q ∈ seg a b := by rw [seg_comm']; exact hq0
    have hS2 : Simple ((W ++ [a']) ++ a :: b :: (Q1 ++ R)) := by simpa using hS'
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := W ++ [a']) (R' := Q1 ++ R) hS2 hq hqa hqb
    have hWq : (W ++ [a']) ++ a :: q :: b :: (Q1 ++ R) = W ++ a' :: a :: q :: b :: (Q1 ++ R) := by
      simp
    have hWp : (W ++ [a']) ++ a :: b :: (Q1 ++ R) = W ++ a' :: a :: b :: (Q1 ++ R) := by simp
    rw [hWq] at hB1
    rw [hWp, hWq] at eB1
    have hRl4 : ∀ r ∈ (b :: (Q1 ++ R)) ++ W, hz r < hz a' := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_cons.1 h with h' | h'
        · rw [h']; exact hg
        · rcases List.mem_append.1 h' with h'' | h''
          · exact lt_trans (hQ1 r h'') hg
          · exact hRl' r h''
      · exact hWa' r h
    obtain ⟨hC1, eC1⟩ := ctxCap (W := W) (R' := b :: (Q1 ++ R)) (u := a') (t := a) (v := q)
      hB1 (by simp) hqh.symm hpa hRl4
    have hEqF : a0 :: ((Uf ++ [a'']) ++ ((q :: down) ++ b0 :: R)) = W ++ a' :: q :: b :: (Q1 ++ R) := by
      have h1 : a0 :: ((Uf ++ [a'']) ++ ((q :: down) ++ b0 :: R))
          = (a0 :: (Uf ++ [a''])) ++ (q :: (down ++ b0 :: R)) := by simp
      rw [h1, ← hUf, hU, hXR]
      simp
    have hSF : Simple (a0 :: ((Uf ++ [a'']) ++ ((q :: down) ++ b0 :: R))) := by
      rw [hEqF]; exact hC1
    have hQwq : List.Pairwise (fun x y => hz y < hz x) ((q :: down) ++ [b0]) := by
      rw [List.cons_append]
      refine List.pairwise_cons.2 ⟨?_, hQw⟩
      intro y hy
      show hz y < hz q
      rw [hqh]
      rw [hQ] at hy
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact hg
      · exact lt_trans (hQ1 y h) hg
    have hflatq : hz a'' = hz q := by rw [hlast, hqh]
    obtain ⟨hF1, hF2⟩ := flatStep sz ih a0 b0 a'' q Uf down R hsz' hSF hR hh hRl hPUf hQwq hflatq
    exact ⟨hF1, E1.trans (eB1.trans (eC1.trans ((eqv_of_eq hEqF.symm).trans hF2)))⟩

theorem caseC (sz : ℕ)
    (ih : ∀ m < sz, ∀ (c0 d0 : Pt) (u v r : List Pt), u.length + v.length = m → GoodArc c0 d0 u v r)
    (a0 b0 a b : Pt) (U X R : List Pt)
    (hsz : U.length + 1 + (b :: X).length = sz)
    (hS : Simple (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R)))) (hR : R ≠ []) (hh : hz a0 = hz b0)
    (hRl : ∀ x ∈ R, hz x < hz a0)
    (hPw : List.Pairwise (fun x y => hz x < hz y) (a0 :: (U ++ [a])))
    (hQw : List.Pairwise (fun x y => hz y < hz x) ((b :: X) ++ [b0]))
    (hCb : hz a < hz b) :
    Simple (a0 :: b0 :: R) ∧ Equiv (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R))) (a0 :: b0 :: R) := by
  have hUa : ∀ x ∈ U, hz x < hz a := fun x hx =>
    (List.pairwise_append.1 (List.pairwise_cons.1 hPw).2).2.2 x hx a (by simp)
  have ha0a : hz a0 < hz a := (List.pairwise_cons.1 hPw).1 a (by simp)
  have hWlt : ∀ x ∈ a0 :: U, hz x < hz a := by
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact ha0a
    · exact hUa x h
  have hleA : ∀ x ∈ a0 :: (U ++ [a]), hz x ≤ hz a := by
    intro x hx
    rcases List.mem_cons.1 hx with h | h
    · rw [h]; exact ha0a.le
    · rcases List.mem_append.1 h with h' | h'
      · exact (hUa x h').le
      · rw [List.mem_singleton.1 h']
  have hQ' : List.Pairwise (fun x y => hz y < hz x) (b :: (X ++ [b0])) := by simpa using hQw
  obtain ⟨b', E, hX⟩ : ∃ b' E, X ++ [b0] = b' :: E := List.exists_cons_of_ne_nil (by simp)
  have hQ2 : List.Pairwise (fun x y => hz y < hz x) (b :: b' :: E) := by rw [← hX]; exact hQ'
  have hE : ∀ y ∈ E, hz y < hz b' := (List.pairwise_cons.1 (List.pairwise_cons.1 hQ2).2).1
  have hb'lt : hz b' < hz b := (List.pairwise_cons.1 hQ2).1 b' (by simp)
  have hXR' : X ++ b0 :: R = b' :: (E ++ R) := by
    have h := congrArg (fun l => l ++ R) hX
    simpa using h
  have hpolyC : a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R)) = (a0 :: U) ++ a :: b :: (b' :: (E ++ R)) := by
    have h2 : (b :: X) ++ b0 :: R = b :: (b' :: (E ++ R)) := by
      rw [List.cons_append, hXR']
    rw [h2]; simp
  have hSC : Simple ((a0 :: U) ++ a :: b :: (b' :: (E ++ R))) := by rw [← hpolyC]; exact hS
  have E1 : Equiv (a0 :: ((U ++ [a]) ++ ((b :: X) ++ b0 :: R))) ((a0 :: U) ++ a :: b :: (b' :: (E ++ R))) :=
    eqv_of_eq hpolyC
  have hEqS : a0 :: ((U ++ [a]) ++ (X ++ b0 :: R)) = (a0 :: U) ++ a :: (b' :: (E ++ R)) := by
    rw [hXR']; simp
  rcases lt_trichotomy (hz a) (hz b') with hC2 | hC1 | hC3
  · -- C2: hz a < hz b'
    have hXne : X ≠ [] := by
      rintro rfl
      obtain ⟨hb1, -⟩ : b0 = b' ∧ E = [] := by simpa using hX
      have : hz b' = hz a0 := by rw [← hb1, hh]
      linarith
    obtain ⟨y, X2, hyX⟩ := List.exists_cons_of_ne_nil hXne
    have hyb : y = b' := by
      have h := congrArg List.head? hX
      rw [hyX] at h
      simpa using h
    subst y
    subst hyX
    have hE2 : E = X2 ++ [b0] := by simpa using hX.symm
    have h4 : (b' :: X2) ++ b0 :: R = b' :: (E ++ R) := by
      rw [List.cons_append, hE2]; simp
    obtain ⟨q, hq0, hqh, hqa, hqb⟩ := exists_mid (lo := a) (hi := b) (h := hz b') hC2 hb'lt
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := a0 :: U) (R' := b' :: (E ++ R)) hSC hq0 hqa hqb
    have hWq2 : ((a0 :: U) ++ [a]) ++ q :: b :: (b' :: (E ++ R)) = (a0 :: U) ++ a :: q :: b :: (b' :: (E ++ R)) := by
      simp
    have hWq3 : ((a0 :: U) ++ [a]) ++ q :: (b' :: (E ++ R)) = (a0 :: U) ++ a :: q :: (b' :: (E ++ R)) := by
      simp
    have hB1' : Simple (((a0 :: U) ++ [a]) ++ q :: b :: b' :: (E ++ R)) := by
      rw [hWq2]; exact hB1
    have hRl7 : ∀ r ∈ (E ++ R) ++ ((a0 :: U) ++ [a]), hz r < hz q := by
      intro r hr
      rw [hqh]
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h' | h'
        · exact hE r h'
        · exact lt_trans (hRl r h') (lt_trans ha0a hC2)
      · rcases List.mem_append.1 h with h' | h'
        · exact lt_trans (hWlt r h') hC2
        · rw [List.mem_singleton.1 h']; exact hC2
    obtain ⟨hC, eC⟩ := ctxCap (W := (a0 :: U) ++ [a]) (R' := E ++ R) (u := q) (t := b) (v := b')
      hB1' (ne_nil_app_R hR) hqh (by rw [hqh]; exact hb'lt) hRl7
    rw [hWq2] at eC
    rw [hWq3] at eC
    rw [hWq3] at hC
    have hEqD : a0 :: (((U ++ [a]) ++ [q]) ++ ((b' :: X2) ++ b0 :: R)) = (a0 :: U) ++ a :: q :: (b' :: (E ++ R)) := by
      have h1 : a0 :: (((U ++ [a]) ++ [q]) ++ ((b' :: X2) ++ b0 :: R))
          = (a0 :: U) ++ a :: q :: ((b' :: X2) ++ b0 :: R) := by simp
      rw [h1, h4]
    have hS4 : Simple (a0 :: (((U ++ [a]) ++ [q]) ++ ((b' :: X2) ++ b0 :: R))) := by
      rw [hEqD]; exact hC
    have hPwD : List.Pairwise (fun x y => hz x < hz y) (a0 :: ((U ++ [a]) ++ [q])) := by
      have h1 : a0 :: ((U ++ [a]) ++ [q]) = (a0 :: (U ++ [a])) ++ [q] := by simp
      rw [h1]
      apply List.pairwise_append.2
      refine ⟨hPw, List.pairwise_singleton _ _, ?_⟩
      intro x hx y hy
      show hz x < hz y
      rw [List.mem_singleton.1 hy, hqh]
      exact lt_of_le_of_lt (hleA x hx) hC2
    have hQwD : List.Pairwise (fun x y => hz y < hz x) ((b' :: X2) ++ [b0]) := by
      rw [List.cons_append, ← hE2]
      exact (List.pairwise_cons.1 hQ2).2
    have hsz3 : (U ++ [a]).length + X2.length + 2 = sz := by simp at hsz ⊢; omega
    obtain ⟨hF1, hF2⟩ := flatStep sz ih a0 b0 q b' (U ++ [a]) X2 R hsz3 hS4 hR hh hRl hPwD hQwD hqh
    exact ⟨hF1, E1.trans (eB1.trans (eC.trans ((eqv_of_eq hEqD.symm).trans hF2)))⟩
  · -- C1: hz a = hz b'
    have hRl5 : ∀ r ∈ (E ++ R) ++ (a0 :: U), hz r < hz a := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h' | h'
        · rw [hC1]; exact hE r h'
        · exact lt_trans (hRl r h') ha0a
      · exact hWlt r h
    obtain ⟨hL, eL⟩ := ctxCap (W := a0 :: U) (R' := E ++ R) (u := a) (t := b) (v := b')
      hSC (ne_nil_app_R hR) hC1 hCb hRl5
    have hSN : Simple (a0 :: ((U ++ [a]) ++ (X ++ b0 :: R))) := by
      rw [hEqS]; exact hL
    have hlen : (U ++ [a]).length + X.length < sz := by
      simp at hsz ⊢; omega
    have hQX : List.Pairwise (fun x y => hz y < hz x) (X ++ [b0]) := (List.pairwise_cons.1 hQ').2
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 (U ++ [a]) X R rfl hSN hR hh hRl hPw hQX
    exact ⟨hI1, E1.trans (eL.trans ((eqv_of_eq hEqS.symm).trans hI2))⟩
  · -- C3: hz b' < hz a
    obtain ⟨q, hq0, hqh, hqb', hqb⟩ := exists_mid (lo := b') (hi := b) (h := hz a) hC3 hCb
    have hq : q ∈ seg b b' := by rw [seg_comm']; exact hq0
    have hSC2 : Simple (((a0 :: U) ++ [a]) ++ b :: b' :: (E ++ R)) := by simpa using hSC
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := (a0 :: U) ++ [a]) (R' := E ++ R) hSC2 hq hqb hqb'
    have hWq4 : ((a0 :: U) ++ [a]) ++ b :: q :: b' :: (E ++ R) = (a0 :: U) ++ a :: b :: q :: (b' :: (E ++ R)) := by
      simp
    have hWp4 : ((a0 :: U) ++ [a]) ++ b :: b' :: (E ++ R) = (a0 :: U) ++ a :: b :: (b' :: (E ++ R)) := by
      simp
    rw [hWq4] at hB1
    rw [hWp4, hWq4] at eB1
    have hRl6 : ∀ r ∈ (b' :: (E ++ R)) ++ (a0 :: U), hz r < hz a := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_cons.1 h with h' | h'
        · rw [h']; exact hC3
        · rcases List.mem_append.1 h' with h'' | h''
          · exact lt_trans (hE r h'') hC3
          · exact lt_trans (hRl r h'') ha0a
      · exact hWlt r h
    obtain ⟨hC, eC⟩ := ctxCap (W := a0 :: U) (R' := b' :: (E ++ R)) (u := a) (t := b) (v := q)
      hB1 (by simp) hqh.symm hCb hRl6
    have hEqC : a0 :: ((U ++ [a]) ++ ((q :: X) ++ b0 :: R)) = (a0 :: U) ++ a :: q :: (b' :: (E ++ R)) := by
      rw [List.cons_append, hXR']; simp
    have hS5 : Simple (a0 :: ((U ++ [a]) ++ ((q :: X) ++ b0 :: R))) := by
      rw [hEqC]; exact hC
    have hQw5 : List.Pairwise (fun x y => hz y < hz x) ((q :: X) ++ [b0]) := by
      rw [List.cons_append]
      refine List.pairwise_cons.2 ⟨?_, (List.pairwise_cons.1 hQ').2⟩
      intro y hy
      show hz y < hz q
      rw [hqh, hX] at *
      rcases List.mem_cons.1 hy with h | h
      · rw [h]; exact hC3
      · exact lt_trans (hE y h) hC3
    have hsz4 : U.length + X.length + 2 = sz := by simp at hsz; omega
    obtain ⟨hF1, hF2⟩ := flatStep sz ih a0 b0 a q U X R hsz4 hS5 hR hh hRl hPw hQw5 hqh.symm
    exact ⟨hF1, E1.trans (eB1.trans (eC.trans ((eqv_of_eq hEqC.symm).trans hF2)))⟩

theorem caseUp (sz : ℕ)
    (ih : ∀ m < sz, ∀ (c0 d0 : Pt) (u v r : List Pt), u.length + v.length = m → GoodArc c0 d0 u v r)
    (a0 b0 b : Pt) (X R : List Pt)
    (hsz : (b :: X).length = sz)
    (hS : Simple (a0 :: ((b :: X) ++ b0 :: R))) (hR : R ≠ []) (hh : hz a0 = hz b0)
    (hRl : ∀ x ∈ R, hz x < hz a0)
    (hQw : List.Pairwise (fun x y => hz y < hz x) ((b :: X) ++ [b0]))
    (hCb : hz a0 < hz b) :
    Simple (a0 :: b0 :: R) ∧ Equiv (a0 :: ((b :: X) ++ b0 :: R)) (a0 :: b0 :: R) := by
  have hQ' : List.Pairwise (fun x y => hz y < hz x) (b :: (X ++ [b0])) := by simpa using hQw
  obtain ⟨b', E, hX⟩ : ∃ b' E, X ++ [b0] = b' :: E := List.exists_cons_of_ne_nil (by simp)
  have hQ2 : List.Pairwise (fun x y => hz y < hz x) (b :: b' :: E) := by rw [← hX]; exact hQ'
  have hE : ∀ y ∈ E, hz y < hz b' := (List.pairwise_cons.1 (List.pairwise_cons.1 hQ2).2).1
  have hb'lt : hz b' < hz b := (List.pairwise_cons.1 hQ2).1 b' (by simp)
  have hb0le : hz b0 ≤ hz b' := by
    have hm : b' ∈ X ++ [b0] := by rw [hX]; simp
    rcases List.mem_append.1 hm with h | h
    · exact ((List.pairwise_append.1 (List.pairwise_cons.1 hQ').2).2.2 b' h b0 (by simp)).le
    · rw [List.mem_singleton.1 h]
  have h4 : X ++ b0 :: R = b' :: (E ++ R) := by
    have h := congrArg (fun l => l ++ R) hX
    simpa using h
  have hE1 : a0 :: ((b :: X) ++ b0 :: R) = a0 :: b :: (b' :: (E ++ R)) := by
    rw [List.cons_append, h4]
  have hSb1 : Simple (a0 :: b :: (b' :: (E ++ R))) := by
    rw [← h4]; exact hS
  rcases lt_trichotomy (hz a0) (hz b') with hC2 | hC1 | hC3
  · -- C2: hz a0 < hz b'
    have hXne : X ≠ [] := by
      rintro rfl
      obtain ⟨hb1, -⟩ : b0 = b' ∧ E = [] := by simpa using hX
      have : hz b' = hz a0 := by rw [← hb1, hh]
      linarith
    obtain ⟨y, X2, hyX⟩ := List.exists_cons_of_ne_nil hXne
    have hyb : y = b' := by
      have h := congrArg List.head? hX
      rw [hyX] at h
      simpa using h
    subst y
    subst hyX
    have hE2 : E = X2 ++ [b0] := by simpa using hX.symm
    obtain ⟨q, hq0, hqh, hqa, hqb⟩ := exists_mid (lo := a0) (hi := b) (h := hz b') hC2 hb'lt
    obtain ⟨hB1, eB1⟩ := ctxBisect (W := []) (R' := b' :: (E ++ R)) hSb1 hq0 hqa hqb
    have hB1' : Simple (a0 :: q :: b :: (b' :: (E ++ R))) := hB1
    have eB1' : Equiv (a0 :: b :: (b' :: (E ++ R))) (a0 :: q :: b :: (b' :: (E ++ R))) := eB1
    have hRl7 : ∀ r ∈ (E ++ R) ++ ([a0] : List Pt), hz r < hz q := by
      intro r hr
      rw [hqh]
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h' | h'
        · exact hE r h'
        · exact lt_trans (hRl r h') hC2
      · rw [List.mem_singleton.1 h]; exact hC2
    obtain ⟨hC, eC⟩ := ctxCap (W := [a0]) (R' := E ++ R) (u := q) (t := b) (v := b')
      hB1' (ne_nil_app_R hR) hqh (by rw [hqh]; exact hb'lt) hRl7
    have hC' : Simple (a0 :: q :: (b' :: (E ++ R))) := hC
    have eC' : Equiv (a0 :: q :: b :: (b' :: (E ++ R))) (a0 :: q :: (b' :: (E ++ R))) := eC
    have h5 : (b' :: X2) ++ b0 :: R = b' :: (E ++ R) := h4
    have hEq5 : a0 :: (([] ++ [q]) ++ ((b' :: X2) ++ b0 :: R)) = a0 :: q :: (b' :: (E ++ R)) := by
      rw [h5]; simp
    have hS5 : Simple (a0 :: (([] ++ [q]) ++ ((b' :: X2) ++ b0 :: R))) := by
      rw [hEq5]; exact hC'
    have hPw5 : List.Pairwise (fun x y => hz x < hz y) (a0 :: ([] ++ [q])) := by
      show List.Pairwise (fun x y => hz x < hz y) [a0, q]
      exact List.Pairwise.cons (fun y hy => by
        show hz a0 < hz y
        rw [List.mem_singleton.1 hy, hqh]
        exact hC2) (List.pairwise_singleton _ _)
    have hQw5 : List.Pairwise (fun x y => hz y < hz x) ((b' :: X2) ++ [b0]) := by
      rw [List.cons_append, ← hE2]
      exact (List.pairwise_cons.1 hQ2).2
    have hsz5 : ([] : List Pt).length + X2.length + 2 = sz := by simp at hsz ⊢; omega
    obtain ⟨hF1, hF2⟩ := flatStep sz ih a0 b0 q b' [] X2 R hsz5 hS5 hR hh hRl hPw5 hQw5 hqh
    exact ⟨hF1, (eqv_of_eq hE1).trans (eB1'.trans (eC'.trans ((eqv_of_eq hEq5.symm).trans hF2)))⟩
  · -- C1: hz a0 = hz b'
    have hRl5 : ∀ r ∈ (E ++ R) ++ ([] : List Pt), hz r < hz a0 := by
      intro r hr
      rcases List.mem_append.1 hr with h | h
      · rcases List.mem_append.1 h with h' | h'
        · rw [hC1]; exact hE r h'
        · exact hRl r h'
      · simp at h
    have hSb1' : Simple (([] : List Pt) ++ a0 :: b :: (b' :: (E ++ R))) := hSb1
    obtain ⟨hL, eL⟩ := ctxCap (W := []) (R' := E ++ R) (u := a0) (t := b) (v := b')
      hSb1' (ne_nil_app_R hR) hC1 hCb hRl5
    have hL' : Simple (a0 :: b' :: (E ++ R)) := hL
    have eL' : Equiv (a0 :: b :: (b' :: (E ++ R))) (a0 :: b' :: (E ++ R)) := eL
    have hSN : Simple (a0 :: (([] : List Pt) ++ (X ++ b0 :: R))) := by
      rw [h4]; exact hL'
    have hlen : ([] : List Pt).length + X.length < sz := by
      simp at hsz ⊢; omega
    have hQX : List.Pairwise (fun x y => hz y < hz x) (X ++ [b0]) := (List.pairwise_cons.1 hQ').2
    have hPw0 : List.Pairwise (fun x y => hz x < hz y) (a0 :: ([] : List Pt)) :=
      List.pairwise_singleton _ _
    obtain ⟨hI1, hI2⟩ := ih _ hlen a0 b0 [] X R rfl hSN hR hh hRl hPw0 hQX
    have hEqN : a0 :: (([] : List Pt) ++ (X ++ b0 :: R)) = a0 :: b' :: (E ++ R) := by
      rw [h4]; simp
    exact ⟨hI1, (eqv_of_eq hE1).trans (eL'.trans ((eqv_of_eq hEqN.symm).trans hI2))⟩
  · -- C3 is impossible
    exfalso
    linarith

theorem gen : ∀ n : ℕ, ∀ (a0 b0 : Pt) (up down R : List Pt), up.length + down.length = n →
    GoodArc a0 b0 up down R := by
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro a0 b0 up down R hn
  unfold GoodArc
  intro hS hR hh hRl hPw hQw
  rcases List.eq_nil_or_concat up with rfl | ⟨U, a, hUa⟩
  · cases down with
    | nil =>
      refine ⟨by simpa using hS, ?_⟩
      simp only [List.nil_append]
      exact Equiv.refl _
    | cons b X =>
      have hQc : List.Pairwise (fun x y => hz y < hz x) (b :: (X ++ [b0])) := by simpa using hQw
      have hb0 : hz b0 < hz b := (List.pairwise_cons.1 hQc).1 b0 (by simp)
      have key := caseUp n ih a0 b0 b X R (by simpa using hn) (by simpa using hS) hR hh hRl hQw
        (by rw [hh]; exact hb0)
      simp only [List.nil_append]
      exact key
  · rw [List.concat_eq_append] at hUa
    subst hUa
    cases down with
    | nil =>
      have ha0 : hz a0 < hz a := (List.pairwise_cons.1 hPw).1 a (by simp)
      have hAb : hz b0 < hz a := by rw [← hh]; exact ha0
      exact caseA n ih a0 b0 a b0 U [] [] R rfl (by simpa using hn) hS hR hh hRl hPw hQw hAb
    | cons b X =>
      rcases lt_trichotomy (hz a) (hz b) with hlt | heq | hgt
      · exact caseC n ih a0 b0 a b U X R (by simp at hn ⊢; omega) hS hR hh hRl hPw hQw hlt
      · exact flatStep n ih a0 b0 a b U X R (by simp at hn ⊢; omega) hS hR hh hRl hPw hQw heq
      · exact caseA n ih a0 b0 a b U (b :: X) (X ++ [b0]) R rfl (by simp at hn ⊢; omega) hS hR hh hRl
          hPw hQw hgt

theorem sweep : SweepStmt := by
  intro a0 b0 up down R hS hR hh hRl hPw hQw
  exact gen _ a0 b0 up down R rfl hS hR hh hRl hPw hQw


end Lean42.LemmaM
