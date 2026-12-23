/-
  Lemma M in normal position (`NormStmt`), from the four geometric results.
  The side 0..m of a shortest word is tilted so that its heights become strictly monotone on both slopes,
  swept down to the segment from its first to its last vertex, and that segment is replaced by a lattice geodesic.
-/
import L42.LemmaM.Defs

namespace Lean42.LemmaM
open Lean42 Lean42.Spec

theorem wpoly_eq_map (w : List ℕ) :
    wpoly w = (List.range w.length).map (fun t => usum (w.take t)) := by
  suffices h : ∀ (l : List ℕ) (v : Pt),
      ptwalk v l = (List.range l.length).map (fun t => v + usum (l.take t)) by
    simpa [wpoly] using h w 0
  intro l
  induction l with
  | nil => simp
  | cons d l ih =>
    intro v
    rw [ptwalk_cons, ih, List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map]
    simp [Function.comp_def, add_assoc]

theorem range_split {n m k : ℕ} (hk : k < m) (hm : m < n) :
    List.range n = 0 :: (List.range' 1 k ++ (List.range' (k + 1) (m - 1 - k) ++
      m :: List.range' (m + 1) (n - m - 1))) := by
  have e1 : m :: List.range' (m + 1) (n - m - 1) = List.range' m (n - m) := by
    rw [show n - m = (n - m - 1) + 1 by omega, List.range'_succ]; simp
  have e2 : List.range' (k + 1) (m - 1 - k) ++ List.range' m (n - m) = List.range' (k + 1) (n - 1 - k) := by
    have := List.range'_append_1 (s := k + 1) (m := m - 1 - k) (n := n - m)
    rw [show k + 1 + (m - 1 - k) = m by omega, show m - 1 - k + (n - m) = n - 1 - k by omega] at this
    exact this
  have e3 : List.range' 1 k ++ List.range' (k + 1) (n - 1 - k) = List.range' 1 (n - 1) := by
    have := List.range'_append_1 (s := 1) (m := k) (n := n - 1 - k)
    rw [show 1 + k = k + 1 by omega, show k + (n - 1 - k) = n - 1 by omega] at this
    exact this
  rw [e1, e2, e3, List.range_eq_range', show n = (n - 1) + 1 by omega, List.range'_succ]
  simp

/-- a function on points that takes prescribed values on the vertices -/
theorem exists_delta {n : ℕ} (V : ℕ → Pt) (η : ℕ → ℚ) (hη : ∀ t, 0 ≤ η t ∧ η t < 1 / 2)
    (hnd : ((List.range n).map V).Nodup) :
    ∃ δ : Pt → ℚ, (∀ v, 0 ≤ δ v ∧ δ v < 1 / 2) ∧ ∀ t, t < n → δ (V t) = η t := by
  classical
  have hinj : ∀ s t, s < n → t < n → V s = V t → s = t := by
    intro s t hs ht h
    exact List.inj_on_of_nodup_map hnd (List.mem_range.2 hs) (List.mem_range.2 ht) h
  refine ⟨fun v => if h : ∃ t, t < n ∧ V t = v then η h.choose else 0, ?_, ?_⟩
  · intro v
    dsimp only
    split
    · exact hη _
    · norm_num
  · intro t ht
    have h : ∃ s, s < n ∧ V s = V t := ⟨t, ht, rfl⟩
    dsimp only
    rw [dif_pos h, hinj _ _ h.choose_spec.1 ht h.choose_spec.2]

theorem hz_lift (δ : Pt → ℚ) (p : Pt) : hz (lift δ p) = hz p + δ p := by
  simp [hz, lift, e3_apply]

theorem lift_zero (δ : Pt → ℚ) (p : Pt) (h : δ p = 0) : lift δ p = p := by simp [lift, h]

theorem flatten (hS : SweepStmt) (hT : TiltSimpleStmt) (hE : TiltEquivStmt)
    {n m k : ℕ} (V : ℕ → Pt) (hL : LatPoly ((List.range n).map V)) (hk : k < m) (hm : m + 2 ≤ n)
    (h0 : hz (V 0) = 0) (hm0 : hz (V m) = 0)
    (hup : ∀ s t, s ≤ t → t ≤ k → hz (V s) ≤ hz (V t))
    (hdn : ∀ s t, k < s → s ≤ t → t ≤ m → hz (V t) ≤ hz (V s))
    (hlow : ∀ t, m < t → t < n → hz (V t) < 0) :
    Equiv ((List.range n).map V) (V 0 :: V m :: (List.range' (m + 1) (n - m - 1)).map V) := by
  have hmQ : (0 : ℚ) < 2 * (m + 1) := by positivity
  let η : ℕ → ℚ := fun t => if t ≤ k then t / (2 * (m + 1)) else ((m - t : ℕ) : ℚ) / (2 * (m + 1))
  have hη : ∀ t, 0 ≤ η t ∧ η t < 1 / 2 := by
    intro t
    have key : ∀ a : ℕ, a ≤ m → 0 ≤ (a : ℚ) / (2 * (m + 1)) ∧ (a : ℚ) / (2 * (m + 1)) < 1 / 2 := by
      intro a ha
      have ha' : (a : ℚ) ≤ m := by exact_mod_cast ha
      refine ⟨by positivity, ?_⟩
      rw [div_lt_iff₀ hmQ]; linarith
    simp only [η]
    split
    · exact key t (by omega)
    · exact key (m - t) (by omega)
  obtain ⟨δ, hδ, hδV⟩ := exists_delta V η hη hL.2.1
  have hsimp := hT _ δ hL hδ
  have heq := hE _ δ hL hδ
  have η0 : η 0 = 0 := by simp [η]
  have ηm : ∀ t, m ≤ t → η t = 0 := by
    intro t ht
    simp only [η]
    rw [if_neg (by omega), show m - t = 0 by omega]; simp
  have hz' : ∀ t, t < n → hz (lift δ (V t)) = hz (V t) + η t := by
    intro t ht; rw [hz_lift, hδV t ht]
  have hfix : ∀ t, t < n → η t = 0 → lift δ (V t) = V t := by
    intro t ht h; exact lift_zero _ _ (by rw [hδV t ht, h])
  have hrest : (List.range' (m + 1) (n - m - 1)).map (lift δ ∘ V) =
      (List.range' (m + 1) (n - m - 1)).map V := by
    apply List.map_congr_left
    intro t ht
    rw [List.mem_range'_1] at ht
    exact hfix t (by omega) (ηm t (by omega))
  have hsplit : ((List.range n).map V).map (lift δ) =
      V 0 :: ((List.range' 1 k).map (lift δ ∘ V) ++ ((List.range' (k + 1) (m - 1 - k)).map (lift δ ∘ V) ++
        V m :: (List.range' (m + 1) (n - m - 1)).map V)) := by
    rw [List.map_map, range_split hk (by omega : m < n)]
    simp only [List.map_cons, List.map_append, hrest]
    rw [Function.comp_apply, Function.comp_apply, hfix 0 (by omega) η0, hfix m (by omega) (ηm m le_rfl)]
  rw [hsplit] at hsimp heq
  refine heq.trans (hS _ _ _ _ _ hsimp ?_ (by rw [h0, hm0]) ?_ ?_ ?_).2
  · intro h
    have := congrArg List.length h
    simp at this; omega
  · intro x hx
    rw [List.mem_map] at hx
    obtain ⟨t, ht, rfl⟩ := hx
    rw [List.mem_range'_1] at ht
    rw [h0]; exact hlow t (by omega) (by omega)
  · have e : V 0 :: (List.range' 1 k).map (lift δ ∘ V) = (List.range' 0 (k + 1)).map (lift δ ∘ V) := by
      rw [List.range'_succ, List.map_cons, Function.comp_apply, hfix 0 (by omega) η0]
    rw [e, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := 0) (n := k + 1)).imp_of_mem ?_
    intro s t hs ht hst
    rw [List.mem_range'_1] at hs ht
    simp only [Function.comp_apply]
    rw [hz' s (by omega), hz' t (by omega)]
    have h1 := hup s t hst.le (by omega)
    have h2 : η s < η t := by
      simp only [η]
      rw [if_pos (by omega), if_pos (by omega)]
      have : (s : ℚ) < t := by exact_mod_cast hst
      exact div_lt_div_of_pos_right this hmQ
    linarith
  · have e : (List.range' (k + 1) (m - 1 - k)).map (lift δ ∘ V) ++ [V m] =
        (List.range' (k + 1) (m - k)).map (lift δ ∘ V) := by
      have := List.range'_append_1 (s := k + 1) (m := m - 1 - k) (n := 1)
      rw [show m - 1 - k + 1 = m - k by omega, show k + 1 + (m - 1 - k) = m by omega] at this
      rw [← this, List.map_append]
      simp [hfix m (by omega) (ηm m le_rfl)]
    rw [e, List.pairwise_map]
    refine (List.pairwise_lt_range' (s := k + 1) (n := m - k)).imp_of_mem ?_
    intro s t hs ht hst
    rw [List.mem_range'_1] at hs ht
    simp only [Function.comp_apply]
    rw [hz' s (by omega), hz' t (by omega)]
    have h1 := hdn s t (by omega) hst.le (by omega)
    have h2 : η t < η s := by
      simp only [η]
      rw [if_neg (by omega), if_neg (by omega)]
      have : ((m - t : ℕ) : ℚ) < ((m - s : ℕ) : ℚ) := by exact_mod_cast (by omega : m - t < m - s)
      exact div_lt_div_of_pos_right this hmQ
    linarith

/-- a horizontal vector is the displacement of a geodesic -/
theorem exists_ell (v : V3) (hz0 : v.z = 0) :
    ∃ i dx j dy, dx < 2 ∧ (dy = 2 ∨ dy = 3) ∧ usum (ell i dx j dy) = toPt v ∧
      ((i + j : ℕ) : ℤ) = |v.x| + |v.y| := by
  have hrep : ∀ (a d : ℕ), usum (List.replicate a d) = (a : ℚ) • upt d := by
    intro a d
    induction a with
    | zero => simp
    | succ a ih => rw [List.replicate_succ, usum_cons, ih]; push_cast; rw [add_smul, one_smul, add_comm]
  have hx : ∃ dx, dx < 2 ∧ ((v.x.natAbs : ℕ) : ℚ) • upt dx = ![(v.x : ℚ), 0, 0] := by
    rcases le_total 0 v.x with h | h
    · refine ⟨0, by omega, ?_⟩
      have : ((v.x.natAbs : ℕ) : ℚ) = v.x := by rw [Nat.cast_natAbs, abs_of_nonneg h]
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
    · refine ⟨1, by omega, ?_⟩
      have : ((v.x.natAbs : ℕ) : ℚ) = -v.x := by rw [Nat.cast_natAbs, abs_of_nonpos h]; push_cast; ring
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
  have hy : ∃ dy, (dy = 2 ∨ dy = 3) ∧ ((v.y.natAbs : ℕ) : ℚ) • upt dy = ![0, (v.y : ℚ), 0] := by
    rcases le_total 0 v.y with h | h
    · refine ⟨2, by omega, ?_⟩
      have : ((v.y.natAbs : ℕ) : ℚ) = v.y := by rw [Nat.cast_natAbs, abs_of_nonneg h]
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
    · refine ⟨3, by omega, ?_⟩
      have : ((v.y.natAbs : ℕ) : ℚ) = -v.y := by rw [Nat.cast_natAbs, abs_of_nonpos h]; push_cast; ring
      rw [this]; ext i; fin_cases i <;> simp [upt, toPt, unit]
  obtain ⟨dx, h1, h2⟩ := hx
  obtain ⟨dy, h3, h4⟩ := hy
  refine ⟨v.x.natAbs, dx, v.y.natAbs, dy, h1, h3, ?_, by push_cast; simp⟩
  unfold ell
  rw [usum_append, hrep, hrep, h2, h4]
  ext i; fin_cases i <;> simp [toPt, hz0]

/-- a walk is at least as long as the distance between its ends -/
theorem usum_dist (s : List ℕ) (hs : ∀ d ∈ s, d < 6) : |usum s 0| + |usum s 1| ≤ s.length := by
  induction s with
  | nil => simp
  | cons d s ih =>
    have h := ih fun e he => hs e (by simp [he])
    have hd : |upt d 0| + |upt d 1| ≤ 1 := by
      have : d < 6 := hs d (by simp)
      interval_cases d <;> simp [upt, toPt, unit]
    simp only [usum_cons, Pi.add_apply, List.length_cons]
    push_cast
    have a := abs_add_le (upt d 0) (usum s 0)
    have b := abs_add_le (upt d 1) (usum s 1)
    linarith

theorem norm (hS : SweepStmt) (hT : TiltSimpleStmt) (hE : TiltEquivStmt) (hG : GeodesicStmt) :
    NormStmt := by
  intro P s r hw hr hm0 hpos hneg k hk hup hdn
  obtain ⟨⟨hpoly, f, hf, hEq⟩, hmin⟩ := hw
  set w := s ++ r with hwdef
  have hlen : w.length = s.length + r.length := by simp [hwdef]
  have hL := latPoly_wpoly hpoly
  obtain ⟨h4, h6, hc, hnd⟩ := (isPolygon_iff w).1 hpoly
  rcases Nat.eq_zero_or_pos s.length with h0 | hspos
  · have : vtx w 0 = 0 := toPt_inj (by rw [toPt_vtx w 0 (by omega)]; simp [toPt_zero])
    rw [h0, this]; rfl
  set V : ℕ → Pt := fun t => usum (w.take t) with hV
  have hVt : ∀ t, t ≤ w.length → V t = toPt (vtx w t) := fun t ht => (toPt_vtx w t ht).symm
  have hzV : ∀ t, t ≤ w.length → hz (V t) = ((vtx w t).z : ℚ) := by
    intro t ht; rw [hVt t ht]; simp [hz, toPt]
  have hB : V s.length = usum s := by simp [hV, hwdef]
  have hV0 : V 0 = 0 := by simp [hV]
  have hw' : wpoly w = (List.range w.length).map V := wpoly_eq_map w
  -- monotone slopes
  have up' : ∀ a b, a ≤ b → b ≤ k → (vtx w a).z ≤ (vtx w b).z := by
    intro a b hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b _ ih => intro hb; exact (ih (by omega)).trans (hup b (by omega))
  have dn' : ∀ a b, k ≤ a → a ≤ b → b ≤ s.length → (vtx w b).z ≤ (vtx w a).z := by
    intro a b ha hab
    induction b, hab using Nat.le_induction with
    | base => intro _; exact le_rfl
    | succ b hb' ih => intro hb; exact (hdn b (by omega) (by omega)).trans (ih (by omega))
  -- everything between the ends is swept away
  have hflat : Equiv (wpoly w) (V 0 :: V s.length ::
      (List.range' (s.length + 1) (w.length - s.length - 1)).map V) := by
    rw [hw'] at hL ⊢
    refine flatten hS hT hE (k := min k (s.length - 1)) V hL (by omega) (by omega) ?_ ?_ ?_ ?_ ?_
    · rw [hV0]; rfl
    · rw [hzV _ (by omega), hm0]; simp
    · intro a b hab hb
      rw [hzV _ (by omega), hzV _ (by omega)]
      exact_mod_cast up' a b hab (by omega)
    · intro a b ha hab hb
      rw [hzV _ (by omega), hzV _ (by omega)]
      by_cases hka : k ≤ a
      · exact_mod_cast dn' a b hka hab hb
      · omega
    · intro t h1 h2
      rw [hzV _ (by omega)]
      exact_mod_cast hneg t h1 h2
  -- the lower part, as a walk
  have hsplit : wpoly w = ptwalk 0 s ++ ptwalk (usum s) r := by
    rw [hwdef]; unfold wpoly; rw [ptwalk_append, zero_add]
  have hrwalk : ptwalk (usum s) r =
      V s.length :: (List.range' (s.length + 1) (w.length - s.length - 1)).map V := by
    have h1 : ptwalk (usum s) r = (wpoly w).drop s.length := by
      rw [hsplit, List.drop_append_of_le_length (by rw [ptwalk_length])]
      rw [List.drop_eq_nil_of_le (by rw [ptwalk_length]), List.nil_append]
    rw [h1, hw', ← List.map_drop, List.range_eq_range', List.drop_range']
    rw [show w.length - s.length = (w.length - s.length - 1) + 1 by omega, List.range'_succ]
    simp
  obtain ⟨i, dx, j, dy, hdx, hdy, hsum, hdist⟩ := exists_ell (vtx w s.length) hm0
  rw [← hVt _ (by omega), hB] at hsum
  have hBne : usum s ≠ 0 := by
    intro h
    have : (0 : ℕ) = s.length := List.inj_on_of_nodup_map (by rw [← hw']; exact hnd)
      (List.mem_range.2 (by omega : 0 < w.length)) (List.mem_range.2 (by omega : s.length < w.length))
      (by rw [hV0, hB, h])
    omega
  have hij : 1 ≤ i + j := by
    by_contra h
    have hi : i = 0 := by omega
    have hj : j = 0 := by omega
    subst hi hj
    exact hBne (by rw [← hsum]; simp [ell])
  have hrnd : (ptwalk (usum s) r).Nodup := by
    rw [hsplit] at hnd; exact hnd.of_append_right
  obtain ⟨hgp, hgE⟩ := hG i dx j dy r hdx hdy hij hr (fun d hd => h6 d (by simp [hwdef, hd]))
    (by rw [hsum, ← usum_append]; exact hc) (by rw [hsum]; exact hrnd) (by
      rw [hsum, hrwalk]
      intro x hx
      rw [List.tail_cons, List.mem_map] at hx
      obtain ⟨t, ht, rfl⟩ := hx
      rw [List.mem_range'_1] at ht
      rw [hzV _ (by omega)]
      exact_mod_cast hneg t (by omega) (by omega))
  rw [hsum, hrwalk, ← hV0] at hgE
  have hle := hmin _ ⟨hgp, f, hf, (hgE.trans hflat.symm).trans hEq⟩
  have hge := usum_dist s fun d hd => h6 d (by simp [hwdef, hd])
  rw [← hB, hVt _ (by omega)] at hge
  have hge' : |(vtx w s.length).x| + |(vtx w s.length).y| ≤ (s.length : ℤ) := by
    simp only [toPt, Matrix.cons_val_zero, Matrix.cons_val_one] at hge
    exact_mod_cast hge
  rw [hlen] at hle
  simp only [ell, List.length_append, List.length_replicate] at hle
  omega

end Lean42.LemmaM
