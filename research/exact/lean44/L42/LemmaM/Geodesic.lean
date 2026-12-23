import L42.LemmaM.Defs
import Lean42.Words

namespace Lean42.LemmaM
open Lean42 Lean42.Spec

theorem hz_def (x : Pt) : hz x = x 2 := rfl

theorem pairOK_symm {e e' : Pt × Pt} (h : PairOK e e') : PairOK e' e := by
  intro x hx hx'
  obtain ⟨h1, h2⟩ := h x hx' hx
  exact ⟨h2, h1⟩

theorem seg_split {p q t x : Pt} (hq : q ∈ seg p t) (hx : x ∈ seg p t) :
    x ∈ seg p q ∨ x ∈ seg q t := by
  obtain ⟨r, hr0, hr1, rfl⟩ := mem_seg.1 hq
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  by_cases h : s ≤ r
  · left
    rcases eq_or_lt_of_le hr0 with hr | hr
    · have hs : s = 0 := by linarith
      subst hs
      rw [mem_seg]; exact ⟨0, le_refl _, zero_le_one, by simp [← hr]⟩
    · rw [mem_seg]
      refine ⟨s / r, by positivity, by rw [div_le_one hr]; exact h, ?_⟩
      rw [add_sub_cancel_left, smul_smul, div_mul_cancel₀ s hr.ne']
  · right
    push_neg at h
    have hr1' : r < 1 := lt_of_lt_of_le h hs1
    rw [mem_seg]
    refine ⟨(s - r) / (1 - r), by apply div_nonneg <;> linarith, ?_, ?_⟩
    · rw [div_le_one (by linarith)]; linarith
    · have e1 : t - (p + r • (t - p)) = (1 - r) • (t - p) := by module
      rw [e1, smul_smul, div_mul_cancel₀ (s - r) (by linarith : (1 - r) ≠ 0)]
      module

theorem tri_flat_sub {p t q : Pt} (hq : q ∈ seg p t) : tri p t q ⊆ seg p t := by
  unfold tri
  apply convexHull_min _ (convex_convexHull ℚ _)
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy
  rcases hy with rfl | rfl | rfl
  · exact left_mem_seg _ _
  · exact right_mem_seg _ _
  · exact hq

theorem tri_zero {p t q x : Pt} (hp : hz p = 0) (ht : hz t = 0) (hq : hz q = 0)
    (hx : x ∈ tri p t q) : hz x = 0 := by
  obtain ⟨u, v, hu, hv, huv, rfl⟩ := mem_tri.1 hx
  simp only [hz_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
  rw [hp, ht, hq]; ring

theorem seg_zero {p t x : Pt} (hp : hz p = 0) (ht : hz t = 0) (hx : x ∈ seg p t) :
    hz x = 0 := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  simp only [hz_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at *
  rw [hp, ht]; ring

/-- the consecutive pairs of `t :: (X ++ [p])` (the edges of `p :: t :: X` after its first edge) -/
theorem chain_ends_mem {p t : Pt} {X : List Pt} {e : Pt × Pt}
    (he : e ∈ chain (t :: (X ++ [p]))) : e.1 ∈ t :: (X ++ [p]) ∧ e.2 ∈ t :: (X ++ [p]) :=
  chain_mem _ he

theorem zE {p t : Pt} {X : List Pt} (hX : X ≠ []) (hXz : ∀ x ∈ X, hz x < 0) :
    ∀ e ∈ chain (t :: (X ++ [p])), hz e.1 < 0 ∨ hz e.2 < 0 := by
  obtain ⟨x0, X', rfl⟩ := List.exists_cons_of_ne_nil hX
  intro e he
  simp only [List.cons_append] at he
  rw [chain_cons_cons] at he
  rcases List.mem_cons.1 he with rfl | he'
  · right; exact hXz _ (by simp)
  · left
    have h1 : e.1 ∈ (chain (x0 :: (X' ++ [p]))).map Prod.fst := List.mem_map_of_mem he'
    rw [chain_fst] at h1
    have h2 : x0 :: (X' ++ [p]) = (x0 :: X') ++ [p] := by simp
    rw [h2, List.dropLast_concat] at h1
    rcases List.mem_cons.1 h1 with h | h
    · rw [h]; exact hXz _ (by simp)
    · exact hXz _ (by simp [h])

theorem neg_comb (u v s : ℚ) (hu : u < 0) (hv : v < 0) (hs0 : 0 ≤ s) (hs1 : s ≤ 1) :
    u + s * (v - u) ≠ 0 := by
  rcases le_total u v with h | h
  · nlinarith [mul_nonneg (sub_nonneg.2 hs1) (sub_nonneg.2 h)]
  · nlinarith [mul_nonneg hs0 (sub_nonneg.2 h)]

theorem zEnd {u v x : Pt} (hu : hz u ≤ 0) (hv : hz v ≤ 0) (huv : hz u < 0 ∨ hz v < 0)
    (hx : x ∈ seg u v) (hz0 : hz x = 0) : (hz u = 0 ∧ x = u) ∨ (hz v = 0 ∧ x = v) := by
  obtain ⟨s, hs0, hs1, rfl⟩ := mem_seg.1 hx
  simp only [hz_def, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hz0 hu hv huv ⊢
  rcases huv with h | h
  · have hv0 : v 2 = 0 := by
      rcases lt_or_eq_of_le hv with h' | h'
      · exact absurd hz0 (neg_comb _ _ _ h h' hs0 hs1)
      · exact h'
    right
    refine ⟨hv0, ?_⟩
    have hs : s = 1 := by
      rw [hv0] at hz0
      have : (1 - s) * u 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · linarith
      · exact absurd h1 h.ne
    subst hs; ext i; simp
  · have hu0 : u 2 = 0 := by
      rcases lt_or_eq_of_le hu with h' | h'
      · exact absurd hz0 (neg_comb _ _ _ h' h hs0 hs1)
      · exact h'
    left
    refine ⟨hu0, ?_⟩
    have hs : s = 0 := by
      rw [hu0] at hz0
      have : s * v 2 = 0 := by linarith
      rcases mul_eq_zero.1 this with h1 | h1
      · exact h1
      · exact absurd h1 h.ne
    subst hs; ext i; simp

theorem mem_zero_pt {p t : Pt} {X : List Pt} (hXz : ∀ x ∈ X, hz x < 0)
    {u : Pt} (hu : u ∈ t :: (X ++ [p])) (hz0 : hz u = 0) : u = t ∨ u = p := by
  rcases List.mem_cons.1 hu with h | h
  · exact Or.inl h
  · rcases List.mem_append.1 h with h' | h'
    · exact absurd hz0 (ne_of_lt (hXz _ h'))
    · rw [List.mem_singleton.1 h']; exact Or.inr rfl

theorem edges_cons3 (p q t : Pt) (X : List Pt) :
    edges (p :: q :: t :: X) = (p, q) :: (q, t) :: chain (t :: (X ++ [p])) := by
  rw [edges_cons_cons]; simp [chain_cons_cons]

theorem edges_cons2 (p t : Pt) (X : List Pt) :
    edges (p :: t :: X) = (p, t) :: chain (t :: (X ++ [p])) := by
  rw [edges_cons_cons]

theorem pairOK_pt_of_flat {p q t : Pt} {X : List Pt} (hpair : ∀ e ∈ edges (p :: q :: t :: X),
    ∀ e' ∈ edges (p :: q :: t :: X), e ≠ e' → PairOK e e') (hq : q ∈ seg p t)
    (hqL : q ∉ t :: (X ++ [p])) :
    ∀ e ∈ chain (t :: (X ++ [p])), PairOK (p, t) e := by
  intro e he x hx hx'
  simp only at hx
  have hq' : ∀ y, y ∈ chain (t :: (X ++ [p])) → y.1 ≠ q ∧ y.2 ≠ q := by
    intro y hy
    obtain ⟨h1, h2⟩ := chain_ends_mem hy
    exact ⟨fun h => hqL (h ▸ h1), fun h => hqL (h ▸ h2)⟩
  have hmem : (p, q) ∈ edges (p :: q :: t :: X) := by
    rw [edges_cons3]; simp
  have hmem2 : (q, t) ∈ edges (p :: q :: t :: X) := by
    rw [edges_cons3]; simp
  have heE : e ∈ edges (p :: q :: t :: X) := by
    rw [edges_cons3]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  rcases seg_split hq hx with h | h
  · have hne : (p, q) ≠ e := fun h' => (hq' e he).2 (by rw [← h'])
    obtain ⟨h1, h2⟩ := hpair (p, q) hmem e heE hne x h hx'
    dsimp only at h1 h2
    rcases h1 with h1 | h1
    · exact ⟨Or.inl h1, h2⟩
    · exfalso
      rcases h2 with h2 | h2
      · exact (hq' e he).1 (h2.symm.trans h1)
      · exact (hq' e he).2 (h2.symm.trans h1)
  · have hne : (q, t) ≠ e := fun h' => (hq' e he).1 (by rw [← h'])
    obtain ⟨h1, h2⟩ := hpair (q, t) hmem2 e heE hne x h hx'
    dsimp only at h1 h2
    rcases h1 with h1 | h1
    · exfalso
      rcases h2 with h2 | h2
      · exact (hq' e he).1 (h2.symm.trans h1)
      · exact (hq' e he).2 (h2.symm.trans h1)
    · exact ⟨Or.inr h1, h2⟩

theorem flat_step {p q t : Pt} {X : List Pt} (hS : Simple (p :: q :: t :: X))
    (hq : q ∈ seg p t) (hX : X ≠ []) :
    Simple (p :: t :: X) ∧ Equiv (p :: q :: t :: X) (p :: t :: X) := by
  obtain ⟨x0, X', rfl⟩ := List.exists_cons_of_ne_nil hX
  have hS' := hS
  obtain ⟨h3, hnd, hpair⟩ := hS
  have hqL : q ∉ t :: (x0 :: X' ++ [p]) := by
    intro h
    simp only [List.nodup_cons, List.mem_cons, List.mem_append, not_or, List.mem_singleton] at h hnd
    tauto
  have eQ := edges_cons3 p q t (x0 :: X')
  have eP := edges_cons2 p t (x0 :: X')
  have hsub : (p :: t :: x0 :: X').Nodup := List.Nodup.sublist (by simp) hnd
  have hSP : Simple (p :: t :: x0 :: X') := by
    refine ⟨by simp, hsub, ?_⟩
    intro e he e' he' hne
    rw [eP] at he he'
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · exact absurd rfl hne
    · exact pairOK_pt_of_flat hpair hq hqL e' he'
    · exact pairOK_symm (pairOK_pt_of_flat hpair hq hqL e he)
    · have h1 : e ∈ edges (p :: q :: t :: x0 :: X') := by
        rw [eQ]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      have h2 : e' ∈ edges (p :: q :: t :: x0 :: X') := by
        rw [eQ]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')
      exact hpair e h1 e' h2 hne
  refine ⟨hSP, ?_⟩
  have hD : DeltaMove (p :: t :: x0 :: X') (p :: q :: t :: x0 :: X') := by
    refine ⟨p, t, q, x0 :: X', rfl, rfl, hSP, hS', ?_⟩
    ext x
    constructor
    · rintro ⟨hx1, _⟩; exact tri_flat_sub hq hx1
    · intro hx
      exact ⟨seg_subset_tri_ab p t q hx, ⟨(p, t), by rw [eP]; simp, hx⟩⟩
  exact (Equiv.of_delta hD).symm

theorem hz_le_list {p t : Pt} {X : List Pt} (hp : hz p = 0) (ht : hz t = 0)
    (hXz : ∀ x ∈ X, hz x < 0) : ∀ y ∈ t :: (X ++ [p]), hz y ≤ 0 := by
  intro y hy
  rcases List.mem_cons.1 hy with h | h
  · rw [h, ht]
  · rcases List.mem_append.1 h with h' | h'
    · exact (hXz _ h').le
    · rw [List.mem_singleton.1 h', hp]

theorem corner_step {p q t : Pt} {X : List Pt} (hS : Simple (p :: q :: t :: X))
    (hp : hz p = 0) (hq : hz q = 0) (ht : hz t = 0) (hXz : ∀ x ∈ X, hz x < 0)
    (hX : X ≠ []) :
    Simple (p :: t :: X) ∧ Equiv (p :: q :: t :: X) (p :: t :: X) := by
  obtain ⟨x0, X', rfl⟩ := List.exists_cons_of_ne_nil hX
  have hS' := hS
  obtain ⟨h3, hnd, hpair⟩ := hS
  have eQ := edges_cons3 p q t (x0 :: X')
  have eP := edges_cons2 p t (x0 :: X')
  have hsub : (p :: t :: x0 :: X').Nodup := List.Nodup.sublist (by simp) hnd
  have hle := hz_le_list hp ht hXz
  -- every point of an edge of E with zero height is p or t
  have hEzero : ∀ e ∈ chain (t :: (x0 :: X' ++ [p])), ∀ x, x ∈ seg e.1 e.2 → hz x = 0 →
      (x = p ∨ x = t) ∧ (x = e.1 ∨ x = e.2) := by
    intro e he x hx hz0
    have hu := hle e.1 (chain_ends_mem he).1
    have hv := hle e.2 (chain_ends_mem he).2
    rcases zEnd hu hv (zE (by simp) hXz e he) hx hz0 with ⟨h1, h1'⟩ | ⟨h2, h2'⟩
    · rcases mem_zero_pt hXz (chain_ends_mem he).1 h1 with h | h
      · exact ⟨Or.inr (h1'.trans h), Or.inl h1'⟩
      · exact ⟨Or.inl (h1'.trans h), Or.inl h1'⟩
    · rcases mem_zero_pt hXz (chain_ends_mem he).2 h2 with h | h
      · exact ⟨Or.inr (h2'.trans h), Or.inr h2'⟩
      · exact ⟨Or.inl (h2'.trans h), Or.inr h2'⟩
  have hSP : Simple (p :: t :: x0 :: X') := by
    refine ⟨by simp, List.Nodup.sublist (by simp) hnd, ?_⟩
    intro e he e' he' hne
    rw [eP] at he he'
    rcases List.mem_cons.1 he with rfl | he <;> rcases List.mem_cons.1 he' with rfl | he'
    · exact absurd rfl hne
    · intro x hx hx'
      exact hEzero e' he' x hx' (seg_zero hp ht hx)
    · exact pairOK_symm (fun x hx hx' => hEzero e he x hx' (seg_zero hp ht hx))
    · have h1 : e ∈ edges (p :: q :: t :: x0 :: X') := by
        rw [eQ]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
      have h2 : e' ∈ edges (p :: q :: t :: x0 :: X') := by
        rw [eQ]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he')
      exact hpair e h1 e' h2 hne
  refine ⟨hSP, ?_⟩
  have hD : DeltaMove (p :: t :: x0 :: X') (p :: q :: t :: x0 :: X') := by
    refine ⟨p, t, q, x0 :: X', rfl, rfl, hSP, hS', ?_⟩
    ext x
    constructor
    · rintro ⟨hx1, hx2⟩
      have hz0 := tri_zero hp ht hq hx1
      obtain ⟨e, he, hxe⟩ := hx2
      rw [eP] at he
      rcases List.mem_cons.1 he with rfl | he
      · exact hxe
      · rcases (hEzero e he x hxe hz0).1 with h | h
        · rw [h]; exact left_mem_seg _ _
        · rw [h]; exact right_mem_seg _ _
    · intro hx
      exact ⟨seg_subset_tri_ab p t q hx, ⟨(p, t), by rw [eP]; simp, hx⟩⟩
  exact (Equiv.of_delta hD).symm

theorem simple_rotate1 {L : List Pt} (h : Simple L) : Simple (L.rotate 1) := by
  obtain ⟨h3, hnd, hp⟩ := h
  refine ⟨by simpa using h3, (List.nodup_rotate).2 hnd, ?_⟩
  intro e he e' he' hne
  exact hp e ((mem_edges_rotate).1 he) e' ((mem_edges_rotate).1 he') hne

theorem run_claim (p : Pt) (d : ℕ) : ∀ (m k : ℕ) (S : List ℕ) (Tp : List Pt), 2 ≤ S.length →
    Simple (p :: (ptwalk (p + (k : ℚ) • upt d) (List.replicate m d ++ S) ++ Tp)) →
    Simple (p :: (ptwalk (p + ((k + m : ℕ) : ℚ) • upt d) S ++ Tp)) ∧
    Equiv (p :: (ptwalk (p + (k : ℚ) • upt d) (List.replicate m d ++ S) ++ Tp))
          (p :: (ptwalk (p + ((k + m : ℕ) : ℚ) • upt d) S ++ Tp)) := by
  intro m
  induction m with
  | zero =>
    intro k S Tp hS hSimp
    simp only [List.replicate_zero, List.nil_append, Nat.add_zero] at hSimp ⊢
    exact ⟨hSimp, Equiv.refl _⟩
  | succ m ih =>
    intro k S Tp hS hSimp
    have hLlen : (List.replicate m d ++ S).length = m + S.length := by simp
    have hLne : List.replicate m d ++ S ≠ [] := by
      intro h; rw [h] at hLlen; simp at hLlen; omega
    obtain ⟨l0, L1, hL⟩ := List.exists_cons_of_ne_nil hLne
    have hL1len : L1.length = m + S.length - 1 := by
      have := congrArg List.length hL; simp at this; omega
    obtain ⟨t, ht⟩ : ∃ t : Pt, t = p + (((k + 1 : ℕ)) : ℚ) • upt d := ⟨_, rfl⟩
    obtain ⟨q, hqdef⟩ : ∃ q : Pt, q = p + (k : ℚ) • upt d := ⟨_, rfl⟩
    have hqt : q + upt d = t := by
      rw [hqdef, ht]; push_cast; module
    have hW : ptwalk q (List.replicate (m + 1) d ++ S) = q :: t :: ptwalk (t + upt l0) L1 := by
      rw [List.replicate_succ, List.cons_append, hL, ptwalk_cons, ptwalk_cons, hqt]
    have hpos : 0 < L1.length := by omega
    have hX : ptwalk (t + upt l0) L1 ++ Tp ≠ [] := by
      intro h
      have := congrArg List.length h
      simp only [List.length_append, ptwalk_length, List.length_nil] at this
      omega
    have hq_seg : q ∈ seg p t := by
      rw [mem_seg]
      refine ⟨(k : ℚ) / ((k : ℚ) + 1), by positivity, ?_, ?_⟩
      · rw [div_le_one (by positivity)]; linarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)]
      · have ht' : t - p = ((k : ℚ) + 1) • upt d := by rw [ht]; push_cast; module
        rw [ht', smul_smul, div_mul_cancel₀ _ (by positivity), hqdef]
    have hSimp' : Simple (p :: q :: t :: (ptwalk (t + upt l0) L1 ++ Tp)) := by
      have := hSimp; rw [← hqdef, hW] at this; simpa using this
    obtain ⟨hFS, hFE⟩ := flat_step hSimp' hq_seg hX
    have hTX : ptwalk t (List.replicate m d ++ S) ++ Tp = t :: (ptwalk (t + upt l0) L1 ++ Tp) := by
      rw [hL, ptwalk_cons]; simp
    have eB : p :: t :: (ptwalk (t + upt l0) L1 ++ Tp) = p :: (ptwalk t (List.replicate m d ++ S) ++ Tp) := by
      rw [hTX]
    have eA : p :: (ptwalk (p + (k : ℚ) • upt d) (List.replicate (m + 1) d ++ S) ++ Tp) =
        p :: q :: t :: (ptwalk (t + upt l0) L1 ++ Tp) := by
      rw [← hqdef, hW]; simp only [List.cons_append]
    have hIHprem : Simple (p :: (ptwalk (p + ((k + 1 : ℕ) : ℚ) • upt d) (List.replicate m d ++ S) ++ Tp)) := by
      rw [← ht, hTX]; exact hFS
    obtain ⟨hIHS, hIHE⟩ := ih (k + 1) S Tp hS hIHprem
    rw [← ht] at hIHE
    have hk : k + (m + 1) = k + 1 + m := by omega
    rw [hk, eA]
    refine ⟨hIHS, ?_⟩
    refine hFE.trans ?_
    rw [eB]
    exact hIHE

theorem simple_rotate_iff (L : List Pt) : Simple (L.rotate 1) ↔ Simple L := by
  constructor
  · rintro ⟨h3, hnd, hp⟩
    exact ⟨by simpa using h3, (List.nodup_rotate).1 hnd,
      fun e he e' he' hne => hp e (mem_edges_rotate.2 he) e' (mem_edges_rotate.2 he') hne⟩
  · rintro ⟨h3, hnd, hp⟩
    exact ⟨by simpa using h3, (List.nodup_rotate).2 hnd,
      fun e he e' he' hne => hp e (mem_edges_rotate.1 he) e' (mem_edges_rotate.1 he') hne⟩

theorem usum_rep (d m : ℕ) : usum (List.replicate m d) = ((m : ℕ) : ℚ) • upt d := by
  induction m with
  | zero => simp
  | succ m ih => rw [List.replicate_succ, usum_cons, ih]; push_cast; module

/-- the potential `FP a b`: a linear functional that grows by one along each letter -/
def FP (a b : ℚ) (x : Pt) : ℚ := a * x 0 + b * x 1

theorem FP_add (a b : ℚ) (x y : Pt) : FP a b (x + y) = FP a b x + FP a b y := by
  simp only [FP, Pi.add_apply]; ring

theorem FP_zero (a b : ℚ) : FP a b 0 = 0 := by simp [FP]

theorem ptwalk_FP_ge (a b : ℚ) : ∀ (L : List ℕ) (w : Pt), (∀ d ∈ L, FP a b (upt d) = 1) →
    ∀ x ∈ ptwalk w L, FP a b w ≤ FP a b x := by
  intro L
  induction L with
  | nil => intro w _ x hx; simp at hx
  | cons d L ih =>
    intro w hd x hx
    rw [ptwalk_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · exact le_refl _
    · have h1 := ih (w + upt d) (fun e he => hd e (List.mem_cons_of_mem _ he)) x hx
      rw [FP_add, hd d (List.mem_cons_self)] at h1
      linarith

theorem ptwalk_FP_lt (a b : ℚ) : ∀ (L : List ℕ) (w : Pt), (∀ d ∈ L, FP a b (upt d) = 1) →
    ∀ x ∈ ptwalk w L, FP a b x < FP a b w + L.length := by
  intro L
  induction L with
  | nil => intro w _ x hx; simp at hx
  | cons d L ih =>
    intro w hd x hx
    rw [ptwalk_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · simp only [List.length_cons]; push_cast; linarith
    · have h1 := ih (w + upt d) (fun e he => hd e (List.mem_cons_of_mem _ he)) x hx
      rw [FP_add, hd d (List.mem_cons_self)] at h1
      simp only [List.length_cons]; push_cast; linarith

theorem ptwalk_FP_nodup (a b : ℚ) : ∀ (L : List ℕ) (w : Pt), (∀ d ∈ L, FP a b (upt d) = 1) →
    (ptwalk w L).Nodup := by
  intro L
  induction L with
  | nil => intro w _; simp
  | cons d L ih =>
    intro w hd
    rw [ptwalk_cons, List.nodup_cons]
    constructor
    · intro hmem
      have h1 := ptwalk_FP_ge a b L (w + upt d) (fun e he => hd e (List.mem_cons_of_mem _ he)) w hmem
      rw [FP_add, hd d (List.mem_cons_self)] at h1
      linarith
    · exact ih (w + upt d) (fun e he => hd e (List.mem_cons_of_mem _ he))

theorem usum_FP (a b : ℚ) : ∀ (L : List ℕ), (∀ d ∈ L, FP a b (upt d) = 1) →
    FP a b (usum L) = (L.length : ℚ) := by
  intro L
  induction L with
  | nil => intro _; simp [FP_zero]
  | cons d L ih =>
    intro hd
    rw [usum_cons, FP_add, hd d (List.mem_cons_self), ih (fun e he => hd e (List.mem_cons_of_mem _ he))]
    simp; ring

theorem hz_upt {d : ℕ} (hd : d < 4) : hz (upt d) = 0 := by
  interval_cases d <;> simp [upt, toPt, unit, hz]

theorem hz_ptwalk (w : Pt) : ∀ (L : List ℕ), (∀ d ∈ L, d < 4) →
    ∀ x ∈ ptwalk w L, hz x = hz w := by
  intro L
  induction L generalizing w with
  | nil => intro _ x hx; simp at hx
  | cons d L ih =>
    intro hd x hx
    rw [ptwalk_cons, List.mem_cons] at hx
    rcases hx with rfl | hx
    · rfl
    · have h2 : upt d 2 = 0 := hz_upt (hd d List.mem_cons_self)
      rw [ih (w + upt d) (fun e he => hd e (List.mem_cons_of_mem _ he)) x hx]
      simp [hz, h2]

theorem hz_usum (L : List ℕ) (hL : ∀ d ∈ L, d < 4) : hz (usum L) = 0 := by
  induction L with
  | nil => simp [hz]
  | cons d L ih =>
    rw [usum_cons]
    have h1 := ih (fun e he => hL e (List.mem_cons_of_mem _ he))
    have h2 := hz_upt (hL d List.mem_cons_self)
    simp only [hz, Pi.add_apply] at h1 h2 ⊢
    rw [h1, h2]; ring

/-- a run from `p` with `m + 1` letters `d`, then the rest `S`: one walk is Equiv to the walk with
    the run shortened to its end point -/
theorem walk_claim (p : Pt) (d m : ℕ) (S : List ℕ) (hS : 2 ≤ S.length)
    (hW : Simple (ptwalk p (List.replicate (m + 1) d ++ S))) :
    Simple (p :: ptwalk (p + usum (List.replicate (m + 1) d)) S) ∧
    Equiv (ptwalk p (List.replicate (m + 1) d ++ S)) (p :: ptwalk (p + usum (List.replicate (m + 1) d)) S) := by
  have hshape : ptwalk p (List.replicate (m + 1) d ++ S) = p :: ptwalk (p + upt d) (List.replicate m d ++ S) := by
    rw [List.replicate_succ, List.cons_append, ptwalk_cons]
  have hW' : Simple (p :: (ptwalk (p + ((1 : ℕ) : ℚ) • upt d) (List.replicate m d ++ S) ++ [])) := by
    rw [hshape] at hW; simpa using hW
  obtain ⟨h1, h2⟩ := run_claim p d m 1 S [] hS hW'
  have hu : usum (List.replicate (m + 1) d) = ((m + 1 : ℕ) : ℚ) • upt d := usum_rep _ _
  have hk : (1 + m) = m + 1 := by omega
  rw [hu, hshape]
  simp only [List.append_nil, Nat.cast_one, one_smul] at h1 h2
  rw [hk] at h1 h2
  exact ⟨h1, h2⟩

theorem hz_add' (x y : Pt) : hz (x + y) = hz x + hz y := by simp [hz]

theorem hz_upt0 : hz (upt 0) = 0 := by simp [hz, upt, toPt, unit]
theorem hz_upt1 : hz (upt 1) = 0 := by simp [hz, upt, toPt, unit]
theorem hz_upt2 : hz (upt 2) = 0 := by simp [hz, upt, toPt, unit]
theorem hz_upt3 : hz (upt 3) = 0 := by simp [hz, upt, toPt, unit]
theorem hz_upt4 : hz (upt 4) = 1 := by simp [hz, upt, toPt, unit]
theorem hz_upt5 : hz (upt 5) = -1 := by simp [hz, upt, toPt, unit]

theorem upt_hz_neg {d : ℕ} (hd : d < 6) (h : hz (upt d) < 0) : d = 5 := by
  interval_cases d <;> first | rfl | (simp only [hz_upt0, hz_upt1, hz_upt2, hz_upt3, hz_upt4, hz_upt5] at h; norm_num at h)

theorem upt_hz_pos {d : ℕ} (hd : d < 6) (h : hz (upt d) = 1) : d = 4 := by
  interval_cases d <;> first | rfl | (simp only [hz_upt0, hz_upt1, hz_upt2, hz_upt3, hz_upt4, hz_upt5] at h; norm_num at h)

theorem upt_sum_rev : upt 5 + upt 4 = 0 := by
  ext k; fin_cases k <;> simp [upt, toPt, unit]

theorem ell_mem {i dx j dy d : ℕ} (hd : d ∈ List.replicate i dx ++ List.replicate j dy) :
    d = dx ∨ d = dy := by
  rcases List.mem_append.1 hd with h | h
  · exact Or.inl (List.mem_replicate.1 h).2
  · exact Or.inr (List.mem_replicate.1 h).2

theorem rot1_cons (a : Pt) (L : List Pt) : (a :: L).rotate 1 = L ++ [a] := by
  rw [List.rotate_cons_succ, List.rotate_zero]

theorem geodesic_core (i dx j dy : ℕ) (r : List ℕ) (hdx : dx < 2) (hdy : dy = 2 ∨ dy = 3)
    (hij : 1 ≤ i + j) (hr : 2 ≤ r.length) (hr6 : ∀ d ∈ r, d < 6)
    (hsum : usum (List.replicate i dx ++ List.replicate j dy) + usum r = 0)
    (hnd : (ptwalk (usum (List.replicate i dx ++ List.replicate j dy)) r).Nodup)
    (hneg : ∀ x ∈ (ptwalk (usum (List.replicate i dx ++ List.replicate j dy)) r).tail, hz x < 0) :
    IsPolygon (List.replicate i dx ++ List.replicate j dy ++ r) ∧
    Equiv (wpoly (List.replicate i dx ++ List.replicate j dy ++ r))
      (0 :: ptwalk (usum (List.replicate i dx ++ List.replicate j dy)) r) := by
  obtain ⟨a, b, ha, hb⟩ : ∃ a b : ℚ, FP a b (upt dx) = 1 ∧ FP a b (upt dy) = 1 := by
    refine ⟨if dx = 0 then 1 else -1, if dy = 2 then 1 else -1, ?_, ?_⟩ <;>
      (interval_cases dx <;> rcases hdy with rfl | rfl <;> simp [FP, upt, toPt, unit])
  have hellFP : ∀ d ∈ List.replicate i dx ++ List.replicate j dy, FP a b (upt d) = 1 := by
    intro d hd
    rcases ell_mem hd with rfl | rfl
    · exact ha
    · exact hb
  have hellLt : ∀ d ∈ List.replicate i dx ++ List.replicate j dy, d < 4 := by
    intro d hd
    rcases ell_mem hd with rfl | rfl <;> omega
  have hBh : hz (usum (List.replicate i dx ++ List.replicate j dy)) = 0 := hz_usum _ hellLt
  have hBFP : FP a b (usum (List.replicate i dx ++ List.replicate j dy)) = ((i + j : ℕ) : ℚ) := by
    rw [usum_FP a b _ hellFP]; simp
  obtain ⟨r0, r1, rfl⟩ : ∃ r0 r1, r = r0 :: r1 := by
    rcases r with _ | ⟨r0, r1⟩
    · simp at hr
    · exact ⟨r0, r1, rfl⟩
  have hr1 : 1 ≤ r1.length := by simp at hr; omega
  have hneg' : ∀ x ∈ ptwalk (usum (List.replicate i dx ++ List.replicate j dy) + upt r0) r1, hz x < 0 := by
    intro x hx
    apply hneg x
    rw [ptwalk_cons, List.tail_cons]; exact hx
  have hlen : (List.replicate i dx ++ List.replicate j dy ++ (r0 :: r1)).length = (i + j) + (r1.length + 1) := by
    simp; omega
  have hpoly : IsPolygon (List.replicate i dx ++ List.replicate j dy ++ (r0 :: r1)) := by
    rw [isPolygon_iff]
    refine ⟨?_, ?_, ?_, ?_⟩
    · by_contra hcon
      rw [hlen] at hcon
      have hi1 : i + j = 1 := by omega
      have hr1' : r1.length = 1 := by omega
      rcases r1 with _ | ⟨a1, r1'⟩
      · simp at hr1'
      · rcases r1' with _ | ⟨c, cs⟩
        · have h1 := hneg' (usum (List.replicate i dx ++ List.replicate j dy) + upt r0) (by simp [ptwalk_cons])
          rw [hz_add', hBh, zero_add] at h1
          have hr0 : r0 = 5 := upt_hz_neg (hr6 r0 (by simp)) h1
          subst hr0
          have hsum' := hsum
          simp only [usum_cons, usum_nil, add_zero] at hsum'
          have hz1 := congrArg hz hsum'
          rw [hz_add', hz_add', hBh] at hz1
          simp only [hz, zero_add, Pi.zero_apply] at hz1
          have ha1 : hz (upt a1) = 1 := by
            have : upt 5 2 = -1 := by simp [upt, toPt, unit]
            simp only [hz] at hz1 ⊢
            rw [this] at hz1; linarith
          have ha4 : a1 = 4 := upt_hz_pos (hr6 a1 (by simp)) ha1
          subst ha4
          have hzero : usum (List.replicate i dx ++ List.replicate j dy) = 0 := by
            have h2 : usum (List.replicate i dx ++ List.replicate j dy) + usum [5, 4] = 0 := hsum
            simp only [usum_cons, usum_nil, add_zero] at h2
            rw [upt_sum_rev, add_zero] at h2
            exact h2
          have h0 : FP a b (usum (List.replicate i dx ++ List.replicate j dy)) = 0 := by
            rw [hzero, FP_zero]
          have hc : ((i + j : ℕ) : ℚ) = 0 := by rw [← hBFP, h0]
          have : (1 : ℚ) ≤ ((i + j : ℕ) : ℚ) := by exact_mod_cast hij
          linarith
        · simp at hr1'
    · intro d hd
      rcases List.mem_append.1 hd with h | h
      · have := hellLt d h; omega
      · exact hr6 d h
    · rw [usum_append, hsum]
    · unfold wpoly
      rw [ptwalk_append, zero_add]
      refine List.nodup_append.2 ⟨ptwalk_FP_nodup a b _ 0 hellFP, hnd, ?_⟩
      intro x hx y hy hxy
      subst hxy
      have h1 := ptwalk_FP_lt a b _ 0 hellFP x hx
      rw [FP_zero, zero_add] at h1
      have hlen_ell : ((List.replicate i dx ++ List.replicate j dy).length : ℚ) = ((i + j : ℕ) : ℚ) := by
        simp
      rw [hlen_ell] at h1
      rw [ptwalk_cons, List.mem_cons] at hy
      rcases hy with rfl | hy
      · linarith [hBFP]
      · have h2 := hz_ptwalk 0 _ hellLt x hx
        have h3 := hneg' x hy
        have h4 : hz 0 = 0 := by simp [hz]
        linarith [h2, h3, h4]
  refine ⟨hpoly, ?_⟩
  have hS := simple_wpoly hpoly
  rcases Nat.eq_zero_or_pos i with hi | hi
  · -- only dy letters
    subst hi
    obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
    have hw : wpoly (List.replicate 0 dx ++ List.replicate (j' + 1) dy ++ (r0 :: r1)) =
        ptwalk 0 (List.replicate (j' + 1) dy ++ (r0 :: r1)) := by simp [wpoly]
    have hSimp : Simple (ptwalk 0 (List.replicate (j' + 1) dy ++ (r0 :: r1))) := by rw [← hw]; exact hS
    obtain ⟨_, hE⟩ := walk_claim 0 dy j' (r0 :: r1) (by simp; omega) hSimp
    have hell : List.replicate 0 dx ++ List.replicate (j' + 1) dy = List.replicate (j' + 1) dy := by simp
    rw [hw, hell]
    rw [zero_add] at hE
    exact hE
  rcases Nat.eq_zero_or_pos j with hj | hj
  · -- only dx letters
    subst hj
    obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
    have hw : wpoly (List.replicate (i' + 1) dx ++ List.replicate 0 dy ++ (r0 :: r1)) =
        ptwalk 0 (List.replicate (i' + 1) dx ++ (r0 :: r1)) := by simp [wpoly]
    have hSimp : Simple (ptwalk 0 (List.replicate (i' + 1) dx ++ (r0 :: r1))) := by rw [← hw]; exact hS
    obtain ⟨_, hE⟩ := walk_claim 0 dx i' (r0 :: r1) (by simp; omega) hSimp
    have hell : List.replicate (i' + 1) dx ++ List.replicate 0 dy = List.replicate (i' + 1) dx := by simp
    rw [hw, hell]
    rw [zero_add] at hE
    exact hE
  -- both kinds of letters: the corner
  obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
  obtain ⟨j', rfl⟩ : ∃ j', j = j' + 1 := ⟨j - 1, by omega⟩
  have hw : wpoly (List.replicate (i' + 1) dx ++ List.replicate (j' + 1) dy ++ (r0 :: r1)) =
      ptwalk 0 (List.replicate (i' + 1) dx ++ (List.replicate (j' + 1) dy ++ (r0 :: r1))) := by
    simp [wpoly, List.append_assoc]
  have hSimp : Simple (ptwalk 0 (List.replicate (i' + 1) dx ++ (List.replicate (j' + 1) dy ++ (r0 :: r1)))) := by
    rw [← hw]; exact hS
  have hS2 : 2 ≤ (List.replicate (j' + 1) dy ++ (r0 :: r1)).length := by simp; omega
  obtain ⟨hS1, hE1⟩ := walk_claim 0 dx i' (List.replicate (j' + 1) dy ++ (r0 :: r1)) hS2 hSimp
  rw [zero_add] at hS1 hE1
  obtain ⟨C, hC⟩ : ∃ C : Pt, C = usum (List.replicate (i' + 1) dx) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : Pt, B = usum (List.replicate (i' + 1) dx ++ List.replicate (j' + 1) dy) :=
    ⟨_, rfl⟩
  rw [← hC] at hS1 hE1
  have hBC : B = C + usum (List.replicate (j' + 1) dy) := by rw [hB, hC, usum_append]
  have hzC : hz C = 0 := by
    rw [hC]; exact hz_usum _ (fun d hd => by obtain ⟨_, rfl⟩ := List.mem_replicate.1 hd; omega)
  have hzB : hz B = 0 := by rw [hB]; exact hBh
  have hneg2 : ∀ x ∈ ptwalk (B + upt r0) r1, hz x < 0 := by rw [hB]; exact hneg'
  have hZ : ptwalk C (List.replicate (j' + 1) dy ++ (r0 :: r1)) =
      C :: ptwalk (C + upt dy) (List.replicate j' dy ++ (r0 :: r1)) := by
    rw [List.replicate_succ, List.cons_append, ptwalk_cons]
  rw [hZ] at hS1 hE1
  have hrot1 : Equiv (0 :: (C :: ptwalk (C + upt dy) (List.replicate j' dy ++ (r0 :: r1))))
      ((C :: ptwalk (C + upt dy) (List.replicate j' dy ++ (r0 :: r1))) ++ [0]) := by
    have := Equiv.rotate (0 :: (C :: ptwalk (C + upt dy) (List.replicate j' dy ++ (r0 :: r1)))) 1
    rwa [rot1_cons] at this
  have hSimpZ : Simple ((C :: ptwalk (C + upt dy) (List.replicate j' dy ++ (r0 :: r1))) ++ [0]) := by
    have := (simple_rotate_iff _).2 hS1
    rwa [rot1_cons] at this
  rw [List.cons_append] at hrot1 hSimpZ
  have hS2' : 2 ≤ (r0 :: r1).length := hr
  have hpre : Simple (C :: (ptwalk (C + ((1 : ℕ) : ℚ) • upt dy) (List.replicate j' dy ++ (r0 :: r1)) ++ [0])) := by
    simp only [Nat.cast_one, one_smul]; exact hSimpZ
  obtain ⟨hS3, hE3⟩ := run_claim C dy j' 1 (r0 :: r1) [0] hS2' hpre
  have hEnd : C + (((1 + j' : ℕ)) : ℚ) • upt dy = B := by
    rw [hBC, usum_rep, Nat.add_comm 1 j']
  rw [hEnd] at hS3 hE3
  simp only [Nat.cast_one, one_smul] at hE3
  have hM : ptwalk B (r0 :: r1) = B :: ptwalk (B + upt r0) r1 := ptwalk_cons _ _ _
  have hrot2 : Equiv (0 :: (C :: ptwalk B (r0 :: r1))) (C :: (ptwalk B (r0 :: r1) ++ [0])) := by
    have := Equiv.rotate (0 :: (C :: ptwalk B (r0 :: r1))) 1
    rw [rot1_cons, List.cons_append] at this
    exact this
  have hSC : Simple (0 :: (C :: ptwalk B (r0 :: r1))) := by
    apply (simple_rotate_iff _).1
    rw [rot1_cons, List.cons_append]
    exact hS3
  have hT : ptwalk (B + upt r0) r1 ≠ [] := by
    intro h
    have := congrArg List.length h
    rw [ptwalk_length] at this
    simp only [List.length_nil] at this
    omega
  have hcorner := corner_step (p := 0) (q := C) (t := B) (X := ptwalk (B + upt r0) r1)
    (by rw [hM] at hSC; exact hSC) (by simp [hz]) hzC hzB hneg2 hT
  rw [hM] at hrot2 hE3
  rw [hw, ← hB, hM]
  exact hE1.trans (hrot1.trans (hE3.trans (hrot2.symm.trans hcorner.2)))

/-- Geodesic.lean.  A horizontal segment above the rest of the polygon can be replaced by a lattice
    geodesic (the flat part of the polygon is removed by Delta moves, one vertex at a time). -/
theorem geodesic : GeodesicStmt := by
  unfold GeodesicStmt
  intro i dx j dy r h1 h2 h3 h4 h5 h6 h7 h8
  exact geodesic_core i dx j dy r h1 h2 h3 h4 h5 h6 h7 h8

end Lean42.LemmaM
