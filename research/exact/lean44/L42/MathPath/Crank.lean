import L42.MathPath.CrankDefs
import L42.LemmaM.Geodesic
import Lean42.SymClass

/-!
  Crank.lean: `Lean42.MathPath.Crank.crankMove : CrankMoveStmt` (the crankshaft move on words).

  Generic facts about simple polygons, Delta moves, lattice contacts, straightening by Geodesic walks,
  symmetry normalization, and the final assembly.
-/

namespace Lean42.MathPath
open Lean42 Lean42.Spec

namespace Crank

/-- the vertices of a polygon are the starts of its edges -/
theorem mem_vertex_edge {L : List Pt} {x : Pt} (hx : x ∈ L) : ∃ e ∈ edges L, e.1 = x := by
  have : x ∈ (edges L).map Prod.fst := by rw [edges_fst]; exact hx
  obtain ⟨e, he, he'⟩ := List.mem_map.1 this
  exact ⟨e, he, he'⟩

theorem vertex_mem_pset {L : List Pt} {x : Pt} (hx : x ∈ L) : x ∈ pset L := by
  obtain ⟨e, he, rfl⟩ := mem_vertex_edge hx
  exact ⟨e, he, left_mem_seg _ _⟩

/-- a vertex of a simple polygon that lies on one of its edges is an end of that edge -/
theorem vertex_on_edge {L : List Pt} (hS : Simple L) {a b x : Pt} (hab : (a, b) ∈ edges L)
    (hx : x ∈ L) (hxs : x ∈ seg a b) : x = a ∨ x = b := by
  obtain ⟨e, he, hex⟩ := mem_vertex_edge hx
  by_cases hee : e = (a, b)
  · subst hee; simp only at hex; subst hex; left; rfl
  · have := hS.2.2 (a, b) hab e he (fun h => hee h.symm)
    have h2 := this x hxs (by rw [← hex]; exact left_mem_seg _ _)
    exact h2.1

/-- the segment from `a` to `p` is inside the triangle `a b p` -/
theorem seg_sub_tri_ap (a b p : Pt) : seg a p ⊆ tri a b p := by
  unfold seg tri
  apply convexHull_mono
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  rcases hy with rfl | rfl <;> simp

theorem seg_sub_tri_pb (a b p : Pt) : seg p b ⊆ tri a b p := by
  unfold seg tri
  apply convexHull_mono
  intro y hy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hy ⊢
  rcases hy with rfl | rfl <;> simp

/-- two segments from `p` towards `a` and `b`, with neither end on the other segment, meet only in `p` -/
theorem seg_fan_inter {a b p : Pt} (h1 : b ∉ seg a p) (h2 : a ∉ seg p b) :
    ∀ x ∈ seg a p, x ∈ seg p b → x = p := by
  intro x hx1 hx2
  obtain ⟨s, hs0, hs1, hxs⟩ := mem_seg.1 hx1
  obtain ⟨t, ht0, ht1, hxt⟩ := mem_seg.1 hx2
  -- x = p + α (a - p) = p + β (b - p)
  set α := 1 - s with hα
  have hA : x = p + α • (a - p) := by
    rw [hxs, hα]; ext i; simp [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
  have hB : x = p + t • (b - p) := hxt ▸ rfl
  have hE : α • (a - p) = t • (b - p) := by
    have := hA.symm.trans hB
    simpa using this
  by_cases hα0 : α = 0
  · rw [hA, hα0]; simp
  by_cases ht0' : t = 0
  · rw [hB, ht0']; simp
  have hαpos : 0 < α := lt_of_le_of_ne (by linarith) (Ne.symm hα0)
  have htpos : 0 < t := lt_of_le_of_ne ht0 (Ne.symm ht0')
  set γ := t / α with hγ
  have hγpos : 0 < γ := div_pos htpos hαpos
  have haγ : a = p + γ • (b - p) := by
    ext i
    have hi := congrFun hE i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    rw [hγ]
    field_simp
    linarith
  by_cases hle : γ ≤ 1
  · exfalso; apply h2
    exact mem_seg.2 ⟨γ, hγpos.le, hle, haγ⟩
  · exfalso
    push_neg at hle
    have hu : 0 < 1 / γ := by positivity
    have hu1 : 1 / γ < 1 := by rw [div_lt_one (by linarith)]; exact hle
    apply h1
    refine mem_seg.2 ⟨1 - 1 / γ, by linarith, by linarith, ?_⟩
    ext i
    have hi := congrFun haγ i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi ⊢
    rw [hi]
    field_simp
    ring

/-- the segment `[a,c]` through the point `b` is the union of `[a,b]` and `[b,c]` -/
theorem seg_split {a b c x : Pt} (hb : b ∈ seg a c) (hx : x ∈ seg a c) :
    x ∈ seg a b ∨ x ∈ seg b c := by
  obtain ⟨β, hβ0, hβ1, hbβ⟩ := mem_seg.1 hb
  obtain ⟨t, ht0, ht1, hxt⟩ := mem_seg.1 hx
  by_cases htb : t ≤ β
  · left
    by_cases hβz : β = 0
    · have ht : t = 0 := by linarith
      have hxa : x = a := by rw [hxt, ht]; simp
      rw [hxa]; exact left_mem_seg _ _
    · apply mem_seg.2
      have hβpos : β ≠ 0 := hβz
      refine ⟨t / β, div_nonneg ht0 hβ0, (div_le_one (lt_of_le_of_ne hβ0 (Ne.symm hβz))).2 htb, ?_⟩
      ext i
      have hi := congrFun hbβ i
      have hj := congrFun hxt i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi hj ⊢
      rw [hj, hi]
      field_simp
      ring
  · right
    push_neg at htb
    by_cases hβo : β = 1
    · have ht : t = 1 := by linarith
      have hx' : x = c := by rw [hxt, ht]; ext i; simp
      rw [hx']; exact right_mem_seg _ _
    · have hβlt : β < 1 := lt_of_le_of_ne hβ1 hβo
      have hne : 1 - β ≠ 0 := ne_of_gt (by linarith)
      apply mem_seg.2
      refine ⟨(t - β) / (1 - β), div_nonneg (by linarith) (by linarith),
        (div_le_one (by linarith)).2 (by linarith), ?_⟩
      ext i
      have hi := congrFun hbβ i
      have hj := congrFun hxt i
      simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul] at hi hj ⊢
      rw [hj, hi]
      field_simp
      ring

theorem edges_cons2 (a b : Pt) (R : List Pt) : edges (a :: b :: R) = (a, b) :: chain (b :: (R ++ [a])) := by
  unfold edges
  simp [chain_cons_cons]

theorem edges_cons3 (a p b : Pt) (R : List Pt) :
    edges (a :: p :: b :: R) = (a, p) :: (p, b) :: chain (b :: (R ++ [a])) := by
  unfold edges
  simp [chain_cons_cons]

/-- in the tail of a cyclic list, a vertex that occurs only in the first two positions is never a start -/
theorem tail_fst {a b : Pt} {R : List Pt} (hnd : (a :: b :: R).Nodup) {e : Pt × Pt}
    (he : e ∈ chain (b :: (R ++ [a]))) : e.1 ≠ a ∧ e.1 ∈ b :: R := by
  have h1 : e.1 ∈ (chain (b :: (R ++ [a]))).map Prod.fst := List.mem_map_of_mem he
  rw [chain_fst] at h1
  have h2 : (b :: (R ++ [a])).dropLast = b :: R := by
    rw [List.dropLast_cons_of_ne_nil (by simp)]
    congr 1
    simp
  rw [h2] at h1
  have ha : a ∉ b :: R := (List.nodup_cons.1 hnd).1
  refine ⟨?_, h1⟩
  intro h
  rw [h] at h1
  exact ha h1

theorem PairOK.symm' {e e' : Pt × Pt} (h : PairOK e e') : PairOK e' e :=
  fun x h1 h2 => ⟨(h x h2 h1).2, (h x h2 h1).1⟩

/-- inserting a vertex `p` between `a` and `b`: the triangle condition and the no-spike conditions
    keep the polygon simple -/
theorem simple_insert {a b p : Pt} {R : List Pt} (hS : Simple (a :: b :: R))
    (hT : ∀ x ∈ tri a b p, x ∈ pset (a :: b :: R) → x ∈ seg a b)
    (h1 : b ∉ seg a p) (h2 : a ∉ seg p b) : Simple (a :: p :: b :: R) := by
  have hS0 := hS
  obtain ⟨h3, hnd, hpair⟩ := hS
  have hE0 := edges_cons2 a b R
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hab, haR⟩, hbR, hRnd⟩ := hnd'
  have hpa : p ≠ a := by
    intro h; subst h; exact h2 (left_mem_seg _ _)
  have hpb : p ≠ b := by
    intro h; subst h; exact h1 (right_mem_seg _ _)
  have hpR : p ∉ R := by
    intro hpR
    have hv : p ∈ a :: b :: R := List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hpR)
    have hpseg : p ∈ seg a b := hT p (right_mem_tri a b p) (vertex_mem_pset hv)
    have hab' : (a, b) ∈ edges (a :: b :: R) := by rw [hE0]; simp
    rcases vertex_on_edge hS0 hab' hv hpseg with h | h
    · exact hpa h
    · exact hpb h
  have htail : ∀ e ∈ chain (b :: (R ++ [a])), e ∈ edges (a :: b :: R) := fun e he => by
    rw [hE0]; exact List.mem_cons_of_mem _ he
  have hne_ab : ∀ e ∈ chain (b :: (R ++ [a])), (a, b) ≠ e := fun e he h => by
    have := (tail_fst hnd he).1
    rw [← h] at this
    exact this rfl
  have hcontact : ∀ e ∈ chain (b :: (R ++ [a])), ∀ x, x ∈ tri a b p → x ∈ seg e.1 e.2 →
      x ∈ seg a b ∧ (x = a ∨ x = b) ∧ (x = e.1 ∨ x = e.2) := by
    intro e he x hxt hxe
    have hxs : x ∈ seg a b := hT x hxt (by
      refine ⟨e, htail e he, hxe⟩)
    have hok := hpair (a, b) (by rw [hE0]; simp) e (htail e he) (hne_ab e he)
    obtain ⟨h1', h2'⟩ := hok x hxs hxe
    exact ⟨hxs, h1', h2'⟩
  have hpa_tail : ∀ e ∈ chain (b :: (R ++ [a])), PairOK (a, p) e := by
    intro e he x hx hxe
    have hxt : x ∈ tri a b p := seg_sub_tri_ap a b p hx
    obtain ⟨_, hxab, hxe'⟩ := hcontact e he x hxt hxe
    rcases hxab with h | h
    · subst h; exact ⟨Or.inl rfl, hxe'⟩
    · subst h; exact absurd hx h1
  have hpb_tail : ∀ e ∈ chain (b :: (R ++ [a])), PairOK (p, b) e := by
    intro e he x hx hxe
    have hxt : x ∈ tri a b p := seg_sub_tri_pb a b p hx
    obtain ⟨_, hxab, hxe'⟩ := hcontact e he x hxt hxe
    rcases hxab with h | h
    · subst h; exact absurd hx h2
    · subst h; exact ⟨Or.inr rfl, hxe'⟩
  have hap_pb : PairOK (a, p) (p, b) := by
    intro x hx hx'
    have hx1 : x ∈ seg a p := hx
    have hx2 : x ∈ seg p b := hx'
    have := seg_fan_inter h1 h2 x hx1 hx2
    subst this
    exact ⟨Or.inr rfl, Or.inl rfl⟩
  refine ⟨by simp, ?_, ?_⟩
  · refine List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, List.nodup_cons.2 ⟨?_, hRnd⟩⟩⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨fun h => hpa h.symm, hab, haR⟩
    · simp only [List.mem_cons, not_or]
      exact ⟨hpb, hpR⟩
    · exact hbR
  · have hE1 := edges_cons3 a p b R
    rw [hE1]
    intro e he e' he' hne
    simp only [List.mem_cons] at he he'
    rcases he with rfl | rfl | he <;> rcases he' with rfl | rfl | he'
    · exact absurd rfl hne
    · exact hap_pb
    · exact hpa_tail e' he'
    · exact PairOK.symm' hap_pb
    · exact absurd rfl hne
    · exact hpb_tail e' he'
    · exact PairOK.symm' (hpa_tail e he)
    · exact PairOK.symm' (hpb_tail e he)
    · exact hpair e (htail e he) e' (htail e' he') hne

/-- removing a vertex `b` that lies on the segment `[a,c]` keeps the polygon simple -/
theorem simple_coll {a b c : Pt} {R : List Pt} (hS : Simple (a :: b :: c :: R))
    (hb : b ∈ seg a c) (hR : R ≠ []) : Simple (a :: c :: R) := by
  have hS0 := hS
  obtain ⟨h3, hnd, hpair⟩ := hS
  have hE0 := edges_cons3 a b c R
  have hnd' := hnd
  simp only [List.nodup_cons, List.mem_cons, not_or] at hnd'
  obtain ⟨⟨hab, hac, haR⟩, ⟨hbc, hbR⟩, hcR, hRnd⟩ := hnd'
  have hbnot : b ∉ c :: (R ++ [a]) := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hbc h
    · rcases List.mem_append.1 h with h | h
      · exact hbR h
      · have hba : b = a := by simpa using h
        exact hab hba.symm
  have htail : ∀ e ∈ chain (c :: (R ++ [a])), e ∈ edges (a :: b :: c :: R) := fun e he => by
    rw [hE0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)
  -- b is not an end of a tail edge
  have hend : ∀ e ∈ chain (c :: (R ++ [a])), b ≠ e.1 ∧ b ≠ e.2 := by
    intro e he
    obtain ⟨k1, k2⟩ := chain_mem _ he
    exact ⟨fun h => hbnot (h ▸ k1), fun h => hbnot (h ▸ k2)⟩
  have hne_ab : ∀ e ∈ chain (c :: (R ++ [a])), (a, b) ≠ e := fun e he h => by
    have := (hend e he).2
    rw [← h] at this
    exact this rfl
  have hne_bc : ∀ e ∈ chain (c :: (R ++ [a])), (b, c) ≠ e := fun e he h => by
    have := (hend e he).1
    rw [← h] at this
    exact this rfl
  have htailpair : ∀ e ∈ chain (c :: (R ++ [a])), PairOK (a, c) e := by
    intro e he x hx hxe
    rcases seg_split hb hx with hxab | hxbc
    · have hok := hpair (a, b) (by rw [hE0]; simp) e (htail e he) (hne_ab e he)
      obtain ⟨h1', h2'⟩ := hok x hxab hxe
      rcases h1' with h | h
      · exact ⟨Or.inl h, h2'⟩
      · exfalso
        have hxb : x = b := h
        rcases h2' with h' | h'
        · exact (hend e he).1 (hxb.symm.trans h')
        · exact (hend e he).2 (hxb.symm.trans h')
    · have hok := hpair (b, c) (by rw [hE0]; simp) e (htail e he) (hne_bc e he)
      obtain ⟨h1', h2'⟩ := hok x hxbc hxe
      rcases h1' with h | h
      · exfalso
        have hxb : x = b := h
        rcases h2' with h' | h'
        · exact (hend e he).1 (hxb.symm.trans h')
        · exact (hend e he).2 (hxb.symm.trans h')
      · exact ⟨Or.inr h, h2'⟩
  have hRl := List.length_pos_of_ne_nil hR
  refine ⟨by simp only [List.length_cons]; omega, ?_, ?_⟩
  · exact List.nodup_cons.2 ⟨by simp only [List.mem_cons, not_or]; exact ⟨hac, haR⟩,
      List.nodup_cons.2 ⟨hcR, hRnd⟩⟩
  · rw [edges_cons2 a c R]
    intro e he e' he' hne
    simp only [List.mem_cons] at he he'
    rcases he with rfl | he <;> rcases he' with rfl | he'
    · exact absurd rfl hne
    · exact htailpair e' he'
    · exact PairOK.symm' (htailpair e he)
    · exact hpair e (htail e he) e' (htail e' he') hne

/-! ### Part 2: lattice contact lemmas -/

/-- the point with coordinates x, y, z -/
def pt3 (x y z : ℚ) : Pt := ![x, y, z]

@[simp] theorem pt3_zero (x y z : ℚ) : pt3 x y z 0 = x := rfl
@[simp] theorem pt3_one (x y z : ℚ) : pt3 x y z 1 = y := rfl
@[simp] theorem pt3_two (x y z : ℚ) : pt3 x y z 2 = z := rfl

theorem pt3_eta (v : Pt) : v = pt3 (v 0) (v 1) (v 2) := by
  funext i; fin_cases i <;> rfl

/-- the coordinates of a point of a unit lattice edge -/
theorem unit_contact {p q x : Pt} (h : UStep p q) (hx : x ∈ seg p q) :
    ∃ j : Fin 3, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ q = p + s • e3 j ∧
      ∃ l : ℚ, 0 ≤ l ∧ l ≤ 1 ∧ ∀ i, x i = p i + (if i = j then l * s else 0) := by
  obtain ⟨j, s, hs, rfl⟩ := h
  obtain ⟨l, h0, h1, hxl⟩ := seg_ustep hx
  exact ⟨j, s, hs, rfl, l, h0, h1, hxl⟩

/-- an integer strictly between 0 and 1 (in absolute value) is not an integer -/
theorem not_int_ls (n : ℤ) (l s : ℚ) (hl0 : 0 < l) (hl1 : l < 1) (hs : s = 1 ∨ s = -1) :
    (n : ℚ) ≠ l * s := by
  intro h
  rcases hs with rfl | rfl
  · have a1 : (0 : ℚ) < n := by linarith
    have a2 : (n : ℚ) < 1 := by linarith
    have b1 : (0 : ℤ) < n := by exact_mod_cast a1
    have b2 : n < 1 := by exact_mod_cast a2
    omega
  · have a1 : (n : ℚ) < 0 := by linarith
    have a2 : (-1 : ℚ) < n := by linarith
    have b1 : n < (0 : ℤ) := by exact_mod_cast a1
    have b2 : (-1 : ℤ) < n := by exact_mod_cast a2
    omega

theorem int_01 (z : ℚ) (n : ℤ) (hz : z = n) (h0 : 0 ≤ z) (h1 : z ≤ 1) : z = 0 ∨ z = 1 := by
  have a : (0 : ℤ) ≤ n := by rw [hz] at h0; exact_mod_cast h0
  have b : n ≤ (1 : ℤ) := by rw [hz] at h1; exact_mod_cast h1
  rcases (by omega : n = 0 ∨ n = 1) with e | e
  · left; rw [hz, e]; simp
  · right; rw [hz, e]; simp

/-- Contact with a unit lattice edge that is not an endpoint: all but one coordinate are the ones of `p` -/
theorem unit_contact_int {p q x : Pt} (hp : IsLat p) (h : UStep p q) (hx : x ∈ seg p q)
    (hne1 : x ≠ p) (hne2 : x ≠ q) :
    ∃ j : Fin 3, ∃ s : ℚ, (s = 1 ∨ s = -1) ∧ q = p + s • e3 j ∧
      ∃ l : ℚ, 0 < l ∧ l < 1 ∧ ∀ i, x i = p i + (if i = j then l * s else 0) := by
  obtain ⟨j, s, hs, hq, l, h0, h1, hxl⟩ := unit_contact h hx
  refine ⟨j, s, hs, hq, l, ?_, ?_, hxl⟩
  · rcases h0.lt_or_eq with h0 | h0
    · exact h0
    · exfalso; apply hne1
      funext i
      rw [hxl i, ← h0]; simp
  · rcases h1.lt_or_eq with h1 | h1
    · exact h1
    · exfalso; apply hne2
      rw [hq]
      funext i
      rw [hxl i, h1]
      by_cases hi : i = j
      · subst hi; simp [e3_apply]
      · simp [hi, e3_apply]

/-- contacts of a unit lattice edge with the face `x 0 = a` of a corner triangle -/
theorem rl_face (a : ℤ) {RV : Pt → Prop} (hRl : ∀ v, RV v → IsLat v)
    (hV1 : ¬ RV (pt3 a 1 0)) (hV2 : ¬ RV (pt3 a 0 1))
    {p q x : Pt} (hp : IsLat p) (hpq : UStep p q) (hRp : RV p) (hRq : RV q) (hx : x ∈ seg p q)
    (hxa : x 0 = a) (hx1 : 0 ≤ x 1) (hx2 : 0 ≤ x 2) (hx12 : x 1 + x 2 ≤ 1) :
    x = pt3 a 0 0 := by
  by_cases hend : x = p ∨ x = q
  · rcases hend with rfl | rfl
    · have hRx : RV x := hRp
      have hl := hRl x hRx
      obtain ⟨n1, hn1⟩ := hl 1
      obtain ⟨n2, hn2⟩ := hl 2
      rcases int_01 (x 1) n1 hn1 hx1 (by linarith) with e1 | e1
      · rcases int_01 (x 2) n2 hn2 hx2 (by linarith) with e2 | e2
        · rw [pt3_eta x, hxa, e1, e2]
        · exfalso; apply hV2; rw [pt3_eta x, hxa, e1, e2] at hRx; exact hRx
      · exfalso
        have e2 : x 2 = 0 := by linarith
        apply hV1
        rw [pt3_eta x, hxa, e1, e2] at hRx; exact hRx
    · have hRx : RV x := hRq
      have hl := hRl x hRx
      obtain ⟨n1, hn1⟩ := hl 1
      obtain ⟨n2, hn2⟩ := hl 2
      rcases int_01 (x 1) n1 hn1 hx1 (by linarith) with e1 | e1
      · rcases int_01 (x 2) n2 hn2 hx2 (by linarith) with e2 | e2
        · rw [pt3_eta x, hxa, e1, e2]
        · exfalso; apply hV2; rw [pt3_eta x, hxa, e1, e2] at hRx; exact hRx
      · exfalso
        have e2 : x 2 = 0 := by linarith
        apply hV1
        rw [pt3_eta x, hxa, e1, e2] at hRx; exact hRx
  · exfalso
    push_neg at hend
    obtain ⟨j, s, hs, hq, l, hl0, hl1, hxl⟩ := unit_contact_int hp hpq hx hend.1 hend.2
    have hpl : ∀ i, ∃ n : ℤ, p i = n := fun i => hp i
    have hx_i : ∀ i, x i = p i + (if i = j then l * s else 0) := hxl
    have hq0 : ∀ i, q i = p i + (if i = j then s else 0) := fun i => by
      rw [hq]; by_cases hi : i = j
      · subst hi; simp [e3_apply]
      · simp [hi, e3_apply]
    have hxa0 : x 0 = (a : ℚ) := by exact_mod_cast hxa
    fin_cases j
    · -- the edge runs along x: x 0 is not an integer
      have h0 := hx_i 0
      simp at h0
      obtain ⟨n0, hn0⟩ := hpl 0
      apply not_int_ls (a - n0) l s hl0 hl1 hs
      push_cast
      linarith
    · -- the edge runs along y: x 0 = p 0 = a, x 2 = p 2 in {0,1}, x 1 is not an integer
      have h0 : x 0 = p 0 := by simpa using hx_i 0
      have h1 : x 1 = p 1 + l * s := by simpa using hx_i 1
      have h2 : x 2 = p 2 := by simpa using hx_i 2
      obtain ⟨n0, hn0⟩ := hpl 0
      obtain ⟨n1, hn1⟩ := hpl 1
      obtain ⟨n2, hn2⟩ := hpl 2
      have hq1 : q 1 = p 1 + s := by simpa using hq0 1
      have hq2 : q 2 = p 2 := by simpa using hq0 2
      have hq0' : q 0 = p 0 := by simpa using hq0 0
      have hn0a : (n0 : ℚ) = a := by linarith
      have hn2a : (0 : ℤ) ≤ n2 := by
        have : (0 : ℚ) ≤ (n2 : ℚ) := by linarith
        exact_mod_cast this
      have hn2b : n2 ≤ (1 : ℤ) := by
        have : (n2 : ℚ) ≤ 1 := by linarith
        exact_mod_cast this
      rcases (by omega : n2 = 0 ∨ n2 = 1) with e2 | e2
      · have e2' : (n2 : ℚ) = 0 := by exact_mod_cast e2
        have hx2z : x 2 = 0 := by linarith
        have hx1pos : 0 < x 1 := by
          rcases hx1.lt_or_eq with h | h
          · exact h
          · exfalso
            exact not_int_ls (-n1) l s hl0 hl1 hs (by push_cast; linarith)
        have hx1lt : x 1 < 1 := by
          rcases (show x 1 ≤ 1 by linarith).lt_or_eq with h | h
          · exact h
          · exfalso
            exact not_int_ls (1 - n1) l s hl0 hl1 hs (by push_cast; linarith)
        have hA : 0 < (n1 : ℚ) + l * s := by linarith
        have hB : (n1 : ℚ) + l * s < 1 := by linarith
        rcases hs with rfl | rfl
        · have hn : n1 = 0 := by
            have a1 : (-1 : ℚ) < n1 := by linarith
            have a2 : (n1 : ℚ) < 1 := by linarith
            have b1 : (-1 : ℤ) < n1 := by exact_mod_cast a1
            have b2 : n1 < (1 : ℤ) := by exact_mod_cast a2
            omega
          have hn' : (n1 : ℚ) = 0 := by exact_mod_cast hn
          apply hV1
          have : q = pt3 (a : ℚ) 1 0 := by
            funext i; fin_cases i
            · show q 0 = (a : ℚ); linarith
            · show q 1 = 1; linarith
            · show q 2 = 0; linarith
          rw [← this]; exact hRq
        · have hn : n1 = 1 := by
            have a1 : (0 : ℚ) < n1 := by linarith
            have a2 : (n1 : ℚ) < 2 := by linarith
            have b1 : (0 : ℤ) < n1 := by exact_mod_cast a1
            have b2 : n1 < (2 : ℤ) := by exact_mod_cast a2
            omega
          have hn' : (n1 : ℚ) = 1 := by exact_mod_cast hn
          apply hV1
          have : p = pt3 (a : ℚ) 1 0 := by
            funext i; fin_cases i
            · show p 0 = (a : ℚ); linarith
            · show p 1 = 1; linarith
            · show p 2 = 0; linarith
          rw [← this]; exact hRp
      · exfalso
        have e2' : (n2 : ℚ) = 1 := by exact_mod_cast e2
        have hx1z : x 1 = 0 := by linarith
        exact not_int_ls (-n1) l s hl0 hl1 hs (by push_cast; linarith)
    · -- the edge runs along z: x 0 = p 0 = a, x 1 = p 1 in {0,1}, x 2 is not an integer
      have h0 : x 0 = p 0 := by simpa using hx_i 0
      have h1 : x 1 = p 1 := by simpa using hx_i 1
      have h2 : x 2 = p 2 + l * s := by simpa using hx_i 2
      obtain ⟨n0, hn0⟩ := hpl 0
      obtain ⟨n1, hn1⟩ := hpl 1
      obtain ⟨n2, hn2⟩ := hpl 2
      have hq2 : q 2 = p 2 + s := by simpa using hq0 2
      have hq1 : q 1 = p 1 := by simpa using hq0 1
      have hq0' : q 0 = p 0 := by simpa using hq0 0
      have hn0a : (n0 : ℚ) = a := by linarith
      have hn1a : (0 : ℤ) ≤ n1 := by
        have : (0 : ℚ) ≤ (n1 : ℚ) := by linarith
        exact_mod_cast this
      have hn1b : n1 ≤ (1 : ℤ) := by
        have : (n1 : ℚ) ≤ 1 := by linarith
        exact_mod_cast this
      rcases (by omega : n1 = 0 ∨ n1 = 1) with e1 | e1
      · have e1' : (n1 : ℚ) = 0 := by exact_mod_cast e1
        have hx1z : x 1 = 0 := by linarith
        have hx2pos : 0 < x 2 := by
          rcases hx2.lt_or_eq with h | h
          · exact h
          · exfalso
            exact not_int_ls (-n2) l s hl0 hl1 hs (by push_cast; linarith)
        have hx2lt : x 2 < 1 := by
          rcases (show x 2 ≤ 1 by linarith).lt_or_eq with h | h
          · exact h
          · exfalso
            exact not_int_ls (1 - n2) l s hl0 hl1 hs (by push_cast; linarith)
        have hA : 0 < (n2 : ℚ) + l * s := by linarith
        have hB : (n2 : ℚ) + l * s < 1 := by linarith
        rcases hs with rfl | rfl
        · have hn : n2 = 0 := by
            have a1 : (-1 : ℚ) < n2 := by linarith
            have a2 : (n2 : ℚ) < 1 := by linarith
            have b1 : (-1 : ℤ) < n2 := by exact_mod_cast a1
            have b2 : n2 < (1 : ℤ) := by exact_mod_cast a2
            omega
          have hn' : (n2 : ℚ) = 0 := by exact_mod_cast hn
          apply hV2
          have : q = pt3 (a : ℚ) 0 1 := by
            funext i; fin_cases i
            · show q 0 = (a : ℚ); linarith
            · show q 1 = 0; linarith
            · show q 2 = 1; linarith
          rw [← this]; exact hRq
        · have hn : n2 = 1 := by
            have a1 : (0 : ℚ) < n2 := by linarith
            have a2 : (n2 : ℚ) < 2 := by linarith
            have b1 : (0 : ℤ) < n2 := by exact_mod_cast a1
            have b2 : n2 < (2 : ℤ) := by exact_mod_cast a2
            omega
          have hn' : (n2 : ℚ) = 1 := by exact_mod_cast hn
          apply hV2
          have : p = pt3 (a : ℚ) 0 1 := by
            funext i; fin_cases i
            · show p 0 = (a : ℚ); linarith
            · show p 1 = 0; linarith
            · show p 2 = 1; linarith
          rw [← this]; exact hRp
      · exfalso
        have e1' : (n1 : ℚ) = 1 := by exact_mod_cast e1
        have hx2z : x 2 = 0 := by linarith
        exact not_int_ls (-n2) l s hl0 hl1 hs (by push_cast; linarith)

/-- contacts of a unit lattice edge with the plane `y + z = 1` over the range `0 ≤ x 0 ≤ k` -/
theorem rl_plane (k : ℤ) {RV : Pt → Prop} (hRl : ∀ v, RV v → IsLat v)
    (hV1 : ∀ m : ℤ, 0 ≤ m → m ≤ k → ¬ RV (pt3 m 1 0))
    (hV2 : ∀ m : ℤ, 0 ≤ m → m ≤ k → ¬ RV (pt3 m 0 1))
    {p q x : Pt} (hp : IsLat p) (hpq : UStep p q) (hRp : RV p) (hRq : RV q) (hx : x ∈ seg p q)
    (hsum : x 1 + x 2 = 1) (hx1 : 0 ≤ x 1) (hx1' : x 1 ≤ 1) (hx0 : 0 ≤ x 0) (hx0k : x 0 ≤ k) :
    False := by
  by_cases hend : x = p ∨ x = q
  · have hRx : RV x := by rcases hend with rfl | rfl <;> assumption
    obtain ⟨n0, hn0⟩ := hRl x hRx 0
    obtain ⟨n1, hn1⟩ := hRl x hRx 1
    obtain ⟨n2, hn2⟩ := hRl x hRx 2
    have a0 : 0 ≤ n0 := by
      have : (0 : ℚ) ≤ n0 := by linarith
      exact_mod_cast this
    have a0' : n0 ≤ k := by
      have : (n0 : ℚ) ≤ k := by linarith
      exact_mod_cast this
    rcases int_01 (x 1) n1 hn1 hx1 hx1' with e1 | e1
    · have hxeq : x = pt3 (n0 : ℚ) 0 1 := by
        funext i; fin_cases i
        · show x 0 = (n0 : ℚ); linarith
        · show x 1 = 0; linarith
        · show x 2 = 1; linarith
      exact hV2 n0 a0 a0' (hxeq ▸ hRx)
    · have hxeq : x = pt3 (n0 : ℚ) 1 0 := by
        funext i; fin_cases i
        · show x 0 = (n0 : ℚ); linarith
        · show x 1 = 1; linarith
        · show x 2 = 0; linarith
      exact hV1 n0 a0 a0' (hxeq ▸ hRx)
  · push_neg at hend
    obtain ⟨j, s, hs, hq, l, hl0, hl1, hxl⟩ := unit_contact_int hp hpq hx hend.1 hend.2
    have hx_i : ∀ i, x i = p i + (if i = j then l * s else 0) := hxl
    have hq0 : ∀ i, q i = p i + (if i = j then s else 0) := fun i => by
      rw [hq]; by_cases hi : i = j
      · subst hi; simp [e3_apply]
      · simp [hi, e3_apply]
    fin_cases j
    · -- the edge runs along x; x 1 and x 2 are integers, x 0 is not
      have h0 : x 0 = p 0 + l * s := by simpa using hx_i 0
      have h1 : x 1 = p 1 := by simpa using hx_i 1
      have h2 : x 2 = p 2 := by simpa using hx_i 2
      obtain ⟨n0, hn0⟩ := hp 0
      obtain ⟨n1, hn1⟩ := hp 1
      obtain ⟨n2, hn2⟩ := hp 2
      have hq0' : q 0 = p 0 + s := by simpa using hq0 0
      have hq1 : q 1 = p 1 := by simpa using hq0 1
      have hq2 : q 2 = p 2 := by simpa using hq0 2
      -- the two integers n1, n2 with n1 + n2 = 1 and 0 ≤ n1 ≤ 1, 0 ≤ n2 ≤ 1
      have hn1a : 0 ≤ n1 := by
        have : (0 : ℚ) ≤ n1 := by linarith
        exact_mod_cast this
      have hn1b : n1 ≤ 1 := by
        have : (n1 : ℚ) ≤ 1 := by linarith
        exact_mod_cast this
      have hsum' : (n1 : ℚ) + n2 = 1 := by linarith
      have hsumZ : n1 + n2 = 1 := by exact_mod_cast hsum'
      -- a lattice point of the edge with coordinate 0 in [0,k]
      have hn0' : (n0 : ℚ) = p 0 := hn0.symm
      rcases (by omega : n1 = 0 ∨ n1 = 1) with e1 | e1
      · -- the edge runs on the line y = 0, z = 1 (the top line)
        have e1' : (n1 : ℚ) = 0 := by exact_mod_cast e1
        rcases hs with rfl | rfl
        · have hA : (n0 : ℚ) < x 0 := by linarith
          have hB : x 0 < n0 + 1 := by linarith
          have hn0a : 0 ≤ n0 := by
            have : (-1 : ℚ) < n0 := by linarith
            have : (-1 : ℤ) < n0 := by exact_mod_cast this
            omega
          have hn0b : n0 ≤ k := by
            have : (n0 : ℚ) < k := by linarith
            have : n0 < k := by exact_mod_cast this
            omega
          apply hV2 n0 hn0a hn0b
          have hpe : p = pt3 (n0 : ℚ) 0 1 := by
            funext i; fin_cases i
            · show p 0 = (n0 : ℚ); linarith
            · show p 1 = 0; linarith
            · show p 2 = 1; linarith
          rw [← hpe]; exact hRp
        · have hA : (n0 : ℚ) - 1 < x 0 := by linarith
          have hB : x 0 < n0 := by linarith
          have hn0a : 0 ≤ n0 - 1 := by
            have : (0 : ℚ) < n0 := by linarith
            have : (0 : ℤ) < n0 := by exact_mod_cast this
            omega
          have hn0b : n0 - 1 ≤ k := by
            have : (n0 : ℚ) - 1 < k := by linarith
            have : n0 - 1 < k := by exact_mod_cast this
            omega
          apply hV2 (n0 - 1) hn0a hn0b
          have hqe : q = pt3 ((n0 - 1 : ℤ) : ℚ) 0 1 := by
            funext i; fin_cases i
            · show q 0 = ((n0 - 1 : ℤ) : ℚ); push_cast; linarith
            · show q 1 = 0; linarith
            · show q 2 = 1; linarith
          rw [← hqe]; exact hRq
      · -- the edge runs on the line y = 1, z = 0 (the C line)
        have e1' : (n1 : ℚ) = 1 := by exact_mod_cast e1
        rcases hs with rfl | rfl
        · have hA : (n0 : ℚ) < x 0 := by linarith
          have hB : x 0 < n0 + 1 := by linarith
          have hn0a : 0 ≤ n0 := by
            have : (-1 : ℚ) < n0 := by linarith
            have : (-1 : ℤ) < n0 := by exact_mod_cast this
            omega
          have hn0b : n0 ≤ k := by
            have : (n0 : ℚ) < k := by linarith
            have : n0 < k := by exact_mod_cast this
            omega
          apply hV1 n0 hn0a hn0b
          have hpe : p = pt3 (n0 : ℚ) 1 0 := by
            funext i; fin_cases i
            · show p 0 = (n0 : ℚ); linarith
            · show p 1 = 1; linarith
            · show p 2 = 0; linarith
          rw [← hpe]; exact hRp
        · have hA : (n0 : ℚ) - 1 < x 0 := by linarith
          have hB : x 0 < n0 := by linarith
          have hn0a : 0 ≤ n0 - 1 := by
            have : (0 : ℚ) < n0 := by linarith
            have : (0 : ℤ) < n0 := by exact_mod_cast this
            omega
          have hn0b : n0 - 1 ≤ k := by
            have : (n0 : ℚ) - 1 < k := by linarith
            have : n0 - 1 < k := by exact_mod_cast this
            omega
          apply hV1 (n0 - 1) hn0a hn0b
          have hqe : q = pt3 ((n0 - 1 : ℤ) : ℚ) 1 0 := by
            funext i; fin_cases i
            · show q 0 = ((n0 - 1 : ℤ) : ℚ); push_cast; linarith
            · show q 1 = 1; linarith
            · show q 2 = 0; linarith
          rw [← hqe]; exact hRq
    · exfalso
      have h1 : x 1 = p 1 + l * s := by simpa using hx_i 1
      have h2 : x 2 = p 2 := by simpa using hx_i 2
      obtain ⟨n1, hn1⟩ := hp 1
      obtain ⟨n2, hn2⟩ := hp 2
      have : (n1 : ℚ) + l * s = 1 - n2 := by linarith
      exact not_int_ls (1 - n2 - n1) l s hl0 hl1 hs (by push_cast; linarith)
    · exfalso
      have h1 : x 1 = p 1 := by simpa using hx_i 1
      have h2 : x 2 = p 2 + l * s := by simpa using hx_i 2
      obtain ⟨n1, hn1⟩ := hp 1
      obtain ⟨n2, hn2⟩ := hp 2
      have : (n2 : ℚ) + l * s = 1 - n1 := by linarith
      exact not_int_ls (1 - n1 - n2) l s hl0 hl1 hs (by push_cast; linarith)

/-- the origin of the crank -/
def O : Pt := pt3 0 0 0
/-- the top points `V_i = (i, 0, 1)` -/
def Vp (i : ℕ) : Pt := pt3 i 0 1
/-- the bottom points `C_i = (i, 1, 0)` -/
def Cp (i : ℕ) : Pt := pt3 i 1 0
/-- the point `Q = (k, 0, 0)` -/
def Qp (k : ℕ) : Pt := pt3 k 0 0

/-! ### Part 3: cyclic invariance, and Delta moves / insertions inside a list -/

theorem rot_mid {α : Type*} (P L : List α) : (P ++ L).rotate P.length = L ++ P := by
  rw [List.rotate_eq_drop_append_take (by simp)]
  simp

theorem simple_rotk (L : List Pt) (k : ℕ) : Simple (L.rotate k) ↔ Simple L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : L.rotate (k + 1) = (L.rotate k).rotate 1 := (List.rotate_rotate L k 1).symm
    rw [this, LemmaM.simple_rotate_iff, ih]

theorem simple_mid (P L : List Pt) : Simple (P ++ L) ↔ Simple (L ++ P) := by
  rw [← rot_mid P L, simple_rotk]

theorem pset_rot1 (L : List Pt) : pset (L.rotate 1) = pset L := by
  ext x
  simp only [pset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, hx⟩; exact ⟨e, (edges_perm_rotate L).mem_iff.1 he, hx⟩
  · rintro ⟨e, he, hx⟩; exact ⟨e, (edges_perm_rotate L).mem_iff.2 he, hx⟩

theorem pset_rotk (L : List Pt) (k : ℕ) : pset (L.rotate k) = pset L := by
  induction k with
  | zero => simp
  | succ k ih =>
    have : L.rotate (k + 1) = (L.rotate k).rotate 1 := (List.rotate_rotate L k 1).symm
    rw [this, pset_rot1, ih]

theorem pset_mid (P L : List Pt) : pset (P ++ L) = pset (L ++ P) := by
  rw [← rot_mid P L, pset_rotk]

/-- the Delta move with the triangle `a b c` in the middle of a cyclic list -/
theorem delta_mid (P R : List Pt) {a b c : Pt}
    (hP : Simple (P ++ a :: b :: R)) (hQ : Simple (P ++ a :: c :: b :: R))
    (h : ∀ x ∈ tri a b c, x ∈ pset (P ++ a :: b :: R) → x ∈ seg a b) :
    Equiv (P ++ a :: b :: R) (P ++ a :: c :: b :: R) := by
  have e1 : Equiv (P ++ a :: b :: R) ((a :: b :: R) ++ P) := by
    have := Equiv.rotate (P ++ a :: b :: R) P.length
    rwa [rot_mid] at this
  have e2 : Equiv (P ++ a :: c :: b :: R) ((a :: c :: b :: R) ++ P) := by
    have := Equiv.rotate (P ++ a :: c :: b :: R) P.length
    rwa [rot_mid] at this
  have hP' : Simple (a :: b :: (R ++ P)) := by
    have := (simple_mid P (a :: b :: R)).1 hP
    simpa using this
  have hQ' : Simple (a :: c :: b :: (R ++ P)) := by
    have := (simple_mid P (a :: c :: b :: R)).1 hQ
    simpa using this
  have hpset : ∀ x ∈ tri a b c, x ∈ pset (a :: b :: (R ++ P)) → x ∈ seg a b := by
    intro x hx hx'
    apply h x hx
    rw [pset_mid]
    simpa using hx'
  have hD : DeltaMove (a :: b :: (R ++ P)) (a :: c :: b :: (R ++ P)) :=
    deltaMove_mk hP' hQ' hpset
  have e3 : Equiv (a :: b :: (R ++ P)) (a :: c :: b :: (R ++ P)) := Equiv.of_delta hD
  exact e1.trans ((by simpa using e3 : Equiv ((a :: b :: R) ++ P) ((a :: c :: b :: R) ++ P)).trans e2.symm)

/-- an insertion in the middle of a cyclic list -/
theorem simple_insert_mid (P R : List Pt) {a b p : Pt}
    (hS : Simple (P ++ a :: b :: R))
    (hT : ∀ x ∈ tri a b p, x ∈ pset (P ++ a :: b :: R) → x ∈ seg a b)
    (h1 : b ∉ seg a p) (h2 : a ∉ seg p b) : Simple (P ++ a :: p :: b :: R) := by
  have hS' : Simple (a :: b :: (R ++ P)) := by
    have := (simple_mid P (a :: b :: R)).1 hS
    simpa using this
  have hT' : ∀ x ∈ tri a b p, x ∈ pset (a :: b :: (R ++ P)) → x ∈ seg a b := by
    intro x hx hx'
    apply hT x hx
    rw [pset_mid]
    simpa using hx'
  have := simple_insert hS' hT' h1 h2
  have := (simple_mid P (a :: p :: b :: R)).2 (by simpa using this)
  exact this

/-! ### Part 4: contacts of the rest of the polygon with the four triangles -/

/-- the rest of the polygon: the path `Q, X, O` (`Q = Qp k`), with lattice unit edges, and no
    `C_m` or `V_m` (m ≤ k) among its vertices -/
def RestOK (k : ℕ) (Xq : List Pt) : Prop :=
  (∀ v ∈ Qp k :: (Xq ++ [O]), IsLat v) ∧ (∀ e ∈ chain (Qp k :: (Xq ++ [O])), UStep e.1 e.2) ∧
    (∀ m ≤ k, Cp m ∉ Qp k :: (Xq ++ [O])) ∧ (∀ m ≤ k, Vp m ∉ Qp k :: (Xq ++ [O]))

theorem seg_coord {a b x : Pt} (h : x ∈ seg a b) :
    ∃ t : ℚ, 0 ≤ t ∧ t ≤ 1 ∧ ∀ i, x i = a i + t * (b i - a i) := by
  obtain ⟨t, h0, h1, rfl⟩ := mem_seg.1 h
  exact ⟨t, h0, h1, fun i => by simp⟩

theorem tri_coord {a b c x : Pt} (h : x ∈ tri a b c) :
    ∃ u v : ℚ, 0 ≤ u ∧ 0 ≤ v ∧ u + v ≤ 1 ∧ ∀ i, x i = a i + u * (b i - a i) + v * (c i - a i) := by
  obtain ⟨u, v, h0, h1, h2, rfl⟩ := mem_tri.1 h
  exact ⟨u, v, h0, h1, h2, fun i => by simp⟩

theorem pset_cons2 {a b : Pt} {R : List Pt} {x : Pt} (hx : x ∈ pset (a :: b :: R)) :
    x ∈ seg a b ∨ ∃ e ∈ chain (b :: (R ++ [a])), x ∈ seg e.1 e.2 := by
  simp only [pset, edges_cons2, Set.mem_setOf_eq, List.mem_cons] at hx
  obtain ⟨e, he, hxe⟩ := hx
  rcases he with rfl | he
  · exact Or.inl hxe
  · exact Or.inr ⟨e, he, hxe⟩

theorem face_contact (k : ℕ) (Xq : List Pt) (hR : RestOK k Xq) {e : Pt × Pt}
    (he : e ∈ chain (Qp k :: (Xq ++ [O]))) {x : Pt} (hx : x ∈ seg e.1 e.2) (a : ℤ)
    (hV1 : pt3 (a : ℚ) 1 0 ∉ Qp k :: (Xq ++ [O])) (hV2 : pt3 (a : ℚ) 0 1 ∉ Qp k :: (Xq ++ [O]))
    (hxa : x 0 = a) (hx1 : 0 ≤ x 1) (hx2 : 0 ≤ x 2) (hx12 : x 1 + x 2 ≤ 1) :
    x = pt3 (a : ℚ) 0 0 := by
  obtain ⟨hL, hU, -, -⟩ := hR
  have hm := chain_mem _ he
  exact rl_face a (RV := fun v => v ∈ Qp k :: (Xq ++ [O])) (fun v hv => hL v hv) hV1 hV2
    (hL _ hm.1) (hU e he) hm.1 hm.2 hx hxa hx1 hx2 hx12

theorem plane_contact (k : ℕ) (Xq : List Pt) (hR : RestOK k Xq) {e : Pt × Pt}
    (he : e ∈ chain (Qp k :: (Xq ++ [O]))) {x : Pt} (hx : x ∈ seg e.1 e.2)
    (hsum : x 1 + x 2 = 1) (hx1 : 0 ≤ x 1) (hx1' : x 1 ≤ 1) (hx0 : 0 ≤ x 0) (hx0k : x 0 ≤ (k : ℚ)) :
    False := by
  obtain ⟨hL, hU, hC, hV⟩ := hR
  have hm := chain_mem _ he
  refine rl_plane (k : ℤ) (RV := fun v => v ∈ Qp k :: (Xq ++ [O])) (fun v hv => hL v hv) ?_ ?_
    (hL _ hm.1) (hU e he) hm.1 hm.2 hx hsum hx1 hx1' (by exact_mod_cast hx0) (by exact_mod_cast hx0k)
  · intro m h0 hk
    have hm' := hC m.toNat (by omega)
    have hc : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
      have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
      exact_mod_cast this
    unfold Cp at hm'
    rw [hc] at hm'
    exact hm'
  · intro m h0 hk
    have hm' := hV m.toNat (by omega)
    have hc : ((m.toNat : ℕ) : ℚ) = (m : ℚ) := by
      have : ((m.toNat : ℕ) : ℤ) = m := Int.toNat_of_nonneg h0
      exact_mod_cast this
    unfold Vp at hm'
    rw [hc] at hm'
    exact hm'

theorem chain_app2 (M : List Pt) (A B : Pt) : chain (M ++ [A, B]) = chain (M ++ [A]) ++ [(A, B)] :=
  chain_append_pair M A B

theorem T1 (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq) :
    ∀ x ∈ tri O (Vp 0) (Cp 0), x ∈ pset (O :: Vp 0 :: Vp k :: Qp k :: Xq) → x ∈ seg O (Vp 0) := by
  intro x hxt hxp
  obtain ⟨u, v, hu, hv, huv, hc⟩ := tri_coord hxt
  have hx0 : x 0 = 0 := by have := hc 0; simpa [O, Vp, Cp, pt3] using this
  have hx1 : x 1 = v := by have := hc 1; simpa [O, Vp, Cp, pt3] using this
  have hx2 : x 2 = u := by have := hc 2; simpa [O, Vp, Cp, pt3] using this
  rcases pset_cons2 hxp with h | ⟨e, he, hxe⟩
  · exact h
  · simp only [List.cons_append, chain_cons_cons, List.mem_cons] at he
    rcases he with he | he | he
    · subst he
      dsimp only at hxe
      obtain ⟨t, ht0, ht1, ht⟩ := seg_coord hxe
      have e0 := ht 0
      simp [Vp] at e0
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      have ht' : t = 0 := by
        have : t * k = 0 := by linarith
        rcases mul_eq_zero.1 this with h | h
        · exact h
        · exact absurd h hkq
      have hxV : x = Vp 0 := by
        funext i
        rw [ht i, ht']
        fin_cases i <;> simp [Vp]
      rw [hxV]; exact right_mem_seg _ _
    · subst he
      dsimp only at hxe
      obtain ⟨t, ht0, ht1, ht⟩ := seg_coord hxe
      have e0 := ht 0
      simp [Vp, Qp] at e0
      have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
      exact absurd (by linarith : (k : ℚ) = 0) hkq
    · have hR' := face_contact k Xq hR he hxe 0 (by have := hR.2.2.1 0 (Nat.zero_le _); simpa [Cp] using this)
        (by have := hR.2.2.2 0 (Nat.zero_le _); simpa [Vp] using this) (by simp [hx0])
        (by rw [hx1]; exact hv) (by rw [hx2]; exact hu) (by rw [hx1, hx2]; linarith)
      have : x = O := by rw [hR']; simp [O]
      rw [this]; exact left_mem_seg _ _

theorem chain_snoc2 (M : List Pt) (A B C : Pt) :
    chain (M ++ [A, B, C]) = chain (M ++ [A]) ++ [(A, B), (B, C)] := by
  have h1 := chain_app2 (M ++ [A]) B C
  have h2 := chain_app2 M A B
  simp only [List.append_assoc, List.singleton_append, List.cons_append, List.nil_append] at h1 h2 ⊢
  rw [h1, h2]
  simp

theorem chain_rest_C0 (k : ℕ) (Xq : List Pt) :
    chain (Qp k :: (Xq ++ [O, Cp 0])) = chain (Qp k :: (Xq ++ [O])) ++ [(O, Cp 0)] := by
  have := chain_app2 (Qp k :: Xq) O (Cp 0)
  simpa using this

theorem T2 (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq) :
    ∀ x ∈ tri (Cp 0) (Vp k) (Vp 0), x ∈ pset (Cp 0 :: Vp k :: (Qp k :: (Xq ++ [O]))) →
      x ∈ seg (Cp 0) (Vp k) := by
  intro x hxt hxp
  obtain ⟨u, v, hu, hv, huv, hc⟩ := tri_coord hxt
  have hx0 : x 0 = u * k := by have := hc 0; simp [O, Vp, Cp, pt3] at this; linarith
  have hx1 : x 1 = 1 - u - v := by have := hc 1; simp [O, Vp, Cp, pt3] at this; linarith
  have hx2 : x 2 = u + v := by have := hc 2; simp [O, Vp, Cp, pt3] at this; linarith
  have hsum : x 1 + x 2 = 1 := by linarith
  rcases pset_cons2 hxp with h | ⟨e, he, hxe⟩
  · exact h
  · rw [show (Qp k :: (Xq ++ [O]) ++ [Cp 0]) = Qp k :: (Xq ++ [O, Cp 0]) by simp] at he
    rw [chain_cons_cons, List.mem_cons, chain_rest_C0, List.mem_append, List.mem_singleton] at he
    rcases he with he | he | he
    · subst he
      dsimp only at hxe
      obtain ⟨t, ht0, ht1, ht⟩ := seg_coord hxe
      have e1 := ht 1
      have e2 := ht 2
      simp [Vp, Qp] at e1 e2
      have ht' : t = 0 := by linarith
      have hxV : x = Vp k := by
        funext i
        rw [ht i, ht']
        fin_cases i <;> simp [Vp, Qp]
      rw [hxV]; exact right_mem_seg _ _
    · exact (plane_contact k Xq hR he hxe hsum (by linarith) (by linarith)
        (by rw [hx0]; exact mul_nonneg hu (Nat.cast_nonneg k))
        (by rw [hx0]; nlinarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])).elim
    · subst he
      dsimp only at hxe
      obtain ⟨s, hs0, hs1, hs⟩ := seg_coord hxe
      have e1 := hs 1
      have e2 := hs 2
      simp [O, Cp] at e1 e2
      have hs' : s = 1 := by linarith
      have hxC : x = Cp 0 := by
        funext i
        rw [hs i, hs']
        fin_cases i <;> simp [O, Cp]
      rw [hxC]; exact left_mem_seg _ _

theorem chain_rest_CV (k : ℕ) (Xq : List Pt) :
    chain (Qp k :: (Xq ++ [O, Cp 0, Vp k])) = chain (Qp k :: (Xq ++ [O])) ++ [(O, Cp 0), (Cp 0, Vp k)] := by
  have := chain_snoc2 (Qp k :: Xq) O (Cp 0) (Vp k)
  simpa using this

theorem T3 (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq) :
    ∀ x ∈ tri (Vp k) (Qp k) (Cp k), x ∈ pset (Vp k :: Qp k :: (Xq ++ [O, Cp 0])) →
      x ∈ seg (Vp k) (Qp k) := by
  intro x hxt hxp
  obtain ⟨u, v, hu, hv, huv, hc⟩ := tri_coord hxt
  have hx0 : x 0 = k := by have := hc 0; simp [O, Vp, Qp, Cp, pt3] at this; linarith
  have hx1 : x 1 = v := by have := hc 1; simp [O, Vp, Qp, Cp, pt3] at this; linarith
  have hx2 : x 2 = 1 - u - v := by have := hc 2; simp [O, Vp, Qp, Cp, pt3] at this; linarith
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  rcases pset_cons2 hxp with h | ⟨e, he, hxe⟩
  · exact h
  · rw [show Qp k :: (Xq ++ [O, Cp 0] ++ [Vp k]) = Qp k :: (Xq ++ [O, Cp 0, Vp k]) by simp] at he
    rw [chain_rest_CV] at he
    simp only [List.mem_append, List.mem_cons, List.mem_singleton, List.not_mem_nil, or_false] at he
    rcases he with he | he | he
    · have hX := face_contact k Xq hR he hxe (k : ℤ)
        (by have := hR.2.2.1 k le_rfl; simpa [Cp] using this)
        (by have := hR.2.2.2 k le_rfl; simpa [Vp] using this)
        (by rw [hx0]; simp) (by rw [hx1]; exact hv) (by rw [hx2]; linarith) (by rw [hx1, hx2]; linarith)
      have : x = Qp k := by rw [hX]; simp [Qp]
      rw [this]; exact right_mem_seg _ _
    · subst he
      dsimp only at hxe
      obtain ⟨s, hs0, hs1, hs⟩ := seg_coord hxe
      have e0 := hs 0
      simp [O, Cp] at e0
      exact absurd (by linarith : (k : ℚ) = 0) hkq
    · subst he
      dsimp only at hxe
      obtain ⟨t, ht0, ht1, ht⟩ := seg_coord hxe
      have e0 := ht 0
      simp [Vp, Cp] at e0
      have ht' : t = 1 := by
        have h1 : t * (k : ℚ) = 1 * k := by rw [one_mul]; linarith
        exact mul_right_cancel₀ hkq h1
      have hxV : x = Vp k := by
        funext i
        rw [ht i, ht']
        fin_cases i <;> simp [Vp, Cp]
      rw [hxV]; exact left_mem_seg _ _

theorem T4 (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq) :
    ∀ x ∈ tri (Cp 0) (Cp k) (Vp k), x ∈ pset (Cp 0 :: Cp k :: (Qp k :: (Xq ++ [O]))) →
      x ∈ seg (Cp 0) (Cp k) := by
  intro x hxt hxp
  obtain ⟨u, v, hu, hv, huv, hc⟩ := tri_coord hxt
  have hx0 : x 0 = (u + v) * k := by have := hc 0; simp [O, Vp, Cp, pt3] at this; linarith
  have hx1 : x 1 = 1 - v := by have := hc 1; simp [O, Vp, Cp, pt3] at this; linarith
  have hx2 : x 2 = v := by have := hc 2; simp [O, Vp, Cp, pt3] at this; linarith
  have hsum : x 1 + x 2 = 1 := by linarith
  rcases pset_cons2 hxp with h | ⟨e, he, hxe⟩
  · exact h
  · rw [show (Qp k :: (Xq ++ [O]) ++ [Cp 0]) = Qp k :: (Xq ++ [O, Cp 0]) by simp] at he
    rw [chain_cons_cons, List.mem_cons, chain_rest_C0, List.mem_append, List.mem_singleton] at he
    rcases he with he | he | he
    · subst he
      dsimp only at hxe
      obtain ⟨t, ht0, ht1, ht⟩ := seg_coord hxe
      have e1 := ht 1
      have e2 := ht 2
      simp [Cp, Qp] at e1 e2
      have ht' : t = 0 := by linarith
      have hxC : x = Cp k := by
        funext i
        rw [ht i, ht']
        fin_cases i <;> simp [Cp, Qp]
      rw [hxC]; exact right_mem_seg _ _
    · exact (plane_contact k Xq hR he hxe hsum (by linarith) (by linarith)
        (by rw [hx0]; exact mul_nonneg (by linarith) (Nat.cast_nonneg k))
        (by rw [hx0]; nlinarith [(Nat.cast_nonneg k : (0 : ℚ) ≤ k)])).elim
    · subst he
      dsimp only at hxe
      obtain ⟨s, hs0, hs1, hs⟩ := seg_coord hxe
      have e1 := hs 1
      have e2 := hs 2
      simp [O, Cp] at e1 e2
      have hs' : s = 1 := by linarith
      have hxC : x = Cp 0 := by
        funext i
        rw [hs i, hs']
        fin_cases i <;> simp [O, Cp]
      rw [hxC]; exact left_mem_seg _ _

/-! ### Part 5: the chain of Delta moves for the bar -/

theorem edges_S0 (k : ℕ) (Xq : List Pt) :
    edges (O :: Vp 0 :: Vp k :: Qp k :: Xq) =
      (O, Vp 0) :: (Vp 0, Vp k) :: (Vp k, Qp k) :: chain (Qp k :: (Xq ++ [O])) := by
  rw [edges_cons3, List.cons_append, chain_cons_cons]

theorem edges_S2 (k : ℕ) (Xq : List Pt) :
    edges (O :: Cp 0 :: Vp k :: Qp k :: Xq) =
      (O, Cp 0) :: (Cp 0, Vp k) :: (Vp k, Qp k) :: chain (Qp k :: (Xq ++ [O])) := by
  rw [edges_cons3, List.cons_append, chain_cons_cons]

theorem pair_OC_CV (k : ℕ) : PairOK (O, Cp 0) (Cp 0, Vp k) := by
  intro x h1 h2
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  obtain ⟨t, ht0, ht1, ht⟩ := seg_coord h2
  have e2 := hs 2
  have f2 := ht 2
  simp [O, Cp, Vp] at e2 f2
  have ht' : t = 0 := by linarith
  have hxC : x = Cp 0 := by
    funext i
    rw [ht i, ht']
    fin_cases i <;> simp [Cp, Vp]
  rw [hxC]
  exact ⟨Or.inr rfl, Or.inl rfl⟩

theorem pair_OC_VQ (k : ℕ) (hk : 1 ≤ k) : PairOK (O, Cp 0) (Vp k, Qp k) := by
  intro x h1 h2
  exfalso
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  obtain ⟨t, ht0, ht1, ht⟩ := seg_coord h2
  have e0 := hs 0
  have f0 := ht 0
  simp [O, Cp, Vp, Qp] at e0 f0
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  exact hkq (by linarith)

theorem pair_CV_VQ (k : ℕ) (hk : 1 ≤ k) : PairOK (Cp 0, Vp k) (Vp k, Qp k) := by
  intro x h1 h2
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  obtain ⟨t, ht0, ht1, ht⟩ := seg_coord h2
  have e0 := hs 0
  have f0 := ht 0
  simp [Cp, Vp, Qp] at e0 f0
  have hkq : (k : ℚ) ≠ 0 := by exact_mod_cast (by omega : k ≠ 0)
  have hs' : s = 1 := by
    have h1' : s * (k : ℚ) = 1 * k := by rw [one_mul]; linarith
    exact mul_right_cancel₀ hkq h1'
  have hxV : x = Vp k := by
    funext i
    rw [hs i, hs']
    fin_cases i <;> simp [Cp, Vp]
  rw [hxV]
  exact ⟨Or.inr rfl, Or.inl rfl⟩

theorem pair_CV_f (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq) {p q : Pt}
    (hf : (p, q) ∈ chain (Qp k :: (Xq ++ [O]))) : PairOK (Cp 0, Vp k) (p, q) := by
  intro x h1 h2
  exfalso
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  have e1 := hs 1
  have e2 := hs 2
  have e0 := hs 0
  simp [Cp, Vp] at e0 e1 e2
  have hk0 : (0 : ℚ) ≤ k := Nat.cast_nonneg k
  exact plane_contact k Xq hR hf h2 (by linarith) (by linarith) (by linarith)
    (by nlinarith) (by nlinarith)

theorem mem_edges_of_chain (k : ℕ) (Xq : List Pt) {p q : Pt}
    (hf : (p, q) ∈ chain (Qp k :: (Xq ++ [O]))) :
    (p, q) ∈ edges (O :: Vp 0 :: Vp k :: Qp k :: Xq) := by
  rw [edges_S0]; exact List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hf))

theorem pair_OC_f (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq)
    (hS0 : Simple (O :: Vp 0 :: Vp k :: Qp k :: Xq)) {p q : Pt}
    (hf : (p, q) ∈ chain (Qp k :: (Xq ++ [O]))) : PairOK (O, Cp 0) (p, q) := by
  intro x h1 h2
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  have e0 := hs 0
  have e1 := hs 1
  have e2 := hs 2
  simp [O, Cp] at e0 e1 e2
  have hxO : x = O := by
    have hX := face_contact k Xq hR hf h2 0
      (by have := hR.2.2.1 0 (Nat.zero_le _); simpa [Cp] using this)
      (by have := hR.2.2.2 0 (Nat.zero_le _); simpa [Vp] using this)
      (by simp [e0]) (by rw [e1]; exact hs0) (by linarith) (by linarith)
    have : x = O := by rw [hX]; simp [O]
    exact this
  refine ⟨Or.inl hxO, ?_⟩
  exact vertex_on_edge hS0 (mem_edges_of_chain k Xq hf) (by rw [hxO]; simp) h2

theorem pair_VQ_f (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq)
    (hS0 : Simple (O :: Vp 0 :: Vp k :: Qp k :: Xq)) {p q : Pt}
    (hf : (p, q) ∈ chain (Qp k :: (Xq ++ [O]))) : PairOK (Vp k, Qp k) (p, q) := by
  intro x h1 h2
  obtain ⟨s, hs0, hs1, hs⟩ := seg_coord h1
  have e0 := hs 0
  have e1 := hs 1
  have e2 := hs 2
  simp [Vp, Qp] at e0 e1 e2
  have hxQ : x = Qp k := by
    have hX := face_contact k Xq hR hf h2 (k : ℤ)
      (by have := hR.2.2.1 k le_rfl; simpa [Cp] using this)
      (by have := hR.2.2.2 k le_rfl; simpa [Vp] using this)
      (by rw [e0]; simp) (by rw [e1]) (by rw [e2]; linarith) (by rw [e1, e2]; linarith)
    rw [hX]; simp [Qp]
  refine ⟨Or.inr ?_, ?_⟩
  · simp [hxQ, Qp]
  · exact vertex_on_edge hS0 (mem_edges_of_chain k Xq hf) (by rw [hxQ]; simp [Qp]) h2

theorem simple_S2 (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq)
    (hS0 : Simple (O :: Vp 0 :: Vp k :: Qp k :: Xq)) :
    Simple (O :: Cp 0 :: Vp k :: Qp k :: Xq) := by
  have hnd0 : (O :: Vp 0 :: Vp k :: Qp k :: Xq).Nodup := hS0.2.1
  have A := List.nodup_cons.1 hnd0
  have B := List.nodup_cons.1 A.2
  have Cc := List.nodup_cons.1 B.2
  have hQX : (Qp k :: Xq).Nodup := Cc.2
  have hVk : Vp k ∉ Qp k :: Xq := Cc.1
  have hOn : O ∉ Vp 0 :: Vp k :: Qp k :: Xq := A.1
  have hRLmem : ∀ y ∈ Qp k :: Xq, y ∈ Qp k :: (Xq ++ [O]) := by
    intro y hy
    rcases List.mem_cons.1 hy with h | h
    · exact List.mem_cons.2 (Or.inl h)
    · exact List.mem_cons.2 (Or.inr (List.mem_append_left _ h))
  have hO : O ∉ Cp 0 :: Vp k :: Qp k :: Xq := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · have := congrFun h 1
      simp [O, Cp] at this
    · exact hOn (List.mem_cons_of_mem _ h)
  have hC : Cp 0 ∉ Vp k :: Qp k :: Xq := by
    intro h
    rcases List.mem_cons.1 h with h | h
    · have := congrFun h 1
      simp [Cp, Vp] at this
    · exact hR.2.2.1 0 (Nat.zero_le _) (hRLmem _ h)
  refine ⟨by simp, List.nodup_cons.2 ⟨hO, List.nodup_cons.2 ⟨hC, List.nodup_cons.2 ⟨hVk, hQX⟩⟩⟩, ?_⟩
  intro e he e' he' hne
  rw [edges_S2] at he he'
  simp only [List.mem_cons] at he he'
  rcases he with rfl | rfl | rfl | he <;> rcases he' with rfl | rfl | rfl | he'
  · exact absurd rfl hne
  · exact pair_OC_CV _
  · exact pair_OC_VQ k hk
  · exact pair_OC_f k hk Xq hR hS0 he'
  · exact PairOK.symm' (pair_OC_CV _)
  · exact absurd rfl hne
  · exact pair_CV_VQ k hk
  · exact pair_CV_f k hk Xq hR he'
  · exact PairOK.symm' (pair_OC_VQ k hk)
  · exact PairOK.symm' (pair_CV_VQ k hk)
  · exact absurd rfl hne
  · exact pair_VQ_f k hk Xq hR hS0 he'
  · exact PairOK.symm' (pair_OC_f k hk Xq hR hS0 he)
  · exact PairOK.symm' (pair_CV_f k hk Xq hR he)
  · exact PairOK.symm' (pair_VQ_f k hk Xq hR hS0 he)
  · by_cases hee : e = e'
    · exact absurd hee hne
    · exact hS0.2.2 e (mem_edges_of_chain k Xq he) e' (mem_edges_of_chain k Xq he') hne


/-- the Delta-chain: the straightened hat is equivalent to the straightened turned polygon -/
theorem core_chain (k : ℕ) (hk : 1 ≤ k) (Xq : List Pt) (hR : RestOK k Xq)
    (hS0 : Simple (O :: Vp 0 :: Vp k :: Qp k :: Xq))
    (hT4 : Simple (O :: Cp 0 :: Cp k :: Qp k :: Xq)) :
    Equiv (O :: Vp 0 :: Vp k :: Qp k :: Xq) (O :: Cp 0 :: Cp k :: Qp k :: Xq) := by
  -- S1 : insert C0 between O and V0
  have hC0ne : ∀ y, Cp 0 ≠ y → True := fun _ _ => trivial
  have h1a : Vp 0 ∉ seg O (Cp 0) := by
    intro h
    obtain ⟨t, -, -, ht⟩ := seg_coord h
    have := ht 2
    simp [O, Cp, Vp] at this
  have h2a : O ∉ seg (Cp 0) (Vp 0) := by
    intro h
    obtain ⟨t, -, -, ht⟩ := seg_coord h
    have e1 := ht 1
    have e2 := ht 2
    simp [O, Cp, Vp] at e1 e2
    linarith
  have hS1 : Simple (O :: Cp 0 :: Vp 0 :: Vp k :: Qp k :: Xq) :=
    simple_insert hS0 (T1 k hk Xq hR) h1a h2a
  have e01 : Equiv (O :: Vp 0 :: Vp k :: Qp k :: Xq) (O :: Cp 0 :: Vp 0 :: Vp k :: Qp k :: Xq) := by
    have := delta_mid [] (Vp k :: Qp k :: Xq) (a := O) (b := Vp 0) (c := Cp 0)
      (by simpa using hS0) (by simpa using hS1) (by simpa using T1 k hk Xq hR)
    simpa using this
  -- S2 : remove V0
  have hS2 : Simple (O :: Cp 0 :: Vp k :: Qp k :: Xq) := simple_S2 k hk Xq hR hS0
  have e12 : Equiv (O :: Cp 0 :: Vp k :: Qp k :: Xq) (O :: Cp 0 :: Vp 0 :: Vp k :: Qp k :: Xq) := by
    have := delta_mid [O] (Qp k :: Xq) (a := Cp 0) (b := Vp k) (c := Vp 0)
      (by simpa using hS2) (by simpa using hS1)
      (by
        intro x hx hx'
        apply T2 k hk Xq hR x hx
        rw [pset_mid] at hx'
        simpa using hx')
    simpa using this
  -- S3 : insert C_k between V_k and Q
  have h1b : Qp k ∉ seg (Vp k) (Cp k) := by
    intro h
    obtain ⟨t, -, -, ht⟩ := seg_coord h
    have e1 := ht 1
    have e0 := ht 0
    simp [Cp, Vp, Qp] at e1 e0
    have ht0 : t = 0 := by linarith
    have := ht 2
    simp [Cp, Vp, Qp, ht0] at this
  have h2b : Vp k ∉ seg (Cp k) (Qp k) := by
    intro h
    obtain ⟨t, -, -, ht⟩ := seg_coord h
    have e2 := ht 2
    simp [Cp, Vp, Qp] at e2
  have hS3 : Simple (O :: Cp 0 :: Vp k :: Cp k :: Qp k :: Xq) := by
    have := simple_insert_mid [O, Cp 0] Xq (a := Vp k) (b := Qp k) (p := Cp k)
      (by simpa using hS2) (by
        intro x hx hx'
        apply T3 k hk Xq hR x hx
        rw [pset_mid] at hx'
        simpa using hx') h1b h2b
    simpa using this
  have e23 : Equiv (O :: Cp 0 :: Vp k :: Qp k :: Xq) (O :: Cp 0 :: Vp k :: Cp k :: Qp k :: Xq) := by
    have := delta_mid [O, Cp 0] Xq (a := Vp k) (b := Qp k) (c := Cp k)
      (by simpa using hS2) (by simpa using hS3)
      (by
        intro x hx hx'
        apply T3 k hk Xq hR x hx
        rw [pset_mid] at hx'
        simpa using hx')
    simpa using this
  -- S4 = the straightened turned polygon
  have e34 : Equiv (O :: Cp 0 :: Cp k :: Qp k :: Xq) (O :: Cp 0 :: Vp k :: Cp k :: Qp k :: Xq) := by
    have := delta_mid [O] (Qp k :: Xq) (a := Cp 0) (b := Cp k) (c := Vp k)
      (by simpa using hT4) (by simpa using hS3)
      (by
        intro x hx hx'
        apply T4 k hk Xq hR x hx
        rw [pset_mid] at hx'
        simpa using hx')
    simpa using this
  exact e01.trans (e12.symm.trans (e23.trans e34.symm))


/-! ### Part 6: words -/

theorem upt_0 : upt 0 = pt3 1 0 0 := by ext i; fin_cases i <;> simp [upt, toPt, unit, pt3]
theorem upt_2 : upt 2 = pt3 0 1 0 := by ext i; fin_cases i <;> simp [upt, toPt, unit, pt3]
theorem upt_3 : upt 3 = pt3 0 (-1) 0 := by ext i; fin_cases i <;> simp [upt, toPt, unit, pt3]
theorem upt_4 : upt 4 = pt3 0 0 1 := by ext i; fin_cases i <;> simp [upt, toPt, unit, pt3]
theorem upt_5 : upt 5 = pt3 0 0 (-1) := by ext i; fin_cases i <;> simp [upt, toPt, unit, pt3]

theorem isLat_pt3 (a b c : ℤ) : IsLat (pt3 a b c) := by
  intro j; fin_cases j
  · exact ⟨a, by simp [pt3]⟩
  · exact ⟨b, by simp [pt3]⟩
  · exact ⟨c, by simp [pt3]⟩

theorem ptwalk_rep3 (n : ℕ) : ∀ (a : ℚ) (b c : ℚ),
    ptwalk (pt3 a b c) (List.replicate n 0) = (List.range n).map (fun j : ℕ => pt3 (a + (j : ℚ)) b c) := by
  induction n with
  | zero => intro a b c; simp
  | succ n ih =>
    intro a b c
    have hu : usum (List.replicate n 0) = (n : ℚ) • upt 0 := by
      rw [LemmaM.usum_rep]
    have hp : pt3 a b c + usum (List.replicate n 0) = pt3 (a + n) b c := by
      rw [hu, upt_0]; ext i; fin_cases i <;> simp [pt3]
    rw [List.replicate_succ', ptwalk_append, ih, hp]
    simp only [List.range_succ, List.map_append, List.map_singleton, ptwalk_cons, ptwalk_nil,
      List.append_nil]

theorem usum_rep0 (k : ℕ) : usum (List.replicate k 0) = Qp k := by
  rw [LemmaM.usum_rep, upt_0]; ext i; fin_cases i <;> simp [Qp, pt3]

theorem usum_hat (k : ℕ) (R : List ℕ) :
    usum (4 :: (List.replicate k 0 ++ 5 :: R)) = Qp k + usum R := by
  rw [usum_cons, usum_append, usum_cons, usum_rep0, upt_4, upt_5]
  have e : pt3 0 0 1 + pt3 0 0 (-1) = (0 : Pt) := by ext i; fin_cases i <;> simp [pt3]
  calc pt3 0 0 1 + (Qp k + (pt3 0 0 (-1) + usum R))
      = Qp k + (pt3 0 0 1 + pt3 0 0 (-1) + usum R) := by abel
    _ = Qp k + usum R := by rw [e, zero_add]

theorem O_eq' : (0 : Pt) = O := by ext i; fin_cases i <;> simp [O, pt3]

theorem wpoly_hat (k : ℕ) (R : List ℕ) :
    wpoly (4 :: (List.replicate k 0 ++ 5 :: R)) =
      O :: ((List.range (k + 1)).map Vp ++ ptwalk (Qp k) R) := by
  unfold wpoly
  rw [O_eq', ptwalk_cons, upt_4]
  have h0 : O + pt3 0 0 1 = pt3 ((0 : ℕ) : ℚ) 0 1 := by ext i; fin_cases i <;> simp [O, pt3]
  rw [h0, ptwalk_append, ptwalk_rep3, ptwalk_cons, upt_5]
  have hk : pt3 ((0 : ℕ) : ℚ) 0 1 + usum (List.replicate k 0) = Vp k := by
    rw [usum_rep0]; ext i; fin_cases i <;> simp [Vp, Qp, pt3]
  rw [hk]
  have h5 : Vp k + pt3 0 0 (-1) = Qp k := by ext i; fin_cases i <;> simp [Vp, Qp, pt3]
  rw [h5]
  have hmap : (List.range k).map (fun j : ℕ => pt3 (((0 : ℕ) : ℚ) + (j : ℚ)) 0 1) =
      (List.range k).map Vp := by
    apply List.map_congr_left; intro j _; simp [Vp]
  rw [hmap, List.range_succ, List.map_append, List.map_singleton]
  simp [List.append_assoc]

theorem wpoly_turn (k : ℕ) (R : List ℕ) :
    wpoly (2 :: (List.replicate k 0 ++ 3 :: R)) =
      O :: ((List.range (k + 1)).map Cp ++ ptwalk (Qp k) R) := by
  unfold wpoly
  rw [O_eq', ptwalk_cons, upt_2]
  have h0 : O + pt3 0 1 0 = pt3 ((0 : ℕ) : ℚ) 1 0 := by ext i; fin_cases i <;> simp [O, pt3]
  rw [h0, ptwalk_append, ptwalk_rep3, ptwalk_cons, upt_3]
  have hk : pt3 ((0 : ℕ) : ℚ) 1 0 + usum (List.replicate k 0) = Cp k := by
    rw [usum_rep0]; ext i; fin_cases i <;> simp [Cp, Qp, pt3]
  rw [hk]
  have h3 : Cp k + pt3 0 (-1) 0 = Qp k := by ext i; fin_cases i <;> simp [Cp, Qp, pt3]
  rw [h3]
  have hmap : (List.range k).map (fun j : ℕ => pt3 (((0 : ℕ) : ℚ) + (j : ℚ)) 1 0) =
      (List.range k).map Cp := by
    apply List.map_congr_left; intro j _; simp [Cp]
  rw [hmap, List.range_succ, List.map_append, List.map_singleton]
  simp [List.append_assoc]

theorem equiv_head (x : Pt) (L : List Pt) : Equiv (x :: L) (L ++ [x]) := by
  have h := Equiv.rotate (x :: L) 1
  simpa using h

theorem equiv_head' (x : Pt) (L : List Pt) : Equiv (L ++ [x]) (x :: L) :=
  (equiv_head x L).symm

theorem isAffInj_add (a : Pt) : IsAffInj (fun x : Pt => x + a) :=
  ⟨LinearMap.id, a, Function.injective_id, fun x => by simp⟩

/-- a run of `m+1` letters `0` after the letter `x`, followed by the letter `y`, straightens to
    the bar `a, b` with `a = upt x`, `b = a + Qp (m+1)`, and the rest `ptwalk Qp R` -/
theorem straight_gen (x y m : ℕ) (R : List ℕ) (hR : R ≠ []) (hxy : upt x + upt y = 0)
    (hP : IsPolygon (x :: (List.replicate (m + 1) 0 ++ y :: R))) :
    Simple (0 :: upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R) ∧
    Equiv (wpoly (x :: (List.replicate (m + 1) 0 ++ y :: R)))
      (0 :: upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R) := by
  have hsumW := ((isPolygon_iff _).1 hP).2.2.1
  have hsumR : Qp (m + 1) + usum R = 0 := by
    rw [usum_cons, usum_append, usum_cons, usum_rep0] at hsumW
    calc Qp (m + 1) + usum R
        = (upt x + (Qp (m + 1) + (upt y + usum R))) - (upt x + upt y) := by abel
      _ = 0 := by rw [hsumW, hxy, sub_self]
  have hrot : rotate1 (x :: (List.replicate (m + 1) 0 ++ y :: R)) =
      List.replicate (m + 1) 0 ++ y :: (R ++ [x]) := by
    simp [rotate1]
  have hP' := isPolygon_rotate1 hP
  rw [hrot] at hP'
  have E1 := equiv_rotate1 hP
  rw [hrot] at E1
  have hW : Simple (ptwalk 0 (List.replicate (m + 1) 0 ++ y :: (R ++ [x]))) :=
    simple_wpoly hP'
  obtain ⟨hS2, hE2⟩ := LemmaM.walk_claim 0 0 m (y :: (R ++ [x])) (by simp) hW
  rw [zero_add, usum_rep0] at hS2 hE2
  have hEq2 : Equiv (wpoly (x :: (List.replicate (m + 1) 0 ++ y :: R)))
      (0 :: ptwalk (Qp (m + 1)) (y :: (R ++ [x]))) :=
    E1.trans hE2
  have hq : Qp (m + 1) + upt x + upt y = Qp (m + 1) := by
    rw [add_assoc, hxy, add_zero]
  have hLmap : (0 :: ptwalk (Qp (m + 1)) (y :: (R ++ [x]))).map (fun z => z + upt x) =
      upt x :: (Qp (m + 1) + upt x) :: (ptwalk (Qp (m + 1)) R ++ [0]) := by
    rw [List.map_cons, ← ptwalk_translate, zero_add, ptwalk_cons, hq, ptwalk_append, hsumR]
    simp [ptwalk_cons]
  have hSimpleL : Simple (upt x :: (Qp (m + 1) + upt x) :: (ptwalk (Qp (m + 1)) R ++ [0])) := by
    rw [← hLmap]; exact Simple.map (isAffInj_add (upt x)) hS2
  have hS0 : Simple (0 :: upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R) := by
    have := (simple_mid [0] (upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R)).2
      (by simpa using hSimpleL)
    simpa using this
  have hE3 : Equiv (0 :: ptwalk (Qp (m + 1)) (y :: (R ++ [x])))
      (upt x :: (Qp (m + 1) + upt x) :: (ptwalk (Qp (m + 1)) R ++ [0])) := by
    rw [← hLmap]; exact Equiv.translate _ _
  have hE4 : Equiv (upt x :: (Qp (m + 1) + upt x) :: (ptwalk (Qp (m + 1)) R ++ [0]))
      (0 :: upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R) := by
    have := equiv_head' 0 (upt x :: (Qp (m + 1) + upt x) :: ptwalk (Qp (m + 1)) R)
    simpa using this
  exact ⟨hS0, hEq2.trans (hE3.trans hE4)⟩


theorem ptwalk_head (Q : Pt) {R : List ℕ} (hR : R ≠ []) : ∃ Xq, ptwalk Q R = Q :: Xq := by
  obtain ⟨d, ds, rfl⟩ := List.exists_cons_of_ne_nil hR
  exact ⟨_, rfl⟩

theorem Cp_inj : Function.Injective (fun j : ℕ => Cp j) := by
  intro a b h
  have := congrFun h 0
  simp [Cp, pt3] at this
  exact_mod_cast this

theorem Vp_inj : Function.Injective (fun j : ℕ => Vp j) := by
  intro a b h
  have := congrFun h 0
  simp [Vp, pt3] at this
  exact_mod_cast this

/-- the normalized crank: the hat with bar letters `4 0^k 5` and the turned hat `2 0^k 3` -/
theorem isLat_Qp (k : ℕ) : IsLat (Qp k) := by
  have := isLat_pt3 (k : ℤ) 0 0
  simpa [Qp] using this

theorem isLat_Vp (k : ℕ) : IsLat (Vp k) := by
  have := isLat_pt3 (k : ℤ) 0 1
  simpa [Vp] using this

theorem isLat_O : IsLat O := by
  have := isLat_pt3 0 0 0
  simpa [O] using this

theorem Vp_ne_O (j : ℕ) : Vp j ≠ O := fun h => by
  have := congrFun h 2
  simp [Vp, O, pt3] at this

theorem Cp_ne_O (j : ℕ) : Cp j ≠ O := fun h => by
  have := congrFun h 1
  simp [Cp, O, pt3] at this

/-- normalized crank: hat `4 0^k 5 R` and turned hat `2 0^k 3 R` are equivalent polygons -/
theorem crankN (k : ℕ) (hk : 1 ≤ k) (R : List ℕ) (hR6 : ∀ d ∈ R, d < 6)
    (hP : IsPolygon (4 :: (List.replicate k 0 ++ 5 :: R)))
    (HF : ∀ j ≤ k, Cp j ∉ wpoly (4 :: (List.replicate k 0 ++ 5 :: R))) :
    IsPolygon (2 :: (List.replicate k 0 ++ 3 :: R)) ∧
    Equiv (wpoly (4 :: (List.replicate k 0 ++ 5 :: R)))
      (wpoly (2 :: (List.replicate k 0 ++ 3 :: R))) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  have hPW := (isPolygon_iff _).1 hP
  have hlen := hPW.1
  have hsumH := hPW.2.2.1
  have hndH := hPW.2.2.2
  rw [usum_hat] at hsumH
  have hRne : R ≠ [] := by
    rintro rfl
    simp only [usum_nil, add_zero] at hsumH
    have := congrFun hsumH 0
    simp [Qp, pt3] at this
    linarith [(Nat.cast_nonneg m : (0:ℚ) ≤ m)]
  have hend : Qp (m + 1) + usum R = O := by rw [← O_eq']; exact hsumH
  obtain ⟨Xq, hXq⟩ := ptwalk_head (Qp (m + 1)) hRne
  rw [wpoly_hat, hXq] at hndH HF
  have hnd0 : O ∉ (List.map Vp (List.range (m + 1 + 1)) ++ Qp (m + 1) :: Xq) :=
    (List.nodup_cons.1 hndH).1
  have hdis := List.disjoint_of_nodup_append (List.nodup_cons.1 hndH).2
  have hVnot : ∀ j ≤ m + 1, Vp j ∉ Qp (m + 1) :: Xq := fun j hj hmem =>
    hdis (List.mem_map_of_mem (f := Vp) (List.mem_range.2 (by omega))) hmem
  have hCnot : ∀ j ≤ m + 1, Cp j ∉ Qp (m + 1) :: Xq := fun j hj hmem =>
    HF j hj (List.mem_cons_of_mem _ (List.mem_append_right _ hmem))
  have hOX : O ∉ Qp (m + 1) :: Xq := fun h => hnd0 (List.mem_append_right _ h)
  have hrestNd : (Qp (m + 1) :: Xq).Nodup :=
    (List.nodup_append.1 (List.nodup_cons.1 hndH).2).2.1
  have hlenT : 4 ≤ (2 :: (List.replicate (m + 1) 0 ++ 3 :: R)).length := by
    simp only [List.length_cons, List.length_append, List.length_replicate] at hlen ⊢
    omega
  have hl6T : ∀ d ∈ (2 :: (List.replicate (m + 1) 0 ++ 3 :: R)), d < 6 := by
    intro d hd
    rw [List.mem_cons, List.mem_append, List.mem_cons] at hd
    rcases hd with h | h | h | h
    · omega
    · obtain ⟨_, h'⟩ := List.mem_replicate.1 h
      omega
    · omega
    · exact hR6 d h
  have hsumT : usum (2 :: (List.replicate (m + 1) 0 ++ 3 :: R)) = 0 := by
    rw [usum_cons, usum_append, usum_cons, usum_rep0]
    have e : upt 2 + upt 3 = (0 : Pt) := by
      rw [upt_2, upt_3]; ext i; fin_cases i <;> simp [pt3]
    calc upt 2 + (Qp (m + 1) + (upt 3 + usum R))
        = (upt 2 + upt 3) + (Qp (m + 1) + usum R) := by abel
      _ = 0 := by rw [e, hsumH, zero_add]
  have hndT : (wpoly (2 :: (List.replicate (m + 1) 0 ++ 3 :: R))).Nodup := by
    rw [wpoly_turn, hXq]
    refine List.nodup_cons.2 ⟨?_, List.nodup_append.2 ⟨List.Nodup.map Cp_inj List.nodup_range,
      hrestNd, ?_⟩⟩
    · intro h
      rcases List.mem_append.1 h with h | h
      · obtain ⟨j, _, hj⟩ := List.mem_map.1 h
        exact Cp_ne_O j hj
      · exact hOX h
    · intro a ha b hb
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
      intro h
      exact hCnot j (by simp at hj; omega) (by rw [h]; exact hb)
  have hPT : IsPolygon (2 :: (List.replicate (m + 1) 0 ++ 3 :: R)) :=
    (isPolygon_iff _).2 ⟨hlenT, hl6T, hsumT, hndT⟩
  have hxy4 : upt 4 + upt 5 = (0 : Pt) := by
    rw [upt_4, upt_5]; ext i; fin_cases i <;> simp [pt3]
  have hxy2 : upt 2 + upt 3 = (0 : Pt) := by
    rw [upt_2, upt_3]; ext i; fin_cases i <;> simp [pt3]
  obtain ⟨hS4, hE4⟩ := straight_gen 4 5 m R hRne hxy4 hP
  obtain ⟨hS2, hE2⟩ := straight_gen 2 3 m R hRne hxy2 hPT
  have hV0 : upt 4 = Vp 0 := by rw [upt_4]; ext i; fin_cases i <;> simp [Vp, pt3]
  have hVk : Qp (m + 1) + upt 4 = Vp (m + 1) := by
    rw [upt_4]; ext i; fin_cases i <;> simp [Qp, Vp, pt3]
  have hC0 : upt 2 = Cp 0 := by rw [upt_2]; ext i; fin_cases i <;> simp [Cp, pt3]
  have hCk : Qp (m + 1) + upt 2 = Cp (m + 1) := by
    rw [upt_2]; ext i; fin_cases i <;> simp [Qp, Cp, pt3]
  rw [O_eq', hXq, hVk, hV0] at hS4 hE4
  rw [O_eq', hXq, hCk, hC0] at hS2 hE2
  have hR : RestOK (m + 1) Xq := by
    unfold RestOK
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro v hv
      rcases List.mem_cons.1 hv with h | h
      · rw [h]; exact isLat_Qp _
      · rcases List.mem_append.1 h with h' | h'
        · have hm : v ∈ ptwalk (Qp (m + 1)) R := by
            rw [hXq]; exact List.mem_cons_of_mem _ h'
          exact ptwalk_lat (isLat_Qp _) R v hm
        · rw [List.mem_singleton.1 h']; exact isLat_O
    · intro e he
      have he2 : e ∈ chain (ptwalk (Qp (m + 1)) R ++ [Qp (m + 1) + usum R]) := by
        rw [hend, hXq]
        exact he
      exact chain_ptwalk_unit R hR6 _ e he2
    · intro j hj hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hCnot j hj (by simp [h])
      · rcases List.mem_append.1 h with h' | h'
        · exact hCnot j hj (List.mem_cons_of_mem _ h')
        · exact Cp_ne_O j (List.mem_singleton.1 h')
    · intro j hj hmem
      rcases List.mem_cons.1 hmem with h | h
      · exact hVnot j hj (by simp [h])
      · rcases List.mem_append.1 h with h' | h'
        · exact hVnot j hj (List.mem_cons_of_mem _ h')
        · exact Vp_ne_O j (List.mem_singleton.1 h')
  have hCore := core_chain (m + 1) hk Xq hR hS4 hS2
  exact ⟨hPT, hE4.trans (hCore.trans hE2.symm)⟩


theorem mem_ptwalk_add (v t : Pt) (l : List ℕ) (x : Pt) :
    x ∈ ptwalk (v + t) l ↔ x - t ∈ ptwalk v l := by
  rw [ptwalk_translate, List.mem_map]
  constructor
  · rintro ⟨y, hy, rfl⟩
    simpa using hy
  · intro h
    exact ⟨x - t, h, by simp⟩

theorem length_ptwalk (v : Pt) (l : List ℕ) : (ptwalk v l).length = l.length := by
  induction l generalizing v with
  | nil => simp
  | cons d l ih => simp [ih]

theorem neg_usum_of {A B : List ℕ} (h : usum A + usum B = 0) : usum B = -usum A := by
  rw [eq_neg_iff_add_eq_zero, add_comm]; exact h

theorem wpoly_rot_mem (A B : List ℕ) (h : usum A + usum B = 0) (x : Pt) :
    x ∈ wpoly (B ++ A) ↔ x + usum A ∈ wpoly (A ++ B) := by
  have hB := neg_usum_of h
  have e1 : x ∈ ptwalk 0 B ↔ x + usum A ∈ ptwalk (usum A) B := by
    have := mem_ptwalk_add 0 (usum A) B (x + usum A)
    rw [zero_add, add_sub_cancel_right] at this
    exact this.symm
  have e2 : x ∈ ptwalk (-usum A) A ↔ x + usum A ∈ ptwalk 0 A := by
    have := mem_ptwalk_add 0 (-usum A) A x
    rw [zero_add, sub_neg_eq_add] at this
    exact this
  unfold wpoly
  rw [ptwalk_append, ptwalk_append, zero_add, zero_add, hB, List.mem_append, List.mem_append,
    e1, e2, or_comm]

theorem equiv_rot_word (A B : List ℕ) (h : usum A + usum B = 0) :
    Equiv (wpoly (A ++ B)) (wpoly (B ++ A)) := by
  have hB := neg_usum_of h
  have E1 := Equiv.rotate (wpoly (A ++ B)) (ptwalk 0 A).length
  have hrot : (wpoly (A ++ B)).rotate (ptwalk 0 A).length =
      ptwalk (usum A) B ++ ptwalk 0 A := by
    unfold wpoly
    rw [ptwalk_append, zero_add]
    exact rot_mid _ _
  rw [hrot] at E1
  have E2 := Equiv.translate (ptwalk (usum A) B ++ ptwalk 0 A) (-usum A)
  have f1 : (ptwalk (usum A) B).map (· + -usum A) = ptwalk 0 B := by
    rw [← ptwalk_translate, add_neg_cancel]
  have f2 : (ptwalk 0 A).map (· + -usum A) = ptwalk (usum B) A := by
    rw [← ptwalk_translate, zero_add, hB]
  have hmap : (ptwalk (usum A) B ++ ptwalk 0 A).map (· + -usum A) = wpoly (B ++ A) := by
    rw [List.map_append, f1, f2]
    unfold wpoly
    rw [ptwalk_append, zero_add]
  rw [hmap] at E2
  exact E1.trans E2

theorem isPolygon_rot {A B : List ℕ} (h : IsPolygon (A ++ B)) : IsPolygon (B ++ A) := by
  rw [isPolygon_iff] at h ⊢
  obtain ⟨h4, hl, hs, hnd⟩ := h
  refine ⟨by simp only [List.length_append] at h4 ⊢; omega, ?_, ?_, ?_⟩
  · intro d hd
    exact hl d (by simp only [List.mem_append] at hd ⊢; tauto)
  · rw [usum_append] at hs ⊢
    rw [add_comm]; exact hs
  · have hs' : usum A + usum B = 0 := by rw [usum_append] at hs; exact hs
    have hmapEq : (wpoly (A ++ B)).map (· + usum B) = ptwalk (usum B) A ++ ptwalk 0 B := by
      unfold wpoly
      rw [ptwalk_append, zero_add, List.map_append]
      have f1 : (ptwalk 0 A).map (· + usum B) = ptwalk (usum B) A := by
        rw [← ptwalk_translate, zero_add]
      have f2 : (ptwalk (usum A) B).map (· + usum B) = ptwalk 0 B := by
        rw [← ptwalk_translate, hs']
      rw [f1, f2]
    have hperm : (wpoly (B ++ A)).Perm ((wpoly (A ++ B)).map (· + usum B)) := by
      rw [hmapEq]; unfold wpoly; rw [ptwalk_append, zero_add]; exact List.perm_append_comm
    exact (hperm.nodup_iff).2 (List.Nodup.map (add_left_injective _) hnd)

theorem take_hat (pre : List ℕ) (k b : ℕ) (post : List ℕ) (j : ℕ) (hj : j ≤ k) :
    (hatW pre k b post).take (pre.length + 1 + j) = pre ++ 4 :: List.replicate j b := by
  unfold hatW
  rw [show pre.length + 1 + j = pre.length + (1 + j) by omega, List.take_add]
  simp [List.take_of_length_le]
  rw [show 1 + j = j + 1 by omega, List.take_succ_cons,
    List.take_append_of_le_length (by rw [List.length_replicate]; exact hj),
    List.take_replicate, Nat.min_eq_left hj]

theorem toPt_sub_add (v : V3) (d e : ℕ) : toPt (v - unit d + unit e) = toPt v - upt d + upt e := by
  unfold upt
  ext i; fin_cases i <;> simp [toPt]


theorem norm_table : ∀ b, b < 4 → ∀ c, c < 4 → c / 2 ≠ b / 2 →
    ∃ s, s < 48 ∧ Lean42.Certs.symF s b = 0 ∧ Lean42.Certs.symF s c = 2 ∧
      Lean42.Certs.symF s 4 = 4 := by
  decide +kernel

theorem inv_table : ∀ s, s < 48 → ∃ t, t < 48 ∧
    ∀ d, d < 6 → Lean42.Certs.symF t (Lean42.Certs.symF s d) = d := by
  decide +kernel

theorem pull_back {g h : ℕ → ℕ} (hg : IsSym g) (hh : IsSym h) (hgh : ∀ d, d < 6 → h (g d) = d)
    {w1 w2 : List ℕ} (hw1 : ∀ d ∈ w1, d < 6) (hw2 : ∀ d ∈ w2, d < 6)
    (E : Equiv (wpoly (w1.map g)) (wpoly (w2.map g))) : Equiv (wpoly w1) (wpoly w2) := by
  have E' := Equiv.map (isAffInj_symMat hh) E
  rw [wpoly_map hg w1 hw1, wpoly_map hg w2 hw2, List.map_map, List.map_map] at E'
  have hfun : (symMat h ∘ symMat g) = id := by
    funext x
    have h0 : (h ∘ g) 0 = 0 := hgh 0 (by norm_num)
    have h2 : (h ∘ g) 2 = 2 := hgh 2 (by norm_num)
    have h4 : (h ∘ g) 4 = 4 := hgh 4 (by norm_num)
    have hc : symMat (h ∘ g) x = symMat id x := by
      unfold symMat
      rw [h0, h2, h4]
      rfl
    show symMat h (symMat g x) = x
    rw [symMat_comp hg hh x, hc, symMat_id]
  rw [hfun, List.map_id, List.map_id] at E'
  exact E'


theorem Cp_eq (j : ℕ) : Cp j = (j : ℚ) • upt 0 + upt 2 := by
  ext i; fin_cases i <;> simp [Cp, upt, toPt, unit, pt3]

theorem usum_comm0 {A B : List ℕ} (h : IsPolygon (A ++ B)) : usum A + usum B = 0 := by
  have := ((isPolygon_iff _).1 h).2.2.1
  rwa [usum_append] at this

theorem crankCore (g h : ℕ → ℕ) (hg : IsSym g) (hh : IsSym h)
    (hgh : ∀ d, d < 6 → h (g d) = d)
    (pre post : List ℕ) (k b c : ℕ) (hk : 1 ≤ k) (hb : b < 4) (hc : c < 4)
    (hgb : g b = 0) (hgc : g c = 2) (hg4 : g 4 = 4)
    (hP : IsPolygon (hatW pre k b post))
    (HF : ∀ t, t ≤ k → vtx (hatW pre k b post) (pre.length + 1 + t) - unit 4 + unit c ∉
      vset (hatW pre k b post)) :
    IsPolygon (turnW pre k b c post) ∧ Equiv (wpoly (hatW pre k b post))
      (wpoly (turnW pre k b c post)) := by
  have hl6 : ∀ d ∈ hatW pre k b post, d < 6 := ((isPolygon_iff _).1 hP).2.1
  have g5 : g 5 = 5 := by
    have h5 := hg.rev_eq (d := 4) (by norm_num)
    rw [hg4] at h5
    exact h5
  have hgrc : g (rev c) = 3 := by
    rw [hg.rev_eq (d := c) (by omega), hgc]; rfl
  have hrevc : rev c < 6 := by
    unfold rev; split_ifs <;> omega
  have hpre : ∀ d ∈ pre, d < 6 := fun d hd => hl6 d (by unfold hatW; simp [hd])
  have hpost : ∀ d ∈ post, d < 6 := fun d hd => hl6 d (by unfold hatW; simp [hd])
  have hlT : ∀ d ∈ turnW pre k b c post, d < 6 := by
    intro d hd
    unfold turnW at hd
    simp only [List.mem_append, List.mem_cons] at hd
    rcases hd with h1 | h1 | h1 | h1 | h1
    · exact hpre d h1
    · omega
    · obtain ⟨_, h'⟩ := List.mem_replicate.1 h1
      omega
    · rw [h1]; exact hrevc
    · exact hpost d h1
  have hmapHat : (hatW pre k b post).map g =
      pre.map g ++ (4 :: (List.replicate k 0 ++ 5 :: post.map g)) := by
    unfold hatW
    simp [List.map_append, List.map_replicate, hgb, hg4, g5]
  have hmapTurn : (turnW pre k b c post).map g =
      pre.map g ++ (2 :: (List.replicate k 0 ++ 3 :: post.map g)) := by
    unfold turnW
    simp [List.map_append, List.map_replicate, hgb, hgc, hgrc]
  have hPm : IsPolygon (pre.map g ++ (4 :: (List.replicate k 0 ++ 5 :: post.map g))) := by
    rw [← hmapHat]; exact isPolygon_map hg hP
  have hsumPY := usum_comm0 hPm
  have hPYP := isPolygon_rot hPm
  have hYP' : IsPolygon (4 :: (List.replicate k 0 ++ 5 :: (post.map g ++ pre.map g))) := by
    simpa [List.append_assoc] using hPYP
  have hb6 : b < 6 := by omega
  have hc6 : c < 6 := by omega
  have hvtx : ∀ j, j ≤ k → toPt (vtx (hatW pre k b post) (pre.length + 1 + j)) =
      usum pre + (upt 4 + (j : ℚ) • upt b) := by
    intro j hj
    have hle : pre.length + 1 + j ≤ (hatW pre k b post).length := by
      unfold hatW; simp; omega
    rw [toPt_vtx _ _ hle, take_hat pre k b post j hj, usum_append, usum_cons, LemmaM.usum_rep]
  have HF_N : ∀ j, j ≤ k → Cp j ∉ wpoly (4 :: (List.replicate k 0 ++ 5 :: (post.map g ++ pre.map g))) := by
    intro j hj hmem
    have hmem2 : Cp j ∈ wpoly ((4 :: (List.replicate k 0 ++ 5 :: post.map g)) ++ pre.map g) := by
      have e : (4 :: (List.replicate k 0 ++ 5 :: post.map g)) ++ pre.map g =
          4 :: (List.replicate k 0 ++ 5 :: (post.map g ++ pre.map g)) := by
        simp [List.append_assoc]
      rw [e]; exact hmem
    rw [wpoly_rot_mem (pre.map g) (4 :: (List.replicate k 0 ++ 5 :: post.map g)) hsumPY] at hmem2
    rw [← hmapHat, wpoly_map hg _ hl6] at hmem2
    obtain ⟨z, hz, hzeq⟩ := List.mem_map.1 hmem2
    have hkey : symMat g (toPt (vtx (hatW pre k b post) (pre.length + 1 + j) - unit 4 + unit c)) =
        Cp j + usum (pre.map g) := by
      rw [toPt_sub_add, hvtx j hj, usum_map hg pre hpre]
      have hlin : usum pre + (upt 4 + (j : ℚ) • upt b) - upt 4 + upt c =
          usum pre + (j : ℚ) • upt b + upt c := by abel
      rw [hlin, symMat_add, symMat_add, symMat_smul, symMat_upt hg hb6, hgb,
        symMat_upt hg hc6, hgc, Cp_eq]
      abel
    have hzu := (isAffInj_symMat hg).injective (hzeq.trans hkey.symm)
    rw [← vset_map, List.mem_map] at hz
    obtain ⟨v, hv, hvz⟩ := hz
    have hvu : v = vtx (hatW pre k b post) (pre.length + 1 + j) - unit 4 + unit c :=
      toPt_inj (hvz.trans hzu)
    exact HF j hj (hvu ▸ hv)
  have hR6 : ∀ d ∈ post.map g ++ pre.map g, d < 6 := by
    intro d hd
    rcases List.mem_append.1 hd with hd | hd
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact hg.1 e (hpost e he)
    · obtain ⟨e, he, rfl⟩ := List.mem_map.1 hd
      exact hg.1 e (hpre e he)
  obtain ⟨hTN, EN⟩ := crankN k hk (post.map g ++ pre.map g) hR6 hYP' HF_N
  have hYeq : (4 :: (List.replicate k 0 ++ 5 :: (post.map g ++ pre.map g))) =
      (4 :: (List.replicate k 0 ++ 5 :: post.map g)) ++ pre.map g := by
    simp [List.append_assoc]
  have hTeq : (2 :: (List.replicate k 0 ++ 3 :: (post.map g ++ pre.map g))) =
      (2 :: (List.replicate k 0 ++ 3 :: post.map g)) ++ pre.map g := by
    simp [List.append_assoc]
  rw [hYeq, hTeq] at EN
  rw [hTeq] at hTN
  have hPT : IsPolygon (pre.map g ++ (2 :: (List.replicate k 0 ++ 3 :: post.map g))) :=
    isPolygon_rot hTN
  have hsumPT := usum_comm0 hPT
  have E_all : Equiv (wpoly (pre.map g ++ (4 :: (List.replicate k 0 ++ 5 :: post.map g))))
      (wpoly (pre.map g ++ (2 :: (List.replicate k 0 ++ 3 :: post.map g)))) :=
    (equiv_rot_word _ _ hsumPY).trans (EN.trans (equiv_rot_word _ _ hsumPT).symm)
  have hfinalE : Equiv (wpoly ((hatW pre k b post).map g))
      (wpoly ((turnW pre k b c post).map g)) := by
    rw [hmapHat, hmapTurn]; exact E_all
  have hEq := pull_back hg hh hgh hl6 hlT hfinalE
  have hPturn : IsPolygon ((turnW pre k b c post).map g) := by
    rw [hmapTurn]; exact hPT
  have hTurnPoly : IsPolygon (turnW pre k b c post) := by
    have h2 := isPolygon_map hh hPturn
    have hcomp : ((turnW pre k b c post).map g).map h = turnW pre k b c post := by
      rw [List.map_map]
      exact (List.map_congr_left (fun d hd => hgh d (hlT d hd))).trans (List.map_id _)
    rw [hcomp] at h2
    exact h2
  exact ⟨hTurnPoly, hEq⟩

theorem crankMove : CrankMoveStmt := by
  intro pre post k b c hk hb hc hax _ hP HF
  have hax' : c / 2 ≠ b / 2 := by unfold axis at hax; exact hax
  obtain ⟨s, hs, hsb, hsc, hs4⟩ := norm_table b hb c hc hax'
  obtain ⟨t, ht, hts⟩ := inv_table s hs
  exact crankCore (Lean42.Certs.symF s) (Lean42.Certs.symF t) (Lean42.SymClass.symF_isSym s hs)
    (Lean42.SymClass.symF_isSym t ht) hts pre post k b c hk hb hc hsb hsc hs4 hP HF


end Crank

end Lean42.MathPath
