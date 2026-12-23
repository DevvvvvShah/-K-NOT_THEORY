import L42.LemmaM.Defs
namespace Lean42.LemmaM.Red
open Lean42 Lean42.Spec Lean42.LemmaM

theorem v3_ext' {u v : V3} (hx : u.x = v.x) (hy : u.y = v.y) (hz : u.z = v.z) : u = v := by
  cases u; cases v; simp_all

theorem vf_head (v : V3) (w : List ℕ) : (vertsFrom v w).getD 0 0 = v := by
  cases w <;> simp [vertsFrom]

theorem vf_getD_succ (v : V3) (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    (vertsFrom v w).getD (i+1) 0 = (vertsFrom v w).getD i 0 + unit (w.getD i 0) := by
  induction w generalizing v i with
  | nil => simp at hi
  | cons d ds ih =>
    have e1 : vertsFrom v (d :: ds) = v :: vertsFrom (v + unit d) ds := rfl
    rw [e1]
    cases i with
    | zero => rw [List.getD_cons_succ, List.getD_cons_zero, List.getD_cons_zero, vf_head]
    | succ i =>
      simp only [List.getD_cons_succ]
      exact ih (v + unit d) i (by simpa using hi)

theorem vtx_succ (w : List ℕ) (i : ℕ) (hi : i < w.length) :
    vtx w (i+1) = vtx w i + unit (dir w i) := vf_getD_succ 0 w i hi

theorem vtx_zero (w : List ℕ) : vtx w 0 = 0 := by
  unfold vtx verts; exact vf_head 0 w

theorem dir_lt6 {w : List ℕ} (hw : IsPolygon w) (x : ℕ) : dir w x < 6 := by
  obtain ⟨_, h6, _, _⟩ := hw
  unfold dir
  by_cases hx : x < w.length
  · have hm : w.getD x 0 ∈ w := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hx]; simp
    exact h6 _ hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem cv_succ {w : List ℕ} (hw : IsPolygon w) (a t : ℕ) :
    cv w a (t+1) = cv w a t + unit (dir w ((a+t) % w.length)) := by
  obtain ⟨hl, _, hcl, _⟩ := hw
  have hn : 0 < w.length := by omega
  have hxn : (a+t) % w.length < w.length := Nat.mod_lt _ hn
  have e : (a + (t+1)) % w.length = ((a+t) % w.length + 1) % w.length := by
    rw [Nat.mod_add_mod, Nat.add_assoc]
  unfold cv
  rw [e]
  by_cases h : (a+t) % w.length + 1 < w.length
  · rw [Nat.mod_eq_of_lt h, vtx_succ w _ hxn]
  · have hx1 : (a+t) % w.length + 1 = w.length := by omega
    rw [hx1, Nat.mod_self, vtx_zero, ← vtx_succ w _ hxn, hx1, hcl]

/-- L1 norm, and dist1 as the norm of the difference -/
def nrm1 (u : V3) : ℤ := |u.x| + |u.y| + |u.z|

theorem dist1_eq (u v : V3) : dist1 u v = nrm1 (u - v) := by
  simp [dist1, nrm1]

theorem crd_sub (A : ℕ) (u v : V3) : crd A (u - v) = crd A u - crd A v := by
  unfold crd; split_ifs <;> simp [V3.sub_x, V3.sub_y, V3.sub_z]

theorem rotT_length (w : List ℕ) (a : ℕ) (ha : a ≤ w.length) : (rotT a w).length = w.length := by
  unfold rotT; simp; omega

theorem rotT_getD (w : List ℕ) (a t : ℕ) (ha : a < w.length) (ht : t < w.length) :
    (rotT a w).getD t 0 = w.getD ((a + t) % w.length) 0 := by
  unfold rotT
  rcases Nat.lt_or_ge (a + t) w.length with h | h
  · rw [Nat.mod_eq_of_lt h]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_left (by simp; omega)]
    rw [List.getElem?_drop]
    simp
  · rw [show (a + t) % w.length = a + t - w.length by
      rw [Nat.mod_eq_sub_mod h, Nat.mod_eq_of_lt (by omega)]]
    rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by simp; omega)]
    simp only [List.length_drop]
    rw [List.getElem?_take, if_pos (by omega), show t - (w.length - a) = a + t - w.length by omega]
    simp

theorem rotT_succ (w : List ℕ) (a : ℕ) (ha : a < w.length) :
    rotT (a+1) w = rotate1 (rotT a w) := by
  have hd : w.drop a = w[a] :: w.drop (a+1) := List.drop_eq_getElem_cons ha
  have ht : w.take (a+1) = w.take a ++ [w[a]] := by
    rw [List.take_succ]; simp [List.getElem?_eq_getElem ha]
  unfold rotT
  rw [ht, hd]
  simp only [rotate1, List.cons_append]
  simp

theorem rotT_class (P : List Pt) (w : List ℕ) (hw : KnotType P w) :
    ∀ a, a ≤ w.length → KnotType P (rotT a w) := by
  intro a
  induction a with
  | zero => intro _; simpa [rotT] using hw
  | succ a ih =>
    intro hle
    rw [rotT_succ w a (by omega)]
    exact (knotClass P).rot _ (ih (by omega))

/-- the vertices of the rotated word, relative to vertex a -/
theorem vtx_rot (w : List ℕ) (hw : IsPolygon w) (a : ℕ) (ha : a < w.length) :
    ∀ t, t ≤ w.length → vtx (rotT a w) t = cv w a t - cv w a 0 := by
  intro t
  induction t with
  | zero =>
    intro _
    rw [vtx_zero]
    apply v3_ext' <;> simp [V3.sub_x, V3.sub_y, V3.sub_z]
  | succ t ih =>
    intro hle
    rw [vtx_succ (rotT a w) t (by rw [rotT_length w a (by omega)]; omega)]
    have hdir : dir (rotT a w) t = dir w ((a + t) % w.length) := by
      unfold dir; exact rotT_getD w a t ha (by omega)
    rw [hdir, ih (by omega), cv_succ hw]
    apply v3_ext' <;> simp [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z] <;> ring

/-- the signed permutations: the axis A with sign σ goes to the z-axis -/
def symDir (A : ℕ) (σ : ℤ) (d : ℕ) : ℕ :=
  if A = 0 then (if σ = 1 then [4,5,0,1,2,3] else [5,4,0,1,2,3]).getD d d
  else if A = 1 then (if σ = 1 then [2,3,4,5,0,1] else [2,3,5,4,0,1]).getD d d
  else (if σ = 1 then [0,1,2,3,4,5] else [0,1,2,3,5,4]).getD d d

/-- the linear map on points that symDir induces -/
def symV (A : ℕ) (σ : ℤ) (v : V3) : V3 :=
  if A = 0 then ⟨v.y, v.z, σ * v.x⟩ else if A = 1 then ⟨v.z, v.x, σ * v.y⟩ else ⟨v.x, v.y, σ * v.z⟩

theorem symV_add (A : ℕ) (σ : ℤ) (u v : V3) : symV A σ (u + v) = symV A σ u + symV A σ v := by
  unfold symV; split_ifs <;> apply v3_ext' <;> simp only [V3.add_x, V3.add_y, V3.add_z] <;> ring

theorem symV_zero (A : ℕ) (σ : ℤ) : symV A σ 0 = 0 := by
  unfold symV; split_ifs <;> apply v3_ext' <;> simp

theorem symV_z (A : ℕ) (σ : ℤ) (v : V3) : (symV A σ v).z = σ * crd A v := by
  unfold symV crd; split_ifs <;> simp

theorem symV_unit (A : ℕ) (σ : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1) (d : ℕ) (hd : d < 6) :
    unit (symDir A σ d) = symV A σ (unit d) := by
  rcases hσ with rfl | rfl <;> interval_cases A <;> interval_cases d <;>
    simp [symDir, symV, unit]

theorem symDir_isSym (A : ℕ) (σ : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1) :
    IsSym (symDir A σ) := by
  rcases hσ with rfl | rfl <;> interval_cases A <;> unfold IsSym <;>
    refine ⟨fun d hd => ?_, fun a b ha hb hab => ?_, fun d hd => ?_⟩
  all_goals first
    | (interval_cases d <;> decide)
    | (interval_cases a <;> interval_cases b <;> first | rfl | (revert hab; decide))

theorem dir_map (f : ℕ → ℕ) (u : List ℕ) (t : ℕ) (ht : t < u.length) :
    dir (u.map f) t = f (dir u t) := by
  unfold dir
  rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_map]
  simp [List.getElem?_eq_getElem ht]

theorem vtx_map (A : ℕ) (σ : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1) (u : List ℕ)
    (h6 : ∀ t, dir u t < 6) :
    ∀ t, t ≤ u.length → vtx (u.map (symDir A σ)) t = symV A σ (vtx u t) := by
  intro t
  induction t with
  | zero => intro _; rw [vtx_zero, vtx_zero, symV_zero]
  | succ t ih =>
    intro hle
    rw [vtx_succ _ t (by simp; omega), vtx_succ u t (by omega), ih (by omega),
      dir_map _ _ _ (by omega), symV_add, symV_unit A σ hA hσ _ (h6 t)]

theorem symV_dist (A : ℕ) (σ : ℤ) (v : V3) (hA : A < 3) (h : crd A v = 0) :
    |(symV A σ v).x| + |(symV A σ v).y| = |v.x| + |v.y| + |v.z| := by
  interval_cases A <;> simp [symV, crd] at h ⊢ <;> simp [h] <;> ring

theorem dir_lt6_list (u : List ℕ) (h : ∀ d ∈ u, d < 6) (t : ℕ) : dir u t < 6 := by
  unfold dir
  by_cases ht : t < u.length
  · have hm : u.getD t 0 ∈ u := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem ht]; simp
    exact h _ hm
  · rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; simp

theorem mem_rotT (w : List ℕ) (a d : ℕ) (hd : d ∈ rotT a w) : d ∈ w := by
  unfold rotT at hd
  rcases List.mem_append.1 hd with h | h
  · exact List.mem_of_mem_drop h
  · exact List.mem_of_mem_take h

/-- LEMMA M: a shortest word, with a side of the plane of the vertex a + m that goes up then down -/
theorem lemmaM (h : NormStmt) : LemmaMStmt := by
  intro P w hsh A σ c a m k hA hσ ha hmn hkm O1 Om Olow Oup Hup Hdown
  have hpoly : IsPolygon w := hsh.1.1
  have hn : 0 < w.length := by have := hpoly.1; omega
  have hul : (rotT a w).length = w.length := rotT_length w a (by omega)
  have hu6 : ∀ t, dir (rotT a w) t < 6 := fun t =>
    dir_lt6_list _ (fun d hd => hpoly.2.1 d (mem_rotT w a d hd)) t
  have hKU : KnotType P (rotT a w) := rotT_class P w hsh.1 a (by omega)
  have hf := symDir_isSym A σ hA hσ
  have hKT2 : KnotType P ((rotT a w).map (symDir A σ)) := (knotClass P).sym _ _ hf hKU
  set w2 := (rotT a w).map (symDir A σ) with hw2
  have hw2l : w2.length = w.length := by rw [hw2]; simp [hul]
  have hsh2 : Shortest P w2 := ⟨hKT2, fun v hv => by rw [hw2l]; exact hsh.2 v hv⟩
  have hv2 : ∀ t, t ≤ w.length → vtx w2 t = symV A σ (cv w a t - cv w a 0) := by
    intro t ht
    rw [hw2, vtx_map A σ hA hσ _ hu6 t (by omega), vtx_rot w hpoly a ha t ht]
  have hz : ∀ t, t ≤ w.length → (vtx w2 t).z = σ * crd A (cv w a t) - c := by
    intro t ht
    rw [hv2 t ht, symV_z, crd_sub, ← O1]
    ring
  have hsl : (w2.take m).length = m := by rw [List.length_take, hw2l]; omega
  have key := h P (w2.take m) (w2.drop m)
    (by rw [List.take_append_drop]; exact hsh2)
    (by rw [List.length_drop, hw2l]; omega)
    (by rw [List.take_append_drop, hsl, hz m (by omega)]; linarith)
    (by
      intro t ht
      rw [List.take_append_drop]
      rw [hsl] at ht
      rw [hz t (by omega)]
      linarith [Olow t (by omega)])
    (by
      intro t h1 h2
      rw [List.take_append_drop] at h2 ⊢
      rw [hsl] at h1
      rw [hz t (by omega)]
      linarith [Oup t h1 (by omega)])
    k (by rw [hsl]; exact hkm)
    (by
      intro t ht
      rw [List.take_append_drop, hz t (by omega), hz (t+1) (by omega)]
      linarith [Hup t ht])
    (by
      intro t h1 h2
      rw [hsl] at h2
      rw [List.take_append_drop, hz (t+1) (by omega), hz t (by omega)]
      linarith [Hdown t h1 h2])
  have key' : (m:ℤ) = |(vtx w2 m).x| + |(vtx w2 m).y| := by
    have e := key
    rw [List.take_append_drop, hsl] at e
    exact e
  have hcrd0 : crd A (cv w a m - cv w a 0) = 0 := by
    rw [crd_sub]
    rcases hσ with rfl | rfl <;> linarith
  rw [hv2 m (by omega)] at key'
  have hd := symV_dist A σ (cv w a m - cv w a 0) hA hcrd0
  rw [dist1_eq]
  unfold nrm1
  linarith [key', hd]

end Lean42.LemmaM.Red
