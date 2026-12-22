import L42.LemmaM.Defs
namespace Lean42.LemmaM
open Lean42 Lean42.Spec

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

theorem cv_per (w : List ℕ) (a t : ℕ) : cv w a (t + w.length) = cv w a t := by
  unfold cv
  congr 1
  rw [show a + (t + w.length) = (a + t) + w.length by omega, Nat.add_mod_right]

theorem cv_shift (w : List ℕ) {a a' : ℕ} (ha : a < w.length) (t : ℕ) :
    cv w a ((a' + w.length - a) % w.length + t) = cv w a' t := by
  unfold cv
  congr 1
  have e1 : (a + (a' + w.length - a) % w.length) ≡ a + (a' + w.length - a) [MOD w.length] :=
    Nat.ModEq.add_left a (Nat.mod_modEq _ _)
  have e2 : a + (a' + w.length - a) = a' + w.length := by omega
  rw [e2] at e1
  have h1 : (a + (a' + w.length - a) % w.length) ≡ a' [MOD w.length] :=
    e1.trans (Nat.add_modEq_right)
  have h2 := Nat.ModEq.add_right t h1
  unfold Nat.ModEq at h2
  rw [← Nat.add_assoc]
  exact h2


/-- L1 norm of a vector -/
def nrm1 (u : V3) : ℤ := |u.x| + |u.y| + |u.z|

/-- dot product -/
def vdot (u v : V3) : ℤ := u.x * v.x + u.y * v.y + u.z * v.z

theorem dist1_eq (u v : V3) : dist1 u v = nrm1 (u - v) := by
  simp [dist1, nrm1]

theorem vdot_add (u v w : V3) : vdot (u + v) w = vdot u w + vdot v w := by
  simp [vdot]; ring

theorem unit_nrm_self (d : ℕ) (hd : d < 6) : vdot (unit d) (unit d) = 1 := by
  interval_cases d <;> simp [unit, vdot]

theorem vdot_table (d e : ℕ) (hd : d < 6) (he : e < 6) :
    0 ≤ vdot (unit e) (unit d) ∨ e = rev d := by
  interval_cases d <;> interval_cases e <;> simp [unit, vdot, rev]

theorem vdot_rev (d : ℕ) (hd : d < 6) (v : V3) :
    vdot v (unit (rev d)) = - vdot v (unit d) := by
  interval_cases d <;> simp [unit, vdot, rev]

theorem step_dist (d : ℕ) (hd : d < 6) (v : V3) :
    (0 ≤ vdot v (unit d) → nrm1 (v + unit d) = nrm1 v + 1) ∧
    (vdot v (unit d) < 0 → nrm1 (v + unit d) = nrm1 v - 1) := by
  interval_cases d <;> simp only [unit, vdot, nrm1, V3.add_x, V3.add_y, V3.add_z, abs_eq_max_neg] <;>
    constructor <;> intro h <;> omega



theorem step_le (d : ℕ) (hd : d < 6) (v : V3) : nrm1 (v + unit d) ≤ nrm1 v + 1 := by
  rcases le_or_gt 0 (vdot v (unit d)) with h | h
  · rw [(step_dist d hd v).1 h]
  · rw [(step_dist d hd v).2 h]; linarith

theorem crd_add (A : ℕ) (u v : V3) : crd A (u + v) = crd A u + crd A v := by
  unfold crd; split_ifs <;> simp [V3.add_x, V3.add_y, V3.add_z]

theorem crd_sub (A : ℕ) (u v : V3) : crd A (u - v) = crd A u - crd A v := by
  unfold crd; split_ifs <;> simp [V3.sub_x, V3.sub_y, V3.sub_z]

theorem crd_unit (d : ℕ) (hd : d < 6) (A : ℕ) (hA : A < 3) (v : V3) (h : crd A (unit d) ≠ 0) :
    vdot v (unit d) = crd A (unit d) * crd A v := by
  interval_cases d <;> interval_cases A <;> simp_all [unit, vdot, crd]

theorem v3_sub_self_zero (v : V3) : v - v = 0 := by
  apply v3_ext' <;> simp

theorem gc_outward (M : ℕ) (pos : ℕ → V3) (dd : ℕ → ℕ)
    (hpos : ∀ t, pos (t+1) = pos t + unit (dd t)) (hdd : ∀ t, dd t < 6)
    (hM : (M:ℤ) = nrm1 (pos M - pos 0)) :
    ∀ t, t < M → 0 ≤ vdot (pos t - pos 0) (unit (dd t)) := by
  have hD : ∀ t, pos (t+1) - pos 0 = (pos t - pos 0) + unit (dd t) := by
    intro t
    rw [hpos t]
    apply v3_ext' <;> simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z] <;> ring
  have hup : ∀ t k, nrm1 (pos (t+k) - pos 0) ≤ nrm1 (pos t - pos 0) + k := by
    intro t k
    induction k with
    | zero => simp
    | succ k ih =>
      have e : pos (t + (k+1)) - pos 0 = (pos (t+k) - pos 0) + unit (dd (t+k)) := by
        rw [show t + (k+1) = (t+k) + 1 by omega]; exact hD (t+k)
      rw [e]
      have := step_le (dd (t+k)) (hdd (t+k)) (pos (t+k) - pos 0)
      push_cast; linarith
  have h0 : nrm1 (pos 0 - pos 0) = 0 := by rw [v3_sub_self_zero]; simp [nrm1]
  have hle : ∀ t, nrm1 (pos t - pos 0) ≤ t := by
    intro t
    have := hup 0 t
    rw [Nat.zero_add, h0] at this
    simpa using this
  have hge : ∀ t, t ≤ M → (t:ℤ) ≤ nrm1 (pos t - pos 0) := by
    intro t ht
    have := hup t (M - t)
    rw [show t + (M - t) = M by omega] at this
    have hc : ((M - t : ℕ) : ℤ) = (M:ℤ) - t := by omega
    rw [hc, ← hM] at this
    linarith
  intro t ht
  by_contra hneg
  push_neg at hneg
  have h1 := (step_dist (dd t) (hdd t) (pos t - pos 0)).2 hneg
  rw [← hD t] at h1
  have h2 := hge (t+1) (by omega)
  have h3 := hle t
  push_cast at h2
  linarith

theorem gc_no_opp (M : ℕ) (pos : ℕ → V3) (dd : ℕ → ℕ)
    (hpos : ∀ t, pos (t+1) = pos t + unit (dd t)) (hdd : ∀ t, dd t < 6)
    (hM : (M:ℤ) = nrm1 (pos M - pos 0)) :
    ∀ i j, i < j → j < M → dd j ≠ rev (dd i) := by
  intro i j hij hjM heq
  have hout := gc_outward M pos dd hpos hdd hM
  have hD : ∀ t, pos (t+1) - pos 0 = (pos t - pos 0) + unit (dd t) := by
    intro t
    rw [hpos t]
    apply v3_ext' <;> simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z] <;> ring
  have hi := hout i (by omega)
  have hsucc : 1 ≤ vdot (pos (i+1) - pos 0) (unit (dd i)) := by
    rw [hD i, vdot_add, unit_nrm_self _ (hdd i)]
    linarith
  have claim : ∀ t, i + 1 ≤ t → t ≤ j → 1 ≤ vdot (pos t - pos 0) (unit (dd i)) := by
    intro t ht
    induction t, ht using Nat.le_induction with
    | base => intro _; exact hsucc
    | succ t ht ih =>
      intro htj
      have ih' := ih (by omega)
      have hstep : vdot (pos (t+1) - pos 0) (unit (dd i)) =
          vdot (pos t - pos 0) (unit (dd i)) + vdot (unit (dd t)) (unit (dd i)) := by
        rw [hD t, vdot_add]
      rw [hstep]
      rcases vdot_table (dd i) (dd t) (hdd i) (hdd t) with hnn | hr
      · linarith
      · exfalso
        have := hout t (by omega)
        rw [hr, vdot_rev _ (hdd i)] at this
        linarith
  have := claim j (by omega) le_rfl
  have hj := hout j hjM
  rw [heq, vdot_rev _ (hdd i)] at hj
  linarith

theorem gc_block (M : ℕ) (pos : ℕ → V3) (dd : ℕ → ℕ)
    (hpos : ∀ t, pos (t+1) = pos t + unit (dd t)) (hdd : ∀ t, dd t < 6)
    (hM : (M:ℤ) = nrm1 (pos M - pos 0)) (A : ℕ) (σ : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1)
    (s : ℕ) (hs : s < M)
    (h0 : crd A (pos s) - crd A (pos 0) = σ)
    (hstep : crd A (pos (s+1)) = crd A (pos s) - σ) : False := by
  have hout := gc_outward M pos dd hpos hdd hM s hs
  have e := congrArg (crd A) (hpos s)
  rw [crd_add] at e
  have hu : crd A (unit (dd s)) = -σ := by linarith
  have hc : crd A (unit (dd s)) ≠ 0 := by rw [hu]; rcases hσ with rfl | rfl <;> norm_num
  have hv := crd_unit (dd s) (hdd s) A hA (pos s - pos 0) hc
  rw [crd_sub, h0, hu] at hv
  rw [hv] at hout
  rcases hσ with rfl | rfl <;> norm_num at hout

theorem comb (n : ℕ) (f : ℕ → ℤ) (hper : ∀ t, f (t + n) = f t) (c : ℤ) (m m' j : ℕ)
    (hmn : m + 2 ≤ n) (hj : j < n)
    (O1 : f 0 = c) (Om : f m = c)
    (O2 : ∀ t, t < n → (c ≤ f t ↔ t ≤ m))
    (O3 : ∀ t, t < n → f t ≤ c + 1)
    (B0 : f j = c + 1) (Bm : f (j + m') = c + 1)
    (B1 : ∀ t, t < n → (c + 1 ≤ f (j + t) ↔ t ≤ m')) :
    ∃ k, k ≤ m ∧ (∀ t, t < k → f t ≤ f (t + 1)) ∧ (∀ t, k ≤ t → t < m → f (t + 1) ≤ f t) ∧
      ∃ s, s + 1 ≤ m ∧ f s = c + 1 ∧ f (s + 1) = c := by
  have hj1 : 1 ≤ j := by
    by_contra h
    have : j = 0 := by omega
    subst this
    linarith
  have hn0 : f n = f 0 := by simpa using hper 0
  have hjm : j + m' < n := by
    by_contra h
    have ht0 : n - j < n := by omega
    have hle : n - j ≤ m' := by omega
    have h1 := (B1 (n - j) ht0).2 hle
    have e : j + (n - j) = n := by omega
    rw [e, hn0] at h1
    linarith
  have hblk : ∀ t, t < n → (c + 1 ≤ f t ↔ j ≤ t ∧ t ≤ j + m') := by
    intro t ht
    by_cases hjt : j ≤ t
    · have h1 := B1 (t - j) (by omega)
      have e : j + (t - j) = t := by omega
      rw [e] at h1
      constructor
      · intro h
        exact ⟨hjt, by have := h1.1 h; omega⟩
      · rintro ⟨_, h2⟩
        exact h1.2 (by omega)
    · have h1 := B1 (t + n - j) (by omega)
      have e : j + (t + n - j) = t + n := by omega
      rw [e, hper t] at h1
      constructor
      · intro h
        have := h1.1 h
        exfalso; omega
      · rintro ⟨h2, _⟩
        exact absurd h2 hjt
  have hs_block : c + 1 ≤ f (j + m') := by rw [Bm]
  have hsm : j + m' < m := by
    have hO := (O2 (j + m') hjm).1 (by linarith)
    rcases lt_or_eq_of_le hO with h | h
    · exact h
    · exfalso
      rw [← h] at Om
      linarith
  refine ⟨j, by omega, ?_, ?_, j + m', by omega, ?_, ?_⟩
  · intro t ht
    have hnb : ¬ (c + 1 ≤ f t) := fun h => by
      have := (hblk t (by omega)).1 h
      omega
    have h1 : f t ≤ c := by push_neg at hnb; omega
    have h2 : c ≤ f t := (O2 t (by omega)).2 (by omega)
    have h3 : c ≤ f (t + 1) := (O2 (t + 1) (by omega)).2 (by omega)
    linarith
  · intro t hjt htm
    by_cases hts : t ≤ j + m'
    · have ht1 : c + 1 ≤ f t := (hblk t (by omega)).2 ⟨hjt, hts⟩
      have ht2 : f t ≤ c + 1 := O3 t (by omega)
      have h3 : f (t + 1) ≤ c + 1 := O3 (t + 1) (by omega)
      linarith
    · have hnb : ¬ (c + 1 ≤ f (t + 1)) := fun h => by
        have := (hblk (t + 1) (by omega)).1 h
        omega
      have h3 : f (t + 1) ≤ c := by push_neg at hnb; omega
      have h5 : c ≤ f t := (O2 t (by omega)).2 (by omega)
      linarith
  · exact le_antisymm (O3 _ (by omega)) hs_block
  · have h4 : c ≤ f (j + m' + 1) := (O2 (j + m' + 1) (by omega)).2 (by omega)
    have hnb : ¬ (c + 1 ≤ f (j + m' + 1)) := fun h => by
      have := (hblk (j + m' + 1) (by omega)).1 h
      omega
    push_neg at hnb
    omega

theorem rev_rev (d : ℕ) : rev (rev d) = d := by
  unfold rev; split_ifs <;> omega

theorem rev_ne (d : ℕ) : rev d ≠ d := by
  unfold rev; split_ifs <;> omega

/-- the bridge: `LemmaMStmt`, `comb` and the geometric core give a contradiction -/
theorem contra_run (hM : LemmaMStmt) (P : List Pt) (w : List ℕ) (hsh : Shortest P w)
    (A : ℕ) (σ c : ℤ) (hA : A < 3) (hσ : σ = 1 ∨ σ = -1)
    (a a' m m' : ℕ) (ha : a < w.length) (ha' : a' < w.length) (hmn : m + 2 ≤ w.length)
    (O1 : σ * crd A (cv w a 0) = c) (Om : σ * crd A (cv w a m) = c)
    (O2 : ∀ t, t < w.length → (c ≤ σ * crd A (cv w a t) ↔ t ≤ m))
    (O3 : ∀ t, t < w.length → σ * crd A (cv w a t) ≤ c + 1)
    (B0 : σ * crd A (cv w a' 0) = c + 1) (Bm : σ * crd A (cv w a' m') = c + 1)
    (B1 : ∀ t, t < w.length → (c + 1 ≤ σ * crd A (cv w a' t) ↔ t ≤ m')) : False := by
  have hpoly : IsPolygon w := hsh.1.1
  obtain ⟨j, hj⟩ : ∃ j, j = (a' + w.length - a) % w.length := ⟨_, rfl⟩
  have hjn : j < w.length := by rw [hj]; exact Nat.mod_lt _ (by omega)
  have hsh0 : ∀ t, cv w a (j + t) = cv w a' t := by
    intro t; rw [hj]; exact cv_shift w ha t
  have hper : ∀ t, σ * crd A (cv w a (t + w.length)) = σ * crd A (cv w a t) := by
    intro t; rw [cv_per]
  have hB0' : σ * crd A (cv w a j) = c + 1 := by
    have h := hsh0 0; rw [Nat.add_zero] at h; rw [h]; exact B0
  have hBm' : σ * crd A (cv w a (j + m')) = c + 1 := by rw [hsh0 m']; exact Bm
  have hB1' : ∀ t, t < w.length → (c + 1 ≤ σ * crd A (cv w a (j + t)) ↔ t ≤ m') := by
    intro t ht; rw [hsh0 t]; exact B1 t ht
  obtain ⟨k, hkm, hup, hdown, s, hs1, hs2, hs3⟩ := comb w.length (fun s => σ * crd A (cv w a s))
    hper c m m' j hmn hjn O1 Om O2 O3 hB0' hBm' hB1'
  have hs2' : σ * crd A (cv w a s) = c + 1 := hs2
  have hs3' : σ * crd A (cv w a (s + 1)) = c := hs3
  have hlem := hM P w hsh A σ c a m k hA hσ ha hmn hkm O1 Om
    (fun t ht => (O2 t (by omega)).2 ht)
    (fun t ht1 ht2 => not_le.mp (fun h => absurd ((O2 t ht2).1 h) (by omega)))
    hup hdown
  have hmeq : (m:ℤ) = nrm1 (cv w a m - cv w a 0) := by rw [hlem, dist1_eq]
  have h0 : crd A (cv w a s) - crd A (cv w a 0) = σ := by
    rcases hσ with rfl | rfl <;> linarith
  have hstep : crd A (cv w a (s+1)) = crd A (cv w a s) - σ := by
    rcases hσ with rfl | rfl <;> linarith
  exact gc_block m (fun t => cv w a t) (fun t => dir w ((a + t) % w.length))
    (fun t => cv_succ hpoly a t) (fun t => dir_lt6 hpoly _) hmeq A σ hA hσ s (by omega) h0 hstep

/-- ONEMAX, bottom: the two lowest mid-planes are not both crossed only twice -/
theorem onemaxBot (hM : LemmaMStmt) (hR : RunsStmt) : OnemaxBotStmt := by
  intro P w hsh A p hA hlow hex_p hex_top
  have hpoly : IsPolygon w := hsh.1.1
  by_contra hcon
  push_neg at hcon
  obtain ⟨hc0, hc1⟩ := hcon
  obtain ⟨t0, ht0, hcrd0⟩ := hex_p
  obtain ⟨t2, ht2, hcrd2⟩ := hex_top
  obtain ⟨_, _, ⟨a, m, ha, hmn, hA1, hA2, hiffA⟩⟩ :=
    hR w hpoly A (p+1) hA ⟨t0, ht0, by omega⟩ ⟨t2, ht2, by omega⟩ hc1
  obtain ⟨_, _, ⟨a', m', ha', hmn', hB0, hBm, hiffB⟩⟩ :=
    hR w hpoly A p hA ⟨t0, ht0, by omega⟩ ⟨t2, ht2, by omega⟩ hc0
  refine contra_run hM P w hsh A (-1) (-((p:ℤ)+1)) hA (Or.inr rfl) a a' m m' ha ha' hmn ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hA1]; ring
  · rw [hA2]; ring
  · intro t ht
    rw [← hiffA t ht]
    constructor <;> intro h <;> linarith
  · intro t ht
    have := hlow ((a+t) % w.length) (Nat.mod_lt _ (by omega))
    unfold cv; linarith
  · rw [hB0]; ring
  · rw [hBm]; ring
  · intro t ht
    rw [← hiffB t ht]
    constructor <;> intro h <;> linarith

/-- ONEMAX, top (mirror of `onemaxBot`, with σ = 1) -/
theorem onemaxTop (hM : LemmaMStmt) (hR : RunsStmt) : OnemaxTopStmt := by
  intro P w hsh A q hA hup hex_q hex_low
  have hpoly : IsPolygon w := hsh.1.1
  by_contra hcon
  push_neg at hcon
  obtain ⟨hc1, hc2⟩ := hcon
  obtain ⟨t_q, ht_q, hcq⟩ := hex_q
  obtain ⟨t_l, ht_l, hcl⟩ := hex_low
  obtain ⟨_, ⟨a, m, ha, hmn, hA1, hA2, hiffA⟩, _⟩ :=
    hR w hpoly A (q-2) hA ⟨t_l, ht_l, by omega⟩ ⟨t_q, ht_q, by omega⟩ hc2
  obtain ⟨_, ⟨a', m', ha', hmn', hB0, hBm, hiffB⟩, _⟩ :=
    hR w hpoly A (q-1) hA ⟨t_l, ht_l, by omega⟩ ⟨t_q, ht_q, by omega⟩ hc1
  refine contra_run hM P w hsh A 1 (q-1) hA (Or.inl rfl) a a' m m' ha ha' hmn ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · rw [hA1]; ring
  · rw [hA2]; ring
  · intro t ht
    rw [← hiffA t ht]
    constructor <;> intro h <;> linarith
  · intro t ht
    have := hup ((a+t) % w.length) (Nat.mod_lt _ (by omega))
    unfold cv; linarith
  · rw [hB0]; ring
  · rw [hBm]; ring
  · intro t ht
    rw [← hiffB t ht]
    constructor <;> intro h <;> linarith

/-- the outermost level of an axis, with the sign σ, is one cyclic run (from `RunsStmt`) -/
theorem outer_run (hR : RunsStmt) (w : List ℕ) (hpoly : IsPolygon w) (A : ℕ) (hA : A < 3)
    (σ q : ℤ) (hσ : σ = 1 ∨ σ = -1)
    (hle : ∀ t, t < w.length → σ * crd A (vtx w t) ≤ q)
    (hex_q : ∃ t, t < w.length ∧ σ * crd A (vtx w t) = q)
    (hex_lt : ∃ t, t < w.length ∧ σ * crd A (vtx w t) < q)
    (hcc : crossCount w A (if σ = 1 then q - 1 else -q) < 4) :
    ∃ a m, a < w.length ∧ m + 2 ≤ w.length ∧ σ * crd A (cv w a 0) = q ∧
      σ * crd A (cv w a m) = q ∧ ∀ t, t < w.length → (σ * crd A (cv w a t) = q ↔ t ≤ m) := by
  obtain ⟨t_q, ht_q, hcq⟩ := hex_q
  obtain ⟨t_lt, ht_lt, hclt⟩ := hex_lt
  have hn : 0 < w.length := by have := hpoly.1; omega
  rcases hσ with rfl | rfl
  · have hcc' : crossCount w A (q - 1) < 4 := by simpa using hcc
    obtain ⟨_, ⟨a, m, ha, hmn, hA1, hA2, hiffA⟩, _⟩ :=
      hR w hpoly A (q-1) hA ⟨t_lt, ht_lt, by omega⟩ ⟨t_q, ht_q, by omega⟩ hcc'
    have hlecv : ∀ t, 1 * crd A (cv w a t) ≤ q := fun t => hle _ (Nat.mod_lt _ hn)
    refine ⟨a, m, ha, hmn, by omega, by omega, ?_⟩
    intro t ht
    rw [← hiffA t ht]
    have := hlecv t
    constructor <;> intro h <;> omega
  · have hcc' : crossCount w A (-q) < 4 := by simpa using hcc
    obtain ⟨_, _, ⟨a, m, ha, hmn, hA1, hA2, hiffA⟩⟩ :=
      hR w hpoly A (-q) hA ⟨t_q, ht_q, by omega⟩ ⟨t_lt, ht_lt, by omega⟩ hcc'
    have hlecv : ∀ t, -1 * crd A (cv w a t) ≤ q := fun t => hle _ (Nat.mod_lt _ hn)
    refine ⟨a, m, ha, hmn, by omega, by omega, ?_⟩
    intro t ht
    rw [← hiffA t ht]
    have := hlecv t
    constructor <;> intro h <;> omega

/-- OUTER STAIR -/
theorem outerStair (hM : LemmaMStmt) (hR : RunsStmt) : OuterStairStmt := by
  intro P w hsh A σ q hA hσ hle hex_q hex_lt hcc
  have hpoly : IsPolygon w := hsh.1.1
  have hn : 0 < w.length := by have := hpoly.1; omega
  obtain ⟨a, m, ha, hmn, hO1, hOm, hiff⟩ := outer_run hR w hpoly A hA σ q hσ hle hex_q hex_lt hcc
  have hlecv : ∀ t, σ * crd A (cv w a t) ≤ q := fun t => hle _ (Nat.mod_lt _ hn)
  have hlem := hM P w hsh A σ q a m 0 hA hσ ha hmn (Nat.zero_le _) hO1 hOm
    (fun t ht => ((hiff t (by omega)).2 ht).ge)
    (fun t ht1 ht2 => lt_of_le_of_ne (hlecv t) (fun heq => absurd ((hiff t ht2).1 heq) (by omega)))
    (fun t ht => absurd ht (Nat.not_lt_zero t))
    (fun t _ ht => by
      have h1 := (hiff t (by omega)).2 (by omega)
      have h2 := (hiff (t+1) (by omega)).2 (by omega)
      linarith)
  refine ⟨a, m, ha, hmn, hiff, hlem, ?_⟩
  have hmeq : (m:ℤ) = nrm1 (cv w a m - cv w a 0) := by rw [hlem, dist1_eq]
  have hno := gc_no_opp m (fun t => cv w a t) (fun t => dir w ((a+t) % w.length))
    (fun t => cv_succ hpoly a t) (fun t => dir_lt6 hpoly _) hmeq
  intro i j hi hj
  by_cases hij : i = j
  · subst hij
    exact fun h => rev_ne _ h.symm
  · rcases lt_or_gt_of_ne hij with h | h
    · intro heq
      have key : dir w ((a+j) % w.length) = rev (dir w ((a+i) % w.length)) := by
        rw [heq, rev_rev]
      exact hno i j h hj key
    · exact fun heq => hno j i h hi heq

end Lean42.LemmaM
