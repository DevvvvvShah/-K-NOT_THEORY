import U2rs.Proofs.Refine.Tree

/-! # `full_ok` accepts a surviving word

`Arr w s`: the arrays `dirs`, `pos` of the Rust state hold the letters and the vertices of `w` (with `pos[w.length]` the
origin again), and `occ` holds its vertices. Then every test of `full_ok` passes. `Main.LeafHyps` does not say that
`pos[N]` is the origin, and its `loop21` allows any initial word: both fields are false as stated, so it is not used. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec L42.SP

namespace U2rs.Refine
open U2rs U2rs.Main

theorem mod_cases {a n : Nat} (h : a < 2 * n) : (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  by_cases h1 : a < n
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
theorem tmod_small {a n : Int} (h1 : -n < a) (h2 : a < n) : a.tmod n = a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.tmod_eq_of_lt h h2
  · have := Int.tmod_eq_of_lt (a := -a) (b := n) (by omega) (by omega)
    rw [Int.neg_tmod] at this; omega
theorem tmod_add {a n : Int} (h1 : 0 ≤ a) (h2 : a < n) : (a + n).tmod n = a := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right, Int.emod_eq_of_lt h1 h2]

structure Arr (w : List Nat) (s : Srch) : Prop where
  n : s.c.n.val = w.length
  dirs : ∀ j < w.length, (s.dirs.val[j]!).val = (Lean42.Spec.dir w j : Int)
  pos : ∀ j ≤ w.length, (s.pos.val[j]!).val = (Pv w j : Int)
  occ_len : s.occ.val.length = 131072
  occ : ∀ v ∈ vset w, (s.occ.val[pk v]!).val ≠ 0

theorem hcast_nat {x : Std.I32} {i : Std.Usize} (h : lift (IScalar.hcast .Usize x) = ok i) (h0 : 0 ≤ x.val) :
    i.val = x.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize x) ⦃ r => r.val = x.val.toNat ⦄ := by step*; omega
  have := ok_post hs h
  exact this

theorem n_usize {s : Srch} {n : Nat} (h : s.c.n.val = n) : (IScalar.hcast UScalarTy.Usize s.c.n).val = n := by
  have h0 : 0 ≤ s.c.n.val := by omega
  have hs : lift (IScalar.hcast UScalarTy.Usize s.c.n) ⦃ r => r.val = s.c.n.val.toNat ⦄ := by step*; omega
  rw [lift, WP.spec_ok] at hs; omega

theorem uadd_inv {p q k : Std.Usize} (h : p + k = ok q) (hp : p.val < 131072) (hk : k.val < 131072) :
    q.val = p.val + k.val := by
  have hs : p + k ⦃ y => y.val = p.val + k.val ⦄ := by
    step; all_goals scalar_tac
  have := ok_post hs h
  exact this

theorem usub_inv {p q k : Std.Usize} (h : p - k = ok q) (hp : k.val ≤ p.val) : q.val = p.val - k.val := by
  have hs : p - k ⦃ y => y.val = p.val - k.val ⦄ := by
    step; all_goals scalar_tac
  have := ok_post hs h
  exact this

theorem urem_inv {p q k : Std.Usize} (h : p % k = ok q) (hk : k.val ≠ 0) : q.val = p.val % k.val := by
  have := ok_post (UScalar.rem_spec p hk) h
  exact this

theorem irem_inv {p q k : Std.I32} (h : p % k = ok q) (hk : k.val ≠ 0) : q.val = p.val.tmod k.val := by
  have := ok_post (IScalar.rem_spec p hk) h
  exact this

variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

theorem no_back_ok {s : Srch} (hA : Arr w s) {b : Bool} (h : u2rs.search.Search.full_no_back s 0#usize = ok b) :
    b = true := by
  unfold u2rs.search.Search.full_no_back at h
  simp only [lift] at h
  obtain ⟨nu, hnu, h⟩ := ok_bind_inv h
  have hnu' := Aeneas.Std.Result.ok_injective hnu
  have hnv : nu.val = w.length := by rw [← hnu']; exact n_usize hA.n
  unfold u2rs.search.Search.full_no_back_loop at h
  refine loop_ok_inv _ (fun x => x.1 = true) (fun r => r = true) ?_ _ b rfl h
  rintro ⟨o, i⟩ cf ho hb
  dsimp only at ho hb
  subst ho
  unfold u2rs.search.Search.full_no_back_loop.body at hb
  by_cases hlt : i < nu
  · rw [if_pos hlt, if_pos rfl] at hb
    have hi : i.val < w.length := by scalar_tac
    obtain ⟨i1, h1, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, h2, hb⟩ := ok_bind_inv hb
    obtain ⟨i3, h3, hb⟩ := ok_bind_inv hb
    obtain ⟨i4, h4, hb⟩ := ok_bind_inv hb
    obtain ⟨i5, h5, hb⟩ := ok_bind_inv hb
    obtain ⟨o2, h6, hb⟩ := ok_bind_inv hb
    obtain ⟨i6, -, hb⟩ := ok_bind_inv hb
    have hb' := Aeneas.Std.Result.ok_injective hb
    rw [← hb']
    dsimp only
    have v2 : i2.val = i.val + 2 := uadd_inv h2 (by omega) (by simp)
    have v3 : i3.val = (i.val + 2) % w.length := by rw [urem_inv h3 (by omega), v2, hnv]
    have e1 := (arr_index_inv h1).2
    have e4 := (arr_index_inv h4).2
    have d1 := hA.dirs i.val hi
    have d4 := hA.dirs i3.val (by rw [v3]; exact Nat.mod_lt _ (by omega))
    rw [← e1] at d1; rw [← e4] at d4
    have h5' : i4 ^^^ 1#i32 = i5 := Aeneas.Std.Result.ok_injective h5
    have l4 := dir_lt hS.1.2.1 i3.val
    have hne : ¬ i1 = i5 := by
      intro he
      have hx := xor1_rv i4 (by omega) (by omega)
      rw [h5', ← he, d1, d4, Int.toNat_natCast] at hx
      have h2' := noU2 hS (by omega) (i := i.val) (by omega)
      rw [← v3] at h2'
      apply h2'
      have : Lean42.Spec.dir w i.val = L42.rv (Lean42.Spec.dir w i3.val) := by exact_mod_cast hx
      rw [this]; exact (rv_rv _).symm
    rw [if_neg hne] at h6
    exact (Aeneas.Std.Result.ok_injective h6).symm
  · rw [if_neg hlt] at hb
    have hb' := Aeneas.Std.Result.ok_injective hb
    rw [← hb']

theorem counts_ok {s : Srch} (hA : Arr w s) {b : Bool} (h : u2rs.search.Search.full_counts s = ok b) : b = true := by
  unfold u2rs.search.Search.full_counts at h
  simp only [lift] at h
  obtain ⟨nu, hnu, h⟩ := ok_bind_inv h
  have hnu' := Aeneas.Std.Result.ok_injective hnu
  have hnv : nu.val = w.length := by rw [← hnu']; exact n_usize hA.n
  obtain ⟨c1, hc1, h⟩ := ok_bind_inv h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  have key : ∀ q < 3, (c1.val[q]!).val = (countAxis q w : Int) := by
    unfold u2rs.search.Search.full_counts_loop at hc1
    refine loop_ok_inv _
      (fun x => x.2.val ≤ w.length ∧ ∀ q < 3, (x.1.val[q]!).val = (countAxis q (w.take x.2.val) : Int))
      (fun r => ∀ q < 3, (r.val[q]!).val = (countAxis q w : Int)) ?_ _ c1
      ⟨by simp, fun q hq => by
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;> simp [Std.Array.repeat, countAxis]⟩ hc1
    rintro ⟨c, j⟩ cf ⟨hj, hinv⟩ hb
    dsimp only at hj hinv hb
    unfold u2rs.search.Search.full_counts_loop.body at hb
    by_cases hlt : j < nu
    · rw [if_pos hlt] at hb
      have hjv : j.val < w.length := by scalar_tac
      obtain ⟨j1, h1, hb⟩ := ok_bind_inv hb
      obtain ⟨j2, h2, hb⟩ := ok_bind_inv hb
      obtain ⟨j3, h3, hb⟩ := ok_bind_inv hb
      obtain ⟨j4, h4, hb⟩ := ok_bind_inv hb
      obtain ⟨j5, h5, hb⟩ := ok_bind_inv hb
      obtain ⟨a1, h6, hb⟩ := ok_bind_inv hb
      obtain ⟨j6, h7, hb⟩ := ok_bind_inv hb
      have hb' := Aeneas.Std.Result.ok_injective hb
      rw [← hb']
      dsimp only
      have d1 := hA.dirs j.val hjv
      rw [← (arr_index_inv h1).2] at d1
      have l1 := dir_lt hS.1.2.1 j.val
      have h3' : IScalar.hcast UScalarTy.Usize j2 = j3 := Aeneas.Std.Result.ok_injective h3
      have v3 : j3.val = Lean42.Spec.dir w j.val / 2 := by
        rw [← h3', au_eq (by omega) h2, d1, Int.toNat_natCast]; rfl
      have v6 : j6.val = j.val + 1 := uadd_inv h7 (by omega) (by simp)
      refine ⟨by omega, fun q hq => ?_⟩
      have e6 := (arr_update_inv h6).2
      have e4 := (arr_index_inv h4).2
      have v5 := iadd_inv h5
      have v1 : (1#i32 : Std.I32).val = 1 := rfl
      rw [e6, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), v6, List.take_succ,
        show w[j.val]? = some (Lean42.Spec.dir w j.val) by rw [getElem?_word, if_pos (by omega)]]
      show _ = ((countAxis q (List.take j.val w ++ [Lean42.Spec.dir w j.val]) : Nat) : Int)
      rw [countAxis_append, countAxis_single]
      by_cases hq3 : q = j3.val
      · rw [if_pos hq3, if_pos (by rw [hq3, v3]; rfl), v5, v1, e4, ← hq3, hinv q hq]; push_cast; rfl
      · rw [if_neg hq3, if_neg (by intro he; apply hq3; rw [v3, ← he]; rfl), hinv q hq]; simp
    · rw [if_neg hlt] at hb
      have hb' := Aeneas.Std.Result.ok_injective hb
      rw [← hb']
      dsimp only
      have hj48 : j.val = w.length := by scalar_tac
      intro q hq
      rw [hinv q hq, hj48, List.take_of_length_le (by omega)]
  have e0 := key 0 (by omega); have e1 := key 1 (by omega); have e2 := key 2 (by omega)
  have hi' := (arr_index_inv hi).2
  have hi1' := (arr_index_inv hi1).2
  change i = c1.val[2]! at hi'
  change i1 = c1.val[1]! at hi1'
  rw [← hi'] at e2; rw [← hi1'] at e1
  obtain ⟨g1, g2⟩ := hS.2.2.2.1
  have a1 : i ≤ i1 := by scalar_tac
  rw [if_pos a1] at h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  have hi2' := (arr_index_inv hi2).2
  change i2 = c1.val[0]! at hi2'
  rw [← hi2'] at e0
  have hb := Aeneas.Std.Result.ok_injective h
  rw [← hb]
  have a2 : i1 ≤ i2 := by scalar_tac
  simpa using a2

theorem occ_run {s : Srch} (hA : Arr w s) {x : Std.I32} {v : V3} {b : Bool} (hv : v ∈ vset w)
    (hx : x.val = (pk v : Int)) (h : u2rs.search.Search.occupied s x = ok b) : b = true := by
  have hin : InB v := by
    obtain ⟨m, hm, rfl⟩ := mem_vset.mp hv
    exact vtx_inB hS (by omega) (by omega)
  have hlt := pk_lt hin
  have := ok_post (occupied_spec s x (by unfold L42.NS at hlt; omega) hA.occ_len) h
  rw [this, hx, Int.toNat_natCast]
  exact decide_eq_true (hA.occ v hv)

theorem pos_box (m : Nat) (hm : m ≤ w.length) : allowedR (Pv w m) = true ∨ Pv w m = 14368 := by
  have h0 : (14368 : Nat) = L42.ORG := by decide
  by_cases h1 : m = 0
  · right; rw [h1]; unfold Pv; rw [L42.SP.vtx_zero, h0, ORG_eq]
  · by_cases h2 : m = w.length
    · right; rw [h2]; unfold Pv; rw [hS.1.2.2.1, h0, ORG_eq]
    · left
      have hlt : Pv w m < 131072 := pk_lt (vtx_inB hS (by omega) (by omega))
      have ha : L42.allowed (Pv w m) = true := allowed_vtx hS (by omega) (by omega) (by omega)
      exact allowedR_of_B _ (by rw [← L42.TreeL42.allowed_eq _ hlt]; exact ha)

omit hN in
theorem corner_ok {x i : Nat} (hi1 : 1 ≤ i) (hi2 : i < w.length) (hN' : w.length ≤ maxN%)
    (h : L42.cornerSite (Lean42.Spec.dir w (i - 1)) (Lean42.Spec.dir w i) (Pv w (i - 1)) (Pv w (i + 1)) = some x) :
    ∃ v ∈ vset w, x = pk v := by
  obtain ⟨v, hv, e⟩ := corner_site hS hN' hi1 hi2 h
  exact ⟨v, hv, e⟩

theorem psi_ok {s : Srch} (hA : Arr w s) {b : Bool} (h : u2rs.search.Search.full_psi s 1#usize = ok b) : b = true := by
  unfold u2rs.search.Search.full_psi at h
  simp only [lift] at h
  obtain ⟨nu, hnu, h⟩ := ok_bind_inv h
  have hnu' := Aeneas.Std.Result.ok_injective hnu
  have hnv : nu.val = w.length := by rw [← hnu']; exact n_usize hA.n
  unfold u2rs.search.Search.full_psi_loop at h
  refine loop_ok_inv _ (fun x => x.1 = true ∧ 1 ≤ x.2.val) (fun r => r = true) ?_ _ b ⟨rfl, by simp⟩ h
  rintro ⟨o, i⟩ cf ⟨ho, hi1⟩ hb
  dsimp only at ho hi1 hb
  subst ho
  unfold u2rs.search.Search.full_psi_loop.body at hb
  by_cases hlt : i < nu
  · rw [if_pos hlt, if_pos rfl] at hb
    have hi : i.val < w.length := by scalar_tac
    obtain ⟨j0, h0, hb⟩ := ok_bind_inv hb
    obtain ⟨p0, hp0, hb⟩ := ok_bind_inv hb
    obtain ⟨d0, hd0, hb⟩ := ok_bind_inv hb
    obtain ⟨d1, hd1, hb⟩ := ok_bind_inv hb
    obtain ⟨j1, h1, hb⟩ := ok_bind_inv hb
    obtain ⟨p1, hp1, hb⟩ := ok_bind_inv hb
    obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
    obtain ⟨o2, ho2, hb⟩ := ok_bind_inv hb
    have hb' := Aeneas.Std.Result.ok_injective hb
    rw [← hb']
    dsimp only
    have v0 : j0.val = i.val - 1 := usub_inv h0 (by simpa using hi1)
    have v1 : j1.val = i.val + 1 := uadd_inv h1 (by omega) (by simp)
    refine ⟨?_, by omega⟩
    have a0 := hA.pos j0.val (by omega); rw [← (arr_index_inv hp0).2] at a0
    have a1 := hA.dirs j0.val (by omega); rw [← (arr_index_inv hd0).2] at a1
    have a2 := hA.dirs i.val hi; rw [← (arr_index_inv hd1).2] at a2
    have a3 := hA.pos j1.val (by omega); rw [← (arr_index_inv hp1).2] at a3
    have hps := ok_post (psi_site_spec p0 d0 d1 p1 _ _ a1 a2 (dir_lt hS.1.2.1 _) (dir_lt hS.1.2.1 _)
      (fun q hq => by rw [a0]; exact step_in_range _ q hq (pos_box hS hN _ (by omega)))
      (fun q hq => by rw [a3]; exact step_in_range _ q hq (pos_box hS hN _ (by omega)))) hx
    rw [a0, a3, Int.toNat_natCast, Int.toNat_natCast] at hps
    rcases hps with ⟨-, hneg⟩ | ⟨y, hy, hyv⟩
    · rw [if_neg (by intro hc; have : x.val ≥ 0 := by scalar_tac
                     omega)] at ho2
      exact (Aeneas.Std.Result.ok_injective ho2).symm
    · rw [if_pos (by have : x.val ≥ 0 := by omega
                     scalar_tac)] at ho2
      obtain ⟨b2, hb2, ho2⟩ := ok_bind_inv ho2
      rw [v0, v1] at hy
      obtain ⟨v, hv, e⟩ := corner_ok hS hi1 (by omega) (by omega) hy
      have hA' : ∀ s' : Srch, s'.occ = s.occ → u2rs.search.Search.occupied s' x = ok b2 → b2 = true := by
        intro s' hs' ho'
        refine occ_run hS hN (s := s) hA hv (by rw [hyv, e]) ?_
        unfold u2rs.search.Search.occupied at ho' ⊢
        rw [← hs']; exact ho'
      rw [hA' _ rfl hb2, if_pos rfl] at ho2
      exact (Aeneas.Std.Result.ok_injective ho2).symm
  · rw [if_neg hlt] at hb
    have hb' := Aeneas.Std.Result.ok_injective hb
    rw [← hb']

omit hS hN in
/-- the positions below `n` of the letters of axis `a`, in order -/
def axL (w : List Nat) (a n : Nat) : List Nat := (List.range n).filter fun x => decide (Lean42.Spec.dir w x / 2 = a)

omit hS hN in
theorem axL_succ (w : List Nat) (a n : Nat) :
    axL w a (n + 1) = axL w a n ++ (if Lean42.Spec.dir w n / 2 = a then [n] else []) := by
  unfold axL
  rw [List.range_succ, List.filter_append]
  congr 1
  by_cases h : Lean42.Spec.dir w n / 2 = a <;> simp [h]

omit hS hN in
theorem axL_mem (w : List Nat) (a n x : Nat) : x ∈ axL w a n ↔ x < n ∧ Lean42.Spec.dir w x / 2 = a := by
  unfold axL; simp

omit hS hN in
theorem axL_len (w : List Nat) (a n : Nat) : (axL w a n).length ≤ n := by
  unfold axL; exact le_trans (List.length_filter_le _ _) (by simp)

omit hS hN in
theorem axL_lt (w : List Nat) (a n : Nat) {p q : Nat} (hq : q < (axL w a n).length) (hpq : p < q) :
    (axL w a n)[p]! < (axL w a n)[q]! := by
  have hs : (axL w a n).Pairwise (· < ·) := List.Pairwise.filter _ List.pairwise_lt_range
  rw [gb _ _ hq, gb _ _ (by omega)]
  exact List.pairwise_iff_getElem.mp hs p q (by omega) hq hpq

omit hS hN in
/-- no position of the axis lies strictly between two neighbours of the list -/
theorem axL_gap (w : List Nat) (a n : Nat) {q x : Nat} (hq : q + 1 < (axL w a n).length)
    (h1 : (axL w a n)[q]! < x) (h2 : x < (axL w a n)[q + 1]!) : Lean42.Spec.dir w x / 2 ≠ a := by
  intro h
  have hn : (axL w a n)[q + 1]! < n := by
    rw [gb _ _ hq]; exact ((axL_mem w a n _).mp (List.getElem_mem hq)).1
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem ((axL_mem w a n x).mpr ⟨by omega, h⟩)
  have e' : (axL w a n)[r]! = x := by rw [gb _ _ hr]; exact e
  by_cases c1 : r ≤ q
  · rcases Nat.lt_or_eq_of_le c1 with c | c
    · have := axL_lt w a n (show q < _ by omega) c; omega
    · rw [c] at e'; omega
  · rcases Nat.lt_or_eq_of_le (show q + 1 ≤ r by omega) with c | c
    · have := axL_lt w a n hr c; omega
    · rw [← c] at e'; omega

omit hS hN in
theorem axL_first (w : List Nat) (a n : Nat) {x : Nat} (hx : x < n) (h0 : 0 < (axL w a n).length)
    (h : x < (axL w a n)[0]!) : Lean42.Spec.dir w x / 2 ≠ a := by
  intro h'
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem ((axL_mem w a n x).mpr ⟨hx, h'⟩)
  have e' : (axL w a n)[r]! = x := by rw [gb _ _ hr]; exact e
  rcases Nat.eq_zero_or_pos r with c | c
  · rw [c] at e'; omega
  · have := axL_lt w a n hr c; omega

omit hS hN in
theorem axL_last (w : List Nat) (a n : Nat) {q x : Nat} (hx : x < n) (hq : q + 1 = (axL w a n).length)
    (h : (axL w a n)[q]! < x) : Lean42.Spec.dir w x / 2 ≠ a := by
  intro h'
  obtain ⟨r, hr, e⟩ := List.getElem_of_mem ((axL_mem w a n x).mpr ⟨hx, h'⟩)
  have e' : (axL w a n)[r]! = x := by rw [gb _ _ hr]; exact e
  rcases Nat.lt_or_eq_of_le (show r ≤ q by omega) with c | c
  · have := axL_lt w a n (show q < _ by omega) c; omega
  · rw [c] at e'; omega

/-- the pair test at two cyclically consecutive letters of an axis: `T` is their cyclic distance -/
theorem pair_ok {s : Srch} (hA : Arr w s) {j j2 : Std.Usize} {T : Nat} {b : Bool} (hj : j.val < w.length) (hj2 : j2.val < w.length)
    (hT1 : 1 ≤ T) (hT : T ≤ w.length) (hTj : (j.val + T) % w.length = j2.val)
    (hgap : ∀ t, 1 ≤ t → t < T → Lean42.Spec.dir w ((j.val + t) % w.length) / 2 ≠ Lean42.Spec.dir w j.val / 2)
    (h : u2rs.search.Search.full_pair s j j2 = ok b) : b = true := by
  unfold u2rs.search.Search.full_pair at h
  simp only [lift] at h
  obtain ⟨nu, hnu, h⟩ := ok_bind_inv h
  have hnu' := Aeneas.Std.Result.ok_injective hnu
  have hnv : nu.val = w.length := by rw [← hnu']; exact n_usize hA.n
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  have hi2' : i1 ^^^ 1#i32 = i2 := Aeneas.Std.Result.ok_injective hi2
  have a := hA.dirs j2.val hj2; rw [← (arr_index_inv hi).2] at a
  have a1 := hA.dirs j.val hj; rw [← (arr_index_inv hi1).2] at a1
  have l1 := dir_lt hS.1.2.1 j.val
  have hx := xor1_rv i1 (by omega) (by omega)
  rw [hi2', a1, Int.toNat_natCast] at hx
  by_cases he : i = i2
  · rw [if_pos he] at h
    have hrev : Lean42.Spec.dir w j2.val = rev (Lean42.Spec.dir w j.val) := by
      rw [he, hx] at a; have : L42.rv (Lean42.Spec.dir w j.val) = Lean42.Spec.dir w j2.val := by exact_mod_cast a
      exact this.symm
    have hTlt : T < w.length := by
      by_contra hc
      have : T = w.length := by omega
      rw [this, Nat.add_mod_right, Nat.mod_eq_of_lt hj] at hTj
      rw [← hTj] at hrev; exact rev_ne hrev.symm
    have hT2 : 2 ≤ T := by
      by_contra hc
      have : T = 1 := by omega
      have := noU1 hS (by omega) (j := j.val) (by omega)
      rw [← ‹T = 1›, hTj] at this
      exact this hrev
    -- the curtain condition of the word
    obtain ⟨u0, hu2, huk, hv⟩ := hS.2.2.2.2.1 j.val (T - 1) (by omega) (by omega) (by omega)
      (fun t h1 h2 => hgap t h1 (by omega))
      (by rw [show j.val + (T - 1) + 1 = j.val + T by omega, hTj]; exact hrev)
    obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
    obtain ⟨i4, hi4, h⟩ := ok_bind_inv h
    obtain ⟨i5, hi5, h⟩ := ok_bind_inv h
    obtain ⟨i6, hi6, h⟩ := ok_bind_inv h
    obtain ⟨i7, hi7, h⟩ := ok_bind_inv h
    obtain ⟨i8, hi8, h⟩ := ok_bind_inv h
    obtain ⟨k, hk, h⟩ := ok_bind_inv h
    obtain ⟨i9, hi9, h⟩ := ok_bind_inv h
    obtain ⟨i10, hi10, h⟩ := ok_bind_inv h
    obtain ⟨back, hback, h⟩ := ok_bind_inv h
    have n48 : s.c.n.val = w.length := hA.n
    have w3 : i3.val = (j2.val : Int) := by
      rw [← Aeneas.Std.Result.ok_injective hi3, UScalar.hcast_val_eq]
      simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega
    have w4 : i4.val = (j.val : Int) := by
      rw [← Aeneas.Std.Result.ok_injective hi4, UScalar.hcast_val_eq]
      simp only [IScalarTy.numBits, Int.bmod]; norm_num; split_ifs <;> omega
    have w5 := isub_inv hi5
    have w6 := isub_inv hi6
    have w7 := irem_inv hi7 (by omega)
    have w8 := iadd_inv hi8
    have wk := irem_inv hk (by omega)
    have o1 : (1#i32 : Std.I32).val = 1 := rfl
    have hkv : k.val = (T : Int) - 1 := by
      rw [n48] at w7 w8 wk
      have hjT : (j.val + T = j2.val) ∨ (j.val + T = j2.val + w.length) := by
        rcases mod_cases (show j.val + T < 2 * w.length by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
      rw [tmod_small (by omega) (by omega)] at w7
      rcases hjT with h' | h'
      · rw [wk, w8, show i7.val = (T : Int) - 1 by omega, tmod_add (by omega) (by omega)]
      · rw [wk, w8, show i7.val + (w.length : Int) = (T : Int) - 1 by omega, tmod_small (by omega) (by omega)]
    have e9 : i1 ^^^ 1#i32 = i9 := Aeneas.Std.Result.ok_injective hi9
    have e10 : IScalar.hcast UScalarTy.Usize i9 = i10 := Aeneas.Std.Result.ok_injective hi10
    have v9 : i9.val = (L42.rv (Lean42.Spec.dir w j.val) : Int) := by rw [← e9, hi2', hx]
    have hrv6 := U2rsLeaf.rv_lt6 _ l1
    have v10 : i10.val = L42.rv (Lean42.Spec.dir w j.val) := by
      have hs : lift (IScalar.hcast UScalarTy.Usize i9) ⦃ r => r.val = i9.val.toNat ⦄ := by step*; omega
      rw [lift, WP.spec_ok] at hs; rw [← e10, hs, v9, Int.toNat_natCast]
    have vb := ok_post (Geometry.delta_spec i10 (by omega)) hback
    rw [v10] at vb
    unfold u2rs.search.Search.full_pair_loop at h
    refine loop_ok_inv _ (fun x => 2 ≤ x.2.val ∧ (x.1 = true ∨ x.2.val ≤ (u0 : Int))) (fun r => r = true) ?_ _ b
      ⟨by decide, Or.inr (by show (2 : Int) ≤ _; omega)⟩ h
    rintro ⟨sat, u⟩ cf ⟨hu, hinv⟩ hb
    dsimp only at hu hinv hb
    unfold u2rs.search.Search.full_pair_loop.body at hb
    cases sat with
    | true =>
      by_cases hle : u ≤ k
      · rw [if_pos hle, if_pos rfl] at hb
        rw [← Aeneas.Std.Result.ok_injective hb]
      · rw [if_neg hle] at hb
        rw [← Aeneas.Std.Result.ok_injective hb]
    | false =>
      have huu : u.val ≤ (u0 : Int) := hinv.resolve_left (by decide)
      rw [if_pos (show u ≤ k from (show u.val ≤ k.val by omega)), if_neg (by decide)] at hb
      obtain ⟨i24, h24, hb⟩ := ok_bind_inv hb
      obtain ⟨i25, h25, hb⟩ := ok_bind_inv hb
      obtain ⟨i26, h26, hb⟩ := ok_bind_inv hb
      obtain ⟨i27, h27, hb⟩ := ok_bind_inv hb
      obtain ⟨i28, h28, hb⟩ := ok_bind_inv hb
      obtain ⟨b22, h22, hb⟩ := ok_bind_inv hb
      obtain ⟨sat1, h1, hb⟩ := ok_bind_inv hb
      obtain ⟨u1, h1u, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have wu := iadd_inv h1u
      refine ⟨by omega, ?_⟩
      by_cases hlast : u.val = (u0 : Int)
      · left
        have v24 : i24.val = u0 := by
          have hs : lift (IScalar.hcast UScalarTy.Usize u) ⦃ r => r.val = u.val.toNat ⦄ := by step*
          rw [lift, WP.spec_ok] at hs; rw [← Aeneas.Std.Result.ok_injective h24, hs]; omega
        have v25 := uadd_inv h25 (by omega) (by omega)
        have v26 := urem_inv h26 (by omega)
        rw [v25, v24, hnv] at v26
        have hm48 : i26.val < w.length := by rw [v26]; exact Nat.mod_lt _ (by omega)
        have a27 := hA.pos i26.val (by omega)
        rw [← (arr_index_inv h27).2] at a27
        have hge : 4096 ≤ Pv w i26.val := by
          rcases pos_box hS hN i26.val (by omega) with hh | hh
          · unfold allowedR L42.cx L42.cy L42.cz L42.NS at hh
            simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at hh; omega
          · omega
        have v28 : i28.val = (pk (vtx w i26.val - unit (Lean42.Spec.dir w j.val)) : Int) := by
          have hbd := delta_bounds _ hrv6
          rw [iadd_inv h28, a27, vb, ← Geometry.mv_int _ _ (by omega)]
          have := back_pk (vtx_inB hS (show w.length ≤ maxN% by omega) (show i26.val ≤ w.length by omega)) l1
          show ((L42.back (Pv w i26.val) (Lean42.Spec.dir w j.val) : Nat) : Int) = _
          unfold Pv; rw [this]
        rw [← v26] at hv
        have hA' : ∀ s' : Srch, s'.occ = s.occ → u2rs.search.Search.occupied s' i28 = ok b22 → b22 = true := by
          intro s' hs' ho'
          refine occ_run hS hN (s := s) hA hv v28 ?_
          unfold u2rs.search.Search.occupied at ho' ⊢
          rw [← hs']; exact ho'
        rw [hA' _ rfl h22, if_pos rfl] at h1
        exact (Aeneas.Std.Result.ok_injective h1).symm
      · right; omega
  · rw [if_neg he] at h
    exact (Aeneas.Std.Result.ok_injective h).symm

theorem axis_positions_ok {s : Srch} (hA : Arr w s) {a : Std.I32} {an : Nat} (ha : a.val = (an : Int))
    {ia : Std.Array Std.Usize 56#usize} {m : Std.Usize} (h : u2rs.search.Search.axis_positions s a = ok (ia, m)) :
    m.val = (axL w an w.length).length ∧ ∀ q < m.val, (ia.val[q]!).val = (axL w an w.length)[q]! := by
  unfold u2rs.search.Search.axis_positions at h
  simp only [lift] at h
  obtain ⟨nu, hnu, h⟩ := ok_bind_inv h
  have hnu' := Aeneas.Std.Result.ok_injective hnu
  have hnv : nu.val = w.length := by rw [← hnu']; exact n_usize hA.n
  unfold u2rs.search.Search.axis_positions_loop at h
  refine loop_ok_inv _
    (fun x => x.2.2.val ≤ w.length ∧ x.2.1.val = (axL w an x.2.2.val).length ∧
      ∀ q < x.2.1.val, (x.1.val[q]!).val = (axL w an x.2.2.val)[q]!)
    (fun r => r.2.val = (axL w an w.length).length ∧ ∀ q < r.2.val, (r.1.val[q]!).val = (axL w an w.length)[q]!) ?_ _ (ia, m)
    ⟨by simp, by simp [axL], fun q hq => by simp at hq⟩ h
  rintro ⟨ib, m1, i⟩ cf ⟨hi, hm, hinv⟩ hb
  dsimp only at hi hm hinv hb
  unfold u2rs.search.Search.axis_positions_loop.body at hb
  by_cases hlt : i < nu
  · rw [if_pos hlt] at hb
    have hiv : i.val < w.length := by scalar_tac
    have hml := axL_len w an i.val
    obtain ⟨i1, h1, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, h2, hb⟩ := ok_bind_inv hb
    obtain ⟨⟨ic, m2⟩, h3, hb⟩ := ok_bind_inv hb
    obtain ⟨i3, h4, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have d1 := hA.dirs i.val hiv
    rw [← (arr_index_inv h1).2] at d1
    have l1 := dir_lt hS.1.2.1 i.val
    have v2 : i2.val = (Lean42.Spec.dir w i.val / 2 : Nat) := by
      have hs : i1 >>> 1#i32 ⦃ r => r.val = i1.val / 2 ⦄ := by
        step; simp_all [Int.shiftRight_eq_div_pow]
      rw [ok_post hs h2, d1]; omega
    have v3 : i3.val = i.val + 1 := uadd_inv h4 (by omega) (by simp)
    rw [v3, axL_succ]
    refine ⟨by omega, ?_⟩
    by_cases hax : i2 = a
    · rw [if_pos hax] at h3
      obtain ⟨a2, h5, h3⟩ := ok_bind_inv h3
      obtain ⟨m3, h6, h3⟩ := ok_bind_inv h3
      have h3' := Aeneas.Std.Result.ok_injective h3
      rw [Prod.mk.injEq] at h3'
      obtain ⟨e1, e2⟩ := h3'
      have v6 : m3.val = m1.val + 1 := uadd_inv h6 (by omega) (by simp)
      have hax' : Lean42.Spec.dir w i.val / 2 = an := by rw [hax, ha] at v2; exact_mod_cast v2.symm
      rw [if_pos hax', ← e1, ← e2, (arr_update_inv h5).2]
      refine ⟨by rw [v6, hm]; simp, fun q hq => ?_⟩
      rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), List.getElem!_eq_getElem?_getD (l := axL w an i.val ++ [i.val])]
      by_cases hqm : q = m1.val
      · rw [if_pos hqm, List.getElem?_append_right (by omega), show q - (axL w an i.val).length = 0 by omega]; rfl
      · rw [if_neg hqm, hinv q (by omega), List.getElem?_append_left (by omega), ← List.getElem!_eq_getElem?_getD]
    · rw [if_neg hax] at h3
      have h3' := Aeneas.Std.Result.ok_injective h3
      rw [Prod.mk.injEq] at h3'
      obtain ⟨e1, e2⟩ := h3'
      have hax' : ¬ Lean42.Spec.dir w i.val / 2 = an := by
        intro hc; apply hax; apply IScalar.eq_of_val_eq; rw [v2, ha, hc]
      rw [if_neg hax', List.append_nil, ← e1, ← e2]
      exact ⟨hm, hinv⟩
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have : i.val = w.length := by scalar_tac
    rw [this] at hm hinv
    exact ⟨hm, hinv⟩

theorem axis_ok {s : Srch} (hA : Arr w s) {a : Std.I32} (ha0 : 0 ≤ a.val) {b : Bool}
    (h : u2rs.search.Search.full_axis s a = ok b) : b = true := by
  obtain ⟨an, ha⟩ : ∃ an : Nat, a.val = (an : Int) := ⟨a.val.toNat, by omega⟩
  unfold u2rs.search.Search.full_axis at h
  obtain ⟨⟨ia, m⟩, hp, h⟩ := ok_bind_inv h
  obtain ⟨hm, hia⟩ := axis_positions_ok hS hN hA ha hp
  have hml := axL_len w an w.length
  change u2rs.search.Search.full_axis_loop s ia m true 0#usize = ok b at h
  unfold u2rs.search.Search.full_axis_loop at h
  refine loop_ok_inv _ (fun x => x.1 = true) (fun r => r = true) ?_ _ b rfl h
  rintro ⟨o, q⟩ cf ho hb
  dsimp only at ho hb
  subst ho
  unfold u2rs.search.Search.full_axis_loop.body at hb
  by_cases hlt : q < m
  · rw [if_pos hlt, if_pos rfl] at hb
    have hq : q.val < m.val := by scalar_tac
    obtain ⟨j, hj, hb⟩ := ok_bind_inv hb
    obtain ⟨i1, h1, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, h2, hb⟩ := ok_bind_inv hb
    obtain ⟨j2, hj2, hb⟩ := ok_bind_inv hb
    obtain ⟨o2, ho2, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have v1 : i1.val = q.val + 1 := uadd_inv h1 (by omega) (by simp)
    have v2 := urem_inv h2 (by omega)
    rw [v1] at v2
    have hq2 : i2.val < m.val := by rw [v2]; exact Nat.mod_lt _ (by omega)
    have ej := hia q.val hq
    rw [← (arr_index_inv hj).2] at ej
    have ej2 := hia i2.val hq2
    rw [← (arr_index_inv hj2).2] at ej2
    have mem : ∀ r, r < m.val → (axL w an w.length)[r]! < w.length ∧ Lean42.Spec.dir w ((axL w an w.length)[r]!) / 2 = an := by
      intro r hr
      rw [gb _ _ (show r < (axL w an w.length).length by omega)]
      exact (axL_mem w an w.length _).mp (List.getElem_mem _)
    have mj := mem q.val hq
    have mj2 := mem i2.val hq2
    rw [← ej] at mj; rw [← ej2] at mj2
    by_cases hlast : q.val + 1 < m.val
    · rw [Nat.mod_eq_of_lt hlast] at v2
      have hlt2 := axL_lt w an w.length (show q.val + 1 < _ by omega) (Nat.lt_succ_self q.val)
      rw [← ej] at hlt2
      rw [v2] at ej2; rw [← ej2] at hlt2
      refine pair_ok hS hN hA (T := j2.val - j.val) mj.1 mj2.1 (by omega) (by omega)
        (by rw [show j.val + (j2.val - j.val) = j2.val by omega]; exact Nat.mod_eq_of_lt mj2.1) ?_ ho2
      intro t t1 t2
      rw [Nat.mod_eq_of_lt (by omega), mj.2]
      exact axL_gap w an w.length (q := q.val) (by omega) (by rw [← ej]; omega) (by rw [← ej2]; omega)
    · have hqm : q.val + 1 = m.val := by omega
      rw [hqm, Nat.mod_self] at v2
      rw [v2] at ej2
      have hle : j2.val ≤ j.val := by
        rcases Nat.eq_zero_or_pos q.val with c | c
        · rw [c] at ej; omega
        · have := axL_lt w an w.length (show q.val < _ by omega) c; omega
      refine pair_ok hS hN hA (T := j2.val + w.length - j.val) mj.1 mj2.1 (by omega) (by omega)
        (by rw [show j.val + (j2.val + w.length - j.val) = j2.val + w.length by omega, Nat.add_mod_right]
            exact Nat.mod_eq_of_lt mj2.1) ?_ ho2
      intro t t1 t2
      rw [mj.2]
      by_cases hw' : j.val + t < w.length
      · rw [Nat.mod_eq_of_lt hw']
        exact axL_last w an w.length (q := q.val) hw' (by omega) (by rw [← ej]; omega)
      · rw [((mod_cases (show j.val + t < 2 * w.length by omega)).resolve_left (by omega)).2]
        exact axL_first w an w.length (by omega) (by omega) (by rw [← ej2]; omega)
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]

theorem curtains_ok {s : Srch} (hA : Arr w s) {b : Bool} (h : u2rs.search.Search.full_curtains s 0#i32 = ok b) :
    b = true := by
  unfold u2rs.search.Search.full_curtains u2rs.search.Search.full_curtains_loop at h
  refine loop_ok_inv _ (fun x => x.1 = true ∧ 0 ≤ x.2.val) (fun r => r = true) ?_ _ b ⟨rfl, by decide⟩ h
  rintro ⟨o, a⟩ cf ⟨ho, ha⟩ hb
  dsimp only at ho ha hb
  subst ho
  unfold u2rs.search.Search.full_curtains_loop.body at hb
  by_cases hlt : a < 3#i32
  · rw [if_pos hlt, if_pos rfl] at hb
    obtain ⟨o2, ho2, hb⟩ := ok_bind_inv hb
    obtain ⟨a1, ha1, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    have := iadd_inv ha1
    have o1 : (1#i32 : Std.I32).val = 1 := rfl
    exact ⟨axis_ok hS hN hA ha ho2, by dsimp only; omega⟩
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]

/-- `full_ok` accepts `w` -/
theorem full_ok_true {s : Srch} (hA : Arr w s) {b : Bool} (h : u2rs.search.Search.full_ok s = ok b) : b = true := by
  unfold u2rs.search.Search.full_ok at h
  obtain ⟨b1, h1, h⟩ := ok_bind_inv h
  rw [if_pos (no_back_ok hS hN hA h1)] at h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
  obtain ⟨i4, hi4, h⟩ := ok_bind_inv h
  have vi : i.val = w.length := by rw [← Aeneas.Std.Result.ok_injective hi]; exact n_usize hA.n
  have h1v : (1#usize).val = 1 := rfl
  have v1 : i1.val = (w.length - 1) := by
    have := usub_inv hi1 (by rw [vi, h1v]; have := hS.1.1; omega); rw [this, vi, h1v]
  have a2 := hA.dirs i1.val (by have := hS.1.1; omega); rw [← (arr_index_inv hi2).2, v1] at a2
  have a4 := hA.dirs 0 (by have := hS.1.1; omega)
  have e4 := (arr_index_inv hi4).2
  change i4 = s.dirs.val[0]! at e4
  rw [← e4] at a4
  have l2 := dir_lt hS.1.2.1 (w.length - 1)
  have hx := xor1_rv i2 (by omega) (by omega)
  have e3 : i2 ^^^ 1#i32 = i3 := Aeneas.Std.Result.ok_injective hi3
  rw [e3, a2, Int.toNat_natCast] at hx
  have h4 := hS.2.2.1
  have h4' : Lean42.Spec.dir w 0 < L42.rv (Lean42.Spec.dir w (w.length - 1)) := h4
  rw [if_pos (show i3 > i4 from (show i4.val < i3.val by omega))] at h
  obtain ⟨b2, h2, h⟩ := ok_bind_inv h
  rw [if_pos (curtains_ok hS hN hA h2)] at h
  obtain ⟨b3, h3, h⟩ := ok_bind_inv h
  rw [if_pos (psi_ok hS hN hA h3)] at h
  exact counts_ok hS hN hA h

end U2rs.Refine
