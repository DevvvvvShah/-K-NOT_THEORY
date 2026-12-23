import U2rs.Proofs.Travel.Prim
/-! # Held-Karp (`hk_len`) is at most the length of every path through all the points -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

/-! ## Masks and paths -/

/-- the bit mask of a list of indices -/
def msk : List ℕ → ℕ
  | [] => 0
  | a :: l => msk l ||| 2 ^ a

theorem msk_bit (l : List ℕ) (j : ℕ) : (msk l).testBit j = decide (j ∈ l) := by
  induction l with
  | nil => simp [msk]
  | cons a l ih =>
    rw [msk, Nat.testBit_or, ih, Nat.testBit_two_pow]
    by_cases h : j = a
    · simp [h]
    · simp [h, Ne.symm h]

theorem msk_eq_of_mem {l l' : List ℕ} (h : ∀ j, j ∈ l ↔ j ∈ l') : msk l = msk l' := by
  apply Nat.eq_of_testBit_eq
  intro j
  rw [msk_bit, msk_bit]
  exact decide_eq_decide.2 (h j)

theorem msk_pos {l : List ℕ} {a : ℕ} (h : a ∈ l) : msk l ≠ 0 := by
  intro e
  have := msk_bit l a
  rw [e] at this
  simp [h] at this

/-- a mask with two bits is not a power of two -/
theorem msk_two {l : List ℕ} {a b : ℕ} (ha : a ∈ l) (hb : b ∈ l) (hab : a ≠ b) :
    msk l &&& (msk l - 1) ≠ 0 := by
  intro h
  have h0 := msk_pos ha
  obtain ⟨n, hn⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo h0).1 h
  have h1 := msk_bit l a
  have h2 := msk_bit l b
  rw [hn, Nat.testBit_two_pow] at h1 h2
  simp [ha, hb] at h1 h2
  omega

theorem msk_single (a : ℕ) : msk [a] = 2 ^ a := by simp [msk]

/-- length of the path through the points of `l` in order, without the start and the end -/
def chain (e : ℕ → ℕ → ℤ) : List ℕ → ℤ
  | a :: b :: l => e a b + chain e (b :: l)
  | _ => 0

/-- the last point -/
def lst (l : List ℕ) : ℕ := l.getLastD 0

/-- cost of the path from the start through `l` -/
def cost (f : ℕ → ℤ) (e : ℕ → ℕ → ℤ) (l : List ℕ) : ℤ := f (l.headD 0) + chain e l

theorem chain_snoc (e : ℕ → ℕ → ℤ) (i : ℕ) : ∀ l : List ℕ, l ≠ [] → chain e (l ++ [i]) = chain e l + e (lst l) i
  | [], h => absurd rfl h
  | [a], _ => by simp [chain, lst]
  | a :: b :: l, _ => by
    have := chain_snoc e i (b :: l) (by simp)
    simp only [List.cons_append, chain] at this ⊢
    rw [this]
    have : lst (a :: b :: l) = lst (b :: l) := by simp [lst]
    rw [this]; ring

theorem cost_snoc (f : ℕ → ℤ) (e : ℕ → ℕ → ℤ) (l : List ℕ) (h : l ≠ []) (i : ℕ) :
    cost f e (l ++ [i]) = cost f e l + e (lst l) i := by
  have : (l ++ [i]).headD 0 = l.headD 0 := by
    cases l with
    | nil => exact absurd rfl h
    | cons a t => rfl
  unfold cost
  rw [this, chain_snoc e i l h]; ring

/-! ## The table -/

/-- entry `(M, i)` of the table -/
def ent (dpt : Array (Array Std.I32 8#usize) 256#usize) (M i : ℕ) : ℤ := ((dpt.val[M]!).val[i]!).val

/-- entry `(i, j)` of the distance table -/
def dqe (dq : Array (Array Std.I32 8#usize) 8#usize) (i j : ℕ) : ℤ := ((dq.val[i]!).val[j]!).val

section
variable (k : ℕ) (f : ℕ → ℤ) (e : ℕ → ℕ → ℤ)

/-- the paths that the table knows about: points below `k`, none twice -/
def Path (l : List ℕ) : Prop := l ≠ [] ∧ l.Nodup ∧ ∀ a ∈ l, a < k

/-- the state of the table when all masks below `m` are done -/
structure DP (dpt : Array (Array Std.I32 8#usize) 256#usize) (m : ℕ) : Prop where
  single : ∀ i < k, ent dpt (2 ^ i) i = f i
  le : ∀ l, Path k l → msk l < m → ent dpt (msk l) (lst l) ≤ cost f e l
  rng : ∀ M i, i < k → M.testBit i = true → (M < m ∨ M = 2 ^ i) → 0 ≤ ent dpt M i ∧ ent dpt M i ≤ 1048576

end

theorem idx8 {α : Type} [Inhabited α] (a : Array α 8#usize) (i : Std.Usize) (h : i.val < 8) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 8 := a.property
  obtain ⟨r, hr, ex⟩ := wp_spec_to_exists (Array.index_usize_spec a i (by scalar_tac))
  rw [hr, ex, ← U2rs.gb _ _ (by omega)]

theorem idx256 {α : Type} [Inhabited α] (a : Array α 256#usize) (i : Std.Usize) (h : i.val < 256) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 256 := a.property
  obtain ⟨r, hr, ex⟩ := wp_spec_to_exists (Array.index_usize_spec a i (by scalar_tac))
  rw [hr, ex, ← U2rs.gb _ _ (by omega)]

theorem upd8 {α : Type} [Inhabited α] (a : Array α 8#usize) (i : Std.Usize) (v : α) (h : i.val < 8) :
    ∃ a', Array.update a i v = ok a' ∧ ∀ j < 8, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have la : a.val.length = 8 := a.property
  obtain ⟨r, hr, ex⟩ := wp_spec_to_exists (Array.update_spec a i v (by scalar_tac))
  refine ⟨r, hr, fun j hj => ?_⟩
  rw [ex, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]

/-- `dp[m][i] = v` through `index_mut` -/
theorem write_dp (dpt : Array (Array Std.I32 8#usize) 256#usize) (m i : Std.Usize) (v : Std.I32)
    (hm : m.val < 256) (hi : i.val < 8) :
    ∃ (row row' : Array Std.I32 8#usize) (back : Array Std.I32 8#usize → Array (Array Std.I32 8#usize) 256#usize),
      Array.index_mut_usize dpt m = ok (row, back) ∧ Array.update row i v = ok row' ∧
      ∀ M j, M < 256 → j < 8 → ent (back row') M j = if M = m.val ∧ j = i.val then v.val else ent dpt M j := by
  have la : dpt.val.length = 256 := dpt.property
  obtain ⟨⟨row, back⟩, h1, h2⟩ := wp_spec_to_exists (Array.index_mut_usize_spec dpt m (by scalar_tac))
  change row = dpt.val[m.val] ∧ back = dpt.set m at h2
  obtain ⟨hrow', hback⟩ := h2
  have hrow : row = dpt.val[m.val]! := by rw [hrow', U2rs.gb _ _ (by omega)]
  obtain ⟨row', h3, h4⟩ := upd8 row i v hi
  refine ⟨row, row', back, h1, h3, fun M j hM hj => ?_⟩
  unfold ent
  rw [hback, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
  by_cases hMm : M = m.val
  · rw [if_pos hMm, h4 j hj]
    by_cases hji : j = i.val
    · rw [if_pos hji, if_pos ⟨hMm, hji⟩]
    · rw [if_neg hji, if_neg (fun c => hji c.2), hrow, hMm]
  · rw [if_neg hMm, if_neg (fun c => hMm c.1)]

theorem bit_of_shr (M i : ℕ) : (M >>> i) &&& 1 = 0 ↔ M.testBit i = false := by
  rw [Nat.and_one_is_mod, Nat.testBit_eq_decide_div_mod_eq, Nat.shiftRight_eq_div_pow]
  simp only [decide_eq_false_iff_not]
  omega

theorem shl1 (k : Std.Usize) (hk : k.val ≤ 8) : ∃ r, 1#usize <<< k = ok r ∧ r.val = 2 ^ k.val := by
  have hsz : 512 ≤ UScalar.size .Usize := by
    rw [UScalar.size]
    have : 32 ≤ UScalarTy.numBits .Usize := by
      simp only [UScalarTy.numBits]
      rcases System.Platform.numBits_eq with h | h <;> omega
    exact le_trans (by norm_num) (Nat.pow_le_pow_right (by norm_num) this)
  have hb : k.val < UScalarTy.numBits .Usize := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨r, hr, h1, _⟩ := wp_spec_to_exists (UScalar.ShiftLeft_spec 1#usize k _ hb rfl)
  refine ⟨r, hr, ?_⟩
  have p : 2 ^ k.val ≤ 256 := Nat.pow_le_pow_right (n := 2) (i := k.val) (j := 8) (by norm_num) hk
  have h1u : (1#usize).val = 1 := by simp
  rw [h1, h1u, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt (by omega)]

theorem shr1 (m i : Std.Usize) (hi : i.val < 32) : ∃ r, m >>> i = ok r ∧ r.val = m.val >>> i.val := by
  have hb : i.val < UScalarTy.numBits .Usize := by
    simp only [UScalarTy.numBits]
    rcases System.Platform.numBits_eq with h | h <;> omega
  obtain ⟨r, hr, h1, _⟩ := wp_spec_to_exists (UScalar.ShiftRight_spec m i hb)
  exact ⟨r, hr, h1⟩

theorem shl20 : ∃ r : Std.I32, (1#i32 <<< 20#i32) = ok r ∧ r.val = 1048576 := ⟨1048576#i32, rfl, rfl⟩

/-! ## The loops -/

/-- the distances of the points, as `hk_len` computes them first -/
def DQ (s : Srch) (k : ℕ) (dq : Array (Array Std.I32 8#usize) 8#usize) : Prop :=
  ∀ i < k, ∀ j < k, dqe dq i j = dp s (2 + i) (2 + j)

/-- the state with another table -/
def updT (s : Srch) (t : Array (Array Std.I32 8#usize) 256#usize) : Srch :=
  { s with scr := { s.scr with dp := t } }

theorem hk_dq_spec (s : Srch) (k : Std.Usize) (hk : k.val ≤ 8) (hp : PtsOK s (2 + k.val))
    (dq0 : Array (Array Std.I32 8#usize) 8#usize) :
    u2rs.search.Search.hk_len_loop0 s k dq0 0#usize ⦃ r => r.1 = s ∧ DQ s k.val r.2 ⦄ := by
  unfold u2rs.search.Search.hk_len_loop0
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val)
    (fun p => p.1 = s ∧ p.2.2.val ≤ k.val ∧ ∀ i < p.2.2.val, ∀ j < k.val, dqe p.2.1 i j = dp s (2 + i) (2 + j))
  · rintro ⟨self, dq, i⟩ ⟨hself, hi, hinv⟩
    simp only at hself hi hinv ⊢
    subst hself
    unfold u2rs.search.Search.hk_len_loop0.body
    by_cases hlt : i < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : i.val = k.val := by scalar_tac
      exact ⟨trivial, fun x hx y hy => hinv x (by omega) y hy⟩
    simp only [hlt, ite_true]
    have hi' : i.val < k.val := by scalar_tac
    unfold u2rs.search.Search.hk_len_loop0_loop0
    apply WP.spec_bind (loop.spec_decr_nat (fun p => k.val - p.2.val)
      (fun p => p.2.val ≤ k.val ∧ (∀ x < i.val, ∀ y < k.val, dqe p.1 x y = dp self (2 + x) (2 + y)) ∧
        ∀ y < p.2.val, dqe p.1 i.val y = dp self (2 + i.val) (2 + y))
      (post := fun r : Srch × Array (Array Std.I32 8#usize) 8#usize => r.1 = self ∧
        ∀ x < i.val + 1, ∀ y < k.val, dqe r.2 x y = dp self (2 + x) (2 + y))
      _ (dq, 0#usize) ?inner ⟨by simp, hinv, fun y hy => by simp at hy⟩)
    case inner =>
      rintro ⟨d, j⟩ ⟨hj, hold, hrow⟩
      simp only at hj hold hrow ⊢
      unfold u2rs.search.Search.hk_len_loop0_loop0.body
      by_cases hlj : j < k
      swap
      · simp only [hlj, ite_false, WP.spec_ok]
        have ev : j.val = k.val := by scalar_tac
        refine ⟨trivial, fun x hx y hy => ?_⟩
        by_cases ex : x = i.val
        · rw [ex]; exact hrow y (by omega)
        · exact hold x (by omega) y hy
      simp only [hlj, ite_true]
      have hj' : j.val < k.val := by scalar_tac
      have h2u : (2#usize).val = 2 := by simp
      obtain ⟨i1, e1, v1⟩ := wp_spec_to_exists (addU 2#usize i (by omega))
      obtain ⟨i3, e3, v3⟩ := wp_spec_to_exists (addU 2#usize j (by omega))
      have w1 : i1.val = 2 + i.val := by omega
      have w3 : i3.val = 2 + j.val := by omega
      obtain ⟨dd, ed, vd⟩ := mdist_pts self (2 + k.val) hp i1.val i3.val (by omega) (by omega)
      obtain ⟨⟨row, back⟩, m1, m2⟩ := wp_spec_to_exists (Array.index_mut_usize_spec d i (by scalar_tac))
      have ld : d.val.length = 8 := d.property
      change row = d.val[i.val] ∧ back = d.set i at m2
      obtain ⟨erow', eback⟩ := m2
      have erow : row = d.val[i.val]! := by rw [erow', U2rs.gb _ _ (by omega)]
      obtain ⟨row', u1, u2⟩ := upd8 row j dd (by omega)
      obtain ⟨j1, ej, vj⟩ := usize_succ j (by omega)
      rw [e1, bind_ok, idx226 self.scr.pts i1 (by omega), bind_ok, e3, bind_ok, idx226 self.scr.pts i3 (by omega),
        bind_ok, ed, bind_ok, m1, bind_ok]
      refine WP.spec_bind (Pₘ := fun a1 => a1 = row') (by rw [u1, WP.spec_ok]) ?_
      intro a1 ha1
      rw [ha1]
      refine WP.spec_bind (Pₘ := fun j2 => j2 = j1) (by rw [ej, WP.spec_ok]) ?_
      intro j2 hj2
      rw [hj2]
      rw [WP.spec_ok]
      dsimp only
      have ent' : ∀ x < 8, ∀ y < 8, dqe (back row') x y =
          if x = i.val ∧ y = j.val then dd.val else dqe d x y := by
        intro x hx y hy
        unfold dqe
        rw [eback, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        by_cases ex : x = i.val
        · rw [if_pos ex, u2 y hy]
          by_cases ey : y = j.val
          · rw [if_pos ey, if_pos ⟨ex, ey⟩]
          · rw [if_neg ey, if_neg (fun c => ey c.2), erow, ex]
        · rw [if_neg ex, if_neg (fun c => ex c.1)]
      refine ⟨⟨by omega, fun x hx y hy => ?_, fun y hy => ?_⟩, by omega⟩
      · rw [ent' x (by omega) y (by omega), if_neg (fun c => by omega)]
        exact hold x hx y hy
      · rw [ent' i.val (by omega) y (by omega)]
        split
        · rename_i c
          rw [vd, w1, w3, c.2]
        · rename_i c
          have : y ≠ j.val := fun h => c ⟨rfl, h⟩
          exact hrow y (by omega)
    rintro ⟨self1, dq1⟩ ⟨hs1, hd1⟩
    dsimp only at hs1 hd1 ⊢
    obtain ⟨i1, ei, vi⟩ := usize_succ i (by omega)
    refine WP.spec_bind (Pₘ := fun i2 => i2 = i1) (by rw [ei, WP.spec_ok]) ?_
    intro i2 hi2
    rw [hi2]
    rw [WP.spec_ok]
    dsimp only
    exact ⟨⟨hs1, by omega, by rw [vi]; exact hd1⟩, by omega⟩
  · exact ⟨rfl, by simp, fun i hi => by simp at hi⟩

/-- the start row: the distances from `fr` to the points -/
def FR (s : Srch) (fr : Std.I32) (i : ℕ) : ℤ := (L42.mdist fr.val.toNat (pt s (2 + i)) : ℤ)

theorem xor_bit_lt {m i : ℕ} (h : m.testBit i = true) : m ^^^ 2 ^ i < m := by
  refine Nat.lt_of_testBit i ?_ h (fun j hj => ?_)
  · rw [Nat.testBit_xor, h, Nat.testBit_two_pow_self]; rfl
  · rw [Nat.testBit_xor, Nat.testBit_two_pow, decide_eq_false (by omega), Bool.xor_false]

theorem pow_and (i : ℕ) : 2 ^ i &&& (2 ^ i - 1) = 0 :=
  (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by positivity)).2 ⟨i, rfl⟩

theorem hk_init_spec (s : Srch) (fr : Std.I32) (hfr : 0 ≤ fr.val ∧ fr.val < 131072) (k : Std.Usize)
    (hk : k.val ≤ 8) (hp : PtsOK s (2 + k.val)) :
    u2rs.search.Search.hk_len_loop1 s fr k 0#usize ⦃ r => ∃ t, r = updT s t ∧
      ∀ i < k.val, ent t (2 ^ i) i = FR s fr i ∧ 0 ≤ FR s fr i ∧ FR s fr i ≤ 200 ⦄ := by
  unfold u2rs.search.Search.hk_len_loop1
  apply loop.spec_decr_nat (fun p => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ ∃ t, p.1 = updT s t ∧
      ∀ i < p.2.val, ent t (2 ^ i) i = FR s fr i ∧ 0 ≤ FR s fr i ∧ FR s fr i ≤ 200)
  · rintro ⟨self, i⟩ ⟨hi, t, hself, hinv⟩
    simp only at hi hself hinv ⊢
    subst hself
    unfold u2rs.search.Search.hk_len_loop1.body
    by_cases hlt : i < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : i.val = k.val := by scalar_tac
      exact ⟨t, rfl, fun x hx => hinv x (by omega)⟩
    simp only [hlt, ite_true]
    have hi' : i.val < k.val := by scalar_tac
    have h2u : (2#usize).val = 2 := by simp
    obtain ⟨i1, e1, v1⟩ := wp_spec_to_exists (addU 2#usize i (by omega))
    have w1 : i1.val = 2 + i.val := by omega
    have hpt := hp i1.val (by omega)
    obtain ⟨dd, ed, vd⟩ := wp_spec_to_exists (Geometry.mdist_spec fr (s.scr.pts.val[i1.val]!) hfr hpt)
    obtain ⟨i4, e4, v4⟩ := shl1 i (by omega)
    have p256 : 2 ^ i.val < 256 := Nat.pow_lt_pow_right (n := 8) (by norm_num) (by omega)
    have e0 : (updT s t).scr.pts = s.scr.pts := rfl
    have e0' : (updT s t).scr.dp = t := rfl
    rw [e1, bind_ok, e0, e0', idx226 s.scr.pts i1 (by omega), bind_ok, ed, bind_ok, e4, bind_ok]
    obtain ⟨row, row', back, m1, m2, m3⟩ := write_dp t i4 i dd (by omega) (by omega)
    obtain ⟨j1, ej, vj⟩ := usize_succ i (by omega)
    rw [m1, bind_ok]
    refine WP.spec_bind (Pₘ := fun a1 => a1 = row') (by rw [m2, WP.spec_ok]) ?_
    intro a1 ha1
    rw [ha1]
    refine WP.spec_bind (Pₘ := fun j2 => j2 = j1) (by rw [ej, WP.spec_ok]) ?_
    intro j2 hj2
    rw [hj2, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, back row', rfl, fun x hx => ?_⟩, by omega⟩
    have x8 : x < 8 := by omega
    have px : 2 ^ x < 256 := Nat.pow_lt_pow_right (n := 8) (by norm_num) x8
    rw [m3 (2 ^ x) x px x8]
    split
    · rename_i c
      have vdd : dd.val = FR s fr x := by
        rw [vd]; unfold FR pt; rw [c.2, w1]
      have b : 0 ≤ FR s fr x ∧ FR s fr x ≤ 200 := by
        unfold FR
        have h1 : fr.val.toNat < 131072 := by omega
        have h2 : pt s (2 + x) < 131072 := pt_lt s _ hp _ (by omega)
        unfold L42.mdist L42.absd; split_ifs <;> omega
      exact ⟨vdd, b⟩
    · rename_i c
      have : x ≠ i.val := fun h => c ⟨by rw [h, v4], h⟩
      exact hinv x (by omega)
  · exact ⟨by simp, s.scr.dp, rfl, fun i hi => by simp at hi⟩

theorem hk_min_spec (s : Srch) (k i m0 : Std.Usize) (dq : Array (Array Std.I32 8#usize) 8#usize)
    (t : Array (Array Std.I32 8#usize) 256#usize) (b : Std.I32) (hk : k.val ≤ 8) (hi : i.val < k.val)
    (hm : m0.val < 256) (hb : 0 ≤ b.val ∧ b.val ≤ 1048576)
    (hdq : ∀ j < k.val, 0 ≤ dqe dq j i.val ∧ dqe dq j i.val ≤ 200)
    (hent : ∀ j < k.val, m0.val.testBit j = true → 0 ≤ ent t m0.val j ∧ ent t m0.val j ≤ 1048576) :
    u2rs.search.Search.hk_len_loop2_loop0_loop0 (updT s t) k dq i m0 b 0#usize ⦃ r =>
      r.1 = updT s t ∧ 0 ≤ r.2.val ∧ r.2.val ≤ b.val ∧
      ∀ j < k.val, m0.val.testBit j = true → r.2.val ≤ ent t m0.val j + dqe dq j i.val ⦄ := by
  unfold u2rs.search.Search.hk_len_loop2_loop0_loop0
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val)
    (fun p => p.1 = updT s t ∧ p.2.2.val ≤ k.val ∧ 0 ≤ p.2.1.val ∧ p.2.1.val ≤ b.val ∧
      ∀ j < p.2.2.val, m0.val.testBit j = true → p.2.1.val ≤ ent t m0.val j + dqe dq j i.val)
  · rintro ⟨self, b1, j⟩ ⟨hself, hj, b0, bb, hinv⟩
    simp only at hself hj b0 bb hinv ⊢
    subst hself
    unfold u2rs.search.Search.hk_len_loop2_loop0_loop0.body
    by_cases hlt : j < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : j.val = k.val := by scalar_tac
      exact ⟨trivial, b0, bb, fun x hx => hinv x (by omega)⟩
    simp only [hlt, ite_true]
    have hj' : j.val < k.val := by scalar_tac
    obtain ⟨i1, e1, v1⟩ := shr1 m0 j (by omega)
    obtain ⟨j1, ej, vj⟩ := usize_succ j (by omega)
    rw [e1, bind_ok]
    try simp only [lift, bind_ok]
    have vbit : (i1 &&& 1#usize).val = (m0.val >>> j.val) &&& 1 := by
      rw [UScalar.val_and, v1]; rfl
    refine WP.spec_bind (Pₘ := fun p : Srch × Std.I32 => p.1 = updT s t ∧ 0 ≤ p.2.val ∧ p.2.val ≤ b1.val ∧
      (m0.val.testBit j.val = true → p.2.val ≤ ent t m0.val j.val + dqe dq j.val i.val)) ?_ ?_
    swap
    · rintro ⟨self2, b2⟩ ⟨hs2, h0, h1, h2⟩
      dsimp only at hs2 h0 h1 h2
      rw [hs2]
      refine WP.spec_bind (Pₘ := fun j2 => j2 = j1) (by rw [ej, WP.spec_ok]) ?_
      intro j2 hj2
      rw [hj2, WP.spec_ok]
      dsimp only
      refine ⟨⟨rfl, by omega, h0, by omega, fun x hx hbit => ?_⟩, by omega⟩
      by_cases ex : x = j.val
      · rw [ex] at hbit ⊢; exact h2 hbit
      · have := hinv x (by omega) hbit; omega
    by_cases hbit : (i1 &&& 1#usize) != 0#usize
    swap
    · rw [if_neg hbit, WP.spec_ok]
      have z : (i1 &&& 1#usize).val = 0 := by
        have : i1 &&& 1#usize = 0#usize := by
          by_contra c
          exact hbit (bne_iff_ne.2 c)
        rw [this]; rfl
      rw [vbit, bit_of_shr] at z
      exact ⟨by first | trivial | rfl, b0, le_refl _, fun h => by rw [z] at h; cases h⟩
    rw [if_pos hbit]
    have nz : (i1 &&& 1#usize).val ≠ 0 := by
      intro c
      exact (bne_iff_ne.1 hbit) (UScalar.eq_of_val_eq (by rw [c]; rfl))
    have tb : m0.val.testBit j.val = true := by
      rw [vbit, Ne, bit_of_shr] at nz
      simpa using nz
    have e0 : (updT s t).scr.dp = t := rfl
    have en := hent j.val hj' tb
    have dq' := hdq j.val hj'
    have lt : t.val.length = 256 := t.property
    obtain ⟨v, ev, vv⟩ := wp_spec_to_exists
      (IScalar.add_spec (x := (t.val[m0.val]!).val[j.val]!) (y := (dq.val[j.val]!).val[i.val]!)
        (by unfold ent at en; unfold dqe at dq'; scalar_tac) (by unfold ent at en; unfold dqe at dq'; scalar_tac))
    have vv' : v.val = ent t m0.val j.val + dqe dq j.val i.val := vv
    rw [e0, idx256 t m0 hm, bind_ok, idx8 _ j (by omega), bind_ok, idx8 dq j (by omega), bind_ok,
      idx8 _ i (by omega), bind_ok, ev, bind_ok]
    by_cases hv : v < b1
    · have hv' : v.val < b1.val := by scalar_tac
      simp only [hv, ite_true, bind_ok, WP.spec_ok]
      exact ⟨by first | trivial | rfl, by omega, by omega, fun _ => by omega⟩
    · have hv' : b1.val ≤ v.val := by scalar_tac
      simp only [hv, ite_false, bind_ok, WP.spec_ok]
      exact ⟨by first | trivial | rfl, b0, le_refl _, fun _ => by omega⟩
  · exact ⟨rfl, by simp, hb.1, le_refl _, fun j hj => by simp at hj⟩

/-- what the pass over `i` does to the row `m` -/
def RowDone (s : Srch) (dq : Array (Array Std.I32 8#usize) 8#usize)
    (t0 t : Array (Array Std.I32 8#usize) 256#usize) (k m a : ℕ) : Prop :=
  (∀ M j, M < 256 → j < 8 → M ≠ m → ent t M j = ent t0 M j) ∧
  ∀ i < a, m.testBit i = true → 0 ≤ ent t m i ∧ ent t m i ≤ 1048576 ∧
    ∀ j < k, (m ^^^ 2 ^ i).testBit j = true → ent t m i ≤ ent t0 (m ^^^ 2 ^ i) j + dqe dq j i

theorem hk_row_spec (s : Srch) (k m : Std.Usize) (dq : Array (Array Std.I32 8#usize) 8#usize)
    (t0 : Array (Array Std.I32 8#usize) 256#usize) (hk : k.val ≤ 8) (hm : m.val < 256)
    (hdq : ∀ i < k.val, ∀ j < k.val, 0 ≤ dqe dq j i ∧ dqe dq j i ≤ 200)
    (hent : ∀ M j, M < m.val → j < k.val → M.testBit j = true → 0 ≤ ent t0 M j ∧ ent t0 M j ≤ 1048576) :
    u2rs.search.Search.hk_len_loop2_loop0 (updT s t0) k dq m 0#usize ⦃ r => ∃ t, r = updT s t ∧
      RowDone s dq t0 t k.val m.val k.val ⦄ := by
  unfold u2rs.search.Search.hk_len_loop2_loop0
  apply loop.spec_decr_nat (fun p => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ ∃ t, p.1 = updT s t ∧ RowDone s dq t0 t k.val m.val p.2.val)
  · rintro ⟨self, i⟩ ⟨hi, t, hself, hrow⟩
    simp only at hi hself hrow ⊢
    subst hself
    unfold u2rs.search.Search.hk_len_loop2_loop0.body
    by_cases hlt : i < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : i.val = k.val := by scalar_tac
      exact ⟨t, rfl, by rw [← ev]; rw [ev]; rw [ev] at hrow; exact hrow⟩
    simp only [hlt, ite_true]
    have hi' : i.val < k.val := by scalar_tac
    obtain ⟨i1, e1, v1⟩ := shr1 m i (by omega)
    obtain ⟨j1, ej, vj⟩ := usize_succ i (by omega)
    rw [e1, bind_ok]
    try simp only [lift, bind_ok]
    have vbit : (i1 &&& 1#usize).val = (m.val >>> i.val) &&& 1 := by
      rw [UScalar.val_and, v1]; rfl
    by_cases hbit : i1 &&& 1#usize = 0#usize
    · rw [if_pos hbit]
      have z : (i1 &&& 1#usize).val = 0 := by rw [hbit]; rfl
      rw [vbit, bit_of_shr] at z
      simp only [ej, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, t, rfl, hrow.1, fun x hx tb => ?_⟩, by omega⟩
      by_cases ex : x = i.val
      · rw [ex, z] at tb; cases tb
      · exact hrow.2 x (by omega) tb
    rw [if_neg hbit]
    have nz : (i1 &&& 1#usize).val ≠ 0 := fun c => hbit (UScalar.eq_of_val_eq (by rw [c]; rfl))
    have tb : m.val.testBit i.val = true := by
      rw [vbit, Ne, bit_of_shr] at nz
      simpa using nz
    obtain ⟨i3, e3, v3⟩ := shl1 i (by omega)
    have lt := xor_bit_lt tb
    have v0 : (m ^^^ i3).val = m.val ^^^ 2 ^ i.val := by rw [UScalar.val_xor, v3]
    obtain ⟨c20, e20, v20⟩ := shl20
    rw [e3, bind_ok]
    try simp only [lift, bind_ok]
    rw [e20, bind_ok]
    have ent0 : ∀ j < k.val, (m ^^^ i3).val.testBit j = true →
        0 ≤ ent t (m ^^^ i3).val j ∧ ent t (m ^^^ i3).val j ≤ 1048576 := by
      intro j hj htb
      rw [v0] at htb ⊢
      rw [hrow.1 _ j (by omega) (by omega) (by omega)]
      exact hent _ j lt hj htb
    apply WP.spec_bind (hk_min_spec s k i (m ^^^ i3) dq t c20 hk hi' (by omega) (by omega)
      (fun j hj => hdq i.val hi' j hj) ent0)
    rintro ⟨self1, b1⟩ ⟨hs1, b0, bb, hmin⟩
    dsimp only at hs1 b0 bb hmin ⊢
    rw [hs1]
    have e0 : (updT s t).scr.dp = t := rfl
    obtain ⟨row, row', back, m1, m2, m3⟩ := write_dp t m i b1 hm (by omega)
    refine WP.spec_bind (Pₘ := fun p => p = (row, back))
      (by rw [show Array.index_mut_usize (updT s t).scr.dp m = ok (row, back) from m1, WP.spec_ok]) ?_
    rintro ⟨rw0, bk0⟩ h0
    rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2]
    refine WP.spec_bind (Pₘ := fun a1 => a1 = row') (by rw [m2, WP.spec_ok]) ?_
    intro a1 ha1
    rw [ha1]
    refine WP.spec_bind (Pₘ := fun j2 => j2 = j1) (by rw [ej, WP.spec_ok]) ?_
    intro j2 hj2
    rw [hj2, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, back row', rfl, fun M j hM hj hne => ?_, fun x hx htb => ?_⟩, by omega⟩
    · rw [m3 M j hM hj, if_neg (fun c => hne c.1)]
      exact hrow.1 M j hM hj hne
    · have x8 : x < 8 := by omega
      rw [m3 m.val x hm x8]
      split
      · rename_i c
        refine ⟨b0, by omega, fun j hj htb' => ?_⟩
        rw [c.2] at htb' ⊢
        have := hmin j hj (by rw [v0]; exact htb')
        rw [v0, hrow.1 _ j (by omega) (by omega) (by omega)] at this
        exact this
      · rename_i c
        have : x ≠ i.val := fun h => c ⟨rfl, h⟩
        exact hrow.2 x (by omega) htb
  · exact ⟨by simp, t0, rfl, fun M j _ _ _ => rfl, fun i hi => by simp at hi⟩

theorem hk_main_spec (s : Srch) (k full : Std.Usize) (dq : Array (Array Std.I32 8#usize) 8#usize)
    (f : ℕ → ℤ) (t0 : Array (Array Std.I32 8#usize) 256#usize) (hk : k.val ≤ 8)
    (hfull : full.val = 2 ^ k.val - 1) (hp : PtsOK s (2 + k.val)) (hdq : DQ s k.val dq)
    (hf : ∀ i < k.val, ent t0 (2 ^ i) i = f i ∧ 0 ≤ f i ∧ f i ≤ 200) :
    u2rs.search.Search.hk_len_loop2 (updT s t0) k full dq 1#usize ⦃ r => ∃ t, r = updT s t ∧
      DP k.val f (fun i j => dp s (2 + i) (2 + j)) t (2 ^ k.val) ⦄ := by
  have pk : 2 ^ k.val ≤ 256 := Nat.pow_le_pow_right (n := 2) (i := k.val) (j := 8) (by norm_num) hk
  have pk1 : 0 < 2 ^ k.val := by positivity
  have hdq' : ∀ i < k.val, ∀ j < k.val, 0 ≤ dqe dq j i ∧ dqe dq j i ≤ 200 := by
    intro i hi j hj
    rw [hdq j hj i hi]
    exact dp_rng s _ _ (pt_lt s _ hp _ (by omega)) (pt_lt s _ hp _ (by omega))
  have pow8 : ∀ i < k.val, 2 ^ i < 256 := fun i hi =>
    Nat.pow_lt_pow_right (n := 8) (by norm_num) (by omega)
  -- the paths of one point
  have one : ∀ (t : Array (Array Std.I32 8#usize) 256#usize), (∀ i < k.val, ent t (2 ^ i) i = f i) →
      ∀ a < k.val, ent t (msk [a]) (lst [a]) ≤ cost f (fun i j => dp s (2 + i) (2 + j)) [a] := by
    intro t h a ha
    have e1 : lst [a] = a := rfl
    have e2 : cost f (fun i j => dp s (2 + i) (2 + j)) [a] = f a := by simp [cost, chain]
    rw [msk_single, e1, e2, h a ha]
  have len : ∀ l : List ℕ, l ≠ [] → l.Nodup → (∃ a, l = [a]) ∨ msk l &&& (msk l - 1) ≠ 0 := by
    intro l h1 h2
    match l, h1, h2 with
    | [a], _, _ => exact Or.inl ⟨a, rfl⟩
    | a :: b :: r, _, h =>
      right
      refine msk_two (a := a) (b := b) (by simp) (by simp) ?_
      intro e
      rw [e] at h
      simp at h
  have init : DP k.val f (fun i j => dp s (2 + i) (2 + j)) t0 1 := by
    refine ⟨fun i hi => (hf i hi).1, fun l hl h => ?_, fun M i hi htb h => ?_⟩
    · have : msk l = 0 := by omega
      obtain ⟨a, ha⟩ := List.exists_mem_of_ne_nil l hl.1
      exact absurd this (msk_pos ha)
    · rcases h with h | h
      · have : M = 0 := by omega
        rw [this] at htb
        simp at htb
      · rw [h, (hf i hi).1]
        exact ⟨(hf i hi).2.1, le_trans (hf i hi).2.2 (by omega)⟩
  unfold u2rs.search.Search.hk_len_loop2
  apply loop.spec_decr_nat (fun p => 257 - p.2.val)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ 2 ^ k.val ∧ ∃ t, p.1 = updT s t ∧
      DP k.val f (fun i j => dp s (2 + i) (2 + j)) t p.2.val)
  · rintro ⟨self, m⟩ ⟨m1, m2, t, hself, inv⟩
    simp only at m1 m2 hself inv ⊢
    subst hself
    unfold u2rs.search.Search.hk_len_loop2.body
    by_cases hle : m ≤ full
    swap
    · simp only [hle, ite_false, WP.spec_ok]
      have : full.val < m.val := by scalar_tac
      have ev : m.val = 2 ^ k.val := by omega
      exact ⟨t, rfl, ev ▸ inv⟩
    simp only [hle, ite_true]
    have hle' : m.val ≤ full.val := by scalar_tac
    have mlt : m.val < 256 := by omega
    have h1u : (1#usize).val = 1 := by simp
    obtain ⟨i, ei, vi⟩ : ∃ i : Std.Usize, m - 1#usize = ok i ∧ i.val = m.val - 1 := by
      obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.Usize.sub_spec (x := m) (y := 1#usize) (by scalar_tac))
      exact ⟨r, hr, by scalar_tac⟩
    obtain ⟨j1, ej, vj⟩ := usize_succ m (by omega)
    rw [ei, bind_ok]
    try simp only [lift, bind_ok]
    have vand : (m &&& i).val = m.val &&& (m.val - 1) := by rw [UScalar.val_and, vi]
    by_cases hpow : m &&& i = 0#usize
    · rw [if_pos hpow]
      simp only [ej, bind_ok, WP.spec_ok]
      have z : m.val &&& (m.val - 1) = 0 := by rw [← vand, hpow]; rfl
      refine ⟨⟨by omega, by omega, t, rfl, inv.single, fun l hl h => ?_, fun M x hx htb h => ?_⟩, by omega⟩
      · rcases Nat.lt_or_ge (msk l) m.val with c | c
        · exact inv.le l hl c
        have e : msk l = m.val := by omega
        rcases len l hl.1 hl.2.1 with ⟨a, ha⟩ | c2
        · rw [ha]; exact one t inv.single a (hl.2.2 a (by rw [ha]; simp))
        · rw [e] at c2; exact absurd z c2
      · rcases h with h | h
        swap
        · exact inv.rng M x hx htb (Or.inr h)
        rcases Nat.lt_or_ge M m.val with c | c
        · exact inv.rng M x hx htb (Or.inl c)
        have e : M = m.val := by omega
        obtain ⟨n, hn⟩ := (Nat.and_sub_one_eq_zero_iff_isPowerOfTwo (by omega)).1 z
        have : n = x := by
          rw [e, hn, Nat.testBit_two_pow] at htb
          simpa using htb
        exact inv.rng M x hx htb (Or.inr (by rw [e, hn, this]))
    · rw [if_neg hpow]
      have nz : m.val &&& (m.val - 1) ≠ 0 := by
        rw [← vand]
        exact fun c => hpow (UScalar.eq_of_val_eq (by rw [c]; rfl))
      have npow : ∀ x, 2 ^ x ≠ m.val := fun x c => nz (by rw [← c]; exact pow_and x)
      apply WP.spec_bind (hk_row_spec s k m dq t hk mlt hdq'
        (fun M j hM hj htb => inv.rng M j hj htb (Or.inl hM)))
      rintro self1 ⟨t', hs1, hrow⟩
      simp only [ej, bind_ok, WP.spec_ok]
      refine ⟨⟨by omega, by omega, t', hs1, fun x hx => ?_, fun l hl h => ?_, fun M x hx htb h => ?_⟩, by omega⟩
      · rw [hrow.1 _ x (pow8 x hx) (by omega) (npow x)]; exact inv.single x hx
      · have lk : lst l < k.val := by
          have : lst l ∈ l := by
            unfold lst
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast hl.1]
            exact List.getLast_mem hl.1
          exact hl.2.2 _ this
        rcases Nat.lt_or_ge (msk l) m.val with c | c
        · rw [hrow.1 _ _ (by omega) (by omega) (by omega)]; exact inv.le l hl c
        have e : msk l = m.val := by omega
        -- split off the last point
        obtain ⟨l', a, hla⟩ : ∃ l' a, l = l' ++ [a] :=
          ⟨l.dropLast, l.getLast hl.1, (List.dropLast_append_getLast hl.1).symm⟩
        have alst : lst l = a := by rw [hla]; simp [lst]
        have l'ne : l' ≠ [] := by
          intro c2
          rw [c2] at hla
          rw [hla] at e
          simp only [List.nil_append, msk_single] at e
          exact npow a e
        have nd := hl.2.1
        rw [hla, List.nodup_append] at nd
        have al' : a ∉ l' := fun c2 => nd.2.2 a c2 a (by simp) rfl
        have path' : Path k.val l' := ⟨l'ne, nd.1, fun x hx => hl.2.2 x (by rw [hla]; simp [hx])⟩
        have abit : m.val.testBit a = true := by rw [← e, msk_bit, hla]; simp
        have mx : msk l' = m.val ^^^ 2 ^ a := by
          apply Nat.eq_of_testBit_eq
          intro j
          rw [Nat.testBit_xor, Nat.testBit_two_pow, ← e, msk_bit, msk_bit, hla]
          by_cases ja : j = a
          · subst ja; simp [al']
          · simp [ja, Ne.symm ja]
        have lk' : lst l' < k.val := by
          have : lst l' ∈ l' := by
            unfold lst
            rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast l'ne]
            exact List.getLast_mem l'ne
          exact path'.2.2 _ this
        have bit' : (m.val ^^^ 2 ^ a).testBit (lst l') = true := by
          rw [← mx, msk_bit, decide_eq_true_eq]
          unfold lst
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast l'ne]
          exact List.getLast_mem l'ne
        have ak : a < k.val := alst ▸ lk
        have := (hrow.2 a ak abit).2.2 (lst l') lk' bit'
        rw [hdq (lst l') lk' a ak, ← mx] at this
        have old := inv.le l' path' (by rw [mx]; exact xor_bit_lt abit)
        have cs : cost f (fun i j => dp s (2 + i) (2 + j)) l =
            cost f (fun i j => dp s (2 + i) (2 + j)) l' + dp s (2 + lst l') (2 + a) := by
          rw [hla, cost_snoc _ _ _ l'ne]
        rw [e, alst]
        omega
      · have keep : M ≠ m.val → M < 256 → ent t' M x = ent t M x := fun hne hM =>
          hrow.1 M x hM (by omega) hne
        rcases h with h | h
        swap
        · rw [keep (by rw [h]; exact npow x) (by rw [h]; exact pow8 x hx)]
          exact inv.rng M x hx htb (Or.inr h)
        rcases Nat.lt_or_ge M m.val with c | c
        · rw [keep (by omega) (by omega)]; exact inv.rng M x hx htb (Or.inl c)
        have e : M = m.val := by omega
        rw [e] at htb ⊢
        have := hrow.2 x hx htb
        exact ⟨this.1, this.2.1⟩
  · have h1u : (1#usize).val = 1 := by simp
    exact ⟨by simp, by rw [h1u]; exact pk1, t0, rfl, by rw [h1u]; exact init⟩

/-- **`hk_len` is at most the length of every path from `fr` through all the `k` points to the tail.** -/
theorem hk_len_spec (s : Srch) (fr : Std.I32) (hfr : 0 ≤ fr.val ∧ fr.val < 131072)
    (htl : 0 ≤ s.tl.val ∧ s.tl.val < 131072) (k : Std.Usize) (hk1 : 1 ≤ k.val) (hk : k.val ≤ 8)
    (hp : PtsOK s (2 + k.val)) :
    u2rs.search.Search.hk_len s fr k ⦃ r => (∃ t, r.2 = updT s t) ∧
      ∀ l : List ℕ, l.Nodup → (∀ a, a ∈ l ↔ a < k.val) →
        r.1.val ≤ cost (FR s fr) (fun i j => dp s (2 + i) (2 + j)) l +
          (L42.mdist (pt s (2 + lst l)) s.tl.val.toNat : ℤ) ⦄ := by
  have pk : 2 ^ k.val ≤ 256 := Nat.pow_le_pow_right (n := 2) (i := k.val) (j := 8) (by norm_num) hk
  have pk1 : 0 < 2 ^ k.val := by positivity
  unfold u2rs.search.Search.hk_len
  obtain ⟨i, ei, vi⟩ := shl1 k hk
  have h1u : (1#usize).val = 1 := by simp
  obtain ⟨full, ef, vf⟩ : ∃ r : Std.Usize, i - 1#usize = ok r ∧ r.val = 2 ^ k.val - 1 := by
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.Usize.sub_spec (x := i) (y := 1#usize) (by scalar_tac))
    exact ⟨r, hr, by scalar_tac⟩
  rw [ei, bind_ok, ef, bind_ok]
  dsimp only
  apply WP.spec_bind (hk_dq_spec s k hk hp _)
  rintro ⟨s1, dq⟩ ⟨hs1, hdq⟩
  dsimp only at hs1 hdq ⊢
  rw [hs1]
  apply WP.spec_bind (hk_init_spec s fr hfr k hk hp)
  rintro s2 ⟨t0, hs2, hinit⟩
  rw [hs2]
  apply WP.spec_bind (hk_main_spec s k full dq (FR s fr) t0 hk vf hp hdq hinit)
  rintro s3 ⟨t, hs3, inv⟩
  rw [hs3]
  obtain ⟨c20, e20, v20⟩ := shl20
  rw [e20, bind_ok]
  unfold u2rs.search.Search.hk_len_loop3
  have gb : ∀ i < k.val, (L42.mdist (pt s (2 + i)) s.tl.val.toNat : ℤ) ≤ 200 := by
    intro i hi
    have h2 : pt s (2 + i) < 131072 := pt_lt s _ hp _ (by omega)
    have h1 : s.tl.val.toNat < 131072 := by omega
    unfold L42.mdist L42.absd; split_ifs <;> omega
  have full8 : full.val < 256 := by omega
  have fbit : ∀ i < k.val, full.val.testBit i = true := by
    intro i hi
    rw [vf, Nat.testBit_two_pow_sub_one]; simpa using hi
  have ent_full : ∀ i < k.val, 0 ≤ ent t full.val i ∧ ent t full.val i ≤ 1048576 := fun i hi =>
    inv.rng full.val i hi (fbit i hi) (Or.inl (by omega))
  apply loop.spec_decr_nat (fun p => k.val - p.2.val)
    (fun p => p.2.val ≤ k.val ∧ 0 ≤ p.1.val ∧ p.1.val ≤ 1048576 ∧
      ∀ i < p.2.val, p.1.val ≤ ent t full.val i + (L42.mdist (pt s (2 + i)) s.tl.val.toNat : ℤ))
  · rintro ⟨best, a⟩ ⟨ha, b0, b1, hinv⟩
    simp only at ha b0 b1 hinv ⊢
    unfold u2rs.search.Search.hk_len_loop3.body
    by_cases hlt : a < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : a.val = k.val := by scalar_tac
      refine ⟨⟨t, rfl⟩, fun l nd mem => ?_⟩
      have lne : l ≠ [] := by
        intro c
        have := (mem 0).2 (by omega)
        rw [c] at this
        cases this
      have lk : lst l < k.val := by
        have : lst l ∈ l := by
          unfold lst
          rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast lne]
          exact List.getLast_mem lne
        exact (mem _).1 this
      have ml : msk l = full.val := by
        apply Nat.eq_of_testBit_eq
        intro j
        rw [msk_bit, vf, Nat.testBit_two_pow_sub_one]
        exact decide_eq_decide.2 (mem j)
      have := inv.le l ⟨lne, nd, fun x hx => (mem x).1 hx⟩ (by omega)
      rw [ml] at this
      have := hinv (lst l) (by omega)
      omega
    simp only [hlt, ite_true]
    have ha' : a.val < k.val := by scalar_tac
    have e0 : (updT s t).scr.dp = t := rfl
    have e1 : (updT s t).scr.pts = s.scr.pts := rfl
    have e2 : (updT s t).tl = s.tl := rfl
    have h2u : (2#usize).val = 2 := by simp
    obtain ⟨i2, e3, v3⟩ := wp_spec_to_exists (addU 2#usize a (by omega))
    have w3 : i2.val = 2 + a.val := by omega
    have hpt := hp i2.val (by omega)
    obtain ⟨dd, ed, vd⟩ := wp_spec_to_exists (Geometry.mdist_spec (s.scr.pts.val[i2.val]!) s.tl hpt htl)
    have vd' : dd.val = (L42.mdist (pt s (2 + a.val)) s.tl.val.toNat : ℤ) := by
      rw [vd]; unfold pt; rw [w3]
    have en := ent_full a.val ha'
    have g := gb a.val ha'
    obtain ⟨v, ev, vv⟩ := wp_spec_to_exists
      (IScalar.add_spec (x := (t.val[full.val]!).val[a.val]!) (y := dd)
        (by unfold ent at en; scalar_tac) (by unfold ent at en; scalar_tac))
    have vv' : v.val = ent t full.val a.val + dd.val := vv
    obtain ⟨j1, ej, vj⟩ := usize_succ a (by omega)
    rw [e0, idx256 t full full8, bind_ok, idx8 _ a (by omega), bind_ok, e3, bind_ok, e1,
      idx226 s.scr.pts i2 (by omega), bind_ok, e2, ed, bind_ok, ev, bind_ok]
    have dd0 : 0 ≤ dd.val := by rw [vd']; omega
    refine WP.spec_bind (Pₘ := fun b2 : Std.I32 => 0 ≤ b2.val ∧ b2.val ≤ best.val ∧
      b2.val ≤ ent t full.val a.val + (L42.mdist (pt s (2 + a.val)) s.tl.val.toNat : ℤ)) ?_ ?_
    · by_cases hv : v < best
      · have hv' : v.val < best.val := by scalar_tac
        rw [if_pos hv, WP.spec_ok]
        exact ⟨by omega, by omega, by omega⟩
      · have hv' : best.val ≤ v.val := by scalar_tac
        rw [if_neg hv, WP.spec_ok]
        exact ⟨b0, le_refl _, by omega⟩
    intro b2 ⟨h0, h1, h2⟩
    rw [ej, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, h0, by omega, fun x hx => ?_⟩, by omega⟩
    by_cases ex : x = a.val
    · rw [ex]; exact h2
    · have := hinv x (by omega); omega
  · exact ⟨by simp, by simp [v20], by simp [v20], fun i hi => by simp at hi⟩

end U2rs.Travel
