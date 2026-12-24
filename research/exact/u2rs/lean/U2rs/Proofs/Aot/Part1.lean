import U2rs.Proofs.Rel
import U2rs.Proofs.Masks

/-! Part 1 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

/-! ## 1. `trav` is monotone -/

/-- Enlarging the interval `[l, h]` (lowering `l`, raising `h`) does not decrease the travel. -/
theorem trav_mono (ca cb l h l' h' : Int) (hl : l' ≤ l) (hh : h ≤ h') :
    L42.trav ca cb l h ≤ L42.trav ca cb l' h' := by
  unfold L42.trav; omega

/-- `evenUp` (the least even integer `>= n`) is monotone. -/
theorem evenUp_mono {n m : Int} (h : n ≤ m) : L42.evenUp n ≤ L42.evenUp m := by
  unfold L42.evenUp; omega

/-! ## 2. `sglRange`: the one-site widening -/

theorem sgl_nil (co : Nat → Int) (rest : List L42.Ob) (lo hi : Int) :
    L42.sglRange co ([] :: rest) lo hi = L42.sglRange co rest lo hi := rfl

theorem sgl_single (co : Nat → Int) (s : Nat) (rest : List L42.Ob) (lo hi : Int) :
    L42.sglRange co ([s] :: rest) lo hi = L42.sglRange co rest (min lo (co s)) (max hi (co s)) := rfl

theorem sgl_long (co : Nat → Int) (a b : Nat) (t : List Nat) (rest : List L42.Ob) (lo hi : Int) :
    L42.sglRange co ((a :: b :: t) :: rest) lo hi = L42.sglRange co rest lo hi := rfl

/-- The widened range contains the start range, and contains the coordinate of every one-site obligation. -/
theorem sglRange_cover (co : Nat → Int) (pl : List L42.Ob) : ∀ (lo hi : Int),
    (L42.sglRange co pl lo hi).1 ≤ lo ∧ hi ≤ (L42.sglRange co pl lo hi).2 ∧
    ∀ s, [s] ∈ pl → (L42.sglRange co pl lo hi).1 ≤ co s ∧ co s ≤ (L42.sglRange co pl lo hi).2 := by
  induction pl with
  | nil => intro lo hi; simp [L42.sglRange]
  | cons ob rest ih =>
    intro lo hi
    rcases ob with _ | ⟨s, _ | ⟨t, u⟩⟩
    · rw [sgl_nil]
      obtain ⟨h1, h2, h3⟩ := ih lo hi
      refine ⟨h1, h2, fun x hx => h3 x ?_⟩
      rcases List.mem_cons.mp hx with h | h
      · simp at h
      · exact h
    · rw [sgl_single]
      obtain ⟨h1, h2, h3⟩ := ih (min lo (co s)) (max hi (co s))
      have key : (L42.sglRange co rest (min lo (co s)) (max hi (co s))).1 ≤ co s ∧
          co s ≤ (L42.sglRange co rest (min lo (co s)) (max hi (co s))).2 :=
        ⟨le_trans h1 (min_le_right _ _), le_trans (le_max_right _ _) h2⟩
      refine ⟨le_trans h1 (min_le_left _ _), le_trans (le_max_left _ _) h2, fun x hx => ?_⟩
      rcases List.mem_cons.mp hx with h | h
      · have hxs : x = s := by simpa using h
        subst hxs
        exact key
      · exact h3 x h
    · rw [sgl_long]
      obtain ⟨h1, h2, h3⟩ := ih lo hi
      refine ⟨h1, h2, fun x hx => h3 x ?_⟩
      rcases List.mem_cons.mp hx with h | h
      · simp at h
      · exact h

/-! ## 3. `minTrav` and `multiNeed` -/

theorem minTrav_le_term (co : Nat → Int) (ca cb lo hi : Int) (s : Nat) :
    ∀ (C : List Nat), s ∈ C →
    L42.minTrav co ca cb lo hi C ≤ L42.trav ca cb (min lo (co s)) (max hi (co s)) := by
  intro C
  induction C with
  | nil => intro h; simp at h
  | cons t C ih =>
    intro hs
    simp only [L42.minTrav]
    rcases List.mem_cons.mp hs with h | h
    · subst h; exact min_le_left _ _
    · exact le_trans (min_le_right _ _) (ih h)

/-- A lower bound on every term gives a lower bound on `minTrav`, provided the empty value `1000000` is also
above the bound. -/
theorem le_minTrav (co : Nat → Int) (ca cb lo hi x : Int) (hbig : x ≤ 1000000) :
    ∀ (C : List Nat), (∀ s ∈ C, x ≤ L42.trav ca cb (min lo (co s)) (max hi (co s))) →
    x ≤ L42.minTrav co ca cb lo hi C := by
  intro C
  induction C with
  | nil => intro _; simp only [L42.minTrav]; exact hbig
  | cons t C ih =>
    intro h
    simp only [L42.minTrav]
    exact le_min (h t (by simp)) (ih (fun s hs => h s (List.mem_cons_of_mem _ hs)))

theorem base_le_multiNeed (co : Nat → Int) (ca cb lo hi : Int) :
    ∀ (pl : List L42.Ob), L42.trav ca cb lo hi ≤ L42.multiNeed co ca cb lo hi pl := by
  intro pl
  induction pl with
  | nil => simp [L42.multiNeed]
  | cons ob rest ih =>
    simp only [L42.multiNeed]
    split_ifs
    · exact ih
    · exact le_trans ih (le_max_right _ _)

theorem minTrav_le_multiNeed (co : Nat → Int) (ca cb lo hi : Int) (ob : L42.Ob) :
    ∀ (pl : List L42.Ob), ob ∈ pl → 2 ≤ ob.length →
    L42.minTrav co ca cb lo hi ob ≤ L42.multiNeed co ca cb lo hi pl := by
  intro pl
  induction pl with
  | nil => intro h; simp at h
  | cons ob' rest ih =>
    intro hm hlen
    simp only [L42.multiNeed]
    split_ifs with hs
    · rcases List.mem_cons.mp hm with h | h
      · subst h; omega
      · exact ih h hlen
    · rcases List.mem_cons.mp hm with h | h
      · subst h; exact le_max_left _ _
      · exact le_trans (ih h hlen) (le_max_right _ _)

/-! ## 4. The one-axis inequality -/

/-- the lower end of the Rust box on one axis: the start, the end and the one-site coordinates `rs` -/
def rLo (ca cb : Int) (rs : List Int) : Int := rs.foldr min (min ca cb)

/-- the upper end of the Rust box on one axis -/
def rHi (ca cb : Int) (rs : List Int) : Int := rs.foldr max (max ca cb)

theorem rLo_ge (lo : Int) (rs : List Int) (c : Int) (hc : lo ≤ c) (hrs : ∀ v ∈ rs, lo ≤ v) :
    lo ≤ rs.foldr min c := by
  induction rs with
  | nil => simpa using hc
  | cons v t ih =>
    simp only [List.foldr_cons]
    exact le_min (hrs v (by simp)) (ih (fun w hw => hrs w (List.mem_cons_of_mem _ hw)))

theorem rHi_le (hi : Int) (rs : List Int) (c : Int) (hc : c ≤ hi) (hrs : ∀ v ∈ rs, v ≤ hi) :
    rs.foldr max c ≤ hi := by
  induction rs with
  | nil => simpa using hc
  | cons v t ih =>
    simp only [List.foldr_cons]
    exact max_le (hrs v (by simp)) (ih (fun w hw => hrs w (List.mem_cons_of_mem _ hw)))

/-- Raising a running maximum by the values of a list `rm` (each bounded by `M`) stays below `M`. -/
theorem foldl_max_le (rm : List (Int × List Int)) (M0 M : Int) (h0 : M0 ≤ M)
    (hm : ∀ p ∈ rm, p.1 ≤ M) : rm.foldl (fun acc p => max acc p.1) M0 ≤ M := by
  induction rm generalizing M0 with
  | nil => simpa using h0
  | cons p t ih =>
    simp only [List.foldl_cons]
    exact ih (max M0 p.1) (max_le h0 (hm p (by simp)))
      (fun q hq => hm q (List.mem_cons_of_mem _ hq))

/-- The one-axis inequality. The Rust need of an axis is the travel `trav` over the Rust box `[rLo, rHi]`,
raised by each Rust multi-site obligation `p` (its bound `p.1`, its coordinates `p.2`).

* `hrs`: every one-site Rust coordinate `v` is the coordinate of a one-site L42 obligation `[s]`.
* `hrm`: every multi-site Rust obligation `p` has a non-empty L42 obligation `C` of pending sites, all of them
  Rust sites (`co s ∈ p.2`). (`C` may be a one-site L42 obligation.)
* `hbig`: the bounds of the Rust obligations are below the `minTrav` sentinel `1000000`.
* `hx`: the Rust bound `p.1` is below the travel of the Rust box widened by each of its coordinates. This is
  what `multi_need` proves (see the bridge lemma in part 2). -/
theorem axis_bound (co : Nat → Int) (ca cb : Int) (pl : List L42.Ob) (rs : List Int)
    (rm : List (Int × List Int))
    (hrs : ∀ v ∈ rs, ∃ s, [s] ∈ pl ∧ co s = v)
    (hrm : ∀ p ∈ rm, ∃ C ∈ pl, C ≠ [] ∧ ∀ s ∈ C, co s ∈ p.2)
    (hbig : ∀ p ∈ rm, p.1 ≤ 1000000)
    (hx : ∀ p ∈ rm, ∀ v ∈ p.2, p.1 ≤ L42.trav ca cb (min (rLo ca cb rs) v) (max (rHi ca cb rs) v)) :
    L42.trav ca cb (rLo ca cb rs) (rHi ca cb rs) ≤
        L42.multiNeed co ca cb (L42.sglRange co pl (min ca cb) (max ca cb)).1
          (L42.sglRange co pl (min ca cb) (max ca cb)).2 pl ∧
      ∀ p ∈ rm, p.1 ≤
        L42.multiNeed co ca cb (L42.sglRange co pl (min ca cb) (max ca cb)).1
          (L42.sglRange co pl (min ca cb) (max ca cb)).2 pl := by
  set lo := (L42.sglRange co pl (min ca cb) (max ca cb)).1 with hlo
  set hi := (L42.sglRange co pl (min ca cb) (max ca cb)).2 with hhi
  have hcov := sglRange_cover co pl (min ca cb) (max ca cb)
  rw [← hlo, ← hhi] at hcov
  obtain ⟨c1, c2, c3⟩ := hcov
  have hloR : lo ≤ rLo ca cb rs := by
    unfold rLo
    apply rLo_ge lo rs (min ca cb) (le_trans c1 (le_refl _))
    intro v hv
    obtain ⟨s, hs, rfl⟩ := hrs v hv
    exact (c3 s hs).1
  have hhiR : rHi ca cb rs ≤ hi := by
    unfold rHi
    apply rHi_le hi rs (max ca cb) (le_trans (le_refl _) c2)
    intro v hv
    obtain ⟨s, hs, rfl⟩ := hrs v hv
    exact (c3 s hs).2
  have hbase : L42.trav ca cb (rLo ca cb rs) (rHi ca cb rs) ≤ L42.multiNeed co ca cb lo hi pl :=
    le_trans (trav_mono _ _ _ _ _ _ hloR hhiR) (base_le_multiNeed co ca cb lo hi pl)
  refine ⟨hbase, fun p hp => ?_⟩
  obtain ⟨C, hC, hne, hsub⟩ := hrm p hp
  -- the box of the Rust obligation is inside the L42 box, so each term is bounded below by the L42 term
  have hterm : ∀ s ∈ C, p.1 ≤ L42.trav ca cb (min lo (co s)) (max hi (co s)) := by
    intro s hs
    exact le_trans (hx p hp (co s) (hsub s hs))
      (trav_mono _ _ _ _ _ _ (min_le_min hloR le_rfl) (max_le_max hhiR le_rfl))
  by_cases hlen : C.length ≤ 1
  · obtain ⟨s, rfl⟩ : ∃ s, C = [s] := by
      rcases C with _ | ⟨s, _ | ⟨t, u⟩⟩
      · exact absurd rfl hne
      · exact ⟨s, rfl⟩
      · simp at hlen
    have hs := hterm s (by simp)
    have hcs := c3 s hC
    have e1 : min lo (co s) = lo := min_eq_left hcs.1
    have e2 : max hi (co s) = hi := max_eq_left hcs.2
    rw [e1, e2] at hs
    exact le_trans hs (base_le_multiNeed co ca cb lo hi pl)
  · have hlen2 : 2 ≤ C.length := by omega
    exact le_trans (le_minTrav co ca cb lo hi p.1 (hbig p hp) C hterm)
      (minTrav_le_multiNeed co ca cb lo hi C pl hC hlen2)

/-! ## 5. The sorted test -/

/-- the test of `L42.aotOk` on the three bounds (with `y = max L1 L2`, `x = max L0 y`): `x + y + L2 <= N` -/
def accTest (N L0 L1 L2 : Int) : Prop :=
  max L0 (max L1 L2) + max L1 L2 + L2 ≤ N

/-- the test is monotone: smaller bounds accept whenever larger bounds do. -/
theorem accTest_of_le {N L0 L1 L2 M0 M1 M2 : Int} (h0 : M0 ≤ L0) (h1 : M1 ≤ L1) (h2 : M2 ≤ L2)
    (hacc : accTest N L0 L1 L2) : accTest N M0 M1 M2 := by
  unfold accTest at *; omega

/-- `L42.aotOk` is the test `accTest` on the three even bounds `evenUp (c_q + axNeed_q)`. -/
theorem aotOk_iff (N : Nat) (c : L42.Cnt) (a b : Nat) (pl : List L42.Ob) :
    L42.aotOk N c a b pl = true ↔
      accTest (N : Int) (L42.evenUp ((c.x : Int) + L42.axNeed L42.cx a b pl))
        (L42.evenUp ((c.y : Int) + L42.axNeed L42.cy a b pl))
        (L42.evenUp ((c.z : Int) + L42.axNeed L42.cz a b pl)) := by
  simp only [L42.aotOk, accTest, decide_eq_true_eq]

/-! ## 6. The bit helpers of `cfg` (the Rust masks) -/

@[step]
theorem shl1_bv (k : Std.I32) (h0 : 0 ≤ k.val) (h63 : k.val ≤ 63) :
    u2rs.cfg.shl1 k ⦃ r => r.bv = 1#64 <<< k.val.toNat ⦄ := by
  unfold u2rs.cfg.shl1
  step as ⟨i, hi⟩
  have hiv : i.val = k.val.toNat := by
    rw [hi, IScalar.hcast_val_eq]
    norm_num [UScalarTy.numBits]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  step*
  all_goals omega

@[step]
theorem shr64_bv (m : Std.U64) (k : Std.I32) (h0 : 0 ≤ k.val) (h63 : k.val ≤ 63) :
    u2rs.cfg.shr64 m k ⦃ r => r.bv = m.bv >>> k.val.toNat ⦄ := by
  unfold u2rs.cfg.shr64
  step as ⟨i, hi⟩
  have hiv : i.val = k.val.toNat := by
    rw [hi, IScalar.hcast_val_eq]
    norm_num [UScalarTy.numBits]
    rw [Int.emod_eq_of_lt h0 (by omega)]
  step*
  all_goals omega

theorem bits_two_pow_sub_one (n j : Nat) : (2 ^ n - 1 : Nat).testBit j = decide (j < n) := by
  rw [Nat.testBit_two_pow_sub_one]

theorem win_mask_bits (lb hb : Std.I32) (h0 : 0 ≤ lb.val) (hle : lb.val ≤ hb.val) (h63 : hb.val ≤ 63) :
    u2rs.cfg.win_mask lb hb ⦃ w => ∀ j, j < 64 → w.bv.getLsbD j = decide (j ≤ (hb.val - lb.val).toNat) ⦄ := by
  unfold u2rs.cfg.win_mask
  step as ⟨i, hi⟩
  split
  · simp only [WP.spec_ok]
    intro j hj
    have hge : (63 : Int) ≤ i.val := by scalar_tac
    have hT : Nat.testBit 18446744073709551615 j = true := by
      have e : (18446744073709551615 : Nat) = 2 ^ 64 - 1 := by norm_num
      rw [e, Nat.testBit_two_pow_sub_one]; simp [hj]
    have hall : (U64.bv 18446744073709551615#u64).getLsbD j = true := by
      simpa [BitVec.getLsbD] using hT
    rw [hall]
    symm
    rw [decide_eq_true_eq]
    omega
  · have hi63 : i.val < 63 := by scalar_tac
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hn : i1.val.toNat < 64 := by omega
    have hpow : i2.bv.toNat = 2 ^ i1.val.toNat := by
      have h2 : 2 ^ i1.val.toNat < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hn
      have h1 : (1 : Nat) % 2 ^ 64 = 1 := by norm_num
      rw [hi2, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      simp only [Nat.shiftLeft_eq, h1, one_mul, Nat.mod_eq_of_lt h2]
    step*
    · show (1 : Nat) ≤ i2.bv.toNat
      rw [hpow]
      exact Nat.one_le_two_pow
    · have hw' : w.bv.toNat = 2 ^ i1.val.toNat - 1 := by
        rw [← hpow]
        exact w_post
      show Nat.testBit w.bv.toNat j = _
      rw [hw', bits_two_pow_sub_one]
      simp only [decide_eq_decide]
      omega

/-- a set bit `k` of `y` means `2^k <= y` -/
theorem two_pow_le_of_testBit (k : Nat) : ∀ (y : Nat), y.testBit k = true → 2 ^ k ≤ y := by
  induction k with
  | zero =>
    intro y h
    rw [Nat.testBit_zero] at h
    simp only [decide_eq_true_eq] at h
    simp; omega
  | succ k ih =>
    intro y h
    rw [Nat.testBit_succ] at h
    have := ih (y / 2) h
    rw [pow_succ]
    omega

/-- the mask `2^lb - 1` (after `i - 1`) has exactly the bits below `lb` -/
theorem ones_of_shl (i i1 : Std.U64) (lb : Nat) (hlb : lb < 64) (hi : i.bv = 1#64 <<< lb)
    (hi1 : i1.val = i.val - 1) (hi0 : 1 ≤ i.val) : ∀ k, k < 64 → i1.bv.getLsbD k = decide (k < lb) := by
  intro k hk
  have hpow : i.bv.toNat = 2 ^ lb := by
    have h2 : 2 ^ lb < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hlb
    have h1 : (1 : Nat) % 2 ^ 64 = 1 := by norm_num
    rw [hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq, h1, one_mul, Nat.mod_eq_of_lt h2]
  have hw : i1.bv.toNat = 2 ^ lb - 1 := by
    have e : i1.bv.toNat = i.bv.toNat - 1 := by
      have : i1.val = i1.bv.toNat := rfl
      have : i.val = i.bv.toNat := rfl
      omega
    rw [e, hpow]
  show Nat.testBit i1.bv.toNat k = _
  rw [hw, bits_two_pow_sub_one]

theorem one_le_of_shl (i : Std.U64) (lb : Nat) (hlb : lb < 64) (hi : i.bv = 1#64 <<< lb) : 1 ≤ i.val := by
  have h2 : 2 ^ lb < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hlb
  have h1 : (1 : Nat) % 2 ^ 64 = 1 := by norm_num
  have hpow : i.bv.toNat = 2 ^ lb := by
    rw [hi, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
    simp only [Nat.shiftLeft_eq, h1, one_mul, Nat.mod_eq_of_lt h2]
  show 1 ≤ i.bv.toNat
  rw [hpow]
  exact Nat.one_le_two_pow

/-- `leading_zeros` of a non-zero word is `63 - log2` -/
theorem lz64_spec (x : Std.U64) (h : x.bv ≠ 0) :
    u2rs.cfg.lz64 x ⦃ r => r.val = 63 - (Nat.log 2 x.bv.toNat : Int) ⦄ := by
  unfold u2rs.cfg.lz64 core.num.U64.leading_zeros
  have hnz : x.bv.toNat ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
  have hlog : Nat.log 2 x.bv.toNat < 64 := Nat.log_lt_of_lt_pow hnz (by
    have := x.bv.isLt; simpa using this)
  have hlz : BitVec.leadingZeros x.bv = 64 - Nat.log 2 x.bv.toNat - 1 := by
    unfold BitVec.leadingZeros
    rw [if_neg h]
  have hsmall : 64 - Nat.log 2 x.bv.toNat - 1 < 2 ^ 32 := by omega
  simp only [lift, bind_ok, WP.spec_ok]
  rw [UScalar.hcast_val_eq]
  have hsm : 64 - Nat.log 2 x.bv.toNat - 1 < 2 ^ 32 := by omega
  have hbv : (BitVec.ofNat 32 (64 - Nat.log 2 x.bv.toNat - 1)).toNat = 64 - Nat.log 2 x.bv.toNat - 1 := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hsm]
  have hxv : ∀ y : Std.U64, (y.val : Nat) = y.bv.toNat := fun _ => rfl
  simp only [hlz, IScalarTy.numBits, UScalar.val]
  have hn64 : Nat.log 2 x.bv.toNat < 64 := hlog
  have hl2 : Nat.log 2 (UScalar.val x) = Nat.log 2 x.bv.toNat := rfl
  simp only [Int.bmod]
  norm_num
  have hn64' : Nat.log 2 (UScalar.val x) < 64 := by rw [hl2]; exact hn64
  split_ifs <;> omega

end Aot
end U2rs
