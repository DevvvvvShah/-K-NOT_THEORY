import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
/-! # (B) The travel bound `aot_ok` of the Rust search against L42 `aotOk`

This file proves that the Rust travel need on each axis is at most the L42 `axNeed`, so that the Rust
test `x + y + z <= n` is implied by the L42 test (`aotOk`), which is the direction the refinement needs.

Part 1 (this section, no Rust): integer and list lemmas about the L42 travel functions.

* `trav ca cb l h` is the least number of steps of a walk on a line from `ca` to `cb` that visits `l` and `h`.
  It is monotone: a larger interval `[l, h]` never gives a smaller travel (`trav_mono`).
* `sglRange co pl lo hi` widens `[lo, hi]` by the one-site obligations of `pl` (`sglRange_cover`).
* `minTrav co ca cb lo hi C` is the least travel over the choice of one site `s` of `C`, the interval being
  widened by `co s` (`le_minTrav`, `minTrav_le_term`).
* `multiNeed co ca cb lo hi pl` is the travel `trav` raised (max) to `minTrav` of each obligation with two or
  more sites (`base_le_multiNeed`, `minTrav_le_multiNeed`).
* `axis_le` puts these together: a Rust-side need built from the one-site coordinates `rs` and the multi-site
  obligations `rm` (each with its coordinates `p.2` and its bound `p.1`) is at most `multiNeed`, provided each
  multi-site Rust obligation has an L42 obligation whose sites are among its sites (`hrm`), and each one-site
  Rust coordinate is the site of an L42 one-site obligation (`hrs`).
-/
open Aeneas Aeneas.Std Result

namespace U2rs.Aot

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

theorem site_below_spec (m : Std.U64) (lb none1 : Std.I32) (h0 : 0 ≤ lb.val) (h63 : lb.val ≤ 63) :
    u2rs.cfg.site_below m lb none1 ⦃ r => (r.val = none1.val ∨ (-32 ≤ r.val ∧ r.val ≤ 31)) ∧
      ∀ k : Nat, k < lb.val.toNat → m.bv.getLsbD k = true → (k : Int) - 32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.site_below
  have hsh := shl1_bv lb h0 h63
  step as ⟨i, hi⟩
  have hi0 : 1 ≤ i.val := one_le_of_shl i lb.val.toNat (by omega) hi
  step as ⟨i1, hi1⟩
  have hones := ones_of_shl i i1 lb.val.toNat (by omega) hi hi1 hi0
  step as ⟨below, hbelow⟩
  have hbb : below.bv = m.bv &&& i1.bv := by
    have := hbelow
    exact (by simpa [UScalar.val] using congrArg (fun x : Std.U64 => x.bv) (UScalar.eq_of_val_eq this))
  split
  · rename_i hb0
    have hne : below.bv ≠ 0 := by
      intro h0'
      have e : below = 0#u64 := UScalar.eq_of_val_eq (by simp [UScalar.val, h0'])
      simp [e] at hb0
    have hlt : Nat.log 2 below.bv.toNat < 64 := Nat.log_lt_of_lt_pow (fun h0' => hne (BitVec.eq_of_toNat_eq (by simpa using h0'))) (by
      have := below.bv.isLt; simpa using this)
    step with lz64_spec below hne as ⟨i2, hi2⟩
    step*
    all_goals try scalar_tac
    refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
    intro k hk hmk
    have hbit : below.bv.getLsbD k = true := by
      rw [hbb, BitVec.getLsbD_and, hmk, hones k (by omega)]
      simp [hk]
    have hbt : Nat.testBit below.bv.toNat k = true := hbit
    have hnz : below.bv.toNat ≠ 0 := fun h0' => hne (BitVec.eq_of_toNat_eq (by simpa using h0'))
    have hk2 : k ≤ Nat.log 2 below.bv.toNat :=
      Nat.le_log_of_pow_le (by norm_num) (two_pow_le_of_testBit k _ hbt)
    omega
  · rename_i hb0
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    intro k hk hmk
    exfalso
    apply hb0
    have hbit : below.bv.getLsbD k = true := by
      rw [hbb, BitVec.getLsbD_and, hmk, hones k (by omega)]
      simp [hk]
    have hne : below.bv ≠ 0 := by
      intro h0'
      rw [h0'] at hbit
      simp at hbit
    have e : below ≠ 0#u64 := by
      intro he; apply hne; rw [he]; rfl
    exact bne_iff_ne.mpr e

/-- a bit of `above_bits` comes from the bit of `m` above `hb` -/
theorem above_bits_spec (m : Std.U64) (hb : Std.I32) (h0 : 0 ≤ hb.val) (h63 : hb.val ≤ 63) :
    u2rs.cfg.above_bits m hb ⦃ a => ∀ j : Nat, m.bv.getLsbD (j + hb.val.toNat + 1) = true →
      a.bv.getLsbD j = true ⦄ := by
  unfold u2rs.cfg.above_bits
  split
  · simp only [WP.spec_ok]
    intro j hj
    exfalso
    have hlt := BitVec.lt_of_getLsbD hj
    have hge : (63 : Int) ≤ hb.val := by scalar_tac
    omega
  · step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    rename_i j hj
    have hlt := BitVec.lt_of_getLsbD hj
    have hie : (i.val).toNat = hb.val.toNat + 1 := by omega
    have hjj : m.bv.getLsbD ((hb.val.toNat + 1) + j) = true := by
      rw [show (hb.val.toNat + 1) + j = j + hb.val.toNat + 1 by omega]; exact hj
    rw [ha, BitVec.getLsbD_ushiftRight, hie, hjj]

/-- `tz64` of a non-zero word is a bit index below 64, and it is at most the index of any set bit -/
theorem tz64_spec (x : Std.U64) (h : x.bv ≠ 0) :
    u2rs.cfg.tz64 x ⦃ r => 0 ≤ r.val ∧ r.val < 64 ∧ ∀ k : Nat, x.bv.getLsbD k = true → r.val ≤ (k : Int) ⦄ := by
  unfold u2rs.cfg.tz64
  obtain ⟨n, hn, hp1, _⟩ := StdSpecs.u64_trailing_zeros_spec x
  have hxv : x.val ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
  obtain ⟨hlt, _, h3⟩ := hp1 hxv
  have key : (UScalar.hcast IScalarTy.I32 n).val = (n.val : Int) := by
    rw [UScalar.hcast_val_eq]
    have hsmall : n.val < 2 ^ 31 := by omega
    simp only [IScalarTy.numBits]
    simp only [Int.bmod]
    norm_num
    split_ifs <;> omega
  rw [hn]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hnk : n.val ≤ k := by
    by_contra hc
    have := h3 k (by omega)
    rw [hk] at this
    exact absurd this (by simp)
  omega

/-- `site_above`: the lowest set bit above `hb` is at most the coordinate of any set bit above -/
theorem site_above_spec (m : Std.U64) (hb none1 : Std.I32) (h0 : 0 ≤ hb.val) (h63 : hb.val ≤ 63) :
    u2rs.cfg.site_above m hb none1 ⦃ r => (r.val = none1.val ∨ (-32 ≤ r.val ∧ r.val ≤ 95)) ∧
      ∀ k : Nat, hb.val < k → k < 64 → m.bv.getLsbD k = true → r.val ≤ (k : Int) - 32 ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.site_above
  have hab := above_bits_spec m hb h0 h63
  step as ⟨a, ha⟩
  split
  · rename_i hnz
    have hane : a.bv ≠ 0 := by
      intro h0'
      have e : a = 0#u64 := UScalar.eq_of_val_eq (by simp [UScalar.val, h0'])
      simp [e] at hnz
    step as ⟨i, hi⟩
    step with tz64_spec a hane as ⟨t, ht0, ht1, ht⟩
    step*
    all_goals try scalar_tac
    refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
    intro k hk hk64 hmk
    have hj : a.bv.getLsbD (k - hb.val.toNat - 1) = true :=
      ha (k - hb.val.toNat - 1) (by rw [show k - hb.val.toNat - 1 + hb.val.toNat + 1 = k by omega]; exact hmk)
    have htk := ht (k - hb.val.toNat - 1) hj
    omega
  · rename_i hz
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    intro k hk hk64 hmk
    exfalso
    apply hz
    have hj : a.bv.getLsbD (k - hb.val.toNat - 1) = true :=
      ha (k - hb.val.toNat - 1) (by rw [show k - hb.val.toNat - 1 + hb.val.toNat + 1 = k by omega]; exact hmk)
    apply bne_iff_ne.mpr
    intro he
    rw [he] at hj
    simp at hj

/-- `cfg::trav` is the L42 travel `trav` (for coordinates of small size: no overflow) -/
theorem trav_spec (c0 ct l h : Std.I32) (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -100 ≤ l.val ∧ l.val ≤ 100) (hh : -100 ≤ h.val ∧ h.val ≤ 100) :
    u2rs.cfg.trav c0 ct l h ⦃ r => r.val = L42.trav c0.val ct.val l.val h.val ⦄ := by
  unfold u2rs.cfg.trav L42.trav
  step*
  all_goals omega

/-- `cfg::imin` is the minimum -/
theorem imin_spec (a b : Std.I32) : u2rs.cfg.imin a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold u2rs.cfg.imin
  split
  · rename_i h1
    simp only [WP.spec_ok]
    have : a.val < b.val := by scalar_tac
    omega
  · rename_i h1
    simp only [WP.spec_ok]
    have : b.val ≤ a.val := by scalar_tac
    omega

/-- The bridge: `multi_need` is at most the travel of the box widened by any site `v` whose bit is set in
the mask `m` (the mask holds the coordinates of all the sites of the obligation, `MaskOk`). -/
theorem multi_need_le (m : Std.U64) (c0 ct l h t0 : Std.I32)
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -32 ≤ l.val) (hlh : l.val ≤ h.val) (hh : h.val ≤ 31)
    (ht0 : t0.val = L42.trav c0.val ct.val l.val h.val)
    (v : Int) (hv1 : -32 ≤ v) (hv2 : v ≤ 31) (hbit : m.bv.getLsbD (v + 32).toNat = true) :
    u2rs.search.Search.multi_need m c0 ct l h t0 ⦃ r => r.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) ⦄ := by
  unfold u2rs.search.Search.multi_need
  step as ⟨lb, hlb⟩
  step as ⟨hb, hhb⟩
  have hlb0 : 0 ≤ lb.val := by omega
  have hlb63 : lb.val ≤ 63 := by omega
  have hhb63 : hb.val ≤ 63 := by omega
  have hwin := win_mask_bits lb hb hlb0 (by omega) hhb63
  step with shr64_bv m lb hlb0 hlb63 as ⟨i, hi⟩
  step with hwin as ⟨i1, hi1⟩
  step as ⟨inside, hin⟩
  split
  · rename_i hne
    simp only [WP.spec_ok]
    rw [ht0]
    exact trav_mono _ _ _ _ _ _ (by omega) (by omega)
  · rename_i hz
    have hout : v < l.val ∨ h.val < v := by
      by_contra hc
      push_neg at hc
      apply hz
      apply bne_iff_ne.mpr
      intro he
      have hj : (v + 32 - lb.val).toNat < 64 := by omega
      have e1 : lb.val.toNat + (v + 32 - lb.val).toNat = (v + 32).toNat := by omega
      have hinb : inside.bv = i.bv &&& i1.bv := by
        exact (by simpa [UScalar.val] using congrArg (fun x : Std.U64 => x.bv) (UScalar.eq_of_val_eq hin))
      have hbitj : inside.bv.getLsbD (v + 32 - lb.val).toNat = true := by
        rw [hinb, BitVec.getLsbD_and, hi, BitVec.getLsbD_ushiftRight, e1, hbit, hi1 _ hj]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨trivial, ?_⟩
        have hc1 : l.val ≤ v := hc.1
        have hc2 : v ≤ h.val := hc.2
        omega
      have h0' : inside.bv = 0 := by rw [he]; rfl
      rw [h0'] at hbitj
      simp at hbitj
    have hsbS := site_below_spec m lb 100000#i32 hlb0 hlb63
    have hsaS := site_above_spec m hb 100000#i32 (by omega) hhb63
    step with hsbS as ⟨sb, hsb1, hsb2⟩
    step with hsaS as ⟨sa, hsa1, hsa2⟩
    step as ⟨bst, hbst⟩
    all_goals try scalar_tac
    rcases hout with hlt | hgt
    · have hk := hsb2 (v + 32).toNat (by omega) hbit
      split
      · rename_i hsbt
        have sbN : sb.val ≠ 100000 := by
          intro h1; apply (bne_iff_ne.mp hsbt); apply IScalar.eq_of_val_eq; simpa using h1
        step with trav_spec c0 ct sb h hc0 hct (by rcases hsb1 with h1 | h1 <;> omega) (by omega) as ⟨t2, ht2⟩
        step with imin_spec bst t2 as ⟨bst1, hbst1⟩
        have key : L42.trav c0.val ct.val sb.val h.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) :=
          trav_mono _ _ _ _ _ _ (by omega) (by omega)
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst1 t3 as ⟨r, hr⟩
          omega
        · simp only [WP.spec_ok]
          omega
      · rename_i hsbf
        exfalso
        have hs : sb.val = 100000 := by simpa using hsbf
        omega
    · have hk := hsa2 (v + 32).toNat (by omega) (by omega) hbit
      have hkv : sa.val ≤ v := by omega
      have tgt : L42.trav c0.val ct.val (min l.val v) (max h.val v) = L42.trav c0.val ct.val (min l.val v) (max h.val v) := rfl
      have keyA : ∀ x : Int, x ≤ v → x ≤ 31 → L42.trav c0.val ct.val l.val x ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) := by
        intro x hx1 hx2
        exact trav_mono _ _ _ _ _ _ (by omega) (by omega)
      split
      · rename_i hsbt
        have sbN : sb.val ≠ 100000 := by
          intro h1; apply (bne_iff_ne.mp hsbt); apply IScalar.eq_of_val_eq; simpa using h1
        step with trav_spec c0 ct sb h hc0 hct (by rcases hsb1 with h1 | h1 <;> omega) (by omega) as ⟨t2, ht2⟩
        step with imin_spec bst t2 as ⟨bst1, hbst1⟩
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst1 t3 as ⟨r, hr⟩
          have := keyA sa.val hkv (by omega)
          omega
        · exfalso
          rename_i hsaf
          have hs : sa.val = 100000 := by simpa using hsaf
          omega
      · rename_i hsbf
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst t3 as ⟨r, hr⟩
          have := keyA sa.val hkv (by omega)
          omega
        · exfalso
          rename_i hsaf
          have hs : sa.val = 100000 := by simpa using hsaf
          omega

/-! ## 7. The correspondence of one-site obligations (`PendNodup`) -/

/-- every L42 obligation of the list is non-empty and has no repeated site -/
def PendNodup (pl : List L42.Ob) : Prop := ∀ ob ∈ pl, ob ≠ [] ∧ ob.Nodup

/-- a non-empty list without repeats whose sites all equal `s` is `[s]` -/
theorem nodup_all_eq_singleton (C : List Nat) (s : Nat) (hne : C ≠ []) (hnd : C.Nodup)
    (hall : ∀ x ∈ C, x = s) : C = [s] := by
  cases C with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = s := hall a (by simp)
    cases t with
    | nil => simp [ha]
    | cons b u =>
      have hb : b = s := hall b (by simp)
      have hn := (List.nodup_cons.mp hnd).1
      exact absurd (by simp [ha, hb]) hn

/-! ## 8. The loop `widen_lo` -/

/-- `widen_lo`: the axes `q >= q0` of `lo` are lowered to `c1` where `c1` is smaller -/
theorem widen_lo_spec (c1 lo : Array Std.I32 3#usize) (q0 : Std.Usize) (hq : q0.val ≤ 3) :
    u2rs.search.Search.widen_lo_loop c1 lo q0 ⦃ r => ∀ j < 3, (r.val[j]!).val =
      if q0.val ≤ j then min (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.widen_lo_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ q0.val ≤ p.2.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      if q0.val ≤ j ∧ j < p.2.val then min (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val)
  · rintro ⟨lo1, q1⟩ ⟨h3, hq0, hinv⟩
    simp only at h3 hq0 hinv ⊢
    unfold u2rs.search.Search.widen_lo_loop.body
    by_cases hlt : q1 < (3#usize)
    · simp only [hlt, ite_true]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hl3c : c1.val.length = 3 := c1.property
      have hl3l : lo1.val.length = 3 := lo1.property
      have hq1 : q1.val < 3 := by scalar_tac
      have hiv : i.val = (c1.val[q1.val]!).val := by
        rw [hi, U2rs.gb _ _ (by omega)]
      have hi1v : i1.val = (lo1.val[q1.val]!).val := by
        rw [hi1, U2rs.gb _ _ (by omega)]
      have hlq : (lo1.val[q1.val]!).val = (lo.val[q1.val]!).val := by
        rw [hinv q1.val (by omega)]; simp
      split
      · rename_i hcl
        have hcl' : i.val < i1.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨q2, hq2⟩
        have hav : ∀ j < 3, (a.val[j]!).val = if j = q1.val then i.val else (lo1.val[j]!).val := by
          intro j hj
          rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
          split <;> rfl
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hav j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          simp only [if_true]
          rw [hiv]
          split_ifs <;> omega
        · rw [if_neg hjq, hinv j hj]
          split_ifs <;> first | rfl | omega
      · rename_i hcl
        have hcl' : i1.val ≤ i.val := by scalar_tac
        step as ⟨q2, hq2⟩
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hinv j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          split_ifs <;> omega
        · split_ifs <;> first | rfl | omega
    · have hq3 : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false]
      simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj]
      simp [hq3, hj]
  · refine ⟨hq, le_refl _, fun j _ => by simp⟩

/-! ## 9. `need3_lo` and `need3_hi`: the one-site box of the obligations -/

/-- `widen_from` (for an obligation index `oi` different from the ray index): a one-site obligation widens
all three axes (`q0 = 0`), any other obligation widens nothing (`q0 = 3`). -/
theorem widen_from_spec (s : u2rs.search.Search) (cnt : Std.Usize) (oi : Std.I32) (hr : oi ≠ s.rayidx) :
    u2rs.search.Search.widen_from s cnt oi ⦃ q => (cnt.val = 1 → q.val = 0) ∧ (cnt.val ≠ 1 → q.val = 3) ⦄ := by
  unfold u2rs.search.Search.widen_from
  split
  · rename_i h1
    have hv : cnt.val = 1 := by rw [h1]; rfl
    simp only [WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => absurd hv h⟩
  · rename_i h1
    have hv : cnt.val ≠ 1 := fun h => h1 (by scalar_tac)
    split
    · rename_i htx
      simp only [WP.spec_ok]
      exact ⟨fun h => absurd h hv, fun _ => rfl⟩
    · simp only [WP.spec_ok]
      exact ⟨fun h => absurd h hv, fun _ => rfl⟩

/-- the body of the first loop of `need3_lo` (one obligation `a20` of list `li`), on the Rust state `s` -/
theorem need3_lo_body_spec (s : u2rs.search.Search) (li np a20 : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (ha : a20.val < np.val) (hnp : np.val ≤ 224)
    (hoi0 : 0 ≤ ((s.pend.val[li.val]!).val[a20.val]!).val)
    (hoi1 : ((s.pend.val[li.val]!).val[a20.val]!).val.toNat < s.obs.val.length)
    (hr : ((s.pend.val[li.val]!).val[a20.val]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo_loop.body s.c s.allowed s.occ s.cinf s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo a20 ⦃ r =>
      ∃ lo' : Array Std.I32 3#usize, ∃ a22 : Std.Usize, r = ControlFlow.cont (lo', a22) ∧ a22.val = a20.val + 1 ∧ ∀ ob, s.obs.val[((s.pend.val[li.val]!).val[a20.val]!).val.toNat]? = some ob →
        ∀ j < 3, (lo'.val[j]!).val =
          if ob.cnt.val = 1 then min (lo.val[j]!).val (ob.c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_lo_loop.body
  have ha' : a20 < np := by scalar_tac
  simp only [ha', if_true]
  step as ⟨a21, ha21⟩
  step as ⟨oi, hoi⟩
  have hoiv : oi.val = ((s.pend.val[li.val]!).val[a20.val]!).val := by
    have hrl : (s.pend.val[li.val]!).val.length = 224 := by
      have := (s.pend.val[li.val]!).property
      simpa using this
    rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a20.val (by omega)]
  step*
  all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
  have hr' : oi ≠ s.rayidx := by
    intro h; apply hr; rw [← hoiv, h]
  step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
  have hq03 : q0.val ≤ 3 := by
    rcases em (o.cnt.val = 1) with h | h
    · have := hq0a h; omega
    · have := hq0b h; omega
  step with widen_lo_spec o1.c1 lo q0 hq03 as ⟨lo1, hlo1⟩
  step as ⟨a22, ha22⟩
  refine ⟨lo1, a22, rfl, ha22, ?_⟩
  intro ob hob
  have hk : i11.val = ((s.pend.val[li.val]!).val[a20.val]!).val.toNat := by omega
  have hk12 : i12.val = i11.val := by omega
  rw [← hk] at hob
  have hb11 : i11.val < s.obs.val.length := by omega
  rw [List.getElem?_eq_getElem hb11] at hob
  have hobj := Option.some.inj hob
  have ho : o = ob := o_post.trans hobj
  have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
  subst ho
  intro j hj
  rw [hlo1 j hj, o1e]
  by_cases hc : o.cnt.val = 1
  · have h0 := hq0a hc
    rw [if_pos (by omega : q0.val ≤ j), if_pos hc]
  · have h3 := hq0b hc
    rw [if_neg (by omega : ¬ q0.val ≤ j), if_neg hc]

/-! ### The one-site values read by the loops -/

/-- the values `sg k` (for `k < a`) that are present, in order -/
def sglList (sg : Nat → Option Int) : Nat → List Int
  | 0 => []
  | a + 1 => sglList sg a ++ (sg a).toList

theorem foldr_min_shift (L : List Int) (v c : Int) :
    L.foldr min (min v c) = min v (L.foldr min c) := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.foldr_cons, ih]; omega

theorem sglList_fold_succ (sg : Nat → Option Int) (a : Nat) (c : Int) :
    (sglList sg (a + 1)).foldr min c =
      match sg a with
      | some v => min v ((sglList sg a).foldr min c)
      | none => (sglList sg a).foldr min c := by
  simp only [sglList]
  rcases h : sg a with _ | v
  · simp [List.foldr_append]
  · simp [List.foldr_append, foldr_min_shift]

theorem foldr_max_shift (L : List Int) (v c : Int) :
    L.foldr max (max v c) = max v (L.foldr max c) := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.foldr_cons, ih]; omega

theorem sglList_fold_succ_max (sg : Nat → Option Int) (a : Nat) (c : Int) :
    (sglList sg (a + 1)).foldr max c =
      match sg a with
      | some v => max v ((sglList sg a).foldr max c)
      | none => (sglList sg a).foldr max c := by
  simp only [sglList]
  rcases h : sg a with _ | v
  · simp [List.foldr_append]
  · simp [List.foldr_append, foldr_max_shift]

/-- the obligation behind entry `k` of row `li` of the pending table (none when the index is not in `obs`) -/
def entryOb (s : u2rs.search.Search) (li k : Nat) : Option u2rs.search.Ob :=
  s.obs.val[((s.pend.val[li]!).val[k]!).val.toNat]?

/-- the one-site value of entry `k` on axis `j`: its coordinate when the obligation has one site -/
def sgOf (s : u2rs.search.Search) (li j k : Nat) : Option Int :=
  match entryOb s li k with
  | some ob => if ob.cnt.val = 1 then some (ob.c1.val[j]!).val else none
  | none => none

/-- the first loop of `need3_lo` over the pending list `li`, starting from `lo`, computes the fold of `min` over the
one-site values (`widen_lo` lowers each axis to the coordinate of every one-site obligation) -/
theorem need3_lo_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo_loop s.c s.allowed s.occ s.cinf s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgOf s li.val j) np.val).foldr min (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_lo_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgOf s li.val j) p.2.val).foldr min (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_lo_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      have hr := hr a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      have hr' : oi ≠ s.rayidx := by
        intro h; apply hr; rw [← hoiv, h]
      step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
      have hq03 : q0.val ≤ 3 := by
        rcases em (o.cnt.val = 1) with h | h
        · have := hq0a h; omega
        · have := hq0b h; omega
      step with widen_lo_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgOf s li.val j a.val = if o.cnt.val = 1 then some (o.c1.val[j]!).val else none := by
        unfold sgOf; rw [hent]
      rw [sglList_fold_succ, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : o.cnt.val = 1
      · have h0 := hq0a hc
        simp only [hc, if_true, if_pos (show q0.val ≤ j by omega)]
        exact min_comm _ _
      · have h3 := hq0b hc
        simp only [hc, if_false, if_neg (show ¬ q0.val ≤ j by omega)]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩

/-! ## need3_hi (mirror of need3_lo with max) -/

theorem widen_hi_spec (c1 lo : Array Std.I32 3#usize) (q0 : Std.Usize) (hq : q0.val ≤ 3) :
    u2rs.search.Search.widen_hi_loop c1 lo q0 ⦃ r => ∀ j < 3, (r.val[j]!).val =
      if q0.val ≤ j then max (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.widen_hi_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ q0.val ≤ p.2.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      if q0.val ≤ j ∧ j < p.2.val then max (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val)
  · rintro ⟨lo1, q1⟩ ⟨h3, hq0, hinv⟩
    simp only at h3 hq0 hinv ⊢
    unfold u2rs.search.Search.widen_hi_loop.body
    by_cases hlt : q1 < (3#usize)
    · simp only [hlt, ite_true]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hl3c : c1.val.length = 3 := c1.property
      have hl3l : lo1.val.length = 3 := lo1.property
      have hq1 : q1.val < 3 := by scalar_tac
      have hiv : i.val = (c1.val[q1.val]!).val := by
        rw [hi, U2rs.gb _ _ (by omega)]
      have hi1v : i1.val = (lo1.val[q1.val]!).val := by
        rw [hi1, U2rs.gb _ _ (by omega)]
      have hlq : (lo1.val[q1.val]!).val = (lo.val[q1.val]!).val := by
        rw [hinv q1.val (by omega)]; simp
      split
      · rename_i hcl
        have hcl' : i1.val < i.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨q2, hq2⟩
        have hav : ∀ j < 3, (a.val[j]!).val = if j = q1.val then i.val else (lo1.val[j]!).val := by
          intro j hj
          rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
          split <;> rfl
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hav j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          simp only [if_true]
          rw [hiv]
          split_ifs <;> omega
        · rw [if_neg hjq, hinv j hj]
          split_ifs <;> first | rfl | omega
      · rename_i hcl
        have hcl' : i.val ≤ i1.val := by scalar_tac
        step as ⟨q2, hq2⟩
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hinv j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          split_ifs <;> omega
        · split_ifs <;> first | rfl | omega
    · have hq3 : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false]
      simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj]
      simp [hq3, hj]
  · refine ⟨hq, le_refl _, fun j _ => by simp⟩

theorem need3_hi_body_spec (s : u2rs.search.Search) (li np a20 : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (ha : a20.val < np.val) (hnp : np.val ≤ 224)
    (hoi0 : 0 ≤ ((s.pend.val[li.val]!).val[a20.val]!).val)
    (hoi1 : ((s.pend.val[li.val]!).val[a20.val]!).val.toNat < s.obs.val.length)
    (hr : ((s.pend.val[li.val]!).val[a20.val]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi_loop.body s.c s.allowed s.occ s.cinf s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo a20 ⦃ r =>
      ∃ lo' : Array Std.I32 3#usize, ∃ a22 : Std.Usize, r = ControlFlow.cont (lo', a22) ∧ a22.val = a20.val + 1 ∧ ∀ ob, s.obs.val[((s.pend.val[li.val]!).val[a20.val]!).val.toNat]? = some ob →
        ∀ j < 3, (lo'.val[j]!).val =
          if ob.cnt.val = 1 then max (lo.val[j]!).val (ob.c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_hi_loop.body
  have ha' : a20 < np := by scalar_tac
  simp only [ha', if_true]
  step as ⟨a21, ha21⟩
  step as ⟨oi, hoi⟩
  have hoiv : oi.val = ((s.pend.val[li.val]!).val[a20.val]!).val := by
    have hrl : (s.pend.val[li.val]!).val.length = 224 := by
      have := (s.pend.val[li.val]!).property
      simpa using this
    rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a20.val (by omega)]
  step*
  all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
  have hr' : oi ≠ s.rayidx := by
    intro h; apply hr; rw [← hoiv, h]
  step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
  have hq03 : q0.val ≤ 3 := by
    rcases em (o.cnt.val = 1) with h | h
    · have := hq0a h; omega
    · have := hq0b h; omega
  step with widen_hi_spec o1.c1 lo q0 hq03 as ⟨lo1, hlo1⟩
  step as ⟨a22, ha22⟩
  refine ⟨lo1, a22, rfl, ha22, ?_⟩
  intro ob hob
  have hk : i11.val = ((s.pend.val[li.val]!).val[a20.val]!).val.toNat := by omega
  have hk12 : i12.val = i11.val := by omega
  rw [← hk] at hob
  have hb11 : i11.val < s.obs.val.length := by omega
  rw [List.getElem?_eq_getElem hb11] at hob
  have hobj := Option.some.inj hob
  have ho : o = ob := o_post.trans hobj
  have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
  subst ho
  intro j hj
  rw [hlo1 j hj, o1e]
  by_cases hc : o.cnt.val = 1
  · have h0 := hq0a hc
    rw [if_pos (by omega : q0.val ≤ j), if_pos hc]
  · have h3 := hq0b hc
    rw [if_neg (by omega : ¬ q0.val ≤ j), if_neg hc]

theorem need3_hi_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi_loop s.c s.allowed s.occ s.cinf s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgOf s li.val j) np.val).foldr max (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_hi_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgOf s li.val j) p.2.val).foldr max (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_hi_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      have hr := hr a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      have hr' : oi ≠ s.rayidx := by
        intro h; apply hr; rw [← hoiv, h]
      step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
      have hq03 : q0.val ≤ 3 := by
        rcases em (o.cnt.val = 1) with h | h
        · have := hq0a h; omega
        · have := hq0b h; omega
      step with widen_hi_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgOf s li.val j a.val = if o.cnt.val = 1 then some (o.c1.val[j]!).val else none := by
        unfold sgOf; rw [hent]
      rw [sglList_fold_succ_max, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : o.cnt.val = 1
      · have h0 := hq0a hc
        simp only [hc, if_true, if_pos (show q0.val ≤ j by omega)]
        exact max_comm _ _
      · have h3 := hq0b hc
        simp only [hc, if_false, if_neg (show ¬ q0.val ≤ j by omega)]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩

end U2rs.Aot

namespace U2rs.Aot

/-! ## 10. Coordinate helpers, `axNeed` bridge, `WP.spec` helpers, `imax`/`coord`/`evenUp` -/

/-- Axis selector matching L42's coordinate functions `cx`, `cy`, `cz`. -/
def axCoord : Nat → (Nat → Int)
  | 0 => L42.cx
  | 1 => L42.cy
  | _ => L42.cz

theorem cx_bounds (p : Nat) : -32 ≤ L42.cx p ∧ L42.cx p ≤ 31 := by
  try unfold L42.cx
  omega

theorem cy_bounds (p : Nat) : -32 ≤ L42.cy p ∧ L42.cy p ≤ 31 := by
  try unfold L42.cy
  omega

theorem cz_bounds (p : Nat) (hp : p < 131072) : -32 ≤ L42.cz p ∧ L42.cz p ≤ 31 := by
  try unfold L42.cz
  omega

theorem axCoord_bounds (j p : Nat) (hp : p < 131072) : -32 ≤ axCoord j p ∧ axCoord j p ≤ 31 := by
  cases j with
  | zero => exact cx_bounds p
  | succ j =>
    cases j with
    | zero => exact cy_bounds p
    | succ _ => exact cz_bounds p hp

/-- Unfold `L42.axNeed` to the `multiNeed` over `sglRange` form used by `axis_bound`. -/
theorem axNeed_eq (co : Nat → Int) (a b : Nat) (pl : List L42.Ob) :
    L42.axNeed co a b pl =
      L42.multiNeed co (co a) (co b)
        (L42.sglRange co pl (min (co a) (co b)) (max (co a) (co b))).1
        (L42.sglRange co pl (min (co a) (co b)) (max (co a) (co b))).2 pl := by
  unfold L42.axNeed
  dsimp only

theorem trav_nonneg (ca cb l h : Int) (hla : l ≤ ca) (hah : ca ≤ h) (hlb : l ≤ cb) (hbh : cb ≤ h) :
    0 ≤ L42.trav ca cb l h := by
  unfold L42.trav
  omega

theorem trav_le_1000 (ca cb l h : Int)
    (hca : -32 ≤ ca ∧ ca ≤ 31) (hcb : -32 ≤ cb ∧ cb ≤ 31)
    (hl : -32 ≤ l ∧ l ≤ 31) (hh : -32 ≤ h ∧ h ≤ 31) :
    L42.trav ca cb l h ≤ 1000 := by
  unfold L42.trav
  omega

theorem mem_sglList_iff (sg : Nat → Option Int) (n : Nat) (v : Int) :
    v ∈ sglList sg n ↔ ∃ k < n, sg k = some v := by
  induction n with
  | zero => simp [sglList]
  | succ n ih =>
    simp only [sglList, List.mem_append]
    cases h : sg n with
    | none =>
      simp [Option.toList, ih]
      constructor
      · rintro ⟨k, hk, hsg⟩
        exact ⟨k, by omega, hsg⟩
      · rintro ⟨k, hk, hsg⟩
        by_cases hkn : k = n
        · subst hkn; rw [h] at hsg; cases hsg
        · exact ⟨k, by omega, hsg⟩
    | some w =>
      simp [Option.toList, ih]
      constructor
      · rintro (⟨k, hk, hsg⟩ | rfl)
        · exact ⟨k, by omega, hsg⟩
        · exact ⟨n, by omega, h⟩
      · rintro ⟨k, hk, hsg⟩
        by_cases hkn : k = n
        · subst hkn; rw [h] at hsg; exact Or.inr (Option.some.inj hsg).symm
        · exact Or.inl ⟨k, by omega, hsg⟩

theorem foldr_min_le_init (L : List Int) (c : Int) : L.foldr min c ≤ c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact le_trans (min_le_right _ _) ih

theorem init_le_foldr_max (L : List Int) (c : Int) : c ≤ L.foldr max c := by
  induction L with
  | nil => simp
  | cons x L ih =>
    simp only [List.foldr_cons]
    exact le_trans ih (le_max_right _ _)

theorem rLo_le_left (ca cb : Int) (rs : List Int) : rLo ca cb rs ≤ ca :=
  le_trans (foldr_min_le_init rs (min ca cb)) (min_le_left ca cb)

theorem rLo_le_right (ca cb : Int) (rs : List Int) : rLo ca cb rs ≤ cb :=
  le_trans (foldr_min_le_init rs (min ca cb)) (min_le_right ca cb)

theorem left_le_rHi (ca cb : Int) (rs : List Int) : ca ≤ rHi ca cb rs :=
  le_trans (le_max_left ca cb) (init_le_foldr_max rs (max ca cb))

theorem right_le_rHi (ca cb : Int) (rs : List Int) : cb ≤ rHi ca cb rs :=
  le_trans (le_max_right ca cb) (init_le_foldr_max rs (max ca cb))

theorem wp_spec_to_exists {α : Type} {e : Result α} {P : α → Prop} (h : WP.spec e P) :
    ∃ r, e = ok r ∧ P r := by
  cases e with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis err k => exact ((WP.spec_vis err k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

theorem wp_spec_of_ok {α : Type} {e : Result α} {r : α} {P : α → Prop}
    (he : e = ok r) (hr : P r) : WP.spec e P := by
  rw [he]
  simp only [WP.spec_ok]
  exact hr

/-- `cfg::imax` is the maximum. -/
theorem imax_spec (a b : Std.I32) : u2rs.cfg.imax a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold u2rs.cfg.imax
  split
  · simp only [WP.spec_ok]
    first
    | have h : b.val ≤ a.val := (by scalar_tac); omega
    | have h : a.val ≤ b.val := (by scalar_tac); omega
  · simp only [WP.spec_ok]
    first
    | have h : b.val ≤ a.val := (by scalar_tac); omega
    | have h : a.val ≤ b.val := (by scalar_tac); omega

/-- `cfg::coord a p` returns axis `a` of point `p` (for `a ∈ {0, 1, 2}` and `0 ≤ p < 131072`). -/
theorem coord_spec (a p : Std.I32) (ha0 : 0 ≤ a.val) (ha3 : a.val < 3)
    (hp0 : 0 ≤ p.val) (hp1 : p.val < 131072) :
    u2rs.cfg.coord a p ⦃ r => r.val = axCoord a.val.toNat p.val.toNat ⦄ := by
  have hcases : a = 0#i32 ∨ a = 1#i32 ∨ a = 2#i32 := by
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
    · exact Or.inl (IScalar.eq_of_val_eq h)
    · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
    · exact Or.inr (Or.inr (IScalar.eq_of_val_eq h))
  rcases hcases with rfl | rfl | rfl
  · unfold u2rs.cfg.coord
    simp only [↓reduceIte, show ((0#i32).val : Int).toNat = 0 by decide]
    exact WP.spec_mono (Geometry.cx_spec p hp0) (fun _ hr => hr.1)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((1#i32 : Std.I32) = 0#i32) by decide, ↓reduceIte,
      show ((1#i32).val : Int).toNat = 1 by decide]
    exact WP.spec_mono (Geometry.cy_spec p hp0) (fun _ hr => hr.1)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((2#i32 : Std.I32) = 0#i32) by decide,
      show ¬ ((2#i32 : Std.I32) = 1#i32) by decide, ↓reduceIte,
      show ((2#i32).val : Int).toNat = 2 by decide]
    exact WP.spec_mono (Geometry.cz_spec p hp0 hp1) (fun _ hr => hr.1)

theorem usize_hcast_i32_val (q : Std.Usize) (hq : q.val < 3) :
    (UScalar.hcast IScalarTy.I32 q).val = (q.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

/-- Clearing bit 0 of a non-negative `i32` (`x & !1`) rounds down to an even integer. -/
theorem i32_and_not_one_val (x : Std.I32) (hx0 : 0 ≤ x.val) :
    (x &&& ~~~ 1#i32).val = x.val - x.val % 2 := by
  have hnot : (~~~ (1#i32)).bv = BitVec.ofNat 32 (2 * (2 ^ 31 - 1)) := by decide
  have hx_lt : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have hx_cond := @BitVec.toInt_eq_toNat_cond 32 x.bv
  have hx_val : x.val = x.bv.toInt := rfl
  have hx_nat : x.bv.toNat < 2 ^ 31 ∧ x.val = (x.bv.toNat : Int) := by
    rw [hx_val, hx_cond] at hx0 ⊢
    split_ifs at hx0 ⊢ <;> omega
  set m : Nat := 2 * (x.bv.toNat / 2) with hm
  have hm_lt : m < 2 ^ 31 := by omega
  have hbv : (x &&& ~~~ 1#i32).bv = BitVec.ofNat 32 m := by
    have hand : (x &&& ~~~ 1#i32).bv = BitVec.and x.bv (~~~ (1#i32)).bv := rfl
    rw [hand, hnot]
    apply BitVec.eq_of_getLsbD_eq
    intro j hj
    change (x.bv &&& BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).getLsbD j = (BitVec.ofNat 32 m).getLsbD j
    rw [BitVec.getLsbD_and]
    have hnot_bit : (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).getLsbD j = decide (0 < j) := by
      show Nat.testBit (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).toNat j = decide (0 < j)
      have htn : (BitVec.ofNat 32 (2 * (2 ^ 31 - 1))).toNat = 2 * (2 ^ 31 - 1) := by
        rw [BitVec.toNat_ofNat]
        norm_num
      rw [htn]
      cases j with
      | zero => decide
      | succ k =>
        rw [Nat.testBit_succ]
        have hdiv : 2 * (2 ^ 31 - 1) / 2 = 2 ^ 31 - 1 := by norm_num
        rw [hdiv, Nat.testBit_two_pow_sub_one]
        simp only [decide_eq_decide]
        omega
    have hm_bit : (BitVec.ofNat 32 m).getLsbD j = (x.bv.getLsbD j && decide (0 < j)) := by
      show Nat.testBit (BitVec.ofNat 32 m).toNat j = (Nat.testBit x.bv.toNat j && decide (0 < j))
      have htn : (BitVec.ofNat 32 m).toNat = m := by
        rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
      rw [htn]
      cases j with
      | zero =>
        simp [Nat.testBit_zero]
        omega
      | succ k =>
        rw [Nat.testBit_succ, Nat.testBit_succ]
        have hdiv : m / 2 = x.bv.toNat / 2 := by omega
        rw [hdiv]
        simp
    rw [hnot_bit, hm_bit]
  have hr_val : (x &&& ~~~ 1#i32).val = (x &&& ~~~ 1#i32).bv.toInt := rfl
  rw [hr_val, hbv, @BitVec.toInt_eq_toNat_cond 32 (BitVec.ofNat 32 m)]
  have htn : (BitVec.ofNat 32 m).toNat = m := by
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]
  rw [htn]
  split_ifs <;> omega

/-- Rust's `(x + 1) & !1` equals L42's `evenUp x` for non-negative `x`. -/
theorem evenUp_eq_and_not_one (x i4 : Std.I32) (hx0 : 0 ≤ x.val) (hi4 : i4.val = x.val + 1) :
    (i4 &&& ~~~ 1#i32).val = L42.evenUp x.val := by
  rw [i32_and_not_one_val i4 (by omega), hi4]
  unfold L42.evenUp
  omega

/-- Lift `multi_need_le` from a witness site `v0` to all sites whose bit is set in `m`. -/
theorem multi_need_le_all (m : Std.U64) (c0 ct l h t0 : Std.I32)
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -32 ≤ l.val) (hlh : l.val ≤ h.val) (hh : h.val ≤ 31)
    (ht0 : t0.val = L42.trav c0.val ct.val l.val h.val)
    (v0 : Int) (hv01 : -32 ≤ v0) (hv02 : v0 ≤ 31) (hbit0 : m.bv.getLsbD (v0 + 32).toNat = true) :
    u2rs.search.Search.multi_need m c0 ct l h t0 ⦃ r =>
      ∀ v : Int, -32 ≤ v → v ≤ 31 → m.bv.getLsbD (v + 32).toNat = true →
        r.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) ⦄ := by
  obtain ⟨r, hok, _⟩ :=
    wp_spec_to_exists (multi_need_le m c0 ct l h t0 hc0 hct hl hlh hh ht0 v0 hv01 hv02 hbit0)
  refine wp_spec_of_ok hok ?_
  intro v hv1 hv2 hbit
  obtain ⟨r', hok', hle'⟩ :=
    wp_spec_to_exists (multi_need_le m c0 ct l h t0 hc0 hct hl hlh hh ht0 v hv1 hv2 hbit)
  have hrr' : r = r' := by
    have h : ok r = ok r' := hok.symm.trans hok'
    have heq : r' = r := (WP.spec_ok (p := fun x => r' = x) r).mp
      (by rw [h]; exact (WP.spec_ok (p := fun x => r' = x) r').mpr rfl)
    exact heq.symm
  rw [hrr']
  exact hle'

/-! ## 11. Pending-obligation relation `PendRel` and `AotLow` postcondition -/

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

/-- Refinement relation between row `li` (of length `np`) of `s.pend` and the L42 pending list `pl`:
every Rust pending entry is valid (in-bounds, not the ray obligation, valid sites, `MaskOk`, accurate
`c1` for single-site obligations) and has an L42 obligation in `pl` whose sites are a subset of its
Rust sites; and `pl` satisfies `PendNodup`. -/
structure PendRel (s : Srch) (li np : Std.Usize) (pl : List L42.Ob) : Prop where
  hli : li.val < s.pend.val.length
  hnp : np.val ≤ 224
  nodup : PendNodup pl
  hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  no_ray : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val
  ob_cnt_le : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≤ 56
  ob_site_ok : ∀ k < np.val,
    ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val < 131072
  ob_c1_ok : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 →
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[0]!).val =
        L42.cx ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[1]!).val =
        L42.cy ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[2]!).val =
        L42.cz ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat
  ob_mask_ok : ∀ k < np.val,
    MaskOk (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!)
  ob_sub : ∀ k < np.val,
    ∃ C ∈ pl, ∀ p ∈ C,
      ∃ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
        ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val.toNat = p

/-- Postcondition on `s'.aot_l` after `aot_ok`: each axis lower bound stored in `aot_l` is
non-negative, even, at least `s'.cnt`, and at most L42's `evenUp (c_q + axNeed_q)`. -/
def AotLow (s' : Srch) (c : L42.Cnt) (a b : Nat) (pl : List L42.Ob) : Prop :=
  (∀ j < 3, 0 ≤ (s'.aot_l.val[j]!).val ∧ (s'.aot_l.val[j]!).val % 2 = 0 ∧
    (s'.cnt.val[j]!).val ≤ (s'.aot_l.val[j]!).val) ∧
  (s'.aot_l.val[0]!).val ≤ L42.evenUp ((c.x : Int) + L42.axNeed L42.cx a b pl) ∧
  (s'.aot_l.val[1]!).val ≤ L42.evenUp ((c.y : Int) + L42.axNeed L42.cy a b pl) ∧
  (s'.aot_l.val[2]!).val ≤ L42.evenUp ((c.z : Int) + L42.axNeed L42.cz a b pl)

theorem entryOb_eq (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (hpr : PendRel s li np pl) (k : Nat) (hk : k < np.val) :
    entryOb s li.val k = some (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!) := by
  unfold entryOb
  have hlt := hpr.hoi1 k hk
  rw [List.getElem?_eq_getElem hlt, U2rs.gb s.obs.val _ hlt]

theorem sglList_hrs {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRel s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgOf s li.val j) np.val, ∃ p, [p] ∈ pl ∧ axCoord j p = v := by
  intro v hv
  obtain ⟨k, hk, hsg⟩ := (mem_sglList_iff _ _ _).mp hv
  unfold sgOf at hsg
  rw [entryOb_eq s li np pl hpr k hk] at hsg
  dsimp only at hsg
  set ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
  by_cases hcnt : ob.cnt.val = 1
  · rw [if_pos hcnt] at hsg
    have hv_eq : (ob.c1.val[j]!).val = v := Option.some.inj hsg
    obtain ⟨hc0, hc1, hc2⟩ := hpr.ob_c1_ok k hk hcnt
    obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
    obtain ⟨hC_ne, hC_nd⟩ := hpr.nodup C hC_mem
    have hall : ∀ x ∈ C, x = (ob.site.val[0]!).val.toNat := by
      intro x hx
      obtain ⟨u, hu, hux⟩ := hC_sub x hx
      have hu0 : u = 0 := by rw [hcnt] at hu; omega
      subst hu0
      exact hux.symm
    have hCs : C = [(ob.site.val[0]!).val.toNat] :=
      nodup_all_eq_singleton C (ob.site.val[0]!).val.toNat hC_ne hC_nd hall
    subst hCs
    refine ⟨(ob.site.val[0]!).val.toNat, hC_mem, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hv_eq]; exact hc0.symm
    · rw [← hv_eq]; exact hc1.symm
    · rw [← hv_eq]; exact hc2.symm
  · rw [if_neg hcnt] at hsg
    cases hsg

theorem sglList_bounds {s : Srch} {li np : Std.Usize} {pl : List L42.Ob}
    (hpr : PendRel s li np pl) (j : Nat) (hj : j < 3) :
    ∀ v ∈ sglList (sgOf s li.val j) np.val, -32 ≤ v ∧ v ≤ 31 := by
  intro v hv
  obtain ⟨k, hk, hsg⟩ := (mem_sglList_iff _ _ _).mp hv
  unfold sgOf at hsg
  rw [entryOb_eq s li np pl hpr k hk] at hsg
  dsimp only at hsg
  set ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
  by_cases hcnt : ob.cnt.val = 1
  · rw [if_pos hcnt] at hsg
    have hv_eq : (ob.c1.val[j]!).val = v := Option.some.inj hsg
    obtain ⟨hc0, hc1, hc2⟩ := hpr.ob_c1_ok k hk hcnt
    have hs0 := hpr.ob_site_ok k hk 0 (by rw [hcnt]; omega)
    have hs0_0 : 0 ≤ (ob.site.val[0]!).val := hs0.1
    have hs0_1 : (ob.site.val[0]!).val < 131072 := hs0.2
    have hp_lt : (ob.site.val[0]!).val.toNat < 131072 := by omega
    have hb := axCoord_bounds j (ob.site.val[0]!).val.toNat hp_lt
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hv_eq, hc0]; exact hb
    · rw [← hv_eq, hc1]; exact hb
    · rw [← hv_eq, hc2]; exact hb
  · rw [if_neg hcnt] at hsg
    cases hsg

/-! ## 12. `need3_lo`, `need3_hi`, `need3_multi_any`, `need3_loop`, `need3_trav` -/

theorem need3_lo_spec (s : Srch) (li np : Std.Usize)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgOf s li.val j) np.val).foldr min (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_lo
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_lo_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1 hr) ?_
  intro r hr' j hj
  rw [hr' j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, hi]
  · simp [Array.make, axCoord, hi1]
  · simp [Array.make, axCoord, hi2]

theorem need3_hi_spec (s : Srch) (li np : Std.Usize)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi s li np ⦃ r => ∀ j < 3,
      (r.val[j]!).val = (sglList (sgOf s li.val j) np.val).foldr max (axCoord j s.tl.val.toNat) ⦄ := by
  unfold u2rs.search.Search.need3_hi
  let* ⟨i, hi⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s.tl htl0 htl1
  refine WP.spec_mono (need3_hi_loop_spec s li np (Array.make 3#usize [i, i1, i2]) hli hnp hoi0 hoi1 hr) ?_
  intro r hr' j hj
  rw [hr' j hj]
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, axCoord, hi]
  · simp [Array.make, axCoord, hi1]
  · simp [Array.make, axCoord, hi2]

theorem need3_multi_any_loop_spec (s : Srch) (li np : Std.Usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_multi_any_loop s li np false 0#usize ⦃ r =>
      r = true ↔ ∃ k < np.val,
        (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1 ⦄ := by
  unfold u2rs.search.Search.need3_multi_any_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ (p.1 = true ↔ ∃ k < p.2.val,
      (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1))
  · rintro ⟨multi, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_multi_any_loop.body
    by_cases ha : a < np
    · simp only [ha, ite_true]
      have ha' : a.val < np.val := by scalar_tac
      cases multi with
      | true =>
        simp only [ite_true, WP.spec_ok]
        constructor
        · intro _
          obtain ⟨k, hk, hcnt⟩ := hinv.mp rfl
          exact ⟨k, by omega, hcnt⟩
        · intro _; trivial
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        have h0 := hoi0 a.val ha'
        have h1 := hoi1 a.val ha'
        step as ⟨a1, ha1⟩
        step as ⟨oi, hoi⟩
        have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
          have hrl : (s.pend.val[li.val]!).val.length = 224 := by
            have := (s.pend.val[li.val]!).property
            simpa using this
          rw [hoi, ha1, ← U2rs.gb s.pend.val li.val hli,
            ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
        have hoi0' : 0 ≤ oi.val := by omega
        step as ⟨i, hi⟩
        have hk : i.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
        have hi_lt : i.val < s.obs.length := by
          simp only [alloc.vec.Vec.length]; omega
        step as ⟨o, ho⟩
        have ho_eq : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
          rw [ho, ← U2rs.gb s.obs.val i.val (by omega), hk]
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        have hbne : (o.cnt != 1#usize) = true ↔ o.cnt.val ≠ 1 := by
          rw [bne_iff_ne]
          constructor
          · intro h hval
            exact h (UScalar.eq_of_val_eq hval)
          · intro h he
            exact h (by rw [he]; rfl)
        refine ⟨by omega, ?_, by omega⟩
        rw [hbne]
        constructor
        · intro hne
          exact ⟨a.val, by omega, by rw [← ho_eq]; exact hne⟩
        · rintro ⟨k, hk', hcnt⟩
          by_cases hka : k = a.val
          · subst hka; rw [ho_eq]; exact hcnt
          · exfalso
            have hfalse : false = true := hinv.mpr ⟨k, by omega, hcnt⟩
            cases hfalse
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, ite_false, WP.spec_ok]
      rw [← hnp']
      exact hinv
  · simp only
    exact ⟨by simp, by simp⟩

theorem need3_multi_any_spec (s : Srch) (li np : Std.Usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length) :
    u2rs.search.Search.need3_multi_any s li np ⦃ r =>
      r = true ↔ ∃ k < np.val,
        (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≠ 1 ⦄ :=
  need3_multi_any_loop_spec s li np hli hnp hoi0 hoi1

theorem need3_loop_spec (c0 lo hi l h : Array Std.I32 3#usize) :
    u2rs.search.Search.need3_loop c0 lo hi l h 0#usize ⦃ r => ∀ j < 3,
      (r.1.val[j]!).val = min (lo.val[j]!).val (c0.val[j]!).val ∧
      (r.2.val[j]!).val = max (hi.val[j]!).val (c0.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.2.val)
    (fun p => p.2.2.val ≤ 3 ∧ ∀ j < p.2.2.val,
      (p.1.val[j]!).val = min (lo.val[j]!).val (c0.val[j]!).val ∧
      (p.2.1.val[j]!).val = max (hi.val[j]!).val (c0.val[j]!).val)
  · rintro ⟨l1, h1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.need3_loop.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true]
      have hq1 : q1.val < 3 := by scalar_tac
      have ll_c0 : c0.val.length = 3 := c0.property
      have ll_lo : lo.val.length = 3 := lo.property
      have ll_hi : hi.val.length = 3 := hi.property
      have ll_l1 : l1.val.length = 3 := l1.property
      have ll_h1 : h1.val.length = 3 := h1.property
      step as ⟨i, hi_eq⟩
      step as ⟨i1, hi1_eq⟩
      step with imin_spec i i1 as ⟨i2, hi2_eq⟩
      step as ⟨a, ha⟩
      step as ⟨i3, hi3_eq⟩
      step with imax_spec i3 i1 as ⟨i4, hi4_eq⟩
      step as ⟨a1, ha1⟩
      step as ⟨q2, hq2⟩
      try simp only [WP.spec_ok]
      have hiv : i.val = (lo.val[q1.val]!).val := by rw [hi_eq, U2rs.gb _ _ (by omega)]
      have hi1v : i1.val = (c0.val[q1.val]!).val := by rw [hi1_eq, U2rs.gb _ _ (by omega)]
      have hi3v : i3.val = (hi.val[q1.val]!).val := by rw [hi3_eq, U2rs.gb _ _ (by omega)]
      refine ⟨by omega, ?_, by omega⟩
      intro j hj
      have hl_j : (a.val[j]!).val = if j = q1.val then i2.val else (l1.val[j]!).val := by
        rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      have hh_j : (a1.val[j]!).val = if j = q1.val then i4.val else (h1.val[j]!).val := by
        rw [ha1, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      rw [hl_j, hh_j]
      by_cases hjq : j = q1.val
      · subst hjq
        simp only [ite_true]
        exact ⟨by rw [hi2_eq, hiv, hi1v], by rw [hi4_eq, hi3v, hi1v]⟩
      · simp only [hjq, ite_false]
        exact hinv j (by omega)
    · have hq_eq : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      intro j hj
      exact hinv j (by omega)
  · exact ⟨by simp, fun j hj => absurd (by simpa using hj) (Nat.not_lt_zero j)⟩

theorem need3_trav_spec (c0 ct l h : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, -100 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 100)
    (hct : ∀ j < 3, -100 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 100)
    (hl : ∀ j < 3, -100 ≤ (l.val[j]!).val ∧ (l.val[j]!).val ≤ 100)
    (hh : ∀ j < 3, -100 ≤ (h.val[j]!).val ∧ (h.val[j]!).val ≤ 100) :
    u2rs.search.Search.need3_trav c0 ct l h ⦃ r => ∀ j < 3,
      (r.val[j]!).val = L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_trav
  have lc0 : c0.val.length = 3 := c0.property
  have lct : ct.val.length = 3 := ct.property
  have ll : l.val.length = 3 := l.property
  have lh : h.val.length = 3 := h.property
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hv0 : i.val = (c0.val[0]!).val := by rw [hi, U2rs.gb _ _ (by scalar_tac)]
  have hv1 : i1.val = (ct.val[0]!).val := by rw [hi1, U2rs.gb _ _ (by scalar_tac)]
  have hv2 : i2.val = (l.val[0]!).val := by rw [hi2, U2rs.gb _ _ (by scalar_tac)]
  have hv3 : i3.val = (h.val[0]!).val := by rw [hi3, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i i1 i2 i3 (by rw [hv0]; exact hc0 0 (by omega))
    (by rw [hv1]; exact hct 0 (by omega)) (by rw [hv2]; exact hl 0 (by omega))
    (by rw [hv3]; exact hh 0 (by omega)) as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨i8, hi8⟩
  have hv5 : i5.val = (c0.val[1]!).val := by rw [hi5, U2rs.gb _ _ (by scalar_tac)]
  have hv6 : i6.val = (ct.val[1]!).val := by rw [hi6, U2rs.gb _ _ (by scalar_tac)]
  have hv7 : i7.val = (l.val[1]!).val := by rw [hi7, U2rs.gb _ _ (by omega)]
  have hv8 : i8.val = (h.val[1]!).val := by rw [hi8, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i5 i6 i7 i8 (by rw [hv5]; exact hc0 1 (by omega))
    (by rw [hv6]; exact hct 1 (by omega)) (by rw [hv7]; exact hl 1 (by omega))
    (by rw [hv8]; exact hh 1 (by omega)) as ⟨i9, hi9⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have hv10 : i10.val = (c0.val[2]!).val := by rw [hi10, U2rs.gb _ _ (by scalar_tac)]
  have hv11 : i11.val = (ct.val[2]!).val := by rw [hi11, U2rs.gb _ _ (by scalar_tac)]
  have hv12 : i12.val = (l.val[2]!).val := by rw [hi12, U2rs.gb _ _ (by scalar_tac)]
  have hv13 : i13.val = (h.val[2]!).val := by rw [hi13, U2rs.gb _ _ (by scalar_tac)]
  step with trav_spec i10 i11 i12 i13 (by rw [hv10]; exact hc0 2 (by omega))
    (by rw [hv11]; exact hct 2 (by omega)) (by rw [hv12]; exact hl 2 (by omega))
    (by rw [hv13]; exact hh 2 (by omega)) as ⟨i14, hi14⟩
  try simp only [WP.spec_ok]
  intro j hj
  rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
  · simp [Array.make, hi4, hv0, hv1, hv2, hv3]
  · simp [Array.make, hi9, hv5, hv6, hv7, hv8]
  · simp [Array.make, hi14, hv10, hv11, hv12, hv13]

/-! ## 13. `need3_multi`: connecting `multi_need_le` and `axis_bound` -/

theorem need3_multi_loop0_loop0_spec
    (c0 ct l h t0 tq : Array Std.I32 3#usize) (cm : Array Std.U64 3#usize)
    (B : Nat → Int)
    (htq : ∀ j < 3, (t0.val[j]!).val ≤ (tq.val[j]!).val ∧ (tq.val[j]!).val ≤ B j)
    (hmn : ∀ j < 3, u2rs.search.Search.multi_need (cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
      (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best => best.val ≤ B j ⦄) :
    u2rs.search.Search.need3_multi_loop0_loop0 c0 ct l h t0 tq cm 0#usize ⦃ r =>
      ∀ j < 3, (t0.val[j]!).val ≤ (r.val[j]!).val ∧ (r.val[j]!).val ≤ B j ⦄ := by
  unfold u2rs.search.Search.need3_multi_loop0_loop0
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∀ j < 3, (t0.val[j]!).val ≤ (p.1.val[j]!).val ∧ (p.1.val[j]!).val ≤ B j)
  · rintro ⟨tq1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0_loop0.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true]
      have hq1 : q1.val < 3 := by scalar_tac
      have lcm : cm.val.length = 3 := cm.property
      have lc0 : c0.val.length = 3 := c0.property
      have lct : ct.val.length = 3 := ct.property
      have ll : l.val.length = 3 := l.property
      have lh : h.val.length = 3 := h.property
      have lt0 : t0.val.length = 3 := t0.property
      have ltq1 : tq1.val.length = 3 := tq1.property
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      have hi' : i = cm.val[q1.val]! := by rw [hi, U2rs.gb _ _ (by omega)]
      have hi1' : i1 = c0.val[q1.val]! := by rw [hi1, U2rs.gb _ _ (by omega)]
      have hi2' : i2 = ct.val[q1.val]! := by rw [hi2, U2rs.gb _ _ (by omega)]
      have hi3' : i3 = l.val[q1.val]! := by rw [hi3, U2rs.gb _ _ (by omega)]
      have hi4' : i4 = h.val[q1.val]! := by rw [hi4, U2rs.gb _ _ (by omega)]
      have hi5' : i5 = t0.val[q1.val]! := by rw [hi5, U2rs.gb _ _ (by omega)]
      have hmn_q : u2rs.search.Search.multi_need i i1 i2 i3 i4 i5 ⦃ best => best.val ≤ B q1.val ⦄ := by
        rw [hi', hi1', hi2', hi3', hi4', hi5']
        exact hmn q1.val hq1
      step with hmn_q as ⟨best, hbest⟩
      step as ⟨i6, hi6⟩
      have hi6v : i6.val = (tq1.val[q1.val]!).val := by rw [hi6, U2rs.gb _ _ (by omega)]
      split
      · rename_i hgt
        have hgt' : i6.val < best.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨q2, hq2⟩
        try simp only [WP.spec_ok]
        refine ⟨by omega, ?_, by omega⟩
        intro j hj
        have hav : (a.val[j]!).val = if j = q1.val then best.val else (tq1.val[j]!).val := by
          rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
          split <;> rfl
        rw [hav]
        by_cases hjq : j = q1.val
        · subst hjq
          simp only [ite_true]
          have hq := hinv q1.val hq1
          omega
        · simp only [hjq, ite_false]
          exact hinv j hj
      · step as ⟨q2, hq2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [hlt, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, htq⟩

/-- Per-obligation upper bound: `multi_need` on any obligation of row `li` is bounded by both
`1000` (preventing overflow) and L42's `axNeed` on that axis. -/
theorem multi_ob_bound (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h t0 : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (k : Nat) (hk : k < np.val) (j : Nat) (hj : j < 3) :
    let ob := s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!
    u2rs.search.Search.multi_need (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
      (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
        best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  intro ob
  have hca_b := axCoord_bounds j from_p hfrom
  have hcb_b := axCoord_bounds j tl_p htl
  have hrs_b := sglList_bounds hpr j hj
  have hl_ge : -32 ≤ (l.val[j]!).val := by
    rw [hl j hj]; unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs_b v hv).1)
  have hh_le : (h.val[j]!).val ≤ 31 := by
    rw [hh j hj]; unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs_b v hv).2)
  have hl_le_ca : (l.val[j]!).val ≤ axCoord j from_p := by
    rw [hl j hj]; exact rLo_le_left _ _ _
  have hca_le_h : axCoord j from_p ≤ (h.val[j]!).val := by
    rw [hh j hj]; exact left_le_rHi _ _ _
  have hlh : (l.val[j]!).val ≤ (h.val[j]!).val := by omega
  obtain ⟨C, hC_mem, hC_sub⟩ := hpr.ob_sub k hk
  obtain ⟨hC_ne, _⟩ := hpr.nodup C hC_mem
  have hC_bit : ∀ p ∈ C, -32 ≤ axCoord j p ∧ axCoord j p ≤ 31 ∧
      (ob.cm.val[j]!).bv.getLsbD (axCoord j p + 32).toNat = true := by
    intro p hp
    obtain ⟨u, hu, hup⟩ := hC_sub p hp
    have hsu := hpr.ob_site_ok k hk u hu
    have hp_lt : p < 131072 := by omega
    have hpb := axCoord_bounds j p hp_lt
    obtain ⟨hm0, hm1, hm2⟩ := hpr.ob_mask_ok k hk u hu
    unfold cbit at hm0 hm1 hm2
    refine ⟨hpb.1, hpb.2, ?_⟩
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · rw [← hup]; exact hm0
    · rw [← hup]; exact hm1
    · rw [← hup]; exact hm2
  obtain ⟨p0, hp0⟩ : ∃ p0, p0 ∈ C := by
    cases C with
    | nil => exact absurd rfl hC_ne
    | cons a _ => exact ⟨a, by simp⟩
  obtain ⟨hp0_lo, hp0_hi, hp0_bit⟩ := hC_bit p0 hp0
  have hc0_b : -100 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 100 := by
    rw [hc0 j hj]; omega
  have hct_b : -100 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 100 := by
    rw [hct j hj]; omega
  refine WP.spec_mono (multi_need_le_all (ob.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
    (l.val[j]!) (h.val[j]!) (t0.val[j]!) hc0_b hct_b hl_ge hlh hh_le (ht0 j hj)
    (axCoord j p0) hp0_lo hp0_hi hp0_bit) ?_
  intro best hbest
  have hle1000 : best.val ≤ 1000 := by
    have h1 := hbest (axCoord j p0) hp0_lo hp0_hi hp0_bit
    rw [hc0 j hj, hct j hj] at h1
    have h2 : L42.trav (axCoord j from_p) (axCoord j tl_p)
        (min (l.val[j]!).val (axCoord j p0)) (max (h.val[j]!).val (axCoord j p0)) ≤ 1000 :=
      trav_le_1000 _ _ _ _ hca_b hcb_b (by omega) (by omega)
    omega
  have hle_ax : best.val ≤ L42.axNeed (axCoord j) from_p tl_p pl := by
    rw [axNeed_eq]
    have hab := axis_bound (axCoord j) (axCoord j from_p) (axCoord j tl_p) pl
      (sglList (sgOf s li.val j) np.val) [(best.val, C.map (axCoord j))]
      (sglList_hrs hpr j hj)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        exact ⟨C, hC_mem, hC_ne, fun p hp => List.mem_map.mpr ⟨p, hp, rfl⟩⟩)
      (by
        intro q hq
        simp only [List.mem_singleton] at hq
        subst hq
        omega)
      (by
        intro q hq v hv
        simp only [List.mem_singleton] at hq
        subst hq
        obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hv
        obtain ⟨hp_lo, hp_hi, hp_bit⟩ := hC_bit p hp
        have h1 := hbest (axCoord j p) hp_lo hp_hi hp_bit
        rw [hc0 j hj, hct j hj, hl j hj, hh j hj] at h1
        exact h1)
    exact hab.2 (best.val, C.map (axCoord j)) (by simp)
  exact le_min hle1000 hle_ax

theorem need3_multi_loop0_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h t0 tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (t0.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (t0.val[j]!).val ≤ (tq.val[j]!).val ∧
      (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi_loop0 s c0 ct l h li np t0 tq 0#usize ⦃ r =>
      ∀ j < 3, (t0.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
  unfold u2rs.search.Search.need3_multi_loop0
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (t0.val[j]!).val ≤ (p.1.val[j]!).val ∧
      (p.1.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl))
  · rintro ⟨tq1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_multi_loop0.body
    by_cases ha : a < np
    · simp only [ha, ite_true]
      have ha' : a.val < np.val := by scalar_tac
      have h0 := hpr.hoi0 a.val ha'
      have h1 := hpr.hoi1 a.val ha'
      have hli := hpr.hli
      have hnp := hpr.hnp
      step as ⟨a1, ha1⟩
      step as ⟨i, hi⟩
      have hiv : i.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hi, ha1, ← U2rs.gb s.pend.val li.val hli,
          ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      have hi0 : 0 ≤ i.val := by omega
      step as ⟨oi, hoi⟩
      have hk : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hoi_lt : oi.val < s.obs.length := by
        simp only [alloc.vec.Vec.length]; omega
      step as ⟨o, ho⟩
      have ho_eq : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
        rw [ho, ← U2rs.gb s.obs.val oi.val (by omega), hk]
      split
      · have hmn : ∀ j < 3, u2rs.search.Search.multi_need (o.cm.val[j]!) (c0.val[j]!) (ct.val[j]!)
            (l.val[j]!) (h.val[j]!) (t0.val[j]!) ⦃ best =>
              best.val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ := by
          intro j hj
          rw [ho_eq]
          exact multi_ob_bound s li np pl from_p tl_p hfrom htl hpr c0 ct l h t0
            hc0 hct hl hh ht0 a.val ha' j hj
        step with need3_multi_loop0_loop0_spec c0 ct l h t0 tq1 o.cm
          (fun j => min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) hinv hmn as ⟨tq2, htq2⟩
        step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, htq2, by omega⟩
      · step as ⟨a2, ha2⟩
        try simp only [WP.spec_ok]
        exact ⟨by omega, hinv, by omega⟩
    · simp only [ha, ite_false, WP.spec_ok]
      exact hinv
  · exact ⟨by simp, htq⟩

theorem need3_multi_spec (s : Srch) (li np : Std.Usize) (pl : List L42.Ob)
    (from_p tl_p : Nat) (hfrom : from_p < 131072) (htl : tl_p < 131072)
    (hpr : PendRel s li np pl)
    (c0 ct l h tq : Array Std.I32 3#usize)
    (hc0 : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p)
    (hct : ∀ j < 3, (ct.val[j]!).val = axCoord j tl_p)
    (hl : ∀ j < 3, (l.val[j]!).val =
      rLo (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (hh : ∀ j < 3, (h.val[j]!).val =
      rHi (axCoord j from_p) (axCoord j tl_p) (sglList (sgOf s li.val j) np.val))
    (ht0 : ∀ j < 3, (tq.val[j]!).val =
      L42.trav (c0.val[j]!).val (ct.val[j]!).val (l.val[j]!).val (h.val[j]!).val)
    (htq : ∀ j < 3, (tq.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl)) :
    u2rs.search.Search.need3_multi s c0 ct l h tq li np ⦃ r =>
      ∀ j < 3, (tq.val[j]!).val ≤ (r.val[j]!).val ∧
        (r.val[j]!).val ≤ min 1000 (L42.axNeed (axCoord j) from_p tl_p pl) ⦄ :=
  need3_multi_loop0_spec s li np pl from_p tl_p hfrom htl hpr c0 ct l h tq tq
    hc0 hct hl hh ht0 (fun j hj => ⟨le_refl _, htq j hj⟩)

/-! ## 14. `need3`: per-axis Rust travel need `≤` L42 `axNeed` -/

theorem need3_spec (s : Srch) (from_p : Std.I32) (li np : Std.Usize) (pl : List L42.Ob)
    (hax1d : s.c.ax1d = false)
    (hfrom0 : 0 ≤ from_p.val) (hfrom1 : from_p.val < 131072)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hpr : PendRel s li np pl) :
    u2rs.search.Search.need3 s from_p li np ⦃ r =>
      r.2 = s ∧ ∀ j < 3,
        0 ≤ (r.1.1.val[j]!).val ∧
        (r.1.1.val[j]!).val ≤ 1000 ∧
        (r.1.1.val[j]!).val ≤ L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl ⦄ := by
  unfold u2rs.search.Search.need3
  let* ⟨i, hi⟩ ← Geometry.cx_spec from_p hfrom0
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec from_p hfrom0
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec from_p hfrom0 hfrom1
  let* ⟨i3, hi3⟩ ← Geometry.cx_spec s.tl htl0
  let* ⟨i4, hi4⟩ ← Geometry.cy_spec s.tl htl0
  let* ⟨i5, hi5⟩ ← Geometry.cz_spec s.tl htl0 htl1
  step with need3_lo_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 hpr.no_ray as ⟨lo, hlo⟩
  step with need3_hi_spec s li np htl0 htl1 hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 hpr.no_ray as ⟨hi_arr, hhi⟩
  step with need3_multi_any_spec s li np hpr.hli hpr.hnp hpr.hoi0 hpr.hoi1 as ⟨multi, _⟩
  set c0 := Array.make 3#usize [i, i1, i2]
  set ct := Array.make 3#usize [i3, i4, i5]
  apply WP.spec_bind (need3_loop_spec c0 lo hi_arr (Array.repeat 3#usize 0#i32) (Array.repeat 3#usize 0#i32))
  rintro ⟨l1, h1⟩ hlh
  have hfrom_lt : from_p.val.toNat < 131072 := by omega
  have htl_lt : s.tl.val.toNat < 131072 := by omega
  have hc0_eq : ∀ j < 3, (c0.val[j]!).val = axCoord j from_p.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [c0, Array.make, axCoord, hi]
    · simp [c0, Array.make, axCoord, hi1]
    · simp [c0, Array.make, axCoord, hi2]
  have hct_eq : ∀ j < 3, (ct.val[j]!).val = axCoord j s.tl.val.toNat := by
    intro j hj
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 by omega) with rfl | rfl | rfl
    · simp [ct, Array.make, axCoord, hi3]
    · simp [ct, Array.make, axCoord, hi4]
    · simp [ct, Array.make, axCoord, hi5]
  have hl1_eq : ∀ j < 3, (l1.val[j]!).val =
      rLo (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgOf s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).1, hlo j hj, hc0_eq j hj, min_comm, ← foldr_min_shift]
    rfl
  have hh1_eq : ∀ j < 3, (h1.val[j]!).val =
      rHi (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) (sglList (sgOf s li.val j) np.val) := by
    intro j hj
    rw [(hlh j hj).2, hhi j hj, hc0_eq j hj, max_comm, ← foldr_max_shift]
    rfl
  have hc0_b : ∀ j < 3, -32 ≤ (c0.val[j]!).val ∧ (c0.val[j]!).val ≤ 31 := fun j hj => by
    rw [hc0_eq j hj]; exact axCoord_bounds j _ hfrom_lt
  have hct_b : ∀ j < 3, -32 ≤ (ct.val[j]!).val ∧ (ct.val[j]!).val ≤ 31 := fun j hj => by
    rw [hct_eq j hj]; exact axCoord_bounds j _ htl_lt
  have hl1_b : ∀ j < 3, -32 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hl1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_bounds hpr j hj
    refine ⟨?_, le_trans (rLo_le_left _ _ _) hca.2⟩
    unfold rLo
    exact rLo_ge (-32) _ _ (by omega) (fun v hv => (hrs v hv).1)
  have hh1_b : ∀ j < 3, -32 ≤ (h1.val[j]!).val ∧ (h1.val[j]!).val ≤ 31 := fun j hj => by
    rw [hh1_eq j hj]
    have hca := axCoord_bounds j _ hfrom_lt
    have hcb := axCoord_bounds j _ htl_lt
    have hrs := sglList_bounds hpr j hj
    refine ⟨le_trans hca.1 (left_le_rHi _ _ _), ?_⟩
    unfold rHi
    exact rHi_le 31 _ _ (by omega) (fun v hv => (hrs v hv).2)
  step with need3_trav_spec c0 ct l1 h1
    (fun j hj => by have := hc0_b j hj; omega)
    (fun j hj => by have := hct_b j hj; omega)
    (fun j hj => by have := hl1_b j hj; omega)
    (fun j hj => by have := hh1_b j hj; omega) as ⟨tq, htq⟩
  have htq_nonneg : ∀ j < 3, 0 ≤ (tq.val[j]!).val := by
    intro j hj
    rw [htq j hj, hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj]
    exact trav_nonneg _ _ _ _ (rLo_le_left _ _ _) (left_le_rHi _ _ _)
      (rLo_le_right _ _ _) (right_le_rHi _ _ _)
  have htq_le : ∀ j < 3, (tq.val[j]!).val ≤
      min 1000 (L42.axNeed (axCoord j) from_p.val.toNat s.tl.val.toNat pl) := by
    intro j hj
    rw [htq j hj]
    apply le_min
    · exact trav_le_1000 _ _ _ _ (hc0_b j hj) (hct_b j hj) (hl1_b j hj) (hh1_b j hj)
    · rw [hc0_eq j hj, hct_eq j hj, hl1_eq j hj, hh1_eq j hj, axNeed_eq]
      exact (axis_bound (axCoord j) (axCoord j from_p.val.toNat) (axCoord j s.tl.val.toNat) pl
        (sglList (sgOf s li.val j) np.val) [] (sglList_hrs hpr j hj)
        (by simp) (by simp) (by simp)).1
  have hax1d' : ¬ (s.c.ax1d = true) := by rw [hax1d]; decide
  by_cases haotm : s.c.aotm = true
  · by_cases hmul : multi = true
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false]
      step with need3_multi_spec s li np pl from_p.val.toNat s.tl.val.toNat
        hfrom_lt htl_lt hpr c0 ct l1 h1 tq hc0_eq hct_eq hl1_eq hh1_eq htq htq_le as ⟨tq1, htq1⟩
      try simp only [WP.spec_ok]
      refine fun j hj => ?_
      have h1 := htq_nonneg j hj
      have h2 := htq1 j hj
      exact ⟨by omega, le_trans h2.2 (min_le_left _ _), le_trans h2.2 (min_le_right _ _)⟩
    · simp only [haotm, hmul, hax1d', Bool.false_eq_true, ite_true, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj =>
        ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
          le_trans (htq_le j hj) (min_le_right _ _)⟩⟩
  · simp only [haotm, hax1d', Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, fun j hj =>
      ⟨htq_nonneg j hj, le_trans (htq_le j hj) (min_le_left _ _),
        le_trans (htq_le j hj) (min_le_right _ _)⟩⟩

/-! ## 15. `aot_ok`: refinement of L42 `aotOk` -/

theorem aot_ok_loop_spec (s : Srch) (tq lo hi l : Array Std.I32 3#usize)
    (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd0 : 0 ≤ s.hd.val) (hhd1 : s.hd.val < 131072)
    (htl0 : 0 ≤ s.tl.val) (htl1 : s.tl.val < 131072)
    (hcnt : ∀ j < 3, 0 ≤ (s.cnt.val[j]!).val ∧ (s.cnt.val[j]!).val ≤ 1000)
    (htq : ∀ j < 3, 0 ≤ (tq.val[j]!).val ∧ (tq.val[j]!).val ≤ 1000) :
    u2rs.search.Search.aot_ok_loop s tq lo hi l 0#usize ⦃ r =>
      r.1 = s ∧ ∀ j < 3,
        (r.2.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.aot_ok_loop
  have haotc' : ¬ (s.c.aotc = true) := by rw [haotc]; decide
  have haotp_ite : ∀ (e1 e2 : Result Std.I32),
      (if s.c.aotp then if s.c.prime then e1 else e2 else e2) = e2 := by
    intro e1 e2
    rcases haotp with h | h <;> simp [h]
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∀ j < p.2.val,
      (p.1.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val))
  · rintro ⟨l1, q1⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.aot_ok_loop.body
    by_cases hlt : q1 < 3#usize
    · simp only [hlt, ite_true, haotc', ite_false, haotp_ite, lift, bind_ok]
      have hq1 : q1.val < 3 := by scalar_tac
      have hqi : (UScalar.hcast IScalarTy.I32 q1).val = (q1.val : Int) :=
        usize_hcast_i32_val q1 hq1
      apply WP.spec_bind (coord_spec (UScalar.hcast .I32 q1) s.hd (by omega) (by omega) hhd0 hhd1)
      intro _ _
      apply WP.spec_bind (coord_spec (UScalar.hcast .I32 q1) s.tl (by omega) (by omega) htl0 htl1)
      intro _ _
      have ltq : tq.val.length = 3 := tq.property
      have lcnt : s.cnt.val.length = 3 := s.cnt.property
      have ll1 : l1.val.length = 3 := l1.property
      step as ⟨t, ht⟩
      have htv : t.val = (tq.val[q1.val]!).val := by rw [ht, U2rs.gb _ _ (by omega)]
      apply WP.spec_bind (Array.index_usize_spec s.cnt q1 (by simp only [Std.Array.length]; rw [lcnt]; exact hq1))
      intro i2 hi2
      have hi2v : i2.val = (s.cnt.val[q1.val]!).val := by rw [hi2, U2rs.gb _ _ (by rw [lcnt]; exact hq1)]
      have ht_rng : 0 ≤ t.val ∧ t.val ≤ 1000 := by rw [htv]; exact htq q1.val hq1
      have hi2_rng : 0 ≤ i2.val ∧ i2.val ≤ 1000 := by rw [hi2v]; exact hcnt q1.val hq1
      apply WP.spec_bind (IScalar.add_spec (x := i2) (y := t) (by scalar_tac) (by scalar_tac))
      intro i3 hi3
      apply WP.spec_bind (IScalar.add_spec (x := i3) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      intro i4 hi4
      apply WP.spec_bind (Array.update_spec l1 q1 (i4 &&& ~~~ 1#i32) (by simp only [Std.Array.length]; rw [ll1]; exact hq1))
      intro a ha
      apply WP.spec_bind (Std.Usize.add_spec (x := q1) (y := 1#usize) (by scalar_tac))
      intro q2 hq2
      show (ok (ControlFlow.cont (a, q2)) : Result (ControlFlow (Std.Array Std.I32 3#usize × Std.Usize) (Srch × Std.Array Std.I32 3#usize))) ⦃ r =>
        match r with
        | ControlFlow.done y => y.1 = s ∧ ∀ j < 3, (y.2.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val)
        | ControlFlow.cont x' =>
          (x'.2.val ≤ 3 ∧ ∀ j < x'.2.val, (x'.1.val[j]!).val = L42.evenUp ((s.cnt.val[j]!).val + (tq.val[j]!).val)) ∧ 3 - x'.2.val < 3 - q1.val ⦄
      rw [WP.spec_ok]
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      intro j hj
      have ha_j : (a.val[j]!).val =
          if j = q1.val then (i4 &&& ~~~ 1#i32).val else (l1.val[j]!).val := by
        rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
        split <;> rfl
      rw [ha_j]
      by_cases hjq : j = q1.val
      · subst hjq
        simp only [ite_true]
        rw [evenUp_eq_and_not_one i3 i4 (by omega) hi4, hi3, hi2v, htv]
      · simp only [hjq, ite_false]
        exact hinv j (by omega)
    · have hq_eq : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj => hinv j (by omega)⟩
  · exact ⟨by simp, fun j hj => absurd (by simpa using hj) (Nat.not_lt_zero j)⟩

/-- Full WP specification of `aot_ok`: updates only `aot_l`, establishes `AotLow`, characterizes
the boolean return value via `accTest`, and proves that L42 acceptance (`L42.aotOk`) implies
Rust acceptance (`r.1 = true`). -/
theorem aot_ok_spec (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat)
    (a b : Nat) (li nn : Std.Usize) (pl : List L42.Ob)
    (hinv : Inv s) (hrel : Rel s occ st N) (hpr : PendRel s li nn pl)
    (hax1d : s.c.ax1d = false) (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd : s.hd.val = (a : Int)) (ha : a < 131072)
    (htl : s.tl.val = (b : Int)) (hb : b < 131072) :
    u2rs.search.Search.aot_ok s li nn ⦃ r =>
      (∃ l1, r.2 = { s with aot_l := l1 }) ∧
      AotLow r.2 st.c a b pl ∧
      (r.1 = true ↔ accTest (N : Int) (r.2.aot_l.val[0]!).val
        (r.2.aot_l.val[1]!).val (r.2.aot_l.val[2]!).val) ∧
      (L42.aotOk N st.c a b pl = true → r.1 = true) ⦄ := by
  unfold u2rs.search.Search.aot_ok
  have hhd0 : 0 ≤ s.hd.val := by omega
  have hhd1 : s.hd.val < 131072 := by omega
  have htl0 : 0 ≤ s.tl.val := by omega
  have htl1 : s.tl.val < 131072 := by omega
  have hhd_nat : s.hd.val.toNat = a := by omega
  have htl_nat : s.tl.val.toNat = b := by omega
  apply WP.spec_bind (need3_spec s s.hd li nn pl hax1d hhd0 hhd1 htl0 htl1 hpr)
  rintro ⟨⟨tq, lo, hi⟩, self1⟩ ⟨hself1, htq⟩
  rw [show self1 = s from hself1]
  have hcnt : ∀ j < 3, 0 ≤ (s.cnt.val[j]!).val ∧ (s.cnt.val[j]!).val ≤ 1000 := by
    intro j hj
    have hlen : s.cnt.val.length = 3 := s.cnt.property
    have hj' : j < s.cnt.val.length := by omega
    have h := hinv.cnt_rng j hj'
    rwa [← U2rs.gb s.cnt.val j hj'] at h
  apply WP.spec_bind (aot_ok_loop_spec s tq lo hi (Array.repeat 3#usize 0#i32)
    haotc haotp hhd0 hhd1 htl0 htl1 hcnt (fun j hj => ⟨(htq j hj).1, (htq j hj).2.1⟩))
  rintro ⟨self2, l1⟩ ⟨hself2, hl1⟩
  rw [show self2 = s from hself2]
  have ll1 : l1.val.length = 3 := l1.property
  have hl1_props : ∀ j < 3, 0 ≤ (l1.val[j]!).val ∧ (l1.val[j]!).val ≤ 2002 ∧
      (l1.val[j]!).val % 2 = 0 ∧ (s.cnt.val[j]!).val ≤ (l1.val[j]!).val := by
    intro j hj
    rw [hl1 j hj]
    have h1 := hcnt j hj
    have h2 := htq j hj
    have h2_0 : 0 ≤ (tq.val[j]!).val := h2.1
    have h2_1 : (tq.val[j]!).val ≤ 1000 := h2.2.1
    unfold L42.evenUp
    omega
  step as ⟨z, hz⟩
  have hzv : z.val = (l1.val[2]!).val := by rw [hz, U2rs.gb _ _ (by scalar_tac)]
  step as ⟨i, hi_eq⟩
  have hiv : i.val = (l1.val[1]!).val := by rw [hi_eq, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i z as ⟨y, hy⟩
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (l1.val[0]!).val := by rw [hi1, U2rs.gb _ _ (by scalar_tac)]
  step with imax_spec i1 y as ⟨x, hx⟩
  have h0 := hl1_props 0 (by omega)
  have h1 := hl1_props 1 (by omega)
  have h2 := hl1_props 2 (by omega)
  have hz_rng : 0 ≤ z.val ∧ z.val ≤ 2002 := by omega
  have hy_rng : 0 ≤ y.val ∧ y.val ≤ 2002 := by omega
  have hx_rng : 0 ≤ x.val ∧ x.val ≤ 2002 := by omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  try simp only [WP.spec_ok]
  have hL0 : (l1.val[0]!).val ≤ L42.evenUp ((st.c.x : Int) + L42.axNeed L42.cx a b pl) := by
    rw [hl1 0 (by omega), hrel.cx]
    have ht := (htq 0 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL1 : (l1.val[1]!).val ≤ L42.evenUp ((st.c.y : Int) + L42.axNeed L42.cy a b pl) := by
    rw [hl1 1 (by omega), hrel.cy]
    have ht := (htq 1 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hL2 : (l1.val[2]!).val ≤ L42.evenUp ((st.c.z : Int) + L42.axNeed L42.cz a b pl) := by
    rw [hl1 2 (by omega), hrel.cz]
    have ht := (htq 2 (by omega)).2.2
    rw [hhd_nat, htl_nat] at ht
    exact evenUp_mono (Int.add_le_add_left ht _)
  have hi3_val : i3.val =
      max (l1.val[0]!).val (max (l1.val[1]!).val (l1.val[2]!).val) +
      max (l1.val[1]!).val (l1.val[2]!).val + (l1.val[2]!).val := by
    omega
  have hiff : (decide (i3.val ≤ s.c.n.val)) = true ↔
      accTest (N : Int) (l1.val[0]!).val (l1.val[1]!).val (l1.val[2]!).val := by
    unfold accTest
    have hN := hrel.hN
    rw [decide_eq_true_eq]
    omega
  refine ⟨⟨l1, rfl⟩, ⟨fun j hj => ⟨(hl1_props j hj).1, (hl1_props j hj).2.2.1, (hl1_props j hj).2.2.2⟩,
    hL0, hL1, hL2⟩, ?_, fun haot => ?_⟩
  · have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff
  · have hacc := accTest_of_le hL0 hL1 hL2 ((aotOk_iff N st.c a b pl).mp haot)
    have hle_iff : (decide (i3 ≤ s.c.n)) = decide (i3.val ≤ s.c.n.val) := by
      congr 1
    rw [hle_iff]; exact hiff.mpr hacc

/-- Main Surface B refinement theorem: if L42's `aotOk` accepts, then Rust's `aot_ok`
succeeds with `ok (true, { s with aot_l := l1 })` and satisfies `AotLow`. -/
theorem aot_ok_true_of_aotOk (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat)
    (a b : Nat) (li nn : Std.Usize) (pl : List L42.Ob)
    (hinv : Inv s) (hrel : Rel s occ st N) (hpr : PendRel s li nn pl)
    (hax1d : s.c.ax1d = false) (haotc : s.c.aotc = false)
    (haotp : s.c.aotp = false ∨ s.c.prime = false)
    (hhd : s.hd.val = (a : Int)) (ha : a < 131072)
    (htl : s.tl.val = (b : Int)) (hb : b < 131072)
    (haot : L42.aotOk N st.c a b pl = true) :
    ∃ l1 : Array Std.I32 3#usize,
      u2rs.search.Search.aot_ok s li nn = ok (true, { s with aot_l := l1 }) ∧
      AotLow { s with aot_l := l1 } st.c a b pl := by
  obtain ⟨⟨res, s'⟩, hok, ⟨l1, hs'⟩, hlow, _, htrue⟩ :=
    wp_spec_to_exists (aot_ok_spec s occ st N a b li nn pl hinv hrel hpr
      hax1d haotc haotp hhd ha htl hb)
  have hr : res = true := htrue haot
  subst hr
  subst hs'
  exact ⟨l1, hok, hlow⟩

end U2rs.Aot
