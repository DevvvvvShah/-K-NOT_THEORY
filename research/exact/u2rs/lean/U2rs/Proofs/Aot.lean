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
