/-
  Soundness of the translated leaf reducer (`-reduce`, reducer.rs): on the points of an irreducible word
  `Reducer::reducible` never answers 1.  Partial correctness (whenever the call returns).
-/
import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.Red.Geom

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec
open U2rs.WalkDfs (bind_eq_ok ok_of_spec loop_ok_inv)

namespace U2rs.Red

theorem ok_inj {α : Type} {a b : α} (h : (ok a : Result α) = ok b) : a = b := by simpa using h

/-! ## Arithmetic that returned -/

theorem iadd {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; rw [h] at this; exact this.2.1
theorem isub {ty} {x y z : IScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have := IScalar.sub_equiv x y; rw [h] at this; exact this.2.1
theorem uadd {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1
theorem umul {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y; rw [show x.mul y = ok z from h] at this; exact this.2.1
theorem usub {ty} {x y z : UScalar ty} (h : x - y = ok z) : z.val = x.val - y.val ∧ y.val ≤ x.val := by
  have := UScalar.sub_equiv x y; rw [h] at this
  have : y.val ≤ x.val ∧ x.val = z.val + y.val := ⟨this.1, this.2.1⟩
  omega

/-! ## Points as integers -/

/-- the point `x + 64 y + 4096 z` -/
def enc (p : V3) : Int := p.x + 64 * p.y + 4096 * p.z
def dec (v : Int) : V3 := ⟨v % 64, v / 64 % 64, v / 4096⟩
/-- the cells the reducer works in (`interior`) -/
def Inner (p : V3) : Prop := 2 ≤ p.x ∧ p.x ≤ 61 ∧ 2 ≤ p.y ∧ p.y ≤ 61 ∧ 2 ≤ p.z ∧ p.z ≤ 61

theorem enc_dec (v : Int) : enc (dec v) = v := by simp only [enc, dec]; omega

theorem dec_enc (p : V3) (hx : 0 ≤ p.x) (hx' : p.x < 64) (hy : 0 ≤ p.y) (hy' : p.y < 64) : dec (enc p) = p := by
  apply V3.ext' <;> simp only [enc, dec] <;> omega

theorem inner_nonneg {v : Int} (h : Inner (dec v)) : 0 ≤ v ∧ v < 262144 := by
  have := enc_dec v
  unfold Inner at h; unfold enc at this; omega

/-- the points of a block: a polygon reached from `w`, all of them inner cells -/
def PB (w : List Nat) (n : Nat) (f : Nat → Int) : Prop :=
  Poly w n (fun i => dec (f i)) ∧ ∀ i < n, Inner (dec (f i))

theorem PB.congr {w n f f'} (h : PB w n f) (e : ∀ i < n, f' i = f i) : PB w n f' :=
  ⟨h.1.congr (fun i hi => by rw [e i hi]), fun i hi => by rw [e i hi]; exact h.2 i hi⟩

/-- the queue: whole blocks of `n` points, each one a polygon reached from `w` -/
def QOK (w : List Nat) (n : Nat) (q : List Std.I32) : Prop :=
  ∃ m, q.length = m * n ∧ ∀ h < m, PB w n (fun i => (q[h * n + i]!).val)

theorem QOK.append {w n q b} (hq : QOK w n q) (hb : b.length = n) (h : PB w n (fun i => (b[i]!).val)) :
    QOK w n (q ++ b) := by
  obtain ⟨m, hl, hq⟩ := hq
  refine ⟨m + 1, by rw [List.length_append, hl, hb, Nat.succ_mul], fun k hk => ?_⟩
  have get : ∀ j, (q ++ b)[j]! = if j < q.length then q[j]! else b[j - q.length]! := by
    intro j
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split <;> rfl
  by_cases hkm : k < m
  · refine (hq k hkm).congr (fun i hi => ?_)
    have : k * n + i < m * n := by
      have h1 := Nat.mul_le_mul_right n (Nat.succ_le_of_lt hkm)
      rw [Nat.succ_mul] at h1; omega
    rw [get, if_pos (by omega)]
  · have : k = m := by omega
    subst this
    refine h.congr (fun i hi => ?_)
    rw [get, if_neg (by omega), show k * n + i - q.length = i by omega]

/-! ## `adjacent`, `shortcut` -/

theorem adjacent_sound (a b : Std.I32) (ha : 0 ≤ a.val) (ha' : a.val < 262144) (hb : 0 ≤ b.val)
    (hb' : b.val < 262144) (h : u2rs.reducer.adjacent a b = ok true) : Adj (dec a.val) (dec b.val) := by
  have hry : ∀ p : Std.I32, 0 ≤ p.val → u2rs.reducer.ry p ⦃ r => r.val = p.val / 64 % 64 ⦄ := by
    intro p hp
    unfold u2rs.reducer.ry u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp, Int.tmod_eq_emod_of_nonneg (by omega)]
  have hrz : ∀ p : Std.I32, 0 ≤ p.val → u2rs.reducer.rz p ⦃ r => r.val = p.val / 4096 ⦄ := by
    intro p hp
    unfold u2rs.reducer.rz u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp]; rfl
  unfold u2rs.reducer.adjacent at h
  obtain ⟨d, hd, h⟩ := bind_eq_ok h
  have hdv : d.val = |a.val - b.val| := by
    by_cases hab : a > b
    · rw [if_pos hab] at hd
      have hab' : a.val > b.val := by scalar_tac
      rw [isub hd, abs_of_nonneg (by omega)]
    · rw [if_neg hab] at hd
      have hab' : a.val ≤ b.val := by scalar_tac
      rw [isub hd, abs_of_nonpos (by omega)]; omega
  have key : (|a.val - b.val| = 1 ∧ a.val / 64 % 64 = b.val / 64 % 64 ∧ a.val / 4096 = b.val / 4096) ∨
      (|a.val - b.val| = 64 ∧ a.val / 4096 = b.val / 4096) ∨ |a.val - b.val| = 4096 := by
    by_cases h1 : d = 1#i32
    · rw [if_pos h1] at h
      have h1' : |a.val - b.val| = 1 := by rw [← hdv, h1]; rfl
      obtain ⟨y1, hy1, h⟩ := bind_eq_ok h
      obtain ⟨y2, hy2, h⟩ := bind_eq_ok h
      by_cases h2 : y1 = y2
      · rw [if_pos h2] at h
        obtain ⟨z1, hz1, h⟩ := bind_eq_ok h
        obtain ⟨z2, hz2, h⟩ := bind_eq_ok h
        have h3 : z1 = z2 := by simpa using h
        refine Or.inl ⟨h1', ?_, ?_⟩
        · rw [← ok_of_spec (hry a ha) hy1, ← ok_of_spec (hry b hb) hy2, h2]
        · rw [← ok_of_spec (hrz a ha) hz1, ← ok_of_spec (hrz b hb) hz2, h3]
      · rw [if_neg h2] at h; simp at h
    · rw [if_neg h1] at h
      by_cases h2 : d = u2rs.reducer.R
      · rw [if_pos h2] at h
        obtain ⟨z1, hz1, h⟩ := bind_eq_ok h
        obtain ⟨z2, hz2, h⟩ := bind_eq_ok h
        have h3 : z1 = z2 := by simpa using h
        refine Or.inr (Or.inl ⟨by rw [← hdv, h2]; unfold u2rs.reducer.R; rfl, ?_⟩)
        rw [← ok_of_spec (hrz a ha) hz1, ← ok_of_spec (hrz b hb) hz2, h3]
      · rw [if_neg h2] at h
        obtain ⟨r2, hr2, h⟩ := bind_eq_ok h
        have h3 : d = r2 := by simpa using h
        have hs : u2rs.reducer.R * u2rs.reducer.R ⦃ r => r.val = 4096 ⦄ := by
          unfold u2rs.reducer.R; step*
        exact Or.inr (Or.inr (by rw [← hdv, h3, ok_of_spec hs hr2]))
  unfold Adj dec
  try dsimp only
  rcases abs_cases (a.val - b.val) with ⟨e, _⟩ | ⟨e, _⟩ <;> rw [e] at key <;> omega

/-- what `shortcut = true` means: some chord across three steps is a lattice edge -/
def Chord (cur : Std.Array Std.I32 56#usize) (n : Nat) : Prop :=
  ∃ s < n, ∃ a b, cur.val[s % n]! = a ∧ cur.val[(s + 3) % n]! = b ∧ u2rs.reducer.adjacent a b = ok true

theorem index_ok (cur : Std.Array Std.I32 56#usize) (i : Std.Usize) (a : Std.I32)
    (h : Array.index_usize cur i = ok a) : i.val < 56 ∧ cur.val[i.val]! = a := by
  by_cases hi : i.val < 56
  · have hs : Array.index_usize cur i ⦃ r => r = cur.val[i.val]! ⦄ := by
      step as ⟨r, hr⟩
      rw [hr, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by simp; omega)]; rfl
    exact ⟨hi, (ok_of_spec hs h).symm⟩
  · exfalso
    unfold Array.index_usize at h
    split at h
    · simp at h
    · next x hx =>
      have : i.val < cur.val.length := (List.getElem?_eq_some_iff.mp (by simpa using hx)).1
      simp at this; omega

/-- the reducer's cyclic index `((s % n) + n) % n` -/
theorem wrap_ok (s ni i2 i3 i4 : Std.I32) (n : Nat) (hn : ni.val = n) (hn0 : 0 < n) (hn1 : n ≤ 56)
    (h2 : s % ni = ok i2) (h3 : i2 + ni = ok i3) (h4 : i3 % ni = ok i4) :
    (IScalar.hcast UScalarTy.Usize i4).val = (s.val % (n : Int)).toNat := by
  have r2 : s % ni ⦃ r => r.val = s.val.tmod ni.val ⦄ := by
    apply I32.rem_spec <;> scalar_tac
  have e2 : i2.val = s.val.tmod n := by rw [ok_of_spec r2 h2, hn]
  have b2 : -56 < i2.val ∧ i2.val < 56 := by
    have h1 := Int.tmod_lt_of_pos s.val (show (0 : Int) < n by omega)
    have h5 := Int.lt_tmod_of_pos s.val (show (0 : Int) < n by omega)
    omega
  have r3 : i2 + ni ⦃ r => r.val = i2.val + ni.val ⦄ := by apply I32.add_spec <;> scalar_tac
  have e3 : i3.val = i2.val + n := by rw [ok_of_spec r3 h3, hn]
  have r4 : i3 % ni ⦃ r => r.val = i3.val.tmod ni.val ⦄ := by apply I32.rem_spec <;> scalar_tac
  have h5 := Int.lt_tmod_of_pos s.val (show (0 : Int) < n by omega)
  have e4 : i4.val = s.val % (n : Int) := by
    rw [ok_of_spec r4 h4, hn, Int.tmod_eq_emod_of_nonneg (by omega), e3, e2, Int.add_emod_right,
      Int.tmod_def, Int.sub_mul_emod_self_left]
  have := Int.emod_nonneg s.val (show (n : Int) ≠ 0 by omega)
  have := Int.emod_lt_of_pos s.val (show (0 : Int) < n by omega)
  rw [U2rs.WalkDfs.i32_hcast_usize_val i4 (by omega), e4]

theorem shortcut_sound (cur : Std.Array Std.I32 56#usize) (i : Std.Usize) (ni : Std.I32) (n : Nat)
    (hn : ni.val = n) (hn0 : 0 < n) (hn1 : n ≤ 56) (hi : i.val < n)
    (h : u2rs.reducer.shortcut cur i ni = ok true) : Chord cur n := by
  unfold u2rs.reducer.shortcut at h
  obtain ⟨i1, hi1, h⟩ := bind_eq_ok h
  obtain ⟨s0, hs0, h⟩ := bind_eq_ok h
  have e1 : i1.val = (i.val : Int) := by
    have : i1 = UScalar.hcast IScalarTy.I32 i := by simpa [lift] using hi1.symm
    rw [this]; exact U2rs.WalkDfs.usize_hcast_i32_val i (by omega)
  have es0 : s0.val = i1.val - 3 := by
    exact isub hs0
  unfold u2rs.reducer.shortcut_loop at h
  refine loop_ok_inv (fun p => u2rs.reducer.shortcut_loop.body cur i ni p.1 p.2)
    (fun p => -3 ≤ p.2.val ∧ p.2.val ≤ 57 ∧ (p.1 = true → Chord cur n))
    (fun r => r = true → Chord cur n) ?_ (false, s0) true ⟨by (try dsimp only); omega, by (try dsimp only); omega,
      by simp⟩ h rfl
  rintro ⟨red, s⟩ cf ⟨hlo, hhi, hred⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.shortcut_loop.body at hb
  obtain ⟨j1, hj1, hb⟩ := bind_eq_ok hb
  have ej : j1.val = (i.val : Int) := by
    have : j1 = UScalar.hcast IScalarTy.I32 i := by simpa [lift] using hj1.symm
    rw [this]; exact U2rs.WalkDfs.usize_hcast_i32_val i (by omega)
  by_cases hsj : s <= j1
  swap
  · rw [if_neg hsj] at hb
    have : cf = done red := by simpa using hb.symm
    subst this; exact hred
  rw [if_pos hsj] at hb
  have hsj' : s.val ≤ j1.val := by scalar_tac
  cases red with
  | true =>
    have : cf = done true := by simpa using hb.symm
    subst this; exact hred
  | false =>
    simp only [Bool.false_eq_true, ite_false] at hb
    obtain ⟨i2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨i3, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨i4, h4, hb⟩ := bind_eq_ok hb
    obtain ⟨i5, h5, hb⟩ := bind_eq_ok hb
    obtain ⟨a, ha, hb⟩ := bind_eq_ok hb
    obtain ⟨i6, h6, hb⟩ := bind_eq_ok hb
    obtain ⟨i7, h7, hb⟩ := bind_eq_ok hb
    obtain ⟨i8, h8, hb⟩ := bind_eq_ok hb
    obtain ⟨i9, h9, hb⟩ := bind_eq_ok hb
    obtain ⟨i10, h10, hb⟩ := bind_eq_ok hb
    obtain ⟨b, hbv, hb⟩ := bind_eq_ok hb
    obtain ⟨b1, hb1, hb⟩ := bind_eq_ok hb
    obtain ⟨red1, hr1, hb⟩ := bind_eq_ok hb
    obtain ⟨s1, hs1, hb⟩ := bind_eq_ok hb
    have : cf = cont (red1, s1) := by simpa using hb.symm
    subst this
    have es1 : s1.val = s.val + 1 := by
      exact iadd hs1
    have e6 : i6.val = s.val + 3 := by
      exact iadd h6
    have e5 : i5 = IScalar.hcast UScalarTy.Usize i4 := by simpa [lift] using h5.symm
    have e10 : i10 = IScalar.hcast UScalarTy.Usize i9 := by simpa [lift] using h10.symm
    have w1 := wrap_ok s ni i2 i3 i4 n hn hn0 hn1 h2 h3 h4
    have w2 := wrap_ok i6 ni i7 i8 i9 n hn hn0 hn1 h7 h8 h9
    rw [← e5] at w1; rw [← e10, e6] at w2
    have ga := (index_ok _ _ _ ha).2
    have gb := (index_ok _ _ _ hbv).2
    try dsimp only
    refine ⟨by omega, by omega, fun ht => ?_⟩
    try dsimp only at ht
    subst ht
    cases b1 with
    | false => simp at hr1
    | true =>
      have hm0 := Int.emod_nonneg s.val (show (n : Int) ≠ 0 by omega)
      have hm1 := Int.emod_lt_of_pos s.val (show (0 : Int) < n by omega)
      have hlt : (s.val % (n : Int)).toNat < n := by
        generalize s.val % (n : Int) = m at hm0 hm1 ⊢; omega
      refine ⟨(s.val % (n : Int)).toNat, hlt, a, b, ?_, ?_, hb1⟩
      · rw [Nat.mod_eq_of_lt hlt, ← w1]; exact ga
      · have : ((s.val % (n : Int)).toNat + 3) % n = ((s.val + 3) % (n : Int)).toNat := by
          have hc : ((((s.val % (n : Int)).toNat + 3) % n : Nat) : Int) = (s.val + 3) % (n : Int) := by
            rw [Int.natCast_emod, Int.natCast_add, Int.toNat_of_nonneg hm0]
            exact Int.emod_add_emod _ _ _
          rw [← hc, Int.toNat_natCast]
        rw [this, ← w2]; exact gb

/-! ## The loops that touch `g` and the queue -/

/-- all points of `cur` are marked in `g` -/
def Marked (g : List Std.U8) (cur : Std.Array Std.I32 56#usize) (n : Nat) : Prop :=
  ∀ j < n, g[(cur.val[j]!).val.toNat]! ≠ 0#u8

theorem step_loop_ok (cur : Std.Array Std.I32 56#usize) (n : Std.Usize) (q q' : alloc.vec.Vec Std.I32)
    (h : u2rs.reducer.Reducer.step_loop q cur n 0#usize = ok q') :
    ∃ b : List Std.I32, q'.val = q.val ++ b ∧ b.length = n.val ∧ ∀ i < n.val, b[i]! = cur.val[i]! := by
  unfold u2rs.reducer.Reducer.step_loop at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.step_loop.body cur n p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ ∃ b : List Std.I32, p.1.val = q.val ++ b ∧ b.length = p.2.val ∧
      ∀ i < p.2.val, b[i]! = cur.val[i]!)
    (fun r => ∃ b : List Std.I32, r.val = q.val ++ b ∧ b.length = n.val ∧ ∀ i < n.val, b[i]! = cur.val[i]!)
    ?_ (q, 0#usize) q' ⟨by simp, [], by simp, by simp, by simp⟩ h
  rintro ⟨v, k⟩ cf ⟨hk, b, hv, hl, hb⟩ hbody
  try dsimp only at *
  unfold u2rs.reducer.Reducer.step_loop.body at hbody
  by_cases hkn : k < n
  · rw [if_pos hkn] at hbody
    have hkn' : k.val < n.val := hkn
    obtain ⟨x, hx, hbody⟩ := bind_eq_ok hbody
    obtain ⟨v1, hv1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
    have : cf = cont (v1, k1) := by simpa using hbody.symm
    subst this
    have hx' := (index_ok _ _ _ hx).2
    have ev : v1.val = v.val ++ [x] := by
      unfold alloc.vec.Vec.push at hv1
      try dsimp only at hv1
      split at hv1
      · cases ok_inj hv1; simp
      · simp at hv1
    have ek : k1.val = k.val + 1 := by
      exact uadd hk1
    refine ⟨by (try dsimp only); omega, b ++ [x], by (try dsimp only); rw [ev, hv, List.append_assoc], by simp; omega,
      fun i hi => ?_⟩
    try dsimp only at hi
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split
    · next h =>
      have := hb i (by (try dsimp only); omega)
      simpa only [List.getElem!_eq_getElem?_getD] using this
    · have : i = k.val := by omega
      subst this
      rw [show k.val - b.length = 0 by omega]
      simp only [List.getElem!_eq_getElem?_getD] at hx' ⊢
      simpa using hx'.symm
  · rw [if_neg hkn] at hbody
    have : cf = done v := by simpa using hbody.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hl hb ⊢
    exact ⟨b, hv, by omega, fun i hi => hb i (by omega)⟩

theorem clear_g_q (self s' : u2rs.reducer.Reducer) (cur : Std.Array Std.I32 56#usize) (n : Std.Usize)
    (h : u2rs.reducer.Reducer.clear_g self cur n = ok s') : s'.q = self.q := by
  unfold u2rs.reducer.Reducer.clear_g u2rs.reducer.Reducer.clear_g_loop at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.clear_g_loop.body cur n p.1 p.2)
    (fun p => p.1.q = self.q) (fun r => r.q = self.q) ?_ (self, 0#usize) s' rfl h
  rintro ⟨r, k⟩ cf hI hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.clear_g_loop.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨⟨_, _⟩, _, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, _, hb⟩ := bind_eq_ok hb
    have := (ok_inj hb).symm
    subst this; exact hI
  · rw [if_neg hkn] at hb
    have : cf = done r := by simpa using hb.symm
    subst this; exact hI

theorem insert_fields (self : u2rs.reducer.Reducer) (h : Std.U64) (b : Bool) (s' : u2rs.reducer.Reducer)
    (hok : u2rs.reducer.Reducer.insert self h = ok (b, s')) : s'.q = self.q ∧ s'.g = self.g := by
  unfold u2rs.reducer.Reducer.insert at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨_, _, _, _⟩, _, hok⟩ := bind_eq_ok hok
  have := Prod.mk.inj (ok_inj hok)
  rw [← this.2]; exact ⟨rfl, rfl⟩

theorem update_val {α : Type} {n : Std.Usize} (a a' : Std.Array α n) (i : Std.Usize) (x : α)
    (h : Array.update a i x = ok a') : i.val < n.val ∧ a'.val = a.val.set i.val x := by
  unfold Array.update at h
  split at h
  · simp at h
  · next y hy =>
    have : i.val < a.val.length := (List.getElem?_eq_some_iff.mp (by simpa using hy)).1
    simp at this
    cases ok_inj h
    exact ⟨this, by simp⟩

theorem get_set_list {α : Type} [Inhabited α] (l : List α) (i t : Nat) (x : α) (hi : i < l.length) :
    (l.set i x)[t]! = if t = i then x else l[t]! := by
  simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set]
  split
  · next h => subst h; simp [hi]
  · next h => rw [if_neg (Ne.symm h)]

/-! ## One neutral move -/

/-- the cell of a flipped corner: the integer `p + nx - c` is the point `dec p + dec nx - dec c` -/
theorem dec_flip {p c nx w : Int} (hc : Inner (dec c)) (h1 : Adj (dec p) (dec c)) (h2 : Adj (dec c) (dec nx))
    (hw : w = p + nx - c) : dec w = dec p + dec nx - dec c ∧ 0 ≤ w ∧ w < 262144 := by
  have e : enc (dec p + dec nx - dec c) = w := by
    have a := enc_dec p; have b := enc_dec nx; have d := enc_dec c
    unfold enc at a b d ⊢; simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z]; omega
  unfold Inner at hc
  unfold Adj at h1 h2
  have b1 : 0 ≤ (dec p + dec nx - dec c).x ∧ (dec p + dec nx - dec c).x < 64 ∧
      0 ≤ (dec p + dec nx - dec c).y ∧ (dec p + dec nx - dec c).y < 64 ∧
      0 ≤ (dec p + dec nx - dec c).z ∧ (dec p + dec nx - dec c).z < 64 := by
    simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z]; omega
  refine ⟨?_, ?_⟩
  · rw [← e]; exact dec_enc _ b1.1 b1.2.1 b1.2.2.1 b1.2.2.2.1
  · rw [← e]; unfold enc; omega

theorem interior_sound (p : Std.I32) (hp : 0 ≤ p.val) (h : u2rs.reducer.interior p = ok true) :
    Inner (dec p.val) := by
  have hrx : u2rs.reducer.rx p ⦃ r => r.val = p.val % 64 ⦄ := by
    unfold u2rs.reducer.rx u2rs.reducer.R
    step as ⟨j, hj⟩
    rw [hj, Int.tmod_eq_emod_of_nonneg hp]
    try rfl
  have hry : u2rs.reducer.ry p ⦃ r => r.val = p.val / 64 % 64 ⦄ := by
    unfold u2rs.reducer.ry u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp, Int.tmod_eq_emod_of_nonneg (by omega)]
  have hrz : u2rs.reducer.rz p ⦃ r => r.val = p.val / 4096 ⦄ := by
    unfold u2rs.reducer.rz u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp]; rfl
  unfold u2rs.reducer.interior at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have ex := ok_of_spec hrx hx
  have ey := ok_of_spec hry hy
  have ez := ok_of_spec hrz hz
  by_cases h1 : x > 1#i32
  swap
  · rw [if_neg h1] at h; simp at h
  by_cases h2 : y > 1#i32
  swap
  · rw [if_pos h1, if_neg h2] at h; simp at h
  by_cases h3 : z > 1#i32
  swap
  · rw [if_pos h1, if_pos h2, if_neg h3] at h; simp at h
  rw [if_pos h1, if_pos h2, if_pos h3] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have em : m.val = 62 := by
    have hs : u2rs.reducer.R - 2#i32 ⦃ r => r.val = 62 ⦄ := by unfold u2rs.reducer.R; step*
    have := ok_of_spec hs hm
    exact this
  by_cases h4 : x < m
  swap
  · rw [if_neg h4] at h; simp at h
  by_cases h5 : y < m
  swap
  · rw [if_pos h4, if_neg h5] at h; simp at h
  rw [if_pos h4, if_pos h5] at h
  have h6 : z < m := by simpa using h
  have : 1 < x.val := by scalar_tac
  have : 1 < y.val := by scalar_tac
  have : 1 < z.val := by scalar_tac
  have : x.val < m.val := by scalar_tac
  have : y.val < m.val := by scalar_tac
  have : z.val < m.val := by scalar_tac
  unfold Inner dec; try dsimp only; omega

/-- one move: the answer is never 1; if it is 0 then `cur` and the marks are unchanged and the queue is good -/
theorem step_sound (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (self : u2rs.reducer.Reducer) (cur : Std.Array Std.I32 56#usize)
    (i : Std.Usize) (hi : i.val < n.val) (limit : Std.I32)
    (hP : PB w n.val (fun j => (cur.val[j]!).val)) (hM : Marked self.g.val cur n.val)
    (hQ : QOK w n.val self.q.val)
    {r : Std.I32} {self' : u2rs.reducer.Reducer} {cur' : Std.Array Std.I32 56#usize}
    (h : u2rs.reducer.Reducer.step self cur n i limit = ok (r, self', cur')) :
    r ≠ 1#i32 ∧ (r = 0#i32 → (∀ j < n.val, cur'.val[j]! = cur.val[j]!) ∧ self'.g = self.g ∧
      QOK w n.val self'.q.val) := by
  have same : ∀ {r' : Std.I32} {s' : u2rs.reducer.Reducer} {c' : Std.Array Std.I32 56#usize},
      (ok (0#i32, self, cur) : Result _) = ok (r', s', c') →
      r' ≠ 1#i32 ∧ (r' = 0#i32 → (∀ j < n.val, c'.val[j]! = cur.val[j]!) ∧ s'.g = self.g ∧
        QOK w n.val s'.q.val) := by
    intro r' s' c' he
    have h := ok_inj he
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by decide, fun _ => ⟨fun _ _ => rfl, rfl, hQ⟩⟩
  unfold u2rs.reducer.Reducer.step at h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  obtain ⟨i1, h1, h⟩ := bind_eq_ok h
  obtain ⟨i2, h2, h⟩ := bind_eq_ok h
  obtain ⟨i3, h3, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨i4, h4, h⟩ := bind_eq_ok h
  obtain ⟨i5, h5, h⟩ := bind_eq_ok h
  obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
  obtain ⟨i6, h6, h⟩ := bind_eq_ok h
  obtain ⟨i7, h7, h⟩ := bind_eq_ok h
  have eni : ni.val = (n.val : Int) := by
    have : ni = UScalar.hcast IScalarTy.I32 n := by simpa [lift] using hni.symm
    rw [this]; exact U2rs.WalkDfs.usize_hcast_i32_val n (by omega)
  have e1 : i1.val = i.val + n.val := by
    exact uadd h1
  have e2 : i2.val = i.val + n.val - 1 := by
    have h' := (usub h2).1
    have h1' : (1#usize).val = 1 := by rfl
    omega
  have e3 : i3.val = (i.val + n.val - 1) % n.val := by
    have hs : i2 % n ⦃ r => r.val = i2.val % n.val ⦄ := by
      step as ⟨r, hr⟩
      exact hr
    rw [ok_of_spec hs h3, e2]
  have e4 : i4.val = i.val + 1 := by
    exact uadd h4
  have e5 : i5.val = (i.val + 1) % n.val := by
    have hs : i4 % n ⦃ r => r.val = i4.val % n.val ⦄ := by
      step as ⟨r, hr⟩
      exact hr
    rw [ok_of_spec hs h5, e4]
  have gp : cur.val[(i.val + n.val - 1) % n.val]! = p := by rw [← e3]; exact (index_ok _ _ _ hp).2
  have gc : cur.val[i.val]! = c := (index_ok _ _ _ hc).2
  have gnx : cur.val[(i.val + 1) % n.val]! = nx := by rw [← e5]; exact (index_ok _ _ _ hnx).2
  have hmp : (i.val + n.val - 1) % n.val < n.val := Nat.mod_lt _ (by omega)
  have hmn : (i.val + 1) % n.val < n.val := Nat.mod_lt _ (by omega)
  have Ic : Inner (dec c.val) := by have := hP.2 i.val hi; simpa only [gc] using this
  have Ip : Inner (dec p.val) := by have := hP.2 _ hmp; simpa only [gp] using this
  have Inx : Inner (dec nx.val) := by have := hP.2 _ hmn; simpa only [gnx] using this
  have bc := inner_nonneg Ic
  have bp := inner_nonneg Ip
  have bn := inner_nonneg Inx
  have e6 : i6.val = nx.val - c.val := by
    exact isub h6
  have e7 : i7.val = c.val - p.val := by
    exact isub h7
  by_cases hstr : i6 = i7
  · rw [if_pos hstr] at h; exact same h
  rw [if_neg hstr] at h
  obtain ⟨i8, h8, h⟩ := bind_eq_ok h
  obtain ⟨wc, h9, h⟩ := bind_eq_ok h
  obtain ⟨i9, h10, h⟩ := bind_eq_ok h
  obtain ⟨gw, h11, h⟩ := bind_eq_ok h
  have e8 : i8.val = p.val + nx.val := by
    exact iadd h8
  have ew : wc.val = p.val + nx.val - c.val := by
    rw [isub h9, e8]
  by_cases hocc : (gw != 0#u8) = true
  · rw [if_pos hocc] at h; exact same h
  rw [if_neg hocc] at h
  have hgw : gw = 0#u8 := UScalar.eq_of_val_eq (by simpa using hocc)
  obtain ⟨bint, h12, h⟩ := bind_eq_ok h
  cases bint with
  | false => exact same (by simpa using h)
  | true =>
  simp only [if_true] at h
  obtain ⟨cur1, h13, h⟩ := bind_eq_ok h
  obtain ⟨red, h14, h⟩ := bind_eq_ok h
  -- the flipped corner
  have hadj1 : Adj (dec p.val) (dec c.val) := by
    have := poly_adj hP.1 _ hmp
    have e : ((i.val + n.val - 1) % n.val + 1) % n.val = i.val := by
      rw [Nat.mod_add_mod, show i.val + n.val - 1 + 1 = i.val + n.val by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    simpa only [e, gp, gc] using this
  have hadj2 : Adj (dec c.val) (dec nx.val) := by
    have := poly_adj hP.1 i.val hi
    simpa only [gc, gnx] using this
  obtain ⟨hdw, hw0, hw1⟩ := dec_flip Ic hadj1 hadj2 ew
  have hIw : Inner (dec wc.val) := interior_sound wc hw0 h12
  obtain ⟨_, ecur1⟩ := update_val _ _ _ _ h13
  have gcur1 : ∀ j, cur1.val[j]! = if j = i.val then wc else cur.val[j]! := by
    intro j; rw [ecur1, get_set_list _ _ _ _ (by simp; omega)]
  have hfree : ∀ j < n.val, dec (cur.val[j]!).val ≠ dec wc.val := by
    intro j hj he
    have hv : (cur.val[j]!).val = wc.val := by
      have := congrArg enc he; rwa [enc_dec, enc_dec] at this
    apply hM j hj
    have hg : self.g.val[i9.val]! = gw := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self.g i9 = ok gw := h11
      rw [alloc.vec.Vec.index_slice_index] at hs
      unfold alloc.vec.Vec.index_usize at hs
      split at hs
      · simp at hs
      · next x hx =>
        cases ok_inj hs
        rw [List.getElem!_eq_getElem?_getD]
        have : self.g.val[i9.val]? = some gw := by simpa using hx
        rw [this]; rfl
    have ei9 : i9.val = wc.val.toNat := by
      have : i9 = IScalar.hcast UScalarTy.Usize wc := by simpa [lift] using h10.symm
      rw [this]; exact U2rs.WalkDfs.i32_hcast_usize_val wc hw0
    rw [hv, ← ei9, hg, hgw]
  have hcorner : dec (cur.val[(i.val + 1) % n.val]!).val - dec (cur.val[i.val]!).val ≠
      dec (cur.val[i.val]!).val - dec (cur.val[(i.val + n.val - 1) % n.val]!).val := by
    rw [gp, gc, gnx]
    intro he
    apply hstr
    have a := enc_dec p.val; have b := enc_dec nx.val; have d := enc_dec c.val
    have hx := congrArg V3.x he; have hy := congrArg V3.y he; have hz := congrArg V3.z he
    simp only [V3.sub_x, V3.sub_y, V3.sub_z] at hx hy hz
    unfold enc at a b d
    apply IScalar.eq_of_val_eq
    omega
  have hflip := poly_flip hP.1 (by omega) i.val hi hcorner (dec wc.val) (by simp only [gp, gc, gnx]; exact hdw) hfree
  have hP1 : PB w n.val (fun j => (cur1.val[j]!).val) := by
    refine ⟨hflip.congr (fun j _ => ?_), fun j hj => ?_⟩
    · try dsimp only; rw [gcur1]; split <;> rfl
    · try dsimp only; rw [gcur1]; split
      · exact hIw
      · exact hP.2 j hj
  cases red with
  | true =>
    exfalso
    obtain ⟨s, hs, a, b, ha, hb, hab⟩ := shortcut_sound cur1 i ni n.val eni (by omega) hn' hi h14
    have Ia := hP1.2 _ (Nat.mod_lt s (show 0 < n.val by omega))
    have Ib := hP1.2 _ (Nat.mod_lt (s + 3) (show 0 < n.val by omega))
    try dsimp only at Ia Ib
    rw [ha] at Ia; rw [hb] at Ib
    have ba := inner_nonneg Ia
    have bb := inner_nonneg Ib
    have hA := adjacent_sound a b ba.1 ba.2 bb.1 bb.2 hab
    refine no_shortcut hP1.1 hw hirr hn s ?_
    simpa only [ha, hb] using hA
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨sl, _, h⟩ := bind_eq_ok h
    obtain ⟨hh, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨b1, self1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨hq1, hg1⟩ := insert_fields _ _ _ _ hins
    have restore : ∀ cur2, Array.update cur1 i c = ok cur2 → ∀ j < n.val, cur2.val[j]! = cur.val[j]! := by
      intro cur2 hu j _
      obtain ⟨_, e⟩ := update_val _ _ _ _ hu
      rw [e, get_set_list _ _ _ _ (by simp; omega)]
      split
      · next h => rw [h, gc]
      · next h => rw [gcur1, if_neg h]
    try dsimp only at h
    cases b1 with
    | false =>
      try simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨cur2, hu, h⟩ := bind_eq_ok h
      have h := ok_inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by decide, fun _ => ⟨restore _ hu, hg1, by rw [hq1]; exact hQ⟩⟩
    | true =>
      try simp only [if_true] at h
      obtain ⟨i11, _, h⟩ := bind_eq_ok h
      by_cases hlim : i11 > limit
      · rw [if_pos hlim] at h
        obtain ⟨cur2, _, h⟩ := bind_eq_ok h
        obtain ⟨self2, _, h⟩ := bind_eq_ok h
        have h := ok_inj h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by decide, fun h0 => ?_⟩
        exact absurd h0 (by decide)
      · rw [if_neg hlim] at h
        obtain ⟨q', hq', h⟩ := bind_eq_ok h
        obtain ⟨cur2, hu, h⟩ := bind_eq_ok h
        have h := ok_inj h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨b, eq, hbl, hbv⟩ := step_loop_ok _ _ _ _ hq'
        refine ⟨by decide, fun _ => ⟨restore _ hu, hg1, ?_⟩⟩
        show QOK w n.val q'.val
        rw [eq, hq1]
        exact hQ.append hbl (hP1.congr (fun j hj => by rw [hbv j hj]))

/-! ## The breadth-first search -/

theorem copy_block (q : alloc.vec.Vec Std.I32) (n head : Std.Usize) (cur cur' : Std.Array Std.I32 56#usize)
    (h : u2rs.reducer.Reducer.reducible_loop1_loop0 q n head cur 0#usize = ok cur') :
    ∀ i < n.val, cur'.val[i]! = q.val[head.val * n.val + i]! := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop0 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop0.body q n head p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ ∀ i < p.2.val, p.1.val[i]! = q.val[head.val * n.val + i]!)
    (fun r => ∀ i < n.val, r.val[i]! = q.val[head.val * n.val + i]!)
    ?_ (cur, 0#usize) cur' ⟨by simp, by simp⟩ h
  rintro ⟨a, k⟩ cf ⟨hk, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop1_loop0.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x1, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨x2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨x, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨a1, h4, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (a1, k1) := by simpa using hb.symm
    subst this
    have e1 : x1.val = head.val * n.val := by
      exact umul h1
    have e2 : x2.val = x1.val + k.val := by
      exact uadd h2
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : q.val[x2.val]! = x := by
      rw [alloc.vec.Vec.index_slice_index] at h3
      unfold alloc.vec.Vec.index_usize at h3
      split at h3
      · simp at h3
      · next y hy =>
        cases ok_inj h3
        rw [List.getElem!_eq_getElem?_getD]
        have : q.val[x2.val]? = some x := by simpa using hy
        rw [this]; rfl
    obtain ⟨hk56, ea⟩ := update_val _ _ _ _ h4
    refine ⟨by (try dsimp only); omega, fun i hi => ?_⟩
    try dsimp only at hi ⊢
    rw [ea, get_set_list _ _ _ _ (by simp; scalar_tac)]
    split
    · next h => rw [h, ← gx, e2, e1]
    · exact hI i (by (try dsimp only); omega)
  · rw [if_neg hkn] at hb
    have : cf = done a := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hI ⊢
    exact fun i hi => hI i (by omega)

theorem mark_block (g g' : alloc.vec.Vec Std.U8) (n : Std.Usize) (cur : Std.Array Std.I32 56#usize)
    (hcur : ∀ j < n.val, 0 ≤ (cur.val[j]!).val)
    (h : u2rs.reducer.Reducer.reducible_loop1_loop1 g n cur 0#usize = ok g') :
    Marked g'.val cur n.val := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop1 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop1.body n cur p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ Marked p.1.val cur p.2.val)
    (fun r => Marked r.val cur n.val)
    ?_ (g, 0#usize) g' ⟨by simp, fun _ h => by simp at h⟩ h
  rintro ⟨v, k⟩ cf ⟨hk, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop1_loop1.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨x2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨⟨old, back⟩, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (back 1#u8, k1) := by simpa using hb.symm
    subst this
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : cur.val[k.val]! = x := (index_ok _ _ _ h1).2
    have e2 : x2.val = x.val.toNat := by
      have : x2 = IScalar.hcast UScalarTy.Usize x := by simpa [lift] using h2.symm
      rw [this]
      exact U2rs.WalkDfs.i32_hcast_usize_val x (by rw [← gx]; exact hcur _ hkn')
    rw [alloc.vec.Vec.index_mut_slice_index] at h3
    unfold alloc.vec.Vec.index_mut_usize at h3
    obtain ⟨y, hy, h3⟩ := bind_eq_ok h3
    have hback := (Prod.mk.inj (ok_inj h3)).2
    have hlt : x2.val < v.val.length := by
      unfold alloc.vec.Vec.index_usize at hy
      split at hy
      · simp at hy
      · next z hz =>
        have hz' : v.val[x2.val]? = some z := by simpa using hz
        exact (List.getElem?_eq_some_iff.mp hz').1
    have ev : (back 1#u8).val = v.val.set x2.val 1#u8 := by
      rw [← hback]; simp [alloc.vec.Vec.set]
    refine ⟨by (try dsimp only); omega, fun j hj => ?_⟩
    try dsimp only at hj ⊢
    rw [ev, get_set_list _ _ _ _ hlt]
    split
    · decide
    · next h =>
      by_cases hjk : j = k.val
      · exact absurd (by rw [hjk, gx, e2]) h
      · exact hI j (by (try dsimp only); omega)
  · rw [if_neg hkn] at hb
    have : cf = done v := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hI ⊢
    exact fun j hj => hI j (by omega)

theorem expand_block (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (limit : Std.I32) (self : u2rs.reducer.Reducer)
    (cur : Std.Array Std.I32 56#usize)
    (hP : PB w n.val (fun j => (cur.val[j]!).val)) (hM : Marked self.g.val cur n.val)
    (hQ : QOK w n.val self.q.val)
    {self' : u2rs.reducer.Reducer} {cur' : Std.Array Std.I32 56#usize} {res : Std.I32}
    (h : u2rs.reducer.Reducer.reducible_loop1_loop2 self n limit cur 0#i32 0#usize = ok (self', cur', res)) :
    res ≠ 1#i32 ∧ (res = 0#i32 → QOK w n.val self'.q.val) := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop2 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop2.body n limit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.2.1 ≠ 1#i32 ∧ (p.2.2.1 = 0#i32 → (∀ j < n.val, p.2.1.val[j]! = cur.val[j]!) ∧
      p.1.g = self.g ∧ QOK w n.val p.1.q.val))
    (fun r => r.2.2 ≠ 1#i32 ∧ (r.2.2 = 0#i32 → QOK w n.val r.1.q.val))
    ?_ (self, cur, 0#i32, 0#usize) (self', cur', res) ⟨show (0#i32 : Std.I32) ≠ 1#i32 by decide,
      fun _ => ⟨fun _ _ => rfl, rfl, hQ⟩⟩ h
  rintro ⟨s, c, r, i⟩ cf ⟨hr, hI⟩ hb
  try dsimp only at *
  try dsimp only at hr hI
  unfold u2rs.reducer.Reducer.reducible_loop1_loop2.body at hb
  by_cases hin : i < n
  · rw [if_pos hin] at hb
    have hin' : i.val < n.val := hin
    by_cases h0 : r = 0#i32
    · rw [if_pos h0] at hb
      obtain ⟨⟨r1, s1, c1⟩, hstep, hb⟩ := bind_eq_ok hb
      obtain ⟨i1, _, hb⟩ := bind_eq_ok hb
      have : cf = cont (s1, c1, r1, i1) := by simpa using hb.symm
      subst this
      obtain ⟨hc, hg, hq⟩ := hI h0
      have hPc : PB w n.val (fun j => (c.val[j]!).val) := hP.congr (fun j hj => by rw [hc j hj])
      have hMc : Marked s.g.val c n.val := fun j hj => by rw [hg, hc j hj]; exact hM j hj
      have := step_sound w n hw hirr hn hn' s c i hin' limit hPc hMc hq hstep
      refine ⟨this.1, fun h1 => ?_⟩
      obtain ⟨a, b, d⟩ := this.2 h1
      exact ⟨fun j hj => (a j hj).trans (hc j hj), b.trans hg, d⟩
    · rw [if_neg h0] at hb
      have hcf : cf = done (s, c, r) := by simpa using hb.symm
      subst hcf
      exact ⟨hr, fun h0 => (hI h0).2.2⟩
  · rw [if_neg hin] at hb
    have hcf : cf = done (s, c, r) := by simpa using hb.symm
    subst hcf
    exact ⟨hr, fun h0 => (hI h0).2.2⟩

theorem bfs_sound (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (limit : Std.I32) (self : u2rs.reducer.Reducer) (head : Std.Usize)
    (cur : Std.Array Std.I32 56#usize) (hQ : QOK w n.val self.q.val)
    {res : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible_loop1 self n limit head cur 0#i32 = ok (res, self')) :
    res ≠ 1#i32 := by
  unfold u2rs.reducer.Reducer.reducible_loop1 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1.body n limit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.2.2 ≠ 1#i32 ∧ (p.2.2.2 = 0#i32 → QOK w n.val p.1.q.val))
    (fun r => r.1 ≠ 1#i32)
    ?_ (self, head, cur, 0#i32) (res, self') ⟨show (0#i32 : Std.I32) ≠ 1#i32 by decide, fun _ => hQ⟩ h
  rintro ⟨s, hd, c, r⟩ cf ⟨hr, hI⟩ hb
  try dsimp only at *
  try dsimp only at hr hI
  unfold u2rs.reducer.Reducer.reducible_loop1.body at hb
  by_cases h0 : r = 0#i32
  swap
  · rw [if_neg h0] at hb
    have hcf : cf = done (r, s) := by simpa using hb.symm
    subst hcf
    exact hr
  rw [if_pos h0] at hb
  obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
  try dsimp only at hb
  by_cases hlt : x < alloc.vec.Vec.len s.q
  swap
  · rw [if_neg hlt] at hb
    have hcf : cf = done (r, s) := by simpa using hb.symm
    subst hcf
    exact hr
  rw [if_pos hlt] at hb
  obtain ⟨c1, hc1, hb⟩ := bind_eq_ok hb
  obtain ⟨hd1, _, hb⟩ := bind_eq_ok hb
  obtain ⟨g1, hg1, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨s1, c2, r1⟩, hex, hb⟩ := bind_eq_ok hb
  have hq := hI h0
  -- the block read is one of the queue
  have hP1 : PB w n.val (fun j => (c1.val[j]!).val) := by
    obtain ⟨m, hl, hblk⟩ := hq
    have ex : x.val = hd.val * n.val := by
      exact umul hx
    have hlt' : x.val < s.q.val.length := by
      have : x.val < (alloc.vec.Vec.len s.q).val := hlt
      simpa [alloc.vec.Vec.len] using this
    have hm : hd.val < m := by
      rw [ex, hl] at hlt'
      exact Nat.lt_of_mul_lt_mul_right hlt'
    exact (hblk _ hm).congr (fun j hj => by rw [copy_block _ _ _ _ _ hc1 j hj])
  have hM1 : Marked g1.val c1 n.val :=
    mark_block _ _ _ _ (fun j hj => (inner_nonneg (hP1.2 j hj)).1) hg1
  rw [h0] at hex
  have := expand_block w n hw hirr hn hn' limit { s with g := g1 } c1 hP1 hM1 hq hex
  replace hb : (if r1 = 0#i32 then (do
        let self2 ← u2rs.reducer.Reducer.clear_g s1 c2 n
        ok (cont (self2, hd1, c2, r1)))
      else ok (cont (s1, hd1, c2, r1))) = ok cf := hb
  by_cases h1 : r1 = 0#i32
  · rw [if_pos h1] at hb
    obtain ⟨s2, hcl, hb⟩ := bind_eq_ok hb
    have : cf = cont (s2, hd1, c2, r1) := by simpa using hb.symm
    subst this
    refine ⟨this.1, fun _ => ?_⟩
    show QOK w n.val s2.q.val
    rw [clear_g_q _ _ _ _ hcl]; exact this.2 h1
  · rw [if_neg h1] at hb
    have : cf = cont (s1, hd1, c2, r1) := by simpa using hb.symm
    subst this
    exact ⟨this.1, fun h => absurd h h1⟩

/-! ## `Reducer::reducible` -/

theorem push_loop (v0 : Slice Std.I32) (n : Std.Usize) (v v' : alloc.vec.Vec Std.I32) (hv : v.val = [])
    (h : u2rs.reducer.Reducer.reducible_loop0 v v0 n 0#usize = ok v') :
    v'.val.length = n.val ∧ ∀ i < n.val, v'.val[i]! = v0.val[i]! := by
  unfold u2rs.reducer.Reducer.reducible_loop0 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop0.body v0 n p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.length = p.2.val ∧ ∀ i < p.2.val, p.1.val[i]! = v0.val[i]!)
    (fun r => r.val.length = n.val ∧ ∀ i < n.val, r.val[i]! = v0.val[i]!)
    ?_ (v, 0#usize) v' ⟨by simp, by simp [hv], by simp⟩ h
  rintro ⟨a, k⟩ cf ⟨hk, hl, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop0.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨a1, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (a1, k1) := by simpa using hb.symm
    subst this
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : v0.val[k.val]! = x := by
      unfold Slice.index_usize at h1
      split at h1
      · simp at h1
      · next y hy =>
        cases ok_inj h1
        rw [List.getElem!_eq_getElem?_getD]
        have : v0.val[k.val]? = some x := by simpa using hy
        rw [this]; rfl
    have ea : a1.val = a.val ++ [x] := by
      unfold alloc.vec.Vec.push at h2
      try dsimp only at h2
      split at h2
      · cases ok_inj h2; simp
      · simp at h2
    try dsimp only at hl hI
    refine ⟨by (try dsimp only); omega, by (try dsimp only); rw [ea]; simp; omega, fun i hi => ?_⟩
    try dsimp only at hi ⊢
    rw [ea]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split
    · simpa only [List.getElem!_eq_getElem?_getD] using hI i (by omega)
    · have : i = k.val := by omega
      subst this
      rw [show k.val - a.val.length = 0 by omega]
      simp only [List.getElem!_eq_getElem?_getD] at gx ⊢
      simpa using gx.symm
  · rw [if_neg hkn] at hb
    have : cf = done a := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hl hI ⊢
    exact ⟨by omega, fun i hi => hI i (by omega)⟩

/-- **the leaf reducer never drops an irreducible word**: if the `n` points handed over are the vertices of
`w`, translated by `base` into the inner cells, and no move of `Reach` shortens `w`, then `reducible` does not
answer 1. -/
theorem reducible_ne_one (w : List Nat) (hpoly : IsPolygon w) (hirr : Irred w) (n : Std.Usize)
    (hw : w.length = n.val) (hn : 6 ≤ n.val) (hn' : n.val ≤ 56)
    (v0 : Slice Std.I32) (base : V3) (hbox : ∀ i < n.val, Inner (base + vtx w i))
    (hv0 : ∀ i < n.val, (v0.val[i]!).val = enc (base + vtx w i))
    (self : u2rs.reducer.Reducer) (limit : Std.I32) {r : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible self v0 n limit = ok (r, self')) : r ≠ 1#i32 := by
  have hdec : ∀ i < n.val, dec (v0.val[i]!).val = base + vtx w i := by
    intro i hi
    have := hbox i hi; unfold Inner at this
    rw [hv0 i hi, dec_enc _ (by omega) (by omega) (by omega) (by omega)]
  have hP : PB w n.val (fun i => (v0.val[i]!).val) := by
    refine ⟨⟨fun i hi j hj hij => ?_, w, base, ⟨Reach.refl, hw, hpoly.2.2.1, hpoly.2.1⟩, hdec⟩,
      fun i hi => by (try dsimp only); rw [hdec i hi]; exact hbox i hi⟩
    try dsimp only at hij
    rw [hdec i hi, hdec j hj] at hij
    have he : vtx w i = vtx w j := by
      have hx := congrArg V3.x hij; have hy := congrArg V3.y hij; have hz := congrArg V3.z hij
      simp only [V3.add_x, V3.add_y, V3.add_z] at hx hy hz
      apply V3.ext' <;> omega
    have hnd := hpoly.2.2.2
    have hil : i < (vset w).length := by rw [length_vset]; omega
    have hjl : j < (vset w).length := by rw [length_vset]; omega
    exact (List.Nodup.getElem_inj_iff hnd (hi := hil) (hj := hjl)).mp
      (by rw [vset_getElem w i hil, vset_getElem w j hjl]; exact he)
  unfold u2rs.reducer.Reducer.reducible at h
  obtain ⟨self1, _, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨h0, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, self2⟩, hins, h⟩ := bind_eq_ok h
  have hve : v.val = [] := by
    have : v = alloc.vec.Vec.new Std.I32 := by
      unfold alloc.vec.Vec.clear at hv
      exact (ok_inj hv).symm
    rw [this]; rfl
  obtain ⟨hl, hg⟩ := push_loop _ _ _ _ hve hv1
  obtain ⟨hq2, _⟩ := insert_fields _ _ _ _ hins
  refine bfs_sound w n hw hirr hn hn' limit self2 _ _ ?_ h
  rw [hq2]
  show QOK w n.val v1.val
  refine ⟨1, by omega, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst this
  refine hP.congr (fun i hi => ?_)
  rw [Nat.zero_mul, Nat.zero_add, hg i hi]

/-! ## The leaf's input -/

/-- a closed word of length `n <= 56` stays within 28 of its start in every coordinate -/
theorem vtx_bound (w : List Nat) (h6 : ∀ d ∈ w, d < 6) (hc : vtx w w.length = 0) (hn : w.length ≤ 56)
    (i : Nat) (hi : i < w.length) :
    (vtx w i).x.natAbs ≤ 28 ∧ (vtx w i).y.natAbs ≤ 28 ∧ (vtx w i).z.natAbs ≤ 28 := by
  have step : ∀ j < w.length, Adj (vtx w j) (vtx w (j + 1)) := by
    intro j hj
    rw [vtx_succ w j hj]; exact unit_adj (dir_lt w h6 j hj)
  have fwd : ∀ j ≤ w.length, (vtx w j).x.natAbs ≤ j ∧ (vtx w j).y.natAbs ≤ j ∧ (vtx w j).z.natAbs ≤ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := step j (by omega); unfold Adj at this; omega
  have bwd : ∀ k ≤ w.length, (vtx w (w.length - k)).x.natAbs ≤ k ∧ (vtx w (w.length - k)).y.natAbs ≤ k ∧
      (vtx w (w.length - k)).z.natAbs ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp [hc]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have h := step (w.length - (k + 1)) (by omega)
      rw [show w.length - (k + 1) + 1 = w.length - k by omega] at h
      unfold Adj at h; omega
  have a := fwd i (by omega)
  have b := bwd (w.length - i) (by omega)
  rw [show w.length - (w.length - i) = i by omega] at b
  omega

/-- **for the representative word, `-reduce` never cuts**: `v0` is what `leaf` passes to `reducible`, namely
`pos[i] + 29*4096 = (32,32,32) + v_i`; the hypotheses `IsPolygon w`, `Irred w` are those of
`MathPath.rcFast_survivor`.  Every table state and every `limit` (`-bfs`) is covered. -/
theorem reducible_representative (w : List Nat) (hpoly : IsPolygon w) (hirr : Irred w) (n : Std.Usize)
    (hw : w.length = n.val) (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (v0 : Slice Std.I32)
    (hv0 : ∀ i < n.val, (v0.val[i]!).val = enc (⟨32, 32, 32⟩ + vtx w i))
    (self : u2rs.reducer.Reducer) (limit : Std.I32) {r : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible self v0 n limit = ok (r, self')) : r ≠ 1#i32 := by
  refine reducible_ne_one w hpoly hirr n hw hn hn' v0 ⟨32, 32, 32⟩ (fun i hi => ?_) hv0 self limit h
  have := vtx_bound w hpoly.2.1 hpoly.2.2.1 (by omega) i (by omega)
  unfold Inner
  simp only [V3.add_x, V3.add_y, V3.add_z]
  omega

end U2rs.Red
