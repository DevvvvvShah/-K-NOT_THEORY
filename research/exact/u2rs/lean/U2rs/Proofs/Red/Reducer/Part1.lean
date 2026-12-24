import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.Red.Geom

/-! Part 1 of 3 of `U2rs.Proofs.Red.Reducer` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec
open U2rs.WalkDfs (bind_eq_ok ok_of_spec loop_ok_inv)
namespace U2rs
namespace Red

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

end Red
end U2rs
