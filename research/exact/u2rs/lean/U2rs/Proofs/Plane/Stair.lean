import U2rs.Proofs.Plane.Step
/-! # `stair_step` / `stair_undo`, and `step_prime_in` with `-stair`

`StairB` is what keeps the arrays in range.  `StairDesc` describes what `stair_step` does to `runm` and `badl`.
`StairW s w H T` says that the runs and bad flags of `s` are true of the word `w` at its node `(H, T)`; it is
kept by every step that `w` takes, and it gives the hypothesis `bad` of `Rep`. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## The direction masks -/

/-- the mask m holds a letter and its opposite -/
def nm (m : Nat) : Bool := decide (m &&& (m >>> 1) &&& 21 ≠ 0)

theorem nm_new : ∀ m < 64, ∀ d < 6, nm m = false → nm (m ||| 2 ^ d) = true → m.testBit (d ^^^ 1) = true := by
  decide +kernel

theorem or_bit : ∀ m < 64, ∀ d < 6, m ||| 2 ^ d < 64 ∧
    ∀ e < 6, (m ||| 2 ^ d).testBit e = true → m.testBit e = true ∨ e = d := by
  decide +kernel

theorem i32_bv_ofNat {x : Std.I32} (h : 0 ≤ x.val) : x.bv = BitVec.ofNat 32 x.val.toNat := by
  have h2 : x.bv.toInt = x.val := rfl
  apply BitVec.eq_of_toNat_eq
  have hc := BitVec.toInt_eq_toNat_cond x.bv
  have := x.bv.isLt
  rw [BitVec.toNat_ofNat]
  split at hc <;> omega

theorem nonmono_spec (x : Std.I32) (h : 0 ≤ x.val ∧ x.val < 64) :
    u2rs.search.nonmono x ⦃ y => y = nm x.val.toNat ⦄ := by
  have key : ∀ n < 64, ((BitVec.ofNat 32 n &&& (BitVec.ofNat 32 n).sshiftRight 1 &&& 21#32) != 0#32) = nm n := by
    decide +kernel
  unfold u2rs.search.nonmono
  step as ⟨i, hi, hibv⟩
  simp only [lift]
  refine WP.spec_bind (Pₘ := fun v : Std.I32 => v = x &&& i) (by simp) (fun i1 h1 => ?_)
  refine WP.spec_bind (Pₘ := fun v : Std.I32 => v = i1 &&& 21#i32) (by simp) (fun i2 h2 => ?_)
  simp only [WP.spec_ok]
  rw [h2, h1]
  rw [← key x.val.toNat (by omega), ← i32_bv_ofNat h.1]
  have e : ∀ y z : Std.I32, (y != z) = (y.bv != z.bv) := by
    intro y z
    rw [Bool.eq_iff_iff, bne_iff_ne, bne_iff_ne]
    exact not_congr ⟨fun h => by rw [h], fun h => by cases y; cases z; simp_all⟩
  rw [e]
  have e2 : (x &&& i &&& 21#i32).bv = x.bv &&& x.bv.sshiftRight 1 &&& (21#32 : BitVec 32) := by
    refine Eq.trans (show (x &&& i &&& 21#i32).bv = x.bv &&& i.bv &&& (21#32 : BitVec 32) from rfl) ?_
    rw [show i.bv = x.bv.sshiftRight 1 from hibv]
  exact congrArg (fun z : BitVec 32 => z != 0#32) e2

theorem mask_step (x d : Std.I32) (h : 0 ≤ x.val ∧ x.val < 64) (hd : 0 ≤ d.val ∧ d.val < 6) :
    ((1#i32 : Std.I32) <<< d) ⦃ i =>
      (x ||| i).val = ((x.val.toNat ||| 2 ^ d.val.toNat : Nat) : Int) ∧ 0 ≤ (x ||| i).val ∧ (x ||| i).val < 64 ⦄ := by
  have key : ∀ n < 64, ∀ k < 6, (BitVec.ofNat 32 n ||| (BitVec.ofNat 32 1 <<< k)).toInt = ((n ||| 2 ^ k : Nat) : Int) := by
    decide +kernel
  step as ⟨i, hi, hibv⟩
  have e : (x ||| i).val = ((x.val.toNat ||| 2 ^ d.val.toNat : Nat) : Int) := by
    show (x.bv ||| i.bv).toInt = _
    refine Eq.trans (congrArg (fun z => (x.bv ||| z).toInt) (show i.bv = 1#32 <<< d.val.toNat from hibv)) ?_
    rw [i32_bv_ofNat h.1]
    exact key _ (by omega) _ (by omega)
  have := (or_bit x.val.toNat (by omega) d.val.toNat (by omega)).1
  omega

/-! ## The arrays -/

/-- the mask of the run of axis j on side sd -/
def runN (s : Srch) (sd j : Nat) : Nat := (((s.runm.val[sd]!).val[j]!).val).toNat
def badN (s : Srch) (j i : Nat) : Nat := (((s.badl.val[j]!).val[i]!).val)

structure StairB (s : Srch) (n : Nat) : Prop where
  run : ∀ sd, sd < 2 → ∀ j, j < 3 → 0 ≤ ((s.runm.val[sd]!).val[j]!).val ∧ ((s.runm.val[sd]!).val[j]!).val < 64
  bad : ∀ j, j < 3 → ∀ i, i < 64 → badN s j i ≤ n

/-- the run of axis j on side sd triggers its level when the letter d is added -/
def trig (s : Srch) (sd a d j : Nat) : Bool :=
  decide (j ≠ a) && !nm (runN s sd j) && nm (runN s sd j ||| 2 ^ d)

/-- `runm` and `badl` of s1 are those of s after the letter d on side sd, axis a, from the levels cc -/
structure StairDesc (s s1 : Srch) (sd a d : Nat) (cc : Nat → Int) : Prop where
  run : ∀ sd', sd' < 2 → ∀ j, j < 3 → runN s1 sd' j =
    if sd' = sd then (if j = a then 0 else runN s sd j ||| 2 ^ d) else runN s sd' j
  bad : ∀ j, j < 3 → ∀ i, i < 64 → badN s1 j i =
    badN s j i + (if trig s sd a d j = true ∧ (i : Int) = cc j + 32 then 1 else 0)

theorem index_mut_eq {α : Type} [Inhabited α] {n : Std.Usize} (v : Std.Array α n) (i : Std.Usize)
    (h : i.val < v.val.length) : Std.Array.index_mut_usize v i = ok (v.val[i.val]!, v.set i) := by
  have hs : Std.Array.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
    step as ⟨x, hx⟩
    rw [gb _ _ h]; exact hx
  obtain ⟨x, hx⟩ : ∃ x, Std.Array.index_usize v i = ok x := by
    unfold Std.Array.index_usize
    split
    · rename_i e
      exact absurd (show v.val[i.val]? = none from e) (by rw [List.getElem?_eq_getElem h]; simp)
    · exact ⟨_, rfl⟩
  rw [hx, WP.spec_ok] at hs
  unfold Std.Array.index_mut_usize
  rw [hx, hs]
  first | exact bind_tc_ok _ _ | exact Aeneas.Std.bind_ok _ _ | exact bind_ok _ _

theorem arr_ext_bang {α} [Inhabited α] {n : Std.Usize} {x y : Std.Array α n}
    (h : ∀ j, j < n.val → x.val[j]! = y.val[j]!) : x = y := by
  apply Std.Array.ext
  apply list_ext_bang (by simp)
  intro j hj
  exact h j (by simpa using hj)

/-! ## `stair_step` -/

/-- what `stair_step` returns, axis by axis -/
structure StairPost (s : Srch) (sd a : Std.Usize) (d : Std.I32) (cc : Nat → Int)
    (r : u2rs.search.StairSave × Srch) : Prop where
  frame : ∃ cdef badl runm, r.2 = { s with cdef := cdef, badl := badl, runm := runm }
  rm : ∀ j, j < 3 → r.1.rm.val[j]! = (s.runm.val[sd.val]!).val[j]!
  cd : ∀ j, j < 3 → r.1.cd.val[j]! = s.cdef.val[j]!
  lev : ∀ j, j < 3 → (r.1.lev.val[j]!).val = if trig s sd.val a.val d.val.toNat j = true then cc j + 32 else -1
  desc : StairDesc s r.2 sd.val a.val d.val.toNat cc
  run_rng : ∀ sd', sd' < 2 → ∀ j, j < 3 →
    0 ≤ ((r.2.runm.val[sd']!).val[j]!).val ∧ ((r.2.runm.val[sd']!).val[j]!).val < 64
  cdefv : ∀ j, j < 3 → (r.2.cdef.val[j]!).val =
    if trig s sd.val a.val d.val.toNat j = true then owedS r.2 j else (s.cdef.val[j]!).val

theorem stair_loop0_spec (s : Srch) (sd : Std.Usize) (hsd : sd.val < 2) :
    u2rs.search.Search.stair_step_loop0 s sd (Array.repeat 3#usize 0#i32) (Array.repeat 3#usize 0#i32) 0#usize
      ⦃ r => r.1 = s ∧ (∀ j, j < 3 → r.2.1.val[j]! = (s.runm.val[sd.val]!).val[j]!) ∧
        (∀ j, j < 3 → r.2.2.val[j]! = s.cdef.val[j]!) ⦄ := by
  unfold u2rs.search.Search.stair_step_loop0
  apply loop.spec_decr_nat (fun p => 3 - p.2.2.val)
    (fun p => p.2.2.val ≤ 3 ∧ (∀ j, j < p.2.2.val → p.1.val[j]! = (s.runm.val[sd.val]!).val[j]!) ∧
      (∀ j, j < p.2.2.val → p.2.1.val[j]! = s.cdef.val[j]!))
  · rintro ⟨x, y, b⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    unfold u2rs.search.Search.stair_step_loop0.body
    split
    · have hb : b.val < 3 := by scalar_tac
      have hsd' : sd.val < s.runm.val.length := by simp; omega
      step as ⟨a2, ha2⟩
      have hb2 : b.val < a2.val.length := by simp; omega
      step as ⟨i, hi⟩
      step as ⟨x', hx'⟩
      have hb3 : b.val < s.cdef.val.length := by simp; omega
      step as ⟨i1, hi1⟩
      step as ⟨y', hy'⟩
      step as ⟨b1, hb1⟩
      have e1 : i = (s.runm.val[sd.val]!).val[b.val]! := by
        rw [gb _ _ hsd', ← ha2, gb _ _ hb2]; exact hi
      have e2 : i1 = s.cdef.val[b.val]! := by rw [gb _ _ hb3]; exact hi1
      have hxl : b.val < x.val.length := by simp; omega
      have hyl : b.val < y.val.length := by simp; omega
      refine ⟨by omega, ?_, ?_, by omega⟩
      · intro j hj
        rw [hx', arr_get_set _ _ _ _ hxl]
        split
        · rename_i h; rw [h, e1]
        · exact h2 j (by omega)
      · intro j hj
        rw [hy', arr_get_set _ _ _ _ hyl]
        split
        · rename_i h; rw [h, e2]
        · exact h3 j (by omega)
    · have hb : b.val = 3 := by
        have : ¬ b.val < 3 := fun h => ‹¬ b < 3#usize› (by scalar_tac)
        omega
      simp only [WP.spec_ok]
      exact ⟨trivial, fun j hj => h2 j (by omega), fun j hj => h3 j (by omega)⟩
  · exact ⟨by simp, fun j hj => by simp at hj, fun j hj => by simp at hj⟩

/-- the second loop of `stair_step` after the axes below k -/
def StairInv (s : Srch) (sd a d : Nat) (cc : Nat → Int) (k : Nat) (cdf : Std.Array Std.I32 3#usize)
    (bdl : Std.Array (Std.Array Std.U8 64#usize) 3#usize)
    (rn : Std.Array (Std.Array Std.I32 3#usize) 2#usize) (lev : Std.Array Std.I32 3#usize) : Prop :=
  (∀ j, j < 3 → (cdf.val[j]!).val =
    if j < k ∧ trig s sd a d j = true then owedS { s with cdef := cdf, badl := bdl, runm := rn } j
    else (s.cdef.val[j]!).val) ∧
  (∀ j, j < 3 → ∀ i, i < 64 → ((bdl.val[j]!).val[i]!).val =
    badN s j i + (if j < k ∧ trig s sd a d j = true ∧ (i : Int) = cc j + 32 then 1 else 0)) ∧
  (∀ sd', sd' < 2 → ∀ j, j < 3 →
    0 ≤ ((rn.val[sd']!).val[j]!).val ∧ ((rn.val[sd']!).val[j]!).val < 64 ∧
    (((rn.val[sd']!).val[j]!).val).toNat =
      if sd' = sd then (if j = a then 0 else if j < k then runN s sd j ||| 2 ^ d else runN s sd j)
      else runN s sd' j) ∧
  (∀ j, j < 3 → (lev.val[j]!).val = if j < k ∧ trig s sd a d j = true then cc j + 32 else -1)

theorem stair_step_spec (s : Srch) (L : Nat → List Int) (n m : Nat) (hB : BookC s L n) (hS : StairB s m)
    (hm : m < 250) (sd a : Std.Usize) (hsd : sd.val < 2) (ha : a.val < 3) (d from_ : Std.I32)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hf : 0 ≤ from_.val ∧ from_.val < 131072) (cc : Nat → Int)
    (hcc : ∀ j, j < 3 → axC j from_.val.toNat = cc j)
    (hccb : ∀ j, j < 3 → -30 ≤ cc j ∧ cc j ≤ 30) :
    u2rs.search.Search.stair_step s sd a d from_ ⦃ r => StairPost s sd a d cc r ⦄ := by
  unfold u2rs.search.Search.stair_step
  refine WP.spec_bind (stair_loop0_spec s sd hsd) (fun p hp => ?_)
  obtain ⟨s1, rm, cd⟩ := p
  obtain ⟨e1, hrm, hcd⟩ := hp
  dsimp only at e1 hrm hcd
  subst s1
  have hsdl : sd.val < s.runm.val.length := by simp; omega
  simp only [Std.uncurry_apply_pair]
  step as ⟨a6, back, ha6, hback⟩
  have hal : a.val < a6.val.length := by simp; omega
  step as ⟨a7, ha7⟩
  -- the runs before the second loop: axis a of side sd reset
  have e8 : back a7 = s.runm.set sd ((s.runm.val[sd.val]!).set a 0#i32) := by
    rw [hback, ha7, ha6, gb _ _ hsdl]
  have h8len : ∀ j : Nat, j < 3 → ((s.runm.val[sd.val]!).set a 0#i32).val[j]! =
      if j = a.val then 0#i32 else (s.runm.val[sd.val]!).val[j]! := by
    intro j _
    rw [arr_get_set _ _ _ _ (by simp; omega)]
  refine WP.spec_bind (Pₘ := fun q =>
      (∀ j, j < 3 → (q.1.val[j]!).val =
        if trig s sd.val a.val d.val.toNat j = true then
          owedS { s with cdef := q.1, badl := q.2.1, runm := q.2.2.1 } j else (s.cdef.val[j]!).val) ∧
      (∀ j, j < 3 → ∀ i, i < 64 → ((q.2.1.val[j]!).val[i]!).val =
        badN s j i + (if trig s sd.val a.val d.val.toNat j = true ∧ (i : Int) = cc j + 32 then 1 else 0)) ∧
      (∀ sd', sd' < 2 → ∀ j, j < 3 →
        0 ≤ ((q.2.2.1.val[sd']!).val[j]!).val ∧ ((q.2.2.1.val[sd']!).val[j]!).val < 64 ∧
        (((q.2.2.1.val[sd']!).val[j]!).val).toNat =
          if sd' = sd.val then (if j = a.val then 0 else runN s sd.val j ||| 2 ^ d.val.toNat)
          else runN s sd' j) ∧
      (∀ j, j < 3 → (q.2.2.2.val[j]!).val =
        if trig s sd.val a.val d.val.toNat j = true then cc j + 32 else -1)) ?_ (fun q hq => ?_)
  swap
  · obtain ⟨a9, a10, a11, a12⟩ := q
    dsimp only at hq ⊢
    obtain ⟨q1, q2, q3, q4⟩ := hq
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    refine ⟨⟨_, _, _, rfl⟩, hrm, hcd, q4, ⟨?_, q2⟩, ?_, q1⟩
    · intro sd' h1 j hj; exact (q3 sd' h1 j hj).2.2
    · intro sd' h1 j hj; exact ⟨(q3 sd' h1 j hj).1, (q3 sd' h1 j hj).2.1⟩
  rw [e8]
  unfold u2rs.search.Search.stair_step_loop1
  apply loop.spec_decr_nat (fun p => 3 - p.2.2.2.2.val)
    (fun p => p.2.2.2.2.val ≤ 3 ∧
      StairInv s sd.val a.val d.val.toNat cc p.2.2.2.2.val p.1 p.2.1 p.2.2.1 p.2.2.2.1)
  · rintro ⟨cdf, bdl, rn, lev, b⟩ ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold u2rs.search.Search.stair_step_loop1.body
    by_cases hlt : b < 3#usize
    swap
    · rw [if_neg hlt]
      have hb : b.val = 3 := by
        have : ¬ b.val < 3 := fun h => hlt (by scalar_tac)
        omega
      simp only [WP.spec_ok]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; rw [h2 j hj]; simp only [show j < b.val by omega, true_and]
      · intro j hj i hi; rw [h3 j hj i hi]; simp only [show j < b.val by omega, true_and]
      · intro sd' hs' j hj
        have := h4 sd' hs' j hj
        simp only [show j < b.val by omega, if_true] at this
        exact this
      · intro j hj; rw [h5 j hj]; simp only [show j < b.val by omega, true_and]
    rw [if_pos hlt]
    have hb : b.val < 3 := by scalar_tac
    refine WP.spec_bind (Pₘ := fun q =>
      StairInv s sd.val a.val d.val.toNat cc (b.val + 1) q.1 q.2.1 q.2.2.1 q.2.2.2) ?_ (fun q hq => ?_)
    swap
    · obtain ⟨q1, q2, q3, q4⟩ := q
      simp only [Std.uncurry_apply_pair]
      step as ⟨b1, hb1⟩
      have e : b1.val = b.val + 1 := by omega
      exact ⟨by omega, e ▸ hq, by omega⟩
    -- nothing to do on axis b: the invariant moves on
    have skip : b.val = a.val → StairInv s sd.val a.val d.val.toNat cc (b.val + 1) cdf bdl rn lev := by
      intro hba
      have ht : trig s sd.val a.val d.val.toNat b.val = false := by
        unfold trig; rw [hba]; simp
      have key : ∀ j : Nat, (j < b.val + 1 ∧ trig s sd.val a.val d.val.toNat j = true) =
          (j < b.val ∧ trig s sd.val a.val d.val.toNat j = true) := by
        intro j
        by_cases hj : j = b.val
        · subst hj; simp [ht]
        · rw [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
      refine ⟨?_, ?_, ?_, ?_⟩
      · intro j hj; rw [h2 j hj]; simp only [key]
      · intro j hj i hi; rw [h3 j hj i hi]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [← and_assoc, ← and_assoc, key]
      · intro sd' hs' j hj
        refine ⟨(h4 sd' hs' j hj).1, (h4 sd' hs' j hj).2.1, ?_⟩
        rw [(h4 sd' hs' j hj).2.2]
        by_cases hja : j = a.val
        · simp [hja]
        · simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
      · intro j hj; rw [h5 j hj]; simp only [key]
    by_cases hbne : (b != a) = true
    swap
    · rw [if_neg hbne]
      have hba : b = a := UScalar.eq_of_val_eq (by simpa using hbne)
      simp only [WP.spec_ok]
      exact skip (by rw [hba])
    rw [if_pos hbne]
    have hba : b.val ≠ a.val := by
      intro h
      have : b = a := UScalar.eq_of_val_eq h
      simp [this] at hbne
    have hsdr : sd.val < rn.val.length := by simp; omega
    step as ⟨a26, ha26⟩
    have ha26' : a26 = rn.val[sd.val]! := by rw [gb _ _ hsdr]; exact ha26
    have hbl26 : b.val < a26.val.length := by simp; omega
    step as ⟨old, hold⟩
    have hold' : old = (rn.val[sd.val]!).val[b.val]! := by rw [← ha26', gb _ _ hbl26]; exact hold
    have holdr := h4 sd.val hsd b.val hb
    rw [← hold'] at holdr
    obtain ⟨o0, o1, o2⟩ := holdr
    rw [if_pos rfl, if_neg hba, if_neg (by omega : ¬ b.val < b.val)] at o2
    refine WP.spec_bind (mask_step old d ⟨o0, o1⟩ hd) (fun i11 hms => ?_)
    refine WP.spec_bind (Pₘ := fun v : Std.I32 => v = old ||| i11) (by simp [lift]) (fun nw hnw => ?_)
    rw [hnw]
    obtain ⟨n0, n1, n2⟩ := hms
    have hsd27 : sd.val < rn.val.length := hsdr
    have hbl27 : b.val < (rn.val[sd.val]!).val.length := by simp; omega
    simp only [index_mut_eq rn sd hsd27, bind_ok, Std.uncurry_apply_pair,
      index_mut_eq (rn.val[sd.val]!) b hbl27]
    -- the new runs
    have hrun' : ∀ sd', sd' < 2 → ∀ j, j < 3 →
        0 ≤ (((rn.set sd ((rn.val[sd.val]!).set b (old ||| i11))).val[sd']!).val[j]!).val ∧
        (((rn.set sd ((rn.val[sd.val]!).set b (old ||| i11))).val[sd']!).val[j]!).val < 64 ∧
        ((((rn.set sd ((rn.val[sd.val]!).set b (old ||| i11))).val[sd']!).val[j]!).val).toNat =
          if sd' = sd.val then (if j = a.val then 0 else
            if j < b.val + 1 then runN s sd.val j ||| 2 ^ d.val.toNat else runN s sd.val j)
          else runN s sd' j := by
      intro sd' hs' j hj
      rw [arr_get_set _ _ _ _ hsdr]
      by_cases hsj : sd' = sd.val
      swap
      · rw [if_neg hsj, if_neg hsj]
        have := h4 sd' hs' j hj
        rwa [if_neg hsj] at this
      rw [if_pos hsj, if_pos hsj, arr_get_set _ _ _ _ (by simp; omega)]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_neg (by omega), if_pos (by omega), hjb]
        refine ⟨n1, n2, ?_⟩
        rw [n0, Int.toNat_natCast, o2]
      · rw [if_neg hjb]
        have := h4 sd' hs' j hj
        rw [if_pos hsj, hsj] at this
        refine ⟨this.1, this.2.1, ?_⟩
        rw [this.2.2]
        simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
    -- no trigger on axis b
    have notrig : trig s sd.val a.val d.val.toNat b.val = false →
        StairInv s sd.val a.val d.val.toNat cc (b.val + 1) cdf bdl
          (rn.set sd ((rn.val[sd.val]!).set b (old ||| i11))) lev := by
      intro ht
      have key : ∀ j : Nat, (j < b.val + 1 ∧ trig s sd.val a.val d.val.toNat j = true) =
          (j < b.val ∧ trig s sd.val a.val d.val.toNat j = true) := by
        intro j
        by_cases hj : j = b.val
        · subst hj; simp [ht]
        · rw [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
      refine ⟨?_, ?_, hrun', ?_⟩
      · intro j hj; rw [h2 j hj]; simp only [key]; rfl
      · intro j hj i hi; rw [h3 j hj i hi]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [← and_assoc, ← and_assoc, key]
      · intro j hj; rw [h5 j hj]; simp only [key]
    have htrig : trig s sd.val a.val d.val.toNat b.val =
        (!nm old.val.toNat && nm (old ||| i11).val.toNat) := by
      unfold trig
      rw [n0, Int.toNat_natCast, o2, decide_eq_true hba, Bool.true_and]
    refine WP.spec_bind (nonmono_spec old ⟨o0, o1⟩) (fun b3 hb3 => ?_)
    subst hb3
    cases hnmo : nm old.val.toNat
    swap
    · rw [if_pos rfl]
      simp only [WP.spec_ok]
      exact notrig (by rw [htrig, hnmo]; rfl)
    rw [if_neg (by simp)]
    refine WP.spec_bind (nonmono_spec _ ⟨n1, n2⟩) (fun b4 hb4 => ?_)
    subst hb4
    cases hnmn : nm (old ||| i11).val.toNat
    · rw [if_neg (by simp)]
      simp only [WP.spec_ok]
      exact notrig (by rw [htrig, hnmn, Bool.and_false])
    rw [if_pos rfl]
    have ht : trig s sd.val a.val d.val.toNat b.val = true := by rw [htrig, hnmo, hnmn]; rfl
    have hbi : (UScalar.hcast IScalarTy.I32 b).val = (b.val : Int) := by
      rw [UScalar.hcast_val_eq]
      simp only [IScalarTy.numBits, Int.bmod]
      norm_num
      split_ifs <;> omega
    refine WP.spec_bind (Pₘ := fun v : Std.I32 => v = UScalar.hcast IScalarTy.I32 b) (by simp [lift]) (fun i12 hi12 => ?_)
    rw [hi12]
    refine WP.spec_bind (coord_spec _ from_ (by omega) (by omega) hf.1 hf.2) (fun i13 hi13 => ?_)
    have hcv : i13.val = cc b.val := by
      rw [hi13.1, hbi, Int.toNat_natCast, hcc _ hb]
    have hcb := hccb b.val hb
    step as ⟨c1, hc1⟩
    step as ⟨i14, hi14⟩
    have hi14v : (i14.val : Int) = cc b.val + 32 := by omega
    have hbl : b.val < bdl.val.length := by simp; omega
    step as ⟨a28, ha28⟩
    have ha28' : a28 = bdl.val[b.val]! := by rw [gb _ _ hbl]; exact ha28
    have h64 : i14.val < a28.val.length := by simp; omega
    step as ⟨i15, hi15⟩
    have hi15v : i15.val = badN s b.val i14.val := by
      have := h3 b.val hb i14.val (by omega)
      rw [if_neg (by omega), Nat.add_zero] at this
      rw [← this, ← ha28', gb _ _ h64, hi15]
    have hi15b : i15.val ≤ m := by rw [hi15v]; exact hS.bad b.val hb _ (by omega)
    step as ⟨i16, hi16⟩
    simp only [index_mut_eq bdl b hbl, bind_ok, Std.uncurry_apply_pair]
    have h64' : i14.val < (bdl.val[b.val]!).val.length := by simp; omega
    step as ⟨a30, ha30⟩
    have hlev : b.val < lev.val.length := by simp; omega
    step as ⟨a31, ha31⟩
    -- the call of `owed`
    have hcdfl : b.val < cdf.val.length := by simp; omega
    refine WP.spec_bind (owed_spec _ b hb ?_) (fun i17 hi17 => ?_)
    · have := hB.rngO hb
      exact ⟨this.lo, this.hi, this.cr⟩
    step as ⟨a35, ha35⟩
    have hbdl' : ∀ j, j < 3 → ∀ i, i < 64 → (((bdl.set b a30).val[j]!).val[i]!).val =
        badN s j i + (if j < b.val + 1 ∧ trig s sd.val a.val d.val.toNat j = true ∧ (i : Int) = cc j + 32
          then 1 else 0) := by
      intro j hj i hi
      rw [arr_get_set _ _ _ _ hbl]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, ha30, ← ha28', arr_get_set _ _ _ _ h64, hjb]
        by_cases hic : i = i14.val
        · rw [if_pos hic, if_pos ⟨by omega, ht, by omega⟩, hi16, hi15v, hic]
        · rw [if_neg hic, if_neg (fun h => hic (by have := h.2.2; omega))]
          have := h3 b.val hb i hi
          rw [if_neg (by omega), ← ha28'] at this
          exact this
      · rw [if_neg hjb, h3 j hj i hi]
        congr 1
        refine if_congr ?_ rfl rfl
        rw [show (j < b.val) = (j < b.val + 1) from propext (by omega)]
    refine ⟨?_, hbdl', hrun', ?_⟩
    · intro j hj
      rw [ha35, arr_get_set _ _ _ _ hcdfl]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_pos ⟨by omega, hjb ▸ ht⟩, hi17, hjb]
        rfl
      · rw [if_neg hjb, h2 j hj]
        have e : (j < b.val + 1) = (j < b.val) := propext (by omega)
        simp only [e]
        by_cases hc : j < b.val ∧ trig s sd.val a.val d.val.toNat j = true
        swap
        · rw [if_neg hc, if_neg hc]
        rw [if_pos hc, if_pos hc]
        -- `owed j` does not read `badl[b]`
        have hbf : badF { s with cdef := cdf, badl := bdl, runm := rn } j =
            badF { s with cdef := a35, badl := bdl.set b a30, runm := rn.set sd ((rn.val[sd.val]!).set b (old ||| i11)) } j := by
          funext p
          unfold badF
          simp only
          rw [arr_get_set _ _ _ _ hbl, if_neg hjb]
        unfold owedS
        rw [hbf]
        rfl
    · intro j hj
      rw [ha31, arr_get_set _ _ _ _ hlev]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_pos ⟨by omega, hjb ▸ ht⟩, hc1, hcv, hjb]
      · rw [if_neg hjb, h5 j hj]
        simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
  · refine ⟨by simp, ?_, ?_, ?_, ?_⟩
    · intro j hj
      have : ¬ j < (0#usize).val := by simp
      simp only [this, false_and, if_false]
    · intro j hj i hi
      have : ¬ j < (0#usize).val := by simp
      simp only [this, false_and, if_false, Nat.add_zero]
      rfl
    · intro sd' hs' j hj
      have h0 : ¬ j < (0#usize).val := by simp
      simp only [h0, if_false]
      rw [arr_get_set _ _ _ _ hsdl]
      by_cases hsj : sd' = sd.val
      · rw [if_pos hsj, if_pos hsj, h8len j hj]
        by_cases hja : j = a.val
        · rw [if_pos hja, if_pos hja]; exact ⟨by decide, by decide, rfl⟩
        · rw [if_neg hja, if_neg hja]
          have := hS.run sd.val hsd j hj
          exact ⟨this.1, this.2, rfl⟩
      · rw [if_neg hsj, if_neg hsj]
        have := hS.run sd' hs' j hj
        exact ⟨this.1, this.2, rfl⟩
    · intro j hj
      have : ¬ j < (0#usize).val := by simp
      simp only [this, false_and, if_false]
      have hj' : j = 0 ∨ j = 1 ∨ j = 2 := by omega
      rcases hj' with rfl | rfl | rfl <;> rfl

end U2rs.Plane
