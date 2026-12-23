import U2rs.Proofs.Rel
/-! # (c1) `step_nf_ok` against the normal-form part of `headCheap` / `tailCheap` -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- `n ^^^ 1` on a natural number flips its last bit. -/
theorem nat_xor1 (n : Nat) : n ^^^ 1 = if n % 2 = 0 then n + 1 else n - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_xor]
  have e1 : 2 * (n / 2) / 2 = n / 2 := by omega
  have e2 : (2 * (n / 2) + 1) / 2 = n / 2 := by omega
  rcases Nat.mod_two_eq_zero_or_one n with e | e
  · rw [if_pos e]
    have hn : n = 2 * (n / 2) := by omega
    rw [show n + 1 = 2 * (n / 2) + 1 by omega]
    conv => lhs; rw [hn]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      simp only [Nat.testBit_succ]
      rw [e1, e2]; simp
  · rw [if_neg (by omega)]
    have hn : n = 2 * (n / 2) + 1 := by omega
    rw [show n - 1 = 2 * (n / 2) by omega]
    conv => lhs; rw [hn]
    cases i with
    | zero => simp [Nat.testBit_zero]
    | succ j =>
      simp only [Nat.testBit_succ]
      rw [e1, e2]; simp

/-- `i ^^^ 1` on a small non-negative `i32` is the opposite letter `rv`. -/
theorem xor1_val (i : Std.I32) (h : 0 ≤ i.val) (h2 : i.val < 1000) :
    (i ^^^ 1#i32).val = if i.val % 2 = 0 then i.val + 1 else i.val - 1 := by
  have hb : (i ^^^ 1#i32).bv = i.bv ^^^ (1 : BitVec 32) := rfl
  have e : (i ^^^ 1#i32).val = ((i ^^^ 1#i32).bv).toInt := rfl
  have e2 : i.val = i.bv.toInt := rfl
  have hn : i.bv.toNat = i.val.toNat := by
    rw [e2] at h ⊢; rw [BitVec.toInt_eq_toNat_cond] at *; split at h <;> omega
  have hx : (i.bv ^^^ (1 : BitVec 32)).toNat = i.bv.toNat ^^^ 1 := by simp [BitVec.toNat_xor]
  have hlt : i.bv.toNat < 1000 := by omega
  have hle : i.bv.toNat ^^^ 1 ≤ 1001 := by rw [nat_xor1]; split <;> omega
  have h32 : (2 : Nat) ^ IScalarTy.I32.numBits = 4294967296 := by rfl
  rw [e, hb, BitVec.toInt_eq_toNat_cond, hx, nat_xor1, hn]
  simp only [h32]
  split <;> split <;> omega

theorem xor1_rv (i : Std.I32) (h : 0 ≤ i.val) (h2 : i.val < 1000) :
    (i ^^^ 1#i32).val = (L42.rv i.val.toNat : Int) := by
  rw [xor1_val i h h2]; unfold L42.rv
  by_cases hc : i.val % 2 = 0
  · rw [if_pos hc, if_pos (by omega)]; omega
  · rw [if_neg hc, if_neg (by omega)]; omega

/-- The placed letters read backwards from the head end: letter `j` of `backL` is `lb[60 + H - 1 - j]`. -/
theorem Rel.backL_get {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (j : Nat) (hj : j < st.H + st.T) :
    (s.lb.val[60 + st.H - 1 - j]!).val = (st.backL[j]! : Int) := by
  unfold L42.St.backL
  have hH := h.hd_len
  have hT := h.td_len
  have hHT := h.hHT
  by_cases hjH : j < st.H
  · have e1 : (st.hd ++ st.td.reverse)[j]! = st.hd[j]! := by
      rw [gb _ _ (by simp; omega), gb _ _ (by omega)]; simp [List.getElem_append_left (by omega : j < st.hd.length)]
    rw [e1]
    have := h.hd (st.H - 1 - j) (by omega)
    have e2 : 60 + st.H - 1 - j = 60 + (st.H - 1 - j) := by omega
    rw [e2, this]
    congr 3; omega
  · have e1 : (st.hd ++ st.td.reverse)[j]! = st.td[st.T - 1 - (j - st.H)]! := by
      rw [gb _ _ (by simp; omega), gb _ _ (by omega)]
      simp [List.getElem_append_right (by omega : st.hd.length ≤ j), hH, hT]
    rw [e1]
    have := h.td (j - st.H + 1) (by omega) (by omega)
    have e2 : 60 + st.H - 1 - j = 60 - (j - st.H + 1) := by omega
    rw [e2, this]
    rw [show st.T - (j - st.H + 1) = st.T - 1 - (j - st.H) by omega]

/-- The placed letters read forwards from the tail end: letter `j` of `fwdL` is `lb[60 - T + j]`. -/
theorem Rel.fwdL_get {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (j : Nat) (hj : j < st.H + st.T) :
    (s.lb.val[60 - st.T + j]!).val = (st.fwdL[j]! : Int) := by
  unfold L42.St.fwdL
  have hH := h.hd_len
  have hT := h.td_len
  have hHT := h.hHT
  by_cases hjT : j < st.T
  · have e1 : (st.td ++ st.hd.reverse)[j]! = st.td[j]! := by
      rw [gb _ _ (by simp; omega), gb _ _ (by omega)]; simp [List.getElem_append_left (by omega : j < st.td.length)]
    rw [e1]
    have := h.td (st.T - j) (by omega) (by omega)
    have e2 : 60 - st.T + j = 60 - (st.T - j) := by omega
    rw [e2, this]
    rw [show st.T - (st.T - j) = j by omega]
  · have e1 : (st.td ++ st.hd.reverse)[j]! = st.hd[st.H - 1 - (j - st.T)]! := by
      rw [gb _ _ (by simp; omega), gb _ _ (by omega)]
      simp [List.getElem_append_right (by omega : st.td.length ≤ j), hT, hH]
    rw [e1]
    have := h.hd (j - st.T) (by omega)
    have e2 : 60 - st.T + j = 60 + (j - st.T) := by omega
    rw [e2, this]

theorem backL_small {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (j : Nat) (hj : j < st.H + st.T) : st.backL[j]! < 6 := by
  have hl : j < st.backL.length := by
    have := h.hd_len; have := h.td_len; unfold L42.St.backL; simp; omega
  rw [gb _ _ hl]
  have hm := List.getElem_mem hl
  unfold L42.St.backL at hm
  simp only [List.mem_append, List.mem_reverse] at hm
  rcases hm with hm | hm
  · exact h.hd_small _ hm
  · exact h.td_small _ hm

theorem fwdL_small {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (j : Nat) (hj : j < st.H + st.T) : st.fwdL[j]! < 6 := by
  have hl : j < st.fwdL.length := by
    have := h.hd_len; have := h.td_len; unfold L42.St.fwdL; simp; omega
  rw [gb _ _ hl]
  have hm := List.getElem_mem hl
  unfold L42.St.fwdL at hm
  simp only [List.mem_append, List.mem_reverse] at hm
  rcases hm with hm | hm
  · exact h.td_small _ hm
  · exact h.hd_small _ hm

/-- reading `lt` at index `H - 1 - j` gives letter `j` of `backL` -/
theorem lt_back {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (k : Std.I32) (j : Nat) (hj : j < st.H + st.T) (hk : k.val = (st.H : Int) - 1 - j) :
    u2rs.search.Search.lt s k ⦃ r => r.val = (st.backL[j]! : Int) ∧ r.val < 6 ⦄ := by
  have hHT := h.hHT
  have h1 : -60 ≤ k.val ∧ k.val < 62 := by omega
  have := lt_spec s k h1
  have e := h.backL_get j hj
  have hs := backL_small h j hj
  step*
  rw [r_post]
  have : (60 + k.val).toNat = 60 + st.H - 1 - j := by omega
  rw [this, e]
  exact ⟨rfl, by omega⟩

/-- reading `lt` at index `-T + j` gives letter `j` of `fwdL` -/
theorem lt_fwd {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (k : Std.I32) (j : Nat) (hj : j < st.H + st.T) (hk : k.val = -(st.T : Int) + j) :
    u2rs.search.Search.lt s k ⦃ r => r.val = (st.fwdL[j]! : Int) ∧ r.val < 6 ⦄ := by
  have hHT := h.hHT
  have h1 : -60 ≤ k.val ∧ k.val < 62 := by omega
  have := lt_spec s k h1
  have e := h.fwdL_get j hj
  have hs := fwdL_small h j hj
  step*
  rw [r_post]
  have : (60 + k.val).toNat = 60 - st.T + j := by omega
  rw [this, e]
  exact ⟨rfl, by omega⟩

/-- `i ^^^ 1` of a letter as a `step` lemma -/
theorem xor1_step (i : Std.I32) (h : 0 ≤ i.val ∧ i.val < 6) :
    lift (i ^^^ 1#i32) ⦃ y => y.val = (L42.rv i.val.toNat : Int) ⦄ := by
  have := xor1_rv i h.1 (by omega)
  simp [lift]; exact this

/-- the letter an end tries: the move direction on the head, its opposite on the tail (the stored letter) -/
def eOf (side d : Nat) : Nat := if side = 1 then L42.rv d else d

/-- the placed letters read from the end that is extended -/
def lside (st : L42.St) (side : Nat) : List Nat := if side = 1 then st.fwdL else st.backL

theorem lside_len {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (side : Nat) :
    (lside st side).length = st.H + st.T := by
  have := h.hd_len; have := h.td_len
  unfold lside L42.St.fwdL L42.St.backL; split <;> simp <;> omega

theorem rv_ne_of_lt (e : Nat) (he : e < 6) (x : Nat) (hx : x = 7) : e ≠ L42.rv x := by
  subst hx; unfold L42.rv; simp; omega

theorem lside0 (st : L42.St) : lside st 0 = st.backL := by simp [lside]
theorem lside1 (st : L42.St) : lside st 1 = st.fwdL := by simp [lside]
theorem getD7_eq (L : List Nat) (j : Nat) (hj : j < L.length) : L.getD j 7 = L[j]! := by
  rw [gb _ _ hj]; simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]
theorem headD7 (L : List Nat) (h : 0 < L.length) : L.headD 7 = L[0]! := by
  cases L with
  | nil => simp at h
  | cons x xs => simp

theorem rv_cases (n : Nat) : (L42.rv n = n + 1 ∧ n % 2 = 0) ∨ (L42.rv n = n - 1 ∧ n % 2 = 1) := by
  unfold L42.rv; split <;> omega

theorem bool_fin (b : Bool) (P Q : Prop) [Decidable P] [Decidable Q] (h : b = true ↔ ¬ (P ∨ Q)) :
    b = !(decide P || decide Q) := by
  cases b <;> simp_all

theorem bool_fin1 (b : Bool) (P : Prop) [Decidable P] (h : b = true ↔ ¬ P) :
    b = !decide P := by
  cases b <;> simp_all

theorem step_nf_ok_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (side d t : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (ht : t.val = st.H + st.T) :
    u2rs.search.Search.step_nf_ok s side d t
      ⦃ b => b = !(decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).headD 7)) ||
                   decide (eOf side.val.toNat d.val.toNat = L42.rv ((lside st side.val.toNat).getD 1 7))) ⦄ := by
  unfold u2rs.search.Search.step_nf_ok
  have hH := h.hH
  have hT := h.hT
  have hHT := h.hHT
  have hlen0 := lside_len h 0
  have hlen1 := lside_len h 1
  rcases hside with hs | hs
  · -- side 0: the head
    have hs' : side = 0#i32 := by scalar_tac
    subst hs'
    simp only [show (0#i32 = 1#i32) = False by decide, ite_false, ite_true]
    simp only [hs, Int.toNat_zero]
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val) with h0 | h0 | h0
    · have c1 : ¬ (t ≥ 1#i32) := by scalar_tac
      have c2 : ¬ (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_false, bind_tc_ok]
      have hL : lside st 0 = [] := List.length_eq_zero_iff.mp (by omega)
      have hne := rv_ne_of_lt (eOf 0 d.val.toNat) (by unfold eOf; simp; omega) 7 rfl
      rw [hL]
      simp only [List.headD_nil, List.getD_nil, hne, decide_false, Bool.or_self, Bool.not_false]
      step*
    · have c1 : (t ≥ 1#i32) := by scalar_tac
      have c2 : ¬ (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_true, ite_false, bind_tc_ok]
      step as ⟨i, hi⟩
      let* ⟨a, ha, ha6⟩ ← lt_back h i 0 (by omega) (by omega)
      let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
      have hL0 : (lside st 0).headD 7 = st.backL[0]! := by
        rw [lside0]; exact headD7 _ (by rw [← lside0]; omega)
      have hL1 : (lside st 0).getD 1 7 = 7 := List.getD_eq_default _ _ (by omega)
      simp only [hL0, hL1]
      have hne := rv_ne_of_lt (eOf 0 d.val.toNat) (by unfold eOf; simp; omega) 7 rfl
      simp only [hne, decide_false, Bool.or_false]
      split
      · simp only [WP.spec_ok, eOf, ite_false, show (0 = 1) = False by decide]
        generalize st.backL[0]! = x0 at *
        have ea : a.val.toNat = x0 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        step*
        clear hi
        refine bool_fin1 _ _ ?_
        constructor <;> intro hh <;> first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
          | (intro heq; apply ‹¬d = a1›; apply IScalar.eq_of_val_eq; omega)
      · simp only [WP.spec_ok, eOf, ite_false, show (0 = 1) = False by decide]
        generalize st.backL[0]! = x0 at *
        have ea : a.val.toNat = x0 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        step*
        refine bool_fin1 _ _ ?_
        constructor <;> intro hh <;> first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
          | (intro heq; apply ‹¬d = a1›; apply IScalar.eq_of_val_eq; omega)
    · have c1 : (t ≥ 1#i32) := by scalar_tac
      have c2 : (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_true, bind_tc_ok]
      step as ⟨i, hi⟩
      let* ⟨a, ha, ha6⟩ ← lt_back h i 0 (by omega) (by omega)
      let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
      have hL0 : (lside st 0).headD 7 = st.backL[0]! := by
        rw [lside0]; exact headD7 _ (by rw [← lside0]; omega)
      have hL1 : (lside st 0).getD 1 7 = st.backL[1]! := by
        rw [lside0]; exact getD7_eq _ _ (by rw [← lside0]; omega)
      rw [hL0, hL1]
      rcases rv_cases st.backL[0]! with ⟨r0, m0⟩ | ⟨r0, m0⟩ <;> rcases rv_cases st.backL[1]! with ⟨r1, m1⟩ | ⟨r1, m1⟩ <;>
      (split <;>
       (step as ⟨j, hj⟩
        let* ⟨b, hb, hb6⟩ ← lt_back h j 1 (by omega) (by omega)
        let* ⟨b1, hb1⟩ ← xor1_step b (by omega)
        simp only [WP.spec_ok, eOf, show (0 = 1) = False by decide, ite_false]
        generalize st.backL[0]! = x0 at *
        generalize st.backL[1]! = x1 at *
        have ea : a.val.toNat = x0 := by omega
        have eb : b.val.toNat = x1 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        rw [eb] at hb1
        (try split) <;> step* <;> refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
          first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹d = a1›; exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹d = b1›; exfalso; omega)
          | (intro heq; apply ‹¬d = a1›; apply IScalar.eq_of_val_eq; omega)
          | (intro heq; apply ‹¬d = b1›; apply IScalar.eq_of_val_eq; omega)
          | (intro hc; rcases hc with hc | hc
             · exact ‹¬d = a1› (IScalar.eq_of_val_eq (by omega))
             · exact ‹¬d = b1› (IScalar.eq_of_val_eq (by omega)))))
  · -- side 1: the tail
    have hs' : side = 1#i32 := by scalar_tac
    subst hs'
    simp only [show (1#i32 = 0#i32) = False by decide, show (1#i32 = 1#i32) = True by decide, ite_false, ite_true]
    simp only [hs, Int.toNat_one]
    have he := xor1_rv d hd.1 (by omega)
    have eo : eOf 1 d.val.toNat = L42.rv d.val.toNat := by simp [eOf]
    rw [eo]
    generalize d ^^^ 1#i32 = e at *
    rcases (by omega : t.val = 0 ∨ t.val = 1 ∨ 2 ≤ t.val) with h0 | h0 | h0
    · have c1 : ¬ (t ≥ 1#i32) := by scalar_tac
      have c2 : ¬ (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_false, bind_tc_ok]
      have hL : lside st 1 = [] := List.length_eq_zero_iff.mp (by omega)
      have hne := rv_ne_of_lt (L42.rv d.val.toNat) (by unfold L42.rv; split <;> omega) 7 rfl
      rw [hL]
      simp only [List.headD_nil, List.getD_nil, hne, decide_false, Bool.or_self, Bool.not_false]
      step*
    · have c1 : (t ≥ 1#i32) := by scalar_tac
      have c2 : ¬ (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_true, ite_false, bind_tc_ok]
      step as ⟨i, hi⟩
      let* ⟨a, ha, ha6⟩ ← lt_fwd h i 0 (by omega) (by omega)
      let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
      have hL0 : (lside st 1).headD 7 = st.fwdL[0]! := by
        rw [lside1]; exact headD7 _ (by rw [← lside1]; omega)
      have hL1 : (lside st 1).getD 1 7 = 7 := List.getD_eq_default _ _ (by omega)
      simp only [hL0, hL1]
      have hne := rv_ne_of_lt (L42.rv d.val.toNat) (by unfold L42.rv; split <;> omega) 7 rfl
      simp only [hne, decide_false, Bool.or_false]
      split
      · step*
        generalize st.fwdL[0]! = x0 at *
        have ea : a.val.toNat = x0 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        refine bool_fin1 _ _ ?_
        constructor <;> intro hh <;> first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e' := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
          | (intro heq; apply ‹¬e = a1›; apply IScalar.eq_of_val_eq; omega)
      · step*
        generalize st.fwdL[0]! = x0 at *
        have ea : a.val.toNat = x0 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        refine bool_fin1 _ _ ?_
        constructor <;> intro hh <;> first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e' := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
          | (intro heq; apply ‹¬e = a1›; apply IScalar.eq_of_val_eq; omega)
    · have c1 : (t ≥ 1#i32) := by scalar_tac
      have c2 : (t ≥ 2#i32) := by scalar_tac
      simp only [c1, c2, ite_true, bind_tc_ok]
      step as ⟨i, hi⟩
      let* ⟨a, ha, ha6⟩ ← lt_fwd h i 0 (by omega) (by omega)
      let* ⟨a1, ha1⟩ ← xor1_step a (by omega)
      have hL0 : (lside st 1).headD 7 = st.fwdL[0]! := by
        rw [lside1]; exact headD7 _ (by rw [← lside1]; omega)
      have hL1 : (lside st 1).getD 1 7 = st.fwdL[1]! := by
        rw [lside1]; exact getD7_eq _ _ (by rw [← lside1]; omega)
      rw [hL0, hL1]
      rcases rv_cases st.fwdL[0]! with ⟨r0, m0⟩ | ⟨r0, m0⟩ <;> rcases rv_cases st.fwdL[1]! with ⟨r1, m1⟩ | ⟨r1, m1⟩ <;>
      (split <;>
       (step as ⟨j0, hj0⟩
        step as ⟨j, hj⟩
        let* ⟨b, hb, hb6⟩ ← lt_fwd h j 1 (by omega) (by omega)
        let* ⟨b1, hb1⟩ ← xor1_step b (by omega)
        generalize st.fwdL[0]! = x0 at *
        generalize st.fwdL[1]! = x1 at *
        have ea : a.val.toNat = x0 := by omega
        have eb : b.val.toNat = x1 := by omega
        clear h hlen0 hlen1 hL0 hL1
        rw [ea] at ha1
        rw [eb] at hb1
        (try split) <;> step* <;> refine bool_fin _ _ _ ?_ <;> constructor <;> intro hh <;>
          first
          | exact rfl
          | (exact absurd hh (by decide))
          | (exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹e = a1›; exfalso; omega)
          | (have e := congrArg Std.IScalar.val ‹e = b1›; exfalso; omega)
          | (intro heq; apply ‹¬e = a1›; apply IScalar.eq_of_val_eq; omega)
          | (intro heq; apply ‹¬e = b1›; apply IScalar.eq_of_val_eq; omega)
          | (intro hc; rcases hc with hc | hc
             · exact ‹¬e = a1› (IScalar.eq_of_val_eq (by omega))
             · exact ‹¬e = b1› (IScalar.eq_of_val_eq (by omega)))))

end U2rs
