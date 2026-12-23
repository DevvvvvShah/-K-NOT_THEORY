import U2rs.Proofs.Update2Split
import U2rs.Proofs.Push
import U2rs.Proofs.Psi

/-! # (A) Assembly of `update2`, first/last axis invariants `LaOk`/`FaOk`, and `Update2Frame`

This file completes Surface A (`SPRINT.md`):
1. `LaOk s st` and `FaOk s st`: Rust arrays `la[A]` and `fa[A]` track the most headward / most
   tailward signed index on each axis `A < 3` (matching L42's `firstOnAxis` on `st.backL` /
   `st.fwdL`). We prove preservation across `step_push` (head and tail), restoration across
   `step_pop` (via `push_pop_head` / `push_pop_tail`), and direct derivation of the `hla`
   precondition required by `upd_curtain_head` / `upd_curtain_tail`.
2. `Update2Frame` and `WalkFrame`: exact frame predicates showing `update2` leaves all fields
   needed by `Rel`, `Inv`, `LaOk`, `FaOk`, and `step_pop` unchanged (modifying only `obs` at
   slots `≥ s.nobs`, `nobs`, `pend` at row `t`, `npend` at index `t`, `nwit`, `aot_l`, `gw`, `st`,
   and never touching `cdef` or `zr4`).
3. `update2_head_spec` / `update2_tail_spec` and `update2_head` / `update2_tail`: thread state
   through `u2loop_spec` -> `lt_spec` -> `upd_curtain_head/tail` -> `upd_psi_head/tail` ->
   `upd_crank_off` -> `upd_tau_off` -> `upd2Tail_spec` (`obs_fine_from`, Surface B `aot_ok`,
   Surface D `gwalk3`) via `Update2Split.update2_eq_split2`.
-/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs

/-! ## 1. List and WP helpers -/

theorem getElem_eq_bang {α} [Inhabited α] (l : List α) {n m : Nat} (h : n < l.length) (he : n = m) :
    l[n]'h = l[m]! := by
  subst he
  exact (gb l n h).symm

theorem getElem!_append_single {α} [Inhabited α] (L : List α) (d : α) (p : Nat) :
    (L ++ [d])[p]! = if p < L.length then L[p]! else if p = L.length then d else default := by
  by_cases h1 : p < L.length
  · rw [if_pos h1]
    have hlt : p < (L ++ [d]).length := by simp; omega
    rw [gb _ _ hlt, gb _ _ h1, List.getElem_append_left h1]
  · rw [if_neg h1]
    by_cases h2 : p = L.length
    · subst h2
      rw [if_pos rfl]
      have hlt : L.length < (L ++ [d]).length := by simp
      rw [gb _ _ hlt, List.getElem_append_right (le_refl _)]
      simp
    · rw [if_neg h2]
      have hge : (L ++ [d]).length ≤ p := by simp; omega
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none hge]
      rfl

theorem ax_lt_three {d : Nat} (hd : d < 6) : ax d < 3 := by
  unfold ax
  rcases (show d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem wp_spec_to_exists {α : Type} {e : Result α} {P : α → Prop} (h : WP.spec e P) :
    ∃ r, e = ok r ∧ P r := by
  cases e with
  | ret v => exact ⟨v, rfl, (WP.spec_ok v).mp h⟩
  | vis err k => exact ((WP.spec_vis err k).mp h).elim
  | div => exact (WP.spec_div.mp h).elim

/-! ## 2. `LaOk` and `FaOk`: first/last index per axis -/

/-- `LaOk s st`: for each axis `A < 3`, `s.la[A]` holds the signed index `(H - 1 - p)` of the
first letter on axis `A` in `st.backL` (the most headward letter of axis `A`), or `NONE = 1048576`
if no letter on axis `A` occurs in `st.backL`. -/
def LaOk (s : Srch) (st : L42.St) : Prop :=
  ∀ A < 3,
    ((s.la.val[A]!).val = 1048576 ∧ ∀ p < st.H + st.T, ax st.backL[p]! ≠ A) ∨
    (∃ p < st.H + st.T, (s.la.val[A]!).val = (st.H : Int) - 1 - p ∧
      ax st.backL[p]! = A ∧ ∀ p' < p, ax st.backL[p']! ≠ A)

/-- `FaOk s st`: for each axis `A < 3`, `s.fa[A]` holds the signed index `(-T + p)` of the
first letter on axis `A` in `st.fwdL` (the most tailward letter of axis `A`), or `NONE = 1048576`
if no letter on axis `A` occurs in `st.fwdL`. -/
def FaOk (s : Srch) (st : L42.St) : Prop :=
  ∀ A < 3,
    ((s.fa.val[A]!).val = 1048576 ∧ ∀ p < st.H + st.T, ax st.fwdL[p]! ≠ A) ∨
    (∃ p < st.H + st.T, (s.fa.val[A]!).val = -(st.T : Int) + p ∧
      ax st.fwdL[p]! = A ∧ ∀ p' < p, ax st.fwdL[p']! ≠ A)

/-- Equivalence of `LaOk` with L42's `firstOnAxis` on `st.backL` (via `foa_eq` / `foa_some` / `foa_none`). -/
theorem laOk_iff_firstOnAxis (s : Srch) (st : L42.St) (hbL : st.backL.length = st.H + st.T) :
    LaOk s st ↔ ∀ A < 3,
      (L42.firstOnAxis A st.backL 0 = none ∧ (s.la.val[A]!).val = 1048576) ∨
      (∃ p a, L42.firstOnAxis A st.backL 0 = some (p, a) ∧ (s.la.val[A]!).val = (st.H : Int) - 1 - p) := by
  constructor
  · intro h A hA
    rcases h A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨?_, hval⟩
      cases hfoa : L42.firstOnAxis A st.backL 0 with
      | none => rfl
      | some pa =>
        obtain ⟨q, -, hq, hget, hqax, -⟩ := foa_some A st.backL 0 pa.1 pa.2 hfoa
        rw [← hget] at hqax
        exact absurd hqax (hall q (by omega))
    · right
      exact ⟨p, st.backL[p]!, foa_eq A st.backL p (by omega) hax hfirst, hval⟩
  · intro h A hA
    rcases h A hA with ⟨hfoa, hval⟩ | ⟨p, a, hfoa, hval⟩
    · exact Or.inl ⟨hval, fun q hq => foa_none A st.backL 0 hfoa q (by omega)⟩
    · obtain ⟨q, hqp, hqlt, hget, hax, hfirst⟩ := foa_some A st.backL 0 p a hfoa
      simp only [Nat.zero_add] at hqp
      subst q
      exact Or.inr ⟨p, by omega, hval, by rw [hget]; exact hax, hfirst⟩

/-- Equivalence of `FaOk` with L42's `firstOnAxis` on `st.fwdL`. -/
theorem faOk_iff_firstOnAxis (s : Srch) (st : L42.St) (hfL : st.fwdL.length = st.H + st.T) :
    FaOk s st ↔ ∀ A < 3,
      (L42.firstOnAxis A st.fwdL 0 = none ∧ (s.fa.val[A]!).val = 1048576) ∨
      (∃ p a, L42.firstOnAxis A st.fwdL 0 = some (p, a) ∧ (s.fa.val[A]!).val = -(st.T : Int) + p) := by
  constructor
  · intro h A hA
    rcases h A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨?_, hval⟩
      cases hfoa : L42.firstOnAxis A st.fwdL 0 with
      | none => rfl
      | some pa =>
        obtain ⟨q, -, hq, hget, hqax, -⟩ := foa_some A st.fwdL 0 pa.1 pa.2 hfoa
        rw [← hget] at hqax
        exact absurd hqax (hall q (by omega))
    · right
      exact ⟨p, st.fwdL[p]!, foa_eq A st.fwdL p (by omega) hax hfirst, hval⟩
  · intro h A hA
    rcases h A hA with ⟨hfoa, hval⟩ | ⟨p, a, hfoa, hval⟩
    · exact Or.inl ⟨hval, fun q hq => foa_none A st.fwdL 0 hfoa q (by omega)⟩
    · obtain ⟨q, hqp, hqlt, hget, hax, hfirst⟩ := foa_some A st.fwdL 0 p a hfoa
      simp only [Nat.zero_add] at hqp
      subst q
      exact Or.inr ⟨p, by omega, hval, by rw [hget]; exact hax, hfirst⟩

/-- Derive the `hla` hypothesis of `upd_curtain_head` from `LaOk`. -/
theorem laOk_to_hla {s : Srch} {st : L42.St} {d : Nat} {ola : Std.I32}
    (hLa : LaOk s st) (hd6 : d < 6) (hola : ola = s.la.val[ax d]!) :
    (ola.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.backL[p]! ≠ ax d) ∨
    (∃ p < st.H + st.T, ola.val = (st.H : Int) - 1 - p ∧ ax st.backL[p]! = ax d ∧
      ∀ p' < p, ax st.backL[p']! ≠ ax d) := by
  rw [hola]
  exact hLa (ax d) (ax_lt_three hd6)

/-- Derive the `hla` hypothesis of `upd_curtain_tail` from `FaOk`. -/
theorem faOk_to_hla {s : Srch} {st : L42.St} {d : Nat} {ofa : Std.I32}
    (hFa : FaOk s st) (hd6 : d < 6) (hofa : ofa = s.fa.val[ax d]!) :
    (ofa.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.fwdL[p]! ≠ ax d) ∨
    (∃ p < st.H + st.T, ofa.val = -(st.T : Int) + p ∧ ax st.fwdL[p]! = ax d ∧
      ∀ p' < p, ax st.fwdL[p']! ≠ ax d) := by
  rw [hofa]
  exact hFa (ax d) (ax_lt_three hd6)

/-! ### Preservation of `LaOk` / `FaOk` across `step_push` and `step_pop` -/

theorem backL_cons_hd {st st' : L42.St} {d : Nat} (hhd : st'.hd = d :: st.hd) (htd : st'.td = st.td) :
    st'.backL = d :: st.backL := by
  unfold L42.St.backL
  simp [hhd, htd]

theorem fwdL_append_hd {st st' : L42.St} {d : Nat} (hhd : st'.hd = d :: st.hd) (htd : st'.td = st.td) :
    st'.fwdL = st.fwdL ++ [d] := by
  unfold L42.St.fwdL
  simp [hhd, htd, List.append_assoc]

theorem fwdL_cons_td {st st' : L42.St} {d : Nat} (hhd : st'.hd = st.hd) (htd : st'.td = d :: st.td) :
    st'.fwdL = d :: st.fwdL := by
  unfold L42.St.fwdL
  simp [hhd, htd]

theorem backL_append_td {st st' : L42.St} {d : Nat} (hhd : st'.hd = st.hd) (htd : st'.td = d :: st.td) :
    st'.backL = st.backL ++ [d] := by
  unfold L42.St.backL
  simp [hhd, htd, List.append_assoc]

/-- `LaOk` is preserved by `step_push` on the head side (side 0). -/
theorem laOk_push_head {s0 s1 : Srch} {sv : u2rs.search.StepSave} {st st' : L42.St}
    {d : Nat} {au : Std.Usize}
    (hLa : LaOk s0 st) (hB : PushPostB s0 au (sv, s1))
    (hnh : s0.nh.val = st.H) (hau : au.val = ax d) (hd6 : d < 6)
    (hH' : st'.H = st.H + 1) (hT' : st'.T = st.T) (hbL' : st'.backL = d :: st.backL) :
    LaOk s1 st' := by
  obtain ⟨-, h_la, -, -, -⟩ := hB
  have hau3 : au.val < 3 := by rw [hau]; exact ax_lt_three hd6
  have hla_len : s0.la.val.length = 3 := by simp
  intro A hA
  have hget : (s1.la.val[A]!).val = if A = au.val then s0.nh.val else (s0.la.val[A]!).val := by
    rw [h_la, Std.Array.set_val_eq, gsetv _ _ _ _ (by omega)]
    split <;> rfl
  rw [hget]
  by_cases hAau : A = au.val
  · rw [if_pos hAau]
    right
    refine ⟨0, by omega, by omega, ?_, fun p' hp' => by omega⟩
    rw [hbL']; simp [hAau, hau]
  · rw [if_neg hAau]
    rcases hLa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨hval, fun p hp => ?_⟩
      rw [hbL']
      cases p with
      | zero => simp; intro he; exact hAau (by omega)
      | succ q => simp only [List.getElem!_cons_succ]; exact hall q (by omega)
    · right
      refine ⟨p + 1, by omega, by omega, ?_, ?_⟩
      · rw [hbL']; simp only [List.getElem!_cons_succ]; exact hax
      · intro p' hp'
        rw [hbL']
        cases p' with
        | zero => simp; intro he; exact hAau (by omega)
        | succ q' => simp only [List.getElem!_cons_succ]; exact hfirst q' (by omega)

/-- `FaOk` is preserved by `step_push` on the head side (side 0). -/
theorem faOk_push_head {s0 s1 : Srch} {sv : u2rs.search.StepSave} {st st' : L42.St}
    {d : Nat} {au : Std.Usize}
    (hFa : FaOk s0 st) (hB : PushPostB s0 au (sv, s1))
    (hnh : s0.nh.val = st.H) (hHT : st.H + st.T ≤ 48) (hau : au.val = ax d) (hd6 : d < 6)
    (hH' : st'.H = st.H + 1) (hT' : st'.T = st.T)
    (hfL : st.fwdL.length = st.H + st.T) (hfL' : st'.fwdL = st.fwdL ++ [d]) :
    FaOk s1 st' := by
  obtain ⟨-, -, h_fa, -, -⟩ := hB
  have hau3 : au.val < 3 := by rw [hau]; exact ax_lt_three hd6
  have hfa_len : s0.fa.val.length = 3 := by simp
  intro A hA
  by_cases hAau : A = au.val
  · rcases hFa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · have hcond : (s0.fa.val[au.val]!).val = 1048576 := by rw [← hAau]; exact hval
      rw [if_pos hcond] at h_fa
      have hget : (s1.fa.val[A]!).val = s0.nh.val := by
        rw [h_fa, Std.Array.set_val_eq, gsetv _ _ _ _ (by omega), if_pos hAau]
      right
      refine ⟨st.H + st.T, by omega, by rw [hget]; omega, ?_, ?_⟩
      · rw [hfL', getElem!_append_single, hfL, if_neg (by omega), if_pos rfl]
        omega
      · intro p' hp'
        rw [hfL', getElem!_append_single, hfL, if_pos hp']
        exact hall p' hp'
    · have hcond : (s0.fa.val[au.val]!).val ≠ 1048576 := by rw [← hAau]; omega
      rw [if_neg hcond] at h_fa
      right
      refine ⟨p, by omega, by rw [h_fa]; omega, ?_, ?_⟩
      · rw [hfL', getElem!_append_single, hfL, if_pos hp]
        exact hax
      · intro p' hp'
        rw [hfL', getElem!_append_single, hfL, if_pos (by omega)]
        exact hfirst p' hp'
  · have hget : (s1.fa.val[A]!).val = (s0.fa.val[A]!).val := by
      rw [h_fa]
      split
      · rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by omega), if_neg hAau]
      · rfl
    rw [hget]
    rcases hFa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨hval, fun p hp => ?_⟩
      rw [hfL', getElem!_append_single, hfL]
      by_cases hlt : p < st.H + st.T
      · rw [if_pos hlt]; exact hall p hlt
      · rw [if_neg hlt, if_pos (by omega)]
        intro he; exact hAau (by omega)
    · right
      refine ⟨p, by omega, by omega, ?_, ?_⟩
      · rw [hfL', getElem!_append_single, hfL, if_pos hp]
        exact hax
      · intro p' hp'
        rw [hfL', getElem!_append_single, hfL, if_pos (by omega)]
        exact hfirst p' hp'

/-- `FaOk` is preserved by `step_push` on the tail side (side 1). -/
theorem faOk_push_tail {s0 s1 : Srch} {sv : u2rs.search.StepSave} {st st' : L42.St}
    {dr nxr : Std.I32} {d : Nat} {au : Std.Usize}
    (hFa : FaOk s0 st) (hT : PushPostT s0 dr nxr au (sv, s1))
    (hnt : s0.nt.val = st.T) (hau : au.val = ax d) (hd6 : d < 6)
    (hH' : st'.H = st.H) (hT' : st'.T = st.T + 1) (hfL' : st'.fwdL = d :: st.fwdL) :
    FaOk s1 st' := by
  obtain ⟨-, -, -, -, hli, -, -, h_fa, -, -, -⟩ := hT
  have hau3 : au.val < 3 := by rw [hau]; exact ax_lt_three hd6
  have hfa_len : s0.fa.val.length = 3 := by simp
  intro A hA
  have hget : (s1.fa.val[A]!).val = if A = au.val then sv.li.val else (s0.fa.val[A]!).val := by
    rw [h_fa, Std.Array.set_val_eq, gsetv _ _ _ _ (by omega)]
    split <;> rfl
  rw [hget]
  by_cases hAau : A = au.val
  · rw [if_pos hAau]
    right
    refine ⟨0, by omega, by rw [hli]; omega, ?_, fun p' hp' => by omega⟩
    rw [hfL']; simp [hAau, hau]
  · rw [if_neg hAau]
    rcases hFa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨hval, fun p hp => ?_⟩
      rw [hfL']
      cases p with
      | zero => simp; intro he; exact hAau (by omega)
      | succ q => simp only [List.getElem!_cons_succ]; exact hall q (by omega)
    · right
      refine ⟨p + 1, by omega, by omega, ?_, ?_⟩
      · rw [hfL']; simp only [List.getElem!_cons_succ]; exact hax
      · intro p' hp'
        rw [hfL']
        cases p' with
        | zero => simp; intro he; exact hAau (by omega)
        | succ q' => simp only [List.getElem!_cons_succ]; exact hfirst q' (by omega)

/-- `LaOk` is preserved by `step_push` on the tail side (side 1). -/
theorem laOk_push_tail {s0 s1 : Srch} {sv : u2rs.search.StepSave} {st st' : L42.St}
    {dr nxr : Std.I32} {d : Nat} {au : Std.Usize}
    (hLa : LaOk s0 st) (hT : PushPostT s0 dr nxr au (sv, s1))
    (hnt : s0.nt.val = st.T) (hHT : st.H + st.T ≤ 48) (hau : au.val = ax d) (hd6 : d < 6)
    (hH' : st'.H = st.H) (hT' : st'.T = st.T + 1)
    (hbL : st.backL.length = st.H + st.T) (hbL' : st'.backL = st.backL ++ [d]) :
    LaOk s1 st' := by
  obtain ⟨-, -, -, -, hli, -, -, -, h_la, -, -⟩ := hT
  have hau3 : au.val < 3 := by rw [hau]; exact ax_lt_three hd6
  have hla_len : s0.la.val.length = 3 := by simp
  intro A hA
  by_cases hAau : A = au.val
  · rcases hLa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · have hcond : (s0.la.val[au.val]!).val = 1048576 := by rw [← hAau]; exact hval
      rw [if_pos hcond] at h_la
      have hget : (s1.la.val[A]!).val = sv.li.val := by
        rw [h_la, Std.Array.set_val_eq, gsetv _ _ _ _ (by omega), if_pos hAau]
      right
      refine ⟨st.H + st.T, by omega, by rw [hget, hli]; omega, ?_, ?_⟩
      · rw [hbL', getElem!_append_single, hbL, if_neg (by omega), if_pos rfl]
        omega
      · intro p' hp'
        rw [hbL', getElem!_append_single, hbL, if_pos hp']
        exact hall p' hp'
    · have hcond : (s0.la.val[au.val]!).val ≠ 1048576 := by rw [← hAau]; omega
      rw [if_neg hcond] at h_la
      right
      refine ⟨p, by omega, by rw [h_la]; omega, ?_, ?_⟩
      · rw [hbL', getElem!_append_single, hbL, if_pos hp]
        exact hax
      · intro p' hp'
        rw [hbL', getElem!_append_single, hbL, if_pos (by omega)]
        exact hfirst p' hp'
  · have hget : (s1.la.val[A]!).val = (s0.la.val[A]!).val := by
      rw [h_la]
      split
      · rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by omega), if_neg hAau]
      · rfl
    rw [hget]
    rcases hLa A hA with ⟨hval, hall⟩ | ⟨p, hp, hval, hax, hfirst⟩
    · left
      refine ⟨hval, fun p hp => ?_⟩
      rw [hbL', getElem!_append_single, hbL]
      by_cases hlt : p < st.H + st.T
      · rw [if_pos hlt]; exact hall p hlt
      · rw [if_neg hlt, if_pos (by omega)]
        intro he; exact hAau (by omega)
    · right
      refine ⟨p, by omega, by omega, ?_, ?_⟩
      · rw [hbL', getElem!_append_single, hbL, if_pos hp]
        exact hax
      · intro p' hp'
        rw [hbL', getElem!_append_single, hbL, if_pos (by omega)]
        exact hfirst p' hp'

/-- `LaOk` and `FaOk` are restored by `step_pop` on the head side (via `push_pop_head`). -/
theorem laOk_faOk_pop_head {s0 s1 s2 s3 : Srch} {sv : u2rs.search.StepSave} {st : L42.St}
    {d nx : Std.I32} {au : Std.Usize} {fchg : Bool}
    (hLa : LaOk s0 st) (hFa : FaOk s0 st)
    (hocc : s0.occ.val.length = 131072) (hcinf : s0.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hA : PushPostA s0 d nx (sv, s1)) (hB : PushPostB s0 au (sv, s1))
    (hs2 : s2.occ = s1.occ ∧ s2.cinf = s1.cinf ∧ s2.nh = s1.nh ∧ s2.nt = s1.nt ∧ s2.cnt = s1.cnt ∧
      s2.fa = s1.fa ∧ s2.la = s1.la)
    (hP : PopPost s2 0#i32 au nx sv fchg s3)
    (hfree : s0.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s0.cinf.val[nx.val.toNat]!).val < 128) :
    LaOk s3 st ∧ FaOk s3 st := by
  obtain ⟨-, -, -, -, -, hfa, hla⟩ :=
    push_pop_head s0 s1 s2 s3 sv d nx au fchg hocc hcinf hnx hau hA hB hs2 hP hfree hcin
  exact ⟨by unfold LaOk; rw [hla]; exact hLa, by unfold FaOk; rw [hfa]; exact hFa⟩

/-- `LaOk` and `FaOk` are restored by `step_pop` on the tail side (via `push_pop_tail`). -/
theorem laOk_faOk_pop_tail {s0 s1 s2 s3 : Srch} {sv : u2rs.search.StepSave} {st : L42.St}
    {d nx side : Std.I32} {au : Std.Usize} {fchg : Bool} (hside : side ≠ 0#i32)
    (hLa : LaOk s0 st) (hFa : FaOk s0 st)
    (hocc : s0.occ.val.length = 131072) (hcinf : s0.cinf.val.length = 131072)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hau : au.val < 3)
    (hT : PushPostT s0 d nx au (sv, s1))
    (hs2 : s2.occ = s1.occ ∧ s2.cinf = s1.cinf ∧ s2.nh = s1.nh ∧ s2.nt = s1.nt ∧ s2.cnt = s1.cnt ∧
      s2.fa = s1.fa ∧ s2.la = s1.la)
    (hP : PopPost s2 side au nx sv fchg s3)
    (hfree : s0.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s0.cinf.val[nx.val.toNat]!).val < 128) :
    LaOk s3 st ∧ FaOk s3 st := by
  obtain ⟨-, -, -, -, -, hfa, hla⟩ :=
    push_pop_tail s0 s1 s2 s3 sv d nx au fchg side hside hocc hcinf hnx hau hT hs2 hP hfree hcin
  exact ⟨by unfold LaOk; rw [hla]; exact hLa, by unfold FaOk; rw [hfa]; exact hFa⟩

/-- Occupancy relation `L42.occ' occ nx` after `step_push` sets `occ[nx] = 1`. -/
theorem occ_after_push {s0 s1 : Srch} {occ : _root_.Array Bool} {st : L42.St} {N nx : Nat}
    (hRel : Rel s0 occ st N) (hocc_len : s0.occ.val.length = 131072)
    (hnx : nx < 131072) (hset : s1.occ.val = s0.occ.val.set nx 1#u8) :
    ∀ p < 131072, ((s1.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true) := by
  intro p hp
  rw [hset, gsetv _ _ _ _ (by omega)]
  unfold L42.occ'
  rw [Bool.or_eq_true, beq_iff_eq]
  by_cases hpn : p = nx
  · subst hpn
    simp
  · rw [if_neg hpn]
    have := hRel.occR p hp
    constructor
    · intro h; exact Or.inr (this.mp h)
    · rintro (h | h)
      · exact absurd h hpn
      · exact this.mpr h

/-! ## 3. Frames (`Update2Frame`, `WalkFrame`) and `AddPost` preservation -/

/-- All pending obligation indices in row `t` (`0 .. nn - 1`) are strictly below `nobs`. -/
def PendLtNobs (pend : alloc.vec.Vec (Std.Array Std.I32 224#usize)) (t nn nobs : Nat) : Prop :=
  ∀ k < nn, (pent pend t k).toNat < nobs

/-- Frame of `update2` at depth `t`: every field needed by `Rel`, `Inv`, `LaOk`, `FaOk`, and
`step_pop` is unchanged (including `cdef` and `zr4`, which `update2` never touches); only `obs`
at indices `≥ s.nobs`, `nobs`, `pend` at row `t`, `npend` at index `t`, `nwit`, `aot_l`, `gw`,
and `st` may change. -/
structure Update2Frame (s s2 : Srch) (t : Nat) : Prop where
  c : s2.c = s.c
  allowed : s2.allowed = s.allowed
  occ : s2.occ = s.occ
  cinf : s2.cinf = s.cinf
  cobl : s2.cobl = s.cobl
  pb : s2.pb = s.pb
  lb : s2.lb = s.lb
  nh : s2.nh = s.nh
  nt : s2.nt = s.nt
  cnt : s2.cnt = s.cnt
  fa : s2.fa = s.fa
  la : s2.la = s.la
  hd : s2.hd = s.hd
  tl : s2.tl = s.tl
  cdef : s2.cdef = s.cdef
  zr4 : s2.zr4 = s.zr4
  rayidx : s2.rayidx = s.rayidx
  nlo : s2.nlo = s.nlo
  nhi : s2.nhi = s.nhi
  obs_len : s2.obs.val.length = s.obs.val.length
  obs_old : ∀ o (h1 : o < s2.obs.val.length) (h2 : o < s.obs.val.length),
    o < s.nobs.val → s2.obs.val[o] = s.obs.val[o]
  nobs_ge : s.nobs.val ≤ s2.nobs.val
  pend_len : s2.pend.val.length = s.pend.val.length
  pend_old : ∀ j, j ≠ t → s2.pend.val[j]! = s.pend.val[j]!
  npend_old : ∀ j, j ≠ t → s2.npend.val[j]! = s.npend.val[j]!

theorem Update2Frame.refl (s : Srch) (t : Nat) : Update2Frame s s t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, fun _ _ _ _ => rfl, le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Update2Frame.trans {s1 s2 s3 : Srch} {t : Nat}
    (h12 : Update2Frame s1 s2 t) (h23 : Update2Frame s2 s3 t) : Update2Frame s1 s3 t where
  c := h23.c.trans h12.c
  allowed := h23.allowed.trans h12.allowed
  occ := h23.occ.trans h12.occ
  cinf := h23.cinf.trans h12.cinf
  cobl := h23.cobl.trans h12.cobl
  pb := h23.pb.trans h12.pb
  lb := h23.lb.trans h12.lb
  nh := h23.nh.trans h12.nh
  nt := h23.nt.trans h12.nt
  cnt := h23.cnt.trans h12.cnt
  fa := h23.fa.trans h12.fa
  la := h23.la.trans h12.la
  hd := h23.hd.trans h12.hd
  tl := h23.tl.trans h12.tl
  cdef := h23.cdef.trans h12.cdef
  zr4 := h23.zr4.trans h12.zr4
  rayidx := h23.rayidx.trans h12.rayidx
  nlo := h23.nlo.trans h12.nlo
  nhi := h23.nhi.trans h12.nhi
  obs_len := h23.obs_len.trans h12.obs_len
  obs_old := fun o h3 h1 ho => by
    have h2 : o < s2.obs.val.length := by rw [← h23.obs_len]; exact h3
    have ho2 : o < s2.nobs.val := lt_of_lt_of_le ho h12.nobs_ge
    exact (h23.obs_old o h3 h2 ho2).trans (h12.obs_old o h2 h1 ho)
  nobs_ge := le_trans h12.nobs_ge h23.nobs_ge
  pend_len := h23.pend_len.trans h12.pend_len
  pend_old := fun j hj => (h23.pend_old j hj).trans (h12.pend_old j hj)
  npend_old := fun j hj => (h23.npend_old j hj).trans (h12.npend_old j hj)

/-- Projection of `Update2Frame` to the 7-field frame expected by `push_pop_head`/`push_pop_tail`. -/
theorem Update2Frame.to_push_pop {s s2 : Srch} {t : Nat} (h : Update2Frame s s2 t) :
    s2.occ = s.occ ∧ s2.cinf = s.cinf ∧ s2.nh = s.nh ∧ s2.nt = s.nt ∧ s2.cnt = s.cnt ∧
      s2.fa = s.fa ∧ s2.la = s.la :=
  ⟨h.occ, h.cinf, h.nh, h.nt, h.cnt, h.fa, h.la⟩

theorem Update2Frame.preserves_rel {s s2 : Srch} {occ : _root_.Array Bool} {st : L42.St} {N t : Nat}
    (hF : Update2Frame s s2 t) (hR : Rel s occ st N) : Rel s2 occ st N where
  hN := by rw [hF.c]; exact hR.hN
  hH := by rw [hF.nh]; exact hR.hH
  hT := by rw [hF.nt]; exact hR.hT
  hHT := hR.hHT
  hp_len := hR.hp_len
  tp_len := hR.tp_len
  hd_len := hR.hd_len
  td_len := hR.td_len
  hd_small := hR.hd_small
  td_small := hR.td_small
  hp := by rw [hF.pb]; exact hR.hp
  tp := by rw [hF.pb]; exact hR.tp
  hd := by rw [hF.lb]; exact hR.hd
  td := by rw [hF.lb]; exact hR.td
  cx := by rw [hF.cnt]; exact hR.cx
  cy := by rw [hF.cnt]; exact hR.cy
  cz := by rw [hF.cnt]; exact hR.cz
  occR := by rw [hF.occ]; exact hR.occR
  alw := by rw [hF.allowed]; exact hR.alw
  cinfR := by rw [hF.cinf, hF.occ, hF.allowed]; exact hR.cinfR

theorem Update2Frame.preserves_laOk {s s2 : Srch} {st : L42.St} {t : Nat}
    (hF : Update2Frame s s2 t) (h : LaOk s st) : LaOk s2 st := by
  unfold LaOk; rw [hF.la]; exact h

theorem Update2Frame.preserves_faOk {s s2 : Srch} {st : L42.St} {t : Nat}
    (hF : Update2Frame s s2 t) (h : FaOk s st) : FaOk s2 st := by
  unfold FaOk; rw [hF.fa]; exact h

/-- Frame of `gwalk3` (Surface D item 10): changes only `gw` and `st`, restores `cinf`, and
changes nothing else (the epoch counters may grow without a bound). -/
structure WalkFrame (s1 s2 : Srch) : Prop where
  c : s2.c = s1.c
  allowed : s2.allowed = s1.allowed
  occ : s2.occ = s1.occ
  cinf : s2.cinf = s1.cinf
  cobl : s2.cobl = s1.cobl
  pb : s2.pb = s1.pb
  lb : s2.lb = s1.lb
  nh : s2.nh = s1.nh
  nt : s2.nt = s1.nt
  cnt : s2.cnt = s1.cnt
  fa : s2.fa = s1.fa
  la : s2.la = s1.la
  obs : s2.obs = s1.obs
  nobs : s2.nobs = s1.nobs
  pend : s2.pend = s1.pend
  npend : s2.npend = s1.npend
  hd : s2.hd = s1.hd
  tl : s2.tl = s1.tl
  cdef : s2.cdef = s1.cdef
  zr4 : s2.zr4 = s1.zr4
  rayidx : s2.rayidx = s1.rayidx
  nlo : s2.nlo = s1.nlo
  nhi : s2.nhi = s1.nhi
  aot_l : s2.aot_l = s1.aot_l

theorem WalkFrame.to_update2Frame {s1 s2 : Srch} (h : WalkFrame s1 s2) (t : Nat) :
    Update2Frame s1 s2 t where
  c := h.c
  allowed := h.allowed
  occ := h.occ
  cinf := h.cinf
  cobl := h.cobl
  pb := h.pb
  lb := h.lb
  nh := h.nh
  nt := h.nt
  cnt := h.cnt
  fa := h.fa
  la := h.la
  hd := h.hd
  tl := h.tl
  cdef := h.cdef
  zr4 := h.zr4
  rayidx := h.rayidx
  nlo := h.nlo
  nhi := h.nhi
  obs_len := by rw [h.obs]
  obs_old := fun o _ _ _ => by simp only [h.obs]
  nobs_ge := by rw [h.nobs]
  pend_len := by rw [h.pend]
  pend_old := fun j _ => by rw [h.pend]
  npend_old := fun j _ => by rw [h.npend]

theorem WalkFrame.inv {s1 s2 : Srch} (hI : Inv s1) (h : WalkFrame s1 s2) : Inv s2 where
  occ_len := by rw [h.occ]; exact hI.occ_len
  cinf_len := by rw [h.cinf]; exact hI.cinf_len
  allowed_len := by rw [h.allowed]; exact hI.allowed_len
  n_rng := by rw [h.c]; exact hI.n_rng
  nh_rng := by rw [h.nh]; exact hI.nh_rng
  nt_rng := by rw [h.nt]; exact hI.nt_rng
  nht_rng := by rw [h.nh, h.nt, h.c]; exact hI.nht_rng
  cnt_rng := by rw [h.cnt]; exact hI.cnt_rng
  pos_ok := by rw [h.nh, h.nt, h.pb, h.allowed]; exact hI.pos_ok
  pos_dist := by rw [h.nh, h.nt, h.pb]; exact hI.pos_dist
  nobs_rng := by rw [h.nobs]; exact hI.nobs_rng

/-! ### Monotonicity of `addCurtain` / `addCorner` and preservation under `AddPost` -/

theorem addCurtain_sub {occ : _root_.Array Bool} {nx d : Nat} {isTail : Bool} {L V : List Nat}
    {pend0 P1 : List (List Nat)}
    (h : L42.addCurtain occ nx d isTail L V pend0 = some P1) : ∀ ob ∈ pend0, ob ∈ P1 := by
  unfold L42.addCurtain at h
  cases hfoa : L42.firstOnAxis (ax d) L 0 with
  | none =>
    simp only [hfoa, Option.some.injEq] at h
    subst h
    exact fun _ hob => hob
  | some pa =>
    simp only [hfoa] at h
    split at h
    · cases hco : L42.curtainOb occ nx (if isTail then d else pa.2) ((V.drop 1).take (pa.1 - 1)) with
      | none => simp only [hco, Option.some.injEq] at h; subst h; exact fun _ hob => hob
      | some ob =>
        cases ob with
        | nil => simp only [hco] at h; cases h
        | cons a tl => simp only [hco, Option.some.injEq] at h; subst h; intro x hx; simp [hx]
    · simp only [Option.some.injEq] at h; subst h; exact fun _ hob => hob

theorem addCorner_sub {occ : _root_.Array Bool} {nx : Nat} {cs : Option Nat}
    {pend0 P1 : List (List Nat)}
    (h : L42.addCorner occ nx cs pend0 = some P1) : ∀ ob ∈ pend0, ob ∈ P1 := by
  unfold L42.addCorner at h
  cases cs with
  | none =>
    simp only [Option.some.injEq] at h
    subst h
    exact fun _ hob => hob
  | some x =>
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact fun _ hob => hob
    · split at h
      · simp only [Option.some.injEq] at h; subst h; intro ob hob; simp [hob]
      · cases h

theorem AddPost.inv {s s' : Srch} {t nn nn' : Std.Usize} {P1 : List (List Nat)}
    (hI : Inv s) (hAdd : AddPost s s' t nn nn' P1) (hlen : s'.obs.val.length ≤ 224) :
    Inv s' := by
  obtain ⟨hs', -, -, hcase⟩ := hAdd
  have hnobs' : s'.nobs.val ≤ 224 := by
    rcases hcase with ⟨-, he, -⟩ | ⟨-, hinc, -, -, -, h, -⟩
    · rw [he]; exact hI.nobs_rng
    · omega
  exact
    { occ_len := by rw [hs']; exact hI.occ_len
      cinf_len := by rw [hs']; exact hI.cinf_len
      allowed_len := by rw [hs']; exact hI.allowed_len
      n_rng := by rw [hs']; exact hI.n_rng
      nh_rng := by rw [hs']; exact hI.nh_rng
      nt_rng := by rw [hs']; exact hI.nt_rng
      nht_rng := by rw [hs']; exact hI.nht_rng
      cnt_rng := by rw [hs']; exact hI.cnt_rng
      pos_ok := by rw [hs']; exact hI.pos_ok
      pos_dist := by rw [hs']; exact hI.pos_dist
      nobs_rng := hnobs' }

theorem AddPost.pendRel {s s' : Srch} {t nn nn' : Std.Usize} {P0 P1 : List (List Nat)}
    (hPR : PendRel s.obs s.pend t.val nn.val P0)
    (hLt : PendLtNobs s.pend t.val nn.val s.nobs.val)
    (hSub : ∀ ob ∈ P0, ob ∈ P1)
    (hAdd : AddPost s s' t nn nn' P1) :
    PendRel s'.obs s'.pend t.val nn'.val P1 ∧
      PendLtNobs s'.pend t.val nn'.val s'.nobs.val := by
  obtain ⟨-, hobs_len, hobs_eq, hcase⟩ := hAdd
  rcases hcase with ⟨hnn', hnobs', hpend'⟩ | ⟨hnn', hnobs', -, hpend_eq, hpend_new, hslot, hwf_new, hob_new⟩
  · subst hnn'
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [hpend']
      obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hPR k hk
      have hne : (pent s.pend t.val k).toNat ≠ s.nobs.val := by
        have := hLt k hk; omega
      have hlt' : (pent s.pend t.val k).toNat < s'.obs.val.length := by omega
      have hob_eq := hobs_eq _ hlt' hlt hne
      refine ⟨h0, hlt', by rw [hob_eq]; exact hwf, ob, hSub ob hob, ?_⟩
      intro x hx
      rw [hob_eq]
      exact hsite x hx
    · intro k hk
      rw [hpend', hnobs']
      exact hLt k hk
  · refine ⟨?_, ?_⟩
    · intro k hk
      by_cases hkn : k < nn.val
      · have hpe : pent s'.pend t.val k = pent s.pend t.val k := hpend_eq t.val k (Or.inr (by omega))
        rw [hpe]
        obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hPR k hkn
        have hne : (pent s.pend t.val k).toNat ≠ s.nobs.val := by
          have := hLt k hkn; omega
        have hlt' : (pent s.pend t.val k).toNat < s'.obs.val.length := by omega
        have hob_eq := hobs_eq _ hlt' hlt hne
        refine ⟨h0, hlt', by rw [hob_eq]; exact hwf, ob, hSub ob hob, ?_⟩
        intro x hx
        rw [hob_eq]
        exact hsite x hx
      · have hkeq : k = nn.val := by omega
        subst hkeq
        rw [hpend_new]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · simpa using hslot
        · simpa using hwf_new
        · obtain ⟨ob, hob, hsite⟩ := hob_new
          exact ⟨ob, hob, fun x hx => by simpa using hsite x hx⟩
    · intro k hk
      by_cases hkn : k < nn.val
      · have hpe : pent s'.pend t.val k = pent s.pend t.val k := hpend_eq t.val k (Or.inr (by omega))
        rw [hpe]
        have := hLt k hkn
        omega
      · have hkeq : k = nn.val := by omega
        subst hkeq
        rw [hpend_new]
        omega

theorem AddPost.frame {s s' : Srch} {t nn nn' : Std.Usize} {P1 : List (List Nat)}
    (hAdd : AddPost s s' t nn nn' P1) : Update2Frame s s' t.val := by
  obtain ⟨hs', hobs_len, hobs_eq, hcase⟩ := hAdd
  have hnobs_ge : s.nobs.val ≤ s'.nobs.val := by
    rcases hcase with ⟨-, he, -⟩ | ⟨-, he, -⟩
    · rw [he]
    · omega
  have hpend_len : s'.pend.val.length = s.pend.val.length := by
    rcases hcase with ⟨-, -, he⟩ | ⟨-, -, hl, -⟩
    · rw [he]
    · exact hl
  have hpend_old : ∀ j, j ≠ t.val → s'.pend.val[j]! = s.pend.val[j]! := by
    intro j hj
    rcases hcase with ⟨-, -, he⟩ | ⟨-, -, -, hpe, -⟩
    · rw [he]
    · apply Std.Array.ext
      have hl1 : (s'.pend.val[j]!).val.length = 224 := by simp
      have hl2 : (s.pend.val[j]!).val.length = 224 := by simp
      refine list_ext_bang (by omega) (fun k hk => ?_)
      apply IScalar.eq_of_val_eq
      exact hpe j k (Or.inl hj)
  exact
    { c := by rw [hs']
      allowed := by rw [hs']
      occ := by rw [hs']
      cinf := by rw [hs']
      cobl := by rw [hs']
      pb := by rw [hs']
      lb := by rw [hs']
      nh := by rw [hs']
      nt := by rw [hs']
      cnt := by rw [hs']
      fa := by rw [hs']
      la := by rw [hs']
      hd := by rw [hs']
      tl := by rw [hs']
      cdef := by rw [hs']
      zr4 := by rw [hs']
      rayidx := by rw [hs']
      nlo := by rw [hs']
      nhi := by rw [hs']
      obs_len := hobs_len
      obs_old := fun o h1 h2 ho => hobs_eq o h1 h2 (by omega)
      nobs_ge := hnobs_ge
      pend_len := hpend_len
      pend_old := hpend_old
      npend_old := fun _ _ => by rw [hs'] }

/-! ## 4. Filter loop (`u2loop_spec`), `lt`, `upd_crank`, `upd_tau` -/

theorem mem_filter_not_contains {P0 : List (List Nat)} {nx : Nat} {ob : List Nat}
    (hob : ob ∈ P0) (hnot : nx ∉ ob) :
    ob ∈ P0.filter (fun o => !o.contains nx) := by
  rw [List.mem_filter]
  refine ⟨hob, ?_⟩
  simp [hnot]

/-- Connect `u2loop_spec`'s postcondition to `PendRel` and `PendLtNobs` on the filtered list `P_filt`. -/
theorem pendRel_of_u2loop {s : Srch} {t no nn : Std.Usize} {nx : Std.I32}
    {v : alloc.vec.Vec (Std.Array Std.I32 224#usize)} {P0 P_filt : List (List Nat)}
    (hnx0 : 0 ≤ nx.val)
    (hP0 : PendRel s.obs s.pend (t.val - 1) no.val P0)
    (hLt0 : PendLtNobs s.pend (t.val - 1) no.val s.nobs.val)
    (hfilt : ∀ ob ∈ P0, nx.val.toNat ∉ ob → ob ∈ P_filt)
    (hkeep : ∀ k < nn.val, ∃ a < no.val, pent v t.val k = pent s.pend (t.val - 1) a ∧
      ∀ h : (pent s.pend (t.val - 1) a).toNat < s.obs.val.length,
        ∀ u < (s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).cnt.val,
          ((s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).site.val[u]!) ≠ nx) :
    PendRel s.obs v t.val nn.val P_filt ∧ PendLtNobs v t.val nn.val s.nobs.val := by
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨a, ha, hpe, hne⟩ := hkeep k hk
    obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hP0 a ha
    rw [hpe]
    refine ⟨h0, hlt, hwf, ob, hfilt ob hob ?_, hsite⟩
    intro hmem
    obtain ⟨u, hu, hux⟩ := hsite nx.val.toNat hmem
    have hneq := hne hlt u hu
    apply hneq
    apply IScalar.eq_of_val_eq
    omega
  · intro k hk
    obtain ⟨a, ha, hpe, -⟩ := hkeep k hk
    rw [hpe]
    exact hLt0 a ha

/-- With `-crank` off (`s.c.crank = false`), `upd_crank` is a no-op returning `((true, nn), s)`. -/
theorem upd_crank_off (s : Srch) (side li : Std.I32) (t nn : Std.Usize) (e : Std.I32)
    (hcr : s.c.crank = false) :
    u2rs.search.Search.upd_crank s side li t nn e ⦃ p => p = ((true, nn), s) ⦄ := by
  unfold u2rs.search.Search.upd_crank
  rw [hcr]
  simp only [Bool.false_eq_true, ite_false, WP.spec_ok]

/-- With `-tau 0` (`s.c.tau.val = 0`), `upd_tau` is a no-op returning `((true, nn), s)`. -/
theorem upd_tau_off (s : Srch) (t : Std.Usize) (r1 : Std.I32) (nn : Std.Usize)
    (htau : s.c.tau.val = 0) :
    u2rs.search.Search.upd_tau s t r1 nn ⦃ p => p = ((true, nn), s) ⦄ := by
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  unfold u2rs.search.Search.upd_tau
  rw [htau0]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

/-! ## 5. External surface hypotheses (`ObsFine`, Surface B `aot_ok`, Surface D `gwalk3`) -/

/-- Hypothesis capturing `obs_fine_from_spec` at `(t, nn, r1)`. -/
def FineHyp (s : Srch) (t : Std.Usize) (r1 : Std.I32) (P2 : List (List Nat)) : Prop :=
  ∀ s' (nn : Std.Usize),
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    u2rs.search.Search.obs_fine_from s' t 0#usize nn r1 ⦃ b => b = true ⦄

/-- Hypothesis capturing Surface B (`aot_ok_spec`): when `aot` is enabled, `aot_ok` returns `true`,
updates only `aot_l`, and establishes `AotP` (e.g. `AotLow`) for Surface D. -/
def AotHyp (s : Srch) (t : Std.Usize) (P2 : List (List Nat)) (AotP : Srch → Prop) : Prop :=
  ∀ s' (nn : Std.Usize),
    s'.c.aot = true →
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    u2rs.search.Search.aot_ok s' t nn ⦃ p =>
      p.1 = true ∧ (∃ l1, p.2 = { s' with aot_l := l1 }) ∧ AotP p.2 ⦄

/-- Hypothesis capturing Surface D (`gwalk3_not_dead`): when walk search runs, `gwalk3` returns
`false` (not dead) and satisfies `WalkFrame`. -/
def WalkHyp (s : Srch) (t : Std.Usize) (r1 : Std.I32) (P2 : List (List Nat))
    (AotP : Srch → Prop) : Prop :=
  ∀ s' (nn : Std.Usize),
    s'.c.walk = true → s'.c.walk_lo.val ≤ r1.val → r1.val ≤ s'.c.walk_hi.val →
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    (s'.c.aot = true → AotP s') →
    u2rs.gw3.Search.gwalk3 s' r1 t nn ⦃ p => p.1 = false ∧ WalkFrame s' p.2 ⦄

/-! ## 6. Tail (`upd2Tail_spec`), middle (`upd2Mid`), and full `update2` specs -/

set_option maxHeartbeats 800000 in
/-- With `-lib` off the library stage returns the node unchanged. -/
theorem upd_lib_off (s : Srch) (side li : Std.I32) (t nn : Std.Usize) (h : s.c.lib = false) :
    u2rs.search.Search.upd_lib s side li t nn = ok ((true, nn), s) := by
  unfold u2rs.search.Search.upd_lib
  simp [h]

theorem upd2Tail_off (s4 : Srch) (side li : Std.I32) (t nn4 : Std.Usize) (r1 : Std.I32) (h : s4.c.lib = false) :
    upd2Tail s4 side li t nn4 r1 = upd2Tail0 s4 t nn4 r1 := by
  unfold upd2Tail
  rw [upd_lib_off s4 side li t nn4 h]
  simp only [bind_ok]
  rfl

/-- Specification of `upd2Tail` (everything after the tau stage: `npend[t] := nn4`,
`obs_fine_from`, optional `aot_ok`, `nwit[t] := 0`, `-notour`, optional `gwalk3`). -/
theorem upd2Tail_spec (s_orig self4 : Srch) (side li : Std.I32) (t nn4 : Std.Usize) (r1 : Std.I32)
    (hlib : self4.c.lib = false)
    (P2 : List (List Nat)) (AotP : Srch → Prop)
    (ht58 : t.val < 58) (hnn4 : nn4.val ≤ 224) (htour : self4.c.tour = false)
    (hI4 : Inv self4) (hFr4 : Update2Frame s_orig self4 t.val)
    (hPR4 : PendRel self4.obs self4.pend t.val nn4.val P2)
    (hLt4 : PendLtNobs self4.pend t.val nn4.val self4.nobs.val)
    (hAotP_nwit : ∀ s' a2, AotP s' → AotP { s' with nwit := a2 })
    (hFine : FineHyp s_orig t r1 P2)
    (hAot : AotHyp s_orig t P2 AotP)
    (hWalk : WalkHyp s_orig t r1 P2 AotP) :
    upd2Tail self4 side li t nn4 r1 ⦃ p =>
      p.1 = true ∧ Inv p.2 ∧ Update2Frame s_orig p.2 t.val ∧
      p.2.npend.val[t.val]! = nn4 ∧
      PendRel p.2.obs p.2.pend t.val nn4.val P2 ∧
      PendLtNobs p.2.pend t.val nn4.val p.2.nobs.val ⦄ := by
  unfold upd2Tail
  rw [upd_lib_off self4 side li t nn4 hlib]
  simp only [bind_ok]
  show upd2Tail0 self4 t nn4 r1 ⦃ _ ⦄
  unfold upd2Tail0
  step as ⟨a1, ha1⟩
  have ha1_t : a1.val[t.val]! = nn4 := by
    rw [ha1, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl]
  have ha1_ne : ∀ j, j ≠ t.val → a1.val[j]! = self4.npend.val[j]! := by
    intro j hj
    rw [ha1, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_neg hj]
  let s_np : Srch := { self4 with npend := a1 }
  have hI_np : Inv s_np :=
    { occ_len := hI4.occ_len, cinf_len := hI4.cinf_len, allowed_len := hI4.allowed_len
      n_rng := hI4.n_rng, nh_rng := hI4.nh_rng, nt_rng := hI4.nt_rng, nht_rng := hI4.nht_rng
      cnt_rng := hI4.cnt_rng, pos_ok := hI4.pos_ok, pos_dist := hI4.pos_dist
      nobs_rng := hI4.nobs_rng }
  have hFr_np4 : Update2Frame self4 s_np t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := ha1_ne }
  have hFr_np : Update2Frame s_orig s_np t.val := hFr4.trans hFr_np4
  apply WP.spec_bind (hFine s_np nn4 hI_np hFr_np hPR4 hLt4 hnn4)
  intro b hb
  subst hb
  simp only [ite_true]
  have htour' : ¬ (self4.c.tour = true) := by rw [htour]; decide
  by_cases haot : self4.c.aot = true
  · simp only [haot, ite_true]
    apply WP.spec_bind (hAot s_np nn4 haot hI_np hFr_np hPR4 hLt4 hnn4)
    rintro ⟨b1, self5⟩ ⟨hb1, ⟨l1, hself5⟩, hAotP5⟩
    subst hb1
    subst hself5
    have hI5 : Inv { s_np with aot_l := l1 } :=
      { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
        n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
        cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
        nobs_rng := hI_np.nobs_rng }
    have hFr5 : Update2Frame s_orig { s_np with aot_l := l1 } t.val :=
      hFr_np.trans
        { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
          nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
          cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
          obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
          pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
    have hnwit_lt : t.val < ({ s_np with aot_l := l1 } : Srch).nwit.val.length := by
      show t.val < s_np.nwit.val.length
      simp; omega
    apply WP.spec_bind (Array.index_mut_usize_spec ({ s_np with aot_l := l1 } : Srch).nwit t hnwit_lt)
    rintro ⟨_, index_mut_back⟩ hidx
    split
    · rename_i hwalk
      exact absurd hwalk htour'
    · dsimp only
      split
      · rename_i hwalk
        split
        · split
          · have hlo : self4.c.walk_lo.val ≤ r1.val := by scalar_tac
            have hhi : r1.val ≤ self4.c.walk_hi.val := by scalar_tac
            let s_w : Srch := { s_np with aot_l := l1, nwit := index_mut_back 0#usize }
            have hI_w : Inv s_w :=
              { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                nobs_rng := hI5.nobs_rng }
            have hFr_w : Update2Frame s_orig s_w t.val :=
              hFr5.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
            apply WP.spec_bind (hWalk s_w nn4 hwalk hlo hhi hI_w hFr_w hPR4 hLt4 hnn4
              (fun _ => hAotP_nwit _ _ hAotP5))
            rintro ⟨b2, self6⟩ ⟨hb2, hWFr⟩
            subst hb2
            change ok (true, self6) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, hWFr.inv hI_w, hFr_w.trans (hWFr.to_update2Frame t.val), ?_, ?_, ?_⟩
            · rw [hWFr.npend]; exact ha1_t
            · rw [hWFr.obs, hWFr.pend]; exact hPR4
            · rw [hWFr.pend, hWFr.nobs]; exact hLt4
          · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
            · exact
                { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                  n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                  cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                  nobs_rng := hI5.nobs_rng }
            · exact hFr5.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
        · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
          refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
          · exact
              { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                nobs_rng := hI5.nobs_rng }
          · exact hFr5.trans
              { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
      · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
        refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
        · exact
            { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
              n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
              cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
              nobs_rng := hI5.nobs_rng }
        · exact hFr5.trans
            { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
              nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
              cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
              obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
              pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
  · simp only [haot, ite_false]
    have hnwit_lt : t.val < s_np.nwit.val.length := by simp; omega
    apply WP.spec_bind (Array.index_mut_usize_spec s_np.nwit t hnwit_lt)
    rintro ⟨_, index_mut_back⟩ hidx
    split
    · rename_i hwalk
      exact absurd hwalk htour'
    · split
      · rename_i hwalk
        split
        · split
          · have hlo : self4.c.walk_lo.val ≤ r1.val := by scalar_tac
            have hhi : r1.val ≤ self4.c.walk_hi.val := by scalar_tac
            let s_w : Srch := { self4 with npend := a1, nwit := index_mut_back 0#usize }
            have hI_w : Inv s_w :=
              { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                nobs_rng := hI_np.nobs_rng }
            have hFr_w : Update2Frame s_orig s_w t.val :=
              hFr_np.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
            apply WP.spec_bind (hWalk s_w nn4 hwalk hlo hhi hI_w hFr_w hPR4 hLt4 hnn4
              (fun h => absurd h haot))
            rintro ⟨b1, self5⟩ ⟨hb1, hWFr⟩
            subst hb1
            change ok (true, self5) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, hWFr.inv hI_w, hFr_w.trans (hWFr.to_update2Frame t.val), ?_, ?_, ?_⟩
            · rw [hWFr.npend]; exact ha1_t
            · rw [hWFr.obs, hWFr.pend]; exact hPR4
            · rw [hWFr.pend, hWFr.nobs]; exact hLt4
          · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
            · exact
                { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                  n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                  cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                  nobs_rng := hI_np.nobs_rng }
            · exact hFr_np.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
        · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
          refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
          · exact
              { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                nobs_rng := hI_np.nobs_rng }
          · exact hFr_np.trans
              { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
      · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
        refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
        · exact
            { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
              n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
              cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
              nobs_rng := hI_np.nobs_rng }
        · exact hFr_np.trans
            { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
              nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
              cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
              obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
              pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }

end U2rs
