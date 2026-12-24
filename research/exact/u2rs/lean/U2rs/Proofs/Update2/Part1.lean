import U2rs.Proofs.Update2Split
import U2rs.Proofs.Push
import U2rs.Proofs.Psi

/-! Part 1 of 3 of `U2rs.Proofs.Update2` (split so that editing one lemma rechecks less). -/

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
    (hnh : s0.nh.val = st.H) (hHT : st.H + st.T ≤ maxN%) (hau : au.val = ax d) (hd6 : d < 6)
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
    (hnt : s0.nt.val = st.T) (hHT : st.H + st.T ≤ maxN%) (hau : au.val = ax d) (hd6 : d < 6)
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

end U2rs
