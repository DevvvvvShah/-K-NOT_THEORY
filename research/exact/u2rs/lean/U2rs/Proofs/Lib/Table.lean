import U2rs.Funs
import L42.LibTable
/-! # The Rust table of `-lib` (u2rs.libtab.rs, translated) is the table of `libTable_holds`

`lib_table_match`: the arrays `LIB_KEY`, `LIB_NC`, `LIB_C` of the translated kernel are the key, number of cells and
cell offsets of the entries of `L42.LibTable.libTable`, in the same order. Checked by `decide` in the kernel. -/

set_option maxRecDepth 100000
open Aeneas Aeneas.Std Result Lean42.Spec

namespace U2rs.Lib

instance : Inhabited V3 := ⟨0⟩

/-- the base-6 code of an arc, first letter most significant -/
def codeL (a : List Nat) : Nat := a.foldl (fun c x => c * 6 + x) 0

/-- the offset of a cell in the packed grid -/
def off (s : V3) : Int := s.x + 64 * s.y + 4096 * s.z

def keyOf (e : List Nat × List V3) : Int := (e.1.length * 46656 + codeL e.1 : Nat)

def entryShape (e : List Nat × List V3) : Bool :=
  decide (3 ≤ e.1.length) && decide (e.1.length ≤ 6) && e.1.all (fun x => decide (x < 6)) &&
  decide (e.2.length ≤ 4) &&
  e.2.all (fun s => decide (-3 ≤ s.x) && decide (s.x ≤ 3) && decide (-3 ≤ s.y) && decide (s.y ≤ 3) &&
    decide (-2 ≤ s.z) && decide (s.z ≤ 3))

theorem table_shape : libTable.all entryShape = true := by decide +kernel

theorem table_keys : u2rs.libtab.LIB_KEY.val.map (fun x => x.val) = libTable.map keyOf := by
  unfold u2rs.libtab.LIB_KEY; decide +kernel

theorem table_nc : u2rs.libtab.LIB_NC.val.map (fun x => x.val) = libTable.map (fun e => (e.2.length : Int)) := by
  unfold u2rs.libtab.LIB_NC; decide +kernel

theorem table_cells : u2rs.libtab.LIB_C.val.map (fun x => x.val) =
    (libTable.map fun e => e.2.map off ++ List.replicate (4 - e.2.length) 0).flatten := by
  unfold u2rs.libtab.LIB_C; decide +kernel

theorem lib_N : u2rs.libtab.LIB_N.val = 232 := by unfold u2rs.libtab.LIB_N; rfl
theorem lib_MAXM : u2rs.libtab.LIB_MAXM.val = 6 := by unfold u2rs.libtab.LIB_MAXM; rfl

/-- reading a block of a list of blocks of length 4 -/
theorem flatten4 {α : Type} [Inhabited α] : ∀ (L : List (List α)), (∀ l ∈ L, l.length = 4) →
    ∀ i k, i < L.length → k < 4 → L.flatten[4 * i + k]! = (L[i]!)[k]!
  | [], _, i, _, h, _ => by simp at h
  | l :: L, hl, i, k, hi, hk => by
    have h4 : l.length = 4 := hl l (by simp)
    cases i with
    | zero =>
      simp only [Nat.mul_zero, Nat.zero_add, List.flatten_cons, List.getElem!_cons_zero]
      simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append_left (show k < l.length by omega)]
    | succ i =>
      have := flatten4 L (fun m hm => hl m (by simp [hm])) i k (by simpa using hi) hk
      simp only [List.flatten_cons, List.getElem!_cons_succ]
      rw [← this]
      simp only [List.getElem!_eq_getElem?_getD]
      rw [List.getElem?_append_right (by omega), h4, show 4 * (i + 1) + k - 4 = 4 * i + k by omega]

theorem map_val_get {n : Std.Usize} (a : Array Std.I32 n) (i : Nat) (h : i < a.val.length) :
    (a.val.map (fun x => x.val))[i]! = (a.val[i]!).val := by
  rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_eq_getElem h]
  rfl

/-- what the Rust arrays hold at entry `i` -/
structure EntryAt (i : Nat) (e : List Nat × List V3) : Prop where
  mem : e ∈ libTable
  key : (u2rs.libtab.LIB_KEY.val[i]!).val = (e.1.length * 46656 + codeL e.1 : Nat)
  nc : (u2rs.libtab.LIB_NC.val[i]!).val = (e.2.length : Int)
  cell : ∀ k < e.2.length, (u2rs.libtab.LIB_C.val[4 * i + k]!).val = off (e.2[k]!)
  len3 : 3 ≤ e.1.length
  len6 : e.1.length ≤ 6
  letters : ∀ x ∈ e.1, x < 6
  nc4 : e.2.length ≤ 4
  box : ∀ s ∈ e.2, -3 ≤ s.x ∧ s.x ≤ 3 ∧ -3 ≤ s.y ∧ s.y ≤ 3 ∧ -2 ≤ s.z ∧ s.z ≤ 3

theorem lib_table_match (i : Nat) (hi : i < 232) : ∃ e, EntryAt i e := by
  have hL : libTable.length = 232 := libTable_length
  have hil : i < libTable.length := by omega
  have hmem : libTable[i] ∈ libTable := List.getElem_mem _
  have hs := List.all_eq_true.1 table_shape _ hmem
  simp only [entryShape, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true] at hs
  obtain ⟨⟨⟨⟨h3, h6⟩, hlet⟩, h4⟩, hbox⟩ := hs
  refine ⟨libTable[i], hmem, ?_, ?_, ?_, h3, h6, hlet, h4, fun s hs => ?_⟩
  · have hk : i < u2rs.libtab.LIB_KEY.val.length := by simp; omega
    rw [← map_val_get u2rs.libtab.LIB_KEY i hk, table_keys]
    simp [hil, keyOf]
  · have hk : i < u2rs.libtab.LIB_NC.val.length := by simp; omega
    rw [← map_val_get u2rs.libtab.LIB_NC i hk, table_nc]
    simp [hil]
  · intro k hk
    have hk' : 4 * i + k < u2rs.libtab.LIB_C.val.length := by simp; omega
    have hb : ∀ l ∈ libTable.map (fun e => e.2.map off ++ List.replicate (4 - e.2.length) 0), l.length = 4 := by
      intro l hl
      obtain ⟨e, he, rfl⟩ := List.mem_map.1 hl
      have := List.all_eq_true.1 table_shape _ he
      simp only [entryShape, Bool.and_eq_true, decide_eq_true_eq] at this
      simp; omega
    rw [← map_val_get u2rs.libtab.LIB_C _ hk', table_cells, flatten4 _ hb i k (by simpa using hil) (by omega)]
    have e1 : (libTable.map fun e => e.2.map off ++ List.replicate (4 - e.2.length) 0)[i]! =
        (libTable[i]).2.map off ++ List.replicate (4 - (libTable[i]).2.length) 0 := by
      simp [hil]
    rw [e1]
    simp [List.getElem?_append_left (show k < ((libTable[i]).2.map off).length by simpa using hk), hk]
  · have := hbox s hs
    omega

/-- the code determines an arc of a given length -/
theorem codeL_append (a : List Nat) (x : Nat) : codeL (a ++ [x]) = codeL a * 6 + x := by
  simp [codeL, List.foldl_append]

theorem codeL_foldl (a : List Nat) (c : Nat) :
    a.foldl (fun c x => c * 6 + x) c = c * 6 ^ a.length + codeL a := by
  induction a generalizing c with
  | nil => simp [codeL]
  | cons x a ih =>
    simp only [List.foldl_cons, codeL, List.length_cons]
    rw [ih, ih (0 * 6 + x), Nat.pow_succ]
    simp [Nat.add_mul, Nat.mul_assoc, Nat.mul_comm, Nat.add_assoc]

theorem codeL_cons (x : Nat) (a : List Nat) : codeL (x :: a) = x * 6 ^ a.length + codeL a := by
  show (x :: a).foldl (fun c x => c * 6 + x) 0 = _
  rw [List.foldl_cons, codeL_foldl]; simp

theorem codeL_lt (a : List Nat) (h : ∀ x ∈ a, x < 6) : codeL a < 6 ^ a.length := by
  induction a with
  | nil => simp [codeL]
  | cons x a ih =>
    have hx : x < 6 := h x (by simp)
    have := ih (fun y hy => h y (by simp [hy]))
    rw [codeL_cons, List.length_cons, Nat.pow_succ]
    have : x * 6 ^ a.length ≤ 5 * 6 ^ a.length := Nat.mul_le_mul_right _ (by omega)
    omega

theorem codeL_inj : ∀ (a b : List Nat), (∀ x ∈ a, x < 6) → (∀ x ∈ b, x < 6) → a.length = b.length →
    codeL a = codeL b → a = b
  | [], [], _, _, _, _ => rfl
  | [], _ :: _, _, _, h, _ => by simp at h
  | _ :: _, [], _, _, h, _ => by simp at h
  | x :: a, y :: b, ha, hb, hl, hc => by
    have hla : a.length = b.length := by simpa using hl
    have h1 := codeL_lt a (fun z hz => ha z (by simp [hz]))
    have h2 := codeL_lt b (fun z hz => hb z (by simp [hz]))
    rw [codeL_cons, codeL_cons, ← hla] at hc
    rw [← hla] at h2
    have hq : x = y := by
      have d := congrArg (· / 6 ^ a.length) hc
      have p : 0 < 6 ^ a.length := Nat.pow_pos (by omega)
      simp only [Nat.mul_comm _ (6 ^ a.length), Nat.mul_add_div p, Nat.div_eq_of_lt h1, Nat.div_eq_of_lt h2,
        Nat.add_zero] at d
      exact d
    subst hq
    rw [codeL_inj a b (fun z hz => ha z (by simp [hz])) (fun z hz => hb z (by simp [hz])) hla (by omega)]

/-- if the key of entry `i` is the key of the arc `a` (length 3..6), then entry `i` is an entry for `a` -/
theorem EntryAt.arc_eq {i : Nat} {e : List Nat × List V3} (h : EntryAt i e) (a : List Nat) (ha : ∀ x ∈ a, x < 6)
    (h6 : a.length ≤ 6) (hk : (u2rs.libtab.LIB_KEY.val[i]!).val = (a.length * 46656 + codeL a : Nat)) : e.1 = a := by
  rw [h.key] at hk
  have hk' : e.1.length * 46656 + codeL e.1 = a.length * 46656 + codeL a := by exact_mod_cast hk
  have lt46656 : ∀ b : List Nat, (∀ x ∈ b, x < 6) → b.length ≤ 6 → codeL b < 46656 := fun b hb hb6 =>
    Nat.lt_of_lt_of_le (codeL_lt b hb) (by
      have : 6 ^ b.length ≤ 6 ^ 6 := Nat.pow_le_pow_right (by omega) hb6
      simpa using this)
  have h1 := lt46656 _ h.letters h.len6
  have h2 := lt46656 _ ha h6
  exact codeL_inj _ _ h.letters ha (by omega) (by omega)

end U2rs.Lib
