import U2rs.Proofs.Plane.Owed
import U2rs.Proofs.Rel
/-! # The plane bookkeeping describes the node's chain (`-prime`)

`chainS s a` is the list of the levels on axis `a` of the chain that the state `s` has placed, from the tail end
`pb[60 - T]` to the head end `pb[60 + H]`.  `Book s L n` says that `crs`, `cmn`, `cmx`, `cdef` describe the chains
`L a` (`a = 0, 1, 2`) of `n` letters.  `plane_step` turns `Book s L n` into `Book s' (stepL side au c2 L) (n+1)` and
`plane_undo` restores the state. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## Lists of levels -/

/-- add a level at the head end (side 0) or the tail end -/
def extL (side : Int) (c : Int) (L : List Int) : List Int := if side = 0 then L ++ [c] else c :: L

/-- the level at the head end (side 0) or the tail end -/
def endL (side : Int) (L : List Int) : Int := if side = 0 then L.getLastD 0 else L.headD 0

theorem extL_length (side c : Int) (L : List Int) : (extL side c L).length = L.length + 1 := by
  unfold extL; split <;> simp

theorem mem_extL {side c x : Int} {L : List Int} : x ∈ extL side c L ↔ x = c ∨ x ∈ L := by
  unfold extL; split <;> simp [or_comm]

theorem endL_mem (side : Int) {L : List Int} (h : L ≠ []) : endL side L ∈ L := by
  unfold endL; split
  · rw [List.getLastD_eq_getLast?, List.getLast?_eq_some_getLast h]; exact List.getLast_mem h
  · cases L with
    | nil => exact absurd rfl h
    | cons a l => simp

theorem crossL_cons (a : Int) {L : List Int} (h : L ≠ []) (p : Int) :
    crossL (a :: L) p = (if min a (L.headD 0) = p ∧ a ≠ L.headD 0 then 1 else 0) + crossL L p := by
  cases L with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem crossL_snoc (c p : Int) : ∀ (L : List Int), L ≠ [] →
    crossL (L ++ [c]) p = crossL L p + (if min (L.getLastD 0) c = p ∧ L.getLastD 0 ≠ c then 1 else 0)
  | [], h => absurd rfl h
  | [a], _ => by simp [crossL]
  | a :: b :: l, _ => by
    have ih := crossL_snoc c p (b :: l) (by simp)
    have e : (a :: b :: l).getLastD 0 = (b :: l).getLastD 0 := by simp [List.getLastD_cons]
    rw [e, show (a :: b :: l) ++ [c] = a :: ((b :: l) ++ [c]) from rfl, crossL_cons a (by simp),
      crossL_cons a (L := b :: l) (by simp), ih]
    have e3 : ((b :: l) ++ [c]).headD 0 = (b :: l).headD 0 := rfl
    rw [e3]
    omega

theorem crossL_extL (side c p : Int) {L : List Int} (h : L ≠ []) :
    crossL (extL side c L) p =
      crossL L p + (if min (endL side L) c = p ∧ endL side L ≠ c then 1 else 0) := by
  unfold extL endL; split
  · exact crossL_snoc c p L h
  · rw [crossL_cons c h]
    have : (min c (L.headD 0) = p ∧ c ≠ L.headD 0) = (min (L.headD 0) c = p ∧ L.headD 0 ≠ c) := by
      rw [Int.min_comm, show (c ≠ L.headD 0) = (L.headD 0 ≠ c) from propext ne_comm]
    simp only [this]
    exact Nat.add_comm _ _

theorem crossL_le (p : Int) : ∀ (L : List Int), crossL L p ≤ L.length - 1
  | [] => by simp [crossL]
  | [a] => by simp [crossL]
  | a :: b :: l => by
    have := crossL_le p (b :: l)
    rw [crossL_cons a (by simp)]
    simp only [List.length_cons] at *
    split <;> omega

theorem lmin_cons (a : Int) {L : List Int} (h : L ≠ []) : lmin (a :: L) = min a (lmin L) := by
  cases L with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem lmax_cons (a : Int) {L : List Int} (h : L ≠ []) : lmax (a :: L) = max a (lmax L) := by
  cases L with
  | nil => exact absurd rfl h
  | cons b l => rfl

theorem lmin_snoc (c : Int) : ∀ (L : List Int), L ≠ [] → lmin (L ++ [c]) = min (lmin L) c
  | [], h => absurd rfl h
  | [a], _ => by simp [lmin]
  | a :: b :: l, _ => by
    have ih := lmin_snoc c (b :: l) (by simp)
    rw [show (a :: b :: l) ++ [c] = a :: ((b :: l) ++ [c]) from rfl, lmin_cons a (by simp),
      lmin_cons a (L := b :: l) (by simp), ih]
    omega

theorem lmax_snoc (c : Int) : ∀ (L : List Int), L ≠ [] → lmax (L ++ [c]) = max (lmax L) c
  | [], h => absurd rfl h
  | [a], _ => by simp [lmax]
  | a :: b :: l, _ => by
    have ih := lmax_snoc c (b :: l) (by simp)
    rw [show (a :: b :: l) ++ [c] = a :: ((b :: l) ++ [c]) from rfl, lmax_cons a (by simp),
      lmax_cons a (L := b :: l) (by simp), ih]
    omega

theorem lmin_extL (side c : Int) {L : List Int} (h : L ≠ []) : lmin (extL side c L) = min (lmin L) c := by
  unfold extL; split
  · exact lmin_snoc c L h
  · rw [lmin_cons c h, Int.min_comm]

theorem lmax_extL (side c : Int) {L : List Int} (h : L ≠ []) : lmax (extL side c L) = max (lmax L) c := by
  unfold extL; split
  · exact lmax_snoc c L h
  · rw [lmax_cons c h, Int.max_comm]

theorem lmin_le_mem : ∀ (L : List Int) (x : Int), x ∈ L → lmin L ≤ x
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; simp [lmin, h]
  | a :: b :: l, x, h => by
    rw [lmin_cons a (by simp)]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := lmin_le_mem (b :: l) x h; omega

theorem mem_le_lmax : ∀ (L : List Int) (x : Int), x ∈ L → x ≤ lmax L
  | [], _, h => by simp at h
  | [a], x, h => by simp at h; simp [lmax, h]
  | a :: b :: l, x, h => by
    rw [lmax_cons a (by simp)]
    rcases List.mem_cons.1 h with rfl | h
    · omega
    · have := mem_le_lmax (b :: l) x h; omega

/-! ## The invariant -/

/-- the chains after a step of the given side on axis au to the level c2 (the other axes stay at their level) -/
def stepL (side : Int) (au : Nat) (c2 : Int) (L : Nat → List Int) (b : Nat) : List Int :=
  extL side (if b = au then c2 else endL side (L b)) (L b)

/-- `crs`, `cmn`, `cmx`, `badl`, `nlo`, `nhi` are consistent with the chains L of n letters -/
structure BookC (s : Srch) (L : Nat → List Int) (n : Nat) : Prop where
  n_le : n ≤ 56
  len : ∀ a, a < 3 → (L a).length = n + 1
  rng : ∀ a, a < 3 → ∀ x ∈ L a, -30 ≤ x ∧ x ≤ 30
  cr : ∀ a, a < 3 → ∀ p : Int, -32 ≤ p → p < 32 → crF s a p = (crossL (L a) p : Int)
  mn : ∀ a, a < 3 → (s.cmn.val[a]!).val = lmin (L a)
  mx : ∀ a, a < 3 → (s.cmx.val[a]!).val = lmax (L a)
  nlo : ∀ a, a < 3 → -32 ≤ (s.nlo.val[a]!).val
  nhi : ∀ a, a < 3 → (s.nhi.val[a]!).val ≤ 31

/-- `BookC`, and `cdef` holds the owed crossings -/
structure Book (s : Srch) (L : Nat → List Int) (n : Nat) : Prop extends BookC s L n where
  cdef : ∀ a, a < 3 → (s.cdef.val[a]!).val = owedS s a

theorem BookC.ne {s L n} (h : BookC s L n) {a : Nat} (ha : a < 3) : L a ≠ [] := by
  intro e; have := h.len a ha; rw [e] at this; simp at this

theorem BookC.crB {s L n} (h : BookC s L n) {a : Nat} (ha : a < 3) (p : Int) : 0 ≤ crF s a p ∧ crF s a p ≤ 1000 := by
  have key : ∀ q : Int, -32 ≤ q → q < 32 → 0 ≤ crF s a q ∧ crF s a q ≤ 1000 := by
    intro q h1 h2
    rw [h.cr a ha q h1 h2]
    have := crossL_le q (L a)
    have := h.len a ha
    have := h.n_le
    omega
  by_cases h1 : -32 ≤ p
  · by_cases h2 : p < 32
    · exact key p h1 h2
    · have hl : ((s.crs.val[a]!).val).length = 64 := by simp
      have : crF s a p = 0 := by
        unfold crF
        have h64 : 64 ≤ (p + 32).toNat := by omega
        rw [List.getElem!_eq_getElem?_getD, List.getElem?_eq_none (by omega)]
        rfl
      omega
  · have : crF s a p = crF s a (-32) := by
      unfold crF; rw [show (p + 32).toNat = 0 by omega, show ((-32 : Int) + 32).toNat = 0 by decide]
    rw [this]; exact key _ (by omega) (by omega)

theorem BookC.rngO {s L n} (h : BookC s L n) {a : Nat} (ha : a < 3) : OwedRng s a := by
  have hne := h.ne ha
  have h1 := (h.rng a ha _ (lmin_mem _ hne)).1
  have h2 := (h.rng a ha _ (lmax_mem _ hne)).2
  refine ⟨?_, ?_, h.crB ha⟩
  · have := h.nlo a ha
    unfold mnF; rw [h.mn a ha]; omega
  · have := h.nhi a ha
    unfold mxF; rw [h.mx a ha]; omega

/-! ## Arrays -/

theorem arr_get_set {α} [Inhabited α] {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (x : α) (j : Nat)
    (hi : i.val < a.val.length) :
    (a.set i x).val[j]! = if j = i.val then x else a.val[j]! := by
  rw [Std.Array.set_val_eq]
  split
  · rename_i h; rw [h]; exact gs_self _ _ _ hi
  · rename_i h; exact gs_ne _ _ _ _ h

/-! ## `plane_step` -/

/-- the state after `plane_step`: entry pl of `crs[a]` is v, `cmn[a] = lo`, `cmx[a] = hi`, `cdef[a] = de` -/
def stepSt (s : Srch) (a pl : Std.Usize) (v lo hi de : Std.I32) : Srch :=
  { s with
    crs := s.crs.set a ((s.crs.val[a.val]!).set pl v)
    cmn := s.cmn.set a lo
    cmx := s.cmx.set a hi
    cdef := s.cdef.set a de }

theorem stepSt_cdef (s : Srch) (a pl : Std.Usize) (v lo hi de de' : Std.I32) (b : Nat) :
    owedS (stepSt s a pl v lo hi de) b = owedS (stepSt s a pl v lo hi de') b := rfl

structure StepPost (s : Srch) (a : Std.Usize) (c c2 : Int)
    (r : (Std.I32 × Std.I32 × Std.I32 × Std.Usize) × Srch) : Prop where
  smn : r.1.1 = s.cmn.val[a.val]!
  smx : r.1.2.1 = s.cmx.val[a.val]!
  sdef : r.1.2.2.1 = s.cdef.val[a.val]!
  pl : (r.1.2.2.2.val : Int) = min c c2 + 32
  st : ∃ v lo hi de : Std.I32, r.2 = stepSt s a r.1.2.2.2 v lo hi de ∧
    v.val = ((s.crs.val[a.val]!).val[r.1.2.2.2.val]!).val + 1 ∧
    lo.val = min (s.cmn.val[a.val]!).val c2 ∧ hi.val = max (s.cmx.val[a.val]!).val c2 ∧
    de.val = owedS r.2 a.val

/-- what the new state reads on the chains -/
theorem bookC_step {s : Srch} {L : Nat → List Int} {n : Nat} (hB : BookC s L n) (hn : n < 56)
    (side : Int) (a pl : Std.Usize) (ha : a.val < 3) (c2 : Int) (hc2 : -30 ≤ c2 ∧ c2 ≤ 30)
    (hadj : c2 = endL side (L a.val) + 1 ∨ c2 = endL side (L a.val) - 1)
    (hpl : (pl.val : Int) = min (endL side (L a.val)) c2 + 32) (v lo hi de : Std.I32)
    (hv : v.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1)
    (hlo : lo.val = min (s.cmn.val[a.val]!).val c2) (hhi : hi.val = max (s.cmx.val[a.val]!).val c2) :
    BookC (stepSt s a pl v lo hi de) (stepL side a.val c2 L) (n + 1) := by
  have hne := fun b (hb : b < 3) => hB.ne hb
  have hend := hB.rng a.val ha _ (endL_mem side (hne _ ha))
  have hpl64 : pl.val < 64 := by omega
  refine ⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro b hb; unfold stepL; rw [extL_length, hB.len b hb]
  · intro b hb x hx
    unfold stepL at hx
    rcases mem_extL.1 hx with h | h
    · split at h
      · omega
      · rw [h]; exact hB.rng b hb _ (endL_mem side (hne _ hb))
    · exact hB.rng b hb x h
  · intro b hb p h1 h2
    have hlen : a.val < s.crs.val.length := by simp; omega
    unfold stepL
    rw [crossL_extL _ _ _ (hne b hb)]
    have old := hB.cr b hb p h1 h2
    unfold crF stepSt at *
    simp only
    rw [arr_get_set _ _ _ _ hlen]
    by_cases hba : b = a.val
    · subst hba
      rw [if_pos rfl, if_pos rfl, arr_get_set _ _ _ _ (by simp; omega)]
      by_cases hp : (p + 32).toNat = pl.val
      · have : min (endL side (L a.val)) c2 = p ∧ endL side (L a.val) ≠ c2 := by omega
        rw [if_pos hp, if_pos this, hv, ← hp, old]; push_cast; rfl
      · have : ¬ (min (endL side (L a.val)) c2 = p ∧ endL side (L a.val) ≠ c2) := by omega
        rw [if_neg hp, if_neg this, old]; simp
    · rw [if_neg hba, if_neg hba, old]
      simp
  · intro b hb
    have hlen : a.val < s.cmn.val.length := by simp; omega
    unfold stepL stepSt
    simp only
    rw [lmin_extL _ _ (hne b hb), arr_get_set _ _ _ _ hlen]
    by_cases hba : b = a.val
    · subst hba; rw [if_pos rfl, if_pos rfl, hlo, hB.mn _ hb]
    · rw [if_neg hba, if_neg hba, hB.mn b hb]
      have := endL_mem side (hne _ hb)
      have := lmin_le_mem _ _ this
      omega
  · intro b hb
    have hlen : a.val < s.cmx.val.length := by simp; omega
    unfold stepL stepSt
    simp only
    rw [lmax_extL _ _ (hne b hb), arr_get_set _ _ _ _ hlen]
    by_cases hba : b = a.val
    · subst hba; rw [if_pos rfl, if_pos rfl, hhi, hB.mx _ hb]
    · rw [if_neg hba, if_neg hba, hB.mx b hb]
      have := endL_mem side (hne _ hb)
      have := mem_le_lmax _ _ this
      omega
  · exact hB.nlo
  · exact hB.nhi

/-- `owed` of an axis that the step does not touch is unchanged -/
theorem owedS_step_other (s : Srch) (a pl : Std.Usize) (ha : a.val < 3) (v lo hi de : Std.I32)
    (b : Nat) (hb : b ≠ a.val) : owedS (stepSt s a pl v lo hi de) b = owedS s b := by
  have h1 : a.val < s.crs.val.length := by simp; omega
  have h2 : a.val < s.cmn.val.length := by simp; omega
  have h3 : a.val < s.cmx.val.length := by simp; omega
  have e1 : crF (stepSt s a pl v lo hi de) b = crF s b := by
    funext p; unfold crF stepSt; simp only; rw [arr_get_set _ _ _ _ h1, if_neg hb]
  have e2 : mnF (stepSt s a pl v lo hi de) b = mnF s b := by
    unfold mnF stepSt; simp only; rw [arr_get_set _ _ _ _ h2, if_neg hb]
  have e3 : mxF (stepSt s a pl v lo hi de) b = mxF s b := by
    unfold mxF stepSt; simp only; rw [arr_get_set _ _ _ _ h3, if_neg hb]
  unfold owedS
  rw [e1, e2, e3]
  rfl

theorem book_step {s : Srch} {L : Nat → List Int} {n : Nat} (hB : Book s L n) (hn : n < 56)
    (side : Int) (a : Std.Usize) (ha : a.val < 3) (c2 : Int) (hc2 : -30 ≤ c2 ∧ c2 ≤ 30)
    (hadj : c2 = endL side (L a.val) + 1 ∨ c2 = endL side (L a.val) - 1)
    (r : (Std.I32 × Std.I32 × Std.I32 × Std.Usize) × Srch) (hr : StepPost s a (endL side (L a.val)) c2 r) :
    Book r.2 (stepL side a.val c2 L) (n + 1) := by
  obtain ⟨v, lo, hi, de, e, hv, hlo, hhi, hde⟩ := hr.st
  have hC := bookC_step hB.toBookC hn side a r.1.2.2.2 ha c2 hc2 hadj hr.pl v lo hi de hv hlo hhi
  rw [← e] at hC
  refine ⟨hC, ?_⟩
  intro b hb
  have hlen : a.val < s.cdef.val.length := by simp; omega
  have hc : r.2.cdef = s.cdef.set a de := by rw [e]; rfl
  rw [hc, arr_get_set _ _ _ _ hlen]
  by_cases hba : b = a.val
  · subst hba; rw [if_pos rfl, hde]
  · rw [if_neg hba, hB.cdef b hb, e]
    exact (owedS_step_other s a _ ha v lo hi de b hba).symm

theorem plane_step_spec (s : Srch) (L : Nat → List Int) (n : Nat) (hB : BookC s L n) (hn : n < 56)
    (side : Int) (a : Std.Usize) (ha : a.val < 3) (d from_ : Std.I32) (hd : 0 ≤ d.val ∧ d.val < 6)
    (hf : 0 ≤ from_.val ∧ from_.val < 131072)
    (hfrom : axC a.val from_.val.toNat = endL side (L a.val))
    (c2 : Int) (hc2 : -30 ≤ c2 ∧ c2 ≤ 30)
    (hc2d : c2 = endL side (L a.val) + if d.val % 2 = 1 then -1 else 1) :
    u2rs.search.Search.plane_step s a d from_ ⦃ r => StepPost s a (endL side (L a.val)) c2 r ⦄ := by
  have hne := hB.ne ha
  have hend := hB.rng a.val ha _ (endL_mem side hne)
  have hadj : c2 = endL side (L a.val) + 1 ∨ c2 = endL side (L a.val) - 1 := by
    rw [hc2d]; split <;> omega
  unfold u2rs.search.Search.plane_step
  have hai : (UScalar.hcast IScalarTy.I32 a).val = (a.val : Int) := by
    rw [UScalar.hcast_val_eq]
    simp only [IScalarTy.numBits, Int.bmod]
    norm_num
    split_ifs <;> omega
  refine WP.spec_bind (Pₘ := fun i : Std.I32 => i = UScalar.hcast IScalarTy.I32 a) (by simp [lift]) (fun i hi => ?_)
  subst hi
  refine WP.spec_bind (coord_spec _ from_ (by omega) (by omega) hf.1 hf.2) (fun c hc => ?_)
  have hcv : c.val = endL side (L a.val) := by
    rw [hc.1, hai]; simpa using hfrom
  refine WP.spec_bind (Pₘ := fun i1 : Std.I32 => i1.val = d.val % 2) (by simp [lift, and1_i32_val d hd.1]) (fun i1 hi1 => ?_)
  refine WP.spec_bind (Pₘ := fun i2 : Std.I32 => i2.val = if d.val % 2 = 1 then -1 else 1) ?_ (fun i2 hi2 => ?_)
  · split
    · rename_i h
      have : d.val % 2 = 1 := by
        have h0 : i1.val ≠ 0 := fun e => by
          rw [show i1 = 0#i32 from IScalar.eq_of_val_eq e] at h; exact absurd h (by decide)
        omega
      simp only [WP.spec_ok]; rw [if_pos this]; rfl
    · rename_i h
      have h0 : i1 = 0#i32 := IScalar.eq_of_val_eq (by simpa using h)
      have : d.val % 2 = 0 := by rw [← hi1, h0]; rfl
      simp only [WP.spec_ok]; rw [if_neg (by omega)]; rfl
  have hi2b : -1 ≤ i2.val ∧ i2.val ≤ 1 := by rw [hi2]; split <;> omega
  step as ⟨c2', hc2'⟩
  have hc2v : c2'.val = c2 := by rw [hc2', hcv, hi2, hc2d]
  refine WP.spec_bind (imin_spec c c2') (fun i3 hi3 => ?_)
  step as ⟨i4, hi4⟩
  step as ⟨pl, hpl⟩
  have hplv : (pl.val : Int) = min (endL side (L a.val)) c2 + 32 := by omega
  have hpl64 : pl.val < 64 := by omega
  have h1 : a.val < s.crs.val.length := by simp; omega
  have h2 : a.val < s.cmn.val.length := by simp; omega
  have h3 : a.val < s.cmx.val.length := by simp; omega
  have h4 : a.val < s.cdef.val.length := by simp; omega
  step as ⟨smn, hsmn⟩
  step as ⟨smx, hsmx⟩
  step as ⟨sdef, hsdef⟩
  step as ⟨a1, ha1⟩
  have ha1v : a1 = s.crs.val[a.val]! := by rw [gb _ _ h1]; exact ha1
  have h5 : pl.val < a1.val.length := by simp; omega
  step as ⟨i5, hi5⟩
  have hi5v : i5 = (s.crs.val[a.val]!).val[pl.val]! := by
    rw [← ha1v, gb _ _ h5]; exact hi5
  have hi5b : 0 ≤ i5.val ∧ i5.val ≤ 1000 := by
    have := hB.crB ha (min (endL side (L a.val)) c2)
    unfold crF at this
    rwa [← hplv, Int.toNat_natCast, ← hi5v] at this
  step as ⟨i6, hi6⟩
  step as ⟨a2, back, ha2, hback⟩
  step as ⟨x, back1, hx, hback1⟩
  have esmn : smn = s.cmn.val[a.val]! := by rw [gb _ _ h2]; exact hsmn
  have esmx : smx = s.cmx.val[a.val]! := by rw [gb _ _ h3]; exact hsmx
  have esdef : sdef = s.cdef.val[a.val]! := by rw [gb _ _ h4]; exact hsdef
  have ecrs : back (back1 i6) = s.crs.set a ((s.crs.val[a.val]!).set pl i6) := by
    rw [hback, hback1, ha2, gb _ _ h1]
  -- the call of `owed` in each of the four cases
  have finish : ∀ (lo hi : Std.I32) (s' : Srch), lo.val = min (s.cmn.val[a.val]!).val c2 →
      hi.val = max (s.cmx.val[a.val]!).val c2 → s' = stepSt s a pl i6 lo hi sdef →
      (do
        let i7 ← u2rs.search.Search.owed s' a
        let a7 ← Std.Array.update s'.cdef a i7
        ok ((smn, smx, sdef, pl), { s' with cdef := a7 }))
        ⦃ r => StepPost s a (endL side (L a.val)) c2 r ⦄ := by
    intro lo hi s' hlo hhi hs'
    have hi6v : i6.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1 := by rw [← hi5v]; omega
    have hC := bookC_step hB hn side a pl ha c2 hc2 hadj hplv i6 lo hi sdef hi6v hlo hhi
    rw [← hs'] at hC
    refine WP.spec_bind (owed_spec s' a ha (hC.rngO ha)) (fun i7 hi7 => ?_)
    step as ⟨a7, ha7⟩
    refine ⟨esmn, esmx, esdef, hplv, i6, lo, hi, i7, ?_, hi6v, hlo, hhi, ?_⟩
    · show ({ s' with cdef := a7 } : Srch) = stepSt s a pl i6 lo hi i7
      rw [ha7, hs']
      unfold stepSt
      simp only [arr_set_set]
    · rw [hi7]
      show owedS s' a.val = owedS { s' with cdef := a7 } a.val
      rfl
  have hsmnv : smn.val = (s.cmn.val[a.val]!).val := by rw [esmn]
  have hsmxv : smx.val = (s.cmx.val[a.val]!).val := by rw [esmx]
  have kmn : s.cmn.set a smn = s.cmn := by rw [esmn]; exact arr_set_self _ _ h2
  have kmx : s.cmx.set a smx = s.cmx := by rw [esmx]; exact arr_set_self _ _ h3
  have kdef : s.cdef.set a sdef = s.cdef := by rw [esdef]; exact arr_set_self _ _ h4
  split
  · rename_i hlt
    have hlt' : c2 < (s.cmn.val[a.val]!).val := by scalar_tac
    step as ⟨y, back2, hy, hback2⟩
    split
    · rename_i hgt
      have hgt' : (s.cmx.val[a.val]!).val < c2 := by scalar_tac
      step as ⟨a3, ha3⟩
      simp only [ecrs, hback2]
      apply finish c2' c2' _ (by omega) (by omega)
      unfold stepSt; rw [ha3, kdef]
    · rename_i hgt
      have hgt' : ¬ (s.cmx.val[a.val]!).val < c2 := by scalar_tac
      simp only [ecrs, hback2]
      apply finish c2' smx _ (by omega) (by omega)
      unfold stepSt; rw [kmx, kdef]
  · rename_i hlt
    have hlt' : ¬ c2 < (s.cmn.val[a.val]!).val := by scalar_tac
    split
    · rename_i hgt
      have hgt' : (s.cmx.val[a.val]!).val < c2 := by scalar_tac
      step as ⟨a3, ha3⟩
      simp only [ecrs]
      apply finish smn c2' _ (by omega) (by omega)
      unfold stepSt; rw [ha3, kmn, kdef]
    · rename_i hgt
      have hgt' : ¬ (s.cmx.val[a.val]!).val < c2 := by scalar_tac
      simp only [ecrs]
      apply finish smn smx _ (by omega) (by omega)
      unfold stepSt; rw [kmn, kmx, kdef]

/-! ## `plane_undo` -/

/-- `plane_undo` of any state whose plane fields are those after the step gives back the old plane fields -/
theorem plane_undo_spec (s t : Srch) (a : Std.Usize) (ha : a.val < 3) (smn smx sdef : Std.I32) (pl : Std.Usize)
    (hpl : pl.val < 64) (v lo hi de : Std.I32)
    (hsmn : smn = s.cmn.val[a.val]!) (hsmx : smx = s.cmx.val[a.val]!) (hsdef : sdef = s.cdef.val[a.val]!)
    (hv : v.val = ((s.crs.val[a.val]!).val[pl.val]!).val + 1)
    (hcr : -1000 ≤ ((s.crs.val[a.val]!).val[pl.val]!).val)
    (tcrs : t.crs = (stepSt s a pl v lo hi de).crs) (tmn : t.cmn = (stepSt s a pl v lo hi de).cmn)
    (tmx : t.cmx = (stepSt s a pl v lo hi de).cmx) (tdef : t.cdef = (stepSt s a pl v lo hi de).cdef) :
    u2rs.search.Search.plane_undo t a smn smx sdef pl
      ⦃ r => r = { t with crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef } ⦄ := by
  unfold u2rs.search.Search.plane_undo
  have h1 : a.val < s.crs.val.length := by simp; omega
  have h2 : a.val < s.cmn.val.length := by simp; omega
  have h3 : a.val < s.cmx.val.length := by simp; omega
  have h4 : a.val < s.cdef.val.length := by simp; omega
  have h5 : a.val < t.crs.val.length := by simp; omega
  step as ⟨a1, ha1⟩
  have ha1v : a1 = (s.crs.val[a.val]!).set pl v := by
    have : a1 = t.crs.val[a.val]! := by rw [gb _ _ h5]; exact ha1
    rw [this, tcrs]; unfold stepSt; simp only
    rw [arr_get_set _ _ _ _ h1, if_pos rfl]
  have h6 : pl.val < a1.val.length := by simp; omega
  step as ⟨i, hi0⟩
  have hiv : i.val = v.val := by
    have : i = a1.val[pl.val]! := by rw [gb _ _ h6]; exact hi0
    rw [this, ha1v, arr_get_set _ _ _ _ (by simp; omega), if_pos rfl]
  have hib : -999 ≤ i.val ∧ i.val ≤ 2147483647 := by
    have := v.hBounds
    constructor
    · omega
    · rw [hiv]; scalar_tac
  step as ⟨i1, hi1⟩
  step as ⟨a2, back, ha2, hback⟩
  step as ⟨a3, ha3⟩
  step as ⟨a4, ha4⟩
  step as ⟨a5, ha5⟩
  step as ⟨a6, ha6⟩
  have e1 : back a3 = s.crs := by
    rw [hback, ha3]
    have e2 : a2 = a1 := by rw [ha2]; exact ha1.symm
    rw [e2, ha1v, arr_set_set]
    have e3 : i1 = (s.crs.val[a.val]!).val[pl.val]! := IScalar.eq_of_val_eq (by omega)
    rw [e3, arr_set_self (s.crs.val[a.val]!) pl (by simp; omega), tcrs]
    unfold stepSt; simp only
    rw [arr_set_set, arr_set_self _ _ h1]
  have e4 : a4 = s.cmn := by
    rw [ha4, tmn]; unfold stepSt; simp only
    rw [arr_set_set, hsmn, arr_set_self _ _ h2]
  have e5 : a5 = s.cmx := by
    rw [ha5, tmx]; unfold stepSt; simp only
    rw [arr_set_set, hsmx, arr_set_self _ _ h3]
  have e6 : a6 = s.cdef := by
    rw [ha6, tdef]; unfold stepSt; simp only
    rw [arr_set_set, hsdef, arr_set_self _ _ h4]
  rw [e1, e4, e5, e6]

end U2rs.Plane
