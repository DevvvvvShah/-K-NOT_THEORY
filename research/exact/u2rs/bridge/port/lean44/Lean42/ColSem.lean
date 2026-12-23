/-
  Lean42.ColSem -- the number of colourings of a signed Gauss code as the number of consistent colour
  sequences.  Step M2a of research/exact/lean44/TOPHYP_PLAN.md.

  `Gauss.lean` defines `colG` as a sum of traces of products of 0-1 matrices.  Here each event is read as a
  partial map on colours (`step`): an over event of crossing `c` lets the colour `oc c` through and stops every
  other colour, an under event applies the signed quandle action.  Then the product of the matrices is the
  matrix of the composite partial map (`prod_apply`), and the trace counts the colours that the walk around the
  cycle returns to itself (`gtr_eq_card`).  The comparison with the Fox equations of `Len52.Diagram` is in
  `FoxBridge.lean`.
-/
import Lean42.Gauss

namespace Lean42
open Quandles Matrix

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

section runsem
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- one event as a partial map on colours -/
def step (oc : ν → Q) (e : GEv ν) (x : Q) : Option Q :=
  if e.over then (if x = oc e.cid then some x else none) else some (ac e.pos (oc e.cid) x)

/-- the colour after a walk along a list of events, if the walk is possible -/
def run (oc : ν → Q) : List (GEv ν) → Q → Option Q
  | [], x => some x
  | e :: es, x => (step oc e x).bind (run oc es)

theorem evMat_apply (oc : ν → Q) (e : GEv ν) (x z : Q) :
    evMat oc e x z = if step oc e x = some z then 1 else 0 := by
  by_cases h : e.over = true
  · simp only [evMat, step, h, if_true, Pm, Matrix.of_apply]
    by_cases hx : x = oc e.cid
    · by_cases hz : z = oc e.cid
      · simp [hx, hz]
      · simp [hx, hz, Ne.symm hz]
    · simp [hx]
  · simp only [evMat, step, h, Um, Matrix.of_apply]
    by_cases hz : z = ac e.pos (oc e.cid) x
    · simp [hz]
    · simp [hz, Ne.symm hz]

theorem sum_bind (o : Option Q) (g : Q → Option Q) (y : Q) :
    (∑ z : Q, (if o = some z then (1 : ℕ) else 0) * (if g z = some y then 1 else 0)) =
      if o.bind g = some y then 1 else 0 := by
  cases o with
  | none => simp
  | some z0 =>
    simp only [Option.bind_some]
    rw [Finset.sum_eq_single z0]
    · simp
    · intro b _ hb; simp [Ne.symm hb]
    · simp

theorem prod_apply (oc : ν → Q) (G : List (GEv ν)) (x y : Q) :
    ((G.map (evMat oc)).prod) x y = if run oc G x = some y then 1 else 0 := by
  induction G generalizing x with
  | nil =>
    simp only [List.map_nil, List.prod_nil, Matrix.one_apply, run]
    by_cases h : x = y <;> simp [h]
  | cons e es ih =>
    simp only [List.map_cons, List.prod_cons, Matrix.mul_apply, evMat_apply, ih, run]
    exact sum_bind (step oc e x) (run oc es) y

/-- the trace counts the colours returned to themselves by the walk -/
theorem gtr_eq_card (oc : ν → Q) (G : List (GEv ν)) :
    gtr oc G = (Finset.univ.filter fun x : Q => run oc G x = some x).card := by
  unfold gtr
  simp only [Matrix.trace, Matrix.diag_apply, prod_apply]
  rw [Finset.card_filter]

end runsem

/-! ## Runs as sequences of colours -/

section seqsem
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- a walk from `x` to `y` along `G` is a sequence of colours, one before each event and one at the end,
    in which every event is allowed -/
theorem run_iff (oc : ν → Q) (G : List (GEv ν)) (x y : Q) :
    run oc G x = some y ↔
      ∃ s : ℕ → Q, s 0 = x ∧ s G.length = y ∧ ∀ i (h : i < G.length), step oc G[i] (s i) = some (s (i + 1)) := by
  induction G generalizing x with
  | nil =>
    simp only [run, Option.some.injEq, List.length_nil]
    constructor
    · rintro rfl; exact ⟨fun _ => x, rfl, rfl, fun i h => absurd h (Nat.not_lt_zero _)⟩
    · rintro ⟨s, h0, h1, -⟩; rw [← h0, ← h1]
  | cons e es ih =>
    constructor
    · intro h
      simp only [run] at h
      cases hs : step oc e x with
      | none => simp [hs] at h
      | some z =>
        rw [hs] at h
        simp only [Option.bind_some] at h
        obtain ⟨t, ht0, ht1, ht⟩ := (ih z).1 h
        refine ⟨fun i => if i = 0 then x else t (i - 1), by simp, ?_, ?_⟩
        · simp [ht1]
        · intro i hi
          cases i with
          | zero => simpa [ht0] using hs
          | succ j =>
            have := ht j (by simpa using hi)
            simpa using this
    · rintro ⟨t, ht0, ht1, ht⟩
      simp only [run]
      have h0 : step oc e x = some (t 1) := by
        have := ht 0 (by simp)
        simpa [ht0] using this
      rw [h0]
      simp only [Option.bind_some]
      refine (ih (t 1)).2 ⟨fun i => t (i + 1), rfl, by simpa using ht1, ?_⟩
      intro i hi
      have := ht (i + 1) (by simpa using hi)
      simpa using this

end seqsem

/-! ## The sum over the colours of the crossing names -/

section sumover
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- the colouring of the names of `l` by the values of `g`, and `oc0` elsewhere -/
def assign (l : List ν) (g : Fin l.length → Q) (oc0 : ν → Q) : ν → Q :=
  fun c => if h : c ∈ l then g ⟨l.idxOf c, List.idxOf_lt_length_iff.2 h⟩ else oc0 c

theorem assign_cons (a : ν) (l : List ν) (ha : a ∉ l) (o : Q) (g : Fin l.length → Q) (oc0 : ν → Q) :
    assign (a :: l) (Fin.cons o g : Fin (l.length + 1) → Q) oc0 = assign l g (Function.update oc0 a o) := by
  funext c
  by_cases hca : c = a
  · subst hca
    simp [assign, ha]
  · by_cases hcl : c ∈ l
    · have hc1 : c ∈ a :: l := List.mem_cons_of_mem _ hcl
      simp only [assign, hc1, hcl, dif_pos]
      have : (a :: l).idxOf c = l.idxOf c + 1 := by simp [List.idxOf_cons, hca, Ne.symm hca]
      simp only [this]
      rfl
    · have hc1 : c ∉ a :: l := by simp [hca, hcl]
      simp [assign, hc1, hcl, Function.update_of_ne hca]

theorem sumOver_eq_sum (F : (ν → Q) → ℕ) (l : List ν) (hl : l.Nodup) (oc0 : ν → Q) :
    sumOver F l oc0 = ∑ g : Fin l.length → Q, F (assign l g oc0) := by
  induction l generalizing oc0 with
  | nil =>
    simp only [sumOver]
    rw [Fintype.sum_eq_single (fun i => absurd i.2 (by simp))]
    · congr 1
    · intro b hb
      exact absurd (funext fun i => absurd i.2 (by simp)) hb
  | cons a l ih =>
    have ha : a ∉ l := (List.nodup_cons.1 hl).1
    have hl' := (List.nodup_cons.1 hl).2
    simp only [sumOver]
    have h1 : ∀ o : Q, sumOver F l (Function.update oc0 a o) =
        ∑ g : Fin l.length → Q, F (assign l g (Function.update oc0 a o)) := fun o => ih hl' _
    simp only [h1]
    rw [← Fintype.sum_prod_type']
    refine Fintype.sum_equiv (Fin.consEquiv (fun _ => Q)) _ _ ?_
    intro ⟨o, g⟩
    simp only [Fin.consEquiv, Equiv.coe_fn_mk]
    rw [assign_cons a l ha o g oc0]

end sumover

/-! ## Arcs: where the colour changes -/

section arcs
variable {ν : Type} [DecidableEq ν]

/-- the number of under events among the first `i` events -/
def nUnd (G : List (GEv ν)) (i : ℕ) : ℕ := ((G.take i).filter fun e => !e.over).length

/-- the position of the over event of crossing `cid` -/
def ovIdx (G : List (GEv ν)) (cid : ν) : ℕ := G.findIdx fun e => e.over && decide (e.cid = cid)

/-- the arc of the gap before event `i` (the gap after the last event is the gap before the first):
    arc `a` begins after the under event number `a` -/
def arcAt (G : List (GEv ν)) (i : ℕ) : ℕ := (nUnd G i + nUnd G G.length - 1) % nUnd G G.length

theorem nUnd_zero (G : List (GEv ν)) : nUnd G 0 = 0 := by simp [nUnd]

theorem nUnd_succ (G : List (GEv ν)) (i : ℕ) (h : i < G.length) :
    nUnd G (i + 1) = nUnd G i + (if G[i].over then 0 else 1) := by
  unfold nUnd
  rw [List.take_succ, List.getElem?_eq_getElem h]
  simp only [Option.toList_some, List.filter_append, List.length_append]
  cases hh : G[i].over <;> simp [hh]

theorem nUnd_mono (G : List (GEv ν)) {i j : ℕ} (h : i ≤ j) : nUnd G i ≤ nUnd G j := by
  unfold nUnd
  have : G.take i = (G.take j).take i := by rw [List.take_take]; simp [Nat.min_eq_left h]
  rw [this]
  exact (List.Sublist.filter _ (List.take_sublist _ _)).length_le

theorem nUnd_le_length (G : List (GEv ν)) (i : ℕ) : nUnd G i ≤ i := by
  unfold nUnd
  exact (List.length_filter_le _ _).trans (by simp)

end arcs

section arcsem
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

theorem step_over (oc : ν → Q) (e : GEv ν) (x z : Q) (h : e.over = true) (hs : step oc e x = some z) :
    x = oc e.cid ∧ z = x := by
  simp only [step, h, if_true] at hs
  by_cases hx : x = oc e.cid
  · refine ⟨hx, ?_⟩
    simp_all
  · simp [hx] at hs

theorem step_under (oc : ν → Q) (e : GEv ν) (x z : Q) (h : e.over = false) (hs : step oc e x = some z) :
    z = ac e.pos (oc e.cid) x := by
  simp only [step, h] at hs
  simpa using hs.symm

/-- between two events with no under event in between, the colour does not change -/
theorem const_between (oc : ν → Q) (G : List (GEv ν)) (s : ℕ → Q)
    (hstep : ∀ i (h : i < G.length), step oc G[i] (s i) = some (s (i + 1)))
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ G.length) (hn : nUnd G i = nUnd G j) : s i = s j := by
  induction j, hij using Nat.le_induction with
  | base => rfl
  | succ j hij ih =>
    have hjl : j < G.length := by omega
    have h1 : nUnd G i ≤ nUnd G j := nUnd_mono G hij
    have h2 := nUnd_succ G j hjl
    have hover : G[j].over = true := by
      by_contra hne
      have : G[j].over = false := by simpa using hne
      simp [this] at h2
      omega
    have hs := hstep j hjl
    have := (step_over oc G[j] _ _ hover hs).2
    have hnj : nUnd G i = nUnd G j := by
      simp [hover] at h2; omega
    rw [ih (by omega) hnj, this]

theorem arc_val (n c : ℕ) (hc : 0 < c) (hn : n ≤ c) :
    (n + c - 1) % c = if n = 0 ∨ n = c then c - 1 else n - 1 := by
  by_cases h0 : n = 0
  · subst h0; simp
  · by_cases hc' : n = c
    · subst hc'
      simp only [h0, false_or, if_true]
      have : n + n - 1 = (n - 1) + n := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)
    · simp only [h0, hc', or_self, if_false]
      have : n + c - 1 = (n - 1) + c := by omega
      rw [this, Nat.add_mod_right]; exact Nat.mod_eq_of_lt (by omega)

/-- all gaps of one arc carry the same colour -/
theorem arc_const (oc : ν → Q) (G : List (GEv ν)) (s : ℕ → Q)
    (hstep : ∀ i (h : i < G.length), step oc G[i] (s i) = some (s (i + 1)))
    (hclosed : s G.length = s 0) (hc : 0 < nUnd G G.length)
    {i j : ℕ} (hi : i ≤ G.length) (hj : j ≤ G.length) (h : arcAt G i = arcAt G j) : s i = s j := by
  have hci : nUnd G i ≤ nUnd G G.length := nUnd_mono G hi
  have hcj : nUnd G j ≤ nUnd G G.length := nUnd_mono G hj
  unfold arcAt at h
  rw [arc_val _ _ hc hci, arc_val _ _ hc hcj] at h
  have key : ∀ i j, i ≤ G.length → j ≤ G.length → nUnd G i = nUnd G j → i ≤ j → s i = s j :=
    fun i j hi hj hn hij => const_between oc G s hstep hij hj hn
  have key' : ∀ i j, i ≤ G.length → j ≤ G.length → nUnd G i = nUnd G j → s i = s j := by
    intro i j hi hj hn
    rcases le_total i j with hij | hij
    · exact key i j hi hj hn hij
    · exact (key j i hj hi hn.symm hij).symm
  have h0 : ∀ i, i ≤ G.length → nUnd G i = 0 → s i = s 0 := fun i hi hn =>
    key' i 0 hi (Nat.zero_le _) (by rw [hn, nUnd_zero])
  have hm : ∀ i, i ≤ G.length → nUnd G i = nUnd G G.length → s i = s G.length := fun i hi hn =>
    key' i G.length hi le_rfl hn
  by_cases e1 : nUnd G i = nUnd G j
  · exact key' i j hi hj e1
  · -- the two gaps are the first and the last gap
    have hcase : (nUnd G i = 0 ∧ nUnd G j = nUnd G G.length) ∨ (nUnd G i = nUnd G G.length ∧ nUnd G j = 0) := by
      split_ifs at h with a b b <;> omega
    rcases hcase with ⟨a, b⟩ | ⟨a, b⟩
    · rw [h0 i hi a, hm j hj b, hclosed]
    · rw [h0 j hj b, hm i hi a, hclosed]

end arcsem

section arcsol
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

theorem arcAt_lt (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (i : ℕ) : arcAt G i < nUnd G G.length :=
  Nat.mod_lt _ hc

/-- the colour of arc `a`, read off a colour sequence along the code -/
noncomputable def arcCol (G : List (GEv ν)) (s : ℕ → Q) (a : ℕ) : Q :=
  if h : ∃ i, i ≤ G.length ∧ arcAt G i = a then s (Classical.choose h) else s 0

theorem arcCol_arcAt (G : List (GEv ν)) (s : ℕ → Q)
    (hconst : ∀ i j, i ≤ G.length → j ≤ G.length → arcAt G i = arcAt G j → s i = s j)
    {i : ℕ} (hi : i ≤ G.length) : arcCol G s (arcAt G i) = s i := by
  have h : ∃ j, j ≤ G.length ∧ arcAt G j = arcAt G i := ⟨i, hi, rfl⟩
  unfold arcCol
  rw [dif_pos h]
  obtain ⟨h1, h2⟩ := Classical.choose_spec h
  exact hconst _ _ h1 hi h2

/-- the arc colours as a function on `Fin c`, with `c` the number of arcs -/
noncomputable def xvec (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (s : ℕ → Q) :
    Fin (nUnd G G.length) → Q := fun a => arcCol G s a.1

/-- the colour of arc `a` (arcs are counted mod their number) -/
def xa (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q) (a : ℕ) : Q :=
  x ⟨a % nUnd G G.length, Nat.mod_lt _ hc⟩

theorem xa_xvec (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (s : ℕ → Q) (i : ℕ) :
    xa G hc (xvec G hc s) (arcAt G i) = arcCol G s (arcAt G i) := by
  unfold xa xvec
  simp only
  rw [Nat.mod_eq_of_lt (arcAt_lt G hc i)]

/-- the Fox-type equations of a code: at every under event the colour after is the signed action of the
    colour of the over arc on the colour before -/
def ArcSol (G : List (GEv ν)) (hc : 0 < nUnd G G.length) (x : Fin (nUnd G G.length) → Q) : Prop :=
  ∀ i (h : i < G.length), G[i].over = false →
    xa G hc x (arcAt G (i + 1)) =
      ac G[i].pos (xa G hc x (arcAt G (ovIdx G G[i].cid))) (xa G hc x (arcAt G i))

end arcsol

section mainle
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- every crossing name that occurs has an over event -/
def HasOver (G : List (GEv ν)) : Prop := ∀ e ∈ G, ∃ p, ∃ h : p < G.length, G[p].over = true ∧ G[p].cid = e.cid

theorem ovIdx_spec (G : List (GEv ν)) (cid : ν) (hex : ∃ p, ∃ h : p < G.length, G[p].over = true ∧ G[p].cid = cid) :
    ∃ h : ovIdx G cid < G.length, G[ovIdx G cid].over = true ∧ G[ovIdx G cid].cid = cid := by
  obtain ⟨p, hp, h1, h2⟩ := hex
  have hlt : ovIdx G cid < G.length := by
    unfold ovIdx
    apply List.findIdx_lt_length_of_exists
    exact ⟨G[p], List.getElem_mem hp, by simp [h1, h2]⟩
  refine ⟨hlt, ?_⟩
  have hlt' : G.findIdx (fun e : GEv ν => e.over && decide (e.cid = cid)) < G.length := hlt
  have := List.findIdx_getElem (xs := G) (p := fun e : GEv ν => e.over && decide (e.cid = cid)) (w := hlt')
  simpa [ovIdx] using this

end mainle

section mainle2
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q]

/-- a colour sequence with the steps allowed, closed up, gives a solution of the arc equations -/
theorem arcSol_of_steps (oc : ν → Q) (G : List (GEv ν)) (s : ℕ → Q) (hw : HasOver G)
    (hstep : ∀ i (h : i < G.length), step oc G[i] (s i) = some (s (i + 1)))
    (hclosed : s G.length = s 0) (hc : 0 < nUnd G G.length) : ArcSol G hc (xvec G hc s) := by
  have hconst : ∀ i j, i ≤ G.length → j ≤ G.length → arcAt G i = arcAt G j → s i = s j :=
    fun i j hi hj h => arc_const oc G s hstep hclosed hc hi hj h
  intro i hi hover
  have hmem : G[i] ∈ G := List.getElem_mem hi
  obtain ⟨hp, hpo, hpc⟩ := ovIdx_spec G G[i].cid (hw G[i] hmem)
  rw [xa_xvec, xa_xvec, xa_xvec,
    arcCol_arcAt G s hconst (by omega : i + 1 ≤ G.length),
    arcCol_arcAt G s hconst hp.le,
    arcCol_arcAt G s hconst hi.le]
  have h1 := step_under oc G[i] _ _ hover (hstep i hi)
  have h2 := (step_over oc G[ovIdx G G[i].cid] _ _ hpo (hstep _ hp)).1
  rw [hpc] at h2
  rw [h1, h2]

end mainle2

section count
variable {ν : Type} [DecidableEq ν] {Q : Type} [Quandle Q] [Fintype Q] [DecidableEq Q] [Inhabited Q]

/-- a sequence for a closed run -/
noncomputable def seqOf (oc : ν → Q) (G : List (GEv ν)) (x0 : Q) (h : run oc G x0 = some x0) : ℕ → Q :=
  Classical.choose ((run_iff oc G x0 x0).1 h)

theorem seqOf_spec (oc : ν → Q) (G : List (GEv ν)) (x0 : Q) (h : run oc G x0 = some x0) :
    seqOf oc G x0 h 0 = x0 ∧ seqOf oc G x0 h G.length = x0 ∧
      ∀ i (hi : i < G.length), step oc G[i] (seqOf oc G x0 h i) = some (seqOf oc G x0 h (i + 1)) :=
  Classical.choose_spec ((run_iff oc G x0 x0).1 h)

theorem assign_names_getElem (G : List (GEv ν)) (g : Fin (names G).length → Q) (j : Fin (names G).length) :
    assign (names G) g default (names G)[j] = g j := by
  have hnd : (names G).Nodup := List.nodup_dedup _
  have hmem : (names G)[j] ∈ names G := List.getElem_mem j.2
  simp only [assign, hmem, dif_pos]
  congr 1
  apply Fin.ext
  simp [hnd.idxOf_getElem]

/-- **The colourings of a code are at most the solutions of its arc equations.** -/
theorem colG_le_card (G : List (GEv ν)) (hw : HasOver G) (hc : 0 < nUnd G G.length)
    [DecidablePred (ArcSol (Q := Q) G hc)] :
    colG Q G ≤ (Finset.univ.filter (ArcSol (Q := Q) G hc)).card := by
  classical
  have h1 : colG Q G = ∑ g : Fin (names G).length → Q, gtr (assign (names G) g default) G := by
    have hnd : (names G).Nodup := List.nodup_dedup _
    unfold colG
    rw [sumOver_eq_sum _ _ hnd]
    rfl
  set P : Finset ((Fin (names G).length → Q) × Q) :=
    Finset.univ.filter fun p => run (assign (names G) p.1 default) G p.2 = some p.2 with hP
  have h2 : colG Q G = P.card := by
    rw [h1, hP, Finset.card_filter, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun g _ => ?_
    rw [gtr_eq_card, Finset.card_filter]
  rw [h2]
  have hmemP : ∀ p, p ∈ P → run (assign (names G) p.1 default) G p.2 = some p.2 := by
    intro p hp
    exact (Finset.mem_filter.1 hp).2
  let F : ((Fin (names G).length → Q) × Q) → (Fin (nUnd G G.length) → Q) := fun p =>
    if h : run (assign (names G) p.1 default) G p.2 = some p.2 then
      xvec G hc (seqOf (assign (names G) p.1 default) G p.2 h) else fun _ => default
  have hF : ∀ p : (Fin (names G).length → Q) × Q,
      ∀ h : run (assign (names G) p.1 default) G p.2 = some p.2,
      F p = xvec G hc (seqOf (assign (names G) p.1 default) G p.2 h) := by
    intro p h; simp only [F, dif_pos h]
  apply Finset.card_le_card_of_injOn F
  · intro p hp
    have h := hmemP p hp
    rw [Finset.mem_coe, Finset.mem_filter, hF p h]
    obtain ⟨h0, h1', h2'⟩ := seqOf_spec _ G _ h
    exact ⟨Finset.mem_univ _, arcSol_of_steps _ G _ hw h2' (by rw [h1', h0]) hc⟩
  · intro p hp q hq hpq
    have hp' := hmemP p hp
    have hq' := hmemP q hq
    rw [hF p hp', hF q hq'] at hpq
    obtain ⟨p0, p1, pst⟩ := seqOf_spec _ G _ hp'
    obtain ⟨q0, q1, qst⟩ := seqOf_spec _ G _ hq'
    generalize seqOf (assign (names G) p.1 default) G p.2 hp' = sp at p0 p1 pst hpq
    generalize seqOf (assign (names G) q.1 default) G q.2 hq' = sq at q0 q1 qst hpq
    have hpc : sp G.length = sp 0 := by rw [p1, p0]
    have hqc : sq G.length = sq 0 := by rw [q1, q0]
    have hpconst : ∀ i j, i ≤ G.length → j ≤ G.length → arcAt G i = arcAt G j → sp i = sp j :=
      fun i j hi hj h => arc_const _ G sp pst hpc hc hi hj h
    have hqconst : ∀ i j, i ≤ G.length → j ≤ G.length → arcAt G i = arcAt G j → sq i = sq j :=
      fun i j hi hj h => arc_const _ G sq qst hqc hc hi hj h
    have hseq : ∀ i, i ≤ G.length → sp i = sq i := by
      intro i hi
      have := congrFun hpq ⟨arcAt G i, arcAt_lt G hc i⟩
      simp only [xvec] at this
      rw [arcCol_arcAt G sp hpconst hi, arcCol_arcAt G sq hqconst hi] at this
      exact this
    have hx0 : p.2 = q.2 := by rw [← p0, ← q0]; exact hseq 0 (Nat.zero_le _)
    have hg : p.1 = q.1 := by
      funext j
      have hmem : (names G)[j] ∈ names G := List.getElem_mem j.2
      obtain ⟨e, he, hec⟩ := (names_mem G _).1 hmem
      obtain ⟨pp, hpp, hpo, hpcid⟩ := hw e he
      have hA := (step_over _ G[pp] _ _ hpo (pst pp hpp)).1
      have hB := (step_over _ G[pp] _ _ hpo (qst pp hpp)).1
      rw [hpcid, hec, assign_names_getElem] at hA hB
      rw [← hA, ← hB]
      exact hseq pp hpp.le
    exact Prod.ext hg hx0

end count

end Lean42
