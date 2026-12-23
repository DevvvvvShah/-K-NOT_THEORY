/-
  Lean42.FanGen -- genericity of the polygons of the fan, read in the chart of the Delta-triangle `T = abc`.

  The chart `ch` (Lean42.Chart) is an affine bijection of the drawing plane onto ℚ², sending the drawings of
  `a, b, c` to `(0,0), (1,0), (0,1)`.  Every condition of `Gen` is a statement about drawn points and drawn
  directions, so it can be checked in the chart.  This file gives the dictionary:

  * `cp e r` : the chart point of the edge `e` at parameter `r`;
  * two drawn points agree iff their chart points agree (`dpt_iff_cp`);
  * the determinant `den` of two drawn directions is `Odet abc` times the determinant of the chart directions
    (`den_chart`), so it vanishes iff the chart directions are parallel.
-/
import Lean42.FanCtx

set_option autoImplicit false

namespace Lean42

section dict
variable {α β : ℚ} {a b c : Pt}

/-- the chart point of the edge `e` at parameter `r` -/
def cp (α β : ℚ) (a b c : Pt) (e : Edge) (r : ℚ) : ℚ × ℚ := ch α β a b c (lerp3 e.1 e.2 r)

/-- the chart depends only on the drawing -/
theorem ch_of_prj {x y : Pt} (h : prj α β x = prj α β y) : ch α β a b c x = ch α β a b c y := by
  simp only [ch, lb, lc, h]

theorem cp_eq (e : Edge) (r : ℚ) :
    cp α β a b c e r = ((cp α β a b c e 0).1 + r * ((cp α β a b c e 1).1 - (cp α β a b c e 0).1),
      (cp α β a b c e 0).2 + r * ((cp α β a b c e 1).2 - (cp α β a b c e 0).2)) := by
  simp only [cp, ch_lerp]
  simp

theorem cp_zero (e : Edge) : cp α β a b c e 0 = ch α β a b c e.1 := by simp [cp, lerp3]
theorem cp_one (e : Edge) : cp α β a b c e 1 = ch α β a b c e.2 := by simp [cp, lerp3]

/-- **Meetings in the chart.** -/
theorem dpt_iff_cp (hO : Odet α β a b c ≠ 0) (e f : Edge) (r t : ℚ) :
    dpt α β e r = dpt α β f t ↔ cp α β a b c e r = cp α β a b c f t := by
  have h1 : dpt α β e r = prj α β (lerp3 e.1 e.2 r) := (prj_lerp3 α β _ _ _).symm
  have h2 : dpt α β f t = prj α β (lerp3 f.1 f.2 t) := (prj_lerp3 α β _ _ _).symm
  rw [h1, h2]
  exact ⟨fun h => ch_of_prj h, fun h => prj_of_ch hO _ _ h⟩

/-- the chart direction of an edge -/
def cdir (α β : ℚ) (a b c : Pt) (e : Edge) : ℚ × ℚ :=
  ((ch α β a b c e.2).1 - (ch α β a b c e.1).1, (ch α β a b c e.2).2 - (ch α β a b c e.1).2)

/-- **Parallel drawings in the chart.** -/
theorem den_chart (hO : Odet α β a b c ≠ 0) (e f : Edge) :
    (pd α β e f).2.2.1 = Odet α β a b c * det2 (cdir α β a b c e) (cdir α β a b c f) := by
  have := det_chart (a := a) (b := b) (c := c) hO e.2 e.1 f.2 f.1
  simp only [det2] at this
  simp only [pd, cdir, det2]
  linarith

theorem den_ne_iff (hO : Odet α β a b c ≠ 0) (e f : Edge) :
    (pd α β e f).2.2.1 ≠ 0 ↔ det2 (cdir α β a b c e) (cdir α β a b c f) ≠ 0 := by
  rw [den_chart hO]; exact ⟨fun h h' => h (by rw [h', mul_zero]), fun h => mul_ne_zero hO h⟩

theorem prj_ne_iff (hO : Odet α β a b c ≠ 0) (x y : Pt) :
    prj α β x ≠ prj α β y ↔ ch α β a b c x ≠ ch α β a b c y :=
  ⟨fun h h' => h (prj_of_ch hO _ _ h'), fun h h' => h (ch_of_prj h')⟩

end dict

/-! ### Genericity pair by pair

`GM e f` says: every meeting of the drawings of `e` and `f` is a crossing (the edges are non-adjacent, the
meeting is interior to both, the drawings are not parallel) or the drawing of a common vertex, met at the right
ends.  `Gen` of an edge list is equivalent to `GM` for all pairs, plus `GVert`, no 2-cycles and no triple points. -/

section gm
variable {α β : ℚ}

def GM (α β : ℚ) (e f : Edge) : Prop :=
  ∀ r t : ℚ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ 1 → dpt α β e r = dpt α β f t →
    (nonAdj e f = true ∧ 0 < r ∧ r < 1 ∧ 0 < t ∧ t < 1 ∧ (pd α β e f).2.2.1 ≠ 0) ∨
    (e.2 = f.1 ∧ r = 1 ∧ t = 0) ∨ (f.2 = e.1 ∧ r = 0 ∧ t = 1)

theorem nonAdj_comm (e f : Edge) : nonAdj e f = nonAdj f e := by
  unfold nonAdj
  apply decide_eq_decide.2
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨Ne.symm h1, h3, h2⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨Ne.symm h1, h3, h2⟩

theorem den_comm (e f : Edge) : (pd α β f e).2.2.1 = -(pd α β e f).2.2.1 := by
  simp only [pd]; ring

theorem GM.symm {e f : Edge} (h : GM α β e f) : GM α β f e := by
  intro r t hr0 hr1 ht0 ht1 hm
  rcases h t r ht0 ht1 hr0 hr1 hm.symm with ⟨hn, a1, a2, a3, a4, hd⟩ | ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · refine Or.inl ⟨by rw [nonAdj_comm]; exact hn, a3, a4, a1, a2, ?_⟩
    rw [den_comm]; exact neg_ne_zero.2 hd
  · exact Or.inr (Or.inr ⟨h1, h3, h2⟩)
  · exact Or.inr (Or.inl ⟨h1, h3, h2⟩)

theorem gm_of_gen {L : List Edge} (hG : Gen α β L) {e f : Edge} (he : e ∈ L) (hf : f ∈ L) (hne : e ≠ f) :
    GM α β e f := by
  intro r t hr0 hr1 ht0 ht1 hm
  by_cases hn : nonAdj e f = true
  · obtain ⟨h1, h2, h3, h4, hd⟩ := hG.nonadj e he f hf hn r t hr0 hr1 ht0 ht1 hm
    exact Or.inl ⟨hn, h1, h2, h3, h4, hd⟩
  · have hn' : ¬ (e ≠ f ∧ e.2 ≠ f.1 ∧ f.2 ≠ e.1) := by simpa [nonAdj] using hn
    by_cases h21 : e.2 = f.1
    · exact Or.inr (Or.inl ⟨h21, hG.adj e he f hf h21 hne r t hr0 hr1 ht0 ht1 hm⟩)
    · have h12 : f.2 = e.1 := by
        by_contra h; exact hn' ⟨hne, h21, h⟩
      obtain ⟨a1, a2⟩ := hG.adj f hf e he h12 (Ne.symm hne) t r ht0 ht1 hr0 hr1 hm.symm
      exact Or.inr (Or.inr ⟨h12, a2, a1⟩)

/-- no triple point: two different edges never cross a third one at the same point -/
def NoTriple (α β : ℚ) (L : List Edge) : Prop :=
  ∀ e ∈ L, ∀ f ∈ L, ∀ g ∈ L, f ≠ g → nonAdj e f = true → nonAdj e g = true →
    ∀ r t t' : ℚ, 0 < r → r < 1 → 0 < t → t < 1 → 0 < t' → t' < 1 →
      dpt α β e r = dpt α β f t → dpt α β e r = dpt α β g t' → False

theorem nodup_filterMap_mem {γ δ : Type} {L : List γ} (hnd : L.Nodup) (ψ : γ → Option δ)
    (h : ∀ f ∈ L, ∀ g ∈ L, ∀ p, p ∈ ψ f → p ∈ ψ g → f = g) : (L.filterMap ψ).Nodup := by
  induction L with
  | nil => simp
  | cons x xs ih =>
    rw [List.nodup_cons] at hnd
    have ih' := ih hnd.2 (fun f hf g hg p h1 h2 => h f (by simp [hf]) g (by simp [hg]) p h1 h2)
    cases hx : ψ x with
    | none => rw [List.filterMap_cons_none hx]; exact ih'
    | some p =>
      rw [List.filterMap_cons_some hx, List.nodup_cons]
      refine ⟨fun hp => ?_, ih'⟩
      obtain ⟨y, hy, hyp⟩ := List.mem_filterMap.1 hp
      have := h x (by simp) y (by simp [hy]) p hx hyp
      exact hnd.1 (this ▸ hy)

theorem dup_of_two {γ δ : Type} {L : List γ} {ψ : γ → Option δ} (hnd : (L.filterMap ψ).Nodup) {f g : γ}
    (hf : f ∈ L) (hg : g ∈ L) (hfg : f ≠ g) {p : δ} (h1 : ψ f = some p) (h2 : ψ g = some p) : False := by
  induction L with
  | nil => simp at hf
  | cons x xs ih =>
    rcases List.mem_cons.1 hf with rfl | hf'
    · have hg' : g ∈ xs := by
        rcases List.mem_cons.1 hg with h | h
        · exact absurd h.symm hfg
        · exact h
      rw [List.filterMap_cons_some h1, List.nodup_cons] at hnd
      exact hnd.1 (List.mem_filterMap.2 ⟨g, hg', h2⟩)
    · rcases List.mem_cons.1 hg with rfl | hg'
      · rw [List.filterMap_cons_some h2, List.nodup_cons] at hnd
        exact hnd.1 (List.mem_filterMap.2 ⟨f, hf', h1⟩)
      · apply ih _ hf' hg'
        cases hx : ψ x with
        | none => rwa [List.filterMap_cons_none hx] at hnd
        | some q => rw [List.filterMap_cons_some hx, List.nodup_cons] at hnd; exact hnd.2

theorem pd_of_noTriple {L : List Edge} (hnd : L.Nodup) (h : NoTriple α β L) : ParDistinct α β L := by
  intro e he
  unfold evOn
  rw [List.map_filterMap]
  apply nodup_filterMap_mem hnd
  intro f hfL g hgL p hf hg
  by_contra hfg
  have key : ∀ k : Edge, p ∈ Option.map Prod.fst (if nonAdj e k = true then evFrom α β e k else none) →
      nonAdj e k = true ∧ ∃ x : Xing, xing α β e k = some x ∧ x.s = p := by
    intro k hk
    by_cases hn : nonAdj e k = true
    · rw [if_pos hn] at hk
      refine ⟨hn, ?_⟩
      unfold evFrom at hk
      cases hx : xing α β e k with
      | none => rw [hx] at hk; simp at hk
      | some x => rw [hx] at hk; simp at hk; exact ⟨x, rfl, hk⟩
    · rw [if_neg hn] at hk; simp at hk
  obtain ⟨hnf, x, hx, hxs⟩ := key f hf
  obtain ⟨hng, y, hy, hys⟩ := key g hg
  obtain ⟨-, -, x1, x2, x3, x4⟩ := xing_params α β e f x hx
  obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e g y hy
  have px : dpt α β e x.s = dpt α β f x.t := xing_point α β e f x hx
  have py : dpt α β e y.s = dpt α β g y.t := xing_point α β e g y hy
  rw [hxs] at px x1 x2; rw [hys] at py
  exact h e he f hfL g hgL hfg hnf hng p x.t y.t x1 x2 x3 x4 y3 y4 px py

theorem noTriple_of_pd {L : List Edge} (hpd : ParDistinct α β L) (hG : GNonAdj α β L) : NoTriple α β L := by
  intro e he f hf g hg hfg hnf hng r t t' hr0 hr1 ht0 ht1 ht0' ht1' hmf hmg
  obtain ⟨-, -, -, -, hdf⟩ := hG e he f hf hnf r t hr0.le hr1.le ht0.le ht1.le hmf
  obtain ⟨-, -, -, -, hdg⟩ := hG e he g hg hng r t' hr0.le hr1.le ht0'.le ht1'.le hmg
  obtain ⟨x, hx, hxs, -⟩ := xing_of_meet α β e f hdf r t ⟨hr0, hr1⟩ ⟨ht0, ht1⟩ hmf
  obtain ⟨y, hy, hys, -⟩ := xing_of_meet α β e g hdg r t' ⟨hr0, hr1⟩ ⟨ht0', ht1'⟩ hmg
  have hnd := hpd e he
  unfold evOn at hnd
  rw [List.map_filterMap] at hnd
  have vf : Option.map Prod.fst (if nonAdj e f = true then evFrom α β e f else none) = some r := by
    rw [if_pos hnf]; simp [evFrom, hx, hxs]
  have vg : Option.map Prod.fst (if nonAdj e g = true then evFrom α β e g else none) = some r := by
    rw [if_pos hng]; simp [evFrom, hy, hys]
  exact dup_of_two hnd hf hg hfg vf vg

theorem gen_of_gm {L : List Edge} (hV : GVert α β L) (hgm : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → GM α β e f)
    (h2 : ∀ e ∈ L, ∀ f ∈ L, e ≠ f → e.2 = f.1 → f.2 = e.1 → False) (hpd : ParDistinct α β L) : Gen α β L where
  vert := hV
  nonadj := by
    intro e he f hf hn r t hr0 hr1 ht0 ht1 hm
    have hne : e ≠ f := by intro h; subst h; simp [nonAdj] at hn
    rcases hgm e he f hf hne r t hr0 hr1 ht0 ht1 hm with ⟨-, a1, a2, a3, a4, hd⟩ | ⟨h1, -⟩ | ⟨h1, -⟩
    · exact ⟨a1, a2, a3, a4, hd⟩
    · simp [nonAdj, h1] at hn
    · simp [nonAdj, h1] at hn
  adj := by
    intro e he f hf h21 hne r t hr0 hr1 ht0 ht1 hm
    rcases hgm e he f hf hne r t hr0 hr1 ht0 ht1 hm with ⟨hn, -⟩ | ⟨-, a1, a2⟩ | ⟨h12, -⟩
    · simp [nonAdj, h21] at hn
    · exact ⟨a1, a2⟩
    · exact (h2 e he f hf hne h21 h12).elim
  pdist := hpd

/-- no crossing: the drawings of `e` and `f` meet at most in the drawing of a common vertex, at the right ends -/
def NX (α β : ℚ) (e f : Edge) : Prop :=
  ∀ r t : ℚ, 0 ≤ r → r ≤ 1 → 0 ≤ t → t ≤ 1 → dpt α β e r = dpt α β f t →
    (e.2 = f.1 ∧ r = 1 ∧ t = 0) ∨ (f.2 = e.1 ∧ r = 0 ∧ t = 1)

theorem NX.symm {e f : Edge} (h : NX α β e f) : NX α β f e := by
  intro r t hr0 hr1 ht0 ht1 hm
  rcases h t r ht0 ht1 hr0 hr1 hm.symm with ⟨h1, h2, h3⟩ | ⟨h1, h2, h3⟩
  · exact Or.inr ⟨h1, h3, h2⟩
  · exact Or.inl ⟨h1, h3, h2⟩

theorem NX.gm {e f : Edge} (h : NX α β e f) : GM α β e f := fun r t a1 a2 a3 a4 hm => Or.inr (h r t a1 a2 a3 a4 hm)

theorem dpt_half_rev (e : Edge) : dpt α β e (1/2) = dpt α β (e.2, e.1) (1/2) := by
  simp only [dpt, dl]; ext <;> simp only <;> ring

/-- `GM` excludes equal edges and 2-cycles -/
theorem GM.ne {e f : Edge} (h : GM α β e f) : e ≠ f := by
  intro hef; subst hef
  rcases h (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) rfl with ⟨hn, -⟩ | ⟨-, h1, -⟩ | ⟨-, h1, -⟩
  · simp [nonAdj] at hn
  · norm_num at h1
  · norm_num at h1

theorem GM.no2 {e f : Edge} (h : GM α β e f) (h1 : e.2 = f.1) (h2 : f.2 = e.1) : False := by
  have hf : f = (e.2, e.1) := by rw [h1, ← h2]
  have hm : dpt α β e (1/2) = dpt α β f (1/2) := by rw [hf]; exact dpt_half_rev e
  rcases h (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num) (by norm_num) hm with ⟨hn, -⟩ | ⟨-, h3, -⟩ | ⟨-, h3, -⟩
  · simp [nonAdj, h1] at hn
  · norm_num at h3
  · norm_num at h3

/-- **Genericity from pairwise data.** -/
theorem gen_of_pw {L : List Edge} (hpw : L.Pairwise (GM α β)) (hV : GVert α β L) (hT : NoTriple α β L) :
    Gen α β L := by
  have hnd : L.Nodup := hpw.imp (fun h => h.ne)
  have hsym : L.Pairwise (fun e f => GM α β e f ∧ GM α β f e) := hpw.imp (fun h => ⟨h, h.symm⟩)
  haveI : Std.Symm (fun e f => GM α β e f ∧ GM α β f e) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  have hall := hsym.forall
  refine gen_of_gm hV (fun e he f hf hne => (hall he hf hne).1) ?_ (pd_of_noTriple hnd hT)
  intro e he f hf hne h1 h2
  exact (hall he hf hne).1.no2 h1 h2

end gm

/-! ### Subsegments

A fan edge on a side `σ` of `P` or `P'` is a subsegment `sub σ l1 l2`.  Its meetings with an edge `e` are
meetings of `e` with `σ`; so `GM e σ` gives `GM e (sub σ l1 l2)`, provided `e` does not pass through the drawn
end points of the subsegment that are interior to `σ`. -/

section subseg
variable {α β : ℚ}

def sub (σ : Edge) (l1 l2 : ℚ) : Edge := (lerp3 σ.1 σ.2 l1, lerp3 σ.1 σ.2 l2)

theorem dpt_eq_prj (e : Edge) (r : ℚ) : dpt α β e r = prj α β (lerp3 e.1 e.2 r) := (prj_lerp3 α β _ _ _).symm

theorem dpt_sub (σ : Edge) (l1 l2 ρ : ℚ) :
    dpt α β (sub σ l1 l2) ρ = dpt α β σ (l1 + ρ * (l2 - l1)) := by
  simp only [dpt, sub, prj_lerp3, dl]
  ext <;> simp only <;> ring

theorem den_sub (e σ : Edge) (l1 l2 : ℚ) :
    (pd α β e (sub σ l1 l2)).2.2.1 = (l2 - l1) * (pd α β e σ).2.2.1 := by
  simp only [pd, sub, prj_lerp3, dl]; ring

theorem dpt_zero' (e : Edge) : dpt α β e 0 = prj α β e.1 := by simp [dpt, dl]
theorem dpt_one' (e : Edge) : dpt α β e 1 = prj α β e.2 := by simp [dpt, dl]

theorem lerp3_zero' (x y : Pt) : lerp3 x y 0 = x := by simp [lerp3]
theorem lerp3_one' (x y : Pt) : lerp3 x y 1 = y := by simp [lerp3]

theorem gm_sub {e σ : Edge} (hσ : GM α β e σ) (l1 l2 : ℚ) (h0 : 0 ≤ l1) (h12 : l1 < l2) (h1 : l2 ≤ 1)
    (hend1 : l1 ≠ 0 → ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β σ l1)
    (hend2 : l2 ≠ 1 → ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β σ l2) :
    GM α β e (sub σ l1 l2) := by
  intro r ρ hr0 hr1 hρ0 hρ1 hm
  rw [dpt_sub] at hm
  have hμ0 : 0 ≤ l1 + ρ * (l2 - l1) := by nlinarith
  have hμ1 : l1 + ρ * (l2 - l1) ≤ 1 := by nlinarith
  rcases hσ r _ hr0 hr1 hμ0 hμ1 hm with ⟨hn, a1, a2, a3, a4, hd⟩ | ⟨h21, b1, b2⟩ | ⟨h12', b1, b2⟩
  · left
    have hnσ : e ≠ σ ∧ e.2 ≠ σ.1 ∧ σ.2 ≠ e.1 := by simpa [nonAdj] using hn
    have m1 : e.2 ≠ (sub σ l1 l2).1 := by
      intro h
      have q : dpt α β e 1 = dpt α β σ l1 := by rw [dpt_one', dpt_eq_prj, h]; rfl
      rcases hσ 1 l1 zero_le_one le_rfl h0 (by linarith) q with ⟨-, -, c, -⟩ | ⟨c, -, c2⟩ | ⟨-, c, -⟩
      · exact lt_irrefl _ c
      · exact hnσ.2.1 c
      · exact one_ne_zero c
    have m2 : (sub σ l1 l2).2 ≠ e.1 := by
      intro h
      have q : dpt α β e 0 = dpt α β σ l2 := by rw [dpt_zero', dpt_eq_prj, ← h]; rfl
      rcases hσ 0 l2 le_rfl zero_le_one (by linarith) h1 q with ⟨-, c, -⟩ | ⟨-, c, -⟩ | ⟨c, -, -⟩
      · exact lt_irrefl _ c
      · exact zero_ne_one c
      · exact hnσ.2.2 c
    have m3 : e ≠ sub σ l1 l2 := by
      intro h
      have q : dpt α β e 0 = dpt α β σ l1 := by rw [dpt_zero', dpt_eq_prj, h]; rfl
      rcases hσ 0 l1 le_rfl zero_le_one h0 (by linarith) q with ⟨-, c, -⟩ | ⟨-, c, -⟩ | ⟨-, -, c⟩
      · exact lt_irrefl _ c
      · exact zero_ne_one c
      · linarith
    refine ⟨by simp [nonAdj, m1, m2, m3], a1, a2, ?_, ?_, ?_⟩
    · rcases lt_or_eq_of_le hρ0 with h | h
      · exact h
      · subst h
        have hl : l1 ≠ 0 := by intro h'; rw [h'] at a3; simp at a3
        exact absurd (by simpa using hm) (hend1 hl r hr0 hr1)
    · rcases lt_or_eq_of_le hρ1 with h | h
      · exact h
      · subst h
        have hl : l2 ≠ 1 := by intro h'; rw [h'] at a4; simp at a4
        exact absurd (by simpa using hm) (hend2 hl r hr0 hr1)
    · rw [den_sub]; exact mul_ne_zero (by linarith) hd
  · have hl1 : l1 = 0 := by nlinarith
    have hρ : ρ = 0 := by
      have b3 : ρ * l2 = 0 := by rw [hl1] at b2; linarith
      rcases mul_eq_zero.1 b3 with h | h
      · exact h
      · exact absurd h (by linarith)
    right; left
    refine ⟨?_, b1, hρ⟩
    simp only [sub, hl1, lerp3_zero']; exact h21
  · have hρ : ρ = 1 := by nlinarith
    have hl2 : l2 = 1 := by rw [hρ] at b2; linarith
    right; right
    refine ⟨?_, b1, hρ⟩
    simp only [sub, hl2, lerp3_one']; exact h12'

end subseg

end Lean42
