/-
  L42.SP.Obl — lemmas about the obligation machinery of the two-ended search (curtainOb, addCurtain,
  addCorner, usable/avail/fine, spanNeed), independent of the word except for the span bound.

  Throughout, `Pg : Nat → Prop` is the property "is a vertex of the gap" that the step proofs supply.
  * `addCurtain_ok`, `addCorner_ok`: if every site the test looks at is either occupied or allowed with
    `Pg`, the test does not discard the node, and every obligation it returns is old or has a site with
    `Pg`.
  * `fine_of`: an obligation with a site within reach that has two usable neighbours passes `fine`.
  * `spanNeed_le2`: the walk of w from v_a to v_b passes all single-site obligations, so the span bound is
    at most b - a.  It is the two-ended form of Len52.SP.spanNeed_le: on each axis the walk visits the
    least and the greatest coordinate among its ends and the sites, in one of two orders, and then
    total variation (`tv_path`) gives the bound.
-/
import L42.SP.Leaf

namespace L42.SP
open Lean42.Spec L42

/-! ## curtainOb -/

theorem curtainOb_cons (occ : Array Bool) (nx a q : Nat) (qs : List Nat) :
    curtainOb occ nx a (q :: qs) =
      if occ' occ nx (back q a) = true then none
      else match curtainOb occ nx a qs with
        | none => none
        | some l => some (if allowed (back q a) = true then back q a :: l else l) := by
  rw [curtainOb.eq_2]; exact rfl

theorem curtainOb_some (occ : Array Bool) (nx a : Nat) : ∀ (qs : List Nat) (q : Nat) (l : Ob), q ∈ qs →
    curtainOb occ nx a qs = some l → occ' occ nx (back q a) = false ∧
      (allowed (back q a) = true → back q a ∈ l)
  | [], _, _, h, _ => absurd h List.not_mem_nil
  | q' :: qs, q, l, h, hc => by
    rw [curtainOb_cons] at hc
    by_cases ho' : occ' occ nx (back q' a) = true
    · rw [if_pos ho'] at hc; exact absurd hc (by simp)
    · rw [if_neg ho'] at hc
      split at hc
      · exact absurd hc (by simp)
      · rename_i l' hl'
        have hc' := Option.some.inj hc
        rcases List.mem_cons.1 h with rfl | h'
        · refine ⟨by simpa using ho', fun hal => ?_⟩
          rw [if_pos hal] at hc'; rw [← hc']; exact List.mem_cons_self
        · obtain ⟨h1, h2⟩ := curtainOb_some occ nx a qs q l' h' hl'
          refine ⟨h1, fun hal => ?_⟩
          by_cases hs : allowed (back q' a) = true
          · rw [if_pos hs] at hc'; rw [← hc']; exact List.mem_cons_of_mem _ (h2 hal)
          · rw [if_neg hs] at hc'; rw [← hc']; exact h2 hal

/-- the obligations after a test: the old ones, and new ones with a site that has `Pg` -/
def OblFrom (Pg : Nat → Prop) (pend p' : List Ob) : Prop := ∀ ob ∈ p', ob ∈ pend ∨ ∃ s ∈ ob, Pg s

/-- a site the test looks at is occupied, or allowed and in the gap -/
def SiteOk (occ : Array Bool) (nx : Nat) (Pg : Nat → Prop) (s : Nat) : Prop :=
  occ' occ nx s = true ∨ (allowed s = true ∧ Pg s)

theorem addCurtain_ok {occ : Array Bool} {nx d : Nat} {tail : Bool} {letters vs : List Nat}
    {pend : List Ob} {Pg : Nat → Prop}
    (h : ∀ m a, firstOnAxis (axis d) letters 0 = some (m, a) → a = rv d →
      ∃ q ∈ (vs.drop 1).take (m - 1), SiteOk occ nx Pg (back q (if tail then d else a))) :
    ∃ p', addCurtain occ nx d tail letters vs pend = some p' ∧ OblFrom Pg pend p' := by
  unfold addCurtain
  split
  · rename_i m a hfa
    by_cases hra : (a == rv d) = true
    · rw [if_pos hra]
      have hra' : a = rv d := by simpa using hra
      obtain ⟨q, hq, hsite⟩ := h m a hfa hra'
      split
      · exact ⟨pend, rfl, fun ob hob => Or.inl hob⟩
      · rename_i hc
        obtain ⟨h1, h2⟩ := curtainOb_some occ nx _ _ q [] hq hc
        rcases hsite with hs | ⟨hal, _⟩
        · rw [h1] at hs; exact absurd hs (by simp)
        · exact absurd (h2 hal) List.not_mem_nil
      · rename_i l hl0 hc
        refine ⟨l :: pend, rfl, fun ob hob => ?_⟩
        rcases List.mem_cons.1 hob with rfl | hob
        · obtain ⟨h1, h2⟩ := curtainOb_some occ nx _ _ q ob hq hc
          rcases hsite with hs | ⟨hal, hpg⟩
          · rw [h1] at hs; exact absurd hs (by simp)
          · exact Or.inr ⟨_, h2 hal, hpg⟩
        · exact Or.inl hob
    · rw [if_neg hra]; exact ⟨pend, rfl, fun ob hob => Or.inl hob⟩
  · exact ⟨pend, rfl, fun ob hob => Or.inl hob⟩

theorem addCorner_ok {occ : Array Bool} {nx : Nat} {cs : Option Nat} {pend : List Ob}
    {Pg : Nat → Prop} (h : ∀ s, cs = some s → SiteOk occ nx Pg s) :
    ∃ p', addCorner occ nx cs pend = some p' ∧ OblFrom Pg pend p' := by
  unfold addCorner
  match cs, h with
  | none, _ => exact ⟨pend, rfl, fun ob hob => Or.inl hob⟩
  | some s, h =>
    simp only
    by_cases ho : occ' occ nx s = true
    · rw [if_pos ho]; exact ⟨pend, rfl, fun ob hob => Or.inl hob⟩
    · rw [if_neg ho]
      rcases h s rfl with hs | ⟨hal, hpg⟩
      · exact absurd hs ho
      · rw [if_pos hal]
        refine ⟨[s] :: pend, rfl, fun ob hob => ?_⟩
        rcases List.mem_cons.1 hob with rfl | hob
        · exact Or.inr ⟨s, List.mem_singleton_self s, hpg⟩
        · exact Or.inl hob

/-! ## usable, avail, fine -/

theorem usable_one {occ : Array Bool} {nx a b x : Nat}
    (h : x = a ∨ x = b ∨ (occ' occ nx x = false ∧ allowed x = true)) : usable occ nx a b x = 1 := by
  unfold usable
  rw [if_pos]
  rcases h with h | h | ⟨h1, h2⟩
  · simp [h]
  · simp [h]
  · simp [h1, h2]

theorem avail_two {occ : Array Bool} {nx a b s d1 d2 : Nat} (h1 : d1 < 6) (h2 : d2 < 6) (hne : d1 ≠ d2)
    (u1 : usable occ nx a b (mv s d1) = 1) (u2 : usable occ nx a b (mv s d2) = 1) :
    2 ≤ avail occ nx a b s := by
  unfold avail
  rcases six_cases h1 with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases six_cases h2 with rfl | rfl | rfl | rfl | rfl | rfl <;> omega

theorem fine_of {occ : Array Bool} {nx a b R : Nat} {ob : Ob} {s : Nat} (hs : s ∈ ob)
    (hd : mdist a s + mdist s b ≤ R) (ha : 2 ≤ avail occ nx a b s) : fine occ nx a b R ob = true := by
  unfold fine
  rw [List.any_eq_true]
  exact ⟨s, hs, by simp [hd, ha]⟩

/-! ## spanNeed -/

/-- the cost on one axis of a walk from coordinate ca to cb that visits lo and hi -/
def spanF2 (ca cb lo hi : Int) : Int :=
  min ((ca - min lo (min ca cb)) + (max hi (max ca cb) - min lo (min ca cb)) + (max hi (max ca cb) - cb))
    ((max hi (max ca cb) - ca) + (max hi (max ca cb) - min lo (min ca cb)) + (cb - min lo (min ca cb)))

theorem go_nil2 (a b : Nat) (lx hx ly hy lz hz : Int) :
    spanNeed.go a b [] lx hx ly hy lz hz =
      (spanF2 (cx a) (cx b) lx hx + spanF2 (cy a) (cy b) ly hy + spanF2 (cz a) (cz b) lz hz).toNat := by
  rw [spanNeed.go.eq_1]; rfl

/-- a value is attained by coordinate g at a time in [a, b] -/
def Att (g : Nat → Int) (a b : Nat) (v : Int) : Prop := ∃ t, a ≤ t ∧ t ≤ b ∧ g t = v

theorem Att.min {g : Nat → Int} {a b : Nat} {u v : Int} (hu : Att g a b u) (hv : Att g a b v) :
    Att g a b (min u v) := by
  by_cases h : u ≤ v
  · rw [Int.min_eq_left h]; exact hu
  · rw [Int.min_eq_right (by omega)]; exact hv

theorem Att.max {g : Nat → Int} {a b : Nat} {u v : Int} (hu : Att g a b u) (hv : Att g a b v) :
    Att g a b (max u v) := by
  by_cases h : u ≤ v
  · rw [Int.max_eq_right h]; exact hv
  · rw [Int.max_eq_left (by omega)]; exact hu

theorem spanF2_le (g : Nat → Int) (a n : Nat) {lo hi : Int}
    (hl : Att g a (a + n) lo) (hh : Att g a (a + n) hi) : spanF2 (g a) (g (a + n)) lo hi ≤ tv g a n := by
  have hca : Att g a (a + n) (g a) := ⟨a, Nat.le_refl _, by omega, rfl⟩
  have hcb : Att g a (a + n) (g (a + n)) := ⟨a + n, by omega, Nat.le_refl _, rfl⟩
  obtain ⟨tl, htl1, htl2, htl⟩ := hl.min (hca.min hcb)
  obtain ⟨th, hth1, hth2, hth⟩ := hh.max (hca.max hcb)
  unfold spanF2
  by_cases ho : tl ≤ th
  · have := tv_path g htl1 ho hth2
    rw [htl, hth] at this
    omega
  · have := tv_path g hth1 (Nat.le_of_lt (Nat.lt_of_not_le ho)) htl2
    rw [htl, hth] at this
    omega

/-- the packed vertex v_m -/
def Pv (w : List Nat) (m : Nat) : Nat := pk (vtx w m)

section
variable {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%)
include hS hN

theorem vtx_inB {m : Nat} (hm : m ≤ w.length) : InB (vtx w m) := (vtx_VB hS hN hm).inB

/-- the walk of w from v_a to v_b visits all single-site obligations: the span bound -/
theorem go_le2 (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) :
    ∀ (pl : List Ob) (lx hx ly hy lz hz : Int),
    Att (fun t => (vtx w t).x) a b lx → Att (fun t => (vtx w t).x) a b hx →
    Att (fun t => (vtx w t).y) a b ly → Att (fun t => (vtx w t).y) a b hy →
    Att (fun t => (vtx w t).z) a b lz → Att (fun t => (vtx w t).z) a b hz →
    (∀ ob ∈ pl, ∀ s, ob = [s] → ∃ m, a ≤ m ∧ m ≤ b ∧ s = Pv w m) →
    spanNeed.go (Pv w a) (Pv w b) pl lx hx ly hy lz hz ≤ b - a
  | [], lx, hx, ly, hy, lz, hz, h1, h2, h3, h4, h5, h6, _ => by
    rw [go_nil2]
    have hia := vtx_inB hS hN (by omega : a ≤ w.length)
    have hib := vtx_inB hS hN hb
    have e : a + (b - a) = b := by omega
    have sx := spanF2_le (fun t => (vtx w t).x) a (b - a) (by rw [e]; exact h1) (by rw [e]; exact h2)
    have sy := spanF2_le (fun t => (vtx w t).y) a (b - a) (by rw [e]; exact h3) (by rw [e]; exact h4)
    have sz := spanF2_le (fun t => (vtx w t).z) a (b - a) (by rw [e]; exact h5) (by rw [e]; exact h6)
    have hsum := tv_sum (w := w) a (b - a) (by omega)
    rw [e] at sx sy sz
    unfold Pv
    rw [cx_pk hia, cy_pk hia, cz_pk hia, cx_pk hib, cy_pk hib, cz_pk hib]
    try simp only at sx sy sz
    omega
  | ob :: rest, lx, hx, ly, hy, lz, hz, h1, h2, h3, h4, h5, h6, hp => by
    have hp' : ∀ ob ∈ rest, ∀ s, ob = [s] → ∃ m, a ≤ m ∧ m ≤ b ∧ s = Pv w m :=
      fun ob h => hp ob (List.mem_cons_of_mem _ h)
    match ob, hp with
    | [], _ =>
      rw [spanNeed.go.eq_3 _ _ _ _ _ _ _ _ _ _ (by simp)]
      exact go_le2 a b hab hb rest _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 hp'
    | s :: t :: u, _ =>
      rw [spanNeed.go.eq_3 _ _ _ _ _ _ _ _ _ _ (by simp)]
      exact go_le2 a b hab hb rest _ _ _ _ _ _ h1 h2 h3 h4 h5 h6 hp'
    | [s], hp =>
      rw [spanNeed.go.eq_2]
      obtain ⟨m, hm1, hm2, rfl⟩ := hp [s] List.mem_cons_self s rfl
      have him := vtx_inB hS hN (by omega : m ≤ w.length)
      have ax : Att (fun t => (vtx w t).x) a b (cx (Pv w m)) := ⟨m, hm1, hm2, (cx_pk him).symm⟩
      have ay : Att (fun t => (vtx w t).y) a b (cy (Pv w m)) := ⟨m, hm1, hm2, (cy_pk him).symm⟩
      have az : Att (fun t => (vtx w t).z) a b (cz (Pv w m)) := ⟨m, hm1, hm2, (cz_pk him).symm⟩
      exact go_le2 a b hab hb rest _ _ _ _ _ _ (h1.min ax) (h2.max ax) (h3.min ay) (h4.max ay)
        (h5.min az) (h6.max az) hp'

theorem spanNeed_le2 (a b : Nat) (hab : a ≤ b) (hb : b ≤ w.length) (pl : List Ob)
    (hp : ∀ ob ∈ pl, ∀ s, ob = [s] → ∃ m, a ≤ m ∧ m ≤ b ∧ s = Pv w m) :
    spanNeed (Pv w a) (Pv w b) pl ≤ b - a := by
  have hia := vtx_inB hS hN (by omega : a ≤ w.length)
  have z : ∀ (g : Nat → Int) (v : Int), g a = v → Att g a b v := fun g v hg => ⟨a, Nat.le_refl _, hab, hg⟩
  unfold spanNeed
  exact go_le2 hS hN a b hab hb pl _ _ _ _ _ _
    (z _ _ (by unfold Pv; rw [cx_pk hia])) (z _ _ (by unfold Pv; rw [cx_pk hia]))
    (z _ _ (by unfold Pv; rw [cy_pk hia])) (z _ _ (by unfold Pv; rw [cy_pk hia]))
    (z _ _ (by unfold Pv; rw [cz_pk hia])) (z _ _ (by unfold Pv; rw [cz_pk hia])) hp

end

end L42.SP
