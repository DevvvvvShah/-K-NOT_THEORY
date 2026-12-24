import U2rs.Proofs.Plane.Book
/-! # `step_prime_in` / `step_prime_out` (`-prime`, stair off): maintenance and soundness

`chainS s a` reads the levels of the placed chain from `pb`.  The maintenance theorem `prime_in_spec` says that
`step_prime_in` turns `Book s (chainS s) n` into the book of the chain extended by the new vertex `nx`
(`chainS_head` / `chainS_tail` say that this is `chainS` after `step_push`), and either cuts with the state
unchanged or keeps it; `prime_out_spec` restores the old plane fields.  `prime_sound` says that for a polygon
`w` with `PlaneOK` that extends the new node, the owed crossings fit in the remaining letters. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## The chain of the state -/

/-- the levels on axis a of pb[60 - T], ..., pb[60 + H] -/
def chainS (s : Srch) (a : Nat) : List Int :=
  (List.range (s.nh.val.toNat + s.nt.val.toNat + 1)).map fun i =>
    axC a (s.pb.val[60 - s.nt.val.toNat + i]!).val.toNat

theorem chainS_length (s : Srch) (a : Nat) : (chainS s a).length = s.nh.val.toNat + s.nt.val.toNat + 1 := by
  simp [chainS]

theorem chainS_end_head (s : Srch) (a : Nat) (hT : s.nt.val.toNat ≤ 60) :
    endL 0 (chainS s a) = axC a (s.pb.val[60 + s.nh.val.toNat]!).val.toNat := by
  unfold endL chainS
  rw [if_pos rfl, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
  rw [show 60 - s.nt.val.toNat + (s.nh.val.toNat + s.nt.val.toNat) = 60 + s.nh.val.toNat by omega]

theorem chainS_end_tail (s : Srch) (a : Nat) (side : Int) (hs : side ≠ 0) :
    endL side (chainS s a) = axC a (s.pb.val[60 - s.nt.val.toNat]!).val.toNat := by
  unfold endL chainS
  rw [if_neg hs, List.range_succ_eq_map]
  simp

/-- after `step_push` on the head side the chain has the new vertex at its end -/
theorem chainS_head (s s' : Srch) (nx : Std.I32) (a : Nat) (hH : 0 ≤ s.nh.val) (hT : 0 ≤ s.nt.val)
    (hlen : s.nh.val.toNat ≤ 60 ∧ s.nt.val.toNat ≤ 60)
    (hnh : s'.nh.val = s.nh.val + 1) (hnt : s'.nt = s.nt)
    (hpb : s'.pb.val = s.pb.val.set (60 + s.nh.val + 1).toNat nx) :
    chainS s' a = extL 0 (axC a nx.val.toNat) (chainS s a) := by
  unfold chainS extL
  rw [if_pos rfl, hnt, hnh, hpb]
  rw [show (s.nh.val + 1).toNat + s.nt.val.toNat + 1 = (s.nh.val.toNat + s.nt.val.toNat + 1) + 1 by omega,
    List.range_succ, List.map_append, List.map_singleton]
  have hi : (60 + s.nh.val + 1).toNat = 60 + s.nh.val.toNat + 1 := by omega
  congr 1
  · apply List.map_congr_left
    intro i hi'
    have := List.mem_range.1 hi'
    rw [gs_ne _ _ _ _ (by omega)]
  · rw [show 60 - s.nt.val.toNat + (s.nh.val.toNat + s.nt.val.toNat + 1) = (60 + s.nh.val + 1).toNat by omega,
      gs_self _ _ _ (by simp; omega)]

/-- after `step_push` on the tail side the chain has the new vertex at its start -/
theorem chainS_tail (s s' : Srch) (nx : Std.I32) (a : Nat) (side : Int) (hs : side ≠ 0)
    (hH : 0 ≤ s.nh.val) (hT : 0 ≤ s.nt.val)
    (hlen : s.nh.val.toNat ≤ 60 ∧ s.nt.val.toNat < 60)
    (hnh : s'.nh = s.nh) (hnt : s'.nt.val = s.nt.val + 1)
    (hpb : s'.pb.val = s.pb.val.set (60 - s.nt.val - 1).toNat nx) :
    chainS s' a = extL side (axC a nx.val.toNat) (chainS s a) := by
  unfold chainS extL
  rw [if_neg hs, hnt, hnh, hpb]
  rw [show s.nh.val.toNat + (s.nt.val + 1).toNat + 1 = (s.nh.val.toNat + s.nt.val.toNat + 1) + 1 by omega,
    List.range_succ_eq_map, List.map_cons, List.map_map]
  have e0 : 60 - (s.nt.val + 1).toNat + 0 = (60 - s.nt.val - 1).toNat := by omega
  rw [e0, gs_self _ _ _ (by simp; omega)]
  congr 1
  apply List.map_congr_left
  intro i hi'
  have := List.mem_range.1 hi'
  simp only [Function.comp]
  rw [show 60 - (s.nt.val + 1).toNat + (i + 1) = 60 - s.nt.val.toNat + i by omega, gs_ne _ _ _ _ (by omega)]

/-! ## One step on the grid -/

/-- a packed point whose neighbours are again packed points without wrap-around -/
def Mid (p : Std.I32) : Prop :=
  4096 ≤ p.val ∧ p.val < 131072 ∧ ∀ a, a < 3 → -30 ≤ axC a p.val.toNat ∧ axC a p.val.toNat ≤ 27

theorem axC_step (from_ nx d : Std.I32) (hf : Mid from_) (hd : 0 ≤ d.val ∧ d.val < 6)
    (hnx : nx.val = from_.val + Geometry.delta d.val.toNat) (a : Nat) (ha : a < 3) :
    axC a nx.val.toNat = axC a from_.val.toNat +
      (if a = d.val.toNat / 2 then (if d.val % 2 = 1 then -1 else 1) else 0) := by
  obtain ⟨h0, h1, hb⟩ := hf
  have b0 := hb 0 (by omega)
  have b1 := hb 1 (by omega)
  have b2 := hb 2 (by omega)
  unfold axC cx cy cz at *
  simp only [show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega,
    ↓reduceIte] at b0 b1 b2
  have hdc : d.val = 0 ∨ d.val = 1 ∨ d.val = 2 ∨ d.val = 3 ∨ d.val = 4 ∨ d.val = 5 := by omega
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases hdc with h | h | h | h | h | h <;> rcases ha' with rfl | rfl | rfl <;>
    simp [Geometry.delta, h] at hnx ⊢ <;> omega

/-! ## `step_prime_in` -/

/-- the plane fields of t are those of s -/
structure SamePlane (s t : Srch) : Prop where
  crs : t.crs = s.crs
  cmn : t.cmn = s.cmn
  cmx : t.cmx = s.cmx
  cdef : t.cdef = s.cdef

/-- the sum of the crossings owed on the three axes -/
def owedSum (s : Srch) : Int := owedS s 0 + owedS s 1 + owedS s 2

/-- what undoes `step_prime_in`: any later state that has the plane fields of s1 gets back those of s -/
def Restores (s s1 : Srch) (side : Std.I32) (au : Std.Usize) (pv : u2rs.search.PrimeSave) : Prop :=
  ∀ t : Srch, t.c = s.c → SamePlane s1 t →
    u2rs.search.Search.step_prime_out t side au pv
      ⦃ r => r = { t with crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef } ⦄

/-- what `step_prime_in` returns: s1 is the state with the step recorded -/
structure PrimeIn (s : Srch) (L' : Nat → List Int) (n : Nat) (side : Std.I32) (au : Std.Usize) (r : Std.I32)
    (s1 : Srch) (res : u2rs.search.PrimeSave × Srch) : Prop where
  book : Book s1 L' (n + 1)
  frame : ∃ crs cmn cmx cdef, s1 = { s with crs := crs, cmn := cmn, cmx := cmx, cdef := cdef }
  keep : res.1.ok = true → owedSum s1 ≤ r.val - 1 ∧ res.2 = s1 ∧ Restores s s1 side au res.1
  cut : res.1.ok = false → r.val - 1 < owedSum s1 ∧ res.2 = s

theorem Book.sum {s L n} (h : Book s L n) :
    (s.cdef.val[0]!).val + (s.cdef.val[1]!).val + (s.cdef.val[2]!).val = owedSum s := by
  unfold owedSum
  rw [h.cdef 0 (by omega), h.cdef 1 (by omega), h.cdef 2 (by omega)]

theorem owedS_bounds {s L n} (h : BookC s L n) {a : Nat} (ha : a < 3) : 0 ≤ owedS s a ∧ owedS s a ≤ 256 := by
  have hr := h.rngO ha
  unfold owedS owedP
  have := owedK_bounds s.c.stair s.zr4.val a (crF s a) (badF s a) (mnF s a) (mxF s a)
    (fun p => (h.crB ha p).1) (mxF s a - mnF s a).toNat
  have h1 := hr.lo
  have h2 := hr.hi
  omega

theorem prime_in_spec (s : Srch) (n : Nat) (hB : Book s (chainS s) n) (hn : n < 56)
    (hp : s.c.prime = true) (hst : s.c.stair = false)
    (side : Std.I32) (d : Std.I32) (au : Std.Usize) (from_ nx : Std.I32) (r : Std.I32)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hf : Mid from_) (hfrom : ∀ a, a < 3 → axC a from_.val.toNat = endL side.val (chainS s a))
    (hnx : nx.val = from_.val + Geometry.delta d.val.toNat)
    (hnxB : ∀ a, a < 3 → -30 ≤ axC a nx.val.toNat ∧ axC a nx.val.toNat ≤ 30)
    (hr : -1000 ≤ r.val ∧ r.val ≤ 1000) :
    u2rs.search.Search.step_prime_in s side d au from_ r ⦃ res =>
      ∃ s1, PrimeIn s (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) n side au r s1 res ⦄ := by
  have hau3 : au.val < 3 := by omega
  have haxis := fun a (ha : a < 3) => axC_step from_ nx d hf hd hnx a ha
  have hc2 := hnxB au.val hau3
  have hc2d : axC au.val nx.val.toNat = endL side.val (chainS s au.val) + if d.val % 2 = 1 then -1 else 1 := by
    rw [haxis _ hau3, if_pos hau, hfrom _ hau3]
  have hL : (fun a => extL side.val (axC a nx.val.toNat) (chainS s a) : Nat → List Int) =
      fun b => if b < 3 then stepL side.val au.val (axC au.val nx.val.toNat) (chainS s) b
        else extL side.val (axC b nx.val.toNat) (chainS s b) := by
    funext b
    split
    · rename_i hb
      unfold stepL
      by_cases hbu : b = au.val
      · rw [if_pos hbu, hbu]
      · rw [if_neg hbu, haxis b hb, if_neg (by omega), Int.add_zero, hfrom b hb]
    · rfl
  unfold u2rs.search.Search.step_prime_in
  simp only [hp, ↓reduceIte]
  refine WP.spec_bind (plane_step_spec s (chainS s) n hB.toBookC hn side.val au hau3 d from_ hd
    ⟨by have := hf.1; omega, hf.2.1⟩ (hfrom _ hau3) _ hc2 hc2d) (fun p hpp => ?_)
  obtain ⟨⟨smn, smx, sdef, pl⟩, s1⟩ := p
  obtain ⟨v, lo, hi, de, e, hv, hlo, hhi, hde⟩ := hpp.st
  have esmn := hpp.smn
  have esmx := hpp.smx
  have esdef := hpp.sdef
  have eplv := hpp.pl
  simp only at e hv hlo hhi hde esmn esmx esdef eplv
  have B1 := book_step hB hn side.val au hau3 _ hc2 (by rw [hc2d]; split <;> omega) _ hpp
  have Book1 : Book s1 (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) (n + 1) := by
    have key : ∀ b, b < 3 → extL side.val (axC b nx.val.toNat) (chainS s b) =
        stepL side.val au.val (axC au.val nx.val.toNat) (chainS s) b := by
      intro b hb
      have := congrFun hL b
      rwa [if_pos hb] at this
    refine ⟨⟨B1.n_le, ?_, ?_, ?_, ?_, ?_, B1.nlo, B1.nhi⟩, B1.cdef⟩
    · intro b hb; rw [key b hb]; exact B1.len b hb
    · intro b hb; rw [key b hb]; exact B1.rng b hb
    · intro b hb; rw [key b hb]; exact B1.cr b hb
    · intro b hb; rw [key b hb]; exact B1.mn b hb
    · intro b hb; rw [key b hb]; exact B1.mx b hb
  have hcfg : s1.c = s.c := by rw [e]; rfl
  have hst1 : s1.c.stair = false := by rw [hcfg, hst]
  have hframe : ∃ crs cmn cmx cdef, s1 = { s with crs := crs, cmn := cmn, cmx := cmx, cdef := cdef } :=
    ⟨_, _, _, _, e⟩
  -- the undo
  have hplv : pl.val < 64 := by
    have := (hB.rng au.val hau3 _ (endL_mem side.val (hB.toBookC.ne hau3)))
    omega
  have hcr0 : -1000 ≤ ((s.crs.val[au.val]!).val[pl.val]!).val := by
    have := (hB.toBookC.crB hau3 ((pl.val : Int) - 32)).1
    unfold crF at this
    rw [show ((pl.val : Int) - 32 + 32).toNat = pl.val by omega] at this
    omega
  have undo : ∀ t : Srch, SamePlane s1 t → u2rs.search.Search.plane_undo t au smn smx sdef pl
      ⦃ r => r = { t with crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef } ⦄ := by
    intro t ht
    exact plane_undo_spec s t au hau3 smn smx sdef pl hplv v lo hi de esmn esmx esdef hv hcr0
      (by rw [ht.crs, e]) (by rw [ht.cmn, e]) (by rw [ht.cmx, e]) (by rw [ht.cdef, e])
  simp only [Std.uncurry_apply_pair, hst1, Bool.false_eq_true, ↓reduceIte]
  have b0 := owedS_bounds B1.toBookC (a := 0) (by omega)
  have b1 := owedS_bounds B1.toBookC (a := 1) (by omega)
  have b2 := owedS_bounds B1.toBookC (a := 2) (by omega)
  have c0 := B1.cdef 0 (by omega)
  have c1 := B1.cdef 1 (by omega)
  have c2 := B1.cdef 2 (by omega)
  have l0 : (0 : Nat) < s1.cdef.val.length := by simp
  have l1 : (1 : Nat) < s1.cdef.val.length := by simp
  have l2 : (2 : Nat) < s1.cdef.val.length := by simp
  rw [gb _ _ l0] at c0
  rw [gb _ _ l1] at c1
  rw [gb _ _ l2] at c2
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have v4 : i4.val = owedS s1 0 := by rw [hi4]; simpa using c0
  have v5 : i5.val = owedS s1 1 := by rw [hi5]; simpa using c1
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have v7 : i7.val = owedS s1 2 := by rw [hi7]; simpa using c2
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  have hsum : i8.val = owedSum s1 := by unfold owedSum; omega
  split
  · rename_i hgt
    have hgt' : r.val - 1 < owedSum s1 := by
      have : i9.val < i8.val := by scalar_tac
      omega
    rw [if_neg (by rw [hst1]; simp)]
    refine WP.spec_bind (Pₘ := fun x : Srch => x = s1) (by simp) (fun x hx => ?_)
    rw [hx]
    refine WP.spec_bind (undo s1 ⟨rfl, rfl, rfl, rfl⟩) (fun s4 h4 => ?_)
    simp only [WP.spec_ok]
    refine ⟨s1, Book1, hframe, fun h => absurd h (by simp), fun _ => ⟨hgt', ?_⟩⟩
    show s4 = s
    rw [h4, e]
    rfl
  · rename_i hle
    have hle' : owedSum s1 ≤ r.val - 1 := by
      have : ¬ i9.val < i8.val := fun h => hle (by scalar_tac)
      omega
    simp only [WP.spec_ok]
    refine ⟨s1, Book1, hframe, fun _ => ⟨hle', rfl, ?_⟩, fun h => absurd h (by simp)⟩
    intro t htc ht
    unfold u2rs.search.Search.step_prime_out
    have h1 : t.c.prime = true := by rw [htc, hp]
    have h2 : t.c.stair = false := by rw [htc, hst]
    simp [h1, h2]
    exact undo t ht

/-- with `-prime` off both functions do nothing -/
theorem prime_off (s : Srch) (hp : s.c.prime = false) (side d : Std.I32) (au : Std.Usize) (from_ r : Std.I32) :
    u2rs.search.Search.step_prime_in s side d au from_ r ⦃ res => res.1.ok = true ∧ res.2 = s ∧
      ∀ t : Srch, t.c = s.c → u2rs.search.Search.step_prime_out t side au res.1 = ok t ⦄ := by
  unfold u2rs.search.Search.step_prime_in
  simp only [hp, Bool.false_eq_true, ↓reduceIte, WP.spec_ok, true_and]
  intro t ht
  unfold u2rs.search.Search.step_prime_out
  simp [ht, hp]

/-! ## Soundness -/

/-- the forced levels `nlo`, `nhi` (from the face test; 1000 / -1000 without it) are reached by w -/
structure Reach (s : Srch) (w : List Nat) : Prop where
  lo : ∀ a, a < 3 → (s.nlo.val[a]!).val < 1000 → ∃ t, t < w.length ∧ crd a (vtx w t) ≤ (s.nlo.val[a]!).val
  hi : ∀ a, a < 3 → -1000 < (s.nhi.val[a]!).val → ∃ t, t < w.length ∧ (s.nhi.val[a]!).val ≤ crd a (vtx w t)

/-- the levels that `owed` uses are reached by w when the chain is a chain of vertices of w -/
theorem reached {s : Srch} {L : Nat → List Int} {n : Nat} (hB : BookC s L n) {w : List Nat} (hR : Reach s w)
    {a : Nat} (ha : a < 3) (hv : ∀ x ∈ L a, ∃ t, t < w.length ∧ crd a (vtx w t) = x) :
    (∃ t, t < w.length ∧ crd a (vtx w t) ≤ mnF s a) ∧ (∃ t, t < w.length ∧ mxF s a ≤ crd a (vtx w t)) := by
  have hne := hB.ne ha
  have h1 := lmin_mem _ hne
  have h2 := lmax_mem _ hne
  have r1 := (hB.rng a ha _ h1).2
  have r2 := (hB.rng a ha _ h2).1
  constructor
  · unfold mnF
    rw [hB.mn a ha]
    by_cases h : lmin (L a) ≤ (s.nlo.val[a]!).val
    · obtain ⟨t, ht, e⟩ := hv _ h1
      exact ⟨t, ht, by omega⟩
    · obtain ⟨t, ht, e⟩ := hR.lo a ha (by omega)
      exact ⟨t, ht, by omega⟩
  · unfold mxF
    rw [hB.mx a ha]
    by_cases h : (s.nhi.val[a]!).val ≤ lmax (L a)
    · obtain ⟨t, ht, e⟩ := hv _ h2
      exact ⟨t, ht, by omega⟩
    · obtain ⟨t, ht, e⟩ := hR.hi a ha (by omega)
      exact ⟨t, ht, by omega⟩

/-- the maths used by the plane rules: `PlaneOK`, `OuterRules` for `-stair`, four crossings of z = 1/2 when
the tau ray is met (`zr4`), the forced levels, and the bad flags -/
structure Rep (s : Srch) (w : List Nat) : Prop where
  poly : IsPolygon w
  plane : PlaneOK w
  outer : s.c.stair = true → OuterRulesP w
  tau : s.zr4.val ≠ 0 → 4 ≤ crossCount w 2 0
  reach : Reach s w
  bad : s.c.stair = true → ∀ a, a < 3 → ∀ c, -32 ≤ c → c ≤ 31 → badF s a c = true → BadLevel w a c

theorem reqB_congr (stair : Bool) (zr4 : Int) (a : Nat) (bad bad' : Int → Bool) (mn mx p : Int)
    (h1 : bad mn = bad' mn) (h2 : bad mx = bad' mx) :
    reqB stair zr4 a bad mn mx p = reqB stair zr4 a bad' mn mx p := by
  unfold reqB; rw [h1, h2]

theorem owed_req {s : Srch} {L : Nat → List Int} {n : Nat} (hB : BookC s L n) {w : List Nat} (hR : Rep s w)
    {a : Nat} (ha : a < 3) (hv : ∀ x ∈ L a, ∃ t, t < w.length ∧ crd a (vtx w t) = x) (p : Int)
    (h1 : mnF s a ≤ p) (h2 : p < mxF s a) :
    reqB s.c.stair s.zr4.val a (badF s a) (mnF s a) (mxF s a) p ≤ (crossCount w a p : Int) := by
  obtain ⟨m1, m2⟩ := reached hB hR.reach ha hv
  have hr := hB.rngO ha
  have r1 := hr.lo
  have r2 := hr.hi
  rw [reqB_congr _ _ _ (badF s a) (fun c => decide (-32 ≤ c ∧ c ≤ 31) && badF s a c)]
  · refine req_le hR.poly hR.plane ha s.c.stair hR.outer s.zr4.val (fun _ h => hR.tau h) _ _ _
      (fun h c hc => ?_) m1 m2 p h1 h2
    rw [Bool.and_eq_true, decide_eq_true_eq] at hc
    exact hR.bad h a ha c hc.1.1 hc.1.2 hc.2
  · rw [decide_eq_true (show -32 ≤ mnF s a ∧ mnF s a ≤ 31 by omega), Bool.true_and]
  · rw [decide_eq_true (show -32 ≤ mxF s a ∧ mxF s a ≤ 31 by omega), Bool.true_and]

/-- the owed crossings of a node (H, T) of w fit in the gap -/
theorem owedSum_le {s : Srch} {n : Nat} {w : List Nat} (hR : Rep s w) {H T : Nat} (hH : H + T < w.length)
    (hn : n = H + T) (hB : BookC s (fun a => chainOf w a H T) n) :
    owedSum s ≤ (w.length : Int) - n := by
  have one : ∀ a, a < 3 → owedS s a ≤ (countAxis a (gapL w H T) : Int) := by
    intro a ha
    have hrng := hB.rngO ha
    have h1 := hrng.lo
    have h2 := hrng.hi
    refine owedP_le hR.poly ha hH _ _ _ _ _ _ ?_ ?_
    · intro p hp1 hp2
      exact hB.cr a ha p (by omega) (by omega)
    · intro p hp1 hp2
      exact owed_req hB hR ha (fun x hx => chainOf_vertex (by omega) hx) p hp1 hp2
  have h0 := one 0 (by omega)
  have h1 := one 1 (by omega)
  have h2 := one 2 (by omega)
  have hsum := countAxis_sum (gapL w H T) (fun d hd => hR.poly.2.1 d (by
    unfold gapL at hd; exact List.mem_of_mem_drop (List.mem_of_mem_take hd)))
  rw [length_gapL w (by omega)] at hsum
  unfold owedSum
  omega

theorem Reach_frame {s t : Srch} {w : List Nat} (h : Reach s w) (h1 : t.nlo = s.nlo) (h2 : t.nhi = s.nhi) :
    Reach t w := ⟨by rw [h1]; exact h.lo, by rw [h2]; exact h.hi⟩

/-- **Soundness of `step_prime_in` (stair off).**  For a representative w of length N that extends the node
after the step (H + T = n + 1 < N letters), the step is not cut. -/
theorem prime_sound (s : Srch) (n : Nat) (hB : Book s (chainS s) n) (hn : n < 56)
    (hp : s.c.prime = true) (hst : s.c.stair = false)
    (side : Std.I32) (d : Std.I32) (au : Std.Usize) (from_ nx : Std.I32) (r : Std.I32)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hf : Mid from_) (hfrom : ∀ a, a < 3 → axC a from_.val.toNat = endL side.val (chainS s a))
    (hnx : nx.val = from_.val + Geometry.delta d.val.toNat)
    (hnxB : ∀ a, a < 3 → -30 ≤ axC a nx.val.toNat ∧ axC a nx.val.toNat ≤ 30)
    (hr : -1000 ≤ r.val ∧ r.val ≤ 1000)
    (w : List Nat) (hw : IsPolygon w) (hpl : PlaneOK w) (htau : s.zr4.val ≠ 0 → 4 ≤ crossCount w 2 0)
    (hreach : Reach s w) (hN : (w.length : Int) = n + r.val)
    (H T : Nat) (hH : H + T < w.length) (hHT : H + T = n + 1)
    (hext : ∀ a, a < 3 → extL side.val (axC a nx.val.toNat) (chainS s a) = chainOf w a H T) :
    u2rs.search.Search.step_prime_in s side d au from_ r ⦃ res => res.1.ok = true ⦄ := by
  refine WP.spec_mono (prime_in_spec s n hB hn hp hst side d au from_ nx r hd hau hf hfrom hnx hnxB hr)
    (fun res h => ?_)
  obtain ⟨s1, h⟩ := h
  obtain ⟨crs, cmn, cmx, cdef, e⟩ := h.frame
  have hR : Rep s1 w := by
    have hc : s1.c.stair = false := by rw [e]; exact hst
    exact ⟨hw, hpl, fun h => by rw [hc] at h; exact absurd h (by simp), by rw [e]; exact htau,
      Reach_frame hreach (by rw [e]) (by rw [e]), fun h => by rw [hc] at h; exact absurd h (by simp)⟩
  have B1 : BookC s1 (fun a => chainOf w a H T) (n + 1) := by
    have b := h.book.toBookC
    refine ⟨b.n_le, ?_, ?_, ?_, ?_, ?_, b.nlo, b.nhi⟩
    · intro a ha; show (chainOf w a H T).length = _; rw [← hext a ha]; exact b.len a ha
    · intro a ha; show ∀ x ∈ chainOf w a H T, _; rw [← hext a ha]; exact b.rng a ha
    · intro a ha p h1 h2; show _ = (crossL (chainOf w a H T) p : Int); rw [← hext a ha]; exact b.cr a ha p h1 h2
    · intro a ha; show _ = lmin (chainOf w a H T); rw [← hext a ha]; exact b.mn a ha
    · intro a ha; show _ = lmax (chainOf w a H T); rw [← hext a ha]; exact b.mx a ha
  have hs := owedSum_le hR hH hHT.symm B1
  cases hok : res.1.ok with
  | true => rfl
  | false =>
    have := (h.cut hok).1
    omega

/-! ## The closing letter -/

/-- the chain of a node with one letter missing, closed by the start of the chain, crosses every mid-plane as
often as w -/
theorem crossL_closed {w : List Nat} (hw : IsPolygon w) {a H T : Nat} (hH : H + T + 1 = w.length) (p : Int) :
    crossL (chainOf w a H T ++ [Gw w a (w.length - T)]) p = crossCount w a p := by
  have e : chainOf w a H T ++ [Gw w a (w.length - T)] =
      (List.range (w.length + 1)).map fun m => Gw w a (w.length - T + m) := by
    unfold chainOf
    rw [show H + T + 1 = w.length by omega, List.range_succ, List.map_append, List.map_singleton, Gw_per]
  rw [e, crossL_range, crS_shift Gw_per, crossCount_eq hw]

/-- **Soundness of the cut of `closing`.**  When the chain closes up to w, nothing is owed: the book of the
chain closed by its start has `cdef` zero. -/
theorem closing_sound {s : Srch} {n : Nat} {w : List Nat} (hR : Rep s w) {H T : Nat} (hH : H + T + 1 = w.length)
    (hB : Book s (fun a => chainOf w a H T ++ [Gw w a (w.length - T)]) n) :
    (s.cdef.val[0]!).val + (s.cdef.val[1]!).val + (s.cdef.val[2]!).val = 0 := by
  have one : ∀ a, a < 3 → owedS s a = 0 := by
    intro a ha
    have hrng := hB.toBookC.rngO ha
    have h1 := hrng.lo
    have h2 := hrng.hi
    have hn0 : 0 < w.length := by omega
    have hv : ∀ x ∈ chainOf w a H T ++ [Gw w a (w.length - T)], ∃ t, t < w.length ∧ crd a (vtx w t) = x := by
      intro x hx
      rcases List.mem_append.1 hx with h | h
      · exact chainOf_vertex hn0 h
      · rw [List.mem_singleton] at h
        exact ⟨_, Nat.mod_lt _ hn0, h.symm⟩
    have hb := (owedS_bounds hB.toBookC ha).1
    have : owedS s a ≤ 0 := by
      refine sumI_le (g := fun _ => (0 : Int)) _ (fun i hi => ?_) |>.trans (by rw [sumI_zero])
      have hi' : (i : Int) < mxF s a - mnF s a := Int.lt_toNat.1 hi
      have hr := owed_req hB.toBookC hR ha hv (mnF s a + i) (by omega) (by omega)
      have hc := hB.cr a ha (mnF s a + i) (by omega) (by omega)
      simp only [crossL_closed hR.poly hH] at hc
      have hev : crossCount w a (mnF s a + i) % 2 = 0 := by
        rw [crossCount_eq hR.poly]; exact total_even (Gw_step hR.poly ha) Gw_per _
      have := reqB_cases s.c.stair s.zr4.val a (badF s a) (mnF s a) (mxF s a) (mnF s a + i)
      unfold owe
      split <;> omega
    omega
  rw [hB.sum]
  unfold owedSum
  rw [one 0 (by omega), one 1 (by omega), one 2 (by omega)]
  rfl

/-! ## The chain of a state that represents a node of w -/

theorem axC_pk {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {a m : Nat} (ha : a < 3)
    (hm : m ≤ w.length) : axC a (Pv w m) = crd a (vtx w m) := by
  have h := vtx_inB hS hN hm
  unfold Pv
  have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
  rcases ha' with rfl | rfl | rfl <;> simp [axC, crd, cx_pk h, cy_pk h, cz_pk h]

theorem chain_of_rel {s : Srch} {occ occ' : Array Bool} {st : St} {N : Nat} {w : List Nat}
    (hRel : Rel s occ st N) (hG : Good w occ' st) (hS : Survive w) (hN : w.length ≤ maxN%) {a : Nat} (ha : a < 3) :
    chainS s a = chainOf w a st.H st.T := by
  have hH : s.nh.val.toNat = st.H := by have := hRel.hH; omega
  have hT : s.nt.val.toNat = st.T := by have := hRel.hT; omega
  have hHT := hRel.hHT
  have hgap := hG.gap
  unfold chainS chainOf
  rw [hH, hT]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  have hn : 0 < w.length := by omega
  unfold Gw
  by_cases h : i ≤ st.T
  · have e1 := hRel.tp (st.T - i) (by omega)
    rw [show 60 - st.T + i = 60 - (st.T - i) by omega]
    have e2 : st.tp[st.T - (st.T - i)]! = Pv w (w.length - st.T + i) := by
      rw [show st.T - (st.T - i) = i by omega, hG.tp]
      unfold tpW
      rw [List.getElem!_eq_getElem?_getD, gm, if_pos (by omega)]
      rfl
    rw [e2] at e1
    rw [e1, Int.toNat_natCast, axC_pk hS hN ha (by omega)]
    by_cases hi0 : i = st.T
    · subst hi0
      rw [show w.length - st.T + st.T = w.length by omega, Nat.mod_self, vtx_zero, hS.1.2.2.1]
    · rw [Nat.mod_eq_of_lt (by omega)]
  · have e1 := hRel.hp (i - st.T) (by omega)
    rw [show 60 - st.T + i = 60 + (i - st.T) by omega]
    have e2 : st.hp[st.H - (i - st.T)]! = Pv w (i - st.T) := by
      rw [hG.hp]
      unfold hpW
      rw [List.getElem!_eq_getElem?_getD, gmr, if_pos (by omega)]
      simp only [Option.getD_some]
      congr 1
      omega
    rw [e2] at e1
    rw [e1, Int.toNat_natCast, axC_pk hS hN ha (by omega)]
    rw [show w.length - st.T + i = (i - st.T) + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)]

/-! ## The root -/

/-- the reset state: nothing placed but the origin -/
theorem book_root (s : Srch) (hpb : (s.pb.val[60]!).val = 14368) (hH : s.nh.val = 0) (hT : s.nt.val = 0)
    (hcrs : ∀ a, a < 3 → ∀ i, i < 64 → ((s.crs.val[a]!).val[i]!).val = 0)
    (hmn : ∀ a, a < 3 → (s.cmn.val[a]!).val = 0) (hmx : ∀ a, a < 3 → (s.cmx.val[a]!).val = 0)
    (hdef : ∀ a, a < 3 → (s.cdef.val[a]!).val = 0)
    (hnlo : ∀ a, a < 3 → (s.nlo.val[a]!).val = 1000) (hnhi : ∀ a, a < 3 → (s.nhi.val[a]!).val = -1000) :
    Book s (chainS s) 0 := by
  have hch : ∀ a, a < 3 → chainS s a = [0] := by
    intro a ha
    unfold chainS
    rw [hH, hT]
    have e : ((s.pb.val[60]!).val).toNat = 14368 := by rw [hpb]; rfl
    have e2 : axC a 14368 = 0 := by
      have ha' : a = 0 ∨ a = 1 ∨ a = 2 := by omega
      rcases ha' with rfl | rfl | rfl <;> decide
    have e3 : (s.pb.val[60]).val.toNat = 14368 := by
      rw [← gb _ _ (by simp : 60 < s.pb.val.length)]; exact e
    simp [e3, e2]
  have hmnF : ∀ a, a < 3 → mnF s a = 0 ∧ mxF s a = 0 := by
    intro a ha
    unfold mnF mxF
    rw [hmn a ha, hmx a ha, hnlo a ha, hnhi a ha]
    exact ⟨rfl, rfl⟩
  refine ⟨⟨by omega, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro a ha; rw [hch a ha]; rfl
  · intro a ha x hx; rw [hch a ha, List.mem_singleton] at hx; omega
  · intro a ha p h1 h2; rw [hch a ha]; unfold crF; rw [hcrs a ha _ (by omega)]; rfl
  · intro a ha; rw [hch a ha, hmn a ha]; rfl
  · intro a ha; rw [hch a ha, hmx a ha]; rfl
  · intro a ha; rw [hnlo a ha]; omega
  · intro a ha; rw [hnhi a ha]; omega
  · intro a ha
    rw [hdef a ha]
    unfold owedS owedP
    rw [(hmnF a ha).1, (hmnF a ha).2]
    rfl

end U2rs.Plane
