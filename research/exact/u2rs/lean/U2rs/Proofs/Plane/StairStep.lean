import U2rs.Proofs.Plane.Stair
/-! # `stair_undo`, the truth of the runs and bad flags, and `step_prime_in` with `-stair` -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## `stair_undo` -/

/-- the value of `badl[b][lev[b]]` goes down by one -/
theorem stair_undo_spec (s t : Srch) (sd a : Std.Usize) (hsd : sd.val < 2) (ha : a.val < 3)
    (sv : u2rs.search.StairSave) (cdf0 : Std.Array Std.I32 3#usize)
    (hrm : ∀ j, j < 3 → sv.rm.val[j]! = (s.runm.val[sd.val]!).val[j]!)
    (hcd : ∀ j, j < 3 → j ≠ a.val → sv.cd.val[j]! = cdf0.val[j]!)
    (hca : t.cdef.val[a.val]! = cdf0.val[a.val]!)
    (hlev : ∀ j, j < 3 → -1 ≤ (sv.lev.val[j]!).val ∧ (sv.lev.val[j]!).val < 64)
    (hbad : ∀ j, j < 3 → ∀ i, i < 64 → ((t.badl.val[j]!).val[i]!).val =
      badN s j i + (if (i : Int) = (sv.lev.val[j]!).val then 1 else 0))
    (hrun : ∀ sd', sd' < 2 → sd' ≠ sd.val → t.runm.val[sd']! = s.runm.val[sd']!) :
    u2rs.search.Search.stair_undo t sd a sv
      ⦃ r => r = { t with cdef := cdf0, badl := s.badl, runm := s.runm } ⦄ := by
  unfold u2rs.search.Search.stair_undo u2rs.search.Search.stair_undo_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∃ cdf bdl rn, p.1 = { t with cdef := cdf, badl := bdl, runm := rn } ∧
      (∀ j, j < 3 → cdf.val[j]! = if j < p.2.val then cdf0.val[j]! else t.cdef.val[j]!) ∧
      (∀ j, j < 3 → bdl.val[j]! = if j < p.2.val then s.badl.val[j]! else t.badl.val[j]!) ∧
      (∀ j, j < 3 → (rn.val[sd.val]!).val[j]! =
        if j < p.2.val then (s.runm.val[sd.val]!).val[j]! else (t.runm.val[sd.val]!).val[j]!) ∧
      (∀ sd', sd' < 2 → sd' ≠ sd.val → rn.val[sd']! = s.runm.val[sd']!))
  · rintro ⟨u, b⟩ ⟨h1, cdf, bdl, rn, hu, h2, h3, h4, h5⟩
    dsimp only at h1 hu h2 h3 h4 h5 ⊢
    unfold u2rs.search.Search.stair_undo_loop.body
    by_cases hlt : b < 3#usize
    swap
    · rw [if_neg hlt]
      have hb : b.val = 3 := by
        have : ¬ b.val < 3 := fun h => hlt (by scalar_tac)
        omega
      simp only [WP.spec_ok]
      rw [hu]
      have e1 : cdf = cdf0 := arr_ext_bang fun j hj => by
        have hj3 : j < 3 := by simpa using hj
        rw [h2 j hj3, if_pos (by omega)]
      have e2 : bdl = s.badl := arr_ext_bang fun j hj => by
        have hj3 : j < 3 := by simpa using hj
        rw [h3 j hj3, if_pos (by omega)]
      have e3 : rn = s.runm := arr_ext_bang fun sd' hs => by
        have hs2 : sd' < 2 := by simpa using hs
        by_cases h : sd' = sd.val
        · rw [h]
          exact arr_ext_bang fun j hj => by
            have hj3 : j < 3 := by simpa using hj
            rw [h4 j hj3, if_pos (by omega)]
        · exact h5 sd' hs2 h
      rw [e1, e2, e3]
    rw [if_pos hlt]
    have hb : b.val < 3 := by scalar_tac
    have hrml : b.val < sv.rm.val.length := by simp; omega
    step as ⟨i, hi⟩
    have hiv : i = (s.runm.val[sd.val]!).val[b.val]! := by rw [← hrm b.val hb, gb _ _ hrml]; exact hi
    have hur : u.runm = rn := by rw [hu]
    have hub : u.badl = bdl := by rw [hu]
    have huc : u.cdef = cdf := by rw [hu]
    have hsdl : sd.val < rn.val.length := by simp; omega
    have hbl : b.val < (rn.val[sd.val]!).val.length := by simp; omega
    rw [hur]
    simp only [index_mut_eq rn sd hsdl, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨a2, ha2⟩
    have hlevl : b.val < sv.lev.val.length := by simp; omega
    step as ⟨i1, hi1⟩
    have hi1v : i1 = sv.lev.val[b.val]! := by rw [gb _ _ hlevl]; exact hi1
    have hlb := hlev b.val hb
    rw [← hi1v] at hlb
    -- the new badl
    refine WP.spec_bind (Pₘ := fun x : Std.Array (Std.Array Std.U8 64#usize) 3#usize =>
      ∀ j, j < 3 → x.val[j]! = if j = b.val then s.badl.val[j]! else bdl.val[j]!) ?_ (fun a3 ha3 => ?_)
    · have hbdl : b.val < bdl.val.length := by simp; omega
      have hbt : bdl.val[b.val]! = t.badl.val[b.val]! := by rw [h3 b.val hb, if_neg (by omega)]
      split
      · have hpos : 0 ≤ i1.val := by scalar_tac
        have hbad' := hbad b.val hb
        rw [← hbt, ← hi1v] at hbad'
        refine WP.spec_bind (Pₘ := fun x : Std.Usize => (x.val : Int) = i1.val) ?_ (fun i2 hi2 => ?_)
        · step as ⟨x, hx⟩; omega
        rw [hub]
        step as ⟨a4, ha4⟩
        have ha4' : a4 = bdl.val[b.val]! := by rw [gb _ _ hbdl]; exact ha4
        have h64 : i2.val < a4.val.length := by simp; omega
        step as ⟨i3, hi3⟩
        have hi3v : i3.val = badN s b.val i2.val + 1 := by
          have := hbad' i2.val (by omega)
          rw [if_pos hi2, ← ha4', gb _ _ h64, ← hi3] at this
          exact this
        step as ⟨i4, hi4⟩
        simp only [index_mut_eq bdl b hbdl, bind_tc_ok, Std.uncurry_apply_pair]
        have h64' : i2.val < (bdl.val[b.val]!).val.length := by simp; omega
        step as ⟨a6, ha6⟩
        intro j hj
        rw [arr_get_set _ _ _ _ hbdl]
        by_cases hjb : j = b.val
        swap
        · rw [if_neg hjb, if_neg hjb]
        rw [if_pos hjb, if_pos hjb, hjb]
        apply arr_ext_bang
        intro k hk
        have hk64 : k < 64 := by simpa using hk
        rw [ha6, arr_get_set _ _ _ _ h64']
        have hbk := hbad' k hk64
        by_cases hki : k = i2.val
        · rw [if_pos hki]
          apply UScalar.eq_of_val_eq
          unfold badN at hi3v
          rw [hki]; omega
        · rw [if_neg hki]
          rw [if_neg (by omega), Nat.add_zero] at hbk
          exact UScalar.eq_of_val_eq hbk
      · have hneg : i1.val = -1 := by
          have : ¬ 0 ≤ i1.val := fun h => ‹¬ i1 ≥ 0#i32› (by scalar_tac)
          omega
        simp only [WP.spec_ok, hub]
        intro j hj
        by_cases hjb : j = b.val
        swap
        · rw [if_neg hjb]
        rw [if_pos hjb, hjb]
        apply arr_ext_bang
        intro k hk
        have hk64 : k < 64 := by simpa using hk
        have hbk := hbad b.val hb k hk64
        rw [← hbt, ← hi1v, if_neg (by omega), Nat.add_zero] at hbk
        exact UScalar.eq_of_val_eq hbk
    -- the new cdef
    refine WP.spec_bind (Pₘ := fun x : Std.Array Std.I32 3#usize =>
      ∀ j, j < 3 → x.val[j]! = if j = b.val then cdf0.val[j]! else cdf.val[j]!) ?_ (fun a4 ha4 => ?_)
    · have hcdfl : b.val < cdf.val.length := by simp; omega
      split
      · rename_i hne
        have hba : b.val ≠ a.val := fun h => by
          have : b = a := UScalar.eq_of_val_eq h
          simp [this] at hne
        have hcdl : b.val < sv.cd.val.length := by simp; omega
        step as ⟨i2, hi2⟩
        have hi2v : i2 = cdf0.val[b.val]! := by rw [← hcd b.val hb hba, gb _ _ hcdl]; exact hi2
        rw [huc]
        step as ⟨x, hx⟩
        rename_i j hj
        rw [hx, arr_get_set _ _ _ _ hcdfl]
        by_cases hjb : j = b.val
        · rw [if_pos hjb, if_pos hjb, hi2v, hjb]
        · rw [if_neg hjb, if_neg hjb]
      · rename_i hne
        have hba : b = a := UScalar.eq_of_val_eq (by simpa using hne)
        simp only [WP.spec_ok, huc]
        intro j hj
        by_cases hjb : j = b.val
        swap
        · rw [if_neg hjb]
        rw [if_pos hjb, h2 j hj, if_neg (by omega), hjb, hba]
        exact hca
    step as ⟨b1, hb1⟩
    have e : b1.val = b.val + 1 := by omega
    refine ⟨by omega, ⟨a4, a3, rn.set sd ((rn.val[sd.val]!).set b i), ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
    · rw [hu, ha2]
    · intro j hj
      rw [ha4 j hj, e]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_pos (by omega)]
      · rw [if_neg hjb, h2 j hj]
        simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
    · intro j hj
      rw [ha3 j hj, e]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_pos (by omega)]
      · rw [if_neg hjb, h3 j hj]
        simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
    · intro j hj
      rw [arr_get_set _ _ _ _ hsdl, if_pos rfl, arr_get_set _ _ _ _ hbl, e]
      by_cases hjb : j = b.val
      · rw [if_pos hjb, if_pos (by omega), hiv, hjb]
      · rw [if_neg hjb, h4 j hj]
        simp only [show (j < b.val + 1) = (j < b.val) from propext (by omega)]
    · intro sd' hs hne
      rw [arr_get_set _ _ _ _ hsdl, if_neg hne]
      exact h5 sd' hs hne
  · refine ⟨by simp, t.cdef, t.badl, t.runm, rfl, ?_, ?_, ?_, hrun⟩
    · intro j hj; rw [if_neg (by simp)]
    · intro j hj; rw [if_neg (by simp)]
    · intro j hj; rw [if_neg (by simp)]

/-! ## `step_prime_in` with `-stair` -/

/-- the plane, run and bad fields of t are those of s -/
structure SameStair (s t : Srch) : Prop extends SamePlane s t where
  badl : t.badl = s.badl
  runm : t.runm = s.runm

/-- what undoes `step_prime_in` with `-stair` -/
def RestoresS (s s1 : Srch) (side : Std.I32) (au : Std.Usize) (pv : u2rs.search.PrimeSave) : Prop :=
  ∀ t : Srch, t.c = s.c → SameStair s1 t →
    u2rs.search.Search.step_prime_out t side au pv ⦃ r => r = { t with
      crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef, badl := s.badl, runm := s.runm } ⦄

structure PrimeInS (s : Srch) (L' : Nat → List Int) (n : Nat) (side : Std.I32) (au : Std.Usize) (d r : Std.I32)
    (cc : Nat → Int) (s1 : Srch) (res : u2rs.search.PrimeSave × Srch) : Prop where
  book : Book s1 L' (n + 1)
  stair : StairB s1 (n + 1)
  desc : StairDesc s s1 side.val.toNat au.val d.val.toNat cc
  frame : ∃ crs cmn cmx cdef badl runm,
    s1 = { s with crs := crs, cmn := cmn, cmx := cmx, cdef := cdef, badl := badl, runm := runm }
  keep : res.1.ok = true → owedSum s1 ≤ r.val - 1 ∧ res.2 = s1 ∧ RestoresS s s1 side au res.1
  cut : res.1.ok = false → r.val - 1 < owedSum s1 ∧ res.2 = s

theorem prime_in_stair_spec (s : Srch) (n : Nat) (hB : Book s (chainS s) n) (hS : StairB s n) (hn : n < 56)
    (hp : s.c.prime = true) (hst : s.c.stair = true)
    (side : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (d : Std.I32) (au : Std.Usize)
    (from_ nx : Std.I32) (r : Std.I32)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hf : Mid from_) (hfrom : ∀ a, a < 3 → axC a from_.val.toNat = endL side.val (chainS s a))
    (hnx : nx.val = from_.val + Geometry.delta d.val.toNat)
    (hnxB : ∀ a, a < 3 → -30 ≤ axC a nx.val.toNat ∧ axC a nx.val.toNat ≤ 30)
    (hr : -1000 ≤ r.val ∧ r.val ≤ 1000) :
    u2rs.search.Search.step_prime_in s side d au from_ r ⦃ res =>
      ∃ s1, PrimeInS s (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) n side au d r
        (fun a => axC a from_.val.toNat) s1 res ⦄ := by
  have hau3 : au.val < 3 := by omega
  have haxis := fun a (ha : a < 3) => axC_step from_ nx d hf hd hnx a ha
  have hc2 := hnxB au.val hau3
  have hc2d : axC au.val nx.val.toNat = endL side.val (chainS s au.val) + if d.val % 2 = 1 then -1 else 1 := by
    rw [haxis _ hau3, if_pos hau, hfrom _ hau3]
  have hfB : ∀ j, j < 3 → -30 ≤ axC j from_.val.toNat ∧ axC j from_.val.toNat ≤ 30 := by
    intro j hj
    have := hf.2.2 j hj
    omega
  unfold u2rs.search.Search.step_prime_in
  simp only [hp, ↓reduceIte]
  refine WP.spec_bind (plane_step_spec s (chainS s) n hB.toBookC hn side.val au hau3 d from_ hd
    ⟨by have := hf.1; omega, hf.2.1⟩ (hfrom _ hau3) _ hc2 hc2d) (fun p hpp => ?_)
  obtain ⟨⟨smn, smx, sdef, pl⟩, s0⟩ := p
  obtain ⟨v, lo, hi, de, e, hv, hlo, hhi, hde⟩ := hpp.st
  have esmn := hpp.smn
  have esmx := hpp.smx
  have esdef := hpp.sdef
  have eplv := hpp.pl
  simp only at e hv hlo hhi hde esmn esmx esdef eplv
  have B0 := book_step hB hn side.val au hau3 _ hc2 (by rw [hc2d]; split <;> omega) _ hpp
  have hcfg : s0.c = s.c := by rw [e]; rfl
  have hst0 : s0.c.stair = true := by rw [hcfg, hst]
  have hS0 : StairB s0 n := by
    refine ⟨?_, ?_⟩
    · rw [e]; exact hS.run
    · rw [e]; exact hS.bad
  have Book0 : Book s0 (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) (n + 1) := by
    have key : ∀ b, b < 3 → extL side.val (axC b nx.val.toNat) (chainS s b) =
        stepL side.val au.val (axC au.val nx.val.toNat) (chainS s) b := by
      intro b hb
      unfold stepL
      by_cases hbu : b = au.val
      · rw [if_pos hbu, hbu]
      · rw [if_neg hbu, haxis b hb, if_neg (by omega), Int.add_zero, hfrom b hb]
    refine ⟨⟨B0.n_le, ?_, ?_, ?_, ?_, ?_, B0.nlo, B0.nhi⟩, B0.cdef⟩
    · intro b hb; rw [key b hb]; exact B0.len b hb
    · intro b hb; rw [key b hb]; exact B0.rng b hb
    · intro b hb; rw [key b hb]; exact B0.cr b hb
    · intro b hb; rw [key b hb]; exact B0.mn b hb
    · intro b hb; rw [key b hb]; exact B0.mx b hb
  have hplv : pl.val < 64 := by
    have := (hB.rng au.val hau3 _ (endL_mem side.val (hB.toBookC.ne hau3)))
    omega
  have hcr0 : -1000 ≤ ((s.crs.val[au.val]!).val[pl.val]!).val := by
    have := (hB.toBookC.crB hau3 ((pl.val : Int) - 32)).1
    unfold crF at this
    rw [show ((pl.val : Int) - 32 + 32).toNat = pl.val by omega] at this
    omega
  simp only [Std.uncurry_apply_pair, hst0, ↓reduceIte]
  have hsd : side.val.toNat < 2 := by omega
  obtain ⟨i4, hi4e, hi4⟩ : ∃ i4 : Std.Usize, IScalar.hcast .Usize side = i4 ∧ i4.val = side.val.toNat := by
    have : lift (IScalar.hcast .Usize side) ⦃ y => y.val = side.val.toNat ⦄ :=
      WP.spec_mono (hcast_usize side (by omega)) (fun y hy => by omega)
    exact ⟨_, rfl, by simpa [lift] using this⟩
  refine WP.spec_bind (Pₘ := fun q : Srch × u2rs.search.StairSave =>
      StairPost s0 i4 au d (fun a => axC a from_.val.toNat) (q.2, q.1)) ?_ (fun q hq => ?_)
  · rw [hi4e]
    refine WP.spec_bind (Pₘ := fun x : Std.Usize => x = i4) (by simp [lift]) (fun x hx => ?_)
    rw [hx]
    refine WP.spec_bind (stair_step_spec s0 _ (n + 1) n Book0.toBookC hS0 (by omega) i4 au (by omega) hau3 d from_ hd
      ⟨by have := hf.1; omega, hf.2.1⟩ (fun a => axC a from_.val.toNat) (fun _ _ => rfl) hfB) (fun q hq => ?_)
    obtain ⟨ss, s1⟩ := q
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact hq
  ·
    obtain ⟨s1, ss⟩ := q
    obtain ⟨cdf, bdl, rn, e1⟩ := hq.frame
    have qrm := hq.rm
    have qcd := hq.cd
    have qlev := hq.lev
    have qd := hq.desc
    have qrr := hq.run_rng
    have qcv := hq.cdefv
    simp only at e1 qrm qcd qlev qd qrr qcv
    rw [hi4] at qrm qlev qd qcv
    simp only [Std.uncurry_apply_pair, bind_tc_ok]
    have hcrs1 : s1.crs = s0.crs := by rw [e1]
    have hcmn1 : s1.cmn = s0.cmn := by rw [e1]
    have hcmx1 : s1.cmx = s0.cmx := by rw [e1]
    have hc1 : s1.c = s0.c := by rw [e1]
    have hst1 : s1.c.stair = true := by rw [hc1, hst0]
    -- the runs and bad flags of s0 are those of s
    have erun : s0.runm = s.runm := by rw [e]; rfl
    have ebad : s0.badl = s.badl := by rw [e]; rfl
    have hdesc : StairDesc s s1 side.val.toNat au.val d.val.toNat (fun a => axC a from_.val.toNat) := by
      have t0 : ∀ j, trig s0 side.val.toNat au.val d.val.toNat j = trig s side.val.toNat au.val d.val.toNat j := by
        intro j; unfold trig runN; rw [erun]
      refine ⟨?_, ?_⟩
      · intro sd' h1 j hj
        rw [qd.run sd' h1 j hj]; unfold runN; rw [erun]
      · intro j hj i hi
        rw [qd.bad j hj i hi, t0]; unfold badN; rw [ebad]
    have B1 : BookC s1 (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) (n + 1) := by
      refine ⟨Book0.n_le, Book0.len, Book0.rng, ?_, ?_, ?_, ?_, ?_⟩
      · rw [e1]; exact Book0.cr
      · rw [e1]; exact Book0.mn
      · rw [e1]; exact Book0.mx
      · rw [e1]; exact Book0.nlo
      · rw [e1]; exact Book0.nhi
    have Book1 : Book s1 (fun a => extL side.val (axC a nx.val.toNat) (chainS s a)) (n + 1) := by
      refine ⟨B1, fun j hj => ?_⟩
      rw [qcv j hj]
      split
      · rfl
      · rename_i ht
        rw [Book0.cdef j hj]
        have eb : badF s1 j = badF s0 j := by
          funext p
          unfold badF
          have : s1.badl.val[j]! = s0.badl.val[j]! := by
            apply arr_ext_bang
            intro i hi
            have hi64 : i < 64 := by simpa using hi
            apply UScalar.eq_of_val_eq
            have := qd.bad j hj i hi64
            rw [if_neg (fun h => ht h.1), Nat.add_zero] at this
            exact this
          rw [this]
        unfold owedS
        rw [eb, e1]
        rfl
    have hS1 : StairB s1 (n + 1) := by
      refine ⟨qrr, fun j hj i hi => ?_⟩
      rw [hdesc.bad j hj i hi]
      have := hS.bad j hj i hi
      split <;> omega
    have hframe : ∃ crs cmn cmx cdef badl runm,
        s1 = { s with crs := crs, cmn := cmn, cmx := cmx, cdef := cdef, badl := badl, runm := runm } :=
      ⟨_, _, _, _, _, _, by rw [e1, e]; rfl⟩
    -- the undo
    have undo : ∀ t : Srch, t.c = s.c → SameStair s1 t →
        u2rs.search.Search.stair_undo t i4 au ss ⦃ x => x.c = s.c ∧
          u2rs.search.Search.plane_undo x au smn smx sdef pl ⦃ r => r = { t with
          crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef, badl := s.badl, runm := s.runm } ⦄ ⦄ := by
      intro t htc ht
      have hu := stair_undo_spec s0 t i4 au (by omega) hau3 ss s0.cdef
        (by rw [hi4]; exact qrm) (fun j hj _ => qcd j hj)
        (by
          rw [ht.cdef]
          apply IScalar.eq_of_val_eq
          have hta : trig s0 side.val.toNat au.val d.val.toNat au.val = false := by
            unfold trig; simp
          have := qcv au.val hau3
          rwa [hta, if_neg (by simp)] at this)
        (fun j hj => by
          rw [qlev j hj]
          have := hfB j hj
          split <;> omega)
        (fun j hj i hi => by
          have eb := qd.bad j hj i hi
          unfold badN at eb ⊢
          rw [ht.badl, eb, qlev j hj]
          have := hfB j hj
          congr 1
          by_cases hc : trig s0 side.val.toNat au.val d.val.toNat j = true
          · simp only [hc, true_and, ↓reduceIte]
          · rw [if_neg (fun h => hc h.1), if_neg hc, if_neg (by omega)])
        (fun sd' h1 hne => by
          rw [ht.runm]
          apply arr_ext_bang
          intro j hj
          have hj3 : j < 3 := by simpa using hj
          apply IScalar.eq_of_val_eq
          have h2 := qd.run sd' h1 j hj3
          rw [if_neg (by omega)] at h2
          unfold runN at h2
          have h3 := (qrr sd' h1 j hj3).1
          have h4 := (hS0.run sd' h1 j hj3).1
          omega)
      apply WP.spec_mono hu
      intro x hx
      have hx' : SamePlane s0 x := by
        rw [hx]
        exact ⟨by rw [← hcrs1]; exact ht.crs, by rw [← hcmn1]; exact ht.cmn,
          by rw [← hcmx1]; exact ht.cmx, rfl⟩
      refine ⟨by rw [hx]; exact htc, ?_⟩
      have := plane_undo_spec s x au hau3 smn smx sdef pl hplv v lo hi de esmn esmx esdef hv hcr0
        (by rw [hx'.crs, e]) (by rw [hx'.cmn, e]) (by rw [hx'.cmx, e]) (by rw [hx'.cdef, e])
      apply WP.spec_mono this
      intro y hy
      rw [hy, hx, ebad, erun]
    have b0 := owedS_bounds B1 (a := 0) (by omega)
    have b1 := owedS_bounds B1 (a := 1) (by omega)
    have b2 := owedS_bounds B1 (a := 2) (by omega)
    have c0 := Book1.cdef 0 (by omega)
    have c1 := Book1.cdef 1 (by omega)
    have c2 := Book1.cdef 2 (by omega)
    have l0 : (0 : Nat) < s1.cdef.val.length := by simp
    have l1 : (1 : Nat) < s1.cdef.val.length := by simp
    have l2 : (2 : Nat) < s1.cdef.val.length := by simp
    rw [gb _ _ l0] at c0
    rw [gb _ _ l1] at c1
    rw [gb _ _ l2] at c2
    step as ⟨j4, hj4⟩
    step as ⟨j5, hj5⟩
    have v4 : j4.val = owedS s1 0 := by rw [hj4]; simpa using c0
    have v5 : j5.val = owedS s1 1 := by rw [hj5]; simpa using c1
    step as ⟨j6, hj6⟩
    step as ⟨j7, hj7⟩
    have v7 : j7.val = owedS s1 2 := by rw [hj7]; simpa using c2
    step as ⟨j8, hj8⟩
    step as ⟨j9, hj9⟩
    have hsum : j8.val = owedSum s1 := by unfold owedSum; omega
    split
    · rename_i hgt
      have hgt' : r.val - 1 < owedSum s1 := by
        have : j9.val < j8.val := by scalar_tac
        omega
      rw [hi4e]
      simp only [lift, bind_tc_ok]
      have hs1c : s1.c = s.c := by rw [hc1, hcfg]
      refine WP.spec_bind (Pₘ := fun x : Srch => x.c = s.c ∧
          u2rs.search.Search.plane_undo x au smn smx sdef pl ⦃ r => r = { s1 with
            crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef, badl := s.badl, runm := s.runm } ⦄) ?_
        (fun x hx => ?_)
      · refine WP.spec_bind (Pₘ := fun k : Std.Usize => k = i4) (by simp) (fun k hk => ?_)
        rw [hk]
        exact undo s1 hs1c ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, rfl⟩
      refine WP.spec_bind hx.2 (fun y hy => ?_)
      simp only [WP.spec_ok]
      refine ⟨s1, Book1, hS1, hdesc, hframe, fun h => absurd h (by simp), fun _ => ⟨hgt', ?_⟩⟩
      show y = s
      rw [hy, e1, e]
      rfl
    · rename_i hle
      have hle' : owedSum s1 ≤ r.val - 1 := by
        have : ¬ j9.val < j8.val := fun h => hle (by scalar_tac)
        omega
      simp only [WP.spec_ok]
      refine ⟨s1, Book1, hS1, hdesc, hframe, fun _ => ⟨hle', rfl, ?_⟩, fun h => absurd h (by simp)⟩
      intro t htc ht
      unfold u2rs.search.Search.step_prime_out
      have h1 : t.c.prime = true := by rw [htc, hp]
      have h2 : t.c.stair = true := by rw [htc, hst]
      simp only [h1, h2, ↓reduceIte, hi4e, lift, bind_tc_ok]
      refine WP.spec_bind (Pₘ := fun q : Srch × u2rs.search.PrimeSave => q.1.c = s.c ∧
          q.2 = { ok := true, smn := smn, smx := smx, sdef := sdef, pl := pl, ss := ss } ∧
          u2rs.search.Search.plane_undo q.1 au smn smx sdef pl ⦃ r => r = { t with
            crs := s.crs, cmn := s.cmn, cmx := s.cmx, cdef := s.cdef, badl := s.badl, runm := s.runm } ⦄) ?_
        (fun q hq => ?_)
      · refine WP.spec_bind (Pₘ := fun k : Std.Usize => k = i4) (by simp) (fun k hk => ?_)
        rw [hk]
        refine WP.spec_bind (undo t htc ht) (fun x hx => ?_)
        simp only [WP.spec_ok]
        exact ⟨hx.1, trivial, hx.2⟩
      · obtain ⟨x, sv⟩ := q
        obtain ⟨hxc, hsv, hx⟩ := hq
        simp only at hxc hsv hx
        have h3 : x.c.prime = true := by rw [hxc, hp]
        simp only [Std.uncurry_apply_pair, h3, ↓reduceIte, hsv]
        exact hx

end U2rs.Plane
