import U2rs.Proofs.Curt2
/-! # (c8) `upd_psi` against L42 `cornerSite` / `addCorner` (DMON7)

At a corner of the walk (a vertical letter next to a horizontal one, or `+y` / `-y` next to an `x` letter),
DMON7 asks a vertex at one site next to the corner. `psi_site` (Rust) and `cornerSite` (L42) compute that site
by the same four rules; `single` (Rust) and `addCorner` (L42) then add it as a one-site obligation unless it is
already a vertex.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

theorem delta_rv (q : Nat) (hq : q < 6) : Geometry.delta (L42.rv q) = - Geometry.delta q := by
  unfold Geometry.delta L42.rv
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 by omega) with h | h | h | h | h | h <;> subst h <;> decide

set_option maxHeartbeats 2000000 in
/-- `psi_site` is `cornerSite`: `-1` when there is no corner site, else the site. -/
theorem psi_site_spec (prev p d next : Std.I32) (pn dn : Nat) (hp : p.val = pn) (hd : d.val = dn)
    (hp6 : pn < 6) (hd6 : dn < 6)
    (hprev : ∀ q < 6, 0 ≤ prev.val + Geometry.delta q ∧ prev.val + Geometry.delta q < 131072)
    (hnext : ∀ q < 6, 0 ≤ next.val + Geometry.delta q ∧ next.val + Geometry.delta q < 131072) :
    u2rs.cfg.psi_site prev p d next ⦃ r =>
      (L42.cornerSite pn dn prev.val.toNat next.val.toNat = none ∧ r.val = -1) ∨
      (∃ x, L42.cornerSite pn dn prev.val.toNat next.val.toNat = some x ∧ r.val = (x : Int)) ⦄ := by
  have e1 : Geometry.delta 1 = -1 := by decide
  have hp0 : 0 ≤ prev.val := by have := hprev 1 (by omega); omega
  have hn0 : 0 ≤ next.val := by have := hnext 1 (by omega); omega
  have mvp : ∀ q < 6, (L42.mv prev.val.toNat q : Int) = prev.val + Geometry.delta q := by
    intro q hq; rw [Geometry.mv_int _ _ (by have := hprev q hq; omega)]; omega
  have bkn : ∀ q < 6, (L42.back next.val.toNat q : Int) = next.val - Geometry.delta q := by
    intro q hq
    unfold L42.back
    have hr : L42.rv q < 6 := by unfold L42.rv; split <;> omega
    have := hnext (L42.rv q) hr
    rw [delta_rv q hq] at this
    rw [Geometry.mv_int _ _ (by rw [delta_rv q hq]; omega), delta_rv q hq]
    omega
  have hA : ∀ q : Nat, q < 6 → ∀ x : Std.I32, x.val = (q : Int) →
      (do
        let i ← lift (IScalar.hcast UScalarTy.Usize x)
        let i1 ← u2rs.cfg.DELTA.index_usize i
        prev + i1 : Result Std.I32) ⦃ r => r.val = (L42.mv prev.val.toNat q : Int) ⦄ := by
    intro q hq x hx
    let* ⟨i, hi⟩ ← hcast_usize x (by omega)
    let* ⟨i1, hi1⟩ ← Geometry.delta_spec i (by omega)
    have := hprev q hq
    have e : i.val = q := by omega
    rw [e] at hi1
    step*
  have hB : ∀ q : Nat, q < 6 → ∀ x : Std.I32, x.val = (q : Int) →
      (do
        let i ← lift (IScalar.hcast UScalarTy.Usize x)
        let i1 ← u2rs.cfg.DELTA.index_usize i
        next - i1 : Result Std.I32) ⦃ r => r.val = (L42.back next.val.toNat q : Int) ⦄ := by
    intro q hq x hx
    let* ⟨i, hi⟩ ← hcast_usize x (by omega)
    let* ⟨i1, hi1⟩ ← Geometry.delta_spec i (by omega)
    have := hnext (L42.rv q) (by unfold L42.rv; split <;> omega)
    rw [delta_rv q hq] at this
    have e : i.val = q := by omega
    rw [e] at hi1
    step*
  have ieq : ∀ a b : Std.I32, a = b ↔ a.val = b.val := fun a b =>
    ⟨fun h => h ▸ rfl, fun h => by scalar_tac⟩
  have ilt : ∀ a b : Std.I32, a < b ↔ a.val < b.val := fun a b => Iff.rfl
  unfold u2rs.cfg.psi_site L42.cornerSite
  rcases (show pn = 0 ∨ pn = 1 ∨ pn = 2 ∨ pn = 3 ∨ pn = 4 ∨ pn = 5 by omega) with h | h | h | h | h | h <;>
  rcases (show dn = 0 ∨ dn = 1 ∨ dn = 2 ∨ dn = 3 ∨ dn = 4 ∨ dn = 5 by omega) with g | g | g | g | g | g <;>
  subst h g <;> simp [ieq, ilt, hp, hd]
  all_goals first
    | with_reducible exact hA _ (by omega) _ (by omega)
    | with_reducible exact hB _ (by omega) _ (by omega)

/-- `single x oi` writes the one-site obligation `{x}` at `obs[oi]`. It answers `1` when `x` is already a vertex,
`-1` when `x` is free but not allowed, and `0` when it wrote the obligation. Nothing else changes. -/
theorem single_spec {s : Srch} (hI : Inv s) (x : Std.I32) (oi : Std.Usize) (hx : 0 ≤ x.val ∧ x.val < 131072)
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hoi : oi.val < s.obs.val.length) :
    u2rs.search.Search.single s x oi ⦃ p => ∃ v', p.2 = { s with obs := v' } ∧
      v'.val.length = s.obs.val.length ∧
      (∀ o (h1 : o < v'.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → v'.val[o] = s.obs.val[o]) ∧
      ((p.1.val = 1 ∧ (s.occ.val[x.val.toNat]!).val ≠ 0) ∨
       (p.1.val = -1 ∧ (s.occ.val[x.val.toNat]!).val = 0 ∧ allowedR x.val.toNat = false) ∨
       (p.1.val = 0 ∧ (s.occ.val[x.val.toNat]!).val = 0 ∧ ∃ h : oi.val < v'.val.length,
          ObWF (v'.val[oi.val]'h) ∧ siteOf (v'.val[oi.val]'h) x.val.toNat)) ⦄ := by
  unfold u2rs.search.Search.single
  let* ⟨b, hb⟩ ← occupied_spec s x hx hI.occ_len
  by_cases hbt : b = true
  · simp only [hbt, ite_true, WP.spec_ok]
    refine ⟨s.obs, rfl, rfl, fun _ _ _ _ => rfl, Or.inl ⟨by simp, ?_⟩⟩
    have : decide ((s.occ.val[x.val.toNat]!).val ≠ 0) = true := by rw [← hb]; exact hbt
    simpa using this
  · have hocc0 : (s.occ.val[x.val.toNat]!).val = 0 := by
      have : ¬ decide ((s.occ.val[x.val.toNat]!).val ≠ 0) = true := by rw [← hb]; exact hbt
      simpa using this
    simp only [hbt, Bool.false_eq_true, ite_false]
    let* ⟨b1, hb1⟩ ← is_allowed_spec s x hx hI.allowed_len
    by_cases hb1t : b1 = true
    · simp only [hb1t, ite_true]
      have hal : allowedR x.val.toNat = true := by
        have : decide ((s.allowed.val[x.val.toNat]!).val ≠ 0) = true := by rw [← hb1]; exact hb1t
        exact (halw _ (by omega)).mp (by simpa using this)
      step as ⟨o0, imb0, ho0, himb0⟩
      subst himb0
      step as ⟨o1, imb1, ho1, himb1⟩
      subst himb1
      step as ⟨a, ha⟩
      step as ⟨o2, imb2, ho2, himb2⟩
      subst himb2
      have hl1 : oi.val < (s.obs.set oi { cnt := 1#usize, c1 := o0.c1, cm := o0.cm, site := o0.site }).val.length := by
        simp [alloc.vec.Vec.set_val_eq]; omega
      have eo1 : o1 = { cnt := 1#usize, c1 := o0.c1, cm := o0.cm, site := o0.site } := by
        rw [ho1]; simp [alloc.vec.Vec.set_val_eq]
      have eo2 : o2 = { cnt := 1#usize, c1 := o0.c1, cm := o0.cm, site := a } := by
        rw [ho2]; simp [alloc.vec.Vec.set_val_eq, eo1]
      have hs0 : (o2.site.val[0]!) = x := by
        rw [eo2, ha, Std.Array.set_val_eq]; simp
      let* ⟨o3, h3c, h3s, h3m, _, _, _⟩ ← ob_masks_spec2 o2 (by simp [eo2]) (by simp [eo2])
        (fun u hu => by
          have : u = 0 := by rw [eo2] at hu; simp at hu; omega
          subst this; rw [hs0]; omega)
      have hV : (((s.obs.set oi { cnt := 1#usize, c1 := o0.c1, cm := o0.cm, site := o0.site }).set oi
          { cnt := o1.cnt, c1 := o1.c1, cm := o1.cm, site := a }).set oi o3).val = s.obs.val.set oi.val o3 := by
        simp [alloc.vec.Vec.set_val_eq, List.set_set]
      generalize ((s.obs.set oi { cnt := 1#usize, c1 := o0.c1, cm := o0.cm, site := o0.site }).set oi
          { cnt := o1.cnt, c1 := o1.c1, cm := o1.cm, site := a }).set oi o3 = V at hV ⊢
      have hVl : V.val.length = s.obs.val.length := by rw [hV]; simp
      have hVo : V.val[oi.val]'(by omega) = o3 := by simp [hV]
      refine ⟨V, rfl, hVl, ?_, Or.inr (Or.inr ⟨by simp, hocc0, by omega, ?_, ?_⟩)⟩
      · intro o h1 h2 hne
        simp only [hV]
        rw [List.getElem_set_ne (Ne.symm hne)]
      · rw [hVo]
        have hc1 : o3.cnt.val = 1 := by rw [h3c, eo2]; simp
        refine ⟨by omega, by omega, fun u hu => ?_, h3m⟩
        have : u = 0 := by omega
        subst this
        rw [h3s, hs0]
        exact ⟨hx.1, hal⟩
      · rw [hVo]
        refine ⟨0, by rw [h3c, eo2]; simp, ?_⟩
        rw [h3s, hs0]; omega
    · simp only [hb1t, Bool.false_eq_true, ite_false, WP.spec_ok]
      refine ⟨s.obs, rfl, rfl, fun _ _ _ _ => rfl, Or.inr (Or.inl ⟨by simp, hocc0, ?_⟩)⟩
      have : ¬ decide ((s.allowed.val[x.val.toNat]!).val ≠ 0) = true := by rw [← hb1]; exact hb1t
      have h0 : (s.allowed.val[x.val.toNat]!).val = 0 := by simpa using this
      cases hR : allowedR x.val.toNat
      · rfl
      · exact absurd ((halw _ (by omega)).mpr hR) (by omega)

/-- `single`, without the room hypothesis: a full obligation table fails -/
theorem single_p {s : Srch} (hI : Inv s) (x : Std.I32) (oi : Std.Usize) (hx : 0 ≤ x.val ∧ x.val < 131072)
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true)) :
    PSpec (u2rs.search.Search.single s x oi) (fun p => ∃ v', p.2 = { s with obs := v' } ∧
      v'.val.length = s.obs.val.length ∧
      (∀ o (h1 : o < v'.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → v'.val[o] = s.obs.val[o]) ∧
      ((p.1.val = 1 ∧ (s.occ.val[x.val.toNat]!).val ≠ 0) ∨
       (p.1.val = -1 ∧ (s.occ.val[x.val.toNat]!).val = 0 ∧ allowedR x.val.toNat = false) ∨
       (p.1.val = 0 ∧ (s.occ.val[x.val.toNat]!).val = 0 ∧ ∃ h : oi.val < v'.val.length,
          ObWF (v'.val[oi.val]'h) ∧ siteOf (v'.val[oi.val]'h) x.val.toNat))) := by
  by_cases hoi : oi.val < s.obs.val.length
  · exact PSpec.of_spec (single_spec hI x oi hx halw hoi)
  intro r e
  unfold u2rs.search.Search.single at e
  obtain ⟨b, hb, e⟩ := U2rs.ok_bind_inv e
  have hb' : b = decide ((s.occ.val[x.val.toNat]!).val ≠ 0) := by
    exact PSpec.of_spec (occupied_spec s x hx hI.occ_len) b hb
  by_cases hbt : b = true
  · rw [if_pos hbt] at e
    rw [← ok_injective e]
    refine ⟨s.obs, rfl, rfl, fun _ _ _ _ => rfl, Or.inl ⟨by simp, ?_⟩⟩
    rw [hb'] at hbt; simpa using hbt
  · rw [if_neg hbt] at e
    have hocc0 : (s.occ.val[x.val.toNat]!).val = 0 := by rw [hb'] at hbt; simpa using hbt
    obtain ⟨b1, hb1, e⟩ := U2rs.ok_bind_inv e
    have hb1' : b1 = decide ((s.allowed.val[x.val.toNat]!).val ≠ 0) := by
      exact PSpec.of_spec (is_allowed_spec s x hx hI.allowed_len) b1 hb1
    by_cases hb1t : b1 = true
    · rw [if_pos hb1t] at e
      obtain ⟨y, hy, -⟩ := U2rs.ok_bind_inv e
      exact absurd (vec_index_mut_lt hy) hoi
    · rw [if_neg hb1t] at e
      rw [← ok_injective e]
      refine ⟨s.obs, rfl, rfl, fun _ _ _ _ => rfl, Or.inr (Or.inl ⟨by simp, hocc0, ?_⟩)⟩
      have h0 : (s.allowed.val[x.val.toNat]!).val = 0 := by rw [hb1'] at hb1t; simpa using hb1t
      cases hR : allowedR x.val.toNat
      · rfl
      · exact absurd ((halw _ (by omega)).mpr hR) (by omega)

/-- the corner site is a cell of the table when the neighbours of `a` and `b` are -/
theorem cornerSite_rng (p d a b x : Nat)
    (ha : ∀ q < 6, 0 ≤ (a : Int) + Geometry.delta q ∧ (a : Int) + Geometry.delta q < 131072)
    (hb : ∀ q < 6, 0 ≤ (b : Int) + Geometry.delta q ∧ (b : Int) + Geometry.delta q < 131072)
    (h : L42.cornerSite p d a b = some x) : x < 131072 := by
  have hm : ∀ c q : Nat, q < 6 → (∀ q < 6, 0 ≤ (c : Int) + Geometry.delta q ∧ (c : Int) + Geometry.delta q < 131072) →
      L42.mv c q < 131072 := by
    intro c q hq hc
    have h1 := hc q hq
    have h2 := Geometry.mv_int c q h1.1
    omega
  have hr : ∀ q, q < 6 → L42.rv q < 6 := by intro q hq; unfold L42.rv; split <;> omega
  unfold L42.cornerSite at h
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at h
  split_ifs at h with g1 g2 g3 g4
  · rw [← Option.some.inj h]; exact hm _ _ (by omega) ha
  · rw [← Option.some.inj h]; exact hm _ _ (hr p (by omega)) hb
  · rw [← Option.some.inj h]; exact hm _ _ (by omega) ha
  · rw [← Option.some.inj h]; exact hm _ _ (hr p (by omega)) hb

/-- the end of `upd_psi`: if the corner site `q2` is a cell (`>= 0`), `single` writes `{q2}` at `obs[nobs]`, and the
add block puts it in row `t`. L42's `addCorner` on the same site `cs` accepts (`hadd`); then Rust accepts too, and
what it adds is covered by `P1`. -/
theorem psi_add_spec {s : Srch} (hI : Inv s) (occ : Array Bool) (nx : Nat) (pend0 P1 : List (List Nat))
    (q2 : Std.I32) (cs : Option Nat) (t nn : Std.Usize)
    (hq2 : (cs = none ∧ q2.val = -1) ∨ (∃ x, cs = some x ∧ q2.val = (x : Int)))
    (hcsr : ∀ x, cs = some x → x < 131072)
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hlen : s.obs.val.length ≤ 224) (ht : t.val < s.pend.val.length)
    (hadd : L42.addCorner occ nx cs pend0 = some P1) :
    PSpec (if q2 ≥ 0#i32 then do
      let (r, self2) ← u2rs.search.Search.single s q2 s.nobs
      if r = (-1)#i32 then ok ((false, nn), self2)
      else if r = 0#i32 then do
          let (a, index_mut_back) ← alloc.vec.Vec.index_mut
            (core.slice.index.SliceIndexUsizeSlice (Std.Array Std.I32 224#usize)) self2.pend t
          let i ← lift (UScalar.hcast .I32 self2.nobs)
          let a1 ← Std.Array.update a nn i
          let nn1 ← nn + 1#usize
          let i1 ← self2.nobs + 1#usize
          let v := index_mut_back a1
          ok ((true, nn1), { self2 with nobs := i1, pend := v })
        else ok ((true, nn), self2)
    else ok ((true, nn), s) : Result ((Bool × Std.Usize) × Srch)) (fun p =>
      p.1.1 = true ∧ AddPost s p.2 t nn p.1.2 P1 ∧ p.1.2.val ≤ max nn.val 224) := by
  rcases hq2 with ⟨hcs, hq⟩ | ⟨x, hcs, hq⟩
  · have hn : ¬ q2 ≥ 0#i32 := by scalar_tac
    rw [if_neg hn]
    subst hcs
    have hP : P1 = pend0 := by simpa [L42.addCorner] using hadd.symm
    exact PSpec.ok ⟨rfl, AddPost_none s s.obs t nn P1 rfl (fun _ _ _ _ => rfl), le_max_left _ _⟩
  · have hx := hcsr x hcs
    have hp : q2 ≥ 0#i32 := by scalar_tac
    rw [if_pos hp]
    subst hcs
    have hxn : q2.val.toNat = x := by omega
    refine PSpec.bind (fun y hy => ?_)
    have hs1 := single_p hI q2 s.nobs ⟨by omega, by omega⟩ halw y hy
    obtain ⟨r, s2⟩ := y
    obtain ⟨v', hs2, hl', hfr', hres⟩ := hs1
    dsimp only at hs2 hres
    simp only [Std.uncurry]
    subst hs2
    rw [hxn] at hres
    have hoc := hocc x hx
    rcases hres with ⟨hr, ho⟩ | ⟨hr, ho, hal⟩ | ⟨hr, ho, hh, hwf, hsite⟩
    · -- `x` is already a vertex: neither side adds anything
      have hP : P1 = pend0 := by
        have : L42.occ' occ nx x = true := hoc.mp ho
        simpa [L42.addCorner, this] using hadd.symm
      have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
      have hn0 : ¬ r = 0#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
      simp only [hn1, hn0, ite_false]
      exact PSpec.ok ⟨by simp, AddPost_none s v' t nn P1 hl' hfr', le_max_left _ _⟩
    · -- `x` is free and not allowed (in Rust's wider box): then L42 does not accept the step
      exfalso
      have h1 : L42.occ' occ nx x = false := by
        cases h : L42.occ' occ nx x
        · rfl
        · exact absurd (hoc.mpr h) (by omega)
      have h2 : L42.allowed x = false := by
        cases h : L42.allowed x
        · rfl
        · have hxN : x < L42.NS := by unfold L42.NS; omega
          rw [Geometry.allowed_eq x hxN] at h
          rw [allowedR_of_B x h] at hal
          exact absurd hal (by simp)
      simp [L42.addCorner, h1, h2] at hadd
    · -- `x` is free: L42 adds `[x]`, Rust adds `{x}`
      have h1 : L42.occ' occ nx x = false := by
        cases h : L42.occ' occ nx x
        · rfl
        · exact absurd (hoc.mpr h) (by omega)
      have hP : P1 = [x] :: pend0 := by
        cases h2 : L42.allowed x
        · simp [L42.addCorner, h1, h2] at hadd
        · simpa [L42.addCorner, h1, h2] using hadd.symm
      have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
      have hr0' : r = 0#i32 := Std.IScalar.eq_of_val_eq (by simp; omega)
      simp only [hn1, hr0', ite_false, ite_true]
      have hnobs2 : s.nobs.val < 224 := by omega
      have hb := add_block_p { s with obs := v' } t nn ht hnobs2
      simp only at hb
      simp only [alloc.vec.Vec.index_mut_slice_index]
      refine PSpec.mono hb ?_
      intro q hq
      obtain ⟨hb, hnn', hnobs', hs2, hpl, hpo, hpn, hn224⟩ := hq
      have e : q.2.obs = v' := by rw [hs2]
      refine ⟨hb, ⟨?_, ?_, ?_, Or.inr ⟨hnn', hnobs', hpl, hpo, hpn, ?_⟩⟩, le_max_of_le_right (by omega)⟩
      · rw [e]; exact hs2
      · rw [e]; exact hl'
      · intro o h1 h2 hne
        simp only [e] at h1 ⊢
        exact hfr' o h1 h2 hne
      · have hh2 : s.nobs.val < q.2.obs.val.length := by rw [e]; exact hh
        refine ⟨hh2, ?_, [x], by rw [hP]; simp, fun y hy => ?_⟩
        · simp only [e]; exact hwf
        · simp at hy
          subst hy
          simp only [e]; exact hsite

/-- `upd_psi` on the head side (`side = 0`), after the push of letter `d` (index `li = H`) at the new vertex `nx`.
`st` is the L42 state before the step. L42 accepts the corner of the step (`addCorner ... = some P1`); then
Rust accepts too, and what it adds is covered by `P1` (`AddPost`).

`hcor` says that the Rust arrays show the letter `w_{H-1}` (`hd[0]` of L42) and the vertex `v_{H-1}` (`hp[1]` of
L42); `hnxp` says that the new vertex is stored at index `H`. -/
theorem upd_psi_head {s : Srch} (hI : Inv s) (st : L42.St) (occ : Array Bool) (nx d : Nat)
    (pend0 P1 : List (List Nat)) (li nxr e : Std.I32) (t nn : Std.Usize)
    (hd6 : d < 6) (he : e.val = d) (hli : li.val = st.H) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H + 1) (hnt : s.nt.val = st.T) (hHT : st.H + st.T ≤ maxN% - 1)
    (hcor : 1 ≤ st.H → (s.lb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hd.headD 0 : Int) ∧
      st.hd.headD 0 < 6 ∧ (s.pb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 + (st.H : Int) + 1).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hlen : s.obs.val.length ≤ 224) (ht : t.val < s.pend.val.length)
    (hadd : L42.addCorner occ nx
      (if st.H ≥ 1 then L42.cornerSite (st.hd.headD 0) d (st.hp.getD 1 0) nx else none) pend0 = some P1) :
    PSpec (u2rs.search.Search.upd_psi s 0#i32 li nxr t nn e) (fun p =>
      p.1.1 = true ∧ AddPost s p.2 t nn p.1.2 P1 ∧ p.1.2.val ≤ max nn.val 224) := by
  unfold u2rs.search.Search.upd_psi
  rw [if_pos rfl]
  by_cases hH : 1 ≤ st.H
  · have hc : li ≥ 1#i32 := by scalar_tac
    rw [if_pos hc]
    obtain ⟨hl1, hd0, hp1⟩ := hcor hH
    -- the range of the neighbours of `v_{H-1}` and of `nx`
    have hrng : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → ∀ q < 6,
        0 ≤ (s.pb.val[(60 + k).toNat]!).val + Geometry.delta q ∧
        (s.pb.val[(60 + k).toNat]!).val + Geometry.delta q < 131072 := by
      intro k h1 h2 q hq
      obtain ⟨w0, w1, w2⟩ := hI.pos_ok k h1 h2
      have := step_in_range (s.pb.val[(60 + k).toNat]!).val.toNat q hq (by
        rcases w2 with w | w
        · right; omega
        · left; exact (halw _ (by omega)).mp w)
      rw [show (((s.pb.val[(60 + k).toNat]!).val.toNat : Nat) : Int) = (s.pb.val[(60 + k).toNat]!).val by omega] at this
      exact this
    have hrP := hrng ((st.H : Int) - 1) (by omega) (by omega)
    have hrN := hrng ((st.H : Int) + 1) (by omega) (by omega)
    rw [show (60 + ((st.H : Int) - 1)).toNat = (60 + (st.H : Int) - 1).toNat by omega, hp1] at hrP
    rw [show (60 + ((st.H : Int) + 1)).toNat = (60 + (st.H : Int) + 1).toNat by omega, hnxp] at hrN
    have hcs := cornerSite_rng (st.hd.headD 0) d (st.hp.getD 1 0) nx
    simp only [hH, ite_true] at hadd
    have hpart : (do
        let i ← (do
          let i1 ← li - 1#i32
          let i2 ← u2rs.search.Search.pp s i1
          let i3 ← u2rs.search.Search.lt s i1
          u2rs.cfg.psi_site i2 i3 e nxr)
        ok (s, i) : Result (Srch × Std.I32)) ⦃ q => q.1 = s ∧
        ((L42.cornerSite (st.hd.headD 0) d (st.hp.getD 1 0) nx = none ∧ q.2.val = -1) ∨
         (∃ x, L42.cornerSite (st.hd.headD 0) d (st.hp.getD 1 0) nx = some x ∧ q.2.val = (x : Int))) ⦄ := by
      step as ⟨i1, hi1⟩
      let* ⟨i2, hi2⟩ ← pp_spec s i1 (by omega)
      let* ⟨i3, hi3⟩ ← lt_spec s i1 (by omega)
      have e2 : i2.val = (st.hp.getD 1 0 : Int) := by
        rw [hi2, show (60 + i1.val).toNat = (60 + (st.H : Int) - 1).toNat by omega, hp1]
      have e3 : i3.val = (st.hd.headD 0 : Int) := by
        rw [hi3, show (60 + i1.val).toNat = (60 + (st.H : Int) - 1).toNat by omega, hl1]
      have hps := psi_site_spec i2 i3 e nxr (st.hd.headD 0) d e3 he hd0 hd6
        (by rw [e2]; exact hrP) (by rw [hnx]; exact hrN)
      rw [show i2.val.toNat = st.hp.getD 1 0 by omega, show nxr.val.toNat = nx by omega] at hps
      refine WP.spec_bind hps ?_
      intro r hr
      exact (WP.spec_ok _).mpr ⟨rfl, hr⟩
    refine PSpec.bind_spec hpart ?_
    intro q hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨hq1, hq2⟩ := hq
    simp only at hq1 hq2
    rw [hq1]
    exact psi_add_spec hI occ nx pend0 P1 q2 _ t nn hq2 (fun x hx => hcs x hrP hrN hx) hocc halw hlen ht hadd
  · have hc : ¬ li ≥ 1#i32 := by scalar_tac
    rw [if_neg hc]
    have hadd' : L42.addCorner occ nx none pend0 = some P1 := by simpa [hH] using hadd
    have hpart : (do
        let i ← (ok (-1)#i32 : Result Std.I32)
        ok (s, i) : Result (Srch × Std.I32)) ⦃ q => q.1 = s ∧
        (((none : Option Nat) = none ∧ q.2.val = -1) ∨ (∃ x, (none : Option Nat) = some x ∧ q.2.val = (x : Int))) ⦄ := by
      simp
    refine PSpec.bind_spec hpart ?_
    intro q hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨hq1, hq2⟩ := hq
    simp only at hq1 hq2
    rw [hq1]
    exact psi_add_spec hI occ nx pend0 P1 q2 none t nn (by simpa using hq2) (fun x hx => by simp at hx) hocc halw hlen ht hadd'

/-- `upd_psi` on the tail side (`side = 1`), after the push of letter `d` (index `li = -(T + 1)`) at the new
vertex `nx`. It mirrors `upd_psi_head`: the corner is at the old tail end `v_{n-T}`, with the new letter `d` into it
and the old tail letter `w_{n-T}` (`td[0]` of L42) out of it; its far neighbour is `v_{n-T+1}` (`tp[1]` of L42).
L42 accepts the corner of the step (`addCorner ... = some P1`); then Rust accepts too, and what it adds is covered
by `P1` (`AddPost`). -/
theorem upd_psi_tail {s : Srch} (hI : Inv s) (st : L42.St) (occ : Array Bool) (nx d : Nat)
    (pend0 P1 : List (List Nat)) (li nxr e : Std.I32) (t nn : Std.Usize)
    (hd6 : d < 6) (he : e.val = d) (hli : li.val = -((st.T : Int) + 1)) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H) (hnt : s.nt.val = st.T + 1) (hHT : st.H + st.T ≤ maxN% - 1)
    (hcor : 1 ≤ st.T → (s.lb.val[(60 - (st.T : Int)).toNat]!).val = (st.td.headD 0 : Int) ∧
      st.td.headD 0 < 6 ∧ (s.pb.val[(60 - (st.T : Int) + 1).toNat]!).val = (st.tp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hlen : s.obs.val.length ≤ 224) (ht : t.val < s.pend.val.length)
    (hadd : L42.addCorner occ nx
      (if st.T ≥ 1 then L42.cornerSite d (st.td.headD 0) nx (st.tp.getD 1 0) else none) pend0 = some P1) :
    PSpec (u2rs.search.Search.upd_psi s 1#i32 li nxr t nn e) (fun p =>
      p.1.1 = true ∧ AddPost s p.2 t nn p.1.2 P1 ∧ p.1.2.val ≤ max nn.val 224) := by
  unfold u2rs.search.Search.upd_psi
  rw [if_neg (by decide)]
  by_cases hT : 1 ≤ st.T
  · have hc : s.nt ≥ 2#i32 := by scalar_tac
    rw [if_pos hc]
    obtain ⟨hl1, hd0, hp1⟩ := hcor hT
    have hrng : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val → ∀ q < 6,
        0 ≤ (s.pb.val[(60 + k).toNat]!).val + Geometry.delta q ∧
        (s.pb.val[(60 + k).toNat]!).val + Geometry.delta q < 131072 := by
      intro k h1 h2 q hq
      obtain ⟨w0, w1, w2⟩ := hI.pos_ok k h1 h2
      have := step_in_range (s.pb.val[(60 + k).toNat]!).val.toNat q hq (by
        rcases w2 with w | w
        · right; omega
        · left; exact (halw _ (by omega)).mp w)
      rw [show (((s.pb.val[(60 + k).toNat]!).val.toNat : Nat) : Int) = (s.pb.val[(60 + k).toNat]!).val by omega] at this
      exact this
    have hrP := hrng (-((st.T : Int) + 1)) (by omega) (by omega)
    have hrN := hrng (1 - (st.T : Int)) (by omega) (by omega)
    rw [show (60 + -((st.T : Int) + 1)).toNat = (60 - ((st.T : Int) + 1)).toNat by omega, hnxp] at hrP
    rw [show (60 + (1 - (st.T : Int))).toNat = (60 - (st.T : Int) + 1).toNat by omega, hp1] at hrN
    have hcs := cornerSite_rng d (st.td.headD 0) nx (st.tp.getD 1 0)
    simp only [hT, ite_true] at hadd
    have hpart : (do
        let i ← (do
          let i1 ← li + 1#i32
          let i2 ← u2rs.search.Search.lt s i1
          let i3 ← li + 2#i32
          let i4 ← u2rs.search.Search.pp s i3
          u2rs.cfg.psi_site nxr e i2 i4)
        ok (s, i) : Result (Srch × Std.I32)) ⦃ q => q.1 = s ∧
        ((L42.cornerSite d (st.td.headD 0) nx (st.tp.getD 1 0) = none ∧ q.2.val = -1) ∨
         (∃ x, L42.cornerSite d (st.td.headD 0) nx (st.tp.getD 1 0) = some x ∧ q.2.val = (x : Int))) ⦄ := by
      step as ⟨i1, hi1⟩
      let* ⟨i2, hi2⟩ ← lt_spec s i1 (by omega)
      step as ⟨i3, hi3⟩
      let* ⟨i4, hi4⟩ ← pp_spec s i3 (by omega)
      have e2 : i2.val = (st.td.headD 0 : Int) := by
        rw [hi2, show (60 + i1.val).toNat = (60 - (st.T : Int)).toNat by omega, hl1]
      have e4 : i4.val = (st.tp.getD 1 0 : Int) := by
        rw [hi4, show (60 + i3.val).toNat = (60 - (st.T : Int) + 1).toNat by omega, hp1]
      have hps := psi_site_spec nxr e i2 i4 d (st.td.headD 0) he e2 hd6 hd0
        (by rw [hnx]; exact hrP) (by rw [e4]; exact hrN)
      rw [show i4.val.toNat = st.tp.getD 1 0 by omega, show nxr.val.toNat = nx by omega] at hps
      refine WP.spec_bind hps ?_
      intro r hr
      exact (WP.spec_ok _).mpr ⟨rfl, hr⟩
    refine PSpec.bind_spec hpart ?_
    intro q hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨hq1, hq2⟩ := hq
    simp only at hq1 hq2
    rw [hq1]
    exact psi_add_spec hI occ nx pend0 P1 q2 _ t nn hq2 (fun x hx => hcs x hrP hrN hx) hocc halw hlen ht hadd
  · have hc : ¬ s.nt ≥ 2#i32 := by scalar_tac
    rw [if_neg hc]
    have hadd' : L42.addCorner occ nx none pend0 = some P1 := by simpa [hT] using hadd
    have hpart : (do
        let i ← (ok (-1)#i32 : Result Std.I32)
        ok (s, i) : Result (Srch × Std.I32)) ⦃ q => q.1 = s ∧
        (((none : Option Nat) = none ∧ q.2.val = -1) ∨ (∃ x, (none : Option Nat) = some x ∧ q.2.val = (x : Int))) ⦄ := by
      simp
    refine PSpec.bind_spec hpart ?_
    intro q hq
    obtain ⟨q1, q2⟩ := q
    obtain ⟨hq1, hq2⟩ := hq
    simp only at hq1 hq2
    rw [hq1]
    exact psi_add_spec hI occ nx pend0 P1 q2 none t nn (by simpa using hq2) (fun x hx => by simp at hx) hocc halw hlen ht hadd'

end U2rs
