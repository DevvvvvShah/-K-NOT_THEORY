import U2rs.Proofs.Masks
/-! # (c4) `curtain2` against `curtainOb`, and `ob_masks`

`ob_masks` only fills the mask fields `c1`, `cm` of an obligation: `cnt` and `site` are kept.
`curtain2` scans the window `k = j+2 .. i-1`; the L42 side `curtainOb` scans a list `W` of window vertices.
The two scans meet in the statement "`q` is in `W` iff `q = pb[60+k]` for some `k` of the window", so the
order of the sites inside an obligation does not matter (Rust ascends in `k`, L42 follows `backV`).
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- `ob_masks` keeps `cnt` and `site` (it fills `c1` and `cm`), when the sites are valid cells. -/
theorem ob_masks_loop_spec (cnt : Std.Usize) (a : Array Std.U64 3#usize) (site : Array Std.I32 56#usize)
    (h2 : cnt.val ≤ 56)
    (hs : ∀ u < cnt.val, 0 ≤ (site.val[u]!).val ∧ (site.val[u]!).val < 131072) (u0 : Std.Usize) (hu0 : u0.val ≤ cnt.val) :
    u2rs.search.ob_masks_loop cnt a site u0 ⦃ _ => True ⦄ := by
  unfold u2rs.search.ob_masks_loop
  apply loop.spec_decr_nat (fun p => cnt.val - p.2.val) (fun p => p.2.val ≤ cnt.val)
  · rintro ⟨a2, u⟩ hu
    simp only at hu ⊢
    unfold u2rs.search.ob_masks_loop.body
    by_cases hlt : u < cnt
    · simp only [hlt, ite_true]
      have hu' : u.val < cnt.val := by scalar_tac
      have hsu := hs u.val hu'
      have e0 : u.val < site.val.length := by simp; omega
      step as ⟨s, hs'⟩
      have hs2 : s = site.val[u.val]! := by rw [hs', gb _ _ e0]
      rw [← hs2] at hsu
      let* ⟨i1, hi1⟩ ← Geometry.cx_spec s hsu.1
      step*
    · simp only [hlt, ite_false]
      simp
  · scalar_tac

theorem ob_masks_spec (ob : u2rs.search.Ob) (h1 : 1 ≤ ob.cnt.val) (h2 : ob.cnt.val ≤ 56)
    (hs : ∀ u < ob.cnt.val, 0 ≤ (ob.site.val[u]!).val ∧ (ob.site.val[u]!).val < 131072) :
    u2rs.search.ob_masks ob ⦃ r => r.cnt = ob.cnt ∧ r.site = ob.site ⦄ := by
  unfold u2rs.search.ob_masks
  have hl : ob.site.val.length = 56 := by simp
  have e0 : 0 < ob.site.val.length := by omega
  step as ⟨s0, hs0⟩
  have hs0r := hs 0 (by omega)
  have hs0' : s0 = ob.site.val[0]! := by rw [hs0, gb _ _ e0]
  rw [← hs0'] at hs0r
  let* ⟨i, hi⟩ ← Geometry.cx_spec s0 hs0r.1
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s0 hs0r.1
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s0 hs0r.1 hs0r.2
  let* ⟨a1⟩ ← ob_masks_loop_spec ob.cnt (Array.repeat 3#usize 0#u64) ob.site h2 hs 0#usize (by simp)

/-- L42 `curtainOb` is `none` exactly when one of the sites `back q a` of the window is occupied. -/
theorem curtainOb_none (occ : Array Bool) (nx a : Nat) (W : List Nat) :
    L42.curtainOb occ nx a W = none ↔ ∃ q ∈ W, L42.occ' occ nx (L42.back q a) = true := by
  induction W with
  | nil => simp [L42.curtainOb]
  | cons q qs ih =>
    unfold L42.curtainOb
    cases hb : L42.occ' occ nx (L42.back q a)
    · simp only [Bool.false_eq_true, ite_false]
      rcases hr : L42.curtainOb occ nx a qs with _ | l
      · rw [hr] at ih; simp [hb] at ih ⊢; exact ih
      · rw [hr] at ih; simp [hb] at ih ⊢; exact ih
    · simp [hb]

/-- If `curtainOb` returns `some l`, no site is occupied and `l` is the list of allowed sites `back q a`. -/
theorem curtainOb_some (occ : Array Bool) (nx a : Nat) (W : List Nat) (l : List Nat)
    (h : L42.curtainOb occ nx a W = some l) :
    (∀ q ∈ W, L42.occ' occ nx (L42.back q a) = false) ∧
    ∀ x, x ∈ l ↔ ∃ q ∈ W, L42.back q a = x ∧ L42.allowed x = true := by
  induction W generalizing l with
  | nil =>
    simp [L42.curtainOb] at h; subst h; simp
  | cons q qs ih =>
    unfold L42.curtainOb at h
    dsimp only at h
    cases hb : L42.occ' occ nx (L42.back q a)
    · rw [hb] at h
      simp only [Bool.false_eq_true, ite_false] at h
      rcases hr : L42.curtainOb occ nx a qs with _ | l'
      · rw [hr] at h; simp at h
      · rw [hr] at h
        simp only [Option.some.injEq] at h
        obtain ⟨ih1, ih2⟩ := ih l' hr
        refine ⟨?_, ?_⟩
        · intro q' hq'
          rcases List.mem_cons.mp hq' with e | e
          · subst e; exact hb
          · exact ih1 q' e
        · intro x
          subst h
          by_cases hal : L42.allowed (L42.back q a) = true
          · simp only [hal, ite_true]
            constructor
            · intro hx
              rcases List.mem_cons.mp hx with e | e
              · exact ⟨q, List.mem_cons_self, e.symm, e ▸ hal⟩
              · obtain ⟨q', hq', e2⟩ := (ih2 x).mp e
                exact ⟨q', List.mem_cons_of_mem _ hq', e2⟩
            · rintro ⟨q', hq', e2⟩
              rcases List.mem_cons.mp hq' with e | e
              · subst e; exact List.mem_cons.mpr (Or.inl e2.1.symm)
              · exact List.mem_cons_of_mem _ ((ih2 x).mpr ⟨q', e, e2⟩)
          · simp only [hal, Bool.false_eq_true, ite_false]
            constructor
            · intro hx
              obtain ⟨q', hq', e2⟩ := (ih2 x).mp hx
              exact ⟨q', List.mem_cons_of_mem _ hq', e2⟩
            · rintro ⟨q', hq', e2⟩
              rcases List.mem_cons.mp hq' with e | e
              · subst e; exact absurd (e2.1 ▸ e2.2) hal
              · exact (ih2 x).mpr ⟨q', e, e2⟩
    · rw [hb] at h; simp at h

/-- the site that `curtain2` looks at for index `k` -/
def winSite (s : Srch) (back : Std.I32) (k : Int) : Int := (s.pb.val[(60 + k).toNat]!).val + back.val

/-- The result of `curtain2` when it does not exit early: no site of the window is occupied, the sites kept are
exactly the allowed ones (among the Rust cells), counted in `cnt`. -/
def CurtOk (s : Srch) (j i back : Std.I32) (v' : alloc.vec.Vec u2rs.search.Ob) (oi : Std.Usize) (r : Std.I32)
    (hoi : oi.val < v'.val.length) : Prop :=
  (r.val = 0 ∨ r.val = -1) ∧ (r.val = 0 ↔ 0 < (v'.val[oi.val]).cnt.val) ∧ (v'.val[oi.val]).cnt.val ≤ 56 ∧
  (0 < (v'.val[oi.val]).cnt.val → MaskOk (v'.val[oi.val])) ∧
  (∀ u < (v'.val[oi.val]).cnt.val, 0 ≤ ((v'.val[oi.val]).site.val[u]!).val ∧
      allowedR ((v'.val[oi.val]).site.val[u]!).val.toNat = true) ∧
  (∀ k : Int, j.val + 2 ≤ k → k ≤ i.val - 1 →
      0 ≤ winSite s back k ∧ winSite s back k < 131072 ∧ (s.occ.val[(winSite s back k).toNat]!).val = 0 ∧
      (allowedR (winSite s back k).toNat = true →
        ∃ u < (v'.val[oi.val]).cnt.val, ((v'.val[oi.val]).site.val[u]!).val = winSite s back k))

/-- `curtain2_loop` for the state `s` with the obligation table `v` (a name for the long argument list). -/
def c2loop (s : Srch) (v : alloc.vec.Vec u2rs.search.Ob) (i back : Std.I32) (oi : Std.Usize) (k : Std.I32) :=
  u2rs.search.Search.curtain2_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la v s.nobs s.pend
    s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef
    s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay
    s.collect_on s.collected s.gw s.scr i back oi k

theorem c2loop_spec {s : Srch} (hI : Inv s) (j i back : Std.I32) (oi : Std.Usize)
    (hoi : oi.val < s.obs.val.length) (hj : -64 ≤ j.val ∧ j.val ≤ 64) (hi : -64 ≤ i.val ∧ i.val ≤ 64)
    (hlen : i.val - j.val ≤ 58) (d : Nat) (hd : d < 6) (hback : back.val = Geometry.delta d)
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hwin : ∀ k : Int, j.val + 2 ≤ k → k ≤ i.val - 1 → -s.nt.val ≤ k ∧ k ≤ s.nh.val)
    (v : alloc.vec.Vec u2rs.search.Ob) (hvl : v.val.length = s.obs.val.length)
    (hvo : ∀ o (h1 : o < v.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → v.val[o] = s.obs.val[o])
    (hv0 : (v.val[oi.val]'(by omega)).cnt.val = 0) (k : Std.I32) (hk : k.val = j.val + 2) :
    c2loop s v i back oi k ⦃ p => ∃ v' : alloc.vec.Vec u2rs.search.Ob,
      p.2 = v' ∧ v'.val.length = s.obs.val.length ∧
      (∀ o (h1 : o < v'.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → v'.val[o] = s.obs.val[o]) ∧
      (p.1.val = 1 ∨ ∃ h : oi.val < v'.val.length, CurtOk s j i back v' oi p.1 h) ⦄ := by
  unfold c2loop u2rs.search.Search.curtain2_loop
  apply loop.spec_decr_nat (fun p => (i.val - p.2.val).toNat)
    (fun p => ∃ h : oi.val < p.1.val.length, p.1.val.length = s.obs.val.length ∧
      (∀ o (h1 : o < p.1.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → p.1.val[o] = s.obs.val[o]) ∧
      j.val + 2 ≤ p.2.val ∧ (p.1.val[oi.val]).cnt.val + (j.val + 2) ≤ p.2.val ∧
      (j.val + 2 < p.2.val → p.2.val ≤ i.val) ∧ (p.1.val[oi.val]).cnt.val ≤ 56 ∧
      (∀ u < (p.1.val[oi.val]).cnt.val, 0 ≤ ((p.1.val[oi.val]).site.val[u]!).val ∧
        allowedR ((p.1.val[oi.val]).site.val[u]!).val.toNat = true) ∧
      (∀ k : Int, j.val + 2 ≤ k → k < p.2.val →
        0 ≤ winSite s back k ∧ winSite s back k < 131072 ∧ (s.occ.val[(winSite s back k).toNat]!).val = 0 ∧
        (allowedR (winSite s back k).toNat = true →
          ∃ u < (p.1.val[oi.val]).cnt.val, ((p.1.val[oi.val]).site.val[u]!).val = winSite s back k)))
  · rintro ⟨v9, k1⟩ ⟨hoi9, hl9, hfr9, hk1a, hc1, hk1b, hc56, hB, hA⟩
    simp only at hoi9 hl9 hfr9 hk1a hc1 hk1b hc56 hB hA ⊢
    unfold u2rs.search.Search.curtain2_loop.body
    step as ⟨i12, hi12⟩
    by_cases hle : k1 ≤ i12
    · simp only [hle, ite_true]
      have hk1i : k1.val ≤ i.val - 1 := by scalar_tac
      obtain ⟨hw1, hw2⟩ := hwin k1.val hk1a hk1i
      have hnt := hI.nht_rng
      have hnn := hI.n_rng
      have hnh0 := hI.nh_rng
      have hnt0 := hI.nt_rng
      have hp60 : -60 ≤ k1.val ∧ k1.val < 62 := by omega
      let* ⟨pk, hpk⟩ ← pp_spec { s with obs := v9 } k1 hp60
      have hpos := hI.pos_ok k1.val hw1 hw2
      have hpk' : pk = s.pb.val[(60 + k1.val).toNat]! := hpk
      rw [← hpk'] at hpos
      have hpkr : allowedR pk.val.toNat = true ∨ pk.val.toNat = 14368 := by
        rcases hpos.2.2 with e | e
        · right; omega
        · left; exact (halw _ (by omega)).mp e
      have hrng := step_in_range pk.val.toNat d hd hpkr
      have hws : (winSite s back k1.val) = pk.val + back.val := by
        unfold winSite; rw [← hpk']
      step as ⟨s2, hs2⟩
      have hs2v : s2.val = pk.val + back.val := hs2
      have hs2r : 0 ≤ s2.val ∧ s2.val < 131072 := by rw [hs2v, hback]; omega
      have hs2w : s2.val = winSite s back k1.val := by rw [hs2v, hws]
      let* ⟨b2, hb2⟩ ← occupied_spec { s with obs := v9 } s2 hs2r hI.occ_len
      by_cases hb2t : b2 = true
      · simp only [hb2t, ite_true]
        simp only [WP.spec_ok]
        exact ⟨hl9, hfr9, Or.inl rfl⟩
      · simp only [hb2t, Bool.false_eq_true, ite_false]
        let* ⟨b3, hb3⟩ ← is_allowed_spec { s with obs := v9 } s2 hs2r hI.allowed_len
        have hocc0 : (s.occ.val[s2.val.toNat]!).val = 0 := by
          have : ¬ decide ((s.occ.val[s2.val.toNat]!).val ≠ 0) = true := by rw [← hb2]; exact hb2t
          simpa using this
        have hcnt1 : (v9.val[oi.val]).cnt.val + 1 ≤ 56 := by omega
        have hsrow := hB
        by_cases hb3t : b3 = true
        · simp only [hb3t, ite_true]
          have hal : allowedR s2.val.toNat = true := by
            have : decide ((s.allowed.val[s2.val.toNat]!).val ≠ 0) = true := by rw [← hb3]; exact hb3t
            exact (halw _ (by omega)).mp (by simpa using this)
          step as ⟨o, ho⟩
          step as ⟨oo1, ho1, himb1⟩
          obtain ⟨o1, imb1⟩ := oo1
          simp only at ho1 himb1 ⊢
          step as ⟨a20, ha20⟩
          step as ⟨i14, hi14⟩
          have hlen2 : oi.val < (imb1 { cnt := o1.cnt, c1 := o1.c1, cm := o1.cm, site := a20 }).val.length := by
            rw [himb1, alloc.vec.Vec.set_val_eq]; simp; omega
          step as ⟨x, ho2, himb2⟩
          obtain ⟨o2, imb2⟩ := x
          simp only at ho2 himb2 ⊢
          step as ⟨k2, hk2⟩
          subst himb1
          have hX : o2 = { cnt := o1.cnt, c1 := o1.c1, cm := o1.cm, site := a20 } := by
            rw [ho2]; simp [alloc.vec.Vec.set_val_eq]
          have hVv : (imb2 { cnt := i14, c1 := o2.c1, cm := o2.cm, site := o2.site }).val =
              v9.val.set oi.val { cnt := i14, c1 := o1.c1, cm := o1.cm, site := a20 } := by
            rw [himb2]; simp [alloc.vec.Vec.set_val_eq, hX, List.set_set]
          generalize imb2 { cnt := i14, c1 := o2.c1, cm := o2.cm, site := o2.site } = V at hVv ⊢
          have hVl : V.val.length = v9.val.length := by rw [hVv]; simp
          have hVoi : V.val[oi.val]'(by omega) = { cnt := i14, c1 := o1.c1, cm := o1.cm, site := a20 } := by
            simp [hVv]
          have hVo : ∀ o (h : o < V.val.length) (h9 : o < v9.val.length), o ≠ oi.val → V.val[o] = v9.val[o] := by
            intro o h h9 hne
            simp only [hVv]
            rw [List.getElem_set_ne (Ne.symm hne)]
          have ho1c : o.cnt = (v9.val[oi.val]).cnt := by rw [ho]
          have hs1 : o1.site = (v9.val[oi.val]).site := by rw [ho1]
          have hsite : a20.val = (v9.val[oi.val]).site.val.set (v9.val[oi.val]).cnt.val s2 := by
            rw [ha20, Std.Array.set_val_eq, ho1c, hs1]
          have hcl : (v9.val[oi.val]).cnt.val < (v9.val[oi.val]).site.val.length := by simp; omega
          have hoc : o.cnt.val = (v9.val[oi.val]).cnt.val := by rw [ho1c]
          have hcn : (V.val[oi.val]'(by omega)).cnt.val = (v9.val[oi.val]).cnt.val + 1 := by
            rw [hVoi]; simp only []; omega
          refine ⟨⟨by omega, ?_, ?_, by omega, ?_, ?_, ?_, ?_, ?_⟩, by omega⟩
          · rw [hVl]; exact hl9
          · intro o h1 h2 hne
            rw [hVo o h1 (by omega) hne]; exact hfr9 o (by omega) h2 hne
          · rw [hcn]; omega
          · intro _; omega
          · rw [hcn]; omega
          · intro u hu
            rw [hcn] at hu
            have hsv : ((V.val[oi.val]'(by omega)).site.val[u]!) = (a20.val[u]!) := by rw [hVoi]
            rw [hsv, hsite]
            by_cases hue : u = (v9.val[oi.val]).cnt.val
            · rw [hue, gs_self _ _ _ hcl]
              exact ⟨hs2r.1, hal⟩
            · rw [gs_ne _ _ _ _ hue]
              exact hB u (by omega)
          · intro k hk0 hk2
            have hsv : ∀ u : Nat, ((V.val[oi.val]'(by omega)).site.val[u]!) = (a20.val[u]!) := by
              intro u; rw [hVoi]
            by_cases hkk : k < k1.val
            · obtain ⟨hA1, hA2, hA3, hA4⟩ := hA k hk0 hkk
              refine ⟨hA1, hA2, hA3, fun hal' => ?_⟩
              obtain ⟨u, hu, hue⟩ := hA4 hal'
              refine ⟨u, by rw [hcn]; omega, ?_⟩
              rw [hsv, hsite, gs_ne _ _ _ _ (by omega)]
              exact hue
            · have hke : k = k1.val := by omega
              subst hke
              rw [← hs2w]
              refine ⟨hs2r.1, hs2r.2, hocc0, fun _ => ⟨(v9.val[oi.val]).cnt.val, by rw [hcn]; omega, ?_⟩⟩
              rw [hsv, hsite, gs_self _ _ _ hcl]
        · simp only [hb3t, Bool.false_eq_true, ite_false]
          have hnal : ¬ allowedR s2.val.toNat = true := by
            intro hal
            have h1 := (halw _ (by omega)).mpr hal
            have : b3 = true := by rw [hb3]; simpa using h1
            exact hb3t this
          step as ⟨k2, hk2⟩
          try simp only [WP.spec_ok]
          refine ⟨⟨hoi9, hl9, hfr9, by omega, by omega, by omega, hc56, hB, ?_⟩, by omega⟩
          intro k hk0 hk1
          by_cases hkk : k < k1.val
          · exact hA k hk0 hkk
          · have hke : k = k1.val := by omega
            subst hke
            rw [← hs2w]
            refine ⟨hs2r.1, hs2r.2, hocc0, fun hal => absurd hal ?_⟩
            exact hnal
    · simp only [hle, ite_false]
      have hk1ge : i.val ≤ k1.val := by scalar_tac
      have fin : ∀ (V : alloc.vec.Vec u2rs.search.Ob) (hl : V.val.length = v9.val.length)
          (hfo : ∀ o (h1 : o < V.val.length) (h2 : o < v9.val.length), o ≠ oi.val → V.val[o] = v9.val[o])
          (hc : (V.val[oi.val]'(by omega)).cnt = (v9.val[oi.val]).cnt)
          (hs : (V.val[oi.val]'(by omega)).site = (v9.val[oi.val]).site)
          (hmk : 0 < (V.val[oi.val]'(by omega)).cnt.val → MaskOk (V.val[oi.val]'(by omega))) (r : Std.I32),
          (r.val = 0 ∨ r.val = -1) → (r.val = 0 ↔ 0 < (v9.val[oi.val]).cnt.val) →
          (V.val.length = s.obs.val.length ∧
            (∀ o (h1 : o < V.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → V.val[o] = s.obs.val[o]) ∧
            (r.val = 1 ∨ ∃ h : oi.val < V.val.length, CurtOk s j i back V oi r h)) := by
        intro V hl hfo hc hs hmk r hr hr2
        refine ⟨by omega, fun o h1 h2 hne => ?_, Or.inr ⟨by omega, hr, ?_, ?_, hmk, ?_, ?_⟩⟩
        · rw [hfo o h1 (by omega) hne]; exact hfr9 o (by omega) h2 hne
        · rw [hc]; exact hr2
        · rw [hc]; exact hc56
        · intro u hu; rw [hc] at hu; rw [hs]; exact hB u hu
        · intro k hk0 hk2
          obtain ⟨a1, a2, a3, a4⟩ := hA k hk0 (by omega)
          refine ⟨a1, a2, a3, fun hal => ?_⟩
          obtain ⟨u, hu, hue⟩ := a4 hal
          exact ⟨u, by rw [hc]; exact hu, by rw [hs]; exact hue⟩
      step as ⟨o, ho⟩
      by_cases hcz : o.cnt > 0#usize
      · simp only [hcz, ite_true]
        have hoc : o.cnt.val = (v9.val[oi.val]).cnt.val := by rw [ho]
        have hcpos : 0 < (v9.val[oi.val]).cnt.val := by scalar_tac
        step as ⟨oo1, ho1, himb1⟩
        obtain ⟨o1, imb1⟩ := oo1
        simp only at ho1 himb1 ⊢
        subst himb1
        have hvalid : ∀ u < o1.cnt.val, 0 ≤ (o1.site.val[u]!).val ∧ (o1.site.val[u]!).val < 131072 := by
          intro u hu
          rw [ho1] at hu ⊢
          obtain ⟨h1, h2⟩ := hB u hu
          have h2' := h2
          unfold allowedR L42.cx L42.cy L42.cz L42.NS at h2'
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2'
          omega
        let* ⟨o2, ho2c, ho2s, ho2m, _, _, _⟩ ← ob_masks_spec2 o1 (by rw [ho1]; omega) (by rw [ho1]; omega) hvalid
        have hl3 : oi.val < (v9.set oi o2).val.length := by rw [alloc.vec.Vec.set_val_eq]; simp; omega
        step as ⟨o3, ho3⟩
        have hVget : (v9.set oi o2).val[oi.val]'hl3 = o2 := by simp [alloc.vec.Vec.set_val_eq]
        have hc3 : o3.cnt.val = (v9.val[oi.val]).cnt.val := by
          rw [ho3, hVget, ho2c, ho1]
        have hgt : o3.cnt > 0#usize := by scalar_tac
        simp only [hgt, ite_true]
        simp only [WP.spec_ok]
        have hF := fin (v9.set oi o2) (by rw [alloc.vec.Vec.set_val_eq]; simp)
          (by intro o h1 h2 hne; simp [alloc.vec.Vec.set_val_eq, List.getElem_set_ne (Ne.symm hne)])
          (by simp only [hVget]; rw [ho2c, ho1]) (by simp only [hVget]; rw [ho2s, ho1])
          (fun _ => by simp only [hVget]; exact ho2m) 0#i32 (Or.inl rfl)
          (by simp; omega)
        exact hF
      · simp only [hcz, ite_false]
        have hoc : o.cnt.val = (v9.val[oi.val]).cnt.val := by rw [ho]
        have hc0 : (v9.val[oi.val]).cnt.val = 0 := by scalar_tac
        step as ⟨o3, ho3⟩
        have hc3 : o3.cnt.val = 0 := by rw [ho3]; exact hc0
        have hngt : ¬ o3.cnt > 0#usize := by scalar_tac
        simp only [hngt, ite_false]
        simp only [WP.spec_ok]
        exact fin v9 rfl (fun _ _ _ _ => rfl) rfl rfl (fun h => by omega) (-1)#i32 (Or.inr rfl) (by simp; omega)
  · simp only
    refine ⟨by omega, hvl, hvo, by omega, by omega, fun h => by omega, by omega, fun u hu => by omega, fun k1 h1 h2 => by omega⟩

theorem curtain2_spec {s : Srch} (hI : Inv s) (j i back : Std.I32) (oi : Std.Usize)
    (hoi : oi.val < s.obs.val.length) (hj : -64 ≤ j.val ∧ j.val ≤ 64) (hi : -64 ≤ i.val ∧ i.val ≤ 64)
    (hlen : i.val - j.val ≤ 58) (d : Nat) (hd : d < 6) (hback : back.val = Geometry.delta d)
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hwin : ∀ k : Int, j.val + 2 ≤ k → k ≤ i.val - 1 → -s.nt.val ≤ k ∧ k ≤ s.nh.val) :
    u2rs.search.Search.curtain2 s j i back oi ⦃ p => ∃ v' : alloc.vec.Vec u2rs.search.Ob,
      p.2 = { s with obs := v' } ∧ v'.val.length = s.obs.val.length ∧
      (∀ o (h1 : o < v'.val.length) (h2 : o < s.obs.val.length), o ≠ oi.val → v'.val[o] = s.obs.val[o]) ∧
      (p.1.val = 1 ∨ ∃ h : oi.val < v'.val.length, CurtOk s j i back v' oi p.1 h) ⦄ := by
  unfold u2rs.search.Search.curtain2
  let* ⟨o, imb, ho, himb⟩ ← alloc.vec.Vec.index_mut_usize_spec s.obs oi
  step as ⟨k, hk⟩
  have hvl : (imb { cnt := 0#usize, c1 := o.c1, cm := o.cm, site := o.site }).val.length = s.obs.val.length := by
    rw [himb, alloc.vec.Vec.set_val_eq]; simp
  have hvo : ∀ o' (h1 : o' < (imb { cnt := 0#usize, c1 := o.c1, cm := o.cm, site := o.site }).val.length)
      (h2 : o' < s.obs.val.length), o' ≠ oi.val →
      (imb { cnt := 0#usize, c1 := o.c1, cm := o.cm, site := o.site }).val[o'] = s.obs.val[o'] := by
    intro o' h1 h2 hne
    simp [himb, alloc.vec.Vec.set_val_eq, List.getElem_set_ne (Ne.symm hne)]
  have hv0 : ((imb { cnt := 0#usize, c1 := o.c1, cm := o.cm, site := o.site }).val[oi.val]'(by omega)).cnt.val = 0 := by
    simp [himb, alloc.vec.Vec.set_val_eq]
  have H := c2loop_spec hI j i back oi hoi hj hi hlen d hd hback halw hwin _ hvl hvo hv0 k hk
  unfold c2loop at H
  refine WP.spec_bind H ?_
  rintro ⟨x, v1⟩ ⟨v', hv', hl', hfr', hpost⟩
  simp only at hv'
  subst hv'
  exact (WP.spec_ok _).mpr ⟨_, rfl, hl', hfr', hpost⟩

end U2rs
