import U2rs.Proofs.Face.Crank
/-! # `-cycleaf`: `cyc_ok` on the full representative word

`cyc_ok_spec`: on a state whose closed polygon (`pos`, `dirs`, `occ`) is a word with `FaceWord w`, the translated
`cyc_ok` terminates without error and returns `true`, for every option set. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Face

/-- the Rust state `s` holds the closed polygon of `w` (as `leaf` sets it up) -/
structure FullNode (s : Srch) (w : List Nat) : Prop where
  hn : s.c.n.val = w.length
  pos : ∀ i, i < w.length → (s.pos.val[i]!).val = (Pv w i : Int)
  dirs : ∀ i, i < w.length → (s.dirs.val[i]!).val = (dir w i : Int)
  occ_len : s.occ.val.length = 131072
  occ_vtx : ∀ i, i < w.length → (s.occ.val[Pv w i]!).val ≠ 0

theorem FullNode.pos_at {s : Srch} {w : List Nat} (h : FullNode s w) (i : Nat) (hi : i < w.length)
    (h58 : i < s.pos.val.length) : (s.pos.val[i]'h58).val = (Pv w i : Int) := by
  rw [← gb _ _ h58]; exact h.pos i hi

theorem FullNode.dir_at {s : Srch} {w : List Nat} (h : FullNode s w) (i : Nat) (hi : i < w.length)
    (h57 : i < s.dirs.val.length) : (s.dirs.val[i]'h57).val = (dir w i : Int) := by
  rw [← gb _ _ h57]; exact h.dirs i hi

/-- reading `pos[i]` -/
theorem pos_index {s : Srch} {w : List Nat} (hw : FaceWord w) (h : FullNode s w) (i : Std.Usize)
    (hi : i.val < w.length) :
    Array.index_usize s.pos i ⦃ r => r.val = (Pv w i.val : Int) ⦄ := by
  have h48 := hw.len48
  have hl : i.val < s.pos.val.length := by
    have : s.pos.val.length = 58 := by have := s.pos.property; simpa using this
    omega
  apply WP.spec_mono (Array.index_usize_spec s.pos i (by rw [Std.Array.length]; exact hl))
  intro r hr
  rw [hr]; exact h.pos_at _ hi hl

theorem dirs_index {s : Srch} {w : List Nat} (hw : FaceWord w) (h : FullNode s w) (i : Std.Usize)
    (hi : i.val < w.length) :
    Array.index_usize s.dirs i ⦃ r => r.val = (dir w i.val : Int) ⦄ := by
  have h48 := hw.len48
  have hl : i.val < s.dirs.val.length := by
    have : s.dirs.val.length = 57 := by have := s.dirs.property; simpa using this
    omega
  apply WP.spec_mono (Array.index_usize_spec s.dirs i (by rw [Std.Array.length]; exact hl))
  intro r hr
  rw [hr]; exact h.dir_at _ hi hl

theorem nu_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (h : FullNode s w) :
    lift (IScalar.hcast .Usize s.c.n) ⦃ y => y.val = w.length ⦄ := by
  apply WP.spec_mono (hcast_usize s.c.n (by have := h.hn; omega))
  intro y hy
  have := h.hn; omega

/-! ## Faces -/

/-- all vertices lie between `lo` and `hi` on axis `A` -/
def Within (w : List Nat) (A : Nat) (lo hi : Int) : Prop :=
  ∀ k, k < w.length → lo ≤ crd A (vtx w k) ∧ crd A (vtx w k) ≤ hi

theorem cyc_range_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (a : Std.I32)
    (ha : 0 ≤ a.val) (ha3 : a.val < 3) :
    u2rs.search.Search.cyc_range s a ⦃ p => Within w a.val.toNat p.1.val p.2.val ⦄ := by
  have h48 := hw.len48
  unfold u2rs.search.Search.cyc_range
  refine WP.spec_bind (nu_spec hw hN) ?_
  intro nu hnu
  unfold u2rs.search.Search.cyc_range_loop
  apply loop.spec_decr_nat (fun q : Std.I32 × Std.I32 × Std.Usize => w.length - q.2.2.val)
    (fun q => q.2.2.val ≤ w.length ∧ ∀ k, k < q.2.2.val →
      q.1.val ≤ crd a.val.toNat (vtx w k) ∧ crd a.val.toNat (vtx w k) ≤ q.2.1.val)
  · rintro ⟨lo, hi, i⟩ ⟨hi_le, hin⟩
    simp only at hi_le hin ⊢
    unfold u2rs.search.Search.cyc_range_loop.body
    by_cases hlt : i < nu
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have : ¬ i.val < nu.val := by scalar_tac
      exact fun k hk => hin k (by omega)
    simp only [hlt, ite_true]
    have hiv : i.val < w.length := by
      have : i.val < nu.val := by scalar_tac
      omega
    refine WP.spec_bind (pos_index hw hN i hiv) ?_
    intro p hp
    refine WP.spec_bind (coord_spec hw (Nat.le_of_lt hiv) a p ha ha3 hp) ?_
    intro c hc
    have hmin : (if c < lo then ok c else ok lo : Result Std.I32) ⦃ x => x.val ≤ lo.val ∧ x.val ≤ c.val ⦄ := by
      split
      · rename_i h
        have : c.val < lo.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨by omega, Int.le_refl _⟩
      · rename_i h
        have : ¬ c.val < lo.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨Int.le_refl _, by omega⟩
    have hmax : (if c > hi then ok c else ok hi : Result Std.I32) ⦃ x => hi.val ≤ x.val ∧ c.val ≤ x.val ⦄ := by
      split
      · rename_i h
        have : hi.val < c.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨by omega, Int.le_refl _⟩
      · rename_i h
        have : ¬ hi.val < c.val := by scalar_tac
        exact (WP.spec_ok _).2 ⟨Int.le_refl _, by omega⟩
    refine WP.spec_bind hmin ?_
    intro lo1 hlo1
    refine WP.spec_bind hmax ?_
    intro hi1 hhi1
    step as ⟨i2, hi2⟩
    refine ⟨by omega, fun k hk => ?_, by omega⟩
    by_cases hki : k = i.val
    · subst hki; rw [← hc]; exact ⟨hlo1.2, hhi1.2⟩
    · have := hin k (by omega)
      exact ⟨Int.le_trans hlo1.1 this.1, Int.le_trans this.2 hhi1.1⟩
  · simp only
    exact ⟨by simp, fun k hk => by simp at hk⟩

set_option maxHeartbeats 2000000 in
/-- the run of one start vertex never fails -/
theorem cyc_run_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (a : Std.I32)
    (i : Std.Usize) (lo hi : Std.I32) (ha : 0 ≤ a.val) (ha3 : a.val < 3) (hi0 : i.val < w.length)
    (hwi : Within w a.val.toNat lo.val hi.val) :
    u2rs.search.Search.cyc_run s a i lo hi ⦃ r => r = true ⦄ := by
  have h48 := hw.len48
  have h4 := hw.len4
  have hN0 : 0 < w.length := by omega
  have hA : a.val.toNat < 3 := by omega
  unfold u2rs.search.Search.cyc_run
  refine WP.spec_bind (nu_spec hw hN) ?_
  intro nu hnu
  refine WP.spec_bind (pos_index hw hN i hi0) ?_
  intro p hp
  refine WP.spec_bind (coord_spec hw (Nat.le_of_lt hi0) a p ha ha3 hp) ?_
  intro c hc
  unfold u2rs.search.Search.cyc_run_loop
  apply loop.spec_decr_nat
    (fun q : Bool × Std.Usize × Bool => 2 * (w.length - q.2.1.val) + (if q.2.2 then 0 else 1))
    (fun q => q.1 = true ∧ q.2.1.val ≤ w.length ∧
      ∀ m, m < q.2.1.val → crd a.val.toNat (vtx w ((i.val + m) % w.length)) = c.val)
  · rintro ⟨okv, l, stop⟩ ⟨hok, hl, hrun⟩
    simp only at hok hl hrun ⊢
    subst hok
    unfold u2rs.search.Search.cyc_run_loop.body
    by_cases hlt : l < nu
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
    simp only [hlt, ite_true]
    have hlv : l.val < w.length := by
      have : l.val < nu.val := by scalar_tac
      omega
    by_cases hstop : stop = true
    · simp only [hstop, ite_true, WP.spec_ok]
    simp only [hstop, Bool.false_eq_true, ite_false]
    have hstopf : stop = false := by simpa using hstop
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = (i.val + l.val) % w.length := by rw [hi2, hi1, hnu]
    have hj : i2.val < w.length := by rw [hi2v]; exact Nat.mod_lt _ hN0
    refine WP.spec_bind (pos_index hw hN i2 hj) ?_
    intro q hq
    refine WP.spec_bind (coord_spec hw (Nat.le_of_lt hj) a q ha ha3 hq) ?_
    intro i3 hi3
    by_cases hne : i3 != c
    · simp only [hne, ite_true, WP.spec_ok]
      exact ⟨trivial, hl, hrun, by simp [hstopf]⟩
    simp only [hne, Bool.false_eq_true, ite_false]
    have heq : i3.val = c.val := by simpa using hne
    have hrun' : ∀ m, m ≤ l.val → crd a.val.toNat (vtx w ((i.val + m) % w.length)) = c.val := by
      intro m hm
      by_cases hml : m = l.val
      · subst hml; rw [← hi2v, ← hi3]; exact heq
      · exact hrun m (by omega)
    step as ⟨i4, hi4⟩
    have hi4v : i4.val = (l.val : Int) := by
      rw [hi4, Std.UScalar.hcast_val_eq]
      simp only [IScalarTy.I32_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    refine WP.spec_bind (pos_index hw hN i hi0) ?_
    intro i5 hi5
    refine WP.spec_bind (mdist_vtx_spec hw (Nat.le_of_lt hi0) (Nat.le_of_lt hj) i5 q hi5 hq) ?_
    intro i6 hi6
    have hb : (L42.Face.l1 (vtx w i.val) (vtx w i2.val) : Int) ≤ 200 := by
      have v1 := hw.vb (Nat.le_of_lt hi0)
      have v2 := hw.vb (Nat.le_of_lt hj)
      unfold VB at v1 v2
      unfold L42.Face.l1
      omega
    step as ⟨i7, hi7⟩
    by_cases h4' : i7 >= 4#i32
    swap
    · simp only [h4', ite_false]
      step as ⟨l1, hl1⟩
      refine ⟨by omega, fun m hm => hrun' m (by omega), ?_⟩
      simp [hstopf] <;> omega
    simp only [h4', ite_true]
    have hd : 4 + L42.Face.l1 (vtx w i.val) (vtx w ((i.val + l.val) % w.length)) ≤ l.val := by
      have : 4 ≤ i7.val := by scalar_tac
      rw [← hi2v]; omega
    obtain ⟨⟨klo, hklo, hlo⟩, ⟨khi, hkhi, hhi⟩⟩ := cyc_face hw hA hi0 hlv c.val hrun' hd
    have hlo' : lo.val ≤ c.val - 1 := by have := (hwi klo hklo).1; omega
    have hhi' : c.val + 1 ≤ hi.val := by have := (hwi khi hkhi).2; omega
    have hcb : -100 ≤ c.val ∧ c.val ≤ 100 := by
      have v := hw.vb (Nat.le_of_lt hi0)
      unfold VB at v
      rw [hc]; unfold crd; split_ifs <;> omega
    have hok2 : (if a = 2#i32 then do
          let i8 ← u2rs.cfg.ORG
          let i9 ← u2rs.cfg.cz i8
          if c = i9 then ok false else ok true
        else ok true : Result Bool) ⦃ x => x = true ⦄ := by
      split
      · rename_i h2
        have ha2 : a.val = 2 := by rw [h2]; rfl
        let* ⟨i8, hi8⟩ ← ORG_spec
        let* ⟨i9, hi9, _⟩ ← Geometry.cz_spec i8 (by omega) (by omega)
        have hz : i9.val = 0 := by rw [hi9, hi8]; rfl
        split
        · rename_i h3
          exfalso
          have hc0 : c.val = 0 := by rw [h3]; exact hz
          have hv := hw.vb (Nat.le_of_lt hklo)
          unfold VB at hv
          have : crd a.val.toNat (vtx w klo) = (vtx w klo).z := by rw [ha2]; simp [crd]
          omega
        · simp
      · simp
    refine WP.spec_bind hok2 ?_
    intro ok2 hok2v
    subst hok2v
    by_cases hp4 : s.c.plane4 = true
    swap
    · simp only [hp4, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨trivial, hl, hrun, by simp [hstopf]⟩
    simp only [hp4, ite_true]
    step as ⟨i8, hi8⟩
    have g1 : lo <= i8 := (IScalar.le_equiv _ _).2 (by omega)
    simp only [g1, ite_true]
    step as ⟨i9, hi9⟩
    have g2 : hi >= i9 := (IScalar.le_equiv _ _).2 (by omega)
    simp only [g2, ite_true, WP.spec_ok]
    exact ⟨trivial, hl, hrun, by simp [hstopf]⟩
  · simp only
    refine ⟨trivial, by simp; omega, fun m hm => ?_⟩
    have : m = 0 := by simp at hm; omega
    subst this
    rw [Nat.add_zero, Nat.mod_eq_of_lt hi0, hc]

theorem cyc_faces_loop {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (a : Std.I32)
    (nu : Std.Usize) (lo hi : Std.I32) (ha : 0 ≤ a.val) (ha3 : a.val < 3) (hnu : nu.val = w.length)
    (hwi : Within w a.val.toNat lo.val hi.val) :
    u2rs.search.Search.cyc_faces_axis_loop s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr a nu lo hi true 0#usize ⦃ r => r = true ⦄ := by
  have h48 := hw.len48
  unfold u2rs.search.Search.cyc_faces_axis_loop
  apply loop.spec_decr_nat (fun q : Bool × Std.Usize => w.length - q.2.val)
    (fun q => q.1 = true ∧ q.2.val ≤ w.length)
  · rintro ⟨okv, i⟩ ⟨hok, hi_le⟩
    simp only at hok hi_le ⊢
    subst hok
    unfold u2rs.search.Search.cyc_faces_axis_loop.body
    by_cases hlt : i < nu
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
    simp only [hlt, ite_true]
    have hiv : i.val < w.length := by
      have : i.val < nu.val := by scalar_tac
      omega
    refine WP.spec_bind (cyc_run_spec hw hN a i lo hi ha ha3 hiv hwi) ?_
    intro ok2 h2
    step as ⟨i2, hi2⟩
    exact ⟨h2, by omega, by omega⟩
  · simp

theorem cyc_faces_axis_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (a : Std.I32)
    (ha : 0 ≤ a.val) (ha3 : a.val < 3) : u2rs.search.Search.cyc_faces_axis s a ⦃ r => r = true ⦄ := by
  unfold u2rs.search.Search.cyc_faces_axis
  refine WP.spec_bind (nu_spec hw hN) ?_
  intro nu hnu
  refine WP.spec_bind (cyc_range_spec hw hN a ha ha3) ?_
  rintro ⟨lo, hi⟩ h
  exact cyc_faces_loop hw hN a nu lo hi ha ha3 hnu h

/-! ## Crankshafts -/

set_option maxHeartbeats 1000000 in
theorem crank_hit_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (i k : Std.Usize)
    (b c : Std.I32) (h : Hat w i.val k.val b.val.toNat) (hb0 : 0 ≤ b.val) (hc0 : 0 ≤ c.val) (hc : c.val < 4)
    (hcb : axis c.val.toNat ≠ axis b.val.toNat) :
    u2rs.search.Search.crank_hit s i b c k ⦃ r => r = true ⦄ := by
  have h48 := hw.len48
  have hkN := h.hk2
  have hb4 := h.hb
  have hc4 : c.val.toNat < 4 := by omega
  obtain ⟨t0, ht0, p0, hp0, hcell0⟩ := h.hit hw hc4 hcb
  unfold u2rs.search.Search.crank_hit u2rs.search.Search.crank_hit_loop
  apply loop.spec_decr_nat (fun q : Bool × Std.Usize => k.val + 1 - q.2.val)
    (fun q => q.2.val ≤ k.val + 1 ∧
      (q.1 = false → ∀ t', t' < q.2.val → (s.occ.val[pk (hcell w i.val b.val.toNat c.val.toNat t')]!).val = 0))
  · rintro ⟨hit, t⟩ ⟨htk, hseen⟩
    simp only at htk hseen ⊢
    have found : k.val < t.val → hit = true := by
      intro hlt
      cases hit with
      | true => rfl
      | false =>
        have := hseen rfl t0 (by omega)
        have e : pk (hcell w i.val b.val.toNat c.val.toNat t0) = Pv w p0 := by unfold Pv; rw [hcell0]
        rw [e] at this
        exact absurd this (hN.occ_vtx p0 hp0)
    unfold u2rs.search.Search.crank_hit_loop.body
    by_cases hle : t <= k
    swap
    · simp only [hle, ite_false, WP.spec_ok]
      exact found (by scalar_tac)
    simp only [hle, ite_true]
    have htn : t.val ≤ k.val := by scalar_tac
    by_cases hh : hit = true
    · simp only [hh, ite_true, WP.spec_ok]
    have hhf : hit = false := by simpa using hh
    subst hhf
    simp only [Bool.false_eq_true, ite_false]
    refine WP.spec_bind (pos_index hw hN i h.hi) ?_
    intro i1 hi1
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = (t.val : Int) := by
      rw [hi2, Std.UScalar.hcast_val_eq]
      simp only [IScalarTy.I32_numBits_eq]
      rw [Int.bmod_eq_of_le (by omega) (by omega)]
    let* ⟨i3, hi3⟩ ← hcast_usize b hb0
    step as ⟨i4, hi4⟩
    have hi4' : i4.val = Geometry.delta b.val.toNat := by rw [hi4]; congr 1; omega
    have hdb : -64 ≤ Geometry.delta b.val.toNat ∧ Geometry.delta b.val.toNat ≤ 64 := by
      have : b.val.toNat = 0 ∨ b.val.toNat = 1 ∨ b.val.toNat = 2 ∨ b.val.toNat = 3 := by omega
      rcases this with e | e | e | e <;> rw [e] <;> decide
    have hdc : -64 ≤ Geometry.delta c.val.toNat ∧ Geometry.delta c.val.toNat ≤ 64 := by
      have : c.val.toNat = 0 ∨ c.val.toNat = 1 ∨ c.val.toNat = 2 ∨ c.val.toNat = 3 := by omega
      rcases this with e | e | e | e <;> rw [e] <;> decide
    have hmul : -4000 ≤ i2.val * i4.val ∧ i2.val * i4.val ≤ 4000 := by
      have h1 : i2.val ≤ 46 := by omega
      have h0 : 0 ≤ i2.val := by omega
      rw [hi4']
      constructor <;> nlinarith [hdb.1, hdb.2]
    step as ⟨i5, hi5⟩
    have hbr := hw.Pv_lt (Nat.le_of_lt h.hi)
    step as ⟨i6, hi6⟩
    let* ⟨i7, hi7⟩ ← hcast_usize c hc0
    step as ⟨i8, hi8⟩
    have hi8' : i8.val = Geometry.delta c.val.toNat := by rw [hi8]; congr 1; omega
    step as ⟨i9, hi9⟩
    have hinB := h.cell_inB hw hc4 htn
    have hs2v : i9.val = (pk (hcell w i.val b.val.toNat c.val.toNat t.val) : Int) := by
      rw [cell_pk hw h hc4 htn, hi9, hi6, hi5, hi1, hi2v, hi4', hi8']
    have hlt := pk_lt hinB
    have hr : 0 ≤ i9.val ∧ i9.val < 131072 := by omega
    have hn : i9.val.toNat = pk (hcell w i.val b.val.toNat c.val.toNat t.val) := by omega
    refine WP.spec_bind (occupied_spec _ i9 hr hN.occ_len) ?_
    intro b1 hb1
    have next : ∀ hit1 : Bool, (hit1 = false → (s.occ.val[i9.val.toNat]!).val = 0) →
        ∀ t1 : Std.Usize, t1.val = t.val + 1 → t1.val ≤ k.val + 1 ∧
          (hit1 = false → ∀ t', t' < t1.val →
            (s.occ.val[pk (hcell w i.val b.val.toNat c.val.toNat t')]!).val = 0) ∧
          k.val + 1 - t1.val < k.val + 1 - t.val := by
      intro hit1 h1 t1 ht1
      refine ⟨by omega, fun e t' ht' => ?_, by omega⟩
      by_cases htt : t' = t.val
      · subst htt; rw [← hn]; exact h1 e
      · exact hseen rfl t' (by omega)
    by_cases hocc : (s.occ.val[i9.val.toNat]!).val ≠ 0
    · have : b1 = true := by rw [hb1]; exact decide_eq_true hocc
      simp only [this, ite_true, bind_ok]
      step as ⟨t1, ht1⟩
      exact next true (by simp) t1 ht1
    · have : b1 = false := by rw [hb1]; exact decide_eq_false hocc
      simp only [this, Bool.false_eq_true, ite_false, bind_ok]
      step as ⟨t1, ht1⟩
      obtain ⟨x, y, z⟩ := next false (fun _ => by simpa using hocc) t1 ht1
      exact ⟨x, fun _ => y rfl, z⟩
  · simp only
    exact ⟨by simp, fun _ t' ht' => by simp at ht'⟩

theorem cyc_crank_loop {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (i k : Std.Usize)
    (b : Std.I32) (h : Hat w i.val k.val b.val.toNat) (hb0 : 0 ≤ b.val) :
    u2rs.search.Search.cyc_crank_at_loop1 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr i true b k 0#i32 ⦃ r => r = true ⦄ := by
  unfold u2rs.search.Search.cyc_crank_at_loop1
  apply loop.spec_decr_nat (fun q : Bool × Std.I32 => (4 - q.2.val).toNat)
    (fun q => q.1 = true ∧ 0 ≤ q.2.val ∧ q.2.val ≤ 4)
  · rintro ⟨okv, c⟩ ⟨hok, hc0, hc4⟩
    simp only at hok hc0 hc4 ⊢
    subst hok
    unfold u2rs.search.Search.cyc_crank_at_loop1.body
    by_cases hlt : c < 4#i32
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
    simp only [hlt, ite_true]
    have hlt' : c.val < 4 := by scalar_tac
    let* ⟨j1, hj1⟩ ← shr1_spec c hc0
    let* ⟨j2, hj2⟩ ← shr1_spec b hb0
    by_cases hne : j1 != j2
    swap
    · simp only [hne, Bool.false_eq_true, ite_false, bind_ok]
      step as ⟨c1, hc1⟩
      exact ⟨by omega, by omega, by omega⟩
    simp only [hne, ite_true]
    have hax : j1.val ≠ j2.val := by
      intro e
      have : j1 = j2 := Std.IScalar.eq_of_val_eq e
      simp [this] at hne
    have hcb : axis c.val.toNat ≠ axis b.val.toNat := by unfold axis; omega
    refine WP.spec_bind (crank_hit_spec hw hN i k b c h hb0 hc0 hlt' hcb) ?_
    intro ok2 h2
    step as ⟨c1, hc1⟩
    exact ⟨h2, by omega, by omega, by omega⟩
  · simp

set_option maxHeartbeats 1000000 in
theorem cyc_crank_at_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (i : Std.Usize)
    (hi0 : i.val < w.length) : u2rs.search.Search.cyc_crank_at s i ⦃ r => r = true ⦄ := by
  have h48 := hw.len48
  have h4 := hw.len4
  have hN0 : 0 < w.length := by omega
  unfold u2rs.search.Search.cyc_crank_at
  refine WP.spec_bind (nu_spec hw hN) ?_
  intro nu hnu
  refine WP.spec_bind (dirs_index hw hN i hi0) ?_
  intro i1 hi1
  by_cases h14 : i1 = 4#i32
  swap
  · simp only [h14, ite_false, WP.spec_ok]
  simp only [h14, ite_true]
  have hu : dir w i.val = 4 := by
    have : i1.val = 4 := by rw [h14]; rfl
    omega
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have hi3v : i3.val = (i.val + 1) % w.length := by rw [hi3, hi2, hnu]
  have h3 : i3.val < w.length := by rw [hi3v]; exact Nat.mod_lt _ hN0
  refine WP.spec_bind (dirs_index hw hN i3 h3) ?_
  intro b hb
  by_cases hb4 : b < 4#i32
  swap
  · simp only [hb4, ite_false, WP.spec_ok]
  simp only [hb4, ite_true]
  have hb4' : b.val < 4 := by scalar_tac
  have hb0 : 0 ≤ b.val := by omega
  -- the run of letters `b`
  have scan : u2rs.search.Search.cyc_crank_at_loop0 s.dirs i nu b 0#usize ⦃ k =>
      k.val ≤ w.length - 1 ∧ (∀ m, m < k.val → dir w ((i.val + 1 + m) % w.length) = b.val.toNat) ∧
      (dir w ((i.val + 1 + k.val) % w.length) : Int) ≠ b.val ⦄ := by
    unfold u2rs.search.Search.cyc_crank_at_loop0
    apply loop.spec_decr_nat (fun k : Std.Usize => w.length - k.val)
      (fun k => k.val ≤ w.length - 1 ∧ ∀ m, m < k.val → dir w ((i.val + 1 + m) % w.length) = b.val.toNat)
    · intro k ⟨hk, hall⟩
      unfold u2rs.search.Search.cyc_crank_at_loop0.body
      step as ⟨j1, hj1⟩
      step as ⟨j2, hj2⟩
      step as ⟨j3, hj3⟩
      have hj3v : j3.val = (i.val + 1 + k.val) % w.length := by rw [hj3, hj2, hj1, hnu]
      have h3' : j3.val < w.length := by rw [hj3v]; exact Nat.mod_lt _ hN0
      refine WP.spec_bind (dirs_index hw hN j3 h3') ?_
      intro i4 hi4
      by_cases heq : i4 = b
      swap
      · simp only [heq, ite_false, WP.spec_ok]
        refine ⟨hk, hall, fun e => heq (Std.IScalar.eq_of_val_eq ?_)⟩
        rw [hi4, hj3v]; exact e
      simp only [heq, ite_true]
      have hd : dir w ((i.val + 1 + k.val) % w.length) = b.val.toNat := by
        have : i4.val = b.val := by rw [heq]
        rw [hj3v] at hi4; omega
      have hk1 : k.val + 1 ≤ w.length - 1 := by
        apply Nat.le_of_not_lt
        intro hc
        have e : i.val + 1 + k.val = i.val + w.length := by omega
        rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hi0, hu] at hd
        omega
      step as ⟨k1, hk1'⟩
      refine ⟨by omega, fun m hm => ?_, by omega⟩
      by_cases hmk : m = k.val
      · subst hmk; exact hd
      · exact hall m (by omega)
    · exact ⟨by simp, fun m hm => by simp at hm⟩
  refine WP.spec_bind scan ?_
  rintro k ⟨hk, hall, hstop⟩
  have hk1 : 1 ≤ k.val := by
    apply Nat.le_of_not_lt
    intro hc
    have e : k.val = 0 := by omega
    rw [e, Nat.add_zero, ← hi3v] at hstop
    exact hstop hb.symm
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  have hi6v : i6.val = (i.val + 1 + k.val) % w.length := by rw [hi6, hi5, hi4, hnu]
  have h6 : i6.val < w.length := by rw [hi6v]; exact Nat.mod_lt _ hN0
  refine WP.spec_bind (dirs_index hw hN i6 h6) ?_
  intro i7 hi7
  by_cases h75 : i7 = 5#i32
  swap
  · simp only [h75, ite_false, WP.spec_ok]
  simp only [h75, ite_true]
  have hd5 : dir w ((i.val + 1 + k.val) % w.length) = 5 := by
    have : i7.val = 5 := by rw [h75]; rfl
    rw [hi6v] at hi7; omega
  have hk2 : k.val + 2 ≤ w.length := by
    apply Nat.le_of_not_lt
    intro hc
    have e : i.val + 1 + k.val = i.val + w.length := by omega
    rw [e, Nat.add_mod_right, Nat.mod_eq_of_lt hi0, hu] at hd5
    omega
  have hat : Hat w i.val k.val b.val.toNat := by
    refine ⟨hi0, hk1, hk2, by omega, hu, fun t ht1 ht2 => ?_, ?_⟩
    · have := hall (t - 1) (by omega)
      rwa [show i.val + 1 + (t - 1) = i.val + t by omega] at this
    · rwa [show i.val + k.val + 1 = i.val + 1 + k.val by omega]
  exact cyc_crank_loop hw hN i k b hat hb0

/-! ## `cyc_ok` -/

theorem ok_loop0 {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) :
    u2rs.search.Search.cyc_ok_loop0 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr true 0#i32 ⦃ r => r = true ⦄ := by
  unfold u2rs.search.Search.cyc_ok_loop0
  apply loop.spec_decr_nat (fun q : Bool × Std.I32 => (3 - q.2.val).toNat)
    (fun q => q.1 = true ∧ 0 ≤ q.2.val ∧ q.2.val ≤ 3)
  · rintro ⟨okv, a⟩ ⟨hok, ha0, ha3⟩
    simp only at hok ha0 ha3 ⊢
    subst hok
    unfold u2rs.search.Search.cyc_ok_loop0.body
    by_cases hlt : a < 3#i32
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
    simp only [hlt, ite_true]
    have hlt' : a.val < 3 := by scalar_tac
    refine WP.spec_bind (cyc_faces_axis_spec hw hN a ha0 hlt') ?_
    intro ok2 h2
    step as ⟨a1, ha1⟩
    exact ⟨h2, by omega, by omega, by omega⟩
  · simp

theorem ok_loop1 {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) (nu : Std.Usize)
    (hnu : nu.val = w.length) :
    u2rs.search.Search.cyc_ok_loop1 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr nu true 0#usize ⦃ r => r = true ⦄ := by
  have h48 := hw.len48
  unfold u2rs.search.Search.cyc_ok_loop1
  apply loop.spec_decr_nat (fun q : Bool × Std.Usize => w.length - q.2.val)
    (fun q => q.1 = true ∧ q.2.val ≤ w.length)
  · rintro ⟨okv, i⟩ ⟨hok, hi_le⟩
    simp only at hok hi_le ⊢
    subst hok
    unfold u2rs.search.Search.cyc_ok_loop1.body
    by_cases hlt : i < nu
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
    simp only [hlt, ite_true]
    have hiv : i.val < w.length := by
      have : i.val < nu.val := by scalar_tac
      omega
    refine WP.spec_bind (cyc_crank_at_spec hw hN i hiv) ?_
    intro ok2 h2
    step as ⟨i2, hi2⟩
    exact ⟨h2, by omega, by omega⟩
  · simp

theorem ok_loop2_eq : u2rs.search.Search.cyc_ok_loop2 = u2rs.search.Search.cyc_ok_loop0 := rfl
theorem ok_loop3_eq : u2rs.search.Search.cyc_ok_loop3 = u2rs.search.Search.cyc_ok_loop1 := rfl
theorem ok_loop4_eq : u2rs.search.Search.cyc_ok_loop4 = u2rs.search.Search.cyc_ok_loop1 := rfl

/-- **`cyc_ok` accepts the full representative word.** -/
theorem cyc_ok_spec {s : Srch} {w : List Nat} (hw : FaceWord w) (hN : FullNode s w) :
    u2rs.search.Search.cyc_ok s ⦃ r => r = true ⦄ := by
  unfold u2rs.search.Search.cyc_ok
  refine WP.spec_bind (nu_spec hw hN) ?_
  intro nu hnu
  have l0 := ok_loop0 hw hN
  have l1 := ok_loop1 hw hN nu hnu
  by_cases hf : s.c.face = true
  · simp only [hf, ite_true]
    simp only [hf] at l0 l1
    refine WP.spec_bind l0 ?_
    intro ok1 h1
    subst h1
    simp only [ite_true]
    by_cases hc : s.c.crank = true
    · simp only [hc, ite_true]
      simp only [hc] at l1
      exact l1
    · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
  simp only [hf, Bool.false_eq_true, ite_false]
  have hf' : s.c.face = false := by simpa using hf
  simp only [hf'] at l0 l1
  by_cases hp : s.c.plane4 = true
  · simp only [hp, ite_true]
    simp only [hp] at l0 l1
    rw [ok_loop2_eq, ok_loop3_eq]
    refine WP.spec_bind l0 ?_
    intro ok1 h1
    subst h1
    simp only [ite_true]
    by_cases hc : s.c.crank = true
    · simp only [hc, ite_true]
      simp only [hc] at l1
      exact l1
    · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
  · simp only [hp, Bool.false_eq_true, ite_false]
    have hp' : s.c.plane4 = false := by simpa using hp
    simp only [hp'] at l1
    by_cases hc : s.c.crank = true
    · simp only [hc, ite_true]
      simp only [hc] at l1
      rw [ok_loop4_eq]
      exact l1
    · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]

end U2rs.Face
