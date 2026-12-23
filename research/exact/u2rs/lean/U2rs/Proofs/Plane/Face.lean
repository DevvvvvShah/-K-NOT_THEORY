import U2rs.Proofs.Plane.StairSound
import L42.Face.Arc
/-! # `face_check` / `step_face` (`-face`, `-plane4`)

`RunAt s kn dir a` is the run that `face_check` looks for: the chain stays at the level of the new vertex
`pb[60 + kn]` of axis a for l steps back from it, and l is at least 4 more than the distance of the ends.
`Plane4OK` is the conclusion of F2 (`Lean42.MathPath.plane4`): a plane holding such an arc has vertices strictly
on both sides. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

def posN (s : Srch) (k : Int) : Nat := (s.pb.val[(60 + k).toNat]!).val.toNat

structure RunAt (s : Srch) (kn dir : Int) (a : Nat) (l : Nat) : Prop where
  far : (4 : Int) ≤ l - (L42.mdist (posN s (kn - dir * l)) (posN s kn) : Int)
  rng : -s.nt.val ≤ kn - dir * l ∧ kn - dir * l ≤ s.nh.val
  lev : ∀ j : Nat, j ≤ l → axC a (posN s (kn - dir * j)) = axC a (posN s kn)

/-- what `face_check` needs of the state -/
structure FaceRng (s : Srch) (kn dir : Int) : Prop where
  h : s.nh.val + s.nt.val ≤ 56
  h0 : 0 ≤ s.nh.val
  t0 : 0 ≤ s.nt.val
  pos : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val →
    0 ≤ (s.pb.val[(60 + k).toNat]!).val ∧ (s.pb.val[(60 + k).toNat]!).val < 131072
  lev : ∀ a, a < 3 → -30 ≤ axC a (posN s kn) ∧ axC a (posN s kn) ≤ 30
  dir : (dir = 1 ∧ kn = s.nh.val) ∨ (dir = -1 ∧ kn = -s.nt.val)

theorem face_inner_spec (s : Srch) (kn dir nx a c : Std.I32) (hF : FaceRng s kn.val dir.val)
    (ha : 0 ≤ a.val ∧ a.val < 3) (hnx : nx = s.pb.val[(60 + kn.val).toNat]!)
    (hc : c.val = axC a.val.toNat (posN s kn.val)) (k : Std.I32) (hk : k.val = kn.val - dir.val) :
    u2rs.search.Search.face_check_loop0_loop0 s dir nx a c 0#i32 k
      ⦃ r => ∃ ex : Bool, r = (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs, s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4, s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l, s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on, s.collected, s.gw, s.scr, ex) ∧ (ex = true → ∃ l, RunAt s kn.val dir.val a.val.toNat l) ⦄ := by
  unfold u2rs.search.Search.face_check_loop0_loop0
  have hkn : -s.nt.val ≤ kn.val ∧ kn.val ≤ s.nh.val := by
    have := hF.h0; have := hF.t0
    rcases hF.dir with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd : dir.val = 1 ∨ dir.val = -1 := by rcases hF.dir with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hsum := hF.h
  have h0 := hF.h0
  have t0 := hF.t0
  have hnxv : nx.val.toNat = posN s kn.val := by rw [hnx]; rfl
  have hnxr : 0 ≤ nx.val ∧ nx.val < 131072 := by rw [hnx]; exact hF.pos _ hkn.1 hkn.2
  apply loop.spec_decr_nat (fun p => (if dir.val = 1 then p.2.val + s.nt.val + 1 else s.nh.val - p.2.val + 1).toNat)
    (fun p => 0 ≤ p.1.val ∧ p.1.val ≤ 57 ∧ p.2.val = kn.val - dir.val - dir.val * p.1.val ∧
      (-s.nt.val - 1 ≤ p.2.val ∧ p.2.val ≤ s.nh.val + 1) ∧
      (p.1.val ≤ if dir.val = 1 then kn.val + s.nt.val else s.nh.val - kn.val) ∧
      (∀ j : Nat, (j : Int) ≤ p.1.val → axC a.val.toNat (posN s (kn.val - dir.val * j)) = c.val))
  · rintro ⟨l, k⟩ ⟨h1, h2, h3, h4, h5, h6⟩
    dsimp only at h1 h2 h3 h4 h5 h6 ⊢
    unfold u2rs.search.Search.face_check_loop0_loop0.body
    step as ⟨i, hi⟩
    split
    swap
    · simp only [WP.spec_ok]
      exact ⟨false, rfl, fun h => by simp at h⟩
    have k1 : -s.nt.val ≤ k.val := by
      have : i.val ≤ k.val := by scalar_tac
      omega
    split
    swap
    · simp only [WP.spec_ok]
      exact ⟨false, rfl, fun h => by simp at h⟩
    have k2 : k.val ≤ s.nh.val := by scalar_tac
    refine WP.spec_bind (pp_spec s k (by omega)) (fun q hq => ?_)
    have hqr : 0 ≤ q.val ∧ q.val < 131072 := by rw [hq]; exact hF.pos _ k1 k2
    have hqv : q.val.toNat = posN s k.val := by rw [hq]; rfl
    refine WP.spec_bind (coord_spec a q ha.1 ha.2 hqr.1 hqr.2) (fun i1 hi1 => ?_)
    split
    · simp only [WP.spec_ok]
      exact ⟨false, rfl, fun h => by simp at h⟩
    rename_i hne
    have hlev : axC a.val.toNat (posN s k.val) = c.val := by
      have : i1 = c := IScalar.eq_of_val_eq (by simpa using hne)
      rw [← hqv, ← hi1.1, this]
    step as ⟨l1, hl1⟩
    refine WP.spec_bind (Geometry.mdist_spec q nx hqr hnxr) (fun i2 hi2 => ?_)
    have hi2b : 0 ≤ i2.val ∧ i2.val ≤ 1000 := by
      rw [hi2]
      have : L42.mdist q.val.toNat nx.val.toNat ≤ 1000 := by
        unfold L42.mdist L42.absd
        split <;> split <;> split <;> omega
      omega
    step as ⟨i3, hi3⟩
    have hkl : k.val = kn.val - dir.val * l1.val := by
      rw [h3, hl1]; rcases hd with h | h <;> rw [h] <;> omega
    have hlev' : ∀ j : Nat, (j : Int) ≤ l1.val → axC a.val.toNat (posN s (kn.val - dir.val * j)) = c.val := by
      intro j hj
      by_cases hjl : (j : Int) ≤ l.val
      · exact h6 j hjl
      · rw [show kn.val - dir.val * (j : Int) = k.val by
          rw [hkl, show (j : Int) = l1.val by omega]]
        exact hlev
    split
    · rename_i hge
      have hge' : 4 ≤ i3.val := by scalar_tac
      simp only [WP.spec_ok]
      refine ⟨true, rfl, fun _ => ⟨l1.val.toNat, ?_, ?_, ?_⟩⟩
      · rw [show (l1.val.toNat : Int) = l1.val by omega, ← hkl, ← hqv, ← hnxv, ← hi2]
        omega
      · rw [show (l1.val.toNat : Int) = l1.val by omega, ← hkl]
        exact ⟨k1, k2⟩
      · intro j hj
        rw [hlev' j (by omega), hc]
    · have kb : -100 ≤ k.val ∧ k.val ≤ 100 := by omega
      have db : -1 ≤ dir.val ∧ dir.val ≤ 1 := by omega
      step as ⟨k1', hk1'⟩
      have hlmax : l1.val ≤ if dir.val = 1 then kn.val + s.nt.val else s.nh.val - kn.val := by
        rcases hd with h | h <;> rw [h] at hkl ⊢ <;> simp <;> omega
      refine ⟨by omega, ?_, ?_, ?_, ?_, hlmax, hlev', ?_⟩
      · rcases hd with h | h <;> rw [h] at hlmax <;> simp at hlmax <;> omega
      · rw [hk1', hkl]; rcases hd with h | h <;> rw [h] <;> omega
      · rcases hd with h | h <;> omega
      · rcases hd with h | h <;> omega
      · rcases hd with h | h <;> rw [h] <;> simp <;> omega
  · dsimp only
    refine ⟨by simp, by simp, by rw [hk]; simp, ?_, ?_, ?_⟩
    · rw [hk]; rcases hd with h | h <;> omega
    · rcases hF.dir with ⟨h, e⟩ | ⟨h, e⟩ <;> rw [h, e] <;> simp <;> omega
    · intro j hj
      have : j = 0 := by simpa using hj
      subst this
      simp [hc]

/-! ## `face_check` -/

/-- entry a of the forced levels after the axes below k -/
structure Forced (s : Srch) (kn dir : Int) (nlo nhi : Std.Array Std.I32 3#usize) : Prop where
  lo : ∀ a, a < 3 → nlo.val[a]! = s.nlo.val[a]! ∨
    ((∃ l, RunAt s kn dir a l) ∧ (nlo.val[a]!).val = axC a (posN s kn) - 1)
  hi : ∀ a, a < 3 → nhi.val[a]! = s.nhi.val[a]! ∨
    ((∃ l, RunAt s kn dir a l) ∧ (nhi.val[a]!).val = axC a (posN s kn) + 1)

structure FacePost (s : Srch) (kn dir : Int) (r : (Bool × Bool) × Srch) : Prop where
  out : ∃ nlo nhi, r.2 = { s with nlo := nlo, nhi := nhi } ∧ Forced s kn dir nlo nhi ∧
    (r.1.2 = false → nlo = s.nlo ∧ nhi = s.nhi)
  cut : r.1.1 = false → (∃ l, RunAt s kn dir 2 l) ∧ axC 2 (posN s kn) = 0

theorem forced_lo {s : Srch} {kn dir : Int} {nlo nhi : Std.Array Std.I32 3#usize} (h : Forced s kn dir nlo nhi)
    (i : Std.Usize) (hi : i.val < 3) (x : Std.I32) (hr : ∃ l, RunAt s kn dir i.val l)
    (hx : x.val = axC i.val (posN s kn) - 1) : Forced s kn dir (nlo.set i x) nhi := by
  refine ⟨fun a ha => ?_, h.hi⟩
  rw [arr_get_set _ _ _ _ (by simp; omega)]
  by_cases e : a = i.val
  · rw [if_pos e, e]; exact Or.inr ⟨hr, hx⟩
  · rw [if_neg e]; exact h.lo a ha

theorem forced_hi {s : Srch} {kn dir : Int} {nlo nhi : Std.Array Std.I32 3#usize} (h : Forced s kn dir nlo nhi)
    (i : Std.Usize) (hi : i.val < 3) (x : Std.I32) (hr : ∃ l, RunAt s kn dir i.val l)
    (hx : x.val = axC i.val (posN s kn) + 1) : Forced s kn dir nlo (nhi.set i x) := by
  refine ⟨h.lo, fun a ha => ?_⟩
  rw [arr_get_set _ _ _ _ (by simp; omega)]
  by_cases e : a = i.val
  · rw [if_pos e, e]; exact Or.inr ⟨hr, hx⟩
  · rw [if_neg e]; exact h.hi a ha

theorem face_check_spec (s : Srch) (kn dir : Std.I32) (hF : FaceRng s kn.val dir.val) :
    u2rs.search.Search.face_check s kn dir ⦃ r => FacePost s kn.val dir.val r ⦄ := by
  unfold u2rs.search.Search.face_check
  have hkn : -s.nt.val ≤ kn.val ∧ kn.val ≤ s.nh.val := by
    have := hF.h0; have := hF.t0
    rcases hF.dir with ⟨_, h⟩ | ⟨_, h⟩ <;> omega
  have hd : dir.val = 1 ∨ dir.val = -1 := by rcases hF.dir with ⟨h, _⟩ | ⟨h, _⟩ <;> omega
  have hsum := hF.h
  have h0 := hF.h0
  have t0 := hF.t0
  refine WP.spec_bind (pp_spec s kn (by omega)) (fun nx hnx => ?_)
  have hnxr : 0 ≤ nx.val ∧ nx.val < 131072 := by rw [hnx]; exact hF.pos _ hkn.1 hkn.2
  have hnxv : nx.val.toNat = posN s kn.val := by rw [hnx]; rfl
  refine WP.spec_bind (Pₘ := fun q : Bool × Bool × Srch => FacePost s kn.val dir.val ((q.1, q.2.1), q.2.2)) ?_
    (fun q hq => ?_)
  swap
  · obtain ⟨b, b1, s1⟩ := q
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact hq
  unfold u2rs.search.Search.face_check_loop0
  apply loop.spec_decr_nat (fun p => (3 - p.2.2.val).toNat)
    (fun p => 0 ≤ p.2.2.val ∧ p.2.2.val ≤ 3 ∧ ∃ nlo nhi, p.1 = { s with nlo := nlo, nhi := nhi } ∧
      Forced s kn.val dir.val nlo nhi ∧ (p.2.1 = false → nlo = s.nlo ∧ nhi = s.nhi))
  swap
  · refine ⟨by simp, by simp, s.nlo, s.nhi, rfl, ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩,
      fun _ => ⟨rfl, rfl⟩⟩
  rintro ⟨u, changed, a⟩ ⟨h1, h2, nlo, nhi, hu, hfo, hch⟩
  dsimp only at h1 h2 hu hfo hch ⊢
  unfold u2rs.search.Search.face_check_loop0.body
  split
  swap
  · simp only [WP.spec_ok]
    exact ⟨⟨nlo, nhi, hu, hfo, hch⟩, fun h => by simp at h⟩
  rename_i hlt
  have ha3 : a.val < 3 := by scalar_tac
  refine WP.spec_bind (coord_spec a nx h1 ha3 hnxr.1 hnxr.2) (fun c hc => ?_)
  have hcv : c.val = axC a.val.toNat (posN s kn.val) := by rw [hc.1, hnxv]
  have hcb := hF.lev a.val.toNat (by omega)
  rw [← hcv] at hcb
  have db : -1 ≤ dir.val ∧ dir.val ≤ 1 := by omega
  have knb : -100 ≤ kn.val ∧ kn.val ≤ 100 := by omega
  step as ⟨k, hk⟩
  have hFu : FaceRng u kn.val dir.val := by
    rw [hu]; exact ⟨hF.h, hF.h0, hF.t0, hF.pos, hF.lev, hF.dir⟩
  have hRun : ∀ b l, RunAt u kn.val dir.val b l → RunAt s kn.val dir.val b l := by
    intro b l h; rw [hu] at h; exact ⟨h.far, h.rng, h.lev⟩
  refine WP.spec_bind (face_inner_spec u kn dir nx a c hFu ⟨h1, ha3⟩ (by rw [hnx, hu]) (by rw [hcv, hu]; rfl) k hk)
    (fun q hq => ?_)
  obtain ⟨ex, hq, hex⟩ := hq
  subst hq
  simp only [Std.uncurry_apply_pair]
  -- the state does not change on axis a
  have skip : ∀ a21 : Std.I32, a21.val = a.val + 1 →
      0 ≤ a21.val ∧ a21.val ≤ 3 ∧ (∃ nlo nhi, u = { s with nlo := nlo, nhi := nhi } ∧
        Forced s kn.val dir.val nlo nhi ∧ (changed = false → nlo = s.nlo ∧ nhi = s.nhi)) ∧
      (3 - a21.val).toNat < (3 - a.val).toNat :=
    fun a21 h => ⟨by omega, by omega, ⟨nlo, nhi, hu, hfo, hch⟩, by omega⟩
  cases ex
  · rw [if_neg (by simp)]
    step as ⟨a21, ha21⟩
    exact skip a21 (by omega)
  obtain ⟨l, hl⟩ := hex rfl
  have hl := hRun _ _ hl
  have hai : (IScalar.hcast UScalarTy.Usize a).val = a.val.toNat := by
    have : lift (IScalar.hcast .Usize a) ⦃ y => y.val = a.val.toNat ⦄ :=
      WP.spec_mono (hcast_usize a h1) (fun y hy => by omega)
    simpa [lift] using this
  have hrun : ∃ l, RunAt s kn.val dir.val (IScalar.hcast UScalarTy.Usize a).val l := by
    rw [hai]; exact ⟨l, hl⟩
  rw [if_pos rfl]
  split
  · rename_i ha2
    have ha2' : a.val = 2 := by rw [ha2]; rfl
    step as ⟨i11, hi11⟩
    have hz : u2rs.cfg.cz i11 ⦃ y => y.val = 0 ⦄ := by
      apply WP.spec_mono (Geometry.cz_spec i11 (by omega) (by omega))
      intro y hy
      rw [hy.1, hi11]
      rfl
    refine WP.spec_bind hz (fun i12 hi12 => ?_)
    split
    · rename_i hc0
      simp only [WP.spec_ok]
      refine ⟨⟨nlo, nhi, hu, hfo, hch⟩, fun _ => ?_⟩
      have e2 : a.val.toNat = 2 := by omega
      refine ⟨e2 ▸ ⟨l, hl⟩, ?_⟩
      rw [← e2, ← hcv, hc0, hi12]
    · split
      swap
      · step as ⟨a21, ha21⟩
        exact skip a21 (by omega)
      have hi3 : (IScalar.hcast UScalarTy.Usize a).val < 3 := by omega
      have hunlo : u.nlo = nlo := by rw [hu]
      have hunhi : u.nhi = nhi := by rw [hu]
      have hlo : (IScalar.hcast UScalarTy.Usize a).val < nlo.val.length := lt_of_lt_of_eq hi3 (by simp)
      have hhi : (IScalar.hcast UScalarTy.Usize a).val < nhi.val.length := lt_of_lt_of_eq hi3 (by simp)
      step as ⟨i13, hi13⟩
      have v13 : i13.val = axC (IScalar.hcast UScalarTy.Usize a).val (posN s kn.val) - 1 := by rw [hai, ← hcv]; omega
      simp only [lift, bind_tc_ok, hunlo, hunhi]
      generalize hI : IScalar.hcast UScalarTy.Usize a = I at *
      step as ⟨i15, hi15⟩
      split
      · simp only [index_mut_eq nlo I hlo, bind_tc_ok, Std.uncurry_apply_pair]
        have F1 := forced_lo hfo I hi3 i13 hrun v13
        step as ⟨i17, hi17⟩
        have v17 : i17.val = axC I.val (posN s kn.val) + 1 := by rw [hai, ← hcv]; omega
        step as ⟨i19, hi19⟩
        split
        · step as ⟨a21, ha21⟩
          step as ⟨a22, ha22⟩
          refine ⟨by omega, by omega, ⟨_, _, ?_, forced_hi F1 I hi3 i17 hrun v17, fun h => by simp at h⟩, by omega⟩
          rw [ha21, hu]
        · step as ⟨a22, ha22⟩
          refine ⟨by omega, by omega, ⟨_, _, ?_, F1, fun h => by simp at h⟩, by omega⟩
          rw [hu]
      · step as ⟨i16, hi16⟩
        have v16 : i16.val = axC I.val (posN s kn.val) + 1 := by rw [hai, ← hcv]; omega
        step as ⟨i18, hi18⟩
        split
        · step as ⟨a21, ha21⟩
          step as ⟨a22, ha22⟩
          refine ⟨by omega, by omega, ⟨_, _, ?_, forced_hi hfo I hi3 i16 hrun v16, fun h => by simp at h⟩, by omega⟩
          rw [ha21, hu]
        · step as ⟨a22, ha22⟩
          refine ⟨by omega, by omega, ⟨nlo, nhi, ?_, hfo, hch⟩, by omega⟩
          rw [hu]
  · split
    swap
    · step as ⟨a21, ha21⟩
      exact skip a21 (by omega)
    have hi3 : (IScalar.hcast UScalarTy.Usize a).val < 3 := by omega
    have hunlo : u.nlo = nlo := by rw [hu]
    have hunhi : u.nhi = nhi := by rw [hu]
    have hlo : (IScalar.hcast UScalarTy.Usize a).val < nlo.val.length := lt_of_lt_of_eq hi3 (by simp)
    have hhi : (IScalar.hcast UScalarTy.Usize a).val < nhi.val.length := lt_of_lt_of_eq hi3 (by simp)
    step as ⟨i13, hi13⟩
    have v13 : i13.val = axC (IScalar.hcast UScalarTy.Usize a).val (posN s kn.val) - 1 := by rw [hai, ← hcv]; omega
    simp only [lift, bind_tc_ok, hunlo, hunhi]
    generalize hI : IScalar.hcast UScalarTy.Usize a = I at *
    step as ⟨i15, hi15⟩
    split
    · simp only [index_mut_eq nlo I hlo, bind_tc_ok, Std.uncurry_apply_pair]
      have F1 := forced_lo hfo I hi3 i13 hrun v13
      step as ⟨i17, hi17⟩
      have v17 : i17.val = axC I.val (posN s kn.val) + 1 := by rw [hai, ← hcv]; omega
      step as ⟨i19, hi19⟩
      split
      · step as ⟨a21, ha21⟩
        step as ⟨a22, ha22⟩
        refine ⟨by omega, by omega, ⟨_, _, ?_, forced_hi F1 I hi3 i17 hrun v17, fun h => by simp at h⟩, by omega⟩
        rw [ha21, hu]
      · step as ⟨a22, ha22⟩
        refine ⟨by omega, by omega, ⟨_, _, ?_, F1, fun h => by simp at h⟩, by omega⟩
        rw [hu]
    · step as ⟨i16, hi16⟩
      have v16 : i16.val = axC I.val (posN s kn.val) + 1 := by rw [hai, ← hcv]; omega
      step as ⟨i18, hi18⟩
      split
      · step as ⟨a21, ha21⟩
        step as ⟨a22, ha22⟩
        refine ⟨by omega, by omega, ⟨_, _, ?_, forced_hi hfo I hi3 i16 hrun v16, fun h => by simp at h⟩, by omega⟩
        rw [ha21, hu]
      · step as ⟨a22, ha22⟩
        refine ⟨by omega, by omega, ⟨nlo, nhi, ?_, hfo, hch⟩, by omega⟩
        rw [hu]

end U2rs.Plane
