import U2rs.Proofs.Plane.Face
/-! # `step_face`: maintenance and soundness (`-face`, `-plane4`, with `-prime`) -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-! ## Recomputing `cdef` -/

theorem face_loop1_eq : u2rs.search.Search.step_face_loop1 = u2rs.search.Search.step_face_loop0 := rfl

theorem recompute_spec (s : Srch) (h : ∀ b, b < 3 → OwedRng s b) :
    u2rs.search.Search.step_face_loop0 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit
      s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4
      s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk
      s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ
      s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st
      s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l
      s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr
      0#usize
      ⦃ r => ∀ b, b < 3 → (r.val[b]!).val = owedS s b ⦄ := by
  unfold u2rs.search.Search.step_face_loop0
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ ∀ b, b < p.2.val → (p.1.val[b]!).val = owedS s b)
  swap
  · exact ⟨by simp, fun b hb => by simp at hb⟩
  rintro ⟨cdf, b⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold u2rs.search.Search.step_face_loop0.body
  split
  swap
  · have hb : b.val = 3 := by
      have : ¬ b.val < 3 := fun h => ‹¬ b < 3#usize› (by scalar_tac)
      omega
    simp only [WP.spec_ok]
    exact fun j hj => h2 j (by omega)
  have hb : b.val < 3 := by scalar_tac
  have hr := h b.val hb
  refine WP.spec_bind (owed_spec _ b hb ?_) (fun i27 h27 => ?_)
  · exact ⟨hr.lo, hr.hi, hr.cr⟩
  step as ⟨a20, ha20⟩
  step as ⟨b25, hb25⟩
  have hl : b.val < cdf.val.length := by simp; omega
  refine ⟨by omega, fun j hj => ?_, by omega⟩
  rw [ha20, arr_get_set _ _ _ _ hl]
  split
  · rename_i e; rw [h27, e]; rfl
  · exact h2 j (by omega)

/-! ## `step_face` -/

structure StepFacePost (s : Srch) (kn dir : Int) (r : Std.I32) (res : (Bool × Bool) × Srch) : Prop where
  out : ∃ nlo nhi cdef, res.2 = { s with nlo := nlo, nhi := nhi, cdef := cdef } ∧ Forced s kn dir nlo nhi ∧
    (res.1.2 = false → nlo = s.nlo ∧ nhi = s.nhi ∧ cdef = s.cdef)
  book : res.1.1 = true → ∀ L n, Book s L n → Book res.2 L n
  cut : res.1.1 = false → ((∃ l, RunAt s kn dir 2 l) ∧ axC 2 (posN s kn) = 0) ∨
    (∀ L n, Book s L n → r.val - 1 < owedSum res.2)

theorem bookC_forced {s : Srch} {L : Nat → List Int} {n : Nat} {kn dir : Int} (hF : FaceRng s kn dir)
    (hB : BookC s L n) {nlo nhi : Std.Array Std.I32 3#usize} (h : Forced s kn dir nlo nhi)
    (cdef : Std.Array Std.I32 3#usize) : BookC { s with nlo := nlo, nhi := nhi, cdef := cdef } L n := by
  refine ⟨hB.n_le, hB.len, hB.rng, hB.cr, hB.mn, hB.mx, ?_, ?_⟩
  · intro a ha
    rcases h.lo a ha with e | ⟨_, e⟩
    · show -32 ≤ (nlo.val[a]!).val
      rw [e]; exact hB.nlo a ha
    · have := hF.lev a ha
      show -32 ≤ (nlo.val[a]!).val
      omega
  · intro a ha
    rcases h.hi a ha with e | ⟨_, e⟩
    · show (nhi.val[a]!).val ≤ 31
      rw [e]; exact hB.nhi a ha
    · have := hF.lev a ha
      show (nhi.val[a]!).val ≤ 31
      omega

theorem face_then_recompute (s : Srch) (kn dir : Std.I32) (r : Std.I32) (hF : FaceRng s kn.val dir.val)
    (hbk : ∃ L n, Book s L n) (hp : s.c.prime = true) (hr : -1000 ≤ r.val ∧ r.val ≤ 1000) :
    (do
      let ((o2, ch), self1) ← u2rs.search.Search.face_check s kn dir
      if o2
      then
        if ch
        then
          if self1.c.prime
          then
            let a ←
              u2rs.search.Search.step_face_loop0 self1.c.n self1.c.alt self1.c.split
                self1.c.part_r self1.c.part_m self1.c.threads self1.c.bfs_limit
                self1.c.reduce self1.c.tauleaf self1.c.tour self1.c.aot
                self1.c.aotm self1.c.aotc self1.c.aotp self1.c.prime
                self1.c.stair self1.c.face self1.c.plane4 self1.c.crank
                self1.c.cycleaf self1.c.adapt self1.c.tau self1.c.tauz
                self1.c.tauax self1.c.ax1d self1.c.hkw self1.c.hkk
                self1.c.mstonly self1.c.walk self1.c.walk_lo self1.c.walk_hi
                self1.c.gwlim self1.c.gwk self1.c.gwsel self1.c.pre1
                self1.c.w3inc self1.c.lib self1.c.selfc self1.allowed self1.occ
                self1.cinf self1.cobl self1.pb self1.lb self1.nh self1.nt
                self1.cnt self1.fa self1.la self1.obs self1.nobs self1.pend
                self1.npend self1.ws self1.nwit self1.tour_giveup self1.st
                self1.red self1.out self1.hd self1.tl self1.tst self1.zr4
                self1.rayidx self1.tk self1.crs self1.cmn self1.cmx self1.cdef
                self1.nlo self1.nhi self1.badl self1.runm self1.aot_l
                self1.occ_clean self1.dirs self1.pos self1.code self1.split_depth
                self1.replay_len self1.replay self1.collect_on self1.collected
                self1.gw self1.scr 0#usize
            let i ← Std.Array.index_usize a 0#usize
            let i1 ← Std.Array.index_usize a 1#usize
            let i2 ← i + i1
            let i3 ← Std.Array.index_usize a 2#usize
            let i4 ← i2 + i3
            let i5 ← r - 1#i32
            if i4 > i5
            then ok ((false, ch), { self1 with cdef := a })
            else ok ((o2, ch), { self1 with cdef := a })
          else ok ((o2, ch), self1)
        else ok ((o2, ch), self1)
      else ok ((o2, ch), self1)) ⦃ res => StepFacePost s kn.val dir.val r res ⦄ := by
  refine WP.spec_bind (Pₘ := fun q : (Bool × Bool) × Srch => FacePost s kn.val dir.val q)
    (face_check_spec s kn dir hF) (fun q hq => ?_)
  obtain ⟨⟨o2, ch⟩, s1⟩ := q
  obtain ⟨⟨nlo, nhi, e, hfo, hch⟩, hcut⟩ := hq
  simp only at e hch hcut
  simp only [Std.uncurry_apply_pair]
  have e' : s1 = { s with nlo := nlo, nhi := nhi, cdef := s.cdef } := by rw [e]
  split
  swap
  · rename_i h
    have h : o2 = false := by simpa using h
    simp only [WP.spec_ok]
    exact ⟨⟨nlo, nhi, s.cdef, e', hfo, fun hc => ⟨(hch hc).1, (hch hc).2, rfl⟩⟩,
      fun h' => by simp [h] at h', fun _ => Or.inl (hcut h)⟩
  rename_i ho
  split
  swap
  · rename_i h
    have h : ch = false := by simpa using h
    simp only [WP.spec_ok]
    refine ⟨⟨nlo, nhi, s.cdef, e', hfo, fun hc => ⟨(hch hc).1, (hch hc).2, rfl⟩⟩, fun _ L n hB => ?_,
      fun h' => by simp [ho] at h'⟩
    obtain ⟨a1, a2⟩ := hch h
    have : s1 = s := by rw [e, a1, a2]
    show Book s1 L n
    rw [this]; exact hB
  rename_i hc
  have hp1 : s1.c.prime = true := by rw [e]; exact hp
  rw [if_pos hp1]
  obtain ⟨L0, n0, hB0⟩ := hbk
  have hC0 : BookC s1 L0 n0 := by
    rw [e']; exact bookC_forced hF hB0.toBookC hfo s.cdef
  refine WP.spec_bind (recompute_spec s1 (fun b hb => hC0.rngO hb)) (fun a ha => ?_)
  have l0 : (0 : Nat) < a.val.length := by simp
  have l1 : (1 : Nat) < a.val.length := by simp
  have l2 : (2 : Nat) < a.val.length := by simp
  have v0 := ha 0 (by omega)
  have v1 := ha 1 (by omega)
  have v2 := ha 2 (by omega)
  rw [gb _ _ l0] at v0
  rw [gb _ _ l1] at v1
  rw [gb _ _ l2] at v2
  have b0 := owedS_bounds hC0 (a := 0) (by omega)
  have b1 := owedS_bounds hC0 (a := 1) (by omega)
  have b2 := owedS_bounds hC0 (a := 2) (by omega)
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have w0 : i.val = owedS s1 0 := by rw [hi]; simpa using v0
  have w1 : i1.val = owedS s1 1 := by rw [hi1]; simpa using v1
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have w2 : i3.val = owedS s1 2 := by rw [hi3]; simpa using v2
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  have hsum : i4.val = owedSum s1 := by unfold owedSum; omega
  have eres : ({ s1 with cdef := a } : Srch) = { s with nlo := nlo, nhi := nhi, cdef := a } := by rw [e]
  have hbook : ∀ L n, Book s L n → Book ({ s1 with cdef := a } : Srch) L n := by
    intro L n hB
    refine ⟨?_, fun b hb => ?_⟩
    · rw [eres]; exact bookC_forced hF hB.toBookC hfo a
    · exact ha b hb
  have hfin : ∀ b : Bool, ch = false → nlo = s.nlo ∧ nhi = s.nhi ∧ a = s.cdef := by
    intro _ h; rw [hc] at h; simp at h
  split
  · rename_i hgt
    simp only [WP.spec_ok]
    refine ⟨⟨nlo, nhi, a, eres, hfo, hfin true⟩, fun h => by simp at h, fun _ => Or.inr (fun L n hB => ?_)⟩
    show r.val - 1 < owedSum ({ s1 with cdef := a } : Srch)
    have : i5.val < i4.val := by scalar_tac
    have e2 : owedSum ({ s1 with cdef := a } : Srch) = owedSum s1 := rfl
    omega
  · simp only [WP.spec_ok]
    exact ⟨⟨nlo, nhi, a, eres, hfo, hfin true⟩, fun _ => hbook, fun h => by simp [ho] at h⟩

theorem step_face_spec (s : Srch) (side r : Std.I32) (kn dir : Std.I32)
    (hkn : side.val = 1 → kn.val = -s.nt.val ∧ dir.val = -1) (hkn0 : side.val ≠ 1 → kn = s.nh ∧ dir.val = 1)
    (hF : FaceRng s kn.val dir.val) (hbk : ∃ L n, Book s L n) (hp : s.c.prime = true)
    (hr : -1000 ≤ r.val ∧ r.val ≤ 1000) :
    u2rs.search.Search.step_face s side r ⦃ res => StepFacePost s kn.val dir.val r res ⦄ := by
  have main := face_then_recompute s kn dir r hF hbk hp hr
  have htb := hF.t0
  have htc := hF.h0
  have hta := hF.h
  have hkn' : (if side = 1#i32 then (-. s.nt) else ok s.nh) ⦃ x => x = kn ⦄ := by
    split
    · rename_i h
      have h1 : side.val = 1 := by rw [h]; rfl
      step as ⟨x, hx⟩
      exact IScalar.eq_of_val_eq (by have := (hkn h1).1; omega)
    · rename_i h
      have h1 : side.val ≠ 1 := fun e => h (IScalar.eq_of_val_eq e)
      simp only [WP.spec_ok]
      exact (hkn0 h1).1.symm
  have hdir' : (if side = 1#i32 then ok (-1)#i32 else ok 1#i32) ⦃ x => x = dir ⦄ := by
    split
    · rename_i h
      have h1 : side.val = 1 := by rw [h]; rfl
      simp only [WP.spec_ok]
      exact IScalar.eq_of_val_eq (by rw [(hkn h1).2]; rfl)
    · rename_i h
      have h1 : side.val ≠ 1 := fun e => h (IScalar.eq_of_val_eq e)
      simp only [WP.spec_ok]
      exact IScalar.eq_of_val_eq (by rw [(hkn0 h1).2]; rfl)
  unfold u2rs.search.Search.step_face
  by_cases hf : s.c.face = true
  · rw [if_pos hf]
    refine WP.spec_bind hkn' (fun k hk => ?_)
    refine WP.spec_bind hdir' (fun d hd => ?_)
    rw [hk, hd]
    exact main
  rw [if_neg hf]
  by_cases h4 : s.c.plane4 = true
  · rw [if_pos h4]
    refine WP.spec_bind hkn' (fun k hk => ?_)
    refine WP.spec_bind hdir' (fun d hd => ?_)
    rw [hk, hd, face_loop1_eq]
    exact main
  rw [if_neg h4]
  simp only [WP.spec_ok]
  exact ⟨⟨s.nlo, s.nhi, s.cdef, rfl, ⟨fun _ _ => Or.inl rfl, fun _ _ => Or.inl rfl⟩, fun _ => ⟨rfl, rfl, rfl⟩⟩,
    fun _ L n hB => hB, fun h => by simp at h⟩

/-! ## Soundness -/

/-- F2 for every starting vertex: the conclusion of `Lean42.MathPath.plane4` -/
def Plane4OK (w : List Nat) : Prop :=
  ∀ A, A < 3 → ∀ a i j : Nat, i < j → j ≤ (rotate1^[a] w).length → j - i < (rotate1^[a] w).length →
    (∀ k, i ≤ k → k ≤ j → crd A (vtx (rotate1^[a] w) k) = crd A (vtx (rotate1^[a] w) i)) →
    4 + L42.Face.l1 (vtx (rotate1^[a] w) i) (vtx (rotate1^[a] w) j) ≤ j - i →
    (∃ k, k < (rotate1^[a] w).length ∧ crd A (vtx (rotate1^[a] w) k) < crd A (vtx (rotate1^[a] w) i)) ∧
    (∃ k, k < (rotate1^[a] w).length ∧ crd A (vtx (rotate1^[a] w) i) < crd A (vtx (rotate1^[a] w) k))

theorem rotate1_eq (w : List Nat) : rotate1 w = w.rotate 1 := by
  cases w with
  | nil => rfl
  | cons d ds => simp [rotate1, List.rotate_cons_succ]

theorem rotate1_iter (w : List Nat) : ∀ a, rotate1^[a] w = w.rotate a
  | 0 => by simp
  | a + 1 => by
    rw [Function.iterate_succ_apply', rotate1_iter w a, rotate1_eq, List.rotate_rotate]

theorem vtx_rot {w : List Nat} (hw : IsPolygon w) {A : Nat} (hA : A < 3) {a : Nat} (ha : a < w.length) :
    ∀ k, k ≤ w.length →
      crd A (vtx (rotate1^[a] w) k) = crd A (vtx w ((a + k) % w.length)) - crd A (vtx w a)
  | 0, _ => by
    rw [L42.SP.vtx_zero, Nat.add_zero, Nat.mod_eq_of_lt ha, Int.sub_self]
    unfold crd; split
    · rfl
    · split <;> rfl
  | k + 1, hk => by
    have ih := vtx_rot hw hA ha k (by omega)
    have hn : 0 < w.length := by omega
    have hlen : (rotate1^[a] w).length = w.length := by rw [rotate1_iter, List.length_rotate]
    have hm := Nat.mod_lt (a + k) hn
    have hdir : dir (rotate1^[a] w) k = dir w ((a + k) % w.length) := by
      unfold dir
      rw [rotate1_iter, List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD,
        List.getElem?_eq_getElem (by rw [List.length_rotate]; omega), List.getElem?_eq_getElem hm,
        List.getElem_rotate]
      simp only [Nat.add_comm k a]
    have hstep : vtx w ((a + (k + 1)) % w.length) =
        vtx w ((a + k) % w.length) + unit (dir w ((a + k) % w.length)) := by
      rw [← L42.SP.vtx_succ hm]
      have e : (a + (k + 1)) % w.length = ((a + k) % w.length + 1) % w.length := by
        rw [Nat.mod_add_mod, Nat.add_assoc]
      rw [e]
      by_cases h : (a + k) % w.length + 1 < w.length
      · rw [Nat.mod_eq_of_lt h]
      · have h' : (a + k) % w.length + 1 = w.length := by omega
        rw [h', Nat.mod_self, L42.SP.vtx_zero, hw.2.2.1]
    rw [L42.SP.vtx_succ (by omega), (isCoord_crd hA).add, hdir, ih, hstep, (isCoord_crd hA).add]
    omega

theorem mdist_crd (p q : Nat) (u v : V3) (hp : ∀ a, a < 3 → axC a p = crd a u) (hq : ∀ a, a < 3 → axC a q = crd a v) :
    (L42.mdist p q : Int) = (v.x - u.x).natAbs + (v.y - u.y).natAbs + (v.z - u.z).natAbs := by
  have p0 := hp 0 (by omega)
  have p1 := hp 1 (by omega)
  have p2 := hp 2 (by omega)
  have q0 := hq 0 (by omega)
  have q1 := hq 1 (by omega)
  have q2 := hq 2 (by omega)
  simp only [axC, crd, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
    show (2 : Nat) ≠ 1 by omega] at p0 p1 p2 q0 q1 q2
  unfold L42.mdist
  push_cast
  simp only [Geometry.absd_int]
  unfold L42.cx at p0 q0
  unfold L42.cy at p1 q1
  unfold L42.cz at p2 q2
  simp only [abs_eq_max_neg]
  omega

/-- the chain of s shows the node (H, T) of w -/
structure Shows (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  nh : s.nh.val = H
  nt : s.nt.val = T
  pos : ∀ k : Int, -(T : Int) ≤ k → k ≤ H → ∀ a, a < 3 →
    axC a (posN s k) = crd a (vtx w (((w.length : Int) + k).toNat % w.length))

/-- a run that `face_check` finds is an arc of w, so w has vertices strictly on both sides of its level -/
theorem run_sides {s : Srch} {w : List Nat} (hw : IsPolygon w) (h4 : Plane4OK w) {H T : Nat} (hH : H + T < w.length)
    (hS : Shows s w H T) {kn dir : Int} (hd : (dir = 1 ∧ kn = H) ∨ (dir = -1 ∧ kn = -(T : Int)))
    {a l : Nat} (ha : a < 3) (hr : RunAt s kn dir a l) :
    (∃ t, t < w.length ∧ crd a (vtx w t) < axC a (posN s kn)) ∧
    (∃ t, t < w.length ∧ axC a (posN s kn) < crd a (vtx w t)) := by
  have hn : 0 < w.length := by omega
  have hrng := hr.rng
  have hfar := hr.far
  have nh := hS.nh
  have nt := hS.nt
  have hl4 : 4 ≤ l := by omega
  -- the start a0 of the arc in w, and the chain index of its k-th vertex
  obtain ⟨a0, ha0, idx⟩ : ∃ a0, a0 < w.length ∧ ∃ f : Nat → Int, (∀ k, k ≤ l → -(T : Int) ≤ f k ∧ f k ≤ H ∧
      (((w.length : Int) + f k).toNat % w.length) = (a0 + k) % w.length ∧ ∃ j, j ≤ l ∧ f k = kn - dir * (j : Int)) ∧
      ((f 0 = kn ∧ f l = kn - dir * l) ∨ (f 0 = kn - dir * l ∧ f l = kn)) := by
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩
    · subst h1 h2
      have hlH : l ≤ H + T := by omega
      refine ⟨(w.length + H - l) % w.length, Nat.mod_lt _ hn, fun k => (H : Int) - l + k, fun k hk => ?_, ?_⟩
      · dsimp only
        refine ⟨by omega, by omega, ?_, l - k, by omega, by omega⟩
        rw [Nat.mod_add_mod, show ((w.length : Int) + ((H : Int) - l + k)).toNat = w.length + H - l + k by omega]
      · right; dsimp only; exact ⟨by omega, by omega⟩
    · subst h1 h2
      have hlH : l ≤ H + T := by omega
      refine ⟨(w.length - T) % w.length, Nat.mod_lt _ hn, fun k => -(T : Int) + k, fun k hk => ?_, ?_⟩
      · dsimp only
        refine ⟨by omega, by omega, ?_, k, hk, by omega⟩
        rw [Nat.mod_add_mod, show ((w.length : Int) + (-(T : Int) + k)).toNat = w.length - T + k by omega]
      · left; dsimp only; exact ⟨by omega, by omega⟩
  obtain ⟨f, hf, hends⟩ := idx
  have hll : l < w.length := by
    have := hr.rng
    rcases hd with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> subst h1 h2 <;> omega
  have hlen : (rotate1^[a0] w).length = w.length := by rw [rotate1_iter, List.length_rotate]
  have vert : ∀ k, k ≤ l → ∀ b, b < 3 → axC b (posN s (f k)) = crd b (vtx w ((a0 + k) % w.length)) := by
    intro k hk b hb
    obtain ⟨g1, g2, g3, -⟩ := hf k hk
    rw [hS.pos _ g1 g2 b hb, g3]
  have lev : ∀ k, k ≤ l → crd a (vtx w ((a0 + k) % w.length)) = axC a (posN s kn) := by
    intro k hk
    obtain ⟨-, -, -, j, hj, e⟩ := hf k hk
    rw [← vert k hk a ha, e]
    exact hr.lev j hj
  have lev0 : crd a (vtx w a0) = axC a (posN s kn) := by
    have := lev 0 (by omega)
    rwa [Nat.add_zero, Nat.mod_eq_of_lt ha0] at this
  have hflat : ∀ k, 0 ≤ k → k ≤ l → crd a (vtx (rotate1^[a0] w) k) = crd a (vtx (rotate1^[a0] w) 0) := by
    intro k _ hk
    rw [vtx_rot hw ha ha0 k (by omega), vtx_rot hw ha ha0 0 (by omega), lev k hk, lev 0 (by omega)]
  have hm : 4 + L42.Face.l1 (vtx (rotate1^[a0] w) 0) (vtx (rotate1^[a0] w) l) ≤ l - 0 := by
    have e0 := vert 0 (by omega)
    have el := vert l (Nat.le_refl _)
    rw [Nat.add_zero, Nat.mod_eq_of_lt ha0] at e0
    have hmd : (L42.mdist (posN s (kn - dir * l)) (posN s kn) : Int) =
        L42.Face.l1 (vtx w a0) (vtx w ((a0 + l) % w.length)) := by
      unfold L42.Face.l1
      rcases hends with ⟨x, y⟩ | ⟨x, y⟩
      · rw [x] at e0; rw [y] at el
        have c : ∀ x y : Int, (x - y).natAbs = (y - x).natAbs := fun x y => by omega
        rw [mdist_crd _ _ _ _ el e0, c (vtx w a0).x, c (vtx w a0).y, c (vtx w a0).z]
        push_cast; rfl
      · rw [x] at e0; rw [y] at el
        rw [mdist_crd _ _ _ _ e0 el]; push_cast; rfl
    have key : ∀ b, b < 3 → crd b (vtx (rotate1^[a0] w) l) - crd b (vtx (rotate1^[a0] w) 0) =
        crd b (vtx w ((a0 + l) % w.length)) - crd b (vtx w a0) := by
      intro b hb
      rw [vtx_rot hw hb ha0 l (by omega), vtx_rot hw hb ha0 0 (by omega), Nat.add_zero, Nat.mod_eq_of_lt ha0]
      omega
    have k0 := key 0 (by omega)
    have k1 := key 1 (by omega)
    have k2 := key 2 (by omega)
    simp only [crd, ↓reduceIte, show (1 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 0 by omega,
      show (2 : Nat) ≠ 1 by omega] at k0 k1 k2
    have e : L42.Face.l1 (vtx (rotate1^[a0] w) 0) (vtx (rotate1^[a0] w) l) =
        L42.Face.l1 (vtx w a0) (vtx w ((a0 + l) % w.length)) := by
      unfold L42.Face.l1; rw [k0, k1, k2]
    rw [e]
    omega
  obtain ⟨⟨k1, hk1, hlo⟩, ⟨k2, hk2, hhi⟩⟩ := h4 a ha a0 0 l (by omega) (by omega) (by omega) hflat hm
  rw [hlen] at hk1 hk2
  have z : crd a (vtx (rotate1^[a0] w) 0) = 0 := by
    rw [vtx_rot hw ha ha0 0 (by omega), Nat.add_zero, Nat.mod_eq_of_lt ha0, Int.sub_self]
  rw [z, vtx_rot hw ha ha0 k1 (by omega), lev0] at hlo
  rw [z, vtx_rot hw ha ha0 k2 (by omega), lev0] at hhi
  exact ⟨⟨(a0 + k1) % w.length, Nat.mod_lt _ hn, by omega⟩, ⟨(a0 + k2) % w.length, Nat.mod_lt _ hn, by omega⟩⟩

theorem chainS_of_shows {s : Srch} {w : List Nat} {H T : Nat} (hT : T ≤ 60) (hH : H + T < w.length) (hS : Shows s w H T)
    (a : Nat) (ha : a < 3) : chainS s a = chainOf w a H T := by
  have nh := hS.nh
  have nt := hS.nt
  have e1 : s.nh.val.toNat = H := by omega
  have e2 : s.nt.val.toNat = T := by omega
  unfold chainS chainOf
  rw [e1, e2]
  apply List.map_congr_left
  intro i hi
  have hi' := List.mem_range.1 hi
  have := hS.pos ((i : Int) - T) (by omega) (by omega) a ha
  unfold posN at this
  rw [show (60 + ((i : Int) - T)).toNat = 60 - T + i by omega] at this
  rw [this]
  unfold Gw
  rw [show ((w.length : Int) + ((i : Int) - T)).toNat = w.length - T + i by omega]

/-- **Soundness of `step_face`.**  For a representative w that extends the node (after the push), the face test
and the owed crossings do not cut, and the forced levels stay true of w. -/
theorem face_sound (s : Srch) (side r : Std.I32) (kn dir : Std.I32)
    (hkn : side.val = 1 → kn.val = -s.nt.val ∧ dir.val = -1) (hkn0 : side.val ≠ 1 → kn = s.nh ∧ dir.val = 1)
    (hF : FaceRng s kn.val dir.val) (hp : s.c.prime = true) (hr : -1000 ≤ r.val ∧ r.val ≤ 1000)
    (w : List Nat) (hR : Rep s w) (h4 : Plane4OK w) (hz : ∀ t, t < w.length → 0 ≤ (vtx w t).z)
    (H T n : Nat) (hH : H + T < w.length) (hn : n = H + T) (hN : (w.length : Int) = n + r.val - 1)
    (hS : Shows s w H T) (hB : Book s (chainS s) n) :
    u2rs.search.Search.step_face s side r ⦃ res => res.1.1 = true ∧ Rep res.2 w ∧ Book res.2 (chainS s) n ⦄ := by
  refine WP.spec_mono (step_face_spec s side r kn dir hkn hkn0 hF ⟨_, _, hB⟩ hp hr) (fun res h => ?_)
  obtain ⟨nlo, nhi, cdef, e, hfo, -⟩ := h.out
  have nh := hS.nh
  have nt := hS.nt
  have hd : (dir.val = 1 ∧ kn.val = H) ∨ (dir.val = -1 ∧ kn.val = -(T : Int)) := by
    by_cases hs : side.val = 1
    · have := hkn hs; omega
    · have := hkn0 hs
      rw [this.1]; omega
  have sides := fun a l (ha : a < 3) (hr : RunAt s kn.val dir.val a l) =>
    run_sides hR.poly h4 hH hS hd ha hr
  have hreach : Reach res.2 w := by
    rw [e]
    refine ⟨fun a ha h1 => ?_, fun a ha h1 => ?_⟩
    · show ∃ t, t < w.length ∧ crd a (vtx w t) ≤ (nlo.val[a]!).val
      rcases hfo.lo a ha with e1 | ⟨⟨l, hl⟩, e1⟩
      · rw [e1]
        exact hR.reach.lo a ha (by rw [← e1]; exact h1)
      · obtain ⟨t, ht, hlt⟩ := (sides a l ha hl).1
        exact ⟨t, ht, by omega⟩
    · show ∃ t, t < w.length ∧ (nhi.val[a]!).val ≤ crd a (vtx w t)
      rcases hfo.hi a ha with e1 | ⟨⟨l, hl⟩, e1⟩
      · rw [e1]
        exact hR.reach.hi a ha (by rw [← e1]; exact h1)
      · obtain ⟨t, ht, hlt⟩ := (sides a l ha hl).2
        exact ⟨t, ht, by omega⟩
  have hR' : Rep res.2 w := by
    refine ⟨hR.poly, hR.plane, ?_, ?_, hreach, ?_⟩
    · rw [e]; exact hR.outer
    · rw [e]; exact hR.tau
    · rw [e]; exact hR.bad
  have hok : res.1.1 = true := by
    cases hc : res.1.1 with
    | true => rfl
    | false =>
      rcases h.cut hc with ⟨⟨l, hl⟩, hz0⟩ | hsum
      · obtain ⟨t, ht, hlt⟩ := (sides 2 l (by omega) hl).1
        have := hz t ht
        rw [hz0] at hlt
        simp only [crd, show (2 : Nat) ≠ 0 by omega, show (2 : Nat) ≠ 1 by omega, ↓reduceIte] at hlt
        omega
      · have h1 := hsum _ _ hB
        have hC : BookC res.2 (fun a => chainOf w a H T) n := by
          have hC0 : BookC res.2 (chainS s) n := by
            rw [e]; exact bookC_forced hF hB.toBookC hfo cdef
          have ec := chainS_of_shows (show T ≤ 60 by have := hF.h; have := hF.h0; omega) hH hS
          refine ⟨hC0.n_le, ?_, ?_, ?_, ?_, ?_, hC0.nlo, hC0.nhi⟩
          · intro a ha; show (chainOf w a H T).length = _; rw [← ec a ha]; exact hC0.len a ha
          · intro a ha; show ∀ x ∈ chainOf w a H T, _; rw [← ec a ha]; exact hC0.rng a ha
          · intro a ha p h1 h2; show _ = (crossL (chainOf w a H T) p : Int); rw [← ec a ha]
            exact hC0.cr a ha p h1 h2
          · intro a ha; show _ = lmin (chainOf w a H T); rw [← ec a ha]; exact hC0.mn a ha
          · intro a ha; show _ = lmax (chainOf w a H T); rw [← ec a ha]; exact hC0.mx a ha
        have := owedSum_le hR' hH hn hC
        omega
  exact ⟨hok, hR', h.book hok _ _ hB⟩

end U2rs.Plane
