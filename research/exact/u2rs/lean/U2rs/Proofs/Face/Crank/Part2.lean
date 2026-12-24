import U2rs.Proofs.Face.Base
import U2rs.Proofs.PSpec
import U2rs.Proofs.Face.Crank.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Face.Crank` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Face

/-! ## The rows of one hat -/

/-- what `upd_crank` may change: new obligations in the slots from `s.nobs` on, listed in row `t` of the pending
table from `nn` on; every new one has a site in the gap -/
structure Added (w : List Nat) (H T : Nat) (s s' : Srch) (t nn nn' : Nat) : Prop where
  frame : s' = { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }
  obs_len : s'.obs.val.length = s.obs.val.length
  pend_len : s'.pend.val.length = s.pend.val.length
  le : nn ≤ nn'
  nobs : s'.nobs.val = s.nobs.val + (nn' - nn)
  pend_other : ∀ j, j ≠ t → s'.pend.val[j]! = s.pend.val[j]!
  row_old : ∀ k < nn, pent s'.pend t k = pent s.pend t k
  obs_old : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!
  new : ∀ k, nn ≤ k → k < nn' → pent s'.pend t k = ((s.nobs.val + (k - nn) : Nat) : Int) ∧
    NewOb w H T (s'.obs.val[s.nobs.val + (k - nn)]!)

theorem Added.refl (w : List Nat) (H T : Nat) (s : Srch) (t nn : Nat) : Added w H T s s t nn nn :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun k h1 h2 => by omega⟩

theorem Added.node {w : List Nat} {H T : Nat} {s s' : Srch} {t nn nn' : Nat} (h : Added w H T s s' t nn nn')
    (hL : FaceNode s w H T) : FaceNode s' w H T := by
  rw [h.frame]
  exact ⟨hL.hn, hL.hH, hL.hT, hL.gap, hL.letters, hL.pos, hL.occ_len, hL.allowed_len, hL.occR, hL.alw⟩

/-- the number of values `c' < c` whose axis is not that of `b` -/
def rows (b c : Nat) : Nat := if b < 2 then min (c - 2) 2 else min c 2

theorem shr1_spec (x : Std.I32) (h : 0 ≤ x.val) : (x >>> 1#i32) ⦃ y => y.val = x.val / 2 ⦄ := by
  step as ⟨y, hy⟩
  rw [hy]; simp [Int.shiftRight_eq_div_pow]

set_option maxHeartbeats 2000000 in
theorem rows_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (t nn : Std.Usize) (k b base : Std.I32) (i : Nat) (h : Hat w i k.val.toNat b.val.toNat)
    (hb0 : 0 ≤ b.val) (hk0 : 0 ≤ k.val) (hbase : base.val = (Pv w i : Int))
    (ht : t.val < s.pend.val.length) (hobs' : s.obs.val.length ≤ 224) :
    PSpec (u2rs.search.Search.upd_crank_loop1 s t nn k b base 0#i32 false) (fun p =>
      p.2.2 = false ∧ Added w H T s p.1 t.val nn.val p.2.1.val ∧ p.2.1.val ≤ nn.val + 2 ∧
        p.2.1.val ≤ max nn.val 224) := by
  have hb4 := h.hb
  unfold u2rs.search.Search.upd_crank_loop1
  refine PSpec.loop (fun q : Srch × Std.Usize × Std.I32 × Bool => (4 - q.2.2.1.val).toNat)
    (fun q => q.2.2.2 = false ∧ 0 ≤ q.2.2.1.val ∧ q.2.2.1.val ≤ 4 ∧ Added w H T s q.1 t.val nn.val q.2.1.val ∧
      q.2.1.val ≤ nn.val + rows b.val.toNat q.2.2.1.val.toNat ∧ q.2.1.val ≤ max nn.val 224) _ _ ?_ _ ?_
  · rintro ⟨s1, n1, c, dead⟩ ⟨hd, hc0, hc4, hA, hn, hm⟩
    simp only at hd hc0 hc4 hA hn hm ⊢
    subst hd
    have hL1 := hA.node hL
    unfold u2rs.search.Search.upd_crank_loop1.body
    by_cases hlt : c < 4#i32
    swap
    · simp only [hlt, ite_false]
      apply PSpec.ok
      have : c.val = 4 := by
        have : ¬ c.val < 4 := by scalar_tac
        omega
      refine ⟨rfl, hA, ?_⟩
      show n1.val ≤ nn.val + 2 ∧ n1.val ≤ max nn.val 224
      have : rows b.val.toNat c.val.toNat ≤ 2 := by unfold rows; split <;> omega
      exact ⟨by omega, hm⟩
    simp only [hlt, ite_true, Bool.false_eq_true, ite_false]
    have hlt' : c.val < 4 := by scalar_tac
    refine PSpec.bind_spec (shr1_spec c hc0) ?_
    intro j1 hj1
    refine PSpec.bind_spec (shr1_spec b hb0) ?_
    intro j2 hj2
    have next : ∀ (s2 : Srch) (n2 : Std.Usize), Added w H T s s2 t.val nn.val n2.val →
        n2.val ≤ nn.val + rows b.val.toNat (c.val.toNat + 1) →
        ∀ c1 : Std.I32, c1.val = c.val + 1 →
          0 ≤ c1.val ∧ c1.val ≤ 4 ∧ n2.val ≤ nn.val + rows b.val.toNat c1.val.toNat ∧
          (4 - c1.val).toNat < (4 - c.val).toNat := by
      intro s2 n2 _ h2 c1 hc1
      have e : c1.val.toNat = c.val.toNat + 1 := by omega
      exact ⟨by omega, by omega, by rw [e]; exact h2, by omega⟩
    have done_ : ∀ (s2 : Srch) (n2 : Std.Usize), Added w H T s s2 t.val nn.val n2.val →
        n2.val ≤ nn.val + rows b.val.toNat (c.val.toNat + 1) → n2.val ≤ max nn.val 224 →
        PSpec (do
          let c1 ← c + 1#i32
          ok (ControlFlow.cont (α := Srch × Std.Usize × Std.I32 × Bool) (β := Srch × Std.Usize × Bool)
            (s2, n2, c1, false))) (fun x => match x with
          | ControlFlow.done y => y.2.2 = false ∧ Added w H T s y.1 t.val nn.val y.2.1.val ∧
              y.2.1.val ≤ nn.val + 2 ∧ y.2.1.val ≤ max nn.val 224
          | ControlFlow.cont x' => (x'.2.2.2 = false ∧ 0 ≤ x'.2.2.1.val ∧ x'.2.2.1.val ≤ 4 ∧
              Added w H T s x'.1 t.val nn.val x'.2.1.val ∧
              x'.2.1.val ≤ nn.val + rows b.val.toNat x'.2.2.1.val.toNat ∧ x'.2.1.val ≤ max nn.val 224) ∧
              (4 - x'.2.2.1.val).toNat < (4 - c.val).toNat) := by
      intro s2 n2 h1 h2 h3
      refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = c.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro c1 hc1
      apply PSpec.ok
      obtain ⟨a1, a2, a3, a4⟩ := next s2 n2 h1 h2 c1 hc1
      exact ⟨⟨rfl, a1, a2, h1, a3, h3⟩, a4⟩
    have rmono : rows b.val.toNat c.val.toNat ≤ rows b.val.toNat (c.val.toNat + 1) := by
      unfold rows; split <;> omega
    by_cases hne : j1 != j2
    swap
    · simp only [hne, Bool.false_eq_true, ite_false, bind_ok]
      refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = c.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro c1 hc1
      apply PSpec.ok
      obtain ⟨a1, a2, a3, a4⟩ := next s1 n1 hA (by omega) c1 hc1
      exact ⟨⟨rfl, a1, a2, hA, a3, hm⟩, a4⟩
    simp only [hne, ite_true, Std.bind_assoc]
    have hax : j1.val ≠ j2.val := by
      intro e
      have : j1 = j2 := Std.IScalar.eq_of_val_eq e
      simp [this] at hne
    have hcb : axis c.val.toNat ≠ axis b.val.toNat := by unfold axis; omega
    have hrow : rows b.val.toNat (c.val.toNat + 1) = rows b.val.toNat c.val.toNat + 1 := by
      unfold axis at hcb
      unfold rows; split <;> omega
    have hr2 : rows b.val.toNat (c.val.toNat + 1) ≤ 2 := by unfold rows; split <;> omega
    have hnob := hA.nobs
    have hAle := hA.le
    have hol := hA.obs_len
    refine PSpec.bind (fun x hx => ?_)
    have hrow' := crank_row_p hw hL1 base b k c s1.nobs i h hb0 hc0 hlt' hcb hk0 hbase x hx
    obtain ⟨r, s2⟩ := x
    obtain ⟨hoi, hfr, hR⟩ := hrow'
    simp only at hfr hR ⊢
    have hr : r ≠ (-1)#i32 := by
      intro e
      have : r.val = -1 := by rw [e]; rfl
      rcases hR.res with x | ⟨x, _⟩ <;> omega
    simp only [Std.uncurry_apply_pair, hr, ite_false]
    have hpend : s2.pend = s1.pend := by rw [hfr]
    have hnobs : s2.nobs = s1.nobs := by rw [hfr]
    -- the state after the row, without and with the new entry
    have hobsold : ∀ q < s.nobs.val, s2.obs.val[q]! = s.obs.val[q]! := by
      intro q hq
      rw [hR.other q (by omega)]; exact hA.obs_old q hq
    have hnewold : ∀ j, nn.val ≤ j → j < n1.val → s2.obs.val[s.nobs.val + (j - nn.val)]! =
        s1.obs.val[s.nobs.val + (j - nn.val)]! := fun j h1 h2 => hR.other _ (by omega)
    by_cases hr0 : r = 0#i32
    swap
    · simp only [hr0, ite_false, bind_ok, Std.uncurry_apply_pair]
      try dsimp only [bind_ok]
      try simp only [bind_tc_ok, bind_ok]
      have hr1 : r.val = 1 := by
        rcases hR.res with x | ⟨x, _⟩
        · exact x
        · exact absurd (Std.IScalar.eq_of_val_eq (show r.val = (0#i32).val by rw [x]; rfl)) hr0
      refine PSpec.mono (done_ s2 n1 ⟨?_, by rw [hR.len]; exact hol, by rw [hpend]; exact hA.pend_len, hA.le,
        by rw [hnobs]; exact hnob, by rw [hpend]; exact hA.pend_other, by rw [hpend]; exact hA.row_old, hobsold,
        fun j h1 h2 => ?_⟩ (by omega) hm) (fun r h => by cases r <;> exact h)
      · rw [hfr]; dsimp only; rw [hA.frame]
      · rw [hpend, hnewold j h1 h2]; exact hA.new j h1 h2
    · simp only [hr0, ite_true, Std.bind_assoc]
      have hr00 : r.val = 0 := by rw [hr0]; rfl
      have hNew : NewOb w H T (s2.obs.val[s1.nobs.val]!) := by
        rcases hR.res with x | ⟨_, x⟩
        · omega
        · exact x
      have htv : t.val < s2.pend.val.length := by rw [hpend, hA.pend_len]; exact ht
      simp only [alloc.vec.Vec.index_mut_slice_index]
      refine PSpec.bind_spec (alloc.vec.Vec.index_mut_usize_spec s2.pend t
        (by simp only [alloc.vec.Vec.length]; omega)) ?_
      rintro x1 ⟨hx1, hx2⟩
      obtain ⟨a1, back⟩ := x1
      have ha1 : a1 = s2.pend.val[t.val]'htv := hx1
      have hback : back = s2.pend.set t := hx2
      simp only [Std.uncurry_apply_pair, Std.bind_assoc]
      refine PSpec.bind (fun i3 hi3e => ?_)
      have hn224s : s1.nobs.val < 224 := by omega
      have hi3 : i3 = UScalar.hcast .I32 s2.nobs := by
        simp only [lift] at hi3e; exact (ok_injective hi3e).symm
      have hi3' : i3.val = (s1.nobs.val : Int) := by
        rw [hi3, hnobs]
        rw [Std.UScalar.hcast_val_eq]
        have : s1.nobs.val < 224 := by omega
        simp only [IScalarTy.I32_numBits_eq]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      refine PSpec.bind (fun a2 ha2e => ?_)
      have hn224 : n1.val < 224 := by simpa using array_update_inv ha2e
      have ha2 : a2 = a1.set n1 i3 := PSpec.of_spec (Std.Array.update_spec a1 n1 i3 (by simpa using hn224)) a2 ha2e
      refine PSpec.bind_spec (P := fun z : Std.Usize => z.val = n1.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro nn2 hnn2
      refine PSpec.bind_spec (P := fun z : Std.Usize => z.val = s2.nobs.val + 1) (by
        have : s2.nobs.val < 224 := by rw [hnobs]; omega
        step as ⟨z, hz⟩; simpa using hz) ?_
      intro i4 hi4
      simp only [bind_tc_ok, bind_ok, Std.uncurry_apply_pair, Std.uncurry]
      have hV : (back a2).val = s2.pend.val.set t.val a2 := by rw [hback, alloc.vec.Vec.set_val_eq]
      have ha1' : a1 = s2.pend.val[t.val]! := by rw [ha1, gb _ _ htv]
      have hVt : (back a2).val[t.val]! = a2 := by rw [hV]; exact gs_self _ _ _ htv
      have hVo : ∀ j, j ≠ t.val → (back a2).val[j]! = s2.pend.val[j]! := by
        intro j hj; rw [hV]; exact gs_ne _ _ _ _ hj
      have hold : ∀ j, j ≠ n1.val → pent (back a2) t.val j = pent s1.pend t.val j := by
        intro j hj
        unfold pent
        rw [hVt, ha2, Std.Array.set_val_eq, gs_ne _ _ _ _ hj, ha1', hpend]
      have hnewe : pent (back a2) t.val n1.val = (s1.nobs.val : Int) := by
        unfold pent
        rw [hVt, ha2, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega), hi3']
      have hnn2v : nn2.val = n1.val + 1 := by rw [hnn2]
      have hi4v : i4.val = s1.nobs.val + 1 := by rw [hi4, hnobs]
      refine PSpec.mono (done_ { s2 with nobs := i4, pend := back a2 } nn2 ⟨?_, by show s2.obs.val.length = _; rw [hR.len]; exact hol,
        by show (back a2).val.length = _; rw [hV]; simp [hpend, hA.pend_len], by omega,
        by show i4.val = _; omega, ?_, ?_, hobsold, ?_⟩ (by omega) (le_max_of_le_right (by omega))) (fun r h => by cases r <;> exact h)
      · rw [hfr]; dsimp only; rw [hA.frame]
      · intro j hj
        show (back a2).val[j]! = _
        rw [hVo j hj, hpend]; exact hA.pend_other j hj
      · intro j hj
        show pent (back a2) t.val j = _
        rw [hold j (by omega)]; exact hA.row_old j hj
      · intro j h1 h2
        show pent (back a2) t.val j = _ ∧ NewOb w H T (s2.obs.val[s.nobs.val + (j - nn.val)]!)
        by_cases hj : j = n1.val
        · subst hj
          rw [hnewe, show s.nobs.val + (n1.val - nn.val) = s1.nobs.val by omega]
          exact ⟨rfl, hNew⟩
        · rw [hold j hj, hnewold j h1 (by omega)]
          exact hA.new j h1 (by omega)
  · simp only
    exact ⟨trivial, by simp, by simp, Added.refl _ _ _ _ _ _, by simp, le_max_left _ _⟩

theorem rows_loop5 : u2rs.search.Search.upd_crank_loop5 = u2rs.search.Search.upd_crank_loop1 := rfl

/-! ## The scans for the hat -/

set_option maxHeartbeats 1000000 in
/-- the backward scan (new head letter `d`) -/
theorem scan_back {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (b j : Std.I32) (hj : -(T : Int) ≤ j.val ∧ j.val < H) :
    u2rs.search.Search.upd_crank_loop0 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr 0#i32 b j ⦃ p =>
      0 ≤ p.1.val ∧ p.2.val = j.val - p.1.val ∧ -(T : Int) - 1 ≤ p.2.val ∧
      (∀ m : Int, p.2.val < m → m ≤ j.val → (s.lb.val[(60 + m).toNat]!).val = b.val) ∧
      (-(T : Int) ≤ p.2.val → (s.lb.val[(60 + p.2.val).toNat]!).val ≠ b.val) ⦄ := by
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hT := hL.hT
  unfold u2rs.search.Search.upd_crank_loop0
  apply loop.spec_decr_nat (fun q : Std.I32 × Std.I32 => (q.2.val + T + 1).toNat)
    (fun q => 0 ≤ q.1.val ∧ q.2.val = j.val - q.1.val ∧ -(T : Int) - 1 ≤ q.2.val ∧
      ∀ m : Int, q.2.val < m → m ≤ j.val → (s.lb.val[(60 + m).toNat]!).val = b.val)
  · rintro ⟨k1, j1⟩ ⟨hk, hj1, hlo, hall⟩
    simp only at hk hj1 hlo hall ⊢
    unfold u2rs.search.Search.upd_crank_loop0.body
    step as ⟨i27, hi27⟩
    by_cases hge : j1 >= i27
    swap
    · simp only [hge, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hlo, hall, fun h => ?_⟩
      exact absurd h (by scalar_tac)
    simp only [hge, ite_true]
    have hge' : -(T : Int) ≤ j1.val := by scalar_tac
    refine WP.spec_bind (lt_spec s j1 (by omega)) ?_
    intro i28 hi28
    have hi28v : i28.val = (s.lb.val[(60 + j1.val).toNat]!).val := by rw [hi28]
    by_cases heq : i28 = b
    swap
    · simp only [heq, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hlo, hall, fun _ e => heq (Std.IScalar.eq_of_val_eq ?_)⟩
      rw [hi28v]; exact e
    simp only [heq, ite_true]
    step as ⟨j2, hj2⟩
    step as ⟨k2, hk2⟩
    refine ⟨by omega, by omega, by omega, fun m h1 h2 => ?_, by omega⟩
    by_cases hm : m = j1.val
    · rw [hm, ← hi28v, heq]
    · exact hall m (by omega) h2
  · simp only
    exact ⟨by simp, by simp, by omega, fun m h1 h2 => by omega⟩

set_option maxHeartbeats 1000000 in
/-- the forward scan (new tail letter `u`) -/
theorem scan_fwd {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (b j : Std.I32) (hj : -(T : Int) ≤ j.val ∧ j.val ≤ H) :
    u2rs.search.Search.upd_crank_loop4 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr 0#i32 b j ⦃ p =>
      0 ≤ p.1.val ∧ p.2.val = j.val + p.1.val ∧ p.2.val ≤ H ∧
      (∀ m : Int, j.val ≤ m → m < p.2.val → (s.lb.val[(60 + m).toNat]!).val = b.val) ∧
      (p.2.val ≤ (H : Int) - 1 → (s.lb.val[(60 + p.2.val).toNat]!).val ≠ b.val) ⦄ := by
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hH := hL.hH
  unfold u2rs.search.Search.upd_crank_loop4
  apply loop.spec_decr_nat (fun q : Std.I32 × Std.I32 => (H - q.2.val).toNat)
    (fun q => 0 ≤ q.1.val ∧ q.2.val = j.val + q.1.val ∧ q.2.val ≤ H ∧
      ∀ m : Int, j.val ≤ m → m < q.2.val → (s.lb.val[(60 + m).toNat]!).val = b.val)
  · rintro ⟨k1, j1⟩ ⟨hk, hj1, hhi, hall⟩
    simp only at hk hj1 hhi hall ⊢
    unfold u2rs.search.Search.upd_crank_loop4.body
    step as ⟨i27, hi27⟩
    by_cases hle : j1 <= i27
    swap
    · simp only [hle, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hhi, hall, fun h => ?_⟩
      exact absurd h (by scalar_tac)
    simp only [hle, ite_true]
    have hle' : j1.val ≤ (H : Int) - 1 := by scalar_tac
    refine WP.spec_bind (lt_spec s j1 (by omega)) ?_
    intro i28 hi28
    have hi28v : i28.val = (s.lb.val[(60 + j1.val).toNat]!).val := by rw [hi28]
    by_cases heq : i28 = b
    swap
    · simp only [heq, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hhi, hall, fun _ e => heq (Std.IScalar.eq_of_val_eq ?_)⟩
      rw [hi28v]; exact e
    simp only [heq, ite_true]
    step as ⟨j2, hj2⟩
    step as ⟨k2, hk2⟩
    refine ⟨by omega, by omega, by omega, fun m h1 h2 => ?_, by omega⟩
    by_cases hm : m = j1.val
    · rw [hm, ← hi28v, heq]
    · exact hall m h1 (by omega)
  · simp only
    exact ⟨by simp, by simp, hj.2, fun m h1 h2 => by omega⟩

/-! ## `upd_crank` -/

/-- the post-condition of `upd_crank` -/
def CrankPost (w : List Nat) (H T : Nat) (s : Srch) (t nn : Nat) (p : (Bool × Std.Usize) × Srch) : Prop :=
  p.1.1 = true ∧ Added w H T s p.2 t nn p.1.2.val ∧ p.1.2.val ≤ nn + 2 ∧ p.1.2.val ≤ max nn 224

end Face
end U2rs
