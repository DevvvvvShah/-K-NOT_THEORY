import U2rs.Proofs.Update2
import U2rs.Proofs.Travel.Tour
import U2rs.Proofs.Face.Crank
import U2rs.Proofs.Lib.Node

/-! # `update2` up to its tail (surface A, partial-correctness form)

`Update2.update2_head` / `update2_tail` ask that `gwalk3` returns `ok` on every state that fits a frame (`WalkHyp`).
That is false: an epoch counter at its maximum makes `gwalk3` fail. Here `update2` is run only up to its tail:
`update2 s .. = upd2Tail0 s4 t nn4 r1` for a state `s4` whose tables are described, with the bounds on the number of
obligations (at most two new ones per step) and with the `gw` part known exactly. The tail is analysed on the call
that is actually made (`upd2Tail_ok`). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow u2rs

namespace U2rs

def withPend (s : Srch) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize)) (a : Std.Array Bool 58#usize) : Srch :=
  { s with pend := v, gw := { s.gw with wi_ok := a } }

/-- rule for a bind whose first part has a total spec, for any property of the whole program -/
theorem spec_bind_prop {α β : Type} {e : Result α} {f : α → Result β} {P : α → Prop} {Q : Result β → Prop}
    (h : e ⦃ x => P x ⦄) (hf : ∀ a, P a → Q (f a)) : Q (Aeneas.Std.bind e f) := by
  obtain ⟨a, rfl, ha⟩ := wp_spec_to_exists h
  have : Aeneas.Std.bind (ok a) f = f a := bind_ok a f
  rw [this]; exact hf a ha

/-- the prefix of `update2` (the filter loop and what it needs) -/
def upd2Pre (self : search.Search) (nx : Std.I32) :
    Result (Std.Usize × Std.Array Bool 58#usize × alloc.vec.Vec (Std.Array Std.I32 224#usize) × Std.Usize) := do
  let i ← self.nh + self.nt
  let t ← lift (IScalar.hcast .Usize i)
  let a ← Array.update self.gw.wi_ok t false
  let i1 ← t - 1#usize
  let no ← Array.index_usize self.npend i1
  let i2 ← cfg.cx nx
  let i3 ← i2 + 32#i32
  let nxb ← 1#u64 <<< i3
  let i4 ← cfg.cy nx
  let i5 ← i4 + 32#i32
  let nyb ← 1#u64 <<< i5
  let i6 ← cfg.cz nx
  let i7 ← i6 + 32#i32
  let nzb ← 1#u64 <<< i7
  let (v, nn) ←
    search.Search.update2_loop self.c self.allowed self.occ self.cinf 
      self.cobl 
      self.pb self.lb self.nh self.nt self.cnt self.fa self.la self.obs
      self.nobs self.pend self.npend self.ws self.nwit self.tour_giveup 
      self.st self.red self.out self.hd self.tl self.tst self.zr4 self.rayidx
      self.tk self.crs self.cmn self.cmx self.cdef self.nlo self.nhi 
      self.badl self.runm self.aot_l self.occ_clean self.dirs self.pos
      self.code self.split_depth self.replay_len self.replay self.collect_on
      self.collected self.gw.gh_ep self.gw.ghh self.gw.gct self.gw.w_m
      self.gw.w_k self.gw.w_r self.gw.w_tx self.gw.w_ty self.gw.w_tz
      self.gw.w_full self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_cell
      self.gw.w_st self.gw.w_cov self.gw.w_ob self.gw.w_states self.gw.w_hins
      self.gw.w_cins self.gw.w_hdp self.gw.w_nv self.gw.w_d self.gw.w_bv
      self.gw.w_br self.gw.w_brok self.gw.w_f self.gw.w_ne self.gw.w_ex
      self.gw.w_ey self.gw.w_ez self.gw.w_ne2 self.gw.w_fx self.gw.w_fy
      self.gw.w_fz self.gw.w_f2 self.gw.wc_l self.gw.wc_h self.gw.wc_bmn
      self.gw.wc_bmx self.gw.wg_ep self.gw.wg_epc self.gw.wi_c self.gw.wi_l
      self.gw.wi_dead a self.gw.cand_row self.gw.cand_off self.gw.cand_len
      self.gw.cand_t self.gw.wpc self.gw.w_fl self.gw.w_dead1 self.gw.w_cl
      self.gw.cell_c self.gw.w_ncl self.gw.w3_t0 self.gw.w3_t1 self.gw.msk
      self.gw.keep self.gw.ksz self.gw.kc self.gw.kns self.gw.kdm self.scr nx t no 0#usize nxb nyb nzb 0#usize
  ok (t, a, v, nn)

theorem bind_pre {α β γ : Type} {e : Result α} {g : α → Result β} {h : β → Result γ} {g' : α → Result γ}
    (H : ∀ x, g' x = g x >>= h) : (e >>= g') = ((e >>= g) >>= h) := by
  rw [bind_assoc_eq]; exact congrArg _ (funext H)

theorem update2_eq_pre (self : search.Search) (side li nx ofa ola r1 : Std.I32) :
    search.Search.update2 self side li nx ofa ola r1 =
      (upd2Pre self nx >>= fun x => upd2Mid self side li nx ofa ola r1 x.1 x.2.1 x.2.2.1 x.2.2.2) := by
  rw [update2_eq_split2]
  unfold update2Split2 upd2Pre
  repeat' refine bind_pre (fun _ => ?_)
  rename_i t a _ _ _ _ _ _ _ _ _ _ _ x
  obtain ⟨v, nn⟩ := x
  exact (bind_tc_ok (t, a, v, nn) (fun x => upd2Mid self side li nx ofa ola r1 x.1 x.2.1 x.2.2.1 x.2.2.2)).symm

set_option maxHeartbeats 1000000 in
theorem upd2Pre_spec (s : Srch) (H T nx : Nat) (P0 P_filt : List (List Nat)) (nxr : Std.I32)
    (hnx : nxr.val = nx) (hnx_lt : nx < 131072) (hnht : s.nh.val + s.nt.val = H + T + 1) (hnh0 : 0 ≤ s.nh.val)
    (hnt0 : 0 ≤ s.nt.val) (hHT : H + T ≤ maxN% - 1)
    (hpl : H + T + 1 < s.pend.val.length)
    (hno_room : (s.npend.val[H + T]!).val ≤ 224)
    (hP0 : PendRel s.obs s.pend (H + T) (s.npend.val[H + T]!).val P0)
    (hLt0 : PendLtNobs s.pend (H + T) (s.npend.val[H + T]!).val s.nobs.val)
    (hfilt : ∀ ob ∈ P0, nx ∉ ob → ob ∈ P_filt) :
    upd2Pre s nxr ⦃ x => x.1.val = H + T + 1 ∧ x.2.1 = s.gw.wi_ok.set x.1 false ∧
      x.2.2.1.val.length = s.pend.val.length ∧ (∀ j, j ≠ x.1.val → x.2.2.1.val[j]! = s.pend.val[j]!) ∧
      x.2.2.2.val ≤ (s.npend.val[H + T]!).val ∧
      PendRel s.obs x.2.2.1 x.1.val x.2.2.2.val P_filt ∧ PendLtNobs x.2.2.1 x.1.val x.2.2.2.val s.nobs.val ⦄ := by
  unfold upd2Pre
  have hnx0 : 0 ≤ nxr.val := by omega
  have hnx1 : nxr.val < 131072 := by omega
  step as ⟨i, hi⟩
  have hi_rng : 0 ≤ i.val ∧ i.val = H + T + 1 := by omega
  step as ⟨t, ht⟩
  have htv : t.val = H + T + 1 := by omega
  step as ⟨a, ha⟩
  step as ⟨i1, hi1⟩
  step as ⟨no, hno⟩
  have hi1_eq : i1.val = H + T := by omega
  have hno_eq : no = s.npend.val[H + T]! := by
    rw [hno, (gb s.npend.val i1.val (by simp; omega)).symm, hi1_eq]
  have hno_le : no.val ≤ 224 := by rw [hno_eq]; omega
  let* ⟨i2, hi2⟩ ← Geometry.cx_spec nxr hnx0
  step as ⟨i3, hi3⟩
  step as ⟨nxb, hnxbv, hnxb⟩
  let* ⟨i4, hi4⟩ ← Geometry.cy_spec nxr hnx0
  step as ⟨i5, hi5⟩
  step as ⟨nyb, hnybv, hnyb⟩
  let* ⟨i6, hi6⟩ ← Geometry.cz_spec nxr hnx0 hnx1
  step as ⟨i7, hi7⟩
  step as ⟨nzb, hnzbv, hnzb⟩
  have hbx : nxb.bv.getLsbD (cbit (L42.cx nxr.val.toNat)) = true := by
    have heq : cbit (L42.cx nxr.val.toNat) = i3.val.toNat := by unfold cbit; rw [hi3, hi2]
    have hbv : nxb.bv = (1#64 : BitVec 64) <<< i3.val.toNat := by
      apply BitVec.eq_of_toNat_eq
      change nxb.val = ((1#64 : BitVec 64) <<< i3.val.toNat).toNat
      rw [hnxbv, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hlt64 : i3.val.toNat < 64 := by omega
      simp [U64.size, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64, U64.numBits]
    rw [heq, show nxb.bv.getLsbD i3.val.toNat = ((1#64 : BitVec 64) <<< i3.val.toNat).getLsbD i3.val.toNat from
      congrArg (fun b => BitVec.getLsbD b i3.val.toNat) hbv]
    rw [one_shl_bit i3.val.toNat i3.val.toNat (by omega)]
    simp
  have hby : nyb.bv.getLsbD (cbit (L42.cy nxr.val.toNat)) = true := by
    have heq : cbit (L42.cy nxr.val.toNat) = i5.val.toNat := by unfold cbit; rw [hi5, hi4]
    have hbv : nyb.bv = (1#64 : BitVec 64) <<< i5.val.toNat := by
      apply BitVec.eq_of_toNat_eq
      change nyb.val = ((1#64 : BitVec 64) <<< i5.val.toNat).toNat
      rw [hnybv, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hlt64 : i5.val.toNat < 64 := by omega
      simp [U64.size, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64, U64.numBits]
    rw [heq, show nyb.bv.getLsbD i5.val.toNat = ((1#64 : BitVec 64) <<< i5.val.toNat).getLsbD i5.val.toNat from
      congrArg (fun b => BitVec.getLsbD b i5.val.toNat) hbv]
    rw [one_shl_bit i5.val.toNat i5.val.toNat (by omega)]
    simp
  have hbz : nzb.bv.getLsbD (cbit (L42.cz nxr.val.toNat)) = true := by
    have heq : cbit (L42.cz nxr.val.toNat) = i7.val.toNat := by unfold cbit; rw [hi7, hi6]
    have hbv : nzb.bv = (1#64 : BitVec 64) <<< i7.val.toNat := by
      apply BitVec.eq_of_toNat_eq
      change nzb.val = ((1#64 : BitVec 64) <<< i7.val.toNat).toNat
      rw [hnzbv, BitVec.toNat_shiftLeft, BitVec.toNat_ofNat]
      have hlt64 : i7.val.toNat < 64 := by omega
      simp [U64.size, Nat.shiftLeft_eq, Nat.mod_eq_of_lt hlt64, U64.numBits]
    rw [heq, show nzb.bv.getLsbD i7.val.toNat = ((1#64 : BitVec 64) <<< i7.val.toNat).getLsbD i7.val.toNat from
      congrArg (fun b => BitVec.getLsbD b i7.val.toNat) hbv]
    rw [one_shl_bit i7.val.toNat i7.val.toNat (by omega)]
    simp
  have hP0' : PendRel s.obs s.pend (t.val - 1) no.val P0 := by
    rw [show t.val - 1 = H + T by omega, hno_eq]; exact hP0
  have hLt0' : PendLtNobs s.pend (t.val - 1) no.val s.nobs.val := by
    rw [show t.val - 1 = H + T by omega, hno_eq]; exact hLt0
  have hpar : ∀ k < no.val, 0 ≤ pent s.pend (t.val - 1) k ∧
      ∃ h : (pent s.pend (t.val - 1) k).toNat < s.obs.val.length,
        ObWF (s.obs.val[(pent s.pend (t.val - 1) k).toNat]'h) := by
    intro k hk
    obtain ⟨h0, hlt, hwf, -⟩ := hP0' k hk
    exact ⟨h0, hlt, hwf⟩
  apply WP.spec_bind (u2loop_spec s a nxr t no nxb nyb nzb (by omega) (by omega) hno_le hnx0
    hbx hby hbz hpar)
  rintro ⟨v, nn⟩ ⟨hv_len, hv_old, hnn_le, hkeep⟩
  have hfilt' : ∀ ob ∈ P0, nxr.val.toNat ∉ ob → ob ∈ P_filt := by
    rw [show nxr.val.toNat = nx by omega]; exact hfilt
  obtain ⟨hPR_mid, hLt_mid⟩ := pendRel_of_u2loop hnx0 hP0' hLt0' hfilt' hkeep
  change ok _ ⦃ _ ⦄
  rw [WP.spec_ok]
  exact ⟨htv, ha, hv_len, hv_old, by rw [← hno_eq]; exact hnn_le, hPR_mid, hLt_mid⟩

/-! ## Obligations added by `-crank` and `-lib` -/

/-- new entries of row `t`, each with a site in the gap: the L42 pending list grows by one-site obligations -/
theorem pendRel_gap {s s' : Srch} {w : List Nat} {H T t nn nn' : Nat} {P : List (List Nat)}
    (hP : PendRel s.obs s.pend t nn P) (hold : PendLtNobs s.pend t nn s.nobs.val)
    (hlen : s'.obs.val.length = s.obs.val.length) (hnobs : s.nobs.val ≤ s'.nobs.val)
    (hrow : ∀ k < nn, pent s'.pend t k = pent s.pend t k)
    (hobs : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!)
    (hnew : ∀ k, nn ≤ k → k < nn' → 0 ≤ pent s'.pend t k ∧ pent s'.pend t k < s'.nobs.val ∧
      (pent s'.pend t k).toNat < s'.obs.val.length ∧ U2rs.Lib.NewOb w H T (s'.obs.val[(pent s'.pend t k).toNat]!)) :
    ∃ Q : List (List Nat), PendRel s'.obs s'.pend t nn' (P ++ Q) ∧ PendLtNobs s'.pend t nn' s'.nobs.val ∧
      ∀ ob ∈ Q, ∃ x, ob = [x] ∧ L42.SP.Gap w H T x := by
  have hx : ∀ k, ∃ x, nn ≤ k → k < nn' →
      L42.SP.Gap w H T x ∧ siteOf (s'.obs.val[(pent s'.pend t k).toNat]!) x := by
    intro k
    by_cases h : nn ≤ k ∧ k < nn'
    · obtain ⟨-, -, -, -, p, hp1, hp2, hs⟩ := hnew k h.1 h.2
      exact ⟨_, fun _ _ => ⟨⟨p, hp1, hp2, rfl⟩, hs⟩⟩
    · exact ⟨0, fun h1 h2 => absurd ⟨h1, h2⟩ h⟩
  choose f hf using hx
  refine ⟨(List.range (nn' - nn)).map (fun d => [f (nn + d)]), ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k < nn
    · obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hP k h
      have hlt := hold k h
      rw [hrow k h]
      have hl' : (pent s.pend t k).toNat < s'.obs.val.length := by rw [hlen]; exact hl
      have eo : s'.obs.val[(pent s.pend t k).toNat]'hl' = s.obs.val[(pent s.pend t k).toNat]'hl := by
        rw [← gb _ _ hl', ← gb _ _ hl]
        exact hobs _ (by omega)
      exact ⟨h0, hl', by rw [eo]; exact hwf, ob, List.mem_append_left _ hob, by rw [eo]; exact hs⟩
    · obtain ⟨c1, c2, c3, c4⟩ := hnew k (by omega) hk
      obtain ⟨-, hs⟩ := hf k (by omega) hk
      rw [gb _ _ c3] at c4 hs
      refine ⟨c1, c3, c4.1, [f k], List.mem_append_right _ (List.mem_map.2
        ⟨k - nn, List.mem_range.2 (by omega), by rw [show nn + (k - nn) = k by omega]⟩), fun x hx => ?_⟩
      rw [List.mem_singleton] at hx
      rw [hx]; exact hs
  · intro k hk
    by_cases h : k < nn
    · rw [hrow k h]
      have := hold k h
      omega
    · have := hnew k (by omega) hk
      omega
  · intro ob hob
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hob
    have hd' := List.mem_range.1 hd
    exact ⟨_, rfl, (hf (nn + d) (by omega) (by omega)).1⟩

theorem frame_of {s s' : Srch} {t : Nat} (e : s' = { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs })
    (hlen : s'.obs.val.length = s.obs.val.length) (hpl : s'.pend.val.length = s.pend.val.length)
    (hnobs : s.nobs.val ≤ s'.nobs.val) (hobs : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!)
    (hrow : ∀ j, j ≠ t → s'.pend.val[j]! = s.pend.val[j]!) : Update2Frame s s' t := by
  have fld : ∀ {α : Type} (g : Srch → α), g { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs } = g s →
      g s' = g s := fun g h => (congrArg g e).trans h
  exact
    { c := fld (·.c) rfl, allowed := fld (·.allowed) rfl, occ := fld (·.occ) rfl, cinf := fld (·.cinf) rfl
      cobl := fld (·.cobl) rfl, pb := fld (·.pb) rfl, lb := fld (·.lb) rfl, nh := fld (·.nh) rfl
      nt := fld (·.nt) rfl, cnt := fld (·.cnt) rfl, fa := fld (·.fa) rfl, la := fld (·.la) rfl
      hd := fld (·.hd) rfl, tl := fld (·.tl) rfl, cdef := fld (·.cdef) rfl, zr4 := fld (·.zr4) rfl
      rayidx := fld (·.rayidx) rfl, nlo := fld (·.nlo) rfl, nhi := fld (·.nhi) rfl
      obs_len := hlen
      obs_old := fun o h1 h2 ho => by
        rw [← gb _ _ h1, ← gb _ _ h2]; exact hobs o ho
      nobs_ge := hnobs, pend_len := hpl, pend_old := hrow
      npend_old := fun j _ => by rw [fld (·.npend) rfl] }

theorem step_ok {α β : Type} {x : Result α} {f : α → Result β} {P : α → Prop} {r : β}
    (hs : x ⦃ a => P a ⦄) (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ P a ∧ f a = ok r := by
  obtain ⟨a, ha, hP⟩ := wp_spec_to_exists hs
  rw [ha, bind_tc_ok] at h
  exact ⟨a, ha, hP, h⟩

/-- The tail of `update2` on the call that is made: if the obligations are fine and `aot_ok` accepts, an `ok` run
either skips the walk and accepts, or it is the negated answer of `gwalk3` on the state `s5`. -/
theorem upd2Tail_ok (s4 : Srch) (t nn4 : Std.Usize) (r1 : Std.I32) (l1 : Std.Array Std.I32 3#usize)
    (d : u2rs.search.Scr) (ht : t.val < 58) (haot : s4.c.aot = true) (hwalk : s4.c.walk = true)
    (htour : s4.c.tour = true → 2 ≤ nn4.val → ∀ r,
      u2rs.search.Search.tour_ok
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize }
        t s4.hd t nn4 r1 = ok r →
      U2rs.Travel.TourPost
        { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize } t.val r)
    (hfine : ∀ y, u2rs.search.Search.obs_fine_from { s4 with npend := s4.npend.set t nn4 } t 0#usize nn4 r1 = ok y → y = true)
    (haok : u2rs.search.Search.aot_ok { s4 with npend := s4.npend.set t nn4 } t nn4 =
      ok (true, { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1 }))
    {b : Bool} {s' : Srch} (h : upd2Tail0 s4 t nn4 r1 = ok (b, s')) :
    ∃ n ws scr g, ws.val.length = s4.ws.val.length ∧
    ((¬ (s4.c.walk_lo.val ≤ r1.val ∧ r1.val ≤ s4.c.walk_hi.val) ∧ b = true ∧
      s' = { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g }) ∨
    ((s4.c.walk_lo.val ≤ r1.val ∧ r1.val ≤ s4.c.walk_hi.val) ∧
      u2rs.gw3.Search.gwalk3
        { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g }
        r1 t nn4 = ok (!b, s'))) := by
  unfold upd2Tail0 at h
  obtain ⟨a1, -, ha1, h⟩ := step_ok (Std.Array.update_spec s4.npend t nn4 (by simp; omega)) h
  subst ha1
  obtain ⟨y, hy, h⟩ := ok_bind_inv h
  have hy' := hfine y hy
  subst hy'
  simp only [ite_true, haot] at h
  obtain ⟨⟨b1, s5⟩, h5, h⟩ := ok_bind_inv h
  have h5' := Aeneas.Std.Result.ok_injective (h5.symm.trans haok)
  rw [Prod.mk.injEq] at h5'
  obtain ⟨rfl, rfl⟩ := h5'
  change (if true = true then _ else _) = _ at h
  rw [if_pos rfl] at h
  obtain ⟨⟨x, back⟩, -, hback, h⟩ := step_ok (Array.index_mut_usize_spec s4.nwit t (by simp; omega)) h
  have hb2 : back = s4.nwit.set t := hback.2
  subst hb2
  set sN : Srch := { s4 with npend := s4.npend.set t nn4, scr := d, aot_l := l1, nwit := s4.nwit.set t 0#usize } with hsN
  -- the walk on any state that differs from `sN` in the witness rows, the scratch and the counter
  have walk : ∀ (n : Std.Array Std.Usize 58#usize) (ws : alloc.vec.Vec (Std.Array Std.I32 224#usize))
      (scr : u2rs.search.Scr) (g : Std.U64), ws.val.length = s4.ws.val.length →
      ∀ sT : Srch, sT = { sN with nwit := n, ws := ws, scr := scr, tour_giveup := g } →
      (if sT.c.walk = true then (if r1 >= sT.c.walk_lo then (if r1 <= sT.c.walk_hi then (do
          let (b3, s8) ← u2rs.gw3.Search.gwalk3 sT r1 t nn4
          if b3 then ok (false, s8) else ok (true, s8)) else ok (true, sT)) else ok (true, sT))
        else ok (true, sT)) = ok (b, s') →
      ∃ n ws scr g, ws.val.length = s4.ws.val.length ∧
      ((¬ (s4.c.walk_lo.val ≤ r1.val ∧ r1.val ≤ s4.c.walk_hi.val) ∧ b = true ∧
        s' = { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g }) ∨
      ((s4.c.walk_lo.val ≤ r1.val ∧ r1.val ≤ s4.c.walk_hi.val) ∧
        u2rs.gw3.Search.gwalk3
          { s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g }
          r1 t nn4 = ok (!b, s'))) := by
    intro n ws scr g hl sT hsT h
    have hc : sT.c = s4.c := by rw [hsT]
    rw [hc, if_pos hwalk] at h
    refine ⟨n, ws, scr, g, hl, ?_⟩
    have e : ({ s4 with npend := s4.npend.set t nn4, aot_l := l1, nwit := n, ws := ws, scr := scr, tour_giveup := g } : Srch) = sT := by rw [hsT]
    rw [e]
    by_cases hlo : r1 ≥ s4.c.walk_lo
    · have hlo' : s4.c.walk_lo.val ≤ r1.val := by scalar_tac
      by_cases hhi : r1 ≤ s4.c.walk_hi
      · have hhi' : r1.val ≤ s4.c.walk_hi.val := by scalar_tac
        right
        refine ⟨⟨hlo', hhi'⟩, ?_⟩
        rw [if_pos hlo, if_pos hhi] at h
        obtain ⟨⟨b2, s6⟩, hg, h⟩ := ok_bind_inv h
        rw [hg]
        cases b2 <;> simp at h <;> obtain ⟨rfl, rfl⟩ := h <;> rfl
      · have hhi' : ¬ r1.val ≤ s4.c.walk_hi.val := by scalar_tac
        left
        rw [if_pos hlo, if_neg hhi] at h
        have h' := Aeneas.Std.Result.ok_injective h
        rw [Prod.mk.injEq] at h'
        exact ⟨fun hc => hhi' hc.2, h'.1.symm, h'.2.symm⟩
    · have hlo' : ¬ s4.c.walk_lo.val ≤ r1.val := by scalar_tac
      left
      rw [if_neg hlo] at h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      exact ⟨fun hc => hlo' hc.1, h'.1.symm, h'.2.symm⟩
  have direct := walk sN.nwit sN.ws sN.scr sN.tour_giveup rfl sN rfl
  change (if s4.c.tour = true then _ else _) = _ at h
  by_cases ht2 : s4.c.tour = true
  · rw [if_pos ht2] at h
    by_cases h2 : nn4 >= 2#usize
    · rw [if_pos h2] at h
      have h2' : 2 ≤ nn4.val := by scalar_tac
      obtain ⟨⟨b2, s7⟩, hg, h⟩ := ok_bind_inv h
      have post := htour ht2 h2' _ hg
      obtain ⟨hb2t, n, ws, scr, g, hs7, -, -, hl⟩ := post
      change b2 = true at hb2t
      change s7 = _ at hs7
      subst hb2t
      change (if true = true then _ else _) = _ at h
      rw [if_pos rfl] at h
      exact walk n ws scr g hl s7 hs7 h
    · rw [if_neg h2] at h
      exact direct h
  · rw [if_neg ht2] at h
    exact direct h

end U2rs
