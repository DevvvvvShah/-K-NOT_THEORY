import U2rs.Proofs.Update2
import U2rs.Proofs.Travel.Tour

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
    (hnt0 : 0 ≤ s.nt.val) (hHT : H + T ≤ 47)
    (hpl : H + T + 1 < s.pend.val.length)
    (hno_room : (s.npend.val[H + T]!).val + 2 ≤ 224)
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
  have hnn_room : nn.val + 2 ≤ 224 := by
    have hno_r : no.val + 2 ≤ 224 := by rw [hno_eq]; exact hno_room
    exact Nat.le_trans (Nat.add_le_add_right hnn_le 2) hno_r
  change ok _ ⦃ _ ⦄
  rw [WP.spec_ok]
  exact ⟨htv, ha, hv_len, hv_old, by rw [← hno_eq]; exact hnn_le, hPR_mid, hLt_mid⟩

set_option maxHeartbeats 1000000 in
theorem upd2Mid_head_pre (s : Srch) (hI : Inv s) (st : L42.St) (occ : _root_.Array Bool)
    (nx d : Nat) (P_filt P1 P2 : List (List Nat))
    (li nxr ofa ola r1 : Std.I32) (t nn : Std.Usize)
    (a : Std.Array Bool 58#usize) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize))
    (hd6 : d < 6) (hli : li.val = st.H) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H + 1) (hnt : s.nt.val = st.T) (hHT : st.H + st.T ≤ 47)
    (ht_eq : t.val = st.H + st.T + 1)
    (hlb_new : (s.lb.val[(60 + (st.H : Int)).toNat]!).val = (d : Int))
    (hbL : st.backL.length = st.H + st.T) (hbV : st.backV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 + (st.H : Int) - 1 - p).toNat]!).val = (st.backL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.backL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 + (st.H : Int) - p).toNat]!).val = (st.backV[p]! : Int))
    (hcor : 1 ≤ st.H → (s.lb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hd.headD 0 : Int) ∧
      st.hd.headD 0 < 6 ∧ (s.pb.val[(60 + (st.H : Int) - 1).toNat]!).val = (st.hp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 + (st.H : Int) + 1).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ola.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.backL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ola.val = (st.H : Int) - 1 - p ∧ ax st.backL[p]! = ax d ∧
        ∀ p' < p, ax st.backL[p']! ≠ ax d))
    (hv_len : v.val.length = s.pend.val.length)
    (hv_old : ∀ j, j ≠ t.val → v.val[j]! = s.pend.val[j]!)
    (ht_pend : t.val < s.pend.val.length)
    (hnobs_room : s.nobs.val + 2 ≤ s.obs.val.length ∧ s.nobs.val + 2 ≤ 224)
    (hnn_room : nn.val + 2 ≤ 224)
    (hPR0 : PendRel s.obs v t.val nn.val P_filt)
    (hLt0 : PendLtNobs v t.val nn.val s.nobs.val)
    (hcurt : L42.addCurtain occ nx d false st.backL st.backV P_filt = some P1)
    (hpsi : L42.addCorner occ nx
      (if st.H ≥ 1 then L42.cornerSite (st.hd.headD 0) d (st.hp.getD 1 0) nx else none) P1 = some P2)
    (hcrank : s.c.crank = false) (htau : s.c.tau.val = 0) (hlib : s.c.lib = false) :
    (fun r => ∃ (s4 : Srch) (nn4 : Std.Usize), r = upd2Tail0 s4 t nn4 r1 ∧ Inv s4 ∧ Update2Frame s s4 t.val ∧
      PendRel s4.obs s4.pend t.val nn4.val P2 ∧ PendLtNobs s4.pend t.val nn4.val s4.nobs.val ∧
      nn4.val ≤ nn.val + 2 ∧ s4.nobs.val ≤ s.nobs.val + 2 ∧ 
      s4 = { s with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := { s.gw with wi_ok := a } }) (upd2Mid s 0#i32 li nxr ofa ola r1 t a v nn) := by
  generalize hQ : (fun r => ∃ (s4 : Srch) (nn4 : Std.Usize), r = upd2Tail0 s4 t nn4 r1 ∧ Inv s4 ∧ Update2Frame s s4 t.val ∧
      PendRel s4.obs s4.pend t.val nn4.val P2 ∧ PendLtNobs s4.pend t.val nn4.val s4.nobs.val ∧
      nn4.val ≤ nn.val + 2 ∧ s4.nobs.val ≤ s.nobs.val + 2 ∧ 
      s4 = { s with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := { s.gw with wi_ok := a } }) = Q
  unfold upd2Mid
  have hI0 : Inv { s with pend := v, gw := { s.gw with wi_ok := a } } :=
    { occ_len := hI.occ_len, cinf_len := hI.cinf_len, allowed_len := hI.allowed_len
      n_rng := hI.n_rng, nh_rng := hI.nh_rng, nt_rng := hI.nt_rng, nht_rng := hI.nht_rng
      cnt_rng := hI.cnt_rng, pos_ok := hI.pos_ok, pos_dist := hI.pos_dist
      nobs_rng := hI.nobs_rng }
  have hFr0 : Update2Frame s { s with pend := v, gw := { s.gw with wi_ok := a } } t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := hv_len, pend_old := hv_old, npend_old := fun _ _ => rfl }
  have hPR0' : PendRel ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend t.val nn.val P_filt := hPR0
  have hLt0' : PendLtNobs ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend
      t.val nn.val ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val := hLt0
  have hobs0_lt : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val <
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs.val.length := by show s.nobs.val < s.obs.val.length; omega
  have hobs0_224 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val < 224 := by show s.nobs.val < 224; omega
  have ht0_pend : t.val < ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend.val.length := by show t.val < v.val.length; omega
  have hnh0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nh.val = st.H + 1 := hnh
  have hnt0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nt.val = st.T := hnt
  have hlet0 : ∀ p < st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 + (st.H : Int) - 1 - p).toNat]!).val = (st.backL[p]! : Int) := hlet
  have hpos0 : ∀ p ≤ st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pb.val[(60 + (st.H : Int) - p).toNat]!).val = (st.backV[p]! : Int) := hpos
  have hocc0 : ∀ p < 131072, ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true) := hocc
  have halw0 : ∀ p, p < 131072 → ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).allowed.val[p]!).val ≠ 0 ↔ allowedR p = true) := halw
  have hlb0 : (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 + (st.H : Int)).toNat]!).val = (d : Int) := hlb_new
  have hnobs0_eq : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val = s.nobs.val := rfl
  have heq0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = withPend s v a := rfl
  generalize ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = s0 at heq0 hI0 hFr0 hPR0' hLt0' hobs0_lt hobs0_224 ht0_pend hnh0 hnt0 hlet0 hpos0 hocc0 halw0 hlb0 hnobs0_eq ⊢
  refine spec_bind_prop (Q := Q) (lt_spec s0 li (by omega)) ?_
  intro e he_eq
  have he : e.val = d := by
    rw [he_eq, hli]
    exact hlb0
  refine spec_bind_prop (Q := Q) (upd_curtain_head hI0 st occ nx d P_filt P1 li ofa ola e t nn
    hd6 he hli hnh0 hnt0 hHT hbL hbV hlet0 hsm hpos0 hocc0 halw0 hla
    hobs0_lt hobs0_224 ht0_pend (by omega) hcurt) ?_
  rintro ⟨⟨ok1, nn1⟩, self1⟩ ⟨hok1, hAdd1⟩
  subst hok1
  dsimp only at hAdd1
  have hI1 : Inv self1 := hAdd1.inv hI0 (by omega)
  have hFr01 : Update2Frame s0 self1 t.val := hAdd1.frame
  have hFr1 : Update2Frame s self1 t.val := hFr0.trans hFr01
  obtain ⟨hPR1, hLt1⟩ := hAdd1.pendRel hPR0' hLt0' (addCurtain_sub hcurt)
  have hnn1_le : nn1.val ≤ nn.val + 1 := by
    rcases hAdd1.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnobs1_le : self1.nobs.val ≤ s.nobs.val + 1 := by
    rcases hAdd1.2.2.2 with ⟨-, heq, -⟩ | ⟨-, hinc, -⟩
    · rw [heq, hnobs0_eq]; omega
    · omega
  refine spec_bind_prop (Q := Q) (upd_psi_head hI1 st occ nx d P1 P2 li nxr e t nn1
    hd6 he hli hnx (by rw [hFr1.nh]; exact hnh) (by rw [hFr1.nt]; exact hnt) hHT
    (by rw [hFr1.lb, hFr1.pb]; exact hcor) (by rw [hFr1.pb]; exact hnxp)
    (by rw [hFr1.occ]; exact hocc) (by rw [hFr1.allowed]; exact halw)
    (by rw [hFr1.obs_len]; omega) (by omega)
    (by rw [hFr1.pend_len]; exact ht_pend) (by omega) hpsi) ?_
  rintro ⟨⟨ok2, nn2⟩, self2⟩ ⟨hok2, hAdd2⟩
  subst hok2
  dsimp only at hAdd2
  have hI2 : Inv self2 := hAdd2.inv hI1 (by omega)
  have hFr2 : Update2Frame s self2 t.val := hFr1.trans hAdd2.frame
  obtain ⟨hPR2, hLt2⟩ := hAdd2.pendRel hPR1 hLt1 (addCorner_sub hpsi)
  have hnobs2_le : self2.nobs.val ≤ s.nobs.val + 2 := by
    rcases hAdd2.2.2.2 with ⟨-, heq, -⟩ | ⟨-, hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnn2_le2 : nn2.val ≤ nn.val + 2 := by
    rcases hAdd2.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnn2_le : nn2.val ≤ 224 := by
    rcases hAdd2.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  refine spec_bind_prop (Q := Q) (upd_crank_off self2 0#i32 li t nn2 e (by rw [hFr2.c]; exact hcrank)) ?_
  rintro _ rfl
  refine spec_bind_prop (Q := Q) (upd_tau_off self2 t r1 nn2 (by rw [hFr2.c]; exact htau)) ?_
  rintro _ rfl
  have e1 := hAdd1.1
  have e2 := hAdd2.1
  rw [← hQ]
  refine ⟨self2, nn2, upd2Tail_off self2 0#i32 li t nn2 r1 (by rw [hFr2.c]; exact hlib), hI2, hFr2, hPR2, hLt2, hnn2_le2, hnobs2_le, ?_⟩
  clear hQ
  generalize self2.obs = x1 at e2 ⊢
  generalize self2.nobs = x2 at e2 ⊢
  generalize self2.pend = x3 at e2 ⊢
  generalize self1.obs = y1 at e1
  generalize self1.nobs = y2 at e1
  generalize self1.pend = y3 at e1
  subst e2 e1 heq0
  rfl

set_option maxHeartbeats 1000000 in
theorem upd2Mid_tail_pre (s : Srch) (hI : Inv s) (st : L42.St) (occ : _root_.Array Bool)
    (nx d : Nat) (P_filt P1 P2 : List (List Nat))
    (li nxr ofa ola r1 : Std.I32) (t nn : Std.Usize)
    (a : Std.Array Bool 58#usize) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize))
    (hd6 : d < 6) (hli : li.val = -((st.T : Int) + 1)) (hnx : nxr.val = nx)
    (hnh : s.nh.val = st.H) (hnt : s.nt.val = st.T + 1) (hHT : st.H + st.T ≤ 47)
    (ht_eq : t.val = st.H + st.T + 1)
    (hlb_new : (s.lb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (d : Int))
    (hfL : st.fwdL.length = st.H + st.T) (hfV : st.fwdV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.fwdL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdV[p]! : Int))
    (hcor : 1 ≤ st.T → (s.lb.val[(60 - (st.T : Int)).toNat]!).val = (st.td.headD 0 : Int) ∧
      st.td.headD 0 < 6 ∧ (s.pb.val[(60 - (st.T : Int) + 1).toNat]!).val = (st.tp.getD 1 0 : Int))
    (hnxp : (s.pb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (nx : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ofa.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.fwdL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ofa.val = -(st.T : Int) + p ∧ ax st.fwdL[p]! = ax d ∧
        ∀ p' < p, ax st.fwdL[p']! ≠ ax d))
    (hv_len : v.val.length = s.pend.val.length)
    (hv_old : ∀ j, j ≠ t.val → v.val[j]! = s.pend.val[j]!)
    (ht_pend : t.val < s.pend.val.length)
    (hnobs_room : s.nobs.val + 2 ≤ s.obs.val.length ∧ s.nobs.val + 2 ≤ 224)
    (hnn_room : nn.val + 2 ≤ 224)
    (hPR0 : PendRel s.obs v t.val nn.val P_filt)
    (hLt0 : PendLtNobs v t.val nn.val s.nobs.val)
    (hcurt : L42.addCurtain occ nx d true st.fwdL st.fwdV P_filt = some P1)
    (hpsi : L42.addCorner occ nx
      (if st.T ≥ 1 then L42.cornerSite d (st.td.headD 0) nx (st.tp.getD 1 0) else none) P1 = some P2)
    (hcrank : s.c.crank = false) (htau : s.c.tau.val = 0) (hlib : s.c.lib = false) :
    (fun r => ∃ (s4 : Srch) (nn4 : Std.Usize), r = upd2Tail0 s4 t nn4 r1 ∧ Inv s4 ∧ Update2Frame s s4 t.val ∧
      PendRel s4.obs s4.pend t.val nn4.val P2 ∧ PendLtNobs s4.pend t.val nn4.val s4.nobs.val ∧
      nn4.val ≤ nn.val + 2 ∧ s4.nobs.val ≤ s.nobs.val + 2 ∧ 
      s4 = { s with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := { s.gw with wi_ok := a } }) (upd2Mid s 1#i32 li nxr ofa ola r1 t a v nn) := by
  generalize hQ : (fun r => ∃ (s4 : Srch) (nn4 : Std.Usize), r = upd2Tail0 s4 t nn4 r1 ∧ Inv s4 ∧ Update2Frame s s4 t.val ∧
      PendRel s4.obs s4.pend t.val nn4.val P2 ∧ PendLtNobs s4.pend t.val nn4.val s4.nobs.val ∧
      nn4.val ≤ nn.val + 2 ∧ s4.nobs.val ≤ s.nobs.val + 2 ∧ 
      s4 = { s with obs := s4.obs, nobs := s4.nobs, pend := s4.pend, gw := { s.gw with wi_ok := a } }) = Q
  unfold upd2Mid
  have hI0 : Inv { s with pend := v, gw := { s.gw with wi_ok := a } } :=
    { occ_len := hI.occ_len, cinf_len := hI.cinf_len, allowed_len := hI.allowed_len
      n_rng := hI.n_rng, nh_rng := hI.nh_rng, nt_rng := hI.nt_rng, nht_rng := hI.nht_rng
      cnt_rng := hI.cnt_rng, pos_ok := hI.pos_ok, pos_dist := hI.pos_dist
      nobs_rng := hI.nobs_rng }
  have hFr0 : Update2Frame s { s with pend := v, gw := { s.gw with wi_ok := a } } t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := hv_len, pend_old := hv_old, npend_old := fun _ _ => rfl }
  have hPR0' : PendRel ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend t.val nn.val P_filt := hPR0
  have hLt0' : PendLtNobs ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend
      t.val nn.val ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val := hLt0
  have hobs0_lt : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val <
      ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).obs.val.length := by show s.nobs.val < s.obs.val.length; omega
  have hobs0_224 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val < 224 := by show s.nobs.val < 224; omega
  have ht0_pend : t.val < ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pend.val.length := by show t.val < v.val.length; omega
  have hnh0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nh.val = st.H := hnh
  have hnt0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nt.val = st.T + 1 := hnt
  have hlet0 : ∀ p < st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdL[p]! : Int) := hlet
  have hpos0 : ∀ p ≤ st.H + st.T, (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).pb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdV[p]! : Int) := hpos
  have hocc0 : ∀ p < 131072, ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true) := hocc
  have halw0 : ∀ p, p < 131072 → ((({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).allowed.val[p]!).val ≠ 0 ↔ allowedR p = true) := halw
  have hlb0 : (({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).lb.val[(60 - ((st.T : Int) + 1)).toNat]!).val = (d : Int) := hlb_new
  have hnobs0_eq : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch).nobs.val = s.nobs.val := rfl
  have heq0 : ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = withPend s v a := rfl
  generalize ({ s with pend := v, gw := { s.gw with wi_ok := a } } : Srch) = s0 at heq0 hI0 hFr0 hPR0' hLt0' hobs0_lt hobs0_224 ht0_pend hnh0 hnt0 hlet0 hpos0 hocc0 halw0 hlb0 hnobs0_eq ⊢
  refine spec_bind_prop (Q := Q) (lt_spec s0 li (by omega)) ?_
  intro e he_eq
  have he : e.val = d := by
    rw [he_eq]
    rw [show (60 + li.val).toNat = (60 - ((st.T : Int) + 1)).toNat by omega]
    exact hlb0
  refine spec_bind_prop (Q := Q) (upd_curtain_tail hI0 st occ nx d P_filt P1 li ofa ola e t nn
    hd6 he hli hnh0 hnt0 hHT hfL hfV hlet0 hsm hpos0 hocc0 halw0 hla
    hobs0_lt hobs0_224 ht0_pend (by omega) hcurt) ?_
  rintro ⟨⟨ok1, nn1⟩, self1⟩ ⟨hok1, hAdd1⟩
  subst hok1
  dsimp only at hAdd1
  have hI1 : Inv self1 := hAdd1.inv hI0 (by omega)
  have hFr1 : Update2Frame s self1 t.val := hFr0.trans hAdd1.frame
  obtain ⟨hPR1, hLt1⟩ := hAdd1.pendRel hPR0' hLt0' (addCurtain_sub hcurt)
  have hnn1_le : nn1.val ≤ nn.val + 1 := by
    rcases hAdd1.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnobs1_le : self1.nobs.val ≤ s.nobs.val + 1 := by
    rcases hAdd1.2.2.2 with ⟨-, heq, -⟩ | ⟨-, hinc, -⟩
    · rw [heq, hnobs0_eq]; omega
    · omega
  refine spec_bind_prop (Q := Q) (upd_psi_tail hI1 st occ nx d P1 P2 li nxr e t nn1
    hd6 he hli hnx (by rw [hFr1.nh]; exact hnh) (by rw [hFr1.nt]; exact hnt) hHT
    (by rw [hFr1.lb, hFr1.pb]; exact hcor) (by rw [hFr1.pb]; exact hnxp)
    (by rw [hFr1.occ]; exact hocc) (by rw [hFr1.allowed]; exact halw)
    (by rw [hFr1.obs_len]; omega) (by omega)
    (by rw [hFr1.pend_len]; exact ht_pend) (by omega) hpsi) ?_
  rintro ⟨⟨ok2, nn2⟩, self2⟩ ⟨hok2, hAdd2⟩
  subst hok2
  dsimp only at hAdd2
  have hI2 : Inv self2 := hAdd2.inv hI1 (by omega)
  have hFr2 : Update2Frame s self2 t.val := hFr1.trans hAdd2.frame
  obtain ⟨hPR2, hLt2⟩ := hAdd2.pendRel hPR1 hLt1 (addCorner_sub hpsi)
  have hnobs2_le : self2.nobs.val ≤ s.nobs.val + 2 := by
    rcases hAdd2.2.2.2 with ⟨-, heq, -⟩ | ⟨-, hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnn2_le2 : nn2.val ≤ nn.val + 2 := by
    rcases hAdd2.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  have hnn2_le : nn2.val ≤ 224 := by
    rcases hAdd2.2.2.2 with ⟨heq, -⟩ | ⟨hinc, -⟩
    · rw [heq]; omega
    · omega
  refine spec_bind_prop (Q := Q) (upd_crank_off self2 1#i32 li t nn2 e (by rw [hFr2.c]; exact hcrank)) ?_
  rintro _ rfl
  refine spec_bind_prop (Q := Q) (upd_tau_off self2 t r1 nn2 (by rw [hFr2.c]; exact htau)) ?_
  rintro _ rfl
  have e1 := hAdd1.1
  have e2 := hAdd2.1
  rw [← hQ]
  refine ⟨self2, nn2, upd2Tail_off self2 1#i32 li t nn2 r1 (by rw [hFr2.c]; exact hlib), hI2, hFr2, hPR2, hLt2, hnn2_le2, hnobs2_le, ?_⟩
  clear hQ
  generalize self2.obs = x1 at e2 ⊢
  generalize self2.nobs = x2 at e2 ⊢
  generalize self2.pend = x3 at e2 ⊢
  generalize self1.obs = y1 at e1
  generalize self1.nobs = y2 at e1
  generalize self1.pend = y3 at e1
  subst e2 e1 heq0
  rfl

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
