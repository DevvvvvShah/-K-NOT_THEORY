import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.Geometry

/-! # `w_h` writes only the lazy rows, is never negative, and is positive away from the end

Both facts hold for every state and every argument, with no table invariant. The cache `ghh` needs them: `w_hc` stores
`w_h` in the low byte of an entry, and a negative value would spread into the epoch bits. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkTables

/-- `w_brow` writes `w_br` and `w_brok` only -/
theorem w_brow_frame (s : Srch) (rem : Std.Usize) {s' : Srch} (hok : u2rs.gw3.Search.w_brow s rem = ok s') :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } := by
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hrow : ∃ row1, res = packBrow s row1 := by
    unfold u2rs.gw3.Search.w_brow_loop at hloop
    refine loop_ok_inv (fun p => u2rs.gw3.Search.w_brow_loop.body s rem p.1 p.2) (fun _ => True)
      (fun r => ∃ row1, r = packBrow s row1) ?_ _ res trivial hloop
    rintro ⟨row, j⟩ cf _ hbody
    dsimp only at hbody
    unfold u2rs.gw3.Search.w_brow_loop.body at hbody
    split at hbody
    · obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      simp only [lift, bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      have := Aeneas.Std.Result.ok_injective hbody
      subst this
      trivial
    · have := Aeneas.Std.Result.ok_injective hbody
      subst this
      exact ⟨row, rfl⟩
  obtain ⟨row1, hp⟩ := hrow
  rw [hp] at hok
  dsimp only [packBrow] at hok
  obtain ⟨⟨_, fb⟩, _, hok⟩ := bind_eq_ok hok
  obtain ⟨a, _, hok⟩ := bind_eq_ok hok
  rw [← Aeneas.Std.Result.ok_injective hok]

theorem iadd_val {x y z : Std.I32} (h : x + y = ok z) : z.val = x.val + y.val := by
  have H := IScalar.add_equiv x y; rw [h] at H; exact H.2.1

theorem ent_dist_pos (s : Srch) (x y z : Std.I32) {d : Std.I32} (h : u2rs.gw3.Search.ent_dist s x y z = ok d) :
    1 ≤ d.val := by
  unfold u2rs.gw3.Search.ent_dist at h
  simp only [lift, bind_ok] at h
  obtain ⟨⟨g, hit⟩, _, h⟩ := bind_eq_ok h
  change (if hit = true then _ else _) = _ at h
  split at h
  · rw [← Aeneas.Std.Result.ok_injective h]; decide
  split at h
  · rw [← Aeneas.Std.Result.ok_injective h]; unfold u2rs.gw3.WINF; decide
  obtain ⟨nc, _, h⟩ := bind_eq_ok h
  obtain ⟨best, hb, h⟩ := bind_eq_ok h
  have hbest : 0 ≤ best.val := by
    unfold u2rs.gw3.Search.ent_dist_loop1 at hb
    refine loop_ok_inv (fun p => u2rs.gw3.Search.ent_dist_loop1.body g.w_fx g.w_fy g.w_fz (IScalar.cast .I16 x)
      (IScalar.cast .I16 y) (IScalar.cast .I16 z) nc p.1 p.2)
      (fun p => 0 ≤ p.1.val) (fun r => 0 ≤ r.val) ?_ _ best (by show 0 ≤ u2rs.gw3.WINF.val; unfold u2rs.gw3.WINF; decide) hb
    rintro ⟨b, c⟩ cf hb0 hbody
    dsimp only at hb0 hbody
    unfold u2rs.gw3.Search.ent_dist_loop1.body at hbody
    split at hbody
    swap
    · have := Aeneas.Std.Result.ok_injective hbody; subst this; exact hb0
    obtain ⟨b1, hin, hbody⟩ := bind_eq_ok hbody
    obtain ⟨c1, _, hbody⟩ := bind_eq_ok hbody
    have := Aeneas.Std.Result.ok_injective hbody; subst this
    show 0 ≤ b1.val
    unfold u2rs.gw3.Search.ent_dist_loop1_loop0 at hin
    refine loop_ok_inv (fun p => u2rs.gw3.Search.ent_dist_loop1_loop0.body g.w_fx g.w_fy g.w_fz (IScalar.cast .I16 x)
      (IScalar.cast .I16 y) (IScalar.cast .I16 z) c p.1 p.2)
      (fun p => 0 ≤ p.1.val) (fun r => 0 ≤ r.val) ?_ _ b1 hb0 hin
    rintro ⟨m, l⟩ cf hm hin
    dsimp only at hm hin
    unfold u2rs.gw3.Search.ent_dist_loop1_loop0.body at hin
    split at hin
    swap
    · have := Aeneas.Std.Result.ok_injective hin; subst this; exact hm
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨d1, _, hin⟩ := bind_eq_ok hin
    obtain ⟨e1, he1, hin⟩ := bind_eq_ok hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨d2, _, hin⟩ := bind_eq_ok hin
    obtain ⟨e2, he2, hin⟩ := bind_eq_ok hin
    obtain ⟨s1, hs1, hin⟩ := bind_eq_ok hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨_, _, hin⟩ := bind_eq_ok hin
    obtain ⟨d3, _, hin⟩ := bind_eq_ok hin
    obtain ⟨e3, he3, hin⟩ := bind_eq_ok hin
    obtain ⟨s2, hs2, hin⟩ := bind_eq_ok hin
    simp only [lift, bind_ok] at hin
    obtain ⟨l1, _, hin⟩ := bind_eq_ok hin
    have := Aeneas.Std.Result.ok_injective hin; subst this
    have a1 := i16_abs_eq_ok he1
    have a2 := i16_abs_eq_ok he2
    have a3 := i16_abs_eq_ok he3
    have v1 : s1.val = e1.val + e2.val := by
      have H := IScalar.add_equiv e1 e2; rw [hs1] at H; exact H.2.1
    have v2 : s2.val = s1.val + e3.val := by
      have H := IScalar.add_equiv s1 e3; rw [hs2] at H; exact H.2.1
    show 0 ≤ (core.cmp.impls.OrdI16.min m s2).val
    rw [ordI16_min_val]
    have := abs_nonneg d1.val
    have := abs_nonneg d2.val
    have := abs_nonneg d3.val
    omega
  try simp only [lift, bind_ok] at h
  have := iadd_val h
  have e : (IScalar.cast .I32 best).val = best.val := i16_cast_i32_val best
  have h2 : (2#i32 : Std.I32).val = 2 := rfl
  omega

theorem ent_dist_nonneg (s : Srch) (x y z : Std.I32) {d : Std.I32} (h : u2rs.gw3.Search.ent_dist s x y z = ok d) :
    0 ≤ d.val := le_trans (by decide) (ent_dist_pos s x y z h)

theorem isub_val {x y z : Std.I32} (h : x - y = ok z) : z.val = x.val - y.val := by
  have H := IScalar.sub_equiv x y; rw [h] at H; exact H.2.1

/-- `w_h` frame, sign, and positivity at every cell but the end -/
theorem w_h_frame_bounds (s : Srch) (q : Std.I32) (mask : Std.U32) {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧ 0 ≤ h.val ∧
      (0 ≤ q.val → q.val < 131072 →
        ¬ (s.gw.w_tx.val = L42.cx q.val.toNat ∧ s.gw.w_ty.val = L42.cy q.val.toNat ∧
          s.gw.w_tz.val = L42.cz q.val.toNat) → 1 ≤ h.val) := by
  unfold u2rs.gw3.Search.w_h at hok
  split at hok
  · unfold u2rs.gw3.Search.w_hv at hok
    obtain ⟨x, _, hok⟩ := bind_eq_ok hok
    obtain ⟨y, _, hok⟩ := bind_eq_ok hok
    obtain ⟨z, _, hok⟩ := bind_eq_ok hok
    obtain ⟨e, he, hok⟩ := bind_eq_ok hok
    have hpe := ent_dist_pos _ _ _ _ he
    have h0 : 0 ≤ e.val := by omega
    split at hok
    · replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, h0, fun _ _ _ => hpe⟩
    simp only [lift, bind_ok] at hok
    obtain ⟨b, _, hok⟩ := bind_eq_ok hok
    obtain ⟨self1, h1, hok⟩ := bind_eq_ok hok
    have f1 : self1 = { s with gw := { s.gw with w_br := self1.gw.w_br, w_brok := self1.gw.w_brok } } := by
      split at h1
      · rw [← Aeneas.Std.Result.ok_injective h1]
      · exact w_brow_frame _ _ h1
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    obtain ⟨best, _, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    split at hok
    · rename_i hgt
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have : e.val < (IScalar.cast .I32 best).val := hgt
      exact ⟨f1, by omega, fun _ _ _ => by omega⟩
    · replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨f1, h0, fun _ _ _ => hpe⟩
  · obtain ⟨x, hx, hok⟩ := bind_eq_ok hok
    obtain ⟨y, hy, hok⟩ := bind_eq_ok hok
    obtain ⟨z, hz, hok⟩ := bind_eq_ok hok
    obtain ⟨d1, hd1, hok⟩ := bind_eq_ok hok
    obtain ⟨e1, he1, hok⟩ := bind_eq_ok hok
    obtain ⟨d2, hd2, hok⟩ := bind_eq_ok hok
    obtain ⟨e2, he2, hok⟩ := bind_eq_ok hok
    obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
    obtain ⟨d3, hd3, hok⟩ := bind_eq_ok hok
    obtain ⟨e3, he3, hok⟩ := bind_eq_ok hok
    obtain ⟨h1, hh1, hok⟩ := bind_eq_ok hok
    have hn : 0 ≤ h1.val := by
      have a1 := i32_abs_eq_ok he1
      have a2 := i32_abs_eq_ok he2
      have a3 := i32_abs_eq_ok he3
      have v1 := iadd_val ht
      have v2 := iadd_val hh1
      have := abs_nonneg d1.val
      have := abs_nonneg d2.val
      have := abs_nonneg d3.val
      omega
    have hp : 0 ≤ q.val → q.val < 131072 →
        ¬ (s.gw.w_tx.val = L42.cx q.val.toNat ∧ s.gw.w_ty.val = L42.cy q.val.toNat ∧
          s.gw.w_tz.val = L42.cz q.val.toNat) → 1 ≤ h1.val := by
      intro q0 q1 hne
      have cx := (ok_of_spec (U2rs.Geometry.cx_spec q q0) hx).1
      have cy := (ok_of_spec (U2rs.Geometry.cy_spec q q0) hy).1
      have cz := (ok_of_spec (U2rs.Geometry.cz_spec q q0 q1) hz).1
      have a1 := i32_abs_eq_ok he1
      have a2 := i32_abs_eq_ok he2
      have a3 := i32_abs_eq_ok he3
      have v1 := iadd_val ht
      have v2 := iadd_val hh1
      have s1 := isub_val hd1
      have s2 := isub_val hd2
      have s3 := isub_val hd3
      by_contra hc
      have n1 := abs_nonneg d1.val
      have n2 := abs_nonneg d2.val
      have n3 := abs_nonneg d3.val
      have z1 : d1.val = 0 := abs_eq_zero.mp (by omega)
      have z2 : d2.val = 0 := abs_eq_zero.mp (by omega)
      have z3 : d3.val = 0 := abs_eq_zero.mp (by omega)
      exact hne ⟨by omega, by omega, by omega⟩
    split at hok
    · replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨rfl, hn, hp⟩
    obtain ⟨v1, _, hok⟩ := bind_eq_ok hok
    obtain ⟨h2, hh2, hok⟩ := bind_eq_ok hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    suffices hle : h1.val ≤ h2.val from ⟨rfl, by omega, fun a b c => le_trans (hp a b c) hle⟩
    unfold u2rs.gw3.Search.w_h_loop1 at hh2
    refine loop_ok_inv (fun p => u2rs.gw3.Search.w_h_loop1.body s.gw.w_k s.gw.w_ob mask v1 p.1 p.2)
      (fun p => h1.val ≤ p.1.val) (fun r => h1.val ≤ r.val) ?_ _ _ (le_refl h1.val) hh2
    rintro ⟨m, o⟩ cf hm hbody
    dsimp only at hm hbody
    unfold u2rs.gw3.Search.w_h_loop1.body at hbody
    split at hbody
    swap
    · have := Aeneas.Std.Result.ok_injective hbody; subst this; exact hm
    obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    split at hbody
    · obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨mn1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨m1, hm1, hbody⟩ := bind_eq_ok hbody
      obtain ⟨o1, _, hbody⟩ := bind_eq_ok hbody
      have := Aeneas.Std.Result.ok_injective hbody; subst this
      show h1.val ≤ m1.val
      split at hm1
      · rename_i hgt
        rw [← Aeneas.Std.Result.ok_injective hm1]
        have : m.val < mn1.val := hgt
        omega
      · rw [← Aeneas.Std.Result.ok_injective hm1]; exact hm
    · obtain ⟨o1, _, hbody⟩ := bind_eq_ok hbody
      have := Aeneas.Std.Result.ok_injective hbody; subst this
      exact hm

/-- **`w_h` frame and sign**, for every state and argument -/
theorem w_h_frame_nonneg (s : Srch) (q : Std.I32) (mask : Std.U32) {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧ 0 ≤ h.val :=
  ⟨(w_h_frame_bounds s q mask hok).1, (w_h_frame_bounds s q mask hok).2.1⟩

/-- `w_h` is positive at every cell but the end `(w_tx, w_ty, w_tz)` -/
theorem w_h_pos (s : Srch) (q : Std.I32) (mask : Std.U32) {h : Std.I32} {s' : Srch}
    (h0 : 0 ≤ q.val) (h1 : q.val < 131072)
    (hne : ¬ (s.gw.w_tx.val = L42.cx q.val.toNat ∧ s.gw.w_ty.val = L42.cy q.val.toNat ∧
      s.gw.w_tz.val = L42.cz q.val.toNat))
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) : 1 ≤ h.val :=
  (w_h_frame_bounds s q mask hok).2.2 h0 h1 hne

theorem shl_val40 {x y : Std.U64} (h : x <<< 40#i32 = ok y) : y.val = (x.val * 2 ^ 40) % 2 ^ 64 := by
  have hs : x <<< 40#i32 ⦃ y => y.val = (x.val * 2 ^ 40) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

theorem shl_val8 {x y : Std.U64} (h : x <<< 8#i32 = ok y) : y.val = (x.val * 2 ^ 8) % 2 ^ 64 := by
  have hs : x <<< 8#i32 ⦃ y => y.val = (x.val * 2 ^ 8) % 2 ^ 64 ⦄ := by
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

/-- an entry `(ep << 40) | (key << 8) | hv` has epoch `ep` -/
theorem entry_epoch {ep key hv : Nat} (hkey : key < 2 ^ 32) (hhv : hv < 2 ^ 8) :
    ((ep <<< 40) ||| (key <<< 8) ||| hv) / 2 ^ 40 = ep := by
  apply Nat.eq_of_testBit_eq; intro j
  rw [← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight, Nat.testBit_or, Nat.testBit_or,
    Nat.testBit_shiftLeft, Nat.testBit_shiftLeft]
  have h2 : key.testBit (40 + j - 8) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hkey (Nat.pow_le_pow_right (by omega) (by omega)))
  have h3 : hv.testBit (40 + j) = false :=
    Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hhv (Nat.pow_le_pow_right (by omega) (by omega)))
  simp [h2, h3]

/-- the epoch of the cache is that of `s`, and at most one entry, of the current epoch, is written -/
def HcWrite (s s' : Srch) : Prop :=
  s'.gw.gh_ep = s.gw.gh_ep ∧
    (s'.gw.ghh = s.gw.ghh ∨ ∃ (i : Std.Usize) (v : Std.U64), s'.gw.ghh = s.gw.ghh.set i v ∧
      v.val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215)

theorem w_hc_write (s : Srch) (r : Std.I32) (m2 : Std.U32) {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) : HcWrite s s' := by
  unfold u2rs.gw3.Search.w_hc at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i1, _, hok⟩ := bind_eq_ok hok
  obtain ⟨key, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, _, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hep_v : (UScalar.cast UScalarTy.U64 (s.gw.gh_ep &&& 16777215#u32)).val =
      s.gw.gh_ep.val &&& 16777215 := by
    rw [u32_cast_u64_val]
    show (s.gw.gh_ep &&& 16777215#u32).bv.toNat = _
    rw [UScalar.bv_and, BitVec.toNat_and]
    rfl
  have hep_lt : (s.gw.gh_ep.val &&& 16777215) < 2 ^ 24 := by
    have h1 : s.gw.gh_ep.val &&& 16777215 ≤ 16777215 := Nat.and_le_right
    omega
  have hloop_spec : ∃ h_out s_out, res = (h_out, packSearch s_out) ∧ HcWrite s s_out := by
    unfold u2rs.gw3.Search.w_hc_loop at hloop
    refine loop_ok_inv
      (fun hsh1 => u2rs.gw3.Search.w_hc_loop.body s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
        s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out
        s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm
        s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on
        s.collected s.gw.gh_ep s.gw.ghh s.gw.gct s.gw.w_m s.gw.w_k s.gw.w_r s.gw.w_tx s.gw.w_ty
        s.gw.w_tz s.gw.w_full s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st s.gw.w_cov
        s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv
        s.gw.w_br s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey s.gw.w_ez s.gw.w_ne2
        s.gw.w_fx s.gw.w_fy s.gw.w_fz s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx
        s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead s.gw.wi_ok s.gw.cand_row
        s.gw.cand_off s.gw.cand_len s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl
        s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr r m2 key
        (UScalar.cast .U64 (s.gw.gh_ep &&& 16777215#u32)) hsh1)
      (fun _ => True)
      (fun p => ∃ h_out s_out, p = (h_out, packSearch s_out) ∧ HcWrite s s_out)
      ?_ (UScalar.cast .Usize i3) res trivial hloop
    intro hsh1 cf _ hbody
    unfold u2rs.gw3.Search.w_hc_loop.body at hbody
    obtain ⟨e, _, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i35, _, hbody⟩ := bind_eq_ok hbody
    split at hbody
    · obtain ⟨⟨h_val, s1⟩, hh_call, hbody⟩ := bind_eq_ok hbody
      obtain ⟨hins1, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨cap4, _, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      obtain ⟨hs1, hnn⟩ := w_h_frame_nonneg _ _ _ hh_call
      have g1 : s1.gw.gh_ep = s.gw.gh_ep := by rw [hs1]
      have g2 : s1.gw.ghh = s.gw.ghh := by rw [hs1]
      split at hbody
      · have := Aeneas.Std.Result.ok_injective hbody; subst this
        exact ⟨h_val, { s1 with gw := { s1.gw with w_hins := hins1 } }, rfl, g1, Or.inl g2⟩
      · obtain ⟨h1, hh1, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        obtain ⟨i40, hi40, hbody⟩ := bind_eq_ok hbody
        obtain ⟨i42, hi42, hbody⟩ := bind_eq_ok hbody
        obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        have := Aeneas.Std.Result.ok_injective hbody; subst this
        have hh1p : 0 ≤ h1.val ∧ h1.val ≤ 255 := by
          split at hh1
          · rw [← Aeneas.Std.Result.ok_injective hh1]; decide
          · rename_i hle
            rw [← Aeneas.Std.Result.ok_injective hh1]
            have : ¬ (255 : Int) < h_val.val := hle
            exact ⟨hnn, by omega⟩
        have hhv : (IScalar.hcast UScalarTy.U64 h1).val = h1.val.toNat := i32_hcast_u64_val h1 hh1p.1
        have v40 : i40.val = (s.gw.gh_ep.val &&& 16777215) <<< 40 := by
          have h := shl_val40 hi40
          rw [hep_v, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have v42 : i42.val = key.val <<< 8 := by
          have hkv : (UScalar.cast UScalarTy.U64 key).val = key.val := u32_cast_u64_val key
          have hkl : key.val < 2 ^ 32 := key.bv.isLt
          have h := shl_val8 hi42
          rw [hkv, Nat.mod_eq_of_lt (by omega), ← Nat.shiftLeft_eq] at h
          exact h
        have hent : ((i40 ||| i42) ||| IScalar.hcast .U64 h1).val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 := by
          have e1 : ((i40 ||| i42) ||| IScalar.hcast .U64 h1).val =
              ((s.gw.gh_ep.val &&& 16777215) <<< 40) ||| (key.val <<< 8) ||| h1.val.toNat := by
            show (((i40 ||| i42) ||| IScalar.hcast .U64 h1).bv.toNat) = _
            rw [UScalar.bv_or, UScalar.bv_or, BitVec.toNat_or, BitVec.toNat_or]
            show (i40.val ||| i42.val) ||| (IScalar.hcast .U64 h1).val = _
            rw [v40, v42, hhv]
          rw [e1]
          exact entry_epoch (show key.val < 2 ^ 32 from key.bv.isLt) (by omega)
        have hfb_eq : fb ((i40 ||| i42) ||| IScalar.hcast .U64 h1) =
            s1.gw.ghh.set hsh1 ((i40 ||| i42) ||| IScalar.hcast .U64 h1) := by
          rw [alloc.vec.Vec.index_mut_slice_index] at hfb
          unfold alloc.vec.Vec.index_mut_usize at hfb
          obtain ⟨x, _, hfb⟩ := bind_eq_ok hfb
          replace hfb := Aeneas.Std.Result.ok_injective hfb
          obtain ⟨_, rfl⟩ := Prod.mk.inj hfb
          rfl
        refine ⟨h_val, { s1 with gw := { s1.gw with ghh := fb _, w_hins := hins1 } }, rfl, g1,
          Or.inr ⟨hsh1, _, ?_, hent⟩⟩
        show fb _ = _
        rw [hfb_eq, g2]
    · obtain ⟨i36, _, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      split at hbody
      · have := Aeneas.Std.Result.ok_injective hbody; subst this
        exact ⟨_, s, rfl, rfl, Or.inl rfl⟩
      · obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        try simp only [lift, bind_ok] at hbody
        have := Aeneas.Std.Result.ok_injective hbody; subst this
        trivial
  obtain ⟨h_out, s_out, e, hw⟩ := hloop_spec
  rw [e] at hok
  dsimp only [packSearch] at hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  exact hw

end U2rs.WalkFinish
