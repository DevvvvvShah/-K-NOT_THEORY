import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.Heuristic

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 5. Goal 1b: `wc_prep_spec` and `wc_pass_spec` -/

/-- Invariant of `wc_l` and `wc_h` after `wc_prep`: for each axis `q < 3`,
`wc_l[q][0] = 100`, `wc_h[q][0] = -100`, and for every non-empty remaining set `rem`,
`wc_l[q][rem]` upper-bounds all sites of some `o ∈ rem` and `wc_h[q][rem]` lower-bounds all sites of some `o ∈ rem`. -/
def WcTableOk (s : Srch) : Prop :=
  ∀ q < 3,
    ((s.gw.wc_l.val[q]!).val[0]!).val = 100 ∧
    ((s.gw.wc_h.val[q]!).val[0]!).val = -100 ∧
    (∀ rem ≤ s.gw.w_full.val, rem ≠ 0 →
      (∃ o < s.gw.w_k.val, rem.testBit o = true ∧
        ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
          axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ ((s.gw.wc_l.val[q]!).val[rem]!).val) ∧
      (∃ o < s.gw.w_k.val, rem.testBit o = true ∧
        ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
          ((s.gw.wc_h.val[q]!).val[rem]!).val ≤ axCoord q (s.gw.w_cell.val[i]!).val.toNat)) ∧
    (∀ rem ≤ s.gw.w_full.val, ((s.gw.wc_l.val[q]!).val[rem]!).val ≤ 100 ∧
      -100 ≤ ((s.gw.wc_h.val[q]!).val[rem]!).val)

/-- Box-per-obligation invariant established by `wc_prep_loop0` (`wc_bmn` / `wc_bmx`). -/
def WcBoxOk (s : Srch) : Prop :=
  ∀ q < 3, ∀ o < s.gw.w_k.val, ∀ i < s.gw.w_m.val,
    (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
      ((s.gw.wc_bmn.val[q]!).val[o]!).val ≤ axCoord q (s.gw.w_cell.val[i]!).val.toNat ∧
      axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ ((s.gw.wc_bmx.val[q]!).val[o]!).val

/-- Specification interface for `wc_prep_loop0` (before L3327 of `Funs.lean`). -/
def WcPrepLoop0Spec (s : Srch) : Prop :=
  ∀ {res}, u2rs.gw3.Search.wc_prep_loop0 s 0#usize = ok res →
    ∃ s1, res = packSearch s1 ∧
      s1 = { s with gw := { s.gw with wc_bmn := s1.gw.wc_bmn, wc_bmx := s1.gw.wc_bmx } } ∧
      WcBoxOk s1

/-- Specification interface for `wc_prep_loop1` (before L3327 of `Funs.lean`). -/
def WcPrepLoop1Spec (s2 : Srch) : Prop :=
  WcBoxOk s2 →
  (∀ q < 3, ((s2.gw.wc_l.val[q]!).val[0]!).val = 100 ∧ ((s2.gw.wc_h.val[q]!).val[0]!).val = -100) →
  ∀ {res}, u2rs.gw3.Search.wc_prep_loop1 s2 1#usize = ok res →
    ∃ s3, res = packSearch s3 ∧
      s3 = { s2 with gw := { s2.gw with wc_l := s3.gw.wc_l, wc_h := s3.gw.wc_h } } ∧
      WcTableOk s3

/-- Goal 1b (`wc_prep_spec`): `wc_prep` changes only `gw.{wc_l, wc_h, wc_bmn, wc_bmx}` and
establishes `WcTableOk`. -/
theorem wc_prep_spec (s : Srch)
    (hloop0 : WcPrepLoop0Spec s)
    (hloop1 : ∀ s2 : Srch, s2 = ({ s with gw := { s.gw with wc_l := s2.gw.wc_l, wc_h := s2.gw.wc_h, wc_bmn := s2.gw.wc_bmn, wc_bmx := s2.gw.wc_bmx } } : u2rs.search.Search) → WcPrepLoop1Spec s2)
    {s' : Srch} (hok : u2rs.gw3.Search.wc_prep s = ok s') :
    s' = { s with gw := { s.gw with wc_l := s'.gw.wc_l, wc_h := s'.gw.wc_h, wc_bmn := s'.gw.wc_bmn, wc_bmx := s'.gw.wc_bmx } } ∧
    WcTableOk s' := by
  unfold u2rs.gw3.Search.wc_prep at hok
  obtain ⟨res0, hl0, hok⟩ := bind_eq_ok hok
  obtain ⟨s1, hpack1, hs1_eq, hbox1⟩ := hloop0 hl0
  rw [hpack1] at hok
  dsimp only [packSearch] at hok
  obtain ⟨⟨a49, fb0⟩, hfb0, hok⟩ := bind_eq_ok hok
  obtain ⟨a50, ha50, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a51, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
  obtain ⟨a52, ha52, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a54, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
  obtain ⟨a55, ha55, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a57, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
  obtain ⟨a58, ha58, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a60, fb4⟩, hfb4, hok⟩ := bind_eq_ok hok
  obtain ⟨a61, ha61, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a63, fb5⟩, hfb5, hok⟩ := bind_eq_ok hok
  obtain ⟨a64, ha64, hok⟩ := bind_eq_ok hok
  obtain ⟨res1, hl1, hok⟩ := bind_eq_ok hok
  have himut : ∀ (arr : Array (Array Std.I32 1024#usize) 3#usize) (idx : Std.Usize) (hidx : idx.val < 3)
      (a_in a_out : Array Std.I32 1024#usize) (fb : Array Std.I32 1024#usize → Array (Array Std.I32 1024#usize) 3#usize),
      Array.index_mut_usize arr idx = ok (a_in, fb) →
      fb a_out = arr.set idx a_out := by
    intro arr idx hidx a_in a_out fb h
    unfold Array.index_mut_usize at h
    obtain ⟨x, _, h⟩ := bind_eq_ok h
    replace h := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h
    rw [← h.2]
  have hupd0 : ∀ (arr : Array Std.I32 1024#usize) (v : Std.I32) (arr' : Array Std.I32 1024#usize),
      Array.update arr 0#usize v = ok arr' → (arr'.val[0]!).val = v.val := by
    intro arr v arr' h
    have heq := (ok_of_spec (Aeneas.Std.Array.update_spec arr 0#usize v (by simp)) h :)
    rw [heq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
    simp
  have h0l : (a50.val[0]!).val = 100 := by rw [hupd0 a49 100#i32 a50 ha50]; rfl
  have h0h : (a52.val[0]!).val = -100 := by rw [hupd0 a51 (-100)#i32 a52 ha52]; decide
  have h1l : (a55.val[0]!).val = 100 := by rw [hupd0 a54 100#i32 a55 ha55]; rfl
  have h1h : (a58.val[0]!).val = -100 := by rw [hupd0 a57 (-100)#i32 a58 ha58]; decide
  have h2l : (a61.val[0]!).val = 100 := by rw [hupd0 a60 100#i32 a61 ha61]; rfl
  have h2h : (a64.val[0]!).val = -100 := by rw [hupd0 a63 (-100)#i32 a64 ha64]; decide
  have hfb0e := himut s1.gw.wc_l 0#usize (by decide) a49 a50 fb0 hfb0
  have hfb1e := himut s1.gw.wc_h 0#usize (by decide) a51 a52 fb1 hfb1
  have hfb2e := himut (fb0 a50) 1#usize (by decide) a54 a55 fb2 hfb2
  have hfb3e := himut (fb1 a52) 1#usize (by decide) a57 a58 fb3 hfb3
  have hfb4e := himut (fb2 a55) 2#usize (by decide) a60 a61 fb4 hfb4
  have hfb5e := himut (fb3 a58) 2#usize (by decide) a63 a64 fb5 hfb5
  have hinit0 : ∀ q < 3, ((fb4 a61).val[q]!).val[0]!.val = 100 ∧ ((fb5 a64).val[q]!).val[0]!.val = -100 := by
    intro q hq
    rw [hfb4e, hfb5e, hfb2e, hfb3e, hfb0e, hfb1e]
    rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
    · refine ⟨?_, ?_⟩ <;> simp only [Std.Array.set_val_eq]
      all_goals (iterate 3 (try rw [gsetv _ _ _ _ (by simp)]))
      all_goals (split_ifs <;> first | exact h0l | exact h0h | exact absurd rfl (by assumption) | omega | (rename_i h; exact absurd h (by decide)))
    · refine ⟨?_, ?_⟩ <;> simp only [Std.Array.set_val_eq]
      all_goals (iterate 3 (try rw [gsetv _ _ _ _ (by simp)]))
      all_goals (split_ifs <;> first | exact h1l | exact h1h | exact absurd rfl (by assumption) | omega | (rename_i h; exact absurd h (by decide)))
    · refine ⟨?_, ?_⟩ <;> simp only [Std.Array.set_val_eq]
      all_goals (iterate 3 (try rw [gsetv _ _ _ _ (by simp)]))
      all_goals (split_ifs <;> first | exact h2l | exact h2h | exact absurd rfl (by assumption) | omega | (rename_i h; exact absurd h (by decide)))
  let s2 : Srch := { s1 with gw := { s1.gw with wc_l := fb4 a61, wc_h := fb5 a64 } }
  have hbox2 : WcBoxOk s2 := hbox1
  obtain ⟨s3, hpack3, hs3_eq, hwc3⟩ := hloop1 s2 (show s2 = _ from by
    show ({ s1 with gw := { s1.gw with wc_l := fb4 a61, wc_h := fb5 a64 } } : Srch) = _
    rw [hs1_eq]) hbox2 hinit0 hl1
  rw [hpack3] at hok
  dsimp only [packSearch] at hok
  first | (okinj hok) | (have h' := ok.injEq.mp hok; subst h')
  refine ⟨?_, hwc3⟩
  rw [hs3_eq]
  dsimp only [s2]
  rw [hs1_eq]

private theorem imin_eq_ok {a b r : Std.I32} (h : u2rs.cfg.imin a b = ok r) :
    r.val = min a.val b.val := by
  unfold u2rs.cfg.imin at h
  split at h
  · first | (okinj h) | (have h' := ok.injEq.mp h; subst h')
    have : a.val < b.val := by scalar_tac
    omega
  · first | (okinj h) | (have h' := ok.injEq.mp h; subst h')
    have : b.val ≤ a.val := by scalar_tac
    omega

private theorem imax_eq_ok {a b r : Std.I32} (h : u2rs.cfg.imax a b = ok r) :
    r.val = max a.val b.val := by
  unfold u2rs.cfg.imax at h
  split at h
  · first | (okinj h) | (have h' := ok.injEq.mp h; subst h')
    first
    | have : b.val ≤ a.val := (by scalar_tac); omega
    | have : a.val ≤ b.val := (by scalar_tac); omega
  · first | (okinj h) | (have h' := ok.injEq.mp h; subst h')
    first
    | have : b.val ≤ a.val := (by scalar_tac); omega
    | have : a.val ≤ b.val := (by scalar_tac); omega

private theorem trav_eq_ok {c0 ct l h r : Std.I32}
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -100 ≤ l.val ∧ l.val ≤ 100) (hh : -100 ≤ h.val ∧ h.val ≤ 100)
    (hok : u2rs.cfg.trav c0 ct l h = ok r) :
    r.val = L42.trav c0.val ct.val l.val h.val := by
  have hs : u2rs.cfg.trav c0 ct l h ⦃ y => y.val = L42.trav c0.val ct.val l.val h.val ⦄ := by
    unfold u2rs.cfg.trav L42.trav
    step*; all_goals omega
  exact (ok_of_spec hs hok :)

private theorem usize_and_1023_val (z : Std.Usize) : (z &&& 1023#usize).val = z.val % 1024 := by
  have h1 : (z &&& 1023#usize).val = z.val &&& (1023#usize).val := by
    show (z &&& 1023#usize).bv.toNat = z.bv.toNat &&& (1023#usize).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  have h63 : (1023#usize).val = 1023 := by scalar_tac
  rw [h1, h63]; simpa using Nat.and_two_pow_sub_one_eq_mod z.val 10

set_option maxHeartbeats 2000000 in
/-- `wc_pass` returns `true` whenever the clamped per-axis `trav` estimates and `aot_l` bounds
are all dominated by valid DMON5 final counts `(F0, F1, F2)` with `F0 + F1 + F2 - sum(cnt) ≤ w_r`
and `F0 + F1 + F2 ≤ s.c.n`. -/
theorem wc_pass_spec (s : Srch) (r : Std.I32) (m2 a2 : Std.U32) (d1 : Std.I32)
    (hr : 0 ≤ r.val ∧ r.val < 131072) (hfull : s.gw.w_full.val < 1024)
    (htx : -100 ≤ s.gw.w_tx.val ∧ s.gw.w_tx.val ≤ 100)
    (hty : -100 ≤ s.gw.w_ty.val ∧ s.gw.w_ty.val ≤ 100)
    (htz : -100 ≤ s.gw.w_tz.val ∧ s.gw.w_tz.val ≤ 100)
    (hwcl : ∀ q < 3, -100 ≤ ((s.gw.wc_l.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ∧
      ((s.gw.wc_l.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ≤ 100)
    (hwch : ∀ q < 3, -100 ≤ ((s.gw.wc_h.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ∧
      ((s.gw.wc_h.val[q]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]!).val ≤ 100)
    (F0 F1 F2 : Int)
    (hF0 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let ax : Int := (a2.val % 32 : Nat)
      let cxr := L42.cx r.val.toNat
      (s.cnt.val[0]!).val + ax +
        L42.trav cxr s.gw.w_tx.val
          (min (min cxr s.gw.w_tx.val) ((s.gw.wc_l.val[0]!).val[rem]!).val)
          (max (max cxr s.gw.w_tx.val) ((s.gw.wc_h.val[0]!).val[rem]!).val) ≤ F0 ∧
      (s.aot_l.val[0]!).val ≤ F0)
    (hF1 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let ay : Int := ((a2.val / 32) % 32 : Nat)
      let cyr := L42.cy r.val.toNat
      (s.cnt.val[1]!).val + ay +
        L42.trav cyr s.gw.w_ty.val
          (min (min cyr s.gw.w_ty.val) ((s.gw.wc_l.val[1]!).val[rem]!).val)
          (max (max cyr s.gw.w_ty.val) ((s.gw.wc_h.val[1]!).val[rem]!).val) ≤ F1 ∧
      (s.aot_l.val[1]!).val ≤ F1)
    (hF2 :
      let rem := U2rs.WalkHK.rest s.gw.w_full.val m2.val
      let az : Int := ((a2.val / 1024) % 32 : Nat)
      let czr := L42.cz r.val.toNat
      (s.cnt.val[2]!).val + az +
        L42.trav czr s.gw.w_tz.val
          (min (min czr s.gw.w_tz.val) ((s.gw.wc_l.val[2]!).val[rem]!).val)
          (max (max czr s.gw.w_tz.val) ((s.gw.wc_h.val[2]!).val[rem]!).val) ≤ F2 ∧
      (s.aot_l.val[2]!).val ≤ F2)
    (hrem_ok : F0 + F1 + F2 - (s.cnt.val[0]!).val - (s.cnt.val[1]!).val - (s.cnt.val[2]!).val ≤ s.gw.w_r.val)
    (hdmon : F2 ≤ F1 ∧ F1 ≤ F0 ∧ F0 + F1 + F2 ≤ s.c.n.val)
    {b : Bool} (hok : u2rs.gw3.Search.wc_pass s r m2 a2 d1 = ok b) :
    b = true := by
  unfold u2rs.gw3.Search.wc_pass at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
  have hGK : u2rs.cfg.GWKN = ok 1024#usize := by
    have hs : u2rs.cfg.GWKN ⦃ r => r = 1024#usize ⦄ := by
      unfold u2rs.cfg.GWKN u2rs.cfg.GWKMAX
      step as ⟨r, hr⟩
      · cases System.Platform.numBits_eq <;> simp [UScalarTy.numBits, *]
      apply UScalar.eq_of_val_eq
      rw [hr, Nat.shiftLeft_eq]
      have h3 : (1024#usize : Std.Usize).val = 1024 := by scalar_tac
      rw [h3]
      cases System.Platform.numBits_eq <;> simp [Usize.size, Usize.numBits, *]
    cases h : u2rs.cfg.GWKN with
    | ret z => rw [h] at hs; simp [WP.spec_ok] at hs; rw [hs]
    | vis e k => rw [h] at hs; simp at hs
    | div => rw [h] at hs; simp at hs
  have hGK1 : (1024#usize : Std.Usize) - 1#usize = ok 1023#usize := by
    have h := UScalar.sub_equiv (1024#usize : Std.Usize) 1#usize
    cases hc : (1024#usize : Std.Usize) - 1#usize with
    | ret z =>
      rw [hc] at h
      refine congrArg ok (UScalar.eq_of_val_eq ?_)
      have h1 : (1024#usize : Std.Usize).val = 1024 := by scalar_tac
      have h2 : (1#usize : Std.Usize).val = 1 := by scalar_tac
      have h3 : (1023#usize : Std.Usize).val = 1023 := by scalar_tac
      have := h.2.1; omega
    | vis e k =>
      rw [hc] at h; simp at h
    | div => rw [hc] at h; simp at h
  simp only [hGK, hGK1, bind_ok] at hok
  obtain ⟨i8, hi8, hok⟩ := bind_eq_ok hok
  obtain ⟨i9, hi9, hok⟩ := bind_eq_ok hok
  obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
  obtain ⟨i11, hi11, hok⟩ := bind_eq_ok hok
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  obtain ⟨i12, hi12, hok⟩ := bind_eq_ok hok
  obtain ⟨i13, hi13, hok⟩ := bind_eq_ok hok
  obtain ⟨i14, hi14, hok⟩ := bind_eq_ok hok
  obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
  obtain ⟨i15, hi15, hok⟩ := bind_eq_ok hok
  obtain ⟨i16, hi16, hok⟩ := bind_eq_ok hok
  obtain ⟨i17, hi17, hok⟩ := bind_eq_ok hok
  obtain ⟨fx, hfx, hok⟩ := bind_eq_ok hok
  obtain ⟨i18, hi18, hok⟩ := bind_eq_ok hok
  obtain ⟨i19, hi19, hok⟩ := bind_eq_ok hok
  obtain ⟨i20, hi20, hok⟩ := bind_eq_ok hok
  obtain ⟨i21, hi21, hok⟩ := bind_eq_ok hok
  obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
  obtain ⟨i22, hi22, hok⟩ := bind_eq_ok hok
  obtain ⟨i23, hi23, hok⟩ := bind_eq_ok hok
  obtain ⟨i24, hi24, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨i25, hi25, hok⟩ := bind_eq_ok hok
  obtain ⟨i26, hi26, hok⟩ := bind_eq_ok hok
  obtain ⟨i27, hi27, hok⟩ := bind_eq_ok hok
  obtain ⟨fy, hfy, hok⟩ := bind_eq_ok hok
  obtain ⟨i28, hi28, hok⟩ := bind_eq_ok hok
  obtain ⟨i29, hi29, hok⟩ := bind_eq_ok hok
  obtain ⟨i30, hi30, hok⟩ := bind_eq_ok hok
  obtain ⟨i31, hi31, hok⟩ := bind_eq_ok hok
  obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
  obtain ⟨i32, hi32, hok⟩ := bind_eq_ok hok
  obtain ⟨i33, hi33, hok⟩ := bind_eq_ok hok
  obtain ⟨i34, hi34, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨i35, hi35, hok⟩ := bind_eq_ok hok
  obtain ⟨i36, hi36, hok⟩ := bind_eq_ok hok
  obtain ⟨i37, hi37, hok⟩ := bind_eq_ok hok
  obtain ⟨fz, hfz, hok⟩ := bind_eq_ok hok
  obtain ⟨i38, hi38, hok⟩ := bind_eq_ok hok
  obtain ⟨fx1, hfx1, hok⟩ := bind_eq_ok hok
  obtain ⟨i39, hi39, hok⟩ := bind_eq_ok hok
  obtain ⟨fy1, hfy1, hok⟩ := bind_eq_ok hok
  obtain ⟨i40, hi40, hok⟩ := bind_eq_ok hok
  obtain ⟨fz1, hfz1, hok⟩ := bind_eq_ok hok
  obtain ⟨i41, hi41, hok⟩ := bind_eq_ok hok
  obtain ⟨i42, hi42, hok⟩ := bind_eq_ok hok
  obtain ⟨i43, hi43, hok⟩ := bind_eq_ok hok
  obtain ⟨i44, hi44, hok⟩ := bind_eq_ok hok
  obtain ⟨i45, hi45, hok⟩ := bind_eq_ok hok
  obtain ⟨fut, hfut, hok⟩ := bind_eq_ok hok
  obtain ⟨i46, hi46, hfin⟩ := bind_eq_ok hok
  have i32_add_ok : ∀ (p q u : Std.I32), p + q = ok u → u.val = p.val + q.val := by
    intro p q u hadd
    by_cases hb : IScalar.inBounds .I32 (p.val + q.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p + q = ok w := hw; rw [this] at hadd; replace hadd := Aeneas.Std.Result.ok_injective hadd; subst hadd; exact hwv
    · have : p + q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hadd; simp at hadd
  have i32_sub_ok : ∀ (p q u : Std.I32), p - q = ok u → u.val = p.val - q.val := by
    intro p q u hsub
    by_cases hb : IScalar.inBounds .I32 (p.val - q.val)
    · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
      have : p - q = ok w := hw; rw [this] at hsub; replace hsub := Aeneas.Std.Result.ok_injective hsub; subst hsub; exact hwv
    · have : p - q = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hsub; simp at hsub
  have hax_v : (UScalar.hcast IScalarTy.I32 (a2 &&& 31#u32)).val = ((a2.val % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val]
  have hi1v : i1.val = a2.val / 32 := by simpa using u32_shr_eq_ok a2 i1 5#i32 (by decide) hi1
  have hay_v : (UScalar.hcast IScalarTy.I32 (i1 &&& 31#u32)).val = (((a2.val / 32) % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val, hi1v]
  have hi3v : i3.val = a2.val / 1024 := by simpa using u32_shr_eq_ok a2 i3 10#i32 (by decide) hi3
  have haz_v : (UScalar.hcast IScalarTy.I32 (i3 &&& 31#u32)).val = (((a2.val / 1024) % 32 : Nat) : Int) := by
    rw [u32_hcast_i32_val _ (by rw [u32_and_31_val]; omega), u32_and_31_val, hi3v]
  set rem_u : Std.Usize := UScalar.cast .Usize (s.gw.w_full &&& ~~~ m2) &&& 1023#usize
  have hrem_v : rem_u.val = U2rs.WalkHK.rest s.gw.w_full.val m2.val := by
    dsimp only [rem_u]
    rw [usize_and_1023_val, u32_cast_usize_val, u32_and_not_eq_rest10 s.gw.w_full m2 hfull]
    exact Nat.mod_eq_of_lt (lt_of_le_of_lt (U2rs.WalkHK.rest_le _ _) hfull)
  have hrem_lt : rem_u.val < 1024 := by rw [hrem_v]; exact lt_of_le_of_lt (U2rs.WalkHK.rest_le _ _) hfull
  have hcnt0 : i8 = s.cnt.val[0]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.cnt 0#usize (by simp)) hi8, ← gb _ _ (by simp)]
    rfl
  have hcnt1 : i18 = s.cnt.val[1]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.cnt 1#usize (by simp)) hi18, ← gb _ _ (by simp)]
    rfl
  have hcnt2 : i28 = s.cnt.val[2]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.cnt 2#usize (by simp)) hi28, ← gb _ _ (by simp)]
    rfl
  have haot0 : i38 = s.aot_l.val[0]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.aot_l 0#usize (by simp)) hi38, ← gb _ _ (by simp)]
    rfl
  have haot1 : i39 = s.aot_l.val[1]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.aot_l 1#usize (by simp)) hi39, ← gb _ _ (by simp)]
    rfl
  have haot2 : i40 = s.aot_l.val[2]! := by
    rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec s.aot_l 2#usize (by simp)) hi40, ← gb _ _ (by simp)]
    rfl
  have hwc_read : ∀ (tbl : Array (Array Std.I32 1024#usize) 3#usize) (q : Std.Usize) (hq : q.val < 3)
      (row : Array Std.I32 1024#usize) (val : Std.I32),
      Array.index_usize tbl q = ok row → Array.index_usize row rem_u = ok val →
      val = (tbl.val[q.val]!).val[U2rs.WalkHK.rest s.gw.w_full.val m2.val]! := by
    intro tbl q hq row val h1 h2
    have hr' : row = tbl.val[q.val]! := by
      rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize tbl q ⦃ y => y = tbl.val[q.val]'(by simp; omega) ⦄) h1, ← gb _ _ (by simp; omega)]
    rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize row rem_u ⦃ y => y = row.val[rem_u.val]'(by simp; omega) ⦄) h2,
      ← gb _ _ (by simp; omega), hrem_v, hr']
  have hi12e := hwc_read s.gw.wc_l 0#usize (by decide) a i12 ha hi12
  have hi15e := hwc_read s.gw.wc_h 0#usize (by decide) a1 i15 ha1 hi15
  have hi22e := hwc_read s.gw.wc_l 1#usize (by decide) a3 i22 ha3 hi22
  have hi25e := hwc_read s.gw.wc_h 1#usize (by decide) a4 i25 ha4 hi25
  have hi32e := hwc_read s.gw.wc_l 2#usize (by decide) a5 i32 ha5 hi32
  have hi35e := hwc_read s.gw.wc_h 2#usize (by decide) a6 i35 ha6 hi35
  have e0 : (0#usize : Std.Usize).val = 0 := rfl
  have e1 : (1#usize : Std.Usize).val = 1 := rfl
  have e2 : (2#usize : Std.Usize).val = 2 := rfl
  rw [e0] at hi12e hi15e
  rw [e1] at hi22e hi25e
  rw [e2] at hi32e hi35e
  have hi10v : i10.val = L42.cx r.val.toNat := by
    have h := ok_of_spec (Geometry.cx_spec r hr.1) hi10
    exact h.1
  have hi20v : i20.val = L42.cy r.val.toNat := by
    have h := ok_of_spec (Geometry.cy_spec r hr.1) hi20
    exact h.1
  have hi30v : i30.val = L42.cz r.val.toNat := by
    have h := ok_of_spec (Geometry.cz_spec r hr.1 hr.2) hi30
    exact h.1
  have hcx_b : -100 ≤ i10.val ∧ i10.val ≤ 100 := by rw [hi10v]; try unfold L42.cx; omega
  have hcy_b : -100 ≤ i20.val ∧ i20.val ≤ 100 := by rw [hi20v]; try unfold L42.cy; omega
  have hcz_b : -100 ≤ i30.val ∧ i30.val ≤ 100 := by rw [hi30v]; try unfold L42.cz; omega
  have hi11v := imin_eq_ok hi11; have hi13v := imin_eq_ok hi13
  have hi14v := imax_eq_ok hi14; have hi16v := imax_eq_ok hi16
  have hi21v := imin_eq_ok hi21; have hi23v := imin_eq_ok hi23
  have hi24v := imax_eq_ok hi24; have hi26v := imax_eq_ok hi26
  have hi31v := imin_eq_ok hi31; have hi33v := imin_eq_ok hi33
  have hi34v := imax_eq_ok hi34; have hi36v := imax_eq_ok hi36
  have hwcl0 := hwcl 0 (by decide); have hwch0 := hwch 0 (by decide)
  have hwcl1 := hwcl 1 (by decide); have hwch1 := hwch 1 (by decide)
  have hwcl2 := hwcl 2 (by decide); have hwch2 := hwch 2 (by decide)
  have hi17v := trav_eq_ok hcx_b htx (by rw [hi13v, hi11v, hi12e]; omega) (by rw [hi16v, hi14v, hi15e]; omega) hi17
  have hi27v := trav_eq_ok hcy_b hty (by rw [hi23v, hi21v, hi22e]; omega) (by rw [hi26v, hi24v, hi25e]; omega) hi27
  have hi37v := trav_eq_ok hcz_b htz (by rw [hi33v, hi31v, hi32e]; omega) (by rw [hi36v, hi34v, hi35e]; omega) hi37
  have hfx_le : fx.val ≤ F0 := by
    rw [i32_add_ok _ _ _ hfx, i32_add_ok _ _ _ hi9, hcnt0, hax_v, hi17v, hi13v, hi11v, hi16v, hi14v, hi12e, hi15e, hi10v]
    exact hF0.1
  have hfy_le : fy.val ≤ F1 := by
    rw [i32_add_ok _ _ _ hfy, i32_add_ok _ _ _ hi19, hcnt1, hay_v, hi27v, hi23v, hi21v, hi26v, hi24v, hi22e, hi25e, hi20v]
    exact hF1.1
  have hfz_le : fz.val ≤ F2 := by
    rw [i32_add_ok _ _ _ hfz, i32_add_ok _ _ _ hi29, hcnt2, haz_v, hi37v, hi33v, hi31v, hi36v, hi34v, hi32e, hi35e, hi30v]
    exact hF2.1
  have hfx1_le : fx1.val ≤ F0 := by
    by_cases h : fx < i38
    · simp only [h, ite_true] at hfx1; replace hfx1 := Aeneas.Std.Result.ok_injective hfx1; subst hfx1; rw [haot0]; exact hF0.2
    · simp only [h, Bool.false_eq_true, ite_false] at hfx1; replace hfx1 := Aeneas.Std.Result.ok_injective hfx1; subst hfx1; exact hfx_le
  have hfy1_le : fy1.val ≤ F1 := by
    by_cases h : fy < i39
    · simp only [h, ite_true] at hfy1; replace hfy1 := Aeneas.Std.Result.ok_injective hfy1; subst hfy1; rw [haot1]; exact hF1.2
    · simp only [h, Bool.false_eq_true, ite_false] at hfy1; replace hfy1 := Aeneas.Std.Result.ok_injective hfy1; subst hfy1; exact hfy_le
  have hfz1_le : fz1.val ≤ F2 := by
    by_cases h : fz < i40
    · simp only [h, ite_true] at hfz1; replace hfz1 := Aeneas.Std.Result.ok_injective hfz1; subst hfz1; rw [haot2]; exact hF2.2
    · simp only [h, Bool.false_eq_true, ite_false] at hfz1; replace hfz1 := Aeneas.Std.Result.ok_injective hfz1; subst hfz1; exact hfz_le
  have hi46v : i46.val = fx1.val + fy1.val + fz1.val - (s.cnt.val[0]!).val - (s.cnt.val[1]!).val - (s.cnt.val[2]!).val := by
    rw [i32_add_ok _ _ _ hi46, i32_sub_ok _ _ _ hfut, i32_sub_ok _ _ _ hi45, i32_sub_ok _ _ _ hi44,
      i32_sub_ok _ _ _ hi43, i32_add_ok _ _ _ hi42, i32_add_ok _ _ _ hi41, hcnt0, hcnt1, hcnt2]
    omega
  have hnot_gt : ¬ (i46 > s.gw.w_r) := by
    have : i46.val ≤ s.gw.w_r.val := by omega
    scalar_tac
  try simp only [hnot_gt, ite_false] at hfin
  obtain ⟨y, hy, hfin⟩ := bind_eq_ok hfin
  obtain ⟨x, hx, hfin⟩ := bind_eq_ok hfin
  obtain ⟨i47, hi47, hfin⟩ := bind_eq_ok hfin
  obtain ⟨i48, hi48, hfin⟩ := bind_eq_ok hfin
  first | (okinj hfin) | (have h' := ok.injEq.mp hfin; subst h')
  have hyv := imax_eq_ok hy
  have hxv := imax_eq_ok hx
  have hi48v : i48.val = x.val + y.val + fz1.val := by
    rw [i32_add_ok _ _ _ hi48, i32_add_ok _ _ _ hi47]
  have hi48_le : i48.val ≤ s.c.n.val := by omega
  have hle : i48 ≤ s.c.n := by scalar_tac
  exact decide_eq_true hle

end U2rs.WalkTables
