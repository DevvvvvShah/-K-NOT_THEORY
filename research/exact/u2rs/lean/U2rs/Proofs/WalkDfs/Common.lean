import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

scoped instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-! ## 1. `= ok` primitives, partial loop induction, `packSearch`, and scalar/bit helpers -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  have hm := congrArg Result.match h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h1 : (vis e k >>= f).match = MatchResult.vis e (fun x => k x >>= f) := by
      simp [bind_vis, Result.match.vis]
    rw [h1, Result.match.ok] at hm; cases hm
  | div =>
    have h1 : (div >>= f).match = MatchResult.div := by
      simp [bind_div, Result.match.div]
    rw [h1, Result.match.ok] at hm; cases hm

theorem ok_of_spec {α : Type} {e : Result α} {P : α → Prop} {r : α}
    (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs
  simpa [WP.spec_ok] using hs

theorem admissible_result_ok {β : Type} (Q : β → Prop) :
    Lean.Order.admissible (fun r : Result β => ∀ y, r = ok y → Q y) := by
  intro c hc hP y hy
  unfold Result at *
  exact hP _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hy) y rfl

theorem loop_ok_inv {α β : Type} (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (Post : β → Prop)
    (hstep : ∀ x cf, Inv x → body x = ok cf →
      match cf with
      | .cont x' => Inv x'
      | .done y => Post y) :
    ∀ x y, Inv x → loop body x = ok y → Post y := by
  have hmain : ∀ x y, loop body x = ok y → Inv x → Post y := by
    refine Aeneas.Std.loop.fixpoint_induct body
      (fun f => ∀ x y, f x = ok y → Inv x → Post y) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (fun x r => ∀ y, r = ok y → Inv x → Post y)
        (fun x => admissible_result_ok (fun y => Inv x → Post y))
    · intro f ih x y hok hI
      obtain ⟨cf, hbody, hrest⟩ := bind_eq_ok hok
      have hs := hstep x cf hI hbody
      cases cf with
      | cont x' => exact ih x' y hrest hs
      | done y' =>
        simp only [ok.injEq] at hrest
        subst hrest
        exact hs
  exact fun x y hI hok => hmain x y hok hI

def stepDelta : Nat → Int
  | 0 => 1
  | 1 => -1
  | 2 => 64
  | 3 => -64
  | 4 => 4096
  | _ => -4096

theorem cfg_DELTA_val (k : Nat) (hk : k < 6) :
    (u2rs.cfg.DELTA.val[k]!).val = stepDelta k := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with
    rfl | rfl | rfl | rfl | rfl | rfl <;> simp [u2rs.cfg.DELTA, stepDelta, Std.Array.make]

theorem i32_hcast_usize_val (k : Std.I32) (h0 : 0 ≤ k.val) :
    (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize k) ⦃ r => r.val = k.val.toNat ⦄ := by
    step*; omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem i32_hcast_u32_val (x : Std.I32) (h0 : 0 ≤ x.val) :
    (IScalar.hcast UScalarTy.U32 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  norm_num [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt h0 (by have := IScalar.hBounds x; simp [IScalarTy.numBits] at this; omega)]

theorem usize_hcast_i32_val (m : Std.Usize) (hm : m.val < 2 ^ 31) :
    (UScalar.hcast IScalarTy.I32 m).val = (m.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

theorem u8_cast_u32_val (x : Std.U8) : (UScalar.cast UScalarTy.U32 x).val = x.val := by
  have hs : lift (UScalar.cast UScalarTy.U32 x) ⦃ r => r.val = x.val ⦄ := by
    step*; all_goals omega
  rw [lift] at hs
  simpa [WP.spec_ok] using hs

theorem i32_xor_one_val (x : Std.I32) (h0 : 0 ≤ x.val) (h8 : x.val < 8) :
    (x ^^^ 1#i32).val = ((x.val.toNat ^^^ 1 : Nat) : Int) := by
  rcases (show x.val = 0 ∨ x.val = 1 ∨ x.val = 2 ∨ x.val = 3 ∨
      x.val = 4 ∨ x.val = 5 ∨ x.val = 6 ∨ x.val = 7 by omega) with
    h | h | h | h | h | h | h | h
  · have hx : x = 0#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 1#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 2#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 3#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 4#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 5#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 6#i32 := IScalar.eq_of_val_eq h; subst hx; decide
  · have hx : x = 7#i32 := IScalar.eq_of_val_eq h; subst hx; decide

theorem u8_and_128_eq_zero_iff (b : Std.U8) :
    (b &&& 128#u8) = 0#u8 ↔ (b.val &&& 128) = 0 := by
  have hval : (b &&& 128#u8).val = b.val &&& 128 := by
    show (b &&& 128#u8).bv.toNat = b.bv.toNat &&& (128#u8).bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  constructor
  · intro h; rw [← hval, h]; rfl
  · intro h; apply UScalar.eq_of_val_eq; rw [hval]; exact h

theorem u8_clear_low7_eq {b0 b : Std.U8}
    (hclean : (b0.val &&& 127) = 0) (hbit7 : (b.val &&& 128) = (b0.val &&& 128)) :
    b &&& 128#u8 = b0 := by
  apply UScalar.eq_of_val_eq
  show (b &&& 128#u8).bv.toNat = b0.bv.toNat
  apply congrArg BitVec.toNat
  apply BitVec.eq_of_getLsbD_eq
  intro j hj
  rw [UScalar.bv_and, BitVec.getLsbD_and]
  have h0_low : ∀ k < 7, b0.bv.getLsbD k = false := by
    intro k hk
    have ht : (b0.val &&& 127).testBit k = false := by rw [hclean]; simp
    rw [Nat.testBit_and] at ht
    have h127 : (127 : Nat).testBit k = true := by
      have : (127 : Nat) = 2 ^ 7 - 1 := by norm_num
      rw [this, Nat.testBit_two_pow_sub_one]; simp [hk]
    rw [h127, Bool.and_true] at ht
    exact ht
  have hbit7_eq : b.bv.getLsbD 7 = b0.bv.getLsbD 7 := by
    have ht := congrArg (fun n => n.testBit 7) hbit7
    simp only [Nat.testBit_and] at ht
    have h128 : (128 : Nat).testBit 7 = true := by decide
    rw [h128, Bool.and_true, Bool.and_true] at ht
    exact ht
  by_cases hj7 : j < 7
  · have h128j : (128#u8).bv.getLsbD j = false := by
      rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6 by omega) with
        rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    rw [h128j, Bool.and_false, h0_low j hj7]
  · have heq7 : j = 7 := by
      have hnb : UScalarTy.U8.numBits = 8 := rfl
      omega
    subst heq7
    have h128_7 : (128#u8).bv.getLsbD 7 = true := by decide
    rw [h128_7, Bool.and_true, hbit7_eq]

/-- Pack all 107 fields of `s : Srch` (matching `w3c_memo_loop`'s return tuple). -/
def packSearch (s : Srch) :=
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw.gh_ep, s.gw.ghh, s.gw.gct, s.gw.w_m, s.gw.w_k, s.gw.w_r, s.gw.w_tx,
   s.gw.w_ty, s.gw.w_tz, s.gw.w_full, s.gw.w_x, s.gw.w_y, s.gw.w_z, s.gw.w_cell, s.gw.w_st,
   s.gw.w_cov, s.gw.w_ob, s.gw.w_states, s.gw.w_hins, s.gw.w_cins, s.gw.w_hdp, s.gw.w_nv,
   s.gw.w_d, s.gw.w_bv, s.gw.w_br, s.gw.w_brok, s.gw.w_f, s.gw.w_ne, s.gw.w_ex, s.gw.w_ey,
   s.gw.w_ez, s.gw.w_ne2, s.gw.w_fx, s.gw.w_fy, s.gw.w_fz, s.gw.w_f2, s.gw.wc_l, s.gw.wc_h,
   s.gw.wc_bmn, s.gw.wc_bmx, s.gw.wg_ep, s.gw.wg_epc, s.gw.wi_c, s.gw.wi_l, s.gw.wi_dead,
   s.gw.wi_ok, s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.gw.wpc, s.gw.w_fl,
   s.gw.w_dead1, s.gw.w_cl, s.gw.cell_c, s.gw.w_ncl, s.gw.w3_t0, s.gw.w3_t1, s.gw.msk,
   s.gw.keep, s.gw.ksz, s.gw.kc, s.gw.kns, s.gw.kdm, s.scr)

/-- Pack all 106 fields of `s : Srch` except `w_ncl` (matching `gwalk3_loop`'s return tuple). -/
def packNoNcl (s : Srch) :=
  (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
   s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4,
   s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l,
   s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on,
   s.collected, s.gw.gh_ep, s.gw.ghh, s.gw.gct, s.gw.w_m, s.gw.w_k, s.gw.w_r, s.gw.w_tx,
   s.gw.w_ty, s.gw.w_tz, s.gw.w_full, s.gw.w_x, s.gw.w_y, s.gw.w_z, s.gw.w_cell, s.gw.w_st,
   s.gw.w_cov, s.gw.w_ob, s.gw.w_states, s.gw.w_hins, s.gw.w_cins, s.gw.w_hdp, s.gw.w_nv,
   s.gw.w_d, s.gw.w_bv, s.gw.w_br, s.gw.w_brok, s.gw.w_f, s.gw.w_ne, s.gw.w_ex, s.gw.w_ey,
   s.gw.w_ez, s.gw.w_ne2, s.gw.w_fx, s.gw.w_fy, s.gw.w_fz, s.gw.w_f2, s.gw.wc_l, s.gw.wc_h,
   s.gw.wc_bmn, s.gw.wc_bmx, s.gw.wg_ep, s.gw.wg_epc, s.gw.wi_c, s.gw.wi_l, s.gw.wi_dead,
   s.gw.wi_ok, s.gw.cand_row, s.gw.cand_off, s.gw.cand_len, s.gw.cand_t, s.gw.wpc, s.gw.w_fl,
   s.gw.w_dead1, s.gw.w_cl, s.gw.cell_c, s.gw.w3_t0, s.gw.w3_t1, s.gw.msk, s.gw.keep,
   s.gw.ksz, s.gw.kc, s.gw.kns, s.gw.kdm, s.scr)

/-! ## 2. Abstract DFS transition system `dfsSys` (instantiating `WalkAbs.Sys`) -/

/-- State of the relaxed walk search `w3_dfsc`. -/
structure DfsState where
  q : Nat       -- cell index (< 131072)
  mask : Nat    -- covered obligations mask (< 1024)
  l1 : Nat      -- last letter (< 6, or 7 at root when nh = 0)
  l2 : Nat      -- letter two back (< 6, or 7 when depth ≤ 1 and no head letter)
  ax : Nat      -- x-steps taken in gap (< 32)
  ay : Nat      -- y-steps taken in gap (< 32)
  az : Nat      -- z-steps taken in gap (< 32)
deriving DecidableEq

def DfsState.depth (P : DfsState) : Nat := P.ax + P.ay + P.az

def DfsState.packA (P : DfsState) : Nat := P.ax + 32 * P.ay + 1024 * P.az

/-- Memo key `((q * 37 + (l2' * 6 + l1) + 1) << 6) | mask` where `l2' = if l2 < 6 then l2 else 0`. -/
def DfsState.memoKey (P : DfsState) : Nat :=
  (P.q * 37 + ((if P.l2 < 6 then P.l2 else 0) * 6 + P.l1) + 1) * 1024 + P.mask

/-- Domination slack on `l2` (`SPRINT.md` item 8 Detail): `l2 = 7` has weaker letter rules than `l2 = 0`. -/
def l2Dom (a b : Nat) : Prop := a = b ∨ (a = 7 ∧ b = 0)

theorem l2Dom_refl (a : Nat) : l2Dom a a := Or.inl rfl

theorem l2Dom_trans {a b c : Nat} (h1 : l2Dom a b) (h2 : l2Dom b c) : l2Dom a c := by
  rcases h1 with rfl | ⟨rfl, rfl⟩
  · exact h2
  · rcases h2 with rfl | ⟨h, _⟩
    · exact Or.inr ⟨rfl, rfl⟩
    · cases h

theorem l2Dom_forbid {a b k : Nat} (h : l2Dom a b) (hk : k < 6) (hnb : k ≠ b ^^^ 1) :
    k ≠ a ^^^ 1 := by
  rcases h with rfl | ⟨rfl, rfl⟩
  · exact hnb
  · have h7 : (7 : Nat) ^^^ 1 = 6 := by decide
    rw [h7]; omega

/-- Validity predicate for a non-root (child) state inserted into `w3c_memo` (with root `l1_root`). -/
structure ValidChild (l1_root : Nat) (P : DfsState) : Prop where
  hq : P.q < 131072
  hmask : P.mask < 1024
  hl1 : P.l1 < 6
  hl2 : P.l2 < 6 ∨ P.l2 = 7
  hax : P.ax < 32
  hay : P.ay < 32
  haz : P.az < 32
  hdepth_pos : 1 ≤ P.depth
  hl2_depth1 : P.l2 = 7 → P.depth = 1 ∧ l1_root = 7
  hl2_of_depth1 : P.depth = 1 → P.l2 = l1_root

theorem packA_unpack {P : DfsState} (hx : P.ax < 32) (hy : P.ay < 32) (hz : P.az < 32) :
    P.packA % 32 = P.ax ∧ (P.packA / 32) % 32 = P.ay ∧ (P.packA / 1024) % 32 = P.az := by
  unfold DfsState.packA
  omega

/-- Key injectivity (K) + `l2 ∈ {0, 7}` depth-1 slack: same memo key and componentwise `≤` counts
implies `A` dominates `Z`. -/
theorem dom_of_key_le {l1_root : Nat} {A Z : DfsState}
    (hA : ValidChild l1_root A) (hZ : ValidChild l1_root Z)
    (hkey : A.memoKey = Z.memoKey)
    (hx : A.ax ≤ Z.ax) (hy : A.ay ≤ Z.ay) (hz : A.az ≤ Z.az) :
    A.q = Z.q ∧ A.mask = Z.mask ∧ A.l1 = Z.l1 ∧ l2Dom A.l2 Z.l2 := by
  unfold DfsState.memoKey at hkey
  have hmaskA := hA.hmask; have hmaskZ := hZ.hmask
  have hl1A := hA.hl1; have hl1Z := hZ.hl1
  have hmask_eq : A.mask = Z.mask := by omega
  have hdiv64 : A.q * 37 + ((if A.l2 < 6 then A.l2 else 0) * 6 + A.l1) + 1 =
      Z.q * 37 + ((if Z.l2 < 6 then Z.l2 else 0) * 6 + Z.l1) + 1 := by omega
  have hlkA : (if A.l2 < 6 then A.l2 else 0) * 6 + A.l1 + 1 < 37 := by split <;> omega
  have hlkZ : (if Z.l2 < 6 then Z.l2 else 0) * 6 + Z.l1 + 1 < 37 := by split <;> omega
  have hlkA1 : 1 ≤ (if A.l2 < 6 then A.l2 else 0) * 6 + A.l1 + 1 := by omega
  have hlkZ1 : 1 ≤ (if Z.l2 < 6 then Z.l2 else 0) * 6 + Z.l1 + 1 := by omega
  have hq_eq : A.q = Z.q := by omega
  have hlk_eq : (if A.l2 < 6 then A.l2 else 0) * 6 + A.l1 =
      (if Z.l2 < 6 then Z.l2 else 0) * 6 + Z.l1 := by omega
  have hl1_eq : A.l1 = Z.l1 := by omega
  have hl2'_eq : (if A.l2 < 6 then A.l2 else 0) = (if Z.l2 < 6 then Z.l2 else 0) := by omega
  refine ⟨hq_eq, hmask_eq, hl1_eq, ?_⟩
  rcases hA.hl2 with hA6 | hA7 <;> rcases hZ.hl2 with hZ6 | hZ7
  · rw [if_pos hA6, if_pos hZ6] at hl2'_eq; exact Or.inl hl2'_eq
  · exfalso
    obtain ⟨hZd1, hroot7⟩ := hZ.hl2_depth1 hZ7
    have hAd1 : A.depth = 1 := by
      have := hA.hdepth_pos; unfold DfsState.depth at *; omega
    have hA7 := hA.hl2_of_depth1 hAd1
    omega
  · rw [if_neg (by omega), if_pos hZ6] at hl2'_eq
    exact Or.inr ⟨hA7, hl2'_eq.symm⟩
  · exact Or.inl (hA7.trans hZ7.symm)

/-- Read-only DFS environment fixed across an entire `w3_dfsc` invocation. -/
structure DfsEnv where
  hd : Nat
  tl : Nat
  w_full : Nat
  w_r : Nat
  w3_t0 : Int
  w3_t1 : Int
  l1_root : Nat
  cinf : Nat → Nat
  cov : Nat → Nat
  H : Nat → Nat → Int
  wcPass : Nat → Nat → Nat → Nat → Nat → Prop
  hfull_lt : w_full < 1024
  hwr_le : w_r ≤ maxWalkHi%
  hH_nonneg : ∀ r m, 0 ≤ H r m
  hcov_lt : ∀ p < 131072, cov p < 1024
  hnb_in_range : ∀ p < 131072, (p = hd ∨ (cinf p &&& 128) = 0) →
    ∀ k < 6, 0 ≤ (p : Int) + stepDelta k ∧ (p : Int) + stepDelta k < 131072
  hwc_mono : ∀ r m ax1 ay1 az1 ax2 ay2 az2,
    ax1 ≤ ax2 → ay1 ≤ ay2 → az1 ≤ az2 →
    wcPass r m ax2 ay2 az2 → wcPass r m ax1 ay1 az1

/-- Closing predicate of `w3_dfsc` at state `P`: some legal direction `k < 6` reaches `tl` with
full mask and not `blocked`. -/
def dfsClose (env : DfsEnv) (P : DfsState) : Prop :=
  ∃ k < 6,
    k ≠ P.l1 ^^^ 1 ∧ k ≠ P.l2 ^^^ 1 ∧
    (P.q : Int) + stepDelta k = (env.tl : Int) ∧
    P.mask = env.w_full ∧
    ¬ ((0 ≤ env.w3_t0 ∧ ((k : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
          (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
       (0 ≤ env.w3_t1 ∧ (k : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int)))

/-- Single-step transition of `w3_dfsc` from `P` to `Y` via direction `k < 6`. -/
def dfsStepDir (env : DfsEnv) (P Y : DfsState) (k : Nat) : Prop :=
  k < 6 ∧
  k ≠ P.l1 ^^^ 1 ∧ k ≠ P.l2 ^^^ 1 ∧
  0 ≤ (P.q : Int) + stepDelta k ∧ (P.q : Int) + stepDelta k < 131072 ∧
  Y.q = ((P.q : Int) + stepDelta k).toNat ∧
  Y.q ≠ env.tl ∧
  (env.cinf Y.q &&& 128) = 0 ∧
  Y.mask = (P.mask ||| env.cov Y.q) ∧
  Y.l1 = k ∧ Y.l2 = P.l1 ∧
  Y.ax = P.ax + (if k / 2 = 0 then 1 else 0) ∧
  Y.ay = P.ay + (if k / 2 = 1 then 1 else 0) ∧
  Y.az = P.az + (if k / 2 = 2 then 1 else 0) ∧
  (P.depth : Int) + 1 + env.H Y.q Y.mask ≤ (env.w_r : Int) ∧
  env.wcPass Y.q Y.mask Y.ax Y.ay Y.az

def dfsStep (env : DfsEnv) (P Y : DfsState) : Prop :=
  ∃ k, dfsStepDir env P Y k

/-- Domination relation `A` dominates `Z`. -/
def dfsDom (A Z : DfsState) : Prop :=
  A.q = Z.q ∧ A.mask = Z.mask ∧ A.l1 = Z.l1 ∧ l2Dom A.l2 Z.l2 ∧
  A.ax ≤ Z.ax ∧ A.ay ≤ Z.ay ∧ A.az ≤ Z.az

/-- Instantiation of `WalkAbs.Sys DfsState` for Rust's `w3_dfsc`. -/
def dfsSys (env : DfsEnv) : WalkAbs.Sys DfsState where
  step := dfsStep env
  close := dfsClose env
  dom := dfsDom
  dom_refl := fun X => ⟨rfl, rfl, rfl, l2Dom_refl _, le_refl _, le_refl _, le_refl _⟩
  dom_trans := fun h1 h2 =>
    ⟨h1.1.trans h2.1, h1.2.1.trans h2.2.1, h1.2.2.1.trans h2.2.2.1,
     l2Dom_trans h1.2.2.2.1 h2.2.2.2.1,
     le_trans h1.2.2.2.2.1 h2.2.2.2.2.1,
     le_trans h1.2.2.2.2.2.1 h2.2.2.2.2.2.1,
     le_trans h1.2.2.2.2.2.2 h2.2.2.2.2.2.2⟩
  dom_close := by
    rintro A Z ⟨hq, hm, hl1, hl2, _, _, _⟩ ⟨k, hk6, hk1, hk2, htl, hfull, hnblk⟩
    refine ⟨k, hk6, by rw [hl1]; exact hk1, l2Dom_forbid hl2 hk6 hk2,
      by rw [hq]; exact htl, by rw [hm]; exact hfull, by rw [hl1]; exact hnblk⟩
  dom_step := by
    rintro A Z Z' ⟨hq, hm, hl1, hl2, hax, hay, haz⟩
      ⟨k, hk6, hk1, hk2, hr0, hr1, hYq, hne, hfr, hYm, hYl1, hYl2, hYax, hYay, hYaz, hH, hwc⟩
    let A' : DfsState :=
      { q := Z'.q, mask := Z'.mask, l1 := k, l2 := A.l1,
        ax := A.ax + if k / 2 = 0 then 1 else 0,
        ay := A.ay + if k / 2 = 1 then 1 else 0,
        az := A.az + if k / 2 = 2 then 1 else 0 }
    have hAd_le : A.depth ≤ Z.depth := by unfold DfsState.depth; omega
    refine ⟨A', ⟨k, hk6, by rw [hl1]; exact hk1, l2Dom_forbid hl2 hk6 hk2,
      by rw [hq]; exact hr0, by rw [hq]; exact hr1, by rw [hq]; exact hYq, hne, hfr,
      by rw [hm]; exact hYm, rfl, rfl, rfl, rfl, rfl, by dsimp only [A', DfsState.depth] at *; omega,
      env.hwc_mono Z'.q Z'.mask A'.ax A'.ay A'.az Z'.ax Z'.ay Z'.az (by dsimp only [A']; omega) (by dsimp only [A']; omega) (by dsimp only [A']; omega) hwc⟩,
      ⟨rfl, rfl, hYl1.symm, Or.inl (show A.l1 = Z'.l2 by rw [hl1, hYl2]), by dsimp only [A']; omega, by dsimp only [A']; omega, by dsimp only [A']; omega⟩⟩

theorem pop_one_ge0 {S : Type} (sys : WalkAbs.Sys S) {P : S} {B : List S}
    (hP : ∀ L, WalkAbs.Walk sys (P :: L) → WalkAbs.Hit sys B (P :: L)) {E : S}
    (hE : ∀ L, WalkAbs.Walk sys (E :: L) → WalkAbs.Hit sys (P :: B) (E :: L)) :
    ∀ L, WalkAbs.Walk sys (E :: L) → WalkAbs.Hit sys B (E :: L) := by
  intro L hw
  obtain ⟨Z, hz, A, ha, had⟩ := hE L hw
  rcases List.mem_cons.1 ha with rfl | ha
  · obtain ⟨L1, L2, hsplit⟩ := List.append_of_mem hz
    have hw2 : WalkAbs.Walk sys (Z :: L2) := WalkAbs.walk_drop sys L1 (by rw [← hsplit]; exact hw)
    obtain ⟨L', hwL, h2⟩ := WalkAbs.transfer sys L2 had hw2
    obtain ⟨X, hx, D, hd, hdx⟩ := hP L' hwL
    rcases List.mem_cons.1 hx with rfl | hx
    · exact ⟨Z, hz, D, hd, sys.dom_trans hdx had⟩
    · have hhit := WalkAbs.hit_of_dom2 sys h2 ⟨X, hx, D, hd, hdx⟩
      rw [hsplit]
      exact WalkAbs.hit_append_right sys (WalkAbs.hit_cons sys hhit)
  · exact ⟨Z, hz, A, ha, had⟩

theorem pop_list {S : Type} (sys : WalkAbs.Sys S) :
    ∀ (C B : List S),
    (∀ Y ∈ C, ∀ L, WalkAbs.Walk sys (Y :: L) → WalkAbs.Hit sys B (Y :: L)) →
    ∀ {E : S},
    (∀ L, WalkAbs.Walk sys (E :: L) → WalkAbs.Hit sys (C ++ B) (E :: L)) →
    ∀ L, WalkAbs.Walk sys (E :: L) → WalkAbs.Hit sys B (E :: L)
  | [], _, _, _, hE => hE
  | Y :: C, B, hC, E, hE =>
    pop_list sys C B (fun X hx => hC X (List.mem_cons_of_mem _ hx))
      (pop_one_ge0 sys
        (fun L hw => WalkAbs.hit_mono sys (fun A ha => List.mem_append_right C ha)
          (hC Y List.mem_cons_self L hw))
        hE)

end U2rs.WalkDfs
