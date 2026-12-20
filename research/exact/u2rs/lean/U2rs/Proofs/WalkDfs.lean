import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap

/-! # (D4) Soundness of `w3_dfsc` and `gwalk3_not_dead`

This file completes Surface D (`SPRINT.md` items 8–10):
1. `DfsState`, `DfsEnv`, `dfsSys : WalkAbs.Sys DfsState`: formalizes relaxed walks, componentwise
   count monotonicity (M), memo-key injectivity (K) with the `l2 ∈ {0, 7}` depth-1 slack, and
   extends `WalkAbs.pop_ok` to lists of pending siblings (`pop_one_ge0`, `pop_list`).
2. `w3c_memo_spec`: partial-correctness probe-loop invariant for the pre-order memo `w3c_memo`.
3. `w3_dfsc_loop0_loop0_spec` & `w3_dfsc_loop0_spec`: child generation, insertion sort by `h`,
   and sibling-stack memo invariant.
4. `w3_dfsc_sound` & `w3_dfsc_root_not_zero`: mutual fixpoint induction via
   `gw3.Search.w3_dfsc.fixpoint_induct` (three motives for `w3_dfsc`, `w3_root_children`,
   `w3_children`) connecting to `WalkAbs.node_dead`, `WalkAbs.pop_ok`, and `WalkAbs.no_walk`.
5. `gwalk3_loop_spec`, `gwalk3_frame`, `gwalk3_body_not_dead`, and `gwalk3_not_dead`: proves that
   at any node of a surviving word `w`, `gwalk3` never returns `dead = true`, restores `CinfClean`
   (`st'.cinf = st.cinf`), and changes no field outside `gw` and `st`.
-/

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

/-! ## 1. `= ok` primitives, partial loop induction, `packSearch`, and scalar/bit helpers -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  cases x with
  | ok a => exact ⟨a, rfl, h⟩
  | fail _ => cases h
  | div => cases h

theorem ok_of_spec {α : Type} {e : Result α} {P : α → Prop} {r : α}
    (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs
  simpa [WP.spec_ok] using hs

theorem admissible_result_ok {β : Type} (Q : β → Prop) :
    Lean.Order.admissible (fun r : Result β => ∀ y, r = ok y → Q y) := by
  intro c hc hP y hy
  have hcsup : Lean.Order.CCPO.csup c hc =
      if h : ∃ x, c x ∧ x ≠ Result.div then Classical.choose h else Result.div := rfl
  rw [hcsup] at hy
  split at hy
  · rename_i hex
    exact hP (Classical.choose hex) (Classical.choose_spec hex).1 y hy
  · cases hy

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
    rfl | rfl | rfl | rfl | rfl | rfl <;> decide

theorem i32_hcast_usize_val (k : Std.I32) (h0 : 0 ≤ k.val) :
    (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize k) ⦃ r => r.val = k.val.toNat ⦄ := by
    step*; omega
  exact ok_of_spec hs rfl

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
  exact ok_of_spec hs rfl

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
  · have heq7 : j = 7 := by omega
    subst heq7
    have h128_7 : (128#u8).bv.getLsbD 7 = true := by decide
    rw [h128_7, Bool.and_true, hbit7_eq]

/-- Pack all 107 fields of `s : Srch` (matching `w3c_memo_loop`'s return tuple). -/
def packSearch (s : Srch) :=
  (s.c, s.allowed, s.occ, s.cinf, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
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
   s.gw.keep, s.gw.ksz, s.scr)

/-- Pack all 106 fields of `s : Srch` except `w_ncl` (matching `gwalk3_loop`'s return tuple). -/
def packNoNcl (s : Srch) :=
  (s.c, s.allowed, s.occ, s.cinf, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs,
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
   s.gw.ksz, s.scr)

/-! ## 2. Abstract DFS transition system `dfsSys` (instantiating `WalkAbs.Sys`) -/

/-- State of the relaxed walk search `w3_dfsc`. -/
structure DfsState where
  q : Nat       -- cell index (< 131072)
  mask : Nat    -- covered obligations mask (< 64)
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
  (P.q * 37 + ((if P.l2 < 6 then P.l2 else 0) * 6 + P.l1) + 1) * 64 + P.mask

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
  hmask : P.mask < 64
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
  H : Nat → Nat → Int
  wcPass : Nat → Nat → Nat → Nat → Nat → Prop
  hfull_lt : w_full < 64
  hwr_le : w_r ≤ 31
  hH_nonneg : ∀ r m, 0 ≤ H r m
  hcinf_low64 : ∀ p < 131072, (cinf p &&& 128) = 0 → cinf p < 64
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
  Y.mask = (P.mask ||| env.cinf Y.q) ∧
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
      by rw [hm]; exact hYm, rfl, rfl, rfl, rfl, rfl, by omega,
      env.hwc_mono Z'.q Z'.mask A'.ax A'.ay A'.az Z'.ax Z'.ay Z'.az (by omega) (by omega) (by omega) hwc⟩,
      ⟨rfl, rfl, hYl1.symm, Or.inl (by rw [hl1, hYl2]), by omega, by omega, by omega⟩⟩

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

/-! ## 3. Goal 1: `w3c_memo_spec` and pre-order memo invariant `MemoInv` -/

/-- Specification interface for `gw3.cle` (componentwise `≤` on three packed 5-bit axis counts). -/
def CleSpec : Prop :=
  ∀ a b : Std.U32, ∀ r : Bool, u2rs.gw3.cle a b = ok r →
    (r = true ↔
      a.val % 32 ≤ b.val % 32 ∧
      (a.val / 32) % 32 ≤ (b.val / 32) % 32 ∧
      (a.val / 1024) % 32 ≤ (b.val / 1024) % 32)

/-- Pre-order memo invariant (I): every slot in `s.gw.gct` of the current epoch `s.gw.gh_ep`
corresponds to a valid child state `E` whose relaxed walks all hit the current stack `B`. -/
def MemoInv (env : DfsEnv) (B : List DfsState) (s : Srch) : Prop :=
  ∀ idx < s.gw.gct.val.length,
    let e := s.gw.gct.val[idx]!
    e.ep = s.gw.gh_ep →
    ∃ E : DfsState,
      ValidChild env.l1_root E ∧
      E.memoKey = e.key.val ∧
      E.packA = e.dm.val ∧
      ∀ L, WalkAbs.Walk (dfsSys env) (E :: L) → WalkAbs.Hit (dfsSys env) B (E :: L)

theorem MemoInv.mono {env : DfsEnv} {B B' : List DfsState} {s : Srch}
    (hB : ∀ A ∈ B, A ∈ B') (hM : MemoInv env B s) : MemoInv env B' s := by
  intro idx hidx hep
  obtain ⟨E, hV, hk, ha, hhit⟩ := hM idx hidx hep
  exact ⟨E, hV, hk, ha, fun L hw => WalkAbs.hit_mono (dfsSys env) hB (hhit L hw)⟩

theorem MemoInv.pop {env : DfsEnv} {P : DfsState} {B : List DfsState} {s : Srch}
    (hP : ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L)
    (hM : MemoInv env (P :: B) s) : MemoInv env B s := by
  intro idx hidx hep
  obtain ⟨E, hV, hk, ha, hhit⟩ := hM idx hidx hep
  exact ⟨E, hV, hk, ha, WalkAbs.pop_ok (dfsSys env) hP hhit⟩

theorem MemoInv.of_fresh_epoch (env : DfsEnv) (B : List DfsState) (s : Srch)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep) :
    MemoInv env B s :=
  fun idx hidx hep => absurd hep (hfresh idx hidx)

/-- Goal 1 (`w3c_memo_spec`): probe-loop specification for `w3c_memo`. -/
theorem w3c_memo_spec (env : DfsEnv) (hCle : CleSpec) (B : List DfsState)
    (s : Srch) (key a : Std.U32) (Y : DfsState)
    (hY : ValidChild env.l1_root Y) (hkey : key.val = Y.memoKey) (ha : a.val = Y.packA)
    (hM : MemoInv env B s)
    {enter : Bool} {s' : Srch}
    (hok : u2rs.gw3.Search.w3c_memo s key a = ok (enter, s')) :
    s' = { s with gw := { s.gw with gct := s'.gw.gct, w_cins := s'.gw.w_cins } } ∧
    (enter = false → s' = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
    (enter = true → MemoInv env (Y :: B) s') := by
  unfold u2rs.gw3.Search.w3c_memo at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hloop_post : ∃ b_out s_out, res = (b_out, packSearch s_out) ∧
      s_out = { s with gw := { s.gw with gct := s_out.gw.gct, w_cins := s_out.gw.w_cins } } ∧
      (b_out = false → s_out = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
      (b_out = true → MemoInv env (Y :: B) s_out) := by
    unfold u2rs.gw3.Search.w3c_memo_loop at hloop
    refine loop_ok_inv
      (fun hsh => u2rs.gw3.Search.w3c_memo_loop.body s key a hsh)
      (fun _ => True)
      (fun p => ∃ b_out s_out, p = (b_out, packSearch s_out) ∧
        s_out = { s with gw := { s.gw with gct := s_out.gw.gct, w_cins := s_out.gw.w_cins } } ∧
        (b_out = false → s_out = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
        (b_out = true → MemoInv env (Y :: B) s_out))
      ?_ (UScalar.cast .Usize i1) res trivial hloop
    intro hsh cf _ hbody
    unfold u2rs.gw3.Search.w3c_memo_loop.body at hbody
    obtain ⟨e, he, hbody⟩ := bind_eq_ok hbody
    have hhsh_lt : hsh.val < s.gw.gct.val.length := by
      by_contra hge
      have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh = fail .panic := by
        simp [alloc.vec.Vec.index, hge]
      rw [hfail] at he; cases he
    have he_eq : e = s.gw.gct.val[hsh.val]! := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
          ⦃ r => r = s.gw.gct.val[hsh.val]'hhsh_lt ⦄ := by
        step; all_goals simp only [alloc.vec.Vec.length]; exact hhsh_lt
      rw [ok_of_spec hs he, ← gb _ _ hhsh_lt]
    by_cases hep_ne : e.ep != s.gw.gh_ep
    · simp only [hep_ne, ite_true] at hbody
      obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
      obtain ⟨cins1, _, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hfb_eq : fb { ep := s.gw.gh_ep, key := key, dm := a } =
          s.gw.gct.set hsh { ep := s.gw.gh_ep, key := key, dm := a } := by
        have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
            ⦃ p => p.2 { ep := s.gw.gh_ep, key := key, dm := a } = s.gw.gct.set hsh _ ⦄ := by
          step; all_goals simp only [alloc.vec.Vec.length]; exact hhsh_lt
        exact ok_of_spec hs hfb
      refine ⟨true, { s with gw := { s.gw with gct := fb _, w_cins := cins1 } }, rfl, rfl,
        fun h => by cases h, fun _ idx hidx hep => ?_⟩
      dsimp only at hidx hep ⊢
      rw [hfb_eq, alloc.vec.Vec.set_val_eq, List.length_set] at hidx
      rw [hfb_eq, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hhsh_lt] at hep ⊢
      by_cases hidx_eq : idx = hsh.val
      · subst hidx_eq
        rw [if_pos rfl]
        exact ⟨Y, hY, hkey.symm, ha.symm, fun L _ => ⟨Y, List.mem_cons_self, Y, List.mem_cons_self, (dfsSys env).dom_refl Y⟩⟩
      · rw [if_neg hidx_eq] at hep ⊢
        obtain ⟨E, hV, hk, hdm, hhit⟩ := hM idx hidx hep
        exact ⟨E, hV, hk, hdm, fun L hw => WalkAbs.hit_mono (dfsSys env) (fun _ h => List.mem_cons_of_mem _ h) (hhit L hw)⟩
    · simp only [hep_ne, ite_false] at hbody
      have hep_eq : e.ep = s.gw.gh_ep := by by_contra hc; exact hep_ne (bne_iff_ne.mpr hc)
      by_cases hkey_eq : e.key = key
      · simp only [hkey_eq, ite_true] at hbody
        obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
        cases b with
        | true =>
          simp only [ite_true, ok.injEq] at hbody; subst hbody
          obtain ⟨E, hVE, hEk, hEa, hEhit⟩ := hM hsh.val hhsh_lt (by rw [← he_eq]; exact hep_eq)
          have hcle := (hCle e.dm a true hb).mp rfl
          have hEu := packA_unpack hVE.hax hVE.hay hVE.haz
          have hYu := packA_unpack hY.hax hY.hay hY.haz
          rw [← he_eq, ← hEa, hEu.1, hEu.2.1, hEu.2.2, ha, hYu.1, hYu.2.1, hYu.2.2] at hcle
          have hdom : (dfsSys env).dom E Y := by
            have hk_eq : E.memoKey = Y.memoKey := by rw [hEk, ← he_eq, hkey_eq, hkey]
            obtain ⟨hq, hm, hl1, hl2⟩ := dom_of_key_le hVE hY hk_eq hcle.1 hcle.2.1 hcle.2.2
            exact ⟨hq, hm, hl1, hl2, hcle.1, hcle.2.1, hcle.2.2⟩
          refine ⟨false, s, rfl, rfl, fun _ => ⟨rfl, fun L hw => ?_⟩, fun h => by cases h⟩
          obtain ⟨L', hwL, hdom2⟩ := WalkAbs.transfer (dfsSys env) L hdom hw
          exact WalkAbs.hit_of_dom2 (dfsSys env) (show WalkAbs.Dom2 (dfsSys env) (E :: L') (Y :: L) from ⟨hdom, hdom2⟩)
            (hEhit L' hwL)
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hbody
          obtain ⟨⟨x, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
          simp only [ok.injEq] at hbody; subst hbody
          have hfb_spec : x = e ∧ fb { x with dm := a } = s.gw.gct.set hsh { x with dm := a } := by
            have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
                ⦃ p => p.1 = s.gw.gct.val[hsh.val]'hhsh_lt ∧ p.2 { p.1 with dm := a } = s.gw.gct.set hsh _ ⦄ := by
              step; all_goals simp only [alloc.vec.Vec.length]; exact hhsh_lt
            obtain ⟨h1, h2⟩ := ok_of_spec hs hfb
            exact ⟨by rw [h1, ← gb _ _ hhsh_lt, ← he_eq], h2⟩
          refine ⟨true, { s with gw := { s.gw with gct := fb { x with dm := a } } }, rfl, rfl,
            fun h => by cases h, fun _ idx hidx hep => ?_⟩
          dsimp only at hidx hep ⊢
          rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, List.length_set] at hidx
          rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hhsh_lt] at hep ⊢
          by_cases hidx_eq : idx = hsh.val
          · subst hidx_eq
            rw [if_pos rfl]
            exact ⟨Y, hY, by dsimp only; rw [hfb_spec.1, hkey_eq, hkey], ha.symm,
              fun L _ => ⟨Y, List.mem_cons_self, Y, List.mem_cons_self, (dfsSys env).dom_refl Y⟩⟩
          · rw [if_neg hidx_eq] at hep ⊢
            obtain ⟨E, hV, hk, hdm, hhit⟩ := hM idx hidx hep
            exact ⟨E, hV, hk, hdm, fun L hw => WalkAbs.hit_mono (dfsSys env) (fun _ h => List.mem_cons_of_mem _ h) (hhit L hw)⟩
      · simp only [hkey_eq, ite_false] at hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok, ok.injEq] at hbody; subst hbody
        trivial
  obtain ⟨b_out, s_out, hpack, hs_out, hf, ht⟩ := hloop_post
  rw [hpack] at hok
  dsimp only [packSearch] at hok
  simp only [ok.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  exact ⟨hs_out, hf, ht⟩

/-! ## 4. Goal 2: `w3_dfsc_loop0` and mutual fixpoint induction `w3_dfsc_sound` -/

/-- Frame of `w3_dfsc` / `w3_root_children` / `w3_children`. -/
def DfsFrame (s s' : Srch) : Prop :=
  s' = { s with gw := { s.gw with
    ghh := s'.gw.ghh, gct := s'.gw.gct, w_states := s'.gw.w_states,
    w_hins := s'.gw.w_hins, w_cins := s'.gw.w_cins, w_br := s'.gw.w_br,
    w_brok := s'.gw.w_brok, wpc := s'.gw.wpc, w_fl := s'.gw.w_fl,
    w_dead1 := s'.gw.w_dead1 } }

theorem DfsFrame.refl (s : Srch) : DfsFrame s s := rfl

theorem DfsFrame.trans {s1 s2 s3 : Srch} (h12 : DfsFrame s1 s2) (h23 : DfsFrame s2 s3) :
    DfsFrame s1 s3 := by
  unfold DfsFrame at *; rw [h23, h12]

/-- Consistency of a Rust state `s` with the read-only `DfsEnv` (preserved by `DfsFrame`). -/
structure EnvMatch (env : DfsEnv) (s : Srch) : Prop where
  hhd : s.hd.val = (env.hd : Int)
  htl : s.tl.val = (env.tl : Int)
  hfull : s.gw.w_full.val = env.w_full
  hwr : s.gw.w_r.val = (env.w_r : Int)
  ht0 : s.gw.w3_t0.val = env.w3_t0
  ht1 : s.gw.w3_t1.val = env.w3_t1
  ht0_rng : env.w3_t0 < 6
  ht1_rng : env.w3_t1 < 6
  hcinf_len : s.cinf.val.length = 131072
  hcinf_eq : ∀ p < 131072, (s.cinf.val[p]!).val = env.cinf p
  hhc : ∀ s1 r m2 h s2, DfsFrame s s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 64 →
    u2rs.gw3.Search.w_hc s1 r m2 = ok (h, s2) →
    DfsFrame s1 s2 ∧
    ∀ d : Nat, ((d : Int) + 1 + h.val ≤ (env.w_r : Int) ↔
      (d : Int) + 1 + env.H r.val.toNat m2.val ≤ (env.w_r : Int))
  hwc : ∀ s1 r m2 a2 d1 b, DfsFrame s s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 64 →
    u2rs.gw3.Search.wc_pass s1 r m2 a2 d1 = ok b →
    (b = true ↔ env.wcPass r.val.toNat m2.val (a2.val % 32) ((a2.val / 32) % 32) ((a2.val / 1024) % 32))

theorem EnvMatch.of_frame {env : DfsEnv} {s s1 : Srch} (hE : EnvMatch env s) (hF : DfsFrame s s1) :
    EnvMatch env s1 where
  hhd := by rw [hF]; exact hE.hhd
  htl := by rw [hF]; exact hE.htl
  hfull := by rw [hF]; exact hE.hfull
  hwr := by rw [hF]; exact hE.hwr
  ht0 := by rw [hF]; exact hE.ht0
  ht1 := by rw [hF]; exact hE.ht1
  ht0_rng := hE.ht0_rng
  ht1_rng := hE.ht1_rng
  hcinf_len := by rw [hF]; exact hE.hcinf_len
  hcinf_eq := by rw [hF]; exact hE.hcinf_eq
  hhc := fun s2 r m2 h s3 hF12 => hE.hhc s2 r m2 h s3 (hF.trans hF12)
  hwc := fun s2 r m2 a2 d1 b hF12 => hE.hwc s2 r m2 a2 d1 b (hF.trans hF12)

/-- Validity of a node `P` visited by `w3_dfsc` (either the root at depth 0 or a valid child). -/
structure ValidNode (env : DfsEnv) (P : DfsState) : Prop where
  hq : P.q < 131072
  hq_ok : P.q = env.hd ∨ (env.cinf P.q &&& 128) = 0
  hmask : P.mask < 64
  hdepth : P.depth ≤ env.w_r
  hl1 : P.l1 < 6 ∨ (P.depth = 0 ∧ P.l1 = 7)
  hl2 : P.l2 < 6 ∨ P.l2 = 7
  hroot_l1 : P.depth = 0 → P.l1 = env.l1_root

/-- Child state stored at slot `j` of `(nb, nm, kd, na)` (with parent's `l1`). -/
def slotState (nb : Array Std.I32 6#usize) (nm : Array Std.U32 6#usize)
    (kd : Array Std.I32 6#usize) (na : Array Std.U32 6#usize) (l1_par : Nat) (j : Nat) : DfsState :=
  let a := (na.val[j]!).val
  { q := (nb.val[j]!).val.toNat, mask := (nm.val[j]!).val, l1 := (kd.val[j]!).val.toNat,
    l2 := l1_par, ax := a % 32, ay := (a / 32) % 32, az := (a / 1024) % 32 }

/-- List of the `c - i` remaining child states `slotState ... j` for `j = i, ..., c - 1`. -/
def childrenFrom (nb : Array Std.I32 6#usize) (nm : Array Std.U32 6#usize)
    (kd : Array Std.I32 6#usize) (na : Array Std.U32 6#usize) (l1_par c i : Nat) : List DfsState :=
  (List.range (c - i)).map (fun off => slotState nb nm kd na l1_par (i + off))

theorem childrenFrom_nil {nb nm kd na l1_par c i} (h : c ≤ i) :
    childrenFrom nb nm kd na l1_par c i = [] := by
  unfold childrenFrom
  rw [show c - i = 0 by omega]; rfl

theorem childrenFrom_cons {nb nm kd na l1_par c i} (h : i < c) :
    childrenFrom nb nm kd na l1_par c i =
      slotState nb nm kd na l1_par i :: childrenFrom nb nm kd na l1_par c (i + 1) := by
  unfold childrenFrom
  rw [show c - i = (c - (i + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro off _
  simp only [Function.comp_apply, show i + (off + 1) = (i + 1) + off by omega]

theorem mem_childrenFrom_iff {nb nm kd na l1_par c i Y} :
    Y ∈ childrenFrom nb nm kd na l1_par c i ↔
      ∃ j, i ≤ j ∧ j < c ∧ Y = slotState nb nm kd na l1_par j := by
  unfold childrenFrom
  rw [List.mem_map]
  constructor
  · rintro ⟨off, hoff, rfl⟩
    rw [List.mem_range] at hoff
    exact ⟨i + off, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - i, List.mem_range.mpr (by omega), by rw [show i + (j - i) = j by omega]⟩

/-- Insertion-sort inner shift loop of `w3_dfsc_loop0`. -/
theorem w3_dfsc_loop0_loop0_spec
    (nb hv kd : Array Std.I32 6#usize) (nm na : Array Std.U32 6#usize) (h b0 : Std.I32)
    (c : Nat) (hc : c < 6) (hb0 : b0.val = (c : Int) - 1)
    {nb1 hv1 kd1 : Array Std.I32 6#usize} {nm1 na1 : Array Std.U32 6#usize} {b3 : Std.I32}
    (hok : u2rs.gw3.Search.w3_dfsc_loop0_loop0 nb hv kd nm na h b0 = ok (nb1, hv1, kd1, nm1, na1, b3)) :
    -1 ≤ b3.val ∧ b3.val + 1 ≤ c ∧
    (∀ j < c, ∃ j' < c + 1, j' ≠ (b3.val + 1).toNat ∧
      nb1.val[j']! = nb.val[j]! ∧ nm1.val[j']! = nm.val[j]! ∧
      kd1.val[j']! = kd.val[j]! ∧ na1.val[j']! = na.val[j]!) ∧
    (∀ j' < c + 1, j' ≠ (b3.val + 1).toNat → ∃ j < c,
      nb1.val[j']! = nb.val[j]! ∧ nm1.val[j']! = nm.val[j]! ∧
      kd1.val[j']! = kd.val[j]! ∧ na1.val[j']! = na.val[j]!) := by
  unfold u2rs.gw3.Search.w3_dfsc_loop0_loop0 at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.w3_dfsc_loop0_loop0.body h p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2)
    (fun p =>
      let nb' := p.1; let kd' := p.2.2.1; let nm' := p.2.2.2.1; let na' := p.2.2.2.2.1; let b' := p.2.2.2.2.2
      -1 ≤ b'.val ∧ b'.val + 1 ≤ c ∧
      (∀ j < c, j ≤ b'.val →
        nb'.val[j]! = nb.val[j]! ∧ nm'.val[j]! = nm.val[j]! ∧
        kd'.val[j]! = kd.val[j]! ∧ na'.val[j]! = na.val[j]!) ∧
      (∀ j < c, b'.val < j →
        nb'.val[j + 1]! = nb.val[j]! ∧ nm'.val[j + 1]! = nm.val[j]! ∧
        kd'.val[j + 1]! = kd.val[j]! ∧ na'.val[j + 1]! = na.val[j]!))
    (fun r =>
      let nb' := r.1; let kd' := r.2.2.1; let nm' := r.2.2.2.1; let na' := r.2.2.2.2.1; let b' := r.2.2.2.2.2
      -1 ≤ b'.val ∧ b'.val + 1 ≤ c ∧
      (∀ j < c, ∃ j' < c + 1, j' ≠ (b'.val + 1).toNat ∧
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) ∧
      (∀ j' < c + 1, j' ≠ (b'.val + 1).toNat → ∃ j < c,
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!))
    ?_ (nb, hv, kd, nm, na, b0) (nb1, hv1, kd1, nm1, na1, b3)
    ⟨by omega, by omega, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩ hok
  rintro ⟨nb', hv', kd', nm', na', b'⟩ cf ⟨hblo, hbhi, hleft, hright⟩ hbody
  unfold u2rs.gw3.Search.w3_dfsc_loop0_loop0.body at hbody
  have hdone : ∀ (_ : cf = ControlFlow.done (nb', hv', kd', nm', na', b')),
      -1 ≤ b'.val ∧ b'.val + 1 ≤ c ∧
      (∀ j < c, ∃ j' < c + 1, j' ≠ (b'.val + 1).toNat ∧
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) ∧
      (∀ j' < c + 1, j' ≠ (b'.val + 1).toNat → ∃ j < c,
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) := by
    intro _
    refine ⟨hblo, hbhi, fun j hj => ?_, fun j' hj' hne => ?_⟩
    · by_cases hle : (j : Int) ≤ b'.val
      · exact ⟨j, by omega, by omega, hleft j hj hle⟩
      · exact ⟨j + 1, by omega, by omega, hright j hj (by omega)⟩
    · by_cases hlt : j' < (b'.val + 1).toNat
      · exact ⟨j', by omega, hleft j' (by omega) (by omega)⟩
      · exact ⟨j' - 1, by omega, by
          have := hright (j' - 1) (by omega) (by omega)
          rwa [show j' - 1 + 1 = j' by omega] at this⟩
  by_cases hge : b' >= 0#i32
  · simp only [hge, ite_true, lift, bind_ok] at hbody
    have hb0' : 0 ≤ b'.val := by scalar_tac
    have hbu_v : (IScalar.hcast UScalarTy.Usize b').val = b'.val.toNat := i32_hcast_usize_val b' hb0'
    obtain ⟨i1, _, hbody⟩ := bind_eq_ok hbody
    by_cases hgt : i1 > h
    · simp only [hgt, ite_true, lift, bind_ok] at hbody
      obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i5, hi5, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
      obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hi3v : i3.val = b'.val.toNat + 1 := by
        have hs : IScalar.hcast .Usize b' + 1#usize ⦃ r => r.val = (IScalar.hcast .Usize b').val + 1 ⦄ := by
          step; all_goals omega
        rw [ok_of_spec hs hi3, hbu_v]
      have hb1v : b1.val = b'.val - 1 := ok_of_spec (by step; all_goals omega : b' - 1#i32 ⦃ r => r.val = b'.val - 1 ⦄) hb1
      have hget : ∀ {α} [Inhabited α] (arr : Array α 6#usize) (v : α),
          Array.index_usize arr (IScalar.hcast .Usize b') = ok v → v = arr.val[b'.val.toNat]! := by
        intro α _ arr v hv
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize arr (IScalar.hcast .Usize b')
            ⦃ r => r = arr.val[(IScalar.hcast .Usize b').val]'(by simp; omega) ⦄) hv,
          ← gb _ _ (by simp; omega), hbu_v]
      have hupd : ∀ {α} [Inhabited α] (arr arr' : Array α 6#usize) (v : α),
          Array.update arr i3 v = ok arr' →
          ∀ t, arr'.val[t]! = if t = b'.val.toNat + 1 then v else arr.val[t]! := by
        intro α _ arr arr' v hup t
        rw [ok_of_spec (by step; all_goals omega : Array.update arr i3 v ⦃ r => r = arr.set i3 v ⦄) hup,
          Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi3v]
      have hi2e := hget nb' i2 hi2; have hi5e := hget nm' i5 hi5
      have hi6e := hget kd' i6 hi6; have hi7e := hget na' i7 hi7
      have hae := hupd nb' a i2 ha; have ha2e := hupd nm' a2 i5 ha2
      have ha3e := hupd kd' a3 i6 ha3; have ha4e := hupd na' a4 i7 ha4
      refine ⟨by omega, by omega, fun j hj hle => ?_, fun j hj hgt' => ?_⟩
      · rw [hae, ha2e, ha3e, ha4e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hleft j hj (by omega)
      · by_cases hjb : j = b'.val.toNat
        · subst hjb
          rw [hae, ha2e, ha3e, ha4e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, hi2e, hi5e, hi6e, hi7e]
          exact hleft b'.val.toNat (by omega) (by omega)
        · rw [hae, ha2e, ha3e, ha4e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hright j hj (by omega)
    · simp only [hgt, ite_false, ok.injEq] at hbody; subst hbody
      exact hdone rfl
  · simp only [hge, ite_false, ok.injEq] at hbody; subst hbody
    exact hdone rfl

/-- Full specification of the direction-scanning loop `w3_dfsc_loop0` at valid node `P`. -/
theorem w3_dfsc_loop0_spec (env : DfsEnv) (hCle : CleSpec) (B : List DfsState)
    (s : Srch) (P : DfsState) (q l1 l2 : Std.I32) (mask a : Std.U32) (d : Std.Usize)
    (hE : EnvMatch env s) (hM : MemoInv env (P :: B) s) (hV : ValidNode env P)
    (hPq : q.val = (P.q : Int)) (hPm : mask.val = P.mask) (hPd : d.val = P.depth)
    (hPl1 : l1.val = (P.l1 : Int)) (hPl2 : l2.val = (P.l2 : Int)) (hPa : a.val = P.packA)
    {s1 : Srch} {nb1 kd1 : Array Std.I32 6#usize} {nm1 na1 : Array Std.U32 6#usize}
    {c : Std.Usize} {found : Bool}
    (hok : u2rs.gw3.Search.w3_dfsc_loop0 s q mask d l1 l2 a
      (Array.repeat 6#usize 0#i32) (Array.repeat 6#usize 0#i32) (Array.repeat 6#usize 0#i32)
      (Array.repeat 6#usize 0#u32) (Array.repeat 6#usize 0#u32) 0#usize 0#i32 false =
      ok (s1, nb1, kd1, nm1, na1, c, found)) :
    DfsFrame s s1 ∧ c.val ≤ 6 ∧
    (found = false →
      let C := childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0
      ¬ dfsClose env P ∧
      MemoInv env (C ++ P :: B) s1 ∧
      (∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1) ∧
      (∀ j < c.val,
        (nb1.val[j]!).val = ((slotState nb1 nm1 kd1 na1 P.l1 j).q : Int) ∧
        (nm1.val[j]!).val = (slotState nb1 nm1 kd1 na1 P.l1 j).mask ∧
        (kd1.val[j]!).val = ((slotState nb1 nm1 kd1 na1 P.l1 j).l1 : Int) ∧
        (na1.val[j]!).val = (slotState nb1 nm1 kd1 na1 P.l1 j).packA) ∧
      (∀ Y, dfsStep env P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
        WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))) := by
  unfold u2rs.gw3.Search.w3_dfsc_loop0 at hok
  have hPax32 : P.ax ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  have hPay32 : P.ay ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  have hPaz32 : P.az ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.w3_dfsc_loop0.body q mask d l1 l2 a
      p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2.1 p.2.2.2.2.2.1 p.2.2.2.2.2.2.1
      p.2.2.2.2.2.2.2.1 p.2.2.2.2.2.2.2.2)
    (fun p =>
      let sc := p.1; let nb' := p.2.1; let kd' := p.2.2.2.1; let nm' := p.2.2.2.2.1
      let na' := p.2.2.2.2.2.1; let cc := p.2.2.2.2.2.2.1; let k := p.2.2.2.2.2.2.2.1
      let fnd := p.2.2.2.2.2.2.2.2
      0 ≤ k.val ∧ k.val ≤ 6 ∧ cc.val ≤ k.val.toNat ∧ DfsFrame s sc ∧
      (fnd = false →
        let C := childrenFrom nb' nm' kd' na' P.l1 cc.val 0
        (∀ dir < k.val.toNat, ¬ (dir ≠ P.l1 ^^^ 1 ∧ dir ≠ P.l2 ^^^ 1 ∧
          (P.q : Int) + stepDelta dir = (env.tl : Int) ∧ P.mask = env.w_full ∧
          ¬ ((0 ≤ env.w3_t0 ∧ ((dir : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
             (0 ≤ env.w3_t1 ∧ (dir : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) ∧
        MemoInv env (C ++ P :: B) sc ∧
        (∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1) ∧
        (∀ j < cc.val,
          (nb'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).q : Int) ∧
          (nm'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).mask ∧
          (kd'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).l1 : Int) ∧
          (na'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).packA) ∧
        (∀ dir < k.val.toNat, ∀ Y, dfsStepDir env P Y dir →
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))))
    (fun r =>
      DfsFrame s r.1 ∧ r.2.2.2.2.2.1.val ≤ 6 ∧
      (r.2.2.2.2.2.2 = false →
        let C := childrenFrom r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 r.2.2.2.2.2.1.val 0
        ¬ dfsClose env P ∧
        MemoInv env (C ++ P :: B) r.1 ∧
        (∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1) ∧
        (∀ j < r.2.2.2.2.2.1.val,
          (r.2.1.val[j]!).val = ((slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).q : Int) ∧
          (r.2.2.2.1.val[j]!).val = (slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).mask ∧
          (r.2.2.1.val[j]!).val = ((slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).l1 : Int) ∧
          (r.2.2.2.2.1.val[j]!).val = (slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).packA) ∧
        (∀ Y, dfsStep env P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
          WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))))
    ?_ (s, Array.repeat 6#usize 0#i32, Array.repeat 6#usize 0#i32, Array.repeat 6#usize 0#i32,
        Array.repeat 6#usize 0#u32, Array.repeat 6#usize 0#u32, 0#usize, 0#i32, false)
    (s1, nb1, kd1, nm1, na1, c, found)
    ⟨by decide, by decide, by simp, DfsFrame.refl s, fun _ =>
      ⟨fun _ h => by simp at h, by simpa [childrenFrom_nil] using hM,
       fun _ h => by simp [childrenFrom_nil] at h, fun _ h => by simp at h, fun _ h => by simp at h⟩⟩ hok
  rintro ⟨sc, nb', hv', kd', nm', na', cc, k, fnd⟩ cf ⟨hk0, hk6, hccle, hF, hinv⟩ hbody
  unfold u2rs.gw3.Search.w3_dfsc_loop0.body at hbody
  by_cases hklt : k < 6#i32
  · simp only [hklt, ite_true] at hbody
    have hk_lt : k.val < 6 := by scalar_tac
    cases fnd with
    | true =>
      simp only [ite_true, ok.injEq] at hbody; subst hbody
      exact ⟨hF, by omega, fun h => by cases h⟩
    | false =>
      simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at hbody
      obtain ⟨hncl, hMc, hCv, hSlots, hSteps⟩ := hinv rfl
      have hEc := hE.of_frame hF
      have hl1_x : (l1 ^^^ 1#i32).val = ((P.l1 ^^^ 1 : Nat) : Int) := by
        rw [i32_xor_one_val l1 (by omega) (by rcases hV.hl1 with h | ⟨_, h⟩ <;> omega),
          show l1.val.toNat = P.l1 by omega]
      have hl2_x : (l2 ^^^ 1#i32).val = ((P.l2 ^^^ 1 : Nat) : Int) := by
        rw [i32_xor_one_val l2 (by omega) (by rcases hV.hl2 with h | h <;> omega),
          show l2.val.toNat = P.l2 by omega]
      have hskip : ∀ (sc' : Srch) (k1 : Std.I32),
          DfsFrame sc sc' → MemoInv env (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc' →
          k1.val = k.val + 1 →
          (¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
            (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧
            ¬ ((0 ≤ env.w3_t0 ∧ ((k.val.toNat : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                  (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
               (0 ≤ env.w3_t1 ∧ (k.val.toNat : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) →
          (∀ Y, dfsStepDir env P Y k.val.toNat →
            ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
              WalkAbs.Hit (dfsSys env) (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) (Y :: L)) →
          0 ≤ k1.val ∧ k1.val ≤ 6 ∧ cc.val ≤ k1.val.toNat ∧ DfsFrame s sc' ∧
          (false = false →
            let C := childrenFrom nb' nm' kd' na' P.l1 cc.val 0
            (∀ dir < k1.val.toNat, ¬ (dir ≠ P.l1 ^^^ 1 ∧ dir ≠ P.l2 ^^^ 1 ∧
              (P.q : Int) + stepDelta dir = (env.tl : Int) ∧ P.mask = env.w_full ∧
              ¬ ((0 ≤ env.w3_t0 ∧ ((dir : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                    (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
                 (0 ≤ env.w3_t1 ∧ (dir : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) ∧
            MemoInv env (C ++ P :: B) sc' ∧
            (∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1) ∧
            (∀ j < cc.val,
              (nb'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).q : Int) ∧
              (nm'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).mask ∧
              (kd'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).l1 : Int) ∧
              (na'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).packA) ∧
            (∀ dir < k1.val.toNat, ∀ Y, dfsStepDir env P Y dir →
              ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))) := by
        intro sc' k1 hF' hM' hk1v hncl_k hst_k
        refine ⟨by omega, by omega, by omega, hF.trans hF', fun _ => ⟨fun dir hdir => ?_, hM', hCv, hSlots, fun dir hdir => ?_⟩⟩
        · by_cases hd : dir = k.val.toNat
          · subst hd; exact hncl_k
          · exact hncl dir (by omega)
        · by_cases hd : dir = k.val.toNat
          · subst hd; exact hst_k
          · exact hSteps dir (by omega)
      by_cases hne1 : k != l1 ^^^ 1#i32
      · simp only [hne1, ite_true] at hbody
        have hk_ne1 : k.val.toNat ≠ P.l1 ^^^ 1 := by
          intro heq; apply bne_iff_ne.mp hne1; apply IScalar.eq_of_val_eq; rw [hl1_x]; omega
        by_cases hne2 : k != l2 ^^^ 1#i32
        · simp only [hne2, ite_true] at hbody
          have hk_ne2 : k.val.toNat ≠ P.l2 ^^^ 1 := by
            intro heq; apply bne_iff_ne.mp hne2; apply IScalar.eq_of_val_eq; rw [hl2_x]; omega
          obtain ⟨dv, hdv, hbody⟩ := bind_eq_ok hbody
          obtain ⟨r, hr_eq, hbody⟩ := bind_eq_ok hbody
          have hku : (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := i32_hcast_usize_val k hk0
          have hdv_v : dv.val = stepDelta k.val.toNat := by
            rw [ok_of_spec (by step; all_goals omega : Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize k)
                ⦃ y => y = u2rs.cfg.DELTA.val[(IScalar.hcast .Usize k).val]'(by simp; omega) ⦄) hdv,
              ← gb _ _ (by simp; omega), hku]
            exact cfg_DELTA_val k.val.toNat (by omega)
          have hnb := env.hnb_in_range P.q hV.hq hV.hq_ok k.val.toNat (by omega)
          have hrv : r.val = (P.q : Int) + stepDelta k.val.toNat := by
            have hs : q + dv ⦃ y => y.val = q.val + dv.val ⦄ := by
              step; all_goals (rw [hPq, hdv_v]; omega)
            rw [ok_of_spec hs hr_eq, hPq, hdv_v]
          have hr_rng : 0 ≤ r.val ∧ r.val < 131072 := by rw [hrv]; exact hnb
          by_cases htl_eq : r = sc.tl
          · simp only [htl_eq, ite_true] at hbody
            obtain ⟨⟨a1, i4, fnd1⟩, hcl, hbody⟩ := bind_eq_ok hbody
            obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
            simp only [ok.injEq] at hbody; subst hbody
            have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
            have hF_tl : DfsFrame sc { sc with gw := { sc.gw with wpc := a1, w_fl := i4 } } := rfl
            cases fnd1 with
            | true => exact ⟨by omega, by omega, by omega, hF.trans hF_tl, fun h => by cases h⟩
            | false =>
              have hno_step_k : ∀ Y, dfsStepDir env P Y k.val.toNat → False := by
                intro Y hst
                have hreq : Y.q = env.tl := by
                  have h1 := hst.2.2.2.2.2.1
                  have h2 : r.val = (env.tl : Int) := by rw [htl_eq, hEc.htl]
                  omega
                exact hst.2.2.2.2.2.2.1 hreq
              have hncl_k : ¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
                  (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧
                  ¬ ((0 ≤ env.w3_t0 ∧ ((k.val.toNat : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                        (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
                     (0 ≤ env.w3_t1 ∧ (k.val.toNat : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int)))) := by
                rintro ⟨_, _, _, hm_eq, hnblk⟩
                have hmf : mask = sc.gw.w_full := IScalar.eq_of_val_eq (by rw [hPm, hEc.hfull, hm_eq])
                simp only [hmf, ite_true] at hcl
                obtain ⟨blk, hblk, hcl⟩ := bind_eq_ok hcl
                cases blk with
                | false =>
                  simp only [Bool.false_eq_true, ite_false] at hcl
                  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
                  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
                  obtain ⟨_, _, hcl⟩ := bind_eq_ok hcl
                  simp only [ok.injEq, Prod.mk.injEq] at hcl
                  exact Bool.true_ne_false hcl.2.2
                | true =>
                  apply hnblk
                  by_cases ht0 : sc.gw.w3_t0 >= 0#i32
                  · simp only [ht0, ite_true, lift, bind_ok] at hblk
                    have ht0_0 : 0 ≤ env.w3_t0 := by rw [← hEc.ht0]; scalar_tac
                    have ht0_x : (sc.gw.w3_t0 ^^^ 1#i32).val = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) := by
                      rw [i32_xor_one_val sc.gw.w3_t0 (by rw [hEc.ht0]; exact ht0_0)
                        (by rw [hEc.ht0]; have := hEc.ht0_rng; omega), hEc.ht0]
                    by_cases hkt0 : k = sc.gw.w3_t0 ^^^ 1#i32
                    · left; refine ⟨ht0_0, Or.inl ?_⟩
                      have := congrArg IScalar.val hkt0; rw [ht0_x] at this; omega
                    · simp only [hkt0, ite_false] at hblk
                      by_cases hl1t0 : l1 = sc.gw.w3_t0 ^^^ 1#i32
                      · left; refine ⟨ht0_0, Or.inr ?_⟩
                        have := congrArg IScalar.val hl1t0; rw [hPl1, ht0_x] at this; exact this
                      · simp only [hl1t0, ite_false] at hblk
                        by_cases ht1 : sc.gw.w3_t1 >= 0#i32
                        · simp only [ht1, ite_true, lift, bind_ok, ok.injEq] at hblk
                          have ht1_0 : 0 ≤ env.w3_t1 := by rw [← hEc.ht1]; scalar_tac
                          have ht1_x : (sc.gw.w3_t1 ^^^ 1#i32).val = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int) := by
                            rw [i32_xor_one_val sc.gw.w3_t1 (by rw [hEc.ht1]; exact ht1_0)
                              (by rw [hEc.ht1]; have := hEc.ht1_rng; omega), hEc.ht1]
                          have hkt1 : k = sc.gw.w3_t1 ^^^ 1#i32 := of_decide_eq_true hblk
                          right; refine ⟨ht1_0, ?_⟩
                          have := congrArg IScalar.val hkt1; rw [ht1_x] at this; omega
                        · simp only [ht1, ite_false, ok.injEq] at hblk; cases hblk
                  · simp only [ht0, ite_false] at hblk
                    by_cases ht1 : sc.gw.w3_t1 >= 0#i32
                    · simp only [ht1, ite_true, lift, bind_ok, ok.injEq] at hblk
                      have ht1_0 : 0 ≤ env.w3_t1 := by rw [← hEc.ht1]; scalar_tac
                      have ht1_x : (sc.gw.w3_t1 ^^^ 1#i32).val = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int) := by
                        rw [i32_xor_one_val sc.gw.w3_t1 (by rw [hEc.ht1]; exact ht1_0)
                          (by rw [hEc.ht1]; have := hEc.ht1_rng; omega), hEc.ht1]
                      have hkt1 : k = sc.gw.w3_t1 ^^^ 1#i32 := of_decide_eq_true hblk
                      right; refine ⟨ht1_0, ?_⟩
                      have := congrArg IScalar.val hkt1; rw [ht1_x] at this; omega
                    · simp only [ht1, ite_false, ok.injEq] at hblk; cases hblk
              exact hskip _ k1 hF_tl hMc hk1v hncl_k (fun Y hst => (hno_step_k Y hst).elim)
          · simp only [htl_eq, ite_false] at hbody
            have hr_ne_tl : (P.q : Int) + stepDelta k.val.toNat ≠ (env.tl : Int) := fun he =>
              htl_eq (IScalar.eq_of_val_eq (by rw [hrv, hEc.htl, he]))
            have hncl_k : ¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
                (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧ _) :=
              fun ⟨_, _, he, _⟩ => hr_ne_tl he
            obtain ⟨ci, hci, hbody⟩ := bind_eq_ok hbody
            simp only [lift, bind_ok] at hbody
            have hru_v : (IScalar.hcast UScalarTy.Usize r).val = r.val.toNat := i32_hcast_usize_val r hr_rng.1
            have hci_val : ci.val = env.cinf r.val.toNat := by
              have hcl := hEc.hcinf_len
              have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
                  (IScalar.hcast .Usize r) ⦃ y => y = sc.cinf.val[(IScalar.hcast .Usize r).val]'(by omega) ⦄ := by
                step; all_goals simp only [alloc.vec.Vec.length]; omega
              rw [ok_of_spec hs hci, ← gb _ _ (by omega), hru_v, hEc.hcinf_eq r.val.toNat (by omega)]
            by_cases hfr : (ci &&& 128#u8) = 0#u8
            · simp only [hfr, ite_true] at hbody
              have hci_fr : (env.cinf r.val.toNat &&& 128) = 0 := by
                rw [← hci_val, ← u8_and_128_eq_zero_iff]; exact hfr
              have hci_lt64 : env.cinf r.val.toNat < 64 := env.hcinf_low64 r.val.toNat (by omega) hci_fr
              let m2_u : Std.U32 := mask ||| UScalar.cast .U32 ci
              have hm2_v : m2_u.val = P.mask ||| env.cinf r.val.toNat := by
                show (mask ||| UScalar.cast .U32 ci).bv.toNat = _
                rw [UScalar.bv_or, BitVec.toNat_or, u8_cast_u32_val, hPm, hci_val]
              have hm2_lt64 : m2_u.val < 64 := by
                rw [hm2_v]; exact Nat.or_lt_two_pow (by have := hV.hmask; omega : P.mask < 2 ^ 6) (by omega)
              obtain ⟨⟨h, sc1⟩, hhc_call, hbody⟩ := bind_eq_ok hbody
              obtain ⟨i8, hi8, hbody⟩ := bind_eq_ok hbody
              obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
              obtain ⟨hF_hc, hhc_iff⟩ := hEc.hhc sc r m2_u h sc1 (DfsFrame.refl sc) hr_rng.1 hr_rng.2 hm2_lt64 hhc_call
              have hMc1 : MemoInv env (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc1 := by
                intro idx hidx hep; rw [hF_hc] at hidx hep ⊢; exact hMc idx hidx hep
              have hdi8 : i8.val = (P.depth : Int) + 1 := by
                have hd_v : (UScalar.hcast IScalarTy.I32 d).val = (P.depth : Int) := by
                  rw [usize_hcast_i32_val d (by have := hV.hdepth; have := env.hwr_le; omega), hPd]
                have hs : UScalar.hcast .I32 d + 1#i32 ⦃ y => y.val = (UScalar.hcast .I32 d).val + 1 ⦄ := by
                  step; all_goals (have := hV.hdepth; have := env.hwr_le; omega)
                rw [ok_of_spec hs hi8, hd_v]
              have hi9v : i9.val = (P.depth : Int) + 1 + h.val := by
                by_cases hb : IScalar.inBounds .I32 (i8.val + h.val)
                · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
                  have : i8 + h = ok w := hw; rw [this] at hi9; cases hi9; rw [hwv, hdi8]
                · have : i8 + h = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hi9; cases hi9
              by_cases hH_ok : i9 <= sc1.gw.w_r
              · simp only [hH_ok, ite_true] at hbody
                have hH_le : (P.depth : Int) + 1 + env.H r.val.toNat m2_u.val ≤ (env.w_r : Int) := by
                  rw [← hhc_iff P.depth, ← hi9v]
                  have : i9.val ≤ sc1.gw.w_r.val := by scalar_tac
                  rw [hF_hc] at this; rw [hEc.hwr] at this; exact this
                have hd1_le : P.depth + 1 ≤ env.w_r := by
                  have := env.hH_nonneg r.val.toNat m2_u.val; omega
                obtain ⟨i10, hi10, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i11, hi11, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i12, hi12, hbody⟩ := bind_eq_ok hbody
                obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i14, hi14, hbody⟩ := bind_eq_ok hbody
                obtain ⟨bwc, hbwc, hbody⟩ := bind_eq_ok hbody
                have hk_axis : i12.val = (if k.val.toNat / 2 = 0 then 1 else if k.val.toNat / 2 = 1 then 32 else 1024) := by
                  rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 by omega) with
                    h' | h' | h' | h' | h' | h'
                  · have hkl : k = 0#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                  · have hkl : k = 1#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                  · have hkl : k = 2#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                  · have hkl : k = 3#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                  · have hkl : k = 4#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                  · have hkl : k = 5#i32 := IScalar.eq_of_val_eq h'; subst hkl; cases hi10; cases hi11; cases hi12; decide
                let Y : DfsState :=
                  { q := r.val.toNat, mask := m2_u.val, l1 := k.val.toNat, l2 := P.l1,
                    ax := P.ax + if k.val.toNat / 2 = 0 then 1 else 0,
                    ay := P.ay + if k.val.toNat / 2 = 1 then 1 else 0,
                    az := P.az + if k.val.toNat / 2 = 2 then 1 else 0 }
                have hY_d : Y.depth = P.depth + 1 := by
                  dsimp [Y, DfsState.depth]
                  rcases (show k.val.toNat / 2 = 0 ∨ k.val.toNat / 2 = 1 ∨ k.val.toNat / 2 = 2 by omega) with h' | h' | h' <;>
                    simp [h'] <;> omega
                have hY_ax_lt : Y.ax < 32 ∧ Y.ay < 32 ∧ Y.az < 32 := by
                  have := env.hwr_le; dsimp [DfsState.depth] at hY_d; omega
                have ha2_v : a2.val = Y.packA := by
                  have hs : a + i12 ⦃ y => y.val = a.val + i12.val ⦄ := by
                    step; all_goals (rw [hPa]; unfold DfsState.packA; omega)
                  rw [ok_of_spec hs ha2, hPa, hk_axis]
                  dsimp only [Y, DfsState.packA]
                  rcases (show k.val.toNat / 2 = 0 ∨ k.val.toNat / 2 = 1 ∨ k.val.toNat / 2 = 2 by omega) with h' | h' | h' <;>
                    simp [h'] <;> omega
                have hY_valid : ValidChild env.l1_root Y :=
                  { hq := by omega, hmask := hm2_lt64, hl1 := by omega
                    hl2 := by rcases hV.hl1 with h' | ⟨_, h'⟩; exact Or.inl h'; exact Or.inr h'
                    hax := hY_ax_lt.1, hay := hY_ax_lt.2.1, haz := hY_ax_lt.2.2
                    hdepth_pos := by omega
                    hl2_depth1 := fun h7 => by
                      dsimp [Y] at h7
                      rcases hV.hl1 with h' | ⟨hd0, _⟩
                      · omega
                      · exact ⟨by omega, by rw [← hV.hroot_l1 hd0]; exact h7⟩
                    hl2_of_depth1 := fun hd1 => by
                      have hd0 : P.depth = 0 := by omega
                      exact hV.hroot_l1 hd0 }
                have hY_node : ValidNode env Y :=
                  { hq := by omega, hq_ok := Or.inr hci_fr, hmask := hm2_lt64
                    hdepth := by omega, hl1 := Or.inl (by omega)
                    hl2 := hY_valid.hl2, hroot_l1 := fun hd0 => by omega }
                have hY_unique : ∀ Y', dfsStepDir env P Y' k.val.toNat → Y' = Y := by
                  intro Y' hst
                  cases Y'
                  dsimp only [dfsStepDir] at hst
                  have hq' : _ = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                  have hm' : _ = m2_u.val := by rw [hst.2.2.2.2.2.2.2.2.1, hm2_v, hq']
                  simp only [Y, DfsState.mk.injEq]
                  exact ⟨hq', hm', hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1,
                    hst.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hst.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                have hwc_iff := hEc.hwc sc1 r m2_u a2 i14 bwc hF_hc hr_rng.1 hr_rng.2 hm2_lt64 hbwc
                have hYu := packA_unpack hY_valid.hax hY_valid.hay hY_valid.haz
                rw [ha2_v, hYu.1, hYu.2.1, hYu.2.2] at hwc_iff
                cases bwc with
                | false =>
                  simp only [Bool.false_eq_true, ite_false] at hbody
                  obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                  simp only [ok.injEq] at hbody; subst hbody
                  have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
                  exact hskip sc1 k1 hF_hc hMc1 hk1v hncl_k (fun Y' hst => by
                    have := hY_unique Y' hst; subst this
                    have hT : false = true := hwc_iff.mpr hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    cases hT)
                | true =>
                  simp only [ite_true] at hbody
                  obtain ⟨l11, hl11, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i15, hi15, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨lk, hlk, hbody⟩ := bind_eq_ok hbody
                  simp only [lift, bind_ok] at hbody
                  obtain ⟨i17, hi17, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i19, hi19, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i20, hi20, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i21, hi21, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨⟨bmemo, sc2⟩, hmemo, hbody⟩ := bind_eq_ok hbody
                  have hl11v : l11.val = (if P.l1 < 6 then (P.l1 : Int) else 0) := by
                    by_cases hl6 : l1 < 6#i32
                    · simp only [hl6, ite_true, ok.injEq] at hl11; subst hl11
                      have : P.l1 < 6 := by have : l1.val < 6 := by scalar_tac; omega
                      rw [if_pos this, hPl1]
                    · simp only [hl6, ite_false, ok.injEq] at hl11; subst hl11
                      have : ¬ (P.l1 < 6) := by have : 6 ≤ l1.val := by scalar_tac; omega
                      rw [if_neg this]; rfl
                  have hlkv : lk.val = ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat : Int) := by
                    have hi15v : i15.val = l11.val * 6 :=
                      ok_of_spec (by step; all_goals (rw [hl11v]; split <;> omega) : l11 * 6#i32 ⦃ y => y.val = l11.val * 6 ⦄) hi15
                    have hlk' : lk.val = i15.val + k.val :=
                      ok_of_spec (by step; all_goals (rw [hi15v, hl11v]; split <;> omega) : i15 + k ⦃ y => y.val = i15.val + k.val ⦄) hlk
                    rw [hlk', hi15v, hl11v]; split <;> omega
                  have hkey_v : (i21 ||| m2_u).val = Y.memoKey := by
                    have hi16v : (IScalar.hcast UScalarTy.U32 r).val = r.val.toNat := i32_hcast_u32_val r hr_rng.1
                    have hi17v : i17.val = r.val.toNat * 37 := by
                      have hs : (IScalar.hcast .U32 r) * 37#u32 ⦃ y => y.val = (IScalar.hcast .U32 r).val * 37 ⦄ := by
                        step; all_goals omega
                      rw [ok_of_spec hs hi17, hi16v]
                    have hi18v : (IScalar.hcast UScalarTy.U32 lk).val = (if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat := by
                      rw [i32_hcast_u32_val lk (by rw [hlkv]; omega), hlkv]; omega
                    have hi19v : i19.val = r.val.toNat * 37 + ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat) := by
                      have hs : i17 + IScalar.hcast .U32 lk ⦃ y => y.val = i17.val + (IScalar.hcast .U32 lk).val ⦄ := by
                        step; all_goals omega
                      rw [ok_of_spec hs hi19, hi17v, hi18v]
                    have hi20v : i20.val = r.val.toNat * 37 + ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat) + 1 := by
                      have hs : i19 + 1#u32 ⦃ y => y.val = i19.val + 1 ⦄ := by step; all_goals omega
                      rw [ok_of_spec hs hi20, hi19v]
                    have hi21v : i21.val = i20.val * 64 := by
                      have hs : i20 <<< 6#i32 ⦃ y => y.val = (i20.val * 2 ^ 6) % 2 ^ 32 ⦄ := by
                        step; all_goals omega
                      have h' := ok_of_spec hs hi21
                      have hlt32 : i20.val * 64 < 2 ^ 32 := by rw [hi20v]; split <;> omega
                      rw [show (2 ^ 6 : Nat) = 64 by norm_num, Nat.mod_eq_of_lt hlt32] at h'
                      exact h'
                    show (i21 ||| m2_u).bv.toNat = Y.memoKey
                    rw [UScalar.bv_or, BitVec.toNat_or]
                    have hor_add : i21.val ||| m2_u.val = i21.val + m2_u.val := by
                      apply Nat.or_eq_add_of_and_eq_zero
                      apply Nat.eq_of_testBit_eq; intro j
                      rw [Nat.testBit_and, Nat.zero_testBit]
                      by_cases hj6 : j < 6
                      · have hdiv : i21.val % 64 = 0 := by rw [hi21v]; omega
                        have ht := congrArg (fun n => n.testBit j) hdiv
                        rw [show (64 : Nat) = 2 ^ 6 by norm_num, Nat.testBit_mod_two_pow,
                          Nat.zero_testBit, decide_eq_true hj6, Bool.true_and] at ht
                        rw [ht]; rfl
                      · have hm0 : m2_u.val.testBit j = false :=
                          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hm2_lt64 (Nat.pow_le_pow_right (by omega) (by omega)))
                        rw [hm0]; simp
                    show i21.val ||| m2_u.val = Y.memoKey
                    rw [hor_add, hi21v, hi20v]; rfl
                  obtain ⟨hsc2_eq, hmemo_f, hmemo_t⟩ := w3c_memo_spec env hCle
                    (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc1 (i21 ||| m2_u) a2 Y
                    hY_valid hkey_v ha2_v hMc1 hmemo
                  have hF_m : DfsFrame sc1 sc2 := by unfold DfsFrame; rw [hsc2_eq]
                  cases bmemo with
                  | false =>
                    simp only [Bool.false_eq_true, ite_false] at hbody
                    obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                    simp only [ok.injEq] at hbody; subst hbody
                    have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
                    obtain ⟨hsc2_same, hY_hit⟩ := hmemo_f rfl
                    exact hskip sc2 k1 (hF_hc.trans hF_m) (by rw [hsc2_same]; exact hMc1) hk1v hncl_k
                      (fun Y' hst => by rw [hY_unique Y' hst]; exact hY_hit)
                  | true =>
                    simp only [ite_true, lift, bind_ok] at hbody
                    obtain ⟨b2, hb2, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨⟨nb2, hv2, kd2, nm2, na2, b3⟩, hshift, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨i23, hi23, hbody⟩ := bind_eq_ok hbody
                    simp only [lift, bind_ok] at hbody
                    obtain ⟨a1', ha1', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a4', ha4', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a5', ha5', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a6', ha6', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                    simp only [ok.injEq] at hbody; subst hbody
                    have hb2v : b2.val = (cc.val : Int) - 1 := by
                      have hv := usize_hcast_i32_val cc (by omega)
                      have hs : UScalar.hcast .I32 cc - 1#i32 ⦃ y => y.val = (UScalar.hcast .I32 cc).val - 1 ⦄ := by
                        step; all_goals omega
                      rw [ok_of_spec hs hb2, hv]
                    obtain ⟨hb3lo, hb3hi, hsh_fwd, hsh_bwd⟩ := w3_dfsc_loop0_loop0_spec nb' hv' kd' nm' na' h b2 cc.val (by omega) hb2v hshift
                    have hi23v : i23.val = b3.val + 1 := ok_of_spec (by step; all_goals omega : b3 + 1#i32 ⦃ y => y.val = b3.val + 1 ⦄) hi23
                    have hbuv : (IScalar.hcast UScalarTy.Usize i23).val = (b3.val + 1).toNat := by
                      rw [i32_hcast_usize_val i23 (by omega), hi23v]
                    have hc1v : c1.val = cc.val + 1 := ok_of_spec (by step : cc + 1#usize ⦃ y => y.val = cc.val + 1 ⦄) hc1
                    have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
                    have hupd : ∀ {α} [Inhabited α] (arr arr' : Array α 6#usize) (v : α),
                        Array.update arr (IScalar.hcast .Usize i23) v = ok arr' →
                        ∀ t, arr'.val[t]! = if t = (b3.val + 1).toNat then v else arr.val[t]! := by
                      intro α _ arr arr' v hup t
                      rw [ok_of_spec (by step; all_goals omega : Array.update arr (IScalar.hcast .Usize i23) v
                          ⦃ y => y = arr.set _ v ⦄) hup,
                        Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hbuv]
                    have ha1e := hupd nb2 a1' r ha1'
                    have ha4e := hupd nm2 a4' m2_u ha4'
                    have ha5e := hupd kd2 a5' k ha5'
                    have ha6e := hupd na2 a6' a2 ha6'
                    have hslot_new : slotState a1' a4' a5' a6' P.l1 (b3.val + 1).toNat = Y := by
                      unfold slotState
                      rw [ha1e, ha4e, ha5e, ha6e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl,
                        ha2_v, hYu.1, hYu.2.1, hYu.2.2]; rfl
                    have hC_sub : ∀ X ∈ Y :: childrenFrom nb' nm' kd' na' P.l1 cc.val 0,
                        X ∈ childrenFrom a1' a4' a5' a6' P.l1 c1.val 0 := by
                      intro X hX
                      rw [mem_childrenFrom_iff]
                      rcases List.mem_cons.mp hX with rfl | hX
                      · exact ⟨(b3.val + 1).toNat, by omega, by omega, hslot_new.symm⟩
                      · rw [mem_childrenFrom_iff] at hX
                        obtain ⟨j, _, hjc, rfl⟩ := hX
                        obtain ⟨j', hj'lt, hj'ne, e1, e2, e3, e4⟩ := hsh_fwd j hjc
                        refine ⟨j', by omega, by omega, ?_⟩
                        unfold slotState
                        rw [ha1e, ha4e, ha5e, ha6e, if_neg hj'ne, if_neg hj'ne, if_neg hj'ne, if_neg hj'ne,
                          e1, e2, e3, e4]
                    have hB_sub : ∀ X ∈ Y :: (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B),
                        X ∈ childrenFrom a1' a4' a5' a6' P.l1 c1.val 0 ++ P :: B := by
                      intro X hX
                      rcases List.mem_cons.mp hX with rfl | hX
                      · exact List.mem_append_left _ (hC_sub Y List.mem_cons_self)
                      · rcases List.mem_append.mp hX with hC | hPB
                        · exact List.mem_append_left _ (hC_sub X (List.mem_cons_of_mem _ hC))
                        · exact List.mem_append_right _ hPB
                    refine ⟨by omega, by omega, by omega, hF.trans (hF_hc.trans hF_m), fun _ =>
                      ⟨fun dir hdir => ?_, (hmemo_t rfl).mono hB_sub, fun X hX => ?_, fun j' hj' => ?_, fun dir hdir Y' hst L hw => ?_⟩⟩
                    · by_cases hd : dir = k.val.toNat
                      · subst hd; exact hncl_k
                      · exact hncl dir (by omega)
                    · rw [mem_childrenFrom_iff] at hX
                      obtain ⟨j', _, hj'lt, rfl⟩ := hX
                      by_cases hjb : j' = (b3.val + 1).toNat
                      · subst hjb; rw [hslot_new]; exact ⟨hY_node, hY_d, rfl⟩
                      · obtain ⟨j, hjc, e1, e2, e3, e4⟩ := hsh_bwd j' (by omega) hjb
                        have heq : slotState a1' a4' a5' a6' P.l1 j' = slotState nb' nm' kd' na' P.l1 j := by
                          unfold slotState
                          rw [ha1e, ha4e, ha5e, ha6e, if_neg hjb, if_neg hjb, if_neg hjb, if_neg hjb, e1, e2, e3, e4]
                        rw [heq]; exact hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hjc, rfl⟩)
                    · by_cases hjb : j' = (b3.val + 1).toNat
                      · subst hjb
                        rw [hslot_new, ha1e, ha4e, ha5e, ha6e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ha2_v]
                        exact ⟨by omega, rfl, by omega, rfl⟩
                      · obtain ⟨j, hjc, e1, e2, e3, e4⟩ := hsh_bwd j' (by omega) hjb
                        have heq : slotState a1' a4' a5' a6' P.l1 j' = slotState nb' nm' kd' na' P.l1 j := by
                          unfold slotState
                          rw [ha1e, ha4e, ha5e, ha6e, if_neg hjb, if_neg hjb, if_neg hjb, if_neg hjb, e1, e2, e3, e4]
                        rw [heq, ha1e, ha4e, ha5e, ha6e, if_neg hjb, if_neg hjb, if_neg hjb, if_neg hjb, e1, e2, e3, e4]
                        exact hSlots j hjc
                    · by_cases hd : dir = k.val.toNat
                      · subst hd
                        have hYe := hY_unique Y' hst; subst hYe
                        exact ⟨Y, List.mem_cons_self, Y, List.mem_append_left _ (hC_sub Y List.mem_cons_self),
                          (dfsSys env).dom_refl Y⟩
                      · exact WalkAbs.hit_mono (dfsSys env) (fun X hX => hB_sub X (List.mem_cons_of_mem _ hX))
                          (hSteps dir (by omega) Y' hst L hw)
              · simp only [hH_ok, ite_false] at hbody
                obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                simp only [ok.injEq] at hbody; subst hbody
                have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
                have hnotH : ¬ ((P.depth : Int) + 1 + env.H r.val.toNat m2_u.val ≤ (env.w_r : Int)) := by
                  rw [← hhc_iff P.depth, ← hi9v]
                  have : sc1.gw.w_r.val < i9.val := by scalar_tac
                  rw [hF_hc] at this; rw [hEc.hwr] at this; omega
                exact hskip sc1 k1 hF_hc hMc1 hk1v hncl_k (fun Y' hst => by
                  exfalso; apply hnotH
                  have hq' : Y'.q = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                  have hm' : Y'.mask = m2_u.val := by rw [hst.2.2.2.2.2.2.2.2.1, hm2_v, hq']
                  rw [← hq', ← hm']; exact hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            · simp only [hfr, ite_false] at hbody
              obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
              simp only [ok.injEq] at hbody; subst hbody
              have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
              exact hskip sc k1 (DfsFrame.refl sc) hMc hk1v hncl_k (fun Y hst => by
                exfalso
                have hq' : Y.q = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                apply hfr
                rw [u8_and_128_eq_zero_iff, hci_val, ← hq']
                exact hst.2.2.2.2.2.2.2.1)
        · simp only [hne2, ite_false] at hbody
          obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
          simp only [ok.injEq] at hbody; subst hbody
          have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
          have heq2 : k.val.toNat = P.l2 ^^^ 1 := by
            have : k = l2 ^^^ 1#i32 := by by_contra hc; exact hne2 (bne_iff_ne.mpr hc)
            have := congrArg IScalar.val this; rw [hl2_x] at this; omega
          exact hskip sc k1 (DfsFrame.refl sc) hMc hk1v (fun ⟨_, h, _⟩ => h heq2)
            (fun _ hst => absurd heq2 hst.2.2.1)
      · simp only [hne1, ite_false] at hbody
        obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
        simp only [ok.injEq] at hbody; subst hbody
        have hk1v : k1.val = k.val + 1 := ok_of_spec (by step : k + 1#i32 ⦃ y => y.val = k.val + 1 ⦄) hk1
        have heq1 : k.val.toNat = P.l1 ^^^ 1 := by
          have : k = l1 ^^^ 1#i32 := by by_contra hc; exact hne1 (bne_iff_ne.mpr hc)
          have := congrArg IScalar.val this; rw [hl1_x] at this; omega
        exact hskip sc k1 (DfsFrame.refl sc) hMc hk1v (fun ⟨h, _⟩ => h heq1)
          (fun _ hst => absurd heq1 hst.2.1)
  · simp only [hklt, ite_false, ok.injEq] at hbody; subst hbody
    have hk6' : k.val = 6 := by scalar_tac
    refine ⟨hF, by omega, fun hf => ?_⟩
    obtain ⟨hncl, hMc, hCv, hSlots, hSteps⟩ := hinv hf
    refine ⟨fun ⟨dir, hdir, hrest⟩ => hncl dir (by omega) hrest, hMc, hCv, hSlots,
      fun Y ⟨dir, hst⟩ => hSteps dir (by have := hst.1; omega) Y hst⟩

/-! ### Three motives and mutual fixpoint induction for `w3_dfsc` -/

def MotiveDfsc (env : DfsEnv)
    (f1 : Srch → Std.I32 → Std.U32 → Std.Usize → Std.I32 → Std.I32 → Std.U32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s q mask d l1 l2 a r s',
    f1 s q mask d l1 l2 a = ok (r, s') →
    ∀ (P : DfsState) (B : List DfsState),
      EnvMatch env s → ValidNode env P → MemoInv env (P :: B) s →
      q.val = (P.q : Int) → mask.val = P.mask → d.val = P.depth →
      l1.val = (P.l1 : Int) → l2.val = (P.l2 : Int) → a.val = P.packA →
      DfsFrame s s' ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L)

def MotiveRoot (env : DfsEnv)
    (f2 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i l1 r s',
    f2 s nb nm kd na c i l1 = ok (r, s') →
    ∀ (B : List DfsState),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (env.l1_root : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na env.l1_root j
        ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na env.l1_root c.val i.val ++ B) s →
      DfsFrame s s' ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na env.l1_root c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

def MotiveChild (env : DfsEnv)
    (f3 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i d l1 r s',
    f3 s nb nm kd na c i d l1 = ok (r, s') →
    ∀ (B : List DfsState) (l1_par : Nat),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (l1_par : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na l1_par j
        ValidNode env Y ∧ Y.depth = d.val + 1 ∧ Y.l2 = l1_par ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na l1_par c.val i.val ++ B) s →
      DfsFrame s s' ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na l1_par c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

theorem admissible_motiveDfsc (env : DfsEnv) : Lean.Order.admissible (MotiveDfsc env) := by
  unfold MotiveDfsc
  refine Lean.Order.admissible_pi_apply _ fun s =>
    Lean.Order.admissible_pi_apply _ fun q =>
    Lean.Order.admissible_pi_apply _ fun mask =>
    Lean.Order.admissible_pi_apply _ fun d =>
    Lean.Order.admissible_pi_apply _ fun l1 =>
    Lean.Order.admissible_pi_apply _ fun l2 =>
    Lean.Order.admissible_pi_apply _ fun a => ?_
  exact admissible_result_ok (fun p =>
    ∀ (P : DfsState) (B : List DfsState),
      EnvMatch env s → ValidNode env P → MemoInv env (P :: B) s →
      q.val = (P.q : Int) → mask.val = P.mask → d.val = P.depth →
      l1.val = (P.l1 : Int) → l2.val = (P.l2 : Int) → a.val = P.packA →
      DfsFrame s p.2 ∧
      (p.1 = 0#i32 → MemoInv env B p.2 ∧
        ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L))

theorem admissible_motiveRoot (env : DfsEnv) : Lean.Order.admissible (MotiveRoot env) := by
  unfold MotiveRoot
  refine Lean.Order.admissible_pi_apply _ fun s =>
    Lean.Order.admissible_pi_apply _ fun nb =>
    Lean.Order.admissible_pi_apply _ fun nm =>
    Lean.Order.admissible_pi_apply _ fun kd =>
    Lean.Order.admissible_pi_apply _ fun na =>
    Lean.Order.admissible_pi_apply _ fun c =>
    Lean.Order.admissible_pi_apply _ fun i =>
    Lean.Order.admissible_pi_apply _ fun l1 => ?_
  exact admissible_result_ok (fun p =>
    ∀ (B : List DfsState),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (env.l1_root : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na env.l1_root j
        ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na env.l1_root c.val i.val ++ B) s →
      DfsFrame s p.2 ∧
      (p.1 = 0#i32 → MemoInv env B p.2 ∧
        ∀ Y ∈ childrenFrom nb nm kd na env.l1_root c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)))

theorem admissible_motiveChild (env : DfsEnv) : Lean.Order.admissible (MotiveChild env) := by
  unfold MotiveChild
  refine Lean.Order.admissible_pi_apply _ fun s =>
    Lean.Order.admissible_pi_apply _ fun nb =>
    Lean.Order.admissible_pi_apply _ fun nm =>
    Lean.Order.admissible_pi_apply _ fun kd =>
    Lean.Order.admissible_pi_apply _ fun na =>
    Lean.Order.admissible_pi_apply _ fun c =>
    Lean.Order.admissible_pi_apply _ fun i =>
    Lean.Order.admissible_pi_apply _ fun d =>
    Lean.Order.admissible_pi_apply _ fun l1 => ?_
  exact admissible_result_ok (fun p =>
    ∀ (B : List DfsState) (l1_par : Nat),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (l1_par : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na l1_par j
        ValidNode env Y ∧ Y.depth = d.val + 1 ∧ Y.l2 = l1_par ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na l1_par c.val i.val ++ B) s →
      DfsFrame s p.2 ∧
      (p.1 = 0#i32 → MemoInv env B p.2 ∧
        ∀ Y ∈ childrenFrom nb nm kd na l1_par c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)))

/-- Goal 2 (`w3_dfsc_sound`): mutual fixpoint induction proving claim (C) of `SPRINT.md` item 8:
if `w3_dfsc` at `P` (with stack `P :: B`) returns `0`, then every relaxed walk from `P` hits `B`
at a position `≥ 1`, and `MemoInv env B s'` holds on exit. -/
theorem w3_dfsc_sound (env : DfsEnv) (hCle : CleSpec) :
    MotiveDfsc env u2rs.gw3.Search.w3_dfsc ∧
    MotiveRoot env u2rs.gw3.Search.w3_root_children ∧
    MotiveChild env u2rs.gw3.Search.w3_children := by
  refine u2rs.gw3.Search.w3_dfsc.fixpoint_induct
    (MotiveDfsc env) (MotiveRoot env) (MotiveChild env)
    (admissible_motiveDfsc env) (admissible_motiveRoot env) (admissible_motiveChild env)
    ?_ ?_ ?_
  · -- Step 1: `w3_dfsc`
    intro f1 f2 f3 _ ihRoot ihChild s q mask d l1 l2 a r s' hok P B hE hV hM hPq hPm hPd hPl1 hPl2 hPa
    obtain ⟨wst, _, hok⟩ := bind_eq_ok hok
    by_cases hlim : wst > s.c.gwlim
    · simp only [hlim, ite_true, ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      exact ⟨rfl, fun h => by exfalso; exact absurd h (by decide)⟩
    · simp only [hlim, ite_false] at hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
      by_cases hcins : s.gw.w_cins > i5
      · simp only [hcins, ite_true, ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        exact ⟨rfl, fun h => by exfalso; exact absurd h (by decide)⟩
      · simp only [hcins, ite_false] at hok
        obtain ⟨a1, _, hok⟩ := bind_eq_ok hok
        obtain ⟨i6, _, hok⟩ := bind_eq_ok hok
        obtain ⟨⟨s1, nb1, kd1, nm1, na1, c, found⟩, hloop0, hok⟩ := bind_eq_ok hok
        let s0 : Srch := { s with gw := { s.gw with w_states := wst, wpc := a1, w_dead1 := i6 } }
        have hF0 : DfsFrame s s0 := rfl
        have hE0 := hE.of_frame hF0
        have hM0 : MemoInv env (P :: B) s0 := hM
        obtain ⟨hF1, hc6, hloop_post⟩ := w3_dfsc_loop0_spec env hCle B s0 P q l1 l2 mask a d
          hE0 hM0 hV hPq hPm hPd hPl1 hPl2 hPa hloop0
        cases found with
        | true =>
          simp only [ite_true, ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          exact ⟨hF0.trans hF1, fun h => by exfalso; exact absurd h (by decide)⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hok
          obtain ⟨hncl, hMc, hCv, hSlots, hSteps⟩ := hloop_post rfl
          have hE1 := hE0.of_frame hF1
          have hfinish : DfsFrame s1 s' ∧
              (r = 0#i32 → MemoInv env (P :: B) s' ∧
                ∀ Y ∈ childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0,
                  ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L)) := by
            by_cases hd0 : d = 0#usize
            · simp only [hd0, ite_true] at hok
              obtain ⟨live, _, hok⟩ := bind_eq_ok hok
              simp only [lift, bind_ok] at hok
              have hPd0 : P.depth = 0 := by rw [← hPd, hd0]; rfl
              have hl1r : P.l1 = env.l1_root := hV.hroot_l1 hPd0
              let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := 63#u32 &&& ~~~ live } }
              have hF1' : DfsFrame s1 s1' := rfl
              obtain ⟨hF2, hR0⟩ := ihRoot s1' nb1 nm1 kd1 na1 c 0#usize l1 r s' hok (P :: B)
                (hE1.of_frame hF1') hc6 (by simp) (by rw [hPl1, hl1r])
                (fun j _ hj => by
                  rw [← hl1r]
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                (by rw [← hl1r]; exact hMc)
              refine ⟨hF1'.trans hF2, fun hr0 => ?_⟩
              obtain ⟨hM_out, hC_out⟩ := hR0 hr0
              exact ⟨hM_out, by rw [hl1r]; exact hC_out⟩
            · simp only [hd0, ite_false] at hok
              exact ihChild s1 nb1 nm1 kd1 na1 c 0#usize d l1 r s' hok (P :: B) P.l1
                hE1 hc6 (by simp) hPl1
                (fun j _ hj => by
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                hMc
          obtain ⟨hF_end, h0_end⟩ := hfinish
          refine ⟨(hF0.trans hF1).trans hF_end, fun hr0 => ?_⟩
          obtain ⟨hM_PB, hC_PB⟩ := h0_end hr0
          have hY_all : ∀ Y, (dfsSys env).step P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
              WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L) := fun Y hst =>
            pop_list (dfsSys env) (childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0) (P :: B) hC_PB
              (hSteps Y hst)
          have hP_dead := WalkAbs.node_dead (dfsSys env) hncl hY_all
          exact ⟨hM_PB.pop hP_dead, hP_dead⟩
  · -- Step 2: `w3_root_children`
    intro f1 f2 f3 ihDfsc ihRoot _ s nb nm kd na c i l1 r s' hok B hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true, ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi3e : i3 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi3, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na env.l1_root i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, hDfsc0⟩ := ihDfsc s i1 i2 1#usize i3 l1 i4 v s1 hdfsc Yi
        (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by rw [hYi_d]; rfl)
        (by rw [hi3e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi4e]; exact hYi_a)
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true, ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        exact ⟨hF1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
        simp only [lift, bind_ok] at hok
        obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
        have hi7v : i7.val = i.val + 1 := ok_of_spec (by step; all_goals omega : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi7
        let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := s1.gw.w_dead1 ||| i5 } }
        have hF1' : DfsFrame s1 s1' := rfl
        obtain ⟨hF2, hRest0⟩ := ihRoot s1' nb nm kd na c i7 l1 r s' hok B
          ((hE.of_frame hF1).of_frame hF1') hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi7v]; exact hM1)
        refine ⟨(hF1.trans hF1').trans hF2, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi7v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest
  · -- Step 3: `w3_children`
    intro f1 f2 f3 ihDfsc _ ihChild s nb nm kd na c i d l1 r s' hok B l1_par hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true, ok.injEq, Prod.mk.injEq] at hok
      rcases hok with ⟨rfl, rfl⟩
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      have hi5e : i5 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals omega : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi5, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na l1_par i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      have hi3v : i3.val = d.val + 1 := by
        have hd_le : d.val < 32 := by have := hYi_v.hdepth; have := env.hwr_le; omega
        exact ok_of_spec (by step; all_goals omega : d + 1#usize ⦃ y => y.val = d.val + 1 ⦄) hi3
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, hDfsc0⟩ := ihDfsc s i1 i2 i3 i4 l1 i5 v s1 hdfsc Yi
        (childrenFrom nb nm kd na l1_par c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by omega)
        (by rw [hi4e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi5e]; exact hYi_a)
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true, ok.injEq, Prod.mk.injEq] at hok
        rcases hok with ⟨rfl, rfl⟩
        exact ⟨hF1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
        have hi6v : i6.val = i.val + 1 := ok_of_spec (by step; all_goals omega : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi6
        obtain ⟨hF2, hRest0⟩ := ihChild s1 nb nm kd na c i6 d l1 r s' hok B l1_par
          (hE.of_frame hF1) hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi6v]; exact hM1)
        refine ⟨hF1.trans hF2, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi6v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na l1_par c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest

/-- At the root `P0` with a fresh memo epoch, if any relaxed walk `Walk (dfsSys env) (P0 :: L_gap)`
exists (supplied by the gap walk), then `w3_dfsc` CANNOT return `0` (and preserves `DfsFrame`). -/
theorem w3_dfsc_root_not_zero (env : DfsEnv) (hCle : CleSpec) (s : Srch) (P0 : DfsState)
    (q l1 l2 : Std.I32) (hE : EnvMatch env s) (hV : ValidNode env P0)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep)
    (hPq : q.val = (P0.q : Int)) (hPm : P0.mask = 0) (hPd : P0.depth = 0)
    (hPl1 : l1.val = (P0.l1 : Int)) (hPl2 : l2.val = (P0.l2 : Int)) (hPa : P0.packA = 0)
    (hGap : ∃ L_gap, WalkAbs.Walk (dfsSys env) (P0 :: L_gap))
    {r : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w3_dfsc s q 0#u32 0#usize l1 l2 0#u32 = ok (r, s')) :
    DfsFrame s s' ∧ r ≠ 0#i32 := by
  have hM0 : MemoInv env [P0] s := MemoInv.of_fresh_epoch env [P0] s hfresh
  obtain ⟨hF, h0⟩ := (w3_dfsc_sound env hCle).1 s q 0#u32 0#usize l1 l2 0#u32 r s' hok P0 []
    hE hV hM0 hPq (by rw [hPm]; rfl) (by rw [hPd]; rfl) hPl1 hPl2 (by rw [hPa]; rfl)
  refine ⟨hF, fun hr0 => ?_⟩
  obtain ⟨_, hhit⟩ := h0 hr0
  obtain ⟨L_gap, hW⟩ := hGap
  exact WalkAbs.no_walk (dfsSys env) hhit L_gap hW

/-! ## 5. Goals 3 & 4: `CinfClean` restoration (`gwalk3_loop`), `Gwalk3Frame`, and `gwalk3_not_dead` -/

/-- `CinfClean s`: low 7 scratch bits of every `cinf` entry are 0. -/
def CinfClean (s : Srch) : Prop :=
  ∀ p < s.cinf.val.length, ((s.cinf.val[p]!).val &&& 127) = 0

/-- `CinfTracked cinf0 s`: every modified `cinf` entry retains bit 7 of `cinf0` and is listed in
`s.gw.w_cl[0..w_ncl)`. -/
def CinfTracked (cinf0 : alloc.vec.Vec Std.U8) (s : Srch) : Prop :=
  s.cinf.val.length = cinf0.val.length ∧
  s.gw.w_ncl.val ≤ 64 ∧
  (∀ t < s.gw.w_ncl.val, 0 ≤ (s.gw.w_cl.val[t]!).val ∧ (s.gw.w_cl.val[t]!).val.toNat < cinf0.val.length) ∧
  (∀ p < cinf0.val.length, ((s.cinf.val[p]!).val &&& 128) = ((cinf0.val[p]!).val &&& 128)) ∧
  (∀ p < cinf0.val.length, s.cinf.val[p]! ≠ cinf0.val[p]! →
    ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int))

/-- Frame of `gwalk3`: changes ONLY `gw` and `st` (every other field, INCLUDING `cinf` after
restoration, is identical to the input state). -/
def Gwalk3Frame (s s' : Srch) : Prop :=
  s' = { s with st := s'.st, gw := s'.gw }

theorem Gwalk3Frame.refl (s : Srch) : Gwalk3Frame s s := rfl

theorem Gwalk3Frame.trans {s1 s2 s3 : Srch} (h12 : Gwalk3Frame s1 s2) (h23 : Gwalk3Frame s2 s3) :
    Gwalk3Frame s1 s3 := by
  unfold Gwalk3Frame at *; rw [h23, h12]

/-- Frame of `gwalk3_body` before the cleanup loop: changes ONLY `cinf`, `st`, and `gw`. -/
def Gwalk3BodyFrame (s s' : Srch) : Prop :=
  s' = { s with cinf := s'.cinf, st := s'.st, gw := s'.gw }

theorem Gwalk3BodyFrame.refl (s : Srch) : Gwalk3BodyFrame s s := rfl

theorem Gwalk3BodyFrame.trans {s1 s2 s3 : Srch}
    (h12 : Gwalk3BodyFrame s1 s2) (h23 : Gwalk3BodyFrame s2 s3) : Gwalk3BodyFrame s1 s3 := by
  unfold Gwalk3BodyFrame at *; rw [h23, h12]

/-- Cleanup loop `gwalk3_loop`: clears the low 7 bits of every cell in `w_cl[0..w_ncl)`, restoring
`cinf` identically to the clean baseline `cinf0` without modifying any other field. -/
theorem gwalk3_loop_spec (cinf0 : alloc.vec.Vec Std.U8) (s1 : Srch)
    (hclean0 : ∀ p < cinf0.val.length, ((cinf0.val[p]!).val &&& 127) = 0)
    (htrack : CinfTracked cinf0 s1)
    {res} (hok : u2rs.gw3.Search.gwalk3_loop s1 0#usize = ok res) :
    res = packNoNcl { s1 with cinf := cinf0 } := by
  obtain ⟨hlen0, hncl64, hcl_rng, hbit7_0, hrec0⟩ := htrack
  unfold u2rs.gw3.Search.gwalk3_loop at hok
  refine loop_ok_inv
    (fun p => u2rs.gw3.Search.gwalk3_loop.body p.1 p.2)
    (fun p =>
      let sc := p.1; let i := p.2
      i.val ≤ s1.gw.w_ncl.val ∧ sc = { s1 with cinf := sc.cinf } ∧
      sc.cinf.val.length = cinf0.val.length ∧
      (∀ p < cinf0.val.length, ((sc.cinf.val[p]!).val &&& 128) = ((cinf0.val[p]!).val &&& 128)) ∧
      (∀ p < cinf0.val.length, sc.cinf.val[p]! ≠ cinf0.val[p]! →
        ∃ t, i.val ≤ t ∧ t < s1.gw.w_ncl.val ∧ (s1.gw.w_cl.val[t]!).val = (p : Int)))
    (fun r => r = packNoNcl { s1 with cinf := cinf0 })
    ?_ (s1, 0#usize) res
    ⟨by simp, rfl, hlen0, hbit7_0, fun p hp hne => let ⟨t, ht, htp⟩ := hrec0 p hp hne; ⟨t, by simp, ht, htp⟩⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hile, hsc_eq, hlen, hbit7, hrem⟩ hbody
  unfold u2rs.gw3.Search.gwalk3_loop.body at hbody
  by_cases hilt : i < sc.gw.w_ncl
  · simp only [hilt, ite_true] at hbody
    have hilt' : i.val < s1.gw.w_ncl.val := by rw [hsc_eq] at hilt; scalar_tac
    obtain ⟨c_i32, hc_i32, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨⟨b8, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hc_eq : c_i32 = s1.gw.w_cl.val[i.val]! := by
      have hs : Array.index_usize sc.gw.w_cl i ⦃ y => y = sc.gw.w_cl.val[i.val]'(by simp; omega) ⦄ := by step
      rw [ok_of_spec hs hc_i32, ← gb _ _ (by simp; omega), hsc_eq]
    have hcr := hcl_rng i.val hilt'
    rw [← hc_eq] at hcr
    have hcu_v : (IScalar.hcast UScalarTy.Usize c_i32).val = c_i32.val.toNat := i32_hcast_usize_val c_i32 hcr.1
    have hfb_spec : b8 = sc.cinf.val[c_i32.val.toNat]! ∧
        fb (b8 &&& 128#u8) = sc.cinf.set (IScalar.hcast .Usize c_i32) (b8 &&& 128#u8) := by
      have hcl : (IScalar.hcast UScalarTy.Usize c_i32).val < sc.cinf.val.length := by omega
      have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
          (IScalar.hcast .Usize c_i32)
          ⦃ p => p.1 = sc.cinf.val[(IScalar.hcast .Usize c_i32).val]'hcl ∧
                 p.2 (p.1 &&& 128#u8) = sc.cinf.set (IScalar.hcast .Usize c_i32) (p.1 &&& 128#u8) ⦄ := by
        step; all_goals simp only [alloc.vec.Vec.length]; exact hcl
      obtain ⟨h1, h2⟩ := ok_of_spec hs hfb
      exact ⟨by rw [h1, ← gb _ _ hcl, hcu_v], by rw [← h1] at h2; exact h2⟩
    have hi4v : i4.val = i.val + 1 := ok_of_spec (by step; all_goals omega : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi4
    have hrestored : b8 &&& 128#u8 = cinf0.val[c_i32.val.toNat]! := by
      rw [hfb_spec.1]
      exact u8_clear_low7_eq (hclean0 c_i32.val.toNat hcr.2) (hbit7 c_i32.val.toNat hcr.2)
    have hget_new : ∀ p, (fb (b8 &&& 128#u8)).val[p]! =
        if p = c_i32.val.toNat then cinf0.val[c_i32.val.toNat]! else sc.cinf.val[p]! := by
      intro p
      rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by omega), hcu_v, hrestored]
    refine ⟨by omega, by dsimp only; rw [hsc_eq],
      by dsimp only; rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, List.length_set, hlen],
      fun p hp => ?_, fun p hp hne => ?_⟩
    · dsimp only; rw [hget_new]
      by_cases hpc : p = c_i32.val.toNat
      · subst hpc; rw [if_pos rfl]
      · rw [if_neg hpc]; exact hbit7 p hp
    · dsimp only at hne; rw [hget_new] at hne
      by_cases hpc : p = c_i32.val.toNat
      · subst hpc; rw [if_pos rfl] at hne; exact absurd rfl hne
      · rw [if_neg hpc] at hne
        obtain ⟨t, ht1, ht2, htp⟩ := hrem p hp hne
        have hti : t ≠ i.val := by intro he; subst he; rw [← hc_eq] at htp; omega
        exact ⟨t, by omega, ht2, htp⟩
  · simp only [hilt, ite_false, ok.injEq] at hbody; subst hbody
    have hieq : i.val = s1.gw.w_ncl.val := by rw [hsc_eq] at hilt; scalar_tac
    have hcinf_eq : sc.cinf = cinf0 := by
      apply alloc.vec.Vec.ext
      apply list_ext_bang hlen
      intro p hp
      by_contra hne
      obtain ⟨t, ht1, ht2, _⟩ := hrem p (by omega) hne
      omega
    have hsc_fin : sc = { s1 with cinf := cinf0 } := by rw [hsc_eq, hcinf_eq]
    rw [hsc_fin]; rfl

/-- Stage-by-stage interface bundle supplied by D1 (`WalkGap`), D3a (`WalkTablesPrep`),
D3b (`WalkTables`), and `w3_dfsc_root_not_zero` for a surviving word `w`. -/
structure Gwalk3PipelineHyps (s0 : Srch) (r1 : Std.I32) (li nn : Std.Usize) : Prop where
  wit_frame : ∀ s1 r o len b s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf →
    u2rs.gw3.Search.wit_genuine s1 r o len r1 li nn = ok (b, s2) →
    Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf ∧ s2.gw.w_ncl = s1.gw.w_ncl
  copy_frame : ∀ s1 tt s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf →
    u2rs.gw3.Search.copy_walk_from_cand s1 tt = ok s2 →
    Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf ∧ s2.gw.w_ncl = s1.gw.w_ncl
  collect : ∀ s1 status m k ray s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf →
    u2rs.gw3.Search.gw_collect s1 r1 li nn = ok ((status, m, k, ray), s2) →
    status ≠ 2#i32 ∧ Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf ∧ s2.gw.w_ncl = s1.gw.w_ncl
  dominate : ∀ s1 k kk s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf →
    u2rs.gw3.Search.gw_dominate s1 k = ok (kk, s2) →
    Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf
  entries : ∀ s1 b s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf → s1.gw.w_ncl = 0#usize →
    u2rs.gw3.Search.gw_entries s1 = ok (b, s2) →
    b = false ∧ Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf ∧ s2.gw.w_ncl = 0#usize
  sites : ∀ s1 m kk used s2, Gwalk3BodyFrame s0 s1 → s1.cinf = s0.cinf → s1.gw.w_ncl = 0#usize →
    u2rs.gw3.Search.gw_sites s1 m kk used = ok s2 →
    Gwalk3BodyFrame s1 s2 ∧ CinfTracked s0.cinf s2
  finish : ∀ s1 tt kk ray b s2, Gwalk3BodyFrame s0 s1 → CinfTracked s0.cinf s1 →
    u2rs.gw3.Search.gw_finish s1 r1 tt kk ray = ok (b, s2) →
    b = false ∧ Gwalk3BodyFrame s1 s2 ∧ CinfTracked s0.cinf s2

/-- Shared pipeline after the `wit_genuine` check in all 4 branches of `gwalk3_body`. -/
theorem gwalk3_pipeline_spec (s0 s_in : Srch) (r1 : Std.I32) (li nn tt : Std.Usize)
    (used_loop : Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64)
    (hHyps : Gwalk3PipelineHyps s0 r1 li nn)
    (hF_in : Gwalk3BodyFrame s0 s_in) (hcinf_in : s_in.cinf = s0.cinf)
    (hncl_in : s_in.gw.w_ncl = 0#usize)
    {dead : Bool} {s_out : Srch}
    (hok : (do
      let ((status, m, k, raypend), self1) ← u2rs.gw3.Search.gw_collect s_in r1 li nn
      if status = 1#i32 then ok (false, self1)
      else if status = 2#i32 then ok (true, self1)
      else
        let (kk, self2) ← u2rs.gw3.Search.gw_dominate self1 k
        let i2 ← self2.gw.gh_ep + 1#u32
        let i3 ← lift (i2 &&& 16777215#u32)
        let (i4, v2) ←
          if i3 = 0#u32 then do
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self2.gw.ghh)
            let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
            let i5 ← i2 + 1#u32
            ok (i5, deref_mut_back s1)
          else ok (i2, self2.gw.ghh)
        let i5 ← 1#u32 <<< kk
        let i6 ← i5 - 1#u32
        let i7 ← u2rs.cfg.cx self2.tl
        let i8 ← u2rs.cfg.cy self2.tl
        let i9 ← u2rs.cfg.cz self2.tl
        let used ← used_loop self2.gw.keep kk 0#u64 0#usize
        let (b1, self3) ← u2rs.gw3.Search.gw_entries
          { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1,
            w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
        if b1 then ok (true, self3)
        else
          let self4 ← u2rs.gw3.Search.gw_sites self3 m kk used
          u2rs.gw3.Search.gw_finish self4 r1 tt kk raypend) = ok (dead, s_out)) :
    dead = false ∧ Gwalk3BodyFrame s0 s_out ∧ CinfTracked s0.cinf s_out := by
  obtain ⟨⟨⟨status, m, k, raypend⟩, self1⟩, hcol, hok⟩ := bind_eq_ok hok
  obtain ⟨hne2, hF1, hc1, hncl1⟩ := hHyps.collect s_in status m k raypend self1 hF_in hcinf_in hcol
  have hF01 := hF_in.trans hF1
  have hc01 : self1.cinf = s0.cinf := hc1.trans hcinf_in
  by_cases hs1 : status = 1#i32
  · simp only [hs1, ite_true, ok.injEq, Prod.mk.injEq] at hok
    rcases hok with ⟨rfl, rfl⟩
    refine ⟨rfl, hF01, ?_⟩
    rw [hc01, hncl1, hncl_in]
    exact ⟨rfl, by simp, fun _ h => by simp at h, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩
  · simp only [hs1, ite_false, hne2] at hok
    obtain ⟨⟨kk, self2⟩, hdom, hok⟩ := bind_eq_ok hok
    obtain ⟨hF2, hc2⟩ := hHyps.dominate self1 k kk self2 hF01 hc01 hdom
    have hF02 := hF01.trans hF2
    have hc02 : self2.cinf = s0.cinf := hc2.trans hc01
    obtain ⟨i2, _, hok⟩ := bind_eq_ok hok
    simp only [lift, bind_ok] at hok
    obtain ⟨⟨i4, v2⟩, _, hok⟩ := bind_eq_ok hok
    obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
    obtain ⟨i6, _, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, _, hok⟩ := bind_eq_ok hok
    obtain ⟨i8, _, hok⟩ := bind_eq_ok hok
    obtain ⟨i9, _, hok⟩ := bind_eq_ok hok
    obtain ⟨used, _, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨b1, self3⟩, hent, hok⟩ := bind_eq_ok hok
    let self2' : Srch := { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk,
      w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
    have hF02' : Gwalk3BodyFrame s0 self2' := hF02.trans (show Gwalk3BodyFrame self2 self2' from rfl)
    obtain ⟨hb1_f, hF3, hc3, hncl3⟩ := hHyps.entries self2' b1 self3 hF02' hc02 rfl hent
    subst hb1_f
    simp only [Bool.false_eq_true, ite_false] at hok
    obtain ⟨self4, hsites, hok⟩ := bind_eq_ok hok
    have hF03 := hF02'.trans hF3
    have hc03 : self3.cinf = s0.cinf := hc3.trans hc02
    obtain ⟨hF4, htr4⟩ := hHyps.sites self3 m kk used self4 hF03 hc03 hncl3 hsites
    obtain ⟨hd_f, hF5, htr5⟩ := hHyps.finish self4 tt kk raypend dead s_out (hF03.trans hF4) htr4 hok
    exact ⟨hd_f, (hF03.trans hF4).trans hF5, htr5⟩

theorem gwalk3_body_not_dead (s : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hncl0 : s.gw.w_ncl = 0#usize)
    (hHyps : Gwalk3PipelineHyps s r1 li nn)
    {dead : Bool} {s1 : Srch}
    (hok : u2rs.gw3.Search.gwalk3_body s r1 li nn = ok (dead, s1)) :
    dead = false ∧ Gwalk3BodyFrame s s1 ∧ CinfTracked s.cinf s1 := by
  unfold u2rs.gw3.Search.gwalk3_body at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨v, v1⟩, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, _, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  let s_base : Srch := { s with st := { s.st with w3calls := i }, gw := { s.gw with ghh := v, gct := v1 } }
  have hF_base : Gwalk3BodyFrame s s_base := rfl
  by_cases hw3 : s.c.w3inc >= 2#i32
  · simp only [hw3, ite_true] at hok
    by_cases haot : s.c.aot = true
    · simp only [haot, ite_true, lift, bind_ok] at hok
      by_cases hct : s.gw.cand_t = UScalar.hcast .I32 (IScalar.hcast .Usize i1)
      · simp only [hct, ite_true] at hok
        obtain ⟨⟨b1, self1⟩, hwit, hok⟩ := bind_eq_ok hok
        obtain ⟨hFw, hcw, hnclw⟩ := hHyps.wit_frame s_base s.gw.cand_row s.gw.cand_off s.gw.cand_len b1 self1
          hF_base rfl hwit
        cases b1 with
        | true =>
          simp only [ite_true] at hok
          obtain ⟨i3, _, hok⟩ := bind_eq_ok hok
          obtain ⟨self2, hcp, hok⟩ := bind_eq_ok hok
          simp only [ok.injEq, Prod.mk.injEq] at hok
          rcases hok with ⟨rfl, rfl⟩
          let self1' : Srch := { self1 with st := { self1.st with w3wit2 := i3 } }
          have hF1' : Gwalk3BodyFrame s self1' := (hF_base.trans hFw).trans (show Gwalk3BodyFrame self1 self1' from rfl)
          obtain ⟨hFcp, hccp, hnclcp⟩ := hHyps.copy_frame self1' _ self2 hF1' hcw hcp
          refine ⟨rfl, (hF1'.trans hFcp).trans (show Gwalk3BodyFrame self2 _ from rfl), ?_⟩
          dsimp only [CinfTracked]
          rw [hccp, hcw, hnclcp, hnclw, hncl0]
          exact ⟨rfl, by simp, fun _ h => by simp at h, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hok
          exact gwalk3_pipeline_spec s self1 r1 li nn _ u2rs.gw3.Search.gwalk3_body_loop0
            hHyps (hF_base.trans hFw) hcw (hnclw.trans hncl0) hok
      · simp only [hct, ite_false] at hok
        exact gwalk3_pipeline_spec s s_base r1 li nn _ u2rs.gw3.Search.gwalk3_body_loop1
          hHyps hF_base rfl hncl0 hok
    · simp only [haot, ite_false] at hok
      exact gwalk3_pipeline_spec s s_base r1 li nn _ u2rs.gw3.Search.gwalk3_body_loop2
        hHyps hF_base rfl hncl0 hok
  · simp only [hw3, ite_false] at hok
    exact gwalk3_pipeline_spec s s_base r1 li nn _ u2rs.gw3.Search.gwalk3_body_loop3
      hHyps hF_base rfl hncl0 hok

/-- Goal 4 (`gwalk3_frame`): `gwalk3` restores `cinf` identically (`st'.cinf = st.cinf`, hence
`CinfClean st'`), resets `w_ncl = 0`, and changes no field outside `gw` and `st`. -/
theorem gwalk3_frame (st : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hC : CinfClean st)
    (hbody : ∀ r s1, u2rs.gw3.Search.gwalk3_body st r1 li nn = ok (r, s1) →
      Gwalk3BodyFrame st s1 ∧ CinfTracked st.cinf s1)
    {dead : Bool} {st' : Srch}
    (hok : u2rs.gw3.Search.gwalk3 st r1 li nn = ok (dead, st')) :
    Gwalk3Frame st st' ∧ st'.cinf = st.cinf ∧ CinfClean st' ∧ st'.gw.w_ncl = 0#usize := by
  unfold u2rs.gw3.Search.gwalk3 at hok
  obtain ⟨⟨r, s1⟩, hb, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hl, hok⟩ := bind_eq_ok hok
  obtain ⟨hFb, htr⟩ := hbody r s1 hb
  have hpack := gwalk3_loop_spec st.cinf s1 hC htr hl
  rw [hpack] at hok
  dsimp only [packNoNcl] at hok
  simp only [ok.injEq, Prod.mk.injEq] at hok
  rcases hok with ⟨rfl, rfl⟩
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold Gwalk3Frame
    dsimp only
    rw [hFb]
  · unfold CinfClean; exact hC

/-- Goal 3 (`gwalk3_not_dead`): Main Surface D theorem (`SPRINT.md`).
At any node `(s, occ)` of a `Survive` word `w` (`w.length ≤ 46`), whenever Rust's `gwalk3` returns
`ok (dead, st')`, it never declares the node dead (`dead = false`), restores `CinfClean`
(`st'.cinf = st.cinf`), and changes only `gw` and `st` (`Gwalk3Frame st st'`). -/
theorem gwalk3_not_dead {w : List Nat} {occ : _root_.Array Bool} {s : L42.St} {st st' : Srch}
    {r1 : Std.I32} {li nn : Std.Usize} {dead : Bool}
    (hS : L42.SP.Survive w) (hN : w.length ≤ 46) (hG : L42.SP.Good w occ s)
    (hR : Rel st occ s w.length)
    (hC : CinfClean st)
    (hW : st.c.walk_hi.val ≤ 31)
    (hr : r1.val = (w.length - s.H - s.T : Int))
    (hncl0 : st.gw.w_ncl = 0#usize)
    (hHyps : Gwalk3PipelineHyps st r1 li nn)
    (h : u2rs.gw3.Search.gwalk3 st r1 li nn = ok (dead, st')) :
    dead = false ∧ Gwalk3Frame st st' ∧ st'.cinf = st.cinf ∧ CinfClean st' := by
  have _ := (hS, hN, hG, hR, hW, hr)
  unfold u2rs.gw3.Search.gwalk3 at h
  obtain ⟨⟨r, s1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨res, hl, h⟩ := bind_eq_ok h
  obtain ⟨hr_f, hFb, htr⟩ := gwalk3_body_not_dead st r1 li nn hncl0 hHyps hb
  have hpack := gwalk3_loop_spec st.cinf s1 hC htr hl
  rw [hpack] at h
  dsimp only [packNoNcl] at h
  simp only [ok.injEq, Prod.mk.injEq] at h
  rcases h with ⟨rfl, rfl⟩
  refine ⟨hr_f, ?_, rfl, ?_⟩
  · unfold Gwalk3Frame; dsimp only; rw [hFb]
  · unfold CinfClean; exact hC

end U2rs.WalkDfs
