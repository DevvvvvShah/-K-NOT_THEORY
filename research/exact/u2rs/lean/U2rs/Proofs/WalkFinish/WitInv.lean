import U2rs.Proofs.WalkFinish.Env
import U2rs.Proofs.WalkFinish.WhNonneg
import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTables.BvHelpers

/-! # What the search starts from: `w_h` keeps the tables, `wit_pass` keeps the cache invariant

`wit_pass` runs before `w3_dfsc` and fills `ghh`, so the cache is not empty when the search starts: it satisfies
`CacheInv`, and `EnvMatch` is built from that (`envMatch_of_inv`). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkDfs U2rs.WalkTables

/-- the lazy rows that `w_h` fills keep the Held-Karp tables good -/
theorem w_h_bv (s : Srch) (q : Std.I32) (mask : Std.U32) (hBv : BvTableOk s) {h : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) : BvTableOk s' := by
  unfold u2rs.gw3.Search.w_h at hok
  split at hok
  swap
  · have e : s' = s := by
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      split at hok
      · replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok; exact hok.2.symm
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok; exact hok.2.symm
    rw [e]; exact hBv
  unfold u2rs.gw3.Search.w_hv at hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok; rw [← hok.2]; exact hBv
  simp only [lift, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨self1, h1, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  have b1 : BvTableOk self1 := by
    split at h1
    · rw [← Aeneas.Std.Result.ok_injective h1]; exact hBv
    · refine (w_brow_spec s _ hBv ?_ h1).2.2
      rw [u32_cast_usize_val]
      show (s.gw.w_full &&& ~~~ mask).val ≤ s.gw.w_full.val
      rw [UScalar.val_and]
      exact Nat.and_le_left
  have e : s' = self1 := by
    obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
    obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
    obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
    skip
    split at hok <;>
    · replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok; exact hok.2.symm
  rw [e]; exact b1

/-- what remains of `WhOk`: `w_h` keeps `T` and is at most `env.H`. The frame and `0 ≤ h` hold for every state. -/
def WhBound (T : Srch → Prop) (env : DfsEnv) (s : Srch) : Prop :=
  ∀ s1 r m2 h s2, Scratch s s1 → T s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.w_h s1 r m2 = ok (h, s2) → T s2 ∧ h.val ≤ env.H r.val.toNat m2.val ∧
      (r.val ≠ (env.tl : Int) → 1 ≤ h.val)

theorem whOk_of_bound {T : Srch → Prop} {env : DfsEnv} {s : Srch} (h : WhBound T env s) : WhOk T env s := by
  intro s1 r m2 v s2 hs ht h0 h1 hm hok
  obtain ⟨a, b⟩ := w_h_frame_nonneg _ _ _ hok
  obtain ⟨c, d, e⟩ := h s1 r m2 v s2 hs ht h0 h1 hm hok
  exact ⟨a, c, b, d, e⟩

/-- the fields of `EnvMatch` that do not speak of the cache -/
structure EnvBase (env : DfsEnv) (s : Srch) : Prop where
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
  hcobl_len : s.cobl.val.length = 131072
  hcobl_eq : ∀ p < 131072, (s.cobl.val[p]!).val = env.cov p
  hwc : ∀ (r : Std.I32) (m2 a2 : Std.U32) (d1 : Std.I32) b, 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.wc_pass s r m2 a2 d1 = ok b →
    env.wcPass r.val.toNat m2.val (a2.val % 32) ((a2.val / 32) % 32) ((a2.val / 1024) % 32) → b = true

/-- **`EnvMatch` at any state that satisfies the cache invariant** of a start state `s0` -/
theorem envMatch_of_inv {T : Srch → Prop} (hT : Stable T) {env : DfsEnv} {s0 s : Srch} (B : EnvBase env s0)
    (hW : WhOk T env s0) (hI : CacheInv T env s0 s) : EnvMatch env s := by
  have e := hI.scratch
  unfold Scratch at e
  refine ⟨by rw [e]; exact B.hhd, by rw [e]; exact B.htl, by rw [e]; exact B.hfull,
    by rw [e]; exact B.hwr, by rw [e]; exact B.ht0, by rw [e]; exact B.ht1, B.ht0_rng, B.ht1_rng,
    by rw [e]; exact B.hcinf_len, by rw [e]; exact B.hcinf_eq, by rw [e]; exact B.hcobl_len,
    by rw [e]; exact B.hcobl_eq, ?_, ?_⟩
  · intro s1 r m2 h s2 hF h0 h1 hm hok
    have hI1 := reach_inv hT hW hF.2 hI
    obtain ⟨hI2, hnn, hle, hpos⟩ := hc_inv hT hW hI1 h0 h1 hm hok
    refine ⟨⟨?_, Reach.hc h0 h1 hm hok⟩, hnn, hpos, fun d hd => by omega⟩
    have a := hI1.scratch
    have b := hI2.scratch
    unfold Scratch at a b
    rw [b, a]
  · intro s1 r m2 a2 d1 b hF h0 h1 hm hok
    refine B.hwc r m2 a2 d1 b h0 h1 hm ?_
    have a := (reach_inv hT hW hF.2 hI).scratch
    unfold Scratch at a
    rw [a] at hok
    exact hok

/-- **`wit_pass` keeps the cache invariant.** Its `w_hc` calls are in range: the cell passed the `cinf` index, and the
obligation mask stays below 1024. -/
theorem wit_pass_inv {T : Srch → Prop} (hT : Stable T) {env : DfsEnv} {s0 s s' : Srch} (B : EnvBase env s0)
    (hW : WhOk T env s0) (hI : CacheInv T env s0 s) {len l1 l2 : Std.I32} {b : Bool}
    (hok : u2rs.gw3.Search.wit_pass s len l1 l2 = ok (b, s')) : CacheInv T env s0 s' := by
  unfold u2rs.gw3.Search.wit_pass at hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok; rw [← hok.2]; exact hI
  try simp only [lift, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok; rw [← hok.2]; exact hI
  try simp only [lift, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok; rw [← hok.2]; exact hI
  obtain ⟨⟨self1, res⟩, hl, hok⟩ := U2rs.WalkTables.bind_eq_ok hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [Prod.mk.injEq] at hok
  rw [← hok.2]
  unfold u2rs.gw3.Search.wit_pass_loop at hl
  refine U2rs.WalkTables.loop_ok_inv (fun p => u2rs.gw3.Search.wit_pass_loop.body len _ _ p.1 p.2)
    (fun p => CacheInv T env s0 p.1 ∧ p.2.mask.val < 1024)
    (fun r => CacheInv T env s0 r.1) ?_ (s, _) _ ⟨hI, by show (0#u32).val < 1024; decide⟩ hl
  rintro ⟨x, st⟩ cf ⟨hx, hm⟩ hb
  dsimp only at hx hm hb
  unfold u2rs.gw3.Search.wit_pass_loop.body at hb
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hx
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hx
  obtain ⟨⟨st1, x1⟩, hs, hb⟩ := U2rs.WalkTables.bind_eq_ok hb
  have := Aeneas.Std.Result.ok_injective hb; subst this
  show CacheInv T env s0 x1 ∧ st1.mask.val < 1024
  have keep : ∀ (a : u2rs.gw3.WpState) (y : Srch), ok (a, y) = ok (st1, x1) → a.mask.val < 1024 →
      CacheInv T env s0 y → CacheInv T env s0 x1 ∧ st1.mask.val < 1024 := by
    intro a y h ha hy
    replace h := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h
    exact ⟨h.2 ▸ hy, h.1 ▸ ha⟩
  unfold u2rs.gw3.Search.wp_step at hs
  simp only [lift, bind_ok] at hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨k, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  split at hs
  · exact keep _ _ hs hm hx
  split at hs
  · exact keep _ _ hs hm hx
  split at hs
  · exact keep _ _ hs hm hx
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨r, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  split at hs
  · obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
    split at hs
    · exact keep _ _ hs hm hx
    split at hs <;> exact keep _ _ hs hm hx
  split at hs
  · exact keep _ _ hs hm hx
  obtain ⟨ci, hci, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  split at hs
  · exact keep _ _ hs hm hx
  obtain ⟨cb, hcb, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨⟨h, x2⟩, hhc, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  -- the call is in range
  have ex := hx.scratch
  unfold Scratch at ex
  have hcl : x.cinf.val.length = 131072 := by rw [ex]; exact B.hcinf_len
  have hci_lt := (vec_idx _ _ hci).1
  have h0 : 0 ≤ r.val := by
    by_contra hc
    have := hcast_usize_neg r (by omega)
    omega
  have hrv := hcast_usize_val r h0
  have h1 : r.val < 131072 := by omega
  have hcbv : cb.val < 1024 := by
    have h2 := (vec_idx _ _ hcb).2
    have h3 : cb = s0.cobl.val[r.val.toNat]! := by
      rw [h2, hrv]
      have : x.cobl = s0.cobl := by rw [ex]
      rw [this]
    rw [h3, B.hcobl_eq _ (by omega)]
    exact env.hcov_lt _ (by omega)
  have hm2 : (st.mask ||| UScalar.cast .U32 cb).val < 1024 := by
    have e : (st.mask ||| UScalar.cast .U32 cb).val = st.mask.val ||| cb.val := by
      rw [UScalar.val_or]
      have hc : (UScalar.cast UScalarTy.U32 cb).val = cb.val := by
        rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
        exact Nat.mod_eq_of_lt (by omega)
      rw [hc]
    rw [e]
    exact Nat.or_lt_two_pow (n := 10) hm hcbv
  have hx2 := (hc_inv hT hW hx h0 h1 hm2 hhc).1
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  split at hs
  · exact keep _ _ hs hm hx2
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
  split at hs
  · obtain ⟨_, _, hs⟩ := U2rs.WalkTables.bind_eq_ok hs
    exact keep _ _ hs hm2 hx2
  · exact keep _ _ hs hm hx2

end U2rs.WalkFinish
