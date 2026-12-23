import U2rs.Proofs.WalkDfs.Sound
import U2rs.Proofs.WalkTables.Heuristic

/-! # Building `EnvMatch`: the cache `ghh` and the lazy rows

`EnvMatch.hhc` speaks of every state that the search can reach. Here it is derived, by induction on `WalkDfs.Reach`,
from three facts about the start state: a table invariant `T` holds, the cache `ghh` has no entry of the current
epoch, and `w_h` on any state with the same tables returns a value in `[0, env.H]`. `T` is a parameter: when
`kk ≥ 2` it is `BvTableOk` (`Stable.bv`); when `kk < 2`, `gw_finish` does not build those tables and `w_h` is the
scalar heuristic, so `T` is `fun _ => True` (`Stable.triv`). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkDfs U2rs.WalkTables

/-- `s'` differs from `s` only in the fields that the walk search writes -/
def Scratch (s s' : Srch) : Prop :=
  s' = { s with gw := { s.gw with
    ghh := s'.gw.ghh, gct := s'.gw.gct, w_states := s'.gw.w_states, w_hins := s'.gw.w_hins,
    w_cins := s'.gw.w_cins, w_br := s'.gw.w_br, w_brok := s'.gw.w_brok, wpc := s'.gw.wpc, w_fl := s'.gw.w_fl,
    w_dead1 := s'.gw.w_dead1 } }

/-- a table invariant that the writes of the search outside `w_h` keep -/
structure Stable (T : Srch → Prop) : Prop where
  other : ∀ s s', OtherEq s s' → T s → T s'
  cache : ∀ (x : Srch) g n, T x → T { x with gw := { x.gw with ghh := g, w_hins := n } }

/-- what is needed of `w_h` on the states of one call of the search -/
def WhOk (T : Srch → Prop) (env : DfsEnv) (s : Srch) : Prop :=
  ∀ s1 r m2 h s2, Scratch s s1 → T s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.w_h s1 r m2 = ok (h, s2) →
    s2 = { s1 with gw := { s1.gw with w_br := s2.gw.w_br, w_brok := s2.gw.w_brok } } ∧ T s2 ∧
      0 ≤ h.val ∧ h.val ≤ env.H r.val.toNat m2.val ∧ (r.val ≠ (env.tl : Int) → 1 ≤ h.val)

/-- the lower bound that the cache keeps: `w_h` is positive away from the end -/
def hcLo (env : DfsEnv) (q : Nat) : Int := if q = env.tl then 0 else 1

structure CacheInv (T : Srch → Prop) (env : DfsEnv) (s s1 : Srch) : Prop where
  scratch : Scratch s s1
  tables : T s1
  cache : HcCacheOk s1 (hcLo env) (fun q m => env.H q m)

theorem Stable.triv : Stable (fun _ => True) := ⟨fun _ _ _ h => h, fun _ _ _ h => h⟩

theorem Stable.bv : Stable BvTableOk := by
  refine ⟨fun s s' h hb => ?_, fun x g n hb => ?_⟩
  · unfold OtherEq at h
    rw [h]
    exact ⟨hb.hm, hb.hk, hb.hfull, hb.hnv_le, hb.hnv_cov, hb.hcell_rng, hb.hcoords, hb.hwf_bit, hb.hwf_free,
      hb.hbv_len, hb.hbr_len, hb.hd_le, hb.hb0_le, hb.hbv_nonneg, hb.hbv_rec, hb.hbrok⟩
  · exact ⟨hb.hm, hb.hk, hb.hfull, hb.hnv_le, hb.hnv_cov, hb.hcell_rng, hb.hcoords, hb.hwf_bit, hb.hwf_free,
      hb.hbv_len, hb.hbr_len, hb.hd_le, hb.hb0_le, hb.hbv_nonneg, hb.hbv_rec, hb.hbrok⟩

/-- one `w_hc` call under the cache invariant -/
theorem hc_inv {T : Srch → Prop} (hT : Stable T) {env : DfsEnv} {s s1 s2 : Srch} (hW : WhOk T env s)
    (hI : CacheInv T env s s1) {r h : Std.I32}
    {m2 : Std.U32} (h0 : 0 ≤ r.val) (h1 : r.val < 131072) (hm : m2.val < 1024)
    (hok : u2rs.gw3.Search.w_hc s1 r m2 = ok (h, s2)) :
    CacheInv T env s s2 ∧ 0 ≤ h.val ∧ h.val ≤ env.H r.val.toNat m2.val ∧
      (r.val ≠ (env.tl : Int) → 1 ≤ h.val) := by
  have hLo : ∀ q, hcLo env q ≤ 1 := fun q => by unfold hcLo; split <;> omega
  have hw : ∀ h s', u2rs.gw3.Search.w_h s1 r m2 = ok (h, s') →
      s' = { s1 with gw := { s1.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
      0 ≤ h.val ∧ hcLo env r.val.toNat ≤ h.val ∧ h.val ≤ env.H r.val.toNat m2.val ∧ T s' := by
    intro h' s' e
    obtain ⟨a, b, c, d, f⟩ := hW s1 r m2 h' s' hI.scratch hI.tables h0 h1 hm e
    refine ⟨a, c, ?_, d, b⟩
    unfold hcLo; split
    · exact c
    · exact f (by omega)
  obtain ⟨hfr, hc, hnn, hlo, hle, hbv⟩ :=
    w_hc_le s1 r m2 _ _ hLo ⟨h0, h1⟩ hm hI.cache T hI.tables hT.cache hw hok
  refine ⟨⟨?_, hbv, hc⟩, hnn, hle, fun hne => ?_⟩
  swap
  · unfold hcLo at hlo; rw [if_neg (by omega)] at hlo; exact hlo
  have a := hI.scratch
  unfold Scratch at a ⊢
  rw [hfr, a]

theorem reach_inv {T : Srch → Prop} (hT : Stable T) {env : DfsEnv} {s : Srch} (hW : WhOk T env s) {a b : Srch}
    (h : Reach a b) : CacheInv T env s a → CacheInv T env s b := by
  induction h with
  | refl => exact id
  | other e =>
    intro hI
    refine ⟨?_, hT.other _ _ e hI.tables, ?_⟩
    · have a := hI.scratch
      unfold Scratch at a ⊢
      unfold OtherEq at e
      rw [e, a]
    · unfold OtherEq at e
      rw [e]
      exact hI.cache
  | hc h0 h1 hm hok => exact fun hI => (hc_inv hT hW hI h0 h1 hm hok).1
  | trans _ _ ih1 ih2 => exact fun hI => ih2 (ih1 hI)

/-- a cache with no entry of the current epoch satisfies the invariant for any bound -/
theorem cache_fresh {s : Srch} {L : Nat → Int} {B : Nat → Nat → Int}
    (h : ∀ idx < s.gw.ghh.val.length, (s.gw.ghh.val[idx]!).val / 2 ^ 40 ≠ s.gw.gh_ep.val &&& 16777215) :
    HcCacheOk s L B := fun idx hidx he => absurd he (h idx hidx)

/-- **`EnvMatch` from the tables.** `hwc` is needed at the start state only, because `wc_pass` reads no field that the
search writes. -/
theorem envMatch_of_tables {env : DfsEnv} {s : Srch}
    (hhd : s.hd.val = (env.hd : Int)) (htl : s.tl.val = (env.tl : Int))
    (hfull : s.gw.w_full.val = env.w_full) (hwr : s.gw.w_r.val = (env.w_r : Int))
    (ht0 : s.gw.w3_t0.val = env.w3_t0) (ht1 : s.gw.w3_t1.val = env.w3_t1)
    (ht0_rng : env.w3_t0 < 6) (ht1_rng : env.w3_t1 < 6)
    (hcinf_len : s.cinf.val.length = 131072) (hcinf_eq : ∀ p < 131072, (s.cinf.val[p]!).val = env.cinf p)
    (hcobl_len : s.cobl.val.length = 131072) (hcobl_eq : ∀ p < 131072, (s.cobl.val[p]!).val = env.cov p)
    {T : Srch → Prop} (hT : Stable T) (hts : T s)
    (hfresh : ∀ idx < s.gw.ghh.val.length, (s.gw.ghh.val[idx]!).val / 2 ^ 40 ≠ s.gw.gh_ep.val &&& 16777215)
    (hW : WhOk T env s)
    (hwc : ∀ (r : Std.I32) (m2 a2 : Std.U32) (d1 : Std.I32) b, 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
      u2rs.gw3.Search.wc_pass s r m2 a2 d1 = ok b →
      env.wcPass r.val.toNat m2.val (a2.val % 32) ((a2.val / 32) % 32) ((a2.val / 1024) % 32) → b = true) :
    EnvMatch env s := by
  have hI : CacheInv T env s s := ⟨rfl, hts, cache_fresh hfresh⟩
  refine ⟨hhd, htl, hfull, hwr, ht0, ht1, ht0_rng, ht1_rng, hcinf_len, hcinf_eq, hcobl_len, hcobl_eq, ?_, ?_⟩
  · intro s1 r m2 h s2 hF h0 h1 hm hok
    have hI1 := reach_inv hT hW hF.2 hI
    obtain ⟨hI2, hnn, hle, hpos⟩ := hc_inv hT hW hI1 h0 h1 hm hok
    refine ⟨⟨?_, Reach.hc h0 h1 hm hok⟩, hnn, hpos, fun d hd => by omega⟩
    have a := hI1.scratch
    have b := hI2.scratch
    unfold Scratch at a b
    rw [b, a]
  · intro s1 r m2 a2 d1 b hF h0 h1 hm hok
    refine hwc r m2 a2 d1 b h0 h1 hm ?_
    have a := (reach_inv hT hW hF.2 hI).scratch
    unfold Scratch at a
    rw [a] at hok
    exact hok

end U2rs.WalkFinish
