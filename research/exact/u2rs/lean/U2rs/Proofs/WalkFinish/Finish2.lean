import U2rs.Proofs.WalkFinish.Finish
import U2rs.Proofs.WalkFinish.WitInv
import U2rs.Proofs.WalkFinish.Hc
import U2rs.Proofs.WalkFinish.Lens

/-! # The walk memory is discharged: `WalkFinish` from facts about the tables alone

`finishHyps_of_tables : TableHyps → FinishHyps`. Proved here, so no longer assumed: the memo `gct` and the cache `ghh`
have no entry of the current epoch, the Held-Karp vectors have their sizes, `wit_pass` leaves the cache sound, and
`w_h` off the walk. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main U2rs.WalkDfs U2rs.WalkFinish U2rs.WalkTables

/-- **What is left to prove of the walk search**: the first bound, and at the state where the search starts a relaxed
system that matches the tables, with the gap of `w` as a walk in it. No clause speaks of a cache or a memo. -/
def TableHyps : Prop :=
  ∀ w s occ st r1 li nn m ray kk s2 s3 used s4, AtWalk w s occ st r1 li nn →
    AtEntries s r1 li nn m ray kk s2 → u2rs.gw3.Search.gw_entries s2 = ok (false, s3) → UsedOk s2 kk used →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 → LensOk s4.gw →
    ∀ self1, finishPrep s4 kk = ok self1 →
    ∀ h0 self2, u2rs.gw3.Search.w_h self1 self1.hd 0#u32 = ok (h0, self2) →
      h0.val ≤ r1.val ∧
      ∀ t0 t1 l1 l2 self3, Letters self2 t0 t1 l1 l2 →
        u2rs.gw3.Search.wc_prep { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } }
          = ok self3 →
        ∃ env P0 T, Stable T ∧ T self3 ∧ EnvBase env self3 ∧ WhBound T env self3 ∧ ValidNode env P0 ∧
          self3.hd.val = (P0.q : Int) ∧ P0.mask = 0 ∧ P0.depth = 0 ∧ l1.val = (P0.l1 : Int) ∧
          l2.val = (P0.l2 : Int) ∧ P0.packA = 0 ∧ P0.q = env.hd ∧
          (dfsClose env P0 ∨ ∃ Y1 L, dfsStepDir env P0 Y1 (Lean42.Spec.dir w st.H) ∧
            WalkAbs.Walk (dfsSys env) (Y1 :: L) ∧ Sep env Y1 (Y1 :: L))

theorem lens_atSites {s s2 s3 s4 : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray : Bool} {used : Std.U64}
    (hg : GwReach s.gw) (hA : AtEntries s r1 li nn m ray kk s2)
    (he : u2rs.gw3.Search.gw_entries s2 = ok (false, s3)) (hs : u2rs.gw3.Search.gw_sites s3 m kk used = ok s4) :
    LensOk s4.gw := by
  have hR := lens_cl
  have h0 : LensOk s.gw := gwReach_lens hg
  obtain ⟨s_in, status, k, a, b, hE, hc, -, hd, hp⟩ := hA
  have base : ∀ sb, Base s sb → LensOk sb.gw := by
    rintro sb ⟨v, v1, i, -, -, rfl⟩; exact h0
  have o0 : LensOk s_in.gw := by
    rcases hE with h | ⟨sb, hb, hw⟩
    · exact base _ h
    · exact (Ln.gw3_Search_wit_genuine_k hR sb _ _ _ _ _ _ (base sb hb) _ hw).2
  have o1 : LensOk a.gw := (Ln.gw3_Search_gw_collect_k hR _ _ _ _ o0 _ hc).2
  have o2 : LensOk b.gw := (Ln.gw3_Search_gw_dominate_k hR _ _ o1 _ hd).2
  have o3 : LensOk s2.gw := by
    unfold WalkDfs.prep at hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨⟨_, _⟩, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    obtain ⟨_, -, hp⟩ := ok_bind_inv hp
    rw [← Aeneas.Std.Result.ok_injective hp]
    exact o2
  have o4 : LensOk s3.gw := (Ln.gw3_Search_gw_entries_k hR _ o3 _ he).2
  exact Ln.gw3_Search_gw_sites_k hR _ _ _ _ o4 _ hs

theorem finishHyps_of_tables (F : TableHyps) : FinishHyps := by
  intro w s occ st r1 li nn m ray kk s2 s3 used s4 hA hAt hent hu hsites self1 hp h0 self2 hh
  obtain ⟨hh0, hF⟩ := F w s occ st r1 li nn m ray kk s2 s3 used s4 hA hAt hent hu hsites
    (lens_atSites hA.gw hAt hent hsites) self1 hp h0 self2 hh
  refine ⟨hh0, fun t0 t1 l1 l2 self3 hL hwc => ?_⟩
  obtain ⟨env, P0, T, hT, ht, hB, hW, hV, hq, hm, hd, h1, h2, ha, h0', hw⟩ := hF t0 t1 l1 l2 self3 hL hwc
  -- the memo and the cache are fresh at `self3`
  have e4 : Ep.Fresh s4 := fresh_finish hA.gw hAt hent hsites
  have c4 : Hc.Fresh s4 := fresh_hc_finish hA.gw hAt hent hsites
  have e1 : Ep.Fresh self1 := by
    unfold finishPrep at hp
    split at hp
    · exact Ep.gw3_Search_w_prep_bv_k Ep.fresh_cl
        { s4 with gw := { s4.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } } e4 _ hp
    · rw [← Aeneas.Std.Result.ok_injective hp]; exact e4
  have c1 : Hc.Fresh self1 := by
    unfold finishPrep at hp
    split at hp
    · exact Hc.gw3_Search_w_prep_bv_k Hc.fresh_cl
        { s4 with gw := { s4.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } } c4 _ hp
    · rw [← Aeneas.Std.Result.ok_injective hp]; exact c4
  have e2 : Ep.Fresh self2 := (Ep.gw3_Search_w_h_k Ep.fresh_cl _ _ _ e1 _ hh).2
  have c2 : Hc.Fresh self2 := (Hc.gw3_Search_w_h_k Hc.fresh_cl _ _ _ c1 _ hh).2
  have e3 : Ep.Fresh self3 := Ep.gw3_Search_wc_prep_k Ep.fresh_cl
    { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } } e2 _ hwc
  have c3 : Hc.Fresh self3 := Hc.gw3_Search_wc_prep_k Hc.fresh_cl
    { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } } c2 _ hwc
  have hW' := whOk_of_bound hW
  have I3 : CacheInv T env self3 self3 := ⟨rfl, ht, cache_fresh c3⟩
  refine ⟨⟨env, P0, envMatch_of_inv hT hB hW' I3, hV, e3, hq, hm, hd, h1, h2, ha, h0', hw⟩, fun s_w hwit => ?_⟩
  have Iw := wit_pass_inv hT hB hW' I3 hwit
  have ew : Ep.Fresh s_w := (Ep.gw3_Search_wit_pass_k Ep.fresh_cl _ _ _ _ e3 _ hwit).2
  have hhd : s_w.hd = self3.hd := by
    have e := Iw.scratch
    unfold Scratch at e
    rw [e]
  exact ⟨env, P0, envMatch_of_inv hT hB hW' Iw, hV, ew, by rw [hhd]; exact hq, hm, hd, h1, h2, ha, h0', hw⟩

/-- The campaign misses no surviving word of length `n` (6 to `maxN`), given `TableHyps`. -/
theorem campaign_misses_nothing_of_walk_tables (F : TableHyps) {c : u2rs.cfg.Cfg} (hc : Opts c)
    {s0 s_col : Srch} (h0 : u2rs.search.Search.new c = ok s0)
    {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run :=
  campaign_misses_nothing_of_tables (finishHyps_of_tables F) hc h0 hs1 hs2 hcol hS hNc hτ hW

end U2rs.Refine
