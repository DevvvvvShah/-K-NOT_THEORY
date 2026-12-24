import U2rs.Proofs.WalkFinish.DeadLetters
import U2rs.Proofs.Refine.Final

/-! # `gw_finish` does not answer "dead", given facts about the tables

`walkFinish_of_tables`: `WalkFinish` follows from `FinishHyps`, which speaks only of the tables and of the relaxed
system: the first bound `w_h (hd, 0) ≤ r1`, and a `DfsReady` state where `w3_dfsc` starts. All of the control flow of
`gw_finish` (the candidate witness, the search, what is written to `wi_dead` and `wi_ok`) is proved here. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main U2rs.WalkDfs U2rs.WalkFinish

/-- the first statements of `gw_finish`: counters, and the Held-Karp tables when `kk ≥ 2` -/
def finishPrep (s : Srch) (kk : Std.Usize) : Result Srch :=
  if kk >= 2#usize
  then u2rs.gw3.Search.w_prep_bv
    { s with gw := { s.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } }
  else ok { s with gw := { s.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } }

/-- the two tail letters `t0`, `t1` and the two head letters `l1`, `l2` that `gw_finish` reads -/
structure Letters (s : Srch) (t0 t1 l1 l2 : Std.I32) : Prop where
  h0 : (if s.nt >= 1#i32 then (do let i1 ← -. s.nt; u2rs.search.Search.lt s i1) else ok (-1)#i32) = ok t0
  h1 : (if s.nt >= 2#i32 then (do let i2 ← -. s.nt; let i3 ← i2 + 1#i32; u2rs.search.Search.lt s i3)
          else ok (-1)#i32) = ok t1
  h2 : (if s.nh >= 1#i32 then (do let i2 ← s.nh - 1#i32; u2rs.search.Search.lt s i2) else ok 7#i32) = ok l1
  h3 : (if s.nh >= 2#i32 then (do let i2 ← s.nh - 2#i32; u2rs.search.Search.lt s i2) else ok 7#i32) = ok l2

/-- what `w3_dfsc` needs at the root: a relaxed system that matches the state, a fresh memo epoch, and in the system
either a closing root or a walk, away from the start cell, whose first letter is the next letter of `w` -/
def DfsReady (w : List Nat) (H : Nat) (s : Srch) (l1 l2 : Std.I32) : Prop :=
  ∃ env P0, EnvMatch env s ∧ ValidNode env P0 ∧
    (∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep) ∧
    s.hd.val = (P0.q : Int) ∧ P0.mask = 0 ∧ P0.depth = 0 ∧ l1.val = (P0.l1 : Int) ∧ l2.val = (P0.l2 : Int) ∧
    P0.packA = 0 ∧ P0.q = env.hd ∧
    (dfsClose env P0 ∨ ∃ Y1 L, dfsStepDir env P0 Y1 (Lean42.Spec.dir w H) ∧
      WalkAbs.Walk (dfsSys env) (Y1 :: L) ∧ Sep env Y1 (Y1 :: L))

/-- the facts about the tables that `gw_finish` needs, at the calls that `gwalk3` makes at a node of `w` -/
def FinishHyps : Prop :=
  ∀ w s occ st r1 li nn m ray kk s2 s3 used s4, AtWalk w s occ st r1 li nn →
    AtEntries s r1 li nn m ray kk s2 → u2rs.gw3.Search.gw_entries s2 = ok (false, s3) → UsedOk s2 kk used →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 →
    ∀ self1, finishPrep s4 kk = ok self1 →
    ∀ h0 self2, u2rs.gw3.Search.w_h self1 self1.hd 0#u32 = ok (h0, self2) →
      h0.val ≤ r1.val ∧
      ∀ t0 t1 l1 l2 self3, Letters self2 t0 t1 l1 l2 →
        u2rs.gw3.Search.wc_prep { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } }
          = ok self3 →
        DfsReady w st.H self3 l1 l2 ∧
        ∀ s_w, u2rs.gw3.Search.wit_pass self3 self3.gw.cand_len l1 l2 = ok (false, s_w) → DfsReady w st.H s_w l1 l2

/-- the flag of row `T` is still clear at the state that `gw_finish` receives -/
theorem off_atSites {s s2 s3 s4 : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray : Bool} {used : Std.U64} {T : Nat}
    (h0 : Off T s) (hA : AtEntries s r1 li nn m ray kk s2)
    (he : u2rs.gw3.Search.gw_entries s2 = ok (false, s3)) (hs : u2rs.gw3.Search.gw_sites s3 m kk used = ok s4) :
    Off T s4 := by
  have hR := off_cl T
  obtain ⟨s_in, status, k, a, b, hE, hc, -, hd, hp⟩ := hA
  have base : ∀ sb, Base s sb → Off T sb := by
    rintro sb ⟨v, v1, i, -, -, rfl⟩; exact h0
  have o0 : Off T s_in := by
    rcases hE with h | ⟨sb, hb, hw⟩
    · exact base _ h
    · exact (Rows.gw3_Search_wit_genuine_k hR sb _ _ _ _ _ _ (base sb hb) _ hw).2
  have o1 : Off T a := (Rows.gw3_Search_gw_collect_k hR _ _ _ _ o0 _ hc).2
  have o2 : Off T b := (Rows.gw3_Search_gw_dominate_k hR _ _ o1 _ hd).2
  have o3 : Off T s2 := by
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
  have o4 : Off T s3 := (Rows.gw3_Search_gw_entries_k hR _ o3 _ he).2
  exact Rows.gw3_Search_gw_sites_k hR _ _ _ _ o4 _ hs

/-- the search from a `DfsReady` state: no `0`; after a `1`, the next letter of `w` is not in `w_dead1` -/
theorem dfs_of_ready {w : List Nat} {H : Nat} (hk : Lean42.Spec.dir w H < 6) {s s' : Srch} {l1 l2 v : Std.I32}
    (hR : DfsReady w H s l1 l2)
    (hok : u2rs.gw3.Search.w3_dfsc s s.hd 0#u32 0#usize l1 l2 0#u32 = ok (v, s')) :
    v ≠ 0#i32 ∧ (v = 1#i32 → s'.gw.w_dead1.val.testBit (Lean42.Spec.dir w H) = false) := by
  obtain ⟨env, P0, hE, hV, hf, hq, hm, hd, h1, h2, ha, h0, hw⟩ := hR
  obtain ⟨-, hr, hb⟩ := w3_dfsc_root_gap env cle_spec s P0 s.hd l1 l2 hE hV hf hq hm hd h1 h2 ha h0 _ hk hw hok
  exact ⟨hr, fun h => hb h⟩

/-- **`gw_finish` is correct given the table facts.** -/
theorem walkFinish_of_tables (F : FinishHyps) : WalkFinish := by
  intro w s occ st r1 li nn m ray kk s2 s3 used s4 tt b s5 hA hAt hent hu hsites htt hok
  have hk : Lean42.Spec.dir w st.H < 6 := L42.SP.dir_lt hA.surv.1.2.1 _
  have hF := F w s occ st r1 li nn m ray kk s2 s3 used s4 hA hAt hent hu hsites
  have hR := off_cl (st.H + st.T)
  have o4 : Off (st.H + st.T) s4 := off_atSites hA.wi hAt hent hsites
  have hoff : ∀ x : Srch, Off (st.H + st.T) x → x.gw.wi_ok.val[tt.val]! = true →
      (x.gw.wi_dead.val[tt.val]!).val.testBit (Lean42.Spec.dir w st.H) = false := by
    intro x hx h
    unfold Off at hx
    rw [htt, hx] at h
    exact absurd h (by decide)
  unfold u2rs.gw3.Search.gw_finish at hok
  obtain ⟨self1, hp, hok⟩ := ok_bind_inv hok
  have o1 : Off (st.H + st.T) self1 := by
    split at hp
    · exact (Rows.gw3_Search_w_prep_bv_k hR
        { s4 with gw := { s4.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } } o4 _ hp)
    · rw [← Aeneas.Std.Result.ok_injective hp]; exact o4
  have hp' : finishPrep s4 kk = ok self1 := hp
  obtain ⟨⟨h0, self2⟩, hh, hok⟩ := ok_bind_inv hok
  try dsimp only at hok
  have o2 : Off (st.H + st.T) self2 := (Rows.gw3_Search_w_h_k hR _ _ _ o1 _ hh).2
  obtain ⟨hh0, hF⟩ := hF self1 hp' h0 self2 hh
  have hngt : ¬ h0 > r1 := by
    intro h; have : r1.val < h0.val := by scalar_tac
    omega
  change (if h0 > r1 then _ else _) = _ at hok
  rw [if_neg hngt] at hok
  obtain ⟨t0, ht0, hok⟩ := ok_bind_inv hok
  obtain ⟨t1, ht1, hok⟩ := ok_bind_inv hok
  obtain ⟨l1, hl1, hok⟩ := ok_bind_inv hok
  obtain ⟨l2, hl2, hok⟩ := ok_bind_inv hok
  obtain ⟨self3, hwc, hok⟩ := ok_bind_inv hok
  have hL : Letters self2 t0 t1 l1 l2 := ⟨ht0, ht1, hl1, hl2⟩
  obtain ⟨hD3, hDw⟩ := hF t0 t1 l1 l2 self3 hL hwc
  have o3 : Off (st.H + st.T) self3 := Rows.gw3_Search_wc_prep_k hR
    { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } } o2 _ hwc
  simp only [lift, bind_ok] at hok
  -- the search and what follows it, the same in both branches
  have search : ∀ (sw : Srch), Off (st.H + st.T) sw → DfsReady w st.H sw l1 l2 →
      ∀ (v : Std.I32) (s' : Srch), u2rs.gw3.Search.w3_dfsc sw sw.hd 0#u32 0#usize l1 l2 0#u32 = ok (v, s') →
      v ≠ 0#i32 ∧ (v = 1#i32 → s'.gw.w_dead1.val.testBit (Lean42.Spec.dir w st.H) = false) ∧
        Off (st.H + st.T) s' := by
    intro sw osw hD v s' h
    obtain ⟨a, b⟩ := dfs_of_ready hk hD h
    exact ⟨a, b, (Rows.gw3_Search_w3_dfsc_k hR _ _ _ _ _ _ _ osw _ h).2⟩
  split at hok
  · obtain ⟨⟨bw, self4⟩, hwit, hok⟩ := ok_bind_inv hok
    try dsimp only at hok
    have o4' : Off (st.H + st.T) self4 := (Rows.gw3_Search_wit_pass_k hR _ _ _ _ o3 _ hwit).2
    change (if bw = true then _ else _) = _ at hok
    cases bw with
    | true =>
      simp only [ite_true] at hok
      obtain ⟨i3, -, hok⟩ := ok_bind_inv hok
      obtain ⟨self5, hcp, hok⟩ := ok_bind_inv hok
      have hw := copy_wi (w := w) (H := st.H) hcp
      repeat' first
        | (obtain ⟨_, -, hok⟩ := ok_bind_inv hok)
        | (dsimp only at hok)
        | split at hok
      all_goals first
        | (replace hok := Aeneas.Std.Result.ok_injective hok
           rw [Prod.mk.injEq] at hok
           obtain ⟨rfl, rfl⟩ := hok
           exact ⟨by decide, hw⟩)
        | (simp at hok; done)
    | false =>
      simp only [Bool.false_eq_true, ite_false] at hok
      obtain ⟨⟨v, self5⟩, hd, hok⟩ := ok_bind_inv hok
      try dsimp only at hok
      obtain ⟨hv0, hbit, o5⟩ := search self4 o4' (hDw self4 hwit) v self5 hd
      change (if v = 1#i32 then _ else _) = _ at hok
      by_cases hv1 : v = 1#i32
      · simp only [if_pos hv1] at hok
        obtain ⟨_, -, hok⟩ := ok_bind_inv hok
        obtain ⟨_, -, hok⟩ := ok_bind_inv hok
        obtain ⟨a1, ha1, hok⟩ := ok_bind_inv hok
        have hdead : (a1.val[tt.val]!).val.testBit (Lean42.Spec.dir w st.H) = false := by
          obtain ⟨l, e⟩ := arr_update_inv ha1
          rw [e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simpa using l), if_pos rfl]
          exact hbit hv1
        repeat' first
          | (obtain ⟨_, -, hok⟩ := ok_bind_inv hok)
          | (dsimp only at hok)
          | split at hok
        all_goals first
          | (replace hok := Aeneas.Std.Result.ok_injective hok
             rw [Prod.mk.injEq] at hok
             obtain ⟨rfl, rfl⟩ := hok
             exact ⟨decide_eq_false hv0, fun _ => hdead⟩)
          | (simp at hok; done)
      · simp only [if_neg hv1] at hok
        repeat' first
          | (obtain ⟨_, -, hok⟩ := ok_bind_inv hok)
          | (dsimp only at hok)
          | split at hok
        all_goals first
          | (replace hok := Aeneas.Std.Result.ok_injective hok
             rw [Prod.mk.injEq] at hok
             obtain ⟨rfl, rfl⟩ := hok
             exact ⟨decide_eq_false hv0, fun h => hoff _ o5 h⟩)
          | (simp at hok; done)
  · obtain ⟨⟨v, self5⟩, hd, hok⟩ := ok_bind_inv hok
    try dsimp only at hok
    obtain ⟨hv0, hbit, o5⟩ := search self3 o3 hD3 v self5 hd
    change (if v = 1#i32 then _ else _) = _ at hok
    by_cases hv1 : v = 1#i32
    · simp only [if_pos hv1] at hok
      obtain ⟨_, -, hok⟩ := ok_bind_inv hok
      obtain ⟨_, -, hok⟩ := ok_bind_inv hok
      obtain ⟨a1, ha1, hok⟩ := ok_bind_inv hok
      have hdead : (a1.val[tt.val]!).val.testBit (Lean42.Spec.dir w st.H) = false := by
        obtain ⟨l, e⟩ := arr_update_inv ha1
        rw [e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simpa using l), if_pos rfl]
        exact hbit hv1
      repeat' first
        | (obtain ⟨_, -, hok⟩ := ok_bind_inv hok)
        | (dsimp only at hok)
        | split at hok
      all_goals first
        | (replace hok := Aeneas.Std.Result.ok_injective hok
           rw [Prod.mk.injEq] at hok
           obtain ⟨rfl, rfl⟩ := hok
           exact ⟨decide_eq_false hv0, fun _ => hdead⟩)
        | (simp at hok; done)
    · simp only [if_neg hv1] at hok
      repeat' first
        | (obtain ⟨_, -, hok⟩ := ok_bind_inv hok)
        | (dsimp only at hok)
        | split at hok
      all_goals first
        | (replace hok := Aeneas.Std.Result.ok_injective hok
           rw [Prod.mk.injEq] at hok
           obtain ⟨rfl, rfl⟩ := hok
           exact ⟨decide_eq_false hv0, fun h => hoff _ o5 h⟩)
        | (simp at hok; done)

/-- The campaign misses no surviving word of length `n` (6 to `maxN`), given the table facts `FinishHyps`. -/
theorem campaign_misses_nothing_of_tables (F : FinishHyps) {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0) {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run :=
  campaign_misses_nothing (walkFinish_of_tables F) hc h0 hs1 hs2 hcol hS hNc hτ hW

end U2rs.Refine
