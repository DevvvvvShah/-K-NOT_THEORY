import U2rs.Proofs.Refine.Restore
import U2rs.Proofs.Refine.StartNode

/-! # The Rust search misses no surviving word, for every length from 6 to 50

The only assumption is `WalkAlive` (the walk search, surface D).

* `search_finds`: one unsplit run `new`, `start`, `dfs`.
* `collect_finds`: `collect_prefixes` collects the task of every surviving word.
* `run_prefix_finds`: the task of `w` outputs `w`.
* `campaign_finds`: both together, for a worker that has run any tasks before. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

abbrev rootOcc : _root_.Array Bool := (_root_.Array.replicate L42.NS false).set! L42.ORG true
abbrev rootSt : L42.St := ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩

/-! ## The path of `w` is unique at each depth -/

theorem side_congr {N : Nat} {w : List Nat} {o1 o2 : _root_.Array Bool} {s1 s2 : L42.St} (h1 : L42.SP.Good w o1 s1)
    (h2 : L42.SP.Good w o2 s2) (hH : s1.H = s2.H) (hT : s1.T = s2.T) : sideAt N o1 s1 = sideAt N o2 s2 := by
  have hocc : ∀ p, L42.occAt o1 p = L42.occAt o2 p := by
    intro p
    have a := h1.occ p
    have b := h2.occ p
    rw [hH, hT] at a
    exact Bool.eq_iff_iff.mpr (a.trans b.symm)
  have e1 := h1.hp; have e2 := h1.hd; have e3 := h1.tp; have e4 := h1.td; have e5 := h1.c
  rw [hH, ← h2.hp] at e1
  rw [hH, ← h2.hd] at e2
  rw [hT, ← h2.tp] at e3
  rw [hT, ← h2.td] at e4
  rw [hH, hT, ← h2.c] at e5
  clear h1 h2
  obtain ⟨H1, T1, hp1, hd1, tp1, td1, c1, p1, u1⟩ := s1
  obtain ⟨H2, T2, hp2, hd2, tp2, td2, c2, p2, u2⟩ := s2
  dsimp only at hH hT e1 e2 e3 e4 e5
  subst hH hT e1 e2 e3 e4 e5
  have k1 : ∀ d R, L42.headCheap o1 N ⟨H1, T1, hp1, hd1, tp1, td1, c1, p1, u1⟩ d R =
      L42.headCheap o2 N ⟨H1, T1, hp1, hd1, tp1, td1, c1, p2, u2⟩ d R := by
    intro d R
    unfold L42.headCheap
    simp only [hocc]; rfl
  have k2 : ∀ d R, L42.tailCheap o1 N ⟨H1, T1, hp1, hd1, tp1, td1, c1, p1, u1⟩ d R =
      L42.tailCheap o2 N ⟨H1, T1, hp1, hd1, tp1, td1, c1, p2, u2⟩ d R := by
    intro d R
    unfold L42.tailCheap
    simp only [hocc]; rfl
  unfold sideAt L42.chooseSide
  simp only [k1, k2]

theorem PathNode.good {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) {occ : _root_.Array Bool} {st : L42.St}
    (h : PathNode w occ st) : L42.SP.Good w occ st := by
  cases h with
  | root => exact L42.SP.good_root hS (show w.length ≤ 52 by omega)
  | step _ _ _ h _ _ => exact h

theorem PathNode.unique {w : List Nat} {o1 : _root_.Array Bool} {s1 : L42.St} (h1 : PathNode w o1 s1) :
    ∀ {o2 : _root_.Array Bool} {s2 : L42.St}, PathNode w o2 s2 → s1.H + s1.T = s2.H + s2.T → s1.H = s2.H ∧ s1.T = s2.T := by
  induction h1 with
  | root =>
    intro o2 s2 _ e
    change 0 + 0 = _ at e
    exact ⟨by show 0 = _; omega, by show 0 = _; omega⟩
  | @step occ st occ1 st1 hp hg hge hg1 e1 e2 ih =>
    intro o2 s2 h2 e
    cases h2 with
    | root => exfalso; change _ = 0 + 0 at e; split_ifs at e1 e2 <;> omega
    | @step occ' st' _ _ hp' hg' hge' hg1' e1' e2' =>
      have hd : st.H + st.T = st'.H + st'.T := by split_ifs at e1 e2 e1' e2' <;> omega
      obtain ⟨a, b⟩ := ih hp' hd
      rw [side_congr hg hg' a b, a] at e1
      rw [side_congr hg hg' a b, b] at e2
      exact ⟨e1.trans e1'.symm, e2.trans e2'.symm⟩

theorem letter_congr {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) {o1 o2 : _root_.Array Bool} {s1 s2 : L42.St}
    (h1 : PathNode w o1 s1) (h2 : PathNode w o2 s2) (e : s1.H + s1.T = s2.H + s2.T) : letterAt w o1 s1 = letterAt w o2 s2 := by
  obtain ⟨a, b⟩ := h1.unique h2 e
  unfold letterAt
  rw [side_congr (h1.good hS hN) (h2.good hS hN) a b, a, b]

/-- `f` lists the letters of the path of `w` at the depths below `k` -/
def PathTo (w : List Nat) (f : Nat → Std.I32) (k : Nat) : Prop :=
  ∀ occ st, PathNode w occ st → st.H + st.T < k → (f (st.H + st.T)).val = (letterAt w occ st : Int)

/-- a task: the first `k` letters of the path of `w` -/
def IsTask (w : List Nat) (k : Nat) (v : List Std.I32) : Prop := v.length = k ∧ PathTo w (fun i => v[i]!) k

/-! ## Between two tasks -/

theorem ready_out {s : Srch} (h : Ready s) (o) : Ready { s with out := o } := by
  obtain ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩ := h
  exact ⟨a0, a1, a2, a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩

/-- a run from the root leaves a state that `start` can use again -/
theorem ready_after {w : List Nat} {s0 s' s1 s2 : Srch} (hr : Ready s0) (h0 : u2rs.search.Search.start s0 = ok s')
    (hf : s1.allowed = s'.allowed ∧ s1.cinf = s'.cinf ∧ s1.gw = s'.gw) (hI : NodeInv w s1 rootOcc rootSt) (hK : Kept s1 s2) (hws : s2.ws.val.length = 58) : Ready s2 := by
  have keep : s1.allowed = s0.allowed ∧ s1.cinf = s0.cinf ∧ s1.gw = s0.gw := by
    rw [hf.1, hf.2.1, hf.2.2]
    unfold u2rs.search.Search.start at h0
    obtain ⟨⟨v, b⟩, -, h⟩ := ok_bind_inv h0
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    obtain ⟨⟨_, _⟩, -, h⟩ := ok_bind_inv h
    obtain ⟨_, -, h⟩ := ok_bind_inv h
    rw [← Aeneas.Std.Result.ok_injective h]; exact ⟨rfl, rfl, rfl⟩
  have hR := hK.res
  have hrow := hK.rows 0 (by omega) (by have a := hI.rel.hH; have b := hI.rel.hT; rw [a, b]; simp)
  unfold wiRow at hrow
  rw [Prod.mk.injEq] at hrow
  have wi1 : s1.gw.wi_ok.val[0]! = false := by rw [keep.2.2]; exact hr.wi
  have org : L42.ORG = 14368 := by decide
  exact {
    wsl := hws
    cfg := by rw [hR.c]; exact hI.cfg
    occ_len := by rw [hR.occ]; exact hI.inv.occ_len
    allowed_len := by rw [hR.allowed, keep.1]; exact hr.allowed_len
    cinf_len := by rw [hR.cinf, keep.2.1]; exact hr.cinf_len
    cobl_len := by rw [hR.cobl]; exact hI.clean.cobl_len
    cobl0 := by rw [hR.cobl]; exact hI.clean.cobl0
    tables := by rw [hR.allowed, hR.cinf, keep.1, keep.2.1]; exact hr.tables
    occ := by
      intro _ p hp hne
      rw [hR.occ]
      by_contra hc
      have h1 : (s1.occ.val[p]!).val ≠ 0 := fun h => hc (UScalar.eq_of_val_eq h)
      have h2 := (hI.rel.occR p hp).1 h1
      rw [getD_set _ _ _ (by rw [_root_.Array.size_replicate]; decide), org, if_neg hne] at h2
      simp [_root_.Array.getD] at h2
    obs_len := by rw [hR.obs_len]; exact hI.obs_len
    pend_len := by rw [hR.pend_len]; exact hI.pend_len
    gw := hK.gw
    wi := by rw [hrow.1]; exact wi1 }

/-! ## One run without a split -/

/-- **The unsplit run outputs every surviving word.** -/
theorem search_finds (W : WalkAlive) {c : u2rs.cfg.Cfg} {s s1 s2 : Srch} (hc : Opts c)
    (h0 : u2rs.search.Search.new c = ok s) (h1 : u2rs.search.Search.start s = ok s1)
    (h2 : u2rs.search.Search.dfs s1 = ok s2) {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val)
    (hτ : Lean42.Spec.TauOK w) (hW : WordHyps c w) : wordInOut w s2 := by
  have hN : w.length ≤ 50 := by have := hc.n.2; omega
  obtain ⟨hI, hco, hrl, -⟩ := start_node hS hN (by rw [(ready_new hc h0).2]; exact hNc) (ready_new hc h0).1 (by rw [(ready_new hc h0).2]; exact hW) h1
  refine dfs_finds treeFacts (walkFacts W) hS hN hτ (closing_finds hS hN) (w.length - 1) s1 s2 _ _ hI .root (by show 0 + 0 + (w.length - 1 + 1) = w.length; have := hS.1.1; omega) hco ?_ h2
  intro occ st _ _ hlt
  rw [hrl] at hlt; omega

/-! ## The split: `collect_prefixes` -/

theorem hcast_nonneg {t : Std.I32} (h0 : 0 ≤ t.val) : (IScalar.hcast .Usize t).val = t.val.toNat := by
  have hs : lift (IScalar.hcast UScalarTy.Usize t) ⦃ r => r.val = t.val.toNat ⦄ := by step*; omega
  rw [lift] at hs; simpa [WP.spec_ok] using hs

/-- `collect_word` appends `code[0 .. t]` to `collected` and writes nothing else. -/
theorem collect_word_letters (s : Srch) (t : Std.I32) (ht : 0 ≤ t.val) {s'}
    (h : u2rs.search.Search.collect_word s t = ok s') :
    s'.code = s.code ∧ ∃ v, s'.collected.val = s.collected.val ++ [v] ∧
      v.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!) := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s1, v1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  simp only [ok.injEq] at h
  have hloop : s1 = s ∧ v1.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!) := by
    unfold u2rs.search.Search.collect_word_loop at hl
    refine loop_ok_inv
      (fun p => u2rs.search.Search.collect_word_loop.body s t p.1 p.2)
      (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ t.val + 1 ∧
        p.1.val = (List.range p.2.val.toNat).map (fun i => s.code.val[i]!))
      (fun r => r.1 = s ∧ r.2.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!))
      ?_ _ _ ⟨by simp, by simp; omega, by simp [alloc.vec.Vec.with_capacity]⟩ hl
    rintro ⟨v, i⟩ cf ⟨h0, h1, hv⟩ hb
    unfold u2rs.search.Search.collect_word_loop.body at hb
    split at hb
    · rename_i hle
      have hle' : i.val ≤ t.val := by scalar_tac
      simp only [lift, bind_ok] at hb
      obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
      obtain ⟨v', hv', hb⟩ := bind_eq_ok hb
      obtain ⟨i3, hi3, hb⟩ := bind_eq_ok hb
      simp only [ok.injEq] at hb; subst hb
      have hi3v : i3.val = i.val + 1 := by
        have h := IScalar.add_equiv i 1#i32
        rw [hi3] at h
        exact h.2.1
      have hxv : x = s.code.val[i.val.toNat]! := by
        unfold Std.Array.index_usize at hx
        split at hx
        · simp at hx
        · rename_i y hy
          simp only [ok.injEq] at hx; subst hx
          have hu : (IScalar.hcast .Usize i).val = i.val.toNat := hcast_nonneg h0
          change s.code.val[(IScalar.hcast .Usize i).val]? = some y at hy
          rw [hu] at hy
          rw [List.getElem!_eq_getElem?_getD, hy]; rfl
      dsimp only at hv h0 h1 hle' hi3v ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [push_ok_val hv', hv, show i3.val.toNat = i.val.toNat + 1 by omega, List.range_succ,
        List.map_append, List.map_singleton, hxv]
    · rename_i hle
      have hgt : t.val < i.val := by scalar_tac
      simp only [ok.injEq] at hb; subst hb
      refine ⟨rfl, ?_⟩
      dsimp only at hv h1 ⊢
      rw [hv, show i.val.toNat = t.val.toNat + 1 by omega]
  obtain ⟨e1, e2⟩ := hloop
  subst h
  rw [e1] at hv2 ⊢
  exact ⟨rfl, v1, push_ok_val hv2, e2⟩

theorem collect_adds {s s' : Srch} {t : Std.I32} (h0 : 0 ≤ t.val) (h : u2rs.search.Search.collect_word s t = ok s') :
    ∃ v, s'.collected.val = s.collected.val ++ [v] ∧
      v.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!) := (collect_word_letters s t h0 h).2

/-- the child records the letter of the path -/
theorem child_code {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) {s s_pre sc : Srch}
    {occ : _root_.Array Bool} {st : L42.St} (hI : NodeInv w s occ st) (hP : PathNode w occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hL : Log s s_pre) {t d : Std.I32} (e : ChildOf s_pre sc t d) (ht : t.val = (st.H + st.T : Int))
    (hd : d.val = (letterAt w occ st : Int)) (hpc : PathTo w (fun i => s.code.val[i]!) (st.H + st.T)) :
    PathTo w (fun i => sc.code.val[i]!) (st.H + st.T + 1) := by
  intro o' s' hp' hlt
  have et : (IScalar.hcast UScalarTy.Usize t).val = st.H + st.T := by rw [hcast_nonneg (by omega)]; omega
  have hl : 50 ≤ s_pre.code.val.length := by rw [Std.Array.length_eq]; decide
  show (sc.code.val[s'.H + s'.T]!).val = _
  rw [e.code, Std.Array.set_val_eq, et, gsetv _ _ _ _ (by omega)]
  by_cases heq : s'.H + s'.T = st.H + st.T
  · rw [if_pos heq, hd, letter_congr hS hN hP hp' heq.symm]
  · rw [if_neg heq, hL.code _ (by rw [hI.rel.hH, hI.rel.hT]; omega)]
    exact hpc o' s' hp' (by omega)

theorem collect_path (W : WalkAlive) {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50)
    (hτ : Lean42.Spec.TauOK w) {k : Nat} (hk : k + 1 ≤ w.length) :
    ∀ f (s s_out : Srch) occ st, NodeInv w s occ st → PathNode w occ st → st.H + st.T + (f + 1) = k →
      s.collect_on = true → s.split_depth.val = (k : Int) → s.replay_len.val = 0 →
      PathTo w (fun i => s.code.val[i]!) (st.H + st.T) →
      u2rs.search.Search.dfs s = ok s_out → ∃ v ∈ s_out.collected.val, IsTask w k v.val := by
  intro f
  induction f with
  | zero =>
    intro s s_out occ st hI hP hlen hco hsd hrl hpc hok
    obtain ⟨s_pre, s_post, sc, s4, occ1, st1, t, d, ht, hd, hR1, a, b, c, e, g, k', hR2⟩ :=
      dfs_level treeFacts (walkFacts W) hS hN hτ hI hP (by omega) (by intro _ _ _ _ h; rw [hrl] at h; omega) hok
    unfold Recurse at g
    rw [if_pos ⟨by rw [ht, e.split_depth, hR1.1.split_depth, hsd]; omega,
      by rw [e.collect_on, hR1.1.collect_on]; exact hco⟩] at g
    have hcode := child_code hS hN hI hP (by omega) hR1.2 e ht hd hpc
    obtain ⟨v, hv1, hv2⟩ := collect_adds (by rw [ht]; omega) g
    have hc4 : Opts s4.c := by rw [(collect_restore sc t s4 g).c]; exact a.cfg
    have hm : v ∈ s4.collected.val := by rw [hv1]; simp
    refine ⟨v, hR2.2.collected.subset (by rw [(k' hc4).2]; exact hm), ?_, ?_⟩
    · rw [hv2]; simp; omega
    · intro o' s' hp' hlt
      have := hcode o' s' hp' (by omega)
      show (v.val[s'.H + s'.T]!).val = _
      rw [hv2, List.getElem!_eq_getElem?_getD, List.getElem?_map, List.getElem?_range (by omega)]
      exact this
  | succ f ih =>
    intro s s_out occ st hI hP hlen hco hsd hrl hpc hok
    obtain ⟨s_pre, s_post, sc, s4, occ1, st1, t, d, ht, hd, hR1, a, b, c, e, g, k', hR2⟩ :=
      dfs_level treeFacts (walkFacts W) hS hN hτ hI hP (by omega) (by intro _ _ _ _ h; rw [hrl] at h; omega) hok
    unfold Recurse at g
    have hsd' : sc.split_depth.val = (k : Int) := by rw [e.split_depth, hR1.1.split_depth, hsd]
    rw [if_neg (by rw [ht, hsd']; rintro ⟨h, -⟩; omega)] at g
    have hcode := child_code hS hN hI hP (by omega) hR1.2 e ht hd hpc
    obtain ⟨v, hv, hT⟩ := ih sc s4 occ1 st1 a b (by omega) (by rw [e.collect_on, hR1.1.collect_on]; exact hco) hsd'
      (by rw [e.replay_len, hR1.1.replay_len]; exact hrl) (by rw [c]; exact hcode) g
    have hR4 := treeFacts.dfs sc s4 a.nodeOk a.cfg a.gw a.clean a.tstOk g
    exact ⟨v, hR2.2.collected.subset (by rw [(k' (by rw [hR4.c]; exact a.cfg)).2]; exact hv), hT⟩

/-- the root is still a node when the flags of a phase are set -/
theorem NodeInv.flags {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st)
    (sd rl : Std.I32) (rp : alloc.vec.Vec Std.I32) (co : Bool) (cl : alloc.vec.Vec (alloc.vec.Vec Std.I32)) :
    NodeInv w { s with split_depth := sd, replay_len := rl, replay := rp, collect_on := co, collected := cl } occ st := by
  exact {
    good := h.good
    rel := rel_congr h.rel rfl
    inv := inv_congr h.inv rfl h.inv.nobs_rng
    tinv := h.tinv, oinv := h.oinv, la := h.la, fa := h.fa, cfg := h.cfg, word := h.word, wsl := h.wsl,
    plane := U2rs.Plane.planeAt_congr h.plane rfl rfl h.rel.hH h.rel.hT (by have := h.rel.hHT; omega) (fun _ _ _ => rfl), clean := h.clean.congr rfl rfl, obs_len := h.obs_len
    pend_len := h.pend_len, nobs := h.nobs, npend := h.npend, pend := h.pend, lt := h.lt, nodup := h.nodup, ray := h.ray, tst := h.tst
    gw := h.gw, wi := h.wi, ends := h.ends }

/-- **`collect_prefixes` collects the task of every surviving word.** -/
theorem collect_finds (W : WalkAlive) {s0 s_col : Srch} {split : Std.I32} (hr : Ready s0)
    (h1 : 1 ≤ split.val) (h2 : split.val + 1 ≤ s0.c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) (hNc : (w.length : Int) = s0.c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps s0.c w) : ∃ v ∈ s_col.collected.val, IsTask w split.val.toNat v.val := by
  unfold u2rs.search.Search.collect_prefixes at hcol
  obtain ⟨s1, hs, hcol⟩ := ok_bind_inv hcol
  obtain ⟨v0, -, hcol⟩ := ok_bind_inv hcol
  obtain ⟨s2, hd, hcol⟩ := ok_bind_inv hcol
  rw [← Aeneas.Std.Result.ok_injective hcol]
  obtain ⟨hI, -, hrl, -⟩ := start_node hS hN hNc hr hW hs
  exact collect_path W hS hN hτ (k := split.val.toNat) (by omega) (split.val.toNat - 1) _ s2 _ _
    (hI.flags split s1.replay_len s1.replay true v0) .root (by show 0 + 0 + _ = _; omega) rfl
    (by show split.val = _; omega) hrl (fun _ _ _ h => by change _ < 0 + 0 at h; omega) hd

/-! ## The split: `run_prefix` -/

/-- **The task of `w` outputs `w`.** -/
theorem run_prefix_finds (W : WalkAlive) {s0 s_run : Srch} {pre : Slice Std.I32} {k : Nat} (hr : Ready s0)
    (hrun : u2rs.search.Search.run_prefix s0 pre = ok s_run)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ 50) (hNc : (w.length : Int) = s0.c.n.val) (hτ : Lean42.Spec.TauOK w) (hk : k + 1 ≤ w.length)
    (ht : IsTask w k pre.val) (hW : WordHyps s0.c w) : wordInOut w s_run := by
  unfold u2rs.search.Search.run_prefix at hrun
  obtain ⟨s1, hs, hrun⟩ := ok_bind_inv hrun
  obtain ⟨v0, hv0, hrun⟩ := ok_bind_inv hrun
  obtain ⟨v1, hv1, hrun⟩ := ok_bind_inv hrun
  obtain ⟨i1, hi1, hrun⟩ := ok_bind_inv hrun
  obtain ⟨hI, hco, -⟩ := start_node hS hN hNc hr hW hs
  have e0 : v0.val = [] := by
    unfold alloc.vec.Vec.clear at hv0
    rw [← Aeneas.Std.Result.ok_injective hv0]; rfl
  have e1 : v1.val = pre.val := run_prefix_loop_spec pre v0 e0 hv1
  have ei : i1.val = (k : Int) := by
    have hl : (Slice.len pre).val = k := by rw [Slice.len_val]; exact ht.1
    rw [← Aeneas.Std.Result.ok_injective hi1, usize_hcast_i32 _ (by rw [hl]; omega), hl]
  refine dfs_finds treeFacts (walkFacts W) hS hN hτ (closing_finds hS hN) (w.length - 1) _ s_run _ _
    (hI.flags s1.split_depth i1 v1 s1.collect_on s1.collected) .root (by show 0 + 0 + (w.length - 1 + 1) = w.length; have := hS.1.1; omega) hco ?_ hrun
  intro occ st hp _ hlt
  change _ < i1.val at hlt
  show (v1.val[st.H + st.T]!).val = _
  rw [e1]; exact ht.2 occ st hp (by omega)

/-- the states of a worker of the driver: `new`, then tasks, the output taken away after each -/
inductive Worker (c : u2rs.cfg.Cfg) : Srch → Prop
  | new {s} : u2rs.search.Search.new c = ok s → Worker c s
  | task {s pre s'} (o) : Worker c s → u2rs.search.Search.run_prefix s pre = ok s' → Worker c { s' with out := o }

/-- a word that survives; `Worker.ready` needs one to speak about nodes -/
theorem Worker.ready {c : u2rs.cfg.Cfg} (hc : Opts c) {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val)
    (hW : WordHyps c w) {s : Srch} (h : Worker c s) : Ready s ∧ s.c = c := by
  induction h with
  | new h => exact ready_new hc h
  | @task s pre s' o _ hrun ih =>
    obtain ⟨ih, ihc⟩ := ih
    refine (fun k : Ready s' ∧ s'.c = c => ⟨ready_out k.1 o, k.2⟩) ?_
    unfold u2rs.search.Search.run_prefix at hrun
    obtain ⟨s1, hs, hrun⟩ := ok_bind_inv hrun
    obtain ⟨v0, -, hrun⟩ := ok_bind_inv hrun
    obtain ⟨v1, -, hrun⟩ := ok_bind_inv hrun
    obtain ⟨i1, -, hrun⟩ := ok_bind_inv hrun
    have hN : w.length ≤ 50 := by have := hc.n.2; omega
    obtain ⟨hI, -⟩ := start_node hS hN (by rw [ihc]; exact hNc) ih (by rw [ihc]; exact hW) hs
    have hI' := hI.flags s1.split_depth i1 v1 s1.collect_on s1.collected
    have hK := kept_sound.2.1 _ _ ⟨hI'.nodeOk, hI'.cfg, hI'.gw, hI'.clean.congr rfl rfl, hI'.tstOk⟩ hrun
    have hsc : s1.c = s.c := by
      unfold u2rs.search.Search.start at hs
      obtain ⟨⟨v, b⟩, -, h⟩ := ok_bind_inv hs
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨⟨_, _, _, _, _, _, _, _, _, _⟩, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      obtain ⟨⟨_, _⟩, -, h⟩ := ok_bind_inv h
      obtain ⟨_, -, h⟩ := ok_bind_inv h
      rw [← Aeneas.Std.Result.ok_injective h]
    exact ⟨ready_after ih hs (by exact ⟨rfl, rfl, rfl⟩) hI' hK (by rw [U2rs.Ws.dfs_len hrun]; exact hI'.wsl), by rw [hK.res.c]; show s1.c = c; rw [hsc]; exact ihc⟩

/-- **The campaign misses no surviving word.** `collect_prefixes split` on a new search (any `split` from 1 to `n - 1`) lists a
task `v` such that every completed run of `v`, on a worker that has completed any tasks before, outputs `w`. -/
theorem campaign_finds (W : WalkAlive) {c : u2rs.cfg.Cfg} (hc : Opts c) {s0 s_col : Srch}
    (h0 : u2rs.search.Search.new c = ok s0) {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hNc : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run := by
  have hN : w.length ≤ 50 := by have := hc.n.2; omega
  have hc0 := (ready_new hc h0).2
  obtain ⟨v, hv, hT⟩ := collect_finds W (ready_new hc h0).1 hs1 (by rw [hc0]; exact hs2) hcol hS hN
    (by rw [hc0]; exact hNc) hτ (by rw [hc0]; exact hW)
  refine ⟨v, hv, fun s_w pre s_run hw hp hrun => ?_⟩
  have hr := hw.ready hc hS hNc hW
  exact run_prefix_finds W hr.1 hrun hS hN (by rw [hr.2]; exact hNc) hτ (k := split.val.toNat) (by omega)
    (by rw [hp]; exact hT) (by rw [hr.2]; exact hW)

/-- the options that `main.rs` sets for the command line of vol-run.yml (`gwv`, `walkc`, `w3ent`, `w3nb` are checked
there and are not fields) -/
theorem campaign_options {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) :
    Campaign { c with
      n := 48#i32, mstonly := true, reduce := false, tour := false, tau := 0#i32, aot := true, aotm := true,
      alt := 4#i32, adapt := 1#i32, split := 12#i32, walk := true, walk_lo := 8#i32, walk_hi := 26#i32, w3inc := 2#i32,
      gwlim := 100000#u64 } := by
  unfold u2rs.cfg.Cfg.new at h
  rw [← Aeneas.Std.Result.ok_injective h]
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  constructor <;> first
    | rfl
    | (intro h; rw [show (false = true) = False by simp] at h; exact h.elim)
    | (intro h; simp at h)
    | (show u2rs.cfg.GWKU.val ≤ 10
       unfold u2rs.cfg.GWKU
       decide)
    | (show (26 : Int) ≤ 32
       decide)
    | (refine ⟨?_, ?_⟩ <;> decide)
    | (show (26 : Int) + 2 ≤ 48 ∨ (26 : Int) < 8
       decide)

/-- the configuration of `campaign_options_fast`, with the length `n`, the walk bound `hi` and the obligation count `gk` free -/
def optsCfg (c : u2rs.cfg.Cfg) (n hi : Std.I32) (gk : Std.Usize) : u2rs.cfg.Cfg :=
  { c with
      n := n, mstonly := true, reduce := true, tour := true, hkk := 5#i32, hkw := true, tau := 0#i32, aot := true, aotm := true,
      alt := 4#i32, adapt := 1#i32, split := 12#i32, walk := true, walk_lo := 8#i32, walk_hi := hi, w3inc := 2#i32, aotc := true, aotp := true, ax1d := true, pre1 := true,
      gwlim := 100000#u64, face := true, cycleaf := true, gwk := gk, gwsel := 2#i32, crank := true, lib := true }

/-- `Opts` is satisfiable for every length `n` from 6 to 50, every walk bound `hi <= 32` that keeps the walk away from the
first tail letter (`hi + 2 <= n` or `hi < 8`) and every `gwk <= 10` -/
theorem opts_any_n {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) (n hi : Std.I32) (gk : Std.Usize)
    (hn : 6 ≤ n.val ∧ n.val ≤ 50) (hh : hi.val ≤ 32) (hw : hi.val + 2 ≤ n.val ∨ hi.val < 8) (hg : gk.val ≤ 10) :
    Opts (optsCfg c n hi gk) := by
  unfold u2rs.cfg.Cfg.new at h
  rw [← Aeneas.Std.Result.ok_injective h]
  constructor <;> first
    | rfl
    | (intro _; show (5 : Int) ≤ 8; decide)
    | (intro h; exact Bool.noConfusion h)
    | exact hn
    | exact hh
    | exact hw
    | exact hg

/-- `Opts` with every covered `rcFast` addition on can be met: it does not make the theorem empty -/
theorem campaign_options_fast {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) :
    Opts { c with
      n := 48#i32, mstonly := true, reduce := true, tour := true, hkk := 5#i32, hkw := true, tau := 0#i32, aot := true, aotm := true,
      alt := 4#i32, adapt := 1#i32, split := 12#i32, walk := true, walk_lo := 8#i32, walk_hi := 31#i32, w3inc := 2#i32, aotc := true, aotp := true, ax1d := true, pre1 := true,
      gwlim := 100000#u64, face := true, cycleaf := true, gwk := 7#usize, gwsel := 2#i32, crank := true, lib := true } :=
  opts_any_n h 48#i32 31#i32 7#usize (by decide) (by decide) (by decide) (by decide)

example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 48#i32 26#i32 7#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)
example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 48#i32 30#i32 8#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)
example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 50#i32 31#i32 10#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)
/-- the walk bound `rcFast` sets at `N = 52` (`N/2 + 6`); the length itself is still capped at 50 by `Opts.n` -/
example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 50#i32 32#i32 9#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)
example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 8#i32 6#i32 1#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)
example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) : Opts (optsCfg c 6#i32 5#i32 9#usize) :=
  opts_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)

/-- `Opts` also with `-prime -stair -plane4` on top of `-face -aotc -aotp` and the rest of `optsCfg`: every flag of
`--preset rcFast` but `-tau` -/
theorem opts_prime_any_n {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) (n hi : Std.I32) (gk : Std.Usize)
    (hn : 6 ≤ n.val ∧ n.val ≤ 50) (hh : hi.val ≤ 32) (hw : hi.val + 2 ≤ n.val ∨ hi.val < 8) (hg : gk.val ≤ 10) :
    Opts { optsCfg c n hi gk with prime := true, stair := true, plane4 := true } :=
  have o := opts_any_n h n hi gk hn hh hw hg
  { o with stair := fun _ => rfl, plane4 := rfl }

example {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) :
    Opts { optsCfg c 48#i32 31#i32 8#usize with prime := true, stair := true, plane4 := true } :=
  opts_prime_any_n h _ _ _ (by decide) (by decide) (by decide) (by decide)

end U2rs.Refine
