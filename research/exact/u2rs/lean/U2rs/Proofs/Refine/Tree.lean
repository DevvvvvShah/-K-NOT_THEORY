import U2rs.Proofs.Refine.WsLen
import U2rs.Proofs.Refine.Body
import U2rs.Proofs.Main

/-! # The Rust search visits the nodes of `w` and outputs `w`

`PathNode w occ st`: a node on the path of `w` in the search tree (the side is the one that both searches choose).
`dfs_finds`: from a path node `dfs` outputs `w`, also while a prefix that agrees with the path is replayed. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the side (0 head, 1 tail) that the search extends at a node -/
def sideAt (N : Nat) (occ : _root_.Array Bool) (st : L42.St) : Nat := L42.chooseSide occ N st (N - st.H - st.T)

/-- the direction letter that Rust uses for the letter of `w` at a node (mirrored at the tail) -/
def letterAt (w : List Nat) (occ : _root_.Array Bool) (st : L42.St) : Nat :=
  if sideAt w.length occ st = 0 then Lean42.Spec.dir w st.H else L42.rv (Lean42.Spec.dir w (w.length - st.T - 1))

inductive PathNode (w : List Nat) : _root_.Array Bool → L42.St → Prop
  | root : PathNode w ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
      ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩
  | step {occ st occ1 st1} : PathNode w occ st → L42.SP.Good w occ st → st.H + st.T + 2 ≤ w.length →
      L42.SP.Good w occ1 st1 →
      st1.H = (if sideAt w.length occ st = 0 then st.H + 1 else st.H) →
      st1.T = (if sideAt w.length occ st = 0 then st.T else st.T + 1) → PathNode w occ1 st1

/-- the letters of the path and the collected task prefixes: a run keeps the first and appends to the second -/
structure Log (s s' : Srch) : Prop where
  collected : s.collected.val <+: s'.collected.val
  code : ∀ i : Nat, (i : Int) < s.nh.val + s.nt.val → s'.code.val[i]! = s.code.val[i]!

theorem Log.refl (s : Srch) : Log s s := ⟨List.prefix_refl _, fun _ _ => rfl⟩

theorem Log.trans {a b c : Srch} (h1 : Log a b) (e : b.nh = a.nh ∧ b.nt = a.nt) (h2 : Log b c) : Log a c :=
  ⟨h1.collected.trans h2.collected, fun i hi => (h2.code i (by rw [e.1, e.2]; exact hi)).trans (h1.code i hi)⟩

/-- what the proof needs of the subtrees that Rust visits on its own: every `ok` call restores the state
(`Main.dfs_restore_sound`) and keeps the walk rows of the nodes above -/
structure TreeFacts : Prop where
  body : ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → NodeOk s → Opts s.c →
    GwReach s.gw → CinfClean s → U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat →
    u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s' ∧ Log s s'
  from_ : ∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → NodeOk s → Opts s.c →
    GwReach s.gw → CinfClean s → U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat →
    u2rs.search.Search.dfs_from s side t r d = ok s' → DfsRestore s s' ∧ Log s s'
  dfs : ∀ s s', NodeOk s → Opts s.c → GwReach s.gw → CinfClean s → U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat →
    u2rs.search.Search.dfs s = ok s' → DfsRestore s s'
  plane : ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → NodeOk s → Opts s.c →
    GwReach s.gw → CinfClean s → U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat →
    u2rs.search.Search.step_body s side d t r = ok s' → U2rs.Plane.PlaneKeep s s'
  /-- the walk memory, and the rows of the tau state of this depth and above, are kept -/
  gw : ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → t.val = s.nh.val + s.nt.val → NodeOk s → Opts s.c → GwReach s.gw → CinfClean s →
    U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat → u2rs.search.Search.step_body s side d t r = ok s' →
    GwReach s'.gw ∧ (∀ j : Nat, j < 58 → (j : Int) ≤ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j) ∧
      ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!

theorem Opts.inScope {c : u2rs.cfg.Cfg} (_ : Opts c) : InScope c := trivial

/-- the hypothesis of `TreeFacts` on the tau state at a node -/
theorem NodeInv.tstOk {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st) :
    U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat := by
  have hH := h.rel.hH
  have hT := h.rel.hT
  rw [show (s.nh.val + s.nt.val).toNat = st.H + st.T by omega]
  exact h.tst

theorem NodeInv.nodeOk {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st) :
    NodeOk s := NodeOk.of_rel h.inv h.rel h.cfg.inScope h.clean.bytes

/-- a node stays a node of `w` when a sibling subtree has run -/
theorem NodeInv.restore {w : List Nat} {s s' : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv w s occ st)
    (hR : DfsRestore s s') (hPK : U2rs.Plane.PlaneKeep s s') (hg : GwReach s'.gw)
    (hr : ∀ j : Nat, j < 58 → (j : Int) ≤ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j)
    (hts : ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!)
    (hws : s'.ws.val.length = s.ws.val.length) : NodeInv w s' occ st := by
  have hH := h.rel.hH
  have hT := h.rel.hT
  have hHT := h.rel.hHT
  have hj : (s.nh.val + s.nt.val).toNat = st.H + st.T := by omega
  have hp : s'.pend.val[st.H + st.T]! = s.pend.val[st.H + st.T]! := hR.pend_old _ (by omega)
  have hn : s'.npend.val[st.H + st.T]! = s.npend.val[st.H + st.T]! := hR.npend_old _ (by omega)
  have hpent : ∀ k, pent s'.pend (st.H + st.T) k = pent s.pend (st.H + st.T) k := by
    intro k; unfold pent; rw [hp]
  have hrow := hr (st.H + st.T) (by have := h.good.gap; have := h.rel.hN; omega) (by omega)
  unfold wiRow at hrow
  rw [Prod.mk.injEq] at hrow
  exact {
    good := h.good
    word := by rw [hR.c]; exact h.word
    wsl := by rw [hws]; exact h.wsl
    plane := U2rs.Plane.planeAt_congr h.plane (by rw [hR.c])
      (by rw [hR.c, hR.zr4, hR.nh, hR.nt, hPK.crs, hPK.cmn, hPK.cmx, hR.cdef, hR.nlo, hR.nhi, hPK.badl, hPK.runm])
      hH hT (by omega) hR.pb_old
    rel := hR.preserves_rel h.rel
    inv := {
      occ_len := by rw [hR.occ]; exact h.inv.occ_len
      cinf_len := by rw [hR.cinf]; exact h.inv.cinf_len
      allowed_len := by rw [hR.allowed]; exact h.inv.allowed_len
      n_rng := by rw [hR.c]; exact h.inv.n_rng
      nh_rng := by rw [hR.nh]; exact h.inv.nh_rng
      nt_rng := by rw [hR.nt]; exact h.inv.nt_rng
      nht_rng := by rw [hR.c, hR.nh, hR.nt]; exact h.inv.nht_rng
      cnt_rng := by rw [hR.cnt]; exact h.inv.cnt_rng
      pos_ok := by
        rw [hR.nh, hR.nt, hR.allowed]; intro k h1 h2; rw [hR.pb_old k h1 h2]; exact h.inv.pos_ok k h1 h2
      pos_dist := by
        rw [hR.nh, hR.nt]; intro k h1 h2; rw [hR.pb_old k h1 h2]; exact h.inv.pos_dist k h1 h2
      nobs_rng := by rw [hR.nobs]; exact h.inv.nobs_rng }
    tinv := h.tinv, oinv := h.oinv
    la := by unfold LaOk; rw [hR.la]; exact h.la
    fa := by unfold FaOk; rw [hR.fa]; exact h.fa
    cfg := by rw [hR.c]; exact h.cfg
    clean := h.clean.congr hR.cinf hR.cobl
    obs_len := by rw [hR.obs_len]; exact h.obs_len
    pend_len := by rw [hR.pend_len]; exact h.pend_len
    nobs := by rw [hR.nobs]; exact h.nobs
    npend := by rw [hn]; exact h.npend
    pend := by
      rw [hn]; intro k hk
      obtain ⟨h0, h1, h2, h3⟩ := h.pend k hk
      have hl := h.lt k hk
      have h1' : (pent s'.pend (st.H + st.T) k).toNat < s'.obs.val.length := by rw [hpent, hR.obs_len]; exact h1
      have e : s'.obs.val[(pent s'.pend (st.H + st.T) k).toNat]'h1' = s.obs.val[(pent s.pend (st.H + st.T) k).toNat]'h1 := by
        have := hR.obs_old (pent s.pend (st.H + st.T) k).toNat (by rw [hR.obs_len]; exact h1) h1 hl
        simp only [hpent]; exact this
      exact ⟨by rw [hpent]; exact h0, h1', by rw [e]; exact h2, by rw [e]; exact h3⟩
    lt := by rw [hn, hR.nobs]; intro k hk; rw [hpent]; exact h.lt k hk
    nodup := h.nodup
    ray := h.ray.mono hR.rayidx (by rw [hR.nobs]) (fun q hq => by
      by_cases hl : q < s.obs.val.length
      · have hl' : q < s'.obs.val.length := by rw [hR.obs_len]; exact hl
        rw [gb _ _ hl', gb _ _ hl]; exact hR.obs_old q hl' hl hq
      · rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
          List.getElem?_eq_none (by rw [hR.obs_len]; omega), List.getElem?_eq_none (by omega)])
    tst := h.tst.congr hR.zr4 (hts _ (by omega))
    gw := hg
    wi := by unfold WiOk; rw [hrow.1, hrow.2]; exact h.wi
    ends := h.ends }

theorem side_01 {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) {occ : _root_.Array Bool}
    {st : L42.St} (hG : L42.SP.Good w occ st) (hge : st.H + st.T + 2 ≤ w.length) :
    sideAt w.length occ st = 0 ∨ sideAt w.length occ st = 1 := by
  have := L42.SP.chooseSide_ok hS (by omega) hG (by omega)
  exact this

theorem side_low {N : Nat} {occ : _root_.Array Bool} {st : L42.St} (h : st.H + st.T < 4) :
    sideAt N occ st = (st.H + st.T) % 2 := by
  unfold sideAt L42.chooseSide; dsimp only; rw [if_pos h]

theorem letterAt_lt {w : List Nat} (hS : Lean42.Spec.Survive w) (occ : _root_.Array Bool) (st : L42.St) :
    letterAt w occ st < 6 := by
  unfold letterAt
  split
  · exact L42.SP.dir_lt hS.1.2.1 _
  · exact U2rsLeaf.rv_lt6 _ (L42.SP.dir_lt hS.1.2.1 _)

/-- on the path the first four letters go to the head and the tail in turn -/
theorem PathNode.low {w : List Nat} {occ : _root_.Array Bool} {st : L42.St} (h : PathNode w occ st) :
    (st.H + st.T ≤ 4 → st.H = (st.H + st.T + 1) / 2) ∧ (2 ≤ st.H + st.T → 1 ≤ st.H ∧ 1 ≤ st.T) := by
  induction h with
  | root => exact ⟨fun _ => rfl, fun h => by simp at h⟩
  | @step occ st occ1 st1 hp _ _ _ e1 e2 ih =>
    obtain ⟨a, b⟩ := ih
    by_cases hlt : st.H + st.T < 4
    · have hs := side_low (N := w.length) (occ := occ) hlt
      rw [hs] at e1 e2
      have a' := a (by omega)
      split_ifs at e1 e2 <;> omega
    · split_ifs at e1 e2 <;> omega

/-- one step of the search with the letter of `w` -/
theorem node_step (W : WalkFacts) {w : List Nat} {s s_out : Srch} {occ : _root_.Array Bool} {st : L42.St}
    {side d t r : Std.I32} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hτ : Lean42.Spec.TauOK w)
    (hI : NodeInv w s occ st) (hP : PathNode w occ st) (hge : st.H + st.T + 2 ≤ w.length)
    (hside : side = if sideAt w.length occ st = 0 then 0#i32 else 1#i32) (hd : d.val = (letterAt w occ st : Int))
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (w.length - st.H - st.T : Int))
    (hok : u2rs.search.Search.step_body s side d t r = ok s_out) :
    ∃ sc s4 s5 occ1 st1, NodeInv w sc occ1 st1 ∧ PathNode w occ1 st1 ∧ st1.H + st1.T = st.H + st.T + 1 ∧
      ChildOf s sc t d ∧ Recurse sc s4 t ∧
      (∃ au nx sv fchg, u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5) ∧
      (∃ au pv, u2rs.search.Search.step_prime_out s5 side au pv = ok s_out) := by
  have hlow := hP.low
  unfold letterAt at hd
  rcases side_01 hS hN hI.good hge with h0 | h1
  · rw [if_pos h0] at hside hd
    subst hside
    have hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.T := by
      intro h
      by_cases h2 : 2 ≤ st.H + st.T
      · exact (hlow.2 h2).2
      · exfalso; have := side_low (N := w.length) (occ := occ) (st := st) (by omega); omega
    obtain ⟨sc, s4, s5, occ1, st1, a, b, c, e, f, g, k⟩ := body_head W hS hN hτ hI hge hd ht hr hends hok
    exact ⟨sc, s4, s5, occ1, st1, a, .step hP hI.good hge a.good (by rw [if_pos h0]; exact b) (by rw [if_pos h0]; exact c),
      by omega, e, f, g, k⟩
  · have h0 : ¬ sideAt w.length occ st = 0 := by omega
    rw [if_neg h0] at hside hd
    subst hside
    have h1' : 1 ≤ st.H + st.T := by
      by_contra hc; have := side_low (N := w.length) (occ := occ) (st := st) (by omega); omega
    have hends : 2 ≤ st.H + 1 + st.T → 1 ≤ st.H := by
      intro h
      by_cases h2 : 2 ≤ st.H + st.T
      · exact (hlow.2 h2).1
      · have := hlow.1 (by omega); omega
    obtain ⟨sc, s4, s5, occ1, st1, a, b, c, e, f, g, k⟩ := body_tail W hS hN hτ hI hge hd h1' ht hr hends hok
    exact ⟨sc, s4, s5, occ1, st1, a, .step hP hI.good hge a.good (by rw [if_neg h0]; exact b) (by rw [if_neg h0]; exact c),
      by omega, e, f, g, k⟩

/-- `dfs` at a node of `w` above the leaves tries the children on the side `sideAt` -/
theorem dfs_side {w : List Nat} {s s_out : Srch} {occ : _root_.Array Bool} {st : L42.St}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hI : NodeInv w s occ st) (hP : PathNode w occ st)
    (hge : st.H + st.T + 2 ≤ w.length) (hok : u2rs.search.Search.dfs s = ok s_out) :
    ∃ t r : Std.I32, t.val = (st.H + st.T : Int) ∧ r.val = (w.length - st.H - st.T : Int) ∧
      u2rs.search.Search.dfs_from s (if sideAt w.length occ st = 0 then 0#i32 else 1#i32) t r 0#i32 = ok s_out := by
  have hc := hI.cfg
  rw [u2rs.search.Search.dfs] at hok
  obtain ⟨t, ht, hok⟩ := ok_bind_inv hok
  obtain ⟨r, hr, hok⟩ := ok_bind_inv hok
  have htv : t.val = (st.H + st.T : Int) := by rw [iadd_inv ht, hI.rel.hH, hI.rel.hT]
  have hrv : r.val = (w.length - st.H - st.T : Int) := by
    rw [isub_inv hr, htv, hI.rel.hN]; omega
  refine ⟨t, r, htv, hrv, ?_⟩
  have hr1 : ¬ r = 1#i32 := fun h => by rw [h] at hrv; have : (1#i32 : Std.I32).val = 1 := rfl; omega
  rw [if_neg hr1] at hok
  obtain ⟨side0, hside0, hok⟩ := ok_bind_inv hok
  rw [if_pos hc.adapt, hc.alt] at hok
  rw [hc.alt] at hside0
  have v4 : (4#i32 : Std.I32).val = 4 := rfl
  have h01 := side_01 hS hN hI.good hge
  by_cases ht4 : st.H + st.T < 4
  · have hlt : t < 4#i32 := by scalar_tac
    have hng : ¬ t ≥ 4#i32 := by scalar_tac
    rw [if_neg hng] at hok
    rw [if_pos hlt] at hside0
    have hs := side_low (N := w.length) (occ := occ) ht4
    have key : side0 = if sideAt w.length occ st = 0 then 0#i32 else 1#i32 := by
      obtain ⟨i, hi, hside0⟩ := ok_bind_inv hside0
      have hi' : t &&& 1#i32 = i := Aeneas.Std.Result.ok_injective hi
      subst hi'
      have ht_lit : t = 0#i32 ∨ t = 1#i32 ∨ t = 2#i32 ∨ t = 3#i32 := by
        rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 by omega) with h | h | h | h
        · exact Or.inl (IScalar.eq_of_val_eq h)
        · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
        · exact Or.inr (Or.inr (Or.inl (IScalar.eq_of_val_eq h)))
        · exact Or.inr (Or.inr (Or.inr (IScalar.eq_of_val_eq h)))
      rcases ht_lit with h | h | h | h <;> rw [h] at hside0 htv
      · rw [if_neg (by decide)] at hside0
        have e : (0#i32 : Std.I32).val = 0 := rfl
        rw [if_pos (by omega)]; exact (Aeneas.Std.Result.ok_injective hside0).symm
      · rw [if_pos (by decide)] at hside0
        have e : (1#i32 : Std.I32).val = 1 := rfl
        rw [if_neg (by omega)]; exact (Aeneas.Std.Result.ok_injective hside0).symm
      · rw [if_neg (by decide)] at hside0
        have e : (2#i32 : Std.I32).val = 2 := rfl
        rw [if_pos (by omega)]; exact (Aeneas.Std.Result.ok_injective hside0).symm
      · rw [if_pos (by decide)] at hside0
        have e : (3#i32 : Std.I32).val = 3 := rfl
        rw [if_neg (by omega)]; exact (Aeneas.Std.Result.ok_injective hside0).symm
    rw [← key]; exact hok
  · have hge4 : t ≥ 4#i32 := by scalar_tac
    have hge2 : t ≥ 2#i32 := by scalar_tac
    rw [if_pos hge4, if_pos hge2] at hok
    obtain ⟨c0, hc0, hok⟩ := ok_bind_inv hok
    obtain ⟨c1, hc1, hok⟩ := ok_bind_inv hok
    obtain ⟨hH1, hT1⟩ := hI.ends (by omega)
    have hrn : r.val.toNat = w.length - st.H - st.T := by omega
    have e0 := ok_post (count_children_L42 hI.rel hI.inv 0#i32 r (Or.inl rfl) (by omega) (by omega) (by omega) hH1 hT1) hc0
    have e1 := ok_post (count_children_L42 hI.rel hI.inv 1#i32 r (Or.inr rfl) (by omega) (by omega) (by omega) hH1 hT1) hc1
    simp only [hrn] at e0 e1
    have hsr : sideAt w.length occ st = L42.TreeL42.sideRule (st.H + st.T)
        ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ w.length st d (w.length - st.H - st.T))
        ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ w.length st d (w.length - st.H - st.T)) := rfl
    have e0' : c0.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ w.length st d (w.length - st.H - st.T) : Nat) : Int) := by
      simpa using e0
    have e1' : c1.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ w.length st d (w.length - st.H - st.T) : Nat) : Int) := by
      simpa using e1
    generalize ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ w.length st d (w.length - st.H - st.T)) = n0 at hsr e0'
    generalize ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ w.length st d (w.length - st.H - st.T)) = n1 at hsr e1'
    unfold L42.TreeL42.sideRule at hsr
    rw [if_neg ht4] at hsr
    have hnd : ¬ (n0 = 0 ∨ n1 = 0) := by
      intro h
      have hb : (n0 == 0 || n1 == 0) = true := by simpa using h
      rw [hb, if_pos rfl] at hsr; omega
    have hb : (n0 == 0 || n1 == 0) = false := by simpa using hnd
    rw [hb, if_neg (by decide)] at hsr
    have z0 : ¬ c0 = 0#i32 := fun h => by rw [h] at e0'; have : (0#i32 : Std.I32).val = 0 := rfl; omega
    have z1 : ¬ c1 = 0#i32 := fun h => by rw [h] at e1'; have : (0#i32 : Std.I32).val = 0 := rfl; omega
    rw [if_neg z0, if_neg z1] at hok
    obtain ⟨side1, hside1, hok⟩ := ok_bind_inv hok
    have key : side1 = if sideAt w.length occ st = 0 then 0#i32 else 1#i32 := by
      by_cases hlt : c1 < c0
      · rw [if_pos hlt] at hside1
        have : c1.val < c0.val := by scalar_tac
        rw [if_pos (by omega)] at hsr
        rw [if_neg (by omega)]; exact (Aeneas.Std.Result.ok_injective hside1).symm
      · rw [if_neg hlt] at hside1
        have : ¬ c1.val < c0.val := by scalar_tac
        rw [if_neg (by omega)] at hsr
        rw [if_pos hsr]; exact (Aeneas.Std.Result.ok_injective hside1).symm
    rw [← key]; exact hok

theorem vec_index_inv {α : Type} [Inhabited α] {v : alloc.vec.Vec α} {j : Std.Usize} {z : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v j = ok z) :
    j.val < v.val.length ∧ z = v.val[j.val]! := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i w hw
    have h' := Aeneas.Std.Result.ok_injective h
    subst h'
    obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hw
    exact ⟨hlt, by rw [gb _ _ hlt, he]⟩

/-- the child loop reaches the letter `dt`, in a state that is still a node of `w` -/
theorem from_visit (T : TreeFacts) {w : List Nat} {occ : _root_.Array Bool} {st : L42.St} {side t r dt : Std.I32}
    (hside : side = 0#i32 ∨ side = 1#i32) (hdt : dt.val < 6) (ht0 : 0 ≤ t.val) (ht1 : t.val < 58)
    (ht : t.val = (st.H + st.T : Int)) :
    ∀ n (s s_out : Srch) (d0 : Std.I32), (6 - d0.val).toNat ≤ n → d0.val ≤ dt.val → NodeInv w s occ st →
      (t.val < s.replay_len.val → s.replay.val[t.val.toNat]! = dt) →
      u2rs.search.Search.dfs_from s side t r d0 = ok s_out →
      ∃ s_pre s_post, NodeInv w s_pre occ st ∧ (DfsRestore s s_pre ∧ Log s s_pre) ∧
        u2rs.search.Search.step_body s_pre side dt t r = ok s_post ∧ (DfsRestore s_post s_out ∧ Log s_post s_out) := by
  intro n
  induction n with
  | zero => intro s s_out d0 h1 h2; omega
  | succ n ih =>
    intro s s_out d0 hn hle hI hrep hok
    rw [u2rs.search.Search.dfs_from] at hok
    have v6 : (6#i32 : Std.I32).val = 6 := rfl
    have v1 : (1#i32 : Std.I32).val = 1 := rfl
    rw [if_pos (by scalar_tac)] at hok
    have htn : t.val = s.nh.val + s.nt.val := by rw [ht, hI.rel.hH, hI.rel.hT]
    obtain ⟨s1, hs1, hok⟩ := ok_bind_inv hok
    obtain ⟨d1, hd1, hok⟩ := ok_bind_inv hok
    have hd1v := iadd_inv hd1
    by_cases heq : d0 = dt
    · subst heq
      have hb : u2rs.search.Search.step_body s side d0 t r = ok s1 := by
        by_cases hlt : t < s.replay_len
        · rw [if_pos hlt] at hs1
          obtain ⟨i, hi, hs1⟩ := ok_bind_inv hs1
          obtain ⟨i1, hi1, hs1⟩ := ok_bind_inv hs1
          have hi' : IScalar.hcast .Usize t = i := Aeneas.Std.Result.ok_injective hi
          rw [← hi'] at hi1
          have ev : (IScalar.hcast UScalarTy.Usize t).val = t.val.toNat := by
            have hs : lift (IScalar.hcast UScalarTy.Usize t) ⦃ r => r.val = t.val.toNat ⦄ := by step*; omega
            rw [lift] at hs; simpa [WP.spec_ok] using hs
          have e := (vec_index_inv hi1).2
          rw [ev, hrep (by scalar_tac)] at e
          rw [if_neg (by rw [e]; simp)] at hs1
          exact hs1
        · rw [if_neg hlt] at hs1; exact hs1
      have hR := T.body s side d0 t r s1 hside htn hI.nodeOk hI.cfg hI.gw hI.clean hI.tstOk hb
      have hg := T.gw s side d0 t r s1 hside htn hI.nodeOk hI.cfg hI.gw hI.clean hI.tstOk hb
      have hts : U2rs.Tau.TstAt s1 (s1.nh.val + s1.nt.val).toNat := by
        rw [hR.1.nh, hR.1.nt]
        exact hI.tstOk.congr hR.1.zr4 (hg.2.2 _ (by have := hI.nodeOk.nh0; have := hI.nodeOk.nt0; omega))
      exact ⟨s, s1, hI, ⟨DfsRestore.refl s, Log.refl s⟩, hb,
        T.from_ s1 side t r d1 s_out hside (by rw [hR.1.nh, hR.1.nt]; exact htn) (hI.nodeOk.restore hR.1)
          (by rw [hR.1.c]; exact hI.cfg) hg.1 (hI.clean.congr hR.1.cinf hR.1.cobl) hts hok⟩
    · have hne : d0.val ≠ dt.val := fun h => heq (IScalar.eq_of_val_eq h)
      have key : (DfsRestore s s1 ∧ Log s s1) ∧ NodeInv w s1 occ st := by
        have hbody : ∀ x, u2rs.search.Search.step_body s side d0 t r = ok x → (DfsRestore s x ∧ Log s x) ∧ NodeInv w x occ st := by
          intro x hx
          have hR := T.body s side d0 t r x hside htn hI.nodeOk hI.cfg hI.gw hI.clean hI.tstOk hx
          obtain ⟨g1, g2, g3⟩ := T.gw s side d0 t r x hside htn hI.nodeOk hI.cfg hI.gw hI.clean hI.tstOk hx
          have gp := T.plane s side d0 t r x hside htn hI.nodeOk hI.cfg hI.gw hI.clean hI.tstOk hx
          exact ⟨hR, hI.restore hR.1 gp g1 g2 g3 (U2rs.Ws.step_body_len hx)⟩
        by_cases hlt : t < s.replay_len
        · rw [if_pos hlt] at hs1
          obtain ⟨i, -, hs1⟩ := ok_bind_inv hs1
          obtain ⟨i1, -, hs1⟩ := ok_bind_inv hs1
          split at hs1
          · have := Aeneas.Std.Result.ok_injective hs1
            subst this; exact ⟨⟨DfsRestore.refl s, Log.refl s⟩, hI⟩
          · exact hbody _ hs1
        · rw [if_neg hlt] at hs1; exact hbody _ hs1
      obtain ⟨sp, sq, a, b, c, d⟩ := ih s1 s_out d1 (by omega) (by omega) key.2
        (by rw [key.1.1.replay_len, key.1.1.replay]; exact hrep) hok
      exact ⟨sp, sq, a, ⟨key.1.1.trans b.1, key.1.2.trans ⟨key.1.1.nh, key.1.1.nt⟩ b.2⟩, c, d⟩

/-- the replayed prefix agrees with the path of `w` -/
def RepOk (w : List Nat) (s : Srch) : Prop :=
  ∀ occ st, PathNode w occ st → st.H + st.T + 2 ≤ w.length → (st.H + st.T : Int) < s.replay_len.val →
    (s.replay.val[st.H + st.T]!).val = (letterAt w occ st : Int)

/-- `closing` at a node of `w` with one letter missing outputs `w` -/
def ClosingFinds (w : List Nat) : Prop :=
  ∀ s occ st s', NodeInv w s occ st → st.H + st.T + 1 = w.length →
    u2rs.search.Search.closing s = ok s' → wordInOut w s'

theorem exists_i32 (n : Nat) (h : n < 6) : ∃ d : Std.I32, d.val = (n : Int) := by
  rcases (show n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [⟨0#i32, rfl⟩, ⟨1#i32, rfl⟩, ⟨2#i32, rfl⟩, ⟨3#i32, rfl⟩, ⟨4#i32, rfl⟩, ⟨5#i32, rfl⟩]

/-- one level of the tree at a path node: the call for the letter of `w`, reached in a node state, and what follows it -/
theorem dfs_level (T : TreeFacts) (W : WalkFacts) {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%)
    (hτ : Lean42.Spec.TauOK w) {s s_out : Srch} {occ : _root_.Array Bool} {st : L42.St} (hI : NodeInv w s occ st)
    (hP : PathNode w occ st) (hge : st.H + st.T + 2 ≤ w.length) (hrep : RepOk w s)
    (hok : u2rs.search.Search.dfs s = ok s_out) :
    ∃ s_pre s_post sc s4 occ1 st1, ∃ t d : Std.I32, t.val = (st.H + st.T : Int) ∧ d.val = (letterAt w occ st : Int) ∧
      (DfsRestore s s_pre ∧ Log s s_pre) ∧ NodeInv w sc occ1 st1 ∧ PathNode w occ1 st1 ∧ st1.H + st1.T = st.H + st.T + 1 ∧
      ChildOf s_pre sc t d ∧ Recurse sc s4 t ∧ (Opts s4.c → s_post.out = s4.out ∧ s_post.collected = s4.collected) ∧
      (DfsRestore s_post s_out ∧ Log s_post s_out) := by
  obtain ⟨t, r, ht, hr, hfrom⟩ := dfs_side hS hN hI hP hge hok
  obtain ⟨dt, hdt⟩ := exists_i32 _ (letterAt_lt hS occ st)
  have hl := letterAt_lt hS occ st
  have hside : (if sideAt w.length occ st = 0 then (0#i32 : Std.I32) else 1#i32) = 0#i32 ∨
      (if sideAt w.length occ st = 0 then (0#i32 : Std.I32) else 1#i32) = 1#i32 := by
    split
    · exact Or.inl rfl
    · exact Or.inr rfl
  have v0 : (0#i32 : Std.I32).val = 0 := rfl
  obtain ⟨s_pre, s_post, hIp, hR1, hb, hR2⟩ := from_visit T (dt := dt) hside (by omega) (by omega) (by omega) (by omega) 6 s s_out 0#i32
    (by omega) (by omega) hI (by
      intro hlt
      apply IScalar.eq_of_val_eq
      rw [show t.val.toNat = st.H + st.T by omega, hrep occ st hP hge (by omega), hdt]) hfrom
  obtain ⟨sc, s4, s5, occ1, st1, a, b, c, e, f, g, k⟩ := node_step W hS hN hτ hIp hP hge rfl hdt ht hr hb
  exact ⟨s_pre, s_post, sc, s4, occ1, st1, t, dt, ht, hdt, hR1, a, b, c, e, f, fun _ => body_rest g k, hR2⟩

/-- **The Rust search outputs `w`** from any node of the path of `w`. -/
theorem dfs_finds (T : TreeFacts) (W : WalkFacts) {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%)
    (hτ : Lean42.Spec.TauOK w) (hC : ClosingFinds w) :
    ∀ f (s s_out : Srch) occ st, NodeInv w s occ st → PathNode w occ st → st.H + st.T + (f + 1) = w.length →
      s.collect_on = false → RepOk w s → u2rs.search.Search.dfs s = ok s_out → wordInOut w s_out := by
  intro f
  induction f with
  | zero =>
    intro s s_out occ st hI hP hlen hco hrep hok
    refine hC s occ st s_out hI (by omega) ?_
    rw [u2rs.search.Search.dfs] at hok
    obtain ⟨t, ht, hok⟩ := ok_bind_inv hok
    obtain ⟨r, hr, hok⟩ := ok_bind_inv hok
    have hrv : r.val = 1 := by
      rw [isub_inv hr, iadd_inv ht, hI.rel.hH, hI.rel.hT, hI.rel.hN]; omega
    rw [if_pos (IScalar.eq_of_val_eq (by rw [hrv]; rfl))] at hok
    exact hok
  | succ f ih =>
    intro s s_out occ st hI hP hlen hco hrep hok
    obtain ⟨s_pre, s_post, sc, s4, occ1, st1, t, d, ht, hd, hR1, a, b, c, e, g, k, hR2⟩ :=
      dfs_level T W hS hN hτ hI hP (by omega) hrep hok
    have hco' : sc.collect_on = false := by rw [e.collect_on, hR1.1.collect_on]; exact hco
    unfold Recurse at g
    rw [if_neg (by rw [hco']; simp)] at g
    have hw := ih sc s4 occ1 st1 a b (by omega) hco'
      (by unfold RepOk; rw [e.replay_len, e.replay, hR1.1.replay_len, hR1.1.replay]; exact hrep) g
    have hR4 := T.dfs sc s4 a.nodeOk a.cfg a.gw a.clean a.tstOk g
    obtain ⟨k1, -⟩ := k (by rw [hR4.c]; exact a.cfg)
    refine hR2.1.wordInOut ?_
    unfold wordInOut; rw [k1]; exact hw

end U2rs.Refine
