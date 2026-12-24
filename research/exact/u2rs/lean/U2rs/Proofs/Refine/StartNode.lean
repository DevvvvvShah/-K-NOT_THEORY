import U2rs.Proofs.Refine.Tree

/-! # `NodeInv` holds at the real start state

`Ready s`: a search object that `start` turns into the root node. `ready_new`: `Search::new` makes one from the
campaign options. `start_node`: after `start` the state is the root node of every surviving word. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the tables `allowed` and `cinf` as `Search::new` fills them -/
def Tables (allowed cinf : alloc.vec.Vec Std.U8) (n : Nat) : Prop :=
  ∀ p < n, (allowed.val[p]!).val = (if allowedR p = true then 1 else 0) ∧
    (cinf.val[p]!).val = (if allowedR p = true then 0 else 128)

structure Ready (s : Srch) : Prop where
  wsl : s.ws.val.length = 58
  cfg : Opts s.c
  occ_len : s.occ.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  cinf_len : s.cinf.val.length = 131072
  cobl_len : s.cobl.val.length = 131072
  cobl0 : ∀ p < 131072, s.cobl.val[p]! = 0#u16
  tables : Tables s.allowed s.cinf 131072
  /-- a used object is empty but for the origin -/
  occ : s.occ_clean = true → ∀ p < 131072, p ≠ 14368 → s.occ.val[p]! = 0#u8
  obs_len : s.obs.val.length = 224
  pend_len : s.pend.val.length = 58
  gw : GwReach s.gw
  wi : s.gw.wi_ok.val[0]! = false

theorem usize_hcast_i32 (m : Std.Usize) (hm : m.val < 2 ^ 31) : (UScalar.hcast IScalarTy.I32 m).val = (m.val : Int) := by
  rw [UScalar.hcast_val_eq]
  simp only [IScalarTy.numBits, Int.bmod]
  norm_num
  split_ifs <;> omega

theorem usucc_inv {p q : Std.Usize} (h : p + 1#usize = ok q) (hp : p.val < 131072) : q.val = p.val + 1 := by
  have hs : p + 1#usize ⦃ y => y.val = p.val + 1 ⦄ := by
    step; all_goals scalar_tac
  have := ok_post hs h
  exact this

theorem new_loop_spec (n : Std.Usize) (allowed cinf : alloc.vec.Vec Std.U8) (hn : n.val = 131072)
    (ha : allowed.val.length = n.val) (hc : cinf.val.length = n.val)
    {r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8}
    (h : u2rs.search.Search.new_loop n allowed cinf 0#usize = ok r) :
    r.1.val.length = n.val ∧ r.2.val.length = n.val ∧ Tables r.1 r.2 n.val := by
  unfold u2rs.search.Search.new_loop at h
  refine loop_ok_inv _
    (fun s => s.1.val.length = n.val ∧ s.2.1.val.length = n.val ∧ s.2.2.val ≤ n.val ∧
      Tables s.1 s.2.1 s.2.2.val)
    (fun r => r.1.val.length = n.val ∧ r.2.val.length = n.val ∧ Tables r.1 r.2 n.val)
    ?_ (allowed, cinf, 0#usize) r ⟨ha, hc, by simp, fun q hq => by simp at hq⟩ h
  rintro ⟨al, ci, p⟩ cf ⟨l1, l2, lp, ht⟩ hb
  dsimp only at l1 l2 lp ht hb
  unfold u2rs.search.Search.new_loop.body at hb
  by_cases hp : p < n
  · rw [if_pos hp] at hb
    have hpv : p.val < n.val := by scalar_tac
    obtain ⟨i1, hi1, hb⟩ := ok_bind_inv hb
    obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, hi2, hb⟩ := ok_bind_inv hb
    obtain ⟨y, hy, hb⟩ := ok_bind_inv hb
    obtain ⟨i3, hi3, hb⟩ := ok_bind_inv hb
    obtain ⟨z, hz, hb⟩ := ok_bind_inv hb
    obtain ⟨lg, hlg, hb⟩ := ok_bind_inv hb
    obtain ⟨i4, hi4, hb⟩ := ok_bind_inv hb
    obtain ⟨ib, hib, hb⟩ := ok_bind_inv hb
    obtain ⟨i5, hi5, hb⟩ := ok_bind_inv hb
    obtain ⟨p1, h1, hb⟩ := ok_bind_inv hb
    obtain ⟨i6, h6, hb⟩ := ok_bind_inv hb
    obtain ⟨i7, h7, hb⟩ := ok_bind_inv hb
    obtain ⟨p2, h2, hb⟩ := ok_bind_inv hb
    obtain ⟨p3, h3, hb⟩ := ok_bind_inv hb
    obtain ⟨_, _, e1⟩ := vec_index_mut_inv h1
    obtain ⟨_, _, e2⟩ := vec_index_mut_inv h2
    have ev : (UScalar.hcast IScalarTy.I32 p).val = (p.val : Int) := usize_hcast_i32 p (by omega)
    have q1 : UScalar.hcast IScalarTy.I32 p = i1 := Aeneas.Std.Result.ok_injective hi1
    have q2 : UScalar.hcast IScalarTy.I32 p = i2 := Aeneas.Std.Result.ok_injective hi2
    have q3 : UScalar.hcast IScalarTy.I32 p = i3 := Aeneas.Std.Result.ok_injective hi3
    have vx := ok_post (Geometry.cx_spec i1 (by rw [← q1]; omega)) hx
    have vy := ok_post (Geometry.cy_spec i2 (by rw [← q2]; omega)) hy
    have vz := ok_post (Geometry.cz_spec i3 (by rw [← q3]; omega) (by rw [← q3]; omega)) hz
    obtain ⟨vx, bx⟩ := vx
    obtain ⟨vy, by'⟩ := vy
    obtain ⟨vz, bz⟩ := vz
    rw [← q1, ev, Int.toNat_natCast] at vx
    rw [← q2, ev, Int.toNat_natCast] at vy
    rw [← q3, ev, Int.toNat_natCast] at vz
    have habs : ∀ {u v : Std.I32}, -32 ≤ u.val ∧ u.val ≤ 31 → core.num.I32.abs u = ok v → v.val = |u.val| :=
      by
      intro u v hu huv
      have := Geometry.abs_step u (by omega)
      rw [huv, WP.spec_ok] at this; exact this
    have g0 : ∀ u : Std.I32, (u > 0#i32) ↔ u.val > 0 := by intro u; constructor <;> intro h <;> scalar_tac
    have g1 : ∀ u : Std.I32, (u = 0#i32) ↔ u.val = 0 := by intro u; constructor <;> intro h <;> scalar_tac
    have g2 : ∀ u : Std.I32, (u ≤ 27#i32) ↔ u.val ≤ 27 := by intro u; constructor <;> intro h <;> scalar_tac
    have g3 : ∀ u : Std.I32, (u ≤ 24#i32) ↔ u.val ≤ 24 := by intro u; constructor <;> intro h <;> scalar_tac
    have a4 := habs bx hi4
    have elg : lg = decide (L42.cz p.val > 0 ∨ (L42.cz p.val = 0 ∧ (L42.cy p.val > 0 ∨ (L42.cy p.val = 0 ∧ L42.cx p.val > 0)))) := by
      rw [← vx, ← vy, ← vz]
      simp only [g0, g1] at hlg
      split_ifs at hlg <;> have hlg := Aeneas.Std.Result.ok_injective hlg <;> rw [← hlg] <;> symm <;>
        simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide] <;> omega
    have eib : ib = decide ((L42.cx p.val).natAbs ≤ 27 ∧ (L42.cy p.val).natAbs ≤ 27 ∧ L42.cz p.val ≤ 24) := by
      rw [← vx, ← vy, ← vz]
      simp only [g2, g3, a4] at hib
      have ex : |x.val| = (x.val.natAbs : Int) := Int.abs_eq_natAbs _
      have ey : |y.val| = (y.val.natAbs : Int) := Int.abs_eq_natAbs _
      rw [ex] at hib
      by_cases c1 : ((x.val.natAbs : Int) ≤ 27)
      · rw [if_pos c1] at hib
        obtain ⟨i8, hi8, hib⟩ := ok_bind_inv hib
        rw [habs by' hi8, ey] at hib
        split_ifs at hib <;> have hib := Aeneas.Std.Result.ok_injective hib <;> rw [← hib] <;> symm <;>
          simp only [decide_eq_true_eq, decide_eq_false_iff_not, decide_eq_decide] <;> omega
      · rw [if_neg c1] at hib
        have hib := Aeneas.Std.Result.ok_injective hib
        rw [← hib]; symm; simp only [decide_eq_false_iff_not]; omega
    have eal : (lg && ib) = allowedR p.val := by
      rw [elg, eib]; unfold allowedR L42.NS
      rw [Bool.eq_iff_iff]
      simp only [Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq]
      constructor <;> intro h <;> (try constructor) <;> omega
    have e5 : i5 = if allowedR p.val = true then 1#u8 else 0#u8 := by
      rw [← eal]
      cases lg <;> cases ib <;> simp at hi5 ⊢ <;> exact hi5.symm
    have h' := Aeneas.Std.Result.ok_injective hb
    rw [← h']
    dsimp only
    have e6 : i6 = i5 := by
      have := (vec_index_inv h6).2
      rw [e1, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by omega), if_pos rfl] at this; exact this
    have h3v : p3.val = p.val + 1 := usucc_inv h3 (by omega)
    refine ⟨by rw [e1, alloc.vec.Vec.set_val_eq, List.length_set]; exact l1,
      by rw [e2, alloc.vec.Vec.set_val_eq, List.length_set]; exact l2, by omega, ?_⟩
    intro q hq
    rw [e1, e2, alloc.vec.Vec.set_val_eq, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by omega),
      gsetv _ _ _ _ (by omega)]
    by_cases hqp : q = p.val
    · rw [if_pos hqp, if_pos hqp, hqp]
      rw [e6, e5] at h7
      rw [e5]
      cases hal : allowedR p.val <;> rw [hal] at h7 <;> simp at h7 ⊢ <;> rw [← h7] <;> decide
    · rw [if_neg hqp, if_neg hqp]
      exact ht q (by omega)
  · rw [if_neg hp] at hb
    have h' := Aeneas.Std.Result.ok_injective hb
    subst h'
    have : p.val = n.val := by scalar_tac
    exact ⟨l1, l2, this ▸ ht⟩

theorem fe_len {α : Type} (cl : core.clone.Clone α) (x : α) (n : Std.Usize) (v : alloc.vec.Vec α)
    (hcl : cl.clone x = ok x) (h : alloc.vec.from_elem_global cl x n = ok v) : v.val.length = n.val :=
  (ok_post (alloc.vec.from_elem_global_spec cl x n hcl) h).2

theorem i32_clone (x : Std.I32) : core.clone.CloneI32.clone x = ok x := rfl

theorem arr_clone {N : Std.Usize} (a : Std.Array Std.I32 N) :
    (core.clone.CloneArray N core.clone.CloneI32).clone a = ok a := by
  obtain ⟨a', h, e⟩ := wp_spec_to_exists (core.array.CloneArray.clone_spec core.clone.CloneI32 a (fun x _ => rfl))
  show core.array.CloneArray.clone core.clone.CloneI32 a = ok a
  rw [h, ← e]

theorem arr_clone64 {N : Std.Usize} (a : Std.Array Std.U64 N) :
    core.array.CloneArray.clone core.clone.CloneU64 a = ok a := by
  obtain ⟨a', h, e⟩ := wp_spec_to_exists (core.array.CloneArray.clone_spec core.clone.CloneU64 a (fun x _ => rfl))
  rw [h, ← e]

theorem ob_clone (o : u2rs.search.Ob) : u2rs.search.Ob.Insts.CoreCloneClone.clone o = ok o := by
  show u2rs.search.Ob.Insts.CoreCloneClone.clone o = ok o
  unfold u2rs.search.Ob.Insts.CoreCloneClone.clone
  have h1 := arr_clone o.c1
  have h2 := arr_clone64 o.cm
  have h3 := arr_clone o.site
  change core.array.CloneArray.clone core.clone.CloneI32 o.c1 = ok o.c1 at h1
  change core.array.CloneArray.clone core.clone.CloneI32 o.site = ok o.site at h3
  simp only [core.clone.impls.CloneUsize.clone, lift, h1, h2, h3]
  exact (bind_tc_ok _ _).trans ((bind_tc_ok _ _).trans ((bind_tc_ok _ _).trans (bind_tc_ok _ _)))

theorem gw_new_wi {g : u2rs.gw3.Gw} (h : u2rs.gw3.Gw.new = ok g) : g.wi_ok.val[0]! = false := by
  unfold u2rs.gw3.Gw.new at h
  iterate 12 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
  have h' := Aeneas.Std.Result.ok_injective h
  rw [← h']
  simp [Std.Array.repeat]

set_option maxHeartbeats 1000000 in
/-- `Search::new` with the campaign options makes a ready object -/
theorem ready_new {c : u2rs.cfg.Cfg} {s : Srch} (hc : Opts c) (h : u2rs.search.Search.new c = ok s) : Ready s ∧ s.c = c := by
  unfold u2rs.search.Search.new at h
  obtain ⟨n, hn, h⟩ := ok_bind_inv h
  obtain ⟨al, hal, h⟩ := ok_bind_inv h
  obtain ⟨ci, hci, h⟩ := ok_bind_inv h
  obtain ⟨⟨al1, ci1⟩, hl, h⟩ := ok_bind_inv h
  obtain ⟨c1, hcl, h⟩ := ok_bind_inv h
  obtain ⟨v, hv, h⟩ := ok_bind_inv h
  obtain ⟨vcb, hvcb, h⟩ := ok_bind_inv h
  obtain ⟨o, ho, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨v1, hv1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  obtain ⟨v2, hv2, h⟩ := ok_bind_inv h
  obtain ⟨v3, hv3, h⟩ := ok_bind_inv h
  obtain ⟨st, -, h⟩ := ok_bind_inv h
  obtain ⟨r, -, h⟩ := ok_bind_inv h
  obtain ⟨g, hg, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  have hnv : n.val = 131072 := by
    have hs : u2rs.cfg.NS ⦃ r => r.val = 131072 ⦄ := by unfold u2rs.cfg.NS; step*
    have := ok_post hs hn
    exact this
  have hcc : c1 = c := by
    have : u2rs.cfg.Cfg.Insts.CoreCloneClone.clone c = ok c := by
      simp only [u2rs.cfg.Cfg.Insts.CoreCloneClone.clone, core.clone.impls.CloneI32.clone,
        core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone, lift, bind_ok]
    rw [this] at hcl
    exact (Aeneas.Std.Result.ok_injective hcl).symm
  obtain ⟨t1, t2, t3⟩ := new_loop_spec n al ci hnv (fe_len _ _ _ _ rfl hal) (fe_len _ _ _ _ rfl hci) hl
  have hi1v : i1.val = 224 := by
    have hs : u2rs.cfg.PW ⦃ r => r.val = 224 ⦄ := by unfold u2rs.cfg.PW u2rs.cfg.MAXN; step*
    have := ok_post hs hi1
    exact this
  have hi2v : i2.val = 58 := by
    have hs : u2rs.search.XN ⦃ r => r.val = 58 ⦄ := by unfold u2rs.search.XN u2rs.cfg.MAXN; step*
    have := ok_post hs hi2
    exact this
  dsimp only at t1 t2 t3
  rw [← h']
  refine ⟨?_, hcc⟩
  exact {
    wsl := by show v3.val.length = _; rw [fe_len _ _ _ _ (arr_clone _) hv3, hi2v]
    cfg := by show Opts c1; rw [hcc]; exact hc
    occ_len := by show v.val.length = _; rw [fe_len _ _ _ _ rfl hv, hnv]
    allowed_len := by show al1.val.length = _; omega
    cinf_len := by show ci1.val.length = _; omega
    cobl_len := by show vcb.val.length = _; rw [fe_len _ _ _ _ rfl hvcb, hnv]
    cobl0 := by
      intro p hp
      show vcb.val[p]! = _
      have e : vcb.val = List.replicate n.val 0#u16 :=
        (ok_post (alloc.vec.from_elem_global_spec core.clone.CloneU16 _ n rfl) hvcb).1
      rw [e, List.getElem!_eq_getElem?_getD, List.getElem?_replicate, if_pos (by omega)]; rfl
    tables := by show Tables al1 ci1 _; rw [← hnv]; exact t3
    occ := fun h => Bool.noConfusion (show false = true from h)
    obs_len := by show v1.val.length = _; rw [fe_len _ _ _ _ (ob_clone o) hv1, hi1v]
    pend_len := by show v2.val.length = _; rw [fe_len _ _ _ _ (arr_clone _) hv2, hi2v]
    gw := GwReach.new hg
    wi := by show g.wi_ok.val[0]! = false; exact gw_new_wi hg }

/-- the loop of `start` clears `cdef` -/
theorem start_loop_cdef {a a1 a2 : Std.Array Std.I32 3#usize} {a3 a4 a5 a6 a7 a8 a9 r}
    (h : u2rs.search.Search.start_loop a a1 a2 a3 a4 a5 a6 a7 a8 a9 0#usize = ok r) :
    ∀ j < 3, (r.2.2.2.2.2.2.1.val[j]!).val = 0 := by
  unfold u2rs.search.Search.start_loop at h
  refine loop_ok_inv _
    (fun s => s.2.2.2.2.2.2.2.2.2.2.val ≤ 3 ∧ ∀ j < s.2.2.2.2.2.2.2.2.2.2.val, (s.2.2.2.2.2.2.1.val[j]!).val = 0)
    (fun r => ∀ j < 3, (r.2.2.2.2.2.2.1.val[j]!).val = 0) ?_ _ r ⟨by simp, fun j hj => by simp at hj⟩ h
  rintro ⟨b, b1, b2, b3, b4, b5, b6, b7, b8, b9, i⟩ cf ⟨hi, hinv⟩ hb
  dsimp only at hi hinv hb
  unfold u2rs.search.Search.start_loop.body at hb
  by_cases hlt : i < 3#usize
  · rw [if_pos hlt] at hb
    have hiv : i.val < 3 := by scalar_tac
    obtain ⟨c0, -, hb⟩ := ok_bind_inv hb
    obtain ⟨n, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c1, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c2, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c3, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c4, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c5, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c6, -, hb⟩ := ok_bind_inv hb
    obtain ⟨d6, h6, hb⟩ := ok_bind_inv hb
    obtain ⟨c8, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c9, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i', hi', hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have v : i'.val = i.val + 1 := usucc_inv hi' (by omega)
    refine ⟨by omega, fun j hj => ?_⟩
    rw [(arr_update_inv h6).2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    split
    · rfl
    · exact hinv j (by omega)
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    have : 3 ≤ i.val := by scalar_tac
    exact fun j hj => hinv j (by omega)

/-- the loop of `start` clears `cnt` and sets `fa`, `la` to `NONE` -/
theorem start_loop_spec {a a1 a2 : Std.Array Std.I32 3#usize} {a3 a4 a5 a6 a7 a8 a9 r}
    (h : u2rs.search.Search.start_loop a a1 a2 a3 a4 a5 a6 a7 a8 a9 0#usize = ok r) :
    ∀ j < 3, (r.1.val[j]!).val = 0 ∧ (r.2.1.val[j]!).val = 1048576 ∧ (r.2.2.1.val[j]!).val = 1048576 := by
  unfold u2rs.search.Search.start_loop at h
  refine loop_ok_inv _
    (fun s => s.2.2.2.2.2.2.2.2.2.2.val ≤ 3 ∧ ∀ j < s.2.2.2.2.2.2.2.2.2.2.val, (s.1.val[j]!).val = 0 ∧
      (s.2.1.val[j]!).val = 1048576 ∧ (s.2.2.1.val[j]!).val = 1048576)
    (fun r => ∀ j < 3, (r.1.val[j]!).val = 0 ∧ (r.2.1.val[j]!).val = 1048576 ∧ (r.2.2.1.val[j]!).val = 1048576)
    ?_ _ r ⟨by simp, fun j hj => by simp at hj⟩ h
  rintro ⟨b, b1, b2, b3, b4, b5, b6, b7, b8, b9, i⟩ cf ⟨hi, hinv⟩ hb
  dsimp only at hi hinv hb
  unfold u2rs.search.Search.start_loop.body at hb
  by_cases hlt : i < 3#usize
  · rw [if_pos hlt] at hb
    have hiv : i.val < 3 := by scalar_tac
    obtain ⟨c, hc, hb⟩ := ok_bind_inv hb
    obtain ⟨n, hn, hb⟩ := ok_bind_inv hb
    obtain ⟨c1, hc1, hb⟩ := ok_bind_inv hb
    obtain ⟨c2, hc2, hb⟩ := ok_bind_inv hb
    obtain ⟨c3, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c4, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c5, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c6, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c7, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c8, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c9, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, hi2, hb⟩ := ok_bind_inv hb
    have h' := Aeneas.Std.Result.ok_injective hb
    rw [← h']
    dsimp only
    have hi2v := usucc_inv hi2 (by omega)
    have hN := NONE_inv hn
    have e0 := (arr_update_inv hc).2
    have e1 := (arr_update_inv hc1).2
    have e2 := (arr_update_inv hc2).2
    refine ⟨by omega, fun j hj => ?_⟩
    rw [e0, e1, e2, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
      gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega)]
    by_cases hji : j = i.val
    · rw [if_pos hji, if_pos hji, if_pos hji]; exact ⟨rfl, hN, hN⟩
    · rw [if_neg hji, if_neg hji, if_neg hji]; exact hinv j (by omega)
  · rw [if_neg hlt] at hb
    have h' := Aeneas.Std.Result.ok_injective hb
    rw [← h']
    dsimp only
    intro j hj
    exact hinv j (by scalar_tac)

/-- the occupancy after `start`: only the origin is set -/
theorem start_occ {s : Srch} {v : alloc.vec.Vec Std.U8} {b : Bool} {x} {f : Std.U8 → alloc.vec.Vec Std.U8} {i2 : Std.I32}
    (hr : Ready s)
    (hv : (if s.occ_clean = true then (do
        let i ← u2rs.cfg.ORG
        let i1 ← lift (IScalar.hcast .Usize i)
        let (_, index_mut_back) ←
          alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) s.occ i1
        let v1 := index_mut_back 0#u8
        ok (v1, s.occ_clean))
      else (do
        let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s.occ)
        let s1 ← core.slice.Slice.fill core.clone.CloneU8 s 0#u8
        let v1 := deref_mut_back s1
        ok (v1, true))) = ok (v, b)) (horg : u2rs.cfg.ORG = ok i2)
    (hm : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v (IScalar.hcast .Usize i2) = ok (x, f)) :
    b = true ∧ (f 1#u8).val.length = 131072 ∧
      ∀ p < 131072, (f 1#u8).val[p]! = if p = 14368 then 1#u8 else 0#u8 := by
  have o2 : i2.val = 14368 := by
    have hs : u2rs.cfg.ORG ⦃ r => r.val = 14368 ⦄ := by unfold u2rs.cfg.ORG; step*
    have := ok_post hs horg
    exact this
  have o3 : (IScalar.hcast UScalarTy.Usize i2).val = 14368 := by
    have hs : lift (IScalar.hcast UScalarTy.Usize i2) ⦃ r => r.val = i2.val.toNat ⦄ := by step*
    rw [lift, WP.spec_ok] at hs; rw [hs, o2]; rfl
  obtain ⟨-, -, e⟩ := vec_index_mut_inv hm
  replace e : ∀ z, f z = v.set (IScalar.hcast .Usize i2) z := fun z => by rw [← e]
  have key : b = true ∧ v.val.length = 131072 ∧ ∀ p < 131072, p ≠ 14368 → v.val[p]! = 0#u8 := by
    by_cases hc : s.occ_clean = true
    · rw [if_pos hc] at hv
      obtain ⟨i, hi, hv⟩ := ok_bind_inv hv
      obtain ⟨i1, hi1, hv⟩ := ok_bind_inv hv
      obtain ⟨⟨y, g⟩, hg, hv⟩ := ok_bind_inv hv
      have hv' := Aeneas.Std.Result.ok_injective hv
      rw [Prod.mk.injEq] at hv'
      obtain ⟨-, -, e'⟩ := vec_index_mut_inv hg
      replace e' : ∀ z, g z = s.occ.set i1 z := fun z => by rw [← e']
      have hii : i = i2 := Aeneas.Std.Result.ok_injective (hi.symm.trans horg)
      have hi1' : IScalar.hcast .Usize i = i1 := Aeneas.Std.Result.ok_injective hi1
      refine ⟨by rw [← hv'.2]; exact hc, ?_, fun p hp hne => ?_⟩
      · rw [← hv'.1, e', alloc.vec.Vec.set_val_eq, List.length_set]; exact hr.occ_len
      · rw [← hv'.1, e', alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by rw [hr.occ_len, ← hi1', hii, o3]; decide),
          if_neg (by rw [← hi1', hii, o3]; exact hne)]
        exact hr.occ hc p hp hne
    · rw [if_neg hc] at hv
      simp only [lift, alloc.vec.Vec.deref_mut] at hv
      obtain ⟨⟨sl, back⟩, hsl, hv⟩ := ok_bind_inv hv
      have hsl' := Aeneas.Std.Result.ok_injective hsl
      rw [Prod.mk.injEq] at hsl'
      obtain ⟨s1, hs1, hv⟩ := ok_bind_inv hv
      have hv' := Aeneas.Std.Result.ok_injective hv
      rw [Prod.mk.injEq] at hv'
      have hsp := core.slice.Slice.fill.spec core.clone.CloneU8 sl 0#u8
        (by simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone])
      rw [hs1, WP.spec_ok] at hsp
      have hl : sl.val.length = 131072 := by rw [← hsl'.1]; exact hr.occ_len
      have hvv : v.val = List.replicate 131072 0#u8 := by
        rw [← hv'.1, ← hsl'.2]
        show s1.val = _
        rw [hsp.2]; exact congrArg (fun n => List.replicate n 0#u8) hl
      refine ⟨hv'.2.symm, by rw [hvv, List.length_replicate], fun p hp _ => ?_⟩
      rw [hvv, gb _ _ (by rw [List.length_replicate]; exact hp), List.getElem_replicate]
  obtain ⟨k1, k2, k3⟩ := key
  refine ⟨k1, by rw [e, alloc.vec.Vec.set_val_eq, List.length_set]; exact k2, fun p hp => ?_⟩
  rw [e, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by omega), o3]
  split
  · rfl
  · exact k3 p hp (by assumption)

set_option maxHeartbeats 1000000 in
/-- after `start` a ready object is the root node of every surviving word -/
theorem start_node {w : List Nat} {s s' : Srch} (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hNc : (w.length : Int) = s.c.n.val) (hr : Ready s)
    (hw : WordHyps s.c w) (h : u2rs.search.Search.start s = ok s') :
    NodeInv w s' ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
      ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩ ∧
    s'.collect_on = false ∧ s'.replay_len.val = 0 ∧ s'.out = s.out ∧ s'.occ_clean = true ∧ s'.collected = s.collected := by
  have h0 := h
  unfold u2rs.search.Search.start at h
  obtain ⟨⟨v, b⟩, hv, h⟩ := ok_bind_inv h
  obtain ⟨a, ha, h⟩ := ok_bind_inv h
  obtain ⟨a1, -, h⟩ := ok_bind_inv h
  obtain ⟨a2, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨a3, a4, a5, a6, a7, a8, a9, a10, a11, a12⟩, hl, h⟩ := ok_bind_inv h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  obtain ⟨a15, ha15, h⟩ := ok_bind_inv h
  obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
  obtain ⟨⟨x, f⟩, hm, h⟩ := ok_bind_inv h
  obtain ⟨v1, -, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  have hl' := start_loop_spec hl
  dsimp only at hl'
  have hi3' : IScalar.hcast .Usize i2 = i3 := Aeneas.Std.Result.ok_injective hi3
  rw [← hi3'] at hm
  obtain ⟨hb, hol, hocc⟩ := start_occ hr hv hi2 hm
  have o1 : i.val = 60 := OFS_inv hi
  have o2 : i2.val = 14368 := by
    have hs : u2rs.cfg.ORG ⦃ r => r.val = 14368 ⦄ := by unfold u2rs.cfg.ORG; step*
    have := ok_post hs hi2
    exact this
  have hi1' : IScalar.hcast .Usize i = i1 := Aeneas.Std.Result.ok_injective hi1
  have hi1v : i1.val = 60 := by
    have hs : lift (IScalar.hcast UScalarTy.Usize i) ⦃ r => r.val = i.val.toNat ⦄ := by step*
    rw [lift, WP.spec_ok] at hs; rw [← hi1', hs, o1]; rfl
  have epb : a15.val[60]!.val = 14368 := by
    rw [(arr_update_inv ha15).2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos hi1v.symm]; exact o2
  have ea : a.val[0]!.val = 0 := by
    rw [(arr_update_inv ha).2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp), if_pos (by rfl)]; rfl
  have hG := L42.SP.good_root hS (show w.length ≤ maxN% by omega)
  have org : L42.ORG = 14368 := by decide
  have aorg : allowedR 14368 = false := by decide
  have hRel : Rel s' ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
      ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩ w.length := by
    rw [← h']
    exact {
      hN := hNc.symm
      hH := rfl, hT := rfl, hHT := by simp
      hp_len := rfl, tp_len := rfl, hd_len := rfl, td_len := rfl
      hd_small := by simp
      td_small := by simp
      hp := by intro k hk; obtain rfl : k = 0 := by simpa using hk
               show a15.val[60]!.val = _; rw [epb]; rfl
      tp := by intro k hk; obtain rfl : k = 0 := by simpa using hk
               show a15.val[60]!.val = _; rw [epb]; rfl
      hd := by intro k hk; simp at hk
      td := by intro k h1 hk; have : k ≤ 0 := hk; omega
      cx := (hl' 0 (by decide)).1
      cy := (hl' 1 (by decide)).1
      cz := (hl' 2 (by decide)).1
      occR := by
        intro p hp
        show ((f 1#u8).val[p]!).val ≠ 0 ↔ _
        rw [hocc p hp, getD_set _ _ _ (by rw [_root_.Array.size_replicate]; decide), org]
        by_cases hpo : p = 14368
        · simp [hpo]
        · rw [if_neg hpo, if_neg hpo]
          simp [_root_.Array.getD]
      alw := by
        intro p hp
        show (s.allowed.val[p]!).val ≠ 0 ↔ _
        rw [(hr.tables p hp).1]
        cases allowedR p <;> simp
      cinfR := by
        intro p hp
        show ((s.cinf.val[p]!).val &&& 128) ≠ 0 ↔ (((f 1#u8).val[p]!).val ≠ 0 ∨ (s.allowed.val[p]!).val = 0)
        rw [(hr.tables p hp).1, (hr.tables p hp).2, hocc p hp]
        by_cases hpo : p = 14368
        · subst hpo; simp [aorg]
        · rw [if_neg hpo]
          cases allowedR p <;> simp }
  have hf : s'.c = s.c ∧ s'.allowed = s.allowed ∧ s'.cinf = s.cinf ∧ s'.obs = s.obs ∧ s'.pend = s.pend ∧ s'.gw = s.gw ∧
      s'.occ = f 1#u8 ∧ s'.fa = a4 ∧ s'.la = a5 ∧ s'.nobs = 0#usize ∧ s'.npend = a ∧ s'.rayidx = (-1)#i32 ∧
      s'.cobl = s.cobl ∧ s'.zr4 = 0#i32 := by
    rw [← h']; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, fc, fz⟩ := hf
  refine ⟨?_, by rw [← h'], by rw [← h']; rfl, by rw [← h'], by rw [← h']; exact hb, by rw [← h']⟩
  exact {
    good := hG
    rel := hRel
    inv := inv_of_good hS hN hG hRel (by rw [f7]; exact hol) (by rw [f3]; exact hr.cinf_len)
      (by rw [f2]; exact hr.allowed_len) (by rw [f10]; decide)
    tinv := by
      refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, by simp, by simp, fun h => by simp at h⟩
    oinv := U2rsLeaf.init_OInv
    la := by
      intro A hA; left
      rw [f9]; exact ⟨(hl' A hA).2.2, fun p hp => by simp at hp⟩
    fa := by
      intro A hA; left
      rw [f8]; exact ⟨(hl' A hA).2.1, fun p hp => by simp at hp⟩
    cfg := by rw [f1]; exact hr.cfg
    wsl := by rw [show s'.ws = s.ws by rw [← h']]; exact hr.wsl
    plane := by
      refine ⟨fun _ q hq => ?_, fun hp => ?_⟩
      · rw [show s'.cdef = a9 by rw [← h']]
        exact le_of_eq (start_loop_cdef hl q hq)
      · exact U2rs.Plane.planeInv_root (hw.prime (by rwa [f1] at hp)) h0 hRel.hH hRel.hT (by rw [← h']; exact epb)
    word := by rw [f1]; exact hw
    clean := by
      refine ⟨by rw [f3]; exact hr.cinf_len, fun p hp => ?_, by rw [fc]; exact hr.cobl_len,
        by rw [fc]; exact hr.cobl0⟩
      rw [f3, (hr.tables p hp).2]; split <;> decide
    obs_len := by rw [f4]; exact hr.obs_len
    pend_len := by rw [f5]; exact hr.pend_len
    nobs := by rw [f10]; decide
    npend := by rw [f11]; show (a.val[0]!).val ≤ 224; rw [ea]; decide
    pend := by rw [f11]; intro k hk; change k < (a.val[0]!).val at hk; rw [ea] at hk; omega
    lt := by rw [f11]; intro k hk; change k < (a.val[0]!).val at hk; rw [ea] at hk; omega
    nodup := U2rsLeaf.init_PendNodup
    ray := ⟨Or.inl (by rw [f12]; decide), fun h => absurd h (by rw [f12]; decide), fun h => absurd h (by rw [f12]; decide)⟩
    tst := U2rs.Tau.TstAt.zero fz
    gw := by rw [f6]; exact hr.gw
    wi := by intro h; rw [f6] at h; change s.gw.wi_ok.val[0]! = true at h; rw [hr.wi] at h; exact absurd h (by decide)
    ends := fun h => by simp at h }

end U2rs.Refine
