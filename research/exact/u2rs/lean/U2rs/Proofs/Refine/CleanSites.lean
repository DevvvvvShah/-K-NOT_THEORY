import U2rs.Proofs.Refine.CleanGen
import U2rs.Proofs.Refine.OnlyGen
import U2rs.Proofs.Refine.Rows2
import U2rs.Proofs.WalkDfs.Gwalk3
import U2rs.Proofs.Refine.Node

/-! # `gwalk3` gives `cinf` and `cobl` back

`gw_sites` is the only function of the walk that writes `cobl`: it sets obligation bits and lists the cells in `w_cl`;
`gwalk3` zeroes `cobl` (and clears the low bits of `cinf`, which the walk never sets) at the listed cells at the end. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

namespace U2rs.Refine

theorem ok_post' {α : Type} {e : Result α} {P : α → Prop} {r : α} (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs; simpa [WP.spec_ok] using hs

theorem uadd_one {p q : Std.Usize} (h : p + 1#usize = ok q) (hp : p.val < 131072) : q.val = p.val + 1 := by
  have hs : p + 1#usize ⦃ y => y.val = p.val + 1 ⦄ := by
    step; all_goals scalar_tac
  have := ok_post' hs h
  exact this

end U2rs.Refine

namespace U2rs.Clean
open U2rs.Main

/-- `cobl` = `v` differs from the clean `cobl0` only at the cells listed in `cl[0 .. n)` -/
def Track (cobl0 v : alloc.vec.Vec Std.U16) (cl : Std.Array Std.I32 64#usize) (n : Std.Usize) : Prop :=
  v.val.length = cobl0.val.length ∧ n.val ≤ 64 ∧
  (∀ t < n.val, 0 ≤ (cl.val[t]!).val ∧ (cl.val[t]!).val.toNat < cobl0.val.length) ∧
  (∀ p < cobl0.val.length, v.val[p]! ≠ cobl0.val[p]! → ∃ t < n.val, (cl.val[t]!).val = (p : Int))

theorem track_add {cobl0 v v' : alloc.vec.Vec Std.U16} {cl cl' : Std.Array Std.I32 64#usize} {n n' : Std.Usize}
    {x : Std.U16} {c : Std.I32} (h : Track cobl0 v cl n)
    (hc0 : 0 ≤ c.val) (hc1 : c.val.toNat < v.val.length) (hv : v'.val = v.val.set c.val.toNat x)
    (hn : n.val < 64) (hcl : cl'.val = cl.val.set n.val c) (hn' : n'.val = n.val + 1) : Track cobl0 v' cl' n' := by
  obtain ⟨h1, h2, h3, h5⟩ := h
  have hlc : cl.val.length = 64 := by simp
  refine ⟨by rw [hv, List.length_set]; exact h1, by omega, ?_, ?_⟩
  · intro t ht
    rw [hcl, gsetv _ _ _ _ (by omega)]
    split
    · exact ⟨hc0, by omega⟩
    · exact h3 t (by omega)
  · intro p hp hne
    rw [hv, gsetv _ _ _ _ hc1] at hne
    by_cases hpc : p = c.val.toNat
    · refine ⟨n.val, by omega, ?_⟩
      rw [hcl, gsetv _ _ _ _ (by omega), if_pos rfl]; omega
    · rw [if_neg hpc] at hne
      obtain ⟨t, ht, e⟩ := h5 p hp hne
      refine ⟨t, by omega, ?_⟩
      rw [hcl, gsetv _ _ _ _ (by omega), if_neg (by omega)]; exact e

theorem sites_track {cobl0 : alloc.vec.Vec Std.U16} (hlen : cobl0.val.length = 131072) {s s' : Srch} {m kk : Std.Usize}
    {used : Std.U64} (h : Track cobl0 s.cobl s.gw.w_cl s.gw.w_ncl)
    (hs : gw3.Search.gw_sites s m kk used = ok s') :
    s'.cinf = s.cinf ∧ Track cobl0 s'.cobl s'.gw.w_cl s'.gw.w_ncl := by
  unfold gw3.Search.gw_sites at hs
  obtain ⟨⟨v, i, a, a1, a2, a3, a4, a5, a6, i1, map1⟩, hl, hs⟩ := ok_bind_inv hs
  obtain ⟨a7, -, hs⟩ := ok_bind_inv hs
  rw [← Aeneas.Std.Result.ok_injective hs]
  refine ⟨rfl, ?_⟩
  show Track cobl0 v a6 i1
  clear hs
  unfold gw3.Search.gw_sites_loop0 at hl
  refine loop_ok_inv _ (fun x => Track cobl0 x.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1)
    (fun r => Track cobl0 r.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.1) ?_ _
    (v, i, a, a1, a2, a3, a4, a5, a6, i1, map1) h hl
  clear hl
  rintro ⟨v15, i33, a42, a43, a44, a45, a46, a47, a48, i34, map, i35⟩ cf hinv hb
  dsimp only at hinv hb
  unfold gw3.Search.gw_sites_loop0.body at hb
  split at hb
  · obtain ⟨i36, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i37, -, hb⟩ := ok_bind_inv hb
    split at hb
    · obtain ⟨c1, hc1, hb⟩ := ok_bind_inv hb
      obtain ⟨s2, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a49, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i38, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i39, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i40, -, hb⟩ := ok_bind_inv hb
      obtain ⟨p1, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i41, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a51, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i42, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i43, -, hb⟩ := ok_bind_inv hb
      obtain ⟨p2, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i44, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a53, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i45, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i46, -, hb⟩ := ok_bind_inv hb
      obtain ⟨p3, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i47, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a55, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a56, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i48, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a60, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i49, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a61, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i50, -, hb⟩ := ok_bind_inv hb
      obtain ⟨i52, h52, hb⟩ := ok_bind_inv hb
      obtain ⟨⟨i53, back⟩, h53, hb⟩ := ok_bind_inv hb
      obtain ⟨i54, -, hb⟩ := ok_bind_inv hb
      obtain ⟨a62, h62, hb⟩ := ok_bind_inv hb
      obtain ⟨i55, h55, hb⟩ := ok_bind_inv hb
      obtain ⟨i56, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      show Track cobl0 (back i54) a62 i55
      clear hb
      obtain ⟨l1, -, e1⟩ := vec_index_mut_inv h53
      replace e1 : back i54 = v15.set i52 i54 := congrFun e1 i54
      have hlv : v15.val.length = 131072 := by rw [hinv.1]; exact hlen
      have h52' : IScalar.hcast UScalarTy.Usize s2 = i52 := Aeneas.Std.Result.ok_injective h52
      obtain ⟨q1, q2⟩ := hcast_idx_inv s2 (by rw [h52']; omega)
      rw [h52'] at q2
      obtain ⟨l2, e2⟩ := arr_update_inv h62
      exact track_add (x := i54) (c := s2) hinv q1 (by omega)
        (by rw [e1, alloc.vec.Vec.set_val_eq, q2]) (by simpa using l2) (by rw [e2, Std.Array.set_val_eq])
        (U2rs.Refine.uadd_one h55 (by have := hinv.2.1; omega))
    · obtain ⟨i38, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      exact hinv
  · rw [← Aeneas.Std.Result.ok_injective hb]
    exact hinv

/-- the body of `gwalk3`: `R0` holds before `gw_sites`, `R1` after it -/
theorem body_k {R0 R1 : Srch → Prop} (h0 : Cl R0) (h1 : Cl R1) (h01 : ∀ x, R0 x → R1 x)
    (hz : ∀ s s' : Srch, R0 s → (s'.cinf, s'.cobl, s'.gw.w_ncl) = (s.cinf, s.cobl, 0#usize) → R0 s')
    (hS : ∀ x m kk used, R0 x → G R1 (gw3.Search.gw_sites x m kk used))
    (self : Srch) (r1 : Std.I32) (li nn : Std.Usize) (h_self : R0 self) :
    G (Kp.K R1) (gw3.Search.gwalk3_body self r1 li nn) := by
  unfold gw3.Search.gwalk3_body
  have key : ∀ (x : Srch) (tt : Std.Usize) (used_loop : Std.Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64),
      R0 x → G (Kp.K (α := Bool × Srch) R1) ((do
      let ((status, m, k, raypend), self1) ← u2rs.gw3.Search.gw_collect x r1 li nn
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
          { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
        if b1 then ok (true, self3)
        else
          let self4 ← u2rs.gw3.Search.gw_sites self3 m kk used
          u2rs.gw3.Search.gw_finish self4 r1 tt kk raypend) : Result (Bool × Srch)) := by
    intro x tt used_loop hx
    refine G.bind (gw3_Search_gw_collect_k h0 _ _ _ _ hx) ?_
    rintro ⟨⟨status, m, k, raypend⟩, self1⟩ ⟨-, hs1⟩
    replace hs1 : R0 self1 := hs1
    refine G.ite (G.ok ⟨trivial, h01 _ hs1⟩) (G.ite (G.ok ⟨trivial, h01 _ hs1⟩) ?_)
    refine G.bind (gw3_Search_gw_dominate_k h0 self1 k hs1) ?_
    rintro ⟨kk, self2⟩ ⟨-, hs2⟩
    replace hs2 : R0 self2 := hs2
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure ?_
    rintro ⟨i4, v2⟩ -
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.bind (gw3_Search_gw_entries_k h0 _ (hz self2 _ hs2 rfl)) ?_
    rintro ⟨b1, self3⟩ ⟨-, hs3⟩
    replace hs3 : R0 self3 := hs3
    refine G.ite (G.ok ⟨trivial, h01 _ hs3⟩) ?_
    refine G.bind (hS self3 m kk _ hs3) (fun self4 hs4 => ?_)
    exact gw3_Search_gw_finish_k h1 self4 r1 tt kk raypend hs4
  refine G.pure (fun _ _ => ?_)
  refine G.pure ?_
  rintro ⟨v, v1⟩ -
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun tt _ => ?_)
  have hb : ∀ (x : Srch), H self x → R0 x := fun x hx => h0 self x h_self hx
  refine G.ite (G.ite ?_ ?_) ?_
  · refine G.pure (fun _ _ => ?_)
    refine G.ite ?_ ?_
    · refine G.bind (gw3_Search_wit_genuine_k h0 _ _ _ _ _ _ _ (hb _ rfl)) ?_
      rintro ⟨b1, self1⟩ ⟨-, hs1⟩
      replace hs1 : R0 self1 := hs1
      refine G.ite ?_ (key self1 tt _ hs1)
      refine G.pure (fun _ _ => ?_)
      refine G.bind (Q := R0) (gw3_Search_copy_walk_from_cand_k h0 _ tt (h0 self1 _ hs1 rfl)) (fun self2 hs2 => ?_)
      exact G.ok ⟨trivial, h01 _ (h0 self2 _ hs2 rfl)⟩
    · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)

end U2rs.Clean

namespace U2rs.Refine

theorem gwReach_ncl {g : u2rs.gw3.Gw} (h : GwReach g) : g.w_ncl = 0#usize := by
  induction h with
  | new h =>
    unfold u2rs.gw3.Gw.new at h
    iterate 12 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
    rw [← Aeneas.Std.Result.ok_injective h]
  | mark _ _ ih => exact ih
  | cand _ _ _ _ _ ih => exact ih
  | walk _ _ h _ =>
    unfold u2rs.gw3.Search.gwalk3 at h
    obtain ⟨⟨r, s1⟩, -, h⟩ := ok_bind_inv h
    obtain ⟨y, -, h⟩ := ok_bind_inv h
    have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]

set_option maxHeartbeats 4000000 in
/-- **`WalkFacts.frame`, proved**: from a clean state `gwalk3` changes only `st` and `gw`. -/
theorem gwalk3_frame {s s' : Srch} {r1 : Std.I32} {li nn : Std.Usize} {b : Bool} (hg : GwReach s.gw)
    (hcl : CinfClean s) (h : u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s')) :
    s' = { s with st := s'.st, gw := s'.gw } := by
  have hncl := gwReach_ncl hg
  have h0 : WalkDfs.CinfClean s :=
    ⟨fun p hp => hcl.bytes p (by rw [hcl.len] at hp; exact hp),
      fun p hp => hcl.cobl0 p (by rw [hcl.cobl_len] at hp; exact hp)⟩
  refine (WalkDfs.gwalk3_frame s r1 li nn h0 ?_ h).1
  intro r s1 hb
  constructor
  · -- all fields but `cinf`, `st`, `gw`
    have hf := (Only.gw3_Search_gwalk3_body_k (Only.cl_H s) s r1 li nn rfl (r, s1) hb).2
    change Only.H s s1 at hf
    unfold Only.H at hf
    unfold WalkDfs.Gwalk3BodyFrame
    cases s1
    cases s
    simp only [Prod.mk.injEq] at hf
    simp_all
  · have hr := (Clean.body_k (R0 := fun x => x.cinf = s.cinf ∧ x.cobl = s.cobl ∧ x.gw.w_ncl = 0#usize)
      (R1 := fun x => x.cinf = s.cinf ∧ Clean.Track s.cobl x.cobl x.gw.w_cl x.gw.w_ncl) ?_ ?_ ?_ ?_ ?_ s r1 li nn
      ⟨rfl, rfl, hncl⟩ (r, s1) hb).2
    · change s1.cinf = s.cinf ∧ Clean.Track s.cobl s1.cobl s1.gw.w_cl s1.gw.w_ncl at hr
      obtain ⟨e1, ht⟩ := hr
      obtain ⟨t1, t2, t3, t4⟩ := ht
      exact ⟨e1, t1, t2, fun t h => ⟨(t3 t h).1, by rw [hcl.len, ← hcl.cobl_len]; exact (t3 t h).2, (t3 t h).2⟩, t4⟩
    · intro a c ha hc
      unfold Clean.H at hc; simp only [Prod.mk.injEq] at hc
      exact ⟨hc.1.trans ha.1, hc.2.1.trans ha.2.1, hc.2.2.2.trans ha.2.2⟩
    · intro a c ha hc
      unfold Clean.H at hc; simp only [Prod.mk.injEq] at hc
      show c.cinf = s.cinf ∧ Clean.Track s.cobl c.cobl c.gw.w_cl c.gw.w_ncl
      rw [hc.1, hc.2.1, hc.2.2.1, hc.2.2.2]; exact ha
    · rintro x ⟨e1, e2, e3⟩
      show x.cinf = s.cinf ∧ Clean.Track s.cobl x.cobl x.gw.w_cl x.gw.w_ncl
      rw [e1, e2, e3]
      exact ⟨rfl, rfl, by simp, fun t ht => by simp at ht, fun _ _ h => absurd rfl h⟩
    · intro a c ha hc
      simp only [Prod.mk.injEq] at hc
      exact ⟨hc.1.trans ha.1, hc.2.1.trans ha.2.1, hc.2.2⟩
    · rintro x m kk used ⟨e1, e2, e3⟩ y hy
      have h := Clean.sites_track (cobl0 := s.cobl) hcl.cobl_len (s := x) (by
        rw [e2, e3]; exact ⟨rfl, by simp, fun t ht => by simp at ht, fun _ _ h => absurd rfl h⟩) hy
      exact ⟨h.1.trans e1, h.2⟩

theorem walkFacts (h : WalkAlive) : WalkFacts where
  frame := fun _ _ _ _ _ _ hg hc hw => gwalk3_frame hg hc hw
  rows := fun s r1 li nn b s' h0 h1 hw j hj hne => by
    obtain ⟨a, b⟩ := gwalk3_rows h0 h1 hw j hj hne
    unfold wiRow; rw [a, b]
  alive := h

end U2rs.Refine
