import U2rs.Proofs.Refine.CleanGen
import U2rs.Proofs.Refine.OnlyGen
import U2rs.Proofs.Refine.Rows2
import U2rs.Proofs.WalkDfs.Gwalk3
import U2rs.Proofs.Refine.Node

/-! # `gwalk3` gives `cinf` back

`gw_sites` is the only function of the walk that writes `cinf`: it sets low bits (at most 6 obligations are kept, so
bit 7 is not touched) and lists the cells in `w_cl`; `gwalk3` clears the low bits of the listed cells at the end. -/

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

theorem dominate_le {s : Srch} {k : Std.Usize} {R : Srch → Prop} (hR : Cl R) (h : R s) :
    G (fun y => y.1.val ≤ 6 ∧ R y.2) (gw3.Search.gw_dominate s k) := by
  intro y hy
  refine ⟨?_, (gw3_Search_gw_dominate_k hR s k h y hy).2⟩
  unfold gw3.Search.gw_dominate at hy
  obtain ⟨⟨s1, kk⟩, -, hy⟩ := ok_bind_inv hy
  change (if kk > cfg.GWKU then _ else ok (kk, s1)) = _ at hy
  have h6 : (cfg.GWKU : Std.Usize).val = 6 := by simp [cfg.GWKU]
  split at hy
  · obtain ⟨s2, -, hy⟩ := ok_bind_inv hy
    rw [← Aeneas.Std.Result.ok_injective hy]; dsimp only; omega
  · rename_i hc
    rw [← Aeneas.Std.Result.ok_injective hy]; dsimp only
    have : ¬ kk.val > (cfg.GWKU : Std.Usize).val := hc
    omega

theorem shl_lt {j : Std.Usize} {r : Std.U32} (hj : j.val < 6) (h : 1#u32 <<< j = ok r) : r.val < 64 := by
  have hs : 1#u32 <<< j ⦃ r => r.val = (1 <<< j.val) % U32.size ⦄ := by
    step; simp_all
  have e := U2rs.Refine.ok_post' hs h
  rw [e]
  rcases (show j.val = 0 ∨ j.val = 1 ∨ j.val = 2 ∨ j.val = 3 ∨ j.val = 4 ∨ j.val = 5 by omega) with
    h | h | h | h | h | h <;> rw [h] <;> simp [U32.size, U32.numBits]

/-- the mask of the obligations that contain a site has bits below `kk` only -/
theorem cov_lt {keep : Std.Array Std.U64 224#usize} {kk i : Std.Usize} {c : Std.U32} (hkk : kk.val ≤ 6)
    (h : gw3.Search.gw_sites_loop0_loop0 keep kk i 0#u32 0#usize = ok c) : c.val < 64 := by
  unfold gw3.Search.gw_sites_loop0_loop0 at h
  refine loop_ok_inv _ (fun x => x.1.val < 64) (fun r => r.val < 64) ?_ _ c (by decide) h
  rintro ⟨c1, j⟩ cf hc hb
  dsimp only at hc hb
  unfold gw3.Search.gw_sites_loop0_loop0.body at hb
  by_cases hlt : j < kk
  · rw [if_pos hlt] at hb
    have hjv : j.val < 6 := by have : j.val < kk.val := hlt; omega
    obtain ⟨i1, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i2, -, hb⟩ := ok_bind_inv hb
    obtain ⟨i3, -, hb⟩ := ok_bind_inv hb
    obtain ⟨c2, hc2, hb⟩ := ok_bind_inv hb
    obtain ⟨j1, -, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    show c2.val < 64
    split at hc2
    · obtain ⟨i4, h4, hc2⟩ := ok_bind_inv hc2
      have h4v : i4.val < 64 := shl_lt hjv h4
      rw [← Aeneas.Std.Result.ok_injective hc2]
      show (c1 ||| i4).val < 64
      rw [UScalar.val_or]
      exact Nat.or_lt_two_pow (n := 6) hc h4v
    · rw [← Aeneas.Std.Result.ok_injective hc2]; exact hc
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]; exact hc

theorem u8_or_low (x y : Std.U8) (h : y.val < 64) : (x ||| y).val &&& 128 = x.val &&& 128 := by
  show (x.bv ||| y.bv).toNat &&& 128 = x.bv.toNat &&& 128
  have h' : y.bv.toNat < 64 := h
  have key : ∀ a b : BitVec 8, b.toNat < 64 → (a ||| b).toNat &&& 128 = a.toNat &&& 128 := by decide +kernel
  exact key x.bv y.bv h'

/-- `cinf` = `v` differs from the clean `cinf0` only in low bits of the cells listed in `cl[0 .. n)` -/
def Track (cinf0 v : alloc.vec.Vec Std.U8) (cl : Std.Array Std.I32 64#usize) (n : Std.Usize) : Prop :=
  v.val.length = cinf0.val.length ∧ n.val ≤ 64 ∧
  (∀ t < n.val, 0 ≤ (cl.val[t]!).val ∧ (cl.val[t]!).val.toNat < cinf0.val.length) ∧
  (∀ p < cinf0.val.length, ((v.val[p]!).val &&& 128) = ((cinf0.val[p]!).val &&& 128)) ∧
  (∀ p < cinf0.val.length, v.val[p]! ≠ cinf0.val[p]! → ∃ t < n.val, (cl.val[t]!).val = (p : Int))

theorem track_add {cinf0 v v' : alloc.vec.Vec Std.U8} {cl cl' : Std.Array Std.I32 64#usize} {n n' : Std.Usize}
    {x y : Std.U8} {c : Std.I32} (h : Track cinf0 v cl n) (hlen : cinf0.val.length = 131072)
    (hc0 : 0 ≤ c.val) (hc1 : c.val.toNat < v.val.length) (hy : y.val < 64)
    (hx : x = v.val[c.val.toNat]!) (hv : v'.val = v.val.set c.val.toNat (x ||| y))
    (hn : n.val < 64) (hcl : cl'.val = cl.val.set n.val c) (hn' : n'.val = n.val + 1) : Track cinf0 v' cl' n' := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  have hlc : cl.val.length = 64 := by simp
  refine ⟨by rw [hv, List.length_set]; exact h1, by omega, ?_, ?_, ?_⟩
  · intro t ht
    rw [hcl, gsetv _ _ _ _ (by omega)]
    split
    · exact ⟨hc0, by omega⟩
    · exact h3 t (by omega)
  · intro p hp
    rw [hv, gsetv _ _ _ _ hc1]
    split
    · rename_i hpc
      rw [u8_or_low _ _ hy, hx, ← hpc]; exact h4 p hp
    · exact h4 p hp
  · intro p hp hne
    rw [hv, gsetv _ _ _ _ hc1] at hne
    by_cases hpc : p = c.val.toNat
    · refine ⟨n.val, by omega, ?_⟩
      rw [hcl, gsetv _ _ _ _ (by omega), if_pos rfl]; omega
    · rw [if_neg hpc] at hne
      obtain ⟨t, ht, e⟩ := h5 p hp hne
      refine ⟨t, by omega, ?_⟩
      rw [hcl, gsetv _ _ _ _ (by omega), if_neg (by omega)]; exact e

theorem sites_track {cinf0 : alloc.vec.Vec Std.U8} (hlen : cinf0.val.length = 131072) {s s' : Srch} {m kk : Std.Usize}
    {used : Std.U64} (hkk : kk.val ≤ 6) (h : Track cinf0 s.cinf s.gw.w_cl s.gw.w_ncl)
    (hs : gw3.Search.gw_sites s m kk used = ok s') : Track cinf0 s'.cinf s'.gw.w_cl s'.gw.w_ncl := by
  unfold gw3.Search.gw_sites at hs
  obtain ⟨⟨v, i, a, a1, a2, a3, a4, a5, a6, i1, map1⟩, hl, hs⟩ := ok_bind_inv hs
  obtain ⟨a7, -, hs⟩ := ok_bind_inv hs
  rw [← Aeneas.Std.Result.ok_injective hs]
  show Track cinf0 v a6 i1
  clear hs
  unfold gw3.Search.gw_sites_loop0 at hl
  refine loop_ok_inv _ (fun x => Track cinf0 x.1 x.2.2.2.2.2.2.2.2.1 x.2.2.2.2.2.2.2.2.2.1)
    (fun r => Track cinf0 r.1 r.2.2.2.2.2.2.2.2.1 r.2.2.2.2.2.2.2.2.2.1) ?_ _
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
      obtain ⟨i51, h51, hb⟩ := ok_bind_inv hb
      obtain ⟨i52, h52, hb⟩ := ok_bind_inv hb
      obtain ⟨⟨i53, back⟩, h53, hb⟩ := ok_bind_inv hb
      obtain ⟨i54, h54, hb⟩ := ok_bind_inv hb
      obtain ⟨a62, h62, hb⟩ := ok_bind_inv hb
      obtain ⟨i55, h55, hb⟩ := ok_bind_inv hb
      obtain ⟨i56, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      show Track cinf0 (back i54) a62 i55
      clear hb
      have hcv := cov_lt hkk hc1
      obtain ⟨l1, x1, e1⟩ := vec_index_mut_inv h53
      replace e1 : back i54 = v15.set i52 i54 := congrFun e1 i54
      have x1' : i53 = v15.val[i52.val]! := x1
      have hlv : v15.val.length = 131072 := by rw [hinv.1]; exact hlen
      have h52' : IScalar.hcast UScalarTy.Usize s2 = i52 := Aeneas.Std.Result.ok_injective h52
      obtain ⟨q1, q2⟩ := hcast_idx_inv s2 (by rw [h52']; omega)
      rw [h52'] at q2
      obtain ⟨l2, e2⟩ := arr_update_inv h62
      have h51v : i51.val < 64 := by
        rw [← Aeneas.Std.Result.ok_injective h51]
        have : (UScalar.cast UScalarTy.U8 c1).val = c1.val := by
          rw [UScalar.cast_val_eq]
          exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)
        rw [this]; exact hcv
      have h54' : i53 ||| i51 = i54 := Aeneas.Std.Result.ok_injective h54
      exact track_add (x := i53) (y := i51) (c := s2) hinv hlen q1 (by omega) h51v (by rw [x1', q2])
        (by rw [e1, alloc.vec.Vec.set_val_eq, q2, h54']) (by simpa using l2) (by rw [e2, Std.Array.set_val_eq])
        (U2rs.Refine.uadd_one h55 (by have := hinv.2.1; omega))
    · obtain ⟨i38, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      exact hinv
  · rw [← Aeneas.Std.Result.ok_injective hb]
    exact hinv

/-- the body of `gwalk3`: `R0` holds before `gw_sites`, `R1` after it -/
theorem body_k {R0 R1 : Srch → Prop} (h0 : Cl R0) (h1 : Cl R1) (h01 : ∀ x, R0 x → R1 x)
    (hz : ∀ s s' : Srch, R0 s → (s'.cinf, s'.gw.w_ncl) = (s.cinf, 0#usize) → R0 s')
    (hS : ∀ x m kk used, R0 x → kk.val ≤ 6 → G R1 (gw3.Search.gw_sites x m kk used))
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
    refine G.bind (dominate_le h0 hs1) ?_
    rintro ⟨kk, self2⟩ ⟨hkk, hs2⟩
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
    refine G.bind (hS self3 m kk _ hs3 hkk) (fun self4 hs4 => ?_)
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
  have h0 : WalkDfs.CinfClean s := by
    intro p hp; exact hcl.2 p (by rw [hcl.1] at hp; exact hp)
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
  · have hr := (Clean.body_k (R0 := fun x => x.cinf = s.cinf ∧ x.gw.w_ncl = 0#usize)
      (R1 := fun x => Clean.Track s.cinf x.cinf x.gw.w_cl x.gw.w_ncl) ?_ ?_ ?_ ?_ ?_ s r1 li nn ⟨rfl, hncl⟩ (r, s1) hb).2
    · exact hr
    · intro a c ha hc
      unfold Clean.H at hc; simp only [Prod.mk.injEq] at hc
      exact ⟨hc.1.trans ha.1, hc.2.2.trans ha.2⟩
    · intro a c ha hc
      unfold Clean.H at hc; simp only [Prod.mk.injEq] at hc
      show Clean.Track s.cinf c.cinf c.gw.w_cl c.gw.w_ncl
      rw [hc.1, hc.2.1, hc.2.2]; exact ha
    · rintro x ⟨e1, e2⟩
      show Clean.Track s.cinf x.cinf x.gw.w_cl x.gw.w_ncl
      rw [e1, e2]
      exact ⟨rfl, by simp, fun t ht => by simp at ht, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩
    · intro a c ha hc
      simp only [Prod.mk.injEq] at hc
      exact ⟨hc.1.trans ha.1, hc.2⟩
    · rintro x m kk used ⟨e1, e2⟩ hkk y hy
      refine Clean.sites_track hcl.1 hkk ?_ hy
      rw [e1, e2]
      exact ⟨rfl, by simp, fun t ht => by simp at ht, fun _ _ => rfl, fun _ _ h => absurd rfl h⟩

theorem walkFacts (h : WalkAlive) : WalkFacts where
  frame := fun _ _ _ _ _ _ hg hc hw => gwalk3_frame hg hc hw
  rows := fun s r1 li nn b s' h0 h1 hw j hj hne => by
    obtain ⟨a, b⟩ := gwalk3_rows h0 h1 hw j hj hne
    unfold wiRow; rw [a, b]
  alive := h

end U2rs.Refine
