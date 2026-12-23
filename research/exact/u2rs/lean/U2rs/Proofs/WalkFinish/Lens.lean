import U2rs.Proofs.Refine.LnWalk
import U2rs.Proofs.Refine.WalkLive
import U2rs.Proofs.Refine.StartNode

/-! # The Held-Karp vectors keep their lengths in every memory that a run can hold -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000

namespace U2rs.Ln
open U2rs.Main

theorem body_keeps {R : Srch → Prop} (le_cl : Cl R) (self : Srch) (r1 : Std.I32) (li nn : Std.Usize) (h_self : R self) :
    G (Kp.K R) (gw3.Search.gwalk3_body self r1 li nn) := by
  unfold gw3.Search.gwalk3_body
  have key : ∀ (x : Srch) (tt : Std.Usize) (used_loop : Std.Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64),
      R x → G (Kp.K (α := Bool × Srch) R) ((do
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
    refine G.bind (gw3_Search_gw_collect_k le_cl _ _ _ _ hx) ?_
    rintro ⟨⟨status, m, k, raypend⟩, self1⟩ ⟨-, hs1⟩
    replace hs1 : R self1 := hs1
    refine G.ite (G.ok ⟨trivial, hs1⟩) (G.ite (G.ok ⟨trivial, hs1⟩) ?_)
    refine G.bind (gw3_Search_gw_dominate_k le_cl _ _ hs1) ?_
    rintro ⟨kk, self2⟩ ⟨-, hs2⟩
    replace hs2 : R self2 := hs2
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure ?_
    rintro ⟨i4, v2⟩ _
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.pure (fun _ _ => ?_)
    refine G.bind (gw3_Search_gw_entries_k le_cl _ (le_cl self2 _ hs2 rfl)) ?_
    rintro ⟨b1, self3⟩ ⟨-, hs3⟩
    replace hs3 : R self3 := hs3
    refine G.ite (G.ok ⟨trivial, hs3⟩) ?_
    refine G.bind (gw3_Search_gw_sites_k le_cl self3 m kk _ hs3) (fun self4 hs4 => ?_)
    exact gw3_Search_gw_finish_k le_cl self4 r1 tt kk raypend hs4
  refine G.pure (fun _ _ => ?_)
  refine G.pure ?_
  rintro ⟨v, v1⟩ _
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun tt _ => ?_)
  have hb : ∀ (x : Srch), (x.gw.w_d.val.length, x.gw.w_bv.val.length, x.gw.w_br.val.length) =
      (self.gw.w_d.val.length, self.gw.w_bv.val.length, self.gw.w_br.val.length) → R x :=
    fun x hx => le_cl self x h_self hx
  refine G.ite (G.ite ?_ ?_) ?_
  · refine G.pure (fun _ _ => ?_)
    refine G.ite ?_ ?_
    · refine G.bind (gw3_Search_wit_genuine_k le_cl _ _ _ _ _ _ _ (hb _ rfl)) ?_
      rintro ⟨b1, self1⟩ ⟨-, hs1⟩
      replace hs1 : R self1 := hs1
      refine G.ite ?_ (key self1 tt _ hs1)
      refine G.pure (fun _ _ => ?_)
      refine G.bind (Q := R) (gw3_Search_copy_walk_from_cand_k le_cl _ tt (le_cl self1 _ hs1 rfl)) (fun self2 hs2 => ?_)
      exact G.ok ⟨trivial, (le_cl self2 _ hs2 rfl)⟩
    · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)
  · exact key _ tt _ (hb _ rfl)

end U2rs.Ln

namespace U2rs.WalkFinish
open U2rs.Main U2rs.Refine

/-- `w_d` has a row for each of 64 sites, `w_bv` and `w_br` for each of 1024 obligation sets -/
def LensOk (g : u2rs.gw3.Gw) : Prop :=
  g.w_d.val.length = 64 ∧ g.w_bv.val.length = 1024 ∧ g.w_br.val.length = 1024

theorem lens_cl : Ln.Cl (fun x => LensOk x.gw) := by
  intro a b ha hb
  unfold Ln.H at hb; simp only [Prod.mk.injEq] at hb
  unfold LensOk; rw [hb.1, hb.2.1, hb.2.2]; exact ha

theorem arr16_clone {N : Std.Usize} (a : Std.Array Std.I16 N) :
    core.array.CloneArray.clone core.clone.CloneI16 a = ok a := by
  obtain ⟨a', h, e⟩ := U2rs.Aot.wp_spec_to_exists
    (core.array.CloneArray.clone_spec core.clone.CloneI16 a (fun _ _ => rfl))
  rw [h, ← e]

theorem arr4_clone {N M : Std.Usize} (a : Std.Array (Std.Array Std.I16 M) N) :
    (core.clone.CloneArray N (core.clone.CloneArray M core.clone.CloneI16)).clone a = ok a := by
  obtain ⟨a', h, e⟩ := U2rs.Aot.wp_spec_to_exists
    (core.array.CloneArray.clone_spec (core.clone.CloneArray M core.clone.CloneI16) a (fun x _ => arr16_clone x))
  show core.array.CloneArray.clone (core.clone.CloneArray M core.clone.CloneI16) a = ok a
  rw [h, ← e]

theorem gwReach_lens {g : u2rs.gw3.Gw} (h : GwReach g) : LensOk g := by
  induction h with
  | new h =>
    unfold u2rs.gw3.Gw.new at h
    obtain ⟨v, hv, h⟩ := ok_bind_inv h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    obtain ⟨v1, hv1, h⟩ := ok_bind_inv h
    obtain ⟨v2, hv2, h⟩ := ok_bind_inv h
    iterate 6 (try (obtain ⟨_, -, h⟩ := ok_bind_inv h))
    rw [← Aeneas.Std.Result.ok_injective h]
    have hi' : i.val = 1024 := by
      have hs : u2rs.cfg.GWKN ⦃ r => r.val = 1024 ⦄ := by
        unfold u2rs.cfg.GWKN u2rs.cfg.GWKMAX
        have h32 : 2 ^ 32 ≤ Usize.size := by
          rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
        step
        · rcases System.Platform.numBits_eq with h | h <;> simp [h]
        · rename_i r_post _
          have h16 : (1 <<< 10 : Nat) = 1024 := by decide
          rw [r_post]
          show (1 <<< 10 : Nat) % Usize.size = 1024
          rw [h16]
          exact Nat.mod_eq_of_lt (by omega)
      rw [hi] at hs
      simpa only [WP.spec_ok] using hs
    exact ⟨U2rs.Refine.fe_len _ _ _ _ (arr4_clone _) hv, (U2rs.Refine.fe_len _ _ _ _ (arr4_clone _) hv1).trans hi',
      (U2rs.Refine.fe_len _ _ _ _ (arr4_clone _) hv2).trans hi'⟩
  | mark _ _ ih => exact ih
  | cand _ _ _ _ _ ih => exact ih
  | walk _ _ hw ih =>
    exact (Ln.gwalk3_of_body lens_cl _ _ _ _ (Ln.body_keeps lens_cl _ _ _ _ ih) _ hw).2

end U2rs.WalkFinish
