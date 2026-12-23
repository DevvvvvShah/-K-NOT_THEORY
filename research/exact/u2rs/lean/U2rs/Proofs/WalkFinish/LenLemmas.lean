import U2rs.Proofs.WalkFinish.WhNonneg
import U2rs.Proofs.WalkTables.BvHelpers

/-! # The four functions that write the Held-Karp vectors keep their lengths -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkTables

/-- the lengths of `w_d`, `w_bv`, `w_br` are those of `s` -/
def Lens (s s' : Srch) : Prop :=
  (s'.gw.w_d.val.length, s'.gw.w_bv.val.length, s'.gw.w_br.val.length) =
    (s.gw.w_d.val.length, s.gw.w_bv.val.length, s.gw.w_br.val.length)

theorem idxmut_len {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) {x y : α} {fb : α → alloc.vec.Vec α}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok (x, fb)) :
    (fb y).val.length = v.val.length := by
  obtain ⟨-, e⟩ := vec_idxmut v i h
  rw [e, alloc.vec.Vec.set_val_eq, List.length_set]

theorem prep_d_loop_lens (s : Srch) (m nv j : Std.Usize) {s' : Srch}
    (h : u2rs.gw3.Search.prep_d_loop s m nv j = ok s') : Lens s s' := by
  unfold u2rs.gw3.Search.prep_d_loop at h
  refine loop_ok_inv (fun p => u2rs.gw3.Search.prep_d_loop.body m nv p.1 p.2) (fun p => Lens s p.1)
    (fun r => Lens s r) ?_ (s, j) s' rfl h
  rintro ⟨x, k⟩ cf hx hb
  dsimp only at hx hb
  unfold u2rs.gw3.Search.prep_d_loop.body at hb
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hx
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨_, fb⟩, hm, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  have := Aeneas.Std.Result.ok_injective hb; subst this
  unfold Lens at hx ⊢
  simp only [Prod.mk.injEq] at hx ⊢
  exact ⟨(idxmut_len _ _ hm).trans hx.1, hx.2.1, hx.2.2⟩

theorem prep_b0_loop_self (s : Srch) (m i : Std.Usize) (b0 : Array (Array Std.I16 16#usize) 4#usize)
    {r : Srch × Array (Array Std.I16 16#usize) 4#usize}
    (h : u2rs.gw3.Search.prep_b0_loop s m b0 i = ok r) : r.1 = s := by
  unfold u2rs.gw3.Search.prep_b0_loop at h
  refine loop_ok_inv (fun p => u2rs.gw3.Search.prep_b0_loop.body s m p.1 p.2) (fun _ => True)
    (fun r => r.1 = s) ?_ (b0, i) r trivial h
  rintro ⟨x, k⟩ cf _ hb
  dsimp only at hb
  unfold u2rs.gw3.Search.prep_b0_loop.body at hb
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; rfl
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  simp only [lift, bind_ok] at hb
  obtain ⟨⟨_, _⟩, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  have := Aeneas.Std.Result.ok_injective hb; subst this
  trivial

theorem prep_b0_lens (s : Srch) (m : Std.Usize) {s' : Srch} (h : u2rs.gw3.Search.prep_b0 s m = ok s') :
    Lens s s' := by
  unfold u2rs.gw3.Search.prep_b0 at h
  obtain ⟨⟨s1, b⟩, hl, h⟩ := bind_eq_ok h
  have e : s1 = s := prep_b0_loop_self _ _ _ _ hl
  dsimp only at h
  obtain ⟨⟨_, fb⟩, hm, h⟩ := bind_eq_ok h
  have := Aeneas.Std.Result.ok_injective h; subst this
  subst e
  unfold Lens
  simp only [Prod.mk.injEq]
  exact ⟨trivial, idxmut_len _ _ hm, trivial⟩

theorem loop0_lens (s : Srch) (m full nv t : Std.Usize) {s' : Srch}
    (h : u2rs.gw3.Search.w_prep_bv_loop0 s m full nv t = ok s') : Lens s s' := by
  unfold u2rs.gw3.Search.w_prep_bv_loop0 at h
  refine loop_ok_inv (fun p => u2rs.gw3.Search.w_prep_bv_loop0.body m full nv p.1 p.2) (fun p => Lens s p.1)
    (fun r => Lens s r) ?_ (s, t) s' rfl h
  rintro ⟨x, k⟩ cf hx hb
  dsimp only at hx hb
  unfold u2rs.gw3.Search.w_prep_bv_loop0.body at hb
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hx
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨_, fb⟩, hm, hb⟩ := bind_eq_ok hb
  obtain ⟨_, _, hb⟩ := bind_eq_ok hb
  have := Aeneas.Std.Result.ok_injective hb; subst this
  unfold Lens at hx ⊢
  simp only [Prod.mk.injEq] at hx ⊢
  exact ⟨hx.1, (idxmut_len _ _ hm).trans hx.2.1, hx.2.2⟩

theorem w_brow_lens (s : Srch) (rem : Std.Usize) {s' : Srch} (hok : u2rs.gw3.Search.w_brow s rem = ok s') :
    Lens s s' := by
  have hf := w_brow_frame s rem hok
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hrow : ∃ row1, res = packBrow s row1 := by
    unfold u2rs.gw3.Search.w_brow_loop at hloop
    refine loop_ok_inv (fun p => u2rs.gw3.Search.w_brow_loop.body s rem p.1 p.2) (fun _ => True)
      (fun r => ∃ row1, r = packBrow s row1) ?_ _ res trivial hloop
    rintro ⟨row, j⟩ cf _ hbody
    dsimp only at hbody
    unfold u2rs.gw3.Search.w_brow_loop.body at hbody
    split at hbody
    · obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      simp only [lift, bind_ok] at hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      have := Aeneas.Std.Result.ok_injective hbody
      subst this
      trivial
    · have := Aeneas.Std.Result.ok_injective hbody
      subst this
      exact ⟨row, rfl⟩
  obtain ⟨row1, hp⟩ := hrow
  rw [hp] at hok
  dsimp only [packBrow] at hok
  obtain ⟨⟨_, fb⟩, hm, hok⟩ := bind_eq_ok hok
  obtain ⟨a, _, hok⟩ := bind_eq_ok hok
  have := Aeneas.Std.Result.ok_injective hok; subst this
  unfold Lens
  simp only [Prod.mk.injEq]
  exact ⟨trivial, trivial, idxmut_len _ _ hm⟩

end U2rs.WalkFinish
