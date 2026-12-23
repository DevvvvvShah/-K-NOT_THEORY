import U2rs.Proofs.Refine.TestsGw
import U2rs.Proofs.Refine.CleanSites

/-! # The tests of a step do not disturb the obligations of the parent, from any state -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the obligations below `n0` and the rows of `pend` other than `t` are those of `s0` -/
structure OblKeep (n0 t : Nat) (s0 x : Srch) : Prop where
  obs_len : x.obs.val.length = s0.obs.val.length
  obs_old : ∀ o < n0, x.obs.val[o]? = s0.obs.val[o]?
  nobs : n0 ≤ x.nobs.val
  pend_len : x.pend.val.length = s0.pend.val.length
  pend_old : ∀ j, j ≠ t → x.pend.val[j]? = s0.pend.val[j]?

/-- a table that differs from `v` at `oi` only -/
def At {α : Type} (v v' : alloc.vec.Vec α) (oi : Nat) : Prop :=
  v'.val.length = v.val.length ∧ ∀ o, o ≠ oi → v'.val[o]? = v.val[o]?

theorem At.refl {α : Type} (v : alloc.vec.Vec α) (oi : Nat) : At v v oi := ⟨rfl, fun _ _ => rfl⟩

theorem At.set {α : Type} {v v' : alloc.vec.Vec α} {i : Std.Usize} {x : α} (h : At v v' i.val) : At v (v'.set i x) i.val := by
  refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact h.1, fun o ho => ?_⟩
  rw [alloc.vec.Vec.set_val_eq, List.getElem?_set_ne (fun e => ho e.symm)]; exact h.2 o ho

instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

theorem mut_eq {α : Type} [Inhabited α] {v : alloc.vec.Vec α} {i : Std.Usize} {p : α × (α → alloc.vec.Vec α)}
    (h : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i = ok p) : ∀ z, p.2 z = v.set i z := by
  intro z; exact congrFun (vec_index_mut_inv h).2.2 z

theorem curtain2_at {s s' : Srch} {j i back r : Std.I32} {oi : Std.Usize}
    (h : u2rs.search.Search.curtain2 s j i back oi = ok (r, s')) : s' = { s with obs := s'.obs } ∧ At s.obs s'.obs oi.val := by
  unfold u2rs.search.Search.curtain2 at h
  obtain ⟨⟨o, b⟩, h1, h⟩ := ok_bind_inv h
  obtain ⟨k, -, h⟩ := ok_bind_inv h
  obtain ⟨⟨r', v1⟩, hl, h⟩ := ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  rw [Prod.mk.injEq] at h'
  rw [← h'.2]
  refine ⟨rfl, ?_⟩
  show At s.obs v1 oi.val
  have e1 : ∀ z, b z = s.obs.set oi z := mut_eq h1
  unfold u2rs.search.Search.curtain2_loop at hl
  refine loop_ok_inv _ (fun x => At s.obs x.1 oi.val) (fun r => At s.obs r.2 oi.val) ?_ _ (r', v1)
    (by show At s.obs (b _) oi.val; rw [e1]; exact (At.refl _ _).set) hl
  clear hl h h' h1
  rintro ⟨v8, k⟩ cf hv hb
  dsimp only at hv hb
  unfold u2rs.search.Search.curtain2_loop.body at hb
  obtain ⟨i12, -, hb⟩ := ok_bind_inv hb
  split at hb
  · obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨b2, -, hb⟩ := ok_bind_inv hb
    split at hb
    · rw [← Aeneas.Std.Result.ok_injective hb]; exact hv
    · obtain ⟨b3, -, hb⟩ := ok_bind_inv hb
      obtain ⟨v9, hv9, hb⟩ := ok_bind_inv hb
      obtain ⟨k1, -, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      show At s.obs v9 oi.val
      split at hv9
      · obtain ⟨o3, -, hv9⟩ := ok_bind_inv hv9
        obtain ⟨⟨o1, b1⟩, m1, hv9⟩ := ok_bind_inv hv9
        obtain ⟨a20, -, hv9⟩ := ok_bind_inv hv9
        obtain ⟨i14, -, hv9⟩ := ok_bind_inv hv9
        obtain ⟨⟨o2, b4⟩, m2, hv9⟩ := ok_bind_inv hv9
        rw [← Aeneas.Std.Result.ok_injective hv9]
        have q1 : ∀ z, b1 z = v8.set oi z := mut_eq m1
        have q2 := mut_eq m2
        show At s.obs (b4 _) oi.val
        rw [show ∀ z, b4 z = _ from q2, q1]
        exact hv.set.set
      · rw [← Aeneas.Std.Result.ok_injective hv9]; exact hv
  · obtain ⟨o3, -, hb⟩ := ok_bind_inv hb
    obtain ⟨v9, hv9, hb⟩ := ok_bind_inv hb
    have key : At s.obs v9 oi.val := by
      split at hv9
      · obtain ⟨⟨o1, b1⟩, m1, hv9⟩ := ok_bind_inv hv9
        obtain ⟨o2, -, hv9⟩ := ok_bind_inv hv9
        rw [← Aeneas.Std.Result.ok_injective hv9]
        show At s.obs (b1 _) oi.val
        rw [show ∀ z, b1 z = _ from mut_eq m1]; exact hv.set
      · rw [← Aeneas.Std.Result.ok_injective hv9]; exact hv
    obtain ⟨o4, -, hb⟩ := ok_bind_inv hb
    split at hb <;> (rw [← Aeneas.Std.Result.ok_injective hb]; exact key)

theorem single_at {s s' : Srch} {x r : Std.I32} {oi : Std.Usize}
    (h : u2rs.search.Search.single s x oi = ok (r, s')) : s' = { s with obs := s'.obs } ∧ At s.obs s'.obs oi.val := by
  unfold u2rs.search.Search.single at h
  obtain ⟨b, -, h⟩ := ok_bind_inv h
  split at h
  · have h' := Aeneas.Std.Result.ok_injective h
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]; exact ⟨rfl, At.refl _ _⟩
  · obtain ⟨b1, -, h⟩ := ok_bind_inv h
    split at h
    · obtain ⟨⟨o, f0⟩, m0, h⟩ := ok_bind_inv h
      obtain ⟨⟨o1, f1⟩, m1, h⟩ := ok_bind_inv h
      obtain ⟨a, -, h⟩ := ok_bind_inv h
      obtain ⟨⟨o2, f2⟩, m2, h⟩ := ok_bind_inv h
      obtain ⟨o3, -, h⟩ := ok_bind_inv h
      have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      rw [← h'.2]
      refine ⟨rfl, ?_⟩
      show At s.obs (f2 _) oi.val
      rw [show ∀ z, f2 z = _ from mut_eq m2, show ∀ z, f1 z = _ from mut_eq m1, show ∀ z, f0 z = _ from mut_eq m0]
      exact (At.refl _ _).set.set.set
    · have h' := Aeneas.Std.Result.ok_injective h
      rw [Prod.mk.injEq] at h'
      rw [← h'.2]; exact ⟨rfl, At.refl _ _⟩

theorem OblKeep.obs {n0 t : Nat} {s0 x y : Srch} (h : OblKeep n0 t s0 x) (e : y = { x with obs := y.obs })
    (ha : At x.obs y.obs x.nobs.val) : OblKeep n0 t s0 y := by
  have e1 : y.nobs = x.nobs := by rw [e]
  have e2 : y.pend = x.pend := by rw [e]
  exact ⟨ha.1.trans h.obs_len, fun o ho => (ha.2 o (by have := h.nobs; omega)).trans (h.obs_old o ho),
    by rw [e1]; exact h.nobs, by rw [e2]; exact h.pend_len, by rw [e2]; exact h.pend_old⟩

/-- append the new obligation to row `t` -/
theorem OblKeep.push {n0 : Nat} {t i6 : Std.Usize} {s0 x : Srch} {v : alloc.vec.Vec (Std.Array Std.I32 224#usize)}
    (h : OblKeep n0 t.val s0 x) (hi : x.nobs + 1#usize = ok i6) (ha : At x.pend v t.val) :
    OblKeep n0 t.val s0 { x with nobs := i6, pend := v } := by
  have hn : x.nobs.val ≤ i6.val := by
    have hs : x.nobs + 1#usize ⦃ y => y.val = x.nobs.val + 1 ⦄ := by
      by_contra hc
      have := UScalar.add_equiv x.nobs 1#usize
      rw [hi] at this
      apply hc; rw [hi, WP.spec_ok]
      exact this.2.1
    have := ok_post hs hi
    omega
  exact ⟨h.obs_len, h.obs_old, le_trans h.nobs hn, ha.1.trans h.pend_len, fun j hj => (ha.2 j hj).trans (h.pend_old j hj)⟩

theorem curtain_obl {n0 : Nat} {s0 x y : Srch} {side li ofa ola e : Std.I32} {t nn : Std.Usize} {b : Bool × Std.Usize}
    (h : OblKeep n0 t.val s0 x) (hh : u2rs.search.Search.upd_curtain x side li ofa ola t nn e = ok (b, y)) :
    OblKeep n0 t.val s0 y := by
  have core : ∀ {j i back : Std.I32} {r : Std.I32} {s1 : Srch},
      u2rs.search.Search.curtain2 x j i back x.nobs = ok (r, s1) →
      (if r = (-1)#i32 then ok ((false, nn), s1)
        else if r = 0#i32 then (do
            let (a, index_mut_back) ←
              alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Std.Array Std.I32 224#usize)) s1.pend t
            let i5 ← lift (UScalar.hcast .I32 s1.nobs)
            let a1 ← Std.Array.update a nn i5
            let nn1 ← nn + 1#usize
            let i6 ← s1.nobs + 1#usize
            let v := index_mut_back a1
            ok ((true, nn1), { s1 with nobs := i6, pend := v }))
          else ok ((true, nn), s1)) = ok (b, y) → OblKeep n0 t.val s0 y := by
    intro j i back r s1 hc hr
    obtain ⟨e1, e2⟩ := curtain2_at hc
    have h1 := h.obs e1 e2
    split at hr
    · have h' := Aeneas.Std.Result.ok_injective hr
      rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h1
    · split at hr
      · obtain ⟨⟨a, f⟩, m, hr⟩ := ok_bind_inv hr
        obtain ⟨i5, -, hr⟩ := ok_bind_inv hr
        obtain ⟨a1, -, hr⟩ := ok_bind_inv hr
        obtain ⟨nn1, -, hr⟩ := ok_bind_inv hr
        obtain ⟨i6, h6, hr⟩ := ok_bind_inv hr
        have h' := Aeneas.Std.Result.ok_injective hr
        rw [Prod.mk.injEq] at h'; rw [← h'.2]
        refine h1.push h6 ?_
        rw [show ∀ z, f z = _ from mut_eq m]; exact (At.refl _ _).set
      · have h' := Aeneas.Std.Result.ok_injective hr
        rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h1
  have same : ∀ {b' : Bool × Std.Usize}, ok (b', x) = ok (b, y) → OblKeep n0 t.val s0 y := by
    intro b' hr
    have h' := Aeneas.Std.Result.ok_injective hr
    rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h
  unfold u2rs.search.Search.upd_curtain at hh
  split at hh
  · obtain ⟨i, -, hh⟩ := ok_bind_inv hh
    split at hh
    · obtain ⟨i1, -, hh⟩ := ok_bind_inv hh
      obtain ⟨i2, -, hh⟩ := ok_bind_inv hh
      split at hh
      · obtain ⟨i3, -, hh⟩ := ok_bind_inv hh
        obtain ⟨i4, -, hh⟩ := ok_bind_inv hh
        obtain ⟨back, -, hh⟩ := ok_bind_inv hh
        obtain ⟨⟨r, s1⟩, hc, hh⟩ := ok_bind_inv hh
        exact core hc hh
      · exact same hh
    · exact same hh
  · obtain ⟨i, -, hh⟩ := ok_bind_inv hh
    split at hh
    · obtain ⟨i1, -, hh⟩ := ok_bind_inv hh
      obtain ⟨i2, -, hh⟩ := ok_bind_inv hh
      split at hh
      · obtain ⟨i3, -, hh⟩ := ok_bind_inv hh
        obtain ⟨i4, -, hh⟩ := ok_bind_inv hh
        obtain ⟨back, -, hh⟩ := ok_bind_inv hh
        obtain ⟨⟨r, s1⟩, hc, hh⟩ := ok_bind_inv hh
        exact core hc hh
      · exact same hh
    · exact same hh

theorem psi_obl {n0 : Nat} {s0 x y : Srch} {side li nx e : Std.I32} {t nn : Std.Usize} {b : Bool × Std.Usize}
    (h : OblKeep n0 t.val s0 x) (hh : u2rs.search.Search.upd_psi x side li nx t nn e = ok (b, y)) :
    OblKeep n0 t.val s0 y := by
  unfold u2rs.search.Search.upd_psi at hh
  obtain ⟨⟨x1, c⟩, hx, hh⟩ := ok_bind_inv hh
  have e1 : x1 = x := by
    split at hx <;>
    · obtain ⟨i, -, hx⟩ := ok_bind_inv hx
      have h' := Aeneas.Std.Result.ok_injective hx
      rw [Prod.mk.injEq] at h'; exact h'.1.symm
  change (if c ≥ 0#i32 then _ else ok ((true, nn), x1)) = ok (b, y) at hh
  rw [e1] at hh
  split at hh
  · obtain ⟨⟨r, s1⟩, hc, hh⟩ := ok_bind_inv hh
    obtain ⟨e2, e3⟩ := single_at hc
    have h1 := h.obs e2 e3
    change (if r = (-1)#i32 then ok ((false, nn), s1) else _) = ok (b, y) at hh
    split at hh
    · have h' := Aeneas.Std.Result.ok_injective hh
      rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h1
    · split at hh
      · obtain ⟨⟨a, f⟩, m, hh⟩ := ok_bind_inv hh
        obtain ⟨i5, -, hh⟩ := ok_bind_inv hh
        obtain ⟨a1, -, hh⟩ := ok_bind_inv hh
        obtain ⟨nn1, -, hh⟩ := ok_bind_inv hh
        obtain ⟨i6, h6, hh⟩ := ok_bind_inv hh
        have h' := Aeneas.Std.Result.ok_injective hh
        rw [Prod.mk.injEq] at h'; rw [← h'.2]
        refine h1.push h6 ?_
        rw [show ∀ z, f z = _ from mut_eq m]; exact (At.refl _ _).set
      · have h' := Aeneas.Std.Result.ok_injective hh
        rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h1
  · have h' := Aeneas.Std.Result.ok_injective hh
    rw [Prod.mk.injEq] at h'; rw [← h'.2]; exact h

end U2rs.Refine
