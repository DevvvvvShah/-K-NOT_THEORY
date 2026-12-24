import U2rs.Proofs.Travel.Plane
/-! # `owed`, the sum that `cdef` holds, is at most the gap letters of the axis -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

/-- one turn of the loop of `owed` adds what `owed_plane` returns -/
theorem owed_body_eq (s : Srch) (a : Std.Usize) (ha : a.val < 3) (t mn mx p : Std.I32) (h1 : ¬ p < mn)
    (h2 : p < mx) :
    u2rs.search.Search.owed_loop.body s.c s.zr4 s.crs s.badl a mn mx t p = (do
      let ow ← u2rs.search.Search.owed_plane s a p mn mx
      let t1 ← t + ow
      let p1 ← p + 1#i32
      ok (ControlFlow.cont (t1, p1))) := by
  have a3 : a < 3#usize := by scalar_tac
  have h3 : ¬ p ≥ mx := by
    have : p.val < mx.val := h2
    intro c
    have : mx.val ≤ p.val := c
    omega
  unfold u2rs.search.Search.owed_loop.body u2rs.search.Search.owed_plane
  simp only [massert, h1, h2, h3, a3, decide_true, decide_false, Bool.or_true, Bool.or_false, Bool.false_or,
    Bool.true_or, ite_true, ite_false, Aeneas.Std.bind_assoc, bind_assoc_eq, bind_ok]

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

/-- **`owed` is at most the gap letters of the axis**: what the steps store in `cdef` satisfies the hypothesis
of `aot_ok_full_spec` and `pre1_ok_spec` -/
theorem owed_spec (a : Std.Usize) (ha : a.val < 3) (hps : PlaneState s w H T a.val) :
    u2rs.search.Search.owed s a ⦃ r => r.val ≤ gq w H T a.val ⦄ := by
  have hgap := hN.gap
  have h48 := hN.lenMax
  have mnl := hps.mn_lo
  have mnh := hps.mn_hi
  have mxl := hps.mx_lo
  have mxh := hps.mx_hi
  have get : ∀ (v : Array Std.I32 3#usize), ∃ x, Array.index_usize v a = ok x ∧ x = v.val[a.val]! := by
    intro v
    have la : v.val.length = 3 := v.property
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec v a (show a.val < v.val.length by omega))
    exact ⟨r, hr, by rw [e, ← U2rs.gb _ _ (by omega)]⟩
  unfold u2rs.search.Search.owed
  obtain ⟨i, ei, hi0⟩ := get s.cmn
  obtain ⟨i1, ei1, hi1⟩ := get s.nlo
  obtain ⟨i2, ei2, hi2⟩ := get s.cmx
  obtain ⟨i3, ei3, hi3⟩ := get s.nhi
  rw [ei, bind_ok, ei1, bind_ok]
  apply WP.spec_bind (imin_spec i i1)
  intro mn hmn
  rw [ei2, bind_ok, ei3, bind_ok]
  apply WP.spec_bind (imax_spec i2 i3)
  intro mx hmx
  have emn : mn.val = mnS s a.val := by rw [hmn, hi0, hi1]; rfl
  have emx : mx.val = mxS s a.val := by rw [hmx, hi2, hi3]; rfl
  set S : Nat → Int := fun k => L42.sumI (fun j => (crS (Gw w a.val) (mn.val + (j : Int)) H (w.length - T - H) : Int)) k
    with hS
  have z : (0#i32 : Std.I32).val = 0 := rfl
  unfold u2rs.search.Search.owed_loop
  refine WP.spec_mono (loop.spec_decr_nat (β := Std.I32) (fun p : Std.I32 × Std.I32 => (mx.val - p.2.val).toNat)
    (fun p : Std.I32 × Std.I32 => mn.val ≤ p.2.val ∧ p.2.val ≤ max mn.val mx.val ∧ 0 ≤ p.1.val ∧
      p.1.val ≤ 4 * (p.2.val - mn.val) ∧ p.1.val ≤ S (p.2.val - mn.val).toNat)
    (post := fun r : Std.I32 => r.val ≤ S (mx.val - mn.val).toNat) _ (0#i32, mn) ?hBody ?hInv) ?fin
  case fin =>
    intro r hr
    have hsum := sum_crS_le (Gw w a.val) mn.val (mx.val - mn.val).toNat H (w.length - T - H)
    rw [hN.tv_gap ha] at hsum
    change r.val ≤ L42.sumI _ _ at hr
    omega
  case hBody =>
    rintro ⟨t, p⟩ ⟨p1, p2, t0, t4, ts⟩
    simp only at p1 p2 t0 t4 ts ⊢
    have hnlt : ¬ p < mn := by
      intro c
      have : p.val < mn.val := c
      omega
    by_cases hlt : p < mx
    swap
    · have hge : mx.val ≤ p.val := by
        have : ¬ p.val < mx.val := hlt
        omega
      have e : u2rs.search.Search.owed_loop.body s.c s.zr4 s.crs s.badl a mn mx t p =
          ok (ControlFlow.done t) := by
        unfold u2rs.search.Search.owed_loop.body
        simp only [massert, hlt, decide_false, decide_true, Bool.not_false, Bool.true_or, ite_true, ite_false,
          bind_ok, decide_not]
      rw [e, WP.spec_ok]
      have ek : (p.val - mn.val).toNat = (mx.val - mn.val).toNat := by omega
      rwa [ek] at ts
    have hpx : p.val < mx.val := hlt
    rw [owed_body_eq s a ha t mn mx p hnlt hlt]
    apply WP.spec_bind (owed_plane_spec hN a p mn mx ha hps emn emx)
    intro ow how
    have owb := owedR_le hN ha hps p.val
    rw [← emn, ← emx, ← how] at owb
    apply WP.spec_bind (add32 t ow (by omega))
    intro t' ht'
    apply WP.spec_bind (add32 p 1#i32 (by have : (1#i32 : Std.I32).val = 1 := rfl; omega))
    intro p' hp'
    rw [WP.spec_ok]
    dsimp only
    have e1 : (1#i32 : Std.I32).val = 1 := rfl
    have hk : (p'.val - mn.val).toNat = (p.val - mn.val).toNat + 1 := by omega
    have hak : mn.val + ((p.val - mn.val).toNat : Int) = p.val := by omega
    have hSk : S (p'.val - mn.val).toNat = S (p.val - mn.val).toNat + (crS (Gw w a.val) p.val H (w.length - T - H) : Int) := by
      rw [hk]; simp only [hS, L42.sumI, hak]
    refine ⟨⟨by omega, by omega, by omega, by omega, by omega⟩, by omega⟩
  case hInv =>
    refine ⟨le_refl _, le_max_left _ _, le_of_eq z.symm, ?_, ?_⟩
    · show (0#i32 : Std.I32).val ≤ 4 * (mn.val - mn.val)
      omega
    · show (0#i32 : Std.I32).val ≤ S (mn.val - mn.val).toNat
      rw [z, show (mn.val - mn.val).toNat = 0 by omega]; simp [hS, L42.sumI]

end

end U2rs.Travel
