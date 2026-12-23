import U2rs.Proofs.Tau.Math
import U2rs.Proofs.Geometry
import U2rs.Proofs.Basic
/-! # Small Rust facts used by the tau proofs: `x ^ 1`, `taul`, `ORG`, array reads -/

set_option autoImplicit false
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Tau

theorem ORG_spec : u2rs.cfg.ORG ⦃ r => r.val = (L42.ORG : Int) ∧ r.val = 14368 ⦄ := by
  unfold u2rs.cfg.ORG
  step*
  have e : (L42.ORG : Int) = 14368 := by decide
  omega

theorem xor1_val (x : Std.I32) (d : Nat) (h : x.val = (d : Int)) (hd : d < 6) :
    (x ^^^ 1#i32).val = (rev d : Int) := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 ∨ d = 4 ∨ d = 5 := by omega
  rcases this with rfl | rfl | rfl | rfl | rfl | rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (0#i32).val from h)]; rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (1#i32).val from h)]; rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (2#i32).val from h)]; rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (3#i32).val from h)]; rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (4#i32).val from h)]; rfl
  · rw [IScalar.eq_of_val_eq (show x.val = (5#i32).val from h)]; rfl

theorem taul_spec (c : Std.I32) (d : Nat) (h : c.val = (d : Int)) (hd : d < 6) :
    u2rs.search.Search.taul c ⦃ r => r.val = (tl d : Int) ⦄ := by
  unfold u2rs.search.Search.taul
  split
  · rename_i hc
    have hc' : d < 2 := by scalar_tac
    simp only [WP.spec_ok]
    rw [xor1_val c d h hd]
    have : d = 0 ∨ d = 1 := by omega
    rcases this with rfl | rfl <;> rfl
  · rename_i hc
    have hc' : ¬ d < 2 := by scalar_tac
    simp only [WP.spec_ok]
    unfold tl; rw [if_neg hc', h]

theorem cast_bool_one (p : Prop) [Decidable p] : (IScalar.cast_fromBool .I32 (decide p)).val = if p then 1 else 0 := by
  by_cases h : p <;> simp [h] <;> rfl

theorem arr_at {α} [Inhabited α] {n : Std.Usize} (a : Std.Array α n) (i : Std.Usize) (h : i.val < n.val) :
    Array.index_usize a i ⦃ r => r = a.val[i.val]! ⦄ := by
  have hl : a.val.length = n.val := a.property
  refine WP.spec_mono (Array.index_usize_spec a i (by simp only [Std.Array.length]; omega)) (fun r hr => ?_)
  rw [hr, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem (by omega)]
  rfl

end U2rs.Tau
