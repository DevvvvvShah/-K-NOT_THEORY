import U2drv.Funs
import U2rs.Proofs.PartitionCampaign

/-! Skeleton for `U2rs/Proofs/Driver.lean` (plan/06_driver.md).  Statements only. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Drv
open U2rs.Main

theorem gcd_spec (a b : Std.U128) {g : Std.U128} (h : u2drv.gcd_u128 a b = ok g) : g.val = Nat.gcd a.val b.val := by
  sorry

/-- for **every** `base` (the float), the multiplier is coprime to the number of tasks -/
theorem multiplier_coprime (total : Std.Usize) (base : Std.I128) {a : Std.Usize}
    (h : u2drv.affine_multiplier_from total base = ok a) : Nat.Coprime a.val total.val ∨ total.val = 0 := by
  sorry

/-- `map_task_idx` is `i ↦ A * i mod T` -/
theorem map_task_idx_spec (i total a : Std.Usize) (hi : i.val < total.val) {r : Std.Usize}
    (h : u2drv.map_task_idx i total a .AffinePhiV1 = ok r) : r.val = (a.val * i.val) % total.val := by
  sorry

/-- **the permutation of the driver is a bijection of the task indices** -/
theorem driver_perm_bijective (total : Std.Usize) (base : Std.I128) {a : Std.Usize} (hT : 0 < total.val)
    (h : u2drv.affine_multiplier_from total base = ok a) :
    Function.Bijective (RangeCover.affinePerm total.val a.val hT) := by
  sorry

theorem pack_spec (p : Slice Std.I32) {v : Std.U64} (h : u2drv.pack p = ok v) (hl : p.val.length ≤ 21) :
    (∀ d ∈ p.val, 0 ≤ d.val ∧ d.val < 6) ∧ v.val = Driver.packTask (p.val.map fun d => d.val.toNat) := by
  sorry

/-- **what the driver passes to `run_prefix` is the collected prefix** -/
theorem unpack_pack (p : Slice Std.I32) {v : Std.U64} (h : u2drv.pack p = ok v) (hl : p.val.length ≤ 21)
    (len : Std.Usize) (hlen : len.val = p.val.length) {buf : Std.Array Std.I32 21#usize}
    (hb : u2drv.unpack v len = ok buf) : buf.val.take len.val = p.val := by
  sorry

end U2rs.Drv
