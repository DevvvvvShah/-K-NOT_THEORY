import U2rs.Proofs.Rel
/-! # The invariant of the tau state that the node invariant carries

Kept low in the import graph: `Refine/Node` needs it, `Tau/Frame` and `Tau/Ray` prove it. -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Tau

/-- `zr4` is set only under a `-tau` run whose row `j` of the tau state is decided -/
def TstOk (s : Srch) (j : Nat) : Prop := s.zr4 ≠ 0#i32 → s.c.tau ≠ 0#i32 ∧ s.tst.val[j]! ≠ (-1)#i32

theorem TstOk.congr {s s' : Srch} {j : Nat} (h : TstOk s j) (ez : s'.zr4 = s.zr4) (ec : s'.c = s.c)
    (et : s'.tst.val[j]! = s.tst.val[j]!) : TstOk s' j := by
  unfold TstOk; rw [ez, ec, et]; exact h

/-- without `-tau` the invariant says that `zr4` is 0 -/
theorem TstOk.off {s : Srch} {j : Nat} (h : TstOk s j) (e : s.c.tau = 0#i32) : s.zr4 = 0#i32 := by
  by_contra hz; exact (h hz).1 e

theorem TstOk.zero {s : Srch} {j : Nat} (ez : s.zr4 = 0#i32) : TstOk s j := fun h => absurd ez h

end U2rs.Tau
