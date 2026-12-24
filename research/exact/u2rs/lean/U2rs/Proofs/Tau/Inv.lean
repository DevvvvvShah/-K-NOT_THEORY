import U2rs.Proofs.Rel
/-! # The invariants of the tau state that the node invariant carries

Kept low in the import graph: `Refine/Node` needs them, `Tau/Frame` and `Tau/Ray` prove them. -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Tau

local instance instInhabitedObTau : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

/-- `zr4` is set only when row `j` of the tau state is decided -/
def TstAt (s : Srch) (j : Nat) : Prop := s.zr4 ≠ 0#i32 → s.tst.val[j]! ≠ (-1)#i32

theorem TstAt.congr {s s' : Srch} {j : Nat} (h : TstAt s j) (ez : s'.zr4 = s.zr4) (et : s'.tst.val[j]! = s.tst.val[j]!) :
    TstAt s' j := by
  unfold TstAt; rw [ez, et]; exact h

theorem TstAt.zero {s : Srch} {j : Nat} (ez : s.zr4 = 0#i32) : TstAt s j := fun h => absurd ez h

/-- the ray obligation, if there is one, is below `nobs` and lies on the line y = z = 0 -/
structure RayOk (s : Srch) : Prop where
  rng : s.rayidx.val = -1 ∨ (0 ≤ s.rayidx.val ∧ s.rayidx.val < s.nobs.val)
  line : 0 ≤ s.rayidx.val → ∀ u < (s.obs.val[s.rayidx.val.toNat]!).cnt.val,
    L42.cy ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0 ∧
    L42.cz ((s.obs.val[s.rayidx.val.toNat]!).site.val[u]!).val.toNat = 0
  c1 : 0 ≤ s.rayidx.val → ((s.obs.val[s.rayidx.val.toNat]!).c1.val[1]!).val = 0 ∧
    ((s.obs.val[s.rayidx.val.toNat]!).c1.val[2]!).val = 0

theorem RayOk.mono {s s' : Srch} (h : RayOk s) (e : s'.rayidx = s.rayidx) (hn : s.nobs.val ≤ s'.nobs.val)
    (ho : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!) : RayOk s' := by
  have key : 0 ≤ s.rayidx.val → s'.obs.val[s.rayidx.val.toNat]! = s.obs.val[s.rayidx.val.toNat]! := fun h0 =>
    ho _ (by rcases h.rng with h1 | h1 <;> omega)
  refine ⟨by rw [e]; rcases h.rng with h1 | h1 <;> omega, ?_, ?_⟩
  · rw [e]; intro h0; rw [key h0]; exact h.line h0
  · rw [e]; intro h0; rw [key h0]; exact h.c1 h0

end U2rs.Tau
