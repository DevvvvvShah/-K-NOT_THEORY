import L42.SP.State
import L42.NF.Canon
namespace L42.SP
open Lean42.Spec L42
theorem hex_key : ∀ a b : Fin 6, b.1 ≠ rev a.1 → ∀ c : Fin 6, c.1 ≠ rev b.1 → c.1 ≠ rev a.1 → ∀ d : Fin 6,
    d.1 ≠ rev c.1 → d.1 ≠ rev b.1 → ∀ e : Fin 6, e.1 ≠ rev d.1 → e.1 ≠ rev c.1 → ∀ f : Fin 6,
    f.1 ≠ rev e.1 → f.1 ≠ rev d.1 → a.1 ≠ rev f.1 → a.1 ≠ rev e.1 → b.1 ≠ rev f.1 →
    vtx [a.1, b.1, c.1, d.1, e.1, f.1] 6 = 0 →
    d.1 = rev a.1 ∧ axis b.1 ≠ axis a.1 ∧ axis c.1 ≠ axis a.1 ∧
      vtx [a.1, b.1, c.1, d.1, e.1, f.1] 2 - unit a.1 ∉ vset [a.1, b.1, c.1, d.1, e.1, f.1] := by
  decide +kernel
/-- a representative word has at least 8 letters -/
theorem survive_len8 {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) : 8 ≤ w.length := by
  have heven := isPolygon_length_even' w hS.1
  have h4 := hS.1.1
  refine Classical.byContradiction fun hc => ?_
  rcases (by omega : w.length = 4 ∨ w.length = 6) with h | h
  · -- letter 2 closes a unit square: the curtain of width one
    have h6 := hS.1.2.1
    have key : ∀ a b c d : Fin 6, b.1 ≠ rev a.1 → c.1 ≠ rev b.1 → d.1 ≠ rev c.1 → c.1 ≠ rev a.1 → d.1 ≠ rev b.1 →
        vtx [a.1, b.1, c.1, d.1] 4 ≠ 0 := by decide +kernel
    match w, h with
    | [a, b, c, d], _ =>
      exact key ⟨a, h6 a (by simp)⟩ ⟨b, h6 b (by simp)⟩ ⟨c, h6 c (by simp)⟩ ⟨d, h6 d (by simp)⟩
        (noU1 hS hN (j := 0) (by simp)) (noU1 hS hN (j := 1) (by simp)) (noU1 hS hN (j := 2) (by simp))
        (noU2 hS hN (i := 0) (by simp)) (noU2 hS hN (i := 1) (by simp)) hS.1.2.2.1
  · have h6 := hS.1.2.1
    match w, h with
    | [a, b, c, d, e, f], _ =>
      obtain ⟨k1, k2, k3, k4⟩ := hex_key ⟨a, h6 a (by simp)⟩ ⟨b, h6 b (by simp)⟩
        (noU1 hS hN (j := 0) (by simp)) ⟨c, h6 c (by simp)⟩ (noU1 hS hN (j := 1) (by simp))
        (noU2 hS hN (i := 0) (by simp)) ⟨d, h6 d (by simp)⟩ (noU1 hS hN (j := 2) (by simp))
        (noU2 hS hN (i := 1) (by simp)) ⟨e, h6 e (by simp)⟩ (noU1 hS hN (j := 3) (by simp))
        (noU2 hS hN (i := 2) (by simp)) ⟨f, h6 f (by simp)⟩ (noU1 hS hN (j := 4) (by simp))
        (noU2 hS hN (i := 3) (by simp)) (by simpa [dir] using noU1 hS hN (j := 5) (by simp))
        (by simpa [dir] using noU2 hS hN (i := 4) (by simp)) (by simpa [dir] using noU2 hS hN (i := 5) (by simp)) hS.1.2.2.1
      obtain ⟨j, hj2, hjk, hm⟩ := hS.2.2.2.2.1 0 2 (by simp) (by omega) (by simp)
        (fun t ht1 ht2 => by
          rcases (by omega : t = 1 ∨ t = 2) with rfl | rfl
          · exact k2
          · exact k3) k1
      have : j = 2 := by omega
      subst this
      exact k4 hm
end L42.SP
