/-
  L42.SP.Main — the search for length N finds a shortest polygon of every knot type (the PanDMONium
  theorem of the second paper).

  `exists_survivor2` (the normal form with DMON1-DMON8, L42/NormalForm2.lean) gives, for a word w0 of a
  knot class T, a word w of T that is not longer and has length 4 or `Survive2` (`Survive` and the mirror
  rule `TauOK`).  `search_complete` puts every `Survive`
  word of length N <= maxN into the output of one of the M parts of the search for length N; its premise
  `GwSound` (GW3 accepts every node of a `Survive` word) is `gwSound` of `L42.SP.GW.Gap`.
-/
import L42.SP.GW.Gap
import L42.NormalForm2

namespace L42.SP
open Lean42.Spec L42

/-- the search configuration for length N, part r of M, split depth `split`, GW3 window [lo, hi],
    state budget lim, and the DMON9 plane test on or off -/
def cfgOf (N split M r lo hi lim : Nat) (plane : Bool := false) (aotp : Bool := false) (face : Bool := false) : Cfg :=
  ⟨N, split, M, r, lo, hi, lim, plane, aotp, face⟩

theorem shortest_found (T : List Nat → Prop) (hT : KnotClass T) (split M lo hi lim : Nat) (hM : 0 < M)
    (plane : Bool) (hPl : plane = true → PlaneHyp T)
    (w0 : List Nat) (h0 : T w0) (hlen : w0.length ≤ maxN%) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧
      (w.length = 4 ∨ ∃ r, r < M ∧ w ∈ (searchPart (cfgOf w.length split M r lo hi lim plane)).out) := by
  obtain ⟨w, hTw, hle, hmin, h4 | ⟨hS, hτ⟩⟩ := exists_survivor2 T hT w0 h0
  · exact ⟨w, hTw, hle, Or.inl h4⟩
  · have hN : w.length ≤ maxN% := by omega
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN hτ (cfgOf w.length split M 0 lo hi lim plane) hM rfl
      (gwSound hS hN lim) (fun h => hPl h w hTw hmin) (fun h => absurd h (by simp [cfgOf]))
    exact ⟨w, hTw, hle, Or.inr ⟨r, hr, hmem⟩⟩

/-- `shortest_found` for the search with the per-plane travel test (`aotp`, U2 `-aotp`).  The test needs no
    hypothesis on the knot class: only `plane = true` (the plane test, Lemma 3) does. -/
theorem shortest_found_aotp (T : List Nat → Prop) (hT : KnotClass T) (split M lo hi lim : Nat) (hM : 0 < M)
    (plane aotp : Bool) (hPl : plane = true → PlaneHyp T)
    (w0 : List Nat) (h0 : T w0) (hlen : w0.length ≤ maxN%) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧
      (w.length = 4 ∨ ∃ r, r < M ∧ w ∈ (searchPart (cfgOf w.length split M r lo hi lim plane aotp)).out) := by
  obtain ⟨w, hTw, hle, hmin, h4 | ⟨hS, hτ⟩⟩ := exists_survivor2 T hT w0 h0
  · exact ⟨w, hTw, hle, Or.inl h4⟩
  · have hN : w.length ≤ maxN% := by omega
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN hτ (cfgOf w.length split M 0 lo hi lim plane aotp) hM rfl
      (gwSound hS hN lim) (fun h => hPl h w hTw hmin) (fun h => absurd h (by simp [cfgOf]))
    exact ⟨w, hTw, hle, Or.inr ⟨r, hr, hmem⟩⟩

/-- `shortest_found` for the search with the face test (`face`, U2 `-face`, lemma F1) and the per-plane
    travel test.  The face test needs no hypothesis on the knot class: `faceHyp_of` holds for every
    `KnotClass`. -/
theorem shortest_found_face (T : List Nat → Prop) (hT : KnotClass T) (split M lo hi lim : Nat) (hM : 0 < M)
    (plane aotp : Bool) (hPl : plane = true → PlaneHyp T)
    (w0 : List Nat) (h0 : T w0) (hlen : w0.length ≤ maxN%) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧
      (w.length = 4 ∨ ∃ r, r < M ∧ w ∈ (searchPart (cfgOf w.length split M r lo hi lim plane aotp true)).out) := by
  obtain ⟨w, hTw, hle, hmin, h4 | ⟨hS, hτ⟩⟩ := exists_survivor2 T hT w0 h0
  · exact ⟨w, hTw, hle, Or.inl h4⟩
  · have hN : w.length ≤ maxN% := by omega
    have hnf : NoFace w := fun i j hf => by
      obtain ⟨u, huT, hlt⟩ := L42.Face.faceHyp_of hT w i j hTw hf
      exact absurd (hmin u huT) (by omega)
    obtain ⟨r, hr, hmem⟩ := search_complete hS hN hτ (cfgOf w.length split M 0 lo hi lim plane aotp true) hM rfl
      (gwSound hS hN lim) (fun h => hPl h w hTw hmin) (fun _ => hnf)
    exact ⟨w, hTw, hle, Or.inr ⟨r, hr, hmem⟩⟩

end L42.SP
