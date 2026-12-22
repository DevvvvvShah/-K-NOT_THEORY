/- Representative theorem for the composed-move cuts ("reduction library"): research prototype. -/
import L42.NormalForm2
import L42.SP.FaceTest

namespace Lean42.Spec

/-- the words reached from w by moves that keep the knot type (all are fields of `KnotClass`) -/
inductive Reach (w : List Nat) : List Nat → Prop
  | refl : Reach w w
  | rot {u} : Reach w u → Reach w (rotate1 u)
  | rev {u} : Reach w u → Reach w (revWord u)
  | flip {u} (i : Nat) : Reach w u → 1 ≤ i → i < u.length → axis (dir u (i - 1)) ≠ axis (dir u i) →
      vtx u (i - 1) + unit (dir u i) ∉ vset u → Reach w (swapAt u i)
  | uturn {u} (i : Nat) : Reach w u → 6 ≤ u.length → i + 3 ≤ u.length →
      axis (dir u (i + 1)) ≠ axis (dir u i) → dir u (i + 2) = rev (dir u i) → Reach w (removeUturn u i)

theorem reach_class {T : List Nat → Prop} (hT : KnotClass T) {w w' : List Nat} (h : Reach w w') : T w → T w' := by
  intro hw
  induction h with
  | refl => exact hw
  | rot _ ih => exact hT.rot _ ih
  | rev _ ih => exact hT.reverse _ ih
  | flip i _ h1 h2 h3 h4 ih => exact hT.flip _ i ih h1 h2 h3 h4
  | uturn i _ h1 h2 h3 h4 ih => exact hT.uturn _ i ih h1 h2 h3 h4

/-- no sequence of moves, of any length, leads from w to a shorter word, to a word with a free curtain, or to a word
    of the same length with sorted counts and a smaller potential (z first, then y) -/
def Irred (w : List Nat) : Prop := ∀ w', Reach w w' → w.length ≤ w'.length ∧
  (w'.length = w.length → CurtainOK w' ∧
    (countAxis 2 w' ≤ countAxis 1 w' ∧ countAxis 1 w' ≤ countAxis 0 w' →
      psiW (fun v => v.z) w ≤ psiW (fun v => v.z) w' ∧
      (psiW (fun v => v.z) w' = psiW (fun v => v.z) w → psiW (fun v => v.y) w ≤ psiW (fun v => v.y) w')))

theorem exists_survivor3 (T : List Nat → Prop) (hT : KnotClass T) (w0 : List Nat) (h0 : T w0) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧ (∀ u, T u → w.length ≤ u.length) ∧ (w.length = 4 ∨ (Survive2 w ∧ Irred w)) := by
  -- a word of least length
  obtain ⟨w1, hT1, hmin1⟩ := exists_min T List.length w0 h0
  have hle1 : w1.length ≤ w0.length := hmin1 w0 h0
  have hp1 := hT.polygon w1 hT1
  by_cases h4 : w1.length = 4
  · exact ⟨w1, hT1, hle1, hmin1, Or.inl h4⟩
  have h6 : 6 ≤ w1.length := by
    have := isPolygon_length_even w1 hp1; have := hp1.1; omega
  -- sorted axis counts
  let Ord : List Nat → Prop := fun w =>
    countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w
  obtain ⟨w2, hT2, hl2, ho2⟩ := sort_axes T hT w1 hT1
  -- minimise the potentials
  let A : List Nat → Prop := fun w => T w ∧ w.length = w1.length ∧ Ord w
  obtain ⟨w3, hA3, hmin3⟩ := exists_min A (psiW (fun v => v.z)) w2 ⟨hT2, hl2, ho2⟩
  let B : List Nat → Prop := fun w => A w ∧ psiW (fun v => v.z) w = psiW (fun v => v.z) w3
  obtain ⟨w4, hB4, hmin4⟩ := exists_min B (psiW (fun v => v.y)) w3 ⟨hA3, rfl⟩
  let G : List Nat → Prop := fun w => B w ∧ psiW (fun v => v.y) w = psiW (fun v => v.y) w4
  have hGpoly : ∀ w, G w → IsPolygon w := fun w hw => hT.polygon w hw.1.1.1
  have hGrot : ∀ w, G w → G (rotate1 w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hn : 1 ≤ w.length := by have := hp.1; omega
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.rot w hTw, by rw [length_rotate1]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (rotate1 w) ≤ countAxis 1 (rotate1 w) ∧
        countAxis 1 (rotate1 w) ≤ countAxis 0 (rotate1 w)
      rw [countAxis_rotate1, countAxis_rotate1, countAxis_rotate1]; exact how
    · rw [psiW_rotate1 _ isCoord_z w hn hc]; exact hzw
    · rw [psiW_rotate1 _ isCoord_y w hn hc]; exact hyw
  have hGrev : ∀ w, G w → G (revWord w) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have hp := hT.polygon w hTw
    have hc : Closed w := hp.2.2.1
    refine ⟨⟨⟨hT.reverse w hTw, by rw [length_revWord]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (revWord w) ≤ countAxis 1 (revWord w) ∧
        countAxis 1 (revWord w) ≤ countAxis 0 (revWord w)
      rw [countAxis_revWord, countAxis_revWord, countAxis_revWord]; exact how
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hzw
    · rw [psiW_revWord _ w hp.2.1 hc]; exact hyw
  have hGsgx : ∀ w, G w → G (w.map sgx) := by
    intro w ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩
    have h6w := (hT.polygon w hTw).2.1
    refine ⟨⟨⟨hT.sym sgx w isSym_sgx hTw, by rw [List.length_map]; exact hlw, ?_⟩, ?_⟩, ?_⟩
    · show countAxis 2 (w.map sgx) ≤ countAxis 1 (w.map sgx) ∧
        countAxis 1 (w.map sgx) ≤ countAxis 0 (w.map sgx)
      rw [countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w, countAxis_sgx _ _ h6w]; exact how
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hzw
    · rw [psiW_map_sgx _ (fun _ => rfl) w h6w]; exact hyw
  -- canonical words of G, and one with least key
  let Can : List Nat → Prop := fun w => G w ∧ (∀ i, 1 ≤ i → i < w.length → LexPos (vtx w i)) ∧
    dir w 0 < rev (dir w (w.length - 1))
  obtain ⟨wc, hGc, hlexc, horc⟩ := canonical G hGpoly hGrot hGrev w4 ⟨hB4, rfl⟩
  obtain ⟨w, ⟨hG, hlex, hor⟩, hminK⟩ := exists_min Can key wc ⟨hGc, hlexc, horc⟩
  have hτ : TauOK w := by
    intro hray
    have hp := hGpoly w hG
    refine hminK (tauWord w) ⟨tau_closed G hGrot hGrev hGsgx w hG, ?_, ?_⟩
    · rw [length_tauWord]; exact tau_lex w hp hlex hray
    · rw [length_tauWord]; exact tau_orient w hp hlex hor hray
  obtain ⟨⟨⟨hTw, hlw, how⟩, hzw⟩, hyw⟩ := hG
  have hS2 : Survive2 w := ⟨⟨hT.polygon w hTw, hlex, hor, how, curtainOK_of_min T hT w hTw (by omega) (fun y hy => by rw [hlw]; exact hmin1 y hy),
    cornerOK_of_min T hT w hTw how
      (fun y hy hly hoy => by rw [hzw]; exact hmin3 y ⟨hy, by omega, hoy⟩)
      (fun y hy hly hoy hzy => by rw [hyw]; exact hmin4 y ⟨⟨hy, by omega, hoy⟩, by omega⟩)⟩, hτ⟩
  refine ⟨w, hTw, by omega, fun u hu => by rw [hlw]; exact hmin1 u hu, Or.inr ⟨hS2, ?_⟩⟩
  intro w' hr
  have hT' : T w' := reach_class hT hr hTw
  refine ⟨by rw [hlw]; exact hmin1 w' hT', fun hl => ⟨?_, fun ho => ⟨?_, fun hz => ?_⟩⟩⟩
  · exact curtainOK_of_min T hT w' hT' (by omega) (fun y hy => by have := hmin1 y hy; omega)
  · rw [hzw]; exact hmin3 w' ⟨hT', by omega, ho⟩
  · rw [hyw]; exact hmin4 w' ⟨⟨hT', by omega, ho⟩, by omega⟩


/-- **every knot class keeps a shortest representative**: for every class `T` one shortest word passes the normal form
    with tau (`Survive2`), the face rule (`NoFace`) and the composed moves (`Irred`), all at once.  No hypothesis on
    the knot type (prime or not). -/
theorem representative_kept (T : List Nat → Prop) (hT : KnotClass T) (w0 : List Nat) (h0 : T w0) :
    ∃ w, T w ∧ w.length ≤ w0.length ∧ (∀ u, T u → w.length ≤ u.length) ∧
      (w.length = 4 ∨ (Survive2 w ∧ Irred w ∧ L42.SP.NoFace w)) := by
  obtain ⟨w, hw, hle, hmin, h⟩ := exists_survivor3 T hT w0 h0
  refine ⟨w, hw, hle, hmin, h.imp id fun ⟨h1, h2⟩ => ⟨h1, h2, fun i j hf => ?_⟩⟩
  obtain ⟨u, hu, hlt⟩ := L42.Face.faceHyp_of hT w i j hw hf
  exact absurd (hmin u hu) (by omega)

end Lean42.Spec
#print axioms Lean42.Spec.representative_kept
