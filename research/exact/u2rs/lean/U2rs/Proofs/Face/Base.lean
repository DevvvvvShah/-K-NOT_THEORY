import U2rs.Proofs.Pend
import U2rs.Proofs.Geo
import L42.SP.State
import L42.NF.Words
import L42.Face.Arc
/-! # The face, crankshaft and leaf cycle rules: word hypotheses, the node of a word, basic geometry

`FaceWord w` lists the hypotheses on the representative word.  `FaceArcG` and `CrankOK` are verbatim copies of
`Lean42.MathPath.FaceArcG` (MathPath/Face2.lean) and `Lean42.MathPath.CrankOK` (MathPath/Defs.lean): the Lake
package of this project (`l42ci`) does not build `L42.MathPath`, so they cannot be imported here.  `FaceWord` is
made of components of `Lean42.MathPath.AllRules w` (MathPath/Pruned.lean) and of `w.length <= maxN`. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Face

/-- copy of `Lean42.MathPath.FaceArcG` -/
def FaceArcG (w : List ℕ) (A : ℕ) (σ : ℤ) (i j : ℕ) : Prop :=
  i < j ∧ j ≤ w.length ∧ j - i < w.length ∧
  (∀ k, k < w.length → σ * crd A (vtx w i) ≤ σ * crd A (vtx w k)) ∧
  (∀ k, i ≤ k → k ≤ j → crd A (vtx w k) = crd A (vtx w i)) ∧
  4 + L42.Face.l1 (vtx w i) (vtx w j) ≤ j - i

/-- copy of `Lean42.MathPath.CrankOK` -/
def CrankOK (w : List ℕ) : Prop :=
  ∀ i k b c, i < w.length → 1 ≤ k → k + 2 ≤ w.length → b < 4 → c < 4 → axis c ≠ axis b →
    dir w i = 4 → (∀ t, 1 ≤ t → t ≤ k → dir w ((i + t) % w.length) = b) →
    dir w ((i + k + 1) % w.length) = 5 →
    ∃ t, t ≤ k ∧ vtx w ((i + 1 + t) % w.length) - unit 4 + unit c ∈ vset w

/-- the hypotheses on the representative word -/
structure FaceWord (w : List Nat) : Prop where
  surv : Survive w
  crank : CrankOK w
  faces : ∀ (A : ℕ) (σ : ℤ), A < 3 → (σ = 1 ∨ σ = -1) → ∀ a i j, ¬ FaceArcG (rotate1^[a] w) A σ i j
  lenMax : w.length ≤ maxN%

theorem FaceWord.len4 {w : List Nat} (hw : FaceWord w) : 4 ≤ w.length := hw.surv.1.1

theorem FaceWord.closed {w : List Nat} (hw : FaceWord w) : vtx w w.length = 0 := hw.surv.1.2.2.1

theorem FaceWord.vb {w : List Nat} (hw : FaceWord w) {i : Nat} (hi : i ≤ w.length) : VB (vtx w i) :=
  vtx_VB hw.surv (by have := hw.lenMax; omega) hi

theorem FaceWord.inB {w : List Nat} (hw : FaceWord w) {i : Nat} (hi : i ≤ w.length) : InB (vtx w i) :=
  (hw.vb hi).inB

theorem pk_lt {v : V3} (h : InB v) : pk v < 131072 := by unfold pk; unfold InB at h; omega

theorem FaceWord.Pv_lt {w : List Nat} (hw : FaceWord w) {i : Nat} (hi : i ≤ w.length) : Pv w i < 131072 :=
  pk_lt (hw.inB hi)

/-! ## Cyclic arcs: the face rule from any start vertex -/

theorem rotN_iterate (t : Nat) (w : List Nat) : rotate1^[t] w = rotN t w := by
  induction t with
  | zero => rfl
  | succ t ih => rw [Function.iterate_succ_apply', ih]; rfl

/-- a cyclic run of `L` letters in one plane of axis `A` whose end points are `L - 4` or less apart has vertices
of the word strictly on both sides of the plane -/
theorem cyc_face {w : List Nat} (hw : FaceWord w) {A : Nat} (hA : A < 3) {a L : Nat} (ha : a < w.length)
    (hL : L < w.length) (c : Int) (hc : ∀ k, k ≤ L → crd A (vtx w ((a + k) % w.length)) = c)
    (hd : 4 + L42.Face.l1 (vtx w a) (vtx w ((a + L) % w.length)) ≤ L) :
    (∃ k, k < w.length ∧ crd A (vtx w k) < c) ∧ (∃ k, k < w.length ∧ c < crd A (vtx w k)) := by
  have h4 := hw.len4
  have hv : ∀ k, k < w.length → vtx (rotate1^[a] w) k = vtx w ((a + k) % w.length) - vtx w a := by
    intro k hk
    rw [rotN_iterate, vtx_rotN a w (by omega) hw.closed k hk, Nat.add_comm, Nat.mod_eq_of_lt ha]
  have hcrd : ∀ u v : V3, crd A (u - v) = crd A u - crd A v := by
    intro u v; unfold crd; split_ifs <;> simp
  have hlen : (rotate1^[a] w).length = w.length := by rw [rotN_iterate, length_rotN]
  have h0 : vtx (rotate1^[a] w) 0 = 0 := Lean42.Spec.vtx_zero _
  have hbase : crd A (vtx w a) = c := by
    have := hc 0 (by omega)
    rwa [Nat.add_zero, Nat.mod_eq_of_lt ha] at this
  have key : ∀ σ : Int, (σ = 1 ∨ σ = -1) → (∀ k, k < w.length → σ * c ≤ σ * crd A (vtx w k)) → False := by
    intro σ hσ hlow
    refine hw.faces A σ hA hσ a 0 L ⟨by omega, by rw [hlen]; omega, by rw [hlen]; omega, ?_, ?_, ?_⟩
    · intro k hk
      rw [hlen] at hk
      have hz : crd A (0 : V3) = 0 := by unfold crd; split_ifs <;> simp
      rw [h0, hz, hv k hk, hcrd, hbase]
      have := hlow ((a + k) % w.length) (Nat.mod_lt _ (by omega))
      rcases hσ with rfl | rfl <;> omega
    · intro k _ hk
      have hz : crd A (0 : V3) = 0 := by unfold crd; split_ifs <;> simp
      rw [h0, hz, hv k (by omega), hcrd, hc k hk, hbase]; omega
    · have e : L42.Face.l1 (vtx (rotate1^[a] w) 0) (vtx (rotate1^[a] w) L) =
          L42.Face.l1 (vtx w a) (vtx w ((a + L) % w.length)) := by
        rw [h0, hv L hL]
        unfold L42.Face.l1
        simp only [V3.sub_x, V3.sub_y, V3.sub_z, V3.zero_x, V3.zero_y, V3.zero_z, Int.sub_zero]
      rw [e]; omega
  constructor
  · by_contra h
    push_neg at h
    exact key 1 (Or.inl rfl) fun k hk => by have := h k hk; omega
  · by_contra h
    push_neg at h
    exact key (-1) (Or.inr rfl) fun k hk => by have := h k hk; omega

/-! ## The node of a word in the Rust state -/

/-- index of the signed position `j` of the node (head `j >= 0`, tail `j < 0`) in the cyclic word -/
def idx (w : List Nat) (j : Int) : Nat := (j % (w.length : Int)).toNat

/-- the Rust state `s` shows the node of `w` with `H` head letters and `T` tail letters -/
structure FaceNode (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  hn : s.c.n.val = w.length
  hH : s.nh.val = H
  hT : s.nt.val = T
  gap : H + T < w.length
  letters : ∀ j : Int, -(T : Int) ≤ j → j < H → (s.lb.val[(60 + j).toNat]!).val = (dir w (idx w j) : Int)
  pos : ∀ j : Int, -(T : Int) ≤ j → j ≤ H → (s.pb.val[(60 + j).toNat]!).val = (Pv w (idx w j) : Int)
  occ_len : s.occ.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  occR : ∀ p, p < 131072 →
    ((s.occ.val[p]!).val ≠ 0 ↔ ∃ i, (i ≤ H ∨ w.length - T ≤ i) ∧ i ≤ w.length ∧ p = Pv w i)
  alw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true)

theorem idx_nonneg (w : List Nat) (k : Nat) (h : k < w.length) : idx w (k : Int) = k := by
  unfold idx
  rw [Int.emod_eq_of_lt (by omega) (by omega)]; simp

theorem idx_neg (w : List Nat) (k : Nat) (h1 : 1 ≤ k) (h : k ≤ w.length) : idx w (-(k : Int)) = w.length - k := by
  unfold idx
  rw [← Int.add_emod_right, Int.emod_eq_of_lt (by omega) (by omega)]; omega

theorem idx_lt (w : List Nat) (hw : 0 < w.length) (j : Int) : idx w j < w.length := by
  unfold idx
  have h1 := Int.emod_nonneg j (show (w.length : Int) ≠ 0 by omega)
  have h2 := Int.emod_lt_of_pos j (show (0 : Int) < w.length by omega)
  omega

theorem idx_add (w : List Nat) (hw : 0 < w.length) (j : Int) (t : Nat) :
    idx w (j + t) = (idx w j + t) % w.length := by
  unfold idx
  have h1 := Int.emod_nonneg j (show (w.length : Int) ≠ 0 by omega)
  obtain ⟨a, ha⟩ := Int.eq_ofNat_of_zero_le h1
  have key : (j + t) % (w.length : Int) = ((a + t) % w.length : Nat) := by
    rw [Int.natCast_emod, Int.natCast_add, ← ha, Int.emod_add_emod]
  rw [key, ha]; simp only [Int.toNat_natCast]

/-- `Rel` + `Inv` + `L42.SP.Good` (the representative's node in L42) give `FaceNode` -/
theorem faceNode_of_rel {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} {w : List Nat}
    (h : Rel s occ st N) (hI : Inv s) (hG : L42.SP.Good w occ st) (hN : w.length = N) :
    FaceNode s w st.H st.T := by
  have hgap := hG.gap
  refine ⟨by rw [hN]; exact h.hN, h.hH, h.hT, hgap, ?_, ?_, hI.occ_len, hI.allowed_len, ?_, h.alw⟩
  · intro j h1 h2
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · have hk : k < st.H := by omega
      rw [show (60 + (k : Int)).toNat = 60 + k by omega, h.hd k hk, idx_nonneg w k (by omega), hG.hd]
      rw [List.getElem!_eq_getElem?_getD, g_hdW, if_pos (by omega),
        show st.H - 1 - (st.H - 1 - k) = k by omega]
      rfl
    · by_cases h0 : k = 0
      · subst h0
        have hk : 0 < st.H := by omega
        rw [show (60 + -((0 : Nat) : Int)).toNat = 60 + 0 by omega, h.hd 0 hk,
          show (-((0 : Nat) : Int)) = ((0 : Nat) : Int) by omega, idx_nonneg w 0 (by omega), hG.hd]
        rw [List.getElem!_eq_getElem?_getD, g_hdW, if_pos (by omega),
          show st.H - 1 - (st.H - 1 - 0) = 0 by omega]
        rfl
      · have hk : k ≤ st.T := by omega
        rw [show (60 + -(k : Int)).toNat = 60 - k by omega, h.td k (by omega) hk,
          idx_neg w k (by omega) (by omega), hG.td]
        rw [List.getElem!_eq_getElem?_getD, g_tdW, if_pos (by omega),
          show w.length - st.T + (st.T - k) = w.length - k by omega]
        rfl
  · intro j h1 h2
    have head : ∀ k : Nat, k ≤ st.H → (s.pb.val[60 + k]!).val = (Pv w k : Int) := by
      intro k hk
      rw [h.hp k hk, hG.hp, List.getElem!_eq_getElem?_getD, g_hpW, if_pos (by omega),
        show st.H - (st.H - k) = k by omega]
      rfl
    rcases Int.eq_nat_or_neg j with ⟨k, rfl | rfl⟩
    · rw [show (60 + (k : Int)).toNat = 60 + k by omega, head k (by omega), idx_nonneg w k (by omega)]
    · by_cases h0 : k = 0
      · subst h0
        rw [show (60 + -((0 : Nat) : Int)).toNat = 60 + 0 by omega,
          show (-((0 : Nat) : Int)) = ((0 : Nat) : Int) by omega, head 0 (by omega), idx_nonneg w 0 (by omega)]
      · have hk : k ≤ st.T := by omega
        rw [show (60 + -(k : Int)).toNat = 60 - k by omega, h.tp k hk, idx_neg w k (by omega) (by omega), hG.tp,
          List.getElem!_eq_getElem?_getD, g_tpW, if_pos (by omega),
          show w.length - st.T + (st.T - k) = w.length - k by omega]
        rfl
  · intro p hp
    rw [h.occR p hp]
    exact hG.occ p

/-! ## Geometry -/

/-- the Rust `coord` of a vertex of the word -/
theorem coord_spec {w : List Nat} (hw : FaceWord w) {i : Nat} (hi : i ≤ w.length) (a p : Std.I32)
    (ha : 0 ≤ a.val) (ha3 : a.val < 3) (hp : p.val = (Pv w i : Int)) :
    u2rs.cfg.coord a p ⦃ r => r.val = crd a.val.toNat (vtx w i) ⦄ := by
  have hb := hw.inB hi
  have hlt := hw.Pv_lt hi
  have h0 : 0 ≤ p.val := by omega
  have h1 : p.val < 131072 := by omega
  have e : p.val.toNat = pk (vtx w i) := by unfold Pv at hp; omega
  unfold u2rs.cfg.coord
  split
  · rename_i h
    have : a.val = 0 := by rw [h]; rfl
    apply WP.spec_mono (Geometry.cx_spec p h0)
    intro r hr
    rw [hr.1, e, cx_pk hb, this]; simp [crd]
  · rename_i h
    split
    · rename_i h'
      have : a.val = 1 := by rw [h']; rfl
      apply WP.spec_mono (Geometry.cy_spec p h0)
      intro r hr
      rw [hr.1, e, cy_pk hb, this]; simp [crd]
    · rename_i h'
      have h2 : a.val ≠ 0 := fun x => h (by scalar_tac)
      have h3 : a.val ≠ 1 := fun x => h' (by scalar_tac)
      have : a.val = 2 := by omega
      apply WP.spec_mono (Geometry.cz_spec p h0 h1)
      intro r hr
      rw [hr.1, e, cz_pk hb, this]; simp [crd]

/-- Manhattan distance of two vertices -/
theorem mdist_vtx {w : List Nat} (hw : FaceWord w) {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length) :
    L42.mdist (Pv w i) (Pv w j) = L42.Face.l1 (vtx w i) (vtx w j) := by
  unfold Pv
  rw [mdist_pk (hw.inB hi) (hw.inB hj)]
  unfold L42.Face.l1
  omega

theorem mdist_vtx_spec {w : List Nat} (hw : FaceWord w) {i j : Nat} (hi : i ≤ w.length) (hj : j ≤ w.length)
    (p q : Std.I32) (hp : p.val = (Pv w i : Int)) (hq : q.val = (Pv w j : Int)) :
    u2rs.cfg.mdist p q ⦃ r => r.val = (L42.Face.l1 (vtx w i) (vtx w j) : Int) ⦄ := by
  have h1 := hw.Pv_lt hi
  have h2 := hw.Pv_lt hj
  apply WP.spec_mono (Geometry.mdist_spec p q ⟨by omega, by omega⟩ ⟨by omega, by omega⟩)
  intro r hr
  rw [hr, show p.val.toNat = Pv w i by omega, show q.val.toNat = Pv w j by omega, mdist_vtx hw hi hj]

theorem l1_comm (a b : V3) : L42.Face.l1 a b = L42.Face.l1 b a := by unfold L42.Face.l1; omega

end U2rs.Face
