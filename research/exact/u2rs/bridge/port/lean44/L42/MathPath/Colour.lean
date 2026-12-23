import L42.MathPath.ColourDefs

/-!
  L42.MathPath.Colour -- the colour counts of the linear Alexander quandles are knot invariants (`ColourStmt`), from
  the two bridges `RegStmt`/`BridgeStmt` (ColourBridge.lean) and `CodeStmt` (ColourCode.lean).

  * `equiv_split`: an `Equiv` of polygons is an orientation-preserving `EqP`, or `EqP` to the reverse.
  * `colP_eqP`: the colouring count of polygons is invariant under `EqP` when both ends are regular
    (any finite quandle; `Lean42.colP_equiv` is the case Z/7).
-/

namespace Lean42.MathPath
open Lean42 Lean42.Spec

/-! ## Orientation-preserving equivalence -/

/-- Delta-moves, rotations and translations: the moves of `Step` other than the reversal -/
inductive NStep : List Pt → List Pt → Prop
  | delta {P Q : List Pt} : DeltaMove P Q → NStep P Q
  | rot (P : List Pt) : NStep P (P.rotate 1)
  | trans (P : List Pt) (t : Pt) : NStep P (P.map (· + t))

/-- equivalence of polygons without reversal -/
def EqP (P Q : List Pt) : Prop := Relation.ReflTransGen (fun X Y => NStep X Y ∨ NStep Y X) P Q

theorem eqP_symm {P Q : List Pt} (h : EqP P Q) : EqP Q P := by
  haveI : Std.Symm (fun X Y : List Pt => NStep X Y ∨ NStep Y X) := ⟨fun _ _ h => Or.symm h⟩
  exact Std.Symm.symm (r := Relation.ReflTransGen (fun X Y : List Pt => NStep X Y ∨ NStep Y X)) _ _ h

theorem eqP_trans {P Q R : List Pt} (h1 : EqP P Q) (h2 : EqP Q R) : EqP P R :=
  Relation.ReflTransGen.trans h1 h2

theorem pset_rev (L : List Pt) : pset L.reverse = pset L := by
  ext x
  simp only [pset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, hx⟩
    exact ⟨(e.2, e.1), mem_edges_reverse.1 he, by simpa [seg_swap] using hx⟩
  · rintro ⟨e, he, hx⟩
    exact ⟨(e.2, e.1), mem_edges_reverse.2 (by simpa using he), by simpa [seg_swap] using hx⟩

theorem pset_rot1 (L : List Pt) : pset (L.rotate 1) = pset L := by
  ext x
  simp only [pset, Set.mem_setOf_eq]
  constructor
  · rintro ⟨e, he, hx⟩; exact ⟨e, mem_edges_rotate.1 he, hx⟩
  · rintro ⟨e, he, hx⟩; exact ⟨e, mem_edges_rotate.2 he, hx⟩

theorem eqP_rot (P : List Pt) (k : ℕ) : EqP P (P.rotate k) := by
  induction k with
  | zero => simp only [List.rotate_zero]; exact Relation.ReflTransGen.refl
  | succ k ih =>
    refine ih.tail (Or.inl ?_)
    have := NStep.rot (P.rotate k)
    rwa [List.rotate_rotate] at this

theorem pset_rot (L : List Pt) (k : ℕ) : pset (L.rotate k) = pset L := by
  induction k with
  | zero => simp
  | succ k ih => rw [← List.rotate_rotate, pset_rot1, ih]

theorem simple_rot {L : List Pt} (h : Simple L) (k : ℕ) : Simple (L.rotate k) := by
  induction k with
  | zero => simpa using h
  | succ k ih => rw [← List.rotate_rotate]; exact ih.rotate

theorem tri_swap_ab (a b c : Pt) : tri b a c = tri a b c := by
  have h : ∀ u v w : Pt, tri v u w ⊆ tri u v w := by
    intro u v w x hx
    rw [mem_tri] at hx ⊢
    obtain ⟨s, t, h1, h2, h3, rfl⟩ := hx
    refine ⟨1 - s - t, t, by linarith, h2, by linarith, ?_⟩
    ext i
    simp only [Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]
    ring
  exact Set.Subset.antisymm (h a b c) (h b a c)

/-- the reverse of a Delta-move is a Delta-move, up to rotation -/
theorem eqP_rev_delta {P Q : List Pt} (h : DeltaMove P Q) : EqP P.reverse Q.reverse := by
  obtain ⟨a, b, c, R, rfl, rfl, hP, hQ, hT⟩ := h
  have e1 : (a :: b :: R).reverse.rotate R.length = b :: a :: R.reverse := by
    have := List.rotate_append_length_eq R.reverse [b, a]
    simpa using this
  have e2 : (a :: c :: b :: R).reverse.rotate R.length = b :: c :: a :: R.reverse := by
    have := List.rotate_append_length_eq R.reverse [b, c, a]
    simpa using this
  have hd : DeltaMove (b :: a :: R.reverse) (b :: c :: a :: R.reverse) := by
    refine ⟨b, a, c, R.reverse, rfl, rfl, ?_, ?_, ?_⟩
    · rw [← e1]; exact simple_rot hP.reverse _
    · rw [← e2]; exact simple_rot hQ.reverse _
    · rw [← e1, pset_rot, pset_rev, tri_swap_ab, hT, seg_swap]
  refine eqP_trans (eqP_rot _ R.length) (eqP_trans ?_ (eqP_symm (eqP_rot _ R.length)))
  rw [e1, e2]
  exact Relation.ReflTransGen.single (Or.inl (NStep.delta hd))

theorem eqP_rev_step {P Q : List Pt} (h : NStep P Q) : EqP P.reverse Q.reverse := by
  cases h with
  | delta hd => exact eqP_rev_delta hd
  | rot =>
    cases P with
    | nil => exact Relation.ReflTransGen.refl
    | cons a R =>
      have e : ((a :: R).rotate 1).reverse.rotate 1 = (a :: R).reverse := by simp
      rw [← e]
      exact eqP_symm (eqP_rot _ 1)
  | trans t =>
    rw [← List.map_reverse]
    exact Relation.ReflTransGen.single (Or.inl (NStep.trans _ t))

theorem eqP_rev {P Q : List Pt} (h : EqP P Q) : EqP P.reverse Q.reverse := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ h ih =>
    rcases h with h | h
    · exact eqP_trans ih (eqP_rev_step h)
    · exact eqP_trans ih (eqP_symm (eqP_rev_step h))

/-- an `Equiv` is an `EqP`, or an `EqP` to the reverse (the reversal steps are the only others) -/
theorem equiv_split {P Q : List Pt} (h : Lean42.Equiv P Q) : EqP P Q ∨ EqP P Q.reverse := by
  have step : ∀ {X Y : List Pt}, Step X Y → EqP X Y ∨ EqP X Y.reverse := by
    intro X Y h
    cases h with
    | delta hd => exact Or.inl (Relation.ReflTransGen.single (Or.inl (NStep.delta hd)))
    | rot => exact Or.inl (Relation.ReflTransGen.single (Or.inl (NStep.rot _)))
    | rev => right; rw [List.reverse_reverse]; exact Relation.ReflTransGen.refl
    | trans t => exact Or.inl (Relation.ReflTransGen.single (Or.inl (NStep.trans _ t)))
  induction h with
  | rel x y h => exact step h
  | refl x => exact Or.inl Relation.ReflTransGen.refl
  | symm x y _ ih =>
    rcases ih with h | h
    · exact Or.inl (eqP_symm h)
    · right
      have := eqP_rev h
      rw [List.reverse_reverse] at this
      exact eqP_symm this
  | trans x y z _ _ h1 h2 =>
    rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
    · exact Or.inl (eqP_trans h1 h2)
    · exact Or.inr (eqP_trans h1 h2)
    · exact Or.inr (eqP_trans h1 (eqP_rev h2))
    · left
      have := eqP_rev h2
      rw [List.reverse_reverse] at this
      exact eqP_trans h1 this

/-- wpoly of the reversed word is the reversed polygon, up to `EqP` -/
theorem wpoly_revWord_eqP {w : List ℕ} (h : IsPolygon w) : EqP (wpoly (revWord w)) (wpoly w).reverse := by
  rw [isPolygon_iff] at h
  obtain ⟨h4, hl, hc, hnd⟩ := h
  obtain ⟨d, ds, hdd⟩ : ∃ d ds, w = d :: ds := by
    cases w with
    | nil => simp at h4
    | cons d ds => exact ⟨d, ds, rfl⟩
  rw [wpoly_rev hl hc d ds hdd]
  exact eqP_symm (eqP_rot _ _)

/-! ## Invariance of the count -/

theorem nstep_colP (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (α β : ℚ) {P Q : List Pt}
    (h : NStep P Q) (gP : Gen α β (edges P)) (gQ : Gen α β (edges Q))
    (hT : ∀ a b c L, P = a :: b :: L → Q = a :: c :: b :: L → ¬ Coll a b c → Odet α β a b c ≠ 0) :
    colP R α β P = colP R α β Q := by
  cases h with
  | delta hd =>
    obtain ⟨a, b, c, L, rfl, rfl, hP', hQ', hTr⟩ := hd
    unfold colP
    by_cases hC : Coll a b c
    · exact delta_coll hP' hQ' hC gP gQ R
    · exact delta_colEq hP' hQ' hTr (hT a b c L rfl rfl hC) gP gQ R
  | rot => exact (colP_rotate R α β P gP.pdist).symm
  | trans t => exact (colP_translate R α β t P).symm

theorem NStep.step {P Q : List Pt} (h : NStep P Q) : Step P Q := by
  cases h with
  | delta hd => exact Step.delta hd
  | rot => exact Step.rot _
  | trans t => exact Step.trans _ t

theorem chain_colPN (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (α β : ℚ) (Vs : List Pt)
    (hTri : TriOK α β Vs) :
    ∀ (l : List (List Pt)) (P : List Pt), List.IsChain (fun X Y => NStep X Y ∨ NStep Y X) (P :: l) →
      (∀ X ∈ P :: l, Gen α β (edges X)) → (∀ X ∈ P :: l, ∀ x ∈ X, x ∈ Vs) →
      colP R α β P = colP R α β ((P :: l).getLast (List.cons_ne_nil _ _)) := by
  intro l
  induction l with
  | nil => intro P _ _ _; rfl
  | cons Q l ih =>
    intro P hch hG hV
    rw [List.isChain_cons_cons] at hch
    have gP := hG P List.mem_cons_self
    have gQ := hG Q (List.mem_cons_of_mem _ List.mem_cons_self)
    have vP := hV P List.mem_cons_self
    have vQ := hV Q (List.mem_cons_of_mem _ List.mem_cons_self)
    have e1 : colP R α β P = colP R α β Q := by
      rcases hch.1 with h | h
      · refine nstep_colP R α β h gP gQ ?_
        intro a b c L hPe hQe hC
        exact hTri a (vP a (by rw [hPe]; simp)) b (vP b (by rw [hPe]; simp)) c (vQ c (by rw [hQe]; simp)) hC
      · refine (nstep_colP R α β h gQ gP ?_).symm
        intro a b c L hQe hPe hC
        exact hTri a (vQ a (by rw [hQe]; simp)) b (vQ b (by rw [hQe]; simp)) c (vP c (by rw [hPe]; simp)) hC
    rw [e1, ih Q hch.2 (fun X hX => hG X (List.mem_cons_of_mem _ hX))
      (fun X hX => hV X (List.mem_cons_of_mem _ hX))]
    simp

/-- invariance of the count under `EqP`, for regular ends -/
theorem colP_eqP (R : Type) [Quandle R] [Fintype R] [DecidableEq R] [Inhabited R] (D1 D2 : ℚ)
    {P Q : List Pt} (hE : EqP P Q) (hP : Simple P) (hRP : Reg D1 D2 (edges P)) (hRQ : Reg D1 D2 (edges Q)) :
    colP R D1 D2 P = colP R D1 D2 Q := by
  obtain ⟨l, hch, hlast⟩ := List.exists_isChain_cons_of_relationReflTransGen hE
  have hS := chain_simple l P (hch.imp fun X Y h => h.imp NStep.step NStep.step) hP
  obtain ⟨k, B, hB⟩ := exists_dir (P :: l) hS (P :: l).flatten D1 D2
  obtain ⟨e1, he1, h1⟩ := Opn.gevs_open D1 D2 1 k (edges P) hRP
  obtain ⟨e2, he2, h2⟩ := Opn.gevs_open D1 D2 1 k (edges Q) hRQ
  obtain ⟨ε, hε0, hεδ, hεB⟩ := exists_small_not_mem B (lt_min he1 he2)
  obtain ⟨hReg, hTri⟩ := hB ε hεB
  have hc := chain_colPN R (D1 + ε) (D2 + k * ε) (P :: l).flatten hTri l P hch (fun X hX => (hReg X hX).gen)
    (fun X hX x hx => List.mem_flatten.2 ⟨X, hX, hx⟩)
  rw [hlast] at hc
  have g1 := h1 ε hε0 (lt_of_lt_of_le hεδ (min_le_left _ _))
  have g2 := h2 ε hε0 (lt_of_lt_of_le hεδ (min_le_right _ _))
  rw [mul_one, mul_comm ε k] at g1 g2
  unfold colP at hc ⊢
  rw [← g1, ← g2]
  exact hc

theorem codeCount_nil (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S)
    [NeZero q.p] : codeCount q S hS [] = q.p ^ q.k := by
  have h : codeS [] = [] := by simp [codeS, sortedS, passagesS]
  unfold codeCount
  rw [h]
  have hc : Fintype.card (LinQ q S hS) = q.p ^ q.k := by
    show Fintype.card (Fin q.k → ZMod q.p) = _
    simp [ZMod.card]
  unfold colG names gtr
  simp [sumOver, hc]

theorem colCount_nil (q : L42.Col.LQ) : L42.Col.colCount q [] = 1 := by
  simp [L42.Col.colCount, L42.Col.allVecs, L42.Col.qRows, L42.Col.solvesB]
  all_goals rfl

/-- the value of a reference word: its count is the colouring count, nonempty, and the polygon count -/
theorem ref_value (hB : BridgeStmt) (hK : CodeStmt) (q : L42.Col.LQ) (S : Fin q.k → Fin q.k → ZMod q.p) (hS : LQInv q S) [NeZero q.p]
    (hp : 0 < q.p) {D : V3} (hD : D ∈ L42.Col.colDirs) {u : List ℕ} (hu : IsPolygon u)
    {c : List L42.Col.Crossing} (hc : L42.Col.diagram D u = some c) {v : ℕ}
    (hv : L42.Col.countCert q c = some v) (hbig : q.p ^ q.k < v) :
    L42.Col.colCount q c = v ∧ c ≠ [] ∧ qCount q S hS (dA D.x D.z) (dA D.y D.z) (wpoly u) = v := by
  have hcv := L42.Col.countCert_sound q c v hp hv
  have hne : c ≠ [] := by
    rintro rfl
    rw [colCount_nil] at hcv
    have h1 : 1 ≤ q.p ^ q.k := Nat.one_le_pow _ _ hp
    rw [← hcv] at hbig
    exact absurd hbig (not_lt.2 h1)
  refine ⟨hcv, hne, ?_⟩
  rw [qCount, hB _ D u c hD hu hc]
  exact (hK q S hS D u c hD hu hc hne).symm.trans hcv

/-- one entry of the refCheck test gives a regular diagram with an allowed count -/
theorem refCheck_one (q : L42.Col.LQ) (allowed : List ℕ) (D : V3) (x : List ℕ)
    (h : (match L42.Col.diagram D x with
        | none => false
        | some cs => match L42.Col.countCert q cs with
          | none => false
          | some v => allowed.contains v) = true) :
    ∃ c : List L42.Col.Crossing, L42.Col.diagram D x = some c ∧
      ∃ v, L42.Col.countCert q c = some v ∧ allowed.contains v = true := by
  cases hd : L42.Col.diagram D x with
  | none => simp [hd] at h
  | some c =>
    cases hc : L42.Col.countCert q c with
    | none => simp [hd, hc] at h
    | some v => exact ⟨c, rfl, v, hc, by simpa [hd, hc] using h⟩

/-- the reference images of the refCheck test -/
theorem refCheck_spec {q : L42.Col.LQ} {allowed : List ℕ} {w0 : List ℕ}
    (h : refCheck q allowed w0 = true) {D : V3} (hD : D ∈ L42.Col.colDirs) {s : ℕ} (hs : s < 48)
    {w : List ℕ} (hw : w = w0.map (Certs.symF s) ∨ w = revWord (w0.map (Certs.symF s))) :
    ∃ c : List L42.Col.Crossing, L42.Col.diagram D w = some c ∧
      ∃ v, L42.Col.countCert q c = some v ∧ allowed.contains v = true := by
  unfold refCheck at h
  have h1 := List.all_eq_true.1 h D hD
  have h2 := List.all_eq_true.1 h1 s (List.mem_range.2 hs)
  have h3 : ∀ x ∈ [w0.map (Certs.symF s), revWord (w0.map (Certs.symF s))],
      (match L42.Col.diagram D x with
        | none => false
        | some cs => match L42.Col.countCert q cs with
          | none => false
          | some v => allowed.contains v) = true := fun x hx => List.all_eq_true.1 h2 x hx
  rcases hw with rfl | rfl
  · exact refCheck_one q allowed D _ (h3 (w0.map (Certs.symF s)) (by simp))
  · exact refCheck_one q allowed D _ (h3 (revWord (w0.map (Certs.symF s))) (by simp))

/-! ## The theorem -/

/-- **Colour.lean: the colour counts are knot invariants.** -/
theorem colour (hReg : RegStmt) (hB : BridgeStmt) (hK : CodeStmt) : ColourStmt := by
  intro t w0 hw0 hq qa hqa D hD w cs hT hdiag
  obtain ⟨hvalid, href, hbig⟩ := hq qa hqa
  obtain ⟨hp1, S, hS0⟩ := hvalid
  have hS : LQInv qa.1 S := hS0
  haveI : NeZero qa.1.p := ⟨by omega⟩
  have hp0 : 0 < qa.1.p := by omega
  obtain ⟨hpoly, f, hf, hE⟩ := hT
  obtain ⟨s, hs, hfs⟩ := isSym_table f hf
  have hsym : symMat f = symMat (Certs.symF s) := by
    funext x
    simp only [symMat, hfs 0 (by decide), hfs 2 (by decide), hfs 4 (by decide)]
  have hsymS : IsSym (Certs.symF s) := SymClass.symF_isSym s hs
  have hQ : (wpoly w0).map (symMat f) = wpoly (w0.map (Certs.symF s)) := by
    rw [hsym, wpoly_map hsymS w0 hw0.2.1]
  rw [hQ] at hE
  have hpolyS : IsPolygon (w0.map (Certs.symF s)) := isPolygon_map hsymS hw0
  have hpolyR : IsPolygon (revWord (w0.map (Certs.symF s))) := isPolygon_rev hpolyS
  obtain ⟨c1, hd1, v1, hk1, hv1⟩ := refCheck_spec href hD hs (w := w0.map (Certs.symF s)) (Or.inl rfl)
  obtain ⟨c2, hd2, v2, hk2, hv2⟩ :=
    refCheck_spec href hD hs (w := revWord (w0.map (Certs.symF s))) (Or.inr rfl)
  have hv1' : v1 ∈ qa.2 := by simpa using hv1
  have hv2' : v2 ∈ qa.2 := by simpa using hv2
  obtain ⟨-, -, hq1⟩ := ref_value hB hK qa.1 S hS hp0 hD hpolyS hd1 hk1 (hbig v1 hv1')
  obtain ⟨-, -, hq2⟩ := ref_value hB hK qa.1 S hS hp0 hD hpolyR hd2 hk2 (hbig v2 hv2')
  -- the count of the word `w` is the count of a reference word
  have hval : ∃ v ∈ qa.2, qCount qa.1 S hS (dA D.x D.z) (dA D.y D.z) (wpoly w) = v := by
    rcases equiv_split hE with hA | hB
    · refine ⟨v1, hv1', ?_⟩
      rw [← hq1]
      exact colP_eqP (LinQ qa.1 S hS) (dA D.x D.z) (dA D.y D.z) hA (simple_wpoly hpoly) (hReg D _ _ hD hpoly hdiag) (hReg D _ _ hD hpolyS hd1)
    · refine ⟨v2, hv2', ?_⟩
      rw [← hq2]
      have hB2 : EqP (wpoly w) (wpoly (revWord (w0.map (Certs.symF s)))) :=
        eqP_trans hB (eqP_symm (wpoly_revWord_eqP hpolyS))
      exact colP_eqP (LinQ qa.1 S hS) (dA D.x D.z) (dA D.y D.z) hB2 (simple_wpoly hpoly) (hReg D _ _ hD hpoly hdiag) (hReg D _ _ hD hpolyR hd2)
  obtain ⟨v, hv, hqv⟩ := hval
  have hcs : codeCount qa.1 S hS cs = v := (hB _ D w cs hD hpoly hdiag).symm.trans hqv
  have hbv := hbig v hv
  have hne : cs ≠ [] := by
    rintro rfl
    rw [codeCount_nil] at hcs
    rw [hcs] at hbv
    exact lt_irrefl _ hbv
  rw [hK qa.1 S hS D w cs hD hpoly hdiag hne, hcs]
  exact hv

end Lean42.MathPath
