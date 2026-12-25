/-
  L42.Witnesses — for every target K (but one, `unwitnessed`) a lattice polygon with exactly `L` edges whose colouring counts are
  allowed.  So no list of counts in `targets` is so wrong that a polygon of the claimed length fails it,
  and `TopHypQ` is not asked of counts that no such polygon has.

  The data (L42/WitnessData.lean) holds the word of every polygon and, for every quandle, the certificate
  of `countCert` (`elimCert` computes it with `for` loops the kernel cannot run, so it is written out; the
  kernel checks it with `certOk`).  The words come from BFACF annealing of the polygons of
  L42/TargetsTest.lean, which keeps the knot type; that the word has the knot type of the name is not
  proved here.  Regenerate with tools/witness_gen.py.
-/
import L42.WitnessPart28

namespace L42
open L42.Col Lean42.Spec

private theorem lengths_ok : (targets.length == witnesses.length && decide (targets.length ≤ 116)) = true := by
  decide +kernel

theorem witnesses_ok :
    (targets.length == witnesses.length && (targets.zip witnesses).all fun p => entryOk p.1 p.2) = true := by
  have hlen := lengths_ok
  simp only [Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq] at hlen ⊢
  refine ⟨hlen.1, List.all_eq_true.2 fun x hx => ?_⟩
  have hc : ∀ k < 29, chunkOk k = true := by
    intro k hk
    match k, hk with
    | 0, _ => exact witnessChunk0
    | 1, _ => exact witnessChunk1
    | 2, _ => exact witnessChunk2
    | 3, _ => exact witnessChunk3
    | 4, _ => exact witnessChunk4
    | 5, _ => exact witnessChunk5
    | 6, _ => exact witnessChunk6
    | 7, _ => exact witnessChunk7
    | 8, _ => exact witnessChunk8
    | 9, _ => exact witnessChunk9
    | 10, _ => exact witnessChunk10
    | 11, _ => exact witnessChunk11
    | 12, _ => exact witnessChunk12
    | 13, _ => exact witnessChunk13
    | 14, _ => exact witnessChunk14
    | 15, _ => exact witnessChunk15
    | 16, _ => exact witnessChunk16
    | 17, _ => exact witnessChunk17
    | 18, _ => exact witnessChunk18
    | 19, _ => exact witnessChunk19
    | 20, _ => exact witnessChunk20
    | 21, _ => exact witnessChunk21
    | 22, _ => exact witnessChunk22
    | 23, _ => exact witnessChunk23
    | 24, _ => exact witnessChunk24
    | 25, _ => exact witnessChunk25
    | 26, _ => exact witnessChunk26
    | 27, _ => exact witnessChunk27
    | 28, _ => exact witnessChunk28
    | k + 29, h => omega
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
  have h64 : i < 116 := by rw [List.length_zip] at hi; omega
  refine List.all_eq_true.1 (hc (i / 4) (by omega)) _ (List.mem_iff_getElem.2 ⟨i % 4, ?_, ?_⟩)
  · rw [List.length_take, List.length_drop]; omega
  · rw [List.getElem_take, List.getElem_drop]
    congr 1
    omega

theorem witnessOk_sound (t : Target) (w : Witness) (h : witnessOk t w = true) :
    IsPolygon w.word ∧ w.word.length = t.L ∧
      ∀ qa ∈ t.qs, ∃ D cs, diagram D w.word = some cs ∧ colCount qa.1 cs ∈ qa.2 := by
  unfold witnessOk at h
  simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at h
  obtain ⟨⟨hP, hL⟩, hm⟩ := h
  refine ⟨hP, hL, fun qa hqa => ?_⟩
  split at hm
  · cases hm
  · rename_i cs hcs
    obtain ⟨D, _, hD⟩ := firstDiagram_some w.word cs hcs
    simp only [Bool.and_eq_true, beq_iff_eq] at hm
    obtain ⟨hlen, hall⟩ := hm
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hqa
    have hz : i < (t.qs.zip w.certs).length := by rw [List.length_zip]; omega
    have := List.all_eq_true.1 hall _ (List.getElem_mem hz)
    rw [List.getElem_zip] at this
    simp only [Bool.and_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this
    obtain ⟨⟨hp, hc⟩, hin⟩ := this
    have hcount := count_cert hc hp
    exact ⟨D, cs, hD, by unfold colCount; rw [hcount]; exact hin⟩

/-- **every target but `unwitnessed` has a polygon of exactly the claimed length whose counts are
    allowed** -/
theorem every_target_has_witness (t : Target) (ht : t ∈ targets) (hname : t.name ≠ unwitnessed) :
    ∃ w : List Nat, IsPolygon w ∧ w.length = t.L ∧
      ∀ qa ∈ t.qs, ∃ D cs, diagram D w = some cs ∧ colCount qa.1 cs ∈ qa.2 := by
  have h := witnesses_ok
  simp only [Bool.and_eq_true, beq_iff_eq] at h
  obtain ⟨hlen, hall⟩ := h
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ht
  have hz : i < (targets.zip witnesses).length := by rw [List.length_zip]; omega
  have := List.all_eq_true.1 hall _ (List.getElem_mem hz)
  rw [List.getElem_zip] at this
  dsimp only at this
  cases hw : witnesses[i]'(by omega) with
  | none =>
    rw [hw] at this
    exact absurd (beq_iff_eq.1 this) hname
  | some w =>
    rw [hw] at this
    exact ⟨_, witnessOk_sound _ _ this⟩

end L42
