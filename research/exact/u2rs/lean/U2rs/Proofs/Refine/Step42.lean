import U2rs.Proofs.Refine.Rel2

/-! # What an accepted L42 step says, part by part -/

set_option maxRecDepth 20000

open L42 Lean42.Spec

namespace U2rs.Refine
open U2rs

theorem tauStep_sub (occ : Array Bool) (N : Nat) (s1 : St) (nx : Nat) (p : List Ob) :
    ∀ ob ∈ p, ob ∈ (tauStep occ N s1 nx p).2 := by
  intro ob hob
  unfold tauStep
  split
  · exact hob
  · split
    · exact hob
    · dsimp only
      split
      · exact hob
      · exact List.mem_cons_of_mem _ hob
    · exact hob

/-- the parts of an accepted head step (`-plane`, `-aotp`, `-face` off) -/
theorem headStep_parts {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat}
    (h : headStep occ N s d R false false false = some s') :
    headCheap occ N s d R = true ∧ startOkL s 0 d = true ∧ ∃ P1 P2,
      addCurtain occ (mv s.hdE d) d false s.backL s.backV (s.pend.filter fun ob => !(ob.contains (mv s.hdE d))) = some P1 ∧
      addCorner occ (mv s.hdE d)
        (if s.H ≥ 1 then cornerSite (s.hd.headD 0) d (s.hp.getD 1 0) (mv s.hdE d) else none) P1 = some P2 ∧
      (∀ ob ∈ P2, ob ∈ s'.pend) ∧ s'.pend.all (fine occ (mv s.hdE d) (mv s.hdE d) s.tlE (R - 1)) = true ∧
      aotOk N s'.c (mv s.hdE d) s.tlE s'.pend = true ∧
      s'.H = s.H + 1 ∧ s'.T = s.T ∧ s'.hp = mv s.hdE d :: s.hp ∧ s'.hd = d :: s.hd ∧ s'.tp = s.tp ∧
      s'.td = s.td ∧ s'.c = s.c.inc (axis d) := by
  unfold headStep at h
  split at h
  · simp at h
  rename_i hch
  split at h
  · simp at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hst
  split at h
  · simp at h
  rename_i p1 hp1
  split at h
  · simp at h
  rename_i p2 hp2
  split at h
  · rename_i hob
    simp only [Option.some.injEq] at h
    subst h
    rw [Bool.and_eq_true] at hob
    obtain ⟨ho, ha⟩ := hob
    unfold oblOk at ho
    rw [Bool.and_eq_true] at ho
    refine ⟨by simpa using hch, ?_, p1, p2, hp1, hp2, tauStep_sub _ _ _ _ _, ho.1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold startOkL
      rw [if_pos rfl]
      simp only [Bool.not_eq_true] at hst
      have h2 : s.H = 0 → 1 ≤ s.T → d < rv (s.td.getLast?.getD 0) := by simpa using hst
      simp only [Bool.not_and, Bool.not_not, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases a : s.H = 0
      · by_cases b : 1 ≤ s.T
        · exact Or.inr (h2 a b)
        · exact Or.inl (Or.inr b)
      · exact Or.inl (Or.inl a)
    · exact ha
  · simp at h

/-- the parts of an accepted tail step -/
theorem tailStep_parts {occ : Array Bool} {N : Nat} {s s' : St} {e R : Nat}
    (h : tailStep occ N s e R false false false = some s') :
    tailCheap occ N s e R = true ∧ startOkL s 1 e = true ∧ ∃ P1 P2,
      addCurtain occ (back s.tlE e) e true s.fwdL s.fwdV (s.pend.filter fun ob => !(ob.contains (back s.tlE e))) = some P1 ∧
      addCorner occ (back s.tlE e)
        (if s.T ≥ 1 then cornerSite e (s.td.headD 0) (back s.tlE e) (s.tp.getD 1 0) else none) P1 = some P2 ∧
      (∀ ob ∈ P2, ob ∈ s'.pend) ∧ s'.pend.all (fine occ (back s.tlE e) s.hdE (back s.tlE e) (R - 1)) = true ∧
      aotOk N s'.c s.hdE (back s.tlE e) s'.pend = true ∧
      s'.H = s.H ∧ s'.T = s.T + 1 ∧ s'.hp = s.hp ∧ s'.hd = s.hd ∧ s'.tp = back s.tlE e :: s.tp ∧
      s'.td = e :: s.td ∧ s'.c = s.c.inc (axis e) := by
  unfold tailStep at h
  split at h
  · simp at h
  rename_i hch
  split at h
  · simp at h
  dsimp only at h
  split at h
  · simp at h
  rename_i hst
  split at h
  · simp at h
  rename_i p1 hp1
  split at h
  · simp at h
  rename_i p2 hp2
  split at h
  · rename_i hob
    simp only [Option.some.injEq] at h
    subst h
    rw [Bool.and_eq_true] at hob
    obtain ⟨ho, ha⟩ := hob
    unfold oblOk at ho
    rw [Bool.and_eq_true] at ho
    refine ⟨by simpa using hch, ?_, p1, p2, hp1, hp2, tauStep_sub _ _ _ _ _, ho.1, ?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · unfold startOkL
      rw [if_neg (by decide)]
      simp only [Bool.not_eq_true] at hst
      have h2 : s.T = 0 → 1 ≤ s.H → s.hd.getLast?.getD 0 < rv e := by simpa using hst
      simp only [Bool.not_and, Bool.not_not, Bool.or_eq_true, Bool.not_eq_true', decide_eq_false_iff_not, decide_eq_true_eq]
      by_cases a : s.T = 0
      · by_cases b : 1 ≤ s.H
        · exact Or.inr (h2 a b)
        · exact Or.inl (Or.inr b)
      · exact Or.inl (Or.inl a)
    · exact ha
  · simp at h

/-- the first letter of a word of the class is not `u` -/
theorem dir0_ne4 {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) : dir w 0 ≠ 4 := by
  intro h4
  have hl := L42.SP.len4 hS hN
  have h := hS.2.2.1
  have h6 := hS.1.2.1
  have hlast : dir w (w.length - 1) = 4 := by
    have := L42.SP.dir_lt h6 (w.length - 1)
    rw [h4] at h; unfold rev at h
    split at h <;> omega
  have hb := L42.SP.back_Pv hS hN (p := w.length) (by omega) (le_refl _)
  have hPN : L42.SP.Pv w w.length = ORG := by unfold L42.SP.Pv; rw [hS.1.2.2.1, L42.SP.ORG_eq]
  rw [hPN, hlast] at hb
  have ha : allowed (L42.SP.Pv w (w.length - 1)) = true :=
    L42.SP.allowed_vtx hS hN (by omega) (by omega)
  rw [← hb] at ha
  revert ha
  have : back ORG 4 = ORG - 4096 := by decide
  rw [this, L42.TreeL42.allowed_ORG_down]
  simp

end U2rs.Refine
