/-
  Lean42.FanA0 -- a fan step with no critical point between the rays (case A0).

  The polygon before the step has the edges `(z, b*) :: post` and after it `(z, z') :: (z', b*) :: post`, with
  `post = (b*, b) :: E ++ T`, `T` the fan edges from `a` to `z` along the boundary.  If no critical point has a slope
  strictly between the rays, every fan edge of `post` is inert and every edge of `E` is a passing strand; two edges of
  `post` share no point inside the fan triangle; so the local lemma `localA0` applies and the step is a sequence of
  Reidemeister moves (`ColEq`).
-/
import Lean42.FanStep

set_option autoImplicit false

namespace Lean42

section perm
variable {α β : ℚ}

theorem gen_perm {L L' : List Edge} (h : L.Perm L') (hG : Gen α β L) : Gen α β L' where
  vert := fun e he => hG.vert e (h.mem_iff.2 he)
  nonadj := fun e he f hf => hG.nonadj e (h.mem_iff.2 he) f (h.mem_iff.2 hf)
  adj := fun e he f hf => hG.adj e (h.mem_iff.2 he) f (h.mem_iff.2 hf)
  pdist := by
    intro e he
    have := hG.pdist e (h.mem_iff.2 he)
    unfold evOn at this ⊢
    exact ((h.filterMap _).map Prod.fst).nodup_iff.1 this

end perm

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem FanCtx.pw_fan (F : FanCtx α β a b c R s) (FL : List Edge) (hpw : FL.Pairwise (NX α β))
    (hk : ∀ h ∈ FL, FK α β a b c R s h) : (FL ++ Ech a b R).Pairwise (GM α β) := by
  have hEnd : (Ech a b R).Nodup := chain_nodup F.ndE
  have hEpw : (Ech a b R).Pairwise (GM α β) :=
    (List.nodup_iff_pairwise_ne.1 hEnd).imp_of_mem (fun he hf hne => gm_of_gen F.hG' (F.memE' he) (F.memE' hf) hne)
  rw [List.pairwise_append]
  exact ⟨hpw.imp (fun h => h.gm), hEpw, fun h hh e he => (F.gm_EF (hk h hh) he).symm⟩

theorem FanCtx.nodup_fan (F : FanCtx α β a b c R s) (FL : List Edge) (hpw : FL.Pairwise (NX α β))
    (hk : ∀ h ∈ FL, FK α β a b c R s h) : (FL ++ Ech a b R).Nodup :=
  (F.pw_fan FL hpw hk).imp (fun h => h.ne)

theorem nx_all {FL : List Edge} (hpw : FL.Pairwise (NX α β)) :
    ∀ f ∈ FL, ∀ g ∈ FL, f ≠ g → NX α β f g := by
  have hsym : FL.Pairwise (fun e f => NX α β e f ∧ NX α β f e) := hpw.imp (fun h => ⟨h, h.symm⟩)
  haveI : Std.Symm (fun e f => NX α β e f ∧ NX α β f e) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
  exact fun f hf g hg hne => (hsym.forall hf hg hne).1

variable {F : FanCtx α β a b c R s} {z z' : Pt} {onAC : Bool} {θ θ' : ℚ}

theorem GStep.z_ne (St : GStep F z z' onAC θ θ') : z ≠ z' := by
  intro h
  have h1 := St.hτ; have h2 := St.hτ'
  rw [h] at h1
  have : θ = θ' := h1.symm.trans h2
  have hθθ : θ' < θ := by
    have := St.hsh; cases onAC <;> simp only [FanShape] at this <;> exact this.2.2.2
  linarith

/-- **Case A0.** -/
theorem GStep.stepA0 (St : GStep F z z' onAC θ θ')
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    (T : List Edge)
    (hpwB : (T ++ [(z, lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkB : ∀ h ∈ T ++ [(z, lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hpwA : (T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)]).Pairwise (NX α β))
    (hkA : ∀ h ∈ T ++ [(z, z'), (z', lerp3 a b s), (lerp3 a b s, b)], FK α β a b c R s h)
    (hTo : ∀ f ∈ (lerp3 a b s, b) :: T, ∀ r : ℚ, 0 < r → r < 1 → ¬ OpenT (cp α β a b c f r))
    (hA0 : ∀ Y, Crit α β a b c R Y → ¬ (θ' < tau s Y ∧ tau s Y < θ)) :
    ColEq (gevs α β ((z, lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T)))
      (gevs α β ((z, z') :: (z', lerp3 a b s) :: (lerp3 a b s, b) :: (Ech a b R ++ T))) := by
  set bs := lerp3 a b s with hbs
  set post := (bs, b) :: (Ech a b R ++ T) with hpost
  have pB : (T ++ [(z, bs), (bs, b)] ++ Ech a b R).Perm ((z, bs) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append, List.append_assoc]; exact List.Perm.refl _
  have pA : (T ++ [(z, z'), (z', bs), (bs, b)] ++ Ech a b R).Perm ((z, z') :: (z', bs) :: post) := by
    rw [List.append_assoc]; refine List.perm_append_comm.trans ?_
    simp only [hpost, List.cons_append, List.nil_append, List.append_assoc]; exact List.Perm.refl _
  have gB := gen_perm pB (F.gen_fan _ hpwB hkB)
  have gA := gen_perm pA (F.gen_fan _ hpwA hkA)
  have nB := pB.nodup_iff.1 (F.nodup_fan _ hpwB hkB)
  have nA := pA.nodup_iff.1 (F.nodup_fan _ hpwA hkA)
  have nxA := nx_all hpwA
  have nxB := nx_all hpwB
  have nA1 : (z, z') ∉ (z', bs) :: post := (List.nodup_cons.1 nA).1
  have nA2 : (z', bs) ∉ post := (List.nodup_cons.1 (List.nodup_cons.1 nA).2).1
  have nB1 : (z, bs) ∉ post := (List.nodup_cons.1 nB).1
  have hOt := St.hOt
  -- the fan edges of `post` are inert
  have fanInert : ∀ f ∈ (bs, b) :: T, Inert α β z bs z' f := by
    intro f hf
    have hfp : f ∈ post := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp [hpost]
      · simp [hpost, hf]
    have hfA : f ∈ T ++ [(z, z'), (z', bs), (bs, b)] := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp
      · simp [hf]
    have hfB : f ∈ T ++ [(z, bs), (bs, b)] := by
      rcases List.mem_cons.1 hf with rfl | hf
      · simp
      · simp [hf]
    refine St.inert_of_nx (nxA f hfA _ (by simp [hbs]) (fun h => nA1 (h ▸ List.mem_cons_of_mem _ hfp)))
      (nxB f hfB _ (by simp [hbs]) (fun h => nB1 (h ▸ hfp)))
      (nxA f hfA _ (by simp [hbs]) (fun h => nA2 (h ▸ hfp))) ?_
    intro r h0 h1 hin
    exact hTo f hf r h0 h1 (St.inside_btw hin).1
  -- two different edges of `E` share no point inside the fan triangle
  have hNF : ∀ e ∈ post, ∀ f ∈ post, e ≠ f → NoShared α β z bs z' e.1 e.2 f.1 f.2 := by
    intro e he f hf hef r r' h0 h1 h0' h1' hm hin
    have hin' : ∀ k : Fin 3, 0 < cd α β z bs z' k (lerp3 e.1 e.2 r) := by
      intro k; fin_cases k
      · exact hin.1
      · exact hin.2.1
      · exact hin.2.2
    have hinf : ∀ k : Fin 3, 0 < cd α β z bs z' k (lerp3 f.1 f.2 r') := by
      intro k
      have := hin' k
      fin_cases k <;> simpa [cd, la, lb, lc, hm] using this
    have fan_or : ∀ g ∈ post, g ∈ (bs, b) :: T ∨ g ∈ Ech a b R := by
      intro g hg
      simp only [hpost, List.mem_cons, List.mem_append] at hg
      rcases hg with h | h | h
      · left; simp [h]
      · right; exact h
      · left; simp [h]
    rcases fan_or e he with he' | he'
    · exact hTo e he' r h0 h1 (St.inside_btw hin').1
    rcases fan_or f hf with hf' | hf'
    · exact hTo f hf' r' h0' h1' (St.inside_btw hinf).1
    obtain ⟨ho, hb1, hb2⟩ := St.inside_btw hin'
    have hc : Crit α β a b c R (cp α β a b c e r) :=
      Or.inr (Or.inl ⟨ho, e, he', f, hf', hef, r, r', h0.le, h1.le, h0'.le, h1'.le, rfl,
        (ch_of_prj hm).symm⟩)
    exact hA0 _ hc ⟨hb1, hb2⟩
  -- assemble the local lemma
  have cfg := localA0 hOt post nB (fun h => by
      rcases List.mem_cons.1 h with h | h
      · exact St.z_ne (congrArg Prod.fst h).symm
      · exact nA2 h) gB.pdist gA.pdist ?_ hNF
  · exact Lean42.stepA0 (pre := []) cfg
  intro e he
  simp only [hpost, List.mem_cons, List.mem_append] at he
  rcases he with rfl | he | he
  · exact Or.inl (fanInert _ (by simp))
  · right
    refine St.outStrand hF3 he (fun h => hA0 _ h.1 h.2) (fun h => hA0 _ h.1 h.2) ?_
    cases hx : xing α β e (z, z') with
    | none => rfl
    | some x => exact absurd ⟨(St.xingL he hx).2.2.1, (St.xingL he hx).2.2.2⟩ (hA0 _ (St.xingL he hx).2.1)
  · exact Or.inl (fanInert _ (by simp [he]))

end fan

end Lean42
