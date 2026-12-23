/-
  Lean42.FanState -- genericity of every polygon of the fan.

  A polygon of the fan has the edges `FL ++ E`: the common chain `E` of `P` and `P'`, and a list `FL` of fan edges.
  Each fan edge has one of two kinds (`FK`):
  * a subsegment of a side `ac`, `cb` (sides of `P'`) or `ab` (side of `P`), whose end points interior to the side
    carry no point of `E`;
  * a ray from a boundary point `z` with an admissible slope (`RayOK`) to the pivot `b*`.
  Theorem `gen_fan`: if the fan edges pairwise do not cross (`NX`), the polygon is generic.

  The proof checks the conditions of `gen_of_pw` pair by pair.  `E`-`E` pairs inherit genericity from `P'`.  An edge of
  `E` and a subsegment: `gm_sub` from `P` or `P'`.  An edge of `E` and a ray: `gm_ray`.  A triple point would need
  two crossing fan edges (excluded by `NX`), or a triple point of `P'`, or two edges of `E` crossing on a fan edge:
  on a side this is a triple point of `P` or `P'`, on a ray it is a critical point on a non-critical slope.
-/
import Lean42.FanPath

set_option autoImplicit false

namespace Lean42

section kinds
variable (α β : ℚ) (a b c : Pt) (R : List Pt) (s : ℚ)

/-- a subsegment of the side `σ` whose interior end points carry no point of `E` -/
def SideK (σ h : Edge) : Prop :=
  ∃ l1 l2 : ℚ, 0 ≤ l1 ∧ l1 < l2 ∧ l2 ≤ 1 ∧ h = sub σ l1 l2 ∧
    (l1 ≠ 0 → ∀ e ∈ Ech a b R, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β σ l1) ∧
    (l2 ≠ 1 → ∀ e ∈ Ech a b R, ∀ r : ℚ, 0 ≤ r → r ≤ 1 → dpt α β e r ≠ dpt α β σ l2)

/-- the kinds of fan edges -/
def FK (h : Edge) : Prop :=
  SideK α β a b R (a, c) h ∨ SideK α β a b R (c, b) h ∨ SideK α β a b R (a, b) h ∨
    ∃ z : Pt, RayOK α β a b c R s z ∧ OnBd (ch α β a b c z) ∧ h = (z, lerp3 a b s)

end kinds

theorem chain_nodup {L : List Pt} (h : L.Nodup) : (chain L).Nodup := by
  apply List.Nodup.of_map Prod.fst
  rw [chain_fst]
  exact h.sublist (List.dropLast_sublist L)

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem FanCtx.ab_notin (F : FanCtx α β a b c R s) : (a, b) ∉ Ech a b R := by
  intro h
  have h1 : a ∈ (b :: (R ++ [a])).dropLast := by
    rw [← chain_fst]; exact List.mem_map_of_mem (f := Prod.fst) h
  have hd : (b :: (R ++ [a])).dropLast = b :: R := by
    rw [show b :: (R ++ [a]) = (b :: R) ++ [a] from rfl, List.dropLast_concat]
  rw [hd] at h1
  have := F.ndE
  rw [show b :: (R ++ [a]) = (b :: R) ++ [a] from rfl, List.nodup_append] at this
  exact this.2.2 a h1 a (by simp) rfl

theorem FanCtx.memE' (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) :
    e ∈ edges (a :: c :: b :: R) := by
  rw [edges_P']; simp [he]

theorem FanCtx.memE (F : FanCtx α β a b c R s) {e : Edge} (he : e ∈ Ech a b R) :
    e ∈ edges (a :: b :: R) := by
  rw [edges_P]; simp [he]

/-- each side, with the genericity of the polygon it belongs to -/
theorem FanCtx.side_gm (F : FanCtx α β a b c R s) {σ : Edge} (hσ : σ = (a, c) ∨ σ = (c, b) ∨ σ = (a, b))
    {e : Edge} (he : e ∈ Ech a b R) : GM α β e σ := by
  rcases hσ with rfl | rfl | rfl
  · exact gm_of_gen F.hG' (F.memE' he) (by rw [edges_P']; simp)
      (by intro h; rw [h] at he; exact (F.c_notin he).2 rfl)
  · exact gm_of_gen F.hG' (F.memE' he) (by rw [edges_P']; simp)
      (by intro h; rw [h] at he; exact (F.c_notin he).1 rfl)
  · exact gm_of_gen F.hG (F.memE he) (by rw [edges_P]; simp)
      (by intro h; rw [h] at he; exact F.ab_notin he)

theorem FanCtx.gm_EF (F : FanCtx α β a b c R s) {h : Edge} (hk : FK α β a b c R s h) {e : Edge}
    (he : e ∈ Ech a b R) : GM α β e h := by
  have side : ∀ σ, (σ = (a, c) ∨ σ = (c, b) ∨ σ = (a, b)) → SideK α β a b R σ h → GM α β e h := by
    intro σ hσ ⟨l1, l2, h0, h12, h1, hh, he1, he2⟩
    rw [hh]
    exact gm_sub (F.side_gm hσ he) l1 l2 h0 h12 h1 (fun hl => he1 hl e he) (fun hl => he2 hl e he)
  rcases hk with hk | hk | hk | ⟨z, hz, hzb, rfl⟩
  · exact side _ (Or.inl rfl) hk
  · exact side _ (Or.inr (Or.inl rfl)) hk
  · exact side _ (Or.inr (Or.inr rfl)) hk
  · exact F.gm_ray hz hzb he

theorem FanCtx.gvert_F (F : FanCtx α β a b c R s) {h : Edge} (hk : FK α β a b c R s h) :
    prj α β h.1 ≠ prj α β h.2 := by
  have side : ∀ σ, (σ = (a, c) ∨ σ = (c, b) ∨ σ = (a, b)) → SideK α β a b R σ h →
      prj α β h.1 ≠ prj α β h.2 := by
    rintro σ hσ ⟨l1, l2, h0, h12, h1, hh, -, -⟩
    have hv : prj α β σ.1 ≠ prj α β σ.2 := by
      rcases hσ with rfl | rfl | rfl
      · exact F.hG'.vert _ (by rw [edges_P']; simp)
      · exact F.hG'.vert _ (by rw [edges_P']; simp)
      · exact F.hG.vert _ (by rw [edges_P]; simp)
    rw [hh]
    simp only [sub, prj_lerp3, dl]
    intro heq
    apply hv
    have e1 := congrArg Prod.fst heq
    have e2 := congrArg Prod.snd heq
    simp only at e1 e2
    have hne : l2 - l1 ≠ 0 := by linarith
    ext
    · have : (l2 - l1) * ((prj α β σ.2).1 - (prj α β σ.1).1) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hne
      · linarith
    · have : (l2 - l1) * ((prj α β σ.2).2 - (prj α β σ.1).2) = 0 := by linarith
      rcases mul_eq_zero.1 this with h' | h'
      · exact absurd h' hne
      · linarith
  rcases hk with hk | hk | hk | ⟨z, hz, hzb, rfl⟩
  · exact side _ (Or.inl rfl) hk
  · exact side _ (Or.inr (Or.inl rfl)) hk
  · exact side _ (Or.inr (Or.inr rfl)) hk
  · rw [prj_ne_iff F.hO]
    simp only
    rw [ch_bs F.hO]
    intro heq
    have := hzb.1
    rw [heq] at this
    exact lt_irrefl _ this

/-- two different edges of `E` never cross on a fan edge -/
theorem FanCtx.one_F (F : FanCtx α β a b c R s) {h : Edge} (hk : FK α β a b c R s h) {e1 e2 : Edge}
    (he1 : e1 ∈ Ech a b R) (he2 : e2 ∈ Ech a b R) (h12 : e1 ≠ e2) (t r1 r2 : ℚ) (ht0 : 0 < t) (ht1 : t < 1)
    (hr10 : 0 < r1) (hr11 : r1 < 1) (hr20 : 0 < r2) (hr21 : r2 < 1)
    (hm1 : dpt α β h t = dpt α β e1 r1) (hm2 : dpt α β h t = dpt α β e2 r2) : False := by
  have side : ∀ σ, (σ = (a, c) ∨ σ = (c, b) ∨ σ = (a, b)) → SideK α β a b R σ h → False := by
    rintro σ hσ ⟨l1, l2, h0, h12', h1, hh, -, -⟩
    rw [hh, dpt_sub] at hm1 hm2
    set μ := l1 + t * (l2 - l1)
    have hμ0 : 0 < μ := by nlinarith
    have hμ1 : μ < 1 := by nlinarith
    have hn : ∀ e, e ∈ Ech a b R → ∀ r, 0 < r → r < 1 → dpt α β σ μ = dpt α β e r → nonAdj σ e = true := by
      intro e he r hr0 hr1 hm
      rcases F.side_gm hσ he r μ hr0.le hr1.le hμ0.le hμ1.le hm.symm with ⟨hn, -⟩ | ⟨-, h', -⟩ | ⟨-, h', -⟩
      · rw [nonAdj_comm]; exact hn
      · exact absurd h' hr1.ne
      · exact absurd h' hr0.ne'
    have hn1 := hn e1 he1 r1 hr10 hr11 hm1
    have hn2 := hn e2 he2 r2 hr20 hr21 hm2
    rcases hσ with rfl | rfl | rfl
    · exact noTriple_of_pd F.hG'.pdist F.hG'.nonadj _ (by rw [edges_P']; simp) _ (F.memE' he1) _ (F.memE' he2)
        h12 hn1 hn2 μ r1 r2 hμ0 hμ1 hr10 hr11 hr20 hr21 hm1 hm2
    · exact noTriple_of_pd F.hG'.pdist F.hG'.nonadj _ (by rw [edges_P']; simp) _ (F.memE' he1) _ (F.memE' he2)
        h12 hn1 hn2 μ r1 r2 hμ0 hμ1 hr10 hr11 hr20 hr21 hm1 hm2
    · exact noTriple_of_pd F.hG.pdist F.hG.nonadj _ (by rw [edges_P]; simp) _ (F.memE he1) _ (F.memE he2)
        h12 hn1 hn2 μ r1 r2 hμ0 hμ1 hr10 hr11 hr20 hr21 hm1 hm2
  rcases hk with hk | hk | hk | ⟨z, hz, hzb, rfl⟩
  · exact side _ (Or.inl rfl) hk
  · exact side _ (Or.inr (Or.inl rfl)) hk
  · exact side _ (Or.inr (Or.inr rfl)) hk
  · obtain ⟨z1, z2, hZd⟩ : ∃ z1 z2 : ℚ, ch α β a b c z = (z1, z2) := ⟨_, _, rfl⟩
    rw [hZd] at hzb
    have hcp : cp α β a b c (z, lerp3 a b s) t = (z1 + t * (s - z1), z2 + t * (0 - z2)) := by
      rw [cp_eq, cp_zero, cp_one]; simp only; rw [hZd, ch_bs F.hO]
    obtain ⟨ho, ht⟩ := ray_pt F.hs0 F.hs1 z1 z2 hzb t ht0 ht1
    rw [dpt_iff_cp F.hO] at hm1 hm2
    rw [hcp] at hm1 hm2
    have hc : Crit α β a b c R (z1 + t * (s - z1), z2 + t * (0 - z2)) :=
      Or.inr (Or.inl ⟨ho, e1, he1, e2, he2, h12, r1, r2, hr10.le, hr11.le, hr20.le, hr21.le, hm1.symm, hm2.symm⟩)
    exact F.no_crit_on hz hc ho (by rw [ht, hZd])

/-- **Genericity of a fan polygon.** -/
theorem FanCtx.gen_fan (F : FanCtx α β a b c R s) (FL : List Edge) (hpw : FL.Pairwise (NX α β))
    (hk : ∀ h ∈ FL, FK α β a b c R s h) : Gen α β (FL ++ Ech a b R) := by
  have hEnd : (Ech a b R).Nodup := chain_nodup F.ndE
  have hEpw : (Ech a b R).Pairwise (GM α β) :=
    (List.nodup_iff_pairwise_ne.1 hEnd).imp_of_mem (fun he hf hne => gm_of_gen F.hG' (F.memE' he) (F.memE' hf) hne)
  have hNX : ∀ f ∈ FL, ∀ g ∈ FL, f ≠ g → NX α β f g := by
    have hsym : FL.Pairwise (fun e f => NX α β e f ∧ NX α β f e) := hpw.imp (fun h => ⟨h, h.symm⟩)
    haveI : Std.Symm (fun e f => NX α β e f ∧ NX α β f e) := ⟨fun _ _ h => ⟨h.2, h.1⟩⟩
    exact fun f hf g hg hne => (hsym.forall hf hg hne).1
  have hT' : NoTriple α β (edges (a :: c :: b :: R)) := noTriple_of_pd F.hG'.pdist F.hG'.nonadj
  apply gen_of_pw
  · rw [List.pairwise_append]
    exact ⟨hpw.imp (fun h => h.gm), hEpw, fun h hh e he => (F.gm_EF (hk h hh) he).symm⟩
  · intro h hh
    rcases List.mem_append.1 hh with hh | hh
    · exact F.gvert_F (hk h hh)
    · exact F.hG'.vert h (F.memE' hh)
  · intro e he f hf g hg hfg hnf hng r t t' hr0 hr1 ht0 ht1 ht0' ht1' hmf hmg
    have hef : e ≠ f := by intro h; subst h; simp [nonAdj] at hnf
    have heg : e ≠ g := by intro h; subst h; simp [nonAdj] at hng
    have hfg' : dpt α β f t = dpt α β g t' := hmf.symm.trans hmg
    -- two crossing fan edges are impossible
    have cross : ∀ x ∈ FL, ∀ y ∈ FL, x ≠ y → ∀ u v : ℚ, 0 < u → u < 1 → 0 < v → v < 1 →
        dpt α β x u = dpt α β y v → False := by
      intro x hx y hy hxy u v hu0 hu1 hv0 hv1 hm
      rcases hNX x hx y hy hxy u v hu0.le hu1.le hv0.le hv1.le hm with ⟨-, h1, -⟩ | ⟨-, h1, -⟩
      · exact absurd h1 hu1.ne
      · exact absurd h1 hu0.ne'
    rcases List.mem_append.1 he with he | he <;> rcases List.mem_append.1 hf with hf | hf <;>
      rcases List.mem_append.1 hg with hg | hg
    · exact cross e he f hf hef r t hr0 hr1 ht0 ht1 hmf
    · exact cross e he f hf hef r t hr0 hr1 ht0 ht1 hmf
    · exact cross e he g hg heg r t' hr0 hr1 ht0' ht1' hmg
    · exact F.one_F (hk e he) hf hg hfg r t t' hr0 hr1 ht0 ht1 ht0' ht1' hmf hmg
    · exact cross f hf g hg hfg t t' ht0 ht1 ht0' ht1' hfg'
    · exact F.one_F (hk f hf) he hg heg t r t' ht0 ht1 hr0 hr1 ht0' ht1' hmf.symm hfg'
    · exact F.one_F (hk g hg) he hf hef t' r t ht0' ht1' hr0 hr1 ht0 ht1 hmg.symm hfg'.symm
    · exact hT' e (F.memE' he) f (F.memE' hf) g (F.memE' hg) hfg hnf hng r t t' hr0 hr1 ht0 ht1 ht0' ht1'
        hmf hmg

end fan

end Lean42
