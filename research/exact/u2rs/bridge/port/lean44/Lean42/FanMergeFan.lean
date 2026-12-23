/-
  Lean42.FanMergeFan -- merging two consecutive boundary fan edges `(bp x, bp l)`, `(bp l, bp l')` on one side of `T`
  into `(bp x, bp l')` keeps the colouring counts.

  This is `merge_bis` (an inverse bisection) in the coordinates of the boundary path.  Its hypotheses come from the
  genericity of the two polygons: no edge passes through the merge point `bp l` (it would meet both halves at their
  common end), and at a crossing of an edge of `E` with the merged edge the heights differ (otherwise `E` would meet
  the triangle `abc` away from `a`, `b`).
-/
import Lean42.FanRot
import Lean42.FanBd

set_option autoImplicit false

namespace Lean42

theorem lerp3_lerp3 (p q : Pt) (u v t : ℚ) :
    lerp3 (lerp3 p q u) (lerp3 p q v) t = lerp3 p q (u + t * (v - u)) := by
  funext i; simp only [lerp3_apply]; ring

section fan
variable {α β : ℚ} {a b c : Pt} {R : List Pt} {s : ℚ}

theorem bp_lerp {x y : ℚ} (hb : BEdge x y) {t : ℚ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    lerp3 (bp a b c x) (bp a b c y) t = bp a b c (x + t * (y - x)) := by
  obtain ⟨hx0, hxy, hy2, hs⟩ := hb
  rcases hs with hs | hs
  · rw [bp_cb hs, bp_cb (by linarith), bp_cb (by nlinarith), lerp3_lerp3]; congr 1; ring
  · rw [bp_ac (by linarith), bp_ac hs, bp_ac (by nlinarith), lerp3_lerp3]

theorem bp_mem_tri {m : ℚ} (h0 : 0 ≤ m) (h2 : m ≤ 2) : bp a b c m ∈ tri a b c := by
  by_cases h : m ≤ 1
  · rw [bp_ac h]; exact lerp3_mem_tri_ac m h0 h
  · rw [bp_cb (le_of_lt (not_le.1 h))]; exact lerp3_mem_tri_cb (m - 1) (by linarith) (by linarith)

/-- **Merging two boundary fan edges.** -/
theorem FanCtx.merge_fan (F : FanCtx α β a b c R s)
    (hF3 : ∀ e ∈ Ech a b R, ∀ t : ℚ, 0 ≤ t → t ≤ 1 → lerp3 e.1 e.2 t ∈ tri a b c →
      lerp3 e.1 e.2 t = a ∨ lerp3 e.1 e.2 t = b)
    {x l l' : ℚ} (hb : BEdge x l') (hxl : x < l) (hll : l < l') (post : List Edge)
    (gA : Gen α β ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') :: post))
    (nA : ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') :: post).Nodup)
    (gB : Gen α β ((bp a b c x, bp a b c l') :: post))
    (nB : ((bp a b c x, bp a b c l') :: post).Nodup)
    (hpost : ∀ e ∈ post, e ∈ Ech a b R ∨ NX α β e (bp a b c x, bp a b c l')) :
    ColEq (gevs α β ((bp a b c x, bp a b c l) :: (bp a b c l, bp a b c l') :: post))
      (gevs α β ((bp a b c x, bp a b c l') :: post)) := by
  obtain ⟨hx0, hxl', hl2, hside⟩ := hb
  set μ := (l - x) / (l' - x) with hμ
  have hd : 0 < l' - x := by linarith
  have hμ0 : 0 < μ := div_pos (by linarith) hd
  have hμ1 : μ < 1 := (div_lt_one hd).2 (by linarith)
  have hz : bp a b c l = lerp3 (bp a b c x) (bp a b c l') μ := by
    rw [bp_lerp ⟨hx0, hxl', hl2, hside⟩ hμ0.le hμ1.le]
    congr 1; rw [hμ]; field_simp; ring
  have hinj : ∀ m m' : ℚ, 0 ≤ m → m ≤ 2 → 0 ≤ m' → m' ≤ 2 → m ≠ m' → bp a b c m ≠ bp a b c m' := by
    intro m m' h0 h2 h0' h2' hne h
    apply hne
    apply bpc_inj h0 h2 h0' h2'
    rw [← ch_bp (α := α) (β := β) F.hO, ← ch_bp (α := α) (β := β) F.hO, h]
  have hwz : bp a b c x ≠ bp a b c l := hinj x l hx0 (by linarith) (by linarith) (by linarith) (by linarith)
  have hzz : bp a b c l ≠ bp a b c l' := hinj l l' (by linarith) (by linarith) (by linarith) hl2 (by linarith)
  have hwz' : bp a b c x ≠ bp a b c l' := hinj x l' hx0 (by linarith) (by linarith) hl2 (by linarith)
  have nA1 := (List.nodup_cons.1 nA).1
  have nA2 := (List.nodup_cons.1 (List.nodup_cons.1 nA).2).1
  have nB1 := (List.nodup_cons.1 nB).1
  -- no edge of `post` passes through the merge point
  have hzp : ∀ e ∈ post, ∀ r : ℚ, 0 ≤ r → r ≤ 1 →
      dpt α β e r ≠ dpt α β (bp a b c x, bp a b c l') μ := by
    intro e he r h0 h1 hm
    have hm1 : dpt α β e r = dpt α β (bp a b c x, bp a b c l) 1 := by
      rw [hm, dpt_eq_prj, dpt_eq_prj, lerp3_one'', hz]
    have hm0 : dpt α β e r = dpt α β (bp a b c l, bp a b c l') 0 := by
      rw [hm, dpt_eq_prj, dpt_eq_prj, lerp3_zero'', hz]
    have ne1 : e ≠ (bp a b c x, bp a b c l) := fun h => nA1 (h ▸ List.mem_cons_of_mem _ he)
    have ne2 : e ≠ (bp a b c l, bp a b c l') := fun h => nA2 (h ▸ he)
    have r0 : r = 0 := by
      rcases gm_of_gen gA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he)) List.mem_cons_self ne1
          r 1 h0 h1 zero_le_one le_rfl hm1 with ⟨-, -, -, -, h4, -⟩ | ⟨-, -, h5⟩ | ⟨-, h5, -⟩
      · exact absurd h4 (lt_irrefl _)
      · norm_num at h5
      · exact h5
    have r1 : r = 1 := by
      rcases gm_of_gen gA (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ he))
          (List.mem_cons_of_mem _ List.mem_cons_self) ne2 r 0 h0 h1 le_rfl zero_le_one hm0 with
        ⟨-, -, -, h4, -⟩ | ⟨-, h5, -⟩ | ⟨-, -, h5⟩
      · exact absurd h4 (lt_irrefl _)
      · exact h5
      · norm_num at h5
    rw [r0] at r1; norm_num at r1
  -- heights differ at crossings with the merged edge
  have hh : ∀ e ∈ post, ∀ y : Xing, xing α β e (bp a b c x, bp a b c l') = some y →
      e.1 2 + y.s * (e.2 2 - e.1 2) ≠ (bp a b c x, bp a b c l').1 2 +
        y.t * ((bp a b c x, bp a b c l').2 2 - (bp a b c x, bp a b c l').1 2) := by
    intro e he y hy heq
    rcases hpost e he with hE | hN
    · obtain ⟨-, -, y1, y2, y3, y4⟩ := xing_params α β e _ y hy
      have hp : dpt α β e y.s = dpt α β (bp a b c x, bp a b c l') y.t := xing_point α β e _ y hy
      rw [dpt_eq_prj, dpt_eq_prj] at hp
      have hPQ : lerp3 e.1 e.2 y.s = lerp3 (bp a b c x) (bp a b c l') y.t :=
        pt_eq_of_prj hp (by rw [lerp3_apply, lerp3_apply]; simpa using heq)
      rw [bp_lerp ⟨hx0, hxl', hl2, hside⟩ y3.le y4.le] at hPQ
      have hm0 : 0 < x + y.t * (l' - x) := by nlinarith
      have hm2 : x + y.t * (l' - x) < 2 := by nlinarith
      have hT := bp_mem_tri (a := a) (b := b) (c := c) hm0.le hm2.le
      rw [← hPQ] at hT
      have hc : (ch α β a b c (lerp3 e.1 e.2 y.s)).2 = 0 := by
        rcases hF3 e hE y.s y1.le y2.le hT with h | h
        · rw [h, ch_a]
        · rw [h, ch_b F.hO]
      rw [hPQ, ch_bp F.hO] at hc
      rcases bpc_snd_zero hm0.le hm2.le hc with h | h <;> linarith
    · rw [xing_none_of_NX hN] at hy; cases hy
  have hgm : ∀ e ∈ post, GM α β e (bp a b c x, bp a b c l') := fun e he =>
    gm_of_gen gB (List.mem_cons_of_mem _ he) List.mem_cons_self (fun h => nB1 (h ▸ he))
  have hRn : (lerp3 (bp a b c x) (bp a b c l') μ, bp a b c l') ∉ (bp a b c x, bp a b c l') :: post := by
    rw [← hz]
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hwz (congrArg Prod.fst h).symm
    · exact nA2 h
  have hLn : (bp a b c x, lerp3 (bp a b c x) (bp a b c l') μ) ∉ (bp a b c x, bp a b c l') :: post := by
    rw [← hz]
    intro h
    rcases List.mem_cons.1 h with h | h
    · exact hzz (congrArg Prod.snd h)
    · exact nA1 (List.mem_cons_of_mem _ h)
  have key := merge_bis hμ0 hμ1 hwz' post nB hRn hLn gB.pdist (by rw [← hz]; exact gA.pdist) hgm hzp hh
  rwa [← hz] at key

end fan

end Lean42
