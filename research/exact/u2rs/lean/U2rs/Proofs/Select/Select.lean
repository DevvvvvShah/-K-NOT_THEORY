/-
  Walk obligation selection (`gw_dominate` with any `-gwk` and any `-gwsel`): correctness when the call returns.
  What is kept is at most `gwk` entries, each one of the input masks, with distinct indices.
  The loops and `gw_select` are total for `k ≤ 224`; `gw_dominate` itself also adds to the histogram counter `st.kh`,
  which is checked, so its statement starts from a returned value.
-/
import U2rs.Proofs.WalkTablesPrep.Dominate

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open U2rs.WalkTablesPrep

namespace U2rs.Select

/-! ## `mdist` never fails, on any two `i32` values -/

theorem and63_range (p : Std.I32) : lift (p &&& 63#i32) ⦃ r => 0 ≤ r.val ∧ r.val ≤ 63 ⦄ := by
  step*
  have h63 : r.bv.toNat ≤ 63 := by
    refine (congrArg BitVec.toNat r_post1).trans_le ?_
    rw [BitVec.toNat_and]; exact le_trans Nat.and_le_right (le_of_eq (by rfl))
  show 0 ≤ r.bv.toInt ∧ r.bv.toInt ≤ 63
  rw [BitVec.toInt_eq_toNat_of_lt (by show 2 * r.bv.toNat < 2 ^ 32; omega)]
  omega

theorem cx_range (p : Std.I32) : u2rs.cfg.cx p ⦃ r => -32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.cx
  apply WP.spec_bind (and63_range p); intro i hi
  step*
  all_goals omega

theorem cy_range (p : Std.I32) : u2rs.cfg.cy p ⦃ r => -32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.cy
  have h6 : p >>> 6#i32 ⦃ _ => True ⦄ := by step*
  apply WP.spec_bind h6; intro i _
  apply WP.spec_bind (and63_range i); intro j hj
  step*
  all_goals omega

theorem cz_range (p : Std.I32) : u2rs.cfg.cz p ⦃ r => -600000 ≤ r.val ∧ r.val ≤ 600000 ⦄ := by
  unfold u2rs.cfg.cz
  have h12 : p >>> 12#i32 ⦃ r => -524288 ≤ r.val ∧ r.val ≤ 524288 ⦄ := by
    step*
    have hp : -2147483648 ≤ p.val ∧ p.val ≤ 2147483647 := by scalar_tac
    rw [r_post, Int.shiftRight_eq_div_pow]; omega
  apply WP.spec_bind h12; intro i hi
  step*
  all_goals omega

theorem mdist_total (a b : Std.I32) :
    u2rs.cfg.mdist a b ⦃ r => 0 ≤ r.val ∧ r.val ≤ 3000000 ⦄ := by
  unfold u2rs.cfg.mdist
  apply WP.spec_bind (cx_range a); intro x1 h1
  apply WP.spec_bind (cx_range b); intro x2 h2
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  have b3 : 0 ≤ i3.val ∧ i3.val ≤ 63 := by
    rw [hi3]; exact ⟨abs_nonneg _, abs_le.mpr (by omega)⟩
  apply WP.spec_bind (cy_range a); intro y1 h3
  apply WP.spec_bind (cy_range b); intro y2 h4
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  have b7 : 0 ≤ i7.val ∧ i7.val ≤ 63 := by
    rw [hi7]; exact ⟨abs_nonneg _, abs_le.mpr (by omega)⟩
  have h8 : i3 + i7 ⦃ r => r.val = i3.val + i7.val ⦄ := by
    apply I32.add_spec <;> scalar_tac
  apply WP.spec_bind h8; intro i8 hi8
  apply WP.spec_bind (cz_range a); intro z1 h5
  apply WP.spec_bind (cz_range b); intro z2 h6
  have h11 : z1 - z2 ⦃ r => r.val = z1.val - z2.val ⦄ := by
    apply I32.sub_spec <;> scalar_tac
  apply WP.spec_bind h11; intro i11 hi11
  step as ⟨i12, hi12⟩
  have b12 : 0 ≤ i12.val ∧ i12.val ≤ 1200000 := by
    rw [hi12]; exact ⟨abs_nonneg _, abs_le.mpr (by omega)⟩
  have hr : i8 + i12 ⦃ r => r.val = i8.val + i12.val ⦄ := by
    apply I32.add_spec <;> scalar_tac
  apply WP.spec_mono hr
  intro r hr
  omega

/-! ## The invariant: `keep[0..n)` are input masks with distinct indices -/

/-- `g 0, .., g (n-1)` are `msk[σ 0], .., msk[σ (n-1)]` for distinct indices `σ t < k`. -/
def Sub (msk : Nat → Std.U64) (k n : Nat) (g : Nat → Std.U64) : Prop :=
  ∃ σ : Nat → Nat, (∀ t < n, σ t < k ∧ g t = msk (σ t)) ∧ (∀ t < n, ∀ u < n, σ t = σ u → t = u)

theorem Sub.congr {msk : Nat → Std.U64} {k n : Nat} {g g' : Nat → Std.U64}
    (h : Sub msk k n g) (e : ∀ t < n, g' t = g t) : Sub msk k n g' := by
  obtain ⟨σ, h1, h2⟩ := h
  exact ⟨σ, fun t ht => ⟨(h1 t ht).1, (e t ht).trans (h1 t ht).2⟩, h2⟩

theorem Sub.mono {msk : Nat → Std.U64} {k n m : Nat} {g : Nat → Std.U64}
    (h : Sub msk k n g) (hm : m ≤ n) : Sub msk k m g := by
  obtain ⟨σ, h1, h2⟩ := h
  exact ⟨σ, fun t ht => h1 t (by omega), fun t ht u hu => h2 t (by omega) u (by omega)⟩

/-- exchanging two of the first `n` entries keeps the invariant -/
theorem Sub.swap {msk : Nat → Std.U64} {k n : Nat} {g g' : Nat → Std.U64} (a b : Nat)
    (h : Sub msk k n g) (ha : a < n) (hb : b < n)
    (e : ∀ t < n, g' t = g (if t = a then b else if t = b then a else t)) : Sub msk k n g' := by
  obtain ⟨σ, h1, h2⟩ := h
  let π : Nat → Nat := fun t => if t = a then b else if t = b then a else t
  have hπ : ∀ t < n, π t < n := by
    intro t ht; simp only [π]; split_ifs <;> omega
  have hinj : ∀ t u, π t = π u → t = u := by
    intro t u h; simp only [π] at h; split_ifs at h <;> omega
  refine ⟨fun t => σ (π t), fun t ht => ⟨(h1 _ (hπ t ht)).1, ?_⟩, fun t ht u hu heq => ?_⟩
  · rw [e t ht]; exact (h1 _ (hπ t ht)).2
  · exact hinj t u (h2 _ (hπ t ht) _ (hπ u hu) heq)

/-! ## Reading and writing one entry -/

theorem get_set {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize) (x : α) (t : Nat)
    (hi : i.val < n.val) :
    (a.set i x).val[t]! = if t = i.val then x else a.val[t]! := by
  rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]

/-! ## `keep_shift`, `gw_insert_keep` -/

/-- `keep_shift` terminates, and if `keep` with the hole `b+1` filled by `x` satisfies the invariant,
so does the result. -/
theorem keep_shift_total (msk : Nat → Std.U64) (k n : Nat) (hn : n ≤ 224) :
    ∀ m (s : Srch) (b : Std.I32) (x : Std.U64) (y : Std.I32),
      (b.val + 1).toNat = m → -1 ≤ b.val → b.val + 1 < n →
      Sub msk k n (fun t => if t = (b.val + 1).toNat then x else s.gw.keep.val[t]!) →
      u2rs.gw3.Search.keep_shift s b x y ⦃ s' =>
        GwPrepFrame s s' ∧
        s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz } ∧
        Sub msk k n (fun t => s'.gw.keep.val[t]!) ⦄ := by
  intro m
  induction m with
  | zero =>
    intro s b x y hm hlo hlt hinv
    have hbm1 : b.val = -1 := by omega
    rw [u2rs.gw3.Search.keep_shift]
    have hneg : ¬ (b >= 0#i32) := by scalar_tac
    simp only [hneg, ite_false]
    step as ⟨i, hi⟩
    have hiv : i.val = 0 := by omega
    have hi1v : (IScalar.hcast UScalarTy.Usize i).val = 0 := by
      rw [i32_hcast_usize_val i (by omega), hiv]; rfl
    simp only [lift, bind_ok]
    step as ⟨a, ha⟩
    step as ⟨a1, ha1⟩
    refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
    refine hinv.congr (fun t ht => ?_)
    try dsimp only
    rw [ha, get_set _ _ _ _ (by rw [hi1v]; simp), hi1v, hm]
  | succ m ih =>
    intro s b x y hm hlo hlt hinv
    rw [u2rs.gw3.Search.keep_shift]
    have hb0 : 0 ≤ b.val := by omega
    have hge : b >= 0#i32 := by scalar_tac
    have hbv : (IScalar.hcast UScalarTy.Usize b).val = b.val.toNat := i32_hcast_usize_val b hb0
    have hbn : b.val.toNat < 224 := by omega
    simp only [hge, ite_true, lift, bind_ok]
    generalize hj : IScalar.hcast UScalarTy.Usize b = j at hbv ⊢
    have hlk : s.gw.keep.length = 224 := by simp
    have hls : s.gw.ksz.length = 224 := by simp
    step as ⟨i1, hi1⟩
    by_cases hgt : i1 > y
    · simp only [hgt, ite_true]
      step as ⟨i3, hi3⟩
      step as ⟨i5, hi5⟩
      have hb5 : i5.val < s.gw.keep.length := by omega
      step as ⟨a, ha⟩
      step as ⟨i7, hi7⟩
      step as ⟨i9, hi9⟩
      step as ⟨a1, ha1⟩
      step as ⟨i10, hi10⟩
      have hi5v : i5.val = b.val.toNat + 1 := by omega
      have hi3' : i3 = s.gw.keep.val[b.val.toNat]! := by
        rw [hi3, ← gb _ _ (by simp; omega), hbv]
      have hag : ∀ t, a.val[t]! = if t = b.val.toNat + 1 then s.gw.keep.val[b.val.toNat]! else s.gw.keep.val[t]! := by
        intro t; rw [ha, get_set _ _ _ _ (by rw [hi5v]; simp; omega), hi5v, hi3']
      have hi10n : (i10.val + 1).toNat = b.val.toNat := by omega
      have hsub : Sub msk k n (fun t => if t = (i10.val + 1).toNat then x else a.val[t]!) := by
        refine Sub.swap b.val.toNat (b.val.toNat + 1) hinv (by omega) (by omega) (fun t ht => ?_)
        have hm1 : (b.val + 1).toNat = b.val.toNat + 1 := by omega
        simp only [hi10n, hag, hm1]
        by_cases h1 : t = b.val.toNat
        · subst h1; simp
        · by_cases h2 : t = b.val.toNat + 1
          · subst h2; simp
          · simp [h1, h2]
      apply WP.spec_mono (ih { s with gw := { s.gw with keep := a, ksz := a1 } } i10 x y
        (by omega) (by omega) (by omega) hsub)
      rintro s' ⟨hF, hgw, hS⟩
      have hF0 : GwPrepFrame s { s with gw := { s.gw with keep := a, ksz := a1 } } :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl⟩
      exact ⟨hF0.trans hF, by rw [hgw], hS⟩
    · simp only [hgt, ite_false]
      step as ⟨i2, hi2⟩
      have hi3v : (IScalar.hcast UScalarTy.Usize i2).val = (b.val + 1).toNat := by
        rw [i32_hcast_usize_val i2 (by omega), hi2]
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl⟩, ?_⟩
      refine hinv.congr (fun t ht => ?_)
      try dsimp only
      rw [ha, get_set _ _ _ _ (by rw [hi3v]; simp; omega), hi3v]

theorem gw_insert_keep_total (msk : Nat → Std.U64) (k n : Nat) (hn : n ≤ 224)
    (s : Srch) (a : Std.Usize) (ha : a.val < n)
    (hinv : Sub msk k n (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_insert_keep s a ⦃ s' =>
      GwPrepFrame s s' ∧
      s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz } ∧
      Sub msk k n (fun t => s'.gw.keep.val[t]!) ⦄ := by
  unfold u2rs.gw3.Search.gw_insert_keep
  step as ⟨x, hx⟩
  step as ⟨y, hy⟩
  have hiv : (UScalar.hcast IScalarTy.I32 a).val = (a.val : Int) := usize_hcast_i32_val a (by omega)
  simp only [lift, bind_ok]
  step as ⟨i1, hi1⟩
  have hx' : x = s.gw.keep.val[a.val]! := by rw [hx, ← gb _ _ (by simp; omega)]
  have hm : (i1.val + 1).toNat = a.val := by omega
  refine keep_shift_total msk k n hn _ s i1 x y rfl (by omega) (by omega) (hinv.congr (fun t _ => ?_))
  rw [hm, hx']
  split_ifs with h
  · rw [h]
  · rfl

/-- what a selection step does: only the five selection arrays change, and `keep[0..n)` stays good -/
def Keeps (msk : Nat → Std.U64) (k n : Nat) (s s' : Srch) : Prop :=
  GwPrepFrame s s' ∧
  s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz, kc := s'.gw.kc, kns := s'.gw.kns, kdm := s'.gw.kdm } ∧
  Sub msk k n (fun t => s'.gw.keep.val[t]!)

theorem Keeps.trans {msk : Nat → Std.U64} {k n : Nat} {s s1 s2 : Srch}
    (h1 : Keeps msk k n s s1) (h2 : Keeps msk k n s1 s2) : Keeps msk k n s s2 :=
  ⟨h1.1.trans h2.1, by rw [h2.2.1, h1.2.1], h2.2.2⟩

theorem gw_sort_ksz_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_sort_ksz s kk ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_sort_ksz u2rs.gw3.Search.gw_sort_ksz_loop
  apply loop.spec_decr_nat (fun p => kk.val - p.2.val) (fun p => Keeps msk k kk.val s p.1)
  · rintro ⟨sc, a⟩ hI
    unfold u2rs.gw3.Search.gw_sort_ksz_loop.body
    by_cases halt : a < kk
    · simp only [halt, ite_true]
      have halt' : a.val < kk.val := halt
      apply WP.spec_bind (gw_insert_keep_total msk k kk.val hkk sc a halt' hI.2.2)
      rintro s1 ⟨hF, hgw, hS⟩
      step as ⟨a1, ha1⟩
      refine ⟨hI.trans ⟨hF, ?_, hS⟩, by omega⟩
      rw [hgw]
    · simp only [halt, ite_false, WP.spec_ok]
      exact hI
  · exact ⟨GwPrepFrame.refl s, rfl, hinv⟩

theorem gw_dominate_loop1_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_dominate_loop1 s kk 1#usize ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_dominate_loop1
  apply loop.spec_decr_nat (fun p => kk.val - p.2.val) (fun p => Keeps msk k kk.val s p.1)
  · rintro ⟨sc, a⟩ hI
    unfold u2rs.gw3.Search.gw_dominate_loop1.body
    by_cases halt : a < kk
    · simp only [halt, ite_true]
      have halt' : a.val < kk.val := halt
      apply WP.spec_bind (gw_insert_keep_total msk k kk.val hkk sc a halt' hI.2.2)
      rintro s1 ⟨hF, hgw, hS⟩
      step as ⟨a1, ha1⟩
      refine ⟨hI.trans ⟨hF, ?_, hS⟩, by omega⟩
      rw [hgw]
    · simp only [halt, ite_false, WP.spec_ok]
      exact hI
  · exact ⟨GwPrepFrame.refl s, rfl, hinv⟩

/-! ## `gw_site_c`, `gw_keysel`, `gw_best`, `gw_swap`, `gw_dm_upd` -/

theorem gw_site_c_total (s : Srch) (b : Std.U64) :
    u2rs.gw3.Search.gw_site_c s b ⦃ _ => True ⦄ := by
  unfold u2rs.gw3.Search.gw_site_c
  have h20 : 1#i32 <<< 20#i32 ⦃ _ => True ⦄ := by step*
  apply WP.spec_bind h20; intro best _
  unfold u2rs.gw3.Search.gw_site_c_loop
  apply loop.spec_decr_nat (fun p => p.1.val) (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨x, best1, bs⟩ -
  unfold u2rs.gw3.Search.gw_site_c_loop.body
  by_cases hx : x != 0#u64
  · simp only [hx, ite_true]
    have hx0 : x.val ≠ 0 := by
      intro h
      have : x = 0#u64 := UScalar.eq_of_val_eq h
      simp [this] at hx
    have htz : core.num.U64.trailing_zeros x ⦃ i => i.val < 64 ⦄ := by
      obtain ⟨n, hn, h1, _⟩ := U2rs.StdSpecs.u64_trailing_zeros_spec x
      rw [hn]; simp only [WP.spec_ok]; exact (h1 hx0).1
    apply WP.spec_bind htz; intro i hi
    have hi1 : (UScalar.cast UScalarTy.Usize i).val < 64 := by
      rw [UScalar.cast_val_eq]
      exact Nat.lt_of_le_of_lt (Nat.mod_le _ _) hi
    simp only [lift, bind_ok]
    step as ⟨i2, hi2⟩
    step as ⟨s0, hs0⟩
    apply WP.spec_bind (mdist_total _ _); intro i3 h3
    apply WP.spec_bind (mdist_total _ _); intro i4 h4
    step as ⟨d, hd⟩
    have hlt : (x &&& i2).val < x.val := by
      have hle : (x &&& i2).val ≤ i2.val := by
        have : (x &&& i2).val = x.val &&& i2.val := by
          show (x &&& i2).bv.toNat = x.bv.toNat &&& i2.bv.toNat
          rw [UScalar.bv_and, BitVec.toNat_and]
        rw [this]; exact Nat.and_le_right
      omega
    split_ifs <;> (simp only [WP.spec_ok]; exact hlt)
  · simp only [hx, Bool.false_eq_true, ite_false, WP.spec_ok]

theorem gw_keysel_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_keysel s kk ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_keysel u2rs.gw3.Search.gw_keysel_loop
  apply loop.spec_decr_nat (fun p => kk.val - p.2.val) (fun p => Keeps msk k kk.val s p.1)
  · rintro ⟨sc, j⟩ hI
    unfold u2rs.gw3.Search.gw_keysel_loop.body
    by_cases hj : j < kk
    · simp only [hj, ite_true]
      have hj' : j.val < kk.val := hj
      step as ⟨i, hi⟩
      apply WP.spec_bind (gw_site_c_total sc i); rintro ⟨c, s0⟩ -
      step as ⟨a, ha⟩
      step as ⟨a1, ha1⟩
      have h20 : 1#i32 <<< 20#i32 ⦃ _ => True ⦄ := by step*
      apply WP.spec_bind h20; intro i1 _
      step as ⟨a2, ha2⟩
      step as ⟨j1, hj1⟩
      refine ⟨hI.trans ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hI.2.2⟩, by omega⟩
    · simp only [hj, ite_false, WP.spec_ok]
      exact hI
  · exact ⟨GwPrepFrame.refl s, rfl, hinv⟩

theorem gw_best_total (s : Srch) (frm kk : Std.Usize) (hf : frm.val < kk.val) (hkk : kk.val ≤ 224) :
    u2rs.gw3.Search.gw_best s frm kk ⦃ b => b.val < kk.val ⦄ := by
  unfold u2rs.gw3.Search.gw_best
  step as ⟨j0, hj0⟩
  unfold u2rs.gw3.Search.gw_best_loop
  apply loop.spec_decr_nat (fun p => kk.val - p.2.val) (fun p => p.1.val < kk.val)
  · rintro ⟨best, j⟩ hI
    unfold u2rs.gw3.Search.gw_best_loop.body
    by_cases hj : j < kk
    · simp only [hj, ite_true]
      have hj' : j.val < kk.val := hj
      dsimp only at hI
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hb : (if i > i1 then ok true
          else
            if i = i1 then do
              let i2 ← Array.index_usize s.gw.kc j
              let i3 ← Array.index_usize s.gw.kc best
              if i2 > i3 then ok true
              else
                if i2 = i3 then do
                  let i4 ← Array.index_usize s.gw.ksz j
                  let i5 ← Array.index_usize s.gw.ksz best
                  ok (decide (i4 < i5))
                else ok false
            else ok false) ⦃ _ => True ⦄ := by
        split_ifs
        · simp
        · step as ⟨i2, hi2⟩
          step as ⟨i3, hi3⟩
          split_ifs
          · simp
          · step as ⟨i4, hi4⟩
            step as ⟨i5, hi5⟩
          · simp
        · simp
      apply WP.spec_bind hb; intro better _
      have hb1 : (if better = true then ok j else ok best) ⦃ b => b.val < kk.val ⦄ := by
        split_ifs <;> simp only [WP.spec_ok] <;> assumption
      apply WP.spec_bind hb1; intro best1 hbest1
      step as ⟨j1, hj1⟩
      exact ⟨hbest1, by omega⟩
    · simp only [hj, ite_false, WP.spec_ok]
      exact hI
  · exact hf

theorem gw_swap_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (a b : Std.Usize) (ha : a.val < kk.val) (hb : b.val < kk.val)
    (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_swap s a b ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_swap
  have hlen : ∀ {α : Type} (x : Array α 224#usize) (sl : Slice α), sl.val = x.val →
      a.val < sl.length ∧ b.val < sl.length := by
    intro α x sl h
    have : sl.length = 224 := by simp [Slice.length, h]
    omega
  step as ⟨sl, back, h1, h2⟩
  have e1 := hlen _ _ h1
  step as ⟨sl1, h3⟩
  step as ⟨sl2, back1, h4, h5⟩
  have e2 := hlen _ _ h4
  step as ⟨sl3, h6⟩
  step as ⟨sl4, back2, h7, h8⟩
  have e3 := hlen _ _ h7
  step as ⟨sl5, h9⟩
  step as ⟨sl6, back3, h10, h11⟩
  have e4 := hlen _ _ h10
  step as ⟨sl7, h12⟩
  step as ⟨sl8, back4, h13, h14⟩
  have e5 := hlen _ _ h13
  step as ⟨sl9, h15⟩
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, ?_⟩
  have hkeep : (back sl1).val = sl1.val := by
    subst h2
    have : sl1.val.length = 224 := by
      have := ‹sl1.length = sl.length›
      simp only [Slice.length] at this; rw [this, h1]; simp
    exact Array.from_slice_val _ _ (by simpa using this)
  refine Sub.swap a.val b.val hinv ha hb (fun t _ => ?_)
  dsimp only
  rw [hkeep]
  split_ifs with hta htb
  · subst hta; rw [‹sl1.val[a.val]! = sl.val[b.val]!›, h1]
  · subst htb; rw [‹sl1.val[b.val]! = sl.val[a.val]!›, h1]
  · rw [‹∀ i, i ≠ a.val → i ≠ b.val → sl1.val[i]! = sl.val[i]!› t hta htb, h1]

theorem gw_dm_upd_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (frm t : Std.Usize) (ht : t.val < kk.val)
    (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_dm_upd s frm kk t ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_dm_upd
  step as ⟨st, hst⟩
  have hloop : u2rs.gw3.Search.gw_dm_upd_loop s.gw.kns s.gw.kdm kk st frm ⦃ _ => True ⦄ := by
    unfold u2rs.gw3.Search.gw_dm_upd_loop
    apply loop.spec_decr_nat (fun p => kk.val - p.2.val) (fun _ => True) (fun _ => True) _ _ ?_ trivial
    rintro ⟨a1, j⟩ -
    unfold u2rs.gw3.Search.gw_dm_upd_loop.body
    by_cases hj : j < kk
    · simp only [hj, ite_true]
      have hj' : j.val < kk.val := hj
      step as ⟨i, hi⟩
      apply WP.spec_bind (mdist_total _ _); intro d _
      step as ⟨i1, hi1⟩
      split_ifs
      · step as ⟨a2, ha2⟩
        step as ⟨j1, hj1⟩
        omega
      · step as ⟨j1, hj1⟩
        omega
    · simp only [hj, ite_false, WP.spec_ok]
  apply WP.spec_bind hloop; intro a _
  simp only [WP.spec_ok]
  exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hinv⟩

/-! ## `gw_select` -/

/-- the tuple of all fields that the translated `gw_select` loop returns -/
private abbrev tup (s : Srch) :=
  (s.c.n, s.c.alt, s.c.split, s.c.part_r, s.c.part_m, s.c.threads, s.c.bfs_limit, s.c.reduce,
    s.c.tauleaf, s.c.tour, s.c.aot, s.c.aotm, s.c.aotc, s.c.aotp, s.c.prime, s.c.stair, s.c.face,
    s.c.plane4, s.c.crank, s.c.cycleaf, s.c.adapt, s.c.tau, s.c.tauz, s.c.tauax, s.c.ax1d, s.c.hkw,
    s.c.hkk, s.c.mstonly, s.c.walk, s.c.walk_lo, s.c.walk_hi, s.c.gwlim, s.c.gwk, s.c.gwsel,
    s.c.pre1, s.c.w3inc, s.c.lib, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh,
    s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs, s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st,
    s.red, s.out, s.hd, s.tl, s.tst, s.zr4, s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo,
    s.nhi, s.badl, s.runm, s.aot_l, s.occ_clean, s.dirs, s.pos, s.code, s.split_depth,
    s.replay_len, s.replay, s.collect_on, s.collected, s.gw, s.scr)

private abbrev tupP (s : Srch) (p : Std.Usize) :=
  (s.c.n, s.c.alt, s.c.split, s.c.part_r, s.c.part_m, s.c.threads, s.c.bfs_limit, s.c.reduce,
    s.c.tauleaf, s.c.tour, s.c.aot, s.c.aotm, s.c.aotc, s.c.aotp, s.c.prime, s.c.stair, s.c.face,
    s.c.plane4, s.c.crank, s.c.cycleaf, s.c.adapt, s.c.tau, s.c.tauz, s.c.tauax, s.c.ax1d, s.c.hkw,
    s.c.hkk, s.c.mstonly, s.c.walk, s.c.walk_lo, s.c.walk_hi, s.c.gwlim, s.c.gwk, s.c.gwsel,
    s.c.pre1, s.c.w3inc, s.c.lib, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh,
    s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs, s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st,
    s.red, s.out, s.hd, s.tl, s.tst, s.zr4, s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo,
    s.nhi, s.badl, s.runm, s.aot_l, s.occ_clean, s.dirs, s.pos, s.code, s.split_depth,
    s.replay_len, s.replay, s.collect_on, s.collected, s.gw, s.scr, p)

theorem gw_select_loop_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (sel : Std.I32) (s : Srch) (pos : Std.Usize) (hgwk : s.c.gwk.val < kk.val)
    (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_select_loop s kk sel pos ⦃ y => ∃ s', Keeps msk k kk.val s s' ∧ y = tup s' ⦄ := by
  unfold u2rs.gw3.Search.gw_select_loop
  apply loop.spec_decr_nat (fun p => s.c.gwk.val - p.2.val) (fun p => Keeps msk k kk.val s p.1)
  · rintro ⟨sc, p⟩ hI
    unfold u2rs.gw3.Search.gw_select_loop.body
    have hc : sc.c = s.c := hI.1.c
    by_cases hp : p < sc.c.gwk
    · simp only [hp, ite_true]
      have hp' : p.val < s.c.gwk.val := by rw [← hc]; exact hp
      apply WP.spec_bind (gw_best_total sc p kk (by omega) hkk); intro b hb
      apply WP.spec_bind (gw_swap_total msk k kk hkk sc p b (by omega) hb hI.2.2); intro s1 h1
      have hif : (if sel = 2#i32 then do
            let i ← p + 1#usize
            u2rs.gw3.Search.gw_dm_upd s1 i kk p
          else ok s1) ⦃ s2 => Keeps msk k kk.val s1 s2 ⦄ := by
        split_ifs
        · step as ⟨i, hi⟩
          exact gw_dm_upd_total msk k kk hkk s1 i p (by omega) h1.2.2
        · simp only [WP.spec_ok]
          exact ⟨GwPrepFrame.refl s1, rfl, h1.2.2⟩
      apply WP.spec_bind hif; intro s2 h2
      step as ⟨p1, hp1⟩
      exact ⟨(hI.trans h1).trans h2, by omega⟩
    · simp only [hp, ite_false, WP.spec_ok]
      exact ⟨sc, hI, rfl⟩
  · exact ⟨GwPrepFrame.refl s, rfl, hinv⟩

theorem gw_select_total (msk : Nat → Std.U64) (k : Nat) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    (s : Srch) (hgwk : s.c.gwk.val < kk.val)
    (hinv : Sub msk k kk.val (fun t => s.gw.keep.val[t]!)) :
    u2rs.gw3.Search.gw_select s kk ⦃ s' => Keeps msk k kk.val s s' ⦄ := by
  unfold u2rs.gw3.Search.gw_select
  apply WP.spec_bind (gw_keysel_total msk k kk hkk s hinv); intro s1 h1
  apply WP.spec_bind (Pₘ := fun t => ∃ s2 p, Keeps msk k kk.val s s2 ∧ t = tupP s2 p)
  · split
    · apply WP.spec_bind (gw_sort_ksz_total msk k kk hkk s1 h1.2.2); intro s2 h2
      have h2' := h1.trans h2
      have hdiv : s2.c.gwk / 2#usize ⦃ _ => True ⦄ := by step*
      apply WP.spec_bind hdiv; intro p _
      simp only [WP.spec_ok]
      exact ⟨s2, p, h2', rfl⟩
    · simp only [WP.spec_ok]
      exact ⟨s1, 0#usize, h1, rfl⟩
  rintro t ⟨s2, p, h2, rfl⟩
  try dsimp only
  apply WP.spec_bind (gw_select_loop_total msk k kk hkk s1.c.gwsel s2 p (by rw [h2.1.c]; exact hgwk) h2.2.2)
  rintro y ⟨s3, h3, rfl⟩
  simp only [tup, uncurry_apply_pair, WP.spec_ok]
  exact h2.trans h3

/-! ## `gw_dominate` -/

theorem gw_dominated_total (s : Srch) (j k : Std.Usize) (hj : j.val < 224) (hk : k.val ≤ 224) :
    u2rs.gw3.Search.gw_dominated s j k ⦃ _ => True ⦄ := by
  unfold u2rs.gw3.Search.gw_dominated
  step as ⟨b, hb⟩
  unfold u2rs.gw3.Search.gw_dominated_loop
  apply loop.spec_decr_nat (fun p => k.val - p.2.val) (fun _ => True) (fun _ => True) _ _ ?_ trivial
  rintro ⟨d, i⟩ -
  unfold u2rs.gw3.Search.gw_dominated_loop.body
  by_cases hi : i < k
  · simp only [hi, ite_true]
    have hi' : i.val < k.val := hi
    cases d with
    | true => simp
    | false =>
      simp only [Bool.false_eq_true, ite_false]
      have hd : (if (i != j) = true then do
            let a ← Array.index_usize s.gw.msk i
            let i2 ← lift (~~~ b)
            let i3 ← lift (a &&& i2)
            if i3 = 0#u64
            then
              if (a != b) = true
              then ok true
              else if i < j
                then ok true
                else ok false
            else ok false
          else ok false) ⦃ _ => True ⦄ := by
        split
        · step as ⟨a, ha⟩
          simp only [lift, bind_ok]
          repeat' split
          all_goals simp only [WP.spec_ok]
        · simp only [WP.spec_ok]
      apply WP.spec_bind hd; intro d2 _
      step as ⟨i2, hi2⟩
      omega
  · simp only [hi, ite_false, WP.spec_ok]

theorem gw_dominate_loop0_total (s : Srch) (k : Std.Usize) (hk : k.val ≤ 224) :
    u2rs.gw3.Search.gw_dominate_loop0 s k 0#usize 0#usize ⦃ s' kk =>
      kk.val ≤ k.val ∧ Keeps (fun j => s.gw.msk.val[j]!) k.val kk.val s s' ⦄ := by
  let msk : Nat → Std.U64 := fun j => s.gw.msk.val[j]!
  unfold u2rs.gw3.Search.gw_dominate_loop0
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val)
    (fun p => p.2.2.val ≤ k.val ∧ p.2.1.val ≤ p.2.2.val ∧ GwPrepFrame s p.1 ∧
      p.1.gw = { s.gw with keep := p.1.gw.keep, ksz := p.1.gw.ksz } ∧
      ∃ σ : Nat → Nat, (∀ t < p.2.1.val, σ t < p.2.2.val ∧ p.1.gw.keep.val[t]! = msk (σ t)) ∧
        (∀ t < p.2.1.val, ∀ u < p.2.1.val, σ t = σ u → t = u))
  · rintro ⟨sc, kkc, j⟩ ⟨hj, hkj, hF, hgw, σ, h1, h2⟩
    unfold u2rs.gw3.Search.gw_dominate_loop0.body
    dsimp only at *
    by_cases hjk : j < k
    · simp only [hjk, ite_true]
      have hj' : j.val < k.val := hjk
      step as ⟨b, hb⟩
      apply WP.spec_bind (gw_dominated_total sc j k (by omega) hk); intro dom _
      have hb' : b = msk j.val := by
        show b = s.gw.msk.val[j.val]!
        rw [hb, ← gb _ _ (by simp; omega), hgw]
      cases dom with
      | true =>
        simp only [ite_true, bind_ok]
        step as ⟨j1, hj1⟩
        refine ⟨by omega, by omega, hF, hgw, ⟨σ, fun t ht => ⟨?_, (h1 t ht).2⟩, h2⟩, by omega⟩
        have := (h1 t ht).1; omega
      | false =>
        simp only [Bool.false_eq_true, ite_false, bind_assoc_eq]
        step as ⟨a, ha⟩
        have hco : core.num.U64.count_ones b ⦃ _ => True ⦄ := by
          simp [core.num.U64.count_ones]
        apply WP.spec_bind hco; intro c _
        simp only [lift, bind_ok]
        step as ⟨a1, ha1⟩
        step as ⟨kk1, hkk1⟩
        step as ⟨j1, hj1⟩
        have hag : ∀ t, a.val[t]! = if t = kkc.val then b else sc.gw.keep.val[t]! := by
          intro t; rw [ha, get_set _ _ _ _ (by simp; omega)]
        refine ⟨by omega, by omega, hF.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
          rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, by rw [hgw],
          ⟨fun t => if t = kkc.val then j.val else σ t, fun t ht => ?_, fun t ht u hu he => ?_⟩, by omega⟩
        · rw [hag]
          by_cases htk : t = kkc.val
          · simp only [if_pos htk]; exact ⟨by omega, hb'⟩
          · simp only [if_neg htk]
            have h := h1 t (by omega)
            exact ⟨by omega, h.2⟩
        · by_cases htk : t = kkc.val
          · by_cases huk : u = kkc.val
            · omega
            · simp only [if_pos htk, if_neg huk] at he
              have := (h1 u (by omega)).1; omega
          · by_cases huk : u = kkc.val
            · simp only [if_neg htk, if_pos huk] at he
              have := (h1 t (by omega)).1; omega
            · simp only [if_neg htk, if_neg huk] at he
              exact h2 t (by omega) u (by omega) he
    · simp only [hjk, ite_false, WP.spec_ok]
      refine ⟨by omega, hF, by rw [hgw], σ, fun t ht => ⟨?_, (h1 t ht).2⟩, h2⟩
      have := (h1 t ht).1; omega
  · exact ⟨by simp, by simp, GwPrepFrame.refl s, rfl, fun _ => 0, fun _ h => by simp at h,
      fun _ h => by simp at h⟩

/-- **The analogue of `gw_dominate_spec` for every `-gwk` and every `-gwsel`** (rcFast: 7 and 2): when the call
returns, at most `min k gwk` entries are kept, and they are input masks with distinct indices `σ t`.  It is not
total: the histogram counter `st.kh` is a checked `u64` addition. -/
theorem gw_dominate_total (s : Srch) (k : Std.Usize) (hk : k.val ≤ 224)
    {kk : Std.Usize} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_dominate s k = ok (kk, s')) :
    kk.val ≤ k.val ∧ kk.val ≤ s.c.gwk.val ∧
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz, kc := s'.gw.kc, kns := s'.gw.kns,
                        kdm := s'.gw.kdm } ∧
    ∃ σ : Nat → Nat, (∀ t < kk.val, σ t < k.val ∧ s'.gw.keep.val[t]! = s.gw.msk.val[σ t]!) ∧
      (∀ t < kk.val, ∀ u < kk.val, σ t = σ u → t = u) := by
  unfold u2rs.gw3.Search.gw_dominate at hok
  obtain ⟨⟨s1, kk0⟩, hl0, hok⟩ := bind_eq_ok hok
  have hL := gw_dominate_loop0_total s k hk
  rw [hl0] at hL
  simp only [WP.spec_ok] at hL
  obtain ⟨hkk0, h1⟩ : kk0.val ≤ k.val ∧ Keeps (fun j => s.gw.msk.val[j]!) k.val kk0.val s s1 := hL
  simp only [uncurry_apply_pair] at hok
  obtain ⟨kk1, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, _, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨_, back⟩, _, hok⟩ := bind_eq_ok hok
  simp only [uncurry_apply_pair] at hok
  have h1x : Keeps (fun j => s.gw.msk.val[j]!) k.val kk0.val s
      { s1 with st := { s1.st with kh := back i1 } } :=
    ⟨h1.1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩, h1.2.1, h1.2.2⟩
  generalize hx : ({ s1 with st := { s1.st with kh := back i1 } } : Srch) = x at hok h1x
  have hc : x.c = s.c := h1x.1.c
  have hxc : s1.c = x.c := by rw [← hx]
  rw [hxc] at hok
  have hkk0' : kk0.val ≤ 224 := by omega
  have finish : ∀ s2, Keeps (fun j => s.gw.msk.val[j]!) k.val kk0.val x s2 → s.c.gwk.val < kk0.val →
      s2.c.gwk.val ≤ k.val ∧ s2.c.gwk.val ≤ s.c.gwk.val ∧ GwPrepFrame s s2 ∧
      s2.gw = { s.gw with keep := s2.gw.keep, ksz := s2.gw.ksz, kc := s2.gw.kc, kns := s2.gw.kns,
                          kdm := s2.gw.kdm } ∧
      ∃ σ : Nat → Nat, (∀ t < s2.c.gwk.val, σ t < k.val ∧ s2.gw.keep.val[t]! = s.gw.msk.val[σ t]!) ∧
        (∀ t < s2.c.gwk.val, ∀ u < s2.c.gwk.val, σ t = σ u → t = u) := by
    intro s2 h2 hgt
    have h := h1x.trans h2
    have hc2 : s2.c.gwk = s.c.gwk := by rw [h.1.c]
    rw [hc2]
    exact ⟨by omega, le_refl _, h.1, h.2.1, h.2.2.mono (by omega)⟩
  by_cases hgt : kk0 > x.c.gwk
  · have hgt' : s.c.gwk.val < kk0.val := by rw [← hc]; exact hgt
    rw [if_pos hgt] at hok
    by_cases hsel : x.c.gwsel = 0#i32
    · rw [if_pos hsel] at hok
      obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
      have h2 := gw_dominate_loop1_total _ _ kk0 hkk0' x h1x.2.2
      rw [hs2] at h2
      simp only [WP.spec_ok] at h2
      simp only [ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact finish s2 h2 hgt'
    · rw [if_neg hsel] at hok
      obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
      have h2 := gw_select_total _ _ kk0 hkk0' x (by rw [hc]; exact hgt') h1x.2.2
      rw [hs2] at h2
      simp only [WP.spec_ok] at h2
      simp only [ok.injEq, Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact finish s2 h2 hgt'
  · have hle : kk0.val ≤ s.c.gwk.val := by
      have : ¬ (x.c.gwk.val < kk0.val) := hgt
      rw [hc] at this; omega
    rw [if_neg hgt] at hok
    simp only [ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨hkk0, hle, h1x.1, h1x.2.1, h1x.2.2⟩

/-- The same, from `= ok`, for `gwk ≤ 10`. -/
theorem gw_dominate_spec_gen (s : Srch) (k : Std.Usize) (hk : k.val ≤ 224)
    (hgwk : s.c.gwk.val ≤ 10)
    {kk : Std.Usize} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_dominate s k = ok (kk, s')) :
    kk.val ≤ k.val ∧ kk.val ≤ 10 ∧
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with keep := s'.gw.keep, ksz := s'.gw.ksz, kc := s'.gw.kc, kns := s'.gw.kns,
                        kdm := s'.gw.kdm } ∧
    (∀ t < kk.val, ∃ j < k.val, s'.gw.keep.val[t]! = s.gw.msk.val[j]!) := by
  obtain ⟨h1, h2, h3, h4, σ, h5, _⟩ := gw_dominate_total s k hk hok
  exact ⟨h1, by omega, h3, h4, fun t ht => ⟨σ t, h5 t ht⟩⟩

end U2rs.Select
