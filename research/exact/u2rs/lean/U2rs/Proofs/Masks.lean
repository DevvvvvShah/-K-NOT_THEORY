import U2rs.Proofs.Obl
/-! # (c5) The coordinate masks of an obligation, and `ob_has_site`

`ob_masks` sets, for every site `s` of an obligation, bit `cx s + 32` of `cm[0]`, bit `cy s + 32` of `cm[1]`
and bit `cz s + 32` of `cm[2]`. `ob_has_site` uses these masks as a quick filter before it scans the sites.
The filter is only safe if no site is missing from the masks: that is `MaskOk`. With it, `ob_has_site`
answers `false` only when the point is not a site (`ob_has_site_spec`). This is the direction the proof needs:
Rust keeps an obligation only when L42 keeps it too.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- the bit of a coordinate in a mask: `coordinate + 32` (coordinates are in `[-32, 31]`) -/
def cbit (c : Int) : Nat := (c + 32).toNat

/-- every site `u < cnt` of the obligation has its three coordinate bits in the masks, and `c1` holds the
coordinates of site 0 (what `aot_ok` reads for an obligation with one site) -/
def MaskOk (ob : u2rs.search.Ob) : Prop :=
  (∀ u < ob.cnt.val,
    (ob.cm.val[0]!).bv.getLsbD (cbit (L42.cx (ob.site.val[u]!).val.toNat)) = true ∧
    (ob.cm.val[1]!).bv.getLsbD (cbit (L42.cy (ob.site.val[u]!).val.toNat)) = true ∧
    (ob.cm.val[2]!).bv.getLsbD (cbit (L42.cz (ob.site.val[u]!).val.toNat)) = true) ∧
  ((ob.c1.val[0]!).val = L42.cx (ob.site.val[0]!).val.toNat ∧
    (ob.c1.val[1]!).val = L42.cy (ob.site.val[0]!).val.toNat ∧
    (ob.c1.val[2]!).val = L42.cz (ob.site.val[0]!).val.toNat)

theorem or_bit (x y : Std.U64) (k : Nat) : (x ||| y).bv.getLsbD k = (x.bv.getLsbD k || y.bv.getLsbD k) := by
  simp [UScalar.bv_or]

theorem gsetv {α} [Inhabited α] (l : List α) (i j : Nat) (x : α) (h : i < l.length) :
    (l.set i x)[j]! = if j = i then x else l[j]! := by
  by_cases e : j = i
  · subst e; simp only [ite_true]; exact gs_self _ _ _ h
  · simp only [e, ite_false]; exact gs_ne _ _ _ _ e

theorem one_shl_bit (k j : Nat) (hk : k < 64) : (1#64 <<< k).getLsbD j = decide (j = k) := by
  simp only [BitVec.getLsbD_shiftLeft, BitVec.getLsbD_one]
  by_cases h : j = k
  · subst h; simp [hk]
  · simp only [h, decide_false]
    by_cases h2 : j < k
    · simp [h2]
    · simp only [h2, decide_false, Bool.not_false, Bool.true_and]
      by_cases h3 : j < 64
      · simp only [h3, decide_true, Bool.true_and]; simp; omega
      · simp [h3]

/-- the loop of `ob_masks`: after it, the masks hold the bits of the sites `0 .. cnt - 1` (and keep the bits
they had) -/
theorem ob_masks_loop_bits (cnt : Std.Usize) (site : Array Std.I32 56#usize) (h2 : cnt.val ≤ 56)
    (hs : ∀ u < cnt.val, 0 ≤ (site.val[u]!).val ∧ (site.val[u]!).val < 131072) :
    ∀ (a : Array Std.U64 3#usize) (u0 : Std.Usize), u0.val ≤ cnt.val →
    u2rs.search.ob_masks_loop cnt a site u0 ⦃ a' =>
      (∀ q < 3, ∀ k, (a.val[q]!).bv.getLsbD k = true → (a'.val[q]!).bv.getLsbD k = true) ∧
      (∀ u, u0.val ≤ u → u < cnt.val →
        (a'.val[0]!).bv.getLsbD (cbit (L42.cx (site.val[u]!).val.toNat)) = true ∧
        (a'.val[1]!).bv.getLsbD (cbit (L42.cy (site.val[u]!).val.toNat)) = true ∧
        (a'.val[2]!).bv.getLsbD (cbit (L42.cz (site.val[u]!).val.toNat)) = true) ⦄ := by
  intro a u0 hu0
  unfold u2rs.search.ob_masks_loop
  apply loop.spec_decr_nat (fun p => cnt.val - p.2.val)
    (fun p => p.2.val ≤ cnt.val ∧ u0.val ≤ p.2.val ∧
      (∀ q < 3, ∀ k, (a.val[q]!).bv.getLsbD k = true → (p.1.val[q]!).bv.getLsbD k = true) ∧
      (∀ u, u0.val ≤ u → u < p.2.val →
        (p.1.val[0]!).bv.getLsbD (cbit (L42.cx (site.val[u]!).val.toNat)) = true ∧
        (p.1.val[1]!).bv.getLsbD (cbit (L42.cy (site.val[u]!).val.toNat)) = true ∧
        (p.1.val[2]!).bv.getLsbD (cbit (L42.cz (site.val[u]!).val.toNat)) = true))
  · rintro ⟨a2, u⟩ ⟨hu, hu0', hkeep, hbits⟩
    simp only at hu hu0' hkeep hbits ⊢
    unfold u2rs.search.ob_masks_loop.body
    by_cases hlt : u < cnt
    · simp only [hlt, ite_true]
      have hu' : u.val < cnt.val := by scalar_tac
      have hsu := hs u.val hu'
      have e0 : u.val < site.val.length := by simp; omega
      step as ⟨s, hs'⟩
      have hs2 : s = site.val[u.val]! := by rw [hs', gb _ _ e0]
      rw [← hs2] at hsu
      let* ⟨i1, hi1⟩ ← Geometry.cx_spec s hsu.1
      step as ⟨i2, hi2⟩
      step as ⟨i3, hi3v, hi3⟩
      step as ⟨i4, hi4⟩
      step as ⟨i5, hi5⟩
      step as ⟨a3, ha3⟩
      let* ⟨i6, hi6⟩ ← Geometry.cy_spec s hsu.1
      step as ⟨i7, hi7⟩
      step as ⟨i8, hi8v, hi8⟩
      step as ⟨i9, hi9⟩
      step as ⟨i10, hi10⟩
      step as ⟨a4, ha4⟩
      let* ⟨i11, hi11⟩ ← Geometry.cz_spec s hsu.1 hsu.2
      step as ⟨i12, hi12⟩
      step as ⟨i13, hi13v, hi13⟩
      step as ⟨i14, hi14⟩
      step as ⟨i15, hi15⟩
      step as ⟨a5, ha5⟩
      step as ⟨u1, hu1⟩
      -- the three new masks
      have e5 : i5 = i4 ||| i3 := UScalar.eq_of_val_eq hi5
      have e10 : i10 = i9 ||| i8 := UScalar.eq_of_val_eq hi10
      have e15 : i15 = i14 ||| i13 := UScalar.eq_of_val_eq hi15
      have b3 : i3.bv = 1#64 <<< (i2.val.toNat) := hi3
      have b8 : i8.bv = 1#64 <<< (i7.val.toNat) := hi8
      have b13 : i13.bv = 1#64 <<< (i12.val.toNat) := hi13
      have v0 : a5.val[0]! = a2.val[0]! ||| i3 := by
        rw [ha5, ha4, ha3]; simp [Std.Array.set_val_eq, gsetv, e5, hi4]
      have v1 : a5.val[1]! = a2.val[1]! ||| i8 := by
        rw [ha5, ha4]; simp [Std.Array.set_val_eq, gsetv, e10, hi9, ha3]
      have v2 : a5.val[2]! = a2.val[2]! ||| i13 := by
        rw [ha5]; simp [Std.Array.set_val_eq, gsetv, e15, hi14, ha4, ha3]
      have g0 : ∀ k, (a5.val[0]!).bv.getLsbD k = ((a2.val[0]!).bv.getLsbD k || decide (k = cbit i1.val)) := by
        intro k
        rw [v0, or_bit, b3, one_shl_bit _ _ (by omega)]
        unfold cbit; rw [hi2]
      have g1 : ∀ k, (a5.val[1]!).bv.getLsbD k = ((a2.val[1]!).bv.getLsbD k || decide (k = cbit i6.val)) := by
        intro k
        rw [v1, or_bit, b8, one_shl_bit _ _ (by omega)]
        unfold cbit; rw [hi7]
      have g2 : ∀ k, (a5.val[2]!).bv.getLsbD k = ((a2.val[2]!).bv.getLsbD k || decide (k = cbit i11.val)) := by
        intro k
        rw [v2, or_bit, b13, one_shl_bit _ _ (by omega)]
        unfold cbit; rw [hi12]
      have gq : ∀ q < 3, ∀ k, (a2.val[q]!).bv.getLsbD k = true → (a5.val[q]!).bv.getLsbD k = true := by
        intro q hq k hk
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with e | e | e <;> subst e
        · rw [g0, hk]; rfl
        · rw [g1, hk]; rfl
        · rw [g2, hk]; rfl
      refine ⟨by scalar_tac, by scalar_tac, fun q hq k hk => gq q hq k (hkeep q hq k hk), ?_, by scalar_tac⟩
      intro u' hu'0 hu'1
      by_cases hue : u' = u.val
      · subst hue
        rw [← hs2, g0, g1, g2, ← hi1, ← hi6, ← hi11]
        simp
      · obtain ⟨b0, b1, b2⟩ := hbits u' hu'0 (by scalar_tac)
        exact ⟨gq 0 (by decide) _ b0, gq 1 (by decide) _ b1, gq 2 (by decide) _ b2⟩
    · simp only [hlt, ite_false]
      simp only [WP.spec_ok]
      refine ⟨hkeep, fun u' h1 h2 => hbits u' h1 (by scalar_tac)⟩
  · simp only
    exact ⟨hu0, le_refl _, fun _ _ _ h => h, fun u' h1 h2 => by omega⟩

/-- `ob_masks` keeps `cnt` and `site`, sets `c1` to the coordinates of site 0, and makes the masks hold every site. -/
theorem ob_masks_spec2 (ob : u2rs.search.Ob) (h1 : 1 ≤ ob.cnt.val) (h2 : ob.cnt.val ≤ 56)
    (hs : ∀ u < ob.cnt.val, 0 ≤ (ob.site.val[u]!).val ∧ (ob.site.val[u]!).val < 131072) :
    u2rs.search.ob_masks ob ⦃ r => r.cnt = ob.cnt ∧ r.site = ob.site ∧ MaskOk r ∧
      (r.c1.val[0]!).val = L42.cx (ob.site.val[0]!).val.toNat ∧
      (r.c1.val[1]!).val = L42.cy (ob.site.val[0]!).val.toNat ∧
      (r.c1.val[2]!).val = L42.cz (ob.site.val[0]!).val.toNat ⦄ := by
  unfold u2rs.search.ob_masks
  have hl : ob.site.val.length = 56 := by simp
  have e0 : 0 < ob.site.val.length := by omega
  step as ⟨s0, hs0⟩
  have hs0r := hs 0 (by omega)
  have hs0' : s0 = ob.site.val[0]! := by rw [hs0, gb _ _ e0]
  rw [← hs0'] at hs0r
  let* ⟨i, hi⟩ ← Geometry.cx_spec s0 hs0r.1
  let* ⟨i1, hi1⟩ ← Geometry.cy_spec s0 hs0r.1
  let* ⟨i2, hi2⟩ ← Geometry.cz_spec s0 hs0r.1 hs0r.2
  let* ⟨a1, _, hbits⟩ ← ob_masks_loop_bits ob.cnt ob.site h2 hs (Array.repeat 3#usize 0#u64) 0#usize (by simp)
  have hc1 : ((Array.make 3#usize [i, i1, i2] : Array Std.I32 3#usize).val[0]!).val = L42.cx (ob.site.val[0]!).val.toNat ∧
      ((Array.make 3#usize [i, i1, i2] : Array Std.I32 3#usize).val[1]!).val = L42.cy (ob.site.val[0]!).val.toNat ∧
      ((Array.make 3#usize [i, i1, i2] : Array Std.I32 3#usize).val[2]!).val = L42.cz (ob.site.val[0]!).val.toNat :=
    ⟨by simp [Array.make, hi, hs0'], by simp [Array.make, hi1, hs0'], by simp [Array.make, hi2, hs0']⟩
  exact ⟨⟨fun u hu => hbits u (by simp) hu, hc1⟩, hc1⟩

/-- `find_site o u cnt nx` answers `false` only when `nx` is none of the sites `u .. cnt - 1`. -/
theorem find_site_spec (s : Srch) (o : Std.Usize) (cnt : Std.Usize) (nx : Std.I32) (ho : o.val < s.obs.val.length)
    (hc : cnt.val ≤ 56) :
    ∀ (k : Nat) (u : Std.Usize), cnt.val - u.val = k →
    WP.spec (u2rs.search.Search.find_site s o u cnt nx)
      (fun r => r = false → ∀ u', u.val ≤ u' → u' < cnt.val → ((s.obs.val[o.val]'ho).site.val[u']!) ≠ nx) := by
  intro k
  induction k with
  | zero =>
    intro u hk
    unfold u2rs.search.Search.find_site
    have : u ≥ cnt := by scalar_tac
    simp only [this, ite_true, WP.spec_ok]
    intro _ u' h1 h2; omega
  | succ k ih =>
    intro u hk
    unfold u2rs.search.Search.find_site
    have hlt : ¬ u ≥ cnt := by scalar_tac
    simp only [hlt, ite_false]
    apply WP.spec_bind ((ob_site_spec s o u ho (by scalar_tac)))
    intro i hi
    by_cases he : i = nx
    · simp only [he, ite_true, WP.spec_ok]; intro h; cases h
    · simp only [he, ite_false]
      apply WP.spec_bind ((Std.Usize.add_spec (x := u) (y := 1#usize) (by scalar_tac)))
      intro u1 hu1
      refine WP.spec_mono (ih u1 (by scalar_tac)) ?_
      intro r hr hrf u' h1 h2
      by_cases hue : u' = u.val
      · subst hue
        rw [← hi]; exact he
      · exact hr hrf u' (by scalar_tac) h2

theorem and_ne_zero_of_bit (m b : Std.U64) (k : Nat) (hm : m.bv.getLsbD k = true) (hb : b.bv.getLsbD k = true) :
    (m &&& b) ≠ 0#u64 := by
  intro h
  have h2 : (m &&& b).bv.getLsbD k = (0#u64).bv.getLsbD k := by rw [h]
  simp [UScalar.bv_and, hm, hb] at h2

/-- `ob_has_site o nx` answers (and terminates; it never fails) `false` only when `nx` is not a site of obligation `o`, provided the masks of `o`
hold all its sites (`MaskOk`) and `nxb`, `nyb`, `nzb` have the coordinate bits of `nx`. -/
theorem ob_has_site_spec (s : Srch) (o : Std.Usize) (nx : Std.I32) (nxb nyb nzb : Std.U64)
    (ho : o.val < s.obs.val.length) (hc : (s.obs.val[o.val]'ho).cnt.val ≤ 56) (hm : MaskOk (s.obs.val[o.val]'ho))
    (hnx : 0 ≤ nx.val)
    (hbx : nxb.bv.getLsbD (cbit (L42.cx nx.val.toNat)) = true)
    (hby : nyb.bv.getLsbD (cbit (L42.cy nx.val.toNat)) = true)
    (hbz : nzb.bv.getLsbD (cbit (L42.cz nx.val.toNat)) = true) :
    WP.spec (u2rs.search.Search.ob_has_site s o nx nxb nyb nzb)
      (fun r => r = false → ∀ u < (s.obs.val[o.val]'ho).cnt.val, ((s.obs.val[o.val]'ho).site.val[u]!) ≠ nx) := by
  unfold u2rs.search.Search.ob_has_site
  apply WP.spec_bind ((alloc.vec.Vec.index_usize_spec s.obs o ho))
  intro o1 ho1
  -- if `nx` is a site, its bits are in the masks
  have key : ∀ u < (s.obs.val[o.val]'ho).cnt.val, ((s.obs.val[o.val]'ho).site.val[u]!) = nx →
      (o1.cm.val[0]! &&& nxb) ≠ 0#u64 ∧ (o1.cm.val[1]! &&& nyb) ≠ 0#u64 ∧ (o1.cm.val[2]! &&& nzb) ≠ 0#u64 := by
    intro u hu he
    obtain ⟨m0, m1, m2⟩ := hm.1 u hu
    rw [he] at m0 m1 m2
    rw [ho1]
    exact ⟨and_ne_zero_of_bit _ _ _ m0 hbx, and_ne_zero_of_bit _ _ _ m1 hby, and_ne_zero_of_bit _ _ _ m2 hbz⟩
  apply WP.spec_bind ((Std.Array.index_usize_spec o1.cm 0#usize (by simp)))
  intro i hi
  have hi' : i = o1.cm.val[0]! := by rw [hi, gb _ _ (by simp)]; rfl
  refine WP.spec_bind (Pₘ := fun y => y = i &&& nxb) (by simp [lift]) ?_
  intro i1 hi1; subst hi1
  split
  · rename_i h0
    apply WP.spec_bind ((Std.Array.index_usize_spec o1.cm 1#usize (by simp)))
    intro i2 hi2
    have hi2' : i2 = o1.cm.val[1]! := by rw [hi2, gb _ _ (by simp)]; rfl
    refine WP.spec_bind (Pₘ := fun y => y = i2 &&& nyb) (by simp [lift]) ?_
    intro i3 hi3; subst hi3
    split
    · rename_i h1
      apply WP.spec_bind ((Std.Array.index_usize_spec o1.cm 2#usize (by simp)))
      intro i4 hi4
      have hi4' : i4 = o1.cm.val[2]! := by rw [hi4, gb _ _ (by simp)]; rfl
      refine WP.spec_bind (Pₘ := fun y => y = i4 &&& nzb) (by simp [lift]) ?_
      intro i5 hi5; subst hi5
      split
      · apply WP.spec_bind ((ob_cnt_spec s o ho))
        intro c hc'
        refine WP.spec_mono (find_site_spec s o c nx ho (by rw [hc']; exact hc) _ 0#usize rfl) ?_
        intro r hr hrf u hu
        exact hr hrf u (by simp) (by rw [hc']; exact hu)
      · rename_i h2
        simp only [WP.spec_ok]
        intro _ u hu he
        apply h2; rw [hi4']; simpa using (key u hu he).2.2
    · rename_i h1
      simp only [WP.spec_ok]
      intro _ u hu he
      apply h1; rw [hi2']; simpa using (key u hu he).2.1
  · rename_i h0
    simp only [WP.spec_ok]
    intro _ u hu he
    apply h0; rw [hi']; simpa using (key u hu he).1

end U2rs
