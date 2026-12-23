import U2rs.Proofs.Plane.Math
import U2rs.Proofs.Geometry
import U2rs.Proofs.Push
/-! # `Search::owed` computes `owedP`, and small specs (`imin`, `imax`, `coord`) -/

set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane

abbrev Srch := u2rs.search.Search

/-- crossing count of mid-plane p of axis a, as stored -/
def crF (s : Srch) (a : Nat) (p : Int) : Int := ((s.crs.val[a]!).val[(p + 32).toNat]!).val
/-- level p of axis a is flagged bad -/
def badF (s : Srch) (a : Nat) (p : Int) : Bool := decide (((s.badl.val[a]!).val[(p + 32).toNat]!).val ≠ 0)
/-- lowest and highest level that `owed` considers -/
def mnF (s : Srch) (a : Nat) : Int := min (s.cmn.val[a]!).val (s.nlo.val[a]!).val
def mxF (s : Srch) (a : Nat) : Int := max (s.cmx.val[a]!).val (s.nhi.val[a]!).val

/-- the value of `Search::owed` -/
def owedS (s : Srch) (a : Nat) : Int :=
  owedP s.c.stair s.zr4.val a (crF s a) (badF s a) (mnF s a) (mxF s a)

/-- the ranges that make `owed s a` run -/
structure OwedRng (s : Srch) (a : Nat) : Prop where
  lo : -32 ≤ mnF s a
  hi : mxF s a ≤ 31
  cr : ∀ p, 0 ≤ crF s a p ∧ crF s a p ≤ 1000

theorem imin_spec (a b : Std.I32) : u2rs.cfg.imin a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold u2rs.cfg.imin
  split <;> simp only [WP.spec_ok] <;> scalar_tac

theorem imax_spec (a b : Std.I32) : u2rs.cfg.imax a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold u2rs.cfg.imax
  split <;> simp only [WP.spec_ok] <;> scalar_tac

/-- axis a of the packed point p -/
def axC (a p : Nat) : Int := if a = 0 then L42.cx p else if a = 1 then L42.cy p else L42.cz p

theorem coord_spec (a p : Std.I32) (ha0 : 0 ≤ a.val) (ha3 : a.val < 3)
    (hp0 : 0 ≤ p.val) (hp1 : p.val < 131072) :
    u2rs.cfg.coord a p ⦃ r => r.val = axC a.val.toNat p.val.toNat ∧ -32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  have hcases : a = 0#i32 ∨ a = 1#i32 ∨ a = 2#i32 := by
    rcases (show a.val = 0 ∨ a.val = 1 ∨ a.val = 2 by omega) with h | h | h
    · exact Or.inl (IScalar.eq_of_val_eq h)
    · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
    · exact Or.inr (Or.inr (IScalar.eq_of_val_eq h))
  rcases hcases with rfl | rfl | rfl
  · unfold u2rs.cfg.coord
    simp only [↓reduceIte, show ((0#i32).val : Int).toNat = 0 by decide]
    exact WP.spec_mono (Geometry.cx_spec p hp0) (fun _ hr => ⟨hr.1, hr.2⟩)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((1#i32 : Std.I32) = 0#i32) by decide, ↓reduceIte,
      show ((1#i32).val : Int).toNat = 1 by decide]
    exact WP.spec_mono (Geometry.cy_spec p hp0) (fun _ hr => ⟨hr.1, hr.2⟩)
  · unfold u2rs.cfg.coord
    simp only [show ¬ ((2#i32 : Std.I32) = 0#i32) by decide,
      show ¬ ((2#i32 : Std.I32) = 1#i32) by decide, ↓reduceIte,
      show ((2#i32).val : Int).toNat = 2 by decide]
    exact WP.spec_mono (Geometry.cz_spec p hp0 hp1) (fun _ hr => ⟨hr.1, by omega, by omega⟩)

theorem and1_i32_val (x : Std.I32) (h : 0 ≤ x.val) : (x &&& 1#i32).val = x.val % 2 := by
  have h1 : (x &&& 1#i32).bv = x.bv &&& (1 : BitVec 32) := by rfl
  have h2 : (x.bv).toInt = x.val := rfl
  have h3 : ((x &&& 1#i32).bv).toInt = (x &&& 1#i32).val := rfl
  rw [← h3, h1, ← h2]
  rw [← h2] at h
  have hn : (x.bv &&& (1 : BitVec 32)).toNat = x.bv.toNat % 2 := by
    rw [BitVec.toNat_and]
    show x.bv.toNat &&& 1 = _
    exact Nat.and_one_is_mod _
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [hn]; simp; omega)]
  rw [BitVec.toInt_eq_toNat_cond] at h
  split at h
  · rw [hn]; rw [BitVec.toInt_eq_toNat_cond]; split <;> omega
  · omega

theorem u8_bne (x : Std.U8) : (x != 0#u8) = decide (x.val ≠ 0) := by
  by_cases h : x = 0#u8
  · subst h; rfl
  · have : x.val ≠ 0 := fun hv => h (UScalar.eq_of_val_eq hv)
    rw [bne_iff_ne.2 h, decide_eq_true this]

theorem massert_ok (p : Prop) [Decidable p] (h : p) : massert p = ok () := by
  simp [massert, h]

/-- what is read at `badl[a][q + 32]` -/
theorem bad_val (s : Srch) (a : Std.Usize) (ha : a.val < 3) (q : Std.I32) (hq1 : -32 ≤ q.val) (hq2 : q.val ≤ 31)
    (i5 : Std.Usize) (hi5 : (i5.val : Int) = q.val + 32) (a4 : Std.Array Std.U8 64#usize)
    (ha4 : a4 = s.badl.val[a.val]!) (x : Std.U8) (hx : x = a4.val[i5.val]!) :
    (x != 0#u8) = badF s a.val q.val := by
  unfold badF
  rw [u8_bne, hx, ha4, show i5.val = (q.val + 32).toNat by omega]

/-- the loop of `owed` -/
theorem owed_loop_spec (s : Srch) (a : Std.Usize) (ha : a.val < 3) (mn mx : Std.I32)
    (hmn : -32 ≤ mn.val) (hmx : mx.val ≤ 31) (hcr : ∀ p, 0 ≤ crF s a.val p ∧ crF s a.val p ≤ 1000) :
    u2rs.search.Search.owed_loop s.c s.zr4 s.crs s.badl a 0#i32 mn mx mn
      ⦃ r => r.val = owedP s.c.stair s.zr4.val a.val (crF s a.val) (badF s a.val) mn.val mx.val ⦄ := by
  unfold u2rs.search.Search.owed_loop
  apply loop.spec_decr_nat (fun p => (mx.val - p.2.val).toNat)
    (fun p => mn.val ≤ p.2.val ∧ (p.2.val = mn.val ∨ p.2.val ≤ mx.val) ∧
      p.1.val = owedK s.c.stair s.zr4.val a.val (crF s a.val) (badF s a.val) mn.val mx.val (p.2.val - mn.val).toNat)
  · rintro ⟨t, p⟩ ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3 ⊢
    have hbnd := owedK_bounds s.c.stair s.zr4.val a.val (crF s a.val) (badF s a.val) mn.val mx.val
      (fun q => (hcr q).1) (p.val - mn.val).toNat
    rw [← h3] at hbnd
    unfold u2rs.search.Search.owed_loop.body
    have ha3u : a < 3#usize := by scalar_tac
    rw [massert_ok _ (by simp [ha3u])]
    by_cases hlt : p < mx
    swap
    · rw [if_neg hlt]
      refine WP.spec_bind (Pₘ := fun _ => True) (by simp) (fun _ _ => ?_)
      have : ¬ p.val < mx.val := by scalar_tac
      simp only [WP.spec_ok]
      rw [h3]; unfold owedP
      congr 1
      omega
    rw [if_pos hlt]
    have hlt' : p.val < mx.val := by scalar_tac
    have hmm : mn.val < mx.val := by omega
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    have hi2' : i2.val = (p.val + 32).toNat := by omega
    have ha3 : a.val < s.crs.val.length := by simp; omega
    have hb3 : a.val < s.badl.val.length := by simp; omega
    step as ⟨a3, ha3'⟩
    have hl3 : i2.val < a3.val.length := by simp; omega
    step as ⟨c1, hc1⟩
    have hc1v : c1.val = crF s a.val p.val := by
      unfold crF
      rw [gb _ _ ha3, ← ha3', gb _ _ (by rw [← hi2']; exact hl3), hc1]
      simp [hi2']
    have hcrp := hcr p.val
    refine WP.spec_bind (Pₘ := fun req : Std.I32 =>
      req.val = if mn.val < p.val ∧ p.val < mx.val - 1 then 4 else 2) ?_ ?_
    · split
      · have h4 : mn.val < p.val := by scalar_tac
        step as ⟨i3, hi3⟩
        split
        · have : p.val < i3.val := by scalar_tac
          simp only [WP.spec_ok]; rw [if_pos (by omega)]; rfl
        · have : ¬ p.val < i3.val := by scalar_tac
          simp only [WP.spec_ok]; rw [if_neg (by omega)]; rfl
      · have h4 : ¬ mn.val < p.val := by scalar_tac
        simp only [WP.spec_ok]; rw [if_neg (by omega)]; rfl
    intro req hreq
    refine WP.spec_bind (Pₘ := fun req1 : Std.I32 =>
      req1.val = (if s.c.stair = true ∧ req.val = 2 then
        (if mx.val - mn.val = 1 then (if badF s a.val mn.val = true ∧ badF s a.val mx.val = true then 4 else req.val)
         else if p.val = mn.val then (if badF s a.val mn.val = true then 4 else req.val)
         else if badF s a.val mx.val = true then 4 else req.val)
        else req.val)) ?_ ?_
    · by_cases hst : s.c.stair = true
      swap
      · rw [if_neg hst]; simp only [WP.spec_ok]; rw [if_neg (fun h => hst h.1)]
      rw [if_pos hst]
      by_cases h2 : req = 2#i32
      swap
      · rw [if_neg h2]; simp only [WP.spec_ok]
        rw [if_neg (fun h => h2 (IScalar.eq_of_val_eq (by simpa using h.2)))]
      rw [if_pos h2]
      have h2v : req.val = 2 := by rw [h2]; rfl
      step as ⟨i3, hi3⟩
      rw [massert_ok _ (by simp [ha3u])]
      rw [massert_ok _ (by simp [ha3u])]
      have hq1 : -32 ≤ mn.val := hmn
      have hq2 : mn.val ≤ 31 := by omega
      have hx1 : -32 ≤ mx.val := by omega
      by_cases h3 : i3 = 1#i32
      · rw [if_pos h3]
        have h3v : mx.val - mn.val = 1 := by
          have : i3.val = 1 := by rw [h3]; rfl
          omega
        have hb3 : a.val < s.badl.val.length := by simp; omega
        step as ⟨i4, hi4⟩
        step as ⟨i5, hi5⟩
        have hi5' : (i5.val : Int) = mn.val + 32 := by omega
        step as ⟨a4, ha4⟩
        have hl4 : i5.val < a4.val.length := by simp; omega
        step as ⟨x, hx⟩
        have hxv := bad_val s a ha mn hq1 hq2 i5 hi5' a4 (by rw [gb _ _ hb3]; exact ha4) x
          (by rw [gb _ _ hl4]; exact hx)
        rw [massert_ok _ (by simp [ha3u])]
        rw [hxv]
        cases h5 : badF s a.val mn.val
        · rw [if_neg (by simp)]
          refine WP.spec_bind (Pₘ := fun _ => True) (by simp) (fun _ _ => ?_)
          simp [hst, h2v, h3v]
        rw [if_pos rfl]
        step as ⟨i7, hi7⟩
        step as ⟨i8, hi8⟩
        have hi8' : (i8.val : Int) = mx.val + 32 := by omega
        have hl8 : i8.val < a4.val.length := by simp; omega
        step as ⟨y, hy⟩
        have hyv := bad_val s a ha mx hx1 hmx i8 hi8' a4 (by rw [gb _ _ hb3]; exact ha4) y
          (by rw [gb _ _ hl8]; exact hy)
        rw [hyv]
        cases h6 : badF s a.val mx.val <;> simp [hst, h2v, h3v]
      · rw [if_neg h3]
        have h3v : ¬ mx.val - mn.val = 1 := by
          intro h; apply h3; apply IScalar.eq_of_val_eq; rw [hi3, h]; rfl
        rw [massert_ok _ (by simp [ha3u])]
        by_cases h4 : p = mn
        · rw [if_pos h4]
          have h4v : p.val = mn.val := by rw [h4]
          have hb3 : a.val < s.badl.val.length := by simp; omega
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          have hi5' : (i5.val : Int) = mn.val + 32 := by omega
          step as ⟨a4, ha4⟩
          have hl4 : i5.val < a4.val.length := by simp; omega
          step as ⟨x, hx⟩
          have hxv := bad_val s a ha mn hq1 hq2 i5 hi5' a4 (by rw [gb _ _ hb3]; exact ha4) x
            (by rw [gb _ _ hl4]; exact hx)
          rw [hxv]
          cases h6 : badF s a.val mn.val <;> simp [hst, h2v, h3v, h4v]
        · rw [if_neg h4]
          have h4v : ¬ p.val = mn.val := fun h => h4 (IScalar.eq_of_val_eq h)
          have hb3 : a.val < s.badl.val.length := by simp; omega
          step as ⟨i4, hi4⟩
          step as ⟨i5, hi5⟩
          have hi5' : (i5.val : Int) = mx.val + 32 := by omega
          step as ⟨a4, ha4⟩
          have hl4 : i5.val < a4.val.length := by simp; omega
          step as ⟨x, hx⟩
          have hxv := bad_val s a ha mx hx1 hmx i5 hi5' a4 (by rw [gb _ _ hb3]; exact ha4) x
            (by rw [gb _ _ hl4]; exact hx)
          rw [hxv]
          cases h6 : badF s a.val mx.val <;> simp [hst, h2v, h3v, h4v]
    intro req1 hreq1
    have hreqB : ∀ r2 : Std.I32, r2.val = (if a.val = 2 ∧ s.zr4.val ≠ 0 ∧ p.val = 0 then 4 else req1.val) →
        r2.val = reqB s.c.stair s.zr4.val a.val (badF s a.val) mn.val mx.val p.val := by
      intro r2 h
      rw [h, hreq1, hreq]
      unfold reqB; dsimp only
    refine WP.spec_bind (Pₘ := fun req2 : Std.I32 =>
      req2.val = reqB s.c.stair s.zr4.val a.val (badF s a.val) mn.val mx.val p.val) ?_ ?_
    · split
      · rename_i hca
        have ha2 : a.val = 2 := by rw [hca]; rfl
        split
        · rename_i hcz
          have hz : s.zr4.val ≠ 0 := fun h => by
            rw [show s.zr4 = 0#i32 from IScalar.eq_of_val_eq h] at hcz
            exact absurd hcz (by decide)
          split
          · rename_i hcp
            have : p.val = 0 := by rw [hcp]; rfl
            simp only [WP.spec_ok]; apply hreqB
            rw [if_pos ⟨ha2, hz, this⟩]; rfl
          · rename_i hcp
            have : p.val ≠ 0 := fun h => hcp (IScalar.eq_of_val_eq h)
            simp only [WP.spec_ok]; apply hreqB
            rw [if_neg (fun h => this h.2.2)]
        · rename_i hcz
          have hz : s.zr4.val = 0 := by simpa using hcz
          simp only [WP.spec_ok]; apply hreqB
          rw [if_neg (fun h => h.2.1 hz)]
      · rename_i hca
        have ha2 : a.val ≠ 2 := fun h => hca (UScalar.eq_of_val_eq h)
        simp only [WP.spec_ok]; apply hreqB
        rw [if_neg (fun h => ha2 h.1)]
    intro req2 hreq2
    have hrc := reqB_cases s.c.stair s.zr4.val a.val (badF s a.val) mn.val mx.val p.val
    rw [← hreq2] at hrc
    refine WP.spec_bind (Pₘ := fun i3 : Std.I32 => i3.val = L42.owe c1.val req2.val) ?_ ?_
    · unfold L42.owe
      split
      · have : req2.val ≤ c1.val := by scalar_tac
        simp only [WP.spec_ok, lift]
        rw [if_pos this, and1_i32_val c1 (by omega)]
      · have : ¬ req2.val ≤ c1.val := by scalar_tac
        step as ⟨d, hd⟩
        rw [if_neg this]; exact hd
    intro i3 hi3
    have hob := owe_bounds (c := c1.val) (req := req2.val) (by omega) hrc
    rw [← hi3] at hob
    have htb : t.val ≤ 256 := by
      have : (p.val - mn.val).toNat ≤ 64 := by omega
      omega
    step as ⟨t1, ht1⟩
    step as ⟨p1, hp1⟩
    refine ⟨by omega, Or.inr (by omega), ?_, by omega⟩
    rw [show (p1.val - mn.val).toNat = (p.val - mn.val).toNat + 1 by omega, owedK_succ, ← h3,
      show mn.val + ((p.val - mn.val).toNat : Int) = p.val by omega, ← hreq2, ← hc1v, ← hi3]
    omega
  · refine ⟨Int.le_refl _, Or.inl rfl, ?_⟩
    simp [owedK, L42.sumI]

@[step] theorem owed_spec (s : Srch) (a : Std.Usize) (ha : a.val < 3) (h : OwedRng s a.val) :
    u2rs.search.Search.owed s a ⦃ r => r.val = owedS s a.val ⦄ := by
  unfold u2rs.search.Search.owed
  have h1 : a.val < s.cmn.val.length := by simp; omega
  have h2 : a.val < s.nlo.val.length := by simp; omega
  have h3 : a.val < s.cmx.val.length := by simp; omega
  have h4 : a.val < s.nhi.val.length := by simp; omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  apply WP.spec_bind (imin_spec i i1)
  intro mn hmn
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  apply WP.spec_bind (imax_spec i2 i3)
  intro mx hmx
  have emn : mn.val = mnF s a.val := by
    unfold mnF; rw [hmn, gb _ _ h1, gb _ _ h2, hi, hi1]
  have emx : mx.val = mxF s a.val := by
    unfold mxF; rw [hmx, gb _ _ h3, gb _ _ h4, hi2, hi3]
  apply WP.spec_mono (owed_loop_spec s a ha mn mx (by rw [emn]; exact h.lo) (by rw [emx]; exact h.hi) h.cr)
  intro r hr
  unfold owedS; rw [hr, emn, emx]

end U2rs.Plane
