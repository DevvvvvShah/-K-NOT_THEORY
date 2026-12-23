import U2rs.Proofs.WalkFinish.GapSite
import U2rs.Proofs.WalkFinish.BvPrep
import U2rs.Proofs.WalkDfs.WcProof

/-! # `TableHyps`: the bounds and the relaxed system along the gap of a surviving word

With it `campaign_misses_nothing_final` has no assumption about the walk search. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs U2rs.Main U2rs.Refine U2rs.WalkDfs U2rs.WalkTables
open U2rs.WalkGap (gapV gapK gapLen gapPrefCnt)

/-! ## the obligation mask along the gap -/

/-- the obligations met by the first `a` cells after the start -/
def gmask (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | a + 1 => gmask f a ||| f (a + 1)

theorem gmask_bit (f : Nat → Nat) (o : Nat) :
    ∀ a, (gmask f a).testBit o = true ↔ ∃ t, 1 ≤ t ∧ t ≤ a ∧ (f t).testBit o = true
  | 0 => by simp [gmask]
  | a + 1 => by
    rw [gmask, Nat.testBit_or, Bool.or_eq_true, gmask_bit f o a]
    constructor
    · rintro (⟨t, h1, h2, h3⟩ | h)
      · exact ⟨t, h1, by omega, h3⟩
      · exact ⟨a + 1, by omega, le_refl _, h⟩
    · rintro ⟨t, h1, h2, h3⟩
      by_cases h : t = a + 1
      · subst h; exact Or.inr h3
      · exact Or.inl ⟨t, h1, by omega, h3⟩

theorem gmask_lt (f : Nat → Nat) (k : Nat) : ∀ a, (∀ t, 1 ≤ t → t ≤ a → f t < 2 ^ k) → gmask f a < 2 ^ k
  | 0, _ => Nat.two_pow_pos k
  | a + 1, h => by
    rw [gmask]
    exact Nat.or_lt_two_pow (gmask_lt f k a (fun t h1 h2 => h t h1 (by omega))) (h _ (by omega) (le_refl _))

/-- the cover mask of the `t`-th cell of the gap, read from `cobl` -/
def covAt (w : List Nat) (st : L42.St) (x : Srch) (t : Nat) : Nat := (x.cobl.val[gapV w st t]!).val

section
variable {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St}
  (hS : Lean42.Spec.Survive w) (hN : w.length = 48) (hG : L42.SP.Good w occ st) (hrel : Rel s occ st 48)
  (hH1 : 1 ≤ st.H) (hT1 : 1 ≤ st.T)
include hS hN hG

theorem gap_inj {a b : Nat} (ha : a < gapLen w st) (hb : b < gapLen w st) (h : gapV w st a = gapV w st b)
    (hH : 1 ≤ st.H) (hT : 1 ≤ st.T) : a = b := by
  have hgap := hG.gap
  unfold gapV gapLen at *
  rcases L42.SP.Pv_inj hS (by omega) (by omega) (by omega) h with h' | h' | h' <;> omega

theorem covAt_lt {kk : Nat} {x : Srch} (T : GapT w st s kk x) (t : Nat) (ht : t ≤ gapLen w st) :
    covAt w st x t < 2 ^ kk :=
  T.cobl_lt _ (WalkGap.gapV_lt hS (by omega) hG ht)

theorem gmask_covAt_lt {kk : Nat} {x : Srch} (T : GapT w st s kk x) (a : Nat) (ha : a ≤ gapLen w st) :
    gmask (covAt w st x) a < 2 ^ kk :=
  gmask_lt _ _ _ (fun t _ h => covAt_lt hS hN hG T t (by omega))

/-- an obligation not met in the first `a` cells has its site later, before the end -/
theorem unmet_later {kk : Nat} {x : Srch} (T : GapT w st s kk x) (a o : Nat) (ho : o < kk)
    (hm : (gmask (covAt w st x) a).testBit o = false) :
    ∃ t j, a < t ∧ 1 ≤ t ∧ t < gapLen w st ∧ j < x.gw.w_m.val ∧ (x.gw.w_cell.val[j]!).val.toNat = gapV w st t ∧
      (x.gw.w_cov.val[j]!).bv.getLsbD o = true ∧ (x.gw.w_ob.val[o]!).bv.getLsbD j = true := by
  obtain ⟨t, j, h1, h2, h3, h4, h5, h6⟩ := T.cov_gap o ho
  refine ⟨t, j, ?_, h1, h2, h3, h4, h5, h6⟩
  by_contra hle
  have : (gmask (covAt w st x) a).testBit o = true := by
    refine (gmask_bit _ _ _).mpr ⟨t, h1, by omega, ?_⟩
    unfold covAt
    rw [← h4, T.cov_cell j h3]
    exact h5
  rw [this] at hm; cases hm

include hrel

/-- **`w_h` on the gap**: at the `a`-th cell with the mask of the cells so far, the heuristic is at most the steps
that are left, whichever of its two branches is used. -/
theorem wh_gap {kk : Nat} {x : Srch} (T : GapT w st s kk x) (hdp : x.gw.w_hdp = decide (2 ≤ kk))
    (hBv : 2 ≤ kk → BvTableOk x) (a : Nat) (ha : a < gapLen w st) (q : Std.I32) (mask : Std.U32)
    (hq : q.val = (gapV w st a : Int)) (hmask : mask.val = gmask (covAt w st x) a)
    {h : Std.I32} {x' : Srch} (hok : u2rs.gw3.Search.w_h x q mask = ok (h, x')) :
    h.val ≤ ((gapLen w st - a : Nat) : Int) := by
  have hN' : w.length ≤ 52 := by omega
  have hgap := hG.gap
  have hlen : st.H + st.T + gapLen w st = 48 := by unfold gapLen; omega
  have hlt : ∀ t ≤ gapLen w st, gapV w st t < 131072 := fun t ht => WalkGap.gapV_lt hS hN' hG ht
  have hd0 : gapV w st 0 = st.hdE := WalkGap.gapV_zero hS hN' hG
  have hde : gapV w st (gapLen w st) = st.tlE := WalkGap.gapV_end hS hN' hG
  have hfullv : x.gw.w_full.val = 2 ^ kk - 1 := T.hfull
  have hmlt := gmask_covAt_lt hS hN hG T a (by omega)
  have hmask_le : mask.val ≤ x.gw.w_full.val := by omega
  have hrestbit : ∀ o, (U2rs.WalkHK.rest x.gw.w_full.val mask.val).testBit o = true →
      o < kk ∧ (gmask (covAt w st x) a).testBit o = false := by
    intro o ho
    rw [U2rs.WalkHK.testBit_rest, hfullv, Nat.testBit_two_pow_sub_one, hmask] at ho
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ho
    exact ho
  have hpenhd : q ≠ x.hd → 1 ≤ a := by
    intro hne
    by_contra h0
    have : a = 0 := by omega
    subst this
    exact hne (IScalar.eq_of_val_eq (by rw [hq, T.hd, hd0]))
  have hmd : ∀ i j : Nat, i ≤ j → j ≤ gapLen w st → L42.mdist (gapV w st i) (gapV w st j) ≤ j - i :=
    fun i j h1 h2 => WalkGap.gapV_mdist_le hS hN' hG h1 h2
  have hcinf : ∀ p : Nat, x.cinf.val[p]! = s.cinf.val[p]! := by intro p; rw [T.cinf]
  have htl : s.tl.val = (st.tlE : Int) → True := fun _ => trivial
  by_cases hkk : 2 ≤ kk
  · have hB := hBv hkk
    have hdpt : x.gw.w_hdp = true := by rw [hdp]; exact decide_eq_true hkk
    unfold u2rs.gw3.Search.w_h at hok
    simp only [hdpt, ite_true] at hok
    -- the walk of the table proof: the gap, with a cell outside the grid at the steps the proof must not see
    let qf : Nat → Nat := fun t => if (1 ≤ t ∧ t < gapLen w st) ∨ t = a then gapV w st t else 200000
    have qfa : qf a = gapV w st a := by simp [qf]
    have qf_cell : ∀ t i, i < x.gw.w_m.val → qf t = (x.gw.w_cell.val[i]!).val.toNat →
        ((1 ≤ t ∧ t < gapLen w st) ∨ t = a) ∧ gapV w st t = (x.gw.w_cell.val[i]!).val.toNat := by
      intro t i hi e
      have hr := T.cell_rng i hi
      by_cases hc : (1 ≤ t ∧ t < gapLen w st) ∨ t = a
      · exact ⟨hc, by rw [← e]; simp [qf, hc]⟩
      · exfalso
        have : qf t = 200000 := by simp [qf, hc]
        omega
    have res := w_hv_le x q mask hB (gapLen w st) a qf ha (by rw [qfa]; exact hq) (by rw [qfa]; exact hlt a (by omega))
      hmask_le hpenhd
      (fun x0 y0 z0 d hx hy hz hd => by
        rw [qfa] at hx hy hz
        have := ent_dist_le x x0 y0 z0 (gapV w st a) (gapLen w st - a) (hlt a (by omega)) hx hy hz
          (by unfold u2rs.gw3.WINF; decide) (by omega) (T.ent a ha) hd
        omega)
      (fun i j t1 t2 h1 h2 h3 hi hj e1 e2 => by
        obtain ⟨c1, v1⟩ := qf_cell t1 i hi e1
        obtain ⟨c2, v2⟩ := qf_cell t2 j hj e2
        have b1 : 1 ≤ t1 ∧ t1 < gapLen w st := by
          rcases c1 with c | c
          · exact c
          · omega
        have b2 : 1 ≤ t2 ∧ t2 < gapLen w st := by
          rcases c2 with c | c
          · exact c
          · omega
        have wf : ∀ n < x.gw.w_m.val, ∀ t, gapV w st t = (x.gw.w_cell.val[n]!).val.toNat → ∀ d < 6,
            ((s.cinf.val[L42.mv (gapV w st t) d]!).val &&& 128) = 0 → L42.mv (gapV w st t) d ≠ st.tlE →
            (wfMask x.gw.w_f (n / 16) (n % 16)).testBit d = true := by
          intro n hn t e d hd hfree hne
          rw [wfMask_testBit hd, decide_eq_true_eq]
          have := hB.hwf_free n hn d hd
          rw [← e] at this
          refine this (by rw [hcinf]; exact hfree) (fun c => hne ?_)
          rw [c, T.tl]; simp
        have leg := WalkGap.gap_rust_legD_le hS hN' hG (s := s) hrel (a := t1) (b := t2)
          (wfa := wfMask x.gw.w_f (i / 16) (i % 16)) (wfb := wfMask x.gw.w_f (j / 16) (j % 16))
          b1.1 h2 b2.2 (wf i hi t1 v1) (wf j hj t2 v2)
        rw [← v1, ← v2]
        have comm : ∀ u f v g, L42.legD u f v g = L42.legD v g u f := by
          intro u f v g
          unfold L42.legD
          have e1 : (u == v) = (v == u) := BEq.comm
          have e2 : L42.mdist u v = L42.mdist v u := by
            unfold L42.mdist L42.absd
            split <;> split <;> split <;> split <;> split <;> split <;> omega
          rw [e1, e2, Bool.and_comm]
        rw [comm]
        exact leg)
      (fun j t h1 h2 hj e pen hpen hp => by
        obtain ⟨-, v⟩ := qf_cell t j hj e
        have qft : qf t = gapV w st t := by rw [v]; exact e
        rw [qfa, qft]
        refine WalkGap.gap_rust_legHalf_le hS hN' hG (s := s) hrel h1 h2 pen hpen hp (fun d hd hfree hne => ?_)
        rw [wfMask_testBit hd, decide_eq_true_eq]
        have := hB.hwf_free j hj d hd
        rw [← v] at this
        refine this (by rw [hcinf]; exact hfree) (fun c => hne ?_)
        rw [c, T.tl]; simp)
      (fun i t ht hi e => by
        obtain ⟨c, v⟩ := qf_cell t i hi e
        have htR : t < gapLen w st := by
          rcases c with c | c
          · exact c.2
          · omega
        have := T.st_le i hi t htR v.symm
        omega)
      (fun o ho => by
        obtain ⟨h1, h2⟩ := hrestbit o ho
        obtain ⟨t, j, a1, a2, a3, a4, a5, a6, -⟩ := unmet_later hS hN hG T a o h1 h2
        refine ⟨t, j, a1, a3, a4, ?_, a6⟩
        rw [a5]; simp [qf, a2, a3])
      hok
    have := res.2.2.2
    omega
  · have hdpf : x.gw.w_hdp = false := by rw [hdp]; exact decide_eq_false hkk
    have hrR : gapV w st (gapLen w st) < 131072 := hlt _ (le_refl _)
    have res := w_h_scalar_le x q mask T.hm (by rw [T.hk]; exact T.hkk) T.cell_rng T.coords hdpf (gapLen w st) a
      (gapV w st) ha hq (hlt a (by omega)) hrR (by rw [hde]; exact T.htx) (by rw [hde]; exact T.hty)
      (by rw [hde]; exact T.htz)
      (by have := hmd a (gapLen w st) (by omega) (le_refl _); omega)
      (fun t h1 h2 => by have := hmd a t h1 (by omega); omega)
      (fun i t h1 h2 hi e => by have := T.st_le i hi t h2 e.symm; omega)
      (fun o ho hbit => by
        rw [T.hk] at ho
        rw [hmask] at hbit
        obtain ⟨t, j, a1, -, a3, a4, a5, -, a7⟩ := unmet_later hS hN hG T a o ho hbit
        exact ⟨t, j, by omega, a3, a4, a5.symm, a7⟩)
      hok
    have := res.2.2
    omega

/-- **`wc_pass` on the gap**: the per-axis test passes at a gap cell, for any step counts at most those of the gap. -/
theorem wc_gap {kk : Nat} {x : Srch} (T : GapT w st s kk x) (hcfg : Campaign s.c)
    (hlow : Aot.AotLow s st.c st.hdE st.tlE st.pend) (hwc : WcTableOk x)
    (r : Std.I32) (m2 a2 : Std.U32) (d1 : Std.I32) (b : Bool) (j : Nat) (hj : j < gapLen w st)
    (hr : r.val.toNat = gapV w st j) (hr0 : 0 ≤ r.val) (hr1 : r.val < 131072)
    (hm2 : m2.val = gmask (covAt w st x) j)
    (hax : a2.val % 32 ≤ gapPrefCnt w st 0 j) (hay : (a2.val / 32) % 32 ≤ gapPrefCnt w st 1 j)
    (haz : (a2.val / 1024) % 32 ≤ gapPrefCnt w st 2 j)
    (hok : u2rs.gw3.Search.wc_pass x r m2 a2 d1 = ok b) : b = true := by
  have hN' : w.length ≤ 52 := by omega
  have hgap := hG.gap
  have hlen : st.H + st.T + gapLen w st = 48 := by unfold gapLen; omega
  have hlt : ∀ t ≤ gapLen w st, gapV w st t < 131072 := fun t ht => WalkGap.gapV_lt hS hN' hG ht
  have hde : gapV w st (gapLen w st) = st.tlE := WalkGap.gapV_end hS hN' hG
  have hfullv : x.gw.w_full.val = 2 ^ kk - 1 := T.hfull
  have hkk6 := T.hkk
  have hpow : 2 ^ kk ≤ 64 := le_trans (Nat.pow_le_pow_right (by omega) hkk6) (by omega)
  have hrel48 : Rel s occ st w.length := by rw [hN]; exact hrel
  have hcnt : WalkGap.CntEq w st := WalkGap.cntEq_of_eq hG.c
  have hAot : WalkGap.AotLow w s :=
    WalkGap.aotLow_of_evenUp_axNeed hS hN' hG hcnt hlow.2.1 hlow.2.2.1 hlow.2.2.2
  set rem := U2rs.WalkHK.rest x.gw.w_full.val m2.val with hrem
  have hrem_le : rem ≤ x.gw.w_full.val := U2rs.WalkHK.rest_le _ _
  have hax3 : ∀ A, A < 3 → ∀ p, p < 131072 → -48 - 100 ≤ WalkTables.axCoord A p := by
    intro A hA p hp
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl <;>
      simp only [WalkTables.axCoord, L42.cx, L42.cy, L42.cz] <;> omega
  have hco : ∀ A, A < 3 → ∀ p, p < 131072 → -100 ≤ WalkTables.axCoord A p ∧ WalkTables.axCoord A p ≤ 100 := by
    intro A hA p hp
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl <;>
      simp only [WalkTables.axCoord, L42.cx, L42.cy, L42.cz] <;> omega
  have hsame : ∀ A, A < 3 → ∀ p, WalkTables.axCoord A p = WalkGap.axCoord A p := by
    intro A hA p
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl <;> rfl
  -- an unmet obligation of `rem` has a site on the rest of the gap
  have later : ∀ o < x.gw.w_k.val, rem.testBit o = true → ∃ t i, j < t ∧ t ≤ gapLen w st ∧ i < x.gw.w_m.val ∧
      (x.gw.w_cell.val[i]!).val.toNat = gapV w st t ∧ (x.gw.w_ob.val[o]!).bv.getLsbD i = true := by
    intro o ho hbit
    rw [T.hk] at ho
    have : (gmask (covAt w st x) j).testBit o = false := by
      rw [hrem, U2rs.WalkHK.testBit_rest, hm2, Bool.and_eq_true] at hbit
      simpa using hbit.2
    obtain ⟨t, i, a1, -, a3, a4, a5, -, a7⟩ := unmet_later hS hN hG T j o ho this
    exact ⟨t, i, a1, by omega, a4, a5, a7⟩
  have htab : ∀ A, A < 3 →
      (-100 ≤ ((x.gw.wc_l.val[A]!).val[rem]!).val ∧ ((x.gw.wc_l.val[A]!).val[rem]!).val ≤ 100) ∧
      (-100 ≤ ((x.gw.wc_h.val[A]!).val[rem]!).val ∧ ((x.gw.wc_h.val[A]!).val[rem]!).val ≤ 100) ∧
      (rem = 0 → ((x.gw.wc_l.val[A]!).val[rem]!).val = 100 ∧ ((x.gw.wc_h.val[A]!).val[rem]!).val = -100) ∧
      (rem ≠ 0 → (∃ t, j ≤ t ∧ t ≤ gapLen w st ∧
          WalkTables.axCoord A (gapV w st t) ≤ ((x.gw.wc_l.val[A]!).val[rem]!).val) ∧
        (∃ t, j ≤ t ∧ t ≤ gapLen w st ∧
          ((x.gw.wc_h.val[A]!).val[rem]!).val ≤ WalkTables.axCoord A (gapV w st t))) := by
    intro A hA
    obtain ⟨z0, z1, hne, hrg⟩ := hwc A hA
    have hr := hrg rem hrem_le
    by_cases h0 : rem = 0
    · rw [h0] at hr ⊢
      exact ⟨by rw [z0]; omega, by rw [z1]; omega, fun _ => ⟨z0, z1⟩, fun c => absurd rfl c⟩
    obtain ⟨⟨o1, ho1, hb1, hu1⟩, ⟨o2, ho2, hb2, hu2⟩⟩ := hne rem hrem_le h0
    obtain ⟨t1, i1, c1, c2, c3, c4, c5⟩ := later o1 ho1 hb1
    obtain ⟨t2, i2, d1', d2, d3, d4, d5⟩ := later o2 ho2 hb2
    have e1 := hu1 i1 c3 c5
    have e2 := hu2 i2 d3 d5
    rw [c4] at e1
    rw [d4] at e2
    have r1' := hco A hA _ (hlt t1 c2)
    have r2' := hco A hA _ (hlt t2 d2)
    exact ⟨⟨by omega, hr.1⟩, ⟨hr.2, by omega⟩, fun c => absurd c h0,
      fun _ => ⟨⟨t1, by omega, c2, e1⟩, ⟨t2, by omega, d2, e2⟩⟩⟩
  -- the travel of each axis
  have htrav : ∀ A, A < 3 → ∀ cr tg : Int, cr = WalkTables.axCoord A r.val.toNat →
      tg = WalkTables.axCoord A st.tlE →
      L42.trav cr tg (min (min cr tg) ((x.gw.wc_l.val[A]!).val[rem]!).val)
        (max (max cr tg) ((x.gw.wc_h.val[A]!).val[rem]!).val) ≤ (WalkGap.gapRemCnt w st A j : Int) := by
    intro A hA cr tg hcr htg
    have e1 : cr = WalkGap.axCoord A (gapV w st j) := by rw [hcr, hr, hsame A hA]
    have e2 : tg = WalkGap.axCoord A (gapV w st (gapLen w st)) := by rw [htg, hde, hsame A hA]
    rw [e1, e2]
    obtain ⟨-, -, hz, hn⟩ := htab A hA
    have r1' := hco A hA _ (hlt j (by omega))
    have r2' := hco A hA _ (hlt (gapLen w st) (le_refl _))
    rw [hsame A hA] at r1' r2'
    refine WalkGap.gapRemCnt_ge_trav_clamped hS hN' hG hA (by omega) ?_ ?_
    · by_cases h0 : rem = 0
      · left; rw [(hz h0).1]; omega
      · right
        obtain ⟨⟨t, a, b, c⟩, -⟩ := hn h0
        exact ⟨t, a, b, by rw [← hsame A hA]; exact c⟩
    · by_cases h0 : rem = 0
      · left; rw [(hz h0).2]; omega
      · right
        obtain ⟨-, ⟨t, a, b, c⟩⟩ := hn h0
        exact ⟨t, a, b, by rw [← hsame A hA]; exact c⟩
  have hfinal : ∀ A, A < 3 → ∀ ax : Int, ax ≤ (gapPrefCnt w st A j : Int) → ∀ tr : Int,
      tr ≤ (WalkGap.gapRemCnt w st A j : Int) →
      (s.cnt.val[A]!).val + ax + tr ≤ (Lean42.Spec.countAxis A w : Int) ∧
      (s.aot_l.val[A]!).val ≤ (Lean42.Spec.countAxis A w : Int) := by
    intro A hA ax hax' tr htr
    have h1 := WalkGap.gapPrefCnt_add_remCnt hgap A (j := j) (by omega)
    have h2 := WalkGap.gapTotCnt_add_placed hgap A
    have h3 : (s.cnt.val[A]!).val = (Lean42.Spec.countAxis A (L42.SP.placed w st.H st.T) : Int) := by
      rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
      · rw [hrel.cx, hcnt.1]
      · rw [hrel.cy, hcnt.2.1]
      · rw [hrel.cz, hcnt.2.2]
    refine ⟨by omega, ?_⟩
    rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
    · exact hAot.1
    · exact hAot.2.1
    · exact hAot.2.2
  have hord := hS.2.2.2.1
  have hsum := L42.SP.countAxis_sum w hS.1.2.1
  have hrcoord : ∀ A, A < 3 → WalkTables.axCoord A r.val.toNat = WalkTables.axCoord A (gapV w st j) := by
    intro A _; rw [hr]
  have htlco : ∀ A, A < 3 → -100 ≤ WalkTables.axCoord A st.tlE ∧ WalkTables.axCoord A st.tlE ≤ 100 := by
    intro A hA; rw [← hde]; exact hco A hA _ (hlt _ (le_refl _))
  refine wc_pass_spec x r m2 a2 d1 ⟨hr0, hr1⟩ (by omega)
    (by rw [T.htx]; exact htlco 0 (by omega)) (by rw [T.hty]; exact htlco 1 (by omega))
    (by rw [T.htz]; exact htlco 2 (by omega))
    (fun q hq => (htab q hq).1) (fun q hq => (htab q hq).2.1)
    (Lean42.Spec.countAxis 0 w) (Lean42.Spec.countAxis 1 w) (Lean42.Spec.countAxis 2 w) ?_ ?_ ?_ ?_ ?_ hok
  · rw [T.cnt, T.aot]
    refine hfinal 0 (by omega) _ (by exact_mod_cast hax) _ ?_
    exact htrav 0 (by omega) _ _ rfl (by rw [T.htx]; rfl)
  · rw [T.cnt, T.aot]
    refine hfinal 1 (by omega) _ (by exact_mod_cast hay) _ ?_
    exact htrav 1 (by omega) _ _ rfl (by rw [T.hty]; rfl)
  · rw [T.cnt, T.aot]
    refine hfinal 2 (by omega) _ (by exact_mod_cast haz) _ ?_
    exact htrav 2 (by omega) _ _ rfl (by rw [T.htz]; rfl)
  · have h3 : ∀ A, A < 3 → (s.cnt.val[A]!).val = (Lean42.Spec.countAxis A (L42.SP.placed w st.H st.T) : Int) := by
      intro A hA
      rcases (show A = 0 ∨ A = 1 ∨ A = 2 by omega) with rfl | rfl | rfl
      · rw [hrel.cx, hcnt.1]
      · rw [hrel.cy, hcnt.2.1]
      · rw [hrel.cz, hcnt.2.2]
    have p : ∀ A, Lean42.Spec.countAxis A (L42.SP.placed w st.H st.T) + WalkGap.gapTotCnt w st A =
        Lean42.Spec.countAxis A w := fun A => WalkGap.gapTotCnt_add_placed hgap A
    have t : WalkGap.gapTotCnt w st 0 + WalkGap.gapTotCnt w st 1 + WalkGap.gapTotCnt w st 2 = gapLen w st := by
      have a := WalkGap.gapPrefCnt_add_remCnt hgap 0 (j := 0) (by omega)
      have b := WalkGap.gapPrefCnt_add_remCnt hgap 1 (j := 0) (by omega)
      have c := WalkGap.gapPrefCnt_add_remCnt hgap 2 (j := 0) (by omega)
      have d := WalkGap.gapRemCnt_sum hS.1.2.1 hgap (j := 0) (by omega)
      rw [WalkGap.gapPrefCnt_zero] at a b c
      omega
    rw [T.cnt, h3 0 (by omega), h3 1 (by omega), h3 2 (by omega), T.hr]
    have p0 := p 0
    have p1 := p 1
    have p2 := p 2
    omega
  · rw [T.c, hcfg.n]
    have : (48#i32 : Std.I32).val = 48 := rfl
    omega

end
end U2rs.WalkFinish
