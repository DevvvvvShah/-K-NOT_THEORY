import U2rs.Proofs.WalkFinish.TablesProof

/-! # The relaxed system of the gap, `TableHyps`, and the campaign theorem without assumption -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs U2rs.Main U2rs.Refine U2rs.WalkDfs U2rs.WalkTables
open U2rs.WalkGap (gapV gapK gapLen gapPrefCnt)

theorem axis_half {k : Nat} (hk : k < 6) : Lean42.Spec.axis k = k / 2 := by
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

/-- **`TableHyps` holds.** -/
theorem tableHyps : TableHyps := by
  intro w s occ st r1 li nn m ray kk s2 s3 used s4 hA hAt hent hu hsites hlens self1 hp h0v self2 hh
  have T4 := gapT_atSites hA hAt hent hu hsites
  obtain ⟨hr1R, hR8, hR26, hsum⟩ := gapLen_range hA
  have hS := hA.surv
  have hN : w.length ≤ 50 := hA.len
  have hN' : w.length ≤ 52 := by omega
  have hG := hA.good
  have hrel := hA.rel
  have hrel' : Rel s occ st w.length := hrel
  have hH1 := hA.ends.1
  have hT1 := hA.ends.2
  have hcfg := hA.cfg
  have hkk6 := T4.hkk
  set R := gapLen w st with hRdef
  have hlt : ∀ t ≤ R, gapV w st t < 131072 := fun t ht => WalkGap.gapV_lt hS hN' hG ht
  have hd0 : gapV w st 0 = st.hdE := WalkGap.gapV_zero hS hN' hG
  have hde : gapV w st R = st.tlE := WalkGap.gapV_end hS hN' hG
  -- the tables that the search uses
  set s4' : Srch := { s4 with gw := { s4.gw with w_states := 0#u64, w_hins := 0#i32, w_hdp := (kk >= 2#usize) } }
    with hs4'
  have T4' : GapT w st s kk.val s4' :=
    ⟨T4.hd, T4.tl, T4.hkk, T4.hm, T4.hk, T4.hfull, T4.hr, T4.htx, T4.hty, T4.htz, T4.cinf, T4.cnt, T4.aot, T4.c,
      T4.cell_rng, T4.nodup, T4.coords, T4.cobl_len, T4.cobl_lt, T4.cov_cell, T4.st_nn, T4.st_le, T4.ent, T4.ob_lt,
      T4.cov_gap⟩
  have hdp : (kk >= 2#usize : Bool) = decide (2 ≤ kk.val) := by
    exact decide_eq_decide.mpr (by constructor <;> intro h <;> exact h)
  -- after `finishPrep`
  have prepped : GapT w st s kk.val self1 ∧ self1.gw.w_hdp = decide (2 ≤ kk.val) ∧ (2 ≤ kk.val → BvTableOk self1) := by
    unfold finishPrep at hp
    split at hp
    · rename_i h2
      have h2' : 2 ≤ kk.val := h2
      have hsites' : SitesOk s4' := by
        have hfv : s4.gw.w_full.val < 1024 := by
          have := T4.hfull
          have : 2 ^ kk.val ≤ 1024 := le_trans (Nat.pow_le_pow_right (by omega) hkk6) (by omega)
          have := Nat.two_pow_pos kk.val
          omega
        refine ⟨T4.hm, by show s4.gw.w_k.val ≤ 10; rw [T4.hk]; exact hkk6, hfv, ?_, ?_, ?_, T4.cell_rng, T4.nodup,
          ?_, T4.st_nn, T4.coords⟩
        · show s4.gw.w_full.val < s4.gw.w_bv.val.length
          rw [hlens.2.1]; omega
        · show s4.gw.w_full.val < s4.gw.w_br.val.length
          rw [hlens.2.2]; omega
        · show s4.gw.w_m.val ≤ s4.gw.w_d.val.length
          rw [hlens.1]; exact T4.hm
        · show s4.cinf.val.length = 131072
          rw [T4.cinf]; exact hA.clean.len
      obtain ⟨fr, hBv⟩ := w_prep_bv_ok s4' hsites' hp
      have T1 : GapT w st s kk.val self1 := by
        have e := fr
        have co := hBv.hcoords
        refine ⟨by rw [e]; exact T4.hd, by rw [e]; exact T4.tl, hkk6, by rw [e]; exact T4.hm, by rw [e]; exact T4.hk,
          by rw [e]; exact T4.hfull, by rw [e]; exact T4.hr, by rw [e]; exact T4.htx, by rw [e]; exact T4.hty,
          by rw [e]; exact T4.htz, by rw [e]; exact T4.cinf, by rw [e]; exact T4.cnt, by rw [e]; exact T4.aot,
          by rw [e]; exact T4.c, by rw [e]; exact T4.cell_rng, by rw [e]; exact T4.nodup, co,
          by rw [e]; exact T4.cobl_len, by rw [e]; exact T4.cobl_lt, by rw [e]; exact T4.cov_cell,
          by rw [e]; exact T4.st_nn, by rw [e]; exact T4.st_le,
          fun t ht => by unfold EntCond; rw [e]; exact T4.ent t ht,
          by rw [e]; exact T4.ob_lt, by rw [e]; exact T4.cov_gap⟩
      refine ⟨T1, ?_, fun _ => hBv⟩
      rw [fr]; exact hdp
    · rename_i h2
      have e := (Aeneas.Std.Result.ok_injective hp).symm
      have h2' : ¬ 2 ≤ kk.val := h2
      refine ⟨by rw [e]; exact T4', by rw [e]; exact hdp, fun c => absurd c h2'⟩
  obtain ⟨T1, hdp1, hBv1⟩ := prepped
  -- the first bound
  have h0hd : self1.hd.val = (gapV w st 0 : Int) := by rw [T1.hd, hd0]
  have h0le : h0v.val ≤ r1.val := by
    have := wh_gap hS hN hG hrel T1 hdp1 hBv1 0 (by omega) self1.hd 0#u32 h0hd (by rfl) hh
    omega
  refine ⟨h0le, fun t0 t1 l1 l2 self3 hL hwc => ?_⟩
  -- after `w_h`
  have fr2 := (w_h_frame_nonneg _ _ _ hh).1
  have T2 : GapT w st s kk.val self2 :=
    ⟨by rw [fr2]; exact T1.hd, by rw [fr2]; exact T1.tl, hkk6, by rw [fr2]; exact T1.hm, by rw [fr2]; exact T1.hk,
      by rw [fr2]; exact T1.hfull, by rw [fr2]; exact T1.hr, by rw [fr2]; exact T1.htx, by rw [fr2]; exact T1.hty,
      by rw [fr2]; exact T1.htz, by rw [fr2]; exact T1.cinf, by rw [fr2]; exact T1.cnt, by rw [fr2]; exact T1.aot,
      by rw [fr2]; exact T1.c, by rw [fr2]; exact T1.cell_rng, by rw [fr2]; exact T1.nodup,
      by rw [fr2]; exact T1.coords, by rw [fr2]; exact T1.cobl_len, by rw [fr2]; exact T1.cobl_lt,
      by rw [fr2]; exact T1.cov_cell, by rw [fr2]; exact T1.st_nn, by rw [fr2]; exact T1.st_le,
      fun t ht => by unfold EntCond; rw [fr2]; exact T1.ent t ht,
      by rw [fr2]; exact T1.ob_lt, by rw [fr2]; exact T1.cov_gap⟩
  have hdp2 : self2.gw.w_hdp = decide (2 ≤ kk.val) := by rw [fr2]; exact hdp1
  have hBv2 : 2 ≤ kk.val → BvTableOk self2 := fun h => w_h_bv _ _ _ (hBv1 h) hh
  -- after `wc_prep`
  set s2w : Srch := { self2 with gw := { self2.gw with w_cins := 0#i32, w3_t0 := t0, w3_t1 := t1 } } with hs2w
  have hfull2 : s2w.gw.w_full.val < 2 ^ s2w.gw.w_k.val := by
    show self2.gw.w_full.val < 2 ^ self2.gw.w_k.val
    rw [T2.hfull, T2.hk]
    have := Nat.two_pow_pos kk.val
    omega
  obtain ⟨fr3, hwct⟩ := wc_prep_spec_uncond s2w T2.hm (by show self2.gw.w_k.val ≤ 10; rw [T2.hk]; exact hkk6) hfull2
    T2.coords (fun o ho i hb => by
      change o < self2.gw.w_k.val at ho
      rw [T2.hk] at ho
      exact T2.ob_lt o ho i hb) T2.cell_rng hwc
  have T3 : GapT w st s kk.val self3 :=
    ⟨by rw [fr3]; exact T2.hd, by rw [fr3]; exact T2.tl, hkk6, by rw [fr3]; exact T2.hm, by rw [fr3]; exact T2.hk,
      by rw [fr3]; exact T2.hfull, by rw [fr3]; exact T2.hr, by rw [fr3]; exact T2.htx, by rw [fr3]; exact T2.hty,
      by rw [fr3]; exact T2.htz, by rw [fr3]; exact T2.cinf, by rw [fr3]; exact T2.cnt, by rw [fr3]; exact T2.aot,
      by rw [fr3]; exact T2.c, by rw [fr3]; exact T2.cell_rng, by rw [fr3]; exact T2.nodup,
      by rw [fr3]; exact T2.coords, by rw [fr3]; exact T2.cobl_len, by rw [fr3]; exact T2.cobl_lt,
      by rw [fr3]; exact T2.cov_cell, by rw [fr3]; exact T2.st_nn, by rw [fr3]; exact T2.st_le,
      fun t ht => by unfold EntCond; rw [fr3]; exact T2.ent t ht,
      by rw [fr3]; exact T2.ob_lt, by rw [fr3]; exact T2.cov_gap⟩
  have hdp3 : self3.gw.w_hdp = decide (2 ≤ kk.val) := by rw [fr3]; exact hdp2
  have hBv3 : 2 ≤ kk.val → BvTableOk self3 := fun h => by
    have hb := hBv2 h
    rw [fr3]
    exact ⟨hb.hm, hb.hk, hb.hfull, hb.hnv_le, hb.hnv_cov, hb.hcell_rng, hb.hcoords, hb.hwf_bit, hb.hwf_free,
      hb.hbv_len, hb.hbr_len, hb.hd_le, hb.hb0_le, hb.hbv_nonneg, hb.hbv_rec, hb.hbrok⟩
  have ht0_3 : self3.gw.w3_t0 = t0 := by rw [fr3]
  have ht1_3 : self3.gw.w3_t1 = t1 := by rw [fr3]
  -- the letters
  have hlb2 : self2.lb = s.lb ∧ self2.nh = s.nh ∧ self2.nt = s.nt := by
    have e1 : self2.lb = s4.lb ∧ self2.nh = s4.nh ∧ self2.nt = s4.nt := by
      unfold finishPrep at hp
      split at hp
      · have H : Refine.Fr s4 self1 := by
          have a := (Only.gw3_Search_w_prep_bv_k (Only.cl_H s4) s4' (by exact rfl) _ hp)
          have b := (Clean.gw3_Search_w_prep_bv_k (cinf_cl s4.cinf) s4' (by exact rfl) _ hp)
          exact ⟨a, b⟩
        obtain ⟨-, -, -, -, a, b, c, -⟩ := fr_parts H
        rw [fr2]; exact ⟨a, b, c⟩
      · rw [fr2, ← Aeneas.Std.Result.ok_injective hp]; exact ⟨rfl, rfl, rfl⟩
    have e2 : s4.lb = s.lb ∧ s4.nh = s.nh ∧ s4.nt = s.nt := by
      have hfr := fr_atEntries hAt
      have h3 : Only.H s s3 := (Only.gw3_Search_gw_entries_k (Only.cl_H s) s2 hfr.1 _ hent).2
      have h4 : Only.H s s4 := Only.gw3_Search_gw_sites_k (Only.cl_H s) s3 _ _ _ h3 _ hsites
      unfold Only.H at h4
      simp only [Prod.mk.injEq] at h4
      tauto
    exact ⟨e1.1.trans e2.1, e1.2.1.trans e2.2.1, e1.2.2.trans e2.2.2⟩
  obtain ⟨hlb, hnh, hnt⟩ := hlb2
  have hnhv : self2.nh.val = st.H := by rw [hnh]; exact hrel.hH
  have hntv : self2.nt.val = st.T := by rw [hnt]; exact hrel.hT
  have hHT48 : st.H + st.T ≤ 50 := hrel.hHT
  have ltv : ∀ (k : Std.I32) (r : Std.I32), -60 ≤ k.val → k.val < 62 → u2rs.search.Search.lt self2 k = ok r →
      r = s.lb.val[(60 + k.val).toNat]! := by
    intro k r h1 h2 h
    have H := U2rs.lt_spec self2 k ⟨h1, h2⟩
    rw [h, WP.spec_ok, hlb] at H
    exact H
  have negv : ∀ (a i : Std.I32), 0 ≤ a.val → a.val ≤ 50 → -. a = ok i → i.val = -a.val := by
    intro a i h1 h2 h
    have hs : -. a ⦃ r => r.val = -a.val ⦄ := by step; omega
    rw [h, WP.spec_ok] at hs; exact hs
  have subv : ∀ (a b c : Std.I32), a - b = ok c → c.val = a.val - b.val := by
    intro a b c h
    have H := IScalar.sub_equiv a b; rw [h] at H; exact H.2.1
  have ht0v : t0.val = WalkGap.rustT0 s := by
    have h := hL.h0
    have hge : self2.nt >= 1#i32 := by
      show (1 : Int) ≤ self2.nt.val
      omega
    rw [if_pos hge] at h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    have hiv := negv _ _ (by omega) (by omega) hi
    have e := ltv i t0 (by omega) (by omega) h
    unfold WalkGap.rustT0
    have h1 : 1 ≤ s.nt.val := by rw [← hnt]; omega
    rw [if_pos h1, e, show (60 + i.val).toNat = (60 - s.nt.val).toNat by rw [hiv, hnt]; omega]
  have ht1v : t1.val = WalkGap.rustT1 s := by
    have h := hL.h1
    unfold WalkGap.rustT1
    by_cases h2 : self2.nt >= 2#i32
    · have h2' : (2 : Int) ≤ self2.nt.val := h2
      rw [if_pos h2] at h
      obtain ⟨i, hi, h⟩ := ok_bind_inv h
      obtain ⟨i3, hi3, h⟩ := ok_bind_inv h
      have hiv := negv _ _ (by omega) (by omega) hi
      have hi3v : i3.val = i.val + 1 := by rw [iadd_val hi3]; rfl
      have e := ltv i3 t1 (by omega) (by omega) h
      have h1 : 2 ≤ s.nt.val := by rw [← hnt]; exact h2'
      rw [if_pos h1, e, show (60 + i3.val).toNat = (60 - s.nt.val + 1).toNat by rw [hi3v, hiv, hnt]; omega]
    · rw [if_neg h2] at h
      have h2' : ¬ (2 : Int) ≤ self2.nt.val := h2
      have h1 : ¬ 2 ≤ s.nt.val := by rw [← hnt]; exact h2'
      rw [if_neg h1, ← Aeneas.Std.Result.ok_injective h]; rfl
  have hl1v : l1.val = WalkGap.rustH1 s := by
    have h := hL.h2
    have hge : self2.nh >= 1#i32 := by
      show (1 : Int) ≤ self2.nh.val
      omega
    rw [if_pos hge] at h
    obtain ⟨i, hi, h⟩ := ok_bind_inv h
    have hiv : i.val = self2.nh.val - 1 := by rw [subv _ _ _ hi]; rfl
    have e := ltv i l1 (by omega) (by omega) h
    unfold WalkGap.rustH1
    have h1 : 1 ≤ s.nh.val := by rw [← hnh]; omega
    rw [if_pos h1, e, show (60 + i.val).toNat = (60 + s.nh.val - 1).toNat by rw [hiv, hnh]; omega]
  have hl2v : l2.val = WalkGap.rustH2 s := by
    have h := hL.h3
    unfold WalkGap.rustH2
    by_cases h2 : self2.nh >= 2#i32
    · have h2' : (2 : Int) ≤ self2.nh.val := h2
      rw [if_pos h2] at h
      obtain ⟨i, hi, h⟩ := ok_bind_inv h
      have hiv : i.val = self2.nh.val - 2 := by rw [subv _ _ _ hi]; rfl
      have e := ltv i l2 (by omega) (by omega) h
      have h1 : 2 ≤ s.nh.val := by rw [← hnh]; exact h2'
      rw [if_pos h1, e, show (60 + i.val).toNat = (60 + s.nh.val - 2).toNat by rw [hiv, hnh]; omega]
    · rw [if_neg h2] at h
      have h2' : ¬ (2 : Int) ≤ self2.nh.val := h2
      have h1 : ¬ 2 ≤ s.nh.val := by rw [← hnh]; exact h2'
      rw [if_neg h1, ← Aeneas.Std.Result.ok_injective h]; rfl
  -- the letters as numbers
  set H1 : Nat := Lean42.Spec.dir w (st.H - 1) with hH1d
  set H2 : Nat := if 2 ≤ st.H then Lean42.Spec.dir w (st.H - 2) else 7 with hH2d
  have hH1lt : H1 < 6 := L42.SP.dir_lt hS.1.2.1 _
  have hrH1 : WalkGap.rustH1 s = (H1 : Int) := WalkGap.rustH1_eq hS hN' hG hrel' hH1
  have hrH2 : WalkGap.rustH2 s = (H2 : Int) := by
    by_cases h : 2 ≤ st.H
    · rw [WalkGap.rustH2_eq hS hN' hG hrel' h, hH2d, if_pos h]
    · rw [WalkGap.rustH2_none hS hN' hG hrel' (by omega), hH2d, if_neg h]; rfl
  have hH2c : H2 < 6 ∨ H2 = 7 := by
    rw [hH2d]; split
    · exact Or.inl (L42.SP.dir_lt hS.1.2.1 _)
    · exact Or.inr rfl
  have hk6 : ∀ j, gapK w st j < 6 := fun j => WalkGap.gapK_lt hS hN' hG j
  have ht0lt : WalkGap.rustT0 s < 6 := by
    have := WalkGap.rustT0_eq hS hN' hG hrel' hT1
    have := L42.SP.dir_lt hS.1.2.1 (w.length - st.T)
    omega
  have ht1lt : WalkGap.rustT1 s < 6 := by
    by_cases h : 2 ≤ st.T
    · have := WalkGap.rustT1_eq hS hN' hG hrel' h
      have := L42.SP.dir_lt hS.1.2.1 (w.length - st.T + 1)
      omega
    · have := WalkGap.rustT1_neg hS hN' hG hrel' (by omega); omega
  -- the system
  have hmlt : ∀ a ≤ R, gmask (covAt w st self3) a < 2 ^ kk.val := fun a ha => gmask_covAt_lt hS hN hG T3 a ha
  have hpow : 2 ^ kk.val ≤ 1024 := le_trans (Nat.pow_le_pow_right (by omega) hkk6) (by omega)
  have hinj : ∀ a b, a < R → b < R → gapV w st a = gapV w st b → a = b :=
    fun a b ha hb h => gap_inj hS hN hG ha hb h hH1 hT1
  classical
  let Hf : Nat → Nat → Int := fun q mk =>
    if h : ∃ a, a < R ∧ q = gapV w st a ∧ mk = gmask (covAt w st self3) a then ((R - Nat.find h : Nat) : Int)
    else 2147483647
  have Hf_nn : ∀ q mk, 0 ≤ Hf q mk := by
    intro q mk; simp only [Hf]; split <;> omega
  have Hf_gap : ∀ a < R, Hf (gapV w st a) (gmask (covAt w st self3) a) = ((R - a : Nat) : Int) := by
    intro a ha
    have h : ∃ a', a' < R ∧ gapV w st a = gapV w st a' ∧
        gmask (covAt w st self3) a = gmask (covAt w st self3) a' := ⟨a, ha, rfl, rfl⟩
    simp only [Hf, dif_pos h]
    obtain ⟨f1, f2, -⟩ := Nat.find_spec h
    rw [← hinj a _ ha f1 f2]
  let env : DfsEnv :=
    { hd := st.hdE, tl := st.tlE, w_full := 2 ^ kk.val - 1, w_r := R, w3_t0 := WalkGap.rustT0 s,
      w3_t1 := WalkGap.rustT1 s, l1_root := H1, cinf := fun p => (s.cinf.val[p]!).val,
      cov := fun p => (self3.cobl.val[p]!).val % 1024, H := Hf,
      wcPass := fun q mk ax ay az => ∃ j, j < R ∧ q = gapV w st j ∧ mk = gmask (covAt w st self3) j ∧
        ax ≤ gapPrefCnt w st 0 j ∧ ay ≤ gapPrefCnt w st 1 j ∧ az ≤ gapPrefCnt w st 2 j
      hfull_lt := by omega
      hwr_le := by omega
      hH_nonneg := Hf_nn
      hcov_lt := fun p _ => Nat.mod_lt _ (by omega)
      hnb_in_range := by
        intro p hp hc k hk
        have hbox0 : p = st.hdE → L42.SP.Box p := by
          intro e; rw [e, ← hd0]; exact WalkGap.box_gapV hS hN' hG (by omega)
        have hd : ∀ k < 6, WalkDfs.stepDelta k = U2rs.WalkTablesPrep.stepDelta k := by
          intro k hk
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
        rcases hc with h | h
        · have hb := hbox0 h
          unfold L42.SP.Box at hb
          have bnd : -4096 ≤ WalkDfs.stepDelta k ∧ WalkDfs.stepDelta k ≤ 4096 := by
            rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          omega
        · have halw : allowedR p = true := by
            by_contra hna
            have h3 : (s.allowed.val[p]!).val = 0 := by
              by_contra h4; exact hna ((hrel.alw _ hp).1 h4)
            exact (hrel.cinfR p hp).2 (Or.inr h3) h
          rw [hd k hk]
          have nb : ∀ j < 6, WalkTablesPrep.stepDelta j = - WalkTablesPrep.stepDelta k →
              0 ≤ (p : Int) + WalkTablesPrep.stepDelta k ∧ (p : Int) + WalkTablesPrep.stepDelta k < 131072 := by
            intro j hj e
            have h := WalkTablesPrep.allowedR_nb_in_range (c := p) halw j hj
            rw [e] at h
            omega
          rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
          · exact nb 1 (by omega) (by decide)
          · exact nb 0 (by omega) (by decide)
          · exact nb 3 (by omega) (by decide)
          · exact nb 2 (by omega) (by decide)
          · exact nb 5 (by omega) (by decide)
          · exact nb 4 (by omega) (by decide)
      hwc_mono := by
        rintro q mk ax1 ay1 az1 ax2 ay2 az2 hx hy hz ⟨j, a, b, c, d, e, f⟩
        exact ⟨j, a, b, c, by omega, by omega, by omega⟩ }
  have covv : ∀ t ≤ R, env.cov (gapV w st t) = covAt w st self3 t := by
    intro t ht
    show (self3.cobl.val[gapV w st t]!).val % 1024 = _
    have := T3.cobl_lt _ (hlt t ht)
    exact Nat.mod_eq_of_lt (by omega)
  -- the states of the gap
  let P : Nat → DfsState := fun j =>
    { q := gapV w st j, mask := gmask (covAt w st self3) j,
      l1 := if j = 0 then H1 else gapK w st (j - 1),
      l2 := if j = 0 then H2 else if j = 1 then H1 else gapK w st (j - 2),
      ax := gapPrefCnt w st 0 j, ay := gapPrefCnt w st 1 j, az := gapPrefCnt w st 2 j }
  have hgap := hG.gap
  have depth : ∀ j ≤ R, (P j).depth = j := by
    intro j hj
    show gapPrefCnt w st 0 j + gapPrefCnt w st 1 j + gapPrefCnt w st 2 j = j
    exact WalkGap.gapPrefCnt_sum hS.1.2.1 hgap (by omega)
  have nat_ne : ∀ (a b : Nat), (a : Int) ≠ ((b : Int).toNat ^^^ 1 : Nat) → a ≠ b ^^^ 1 := by
    intro a b h e
    exact h (by rw [e]; simp)
  have letters : ∀ j < R, gapK w st j ≠ (P j).l1 ^^^ 1 ∧ gapK w st j ≠ (P j).l2 ^^^ 1 := by
    intro j hj
    by_cases h0 : j = 0
    · subst h0
      have a := WalkGap.gap_head_l1_ok hS hN' hG hrel'
      have b := WalkGap.gap_head_l2_ok hS hN' hG hrel'
      rw [hrH1] at a
      rw [hrH2] at b
      exact ⟨nat_ne _ _ a, nat_ne _ _ b⟩
    have l1e : (P j).l1 = gapK w st (j - 1) := if_neg h0
    have c1 : gapK w st j ≠ gapK w st (j - 1) ^^^ 1 := by
      have := WalkGap.gap_interior_noU1 hS hN' hG (u := j - 1) (by omega)
      rwa [show j - 1 + 1 = j by omega] at this
    refine ⟨by rw [l1e]; exact c1, ?_⟩
    by_cases h1 : j = 1
    · subst h1
      have a := WalkGap.gap_step1_l2_ok hS hN' hG hrel' (by omega)
      rw [hrH1] at a
      exact nat_ne _ _ a
    have l2e : (P j).l2 = gapK w st (j - 2) := by
      change (if j = 0 then H2 else if j = 1 then H1 else gapK w st (j - 2)) = _
      rw [if_neg h0, if_neg h1]
    rw [l2e]
    have := WalkGap.gap_interior_noU2 hS hN' hG (u := j - 2) (by omega)
    rwa [show j - 2 + 2 = j by omega] at this
  have stepd : ∀ j < R, ((gapV w st j : Nat) : Int) + WalkDfs.stepDelta (gapK w st j) = (gapV w st (j + 1) : Int) := by
    intro j hj
    have h := WalkGap.gapV_step_eq hS hN' hG (j := j) hj
    have e : WalkDfs.stepDelta (gapK w st j) = WalkGap.stepDelta (gapK w st j) := by
      have := hk6 j
      rcases (show gapK w st j = 0 ∨ gapK w st j = 1 ∨ gapK w st j = 2 ∨ gapK w st j = 3 ∨ gapK w st j = 4 ∨
        gapK w st j = 5 by omega) with e | e | e | e | e | e <;> rw [e] <;> rfl
    rw [e, h]
  have prefs : ∀ j < R, ∀ A, gapPrefCnt w st A (j + 1) =
      gapPrefCnt w st A j + if gapK w st j / 2 = A then 1 else 0 := by
    intro j hj A
    rw [WalkGap.gapPrefCnt_succ hgap A hj, axis_half (hk6 j)]
  have step : ∀ j, j + 1 < R → dfsStepDir env (P j) (P (j + 1)) (gapK w st j) := by
    intro j hj
    have hjR : j < R := by omega
    have l := letters j hjR
    have sd := stepd j hjR
    have hbound := hlt (j + 1) (by omega)
    have l1n : (P (j + 1)).l1 = gapK w st j := by
      change (if j + 1 = 0 then H1 else gapK w st (j + 1 - 1)) = gapK w st j
      rw [if_neg (by omega), show j + 1 - 1 = j by omega]
    have l2n : (P (j + 1)).l2 = (P j).l1 := by
      change (if j + 1 = 0 then H2 else if j + 1 = 1 then H1 else gapK w st (j + 1 - 2)) =
        (if j = 0 then H1 else gapK w st (j - 1))
      rw [if_neg (by omega)]
      by_cases h : j = 0
      · rw [if_pos (by omega), if_pos h]
      · rw [if_neg (by omega), if_neg h, show j + 1 - 2 = j - 1 by omega]
    have qn : (P (j + 1)).q = (((P j).q : Int) + WalkDfs.stepDelta (gapK w st j)).toNat := by
      show gapV w st (j + 1) = ((gapV w st j : Int) + _).toNat
      rw [sd]; simp
    refine ⟨hk6 j, l.1, l.2, ?_, ?_, qn, ?_, ?_, ?_, l1n, l2n, prefs j hjR 0, prefs j hjR 1, prefs j hjR 2, ?_, ?_⟩
    · show 0 ≤ (gapV w st j : Int) + _; rw [sd]; omega
    · show (gapV w st j : Int) + _ < 131072; rw [sd]; exact_mod_cast hbound
    · show gapV w st (j + 1) ≠ st.tlE
      exact WalkGap.gapV_ne_tl hS hN' hG (by omega) (by omega)
    · show (s.cinf.val[gapV w st (j + 1)]!).val &&& 128 = 0
      exact WalkGap.gapV_cinf_free hS hN' hG hrel (by omega) (by omega)
    · show gmask (covAt w st self3) (j + 1) = gmask (covAt w st self3) j ||| env.cov (gapV w st (j + 1))
      rw [covv (j + 1) (by omega)]; rfl
    · rw [depth j (by omega)]
      show (j : Int) + 1 + Hf (gapV w st (j + 1)) (gmask (covAt w st self3) (j + 1)) ≤ (R : Int)
      rw [Hf_gap (j + 1) hj]; omega
    · refine ⟨j + 1, hj, rfl, rfl, le_refl _, le_refl _, le_refl _⟩
  have full : gmask (covAt w st self3) (R - 1) = 2 ^ kk.val - 1 := by
    apply Nat.eq_of_testBit_eq
    intro o
    rw [Nat.testBit_two_pow_sub_one]
    by_cases ho : o < kk.val
    · rw [decide_eq_true ho]
      obtain ⟨t, j, h1, h2, h3, h4, h5, -⟩ := T3.cov_gap o ho
      refine (gmask_bit _ _ _).mpr ⟨t, h1, by omega, ?_⟩
      unfold covAt
      rw [← h4, T3.cov_cell j h3]
      exact h5
    · rw [decide_eq_false ho]
      exact Nat.testBit_eq_false_of_lt (lt_of_lt_of_le (hmlt (R - 1) (by omega))
        (Nat.pow_le_pow_right (by omega) (by omega)))
  have close : dfsClose env (P (R - 1)) := by
    have hjR : R - 1 < R := by omega
    have l := letters (R - 1) hjR
    have sd := stepd (R - 1) hjR
    rw [show R - 1 + 1 = R by omega, hde] at sd
    refine ⟨gapK w st (R - 1), hk6 _, l.1, l.2, sd, full, ?_⟩
    have nb := WalkGap.gap_tail_not_blocked hS hN' hG hrel'
    dsimp only at nb
    rw [← hRdef, if_pos (by omega)] at nb
    have l1e : (P (R - 1)).l1 = gapK w st (R - 2) := by
      change (if R - 1 = 0 then H1 else gapK w st (R - 1 - 1)) = _
      rw [if_neg (by omega), show R - 1 - 1 = R - 2 by omega]
    rw [l1e]
    exact nb
  have walk : ∀ n a, a + (n + 1) = R →
      WalkAbs.Walk (dfsSys env) (P a :: (List.range n).map (fun i => P (a + 1 + i))) := by
    intro n
    induction n with
    | zero =>
      intro a ha
      have : a = R - 1 := by omega
      subst this
      exact close
    | succ n ih =>
      intro a ha
      rw [List.range_succ_eq_map, List.map_cons, List.map_map, Nat.add_zero]
      have e : (fun i => P (a + 1 + i)) ∘ Nat.succ = fun i => P (a + 1 + 1 + i) := by
        funext i; show P (a + 1 + (i + 1)) = _; congr 1; omega
      rw [e]
      exact ⟨⟨_, step a (by omega)⟩, ih (a + 1) (by omega)⟩
  -- assembly
  let T : Srch → Prop := if 2 ≤ kk.val then BvTableOk else fun _ => True
  have hTst : Stable T := by
    simp only [T]; split
    · exact Stable.bv
    · exact Stable.triv
  have hTs : T self3 := by
    simp only [T]; split
    · exact hBv3 ‹_›
    · trivial
  have scratch_T : ∀ x : Srch, Scratch self3 x → GapT w st s kk.val x ∧ x.gw.w_hdp = decide (2 ≤ kk.val) ∧
      x.cobl = self3.cobl := by
    intro x hx
    unfold Scratch at hx
    refine ⟨⟨by rw [hx]; exact T3.hd, by rw [hx]; exact T3.tl, hkk6, by rw [hx]; exact T3.hm,
      by rw [hx]; exact T3.hk, by rw [hx]; exact T3.hfull, by rw [hx]; exact T3.hr, by rw [hx]; exact T3.htx,
      by rw [hx]; exact T3.hty, by rw [hx]; exact T3.htz, by rw [hx]; exact T3.cinf, by rw [hx]; exact T3.cnt,
      by rw [hx]; exact T3.aot, by rw [hx]; exact T3.c, by rw [hx]; exact T3.cell_rng,
      by rw [hx]; exact T3.nodup, by rw [hx]; exact T3.coords, by rw [hx]; exact T3.cobl_len,
      by rw [hx]; exact T3.cobl_lt, by rw [hx]; exact T3.cov_cell, by rw [hx]; exact T3.st_nn,
      by rw [hx]; exact T3.st_le, fun t ht => by unfold EntCond; rw [hx]; exact T3.ent t ht,
      by rw [hx]; exact T3.ob_lt, by rw [hx]; exact T3.cov_gap⟩, by rw [hx]; exact hdp3, by rw [hx]⟩
  have hbound : WhBound T env self3 := by
    intro x r m2 h x' hx hTx hr0 hr1 hm2 hok
    obtain ⟨Tx, hdpx, hcob⟩ := scratch_T x hx
    have hpos : r.val ≠ (env.tl : Int) → 1 ≤ h.val := fun hne => by
      refine WalkFinish.w_h_pos x r m2 hr0 hr1 (fun ⟨ex, ey, ez⟩ => hne ?_) hok
      rw [Tx.htx] at ex
      rw [Tx.hty] at ey
      rw [Tx.htz] at ez
      have htl : st.tlE < 131072 := by rw [← hde]; exact hlt R (le_refl _)
      show r.val = (st.tlE : Int)
      unfold L42.cx at ex
      unfold L42.cy at ey
      unfold L42.cz at ez
      omega
    have hBx : 2 ≤ kk.val → BvTableOk x := fun c => by
      simp only [T, if_pos c] at hTx; exact hTx
    refine ⟨?_, ?_, hpos⟩
    · simp only [T]; split
      · exact w_h_bv _ _ _ (hBx ‹_›) hok
      · trivial
    · show h.val ≤ Hf r.val.toNat m2.val
      simp only [Hf]
      split
      · rename_i hex
        obtain ⟨f1, f2, f3⟩ := Nat.find_spec hex
        have ecov : covAt w st x = covAt w st self3 := by
          funext t; unfold covAt; rw [hcob]
        exact wh_gap hS hN hG hrel Tx hdpx hBx _ f1 r m2 (by rw [← f2]; omega) (by rw [ecov]; exact f3) hok
      · have := h.hBounds
        simp only [IScalarTy.numBits] at this
        omega
  have hbase : EnvBase env self3 := by
    refine
      { hhd := T3.hd, htl := T3.tl, hfull := T3.hfull, hwr := T3.hr
        ht0 := by rw [ht0_3]; exact ht0v
        ht1 := by rw [ht1_3]; exact ht1v
        ht0_rng := ht0lt, ht1_rng := ht1lt
        hcinf_len := by rw [T3.cinf]; exact hA.clean.len
        hcinf_eq := fun p _ => by rw [T3.cinf]
        hcobl_len := T3.cobl_len
        hcobl_eq := fun p hp => by
          show _ = (self3.cobl.val[p]!).val % 1024
          have := T3.cobl_lt p hp
          exact (Nat.mod_eq_of_lt (by omega)).symm
        hwc := fun r m2 a2 d1 b hr0 hr1 hm2 hok hp => by
          obtain ⟨j, hj, hr, hm, hax, hay, haz⟩ := hp
          exact wc_gap hS hN hG hrel T3 hcfg hA.low hwct r m2 a2 d1 b j hj hr hr0 hr1 hm hax hay haz hok }
  have hP0 : ValidNode env (P 0) := by
    refine
      { hq := hlt 0 (by omega), hq_ok := Or.inl hd0, hmask := (by show (0 : Nat) < 1024; omega)
        hdepth := by rw [depth 0 (by omega)]; show 0 < R; omega
        hl1 := Or.inl hH1lt
        hl2 := hH2c
        hroot_l1 := fun _ => rfl }
  have hsd : Sep env (P 1) (P 1 :: (List.range (R - 2)).map (fun i => P (2 + i))) := by
    intro Z hZ
    have hZ' : ∃ j, 1 ≤ j ∧ j < R ∧ Z = P j := by
      rcases List.mem_cons.mp hZ with h | h
      · exact ⟨1, le_refl _, by omega, h⟩
      · obtain ⟨i, hi, e⟩ := List.mem_map.mp h
        rw [List.mem_range] at hi
        exact ⟨2 + i, by omega, by omega, e.symm⟩
    obtain ⟨j, hj1, hjR, rfl⟩ := hZ'
    refine ⟨WalkGap.gapV_ne_hd hS hN' hG hj1 hjR, fun hne k hk hl h => ?_⟩
    have hj2 : 2 ≤ j := by
      rcases Nat.lt_or_ge j 2 with h | h
      · have : j = 1 := by omega
        subst this; exact absurd rfl hne
      · exact h
    have l1e : (P j).l1 = gapK w st (j - 1) := if_neg (by omega)
    rw [l1e] at hl
    have sd := stepd (j - 1) (by omega)
    rw [show j - 1 + 1 = j by omega, hl] at sd
    have e : gapV w st (j - 1) = st.hdE := by
      have : ((P j).q : Int) = (gapV w st j : Int) := rfl
      have henv : (env.hd : Int) = (st.hdE : Int) := rfl
      omega
    exact WalkGap.gapV_ne_hd hS hN' hG (j := j - 1) (by omega) (by omega) e
  refine ⟨env, P 0, T, hTst, hTs, hbase, hbound, hP0, ?_, rfl, depth 0 (by omega), ?_, ?_, ?_, hd0, Or.inr ?_⟩
  · show self3.hd.val = (gapV w st 0 : Int)
    rw [T3.hd, hd0]
  · show l1.val = (H1 : Int)
    rw [hl1v, hrH1]
  · show l2.val = (H2 : Int)
    rw [hl2v, hrH2]
  · show gapPrefCnt w st 0 0 + 32 * gapPrefCnt w st 1 0 + 1024 * gapPrefCnt w st 2 0 = 0
    simp [WalkGap.gapPrefCnt_zero]
  · refine ⟨P 1, (List.range (R - 2)).map (fun i => P (2 + i)), ?_, ?_, hsd⟩
    · have e : Lean42.Spec.dir w st.H = gapK w st 0 := by unfold gapK; rw [Nat.add_zero]
      rw [e]
      exact step 0 (by omega)
    · have := walk (R - 2) 1 (by omega)
      exact this

end U2rs.WalkFinish

namespace U2rs.Refine
open U2rs U2rs.Main

/-- **The campaign with `rcFast` additions.** The options of `Opts`, and `WordHyps` for the word. `collect_prefixes split` (any split from 1 to n - 1) lists a task such that every run of
it that returns, on a worker that has run any tasks before, outputs `w`. No assumption about the walk search. -/
theorem campaign_misses_nothing_opts {c : u2rs.cfg.Cfg} (hc : Opts c)
    {s0 s_col : Srch} (h0 : u2rs.search.Search.new c = ok s0)
    {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run :=
  campaign_misses_nothing_of_walk_tables U2rs.WalkFinish.tableHyps hc h0 hs1 hs2 hcol hS hN hτ hW

/-- one unsplit run (`new`, `start`, `dfs`) that returns outputs every surviving word of length 48 -/
theorem search_misses_nothing_opts {c : u2rs.cfg.Cfg} {s s1 s2 : Srch} (hc : Opts c)
    (h0 : u2rs.search.Search.new c = ok s) (h1 : u2rs.search.Search.start s = ok s1)
    (h2 : u2rs.search.Search.dfs s1 = ok s2) {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : (w.length : Int) = c.n.val)
    (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : wordInOut w s2 :=
  search_misses_nothing (walkFinish_of_tables (finishHyps_of_tables U2rs.WalkFinish.tableHyps)) hc h0 h1 h2 hS hN hτ hW

/-- **The campaign misses no surviving word of length 48** (every `rcFast` addition off). `collect_prefixes 12` lists a
task such that every run of it that returns, on a worker that has run any tasks before, outputs `w`. No assumption about
the walk search. -/
theorem campaign_misses_nothing_final {c : u2rs.cfg.Cfg} (hc : Campaign c)
    {s0 s_col : Srch} (h0 : u2rs.search.Search.new c = ok s0)
    (hcol : u2rs.search.Search.collect_prefixes s0 12#i32 = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length = 48) (hτ : Lean42.Spec.TauOK w) :
    ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run :=
  campaign_misses_nothing_opts hc.toOpts h0 (by decide) (by rw [hc.n48]; decide) hcol hS
    (by rw [hN, hc.n48]; rfl) hτ (hc.wordHyps w)

/-- one unsplit run (`new`, `start`, `dfs`) that returns outputs every surviving word of length 48 -/
theorem search_misses_nothing_final {c : u2rs.cfg.Cfg} {s s1 s2 : Srch} (hc : Campaign c)
    (h0 : u2rs.search.Search.new c = ok s) (h1 : u2rs.search.Search.start s = ok s1)
    (h2 : u2rs.search.Search.dfs s1 = ok s2) {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : w.length = 48)
    (hτ : Lean42.Spec.TauOK w) : wordInOut w s2 :=
  search_misses_nothing_opts hc.toOpts h0 h1 h2 hS (by rw [hN, hc.n48]; rfl) hτ (hc.wordHyps w)

end U2rs.Refine
