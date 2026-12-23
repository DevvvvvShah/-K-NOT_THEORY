import U2rs.Proofs.Select.Select
import U2rs.Proofs.WalkFinish.Finish2
import U2rs.Proofs.WalkFinish.Cells
import U2rs.Proofs.WalkFinish.Sites
import U2rs.Proofs.Refine.EnGen

/-! # The tables of a walk at a node of a surviving word, along its gap

`gapT_atSites`: after `gw_collect`, `gw_dominate`, `gw_entries` and `gw_sites`, every kept obligation has a site on the
gap of `w`, the start cost of a site on the gap is at most the steps that are left there, and every gap cell passes the
entry test. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs U2rs.Main U2rs.Refine U2rs.WalkDfs U2rs.WalkTablesPrep
open U2rs.WalkGap (gapV gapK gapLen)

/-- what `ent_dist` needs to answer at most `R_rem` at the cell `q` -/
def EntCond (x : Srch) (q R_rem : Nat) : Prop :=
  (∃ l < (16 : Nat), ((x.gw.w_ex.val[l]!) : Std.I16).val = L42.cx q ∧
      ((x.gw.w_ey.val[l]!) : Std.I16).val = L42.cy q ∧ ((x.gw.w_ez.val[l]!) : Std.I16).val = L42.cz q) ∨
    (0 < x.gw.w_ne2.val ∧ x.gw.w_ne2.val ≤ 32 ∧
      ∃ z < x.gw.w_ne2.val, ∃ c2 < 131072,
        ((x.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2 ∧
        ((x.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2 ∧
        ((x.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2 ∧
        (L42.mdist q c2 + 2 : Int) ≤ (R_rem : Int))

/-- the site tables `x` against the gap of `w` -/
structure GapT (w : List Nat) (st : L42.St) (s : Srch) (kk : Nat) (x : Srch) : Prop where
  hd : x.hd.val = (st.hdE : Int)
  tl : x.tl.val = (st.tlE : Int)
  hkk : kk ≤ 10
  hm : x.gw.w_m.val ≤ 64
  hk : x.gw.w_k.val = kk
  hfull : x.gw.w_full.val = 2 ^ kk - 1
  hr : x.gw.w_r.val = (gapLen w st : Int)
  htx : x.gw.w_tx.val = L42.cx st.tlE
  hty : x.gw.w_ty.val = L42.cy st.tlE
  htz : x.gw.w_tz.val = L42.cz st.tlE
  cinf : x.cinf = s.cinf
  cnt : x.cnt = s.cnt
  aot : x.aot_l = s.aot_l
  c : x.c = s.c
  cell_rng : ∀ j < x.gw.w_m.val, 0 ≤ (x.gw.w_cell.val[j]!).val ∧ (x.gw.w_cell.val[j]!).val < 131072
  nodup : ∀ a < x.gw.w_m.val, ∀ b < x.gw.w_m.val, a ≠ b →
    (x.gw.w_cell.val[a]!).val.toNat ≠ (x.gw.w_cell.val[b]!).val.toNat
  coords : ∀ j < x.gw.w_m.val,
    ((x.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (x.gw.w_cell.val[j]!).val.toNat ∧
    ((x.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (x.gw.w_cell.val[j]!).val.toNat ∧
    ((x.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (x.gw.w_cell.val[j]!).val.toNat
  cobl_len : x.cobl.val.length = 131072
  cobl_lt : ∀ p < 131072, (x.cobl.val[p]!).val < 2 ^ kk
  cov_cell : ∀ j < x.gw.w_m.val, (x.cobl.val[(x.gw.w_cell.val[j]!).val.toNat]!).val = (x.gw.w_cov.val[j]!).val
  st_nn : ∀ j < x.gw.w_m.val, 0 ≤ (x.gw.w_st.val[j]!).val
  st_le : ∀ j < x.gw.w_m.val, ∀ t < gapLen w st, (x.gw.w_cell.val[j]!).val.toNat = gapV w st t →
    (x.gw.w_st.val[j]!).val ≤ ((gapLen w st - t : Nat) : Int)
  ent : ∀ t < gapLen w st, EntCond x (gapV w st t) (gapLen w st - t)
  ob_lt : ∀ o < kk, ∀ j, (x.gw.w_ob.val[o]!).bv.getLsbD j = true → j < x.gw.w_m.val
  cov_gap : ∀ o < kk, ∃ t j, 1 ≤ t ∧ t < gapLen w st ∧ j < x.gw.w_m.val ∧
    (x.gw.w_cell.val[j]!).val.toNat = gapV w st t ∧ (x.gw.w_cov.val[j]!).bv.getLsbD o = true ∧
    (x.gw.w_ob.val[o]!).bv.getLsbD j = true

theorem shl_u32_pow (k : Std.Usize) (hk : k.val ≤ 10) {r : Std.U32} (h : 1#u32 <<< k = ok r) :
    r.val = 2 ^ k.val := by
  have hs : 1#u32 <<< k ⦃ r => r.val = 2 ^ k.val ⦄ := by
    step as ⟨r, hr⟩
    rw [hr, Nat.shiftLeft_eq, one_mul, Nat.mod_eq_of_lt]
    have hlt : 2 ^ k.val < 2 ^ 32 := Nat.pow_lt_pow_right (by omega) (by omega)
    simpa [U32.size, U32.numBits] using hlt
  rw [h] at hs
  simpa only [WP.spec_ok] using hs

/-- the two copies of the `used` loop are the same function -/
theorem used_loop_eq : u2rs.gw3.Search.gwalk3_body_loop1 = u2rs.gw3.Search.gwalk3_body_loop0 := rfl

theorem gapLen_range {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {r1 : Std.I32} {li nn : Std.Usize}
    (hA : AtWalk w s occ st r1 li nn) :
    r1.val = (gapLen w st : Int) ∧ 8 ≤ gapLen w st ∧ gapLen w st ≤ 31 ∧ st.H + st.T + gapLen w st = 48 := by
  have h1 := hA.hr1
  have h2 := hA.range
  have h3 := hA.len
  have h4 := hA.good.gap
  unfold gapLen
  omega

set_option maxHeartbeats 4000000 in
theorem gapT_atSites {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {r1 : Std.I32}
    {li nn m kk : Std.Usize} {ray : Bool} {s2 s3 s4 : Srch} {used : Std.U64}
    (hA : AtWalk w s occ st r1 li nn) (hAt : AtEntries s r1 li nn m ray kk s2)
    (hent : u2rs.gw3.Search.gw_entries s2 = ok (false, s3)) (hu : UsedOk s2 kk used)
    (hsites : u2rs.gw3.Search.gw_sites s3 m kk used = ok s4) : GapT w st s kk.val s4 := by
  have hfr2 := fr_atEntries hAt
  obtain ⟨s_in, status, k, s1, s2', hE, hcol, hs1, hdom, hprep⟩ := hAt
  have hfr_in := fr_entry hE
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := fr_parts hfr_in
  obtain ⟨g1, g2, g3, g4, g5, g6, g7, g8, g9, g10, g11, g12, g13⟩ := fr_parts hfr2
  obtain ⟨hr1R, hR8, hR26, hsum⟩ := gapLen_range hA
  have hS := hA.surv
  have hN : w.length ≤ 52 := by have := hA.len; omega
  have hG := hA.good
  have hrel := hA.rel
  have hrel' : Rel s occ st w.length := by rw [hA.len]; exact hrel
  have hP := hA.pend
  have hhd := hA.hd
  have htl := hA.tl
  have hd0 : gapV w st 0 = st.hdE := WalkGap.gapV_zero hS hN hG
  have hde : gapV w st (gapLen w st) = st.tlE := WalkGap.gapV_end hS hN hG
  have h1 : st.hdE < 131072 := by rw [← hd0]; exact WalkGap.gapV_lt hS hN hG (by omega)
  have h2 : st.tlE < 131072 := by rw [← hde]; exact WalkGap.gapV_lt hS hN hG (le_refl _)
  -- `cobl` up to `gw_entries`
  have ccl : Clean.Cl (fun x => x.cobl = s.cobl) := by
    intro a b ha hb
    unfold Clean.H at hb; simp only [Prod.mk.injEq] at hb
    exact hb.2.1.trans ha
  have cin : s_in.cobl = s.cobl := by
    have base : ∀ sb, Base s sb → sb.cobl = s.cobl := by
      rintro sb ⟨v, v1, i, -, -, rfl⟩; rfl
    rcases hE with h | ⟨sb, hb, hw⟩
    · exact base _ h
    · exact (Clean.gw3_Search_wit_genuine_k ccl sb _ _ _ _ _ _ (base sb hb) _ hw).2
  have c1 : s1.cobl = s.cobl := (Clean.gw3_Search_gw_collect_k ccl _ _ _ _ cin _ hcol).2
  have c2' : s2'.cobl = s.cobl := (Clean.gw3_Search_gw_dominate_k ccl _ _ c1 _ hdom).2
  -- `gw_collect`
  have hgapobl : ∀ a < nn.val,
      let o := s_in.obs.val[((s_in.pend.val[li.val]!).val[a]!).val.toNat]!
      ∃ u < o.cnt.val,
        (L42.mdist s_in.hd.val.toNat (o.site.val[u]!).val.toNat : Int) +
        (L42.mdist (o.site.val[u]!).val.toNat s_in.tl.val.toNat : Int) ≤ r1.val := by
    have hPG : WalkGap.PendRel s li nn st.pend := ⟨hP.hli, hP.hnp, hP.hoi0, hP.hoi1, hP.ob_sub⟩
    intro a ha
    obtain ⟨j, u, -, -, hu, hsite, -, -, hsum', -, -⟩ := WalkGap.gap_pend_site hS hN hG hrel' hPG ha
    rw [f9, f10, f11, f12, hhd, htl]
    refine ⟨u, hu, ?_⟩
    rw [hsite]
    simp only [Int.toNat_natCast]
    omega
  have hhd_in : 0 ≤ s_in.hd.val ∧ s_in.hd.val < 131072 := by rw [f11, hhd]; omega
  have htl_in : 0 ≤ s_in.tl.val ∧ s_in.tl.val < 131072 := by rw [f12, htl]; omega
  have hspec := gw_collect_spec s_in r1 li nn
    (fun a b h1 h2 h3 h4 => Geometry.mdist_spec a b ⟨h1, h2⟩ ⟨h3, h4⟩) hhd_in htl_in
    (by rw [f10]; exact hP.hli) hP.hnp
    (by rw [f10]; exact hP.hoi0) (by rw [f10, f9]; exact hP.hoi1) (by rw [f10, f9]; exact hP.ob_cnt_le)
    (by rw [f10, f9]; exact hP.ob_site_ok) hgapobl hcol
  obtain ⟨-, hst, hm64, -, hgw1, hmsk⟩ := hspec
  have hst0 : status.val = 0 := by
    rcases hst with h | h
    · exact h
    · exact absurd (IScalar.eq_of_val_eq (show status.val = (1#i32 : Std.I32).val from h)) hs1
  obtain ⟨hknn, hmsk⟩ := hmsk hst0
  have hcells : Cells s1.gw.cell_c m :=
    gw_collect_cells s_in r1 li nn (by unfold SitesRange; rw [f10, f9]; exact hP.ob_site_ok)
      (by rw [f10]; exact hP.hli) hP.hnp (by rw [f10, f9]; exact hP.hoi1) (by rw [f10]; exact hP.hoi0)
      (by rw [f10, f9]; exact hP.ob_cnt_le) hcol
  -- `gw_dominate`
  have e1c : s1.c = s.c := by
    have a1 : Only.H s s1 := (Only.gw3_Search_gw_collect_k (Only.cl_H s) s_in _ _ _ hfr_in.1 _ hcol).2
    exact (fr_parts (s := s) (x := { s1 with cinf := s.cinf }) ⟨a1, rfl⟩).1
  obtain ⟨hkkk, hkk6, -, hgw2, hkeep⟩ := U2rs.Select.gw_dominate_spec_gen s1 k (by rw [hknn]; exact hP.hnp)
    (by rw [e1c]; exact hA.cfg.gwk) hdom
  -- the preparation
  unfold WalkDfs.prep at hprep
  obtain ⟨i2, -, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i3, -, hprep⟩ := ok_bind_inv hprep
  obtain ⟨⟨i4, v2⟩, -, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i5, h5, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i6, h6, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i7, h7, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i8, h8, hprep⟩ := ok_bind_inv hprep
  obtain ⟨i9, h9, hprep⟩ := ok_bind_inv hprep
  have es2 := (Aeneas.Std.Result.ok_injective hprep).symm
  have htl2' : s2'.tl.val = (st.tlE : Int) := by
    have : s2.tl = s2'.tl := by rw [es2]
    rw [← this, g12]; exact htl
  have hfull2 : i6.val = 2 ^ kk.val - 1 := by
    have a := shl_u32_pow kk hkk6 h5
    have H := UScalar.sub_equiv i5 1#u32
    rw [h6] at H
    have h1 : (1#u32 : Std.U32).val = 1 := rfl
    have := H.2.1
    omega
  have hcoord : i7.val = L42.cx st.tlE ∧ i8.val = L42.cy st.tlE ∧ i9.val = L42.cz st.tlE := by
    have e : s2'.tl.val.toNat = st.tlE := by rw [htl2']; simp
    refine ⟨?_, ?_, ?_⟩
    · have H := Geometry.cx_spec s2'.tl (by omega)
      rw [h7, WP.spec_ok, e] at H; exact H.1
    · have H := Geometry.cy_spec s2'.tl (by omega)
      rw [h8, WP.spec_ok, e] at H; exact H.1
    · have H := Geometry.cz_spec s2'.tl (by omega) (by omega)
      rw [h9, WP.spec_ok, e] at H; exact H.1
  -- `gw_entries`
  have hR := fr_rel hfr2 hA.rel
  have hbox : L42.SP.Box st.tlE := by rw [← hde]; exact WalkGap.box_gapV hS hN hG (le_refl _)
  have htl2 : s2.tl.val = (st.tlE : Int) := by rw [g12]; exact htl
  have hhd2 : s2.hd.val = (st.hdE : Int) := by rw [g11]; exact hhd
  have sd : ∀ k < 6, U2rs.WalkTablesPrep.stepDelta k = U2rs.WalkGap.stepDelta k := by
    intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have bnd : ∀ k < 6, U2rs.WalkTablesPrep.stepDelta k ≤ 4096 ∧ -4096 ≤ U2rs.WalkTablesPrep.stepDelta k := by
    intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  have htlnb : ∀ k < 6, 0 ≤ s2.tl.val - U2rs.WalkTablesPrep.stepDelta k ∧ s2.tl.val - U2rs.WalkTablesPrep.stepDelta k < 131072 := by
    intro k hk
    have := bnd k hk
    have hb := hbox
    unfold L42.SP.Box at hb
    rw [htl2]; omega
  have hentry1 := WalkGap.gap_entry1_ok hS hN hG hR
  dsimp only at hentry1
  obtain ⟨hk1, ht1no, hc1eq, hc1free⟩ := hentry1
  have hc1lt : gapV w st (gapLen w st - 1) < 131072 := WalkGap.gapV_lt hS hN hG (by omega)
  obtain ⟨c, hc⟩ := i32_of_nat _ (show gapV w st (gapLen w st - 1) < 2147483648 by omega)
  have hisE1 : ∀ t1 : Std.I32, t1.val = WalkGap.rustT1 s2 → IsEntry1 s2 t1 (gapK w st (gapLen w st - 1)) c := by
    intro t1 ht1
    refine ⟨hk1, ?_, by rw [hc, htl2, hc1eq, sd _ hk1], by omega, by omega, ?_⟩
    · rintro ⟨h0, h2'⟩
      have hr : t1.val < 8 := by
        rw [ht1]
        by_cases hT : 2 ≤ st.T
        · have := WalkGap.rustT1_eq hS hN hG hR hT
          have := L42.SP.dir_lt hS.1.2.1 (w.length - st.T + 1)
          have := U2rsLeaf.rv_lt6 _ this
          omega
        · have := WalkGap.rustT1_neg hS hN hG hR (by omega); omega
      apply ht1no
      refine ⟨by omega, ?_⟩
      rw [h2', WalkDfs.i32_xor_one_val t1 h0 hr, ht1]
    · rw [hc, Int.toNat_natCast]
      rcases hc1free with h | h
      · left; exact IScalar.eq_of_val_eq (by rw [hc, hhd2, h])
      · right; exact h
  have hspecE := gw_entries_spec s2 (fun s i hlo hhi => U2rs.lt_spec s i ⟨hlo, by omega⟩) (by rw [hR.hT]; omega)
    (by rw [hfr2.2]; exact hA.clean.len) htlnb
    (fun c' h0 h1 hc' k hk => by
      refine WalkTablesPrep.allowedR_nb_in_range (c := c'.val.toNat) ?_ k hk |>.imp (by omega) (by omega)
      by_contra hna
      have h3 : (s2.allowed.val[c'.val.toNat]!).val = 0 := by
        by_contra h4; exact hna ((hR.alw _ (by omega)).1 h4)
      exact (hR.cinfR c'.val.toNat (by omega)).2 (Or.inr h3) hc')
    (fun t1 ht1 => ⟨_, c, hisE1 t1 ht1⟩) hent
  obtain ⟨-, hFe, -, hne6, hne30, t0, t1, ht1v, ht0v, hE1, -, hE2, -⟩ := hspecE
  have Hen : U2rs.En.H s2 s3 :=
    (U2rs.En.gw3_Search_gw_entries_k (U2rs.En.cl_H s2) s2 (U2rs.En.H.refl s2) _ hent).2
  unfold U2rs.En.H at Hen
  simp only [Prod.mk.injEq] at Hen
  obtain ⟨en_cobl, en_k, en_r, en_tx, en_ty, en_tz, en_full, en_cell, en_ncl, en_keep, -⟩ := Hen
  -- every gap cell passes the entry test
  have hentc : ∀ t < gapLen w st, EntCond s3 (gapV w st t) (gapLen w st - t) := by
    intro t ht
    obtain ⟨-, hcase⟩ := WalkGap.gap_ent_dist_cases hS hN hG ht
    rcases hcase with h | ⟨hR2, ht2, hd⟩
    · left
      obtain ⟨idx, hidx, a, b, c'⟩ := hE1 _ c (hisE1 t1 ht1v)
      rw [hc, Int.toNat_natCast] at a b c'
      exact ⟨idx, by omega, by rw [h]; exact a, by rw [h]; exact b, by rw [h]; exact c'⟩
    · right
      have h2e := WalkGap.gap_entry2_ok hS hN hG hR hR2
      dsimp only at h2e
      obtain ⟨-, -, -, hcne, hcfree, hk2, hk2ne, ht0no, hc2eq, hc2ne, hc2free, -⟩ := h2e
      have hc2lt : gapV w st (gapLen w st - 2) < 131072 := WalkGap.gapV_lt hS hN hG (by omega)
      obtain ⟨c2, hc2⟩ := i32_of_nat _ (show gapV w st (gapLen w st - 2) < 2147483648 by omega)
      have hisE2 : IsEntry2 s2 t0 t1 (gapK w st (gapLen w st - 1)) (gapK w st (gapLen w st - 2)) c c2 := by
        refine ⟨hisE1 t1 ht1v, ?_, hk2, hk2ne, ?_, by rw [hc2, hc, hc2eq, sd _ hk2], by omega, by omega, ?_, ?_⟩
        · intro e
          have := congrArg IScalar.val e
          rw [hc, hhd2] at this
          exact hcne (by exact_mod_cast this)
        · rintro ⟨h0, h2'⟩
          have ht0r : t0.val = WalkGap.rustT0 s2 := ht0v
          have hr : t0.val < 8 := by
            rw [ht0r]
            by_cases hT : 1 ≤ st.T
            · have := WalkGap.rustT0_eq hS hN hG hR hT
              have := L42.SP.dir_lt hS.1.2.1 (w.length - st.T)
              omega
            · have := WalkGap.rustT0_neg hS hN hG hR (by omega); omega
          apply ht0no
          refine ⟨by omega, ?_⟩
          rw [h2', WalkDfs.i32_xor_one_val t0 h0 hr, ht0r]
        · intro e
          have := congrArg IScalar.val e
          rw [hc2, htl2] at this
          exact hc2ne (by exact_mod_cast this)
        · rcases hc2free with h | h
          · left; exact IScalar.eq_of_val_eq (by rw [hc2, hhd2, h])
          · right; rw [hc2, Int.toNat_natCast]; exact h
      obtain ⟨z, hz, -, a, b, c'⟩ := hE2 _ _ _ _ hisE2
      rw [hc2, Int.toNat_natCast] at a b c'
      exact ⟨by omega, by omega, z, hz, _, hc2lt, a, b, c', by omega⟩
  -- the kept masks
  have e_keep : s2.gw.keep = s2'.gw.keep := by rw [es2]
  have hmsk_lt : ∀ j < kk.val, ∀ idx, (s2'.gw.keep.val[j]!).bv.getLsbD idx = true → idx < m.val := by
    intro j hj idx h
    obtain ⟨a, ha, e⟩ := hkeep j hj
    rw [e] at h
    exact ((hmsk a (by omega)).1 idx h).1
  have hused : ∀ idx, used.bv.getLsbD idx = true ↔ ∃ j < kk.val, (s3.gw.keep.val[j]!).bv.getLsbD idx = true := by
    have h0 : u2rs.gw3.Search.gwalk3_body_loop0 s2.gw.keep kk 0#u64 0#usize = ok used := by
      rcases hu with h | h
      · exact h
      · rw [used_loop_eq] at h; exact h
    rw [en_keep]
    exact gwalk3_body_loop0_spec _ kk (by omega) h0
  have e_cell3 : s3.gw.cell_c = s1.gw.cell_c := by
    rw [en_cell, es2]; dsimp only; rw [hgw2]
  have e_cobl3 : s3.cobl = s.cobl := by rw [en_cobl, es2]; exact c2'
  have e_ncl3 : s3.gw.w_ncl.val = 0 := by rw [en_ncl, es2]; rfl
  have e_keep3 : s3.gw.keep = s2'.gw.keep := by rw [en_keep, e_keep]
  have T := gw_sites_full s3 s4 m kk used hm64 (by omega)
    (by rw [e_cobl3]; exact hA.clean.cobl_len) (by rw [e_cobl3]; exact hA.clean.cobl0) e_ncl3
    (by rw [e_cell3]; exact hcells.rng) (by rw [e_cell3]; exact fun i j hi hj h => hcells.nodup i hi j hj h)
    hused (by rw [e_keep3]; exact hmsk_lt) hsites
  have fr4 := T.frame
  have F : s4.hd = s3.hd ∧ s4.tl = s3.tl ∧ s4.cinf = s3.cinf ∧ s4.cnt = s3.cnt ∧ s4.aot_l = s3.aot_l ∧
      s4.c = s3.c ∧ s4.gw.w_k = s3.gw.w_k ∧ s4.gw.w_full = s3.gw.w_full ∧ s4.gw.w_r = s3.gw.w_r ∧
      s4.gw.w_tx = s3.gw.w_tx ∧ s4.gw.w_ty = s3.gw.w_ty ∧ s4.gw.w_tz = s3.gw.w_tz ∧
      s4.gw.w_ex = s3.gw.w_ex ∧ s4.gw.w_ey = s3.gw.w_ey ∧ s4.gw.w_ez = s3.gw.w_ez ∧
      s4.gw.w_ne2 = s3.gw.w_ne2 ∧ s4.gw.w_fx = s3.gw.w_fx ∧ s4.gw.w_fy = s3.gw.w_fy ∧
      s4.gw.w_fz = s3.gw.w_fz := by
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> rw [fr4]
  obtain ⟨F1, F2, F3, F4, F5, F6, F7, F8, F9, F10, F11, F12, F13, F14, F15, F16, F17, F18, F19⟩ := F
  have hentc4 : ∀ t < gapLen w st, EntCond s4 (gapV w st t) (gapLen w st - t) := by
    intro t ht
    have := hentc t ht
    unfold EntCond at this ⊢
    rw [F13, F14, F15, F16, F17, F18, F19]
    exact this
  refine
    { hd := by rw [F1, hFe.hd]; exact hhd2
      tl := by rw [F2, hFe.tl]; exact htl2
      hkk := hkk6, hm := le_trans T.hm hm64
      hk := by rw [F7, en_k, es2]
      hfull := by rw [F8, en_full, es2]; exact hfull2
      hr := by rw [F9, en_r, es2]; exact hr1R
      htx := by rw [F10, en_tx, es2]; exact hcoord.1
      hty := by rw [F11, en_ty, es2]; exact hcoord.2.1
      htz := by rw [F12, en_tz, es2]; exact hcoord.2.2
      cinf := by rw [F3, hFe.cinf]; exact hfr2.2
      cnt := by rw [F4, hFe.cnt]; exact g8
      aot := by
        rw [F5, hFe.aot_l]
        have a : Only.H s s2 := hfr2.1
        unfold Only.H at a
        simp only [Prod.mk.injEq] at a
        tauto
      c := by rw [F6, hFe.c]; exact g1
      cell_rng := T.cell_rng, nodup := T.distinct
      coords := fun j hj => by
        obtain ⟨_, _, _, _, a, b, c', -⟩ := T.site j hj
        exact ⟨a, b, c'⟩
      cobl_len := T.cobl_len, cobl_lt := T.cobl_bound
      cov_cell := fun j hj => by
        obtain ⟨_, _, _, _, _, _, _, -, a⟩ := T.site j hj
        exact a
      st_nn := fun j hj => (T.st j hj).1
      st_le := fun j hj t ht hcell => by
        have h := (T.st j hj).2 (gapLen w st - t) (by omega)
        rw [hcell] at h
        exact h (hentc t ht)
      ent := hentc4
      ob_lt := fun o ho j hj => by
        obtain ⟨_, _, wm, hwm, e, -⟩ := (T.ob o ho j).mp hj
        omega
      cov_gap := fun o ho => by
        obtain ⟨a, ha, hka⟩ := hkeep o ho
        have hPG : WalkGap.PendRel s li nn st.pend := ⟨hP.hli, hP.hnp, hP.hoi0, hP.hoi1, hP.ob_sub⟩
        obtain ⟨j, u, hj1, hjR, huc, hsite, -, -, hsum', -, -⟩ :=
          WalkGap.gap_pend_site hS hN hG hrel' hPG (k := a) (by omega)
        have hall := (hmsk a (by omega)).2 u
        rw [f9, f10, f11, f12, hhd, htl] at hall
        have hall' := hall huc (by rw [hsite]; simp only [Int.toNat_natCast]; omega)
        obtain ⟨idx, hidx, hcidx, hbit⟩ := hall'
        have hkeepbit : (s3.gw.keep.val[o]!).bv.getLsbD idx = true := by rw [e_keep3, hka]; exact hbit
        have husedbit : used.bv.getLsbD idx = true := (hused idx).mpr ⟨o, ho, hkeepbit⟩
        obtain ⟨wm, hwm, hcw⟩ := T.listed idx hidx husedbit
        have hcell : (s4.gw.w_cell.val[wm]!).val.toNat = gapV w st j := by
          rw [hcw, e_cell3, hcidx]; exact hsite
        refine ⟨j, wm, hj1, hjR, hwm, hcell, ?_, (T.ob o ho wm).mpr ⟨idx, hkeepbit, wm, hwm, rfl, hcw⟩⟩
        obtain ⟨idx', hidx', -, hc', -, -, -, hcov, -⟩ := T.site wm hwm
        have e : idx' = idx := by
          by_contra hne
          apply hcells.nodup idx' hidx' idx hidx hne
          rw [← e_cell3, ← hc', ← hcw]
        rw [hcov o ho, e]
        exact hkeepbit }

end U2rs.WalkFinish
