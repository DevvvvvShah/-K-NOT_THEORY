import U2rs.Proofs.Update2Split
import U2rs.Proofs.Push
import U2rs.Proofs.Psi
import U2rs.Proofs.Update2.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Update2` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs

/-! ## 5. External surface hypotheses (`ObsFine`, Surface B `aot_ok`, Surface D `gwalk3`) -/

/-- Hypothesis capturing `obs_fine_from_spec` at `(t, nn, r1)`. -/
def FineHyp (s : Srch) (t : Std.Usize) (r1 : Std.I32) (P2 : List (List Nat)) : Prop :=
  ∀ s' (nn : Std.Usize),
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    u2rs.search.Search.obs_fine_from s' t 0#usize nn r1 ⦃ b => b = true ⦄

/-- Hypothesis capturing Surface B (`aot_ok_spec`): when `aot` is enabled, `aot_ok` returns `true`,
updates only `aot_l`, and establishes `AotP` (e.g. `AotLow`) for Surface D. -/
def AotHyp (s : Srch) (t : Std.Usize) (P2 : List (List Nat)) (AotP : Srch → Prop) : Prop :=
  ∀ s' (nn : Std.Usize),
    s'.c.aot = true →
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    u2rs.search.Search.aot_ok s' t nn ⦃ p =>
      p.1 = true ∧ (∃ l1, p.2 = { s' with aot_l := l1 }) ∧ AotP p.2 ⦄

/-- Hypothesis capturing Surface D (`gwalk3_not_dead`): when walk search runs, `gwalk3` returns
`false` (not dead) and satisfies `WalkFrame`. -/
def WalkHyp (s : Srch) (t : Std.Usize) (r1 : Std.I32) (P2 : List (List Nat))
    (AotP : Srch → Prop) : Prop :=
  ∀ s' (nn : Std.Usize),
    s'.c.walk = true → s'.c.walk_lo.val ≤ r1.val → r1.val ≤ s'.c.walk_hi.val →
    Inv s' → Update2Frame s s' t.val →
    PendRel s'.obs s'.pend t.val nn.val P2 →
    PendLtNobs s'.pend t.val nn.val s'.nobs.val →
    nn.val ≤ 224 →
    (s'.c.aot = true → AotP s') →
    u2rs.gw3.Search.gwalk3 s' r1 t nn ⦃ p => p.1 = false ∧ WalkFrame s' p.2 ⦄

/-! ## 6. Tail (`upd2Tail_spec`), middle (`upd2Mid`), and full `update2` specs -/

set_option maxHeartbeats 800000 in
/-- With `-lib` off the library stage returns the node unchanged. -/
theorem upd_lib_off (s : Srch) (side li : Std.I32) (t nn : Std.Usize) (h : s.c.lib = false) :
    u2rs.search.Search.upd_lib s side li t nn = ok ((true, nn), s) := by
  unfold u2rs.search.Search.upd_lib
  simp [h]

theorem upd2Tail_off (s4 : Srch) (side li : Std.I32) (t nn4 : Std.Usize) (r1 : Std.I32) (h : s4.c.lib = false) :
    upd2Tail s4 side li t nn4 r1 = upd2Tail0 s4 t nn4 r1 := by
  unfold upd2Tail
  rw [upd_lib_off s4 side li t nn4 h]
  simp only [bind_ok]
  rfl

/-- Specification of `upd2Tail` (everything after the tau stage: `npend[t] := nn4`,
`obs_fine_from`, optional `aot_ok`, `nwit[t] := 0`, `-notour`, optional `gwalk3`). -/
theorem upd2Tail_spec (s_orig self4 : Srch) (side li : Std.I32) (t nn4 : Std.Usize) (r1 : Std.I32)
    (hlib : self4.c.lib = false)
    (P2 : List (List Nat)) (AotP : Srch → Prop)
    (ht58 : t.val < 58) (hnn4 : nn4.val ≤ 224) (htour : self4.c.tour = false)
    (hI4 : Inv self4) (hFr4 : Update2Frame s_orig self4 t.val)
    (hPR4 : PendRel self4.obs self4.pend t.val nn4.val P2)
    (hLt4 : PendLtNobs self4.pend t.val nn4.val self4.nobs.val)
    (hAotP_nwit : ∀ s' a2, AotP s' → AotP { s' with nwit := a2 })
    (hFine : FineHyp s_orig t r1 P2)
    (hAot : AotHyp s_orig t P2 AotP)
    (hWalk : WalkHyp s_orig t r1 P2 AotP) :
    upd2Tail self4 side li t nn4 r1 ⦃ p =>
      p.1 = true ∧ Inv p.2 ∧ Update2Frame s_orig p.2 t.val ∧
      p.2.npend.val[t.val]! = nn4 ∧
      PendRel p.2.obs p.2.pend t.val nn4.val P2 ∧
      PendLtNobs p.2.pend t.val nn4.val p.2.nobs.val ⦄ := by
  unfold upd2Tail
  rw [upd_lib_off self4 side li t nn4 hlib]
  simp only [bind_ok]
  show upd2Tail0 self4 t nn4 r1 ⦃ _ ⦄
  unfold upd2Tail0
  step as ⟨a1, ha1⟩
  have ha1_t : a1.val[t.val]! = nn4 := by
    rw [ha1, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl]
  have ha1_ne : ∀ j, j ≠ t.val → a1.val[j]! = self4.npend.val[j]! := by
    intro j hj
    rw [ha1, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_neg hj]
  let s_np : Srch := { self4 with npend := a1 }
  have hI_np : Inv s_np :=
    { occ_len := hI4.occ_len, cinf_len := hI4.cinf_len, allowed_len := hI4.allowed_len
      n_rng := hI4.n_rng, nh_rng := hI4.nh_rng, nt_rng := hI4.nt_rng, nht_rng := hI4.nht_rng
      cnt_rng := hI4.cnt_rng, pos_ok := hI4.pos_ok, pos_dist := hI4.pos_dist
      nobs_rng := hI4.nobs_rng }
  have hFr_np4 : Update2Frame self4 s_np t.val :=
    { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
      nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
      cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
      obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
      pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := ha1_ne }
  have hFr_np : Update2Frame s_orig s_np t.val := hFr4.trans hFr_np4
  apply WP.spec_bind (hFine s_np nn4 hI_np hFr_np hPR4 hLt4 hnn4)
  intro b hb
  subst hb
  simp only [ite_true]
  have htour' : ¬ (self4.c.tour = true) := by rw [htour]; decide
  by_cases haot : self4.c.aot = true
  · simp only [haot, ite_true]
    apply WP.spec_bind (hAot s_np nn4 haot hI_np hFr_np hPR4 hLt4 hnn4)
    rintro ⟨b1, self5⟩ ⟨hb1, ⟨l1, hself5⟩, hAotP5⟩
    subst hb1
    subst hself5
    have hI5 : Inv { s_np with aot_l := l1 } :=
      { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
        n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
        cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
        nobs_rng := hI_np.nobs_rng }
    have hFr5 : Update2Frame s_orig { s_np with aot_l := l1 } t.val :=
      hFr_np.trans
        { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
          nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
          cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
          obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
          pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
    have hnwit_lt : t.val < ({ s_np with aot_l := l1 } : Srch).nwit.val.length := by
      show t.val < s_np.nwit.val.length
      simp; omega
    apply WP.spec_bind (Array.index_mut_usize_spec ({ s_np with aot_l := l1 } : Srch).nwit t hnwit_lt)
    rintro ⟨_, index_mut_back⟩ hidx
    split
    · rename_i hwalk
      exact absurd hwalk htour'
    · dsimp only
      split
      · rename_i hwalk
        split
        · split
          · have hlo : self4.c.walk_lo.val ≤ r1.val := by scalar_tac
            have hhi : r1.val ≤ self4.c.walk_hi.val := by scalar_tac
            let s_w : Srch := { s_np with aot_l := l1, nwit := index_mut_back 0#usize }
            have hI_w : Inv s_w :=
              { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                nobs_rng := hI5.nobs_rng }
            have hFr_w : Update2Frame s_orig s_w t.val :=
              hFr5.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
            apply WP.spec_bind (hWalk s_w nn4 hwalk hlo hhi hI_w hFr_w hPR4 hLt4 hnn4
              (fun _ => hAotP_nwit _ _ hAotP5))
            rintro ⟨b2, self6⟩ ⟨hb2, hWFr⟩
            subst hb2
            change ok (true, self6) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, hWFr.inv hI_w, hFr_w.trans (hWFr.to_update2Frame t.val), ?_, ?_, ?_⟩
            · rw [hWFr.npend]; exact ha1_t
            · rw [hWFr.obs, hWFr.pend]; exact hPR4
            · rw [hWFr.pend, hWFr.nobs]; exact hLt4
          · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
            · exact
                { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                  n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                  cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                  nobs_rng := hI5.nobs_rng }
            · exact hFr5.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
        · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
          refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
          · exact
              { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
                n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
                cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
                nobs_rng := hI5.nobs_rng }
          · exact hFr5.trans
              { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
      · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
        refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
        · exact
            { occ_len := hI5.occ_len, cinf_len := hI5.cinf_len, allowed_len := hI5.allowed_len
              n_rng := hI5.n_rng, nh_rng := hI5.nh_rng, nt_rng := hI5.nt_rng, nht_rng := hI5.nht_rng
              cnt_rng := hI5.cnt_rng, pos_ok := hI5.pos_ok, pos_dist := hI5.pos_dist
              nobs_rng := hI5.nobs_rng }
        · exact hFr5.trans
            { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
              nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
              cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
              obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
              pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
  · simp only [haot, ite_false]
    have hnwit_lt : t.val < s_np.nwit.val.length := by simp; omega
    apply WP.spec_bind (Array.index_mut_usize_spec s_np.nwit t hnwit_lt)
    rintro ⟨_, index_mut_back⟩ hidx
    split
    · rename_i hwalk
      exact absurd hwalk htour'
    · split
      · rename_i hwalk
        split
        · split
          · have hlo : self4.c.walk_lo.val ≤ r1.val := by scalar_tac
            have hhi : r1.val ≤ self4.c.walk_hi.val := by scalar_tac
            let s_w : Srch := { self4 with npend := a1, nwit := index_mut_back 0#usize }
            have hI_w : Inv s_w :=
              { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                nobs_rng := hI_np.nobs_rng }
            have hFr_w : Update2Frame s_orig s_w t.val :=
              hFr_np.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
            apply WP.spec_bind (hWalk s_w nn4 hwalk hlo hhi hI_w hFr_w hPR4 hLt4 hnn4
              (fun h => absurd h haot))
            rintro ⟨b1, self5⟩ ⟨hb1, hWFr⟩
            subst hb1
            change ok (true, self5) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, hWFr.inv hI_w, hFr_w.trans (hWFr.to_update2Frame t.val), ?_, ?_, ?_⟩
            · rw [hWFr.npend]; exact ha1_t
            · rw [hWFr.obs, hWFr.pend]; exact hPR4
            · rw [hWFr.pend, hWFr.nobs]; exact hLt4
          · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
            refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
            · exact
                { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                  n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                  cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                  nobs_rng := hI_np.nobs_rng }
            · exact hFr_np.trans
                { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                  nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                  cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                  obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                  pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
        · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
          refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
          · exact
              { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
                n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
                cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
                nobs_rng := hI_np.nobs_rng }
          · exact hFr_np.trans
              { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
                nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
                cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
                obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
                pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }
      · change ok (true, _) ⦃ _ ⦄; rw [WP.spec_ok]
        refine ⟨rfl, ?_, ?_, ha1_t, hPR4, hLt4⟩
        · exact
            { occ_len := hI_np.occ_len, cinf_len := hI_np.cinf_len, allowed_len := hI_np.allowed_len
              n_rng := hI_np.n_rng, nh_rng := hI_np.nh_rng, nt_rng := hI_np.nt_rng, nht_rng := hI_np.nht_rng
              cnt_rng := hI_np.cnt_rng, pos_ok := hI_np.pos_ok, pos_dist := hI_np.pos_dist
              nobs_rng := hI_np.nobs_rng }
        · exact hFr_np.trans
            { c := rfl, allowed := rfl, occ := rfl, cinf := rfl, cobl := rfl, pb := rfl, lb := rfl
              nh := rfl, nt := rfl, cnt := rfl, fa := rfl, la := rfl, hd := rfl, tl := rfl
              cdef := rfl, zr4 := rfl, rayidx := rfl, nlo := rfl, nhi := rfl
              obs_len := rfl, obs_old := fun _ _ _ _ => rfl, nobs_ge := le_refl _
              pend_len := rfl, pend_old := fun _ _ => rfl, npend_old := fun _ _ => rfl }

end U2rs
