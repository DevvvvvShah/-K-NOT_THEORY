import U2rs.Proofs.Curtain
/-! # (c6) The pending obligations of a node, and the first loop of `update2`

Rust keeps the obligations of the node at depth `t` as indices into the table `obs`: the entries
`pend[t][0 .. npend[t])`. L42 keeps them as a list of site lists (`St.pend`).

The relation `PendRel` asks only one direction: each Rust obligation of the node comes from an L42 obligation
whose sites are among the Rust sites. This is the direction the proof needs. If L42 finds every one of its
obligations fine, then every Rust obligation is fine too (it has at least the sites of its L42 obligation).
Rust may keep fewer obligations than L42 (for instance, L42 has the ray obligations of DMON8, which Rust run
with `-tau 0` does not have); that only makes Rust accept more.

The first loop of `update2` copies the parent's obligations to the new node, leaving out those that the new
vertex `nx` satisfies. `u2loop_spec`: an entry that Rust copies does not have `nx` as a site. So the L42
obligation behind it does not contain `nx` either, and L42 keeps it in `pend0`.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- a Rust obligation that the proof can use: `1 <= cnt <= 56`, its sites are cells of the Rust table, and the
masks hold all of them -/
structure ObWF (ob : u2rs.search.Ob) : Prop where
  cnt_pos : 1 ≤ ob.cnt.val
  cnt_le : ob.cnt.val ≤ 56
  site_ok : ∀ u < ob.cnt.val, 0 ≤ (ob.site.val[u]!).val ∧ allowedR (ob.site.val[u]!).val.toNat = true
  mask : MaskOk ob

/-- the sites `0 .. cnt - 1` of a Rust obligation, as natural numbers -/
def siteOf (ob : u2rs.search.Ob) (x : Nat) : Prop := ∃ u < ob.cnt.val, (ob.site.val[u]!).val = (x : Int)

/-- entry `k` of row `t` of the pending table, read as an index into `obs` -/
def pent (pend : alloc.vec.Vec (Std.Array Std.I32 224#usize)) (t k : Nat) : Int :=
  ((pend.val[t]!).val[k]!).val

/-- `PendRel obs pend t nn P`: the Rust entries `pend[t][0 .. nn)` point to well-formed obligations of `obs`,
and each of them has the sites of some obligation of the L42 list `P`. -/
def PendRel (obs : alloc.vec.Vec u2rs.search.Ob) (pend : alloc.vec.Vec (Std.Array Std.I32 224#usize))
    (t nn : Nat) (P : List (List Nat)) : Prop :=
  ∀ k < nn, 0 ≤ pent pend t k ∧ ∃ h : (pent pend t k).toNat < obs.val.length,
    ObWF (obs.val[(pent pend t k).toNat]'h) ∧ ∃ ob ∈ P, ∀ x ∈ ob, siteOf (obs.val[(pent pend t k).toNat]'h) x

/-- the first loop of `update2`, with the loop variables `v` (the pending table), `nn` and `a` named -/
def u2loop (s : Srch) (wi : Std.Array Bool 58#usize) (nx : Std.I32) (t no : Std.Usize) (nxb nyb nzb : Std.U64)
    (v : alloc.vec.Vec (Std.Array Std.I32 224#usize)) (nn a : Std.Usize) :=
  u2rs.search.Search.update2_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs v s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw.gh_ep s.gw.ghh s.gw.gct s.gw.w_m s.gw.w_k s.gw.w_r s.gw.w_tx s.gw.w_ty s.gw.w_tz s.gw.w_full s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st s.gw.w_cov s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv s.gw.w_br s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey s.gw.w_ez s.gw.w_ne2 s.gw.w_fx s.gw.w_fy s.gw.w_fz s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead wi s.gw.cand_row s.gw.cand_off s.gw.cand_len s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr nx t no nn nxb nyb nzb a

/-- `ob_has_site` on any state whose obligation table is `obs` -/
theorem ob_has_site_obs (s' : Srch) (obs : alloc.vec.Vec u2rs.search.Ob) (hobs : s'.obs = obs)
    (o : Std.Usize) (nx : Std.I32) (nxb nyb nzb : Std.U64)
    (ho : o.val < obs.val.length) (hw : ObWF (obs.val[o.val]'ho)) (hnx : 0 ≤ nx.val)
    (hbx : nxb.bv.getLsbD (cbit (L42.cx nx.val.toNat)) = true)
    (hby : nyb.bv.getLsbD (cbit (L42.cy nx.val.toNat)) = true)
    (hbz : nzb.bv.getLsbD (cbit (L42.cz nx.val.toNat)) = true) :
    u2rs.search.Search.ob_has_site s' o nx nxb nyb nzb ⦃ r =>
      r = false → ∀ u < (obs.val[o.val]'ho).cnt.val, ((obs.val[o.val]'ho).site.val[u]!) ≠ nx ⦄ := by
  subst hobs
  exact ob_has_site_spec s' o nx nxb nyb nzb ho hw.cnt_le hw.mask hnx hbx hby hbz

set_option maxHeartbeats 1000000 in
/-- The first loop of `update2`. Row `t` gets those parent entries (row `t - 1`) whose obligation does not have
`nx` as a site; the other rows are unchanged. -/
theorem u2loop_spec (s : Srch) (wi : Std.Array Bool 58#usize) (nx : Std.I32) (t no : Std.Usize) (nxb nyb nzb : Std.U64)
    (ht1 : 1 ≤ t.val) (ht : t.val < s.pend.val.length) (hno : no.val ≤ 224) (hnx : 0 ≤ nx.val)
    (hbx : nxb.bv.getLsbD (cbit (L42.cx nx.val.toNat)) = true)
    (hby : nyb.bv.getLsbD (cbit (L42.cy nx.val.toNat)) = true)
    (hbz : nzb.bv.getLsbD (cbit (L42.cz nx.val.toNat)) = true)
    (hpar : ∀ a < no.val, 0 ≤ pent s.pend (t.val - 1) a ∧ ∃ h : (pent s.pend (t.val - 1) a).toNat < s.obs.val.length,
      ObWF (s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h)) :
    u2loop s wi nx t no nxb nyb nzb s.pend 0#usize 0#usize ⦃ p =>
      p.1.val.length = s.pend.val.length ∧ (∀ j, j ≠ t.val → p.1.val[j]! = s.pend.val[j]!) ∧ p.2.val ≤ no.val ∧
      ∀ k < p.2.val, ∃ a < no.val, pent p.1 t.val k = pent s.pend (t.val - 1) a ∧
        ∀ h : (pent s.pend (t.val - 1) a).toNat < s.obs.val.length,
          ∀ u < (s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).cnt.val,
            ((s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).site.val[u]!) ≠ nx ⦄ := by
  unfold u2loop u2rs.search.Search.update2_loop
  apply loop.spec_decr_nat (fun p => no.val - p.2.2.val)
    (fun p => p.1.val.length = s.pend.val.length ∧ (∀ j, j ≠ t.val → p.1.val[j]! = s.pend.val[j]!) ∧
      p.2.1.val ≤ p.2.2.val ∧ p.2.2.val ≤ no.val ∧
      ∀ k < p.2.1.val, ∃ a < p.2.2.val, pent p.1 t.val k = pent s.pend (t.val - 1) a ∧
        ∀ h : (pent s.pend (t.val - 1) a).toNat < s.obs.val.length,
          ∀ u < (s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).cnt.val,
            ((s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).site.val[u]!) ≠ nx)
  · rintro ⟨v, nn, a⟩ ⟨hl, hfr, hna, hano, hK⟩
    simp only at hl hfr hna hano hK ⊢
    unfold u2rs.search.Search.update2_loop.body
    by_cases hlt : a < no
    · simp only [hlt, ite_true]
      have hav : a.val < no.val := by scalar_tac
      step as ⟨i35, hi35⟩
      have ht1' : i35.val = t.val - 1 := by scalar_tac
      have hrow : v.val[i35.val]! = s.pend.val[t.val - 1]! := by rw [ht1']; exact hfr _ (by omega)
      step as ⟨a50, ha50⟩
      have ha50' : a50 = s.pend.val[t.val - 1]! := by
        rw [ha50, ← hrow, gb _ _ (by rw [hl]; omega)]
      step as ⟨oi, hoi⟩
      have hoi' : oi.val = pent s.pend (t.val - 1) a.val := by
        unfold pent; rw [hoi, ← ha50', gb _ _ (by simp; omega)]
      obtain ⟨hpos, hlt2, hwf⟩ := hpar a.val hav
      have hpos' : 0 ≤ oi.val := by rw [hoi']; exact hpos
      let* ⟨i36, hi36⟩ ← hcast_usize oi hpos'
      have e36 : i36.val = (pent s.pend (t.val - 1) a.val).toNat := by rw [← hoi']; omega
      have hi36l : i36.val < s.obs.val.length := by rw [e36]; exact hlt2
      have hwf' : ObWF (s.obs.val[i36.val]'hi36l) := by simp only [e36]; exact hwf
      refine WP.spec_bind (ob_has_site_obs _ s.obs ?_ i36 nx nxb nyb nzb hi36l hwf' hnx hbx hby hbz) ?_
      · rfl
      intro sat hsat
      by_cases hs : sat = true
      · simp only [hs, ite_true]
        step as ⟨a51, ha51⟩
        refine ⟨hl, hfr, by scalar_tac, by scalar_tac, fun k hk => ?_, by scalar_tac⟩
        obtain ⟨a', ha', he, hn⟩ := hK k hk
        exact ⟨a', by scalar_tac, he, hn⟩
      · have hsf : sat = false := by simpa using hs
        simp only [hsf, Bool.false_eq_true, ite_false]
        have hnn : nn.val < 224 := by scalar_tac
        let* ⟨a51, back, ha51, hback⟩ ← alloc.vec.Vec.index_mut_usize_spec v t (by simp only [alloc.vec.Vec.length]; omega)
        step as ⟨a52, ha52⟩
        step as ⟨nn1, hnn1⟩
        step as ⟨a53, ha53⟩
        have hvt : t.val < v.val.length := by rw [hl]; exact ht
        have ha51' : a51 = v.val[t.val]! := by rw [ha51, gb _ _ hvt]
        have hV : (back a52).val = v.val.set t.val a52 := by rw [hback, alloc.vec.Vec.set_val_eq]
        have hVt : (back a52).val[t.val]! = a52 := by rw [hV]; exact gs_self _ _ _ hvt
        have hVo : ∀ j, j ≠ t.val → (back a52).val[j]! = v.val[j]! := by
          intro j hj; rw [hV]; exact gs_ne _ _ _ _ hj
        have hold : ∀ k, k ≠ nn.val → pent (back a52) t.val k = pent v t.val k := by
          intro k hk
          unfold pent; rw [hVt, ha52, Std.Array.set_val_eq, gs_ne _ _ _ _ hk, ha51']
        have hnew : pent (back a52) t.val nn.val = oi.val := by
          unfold pent; rw [hVt, ha52, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega)]
        refine ⟨by rw [hV]; simp [hl], fun j hj => by rw [hVo j hj]; exact hfr j hj, by scalar_tac, by scalar_tac,
          fun k hk => ?_, by scalar_tac⟩
        by_cases hkn : k = nn.val
        · subst hkn
          refine ⟨a.val, by scalar_tac, by rw [hnew, hoi'], fun h u hu => ?_⟩
          have e : (pent s.pend (t.val - 1) a.val).toNat = i36.val := e36.symm
          have := hsat hsf
          simp only [e] at hu ⊢
          exact this u hu
        · obtain ⟨a', ha', he, hn⟩ := hK k (by scalar_tac)
          exact ⟨a', by scalar_tac, by rw [hold k hkn]; exact he, hn⟩
    · simp only [hlt, ite_false]
      simp only [WP.spec_ok]
      have : a.val = no.val := by scalar_tac
      refine ⟨hl, hfr, by omega, fun k hk => ?_⟩
      obtain ⟨a', ha', he, hn⟩ := hK k hk
      exact ⟨a', by omega, he, hn⟩
  · simp only
    simp

end U2rs
