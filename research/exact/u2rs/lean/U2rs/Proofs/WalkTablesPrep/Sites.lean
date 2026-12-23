import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common
import U2rs.Proofs.WalkTablesPrep.Entries

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 5. Goal 4: `used` mask loop, `CinfTracked` restoration, and `gw_sites` -/

/-- The `used` bitmask built by `gwalk3_body_loop0` is the bitwise OR of `keep[0..kk)`. -/
theorem gwalk3_body_loop0_spec (keep : Array Std.U64 224#usize) (kk : Std.Usize) (hkk : kk.val ≤ 224)
    {used : Std.U64}
    (hok : u2rs.gw3.Search.gwalk3_body_loop0 keep kk 0#u64 0#usize = ok used) :
    ∀ i, used.bv.getLsbD i = true ↔ ∃ j < kk.val, (keep.val[j]!).bv.getLsbD i = true := by
  unfold u2rs.gw3.Search.gwalk3_body_loop0 at hok
  refine loop_ok_decr_nat
    _
    (fun p => kk.val - p.2.val)
    (fun p => p.2.val ≤ kk.val ∧
      ∀ i, p.1.bv.getLsbD i = true ↔ ∃ j < p.2.val, (keep.val[j]!).bv.getLsbD i = true)
    (fun r => ∀ i, r.bv.getLsbD i = true ↔ ∃ j < kk.val, (keep.val[j]!).bv.getLsbD i = true)
    ?_ (0#u64, 0#usize) used ⟨by simp, fun i => by simp⟩ hok
  rintro ⟨u, j⟩ cf ⟨hjle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gwalk3_body_loop0.body at hbody
  by_cases hjlt : j < kk
  · simp only [hjlt, ite_true] at hbody
    have hjlt' : j.val < kk.val := by scalar_tac
    obtain ⟨m, hm, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hm_eq : m = keep.val[j.val]! := by
      have hs : Array.index_usize keep j ⦃ r => r = keep.val[j.val]'(by simp; omega) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hm, ← gb _ _ (by simp; omega)]
    have hj1v : j1.val = j.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄) hj1 :)
    try dsimp only
    refine ⟨⟨by omega, fun i => ?_⟩, by omega⟩
    rw [or_bit, Bool.or_eq_true, hinv i, hm_eq]
    constructor
    · rintro (⟨t, ht, htb⟩ | hjb)
      · exact ⟨t, by omega, htb⟩
      · exact ⟨j.val, by omega, hjb⟩
    · rintro ⟨t, ht, htb⟩
      by_cases htj : t = j.val
      · subst htj; exact Or.inr htb
      · exact Or.inl ⟨t, by omega, htb⟩
  · simp only [hjlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hjeq : j.val = kk.val := by scalar_tac
    rw [← hjeq]; exact hinv

/-- `CinfTracked cinf0 s`: relative to a clean baseline `cinf0`, every cell `p` where `s.cinf[p]`
differs from `cinf0[p]` has the same bit 7 as `cinf0[p]` AND is recorded in `s.gw.w_cl[0..w_ncl)`. -/
def CinfTracked (cinf0 : alloc.vec.Vec Std.U8) (s : Srch) : Prop :=
  s.cinf.val.length = cinf0.val.length ∧
  s.gw.w_ncl.val ≤ 64 ∧
  (∀ p < cinf0.val.length, ((s.cinf.val[p]!).val &&& 128) = ((cinf0.val[p]!).val &&& 128)) ∧
  (∀ p < cinf0.val.length, s.cinf.val[p]! ≠ cinf0.val[p]! →
    ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int))

/-- Clearing the low 7 bits (`cinf[c] &= 0x80`) of every cell in `w_cl[0..w_ncl)` restores `cinf`
identically to the clean baseline `cinf0` (and thus restores `CinfClean`). -/
theorem cinf_clear_restores_clean {cinf0 cinf1 : alloc.vec.Vec Std.U8} {s : Srch}
    (hclean0 : ∀ p < cinf0.val.length, ((cinf0.val[p]!).val &&& 127) = 0)
    (htrack : CinfTracked cinf0 s)
    (hlen : cinf1.val.length = s.cinf.val.length)
    (hcleared : ∀ t < s.gw.w_ncl.val,
      let p := (s.gw.w_cl.val[t]!).val.toNat
      p < cinf0.val.length → cinf1.val[p]! = s.cinf.val[p]! &&& 128#u8)
    (hother : ∀ p < cinf0.val.length,
      (∀ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val ≠ (p : Int)) →
      cinf1.val[p]! = s.cinf.val[p]!) :
    cinf1 = cinf0 := by
  obtain ⟨hslen, _, hbit7, hrec⟩ := htrack
  apply alloc.vec.Vec.ext
  apply list_ext_bang (by omega)
  intro p hp
  have hp0 : p < cinf0.val.length := by omega
  by_cases hhit : ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int)
  · obtain ⟨t, ht, htp⟩ := hhit
    have hcl := hcleared t ht (by omega)
    rw [show (s.gw.w_cl.val[t]!).val.toNat = p by omega] at hcl
    rw [hcl]
    exact u8_clear_low7_eq (hclean0 p hp0) (hbit7 p hp0)
  · have hall : ∀ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val ≠ (p : Int) := fun t ht heq =>
      hhit ⟨t, ht, heq⟩
    rw [hother p hp0 hall]
    by_contra hne
    exact hhit (hrec p hp0 hne)

/-- Postcondition interface for `gw_sites_loop0` (whose body lies in `Funs.lean` lines < 5655):
records every active site `i < m` (`used[i] = 1`) into `w_cell`, `w_x/y/z`, `w_st`, `w_cov`,
`map`, updates `cinf[s] |= c`, and appends every modified cell `s` to `w_cl[w_ncl]`. -/
def GwSitesLoop0Spec (s : Srch) (m kk : Std.Usize) (used : Std.U64) : Prop :=
  ∀ {v i a a1 a2 a3 a4 a5 a6 i1 map1},
    u2rs.gw3.Search.gw_sites_loop0 s.c s.allowed s.occ s.cinf
      s.cobl
      s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs
      s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup
      s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx
      s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi
      s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos
      s.code s.split_depth s.replay_len s.replay s.collect_on
      s.collected s.gw.gh_ep s.gw.ghh s.gw.gct 0#usize s.gw.w_k
      s.gw.w_r s.gw.w_tx s.gw.w_ty s.gw.w_tz s.gw.w_full
      s.gw.w_x s.gw.w_y s.gw.w_z s.gw.w_cell s.gw.w_st
      s.gw.w_cov s.gw.w_ob s.gw.w_states s.gw.w_hins s.gw.w_cins
      s.gw.w_hdp s.gw.w_nv s.gw.w_d s.gw.w_bv s.gw.w_br
      s.gw.w_brok s.gw.w_f s.gw.w_ne s.gw.w_ex s.gw.w_ey
      s.gw.w_ez s.gw.w_ne2 s.gw.w_fx s.gw.w_fy s.gw.w_fz
      s.gw.w_f2 s.gw.wc_l s.gw.wc_h s.gw.wc_bmn s.gw.wc_bmx
      s.gw.wg_ep s.gw.wg_epc s.gw.wi_c s.gw.wi_l s.gw.wi_dead
      s.gw.wi_ok s.gw.cand_row s.gw.cand_off s.gw.cand_len
      s.gw.cand_t s.gw.wpc s.gw.w_fl s.gw.w_dead1 s.gw.w_cl
      s.gw.cell_c s.gw.w_ncl s.gw.w3_t0 s.gw.w3_t1 s.gw.msk
      s.gw.keep s.gw.ksz s.gw.kc s.gw.kns s.gw.kdm s.scr m kk used (Array.repeat 64#usize 0#usize) 0#usize =
      ok (v, i, a, a1, a2, a3, a4, a5, a6, i1, map1) →
    i.val ≤ m.val ∧ i1.val = s.gw.w_ncl.val + i.val ∧ i1.val ≤ 64 ∧
    v.val.length = s.cinf.val.length ∧
    (∀ p < s.cinf.val.length, ((v.val[p]!).val &&& 128) = ((s.cinf.val[p]!).val &&& 128)) ∧
    (∀ t < s.gw.w_ncl.val, a6.val[t]! = s.gw.w_cl.val[t]!) ∧
    (∀ p < s.cinf.val.length, v.val[p]! ≠ s.cinf.val[p]! →
      ∃ t, s.gw.w_ncl.val ≤ t ∧ t < i1.val ∧ (a6.val[t]!).val = (p : Int)) ∧
    (∀ idx < m.val, used.bv.getLsbD idx = true →
      (map1.val[idx]!).val < i.val ∧
      a3.val[(map1.val[idx]!).val]! = s.gw.cell_c.val[idx]! ∧
      (∀ j < kk.val, (a5.val[(map1.val[idx]!).val]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx)) ∧
    (∀ wm < i.val, ∃ idx < m.val, used.bv.getLsbD idx = true ∧ (map1.val[idx]!).val = wm ∧
      a3.val[wm]! = s.gw.cell_c.val[idx]! ∧
      ((a.val[wm / 16]!).val[wm % 16]!).val = L42.cx (a3.val[wm]!).val.toNat ∧
      ((a1.val[wm / 16]!).val[wm % 16]!).val = L42.cy (a3.val[wm]!).val.toNat ∧
      ((a2.val[wm / 16]!).val[wm % 16]!).val = L42.cz (a3.val[wm]!).val.toNat ∧
      (∀ j < kk.val, (a5.val[wm]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx) ∧
      ((v.val[(a3.val[wm]!).val.toNat]!).val &&& 127) = (a5.val[wm]!).val)

/-- Postcondition interface for `gw_sites_loop1` (remapping `keep[j]` through `map1` into `w_ob[j]`). -/
def GwSitesLoop1Spec (w_ob : Array Std.U64 6#usize) (keep : Array Std.U64 224#usize)
    (kk : Std.Usize) (map1 : Array Std.Usize 64#usize) (m wm : Std.Usize) (used : Std.U64) : Prop :=
  ∀ {a7},
    u2rs.gw3.Search.gw_sites_loop1 w_ob keep kk map1 0#usize = ok a7 →
    ∀ j < kk.val, ∀ idx < m.val, (keep.val[j]!).bv.getLsbD idx = true →
      used.bv.getLsbD idx = true → (a7.val[j]!).bv.getLsbD (map1.val[idx]!).val = true

/-- Goal 4 (`gw_sites_spec`): `gw_sites` changes ONLY `cinf` (low 7 bits, tracked in `w_cl`) and
the site-table fields of `gw`, preserves `CinfTracked`, and builds `w_cell`, `w_x/y/z`, `w_cov`,
and `w_ob` consistently with `cell_c` and `keep`. -/
theorem gw_sites_spec (s : Srch) (cinf0 : alloc.vec.Vec Std.U8) (m kk : Std.Usize) (used : Std.U64)
    (htrack0 : CinfTracked cinf0 s)
    (hloop0 : GwSitesLoop0Spec s m kk used)
    (hloop1 : ∀ map1 wm, GwSitesLoop1Spec s.gw.w_ob s.gw.keep kk map1 m wm used)
    {s' : Srch}
    (hok : u2rs.gw3.Search.gw_sites s m kk used = ok s') :
    s'.c = s.c ∧ s'.allowed = s.allowed ∧ s'.occ = s.occ ∧ s'.pb = s.pb ∧ s'.lb = s.lb ∧
    s'.nh = s.nh ∧ s'.nt = s.nt ∧ s'.cnt = s.cnt ∧ s'.fa = s.fa ∧ s'.la = s.la ∧
    s'.obs = s.obs ∧ s'.nobs = s.nobs ∧ s'.pend = s.pend ∧ s'.npend = s.npend ∧
    s'.hd = s.hd ∧ s'.tl = s.tl ∧ s'.cdef = s.cdef ∧ s'.zr4 = s.zr4 ∧ s'.rayidx = s.rayidx ∧
    s'.nlo = s.nlo ∧ s'.nhi = s.nhi ∧ s'.aot_l = s.aot_l ∧
    s'.gw.w_ne = s.gw.w_ne ∧ s'.gw.w_ex = s.gw.w_ex ∧ s'.gw.w_ey = s.gw.w_ey ∧
    s'.gw.w_ez = s.gw.w_ez ∧ s'.gw.w_ne2 = s.gw.w_ne2 ∧ s'.gw.w_fx = s.gw.w_fx ∧
    s'.gw.w_fy = s.gw.w_fy ∧ s'.gw.w_fz = s.gw.w_fz ∧ s'.gw.w_f2 = s.gw.w_f2 ∧
    CinfTracked cinf0 s' ∧
    s'.gw.w_m.val ≤ m.val ∧
    (∀ wm < s'.gw.w_m.val, ∃ idx < m.val, used.bv.getLsbD idx = true ∧
      s'.gw.w_cell.val[wm]! = s.gw.cell_c.val[idx]! ∧
      ((s'.gw.w_x.val[wm / 16]!).val[wm % 16]!).val = L42.cx (s'.gw.w_cell.val[wm]!).val.toNat ∧
      ((s'.gw.w_y.val[wm / 16]!).val[wm % 16]!).val = L42.cy (s'.gw.w_cell.val[wm]!).val.toNat ∧
      ((s'.gw.w_z.val[wm / 16]!).val[wm % 16]!).val = L42.cz (s'.gw.w_cell.val[wm]!).val.toNat ∧
      (∀ j < kk.val, (s'.gw.w_cov.val[wm]!).bv.getLsbD j = (s.gw.keep.val[j]!).bv.getLsbD idx) ∧
      ((s'.cinf.val[(s'.gw.w_cell.val[wm]!).val.toNat]!).val &&& 127) = (s'.gw.w_cov.val[wm]!).val) ∧
    (∀ j < kk.val, ∀ idx < m.val, (s.gw.keep.val[j]!).bv.getLsbD idx = true →
      used.bv.getLsbD idx = true →
      ∃ wm < s'.gw.w_m.val, s'.gw.w_cell.val[wm]! = s.gw.cell_c.val[idx]! ∧
        (s'.gw.w_ob.val[j]!).bv.getLsbD wm = true) := by
  unfold u2rs.gw3.Search.gw_sites at hok
  obtain ⟨⟨v, i, a, a1, a2, a3, a4, a5, a6, i1, map1⟩, hl0, hok⟩ := bind_eq_ok hok
  obtain ⟨a7, hl1, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok
  subst hok
  obtain ⟨hi_le, hi1_eq, hi1_64, hv_len, hv_b7, ha6_old, hv_rec, hmap_fwd, hmap_bwd⟩ := hloop0 hl0
  have h1 := hloop1 map1 i hl1
  obtain ⟨hc0_len, _, hc0_b7, hc0_rec⟩ := htrack0
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_, hi_le, ?_, ?_⟩
  · refine ⟨hv_len.trans hc0_len, hi1_64, fun p hp => (hv_b7 p (by omega)).trans (hc0_b7 p hp), ?_⟩
    intro p hp hne
    by_cases hchg : v.val[p]! = s.cinf.val[p]!
    · rw [hchg] at hne
      obtain ⟨t, ht, htp⟩ := hc0_rec p hp hne
      exact ⟨t, by dsimp only; omega, by dsimp only; rw [ha6_old t ht]; exact htp⟩
    · obtain ⟨t, _, ht2, htp⟩ := hv_rec p (by omega) hchg
      exact ⟨t, ht2, htp⟩
  · intro wm hwm
    obtain ⟨idx, hidx, hused, _, hcell, hx, hy, hz, hcov, hci⟩ := hmap_bwd wm hwm
    exact ⟨idx, hidx, hused, hcell, hx, hy, hz, hcov, hci⟩
  · intro j hj idx hidx hkeep hused
    obtain ⟨hm_lt, hcell, _⟩ := hmap_fwd idx hidx hused
    exact ⟨(map1.val[idx]!).val, hm_lt, hcell, h1 j hj idx hidx hkeep hused⟩

end U2rs.WalkTablesPrep
