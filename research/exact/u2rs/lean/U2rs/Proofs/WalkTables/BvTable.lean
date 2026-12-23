import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkHK
import U2rs.Proofs.WalkLeg
import U2rs.Proofs.WalkTables.Common
import U2rs.Proofs.WalkTables.EntDist

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTables

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 3. Goal 1a: `BvTableOk`, `w_prep_bv_spec`, `w_brow_spec`, and `bv_hk_bound` -/

/-- Complete invariant of the Held-Karp tables `w_nv`, `w_x/y/z`, `w_f`, `w_d`, `w_bv`, `w_br`,
`w_brok` established by `w_prep_bv` and preserved lazily by `w_brow`. -/
structure BvTableOk (s : Srch) : Prop where
  hm : s.gw.w_m.val ≤ 64
  hk : s.gw.w_k.val ≤ 10
  hfull : s.gw.w_full.val < 1024
  hnv_le : s.gw.w_nv.val ≤ 4
  hnv_cov : s.gw.w_m.val ≤ s.gw.w_nv.val * 16
  hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072
  hcoords : ∀ j < s.gw.w_m.val,
    ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat
  hwf_bit : ∀ d < 6, ∀ c < 4, ∀ l < 16,
    (((s.gw.w_f.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((s.gw.w_f.val[d]!).val[c]!).val[l]! = 1#i16)
  hwf_free : ∀ j < s.gw.w_m.val, ∀ d < 6,
    let nb := L42.mv (s.gw.w_cell.val[j]!).val.toNat d
    ((s.cinf.val[nb]!).val &&& 128) = 0 → nb ≠ s.tl.val.toNat →
      (((s.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]!) = 1#i16
  hbv_len : s.gw.w_full.val < s.gw.w_bv.val.length
  hbr_len : s.gw.w_full.val < s.gw.w_br.val.length
  hd_le : ∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val,
    j < s.gw.w_d.val.length ∧
    (((s.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val ≤
      (L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
                (s.gw.w_cell.val[l]!).val.toNat (wfMask s.gw.w_f (l / 16) (l % 16)) : Int)
  hb0_le : ∀ l < s.gw.w_m.val,
    (((s.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ≤ (s.gw.w_st.val[l]!).val
  hbv_nonneg : ∀ mask ≤ s.gw.w_full.val, ∀ l < s.gw.w_m.val,
    0 ≤ (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val
  hbv_rec : ∀ mask ≤ s.gw.w_full.val, mask ≠ 0 → ∀ l < s.gw.w_m.val, ∀ j < s.gw.w_m.val,
    let cj := (s.gw.w_cov.val[j]!).val
    mask &&& cj ≠ 0 →
      (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤
        (((s.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val +
        (((s.gw.w_bv.val[U2rs.WalkHK.rest mask cj]!).val[j / 16]!).val[j % 16]!).val
  hbrok : ∀ rem ≤ s.gw.w_full.val, s.gw.w_brok.val[rem]! = true →
    ∀ j < s.gw.w_m.val,
      let cj := (s.gw.w_cov.val[j]!).val
      rem &&& cj ≠ 0 →
        ((s.gw.w_br.val[rem]!).val[j / 16]!).val[j % 16]! =
          ((s.gw.w_bv.val[U2rs.WalkHK.rest rem cj]!).val[j / 16]!).val[j % 16]!

/-- Pre-L1295 helper specification bundle for `w_prep_bv` (`prep_pad`, `prep_flags`, `prep_d`,
`prep_b0`, `w_prep_bv_loop0`, `w_prep_bv_loop1`). -/
structure WPrepBvHelpers (s : Srch) (nv mp full : Std.Usize) : Prop where
  pad : ∀ {s1}, u2rs.gw3.Search.prep_pad { s with gw := { s.gw with w_nv := nv } } s.gw.w_m mp = ok s1 →
    s1 = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y, w_z := s1.gw.w_z } } ∧
    (∀ j < s.gw.w_m.val,
      (s1.gw.w_x.val[j / 16]!).val[j % 16]! = (s.gw.w_x.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_y.val[j / 16]!).val[j % 16]! = (s.gw.w_y.val[j / 16]!).val[j % 16]! ∧
      (s1.gw.w_z.val[j / 16]!).val[j % 16]! = (s.gw.w_z.val[j / 16]!).val[j % 16]!)
  flags : ∀ {s1 s2}, s1.cinf.val.length = 131072 →
    (∀ j < s.gw.w_m.val, 0 ≤ (s1.gw.w_cell.val[j]!).val) →
    u2rs.gw3.Search.prep_flags s1 s.gw.w_m = ok s2 →
    s2 = { s1 with gw := { s1.gw with w_f := s2.gw.w_f } } ∧
    (∀ d < 6, ∀ c < 4, ∀ l < 16,
      (((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 0#i16 ∨ ((s2.gw.w_f.val[d]!).val[c]!).val[l]! = 1#i16)) ∧
    (∀ j < s.gw.w_m.val, ∀ d < 6,
      let nb := L42.mv (s1.gw.w_cell.val[j]!).val.toNat d
      ((s1.cinf.val[nb]!).val &&& 128) = 0 → nb ≠ s1.tl.val.toNat →
        (((s2.gw.w_f.val[d]!).val[j / 16]!).val[j % 16]!) = 1#i16)
  prepD : ∀ {s2 s3}, u2rs.gw3.Search.prep_d s2 s.gw.w_m nv = ok s3 →
    s3 = { s2 with gw := { s2.gw with w_d := s3.gw.w_d } } ∧
    (∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val,
      j < s3.gw.w_d.val.length ∧
      (((s3.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val ≤
        (L42.legD (s2.gw.w_cell.val[j]!).val.toNat (wfMask s2.gw.w_f (j / 16) (j % 16))
                  (s2.gw.w_cell.val[l]!).val.toNat (wfMask s2.gw.w_f (l / 16) (l % 16)) : Int))
  prepB0 : ∀ {s3 s4}, (∀ l < s.gw.w_m.val, 0 ≤ (s3.gw.w_st.val[l]!).val) →
    u2rs.gw3.Search.prep_b0 s3 s.gw.w_m = ok s4 →
    s4 = { s3 with gw := { s3.gw with w_bv := s4.gw.w_bv } } ∧
    s4.gw.w_bv.val.length = s3.gw.w_bv.val.length ∧
    (∀ l < s.gw.w_m.val,
      0 ≤ (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ∧
      (((s4.gw.w_bv.val[0]!).val[l / 16]!).val[l % 16]!).val ≤ (s3.gw.w_st.val[l]!).val)
  loop0 : ∀ {s4 s5}, u2rs.gw3.Search.w_prep_bv_loop0 s4 s.gw.w_m full nv 1#usize = ok s5 →
    s5 = { s4 with gw := { s4.gw with w_bv := s5.gw.w_bv } } ∧
    s5.gw.w_bv.val.length = s4.gw.w_bv.val.length ∧
    (∀ l < s.gw.w_m.val, s5.gw.w_bv.val[0]! = s4.gw.w_bv.val[0]!) ∧
    (∀ mask ≤ full.val, ∀ l < s.gw.w_m.val,
      0 ≤ (((s5.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val) ∧
    (∀ mask ≤ full.val, mask ≠ 0 → ∀ l < s.gw.w_m.val, ∀ j < s.gw.w_m.val,
      let cj := (s4.gw.w_cov.val[j]!).val
      mask &&& cj ≠ 0 →
        (((s5.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤
          (((s4.gw.w_d.val[j]!).val[l / 16]!).val[l % 16]!).val +
          (((s5.gw.w_bv.val[U2rs.WalkHK.rest mask cj]!).val[j / 16]!).val[j % 16]!).val)
  loop1 : ∀ {s5 s6}, u2rs.gw3.Search.w_prep_bv_loop1 s5 full 1#usize = ok s6 →
    s6 = { s5 with gw := { s5.gw with w_brok := s6.gw.w_brok } } ∧
    (∀ rem, 1 ≤ rem → rem ≤ full.val → s6.gw.w_brok.val[rem]! = false)

/-- Goal 1a (`w_prep_bv_spec`): `w_prep_bv` sets `w_nv`, builds `w_f`, `w_d`, `w_bv`, clears
`w_brok[1..full]`, establishes `BvTableOk`, and leaves all other fields untouched. -/
theorem w_prep_bv_spec (s : Srch)
    (hm : s.gw.w_m.val ≤ 64) (hk : s.gw.w_k.val ≤ 10) (hfull : s.gw.w_full.val < 1024)
    (hbrok0 : s.gw.w_brok.val[0]! = false)
    (hbv_len : s.gw.w_full.val < s.gw.w_bv.val.length)
    (hbr_len : s.gw.w_full.val < s.gw.w_br.val.length)
    (hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072)
    (hcinf_len : s.cinf.val.length = 131072)
    (hst_nn : ∀ l < s.gw.w_m.val, 0 ≤ (s.gw.w_st.val[l]!).val)
    (hcoords : ∀ j < s.gw.w_m.val,
      ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
      ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat)
    (hH : ∀ nv mp full, WPrepBvHelpers s nv mp full)
    {s' : Srch} (hok : u2rs.gw3.Search.w_prep_bv s = ok s') :
    s' = { s with gw := { s.gw with w_nv := s'.gw.w_nv, w_x := s'.gw.w_x, w_y := s'.gw.w_y,
                                    w_z := s'.gw.w_z, w_f := s'.gw.w_f, w_d := s'.gw.w_d, w_bv := s'.gw.w_bv,
                                    w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' := by
  unfold u2rs.gw3.Search.w_prep_bv at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨nv0, hnv0, hok⟩ := bind_eq_ok hok
  obtain ⟨nv, hnv, hok⟩ := bind_eq_ok hok
  obtain ⟨mp, hmp, hok⟩ := bind_eq_ok hok
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  obtain ⟨s3, hs3, hok⟩ := bind_eq_ok hok
  obtain ⟨s4, hs4, hok⟩ := bind_eq_ok hok
  obtain ⟨s5, hs5, hok⟩ := bind_eq_ok hok
  have hfull_v : (UScalar.cast UScalarTy.Usize s.gw.w_full).val = s.gw.w_full.val :=
    u32_cast_usize_val s.gw.w_full
  have hiv : i.val = s.gw.w_m.val + 15 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : s.gw.w_m + 15#usize ⦃ r => r.val = s.gw.w_m.val + 15 ⦄) hi :)
  have hnv0v : nv0.val = (s.gw.w_m.val + 15) / 16 := by
    have hs : i >>> 4#i32 ⦃ r => r.val = i.val / 16 ⦄ := by
      step*; all_goals first | (cases System.Platform.numBits_eq <;> simp [*] <;> omega) | scalar_tac | (simp [*, Nat.shiftRight_eq_div_pow]) | omega
    rw [ok_of_spec hs hnv0, hiv]
  have hnv_bounds : nv.val ≤ 4 ∧ s.gw.w_m.val ≤ nv.val * 16 := by
    by_cases hgt : nv0 > 4#usize
    · simp only [hgt, ite_true, ok.injEq] at hnv; subst hnv; exact ⟨by decide, by show _ ≤ 4 * 16; omega⟩
    · simp only [hgt, Bool.false_eq_true, ite_false, ok.injEq] at hnv; subst hnv
      have hle4 : nv0.val ≤ 4 := by scalar_tac
      exact ⟨hle4, by omega⟩
  have hhelp := hH nv mp (UScalar.cast .Usize s.gw.w_full)
  obtain ⟨hs1e, hkeep_xyz⟩ := hhelp.pad hs1
  obtain ⟨hs2e, hwf_b, hwf_f⟩ := hhelp.flags (by rw [hs1e]; exact hcinf_len)
    (fun j hj => by rw [hs1e]; exact (hcell_rng j hj).1) hs2
  obtain ⟨hs3e, hd_le⟩ := hhelp.prepD hs3
  obtain ⟨hs4e, hbv4_len, hb0⟩ := hhelp.prepB0 (fun l hl => by rw [hs3e, hs2e, hs1e]; exact hst_nn l hl) hs4
  obtain ⟨hs5e, hbv5_len, hbv0_eq, hbv_nn, hbv_rec⟩ := hhelp.loop0 hs5
  obtain ⟨hs'e, hbrok_f⟩ := hhelp.loop1 hok
  have hs'eq : s' = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y,
                                               w_z := s1.gw.w_z, w_f := s2.gw.w_f, w_d := s3.gw.w_d, w_bv := s5.gw.w_bv,
                                               w_brok := s'.gw.w_brok } } := by
    rw [hs'e, hs5e, hs4e, hs3e, hs2e, hs1e]
  refine ⟨by rw [hs'eq], ?_⟩
  refine
    { hm := by rw [hs'eq]; exact hm
      hk := by rw [hs'eq]; exact hk
      hfull := by rw [hs'eq]; exact hfull
      hnv_le := by rw [hs'eq]; exact hnv_bounds.1
      hnv_cov := by rw [hs'eq]; exact hnv_bounds.2
      hcell_rng := by rw [hs'eq]; exact hcell_rng
      hcoords := fun j hj => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        obtain ⟨k1, k2, k3⟩ := hkeep_xyz j hj
        rw [k1, k2, k3]; exact hcoords j hj
      hwf_bit := by rw [hs'eq]; exact hwf_b
      hwf_free := fun j hj d hd => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        have := hwf_f j hj d hd
        rw [hs1e] at this; exact this
      hbv_len := by rw [hs'eq]; dsimp only; rw [hbv5_len, hbv4_len, hs3e, hs2e, hs1e]; exact hbv_len
      hbr_len := by rw [hs'eq]; exact hbr_len
      hd_le := fun j hj l hl => by
        rw [hs'eq] at hj hl ⊢; dsimp only at hj hl ⊢
        have := hd_le j hj l hl
        rw [hs2e, hs1e] at this; exact this
      hb0_le := fun l hl => by
        rw [hs'eq] at hl ⊢; dsimp only at hl ⊢
        rw [hbv0_eq l hl]
        have := (hb0 l hl).2
        rw [hs3e, hs2e, hs1e] at this; exact this
      hbv_nonneg := fun mask hmask l hl => by
        rw [hs'eq] at hmask hl ⊢; dsimp only at hmask hl ⊢
        exact hbv_nn mask (by rw [hfull_v]; exact hmask) l hl
      hbv_rec := fun mask hmask hne l hl j hj hcov => by
        rw [hs'eq] at hmask hl hj hcov ⊢; dsimp only at hmask hl hj hcov ⊢
        have := hbv_rec mask (by rw [hfull_v]; exact hmask) hne l hl j hj
          (by rw [hs4e, hs3e, hs2e, hs1e]; exact hcov)
        rw [hs4e, hs3e, hs2e, hs1e] at this
        exact this
      hbrok := fun rem hrem htr => by
        rw [hs'eq] at hrem ⊢; dsimp only at hrem ⊢
        by_cases hr0 : rem = 0
        · subst hr0
          -- For `rem = 0`, `rem &&& cj ≠ 0` is impossible
          intro j _ hc; simp at hc
        · have hf := hbrok_f rem (by omega) (by rw [hfull_v]; exact hrem)
          rw [hf] at htr; cases htr }

set_option maxHeartbeats 2000000 in
/-- Lazy row builder `w_brow` fills `w_br[rem]` for all sites `j < w_m` covering part of `rem`,
sets `w_brok[rem] = true`, and preserves `BvTableOk`. -/
theorem w_brow_spec (s : Srch) (rem : Std.Usize) (hBv : BvTableOk s) (hrem : rem.val ≤ s.gw.w_full.val)
    {s' : Srch} (hok : u2rs.gw3.Search.w_brow s rem = ok s') :
    s' = { s with gw := { s.gw with w_br := s'.gw.w_br, w_brok := s'.gw.w_brok } } ∧
    s'.gw.w_brok.val[rem.val]! = true ∧
    BvTableOk s' := by
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hrow : ∃ row1, res = packBrow s row1 ∧
      ∀ j < s.gw.w_m.val,
        let cj := (s.gw.w_cov.val[j]!).val
        rem.val &&& cj ≠ 0 →
          (row1.val[j / 16]!).val[j % 16]! =
            ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]! := by
    unfold u2rs.gw3.Search.w_brow_loop at hloop
    refine loop_ok_inv
      _
      (fun p => p.2.val ≤ s.gw.w_m.val ∧
        ∀ j < p.2.val,
          let cj := (s.gw.w_cov.val[j]!).val
          rem.val &&& cj ≠ 0 →
            (p.1.val[j / 16]!).val[j % 16]! =
              ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]!)
      (fun r => ∃ row1, r = packBrow s row1 ∧
        ∀ j < s.gw.w_m.val,
          let cj := (s.gw.w_cov.val[j]!).val
          rem.val &&& cj ≠ 0 →
            (row1.val[j / 16]!).val[j % 16]! =
              ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val cj]!).val[j / 16]!).val[j % 16]!)
      ?_ (Array.repeat 4#usize (Array.repeat 16#usize u2rs.gw3.WINF), 0#usize) res
      ⟨by simp, fun _ h => by simp at h⟩ hloop
    rintro ⟨row, j⟩ cf ⟨hjle, hinv⟩ hbody
    try dsimp only at *
    unfold u2rs.gw3.Search.w_brow_loop.body at hbody
    by_cases hjlt : j < s.gw.w_m
    · simp only [hjlt, ite_true] at hbody
      have hjlt' : j.val < s.gw.w_m.val := by scalar_tac
      have hm64 := hBv.hm
      obtain ⟨cov_j, hcov_j, hbody⟩ := bind_eq_ok hbody
      try simp only [lift, bind_ok] at hbody
      obtain ⟨row1, hbr, hbody⟩ := bind_eq_ok hbody
      obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
      first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
      have hcov_eq : cov_j = s.gw.w_cov.val[j.val]! := by
        rw [ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.index_usize s.gw.w_cov j ⦃ r => r = s.gw.w_cov.val[j.val]'(by simp; omega) ⦄) hcov_j, ← gb _ _ (by simp; omega)]
      have hcjv : (UScalar.cast UScalarTy.Usize cov_j).val = (s.gw.w_cov.val[j.val]!).val := by
        rw [u16_cast_usize_val, hcov_eq]
      have hj1v : j1.val = j.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : j + 1#usize ⦃ r => r.val = j.val + 1 ⦄) hj1 :)
      have hand_val : (UScalar.cast UScalarTy.Usize cov_j &&& rem).val =
          (s.gw.w_cov.val[j.val]!).val &&& rem.val := by
        show (UScalar.cast UScalarTy.Usize cov_j &&& rem).bv.toNat = _
        rw [UScalar.bv_and, BitVec.toNat_and]; exact congrArg (· &&& rem.val) hcjv
      by_cases hhit : (UScalar.cast UScalarTy.Usize cov_j &&& rem) != 0#usize
      · simp only [hhit, ite_true, lift, bind_ok] at hbr
        have hrest_v : (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val =
            U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val := by
          rw [usize_and_not_eq_rest rem _ (by have := hBv.hfull; omega), hcjv]
        have hrest_le : U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val ≤ s.gw.w_full.val :=
          le_trans (U2rs.WalkHK.rest_le _ _) hrem
        obtain ⟨a_bv, ha_bv, hbr⟩ := bind_eq_ok hbr
        obtain ⟨i4, hi4, hbr⟩ := bind_eq_ok hbr
        try simp only [lift, bind_ok] at hbr
        obtain ⟨a1, ha1, hbr⟩ := bind_eq_ok hbr
        obtain ⟨i6, hi6, hbr⟩ := bind_eq_ok hbr
        obtain ⟨⟨a2, fb⟩, hfb, hbr⟩ := bind_eq_ok hbr
        obtain ⟨a3, ha3, hbr⟩ := bind_eq_ok hbr
        first | (okinj hbr) | (have h' := ok.injEq.mp hbr; subst h')
        have hi4v : i4.val = j.val / 16 := usize_shr_4_eq_ok j i4 (by omega) hi4
        have hmod : (j &&& 15#usize).val = j.val % 16 := usize_and_15_val j
        have ha_bve : a_bv = s.gw.w_bv.val[U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val]! := by
          have hlt_bv : (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val < s.gw.w_bv.val.length := by
            have := hBv.hbv_len; omega
          have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array (Array Std.I16 16#usize) 4#usize))
              s.gw.w_bv (rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j)
              ⦃ r => r = s.gw.w_bv.val[(rem &&& ~~~ UScalar.cast UScalarTy.Usize cov_j).val]'hlt_bv ⦄ := by
            step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals omega
          rw [ok_of_spec hs ha_bv, ← gb _ _ hlt_bv, hrest_v]
        have hi6e : i6 = ((s.gw.w_bv.val[U2rs.WalkHK.rest rem.val (s.gw.w_cov.val[j.val]!).val]!).val[j.val / 16]!).val[j.val % 16]! := by
          have ha1e : a1 = a_bv.val[j.val / 16]! := by
            rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec a_bv i4 (by simp; omega)) ha1,
              ← gb _ _ (by simp; omega), hi4v]
          rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec a1 (j &&& 15#usize) (by rw [hmod]; simp; omega)) hi6,
            ← gb _ _ (by rw [hmod]; simp; omega), hmod, ha1e, ha_bve]
        have hfbp : a2 = row.val[i4.val]! ∧ fb a3 = row.set i4 a3 := by
          have hlt4 : i4.val < row.val.length := by simp; omega
          unfold Array.index_mut_usize at hfb
          obtain ⟨x, hx, hfb⟩ := bind_eq_ok hfb
          replace hfb := Aeneas.Std.Result.ok_injective hfb
          have h1 := ok_of_spec (Aeneas.Std.Array.index_usize_spec row i4 (by simpa using hlt4)) hx
          obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfb
          exact ⟨by rw [h1, ← gb _ _ hlt4], rfl⟩
        have ha3e : a3 = a2.set (j &&& 15#usize) i6 :=
          (ok_of_spec (Aeneas.Std.Array.update_spec a2 (j &&& 15#usize) i6 (by rw [hmod]; simp; omega)) ha3 :)
        try dsimp only
        refine ⟨by omega, fun idx hidx hc => ?_⟩
        rw [hfbp.2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi4v]
        by_cases hidx_eq : idx = j.val
        · subst hidx_eq
          rw [if_pos rfl, ha3e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hmod]; simp; omega), hmod, if_pos rfl, hi6e]
        · by_cases hdiv : idx / 16 = j.val / 16
          · have hneq : idx % 16 ≠ j.val % 16 := by omega
            rw [if_pos hdiv, ha3e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hmod]; simp; omega), hmod,
              if_neg hneq, hfbp.1, hi4v, ← hdiv]
            exact hinv idx (by omega) hc
          · rw [if_neg hdiv]
            exact hinv idx (by omega) hc
      · simp only [hhit, Bool.false_eq_true, ite_false, ok.injEq] at hbr; subst hbr
        have hzero : (s.gw.w_cov.val[j.val]!).val &&& rem.val = 0 := by
          have h0 : (UScalar.cast UScalarTy.Usize cov_j &&& rem) = 0#usize := by
            by_contra hc; exact hhit (bne_iff_ne.mpr hc)
          rw [← hand_val, h0]; rfl
        try dsimp only
        refine ⟨by omega, fun idx hidx hc => ?_⟩
        by_cases hidx_eq : idx = j.val
        · subst hidx_eq; rw [Nat.and_comm] at hc; exact absurd hzero hc
        · exact hinv idx (by omega) hc
    · simp only [hjlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
      have hjeq : j.val = s.gw.w_m.val := by scalar_tac
      rw [← hjeq]; exact ⟨row, rfl, hinv⟩
  obtain ⟨row1, hpack, hrow1⟩ := hrow
  rw [hpack] at hok
  dsimp only [packBrow] at hok
  obtain ⟨⟨_, fb⟩, hfb, hok⟩ := bind_eq_ok hok
  obtain ⟨a50, ha50, hok⟩ := bind_eq_ok hok
  first | (okinj hok) | (have h' := ok.injEq.mp hok; subst h')
  have hbr_lt : rem.val < s.gw.w_br.val.length := lt_of_le_of_lt hrem hBv.hbr_len
  have hfb_eq : fb row1 = s.gw.w_br.set rem row1 := by
    rw [alloc.vec.Vec.index_mut_slice_index] at hfb
    unfold alloc.vec.Vec.index_mut_usize at hfb
    obtain ⟨x, _, hfb⟩ := bind_eq_ok hfb
    replace hfb := Aeneas.Std.Result.ok_injective hfb
    obtain ⟨_, rfl⟩ := Prod.mk.inj hfb
    rfl
  have ha50_eq : a50 = s.gw.w_brok.set rem true := by
    have h64 := hBv.hfull
    exact (ok_of_spec (Aeneas.Std.Array.update_spec s.gw.w_brok rem true (by have := hBv.hfull; simp; omega)) ha50 :)
  have ha50_get : ∀ r, a50.val[r]! = if r = rem.val then true else s.gw.w_brok.val[r]! := by
    intro r; have h64 := hBv.hfull
    rw [ha50_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
  have hbr_get : ∀ r, (fb row1).val[r]! = if r = rem.val then row1 else s.gw.w_br.val[r]! := by
    intro r; rw [hfb_eq, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hbr_lt]
  refine ⟨rfl, by dsimp only; rw [ha50_get, if_pos rfl], ?_⟩
  refine
    { hm := hBv.hm, hk := hBv.hk, hfull := hBv.hfull, hnv_le := hBv.hnv_le, hnv_cov := hBv.hnv_cov
      hcell_rng := hBv.hcell_rng, hcoords := hBv.hcoords, hwf_bit := hBv.hwf_bit,
      hwf_free := hBv.hwf_free, hbv_len := hBv.hbv_len,
      hbr_len := by dsimp only; rw [hfb_eq, alloc.vec.Vec.set_val_eq, List.length_set]; exact hBv.hbr_len
      hd_le := hBv.hd_le, hb0_le := hBv.hb0_le, hbv_nonneg := hBv.hbv_nonneg, hbv_rec := hBv.hbv_rec
      hbrok := fun r hr htr j hj hc => ?_ }
  dsimp only at htr ⊢
  rw [ha50_get] at htr
  rw [hbr_get]
  by_cases hreq : r = rem.val
  · subst hreq; rw [if_pos rfl]; exact hrow1 j hj hc
  · rw [if_neg hreq] at htr ⊢; exact hBv.hbrok r hr htr j hj hc

/-- Instantiate `WalkHK.hk_bound` directly on `BvTableOk` along a gap walk `q`. -/
theorem bv_hk_bound (s : Srch) (hBv : BvTableOk s) (R lo : Nat) (q : Nat → Nat)
    (hD : ∀ i j a b, lo ≤ a → a ≤ b → b ≤ R → i < s.gw.w_m.val → j < s.gw.w_m.val →
      q a = (s.gw.w_cell.val[i]!).val.toNat → q b = (s.gw.w_cell.val[j]!).val.toNat →
      L42.legD (s.gw.w_cell.val[j]!).val.toNat (wfMask s.gw.w_f (j / 16) (j % 16))
               (s.gw.w_cell.val[i]!).val.toNat (wfMask s.gw.w_f (i / 16) (i % 16)) ≤ b - a)
    (hE : ∀ i a, a ≤ R → i < s.gw.w_m.val → q a = (s.gw.w_cell.val[i]!).val.toNat →
      (s.gw.w_st.val[i]!).val ≤ (R - a : Int))
    (mask l a : Nat) (hlo : lo ≤ a) (hmask : mask ≤ s.gw.w_full.val) (hl : l < s.gw.w_m.val) (ha : a ≤ R)
    (hq : q a = (s.gw.w_cell.val[l]!).val.toNat)
    (hcov : ∀ o, mask.testBit o = true →
      U2rs.WalkHK.Meets s.gw.w_m.val R (fun j => (s.gw.w_cell.val[j]!).val.toNat)
        (fun j => (s.gw.w_cov.val[j]!).val) q a o) :
    (((s.gw.w_bv.val[mask]!).val[l / 16]!).val[l % 16]!).val ≤ (R - a : Int) := by
  let cell : Nat → Nat := fun j => (s.gw.w_cell.val[j]!).val.toNat
  let cov : Nat → Nat := fun j => (s.gw.w_cov.val[j]!).val
  let D : Nat → Nat → Nat := fun j i =>
    L42.legD (cell j) (wfMask s.gw.w_f (j / 16) (j % 16))
             (cell i) (wfMask s.gw.w_f (i / 16) (i % 16))
  let E : Nat → Nat := fun i => (s.gw.w_st.val[i]!).val.toNat
  let B : Nat → Nat → Nat := fun m_idx i =>
    if m_idx ≤ s.gw.w_full.val ∧ i < s.gw.w_m.val then
      (((s.gw.w_bv.val[m_idx]!).val[i / 16]!).val[i % 16]!).val.toNat
    else 0
  have hhk := U2rs.WalkHK.hk_bound s.gw.w_m.val R cell cov D E B q lo
    (fun i => by
      dsimp only [B, E]
      split
      · rename_i h; have := hBv.hb0_le i h.2; omega
      · exact Nat.zero_le _)
    (fun m_idx i j hne hj hcj => by
      dsimp only [B, D, cell, cov] at hcj ⊢
      by_cases hcond : m_idx ≤ s.gw.w_full.val ∧ i < s.gw.w_m.val
      · rw [if_pos hcond]
        have hrest_le : U2rs.WalkHK.rest m_idx (cov j) ≤ s.gw.w_full.val :=
          le_trans (U2rs.WalkHK.rest_le _ _) hcond.1
        dsimp only [cov] at hrest_le
        rw [if_pos ⟨hrest_le, hj⟩]
        have hrec := hBv.hbv_rec m_idx hcond.1 hne i hcond.2 j hj hcj
        have hd := (hBv.hd_le j hj i hcond.2).2
        have hnn1 := hBv.hbv_nonneg m_idx hcond.1 i hcond.2
        have hnn2 := hBv.hbv_nonneg _ hrest_le j hj
        omega
      · rw [if_neg hcond]; exact Nat.zero_le _)
    hD
    (fun i t ht hi hqt => by
      dsimp only [E]
      have := hE i t ht hi hqt
      omega)
    mask l a hlo hl ha hq hcov
  dsimp only [B] at hhk
  rw [if_pos ⟨hmask, hl⟩] at hhk
  have hnn := hBv.hbv_nonneg mask hmask l hl
  omega

end U2rs.WalkTables
