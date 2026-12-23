import U2rs.Proofs.WalkTablesPrep
import U2rs.Proofs.WalkTables.Common

/-! # The sites that `gw_collect` lists are distinct cells

`gw_collect_spec` does not say that the first `m` entries of `cell_c` differ, which the site tables need. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkTablesPrep

/-- the first `m` entries of `cell` are distinct cells of the table -/
structure Cells (cell : Array Std.I32 64#usize) (m : Std.Usize) : Prop where
  hm : m.val ≤ 64
  rng : ∀ i < m.val, 0 ≤ (cell.val[i]!).val ∧ (cell.val[i]!).val < 131072
  nodup : ∀ i < m.val, ∀ j < m.val, i ≠ j → cell.val[i]! ≠ cell.val[j]!

/-- what the loops keep of the state -/
structure Keeps (s x : Srch) : Prop where
  obs : x.obs = s.obs
  pend : x.pend = s.pend

/-- the sites of the pending obligations are cells of the table -/
def SitesRange (s : Srch) (li nn : Std.Usize) : Prop :=
  ∀ a < nn.val, ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val,
    0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val ∧
    ((s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).site.val[u]!).val < 131072

/-- appending a cell that is not listed yet -/
theorem Cells.push {cell : Array Std.I32 64#usize} {m m2 : Std.Usize} {s : Std.I32} {c' : Array Std.I32 64#usize}
    (h : Cells cell m) (hlt : m.val < 64) (hnew : ∀ j < m.val, cell.val[j]! ≠ s)
    (hs : 0 ≤ s.val ∧ s.val < 131072) (hc : Array.update cell m s = ok c') (hm2 : m2.val = m.val + 1) :
    Cells c' m2 := by
  have hlen : m.val < cell.val.length := by rw [cell.property]; exact hlt
  have e : c' = cell.set m s := by
    have H := Aeneas.Std.Array.update_spec cell m s (by simpa using hlen)
    rw [hc] at H; simpa only [WP.spec_ok] using H
  have get : ∀ j, c'.val[j]! = if j = m.val then s else cell.val[j]! := by
    intro j
    rw [e, Std.Array.set_val_eq]
    by_cases hj : j = m.val
    · rw [if_pos hj, hj, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hlen]; rfl
    · rw [if_neg hj, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun x => hj x.symm),
        ← List.getElem!_eq_getElem?_getD]
  refine ⟨by omega, fun i hi => ?_, fun i hi j hj hij => ?_⟩
  · rw [get]
    split
    · exact hs
    · exact h.rng i (by omega)
  · rw [get, get]
    split <;> split
    · omega
    · exact fun x => hnew j (by omega) x.symm
    · exact hnew i (by omega)
    · exact h.nodup i (by omega) j (by omega) hij

theorem gw_collect_cells (s : Srch) (r1 : Std.I32) (li nn : Std.Usize) (hr : SitesRange s li nn)
    (hli : li.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hoi1 : ∀ a < nn.val, ((s.pend.val[li.val]!).val[a]!).val.toNat < s.obs.val.length)
    (hoi0 : ∀ a < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[a]!).val)
    (hcnt : ∀ a < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[a]!).val.toNat]!).cnt.val ≤ 56)
    {status : Std.I32} {m k : Std.Usize} {ray : Bool} {s2 : Srch}
    (hok : u2rs.gw3.Search.gw_collect s r1 li nn = ok ((status, m, k, ray), s2)) : Cells s2.gw.cell_c m := by
  unfold u2rs.gw3.Search.gw_collect at hok
  obtain ⟨⟨s1, ray1⟩, h0, hok⟩ := bind_eq_ok hok
  obtain ⟨hF0, hgw0⟩ := gw_collect_loop0_frame s li nn h0
  obtain ⟨⟨s2', m', k', st'⟩, h1, hok⟩ := bind_eq_ok hok
  have hok' := Aeneas.Std.Result.ok_injective hok
  simp only [Prod.mk.injEq] at hok'
  obtain ⟨⟨-, rfl, -, -⟩, rfl⟩ := hok'
  unfold u2rs.gw3.Search.gw_collect_loop1 at h1
  refine U2rs.WalkTables.loop_ok_inv
    (fun p => u2rs.gw3.Search.gw_collect_loop1.body r1 li nn ray1 p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
    (fun p => Cells p.1.gw.cell_c p.2.1 ∧ Keeps s p.1)
    (fun r => Cells r.1.gw.cell_c r.2.1) ?_ (s1, 0#usize, 0#usize, 0#i32, 0#usize) (s2', m', k', st')
    ⟨⟨by simp, fun i hi => absurd hi (by simp), fun i hi => absurd hi (by simp)⟩, ⟨hF0.obs, hF0.pend⟩⟩ h1
  rintro ⟨x, mm, kk, st, a⟩ cf ⟨hC, hK⟩ hb
  dsimp only at hC hK hb
  unfold u2rs.gw3.Search.gw_collect_loop1.body at hb
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hC
  rename_i hlt
  have ha : a.val < nn.val := by scalar_tac
  split at hb
  swap
  · have := Aeneas.Std.Result.ok_injective hb; subst this; exact hC
  obtain ⟨row, hrow, hb⟩ := bind_eq_ok hb
  obtain ⟨i, hi, hb⟩ := bind_eq_ok hb
  simp only [lift, bind_ok] at hb
  obtain ⟨t, ht, hb⟩ := bind_eq_ok hb
  -- the obligation of this turn
  have erow : row = s.pend.val[li.val]! := by
    have H : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32 224#usize)) x.pend li
        ⦃ r => r = x.pend.val[li.val]! ⦄ := by
      rw [alloc.vec.Vec.index_slice_index]
      have hl : li.val < x.pend.val.length := by rw [hK.pend]; exact hli
      step
      rw [getElem!_pos x.pend.val li.val hl]; assumption
    rw [hrow] at H
    rw [WP.spec_ok] at H
    rw [H, hK.pend]
  have ei : i = (s.pend.val[li.val]!).val[a.val]! := by
    have hl : a.val < row.val.length := by rw [row.property]; show a.val < 224; omega
    have H := Aeneas.Std.Array.index_usize_spec row a (by simpa using hl)
    rw [hi] at H
    rw [WP.spec_ok] at H
    rw [H, ← erow, getElem!_pos row.val a.val hl]
  have hoi : (IScalar.hcast UScalarTy.Usize i).val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by
    rw [ei]; exact i32_hcast_usize_val _ (hoi0 _ ha)
  -- the inner loop
  have inner : ∃ sc mm' st' b', t = packCollect sc mm' st' b' ∧ Cells sc.gw.cell_c mm' ∧ Keeps s sc := by
    set oi := IScalar.hcast UScalarTy.Usize i with hoidef
    unfold u2rs.gw3.Search.gw_collect_loop1_loop0 at ht
    refine U2rs.WalkTables.loop_ok_inv
      (fun p => u2rs.gw3.Search.gw_collect_loop1_loop0.body r1 li nn ray1 oi p.1 p.2.1 p.2.2.1 p.2.2.2.1 p.2.2.2.2)
      (fun p => Cells p.1.gw.cell_c p.2.1 ∧ Keeps s p.1)
      (fun r => ∃ sc mm' st' b', r = packCollect sc mm' st' b' ∧ Cells sc.gw.cell_c mm' ∧ Keeps s sc)
      ?_ (x, mm, st, 0#u64, 0#usize) t ⟨hC, hK⟩ ht
    rintro ⟨y, n, sta, b, u⟩ cf2 ⟨hCy, hKy⟩ hb2
    dsimp only at hCy hKy hb2
    unfold u2rs.gw3.Search.gw_collect_loop1_loop0.body at hb2
    obtain ⟨o, ho, hb2⟩ := bind_eq_ok hb2
    have eo : o = s.obs.val[((s.pend.val[li.val]!).val[a.val]!).val.toNat]! := by
      have hl : oi.val < y.obs.val.length := by rw [hKy.obs, hoi]; exact hoi1 _ ha
      have H : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.Ob) y.obs oi
          ⦃ r => r = y.obs.val[oi.val]'hl ⦄ := by
        rw [alloc.vec.Vec.index_slice_index]
        step
        assumption
      rw [ho] at H
      rw [WP.spec_ok] at H
      rw [H, ← getElem!_pos y.obs.val oi.val hl, hKy.obs, hoi]
    split at hb2
    swap
    · have := Aeneas.Std.Result.ok_injective hb2; subst this
      exact ⟨y, n, sta, b, rfl, hCy, hKy⟩
    rename_i hu
    have hu' : u.val < o.cnt.val := by scalar_tac
    split at hb2
    swap
    · have := Aeneas.Std.Result.ok_injective hb2; subst this
      exact ⟨y, n, sta, b, rfl, hCy, hKy⟩
    obtain ⟨c, hc, hb2⟩ := bind_eq_ok hb2
    have hc56 : o.cnt.val ≤ 56 := by rw [eo]; exact hcnt _ ha
    have ec : c = o.site.val[u.val]! := by
      have hl : u.val < o.site.val.length := by rw [o.site.property]; show u.val < 56; omega
      have H := Aeneas.Std.Array.index_usize_spec o.site u (by simpa using hl)
      rw [hc] at H
      rw [WP.spec_ok] at H
      rw [H, getElem!_pos o.site.val u.val hl]
    have hcr : 0 ≤ c.val ∧ c.val < 131072 := by
      rw [ec, eo]; exact hr _ ha _ (by rw [← eo]; exact hu')
    obtain ⟨_, _, hb2⟩ := bind_eq_ok hb2
    obtain ⟨_, _, hb2⟩ := bind_eq_ok hb2
    obtain ⟨_, _, hb2⟩ := bind_eq_ok hb2
    obtain ⟨_, _, hb2⟩ := bind_eq_ok hb2
    split at hb2
    swap
    · have := Aeneas.Std.Result.ok_injective hb2; subst this
      exact ⟨hCy, hKy⟩
    obtain ⟨f, hf, hb2⟩ := bind_eq_ok hb2
    obtain ⟨⟨z, n1, sta1, f1⟩, hz, hb2⟩ := bind_eq_ok hb2
    have hz' : Cells z.gw.cell_c n1 ∧ Keeps s z := by
      split at hz
      swap
      · have := Aeneas.Std.Result.ok_injective hz
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl, -, -⟩ := this
        exact ⟨hCy, hKy⟩
      rename_i hneg
      have hnew := (find_cell_spec _ _ _ hCy.hm hf).1.mp (by scalar_tac)
      split at hz
      · obtain ⟨cnt, _, hz⟩ := bind_eq_ok hz
        obtain ⟨y1, hy1, hz⟩ := bind_eq_ok hz
        have := Aeneas.Std.Result.ok_injective hz
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl, -, -⟩ := this
        have fr : GwPrepFrame y y1 ∧ y1.gw = y.gw := by
          split at hy1
          · have h := ray_full_check_frame _ _ _ _ hy1
            refine ⟨?_, h.2⟩
            have a := h.1
            exact ⟨a.c, a.allowed, a.occ, a.cinf, a.pb, a.lb, a.nh, a.nt, a.cnt, a.fa, a.la, a.obs, a.nobs, a.pend,
              a.npend, a.hd, a.tl, a.cdef, a.zr4, a.rayidx, a.nlo, a.nhi, a.aot_l⟩
          · rw [← Aeneas.Std.Result.ok_injective hy1]
            exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
              rfl, rfl, rfl, rfl, rfl⟩, rfl⟩
        exact ⟨by rw [fr.2]; exact hCy, ⟨fr.1.obs.trans hKy.obs, fr.1.pend.trans hKy.pend⟩⟩
      · rename_i h64
        have hlt64 : n.val < 64 := by scalar_tac
        obtain ⟨c', hc', hz⟩ := bind_eq_ok hz
        simp only [lift, bind_ok] at hz
        obtain ⟨n2, hn2, hz⟩ := bind_eq_ok hz
        have := Aeneas.Std.Result.ok_injective hz
        simp only [Prod.mk.injEq] at this
        obtain ⟨rfl, rfl, -, -⟩ := this
        have hn2v : n2.val = n.val + 1 := by
          have H := UScalar.add_equiv n 1#usize; rw [hn2] at H; exact H.2.1
        exact ⟨Cells.push hCy hlt64 hnew hcr hc' hn2v, ⟨hKy.obs, hKy.pend⟩⟩
    change (if sta1 = 0#i32 then _ else _) = _ at hb2
    split at hb2
    · obtain ⟨_, _, hb2⟩ := bind_eq_ok hb2
      simp only [lift, bind_ok] at hb2
      have := Aeneas.Std.Result.ok_injective hb2; subst this
      exact hz'
    · have := Aeneas.Std.Result.ok_injective hb2; subst this
      exact hz'
  obtain ⟨sc, mm', st'', b', e, hC', hK'⟩ := inner
  rw [e] at hb
  try dsimp only [packCollect] at hb
  obtain ⟨⟨w, g1, k1, st2⟩, hw, hb⟩ := bind_eq_ok hb
  obtain ⟨a2, _, hb⟩ := bind_eq_ok hb
  have := Aeneas.Std.Result.ok_injective hb; subst this
  have hg : g1.cell_c = sc.gw.cell_c := by
    split at hw
    swap
    · have := Aeneas.Std.Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      rw [← this.2.1]
    split at hw
    · obtain ⟨_, _, hw⟩ := bind_eq_ok hw
      have := Aeneas.Std.Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      rw [← this.2.1]
    · obtain ⟨_, _, hw⟩ := bind_eq_ok hw
      obtain ⟨_, _, hw⟩ := bind_eq_ok hw
      have := Aeneas.Std.Result.ok_injective hw
      simp only [Prod.mk.injEq] at this
      rw [← this.2.1]
  exact ⟨by show Cells g1.cell_c mm'; rw [hg]; exact hC', ⟨hK'.obs, hK'.pend⟩⟩

end U2rs.WalkFinish
