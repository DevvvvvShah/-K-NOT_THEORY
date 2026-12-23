import U2rs.Proofs.Plane.StairSound

/-! # `closing` with `-prime`: the plane step of the closing letter

At the node of `w` with one letter missing, `plane_step` with the closing letter leaves `cdef` zero (so `closing`
goes on to `leaf`), and `plane_undo` gives the state back. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

theorem crd_unit : ∀ d < 6, ∀ a < 3,
    crd a (unit d) = if a = d / 2 then (if d % 2 = 1 then (-1 : Int) else 1) else 0 := by decide

theorem closing_step (s : Srch) (n : Nat) (hB : Book s (chainS s) n) (hn : n < 56)
    (w : List Nat) (hR : Rep s w) (H T : Nat) (hH : H + T + 1 = w.length) (hnHT : n = H + T)
    (hch : ∀ a, a < 3 → chainS s a = chainOf w a H T)
    (a : Std.Usize) (c from_ : Std.I32) (hc : c.val = (dir w H : Int)) (ha : a.val = c.val.toNat / 2)
    (hf : 0 ≤ from_.val ∧ from_.val < 131072)
    (hfrom : ∀ b, b < 3 → axC b from_.val.toNat = crd b (vtx w H)) :
    u2rs.search.Search.plane_step s a c from_ ⦃ r =>
      (r.2.cdef.val[0]!).val + (r.2.cdef.val[1]!).val + (r.2.cdef.val[2]!).val = 0 ∧
      u2rs.search.Search.plane_undo r.2 a r.1.1 r.1.2.1 r.1.2.2.1 r.1.2.2.2 ⦃ t => t = s ⦄ ⦄ := by
  have hH' : H < w.length := by omega
  have hd6 : dir w H < 6 := dir_lt hR.poly.2.1 _
  have hcd : c.val.toNat = dir w H := by omega
  have ha3 : a.val < 3 := by omega
  have hch3 := hch a.val ha3
  -- the head end of the chain is vertex H, its tail end is vertex H + 1
  have hhead : endL 0 (chainS s a.val) = crd a.val (vtx w H) := by
    rw [hch3]
    unfold endL chainOf
    rw [if_pos rfl, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
    unfold Gw
    rw [show w.length - T + (H + T) = H + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hH']
  have htail : crd a.val (vtx w (H + 1)) ∈ chainS s a.val := by
    rw [hch3]
    unfold chainOf
    refine List.mem_map.2 ⟨0, List.mem_range.2 (by omega), ?_⟩
    unfold Gw
    rw [show w.length - T + 0 = H + 1 by omega]
    by_cases h : H + 1 < w.length
    · rw [Nat.mod_eq_of_lt h]
    · rw [show H + 1 = w.length by omega, Nat.mod_self, vtx_zero, hR.poly.2.2.1]
  have hc2 := hB.rng a.val ha3 _ htail
  have hc2d : crd a.val (vtx w (H + 1)) =
      endL 0 (chainS s a.val) + if c.val % 2 = 1 then -1 else 1 := by
    rw [hhead, vtx_succ hH', (isCoord_crd ha3).add, crd_unit _ hd6 _ ha3, if_pos (by omega)]
    have : (c.val % 2 = 1) ↔ (dir w H % 2 = 1) := by omega
    simp only [this]
  have hfr : axC a.val from_.val.toNat = endL 0 (chainS s a.val) := by rw [hhead]; exact hfrom _ ha3
  refine WP.spec_mono (plane_step_spec s (chainS s) n hB.toBookC hn 0 a ha3 c from_ (by omega) hf hfr _ hc2 hc2d)
    (fun r hr => ?_)
  obtain ⟨⟨smn, smx, sdef, pl⟩, s1⟩ := r
  obtain ⟨v, lo, hi, de, e, hv, -, -, -⟩ := hr.st
  have B1 := book_step hB hn 0 a ha3 _ hc2 (by rw [hc2d]; split <;> omega) _ hr
  have hpl := hr.pl
  have esmn := hr.smn
  have esmx := hr.smx
  have esdef := hr.sdef
  simp only at e hv hpl esmn esmx esdef B1 ⊢
  have hR1 : Rep s1 w := by
    rw [e]
    exact ⟨hR.poly, hR.plane, hR.outer, hR.tau, Reach_frame hR.reach rfl rfl, hR.bad⟩
  -- the new chain is the closed one
  have hclosed : ∀ b, b < 3 → stepL 0 a.val (crd a.val (vtx w (H + 1))) (chainS s) b =
      chainOf w b H T ++ [Gw w b (w.length - T)] := by
    intro b hb
    have hG : Gw w b (w.length - T) = crd b (vtx w (H + 1)) := by
      unfold Gw
      rw [show w.length - T = H + 1 by omega]
      by_cases h : H + 1 < w.length
      · rw [Nat.mod_eq_of_lt h]
      · rw [show H + 1 = w.length by omega, Nat.mod_self, vtx_zero, hR.poly.2.2.1]
    have hh : endL 0 (chainS s b) = crd b (vtx w H) := by
      rw [hch b hb]
      unfold endL chainOf
      rw [if_pos rfl, List.range_succ, List.map_append, List.map_singleton, List.getLastD_concat]
      unfold Gw
      rw [show w.length - T + (H + T) = H + w.length by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hH']
    unfold stepL extL
    rw [if_pos rfl, hG, hch b hb]
    congr 1
    by_cases hba : b = a.val
    · rw [if_pos hba, hba]
    · rw [if_neg hba, ← hch b hb, hh, vtx_succ hH', (isCoord_crd hb).add, crd_unit _ hd6 _ hb,
        if_neg (by omega), Int.add_zero]
  have B2 : Book s1 (fun b => chainOf w b H T ++ [Gw w b (w.length - T)]) (n + 1) := by
    have b := B1.toBookC
    refine ⟨⟨b.n_le, ?_, ?_, ?_, ?_, ?_, b.nlo, b.nhi⟩, B1.cdef⟩
    · intro x hx; show (chainOf w x H T ++ [_]).length = _; rw [← hclosed x hx]; exact b.len x hx
    · intro x hx; show ∀ y ∈ chainOf w x H T ++ [_], _; rw [← hclosed x hx]; exact b.rng x hx
    · intro x hx p h1 h2; show _ = (crossL (chainOf w x H T ++ [_]) p : Int); rw [← hclosed x hx]
      exact b.cr x hx p h1 h2
    · intro x hx; show _ = lmin (chainOf w x H T ++ [_]); rw [← hclosed x hx]; exact b.mn x hx
    · intro x hx; show _ = lmax (chainOf w x H T ++ [_]); rw [← hclosed x hx]; exact b.mx x hx
  refine ⟨closing_sound hR1 hH B2, ?_⟩
  have hplv : pl.val < 64 := by
    have := hB.rng a.val ha3 _ (endL_mem 0 (hB.toBookC.ne ha3))
    omega
  have hcr0 : -1000 ≤ ((s.crs.val[a.val]!).val[pl.val]!).val := by
    have := (hB.toBookC.crB ha3 ((pl.val : Int) - 32)).1
    unfold crF at this
    rw [show ((pl.val : Int) - 32 + 32).toNat = pl.val by omega] at this
    omega
  refine WP.spec_mono (plane_undo_spec s s1 a ha3 smn smx sdef pl hplv v lo hi de esmn esmx esdef hv hcr0
    (by rw [e]) (by rw [e]) (by rw [e]) (by rw [e])) (fun t ht => ?_)
  rw [ht, e]
  rfl

end U2rs.Plane
