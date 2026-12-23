import U2rs.Proofs.Travel.TourMaths
/-! # `-tour`, `-hk`, `-hkw`: `tour_ok` never cuts the node of a representative word -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

/-- what `tour_ok` reads of the pending list: a one-site obligation's site is a vertex of the gap -/
structure TourOK (s : Srch) (w : List Nat) (H T : Nat) (li nn : Std.Usize) : Prop where
  hli : li.val < s.pend.val.length
  hnn : nn.val ≤ 224
  hoi0 : ∀ k < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < nn.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  site : ∀ k < nn.val, (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 →
    ∃ t, H ≤ t ∧ t ≤ w.length - T ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val = (Pv w t : Int)

theorem single_site_spec (s : Srch) (w : List Nat) (H T : Nat) (li nn a : Std.Usize) (h : TourOK s w H T li nn)
    (ha : a.val < nn.val) :
    u2rs.search.Search.single_site s li a ⦃ r => r.val < 0 ∨
      ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ r.val = (Pv w t : Int) ⦄ := by
  unfold u2rs.search.Search.single_site
  simp only [alloc.vec.Vec.index_slice_index]
  have hli := h.hli
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
  intro row hrow
  have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
  have lrow : row.val.length = 224 := row.property
  have hnn := h.hnn
  have hka : a.val < row.val.length := by omega
  apply WP.spec_bind (Array.index_usize_spec row a (by scalar_tac))
  intro oi hoi
  have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka, hoi]
  have h0 := h.hoi0 _ ha
  have h1 := h.hoi1 _ ha
  have hs := h.site _ ha
  rw [eoi] at h0 h1 hs
  apply WP.spec_bind (hcast_usize oi h0)
  intro i hi'
  have hi : i.val = oi.val.toNat := by rw [← hi', Int.toNat_natCast]
  have ho : i.val < s.obs.val.length := by omega
  apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i (by simpa [alloc.vec.Vec.length] using ho))
  intro ob hob
  have eob : s.obs.val[oi.val.toNat]! = ob := by rw [← hi, U2rs.gb _ _ ho, hob]
  rw [eob] at hs
  split
  · rename_i hc
    have hc' : ob.cnt.val = 1 := by rw [hc]; simp
    have l56 : ob.site.val.length = 56 := ob.site.property
    apply WP.spec_mono (Array.index_usize_spec ob.site 0#usize (by scalar_tac))
    intro r hr
    right
    obtain ⟨t, a1, a2, a3⟩ := hs hc'
    refine ⟨t, a1, a2, ?_⟩
    have v0 : (0#usize).val = 0 := by simp
    rw [← a3, hr, U2rs.gb _ _ (by omega)]
    simp only [v0]
  · rw [WP.spec_ok]
    left
    decide

/-- the fields of the state that the tour bounds read are unchanged; the points are `P` -/
def Ready (s : Srch) (P : Array Std.I32 226#usize) (s' : Srch) : Prop :=
  ∃ n w scr, s' = { s with nwit := n, ws := w, scr := scr } ∧ scr.pts = P

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

/-- the two decisions of `tour_ok` pass on a state with the points `P` of the gap -/
theorem mst_ready (P : Array Std.I32 226#usize) (k : Nat) (τ : ℕ → ℕ) (np2 : Std.Usize) (r1 : Std.I32)
    (hk : np2.val = 2 + k) (hk224 : k ≤ 224)
    (hp : PtsOK { s with scr := { s.scr with pts := P } } np2.val)
    (g : GapPts { s with scr := { s.scr with pts := P } } w H T k τ)
    (hr1 : ((w.length - T - H : ℕ) : ℤ) ≤ r1.val) (s' : Srch) (h : Ready s P s') :
    u2rs.search.Search.mst_ok s' np2 r1 ⦃ r => r.1 = true ∧ Ready s P r.2 ⦄ := by
  obtain ⟨n, ws, scr, rfl, hP⟩ := h
  have hp' : PtsOK { s with nwit := n, ws := ws, scr := scr } np2.val := by
    intro a ha
    have := hp a ha
    simpa only [hP] using this
  have ept : pt { s with nwit := n, ws := ws, scr := scr } = pt { s with scr := { s.scr with pts := P } } := by
    funext a; unfold pt; dsimp only; rw [hP]
  have edp : dp { s with nwit := n, ws := ws, scr := scr } = dp { s with scr := { s.scr with pts := P } } := by
    funext a b; unfold dp; rw [ept]
  obtain ⟨par, sp, hw⟩ := gap_spans (s := { s with scr := { s.scr with pts := P } })
    ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩ g
  have e1 : np2.val - 1 = k + 1 := by omega
  apply WP.spec_mono (mst_ok_spec _ np2 r1 (by omega) (by omega) hp'
    ⟨par, by rw [e1]; exact sp, by rw [e1, edp]; exact le_trans hw hr1⟩)
  rintro r ⟨h1, key, inn, h2⟩
  exact ⟨h1, n, ws, { scr with key := key, inn := inn }, by rw [h2]; rfl, hP⟩

theorem hk_ready (P : Array Std.I32 226#usize) (k : Std.Usize) (τ : ℕ → ℕ) (nx r1 : Std.I32)
    (hk1 : 1 ≤ k.val) (hk8 : k.val ≤ 8) (hnx : nx.val = (Pv w H : Int))
    (hp : PtsOK { s with scr := { s.scr with pts := P } } (2 + k.val))
    (g : GapPts { s with scr := { s.scr with pts := P } } w H T k.val τ)
    (hr1 : ((w.length - T - H : ℕ) : ℤ) ≤ r1.val) (s' : Srch) (h : Ready s P s') :
    u2rs.search.Search.hk_len s' nx k ⦃ r => r.1.val ≤ r1.val ∧ Ready s P r.2 ⦄ := by
  obtain ⟨n, ws, scr, rfl, hP⟩ := h
  have hgap := hN.gap
  have hp' : PtsOK { s with nwit := n, ws := ws, scr := scr } (2 + k.val) := by
    intro a ha
    have := hp a ha
    simpa only [hP] using this
  have ept : pt { s with nwit := n, ws := ws, scr := scr } = pt { s with scr := { s.scr with pts := P } } := by
    funext a; unfold pt; dsimp only; rw [hP]
  have edp : dp { s with nwit := n, ws := ws, scr := scr } = dp { s with scr := { s.scr with pts := P } } := by
    funext a b; unfold dp; rw [ept]
  have nxb : 0 ≤ nx.val ∧ nx.val < 131072 := by
    have := hN.Pv_lt (m := H) (by omega)
    rw [hnx]; omega
  apply WP.spec_mono (hk_len_spec _ nx nxb hN.tl0 k hk1 hk8 hp')
  rintro r ⟨⟨t, ht⟩, hmin⟩
  refine ⟨?_, n, ws, { scr with dp := t }, by rw [ht]; rfl, hP⟩
  have nxn : nx.val.toNat = Pv w H := by rw [hnx]; simp
  have fr : ∀ i < k.val, FR { s with nwit := n, ws := ws, scr := scr } nx i =
      dp { s with scr := { s.scr with pts := P } } 0 (2 + i) := by
    intro i _
    unfold FR dp
    rw [ept, nxn, g.p0]
  obtain ⟨l, nd, mem, hl⟩ := gap_route (s := { s with scr := { s.scr with pts := P } })
    ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩ g hk1 _ fr
  have := hmin l nd mem
  have etl : s.tl.val.toNat = Pv w (w.length - T) := hN.tl_nat
  rw [edp, ept] at this
  change r.1.val ≤ _ + (L42.mdist _ s.tl.val.toNat : ℤ) at this
  rw [etl] at this
  omega

end

end U2rs.Travel
