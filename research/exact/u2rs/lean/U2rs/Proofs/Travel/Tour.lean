import U2rs.Proofs.Travel.TourMaths
import U2rs.Proofs.Main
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
  ∃ w scr, s' = { s with ws := w, scr := scr } ∧ scr.pts = P ∧ w.val.length = s.ws.val.length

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
  obtain ⟨ws, scr, rfl, hP, hl⟩ := h
  have hp' : PtsOK { s with ws := ws, scr := scr } np2.val := by
    intro a ha
    have := hp a ha
    simpa only [hP] using this
  have ept : pt { s with ws := ws, scr := scr } = pt { s with scr := { s.scr with pts := P } } := by
    funext a; unfold pt; dsimp only; rw [hP]
  have edp : dp { s with ws := ws, scr := scr } = dp { s with scr := { s.scr with pts := P } } := by
    funext a b; unfold dp; rw [ept]
  obtain ⟨par, sp, hw⟩ := gap_spans (s := { s with scr := { s.scr with pts := P } })
    ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩ g
  have e1 : np2.val - 1 = k + 1 := by omega
  apply WP.spec_mono (mst_ok_spec _ np2 r1 (by omega) (by omega) hp'
    ⟨par, by rw [e1]; exact sp, by rw [e1, edp]; exact le_trans hw hr1⟩)
  rintro r ⟨h1, key, inn, h2⟩
  exact ⟨h1, ws, { scr with key := key, inn := inn }, by rw [h2]; rfl, hP, hl⟩

theorem hk_ready (P : Array Std.I32 226#usize) (k : Std.Usize) (τ : ℕ → ℕ) (nx r1 : Std.I32)
    (hk1 : 1 ≤ k.val) (hk8 : k.val ≤ 8) (hnx : nx.val = (Pv w H : Int))
    (hp : PtsOK { s with scr := { s.scr with pts := P } } (2 + k.val))
    (g : GapPts { s with scr := { s.scr with pts := P } } w H T k.val τ)
    (hr1 : ((w.length - T - H : ℕ) : ℤ) ≤ r1.val) (s' : Srch) (h : Ready s P s') :
    u2rs.search.Search.hk_len s' nx k ⦃ r => r.1.val ≤ r1.val ∧ Ready s P r.2 ⦄ := by
  obtain ⟨ws, scr, rfl, hP, hl⟩ := h
  have hgap := hN.gap
  have hp' : PtsOK { s with ws := ws, scr := scr } (2 + k.val) := by
    intro a ha
    have := hp a ha
    simpa only [hP] using this
  have ept : pt { s with ws := ws, scr := scr } = pt { s with scr := { s.scr with pts := P } } := by
    funext a; unfold pt; dsimp only; rw [hP]
  have edp : dp { s with ws := ws, scr := scr } = dp { s with scr := { s.scr with pts := P } } := by
    funext a b; unfold dp; rw [ept]
  have nxb : 0 ≤ nx.val ∧ nx.val < 131072 := by
    have := hN.Pv_lt (m := H) (by omega)
    rw [hnx]; omega
  apply WP.spec_mono (hk_len_spec { s with ws := ws, scr := scr } nx nxb hN.tl0 k hk1 hk8 hp')
  rintro r ⟨⟨t, ht⟩, hmin⟩
  refine ⟨?_, ws, { scr with dp := t }, by rw [ht]; rfl, hP, hl⟩
  have nxn : nx.val.toNat = Pv w H := by rw [hnx]; simp
  have fr : ∀ i < k.val, FR { s with ws := ws, scr := scr } nx i =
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

/-! ## The witness of `-hkw`: it only has to terminate without a failure -/

/-- a value that can be read as a point -/
def V (v : Std.I32) : Prop := 0 ≤ v.val ∧ v.val < 131072

/-- entry `q` of the witness row `i1` -/
def wsE (x : Srch) (i1 q : Nat) : Std.I32 := (x.ws.val[i1]!).val[q]!

/-- how many of the first `k` points are used -/
def nused (x : Srch) (k : Nat) : Nat := ((Finset.range k).filter fun i => x.scr.used.val[i]! = true).card

theorem nused_le (x : Srch) (k : Nat) : nused x k ≤ k := by
  unfold nused
  exact le_trans (Finset.card_filter_le _ _) (by rw [Finset.card_range])

theorem ws_row (x : Srch) (i1 : Std.Usize) (h : i1.val < x.ws.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice (Array Std.I32 224#usize)) x.ws i1 =
      ok (x.ws.val[i1.val]!) := by
  simp only [alloc.vec.Vec.index_slice_index]
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists
    (alloc.vec.Vec.index_usize_spec x.ws i1 (by simpa [alloc.vec.Vec.length] using h))
  rw [hr, e, ← U2rs.gb _ _ h]

theorem idx224 (a : Array Std.I32 224#usize) (i : Std.Usize) (h : i.val < 224) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 224 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec a i (by scalar_tac))
  rw [hr, e, ← U2rs.gb _ _ (by omega)]

theorem upd224 (a : Array Std.I32 224#usize) (i : Std.Usize) (v : Std.I32) (h : i.val < 224) :
    ∃ a', Array.update a i v = ok a' ∧ ∀ j < 224, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have la : a.val.length = 224 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec a i v (by scalar_tac))
  refine ⟨r, hr, fun j hj => ?_⟩
  rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]

/-- writing entry `q` of row `i1` -/
theorem ws_write (x : Srch) (i1 q : Std.Usize) (v : Std.I32) (h1 : i1.val < x.ws.val.length) (hq : q.val < 224) :
    ∃ (row row' : Array Std.I32 224#usize)
      (back : Array Std.I32 224#usize → alloc.vec.Vec (Array Std.I32 224#usize)),
      alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice (Array Std.I32 224#usize)) x.ws i1 =
        ok (row, back) ∧ Array.update row q v = ok row' ∧ (back row').val.length = x.ws.val.length ∧
      ∀ j < 224, ((back row').val[i1.val]!).val[j]! = if j = q.val then v else wsE x i1.val j := by
  simp only [alloc.vec.Vec.index_mut_slice_index]
  obtain ⟨⟨row, back⟩, e1, e2⟩ := wp_spec_to_exists
    (alloc.vec.Vec.index_mut_usize_spec x.ws i1 (by simpa [alloc.vec.Vec.length] using h1))
  change row = x.ws.val[i1.val] ∧ back = x.ws.set i1 at e2
  obtain ⟨er, eb⟩ := e2
  have er' : row = x.ws.val[i1.val]! := by rw [er, U2rs.gb _ _ h1]
  obtain ⟨row', u1, u2⟩ := upd224 row q v hq
  have ev : (back row').val = x.ws.val.set i1.val row' := by rw [eb]; simp
  refine ⟨row, row', back, e1, u1, by rw [ev, List.length_set], fun j hj => ?_⟩
  rw [ev, U2rs.gsetv _ _ _ _ h1, if_pos rfl, u2 j hj, er']
  rfl

theorem ws_set_spec (x : Srch) (i1 q : Std.Usize) (v : Std.I32) (h1 : i1.val < x.ws.val.length) (hq : q.val < 224) :
    ∃ W, u2rs.search.Search.ws_set x i1 q v = ok { x with ws := W } ∧ W.val.length = x.ws.val.length ∧
      ∀ j < 224, (W.val[i1.val]!).val[j]! = if j = q.val then v else wsE x i1.val j := by
  obtain ⟨row, row', back, e1, e2, e3, e4⟩ := ws_write x i1 q v h1 hq
  refine ⟨back row', ?_, e3, e4⟩
  unfold u2rs.search.Search.ws_set
  rw [e1, bind_ok]
  show (do
    let a1 ← Array.update row q v
    ok { x with ws := back a1 }) = _
  rw [e2]
  exact bind_ok row' (fun a1 => (ok { x with ws := back a1 } : Result Srch))

theorem ins_cost_spec (row : Array Std.I32 224#usize) (tl nx s2 : Std.I32) (m2 qq : Std.Usize)
    (htl : V tl) (hnx : V nx) (hs : V s2) (hm : m2.val < 224) (hq : qq.val ≤ m2.val)
    (hrow : ∀ q < m2.val, V (row.val[q]!)) :
    u2rs.search.Search.ins_cost row tl nx s2 m2 qq ⦃ _ => True ⦄ := by
  unfold u2rs.search.Search.ins_cost
  have md : ∀ a b : Std.I32, V a → V b → ∃ r, u2rs.cfg.mdist a b = ok r ∧ 0 ≤ r.val ∧ r.val ≤ 200 := by
    intro a b ha hb
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Geometry.mdist_spec a b ha hb)
    refine ⟨r, hr, ?_⟩
    have h1 : a.val.toNat < 131072 := by unfold V at ha; omega
    have h2 : b.val.toNat < 131072 := by unfold V at hb; omega
    rw [e]
    unfold L42.mdist L42.absd; split_ifs <;> omega
  refine WP.spec_bind (Pₘ := fun prev => V prev) ?_ ?_
  · split
    · rw [WP.spec_ok]; exact hnx
    · rename_i h
      have h0 : qq.val ≠ 0 := fun c => h (by scalar_tac)
      apply WP.spec_bind (Std.Usize.sub_spec (x := qq) (y := 1#usize) (by scalar_tac))
      intro i hi
      have hi' : i.val = qq.val - 1 := by scalar_tac
      rw [idx224 row i (by omega), WP.spec_ok]
      exact hrow _ (by omega)
  intro prev hprev
  refine WP.spec_bind (Pₘ := fun nxt => V nxt) ?_ ?_
  · split
    · rw [WP.spec_ok]; exact htl
    · rename_i h
      have : qq.val ≠ m2.val := fun c => h (by scalar_tac)
      rw [idx224 row qq (by omega), WP.spec_ok]
      exact hrow _ (by omega)
  intro nxt hnxt
  obtain ⟨a, ea, a0, a1⟩ := md prev s2 hprev hs
  obtain ⟨b, eb, b0, b1⟩ := md s2 nxt hs hnxt
  obtain ⟨c, ec, c0, c1⟩ := md prev nxt hprev hnxt
  rw [ea, bind_ok, eb, bind_ok]
  apply WP.spec_bind (add32 a b (by omega))
  intro d hd
  rw [ec, bind_ok]
  apply WP.spec_mono (IScalar.sub_spec (x := d) (y := c) (by scalar_tac) (by scalar_tac))
  intros; trivial

theorem best_pos_spec (row : Array Std.I32 224#usize) (tl nx s2 : Std.I32) (m2 : Std.Usize)
    (htl : V tl) (hnx : V nx) (hs : V s2) (hm : m2.val < 224) (hrow : ∀ q < m2.val, V (row.val[q]!)) :
    ∀ (n : Nat) (qq : Std.Usize) (bc : Std.I32) (bp : Std.Usize), m2.val + 1 - qq.val = n → bp.val ≤ m2.val →
      u2rs.search.Search.best_pos_from row tl nx s2 m2 qq bc bp ⦃ r => r.val ≤ m2.val ⦄ := by
  intro n
  induction n with
  | zero =>
    intro qq bc bp hn hbp
    rw [u2rs.search.Search.best_pos_from]
    have : qq > m2 := by scalar_tac
    rw [if_pos this, WP.spec_ok]; exact hbp
  | succ n ih =>
    intro qq bc bp hn hbp
    rw [u2rs.search.Search.best_pos_from]
    have hle : qq.val ≤ m2.val := by omega
    have : ¬ qq > m2 := by scalar_tac
    rw [if_neg this]
    apply WP.spec_bind (ins_cost_spec row tl nx s2 m2 qq htl hnx hs hm hle hrow)
    intro c _
    obtain ⟨q1, e1, v1⟩ := usize_succ qq (by omega)
    split
    · rw [e1, bind_ok]; exact ih q1 c qq (by omega) hle
    · rw [e1, bind_ok]; exact ih q1 bc bp (by omega) hbp

theorem insert_loop_spec (x : Srch) (i1 m2 bp : Std.Usize) (h1 : i1.val < x.ws.val.length)
    (hm : m2.val < 224) (hbp : bp.val ≤ m2.val) (hrow : ∀ q < m2.val, V (wsE x i1.val q)) :
    u2rs.search.Search.hkw_insert_loop x i1 bp m2 ⦃ r => (∃ W, r = { x with ws := W } ∧
      W.val.length = x.ws.val.length) ∧ ∀ q < m2.val + 1, q ≠ bp.val → V (wsE r i1.val q) ⦄ := by
  unfold u2rs.search.Search.hkw_insert_loop
  apply loop.spec_decr_nat (fun p => p.2.val)
    (fun p => bp.val ≤ p.2.val ∧ p.2.val ≤ m2.val ∧ (∃ W, p.1 = { x with ws := W } ∧
      W.val.length = x.ws.val.length) ∧ ∀ q < m2.val + 1, q ≠ p.2.val → V (wsE p.1 i1.val q))
  case hBody =>
    rintro ⟨y, qq⟩ ⟨b1, b2, ⟨W, hy, hlen⟩, hv⟩
    simp only at b1 b2 hy hv ⊢
    unfold u2rs.search.Search.hkw_insert_loop.body
    by_cases hlt : qq > bp
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have : qq.val = bp.val := by
        have : ¬ bp.val < qq.val := fun c => hlt (by scalar_tac)
        omega
      exact ⟨⟨W, hy, hlen⟩, fun q hq hne => hv q hq (by omega)⟩
    simp only [hlt, ite_true]
    have hlt' : bp.val < qq.val := by scalar_tac
    apply WP.spec_bind (Std.Usize.sub_spec (x := qq) (y := 1#usize) (by scalar_tac))
    intro i hi
    have hi' : i.val = qq.val - 1 := by scalar_tac
    have hy1 : i1.val < y.ws.val.length := by rw [hy]; show i1.val < W.val.length; omega
    have eg : u2rs.search.Search.ws_get y i1 i = ok (wsE y i1.val i.val) := by
      unfold u2rs.search.Search.ws_get
      rw [ws_row y i1 hy1, bind_ok, idx224 _ i (by omega)]
      rfl
    obtain ⟨W2, es, el, ee⟩ := ws_set_spec y i1 qq (wsE y i1.val i.val) hy1 (by omega)
    rw [eg, bind_ok, es, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, by omega, ⟨W2, by rw [hy], by rw [el, hy]; exact hlen⟩,
      fun q hq hne => ?_⟩, by omega⟩
    have ez : wsE { y with ws := W2 } i1.val q = if q = qq.val then wsE y i1.val i.val else wsE y i1.val q :=
      ee q (by omega)
    rw [ez]
    split
    · exact hv _ (by omega) (by omega)
    · rename_i hne'
      exact hv q hq hne'
  case hInv =>
    exact ⟨hbp, le_refl _, ⟨x.ws, rfl, rfl⟩, fun q hq hne => hrow q (by
      have : q ≠ m2.val := hne
      omega)⟩

/-- the state after `hkw_insert`: only the witness table changes and the row is made of points -/
theorem insert_spec (x : Srch) (i1 m2 : Std.Usize) (nx s2 : Std.I32) (h1 : i1.val < x.ws.val.length)
    (hm : m2.val < 224) (htl : V x.tl) (hnx : V nx) (hs : V s2) (hrow : ∀ q < m2.val, V (wsE x i1.val q)) :
    u2rs.search.Search.hkw_insert x i1 nx s2 m2 ⦃ r => ∃ W, r = { x with ws := W } ∧
      W.val.length = x.ws.val.length ∧ ∀ q < m2.val + 1, V (wsE r i1.val q) ⦄ := by
  unfold u2rs.search.Search.hkw_insert u2rs.search.Search.hkw_best_pos
  rw [ws_row x i1 h1, bind_ok]
  apply WP.spec_bind (best_pos_spec _ x.tl nx s2 m2 htl hnx hs hm hrow _ 0#usize 1048576#i32 0#usize rfl (by simp))
  intro bp hbp
  apply WP.spec_bind (insert_loop_spec x i1 m2 bp h1 hm hbp hrow)
  rintro y ⟨⟨W, hy, hlen⟩, hv⟩
  have hy1 : i1.val < y.ws.val.length := by rw [hy]; show i1.val < W.val.length; omega
  obtain ⟨W2, es, el, ee⟩ := ws_set_spec y i1 bp s2 hy1 (by omega)
  rw [es, WP.spec_ok]
  refine ⟨W2, by rw [hy], by rw [el, hy]; exact hlen, fun q hq => ?_⟩
  have ez : wsE { y with ws := W2 } i1.val q = if q = bp.val then s2 else wsE y i1.val q := ee q (by omega)
  rw [ez]
  split
  · exact hs
  · rename_i hne
    exact hv q hq hne

theorem cost_spec (x : Srch) (i1 m2 : Std.Usize) (nx : Std.I32) (h1 : i1.val < x.ws.val.length)
    (hm : m2.val ≤ 224) (htl : V x.tl) (hnx : V nx) (hrow : ∀ q < m2.val, V (wsE x i1.val q)) :
    u2rs.search.Search.hkw_cost x i1 nx m2 ⦃ _ => True ⦄ := by
  have md : ∀ a b : Std.I32, V a → V b → ∃ r, u2rs.cfg.mdist a b = ok r ∧ 0 ≤ r.val ∧ r.val ≤ 200 := by
    intro a b ha hb
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Geometry.mdist_spec a b ha hb)
    refine ⟨r, hr, ?_⟩
    have h1 : a.val.toNat < 131072 := by unfold V at ha; omega
    have h2 : b.val.toNat < 131072 := by unfold V at hb; omega
    rw [e]
    unfold L42.mdist L42.absd; split_ifs <;> omega
  have h0z : (0 : ℤ) ≤ (0#i32 : Std.I32).val ∧ (0#i32 : Std.I32).val ≤ 200 * (((0#usize).val : ℕ) : ℤ) := by
    have z : (0#i32 : Std.I32).val = 0 := rfl
    have v0 : (0#usize).val = 0 := by simp
    rw [z, v0]; omega
  unfold u2rs.search.Search.hkw_cost u2rs.search.Search.hkw_cost_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun p => m2.val - p.2.2.val)
    (fun p => p.2.2.val ≤ m2.val ∧ V p.2.1 ∧ 0 ≤ p.1.val ∧ p.1.val ≤ 200 * (p.2.2.val : ℤ))
    (post := fun r : Srch × Std.I32 × Std.I32 => r.1 = x ∧ V r.2.2 ∧ 0 ≤ r.2.1.val ∧ r.2.1.val ≤ 44800)
    _ (0#i32, nx, 0#usize) ?body ⟨by simp, hnx, h0z.1, h0z.2⟩)
  case body =>
    rintro ⟨cost, at_, qq⟩ ⟨hq, hat, c0, c1⟩
    simp only at hq hat c0 c1 ⊢
    unfold u2rs.search.Search.hkw_cost_loop.body
    by_cases hlt : qq < m2
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, hat, c0, by omega⟩
    simp only [hlt, ite_true]
    have hlt' : qq.val < m2.val := by scalar_tac
    rw [ws_row x i1 h1, bind_ok, idx224 _ qq (by omega), bind_ok]
    have vq := hrow qq.val hlt'
    obtain ⟨d, ed, d0, d1⟩ := md at_ _ hat vq
    have ed' : u2rs.cfg.mdist at_ ((x.ws.val[i1.val]!).val[qq.val]!) = ok d := ed
    rw [ed', bind_ok]
    apply WP.spec_bind (add32 cost d (by omega))
    intro c' hc'
    obtain ⟨q1, e1, v1⟩ := usize_succ qq (by omega)
    rw [bind_ok, e1, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, vq, by omega, by rw [hc', v1]; push_cast; omega⟩, by omega⟩
  rintro ⟨y, cost, at_⟩ ⟨hy, hat, c0, c1⟩
  dsimp only at hy hat c0 c1 ⊢
  rw [hy]
  obtain ⟨d, ed, d0, d1⟩ := md at_ x.tl hat htl
  show WP.spec (do
    let i ← u2rs.cfg.mdist at_ x.tl
    cost + i) (fun _ => True)
  rw [ed, bind_ok]
  apply WP.spec_mono (add32 cost d (by omega))
  intros; trivial

/-- what the witness loops keep: the state differs from `s` in `ws` and `scr`, the points are `P` -/
structure Wit (s : Srch) (P : Array Std.I32 226#usize) (n : Array Std.Usize 58#usize) (i1 : Nat) (x : Srch) :
    Prop where
  frame : ∃ w scr, x = { s with nwit := n, ws := w, scr := scr } ∧ scr.pts = P
  len : x.ws.val.length = s.ws.val.length

theorem take_spec (s : Srch) (P : Array Std.I32 226#usize) (n : Array Std.Usize 58#usize) (x : Srch)
    (i1 k m2 : Std.Usize) (sp : Std.I32) (h1 : i1.val < s.ws.val.length) (hk : k.val ≤ 224)
    (hx : Wit s P n i1.val x) (hP : ∀ i < k.val, V (P.val[2 + i]!))
    (hm : m2.val ≤ nused x k.val) (hrow : ∀ q < m2.val, V (wsE x i1.val q)) :
    u2rs.search.Search.hkw_take x i1 k sp m2 ⦃ r => Wit s P n i1.val r.2 ∧
      (if r.1 = true then m2.val + 1 ≤ nused r.2 k.val ∧ ∀ q < m2.val + 1, V (wsE r.2 i1.val q)
       else r.2 = x) ⦄ := by
  unfold u2rs.search.Search.hkw_take u2rs.search.Search.hkw_take_loop
  apply loop.spec_decr_nat (fun p => k.val - p.2.1.val)
    (fun p => p.2.1.val ≤ k.val ∧ Wit s P n i1.val p.1 ∧
      (if p.2.2 = true then m2.val + 1 ≤ nused p.1 k.val ∧ ∀ q < m2.val + 1, V (wsE p.1 i1.val q)
       else p.1 = x))
  · rintro ⟨y, i, found⟩ ⟨hi, hy, hf⟩
    simp only at hi hy hf ⊢
    unfold u2rs.search.Search.hkw_take_loop.body
    by_cases hlt : i < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨hy, hf⟩
    simp only [hlt, ite_true]
    have hi' : i.val < k.val := by scalar_tac
    cases found
    swap
    · simp only [ite_true, WP.spec_ok]
      exact ⟨hy, hf⟩
    simp only [Bool.false_eq_true, ite_false] at hf ⊢
    obtain ⟨q1, e1, v1⟩ := usize_succ i (by omega)
    have keep : (i.val + 1 ≤ k.val) := by omega
    rw [idx226 y.scr.used i (by omega), bind_ok]
    by_cases hu : y.scr.used.val[i.val]! = true
    · rw [if_pos hu, e1, bind_ok, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, hy, by simp only [Bool.false_eq_true, ite_false]; exact hf⟩, by omega⟩
    rw [if_neg hu]
    have h2u : (2#usize).val = 2 := by simp
    obtain ⟨i2, e2, v2⟩ := wp_spec_to_exists (addU 2#usize i (by omega))
    obtain ⟨wW, scr, ey, eP⟩ := hy.frame
    have epts : y.scr.pts = P := by rw [ey]; exact eP
    rw [e2, bind_ok, idx226 y.scr.pts i2 (by omega), bind_ok]
    have w2 : i2.val = 2 + i.val := by omega
    by_cases hsp : y.scr.pts.val[i2.val]! = sp
    swap
    · rw [if_neg hsp, e1, bind_ok, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, hy, by simp only [Bool.false_eq_true, ite_false]; exact hf⟩, by omega⟩
    rw [if_pos hsp]
    have hym : m2.val ≤ nused y k.val := by rw [hf]; exact hm
    have lt : nused y k.val < k.val := by
      have : (Finset.range k.val).filter (fun j => y.scr.used.val[j]! = true) ⊂ Finset.range k.val := by
        refine Finset.filter_ssubset.2 ⟨i.val, Finset.mem_range.2 hi', hu⟩
      have := Finset.card_lt_card this
      rwa [Finset.card_range] at this
    have vsp : V sp := by
      rw [← hsp, epts, w2]; exact hP _ hi'
    obtain ⟨u', eu, uv⟩ : ∃ u', Array.update y.scr.used i true = ok u' ∧
        ∀ j < 226, u'.val[j]! = if j = i.val then true else y.scr.used.val[j]! := by
      obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec y.scr.used i true (by scalar_tac))
      refine ⟨r, hr, fun j hj => ?_⟩
      rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by
        have := y.scr.used.property; scalar_tac)]
    have hy1 : i1.val < y.ws.val.length := by rw [hy.len]; exact h1
    obtain ⟨row, row', back, a1, a2, a3, a4⟩ := ws_write y i1 m2 sp hy1 (by omega)
    rw [eu, bind_ok]
    refine WP.spec_bind (Pₘ := fun p => p = (row, back)) (by rw [a1, WP.spec_ok]) ?_
    rintro ⟨r0, bk⟩ h0
    rw [(Prod.mk.inj h0).1, (Prod.mk.inj h0).2]
    refine WP.spec_bind (Pₘ := fun a => a = row') (by rw [a2, WP.spec_ok]) ?_
    intro a ha
    rw [ha]
    refine WP.spec_bind (Pₘ := fun a => a = q1) (by rw [e1, WP.spec_ok]) ?_
    intro a' ha'
    rw [ha', WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, ⟨⟨back row', { y.scr with used := u' }, by rw [ey], by
      show y.scr.pts = P; exact epts⟩, by show (back row').val.length = _; rw [a3]; exact hy.len⟩, ?_⟩, by omega⟩
    rw [if_pos rfl]
    constructor
    · have : nused y k.val + 1 ≤ nused { y with ws := back row', scr := { y.scr with used := u' } } k.val := by
        unfold nused
        have hni : i.val ∉ (Finset.range k.val).filter (fun j => y.scr.used.val[j]! = true) := by
          simp only [Finset.mem_filter, not_and]
          intro _; exact hu
        rw [← Finset.card_insert_of_notMem hni]
        apply Finset.card_le_card
        intro j hj
        rw [Finset.mem_insert, Finset.mem_filter, Finset.mem_range] at hj
        rw [Finset.mem_filter, Finset.mem_range]
        show j < k.val ∧ u'.val[j]! = true
        rcases hj with rfl | ⟨hj, e⟩
        · exact ⟨hi', by rw [uv _ (by omega), if_pos rfl]⟩
        · refine ⟨hj, ?_⟩
          rw [uv j (by omega)]
          split
          · rfl
          · exact e
      exact le_trans (Nat.add_le_add_right hym 1) this
    · intro q hq
      have ez : wsE { y with ws := back row', scr := { y.scr with used := u' } } i1.val q =
          if q = m2.val then sp else wsE y i1.val q := a4 q (by omega)
      rw [ez]
      split
      · exact vsp
      · have : wsE y i1.val q = wsE x i1.val q := by rw [hf]
        rw [this]; exact hrow q (by omega)
  · exact ⟨by simp, hx, by simp⟩

/-- the fields of a state and a count, in the order of the second witness loop -/
def tup (x : Srch) (m : Std.Usize) :=
  (x.c, x.allowed, x.occ, x.cinf, x.cobl, x.pb, x.lb, x.nh, x.nt, x.cnt, x.fa, x.la, x.obs, x.nobs, x.pend, x.npend, x.ws, x.nwit, x.tour_giveup, x.st, x.red, x.out, x.hd, x.tl, x.tst, x.zr4, x.rayidx, x.tk, x.crs, x.cmn, x.cmx, x.cdef, x.nlo, x.nhi, x.badl, x.runm, x.aot_l, x.occ_clean, x.dirs, x.pos, x.code, x.split_depth, x.replay_len, x.replay, x.collect_on, x.collected, x.gw, x.scr, m)

/-- the third witness loop: the unused points are inserted -/
theorem insert_all_spec (s : Srch) (P : Array Std.I32 226#usize) (n : Array Std.Usize 58#usize) (x : Srch)
    (i1 k m2 : Std.Usize) (nx : Std.I32) (h1 : i1.val < s.ws.val.length) (hk : k.val ≤ 224)
    (hx : Wit s P n i1.val x) (hP : ∀ i < k.val, V (P.val[2 + i]!)) (htl : V s.tl) (hnx : V nx)
    (hm : m2.val ≤ nused x k.val) (hrow : ∀ q < m2.val, V (wsE x i1.val q)) :
    u2rs.search.Search.tour_ok_loop3 x i1 nx k m2 0#usize ⦃ r => Wit s P n i1.val r.1 ∧ r.2.val ≤ k.val ∧
      ∀ q < r.2.val, V (wsE r.1 i1.val q) ⦄ := by
  have start : m2.val + ((Finset.Ico 0 k.val).filter fun j => ¬ x.scr.used.val[j]! = true).card ≤ k.val := by
    have := Finset.card_filter_add_card_filter_not (s := Finset.range k.val) (fun j => x.scr.used.val[j]! = true)
    rw [Finset.card_range] at this
    unfold nused at hm
    rw [← Finset.range_eq_Ico]
    omega
  unfold u2rs.search.Search.tour_ok_loop3
  apply loop.spec_decr_nat (fun p => k.val - p.2.2.val)
    (fun p => p.2.2.val ≤ k.val ∧ Wit s P n i1.val p.1 ∧
      p.2.1.val + ((Finset.Ico p.2.2.val k.val).filter fun j => ¬ p.1.scr.used.val[j]! = true).card ≤ k.val ∧
      ∀ q < p.2.1.val, V (wsE p.1 i1.val q))
  case hBody =>
    rintro ⟨y, m, i⟩ ⟨hi, hy, hc, hr⟩
    simp only at hi hy hc hr ⊢
    unfold u2rs.search.Search.tour_ok_loop3.body
    by_cases hlt : i < k
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨hy, by omega, hr⟩
    simp only [hlt, ite_true]
    have hi' : i.val < k.val := by scalar_tac
    obtain ⟨i', ei, vi⟩ := usize_succ i (by omega)
    have split : (Finset.Ico i.val k.val).filter (fun j => ¬ y.scr.used.val[j]! = true) =
        if y.scr.used.val[i.val]! = true then
          (Finset.Ico (i.val + 1) k.val).filter (fun j => ¬ y.scr.used.val[j]! = true)
        else insert i.val ((Finset.Ico (i.val + 1) k.val).filter (fun j => ¬ y.scr.used.val[j]! = true)) := by
      rw [← Finset.insert_Ico_add_one_left_eq_Ico hi', Finset.filter_insert]
      by_cases hu : y.scr.used.val[i.val]! = true <;> simp [hu]
    rw [split] at hc
    rw [idx226 y.scr.used i (by omega), bind_ok]
    by_cases hu : y.scr.used.val[i.val]! = true
    · rw [if_pos hu] at hc ⊢
      refine WP.spec_bind (Pₘ := fun pr => pr = (y, m)) (by rw [WP.spec_ok]) ?_
      rintro ⟨x1, x2⟩ hx'
      rw [(Prod.mk.inj hx').1, (Prod.mk.inj hx').2]
      refine WP.spec_bind (Pₘ := fun z => z = i') (by rw [ei, WP.spec_ok]) ?_
      intro z hz
      rw [hz, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, hy, by rw [vi]; exact hc, hr⟩, by omega⟩
    rw [if_neg hu] at hc ⊢
    rw [Finset.card_insert_of_notMem (by simp)] at hc
    have mk : m.val < k.val := by omega
    have h2u : (2#usize).val = 2 := by simp
    obtain ⟨i2, e2, v2⟩ := wp_spec_to_exists (addU 2#usize i (by omega))
    have w2 : i2.val = 2 + i.val := by omega
    obtain ⟨wW, scr, ey, eP, elen⟩ : ∃ wW scr, y = { s with nwit := n, ws := wW, scr := scr } ∧ scr.pts = P ∧
        wW.val.length = s.ws.val.length := by
      obtain ⟨wW, scr, ey, eP⟩ := hy.frame
      refine ⟨wW, scr, ey, eP, ?_⟩
      have := hy.len
      rw [ey] at this
      exact this
    have epts : y.scr.pts = P := by rw [ey]; exact eP
    have vs2 : V (P.val[i2.val]!) := by rw [w2]; exact hP _ hi'
    have hy1 : i1.val < y.ws.val.length := by rw [hy.len]; exact h1
    have ytl : V y.tl := by rw [ey]; exact htl
    obtain ⟨y', e3, W2, eq', elen2, hrow'⟩ := wp_spec_to_exists
      (insert_spec y i1 m nx (P.val[i2.val]!) hy1 (by omega) ytl hnx vs2 hr)
    obtain ⟨m', em, vm⟩ := usize_succ m (by omega)
    refine WP.spec_bind (Pₘ := fun pr => pr = (y', m')) (by
      rw [e2, bind_ok, idx226 y.scr.pts i2 (by omega), bind_ok, epts, e3, bind_ok, em, bind_ok, WP.spec_ok]) ?_
    rintro ⟨x1, x2⟩ hx'
    rw [(Prod.mk.inj hx').1, (Prod.mk.inj hx').2]
    refine WP.spec_bind (Pₘ := fun z => z = i') (by rw [ei, WP.spec_ok]) ?_
    intro z hz
    rw [hz, WP.spec_ok]
    dsimp only
    have wit' : Wit s P n i1.val y' := by
      refine ⟨⟨W2, scr, by rw [eq', ey], eP⟩, ?_⟩
      have : y'.ws = W2 := by rw [eq']
      rw [this, elen2]; exact hy.len
    have usd : y'.scr.used = y.scr.used := by rw [eq']
    refine ⟨⟨by omega, wit', ?_, fun q hq => hrow' q (by omega)⟩, by omega⟩
    rw [usd, vi, vm]; omega
  case hInv => exact ⟨by simp, hx, start, hrow⟩

theorem hcast_k (k : Std.Usize) (h : k.val ≤ 1000) :
    ∃ r : Std.I32, lift (UScalar.hcast .I32 k) = ok r ∧ r.val = k.val := by
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (UScalar.hcast_inBounds_spec .I32 k (by scalar_tac))
  exact ⟨r, hr, e⟩

theorem succ64 (x : Std.U64) (h : x.val < 2 ^ 63) : ∃ y, x + 1#u64 = ok y ∧ y.val = x.val + 1 := by
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.U64.add_spec (x := x) (y := 1#u64) (by scalar_tac))
  have h1 : (1#u64).val = 1 := by simp
  exact ⟨r, hr, by omega⟩

/-- partial correctness: every run that returns satisfies `Q` (the counter `tour_giveup` may overflow) -/
def PSpec {α : Type} (m : Result α) (Q : α → Prop) : Prop := ∀ r, m = ok r → Q r

theorem PSpec.ok {α : Type} {x : α} {Q : α → Prop} (h : Q x) : PSpec (Result.ok x) Q :=
  fun r e => by rw [← Aeneas.Std.Result.ok_injective e]; exact h

theorem PSpec.bind {α β : Type} {m : Result α} {f : α → Result β} {Q : β → Prop}
    (h : ∀ v, m = Result.ok v → PSpec (f v) Q) : PSpec (Aeneas.Std.bind m f) Q := by
  intro r e
  obtain ⟨v, hv, hf⟩ := U2rs.ok_bind_inv e
  exact h v hv r hf

theorem PSpec.bind_spec {α β : Type} {m : Result α} {f : α → Result β} {P : α → Prop} {Q : β → Prop}
    (hm : m ⦃ x => P x ⦄) (h : ∀ v, P v → PSpec (f v) Q) : PSpec (Aeneas.Std.bind m f) Q := by
  refine PSpec.bind (fun v hv => h v ?_)
  rw [hv, WP.spec_ok] at hm
  exact hm

/-- what `tour_ok` gives at the node: it passes, and changes only the witness, the scratch and a counter -/
def TourPost (s : Srch) (i1 : Nat) (r : Bool × Srch) : Prop :=
  r.1 = true ∧ ∃ n ws scr g, r.2 = { s with nwit := n, ws := ws, scr := scr, tour_giveup := g } ∧
    (n.val[i1]!).val ≤ 224 ∧ (∀ j < 58, j ≠ i1 → n.val[j]! = s.nwit.val[j]!) ∧ ws.val.length = s.ws.val.length

theorem tour_ok_spec (s : Srch) (w : List Nat) (H T : Nat) (hN : TNode s w H T) (i1 li nn : Std.Usize)
    (nx r1 : Std.I32) (h : TourOK s w H T li nn) (hnx : nx.val = (Pv w H : Int))
    (hr1 : ((w.length - T - H : ℕ) : ℤ) ≤ r1.val) (hhkk : s.c.hkk.val ≤ 8)
    (hi1 : 1 ≤ i1.val) (hi58 : i1.val < 58) (hws : i1.val < s.ws.val.length) :
    PSpec (u2rs.search.Search.tour_ok s i1 nx li nn r1) (TourPost s i1.val) := by
  have hgap := hN.gap
  have h48 := hN.len48
  have hnn := h.hnn
  have lnw : s.nwit.val.length = 58 := s.nwit.property
  have v0 : (0#usize).val = 0 := by simp
  have h2u : (2#usize).val = 2 := by simp
  have h3u : (3#usize).val = 3 := by simp
  have nxV : V nx := by
    have := hN.Pv_lt (m := H) (by omega)
    unfold V; rw [hnx]; omega
  have tlV : V s.tl := hN.tl0
  unfold u2rs.search.Search.tour_ok
  have upd58 : ∀ (n : Array Std.Usize 58#usize) (m : Std.Usize), ∃ n', Array.update n i1 m = ok n' ∧
      ∀ j < 58, n'.val[j]! = if j = i1.val then m else n.val[j]! := by
    intro n m
    have ln : n.val.length = 58 := n.property
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec n i1 m (by scalar_tac))
    refine ⟨r, hr, fun j hj => ?_⟩
    rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
  obtain ⟨a, ea, va⟩ := upd58 s.nwit 0#usize
  obtain ⟨p1, ep1, vp1⟩ := upd226 s.scr.pts 0#usize nx (by omega)
  obtain ⟨n1, en1, vn1⟩ := usize_succ 0#usize (by omega)
  have vn1' : n1.val = 1 := by omega
  obtain ⟨p2, ep2, vp2⟩ := upd226 p1 n1 s.tl (by omega)
  obtain ⟨n2, en2, vn2⟩ := usize_succ n1 (by omega)
  have vn2' : n2.val = 2 := by omega
  rw [ea, bind_ok, ep1, bind_ok, en1, bind_ok, ep2, bind_ok, en2, bind_ok]
  -- the points
  have p2_0 : p2.val[0]! = nx := by
    rw [vp2 0 (by omega), if_neg (by omega), vp1 0 (by omega), v0, if_pos rfl]
  have p2_1 : p2.val[1]! = s.tl := by rw [vp2 1 (by omega), if_pos vn1'.symm]
  unfold u2rs.search.Search.tour_ok_loop0
  refine PSpec.bind_spec (loop.spec_decr_nat (fun p => nn.val - p.2.2.val)
    (fun p => p.2.2.val ≤ nn.val ∧ 2 ≤ p.2.1.val ∧ p.2.1.val ≤ 2 + p.2.2.val ∧ p.1.val[0]! = nx ∧
      p.1.val[1]! = s.tl ∧ ∀ j, 2 ≤ j → j < p.2.1.val → ∃ t, H ≤ t ∧ t ≤ w.length - T ∧
        (p.1.val[j]!).val = (Pv w t : Int))
    (post := fun r : Array Std.I32 226#usize × Std.Usize => 2 ≤ r.2.val ∧ r.2.val ≤ 2 + nn.val ∧ r.1.val[0]! = nx ∧
      r.1.val[1]! = s.tl ∧ ∀ j, 2 ≤ j → j < r.2.val → ∃ t, H ≤ t ∧ t ≤ w.length - T ∧
        (r.1.val[j]!).val = (Pv w t : Int))
    _ (p2, n2, 0#usize) ?body0 ⟨by simp, le_of_eq vn2'.symm, by
      show n2.val ≤ 2 + (0#usize).val
      omega, p2_0, p2_1, fun j h1 h2 => by
      have h2' : j < n2.val := h2
      omega⟩) ?_
  case body0 =>
    rintro ⟨q, np, idx⟩ ⟨hi, n2le, nle, q0, q1, qs⟩
    simp only at hi n2le nle q0 q1 qs ⊢
    unfold u2rs.search.Search.tour_ok_loop0.body
    by_cases hlt : idx < nn
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have ev : idx.val = nn.val := by scalar_tac
      exact ⟨n2le, by omega, q0, q1, qs⟩
    simp only [hlt, ite_true]
    have hlt' : idx.val < nn.val := by scalar_tac
    refine WP.spec_bind (single_site_spec _ w H T li nn idx ?_ hlt') ?_
    · exact ⟨h.hli, h.hnn, h.hoi0, h.hoi1, h.site⟩
    intro s0 hs0
    obtain ⟨i', ei, vi⟩ := usize_succ idx (by omega)
    by_cases hge : s0 >= 0#i32
    swap
    · rw [if_neg hge]
      refine WP.spec_bind (Pₘ := fun pr => pr = (q, np)) (by rw [WP.spec_ok]) ?_
      rintro ⟨x1, x2⟩ hx
      rw [(Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
      refine WP.spec_bind (Pₘ := fun z => z = i') (by rw [ei, WP.spec_ok]) ?_
      intro z hz
      rw [hz, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, n2le, by omega, q0, q1, qs⟩, by omega⟩
    rw [if_pos hge]
    have hge' : 0 ≤ s0.val := by scalar_tac
    have vsite : ∃ t, H ≤ t ∧ t ≤ w.length - T ∧ s0.val = (Pv w t : Int) := by
      rcases hs0 with h | h
      · omega
      · exact h
    obtain ⟨q', eq', vq⟩ := upd226 q np s0 (by omega)
    obtain ⟨np', en, vnp⟩ := usize_succ np (by omega)
    refine WP.spec_bind (Pₘ := fun pr => pr = (q', np')) (by rw [eq', bind_ok, en, bind_ok, WP.spec_ok]) ?_
    rintro ⟨x1, x2⟩ hx
    rw [(Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
    refine WP.spec_bind (Pₘ := fun z => z = i') (by rw [ei, WP.spec_ok]) ?_
    intro z hz
    rw [hz, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, by omega, by omega, ?_, ?_, fun j h1 h2 => ?_⟩, by omega⟩
    · rw [vq 0 (by omega), if_neg (by omega)]; exact q0
    · rw [vq 1 (by omega), if_neg (by omega)]; exact q1
    · rw [vq j (by omega)]
      split
      · exact vsite
      · exact qs j h1 (by omega)
  rintro ⟨P, np22⟩ ⟨n2le, nle, P0, P1, Ps⟩
  dsimp only at n2le nle P0 P1 Ps
  show PSpec (ite (np22 <= 3#usize) _ _) _
  by_cases h3 : np22 <= 3#usize
  · rw [if_pos h3]
    refine PSpec.bind (fun g _ => PSpec.ok ?_)
    refine ⟨rfl, a, s.ws, { s.scr with pts := P }, g, rfl, ?_, fun j hj hne => ?_, rfl⟩
    · rw [va _ hi58, if_pos rfl]; omega
    · rw [va j hj, if_neg hne]
  rw [if_neg h3]
  have h3' : 3 < np22.val := by scalar_tac
  obtain ⟨k, ek, vk⟩ : ∃ k : Std.Usize, np22 - 2#usize = ok k ∧ k.val = np22.val - 2 := by
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.Usize.sub_spec (x := np22) (y := 2#usize) (by scalar_tac))
    exact ⟨r, hr, by scalar_tac⟩
  rw [ek, bind_ok]
  have k2 : 2 ≤ k.val := by omega
  have k224 : k.val ≤ 224 := by omega
  have np2k : np22.val = 2 + k.val := by omega
  -- the sites as vertices of the gap
  have hτ : ∀ j : ℕ, ∃ t, j < k.val → H ≤ t ∧ t ≤ w.length - T ∧ (P.val[2 + j]!).val = (Pv w t : Int) := by
    intro j
    by_cases hj : j < k.val
    · obtain ⟨t, ht⟩ := Ps (2 + j) (by omega) (by omega)
      exact ⟨t, fun _ => ht⟩
    · exact ⟨0, fun c => absurd c hj⟩
  choose τ hτ using hτ
  have PV : ∀ i < k.val, V (P.val[2 + i]!) := by
    intro i hi
    obtain ⟨_, t2, e⟩ := hτ i hi
    have := hN.Pv_lt (m := τ i) (by omega)
    unfold V; rw [e]; omega
  have gpts : GapPts { s with scr := { s.scr with pts := P } } w H T k.val τ := by
    refine ⟨?_, ?_, fun j hj => ?_⟩
    · show (P.val[0]!).val.toNat = _
      rw [P0, hnx]; simp
    · show (P.val[1]!).val.toNat = _
      rw [P1]; exact hN.tl_nat
    · obtain ⟨t1, t2, e⟩ := hτ j hj
      refine ⟨t1, t2, ?_⟩
      show (P.val[2 + j]!).val.toNat = _
      rw [e]; simp
  have pok : PtsOK { s with scr := { s.scr with pts := P } } np22.val := by
    intro j hj
    show 0 ≤ (P.val[j]!).val ∧ (P.val[j]!).val < 131072
    by_cases j0 : j = 0
    · rw [j0, P0]; exact nxV
    by_cases j1 : j = 1
    · rw [j1, P1]; exact tlV
    have := PV (j - 2) (by omega)
    rwa [show 2 + (j - 2) = j by omega] at this
  -- the two decisions, on a state with any witness lengths `n`
  have mstR : ∀ (n : Array Std.Usize 58#usize) (st : Srch), Ready { s with nwit := n } P st →
      u2rs.search.Search.mst_ok st np22 r1 ⦃ r => r.1 = true ∧ Ready { s with nwit := n } P r.2 ⦄ := by
    intro n st hst
    exact mst_ready (s := { s with nwit := n }) ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
      P k.val τ np22 r1 np2k k224 pok ⟨gpts.p0, gpts.p1, gpts.ps⟩ hr1 st hst
  have hkR : ∀ (n : Array Std.Usize 58#usize) (st : Srch), k.val ≤ 8 → Ready { s with nwit := n } P st →
      u2rs.search.Search.hk_len st nx k ⦃ r => r.1.val ≤ r1.val ∧ Ready { s with nwit := n } P r.2 ⦄ := by
    intro n st hk8 hst
    exact hk_ready (s := { s with nwit := n }) ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
      P k τ nx r1 (by omega) hk8 hnx (np2k ▸ pok) ⟨gpts.p0, gpts.p1, gpts.ps⟩ hr1 st hst
  obtain ⟨ck, eck, vck⟩ := hcast_k k (by omega)
  -- the end of every branch
  have done : ∀ (n : Array Std.Usize 58#usize) (st : Srch), Ready { s with nwit := n } P st →
      (n.val[i1.val]!).val ≤ 224 → (∀ j < 58, j ≠ i1.val → n.val[j]! = s.nwit.val[j]!) →
      ∀ g : Std.U64, TourPost s i1.val (true, { st with tour_giveup := g }) := by
    intro n st hst hn1 hn2 g
    obtain ⟨wS, scr, e, _, hlen⟩ := hst
    subst e
    exact ⟨rfl, n, wS, scr, g, rfl, hn1, hn2, hlen⟩
  have a_i1 : (a.val[i1.val]!).val ≤ 224 := by rw [va _ hi58, if_pos rfl]; omega
  have a_other : ∀ j < 58, j ≠ i1.val → a.val[j]! = s.nwit.val[j]! := fun j hj hne => by
    rw [va j hj, if_neg hne]
  have le_k : ck ≤ s.c.hkk → k.val ≤ 8 := by
    intro c
    have : ck.val ≤ s.c.hkk.val := c
    omega
  by_cases hkw : s.c.hkw = true
  swap
  · rw [if_neg hkw]
    try rw [if_neg hkw]
    rw [eck, bind_ok]
    have R : Ready { s with nwit := a } P { s with nwit := a, scr := { s.scr with pts := P } } :=
      ⟨s.ws, { s.scr with pts := P }, rfl, rfl, rfl⟩
    by_cases hc : ck ≤ s.c.hkk
    · rw [if_pos hc]
      refine PSpec.bind_spec (hkR a _ (le_k hc) R) ?_
      rintro ⟨i3, st1⟩ ⟨h1, h2⟩
      have h1' : ¬ i3 > r1 := by
        intro c
        have : r1.val < i3.val := c
        dsimp only at h1; omega
      show PSpec (ite (i3 > r1) _ _) _
      rw [if_neg h1']
      exact PSpec.bind (fun g _ => PSpec.ok (done a st1 h2 a_i1 a_other g))
    · rw [if_neg hc]
      refine PSpec.bind_spec (mstR a _ R) ?_
      rintro ⟨b, st1⟩ ⟨h1, h2⟩
      dsimp only at h1 h2
      show PSpec (ite (b = true) _ _) _
      rw [if_pos h1]
      exact PSpec.bind (fun g _ => PSpec.ok (done a st1 h2 a_i1 a_other g))
  rw [if_pos hkw]
  have l1 : u2rs.search.Search.tour_ok_loop1 s.scr.used k 0#usize ⦃ _ => True ⦄ := by
    unfold u2rs.search.Search.tour_ok_loop1
    apply loop.spec_decr_nat (fun p => k.val - p.2.val) (fun p => p.2.val ≤ k.val)
    case hBody =>
      rintro ⟨u, i⟩ hi
      simp only at hi ⊢
      unfold u2rs.search.Search.tour_ok_loop1.body
      by_cases hlt : i < k
      swap
      · simp only [hlt, ite_false, WP.spec_ok]
      simp only [hlt, ite_true]
      have hi' : i.val < k.val := hlt
      have lu : u.val.length = 226 := u.property
      obtain ⟨u', eu, _⟩ := wp_spec_to_exists (Array.update_spec u i false (show i.val < u.val.length by omega))
      obtain ⟨i', ei, vi⟩ := usize_succ i (by omega)
      rw [eu, bind_ok, ei, bind_ok, WP.spec_ok]
      dsimp only
      exact ⟨by omega, by omega⟩
    case hInv => simp
  refine PSpec.bind_spec l1 ?_
  intro a4 _
  set x0 : Srch := { s with nwit := a, scr := { s.scr with pts := P, used := a4 } } with hx0
  have wit0 : Wit s P a i1.val x0 := ⟨⟨s.ws, { s.scr with pts := P, used := a4 }, rfl, rfl⟩, rfl⟩
  obtain ⟨j1, ej1, vj1⟩ : ∃ j : Std.Usize, i1 - 1#usize = ok j ∧ j.val = i1.val - 1 := by
    have h1u : (1#usize).val = 1 := by simp
    obtain ⟨r, hr, e⟩ := wp_spec_to_exists
      (Std.Usize.sub_spec (x := i1) (y := 1#usize) (show (1#usize).val ≤ i1.val by omega))
    exact ⟨r, hr, by omega⟩
  have l2 : PSpec (u2rs.search.Search.tour_ok_loop2 x0 i1 k 0#usize 0#usize) (fun r => ∃ st m, r = tup st m ∧
      Wit s P a i1.val st ∧ m.val ≤ nused st k.val ∧ ∀ q < m.val, V (wsE st i1.val q)) := by
    intro res hres
    unfold u2rs.search.Search.tour_ok_loop2 at hres
    refine U2rs.Main.loop_ok_inv _
      (fun p => p.2.2.val ≤ 224 ∧ Wit s P a i1.val p.1 ∧ p.2.1.val ≤ nused p.1 k.val ∧
        ∀ q < p.2.1.val, V (wsE p.1 i1.val q))
      (fun r => ∃ st m, r = tup st m ∧ Wit s P a i1.val st ∧ m.val ≤ nused st k.val ∧
        ∀ q < m.val, V (wsE st i1.val q)) ?step _ res ⟨by simp, wit0, by simp, fun q hq => by simp at hq⟩ hres
    case step =>
      rintro ⟨y, m, t⟩ cf ⟨ht, hy, hm, hr⟩ hb
      simp only at ht hy hm hr hb
      unfold u2rs.search.Search.tour_ok_loop2.body at hb
      have yn : y.nwit = a := by
        obtain ⟨_, _, e, _⟩ := hy.frame; rw [e]
      have lj : j1.val < 58 := by omega
      obtain ⟨i2, ei2, vi2⟩ : ∃ i2, Array.index_usize y.nwit j1 = ok i2 ∧ i2 = a.val[j1.val]! := by
        have ln : a.val.length = 58 := a.property
        obtain ⟨r, hr', e⟩ := wp_spec_to_exists
          (Array.index_usize_spec a j1 (show j1.val < a.val.length by omega))
        exact ⟨r, by rw [yn]; exact hr', by rw [e, ← U2rs.gb _ _ (by omega)]⟩
      rw [ej1, bind_ok, ei2, bind_ok] at hb
      have jw : j1.val < y.ws.val.length := by rw [hy.len]; omega
      by_cases hlt : t < i2
      swap
      · rw [if_neg hlt] at hb
        rw [← Aeneas.Std.Result.ok_injective hb]
        exact ⟨y, m, rfl, hy, hm, hr⟩
      rw [if_pos hlt] at hb
      have hlt' : t.val < 224 := by
        by_contra hbig
        rw [ws_row y j1 jw, bind_ok] at hb
        have lr : (y.ws.val[j1.val]!).val.length = 224 := (y.ws.val[j1.val]!).property
        have hf : ∀ z, Array.index_usize (y.ws.val[j1.val]!) t ≠ ok z := by
          intro z hz
          exact hbig (by have := (U2rs.arr_index_inv hz).1; omega)
        obtain ⟨z, hz, -⟩ := U2rs.ok_bind_inv hb
        exact hf z hz
      have spec : WP.spec (ok cf : Result _) (fun cf => match cf with
          | .done r => ∃ st m, r = tup st m ∧ Wit s P a i1.val st ∧ m.val ≤ nused st k.val ∧
              ∀ q < m.val, V (wsE st i1.val q)
          | .cont p => p.2.2.val ≤ 224 ∧ Wit s P a i1.val p.1 ∧ p.2.1.val ≤ nused p.1 k.val ∧
              ∀ q < p.2.1.val, V (wsE p.1 i1.val q)) := by
        rw [← hb]
        obtain ⟨y', e3, wit', post⟩ := wp_spec_to_exists
          (take_spec s P a y i1 k m (wsE y j1.val t.val) hws k224 hy PV hm hr)
        have mk : m.val ≤ k.val := le_trans hm (nused_le _ _)
        obtain ⟨t', et, vt⟩ := usize_succ t (by omega)
        rw [ws_row y j1 jw, bind_ok, idx224 _ t hlt', bind_ok]
        have e3' : u2rs.search.Search.hkw_take y i1 k ((y.ws.val[j1.val]!).val[t.val]!) m = ok y' := e3
        rw [e3', bind_ok]
        obtain ⟨b, y2⟩ := y'
        dsimp only at wit' post
        have key : ∃ m', (if b = true then m + 1#usize else ok m) = ok m' ∧ m'.val ≤ nused y2 k.val ∧
            ∀ q < m'.val, V (wsE y2 i1.val q) := by
          cases b
          · simp only [Bool.false_eq_true, ite_false] at post
            exact ⟨m, rfl, by rw [post]; exact hm, by rw [post]; exact hr⟩
          · simp only [ite_true] at post ⊢
            obtain ⟨m', em, vm⟩ := usize_succ m (by omega)
            exact ⟨m', em, by omega, fun q hq => post.2 q (by omega)⟩
        obtain ⟨m', em, hm', hr'⟩ := key
        show WP.spec (do
          let m21 ← if b = true then m + 1#usize else ok m
          let a2 ← t + 1#usize
          ok (ControlFlow.cont (y2, m21, a2))) _
        rw [em, bind_ok, et, bind_ok, WP.spec_ok]
        dsimp only
        exact ⟨by omega, wit', hm', hr'⟩
      rw [WP.spec_ok] at spec
      cases cf <;> exact spec
  refine PSpec.bind (fun r hr0 => ?_)
  have l2r := l2 r hr0
  obtain ⟨st, m, hr, hwit', hm, hrow⟩ := l2r
  rw [hr]
  unfold tup
  have l3 := insert_all_spec s P a st i1 k m nx hws k224 hwit' PV tlV nxV hm hrow
  refine PSpec.bind_spec l3 ?_
  rintro ⟨y, m21⟩ ⟨wity, hm21, hry⟩
  dsimp only at wity hm21 hry
  have yw : i1.val < y.ws.val.length := by rw [wity.len]; exact hws
  obtain ⟨wW, scr, ey, eP⟩ := wity.frame
  have ytl : V y.tl := by rw [ey]; exact tlV
  have ylen : wW.val.length = s.ws.val.length := by
    have := wity.len; rw [ey] at this; exact this
  obtain ⟨cost, ecost, _⟩ := wp_spec_to_exists (cost_spec y i1 m21 nx yw (by omega) ytl nxV hry)
  have yn : y.nwit = a := by rw [ey]
  have ln : a.val.length = 58 := a.property
  obtain ⟨⟨old, back⟩, eb1, eb2⟩ := wp_spec_to_exists
    (Array.index_mut_usize_spec a i1 (show i1.val < a.val.length by omega))
  change old = a.val[i1.val] ∧ back = a.set i1 at eb2
  refine PSpec.bind_spec (P := fun c => c = cost) (by
    show WP.spec (u2rs.search.Search.hkw_cost y i1 nx m21) _
    rw [ecost, WP.spec_ok]) ?_
  intro c2 _
  refine PSpec.bind_spec (P := fun p => p = (old, back)) (by
    show WP.spec (Array.index_mut_usize y.nwit i1) _
    rw [yn, eb1, WP.spec_ok]) ?_
  rintro ⟨o2, bk⟩ hp
  rw [(Prod.mk.inj hp).2]
  obtain ⟨-, hback⟩ := eb2
  subst hback
  set n2 := a.set i1 m21 with hn2
  have vn : ∀ j < 58, n2.val[j]! = if j = i1.val then m21 else a.val[j]! := by
    intro j hj
    rw [hn2, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
  have n2_i1 : (n2.val[i1.val]!).val ≤ 224 := by rw [vn _ hi58, if_pos rfl]; omega
  have n2_other : ∀ j < 58, j ≠ i1.val → n2.val[j]! = s.nwit.val[j]! := fun j hj hne => by
    rw [vn j hj, if_neg hne]; exact a_other j hj hne
  have R : Ready { s with nwit := n2 } P { y with nwit := n2 } :=
    ⟨wW, scr, by rw [ey], eP, ylen⟩
  have yc : y.c = s.c := by rw [ey]
  have ytg : y.tour_giveup = s.tour_giveup := by rw [ey]
  have fin : ∀ st : Srch, Ready { s with nwit := n2 } P st →
      PSpec (do
        let i12 ← st.tour_giveup + 1#u64
        ok (true, { st with tour_giveup := i12 })) (TourPost s i1.val) := by
    intro st hst
    exact PSpec.bind (fun g _ => PSpec.ok (done n2 st hst n2_i1 n2_other g))
  show PSpec (ite (c2 ≤ r1) _ _) _
  by_cases hcost : c2 ≤ r1
  · rw [if_pos hcost]
    exact fin { y with nwit := n2 } R
  rw [if_neg hcost]
  have yhkw : y.c.hkw = true := by rw [yc]; exact hkw
  rw [if_pos yhkw, eck, bind_ok]
  have yhkk : y.c.hkk = s.c.hkk := by rw [yc]
  by_cases hc : ck ≤ s.c.hkk
  · rw [if_pos (show ck ≤ y.c.hkk by rw [yhkk]; exact hc)]
    refine PSpec.bind_spec (mstR n2 _ R) ?_
    rintro ⟨b, st1⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    show PSpec (ite (b = true) _ _) _
    rw [if_pos h1]
    have c1 : st1.c = s.c := by
      obtain ⟨_, _, e, _⟩ := h2; rw [e]
    rw [bind_ok, if_pos (show ck ≤ st1.c.hkk by rw [c1]; exact hc)]
    refine PSpec.bind_spec (hkR n2 st1 (le_k hc) h2) ?_
    rintro ⟨i3, st2⟩ ⟨h3, h4⟩
    dsimp only at h3 h4
    have h3' : ¬ i3 > r1 := by
      intro c
      have : r1.val < i3.val := c
      omega
    show PSpec (ite (i3 > r1) _ _) _
    rw [if_neg h3']
    exact fin st2 h4
  · rw [if_neg (show ¬ ck ≤ y.c.hkk by rw [yhkk]; exact hc)]
    rw [bind_ok, if_neg (show ¬ ck ≤ y.c.hkk by rw [yhkk]; exact hc)]
    refine PSpec.bind_spec (mstR n2 _ R) ?_
    rintro ⟨b, st1⟩ ⟨h1, h2⟩
    dsimp only at h1 h2
    show PSpec (ite (b = true) _ _) _
    rw [if_pos h1]
    exact fin st1 h2

end U2rs.Travel
