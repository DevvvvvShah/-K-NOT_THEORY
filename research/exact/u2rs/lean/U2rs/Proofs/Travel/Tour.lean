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
  apply WP.spec_mono (hk_len_spec { s with nwit := n, ws := ws, scr := scr } nx nxb hN.tl0 k hk1 hk8 hp')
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

end U2rs.Travel
