import U2rs.Proofs.Travel.TourMaths
import U2rs.Proofs.Main
import U2rs.Proofs.PSpec
import U2rs.Proofs.Travel.Tour.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Travel.Tour` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot
namespace U2rs
namespace Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩


theorem tour_ok_spec (s : Srch) (w : List Nat) (H T : Nat) (hN : TNode s w H T) (i1 li nn : Std.Usize)
    (nx r1 : Std.I32) (h : TourOK s w H T li nn) (hnx : nx.val = (Pv w H : Int))
    (hr1 : ((w.length - T - H : ℕ) : ℤ) ≤ r1.val) (hhkk : s.c.hkk.val ≤ 8)
    (hi1 : 1 ≤ i1.val) (hi58 : i1.val < 58) (hws : i1.val < s.ws.val.length) :
    PSpec (u2rs.search.Search.tour_ok s i1 nx li nn r1) (TourPost s i1.val) := by
  have hgap := hN.gap
  have h48 := hN.lenMax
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
    exact mst_ready (s := { s with nwit := n }) ⟨hN.surv, hN.lenMax, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
      P k.val τ np22 r1 np2k k224 pok ⟨gpts.p0, gpts.p1, gpts.ps⟩ hr1 st hst
  have hkR : ∀ (n : Array Std.Usize 58#usize) (st : Srch), k.val ≤ 8 → Ready { s with nwit := n } P st →
      u2rs.search.Search.hk_len st nx k ⦃ r => r.1.val ≤ r1.val ∧ Ready { s with nwit := n } P r.2 ⦄ := by
    intro n st hk8 hst
    exact hk_ready (s := { s with nwit := n }) ⟨hN.surv, hN.lenMax, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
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

end Travel
end U2rs
