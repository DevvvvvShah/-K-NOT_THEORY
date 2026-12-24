import U2rs.Proofs.Travel.TourMaths
import U2rs.Proofs.Main
import U2rs.Proofs.PSpec
import U2rs.Proofs.Travel.Tour.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Travel.Tour` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot
namespace U2rs
namespace Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩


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

/-- what `tour_ok` gives at the node: it passes, and changes only the witness, the scratch and a counter -/
def TourPost (s : Srch) (i1 : Nat) (r : Bool × Srch) : Prop :=
  r.1 = true ∧ ∃ n ws scr g, r.2 = { s with nwit := n, ws := ws, scr := scr, tour_giveup := g } ∧
    (n.val[i1]!).val ≤ 224 ∧ (∀ j < 58, j ≠ i1 → n.val[j]! = s.nwit.val[j]!) ∧ ws.val.length = s.ws.val.length

end Travel
end U2rs
