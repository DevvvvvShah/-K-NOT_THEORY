import U2rs.Proofs.Travel.Plane
/-! # `aot_ok` with `-aotc` and `-aotp` never cuts the node of a representative word -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

theorem add32 (x y : Std.I32) (h : -100000 ≤ x.val + y.val ∧ x.val + y.val ≤ 100000) :
    x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  IScalar.add_spec (x := x) (y := y) (by scalar_tac) (by scalar_tac)

theorem addU (x y : Std.Usize) (h : x.val + y.val ≤ 100000) : x + y ⦃ z => z.val = x.val + y.val ⦄ :=
  Std.Usize.add_spec (x := x) (y := y) (by scalar_tac)

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

theorem i32_of_bool (b : Bool) : ∀ x : Std.I32, x = IScalar.cast_fromBool .I32 b → x.val = if b then 1 else 0 := by
  intro x hx; subst hx; cases b <;> rfl

/-- **`plane_route_need` is at most the gap letters of the axis.** -/
theorem plane_route_need_spec (q : Std.Usize) (c0 ct lo hi : Std.I32) (hq : q.val < 3)
    (hps : PlaneState s w H T q.val)
    (h0 : c0.val = crd q.val (vtx w H)) (ht : ct.val = crd q.val (vtx w (w.length - T)))
    (hlo : GapLevel w H T q.val lo.val) (hhi : GapLevel w H T q.val hi.val) :
    u2rs.search.Search.plane_route_need s q c0 ct lo hi ⦃ r => r.val ≤ gq w H T q.val ⦄ := by
  have hgap := hN.gap
  unfold u2rs.search.Search.plane_route_need
  apply WP.spec_bind (imin_spec lo c0)
  intro l hl
  apply WP.spec_bind (imax_spec hi c0)
  intro h hh
  have gc0 : GapLevel w H T q.val c0.val := by rw [h0]; exact ⟨H, le_refl _, by omega, rfl⟩
  have gl : GapLevel w H T q.val l.val := by
    rw [hl]
    rcases le_total lo.val c0.val with e | e
    · rw [min_eq_left e]; exact hlo
    · rw [min_eq_right e]; exact gc0
  have gh : GapLevel w H T q.val h.val := by
    rw [hh]
    rcases le_total hi.val c0.val with e | e
    · rw [max_eq_right e]; exact gc0
    · rw [max_eq_left e]; exact hhi
  have lb := hN.gapLevel_bnd hq gl
  have hb := hN.gapLevel_bnd hq gh
  have c0b := hN.gapLevel_bnd hq gc0
  have ctb := hN.crd_bnd (t := w.length - T) (by omega) hq
  rw [← ht] at ctb
  have lq : q.val < s.cmn.val.length := by
    have : s.cmn.val.length = 3 := s.cmn.property
    omega
  have get : ∀ (a : Array Std.I32 3#usize), ∃ v, Array.index_usize a q = ok v ∧ v = a.val[q.val]! := by
    intro a
    have la : a.val.length = 3 := a.property
    obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec a q (by scalar_tac))
    exact ⟨r, hr, by rw [e', ← U2rs.gb _ _ (by omega)]⟩
  obtain ⟨i, ei, hi0⟩ := get s.cmn
  obtain ⟨i1, ei1, hi1⟩ := get s.nlo
  obtain ⟨i2, ei2, hi2⟩ := get s.cmx
  obtain ⟨i3, ei3, hi3⟩ := get s.nhi
  rw [ei, bind_ok, ei1, bind_ok]
  apply WP.spec_bind (imin_spec i i1)
  intro mn hmn
  rw [ei2, bind_ok, ei3, bind_ok]
  apply WP.spec_bind (imax_spec i2 i3)
  intro mx hmx
  have emn : mn.val = mnS s q.val := by rw [hmn, hi0, hi1]; rfl
  have emx : mx.val = mxS s q.val := by rw [hmx, hi2, hi3]; rfl
  have mnl := hps.mn_lo
  have mnh := hps.mn_hi
  have mxl := hps.mx_lo
  have mxh := hps.mx_hi
  apply WP.spec_bind (imin_spec l mn)
  intro a ha
  apply WP.spec_bind (imax_spec h mx)
  intro b hb'
  have al : -32 ≤ a.val := by omega
  have bh : b.val ≤ 31 := by omega
  -- the two ends of the route
  obtain ⟨tl, a1, a2, el⟩ := gl
  obtain ⟨th, b1, b2, eh⟩ := gh
  have g1 := Gw_step hN.surv.1 hq
  have eG : ∀ t, t ≤ w.length → Gw w q.val t = crd q.val (vtx w t) := fun t h => Gw_eq hN.surv.1 h
  have eM : H + (w.length - T - H) = w.length - T := by omega
  -- which of the two sums is bounded
  set G := Gw w q.val with hG
  have eH : G H = c0.val := by rw [eG H (by omega), h0]
  have eT : G (w.length - T) = ct.val := by rw [eG _ (by omega), ht]
  have etl : G tl = l.val := by rw [eG _ (by omega), el]
  have eth : G th = h.val := by rw [eG _ (by omega), eh]
  have leg : ∀ p : Int,
      (tl ≤ th → routeCr p c0.val l.val h.val ct.val ≤ (crS G p H (w.length - T - H) : Int)) ∧
      (th ≤ tl → routeCr p c0.val h.val l.val ct.val ≤ (crS G p H (w.length - T - H) : Int)) := by
    intro p
    constructor
    · intro e
      have := routeCr_le g1 p a1 e b2
      rwa [eH, eT, etl, eth] at this
    · intro e
      have := routeCr_le g1 p b1 e a2
      rwa [eH, eT, etl, eth] at this
  unfold u2rs.search.Search.plane_route_need_loop
  set S : Nat → Int := fun k => L42.sumI (fun j => (crS G (a.val + (j : Int)) H (w.length - T - H) : Int)) k with hS
  apply WP.spec_bind (loop.spec_decr_nat (fun p => (b.val - p.2.2.val).toNat)
    (fun p => a.val ≤ p.2.2.val ∧ p.2.2.val ≤ max a.val b.val ∧
      0 ≤ p.1.val ∧ p.1.val ≤ 8 * (p.2.2.val - a.val) ∧
      0 ≤ p.2.1.val ∧ p.2.1.val ≤ 8 * (p.2.2.val - a.val) ∧
      (tl ≤ th → p.1.val ≤ S (p.2.2.val - a.val).toNat) ∧
      (th ≤ tl → p.2.1.val ≤ S (p.2.2.val - a.val).toNat))
    (post := fun r : Std.I32 × Std.I32 => (tl ≤ th → r.1.val ≤ S (b.val - a.val).toNat) ∧
      (th ≤ tl → r.2.val ≤ S (b.val - a.val).toNat))
    _ (0#i32, 0#i32, a) ?body ?init)
  case init =>
    simp [hS, L42.sumI]
  case body =>
    rintro ⟨tot0, tot1, p⟩ ⟨p1, p2, t00, t08, t10, t18, s0, s1⟩
    simp only at p1 p2 t00 t08 t10 t18 s0 s1 ⊢
    unfold u2rs.search.Search.plane_route_need_loop.body
    by_cases hlt : p < b
    · simp only [hlt, ite_true]
      have hpb : p.val < b.val := by scalar_tac
      refine WP.spec_bind (owed_plane_spec hN q p mn mx hq hps emn emx) ?_
      intro ow how
      have owb := owedR_le hN hq hps p.val
      rw [← emn, ← emx, ← how, ← hG] at owb
      have bit : ∀ x : Bool, ∃ v : Std.I32, lift (IScalar.cast_fromBool .I32 x) = ok v ∧
          v.val = if x then 1 else 0 := by
        intro x
        exact ⟨_, rfl, i32_of_bool hN x _ rfl⟩
      have bit1 : ∀ x : Bool, (0 : Int) ≤ (if x then 1 else 0) ∧ (if x then (1:Int) else 0) ≤ 1 := by
        intro x; cases x <;> simp
      -- one route: three comparisons
      have tri : ∀ (x y z : Bool), ∃ v1 v2 v3 i13 r : Std.I32,
          lift (IScalar.cast_fromBool .I32 x) = ok v1 ∧ lift (IScalar.cast_fromBool .I32 y) = ok v2 ∧
          v1 + v2 = ok i13 ∧ lift (IScalar.cast_fromBool .I32 z) = ok v3 ∧ i13 + v3 = ok r ∧
          r.val = (if x then 1 else 0) + (if y then 1 else 0) + (if z then 1 else 0) := by
        intro x y z
        obtain ⟨v1, e1, h1⟩ := bit x
        obtain ⟨v2, e2, h2⟩ := bit y
        obtain ⟨v3, e3, h3⟩ := bit z
        have b1' := bit1 x
        have b2' := bit1 y
        have b3' := bit1 z
        rw [← h1] at b1'
        rw [← h2] at b2'
        rw [← h3] at b3'
        obtain ⟨i13, e4, h13⟩ := wp_spec_to_exists
          (IScalar.add_spec (x := v1) (y := v2) (by scalar_tac) (by scalar_tac))
        obtain ⟨r, e5, hr⟩ := wp_spec_to_exists
          (IScalar.add_spec (x := i13) (y := v3) (by scalar_tac) (by scalar_tac))
        exact ⟨v1, v2, v3, i13, r, e1, e2, e4, e3, e5, by omega⟩
      obtain ⟨u1, u2, u3, u4, r0, f1, f2, f3, f4, f5, hr0⟩ :=
        tri (decide (c0 ≤ p) != decide (l ≤ p)) (decide (l ≤ p) != decide (h ≤ p))
          (decide (h ≤ p) != decide (ct ≤ p))
      obtain ⟨w1, w2, w3, w4, r1, g1', g2, g3, g4, g5, hr1⟩ :=
        tri (decide (c0 ≤ p) != decide (h ≤ p)) (decide (h ≤ p) != decide (l ≤ p))
          (decide (l ≤ p) != decide (ct ≤ p))
      rw [f1, bind_ok, f2, bind_ok, f3, bind_ok, f4, bind_ok, f5, bind_ok, g1', bind_ok, g2, bind_ok, g3, bind_ok,
        g4, bind_ok, g5, bind_ok]
      clear f1 f2 f3 f4 f5 g1' g2 g3 g4 g5 tri bit
      have leg0 := leg p.val
      have e0 : (tl ≤ th → r0.val ≤ (crS G p.val H (w.length - T - H) : Int)) := by
        intro e
        refine le_trans (le_of_eq ?_) ((leg0.1) e)
        rw [hr0]
        have e1 : decide (c0 ≤ p) = decide (c0.val ≤ p.val) := by congr 1
        have e2 : decide (l ≤ p) = decide (l.val ≤ p.val) := by congr 1
        have e3 : decide (h ≤ p) = decide (h.val ≤ p.val) := by congr 1
        have e4 : decide (ct ≤ p) = decide (ct.val ≤ p.val) := by congr 1
        rw [e1, e2, e3, e4]
        unfold routeCr swc
        by_cases u : c0.val ≤ p.val <;> by_cases v : l.val ≤ p.val <;> by_cases x : h.val ≤ p.val <;>
          by_cases y : ct.val ≤ p.val <;> simp [u, v, x, y]
      have e1' : (th ≤ tl → r1.val ≤ (crS G p.val H (w.length - T - H) : Int)) := by
        intro e
        refine le_trans (le_of_eq ?_) ((leg0.2) e)
        rw [hr1]
        have e1 : decide (c0 ≤ p) = decide (c0.val ≤ p.val) := by congr 1
        have e2 : decide (l ≤ p) = decide (l.val ≤ p.val) := by congr 1
        have e3 : decide (h ≤ p) = decide (h.val ≤ p.val) := by congr 1
        have e4 : decide (ct ≤ p) = decide (ct.val ≤ p.val) := by congr 1
        rw [e1, e2, e3, e4]
        unfold routeCr swc
        by_cases u : c0.val ≤ p.val <;> by_cases v : l.val ≤ p.val <;> by_cases x : h.val ≤ p.val <;>
          by_cases y : ct.val ≤ p.val <;> simp [u, v, x, y]
      have r0b : 0 ≤ r0.val ∧ r0.val ≤ 3 := by
        have a1' := bit1 (decide (c0 ≤ p) != decide (l ≤ p))
        have a2' := bit1 (decide (l ≤ p) != decide (h ≤ p))
        have a3' := bit1 (decide (h ≤ p) != decide (ct ≤ p))
        omega
      have r1b : 0 ≤ r1.val ∧ r1.val ≤ 3 := by
        have a1' := bit1 (decide (c0 ≤ p) != decide (h ≤ p))
        have a2' := bit1 (decide (h ≤ p) != decide (l ≤ p))
        have a3' := bit1 (decide (l ≤ p) != decide (ct ≤ p))
        omega
      clear hr0 hr1 leg leg0 bit1 how
      have pa : p.val - a.val ≤ 63 := by omega
      apply WP.spec_bind (imax_spec r0 ow)
      intro i19 h19
      apply WP.spec_bind (IScalar.add_spec (x := tot0) (y := i19) (by scalar_tac) (by scalar_tac))
      intro tot01 h01
      apply WP.spec_bind (imax_spec r1 ow)
      intro i20 h20
      apply WP.spec_bind (IScalar.add_spec (x := tot1) (y := i20) (by scalar_tac) (by scalar_tac))
      intro tot11 h11
      apply WP.spec_bind (IScalar.add_spec (x := p) (y := 1#i32) (by scalar_tac) (by scalar_tac))
      intro p' hp'
      rw [WP.spec_ok]
      dsimp only
      have e1v : (1#i32 : Std.I32).val = 1 := rfl
      have hk : (p'.val - a.val).toNat = (p.val - a.val).toNat + 1 := by omega
      have hak : a.val + ((p.val - a.val).toNat : Int) = p.val := by omega
      have hSk : S (p'.val - a.val).toNat =
          S (p.val - a.val).toNat + (crS G p.val H (w.length - T - H) : Int) := by
        rw [hk]; simp only [hS, L42.sumI, hak]
      refine ⟨⟨by omega, by omega, by omega, by omega, by omega, by omega, ?_, ?_⟩, by omega⟩
      · intro e
        have := s0 e
        have := e0 e
        have := owb.2.2
        omega
      · intro e
        have := s1 e
        have := e1' e
        have := owb.2.2
        omega
    · simp only [hlt, ite_false, WP.spec_ok]
      have hpb : b.val ≤ p.val := by scalar_tac
      have e : (p.val - a.val).toNat = (b.val - a.val).toNat := by omega
      rw [e] at s0 s1
      exact ⟨s0, s1⟩
  rintro ⟨tot0, tot1⟩ ⟨s0, s1⟩
  dsimp only at s0 s1 ⊢
  have hsum := sum_crS_le G a.val (b.val - a.val).toNat H (w.length - T - H)
  rw [hG, hN.tv_gap hq] at hsum
  rw [← hG] at hsum
  apply WP.spec_mono (imin_spec tot0 tot1)
  intro r hr
  rcases Nat.le_total tl th with e | e
  · have := s0 e
    simp only [hS] at this
    omega
  · have := s1 e
    simp only [hS] at this
    omega

/-- what `need3` from the head end has to give -/
def Need3Post (s : Srch) (w : List Nat) (H T : Nat)
    (r : (Array Std.I32 3#usize × Array Std.I32 3#usize × Array Std.I32 3#usize) × Srch) : Prop :=
  (∃ d, r.2 = { s with scr := d }) ∧ Corners w H T r.1.2.1 r.1.2.2 ∧
    ∀ q < 3, 0 ≤ (r.1.1.val[q]!).val ∧ (r.1.1.val[q]!).val ≤ gq w H T q

/-- the last part of `aot_ok`: the rounded bounds and the sorted test, whatever `need3` did to the scratch -/
theorem aot_ok_of_need3 (li nn : Std.Usize)
    (hneed : u2rs.search.Search.need3 s s.hd li nn ⦃ r => Need3Post s w H T r ⦄)
    (hcdef : s.c.aotc = true → ∀ q < 3, (s.cdef.val[q]!).val ≤ gq w H T q)
    (hplane : s.c.aotp = true → s.c.prime = true → ∀ q < 3, PlaneState s w H T q) :
    u2rs.search.Search.aot_ok s li nn ⦃ r => r.1 = true ∧
      ∃ d l, r.2 = { s with scr := d, aot_l := l } ⦄ := by
  have hgap := hN.gap
  have h48 := hN.len48
  have hhd := hN.hd0
  have htl := hN.tl0
  unfold u2rs.search.Search.aot_ok
  apply WP.spec_bind hneed
  rintro ⟨⟨tq, lo, hi⟩, s1⟩ ⟨⟨d, hs1⟩, hcor, htq⟩
  dsimp only at hs1 hcor htq ⊢
  -- only the scratch differs
  have hN1 : TNode s1 w H T := by
    subst hs1; exact ⟨hN.surv, hN.len48, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
  unfold u2rs.search.Search.aot_ok_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun p => 3 - p.2.val)
      (fun p => p.2.val ≤ 3 ∧ ∀ j < p.2.val,
        0 ≤ (p.1.val[j]!).val ∧ (p.1.val[j]!).val ≤ (countAxis j w : Int))
      (post := fun r : Srch × Array Std.I32 3#usize => r.1 = s1 ∧
        ∀ j < 3, 0 ≤ (r.2.val[j]!).val ∧ (r.2.val[j]!).val ≤ (countAxis j w : Int))
      _ (Array.repeat 3#usize 0#i32, 0#usize) ?body ⟨by simp, fun j hj => by simp at hj⟩)
  case body =>
    rintro ⟨l3, q⟩ ⟨hq3, hinv⟩
    simp only at hq3 hinv ⊢
    unfold u2rs.search.Search.aot_ok_loop.body
    by_cases hlt : q < 3#usize
    swap
    · have hq_eq : q.val = 3 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, fun j hj => hinv j (by omega)⟩
    simp only [hlt, ite_true]
    have hq : q.val < 3 := by scalar_tac
    have hqi : (UScalar.hcast IScalarTy.I32 q).val = (q.val : Int) := usize_hcast_i32_val q hq
    simp only [lift, bind_ok]
    refine WP.spec_bind (coord_spec _ s1.hd (by omega) (by omega) hN1.hd0.1 hN1.hd0.2) ?_
    intro c0 hc0'
    refine WP.spec_bind (coord_spec _ s1.tl (by omega) (by omega) hN1.tl0.1 hN1.tl0.2) ?_
    intro ct hct'
    have hqn : (UScalar.hcast IScalarTy.I32 q).val.toNat = q.val := by rw [hqi]; simp
    rw [hqn, hN1.hd_nat, hN1.axCoord_Pv (by omega : H ≤ w.length) hq] at hc0'
    rw [hqn, hN1.tl_nat, hN1.axCoord_Pv (by omega : w.length - T ≤ w.length) hq] at hct'
    have hc0 : c0.val = crd q.val (vtx w H) := hc0'
    have hct : ct.val = crd q.val (vtx w (w.length - T)) := hct'
    have get : ∀ (a : Array Std.I32 3#usize), Array.index_usize a q = ok (a.val[q.val]!) := by
      intro a
      have la : a.val.length = 3 := a.property
      obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec a q (by scalar_tac))
      rw [hr, e', ← U2rs.gb _ _ (by omega)]
    simp only [get, bind_ok]
    have ht := htq q.val hq
    refine WP.spec_bind (Pₘ := fun t1 : Std.I32 => 0 ≤ t1.val ∧ t1.val ≤ gq w H T q.val) ?_ ?_
    · cases hac : s1.c.aotc
      · simpa using ht
      · simp only [ite_true]
        split
        · rename_i hc
          have : (tq.val[q.val]!).val < (s1.cdef.val[q.val]!).val := by scalar_tac
          rw [WP.spec_ok]
          have hcd := hcdef (by subst hs1; exact hac) q.val hq
          have e : s1.cdef = s.cdef := by subst hs1; rfl
          rw [← e] at hcd
          exact ⟨by omega, hcd⟩
        · rw [WP.spec_ok]; exact ht
    intro t1 ht1
    refine WP.spec_bind (Pₘ := fun t2 : Std.I32 => 0 ≤ t2.val ∧ t2.val ≤ gq w H T q.val) ?_ ?_
    · cases hap : s1.c.aotp
      · simpa using ht1
      simp only [ite_true]
      cases hpr : s1.c.prime
      · simpa using ht1
      simp only [ite_true]
      have hps0 := hplane (by subst hs1; exact hap) (by subst hs1; exact hpr) q.val hq
      have hps : PlaneState s1 w H T q.val := by
        subst hs1
        exact ⟨hps0.mn_lo, hps0.mn_hi, hps0.mx_lo, hps0.mx_hi, hps0.hcr, hps0.hreq⟩
      have cq := hcor q.val hq
      apply WP.spec_bind (plane_route_need_spec hN1 q c0 ct _ _ hq hps hc0 hct cq.1 cq.2.1)
      intro t21 h21
      split
      · rename_i hgt
        have : t1.val < t21.val := by scalar_tac
        rw [WP.spec_ok]; exact ⟨by omega, h21⟩
      · rw [WP.spec_ok]; exact ht1
    intro t2 ⟨t20, t2g⟩
    have hcnt := hN1.hcnt q.val hq
    have hsplit := countAxis_split w (Nat.le_of_lt hgap) q.val
    have hle := countAxis_le q.val w
    have hev := even_axis (w := w) (H := H) (T := T) (q := q.val) hN.surv hgap hq t2g
    have ll3 : l3.val.length = 3 := l3.property
    have h1v : (1#i32 : Std.I32).val = 1 := rfl
    have h1u : (1#usize).val = 1 := by simp
    have g48 : gq w H T q.val ≤ 48 := by
      have := countAxis_le q.val (gapL w H T)
      have := length_gapL w (Nat.le_of_lt hgap)
      unfold gq; omega
    have cnt48 : 0 ≤ (s1.cnt.val[q.val]!).val ∧ (s1.cnt.val[q.val]!).val ≤ 48 := by
      rw [hcnt]
      have := countAxis_le q.val (placed w H T)
      have : (placed w H T).length ≤ 48 := by
        unfold placed; simp only [List.length_append, List.length_take, List.length_drop]; omega
      omega
    apply WP.spec_bind (add32 (s1.cnt.val[q.val]!) t2 (by omega))
    intro i5 hi5
    apply WP.spec_bind (add32 i5 1#i32 (by omega))
    intro i6 hi6
    apply WP.spec_bind (Array.update_spec l3 q _ (by scalar_tac))
    intro a2 ha2
    apply WP.spec_bind (addU q 1#usize (by omega))
    intro q1 hq1
    rw [WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, ?_⟩, by omega⟩
    intro j hj
    rw [ha2, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
    split
    · rename_i hjq
      subst hjq
      rw [evenUp_eq_and_not_one i5 i6 (by omega) hi6, hi5, hcnt]
      refine ⟨?_, hev⟩
      unfold L42.evenUp; omega
    · exact hinv j (by omega)
  rintro ⟨s2, l31⟩ ⟨hs2, hl3⟩
  dsimp only at hs2 hl3 ⊢
  have ll3 : l31.val.length = 3 := l31.property
  have get : ∀ (k : Std.Usize), k.val < 3 → Array.index_usize l31 k = ok (l31.val[k.val]!) := by
    intro k hk
    obtain ⟨r, hr, e'⟩ := wp_spec_to_exists (Array.index_usize_spec l31 k (by scalar_tac))
    rw [hr, e', ← U2rs.gb _ _ (by omega)]
  have g2 := get 2#usize (by simp)
  have g1 := get 1#usize (by simp)
  have g0 := get 0#usize (by simp)
  show WP.spec (do
      let z ← Array.index_usize l31 2#usize
      let i ← Array.index_usize l31 1#usize
      let y ← u2rs.cfg.imax i z
      let i1 ← Array.index_usize l31 0#usize
      let x ← u2rs.cfg.imax i1 y
      let i2 ← x + y
      let i3 ← i2 + z
      ok (decide (i3 ≤ s2.c.n), { s2 with aot_l := l31 }))
    (fun r => r.1 = true ∧ ∃ d l, r.2 = { s with scr := d, aot_l := l })
  rw [g2, bind_ok, g1, bind_ok]
  have h0 := hl3 (0#usize).val (by simp)
  have h1 := hl3 (1#usize).val (by simp)
  have h2 := hl3 (2#usize).val (by simp)
  have c0l := countAxis_le (0#usize).val w
  have c1l := countAxis_le (1#usize).val w
  have c2l := countAxis_le (2#usize).val w
  have acc : accTest (w.length : Int) (l31.val[(0#usize).val]!).val (l31.val[(1#usize).val]!).val
      (l31.val[(2#usize).val]!).val := sorted_accepts hN.surv h0.2 h1.2 h2.2
  have v0 : (0#usize).val = 0 := by simp
  have v1 : (1#usize).val = 1 := by simp
  have v2 : (2#usize).val = 2 := by simp
  apply WP.spec_bind (imax_spec _ _)
  intro y hy
  rw [g0, bind_ok]
  apply WP.spec_bind (imax_spec _ _)
  intro x hx
  apply WP.spec_bind (add32 x y (by omega))
  intro i2' hi2'
  apply WP.spec_bind (add32 i2' _ (by omega))
  intro i3' hi3'
  rw [WP.spec_ok]
  have hn : s2.c.n.val = w.length := by rw [hs2]; exact hN1.hn
  unfold accTest at acc
  have : i3'.val ≤ s2.c.n.val := by omega
  refine ⟨by simpa using (show i3' ≤ s2.c.n by scalar_tac), d, l31, ?_⟩
  dsimp only
  rw [hs2, hs1]

/-- **`aot_ok` without `-ax1d`, with `-aotc` and `-aotp` as they are, never cuts.** -/
theorem aot_ok_rc_spec (li nn : Std.Usize) (hp : PreOK s w H T li nn) (hm : MultiOK s w H T li nn)
    (hax : s.c.ax1d = false)
    (hcdef : s.c.aotc = true → ∀ q < 3, (s.cdef.val[q]!).val ≤ gq w H T q)
    (hplane : s.c.aotp = true → s.c.prime = true → ∀ q < 3, PlaneState s w H T q) :
    u2rs.search.Search.aot_ok s li nn ⦃ r => r.1 = true ∧
      ∃ d l, r.2 = { s with scr := d, aot_l := l } ⦄ :=
  aot_ok_of_need3 hN li nn (WP.spec_mono (need3_gap_spec hN li nn hp hm hax)
    (fun r h => ⟨⟨s.scr, h.1⟩, h.2.1, h.2.2⟩)) hcdef hplane

end

end U2rs.Travel
