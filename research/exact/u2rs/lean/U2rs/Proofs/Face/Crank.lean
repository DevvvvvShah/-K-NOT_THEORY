import U2rs.Proofs.Face.Base
import U2rs.Proofs.PSpec
/-! # `-crank`: the crankshaft obligations on the node of a representative word

`upd_crank_spec`: on a state that shows a node of a word with `FaceWord w`, the translated `upd_crank`
terminates without error, returns `true`, changes only `obs`, `pend` (row `t`) and `nobs`, and every obligation
it adds is well formed and has a site that is a vertex of the gap of `w`. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Face

/-! ## The hat `u b^k d` in the word -/

theorem vtx_next {w : List Nat} (hw : FaceWord w) {m : Nat} (hm : m < w.length) :
    vtx w ((m + 1) % w.length) = vtx w m + unit (dir w m) := by
  rw [← L42.SP.vtx_succ hm]
  by_cases h : m + 1 < w.length
  · rw [Nat.mod_eq_of_lt h]
  · rw [show m + 1 = w.length by omega, Nat.mod_self, hw.closed, Lean42.Spec.vtx_zero]

/-- the cell beside point `t` of the base of the hat that starts at vertex `i` -/
def hcell (w : List Nat) (i b c t : Nat) : V3 :=
  ⟨(vtx w i).x + t * (unit b).x + (unit c).x, (vtx w i).y + t * (unit b).y + (unit c).y,
   (vtx w i).z + t * (unit b).z + (unit c).z⟩

theorem hat_vtx {w : List Nat} (hw : FaceWord w) {i k b : Nat} (hi : i < w.length) (hu : dir w i = 4)
    (hb : ∀ t, 1 ≤ t → t ≤ k → dir w ((i + t) % w.length) = b) :
    ∀ t, t ≤ k → vtx w ((i + 1 + t) % w.length) =
      ⟨(vtx w i).x + t * (unit b).x, (vtx w i).y + t * (unit b).y, (vtx w i).z + 1 + t * (unit b).z⟩ := by
  have hN : 0 < w.length := by omega
  intro t
  induction t with
  | zero =>
    intro _
    rw [Nat.add_zero, vtx_next hw hi, hu]
    apply L42.SP.V3.ext' <;> simp [unit]
  | succ t ih =>
    intro ht
    have e : (i + 1 + (t + 1)) % w.length = ((i + 1 + t) % w.length + 1) % w.length := by
      rw [Nat.mod_add_mod]; rfl
    rw [e, vtx_next hw (Nat.mod_lt _ hN), ih (by omega),
      show i + 1 + t = i + (t + 1) by omega, hb (t + 1) (by omega) ht]
    apply L42.SP.V3.ext' <;> simp only [V3.add_x, V3.add_y, V3.add_z] <;> push_cast <;> ring

theorem unit_horiz {d : Nat} (h : d < 4) : (unit d).z = 0 ∧ (unit d).x.natAbs ≤ 1 ∧ (unit d).y.natAbs ≤ 1 := by
  have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
  rcases this with rfl | rfl | rfl | rfl <;> decide

/-- the hypotheses of the crankshaft rule, read from the word -/
structure Hat (w : List Nat) (i k b : Nat) : Prop where
  hi : i < w.length
  hk : 1 ≤ k
  hk2 : k + 2 ≤ w.length
  hb : b < 4
  up : dir w i = 4
  run : ∀ t, 1 ≤ t → t ≤ k → dir w ((i + t) % w.length) = b
  down : dir w ((i + k + 1) % w.length) = 5

theorem Hat.cell_eq {w : List Nat} (hw : FaceWord w) {i k b : Nat} (h : Hat w i k b) (c t : Nat) (ht : t ≤ k) :
    vtx w ((i + 1 + t) % w.length) - unit 4 + unit c = hcell w i b c t := by
  rw [hat_vtx hw h.hi h.up h.run t ht]
  have e4 : (unit 4).x = 0 ∧ (unit 4).y = 0 ∧ (unit 4).z = 1 := by decide
  apply L42.SP.V3.ext' <;> simp only [hcell, V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z,
    e4.1, e4.2.1, e4.2.2] <;> ring

theorem Hat.cell_inB {w : List Nat} (hw : FaceWord w) {i k b : Nat} (h : Hat w i k b) {c t : Nat} (hc : c < 4)
    (ht : t ≤ k) : InB (hcell w i b c t) := by
  have hN : 0 < w.length := by have := h.hi; omega
  have hv := hw.vb (Nat.le_of_lt (Nat.mod_lt (i + 1 + t) hN))
  unfold VB at hv
  have hc' := unit_horiz hc
  rw [← h.cell_eq hw c t ht]
  unfold InB
  have e4 : (unit 4).x = 0 ∧ (unit 4).y = 0 ∧ (unit 4).z = 1 := by decide
  simp only [V3.add_x, V3.add_y, V3.add_z, V3.sub_x, V3.sub_y, V3.sub_z]
  omega

/-- the crankshaft rule of the word: one cell of the row is a vertex -/
theorem Hat.hit {w : List Nat} (hw : FaceWord w) {i k b : Nat} (h : Hat w i k b) {c : Nat} (hc : c < 4)
    (hcb : axis c ≠ axis b) : ∃ t, t ≤ k ∧ ∃ p, p < w.length ∧ vtx w p = hcell w i b c t := by
  obtain ⟨t, ht, hv⟩ := hw.crank i k b c h.hi h.hk h.hk2 h.hb hc hcb h.up h.run h.down
  obtain ⟨p, hp, hpv⟩ := L42.SP.mem_vset.1 hv
  exact ⟨t, ht, p, hp, by rw [← h.cell_eq hw c t ht]; exact hpv⟩

theorem pk_int {v : V3} (h : InB v) : (pk v : Int) = v.x + 32 + 64 * (v.y + 32) + 4096 * (v.z + 3) := by
  unfold pk; unfold InB at h; omega

/-- the Rust arithmetic for a cell of the row -/
theorem cell_pk {w : List Nat} (hw : FaceWord w) {i k b : Nat} (h : Hat w i k b) {c t : Nat} (hc : c < 4)
    (ht : t ≤ k) : (pk (hcell w i b c t) : Int) =
      (Pv w i : Int) + t * Geometry.delta b + Geometry.delta c := by
  have key : ∀ d, d < 4 → Geometry.delta d = (unit d).x + 64 * (unit d).y := by
    intro d hd
    have : d = 0 ∨ d = 1 ∨ d = 2 ∨ d = 3 := by omega
    rcases this with rfl | rfl | rfl | rfl <;> decide
  have hzb := (unit_horiz h.hb).1
  have hzc := (unit_horiz hc).1
  unfold Pv
  rw [pk_int (h.cell_inB hw hc ht), pk_int (hw.inB (Nat.le_of_lt h.hi)), key b h.hb, key c hc]
  simp only [hcell, hzb, hzc]
  ring

/-! ## One row -/

/-- a new obligation: well formed, with a site that is a vertex of the gap -/
def NewOb (w : List Nat) (H T : Nat) (ob : u2rs.search.Ob) : Prop :=
  ObWF ob ∧ ∃ p, H < p ∧ p < w.length - T ∧ siteOf ob (Pv w p)

instance : Inhabited u2rs.search.Ob :=
  ⟨{ cnt := 0#usize, site := Array.repeat 56#usize 0#i32, c1 := Array.repeat 3#usize 0#i32,
     cm := Array.repeat 3#usize 0#u64 }⟩

/-- what `crank_row` may do -/
structure RowPost (w : List Nat) (H T : Nat) (s : Srch) (oi : Nat) (r : Std.I32)
    (obs' : alloc.vec.Vec u2rs.search.Ob) : Prop where
  len : obs'.val.length = s.obs.val.length
  other : ∀ q, q ≠ oi → obs'.val[q]! = s.obs.val[q]!
  res : r.val = 1 ∨ (r.val = 0 ∧ NewOb w H T (obs'.val[oi]!))

/-- invariant of the loop of `crank_row`, before the test of point `t` -/
structure RowInv (w : List Nat) (s : Srch) (i b c oi k : Nat)
    (v : alloc.vec.Vec u2rs.search.Ob) (t : Nat) : Prop where
  len : v.val.length = s.obs.val.length
  other : ∀ q, q ≠ oi → v.val[q]! = s.obs.val[q]!
  t_le : t ≤ k + 1
  cnt_le : (v.val[oi]!).cnt.val ≤ t
  sites : ∀ u < (v.val[oi]!).cnt.val, 0 ≤ ((v.val[oi]!).site.val[u]!).val ∧
    allowedR ((v.val[oi]!).site.val[u]!).val.toNat = true
  seen : ∀ t' < t, (s.occ.val[pk (hcell w i b c t')]!).val = 0 ∧
    ((s.allowed.val[pk (hcell w i b c t')]!).val ≠ 0 →
      ∃ u < (v.val[oi]!).cnt.val, ((v.val[oi]!).site.val[u]!).val = (pk (hcell w i b c t') : Int))

set_option maxHeartbeats 2000000 in
theorem crank_loop_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (base b k c : Std.I32) (oi : Std.Usize) (i : Nat) (h : Hat w i k.val.toNat b.val.toNat)
    (hb0 : 0 ≤ b.val) (hc0 : 0 ≤ c.val) (hc : c.val < 4) (hcb : axis c.val.toNat ≠ axis b.val.toNat)
    (hk0 : 0 ≤ k.val) (hbase : base.val = (Pv w i : Int)) (hoi : oi.val < s.obs.val.length)
    (v0 : alloc.vec.Vec u2rs.search.Ob) (hv0 : v0.val.length = s.obs.val.length)
    (hv0o : ∀ q, q ≠ oi.val → v0.val[q]! = s.obs.val[q]!) (hv0c : (v0.val[oi.val]!).cnt.val = 0) :
    u2rs.search.Search.crank_row_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la v0 s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr base b k c oi 0#i32 ⦃ p => RowPost w H T s oi.val p.1 p.2 ⦄ := by
  have h48 := hw.len50
  have hb4 := h.hb
  have hkN := h.hk2
  have hc4 : c.val.toNat < 4 := by omega
  obtain ⟨t0, ht0, p0, hp0, hcell0⟩ := h.hit hw hc4 hcb
  unfold u2rs.search.Search.crank_row_loop
  apply loop.spec_decr_nat (fun q : alloc.vec.Vec u2rs.search.Ob × Std.I32 => (k.val + 1 - q.2.val).toNat)
    (fun q => 0 ≤ q.2.val ∧ RowInv w s i b.val.toNat c.val.toNat oi.val k.val.toNat q.1 q.2.val.toNat)
  · rintro ⟨v, t⟩ ⟨ht0', hinv⟩
    simp only at ht0' hinv ⊢
    have htk := hinv.t_le
    have hoiv : oi.val < v.val.length := by rw [hinv.len]; exact hoi
    unfold u2rs.search.Search.crank_row_loop.body
    by_cases hle : t <= k
    · simp only [hle, ite_true]
      have hle' : t.val ≤ k.val := by scalar_tac
      have htn : t.val.toNat ≤ k.val.toNat := by omega
      let* ⟨i11, hi11⟩ ← hcast_usize b hb0
      step as ⟨i12, hi12⟩
      have hi12' : i12.val = Geometry.delta b.val.toNat := by rw [hi12]; congr 1; omega
      have hdb : -64 ≤ Geometry.delta b.val.toNat ∧ Geometry.delta b.val.toNat ≤ 64 := by
        have : b.val.toNat = 0 ∨ b.val.toNat = 1 ∨ b.val.toNat = 2 ∨ b.val.toNat = 3 := by omega
        rcases this with e | e | e | e <;> rw [e] <;> decide
      have hdc : -64 ≤ Geometry.delta c.val.toNat ∧ Geometry.delta c.val.toNat ≤ 64 := by
        have : c.val.toNat = 0 ∨ c.val.toNat = 1 ∨ c.val.toNat = 2 ∨ c.val.toNat = 3 := by omega
        rcases this with e | e | e | e <;> rw [e] <;> decide
      have hmul : -4000 ≤ t.val * i12.val ∧ t.val * i12.val ≤ 4000 := by
        have h1 : t.val ≤ 48 := by omega
        rw [hi12']
        constructor <;> nlinarith [hdb.1, hdb.2]
      step as ⟨i13, hi13⟩
      have hbr := hw.Pv_lt (Nat.le_of_lt h.hi)
      step as ⟨i14, hi14⟩
      let* ⟨i15, hi15⟩ ← hcast_usize c hc0
      step as ⟨i16, hi16⟩
      have hi16' : i16.val = Geometry.delta c.val.toNat := by rw [hi16]; congr 1; omega
      step as ⟨s2, hs2⟩
      have hinB := h.cell_inB hw hc4 htn
      have hs2v : s2.val = (pk (hcell w i b.val.toNat c.val.toNat t.val.toNat) : Int) := by
        rw [cell_pk hw h hc4 htn, hs2, hi14, hi13, hbase, hi12', hi16', Int.toNat_of_nonneg ht0']
      have hlt := pk_lt hinB
      have hs2r : 0 ≤ s2.val ∧ s2.val < 131072 := by omega
      have hs2n : s2.val.toNat = pk (hcell w i b.val.toNat c.val.toNat t.val.toNat) := by omega
      refine WP.spec_bind (occupied_spec _ s2 hs2r hL.occ_len) ?_
      intro b3 hb3
      dsimp only at hb3
      by_cases hocc : (s.occ.val[s2.val.toNat]!).val ≠ 0
      · have : b3 = true := by rw [hb3]; exact decide_eq_true hocc
        simp only [this, ite_true, WP.spec_ok]
        exact ⟨hinv.len, hinv.other, Or.inl (by simp)⟩
      · have : b3 = false := by rw [hb3]; exact decide_eq_false hocc
        simp only [this, Bool.false_eq_true, ite_false]
        have hocc0 : (s.occ.val[s2.val.toNat]!).val = 0 := by simpa using hocc
        refine WP.spec_bind (is_allowed_spec _ s2 hs2r hL.allowed_len) ?_
        intro b4 hb4'
        dsimp only at hb4'
        have htail : ∀ (v' : alloc.vec.Vec u2rs.search.Ob), v'.val.length = s.obs.val.length →
            (∀ q, q ≠ oi.val → v'.val[q]! = s.obs.val[q]!) →
            (v'.val[oi.val]!).cnt.val ≤ t.val.toNat + 1 →
            (∀ u < (v'.val[oi.val]!).cnt.val, 0 ≤ ((v'.val[oi.val]!).site.val[u]!).val ∧
              allowedR ((v'.val[oi.val]!).site.val[u]!).val.toNat = true) →
            (∀ u < (v.val[oi.val]!).cnt.val, u < (v'.val[oi.val]!).cnt.val ∧
              (v'.val[oi.val]!).site.val[u]! = (v.val[oi.val]!).site.val[u]!) →
            ((s.allowed.val[s2.val.toNat]!).val ≠ 0 →
              ∃ u < (v'.val[oi.val]!).cnt.val, ((v'.val[oi.val]!).site.val[u]!).val = s2.val) →
            ∀ t1 : Std.I32, t1.val = t.val + 1 → 0 ≤ t1.val ∧
              RowInv w s i b.val.toNat c.val.toNat oi.val k.val.toNat v' t1.val.toNat ∧
              (k.val + 1 - t1.val).toNat < (k.val + 1 - t.val).toNat := by
          intro v' hl ho hcn hsi hmono hnew t1 ht1
          have e1 : t1.val.toNat = t.val.toNat + 1 := by
            rw [ht1]; exact Int.toNat_add_nat ht0' 1
          have a1 : 0 ≤ t1.val := by rw [ht1]; exact Int.add_nonneg ht0' (by decide)
          have a2 : t1.val.toNat ≤ k.val.toNat + 1 := by rw [e1]; exact Nat.succ_le_succ htn
          have a3 : (v'.val[oi.val]!).cnt.val ≤ t1.val.toNat := by rw [e1]; exact hcn
          have a4 : (k.val + 1 - t1.val).toNat < (k.val + 1 - t.val).toNat := by
            have x : t1.val = t.val + 1 := ht1
            clear hmono hnew hsi hinv; omega
          refine ⟨a1, ⟨hl, ho, a2, a3, hsi, fun t' ht' => ?_⟩, a4⟩
          by_cases htt : t' = t.val.toNat
          · subst htt
            rw [← hs2n]
            refine ⟨hocc0, fun ha => ?_⟩
            obtain ⟨u, hu, hue⟩ := hnew ha
            exact ⟨u, hu, by rw [hue]; omega⟩
          · obtain ⟨h1, h2⟩ := hinv.seen t' (by omega)
            refine ⟨h1, fun ha => ?_⟩
            obtain ⟨u, hu, hue⟩ := h2 ha
            obtain ⟨m1, m2⟩ := hmono u hu
            exact ⟨u, m1, by rw [m2]; exact hue⟩
        by_cases hal : (s.allowed.val[s2.val.toNat]!).val ≠ 0
        · have : b4 = true := by rw [hb4']; exact decide_eq_true hal
          simp only [this, ite_true, Std.bind_assoc]
          let* ⟨o0, ho0⟩ ← alloc.vec.Vec.index_usize_spec v oi (by simp only [alloc.vec.Vec.length]; omega)
          let* ⟨x1, hx1, hx2⟩ ← alloc.vec.Vec.index_mut_usize_spec v oi
            (by simp only [alloc.vec.Vec.length]; omega)
          obtain ⟨o1, back1⟩ := x1
          change o1 = v.val[oi.val]'hoiv at hx1
          change back1 = v.set oi at hx2
          have ho1 := hx1
          have hback1 := hx2
          simp only [Std.uncurry_apply_pair, Std.bind_assoc]
          have ho0' : o0 = v.val[oi.val]! := by rw [ho0, gb _ _ hoiv]
          have ho1' : o1 = v.val[oi.val]! := by rw [ho1, gb _ _ hoiv]
          have hcnt : o0.cnt.val ≤ t.val.toNat := by rw [ho0']; exact hinv.cnt_le
          have hcnt56 : o0.cnt.val < 56 := by omega
          step as ⟨a20, ha20⟩
          step as ⟨i17, hi17⟩
          have h17 : i17.val = o0.cnt.val + 1 := hi17
          have hv1 : (back1 { o1 with site := a20 }).val = v.val.set oi.val { o1 with site := a20 } := by
            rw [hback1, alloc.vec.Vec.set_val_eq]
          let* ⟨x2, hx3, hx4⟩ ← alloc.vec.Vec.index_mut_usize_spec (back1 { o1 with site := a20 }) oi
            (by simp only [alloc.vec.Vec.length]; rw [hv1]; simp; omega)
          obtain ⟨o2, back2⟩ := x2
          have ho2 : o2 = (back1 { o1 with site := a20 }).val[oi.val]'(by rw [hv1]; simpa using hoiv) := hx3
          have hback2 : back2 = (back1 { o1 with site := a20 }).set oi := hx4
          simp only [Std.uncurry_apply_pair]
          have ho2' : o2 = { o1 with site := a20 } := by
            have : oi.val < (back1 { o1 with site := a20 }).val.length := by rw [hv1]; simpa using hoiv
            rw [ho2, ← gb _ _ this, hv1, gs_self _ _ _ hoiv]
          have hv2 : (back2 { o2 with cnt := i17 }).val =
              v.val.set oi.val { site := a20, cnt := i17, c1 := o1.c1, cm := o1.cm } := by
            rw [hback2, alloc.vec.Vec.set_val_eq, hv1, ho2', List.set_set]
          have hget : (back2 { o2 with cnt := i17 }).val[oi.val]! =
              { site := a20, cnt := i17, c1 := o1.c1, cm := o1.cm } := by
            rw [hv2, gs_self _ _ _ hoiv]
          have hsite : ∀ u, u ≠ o0.cnt.val → a20.val[u]! = (v.val[oi.val]!).site.val[u]! := by
            intro u hu
            rw [ha20, Std.Array.set_val_eq, gs_ne _ _ _ _ hu, ho1']
          have hnew : a20.val[o0.cnt.val]! = s2 := by
            rw [ha20, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega)]
          have hcnteq : o0.cnt.val = (v.val[oi.val]!).cnt.val := by rw [ho0']
          step as ⟨t1, ht1⟩
          refine htail (back2 { o2 with cnt := i17 }) (by rw [hv2]; simp [hinv.len]) (fun q hq => by rw [hv2, gs_ne _ _ _ _ hq]; exact hinv.other q hq)
            (by rw [hget]; show i17.val ≤ _; omega) ?_ ?_ ?_ t1 ht1
          · intro u hu
            rw [hget] at hu ⊢
            change u < i17.val at hu
            show 0 ≤ (a20.val[u]!).val ∧ allowedR (a20.val[u]!).val.toNat = true
            by_cases hu' : u = o0.cnt.val
            · rw [hu', hnew]
              exact ⟨hs2r.1, (hL.alw _ (by omega)).1 hal⟩
            · rw [hsite u hu']; exact hinv.sites u (by omega)
          · intro u hu
            rw [hget]
            show u < i17.val ∧ a20.val[u]! = _
            exact ⟨by omega, hsite u (by omega)⟩
          · intro _
            rw [hget]
            show ∃ u < i17.val, (a20.val[u]!).val = _
            exact ⟨o0.cnt.val, by omega, by rw [hnew]⟩
        · have : b4 = false := by rw [hb4']; exact decide_eq_false hal
          simp only [this, Bool.false_eq_true, ite_false, bind_ok]
          have c' := hinv.cnt_le
          step as ⟨t1, ht1⟩
          exact htail v hinv.len hinv.other (by omega) hinv.sites (fun u hu => ⟨hu, rfl⟩)
            (fun ha => absurd ha hal) t1 ht1
    · simp only [hle, ite_false]
      have htk' : t.val.toNat = k.val.toNat + 1 := by
        have : ¬ t.val ≤ k.val := by scalar_tac
        omega
      -- the cell that is a vertex is a site
      have wit : ∃ p, H < p ∧ p < w.length - T ∧ ∃ u < (v.val[oi.val]!).cnt.val,
          ((v.val[oi.val]!).site.val[u]!).val = (Pv w p : Int) := by
        obtain ⟨hfree, hsite⟩ := hinv.seen t0 (by omega)
        have hc' : pk (hcell w i b.val.toNat c.val.toNat t0) = Pv w p0 := by unfold Pv; rw [hcell0]
        rw [hc'] at hfree hsite
        have hlt : Pv w p0 < 131072 := hw.Pv_lt (Nat.le_of_lt hp0)
        have hgap : H < p0 ∧ p0 < w.length - T := by
          have hn : ¬ ∃ j, (j ≤ H ∨ w.length - T ≤ j) ∧ j ≤ w.length ∧ Pv w p0 = Pv w j := fun h =>
            (hL.occR _ hlt).2 h hfree
          constructor
          · apply Nat.lt_of_not_le; intro h; exact hn ⟨p0, Or.inl h, by omega, rfl⟩
          · apply Nat.lt_of_not_le; intro h; exact hn ⟨p0, Or.inr h, by omega, rfl⟩
        have hal : allowedR (Pv w p0) = true := by
          apply allowedR_of_B
          have h' : L42.allowed (Pv w p0) = true :=
            allowed_vtx hw.surv (by omega) (m := p0) (by omega) hp0
          rwa [U2rs.Geometry.allowed_eq _ (by rw [show L42.NS = 131072 by decide]; exact hlt)] at h'
        obtain ⟨u, hu, hue⟩ := hsite ((hL.alw _ hlt).2 hal)
        exact ⟨p0, hgap.1, hgap.2, u, hu, hue⟩
      obtain ⟨p, hp1, hp2, u, hu, hue⟩ := wit
      let* ⟨o1, ho1⟩ ← alloc.vec.Vec.index_usize_spec v oi (by simp only [alloc.vec.Vec.length]; omega)
      have ho1' : o1 = v.val[oi.val]! := by rw [ho1, gb _ _ hoiv]
      have hpos : o1.cnt > 0#usize := by rw [ho1']; scalar_tac
      simp only [hpos, ite_true, Std.bind_assoc]
      let* ⟨x2, hx3, hx4⟩ ← alloc.vec.Vec.index_mut_usize_spec v oi
        (by simp only [alloc.vec.Vec.length]; omega)
      obtain ⟨o2, back2⟩ := x2
      have ho2 : o2 = v.val[oi.val]'hoiv := hx3
      have hback2 : back2 = v.set oi := hx4
      simp only [Std.uncurry_apply_pair, Std.bind_assoc]
      have ho2' : o2 = v.val[oi.val]! := by rw [ho2, gb _ _ hoiv]
      have hc56 : o2.cnt.val ≤ 56 := by
        rw [ho2']; have := hinv.cnt_le; omega
      have hsites : ∀ u < o2.cnt.val, 0 ≤ (o2.site.val[u]!).val ∧ (o2.site.val[u]!).val < 131072 := by
        rw [ho2']
        intro u hu
        have h := hinv.sites u hu
        refine ⟨h.1, ?_⟩
        have := h.2
        unfold allowedR at this
        simp only [Bool.and_eq_true, decide_eq_true_eq] at this
        have : ((v.val[oi.val]!).site.val[u]!).val.toNat < L42.NS := this.1.1.1.1
        rw [show L42.NS = 131072 by decide] at this
        omega
      have hu2 : u < o2.cnt.val := by rw [ho2']; exact hu
      let* ⟨o3, h3c, h3s, h3m, _, _, _⟩ ← ob_masks_spec2 o2 (by omega) hc56 hsites
      have hv3 : (back2 o3).val = v.val.set oi.val o3 := by rw [hback2, alloc.vec.Vec.set_val_eq]
      have hget : (back2 o3).val[oi.val]! = o3 := by rw [hv3, gs_self _ _ _ hoiv]
      let* ⟨o4, ho4⟩ ← alloc.vec.Vec.index_usize_spec (back2 o3) oi
        (by simp only [alloc.vec.Vec.length]; rw [hv3]; simp; omega)
      have ho4' : o4 = o3 := by
        rw [ho4, ← gb (back2 o3).val oi.val (by rw [hv3]; simpa using hoiv), hget]
      have hpos4 : o4.cnt > 0#usize := by
        rw [ho4']; exact (UScalar.lt_equiv _ _).2 (by rw [h3c]; show 0 < o2.cnt.val; omega)
      simp only [hpos4, ite_true, WP.spec_ok]
      refine ⟨by rw [hv3]; simp [hinv.len], fun q hq => by rw [hv3, gs_ne _ _ _ _ hq]; exact hinv.other q hq,
        Or.inr ⟨by simp, ?_⟩⟩
      rw [hget]
      refine ⟨⟨by rw [h3c]; omega, by rw [h3c]; omega, fun u hu => ?_, h3m⟩, p, hp1, hp2, u,
        by rw [h3c]; exact hu2, by rw [h3s, ho2']; exact hue⟩
      rw [h3c, ho2'] at hu
      rw [h3s, ho2']
      exact hinv.sites u hu
  · simp only
    refine ⟨by simp, ⟨hv0, hv0o, by simp, by rw [hv0c]; omega, fun u hu => by omega, fun t' ht' => ?_⟩⟩
    simp at ht'

theorem crank_row_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (base b k c : Std.I32) (oi : Std.Usize) (i : Nat) (h : Hat w i k.val.toNat b.val.toNat)
    (hb0 : 0 ≤ b.val) (hc0 : 0 ≤ c.val) (hc : c.val < 4) (hcb : axis c.val.toNat ≠ axis b.val.toNat)
    (hk0 : 0 ≤ k.val) (hbase : base.val = (Pv w i : Int)) (hoi : oi.val < s.obs.val.length) :
    u2rs.search.Search.crank_row s base b k c oi ⦃ p =>
      p.2 = { s with obs := p.2.obs } ∧ RowPost w H T s oi.val p.1 p.2.obs ⦄ := by
  unfold u2rs.search.Search.crank_row
  let* ⟨o, back, ho, hback⟩ ← alloc.vec.Vec.index_mut_usize_spec s.obs oi (by simp only [alloc.vec.Vec.length]; omega)
  have hv0 : (back { o with cnt := 0#usize }).val = s.obs.val.set oi.val { o with cnt := 0#usize } := by
    rw [hback, alloc.vec.Vec.set_val_eq]
  refine WP.spec_bind (crank_loop_spec hw hL base b k c oi i h hb0 hc0 hc hcb hk0 hbase hoi
    (back { o with cnt := 0#usize }) (by rw [hv0]; simp) (fun q hq => by rw [hv0, gs_ne _ _ _ _ hq])
    (by rw [hv0, gs_self _ _ _ hoi]; rfl)) ?_
  rintro ⟨r, v1⟩ hr
  exact (WP.spec_ok _).2 ⟨rfl, hr⟩

/-- `crank_row` without the room hypothesis: a slot outside the table fails -/
theorem crank_row_p {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (base b k c : Std.I32) (oi : Std.Usize) (i : Nat) (h : Hat w i k.val.toNat b.val.toNat)
    (hb0 : 0 ≤ b.val) (hc0 : 0 ≤ c.val) (hc : c.val < 4) (hcb : axis c.val.toNat ≠ axis b.val.toNat)
    (hk0 : 0 ≤ k.val) (hbase : base.val = (Pv w i : Int)) :
    PSpec (u2rs.search.Search.crank_row s base b k c oi) (fun p => oi.val < s.obs.val.length ∧
      p.2 = { s with obs := p.2.obs } ∧ RowPost w H T s oi.val p.1 p.2.obs) := by
  intro r e
  have hoi : oi.val < s.obs.val.length := by
    have e' := e
    unfold u2rs.search.Search.crank_row at e'
    obtain ⟨y, hy, -⟩ := U2rs.ok_bind_inv e'
    exact vec_index_mut_lt hy
  exact ⟨hoi, PSpec.of_spec (crank_row_spec hw hL base b k c oi i h hb0 hc0 hc hcb hk0 hbase hoi) r e⟩

/-! ## The rows of one hat -/

/-- what `upd_crank` may change: new obligations in the slots from `s.nobs` on, listed in row `t` of the pending
table from `nn` on; every new one has a site in the gap -/
structure Added (w : List Nat) (H T : Nat) (s s' : Srch) (t nn nn' : Nat) : Prop where
  frame : s' = { s with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }
  obs_len : s'.obs.val.length = s.obs.val.length
  pend_len : s'.pend.val.length = s.pend.val.length
  le : nn ≤ nn'
  nobs : s'.nobs.val = s.nobs.val + (nn' - nn)
  pend_other : ∀ j, j ≠ t → s'.pend.val[j]! = s.pend.val[j]!
  row_old : ∀ k < nn, pent s'.pend t k = pent s.pend t k
  obs_old : ∀ q < s.nobs.val, s'.obs.val[q]! = s.obs.val[q]!
  new : ∀ k, nn ≤ k → k < nn' → pent s'.pend t k = ((s.nobs.val + (k - nn) : Nat) : Int) ∧
    NewOb w H T (s'.obs.val[s.nobs.val + (k - nn)]!)

theorem Added.refl (w : List Nat) (H T : Nat) (s : Srch) (t nn : Nat) : Added w H T s s t nn nn :=
  ⟨rfl, rfl, rfl, Nat.le_refl _, by omega, fun _ _ => rfl, fun _ _ => rfl, fun _ _ => rfl,
    fun k h1 h2 => by omega⟩

theorem Added.node {w : List Nat} {H T : Nat} {s s' : Srch} {t nn nn' : Nat} (h : Added w H T s s' t nn nn')
    (hL : FaceNode s w H T) : FaceNode s' w H T := by
  rw [h.frame]
  exact ⟨hL.hn, hL.hH, hL.hT, hL.gap, hL.letters, hL.pos, hL.occ_len, hL.allowed_len, hL.occR, hL.alw⟩

/-- the number of values `c' < c` whose axis is not that of `b` -/
def rows (b c : Nat) : Nat := if b < 2 then min (c - 2) 2 else min c 2

theorem shr1_spec (x : Std.I32) (h : 0 ≤ x.val) : (x >>> 1#i32) ⦃ y => y.val = x.val / 2 ⦄ := by
  step as ⟨y, hy⟩
  rw [hy]; simp [Int.shiftRight_eq_div_pow]

set_option maxHeartbeats 2000000 in
theorem rows_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (t nn : Std.Usize) (k b base : Std.I32) (i : Nat) (h : Hat w i k.val.toNat b.val.toNat)
    (hb0 : 0 ≤ b.val) (hk0 : 0 ≤ k.val) (hbase : base.val = (Pv w i : Int))
    (ht : t.val < s.pend.val.length) (hobs' : s.obs.val.length ≤ 224) :
    PSpec (u2rs.search.Search.upd_crank_loop1 s t nn k b base 0#i32 false) (fun p =>
      p.2.2 = false ∧ Added w H T s p.1 t.val nn.val p.2.1.val ∧ p.2.1.val ≤ nn.val + 2 ∧
        p.2.1.val ≤ max nn.val 224) := by
  have hb4 := h.hb
  unfold u2rs.search.Search.upd_crank_loop1
  refine PSpec.loop (fun q : Srch × Std.Usize × Std.I32 × Bool => (4 - q.2.2.1.val).toNat)
    (fun q => q.2.2.2 = false ∧ 0 ≤ q.2.2.1.val ∧ q.2.2.1.val ≤ 4 ∧ Added w H T s q.1 t.val nn.val q.2.1.val ∧
      q.2.1.val ≤ nn.val + rows b.val.toNat q.2.2.1.val.toNat ∧ q.2.1.val ≤ max nn.val 224) _ _ ?_ _ ?_
  · rintro ⟨s1, n1, c, dead⟩ ⟨hd, hc0, hc4, hA, hn, hm⟩
    simp only at hd hc0 hc4 hA hn hm ⊢
    subst hd
    have hL1 := hA.node hL
    unfold u2rs.search.Search.upd_crank_loop1.body
    by_cases hlt : c < 4#i32
    swap
    · simp only [hlt, ite_false]
      apply PSpec.ok
      have : c.val = 4 := by
        have : ¬ c.val < 4 := by scalar_tac
        omega
      refine ⟨rfl, hA, ?_⟩
      show n1.val ≤ nn.val + 2 ∧ n1.val ≤ max nn.val 224
      have : rows b.val.toNat c.val.toNat ≤ 2 := by unfold rows; split <;> omega
      exact ⟨by omega, hm⟩
    simp only [hlt, ite_true, Bool.false_eq_true, ite_false]
    have hlt' : c.val < 4 := by scalar_tac
    refine PSpec.bind_spec (shr1_spec c hc0) ?_
    intro j1 hj1
    refine PSpec.bind_spec (shr1_spec b hb0) ?_
    intro j2 hj2
    have next : ∀ (s2 : Srch) (n2 : Std.Usize), Added w H T s s2 t.val nn.val n2.val →
        n2.val ≤ nn.val + rows b.val.toNat (c.val.toNat + 1) →
        ∀ c1 : Std.I32, c1.val = c.val + 1 →
          0 ≤ c1.val ∧ c1.val ≤ 4 ∧ n2.val ≤ nn.val + rows b.val.toNat c1.val.toNat ∧
          (4 - c1.val).toNat < (4 - c.val).toNat := by
      intro s2 n2 _ h2 c1 hc1
      have e : c1.val.toNat = c.val.toNat + 1 := by omega
      exact ⟨by omega, by omega, by rw [e]; exact h2, by omega⟩
    have done_ : ∀ (s2 : Srch) (n2 : Std.Usize), Added w H T s s2 t.val nn.val n2.val →
        n2.val ≤ nn.val + rows b.val.toNat (c.val.toNat + 1) → n2.val ≤ max nn.val 224 →
        PSpec (do
          let c1 ← c + 1#i32
          ok (ControlFlow.cont (α := Srch × Std.Usize × Std.I32 × Bool) (β := Srch × Std.Usize × Bool)
            (s2, n2, c1, false))) (fun x => match x with
          | ControlFlow.done y => y.2.2 = false ∧ Added w H T s y.1 t.val nn.val y.2.1.val ∧
              y.2.1.val ≤ nn.val + 2 ∧ y.2.1.val ≤ max nn.val 224
          | ControlFlow.cont x' => (x'.2.2.2 = false ∧ 0 ≤ x'.2.2.1.val ∧ x'.2.2.1.val ≤ 4 ∧
              Added w H T s x'.1 t.val nn.val x'.2.1.val ∧
              x'.2.1.val ≤ nn.val + rows b.val.toNat x'.2.2.1.val.toNat ∧ x'.2.1.val ≤ max nn.val 224) ∧
              (4 - x'.2.2.1.val).toNat < (4 - c.val).toNat) := by
      intro s2 n2 h1 h2 h3
      refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = c.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro c1 hc1
      apply PSpec.ok
      obtain ⟨a1, a2, a3, a4⟩ := next s2 n2 h1 h2 c1 hc1
      exact ⟨⟨rfl, a1, a2, h1, a3, h3⟩, a4⟩
    have rmono : rows b.val.toNat c.val.toNat ≤ rows b.val.toNat (c.val.toNat + 1) := by
      unfold rows; split <;> omega
    by_cases hne : j1 != j2
    swap
    · simp only [hne, Bool.false_eq_true, ite_false, bind_ok]
      refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = c.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro c1 hc1
      apply PSpec.ok
      obtain ⟨a1, a2, a3, a4⟩ := next s1 n1 hA (by omega) c1 hc1
      exact ⟨⟨rfl, a1, a2, hA, a3, hm⟩, a4⟩
    simp only [hne, ite_true, Std.bind_assoc]
    have hax : j1.val ≠ j2.val := by
      intro e
      have : j1 = j2 := Std.IScalar.eq_of_val_eq e
      simp [this] at hne
    have hcb : axis c.val.toNat ≠ axis b.val.toNat := by unfold axis; omega
    have hrow : rows b.val.toNat (c.val.toNat + 1) = rows b.val.toNat c.val.toNat + 1 := by
      unfold axis at hcb
      unfold rows; split <;> omega
    have hr2 : rows b.val.toNat (c.val.toNat + 1) ≤ 2 := by unfold rows; split <;> omega
    have hnob := hA.nobs
    have hAle := hA.le
    have hol := hA.obs_len
    refine PSpec.bind (fun x hx => ?_)
    have hrow' := crank_row_p hw hL1 base b k c s1.nobs i h hb0 hc0 hlt' hcb hk0 hbase x hx
    obtain ⟨r, s2⟩ := x
    obtain ⟨hoi, hfr, hR⟩ := hrow'
    simp only at hfr hR ⊢
    have hr : r ≠ (-1)#i32 := by
      intro e
      have : r.val = -1 := by rw [e]; rfl
      rcases hR.res with x | ⟨x, _⟩ <;> omega
    simp only [Std.uncurry_apply_pair, hr, ite_false]
    have hpend : s2.pend = s1.pend := by rw [hfr]
    have hnobs : s2.nobs = s1.nobs := by rw [hfr]
    -- the state after the row, without and with the new entry
    have hobsold : ∀ q < s.nobs.val, s2.obs.val[q]! = s.obs.val[q]! := by
      intro q hq
      rw [hR.other q (by omega)]; exact hA.obs_old q hq
    have hnewold : ∀ j, nn.val ≤ j → j < n1.val → s2.obs.val[s.nobs.val + (j - nn.val)]! =
        s1.obs.val[s.nobs.val + (j - nn.val)]! := fun j h1 h2 => hR.other _ (by omega)
    by_cases hr0 : r = 0#i32
    swap
    · simp only [hr0, ite_false, bind_ok, Std.uncurry_apply_pair]
      try dsimp only [bind_ok]
      try simp only [bind_tc_ok, bind_ok]
      have hr1 : r.val = 1 := by
        rcases hR.res with x | ⟨x, _⟩
        · exact x
        · exact absurd (Std.IScalar.eq_of_val_eq (show r.val = (0#i32).val by rw [x]; rfl)) hr0
      refine PSpec.mono (done_ s2 n1 ⟨?_, by rw [hR.len]; exact hol, by rw [hpend]; exact hA.pend_len, hA.le,
        by rw [hnobs]; exact hnob, by rw [hpend]; exact hA.pend_other, by rw [hpend]; exact hA.row_old, hobsold,
        fun j h1 h2 => ?_⟩ (by omega) hm) (fun r h => by cases r <;> exact h)
      · rw [hfr]; dsimp only; rw [hA.frame]
      · rw [hpend, hnewold j h1 h2]; exact hA.new j h1 h2
    · simp only [hr0, ite_true, Std.bind_assoc]
      have hr00 : r.val = 0 := by rw [hr0]; rfl
      have hNew : NewOb w H T (s2.obs.val[s1.nobs.val]!) := by
        rcases hR.res with x | ⟨_, x⟩
        · omega
        · exact x
      have htv : t.val < s2.pend.val.length := by rw [hpend, hA.pend_len]; exact ht
      simp only [alloc.vec.Vec.index_mut_slice_index]
      refine PSpec.bind_spec (alloc.vec.Vec.index_mut_usize_spec s2.pend t
        (by simp only [alloc.vec.Vec.length]; omega)) ?_
      rintro x1 ⟨hx1, hx2⟩
      obtain ⟨a1, back⟩ := x1
      have ha1 : a1 = s2.pend.val[t.val]'htv := hx1
      have hback : back = s2.pend.set t := hx2
      simp only [Std.uncurry_apply_pair, Std.bind_assoc]
      refine PSpec.bind (fun i3 hi3e => ?_)
      have hn224s : s1.nobs.val < 224 := by omega
      have hi3 : i3 = UScalar.hcast .I32 s2.nobs := by
        simp only [lift] at hi3e; exact (ok_injective hi3e).symm
      have hi3' : i3.val = (s1.nobs.val : Int) := by
        rw [hi3, hnobs]
        rw [Std.UScalar.hcast_val_eq]
        have : s1.nobs.val < 224 := by omega
        simp only [IScalarTy.I32_numBits_eq]
        rw [Int.bmod_eq_of_le (by omega) (by omega)]
      refine PSpec.bind (fun a2 ha2e => ?_)
      have hn224 : n1.val < 224 := by simpa using array_update_inv ha2e
      have ha2 : a2 = a1.set n1 i3 := PSpec.of_spec (Std.Array.update_spec a1 n1 i3 (by simpa using hn224)) a2 ha2e
      refine PSpec.bind_spec (P := fun z : Std.Usize => z.val = n1.val + 1) (by step as ⟨z, hz⟩; simpa using hz) ?_
      intro nn2 hnn2
      refine PSpec.bind_spec (P := fun z : Std.Usize => z.val = s2.nobs.val + 1) (by
        have : s2.nobs.val < 224 := by rw [hnobs]; omega
        step as ⟨z, hz⟩; simpa using hz) ?_
      intro i4 hi4
      simp only [bind_tc_ok, bind_ok, Std.uncurry_apply_pair, Std.uncurry]
      have hV : (back a2).val = s2.pend.val.set t.val a2 := by rw [hback, alloc.vec.Vec.set_val_eq]
      have ha1' : a1 = s2.pend.val[t.val]! := by rw [ha1, gb _ _ htv]
      have hVt : (back a2).val[t.val]! = a2 := by rw [hV]; exact gs_self _ _ _ htv
      have hVo : ∀ j, j ≠ t.val → (back a2).val[j]! = s2.pend.val[j]! := by
        intro j hj; rw [hV]; exact gs_ne _ _ _ _ hj
      have hold : ∀ j, j ≠ n1.val → pent (back a2) t.val j = pent s1.pend t.val j := by
        intro j hj
        unfold pent
        rw [hVt, ha2, Std.Array.set_val_eq, gs_ne _ _ _ _ hj, ha1', hpend]
      have hnewe : pent (back a2) t.val n1.val = (s1.nobs.val : Int) := by
        unfold pent
        rw [hVt, ha2, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega), hi3']
      have hnn2v : nn2.val = n1.val + 1 := by rw [hnn2]
      have hi4v : i4.val = s1.nobs.val + 1 := by rw [hi4, hnobs]
      refine PSpec.mono (done_ { s2 with nobs := i4, pend := back a2 } nn2 ⟨?_, by show s2.obs.val.length = _; rw [hR.len]; exact hol,
        by show (back a2).val.length = _; rw [hV]; simp [hpend, hA.pend_len], by omega,
        by show i4.val = _; omega, ?_, ?_, hobsold, ?_⟩ (by omega) (le_max_of_le_right (by omega))) (fun r h => by cases r <;> exact h)
      · rw [hfr]; dsimp only; rw [hA.frame]
      · intro j hj
        show (back a2).val[j]! = _
        rw [hVo j hj, hpend]; exact hA.pend_other j hj
      · intro j hj
        show pent (back a2) t.val j = _
        rw [hold j (by omega)]; exact hA.row_old j hj
      · intro j h1 h2
        show pent (back a2) t.val j = _ ∧ NewOb w H T (s2.obs.val[s.nobs.val + (j - nn.val)]!)
        by_cases hj : j = n1.val
        · subst hj
          rw [hnewe, show s.nobs.val + (n1.val - nn.val) = s1.nobs.val by omega]
          exact ⟨rfl, hNew⟩
        · rw [hold j hj, hnewold j h1 (by omega)]
          exact hA.new j h1 (by omega)
  · simp only
    exact ⟨trivial, by simp, by simp, Added.refl _ _ _ _ _ _, by simp, le_max_left _ _⟩

theorem rows_loop5 : u2rs.search.Search.upd_crank_loop5 = u2rs.search.Search.upd_crank_loop1 := rfl

/-! ## The scans for the hat -/

set_option maxHeartbeats 1000000 in
/-- the backward scan (new head letter `d`) -/
theorem scan_back {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (b j : Std.I32) (hj : -(T : Int) ≤ j.val ∧ j.val < H) :
    u2rs.search.Search.upd_crank_loop0 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr 0#i32 b j ⦃ p =>
      0 ≤ p.1.val ∧ p.2.val = j.val - p.1.val ∧ -(T : Int) - 1 ≤ p.2.val ∧
      (∀ m : Int, p.2.val < m → m ≤ j.val → (s.lb.val[(60 + m).toNat]!).val = b.val) ∧
      (-(T : Int) ≤ p.2.val → (s.lb.val[(60 + p.2.val).toNat]!).val ≠ b.val) ⦄ := by
  have h48 := hw.len50
  have hgap := hL.gap
  have hT := hL.hT
  unfold u2rs.search.Search.upd_crank_loop0
  apply loop.spec_decr_nat (fun q : Std.I32 × Std.I32 => (q.2.val + T + 1).toNat)
    (fun q => 0 ≤ q.1.val ∧ q.2.val = j.val - q.1.val ∧ -(T : Int) - 1 ≤ q.2.val ∧
      ∀ m : Int, q.2.val < m → m ≤ j.val → (s.lb.val[(60 + m).toNat]!).val = b.val)
  · rintro ⟨k1, j1⟩ ⟨hk, hj1, hlo, hall⟩
    simp only at hk hj1 hlo hall ⊢
    unfold u2rs.search.Search.upd_crank_loop0.body
    step as ⟨i27, hi27⟩
    by_cases hge : j1 >= i27
    swap
    · simp only [hge, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hlo, hall, fun h => ?_⟩
      exact absurd h (by scalar_tac)
    simp only [hge, ite_true]
    have hge' : -(T : Int) ≤ j1.val := by scalar_tac
    refine WP.spec_bind (lt_spec s j1 (by omega)) ?_
    intro i28 hi28
    have hi28v : i28.val = (s.lb.val[(60 + j1.val).toNat]!).val := by rw [hi28]
    by_cases heq : i28 = b
    swap
    · simp only [heq, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hlo, hall, fun _ e => heq (Std.IScalar.eq_of_val_eq ?_)⟩
      rw [hi28v]; exact e
    simp only [heq, ite_true]
    step as ⟨j2, hj2⟩
    step as ⟨k2, hk2⟩
    refine ⟨by omega, by omega, by omega, fun m h1 h2 => ?_, by omega⟩
    by_cases hm : m = j1.val
    · rw [hm, ← hi28v, heq]
    · exact hall m (by omega) h2
  · simp only
    exact ⟨by simp, by simp, by omega, fun m h1 h2 => by omega⟩

set_option maxHeartbeats 1000000 in
/-- the forward scan (new tail letter `u`) -/
theorem scan_fwd {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (b j : Std.I32) (hj : -(T : Int) ≤ j.val ∧ j.val ≤ H) :
    u2rs.search.Search.upd_crank_loop4 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr 0#i32 b j ⦃ p =>
      0 ≤ p.1.val ∧ p.2.val = j.val + p.1.val ∧ p.2.val ≤ H ∧
      (∀ m : Int, j.val ≤ m → m < p.2.val → (s.lb.val[(60 + m).toNat]!).val = b.val) ∧
      (p.2.val ≤ (H : Int) - 1 → (s.lb.val[(60 + p.2.val).toNat]!).val ≠ b.val) ⦄ := by
  have h48 := hw.len50
  have hgap := hL.gap
  have hH := hL.hH
  unfold u2rs.search.Search.upd_crank_loop4
  apply loop.spec_decr_nat (fun q : Std.I32 × Std.I32 => (H - q.2.val).toNat)
    (fun q => 0 ≤ q.1.val ∧ q.2.val = j.val + q.1.val ∧ q.2.val ≤ H ∧
      ∀ m : Int, j.val ≤ m → m < q.2.val → (s.lb.val[(60 + m).toNat]!).val = b.val)
  · rintro ⟨k1, j1⟩ ⟨hk, hj1, hhi, hall⟩
    simp only at hk hj1 hhi hall ⊢
    unfold u2rs.search.Search.upd_crank_loop4.body
    step as ⟨i27, hi27⟩
    by_cases hle : j1 <= i27
    swap
    · simp only [hle, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hhi, hall, fun h => ?_⟩
      exact absurd h (by scalar_tac)
    simp only [hle, ite_true]
    have hle' : j1.val ≤ (H : Int) - 1 := by scalar_tac
    refine WP.spec_bind (lt_spec s j1 (by omega)) ?_
    intro i28 hi28
    have hi28v : i28.val = (s.lb.val[(60 + j1.val).toNat]!).val := by rw [hi28]
    by_cases heq : i28 = b
    swap
    · simp only [heq, ite_false, WP.spec_ok]
      refine ⟨hk, hj1, hhi, hall, fun _ e => heq (Std.IScalar.eq_of_val_eq ?_)⟩
      rw [hi28v]; exact e
    simp only [heq, ite_true]
    step as ⟨j2, hj2⟩
    step as ⟨k2, hk2⟩
    refine ⟨by omega, by omega, by omega, fun m h1 h2 => ?_, by omega⟩
    by_cases hm : m = j1.val
    · rw [hm, ← hi28v, heq]
    · exact hall m h1 (by omega)
  · simp only
    exact ⟨by simp, by simp, hj.2, fun m h1 h2 => by omega⟩

/-! ## `upd_crank` -/

/-- the post-condition of `upd_crank` -/
def CrankPost (w : List Nat) (H T : Nat) (s : Srch) (t nn : Nat) (p : (Bool × Std.Usize) × Srch) : Prop :=
  p.1.1 = true ∧ Added w H T s p.2 t nn p.1.2.val ∧ p.1.2.val ≤ nn + 2 ∧ p.1.2.val ≤ max nn 224

set_option maxHeartbeats 4000000 in
/-- **`upd_crank` accepts every node of a representative word, and the word meets every obligation it adds.**
`li` is the index of the letter of the last step (`H - 1` on the head side, `-T` on the tail side), `e` that
letter. -/
theorem upd_crank_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (side li e : Std.I32) (t nn : Std.Usize)
    (hstep : (side.val = 0 ∧ li.val = (H : Int) - 1 ∧ 1 ≤ H) ∨ (side.val = 1 ∧ li.val = -(T : Int) ∧ 1 ≤ T))
    (he : e = s.lb.val[(60 + li.val).toNat]!)
    (ht : t.val < s.pend.val.length) (hobs' : s.obs.val.length ≤ 224) :
    PSpec (u2rs.search.Search.upd_crank s side li t nn e) (fun p => CrankPost w H T s t.val nn.val p) := by
  have h48 := hw.len50
  have h4 := hw.len4
  have hN : 0 < w.length := by omega
  have hgap := hL.gap
  have hH := hL.hH
  have hT := hL.hT
  have keep : CrankPost w H T s t.val nn.val ((true, nn), s) := ⟨rfl, Added.refl _ _ _ _ _ _, by simp, le_max_left _ _⟩
  have hli : -(T : Int) ≤ li.val ∧ li.val < H := by omega
  have hev : e.val = (dir w (idx w li.val) : Int) := by rw [he]; exact hL.letters _ hli.1 hli.2
  have hlet : ∀ m : Int, -(T : Int) ≤ m → m < H → ∀ d : Nat, (s.lb.val[(60 + m).toNat]!).val = (d : Int) →
      dir w (idx w m) = d := by
    intro m h1 h2 d hd
    have := hL.letters m h1 h2
    omega
  have hsmall : ∀ m : Int, -(T : Int) ≤ m → m < H → 0 ≤ (s.lb.val[(60 + m).toNat]!).val := by
    intro m h1 h2
    rw [hL.letters m h1 h2]; omega
  -- the rows of a hat that starts at the signed index `st0` and has `k` letters `b`
  have rowsOf : ∀ (st0 : Int) (k b base : Std.I32), -(T : Int) ≤ st0 → st0 + k.val + 1 < H → 1 ≤ k.val →
      0 ≤ b.val → b.val < 4 → (s.lb.val[(60 + st0).toNat]!).val = 4 →
      (∀ m : Int, st0 < m → m ≤ st0 + k.val → (s.lb.val[(60 + m).toNat]!).val = b.val) →
      (s.lb.val[(60 + (st0 + k.val + 1)).toNat]!).val = 5 → base.val = (Pv w (idx w st0) : Int) →
      PSpec (u2rs.search.Search.upd_crank_loop1 s t nn k b base 0#i32 false) (fun p =>
        p.2.2 = false ∧ Added w H T s p.1 t.val nn.val p.2.1.val ∧ p.2.1.val ≤ nn.val + 2 ∧
        p.2.1.val ≤ max nn.val 224) := by
    intro st0 k b base h1 h2 hk1 hb0 hb4 hu hrun hd hbase
    have hhat : Hat w (idx w st0) k.val.toNat b.val.toNat := by
      refine ⟨idx_lt w hN _, by omega, by omega, by omega, hlet st0 h1 (by omega) 4 hu, ?_, ?_⟩
      · intro m hm1 hm2
        rw [← idx_add w hN]
        exact hlet _ (by omega) (by omega) _ (by rw [hrun _ (by omega) (by omega)]; omega)
      · rw [show idx w st0 + k.val.toNat + 1 = idx w st0 + (k.val.toNat + 1) by omega, ← idx_add w hN]
        exact hlet _ (by omega) (by omega) 5 (by
          rw [show st0 + ((k.val.toNat + 1 : Nat) : Int) = st0 + k.val + 1 by omega]; exact hd)
    exact rows_spec hw hL t nn k b base _ hhat hb0 (by omega) hbase ht hobs'
  unfold u2rs.search.Search.upd_crank
  by_cases hcr : s.c.crank = true
  swap
  · simp only [hcr, Bool.false_eq_true, ite_false]; exact PSpec.ok keep
  simp only [hcr, ite_true]
  rcases hstep with ⟨hs, hliv, hH1⟩ | ⟨hs, hliv, hT1⟩
  · have hs0 : side = 0#i32 := Std.IScalar.eq_of_val_eq (by rw [hs]; rfl)
    have hs1 : side ≠ 1#i32 := by rw [hs0]; decide
    simp only [hs0, ite_true]
    by_cases he5 : e = 5#i32
    swap
    · have : (0#i32 : Std.I32) ≠ 1#i32 := by decide
      simp only [he5, this, ite_false]; exact PSpec.ok keep
    simp only [he5, ite_true]
    have he5v : e.val = 5 := by rw [he5]; rfl
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = li.val - 1) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro j hj
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = -s.nt.val) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro i hi
    by_cases hge : j >= i
    swap
    · simp only [hge, ite_false]; exact PSpec.ok keep
    simp only [hge, ite_true]
    have hjr : -(T : Int) ≤ j.val ∧ j.val < H := by
      have : i.val ≤ j.val := by scalar_tac
      omega
    refine PSpec.bind_spec (lt_spec s j (by omega)) ?_
    intro i1 hi1
    by_cases hlt4 : i1 < 4#i32
    swap
    · simp only [hlt4, ite_false]; exact PSpec.ok keep
    simp only [hlt4, ite_true]
    have hb4 : i1.val < 4 := by scalar_tac
    have hb0 : 0 ≤ i1.val := by rw [hi1]; exact hsmall _ hjr.1 hjr.2
    refine PSpec.bind_spec (scan_back hw hL i1 j hjr) ?_
    rintro ⟨k, j1⟩ ⟨hk0, hj1, hj1lo, hall, hstop⟩
    simp only at hk0 hj1 hj1lo hall hstop ⊢
    have hk1 : 1 ≤ k.val := by
      apply Int.not_lt.1
      intro hk
      have e1 : j1.val = j.val := by omega
      exact hstop (by omega) (by rw [e1, hi1])
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = -s.nt.val) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro i2 hi2
    by_cases hge2 : j1 >= i2
    swap
    · simp only [hge2, ite_false, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true]; exact PSpec.ok keep
    have hj1T : -(T : Int) ≤ j1.val := by
      have : i2.val ≤ j1.val := by scalar_tac
      omega
    simp only [hge2, ite_true, Std.bind_assoc]
    refine PSpec.bind_spec (lt_spec s j1 (by omega)) ?_
    intro i3 hi3
    by_cases h34 : i3 = 4#i32
    swap
    · simp only [h34, ite_false, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true]; exact PSpec.ok keep
    simp only [h34, ite_true, bind_ok, Std.uncurry_apply_pair]
    have h34v : (s.lb.val[(60 + j1.val).toNat]!).val = 4 := by rw [← hi3, h34]; rfl
    refine PSpec.bind_spec (pp_spec s j1 (by omega)) ?_
    intro base hbase
    have hbv : base.val = (Pv w (idx w j1.val) : Int) := by rw [hbase]; exact hL.pos _ hj1T (by omega)
    have hd5 : (s.lb.val[(60 + (j1.val + k.val + 1)).toNat]!).val = 5 := by
      rw [show j1.val + k.val + 1 = li.val by omega, hL.letters _ hli.1 hli.2, ← hev, he5v]
    refine PSpec.bind (fun x hx => ?_)
    have hrows := rowsOf j1.val k i1 base hj1T (by omega) hk1 hb0 hb4 h34v
      (fun m h1 h2 => hall m h1 (by omega)) hd5 hbv x hx
    obtain ⟨s1, n1, dead⟩ := x
    obtain ⟨hd, hA, hn, hm⟩ := hrows
    simp only at hd hA hn hm
    subst hd
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
    exact PSpec.ok ⟨rfl, hA, hn, hm⟩
  · have hs1 : side = 1#i32 := Std.IScalar.eq_of_val_eq (by rw [hs]; rfl)
    have hs0 : side ≠ 0#i32 := by rw [hs1]; decide
    have h10 : (1#i32 : Std.I32) ≠ 0#i32 := by decide
    simp only [hs1, h10, ite_true, ite_false]
    by_cases he4 : e = 4#i32
    swap
    · simp only [he4, ite_false]; exact PSpec.ok keep
    simp only [he4, ite_true]
    have he4v : e.val = 4 := by rw [he4]; rfl
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = li.val + 1) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro j hj
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = s.nh.val - 1) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro i hi
    by_cases hle : j <= i
    swap
    · simp only [hle, ite_false]; exact PSpec.ok keep
    simp only [hle, ite_true]
    have hjr : -(T : Int) ≤ j.val ∧ j.val < H := by
      have : j.val ≤ i.val := by scalar_tac
      omega
    refine PSpec.bind_spec (lt_spec s j (by omega)) ?_
    intro i1 hi1
    by_cases hlt4 : i1 < 4#i32
    swap
    · simp only [hlt4, ite_false]; exact PSpec.ok keep
    simp only [hlt4, ite_true]
    have hb4 : i1.val < 4 := by scalar_tac
    have hb0 : 0 ≤ i1.val := by rw [hi1]; exact hsmall _ hjr.1 hjr.2
    refine PSpec.bind_spec (scan_fwd hw hL i1 j ⟨hjr.1, by omega⟩) ?_
    rintro ⟨k, j1⟩ ⟨hk0, hj1, hj1hi, hall, hstop⟩
    simp only at hk0 hj1 hj1hi hall hstop ⊢
    have hk1 : 1 ≤ k.val := by
      apply Int.not_lt.1
      intro hk
      have e1 : j1.val = j.val := by omega
      exact hstop (by omega) (by rw [e1, hi1])
    refine PSpec.bind_spec (P := fun z : Std.I32 => z.val = s.nh.val - 1) (by step as ⟨z, hz⟩; scalar_tac) ?_
    intro i2 hi2
    by_cases hle2 : j1 <= i2
    swap
    · simp only [hle2, ite_false, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true]; exact PSpec.ok keep
    have hj1H : j1.val < H := by
      have : j1.val ≤ i2.val := by scalar_tac
      omega
    simp only [hle2, ite_true, Std.bind_assoc]
    refine PSpec.bind_spec (lt_spec s j1 (by omega)) ?_
    intro i3 hi3
    by_cases h35 : i3 = 5#i32
    swap
    · simp only [h35, ite_false, bind_ok, Std.uncurry_apply_pair, Bool.false_eq_true]; exact PSpec.ok keep
    simp only [h35, ite_true, bind_ok, Std.uncurry_apply_pair]
    have h35v : (s.lb.val[(60 + j1.val).toNat]!).val = 5 := by rw [← hi3, h35]; rfl
    refine PSpec.bind_spec (pp_spec s li (by omega)) ?_
    intro base hbase
    have hbv : base.val = (Pv w (idx w li.val) : Int) := by rw [hbase]; exact hL.pos _ hli.1 (by omega)
    have hu : (s.lb.val[(60 + li.val).toNat]!).val = 4 := by rw [hL.letters _ hli.1 hli.2, ← hev, he4v]
    have hd5 : (s.lb.val[(60 + (li.val + k.val + 1)).toNat]!).val = 5 := by
      rw [show li.val + k.val + 1 = j1.val by omega]; exact h35v
    rw [rows_loop5]
    refine PSpec.bind (fun x hx => ?_)
    have hrows := rowsOf li.val k i1 base hli.1 (by omega) hk1 hb0 hb4 hu
      (fun m h1 h2 => hall m (by omega) (by omega)) hd5 hbv x hx
    obtain ⟨s1, n1, dead⟩ := x
    obtain ⟨hd, hA, hn, hm⟩ := hrows
    simp only at hd hA hn hm
    subst hd
    simp only [Std.uncurry_apply_pair, Bool.false_eq_true, ite_false]
    exact PSpec.ok ⟨rfl, hA, hn, hm⟩

end U2rs.Face
