import U2rs.Proofs.Face.Base
import U2rs.Proofs.PSpec

/-! Part 1 of 3 of `U2rs.Proofs.Face.Crank` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Face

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
  have h48 := hw.lenMax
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
        have h1 : t.val ≤ maxN% - 2 := by omega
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

end Face
end U2rs
