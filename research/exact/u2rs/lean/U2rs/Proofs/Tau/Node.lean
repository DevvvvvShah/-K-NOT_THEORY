import U2rs.Proofs.Tau.Upd
import U2rs.Proofs.Tau.Frame
import U2rs.Proofs.PSpec
/-! # `upd_tau` on the node of a representative word: the whole rule

The statement is about the runs that return (`PSpec`), so it asks for no room in the tables or the counters. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Tau
open U2rs.Face U2rs.Plane

/-- the state shows the node of `w` with `H` head and `T` tail letters, ends included -/
structure TauNode (s : Srch) (w : List Nat) (H T : Nat) : Prop extends FaceNode s w H T where
  hd : s.hd.val = (Pv w H : Int)
  tl : s.tl.val = (Pv w (w.length - T) : Int)

/-- the ray obligation: well formed, with a site that is a vertex of the gap, all sites on the line y = z = 0 -/
structure RayOb (w : List Nat) (H T : Nat) (ob : u2rs.search.Ob) : Prop where
  new : NewOb w H T ob
  line : ∀ u < ob.cnt.val, L42.cy (ob.site.val[u]!).val.toNat = 0 ∧ L42.cz (ob.site.val[u]!).val.toNat = 0
  c1y : (ob.c1.val[1]!).val = 0
  c1z : (ob.c1.val[2]!).val = 0

/-- what the plane rules know when `-tauz -stair` is on: the book of the chain and the maths (`Rep`), and the
polygon is not flat -/
structure ZrHyp (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  up : ∃ t, t < w.length ∧ 0 < (vtx w t).z
  rep : Rep s w
  book : Book s (fun a => chainOf w a H T) (H + T)

/-- the ray obligation `nobs` was added as entry `nn` of row `t` -/
structure Added (s : Srch) (w : List Nat) (H T t nn : Nat) (p : (Bool × Std.Usize) × Srch) : Prop where
  count : p.1.2.val = nn + 1
  nobs : p.2.nobs.val = s.nobs.val + 1
  rayidx : p.2.rayidx.val = (s.nobs.val : Int)
  obs_len : p.2.obs.val.length = s.obs.val.length
  other : ∀ q, q ≠ s.nobs.val → p.2.obs.val[q]! = s.obs.val[q]!
  ob : RayOb w H T (p.2.obs.val[s.nobs.val]!)
  pend_len : p.2.pend.val.length = s.pend.val.length
  entry : pent p.2.pend t nn = (s.nobs.val : Int)
  keep : ∀ t' k, (t' ≠ t ∨ k ≠ nn) → pent p.2.pend t' k = pent s.pend t' k
  nozr : ¬ (s.c.tauz = true ∧ s.c.stair = true) → p.2.zr4 = s.zr4 ∧ p.2.nhi = s.nhi ∧ p.2.cdef = s.cdef
  zr : s.c.tauz = true → s.c.stair = true → p.2.zr4.val = 1 ∧ ZrHyp p.2 w H T

/-- nothing but the tau state (`tst`, `tk`, the counters) changed -/
structure Quiet (s : Srch) (nn : Std.Usize) (p : (Bool × Std.Usize) × Srch) : Prop where
  count : p.1.2 = nn
  same : p.2 = { s with tst := p.2.tst, tk := p.2.tk, st := p.2.st }

structure TauPost (s : Srch) (w : List Nat) (H T t : Nat) (nn : Std.Usize) (p : (Bool × Std.Usize) × Srch) : Prop where
  frame : p.2 = { s with tst := p.2.tst, tk := p.2.tk, st := p.2.st, obs := p.2.obs, pend := p.2.pend,
                         nobs := p.2.nobs, rayidx := p.2.rayidx, zr4 := p.2.zr4, nhi := p.2.nhi, cdef := p.2.cdef }
  cases : Quiet s nn p ∨ Added s w H T t nn.val p

theorem quiet_post {s : Srch} {w : List Nat} {H T t : Nat} {nn : Std.Usize} {p : (Bool × Std.Usize) × Srch}
    (h1 : p.1.2 = nn) (h2 : p.2 = { s with tst := p.2.tst, tk := p.2.tk, st := p.2.st }) : TauPost s w H T t nn p := by
  refine ⟨?_, Or.inl ⟨h1, h2⟩⟩
  rw [h2]

theorem hcast_val (x : Std.Usize) (h : x.val < 1000000) : (UScalar.hcast .I32 x).val = (x.val : Int) := by
  have := UScalar.hcast_inBounds_spec .I32 x (by scalar_tac)
  simpa [lift, WP.spec_ok] using this

/-- only the z planes see `zr4` -/
theorem owedP_zr (stair : Bool) (zr4 zr4' : Int) (a : Nat) (ha : a ≠ 2) (cr : Int → Int) (bad : Int → Bool)
    (mn mx : Int) : U2rs.Plane.owedP stair zr4 a cr bad mn mx = U2rs.Plane.owedP stair zr4' a cr bad mn mx := by
  have h : ∀ p, U2rs.Plane.reqB stair zr4 a bad mn mx p = U2rs.Plane.reqB stair zr4' a bad mn mx p := by
    intro p; unfold U2rs.Plane.reqB; simp [ha]
  unfold U2rs.Plane.owedP U2rs.Plane.owedK; simp only [h]

theorem index_mut_ok {α : Type} {n : Std.Usize} {a : Std.Array α n} {i : Std.Usize} {p : α × (α → Std.Array α n)}
    (h : Std.Array.index_mut_usize a i = ok p) : i.val < a.val.length ∧ p.2 = a.set i := by
  unfold Std.Array.index_mut_usize at h
  obtain ⟨x, hx, h⟩ := U2rs.ok_bind_inv h
  have h' := Aeneas.Std.Result.ok_injective h
  refine ⟨?_, by rw [← h']⟩
  unfold Std.Array.index_usize at hx
  cases e : a[i]? with
  | none => rw [e] at hx; simp at hx
  | some v =>
    have hv : a.val[i.val]? = some v := by simpa using e
    exact (List.getElem?_eq_some_iff.mp hv).1

/-- **The tau rule never cuts the node of a representative word** (for the runs that return). -/
theorem upd_tau_pspec (s : Srch) (w : List Nat) (H T : Nat) (t : Std.Usize) (r1 : Std.I32) (nn : Std.Usize)
    (hL : TauNode s w H T) (hs : Survive w) (hτ : TauOK w) (hlen : w.length ≤ 50)
    (ht : t.val = H + T) (ht1 : 1 ≤ t.val) (hr1 : r1.val = (w.length - H - T : Int))
    (hnn : nn.val ≤ 224) (hobl : s.obs.val.length = 224) (hnobs : s.nobs.val ≤ 224) (hpend : t.val < s.pend.val.length)
    (hzr : s.c.tauz = true → s.c.stair = true → ZrHyp s w H T) :
    PSpec (u2rs.search.Search.upd_tau s t r1 nn) (fun p => p.1.1 = true ∧ TauPost s w H T t.val nn p ∧
      p.1.2.val ≤ 224 ∧ p.2.nobs.val ≤ 224) := by
  have hg := hL.gap
  have ht2 : t.val < 58 := by omega
  have hnob2 : s.nobs.val < 1000000 := by omega
  have stop : ∀ (y : Srch), y = { s with tst := y.tst, tk := y.tk, st := y.st } → y.nobs = s.nobs →
      PSpec (ok ((true, nn), y)) (fun p => p.1.1 = true ∧ TauPost s w H T t.val nn p ∧
        p.1.2.val ≤ 224 ∧ p.2.nobs.val ≤ 224) := by
    intro y hy hn
    exact PSpec.ok ⟨rfl, quiet_post rfl hy, hnn, by show y.nobs.val ≤ 224; rw [hn]; exact hnobs⟩
  unfold u2rs.search.Search.upd_tau
  by_cases ct : (s.c.tau != 0#i32) = true
  swap
  · rw [if_neg ct]; exact stop _ rfl rfl
  rw [if_pos ct]
  have htst : s.tst.val.length = 58 := s.tst.property
  refine PSpec.bind (fun i _ => ?_)
  refine PSpec.bind (fun i1 _ => ?_)
  refine PSpec.bind (fun a _ => ?_)
  refine PSpec.bind (fun i2 _ => ?_)
  by_cases cm : i2 = (-1)#i32
  swap
  · rw [if_neg cm]; exact stop _ rfl rfl
  rw [if_pos cm]
  have hL' : FaceNode { s with tst := a } w H T :=
    ⟨hL.hn, hL.hH, hL.hT, hL.gap, hL.letters, hL.pos, hL.occ_len, hL.allowed_len, hL.occR, hL.alw⟩
  refine PSpec.bind_spec (tau_dec_spec _ w H T hL' hs.1 hlen) ?_
  rintro ⟨d, self1⟩ ⟨hfr, hrange, hone⟩
  dsimp only at hfr hrange hone ⊢
  simp only [Std.uncurry]
  obtain ⟨k, rfl⟩ : ∃ k, self1 = { s with tst := a, tk := k } := ⟨self1.tk, hfr⟩
  dsimp only at hone ⊢
  by_cases cd : (d != (-1)#i32) = true
  swap
  · rw [if_neg cd]; exact stop _ rfl rfl
  rw [if_pos cd]
  have hat : t.val < a.val.length := by
    have : a.val.length = 58 := by simp
    omega
  refine PSpec.bind (fun p0 hp0 => ?_)
  obtain ⟨x0, back0⟩ := p0
  simp only [Std.uncurry_apply_pair, Std.uncurry]
  by_cases d1 : d = 1#i32
  swap
  · rw [if_neg d1]; exact stop _ rfl rfl
  rw [if_pos d1]
  obtain ⟨hk, hkH, hbig⟩ := hone (by rw [d1]; rfl)
  have h4 := hs.1.1
  have hkN := leadE_lt w (by omega) hs.1.2.2.1
  refine PSpec.bind (fun i3 _ => ?_)
  refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = k.val + 1) (by step as ⟨y, hy⟩; omega) (fun x hx => ?_)
  have hxv : x.val = leadE w + 1 := by omega
  refine PSpec.bind_spec (hit_loop
    { s with tst := back0 0#i32, tk := k, st := { s.st with taudec := i3 } } (by exact hL.occ_len) x (by omega))
    (fun hit hhit => ?_)
  cases hit with
  | true =>
    simp only [ite_true]
    exact stop _ rfl rfl
  | false =>
    simp only [Bool.false_eq_true, ite_false]
    have hfree := hhit rfl
    have hray := ray_of_big hs hτ hbig
    obtain ⟨j, hj, hy, hz, hxj⟩ := ray_vertex hray
    have hVB := vtx_VB hs (by omega) (m := j) (by omega)
    have hVx : (vtx w j).x.natAbs ≤ 25 := hVB.1.2.1
    have eV : vtx w j = ⟨(vtx w j).x, 0, 0⟩ := L42.SP.V3.ext' rfl hy hz
    have hPj : (Pv w j : Int) = 14368 + (vtx w j).x := by
      unfold Pv; rw [eV]; exact ORG_add_pk _ (by omega)
    -- the ray vertex is in the gap
    have hocc : (s.occ.val[Pv w j]!).val = 0 := by
      have h := hfree (vtx w j).x (by omega) (by omega)
      rwa [show (14368 + (vtx w j).x).toNat = Pv w j by omega] at h
    have hPjlt : Pv w j < 131072 := by omega
    have hgap : H < j ∧ j < w.length - T := by
      have hno : ¬ (j ≤ H ∨ w.length - T ≤ j) := fun h =>
        (hL.occR _ hPjlt).2 ⟨j, h, by omega, rfl⟩ hocc
      omega
    refine PSpec.bind (fun p1 hp1 => ?_)
    obtain ⟨o, back1⟩ := p1
    obtain ⟨hnobs', -, hback1⟩ := vec_index_mut_inv hp1
    dsimp only at hback1
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = k.val + 1) (by step as ⟨y, hy⟩; omega) (fun x1 hx1 => ?_)
    set v0 := back1 { o with cnt := 0#usize } with hv0
    have hv0s : v0 = s.obs.set s.nobs { o with cnt := 0#usize } := by rw [hv0, hback1]
    have hv0len : v0.val.length = s.obs.val.length := by rw [hv0s]; simp [alloc.vec.Vec.set_val_eq]
    have hv0o : ∀ q, q ≠ s.nobs.val → v0.val[q]! = s.obs.val[q]! := by
      intro q hq; rw [hv0s]
      simp [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm hq]
    have hv0c : (v0.val[s.nobs.val]!).cnt.val = 0 := by
      rw [hv0s]; simp [alloc.vec.Vec.set_val_eq, hnobs']
    have hPH : Pv w H < 131072 := by
      have := (vtx_VB hs (by omega) (m := H) (by omega)).inB
      unfold Pv pk; unfold InB at this; omega
    have hPT : Pv w (w.length - T) < 131072 := by
      have := (vtx_VB hs (by omega) (m := w.length - T) (by omega)).inB
      unfold Pv pk; unfold InB at this; omega
    have hhd := hL.hd
    have htl := hL.tl
    refine PSpec.bind_spec (sites_loop
      { s with tst := back0 0#i32, tk := k, st := { s.st with taudec := i3 } } (by exact hL.allowed_len)
      (show 0 ≤ s.hd.val ∧ s.hd.val < 131072 by omega) (show 0 ≤ s.tl.val ∧ s.tl.val < 131072 by omega)
      r1 s.nobs v0 (by omega) hv0c x1 (by omega)) (fun v1 hv1 => ?_)
    obtain ⟨xe, hxe, inv, hxe2⟩ := hv1
    -- the ray vertex is one of the collected sites
    have halw : (s.allowed.val[Pv w j]!).val ≠ 0 := by
      apply (hL.alw _ hPjlt).2
      unfold Pv; rw [eV]; exact ray_allowed _ (by omega) (by omega)
    have hreach : (L42.mdist (Pv w H) (Pv w j) : Int) + L42.mdist (Pv w j) (Pv w (w.length - T)) ≤ r1.val := by
      unfold Pv
      rw [mdist_pk (vtx_VB hs (by omega) (m := H) (by omega)).inB hVB.inB,
        mdist_pk hVB.inB (vtx_VB hs (by omega) (m := w.length - T) (by omega)).inB]
      have h1 := l1_le_of_le (w := w) (i := H) (j := j) (by omega) (by omega)
      have h2 := l1_le_of_le (w := w) (i := j) (j := w.length - T) (by omega) (by omega)
      unfold L42.Face.l1 at h1 h2
      omega
    have hmem : ∃ u < (v1.val[s.nobs.val]!).cnt.val, ((v1.val[s.nobs.val]!).site.val[u]!).val = (Pv w j : Int) := by
      have e : (14368 + (vtx w j).x).toNat = Pv w j := by omega
      have h := inv.seen (vtx w j).x (by omega) (by omega) (by omega)
      simp only [e] at h
      rw [show s.hd.val.toNat = Pv w H by omega, show s.tl.val.toNat = Pv w (w.length - T) by omega] at h
      obtain ⟨u, hu, hv⟩ := h halw hreach
      exact ⟨u, hu, by rw [hv]; omega⟩
    have hv1len : v1.val.length = s.obs.val.length := by rw [inv.len, hv0len]
    have hv1o : s.nobs.val < v1.val.length := by omega
    refine PSpec.bind_spec (P := fun o1 => o1 = v1.val[s.nobs.val]!) (by
      step as ⟨o1, ho1⟩
      rw [ho1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hv1o]; rfl) (fun o1 eo1 => ?_)
    have hcpos : 1 ≤ o1.cnt.val := by
      obtain ⟨u, hu, -⟩ := hmem
      rw [eo1]; omega
    have hcle : o1.cnt.val ≤ 56 := by
      have h1 := inv.cnt_le
      rw [eo1]; omega
    have hc0 : ¬ o1.cnt = 0#usize := fun h => by rw [h] at hcpos; simp at hcpos
    simp only [hc0, ite_false]
    refine PSpec.bind (fun i4 _ => ?_)
    refine PSpec.bind (fun p2 hp2 => ?_)
    obtain ⟨o2, back2⟩ := p2
    obtain ⟨-, eo2, hback2⟩ := vec_index_mut_inv hp2
    dsimp only at eo2 hback2
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    have hsites : ∀ u < o2.cnt.val, ∃ y : Int, (leadE w : Int) < y ∧ y ≤ 27 ∧
        (o2.site.val[u]!).val = 14368 + y := by
      intro u hu
      rw [eo2] at hu ⊢
      obtain ⟨y, y0, -, y2, hv⟩ := inv.sites u hu
      exact ⟨y, by omega, y2, hv⟩
    have hsiteR : ∀ u < o2.cnt.val, 0 ≤ (o2.site.val[u]!).val ∧ (o2.site.val[u]!).val < 131072 ∧
        allowedR (o2.site.val[u]!).val.toNat = true ∧ L42.cy (o2.site.val[u]!).val.toNat = 0 ∧
        L42.cz (o2.site.val[u]!).val.toNat = 0 := by
      intro u hu
      obtain ⟨y, y0, y1, hv⟩ := hsites u hu
      have hb : InB (⟨y, 0, 0⟩ : V3) := by unfold InB; simp only; omega
      have e : (o2.site.val[u]!).val.toNat = pk ⟨y, 0, 0⟩ := by
        have := ORG_add_pk y (by omega); omega
      refine ⟨by omega, by omega, ?_, ?_, ?_⟩
      · rw [e]; exact ray_allowed y (by omega) y1
      · rw [e, cy_pk hb]
      · rw [e, cz_pk hb]
    have ec : o2.cnt = o1.cnt := by rw [eo2, eo1]
    refine PSpec.bind_spec (ob_masks_spec2 o2 (by rw [ec]; exact hcpos) (by rw [ec]; exact hcle)
      (fun u hu => ⟨(hsiteR u hu).1, (hsiteR u hu).2.1⟩)) (fun o3 ho3 => ?_)
    obtain ⟨e3c, e3s, hmask, -, e3y, e3z⟩ := ho3
    have hray3 : RayOb w H T o3 := by
      refine ⟨⟨⟨by rw [e3c, ec]; exact hcpos, by rw [e3c, ec]; exact hcle,
        fun u hu => ?_, hmask⟩, j, hgap.1, hgap.2, ?_⟩, fun u hu => ?_, ?_, ?_⟩
      · rw [e3c] at hu; rw [e3s]; exact ⟨(hsiteR u hu).1, (hsiteR u hu).2.2.1⟩
      · obtain ⟨u, hu, hv⟩ := hmem
        refine ⟨u, by rw [e3c, eo2]; exact hu, by rw [e3s, eo2]; exact hv⟩
      · rw [e3c] at hu; rw [e3s]; exact ⟨(hsiteR u hu).2.2.2.1, (hsiteR u hu).2.2.2.2⟩
      · rw [e3y]; exact (hsiteR 0 (by rw [ec]; omega)).2.2.2.1
      · rw [e3z]; exact (hsiteR 0 (by rw [ec]; omega)).2.2.2.2
    refine PSpec.bind_spec (P := fun i : Std.I32 => i.val = (s.nobs.val : Int)) (by
      simp only [lift, WP.spec_ok]; exact hcast_val _ hnob2) (fun i5 hi5v => ?_)
    refine PSpec.bind (fun p3 hp3 => ?_)
    obtain ⟨a2, back3⟩ := p3
    obtain ⟨-, ea2, hback3⟩ := vec_index_mut_inv hp3
    dsimp only at ea2 hback3
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine PSpec.bind (fun p4 hp4 => ?_)
    obtain ⟨w0, back4⟩ := p4
    obtain ⟨hnn224, hback4⟩ := index_mut_ok hp4
    dsimp only at hback4
    have ha2len : a2.val.length = 224 := by simp
    have hnn' : nn.val < 224 := by omega
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine PSpec.bind_spec (P := fun i : Std.I32 => i.val = (s.nobs.val : Int)) (by
      simp only [lift, WP.spec_ok]; exact hcast_val _ hnob2) (fun i6 hi6v => ?_)
    refine PSpec.bind_spec (P := fun i : Std.Usize => i.val = nn.val + 1) (by step as ⟨y, hy⟩; omega) (fun nn1 hnn1 => ?_)
    refine PSpec.bind_spec (P := fun i : Std.Usize => i.val = s.nobs.val + 1) (by step as ⟨y, hy⟩; omega) (fun i7 hi7 => ?_)
    have hi7le : i7.val ≤ 224 := by omega
    have hnn1le : nn1.val ≤ 224 := by omega
    have hv2s : v2 = v1.set s.nobs o3 := by rw [hv2, hback2]
    have hv3s : v3 = s.pend.set t (a2.set nn i6) := by rw [hv3, hback3, hback4]
    set v2 := back2 o3 with hv2
    set v3 := back3 (back4 i6) with hv3
    have hv2s : v2 = v1.set s.nobs o3 := by rw [hv2, hback2]
    have hv3s : v3 = s.pend.set t (a2.set nn i6) := by rw [hv3, hback3, hback4]
    -- the parts of the post that do not depend on the z planes
    have add : ∀ (z : Std.I32) (nh cd : Std.Array Std.I32 3#usize) (st' : u2rs.search.Stats), (¬ (s.c.tauz = true ∧ s.c.stair = true) → z = s.zr4 ∧ nh = s.nhi ∧ cd = s.cdef) →
        (s.c.tauz = true → s.c.stair = true → z.val = 1 ∧
          ZrHyp { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := z, rayidx := i5, cdef := cd, nhi := nh } w H T) →
        TauPost s w H T t.val nn ((true, nn1), { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := z, rayidx := i5, cdef := cd, nhi := nh }) := by
      intro z nh cd st' hno hyes
      have hrow : (s.pend.val[t.val]!).val.length = 224 := by simp
      refine ⟨rfl, Or.inr ⟨by show nn1.val = _; omega, by show i7.val = _; omega, hi5v,
        by show v2.val.length = _; rw [hv2s]; simp [alloc.vec.Vec.set_val_eq, hv1len], ?_, ?_, ?_, ?_, ?_, hno, hyes⟩⟩
      · intro q hq
        show v2.val[q]! = _
        rw [hv2s]
        have : (v1.set s.nobs o3).val[q]! = v1.val[q]! := by
          simp [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm hq]
        rw [this, inv.other q hq, hv0o q hq]
      · show RayOb w H T (v2.val[s.nobs.val]!)
        have : v2.val[s.nobs.val]! = o3 := by
          rw [hv2s]; simp [alloc.vec.Vec.set_val_eq, hv1o]
        rw [this]; exact hray3
      · show v3.val.length = _
        rw [hv3s]; simp [alloc.vec.Vec.set_val_eq]
      · show pent v3 t.val nn.val = _
        have e : v3.val[t.val]! = a2.set nn i6 := by
          rw [hv3s]; simp [alloc.vec.Vec.set_val_eq, hpend]
        unfold pent
        rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega), if_pos rfl, hi6v]
      · intro t' k' h
        show pent v3 t' k' = pent s.pend t' k'
        unfold pent
        by_cases et : t' = t.val
        · have ek : k' ≠ nn.val := by
            rcases h with h | h
            · exact absurd et h
            · exact h
          have e : v3.val[t']! = a2.set nn i6 := by
            rw [et, hv3s]; simp [alloc.vec.Vec.set_val_eq, hpend]
          rw [e, et, ← ea2, Std.Array.set_val_eq]
          simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm ek]
        · have e : v3.val[t']! = s.pend.val[t']! := by
            rw [hv3s]; simp [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm et]
          rw [e]
    by_cases ctz : s.c.tauz = true
    swap
    · simp only [ctz, Bool.false_eq_true, ite_false]
      exact PSpec.ok ⟨rfl, add _ _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun h => absurd h ctz), hnn1le, hi7le⟩
    by_cases cst : s.c.stair = true
    swap
    · simp only [ctz, cst, Bool.false_eq_true, ite_true, ite_false]
      exact PSpec.ok ⟨rfl, add _ _ _ _ (fun _ => ⟨rfl, rfl, rfl⟩) (fun _ h => absurd h cst), hnn1le, hi7le⟩
    simp only [ctz, cst, ite_true]
    have Z := hzr ctz cst
    have hB := Z.book.toBookC
    have hR := Z.rep
    have hbounds : ∀ a, a < 3 → 0 ≤ owedS s a ∧ owedS s a ≤ 256 := fun a ha => owedS_bounds hB ha
    -- the second cut: the owed crossings with `zr4` set and level 1 reached still fit in the gap
    have fit : ∀ (nh : Std.Array Std.I32 3#usize) (s1 : Srch), s1.c = s.c → s1.zr4 = 1#i32 → s1.crs = s.crs →
        s1.badl = s.badl → s1.cmn = s.cmn → s1.cmx = s.cmx → s1.nlo = s.nlo → s1.nhi = nh → s1.cdef = s.cdef →
        ((nh = s.nhi ∧ 1 ≤ (s.nhi.val[2]!).val) ∨ (nh = s.nhi.set 2#usize 1#i32 ∧ (s.nhi.val[2]!).val < 1)) →
        u2rs.search.Search.owed s1 2#usize ⦃ i9 =>
          (∃ cd : Std.Array Std.I32 3#usize, cd = s.cdef.set 2#usize i9 ∧
            ZrHyp { s1 with cdef := cd } w H T ∧
            (cd.val[0]!).val = owedS s 0 ∧ (cd.val[1]!).val = owedS s 1 ∧ 0 ≤ (cd.val[2]!).val ∧
            (cd.val[2]!).val ≤ 256 ∧
            (cd.val[0]!).val + (cd.val[1]!).val + (cd.val[2]!).val ≤ r1.val) ⦄ := by
      intro nh s1 ec ez ecr eba emn emx elo ehi ecd hnh
      have hlen3 : s.nhi.val.length = 3 := by simp
      have hnhv : ∀ b, b < 3 → (nh.val[b]!).val = if b = 2 then max (s.nhi.val[2]!).val 1 else (s.nhi.val[b]!).val := by
        intro b hb
        rcases hnh with ⟨e, h1⟩ | e
        · rw [e]; split
          · rename_i h; subst h; omega
          · rfl
        · rw [e.1, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by simp)]
          by_cases hb2 : b = 2
          · rw [if_pos (by simpa using hb2), if_pos hb2]
            have := e.2
            show (1 : Int) = max (s.nhi.val[2]!).val 1
            omega
          · rw [if_neg (by simpa using hb2), if_neg hb2]
      have hB1 : BookC s1 (fun a => chainOf w a H T) (H + T) := by
        refine ⟨hB.n_le, hB.len, hB.rng, ?_, ?_, ?_, ?_, ?_⟩
        · intro a ha p h1 h2
          have : crF s1 a p = crF s a p := by unfold crF; rw [ecr]
          rw [this]; exact hB.cr a ha p h1 h2
        · rw [emn]; exact hB.mn
        · rw [emx]; exact hB.mx
        · rw [elo]; exact hB.nlo
        · intro a ha
          rw [ehi, hnhv a ha]
          split
          · have := hB.nhi 2 (by omega); omega
          · exact hB.nhi a ha
      have hR1 : Rep s1 w := by
        refine ⟨hR.poly, hR.plane, by rw [ec]; exact hR.outer,
          fun _ => tau_four hs (hR.outer cst) hray Z.up, ⟨by rw [elo]; exact hR.reach.lo, ?_⟩, ?_⟩
        · intro a ha h
          rw [ehi, hnhv a ha] at h ⊢
          split at h
          · rename_i e
            rw [if_pos e, e]
            by_cases h1 : 1 ≤ (s.nhi.val[2]!).val
            · obtain ⟨t', ht', hv⟩ := hR.reach.hi 2 (by omega) (by omega)
              exact ⟨t', ht', by omega⟩
            · obtain ⟨t', ht', hv⟩ := Z.up
              refine ⟨t', ht', ?_⟩
              have : crd 2 (vtx w t') = (vtx w t').z := rfl
              omega
          · rename_i e
            rw [if_neg e]
            exact hR.reach.hi a ha h
        · intro hst a ha c h1 h2 h3
          have : badF s1 a c = badF s a c := by unfold badF; rw [eba]
          exact hR.bad cst a ha c h1 h2 (this ▸ h3)
      refine WP.spec_mono (owed_spec s1 2#usize (by simp) (hB1.rngO (by simp))) (fun i9 hi9 => ?_)
      have hi9' : i9.val = owedS s1 2 := hi9
      have keep : ∀ a, a < 3 → a ≠ 2 → owedS s1 a = owedS s a := by
        intro a ha ha2
        have e1 : mnF s1 a = mnF s a := by unfold mnF; rw [emn, elo]
        have e2 : mxF s1 a = mxF s a := by unfold mxF; rw [emx, ehi, hnhv a ha, if_neg ha2]
        have e3 : crF s1 a = crF s a := by funext p; unfold crF; rw [ecr]
        have e4 : badF s1 a = badF s a := by funext p; unfold badF; rw [eba]
        unfold owedS
        rw [e1, e2, e3, e4, ec]
        exact owedP_zr _ _ _ a ha2 _ _ _ _
      have hcl : s.cdef.val.length = 3 := by simp
      have hcd : ∀ b, b < 3 → ((s.cdef.set 2#usize i9).val[b]!).val = owedS s1 b := by
        intro b hb
        rw [Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by simp)]
        by_cases hb2 : b = 2
        · subst hb2; rw [if_pos (by simp), hi9']
        · rw [if_neg (by simpa using hb2), keep b hb hb2]
          exact Z.book.cdef b hb
      have hsum := owedSum_le hR1 hg rfl hB1
      unfold owedSum at hsum
      have h2 := owedS_bounds hB1 (a := 2) (by omega)
      refine ⟨_, rfl, ⟨Z.up, ⟨hR1.poly, hR1.plane, hR1.outer, hR1.tau, ⟨hR1.reach.lo, hR1.reach.hi⟩, hR1.bad⟩,
        ⟨⟨hB1.n_le, hB1.len, hB1.rng, hB1.cr, hB1.mn, hB1.mx, hB1.nlo, hB1.nhi⟩, fun b hb => hcd b hb⟩⟩,
        ?_, ?_, ?_, ?_, ?_⟩
      · rw [hcd 0 (by omega), keep 0 (by omega) (by omega)]
      · rw [hcd 1 (by omega), keep 1 (by omega) (by omega)]
      · rw [hcd 2 (by omega)]; exact h2.1
      · rw [hcd 2 (by omega)]; exact h2.2
      · rw [hcd 0 (by omega), hcd 1 (by omega), hcd 2 (by omega)]; omega
    -- the two branches of the code: level 1 is new or already reached
    have run : ∀ (nh : Std.Array Std.I32 3#usize),
        ((nh = s.nhi ∧ 1 ≤ (s.nhi.val[2]!).val) ∨ (nh = s.nhi.set 2#usize 1#i32 ∧ (s.nhi.val[2]!).val < 1)) →
        ∀ st' : u2rs.search.Stats,
        PSpec (do
          let i9 ← u2rs.search.Search.owed { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := 1#i32, rayidx := i5, nhi := nh } 2#usize
          let a5 ← Std.Array.update s.cdef 2#usize i9
          let i10 ← Std.Array.index_usize a5 0#usize
          let i11 ← Std.Array.index_usize a5 1#usize
          let i12 ← i10 + i11
          let i13 ← Std.Array.index_usize a5 2#usize
          let i14 ← i12 + i13
          if i14 > r1 then
            ok ((false, nn1), { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := 1#i32, rayidx := i5, cdef := a5, nhi := nh })
          else
            ok ((true, nn1), { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := 1#i32, rayidx := i5, cdef := a5, nhi := nh }))
          (fun p => p.1.1 = true ∧ TauPost s w H T t.val nn p ∧ p.1.2.val ≤ 224 ∧ p.2.nobs.val ≤ 224) := by
      intro nh hnh st'
      refine PSpec.bind_spec (fit nh { s with obs := v2, nobs := i7, pend := v3, st := st', tst := back0 0#i32, tk := k, zr4 := 1#i32, rayidx := i5, nhi := nh } rfl rfl rfl rfl rfl rfl rfl rfl rfl hnh) (fun i9 hi9 => ?_)
      obtain ⟨cd, rfl, Z1, e0, e1, e2, e3, hle⟩ := hi9
      have b0 := hbounds 0 (by omega)
      have b1 := hbounds 1 (by omega)
      have hcl : (s.cdef.set 2#usize i9).val.length = 3 := by simp
      refine PSpec.bind_spec (P := fun a => a = s.cdef.set 2#usize i9) (by step; assumption) (fun a5 ha5 => ?_)
      subst ha5
      refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = ((s.cdef.set 2#usize i9).val[0]!).val) (by
        step as ⟨x, hx⟩; rw [hx, U2rs.gb _ _ (by omega)]) (fun i10 h10 => ?_)
      refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = ((s.cdef.set 2#usize i9).val[1]!).val) (by
        step as ⟨x, hx⟩; rw [hx, U2rs.gb _ _ (by omega)]) (fun i11 h11 => ?_)
      refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = i10.val + i11.val) (by step as ⟨y, hy⟩; omega) (fun i12 hi12 => ?_)
      refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = ((s.cdef.set 2#usize i9).val[2]!).val) (by
        step as ⟨x, hx⟩; rw [hx, U2rs.gb _ _ (by omega)]) (fun i13 h13 => ?_)
      refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = i12.val + i13.val) (by step as ⟨y, hy⟩; omega) (fun i14 hi14 => ?_)
      have hno : ¬ i14 > r1 := by
        intro h
        have : r1.val < i14.val := h
        omega
      simp only [hno, ite_false]
      exact PSpec.ok ⟨rfl, add _ _ _ _ (fun h => absurd ⟨ctz, cst⟩ h) (fun _ _ => ⟨rfl, Z1⟩), hnn1le, hi7le⟩
    refine PSpec.bind_spec (P := fun x : Std.I32 => x.val = (s.nhi.val[2]!).val) (by
      step as ⟨x, hx⟩; rw [hx, U2rs.gb _ _ (by simp)]) (fun i8 h8 => ?_)
    by_cases c8 : i8 < 1#i32
    · have c8' : (s.nhi.val[2]!).val < 1 := by
        have : i8.val < 1 := c8
        omega
      simp only [c8, ite_true]
      refine PSpec.bind_spec (P := fun a => a = s.nhi.set 2#usize 1#i32) (by step; assumption) (fun a3 ha3 => ?_)
      exact run a3 (Or.inr ⟨ha3, c8'⟩) _
    · have c8' : 1 ≤ (s.nhi.val[2]!).val := by
        have : ¬ i8.val < 1 := fun h => c8 h
        omega
      simp only [c8, ite_false]
      exact run s.nhi (Or.inl ⟨rfl, c8'⟩) _

end U2rs.Tau
