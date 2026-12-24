import U2rs.Proofs.Tau.Dec
import U2rs.Proofs.Face.Crank
import U2rs.Proofs.Plane.Step
/-! # `upd_tau` on the node of a representative word

`upd_tau_pspec` (Tau/Node.lean): with `-tau 1` (indeed for every value of `c.tau`) a run of `upd_tau` that returns
does not cut the node of a representative word (`Survive`, `TauOK`).  When it adds the ray
obligation, that obligation is well formed, has a site that is a vertex of the gap, and all its sites lie on
the line y = z = 0.  With `-tauz -stair` it sets `zr4`, and then the book keeping of the plane rules stays
right (`Book`, `Rep`, whose `tau` field -- four crossings of z = 1/2 -- is proved here) and the sum of the
owed crossings stays within the letters left, so the second cut of the rule does not fire either. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Tau
open U2rs.Face U2rs.Plane

theorem mdist_le_400 (a b : Nat) (ha : a < 131072) (hb : b < 131072) : (L42.mdist a b : Int) ≤ 400 := by
  have h : ∀ u v : Nat, L42.absd u v ≤ u + v := fun u v => by unfold L42.absd; split <;> omega
  unfold L42.mdist
  have h1 := h (a % 64) (b % 64)
  have h2 := h ((a / 64) % 64) ((b / 64) % 64)
  have h3 := h (a / 4096) (b / 4096)
  omega

/-! ## The vertex on the ray -/

theorem l1_le_of_le {w : List Nat} {i j : Nat} (h : i ≤ j) (hj : j ≤ w.length) :
    L42.Face.l1 (vtx w i) (vtx w j) ≤ j - i := by
  unfold L42.Face.l1
  exact vtx_dist' h hj

theorem ORG_add_pk (x : Int) (h0 : 0 ≤ x) : (pk ⟨x, 0, 0⟩ : Int) = 14368 + x := by
  unfold pk; simp only; omega

theorem ray_allowed (x : Int) (h0 : 0 < x) (h1 : x ≤ 27) : allowedR (pk ⟨x, 0, 0⟩) = true := by
  have hb : InB (⟨x, 0, 0⟩ : V3) := by
    unfold InB; simp only; omega
  have ex := cx_pk hb
  have ey := cy_pk hb
  have ez := cz_pk hb
  have hlt : pk (⟨x, 0, 0⟩ : V3) < L42.NS := by unfold pk L42.NS; simp only; omega
  unfold allowedR
  rw [ex, ey, ez]
  simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true]
  refine ⟨⟨⟨⟨hlt, Or.inr ⟨trivial, Or.inr ⟨trivial, h0⟩⟩⟩, by omega⟩, by simp⟩, by omega⟩

/-! ## The loop that looks for an occupied cell of the ray -/

theorem hit_loop (S : Srch) (hocc : S.occ.val.length = 131072) (x0 : Std.I32) (hx0 : 0 ≤ x0.val ∧ x0.val ≤ 60) :
    u2rs.search.Search.upd_tau_loop0 S.c S.allowed S.occ S.cinf S.cobl S.pb S.lb S.nh S.nt S.cnt S.fa S.la S.obs
      S.nobs S.pend S.npend S.ws S.nwit S.tour_giveup S.st.ntest S.st.nodes S.st.closed S.st.cand S.st.surv
      S.st.bfs_over S.st.giveup S.st.taudec S.st.tauob S.st.tauleaf S.st.w3calls S.st.w3wit S.st.w3wit2
      S.st.w3d1 S.st.w3dead S.st.w3full S.st.w3fullray S.st.w3over S.st.w3overray S.st.w3states S.st.w3ray
      S.st.w3r S.st.kh S.red S.out S.hd S.tl S.tst S.zr4 S.rayidx S.tk S.crs S.cmn S.cmx S.cdef S.nlo S.nhi S.badl
      S.runm S.aot_l S.occ_clean S.dirs S.pos S.code S.split_depth S.replay_len S.replay S.collect_on
      S.collected S.gw S.scr false x0 ⦃ r => r = false → ∀ x : Int, x0.val ≤ x → x ≤ 27 → (S.occ.val[(14368 + x).toNat]!).val = 0 ⦄ := by
  unfold u2rs.search.Search.upd_tau_loop0
  apply loop.spec_decr_nat (fun p : Bool × Std.I32 => (61 - p.2.val).toNat)
    (fun p => x0.val ≤ p.2.val ∧ p.2.val ≤ 61 ∧
      (p.1 = false → ∀ x : Int, x0.val ≤ x → x < p.2.val → x ≤ 27 → (S.occ.val[(14368 + x).toNat]!).val = 0))
  · rintro ⟨hit, x⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.upd_tau_loop0.body
    by_cases hle : x <= 27#i32
    · have hle' : x.val ≤ 27 := by scalar_tac
      simp only [hle, ite_true]
      cases hit with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        refine WP.spec_bind ORG_spec (fun org horg => ?_)
        step as ⟨i33, hi33⟩
        refine WP.spec_bind (occupied_spec _ i33 (by omega) hocc) (fun b hb => ?_)
        have e : i33.val.toNat = (14368 + x.val).toNat := by omega
        have fin : ∀ hit1 : Bool, (hit1 = false → (S.occ.val[(14368 + x.val).toNat]!).val = 0) →
            ∀ x1 : Std.I32, x1.val = x.val + 1 →
            (hit1 = false → ∀ y : Int, x0.val ≤ y → y < x1.val → y ≤ 27 → (S.occ.val[(14368 + y).toNat]!).val = 0) := by
          intro hit1 h x1 hx1 hf y y0 y1 y2
          by_cases ey : y = x.val
          · rw [ey]; exact h hf
          · exact hinv rfl y y0 (by omega) y2
        cases b with
        | true =>
          simp only [ite_true, bind_ok]
          step as ⟨x1, hx1⟩
          refine ⟨by omega, by omega, fin true (by simp) x1 hx1, by omega⟩
        | false =>
          have h0' : (S.occ.val[(14368 + x.val).toNat]!).val = 0 := by
            rw [← e]
            exact Decidable.byContradiction fun h => by
              have : false = true := hb.trans (decide_eq_true h)
              exact Bool.false_ne_true this
          simp only [Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨x1, hx1⟩
          refine ⟨by omega, by omega, fun _ => fin false (fun _ => h0') x1 hx1 rfl, by omega⟩
    · have hle' : 27 < x.val := by scalar_tac
      simp only [hle, ite_false, WP.spec_ok]
      intro hf y y0 y1
      exact hinv hf y y0 (by omega) y1
  · exact ⟨by simp, by dsimp only; omega, fun _ y y0 y1 => absurd y1 (by dsimp only; omega)⟩

/-! ## The loop that collects the sites of the ray -/

/-- what the site list of the ray obligation satisfies after the cells below `x` -/
structure SitesInv (S : Srch) (r1 x0 : Int) (oi : Nat) (v0 v : alloc.vec.Vec u2rs.search.Ob) (x : Int) : Prop where
  len : v.val.length = v0.val.length
  other : ∀ q, q ≠ oi → v.val[q]! = v0.val[q]!
  cnt_le : (((v.val[oi]!).cnt.val : Nat) : Int) ≤ x - x0
  sites : ∀ u < (v.val[oi]!).cnt.val, ∃ y : Int, x0 ≤ y ∧ y < x ∧ y ≤ 27 ∧ ((v.val[oi]!).site.val[u]!).val = 14368 + y
  seen : ∀ y : Int, x0 ≤ y → y < x → y ≤ 27 → (S.allowed.val[(14368 + y).toNat]!).val ≠ 0 →
    (L42.mdist S.hd.val.toNat (14368 + y).toNat : Int) + L42.mdist (14368 + y).toNat S.tl.val.toNat ≤ r1 →
    ∃ u < (v.val[oi]!).cnt.val, ((v.val[oi]!).site.val[u]!).val = 14368 + y

theorem sites_loop (S : Srch) (hal : S.allowed.val.length = 131072) (hhd : 0 ≤ S.hd.val ∧ S.hd.val < 131072)
    (htl : 0 ≤ S.tl.val ∧ S.tl.val < 131072) (r1 : Std.I32) (oi : Std.Usize) (v0 : alloc.vec.Vec u2rs.search.Ob)
    (hoi : oi.val < v0.val.length) (hc0 : (v0.val[oi.val]!).cnt.val = 0) (x0 : Std.I32) (hx0 : 1 ≤ x0.val ∧ x0.val ≤ maxN%) :
    u2rs.search.Search.upd_tau_loop1 S.c S.allowed S.occ S.cinf S.cobl S.pb S.lb S.nh S.nt S.cnt S.fa S.la v0
      S.nobs S.pend S.npend S.ws S.nwit S.tour_giveup S.st.ntest S.st.nodes S.st.closed S.st.cand S.st.surv
      S.st.bfs_over S.st.giveup S.st.taudec S.st.tauob S.st.tauleaf S.st.w3calls S.st.w3wit S.st.w3wit2
      S.st.w3d1 S.st.w3dead S.st.w3full S.st.w3fullray S.st.w3over S.st.w3overray S.st.w3states S.st.w3ray
      S.st.w3r S.st.kh S.red S.out S.hd S.tl S.tst S.zr4 S.rayidx S.tk S.crs S.cmn S.cmx S.cdef S.nlo S.nhi S.badl
      S.runm S.aot_l S.occ_clean S.dirs S.pos S.code S.split_depth S.replay_len S.replay S.collect_on
      S.collected S.gw S.scr r1 oi x0 ⦃ v => ∃ x : Int, 27 < x ∧ SitesInv S r1.val x0.val oi.val v0 v x ∧ x ≤ maxN% + 1 ⦄ := by
  unfold u2rs.search.Search.upd_tau_loop1
  apply loop.spec_decr_nat (fun p : alloc.vec.Vec u2rs.search.Ob × Std.I32 => (61 - p.2.val).toNat)
    (fun p => x0.val ≤ p.2.val ∧ p.2.val ≤ max x0.val 28 ∧ SitesInv S r1.val x0.val oi.val v0 p.1 p.2.val)
  · rintro ⟨v, x⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    have hoiv : oi.val < v.val.length := by rw [hinv.len]; exact hoi
    unfold u2rs.search.Search.upd_tau_loop1.body
    by_cases hle : x <= 27#i32
    · have hle' : x.val ≤ 27 := by scalar_tac
      simp only [hle, ite_true]
      refine WP.spec_bind ORG_spec (fun org horg => ?_)
      step as ⟨s1, hs1⟩
      have hs1v : s1.val = 14368 + x.val := by omega
      refine WP.spec_bind (is_allowed_spec _ s1 (by omega) hal) (fun b hb => ?_)
      have e : s1.val.toNat = (14368 + x.val).toNat := by omega
      -- the invariant at x + 1, once x itself is accounted for
      have next : ∀ v' : alloc.vec.Vec u2rs.search.Ob, v'.val.length = v0.val.length →
          (∀ q, q ≠ oi.val → v'.val[q]! = v0.val[q]!) →
          (((v'.val[oi.val]!).cnt.val : Nat) : Int) ≤ x.val + 1 - x0.val →
          (∀ u < (v'.val[oi.val]!).cnt.val, ∃ y : Int, x0.val ≤ y ∧ y < x.val + 1 ∧ y ≤ 27 ∧
            ((v'.val[oi.val]!).site.val[u]!).val = 14368 + y) →
          (∀ u < (v.val[oi.val]!).cnt.val, ∃ u' < (v'.val[oi.val]!).cnt.val,
            ((v'.val[oi.val]!).site.val[u']!).val = ((v.val[oi.val]!).site.val[u]!).val) →
          ((S.allowed.val[(14368 + x.val).toNat]!).val ≠ 0 →
            (L42.mdist S.hd.val.toNat (14368 + x.val).toNat : Int) + L42.mdist (14368 + x.val).toNat S.tl.val.toNat ≤ r1.val →
            ∃ u < (v'.val[oi.val]!).cnt.val, ((v'.val[oi.val]!).site.val[u]!).val = 14368 + x.val) →
          ∀ x1 : Std.I32, x1.val = x.val + 1 →
          SitesInv S r1.val x0.val oi.val v0 v' x1.val := by
        intro v' l o c st keep new x1 hx1
        refine ⟨l, o, by omega, fun u hu => by rw [hx1]; exact st u hu, fun y y0 y1 y2 ha hd => ?_⟩
        by_cases ey : y = x.val
        · subst ey; exact new ha hd
        · obtain ⟨u, hu, hv⟩ := hinv.seen y y0 (by omega) y2 ha hd
          obtain ⟨u', hu', hv'⟩ := keep u hu
          exact ⟨u', hu', hv'.trans hv⟩
      -- x is not a site
      have skip : ((S.allowed.val[(14368 + x.val).toNat]!).val ≠ 0 →
            (L42.mdist S.hd.val.toNat (14368 + x.val).toNat : Int) + L42.mdist (14368 + x.val).toNat S.tl.val.toNat ≤ r1.val →
            False) → ∀ x1 : Std.I32, x1.val = x.val + 1 → SitesInv S r1.val x0.val oi.val v0 v x1.val := by
        intro h
        refine next v hinv.len hinv.other (by have := hinv.cnt_le; omega) (fun u hu => ?_)
          (fun u hu => ⟨u, hu, rfl⟩) (fun ha hd => (h ha hd).elim)
        obtain ⟨y, y0, y1, y2, hv⟩ := hinv.sites u hu
        exact ⟨y, y0, by omega, y2, hv⟩
      cases b with
      | false =>
        have h0' : (S.allowed.val[(14368 + x.val).toNat]!).val = 0 := by
          rw [← e]
          exact Decidable.byContradiction fun h => by
            have : false = true := hb.trans (decide_eq_true h)
            exact Bool.false_ne_true this
        simp only [Bool.false_eq_true, ite_false, bind_ok]
        step as ⟨x1, hx1⟩
        refine ⟨by omega, by omega, skip (fun h _ => h h0') x1 hx1, by omega⟩
      | true =>
        simp only [ite_true]
        refine WP.spec_bind (show WP.spec _ (fun v' : alloc.vec.Vec u2rs.search.Ob =>
          ∀ x1 : Std.I32, x1.val = x.val + 1 → SitesInv S r1.val x0.val oi.val v0 v' x1.val) from ?_) (fun v' hv' => ?_)
        swap
        · step as ⟨x1, hx1⟩
          refine ⟨by omega, by omega, hv' x1 hx1, by omega⟩
        refine WP.spec_bind (Geometry.mdist_spec S.hd s1 hhd (by omega)) (fun i32 hi32 => ?_)
        refine WP.spec_bind (Geometry.mdist_spec s1 S.tl (by omega) htl) (fun i33 hi33 => ?_)
        rw [e] at hi32 hi33
        have hb1 : (L42.mdist S.hd.val.toNat (14368 + x.val).toNat : Int) ≤ 400 := by
          exact mdist_le_400 _ _ (by omega) (by omega)
        have hb2 : (L42.mdist (14368 + x.val).toNat S.tl.val.toNat : Int) ≤ 400 := by
          exact mdist_le_400 _ _ (by omega) (by omega)
        step as ⟨i34, hi34⟩
        by_cases hr : i34 <= r1
        · have hr' : i34.val ≤ r1.val := by scalar_tac
          simp only [hr, ite_true]
          have hcnt := hinv.cnt_le
          step as ⟨o, ho⟩
          step as ⟨o1, back, ho1, hback⟩
          have eo : o = v.val[oi.val]! := by
            rw [ho, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hoiv]; rfl
          have eo1 : o1 = v.val[oi.val]! := by
            rw [ho1, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hoiv]; rfl
          have hcl : o.cnt.val < 56 := by rw [eo]; omega
          have hsl : o1.site.val.length = 56 := by simp
          step as ⟨a21, ha21⟩
          step as ⟨i35, hi35⟩
          step as ⟨o2, back1, ho2, hback1⟩
          · show oi.val < _
            rw [hback]; simp [alloc.vec.Vec.set_val_eq, hoiv]
          simp only [hback] at ho2 hback1
          simp only [hback1]
          have eo2 : o2 = { o1 with site := a21 } := by
            rw [ho2]; simp [alloc.vec.Vec.set_val_eq, hoiv]
          have eq_oi : ((v.set oi { o1 with site := a21 }).set oi { o2 with cnt := i35 }).val[oi.val]! =
              { o2 with cnt := i35 } := by
            simp [alloc.vec.Vec.set_val_eq, hoiv]
          have ne_oi : ∀ q, q ≠ oi.val →
              ((v.set oi { o1 with site := a21 }).set oi { o2 with cnt := i35 }).val[q]! = v.val[q]! := by
            intro q hq
            simp [alloc.vec.Vec.set_val_eq, List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm hq]
          have new_cnt : ({ o2 with cnt := i35 } : u2rs.search.Ob).cnt.val = (v.val[oi.val]!).cnt.val + 1 := by
            show i35.val = _
            rw [hi35, eo]
          have new_site : ∀ u < 56, ({ o2 with cnt := i35 } : u2rs.search.Ob).site.val[u]! =
              if u = (v.val[oi.val]!).cnt.val then s1 else (v.val[oi.val]!).site.val[u]! := by
            intro u hu
            show o2.site.val[u]! = _
            rw [eo2]
            show a21.val[u]! = _
            rw [ha21, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega), eo, eo1]
          refine next _ (by simp [alloc.vec.Vec.set_val_eq, hinv.len])
            (fun q hq => (ne_oi q hq).trans (hinv.other q hq)) (by rw [eq_oi, new_cnt]; omega) ?_ ?_ ?_
          · intro u hu
            rw [eq_oi] at hu ⊢
            rw [new_cnt] at hu
            rw [new_site u (by omega)]
            split
            · exact ⟨x.val, h0, by omega, hle', hs1v⟩
            · obtain ⟨y, y0, y1, y2, hv⟩ := hinv.sites u (by omega)
              exact ⟨y, y0, by omega, y2, hv⟩
          · intro u hu
            rw [eq_oi]
            refine ⟨u, by rw [new_cnt]; omega, ?_⟩
            rw [new_site u (by omega), if_neg (by omega)]
          · intro _ _
            rw [eq_oi]
            refine ⟨(v.val[oi.val]!).cnt.val, by rw [new_cnt]; omega, ?_⟩
            rw [new_site _ (by omega), if_pos rfl]; exact hs1v
        · have hr' : r1.val < i34.val := by scalar_tac
          simp only [hr, ite_false, WP.spec_ok]
          exact skip (fun _ h => by omega)
    · have hle' : 27 < x.val := by scalar_tac
      simp only [hle, ite_false, WP.spec_ok]
      exact ⟨x.val, hle', hinv, by omega⟩
  · refine ⟨by simp, by dsimp only; omega, ⟨rfl, fun _ _ => rfl, by rw [hc0]; simp, fun u hu => by rw [hc0] at hu; omega,
      fun y y0 y1 => absurd y1 (Int.not_lt.mpr y0)⟩⟩

end U2rs.Tau
