import U2rs.Proofs.Refine.OblKeep
/-! # `upd_tau` with `-tau 1`: what it keeps, from any state

(The companion fact for `leaf` is `U2rs.Plane.leaf_keeps_any`, in Plane/Undo.lean.) -/
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs.Tau
open U2rs U2rs.Refine

/-- `s` with the fields that `upd_tau` may write (besides `obs`, `pend`, `nobs`) taken from `x` -/
def tauPut (s x : Srch) : Srch :=
  { s with tst := x.tst, tk := x.tk, st := x.st, rayidx := x.rayidx, zr4 := x.zr4, nhi := x.nhi, cdef := x.cdef }

/-- `tau_dec` writes only `tk`, from any state -/
theorem tau_dec_frame {s s' : Srch} {d : Std.I32} (h : u2rs.search.Search.tau_dec s = ok (d, s')) :
    s' = { s with tk := s'.tk } := by
  let G (e : Result (Std.I32 × Srch)) : Prop := ∀ y, e = ok y → y.2 = { s with tk := y.2.tk }
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result (Std.I32 × Srch)), (∀ a, G (f a)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨a, -, ha⟩ := ok_bind_inv hy
    exact hf a y ha
  have gite : ∀ (c : Prop) [Decidable c] (a b : Result (Std.I32 × Srch)), G a → G b → G (if c then a else b) := by
    intro c _ a b ha hb; split <;> assumption
  have R0 : ∀ d : Std.I32, G (ok (d, s)) := by
    intro d y hy
    rw [← Aeneas.Std.Result.ok_injective hy]
  have R : ∀ (d k : Std.I32), G (ok (d, { s with tk := k })) := by
    intro d k y hy
    rw [← Aeneas.Std.Result.ok_injective hy]
  have key : G (u2rs.search.Search.tau_dec s) := by
    unfold u2rs.search.Search.tau_dec
    repeat' (first
      | exact R0 _
      | exact R _ _
      | (with_reducible refine gite _ _ _ ?_ ?_)
      | (with_reducible refine gbind _ _ (fun _ => ?_)))
  exact key (d, s') h

theorem index_ok {α : Type} [Inhabited α] {n : Std.Usize} {a : Std.Array α n} {i : Std.Usize} {x : α}
    (h : Std.Array.index_usize a i = ok x) : i.val < a.val.length ∧ x = a.val[i.val]! := by
  unfold Std.Array.index_usize at h
  cases e : a[i]? with
  | none => rw [e] at h; simp at h
  | some v =>
    rw [e] at h
    have hv : a.val[i.val]? = some v := by simpa using e
    obtain ⟨hl, hv'⟩ := List.getElem?_eq_some_iff.mp hv
    refine ⟨hl, ?_⟩
    rw [List.getElem!_eq_getElem?_getD, hv]
    simpa using (Aeneas.Std.Result.ok_injective h).symm

theorem update_ok {α : Type} {n : Std.Usize} {a b : Std.Array α n} {i : Std.Usize} {x : α}
    (h : Std.Array.update a i x = ok b) : i.val < a.val.length ∧ b = a.set i x := by
  have hl := array_update_inv h
  refine ⟨hl, ?_⟩
  unfold Std.Array.update at h
  have hv : a.val[i.val]? = some a.val[i.val] := List.getElem?_eq_getElem hl
  simp [hv] at h
  exact h.symm

theorem usize_pred {t i : Std.Usize} (h : t - 1#usize = ok i) : 1 ≤ t.val ∧ i.val = t.val - 1 := by
  have k := UScalar.sub_equiv t 1#usize
  rw [h] at k
  obtain ⟨k1, k2, -⟩ := k
  have h1 : (1#usize).val = 1 := by simp
  omega

/-- the loop that collects the ray sites writes only entry `oi` of the obligation vector -/
theorem sites_at (S : Srch) (r1 x0 : Std.I32) (oi : Std.Usize) (v0 v : alloc.vec.Vec u2rs.search.Ob)
    (hl : u2rs.search.Search.upd_tau_loop1 S.c S.allowed S.occ S.cinf S.cobl S.pb S.lb S.nh S.nt S.cnt S.fa S.la v0
      S.nobs S.pend S.npend S.ws S.nwit S.tour_giveup S.st.ntest S.st.nodes S.st.closed S.st.cand S.st.surv
      S.st.bfs_over S.st.giveup S.st.taudec S.st.tauob S.st.tauleaf S.st.w3calls S.st.w3wit S.st.w3wit2
      S.st.w3d1 S.st.w3dead S.st.w3full S.st.w3fullray S.st.w3over S.st.w3overray S.st.w3states S.st.w3ray
      S.st.w3r S.st.kh S.red S.out S.hd S.tl S.tst S.zr4 S.rayidx S.tk S.crs S.cmn S.cmx S.cdef S.nlo S.nhi S.badl
      S.runm S.aot_l S.occ_clean S.dirs S.pos S.code S.split_depth S.replay_len S.replay S.collect_on
      S.collected S.gw S.scr r1 oi x0 = ok v) : At v0 v oi.val := by
  unfold u2rs.search.Search.upd_tau_loop1 at hl
  refine Main.loop_ok_inv _ (fun x => At v0 x.1 oi.val) (fun r => At v0 r oi.val) ?_ _ v (At.refl _ _) hl
  clear hl
  rintro ⟨v9, x⟩ cf hv hb
  dsimp only at hv hb
  unfold u2rs.search.Search.upd_tau_loop1.body at hb
  split at hb
  · obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    obtain ⟨v10, h10, hb⟩ := ok_bind_inv hb
    obtain ⟨_, -, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    show At v0 v10 oi.val
    split at h10
    · obtain ⟨_, -, h10⟩ := ok_bind_inv h10
      obtain ⟨_, -, h10⟩ := ok_bind_inv h10
      obtain ⟨_, -, h10⟩ := ok_bind_inv h10
      split at h10
      · obtain ⟨_, -, h10⟩ := ok_bind_inv h10
        obtain ⟨⟨o1, b1⟩, m1, h10⟩ := ok_bind_inv h10
        obtain ⟨_, -, h10⟩ := ok_bind_inv h10
        obtain ⟨_, -, h10⟩ := ok_bind_inv h10
        obtain ⟨⟨o2, b2⟩, m2, h10⟩ := ok_bind_inv h10
        rw [← Aeneas.Std.Result.ok_injective h10]
        have q1 : ∀ z, b1 z = v9.set oi z := mut_eq m1
        have q2 := mut_eq m2
        show At v0 (b2 _) oi.val
        rw [show ∀ z, b2 z = _ from q2, q1]
        exact hv.set.set
      · rw [← Aeneas.Std.Result.ok_injective h10]; exact hv
    · rw [← Aeneas.Std.Result.ok_injective h10]; exact hv
  · rw [← Aeneas.Std.Result.ok_injective hb]; exact hv

/-- only entry `nobs` of `obs` and row `t` of `pend` are written -/
theorem keep_of {n0 t : Nat} {s0 x y : Srch} (h : OblKeep n0 t s0 x) (ho : At x.obs y.obs x.nobs.val)
    (hn : x.nobs.val ≤ y.nobs.val) (hp : At x.pend y.pend t) : OblKeep n0 t s0 y :=
  ⟨ho.1.trans h.obs_len, fun o hl => (ho.2 o (by have := h.nobs; omega)).trans (h.obs_old o hl),
    le_trans h.nobs hn, hp.1.trans h.pend_len, fun j hj => (hp.2 j hj).trans (h.pend_old j hj)⟩

/-- what one run of `upd_tau` with a nonzero `-tau` does -/
structure Shape (s : Srch) (t : Std.Usize) (s' : Srch) : Prop where
  frame : s' = { tauPut s s' with obs := s'.obs, pend := s'.pend, nobs := s'.nobs }
  t1 : 1 ≤ t.val
  t58 : t.val < 58
  rows : ∀ j : Nat, j ≠ t.val → s'.tst.val[j]! = s.tst.val[j]!
  cases : (s'.zr4 = s.zr4 ∧ s'.cdef = s.cdef ∧ (s'.tst.val[t.val]! = s.tst.val[t.val - 1]! ∨ s'.tst.val[t.val]! = 0#i32)) ∨
    (s'.zr4 = 1#i32 ∧ s'.tst.val[t.val]! = 0#i32 ∧ s.tst.val[t.val - 1]! = (-1)#i32)
  obl : ∀ (n0 : Nat) (s0 : Srch), OblKeep n0 t.val s0 s → OblKeep n0 t.val s0 s'

set_option maxHeartbeats 4000000 in
theorem upd_tau_shape {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize} (ht : (s.c.tau != 0#i32) = true)
    (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) : Shape s t s' := by
  unfold u2rs.search.Search.upd_tau at h
  rw [if_pos ht] at h
  obtain ⟨i, hi, h⟩ := ok_bind_inv h
  obtain ⟨t1, hiv⟩ := usize_pred hi
  obtain ⟨i1, hi1, h⟩ := ok_bind_inv h
  obtain ⟨-, e1⟩ := index_ok hi1
  obtain ⟨a, ha, h⟩ := ok_bind_inv h
  obtain ⟨t58, ea⟩ := update_ok ha
  have hlen : s.tst.val.length = 58 := s.tst.property
  rw [hlen] at t58
  obtain ⟨i2, hi2, h⟩ := ok_bind_inv h
  obtain ⟨-, e2⟩ := index_ok hi2
  have halen : a.val.length = 58 := by simp
  have row_t : a.val[t.val]! = s.tst.val[t.val - 1]! := by
    rw [ea, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega), if_pos rfl, e1, hiv]
  have row_j : ∀ j : Nat, j ≠ t.val → a.val[j]! = s.tst.val[j]! := by
    intro j hj
    rw [ea]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]
  have zero_t : (a.set t 0#i32).val[t.val]! = 0#i32 := by
    rw [Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega), if_pos rfl]
  have zero_j : ∀ j : Nat, j ≠ t.val → (a.set t 0#i32).val[j]! = s.tst.val[j]! := by
    intro j hj
    rw [← row_j j hj]; simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm hj]
  let G (e : Result ((Bool × Std.Usize) × Srch)) : Prop := ∀ y, e = ok y → Shape s t y.2
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result ((Bool × Std.Usize) × Srch)),
      (∀ v, x = ok v → G (f v)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨v, hx, hv⟩ := ok_bind_inv hy
    exact hf v hx y hv
  have gite : ∀ (c : Prop) [Decidable c] (p q : Result ((Bool × Std.Usize) × Srch)),
      (c → G p) → (¬ c → G q) → G (if c then p else q) := by
    intro c _ p q hp hq; split
    · exact hp ‹_›
    · exact hq ‹_›
  -- `zr4` and `cdef` are not written
  have low : ∀ (r : Bool × Std.Usize) (y : Srch), y = { tauPut s y with obs := y.obs, pend := y.pend, nobs := y.nobs } →
      (y.tst = a ∨ y.tst = a.set t 0#i32) → y.zr4 = s.zr4 → y.cdef = s.cdef →
      (∀ (n0 : Nat) (s0 : Srch), OblKeep n0 t.val s0 s → OblKeep n0 t.val s0 y) → G (ok (r, y)) := by
    intro r y hf htst hz hc ho z hz'
    rw [← Aeneas.Std.Result.ok_injective hz']
    refine ⟨hf, t1, t58, fun j hj => ?_, Or.inl ⟨hz, hc, ?_⟩, ho⟩
    · rcases htst with e | e
      · show y.tst.val[j]! = _
        rw [e]; exact row_j j hj
      · show y.tst.val[j]! = _
        rw [e]; exact zero_j j hj
    · rcases htst with e | e
      · refine Or.inl ?_
        show y.tst.val[t.val]! = _
        rw [e]; exact row_t
      · refine Or.inr ?_
        show y.tst.val[t.val]! = _
        rw [e]; exact zero_t
  -- the ray is added and `zr4` is set
  have high : i2 = (-1)#i32 → ∀ (r : Bool × Std.Usize) (y : Srch),
      y = { tauPut s y with obs := y.obs, pend := y.pend, nobs := y.nobs } →
      y.tst = a.set t 0#i32 → y.zr4 = 1#i32 →
      (∀ (n0 : Nat) (s0 : Srch), OblKeep n0 t.val s0 s → OblKeep n0 t.val s0 y) → G (ok (r, y)) := by
    intro hm r y hf htst hz ho z hz'
    rw [← Aeneas.Std.Result.ok_injective hz']
    refine ⟨hf, t1, t58, fun j hj => ?_, Or.inr ⟨hz, ?_, ?_⟩, ho⟩
    · show y.tst.val[j]! = _
      rw [htst]; exact zero_j j hj
    · show y.tst.val[t.val]! = _
      rw [htst]; exact zero_t
    · rw [← row_t, ← e2]; exact hm
  have key : G (ok (b, s')) := by
    rw [← h]
    refine gite _ _ _ (fun hm => ?_) (fun _ => ?_)
    swap
    · exact low _ _ rfl (Or.inl rfl) rfl rfl (fun _ _ k => ⟨k.obs_len, k.obs_old, k.nobs, k.pend_len, k.pend_old⟩)
    refine gbind _ _ (fun ⟨d, self1⟩ hd => ?_)
    have hfr := tau_dec_frame hd
    obtain ⟨k, rfl⟩ : ∃ k, self1 = { s with tst := a, tk := k } := ⟨self1.tk, hfr⟩
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    swap
    · exact low _ _ rfl (Or.inl rfl) rfl rfl (fun _ _ k => ⟨k.obs_len, k.obs_old, k.nobs, k.pend_len, k.pend_old⟩)
    refine gbind _ _ (fun ⟨x0, back0⟩ hm0 => ?_)
    have hback0 : back0 0#i32 = a.set t 0#i32 := by
      obtain ⟨p, hp, hpost⟩ := wp_spec_to_exists (Std.Array.index_mut_usize_spec a t (by simp; omega))
      have e : p = (x0, back0) := Aeneas.Std.Result.ok_injective (hp.symm.trans hm0)
      rw [e] at hpost
      have e' : back0 = a.set t := hpost.2
      rw [e']
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    swap
    · simp only [hback0]
      exact low _ _ rfl (Or.inr rfl) rfl rfl (fun _ _ k => ⟨k.obs_len, k.obs_old, k.nobs, k.pend_len, k.pend_old⟩)
    refine gbind _ _ (fun i3 _ => ?_)
    refine gbind _ _ (fun x _ => ?_)
    simp only [hback0]
    refine gbind _ _ (fun hit _ => ?_)
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact low _ _ rfl (Or.inr rfl) rfl rfl (fun _ _ k => ⟨k.obs_len, k.obs_old, k.nobs, k.pend_len, k.pend_old⟩)
    refine gbind _ _ (fun ⟨o, back1⟩ hm1 => ?_)
    have q1 : ∀ z, back1 z = s.obs.set s.nobs z := mut_eq hm1
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gbind _ _ (fun x1 _ => ?_)
    refine gbind _ _ (fun v1 hv1 => ?_)
    have hv : At s.obs v1 s.nobs.val := by
      have h1 : At (back1 { o with cnt := 0#usize }) v1 s.nobs.val :=
        sites_at { s with tst := a.set t 0#i32, tk := k, st := { s.st with taudec := i3 } } r1 x1 s.nobs _ v1 hv1
      rw [q1] at h1
      have h0 : At s.obs (s.obs.set s.nobs { o with cnt := 0#usize }) s.nobs.val := (At.refl _ _).set
      exact ⟨h1.1.trans h0.1, fun q hq => (h1.2 q hq).trans (h0.2 q hq)⟩
    refine gbind _ _ (fun o1 _ => ?_)
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · exact low _ _ rfl (Or.inr rfl) rfl rfl (fun _ _ k => keep_of k hv (le_refl _) (At.refl _ _))
    refine gbind _ _ (fun i4 _ => ?_)
    refine gbind _ _ (fun ⟨o2, back2⟩ hm2 => ?_)
    have q2 : ∀ z, back2 z = v1.set s.nobs z := mut_eq hm2
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gbind _ _ (fun o3 _ => ?_)
    refine gbind _ _ (fun i5 _ => ?_)
    refine gbind _ _ (fun ⟨a2, back3⟩ hm3 => ?_)
    have q3 : ∀ z, back3 z = s.pend.set t z := mut_eq hm3
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gbind _ _ (fun ⟨w0, back4⟩ _ => ?_)
    simp only [Std.uncurry_apply_pair, Std.uncurry]
    refine gbind _ _ (fun i6 _ => ?_)
    refine gbind _ _ (fun nn1 _ => ?_)
    refine gbind _ _ (fun i7 hi7 => ?_)
    have h7 : s.nobs.val ≤ i7.val := by
      have h7' : s.nobs + 1#usize = ok i7 := hi7
      have hs : s.nobs + 1#usize ⦃ y => y.val = s.nobs.val + 1 ⦄ := by
        by_contra hc
        have := UScalar.add_equiv s.nobs 1#usize
        rw [h7'] at this
        apply hc; rw [h7', WP.spec_ok]
        exact this.2.1
      have := ok_post hs h7'
      omega
    have added : ∀ (y : Srch), y.obs = back2 o3 → y.nobs = i7 → y.pend = back3 (back4 i6) →
        ∀ (n0 : Nat) (s0 : Srch), OblKeep n0 t.val s0 s → OblKeep n0 t.val s0 y := by
      intro y h1 h2 h3 n0 s0 k
      refine keep_of k ?_ (by rw [h2]; exact h7) ?_
      · rw [h1, q2]; exact hv.set
      · rw [h3, q3]; exact (At.refl _ _).set
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    swap
    · exact low _ _ rfl (Or.inr rfl) rfl rfl (added _ rfl rfl rfl)
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    swap
    · exact low _ _ rfl (Or.inr rfl) rfl rfl (added _ rfl rfl rfl)
    refine gbind _ _ (fun i8 _ => ?_)
    refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
    · refine gbind _ _ (fun a3 _ => ?_)
      refine gbind _ _ (fun i9 _ => ?_)
      refine gbind _ _ (fun a5 _ => ?_)
      refine gbind _ _ (fun i10 _ => ?_)
      refine gbind _ _ (fun i11 _ => ?_)
      refine gbind _ _ (fun i12 _ => ?_)
      refine gbind _ _ (fun i13 _ => ?_)
      refine gbind _ _ (fun i14 _ => ?_)
      refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · exact high hm _ _ rfl rfl rfl (added _ rfl rfl rfl)
      · exact high hm _ _ rfl rfl rfl (added _ rfl rfl rfl)
    · refine gbind _ _ (fun i9 _ => ?_)
      refine gbind _ _ (fun a5 _ => ?_)
      refine gbind _ _ (fun i10 _ => ?_)
      refine gbind _ _ (fun i11 _ => ?_)
      refine gbind _ _ (fun i12 _ => ?_)
      refine gbind _ _ (fun i13 _ => ?_)
      refine gbind _ _ (fun i14 _ => ?_)
      refine gite _ _ _ (fun _ => ?_) (fun _ => ?_)
      · exact high hm _ _ rfl rfl rfl (added _ rfl rfl rfl)
      · exact high hm _ _ rfl rfl rfl (added _ rfl rfl rfl)
  exact key (b, s') rfl

/-- **the frame of `upd_tau` with `-tau 1`, from any state** -/
theorem upd_tau_frame {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize} (ht : s.c.tau = 1#i32)
    (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) :
    s' = { tauPut s s' with obs := s'.obs, pend := s'.pend, nobs := s'.nobs } ∧
    1 ≤ t.val ∧ t.val < 58 ∧ (∀ j : Nat, j ≠ t.val → s'.tst.val[j]! = s.tst.val[j]!) ∧
    ((s'.zr4 = s.zr4 ∧ s'.cdef = s.cdef ∧ (s'.tst.val[t.val]! = s.tst.val[t.val - 1]! ∨ s'.tst.val[t.val]! = 0#i32)) ∨
     (s'.zr4 = 1#i32 ∧ s'.tst.val[t.val]! = 0#i32 ∧ s.tst.val[t.val - 1]! = (-1)#i32)) := by
  have k := upd_tau_shape (by rw [ht]; decide) h
  exact ⟨k.frame, k.t1, k.t58, k.rows, k.cases⟩

theorem upd_tau_obl {n0 : Nat} {s0 x y : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize}
    (h : OblKeep n0 t.val s0 x) (hh : u2rs.search.Search.upd_tau x t r1 nn = ok (b, y)) : OblKeep n0 t.val s0 y := by
  by_cases ht : (x.c.tau != 0#i32) = true
  · exact (upd_tau_shape ht hh).obl _ _ h
  · unfold u2rs.search.Search.upd_tau at hh
    rw [if_neg ht] at hh
    have h' := Aeneas.Std.Result.ok_injective hh
    rw [Prod.mk.injEq] at h'
    rw [← h'.2]; exact h

/-- `zr4` is set only when row `j` of the tau state is decided -/
def TstAt (s : Srch) (j : Nat) : Prop := s.zr4 ≠ 0#i32 → s.tst.val[j]! ≠ (-1)#i32

/-- what `tests_frame` and the recursion need: the invariant goes from row t - 1 to row t, and `cdef` changes only if `zr4` does -/
theorem tstAt_step {s s' : Srch} {t nn : Std.Usize} {r1 : Std.I32} {b : Bool × Std.Usize} (ht : s.c.tau = 1#i32)
    (hp : TstAt s (t.val - 1)) (h : u2rs.search.Search.upd_tau s t r1 nn = ok (b, s')) :
    TstAt s' t.val ∧ (s'.zr4 = s.zr4 → s'.cdef = s.cdef) := by
  obtain ⟨-, -, -, -, hc⟩ := upd_tau_frame ht h
  have z : (0#i32 : Std.I32) ≠ (-1)#i32 := by decide
  rcases hc with ⟨e1, e2, e3⟩ | ⟨e1, e2, e3⟩
  · refine ⟨fun hz => ?_, fun _ => e2⟩
    rw [e1] at hz
    rcases e3 with e3 | e3 <;> rw [e3]
    · exact hp hz
    · exact z
  · refine ⟨fun _ => by rw [e2]; exact z, fun hz => ?_⟩
    exfalso
    refine hp ?_ e3
    rw [← hz, e1]; decide

end U2rs.Tau
