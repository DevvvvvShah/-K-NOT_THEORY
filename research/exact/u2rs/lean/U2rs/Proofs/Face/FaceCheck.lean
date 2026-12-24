import U2rs.Proofs.Face.Base
/-! # `-face` / `-plane4`: `face_check` on the node of a representative word

`face_check_spec`: on a state that shows a node of a word with `FaceWord w`, the translated `face_check`, run at
the new end of the head or of the tail, terminates without error and accepts the node.  It changes only `nlo`
and `nhi`, and each value it writes there is a coordinate bound that the word really has: there is a vertex at or
beyond it. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Face

/-- a run of equal coordinate of length `L` going back from the signed index `kn` that `face_check` fires on -/
def Run (w : List Nat) (H T : Nat) (A : Nat) (c kn dir : Int) (L : Nat) : Prop :=
  L ≤ H + T ∧ (-(T : Int) ≤ kn - dir * L ∧ kn - dir * L ≤ H) ∧
  (∀ m : Nat, m ≤ L → crd A (vtx w (idx w (kn - dir * m))) = c) ∧
  4 + L42.Face.l1 (vtx w (idx w (kn - dir * L))) (vtx w (idx w kn)) ≤ L

set_option maxHeartbeats 1000000 in
/-- the inner loop: it keeps the state, and if it reports an arc (`true`) there is one -/
theorem face_inner {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (dir nx a c kn k : Std.I32) (ha : 0 ≤ a.val) (ha3 : a.val < 3)
    (hdir : (dir.val = 1 ∧ kn.val = H) ∨ (dir.val = -1 ∧ kn.val = -(T : Int)))
    (hk : k.val = kn.val - dir.val)
    (hnx : nx.val = (Pv w (idx w kn.val) : Int))
    (hc : c.val = crd a.val.toNat (vtx w (idx w kn.val))) :
    u2rs.search.Search.face_check_loop0_loop0 s dir nx a c 0#i32 k ⦃ r => ∃ ex : Bool,
      r = (s.c, s.allowed, s.occ, s.cinf, s.cobl, s.pb, s.lb, s.nh, s.nt, s.cnt, s.fa, s.la, s.obs, s.nobs, s.pend, s.npend, s.ws, s.nwit, s.tour_giveup, s.st, s.red, s.out, s.hd, s.tl, s.tst, s.zr4, s.rayidx, s.tk, s.crs, s.cmn, s.cmx, s.cdef, s.nlo, s.nhi, s.badl, s.runm, s.aot_l, s.occ_clean, s.dirs, s.pos, s.code, s.split_depth, s.replay_len, s.replay, s.collect_on, s.collected, s.gw, s.scr, ex) ∧ (ex = true → ∃ L, Run w H T a.val.toNat c.val kn.val dir.val L) ⦄ := by
  have h4 := hw.len4
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hH := hL.hH
  have hT := hL.hT
  unfold u2rs.search.Search.face_check_loop0_loop0
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => H + T + 1 - p.1.val.toNat)
    (fun p => 0 ≤ p.1.val ∧ p.1.val ≤ (H + T : Nat) ∧ p.2.val = kn.val - dir.val * (p.1.val + 1) ∧
      (∀ m : Nat, (m : Int) ≤ p.1.val → -(T : Int) ≤ kn.val - dir.val * m ∧ kn.val - dir.val * m ≤ H) ∧
      ∀ m : Nat, (m : Int) ≤ p.1.val → crd a.val.toNat (vtx w (idx w (kn.val - dir.val * m))) = c.val)
  · rintro ⟨l, k1⟩ ⟨hl0, hl1, hk1, hin, hcrd⟩
    simp only at hl0 hl1 hk1 hin hcrd ⊢
    unfold u2rs.search.Search.face_check_loop0_loop0.body
    step as ⟨i, hi⟩
    by_cases h1 : k1 >= i
    · simp only [h1, ite_true]
      by_cases h2 : k1 <= s.nh
      · simp only [h2, ite_true]
        have r1 : -(T : Int) ≤ k1.val := by scalar_tac
        have r2 : k1.val ≤ H := by scalar_tac
        have hlt : l.val + 1 ≤ (H + T : Nat) := by
          rcases hdir with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d1] at hk1 <;> omega
        let* ⟨q, hq⟩ ← pp_spec s k1 (by omega)
        have hp : idx w k1.val < w.length := idx_lt w (by omega) _
        have hqv : q.val = (Pv w (idx w k1.val) : Int) := by rw [hq]; exact hL.pos _ r1 r2
        let* ⟨i1, hi1⟩ ← coord_spec hw (Nat.le_of_lt hp) a q ha ha3 hqv
        by_cases h3 : i1 != c
        · simp only [h3, ite_true, WP.spec_ok]
          exact ⟨false, rfl, by simp⟩
        · simp only [h3, Bool.false_eq_true, ite_false]
          have h3' : i1.val = c.val := by simpa using h3
          step as ⟨l1, hl1'⟩
          have hpn : idx w kn.val < w.length := idx_lt w (by omega) _
          let* ⟨i2, hi2⟩ ← mdist_vtx_spec hw (Nat.le_of_lt hp) (Nat.le_of_lt hpn) q nx hqv hnx
          have hb : (L42.Face.l1 (vtx w (idx w k1.val)) (vtx w (idx w kn.val)) : Int) ≤ 200 := by
            have v1 := hw.vb (Nat.le_of_lt hp)
            have v2 := hw.vb (Nat.le_of_lt hpn)
            unfold VB at v1 v2
            unfold L42.Face.l1
            omega
          step as ⟨i3, hi3⟩
          have hnew : ∀ m : Nat, (m : Int) ≤ l1.val →
              (-(T : Int) ≤ kn.val - dir.val * m ∧ kn.val - dir.val * m ≤ H) ∧
              crd a.val.toNat (vtx w (idx w (kn.val - dir.val * m))) = c.val := by
            intro m hm
            by_cases hml : (m : Int) ≤ l.val
            · exact ⟨hin m hml, hcrd m hml⟩
            · have e : kn.val - dir.val * m = k1.val := by
                rw [hk1, show l.val + 1 = (m : Int) by omega]
              rw [e]
              exact ⟨⟨r1, r2⟩, by rw [← hi1]; exact h3'⟩
          by_cases h5 : i3 >= 4#i32
          · simp only [h5, ite_true, WP.spec_ok]
            refine ⟨true, rfl, fun _ => ⟨l1.val.toNat, by omega, ?_, ?_, ?_⟩⟩
            · exact (hnew l1.val.toNat (by omega)).1
            · intro m hm
              exact (hnew m (by omega)).2
            · have e : kn.val - dir.val * (l1.val.toNat : Int) = k1.val := by
                rw [hk1, show l.val + 1 = (l1.val.toNat : Int) by omega]
              rw [e]
              have : 4 ≤ i3.val := by scalar_tac
              omega
          · simp only [h5, ite_false]
            have hbound : -100 ≤ k1.val ∧ k1.val ≤ 100 ∧ -1 ≤ dir.val ∧ dir.val ≤ 1 := by
              rcases hdir with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> omega
            step as ⟨k2, hk2⟩
            refine ⟨by omega, by omega, ?_, fun m hm => (hnew m hm).1, fun m hm => (hnew m hm).2, by omega⟩
            rw [hk2, hk1, hl1']
            rcases hdir with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> rw [d1] <;> omega
      · simp only [h2, ite_false, WP.spec_ok]
        exact ⟨false, rfl, by simp⟩
    · simp only [h1, ite_false, WP.spec_ok]
      exact ⟨false, rfl, by simp⟩
  · simp only
    refine ⟨by simp, by simp; omega, ?_, ?_, ?_⟩
    · rw [hk]; simp
    · intro m hm
      have : m = 0 := by simp at hm; omega
      subst this
      rcases hdir with ⟨_, d2⟩ | ⟨_, d2⟩ <;> omega
    · intro m hm
      have : m = 0 := by simp at hm; omega
      subst this
      simpa using hc.symm

/-- the arc that `face_check` found is a cyclic face arc: the word has vertices strictly on both sides of its plane -/
theorem run_sides {w : List Nat} {H T : Nat} (hw : FaceWord w) (hg : H + T < w.length) {A : Nat} (hA : A < 3)
    {c kn dir : Int} (hdir : (dir = 1 ∧ kn = H) ∨ (dir = -1 ∧ kn = -(T : Int))) {L : Nat}
    (h : Run w H T A c kn dir L) :
    (∃ k, k < w.length ∧ crd A (vtx w k) < c) ∧ (∃ k, k < w.length ∧ c < crd A (vtx w k)) := by
  obtain ⟨hLl, _, hc, hd⟩ := h
  have h4 := hw.len4
  have hN : 0 < w.length := by omega
  have hLN : L < w.length := by omega
  rcases hdir with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · have hshift : ∀ k : Nat, k ≤ L → idx w ((H : Int) - 1 * ((L - k : Nat) : Int)) =
        (idx w ((H : Int) - 1 * (L : Int)) + k) % w.length := by
      intro k hk
      rw [← idx_add w hN, show (H : Int) - 1 * ((L - k : Nat) : Int) = (H : Int) - 1 * (L : Int) + k by omega]
    refine cyc_face hw hA (a := idx w ((H : Int) - 1 * (L : Int))) (idx_lt w hN _) hLN c ?_ ?_
    · intro k hk
      rw [← hshift k hk]; exact hc _ (by omega)
    · have e := hshift L (Nat.le_refl _)
      rw [show (H : Int) - 1 * ((L - L : Nat) : Int) = (H : Int) by omega] at e
      rw [← e]; exact hd
  · have hshift : ∀ k : Nat, idx w (-(T : Int) - (-1) * (k : Int)) = (idx w (-(T : Int)) + k) % w.length := by
      intro k
      rw [← idx_add w hN, show -(T : Int) - (-1) * (k : Int) = -(T : Int) + k by omega]
    refine cyc_face hw hA (a := idx w (-(T : Int))) (idx_lt w hN _) hLN c ?_ ?_
    · intro k hk
      rw [← hshift k]; exact hc _ hk
    · rw [← hshift L, l1_comm]; exact hd

/-- the word has a vertex at or below level `x` of axis `A` -/
def WordLo (w : List Nat) (A : Nat) (x : Int) : Prop := ∃ k, k < w.length ∧ crd A (vtx w k) ≤ x
/-- the word has a vertex at or above level `x` of axis `A` -/
def WordHi (w : List Nat) (A : Nat) (x : Int) : Prop := ∃ k, k < w.length ∧ x ≤ crd A (vtx w k)

/-- what `face_check` does to the state: only `nlo`, `nhi` change, they only widen, and each new value is a
bound that the word really reaches -/
structure Widened (w : List Nat) (s s' : Srch) : Prop where
  frame : s' = { s with nlo := s'.nlo, nhi := s'.nhi }
  lo : ∀ A < 3, (s'.nlo.val[A]!).val ≤ (s.nlo.val[A]!).val ∧
    ((s'.nlo.val[A]!) = (s.nlo.val[A]!) ∨ WordLo w A (s'.nlo.val[A]!).val)
  hi : ∀ A < 3, (s.nhi.val[A]!).val ≤ (s'.nhi.val[A]!).val ∧
    ((s'.nhi.val[A]!) = (s.nhi.val[A]!) ∨ WordHi w A (s'.nhi.val[A]!).val)

theorem Widened.refl (w : List Nat) (s : Srch) : Widened w s s :=
  ⟨rfl, fun _ _ => ⟨Int.le_refl _, Or.inl rfl⟩, fun _ _ => ⟨Int.le_refl _, Or.inl rfl⟩⟩

theorem Widened.node {w : List Nat} {H T : Nat} {s s' : Srch} (h : Widened w s s') (hL : FaceNode s w H T) :
    FaceNode s' w H T := by
  rw [h.frame]
  exact ⟨hL.hn, hL.hH, hL.hT, hL.gap, hL.letters, hL.pos, hL.occ_len, hL.allowed_len, hL.occR, hL.alw⟩

/-- writing a word bound into `nlo[i]` -/
theorem Widened.setLo {w : List Nat} {s s1 : Srch} (h : Widened w s s1) (i : Std.Usize) (x : Std.I32)
    (hi : i.val < 3) (hx : x.val ≤ (s1.nlo.val[i.val]!).val) (hw : WordLo w i.val x.val)
    (nlo' : Std.Array Std.I32 3#usize) (e : nlo'.val = s1.nlo.val.set i.val x) :
    Widened w s { s1 with nlo := nlo' } := by
  have hl : i.val < s1.nlo.val.length := by simp; omega
  refine ⟨by rw [h.frame], fun A hA => ?_, h.hi⟩
  simp only [e]
  by_cases hA' : A = i.val
  · subst hA'
    rw [gs_self _ _ _ hl]
    exact ⟨Int.le_trans hx (h.lo _ hA).1, Or.inr hw⟩
  · rw [gs_ne _ _ _ _ hA']
    exact h.lo A hA

theorem Widened.setHi {w : List Nat} {s s1 : Srch} (h : Widened w s s1) (i : Std.Usize) (x : Std.I32)
    (hi : i.val < 3) (hx : (s1.nhi.val[i.val]!).val ≤ x.val) (hw : WordHi w i.val x.val)
    (nhi' : Std.Array Std.I32 3#usize) (e : nhi'.val = s1.nhi.val.set i.val x) :
    Widened w s { s1 with nhi := nhi' } := by
  have hl : i.val < s1.nhi.val.length := by simp; omega
  refine ⟨by rw [h.frame], h.lo, fun A hA => ?_⟩
  simp only [e]
  by_cases hA' : A = i.val
  · subst hA'
    rw [gs_self _ _ _ hl]
    exact ⟨Int.le_trans (h.hi _ hA).1 hx, Or.inr hw⟩
  · rw [gs_ne _ _ _ _ hA']
    exact h.hi A hA

/-- the result of the outer loop -/
def FacePost (w : List Nat) (s : Srch) (r : Bool × Bool × Srch) : Prop :=
  r.1 = true ∧ Widened w s r.2.2 ∧ (r.2.1 = false → r.2.2 = s)

set_option maxHeartbeats 4000000 in
theorem face_outer {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (kn dir nx : Std.I32)
    (hdir : (dir.val = 1 ∧ kn.val = H) ∨ (dir.val = -1 ∧ kn.val = -(T : Int)))
    (hnx : nx.val = (Pv w (idx w kn.val) : Int)) :
    u2rs.search.Search.face_check_loop0 s kn dir nx false 0#i32 ⦃ r => FacePost w s r ⦄ := by
  have h4 := hw.len4
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hN : 0 < w.length := by omega
  have hpn : idx w kn.val < w.length := idx_lt w hN _
  unfold u2rs.search.Search.face_check_loop0
  apply loop.spec_decr_nat (fun p : Srch × Bool × Std.I32 => 3 - p.2.2.val.toNat)
    (fun p => 0 ≤ p.2.2.val ∧ p.2.2.val ≤ 3 ∧ Widened w s p.1 ∧ (p.2.1 = false → p.1 = s))
  · rintro ⟨s1, ch, a⟩ ⟨ha0, ha3, hW, hch⟩
    simp only at ha0 ha3 hW hch ⊢
    have hL1 := hW.node hL
    unfold u2rs.search.Search.face_check_loop0.body
    by_cases hlt : a < 3#i32
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨rfl, hW, hch⟩
    simp only [hlt, ite_true]
    have ha3' : a.val < 3 := by scalar_tac
    let* ⟨c, hc⟩ ← coord_spec hw (Nat.le_of_lt hpn) a nx ha0 ha3' hnx
    have hkb : -100 ≤ kn.val ∧ kn.val ≤ 100 ∧ -1 ≤ dir.val ∧ dir.val ≤ 1 := by
      rcases hdir with ⟨d1, d2⟩ | ⟨d1, d2⟩ <;> have := hL.hH <;> omega
    step as ⟨k, hk⟩
    have hA : a.val.toNat < 3 := by omega
    have hcb : -100 ≤ c.val ∧ c.val ≤ 100 := by
      have v := hw.vb (Nat.le_of_lt hpn)
      unfold VB at v
      rw [hc]; unfold crd; split_ifs <;> omega
    refine WP.spec_bind (face_inner hw hL1 dir nx a c kn k ha0 ha3' hdir (by omega) hnx hc) ?_
    rintro r ⟨ex, rfl, hex⟩
    have cont : ∀ (s2 : Srch) (ch2 : Bool) (a2 : Std.I32), a2.val = a.val + 1 → Widened w s s2 →
        (ch2 = false → s2 = s) → 0 ≤ a2.val ∧ a2.val ≤ 3 ∧ Widened w s s2 ∧ (ch2 = false → s2 = s) ∧
          3 - a2.val.toNat < 3 - a.val.toNat :=
      fun s2 ch2 a2 e h1 h2 => ⟨by omega, by omega, h1, h2, by omega⟩
    cases ex with
    | false =>
      simp only [Aeneas.Std.uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte]
      step as ⟨a21, ha21⟩
      exact cont _ _ _ (by omega) hW hch
    | true =>
      simp only [Aeneas.Std.uncurry_apply_pair, ↓reduceIte]
      obtain ⟨L, hrun⟩ := hex rfl
      obtain ⟨⟨klo, hklo, hlo⟩, ⟨khi, hkhi, hhi⟩⟩ := run_sides hw hgap hA hdir hrun
      have hlo' : WordLo w a.val.toNat (c.val - 1) := ⟨klo, hklo, by omega⟩
      have hhi' : WordHi w a.val.toNat (c.val + 1) := ⟨khi, hkhi, by omega⟩
      have hlo3 : ∀ u : Srch, u.nlo.val.length = 3 := fun u => by have := u.nlo.property; simpa using this
      have hhi3 : ∀ u : Srch, u.nhi.val.length = 3 := fun u => by have := u.nhi.property; simpa using this
      -- the plane4 part: widen nlo / nhi
      have plane4 : ∀ s2 : Srch, Widened w s s2 → ∀ i : Std.Usize, i.val = a.val.toNat →
          (∀ x : Std.I32, x.val = c.val - 1 → x.val ≤ (s2.nlo.val[i.val]!).val →
            ∀ nlo' : Std.Array Std.I32 3#usize, nlo'.val = s2.nlo.val.set i.val x →
              Widened w s { s2 with nlo := nlo' }) ∧
          (∀ x : Std.I32, x.val = c.val + 1 → (s2.nhi.val[i.val]!).val ≤ x.val →
            ∀ nhi' : Std.Array Std.I32 3#usize, nhi'.val = s2.nhi.val.set i.val x →
              Widened w s { s2 with nhi := nhi' }) := by
        intro s2 h2 i hi
        refine ⟨fun x hx hle nlo' e => h2.setLo i x (by omega) hle (by rw [hi, hx]; exact hlo') nlo' e,
          fun x hx hle nhi' e => h2.setHi i x (by omega) hle (by rw [hi, hx]; exact hhi') nhi' e⟩
      by_cases h2 : a = 2#i32
      · simp only [h2, ite_true]
        have ha2 : a.val = 2 := by rw [h2]; rfl
        let* ⟨i11, hi11⟩ ← ORG_spec
        let* ⟨i12, hi12, _⟩ ← Geometry.cz_spec i11 (by omega) (by omega)
        have hz : i12.val = 0 := by rw [hi12, hi11]; rfl
        by_cases h3 : c = i12
        · exfalso
          have hc0 : c.val = 0 := by rw [h3]; exact hz
          have hv := hw.vb (Nat.le_of_lt hklo)
          unfold VB at hv
          have : crd a.val.toNat (vtx w klo) = (vtx w klo).z := by rw [ha2]; simp [crd]
          omega
        · simp only [h3, ite_false]
          rw [← h2]
          by_cases hp : s1.c.plane4 = true
          swap
          · simp only [hp, Bool.false_eq_true, ite_false]
            step as ⟨a21, ha21⟩
            exact cont _ _ _ (by omega) hW hch
          simp only [hp, ite_true]
          step as ⟨i13, h13⟩
          let* ⟨i14, h14⟩ ← hcast_usize a ha0
          have hi14 : i14.val = a.val.toNat := by omega
          have hl3 : i14.val < 3 := by omega
          step as ⟨i15, h15⟩
          have h15' : i15 = s1.nlo.val[i14.val]! := by rw [h15, gb _ _ (by rw [hlo3 s1]; omega)]
          obtain ⟨mkLo, _⟩ := plane4 s1 hW i14 hi14
          by_cases g1 : i13 < i15
          · simp only [g1, ite_true]
            let* ⟨j1, hj1⟩ ← hcast_usize a ha0
            have ej1 : j1 = i14 := Std.UScalar.eq_of_val_eq (by omega)
            rw [ej1]
            let* ⟨x16, back, hx16, hback⟩ ← Array.index_mut_usize_spec s1.nlo i14 (by rw [Std.Array.length, hlo3 s1]; omega)
            have e1 : (back i13).val = s1.nlo.val.set i14.val i13 := by rw [hback]; exact Std.Array.set_val_eq _ _ _
            have hW1 : Widened w s { s1 with nlo := back i13 } :=
              mkLo i13 (by omega) (by rw [← h15']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g1)) _ e1
            step as ⟨i17, h17⟩
            let* ⟨j2, hj2⟩ ← hcast_usize a ha0
            have ej2 : j2 = i14 := Std.UScalar.eq_of_val_eq (by omega)
            rw [ej2]
            step as ⟨i19, h19⟩
            have h19' : i19 = s1.nhi.val[i14.val]! := by rw [h19, gb _ _ (by rw [hhi3 s1]; omega)]
            obtain ⟨_, mkHi⟩ := plane4 _ hW1 i14 hi14
            by_cases g2 : i17 > i19
            · simp only [g2, ite_true]
              let* ⟨j3, hj3⟩ ← hcast_usize a ha0
              have ej3 : j3 = i14 := Std.UScalar.eq_of_val_eq (by omega)
              rw [ej3]
              step as ⟨a21, ha21⟩
              step as ⟨a22, ha22⟩
              have hW2 := mkHi i17 (by omega) (by show (s1.nhi.val[i14.val]!).val ≤ i17.val; rw [← h19']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g2))
                a21 (by rw [ha21]; exact Std.Array.set_val_eq _ _ _)
              exact cont _ _ _ (by omega) hW2 (by simp)
            · simp only [g2, ite_false]
              step as ⟨a21, ha21⟩
              exact cont _ _ _ (by omega) hW1 (by simp)
          · simp only [g1, ite_false]
            step as ⟨i16, h16⟩
            let* ⟨j1, hj1⟩ ← hcast_usize a ha0
            have ej1 : j1 = i14 := Std.UScalar.eq_of_val_eq (by omega)
            rw [ej1]
            step as ⟨i18, h18⟩
            have h18' : i18 = s1.nhi.val[i14.val]! := by rw [h18, gb _ _ (by rw [hhi3 s1]; omega)]
            obtain ⟨_, mkHi⟩ := plane4 s1 hW i14 hi14
            by_cases g2 : i16 > i18
            · simp only [g2, ite_true]
              let* ⟨j3, hj3⟩ ← hcast_usize a ha0
              have ej3 : j3 = i14 := Std.UScalar.eq_of_val_eq (by omega)
              rw [ej3]
              step as ⟨a21, ha21⟩
              step as ⟨a22, ha22⟩
              have hW2 := mkHi i16 (by omega) (by rw [← h18']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g2)) a21 (by rw [ha21]; exact Std.Array.set_val_eq _ _ _)
              exact cont _ _ _ (by omega) hW2 (by simp)
            · simp only [g2, ite_false]
              step as ⟨a21, ha21⟩
              exact cont _ _ _ (by omega) hW hch
      · simp only [h2, ite_false]
        by_cases hp : s1.c.plane4 = true
        swap
        · simp only [hp, Bool.false_eq_true, ite_false]
          step as ⟨a21, ha21⟩
          exact cont _ _ _ (by omega) hW hch
        simp only [hp, ite_true]
        step as ⟨i13, h13⟩
        let* ⟨i14, h14⟩ ← hcast_usize a ha0
        have hi14 : i14.val = a.val.toNat := by omega
        have hl3 : i14.val < 3 := by omega
        step as ⟨i15, h15⟩
        have h15' : i15 = s1.nlo.val[i14.val]! := by rw [h15, gb _ _ (by rw [hlo3 s1]; omega)]
        obtain ⟨mkLo, _⟩ := plane4 s1 hW i14 hi14
        by_cases g1 : i13 < i15
        · simp only [g1, ite_true]
          let* ⟨j1, hj1⟩ ← hcast_usize a ha0
          have ej1 : j1 = i14 := Std.UScalar.eq_of_val_eq (by omega)
          rw [ej1]
          let* ⟨x16, back, hx16, hback⟩ ← Array.index_mut_usize_spec s1.nlo i14 (by rw [Std.Array.length, hlo3 s1]; omega)
          have e1 : (back i13).val = s1.nlo.val.set i14.val i13 := by rw [hback]; exact Std.Array.set_val_eq _ _ _
          have hW1 : Widened w s { s1 with nlo := back i13 } :=
            mkLo i13 (by omega) (by rw [← h15']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g1)) _ e1
          step as ⟨i17, h17⟩
          let* ⟨j2, hj2⟩ ← hcast_usize a ha0
          have ej2 : j2 = i14 := Std.UScalar.eq_of_val_eq (by omega)
          rw [ej2]
          step as ⟨i19, h19⟩
          have h19' : i19 = s1.nhi.val[i14.val]! := by rw [h19, gb _ _ (by rw [hhi3 s1]; omega)]
          obtain ⟨_, mkHi⟩ := plane4 _ hW1 i14 hi14
          by_cases g2 : i17 > i19
          · simp only [g2, ite_true]
            let* ⟨j3, hj3⟩ ← hcast_usize a ha0
            have ej3 : j3 = i14 := Std.UScalar.eq_of_val_eq (by omega)
            rw [ej3]
            step as ⟨a21, ha21⟩
            step as ⟨a22, ha22⟩
            have hW2 := mkHi i17 (by omega) (by show (s1.nhi.val[i14.val]!).val ≤ i17.val; rw [← h19']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g2))
              a21 (by rw [ha21]; exact Std.Array.set_val_eq _ _ _)
            exact cont _ _ _ (by omega) hW2 (by simp)
          · simp only [g2, ite_false]
            step as ⟨a21, ha21⟩
            exact cont _ _ _ (by omega) hW1 (by simp)
        · simp only [g1, ite_false]
          step as ⟨i16, h16⟩
          let* ⟨j1, hj1⟩ ← hcast_usize a ha0
          have ej1 : j1 = i14 := Std.UScalar.eq_of_val_eq (by omega)
          rw [ej1]
          step as ⟨i18, h18⟩
          have h18' : i18 = s1.nhi.val[i14.val]! := by rw [h18, gb _ _ (by rw [hhi3 s1]; omega)]
          obtain ⟨_, mkHi⟩ := plane4 s1 hW i14 hi14
          by_cases g2 : i16 > i18
          · simp only [g2, ite_true]
            let* ⟨j3, hj3⟩ ← hcast_usize a ha0
            have ej3 : j3 = i14 := Std.UScalar.eq_of_val_eq (by omega)
            rw [ej3]
            step as ⟨a21, ha21⟩
            step as ⟨a22, ha22⟩
            have hW2 := mkHi i16 (by omega) (by rw [← h18']; exact Int.le_of_lt ((IScalar.lt_equiv _ _).1 g2)) a21 (by rw [ha21]; exact Std.Array.set_val_eq _ _ _)
            exact cont _ _ _ (by omega) hW2 (by simp)
          · simp only [g2, ite_false]
            step as ⟨a21, ha21⟩
            exact cont _ _ _ (by omega) hW hch
  · simp only
    exact ⟨by simp, by simp, Widened.refl w s, fun _ => trivial⟩

/-- **`face_check` accepts every node of a representative word.** -/
theorem face_check_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (kn dir : Std.I32)
    (hdir : (dir.val = 1 ∧ kn.val = H) ∨ (dir.val = -1 ∧ kn.val = -(T : Int))) :
    u2rs.search.Search.face_check s kn dir ⦃ p =>
      p.1.1 = true ∧ Widened w s p.2 ∧ (p.1.2 = false → p.2 = s) ⦄ := by
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hr : -(T : Int) ≤ kn.val ∧ kn.val ≤ H := by
    rcases hdir with ⟨_, d2⟩ | ⟨_, d2⟩ <;> omega
  unfold u2rs.search.Search.face_check
  let* ⟨nx, hnx⟩ ← pp_spec s kn (by omega)
  have hnx' : nx.val = (Pv w (idx w kn.val) : Int) := by rw [hnx]; exact hL.pos _ hr.1 hr.2
  refine WP.spec_bind (face_outer hw hL kn dir nx hdir hnx') ?_
  rintro ⟨b, b1, s1⟩ h
  unfold FacePost at h
  simpa [WP.spec_ok] using h

/-- **The face part of `step_face`, without `-prime`**: the node is accepted and only `nlo`, `nhi` change.
(With `-prime`, `step_face` goes on to recompute `cdef` from `owed` when `face_check` reports a change; that
crossing count is not proved here.  `face_check_spec` is its input.) -/
theorem step_face_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : FaceWord w) (hL : FaceNode s w H T)
    (side r : Std.I32) (hp : s.c.prime = false) :
    u2rs.search.Search.step_face s side r ⦃ p => p.1.1 = true ∧ Widened w s p.2 ⦄ := by
  have h48 := hw.lenMax
  have hgap := hL.gap
  have hH := hL.hH
  have hT := hL.hT
  have main : ∀ (kn dir : Std.I32)
      (k : (Bool × Bool) × Srch → Result ((Bool × Bool) × Srch)),
      ((dir.val = 1 ∧ kn.val = H) ∨ (dir.val = -1 ∧ kn.val = -(T : Int))) →
      (∀ ch s1, Widened w s s1 → s1.c.prime = false → k ((true, ch), s1) = ok ((true, ch), s1)) →
      Std.bind (u2rs.search.Search.face_check s kn dir) k ⦃ p => p.1.1 = true ∧ Widened w s p.2 ⦄ := by
    intro kn dir k hd hk
    refine WP.spec_bind (face_check_spec hw hL kn dir hd) ?_
    rintro ⟨⟨o2, ch⟩, s1⟩ ⟨ho, hW, _⟩
    simp only at ho hW
    have hp1 : s1.c.prime = false := by rw [hW.frame]; exact hp
    subst ho
    rw [hk ch s1 hW hp1]
    simp [hW]
  unfold u2rs.search.Search.step_face
  by_cases hf : s.c.face = true
  · simp only [hf, ite_true]
    by_cases hs : side = 1#i32
    · simp only [hs, ite_true]
      step as ⟨kn, hkn⟩
      refine main kn (-1)#i32 _ (Or.inr ⟨by rfl, by omega⟩) ?_
      intro ch s1 _ h
      cases ch <;> simp [h]
    · try simp only [hs, ite_false]
      refine WP.spec_bind (show (ok s.nh : Result Std.I32) ⦃ x => x = s.nh ⦄ by simp) ?_
      rintro _ rfl
      refine WP.spec_bind (show (ok 1#i32 : Result Std.I32) ⦃ x => x = 1#i32 ⦄ by simp) ?_
      rintro _ rfl
      refine main s.nh 1#i32 _ (Or.inl ⟨by rfl, hH⟩) ?_
      intro ch s1 _ h
      cases ch <;> simp [h]
  · simp only [hf, Bool.false_eq_true, ite_false]
    by_cases hf4 : s.c.plane4 = true
    · simp only [hf4, ite_true]
      by_cases hs : side = 1#i32
      · simp only [hs, ite_true]
        step as ⟨kn, hkn⟩
        refine main kn (-1)#i32 _ (Or.inr ⟨by rfl, by omega⟩) ?_
        intro ch s1 _ h
        cases ch <;> simp [h]
      · try simp only [hs, ite_false]
        refine WP.spec_bind (show (ok s.nh : Result Std.I32) ⦃ x => x = s.nh ⦄ by simp) ?_
        rintro _ rfl
        refine WP.spec_bind (show (ok 1#i32 : Result Std.I32) ⦃ x => x = 1#i32 ⦄ by simp) ?_
        rintro _ rfl
        refine main s.nh 1#i32 _ (Or.inl ⟨by rfl, hH⟩) ?_
        intro ch s1 _ h
        cases ch <;> simp [h]
    · simp only [hf4, Bool.false_eq_true, ite_false, WP.spec_ok]
      exact ⟨trivial, Widened.refl w s⟩

end U2rs.Face
