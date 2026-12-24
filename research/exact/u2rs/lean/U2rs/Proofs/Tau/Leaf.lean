import U2rs.Proofs.Tau.Base
/-! # `tau_leaf_cut` never cuts a representative word

`tau_leaf_cut_spec`: with `-tau 1`, on the finished word of a representative (`Survive`, `TauOK`) the
translated `tau_leaf_cut` terminates without error and returns `false`. -/

set_option autoImplicit false
set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Tau

/-- the arrays of a leaf state hold the word and its vertices -/
structure LeafData (dirs : Std.Array Std.I32 57#usize) (pos : Std.Array Std.I32 58#usize) (w : List Nat) : Prop where
  d : ∀ i, i < w.length → (dirs.val[i]!).val = (dir w i : Int)
  p : ∀ i, i < w.length → (pos.val[i]!).val = (Pv w i : Int)

section
variable {dirs : Std.Array Std.I32 57#usize} {pos : Std.Array Std.I32 58#usize} {w : List Nat}
  (hs : Survive w) (hN : w.length ≤ maxN%) (hD : LeafData dirs pos w) (n k : Std.I32)
  (hn : n.val = w.length) (hk : k.val = leadE w)
include hs hN hD

theorem k_loop : u2rs.search.Search.tau_leaf_cut_loop0 dirs 0#i32 ⦃ r => r.val = leadE w ⦄ := by
  have hlt := leadE_lt w (by have := hs.1.1; omega) hs.1.2.2.1
  unfold u2rs.search.Search.tau_leaf_cut_loop0
  apply loop.spec_decr_nat (fun k : Std.I32 => leadE w - k.val.toNat)
    (fun k => 0 ≤ k.val ∧ k.val ≤ leadE w)
  · rintro k ⟨h0, h1⟩
    unfold u2rs.search.Search.tau_leaf_cut_loop0.body
    let* ⟨i, hi⟩ ← hcast_usize k h0
    refine WP.spec_bind (arr_at dirs i (by scalar_tac)) (fun i1 hi1 => ?_)
    have hi1v : i1.val = (dir w k.val.toNat : Int) := by
      rw [hi1, hD.d _ (by omega)]; congr 2; omega
    split
    · rename_i hz
      have hz' : dir w k.val.toNat = 0 := by
        have : i1.val = 0 := by rw [hz]; rfl
        omega
      have hne : k.val.toNat ≠ leadE w := fun h => dir_leadE w hlt (h ▸ hz')
      step as ⟨k1, hk1⟩
      omega
    · rename_i hz
      have hz' : dir w k.val.toNat ≠ 0 := by
        intro h
        exact hz (IScalar.eq_of_val_eq (by rw [hi1v, h]; rfl))
      simp only [WP.spec_ok]
      have : ¬ k.val.toNat < leadE w := fun h => hz' (dir_lt_leadE w _ h)
      omega
  · exact ⟨by simp, by scalar_tac⟩

include hn hk

/-- the ray scan: an answer `false` means no vertex lies on the ray beyond the first run -/
theorem over_loop : u2rs.search.Search.tau_leaf_cut_loop1 pos n k 0#i32 false
    ⦃ r => r = false → RayFree w ⦄ := by
  unfold u2rs.search.Search.tau_leaf_cut_loop1
  apply loop.spec_decr_nat (fun p : Std.I32 × Bool => w.length - p.1.val.toNat)
    (fun p => 0 ≤ p.1.val ∧ p.1.val ≤ w.length ∧ (p.2 = false → ∀ j, j < p.1.val.toNat →
      (vtx w j).y = 0 → (vtx w j).z = 0 → (vtx w j).x ≤ (leadE w : Int)))
  · rintro ⟨i, over⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.tau_leaf_cut_loop1.body
    by_cases hlt : i < n
    · simp only [hlt, ite_true]
      have hlt' : i.val < w.length := by scalar_tac
      cases over with
      | true => simp
      | false =>
        simp only [Bool.false_eq_true, ite_false]
        let* ⟨i1, hi1⟩ ← hcast_usize i h0
        refine WP.spec_bind (arr_at pos i1 (by scalar_tac)) (fun p hp => ?_)
        have hm : i1.val = i.val.toNat := by omega
        have hpv : p.val = (Pv w i.val.toNat : Int) := by rw [hp, hm, hD.p _ (by omega)]
        have hVB := vtx_VB hs (by omega) (m := i.val.toNat) (by omega)
        have hB := hVB.inB
        have hp0 : 0 ≤ p.val := by omega
        have hp1 : p.val < 131072 := by
          have : Pv w i.val.toNat < 131072 := by unfold Pv pk; unfold InB at hB; omega
          omega
        have hpn : p.val.toNat = pk (vtx w i.val.toNat) := by unfold Pv at hpv; omega
        let* ⟨i2, hi2, _, _⟩ ← Geometry.cz_spec p hp0 hp1
        refine WP.spec_bind ORG_spec (fun i3 hi3 => ?_)
        have hO0 : 0 ≤ i3.val := by omega
        have hO1 : i3.val < 131072 := by omega
        have hOn : i3.val.toNat = 14368 := by omega
        have hOz : L42.cz 14368 = 0 := by decide
        have hOy : L42.cy 14368 = 0 := by decide
        have hOx : L42.cx 14368 = 0 := by decide
        let* ⟨i4, hi4, _, _⟩ ← Geometry.cz_spec i3 hO0 hO1
        rw [hpn, cz_pk hB] at hi2
        rw [hOn, hOz] at hi4
        -- the step of the invariant
        have next : ∀ (o : Bool), (o = false → (vtx w i.val.toNat).y = 0 → (vtx w i.val.toNat).z = 0 →
              (vtx w i.val.toNat).x ≤ (leadE w : Int)) → ∀ i5 : Std.I32, i5.val = i.val + 1 →
            (o = false → ∀ j, j < i5.val.toNat → (vtx w j).y = 0 → (vtx w j).z = 0 → (vtx w j).x ≤ (leadE w : Int)) := by
          intro o ho i5 hi5 hf j hj hy hz
          by_cases hje : j = i.val.toNat
          · subst hje; exact ho hf hy hz
          · exact hinv rfl j (by omega) hy hz
        by_cases e1 : i2 = i4
        · have ez : (vtx w i.val.toNat).z = 0 := by
            have : i2.val = i4.val := by rw [e1]
            omega
          simp only [e1, ite_true, bind_assoc]
          let* ⟨i5, hi5, _, _⟩ ← Geometry.cy_spec p hp0
          let* ⟨i6, hi6, _, _⟩ ← Geometry.cy_spec i3 hO0
          rw [hpn, cy_pk hB] at hi5
          rw [hOn, hOy] at hi6
          by_cases e2 : i5 = i6
          · have ey : (vtx w i.val.toNat).y = 0 := by
              have : i5.val = i6.val := by rw [e2]
              omega
            simp only [e2, ite_true, bind_assoc]
            let* ⟨i7, hi7, _, _⟩ ← Geometry.cx_spec p hp0
            let* ⟨i8, hi8, _, _⟩ ← Geometry.cx_spec i3 hO0
            rw [hpn, cx_pk hB] at hi7
            rw [hOn, hOx] at hi8
            have hVx : -30 ≤ (vtx w i.val.toNat).x ∧ (vtx w i.val.toNat).x ≤ 30 := ⟨hB.1, hB.2.1⟩
            step as ⟨i9, hi9⟩
            split
            · simp only [bind_ok]
              step as ⟨i5, hi5⟩
              refine ⟨by omega, by omega, next true (by simp) i5 hi5, by omega⟩
            · rename_i hgt
              have hgt' : ¬ k.val < i9.val := by scalar_tac
              simp only [bind_ok]
              step as ⟨i5, hi5⟩
              refine ⟨by omega, by omega, fun _ => next false (fun _ _ _ => by omega) i5 hi5 rfl, by omega⟩
          · have ey : (vtx w i.val.toNat).y ≠ 0 := by
              intro h
              exact e2 (IScalar.eq_of_val_eq (by omega))
            simp only [e2, ite_false, bind_ok]
            step as ⟨i5, hi5⟩
            refine ⟨by omega, by omega, fun _ => next false (fun _ h _ => absurd h ey) i5 hi5 rfl, by omega⟩
        · have ez : (vtx w i.val.toNat).z ≠ 0 := by
            intro h
            exact e1 (IScalar.eq_of_val_eq (by omega))
          simp only [e1, ite_false, bind_ok]
          step as ⟨i5, hi5⟩
          refine ⟨by omega, by omega, fun _ => next false (fun _ _ h => absurd h ez) i5 hi5 rfl, by omega⟩
    · have hie : i.val.toNat = w.length := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      intro hf j hj hy hz
      exact hinv hf j (by omega) hy hz
  · exact ⟨by simp, by simp, fun _ j hj => absurd hj (by simp)⟩

omit hk in
/-- the two end letters are no x letters: the scan of the tail end finds nothing -/
theorem tail_loop (h2 : ∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j)) :
    u2rs.search.Search.tau_leaf_cut_loop2 dirs n (-1)#i32 0#i32 ⦃ r => r.val = -1 ⦄ := by
  have h4 := hs.1.1
  unfold u2rs.search.Search.tau_leaf_cut_loop2
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => 2 - p.2.val.toNat)
    (fun p => p.1.val = -1 ∧ 0 ≤ p.2.val ∧ p.2.val ≤ 2)
  · rintro ⟨res, j⟩ ⟨h1, hj0, hj2⟩
    simp only at h1 hj0 hj2 ⊢
    unfold u2rs.search.Search.tau_leaf_cut_loop2.body
    by_cases hlt : j < 2#i32
    · have hlt' : j.val < 2 := by scalar_tac
      have hres : res < 0#i32 := by scalar_tac
      simp only [hlt, ite_true, hres]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      let* ⟨i2, hi2⟩ ← hcast_usize i1 (by omega)
      refine WP.spec_bind (arr_at dirs i2 (by scalar_tac)) (fun i3 hi3 => ?_)
      have hm : i2.val = w.length - 1 - j.val.toNat := by omega
      have hv : i3.val = (dir w (w.length - 1 - j.val.toNat) : Int) := by rw [hi3, hm, hD.d _ (by omega)]
      have h6 := Lean42.Spec.dir_lt w hs.1.2.1 (w.length - 1 - j.val.toNat) (by omega)
      have hx := h2 j.val.toNat (by omega)
      have hc := xor1_val i3 _ hv h6
      simp only [lift, bind_ok]
      have hc2 : ¬ (i3 ^^^ 1#i32) < 2#i32 := by
        have : 2 ≤ rev (dir w (w.length - 1 - j.val.toNat)) := by unfold rev; split <;> omega
        scalar_tac
      simp only [hc2, ite_false, bind_ok]
      step as ⟨j1, hj1⟩
      omega
    · simp only [hlt, ite_false, WP.spec_ok]
      exact h1
  · exact ⟨rfl, by simp, by simp⟩

omit hk in
/-- the forward scan: answer 1 means the first x letter is w (west) -/
theorem head_loop (res : Std.I32) (hres : res.val = -1) :
    u2rs.search.Search.tau_leaf_cut_loop3 dirs n res 0#i32
      ⦃ r => r.val = 1 → ∃ i, i < w.length - 2 ∧ dir w i = 1 ∧ ∀ i', i' < i → 2 ≤ dir w i' ⦄ := by
  have h4 := hs.1.1
  unfold u2rs.search.Search.tau_leaf_cut_loop3
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => (if p.1.val < 0 then w.length - p.2.val.toNat else 0))
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ w.length - 2 ∧
      ((p.1.val = -1 ∧ ∀ i', i' < p.2.val.toNat → 2 ≤ dir w i') ∨
       (p.1.val = 0) ∨
       (p.1.val = 1 ∧ ∃ i, i < w.length - 2 ∧ dir w i = 1 ∧ ∀ i', i' < i → 2 ≤ dir w i')))
  · rintro ⟨r, i⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.tau_leaf_cut_loop3.body
    step as ⟨i1, hi1⟩
    have done : r.val = 1 → ∃ i, i < w.length - 2 ∧ dir w i = 1 ∧ ∀ i', i' < i → 2 ≤ dir w i' := by
      intro h
      rcases hinv with ⟨e, _⟩ | e | ⟨_, h'⟩
      · omega
      · omega
      · exact h'
    by_cases hlt : i < i1
    · have hlt' : i.val < w.length - 2 := by scalar_tac
      simp only [hlt, ite_true]
      by_cases hr : r < 0#i32
      · have hr' : r.val < 0 := by scalar_tac
        have hr1 : r.val = -1 ∧ ∀ i', i' < i.val.toNat → 2 ≤ dir w i' := by
          rcases hinv with h | e | ⟨e, _⟩
          · exact h
          · omega
          · omega
        simp only [hr, ite_true]
        let* ⟨i2, hi2⟩ ← hcast_usize i h0
        refine WP.spec_bind (arr_at dirs i2 (by scalar_tac)) (fun c hc => ?_)
        have hm : i2.val = i.val.toNat := by omega
        have hv : c.val = (dir w i.val.toNat : Int) := by rw [hc, hm, hD.d _ (by omega)]
        by_cases hc2 : c < 2#i32
        · have hc2' : dir w i.val.toNat < 2 := by scalar_tac
          simp only [hc2, ite_true, bind_ok]
          step as ⟨i3, hi3⟩
          have hb := cast_bool_one (c = 1#i32)
          have h01 : (IScalar.cast_fromBool .I32 (decide (c = 1#i32))).val = 0 ∨
              (IScalar.cast_fromBool .I32 (decide (c = 1#i32))).val = 1 := by
            rw [hb]; split <;> simp
          refine ⟨by omega, by omega, ?_, ?_⟩
          · by_cases hc1 : c = 1#i32
            · refine Or.inr (Or.inr ⟨by rw [hb, if_pos hc1], i.val.toNat, by omega, ?_, hr1.2⟩)
              have : c.val = 1 := by rw [hc1]; rfl
              omega
            · exact Or.inr (Or.inl (by rw [hb, if_neg hc1]))
          · rw [if_neg (by omega), if_pos hr']; omega
        · have hc2' : 2 ≤ dir w i.val.toNat := by scalar_tac
          simp only [hc2, ite_false, bind_ok]
          step as ⟨i3, hi3⟩
          refine ⟨by omega, by omega, Or.inl ⟨hr1.1, fun i' h => ?_⟩, ?_⟩
          · by_cases e : i' = i.val.toNat
            · subst e; exact hc2'
            · exact hr1.2 i' (by omega)
          · rw [if_pos hr', if_pos hr']; omega
      · simp only [hr, ite_false, WP.spec_ok]
        exact done
    · simp only [hlt, ite_false, WP.spec_ok]
      exact done
  · exact ⟨by simp, by simp; omega, Or.inl ⟨hres, fun i' h => absurd h (by simp)⟩⟩

/-- the comparison for `k >= 1`: answer 1 means the first difference has w bigger -/
theorem cmp_loop (hk0 : 0 < leadE w) :
    u2rs.search.Search.tau_leaf_cut_loop4 dirs n k (-1)#i32 0#i32
      ⦃ r => r.val = 1 → ∃ j, j < w.length - leadE w ∧ tletter w j < dir w (leadE w + j) ∧
        ∀ j', j' < j → dir w (leadE w + j') = tletter w j' ⦄ := by
  have h4 := hs.1.1
  have hlt := leadE_lt w (by omega) hs.1.2.2.1
  unfold u2rs.search.Search.tau_leaf_cut_loop4
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => (if p.1.val < 0 then w.length - p.2.val.toNat else 0))
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ w.length - leadE w ∧
      ((p.1.val = -1 ∧ ∀ j', j' < p.2.val.toNat → dir w (leadE w + j') = tletter w j') ∨
       (p.1.val = 0) ∨
       (p.1.val = 1 ∧ ∃ j, j < w.length - leadE w ∧ tletter w j < dir w (leadE w + j) ∧
          ∀ j', j' < j → dir w (leadE w + j') = tletter w j')))
  · rintro ⟨r, j⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.tau_leaf_cut_loop4.body
    step as ⟨i, hi⟩
    have done : r.val = 1 → ∃ j, j < w.length - leadE w ∧ tletter w j < dir w (leadE w + j) ∧
        ∀ j', j' < j → dir w (leadE w + j') = tletter w j' := by
      intro h
      rcases hinv with ⟨e, _⟩ | e | ⟨_, h'⟩
      · omega
      · omega
      · exact h'
    by_cases hjlt : j < i
    · have hjlt' : j.val < w.length - leadE w := by scalar_tac
      simp only [hjlt, ite_true]
      by_cases hr : r < 0#i32
      · have hr' : r.val < 0 := by scalar_tac
        have hr1 : r.val = -1 ∧ ∀ j', j' < j.val.toNat → dir w (leadE w + j') = tletter w j' := by
          rcases hinv with h | e | ⟨e, _⟩
          · exact h
          · omega
          · omega
        simp only [hr, ite_true]
        step as ⟨i1, hi1⟩
        let* ⟨i2, hi2⟩ ← hcast_usize i1 (by omega)
        refine WP.spec_bind (arr_at dirs i2 (by scalar_tac)) (fun h hh => ?_)
        have hm : i2.val = leadE w + j.val.toNat := by omega
        have hhv : h.val = (dir w (leadE w + j.val.toNat) : Int) := by rw [hh, hm, hD.d _ (by omega)]
        step as ⟨i3, hi3⟩
        step as ⟨i4, hi4⟩
        let* ⟨i5, hi5⟩ ← hcast_usize i4 (by omega)
        refine WP.spec_bind (arr_at dirs i5 (by scalar_tac)) (fun i6 hi6 => ?_)
        have hm2 : i5.val = w.length - 1 - j.val.toNat := by omega
        have hv6 : i6.val = (dir w (w.length - 1 - j.val.toNat) : Int) := by rw [hi6, hm2, hD.d _ (by omega)]
        have h6 := Lean42.Spec.dir_lt w hs.1.2.1 (w.length - 1 - j.val.toNat) (by omega)
        simp only [lift, bind_ok]
        have hrv : rev (dir w (w.length - 1 - j.val.toNat)) < 6 := by unfold rev; split <;> omega
        refine WP.spec_bind (taul_spec _ _ (xor1_val i6 _ hv6 h6) hrv) (fun tt htt => ?_)
        have htt' : tt.val = (tletter w j.val.toNat : Int) := htt
        by_cases hne : h != tt
        · have hne' : h.val ≠ tt.val := by
            intro e
            rw [IScalar.eq_of_val_eq e] at hne
            simp at hne
          simp only [hne, ite_true, bind_ok]
          step as ⟨j1, hj1⟩
          have hb := cast_bool_one (h > tt)
          have h01 : (IScalar.cast_fromBool .I32 (decide (h > tt))).val = 0 ∨
              (IScalar.cast_fromBool .I32 (decide (h > tt))).val = 1 := by
            rw [hb]; split <;> simp
          refine ⟨by omega, by omega, ?_, ?_⟩
          · by_cases hg : h > tt
            · refine Or.inr (Or.inr ⟨by rw [hb, if_pos hg], j.val.toNat, by omega, ?_, hr1.2⟩)
              have : tt.val < h.val := by scalar_tac
              omega
            · exact Or.inr (Or.inl (by rw [hb, if_neg hg]))
          · rw [if_neg (by omega), if_pos hr']; omega
        · have he : h.val = tt.val := by simpa using hne
          simp only [hne, Bool.false_eq_true, ite_false, bind_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by omega, Or.inl ⟨hr1.1, fun j' hj' => ?_⟩, ?_⟩
          · by_cases e : j' = j.val.toNat
            · subst e; omega
            · exact hr1.2 j' (by omega)
          · rw [if_pos hr', if_pos hr']; omega
      · simp only [hr, ite_false, WP.spec_ok]
        exact done
    · simp only [hjlt, ite_false, WP.spec_ok]
      exact done
  · exact ⟨by simp, by simp; omega, Or.inl ⟨rfl, fun j' h => absurd h (by simp)⟩⟩

end

/-- **`tau_leaf_cut` returns `false` on a representative word** (`-tau 1`). -/
theorem tau_leaf_cut_spec (s : u2rs.search.Search) (w : List Nat) (hs : Survive w) (hτ : TauOK w)
    (hN : w.length ≤ maxN%) (hc : s.c.tau.val = 1) (hn : s.c.n.val = w.length) (hD : LeafData s.dirs s.pos w) :
    u2rs.search.Search.tau_leaf_cut s ⦃ b => b = false ⦄ := by
  have hc1 : s.c.tau = 1#i32 := IScalar.eq_of_val_eq hc
  unfold u2rs.search.Search.tau_leaf_cut
  refine WP.spec_bind (k_loop hs hN hD) (fun k hk => ?_)
  simp only [hc1, ite_true]
  refine WP.spec_bind (over_loop hs hN hD s.c.n k hn hk) (fun over hover => ?_)
  cases over with
  | true => simp
  | false =>
    have hr : RayFree w := hover rfl
    have nb : ¬ Big w := fun h => ray_of_big hs hτ h hr
    simp only [Bool.false_eq_true, ite_false]
    by_cases hk0 : k = 0#i32
    · have h0 : leadE w = 0 := by
        have : k.val = 0 := by rw [hk0]; rfl
        omega
      have h2 := ends_not_x hs hr h0
      simp only [hk0, ite_true]
      refine WP.spec_bind (tail_loop hs hN hD s.c.n hn h2) (fun res hres => ?_)
      refine WP.spec_bind (head_loop hs hN hD s.c.n hn res hres) (fun res1 h1 => ?_)
      simp only [WP.spec_ok, decide_eq_false_iff_not]
      intro e
      exact nb (Or.inl ⟨h0, Or.inr ⟨h2, h1 (by rw [e]; rfl)⟩⟩)
    · have h0 : 0 < leadE w := by
        have : k.val ≠ 0 := fun h => hk0 (IScalar.eq_of_val_eq (by simpa using h))
        omega
      simp only [hk0, ite_false]
      refine WP.spec_bind (cmp_loop hs hN hD s.c.n k hn hk h0) (fun res h1 => ?_)
      simp only [WP.spec_ok, decide_eq_false_iff_not]
      intro e
      exact nb (Or.inr ⟨h0, h1 (by rw [e]; rfl)⟩)

end U2rs.Tau
