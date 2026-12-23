import U2rs.Proofs.Tau.Base
import U2rs.Proofs.Face.Base
/-! # `tau_dec` on the node of a word

`tau_dec_spec`: on a state that shows a node of the word `w` (`FaceNode`), the translated `tau_dec`
terminates without error, changes nothing but `tk`, returns -1, 0 or 1, and when it returns 1 then
`tk = leadE w` (with `leadE w` inside the head) and the word satisfies `Big w`.  No hypothesis on `w`
beyond being a polygon word of at most 48 letters. -/

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Tau
open U2rs.Face

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hL : FaceNode s w H T) (hp : IsPolygon w) (hN : w.length ≤ 48)
include hL hp hN

/-- the head letter at index `j < H` -/
theorem lt_head (s' : Srch) (hs' : s'.lb = s.lb) (j : Std.I32) (h0 : 0 ≤ j.val) (h1 : j.val < H) :
    u2rs.search.Search.lt s' j ⦃ r => r.val = (dir w j.val.toNat : Int) ⦄ := by
  have hg := hL.gap
  refine WP.spec_mono (lt_spec s' j (by omega)) (fun r hr => ?_)
  rw [hr, hs', hL.letters j.val (by omega) h1]
  have e : idx w j.val = j.val.toNat := by
    have := idx_nonneg w j.val.toNat (by omega)
    rwa [show ((j.val.toNat : Nat) : Int) = j.val by omega] at this
  rw [e]

/-- the tail letter at the signed index `j < 0` is letter `N + j` -/
theorem lt_tail (s' : Srch) (hs' : s'.lb = s.lb) (j : Std.I32) (h0 : -(T : Int) ≤ j.val) (h1 : j.val < 0) (m : Nat)
    (hm : (m : Int) = w.length + j.val) :
    u2rs.search.Search.lt s' j ⦃ r => r.val = (dir w m : Int) ⦄ := by
  have hg := hL.gap
  refine WP.spec_mono (lt_spec s' j (by omega)) (fun r hr => ?_)
  rw [hr, hs', hL.letters j.val h0 (by omega)]
  have e : idx w j.val = m := by
    have := idx_neg w (-j.val).toNat (by omega) (by omega)
    rw [show -(((-j.val).toNat : Nat) : Int) = j.val by omega] at this
    omega
  rw [e]

theorem dec_k : u2rs.search.Search.tau_dec_loop0 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit
      s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face
      s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk
      s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib
      s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend
      s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef
      s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay
      s.collect_on s.collected s.gw s.scr 0#i32 ⦃ r => 0 ≤ r.val ∧ r.val ≤ H ∧ (∀ i, i < r.val.toNat → dir w i = 0) ∧
      (r.val < H → dir w r.val.toNat ≠ 0) ⦄ := by
  have hH := hL.hH
  have hg := hL.gap
  unfold u2rs.search.Search.tau_dec_loop0
  apply loop.spec_decr_nat (fun k : Std.I32 => H - k.val.toNat)
    (fun k => 0 ≤ k.val ∧ k.val ≤ H ∧ ∀ i, i < k.val.toNat → dir w i = 0)
  · rintro k ⟨h0, h1, h2⟩
    unfold u2rs.search.Search.tau_dec_loop0.body
    by_cases hlt : k < s.nh
    · have hlt' : k.val < H := by scalar_tac
      simp only [hlt, ite_true]
      refine WP.spec_bind (lt_head hL hp hN _ (by rfl) k h0 hlt') (fun r hr => ?_)
      split
      · rename_i hz
        have hz' : dir w k.val.toNat = 0 := by
          have : r.val = 0 := by rw [hz]; rfl
          omega
        step as ⟨k1, hk1⟩
        refine ⟨by omega, by omega, fun i hi => ?_, by omega⟩
        by_cases e : i = k.val.toNat
        · subst e; exact hz'
        · exact h2 i (by omega)
      · rename_i hz
        have hz' : dir w k.val.toNat ≠ 0 := fun h => hz (IScalar.eq_of_val_eq (by rw [hr, h]; rfl))
        simp only [WP.spec_ok]
        exact ⟨h0, h1, h2, fun _ => hz'⟩
    · have : ¬ k.val < H := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨h0, h1, h2, fun h => absurd h this⟩
  · exact ⟨by simp, by simp, fun i h => absurd h (by simp)⟩

/-- the two letters at the tail end -/
theorem dec_tail (k : Std.I32) : u2rs.search.Search.tau_dec_loop1 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit
      s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face
      s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk
      s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib
      s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend
      s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx k s.crs s.cmn s.cmx s.cdef
      s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay
      s.collect_on s.collected s.gw s.scr (-2)#i32 0#i32 ⦃ r => (r.val = -2 ∧ ∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j)) ∨ r.val = -1 ∨ r.val = 0 ∨
      (r.val = 1 ∧ ∃ j, j < 2 ∧ dir w (w.length - 1 - j) = 0 ∧ ∀ j', j' < j → 2 ≤ dir w (w.length - 1 - j')) ⦄ := by
  have hT := hL.hT
  have hg := hL.gap
  unfold u2rs.search.Search.tau_dec_loop1
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => 2 - p.2.val.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ 2 ∧
      ((p.1.val = -2 ∧ ∀ j, j < p.2.val.toNat → 2 ≤ dir w (w.length - 1 - j)) ∨ p.1.val = -1 ∨ p.1.val = 0 ∨
       (p.1.val = 1 ∧ ∃ j, j < 2 ∧ dir w (w.length - 1 - j) = 0 ∧ ∀ j', j' < j → 2 ≤ dir w (w.length - 1 - j'))))
  · rintro ⟨res, j⟩ ⟨hj0, hj2, hinv⟩
    simp only at hj0 hj2 hinv ⊢
    unfold u2rs.search.Search.tau_dec_loop1.body
    by_cases hlt : j < 2#i32
    · have hlt' : j.val < 2 := by scalar_tac
      simp only [hlt, ite_true]
      by_cases hr : res = (-2)#i32
      · have hr' : res.val = -2 := by rw [hr]; rfl
        have hinv' : ∀ i, i < j.val.toNat → 2 ≤ dir w (w.length - 1 - i) := by
          rcases hinv with ⟨_, h⟩ | h | h | ⟨h, _⟩
          · exact h
          · omega
          · omega
          · omega
        simp only [hr, ite_true]
        by_cases hge : j >= s.nt
        · simp only [hge, ite_true, bind_ok]
          step as ⟨j1, hj1⟩
          refine ⟨by omega, by omega, Or.inr (Or.inl (by simp)), by omega⟩
        · have hge' : j.val < T := by scalar_tac
          simp only [hge, ite_false, bind_assoc]
          step as ⟨i1, hi1⟩
          have hm : ((w.length - 1 - j.val.toNat : Nat) : Int) = w.length + i1.val := by omega
          refine WP.spec_bind (lt_tail hL hp hN _ (by rfl) i1 (by omega) (by omega) _ hm) (fun c hc => ?_)
          have h6 := Lean42.Spec.dir_lt w hp.2.1 (w.length - 1 - j.val.toNat) (by omega)
          have hx := xor1_val c _ hc h6
          simp only [lift, bind_ok]
          have hrv : rev (dir w (w.length - 1 - j.val.toNat)) < 2 ↔ dir w (w.length - 1 - j.val.toNat) < 2 := by
            unfold rev; split <;> omega
          by_cases hc2 : (c ^^^ 1#i32) < 2#i32
          · have hc2' : dir w (w.length - 1 - j.val.toNat) < 2 := hrv.1 (by scalar_tac)
            simp only [hc2, ite_true, bind_ok]
            step as ⟨j1, hj1⟩
            have hb := cast_bool_one ((c ^^^ 1#i32) = 1#i32)
            refine ⟨by omega, by omega, ?_, by omega⟩
            by_cases hc1 : (c ^^^ 1#i32) = 1#i32
            · refine Or.inr (Or.inr (Or.inr ⟨by rw [hb, if_pos hc1], j.val.toNat, by omega, ?_, hinv'⟩))
              have : (c ^^^ 1#i32).val = 1 := by rw [hc1]; rfl
              have h1 : rev (dir w (w.length - 1 - j.val.toNat)) = 1 := by omega
              unfold rev at h1; split at h1 <;> omega
            · exact Or.inr (Or.inr (Or.inl (by rw [hb, if_neg hc1])))
          · have hc2' : 2 ≤ dir w (w.length - 1 - j.val.toNat) := by
              have : ¬ rev (dir w (w.length - 1 - j.val.toNat)) < 2 := fun h => hc2 (by scalar_tac)
              rw [hrv] at this; omega
            simp only [hc2, ite_false, bind_ok]
            step as ⟨j1, hj1⟩
            refine ⟨by omega, by omega, Or.inl ⟨by rfl, fun i h => ?_⟩, by omega⟩
            by_cases e : i = j.val.toNat
            · subst e; exact hc2'
            · exact hinv' i (by omega)
      · have hr' : res.val ≠ -2 := fun h => hr (IScalar.eq_of_val_eq (by rw [h]; rfl))
        simp only [hr, ite_false, WP.spec_ok]
        rcases hinv with ⟨h, _⟩ | h
        · exact absurd h hr'
        · exact Or.inr h
    · have hj : j.val.toNat = 2 := by scalar_tac
      simp only [hlt, ite_false, WP.spec_ok]
      rw [hj] at hinv
      exact hinv
  · exact ⟨by simp, by simp, Or.inl ⟨by rfl, fun i h => absurd h (by simp)⟩⟩

/-- the forward scan from the start -/
theorem dec_head (k res : Std.I32) (h2 : ∀ j, res.val = -2 → j < 2 → 2 ≤ dir w (w.length - 1 - j))
    (hres : res.val = -2 ∨ res.val = -1 ∨ res.val = 0 ∨ (res.val = 1 ∧ ∃ j, j < 2 ∧ dir w (w.length - 1 - j) = 0 ∧ ∀ j', j' < j → 2 ≤ dir w (w.length - 1 - j')))
    (hk0 : leadE w = 0) :
    u2rs.search.Search.tau_dec_loop2 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit
      s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face
      s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk
      s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib
      s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend
      s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx k s.crs s.cmn s.cmx s.cdef
      s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay
      s.collect_on s.collected s.gw s.scr s.c.n res 0#i32 ⦃ r => r.val = -2 ∨ r.val = -1 ∨ r.val = 0 ∨ (r.val = 1 ∧ Big w) ⦄ := by
  have hH := hL.hH
  have hg := hL.gap
  have h4 := hp.1
  have hn := hL.hn
  unfold u2rs.search.Search.tau_dec_loop2
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => w.length - p.2.val.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ w.length - 2 ∧
      ((p.1.val = -2 ∧ (∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j)) ∧ ∀ i, i < p.2.val.toNat → 2 ≤ dir w i) ∨
       p.1.val = -1 ∨ p.1.val = 0 ∨ (p.1.val = 1 ∧ Big w)))
  · rintro ⟨r, i⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.tau_dec_loop2.body
    step as ⟨i9, hi9⟩
    have done : r.val = -2 ∨ r.val = -1 ∨ r.val = 0 ∨ (r.val = 1 ∧ Big w) := by
      rcases hinv with ⟨e, _⟩ | e
      · exact Or.inl e
      · exact Or.inr e
    by_cases hlt : i < i9
    · have hlt' : i.val < w.length - 2 := by scalar_tac
      rw [if_pos hlt]
      by_cases hr : r = (-2)#i32
      · have hr' : r.val = -2 := by rw [hr]; rfl
        have hinv' : (∀ j, j < 2 → 2 ≤ dir w (w.length - 1 - j)) ∧ ∀ m, m < i.val.toNat → 2 ≤ dir w m := by
          rcases hinv with ⟨_, h⟩ | h | h | ⟨h, _⟩
          · exact h
          · omega
          · omega
          · omega
        simp only [if_pos hr]
        by_cases hge : i >= s.nh
        · simp only [hge, ite_true, bind_ok]
          step as ⟨i3, hi3⟩
          refine ⟨by omega, by omega, Or.inr (Or.inl (by simp)), by omega⟩
        · have hge' : i.val < H := by scalar_tac
          rw [if_neg hge]
          refine WP.spec_bind (show WP.spec _ (fun res1 : Std.I32 => ∃ c : Std.I32, c.val = (dir w i.val.toNat : Int) ∧
              res1 = if c < 2#i32 then IScalar.cast_fromBool .I32 (decide (c = 1#i32)) else r) from ?_) (fun res1 h => ?_)
          · refine WP.spec_bind (lt_head hL hp hN _ (by rfl) i h0 hge') (fun c hc => ?_)
            split
            · rename_i h
              simp only [WP.spec_ok]
              exact ⟨c, hc, by rw [if_pos h]⟩
            · rename_i h
              simp only [WP.spec_ok]
              exact ⟨c, hc, by rw [if_neg h]⟩
          obtain ⟨c, hc, rfl⟩ := h
          by_cases hc2 : c < 2#i32
          · have hc2' : dir w i.val.toNat < 2 := by scalar_tac
            simp only [if_pos hc2]
            step as ⟨i3, hi3⟩
            have hb := cast_bool_one (c = 1#i32)
            refine ⟨by omega, by omega, ?_, by omega⟩
            by_cases hc1 : c = 1#i32
            · refine Or.inr (Or.inr (Or.inr ⟨by rw [hb, if_pos hc1], Or.inl ⟨hk0, Or.inr ⟨hinv'.1,
                i.val.toNat, by omega, ?_, hinv'.2⟩⟩⟩))
              have : c.val = 1 := by rw [hc1]; rfl
              omega
            · exact Or.inr (Or.inr (Or.inl (by rw [hb, if_neg hc1])))
          · have hc2' : 2 ≤ dir w i.val.toNat := by scalar_tac
            simp only [if_neg hc2]
            step as ⟨i3, hi3⟩
            refine ⟨by omega, by omega, Or.inl ⟨hr', hinv'.1, fun m h => ?_⟩, by omega⟩
            by_cases e : m = i.val.toNat
            · subst e; exact hc2'
            · exact hinv'.2 m (by omega)
      · simp only [hr, ite_false, WP.spec_ok]
        exact done
    · simp only [hlt, ite_false, WP.spec_ok]
      exact done
  · refine ⟨by simp, by simp; omega, ?_⟩
    rcases hres with h | h | h | ⟨h, hb⟩
    · exact Or.inl ⟨h, fun j hj => h2 j h hj, fun i hi => absurd hi (by simp)⟩
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr ⟨h, Or.inl ⟨hk0, Or.inl hb⟩⟩))

/-- the comparison for `k >= 1` -/
theorem dec_cmp (k : Std.I32) (hk : k.val = leadE w) (hk0 : 0 < leadE w) (hkH : leadE w < H) :
    u2rs.search.Search.tau_dec_loop3 s.c.n s.c.alt s.c.split s.c.part_r s.c.part_m s.c.threads s.c.bfs_limit
      s.c.reduce s.c.tauleaf s.c.tour s.c.aot s.c.aotm s.c.aotc s.c.aotp s.c.prime s.c.stair s.c.face
      s.c.plane4 s.c.crank s.c.cycleaf s.c.adapt s.c.tau s.c.tauz s.c.tauax s.c.ax1d s.c.hkw s.c.hkk
      s.c.mstonly s.c.walk s.c.walk_lo s.c.walk_hi s.c.gwlim s.c.gwk s.c.gwsel s.c.pre1 s.c.w3inc s.c.lib
      s.c.selfc s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend
      s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx k s.crs s.cmn s.cmx s.cdef
      s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay
      s.collect_on s.collected s.gw s.scr s.c.n k (-2)#i32 0#i32 ⦃ r => r.val = -2 ∨ r.val = -1 ∨ r.val = 0 ∨ (r.val = 1 ∧ Big w) ⦄ := by
  have hH := hL.hH
  have hT := hL.hT
  have hg := hL.gap
  have h4 := hp.1
  have hn := hL.hn
  unfold u2rs.search.Search.tau_dec_loop3
  apply loop.spec_decr_nat (fun p : Std.I32 × Std.I32 => w.length - p.2.val.toNat)
    (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ w.length - leadE w ∧
      ((p.1.val = -2 ∧ ∀ j', j' < p.2.val.toNat → dir w (leadE w + j') = tletter w j') ∨
       p.1.val = -1 ∨ p.1.val = 0 ∨ (p.1.val = 1 ∧ Big w)))
  · rintro ⟨r, j⟩ ⟨h0, h1, hinv⟩
    simp only at h0 h1 hinv ⊢
    unfold u2rs.search.Search.tau_dec_loop3.body
    step as ⟨i, hi⟩
    have done : r.val = -2 ∨ r.val = -1 ∨ r.val = 0 ∨ (r.val = 1 ∧ Big w) := by
      rcases hinv with ⟨e, _⟩ | e
      · exact Or.inl e
      · exact Or.inr e
    by_cases hjlt : j < i
    · have hjlt' : j.val < w.length - leadE w := by scalar_tac
      simp only [hjlt, ite_true]
      by_cases hr : r = (-2)#i32
      · have hr' : r.val = -2 := by rw [hr]; rfl
        have hinv' : ∀ j', j' < j.val.toNat → dir w (leadE w + j') = tletter w j' := by
          rcases hinv with ⟨_, h⟩ | h | h | ⟨h, _⟩
          · exact h
          · omega
          · omega
          · omega
        simp only [if_pos hr]
        step as ⟨p1, hp1⟩
        step as ⟨i2, hi2⟩
        step as ⟨p2, hp2⟩
        have hp1v : p1.val = leadE w + j.val := by omega
        have hp2v : p2.val = w.length - 1 - j.val := by omega
        -- the two letters, read as in the code
        have rh : ∀ (s' : Srch), s'.lb = s.lb → ∀ p : Std.I32, 0 ≤ p.val → p.val < H → ∀ m : Nat, p.val = (m : Int) →
            WP.spec (u2rs.search.Search.lt s' p) (fun r => r.val = (dir w m : Int)) := by
          intro s' e p p0 p1 m hm
          refine WP.spec_mono (lt_head hL hp hN s' e p p0 p1) (fun r hr => ?_)
          rw [hr]; congr 2; omega
        have rt : ∀ (s' : Srch), s'.lb = s.lb → ∀ p : Std.I32, w.length - (T : Int) ≤ p.val → ¬ p.val < H →
            p.val < w.length → ∀ m : Nat, p.val = (m : Int) →
            WP.spec (do
              let i ← p - s.c.n
              u2rs.search.Search.lt s' i) (fun r => r.val = (dir w m : Int)) := by
          intro s' e p p0 p1 p2 m hm
          step as ⟨i, hi⟩
          exact lt_tail hL hp hN s' e i (by omega) (by omega) m (by omega)
        -- the comparison of the two letters
        let Cmp : Std.I32 → Prop := fun res =>
          (res.val = -2 ∧ dir w (leadE w + j.val.toNat) = tletter w j.val.toNat) ∨ res.val = 0 ∨
            (res.val = 1 ∧ tletter w j.val.toNat < dir w (leadE w + j.val.toNat))
        have cmp : ∀ a b : Std.I32, a.val = (dir w (leadE w + j.val.toNat) : Int) →
            b.val = (dir w (w.length - 1 - j.val.toNat) : Int) →
            WP.spec (do
              let i ← lift (b ^^^ 1#i32)
              let tt ← u2rs.search.Search.taul i
              if a != tt then ok (IScalar.cast_fromBool .I32 (a > tt)) else ok r) Cmp := by
          intro a b ha' hb'
          have h6 := Lean42.Spec.dir_lt w hp.2.1 (w.length - 1 - j.val.toNat) (by omega)
          have hrv : rev (dir w (w.length - 1 - j.val.toNat)) < 6 := by unfold rev; split <;> omega
          simp only [lift, bind_ok]
          refine WP.spec_bind (taul_spec _ _ (xor1_val b _ hb' h6) hrv) (fun tt htt => ?_)
          have htt' : tt.val = (tletter w j.val.toNat : Int) := htt
          by_cases hne : a != tt
          · simp only [hne, ite_true, WP.spec_ok]
            have hne' : a.val ≠ tt.val := by
              intro e
              rw [IScalar.eq_of_val_eq e] at hne
              simp at hne
            have hb2 := cast_bool_one (a > tt)
            by_cases hg' : a > tt
            · have : tt.val < a.val := by scalar_tac
              exact Or.inr (Or.inr ⟨by rw [hb2, if_pos hg'], by omega⟩)
            · exact Or.inr (Or.inl (by rw [hb2, if_neg hg']))
          · simp only [hne, Bool.false_eq_true, ite_false, WP.spec_ok]
            have he : a.val = tt.val := by simpa using hne
            exact Or.inl ⟨hr', by omega⟩
        -- what the loop does with the answer of the comparison
        have after : ∀ res : Std.I32, (res.val = -2 ∧ dir w (leadE w + j.val.toNat) = tletter w j.val.toNat) ∨
              res.val = 0 ∨ (res.val = 1 ∧ tletter w j.val.toNat < dir w (leadE w + j.val.toNat)) →
            ∀ m, m ≤ j.val.toNat + 1 →
            ((res.val = -2 ∧ ∀ j', j' < m → dir w (leadE w + j') = tletter w j') ∨ res.val = -1 ∨ res.val = 0 ∨
              (res.val = 1 ∧ Big w)) := by
          intro res hres m hm
          rcases hres with ⟨e, he⟩ | e | ⟨e, hlt⟩
          · refine Or.inl ⟨e, fun j' hj' => ?_⟩
            by_cases h : j' = j.val.toNat
            · subst h; exact he
            · exact hinv' j' (by omega)
          · exact Or.inr (Or.inr (Or.inl e))
          · exact Or.inr (Or.inr (Or.inr ⟨e, Or.inr ⟨hk0, j.val.toNat, by omega, hlt, hinv'⟩⟩))
        by_cases c1 : p1 < s.nh
        · have c1' : p1.val < H := by scalar_tac
          have R1 := rh {s with tk := k} rfl p1 (by omega) c1' (leadE w + j.val.toNat) (by omega)
          by_cases c2 : p2 < s.nh
          · have c2' : p2.val < H := by scalar_tac
            have R2 := rh {s with tk := k} rfl p2 (by omega) c2' (w.length - 1 - j.val.toNat) (by omega)
            simp only [if_pos c1, if_pos c2]
            refine WP.spec_bind (show WP.spec _ Cmp from ?_) (fun res hres => ?_)
            · refine WP.spec_bind R1 (fun a ha => ?_)
              refine WP.spec_bind R2 (fun b hb => ?_)
              exact cmp a b ha hb
            step as ⟨j1, hj1⟩
            refine ⟨by omega, by omega, after res hres _ (by omega), by omega⟩
          · have c2' : ¬ p2.val < H := by scalar_tac
            simp only [if_pos c1, if_neg c2]
            step as ⟨i3, hi3⟩
            by_cases d2 : p2 >= i3
            · have d2' : w.length - (T : Int) ≤ p2.val := by scalar_tac
              have R2 := rt {s with tk := k} rfl p2 d2' c2' (by omega) (w.length - 1 - j.val.toNat) (by omega)
              simp only [if_pos d2]
              refine WP.spec_bind (show WP.spec _ Cmp from ?_) (fun res hres => ?_)
              · refine WP.spec_bind R1 (fun a ha => ?_)
                step as ⟨x, hx⟩
                refine WP.spec_bind (lt_tail hL hp hN _ (by rfl) x (by omega) (by omega) _ (show ((w.length - 1 - j.val.toNat : Nat) : Int) = _ by omega)) (fun b hb => ?_)
                exact cmp a b ha hb
              step as ⟨j1, hj1⟩
              refine ⟨by omega, by omega, after res hres _ (by omega), by omega⟩
            · simp only [d2, ite_false, bind_ok]
              step as ⟨j1, hj1⟩
              refine ⟨by omega, by omega, Or.inr (Or.inl (by rfl)), by omega⟩
        · have c1' : ¬ p1.val < H := by scalar_tac
          simp only [if_neg c1]
          step as ⟨i3, hi3⟩
          by_cases d1 : p1 >= i3
          · have d1' : w.length - (T : Int) ≤ p1.val := by scalar_tac
            have R1 := rt {s with tk := k} rfl p1 d1' c1' (by omega) (leadE w + j.val.toNat) (by omega)
            simp only [if_pos d1]
            by_cases c2 : p2 < s.nh
            · have c2' : p2.val < H := by scalar_tac
              have R2 := rh {s with tk := k} rfl p2 (by omega) c2' (w.length - 1 - j.val.toNat) (by omega)
              simp only [if_pos c2]
              refine WP.spec_bind (show WP.spec _ Cmp from ?_) (fun res hres => ?_)
              · step as ⟨y, hy⟩
                refine WP.spec_bind (lt_tail hL hp hN _ (by rfl) y (by omega) (by omega) _ (show ((leadE w + j.val.toNat : Nat) : Int) = _ by omega)) (fun a ha => ?_)
                refine WP.spec_bind R2 (fun b hb => ?_)
                exact cmp a b ha hb
              step as ⟨j1, hj1⟩
              refine ⟨by omega, by omega, after res hres _ (by omega), by omega⟩
            · have c2' : ¬ p2.val < H := by scalar_tac
              simp only [if_neg c2]
              by_cases d2 : p2 >= i3
              · have d2' : w.length - (T : Int) ≤ p2.val := by scalar_tac
                have R2 := rt {s with tk := k} rfl p2 d2' c2' (by omega) (w.length - 1 - j.val.toNat) (by omega)
                simp only [if_pos d2]
                refine WP.spec_bind (show WP.spec _ Cmp from ?_) (fun res hres => ?_)
                · step as ⟨y, hy⟩
                  refine WP.spec_bind (lt_tail hL hp hN _ (by rfl) y (by omega) (by omega) _ (show ((leadE w + j.val.toNat : Nat) : Int) = _ by omega)) (fun a ha => ?_)
                  step as ⟨x, hx⟩
                  refine WP.spec_bind (lt_tail hL hp hN _ (by rfl) x (by omega) (by omega) _ (show ((w.length - 1 - j.val.toNat : Nat) : Int) = _ by omega)) (fun b hb => ?_)
                  exact cmp a b ha hb
                step as ⟨j1, hj1⟩
                refine ⟨by omega, by omega, after res hres _ (by omega), by omega⟩
              · simp only [d2, ite_false, bind_ok]
                step as ⟨j1, hj1⟩
                refine ⟨by omega, by omega, Or.inr (Or.inl (by rfl)), by omega⟩
          · simp only [d1, ite_false, bind_ok]
            step as ⟨j1, hj1⟩
            refine ⟨by omega, by omega, Or.inr (Or.inl (by rfl)), by omega⟩
      · simp only [hr, ite_false, WP.spec_ok]
        exact done
    · simp only [hjlt, ite_false, WP.spec_ok]
      exact done
  · exact ⟨by simp, by simp; omega, Or.inl ⟨by rfl, fun j' h => absurd h (by simp)⟩⟩

end

/-- what `tau_dec` returns on the node of a word -/
structure DecPost (s : Srch) (w : List Nat) (H : Nat) (p : Std.I32 × Srch) : Prop where
  frame : p.2 = { s with tk := p.2.tk }
  range : p.1.val = -1 ∨ p.1.val = 0 ∨ p.1.val = 1
  one : p.1.val = 1 → p.2.tk.val = leadE w ∧ leadE w < H ∧ Big w

theorem tau_dec_spec (s : Srch) (w : List Nat) (H T : Nat) (hL : FaceNode s w H T) (hp : IsPolygon w)
    (hN : w.length ≤ 48) : u2rs.search.Search.tau_dec s ⦃ p => DecPost s w H p ⦄ := by
  have hH := hL.hH
  have hT := hL.hT
  have hg := hL.gap
  have h4 := hp.1
  have none : DecPost s w H ((-1)#i32, s) := ⟨rfl, Or.inl (by simp), by simp⟩
  unfold u2rs.search.Search.tau_dec
  by_cases c1 : s.nh < 1#i32
  · simp only [c1, ite_true, WP.spec_ok]; exact none
  by_cases c2 : s.nt < 1#i32
  · simp only [c1, c2, ite_true, ite_false, WP.spec_ok]; exact none
  simp only [if_neg c1, if_neg c2]
  refine WP.spec_bind (dec_k hL hp hN) (fun k hk => ?_)
  obtain ⟨k0, kH, kz, knz⟩ := hk
  by_cases ck : k = s.nh
  · simp only [ck, ite_true, WP.spec_ok]; exact none
  have kH' : k.val < H := by
    have : k.val ≠ H := fun h => ck (IScalar.eq_of_val_eq (by omega))
    omega
  have kE : leadE w = k.val.toNat := leadE_eq_of w _ kz (by omega) (knz kH')
  simp only [ck, ite_false]
  have fin : ∀ res : Std.I32, res.val = -2 ∨ res.val = -1 ∨ res.val = 0 ∨ (res.val = 1 ∧ Big w) →
      WP.spec (if res = (-2)#i32 then ok (0#i32, { s with tk := k }) else ok (res, { s with tk := k }))
        (fun p => DecPost s w H p) := by
    intro res h
    split
    · rename_i e
      simp only [WP.spec_ok]
      exact ⟨rfl, Or.inr (Or.inl (by simp)), by simp⟩
    · rename_i e
      have e' : res.val ≠ -2 := fun h => e (IScalar.eq_of_val_eq (by rw [h]; rfl))
      simp only [WP.spec_ok]
      refine ⟨rfl, ?_, fun h1 => ?_⟩
      · rcases h with h | h | h | ⟨h, _⟩
        · exact absurd h e'
        · exact Or.inl h
        · exact Or.inr (Or.inl h)
        · exact Or.inr (Or.inr h)
      · have hb : Big w := by
          rcases h with h | h | h | ⟨_, h⟩
          · exact absurd h e'
          · simp only at h1; omega
          · simp only at h1; omega
          · exact h
        exact ⟨by show k.val = _; omega, by omega, hb⟩
  by_cases c0 : k = 0#i32
  · have h0 : leadE w = 0 := by
      have : k.val = 0 := by rw [c0]; rfl
      omega
    simp only [c0, ite_true]
    refine WP.spec_bind (dec_tail hL hp hN 0#i32) (fun res hres => ?_)
    refine WP.spec_bind (dec_head hL hp hN 0#i32 res ?_ ?_ h0) (fun res1 h1 => ?_)
    · intro j e hj
      rcases hres with ⟨_, h⟩ | h | h | ⟨h, _⟩
      · exact h j hj
      · omega
      · omega
      · omega
    · rcases hres with ⟨h, _⟩ | h
      · exact Or.inl h
      · exact Or.inr h
    · have := fin res1 h1
      rw [c0] at this
      exact this
  · have h0 : 0 < leadE w := by
      have : k.val ≠ 0 := fun h => c0 (IScalar.eq_of_val_eq (by simpa using h))
      omega
    simp only [c0, ite_false]
    refine WP.spec_bind (dec_cmp hL hp hN k (by omega) h0 (by omega)) (fun res h => ?_)
    exact fin res h

end U2rs.Tau
