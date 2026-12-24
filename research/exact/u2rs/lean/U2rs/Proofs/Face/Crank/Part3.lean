import U2rs.Proofs.Face.Base
import U2rs.Proofs.PSpec
import U2rs.Proofs.Face.Crank.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Face.Crank` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Face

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
  have h48 := hw.lenMax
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

end Face
end U2rs
