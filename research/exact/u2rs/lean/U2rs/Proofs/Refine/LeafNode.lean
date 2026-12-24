import U2rs.Proofs.Refine.LeafOk
import U2rs.Proofs.Tau.Leaf
import U2rs.Proofs.Plane.Undo

/-! # The leaf: `closing` at the last node of `w` outputs `w` -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec L42.SP

namespace U2rs.Refine
open U2rs U2rs.Main

/-- the placed letters and vertices, read from the Rust arrays -/
theorem node_reads {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St}
    (h : NodeCore w s occ st) :
    (∀ j < st.H, (s.lb.val[60 + j]!).val = (Lean42.Spec.dir w j : Int)) ∧
    (∀ k < st.T, (s.lb.val[60 - st.T + k]!).val = (Lean42.Spec.dir w (w.length - st.T + k) : Int)) ∧
    (∀ j ≤ st.H, (s.pb.val[60 + j]!).val = (Pv w j : Int)) ∧
    (∀ k < st.T, (s.pb.val[60 - st.T + k]!).val = (Pv w (w.length - st.T + k) : Int)) := by
  have hR := h.rel
  have hG := h.good
  have hHT := hR.hHT
  have hgap := hG.gap
  refine ⟨fun j hj => ?_, fun k hk => ?_, fun j hj => ?_, fun k hk => ?_⟩
  · rw [hR.hd j hj, hG.hd, List.getElem!_eq_getElem?_getD, g_hdW, if_pos (by omega)]
    simp only [Option.getD_some]; congr 2; omega
  · rw [show 60 - st.T + k = 60 - (st.T - k) by omega, hR.td (st.T - k) (by omega) (by omega), hG.td,
      List.getElem!_eq_getElem?_getD, g_tdW, if_pos (by omega)]
    simp only [Option.getD_some]; congr 2; omega
  · rw [hR.hp j hj, hG.hp, List.getElem!_eq_getElem?_getD, g_hpW, if_pos (by omega)]
    simp only [Option.getD_some]; congr 2; omega
  · rw [show 60 - st.T + k = 60 - (st.T - k) by omega, hR.tp (st.T - k) (by omega), hG.tp,
      List.getElem!_eq_getElem?_getD, g_tpW, if_pos (by omega)]
    simp only [Option.getD_some]; congr 2; omega

/-- the output loop writes the letters through `DC` -/
theorem out_loop {n : Std.I32} {a : Std.Array Std.I32 57#usize} {w1 : alloc.vec.Vec Std.U8} {w : List Nat}
    {w0 : alloc.vec.Vec Std.U8} (h0 : w0.val = []) (hn : n.val = w.length) (hN : w.length ≤ maxN%) (h6 : ∀ d ∈ w, d < 6)
    (ha : ∀ j < w.length, (a.val[j]!).val = (Lean42.Spec.dir w j : Int))
    (h : u2rs.search.Search.leaf_loop21 n a w0 0#usize = ok w1) : w1.val = encodeWord w := by
  unfold u2rs.search.Search.leaf_loop21 at h
  refine loop_ok_inv _ (fun x => x.2.val ≤ w.length ∧ x.1.val = encodeWord (w.take x.2.val))
    (fun r => r.val = encodeWord w) ?_ _ w1 ⟨by simp, by simp [h0, encodeWord]⟩ h
  rintro ⟨v, i⟩ cf ⟨hi, hv⟩ hb
  dsimp only at hi hv hb
  unfold u2rs.search.Search.leaf_loop21.body at hb
  obtain ⟨i2, h2, hb⟩ := ok_bind_inv hb
  have v2 : i2.val = w.length := by rw [hcast_nat h2 (by omega)]; omega
  by_cases hlt : i < i2
  · rw [if_pos hlt] at hb
    have hiv : i.val < w.length := by scalar_tac
    obtain ⟨i3, h3, hb⟩ := ok_bind_inv hb
    obtain ⟨i4, h4, hb⟩ := ok_bind_inv hb
    obtain ⟨i5, h5, hb⟩ := ok_bind_inv hb
    obtain ⟨v', h6', hb⟩ := ok_bind_inv hb
    obtain ⟨i6, h7, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have d3 := ha i.val hiv
    rw [← (arr_index_inv h3).2] at d3
    have l3 := dir_lt h6 i.val
    have v4 : i4.val = Lean42.Spec.dir w i.val := by rw [hcast_nat h4 (by omega), d3, Int.toNat_natCast]
    have v7 : i6.val = i.val + 1 := uadd_inv h7 (by omega) (by simp)
    refine ⟨by omega, ?_⟩
    rw [push_ok_val h6', hv, v7, List.take_succ,
      show w[i.val]? = some (Lean42.Spec.dir w i.val) by rw [getElem?_word, if_pos (by omega)]]
    unfold encodeWord
    rw [List.map_append]
    congr 1
    show [i5] = [dcByte (Lean42.Spec.dir w i.val)]
    rw [(arr_index_inv h5).2, v4]
    rcases (show Lean42.Spec.dir w i.val = 0 ∨ Lean42.Spec.dir w i.val = 1 ∨ Lean42.Spec.dir w i.val = 2 ∨
      Lean42.Spec.dir w i.val = 3 ∨ Lean42.Spec.dir w i.val = 4 ∨ Lean42.Spec.dir w i.val = 5 by omega) with
      e | e | e | e | e | e <;> rw [e] <;> simp [u2rs.cfg.DC, dcByte, Std.Array.make]
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    rw [hv, List.take_of_length_le (by scalar_tac)]

/-- `leaf` copies the vertices, shifted, into the array the reducer reads -/
theorem shift_loop {N : Nat} {n shift : Std.I32} {a : Std.Array Std.I32 58#usize} {v0 v1 : Std.Array Std.I32 56#usize}
    (hn : n.val = N) (hN : N ≤ maxN%) (h : u2rs.search.Search.leaf_loop4 n a v0 shift 0#usize = ok v1) :
    ∀ j < N, (v1.val[j]!).val = (a.val[j]!).val + shift.val := by
  unfold u2rs.search.Search.leaf_loop4 at h
  refine loop_ok_inv _ (fun x => x.2.val ≤ N ∧ ∀ j < x.2.val, (x.1.val[j]!).val = (a.val[j]!).val + shift.val)
    (fun r => ∀ j < N, (r.val[j]!).val = (a.val[j]!).val + shift.val) ?_ _ v1 ⟨by simp, by simp⟩ h
  rintro ⟨v, i⟩ cf ⟨hi, hv⟩ hb
  dsimp only at hi hv hb
  unfold u2rs.search.Search.leaf_loop4.body at hb
  obtain ⟨i2, h2, hb⟩ := ok_bind_inv hb
  have v2 : i2.val = N := by rw [hcast_nat h2 (by omega)]; omega
  by_cases hlt : i < i2
  · rw [if_pos hlt] at hb
    have hiv : i.val < N := by scalar_tac
    obtain ⟨i3, h3, hb⟩ := ok_bind_inv hb
    obtain ⟨i4, h4, hb⟩ := ok_bind_inv hb
    obtain ⟨v', h6, hb⟩ := ok_bind_inv hb
    obtain ⟨i5, h7, hb⟩ := ok_bind_inv hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    dsimp only
    have v7 : i5.val = i.val + 1 := uadd_inv h7 (by omega) (by simp)
    refine ⟨by omega, fun j hj => ?_⟩
    rw [(arr_update_inv h6).2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    split
    · rename_i e
      rw [iadd_inv h4, (arr_index_inv h3).2, e]
    · exact hv j (by omega)
  · rw [if_neg hlt] at hb
    rw [← Aeneas.Std.Result.ok_injective hb]
    have : N ≤ i.val := by scalar_tac
    exact fun j hj => hv j (by omega)

set_option maxHeartbeats 2000000 in
/-- `leaf` with the last letter of `w` outputs `w` -/
theorem leaf_finds {w : List Nat} {s s' : Srch} {occ : _root_.Array Bool} {st : L42.St} {c : Std.I32}
    (hS : Survive w) (hN : w.length ≤ maxN%) (hτ : TauOK w) (h : NodeCore w s occ st) (hlen : st.H + st.T + 1 = w.length)
    (hc : c.val = (Lean42.Spec.dir w st.H : Int)) (hok : u2rs.search.Search.leaf s c = ok s') : wordInOut w s' := by
  obtain ⟨rl1, rl2, rp1, rp2⟩ := node_reads h
  have hcf := h.cfg
  have hcn : s.c.n.val = w.length := h.rel.hN
  have hH := h.rel.hH
  have hT := h.rel.hT
  unfold u2rs.search.Search.leaf at hok
  obtain ⟨i, -, hok⟩ := ok_bind_inv hok
  obtain ⟨a, ha, hok⟩ := ok_bind_inv hok
  obtain ⟨i1, hi1, hok⟩ := ok_bind_inv hok
  obtain ⟨a1, ha1, hok⟩ := ok_bind_inv hok
  obtain ⟨a2, ha2, hok⟩ := ok_bind_inv hok
  obtain ⟨i2, hi2, hok⟩ := ok_bind_inv hok
  obtain ⟨a3, ha3, hok⟩ := ok_bind_inv hok
  obtain ⟨a4, ha4, hok⟩ := ok_bind_inv hok
  obtain ⟨a5, ha5, hok⟩ := ok_bind_inv hok
  obtain ⟨i3, hi3, hok⟩ := ok_bind_inv hok
  obtain ⟨a6, ha6, hok⟩ := ok_bind_inv hok
  obtain ⟨b, hb, hok⟩ := ok_bind_inv hok
  have o1 : (1#i32 : Std.I32).val = 1 := rfl
  have v1 : i1.val = st.H := by rw [hcast_nat hi1 (by omega), hH]; simp
  have v3 : i3.val = w.length := by rw [hcast_nat hi3 (by omega)]; omega
  have e1 := (arr_update_inv ha1).2
  have e3 := (arr_update_inv ha3).2
  have e6 := (arr_update_inv ha6).2
  -- the letters
  have f0 : ∀ j < st.H, (a.val[j]!).val = (Lean42.Spec.dir w j : Int) := by
    unfold u2rs.search.Search.leaf_loop0 at ha
    refine loop_ok_inv _
      (fun x => 0 ≤ x.2.val ∧ x.2.val ≤ (st.H : Int) ∧ ∀ j : Nat, (j : Int) < x.2.val → (x.1.val[j]!).val = (Lean42.Spec.dir w j : Int))
      (fun r => ∀ j < st.H, (r.val[j]!).val = (Lean42.Spec.dir w j : Int)) ?_ _ a
      ⟨(show (0 : Int) ≤ (0#i32 : Std.I32).val by decide), by show (0 : Int) ≤ _; omega, fun j hj => by change (j : Int) < 0 at hj; omega⟩ ha
    rintro ⟨y, k⟩ cf ⟨k0, k1, hinv⟩ hb
    dsimp only at k0 k1 hinv hb
    unfold u2rs.search.Search.leaf_loop0.body at hb
    by_cases hlt : k < s.nh
    · rw [if_pos hlt] at hb
      have hkv : k.val < s.nh.val := hlt
      obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
      obtain ⟨k', hk', hb⟩ := ok_bind_inv hb
      obtain ⟨y', hy', hb⟩ := ok_bind_inv hb
      obtain ⟨k2, hk2, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have w2 := iadd_inv hk2
      have wk := hcast_nat hk' k0
      have ex : x = s.lb.val[(60 + k.val).toNat]! := (lt_inv hx).2.2
      refine ⟨by omega, by omega, fun j hj => ?_⟩
      rw [(arr_update_inv hy').2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
      by_cases hjk : j = k'.val
      · rw [if_pos hjk, ex, show (60 + k.val).toNat = 60 + j by omega]; exact rl1 j (by omega)
      · rw [if_neg hjk]; exact hinv j (by omega)
    · rw [if_neg hlt] at hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have hkv : ¬ k.val < s.nh.val := hlt
      exact fun j hj => hinv j (by omega)
  have f1 : ∀ j ≤ st.H, (a1.val[j]!).val = (Lean42.Spec.dir w j : Int) := by
    intro j hj
    rw [e1, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
    by_cases hjH : j = i1.val
    · rw [if_pos hjH, hc, hjH, v1]
    · rw [if_neg hjH]; exact f0 j (by omega)
  have f2 : ∀ j < w.length, (a2.val[j]!).val = (Lean42.Spec.dir w j : Int) := by
    unfold u2rs.search.Search.leaf_loop1 at ha2
    refine loop_ok_inv _
      (fun x => 0 ≤ x.2.val ∧ x.2.val ≤ (st.T : Int) ∧
        ∀ j : Nat, (j : Int) < st.H + 1 + x.2.val → (x.1.val[j]!).val = (Lean42.Spec.dir w j : Int))
      (fun r => ∀ j < w.length, (r.val[j]!).val = (Lean42.Spec.dir w j : Int)) ?_ _ a2
      ⟨(show (0 : Int) ≤ (0#i32 : Std.I32).val by decide), by show (0 : Int) ≤ _; omega, fun j hj => by
        change (j : Int) < st.H + 1 + 0 at hj; exact f1 j (by omega)⟩ ha2
    rintro ⟨y, k⟩ cf ⟨k0, k1, hinv⟩ hb
    dsimp only at k0 k1 hinv hb
    unfold u2rs.search.Search.leaf_loop1.body at hb
    by_cases hlt : k < s.nt
    · rw [if_pos hlt] at hb
      have hkv : k.val < s.nt.val := hlt
      obtain ⟨n1, hn1, hb⟩ := ok_bind_inv hb
      obtain ⟨n2, hn2, hb⟩ := ok_bind_inv hb
      obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
      obtain ⟨n3, hn3, hb⟩ := ok_bind_inv hb
      obtain ⟨n4, hn4, hb⟩ := ok_bind_inv hb
      obtain ⟨k', hk', hb⟩ := ok_bind_inv hb
      obtain ⟨y', hy', hb⟩ := ok_bind_inv hb
      obtain ⟨k2, hk2, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have w2 := iadd_inv hk2
      have x1 : n1.val = -s.nt.val := neg_inv hn1
      have x2 := iadd_inv hn2
      have x3 := iadd_inv hn3
      have x4 := iadd_inv hn4
      have wk := hcast_nat hk' (by omega)
      have ex : x = s.lb.val[(60 + n2.val).toNat]! := (lt_inv hx).2.2
      refine ⟨by omega, by omega, fun j hj => ?_⟩
      rw [(arr_update_inv hy').2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
      by_cases hjk : j = k'.val
      · rw [if_pos hjk, ex, show (60 + n2.val).toNat = 60 - st.T + k.val.toNat by omega, rl2 _ (by omega)]
        congr 2; omega
      · rw [if_neg hjk]; exact hinv j (by omega)
    · rw [if_neg hlt] at hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have hkv : ¬ k.val < s.nt.val := hlt
      exact fun j hj => hinv j (by omega)
  -- the vertices
  have horg : i2.val = (L42.ORG : Int) := by
    have hs : u2rs.cfg.ORG ⦃ r => r.val = 14368 ⦄ := by unfold u2rs.cfg.ORG; step*
    have := ok_post hs hi2
    rw [this]; decide
  have hP0 : Pv w 0 = L42.ORG := by unfold Pv; rw [L42.SP.vtx_zero, ORG_eq]
  have hPN : Pv w w.length = L42.ORG := by unfold Pv; rw [hS.1.2.2.1, ORG_eq]
  have g3 : (a3.val[0]!).val = (Pv w 0 : Int) := by
    rw [e3, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp), if_pos (by rfl), horg, hP0]
  have g4 : ∀ j ≤ st.H, (a4.val[j]!).val = (Pv w j : Int) := by
    unfold u2rs.search.Search.leaf_loop2 at ha4
    refine loop_ok_inv _
      (fun x => 1 ≤ x.2.val ∧ x.2.val ≤ (st.H + 1 : Int) ∧ ∀ j : Nat, (j : Int) < x.2.val → (x.1.val[j]!).val = (Pv w j : Int))
      (fun r => ∀ j ≤ st.H, (r.val[j]!).val = (Pv w j : Int)) ?_ _ a4
      ⟨(show (1 : Int) ≤ (1#i32 : Std.I32).val by decide), by show (1 : Int) ≤ _; omega, fun j hj => by
        change (j : Int) < 1 at hj; obtain rfl : j = 0 := by omega
        exact g3⟩ ha4
    rintro ⟨y, k⟩ cf ⟨k0, k1, hinv⟩ hb
    dsimp only at k0 k1 hinv hb
    unfold u2rs.search.Search.leaf_loop2.body at hb
    by_cases hlt : k ≤ s.nh
    · rw [if_pos hlt] at hb
      have hkv : k.val ≤ s.nh.val := hlt
      obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
      obtain ⟨k', hk', hb⟩ := ok_bind_inv hb
      obtain ⟨y', hy', hb⟩ := ok_bind_inv hb
      obtain ⟨k2, hk2, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have w2 := iadd_inv hk2
      have wk := hcast_nat hk' (by omega)
      have ex : x = s.pb.val[(60 + k.val).toNat]! := (pp_inv hx).2.2
      refine ⟨by omega, by omega, fun j hj => ?_⟩
      rw [(arr_update_inv hy').2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
      by_cases hjk : j = k'.val
      · rw [if_pos hjk, ex, show (60 + k.val).toNat = 60 + j by omega]; exact rp1 j (by omega)
      · rw [if_neg hjk]; exact hinv j (by omega)
    · rw [if_neg hlt] at hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have hkv : ¬ k.val ≤ s.nh.val := hlt
      exact fun j hj => hinv j (by omega)
  have g5 : ∀ j < w.length, (a5.val[j]!).val = (Pv w j : Int) := by
    unfold u2rs.search.Search.leaf_loop3 at ha5
    refine loop_ok_inv _
      (fun x => 0 ≤ x.2.val ∧ x.2.val ≤ (st.T : Int) ∧
        ∀ j : Nat, (j : Int) < st.H + 1 + x.2.val → (x.1.val[j]!).val = (Pv w j : Int))
      (fun r => ∀ j < w.length, (r.val[j]!).val = (Pv w j : Int)) ?_ _ a5
      ⟨(show (0 : Int) ≤ (0#i32 : Std.I32).val by decide), by show (0 : Int) ≤ _; omega, fun j hj => by
        change (j : Int) < st.H + 1 + 0 at hj; exact g4 j (by omega)⟩ ha5
    rintro ⟨y, k⟩ cf ⟨k0, k1, hinv⟩ hb
    dsimp only at k0 k1 hinv hb
    unfold u2rs.search.Search.leaf_loop3.body at hb
    by_cases hlt : k < s.nt
    · rw [if_pos hlt] at hb
      have hkv : k.val < s.nt.val := hlt
      obtain ⟨n1, hn1, hb⟩ := ok_bind_inv hb
      obtain ⟨n2, hn2, hb⟩ := ok_bind_inv hb
      obtain ⟨x, hx, hb⟩ := ok_bind_inv hb
      obtain ⟨n3, hn3, hb⟩ := ok_bind_inv hb
      obtain ⟨n4, hn4, hb⟩ := ok_bind_inv hb
      obtain ⟨k', hk', hb⟩ := ok_bind_inv hb
      obtain ⟨y', hy', hb⟩ := ok_bind_inv hb
      obtain ⟨k2, hk2, hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have w2 := iadd_inv hk2
      have x1 : n1.val = -s.nt.val := neg_inv hn1
      have x2 := iadd_inv hn2
      have x3 := iadd_inv hn3
      have x4 := iadd_inv hn4
      have wk := hcast_nat hk' (by omega)
      have ex : x = s.pb.val[(60 + n2.val).toNat]! := (pp_inv hx).2.2
      refine ⟨by omega, by omega, fun j hj => ?_⟩
      rw [(arr_update_inv hy').2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
      by_cases hjk : j = k'.val
      · rw [if_pos hjk, ex, show (60 + n2.val).toNat = 60 - st.T + k.val.toNat by omega, rp2 _ (by omega)]
        congr 2; omega
      · rw [if_neg hjk]; exact hinv j (by omega)
    · rw [if_neg hlt] at hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have hkv : ¬ k.val < s.nt.val := hlt
      exact fun j hj => hinv j (by omega)
  have hA : Arr w { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } := {
    n := hcn
    dirs := f2
    pos := by
      intro j hj
      show (a6.val[j]!).val = _
      rw [e6, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), v3]
      by_cases hj48 : j = w.length
      · rw [if_pos hj48, horg, hj48, hPN]
      · rw [if_neg hj48]; exact g5 j (by omega)
    occ_len := h.inv.occ_len
    occ := by
      intro v hv
      obtain ⟨m, hm, rfl⟩ := mem_vset.mp hv
      have hlt := pk_lt (vtx_inB hS (show w.length ≤ maxN% by omega) (show m ≤ w.length by omega))
      refine (h.rel.occR _ (by unfold L42.NS at hlt; omega)).mpr ?_
      exact (h.good.occ _).mpr ⟨m, by omega, by omega, rfl⟩ }
  have hbt := full_ok_true hS hN hA hb
  rw [hbt] at hok
  have htau : (s.c.tau != 0#i32) = true := by rw [hcf.tau]; decide
  have htcut : u2rs.search.Search.tau_leaf_cut { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } =
      ok false := by
    obtain ⟨b, hb, hbf⟩ := wp_spec_to_exists (U2rs.Tau.tau_leaf_cut_spec
      { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } w hS hτ hN
      (by show s.c.tau.val = 1; rw [hcf.tau]; rfl) hcn
      ⟨hA.dirs, fun j hj => hA.pos j (by omega)⟩)
    rw [hb, hbf]
  simp only [ite_true] at hok
  have hfull : U2rs.Face.FullNode { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } w :=
    { hn := by show s.c.n.val = w.length; exact hcn
      pos := fun j hj => hA.pos j (by omega)
      dirs := fun j hj => hA.dirs j (by omega)
      occ_len := hA.occ_len
      occ_vtx := fun j hj => hA.occ _ (mem_vset.mpr ⟨j, by omega, rfl⟩) }
  have hlib : u2rs.search.Search.lib_leaf_ok { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } =
      ok true := by
    by_cases hl : s.c.lib = true
    · obtain ⟨b, hb, hbt⟩ := wp_spec_to_exists (U2rs.Lib.lib_leaf_ok_spec
        (s := { s with st := { s.st with closed := i }, dirs := a2, pos := a6 }) (w := w) (h.word.lib hl)
        ⟨hfull.hn, hfull.dirs, hfull.pos, hfull.occ_len, hfull.occ_vtx⟩)
      rw [hb, hbt]
    · exact lib_leaf_ok_off _ (by simpa using hl)
  by_cases hcy : s.c.cycleaf = true
  swap
  rw [if_neg hcy] at hok
  swap
  rw [if_pos hcy] at hok
  obtain ⟨b1, hb1, hok⟩ := ok_bind_inv hok
  have hb1t : b1 = true := ok_post (P := fun r => r = true) (U2rs.Face.cyc_ok_spec (h.word.cycleaf hcy) hfull) hb1
  rw [hb1t, if_pos rfl] at hok
  all_goals
    rw [hlib] at hok
    -- the two copies of the output code (with and without `-tauleaf`) are the same
    have e4 : @u2rs.search.Search.leaf_loop4 = @u2rs.search.Search.leaf_loop7 := rfl
    have e5 : @u2rs.search.Search.leaf_loop5 = @u2rs.search.Search.leaf_loop8 := rfl
    have e6 : @u2rs.search.Search.leaf_loop6 = @u2rs.search.Search.leaf_loop9 := rfl
    have e13 : @u2rs.search.Search.leaf_loop13 = @u2rs.search.Search.leaf_loop16 := rfl
    have e14 : @u2rs.search.Search.leaf_loop14 = @u2rs.search.Search.leaf_loop17 := rfl
    have e15 : @u2rs.search.Search.leaf_loop15 = @u2rs.search.Search.leaf_loop18 := rfl
    simp only [bind_ok, ite_true, htau, htcut, Bool.false_eq_true, ite_false, ← e4, ← e5, ← e6, ← e13, ← e14, ← e15,
      ite_self] at hok
    obtain ⟨i4, -, hok⟩ := ok_bind_inv hok
    by_cases hr : s.c.reduce = true
    swap
    rw [if_neg hr] at hok
    swap
    rw [if_pos hr] at hok
    obtain ⟨i5, h5, hok⟩ := ok_bind_inv hok
    obtain ⟨sh, hsh, hok⟩ := ok_bind_inv hok
    obtain ⟨v1, hv1, hok⟩ := ok_bind_inv hok
    obtain ⟨sl, hsl, hok⟩ := ok_bind_inv hok
    obtain ⟨n6, hn6, hok⟩ := ok_bind_inv hok
    obtain ⟨⟨rr, red'⟩, hred, hok⟩ := ok_bind_inv hok
    have hne : rr ≠ 1#i32 := by
      obtain ⟨hpoly, hirr⟩ := h.word.reduce hr
      have n6v : n6.val = w.length := by rw [hcast_nat hn6 (by omega)]; omega
      have h6 := hcf.n.1
      have shv : sh.val = 118784 := by
        have a5 : i5.val = 29 := by
          have hs : (32#i32 - 3#i32 : Result Std.I32) ⦃ r => r.val = 29 ⦄ := by step*
          exact ok_post (P := fun r => r.val = 29) hs h5
        have hs : i5 * 4096#i32 ⦃ r => r.val = 118784 ⦄ := by
          step*
        exact ok_post (P := fun r => r.val = 118784) hs hsh
      have slv : sl.val = v1.val := by
        have e := Aeneas.Std.Result.ok_injective hsl
        rw [← e]; simp
      refine U2rs.Red.reducible_representative w hpoly hirr n6 (by omega) (by omega) (by omega) sl
        (fun j hj => ?_) s.red s.c.bfs_limit hred
      have hj48 : j < w.length := by omega
      rw [slv, shift_loop hcn hN hv1 j hj48, shv]
      have e := hA.pos j (by omega)
      change (a6.val[j]!).val = _ at e
      rw [e]
      unfold Pv
      rw [U2rs.Face.pk_int (vtx_inB hS (show w.length ≤ maxN% by omega) (show j ≤ w.length by omega))]
      simp only [U2rs.Red.enc, V3.add_x, V3.add_y, V3.add_z]
      omega
    replace hok : (if rr = 1#i32 then _ else _) = ok s' := hok
    rw [if_neg hne] at hok
    obtain ⟨_, -, hok⟩ := ok_bind_inv hok
    obtain ⟨_, -, hok⟩ := ok_bind_inv hok
    obtain ⟨_, -, hok⟩ := ok_bind_inv hok
    obtain ⟨w1, hw1, hok⟩ := ok_bind_inv hok
    obtain ⟨v, hv, hok⟩ := ok_bind_inv hok
    rw [← Aeneas.Std.Result.ok_injective hok]
    refine ⟨w1, ?_, out_loop rfl hcn hN hS.1.2.1 f2 hw1⟩
    show w1 ∈ v.val
    rw [push_ok_val hv]; simp
    obtain ⟨_, -, hok⟩ := ok_bind_inv hok
    obtain ⟨_, -, hok⟩ := ok_bind_inv hok
    obtain ⟨w1, hw1, hok⟩ := ok_bind_inv hok
    obtain ⟨v, hv, hok⟩ := ok_bind_inv hok
    rw [← Aeneas.Std.Result.ok_injective hok]
    refine ⟨w1, ?_, out_loop rfl hcn hN hS.1.2.1 f2 hw1⟩
    show w1 ∈ v.val
    rw [push_ok_val hv]; simp

theorem leaf_c {s s' : Srch} {c : Std.I32} (h : u2rs.search.Search.leaf s c = ok s') (hc : Opts s.c) : s'.c = s.c :=
  (U2rs.Plane.leaf_keeps_any s c h).1.c

/-- the last letter of `w` is the only step from the head end to the tail end -/
theorem close_letter {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) {m d : Nat} (hm : m < w.length) (hd : d < 6)
    (h : L42.mv (Pv w m) d = Pv w (m + 1)) : d = Lean42.Spec.dir w m := by
  have h6 := hS.1.2.1
  rw [← mv_Pv hS (by omega) (by omega)] at h
  unfold Pv at h
  have hv := vtx_inB hS (show w.length ≤ maxN% by omega) (m := m) (by omega)
  rw [mv_pk hv hd, mv_pk hv (dir_lt h6 _)] at h
  have hvb := vtx_VB hS (show w.length ≤ maxN% by omega) (m := m) (by omega)
  exact unit_inj hd (dir_lt h6 _) (pk_inj (hvb.inB_add d) (hvb.inB_add _) h)

set_option maxHeartbeats 1000000 in
/-- `closing` at the last node of `w` outputs `w` -/
theorem closing_finds {w : List Nat} (hS : Survive w) (hN : w.length ≤ maxN%) (hτ : TauOK w) : ClosingFinds w := by
  intro s occ st s' h hlen hok
  have hcf := h.cfg
  have hH := h.rel.hH
  have hT := h.rel.hT
  have hG := h.good
  have h6' := h.cfg.n.1; have hcn := h.rel.hN
  obtain ⟨hH1, hT1⟩ := h.ends (by omega)
  have hN' : w.length ≤ maxN% := by omega
  have o1 : (1#i32 : Std.I32).val = 1 := rfl
  have o2 : (2#i32 : Std.I32).val = 2 := rfl
  have o0 : (0#i32 : Std.I32).val = 0 := rfl
  have ehd : st.hdE = Pv w st.H := hdE_eq hG
  have etl : st.tlE = Pv w (st.H + 1) := by rw [tlE_eq hG, show w.length - st.T = st.H + 1 by omega]
  unfold u2rs.search.Search.closing at hok
  obtain ⟨hp, hhp, hok⟩ := ok_bind_inv hok
  obtain ⟨n1, hn1, hok⟩ := ok_bind_inv hok
  obtain ⟨tp, htp, hok⟩ := ok_bind_inv hok
  obtain ⟨i1, hi1, hok⟩ := ok_bind_inv hok
  have vhp : hp.val = (Pv w st.H : Int) := by
    rw [(pp_inv hhp).2.2, hH, show (60 + (st.H : Int)).toNat = 60 + st.H by omega, h.rel.hdE_eq, ehd]
  have vtp : tp.val = (Pv w (st.H + 1) : Int) := by
    rw [(pp_inv htp).2.2, neg_inv hn1, hT, show (60 + -(st.T : Int)).toNat = 60 - st.T by omega, h.rel.tlE_eq, etl]
  have bH : InB (vtx w st.H) := vtx_inB hS hN' (by omega)
  have bT : InB (vtx w (st.H + 1)) := vtx_inB hS hN' (by omega)
  have lH : Pv w st.H < 131072 := pk_lt bH
  have lT : Pv w (st.H + 1) < 131072 := pk_lt bT
  have hd1 : i1.val = 1 := by
    have := ok_post (Geometry.mdist_spec hp tp (by omega) (by omega)) hi1
    rw [this, vhp, vtp, Int.toNat_natCast, Int.toNat_natCast]
    unfold Pv
    rw [mdist_pk bH bT, L42.SP.vtx_succ (show st.H < w.length by omega)]
    have := n1_unit (Lean42.Spec.dir w st.H)
    generalize vtx w st.H = v
    generalize unit (Lean42.Spec.dir w st.H) = u at this ⊢
    have ex : (v + u).x = v.x + u.x := rfl
    have ey : (v + u).y = v.y + u.y := rfl
    have ez : (v + u).z = v.z + u.z := rfl
    rw [ex, ey, ez]; omega
  have hi1e : i1 = 1#i32 := IScalar.eq_of_val_eq (by rw [hd1, o1])
  rw [hi1e, if_neg (by decide)] at hok
  obtain ⟨c, hc, hok⟩ := ok_bind_inv hok
  have l6 := dir_lt hS.1.2.1 st.H
  have hge : 4096 ≤ Pv w st.H := by rw [← ehd]; exact (hdE_ge h).1
  have hcv : c.val = (Lean42.Spec.dir w st.H : Int) := by
    unfold u2rs.search.Search.closing_loop at hc
    refine loop_ok_inv _
      (fun x => 0 ≤ x.2.val ∧ ((Lean42.Spec.dir w st.H : Int) < x.2.val → x.1.val = (Lean42.Spec.dir w st.H : Int)))
      (fun r => r.val = (Lean42.Spec.dir w st.H : Int)) ?_ _ c
      ⟨(show (0 : Int) ≤ (0#i32 : Std.I32).val by decide), fun hh => by
        change (Lean42.Spec.dir w st.H : Int) < 0 at hh; omega⟩ hc
    rintro ⟨c1, d⟩ cf ⟨d0, hinv⟩ hb
    dsimp only at d0 hinv hb
    unfold u2rs.search.Search.closing_loop.body at hb
    have o6 : (6#i32 : Std.I32).val = 6 := rfl
    by_cases hlt : d < 6#i32
    · rw [if_pos hlt] at hb
      have hdv : d.val < 6 := hlt
      obtain ⟨j0, hj0, hb⟩ := ok_bind_inv hb
      obtain ⟨j1, hj1, hb⟩ := ok_bind_inv hb
      obtain ⟨j2, hj2, hb⟩ := ok_bind_inv hb
      obtain ⟨c2, hc2, hb⟩ := ok_bind_inv hb
      obtain ⟨d1, hd1', hb⟩ := ok_bind_inv hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have vd := iadd_inv hd1'
      have vj := nx_eq ⟨d0, hdv⟩ vhp hge hj0 hj1 hj2
      refine ⟨by omega, fun hh => ?_⟩
      by_cases heq : j2 = tp
      · rw [if_pos heq] at hc2
        rw [← Aeneas.Std.Result.ok_injective hc2]
        rw [heq, vtp] at vj
        have := close_letter hS hN (m := st.H) (d := d.val.toNat) (by omega) (by omega) (by exact_mod_cast vj.symm)
        omega
      · rw [if_neg heq] at hc2
        rw [← Aeneas.Std.Result.ok_injective hc2]
        apply hinv
        by_contra hc'
        apply heq
        have : d.val.toNat = Lean42.Spec.dir w st.H := by omega
        apply IScalar.eq_of_val_eq
        rw [vj, this, mv_Pv hS hN' (by omega), vtp]
    · rw [if_neg hlt] at hb
      rw [← Aeneas.Std.Result.ok_injective hb]
      dsimp only
      have hdv : ¬ d.val < 6 := hlt
      exact hinv (by omega)
  -- the letter is not the reverse of one of the two letters before it
  have hbl : st.backL.length = (w.length - 1) := by have : st.backL.length = st.H + st.T := lside_len h.rel 0; omega
  have hback : ∀ m < (w.length - 1), st.backL[m]! = Lean42.Spec.dir w ((st.H + w.length - 1 - m) % w.length) := by
    intro m hm
    rw [backL_eq hG, List.getElem!_eq_getElem?_getD, gm, if_pos (by omega)]; rfl
  have b0 : Lean42.Spec.dir w st.H ≠ L42.rv (st.backL[0]!) := by
    rw [hback 0 (by omega)]
    have := noU1 hS hN' (j := (st.H + w.length - 1 - 0) % w.length) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod, show st.H + w.length - 1 - 0 + 1 = st.H + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have b1 : Lean42.Spec.dir w st.H ≠ L42.rv (st.backL[1]!) := by
    rw [hback 1 (by omega)]
    have := noU2 hS hN' (i := (st.H + w.length - 1 - 1) % w.length) (Nat.mod_lt _ (by omega))
    rw [Nat.mod_add_mod, show st.H + w.length - 1 - 1 + 2 = st.H + w.length by omega, Nat.add_mod_right,
      Nat.mod_eq_of_lt (by omega)] at this
    exact this
  have rej : ∀ (k x y : Std.I32) (m : Nat), m < (w.length - 1) → (60 + k.val).toNat = 60 + st.H - 1 - m →
      u2rs.search.Search.lt s k = ok x → lift (x ^^^ 1#i32) = ok y → Lean42.Spec.dir w st.H ≠ L42.rv (st.backL[m]!) →
      ¬ c = y := by
    intro k x y m hm hk hx hy hne he
    have ex := (lt_inv hx).2.2
    rw [hk] at ex
    have vx : x.val = (st.backL[m]! : Int) := by rw [ex]; exact h.rel.backL_get m (by omega)
    have := backL_small h.rel m (by omega)
    have hxo := xor1_rv x (by omega) (by omega)
    rw [Aeneas.Std.Result.ok_injective hy, ← he, hcv, vx, Int.toNat_natCast] at hxo
    exact hne (by exact_mod_cast hxo)
  obtain ⟨i2, hi2, hok⟩ := ok_bind_inv hok
  have vi2 := iadd_inv hi2
  rw [if_pos (show i2 ≥ 1#i32 from (show (1#i32 : Std.I32).val ≤ i2.val by omega))] at hok
  obtain ⟨i3, hi3, hok⟩ := ok_bind_inv hok
  obtain ⟨i4, hi4, hok⟩ := ok_bind_inv hok
  obtain ⟨i5, hi5, hok⟩ := ok_bind_inv hok
  have vi3 := isub_inv hi3
  rw [if_neg (rej i3 i4 i5 0 (by omega) (by omega) hi4 hi5 b0),
    if_pos (show i2 ≥ 2#i32 from (show (2#i32 : Std.I32).val ≤ i2.val by omega))] at hok
  obtain ⟨i6, hi6, hok⟩ := ok_bind_inv hok
  obtain ⟨i7, hi7, hok⟩ := ok_bind_inv hok
  obtain ⟨i8, hi8, hok⟩ := ok_bind_inv hok
  have vi6 := isub_inv hi6
  rw [if_neg (rej i6 i7 i8 1 (by omega) (by omega) hi7 hi8 b1),
    if_neg (show ¬ s.nt = 0#i32 from fun hc0 => by rw [hc0] at hT; omega)] at hok
  obtain ⟨i9, -, hok⟩ := ok_bind_inv hok
  by_cases hpr : s.c.prime = true
  swap
  · rw [if_neg hpr] at hok
    obtain ⟨s1, hs1, hok⟩ := ok_bind_inv hok
    have hf := leaf_finds hS hN hτ (nodeCore_st h.toNodeCore _) hlen hcv hs1
    have hc1 := leaf_c hs1 (nodeInv_st h _).cfg
    rw [if_neg (by rw [hc1]; exact hpr)] at hok
    rw [← Aeneas.Std.Result.ok_injective hok]
    exact hf
  rw [if_pos hpr] at hok
  obtain ⟨i10, hi10, hok⟩ := ok_bind_inv hok
  obtain ⟨i11, hi11, hok⟩ := ok_bind_inv hok
  obtain ⟨⟨saved, s1⟩, hps, hok⟩ := ok_bind_inv hok
  have hcv6 : 0 ≤ c.val ∧ c.val < 6 := by omega
  have hau : i11.val = c.val.toNat / 2 := by
    have e : IScalar.hcast .Usize i10 = i11 := Aeneas.Std.Result.ok_injective hi11
    rw [← e, au_eq hcv6 hi10]; rfl
  have hI' := nodeInv_st h { s.st with nodes := i9 }
  have hB := (hI'.plane.2 hpr).book
  have hHT := h.rel.hHT
  have cell := U2rs.Plane.vtx_cell hS hN' (m := st.H) (by omega)
  have hhpn : hp.val.toNat = Pv w st.H := by omega
  have S := U2rs.Plane.closing_step { s with st := { s.st with nodes := i9 } } (st.H + st.T) hB (by omega) w
    (hI'.plane.2 hpr).rep st.H st.T hlen rfl
    (fun a ha => U2rs.Plane.chain_of_rel hI'.rel hG hS hN' ha) i11 c hp (by rw [hcv]) hau (by omega)
    (fun b hb => by rw [hhpn]; exact (cell.2.2 b hb).1)
  rw [hps, WP.spec_ok] at S
  obtain ⟨hsum, -⟩ := S
  dsimp only at hsum hok
  obtain ⟨i12, h12, hok⟩ := ok_bind_inv hok
  obtain ⟨i13, h13, hok⟩ := ok_bind_inv hok
  obtain ⟨i14, h14, hok⟩ := ok_bind_inv hok
  obtain ⟨i15, h15, hok⟩ := ok_bind_inv hok
  obtain ⟨i16, h16, hok⟩ := ok_bind_inv hok
  have e16 : i16.val = 0 := by
    have v0 : (0#usize : Std.Usize).val = 0 := rfl
    have v1 : (1#usize : Std.Usize).val = 1 := rfl
    have v2 : (2#usize : Std.Usize).val = 2 := rfl
    rw [iadd_inv h16, iadd_inv h14, (arr_index_inv h12).2, (arr_index_inv h13).2, (arr_index_inv h15).2, v0, v1, v2]
    exact hsum
  rw [if_neg (show ¬ i16 > 0#i32 from fun hgt => by
    have : (0#i32 : Std.I32).val < i16.val := hgt
    have o : (0#i32 : Std.I32).val = 0 := rfl
    omega)] at hok
  have po : U2rs.Plane.PlaneOnly { s with st := { s.st with nodes := i9 } } s1 := by
    obtain ⟨-, -, -, -, -, v, lo, hi, de, -, e⟩ := U2rs.Plane.plane_step_inv (smn := saved.1) (smx := saved.2.1)
      (sdef := saved.2.2.1) (pl := saved.2.2.2) hps
    rw [e]; rfl
  obtain ⟨s2, hs2, hok⟩ := ok_bind_inv hok
  have hf := leaf_finds hS hN hτ (nodeCore_planeOnly hI'.toNodeCore po) hlen hcv hs2
  have hc2 := leaf_c hs2 (nodeCore_planeOnly hI'.toNodeCore po).cfg
  have hc1 : s1.c = s.c := by
    have e := po
    unfold U2rs.Plane.PlaneOnly at e
    rw [e]
  rw [if_pos (by rw [hc2, hc1]; exact hpr)] at hok
  obtain ⟨i17, -, hok⟩ := ok_bind_inv hok
  have pf := U2rs.Plane.plane_undo_frame hok
  unfold U2rs.Plane.PlaneOnly at pf
  unfold wordInOut at hf ⊢
  rw [pf]; exact hf

end U2rs.Refine
