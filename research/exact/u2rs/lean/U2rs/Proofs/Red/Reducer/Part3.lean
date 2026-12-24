import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.Red.Geom
import U2rs.Proofs.Red.Reducer.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Red.Reducer` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec
open U2rs.WalkDfs (bind_eq_ok ok_of_spec loop_ok_inv)
namespace U2rs
namespace Red

theorem expand_block (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (limit : Std.I32) (self : u2rs.reducer.Reducer)
    (cur : Std.Array Std.I32 56#usize)
    (hP : PB w n.val (fun j => (cur.val[j]!).val)) (hM : Marked self.g.val cur n.val)
    (hQ : QOK w n.val self.q.val)
    {self' : u2rs.reducer.Reducer} {cur' : Std.Array Std.I32 56#usize} {res : Std.I32}
    (h : u2rs.reducer.Reducer.reducible_loop1_loop2 self n limit cur 0#i32 0#usize = ok (self', cur', res)) :
    res ≠ 1#i32 ∧ (res = 0#i32 → QOK w n.val self'.q.val) := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop2 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop2.body n limit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.2.1 ≠ 1#i32 ∧ (p.2.2.1 = 0#i32 → (∀ j < n.val, p.2.1.val[j]! = cur.val[j]!) ∧
      p.1.g = self.g ∧ QOK w n.val p.1.q.val))
    (fun r => r.2.2 ≠ 1#i32 ∧ (r.2.2 = 0#i32 → QOK w n.val r.1.q.val))
    ?_ (self, cur, 0#i32, 0#usize) (self', cur', res) ⟨show (0#i32 : Std.I32) ≠ 1#i32 by decide,
      fun _ => ⟨fun _ _ => rfl, rfl, hQ⟩⟩ h
  rintro ⟨s, c, r, i⟩ cf ⟨hr, hI⟩ hb
  try dsimp only at *
  try dsimp only at hr hI
  unfold u2rs.reducer.Reducer.reducible_loop1_loop2.body at hb
  by_cases hin : i < n
  · rw [if_pos hin] at hb
    have hin' : i.val < n.val := hin
    by_cases h0 : r = 0#i32
    · rw [if_pos h0] at hb
      obtain ⟨⟨r1, s1, c1⟩, hstep, hb⟩ := bind_eq_ok hb
      obtain ⟨i1, _, hb⟩ := bind_eq_ok hb
      have : cf = cont (s1, c1, r1, i1) := by simpa using hb.symm
      subst this
      obtain ⟨hc, hg, hq⟩ := hI h0
      have hPc : PB w n.val (fun j => (c.val[j]!).val) := hP.congr (fun j hj => by rw [hc j hj])
      have hMc : Marked s.g.val c n.val := fun j hj => by rw [hg, hc j hj]; exact hM j hj
      have := step_sound w n hw hirr hn hn' s c i hin' limit hPc hMc hq hstep
      refine ⟨this.1, fun h1 => ?_⟩
      obtain ⟨a, b, d⟩ := this.2 h1
      exact ⟨fun j hj => (a j hj).trans (hc j hj), b.trans hg, d⟩
    · rw [if_neg h0] at hb
      have hcf : cf = done (s, c, r) := by simpa using hb.symm
      subst hcf
      exact ⟨hr, fun h0 => (hI h0).2.2⟩
  · rw [if_neg hin] at hb
    have hcf : cf = done (s, c, r) := by simpa using hb.symm
    subst hcf
    exact ⟨hr, fun h0 => (hI h0).2.2⟩

theorem bfs_sound (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (limit : Std.I32) (self : u2rs.reducer.Reducer) (head : Std.Usize)
    (cur : Std.Array Std.I32 56#usize) (hQ : QOK w n.val self.q.val)
    {res : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible_loop1 self n limit head cur 0#i32 = ok (res, self')) :
    res ≠ 1#i32 := by
  unfold u2rs.reducer.Reducer.reducible_loop1 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1.body n limit p.1 p.2.1 p.2.2.1 p.2.2.2)
    (fun p => p.2.2.2 ≠ 1#i32 ∧ (p.2.2.2 = 0#i32 → QOK w n.val p.1.q.val))
    (fun r => r.1 ≠ 1#i32)
    ?_ (self, head, cur, 0#i32) (res, self') ⟨show (0#i32 : Std.I32) ≠ 1#i32 by decide, fun _ => hQ⟩ h
  rintro ⟨s, hd, c, r⟩ cf ⟨hr, hI⟩ hb
  try dsimp only at *
  try dsimp only at hr hI
  unfold u2rs.reducer.Reducer.reducible_loop1.body at hb
  by_cases h0 : r = 0#i32
  swap
  · rw [if_neg h0] at hb
    have hcf : cf = done (r, s) := by simpa using hb.symm
    subst hcf
    exact hr
  rw [if_pos h0] at hb
  obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
  try dsimp only at hb
  by_cases hlt : x < alloc.vec.Vec.len s.q
  swap
  · rw [if_neg hlt] at hb
    have hcf : cf = done (r, s) := by simpa using hb.symm
    subst hcf
    exact hr
  rw [if_pos hlt] at hb
  obtain ⟨c1, hc1, hb⟩ := bind_eq_ok hb
  obtain ⟨hd1, _, hb⟩ := bind_eq_ok hb
  obtain ⟨g1, hg1, hb⟩ := bind_eq_ok hb
  obtain ⟨⟨s1, c2, r1⟩, hex, hb⟩ := bind_eq_ok hb
  have hq := hI h0
  -- the block read is one of the queue
  have hP1 : PB w n.val (fun j => (c1.val[j]!).val) := by
    obtain ⟨m, hl, hblk⟩ := hq
    have ex : x.val = hd.val * n.val := by
      exact umul hx
    have hlt' : x.val < s.q.val.length := by
      have : x.val < (alloc.vec.Vec.len s.q).val := hlt
      simpa [alloc.vec.Vec.len] using this
    have hm : hd.val < m := by
      rw [ex, hl] at hlt'
      exact Nat.lt_of_mul_lt_mul_right hlt'
    exact (hblk _ hm).congr (fun j hj => by rw [copy_block _ _ _ _ _ hc1 j hj])
  have hM1 : Marked g1.val c1 n.val :=
    mark_block _ _ _ _ (fun j hj => (inner_nonneg (hP1.2 j hj)).1) hg1
  rw [h0] at hex
  have := expand_block w n hw hirr hn hn' limit { s with g := g1 } c1 hP1 hM1 hq hex
  replace hb : (if r1 = 0#i32 then (do
        let self2 ← u2rs.reducer.Reducer.clear_g s1 c2 n
        ok (cont (self2, hd1, c2, r1)))
      else ok (cont (s1, hd1, c2, r1))) = ok cf := hb
  by_cases h1 : r1 = 0#i32
  · rw [if_pos h1] at hb
    obtain ⟨s2, hcl, hb⟩ := bind_eq_ok hb
    have : cf = cont (s2, hd1, c2, r1) := by simpa using hb.symm
    subst this
    refine ⟨this.1, fun _ => ?_⟩
    show QOK w n.val s2.q.val
    rw [clear_g_q _ _ _ _ hcl]; exact this.2 h1
  · rw [if_neg h1] at hb
    have : cf = cont (s1, hd1, c2, r1) := by simpa using hb.symm
    subst this
    exact ⟨this.1, fun h => absurd h h1⟩

/-! ## `Reducer::reducible` -/

theorem push_loop (v0 : Slice Std.I32) (n : Std.Usize) (v v' : alloc.vec.Vec Std.I32) (hv : v.val = [])
    (h : u2rs.reducer.Reducer.reducible_loop0 v v0 n 0#usize = ok v') :
    v'.val.length = n.val ∧ ∀ i < n.val, v'.val[i]! = v0.val[i]! := by
  unfold u2rs.reducer.Reducer.reducible_loop0 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop0.body v0 n p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ p.1.val.length = p.2.val ∧ ∀ i < p.2.val, p.1.val[i]! = v0.val[i]!)
    (fun r => r.val.length = n.val ∧ ∀ i < n.val, r.val[i]! = v0.val[i]!)
    ?_ (v, 0#usize) v' ⟨by simp, by simp [hv], by simp⟩ h
  rintro ⟨a, k⟩ cf ⟨hk, hl, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop0.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨a1, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (a1, k1) := by simpa using hb.symm
    subst this
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : v0.val[k.val]! = x := by
      unfold Slice.index_usize at h1
      split at h1
      · simp at h1
      · next y hy =>
        cases ok_inj h1
        rw [List.getElem!_eq_getElem?_getD]
        have : v0.val[k.val]? = some x := by simpa using hy
        rw [this]; rfl
    have ea : a1.val = a.val ++ [x] := by
      unfold alloc.vec.Vec.push at h2
      try dsimp only at h2
      split at h2
      · cases ok_inj h2; simp
      · simp at h2
    try dsimp only at hl hI
    refine ⟨by (try dsimp only); omega, by (try dsimp only); rw [ea]; simp; omega, fun i hi => ?_⟩
    try dsimp only at hi ⊢
    rw [ea]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_append]
    split
    · simpa only [List.getElem!_eq_getElem?_getD] using hI i (by omega)
    · have : i = k.val := by omega
      subst this
      rw [show k.val - a.val.length = 0 by omega]
      simp only [List.getElem!_eq_getElem?_getD] at gx ⊢
      simpa using gx.symm
  · rw [if_neg hkn] at hb
    have : cf = done a := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hl hI ⊢
    exact ⟨by omega, fun i hi => hI i (by omega)⟩

/-- **the leaf reducer never drops an irreducible word**: if the `n` points handed over are the vertices of
`w`, translated by `base` into the inner cells, and no move of `Reach` shortens `w`, then `reducible` does not
answer 1. -/
theorem reducible_ne_one (w : List Nat) (hpoly : IsPolygon w) (hirr : Irred w) (n : Std.Usize)
    (hw : w.length = n.val) (hn : 6 ≤ n.val) (hn' : n.val ≤ 56)
    (v0 : Slice Std.I32) (base : V3) (hbox : ∀ i < n.val, Inner (base + vtx w i))
    (hv0 : ∀ i < n.val, (v0.val[i]!).val = enc (base + vtx w i))
    (self : u2rs.reducer.Reducer) (limit : Std.I32) {r : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible self v0 n limit = ok (r, self')) : r ≠ 1#i32 := by
  have hdec : ∀ i < n.val, dec (v0.val[i]!).val = base + vtx w i := by
    intro i hi
    have := hbox i hi; unfold Inner at this
    rw [hv0 i hi, dec_enc _ (by omega) (by omega) (by omega) (by omega)]
  have hP : PB w n.val (fun i => (v0.val[i]!).val) := by
    refine ⟨⟨fun i hi j hj hij => ?_, w, base, ⟨Reach.refl, hw, hpoly.2.2.1, hpoly.2.1⟩, hdec⟩,
      fun i hi => by (try dsimp only); rw [hdec i hi]; exact hbox i hi⟩
    try dsimp only at hij
    rw [hdec i hi, hdec j hj] at hij
    have he : vtx w i = vtx w j := by
      have hx := congrArg V3.x hij; have hy := congrArg V3.y hij; have hz := congrArg V3.z hij
      simp only [V3.add_x, V3.add_y, V3.add_z] at hx hy hz
      apply V3.ext' <;> omega
    have hnd := hpoly.2.2.2
    have hil : i < (vset w).length := by rw [length_vset]; omega
    have hjl : j < (vset w).length := by rw [length_vset]; omega
    exact (List.Nodup.getElem_inj_iff hnd (hi := hil) (hj := hjl)).mp
      (by rw [vset_getElem w i hil, vset_getElem w j hjl]; exact he)
  unfold u2rs.reducer.Reducer.reducible at h
  obtain ⟨self1, _, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  obtain ⟨v1, hv1, h⟩ := bind_eq_ok h
  obtain ⟨h0, _, h⟩ := bind_eq_ok h
  obtain ⟨⟨b, self2⟩, hins, h⟩ := bind_eq_ok h
  have hve : v.val = [] := by
    have : v = alloc.vec.Vec.new Std.I32 := by
      unfold alloc.vec.Vec.clear at hv
      exact (ok_inj hv).symm
    rw [this]; rfl
  obtain ⟨hl, hg⟩ := push_loop _ _ _ _ hve hv1
  obtain ⟨hq2, _⟩ := insert_fields _ _ _ _ hins
  refine bfs_sound w n hw hirr hn hn' limit self2 _ _ ?_ h
  rw [hq2]
  show QOK w n.val v1.val
  refine ⟨1, by omega, fun k hk => ?_⟩
  have : k = 0 := by omega
  subst this
  refine hP.congr (fun i hi => ?_)
  rw [Nat.zero_mul, Nat.zero_add, hg i hi]

/-! ## The leaf's input -/

/-- a closed word of length `n <= 56` stays within 28 of its start in every coordinate -/
theorem vtx_bound (w : List Nat) (h6 : ∀ d ∈ w, d < 6) (hc : vtx w w.length = 0) (hn : w.length ≤ 56)
    (i : Nat) (hi : i < w.length) :
    (vtx w i).x.natAbs ≤ 28 ∧ (vtx w i).y.natAbs ≤ 28 ∧ (vtx w i).z.natAbs ≤ 28 := by
  have step : ∀ j < w.length, Adj (vtx w j) (vtx w (j + 1)) := by
    intro j hj
    rw [vtx_succ w j hj]; exact unit_adj (dir_lt w h6 j hj)
  have fwd : ∀ j ≤ w.length, (vtx w j).x.natAbs ≤ j ∧ (vtx w j).y.natAbs ≤ j ∧ (vtx w j).z.natAbs ≤ j := by
    intro j
    induction j with
    | zero => intro _; simp
    | succ j ih =>
      intro hj
      have := ih (by omega)
      have := step j (by omega); unfold Adj at this; omega
  have bwd : ∀ k ≤ w.length, (vtx w (w.length - k)).x.natAbs ≤ k ∧ (vtx w (w.length - k)).y.natAbs ≤ k ∧
      (vtx w (w.length - k)).z.natAbs ≤ k := by
    intro k
    induction k with
    | zero => intro _; simp [hc]
    | succ k ih =>
      intro hk
      have := ih (by omega)
      have h := step (w.length - (k + 1)) (by omega)
      rw [show w.length - (k + 1) + 1 = w.length - k by omega] at h
      unfold Adj at h; omega
  have a := fwd i (by omega)
  have b := bwd (w.length - i) (by omega)
  rw [show w.length - (w.length - i) = i by omega] at b
  omega

/-- **for the representative word, `-reduce` never cuts**: `v0` is what `leaf` passes to `reducible`, namely
`pos[i] + 29*4096 = (32,32,32) + v_i`; the hypotheses `IsPolygon w`, `Irred w` are those of
`MathPath.rcFast_survivor`.  Every table state and every `limit` (`-bfs`) is covered. -/
theorem reducible_representative (w : List Nat) (hpoly : IsPolygon w) (hirr : Irred w) (n : Std.Usize)
    (hw : w.length = n.val) (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (v0 : Slice Std.I32)
    (hv0 : ∀ i < n.val, (v0.val[i]!).val = enc (⟨32, 32, 32⟩ + vtx w i))
    (self : u2rs.reducer.Reducer) (limit : Std.I32) {r : Std.I32} {self' : u2rs.reducer.Reducer}
    (h : u2rs.reducer.Reducer.reducible self v0 n limit = ok (r, self')) : r ≠ 1#i32 := by
  refine reducible_ne_one w hpoly hirr n hw hn hn' v0 ⟨32, 32, 32⟩ (fun i hi => ?_) hv0 self limit h
  have := vtx_bound w hpoly.2.1 hpoly.2.2.1 (by omega) i (by omega)
  unfold Inner
  simp only [V3.add_x, V3.add_y, V3.add_z]
  omega

end Red
end U2rs
