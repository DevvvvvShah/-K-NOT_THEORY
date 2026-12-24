import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.Red.Geom
import U2rs.Proofs.Red.Reducer.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Red.Reducer` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
open Lean42.Spec
open U2rs.WalkDfs (bind_eq_ok ok_of_spec loop_ok_inv)
namespace U2rs
namespace Red

theorem interior_sound (p : Std.I32) (hp : 0 ≤ p.val) (h : u2rs.reducer.interior p = ok true) :
    Inner (dec p.val) := by
  have hrx : u2rs.reducer.rx p ⦃ r => r.val = p.val % 64 ⦄ := by
    unfold u2rs.reducer.rx u2rs.reducer.R
    step as ⟨j, hj⟩
    rw [hj, Int.tmod_eq_emod_of_nonneg hp]
    try rfl
  have hry : u2rs.reducer.ry p ⦃ r => r.val = p.val / 64 % 64 ⦄ := by
    unfold u2rs.reducer.ry u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp, Int.tmod_eq_emod_of_nonneg (by omega)]
  have hrz : u2rs.reducer.rz p ⦃ r => r.val = p.val / 4096 ⦄ := by
    unfold u2rs.reducer.rz u2rs.reducer.R
    step as ⟨i, hi⟩
    step as ⟨j, hj⟩
    rw [hj, hi, Int.tdiv_eq_ediv_of_nonneg hp]; rfl
  unfold u2rs.reducer.interior at h
  obtain ⟨x, hx, h⟩ := bind_eq_ok h
  obtain ⟨y, hy, h⟩ := bind_eq_ok h
  obtain ⟨z, hz, h⟩ := bind_eq_ok h
  have ex := ok_of_spec hrx hx
  have ey := ok_of_spec hry hy
  have ez := ok_of_spec hrz hz
  by_cases h1 : x > 1#i32
  swap
  · rw [if_neg h1] at h; simp at h
  by_cases h2 : y > 1#i32
  swap
  · rw [if_pos h1, if_neg h2] at h; simp at h
  by_cases h3 : z > 1#i32
  swap
  · rw [if_pos h1, if_pos h2, if_neg h3] at h; simp at h
  rw [if_pos h1, if_pos h2, if_pos h3] at h
  obtain ⟨m, hm, h⟩ := bind_eq_ok h
  have em : m.val = 62 := by
    have hs : u2rs.reducer.R - 2#i32 ⦃ r => r.val = 62 ⦄ := by unfold u2rs.reducer.R; step*
    have := ok_of_spec hs hm
    exact this
  by_cases h4 : x < m
  swap
  · rw [if_neg h4] at h; simp at h
  by_cases h5 : y < m
  swap
  · rw [if_pos h4, if_neg h5] at h; simp at h
  rw [if_pos h4, if_pos h5] at h
  have h6 : z < m := by simpa using h
  have : 1 < x.val := by scalar_tac
  have : 1 < y.val := by scalar_tac
  have : 1 < z.val := by scalar_tac
  have : x.val < m.val := by scalar_tac
  have : y.val < m.val := by scalar_tac
  have : z.val < m.val := by scalar_tac
  unfold Inner dec; try dsimp only; omega

/-- one move: the answer is never 1; if it is 0 then `cur` and the marks are unchanged and the queue is good -/
theorem step_sound (w : List Nat) (n : Std.Usize) (hw : w.length = n.val) (hirr : Irred w)
    (hn : 6 ≤ n.val) (hn' : n.val ≤ 56) (self : u2rs.reducer.Reducer) (cur : Std.Array Std.I32 56#usize)
    (i : Std.Usize) (hi : i.val < n.val) (limit : Std.I32)
    (hP : PB w n.val (fun j => (cur.val[j]!).val)) (hM : Marked self.g.val cur n.val)
    (hQ : QOK w n.val self.q.val)
    {r : Std.I32} {self' : u2rs.reducer.Reducer} {cur' : Std.Array Std.I32 56#usize}
    (h : u2rs.reducer.Reducer.step self cur n i limit = ok (r, self', cur')) :
    r ≠ 1#i32 ∧ (r = 0#i32 → (∀ j < n.val, cur'.val[j]! = cur.val[j]!) ∧ self'.g = self.g ∧
      QOK w n.val self'.q.val) := by
  have same : ∀ {r' : Std.I32} {s' : u2rs.reducer.Reducer} {c' : Std.Array Std.I32 56#usize},
      (ok (0#i32, self, cur) : Result _) = ok (r', s', c') →
      r' ≠ 1#i32 ∧ (r' = 0#i32 → (∀ j < n.val, c'.val[j]! = cur.val[j]!) ∧ s'.g = self.g ∧
        QOK w n.val s'.q.val) := by
    intro r' s' c' he
    have h := ok_inj he
    simp only [Prod.mk.injEq] at h
    obtain ⟨rfl, rfl, rfl⟩ := h
    exact ⟨by decide, fun _ => ⟨fun _ _ => rfl, rfl, hQ⟩⟩
  unfold u2rs.reducer.Reducer.step at h
  obtain ⟨ni, hni, h⟩ := bind_eq_ok h
  obtain ⟨i1, h1, h⟩ := bind_eq_ok h
  obtain ⟨i2, h2, h⟩ := bind_eq_ok h
  obtain ⟨i3, h3, h⟩ := bind_eq_ok h
  obtain ⟨p, hp, h⟩ := bind_eq_ok h
  obtain ⟨c, hc, h⟩ := bind_eq_ok h
  obtain ⟨i4, h4, h⟩ := bind_eq_ok h
  obtain ⟨i5, h5, h⟩ := bind_eq_ok h
  obtain ⟨nx, hnx, h⟩ := bind_eq_ok h
  obtain ⟨i6, h6, h⟩ := bind_eq_ok h
  obtain ⟨i7, h7, h⟩ := bind_eq_ok h
  have eni : ni.val = (n.val : Int) := by
    have : ni = UScalar.hcast IScalarTy.I32 n := by simpa [lift] using hni.symm
    rw [this]; exact U2rs.WalkDfs.usize_hcast_i32_val n (by omega)
  have e1 : i1.val = i.val + n.val := by
    exact uadd h1
  have e2 : i2.val = i.val + n.val - 1 := by
    have h' := (usub h2).1
    have h1' : (1#usize).val = 1 := by rfl
    omega
  have e3 : i3.val = (i.val + n.val - 1) % n.val := by
    have hs : i2 % n ⦃ r => r.val = i2.val % n.val ⦄ := by
      step as ⟨r, hr⟩
      exact hr
    rw [ok_of_spec hs h3, e2]
  have e4 : i4.val = i.val + 1 := by
    exact uadd h4
  have e5 : i5.val = (i.val + 1) % n.val := by
    have hs : i4 % n ⦃ r => r.val = i4.val % n.val ⦄ := by
      step as ⟨r, hr⟩
      exact hr
    rw [ok_of_spec hs h5, e4]
  have gp : cur.val[(i.val + n.val - 1) % n.val]! = p := by rw [← e3]; exact (index_ok _ _ _ hp).2
  have gc : cur.val[i.val]! = c := (index_ok _ _ _ hc).2
  have gnx : cur.val[(i.val + 1) % n.val]! = nx := by rw [← e5]; exact (index_ok _ _ _ hnx).2
  have hmp : (i.val + n.val - 1) % n.val < n.val := Nat.mod_lt _ (by omega)
  have hmn : (i.val + 1) % n.val < n.val := Nat.mod_lt _ (by omega)
  have Ic : Inner (dec c.val) := by have := hP.2 i.val hi; simpa only [gc] using this
  have Ip : Inner (dec p.val) := by have := hP.2 _ hmp; simpa only [gp] using this
  have Inx : Inner (dec nx.val) := by have := hP.2 _ hmn; simpa only [gnx] using this
  have bc := inner_nonneg Ic
  have bp := inner_nonneg Ip
  have bn := inner_nonneg Inx
  have e6 : i6.val = nx.val - c.val := by
    exact isub h6
  have e7 : i7.val = c.val - p.val := by
    exact isub h7
  by_cases hstr : i6 = i7
  · rw [if_pos hstr] at h; exact same h
  rw [if_neg hstr] at h
  obtain ⟨i8, h8, h⟩ := bind_eq_ok h
  obtain ⟨wc, h9, h⟩ := bind_eq_ok h
  obtain ⟨i9, h10, h⟩ := bind_eq_ok h
  obtain ⟨gw, h11, h⟩ := bind_eq_ok h
  have e8 : i8.val = p.val + nx.val := by
    exact iadd h8
  have ew : wc.val = p.val + nx.val - c.val := by
    rw [isub h9, e8]
  by_cases hocc : (gw != 0#u8) = true
  · rw [if_pos hocc] at h; exact same h
  rw [if_neg hocc] at h
  have hgw : gw = 0#u8 := UScalar.eq_of_val_eq (by simpa using hocc)
  obtain ⟨bint, h12, h⟩ := bind_eq_ok h
  cases bint with
  | false => exact same (by simpa using h)
  | true =>
  simp only [if_true] at h
  obtain ⟨cur1, h13, h⟩ := bind_eq_ok h
  obtain ⟨red, h14, h⟩ := bind_eq_ok h
  -- the flipped corner
  have hadj1 : Adj (dec p.val) (dec c.val) := by
    have := poly_adj hP.1 _ hmp
    have e : ((i.val + n.val - 1) % n.val + 1) % n.val = i.val := by
      rw [Nat.mod_add_mod, show i.val + n.val - 1 + 1 = i.val + n.val by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt hi]
    simpa only [e, gp, gc] using this
  have hadj2 : Adj (dec c.val) (dec nx.val) := by
    have := poly_adj hP.1 i.val hi
    simpa only [gc, gnx] using this
  obtain ⟨hdw, hw0, hw1⟩ := dec_flip Ic hadj1 hadj2 ew
  have hIw : Inner (dec wc.val) := interior_sound wc hw0 h12
  obtain ⟨_, ecur1⟩ := update_val _ _ _ _ h13
  have gcur1 : ∀ j, cur1.val[j]! = if j = i.val then wc else cur.val[j]! := by
    intro j; rw [ecur1, get_set_list _ _ _ _ (by simp; omega)]
  have hfree : ∀ j < n.val, dec (cur.val[j]!).val ≠ dec wc.val := by
    intro j hj he
    have hv : (cur.val[j]!).val = wc.val := by
      have := congrArg enc he; rwa [enc_dec, enc_dec] at this
    apply hM j hj
    have hg : self.g.val[i9.val]! = gw := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) self.g i9 = ok gw := h11
      rw [alloc.vec.Vec.index_slice_index] at hs
      unfold alloc.vec.Vec.index_usize at hs
      split at hs
      · simp at hs
      · next x hx =>
        cases ok_inj hs
        rw [List.getElem!_eq_getElem?_getD]
        have : self.g.val[i9.val]? = some gw := by simpa using hx
        rw [this]; rfl
    have ei9 : i9.val = wc.val.toNat := by
      have : i9 = IScalar.hcast UScalarTy.Usize wc := by simpa [lift] using h10.symm
      rw [this]; exact U2rs.WalkDfs.i32_hcast_usize_val wc hw0
    rw [hv, ← ei9, hg, hgw]
  have hcorner : dec (cur.val[(i.val + 1) % n.val]!).val - dec (cur.val[i.val]!).val ≠
      dec (cur.val[i.val]!).val - dec (cur.val[(i.val + n.val - 1) % n.val]!).val := by
    rw [gp, gc, gnx]
    intro he
    apply hstr
    have a := enc_dec p.val; have b := enc_dec nx.val; have d := enc_dec c.val
    have hx := congrArg V3.x he; have hy := congrArg V3.y he; have hz := congrArg V3.z he
    simp only [V3.sub_x, V3.sub_y, V3.sub_z] at hx hy hz
    unfold enc at a b d
    apply IScalar.eq_of_val_eq
    omega
  have hflip := poly_flip hP.1 (by omega) i.val hi hcorner (dec wc.val) (by simp only [gp, gc, gnx]; exact hdw) hfree
  have hP1 : PB w n.val (fun j => (cur1.val[j]!).val) := by
    refine ⟨hflip.congr (fun j _ => ?_), fun j hj => ?_⟩
    · try dsimp only; rw [gcur1]; split <;> rfl
    · try dsimp only; rw [gcur1]; split
      · exact hIw
      · exact hP.2 j hj
  cases red with
  | true =>
    exfalso
    obtain ⟨s, hs, a, b, ha, hb, hab⟩ := shortcut_sound cur1 i ni n.val eni (by omega) hn' hi h14
    have Ia := hP1.2 _ (Nat.mod_lt s (show 0 < n.val by omega))
    have Ib := hP1.2 _ (Nat.mod_lt (s + 3) (show 0 < n.val by omega))
    try dsimp only at Ia Ib
    rw [ha] at Ia; rw [hb] at Ib
    have ba := inner_nonneg Ia
    have bb := inner_nonneg Ib
    have hA := adjacent_sound a b ba.1 ba.2 bb.1 bb.2 hab
    refine no_shortcut hP1.1 hw hirr hn s ?_
    simpa only [ha, hb] using hA
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨sl, _, h⟩ := bind_eq_ok h
    obtain ⟨hh, _, h⟩ := bind_eq_ok h
    obtain ⟨⟨b1, self1⟩, hins, h⟩ := bind_eq_ok h
    obtain ⟨hq1, hg1⟩ := insert_fields _ _ _ _ hins
    have restore : ∀ cur2, Array.update cur1 i c = ok cur2 → ∀ j < n.val, cur2.val[j]! = cur.val[j]! := by
      intro cur2 hu j _
      obtain ⟨_, e⟩ := update_val _ _ _ _ hu
      rw [e, get_set_list _ _ _ _ (by simp; omega)]
      split
      · next h => rw [h, gc]
      · next h => rw [gcur1, if_neg h]
    try dsimp only at h
    cases b1 with
    | false =>
      try simp only [Bool.false_eq_true, if_false] at h
      obtain ⟨cur2, hu, h⟩ := bind_eq_ok h
      have h := ok_inj h
      simp only [Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      exact ⟨by decide, fun _ => ⟨restore _ hu, hg1, by rw [hq1]; exact hQ⟩⟩
    | true =>
      try simp only [if_true] at h
      obtain ⟨i11, _, h⟩ := bind_eq_ok h
      by_cases hlim : i11 > limit
      · rw [if_pos hlim] at h
        obtain ⟨cur2, _, h⟩ := bind_eq_ok h
        obtain ⟨self2, _, h⟩ := bind_eq_ok h
        have h := ok_inj h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        refine ⟨by decide, fun h0 => ?_⟩
        exact absurd h0 (by decide)
      · rw [if_neg hlim] at h
        obtain ⟨q', hq', h⟩ := bind_eq_ok h
        obtain ⟨cur2, hu, h⟩ := bind_eq_ok h
        have h := ok_inj h
        simp only [Prod.mk.injEq] at h
        obtain ⟨rfl, rfl, rfl⟩ := h
        obtain ⟨b, eq, hbl, hbv⟩ := step_loop_ok _ _ _ _ hq'
        refine ⟨by decide, fun _ => ⟨restore _ hu, hg1, ?_⟩⟩
        show QOK w n.val q'.val
        rw [eq, hq1]
        exact hQ.append hbl (hP1.congr (fun j hj => by rw [hbv j hj]))

/-! ## The breadth-first search -/

theorem copy_block (q : alloc.vec.Vec Std.I32) (n head : Std.Usize) (cur cur' : Std.Array Std.I32 56#usize)
    (h : u2rs.reducer.Reducer.reducible_loop1_loop0 q n head cur 0#usize = ok cur') :
    ∀ i < n.val, cur'.val[i]! = q.val[head.val * n.val + i]! := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop0 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop0.body q n head p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ ∀ i < p.2.val, p.1.val[i]! = q.val[head.val * n.val + i]!)
    (fun r => ∀ i < n.val, r.val[i]! = q.val[head.val * n.val + i]!)
    ?_ (cur, 0#usize) cur' ⟨by simp, by simp⟩ h
  rintro ⟨a, k⟩ cf ⟨hk, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop1_loop0.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x1, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨x2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨x, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨a1, h4, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (a1, k1) := by simpa using hb.symm
    subst this
    have e1 : x1.val = head.val * n.val := by
      exact umul h1
    have e2 : x2.val = x1.val + k.val := by
      exact uadd h2
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : q.val[x2.val]! = x := by
      rw [alloc.vec.Vec.index_slice_index] at h3
      unfold alloc.vec.Vec.index_usize at h3
      split at h3
      · simp at h3
      · next y hy =>
        cases ok_inj h3
        rw [List.getElem!_eq_getElem?_getD]
        have : q.val[x2.val]? = some x := by simpa using hy
        rw [this]; rfl
    obtain ⟨hk56, ea⟩ := update_val _ _ _ _ h4
    refine ⟨by (try dsimp only); omega, fun i hi => ?_⟩
    try dsimp only at hi ⊢
    rw [ea, get_set_list _ _ _ _ (by simp; scalar_tac)]
    split
    · next h => rw [h, ← gx, e2, e1]
    · exact hI i (by (try dsimp only); omega)
  · rw [if_neg hkn] at hb
    have : cf = done a := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hI ⊢
    exact fun i hi => hI i (by omega)

theorem mark_block (g g' : alloc.vec.Vec Std.U8) (n : Std.Usize) (cur : Std.Array Std.I32 56#usize)
    (hcur : ∀ j < n.val, 0 ≤ (cur.val[j]!).val)
    (h : u2rs.reducer.Reducer.reducible_loop1_loop1 g n cur 0#usize = ok g') :
    Marked g'.val cur n.val := by
  unfold u2rs.reducer.Reducer.reducible_loop1_loop1 at h
  refine loop_ok_inv (fun p => u2rs.reducer.Reducer.reducible_loop1_loop1.body n cur p.1 p.2)
    (fun p => p.2.val ≤ n.val ∧ Marked p.1.val cur p.2.val)
    (fun r => Marked r.val cur n.val)
    ?_ (g, 0#usize) g' ⟨by simp, fun _ h => by simp at h⟩ h
  rintro ⟨v, k⟩ cf ⟨hk, hI⟩ hb
  try dsimp only at *
  unfold u2rs.reducer.Reducer.reducible_loop1_loop1.body at hb
  by_cases hkn : k < n
  · rw [if_pos hkn] at hb
    have hkn' : k.val < n.val := hkn
    obtain ⟨x, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨x2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨⟨old, back⟩, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨k1, h5, hb⟩ := bind_eq_ok hb
    have : cf = cont (back 1#u8, k1) := by simpa using hb.symm
    subst this
    have e5 : k1.val = k.val + 1 := by
      exact uadd h5
    have gx : cur.val[k.val]! = x := (index_ok _ _ _ h1).2
    have e2 : x2.val = x.val.toNat := by
      have : x2 = IScalar.hcast UScalarTy.Usize x := by simpa [lift] using h2.symm
      rw [this]
      exact U2rs.WalkDfs.i32_hcast_usize_val x (by rw [← gx]; exact hcur _ hkn')
    rw [alloc.vec.Vec.index_mut_slice_index] at h3
    unfold alloc.vec.Vec.index_mut_usize at h3
    obtain ⟨y, hy, h3⟩ := bind_eq_ok h3
    have hback := (Prod.mk.inj (ok_inj h3)).2
    have hlt : x2.val < v.val.length := by
      unfold alloc.vec.Vec.index_usize at hy
      split at hy
      · simp at hy
      · next z hz =>
        have hz' : v.val[x2.val]? = some z := by simpa using hz
        exact (List.getElem?_eq_some_iff.mp hz').1
    have ev : (back 1#u8).val = v.val.set x2.val 1#u8 := by
      rw [← hback]; simp [alloc.vec.Vec.set]
    refine ⟨by (try dsimp only); omega, fun j hj => ?_⟩
    try dsimp only at hj ⊢
    rw [ev, get_set_list _ _ _ _ hlt]
    split
    · decide
    · next h =>
      by_cases hjk : j = k.val
      · exact absurd (by rw [hjk, gx, e2]) h
      · exact hI j (by (try dsimp only); omega)
  · rw [if_neg hkn] at hb
    have : cf = done v := by simpa using hb.symm
    subst this
    have hkn' : ¬ k.val < n.val := hkn
    try dsimp only at hk hI ⊢
    exact fun j hj => hI j (by omega)

end Red
end U2rs
