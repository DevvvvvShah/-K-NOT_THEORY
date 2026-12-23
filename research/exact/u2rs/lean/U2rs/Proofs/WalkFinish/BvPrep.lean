import U2rs.Proofs.WalkTables.BvTable
import U2rs.Proofs.WalkTables.BvHelpers
import U2rs.Proofs.WalkTables.BvD

/-! # `w_prep_bv` builds good tables

`w_prep_bv_loop0` (the Held-Karp rows: `min_chunk`, `bv_site`, `bv_row`) and `w_prep_bv_ok`, which composes the
helper specs. `BvTable.w_prep_bv_spec` assumes the bundle `WPrepBvHelpers`, which speaks of arbitrary intermediate
states and is false (`not_wprep`), so it is not used. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkTables

/-- lane `l` of chunk `c` of a row -/
def lane (r : Array (Array Std.I16 16#usize) 4#usize) (c l : Nat) : Int := ((r.val[c]!).val[l]!).val

theorem idx_bang {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize) {x : α}
    (h : Array.index_usize a i = ok x) : i.val < n.val ∧ x = a.val[i.val]! := idx_ok a i h

theorem usize_succ {i j : Std.Usize} (h : i + 1#usize = ok j) : j.val = i.val + 1 := by
  have H := UScalar.add_equiv i 1#usize; rw [h] at H; exact H.2.1

/-- `min_chunk` takes the lane-wise minimum of `acc` and `d + v` -/
theorem min_chunk_ok (acc d : Array Std.I16 16#usize) (v : Std.I16) {res : Array Std.I16 16#usize}
    (h : u2rs.gw3.Search.min_chunk acc d v = ok res) :
    ∀ l < 16, (res.val[l]!).val = min (acc.val[l]!).val ((d.val[l]!).val + v.val) := by
  unfold u2rs.gw3.Search.min_chunk u2rs.gw3.Search.min_chunk_loop at h
  refine loop_ok_inv _
    (fun p => p.2.val ≤ 16 ∧ (∀ l < p.2.val, (p.1.val[l]!).val = min (acc.val[l]!).val ((d.val[l]!).val + v.val)) ∧
      ∀ l, p.2.val ≤ l → p.1.val[l]! = acc.val[l]!)
    (fun r => ∀ l < 16, (r.val[l]!).val = min (acc.val[l]!).val ((d.val[l]!).val + v.val))
    ?_ (acc, 0#usize) res ⟨by simp, by simp, fun _ _ => rfl⟩ h
  rintro ⟨out, i⟩ cf ⟨hi, h1, h2⟩ hbody
  dsimp only at hi h1 h2 hbody
  unfold u2rs.gw3.Search.min_chunk_loop.body at hbody
  by_cases hlt : i < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hlt' : i.val < 16 := by scalar_tac
    obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
    obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
    obtain ⟨s, hs, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨o', ho, hbody⟩ := bind_eq_ok hbody
    obtain ⟨j, hj, hbody⟩ := bind_eq_ok hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have ea := (idx_bang _ _ ha).2
    have eb := (idx_bang _ _ hb).2
    have eo := (upd_ok _ _ _ ho)
    have ej := usize_succ hj
    have esum : s.val = b.val + v.val := by
      have H := IScalar.add_equiv b v; rw [hs] at H; exact H.2.1
    show j.val ≤ 16 ∧ (∀ l < j.val, (o'.val[l]!).val = _) ∧ ∀ l, j.val ≤ l → o'.val[l]! = acc.val[l]!
    refine ⟨by omega, fun l hl => ?_, fun l hl => ?_⟩
    · rw [eo.2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
      split
      · rename_i e
        subst e
        rw [ordI16_min_val, ea, esum, eb, h2 i.val (le_refl _)]
      · exact h1 l (by omega)
    · rw [eo.2, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_neg (by omega)]
      exact h2 l (by omega)
  · simp only [hlt, ite_false] at hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have : ¬ i.val < 16 := by scalar_tac
    exact fun l hl => h1 l (by omega)

/-- one site of the Held-Karp step -/
theorem bv_site_ok (self : Srch) (acc : Array (Array Std.I16 16#usize) 4#usize) (s j nv : Std.Usize)
    (hs : s.val < 1024) {res : Array (Array Std.I16 16#usize) 4#usize}
    (h : u2rs.gw3.Search.bv_site self acc s j nv = ok res) :
    ∀ c < 4, ∀ l < 16, lane res c l =
      if (self.gw.w_cov.val[j.val]!).val &&& s.val ≠ 0 ∧ c < nv.val then
        min (lane acc c l) (lane (self.gw.w_d.val[j.val]!) c l +
          lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j.val]!).val]!) (j.val / 16) (j.val % 16))
      else lane acc c l := by
  unfold u2rs.gw3.Search.bv_site at h
  obtain ⟨cv, hcv, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  have ecv := (idx_bang _ _ hcv).2
  have hcj : (UScalar.cast UScalarTy.Usize cv).val = (self.gw.w_cov.val[j.val]!).val := by
    rw [u16_cast_usize_val, ecv]
  have hand : (UScalar.cast UScalarTy.Usize cv &&& s).val = (self.gw.w_cov.val[j.val]!).val &&& s.val := by
    rw [UScalar.val_and, hcj]
  split at h
  swap
  · rename_i hz
    rw [← Aeneas.Std.Result.ok_injective h]
    intro c _ l _
    rw [if_neg]
    rintro ⟨hne, -⟩
    apply hz
    rw [bne_iff_ne]
    intro e
    exact hne (by rw [← hand, e]; rfl)
  rename_i hnz
  have hne : (self.gw.w_cov.val[j.val]!).val &&& s.val ≠ 0 := by
    intro e
    rw [bne_iff_ne] at hnz
    exact hnz (UScalar.eq_of_val_eq (by rw [hand, e]; rfl))
  obtain ⟨row, hrow, h⟩ := bind_eq_ok h
  obtain ⟨jc, hjc, h⟩ := bind_eq_ok h
  obtain ⟨a1, ha1, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have erest : (s &&& ~~~ (UScalar.cast UScalarTy.Usize cv)).val =
      U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j.val]!).val := by
    rw [← hcj]
    exact usize_and_not_eq_rest _ _ hs
  have erow := (vec_idx _ _ hrow).2
  rw [erest] at erow
  have ejc := shr4_val _ _ hjc
  have ea1 := (idx_bang _ _ ha1).2
  have ev := (idx_bang _ _ hv).2
  rw [usize_and_15_val] at ev
  have hvv : v.val = lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j.val]!).val]!)
      (j.val / 16) (j.val % 16) := by
    unfold lane
    rw [ev, ea1, erow, ejc]
  rw [← hvv]
  unfold u2rs.gw3.Search.bv_site_loop at h
  have key := loop_ok_inv
    (fun p => u2rs.gw3.Search.bv_site_loop.body self.gw.w_d j nv v p.1 p.2)
    (fun p => (∀ c < p.2.val, c < nv.val → ∀ l < 16,
        lane p.1 c l = min (lane acc c l) (lane (self.gw.w_d.val[j.val]!) c l + v.val)) ∧
      (∀ c, p.2.val ≤ c → p.1.val[c]! = acc.val[c]!) ∧ p.2.val ≤ nv.val)
    (fun r => ∀ c < 4, ∀ l < 16, lane r c l =
      if c < nv.val then min (lane acc c l) (lane (self.gw.w_d.val[j.val]!) c l + v.val) else lane acc c l)
    (by
      rintro ⟨out, c⟩ cf ⟨h1, h2, h3⟩ hbody
      dsimp only at h1 h2 h3 hbody
      unfold u2rs.gw3.Search.bv_site_loop.body at hbody
      by_cases hlt : c < nv
      · simp only [hlt, ite_true] at hbody
        have hlt' : c.val < nv.val := by scalar_tac
        obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
        obtain ⟨dj, hdj, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
        obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
        obtain ⟨o', ho, hbody⟩ := bind_eq_ok hbody
        obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
        have := Aeneas.Std.Result.ok_injective hbody
        subst this
        obtain ⟨hc4, ea⟩ := idx_bang _ _ ha
        have hc4' : c.val < 4 := by simpa using hc4
        have edj := (vec_idx _ _ hdj).2
        have ea2 := (idx_bang _ _ ha2).2
        have eo := (upd_ok _ _ _ ho).2
        have ec1 := usize_succ hc1
        have hmin := min_chunk_ok _ _ _ ha3
        show (∀ c' < c1.val, c' < nv.val → ∀ l < 16, lane o' c' l = _) ∧
          (∀ c', c1.val ≤ c' → o'.val[c']! = acc.val[c']!) ∧ c1.val ≤ nv.val
        refine ⟨fun c' hc' hn l hl => ?_, fun c' hc' => ?_, by omega⟩
        · unfold lane
          rw [eo, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
          split
          · rename_i e
            subst e
            rw [hmin l hl, ea, h2 c.val (le_refl _), ea2, edj]
          · exact h1 c' (by omega) hn l hl
        · rw [eo, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_neg (by omega)]
          exact h2 c' (by omega)
      · simp only [hlt, ite_false] at hbody
        have := Aeneas.Std.Result.ok_injective hbody
        subst this
        have hge : ¬ c.val < nv.val := by scalar_tac
        intro c' hc' l hl
        show lane out c' l = _
        split
        · rename_i hcn
          exact h1 c' (by omega) hcn l hl
        · unfold lane
          rw [h2 c' (by omega)])
    (acc, 0#usize) res ⟨by simp, fun _ _ => rfl, by simp⟩ h
  intro c hc l hl
  rw [key c hc l hl]
  by_cases hcn : c < nv.val
  · rw [if_pos hcn, if_pos ⟨hne, hcn⟩]
  · rw [if_neg hcn, if_neg (fun h => hcn h.2)]

/-- the row of the set `s`: non-negative, and no more than going on from any site that meets `s` -/
theorem bv_row_ok (self : Srch) (s m nv : Std.Usize) (hs : s.val < 1024)
    (hd : ∀ j < m.val, ∀ c < 4, c < nv.val → ∀ l < 16, 0 ≤ lane (self.gw.w_d.val[j]!) c l)
    (hb : ∀ j < m.val, (self.gw.w_cov.val[j]!).val &&& s.val ≠ 0 →
      0 ≤ lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16))
    {res : Array (Array Std.I16 16#usize) 4#usize}
    (h : u2rs.gw3.Search.bv_row self s m nv = ok res) :
    (∀ c < 4, ∀ l < 16, 0 ≤ lane res c l) ∧
    (∀ j < m.val, (self.gw.w_cov.val[j]!).val &&& s.val ≠ 0 → ∀ c < 4, c < nv.val → ∀ l < 16,
      lane res c l ≤ lane (self.gw.w_d.val[j]!) c l +
        lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16)) := by
  unfold u2rs.gw3.Search.bv_row u2rs.gw3.Search.bv_row_loop at h
  refine loop_ok_inv _
    (fun p => p.2.val ≤ m.val ∧ (∀ c < 4, ∀ l < 16, 0 ≤ lane p.1 c l) ∧
      ∀ j < p.2.val, (self.gw.w_cov.val[j]!).val &&& s.val ≠ 0 → ∀ c < 4, c < nv.val → ∀ l < 16,
        lane p.1 c l ≤ lane (self.gw.w_d.val[j]!) c l +
          lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16))
    (fun r => (∀ c < 4, ∀ l < 16, 0 ≤ lane r c l) ∧
      ∀ j < m.val, (self.gw.w_cov.val[j]!).val &&& s.val ≠ 0 → ∀ c < 4, c < nv.val → ∀ l < 16,
        lane r c l ≤ lane (self.gw.w_d.val[j]!) c l +
          lane (self.gw.w_bv.val[U2rs.WalkHK.rest s.val (self.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16))
    ?_ _ res ⟨by simp, ?_, by simp⟩ h
  swap
  · intro c hc l hl
    have e : lane (Array.repeat 4#usize (Array.repeat 16#usize u2rs.gw3.WINF)) c l = u2rs.gw3.WINF.val := by
      unfold lane
      rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) c (by simpa using hc), List.getElem_replicate,
        Std.Array.repeat_val, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate]
    rw [e]; unfold u2rs.gw3.WINF; decide
  rintro ⟨acc, j⟩ cf ⟨hj, hnn, hrec⟩ hbody
  dsimp only at hj hnn hrec hbody
  unfold u2rs.gw3.Search.bv_row_loop.body at hbody
  by_cases hlt : j < m
  · simp only [hlt, ite_true] at hbody
    have hlt' : j.val < m.val := by scalar_tac
    obtain ⟨acc1, ha, hbody⟩ := bind_eq_ok hbody
    obtain ⟨j1, hj1, hbody⟩ := bind_eq_ok hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have ej := usize_succ hj1
    have hsite := bv_site_ok self acc s j nv hs ha
    show j1.val ≤ m.val ∧ (∀ c < 4, ∀ l < 16, 0 ≤ lane acc1 c l) ∧ _
    refine ⟨by omega, fun c hc l hl => ?_, fun j' hj' hcov c hc hcn l hl => ?_⟩
    · rw [hsite c hc l hl]
      split
      · rename_i hh
        have a := hd j.val hlt' c hc hh.2 l hl
        have b := hb j.val hlt' hh.1
        exact le_min (hnn c hc l hl) (by omega)
      · exact hnn c hc l hl
    · show lane acc1 c l ≤ _
      rw [hsite c hc l hl]
      by_cases e : j' = j.val
      · subst e
        rw [if_pos ⟨hcov, hcn⟩]
        exact min_le_right _ _
      · have hold := hrec j' (by simp only at hj'; omega) hcov c hc hcn l hl
        split
        · exact le_trans (min_le_left _ _) hold
        · exact hold
  · simp only [hlt, ite_false] at hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have hge : ¬ j.val < m.val := by scalar_tac
    exact ⟨hnn, fun j' hj' => hrec j' (by omega)⟩

/-- **`w_prep_bv_loop0`** fills the rows `1 .. full` of the Held-Karp table -/
theorem loop0_ok (s4 : Srch) (m full nv : Std.Usize) (hfull : full.val < 1024) (hnv : nv.val ≤ 4)
    (hcov : m.val ≤ nv.val * 16)
    (hd : ∀ j < m.val, ∀ c < 4, c < nv.val → ∀ l < 16, 0 ≤ lane (s4.gw.w_d.val[j]!) c l)
    (hb0 : ∀ l < m.val, 0 ≤ lane (s4.gw.w_bv.val[0]!) (l / 16) (l % 16))
    {s5 : Srch} (h : u2rs.gw3.Search.w_prep_bv_loop0 s4 m full nv 1#usize = ok s5) :
    s5 = { s4 with gw := { s4.gw with w_bv := s5.gw.w_bv } } ∧
    s5.gw.w_bv.val.length = s4.gw.w_bv.val.length ∧
    s5.gw.w_bv.val[0]! = s4.gw.w_bv.val[0]! ∧
    (∀ mask ≤ full.val, ∀ l < m.val, 0 ≤ lane (s5.gw.w_bv.val[mask]!) (l / 16) (l % 16)) ∧
    (∀ mask ≤ full.val, mask ≠ 0 → ∀ l < m.val, ∀ j < m.val, mask &&& (s4.gw.w_cov.val[j]!).val ≠ 0 →
      lane (s5.gw.w_bv.val[mask]!) (l / 16) (l % 16) ≤ lane (s4.gw.w_d.val[j]!) (l / 16) (l % 16) +
        lane (s5.gw.w_bv.val[U2rs.WalkHK.rest mask (s4.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16)) := by
  -- the property of the rows below `t`
  let Good : Srch → Nat → Prop := fun x t =>
    (∀ mask < t, ∀ l < m.val, 0 ≤ lane (x.gw.w_bv.val[mask]!) (l / 16) (l % 16)) ∧
    (∀ mask < t, mask ≠ 0 → ∀ l < m.val, ∀ j < m.val, mask &&& (s4.gw.w_cov.val[j]!).val ≠ 0 →
      lane (x.gw.w_bv.val[mask]!) (l / 16) (l % 16) ≤ lane (s4.gw.w_d.val[j]!) (l / 16) (l % 16) +
        lane (x.gw.w_bv.val[U2rs.WalkHK.rest mask (s4.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16))
  unfold u2rs.gw3.Search.w_prep_bv_loop0 at h
  have key := loop_ok_inv (fun p => u2rs.gw3.Search.w_prep_bv_loop0.body m full nv p.1 p.2)
    (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ full.val + 1 ∧
      p.1 = { s4 with gw := { s4.gw with w_bv := p.1.gw.w_bv } } ∧
      p.1.gw.w_bv.val.length = s4.gw.w_bv.val.length ∧ p.1.gw.w_bv.val[0]! = s4.gw.w_bv.val[0]! ∧
      Good p.1 p.2.val)
    (fun r => r = { s4 with gw := { s4.gw with w_bv := r.gw.w_bv } } ∧
      r.gw.w_bv.val.length = s4.gw.w_bv.val.length ∧ r.gw.w_bv.val[0]! = s4.gw.w_bv.val[0]! ∧
      Good r (full.val + 1))
    ?step (s4, 1#usize) s5 ⟨by simp, by show 1 ≤ full.val + 1; omega, rfl, rfl, rfl, ?base⟩ h
  · obtain ⟨a, b, c, d, e⟩ := key
    exact ⟨a, b, c, fun mask hm => d mask (by omega), fun mask hm => e mask (by omega)⟩
  case base =>
    refine ⟨fun mask hm l hl => ?_, fun mask hm hne => ?_⟩
    · have : mask = 0 := by
        have h1 : (1#usize : Std.Usize).val = 1 := rfl
        change mask < 1 at hm; omega
      subst this; exact hb0 l hl
    · change mask < 1 at hm; omega
  rintro ⟨x, t⟩ cf ⟨ht1, ht2, hx, hlen, h0, hg⟩ hbody
  dsimp only at ht1 ht2 hx hlen h0 hg hbody
  unfold u2rs.gw3.Search.w_prep_bv_loop0.body at hbody
  split at hbody
  swap
  · rename_i hle
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have : ¬ t.val ≤ full.val := fun h => hle h
    have e : t.val = full.val + 1 := by omega
    exact ⟨hx, hlen, h0, e ▸ hg⟩
  rename_i hle
  have hle' : t.val ≤ full.val := hle
  obtain ⟨row, hrow, hbody⟩ := bind_eq_ok hbody
  obtain ⟨⟨_, back⟩, hmut, hbody⟩ := bind_eq_ok hbody
  obtain ⟨t1, ht, hbody⟩ := bind_eq_ok hbody
  have := Aeneas.Std.Result.ok_injective hbody
  subst this
  have et := usize_succ ht
  obtain ⟨htl, hback⟩ := vec_idxmut _ _ hmut
  have hxd : x.gw.w_d = s4.gw.w_d := by rw [hx]
  have hxc : x.gw.w_cov = s4.gw.w_cov := by rw [hx]
  have hrest : ∀ j < m.val, t.val &&& (s4.gw.w_cov.val[j]!).val ≠ 0 →
      U2rs.WalkHK.rest t.val (s4.gw.w_cov.val[j]!).val < t.val := fun j _ hc => U2rs.WalkHK.rest_lt hc
  have hrow' := bv_row_ok x t m nv (by omega) (by rw [hxd]; exact hd) (fun j hj hc => by
    rw [hxc] at hc ⊢
    rw [Nat.and_comm] at hc
    exact hg.1 _ (hrest j hj hc) j hj) hrow
  rw [hxd, hxc] at hrow'
  have hget : ∀ n, (back row).val[n]! = if n = t.val then row else x.gw.w_bv.val[n]! := by
    intro n
    rw [hback, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ htl]
  show 1 ≤ t1.val ∧ t1.val ≤ full.val + 1 ∧ _ ∧ (back row).val.length = _ ∧ (back row).val[0]! = _ ∧
    Good { x with gw := { x.gw with w_bv := back row } } t1.val
  refine ⟨by omega, by omega, ?_, ?_, ?_, ?_, ?_⟩
  · show { x with gw := { x.gw with w_bv := back row } } = { s4 with gw := { s4.gw with w_bv := back row } }
    rw [hx]
  · rw [hback, alloc.vec.Vec.set_val_eq, List.length_set]; exact hlen
  · rw [hget, if_neg (by omega)]; exact h0
  · intro mask hm l hl
    show 0 ≤ lane ((back row).val[mask]!) (l / 16) (l % 16)
    rw [hget]
    split
    · exact hrow'.1 _ (by omega) _ (by omega)
    · exact hg.1 mask (by omega) l hl
  · intro mask hm hne l hl j hj hc
    show lane ((back row).val[mask]!) (l / 16) (l % 16) ≤ lane (s4.gw.w_d.val[j]!) (l / 16) (l % 16) +
      lane ((back row).val[U2rs.WalkHK.rest mask (s4.gw.w_cov.val[j]!).val]!) (j / 16) (j % 16)
    have hlt := U2rs.WalkHK.rest_lt hc
    rw [hget mask, hget (U2rs.WalkHK.rest _ _)]
    by_cases e : mask = t.val
    · subst e
      rw [if_pos rfl, if_neg (by omega)]
      exact hrow'.2 j hj (by rw [Nat.and_comm]; exact hc) _ (by omega) (by omega) _ (by omega)
    · rw [if_neg e, if_neg (by omega)]
      exact hg.2 mask (by omega) hne l hl j hj hc

/-- what `w_prep_bv` needs of the site table -/
structure SitesOk (s : Srch) : Prop where
  hm : s.gw.w_m.val ≤ 64
  hk : s.gw.w_k.val ≤ 10
  hfull : s.gw.w_full.val < 1024
  hbv_len : s.gw.w_full.val < s.gw.w_bv.val.length
  hbr_len : s.gw.w_full.val < s.gw.w_br.val.length
  hd_len : s.gw.w_m.val ≤ s.gw.w_d.val.length
  hcell_rng : ∀ j < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[j]!).val ∧ (s.gw.w_cell.val[j]!).val < 131072
  hnodup : ∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val, j ≠ l →
    (s.gw.w_cell.val[j]!).val.toNat ≠ (s.gw.w_cell.val[l]!).val.toNat
  hcinf_len : s.cinf.val.length = 131072
  hst_nn : ∀ l < s.gw.w_m.val, 0 ≤ (s.gw.w_st.val[l]!).val
  hcoords : ∀ j < s.gw.w_m.val,
    ((s.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s.gw.w_cell.val[j]!).val.toNat ∧
    ((s.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s.gw.w_cell.val[j]!).val.toNat

set_option maxHeartbeats 4000000 in
/-- **`w_prep_bv` builds good tables.** -/
theorem w_prep_bv_ok (s : Srch) (H : SitesOk s) {s' : Srch} (hok : u2rs.gw3.Search.w_prep_bv s = ok s') :
    s' = { s with gw := { s.gw with w_nv := s'.gw.w_nv, w_x := s'.gw.w_x, w_y := s'.gw.w_y,
                                    w_z := s'.gw.w_z, w_f := s'.gw.w_f, w_d := s'.gw.w_d, w_bv := s'.gw.w_bv,
                                    w_brok := s'.gw.w_brok } } ∧
    BvTableOk s' := by
  obtain ⟨hm, hk, hfull, hbv_len, hbr_len, hd_len, hcell_rng, hnodup, hcinf_len, hst_nn, hcoords⟩ := H
  unfold u2rs.gw3.Search.w_prep_bv at hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨nv0, hnv0, hok⟩ := bind_eq_ok hok
  obtain ⟨nv, hnv, hok⟩ := bind_eq_ok hok
  obtain ⟨mp, hmp, hok⟩ := bind_eq_ok hok
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  obtain ⟨s3, hs3, hok⟩ := bind_eq_ok hok
  obtain ⟨s4, hs4, hok⟩ := bind_eq_ok hok
  obtain ⟨s5, hs5, hok⟩ := bind_eq_ok hok
  have hfull_v : (UScalar.cast UScalarTy.Usize s.gw.w_full).val = s.gw.w_full.val :=
    u32_cast_usize_val s.gw.w_full
  have hiv : i.val = s.gw.w_m.val + 15 := by
    have H := UScalar.add_equiv s.gw.w_m 15#usize; rw [hi] at H; exact H.2.1
  have hnv0v : nv0.val = (s.gw.w_m.val + 15) / 16 := by rw [shr4_val _ _ hnv0, hiv]
  have hnv_bounds : nv.val ≤ 4 ∧ s.gw.w_m.val ≤ nv.val * 16 := by
    by_cases hgt : nv0 > 4#usize
    · simp only [hgt, ite_true, ok.injEq] at hnv; subst hnv; exact ⟨by decide, by show _ ≤ 4 * 16; omega⟩
    · simp only [hgt, Bool.false_eq_true, ite_false, ok.injEq] at hnv; subst hnv
      have hle4 : nv0.val ≤ 4 := by scalar_tac
      exact ⟨hle4, by omega⟩
  have hmpv : mp.val = nv.val * 16 := by
    have hs : nv <<< 4#i32 ⦃ r => r.val = nv.val * 16 ⦄ := by
      have h32 : 2 ^ 32 ≤ Usize.size := by
        rcases System.Platform.numBits_eq with h | h <;> simp [Usize.size, Usize.numBits, h]
      have := hnv_bounds.1
      step
      · rcases System.Platform.numBits_eq with h | h <;> simp [h]
      · rename_i r_post _
        have h16 : nv.val <<< 4 = nv.val * 16 := by rw [Nat.shiftLeft_eq]
        rw [r_post, h16]
        exact Nat.mod_eq_of_lt (by omega)
    rw [hmp] at hs
    simpa only [WP.spec_ok] using hs
  obtain ⟨hs1e, hkeep, hpad⟩ := prep_pad_spec s nv mp hs1
  obtain ⟨hs2e, hwf_b, hwf_f⟩ := prep_flags_spec s1 s2 s.gw.w_m (by rw [hs1e]; exact hcinf_len)
    (fun j hj => by rw [hs1e]; exact (hcell_rng j hj).1) hs2
  -- the coordinates after padding
  have hco2 : ∀ (c : Nat), c < nv.val → ∀ l < 16,
      (-1000 ≤ ((s2.gw.w_x.val[c]!).val[l]!).val ∧ ((s2.gw.w_x.val[c]!).val[l]!).val ≤ 1000) ∧
      (-1000 ≤ ((s2.gw.w_y.val[c]!).val[l]!).val ∧ ((s2.gw.w_y.val[c]!).val[l]!).val ≤ 1000) ∧
      (-1000 ≤ ((s2.gw.w_z.val[c]!).val[l]!).val ∧ ((s2.gw.w_z.val[c]!).val[l]!).val ≤ 1000) := by
    intro c hc l hl
    have e1 : (16 * c + l) / 16 = c := by omega
    have e2 : (16 * c + l) % 16 = l := by omega
    rw [hs2e]; dsimp only
    by_cases hj : 16 * c + l < s.gw.w_m.val
    · obtain ⟨k1, k2, k3⟩ := hkeep _ hj
      obtain ⟨c1, c2, c3⟩ := hcoords _ hj
      obtain ⟨r0, r1⟩ := hcell_rng _ hj
      rw [e1, e2] at k1 k2 k3 c1 c2 c3
      rw [k1, k2, k3, c1, c2, c3]
      unfold L42.cx L42.cy L42.cz
      omega
    · obtain ⟨k1, k2, k3⟩ := hpad (16 * c + l) (by omega) (by omega)
      rw [e1, e2] at k1 k2 k3
      rw [k1, k2, k3]; decide
  have D : DIn s2 nv.val :=
    { hx := fun c hc l hl => (hco2 c hc l hl).1
      hy := fun c hc l hl => (hco2 c hc l hl).2.1
      hz := fun c hc l hl => (hco2 c hc l hl).2.2
      hf := fun d hd c hc l hl => hwf_b d hd c (by have := hnv_bounds.1; omega) l hl }
  have hco2' : ∀ j < s.gw.w_m.val,
      ((s2.gw.w_x.val[j / 16]!).val[j % 16]!).val = L42.cx (s2.gw.w_cell.val[j]!).val.toNat ∧
      ((s2.gw.w_y.val[j / 16]!).val[j % 16]!).val = L42.cy (s2.gw.w_cell.val[j]!).val.toNat ∧
      ((s2.gw.w_z.val[j / 16]!).val[j % 16]!).val = L42.cz (s2.gw.w_cell.val[j]!).val.toNat := by
    intro j hj
    obtain ⟨k1, k2, k3⟩ := hkeep j hj
    rw [hs2e, hs1e]; dsimp only
    rw [k1, k2, k3]; exact hcoords j hj
  have hcell2 : ∀ j < s.gw.w_m.val, (s2.gw.w_cell.val[j]!).val.toNat < 131072 := by
    intro j hj
    have := hcell_rng j hj
    rw [hs2e, hs1e]; dsimp only; omega
  have hlen2 : s.gw.w_m.val ≤ s2.gw.w_d.val.length := by rw [hs2e, hs1e]; exact hd_len
  have hnodup2 : ∀ j < s.gw.w_m.val, ∀ l < s.gw.w_m.val, j ≠ l →
      (s2.gw.w_cell.val[j]!).val.toNat ≠ (s2.gw.w_cell.val[l]!).val.toNat := by
    rw [hs2e, hs1e]; exact hnodup
  obtain ⟨hs3e, hd_le⟩ := prep_d_field s2 s3 s.gw.w_m nv hm hlen2 hnv_bounds.1 hnv_bounds.2 D hcell2 hnodup2 hco2' hs3
  have hd3 : ∀ j < s.gw.w_m.val, ∀ c < 4, c < nv.val → ∀ l < 16, 0 ≤ lane (s3.gw.w_d.val[j]!) c l := by
    have H := prep_d_wp s2 s.gw.w_m nv hm hlen2 hnv_bounds.1 hnv_bounds.2 D
    rw [hs3] at H
    obtain ⟨-, -, H⟩ := (WP.spec_ok _).mp H
    intro j hj c _ hc l hl
    unfold lane
    rw [H j hj c hc l hl]
    split
    · exact le_refl _
    · unfold dSite dVal
      have a := abs_nonneg (((s2.gw.w_x.val[c]!).val[l]!).val - ((s2.gw.w_x.val[j / 16]!).val[j % 16]!).val)
      have b := abs_nonneg (((s2.gw.w_y.val[c]!).val[l]!).val - ((s2.gw.w_y.val[j / 16]!).val[j % 16]!).val)
      have d := abs_nonneg (((s2.gw.w_z.val[c]!).val[l]!).val - ((s2.gw.w_z.val[j / 16]!).val[j % 16]!).val)
      split <;> omega
  obtain ⟨hs4e, hbv4_len, hb0⟩ := prep_b0_spec s3 s4 s.gw.w_m
    (fun l hl => by rw [hs3e, hs2e, hs1e]; exact hst_nn l hl) hs4
  have hfull64 : (UScalar.cast UScalarTy.Usize s.gw.w_full).val < 1024 := by rw [hfull_v]; exact hfull
  have hd4 : s4.gw.w_d = s3.gw.w_d := by rw [hs4e]
  obtain ⟨hs5e, hbv5_len, hbv0_eq, hbv_nn, hbv_rec⟩ := loop0_ok s4 s.gw.w_m _ nv hfull64 hnv_bounds.1 hnv_bounds.2
    (by rw [hd4]; exact hd3) (fun l hl => (hb0 l hl).1) hs5
  obtain ⟨hs'e, hbrok_f⟩ := prep_bv_loop1_spec s5 s' _ hok
  have hs'eq : s' = { s with gw := { s.gw with w_nv := nv, w_x := s1.gw.w_x, w_y := s1.gw.w_y,
                                               w_z := s1.gw.w_z, w_f := s2.gw.w_f, w_d := s3.gw.w_d,
                                               w_bv := s5.gw.w_bv, w_brok := s'.gw.w_brok } } := by
    rw [hs'e, hs5e, hs4e, hs3e, hs2e, hs1e]
  refine ⟨by rw [hs'eq], ?_⟩
  refine
    { hm := by rw [hs'eq]; exact hm
      hk := by rw [hs'eq]; exact hk
      hfull := by rw [hs'eq]; exact hfull
      hnv_le := by rw [hs'eq]; exact hnv_bounds.1
      hnv_cov := by rw [hs'eq]; exact hnv_bounds.2
      hcell_rng := by rw [hs'eq]; exact hcell_rng
      hcoords := fun j hj => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        obtain ⟨k1, k2, k3⟩ := hkeep j hj
        rw [k1, k2, k3]; exact hcoords j hj
      hwf_bit := by rw [hs'eq]; exact hwf_b
      hwf_free := fun j hj d hd => by
        rw [hs'eq] at hj ⊢; dsimp only at hj ⊢
        have := hwf_f j hj d hd
        rw [hs1e] at this; exact this
      hbv_len := by rw [hs'eq]; dsimp only; rw [hbv5_len, hbv4_len, hs3e, hs2e, hs1e]; exact hbv_len
      hbr_len := by rw [hs'eq]; exact hbr_len
      hd_le := fun j hj l hl => by
        rw [hs'eq] at hj hl ⊢; dsimp only at hj hl ⊢
        have := hd_le j hj l hl
        rw [hs2e, hs1e] at this; exact this
      hb0_le := fun l hl => by
        rw [hs'eq] at hl ⊢; dsimp only at hl ⊢
        rw [hbv0_eq]
        have := (hb0 l hl).2
        rw [hs3e, hs2e, hs1e] at this; exact this
      hbv_nonneg := fun mask hmask l hl => by
        rw [hs'eq] at hmask hl ⊢; dsimp only at hmask hl ⊢
        exact hbv_nn mask (by rw [hfull_v]; exact hmask) l hl
      hbv_rec := fun mask hmask hne l hl j hj hcov => by
        rw [hs'eq] at hmask hl hj hcov ⊢; dsimp only at hmask hl hj hcov ⊢
        have := hbv_rec mask (by rw [hfull_v]; exact hmask) hne l hl j hj
          (by rw [hs4e, hs3e, hs2e, hs1e]; exact hcov)
        rw [hs4e] at this
        dsimp only at this
        rw [show s3.gw.w_cov = s.gw.w_cov by rw [hs3e, hs2e, hs1e]] at this
        exact this
      hbrok := fun rem hrem htr => by
        rw [hs'eq] at hrem ⊢; dsimp only at hrem ⊢
        by_cases hr0 : rem = 0
        · subst hr0
          intro j _ hc; simp at hc
        · have hf := hbrok_f rem (by omega) (by rw [hfull_v]; exact hrem)
          rw [hs'eq] at htr; dsimp only at htr
          rw [hf] at htr; cases htr }

/-- **The bundle that `BvTable.w_prep_bv_spec` assumes is false**: its field `prepD` speaks of every state `s2`,
also one whose coordinates do not belong to its cells. With two sites in the same cell and different coordinates,
`prep_d` gives a positive distance, and the model's leg is 0. -/
theorem not_wprep (s : Srch) (nv mp full : Std.Usize) (hm : s.gw.w_m.val = 2) (h1 : 1 ≤ nv.val) (h4 : nv.val ≤ 4)
    (hlen : 2 ≤ s.gw.w_d.val.length) :
    ¬ WPrepBvHelpers s nv mp full := by
  intro H
  let z16 : Array Std.I16 16#usize := Array.repeat 16#usize 0#i16
  let z : Array (Array Std.I16 16#usize) 4#usize := Array.repeat 4#usize z16
  let x : Array (Array Std.I16 16#usize) 4#usize :=
    z.set 0#usize (z16.set 1#usize 5#i16)
  let f : Array (Array (Array Std.I16 16#usize) 4#usize) 6#usize := Array.repeat 6#usize z
  let s2 : Srch := { s with gw := { s.gw with w_x := x, w_y := z, w_z := z, w_f := f,
                                               w_cell := Array.repeat 64#usize 0#i32 } }
  have hz : ∀ c < 4, ∀ l < 16, ((z.val[c]!).val[l]!) = 0#i16 := by
    intro c hc l hl
    show (((Array.repeat 4#usize z16).val[c]!).val[l]!) = 0#i16
    rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) c (by simpa using hc), List.getElem_replicate]
    show ((Array.repeat 16#usize 0#i16).val[l]!) = 0#i16
    rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate]
  have hxv : ∀ c < 4, ∀ l < 16, ((x.val[c]!).val[l]!) = if c = 0 ∧ l = 1 then 5#i16 else 0#i16 := by
    intro c hc l hl
    show (((z.set 0#usize (z16.set 1#usize 5#i16)).val[c]!).val[l]!) = _
    rw [Std.Array.set_val_eq, gsetv _ _ _ _ (by simp)]
    by_cases hc0 : c = 0
    · subst hc0
      rw [if_pos (by rfl), Std.Array.set_val_eq, gsetv _ _ _ _ (by simp [z16])]
      by_cases hl1 : l = 1
      · subst hl1; rfl
      · rw [if_neg (by simpa using hl1), if_neg (by omega)]
        show ((Array.repeat 16#usize 0#i16).val[l]!) = 0#i16
        rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) l (by simpa using hl), List.getElem_replicate]
    · rw [if_neg (by simpa using hc0), if_neg (by omega)]
      exact hz c hc l hl
  have D : DIn s2 nv.val :=
    { hx := fun c hc l hl => by
        show -1000 ≤ ((x.val[c]!).val[l]!).val ∧ ((x.val[c]!).val[l]!).val ≤ 1000
        rw [hxv c (by omega) l hl]; split <;> decide
      hy := fun c hc l hl => by
        show -1000 ≤ ((z.val[c]!).val[l]!).val ∧ ((z.val[c]!).val[l]!).val ≤ 1000
        rw [hz c (by omega) l hl]; decide
      hz := fun c hc l hl => by
        show -1000 ≤ ((z.val[c]!).val[l]!).val ∧ ((z.val[c]!).val[l]!).val ≤ 1000
        rw [hz c (by omega) l hl]; decide
      hf := fun k hk c hc l hl => by
        left
        show (((f.val[k]!).val[c]!).val[l]!) = 0#i16
        have e : f.val[k]! = z := by
          show (Array.repeat 6#usize z).val[k]! = z
          rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) k (by simpa using hk), List.getElem_replicate]
        rw [e]; exact hz c (by omega) l hl }
  have W := prep_d_wp s2 s.gw.w_m nv (by omega) (by show _ ≤ s.gw.w_d.val.length; omega) h4
    (by omega) D
  obtain ⟨s3, hs3⟩ : ∃ s3, u2rs.gw3.Search.prep_d s2 s.gw.w_m nv = ok s3 := by
    cases hc : u2rs.gw3.Search.prep_d s2 s.gw.w_m nv with
    | ret a => exact ⟨a, rfl⟩
    | vis e k => rw [hc] at W; exact ((WP.spec_vis e k).mp W).elim
    | div => rw [hc] at W; exact (WP.spec_div.mp W).elim
  have W' := W
  rw [hs3] at W'
  obtain ⟨-, -, hv⟩ := (WP.spec_ok _).mp W'
  obtain ⟨-, hle⟩ := H.prepD hs3
  have h01 := (hle 0 (by omega) 1 (by omega)).2
  rw [hv 0 (by omega) 0 (by omega) 1 (by omega), if_neg (by omega)] at h01
  have hcell : ∀ j < 64, (s2.gw.w_cell.val[j]!).val.toNat = 0 := by
    intro j hj
    show ((Array.repeat 64#usize 0#i32).val[j]!).val.toNat = 0
    rw [Std.Array.repeat_val, getElem!_pos (List.replicate _ _) j (by simpa using hj), List.getElem_replicate]
    rfl
  rw [hcell 0 (by omega), hcell 1 (by omega)] at h01
  have hleg : ∀ a b, L42.legD 0 a 0 b = 0 := by intro a b; simp [L42.legD]
  rw [hleg] at h01
  have hpos : (0 : Int) < dSite s2 0 0 1 := by
    unfold dSite dVal
    have e1 : ((s2.gw.w_x.val[0]!).val[1]!).val = 5 := by
      show ((x.val[0]!).val[1]!).val = 5
      rw [hxv 0 (by omega) 1 (by omega)]; rfl
    have e0 : ((s2.gw.w_x.val[0 / 16]!).val[0 % 16]!).val = 0 := by
      show ((x.val[0]!).val[0]!).val = 0
      rw [hxv 0 (by omega) 0 (by omega)]; rfl
    rw [e1, e0]
    have b := abs_nonneg (((s2.gw.w_y.val[0]!).val[1]!).val - ((s2.gw.w_y.val[0 / 16]!).val[0 % 16]!).val)
    have c := abs_nonneg (((s2.gw.w_z.val[0]!).val[1]!).val - ((s2.gw.w_z.val[0 / 16]!).val[0 % 16]!).val)
    have a : |(5 : Int) - 0| = 5 := by decide
    rw [a]
    split <;> omega
  simp at h01
  omega

end U2rs.WalkFinish
