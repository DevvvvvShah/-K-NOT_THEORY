import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkTablesPrep.Common
import U2rs.Proofs.WalkTablesPrep.Dominate

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkTablesPrep

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 4. Goal 3: `gw_entry1`, `gw_f2_has`, `gw_f2_push`, `gw_entry2_from`, `gw_entry2`, `pad_lanes`, `gw_entries` -/

/-- Valid entry-1 cell `c = tl - DELTA[kq]` accepted by `gw_entry1`. -/
def IsEntry1 (s : Srch) (t1 : Std.I32) (kq : Nat) (c : Std.I32) : Prop :=
  kq < 6 ∧
  ¬ (0 ≤ t1.val ∧ (kq : Int) = (t1 ^^^ 1#i32).val) ∧
  c.val = s.tl.val - stepDelta kq ∧
  0 ≤ c.val ∧ c.val < 131072 ∧
  (c = s.hd ∨ ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0)

/-- Valid entry-2 cell `c2 = c - DELTA[k2]` accepted by `gw_entry2` / `gw_entry2_from`. -/
def IsEntry2 (s : Srch) (t0 t1 : Std.I32) (i k2 : Nat) (c c2 : Std.I32) : Prop :=
  IsEntry1 s t1 i c ∧ c ≠ s.hd ∧
  k2 < 6 ∧ k2 ≠ i ^^^ 1 ∧
  ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) ∧
  c2.val = c.val - stepDelta k2 ∧
  0 ≤ c2.val ∧ c2.val < 131072 ∧
  c2 ≠ s.tl ∧
  (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0)

private theorem array_update_ok {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < n.val) {r : Array α n} (h : Array.update a i v = ok r) : r = a.set i v := by
  have hs := Aeneas.Std.Array.update_spec a i v (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs
  exact (WP.spec_ok r).mp hs

private theorem array_update_lt {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    {r : Array α n} (h : Array.update a i v = ok r) : i.val < n.val := by
  by_contra hge
  have hl : a.val.length = n.val := a.property
  unfold Array.update at h
  have hnone : a[i]? = none := by
    change a.val[i.val]? = none
    exact List.getElem?_eq_none (by omega)
  rw [hnone] at h
  have hm := congrArg Result.match h
  simp [Result.match.fail, Result.match.ok] at hm

private theorem vec_index_ok {α : Type} (v : alloc.vec.Vec α) (i : Std.Usize)
    (hi : i.val < v.val.length) {r : α}
    (h : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i = ok r) :
    r = v.val[i.val]'hi := by
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  have hsome : v[i.val]? = some (v.val[i.val]'hi) := by
    change v.val[i.val]? = some (v.val[i.val]'hi)
    exact List.getElem?_eq_getElem hi
  rw [hsome] at h
  exact (Aeneas.Std.Result.ok_injective h).symm

private theorem usize_add_ok (x y : Std.Usize) {r : Std.Usize} (h : x + y = ok r) :
    r.val = x.val + y.val := by
  have := UScalar.add_equiv x y
  rw [h] at this
  exact this.2.1

theorem gw_entry1_loop0_spec (s : Srch) (t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    {z : Std.Usize} {ax ay az : Array Std.I16 16#usize}
    (hok : u2rs.gw3.Search.gw_entry1_loop0 s.cinf s.hd s.tl 0#usize
      s.gw.w_ex s.gw.w_ey s.gw.w_ez t1 0#i32 = ok (z, ax, ay, az)) :
    z.val ≤ 6 ∧
    (∀ d c, IsEntry1 s t1 d c → ∃ idx < z.val,
      (ax.val[idx]!).val = L42.cx c.val.toNat ∧
      (ay.val[idx]!).val = L42.cy c.val.toNat ∧
      (az.val[idx]!).val = L42.cz c.val.toNat) := by
  unfold u2rs.gw3.Search.gw_entry1_loop0 at hok
  refine loop_ok_decr_nat
    _
    (fun p => (6 - p.2.2.2.2.val).toNat)
    (fun p =>
      let n := p.1; let ex := p.2.1; let ey := p.2.2.1; let ez := p.2.2.2.1; let kq := p.2.2.2.2
      0 ≤ kq.val ∧ kq.val ≤ 6 ∧ n.val ≤ kq.val.toNat ∧
      (∀ d c, d < kq.val.toNat → IsEntry1 s t1 d c → ∃ idx < n.val,
        (ex.val[idx]!).val = L42.cx c.val.toNat ∧
        (ey.val[idx]!).val = L42.cy c.val.toNat ∧
        (ez.val[idx]!).val = L42.cz c.val.toNat))
    (fun r => r.1.val ≤ 6 ∧
      ∀ d c, IsEntry1 s t1 d c → ∃ idx < r.1.val,
        (r.2.1.val[idx]!).val = L42.cx c.val.toNat ∧
        (r.2.2.1.val[idx]!).val = L42.cy c.val.toNat ∧
        (r.2.2.2.val[idx]!).val = L42.cz c.val.toNat)
    ?_ (0#usize, s.gw.w_ex, s.gw.w_ey, s.gw.w_ez, 0#i32) (z, ax, ay, az)
    ⟨by show (0 : Int) ≤ 0; omega, by show (0 : Int) ≤ 6; omega, by simp, fun _ _ h => by simp at h⟩ hok
  rintro ⟨n, ex, ey, ez, kq⟩ cf ⟨hk0, hk6, hnle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_entry1_loop0.body at hbody
  by_cases hlt : kq < 6#i32
  · simp only [hlt, ite_true] at hbody
    have hkq_lt : kq.val < 6 := by scalar_tac
    obtain ⟨⟨n1, ex1, ey1, ez1⟩, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨kq1, hkq1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hkq1v : kq1.val = kq.val + 1 := by
      have hs : kq + 1#i32 ⦃ r => r.val = kq.val + 1 ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      exact (ok_of_spec hs hkq1 :)
    -- Helper proving the push branch records `(cx c, cy c, cz c)` at slot `n`
    have hpush : ∀ (c : Std.I32), 0 ≤ c.val → c.val < 131072 →
        ∀ (res_p : Std.Usize × Array Std.I16 16#usize × Array Std.I16 16#usize × Array Std.I16 16#usize),
        (do
          let i6 ← u2rs.cfg.cx c
          let a6 ← Array.update ex n (IScalar.cast .I16 i6)
          let i8 ← u2rs.cfg.cy c
          let a7 ← Array.update ey n (IScalar.cast .I16 i8)
          let i10 ← u2rs.cfg.cz c
          let a8 ← Array.update ez n (IScalar.cast .I16 i10)
          let i12 ← n + 1#usize
          ok (i12, a6, a7, a8)) = ok res_p →
        res_p.1.val = n.val + 1 ∧
        (∀ idx < n.val, res_p.2.1.val[idx]! = ex.val[idx]! ∧
          res_p.2.2.1.val[idx]! = ey.val[idx]! ∧ res_p.2.2.2.val[idx]! = ez.val[idx]!) ∧
        (res_p.2.1.val[n.val]!).val = L42.cx c.val.toNat ∧
        (res_p.2.2.1.val[n.val]!).val = L42.cy c.val.toNat ∧
        (res_p.2.2.2.val[n.val]!).val = L42.cz c.val.toNat := by
      intro c hc0 hc1 res_p hp
      obtain ⟨ix, hix, hp⟩ := bind_eq_ok hp
      try simp only [lift, bind_ok] at hp
      obtain ⟨a6, ha6, hp⟩ := bind_eq_ok hp
      obtain ⟨iy, hiy, hp⟩ := bind_eq_ok hp
      try simp only [lift, bind_ok] at hp
      obtain ⟨a7, ha7, hp⟩ := bind_eq_ok hp
      obtain ⟨iz, hiz, hp⟩ := bind_eq_ok hp
      try simp only [lift, bind_ok] at hp
      obtain ⟨a8, ha8, hp⟩ := bind_eq_ok hp
      obtain ⟨n', hn', hp⟩ := bind_eq_ok hp
      first | (okinj hp) | (have h' := ok.injEq.mp hp; subst h')
      have hixv : ix.val = L42.cx c.val.toNat := (ok_of_spec (Geometry.cx_spec c hc0) hix).1
      have hiyv : iy.val = L42.cy c.val.toNat := (ok_of_spec (Geometry.cy_spec c hc0) hiy).1
      have hizv : iz.val = L42.cz c.val.toNat := (ok_of_spec (Geometry.cz_spec c hc0 hc1) hiz).1
      have hix_b : -32768 ≤ ix.val ∧ ix.val ≤ 32767 := by rw [hixv]; try unfold L42.cx; omega
      have hiy_b : -32768 ≤ iy.val ∧ iy.val ≤ 32767 := by rw [hiyv]; try unfold L42.cy; omega
      have hiz_b : -32768 ≤ iz.val ∧ iz.val ≤ 32767 := by rw [hizv]; try unfold L42.cz; omega
      have ha6e : a6 = ex.set n (IScalar.cast .I16 ix) :=
        array_update_ok ex n (IScalar.cast .I16 ix) (show n.val < 16 by omega) ha6
      have ha7e : a7 = ey.set n (IScalar.cast .I16 iy) :=
        array_update_ok ey n (IScalar.cast .I16 iy) (show n.val < 16 by omega) ha7
      have ha8e : a8 = ez.set n (IScalar.cast .I16 iz) :=
        array_update_ok ez n (IScalar.cast .I16 iz) (show n.val < 16 by omega) ha8
      have hn'v : n'.val = n.val + 1 := usize_add_ok n 1#usize hn'
      refine ⟨hn'v, fun idx hidx => ?_, ?_, ?_, ?_⟩
      · rw [ha6e, ha7e, ha8e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
          gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
          if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · rw [ha6e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val ix hix_b.1 hix_b.2, hixv]
      · rw [ha7e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val iy hiy_b.1 hiy_b.2, hiyv]
      · rw [ha8e, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), if_pos rfl,
          i32_cast_i16_val iz hiz_b.1 hiz_b.2, hizv]
    -- Helper handling the common `c = tl - DELTA[kq]` block once `!(t1 >= 0 && kq == t1^1)`
    have hcheck : (¬ (0 ≤ t1.val ∧ kq.val = (t1 ^^^ 1#i32).val)) →
        (do
          let i5 ← Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize kq)
          let c ← s.tl - i5
          if c = s.hd then
            let i6 ← u2rs.cfg.cx c
            let a6 ← Array.update ex n (IScalar.cast .I16 i6)
            let i8 ← u2rs.cfg.cy c
            let a7 ← Array.update ey n (IScalar.cast .I16 i8)
            let i10 ← u2rs.cfg.cz c
            let a8 ← Array.update ez n (IScalar.cast .I16 i10)
            let i12 ← n + 1#usize
            ok (i12, a6, a7, a8)
          else
            let i7 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) s.cinf (IScalar.hcast .Usize c)
            if (i7 &&& 128#u8) = 0#u8 then
              let i9 ← u2rs.cfg.cx c
              let a6 ← Array.update ex n (IScalar.cast .I16 i9)
              let i11 ← u2rs.cfg.cy c
              let a7 ← Array.update ey n (IScalar.cast .I16 i11)
              let i13 ← u2rs.cfg.cz c
              let a8 ← Array.update ez n (IScalar.cast .I16 i13)
              let i15 ← n + 1#usize
              ok (i15, a6, a7, a8)
            else ok (n, ex, ey, ez)) = ok (n1, ex1, ey1, ez1) →
        n1.val ≤ kq1.val.toNat ∧
        (∀ d c, d < kq1.val.toNat → IsEntry1 s t1 d c → ∃ idx < n1.val,
          (ex1.val[idx]!).val = L42.cx c.val.toNat ∧
          (ey1.val[idx]!).val = L42.cy c.val.toNat ∧
          (ez1.val[idx]!).val = L42.cz c.val.toNat) := by
      intro hnt1 hdo
      have hku : (IScalar.hcast UScalarTy.Usize kq).val = kq.val.toNat := i32_hcast_usize_val kq hk0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c, hc, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta kq.val.toNat := by
        have hs := Aeneas.Std.Array.index_usize_spec u2rs.cfg.DELTA (IScalar.hcast .Usize kq)
          (by rw [hku]; simp; omega)
        rw [ok_of_spec hs hdv, ← gb _ _ (by rw [hku]; simp; omega), hku]
        exact cfg_DELTA_val kq.val.toNat (by omega)
      have hnb := htl_nb kq.val.toNat (by omega)
      have hcv : c.val = s.tl.val - stepDelta kq.val.toNat := by
        have hs : s.tl - dv ⦃ r => r.val = s.tl.val - dv.val ⦄ := by
          step; all_goals (rw [hdv_val]; omega)
        rw [ok_of_spec hs hc, hdv_val]
      have hc_rng : 0 ≤ c.val ∧ c.val < 131072 := by rw [hcv]; exact hnb
      by_cases hchd : c = s.hd
      · rw [if_pos hchd] at hdo
        obtain ⟨hn1v, hkeep, hcx, hcy, hcz⟩ := hpush c hc_rng.1 hc_rng.2 (n1, ex1, ey1, ez1) hdo
        try dsimp only
        refine ⟨by rw [hn1v, hkq1v]; omega, fun d c' hd hE => ?_⟩
        by_cases hdk : d = kq.val.toNat
        · subst hdk
          have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
          subst hcc'
          exact ⟨n.val, by rw [hn1v]; omega, hcx, hcy, hcz⟩
        · obtain ⟨idx, hidx, h1, h2, h3⟩ := hinv d c' (by omega) hE
          obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
          exact ⟨idx, by rw [hn1v]; omega, by rw [k1]; exact h1, by rw [k2]; exact h2, by rw [k3]; exact h3⟩
      · rw [if_neg hchd] at hdo
        obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
        have hcu : (IScalar.hcast UScalarTy.Usize c).val = c.val.toNat := i32_hcast_usize_val c hc_rng.1
        have hb8_eq : b8 = s.cinf.val[c.val.toNat]! := by
          have hlt_c : (IScalar.hcast .Usize c).val < s.cinf.val.length := by omega
          rw [vec_index_ok s.cinf (IScalar.hcast .Usize c) hlt_c hb8, ← gb _ _ hlt_c, hcu]
        by_cases hfr : (b8 &&& 128#u8) = 0#u8
        · rw [if_pos hfr] at hdo
          obtain ⟨hn1v, hkeep, hcx, hcy, hcz⟩ := hpush c hc_rng.1 hc_rng.2 (n1, ex1, ey1, ez1) hdo
          try dsimp only
          refine ⟨by rw [hn1v, hkq1v]; omega, fun d c' hd hE => ?_⟩
          by_cases hdk : d = kq.val.toNat
          · subst hdk
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
            subst hcc'
            exact ⟨n.val, by rw [hn1v]; omega, hcx, hcy, hcz⟩
          · obtain ⟨idx, hidx, h1, h2, h3⟩ := hinv d c' (by omega) hE
            obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
            exact ⟨idx, by rw [hn1v]; omega, by rw [k1]; exact h1, by rw [k2]; exact h2, by rw [k3]; exact h3⟩
        · rw [if_neg hfr, ok.injEq] at hdo
          rcases hdo with ⟨rfl, rfl, rfl, rfl⟩
          try dsimp only
          refine ⟨by rw [hkq1v]; omega, fun d c' hd hE => ?_⟩
          by_cases hdk : d = kq.val.toNat
          · subst hdk
            exfalso
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE.2.2.1, hcv])
            subst hcc'
            rcases hE.2.2.2.2.2 with h1 | h2
            · exact hchd h1
            · apply hfr
              rw [hb8_eq, u8_and_128_eq_zero_iff]
              exact h2
          · exact hinv d c' (by omega) hE
    by_cases ht1_ge : t1 >= 0#i32
    · simp only [ht1_ge, ite_true, lift, bind_ok] at hbr
      have ht1_0 : 0 ≤ t1.val := by scalar_tac
      by_cases hkq_eq : kq = t1 ^^^ 1#i32
      · simp only [hkq_eq, ite_true, ok.injEq] at hbr
        rcases hbr with ⟨rfl, rfl, rfl, rfl⟩
        try dsimp only
        refine ⟨⟨by omega, by omega, by omega, fun d c' hd hE => ?_⟩, by omega⟩
        by_cases hdk : d = kq.val.toNat
        · subst hdk
          exfalso
          apply hE.2.1
          exact ⟨ht1_0, by rw [← hkq_eq]; omega⟩
        · exact hinv d c' (by omega) hE
      · simp only [hkq_eq, ite_false] at hbr
        have hnt1 : ¬ (0 ≤ t1.val ∧ kq.val = (t1 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
          hkq_eq (IScalar.eq_of_val_eq he)
        obtain ⟨hn1, hinv1⟩ := hcheck hnt1 hbr
        try dsimp only
        exact ⟨⟨by omega, by omega, hn1, hinv1⟩, by omega⟩
    · simp only [ht1_ge, ite_false] at hbr
      try simp only [lift, bind_ok] at hbr
      have ht1_neg : t1.val < 0 := by scalar_tac
      obtain ⟨hn1, hinv1⟩ := hcheck (fun ⟨h0, _⟩ => by omega) hbr
      try dsimp only
      exact ⟨⟨by omega, by omega, hn1, hinv1⟩, by omega⟩
  · simp only [hlt, ite_false, ok.injEq] at hbody
    rcases hbody with ⟨rfl, rfl, rfl, rfl⟩
    have hkq6 : kq.val = 6 := by scalar_tac
    try dsimp only
    refine ⟨by omega, fun d c hE => hinv d c (by have := hE.1; omega) hE⟩

theorem gw_entry1_loop1_spec (ax ay az : Array Std.I16 16#usize) (z : Std.Usize) (hz : z.val ≤ 16)
    {ax1 ay1 az1 : Array Std.I16 16#usize}
    (hok : u2rs.gw3.Search.gw_entry1_loop1 ax ay az z = ok (ax1, ay1, az1)) :
    (∀ idx < z.val, ax1.val[idx]! = ax.val[idx]! ∧ ay1.val[idx]! = ay.val[idx]! ∧
      az1.val[idx]! = az.val[idx]!) ∧
    (∀ idx, z.val ≤ idx → idx < 16 → (ax1.val[idx]!).val = 1000 ∧
      (ay1.val[idx]!).val = 1000 ∧ (az1.val[idx]!).val = 1000) := by
  unfold u2rs.gw3.Search.gw_entry1_loop1 at hok
  refine loop_ok_decr_nat
    _
    (fun p => 16 - p.2.2.2.val)
    (fun p => z.val ≤ p.2.2.2.val ∧ p.2.2.2.val ≤ 16 ∧
      (∀ idx < z.val, p.1.val[idx]! = ax.val[idx]! ∧ p.2.1.val[idx]! = ay.val[idx]! ∧
        p.2.2.1.val[idx]! = az.val[idx]!) ∧
      (∀ idx, z.val ≤ idx → idx < p.2.2.2.val → (p.1.val[idx]!).val = 1000 ∧
        (p.2.1.val[idx]!).val = 1000 ∧ (p.2.2.1.val[idx]!).val = 1000))
    (fun r =>
      (∀ idx < z.val, r.1.val[idx]! = ax.val[idx]! ∧ r.2.1.val[idx]! = ay.val[idx]! ∧
        r.2.2.val[idx]! = az.val[idx]!) ∧
      (∀ idx, z.val ≤ idx → idx < 16 → (r.1.val[idx]!).val = 1000 ∧
        (r.2.1.val[idx]!).val = 1000 ∧ (r.2.2.val[idx]!).val = 1000))
    ?_ (ax, ay, az, z) (ax1, ay1, az1) ⟨le_refl _, hz, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by dsimp only at h2; omega⟩ hok
  rintro ⟨ex, ey, ez, i⟩ cf ⟨hzi, hi16, hkeep, hpad⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_entry1_loop1.body at hbody
  by_cases hlt : i < 16#usize
  · simp only [hlt, ite_true] at hbody
    have hi_lt : i.val < 16 := by scalar_tac
    obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
    obtain ⟨a5, ha5, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have ha3e : a3 = ex.set i 1000#i16 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.update ex i _ ⦃ r => r = ex.set i _ ⦄) ha3 :)
    have ha4e : a4 = ey.set i 1000#i16 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.update ey i _ ⦃ r => r = ey.set i _ ⦄) ha4 :)
    have ha5e : a5 = ez.set i 1000#i16 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : Array.update ez i _ ⦃ r => r = ez.set i _ ⦄) ha5 :)
    have hi1v : i1.val = i.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : i + 1#usize ⦃ r => r.val = i.val + 1 ⦄) hi1 :)
    try dsimp only
    refine ⟨⟨by omega, by omega, fun idx hidx => ?_, fun idx h1 h2 => ?_⟩, by omega⟩
    · rw [ha3e, ha4e, ha5e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega),
        if_neg (by omega), if_neg (by omega), if_neg (by omega)]
      exact hkeep idx hidx
    · rw [ha3e, ha4e, ha5e, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega)]
      by_cases hidx : idx = i.val
      · rw [if_pos hidx, if_pos hidx, if_pos hidx]; exact ⟨by decide, by decide, by decide⟩
      · rw [if_neg hidx, if_neg hidx, if_neg hidx]; exact hpad idx h1 (by omega)
  · simp only [hlt, ite_false, ok.injEq] at hbody; subst hbody
    have hi_eq : i.val = 16 := by scalar_tac
    exact ⟨hkeep, fun idx h1 h2 => hpad idx h1 (by omega)⟩

theorem gw_entry1_spec (s : Srch) (t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    {s1 : Srch} (hok : u2rs.gw3.Search.gw_entry1 s t1 = ok s1) :
    GwPrepFrame s s1 ∧
    s1.gw = { s.gw with w_ne := s1.gw.w_ne, w_ex := s1.gw.w_ex, w_ey := s1.gw.w_ey, w_ez := s1.gw.w_ez } ∧
    s1.gw.w_ne.val ≤ 6 ∧
    (∀ d c, IsEntry1 s t1 d c → ∃ idx < s1.gw.w_ne.val,
      (s1.gw.w_ex.val[idx]!).val = L42.cx c.val.toNat ∧
      (s1.gw.w_ey.val[idx]!).val = L42.cy c.val.toNat ∧
      (s1.gw.w_ez.val[idx]!).val = L42.cz c.val.toNat) ∧
    (∀ idx, s1.gw.w_ne.val ≤ idx → idx < 16 → (s1.gw.w_ex.val[idx]!).val = 1000 ∧
      (s1.gw.w_ey.val[idx]!).val = 1000 ∧ (s1.gw.w_ez.val[idx]!).val = 1000) := by
  unfold u2rs.gw3.Search.gw_entry1 at hok
  obtain ⟨⟨z, a, a1, a2⟩, h0, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨a3, a4, a5⟩, h1, hok⟩ := bind_eq_ok hok
  first | (okinj hok) | (have h' := ok.injEq.mp hok; subst h')
  obtain ⟨hz6, hent⟩ := gw_entry1_loop0_spec s t1 hcinf htl_nb h0
  obtain ⟨hkeep, hpad⟩ := gw_entry1_loop1_spec a a1 a2 z (by omega) h1
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hz6, fun d c hE => ?_, hpad⟩
  obtain ⟨idx, hidx, hx, hy, hz⟩ := hent d c hE
  obtain ⟨k1, k2, k3⟩ := hkeep idx hidx
  exact ⟨idx, hidx, by rw [k1]; exact hx, by rw [k2]; exact hy, by rw [k3]; exact hz⟩

theorem gw_f2_has_spec (s : Srch) (c2 : Std.I32) (hne : s.gw.w_ne2.val ≤ 30) {dup : Bool}
    (hok : u2rs.gw3.Search.gw_f2_has s c2 = ok dup) :
    dup = true ↔ ∃ z < s.gw.w_ne2.val, s.gw.w_f2.val[z]! = c2 := by
  unfold u2rs.gw3.Search.gw_f2_has u2rs.gw3.Search.gw_f2_has_loop at hok
  refine loop_ok_decr_nat
    _
    (fun p => s.gw.w_ne2.val - p.2.val)
    (fun p => p.2.val ≤ s.gw.w_ne2.val ∧ (p.1 = true ↔ ∃ z < p.2.val, s.gw.w_f2.val[z]! = c2))
    (fun r => r = true ↔ ∃ z < s.gw.w_ne2.val, s.gw.w_f2.val[z]! = c2)
    ?_ (false, 0#usize) dup ⟨by simp, by simp⟩ hok
  rintro ⟨d1, z⟩ cf ⟨hzle, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_f2_has_loop.body at hbody
  by_cases hzlt : z < s.gw.w_ne2
  · simp only [hzlt, ite_true] at hbody
    have hzlt' : z.val < s.gw.w_ne2.val := by scalar_tac
    cases d1 with
    | true =>
      okinj hbody
      exact ⟨fun _ => let ⟨i, hi, he⟩ := hinv.mp rfl; ⟨i, by omega, he⟩, fun _ => rfl⟩
    | false =>
      try simp only [Bool.false_eq_true, ite_false] at hbody
      obtain ⟨i, hi, hbody⟩ := bind_eq_ok hbody
      obtain ⟨d2, hd2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨z1, hz1, hbody⟩ := bind_eq_ok hbody
      first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
      have hi_eq : i = s.gw.w_f2.val[z.val]! := by
        have hs : Array.index_usize s.gw.w_f2 z ⦃ r => r = s.gw.w_f2.val[z.val]'(by simp; omega) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs hi, ← gb _ _ (by simp; omega)]
      have hz1v : z1.val = z.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : z + 1#usize ⦃ r => r.val = z.val + 1 ⦄) hz1 :)
      try dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      by_cases he : i = c2
      · simp only [he, ite_true, ok.injEq] at hd2; subst hd2
        exact ⟨fun _ => ⟨z.val, by omega, by rw [← hi_eq]; exact he⟩, fun _ => rfl⟩
      · simp only [he, Bool.false_eq_true, ite_false, ok.injEq] at hd2; subst hd2
        constructor
        · intro h; cases h
        · rintro ⟨idx, hidx, hfeq⟩
          by_cases hiz : idx = z.val
          · subst hiz; exact absurd (hi_eq.trans hfeq) he
          · exact hinv.mpr ⟨idx, by omega, hfeq⟩
  · simp only [hzlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hzeq : z.val = s.gw.w_ne2.val := by scalar_tac
    rw [← hzeq]; exact hinv

/-- Lane invariant of `w_f2` / `w_fx` / `w_fy` / `w_fz`: every entry `z < w_ne2` holds a cell
`c = w_f2[z]` in `[0, 131072)` whose coordinates are stored in `(w_fx, w_fy, w_fz)[z / 16][z % 16]`. -/
def F2Inv (s : Srch) : Prop :=
  s.gw.w_ne2.val ≤ 30 ∧
  ∀ z < s.gw.w_ne2.val,
    let c := s.gw.w_f2.val[z]!
    0 ≤ c.val ∧ c.val < 131072 ∧
    ((s.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c.val.toNat ∧
    ((s.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c.val.toNat ∧
    ((s.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c.val.toNat

theorem gw_f2_push_spec (s : Srch) (c2 : Std.I32) (hc2 : 0 ≤ c2.val ∧ c2.val < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_f2_push s c2 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
                        w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    s'.gw.w_ne2.val = s.gw.w_ne2.val + 1 ∧
    F2Inv s' ∧
    (∀ z < s.gw.w_ne2.val, s'.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
    s'.gw.w_f2.val[s.gw.w_ne2.val]! = c2 := by
  unfold u2rs.gw3.Search.gw_f2_push at hok
  obtain ⟨hne30, hf2⟩ := hinv
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  obtain ⟨ix, hix, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨⟨a1, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
  obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
  obtain ⟨iy, hiy, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨⟨a3, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨iz, hiz, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨⟨a5, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨i10, hi10, hok⟩ := bind_eq_ok hok
  first | (okinj hok) | (have h' := ok.injEq.mp hok; subst h')
  -- Extract `w_ne2 < 30` from the fact that `Array.update s.gw.w_f2 s.gw.w_ne2 c2 = ok a`
  have hne_lt : s.gw.w_ne2.val < 30 := array_update_lt s.gw.w_f2 s.gw.w_ne2 c2 ha
  have ha_eq : a = s.gw.w_f2.set s.gw.w_ne2 c2 := array_update_ok s.gw.w_f2 s.gw.w_ne2 c2 hne_lt ha
  have hi1v : i1.val = s.gw.w_ne2.val / 16 := usize_shr_4_eq_ok s.gw.w_ne2 i1 (by omega) hi1
  have hi2v : (s.gw.w_ne2 &&& 15#usize).val = s.gw.w_ne2.val % 16 := usize_and_15_val s.gw.w_ne2
  have hixv : ix.val = L42.cx c2.val.toNat := (ok_of_spec (Geometry.cx_spec c2 hc2.1) hix).1
  have hiyv : iy.val = L42.cy c2.val.toNat := (ok_of_spec (Geometry.cy_spec c2 hc2.1) hiy).1
  have hizv : iz.val = L42.cz c2.val.toNat := (ok_of_spec (Geometry.cz_spec c2 hc2.1 hc2.2) hiz).1
  have hix_b : -32768 ≤ ix.val ∧ ix.val ≤ 32767 := by rw [hixv]; try unfold L42.cx; omega
  have hiy_b : -32768 ≤ iy.val ∧ iy.val ≤ 32767 := by rw [hiyv]; try unfold L42.cy; omega
  have hiz_b : -32768 ≤ iz.val ∧ iz.val ≤ 32767 := by rw [hizv]; try unfold L42.cz; omega
  have hfb1p : a1 = s.gw.w_fx.val[i1.val]! ∧ fb1 a2 = s.gw.w_fx.set i1 a2 := by
    have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fx i1 (show i1.val < s.gw.w_fx.val.length by rw [s.gw.w_fx.property]; show i1.val < 2; omega)
    rw [hfb1] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
    exact ⟨by rw [h1, ← gb _ _ (by rw [s.gw.w_fx.property]; show i1.val < 2; omega)], congrFun h2 a2⟩
  have hfb2p : a3 = s.gw.w_fy.val[i1.val]! ∧ fb2 a4 = s.gw.w_fy.set i1 a4 := by
    have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fy i1 (show i1.val < s.gw.w_fy.val.length by rw [s.gw.w_fy.property]; show i1.val < 2; omega)
    rw [hfb2] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
    exact ⟨by rw [h1, ← gb _ _ (by rw [s.gw.w_fy.property]; show i1.val < 2; omega)], congrFun h2 a4⟩
  have hfb3p : a5 = s.gw.w_fz.val[i1.val]! ∧ fb3 a6 = s.gw.w_fz.set i1 a6 := by
    have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fz i1 (show i1.val < s.gw.w_fz.val.length by rw [s.gw.w_fz.property]; show i1.val < 2; omega)
    rw [hfb3] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
    exact ⟨by rw [h1, ← gb _ _ (by rw [s.gw.w_fz.property]; show i1.val < 2; omega)], congrFun h2 a6⟩
  have ha2e : a2 = a1.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 ix) :=
    array_update_ok a1 (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 ix) (show (s.gw.w_ne2 &&& 15#usize).val < 16 by rw [hi2v]; omega) ha2
  have ha4e : a4 = a3.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iy) :=
    array_update_ok a3 (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iy) (show (s.gw.w_ne2 &&& 15#usize).val < 16 by rw [hi2v]; omega) ha4
  have ha6e : a6 = a5.set (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iz) :=
    array_update_ok a5 (s.gw.w_ne2 &&& 15#usize) (IScalar.cast .I16 iz) (show (s.gw.w_ne2 &&& 15#usize).val < 16 by rw [hi2v]; omega) ha6
  have hi10v : i10.val = s.gw.w_ne2.val + 1 := usize_add_ok s.gw.w_ne2 1#usize hi10
  have ha_get : ∀ z, a.val[z]! = if z = s.gw.w_ne2.val then c2 else s.gw.w_f2.val[z]! := by
    intro z; rw [ha_eq, Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega)]
  refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, hi10v, ⟨by dsimp only; omega, fun z hz => ?_⟩,
    fun z hz => by dsimp only; rw [ha_get, if_neg (by omega)],
    by dsimp only; rw [ha_get, if_pos rfl]⟩
  dsimp only at hz ⊢
  rw [ha_get, hfb1p.2, hfb2p.2, hfb3p.2, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
    gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), hi1v]
  by_cases hzn : z = s.gw.w_ne2.val
  · subst hzn
    rw [if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ha2e, ha4e, ha6e,
      Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
      gsetv _ _ _ _ (by rw [a1.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
      gsetv _ _ _ _ (by rw [a3.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
      gsetv _ _ _ _ (by rw [a5.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
      hi2v, if_pos rfl, if_pos rfl, if_pos rfl,
      i32_cast_i16_val ix hix_b.1 hix_b.2, i32_cast_i16_val iy hiy_b.1 hiy_b.2,
      i32_cast_i16_val iz hiz_b.1 hiz_b.2]
    exact ⟨hc2.1, hc2.2, hixv, hiyv, hizv⟩
  · rw [if_neg hzn]
    obtain ⟨h0, h1, hx, hy, hz'⟩ := hf2 z (by omega)
    by_cases hdiv : z / 16 = s.gw.w_ne2.val / 16
    · have hmod : z % 16 ≠ s.gw.w_ne2.val % 16 := by omega
      rw [if_pos hdiv, if_pos hdiv, if_pos hdiv, ha2e, ha4e, ha6e,
        Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by rw [a1.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
        gsetv _ _ _ _ (by rw [a3.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
        gsetv _ _ _ _ (by rw [a5.property]; show (s.gw.w_ne2 &&& 15#usize).val < 16; rw [hi2v]; omega),
        hi2v, if_neg hmod, if_neg hmod, if_neg hmod, hfb1p.1, hfb2p.1, hfb3p.1, hi1v, ← hdiv]
      exact ⟨h0, h1, hx, hy, hz'⟩
    · rw [if_neg hdiv, if_neg hdiv, if_neg hdiv]
      exact ⟨h0, h1, hx, hy, hz'⟩

theorem gw_entry2_from_spec (s : Srch) (i c t0 : Std.I32)
    (hi : 0 ≤ i.val ∧ i.val < 6) (hcinf : s.cinf.val.length = 131072)
    (hc_nb : ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entry2_from s i c t0 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
                        w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    s.gw.w_ne2.val ≤ s'.gw.w_ne2.val ∧
    F2Inv s' ∧
    (∀ z < s.gw.w_ne2.val, s'.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
    (∀ k2 c2, k2 < 6 → k2 ≠ i.val.toNat ^^^ 1 →
      ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) →
      c2.val = c.val - stepDelta k2 → c2 ≠ s.tl →
      (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
      ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2) := by
  unfold u2rs.gw3.Search.gw_entry2_from u2rs.gw3.Search.gw_entry2_from_loop at hok
  refine loop_ok_decr_nat
    _
    (fun p => (6 - p.2.val).toNat)
    (fun p =>
      let sc := p.1; let k2 := p.2
      0 ≤ k2.val ∧ k2.val ≤ 6 ∧ GwPrepFrame s sc ∧
      sc.gw = { s.gw with w_ne2 := sc.gw.w_ne2, w_fx := sc.gw.w_fx, w_fy := sc.gw.w_fy,
                          w_fz := sc.gw.w_fz, w_f2 := sc.gw.w_f2 } ∧
      s.gw.w_ne2.val ≤ sc.gw.w_ne2.val ∧ F2Inv sc ∧
      (∀ z < s.gw.w_ne2.val, sc.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
      (∀ d c2, d < k2.val.toNat → d ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
        c2.val = c.val - stepDelta d → c2 ≠ s.tl →
        (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
        ∃ z < sc.gw.w_ne2.val, sc.gw.w_f2.val[z]! = c2))
    (fun r =>
      GwPrepFrame s r ∧
      r.gw = { s.gw with w_ne2 := r.gw.w_ne2, w_fx := r.gw.w_fx, w_fy := r.gw.w_fy,
                         w_fz := r.gw.w_fz, w_f2 := r.gw.w_f2 } ∧
      s.gw.w_ne2.val ≤ r.gw.w_ne2.val ∧ F2Inv r ∧
      (∀ z < s.gw.w_ne2.val, r.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
      (∀ k2 c2, k2 < 6 → k2 ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ (k2 : Int) = (t0 ^^^ 1#i32).val) →
        c2.val = c.val - stepDelta k2 → c2 ≠ s.tl →
        (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
        ∃ z < r.gw.w_ne2.val, r.gw.w_f2.val[z]! = c2))
    ?_ (s, 0#i32) s'
    ⟨by show (0 : Int) ≤ 0; omega, by show (0 : Int) ≤ 6; omega, GwPrepFrame.refl s, rfl, le_refl _, hinv, fun _ _ => rfl, fun _ _ h => by simp at h⟩ hok
  rintro ⟨sc, k2⟩ cf ⟨hk0, hk6, hF, hgw, hnele, hF2, hkeep0, hcov⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_entry2_from_loop.body at hbody
  by_cases hlt : k2 < 6#i32
  · simp only [hlt, ite_true, lift, bind_ok] at hbody
    have hk2_lt : k2.val < 6 := by clear hgw; scalar_tac
    obtain ⟨sc1, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨k21, hk21, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hk21v : k21.val = k2.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : k2 + 1#i32 ⦃ r => r.val = k2.val + 1 ⦄) hk21 :)
    -- Common inner block for pushing `c2 = c - DELTA[k2]`
    have hinner : k2.val.toNat ≠ i.val.toNat ^^^ 1 →
        ¬ (0 ≤ t0.val ∧ k2.val = (t0 ^^^ 1#i32).val) →
        (do
          let i4 ← Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize k2)
          let c2 ← c - i4
          if c2 = sc.tl then ok sc
          else if (c2 != sc.hd) = true then
            let i6 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf (IScalar.hcast .Usize c2)
            if ((i6 &&& 128#u8) != 0#u8) = true then ok sc
            else
              let b ← u2rs.gw3.Search.gw_f2_has sc c2
              if b = true then ok sc else u2rs.gw3.Search.gw_f2_push sc c2
          else
            let b ← u2rs.gw3.Search.gw_f2_has sc c2
            if b = true then ok sc else u2rs.gw3.Search.gw_f2_push sc c2) = ok sc1 →
        GwPrepFrame s sc1 ∧
        sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                             w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
        s.gw.w_ne2.val ≤ sc1.gw.w_ne2.val ∧ F2Inv sc1 ∧
        (∀ z < s.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
        (∀ d c2, d < k21.val.toNat → d ≠ i.val.toNat ^^^ 1 →
          ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
          c2.val = c.val - stepDelta d → c2 ≠ s.tl →
          (c2 = s.hd ∨ ((s.cinf.val[c2.val.toNat]!).val &&& 128) = 0) →
          ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2) := by
      intro hki hnt0 hdo
      have hku : (IScalar.hcast UScalarTy.Usize k2).val = k2.val.toNat := i32_hcast_usize_val k2 hk0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c2, hc2, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta k2.val.toNat := by
        have hs := Aeneas.Std.Array.index_usize_spec u2rs.cfg.DELTA (IScalar.hcast .Usize k2)
          (by rw [hku]; simp; omega)
        rw [ok_of_spec hs hdv, ← gb _ _ (by rw [hku]; simp; omega), hku]
        exact cfg_DELTA_val k2.val.toNat (by omega)
      have hc2v : c2.val = c.val - stepDelta k2.val.toNat := by
        have hnb := hc_nb k2.val.toNat (by omega)
        have hs : c - dv ⦃ r => r.val = c.val - dv.val ⦄ := by
          step; all_goals (rw [hdv_val]; omega)
        rw [ok_of_spec hs hc2, hdv_val]
      have hc2_rng : 0 ≤ c2.val ∧ c2.val < 131072 := by rw [hc2v]; exact hc_nb k2.val.toNat (by omega)
      -- Common `has / push` tail
      have hhas_push : (do let b ← u2rs.gw3.Search.gw_f2_has sc c2; if b then ok sc else u2rs.gw3.Search.gw_f2_push sc c2) = ok sc1 →
          GwPrepFrame s sc1 ∧
          sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                               w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
          s.gw.w_ne2.val ≤ sc1.gw.w_ne2.val ∧ F2Inv sc1 ∧
          (∀ z < s.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = s.gw.w_f2.val[z]!) ∧
          (∀ d c2', d < k21.val.toNat → d ≠ i.val.toNat ^^^ 1 →
            ¬ (0 ≤ t0.val ∧ (d : Int) = (t0 ^^^ 1#i32).val) →
            c2'.val = c.val - stepDelta d → c2' ≠ s.tl →
            (c2' = s.hd ∨ ((s.cinf.val[c2'.val.toNat]!).val &&& 128) = 0) →
            ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2') := by
        intro hhp
        obtain ⟨b, hb, hhp⟩ := bind_eq_ok hhp
        have hb_iff := gw_f2_has_spec sc c2 hF2.1 hb
        cases b with
        | true =>
          okinj hhp
          obtain ⟨z0, hz0, hz0_eq⟩ := hb_iff.mp rfl
          refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk
            have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
            subst hce; exact ⟨z0, hz0, hz0_eq⟩
          · have hd_lt : d < k2.val.toNat := by clear h1 h2 h3 h4 h5; omega
            exact hcov d c2' hd_lt h1 h2 h3 h4 h5
        | false =>
          simp only [Bool.false_eq_true, ite_false] at hhp
          obtain ⟨hFp, hgwp, hnep, hF2p, hkeepp, hnewp⟩ := gw_f2_push_spec sc c2 hc2_rng hF2 hhp
          refine ⟨hF.trans hFp, by rw [hgwp, hgw], by omega, hF2p,
            fun z hz => (hkeepp z (by omega)).trans (hkeep0 z hz),
            fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk
            have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
            subst hce; exact ⟨sc.gw.w_ne2.val, by omega, hnewp⟩
          · have hd_lt : d < k2.val.toNat := by clear h1 h2 h3 h4 h5; omega
            obtain ⟨z, hz, hze⟩ := hcov d c2' hd_lt h1 h2 h3 h4 h5
            exact ⟨z, by omega, (hkeepp z hz).trans hze⟩
      by_cases htl_eq : c2 = sc.tl
      · simp only [htl_eq, ite_true, ok.injEq] at hdo; subst hdo
        refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
        by_cases hdk : d = k2.val.toNat
        · subst hdk
          have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
          subst hce; rw [hF.tl] at htl_eq; exact absurd htl_eq h4
        · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
      · simp only [htl_eq, ite_false] at hdo
        by_cases hhd_ne : c2 != sc.hd
        · simp only [hhd_ne, ite_true] at hdo
          obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
          have hc2u : (IScalar.hcast UScalarTy.Usize c2).val = c2.val.toNat := i32_hcast_usize_val c2 hc2_rng.1
          have hb8_eq : b8 = s.cinf.val[c2.val.toNat]! := by
            have hcl : sc.cinf.val.length = 131072 := by rw [hF.cinf]; exact hcinf
            have hlt_c : (IScalar.hcast .Usize c2).val < sc.cinf.val.length := by omega
            rw [vec_index_ok sc.cinf (IScalar.hcast .Usize c2) hlt_c hb8, ← gb _ _ hlt_c, hc2u, hF.cinf]
          by_cases hblk : (b8 &&& 128#u8) != 0#u8
          · simp only [hblk, ite_true, ok.injEq] at hdo; subst hdo
            refine ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩
            by_cases hdk : d = k2.val.toNat
            · subst hdk
              exfalso
              have hce : c2' = c2 := IScalar.eq_of_val_eq (by rw [h3, hc2v])
              subst hce
              rcases h5 with h5a | h5b
              · rw [← hF.hd] at h5a; exact (bne_iff_ne.mp hhd_ne) h5a
              · apply (bne_iff_ne.mp hblk)
                rw [hb8_eq, u8_and_128_eq_zero_iff]
                exact h5b
            · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
          · simp only [hblk, ite_false] at hdo
            exact hhas_push hdo
        · simp only [hhd_ne, ite_false] at hdo
          exact hhas_push hdo
    by_cases hne_i : k2 != i ^^^ 1#i32
    · simp only [hne_i, ite_true] at hbr
      have hki : k2.val.toNat ≠ i.val.toNat ^^^ 1 := by
        intro heq
        apply bne_iff_ne.mp hne_i
        apply IScalar.eq_of_val_eq
        rw [i32_xor_one_val i hi.1 hi.2]
        omega
      by_cases ht0_ge : t0 >= 0#i32
      · simp only [ht0_ge, ite_true, lift, bind_ok] at hbr
        have ht0_0 : 0 ≤ t0.val := by clear hgw; scalar_tac
        by_cases hk2_t0 : k2 = t0 ^^^ 1#i32
        · simp only [hk2_t0, ite_true, ok.injEq] at hbr; subst hbr
          try dsimp only
          refine ⟨⟨by omega, by omega, hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩, by omega⟩
          by_cases hdk : d = k2.val.toNat
          · subst hdk; exfalso; exact h2 ⟨ht0_0, by rw [← hk2_t0]; omega⟩
          · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
        · simp only [hk2_t0, ite_false] at hbr
          have hnt0 : ¬ (0 ≤ t0.val ∧ k2.val = (t0 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
            hk2_t0 (IScalar.eq_of_val_eq he)
          obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hinner hki hnt0 hbr
          try dsimp only
          exact ⟨⟨by omega, by omega, r1, r2, r3, r4, r5, r6⟩, by omega⟩
      · simp only [ht0_ge, ite_false] at hbr
        have ht0_neg : t0.val < 0 := by clear hgw; scalar_tac
        obtain ⟨r1, r2, r3, r4, r5, r6⟩ := hinner hki (fun ⟨h0, _⟩ => by omega) hbr
        try dsimp only
        exact ⟨⟨by omega, by omega, r1, r2, r3, r4, r5, r6⟩, by omega⟩
    · simp only [hne_i, Bool.false_eq_true, ite_false, ok.injEq] at hbr; subst hbr
      have heq_i : k2 = i ^^^ 1#i32 := by by_contra hc; exact hne_i (bne_iff_ne.mpr hc)
      have hk2_i : k2.val.toNat = i.val.toNat ^^^ 1 := by
        have := congrArg IScalar.val heq_i
        rw [i32_xor_one_val i hi.1 hi.2] at this
        omega
      try dsimp only
      refine ⟨⟨by omega, by omega, hF, hgw, hnele, hF2, hkeep0, fun d c2' hd h1 h2 h3 h4 h5 => ?_⟩, by omega⟩
      by_cases hdk : d = k2.val.toNat
      · subst hdk; exact absurd hk2_i h1
      · exact hcov d c2' (by omega) h1 h2 h3 h4 h5
  · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hk2_6 : k2.val = 6 := by clear hgw; scalar_tac
    exact ⟨hF, hgw, hnele, hF2, hkeep0, fun d c2 hd => hcov d c2 (by omega)⟩

theorem gw_entry2_spec (s : Srch) (t0 t1 : Std.I32)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    (hfree_nb : ∀ c : Std.I32, 0 ≤ c.val → c.val < 131072 →
      ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 →
      ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (hinv : F2Inv s) {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entry2 s t0 t1 = ok s') :
    GwPrepFrame s s' ∧
    s'.gw = { s.gw with w_ne2 := s'.gw.w_ne2, w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy,
                        w_fz := s'.gw.w_fz, w_f2 := s'.gw.w_f2 } ∧
    F2Inv s' ∧
    (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
      ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2) := by
  unfold u2rs.gw3.Search.gw_entry2 u2rs.gw3.Search.gw_entry2_loop at hok
  refine loop_ok_decr_nat
    _
    (fun p => (6 - p.2.val).toNat)
    (fun p =>
      let sc := p.1; let i := p.2
      0 ≤ i.val ∧ i.val ≤ 6 ∧ GwPrepFrame s sc ∧
      sc.gw = { s.gw with w_ne2 := sc.gw.w_ne2, w_fx := sc.gw.w_fx, w_fy := sc.gw.w_fy,
                          w_fz := sc.gw.w_fz, w_f2 := sc.gw.w_f2 } ∧
      F2Inv sc ∧
      (∀ d k2 c c2, d < i.val.toNat → IsEntry2 s t0 t1 d k2 c c2 →
        ∃ z < sc.gw.w_ne2.val, sc.gw.w_f2.val[z]! = c2))
    (fun r =>
      GwPrepFrame s r ∧
      r.gw = { s.gw with w_ne2 := r.gw.w_ne2, w_fx := r.gw.w_fx, w_fy := r.gw.w_fy,
                         w_fz := r.gw.w_fz, w_f2 := r.gw.w_f2 } ∧
      F2Inv r ∧
      (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
        ∃ z < r.gw.w_ne2.val, r.gw.w_f2.val[z]! = c2))
    ?_ (s, 0#i32) s'
    ⟨by show (0 : Int) ≤ 0; omega, by show (0 : Int) ≤ 6; omega, GwPrepFrame.refl s, rfl, hinv, fun _ _ _ _ h => by simp at h⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hi0, hi6, hF, hgw, hF2, hcov⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gw_entry2_loop.body at hbody
  by_cases hlt : i < 6#i32
  · simp only [hlt, ite_true] at hbody
    have hi_lt : i.val < 6 := by clear hgw; scalar_tac
    obtain ⟨sc1, hbr, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hi1v : i1.val = i.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : i + 1#i32 ⦃ r => r.val = i.val + 1 ⦄) hi1 :)
    have hcheck : ¬ (0 ≤ t1.val ∧ i.val = (t1 ^^^ 1#i32).val) →
        (do
          let i3 ← Array.index_usize u2rs.cfg.DELTA (IScalar.hcast .Usize i)
          let c ← sc.tl - i3
          if c = sc.hd then
            if (c != sc.hd) = true then u2rs.gw3.Search.gw_entry2_from sc i c t0 else ok sc
          else
            let i5 ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf (IScalar.hcast .Usize c)
            if (i5 &&& 128#u8) = 0#u8 then
              if (c != sc.hd) = true then u2rs.gw3.Search.gw_entry2_from sc i c t0 else ok sc
            else ok sc) = ok sc1 →
        GwPrepFrame s sc1 ∧
        sc1.gw = { s.gw with w_ne2 := sc1.gw.w_ne2, w_fx := sc1.gw.w_fx, w_fy := sc1.gw.w_fy,
                             w_fz := sc1.gw.w_fz, w_f2 := sc1.gw.w_f2 } ∧
        F2Inv sc1 ∧
        (∀ d k2 c c2, d < i1.val.toNat → IsEntry2 s t0 t1 d k2 c c2 →
          ∃ z < sc1.gw.w_ne2.val, sc1.gw.w_f2.val[z]! = c2) := by
      intro hnt1 hdo
      have hiu : (IScalar.hcast UScalarTy.Usize i).val = i.val.toNat := i32_hcast_usize_val i hi0
      obtain ⟨dv, hdv, hdo⟩ := bind_eq_ok hdo
      obtain ⟨c, hc, hdo⟩ := bind_eq_ok hdo
      have hdv_val : dv.val = stepDelta i.val.toNat := by
        have hs := Aeneas.Std.Array.index_usize_spec u2rs.cfg.DELTA (IScalar.hcast .Usize i)
          (by rw [hiu]; simp; omega)
        rw [ok_of_spec hs hdv, ← gb _ _ (by rw [hiu]; simp; omega), hiu]
        exact cfg_DELTA_val i.val.toNat (by omega)
      have hcv : c.val = s.tl.val - stepDelta i.val.toNat := by
        have hnb := htl_nb i.val.toNat (by omega)
        have htl_eq := hF.tl
        have hsub : sc.tl.val - dv.val = s.tl.val - stepDelta i.val.toNat := by rw [htl_eq, hdv_val]
        have hs : sc.tl - dv ⦃ r => r.val = sc.tl.val - dv.val ⦄ := by
          step; omega
        rw [ok_of_spec hs hc, hsub]
      have hc_rng : 0 ≤ c.val ∧ c.val < 131072 := by rw [hcv]; exact htl_nb i.val.toNat (by omega)
      by_cases hchd : c = sc.hd
      · simp only [hchd, ite_true, bne_self_eq_false, Bool.false_eq_true, ite_false, ok.injEq] at hdo
        subst hdo
        refine ⟨hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩
        by_cases hdi : d = i.val.toNat
        · subst hdi
          have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
          subst hcc'; rw [hF.hd] at hchd; exact absurd hchd hE2.2.1
        · exact hcov d k2 c' c2' (by omega) hE2
      · simp only [hchd, ite_false] at hdo
        obtain ⟨b8, hb8, hdo⟩ := bind_eq_ok hdo
        have hcu : (IScalar.hcast UScalarTy.Usize c).val = c.val.toNat := i32_hcast_usize_val c hc_rng.1
        have hb8_eq : b8 = s.cinf.val[c.val.toNat]! := by
          have hcl : sc.cinf.val.length = 131072 := by rw [hF.cinf]; exact hcinf
          have hlt_c : (IScalar.hcast .Usize c).val < sc.cinf.val.length := by omega
          rw [vec_index_ok sc.cinf (IScalar.hcast .Usize c) hlt_c hb8, ← gb _ _ hlt_c, hcu, hF.cinf]
        by_cases hfr : (b8 &&& 128#u8) = 0#u8
        · have hne_b : (c != sc.hd) = true := bne_iff_ne.mpr hchd
          simp only [hfr, ite_true, hne_b] at hdo
          have hfr_val : ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 := by
            rw [← hb8_eq, ← u8_and_128_eq_zero_iff]; exact hfr
          have hc_nb := hfree_nb c hc_rng.1 hc_rng.2 hfr_val
          obtain ⟨hF1, hgw1, hne1, hF21, hkeep1, hfrom⟩ :=
            gw_entry2_from_spec sc i c t0 ⟨hi0, hi_lt⟩ (by rw [hF.cinf]; exact hcinf) hc_nb hF2 hdo
          refine ⟨hF.trans hF1, by rw [hgw1, hgw], hF21, fun d k2 c' c2' hd hE2 => ?_⟩
          by_cases hdi : d = i.val.toNat
          · subst hdi
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
            subst hcc'
            exact hfrom k2 c2' hE2.2.2.1 hE2.2.2.2.1 hE2.2.2.2.2.1 hE2.2.2.2.2.2.1
              (by rw [hF.tl]; exact hE2.2.2.2.2.2.2.2.2.1)
              (by rw [hF.hd, hF.cinf]; exact hE2.2.2.2.2.2.2.2.2.2)
          · obtain ⟨z, hz, hze⟩ := hcov d k2 c' c2' (by omega) hE2
            exact ⟨z, by omega, (hkeep1 z hz).trans hze⟩
        · simp only [hfr, Bool.false_eq_true, ite_false, ok.injEq] at hdo; subst hdo
          refine ⟨hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩
          by_cases hdi : d = i.val.toNat
          · subst hdi
            exfalso
            have hcc' : c' = c := IScalar.eq_of_val_eq (by rw [hE2.1.2.2.1, hcv])
            subst hcc'
            rcases hE2.1.2.2.2.2.2 with h1 | h2
            · exact hE2.2.1 h1
            · apply hfr; rw [hb8_eq, u8_and_128_eq_zero_iff]; exact h2
          · exact hcov d k2 c' c2' (by omega) hE2
    by_cases ht1_ge : t1 >= 0#i32
    · simp only [ht1_ge, ite_true, lift, bind_ok] at hbr
      have ht1_0 : 0 ≤ t1.val := by clear hgw; scalar_tac
      by_cases hi_t1 : i = t1 ^^^ 1#i32
      · simp only [hi_t1, ite_true, ok.injEq] at hbr; subst hbr
        try dsimp only
        refine ⟨⟨by omega, by omega, hF, hgw, hF2, fun d k2 c' c2' hd hE2 => ?_⟩, by omega⟩
        by_cases hdi : d = i.val.toNat
        · subst hdi; exfalso; exact hE2.1.2.1 ⟨ht1_0, by rw [← hi_t1]; omega⟩
        · exact hcov d k2 c' c2' (by omega) hE2
      · simp only [hi_t1, ite_false] at hbr
        have hnt1 : ¬ (0 ≤ t1.val ∧ i.val = (t1 ^^^ 1#i32).val) := fun ⟨_, he⟩ =>
          hi_t1 (IScalar.eq_of_val_eq he)
        obtain ⟨r1, r2, r3, r4⟩ := hcheck hnt1 hbr
        try dsimp only
        exact ⟨⟨by omega, by omega, r1, r2, r3, r4⟩, by omega⟩
    · simp only [ht1_ge, ite_false] at hbr
      try simp only [lift, bind_ok] at hbr
      have ht1_neg : t1.val < 0 := by clear hgw; scalar_tac
      obtain ⟨r1, r2, r3, r4⟩ := hcheck (fun ⟨h0, _⟩ => by omega) hbr
      try dsimp only
      exact ⟨⟨by omega, by omega, r1, r2, r3, r4⟩, by omega⟩
  · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hi_6 : i.val = 6 := by clear hgw; scalar_tac
    exact ⟨hF, hgw, hF2, fun d k2 c c2 hE2 => hcov d k2 c c2 (by have := hE2.1.1; omega) hE2⟩

theorem pad_lanes_spec :
    ∀ n (s : Srch) (z : Std.Usize) (x0 y0 z0 : Std.I16) {s' : Srch},
      32 - z.val ≤ n → z.val ≤ 32 →
      u2rs.gw3.Search.pad_lanes s z x0 y0 z0 = ok s' →
      GwPrepFrame s s' ∧
      s'.gw = { s.gw with w_fx := s'.gw.w_fx, w_fy := s'.gw.w_fy, w_fz := s'.gw.w_fz } ∧
      (∀ t < z.val,
        (s'.gw.w_fx.val[t / 16]!).val[t % 16]! = (s.gw.w_fx.val[t / 16]!).val[t % 16]! ∧
        (s'.gw.w_fy.val[t / 16]!).val[t % 16]! = (s.gw.w_fy.val[t / 16]!).val[t % 16]! ∧
        (s'.gw.w_fz.val[t / 16]!).val[t % 16]! = (s.gw.w_fz.val[t / 16]!).val[t % 16]!) ∧
      (∀ t, z.val ≤ t → t < 32 →
        (s'.gw.w_fx.val[t / 16]!).val[t % 16]! = x0 ∧
        (s'.gw.w_fy.val[t / 16]!).val[t % 16]! = y0 ∧
        (s'.gw.w_fz.val[t / 16]!).val[t % 16]! = z0) := by
  intro n
  induction n with
  | zero =>
    intro s z x0 y0 z0 s' hn hz hok
    have hz32 : z.val = 32 := by omega
    rw [u2rs.gw3.Search.pad_lanes] at hok
    have hge : ¬ (z < 32#usize) := by scalar_tac
    simp only [hge, Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
    exact ⟨GwPrepFrame.refl s, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩
  | succ n ih =>
    intro s z x0 y0 z0 s' hn hz hok
    rw [u2rs.gw3.Search.pad_lanes] at hok
    by_cases hlt : z < 32#usize
    · simp only [hlt, ite_true] at hok
      have hzlt : z.val < 32 := by scalar_tac
      obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
      try simp only [lift, bind_ok] at hok
      obtain ⟨⟨a, fb1⟩, hfb1, hok⟩ := bind_eq_ok hok
      obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨a2, fb2⟩, hfb2, hok⟩ := bind_eq_ok hok
      obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨a4, fb3⟩, hfb3, hok⟩ := bind_eq_ok hok
      obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      have hiv : i.val = z.val / 16 := usize_shr_4_eq_ok z i hzlt hi
      have hmod : (z &&& 15#usize).val = z.val % 16 := usize_and_15_val z
      have hi4v : i4.val = z.val + 1 := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : z + 1#usize ⦃ r => r.val = z.val + 1 ⦄) hi4 :)
      have hfb1p : a = s.gw.w_fx.val[i.val]! ∧ fb1 a1 = s.gw.w_fx.set i a1 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fx i (by simp; omega)
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb1
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], congrFun h2 a1⟩
      have hfb2p : a2 = s.gw.w_fy.val[i.val]! ∧ fb2 a3 = s.gw.w_fy.set i a3 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fy i (by simp; omega)
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb2
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], congrFun h2 a3⟩
      have hfb3p : a4 = s.gw.w_fz.val[i.val]! ∧ fb3 a5 = s.gw.w_fz.set i a5 := by
        have hs := Aeneas.Std.Array.index_mut_usize_spec s.gw.w_fz i (by simp; omega)
        obtain ⟨h1, h2⟩ := ok_of_spec hs hfb3
        exact ⟨by rw [h1, ← gb _ _ (by simp; omega)], congrFun h2 a5⟩
      have ha1e : a1 = a.set (z &&& 15#usize) x0 :=
        array_update_ok a (z &&& 15#usize) x0 (show (z &&& 15#usize).val < 16 by rw [hmod]; omega) ha1
      have ha3e : a3 = a2.set (z &&& 15#usize) y0 :=
        array_update_ok a2 (z &&& 15#usize) y0 (show (z &&& 15#usize).val < 16 by rw [hmod]; omega) ha3
      have ha5e : a5 = a4.set (z &&& 15#usize) z0 :=
        array_update_ok a4 (z &&& 15#usize) z0 (show (z &&& 15#usize).val < 16 by rw [hmod]; omega) ha5
      let s1 : Srch := { s with gw := { s.gw with w_fx := fb1 a1, w_fy := fb2 a3, w_fz := fb3 a5 } }
      obtain ⟨hF1, hgw1, hkeep1, hpad1⟩ := ih s1 i4 x0 y0 z0 (by omega) (by omega) hok
      have hF0 : GwPrepFrame s s1 :=
        ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
         rfl, rfl, rfl, rfl, rfl, rfl⟩
      have hs1_cell : ∀ t < 32,
          ((s1.gw.w_fx.val[t / 16]!).val[t % 16]! = if t = z.val then x0 else (s.gw.w_fx.val[t / 16]!).val[t % 16]!) ∧
          ((s1.gw.w_fy.val[t / 16]!).val[t % 16]! = if t = z.val then y0 else (s.gw.w_fy.val[t / 16]!).val[t % 16]!) ∧
          ((s1.gw.w_fz.val[t / 16]!).val[t % 16]! = if t = z.val then z0 else (s.gw.w_fz.val[t / 16]!).val[t % 16]!) := by
        intro t ht
        dsimp only [s1]
        rw [hfb1p.2, hfb2p.2, hfb3p.2, Std.Array.set_val_eq, Std.Array.set_val_eq, Std.Array.set_val_eq,
          gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), gsetv _ _ _ _ (by simp; omega), hiv]
        by_cases htz : t = z.val
        · subst htz
          simp only [if_true, ha1e, ha3e, ha5e, Std.Array.set_val_eq, hmod]
          rw [gs_self _ _ _ (by rw [a.property]; show z.val % 16 < 16; omega),
            gs_self _ _ _ (by rw [a2.property]; show z.val % 16 < 16; omega),
            gs_self _ _ _ (by rw [a4.property]; show z.val % 16 < 16; omega)]
          exact ⟨rfl, rfl, rfl⟩
        · simp only [if_neg htz]
          by_cases hdiv : t / 16 = z.val / 16
          · have hneq : t % 16 ≠ z.val % 16 := by omega
            simp only [if_pos hdiv, ha1e, ha3e, ha5e, Std.Array.set_val_eq, hmod]
            rw [gs_ne _ _ _ _ hneq, gs_ne _ _ _ _ hneq, gs_ne _ _ _ _ hneq,
              hfb1p.1, hfb2p.1, hfb3p.1, hiv, ← hdiv]
            exact ⟨rfl, rfl, rfl⟩
          · simp only [if_neg hdiv, and_self]
      refine ⟨hF0.trans hF1, by rw [hgw1], fun t ht => ?_, fun t h1 h2 => ?_⟩
      · obtain ⟨k1, k2, k3⟩ := hkeep1 t (by omega)
        obtain ⟨c1, c2, c3⟩ := hs1_cell t (by omega)
        rw [k1, k2, k3, c1, c2, c3, if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact ⟨rfl, rfl, rfl⟩
      · by_cases htz : t = z.val
        · subst htz
          obtain ⟨k1, k2, k3⟩ := hkeep1 z.val (by omega)
          obtain ⟨c1, c2, c3⟩ := hs1_cell z.val hzlt
          rw [k1, k2, k3, c1, c2, c3, if_pos rfl, if_pos rfl, if_pos rfl]
          exact ⟨rfl, rfl, rfl⟩
        · exact hpad1 t (by omega) h2
    · simp only [hlt, Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
      have hz32 : z.val = 32 := by scalar_tac
      exact ⟨GwPrepFrame.refl s, rfl, fun _ _ => ⟨rfl, rfl, rfl⟩, fun _ h1 h2 => by omega⟩

/-- Goal 3 (`gw_entries_spec`): whenever a valid entry-1 cell exists (e.g. `q_{r1-1}` from D1),
`gw_entries` returns `dead = false`, populates `w_ex/y/z[0..w_ne)` (with `1000` padding),
populates `w_f2[0..w_ne2)` and `w_fx/y/z` (with lane-0 padding up to 32) containing every valid
entry-2 cell (e.g. `q_{r1-2}` when `r1 ≥ 2`), and preserves `GwPrepFrame` (and hence `CinfClean`). -/
theorem gw_entries_spec (s : Srch)
    (hlt_spec : LtSpec)
    (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ maxN%)
    (hcinf : s.cinf.val.length = 131072)
    (htl_nb : ∀ k < 6, 0 ≤ s.tl.val - stepDelta k ∧ s.tl.val - stepDelta k < 131072)
    (hfree_nb : ∀ c : Std.I32, 0 ≤ c.val → c.val < 131072 →
      ((s.cinf.val[c.val.toNat]!).val &&& 128) = 0 →
      ∀ k < 6, 0 ≤ c.val - stepDelta k ∧ c.val - stepDelta k < 131072)
    (h_ent1 : ∀ t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) →
      ∃ d c, IsEntry1 s t1 d c)
    {dead : Bool} {s' : Srch}
    (hok : u2rs.gw3.Search.gw_entries s = ok (dead, s')) :
    dead = false ∧
    GwPrepFrame s s' ∧
    1 ≤ s'.gw.w_ne.val ∧ s'.gw.w_ne.val ≤ 6 ∧
    s'.gw.w_ne2.val ≤ 30 ∧
    (∃ t0 t1 : Std.I32,
      t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) ∧
      t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) ∧
      (∀ d c, IsEntry1 s t1 d c → ∃ idx < s'.gw.w_ne.val,
        (s'.gw.w_ex.val[idx]!).val = L42.cx c.val.toNat ∧
        (s'.gw.w_ey.val[idx]!).val = L42.cy c.val.toNat ∧
        (s'.gw.w_ez.val[idx]!).val = L42.cz c.val.toNat) ∧
      (∀ idx, s'.gw.w_ne.val ≤ idx → idx < 16 → (s'.gw.w_ex.val[idx]!).val = 1000 ∧
        (s'.gw.w_ey.val[idx]!).val = 1000 ∧ (s'.gw.w_ez.val[idx]!).val = 1000) ∧
      (∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 →
        ∃ z < s'.gw.w_ne2.val, s'.gw.w_f2.val[z]! = c2 ∧
          ((s'.gw.w_fx.val[z / 16]!).val[z % 16]!).val = L42.cx c2.val.toNat ∧
          ((s'.gw.w_fy.val[z / 16]!).val[z % 16]!).val = L42.cy c2.val.toNat ∧
          ((s'.gw.w_fz.val[z / 16]!).val[z % 16]!).val = L42.cz c2.val.toNat) ∧
      (0 < s'.gw.w_ne2.val → ∀ z, s'.gw.w_ne2.val ≤ z → z < 32 →
        (s'.gw.w_fx.val[z / 16]!).val[z % 16]! = (s'.gw.w_fx.val[0]!).val[0]! ∧
        (s'.gw.w_fy.val[z / 16]!).val[z % 16]! = (s'.gw.w_fy.val[0]!).val[0]! ∧
        (s'.gw.w_fz.val[z / 16]!).val[z % 16]! = (s'.gw.w_fz.val[0]!).val[0]!)) := by
  unfold u2rs.gw3.Search.gw_entries at hok
  obtain ⟨t1, ht1, hok⟩ := bind_eq_ok hok
  have ht1_val : t1.val = (if 2 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val + 1).toNat]!).val else -1) := by
    by_cases hnt2 : s.nt >= 2#i32
    · simp only [hnt2, ite_true] at ht1
      have h2 : 2 ≤ s.nt.val := by scalar_tac
      obtain ⟨i, hi, ht1⟩ := bind_eq_ok ht1
      obtain ⟨i1, hi1, ht1⟩ := bind_eq_ok ht1
      have hiv : i.val = -s.nt.val := (ok_of_spec (by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all) : -. s.nt ⦃ r => r.val = -s.nt.val ⦄) hi :)
      have hi1v : i1.val = -s.nt.val + 1 := by
        have hs : i + 1#i32 ⦃ r => r.val = i.val + 1 ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs hi1, hiv]
      have hlt := ok_of_spec (hlt_spec s i1 (by omega) (by omega)) ht1
      rw [if_pos h2, hlt, show (60 + i1.val).toNat = (60 - s.nt.val + 1).toNat by omega]
    · simp only [hnt2, Bool.false_eq_true, ite_false, ok.injEq] at ht1; subst ht1
      have hlt2 : ¬ (2 ≤ s.nt.val) := by scalar_tac
      rw [if_neg hlt2]; decide
  obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
  obtain ⟨hF1, hgw1, hne1_6, hent1, hpad1⟩ := gw_entry1_spec s t1 hcinf htl_nb hs1
  obtain ⟨d0, c0, hE0⟩ := h_ent1 t1 ht1_val
  obtain ⟨idx0, hidx0, -⟩ := hent1 d0 c0 hE0
  have hne1_pos : 1 ≤ s1.gw.w_ne.val := by omega
  have hne1_nz : ¬ (s1.gw.w_ne = 0#usize) := fun h0 => by
    have : s1.gw.w_ne.val = 0 := by rw [h0]; rfl
    omega
  try simp only [hne1_nz, ite_false] at hok
  obtain ⟨t0, ht0, hok⟩ := bind_eq_ok hok
  have ht0_val : t0.val = (if 1 ≤ s.nt.val then (s.lb.val[(60 - s.nt.val).toNat]!).val else -1) := by
    by_cases hnt1 : s1.nt >= 1#i32
    · simp only [hnt1, ite_true] at ht0
      have h1 : 1 ≤ s.nt.val := by
        have h1' : 1 ≤ s1.nt.val := by clear hgw1; scalar_tac
        rw [hF1.nt] at h1'; exact h1'
      obtain ⟨i, hi, ht0⟩ := bind_eq_ok ht0
      have hiv : i.val = -s.nt.val := by
        have hnt_eq := hF1.nt
        have hnt_b : 0 ≤ s1.nt.val ∧ s1.nt.val ≤ maxN% := by rw [hnt_eq]; exact hnt
        have hs : -. s1.nt ⦃ r => r.val = -s1.nt.val ⦄ := by step; omega
        rw [ok_of_spec hs hi, hnt_eq]
      have hlt := ok_of_spec (hlt_spec s1 i (by omega) (by omega)) ht0
      rw [if_pos h1, hlt, hF1.lb, show (60 + i.val).toNat = (60 - s.nt.val).toNat by omega]
    · simp only [hnt1, ite_false, ok.injEq] at ht0; subst ht0
      have hlt1 : ¬ (1 ≤ s.nt.val) := by
        have h1' : ¬ (1 ≤ s1.nt.val) := by clear hgw1; scalar_tac
        rw [hF1.nt] at h1'; exact h1'
      rw [if_neg hlt1]; decide
  obtain ⟨s2, hs2, hok⟩ := bind_eq_ok hok
  let s1' : Srch := { s1 with gw := { s1.gw with w_ne2 := 0#usize } }
  have hF1' : GwPrepFrame s s1' :=
    hF1.trans ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hinv0 : F2Inv s1' := ⟨by show (0 : Nat) ≤ 30; omega, fun _ h => by simp [s1'] at h⟩
  obtain ⟨hF2, hgw2, hF2_2, hent2⟩ := gw_entry2_spec s1' t0 t1
    (by rw [hF1'.cinf]; exact hcinf) (by rw [hF1'.tl]; exact htl_nb)
    (by rw [hF1'.cinf]; exact hfree_nb) hinv0 hs2
  have hF12 : GwPrepFrame s s2 := hF1'.trans hF2
  have hne_eq2 : s2.gw.w_ne = s1.gw.w_ne ∧ s2.gw.w_ex = s1.gw.w_ex ∧
      s2.gw.w_ey = s1.gw.w_ey ∧ s2.gw.w_ez = s1.gw.w_ez := by
    rw [hgw2]; exact ⟨rfl, rfl, rfl, rfl⟩
  have hE2_lift : ∀ i k2 c c2, IsEntry2 s t0 t1 i k2 c c2 → IsEntry2 s1' t0 t1 i k2 c c2 := by
    intro i k2 c c2 hE
    unfold IsEntry2 IsEntry1 at hE ⊢
    rw [hF1'.hd, hF1'.tl, hF1'.cinf]; exact hE
  by_cases hne2_pos : s2.gw.w_ne2 > 0#usize
  · simp only [hne2_pos, ite_true] at hok
    have hne2_gt : 0 < s2.gw.w_ne2.val := by clear hgw1 hgw2; scalar_tac
    obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
    obtain ⟨x0, hx0, hok⟩ := bind_eq_ok hok
    obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
    obtain ⟨y0, hy0, hok⟩ := bind_eq_ok hok
    obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
    obtain ⟨z0, hz0, hok⟩ := bind_eq_ok hok
    obtain ⟨s3, hpad, hok⟩ := bind_eq_ok hok
    simp only [ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hdead_f, hs3_eq⟩ := hok
    subst hdead_f hs3_eq
    have hx0e : x0 = (s2.gw.w_fx.val[0]!).val[0]! := by
      have hae : a = s2.gw.w_fx.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fx 0#usize ⦃ r => r = s2.gw.w_fx.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha, ← gb _ _ (by simp)]
      have hs : Array.index_usize a 0#usize ⦃ r => r = a.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hx0, ← gb _ _ (by simp), hae]
    have hy0e : y0 = (s2.gw.w_fy.val[0]!).val[0]! := by
      have hae : a1 = s2.gw.w_fy.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fy 0#usize ⦃ r => r = s2.gw.w_fy.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha1, ← gb _ _ (by simp)]
      have hs : Array.index_usize a1 0#usize ⦃ r => r = a1.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hy0, ← gb _ _ (by simp), hae]
    have hz0e : z0 = (s2.gw.w_fz.val[0]!).val[0]! := by
      have hae : a2 = s2.gw.w_fz.val[0]! := by
        have hs : Array.index_usize s2.gw.w_fz 0#usize ⦃ r => r = s2.gw.w_fz.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
        rw [ok_of_spec hs ha2, ← gb _ _ (by simp)]
      have hs : Array.index_usize a2 0#usize ⦃ r => r = a2.val[0]'(by simp) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hz0, ← gb _ _ (by simp), hae]
    obtain ⟨hF3, hgw3, hkeep3, hpad3⟩ := pad_lanes_spec (32 - s2.gw.w_ne2.val) s2 s2.gw.w_ne2 x0 y0 z0
      (le_refl _) (by have := hF2_2.1; omega) hpad
    have hne_eq3 : s3.gw.w_ne = s1.gw.w_ne ∧ s3.gw.w_ex = s1.gw.w_ex ∧
        s3.gw.w_ey = s1.gw.w_ey ∧ s3.gw.w_ez = s1.gw.w_ez ∧
        s3.gw.w_ne2 = s2.gw.w_ne2 ∧ s3.gw.w_f2 = s2.gw.w_f2 := by
      rw [hgw3]; exact ⟨hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2, rfl, rfl⟩
    refine ⟨rfl, hF12.trans hF3, by rw [hne_eq3.1]; exact hne1_pos,
      by rw [hne_eq3.1]; exact hne1_6, by rw [hne_eq3.2.2.2.2.1]; exact hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, ?_⟩
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hent1
    · rw [hne_eq3.1, hne_eq3.2.1, hne_eq3.2.2.1, hne_eq3.2.2.2.1]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, hzf2⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      obtain ⟨_, _, hfx, hfy, hfz⟩ := hF2_2.2 z hz
      obtain ⟨k1, k2', k3⟩ := hkeep3 z hz
      refine ⟨z, by rw [hne_eq3.2.2.2.2.1]; exact hz, by rw [hne_eq3.2.2.2.2.2]; exact hzf2,
        by rw [k1, hfx, hzf2], by rw [k2', hfy, hzf2], by rw [k3, hfz, hzf2]⟩
    · intro _ z hz1 hz2
      rw [hne_eq3.2.2.2.2.1] at hz1
      obtain ⟨p1, p2, p3⟩ := hpad3 z hz1 hz2
      obtain ⟨k01, k02, k03⟩ := hkeep3 0 hne2_gt
      simp only [Nat.zero_div, Nat.zero_mod] at k01 k02 k03
      rw [p1, p2, p3, k01, k02, k03, hx0e, hy0e, hz0e]
      exact ⟨rfl, rfl, rfl⟩
  · simp only [hne2_pos, ite_false, ok.injEq, Prod.mk.injEq] at hok
    obtain ⟨hdead_f, hs2_eq⟩ := hok
    subst hdead_f hs2_eq
    have hne2_0 : s2.gw.w_ne2.val = 0 := by
      have : ¬ (s2.gw.w_ne2.val > 0) := by exact hne2_pos
      omega
    refine ⟨rfl, hF12, by rw [hne_eq2.1]; exact hne1_pos,
      by rw [hne_eq2.1]; exact hne1_6, hF2_2.1,
      t0, t1, ht1_val, ht0_val, ?_, ?_, ?_, fun h => by omega⟩
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hent1
    · rw [hne_eq2.1, hne_eq2.2.1, hne_eq2.2.2.1, hne_eq2.2.2.2]; exact hpad1
    · intro i k2 c c2 hE2
      obtain ⟨z, hz, _⟩ := hent2 i k2 c c2 (hE2_lift i k2 c c2 hE2)
      omega

end U2rs.WalkTablesPrep
