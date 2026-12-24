import U2rs.Proofs.Lib.Node
/-! # `-lib`, leaf form: `lib_leaf_ok` accepts a representative word -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP

namespace U2rs.Lib

/-- the Rust state `s` holds the finished word `w`: letters in `dirs`, vertices in `pos`, every vertex occupied -/
structure LibLeaf (s : Srch) (w : List Nat) : Prop where
  hn : s.c.n.val = w.length
  dirs : ∀ k < w.length, (s.dirs.val[k]!).val = (dir w k : Int)
  pos : ∀ k < w.length, (s.pos.val[k]!).val = (Pv w k : Int)
  occ_len : s.occ.val.length = 131072
  occ : ∀ p < w.length, (s.occ.val[Pv w p]!).val ≠ 0

/-- an entry for the arc at `i` does not have all its cells free -/
theorem lib_free_spec {w : List Nat} {s : Srch} (hw : LibWord w) (hL : LibLeaf s w) (base : Std.I32)
    (i : Std.Usize) (i0 : Nat) (hi0 : i0 < w.length) (hbase : base.val = (Pv w i0 : Int))
    (e : List Nat × List V3) (he : EntryAt i.val e) (hi : i.val < 232)
    (harc : e.1 = (rotN i0 w).take e.1.length) :
    u2rs.search.Search.lib_free s base i ⦃ b => b = false ⦄ := by
  have hncl : i.val < u2rs.libtab.LIB_NC.val.length := by simp; omega
  obtain ⟨k0, hk0, p0, hp0, hcell0⟩ := lib_witness hw hi0 he.mem harc he.box
  have hcells : ∀ k < e.2.length, 0 ≤ base.val + off (e.2[k]!) ∧ base.val + off (e.2[k]!) < 131072 := by
    intro k hk
    have hm : e.2[k]! ∈ e.2 := by simp [hk]
    rw [hbase]; exact cell_range hw (Nat.le_of_lt hi0) _ (he.box _ hm)
  have h4 := he.nc4
  unfold u2rs.search.Search.lib_free
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (e.2.length : Int) := by rw [hi1, ← he.nc, gb _ _ hncl]
  step as ⟨nc, hnc⟩
  have hncv : nc.val = e.2.length := by
    have := hcast_usize i1 (by omega)
    scalar_tac
  unfold u2rs.search.Search.lib_free_loop
  apply loop.spec_decr_nat (fun p => nc.val - p.2.val)
    (fun p => p.2.val ≤ nc.val ∧ (p.1 = true → ∀ k < p.2.val,
      (s.occ.val[(base.val + off (e.2[k]!)).toNat]!).val = 0))
  swap
  · exact ⟨by simp, fun _ k hk => by simp at hk⟩
  rintro ⟨free, k⟩ ⟨hk, hinv⟩
  dsimp only at hk hinv ⊢
  -- at the end, `free` is false: the witness cell is occupied
  have done_ : (free = true → nc.val ≤ k.val) → free = false := by
    intro h
    cases free
    · rfl
    have h0 := hinv rfl k0 (by have := h rfl; omega)
    rw [hbase, hcell0, Int.toNat_natCast] at h0
    exact absurd h0 (hL.occ p0 hp0)
  unfold u2rs.search.Search.lib_free_loop.body
  by_cases hlt : k < nc
  swap
  · simp only [hlt, ite_false, WP.spec_ok]
    refine done_ fun _ => ?_
    have : ¬ k.val < nc.val := by scalar_tac
    omega
  simp only [hlt, ite_true]
  have hk' : k.val < nc.val := by scalar_tac
  cases free
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
  simp only [ite_true]
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  have h13 : i13.val = 4 * i.val + k.val := by scalar_tac
  have h13l : i13.val < u2rs.libtab.LIB_C.val.length := by simp; omega
  step as ⟨i14, hi14⟩
  have h14 : i14.val = off (e.2[k.val]!) := by
    rw [← he.cell k.val (by omega), hi14, ← h13, gb _ _ h13l]
  have hr := hcells k.val (by omega)
  step as ⟨s2, hs2⟩
  have hs2v : s2.val = base.val + off (e.2[k.val]!) := by omega
  have hs2r : 0 ≤ s2.val ∧ s2.val < 131072 := by rw [hs2v]; exact hr
  refine WP.spec_bind (occupied_spec _ s2 hs2r hL.occ_len) ?_
  intro b hb
  by_cases hocc : (s.occ.val[s2.val.toNat]!).val ≠ 0
  · have : b = true := by rw [hb]; exact decide_eq_true hocc
    simp only [this, ite_true, bind_ok]
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val + 1 := by rw [hk1]
    have hle : k1.val ≤ nc.val := by omega
    exact ⟨hle, fun h => by simp at h, by omega⟩
  · have : b = false := by rw [hb]; exact decide_eq_false hocc
    simp only [this, Bool.false_eq_true, ite_false, bind_ok]
    step as ⟨k1, hk1⟩
    have hk1v : k1.val = k.val + 1 := by rw [hk1]
    have hle : k1.val ≤ nc.val := by omega
    refine ⟨hle, fun _ k' hk'' => ?_, by omega⟩
    by_cases h : k' = k.val
    · subst h
      rw [← hs2v]
      simpa using hocc
    · exact hinv rfl k' (by omega)

/-- no entry with the key of the arc at `i0` is violated -/
theorem lib_bad_from_spec {w : List Nat} {s : Srch} (hw : LibWord w) (hL : LibLeaf s w) (base key : Std.I32)
    (i0 m : Nat) (hi0 : i0 < w.length) (hbase : base.val = (Pv w i0 : Int)) (hm : m ≤ 6)
    (hkey : key.val = (m * 46656 + codeL (arc w i0 m) : Nat)) :
    ∀ (j : Nat) (i : Std.Usize), 232 - i.val = j →
      u2rs.search.Search.lib_bad_from s i key base ⦃ b => b = false ⦄ := by
  intro j
  induction j with
  | zero =>
    intro i hi
    rw [u2rs.search.Search.lib_bad_from]
    have : i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_true, WP.spec_ok]
  | succ j ih =>
    intro i hi
    rw [u2rs.search.Search.lib_bad_from]
    have hil : i.val < 232 := by omega
    have : ¬ i ≥ u2rs.libtab.LIB_N := by have := lib_N; scalar_tac
    simp only [this, ite_false]
    have hkl : i.val < u2rs.libtab.LIB_KEY.val.length := by simp; omega
    step as ⟨i1, hi1⟩
    by_cases hk : i1 != key
    · simp only [hk, ite_true, WP.spec_ok]
    simp only [hk, Bool.false_eq_true, ite_false]
    have hk' : i1 = key := Std.IScalar.eq_of_val_eq (by simpa using hk)
    obtain ⟨e, he⟩ := lib_table_match i.val hil
    have hea : e.1 = arc w i0 m := by
      refine he.arc_eq _ (arc_small hw _ _) (by simpa using hm) ?_
      rw [gb _ _ hkl, ← hi1, hk', hkey]; simp
    have harc : e.1 = (rotN i0 w).take e.1.length := by
      rw [hea, length_arc]; exact arc_take w i0 m (by have := hw.len8; omega)
    refine WP.spec_bind (lib_free_spec hw hL base i i0 hi0 hbase e he hil harc) ?_
    intro b hb
    simp only [hb, Bool.false_eq_true, ite_false]
    step as ⟨i2, hi2⟩
    have h2 : i2.val = i.val + 1 := by rw [hi2]
    exact ih i2 (by omega)
/-- no arc of the word that starts at letter `i` is violated -/
theorem lib_bad_at_spec {w : List Nat} {s : Srch} (hw : LibWord w) (hL : LibLeaf s w) (i : Std.Usize)
    (hi : i.val < w.length) : u2rs.search.Search.lib_bad_at s i ⦃ b => b = false ⦄ := by
  have h50 := hw.lenMax
  have h8 := hw.len8
  unfold u2rs.search.Search.lib_bad_at
  have hn := hL.hn
  step as ⟨n, hn0⟩
  have hnv : n.val = w.length := by
    have := hcast_usize s.c.n (by omega)
    scalar_tac
  unfold u2rs.search.Search.lib_bad_at_loop
  apply loop.spec_decr_nat (fun p => 7 - p.2.2.val.toNat)
    (fun p => ∃ m : Nat, p.2.2.val = (m : Int) ∧ 1 ≤ m ∧ m ≤ 7 ∧ p.2.1 = false ∧
      p.1.val = (codeL (arc w i.val (m - 1)) : Int))
  swap
  · exact ⟨1, by simp, by omega, by omega, rfl, by simp [arc, codeL]⟩
  rintro ⟨code, bad, m⟩ ⟨mm, hmm, h1, h7, hbad, hcode⟩
  dsimp only at hmm hbad hcode ⊢
  subst hbad
  unfold u2rs.search.Search.lib_bad_at_loop.body
  by_cases hm6 : m ≤ u2rs.libtab.LIB_MAXM
  swap
  · simp only [hm6, ite_false, WP.spec_ok]
  simp only [hm6, ite_true, Bool.false_eq_true, ite_false]
  have hm6' : mm ≤ 6 := by
    have h : m.val ≤ u2rs.libtab.LIB_MAXM.val := hm6
    rw [lib_MAXM] at h; omega
  have hsub : mm - 1 + 1 = mm := by omega
  have hcd : codeL (arc w i.val (mm - 1)) < 7776 := by
    have h := codeL_lt _ (arc_small hw i.val (mm - 1))
    rw [length_arc] at h
    have : 6 ^ (mm - 1) ≤ 6 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    exact Nat.lt_of_lt_of_le h (by simpa using this)
  have c1 : (1#i32 : Std.I32).val = 1 := by simp
  have c1u : (1#usize : Std.Usize).val = 1 := by simp
  step as ⟨i28, hi28⟩
  have h28 : i28.val = (codeL (arc w i.val (mm - 1)) : Int) * 6 := by rw [hi28, hcode]
  step as ⟨i29, hi29⟩
  have h29 : i29.val = mm := by
    have := hcast_usize m (by omega)
    scalar_tac
  step as ⟨i30, hi30⟩
  step as ⟨i31, hi31⟩
  have h31 : i31.val = i.val + (mm - 1) := by omega
  step as ⟨i32, hi32⟩
  have h32 : i32.val = (i.val + (mm - 1)) % w.length := by rw [hi32, h31, hnv]
  have h32l : i32.val < w.length := by rw [h32]; exact Nat.mod_lt _ (by omega)
  have h32d : i32.val < s.dirs.val.length := by simp; omega
  step as ⟨i33, hi33⟩
  have h33 : i33.val = (dir w i32.val : Int) := by
    rw [← hL.dirs i32.val h32l, hi33, gb _ _ h32d]
  have hd6 : dir w i32.val < 6 := dir_lt hw.surv.1.2.1 _
  step as ⟨code1, hcode1⟩
  have hc1v : code1.val = (codeL (arc w i.val mm) : Int) := by
    have harc : arc w i.val mm = arc w i.val (mm - 1) ++ [dir w i32.val] := by
      have := arc_snoc w i.val (mm - 1)
      rw [hsub] at this
      rw [this, h32]
    rw [harc, codeL_append]; push_cast; omega
  have hc6 : codeL (arc w i.val mm) < 46656 := by
    have h := codeL_lt _ (arc_small hw i.val mm)
    rw [length_arc] at h
    have : 6 ^ mm ≤ 6 ^ 6 := Nat.pow_le_pow_right (by omega) hm6'
    exact Nat.lt_of_lt_of_le h (by simpa using this)
  have next : ∀ (m1 : Std.I32) (b : Bool), b = false → m1.val = m.val + 1 →
      (∃ m' : Nat, m1.val = (m' : Int) ∧ 1 ≤ m' ∧ m' ≤ 7 ∧ b = false ∧
        code1.val = (codeL (arc w i.val (m' - 1)) : Int)) ∧ 7 - m1.val.toNat < 7 - m.val.toNat := by
    intro m1 b hb hm1
    refine ⟨⟨mm + 1, by push_cast; omega, by omega, by omega, hb, ?_⟩, by omega⟩
    rw [Nat.add_sub_cancel]; exact hc1v
  by_cases h3 : m ≥ 3#i32
  swap
  · simp only [h3, ite_false, bind_ok]
    step as ⟨m1, hm1⟩
    obtain ⟨⟨m', a, b', c, _, d⟩, e⟩ := next m1 false rfl (by rw [hm1])
    exact ⟨⟨m', a, b', c, d⟩, e⟩
  simp only [h3, ite_true, Std.bind_assoc]
  have h3' : 3 ≤ mm := by
    have : (3#i32 : Std.I32).val ≤ m.val := h3
    have c3 : (3#i32 : Std.I32).val = 3 := by simp
    omega
  step as ⟨i34, hi34⟩
  have h34 : i34.val = (mm : Int) * 46656 := by rw [hi34, hmm]
  step as ⟨key, hkey⟩
  have hkeyv : key.val = (mm * 46656 + codeL (arc w i.val mm) : Nat) := by push_cast; omega
  refine WP.spec_bind (lib_find_spec key) ?_
  intro i35 _
  have hpl : i.val < s.pos.val.length := by simp; omega
  step as ⟨i36, hi36⟩
  have h36 : i36.val = (Pv w i.val : Int) := by rw [← hL.pos i.val hi, hi36, gb _ _ hpl]
  refine WP.spec_bind (lib_bad_from_spec hw ?_ i36 key i.val mm hi h36 hm6' hkeyv _ i35 rfl) ?_
  · exact ⟨hL.hn, hL.dirs, hL.pos, hL.occ_len, hL.occ⟩
  intro b hb
  step as ⟨m1, hm1⟩
  obtain ⟨⟨m', a, b', c, d0, d⟩, e⟩ := next m1 b hb (by rw [hm1])
  exact ⟨⟨m', a, b', c, d0, d⟩, e⟩

/-- **`-lib`, leaf form.** `lib_leaf_ok` accepts the finished representative word. -/
theorem lib_leaf_ok_spec {w : List Nat} {s : Srch} (hw : LibWord w) (hL : LibLeaf s w) :
    u2rs.search.Search.lib_leaf_ok s ⦃ b => b = true ⦄ := by
  have h50 := hw.lenMax
  have h8 := hw.len8
  have hn := hL.hn
  unfold u2rs.search.Search.lib_leaf_ok
  step as ⟨n, hn0⟩
  have hnv : n.val = w.length := by
    have := hcast_usize s.c.n (by omega)
    scalar_tac
  by_cases hc : s.c.lib = true
  swap
  · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
  simp only [hc, ite_true]
  unfold u2rs.search.Search.lib_leaf_ok_loop
  apply loop.spec_decr_nat (fun p => n.val - p.2.val) (fun p => p.1 = true ∧ p.2.val ≤ n.val)
  swap
  · exact ⟨rfl, by simp⟩
  rintro ⟨ok1, k⟩ ⟨hok, hk⟩
  dsimp only at hok hk ⊢
  subst hok
  unfold u2rs.search.Search.lib_leaf_ok_loop.body
  by_cases hlt : k < n
  swap
  · simp only [hlt, ite_false, WP.spec_ok]
  simp only [hlt, ite_true]
  have hk' : k.val < n.val := by scalar_tac
  refine WP.spec_bind (lib_bad_at_spec hw ?_ k (by omega)) ?_
  · exact ⟨hL.hn, hL.dirs, hL.pos, hL.occ_len, hL.occ⟩
  intro b hb
  simp only [hb, Bool.false_eq_true, ite_false, bind_ok]
  step as ⟨k1, hk1⟩
  have c1u : (1#usize : Std.Usize).val = 1 := by simp
  have hk1v : k1.val = k.val + 1 := by rw [hk1]
  have hle : k1.val ≤ n.val := by omega
  exact ⟨hle, by omega⟩

end U2rs.Lib

#print axioms U2rs.Lib.lib_leaf_ok_spec
