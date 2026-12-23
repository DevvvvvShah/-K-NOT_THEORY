import U2rs.Proofs.Main

/-! # How far the assumed bundles of `Main.lean` can be discharged

* `new_tables`, `start_frame`, `nodeOk_start`: `NodeOk`, the premise of `SearchStepHyps`, holds at the real
  start state `start (new c)` for in-scope options.
* `closing_restore_noprime`, `prime_in_out_noprime`: at states with `-prime` off, two of the three fields of
  `SearchStepHyps` hold. `SearchStepHyps` is stated for both settings of `-prime`, so it stays assumed as a
  whole. `tests_frame`, `RefinementHyps` and `PartitionBridge` are not discharged at all.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Main

/-- The only fact about the tables of `Search.new` that `NodeOk` needs: allowed cells have `cinf < 128`. -/
def TablesOk (allowed cinf : alloc.vec.Vec Std.U8) (p : Nat) : Prop :=
  ∀ q < p, (cinf.val[q]!).val &&& 127 = 0 ∧ ((allowed.val[q]!).val ≠ 0 → (cinf.val[q]!).val < 128)

theorem new_loop_tables (n : Std.Usize) (allowed cinf : alloc.vec.Vec Std.U8)
    (ha : allowed.val.length = n.val) (hc : cinf.val.length = n.val)
    {r : alloc.vec.Vec Std.U8 × alloc.vec.Vec Std.U8}
    (h : u2rs.search.Search.new_loop n allowed cinf 0#usize = ok r) :
    r.1.val.length = n.val ∧ r.2.val.length = n.val ∧ TablesOk r.1 r.2 n.val := by
  unfold u2rs.search.Search.new_loop at h
  refine loop_ok_inv _
    (fun s => s.1.val.length = n.val ∧ s.2.1.val.length = n.val ∧ s.2.2.val ≤ n.val ∧
      TablesOk s.1 s.2.1 s.2.2.val)
    (fun r => r.1.val.length = n.val ∧ r.2.val.length = n.val ∧ TablesOk r.1 r.2 n.val)
    ?_ (allowed, cinf, 0#usize) r ⟨ha, hc, by simp, fun q hq => by simp at hq⟩ h
  rintro ⟨al, ci, p⟩ cf ⟨l1, l2, lp, ht⟩ hb
  dsimp only at l1 l2 lp ht hb
  unfold u2rs.search.Search.new_loop.body at hb
  by_cases hp : p < n
  · rw [if_pos hp] at hb
    have hpv : p.val < n.val := by scalar_tac
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨i5, _, hb⟩ := bind_eq_ok hb
    obtain ⟨p1, h1, hb⟩ := bind_eq_ok hb
    obtain ⟨i6, h6, hb⟩ := bind_eq_ok hb
    obtain ⟨i7, h7, hb⟩ := bind_eq_ok hb
    obtain ⟨p2, h2, hb⟩ := bind_eq_ok hb
    obtain ⟨p3, h3, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, e1⟩ := vec_index_mut_inv h1
    obtain ⟨_, _, e2⟩ := vec_index_mut_inv h2
    obtain ⟨x1, f1⟩ := p1
    obtain ⟨x2, f2⟩ := p2
    dsimp only at e1 e2 h6 hb
    have h' := Aeneas.Std.Result.ok_injective hb
    subst h'
    dsimp only
    rw [e1] at h6 ⊢
    rw [e2]
    have h6' : i6 = i5 := by
      rw [alloc.vec.Vec.index_slice_index] at h6
      unfold alloc.vec.Vec.index_usize at h6
      split at h6
      · simp at h6
      · rename_i w hw
        have hw' := Aeneas.Std.Result.ok_injective h6
        subst hw'
        simp [List.getElem?_set] at hw
        exact hw.2.symm
    have h3v : p3.val = p.val + 1 := by
      have hs : p + 1#usize ⦃ y => y.val = p.val + 1 ⦄ := by
        step; all_goals scalar_tac
      have := ok_of_spec hs h3
      exact this
    refine ⟨by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact l1,
      by rw [alloc.vec.Vec.set_val_eq, List.length_set]; exact l2, by omega, ?_⟩
    intro q hq
    have h7' : i7 = 0#u8 ∨ i7 = 128#u8 := by
      split at h7
      · exact Or.inl (Aeneas.Std.Result.ok_injective h7).symm
      · exact Or.inr (Aeneas.Std.Result.ok_injective h7).symm
    simp only [alloc.vec.Vec.set_val_eq]
    rw [gsetv _ _ _ _ (by omega), gsetv _ _ _ _ (by omega)]
    by_cases hqp : q = p.val
    · rw [if_pos hqp, if_pos hqp]
      refine ⟨by rcases h7' with h | h <;> rw [h] <;> decide, fun ha' => ?_⟩
      have hne : (i6 != 0#u8) = true := by
        rw [h6']; simpa using fun h0 : i5 = 0#u8 => ha' (by rw [h0]; rfl)
      rw [if_pos hne] at h7
      have := Aeneas.Std.Result.ok_injective h7
      subst this; decide
    · rw [if_neg hqp, if_neg hqp]
      exact ht q (by omega)
  · rw [if_neg hp] at hb
    have h' := Aeneas.Std.Result.ok_injective hb
    subst h'
    have : p.val = n.val := by scalar_tac
    exact ⟨l1, l2, this ▸ ht⟩

/-- `Search.new`: the table lengths, the options, and the `allowed` / `cinf` consistency. -/
theorem new_tables (c : u2rs.cfg.Cfg) (s : Srch) (h : u2rs.search.Search.new c = ok s) (hc : InScope c) :
    s.occ.val.length = 131072 ∧ s.cinf.val.length = 131072 ∧ s.allowed.val.length = 131072 ∧
      TablesOk s.allowed s.cinf 131072 ∧ InScope s.c := by
  unfold u2rs.search.Search.new at h
  obtain ⟨n, hn, h⟩ := bind_eq_ok h
  obtain ⟨al, hal, h⟩ := bind_eq_ok h
  obtain ⟨ci, hci, h⟩ := bind_eq_ok h
  obtain ⟨⟨al1, ci1⟩, hl, h⟩ := bind_eq_ok h
  dsimp only at h
  obtain ⟨c1, hcl, h⟩ := bind_eq_ok h
  obtain ⟨v, hv, h⟩ := bind_eq_ok h
  have hnv : n.val = 131072 := by
    have hs : u2rs.cfg.NS ⦃ r => r.val = 131072 ⦄ := by
      unfold u2rs.cfg.NS; step*
    have := ok_of_spec hs hn
    exact this
  have fe : ∀ w, alloc.vec.from_elem_global core.clone.CloneU8 0#u8 n = ok w → w.val.length = n.val := by
    intro w hw
    exact (ok_of_spec (alloc.vec.from_elem_global_spec core.clone.CloneU8 0#u8 n rfl) hw).2
  obtain ⟨t1, t2, t3⟩ := new_loop_tables n al ci (fe _ hal) (fe _ hci) hl
  have hcc : c1 = c := by
    have : u2rs.cfg.Cfg.Insts.CoreCloneClone.clone c = ok c := by
      simp only [u2rs.cfg.Cfg.Insts.CoreCloneClone.clone, core.clone.impls.CloneI32.clone,
        core.clone.impls.CloneUsize.clone, core.clone.impls.CloneBool.clone, lift, bind_ok]
    rw [this] at hcl
    exact (Aeneas.Std.Result.ok_injective hcl).symm
  have key : s.occ = v ∧ s.cinf = ci1 ∧ s.allowed = al1 ∧ s.c = c1 := by
    iterate 40 (try (obtain ⟨_, _, h⟩ := bind_eq_ok h; try dsimp only at h))
    have h' := Aeneas.Std.Result.ok_injective h
    subst h'
    exact ⟨rfl, rfl, rfl, rfl⟩
  obtain ⟨k1, k2, k3, k4⟩ := key
  dsimp only at t1 t2 t3
  rw [k1, k2, k3, k4, hcc, ← hnv]
  exact ⟨fe _ hv, t2, t1, t3, hc⟩

/-- `start` keeps the tables and the options, and resets the counters. -/
theorem start_frame (s s' : Srch) (hocc : s.occ.val.length = 131072)
    (h : u2rs.search.Search.start s = ok s') :
    s'.occ.val.length = 131072 ∧ s'.cinf = s.cinf ∧ s'.allowed = s.allowed ∧ s'.c = s.c ∧
      s'.nh = 0#i32 ∧ s'.nt = 0#i32 ∧ s'.collect_on = false ∧ s'.replay_len = 0#i32 := by
  unfold u2rs.search.Search.start at h
  obtain ⟨⟨v, b⟩, hv, h⟩ := bind_eq_ok h
  have hlen : v.val.length = 131072 := by
    split at hv
    · obtain ⟨_, _, hv⟩ := bind_eq_ok hv
      simp only [lift, bind_ok] at hv
      obtain ⟨p, hp, hv⟩ := bind_eq_ok hv
      obtain ⟨_, _, e⟩ := vec_index_mut_inv hp
      obtain ⟨x, f⟩ := p
      dsimp only at e hv
      have h' := Aeneas.Std.Result.ok_injective hv
      rw [Prod.mk.injEq] at h'
      rw [← h'.1, e, alloc.vec.Vec.set_val_eq, List.length_set]; exact hocc
    · simp only [lift, bind_ok, alloc.vec.Vec.deref_mut] at hv
      obtain ⟨s1, hs1, hv⟩ := bind_eq_ok hv
      have h' := Aeneas.Std.Result.ok_injective hv
      rw [Prod.mk.injEq] at h'
      have key : ∀ sl : Slice Std.U8, core.slice.Slice.fill core.clone.CloneU8 sl 0#u8 = ok s1 →
          s1.val.length = sl.val.length := by
        intro sl hsl
        have hsp := core.slice.Slice.fill.spec core.clone.CloneU8 sl 0#u8
          (by simp [core.clone.CloneU8, core.clone.impls.CloneU8.clone])
        rw [hsl] at hsp
        simp only [WP.spec_ok] at hsp
        rw [hsp.2, List.length_replicate]
      have hl : s1.val.length = s.occ.val.length := key _ hs1
      rw [← h'.1]; exact hl.trans hocc
  dsimp only at h
  iterate 40 (try (obtain ⟨_, _, h⟩ := bind_eq_ok h; try dsimp only at h))
  have h' := Aeneas.Std.Result.ok_injective h
  subst h'
  refine ⟨?_, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨-, -, e⟩ := vec_index_mut_inv
    ‹alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) v _ = ok _›
  dsimp only
  rw [e, alloc.vec.Vec.set_val_eq, List.length_set]
  exact hlen

/-- `NodeOk` at the real start state. -/
theorem nodeOk_start (c : u2rs.cfg.Cfg) (s0 s1 : Srch) (hc : InScope c)
    (hnew : u2rs.search.Search.new c = ok s0) (hstart : u2rs.search.Search.start s0 = ok s1) : NodeOk s1 := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := new_tables c s0 hnew hc
  obtain ⟨k1, k2, k3, k4, k5, k6, -, -⟩ := start_frame s0 s1 h1 hstart
  exact ⟨k1, by rw [k2]; exact h2, by rw [k3]; exact h3,
    fun p hp _ ha => by rw [k2]; rw [k3] at ha; exact (h4 p hp).2 ha,
    fun p hp => by rw [k2]; exact (h4 p hp).1,
    by rw [k5]; decide, by rw [k6]; decide, by rw [k4]; exact h5⟩

/-! ## `-prime` off -/

theorem prime_in_noprime (s : Srch) (side d : Std.I32) (au : Std.Usize) (from_p r : Std.I32)
    (pv : u2rs.search.PrimeSave) (s1 : Srch) (hp : s.c.prime = false)
    (h : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) : pv.ok = true ∧ s1 = s := by
  unfold u2rs.search.Search.step_prime_in at h
  simp only [hp, Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  exact ⟨rfl, rfl⟩

theorem prime_out_noprime (s : Srch) (side : Std.I32) (au : Std.Usize) (pv : u2rs.search.PrimeSave)
    (s' : Srch) (hp : s.c.prime = false) (h : u2rs.search.Search.step_prime_out s side au pv = ok s') :
    s' = s := by
  unfold u2rs.search.Search.step_prime_out at h
  simp only [hp, Bool.false_eq_true, ite_false, bind_ok] at h
  replace h : (if s.c.prime = true then _ else ok s) = ok s' := h
  rw [if_neg (by simp [hp])] at h
  exact (Aeneas.Std.Result.ok_injective h).symm

theorem closing_restore_noprime (s s' : Srch) (hs : InScope s.c) (hp : s.c.prime = false)
    (h : u2rs.search.Search.closing s = ok s') : DfsRestore s s' := by
  let G (e : Result Srch) : Prop := ∀ y, e = ok y → DfsRestore s y
  have gbind : ∀ {α : Type} (x : Result α) (f : α → Result Srch), (∀ a, G (f a)) → G (Aeneas.Std.bind x f) := by
    intro α x f hf y hy
    obtain ⟨a, _, ha⟩ := bind_eq_ok hy
    exact hf a y ha
  have gite : ∀ (c : Prop) [Decidable c] (a b : Result Srch), G a → G b → G (if c then a else b) := by
    intro c _ a b ha hb; split <;> assumption
  have gok : G (ok s) := by
    intro y hy
    have h' := Aeneas.Std.Result.ok_injective hy
    subst h'; exact DfsRestore.refl s
  have gleaf : ∀ (n : Std.U64) (c : Std.I32) (k : Srch → Result Srch),
      G (Aeneas.Std.bind (u2rs.search.Search.leaf { s with st := { s.st with nodes := n } } c) fun s1 =>
        if s1.c.prime = true then k s1 else ok s1) := by
    intro n c k y hy
    obtain ⟨a, ha, hy⟩ := bind_eq_ok hy
    have R := leaf_restore { s with st := { s.st with nodes := n } } c hs.2.2.2 hs.2.1 hs.1 hs.2.2.1 ha
    have hac : a.c = s.c := R.c
    rw [if_neg (by rw [hac, hp]; simp)] at hy
    have h' := Aeneas.Std.Result.ok_injective hy
    subst h'
    have h0 : DfsRestore s { s with st := { s.st with nodes := n } } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
       fun _ _ _ => rfl, fun _ h => h⟩
    exact h0.trans R
  have key : G (u2rs.search.Search.closing s) := by
    unfold u2rs.search.Search.closing
    simp only [hp, Bool.false_eq_true, ite_false, lift, bind_ok]
    repeat' (with_reducible (first
      | exact gok
      | exact gleaf _ _ _
      | (refine gite _ _ _ ?_ ?_)
      | (refine gbind _ _ (fun _ => ?_))))
  exact key s' h

/-- The `prime_in_out` field of `SearchStepHyps`, at states with `-prime` off. -/
theorem prime_in_out_noprime (s : Srch) (side d : Std.I32) (au : Std.Usize) (from_p r : Std.I32)
    (pv : u2rs.search.PrimeSave) (s1 : Srch) (hp : s.c.prime = false)
    (h : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    (pv.ok = false → DfsRestore s s1) ∧
    (s1.occ = s.occ ∧ s1.cinf = s.cinf ∧ s1.allowed = s.allowed ∧ s1.nh = s.nh ∧ s1.nt = s.nt ∧ s1.c = s.c) ∧
    (∀ s2 s3, DfsRestore s1 s2 → u2rs.search.Search.step_prime_out s2 side au pv = ok s3 → DfsRestore s s3) := by
  obtain ⟨hok, hs⟩ := prime_in_noprime s side d au from_p r pv s1 hp h
  subst s1
  refine ⟨fun hf => (by rw [hok] at hf; cases hf), ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, fun s2 s3 h12 h23 => ?_⟩
  have e := prime_out_noprime s2 side au pv s3 (by rw [h12.c]; exact hp) h23
  subst e; exact h12

end U2rs.Main
