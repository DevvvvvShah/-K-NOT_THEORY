import U2rs.Proofs.WalkTables.WcTable

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

private theorem usize_add_ok_wc (x y : Std.Usize) {r : Std.Usize} (h : x + y = ok r) :
    r.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1

private theorem usize_sub_ok_wc (x y : Std.Usize) {r : Std.Usize} (h : x - y = ok r) :
    r.val = x.val - y.val := by
  have := UScalar.sub_equiv x y; rw [h] at this; have := this.2.1; omega

private theorem u64_sub_ok_wc (x y : Std.U64) {r : Std.U64} (h : x - y = ok r) :
    r.val = x.val - y.val := by
  have := UScalar.sub_equiv x y; rw [h] at this; have := this.2.1; omega

private theorem usize_trailing_zeros_spec (x : Std.Usize) :
    ∃ n, core.num.Usize.trailing_zeros x = ok n ∧
      (x.val ≠ 0 → n.val < System.Platform.numBits ∧
        x.bv.getLsbD n.val = true ∧ ∀ i, i < n.val → x.bv.getLsbD i = false) := by
  refine ⟨_, rfl, fun h => ?_⟩
  have hne : x.bv ≠ 0 := by intro h0; apply h; simp [UScalar.val, h0]
  obtain ⟨h1, h2, h3⟩ := U2rs.StdSpecs.bvTrailingZeros_spec x.bv hne
  have hnb : System.Platform.numBits ≤ 64 := by cases System.Platform.numBits_eq <;> omega
  have hlt : bvTrailingZeros x.bv < 2 ^ 32 := lt_of_lt_of_le h1 (by omega)
  have e : (⟨BitVec.ofNat 32 (bvTrailingZeros x.bv)⟩ : Std.U32).val =
      bvTrailingZeros x.bv := by
    show (BitVec.ofNat 32 (bvTrailingZeros x.bv)).toNat = _
    rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt hlt]
  rw [e]; exact ⟨h1, h2, h3⟩

private theorem usize_clear_lsb_of_low (x x1 : Std.Usize) (n : Std.U32)
    (hne : x.val ≠ 0) (hx1 : x1.val = x.val - 1)
    (hn_bit : x.bv.getLsbD n.val = true)
    (hn_low : ∀ j < n.val, x.bv.getLsbD j = false) :
    (x &&& x1).val < x.val ∧
    ∀ k, n.val < k → (x &&& x1).bv.getLsbD k = x.bv.getLsbD k := by
  have hand_val : (x &&& x1).val = x.val &&& x1.val := by
    show (x &&& x1).bv.toNat = x.bv.toNat &&& x1.bv.toNat
    rw [UScalar.bv_and, BitVec.toNat_and]
  constructor
  · have hle : x.val &&& x1.val ≤ x1.val := Nat.and_le_right; omega
  · intro k hk
    rw [UScalar.bv_and, BitVec.getLsbD_and]
    have hmod : x.val % 2 ^ n.val = 0 := by
      apply Nat.eq_of_testBit_eq; intro j
      rw [Nat.testBit_mod_two_pow, Nat.zero_testBit]
      by_cases hj : j < n.val
      · simp [hj]; exact hn_low j hj
      · simp [hj]
    have hdiv_odd : (x.val / 2 ^ n.val) % 2 = 1 := by
      have ht : x.val.testBit n.val = true := hn_bit
      rw [Nat.testBit_eq_decide_div_mod_eq] at ht; exact of_decide_eq_true ht
    have hmod1 : x.val % 2 ^ (n.val + 1) = 2 ^ n.val := by
      have h1 := Nat.div_add_mod x.val (2 ^ n.val)
      have h3 : 2 ^ (n.val + 1) = 2 ^ n.val * 2 := by rw [Nat.pow_succ]
      rw [h3]
      have hq : x.val = (2 ^ n.val * 2) * (x.val / 2 ^ n.val / 2) + 2 ^ n.val := by
        have e : x.val / 2 ^ n.val = 2 * (x.val / 2 ^ n.val / 2) + 1 := by omega
        rw [e, Nat.mul_add, Nat.mul_one, hmod, Nat.add_zero, ← Nat.mul_assoc] at h1
        exact h1.symm
      rw [hq, Nat.mul_add_mod, Nat.mod_eq_of_lt (by omega)]
    have hdiv_eq : x1.val / 2 ^ (n.val + 1) = x.val / 2 ^ (n.val + 1) := by
      have h1 := Nat.div_add_mod x.val (2 ^ (n.val + 1))
      have hx1_eq : x1.val = 2 ^ (n.val + 1) * (x.val / 2 ^ (n.val + 1)) + (2 ^ n.val - 1) := by
        omega
      rw [hx1_eq, Nat.mul_add_div (Nat.two_pow_pos _),
        Nat.div_eq_of_lt (show 2 ^ n.val - 1 < 2 ^ (n.val + 1) by
          have := Nat.two_pow_pos n.val; rw [Nat.pow_succ]; omega), Nat.add_zero]
    have hbit_eq : x1.bv.getLsbD k = x.bv.getLsbD k := by
      show x1.val.testBit k = x.val.testBit k
      rw [Nat.testBit_eq_decide_div_mod_eq, Nat.testBit_eq_decide_div_mod_eq]
      have hk_split : k = (n.val + 1) + (k - n.val - 1) := by omega
      have hpow_split : 2 ^ k = 2 ^ (n.val + 1) * 2 ^ (k - n.val - 1) := by
        rw [← Nat.pow_add, ← hk_split]
      rw [hpow_split, ← Nat.div_div_eq_div_mul, ← Nat.div_div_eq_div_mul, hdiv_eq]
    rw [hbit_eq, Bool.and_self]

private theorem imin_val_wc {a b r : Std.I32} (h : u2rs.cfg.imin a b = ok r) :
    r.val = min a.val b.val := by
  unfold u2rs.cfg.imin at h
  split at h
  · replace h := Aeneas.Std.Result.ok_injective h; subst h
    have : a.val < b.val := by scalar_tac
    omega
  · replace h := Aeneas.Std.Result.ok_injective h; subst h
    have : b.val ≤ a.val := by scalar_tac
    omega

private theorem imax_val_wc {a b r : Std.I32} (h : u2rs.cfg.imax a b = ok r) :
    r.val = max a.val b.val := by
  unfold u2rs.cfg.imax at h
  split at h
  · replace h := Aeneas.Std.Result.ok_injective h; subst h
    have : b.val < a.val := by scalar_tac
    omega
  · replace h := Aeneas.Std.Result.ok_injective h; subst h
    have : a.val ≤ b.val := by scalar_tac
    omega

private theorem array_index_ok_wc {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n) (i : Std.Usize)
    (hi : i.val < n.val) {r : α} (h : Array.index_usize a i = ok r) : r = a.val[i.val]! := by
  have hs := Aeneas.Std.Array.index_usize_spec a i (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs; rw [(WP.spec_ok r).mp hs, ← gb _ _ (by rw [a.property]; exact hi)]

private theorem array_update_ok_wc {α : Type} {n : Std.Usize} (a : Array α n) (i : Std.Usize) (v : α)
    (hi : i.val < n.val) {r : Array α n} (h : Array.update a i v = ok r) : r = a.set i v := by
  have hs := Aeneas.Std.Array.update_spec a i v (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs; exact (WP.spec_ok r).mp hs

private theorem array_index_mut_ok_wc {α : Type} [Inhabited α] {n : Std.Usize} (a : Array α n)
    (i : Std.Usize) (hi : i.val < n.val) {x : α} {fb : α → Array α n}
    (h : Array.index_mut_usize a i = ok (x, fb)) :
    x = a.val[i.val]! ∧ ∀ v, fb v = a.set i v := by
  have hs := Aeneas.Std.Array.index_mut_usize_spec a i (by change i.val < a.val.length; rw [a.property]; exact hi)
  rw [h] at hs; obtain ⟨h1, h2⟩ := (WP.spec_ok _).mp hs
  exact ⟨by rw [h1, ← gb _ _ (by rw [a.property]; exact hi)], fun v => congrFun h2 v⟩

private theorem site_coords_spec (s : u2rs.search.Search) (i q : Std.Usize)
    (hi : i.val < 64) (hq : q.val < 3)
    {arr : Array Std.I32 3#usize} {c : Std.I32}
    (h1 : u2rs.gw3.Search.site_coords s i = ok arr)
    (h2 : Array.index_usize arr q = ok c) :
    c.val = (if q.val = 0 then ((s.gw.w_x.val[i.val / 16]!).val[i.val % 16]!).val
             else if q.val = 1 then ((s.gw.w_y.val[i.val / 16]!).val[i.val % 16]!).val
             else ((s.gw.w_z.val[i.val / 16]!).val[i.val % 16]!).val) := by
  unfold u2rs.gw3.Search.site_coords at h1
  obtain ⟨i1, hi1, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  simp only [lift, bind_ok] at h1
  obtain ⟨a, ha, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  obtain ⟨i3, hi3, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  obtain ⟨a1, ha1, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  obtain ⟨i6, hi6, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  obtain ⟨a2, ha2, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  obtain ⟨i9, hi9, h1⟩ := U2rs.WalkTables.bind_eq_ok h1
  replace h1 := Aeneas.Std.Result.ok_injective h1
  subst h1
  have hi1v : i1.val = i.val / 16 := U2rs.WalkTables.usize_shr_4_eq_ok i i1 (by omega) hi1
  have hmod : (i &&& 15#usize).val = i.val % 16 := U2rs.WalkTables.usize_and_15_val i
  have hae := array_index_ok_wc s.gw.w_x i1 (show i1.val < 4 by omega) ha
  have ha1e := array_index_ok_wc s.gw.w_y i1 (show i1.val < 4 by omega) ha1
  have ha2e := array_index_ok_wc s.gw.w_z i1 (show i1.val < 4 by omega) ha2
  have hi3e := array_index_ok_wc a (i &&& 15#usize) (show (i &&& 15#usize).val < 16 by rw [hmod]; omega) hi3
  have hi6e := array_index_ok_wc a1 (i &&& 15#usize) (show (i &&& 15#usize).val < 16 by rw [hmod]; omega) hi6
  have hi9e := array_index_ok_wc a2 (i &&& 15#usize) (show (i &&& 15#usize).val < 16 by rw [hmod]; omega) hi9
  have hce := array_index_ok_wc _ q (by scalar_tac) h2
  rw [hce]
  have hcast : ∀ z : Std.I16, (IScalar.cast IScalarTy.I32 z).val = z.val := by
    intro z
    rw [IScalar.cast_val_eq]
    have := z.hBounds
    simp only [IScalarTy.numBits, IScalar.min, IScalar.max, Int.bmod] at this ⊢
    norm_num at this ⊢
    split_ifs <;> omega
  rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 by omega) with hq0 | hq1 | hq2
  · simp [hq0, Std.Array.make, hcast, hi3e, hae, hi1v, hmod]
  · simp [hq1, Std.Array.make, hcast, hi6e, ha1e, hi1v, hmod]
  · simp [hq2, Std.Array.make, hcast, hi9e, ha2e, hi1v, hmod]

private theorem sites_box_spec (s : u2rs.search.Search) (q : Std.Usize) (b0 : Std.U64)
    (hq : q.val < 3)
    (hcoords : ∀ i < s.gw.w_m.val,
      ((s.gw.w_x.val[i / 16]!).val[i % 16]!).val = L42.cx (s.gw.w_cell.val[i]!).val.toNat ∧
      ((s.gw.w_y.val[i / 16]!).val[i % 16]!).val = L42.cy (s.gw.w_cell.val[i]!).val.toNat ∧
      ((s.gw.w_z.val[i / 16]!).val[i % 16]!).val = L42.cz (s.gw.w_cell.val[i]!).val.toNat)
    (hb0 : ∀ i, b0.bv.getLsbD i = true → i < s.gw.w_m.val)
    (hm : s.gw.w_m.val ≤ 64)
    {mn mx : Std.I32}
    (hok : u2rs.gw3.Search.sites_box s q b0 = ok (mn, mx)) :
    ∀ i < s.gw.w_m.val, b0.bv.getLsbD i = true →
      mn.val ≤ U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ∧
      U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ≤ mx.val := by
  unfold u2rs.gw3.Search.sites_box u2rs.gw3.Search.sites_box_loop at hok
  have hdecr : ∀ (α β : Type) (body : α → Result (ControlFlow α β)) (meas : α → Nat)
      (Inv : α → Prop) (Post : β → Prop),
      (∀ x cf, Inv x → body x = ok cf → match cf with | .cont x' => Inv x' ∧ meas x' < meas x | .done y => Post y) →
      ∀ x y, Inv x → loop body x = ok y → Post y :=
    fun _ _ body _ Inv Post hstep =>
      U2rs.WalkTables.loop_ok_inv body Inv Post (fun x cf hI hb => by
        have hs := hstep x cf hI hb; cases cf with | cont x' => exact hs.1 | done y => exact hs)
  refine hdecr _ _ _ (fun p => p.1.val)
    (fun p => (∀ i, p.1.bv.getLsbD i = true → i < s.gw.w_m.val) ∧
      (∀ i < s.gw.w_m.val, b0.bv.getLsbD i = true → p.1.bv.getLsbD i = false →
        p.2.1.val ≤ U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ∧
        U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ≤ p.2.2.val))
    (fun r => ∀ i < s.gw.w_m.val, b0.bv.getLsbD i = true →
      r.1.val ≤ U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ∧
      U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ≤ r.2.val)
    ?_ (b0, 1000#i32, (-1000)#i32) (mn, mx)
    ⟨hb0, fun i _ hb0i hf => by rw [hb0i] at hf; cases hf⟩ hok
  rintro ⟨b, mn1, mx1⟩ cf ⟨hbm, hinv⟩ hbody
  dsimp only at hbm hinv hbody
  unfold u2rs.gw3.Search.sites_box_loop.body at hbody
  by_cases hnz : b != 0#u64
  · simp only [hnz, ite_true] at hbody
    have hbnz : b.val ≠ 0 := fun h0 => (bne_iff_ne.mp hnz) (UScalar.eq_of_val_eq h0)
    obtain ⟨tz, htz, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨bm1, hbm1, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
    obtain ⟨arr, harr, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
    obtain ⟨cv, hcv, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
    obtain ⟨mn2, hmn2, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
    obtain ⟨tz', htz', htz_nz, _⟩ := U2rs.StdSpecs.u64_trailing_zeros_spec b
    rw [htz'] at htz; replace htz := Aeneas.Std.Result.ok_injective htz; subst htz
    obtain ⟨htz_lt, htz_bit, htz_low⟩ := htz_nz hbnz
    have htz_m : tz'.val < s.gw.w_m.val := hbm tz'.val htz_bit
    have hcu_v : (UScalar.cast UScalarTy.Usize tz').val = tz'.val := by
      rw [UScalar.cast_val_eq]
      have nb : System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with h | h <;> omega
      refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show tz'.val < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
    have hbm1v : bm1.val = b.val - 1 := u64_sub_ok_wc b 1#u64 hbm1
    obtain ⟨hdec, hhigh⟩ := U2rs.WalkTables.u64_clear_lsb b bm1 tz' hbnz hbm1v htz_lt htz_bit htz_low
    have hcv_raw := site_coords_spec s (UScalar.cast .Usize tz') q (by omega) hq harr hcv
    have hcv_eq : cv.val = U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[tz'.val]!).val.toNat := by
      rw [hcv_raw, hcu_v]
      obtain ⟨hx, hy, hz⟩ := hcoords tz'.val htz_m
      rcases (show q.val = 0 ∨ q.val = 1 ∨ q.val = 2 by omega) with hq0 | hq1 | hq2
      · simp [hq0, U2rs.WalkTables.axCoord]; simpa using hx
      · simp [hq1, U2rs.WalkTables.axCoord]; simpa using hy
      · simp [hq2, U2rs.WalkTables.axCoord]; simpa using hz
    have hmn2_le : mn2.val ≤ mn1.val ∧ mn2.val ≤ cv.val := by
      by_cases hlt : cv < mn1
      · simp only [hlt, ite_true] at hmn2; replace hmn2 := Aeneas.Std.Result.ok_injective hmn2; subst hmn2
        have : cv.val < mn1.val := by scalar_tac
        omega
      · simp only [hlt, Bool.false_eq_true, ite_false] at hmn2; replace hmn2 := Aeneas.Std.Result.ok_injective hmn2; subst hmn2
        have : mn1.val ≤ cv.val := by scalar_tac
        omega
    have hmx_step : ∀ mx2 : Std.I32, (cv > mx1 → mx2 = cv) → (¬ cv > mx1 → mx2 = mx1) →
        mx1.val ≤ mx2.val ∧ cv.val ≤ mx2.val := by
      intro mx2 h1 h2
      by_cases hgt : cv > mx1
      · rw [h1 hgt]; have : mx1.val < cv.val := by scalar_tac
        omega
      · rw [h2 hgt]; have : cv.val ≤ mx1.val := by scalar_tac
        omega
    have hinv_upd : ∀ mx2 : Std.I32, mx1.val ≤ mx2.val → cv.val ≤ mx2.val →
        (∀ i, (b &&& bm1).bv.getLsbD i = true → i < s.gw.w_m.val) ∧
        (∀ i < s.gw.w_m.val, b0.bv.getLsbD i = true → (b &&& bm1).bv.getLsbD i = false →
          mn2.val ≤ U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ∧
          U2rs.WalkTables.axCoord q.val (s.gw.w_cell.val[i]!).val.toNat ≤ mx2.val) := by
      intro mx2 hmx1 hcvx
      refine ⟨fun i hib => ?_, fun i hi hb0i hnewf => ?_⟩
      · by_cases hitz : i ≤ tz'.val
        · omega
        · rw [hhigh i (by omega)] at hib; exact hbm i hib
      · by_cases heq : i = tz'.val
        · subst heq; rw [← hcv_eq]; exact ⟨hmn2_le.2, hcvx⟩
        · have holdf : b.bv.getLsbD i = false := by
            by_cases hlt : i < tz'.val
            · exact htz_low i hlt
            · rw [← hhigh i (by omega)]; exact hnewf
          obtain ⟨h1, h2⟩ := hinv i hi hb0i holdf
          exact ⟨le_trans hmn2_le.1 h1, le_trans h2 hmx1⟩
    have hfin : (if cv > mx1 then ok (cont (b &&& bm1, mn2, cv)) else ok (cont (b &&& bm1, mn2, mx1)) :
        Result (ControlFlow (Std.U64 × Std.I32 × Std.I32) (Std.I32 × Std.I32))) = ok cf := by assumption
    by_cases hgt : cv > mx1
    · rw [if_pos hgt] at hfin
      obtain rfl := Aeneas.Std.Result.ok_injective hfin
      have hmx := hmx_step cv (fun _ => rfl) (fun h => absurd hgt h)
      exact ⟨hinv_upd cv hmx.1 hmx.2, hdec⟩
    · rw [if_neg hgt] at hfin
      obtain rfl := Aeneas.Std.Result.ok_injective hfin
      have hmx := hmx_step mx1 (fun h => absurd h hgt) (fun _ => rfl)
      exact ⟨hinv_upd mx1 hmx.1 hmx.2, hdec⟩
  · simp only [hnz, Bool.false_eq_true, ite_false] at hbody
    replace hbody := Aeneas.Std.Result.ok_injective hbody
    subst hbody
    have hb0v : b.val = 0 := by
      have : b = 0#u64 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
      rw [this]; rfl
    intro i hi hb0i
    exact hinv i hi hb0i (by show b.val.testBit i = false; rw [hb0v, Nat.zero_testBit])

/-- all sites of obligation `o` have axis-`q` coordinate at most `x` -/
private abbrev Bd (s : u2rs.search.Search) (q o : Nat) (x : Int) : Prop :=
  ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
    U2rs.WalkTables.axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ x

/-- all sites of obligation `o` have axis-`q` coordinate at least `x` -/
private abbrev Bg (s : u2rs.search.Search) (q o : Nat) (x : Int) : Prop :=
  ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
    x ≤ U2rs.WalkTables.axCoord q (s.gw.w_cell.val[i]!).val.toNat

private theorem coord_rng (q n : Nat) (hq : q < 3) (hn : n < 131072) :
    -100 ≤ U2rs.WalkTables.axCoord q n ∧ U2rs.WalkTables.axCoord q n ≤ 100 := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl <;>
    simp only [U2rs.WalkTables.axCoord, L42.cx, L42.cy, L42.cz] <;> omega

/-- `wc_l[rem] = min wc_l[r0] bmx[o]`: some obligation of `rem` has all its sites below it -/
private theorem step_lo (s : u2rs.search.Search) (q k rem r0 o : Nat) (l0 b v : Int)
    (hv : v = min l0 b) (ho : o < k) (hrem : rem.testBit o = true) (hb : Bd s q o b)
    (hbase : r0 = 0 → l0 = 100 ∧ Bd s q o 100)
    (hih : r0 ≠ 0 → ∃ o' < k, r0.testBit o' = true ∧ Bd s q o' l0)
    (hsub : ∀ o', r0.testBit o' = true → rem.testBit o' = true) :
    ∃ o' < k, rem.testBit o' = true ∧ Bd s q o' v := by
  by_cases h0 : r0 = 0
  · obtain ⟨hl, h100⟩ := hbase h0
    exact ⟨o, ho, hrem, fun i hi hbi => by rw [hv, hl]; exact le_min (h100 i hi hbi) (hb i hi hbi)⟩
  · by_cases hle : l0 ≤ b
    · obtain ⟨o', ho', hr', hbd⟩ := hih h0
      exact ⟨o', ho', hsub o' hr', fun i hi hbi => by rw [hv, min_eq_left hle]; exact hbd i hi hbi⟩
    · exact ⟨o, ho, hrem, fun i hi hbi => by
        rw [hv, min_eq_right (le_of_lt (not_le.mp hle))]; exact hb i hi hbi⟩

/-- `wc_h[rem] = max wc_h[r0] bmn[o]` -/
private theorem step_hi (s : u2rs.search.Search) (q k rem r0 o : Nat) (l0 b v : Int)
    (hv : v = max l0 b) (ho : o < k) (hrem : rem.testBit o = true) (hb : Bg s q o b)
    (hbase : r0 = 0 → l0 = -100 ∧ Bg s q o (-100))
    (hih : r0 ≠ 0 → ∃ o' < k, r0.testBit o' = true ∧ Bg s q o' l0)
    (hsub : ∀ o', r0.testBit o' = true → rem.testBit o' = true) :
    ∃ o' < k, rem.testBit o' = true ∧ Bg s q o' v := by
  by_cases h0 : r0 = 0
  · obtain ⟨hl, h100⟩ := hbase h0
    exact ⟨o, ho, hrem, fun i hi hbi => by rw [hv, hl]; exact max_le (h100 i hi hbi) (hb i hi hbi)⟩
  · by_cases hle : b ≤ l0
    · obtain ⟨o', ho', hr', hbd⟩ := hih h0
      exact ⟨o', ho', hsub o' hr', fun i hi hbi => by rw [hv, max_eq_left hle]; exact hbd i hi hbi⟩
    · exact ⟨o, ho, hrem, fun i hi hbi => by
        rw [hv, max_eq_right (le_of_lt (not_le.mp hle))]; exact hb i hi hbi⟩

private theorem arr3_get0 {α : Type} [Inhabited α] (v : Array α 3#usize) (a b c : α) :
    ((((v.set 0#usize a).set 1#usize b).set 2#usize c).val)[0]! = a := by
  simp only [Std.Array.set_val_eq]
  rw [gs_ne _ _ _ _ (by decide), gs_ne _ _ _ _ (by decide)]
  exact gs_self _ _ _ (by simp [Std.Array.length_eq])

private theorem arr3_get1 {α : Type} [Inhabited α] (v : Array α 3#usize) (a b c : α) :
    ((((v.set 0#usize a).set 1#usize b).set 2#usize c).val)[1]! = b := by
  simp only [Std.Array.set_val_eq]
  rw [gs_ne _ _ _ _ (by decide)]
  exact gs_self _ _ _ (by simp [Std.Array.length_eq])

private theorem arr3_get2 {α : Type} [Inhabited α] (v : Array α 3#usize) (a b c : α) :
    ((((v.set 0#usize a).set 1#usize b).set 2#usize c).val)[2]! = c := by
  simp only [Std.Array.set_val_eq]
  exact gs_self _ _ _ (by simp [Std.Array.length_eq])

private theorem arr3_get_ne {α : Type} [Inhabited α] (v : Array α 3#usize) (a b c : α) (q : Nat)
    (hq : q < 3) : ((((v.set 0#usize a).set 1#usize b).set 2#usize c).val)[q]! =
    (if q = 0 then a else if q = 1 then b else c) := by
  rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
  · simp [arr3_get0]
  · simp [arr3_get1]
  · simp [arr3_get2]

set_option maxHeartbeats 4000000 in
/-- Full unconditional proof of `wc_prep_spec` (no `WcPrepLoop0Spec` or `WcPrepLoop1Spec` hypotheses). -/
theorem wc_prep_spec_uncond (s : u2rs.search.Search)
    (hm : s.gw.w_m.val ≤ 64) (hk : s.gw.w_k.val ≤ 10) (hfull : s.gw.w_full.val < 2 ^ s.gw.w_k.val)
    (hcoords : ∀ i < s.gw.w_m.val,
      ((s.gw.w_x.val[i / 16]!).val[i % 16]!).val = L42.cx (s.gw.w_cell.val[i]!).val.toNat ∧
      ((s.gw.w_y.val[i / 16]!).val[i % 16]!).val = L42.cy (s.gw.w_cell.val[i]!).val.toNat ∧
      ((s.gw.w_z.val[i / 16]!).val[i % 16]!).val = L42.cz (s.gw.w_cell.val[i]!).val.toNat)
    (hob_lt : ∀ o < s.gw.w_k.val, ∀ i, (s.gw.w_ob.val[o]!).bv.getLsbD i = true → i < s.gw.w_m.val)
    (hcell : ∀ i < s.gw.w_m.val, 0 ≤ (s.gw.w_cell.val[i]!).val ∧ (s.gw.w_cell.val[i]!).val < 131072)
    {s' : Srch} (hok : u2rs.gw3.Search.wc_prep s = ok s') :
    s' = { s with gw := { s.gw with wc_l := s'.gw.wc_l, wc_h := s'.gw.wc_h, wc_bmn := s'.gw.wc_bmn, wc_bmx := s'.gw.wc_bmx } } ∧
    U2rs.WalkTables.WcTableOk s' := by
  have hloop0 : U2rs.WalkTables.WcPrepLoop0Spec s := by
    intro res hl0
    unfold u2rs.gw3.Search.wc_prep_loop0 at hl0
    refine U2rs.WalkTables.loop_ok_inv _
      (fun p => p.2.val ≤ s.gw.w_k.val ∧
        p.1 = { s with gw := { s.gw with wc_bmn := p.1.gw.wc_bmn, wc_bmx := p.1.gw.wc_bmx } } ∧
        ∀ q < 3, ∀ o < p.2.val, ∀ i < s.gw.w_m.val, (s.gw.w_ob.val[o]!).bv.getLsbD i = true →
          ((p.1.gw.wc_bmn.val[q]!).val[o]!).val ≤ U2rs.WalkTables.axCoord q (s.gw.w_cell.val[i]!).val.toNat ∧
          U2rs.WalkTables.axCoord q (s.gw.w_cell.val[i]!).val.toNat ≤ ((p.1.gw.wc_bmx.val[q]!).val[o]!).val)
      (fun r => ∃ s1, r = U2rs.WalkTables.packSearch s1 ∧
        s1 = { s with gw := { s.gw with wc_bmn := s1.gw.wc_bmn, wc_bmx := s1.gw.wc_bmx } } ∧
        U2rs.WalkTables.WcBoxOk s1)
      ?_ (s, 0#usize) res
      ⟨Nat.zero_le _, rfl, fun _ _ _ h => by simp at h⟩ hl0
    rintro ⟨sc, o⟩ cf ⟨hole, hsceq, hbox⟩ hbody
    dsimp only at hole hsceq hbox hbody
    generalize sc.gw.wc_bmn = v1 at hsceq
    generalize sc.gw.wc_bmx = v2 at hsceq
    subst hsceq
    unfold u2rs.gw3.Search.wc_prep_loop0.body at hbody
    by_cases holt : o < s.gw.w_k
    · simp only [holt, ite_true] at hbody
      have holt' : o.val < s.gw.w_k.val := by
        exact holt
      obtain ⟨sc1, hwc, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
      obtain ⟨o1, ho1, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have ho1v : o1.val = o.val + 1 := usize_add_ok_wc o 1#usize ho1
      unfold u2rs.gw3.Search.wc_box at hwc
      obtain ⟨ob, hob, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨mn0, mx0⟩, h0, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨mn1, mx1⟩, h1, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨mn2, mx2⟩, h2, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a, fb0⟩, hfb0, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a1, ha1, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a2, fb1⟩, hfb1, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a3, ha3, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a5, fb2⟩, hfb2, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a6, ha6, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a8, fb3⟩, hfb3, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a9, ha9, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a11, fb4⟩, hfb4, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a12, ha12, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨⟨a14, fb5⟩, hfb5, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      obtain ⟨a15, ha15, hwc⟩ := U2rs.WalkTables.bind_eq_ok hwc
      replace hwc := Aeneas.Std.Result.ok_injective hwc
      subst hwc
      have hobe : ob = s.gw.w_ob.val[o.val]! := by
        exact array_index_ok_wc _ o (by scalar_tac) hob
      have hs0 := sites_box_spec _ 0#usize ob (by decide) (by exact hcoords)
        (by rw [hobe]; exact hob_lt o.val holt') (by exact hm) h0
      have hs1 := sites_box_spec _ 1#usize ob (by decide) (by exact hcoords)
        (by rw [hobe]; exact hob_lt o.val holt') (by exact hm) h1
      have hs2 := sites_box_spec _ 2#usize ob (by decide) (by exact hcoords)
        (by rw [hobe]; exact hob_lt o.val holt') (by exact hm) h2
      have hfb0p := array_index_mut_ok_wc v1 0#usize (by decide) hfb0
      have hfb1p := array_index_mut_ok_wc v2 0#usize (by decide) hfb1
      have hfb2p := array_index_mut_ok_wc (fb0 a1) 1#usize (by decide) hfb2
      have hfb3p := array_index_mut_ok_wc (fb1 a3) 1#usize (by decide) hfb3
      have hfb4p := array_index_mut_ok_wc (fb2 a6) 2#usize (by decide) hfb4
      have hfb5p := array_index_mut_ok_wc (fb3 a9) 2#usize (by decide) hfb5
      have ha1e := array_update_ok_wc a o mn0 (show o.val < 10 by omega) ha1
      have ha3e := array_update_ok_wc a2 o mx0 (show o.val < 10 by omega) ha3
      have ha6e := array_update_ok_wc a5 o mn1 (show o.val < 10 by omega) ha6
      have ha9e := array_update_ok_wc a8 o mx1 (show o.val < 10 by omega) ha9
      have ha12e := array_update_ok_wc a11 o mn2 (show o.val < 10 by omega) ha12
      have ha15e := array_update_ok_wc a14 o mx2 (show o.val < 10 by omega) ha15
      refine ⟨by scalar_tac, rfl, fun q hq o' ho' i hi hbit => ?_⟩
      have hmn_fin := hfb4p.2 a12
      have hmx_fin := hfb5p.2 a15
      rw [hfb2p.2 a6, hfb0p.2 a1] at hmn_fin
      rw [hfb3p.2 a9, hfb1p.2 a3] at hmx_fin
      dsimp only
      rw [hmn_fin, hmx_fin]
      have z0 : (0#usize).val = 0 := rfl
      have z1 : (1#usize).val = 1 := rfl
      have z2 : (2#usize).val = 2 := rfl
      rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
      · try simp only [Std.Array.set_val_eq, z0, z1, z2]
        try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
        rw [ha1e, ha3e]
        try simp only [Std.Array.set_val_eq, z0, z1, z2]
        by_cases heq : o' = o.val
        · subst heq
          rw [gs_self _ _ _ (by rw [a.property]; show o.val < 10; omega),
            gs_self _ _ _ (by rw [a2.property]; show o.val < 10; omega)]
          rw [hobe] at hs0; exact hs0 i hi hbit
        · rw [gs_ne _ _ _ _ heq, gs_ne _ _ _ _ heq, hfb0p.1, hfb1p.1]
          exact hbox 0 (by decide) o' (by scalar_tac) i hi hbit
      · try simp only [Std.Array.set_val_eq, z0, z1, z2]
        try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
        rw [ha6e, ha9e]
        try simp only [Std.Array.set_val_eq, z0, z1, z2]
        by_cases heq : o' = o.val
        · subst heq
          rw [gs_self _ _ _ (by rw [a5.property]; show o.val < 10; omega),
            gs_self _ _ _ (by rw [a8.property]; show o.val < 10; omega)]
          rw [hobe] at hs1; exact hs1 i hi hbit
        · rw [gs_ne _ _ _ _ heq, gs_ne _ _ _ _ heq, hfb2p.1, hfb3p.1,
            hfb0p.2 a1, hfb1p.2 a3]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          exact hbox 1 (by decide) o' (by scalar_tac) i hi hbit
      · try simp only [Std.Array.set_val_eq, z0, z1, z2]
        try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
        rw [ha12e, ha15e]
        try simp only [Std.Array.set_val_eq, z0, z1, z2]
        by_cases heq : o' = o.val
        · subst heq
          rw [gs_self _ _ _ (by rw [a11.property]; show o.val < 10; omega),
            gs_self _ _ _ (by rw [a14.property]; show o.val < 10; omega)]
          rw [hobe] at hs2; exact hs2 i hi hbit
        · rw [gs_ne _ _ _ _ heq, gs_ne _ _ _ _ heq, hfb4p.1, hfb5p.1,
            hfb2p.2 a6, hfb3p.2 a9, hfb0p.2 a1, hfb1p.2 a3]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          exact hbox 2 (by decide) o' (by scalar_tac) i hi hbit
    · simp only [holt, Bool.false_eq_true, ite_false] at hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hoeq : o.val = s.gw.w_k.val := by
        have : ¬ o.val < s.gw.w_k.val := holt
        omega
      refine ⟨{ s with gw := { s.gw with wc_bmn := v1, wc_bmx := v2 } }, rfl, rfl, fun q hq o' ho' i hi hb => ?_⟩
      have h : o' < o.val := by
        have e : o' < s.gw.w_k.val := ho'
        omega
      exact hbox q hq o' h i hi hb
  have hloop1 : ∀ s2 : u2rs.search.Search, s2 = ({ s with gw := { s.gw with wc_l := s2.gw.wc_l, wc_h := s2.gw.wc_h, wc_bmn := s2.gw.wc_bmn, wc_bmx := s2.gw.wc_bmx } } : u2rs.search.Search) → U2rs.WalkTables.WcPrepLoop1Spec s2 := by
    intro s2 heq hbox2 hinit0 res hl1
    have e_full := congrArg (fun x : u2rs.search.Search => x.gw.w_full) heq
    have e_k := congrArg (fun x : u2rs.search.Search => x.gw.w_k) heq
    have e_m := congrArg (fun x : u2rs.search.Search => x.gw.w_m.val) heq
    have e_cell := congrArg (fun x : u2rs.search.Search => x.gw.w_cell) heq
    dsimp only at e_full e_k e_m e_cell
    unfold u2rs.gw3.Search.wc_prep_loop1 at hl1
    refine U2rs.WalkTables.loop_ok_inv _
      (fun p => 1 ≤ p.2.val ∧ p.2.val ≤ s2.gw.w_full.val + 1 ∧
        p.1 = { s2 with gw := { s2.gw with wc_l := p.1.gw.wc_l, wc_h := p.1.gw.wc_h } } ∧
        (∀ q < 3, ((p.1.gw.wc_l.val[q]!).val[0]!).val = 100 ∧ ((p.1.gw.wc_h.val[q]!).val[0]!).val = -100) ∧
        (∀ q < 3, ∀ rem, 1 ≤ rem → rem < p.2.val →
          (∃ o < s2.gw.w_k.val, rem.testBit o = true ∧
            ∀ i < s2.gw.w_m.val, (s2.gw.w_ob.val[o]!).bv.getLsbD i = true →
              U2rs.WalkTables.axCoord q (s2.gw.w_cell.val[i]!).val.toNat ≤ ((p.1.gw.wc_l.val[q]!).val[rem]!).val) ∧
          (∃ o < s2.gw.w_k.val, rem.testBit o = true ∧
            ∀ i < s2.gw.w_m.val, (s2.gw.w_ob.val[o]!).bv.getLsbD i = true →
              ((p.1.gw.wc_h.val[q]!).val[rem]!).val ≤ U2rs.WalkTables.axCoord q (s2.gw.w_cell.val[i]!).val.toNat)) ∧
        (∀ q < 3, ∀ r, r < p.2.val → ((p.1.gw.wc_l.val[q]!).val[r]!).val ≤ 100 ∧
          -100 ≤ ((p.1.gw.wc_h.val[q]!).val[r]!).val))
      (fun r => ∃ s3, r = U2rs.WalkTables.packSearch s3 ∧
        s3 = { s2 with gw := { s2.gw with wc_l := s3.gw.wc_l, wc_h := s3.gw.wc_h } } ∧
        U2rs.WalkTables.WcTableOk s3)
      ?_ (s2, 1#usize) res
      ⟨show 1 ≤ 1 from le_refl _, show 1 ≤ s2.gw.w_full.val + 1 from Nat.le_add_left 1 _, rfl, hinit0,
        fun _ _ _ h1 h2 => absurd (lt_of_le_of_lt h1 h2) (show ¬ (1 : Nat) < 1 by omega),
        fun q hq r hr => by
          have h1 : (1#usize : Std.Usize).val = 1 := rfl
          change r < 1 at hr
          have : r = 0 := by omega
          subst this
          rw [(hinit0 q hq).1, (hinit0 q hq).2]; omega⟩ hl1
    rintro ⟨sc, rem⟩ cf ⟨hrem1, hrem_le, hsceq, hz0, hinv, hrg⟩ hbody
    dsimp only at hrem1 hrem_le hsceq hz0 hinv hrg hbody
    generalize sc.gw.wc_l = v1 at hsceq
    generalize sc.gw.wc_h = v2 at hsceq
    subst hsceq
    unfold u2rs.gw3.Search.wc_prep_loop1.body at hbody
    simp only [lift, bind_ok] at hbody
    have hfv : (UScalar.cast UScalarTy.Usize s2.gw.w_full).val = s2.gw.w_full.val := by
      rw [U2rs.WalkTables.u32_cast_usize_val]
    by_cases hrle : rem <= UScalar.cast UScalarTy.Usize s2.gw.w_full
    · simp only [hrle, ite_true] at hbody
      have hrle' : rem.val ≤ s2.gw.w_full.val := by rw [← hfv]; exact hrle
      obtain ⟨sc1, hwe, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
      obtain ⟨rem1, hrem1_ok, hbody⟩ := U2rs.WalkTables.bind_eq_ok hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hrem1v : rem1.val = rem.val + 1 := usize_add_ok_wc rem 1#usize hrem1_ok
      unfold u2rs.gw3.Search.wc_entry at hwe
      obtain ⟨tz, htz, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      simp only [lift, bind_ok] at hwe
      obtain ⟨rm1, hrm1, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a, ha, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i2, hi2, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a1, ha1, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i3, hi3, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i4, hi4, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a2, fb0⟩, hfb0, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a3, ha3, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a4, ha4, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i5, hi5, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a5, ha5, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i6, hi6, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i7, hi7, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a6, fb1⟩, hfb1, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a7, ha7, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a9, ha9, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i8, hi8, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a10, ha10, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i9, hi9, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i10, hi10, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a11, fb2⟩, hfb2, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a12, ha12, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a14, ha14, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i11, hi11, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a15, ha15, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i12, hi12, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i13, hi13, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a16, fb3⟩, hfb3, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a17, ha17, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a19, ha19, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i14, hi14, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a20, ha20, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i15, hi15, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i16, hi16, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a21, fb4⟩, hfb4, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a22, ha22, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a24, ha24, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i17, hi17, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a25, ha25, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i18, hi18, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨i19, hi19, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨⟨a26, fb5⟩, hfb5, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      obtain ⟨a27, ha27, hwe⟩ := U2rs.WalkTables.bind_eq_ok hwe
      replace hwe := Aeneas.Std.Result.ok_injective hwe
      subst hwe
      obtain ⟨tz', htz', htz_nz⟩ := usize_trailing_zeros_spec rem
      rw [htz'] at htz; replace htz := Aeneas.Std.Result.ok_injective htz; subst htz
      obtain ⟨htz_nb, htz_bit, htz_low⟩ := htz_nz (by omega)
      have ho_v : (UScalar.cast UScalarTy.Usize tz').val = tz'.val := by
        rw [UScalar.cast_val_eq]
        have nb : System.Platform.numBits ≤ 64 := by rcases System.Platform.numBits_eq with h | h <;> omega
        refine Nat.mod_eq_of_lt (lt_of_lt_of_le (show tz'.val < 2 ^ 32 by omega) (Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> simp [UScalarTy.numBits, h])))
      have hfull_eq : s2.gw.w_full.val = s.gw.w_full.val := by rw [e_full]
      have hk_eq : s2.gw.w_k.val = s.gw.w_k.val := by rw [e_k]
      have hrm1v : rm1.val = rem.val - 1 := usize_sub_ok_wc rem 1#usize hrm1
      have hrem_bit : rem.val.testBit tz'.val = true := htz_bit
      have hrm_lt_pow : rem.val < 2 ^ s2.gw.w_k.val := by rw [hk_eq]; omega
      have hlt_k : tz'.val < s2.gw.w_k.val := by
        by_contra hge
        have hf : rem.val.testBit tz'.val = false :=
          Nat.testBit_eq_false_of_lt (lt_of_lt_of_le hrm_lt_pow (Nat.pow_le_pow_right (by omega) (by omega)))
        rw [hrem_bit] at hf; cases hf
      have hrm_lt64 : rem.val < 1024 := lt_of_lt_of_le hrm_lt_pow (by
        have : 2 ^ s2.gw.w_k.val ≤ 2 ^ 10 := Nat.pow_le_pow_right (by omega) (by omega)
        omega)
      have htz_lt8 : tz'.val < 10 := by omega
      have hr0_lt : (rem &&& rm1).val < rem.val :=
        (usize_clear_lsb_of_low rem rm1 tz' (by omega) hrm1v htz_bit htz_low).1
      have hfb0p := array_index_mut_ok_wc v1 0#usize (by decide) hfb0
      have hfb1p := array_index_mut_ok_wc v2 0#usize (by decide) hfb1
      have hfb2p := array_index_mut_ok_wc (fb0 a3) 1#usize (by decide) hfb2
      have hfb3p := array_index_mut_ok_wc (fb1 a7) 1#usize (by decide) hfb3
      have hfb4p := array_index_mut_ok_wc (fb2 a12) 2#usize (by decide) hfb4
      have hfb5p := array_index_mut_ok_wc (fb3 a17) 2#usize (by decide) hfb5
      have ha3e := array_update_ok_wc a2 rem i4 hrm_lt64 ha3
      have ha7e := array_update_ok_wc a6 rem i7 hrm_lt64 ha7
      have ha12e := array_update_ok_wc a11 rem i10 hrm_lt64 ha12
      have ha17e := array_update_ok_wc a16 rem i13 hrm_lt64 ha17
      have ha22e := array_update_ok_wc a21 rem i16 hrm_lt64 ha22
      have ha27e := array_update_ok_wc a26 rem i19 hrm_lt64 ha27
      have hi4v := imin_val_wc hi4; have hi7v := imax_val_wc hi7
      have hi10v := imin_val_wc hi10; have hi13v := imax_val_wc hi13
      have hi16v := imin_val_wc hi16; have hi19v := imax_val_wc hi19
      have hi3e : i3 = (s2.gw.wc_bmx.val[0]!).val[tz'.val]! := by
        rw [array_index_ok_wc a1 _ (by rw [ho_v]; show tz'.val < 10; omega) hi3, array_index_ok_wc s2.gw.wc_bmx 0#usize (by decide) ha1, ho_v]
        rfl
      have hi6e : i6 = (s2.gw.wc_bmn.val[0]!).val[tz'.val]! := by
        rw [array_index_ok_wc a5 _ (by rw [ho_v]; show tz'.val < 10; omega) hi6, array_index_ok_wc s2.gw.wc_bmn 0#usize (by decide) ha5, ho_v]
        rfl
      have hi9e : i9 = (s2.gw.wc_bmx.val[1]!).val[tz'.val]! := by
        rw [array_index_ok_wc a10 _ (by rw [ho_v]; show tz'.val < 10; omega) hi9, array_index_ok_wc s2.gw.wc_bmx 1#usize (by decide) ha10, ho_v]
        rfl
      have hi12e : i12 = (s2.gw.wc_bmn.val[1]!).val[tz'.val]! := by
        rw [array_index_ok_wc a15 _ (by rw [ho_v]; show tz'.val < 10; omega) hi12, array_index_ok_wc s2.gw.wc_bmn 1#usize (by decide) ha15, ho_v]
        rfl
      have hi15e : i15 = (s2.gw.wc_bmx.val[2]!).val[tz'.val]! := by
        rw [array_index_ok_wc a20 _ (by rw [ho_v]; show tz'.val < 10; omega) hi15, array_index_ok_wc s2.gw.wc_bmx 2#usize (by decide) ha20, ho_v]
        rfl
      have hi18e : i18 = (s2.gw.wc_bmn.val[2]!).val[tz'.val]! := by
        rw [array_index_ok_wc a25 _ (by rw [ho_v]; show tz'.val < 10; omega) hi18, array_index_ok_wc s2.gw.wc_bmn 2#usize (by decide) ha25, ho_v]
        rfl
      have hr0v : (rem &&& rm1).val = rem.val &&& rm1.val := by
        show (rem &&& rm1).bv.toNat = rem.bv.toNat &&& rm1.bv.toNat
        rw [UScalar.bv_and, BitVec.toNat_and]
      have hsub : ∀ o', (rem &&& rm1).val.testBit o' = true → rem.val.testBit o' = true := by
        intro o' h
        rw [hr0v, Nat.testBit_and] at h
        cases hr : rem.val.testBit o'
        · rw [hr] at h; simp at h
        · rfl
      have z0 : (0#usize).val = 0 := rfl
      have z1 : (1#usize).val = 1 := rfl
      have z2 : (2#usize).val = 2 := rfl
      have hi2e : i2 = (v1.val[0]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi2,
          array_index_ok_wc v1 0#usize (by decide) ha]
        rfl
      have hi5e : i5 = (v2.val[0]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a4 (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi5,
          array_index_ok_wc v2 0#usize (by decide) ha4]
        rfl
      have hi8e : i8 = (v1.val[1]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a9 (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi8,
          array_index_ok_wc (fb0 a3) 1#usize (by decide) ha9, hfb0p.2 a3]
        simp only [Std.Array.set_val_eq, z0, z1, z2]
        simp (disch := first | decide | omega) only [gs_ne]
      have hi11e : i11 = (v2.val[1]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a14 (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi11,
          array_index_ok_wc (fb1 a7) 1#usize (by decide) ha14, hfb1p.2 a7]
        simp only [Std.Array.set_val_eq, z0, z1, z2]
        simp (disch := first | decide | omega) only [gs_ne]
      have hi14e : i14 = (v1.val[2]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a19 (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi14,
          array_index_ok_wc (fb2 a12) 2#usize (by decide) ha19, hfb2p.2 a12, hfb0p.2 a3]
        simp only [Std.Array.set_val_eq, z0, z1, z2]
        simp (disch := first | decide | omega) only [gs_ne]
      have hi17e : i17 = (v2.val[2]!).val[(rem &&& rm1).val]! := by
        rw [array_index_ok_wc a24 (rem &&& rm1) (by show (rem &&& rm1).val < 1024; omega) hi17,
          array_index_ok_wc (fb3 a17) 2#usize (by decide) ha24, hfb3p.2 a17, hfb1p.2 a7]
        simp only [Std.Array.set_val_eq, z0, z1, z2]
        simp (disch := first | decide | omega) only [gs_ne]
      have hcr : ∀ q < 3, ∀ i < s2.gw.w_m.val, -100 ≤ U2rs.WalkTables.axCoord q (s2.gw.w_cell.val[i]!).val.toNat ∧
          U2rs.WalkTables.axCoord q (s2.gw.w_cell.val[i]!).val.toNat ≤ 100 := by
        intro q hq i hi
        have hc : s2.gw.w_m.val = s.gw.w_m.val := by rw [e_m]
        have hcl : s2.gw.w_cell.val[i]! = s.gw.w_cell.val[i]! := by rw [e_cell]
        have h := hcell i (by omega)
        rw [hcl]
        exact coord_rng q _ hq (by omega)
      refine ⟨show 1 ≤ rem1.val by omega, show rem1.val ≤ s2.gw.w_full.val + 1 by omega, rfl, ?_, ?_, ?_⟩
      · intro q hq
        have z0 : (0#usize).val = 0 := rfl
        have z1 : (1#usize).val = 1 := rfl
        have z2 : (2#usize).val = 2 := rfl
        have hlf := hfb4p.2 a22; have hhf := hfb5p.2 a27
        rw [hfb2p.2 a12, hfb0p.2 a3] at hlf; rw [hfb3p.2 a17, hfb1p.2 a7] at hhf
        dsimp only; rw [hlf, hhf]
        rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
        · try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [ha3e, ha7e]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [hfb0p.1, hfb1p.1]
          exact hz0 0 (by decide)
        · try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [ha12e, ha17e]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [hfb2p.1, hfb3p.1, hfb0p.2 a3, hfb1p.2 a7]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          exact hz0 1 (by decide)
        · try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [ha22e, ha27e]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          rw [hfb4p.1, hfb5p.1, hfb2p.2 a12, hfb3p.2 a17, hfb0p.2 a3, hfb1p.2 a7]
          try simp only [Std.Array.set_val_eq, z0, z1, z2]
          try simp (disch := first | (simp [Std.Array.length_eq]; done) | (simp [Std.Array.length_eq]; omega) | omega) only [gs_ne, gs_self]
          exact hz0 2 (by decide)
      · intro q hq r hr1 hr2
        have hlf := hfb4p.2 a22; have hhf := hfb5p.2 a27
        rw [hfb2p.2 a12, hfb0p.2 a3] at hlf; rw [hfb3p.2 a17, hfb1p.2 a7] at hhf
        dsimp only; rw [hlf, hhf]
        by_cases hreq : r = rem.val
        · subst hreq
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
          · rw [arr3_get0, arr3_get0, ha3e, ha7e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a2.val.length; rw [a2.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a6.val.length; rw [a6.property]; show rem.val < 1024; omega)]
            refine ⟨step_lo s2 0 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i2.val i3.val i4.val hi4v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi3e]; exact (hbox2 0 (by decide) tz'.val hlt_k i hi hb).2)
              (fun h0 => ⟨by rw [hi2e, h0]; exact (hz0 0 (by decide)).1, fun i hi _ => (hcr 0 (by decide) i hi).2⟩)
              (fun h0 => by rw [hi2e]; exact (hinv 0 (by decide) (rem &&& rm1).val (by omega) hr0_lt).1)
              hsub,
              step_hi s2 0 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i5.val i6.val i7.val hi7v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi6e]; exact (hbox2 0 (by decide) tz'.val hlt_k i hi hb).1)
              (fun h0 => ⟨by rw [hi5e, h0]; exact (hz0 0 (by decide)).2, fun i hi _ => (hcr 0 (by decide) i hi).1⟩)
              (fun h0 => by rw [hi5e]; exact (hinv 0 (by decide) (rem &&& rm1).val (by omega) hr0_lt).2)
              hsub⟩
          · rw [arr3_get1, arr3_get1, ha12e, ha17e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a11.val.length; rw [a11.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a16.val.length; rw [a16.property]; show rem.val < 1024; omega)]
            refine ⟨step_lo s2 1 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i8.val i9.val i10.val hi10v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi9e]; exact (hbox2 1 (by decide) tz'.val hlt_k i hi hb).2)
              (fun h0 => ⟨by rw [hi8e, h0]; exact (hz0 1 (by decide)).1, fun i hi _ => (hcr 1 (by decide) i hi).2⟩)
              (fun h0 => by rw [hi8e]; exact (hinv 1 (by decide) (rem &&& rm1).val (by omega) hr0_lt).1)
              hsub,
              step_hi s2 1 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i11.val i12.val i13.val hi13v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi12e]; exact (hbox2 1 (by decide) tz'.val hlt_k i hi hb).1)
              (fun h0 => ⟨by rw [hi11e, h0]; exact (hz0 1 (by decide)).2, fun i hi _ => (hcr 1 (by decide) i hi).1⟩)
              (fun h0 => by rw [hi11e]; exact (hinv 1 (by decide) (rem &&& rm1).val (by omega) hr0_lt).2)
              hsub⟩
          · rw [arr3_get2, arr3_get2, ha22e, ha27e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a21.val.length; rw [a21.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a26.val.length; rw [a26.property]; show rem.val < 1024; omega)]
            refine ⟨step_lo s2 2 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i14.val i15.val i16.val hi16v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi15e]; exact (hbox2 2 (by decide) tz'.val hlt_k i hi hb).2)
              (fun h0 => ⟨by rw [hi14e, h0]; exact (hz0 2 (by decide)).1, fun i hi _ => (hcr 2 (by decide) i hi).2⟩)
              (fun h0 => by rw [hi14e]; exact (hinv 2 (by decide) (rem &&& rm1).val (by omega) hr0_lt).1)
              hsub,
              step_hi s2 2 s2.gw.w_k.val rem.val (rem &&& rm1).val tz'.val i17.val i18.val i19.val hi19v
              hlt_k hrem_bit
              (fun i hi hb => by rw [hi18e]; exact (hbox2 2 (by decide) tz'.val hlt_k i hi hb).1)
              (fun h0 => ⟨by rw [hi17e, h0]; exact (hz0 2 (by decide)).2, fun i hi _ => (hcr 2 (by decide) i hi).1⟩)
              (fun h0 => by rw [hi17e]; exact (hinv 2 (by decide) (rem &&& rm1).val (by omega) hr0_lt).2)
              hsub⟩
        · have hrlt : r < rem.val := by
            have h : r < rem1.val := hr2
            omega
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
          · rw [arr3_get0, arr3_get0, ha3e, ha7e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb0p.1, hfb1p.1]
            exact hinv 0 (by decide) r hr1 hrlt
          · rw [arr3_get1, arr3_get1, ha12e, ha17e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb2p.1, hfb3p.1, hfb0p.2 a3, hfb1p.2 a7]
            simp (disch := first | decide | omega) only [Std.Array.set_val_eq, z0, z1, z2, gs_ne]
            exact hinv 1 (by decide) r hr1 hrlt
          · rw [arr3_get2, arr3_get2, ha22e, ha27e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb4p.1, hfb5p.1, hfb2p.2 a12, hfb3p.2 a17,
              hfb0p.2 a3, hfb1p.2 a7]
            simp (disch := first | decide | omega) only [Std.Array.set_val_eq, z0, z1, z2, gs_ne]
            exact hinv 2 (by decide) r hr1 hrlt
      · intro q hq r hr
        have hlf := hfb4p.2 a22; have hhf := hfb5p.2 a27
        rw [hfb2p.2 a12, hfb0p.2 a3] at hlf; rw [hfb3p.2 a17, hfb1p.2 a7] at hhf
        dsimp only; rw [hlf, hhf]
        have z0 : (0#usize).val = 0 := rfl
        have z1 : (1#usize).val = 1 := rfl
        have z2 : (2#usize).val = 2 := rfl
        by_cases hreq : r = rem.val
        · subst hreq
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
          · rw [arr3_get0, arr3_get0, ha3e, ha7e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a2.val.length; rw [a2.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a6.val.length; rw [a6.property]; show rem.val < 1024; omega)]
            have x := (hrg 0 (by decide) (rem &&& rm1).val hr0_lt)
            rw [← hi2e, ← hi5e] at x
            refine ⟨by rw [hi4v]; exact le_trans (min_le_left _ _) x.1, by rw [hi7v]; exact le_trans x.2 (le_max_left _ _)⟩
          · rw [arr3_get1, arr3_get1, ha12e, ha17e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a11.val.length; rw [a11.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a16.val.length; rw [a16.property]; show rem.val < 1024; omega)]
            have x := (hrg 1 (by decide) (rem &&& rm1).val hr0_lt)
            rw [← hi8e, ← hi11e] at x
            refine ⟨by rw [hi10v]; exact le_trans (min_le_left _ _) x.1, by rw [hi13v]; exact le_trans x.2 (le_max_left _ _)⟩
          · rw [arr3_get2, arr3_get2, ha22e, ha27e]
            simp only [Std.Array.set_val_eq]
            rw [gs_self _ _ _ (by show rem.val < a21.val.length; rw [a21.property]; show rem.val < 1024; omega),
              gs_self _ _ _ (by show rem.val < a26.val.length; rw [a26.property]; show rem.val < 1024; omega)]
            have x := (hrg 2 (by decide) (rem &&& rm1).val hr0_lt)
            rw [← hi14e, ← hi17e] at x
            refine ⟨by rw [hi16v]; exact le_trans (min_le_left _ _) x.1, by rw [hi19v]; exact le_trans x.2 (le_max_left _ _)⟩
        · have hrlt : r < rem.val := by
            have h : r < rem1.val := hr
            omega
          rcases (show q = 0 ∨ q = 1 ∨ q = 2 by omega) with rfl | rfl | rfl
          · rw [arr3_get0, arr3_get0, ha3e, ha7e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb0p.1, hfb1p.1]
            exact hrg 0 (by decide) r hrlt
          · rw [arr3_get1, arr3_get1, ha12e, ha17e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb2p.1, hfb3p.1, hfb0p.2 a3, hfb1p.2 a7]
            simp (disch := first | decide | omega) only [Std.Array.set_val_eq, z0, z1, z2, gs_ne]
            exact hrg 1 (by decide) r hrlt
          · rw [arr3_get2, arr3_get2, ha22e, ha27e]
            simp only [Std.Array.set_val_eq]
            rw [gs_ne _ _ _ _ hreq, gs_ne _ _ _ _ hreq, hfb4p.1, hfb5p.1, hfb2p.2 a12, hfb3p.2 a17,
              hfb0p.2 a3, hfb1p.2 a7]
            simp (disch := first | decide | omega) only [Std.Array.set_val_eq, z0, z1, z2, gs_ne]
            exact hrg 2 (by decide) r hrlt
    · simp only [hrle, ite_false] at hbody
      replace hbody := Aeneas.Std.Result.ok_injective hbody
      subst hbody
      have hreq : rem.val = s2.gw.w_full.val + 1 := by
        have : ¬ (rem.val ≤ s2.gw.w_full.val) := by rw [← hfv]; exact hrle
        omega
      exact ⟨_, rfl, rfl, fun q hq => ⟨(hz0 q hq).1, (hz0 q hq).2, fun r hr hne =>
        hinv q hq r (by omega) (by
          have h : r ≤ s2.gw.w_full.val := hr
          rw [hreq]; omega), fun r hr => hrg q hq r (by
          have h : r ≤ s2.gw.w_full.val := hr
          rw [hreq]; omega)⟩⟩
  exact U2rs.WalkTables.wc_prep_spec s hloop0 hloop1 hok

end U2rs.WalkDfs
