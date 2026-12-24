import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
import U2rs.Proofs.Aot.Part1

/-! Part 2 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

theorem site_below_spec (m : Std.U64) (lb none1 : Std.I32) (h0 : 0 ≤ lb.val) (h63 : lb.val ≤ 63) :
    u2rs.cfg.site_below m lb none1 ⦃ r => (r.val = none1.val ∨ (-32 ≤ r.val ∧ r.val ≤ 31)) ∧
      ∀ k : Nat, k < lb.val.toNat → m.bv.getLsbD k = true → (k : Int) - 32 ≤ r.val ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.site_below
  have hsh := shl1_bv lb h0 h63
  step as ⟨i, hi⟩
  have hi0 : 1 ≤ i.val := one_le_of_shl i lb.val.toNat (by omega) hi
  step as ⟨i1, hi1⟩
  have hones := ones_of_shl i i1 lb.val.toNat (by omega) hi hi1 hi0
  step as ⟨below, hbelow⟩
  have hbb : below.bv = m.bv &&& i1.bv := by
    have := hbelow
    exact (by simpa [UScalar.val] using congrArg (fun x : Std.U64 => x.bv) (UScalar.eq_of_val_eq this))
  split
  · rename_i hb0
    have hne : below.bv ≠ 0 := by
      intro h0'
      have e : below = 0#u64 := UScalar.eq_of_val_eq (by simp [UScalar.val, h0'])
      simp [e] at hb0
    have hlt : Nat.log 2 below.bv.toNat < 64 := Nat.log_lt_of_lt_pow (fun h0' => hne (BitVec.eq_of_toNat_eq (by simpa using h0'))) (by
      have := below.bv.isLt; simpa using this)
    step with lz64_spec below hne as ⟨i2, hi2⟩
    step*
    all_goals try scalar_tac
    refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
    intro k hk hmk
    have hbit : below.bv.getLsbD k = true := by
      rw [hbb, BitVec.getLsbD_and, hmk, hones k (by omega)]
      simp [hk]
    have hbt : Nat.testBit below.bv.toNat k = true := hbit
    have hnz : below.bv.toNat ≠ 0 := fun h0' => hne (BitVec.eq_of_toNat_eq (by simpa using h0'))
    have hk2 : k ≤ Nat.log 2 below.bv.toNat :=
      Nat.le_log_of_pow_le (by norm_num) (two_pow_le_of_testBit k _ hbt)
    omega
  · rename_i hb0
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    intro k hk hmk
    exfalso
    apply hb0
    have hbit : below.bv.getLsbD k = true := by
      rw [hbb, BitVec.getLsbD_and, hmk, hones k (by omega)]
      simp [hk]
    have hne : below.bv ≠ 0 := by
      intro h0'
      rw [h0'] at hbit
      simp at hbit
    have e : below ≠ 0#u64 := by
      intro he; apply hne; rw [he]; rfl
    exact bne_iff_ne.mpr e

/-- a bit of `above_bits` comes from the bit of `m` above `hb` -/
theorem above_bits_spec (m : Std.U64) (hb : Std.I32) (h0 : 0 ≤ hb.val) (h63 : hb.val ≤ 63) :
    u2rs.cfg.above_bits m hb ⦃ a => ∀ j : Nat, m.bv.getLsbD (j + hb.val.toNat + 1) = true →
      a.bv.getLsbD j = true ⦄ := by
  unfold u2rs.cfg.above_bits
  split
  · simp only [WP.spec_ok]
    intro j hj
    exfalso
    have hlt := BitVec.lt_of_getLsbD hj
    have hge : (63 : Int) ≤ hb.val := by scalar_tac
    omega
  · step as ⟨i, hi⟩
    step as ⟨a, ha⟩
    rename_i j hj
    have hlt := BitVec.lt_of_getLsbD hj
    have hie : (i.val).toNat = hb.val.toNat + 1 := by omega
    have hjj : m.bv.getLsbD ((hb.val.toNat + 1) + j) = true := by
      rw [show (hb.val.toNat + 1) + j = j + hb.val.toNat + 1 by omega]; exact hj
    rw [ha, BitVec.getLsbD_ushiftRight, hie, hjj]

/-- `tz64` of a non-zero word is a bit index below 64, and it is at most the index of any set bit -/
theorem tz64_spec (x : Std.U64) (h : x.bv ≠ 0) :
    u2rs.cfg.tz64 x ⦃ r => 0 ≤ r.val ∧ r.val < 64 ∧ ∀ k : Nat, x.bv.getLsbD k = true → r.val ≤ (k : Int) ⦄ := by
  unfold u2rs.cfg.tz64
  obtain ⟨n, hn, hp1, _⟩ := StdSpecs.u64_trailing_zeros_spec x
  have hxv : x.val ≠ 0 := fun h0 => h (BitVec.eq_of_toNat_eq (by simpa using h0))
  obtain ⟨hlt, _, h3⟩ := hp1 hxv
  have key : (UScalar.hcast IScalarTy.I32 n).val = (n.val : Int) := by
    rw [UScalar.hcast_val_eq]
    have hsmall : n.val < 2 ^ 31 := by omega
    simp only [IScalarTy.numBits]
    simp only [Int.bmod]
    norm_num
    split_ifs <;> omega
  rw [hn]
  simp only [bind_ok, WP.spec_ok]
  refine ⟨by omega, by omega, fun k hk => ?_⟩
  have hnk : n.val ≤ k := by
    by_contra hc
    have := h3 k (by omega)
    rw [hk] at this
    exact absurd this (by simp)
  omega

/-- `site_above`: the lowest set bit above `hb` is at most the coordinate of any set bit above -/
theorem site_above_spec (m : Std.U64) (hb none1 : Std.I32) (h0 : 0 ≤ hb.val) (h63 : hb.val ≤ 63) :
    u2rs.cfg.site_above m hb none1 ⦃ r => (r.val = none1.val ∨ (-32 ≤ r.val ∧ r.val ≤ 95)) ∧
      ∀ k : Nat, hb.val < k → k < 64 → m.bv.getLsbD k = true → r.val ≤ (k : Int) - 32 ∧ r.val ≤ 31 ⦄ := by
  unfold u2rs.cfg.site_above
  have hab := above_bits_spec m hb h0 h63
  step as ⟨a, ha⟩
  split
  · rename_i hnz
    have hane : a.bv ≠ 0 := by
      intro h0'
      have e : a = 0#u64 := UScalar.eq_of_val_eq (by simp [UScalar.val, h0'])
      simp [e] at hnz
    step as ⟨i, hi⟩
    step with tz64_spec a hane as ⟨t, ht0, ht1, ht⟩
    step*
    all_goals try scalar_tac
    refine ⟨Or.inr ⟨by omega, by omega⟩, ?_⟩
    intro k hk hk64 hmk
    have hj : a.bv.getLsbD (k - hb.val.toNat - 1) = true :=
      ha (k - hb.val.toNat - 1) (by rw [show k - hb.val.toNat - 1 + hb.val.toNat + 1 = k by omega]; exact hmk)
    have htk := ht (k - hb.val.toNat - 1) hj
    omega
  · rename_i hz
    simp only [WP.spec_ok]
    refine ⟨by simp, ?_⟩
    intro k hk hk64 hmk
    exfalso
    apply hz
    have hj : a.bv.getLsbD (k - hb.val.toNat - 1) = true :=
      ha (k - hb.val.toNat - 1) (by rw [show k - hb.val.toNat - 1 + hb.val.toNat + 1 = k by omega]; exact hmk)
    apply bne_iff_ne.mpr
    intro he
    rw [he] at hj
    simp at hj

/-- `cfg::trav` is the L42 travel `trav` (for coordinates of small size: no overflow) -/
theorem trav_spec (c0 ct l h : Std.I32) (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -100 ≤ l.val ∧ l.val ≤ 100) (hh : -100 ≤ h.val ∧ h.val ≤ 100) :
    u2rs.cfg.trav c0 ct l h ⦃ r => r.val = L42.trav c0.val ct.val l.val h.val ⦄ := by
  unfold u2rs.cfg.trav L42.trav
  step*
  all_goals omega

/-- `cfg::imin` is the minimum -/
theorem imin_spec (a b : Std.I32) : u2rs.cfg.imin a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold u2rs.cfg.imin
  split
  · rename_i h1
    simp only [WP.spec_ok]
    have : a.val < b.val := by scalar_tac
    omega
  · rename_i h1
    simp only [WP.spec_ok]
    have : b.val ≤ a.val := by scalar_tac
    omega

/-- The bridge: `multi_need` is at most the travel of the box widened by any site `v` whose bit is set in
the mask `m` (the mask holds the coordinates of all the sites of the obligation, `MaskOk`). -/
theorem multi_need_le (m : Std.U64) (c0 ct l h t0 : Std.I32)
    (hc0 : -100 ≤ c0.val ∧ c0.val ≤ 100) (hct : -100 ≤ ct.val ∧ ct.val ≤ 100)
    (hl : -32 ≤ l.val) (hlh : l.val ≤ h.val) (hh : h.val ≤ 31)
    (ht0 : t0.val = L42.trav c0.val ct.val l.val h.val)
    (v : Int) (hv1 : -32 ≤ v) (hv2 : v ≤ 31) (hbit : m.bv.getLsbD (v + 32).toNat = true) :
    u2rs.search.Search.multi_need m c0 ct l h t0 ⦃ r => r.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) ⦄ := by
  unfold u2rs.search.Search.multi_need
  step as ⟨lb, hlb⟩
  step as ⟨hb, hhb⟩
  have hlb0 : 0 ≤ lb.val := by omega
  have hlb63 : lb.val ≤ 63 := by omega
  have hhb63 : hb.val ≤ 63 := by omega
  have hwin := win_mask_bits lb hb hlb0 (by omega) hhb63
  step with shr64_bv m lb hlb0 hlb63 as ⟨i, hi⟩
  step with hwin as ⟨i1, hi1⟩
  step as ⟨inside, hin⟩
  split
  · rename_i hne
    simp only [WP.spec_ok]
    rw [ht0]
    exact trav_mono _ _ _ _ _ _ (by omega) (by omega)
  · rename_i hz
    have hout : v < l.val ∨ h.val < v := by
      by_contra hc
      push_neg at hc
      apply hz
      apply bne_iff_ne.mpr
      intro he
      have hj : (v + 32 - lb.val).toNat < 64 := by omega
      have e1 : lb.val.toNat + (v + 32 - lb.val).toNat = (v + 32).toNat := by omega
      have hinb : inside.bv = i.bv &&& i1.bv := by
        exact (by simpa [UScalar.val] using congrArg (fun x : Std.U64 => x.bv) (UScalar.eq_of_val_eq hin))
      have hbitj : inside.bv.getLsbD (v + 32 - lb.val).toNat = true := by
        rw [hinb, BitVec.getLsbD_and, hi, BitVec.getLsbD_ushiftRight, e1, hbit, hi1 _ hj]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        refine ⟨trivial, ?_⟩
        have hc1 : l.val ≤ v := hc.1
        have hc2 : v ≤ h.val := hc.2
        omega
      have h0' : inside.bv = 0 := by rw [he]; rfl
      rw [h0'] at hbitj
      simp at hbitj
    have hsbS := site_below_spec m lb 100000#i32 hlb0 hlb63
    have hsaS := site_above_spec m hb 100000#i32 (by omega) hhb63
    step with hsbS as ⟨sb, hsb1, hsb2⟩
    step with hsaS as ⟨sa, hsa1, hsa2⟩
    step as ⟨bst, hbst⟩
    all_goals try scalar_tac
    rcases hout with hlt | hgt
    · have hk := hsb2 (v + 32).toNat (by omega) hbit
      split
      · rename_i hsbt
        have sbN : sb.val ≠ 100000 := by
          intro h1; apply (bne_iff_ne.mp hsbt); apply IScalar.eq_of_val_eq; simpa using h1
        step with trav_spec c0 ct sb h hc0 hct (by rcases hsb1 with h1 | h1 <;> omega) (by omega) as ⟨t2, ht2⟩
        step with imin_spec bst t2 as ⟨bst1, hbst1⟩
        have key : L42.trav c0.val ct.val sb.val h.val ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) :=
          trav_mono _ _ _ _ _ _ (by omega) (by omega)
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst1 t3 as ⟨r, hr⟩
          omega
        · simp only [WP.spec_ok]
          omega
      · rename_i hsbf
        exfalso
        have hs : sb.val = 100000 := by simpa using hsbf
        omega
    · have hk := hsa2 (v + 32).toNat (by omega) (by omega) hbit
      have hkv : sa.val ≤ v := by omega
      have tgt : L42.trav c0.val ct.val (min l.val v) (max h.val v) = L42.trav c0.val ct.val (min l.val v) (max h.val v) := rfl
      have keyA : ∀ x : Int, x ≤ v → x ≤ 31 → L42.trav c0.val ct.val l.val x ≤ L42.trav c0.val ct.val (min l.val v) (max h.val v) := by
        intro x hx1 hx2
        exact trav_mono _ _ _ _ _ _ (by omega) (by omega)
      split
      · rename_i hsbt
        have sbN : sb.val ≠ 100000 := by
          intro h1; apply (bne_iff_ne.mp hsbt); apply IScalar.eq_of_val_eq; simpa using h1
        step with trav_spec c0 ct sb h hc0 hct (by rcases hsb1 with h1 | h1 <;> omega) (by omega) as ⟨t2, ht2⟩
        step with imin_spec bst t2 as ⟨bst1, hbst1⟩
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst1 t3 as ⟨r, hr⟩
          have := keyA sa.val hkv (by omega)
          omega
        · exfalso
          rename_i hsaf
          have hs : sa.val = 100000 := by simpa using hsaf
          omega
      · rename_i hsbf
        split
        · rename_i hsat
          have saN : sa.val ≠ 100000 := by
            intro h1; apply (bne_iff_ne.mp hsat); apply IScalar.eq_of_val_eq; simpa using h1
          step with trav_spec c0 ct l sa hc0 hct (by omega) (by rcases hsa1 with h1 | h1 <;> omega) as ⟨t3, ht3⟩
          step with imin_spec bst t3 as ⟨r, hr⟩
          have := keyA sa.val hkv (by omega)
          omega
        · exfalso
          rename_i hsaf
          have hs : sa.val = 100000 := by simpa using hsaf
          omega

/-! ## 7. The correspondence of one-site obligations (`PendNodup`) -/

/-- every L42 obligation of the list is non-empty and has no repeated site -/
def PendNodup (pl : List L42.Ob) : Prop := ∀ ob ∈ pl, ob ≠ [] ∧ ob.Nodup

/-- a non-empty list without repeats whose sites all equal `s` is `[s]` -/
theorem nodup_all_eq_singleton (C : List Nat) (s : Nat) (hne : C ≠ []) (hnd : C.Nodup)
    (hall : ∀ x ∈ C, x = s) : C = [s] := by
  cases C with
  | nil => exact absurd rfl hne
  | cons a t =>
    have ha : a = s := hall a (by simp)
    cases t with
    | nil => simp [ha]
    | cons b u =>
      have hb : b = s := hall b (by simp)
      have hn := (List.nodup_cons.mp hnd).1
      exact absurd (by simp [ha, hb]) hn

/-! ## 8. The loop `widen_lo` -/

/-- `widen_lo`: the axes `q >= q0` of `lo` are lowered to `c1` where `c1` is smaller -/
theorem widen_lo_spec (c1 lo : Array Std.I32 3#usize) (q0 : Std.Usize) (hq : q0.val ≤ 3) :
    u2rs.search.Search.widen_lo_loop c1 lo q0 ⦃ r => ∀ j < 3, (r.val[j]!).val =
      if q0.val ≤ j then min (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.widen_lo_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ q0.val ≤ p.2.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      if q0.val ≤ j ∧ j < p.2.val then min (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val)
  · rintro ⟨lo1, q1⟩ ⟨h3, hq0, hinv⟩
    simp only at h3 hq0 hinv ⊢
    unfold u2rs.search.Search.widen_lo_loop.body
    by_cases hlt : q1 < (3#usize)
    · simp only [hlt, ite_true]
      step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      have hl3c : c1.val.length = 3 := c1.property
      have hl3l : lo1.val.length = 3 := lo1.property
      have hq1 : q1.val < 3 := by scalar_tac
      have hiv : i.val = (c1.val[q1.val]!).val := by
        rw [hi, U2rs.gb _ _ (by omega)]
      have hi1v : i1.val = (lo1.val[q1.val]!).val := by
        rw [hi1, U2rs.gb _ _ (by omega)]
      have hlq : (lo1.val[q1.val]!).val = (lo.val[q1.val]!).val := by
        rw [hinv q1.val (by omega)]; simp
      split
      · rename_i hcl
        have hcl' : i.val < i1.val := by scalar_tac
        step as ⟨a, ha⟩
        step as ⟨q2, hq2⟩
        have hav : ∀ j < 3, (a.val[j]!).val = if j = q1.val then i.val else (lo1.val[j]!).val := by
          intro j hj
          rw [ha, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
          split <;> rfl
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hav j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          simp only [if_true]
          rw [hiv]
          split_ifs <;> omega
        · rw [if_neg hjq, hinv j hj]
          split_ifs <;> first | rfl | omega
      · rename_i hcl
        have hcl' : i1.val ≤ i.val := by scalar_tac
        step as ⟨q2, hq2⟩
        constructorm* _ ∧ _
        all_goals try omega
        intro j hj
        rw [hinv j hj]
        by_cases hjq : j = q1.val
        · subst hjq
          split_ifs <;> omega
        · split_ifs <;> first | rfl | omega
    · have hq3 : q1.val = 3 := by scalar_tac
      simp only [hlt, ite_false]
      simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj]
      simp [hq3, hj]
  · refine ⟨hq, le_refl _, fun j _ => by simp⟩

/-! ## 9. `need3_lo` and `need3_hi`: the one-site box of the obligations -/

/-- `widen_from` (for an obligation index `oi` different from the ray index): a one-site obligation widens
all three axes (`q0 = 0`), any other obligation widens nothing (`q0 = 3`). -/
theorem widen_from_spec (s : u2rs.search.Search) (cnt : Std.Usize) (oi : Std.I32) (hr : oi ≠ s.rayidx) :
    u2rs.search.Search.widen_from s cnt oi ⦃ q => (cnt.val = 1 → q.val = 0) ∧ (cnt.val ≠ 1 → q.val = 3) ⦄ := by
  unfold u2rs.search.Search.widen_from
  split
  · rename_i h1
    have hv : cnt.val = 1 := by rw [h1]; rfl
    simp only [WP.spec_ok]
    exact ⟨fun _ => rfl, fun h => absurd hv h⟩
  · rename_i h1
    have hv : cnt.val ≠ 1 := fun h => h1 (by scalar_tac)
    split
    · rename_i htx
      simp only [WP.spec_ok]
      exact ⟨fun h => absurd h hv, fun _ => rfl⟩
    · simp only [WP.spec_ok]
      exact ⟨fun h => absurd h hv, fun _ => rfl⟩

end Aot
end U2rs
