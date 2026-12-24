import U2rs.Proofs.Travel.Need3
/-! # `-aotc`, `-aotp`: `aot_ok` with the per-plane crossing and travel bounds never cuts

`PlaneState`: the crossing counts `crs` of a state are those of the placed chain of the node, and the number of
crossings the state requires of a mid-plane (`req`: 2 or 4, from the interior planes, `-stair`'s bad levels and
`-tau`'s `zr4`) is one the polygon makes.  `Travel/Req.lean` derives the latter from the rules of the maths. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

/-- the placed crossings of a plane, as the state counts them -/
def cr (s : Srch) (q : Nat) (p : Int) : Int := ((s.crs.val[q]!).val[(p + 32).toNat]!).val

/-- level `c` of axis `q` is marked bad -/
def badB (s : Srch) (q : Nat) (c : Int) : Prop := ((s.badl.val[q]!).val[(c + 32).toNat]!).val ≠ 0

instance (s : Srch) (q : Nat) (c : Int) : Decidable (badB s q c) := by unfold badB; infer_instance

/-- the number of crossings the search requires of the mid-plane `p` (C++: the requirement of `owed_plane`) -/
def req (s : Srch) (q : Nat) (p mn mx : Int) : Int :=
  let base : Int := if mn < p ∧ p < mx - 1 then 4 else 2
  let r1 : Int :=
    if s.c.stair = true ∧ base = 2 then
      if mx - mn = 1 then (if badB s q mn ∧ badB s q mx then 4 else 2)
      else if p = mn then (if badB s q mn then 4 else 2)
      else (if badB s q mx then 4 else 2)
    else base
  if q = 2 ∧ s.zr4.val ≠ 0 ∧ p = 0 then 4 else r1

theorem req_rng (s : Srch) (q : Nat) (p mn mx : Int) : 2 ≤ req s q p mn mx ∧ req s q p mn mx ≤ 4 := by
  unfold req; dsimp only; split_ifs <;> omega

/-- what `owed_plane` returns -/
def owedR (s : Srch) (q : Nat) (mn mx p : Int) : Int :=
  if p < mn ∨ mx ≤ p then 0 else owe (cr s q p) (req s q p mn mx)

/-- the lowest and the highest level of an axis known to the state -/
def mnS (s : Srch) (q : Nat) : Int := min (s.cmn.val[q]!).val (s.nlo.val[q]!).val
def mxS (s : Srch) (q : Nat) : Int := max (s.cmx.val[q]!).val (s.nhi.val[q]!).val

/-- the per-plane data of axis `q` at the node -/
structure PlaneState (s : Srch) (w : List Nat) (H T q : Nat) : Prop where
  mn_lo : -32 ≤ mnS s q
  mn_hi : mnS s q ≤ 31
  mx_lo : -32 ≤ mxS s q
  mx_hi : mxS s q ≤ 31
  hcr : ∀ p, mnS s q ≤ p → p < mxS s q → cr s q p = (crS (Gw w q) p (w.length - T) (H + T) : Int)
  hreq : ∀ p, mnS s q ≤ p → p < mxS s q → req s q p (mnS s q) (mxS s q) ≤ (crossCount w q p : Int)

theorem crS_le_len (G : Nat → Int) (p : Int) (a : Nat) : ∀ n, crS G p a n ≤ n
  | 0 => Nat.le_refl 0
  | n + 1 => by
    have := crS_le_len G p a n
    have : ecr G p (a + n) ≤ 1 := by unfold ecr; split <;> omega
    simp only [crS]; omega

theorem i32_and_one_val (x : Std.I32) (h : 0 ≤ x.val) : (x &&& 1#i32).val = x.val % 2 := by
  have hx_cond := @BitVec.toInt_eq_toNat_cond 32 x.bv
  have hx_val : x.val = x.bv.toInt := rfl
  have hx_lt : x.bv.toNat < 2 ^ 32 := x.bv.isLt
  have hx : x.val = (x.bv.toNat : Int) := by
    rw [hx_val, hx_cond] at h ⊢
    split_ifs at h ⊢ <;> omega
  have e : (x &&& 1#i32).val = (x.bv &&& 1#32).toInt := rfl
  have et : (x.bv &&& 1#32).toNat = x.bv.toNat % 2 := by
    rw [BitVec.toNat_and]
    exact Nat.and_one_is_mod _
  rw [e, BitVec.toInt_eq_toNat_cond, et, hx]
  split <;> omega

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

/-- **the owed crossings of a plane are made by the gap** -/
theorem owedR_le {q : Nat} (hq : q < 3) (hps : PlaneState s w H T q) (p : Int) :
    0 ≤ owedR s q (mnS s q) (mxS s q) p ∧ owedR s q (mnS s q) (mxS s q) p ≤ 4 ∧
      owedR s q (mnS s q) (mxS s q) p ≤ (crS (Gw w q) p H (w.length - T - H) : Int) := by
  unfold owedR
  split
  · exact ⟨le_refl _, by omega, by omega⟩
  · rename_i h
    push_neg at h
    have hcr := hps.hcr p h.1 h.2
    have hreq := hps.hreq p h.1 h.2
    have rng := req_rng s q p (mnS s q) (mxS s q)
    have hgap := hN.gap
    have hsplit := crS_add (Gw w q) p H (w.length - T - H) (H + T)
    rw [show w.length - T - H + (H + T) = w.length by omega, crS_shift Gw_per,
      show H + (w.length - T - H) = w.length - T by omega] at hsplit
    have hev := total_even (Gw_step hN.surv.1 hq) (Gw_per (w := w) (A := q)) p
    rw [crossCount_eq hN.surv.1] at hreq
    rw [hcr]
    unfold owe
    split <;> omega

theorem cr_nonneg {q : Nat} (hps : PlaneState s w H T q) (p : Int) (h1 : mnS s q ≤ p) (h2 : p < mxS s q) :
    0 ≤ cr s q p ∧ cr s q p ≤ maxN% := by
  rw [hps.hcr p h1 h2]
  have := crS_le_len (Gw w q) p (w.length - T) (H + T)
  have := hN.gap
  have := hN.lenMax
  omega

theorem owed_plane_spec (a : Std.Usize) (p mn mx : Std.I32) (ha : a.val < 3) (hps : PlaneState s w H T a.val)
    (hmn : mn.val = mnS s a.val) (hmx : mx.val = mxS s a.val) :
    u2rs.search.Search.owed_plane s a p mn mx ⦃ r => r.val = owedR s a.val mn.val mx.val p.val ⦄ := by
  have hmnl := hps.mn_lo
  have hmnh := hps.mn_hi
  have hmxl := hps.mx_lo
  have hmxh := hps.mx_hi
  unfold u2rs.search.Search.owed_plane
  have hm : massert ((p < mn) || ((p >= mx) || (a < 3#usize))) = ok () := by
    have : a < 3#usize := by scalar_tac
    simp [massert, this]
  rw [hm, bind_ok]
  unfold owedR
  split
  · rename_i h
    have h' : p.val < mn.val := by scalar_tac
    rw [WP.spec_ok, if_pos (Or.inl h')]; rfl
  · rename_i h1
    have h1' : mn.val ≤ p.val := by scalar_tac
    split
    · rename_i h
      have h' : mx.val ≤ p.val := by scalar_tac
      rw [WP.spec_ok, if_pos (Or.inr h')]; rfl
    · rename_i h2
      have h2' : p.val < mx.val := by scalar_tac
      rw [if_neg (show ¬ (p.val < mn.val ∨ mx.val ≤ p.val) by omega)]
      have lcrs : s.crs.val.length = 3 := s.crs.property
      have lbadl : s.badl.val.length = 3 := s.badl.property
      apply WP.spec_bind (IScalar.add_spec (x := p) (y := 32#i32) (by scalar_tac) (by scalar_tac))
      intro i hi
      have hi0 : 0 ≤ i.val := by scalar_tac
      apply WP.spec_bind (hcast_usize i hi0)
      intro i1 hi1'
      have hi1 : i1.val = (p.val + 32).toNat := by scalar_tac
      apply WP.spec_bind (Array.index_usize_spec s.crs a (by scalar_tac))
      intro a1 ha1
      have ea1 : s.crs.val[a.val]! = a1 := by rw [U2rs.gb _ _ (by omega), ha1]
      have la1 : a1.val.length = 64 := a1.property
      apply WP.spec_bind (Array.index_usize_spec a1 i1 (by scalar_tac))
      intro c hc
      have ec : c.val = cr s a.val p.val := by
        unfold cr; rw [ea1, ← hi1, U2rs.gb _ _ (by scalar_tac), hc]
      have hcb := cr_nonneg hN hps p.val (by rw [← hmn]; omega) (by rw [← hmx]; omega)
      rw [← ec] at hcb ⊢
      -- the requirement before `-stair`
      refine WP.spec_bind (Pₘ := fun r : Std.I32 =>
        r.val = if mn.val < p.val ∧ p.val < mx.val - 1 then 4 else 2) ?_ ?_
      · split
        · rename_i h
          have h' : mn.val < p.val := by scalar_tac
          apply WP.spec_bind (IScalar.sub_spec (x := mx) (y := 1#i32) (by scalar_tac) (by scalar_tac))
          intro i2 hi2
          have hi2' : i2.val = mx.val - 1 := by scalar_tac
          split
          · rename_i hh
            have : p.val < mx.val - 1 := by scalar_tac
            rw [WP.spec_ok, if_pos ⟨h', this⟩]; rfl
          · rename_i hh
            have : ¬ p.val < mx.val - 1 := by scalar_tac
            rw [WP.spec_ok, if_neg (fun k => this k.2)]; rfl
        · rename_i h
          have h' : ¬ mn.val < p.val := by scalar_tac
          rw [WP.spec_ok, if_neg (fun k => h' k.1)]; rfl
      intro r0 hr0
      have msub := IScalar.sub_spec (x := mx) (y := mn) (by scalar_tac) (by scalar_tac)
      -- the bad levels
      have lbadlq : a.val < s.badl.val.length := by omega
      obtain ⟨row, erow, hrow⟩ := wp_spec_to_exists (Array.index_usize_spec s.badl a (by scalar_tac))
      have erow' : s.badl.val[a.val]! = row := by rw [U2rs.gb _ _ lbadlq, hrow]
      have lrow : row.val.length = 64 := row.property
      have rd : ∀ (c' : Std.I32), -32 ≤ c'.val → c'.val ≤ 31 → ∃ (i4 : Std.I32) (i5 : Std.Usize) (v : Std.U8),
          c' + 32#i32 = ok i4 ∧ lift (IScalar.hcast .Usize i4) = ok i5 ∧ Array.index_usize row i5 = ok v ∧
          ((v != 0#u8) = true ↔ badB s a.val c'.val) := by
        intro c' l u
        obtain ⟨i4, e4, hi4⟩ := wp_spec_to_exists
          (IScalar.add_spec (x := c') (y := 32#i32) (by scalar_tac) (by scalar_tac))
        have hi40 : 0 ≤ i4.val := by scalar_tac
        obtain ⟨i5, e5, hi5'⟩ := wp_spec_to_exists (hcast_usize i4 hi40)
        have hi5 : i5.val = (c'.val + 32).toNat := by scalar_tac
        obtain ⟨v, ev, hv⟩ := wp_spec_to_exists (Array.index_usize_spec row i5 (by scalar_tac))
        refine ⟨i4, i5, v, e4, e5, ev, ?_⟩
        unfold badB
        rw [erow', ← hi5, U2rs.gb _ _ (by scalar_tac), ← hv, bne_iff_ne]
        constructor
        · intro h k; exact h (by scalar_tac)
        · intro h k; exact h (by rw [k]; rfl)
      have a3 : decide (a < 3#usize) = true := by
        rw [decide_eq_true_eq]; scalar_tac
      have mas : ∀ b : Bool, massert (b || decide (a < 3#usize)) = ok () := by
        intro b
        rw [a3, Bool.or_true]; rfl
      refine WP.spec_bind (Pₘ := fun r : Std.I32 => r.val =
        if s.c.stair = true ∧ r0.val = 2 then
          (if mx.val - mn.val = 1 then (if badB s a.val mn.val ∧ badB s a.val mx.val then 4 else 2)
           else if p.val = mn.val then (if badB s a.val mn.val then 4 else 2)
           else (if badB s a.val mx.val then 4 else 2))
        else r0.val) ?_ ?_
      · by_cases hst : s.c.stair = true
        swap
        · simp [hst]
        simp only [hst, ite_true, true_and]
        by_cases hr2 : r0 = 2#i32
        swap
        · have : r0.val ≠ 2 := fun k => hr2 (IScalar.eq_of_val_eq (by rw [k]; rfl))
          rw [if_neg hr2, WP.spec_ok, if_neg this]
        have hr2' : r0.val = 2 := by rw [hr2]; rfl
        rw [if_pos hr2, if_pos hr2']
        apply WP.spec_bind msub
        intro i2 hi2
        have hi2' : i2.val = mx.val - mn.val := by omega
        have m2 : ∀ b c : Bool, massert (b || (c || decide (a < 3#usize))) = ok () := by
          intro b c
          rw [a3, Bool.or_true, Bool.or_true]; rfl
        try simp only [mas, m2, bind_ok]
        by_cases h1w : i2 = 1#i32
        · have h1w' : mx.val - mn.val = 1 := by rw [← hi2', h1w]; rfl
          rw [if_pos h1w, if_pos h1w']
          obtain ⟨i4, i5, v, e1, e2, e3, hv⟩ := rd mn (by omega) (by omega)
          obtain ⟨i6, i7, v2, f1, f2, f3, hv2⟩ := rd mx (by omega) (by omega)
          rw [e1, bind_ok, e2, bind_ok, erow, bind_ok, e3, bind_ok]
          try simp only [mas, bind_ok]
          by_cases hb : (v != 0#u8) = true
          swap
          · rw [if_neg hb, WP.spec_ok, if_neg (fun k => hb (hv.2 k.1)), hr2']
          rw [if_pos hb, f1, bind_ok, f2, bind_ok, f3, bind_ok]
          by_cases hb2 : (v2 != 0#u8) = true
          · rw [if_pos hb2, WP.spec_ok, if_pos ⟨hv.1 hb, hv2.1 hb2⟩]; rfl
          · rw [if_neg hb2, WP.spec_ok, if_neg (fun k => hb2 (hv2.2 k.2)), hr2']
        · have h1w' : ¬ mx.val - mn.val = 1 := fun k => h1w (IScalar.eq_of_val_eq (show i2.val = (1#i32 : Std.I32).val by
            rw [hi2', k]; rfl))
          rw [if_neg h1w, if_neg h1w']
          try simp only [mas, bind_ok]
          have other : ∀ (c' : Std.I32), -32 ≤ c'.val → c'.val ≤ 31 →
              WP.spec (do
                let i3 ← c' + 32#i32
                let i4 ← lift (IScalar.hcast .Usize i3)
                let a2 ← Array.index_usize s.badl a
                let i5 ← Array.index_usize a2 i4
                if i5 != 0#u8 then ok 4#i32 else ok r0)
                (fun r : Std.I32 => r.val = if badB s a.val c'.val then 4 else 2) := by
            intro c' l u
            obtain ⟨i4, i5, v, e1, e2, e3, hv⟩ := rd c' l u
            rw [e1, bind_ok, e2, bind_ok, erow, bind_ok, e3, bind_ok]
            by_cases hb : (v != 0#u8) = true
            · rw [if_pos hb, WP.spec_ok, if_pos (hv.1 hb)]; rfl
            · rw [if_neg hb, WP.spec_ok, if_neg (fun k => hb (hv.2 k)), hr2']
          by_cases hpm : p = mn
          · have hpm' : p.val = mn.val := by rw [hpm]
            rw [if_pos hpm, if_pos hpm']
            exact other mn (by omega) (by omega)
          · have hpm' : ¬ p.val = mn.val := fun k => hpm (IScalar.eq_of_val_eq k)
            rw [if_neg hpm, if_neg hpm']
            exact other mx (by omega) (by omega)
      intro r1 hr1
      refine WP.spec_bind (Pₘ := fun r : Std.I32 => r.val = req s a.val p.val mn.val mx.val) ?_ ?_
      · have e : req s a.val p.val mn.val mx.val =
            if a.val = 2 ∧ s.zr4.val ≠ 0 ∧ p.val = 0 then 4 else r1.val := by
          unfold req; dsimp only; rw [← hr0, ← hr1]
        rw [e]
        by_cases ha2 : a = 2#usize
        swap
        · have : a.val ≠ 2 := fun k => ha2 (by scalar_tac)
          rw [if_neg ha2, WP.spec_ok, if_neg (fun k => this k.1)]
        have ha2' : a.val = 2 := by rw [ha2]; rfl
        rw [if_pos ha2]
        by_cases hz : (s.zr4 != 0#i32) = true
        swap
        · have : ¬ s.zr4.val ≠ 0 := fun k => hz (bne_iff_ne.2 (fun j => k (by rw [j]; rfl)))
          rw [if_neg hz, WP.spec_ok, if_neg (fun k => this k.2.1)]
        have hz' : s.zr4.val ≠ 0 := fun k => (bne_iff_ne.1 hz) (by scalar_tac)
        rw [if_pos hz]
        by_cases hp0 : p = 0#i32
        · have : p.val = 0 := by rw [hp0]; rfl
          rw [if_pos hp0, WP.spec_ok, if_pos ⟨ha2', hz', this⟩]; rfl
        · have : p.val ≠ 0 := fun k => hp0 (by scalar_tac)
          rw [if_neg hp0, WP.spec_ok, if_neg (fun k => this k.2.2)]
      intro r2 hr2
      have rng := req_rng s a.val p.val mn.val mx.val
      rw [← hr2] at rng ⊢
      unfold owe
      split
      · rename_i hge
        have hge' : r2.val ≤ c.val := by scalar_tac
        rw [if_pos hge', WP.spec_ok]
        exact i32_and_one_val c hcb.1
      · rename_i hlt
        have hlt' : ¬ r2.val ≤ c.val := by scalar_tac
        rw [if_neg hlt']
        apply WP.spec_mono (IScalar.sub_spec (x := r2) (y := c) (by scalar_tac) (by scalar_tac))
        intro z hz
        scalar_tac

end

end U2rs.Travel
