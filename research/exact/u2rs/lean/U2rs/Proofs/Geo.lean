import U2rs.Proofs.Start
/-! # (c3) `step_geom_ok` / `child_geom_ok` against the cell part of `headCheap` / `tailCheap` -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

theorem bne_zero_u8 (x : Std.U8) : (x != 0#u8) = decide (x.val ≠ 0) := by
  by_cases hz : x.val = 0
  · have : x = 0#u8 := UScalar.eq_of_val_eq (by simpa using hz)
    subst this; simp
  · have : x ≠ 0#u8 := fun hh => hz (by rw [hh]; rfl)
    simp [hz, this]

@[step] theorem occupied_spec (s : Srch) (p : Std.I32) (hp : 0 ≤ p.val ∧ p.val < 131072)
    (h : s.occ.val.length = 131072) :
    u2rs.search.Search.occupied s p ⦃ b => b = decide ((s.occ.val[p.val.toNat]!).val ≠ 0) ⦄ := by
  unfold u2rs.search.Search.occupied
  step*
  have hi : i.val = p.val.toNat := by omega
  rw [bne_zero_u8, i1_post, gb _ _ (by omega : p.val.toNat < s.occ.val.length)]
  simp [hi]

@[step] theorem is_allowed_spec (s : Srch) (p : Std.I32) (hp : 0 ≤ p.val ∧ p.val < 131072)
    (h : s.allowed.val.length = 131072) :
    u2rs.search.Search.is_allowed s p ⦃ b => b = decide ((s.allowed.val[p.val.toNat]!).val ≠ 0) ⦄ := by
  unfold u2rs.search.Search.is_allowed
  step*
  have hi : i.val = p.val.toNat := by omega
  rw [bne_zero_u8, i1_post, gb _ _ (by omega : p.val.toNat < s.allowed.val.length)]
  simp [hi]

theorem delta_bounds (d : Nat) (hd : d < 6) : -4096 ≤ Geometry.delta d ∧ Geometry.delta d ≤ 4096 := by
  unfold Geometry.delta; split_ifs <;> omega

/-- a neighbour of an allowed cell (or of the origin) is a valid table index -/
theorem step_in_range (p d : Nat) (hd : d < 6) (h : allowedR p = true ∨ p = 14368) :
    0 ≤ (p : Int) + Geometry.delta d ∧ (p : Int) + Geometry.delta d < 131072 := by
  have hb : 5 ≤ p % 64 ∧ p % 64 ≤ 59 ∧ 5 ≤ (p / 64) % 64 ∧ (p / 64) % 64 ≤ 59 ∧ 3 ≤ p / 4096 ∧ p / 4096 ≤ 29 ∧ p < 131072 := by
    rcases h with h | h
    · unfold allowedR L42.cx L42.cy L42.cz L42.NS at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      omega
    · subst h; omega
  unfold Geometry.delta
  split_ifs <;> omega

theorem abs_cx_le_mdist (a b : Nat) : |L42.cx a - L42.cx b| ≤ (L42.mdist a b : Int) := by
  have e1 := Geometry.absd_int (a % 64) (b % 64)
  have e2 := Geometry.absd_int ((a / 64) % 64) ((b / 64) % 64)
  have e3 := Geometry.absd_int (a / 4096) (b / 4096)
  have h1 : L42.cx a - L42.cx b = ((a % 64 : Nat) : Int) - ((b % 64 : Nat) : Int) := by unfold L42.cx; omega
  unfold L42.mdist
  rw [h1]
  have := abs_nonneg (((a / 64) % 64 : Nat) - (((b / 64) % 64 : Nat) : Int))
  have := abs_nonneg (((a / 4096 : Nat) : Int) - ((b / 4096 : Nat) : Int))
  push_cast at *
  omega

theorem abs_cy_le_mdist (a b : Nat) : |L42.cy a - L42.cy b| ≤ (L42.mdist a b : Int) := by
  have e1 := Geometry.absd_int (a % 64) (b % 64)
  have e2 := Geometry.absd_int ((a / 64) % 64) ((b / 64) % 64)
  have e3 := Geometry.absd_int (a / 4096) (b / 4096)
  have h1 : L42.cy a - L42.cy b = (((a / 64) % 64 : Nat) : Int) - (((b / 64) % 64 : Nat) : Int) := by unfold L42.cy; omega
  unfold L42.mdist
  rw [h1]
  have := abs_nonneg (((a % 64 : Nat) : Int) - ((b % 64 : Nat) : Int))
  have := abs_nonneg (((a / 4096 : Nat) : Int) - ((b / 4096 : Nat) : Int))
  push_cast at *
  omega

/-- the core of the box argument: a cell that is allowed in the (wider) Rust table, next to an end that is
within `Kf` steps of the origin and within reach of the other end, lies in the L42 box -/
theorem geo_core (p nx d Kf Ko R N : Nat) (hd : d < 6) (hN : N ≤ 48) (hsum : Kf + Ko + R = N) (hR : 1 ≤ R)
    (hp : allowedR p = true ∨ p = 14368) (o : Nat)
    (hpx : |L42.cx p| ≤ Kf) (hpy : |L42.cy p| ≤ Kf) (hox : |L42.cx o| ≤ Ko) (hoy : |L42.cy o| ≤ Ko)
    (hpz : |L42.cz p| ≤ Kf) (hoz : |L42.cz o| ≤ Ko)
    (hnx : (nx : Int) = p + Geometry.delta d) (hreach : L42.mdist nx o ≤ R - 1)
    (hA : allowedR nx = true) : L42.allowedB nx = true := by
  have hb : 5 ≤ p % 64 ∧ p % 64 ≤ 59 ∧ 5 ≤ (p / 64) % 64 ∧ (p / 64) % 64 ≤ 59 := by
    rcases hp with h | h
    · unfold allowedR L42.cx L42.cy L42.cz L42.NS at h
      simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.or_eq_true] at h
      omega
    · subst h; omega
  have hsx : |L42.cx nx - L42.cx p| ≤ 1 := by
    rw [abs_le]; unfold L42.cx; unfold Geometry.delta at hnx; split_ifs at hnx <;> omega
  have hsy : |L42.cy nx - L42.cy p| ≤ 1 := by
    rw [abs_le]; unfold L42.cy; unfold Geometry.delta at hnx; split_ifs at hnx <;> omega
  have hrx := abs_cx_le_mdist nx o
  have hry := abs_cy_le_mdist nx o
  have hsz : |L42.cz nx - L42.cz p| ≤ 1 := by
    rw [abs_le]; unfold L42.cz; unfold Geometry.delta at hnx; split_ifs at hnx <;> omega
  have hrz : |L42.cz nx - L42.cz o| ≤ (L42.mdist nx o : Int) := by
    have e3 := Geometry.absd_int (nx / 4096) (o / 4096)
    have h1 : L42.cz nx - L42.cz o = ((nx / 4096 : Nat) : Int) - ((o / 4096 : Nat) : Int) := by unfold L42.cz; omega
    unfold L42.mdist
    rw [h1]
    have := abs_nonneg (((nx % 64 : Nat) : Int) - ((o % 64 : Nat) : Int))
    have := abs_nonneg ((((nx / 64) % 64 : Nat) : Int) - (((o / 64) % 64 : Nat) : Int))
    have := Geometry.absd_int (nx % 64) (o % 64)
    have := Geometry.absd_int ((nx / 64) % 64) ((o / 64) % 64)
    push_cast at *
    omega
  apply allowedB_of_R nx hA
  · have := Geometry.box_arith (L42.cx nx) (L42.cx p) (L42.cx o) Kf Ko R N hN hsum hpx hox hsx
      (by omega)
    rw [abs_le] at this
    omega
  · have := Geometry.box_arith (L42.cy nx) (L42.cy p) (L42.cy o) Kf Ko R N hN hsum hpy hoy hsy
      (by omega)
    rw [abs_le] at this
    omega
  · have := Geometry.box_arith (L42.cz nx) (L42.cz p) (L42.cz o) Kf Ko R N hN hsum hpz hoz hsz
      (by omega)
    rw [abs_le] at this
    omega

theorem mdist_comm (a b : Nat) : L42.mdist a b = L42.mdist b a := by
  unfold L42.mdist L42.absd; split_ifs <;> omega

theorem Rel.hdE_eq {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) :
    (s.pb.val[60 + st.H]!).val = (st.hdE : Int) := by
  have := h.hp st.H (le_refl _)
  rw [this]
  unfold L42.St.hdE
  have hl := h.hp_len
  cases hh : st.hp with
  | nil => rw [hh] at hl; simp at hl
  | cons x xs => simp [hh] at hl ⊢

theorem Rel.tlE_eq {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) :
    (s.pb.val[60 - st.T]!).val = (st.tlE : Int) := by
  have := h.tp st.T (le_refl _)
  rw [this]
  unfold L42.St.tlE
  have hl := h.tp_len
  cases hh : st.tp with
  | nil => rw [hh] at hl; simp at hl
  | cons x xs => simp [hh] at hl ⊢

/-- `step_from` returns the position of the end that is extended -/
@[step] theorem step_from_spec (s : Srch) (side : Std.I32) (hs : side.val = 0 ∨ side.val = 1)
    (hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56) (hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56) :
    u2rs.search.Search.step_from s side
      ⦃ r => r = (if side.val = 0 then s.pb.val[(60 + s.nh.val).toNat]! else s.pb.val[(60 - s.nt.val).toNat]!) ⦄ := by
  unfold u2rs.search.Search.step_from
  by_cases h1 : side = 1#i32
  · have : ¬ side.val = 0 := by scalar_tac
    simp only [h1, ite_true, this, ite_false]
    step*
    omega
  · have : side.val = 0 := by scalar_tac
    simp only [h1, ite_false, this, ite_true]
    step*

def geoL (occ : Array Bool) (st : L42.St) (side d R : Nat) : Bool :=
  let nx := L42.mv (if side = 0 then st.hdE else st.tlE) d
  let other := if side = 0 then st.tlE else st.hdE
  !L42.occAt occ nx && L42.allowed nx && decide (L42.mdist nx other ≤ R - 1)

attribute [step] Geometry.mdist_spec

theorem geo_tail (s : Srch) (b : Bool) (nx other t d r : Std.I32)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hother : 0 ≤ other.val ∧ other.val < 131072)
    (hal : s.allowed.val.length = 131072) (hr1 : 1 ≤ r.val) :
    (do
      let ok1 ←
        if b = true then ok false
          else do
            let b1 ← u2rs.search.Search.is_allowed s nx
            if b1 = true then ok true else ok false
      let i2 ← u2rs.cfg.mdist nx other
      let i3 ← r - 1#i32
      let ok2 ← if i2 > i3 then ok false else ok ok1
      if t = 0#i32 then if d = 4#i32 then ok false else ok ok2 else ok ok2) ⦃
    res => res = (!b && decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
      decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1) &&
      !(decide (t.val = 0) && decide (d.val = 4))) ⦄ := by
  by_cases hb : b = true
  · simp only [hb, ite_true]
    step*
    all_goals first | omega | skip
  · have hb' : b = false := by simpa using hb
    subst hb'
    simp only [show (false = true) = False by decide, ite_false]
    step*
    have hx : (if x = true then ok true else ok false : Result Bool) = ok x := by cases x <;> rfl
    rw [hx]
    step*
    have e2 : (t = 0#i32) ↔ t.val = 0 := ⟨fun h => by rw [h]; rfl, fun h => IScalar.eq_of_val_eq (by simpa using h)⟩
    have e3 : (d = 4#i32) ↔ d.val = 4 := ⟨fun h => by rw [h]; rfl, fun h => IScalar.eq_of_val_eq (by simpa using h)⟩
    have e1 : (i2 > i3) ↔ ¬ (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1) := by
      simp only [gt_iff_lt, IScalar.lt_equiv]; omega
    by_cases c1 : i2 > i3 <;> by_cases c2 : t = 0#i32 <;> by_cases c3 : d = 4#i32 <;>
      simp only [c1, c2, c3, ite_true, ite_false] <;> step* <;>
      simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
        Bool.not_and, decide_eq_true_eq, Bool.eq_iff_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true']

theorem geo_tail_z (s : Srch) (b : Bool) (nx other : Std.I32) (side d r : Std.I32) (z : Bool)
    (hnx : 0 ≤ nx.val ∧ nx.val < 131072) (hother : 0 ≤ other.val ∧ other.val < 131072)
    (hal : s.allowed.val.length = 131072) (hr1 : 1 ≤ r.val)
    (hz : u2rs.search.Search.step_start_ok s side d ⦃ b1 => b1 = z ⦄) :
    (do
      let ok1 ←
        if b = true then ok false
          else do
            let b1 ← u2rs.search.Search.is_allowed s nx
            if b1 = true then ok true else ok false
      let i2 ← u2rs.cfg.mdist nx other
      let i3 ← r - 1#i32
      let ok2 ← if i2 > i3 then ok false else ok ok1
      let b1 ← u2rs.search.Search.step_start_ok s side d
      if b1 = true then ok ok2 else ok false) ⦃
    res => res = (!b && decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
      decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1) && z) ⦄ := by
  by_cases hb : b = true
  · simp only [hb, ite_true]
    step*
  · have hb' : b = false := by simpa using hb
    subst hb'
    simp only [show (false = true) = False by decide, ite_false]
    step*
    have hx : (if x = true then ok true else ok false : Result Bool) = ok x := by cases x <;> rfl
    rw [hx]
    step*
    have e1 : (i2 > i3) ↔ ¬ (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1) := by
      simp only [gt_iff_lt, IScalar.lt_equiv]; omega
    by_cases c1 : i2 > i3 <;> simp only [c1, ite_true, ite_false] <;> step* <;>
      simp only [Bool.not_false, Bool.true_and, Bool.not_true, Bool.false_and, Bool.and_false, Bool.and_true,
        Bool.not_and, decide_eq_true_eq, Bool.eq_iff_iff, Bool.and_eq_true, Bool.or_eq_true, decide_eq_false_iff_not, Bool.not_eq_true']

theorem step_geom_ok_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (side d t r : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (hr1 : 1 ≤ r.val) (hr : r.val + (st.H + st.T) = N) (hN : N ≤ 48) :
    u2rs.search.Search.step_geom_ok s side d t r
      ⦃ b => b = (geoL occ st side.val.toNat d.val.toNat r.val.toNat && !(decide (t.val = 0) && decide (d.val = 4))) ⦄ := by
  unfold u2rs.search.Search.step_geom_ok
  have hH := h.hH
  have hT := h.hT
  have hHT := h.hHT
  have hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56 := by
    have := hI.nht_rng; have := hI.n_rng; have := hI.nh_rng; have := hI.nt_rng; omega
  have hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56 := by
    have := hI.nht_rng; have := hI.n_rng; have := hI.nh_rng; have := hI.nt_rng; omega
  have hocc := hI.occ_len
  have hal := hI.allowed_len
  rcases hside with hs | hs
  · have hs' : side = 0#i32 := by scalar_tac
    subst hs'
    simp only [show (0#i32 = 1#i32) = False by decide, ite_false]
    have hk := hI.pos_ok s.nh.val (by omega) (by omega)
    have hk2 := hI.pos_ok (-s.nt.val) (by omega) (by omega)
    simp only [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk
    simp only [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2
    have hkR : allowedR (s.pb.val[60 + st.H]!).val.toNat = true ∨ (s.pb.val[60 + st.H]!).val = 14368 := by
      rcases hk.2.2 with h1 | h1
      · exact Or.inr h1
      · left
        have := (h.alw _ (by omega)).mp h1
        exact this
    step*
    all_goals try first
      | (rw [Std.I32.max_eq, Std.I32.min_eq]; omega)
      | omega
      | (have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
           rw [from_post]; simp only [if_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
         have hi6 : i.val < 6 := by omega
         have hrng := step_in_range (s.pb.val[60 + st.H]!).val.toNat i.val hi6
           (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
         have hdl := delta_bounds i.val hi6
         first | (rw [Std.I32.max_eq]; omega) | omega)
    have hnxR : 0 ≤ nx.val ∧ nx.val < 131072 := by
      have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
        rw [from_post]; simp only [ite_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
      have hi6 : i.val < 6 := by omega
      have hrng := step_in_range (s.pb.val[60 + st.H]!).val.toNat i.val hi6
        (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
      omega
    have hoR : 0 ≤ other.val ∧ other.val < 131072 := by
      have eo : other.val = (s.pb.val[60 - st.T]!).val := by
        rw [other_post]; rw [show (60 + x.val).toNat = 60 - st.T by omega]
      omega
    refine WP.spec_mono (geo_tail s b nx other t d r hnxR hoR hal hr1) ?_
    intro res hres
    have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
      rw [from_post]; simp only [ite_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
    have eo : other.val = (s.pb.val[60 - st.T]!).val := by
      rw [other_post]; rw [show (60 + x.val).toNat = 60 - st.T by omega]
    have hE := h.hdE_eq
    have hF := h.tlE_eq
    have hi6 : i.val < 6 := by omega
    have hnxv : nx.val = (st.hdE : Int) + Geometry.delta d.val.toNat := by
      have : i.val = d.val.toNat := by omega
      rw [this] at i1_post
      omega
    have hmv : L42.mv st.hdE d.val.toNat = nx.val.toNat := by
      have := Geometry.mv_int st.hdE d.val.toNat (by omega)
      omega
    have hotl : st.tlE = other.val.toNat := by omega
    have hbo : b = L42.occAt occ nx.val.toNat := by
      rw [b_post]
      unfold L42.occAt
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact h.occR _ (by omega)
    have hAR : (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
        decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) =
        (L42.allowed nx.val.toNat && decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) := by
      have hk' := hI.pos_dist s.nh.val (by omega) (by omega)
      have hk2' := hI.pos_dist (-s.nt.val) (by omega) (by omega)
      rw [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk'
      rw [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2'
      have hPe : (s.pb.val[60 + st.H]!).val.toNat = st.hdE := by omega
      have hQe : (s.pb.val[60 - st.T]!).val.toNat = st.tlE := by omega
      rw [hPe] at hk' hkR
      rw [hQe] at hk2'
      obtain ⟨hx1, hy1, hz1⟩ := hk'
      obtain ⟨hx2, hy2, hz2⟩ := hk2'
      rw [abs_of_nonneg (by omega : (0 : Int) ≤ s.nh.val)] at hx1 hy1 hz1
      rw [abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ s.nt.val)] at hx2 hy2 hz2
      have hkR' : allowedR st.hdE = true ∨ st.hdE = 14368 := by
        rcases hkR with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      by_cases hR : L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1
      · simp only [hR, decide_true, Bool.and_true]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        rw [show (L42.allowed nx.val.toNat = true) = (L42.allowedB nx.val.toNat = true) by
          rw [Geometry.allowed_eq _ (by unfold L42.NS; omega)]]
        have hal2 := h.alw nx.val.toNat (by omega)
        constructor
        · intro hA
          have hA' := hal2.mp hA
          exact geo_core st.hdE nx.val.toNat d.val.toNat st.H st.T r.val.toNat N (by omega) hN (by omega) (by omega)
            hkR' st.tlE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hotl] at *; exact hR) hA'
        · intro hB
          exact hal2.mpr (allowedR_of_B _ hB)
      · simp [hR]
    rw [hres]
    unfold geoL
    simp only [hs, Int.toNat_zero, ite_true, hmv, hotl, ← hbo]
    revert hAR
    generalize (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0)) = a
    generalize (decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) = r'
    generalize L42.allowed nx.val.toNat = al
    cases a <;> cases r' <;> cases al <;> cases b <;> simp
  · have hs' : side = 1#i32 := by scalar_tac
    subst hs'
    have hs0 : ¬ ((1#i32 : Std.I32).val = 0) := by decide
    simp only [show (1#i32 = 1#i32) = True by decide, ite_true]
    have hk := hI.pos_ok s.nh.val (by omega) (by omega)
    have hk2 := hI.pos_ok (-s.nt.val) (by omega) (by omega)
    simp only [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk
    simp only [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2
    have hkR : allowedR (s.pb.val[60 - st.T]!).val.toNat = true ∨ (s.pb.val[60 - st.T]!).val = 14368 := by
      rcases hk2.2.2 with h1 | h1
      · exact Or.inr h1
      · left
        have := (h.alw _ (by omega)).mp h1
        exact this
    step*
    all_goals try first
      | (rw [Std.I32.max_eq, Std.I32.min_eq]; omega)
      | omega
      | (have ef : «from».val = (s.pb.val[60 - st.T]!).val := by
           rw [from_post]; simp only [show ((1:Int) = 0) = False by decide, ite_false]; rw [show (60 - s.nt.val).toNat = 60 - st.T by omega]
         have hi6 : i.val < 6 := by omega
         have hrng := step_in_range (s.pb.val[60 - st.T]!).val.toNat i.val hi6
           (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
         have hdl := delta_bounds i.val hi6
         first | (rw [Std.I32.max_eq]; omega) | omega)
    have ef : «from».val = (s.pb.val[60 - st.T]!).val := by
      rw [from_post]; simp only [show ((1:Int) = 0) = False by decide, ite_false]; rw [show (60 - s.nt.val).toNat = 60 - st.T by omega]
    have eo : other.val = (s.pb.val[60 + st.H]!).val := by
      rw [other_post]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
    have hi6 : i.val < 6 := by omega
    have hnxR : 0 ≤ nx.val ∧ nx.val < 131072 := by
      have hrng := step_in_range (s.pb.val[60 - st.T]!).val.toNat i.val hi6
        (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
      omega
    have hoR : 0 ≤ other.val ∧ other.val < 131072 := by omega
    refine WP.spec_mono (geo_tail s b nx other t d r hnxR hoR hal hr1) ?_
    intro res hres
    have hE := h.hdE_eq
    have hF := h.tlE_eq
    have hnxv : nx.val = (st.tlE : Int) + Geometry.delta d.val.toNat := by
      have : i.val = d.val.toNat := by omega
      rw [this] at i1_post
      omega
    have hmv : L42.mv st.tlE d.val.toNat = nx.val.toNat := by
      have := Geometry.mv_int st.tlE d.val.toNat (by omega)
      omega
    have hotl : st.hdE = other.val.toNat := by omega
    have hbo : b = L42.occAt occ nx.val.toNat := by
      rw [b_post]
      unfold L42.occAt
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact h.occR _ (by omega)
    have hAR : (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
        decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) =
        (L42.allowed nx.val.toNat && decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) := by
      have hk' := hI.pos_dist s.nh.val (by omega) (by omega)
      have hk2' := hI.pos_dist (-s.nt.val) (by omega) (by omega)
      rw [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk'
      rw [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2'
      have hPe : (s.pb.val[60 + st.H]!).val.toNat = st.hdE := by omega
      have hQe : (s.pb.val[60 - st.T]!).val.toNat = st.tlE := by omega
      rw [hQe] at hk2' hkR
      rw [hPe] at hk'
      obtain ⟨hx1, hy1, hz1⟩ := hk'
      obtain ⟨hx2, hy2, hz2⟩ := hk2'
      rw [abs_of_nonneg (by omega : (0 : Int) ≤ s.nh.val)] at hx1 hy1 hz1
      rw [abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ s.nt.val)] at hx2 hy2 hz2
      have hkR' : allowedR st.tlE = true ∨ st.tlE = 14368 := by
        rcases hkR with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      by_cases hR : L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1
      · simp only [hR, decide_true, Bool.and_true]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        rw [show (L42.allowed nx.val.toNat = true) = (L42.allowedB nx.val.toNat = true) by
          rw [Geometry.allowed_eq _ (by unfold L42.NS; omega)]]
        have hal2 := h.alw nx.val.toNat (by omega)
        constructor
        · intro hA
          have hA' := hal2.mp hA
          exact geo_core st.tlE nx.val.toNat d.val.toNat st.T st.H r.val.toNat N (by omega) hN (by omega) (by omega)
            hkR' st.hdE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hotl] at *; exact hR) hA'
        · intro hB
          exact hal2.mpr (allowedR_of_B _ hB)
      · simp [hR]
    rw [hres]
    unfold geoL
    simp only [hs, Int.toNat_one, show (1 = 0) = False by decide, ite_false, hmv, hotl, ← hbo]
    revert hAR
    generalize (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0)) = a
    generalize (decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) = r'
    generalize L42.allowed nx.val.toNat = al
    cases a <;> cases r' <;> cases al <;> cases b <;> simp

theorem child_geom_ok_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (side d r : Std.I32) (hside : side.val = 0 ∨ side.val = 1) (hd : 0 ≤ d.val ∧ d.val < 6)
    (hr1 : 1 ≤ r.val) (hr : r.val + (st.H + st.T) = N) (hN : N ≤ 48) :
    u2rs.search.Search.child_geom_ok s side d r
      ⦃ b => b = (geoL occ st side.val.toNat d.val.toNat r.val.toNat && startOkL st side.val.toNat (eOf side.val.toNat d.val.toNat)) ⦄ := by
  unfold u2rs.search.Search.child_geom_ok
  have hH := h.hH
  have hT := h.hT
  have hHT := h.hHT
  have hnh : 0 ≤ s.nh.val ∧ s.nh.val ≤ 56 := by
    have := hI.nht_rng; have := hI.n_rng; have := hI.nh_rng; have := hI.nt_rng; omega
  have hnt : 0 ≤ s.nt.val ∧ s.nt.val ≤ 56 := by
    have := hI.nht_rng; have := hI.n_rng; have := hI.nh_rng; have := hI.nt_rng; omega
  have hocc := hI.occ_len
  have hal := hI.allowed_len
  rcases hside with hs | hs
  · have hs' : side = 0#i32 := by scalar_tac
    subst hs'
    simp only [show (0#i32 = 1#i32) = False by decide, ite_false]
    have hk := hI.pos_ok s.nh.val (by omega) (by omega)
    have hk2 := hI.pos_ok (-s.nt.val) (by omega) (by omega)
    simp only [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk
    simp only [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2
    have hkR : allowedR (s.pb.val[60 + st.H]!).val.toNat = true ∨ (s.pb.val[60 + st.H]!).val = 14368 := by
      rcases hk.2.2 with h1 | h1
      · exact Or.inr h1
      · left
        have := (h.alw _ (by omega)).mp h1
        exact this
    step*
    all_goals try first
      | (rw [Std.I32.max_eq, Std.I32.min_eq]; omega)
      | omega
      | (have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
           rw [from_post]; simp only [if_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
         have hi6 : i.val < 6 := by omega
         have hrng := step_in_range (s.pb.val[60 + st.H]!).val.toNat i.val hi6
           (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
         have hdl := delta_bounds i.val hi6
         first | (rw [Std.I32.max_eq]; omega) | omega)
    have hnxR : 0 ≤ nx.val ∧ nx.val < 131072 := by
      have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
        rw [from_post]; simp only [ite_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
      have hi6 : i.val < 6 := by omega
      have hrng := step_in_range (s.pb.val[60 + st.H]!).val.toNat i.val hi6
        (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
      omega
    have hoR : 0 ≤ other.val ∧ other.val < 131072 := by
      have eo : other.val = (s.pb.val[60 - st.T]!).val := by
        rw [other_post]; rw [show (60 + x.val).toNat = 60 - st.T by omega]
      omega
    have hz := step_start_ok_spec h _ d (Or.inl hs) hd
    refine WP.spec_mono (geo_tail_z s b nx other _ d r _ hnxR hoR hal hr1 hz) ?_
    intro res hres
    have ef : «from».val = (s.pb.val[60 + st.H]!).val := by
      rw [from_post]; simp only [ite_true]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
    have eo : other.val = (s.pb.val[60 - st.T]!).val := by
      rw [other_post]; rw [show (60 + x.val).toNat = 60 - st.T by omega]
    have hE := h.hdE_eq
    have hF := h.tlE_eq
    have hi6 : i.val < 6 := by omega
    have hnxv : nx.val = (st.hdE : Int) + Geometry.delta d.val.toNat := by
      have : i.val = d.val.toNat := by omega
      rw [this] at i1_post
      omega
    have hmv : L42.mv st.hdE d.val.toNat = nx.val.toNat := by
      have := Geometry.mv_int st.hdE d.val.toNat (by omega)
      omega
    have hotl : st.tlE = other.val.toNat := by omega
    have hbo : b = L42.occAt occ nx.val.toNat := by
      rw [b_post]
      unfold L42.occAt
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact h.occR _ (by omega)
    have hAR : (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
        decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) =
        (L42.allowed nx.val.toNat && decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) := by
      have hk' := hI.pos_dist s.nh.val (by omega) (by omega)
      have hk2' := hI.pos_dist (-s.nt.val) (by omega) (by omega)
      rw [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk'
      rw [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2'
      have hPe : (s.pb.val[60 + st.H]!).val.toNat = st.hdE := by omega
      have hQe : (s.pb.val[60 - st.T]!).val.toNat = st.tlE := by omega
      rw [hPe] at hk' hkR
      rw [hQe] at hk2'
      obtain ⟨hx1, hy1, hz1⟩ := hk'
      obtain ⟨hx2, hy2, hz2⟩ := hk2'
      rw [abs_of_nonneg (by omega : (0 : Int) ≤ s.nh.val)] at hx1 hy1 hz1
      rw [abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ s.nt.val)] at hx2 hy2 hz2
      have hkR' : allowedR st.hdE = true ∨ st.hdE = 14368 := by
        rcases hkR with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      by_cases hR : L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1
      · simp only [hR, decide_true, Bool.and_true]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        rw [show (L42.allowed nx.val.toNat = true) = (L42.allowedB nx.val.toNat = true) by
          rw [Geometry.allowed_eq _ (by unfold L42.NS; omega)]]
        have hal2 := h.alw nx.val.toNat (by omega)
        constructor
        · intro hA
          have hA' := hal2.mp hA
          exact geo_core st.hdE nx.val.toNat d.val.toNat st.H st.T r.val.toNat N (by omega) hN (by omega) (by omega)
            hkR' st.tlE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hotl] at *; exact hR) hA'
        · intro hB
          exact hal2.mpr (allowedR_of_B _ hB)
      · simp [hR]
    rw [hres]
    unfold geoL
    simp only [hs, Int.toNat_zero, ite_true, hmv, hotl, ← hbo]
    revert hAR
    generalize (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0)) = a
    generalize (decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) = r'
    generalize L42.allowed nx.val.toNat = al
    generalize startOkL st 0 (eOf 0 d.val.toNat) = z
    cases a <;> cases r' <;> cases al <;> cases b <;> cases z <;> simp
  · have hs' : side = 1#i32 := by scalar_tac
    subst hs'
    have hs0 : ¬ ((1#i32 : Std.I32).val = 0) := by decide
    simp only [show (1#i32 = 1#i32) = True by decide, ite_true]
    have hk := hI.pos_ok s.nh.val (by omega) (by omega)
    have hk2 := hI.pos_ok (-s.nt.val) (by omega) (by omega)
    simp only [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk
    simp only [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2
    have hkR : allowedR (s.pb.val[60 - st.T]!).val.toNat = true ∨ (s.pb.val[60 - st.T]!).val = 14368 := by
      rcases hk2.2.2 with h1 | h1
      · exact Or.inr h1
      · left
        have := (h.alw _ (by omega)).mp h1
        exact this
    step*
    all_goals try first
      | (rw [Std.I32.max_eq, Std.I32.min_eq]; omega)
      | omega
      | (have ef : «from».val = (s.pb.val[60 - st.T]!).val := by
           rw [from_post]; simp only [show ((1:Int) = 0) = False by decide, ite_false]; rw [show (60 - s.nt.val).toNat = 60 - st.T by omega]
         have hi6 : i.val < 6 := by omega
         have hrng := step_in_range (s.pb.val[60 - st.T]!).val.toNat i.val hi6
           (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
         have hdl := delta_bounds i.val hi6
         first | (rw [Std.I32.max_eq]; omega) | omega)
    have ef : «from».val = (s.pb.val[60 - st.T]!).val := by
      rw [from_post]; simp only [show ((1:Int) = 0) = False by decide, ite_false]; rw [show (60 - s.nt.val).toNat = 60 - st.T by omega]
    have eo : other.val = (s.pb.val[60 + st.H]!).val := by
      rw [other_post]; rw [show (60 + s.nh.val).toNat = 60 + st.H by omega]
    have hi6 : i.val < 6 := by omega
    have hnxR : 0 ≤ nx.val ∧ nx.val < 131072 := by
      have hrng := step_in_range (s.pb.val[60 - st.T]!).val.toNat i.val hi6
        (by rcases hkR with h1 | h1; exact Or.inl h1; exact Or.inr (by omega))
      omega
    have hoR : 0 ≤ other.val ∧ other.val < 131072 := by omega
    have hz := step_start_ok_spec h _ d (Or.inr hs) hd
    refine WP.spec_mono (geo_tail_z s b nx other _ d r _ hnxR hoR hal hr1 hz) ?_
    intro res hres
    have hE := h.hdE_eq
    have hF := h.tlE_eq
    have hnxv : nx.val = (st.tlE : Int) + Geometry.delta d.val.toNat := by
      have : i.val = d.val.toNat := by omega
      rw [this] at i1_post
      omega
    have hmv : L42.mv st.tlE d.val.toNat = nx.val.toNat := by
      have := Geometry.mv_int st.tlE d.val.toNat (by omega)
      omega
    have hotl : st.hdE = other.val.toNat := by omega
    have hbo : b = L42.occAt occ nx.val.toNat := by
      rw [b_post]
      unfold L42.occAt
      rw [Bool.eq_iff_iff]
      simp only [decide_eq_true_eq]
      exact h.occR _ (by omega)
    have hAR : (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0) &&
        decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) =
        (L42.allowed nx.val.toNat && decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) := by
      have hk' := hI.pos_dist s.nh.val (by omega) (by omega)
      have hk2' := hI.pos_dist (-s.nt.val) (by omega) (by omega)
      rw [show (60 + s.nh.val).toNat = 60 + st.H by omega] at hk'
      rw [show (60 + -s.nt.val).toNat = 60 - st.T by omega] at hk2'
      have hPe : (s.pb.val[60 + st.H]!).val.toNat = st.hdE := by omega
      have hQe : (s.pb.val[60 - st.T]!).val.toNat = st.tlE := by omega
      rw [hQe] at hk2' hkR
      rw [hPe] at hk'
      obtain ⟨hx1, hy1, hz1⟩ := hk'
      obtain ⟨hx2, hy2, hz2⟩ := hk2'
      rw [abs_of_nonneg (by omega : (0 : Int) ≤ s.nh.val)] at hx1 hy1 hz1
      rw [abs_neg, abs_of_nonneg (by omega : (0 : Int) ≤ s.nt.val)] at hx2 hy2 hz2
      have hkR' : allowedR st.tlE = true ∨ st.tlE = 14368 := by
        rcases hkR with h1 | h1
        · exact Or.inl h1
        · exact Or.inr (by omega)
      by_cases hR : L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1
      · simp only [hR, decide_true, Bool.and_true]
        rw [Bool.eq_iff_iff]
        simp only [decide_eq_true_eq]
        rw [show (L42.allowed nx.val.toNat = true) = (L42.allowedB nx.val.toNat = true) by
          rw [Geometry.allowed_eq _ (by unfold L42.NS; omega)]]
        have hal2 := h.alw nx.val.toNat (by omega)
        constructor
        · intro hA
          have hA' := hal2.mp hA
          exact geo_core st.tlE nx.val.toNat d.val.toNat st.T st.H r.val.toNat N (by omega) hN (by omega) (by omega)
            hkR' st.hdE (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) (by rw [hotl] at *; exact hR) hA'
        · intro hB
          exact hal2.mpr (allowedR_of_B _ hB)
      · simp [hR]
    rw [hres]
    unfold geoL
    simp only [hs, Int.toNat_one, show (1 = 0) = False by decide, ite_false, hmv, hotl, ← hbo]
    revert hAR
    generalize (decide ((s.allowed.val[nx.val.toNat]!).val ≠ 0)) = a
    generalize (decide (L42.mdist nx.val.toNat other.val.toNat ≤ r.val.toNat - 1)) = r'
    generalize L42.allowed nx.val.toNat = al
    generalize startOkL st 1 (eOf 1 d.val.toNat) = z
    cases a <;> cases r' <;> cases al <;> cases b <;> cases z <;> simp

end U2rs
