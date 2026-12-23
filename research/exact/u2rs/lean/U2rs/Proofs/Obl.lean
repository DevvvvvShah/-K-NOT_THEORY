import U2rs.Proofs.Child
/-! # (c2) Obligation tests: `free_nbrs`, `ob_fine`, `obs_fine_from` against `usable`/`avail`, `fine`, `oblOk`

Direction of all statements: if L42 accepts then Rust accepts.  The Rust cell table is wider than L42's
(`allowedR` against `allowedB`), so the Rust count of free neighbours is at least the L42 count (`avail`).
The occupancy in L42 is `occ' occ nx` (the array `occ` does not yet contain the new vertex `nx`).  The Rust
array does (after `step_push`), and we only need the one-way fact: a Rust-occupied cell is `occ'`-occupied. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- the first `q` terms of `avail`: the number of usable neighbours `mv s q'`, `q' < q` -/
def uSum (occ : Array Bool) (nx a b s q : Nat) : Nat :=
  ((List.range q).map fun q' => L42.usable occ nx a b (L42.mv s q')).sum

set_option maxRecDepth 8000 in
theorem avail_eq (occ : Array Bool) (nx a b s : Nat) : L42.avail occ nx a b s = uSum occ nx a b s 6 := by
  simp [L42.avail, uSum, List.range_succ]; omega

theorem uSum_succ (occ : Array Bool) (nx a b s q : Nat) :
    uSum occ nx a b s (q + 1) = uSum occ nx a b s q + L42.usable occ nx a b (L42.mv s q) := by
  simp [uSum, List.range_succ]

theorem usable_le_one (occ : Array Bool) (nx a b w : Nat) : L42.usable occ nx a b w ≤ 1 := by
  unfold L42.usable; split <;> omega

theorem free_nbrs_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (nx a b : Nat) (hocc : ∀ p, p < 131072 → (s.occ.val[p]!).val ≠ 0 → L42.occ' occ nx p = true)
    (hhd : s.hd.val = a) (htl : s.tl.val = b) (sI : Std.I32) (hs : allowedR sI.val.toNat = true)
    (hs0 : 0 ≤ sI.val) :
    u2rs.search.Search.free_nbrs s sI ⦃ r => 0 ≤ r.val ∧ r.val ≤ 2 ∧
      (2 ≤ L42.avail occ nx a b sI.val.toNat → 2 ≤ r.val) ⦄ := by
  have hrng := fun d (hd : d < 6) => step_in_range sI.val.toNat d hd (Or.inl hs)
  unfold u2rs.search.Search.free_nbrs u2rs.search.Search.free_nbrs_loop
  apply loop.spec_decr_nat (fun p => 6 - p.2.val)
    (fun p => p.2.val ≤ 6 ∧ 0 ≤ p.1.val ∧ p.1.val ≤ 2 ∧
      min 2 (uSum occ nx a b sI.val.toNat p.2.val) ≤ p.1.val.toNat)
  · rintro ⟨av, q⟩ ⟨hq, hav0, hav2, hmin⟩
    simp only at hq hav0 hav2 hmin ⊢
    unfold u2rs.search.Search.free_nbrs_loop.body
    by_cases hq6 : q < 6#usize
    · simp only [hq6, ite_true]
      by_cases hav : av < 2#i32
      · simp only [hav, ite_true]
        have hq6' : q.val < 6 := by scalar_tac
        step as ⟨dq, hdq⟩
        have hw := hrng q.val hq6'
        have hw2 : 0 ≤ sI.val + dq.val ∧ sI.val + dq.val < 131072 := by rw [hdq]; omega
        step as ⟨w, hw'⟩
        have hwv : w.val = sI.val + dq.val := by scalar_tac
        have hmv : (L42.mv sI.val.toNat q.val : Int) = w.val := by
          rw [Geometry.mv_int _ _ (by omega)]; omega
        have hwr : 0 ≤ w.val ∧ w.val < 131072 := by omega
        have hwn : w.val.toNat = L42.mv sI.val.toNat q.val := by omega
        have hu1 : L42.usable occ nx a b (L42.mv sI.val.toNat q.val) = 1 →
            (w = s.hd ∨ w = s.tl ∨ ((s.occ.val[w.val.toNat]!).val = 0 ∧ (s.allowed.val[w.val.toNat]!).val ≠ 0)) := by
          intro hu
          unfold L42.usable at hu
          split at hu
          · rename_i hc
            simp only [Bool.or_eq_true, beq_iff_eq, Bool.and_eq_true, Bool.not_eq_true'] at hc
            rcases hc with (hc | hc) | ⟨hc1, hc2⟩
            · left; apply Std.IScalar.eq_of_val_eq; omega
            · right; left; apply Std.IScalar.eq_of_val_eq; omega
            · right; right
              have hlt : L42.mv sI.val.toNat q.val < 131072 := by omega
              have hocc' : ¬ (s.occ.val[w.val.toNat]!).val ≠ 0 := by
                intro hne
                have := hocc _ (by omega) hne
                rw [hwn, hc1] at this
                exact Bool.false_ne_true this
              refine ⟨by simpa using hocc', ?_⟩
              rw [hwn]
              have hal : L42.allowedB (L42.mv sI.val.toNat q.val) = true := by
                rw [← Geometry.allowed_eq _ hlt]; exact hc2
              exact (h.alw _ hlt).mpr (allowedR_of_B _ hal)
          · omega
        have fin : ∀ (av1 : Std.I32) (q1 : Std.Usize), q1.val = q.val + 1 →
            (L42.usable occ nx a b (L42.mv sI.val.toNat q.val) = 1 → av1.val = av.val + 1) →
            (av.val ≤ av1.val ∧ av1.val ≤ av.val + 1) →
            (q1.val ≤ 6 ∧ 0 ≤ av1.val ∧ av1.val ≤ 2 ∧
              min 2 (uSum occ nx a b sI.val.toNat q1.val) ≤ av1.val.toNat ∧ 6 - q1.val < 6 - q.val) := by
          intro av1 q1 hq1 hua hav1
          have hq1' : q1.val = q.val + 1 := hq1
          have hle := usable_le_one occ nx a b (L42.mv sI.val.toNat q.val)
          rw [hq1', uSum_succ]
          have hav' : av.val < 2 := by simpa using hav
          omega
        have hav' : av.val < 2 := by simpa using hav
        have c1 : (1#i32 : Std.I32).val = 1 := by simp
        have c1u : (1#usize : Std.Usize).val = 1 := by simp
        by_cases e1 : w = s.hd
        · rw [if_pos e1]
          step as ⟨av1, hav1⟩
          step as ⟨q1, hq1⟩
          exact fin av1 q1 (by omega) (fun _ => by omega) (by omega)
        · rw [if_neg e1]
          by_cases e2 : w = s.tl
          · rw [if_pos e2]
            step as ⟨av1, hav1⟩
            step as ⟨q1, hq1⟩
            exact fin av1 q1 (by omega) (fun _ => by omega) (by omega)
          · rw [if_neg e2]
            let* ⟨b0, hb0⟩ ← occupied_spec s w hwr hI.occ_len
            by_cases hb0t : b0 = true
            · rw [if_pos hb0t]
              try simp only [bind_ok]
              step as ⟨q1, hq1⟩
              refine fin av q1 (by omega) (fun hu => ?_) (by omega)
              rcases hu1 hu with e | e | ⟨ho, _⟩
              · exact absurd e e1
              · exact absurd e e2
              · exact absurd ho (of_decide_eq_true (hb0 ▸ hb0t))
            · rw [if_neg hb0t]
              let* ⟨b1, hb1⟩ ← is_allowed_spec s w hwr hI.allowed_len
              by_cases hb1t : b1 = true
              · rw [if_pos hb1t]
                step as ⟨av1, hav1⟩
                step as ⟨q1, hq1⟩
                exact fin av1 q1 (by omega) (fun _ => by omega) (by omega)
              · rw [if_neg hb1t]
                try simp only [bind_ok]
                step as ⟨q1, hq1⟩
                refine fin av q1 (by omega) (fun hu => ?_) (by omega)
                rcases hu1 hu with e | e | ⟨_, ha⟩
                · exact absurd e e1
                · exact absurd e e2
                · exact absurd (by rw [hb1]; exact decide_eq_true ha) hb1t
      · simp only [hav, ite_false]
        have : av.val ≥ 2 := by simpa using hav
        simp only [WP.spec_ok]
        refine ⟨by omega, by omega, fun _ => by omega⟩
    · simp only [hq6, ite_false]
      have h6 : q.val = 6 := by have : ¬ q.val < 6 := by simpa using hq6
                                omega
      simp only [WP.spec_ok]
      refine ⟨by omega, by omega, fun hav2 => ?_⟩
      rw [avail_eq, ← h6] at hav2
      omega
  · simp [uSum]

@[step] theorem ob_cnt_spec (s : Srch) (o : Std.Usize) (h : o.val < s.obs.val.length) :
    u2rs.search.Search.ob_cnt s o ⦃ r => r = (s.obs.val[o.val]'h).cnt ⦄ := by
  unfold u2rs.search.Search.ob_cnt
  step*

@[step] theorem ob_site_spec (s : Srch) (o u : Std.Usize) (h : o.val < s.obs.val.length) (hu : u.val < 56) :
    u2rs.search.Search.ob_site s o u ⦃ r => r = (s.obs.val[o.val]'h).site.val[u.val]! ⦄ := by
  unfold u2rs.search.Search.ob_site
  step*
  rw [r_post, o1_post, gb _ _ (by simp; omega)]

theorem mdist_le (a b : Nat) (ha : a < 131072) (hb : b < 131072) : L42.mdist a b ≤ 200 := by
  unfold L42.mdist L42.absd; split_ifs <;> omega

theorem fine_iff (occ : Array Bool) (nx a b R : Nat) (ob : List Nat) :
    L42.fine occ nx a b R ob = true ↔
      ∃ x ∈ ob, L42.mdist a x + L42.mdist x b ≤ R ∧ 2 ≤ L42.avail occ nx a b x := by
  unfold L42.fine
  simp [List.any_eq_true]

/-- `ob_fine` accepts every obligation that L42 `fine` accepts.  The obligation `ob` of L42 is a subset of the
sites of the Rust obligation `oi` (the Rust cell table is wider), all Rust sites are cells of the table. -/
theorem ob_fine_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (nx a b R : Nat) (oi : Std.Usize) (r1 : Std.I32) (ob : List Nat)
    (hocc : ∀ p, p < 131072 → (s.occ.val[p]!).val ≠ 0 → L42.occ' occ nx p = true)
    (hhd : s.hd.val = a) (htl : s.tl.val = b) (ha : a < 131072) (hb : b < 131072) (hr1 : r1.val = R)
    (hoi : oi.val < s.obs.val.length) (hcnt : (s.obs.val[oi.val]'hoi).cnt.val ≤ 56)
    (hsite : ∀ u < (s.obs.val[oi.val]'hoi).cnt.val, 0 ≤ ((s.obs.val[oi.val]'hoi).site.val[u]!).val ∧
        allowedR ((s.obs.val[oi.val]'hoi).site.val[u]!).val.toNat = true)
    (hsub : ∀ x ∈ ob, ∃ u < (s.obs.val[oi.val]'hoi).cnt.val, ((s.obs.val[oi.val]'hoi).site.val[u]!).val = x) :
    u2rs.search.Search.ob_fine s oi r1 ⦃ r => L42.fine occ nx a b R ob = true → r = true ⦄ := by
  unfold u2rs.search.Search.ob_fine
  let* ⟨cnt, hcnt'⟩ ← ob_cnt_spec s oi hoi
  unfold u2rs.search.Search.ob_fine_loop
  apply loop.spec_decr_nat (fun p => cnt.val - p.2.val)
    (fun p => p.2.val ≤ cnt.val ∧
      ((∃ u < p.2.val, L42.mdist a ((s.obs.val[oi.val]'hoi).site.val[u]!).val.toNat +
          L42.mdist ((s.obs.val[oi.val]'hoi).site.val[u]!).val.toNat b ≤ R ∧
          2 ≤ L42.avail occ nx a b ((s.obs.val[oi.val]'hoi).site.val[u]!).val.toNat) → p.1 = true))
  · rintro ⟨fine, u⟩ ⟨hu, hinv⟩
    simp only at hu hinv ⊢
    unfold u2rs.search.Search.ob_fine_loop.body
    by_cases hu6 : u < cnt
    · simp only [hu6, ite_true]
      by_cases hf : fine = true
      · simp only [hf, ite_true]
        simp only [WP.spec_ok]
        exact fun _ => trivial
      · have hf' : fine = false := by simpa using hf
        subst hf'
        simp only [Bool.false_eq_true, ite_false]
        have hu6' : u.val < (s.obs.val[oi.val]'hoi).cnt.val := by rw [← hcnt']; scalar_tac
        let* ⟨si, hsi⟩ ← ob_site_spec s oi u hoi (by omega)
        have hs := hsite u.val hu6'
        rw [← hsi] at hs
        have hsr : 0 ≤ si.val ∧ si.val < 131072 := by
          have h2 := hs.2
          have h1 := hs.1
          unfold allowedR L42.cx L42.cy L42.cz L42.NS at h2
          simp only [Bool.and_eq_true, decide_eq_true_eq] at h2
          omega
        have hmd := mdist_le a si.val.toNat ha (by omega)
        have hmd2 := mdist_le si.val.toNat b (by omega) hb
        let* ⟨i, hi⟩ ← Geometry.mdist_spec s.hd si (by omega) hsr
        let* ⟨i1, hi1⟩ ← Geometry.mdist_spec si s.tl hsr (by omega)
        rw [hhd, Int.toNat_natCast] at hi
        rw [htl, Int.toNat_natCast] at hi1
        have hbd : i.val + i1.val ≤ 400 := by omega
        step as ⟨i2, hi2⟩
        by_cases hle : i2 ≤ r1
        · simp only [hle, ite_true]
          let* ⟨av, hav0, hav2, hav3⟩ ← free_nbrs_spec h hI nx a b hocc hhd htl si hs.2 hs.1
          step as ⟨u1, hu1⟩
          try simp only [WP.spec_ok]
          refine ⟨by scalar_tac, fun u' hu' hm hv => ?_, by scalar_tac⟩
          by_cases hue : u' = u.val
          · subst hue
            rw [← hsi] at hm hv
            have hx : (2 : Int) ≤ av.val := hav3 (by simpa using hv)
            exact decide_eq_true (by scalar_tac)
          · exact absurd (hinv ⟨u', by scalar_tac, hm, hv⟩) (by simp)
        · simp only [hle, ite_false, bind_ok]
          step as ⟨u1, hu1⟩
          try simp only [WP.spec_ok]
          refine ⟨by scalar_tac, fun u' hu' hm hv => ?_, by scalar_tac⟩
          by_cases hue : u' = u.val
          · subst hue
            rw [← hsi] at hm
            exfalso; apply hle
            have : i2.val ≤ r1.val := by omega
            scalar_tac
          · exact absurd (hinv ⟨u', by scalar_tac, hm, hv⟩) (by simp)
    · simp only [hu6, ite_false]
      simp only [WP.spec_ok]
      intro hfine
      have hcu : u.val = cnt.val := by scalar_tac
      obtain ⟨x, hx, hmx, hax⟩ := (fine_iff _ _ _ _ _ _).mp hfine
      obtain ⟨u', hu', hxu⟩ := hsub x hx
      have hxu' : ((s.obs.val[oi.val]'hoi).site.val[u']!).val.toNat = x := by omega
      exact hinv ⟨u', by rw [hcu, hcnt']; exact hu', by rw [hxu']; exact hmx, by rw [hxu']; exact hax⟩
  · simp
/-- The Rust obligation `oi` against the L42 obligation `ob`: the L42 sites are among the Rust sites, and every
Rust site is a cell of the Rust table (so that `free_nbrs` and `mdist` do not panic). -/
def ObAt (s : Srch) (oi : Std.Usize) (ob : List Nat) : Prop :=
  ∃ hoi : oi.val < s.obs.val.length, (s.obs.val[oi.val]'hoi).cnt.val ≤ 56 ∧
    (∀ u < (s.obs.val[oi.val]'hoi).cnt.val, 0 ≤ ((s.obs.val[oi.val]'hoi).site.val[u]!).val ∧
        allowedR ((s.obs.val[oi.val]'hoi).site.val[u]!).val.toNat = true) ∧
    (∀ x ∈ ob, ∃ u < (s.obs.val[oi.val]'hoi).cnt.val, ((s.obs.val[oi.val]'hoi).site.val[u]!).val = x)

/-- `obs_fine_from t a nn`: the pending obligations `pend[t][a..nn)` are the L42 list `P`, in order. -/
theorem obs_fine_from_spec {s : Srch} {occ : Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N) (hI : Inv s)
    (nx a' b' R : Nat) (t nn : Std.Usize) (r1 : Std.I32)
    (hocc : ∀ p, p < 131072 → (s.occ.val[p]!).val ≠ 0 → L42.occ' occ nx p = true)
    (hhd : s.hd.val = a') (htl : s.tl.val = b') (ha : a' < 131072) (hb : b' < 131072) (hr1 : r1.val = R)
    (ht : t.val < s.pend.val.length) (hnn : nn.val ≤ 224) :
    ∀ (P : List (List Nat)) (a : Std.Usize), nn.val - a.val = P.length → a.val ≤ nn.val →
      (∀ k (hk : k < P.length), ∃ oi : Std.Usize, 0 ≤ ((s.pend.val[t.val]'ht).val[a.val + k]!).val ∧
          oi.val = ((s.pend.val[t.val]'ht).val[a.val + k]!).val ∧ ObAt s oi (P[k]'hk)) →
      Std.WP.dspec (u2rs.search.Search.obs_fine_from s t a nn r1)
        (fun r => P.all (L42.fine occ nx a' b' R) = true → r = true) := by
  intro P
  induction P with
  | nil =>
    intro a hlen han _
    unfold u2rs.search.Search.obs_fine_from
    have : a ≥ nn := by scalar_tac
    simp only [this, ite_true]
    simp [Std.WP.dspec_ok]
  | cons ob P ih =>
    intro a hlen han hP
    unfold u2rs.search.Search.obs_fine_from
    have hlt : ¬ a ≥ nn := by scalar_tac
    simp only [hlt, ite_false]
    obtain ⟨oi0, hpos, hoi0, hobat⟩ := hP 0 (by simp)
    obtain ⟨hoiL, hcnt, hsite, hsub⟩ := hobat
    have hav : a.val < 224 := by scalar_tac
    let* ⟨a1, ha1⟩ ← alloc.vec.Vec.index_usize_spec s.pend t ht
    let* ⟨i, hi⟩ ← Std.Array.index_usize_spec a1 a (by simp; omega)
    have hi' : i = (s.pend.val[t.val]'ht).val[a.val + 0]! := by
      subst ha1; rw [hi]; simp [gb _ _ (show a.val < (s.pend.val[t.val]'ht).val.length by simp; omega)]
    rw [← hi'] at hpos hoi0
    let* ⟨oi, hoi⟩ ← hcast_usize i hpos
    have hoe : oi = oi0 := Std.UScalar.eq_of_val_eq (by omega)
    subst hoe
    let* ⟨b, hb⟩ ← ob_fine_spec h hI nx a' b' R oi r1 ob hocc hhd htl ha hb hr1 hoiL hcnt hsite hsub
    by_cases hbt : b = true
    · rw [if_pos hbt]
      step as ⟨i1, hi1⟩
      have hi1v : i1.val = a.val + 1 := by scalar_tac
      refine Std.WP.dspec_mono (ih i1 (by scalar_tac) (by scalar_tac) ?_) ?_
      · intro k hk
        obtain ⟨oi', hp', ho', hob'⟩ := hP (k + 1) (by simp; omega)
        refine ⟨oi', ?_, ?_, ?_⟩
        · have e : i1.val + k = a.val + (k + 1) := by omega
          rw [e]; exact hp'
        · have e : i1.val + k = a.val + (k + 1) := by omega
          rw [e]; exact ho'
        · simpa using hob'
      · intro r hr hall
        simp only [List.all_cons, Bool.and_eq_true] at hall
        exact hr hall.2
    · rw [if_neg hbt]
      simp only [Std.WP.dspec_ok]
      intro hall
      simp only [List.all_cons, Bool.and_eq_true] at hall
      exact absurd (hb hall.1) hbt

end U2rs
