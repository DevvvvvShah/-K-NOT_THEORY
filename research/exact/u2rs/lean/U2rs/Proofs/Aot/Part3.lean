import U2rs.Proofs.Rel
import U2rs.Proofs.Masks
import U2rs.Proofs.Aot.Part2

/-! Part 3 of 6 of `U2rs.Proofs.Aot` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs
namespace Aot

/-- the body of the first loop of `need3_lo` (one obligation `a20` of list `li`), on the Rust state `s` -/
theorem need3_lo_body_spec (s : u2rs.search.Search) (li np a20 : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (ha : a20.val < np.val) (hnp : np.val ≤ 224)
    (hoi0 : 0 ≤ ((s.pend.val[li.val]!).val[a20.val]!).val)
    (hoi1 : ((s.pend.val[li.val]!).val[a20.val]!).val.toNat < s.obs.val.length)
    (hr : ((s.pend.val[li.val]!).val[a20.val]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo_loop.body s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo a20 ⦃ r =>
      ∃ lo' : Array Std.I32 3#usize, ∃ a22 : Std.Usize, r = ControlFlow.cont (lo', a22) ∧ a22.val = a20.val + 1 ∧ ∀ ob, s.obs.val[((s.pend.val[li.val]!).val[a20.val]!).val.toNat]? = some ob →
        ∀ j < 3, (lo'.val[j]!).val =
          if ob.cnt.val = 1 then min (lo.val[j]!).val (ob.c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_lo_loop.body
  have ha' : a20 < np := by scalar_tac
  simp only [ha', if_true]
  step as ⟨a21, ha21⟩
  step as ⟨oi, hoi⟩
  have hoiv : oi.val = ((s.pend.val[li.val]!).val[a20.val]!).val := by
    have hrl : (s.pend.val[li.val]!).val.length = 224 := by
      have := (s.pend.val[li.val]!).property
      simpa using this
    rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a20.val (by omega)]
  step*
  all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
  have hr' : oi ≠ s.rayidx := by
    intro h; apply hr; rw [← hoiv, h]
  step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
  have hq03 : q0.val ≤ 3 := by
    rcases em (o.cnt.val = 1) with h | h
    · have := hq0a h; omega
    · have := hq0b h; omega
  step with widen_lo_spec o1.c1 lo q0 hq03 as ⟨lo1, hlo1⟩
  step as ⟨a22, ha22⟩
  refine ⟨lo1, a22, rfl, ha22, ?_⟩
  intro ob hob
  have hk : i11.val = ((s.pend.val[li.val]!).val[a20.val]!).val.toNat := by omega
  have hk12 : i12.val = i11.val := by omega
  rw [← hk] at hob
  have hb11 : i11.val < s.obs.val.length := by omega
  rw [List.getElem?_eq_getElem hb11] at hob
  have hobj := Option.some.inj hob
  have ho : o = ob := o_post.trans hobj
  have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
  subst ho
  intro j hj
  rw [hlo1 j hj, o1e]
  by_cases hc : o.cnt.val = 1
  · have h0 := hq0a hc
    rw [if_pos (by omega : q0.val ≤ j), if_pos hc]
  · have h3 := hq0b hc
    rw [if_neg (by omega : ¬ q0.val ≤ j), if_neg hc]

/-! ### The one-site values read by the loops -/

/-- the values `sg k` (for `k < a`) that are present, in order -/
def sglList (sg : Nat → Option Int) : Nat → List Int
  | 0 => []
  | a + 1 => sglList sg a ++ (sg a).toList

theorem foldr_min_shift (L : List Int) (v c : Int) :
    L.foldr min (min v c) = min v (L.foldr min c) := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.foldr_cons, ih]; omega

theorem sglList_fold_succ (sg : Nat → Option Int) (a : Nat) (c : Int) :
    (sglList sg (a + 1)).foldr min c =
      match sg a with
      | some v => min v ((sglList sg a).foldr min c)
      | none => (sglList sg a).foldr min c := by
  simp only [sglList]
  rcases h : sg a with _ | v
  · simp [List.foldr_append]
  · simp [List.foldr_append, foldr_min_shift]

theorem foldr_max_shift (L : List Int) (v c : Int) :
    L.foldr max (max v c) = max v (L.foldr max c) := by
  induction L with
  | nil => simp
  | cons x L ih => simp only [List.foldr_cons, ih]; omega

theorem sglList_fold_succ_max (sg : Nat → Option Int) (a : Nat) (c : Int) :
    (sglList sg (a + 1)).foldr max c =
      match sg a with
      | some v => max v ((sglList sg a).foldr max c)
      | none => (sglList sg a).foldr max c := by
  simp only [sglList]
  rcases h : sg a with _ | v
  · simp [List.foldr_append]
  · simp [List.foldr_append, foldr_max_shift]

/-- the obligation behind entry `k` of row `li` of the pending table (none when the index is not in `obs`) -/
def entryOb (s : u2rs.search.Search) (li k : Nat) : Option u2rs.search.Ob :=
  s.obs.val[((s.pend.val[li]!).val[k]!).val.toNat]?

/-- the one-site value of entry `k` on axis `j`: its coordinate when the obligation has one site -/
def sgOf (s : u2rs.search.Search) (li j k : Nat) : Option Int :=
  match entryOb s li k with
  | some ob => if ob.cnt.val = 1 then some (ob.c1.val[j]!).val else none
  | none => none

/-- the first loop of `need3_lo` over the pending list `li`, starting from `lo`, computes the fold of `min` over the
one-site values (`widen_lo` lowers each axis to the coordinate of every one-site obligation) -/
theorem need3_lo_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_lo_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgOf s li.val j) np.val).foldr min (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_lo_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgOf s li.val j) p.2.val).foldr min (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_lo_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      have hr := hr a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      have hr' : oi ≠ s.rayidx := by
        intro h; apply hr; rw [← hoiv, h]
      step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
      have hq03 : q0.val ≤ 3 := by
        rcases em (o.cnt.val = 1) with h | h
        · have := hq0a h; omega
        · have := hq0b h; omega
      step with widen_lo_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgOf s li.val j a.val = if o.cnt.val = 1 then some (o.c1.val[j]!).val else none := by
        unfold sgOf; rw [hent]
      rw [sglList_fold_succ, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : o.cnt.val = 1
      · have h0 := hq0a hc
        simp only [hc, if_true, if_pos (show q0.val ≤ j by omega)]
        exact min_comm _ _
      · have h3 := hq0b hc
        simp only [hc, if_false, if_neg (show ¬ q0.val ≤ j by omega)]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩

/-! ## need3_hi (mirror of need3_lo with max) -/

theorem widen_hi_spec (c1 lo : Array Std.I32 3#usize) (q0 : Std.Usize) (hq : q0.val ≤ 3) :
    u2rs.search.Search.widen_hi_loop c1 lo q0 ⦃ r => ∀ j < 3, (r.val[j]!).val =
      if q0.val ≤ j then max (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.widen_hi_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.val)
    (fun p => p.2.val ≤ 3 ∧ q0.val ≤ p.2.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      if q0.val ≤ j ∧ j < p.2.val then max (lo.val[j]!).val (c1.val[j]!).val else (lo.val[j]!).val)
  · rintro ⟨lo1, q1⟩ ⟨h3, hq0, hinv⟩
    simp only at h3 hq0 hinv ⊢
    unfold u2rs.search.Search.widen_hi_loop.body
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
        have hcl' : i1.val < i.val := by scalar_tac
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
        have hcl' : i.val ≤ i1.val := by scalar_tac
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

theorem need3_hi_body_spec (s : u2rs.search.Search) (li np a20 : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (ha : a20.val < np.val) (hnp : np.val ≤ 224)
    (hoi0 : 0 ≤ ((s.pend.val[li.val]!).val[a20.val]!).val)
    (hoi1 : ((s.pend.val[li.val]!).val[a20.val]!).val.toNat < s.obs.val.length)
    (hr : ((s.pend.val[li.val]!).val[a20.val]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi_loop.body s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo a20 ⦃ r =>
      ∃ lo' : Array Std.I32 3#usize, ∃ a22 : Std.Usize, r = ControlFlow.cont (lo', a22) ∧ a22.val = a20.val + 1 ∧ ∀ ob, s.obs.val[((s.pend.val[li.val]!).val[a20.val]!).val.toNat]? = some ob →
        ∀ j < 3, (lo'.val[j]!).val =
          if ob.cnt.val = 1 then max (lo.val[j]!).val (ob.c1.val[j]!).val else (lo.val[j]!).val ⦄ := by
  unfold u2rs.search.Search.need3_hi_loop.body
  have ha' : a20 < np := by scalar_tac
  simp only [ha', if_true]
  step as ⟨a21, ha21⟩
  step as ⟨oi, hoi⟩
  have hoiv : oi.val = ((s.pend.val[li.val]!).val[a20.val]!).val := by
    have hrl : (s.pend.val[li.val]!).val.length = 224 := by
      have := (s.pend.val[li.val]!).property
      simpa using this
    rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a20.val (by omega)]
  step*
  all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
  have hr' : oi ≠ s.rayidx := by
    intro h; apply hr; rw [← hoiv, h]
  step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
  have hq03 : q0.val ≤ 3 := by
    rcases em (o.cnt.val = 1) with h | h
    · have := hq0a h; omega
    · have := hq0b h; omega
  step with widen_hi_spec o1.c1 lo q0 hq03 as ⟨lo1, hlo1⟩
  step as ⟨a22, ha22⟩
  refine ⟨lo1, a22, rfl, ha22, ?_⟩
  intro ob hob
  have hk : i11.val = ((s.pend.val[li.val]!).val[a20.val]!).val.toNat := by omega
  have hk12 : i12.val = i11.val := by omega
  rw [← hk] at hob
  have hb11 : i11.val < s.obs.val.length := by omega
  rw [List.getElem?_eq_getElem hb11] at hob
  have hobj := Option.some.inj hob
  have ho : o = ob := o_post.trans hobj
  have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
  subst ho
  intro j hj
  rw [hlo1 j hj, o1e]
  by_cases hc : o.cnt.val = 1
  · have h0 := hq0a hc
    rw [if_pos (by omega : q0.val ≤ j), if_pos hc]
  · have h3 := hq0b hc
    rw [if_neg (by omega : ¬ q0.val ≤ j), if_neg hc]

theorem need3_hi_loop_spec (s : u2rs.search.Search) (li np : Std.Usize) (lo : Array Std.I32 3#usize)
    (hli : li.val < s.pend.val.length) (hnp : np.val ≤ 224)
    (hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val)
    (hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length)
    (hr : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val ≠ s.rayidx.val) :
    u2rs.search.Search.need3_hi_loop s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st s.red s.out s.hd s.tl s.tst s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr li np lo 0#usize ⦃ r => ∀ j < 3,
      (r.val[j]!).val = ((sglList (sgOf s li.val j) np.val).foldr max (lo.val[j]!).val) ⦄ := by
  unfold u2rs.search.Search.need3_hi_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.val)
    (fun p => p.2.val ≤ np.val ∧ ∀ j < 3, (p.1.val[j]!).val =
      (sglList (sgOf s li.val j) p.2.val).foldr max (lo.val[j]!).val)
  · rintro ⟨lo1, a⟩ ⟨hle, hinv⟩
    simp only at hle hinv ⊢
    unfold u2rs.search.Search.need3_hi_loop.body
    by_cases ha : a < np
    · simp only [ha, if_true]
      have ha' : a.val < np.val := by scalar_tac
      have ha'' : a < np := ha
      have hoi0 := hoi0 a.val ha'
      have hoi1 := hoi1 a.val ha'
      have hr := hr a.val ha'
      step as ⟨a21, ha21⟩
      step as ⟨oi, hoi⟩
      have hoiv : oi.val = ((s.pend.val[li.val]!).val[a.val]!).val := by
        have hrl : (s.pend.val[li.val]!).val.length = 224 := by
          have := (s.pend.val[li.val]!).property
          simpa using this
        rw [hoi, ha21, ← U2rs.gb s.pend.val li.val hli, ← U2rs.gb (s.pend.val[li.val]!).val a.val (by omega)]
      step*
      all_goals (try (simp only [alloc.vec.Vec.length] at *; omega))
      have hr' : oi ≠ s.rayidx := by
        intro h; apply hr; rw [← hoiv, h]
      step with widen_from_spec _ o.cnt oi hr' as ⟨q0, hq0a, hq0b⟩
      have hq03 : q0.val ≤ 3 := by
        rcases em (o.cnt.val = 1) with h | h
        · have := hq0a h; omega
        · have := hq0b h; omega
      step with widen_hi_spec o1.c1 lo1 q0 hq03 as ⟨lo2, hlo2⟩
      step as ⟨a22, ha22⟩
      have hk : i11.val = ((s.pend.val[li.val]!).val[a.val]!).val.toNat := by omega
      have hk12 : i12.val = i11.val := by omega
      have hb11 : i11.val < s.obs.val.length := by omega
      have hent : entryOb s li.val a.val = some o := by
        unfold entryOb
        rw [← hk, List.getElem?_eq_getElem hb11, o_post]
      have o1e : o1 = o := by simp only [o1_post, o_post, hk12]
      refine ⟨by omega, ?_, by omega⟩
      rw [ha22]
      intro j hj
      have hsg : sgOf s li.val j a.val = if o.cnt.val = 1 then some (o.c1.val[j]!).val else none := by
        unfold sgOf; rw [hent]
      rw [sglList_fold_succ_max, hsg, hlo2 j hj, o1e, hinv j hj]
      by_cases hc : o.cnt.val = 1
      · have h0 := hq0a hc
        simp only [hc, if_true, if_pos (show q0.val ≤ j by omega)]
        exact max_comm _ _
      · have h3 := hq0b hc
        simp only [hc, if_false, if_neg (show ¬ q0.val ≤ j by omega)]
    · have hnp' : a.val = np.val := by scalar_tac
      simp only [ha, if_false]
      try simp only [WP.spec_ok]
      intro j hj
      rw [hinv j hj, hnp']
  · simp only
    refine ⟨by simp, fun j _ => by simp [sglList]⟩

end U2rs.Aot

namespace U2rs.Aot

/-! ## 10. Coordinate helpers, `axNeed` bridge, `WP.spec` helpers, `imax`/`coord`/`evenUp` -/

/-- Axis selector matching L42's coordinate functions `cx`, `cy`, `cz`. -/
def axCoord : Nat → (Nat → Int)
  | 0 => L42.cx
  | 1 => L42.cy
  | _ => L42.cz

theorem cx_bounds (p : Nat) : -32 ≤ L42.cx p ∧ L42.cx p ≤ 31 := by
  try unfold L42.cx
  omega

theorem cy_bounds (p : Nat) : -32 ≤ L42.cy p ∧ L42.cy p ≤ 31 := by
  try unfold L42.cy
  omega

theorem cz_bounds (p : Nat) (hp : p < 131072) : -32 ≤ L42.cz p ∧ L42.cz p ≤ 31 := by
  try unfold L42.cz
  omega

theorem axCoord_bounds (j p : Nat) (hp : p < 131072) : -32 ≤ axCoord j p ∧ axCoord j p ≤ 31 := by
  cases j with
  | zero => exact cx_bounds p
  | succ j =>
    cases j with
    | zero => exact cy_bounds p
    | succ _ => exact cz_bounds p hp

/-- Unfold `L42.axNeed` to the `multiNeed` over `sglRange` form used by `axis_bound`. -/
theorem axNeed_eq (co : Nat → Int) (a b : Nat) (pl : List L42.Ob) :
    L42.axNeed co a b pl =
      L42.multiNeed co (co a) (co b)
        (L42.sglRange co pl (min (co a) (co b)) (max (co a) (co b))).1
        (L42.sglRange co pl (min (co a) (co b)) (max (co a) (co b))).2 pl := by
  unfold L42.axNeed
  dsimp only

theorem trav_nonneg (ca cb l h : Int) (hla : l ≤ ca) (hah : ca ≤ h) (hlb : l ≤ cb) (hbh : cb ≤ h) :
    0 ≤ L42.trav ca cb l h := by
  unfold L42.trav
  omega

theorem trav_le_1000 (ca cb l h : Int)
    (hca : -32 ≤ ca ∧ ca ≤ 31) (hcb : -32 ≤ cb ∧ cb ≤ 31)
    (hl : -32 ≤ l ∧ l ≤ 31) (hh : -32 ≤ h ∧ h ≤ 31) :
    L42.trav ca cb l h ≤ 1000 := by
  unfold L42.trav
  omega

end Aot
end U2rs
