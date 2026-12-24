import L42.Search
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Leaf.Part2

/-! Part 3 of 3 of `U2rs.Proofs.Leaf` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rsLeaf
open L42
open L42.TreeL42

theorem searchPart_QL (cfg : Cfg) (hN3 : 3 ≤ cfg.N) (w : List Nat) (h : w ∈ (L42.searchPart cfg).out) :
    QL w := by
  unfold L42.searchPart at h
  have hI0 : TInv ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
    unfold TInv
    refine ⟨rfl, rfl, rfl, rfl, by simp [ORG], by simp [ORG], by simp, by simp, ?_⟩
    intro h0
    exact absurd h0 (by decide)
  rcases PQ_all cfg cfg.N hN3 cfg.N _ _ _ w hI0 init_OInv (by simp) h with h' | h'
  · simp [TreeL42.emptyAcc_out] at h'
  · exact h'

/-! ## The closing letter is unique (task 1 of round 3) -/

theorem mv_inj_boxed (x y d : Nat) (hx : 4096 ≤ x) (hy : 4096 ≤ y) (hd : d < 6) (h : mv x d = mv y d) : x = y := by
  rcases TreeL42.six_cases d hd with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mv] at h <;> omega

/-- at a boxed cell `a` the six neighbours are distinct, so the closing letter is unique -/
theorem closing_unique (a c c' : Nat) (ha : 4096 ≤ a) (hc : c < 6) (hc' : c' < 6)
    (h : mv a c = mv a c') : c = c' := by
  rcases TreeL42.six_cases c hc with rfl | rfl | rfl | rfl | rfl | rfl <;>
    rcases TreeL42.six_cases c' hc' with rfl | rfl | rfl | rfl | rfl | rfl <;> simp [mv] at h ⊢ <;> omega

theorem find_six (p : Nat → Bool) (c : Nat) (hc : c < 6) (hpc : p c = true)
    (hbef : ∀ d, d < c → p d = false) : [0, 1, 2, 3, 4, 5].find? p = some c := by
  rcases TreeL42.six_cases c hc with rfl | rfl | rfl | rfl | rfl | rfl
  · simp [List.find?_cons, hpc]
  · simp [List.find?_cons, hbef 0 (by omega), hpc]
  · simp [List.find?_cons, hbef 0 (by omega), hbef 1 (by omega), hpc]
  · simp [List.find?_cons, hbef 0 (by omega), hbef 1 (by omega), hbef 2 (by omega), hpc]
  · simp [List.find?_cons, hbef 0 (by omega), hbef 1 (by omega), hbef 2 (by omega), hbef 3 (by omega), hpc]
  · simp [List.find?_cons, hbef 0 (by omega), hbef 1 (by omega), hbef 2 (by omega), hbef 3 (by omega),
      hbef 4 (by omega), hpc]

/-- the search of L42's `closeLeaf` finds the unique letter `c` with `mv a c = b` -/
theorem closing_find (a b c : Nat) (ha : 4096 ≤ a) (hc : c < 6) (h : mv a c = b) :
    [0, 1, 2, 3, 4, 5].find? (fun d => mv a d == b) = some c := by
  subst h
  apply find_six _ c hc (by simp)
  intro d hd
  exact (beq_eq_false_iff_ne).mpr (fun e => by
    have := closing_unique a d c ha (by omega) hc e
    omega)

/-! ## Obligations are nonempty and distinct (task 2 of round 3) -/

/-- the distinct-site part of the invariant: every obligation has distinct sites -/
def NodupAll (pl : List L42.Ob) : Prop := ∀ ob ∈ pl, ob.Nodup

/-- the invariant on the pending obligations of a node: nonempty and distinct sites -/
def PendNodup (pl : List L42.Ob) : Prop := ∀ ob ∈ pl, ob ≠ [] ∧ ob.Nodup

theorem rv_lt6 (a : Nat) (ha : a < 6) : rv a < 6 := by
  unfold rv; split <;> omega

theorem back_inj_boxed (q q' a : Nat) (hq : 4096 ≤ q) (hq' : 4096 ≤ q') (ha : a < 6)
    (h : back q a = back q' a) : q = q' :=
  mv_inj_boxed q q' (rv a) hq hq' (rv_lt6 a ha) h

theorem curtainOb_cons (occ : Array Bool) (nx a q : Nat) (qs l : List Nat)
    (h : curtainOb occ nx a (q :: qs) = some l) :
    ¬ occ' occ nx (back q a) = true ∧
    ∃ l0, curtainOb occ nx a qs = some l0 ∧ l = (if allowed (back q a) then back q a :: l0 else l0) := by
  unfold curtainOb at h
  by_cases hocc : occ' occ nx (back q a) = true
  · simp [hocc] at h
  · simp only [hocc, if_false, Bool.false_eq_true] at h
    refine ⟨hocc, ?_⟩
    cases hco : curtainOb occ nx a qs with
    | none => rw [hco] at h; simp at h
    | some l0 =>
      rw [hco] at h
      refine ⟨l0, rfl, ?_⟩
      simpa using h.symm

theorem curtainOb_sub (occ : Array Bool) (nx a : Nat) : ∀ (qs : List Nat) (l : List Nat),
    curtainOb occ nx a qs = some l → ∀ x ∈ l, ∃ q ∈ qs, x = back q a
  | [], l, h, x, hx => by
    simp [curtainOb] at h
    subst h
    simp at hx
  | q :: qs, l, h, x, hx => by
    obtain ⟨_, l0, hl0, hl⟩ := curtainOb_cons occ nx a q qs l h
    have ih := curtainOb_sub occ nx a qs l0 hl0
    rw [hl] at hx
    split at hx
    · rcases List.mem_cons.mp hx with h1 | h1
      · exact ⟨q, List.mem_cons_self, h1⟩
      · obtain ⟨q', hq', hx'⟩ := ih x h1
        exact ⟨q', List.mem_cons_of_mem _ hq', hx'⟩
    · obtain ⟨q', hq', hx'⟩ := ih x hx
      exact ⟨q', List.mem_cons_of_mem _ hq', hx'⟩

theorem curtainOb_nodup (occ : Array Bool) (nx a : Nat) (ha : a < 6) : ∀ (qs : List Nat) (l : List Nat),
    qs.Nodup → (∀ q ∈ qs, 4096 ≤ q) → curtainOb occ nx a qs = some l → l.Nodup
  | [], l, _, _, h => by
    simp [curtainOb] at h
    subst h
    exact List.nodup_nil
  | q :: qs, l, hnd, hb, h => by
    obtain ⟨_, l0, hl0, hl⟩ := curtainOb_cons occ nx a q qs l h
    have ih := curtainOb_nodup occ nx a ha qs l0 (List.nodup_cons.mp hnd).2
      (fun x hx => hb x (List.mem_cons_of_mem _ hx)) hl0
    rw [hl]
    split
    · refine List.nodup_cons.mpr ⟨?_, ih⟩
      intro hm
      obtain ⟨q', hq', hx'⟩ := curtainOb_sub occ nx a qs l0 hl0 _ hm
      have heq := back_inj_boxed q q' a (hb q (List.mem_cons_self)) (hb q' (List.mem_cons_of_mem _ hq')) ha hx'
      exact (List.nodup_cons.mp hnd).1 (heq ▸ hq')
    · exact ih

theorem firstOnAxis_mem (A : Nat) : ∀ (ls : List Nat) (m m' d : Nat), firstOnAxis A ls m = some (m', d) → d ∈ ls
  | [], _, _, _, h => by simp [firstOnAxis] at h
  | x :: xs, m, m', d, h => by
    unfold firstOnAxis at h
    split at h
    · cases h
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (firstOnAxis_mem A xs (m + 1) m' d h)

theorem addCurtain_nodupAll (occ : Array Bool) (nx d : Nat) (tail : Bool) (letters vs : List Nat)
    (pend p1 : List (List Nat))
    (hd : d < 6) (hL : ∀ x ∈ letters, x < 6) (hvs : vs.Nodup) (hb : ∀ q ∈ vs, 4096 ≤ q)
    (hp : NodupAll pend) (h : addCurtain occ nx d tail letters vs pend = some p1) : NodupAll p1 := by
  unfold addCurtain at h
  cases hf : firstOnAxis (Lean42.Spec.axis d) letters 0 with
  | none => rw [hf] at h; cases h; exact hp
  | some ma =>
    obtain ⟨m, a⟩ := ma
    rw [hf] at h
    have ha6 : a < 6 := hL a (firstOnAxis_mem _ _ _ _ _ hf)
    dsimp only at h
    split at h
    · rename_i hab
      cases hco : curtainOb occ nx (if tail then d else a) ((vs.drop 1).take (m - 1)) with
      | none =>
        rw [hco] at h
        cases h; exact hp
      | some l =>
        rw [hco] at h
        cases l with
        | nil => cases h
        | cons x xs =>
          cases h
          intro ob hob
          rcases List.mem_cons.mp hob with h1 | h1
          · subst h1
            have hsub : ((vs.drop 1).take (m - 1)).Nodup :=
              List.Nodup.sublist ((List.take_sublist _ _).trans (List.drop_sublist _ _)) hvs
            have hbs : ∀ q ∈ (vs.drop 1).take (m - 1), 4096 ≤ q := fun q hq =>
              hb q (List.mem_of_mem_drop (List.mem_of_mem_take hq))
            exact curtainOb_nodup occ nx _ (by split <;> omega) _ _ hsub hbs hco
          · exact hp ob h1
    · cases h; exact hp

theorem addCorner_nodupAll (occ : Array Bool) (nx : Nat) (cs : Option Nat) (pend p2 : List (List Nat))
    (hp : NodupAll pend) (h : addCorner occ nx cs pend = some p2) : NodupAll p2 := by
  unfold addCorner at h
  cases cs with
  | none => cases h; exact hp
  | some s =>
    dsimp only at h
    split at h
    · cases h; exact hp
    · split at h
      · cases h
        intro ob hob
        rcases List.mem_cons.mp hob with h1 | h1
        · subst h1; exact List.nodup_cons.mpr ⟨by simp, List.nodup_nil⟩
        · exact hp ob h1
      · cases h

theorem raySites_nodup (k : Nat) : (L42.raySites k).Nodup := by
  unfold L42.raySites
  unfold List.Nodup
  rw [List.pairwise_map]
  exact (List.Pairwise.filter _ List.nodup_range).imp (fun h => by omega)

theorem tauStep_nodupAll (occ : Array Bool) (N : Nat) (s1 : St) (nx : Nat) (p : List (List Nat))
    (hp : NodupAll p) : NodupAll (L42.tauStep occ N s1 nx p).2 := by
  unfold L42.tauStep
  split
  · exact hp
  · split
    all_goals (try exact hp)
    all_goals (try dsimp only)
    all_goals (try split)
    all_goals (try exact hp)
    all_goals (intro ob hob
               rcases List.mem_cons.mp hob with h1 | h1
               · subst h1; exact raySites_nodup _
               · exact hp ob h1)

theorem fine_ne_nil (occ : Array Bool) (nx a b R : Nat) (ob : List Nat)
    (h : L42.fine occ nx a b R ob = true) : ob ≠ [] := by
  intro e
  subst e
  simp [L42.fine] at h

theorem nodupAll_filter (nx : Nat) (pl : List (List Nat)) (hp : NodupAll pl) :
    NodupAll (pl.filter fun ob => !(ob.contains nx)) := fun ob hob =>
  hp ob (List.mem_filter.mp hob).1

theorem nodup_append_reverse (A B : List Nat) (h : (A ++ B).Nodup) : (A ++ B.reverse).Nodup := by
  obtain ⟨hA, hB, hd⟩ := List.nodup_append.mp h
  exact List.nodup_append.mpr ⟨hA, ((List.reverse_perm B).nodup_iff).mpr hB, fun a ha b hb => hd a ha b (List.mem_reverse.mp hb)⟩

theorem nodup_perm_swap (Y X : List Nat) (o : Nat) (h : (Y ++ [o] ++ X).Nodup) : (X ++ [o] ++ Y).Nodup := by
  have h1 : (Y ++ [o] ++ X).Perm (X ++ (Y ++ [o])) := List.perm_append_comm
  have h2 : (Y ++ [o]).Perm (o :: Y) := List.perm_append_singleton o Y
  have h3 : (X ++ (Y ++ [o])).Perm (X ++ [o] ++ Y) := by
    have := List.Perm.append_left X h2
    simpa [List.append_assoc] using this
  exact (h1.trans h3).nodup_iff.mp h

/-- the walk's vertex lists `backV` and `fwdV` are distinct and boxed -/
theorem vert_lists (s : St) (occ : Array Bool) (hI : TInv s) (hO : OInv occ s) :
    s.backV.Nodup ∧ (∀ q ∈ s.backV, 4096 ≤ q) ∧ s.fwdV.Nodup ∧ (∀ q ∈ s.fwdV, 4096 ≤ q) := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  obtain ⟨_, _, hnd, hbd, _, _⟩ := hO
  have htp : s.tp = s.tp.dropLast ++ [ORG] := (dropLast_snoc_ORG s.tp a6).symm
  have hhp : s.hp = s.hp.dropLast ++ [ORG] := (dropLast_snoc_ORG s.hp a5).symm
  have hbv : s.backV = s.hp ++ s.tp.dropLast.reverse := by
    unfold St.backV
    congr 1
    conv => lhs; rw [htp]
    simp
  have hfv : s.fwdV = s.tp ++ s.hp.dropLast.reverse := by
    unfold St.fwdV
    congr 1
    conv => lhs; rw [hhp]
    simp
  have hbox : ∀ q ∈ s.hp ++ s.tp.dropLast.reverse, 4096 ≤ q := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h1
    · exact (hbd q (List.mem_append.mpr (Or.inl h1))).1
    · exact (hbd q (List.mem_append.mpr (Or.inr (List.dropLast_subset _ (List.mem_reverse.mp h1))))).1
  have hbox2 : ∀ q ∈ s.tp ++ s.hp.dropLast.reverse, 4096 ≤ q := by
    intro q hq
    rcases List.mem_append.mp hq with h1 | h1
    · exact (hbd q (List.mem_append.mpr (Or.inr h1))).1
    · exact (hbd q (List.mem_append.mpr (Or.inl (List.dropLast_subset _ (List.mem_reverse.mp h1))))).1
  have hnd' : (s.hp.dropLast ++ [ORG] ++ s.tp.dropLast).Nodup := by
    have := hnd
    rw [hhp] at this
    exact this
  have hsw : (s.tp.dropLast ++ [ORG] ++ s.hp.dropLast).Nodup := nodup_perm_swap _ _ _ hnd'
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hbv]; exact nodup_append_reverse _ _ hnd
  · rw [hbv]; exact hbox
  · rw [hfv]
    have : (s.tp ++ s.hp.dropLast).Nodup := by
      rw [htp]; simpa using hsw
    exact nodup_append_reverse _ _ this
  · rw [hfv]; exact hbox2

theorem backL_lt6 (s : St) (hI : TInv s) : ∀ x ∈ s.backL, x < 6 := by
  obtain ⟨_, _, _, _, _, _, a7, a8, _⟩ := hI
  intro x hx
  simp only [St.backL, List.mem_append, List.mem_reverse] at hx
  rcases hx with h | h
  · exact a7 x h
  · exact a8 x h

theorem fwdL_lt6 (s : St) (hI : TInv s) : ∀ x ∈ s.fwdL, x < 6 := by
  obtain ⟨_, _, _, _, _, _, a7, a8, _⟩ := hI
  intro x hx
  simp only [St.fwdL, List.mem_append, List.mem_reverse] at hx
  rcases hx with h | h
  · exact a8 x h
  · exact a7 x h

theorem headStep_PendNodup {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (hpd : NodupAll s.pend) (hd6 : d < 6)
    (h : L42.headStep occ N s d R pln ap fc = some s') : PendNodup s'.pend := by
  obtain ⟨hbV, hbB, hfV, hfB⟩ := vert_lists s occ hI hO
  unfold L42.headStep at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i p1 hc1
  split at h
  · cases h
  rename_i p2 hc2
  split at h
  · rename_i hob
    cases h
    have hp1 : NodupAll p1 := addCurtain_nodupAll occ _ d false s.backL s.backV _ p1 hd6
      (backL_lt6 s hI) hbV hbB (nodupAll_filter _ s.pend hpd) hc1
    have hp2 := addCorner_nodupAll occ _ _ p1 p2 hp1 hc2
    intro ob hob'
    have hf1 := ((Bool.and_eq_true _ _).mp hob).1
    unfold L42.oblOk at hf1
    have hall := ((Bool.and_eq_true _ _).mp hf1).1
    exact ⟨fine_ne_nil _ _ _ _ _ _ (List.all_eq_true.mp hall ob hob'), tauStep_nodupAll _ _ _ _ _ hp2 ob hob'⟩
  · cases h

theorem tailStep_PendNodup {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (hpd : NodupAll s.pend) (hd6 : d < 6)
    (h : L42.tailStep occ N s d R pln ap fc = some s') : PendNodup s'.pend := by
  obtain ⟨hbV, hbB, hfV, hfB⟩ := vert_lists s occ hI hO
  unfold L42.tailStep at h
  dsimp only at h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  split at h
  · cases h
  rename_i p1 hc1
  split at h
  · cases h
  rename_i p2 hc2
  split at h
  · rename_i hob
    cases h
    have hp1 : NodupAll p1 := addCurtain_nodupAll occ _ d true s.fwdL s.fwdV _ p1 hd6
      (fwdL_lt6 s hI) hfV hfB (nodupAll_filter _ s.pend hpd) hc1
    have hp2 := addCorner_nodupAll occ _ _ p1 p2 hp1 hc2
    intro ob hob'
    have hf1 := ((Bool.and_eq_true _ _).mp hob).1
    unfold L42.oblOk at hf1
    have hall := ((Bool.and_eq_true _ _).mp hf1).1
    exact ⟨fine_ne_nil _ _ _ _ _ _ (List.all_eq_true.mp hall ob hob'), tauStep_nodupAll _ _ _ _ _ hp2 ob hob'⟩
  · cases h

/-- one child step (side 0 = head, 1 = tail) keeps `PendNodup` of the pending obligations -/
theorem stepOpt_PendNodup (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s s' : St) (d : Nat)
    (hI : TInv s) (hO : OInv occ s) (hpd : NodupAll s.pend) (hd6 : d < 6)
    (h : stepOpt cfg side fuel occ s d = some s') : PendNodup s'.pend := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    exact headStep_PendNodup hI hO hpd hd6 h
  · rw [if_neg hsd] at h
    exact tailStep_PendNodup hI hO hpd hd6 h

/-- the initial node has no obligations -/
theorem init_PendNodup : PendNodup ([] : List L42.Ob) := fun _ h => absurd h (List.not_mem_nil)

/-! ## DMON7: the corner sites (Rust `full_psi`, search.rs:1703) -/

/-- the corner site at the vertex v_{x+1} (between the letters x and x+1 of the cyclic word), as Rust's `psi_site`
    computes it (`psi_site_spec`, Proofs/Psi.lean): the same arguments as DMON7 in `leafOk` -/
def psiSiteAt (w : List Nat) (pos : Array Nat) (x : Nat) : Option Nat :=
  L42.cornerSite (w.getD ((x + 1 - 1) % w.length) 0) (w.getD ((x + 1) % w.length) 0)
    (pos.getD ((x + 1 - 1) % w.length) 0) (pos.getD ((x + 1 + 1) % w.length) 0)

/-- the full_psi model: every corner site of the word is occupied -/
def PsiOk (occ : Array Bool) (w : List Nat) (pos : Array Nat) : Prop :=
  ∀ x, x < w.length - 1 → ∀ y, psiSiteAt w pos x = some y → occAt occ y = true

theorem cornerSite_occ (occ : Array Bool) (p d vp vn y : Nat)
    (h1 : p = 4 → d < 4 → occAt occ (mv vp d) = true)
    (h2 : d = 5 → p < 4 → occAt occ (back vn p) = true)
    (h3 : p = 2 → d < 2 → occAt occ (mv vp d) = true)
    (h4 : d = 3 → p < 2 → occAt occ (back vn p) = true)
    (hy : L42.cornerSite p d vp vn = some y) : occAt occ y = true := by
  unfold L42.cornerSite at hy
  split at hy
  all_goals (try split at hy)
  all_goals (try split at hy)
  all_goals (try split at hy)
  all_goals (try simp only [Option.some.injEq] at hy)
  all_goals (try subst hy)
  all_goals simp_all

theorem psi_of_leafOk (occ : Array Bool) (w : List Nat) (pos : Array Nat) (hok : leafOk occ w pos = true) :
    PsiOk occ w pos := by
  intro x hx y hy
  have hok' := hok
  unfold leafOk at hok'
  simp only [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hok'
  obtain ⟨⟨⟨⟨⟨-, -⟩, -⟩, -⟩, -⟩, D7⟩ := hok'
  have D := D7 x hx
  obtain ⟨⟨⟨c1, c2⟩, c3⟩, c4⟩ := D
  simp only [Bool.not_eq_true', Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.not_eq_true] at c1 c2 c3 c4
  unfold psiSiteAt at hy
  refine cornerSite_occ occ _ _ _ _ y ?_ ?_ ?_ ?_ hy
  · intro e1 e2
    apply Classical.byContradiction; intro hn
    simp_all
  · intro e1 e2
    apply Classical.byContradiction; intro hn
    simp_all
  · intro e1 e2
    apply Classical.byContradiction; intro hn
    simp_all
  · intro e1 e2
    apply Classical.byContradiction; intro hn
    simp_all

/-- **Task 1 result.** Every word of the L42 search output (with `cfg.N >= 3`) has a leaf occupancy `occ` and
    positions `pos` with `leafOk`, the occupancy is exactly the positions, and the full_ok list model holds
    (DMON4, counts, `NoBack`, and every curtain pair). No named hypotheses. -/
theorem searchPart_model (cfg : Cfg) (hN3 : 3 ≤ cfg.N) (w : List Nat) (h : w ∈ (L42.searchPart cfg).out) :
    ∃ (occ : Array Bool) (pos : Array Nat), leafOk occ w pos = true ∧
      (∀ p, occAt occ p = true ↔ p ∈ pos.toList) ∧
      (w.getD 0 0 < rv (w.getD (w.length - 1) 0) ∧
       (Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w) ∧
       NoBack w ∧ (∀ j, j < w.length → PairOk occ w pos j) ∧ PsiOk occ w pos) := by
  obtain ⟨occ, pos, hok, hocc, hna, hnu⟩ := searchPart_QL cfg hN3 w h
  obtain ⟨h1, h2, h3, h4⟩ := full_ok_model_of_leafOk occ w pos hok hnu hna
  exact ⟨occ, pos, hok, hocc, h1, h2, h3, h4, psi_of_leafOk occ w pos hok⟩

end U2rsLeaf
