/-
  L42.Batch — the batched separation test that `check42 --sep-range` and `--sep-stdin` run, with the
  proof that a `true` answer for a target gives `sepW t w = true` for every word.

  For each word one diagram is extracted and the colouring counts are shared between targets.  A count
  outside the list separates at once; if the first diagram does not separate, `sepW t w` is evaluated.
-/
import L42.Final

namespace L42
open Lean42.Spec L42.Col

def lqEq (a b : LQ) : Bool := a.p == b.p && a.k == b.k && a.T == b.T

theorem lqEq_eq {a b : LQ} (h : lqEq a b = true) : a = b := by
  simp only [lqEq, Bool.and_eq_true, beq_iff_eq] at h
  cases a; cases b
  simp_all

def firstDiagram (w : List Nat) : Option (List Crossing) :=
  colDirs.findSome? fun D => diagram D w

/-- the counts already computed for one diagram -/
abbrev CountCache := Array (LQ × Option Nat)

/-- `countCert q cs`, taken from the cache when `q` is in it -/
def cachedCount (cs : List Crossing) (q : LQ) (c : CountCache) : Option Nat × CountCache :=
  match c.find? (fun p => lqEq p.1 q) with
  | some p => (p.2, c)
  | none => (countCert q cs, c.push (q, countCert q cs))

/-- every entry of the cache is a count of `cs` -/
def CacheOK (cs : List Crossing) (c : CountCache) : Prop := ∀ p ∈ c, p.2 = countCert p.1 cs

theorem cacheOK_empty (cs : List Crossing) : CacheOK cs #[] := by
  intro p hp
  simp at hp

theorem cachedCount_spec (cs : List Crossing) (q : LQ) (c : CountCache) (hc : CacheOK cs c) :
    (cachedCount cs q c).1 = countCert q cs ∧ CacheOK cs (cachedCount cs q c).2 := by
  unfold cachedCount
  split
  · rename_i p hp
    have hq : p.1 = q := lqEq_eq (Array.find?_some (p := fun p : LQ × Option Nat => lqEq p.1 q) hp)
    exact ⟨hq ▸ hc p (Array.mem_of_find?_eq_some hp), hc⟩
  · refine ⟨rfl, ?_⟩
    intro p hp
    rcases Array.mem_push.1 hp with h | h
    · exact hc p h
    · subst h
      rfl

def sepGo (t : Target) (w : List Nat) (cs : List Crossing) :
    List (LQ × List Nat) → CountCache → Bool × CountCache
  | [], c => (sepW t w, c)
  | (q, allowed) :: rest, c =>
    if q.p == 0 then sepGo t w cs rest c
    else
      match (cachedCount cs q c).1 with
      | some cnt =>
        if !allowed.contains cnt then (true, (cachedCount cs q c).2)
        else sepGo t w cs rest (cachedCount cs q c).2
      | none => sepGo t w cs rest (cachedCount cs q c).2

/-- `sepW t w`, through the shared diagram `csOpt` and the cache of its counts -/
def sepWordCached (t : Target) (w : List Nat) (csOpt : Option (List Crossing)) (cache : CountCache) :
    Bool × CountCache :=
  match csOpt with
  | none => (sepW t w, cache)
  | some cs => sepGo t w cs t.qs cache

theorem sepGo_sound (t : Target) (w : List Nat) (cs : List Crossing) (D : V3) (hD : D ∈ colDirs)
    (hcs : diagram D w = some cs) (l : List (LQ × List Nat)) (c : CountCache)
    (hl : ∀ qa ∈ l, qa ∈ t.qs) (hc : CacheOK cs c) :
    CacheOK cs (sepGo t w cs l c).2 ∧ ((sepGo t w cs l c).1 = true → sepW t w = true) := by
  induction l generalizing c with
  | nil => exact ⟨hc, id⟩
  | cons qa rest ih =>
    obtain ⟨q, allowed⟩ := qa
    have hrest : ∀ x ∈ rest, x ∈ t.qs := fun x hx => hl x (List.mem_cons_of_mem _ hx)
    have hspec := cachedCount_spec cs q c hc
    rw [sepGo]
    split
    · exact ih c hrest hc
    · rename_i hp
      split
      · rename_i cnt hcnt
        split
        · rename_i hnot
          refine ⟨hspec.2, fun _ => ?_⟩
          refine List.any_eq_true.2 ⟨(q, allowed), hl _ (List.mem_cons_self ..), ?_⟩
          have hp' : 0 < q.p := Nat.pos_of_ne_zero (by simpa using hp)
          have hsep : sepCheck q allowed w = true := by
            refine List.any_eq_true.2 ⟨D, hD, ?_⟩
            unfold sepCheckD
            rw [hcs]
            simp only [← hspec.1, hcnt]
            exact hnot
          simp [hp', hsep]
        · exact ih _ hrest hspec.2
      · exact ih _ hrest hspec.2

theorem sepWordCached_sound (t : Target) (w : List Nat) (csOpt : Option (List Crossing))
    (cache : CountCache) (hcs : ∀ cs, csOpt = some cs → (∃ D ∈ colDirs, diagram D w = some cs) ∧ CacheOK cs cache)
    (h : (sepWordCached t w csOpt cache).1 = true) : sepW t w = true := by
  unfold sepWordCached at h
  split at h
  · exact h
  · rename_i cs
    obtain ⟨⟨D, hD, hd⟩, hc⟩ := hcs cs rfl
    exact (sepGo_sound t w cs D hD hd t.qs cache (fun _ h => h) hc).2 h

theorem firstDiagram_some (w : List Nat) (cs : List Crossing) (h : firstDiagram w = some cs) :
    ∃ D ∈ colDirs, diagram D w = some cs :=
  List.exists_of_findSome?_eq_some h

/-- one word against every target still passing, sharing the counts -/
def sepRow (csOpt : Option (List Crossing)) (w : List Nat) :
    List (Target × Bool) → CountCache → List (Target × Bool)
  | [], _ => []
  | (t, false) :: rest, c => (t, false) :: sepRow csOpt w rest c
  | (t, true) :: rest, c =>
    (t, (sepWordCached t w csOpt c).1) :: sepRow csOpt w rest (sepWordCached t w csOpt c).2

theorem sepRow_sound (w : List Nat) (csOpt : Option (List Crossing)) (hfd : csOpt = firstDiagram w)
    (l : List (Target × Bool)) (c : CountCache) (hc : ∀ cs, csOpt = some cs → CacheOK cs c) :
    (sepRow csOpt w l c).map Prod.fst = l.map Prod.fst ∧
      ∀ t, (t, true) ∈ sepRow csOpt w l c → (t, true) ∈ l ∧ sepW t w = true := by
  induction l generalizing c with
  | nil => simp [sepRow]
  | cons x rest ih =>
    obtain ⟨t, b⟩ := x
    cases b with
    | false =>
      have := ih c hc
      refine ⟨by simp [sepRow, this.1], fun t' h => ?_⟩
      simp only [sepRow, List.mem_cons, Prod.mk.injEq, Bool.true_eq_false, and_false, false_or] at h
      exact ⟨List.mem_cons_of_mem _ (this.2 t' h).1, (this.2 t' h).2⟩
    | true =>
      have hw : ∀ cs, csOpt = some cs →
          (∃ D ∈ colDirs, diagram D w = some cs) ∧ CacheOK cs c :=
        fun cs h => ⟨firstDiagram_some w cs (hfd ▸ h), hc cs h⟩
      have hc' : ∀ cs, csOpt = some cs → CacheOK cs (sepWordCached t w csOpt c).2 := by
        intro cs h
        obtain ⟨⟨D, hD, hd⟩, hcc⟩ := hw cs h
        subst h
        exact (sepGo_sound t w cs D hD hd t.qs c (fun _ h => h) hcc).1
      have := ih _ hc'
      refine ⟨by simp [sepRow, this.1], fun t' h => ?_⟩
      simp only [sepRow, List.mem_cons, Prod.mk.injEq] at h
      rcases h with ⟨rfl, h⟩ | h
      · exact ⟨List.mem_cons_self .., sepWordCached_sound _ w csOpt c hw h.symm⟩
      · exact ⟨List.mem_cons_of_mem _ (this.2 t' h).1, (this.2 t' h).2⟩

def sepRows (active : List Target) (words : List (List Nat)) : List (Target × Bool) :=
  words.foldl (fun row w => sepRow (firstDiagram w) w row #[]) (active.map (·, true))

/-- for each active target, whether `words.all (sepW t)`; `false` may only be conservative -/
def sepBatch (active : List Target) (words : List (List Nat)) : List (Target × Bool) :=
  sepRows active words

theorem sepBatch_sound (active : List Target) (words : List (List Nat)) (t : Target)
    (h : (t, true) ∈ sepBatch active words) : t ∈ active ∧ words.all (sepW t) = true := by
  suffices ∀ (ws : List (List Nat)) (row : List (Target × Bool)),
      (t, true) ∈ ws.foldl (fun row w => sepRow (firstDiagram w) w row #[]) row →
        (t, true) ∈ row ∧ ∀ w ∈ ws, sepW t w = true by
    obtain ⟨h1, h2⟩ := this words _ h
    refine ⟨?_, List.all_eq_true.2 h2⟩
    simpa using h1
  intro ws
  induction ws with
  | nil => exact fun row h => ⟨h, by simp⟩
  | cons w rest ih =>
    intro row h
    obtain ⟨h1, h2⟩ := ih _ h
    have := (sepRow_sound w (firstDiagram w) rfl row #[] (fun cs _ => cacheOK_empty cs)).2 t h1
    exact ⟨this.1, List.forall_mem_cons.2 ⟨this.2, h2⟩⟩

end L42
