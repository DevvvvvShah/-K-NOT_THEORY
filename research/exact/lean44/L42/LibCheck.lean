/- The composed-move table of the Rust kernel (`-lib`): a decidable check of one entry, and its soundness.
   An entry is an arc `a` (letters) and a list `S` of cells relative to the first vertex of the arc.  The claim:
   a shortest polygon in normal form that contains the arc visits a cell of `S`. -/
import L42.Reduce

namespace Lean42.Spec

def zsum (v : List Nat) : Int := ((verts v).map (·.z)).sum
def ysum (v : List Nat) : Int := ((verts v).map (·.y)).sum

/-- a cell that is empty whenever no cell of `S` is a vertex, for the current arc `v` of original arc `a` -/
def freeCell (a : List Nat) (S : List V3) (v : List Nat) (q : V3) : Bool :=
  decide (q ∉ verts v) && (decide (q ∈ verts a) || decide (q ∈ S))

/-- letters i .. i+k+1 of `v` are a curtain (k = 1: a U-turn) whose cells are all empty -/
def curtainAt (a : List Nat) (S : List V3) (v : List Nat) (i k : Nat) : Bool :=
  decide (1 ≤ k) && decide (i + k + 2 ≤ v.length) &&
  ((List.range k).all fun t => decide (axis (dir v (i + t + 1)) ≠ axis (dir v i))) &&
  decide (dir v (i + k + 1) = rev (dir v i)) &&
  ((List.range (k - 1)).all fun t => freeCell a S v (vtx v (i + t + 2) - unit (dir v i)))

def curtainHit (a : List Nat) (S : List V3) (v : List Nat) : Bool :=
  (List.range v.length).any fun i => (List.range v.length).any fun k => curtainAt a S v i k

def psiLower (a v : List Nat) : Bool :=
  decide (zsum v < zsum a) || (decide (zsum v = zsum a) && decide (ysum v < ysum a))

def flipOK (a : List Nat) (S : List V3) (v : List Nat) (i : Nat) : Bool :=
  decide (1 ≤ i) && decide (i < v.length) && decide (axis (dir v (i - 1)) ≠ axis (dir v i)) &&
  freeCell a S v (vtx v (i - 1) + unit (dir v i))

/-- at most `fuel` flips inside the arc reach a curtain or a smaller potential -/
def libGood (a : List Nat) (S : List V3) : Nat → List Nat → Bool
  | 0, v => curtainHit a S v || psiLower a v
  | fuel + 1, v => curtainHit a S v || psiLower a v ||
      (List.range v.length).any fun i => flipOK a S v i && libGood a S fuel (swapAt v i)

def libEntryOk (a : List Nat) (S : List V3) : Bool := libGood a S 2 a

/-! ## Soundness -/

theorem verts_length' (w : List Nat) : (verts w).length = w.length + 1 := by
  unfold verts
  have h : ∀ (u : V3) (w : List Nat), (vertsFrom u w).length = w.length + 1 := by
    intro u w; induction w generalizing u with
    | nil => rfl
    | cons d ds ih => simp [vertsFrom, ih]
  exact h 0 w

theorem mem_verts_iff (v : List Nat) (q : V3) : q ∈ verts v ↔ ∃ j, j ≤ v.length ∧ vtx v j = q := by
  unfold vtx
  constructor
  · intro h
    obtain ⟨j, hj, e⟩ := List.getElem_of_mem h
    rw [verts_length'] at hj
    exact ⟨j, by omega, by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [verts_length']; omega)]; exact e⟩
  · rintro ⟨j, hj, rfl⟩
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [verts_length']; omega)]
    exact List.getElem_mem _

/-- the vertices of a prefix -/
theorem vtx_prefix (v r : List Nat) (j : Nat) (hj : j ≤ v.length) : vtx (v ++ r) j = vtx v j := by
  induction j with
  | zero => have h0 : ∀ w : List Nat, vtx w 0 = 0 := fun w => by cases w <;> rfl
            rw [h0, h0]
  | succ j ih =>
    have d : dir (v ++ r) j = dir v j := by
      simp [dir, List.getD_eq_getElem?_getD, List.getElem?_append_left (show j < v.length by omega)]
    rw [vtx_succ (v ++ r) j (by simp; omega), vtx_succ v j (by omega), ih (by omega), d]

theorem unit_coord (f : V3 → Int) (hf : f = (fun v => v.y) ∨ f = (fun v => v.z)) (d e : Nat)
    (hd : d < 6) (he : e < 6) (h : axis d ≠ axis e) : f (unit d) = 0 ∨ f (unit e) = 0 := by
  have key : ∀ d < 6, ∀ e < 6, axis d ≠ axis e →
      ((unit d).y = 0 ∨ (unit e).y = 0) ∧ ((unit d).z = 0 ∨ (unit e).z = 0) := by decide
  rcases hf with rfl | rfl
  · exact (key d hd e he h).1
  · exact (key d hd e he h).2

/-- a corner flip changes the potential by exactly the change of the flipped vertex: the minimum is unchanged -/
theorem psiW_flip (f : V3 → Int) (hf : f = (fun v => v.y) ∨ f = (fun v => v.z)) (w : List Nat)
    (hlt : ∀ d ∈ w, d < 6) (hc : Closed w) (i : Nat) (hi1 : 1 ≤ i) (hi : i < w.length)
    (hax : axis (dir w (i - 1)) ≠ axis (dir w i)) :
    (psiW f (swapAt w i) : Int) + f (vtx w i) = psiW f w + f (vtx w (i - 1) + unit (dir w i)) := by
  have hco : IsCoord f := by
    rcases hf with rfl | rfl
    · exact isCoord_y
    · exact isCoord_z
  have hd : ∀ j, j < w.length → dir w j < 6 := fun j hj => by
    unfold dir; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hj]; exact hlt _ (List.getElem_mem _)
  have e1 : vtx w i = vtx w (i - 1) + unit (dir w (i - 1)) := by
    have := vtx_succ w (i - 1) (by omega); rwa [show i - 1 + 1 = i by omega] at this
  have e2 : vtx w (i + 1) = vtx w i + unit (dir w i) := vtx_succ w i hi
  have hq : f (vtx w (i - 1) + unit (dir w i)) = f (vtx w (i - 1)) ∨
      f (vtx w (i - 1) + unit (dir w i)) = f (vtx w (i + 1)) := by
    rcases unit_coord f hf _ _ (hd (i - 1) (by omega)) (hd i hi) hax with h | h
    · right; rw [e2, e1, (hco _ _).2, (hco _ _).2, (hco _ _).2, h]; omega
    · left; rw [(hco _ _).2, h]; omega
  have hv : f (vtx w i) = f (vtx w (i - 1)) ∨ f (vtx w i) = f (vtx w (i + 1)) := by
    rcases unit_coord f hf _ _ (hd (i - 1) (by omega)) (hd i hi) hax with h | h
    · left; rw [e1, (hco _ _).2, h]; omega
    · right; rw [e2, (hco _ _).2, h]; omega
  -- the two neighbours are indices below n (vertex n is vertex 0)
  obtain ⟨k, hk, hki, hkv⟩ : ∃ k, k < w.length ∧ k ≠ i ∧ vtx w k = vtx w (i + 1) := by
    by_cases h : i + 1 < w.length
    · exact ⟨i + 1, h, by omega, rfl⟩
    · refine ⟨0, by omega, by omega, ?_⟩
      rw [show i + 1 = w.length by omega, hc]; cases w <;> rfl
  have g' : ∀ j, j < w.length → f (vtx (swapAt w i) j) =
      if j = i then f (vtx w (i - 1) + unit (dir w i)) else f (vtx w j) := by
    intro j hj
    rw [vtx_swapAt w i hi1 hi j (by omega)]
    by_cases h : j = i <;> simp [h]
  have hlow : lowI (w.length - 1) (fun j => f (vtx (swapAt w i) j)) = lowI (w.length - 1) (fun j => f (vtx w j)) := by
    have lb := lowI_le (w.length - 1) (fun j => f (vtx w j))
    apply lowI_eq
    · intro j hj
      show _ ≤ f (vtx (swapAt w i) j)
      rw [g' j (by omega)]
      split
      · rcases hq with h | h
        · rw [h]; exact lb (i - 1) (by omega)
        · rw [h, ← hkv]; exact lb k (by omega)
      · exact lb j hj
    · obtain ⟨m, hm, em⟩ := lowI_attained (w.length - 1) (fun j => f (vtx w j))
      by_cases h : m = i
      · -- the minimum at i is also attained at a neighbour
        subst h
        rcases hv with h' | h'
        · exact ⟨m - 1, by omega, by rw [g' _ (by omega), if_neg (by omega)]; rw [← em, ← h']⟩
        · exact ⟨k, by omega, by rw [g' _ hk, if_neg hki]; rw [← em, h', hkv]⟩
      · exact ⟨m, hm, by rw [g' _ (by omega), if_neg h]; exact em⟩
  have hsum := sumI_change w.length (fun j => f (vtx w j)) (fun j => f (vtx (swapAt w i) j)) i hi
    (fun j hj hji => by show f (vtx (swapAt w i) j) = f (vtx w j); rw [g' j hj, if_neg hji])
  try dsimp only at hsum
  rw [g' i hi, if_pos rfl] at hsum
  have hge : ∀ (m : Nat) (g : Nat → Int) (c : Int), (∀ j, j < m → c ≤ g j) → (m : Int) * c ≤ sumI m g := by
    intro m g c h
    induction m with
    | zero => simp [sumI]
    | succ m ih =>
      simp only [sumI]
      have := ih (fun j hj => h j (by omega))
      have := h m (by omega)
      push_cast; rw [Int.add_mul]; omega
  have nn : ∀ g : Nat → Int, (0 : Int) ≤ sumI w.length g - w.length * lowI (w.length - 1) g := fun g => by
    have := hge w.length g _ (fun j hj => lowI_le (w.length - 1) g j (by omega))
    omega
  unfold psiW psiOf
  rw [length_swapAt, Int.toNat_of_nonneg (nn _), Int.toNat_of_nonneg (nn _), hlow, hsum]
  omega

theorem sum_map_set (f : V3 → Int) (l : List V3) (i : Nat) (hi : i < l.length) (q : V3) :
    ((l.set i q).map f).sum = (l.map f).sum - f (l.getD i 0) + f q := by
  induction l generalizing i with
  | nil => simp at hi
  | cons x l ih =>
    cases i with
    | zero => simp; omega
    | succ i =>
      simp only [List.set_cons_succ, List.map_cons, List.sum_cons, List.getD_cons_succ]
      rw [ih i (by simpa using hi)]; omega

theorem verts_swapAt (v : List Nat) (i : Nat) (hi1 : 1 ≤ i) (hi : i < v.length) :
    verts (swapAt v i) = (verts v).set i (vtx v (i - 1) + unit (dir v i)) := by
  apply List.ext_getElem (by simp [verts_length'])
  intro j h1 h2
  have hj : j ≤ v.length := by rw [verts_length', length_swapAt] at h1; omega
  have g : ∀ (u : List Nat) (k : Nat) (hk : k < (verts u).length), (verts u)[k] = vtx u k := fun u k hk => by
    unfold vtx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hk]; rfl
  rw [g, vtx_swapAt v i hi1 hi j hj, List.getElem_set]
  by_cases h : j = i
  · simp [h]
  · rw [if_neg h, if_neg (Ne.symm h), g]

theorem mem_vset_iff (w : List Nat) (q : V3) : q ∈ vset w ↔ ∃ j, j < w.length ∧ vtx w j = q := by
  have g : ∀ (j : Nat) (hj : j < (vset w).length), (vset w)[j] = vtx w j := fun j hj => by
    have : j < (verts w).length := by rw [verts_length']; simp [vset] at hj; omega
    unfold vtx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; simp [vset]
  have l : (vset w).length = w.length := by simp [vset, verts_length']
  constructor
  · intro h; obtain ⟨j, hj, e⟩ := List.getElem_of_mem h; exact ⟨j, by omega, by rw [← g j hj]; exact e⟩
  · rintro ⟨j, hj, rfl⟩; rw [← g j (by omega)]; exact List.getElem_mem _

theorem vtx_inj_of_nodup (w : List Nat) (h : (vset w).Nodup) (i j : Nat) (hi : i < w.length) (hj : j < w.length)
    (e : vtx w i = vtx w j) : i = j := by
  have l : (vset w).length = w.length := by simp [vset, verts_length']
  have g : ∀ (j : Nat) (hj : j < (vset w).length), (vset w)[j] = vtx w j := fun j hj => by
    have : j < (verts w).length := by rw [verts_length']; omega
    unfold vtx; rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem this]; simp [vset]
  have ne := List.pairwise_iff_getElem.1 h
  have e' : (vset w)[i]'(by omega) = (vset w)[j]'(by omega) := by rw [g, g]; exact e
  rcases Nat.lt_trichotomy i j with h' | h' | h'
  · exact absurd e' (ne i j (by omega) (by omega) h')
  · exact h'
  · exact absurd e'.symm (ne j i (by omega) (by omega) h')

/-- **soundness of one table entry**: a polygon in normal form that starts with the arc `a` and has no vertex in
    any cell of `S` can be improved by moves that keep the knot type. -/
theorem libEntry_sound (T : List Nat → Prop) (hT : KnotClass T) (a : List Nat) (S : List V3)
    (hok : libEntryOk a S = true) (r : List Nat) (hw : T (a ++ r)) (h8 : 8 ≤ (a ++ r).length)
    (ha : a.length ≤ 6)
    (hord : countAxis 2 (a ++ r) ≤ countAxis 1 (a ++ r) ∧ countAxis 1 (a ++ r) ≤ countAxis 0 (a ++ r)) (hfree : ∀ s ∈ S, s ∉ vset (a ++ r)) :
    ¬ Irred (a ++ r) := by
  intro hirr
  let w := a ++ r
  suffices H : ∀ (fuel : Nat) (v : List Nat), v.length = a.length → Reach w (v ++ r) →
      (∀ x ∈ vset (v ++ r), x ∈ verts v ∨ (x ∉ verts a ∧ x ∈ vset w)) →
      ((psiW (fun v => v.z) (v ++ r) : Int) + zsum a = psiW (fun v => v.z) w + zsum v) →
      ((psiW (fun v => v.y) (v ++ r) : Int) + ysum a = psiW (fun v => v.y) w + ysum v) →
      (∀ A, countAxis A (v ++ r) = countAxis A w) →
      libGood a S fuel v = true → False by
    refine H 2 a rfl Reach.refl ?_ rfl rfl (fun _ => rfl) hok
    intro x hx
    by_cases h : x ∈ verts a
    · exact Or.inl h
    · exact Or.inr ⟨h, hx⟩
  intro fuel
  induction fuel with
  | zero => ?_
  | succ fuel ih => ?_
  all_goals
    intro v hlv hre hvs hz hy hcnt hg
    have hT' : T (v ++ r) := reach_class hT hre hw
    have hp := hT.polygon _ hT'
    have hn : (v ++ r).length = w.length := by simp [w, hlv]
    have hlen : v.length < (v ++ r).length := by rw [hn]; simp [w] at h8 ⊢; omega
    have h8' : 8 ≤ (v ++ r).length := by rw [hn]; exact h8
    have hbet := hirr (v ++ r) hre
    have free : ∀ q, freeCell a S v q = true → q ∉ vset (v ++ r) := by
      intro q hq hm
      simp only [freeCell, Bool.and_eq_true, Bool.or_eq_true, decide_eq_true_eq] at hq
      rcases hvs q hm with h | ⟨hna, hmw⟩
      · exact hq.1 h
      · rcases hq.2 with h | h
        · exact hna h
        · exact hfree q h hmw
    have curt : curtainHit a S v = true → False := by
      intro h
      simp only [curtainHit, List.any_eq_true, List.mem_range] at h
      obtain ⟨i, hi, k, _, hc⟩ := h
      simp only [curtainAt, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, List.mem_range] at hc
      obtain ⟨⟨⟨⟨hk1, hik⟩, hax⟩, hlast⟩, hcells⟩ := hc
      have dv : ∀ j, j < v.length → dir (v ++ r) j = dir v j := fun j hj => by
        simp [dir, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
      have hC := (hbet.2 (by rw [hn])).1 i k (by omega) hk1 (by omega)
        (fun t ht1 htk => by
          rw [Nat.mod_eq_of_lt (by omega), dv _ (by omega), dv _ hi]
          have := hax (t - 1) (by omega)
          rwa [show i + (t - 1) + 1 = i + t by omega] at this)
        (by rw [Nat.mod_eq_of_lt (by omega), dv _ (by omega), dv _ hi]; exact hlast)
      obtain ⟨j, hj2, hjk, hmem⟩ := hC
      rw [Nat.mod_eq_of_lt (show i + j < (v ++ r).length by omega), dv _ hi,
        vtx_prefix v r _ (by omega)] at hmem
      have := hcells (j - 2) (by omega)
      rw [show i + (j - 2) + 2 = i + j by omega] at this
      exact free _ this hmem
    have low : psiLower a v = true → False := by
      intro h
      have hb := (hbet.2 (by rw [hn])).2 (by rw [hcnt, hcnt, hcnt]; exact hord)
      simp only [psiLower, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq] at h
      have h1 : psiW (fun v => v.z) w ≤ psiW (fun v => v.z) (v ++ r) := hb.1
      rcases h with h | ⟨h, h'⟩
      · omega
      · have h2 : psiW (fun v => v.y) w ≤ psiW (fun v => v.y) (v ++ r) := hb.2 (show _ = psiW (fun v => v.z) w by omega)
        omega
  · simp only [libGood, Bool.or_eq_true] at hg
    rcases hg with h | h
    · exact curt h
    · exact low h
  · simp only [libGood, Bool.or_eq_true] at hg
    rcases hg with (h | h) | h
    · exact curt h
    · exact low h
    simp only [List.any_eq_true, List.mem_range, Bool.and_eq_true] at h
    obtain ⟨i, _, hflip, hrec⟩ := h
    simp only [flipOK, Bool.and_eq_true, decide_eq_true_eq] at hflip
    obtain ⟨⟨⟨hi1, hiv⟩, hax⟩, hfc⟩ := hflip
    have dv : ∀ j, j < v.length → dir (v ++ r) j = dir v j := fun j hj => by
      simp [dir, List.getD_eq_getElem?_getD, List.getElem?_append_left hj]
    have hq : vtx (v ++ r) (i - 1) + unit (dir (v ++ r) i) = vtx v (i - 1) + unit (dir v i) := by
      rw [vtx_prefix v r _ (by omega), dv _ hiv]
    have happ : swapAt (v ++ r) i = swapAt v i ++ r := by
      unfold swapAt
      rw [dv i hiv, dv (i - 1) (by omega), List.set_append_left _ _ (by omega),
        List.set_append_left _ _ (by simp; omega)]
    have hiu : i < (v ++ r).length := by omega
    have haxu : axis (dir (v ++ r) (i - 1)) ≠ axis (dir (v ++ r) i) := by rw [dv _ (by omega), dv _ hiv]; exact hax
    have hre' : Reach w (swapAt v i ++ r) := by
      rw [← happ]
      exact Reach.flip i hre hi1 hiu haxu (by rw [hq]; exact free _ hfc)
    have hfz := psiW_flip (fun v => v.z) (Or.inr rfl) (v ++ r) hp.2.1 hp.2.2.1 i hi1 hiu haxu
    have hfy := psiW_flip (fun v => v.y) (Or.inl rfl) (v ++ r) hp.2.1 hp.2.2.1 i hi1 hiu haxu
    rw [happ, hq, vtx_prefix v r _ (by omega)] at hfz hfy
    have hsum : ∀ f : V3 → Int, ((verts (swapAt v i)).map f).sum =
        ((verts v).map f).sum - f (vtx v i) + f (vtx v (i - 1) + unit (dir v i)) := fun f => by
      rw [verts_swapAt v i hi1 hiv, sum_map_set f _ _ (by rw [verts_length']; omega)]; rfl
    refine ih (swapAt v i) (by simpa using hlv) hre' ?_ ?_ ?_ ?_ hrec
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := (mem_vset_iff _ _).1 hx
      have hju : j < (v ++ r).length := by simpa [← happ] using hj
      by_cases hji : j = i
      · left
        refine (mem_verts_iff _ _).2 ⟨i, by simp; omega, ?_⟩
        rw [hji, vtx_prefix (swapAt v i) r i (by simp; omega)]
      · have e : vtx (swapAt v i ++ r) j = vtx (v ++ r) j := by
          rw [← happ, vtx_swapAt (v ++ r) i hi1 hiu j (by omega), if_neg hji]
        rw [e]
        rcases hvs _ ((mem_vset_iff _ _).2 ⟨j, hju, rfl⟩) with h | h
        · left
          obtain ⟨m, hm, em⟩ := (mem_verts_iff _ _).1 h
          have hmi : m ≠ i := by
            intro hmi
            have : vtx (v ++ r) i = vtx (v ++ r) j := by rw [vtx_prefix v r i (by omega), ← hmi]; exact em
            exact hji (vtx_inj_of_nodup _ hp.2.2.2 i j hiu hju this).symm
          refine (mem_verts_iff _ _).2 ⟨m, by simpa using hm, ?_⟩
          rw [vtx_swapAt v i hi1 hiv m hm, if_neg hmi]; exact em
        · exact Or.inr h
    · have := hsum (fun v => v.z); unfold zsum at hz ⊢
      first
        | (dsimp only at hfz this hz ⊢; omega)
        | (rw [this]; omega)
    · have := hsum (fun v => v.y); unfold ysum at hy ⊢
      first
        | (dsimp only at hfy this hy ⊢; omega)
        | (rw [this]; omega)
    · intro A
      rw [← happ, countAxis_swapAt A (v ++ r) i hi1 hiu]; exact hcnt A

/-! ## Arcs anywhere on the polygon -/

theorem irred_rotN (T : List Nat → Prop) (hT : KnotClass T) (w : List Nat) (hw : T w) (h : Irred w) (t : Nat) :
    Irred (rotN t w) := by
  have reach : ∀ t, Reach w (rotN t w) := by
    intro t; induction t with
    | zero => exact Reach.refl
    | succ t ih => exact Reach.rot ih
  have trans : ∀ {u v : List Nat}, Reach w u → Reach u v → Reach w v := by
    intro u v huv hv
    induction hv with
    | refl => exact huv
    | rot _ ih => exact Reach.rot ih
    | rev _ ih => exact Reach.rev ih
    | flip i _ h1 h2 h3 h4 ih => exact Reach.flip i ih h1 h2 h3 h4
    | uturn i _ h1 h2 h3 h4 ih => exact Reach.uturn i ih h1 h2 h3 h4
  have psi : ∀ (f : V3 → Int), IsCoord f → ∀ t, psiW f (rotN t w) = psiW f w := by
    intro f hf t
    induction t with
    | zero => rfl
    | succ t ih =>
      have hp := hT.polygon _ (reach_class hT (reach t) hw)
      rw [rotN, psiW_rotate1 f hf _ (by have := hp.1; omega) hp.2.2.1, ih]
  intro w' hr
  have h' := h w' (trans (reach t) hr)
  rw [length_rotN, psi _ isCoord_z, psi _ isCoord_y]
  exact h'

/-- **the table as the kernel applies it**: in a shortest polygon in normal form, for every table entry and every
    position `i` whose next letters are the entry's arc, some cell of the entry (relative to vertex `i`) is a vertex. -/
theorem libTable_visit (table : List (List Nat × List V3))
    (hok : ∀ e ∈ table, libEntryOk e.1 e.2 = true ∧ e.1.length ≤ 6)
    (T : List Nat → Prop) (hT : KnotClass T) (w : List Nat) (hw : T w) (hirr : Irred w) (h8 : 8 ≤ w.length)
    (hord : countAxis 2 w ≤ countAxis 1 w ∧ countAxis 1 w ≤ countAxis 0 w)
    (e : List Nat × List V3) (he : e ∈ table) (i : Nat) (hi : i < w.length)
    (harc : e.1 = (rotN i w).take e.1.length) : ∃ s ∈ e.2, vtx w i + s ∈ vset w := by
  apply Classical.byContradiction
  intro hno
  have hp := hT.polygon w hw
  have reach : ∀ t, Reach w (rotN t w) := by
    intro t; induction t with
    | zero => exact Reach.refl
    | succ t ih => exact Reach.rot ih
  have split : e.1 ++ (rotN i w).drop e.1.length = rotN i w := by
    have h := List.take_append_drop e.1.length (rotN i w)
    rw [← harc] at h
    exact h
  refine libEntry_sound T hT e.1 e.2 (hok e he).1 ((rotN i w).drop e.1.length) ?_ ?_ (hok e he).2 ?_ ?_ ?_
  · rw [split]; exact reach_class hT (reach i) hw
  · rw [split, length_rotN]; exact h8
  · rw [split, countAxis_rotN, countAxis_rotN, countAxis_rotN]; exact hord
  · intro s hs hm
    rw [split, mem_vset_rotN i w (by omega) hp.2.2.1, Nat.mod_eq_of_lt hi] at hm
    refine hno ⟨s, hs, ?_⟩
    rwa [show vtx w i + s = s + vtx w i by apply V3.ext' <;> simp <;> omega]
  · rw [split]; exact irred_rotN T hT w hw hirr i

end Lean42.Spec

#print axioms Lean42.Spec.libTable_visit
