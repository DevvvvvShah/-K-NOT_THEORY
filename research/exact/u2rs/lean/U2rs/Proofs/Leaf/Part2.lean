import L42.Search
import U2rs.Proofs.TreeL42
import U2rs.Proofs.Leaf.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Leaf` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
namespace U2rsLeaf
open L42
open L42.TreeL42

theorem chainT_cons : ∀ (tp td : List Nat) (x d : Nat), ChainT tp td → tp ≠ [] → mv x d = tp.headD 0 →
    ChainT (x :: tp) (d :: td)
  | p :: q :: ps, e :: es, x, d, h, _, hm => by
    obtain ⟨h1, h2⟩ : mv p e = q ∧ ChainT (q :: ps) es := h
    show mv x d = p ∧ ChainT (p :: q :: ps) (e :: es)
    exact ⟨by simpa using hm, ⟨h1, h2⟩⟩
  | [p], [], x, d, _, _, hm => by
    show mv x d = p ∧ True
    exact ⟨by simpa using hm, trivial⟩
  | [], _, _, _, _, hne, _ => absurd rfl hne
  | [p], e :: es, _, _, h, _, _ => by
    simp [ChainT] at h
  | p :: q :: ps, [], _, _, h, _, _ => by
    simp [ChainT] at h

theorem chainT_getD : ∀ (P W : List Nat), ChainT P W → ∀ k, k < W.length →
    mv (P.getD k 0) (W.getD k 0) = P.getD (k + 1) 0
  | p :: q :: ps, e :: es, h, k, hk => by
    obtain ⟨h1, h2⟩ : mv p e = q ∧ ChainT (q :: ps) es := h
    cases k with
    | zero => simpa using h1
    | succ k =>
      have := chainT_getD (q :: ps) es h2 k (by simp at hk; omega)
      simpa using this
  | [p], [], _, k, hk => by simp at hk
  | [], W, h, k, hk => by simp [ChainT] at h
  | p :: q :: ps, [], h, _, _ => by simp [ChainT] at h
  | [p], e :: es, h, _, _ => by simp [ChainT] at h

/-- the invariant of a state with its occupancy array: the array marks exactly the placed vertices, the vertices
    `hp ++ tp.dropLast` are distinct (ORG once), all placed vertices are allowed (>= 4096 and < NS), the head walk
    `hp.reverse`/`hd.reverse` and the tail walk `tp`/`td` are forward chains -/
def OInv (occ : Array Bool) (s : St) : Prop :=
  occ.size = NS ∧
  (∀ p, occAt occ p = true ↔ (p ∈ s.hp ∨ p ∈ s.tp)) ∧
  (s.hp ++ s.tp.dropLast).Nodup ∧
  (∀ p ∈ s.hp ++ s.tp, 4096 ≤ p ∧ p < NS) ∧
  ChainT s.hp.reverse s.hd.reverse ∧
  ChainT s.tp s.td

theorem headStep_OInv {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (h : headStep occ N s d R pln ap fc = some s') : OInv (occ.set! s'.hdE true) s' := by
  obtain ⟨hf, hH, hT, hhp, hhd, htp, htd, hal⟩ := headStep_spec h
  obtain ⟨hs, hocc, hnd, hbd, hch1, hch2⟩ := hO
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  have hnx : s'.hdE = mv s.hdE d := by simp [St.hdE, hhp]
  have hlt := allowed_lt _ hal
  have hge := allowed_ge _ hal
  have hnot : ¬ (mv s.hdE d ∈ s.hp ∨ mv s.hdE d ∈ s.tp) := by
    intro hm
    have h1 := (hocc (mv s.hdE d)).2 hm
    unfold occAt at h1
    rw [hf] at h1
    exact Bool.false_ne_true h1
  have hnotA : mv s.hdE d ∉ s.hp ++ s.tp.dropLast := fun hm => by
    rcases List.mem_append.mp hm with h1 | h1
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr (List.dropLast_subset _ h1))
  rw [hnx]
  unfold OInv
  refine ⟨by rw [Array.size_set!, hs], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [occAt_set occ _ p (by rw [hs]; exact hlt)]
    rw [hhp, htp, hocc p]
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inl (Or.inl h1)
      · rcases h1 with h2 | h2
        · exact Or.inl (Or.inr h2)
        · exact Or.inr h2
    · rintro ((h1 | h1) | h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inl h1)
      · exact Or.inr (Or.inr h1)
  · rw [hhp, htp, List.cons_append]
    exact List.nodup_cons.mpr ⟨hnotA, hnd⟩
  · intro p hp
    rw [hhp, htp] at hp
    rcases List.mem_append.mp hp with h1 | h1
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨by omega, hlt⟩
      · exact hbd p (List.mem_append.mpr (Or.inl h2))
    · exact hbd p (List.mem_append.mpr (Or.inr h1))
  · rw [hhp, hhd]
    simp only [List.reverse_cons]
    refine chainT_snoc s.hd.reverse s.hp.reverse d (mv s.hdE d) hch1 (by simp [a1, a3]) ?_
    intro q hq
    rw [List.getLast?_reverse] at hq
    obtain ⟨x, xs, hx⟩ : ∃ x xs, s.hp = x :: xs := by
      cases hpp : s.hp with
      | nil => exact absurd a1 (by simp [hpp])
      | cons x xs => exact ⟨x, xs, rfl⟩
    rw [hx] at hq
    simp only [List.head?_cons, Option.some.injEq] at hq
    have hqE : s.hdE = q := by simp [St.hdE, hx, hq]
    rw [← hqE]
  · rw [htp, htd]; exact hch2

theorem tailStep_OInv {occ : Array Bool} {N : Nat} {s s' : St} {d R : Nat} {pln ap fc : Bool}
    (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (h : tailStep occ N s d R pln ap fc = some s') :
    OInv (occ.set! s'.tlE true) s' := by
  obtain ⟨hf, hH, hT, hhp, hhd, htp, htd, hal⟩ := tailStep_spec h
  obtain ⟨hs, hocc, hnd, hbd, hch1, hch2⟩ := hO
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  have hnx : s'.tlE = back s.tlE d := by simp [St.tlE, htp]
  have hlt := allowed_lt _ hal
  have hge := allowed_ge _ hal
  have htlne : s.tp ≠ [] := by
    intro e; rw [e] at a2; simp at a2
  have htlmem : s.tlE ∈ s.tp := by
    obtain ⟨x, xs, hx⟩ : ∃ x xs, s.tp = x :: xs := by
      cases hpp : s.tp with
      | nil => exact absurd hpp htlne
      | cons x xs => exact ⟨x, xs, rfl⟩
    simp [St.tlE, hx]
  have htlb := hbd s.tlE (List.mem_append.mpr (Or.inr htlmem))
  have hnot : ¬ (back s.tlE d ∈ s.hp ∨ back s.tlE d ∈ s.tp) := by
    intro hm
    have h1 := (hocc (back s.tlE d)).2 hm
    unfold occAt at h1
    rw [hf] at h1
    exact Bool.false_ne_true h1
  have hnotA : back s.tlE d ∉ s.hp ++ s.tp.dropLast := fun hm => by
    rcases List.mem_append.mp hm with h1 | h1
    · exact hnot (Or.inl h1)
    · exact hnot (Or.inr (List.dropLast_subset _ h1))
  rw [hnx]
  unfold OInv
  refine ⟨by rw [Array.size_set!, hs], ?_, ?_, ?_, ?_, ?_⟩
  · intro p
    rw [occAt_set occ _ p (by rw [hs]; exact hlt)]
    rw [htp, hhp, hocc p]
    simp only [List.mem_cons]
    constructor
    · rintro (h1 | h1)
      · exact Or.inr (Or.inl h1)
      · rcases h1 with h2 | h2
        · exact Or.inl h2
        · exact Or.inr (Or.inr h2)
    · rintro (h1 | h1 | h1)
      · exact Or.inr (Or.inl h1)
      · exact Or.inl h1
      · exact Or.inr (Or.inr h1)
  · rw [hhp, htp, List.dropLast_cons_of_ne_nil htlne]
    exact nodup_ins s.hp s.tp.dropLast _ hnd hnotA
  · intro p hp
    rw [hhp, htp] at hp
    rcases List.mem_append.mp hp with h1 | h1
    · exact hbd p (List.mem_append.mpr (Or.inl h1))
    · rcases List.mem_cons.mp h1 with rfl | h2
      · exact ⟨by omega, hlt⟩
      · exact hbd p (List.mem_append.mpr (Or.inr h2))
  · rw [hhp, hhd]
    exact hch1
  · rw [htp, htd]
    refine chainT_cons s.tp s.td _ d hch2 htlne ?_
    have hm : mv (back s.tlE d) d = s.tlE := (mv_cancel s.tlE d (by omega) hd6).2
    rw [hm]
    unfold St.tlE
    exact headD_eq _ htlne _ _ |> fun e => e

theorem getD_app_left' (X Y : List Nat) (k d : Nat) (h : k < X.length) : (X ++ Y).getD k d = X.getD k d := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_append_left h]

theorem init_OInv : OInv ((Array.replicate NS false).set! ORG true)
    ⟨0, 0, [ORG], [], [ORG], [], ⟨0, 0, 0⟩, [], 0⟩ := by
  have hlt : ORG < (Array.replicate NS false).size := by simp [NS, ORG]
  refine ⟨by simp [NS], ?_, by simp, ?_, trivial, trivial⟩
  · intro p
    rw [occAt_set _ _ _ hlt, occAt_replicate]
    simp
  · intro p hp
    simp at hp
    subst hp
    exact ⟨by simp [ORG], by simp [ORG, NS]⟩

/-- the walk of a leaf: consecutive vertices of `P` are joined by the letters of `W`, cyclically -/
theorem leaf_walk (occ : Array Bool) (s : St) (c : Nat) (hI : TInv s) (hO : OInv occ s)
    (hc : mv s.hdE c = s.tlE) :
    ∀ k < (s.hd.reverse ++ c :: s.td).length,
      mv ((s.hp.reverse ++ s.tp.dropLast).getD k 0) ((s.hd.reverse ++ c :: s.td).getD k 0)
        = (s.hp.reverse ++ s.tp.dropLast).getD ((k + 1) % (s.hd.reverse ++ c :: s.td).length) 0 := by
  obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
  obtain ⟨_, _, _, _, hA, hT⟩ := hO
  have htpne : s.tp ≠ [] := by intro e; rw [e] at a2; simp at a2
  have hlenW : (s.hd.reverse ++ c :: s.td).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_cons, a3, a4]; omega
  have hlenP : (s.hp.reverse ++ s.tp.dropLast).length = s.H + 1 + s.T := by
    simp only [List.length_append, List.length_reverse, List.length_dropLast, a1, a2]; omega
  have hglue : ChainT (s.hp.reverse ++ s.tp) (s.hd.reverse ++ c :: s.td) := by
    refine chainT_glue s.hd.reverse s.hp.reverse s.tp s.td c hA ?_ htpne ?_ hT
    · simp [a1, a3]
    · intro q hq
      rw [List.getLast?_reverse] at hq
      obtain ⟨x, xs, hx⟩ : ∃ x xs, s.hp = x :: xs := by
        cases hpp : s.hp with
        | nil => exact absurd a1 (by simp [hpp])
        | cons x xs => exact ⟨x, xs, rfl⟩
      rw [hx] at hq
      simp only [List.head?_cons, Option.some.injEq] at hq
      have hqE : s.hdE = q := by simp [St.hdE, hx, hq]
      rw [← hqE, hc]
      show s.tp.headD ORG = s.tp.headD 0
      exact headD_eq _ htpne _ _
  have hPext : (s.hp.reverse ++ s.tp.dropLast) ++ [ORG] = s.hp.reverse ++ s.tp := by
    rw [List.append_assoc, dropLast_snoc_ORG s.tp a6]
  intro k hk
  have hch := chainT_getD _ _ hglue k hk
  rw [← hPext] at hch
  rw [hlenW] at hk ⊢
  rcases Nat.lt_or_ge (k + 1) (s.H + 1 + s.T) with hk1 | hk1
  · rw [Nat.mod_eq_of_lt hk1]
    have e0 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD k 0 = (s.hp.reverse ++ s.tp.dropLast).getD k 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    have e1 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD (k + 1) 0 = (s.hp.reverse ++ s.tp.dropLast).getD (k + 1) 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    rw [e0, e1] at hch
    exact hch
  · have hkn : k + 1 = s.H + 1 + s.T := by omega
    rw [hkn, Nat.mod_self]
    have hP0 : (s.hp.reverse ++ s.tp.dropLast).getD 0 0 = ORG := by
      rw [getD_app_left' _ _ _ _ (by simp [a1])]
      exact reverse_getD_ORG _ a5
    rw [hkn] at hch
    have eORG : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD (s.H + 1 + s.T) 0 = ORG := by
      rw [← hlenP]; simp
    rw [eORG] at hch
    have e0 : ((s.hp.reverse ++ s.tp.dropLast) ++ [ORG]).getD k 0 = (s.hp.reverse ++ s.tp.dropLast).getD k 0 :=
      getD_app_left' _ _ _ _ (by rw [hlenP]; omega)
    rw [e0] at hch
    rw [hP0]
    exact hch

/-- a finished word of the search: a leaf occupancy and positions for which `leafOk` holds, the occupancy is exactly the
    positions, and the word has no adjacent reversal and no same-axis U-turn -/
def QL (w : List Nat) : Prop :=
  ∃ (occ : Array Bool) (pos : Array Nat), leafOk occ w pos = true ∧
    (∀ p, occAt occ p = true ↔ p ∈ pos.toList) ∧ NoAdj w ∧ NoSameUTurn w

theorem closeLeaf_QL (N : Nat) (hN3 : 3 ≤ N) (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat)
    (hI : TInv s) (hO : OInv occ s) (hlen : s.H + s.T + 1 = N)
    (h : w ∈ (closeLeaf occ s acc).out) : w ∈ acc.out ∨ QL w := by
  unfold closeLeaf at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · rename_i c hfind
    have hcmem := List.mem_of_find?_eq_some hfind
    have hc6 : c < 6 := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hcmem
      rcases hcmem with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
    have hcm : mv s.hdE c = s.tlE := by
      have := List.find?_some hfind
      simpa using this
    split at h
    · rename_i hok
      simp only [List.mem_cons] at h
      rcases h with h | h
      · subst h
        obtain ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ := hI
        obtain ⟨hsz, hocc, hnd, hbd, hchH, hchT⟩ := hO
        have hlenW : (s.hd.reverse ++ c :: s.td).length = s.H + 1 + s.T := by
          simp only [List.length_append, List.length_reverse, List.length_cons, a3, a4]; omega
        have hlenP : (s.hp.reverse ++ s.tp.dropLast).length = s.H + 1 + s.T := by
          simp only [List.length_append, List.length_reverse, List.length_dropLast, a1, a2]; omega
        have hl : (s.hp.reverse ++ s.tp.dropLast).length = (s.hd.reverse ++ c :: s.td).length := by
          rw [hlenP, hlenW]
        have hP : (s.hp.reverse ++ s.tp.dropLast).Nodup :=
          ((List.Perm.append_right _ (List.reverse_perm _)).nodup_iff).mpr hnd
        have hpos : ∀ x ∈ s.hp.reverse ++ s.tp.dropLast, 4096 ≤ x := by
          intro x hx
          rcases List.mem_append.mp hx with h1 | h1
          · exact (hbd x (List.mem_append.mpr (Or.inl (List.mem_reverse.mp h1)))).1
          · exact (hbd x (List.mem_append.mpr (Or.inr (List.dropLast_subset _ h1)))).1
        have hW6 : ∀ x ∈ s.hd.reverse ++ c :: s.td, x < 6 := by
          intro x hx
          simp only [List.mem_append, List.mem_reverse, List.mem_cons] at hx
          rcases hx with h1 | h1 | h1
          · exact a7 x h1
          · rw [h1]; exact hc6
          · exact a8 x h1
        have hL3 : 3 ≤ (s.hd.reverse ++ c :: s.td).length := by rw [hlenW]; omega
        have hwalk := leaf_walk occ s c ⟨a1, a2, a3, a4, a5, a6, a7, a8, a9⟩ ⟨hsz, hocc, hnd, hbd, hchH, hchT⟩ hcm
        obtain ⟨hna, hnu⟩ := noAdj_noU _ _ hl hP hpos hW6 hL3 hwalk
        right
        refine ⟨occ, (s.hp.reverse ++ s.tp.dropLast).toArray, hok, ?_, hna, hnu⟩
        intro p
        rw [List.toList_toArray, hocc p]
        have htp' : s.tp = s.tp.dropLast ++ [ORG] := (dropLast_snoc_ORG s.tp a6).symm
        have hORGhp : ORG ∈ s.hp := List.mem_of_getLast? a5
        simp only [List.mem_append, List.mem_reverse]
        constructor
        · rintro (h1 | h1)
          · exact Or.inl h1
          · rw [htp'] at h1
            rcases List.mem_append.mp h1 with h2 | h2
            · exact Or.inr h2
            · rw [List.mem_singleton] at h2
              rw [h2]; exact Or.inl hORGhp
        · rintro (h1 | h1)
          · exact Or.inl h1
          · exact Or.inr (List.dropLast_subset _ h1)
      · exact Or.inl h
    · exact Or.inl h

theorem stepOpt_OInv (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s s' : St) (d : Nat)
    (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (h : stepOpt cfg side fuel occ s d = some s') :
    OInv (occ.set! (if side == 0 then s'.hdE else s'.tlE) true) s' := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    rw [if_pos hsd]
    exact headStep_OInv hI hO h
  · rw [if_neg hsd] at h
    rw [if_neg hsd]
    exact tailStep_OInv hI hO hd6 h

theorem stepOpt_len (cfg : Cfg) (side fuel : Nat) (occ : Array Bool) (s s' : St) (d : Nat)
    (h : stepOpt cfg side fuel occ s d = some s') : s'.H + s'.T = s.H + s.T + 1 := by
  unfold stepOpt at h
  by_cases hsd : side == 0
  · rw [if_pos hsd] at h
    obtain ⟨_, hH, hT, _⟩ := headStep_spec h
    omega
  · rw [if_neg hsd] at h
    obtain ⟨_, hH, hT, _⟩ := tailStep_spec h
    omega

/-- the statement of `dfs` at fuel f, for states of length N - f -/
def PQ (cfg : Cfg) (N f : Nat) : Prop :=
  ∀ (occ : Array Bool) (s : St) (acc : Acc) (w : List Nat), TInv s → OInv occ s → s.H + s.T + f = N →
    w ∈ (L42.dfs cfg f occ s acc).2.out → w ∈ acc.out ∨ QL w

theorem childRes_QL (cfg : Cfg) (f N : Nat) (ihP : PQ cfg N f) (occ1 : Array Bool) (s' : St) (acc : Acc)
    (w : List Nat) (hI : TInv s') (hO : OInv occ1 s') (hlen : s'.H + s'.T + f = N)
    (h : w ∈ (TreeL42.childRes cfg f occ1 s' acc).2.out) : w ∈ acc.out ∨ QL w := by
  unfold TreeL42.childRes at h
  unfold PQ at ihP
  split at h
  · dsimp only at h
    split at h
    · exact Or.inl h
    · rcases ihP occ1 s' _ w hI hO hlen h with h' | h'
      · exact Or.inl h'
      · exact Or.inr h'
  · rcases ihP occ1 s' acc w hI hO hlen h with h' | h'
    · exact Or.inl h'
    · exact Or.inr h'

theorem dfsStep_QL (cfg : Cfg) (side f N : Nat) (s : St) (ihP : PQ cfg N f) (occ : Array Bool) (acc : Acc)
    (d : Nat) (w : List Nat) (hI : TInv s) (hO : OInv occ s) (hd6 : d < 6) (hlen : s.H + s.T + (f + 1) = N)
    (h : w ∈ (TreeL42.dfsStep cfg side f s (occ, acc) d).2.out) : w ∈ acc.out ∨ QL w := by
  unfold TreeL42.dfsStep at h
  dsimp only at h
  split at h
  · exact Or.inl h
  · next s' hs =>
    have hI' := TreeL42.stepOpt_TInv hI hd6 hs
    have hO' := stepOpt_OInv cfg side f occ s s' d hI hO hd6 hs
    have hlen' : s'.H + s'.T + f = N := by have := stepOpt_len cfg side f occ s s' d hs; omega
    split at h
    · exact Or.inl h
    · exact childRes_QL cfg f N ihP _ s' { acc with nodes := acc.nodes + 1 } w hI' hO' hlen' h

theorem PQ_all (cfg : Cfg) (N : Nat) (hN3 : 3 ≤ N) : ∀ f, PQ cfg N f := by
  intro f
  unfold PQ
  induction f with
  | zero =>
    intro occ s acc w _ _ _ h
    rw [L42.dfs] at h
    exact Or.inl h
  | succ f ih =>
    intro occ s acc w hI hO hlen h
    rw [TreeL42.dfs_succ] at h
    split at h
    · rename_i hf0
      have hlen1 : s.H + s.T + 1 = N := by
        have : f = 0 := by simpa using hf0
        subst this; simpa using hlen
      exact closeLeaf_QL N hN3 occ s acc w hI hO hlen1 h
    · dsimp only at h
      split at h
      · exact Or.inl h
      · rw [TreeL42.mem_fold cfg _ f s (TreeL42.dfs_out_append cfg f) (TreeL42.dfs_occ cfg f)] at h
        rcases h with h | ⟨d, hd, hw⟩
        · exact Or.inl h
        · have hd6 : d < 6 := by
            simp only [List.mem_cons, List.not_mem_nil, or_false] at hd
            rcases hd with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
          rcases dfsStep_QL cfg _ f N s ih _ emptyAcc d w hI hO hd6 hlen hw with h' | h'
          · simp [TreeL42.emptyAcc_out] at h'
          · exact Or.inr h'

end U2rsLeaf
