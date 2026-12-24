import U2rs.Proofs.Pend
import U2rs.Proofs.PSpec
/-! # (c7) `upd_curtain` against L42 `addCurtain`

The curtain obligation of a step pairs the new letter with the nearest earlier letter on the same axis
(the head reads the word backwards, the tail forwards). L42 finds that letter with `firstOnAxis` on the letter
list; Rust reads it from the arrays `la` (last index per axis) and `fa` (first index per axis). This file
first gives the plain list facts (`foa_some`, `foa_none`, `mem_window`), then the head and tail cases of
`upd_curtain`.
-/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

/-- the axis of a letter (0 = x, 1 = y, 2 = z) -/
abbrev ax (d : Nat) : Nat := Lean42.Spec.axis d

/-- `firstOnAxis A L m0` returns position `m0 + p` and letter `L[p]` for the first `p` on axis `A`. -/
theorem foa_some (A : Nat) : ∀ (L : List Nat) (m0 m a : Nat), L42.firstOnAxis A L m0 = some (m, a) →
    ∃ p, m = m0 + p ∧ p < L.length ∧ L[p]! = a ∧ ax a = A ∧ ∀ p' < p, ax L[p']! ≠ A := by
  intro L
  induction L with
  | nil => intro m0 m a h; simp [L42.firstOnAxis] at h
  | cons d ds ih =>
    intro m0 m a h
    unfold L42.firstOnAxis at h
    by_cases hd : (Lean42.Spec.axis d == A) = true
    · rw [if_pos hd] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨h1, h2⟩ := h
      subst h1; subst h2
      refine ⟨0, by omega, by simp, by simp, by simpa using hd, fun p' hp' => by omega⟩
    · rw [if_neg hd] at h
      obtain ⟨p, hp, hpl, hpa, hax, hfirst⟩ := ih (m0 + 1) m a h
      refine ⟨p + 1, by omega, by simp; omega, by simpa using hpa, hax, fun p' hp' => ?_⟩
      rcases p' with _ | p'
      · simpa using hd
      · have := hfirst p' (by omega); simpa using this

/-- `firstOnAxis A L m0 = none`: no letter of `L` is on axis `A`. -/
theorem foa_none (A : Nat) : ∀ (L : List Nat) (m0 : Nat), L42.firstOnAxis A L m0 = none →
    ∀ p < L.length, ax L[p]! ≠ A := by
  intro L
  induction L with
  | nil => intro m0 _ p hp; simp at hp
  | cons d ds ih =>
    intro m0 h p hp
    unfold L42.firstOnAxis at h
    by_cases hd : (Lean42.Spec.axis d == A) = true
    · rw [if_pos hd] at h; simp at h
    · rw [if_neg hd] at h
      rcases p with _ | p
      · simpa using hd
      · have := ih (m0 + 1) h p (by simp at hp; omega); simpa using this

/-- the window of a curtain: element `q` of `(V.drop 1).take (m - 1)` is `V[p]` for some `1 <= p <= m - 1` -/
theorem mem_window (V : List Nat) (m q : Nat) (hm : m ≤ V.length) :
    q ∈ (V.drop 1).take (m - 1) ↔ ∃ p, 1 ≤ p ∧ p ≤ m - 1 ∧ q = V[p]! := by
  rw [List.mem_iff_getElem]
  constructor
  · rintro ⟨i, hi, he⟩
    simp only [List.length_take, List.length_drop] at hi
    refine ⟨i + 1, by omega, by omega, ?_⟩
    rw [← he, gb _ _ (by omega)]
    simp [List.getElem_take, List.getElem_drop, Nat.add_comm]
  · rintro ⟨p, hp1, hp2, he⟩
    refine ⟨p - 1, by simp; omega, ?_⟩
    rw [he, gb _ _ (by omega)]
    simp only [List.getElem_take, List.getElem_drop]
    congr 1; omega

/-- the first letter on axis `A` is at position `p` -/
theorem foa_eq (A : Nat) (L : List Nat) (p : Nat) (hp : p < L.length) (hax : ax L[p]! = A)
    (hfirst : ∀ p' < p, ax L[p']! ≠ A) : L42.firstOnAxis A L 0 = some (p, L[p]!) := by
  rcases h : L42.firstOnAxis A L 0 with _ | ⟨m, a⟩
  · exact absurd hax (foa_none A L 0 h p hp)
  · obtain ⟨p0, hm, hp0, hpa, hax0, hf0⟩ := foa_some A L 0 m a h
    have e : p0 = p := by
      rcases Nat.lt_trichotomy p0 p with c | c | c
      · exact absurd (hpa ▸ hax0) (hfirst p0 c)
      · exact c
      · exact absurd hax (hf0 p c)
    subst e
    simp only [Option.some.injEq, Prod.mk.injEq]
    exact ⟨by omega, hpa.symm⟩

/-- what `upd_curtain` and `upd_psi` do to the state: they may write the obligation `obs[nobs]`; when they add
it, they put `nobs` at entry `nn` of row `t` and raise `nobs` and `nn` by one. The added obligation is
well formed and has the sites of some obligation of the L42 list `P`. Nothing else changes. -/
def AddPost (s s' : Srch) (t nn nn' : Std.Usize) (P : List (List Nat)) : Prop :=
  s' = { s with obs := s'.obs, nobs := s'.nobs, pend := s'.pend } ∧
  s'.obs.val.length = s.obs.val.length ∧
  (∀ o (h1 : o < s'.obs.val.length) (h2 : o < s.obs.val.length), o ≠ s.nobs.val → s'.obs.val[o] = s.obs.val[o]) ∧
  ((nn' = nn ∧ s'.nobs = s.nobs ∧ s'.pend = s.pend) ∨
   (nn'.val = nn.val + 1 ∧ s'.nobs.val = s.nobs.val + 1 ∧ s'.pend.val.length = s.pend.val.length ∧
    (∀ j k, (j ≠ t.val ∨ k ≠ nn.val) → pent s'.pend j k = pent s.pend j k) ∧
    pent s'.pend t.val nn.val = s.nobs.val ∧
    ∃ h : s.nobs.val < s'.obs.val.length, ObWF (s'.obs.val[s.nobs.val]'h) ∧
      ∃ ob ∈ P, ∀ x ∈ ob, siteOf (s'.obs.val[s.nobs.val]'h) x))

/-- `AddPost` when nothing is added and the obligation table changes only at `nobs` -/
theorem AddPost_none (s : Srch) (v : alloc.vec.Vec u2rs.search.Ob) (t nn : Std.Usize) (P : List (List Nat))
    (hl : v.val.length = s.obs.val.length)
    (hfr : ∀ o (h1 : o < v.val.length) (h2 : o < s.obs.val.length), o ≠ s.nobs.val → v.val[o] = s.obs.val[o]) :
    AddPost s { s with obs := v } t nn nn P := by
  exact ⟨rfl, hl, hfr, Or.inl ⟨rfl, rfl, rfl⟩⟩

/-- the window site `k` of a curtain is the L42 site `back q a` of the vertex `q = pb[60 + k]` -/
theorem winSite_back (s : Srch) (back : Std.I32) (k : Int) (an : Nat) (hback : back.val = Geometry.delta (L42.rv an))
    (h0 : 0 ≤ winSite s back k) (hq : 0 ≤ (s.pb.val[(60 + k).toNat]!).val) :
    winSite s back k = (L42.back (s.pb.val[(60 + k).toNat]!).val.toNat an : Int) := by
  unfold L42.back
  unfold winSite at h0 ⊢
  rw [Geometry.mv_int _ _ (by rw [hback] at h0; omega), hback]
  omega

/-- the block of Rust that adds obligation `nobs` to row `t` at entry `nn` (it ends `upd_curtain` and `upd_psi`) -/
theorem add_block_spec (s1 : Srch) (t nn : Std.Usize) (ht : t.val < s1.pend.val.length) (hnn : nn.val < 224)
    (hnobs : s1.nobs.val < 224) :
    (do
      let (a, index_mut_back) ← alloc.vec.Vec.index_mut_usize s1.pend t
      let i5 ← lift (UScalar.hcast .I32 s1.nobs)
      let a1 ← Std.Array.update a nn i5
      let nn1 ← nn + 1#usize
      let i6 ← s1.nobs + 1#usize
      let v := index_mut_back a1
      ok ((true, nn1), { s1 with nobs := i6, pend := v }) : Result ((Bool × Std.Usize) × Srch)) ⦃ p =>
      p.1.1 = true ∧ p.1.2.val = nn.val + 1 ∧ p.2.nobs.val = s1.nobs.val + 1 ∧
      p.2 = { s1 with nobs := p.2.nobs, pend := p.2.pend } ∧ p.2.pend.val.length = s1.pend.val.length ∧
      (∀ j k, (j ≠ t.val ∨ k ≠ nn.val) → pent p.2.pend j k = pent s1.pend j k) ∧
      pent p.2.pend t.val nn.val = s1.nobs.val ⦄ := by
  let* ⟨a, back, ha, hback⟩ ← alloc.vec.Vec.index_mut_usize_spec s1.pend t ht
  let* ⟨i5, hi5⟩ ← UScalar.hcast_inBounds_spec .I32 s1.nobs (by scalar_tac)
  step as ⟨a1, ha1⟩
  step as ⟨nn1, hnn1⟩
  step as ⟨i6, hi6⟩
  have ha' : a = s1.pend.val[t.val]! := by rw [ha, gb _ _ ht]
  have hV : (back a1).val = s1.pend.val.set t.val a1 := by rw [hback, alloc.vec.Vec.set_val_eq]
  refine ⟨by scalar_tac, by scalar_tac, by rw [hV]; simp, fun j k hjk => ?_, ?_⟩
  · unfold pent
    rw [hV]
    by_cases hj : j = t.val
    · subst hj
      have hk : k ≠ nn.val := by omega
      rw [gs_self _ _ _ ht, ha1, Std.Array.set_val_eq, gs_ne _ _ _ _ hk, ha']
    · rw [gs_ne _ _ _ _ hj]
  · unfold pent
    rw [hV, gs_self _ _ _ ht, ha1, Std.Array.set_val_eq, gs_self _ _ _ (by simp; omega)]
    scalar_tac

/-- the block that adds an obligation, without the room hypothesis on the row: a full row fails -/
theorem add_block_p (s1 : Srch) (t nn : Std.Usize) (ht : t.val < s1.pend.val.length)
    (hnobs : s1.nobs.val < 224) :
    PSpec (do
      let (a, index_mut_back) ← alloc.vec.Vec.index_mut_usize s1.pend t
      let i5 ← lift (UScalar.hcast .I32 s1.nobs)
      let a1 ← Std.Array.update a nn i5
      let nn1 ← nn + 1#usize
      let i6 ← s1.nobs + 1#usize
      let v := index_mut_back a1
      ok ((true, nn1), { s1 with nobs := i6, pend := v }) : Result ((Bool × Std.Usize) × Srch)) (fun p =>
      p.1.1 = true ∧ p.1.2.val = nn.val + 1 ∧ p.2.nobs.val = s1.nobs.val + 1 ∧
      p.2 = { s1 with nobs := p.2.nobs, pend := p.2.pend } ∧ p.2.pend.val.length = s1.pend.val.length ∧
      (∀ j k, (j ≠ t.val ∨ k ≠ nn.val) → pent p.2.pend j k = pent s1.pend j k) ∧
      pent p.2.pend t.val nn.val = s1.nobs.val ∧ nn.val < 224) := by
  intro r e
  have hnn : nn.val < 224 := by
    have e' := e
    obtain ⟨x, -, e'⟩ := U2rs.ok_bind_inv e'
    obtain ⟨a, back⟩ := x
    simp only [Std.uncurry_apply_pair] at e'
    obtain ⟨i5, -, e'⟩ := U2rs.ok_bind_inv e'
    obtain ⟨a1, h, -⟩ := U2rs.ok_bind_inv e'
    have := array_update_inv h
    simpa using this
  have h := PSpec.of_spec (add_block_spec s1 t nn ht hnn hnobs) r e
  exact ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2, hnn⟩

/-- a `curtain2` that returns wrote a slot that exists -/
theorem curtain2_lt {s : Srch} {j i back : Std.I32} {oi : Std.Usize} {x : Std.I32 × Srch}
    (h : u2rs.search.Search.curtain2 s j i back oi = ok x) : oi.val < s.obs.val.length := by
  unfold u2rs.search.Search.curtain2 at h
  obtain ⟨y, hy, -⟩ := U2rs.ok_bind_inv h
  exact vec_index_mut_lt hy

/-- `upd_curtain` on the head side (`side = 0`), after the push of letter `d` (index `li = H`) at the new vertex
`nx`. `st` is the L42 state before the step; L42 accepts the step's curtain (`addCurtain ... = some P1`).
Then Rust accepts too, and what it adds is covered by `P1` (`AddPost`).

The hypotheses on `s` say that the Rust arrays show the old word (`hlet`, `hpos`), that `occ` of Rust is the L42
occupancy with `nx` (`hocc`), and that `ola` (the last index on the axis of `d` before the step) is what L42's
`firstOnAxis` finds (`hla`). -/
theorem upd_curtain_head {s : Srch} (hI : Inv s) (st : L42.St) (occ : Array Bool) (nx d : Nat)
    (pend0 P1 : List (List Nat)) (li ofa ola e : Std.I32) (t nn : Std.Usize)
    (hd6 : d < 6) (he : e.val = d) (hli : li.val = st.H)
    (hnh : s.nh.val = st.H + 1) (hnt : s.nt.val = st.T) (hHT : st.H + st.T ≤ maxN% - 1)
    (hbL : st.backL.length = st.H + st.T) (hbV : st.backV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 + (st.H : Int) - 1 - p).toNat]!).val = (st.backL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.backL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 + (st.H : Int) - p).toNat]!).val = (st.backV[p]! : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ola.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.backL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ola.val = (st.H : Int) - 1 - p ∧ ax st.backL[p]! = ax d ∧
        ∀ p' < p, ax st.backL[p']! ≠ ax d))
    (hlen : s.obs.val.length ≤ 224) (ht : t.val < s.pend.val.length)
    (hadd : L42.addCurtain occ nx d false st.backL st.backV pend0 = some P1) :
    PSpec (u2rs.search.Search.upd_curtain s 0#i32 li ofa ola t nn e) (fun p =>
      p.1.1 = true ∧ AddPost s p.2 t nn p.1.2 P1 ∧ p.1.2.val ≤ max nn.val 224) := by
  unfold u2rs.search.Search.upd_curtain
  rw [if_pos rfl]
  refine PSpec.bind_spec NONE_spec ?_
  intro nv hnv
  rcases hla with ⟨hola, hnone⟩ | ⟨p, hp, hola, hax, hfirst⟩
  · -- no earlier letter on the axis: neither side adds a curtain
    have hc : (ola != nv) = false := by
      have : ola = nv := Std.IScalar.eq_of_val_eq (by omega)
      simp [this]
    simp only [hc, Bool.false_eq_true, ite_false]
    have hP : P1 = pend0 := by
      unfold L42.addCurtain at hadd
      have hn : L42.firstOnAxis (Lean42.Spec.axis d) st.backL 0 = none := by
        rcases h : L42.firstOnAxis (Lean42.Spec.axis d) st.backL 0 with _ | ⟨m, a⟩
        · rfl
        · obtain ⟨p0, _, hp0, _, hax0, _⟩ := foa_some _ _ 0 m a h
          rw [← ‹st.backL[p0]! = a›] at hax0
          exact absurd hax0 (hnone p0 (by omega))
      rw [hn] at hadd
      simpa using hadd.symm
    exact PSpec.ok ⟨by simp, AddPost_none s s.obs t nn P1 rfl (fun _ _ _ _ => rfl), le_max_left _ _⟩
  · have hc : (ola != nv) = true := by
      have : ola ≠ nv := fun h => by have := congrArg IScalar.val h; omega
      simpa using this
    simp only [hc, ite_true]
    have hsp := hsm p hp
    refine PSpec.bind_spec (lt_spec s ola ⟨by omega, by omega⟩) ?_
    intro i1 hi1
    have hi1v : i1.val = (st.backL[p]! : Int) := by
      rw [hi1, show (60 + ola.val).toNat = (60 + (st.H : Int) - 1 - p).toNat by omega]
      exact hlet p hp
    refine PSpec.bind_spec (P := fun z : Std.I32 => z = e ^^^ 1#i32) (by simp [lift]) ?_
    intro i2 hi2
    have hi2v : i2.val = (L42.rv d : Int) := by
      rw [hi2, xor1_rv e (by omega) (by omega)]; congr 2; omega
    have hfoa := foa_eq (ax d) st.backL p (by omega) hax hfirst
    unfold L42.addCurtain at hadd
    rw [hfoa] at hadd
    simp only at hadd
    by_cases hcmp : i1 = i2
    · simp only [hcmp, ite_true]
      have ha : st.backL[p]! = L42.rv d := by
        have := congrArg IScalar.val hcmp; omega
      simp only [ha, beq_self_eq_true, ite_true, Bool.false_eq_true, ite_false] at hadd
      refine PSpec.bind_spec (P := fun z : Std.I32 => z = i2 ^^^ 1#i32) (by simp [lift]) ?_
      intro i3 hi3
      have hi3v : i3.val = (d : Int) := by
        rw [hi3, xor1_rv i2 (by omega) (by omega), hi2v]
        simp [rv_rv]
      refine PSpec.bind_spec (hcast_usize i3 (by omega)) ?_
      intro i4 hi4
      refine PSpec.bind_spec (Geometry.delta_spec i4 (by omega)) ?_
      intro back hback
      have hbackd : back.val = Geometry.delta d := by rw [hback]; congr 1; omega
      have hwin : ∀ k : Int, ola.val + 2 ≤ k → k ≤ li.val - 1 → -s.nt.val ≤ k ∧ k ≤ s.nh.val := by
        intro k h1 h2; omega
      refine PSpec.bind (fun x hx => ?_)
      have hnobs : s.nobs.val < s.obs.val.length := curtain2_lt hx
      have hnobs2 : s.nobs.val < 224 := by omega
      have hc2 := curtain2_spec hI ola li back s.nobs hnobs ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (by omega) d hd6 hbackd halw hwin
      rw [hx, WP.spec_ok] at hc2
      obtain ⟨r, s1⟩ := x
      obtain ⟨v', hs1, hl', hfr', hpost⟩ := hc2
      dsimp only at hs1 hpost
      simp only [Std.uncurry_apply_pair, Std.uncurry]
      subst hs1
      -- the window of L42, read on the Rust side
      have hwk : ∀ q, q ∈ (st.backV.drop 1).take (p - 1) → ∃ k : Int, ola.val + 2 ≤ k ∧ k ≤ li.val - 1 ∧
          (s.pb.val[(60 + k).toNat]!).val = (q : Int) := by
        intro q hq
        obtain ⟨p', hp1, hp2, hqe⟩ := (mem_window st.backV p q (by omega)).mp hq
        refine ⟨(st.H : Int) - p', by omega, by omega, ?_⟩
        rw [show (60 + ((st.H : Int) - p')).toNat = (60 + (st.H : Int) - p').toNat by omega, hpos p' (by omega), hqe]
      -- a site of the window is the L42 site `back q a`
      have hsite : ∀ k : Int, ola.val + 2 ≤ k → k ≤ li.val - 1 → 0 ≤ winSite s back k →
          winSite s back k = (L42.back (s.pb.val[(60 + k).toNat]!).val.toNat (L42.rv d) : Int) := by
        intro k h1 h2 h0
        have hq := (hI.pos_ok k (by omega) (by omega)).1
        exact winSite_back s back k _ (by rw [hbackd, rv_rv]) h0 hq
      rcases hco : L42.curtainOb occ nx (L42.rv d) ((st.backV.drop 1).take (p - 1)) with _ | l
      · -- L42: the curtain is already met; then Rust's scan exits early with 1
        rw [hco] at hadd
        have hP : P1 = pend0 := by simpa using hadd.symm
        obtain ⟨q, hqW, hqo⟩ := (curtainOb_none occ nx _ _).mp hco
        obtain ⟨k, hk1, hk2, hkq⟩ := hwk q hqW
        have hr1 : r.val = 1 := by
          rcases hpost with h1 | ⟨hh, hC⟩
          · exact h1
          · exfalso
            obtain ⟨w0, w1, w2, _⟩ := hC.2.2.2.2.2 k hk1 hk2
            have e1 := hsite k hk1 hk2 w0
            rw [hkq] at e1
            have hq0 : (0 : Int) ≤ q := by omega
            rw [show ((q : Int)).toNat = q by omega] at e1
            have hx := (hocc (winSite s back k).toNat (by omega)).mpr
            rw [show (winSite s back k).toNat = L42.back q (L42.rv d) by omega] at hx w2
            exact (hx hqo) w2
        have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
        have hn0 : ¬ r = 0#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
        simp only [hn1, hn0, ite_false]
        exact PSpec.ok ⟨by simp, hP ▸ AddPost_none s v' t nn pend0 hl' hfr', le_max_left _ _⟩
      · rw [hco] at hadd
        rcases l with _ | ⟨x, xs⟩
        · simp at hadd
        · have hP : P1 = (x :: xs) :: pend0 := by simpa using hadd.symm
          obtain ⟨hfree, hmem⟩ := curtainOb_some occ nx _ _ _ hco
          rcases hpost with h1 | ⟨hh, hC⟩
          · -- Rust found the curtain met (it reads more sites); nothing is added
            have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            have hn0 : ¬ r = 0#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            simp only [hn1, hn0, ite_false]
            exact PSpec.ok ⟨by simp, AddPost_none s v' t nn P1 hl' hfr', le_max_left _ _⟩
          · obtain ⟨hr01, hr0c, hcnt, hmk, hsok, hwin2⟩ := hC
            -- each L42 site is a Rust site
            have hsub : ∀ y ∈ x :: xs, ∃ u < (v'.val[s.nobs.val]'hh).cnt.val,
                ((v'.val[s.nobs.val]'hh).site.val[u]!).val = (y : Int) := by
              intro y hy
              obtain ⟨q, hqW, hqy, hal⟩ := (hmem y).mp hy
              obtain ⟨k, hk1, hk2, hkq⟩ := hwk q hqW
              obtain ⟨w0, w1, _, w3⟩ := hwin2 k hk1 hk2
              have e1 := hsite k hk1 hk2 w0
              rw [hkq, show ((q : Int)).toNat = q by omega, hqy] at e1
              have hyN : y < L42.NS := by
                have : (y : Int) < 131072 := by omega
                unfold L42.NS; omega
              have hR : allowedR (winSite s back k).toNat = true := by
                rw [show (winSite s back k).toNat = y by omega]
                exact allowedR_of_B y (by rw [← Geometry.allowed_eq y hyN]; exact hal)
              obtain ⟨u, hu, hue⟩ := w3 hR
              exact ⟨u, hu, by rw [hue, e1]⟩
            obtain ⟨u0, hu0, _⟩ := hsub x (by simp)
            have hr0 : r.val = 0 := hr0c.mpr (by omega)
            have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            have hr0' : r = 0#i32 := Std.IScalar.eq_of_val_eq (by simp; omega)
            simp only [hn1, hr0', ite_false, ite_true]
            rw [if_neg (by decide)]
            have hb := add_block_p { s with obs := v' } t nn ht hnobs2
            simp only at hb
            simp only [alloc.vec.Vec.index_mut_slice_index]
            refine PSpec.mono hb ?_
            intro q hq
            obtain ⟨hb, hnn', hnobs', hs2, hpl, hpo, hpn, hn224⟩ := hq
            have e : q.2.obs = v' := by rw [hs2]
            refine ⟨hb, ⟨?_, ?_, ?_, Or.inr ⟨hnn', hnobs', hpl, hpo, hpn, ?_⟩⟩, le_max_of_le_right (by omega)⟩
            · rw [e]; exact hs2
            · rw [e]; exact hl'
            · intro o h1 h2 hne
              simp only [e] at h1 ⊢
              exact hfr' o h1 h2 hne
            · have hh2 : s.nobs.val < q.2.obs.val.length := by rw [e]; exact hh
              refine ⟨hh2, ?_, ?_⟩
              · simp only [e]
                exact ⟨by omega, hcnt, fun u hu => hsok u hu, hmk (by omega)⟩
              · refine ⟨x :: xs, by rw [hP]; simp, fun y hy => ?_⟩
                simp only [e]
                obtain ⟨u, hu, hue⟩ := hsub y hy
                exact ⟨u, hu, hue⟩
    · -- the earlier letter on the axis is not the inverse letter: no curtain on either side
      simp only [hcmp, ite_false]
      have ha : ¬ st.backL[p]! = L42.rv d := by
        intro h; apply hcmp; apply Std.IScalar.eq_of_val_eq; omega
      have hP : P1 = pend0 := by
        have : (st.backL[p]! == L42.rv d) = false := by simpa using ha
        simp only [this, Bool.false_eq_true, ite_false] at hadd
        simpa using hadd.symm
      exact PSpec.ok ⟨by simp, AddPost_none s s.obs t nn P1 rfl (fun _ _ _ _ => rfl), le_max_left _ _⟩

/-- `upd_curtain` on the tail side (`side = 1`), after the push of the letter `d` (stored at index `li = -(T + 1)`)
at the new vertex `nx`. It mirrors `upd_curtain_head`: the word is read forwards (`fwdL`, `fwdV`), the earlier
letter on the axis is the first one (`ofa`), and the curtain runs along the new letter. `st` is the L42 state before the step; L42 accepts the step's curtain (`addCurtain ... = some P1`).
Then Rust accepts too, and what it adds is covered by `P1` (`AddPost`).

The hypotheses on `s` say that the Rust arrays show the old word (`hlet`, `hpos`), that `occ` of Rust is the L42
occupancy with `nx` (`hocc`), and that `ola` (the last index on the axis of `d` before the step) is what L42's
`firstOnAxis` finds (`hla`). -/
theorem upd_curtain_tail {s : Srch} (hI : Inv s) (st : L42.St) (occ : Array Bool) (nx d : Nat)
    (pend0 P1 : List (List Nat)) (li ofa ola e : Std.I32) (t nn : Std.Usize)
    (hd6 : d < 6) (he : e.val = d) (hli : li.val = -((st.T : Int) + 1))
    (hnh : s.nh.val = st.H) (hnt : s.nt.val = st.T + 1) (hHT : st.H + st.T ≤ maxN% - 1)
    (hbL : st.fwdL.length = st.H + st.T) (hbV : st.fwdV.length = st.H + st.T + 1)
    (hlet : ∀ p < st.H + st.T, (s.lb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdL[p]! : Int))
    (hsm : ∀ p < st.H + st.T, st.fwdL[p]! < 6)
    (hpos : ∀ p ≤ st.H + st.T, (s.pb.val[(60 - (st.T : Int) + p).toNat]!).val = (st.fwdV[p]! : Int))
    (hocc : ∀ p < 131072, ((s.occ.val[p]!).val ≠ 0 ↔ L42.occ' occ nx p = true))
    (halw : ∀ p, p < 131072 → ((s.allowed.val[p]!).val ≠ 0 ↔ allowedR p = true))
    (hla : (ofa.val = 1048576 ∧ ∀ p < st.H + st.T, ax st.fwdL[p]! ≠ ax d) ∨
      (∃ p < st.H + st.T, ofa.val = -(st.T : Int) + p ∧ ax st.fwdL[p]! = ax d ∧
        ∀ p' < p, ax st.fwdL[p']! ≠ ax d))
    (hlen : s.obs.val.length ≤ 224) (ht : t.val < s.pend.val.length)
    (hadd : L42.addCurtain occ nx d true st.fwdL st.fwdV pend0 = some P1) :
    PSpec (u2rs.search.Search.upd_curtain s 1#i32 li ofa ola t nn e) (fun p =>
      p.1.1 = true ∧ AddPost s p.2 t nn p.1.2 P1 ∧ p.1.2.val ≤ max nn.val 224) := by
  unfold u2rs.search.Search.upd_curtain
  rw [if_neg (by decide)]
  refine PSpec.bind_spec NONE_spec ?_
  intro nv hnv
  rcases hla with ⟨hola, hnone⟩ | ⟨p, hp, hola, hax, hfirst⟩
  · -- no earlier letter on the axis: neither side adds a curtain
    have hc : (ofa != nv) = false := by
      have : ofa = nv := Std.IScalar.eq_of_val_eq (by omega)
      simp [this]
    simp only [hc, Bool.false_eq_true, ite_false]
    have hP : P1 = pend0 := by
      unfold L42.addCurtain at hadd
      have hn : L42.firstOnAxis (Lean42.Spec.axis d) st.fwdL 0 = none := by
        rcases h : L42.firstOnAxis (Lean42.Spec.axis d) st.fwdL 0 with _ | ⟨m, a⟩
        · rfl
        · obtain ⟨p0, _, hp0, _, hax0, _⟩ := foa_some _ _ 0 m a h
          rw [← ‹st.fwdL[p0]! = a›] at hax0
          exact absurd hax0 (hnone p0 (by omega))
      rw [hn] at hadd
      simpa using hadd.symm
    exact PSpec.ok ⟨by simp, AddPost_none s s.obs t nn P1 rfl (fun _ _ _ _ => rfl), le_max_left _ _⟩
  · have hc : (ofa != nv) = true := by
      have : ofa ≠ nv := fun h => by have := congrArg IScalar.val h; omega
      simpa using this
    simp only [hc, ite_true]
    have hsp := hsm p hp
    refine PSpec.bind_spec (lt_spec s ofa ⟨by omega, by omega⟩) ?_
    intro i1 hi1
    have hi1v : i1.val = (st.fwdL[p]! : Int) := by
      rw [hi1, show (60 + ofa.val).toNat = (60 - (st.T : Int) + p).toNat by omega]
      exact hlet p hp
    refine PSpec.bind_spec (P := fun z : Std.I32 => z = e ^^^ 1#i32) (by simp [lift]) ?_
    intro i2 hi2
    have hi2v : i2.val = (L42.rv d : Int) := by
      rw [hi2, xor1_rv e (by omega) (by omega)]; congr 2; omega
    have hfoa := foa_eq (ax d) st.fwdL p (by omega) hax hfirst
    unfold L42.addCurtain at hadd
    rw [hfoa] at hadd
    simp only at hadd
    by_cases hcmp : i1 = i2
    · simp only [hcmp, ite_true]
      have ha : st.fwdL[p]! = L42.rv d := by
        have := congrArg IScalar.val hcmp; omega
      simp only [ha, beq_self_eq_true, ite_true] at hadd
      refine PSpec.bind_spec (P := fun z : Std.I32 => z = e ^^^ 1#i32) (by simp [lift]) ?_
      intro i3 hi3
      have hrv6 : L42.rv d < 6 := by unfold L42.rv; split <;> omega
      have hi3v : i3.val = (L42.rv d : Int) := by
        rw [hi3, xor1_rv e (by omega) (by omega)]; congr 2; omega
      refine PSpec.bind_spec (hcast_usize i3 (by omega)) ?_
      intro i4 hi4
      refine PSpec.bind_spec (Geometry.delta_spec i4 (by omega)) ?_
      intro back hback
      have hbackd : back.val = Geometry.delta (L42.rv d) := by rw [hback]; congr 1; omega
      have hwin : ∀ k : Int, li.val + 2 ≤ k → k ≤ ofa.val - 1 → -s.nt.val ≤ k ∧ k ≤ s.nh.val := by
        intro k h1 h2; omega
      refine PSpec.bind (fun x hx => ?_)
      have hnobs : s.nobs.val < s.obs.val.length := curtain2_lt hx
      have hnobs2 : s.nobs.val < 224 := by omega
      have hc2 := curtain2_spec hI li ofa back s.nobs hnobs ⟨by omega, by omega⟩
        ⟨by omega, by omega⟩ (by omega) (L42.rv d) hrv6 hbackd halw hwin
      rw [hx, WP.spec_ok] at hc2
      obtain ⟨r, s1⟩ := x
      obtain ⟨v', hs1, hl', hfr', hpost⟩ := hc2
      dsimp only at hs1 hpost
      simp only [Std.uncurry_apply_pair, Std.uncurry]
      subst hs1
      -- the window of L42, read on the Rust side
      have hwk : ∀ q, q ∈ (st.fwdV.drop 1).take (p - 1) → ∃ k : Int, li.val + 2 ≤ k ∧ k ≤ ofa.val - 1 ∧
          (s.pb.val[(60 + k).toNat]!).val = (q : Int) := by
        intro q hq
        obtain ⟨p', hp1, hp2, hqe⟩ := (mem_window st.fwdV p q (by omega)).mp hq
        refine ⟨-(st.T : Int) + p', by omega, by omega, ?_⟩
        rw [show (60 + (-(st.T : Int) + p')).toNat = (60 - (st.T : Int) + p').toNat by omega, hpos p' (by omega), hqe]
      -- a site of the window is the L42 site `back q a`
      have hsite : ∀ k : Int, li.val + 2 ≤ k → k ≤ ofa.val - 1 → 0 ≤ winSite s back k →
          winSite s back k = (L42.back (s.pb.val[(60 + k).toNat]!).val.toNat d : Int) := by
        intro k h1 h2 h0
        have hq := (hI.pos_ok k (by omega) (by omega)).1
        exact winSite_back s back k _ hbackd h0 hq
      rcases hco : L42.curtainOb occ nx d ((st.fwdV.drop 1).take (p - 1)) with _ | l
      · -- L42: the curtain is already met; then Rust's scan exits early with 1
        rw [hco] at hadd
        have hP : P1 = pend0 := by simpa using hadd.symm
        obtain ⟨q, hqW, hqo⟩ := (curtainOb_none occ nx _ _).mp hco
        obtain ⟨k, hk1, hk2, hkq⟩ := hwk q hqW
        have hr1 : r.val = 1 := by
          rcases hpost with h1 | ⟨hh, hC⟩
          · exact h1
          · exfalso
            obtain ⟨w0, w1, w2, _⟩ := hC.2.2.2.2.2 k hk1 hk2
            have e1 := hsite k hk1 hk2 w0
            rw [hkq] at e1
            have hq0 : (0 : Int) ≤ q := by omega
            rw [show ((q : Int)).toNat = q by omega] at e1
            have hx := (hocc (winSite s back k).toNat (by omega)).mpr
            rw [show (winSite s back k).toNat = L42.back q d by omega] at hx w2
            exact (hx hqo) w2
        have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
        have hn0 : ¬ r = 0#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
        simp only [hn1, hn0, ite_false]
        exact PSpec.ok ⟨by simp, hP ▸ AddPost_none s v' t nn pend0 hl' hfr', le_max_left _ _⟩
      · rw [hco] at hadd
        rcases l with _ | ⟨x, xs⟩
        · simp at hadd
        · have hP : P1 = (x :: xs) :: pend0 := by simpa using hadd.symm
          obtain ⟨hfree, hmem⟩ := curtainOb_some occ nx _ _ _ hco
          rcases hpost with h1 | ⟨hh, hC⟩
          · -- Rust found the curtain met (it reads more sites); nothing is added
            have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            have hn0 : ¬ r = 0#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            simp only [hn1, hn0, ite_false]
            exact PSpec.ok ⟨by simp, AddPost_none s v' t nn P1 hl' hfr', le_max_left _ _⟩
          · obtain ⟨hr01, hr0c, hcnt, hmk, hsok, hwin2⟩ := hC
            -- each L42 site is a Rust site
            have hsub : ∀ y ∈ x :: xs, ∃ u < (v'.val[s.nobs.val]'hh).cnt.val,
                ((v'.val[s.nobs.val]'hh).site.val[u]!).val = (y : Int) := by
              intro y hy
              obtain ⟨q, hqW, hqy, hal⟩ := (hmem y).mp hy
              obtain ⟨k, hk1, hk2, hkq⟩ := hwk q hqW
              obtain ⟨w0, w1, _, w3⟩ := hwin2 k hk1 hk2
              have e1 := hsite k hk1 hk2 w0
              rw [hkq, show ((q : Int)).toNat = q by omega, hqy] at e1
              have hyN : y < L42.NS := by
                have : (y : Int) < 131072 := by omega
                unfold L42.NS; omega
              have hR : allowedR (winSite s back k).toNat = true := by
                rw [show (winSite s back k).toNat = y by omega]
                exact allowedR_of_B y (by rw [← Geometry.allowed_eq y hyN]; exact hal)
              obtain ⟨u, hu, hue⟩ := w3 hR
              exact ⟨u, hu, by rw [hue, e1]⟩
            obtain ⟨u0, hu0, _⟩ := hsub x (by simp)
            have hr0 : r.val = 0 := hr0c.mpr (by omega)
            have hn1 : ¬ r = (-1)#i32 := fun h => by have := congrArg IScalar.val h; simp at this; omega
            have hr0' : r = 0#i32 := Std.IScalar.eq_of_val_eq (by simp; omega)
            simp only [hn1, hr0', ite_false, ite_true]
            rw [if_neg (by decide)]
            have hb := add_block_p { s with obs := v' } t nn ht hnobs2
            simp only at hb
            simp only [alloc.vec.Vec.index_mut_slice_index]
            refine PSpec.mono hb ?_
            intro q hq
            obtain ⟨hb, hnn', hnobs', hs2, hpl, hpo, hpn, hn224⟩ := hq
            have e : q.2.obs = v' := by rw [hs2]
            refine ⟨hb, ⟨?_, ?_, ?_, Or.inr ⟨hnn', hnobs', hpl, hpo, hpn, ?_⟩⟩, le_max_of_le_right (by omega)⟩
            · rw [e]; exact hs2
            · rw [e]; exact hl'
            · intro o h1 h2 hne
              simp only [e] at h1 ⊢
              exact hfr' o h1 h2 hne
            · have hh2 : s.nobs.val < q.2.obs.val.length := by rw [e]; exact hh
              refine ⟨hh2, ?_, ?_⟩
              · simp only [e]
                exact ⟨by omega, hcnt, fun u hu => hsok u hu, hmk (by omega)⟩
              · refine ⟨x :: xs, by rw [hP]; simp, fun y hy => ?_⟩
                simp only [e]
                obtain ⟨u, hu, hue⟩ := hsub y hy
                exact ⟨u, hu, hue⟩
    · -- the earlier letter on the axis is not the inverse letter: no curtain on either side
      simp only [hcmp, ite_false]
      have ha : ¬ st.fwdL[p]! = L42.rv d := by
        intro h; apply hcmp; apply Std.IScalar.eq_of_val_eq; omega
      have hP : P1 = pend0 := by
        have : (st.fwdL[p]! == L42.rv d) = false := by simpa using ha
        simp only [this, Bool.false_eq_true, ite_false] at hadd
        simpa using hadd.symm
      exact PSpec.ok ⟨by simp, AddPost_none s s.obs t nn P1 rfl (fun _ _ _ _ => rfl), le_max_left _ _⟩

end U2rs
