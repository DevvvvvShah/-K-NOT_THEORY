import U2rs.Proofs.WalkDfs.Sound

/-! # The walk search does not cut a given walk, and does not record its first letter as dead

`w3_dfsc_root_gap`: if the relaxed system has a walk from the root that never comes back to the start cell, then
`w3_dfsc` at the root does not answer `0`, and when it answers `1` the bit of the walk's first letter is not set in
`w_dead1`. `WalkDfs.w3_dfsc_root_not_zero` gave the first half only; `gw_finish` also stores `w_dead1`. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkFinish
open U2rs.WalkDfs

/-- the walk `L` does not use the start cell, and it enters a neighbour of the start by the letter from the start only
in its first state `Y1` (true for a self-avoiding walk) -/
def Sep (env : DfsEnv) (Y1 : DfsState) (L : List DfsState) : Prop :=
  ∀ Z ∈ L, Z.q ≠ env.hd ∧ (Z ≠ Y1 → ∀ k < 6, Z.l1 = k → (Z.q : Int) ≠ (env.hd : Int) + stepDelta k)

/-- no root state other than `Y1` itself dominates a state of the walk -/
theorem sep_no_hit (env : DfsEnv) (P0 Y1 : DfsState) (L B : List DfsState) (hP0 : P0.q = env.hd)
    (hY1 : ChildOf env P0 Y1) (hsep : Sep env Y1 L)
    (hB : ∀ A ∈ B, A = P0 ∨ (ChildOf env P0 A ∧ A.l1 ≠ Y1.l1)) :
    ¬ WalkAbs.Hit (dfsSys env) B L := by
  rintro ⟨Z, hz, A, hA, hdom⟩
  have hd : dfsDom A Z := hdom
  obtain ⟨hq, -, hl1, -⟩ := hd
  obtain ⟨h1, h2⟩ := hsep Z hz
  rcases hB A hA with rfl | ⟨hC, hne⟩
  · exact h1 (by rw [← hq, hP0])
  · by_cases hZ : Z = Y1
    · exact hne (by rw [hl1, hZ])
    · exact h2 hZ A.l1 hC.1 hl1.symm (by rw [← hq, hC.2.1, hP0])

theorem uadd_val {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have H := UScalar.add_equiv x y; rw [h] at H; exact H.2.1

/-- `1 << j` for a letter `j` -/
theorem shl_letter (x : Std.I32) (j : Nat) (hj : j < 6) (hx : x.val = (j : Int)) {y : Std.U32}
    (h : (1#u32 <<< x : Result Std.U32) = ok y) : ∀ k, y.bv.getLsbD k = decide (k = j) := by
  have hy : y.bv = BitVec.twoPow 32 j := by
    rcases (show j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl
    · have e : x = 0#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
    · have e : x = 1#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
    · have e : x = 2#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
    · have e : x = 3#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
    · have e : x = 4#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
    · have e : x = 5#i32 := IScalar.eq_of_val_eq hx
      subst e; replace h : ok _ = ok y := h; rw [← Aeneas.Std.Result.ok_injective h]; decide
  intro k
  rw [hy, BitVec.getLsbD_twoPow]
  by_cases hk : k = j
  · subst hk; simp; omega
  · have : ¬ j = k := fun e => hk e.symm
    simp [hk, this]

/-- the loop that collects the letters of the root children sets the bit of each of them -/
theorem loop1_bit (kd : Array Std.I32 6#usize) (c : Std.Usize) (k : Nat) (hk : k < 6)
    (hkd : ∃ j < c.val, (kd.val[j]!).val = (k : Int)) {live : Std.U32}
    (h : u2rs.gw3.Search.w3_dfsc_loop1 kd c 0#u32 0#usize = ok live) : live.bv.getLsbD k = true := by
  obtain ⟨j0, hj0, hk0⟩ := hkd
  unfold u2rs.gw3.Search.w3_dfsc_loop1 at h
  refine loop_ok_inv _
    (fun p => p.2.val ≤ c.val ∧ (j0 < p.2.val → p.1.bv.getLsbD k = true))
    (fun r => r.bv.getLsbD k = true) ?_ (0#u32, 0#usize) live ⟨by simp, by simp⟩ h
  rintro ⟨lv, i⟩ cf ⟨hic, hinv⟩ hbody
  dsimp only at hbody hic hinv
  unfold u2rs.gw3.Search.w3_dfsc_loop1.body at hbody
  by_cases hlt : i < c
  · simp only [hlt, ite_true] at hbody
    have hlt' : i.val < c.val := by scalar_tac
    obtain ⟨i1, hi1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    simp only [lift, bind_ok] at hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have hi3v : i3.val = i.val + 1 := by
      rw [uadd_val hi3]; rfl
    show i3.val ≤ c.val ∧ (j0 < i3.val → (lv ||| i2).bv.getLsbD k = true)
    refine ⟨by omega, fun hj => ?_⟩
    rw [UScalar.bv_or, BitVec.getLsbD_or, Bool.or_eq_true]
    by_cases hji : j0 < i.val
    · exact Or.inl (hinv hji)
    · have hje : j0 = i.val := by omega
      right
      have hi1v : i1 = kd.val[j0]! := by
        have hlen : i.val < kd.val.length := by
          by_contra hc
          have hn : kd.val[i.val]? = none := List.getElem?_eq_none (by omega)
          simp only [Array.index_usize, Array.getElem?_Usize_eq, hn] at hi1
          exact absurd hi1 (by simp)
        have hs := ok_of_spec (Aeneas.Std.Array.index_usize_spec kd i (by simpa using hlen)) hi1
        rw [hs, hje, getElem!_pos kd.val i.val hlen]
      have hi1k : i1.val = (k : Int) := by rw [hi1v]; exact hk0
      rw [shl_letter i1 k hk hi1k hi2 k]; simp
  · simp only [hlt, ite_false] at hbody
    have := Aeneas.Std.Result.ok_injective hbody
    subst this
    have : ¬ i.val < c.val := by scalar_tac
    exact hinv (by omega)

/-- the root children from `i` on: a walk through the child `Y1` is found or an earlier child stops the loop; the bit
of `Y1`'s letter stays clear in `w_dead1` -/
theorem root_children_gap (env : DfsEnv) (hCle : CleSpec) (P0 Y1 : DfsState) (L : List DfsState)
    (nb : Array Std.I32 6#usize) (nm : Array Std.U32 6#usize) (kd : Array Std.I32 6#usize)
    (na : Array Std.U32 6#usize) (c : Std.Usize) (l1 : Std.I32)
    (hc6 : c.val ≤ 6) (hl1 : l1.val = (env.l1_root : Int))
    (hP0 : P0.q = env.hd) (hP0l : P0.l1 = env.l1_root)
    (hY1 : ChildOf env P0 Y1) (hwalk : WalkAbs.Walk (dfsSys env) (Y1 :: L)) (hsep : Sep env Y1 (Y1 :: L))
    (hslots : ∀ j < c.val,
      let Y := slotState nb nm kd na env.l1_root j
      (ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧ ChildOf env P0 Y) ∧
      (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
      (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) :
    ∀ (n : Nat) (s : Srch) (i : Std.Usize), c.val - i.val = n → i.val ≤ c.val →
      (childrenFrom nb nm kd na env.l1_root c.val i.val).Nodup →
      EnvMatch env s → MemoInv env (childrenFrom nb nm kd na env.l1_root c.val i.val ++ [P0]) s →
      Y1 ∈ childrenFrom nb nm kd na env.l1_root c.val i.val →
      s.gw.w_dead1.bv.getLsbD Y1.l1 = false →
      ∀ r s', u2rs.gw3.Search.w3_root_children s nb nm kd na c i l1 = ok (r, s') →
        DfsFrame s s' ∧ r ≠ 0#i32 ∧ s'.gw.w_dead1.bv.getLsbD Y1.l1 = false := by
  intro n
  induction n with
  | zero =>
    intro s i hn hic _ hE hM hmem
    rw [childrenFrom_nil (by omega)] at hmem
    exact absurd hmem (by simp)
  | succ n ih =>
    intro s i hn hic hnodup hE hM hmem hbit r s' hok
    have hilt : i.val < c.val := by omega
    have hge : ¬ i >= c := by intro h; have : c.val ≤ i.val := by scalar_tac
                              omega
    rw [u2rs.gw3.Search.w3_root_children] at hok
    simp only [hge, ite_false] at hok
    obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
    obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
    obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
    obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
    have hidx : ∀ {α} [Inhabited α] (a : Array α 6#usize) (x : α), Array.index_usize a i = ok x → x = a.val[i.val]! := by
      intro α _ a x h
      have hlen : i.val < a.val.length := by simp; omega
      have hs := ok_of_spec (Aeneas.Std.Array.index_usize_spec a i (by simpa using hlen)) h
      rw [hs, getElem!_pos a.val i.val hlen]
    have e1 := hidx nb i1 hi1
    have e2 := hidx nm i2 hi2
    have e3 := hidx kd i3 hi3
    have e4 := hidx na i4 hi4
    set A := slotState nb nm kd na env.l1_root i.val with hA
    obtain ⟨⟨hAv, hAd, hAl2, hAc⟩, hAq, hAm, hAl1, hAa⟩ := hslots i.val hilt
    rw [childrenFrom_cons hilt] at hM hmem hnodup
    rw [List.cons_append] at hM
    obtain ⟨hF1, hD1, hDfsc0⟩ := (w3_dfsc_sound env hCle).1 s i1 i2 1#usize i3 l1 i4 v s1 hdfsc A
      (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1) ++ [P0])
      hE hAv hM (by rw [e1]; exact hAq) (by rw [e2]; exact hAm) (by rw [hAd]; rfl)
      (by rw [e3]; exact hAl1) (by rw [hl1, hAl2]) (by rw [e4]; exact hAa)
    have hD : s1.gw.w_dead1 = s.gw.w_dead1 := hD1 (by simp)
    change (if (v != 0#i32) = true then _ else _) = _ at hok
    by_cases hnz : v != 0#i32
    · simp only [hnz, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨hF1, bne_iff_ne.mp hnz, by rw [hD]; exact hbit⟩
    · simp only [hnz, ite_false] at hok
      have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
      obtain ⟨hM1, hAhit⟩ := hDfsc0 hv0
      have hne : A ≠ Y1 := by
        intro hAY
        have hhit := hAhit L (by rw [hAY]; exact hwalk)
        refine sep_no_hit env P0 Y1 L _ hP0 hY1 (fun Z hz => hsep Z (List.mem_cons_of_mem _ hz)) ?_ hhit
        intro X hX
        rcases List.mem_append.mp hX with hX | hX
        · right
          obtain ⟨j, hj1, hj2, hXe⟩ := mem_childrenFrom_iff.mp hX
          have hXc : ChildOf env P0 X := by rw [hXe]; exact (hslots j hj2).1.2.2.2
          refine ⟨hXc, fun hl => ?_⟩
          have hXY : X = Y1 := ChildOf.eq hXc hY1 hl
          exact (List.nodup_cons.mp hnodup).1 (by rw [← hA, hAY, ← hXY]; exact hX)
        · left; simpa using hX
      have hAl : A.l1 ≠ Y1.l1 := fun h => hne (ChildOf.eq hAc hY1 h)
      have hmem' : Y1 ∈ childrenFrom nb nm kd na env.l1_root c.val (i.val + 1) := by
        rcases List.mem_cons.mp hmem with h | h
        · exact absurd h.symm hne
        · exact h
      obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
      simp only [lift, bind_ok] at hok
      obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
      have hi7v : i7.val = i.val + 1 := by rw [uadd_val hi7]; rfl
      have h5 := shl_letter i3 A.l1 hAc.1 (by rw [e3]; exact hAl1) hi5
      let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := s1.gw.w_dead1 ||| i5 } }
      have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
      have hbit' : s1'.gw.w_dead1.bv.getLsbD Y1.l1 = false := by
        show (s1.gw.w_dead1 ||| i5).bv.getLsbD Y1.l1 = false
        rw [UScalar.bv_or, BitVec.getLsbD_or, hD, hbit, h5]
        simp [Ne.symm hAl]
      obtain ⟨hF2, hr, hb⟩ := ih s1' i7 (by omega) (by omega)
        (by rw [hi7v]; exact (List.nodup_cons.mp hnodup).2) ((hE.of_frame hF1).of_frame hF1')
        (by rw [hi7v]; exact hM1) (by rw [hi7v]; exact hmem') hbit' r s' hok
      exact ⟨(hF1.trans hF1').trans hF2, hr, hb⟩

/-- **The walk search keeps the walk.** At the root `P0` with a fresh memo epoch: `w3_dfsc` does not answer `0` if
the root closes, or if there is a walk through a child `Y1` that is separated from the start; in the second case the
letter of `Y1` is not recorded as dead, in the first no letter is. -/
theorem w3_dfsc_root_gap (env : DfsEnv) (hCle : CleSpec) (s : Srch) (P0 : DfsState)
    (q l1 l2 : Std.I32) (hE : EnvMatch env s) (hV : ValidNode env P0)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep)
    (hPq : q.val = (P0.q : Int)) (hPm : P0.mask = 0) (hPd : P0.depth = 0)
    (hPl1 : l1.val = (P0.l1 : Int)) (hPl2 : l2.val = (P0.l2 : Int)) (hPa : P0.packA = 0)
    (hP0 : P0.q = env.hd)
    (k : Nat) (hk : k < 6)
    (hwalk : dfsClose env P0 ∨ ∃ Y1 L, dfsStepDir env P0 Y1 k ∧ WalkAbs.Walk (dfsSys env) (Y1 :: L) ∧
      Sep env Y1 (Y1 :: L))
    {r : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w3_dfsc s q 0#u32 0#usize l1 l2 0#u32 = ok (r, s')) :
    DfsFrame s s' ∧ r ≠ 0#i32 ∧ (r = 1#i32 → s'.gw.w_dead1.bv.getLsbD k = false) := by
  have hM0 : MemoInv env [P0] s := MemoInv.of_fresh_epoch env [P0] s hfresh
  have hF := ((w3_dfsc_sound env hCle).1 s q 0#u32 0#usize l1 l2 0#u32 r s' hok P0 []
    hE hV hM0 hPq (by rw [hPm]; rfl) (by rw [hPd]; rfl) hPl1 hPl2 (by rw [hPa]; rfl)).1
  refine ⟨hF, ?_⟩
  rw [u2rs.gw3.Search.w3_dfsc] at hok
  obtain ⟨wst, _, hok⟩ := bind_eq_ok hok
  by_cases hlim : wst > s.c.gwlim
  · simp only [hlim, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  simp only [hlim, ite_false] at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
  by_cases hcins : s.gw.w_cins > i5
  · simp only [hcins, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    exact ⟨by decide, fun h => absurd h (by decide)⟩
  simp only [hcins, ite_false] at hok
  obtain ⟨a1, _, hok⟩ := bind_eq_ok hok
  obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
  have hi6z : i6 = 0#u32 := by
    simp only [ite_true] at hi6
    exact (Aeneas.Std.Result.ok_injective hi6).symm
  obtain ⟨⟨s1, nb1, kd1, nm1, na1, c, found⟩, hloop0, hok⟩ := bind_eq_ok hok
  let s0 : Srch := { s with gw := { s.gw with w_states := wst, wpc := a1, w_dead1 := i6 } }
  have hF0 : DfsFrame s s0 := DfsFrame.other rfl
  have hE0 := hE.of_frame hF0
  have hM00 : MemoInv env (P0 :: []) s0 := hM0
  obtain ⟨⟨hF1, hD1⟩, hc6, hloop_post⟩ := w3_dfsc_loop0_spec env hCle [] s0 P0 q l1 l2 0#u32 0#u32 0#usize
    hE0 hM00 hV hPq (by rw [hPm]; rfl) (by rw [hPd]; rfl) hPl1 hPl2 (by rw [hPa]; rfl) hloop0
  have hD10 : s1.gw.w_dead1 = 0#u32 := hD1.trans hi6z
  cases found with
  | true =>
    simp only [ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    refine ⟨by decide, fun _ => ?_⟩
    rw [hD10]; simp
  | false =>
    simp only [Bool.false_eq_true, ite_false, ite_true] at hok
    obtain ⟨hncl, hMc, ⟨hCv, hcard⟩, hSlots, hSteps⟩ := hloop_post rfl
    rcases hwalk with hclose | ⟨Y1, L, hstep, hwalk, hsep⟩
    · exact absurd hclose hncl
    have hroot : P0.l1 = env.l1_root := hV.hroot_l1 hPd
    have hY1 : ChildOf env P0 Y1 := by
      have h := hstep
      unfold dfsStepDir at h
      obtain ⟨h1, -, -, h4, -, h6, -, -, h9, h10, h11, h12, h13, h14, -⟩ := h
      refine ⟨by rw [h10]; exact h1, by rw [h10, h6]; omega, h9, h11, by rw [h10]; exact h12,
        by rw [h10]; exact h13, by rw [h10]; exact h14⟩
    have hY1k : Y1.l1 = k := hstep.2.2.2.2.2.2.2.2.2.1
    have hmemY : Y1 ∈ childrenFrom nb1 nm1 kd1 na1 P0.l1 c.val 0 := by
      obtain ⟨Z, hz, A, hA, hdom⟩ := hSteps Y1 ⟨k, hstep⟩ L hwalk
      rcases List.mem_append.mp hA with hAC | hAP
      · have hAc := (hCv A hAC).2.2.2
        by_cases hl : A.l1 = Y1.l1
        · rw [← ChildOf.eq hAc hY1 hl]; exact hAC
        · exact absurd ⟨Z, hz, A, List.mem_singleton_self A, hdom⟩
            (sep_no_hit env P0 Y1 (Y1 :: L) [A] hP0 hY1 hsep (fun X hX => by
              rw [List.mem_singleton] at hX; subst hX; exact Or.inr ⟨hAc, hl⟩))
      · exact absurd ⟨Z, hz, A, hAP, hdom⟩
          (sep_no_hit env P0 Y1 (Y1 :: L) [P0] hP0 hY1 hsep (fun X hX => by
            rw [List.mem_singleton] at hX; exact Or.inl hX))
    have hnodup : (childrenFrom nb1 nm1 kd1 na1 P0.l1 c.val 0).Nodup := by
      have hlen : (childrenFrom nb1 nm1 kd1 na1 P0.l1 c.val 0).length = c.val := by
        simp [childrenFrom]
      have h1 := List.card_toFinset (childrenFrom nb1 nm1 kd1 na1 P0.l1 c.val 0)
      rw [hcard] at h1
      have h2 := (List.dedup_sublist (childrenFrom nb1 nm1 kd1 na1 P0.l1 c.val 0)).eq_of_length (by omega)
      rw [← h2]; exact List.nodup_dedup _
    obtain ⟨live, hlive, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    have hlbit : live.bv.getLsbD k = true := by
      refine loop1_bit kd1 c k hk ?_ hlive
      obtain ⟨j, -, hj, hje⟩ := mem_childrenFrom_iff.mp hmemY
      refine ⟨j, hj, ?_⟩
      rw [(hSlots j hj).2.2.1, ← hje, hY1k]
    let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := 63#u32 &&& ~~~ live } }
    have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
    have hbit : s1'.gw.w_dead1.bv.getLsbD Y1.l1 = false := by
      show (63#u32 &&& ~~~ live).bv.getLsbD Y1.l1 = false
      rw [UScalar.bv_and, BitVec.getLsbD_and, UScalar.bv_not, BitVec.getLsbD_not, hY1k, hlbit]
      simp
    rw [hroot] at hmemY hnodup hMc
    have hslots : ∀ j < c.val,
        let Y := slotState nb1 nm1 kd1 na1 env.l1_root j
        (ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧ ChildOf env P0 Y) ∧
        (nb1.val[j]!).val = (Y.q : Int) ∧ (nm1.val[j]!).val = Y.mask ∧
        (kd1.val[j]!).val = (Y.l1 : Int) ∧ (na1.val[j]!).val = Y.packA := by
      intro j hj
      have h1 := hSlots j hj
      rw [hroot] at h1
      have h2 := hCv (slotState nb1 nm1 kd1 na1 P0.l1 j) (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
      rw [hroot] at h2
      exact ⟨⟨h2.1, by rw [h2.2.1, hPd], h2.2.2.1, h2.2.2.2⟩, h1⟩
    obtain ⟨-, hr, hb⟩ := root_children_gap env hCle P0 Y1 L nb1 nm1 kd1 na1 c l1 hc6 (by rw [hPl1, hroot])
      hP0 hroot hY1 hwalk hsep hslots c.val s1' 0#usize (by simp) (by simp) hnodup
      ((hE0.of_frame hF1).of_frame hF1') hMc hmemY hbit r s' hok
    exact ⟨hr, fun _ => by rw [← hY1k]; exact hb⟩

end U2rs.WalkFinish
