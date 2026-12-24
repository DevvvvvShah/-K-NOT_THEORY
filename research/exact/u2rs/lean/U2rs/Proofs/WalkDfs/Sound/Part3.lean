import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap
import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.WalkDfs.Memo
import U2rs.Proofs.WalkDfs.Sound.Part2

/-! Part 3 of 3 of `U2rs.Proofs.WalkDfs.Sound` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkDfs
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ### Three motives and mutual fixpoint induction for `w3_dfsc` -/

def MotiveDfsc (env : DfsEnv)
    (f1 : Srch → Std.I32 → Std.U32 → Std.Usize → Std.I32 → Std.I32 → Std.U32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s q mask d l1 l2 a r s',
    f1 s q mask d l1 l2 a = ok (r, s') →
    ∀ (P : DfsState) (B : List DfsState),
      EnvMatch env s → ValidNode env P → MemoInv env (P :: B) s →
      q.val = (P.q : Int) → mask.val = P.mask → d.val = P.depth →
      l1.val = (P.l1 : Int) → l2.val = (P.l2 : Int) → a.val = P.packA →
      DfsFrame s s' ∧ (d.val ≠ 0 → s'.gw.w_dead1 = s.gw.w_dead1) ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L)

def MotiveRoot (env : DfsEnv)
    (f2 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i l1 r s',
    f2 s nb nm kd na c i l1 = ok (r, s') →
    ∀ (B : List DfsState),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (env.l1_root : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na env.l1_root j
        ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na env.l1_root c.val i.val ++ B) s →
      DfsFrame s s' ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na env.l1_root c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

def MotiveChild (env : DfsEnv)
    (f3 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i d l1 r s',
    f3 s nb nm kd na c i d l1 = ok (r, s') →
    ∀ (B : List DfsState) (l1_par : Nat),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (l1_par : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na l1_par j
        ValidNode env Y ∧ Y.depth = d.val + 1 ∧ Y.l2 = l1_par ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na l1_par c.val i.val ++ B) s →
      DfsFrame s s' ∧ s'.gw.w_dead1 = s.gw.w_dead1 ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na l1_par c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok7 {A1 A2 A3 A4 A5 A6 A7 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 r s, f a1 a2 a3 a4 a5 a6 a7 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 p, f a1 a2 a3 a4 a5 a6 a7 = ok p → Q a1 a2 a3 a4 a5 a6 a7 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveDfsc (env : DfsEnv) : Lean.Order.admissible (MotiveDfsc env) := by
  unfold MotiveDfsc
  exact adm_ok7 _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok8 {A1 A2 A3 A4 A5 A6 A7 A8 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 r s, f a1 a2 a3 a4 a5 a6 a7 a8 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 a8 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 p, f a1 a2 a3 a4 a5 a6 a7 a8 = ok p → Q a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 => Lean.Order.admissible_pi_apply _ fun a8 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 a8 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveRoot (env : DfsEnv) : Lean.Order.admissible (MotiveRoot env) := by
  unfold MotiveRoot
  exact adm_ok8 _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 r s, f a1 a2 a3 a4 a5 a6 a7 a8 a9 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 a8 a9 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 p, f a1 a2 a3 a4 a5 a6 a7 a8 a9 = ok p → Q a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 => Lean.Order.admissible_pi_apply _ fun a8 => Lean.Order.admissible_pi_apply _ fun a9 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 a9 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 a8 a9 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveChild (env : DfsEnv) : Lean.Order.admissible (MotiveChild env) := by
  unfold MotiveChild
  exact adm_ok9 _

/-- Goal 2 (`w3_dfsc_sound`): mutual fixpoint induction proving claim (C) of `SPRINT.md` item 8:
if `w3_dfsc` at `P` (with stack `P :: B`) returns `0`, then every relaxed walk from `P` hits `B`
at a position `≥ 1`, and `MemoInv env B s'` holds on exit. -/
theorem w3_dfsc_sound (env : DfsEnv) (hCle : CleSpec) :
    MotiveDfsc env u2rs.gw3.Search.w3_dfsc ∧
    MotiveRoot env u2rs.gw3.Search.w3_root_children ∧
    MotiveChild env u2rs.gw3.Search.w3_children := by
  suffices h : MotiveDfsc env u2rs.gw3.Search.w3_dfsc ∧
      MotiveChild env u2rs.gw3.Search.w3_children ∧
      MotiveRoot env u2rs.gw3.Search.w3_root_children from ⟨h.1, h.2.2, h.2.1⟩
  refine u2rs.gw3.Search.w3_dfsc.mutual_fixpoint_induct
    (MotiveDfsc env) (MotiveChild env) (MotiveRoot env)
    (admissible_motiveDfsc env) (admissible_motiveChild env) (admissible_motiveRoot env)
    ?_ ?_ ?_
  · -- Step 1: `w3_dfsc`
    intro f_children f_root ihChild ihRoot s q mask d l1 l2 a r s' hok P B hE hV hM hPq hPm hPd hPl1 hPl2 hPa
    obtain ⟨wst, _, hok⟩ := bind_eq_ok hok
    by_cases hlim : wst > s.c.gwlim
    · simp only [hlim, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨DfsFrame.other rfl, fun _ => rfl, fun h => by exfalso; exact absurd h (by decide)⟩
    · simp only [hlim, ite_false] at hok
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
        exact ⟨DfsFrame.other rfl, fun _ => rfl, fun h => by exfalso; exact absurd h (by decide)⟩
      · simp only [hcins, ite_false] at hok
        obtain ⟨a1, _, hok⟩ := bind_eq_ok hok
        obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
        have hi6d : d.val ≠ 0 → i6 = s.gw.w_dead1 := by
          intro h0
          have hd : ¬ d = 0#usize := fun e => h0 (by rw [e]; rfl)
          rw [if_neg hd] at hi6
          exact (Aeneas.Std.Result.ok_injective hi6).symm
        obtain ⟨⟨s1, nb1, kd1, nm1, na1, c, found⟩, hloop0, hok⟩ := bind_eq_ok hok
        let s0 : Srch := { s with gw := { s.gw with w_states := wst, wpc := a1, w_dead1 := i6 } }
        have hF0 : DfsFrame s s0 := DfsFrame.other rfl
        have hE0 := hE.of_frame hF0
        have hM0 : MemoInv env (P :: B) s0 := hM
        obtain ⟨⟨hF1, hD1⟩, hc6, hloop_post⟩ := w3_dfsc_loop0_spec env hCle B s0 P q l1 l2 mask a d
          hE0 hM0 hV hPq hPm hPd hPl1 hPl2 hPa hloop0
        cases found with
        | true =>
          try simp only [ite_true] at hok
          replace hok := Aeneas.Std.Result.ok_injective hok
          rw [Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          exact ⟨hF0.trans hF1, fun h0 => hD1.trans (hi6d h0), fun h => by exfalso; exact absurd h (by decide)⟩
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at hok
          obtain ⟨hncl, hMc, ⟨hCv0, _⟩, hSlots, hSteps⟩ := hloop_post rfl
          have hCv : ∀ Y ∈ childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0,
              ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 :=
            fun Y hY => ⟨(hCv0 Y hY).1, (hCv0 Y hY).2.1, (hCv0 Y hY).2.2.1⟩
          have hE1 := hE0.of_frame hF1
          have hfinish : DfsFrame s1 s' ∧ (d.val ≠ 0 → s'.gw.w_dead1 = s1.gw.w_dead1) ∧
              (r = 0#i32 → MemoInv env (P :: B) s' ∧
                ∀ Y ∈ childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0,
                  ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L)) := by
            by_cases hd0 : d = 0#usize
            · simp only [hd0, ite_true] at hok
              obtain ⟨live, _, hok⟩ := bind_eq_ok hok
              try simp only [lift, bind_ok] at hok
              have hPd0 : P.depth = 0 := by rw [← hPd, hd0]; rfl
              have hl1r : P.l1 = env.l1_root := hV.hroot_l1 hPd0
              let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := 63#u32 &&& ~~~ live } }
              have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
              obtain ⟨hF2, hR0⟩ := ihRoot s1' nb1 nm1 kd1 na1 c 0#usize l1 r s' hok (P :: B)
                (hE1.of_frame hF1') hc6 (by simp) (by rw [hPl1, hl1r])
                (fun j _ hj => by
                  rw [← hl1r]
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                (by rw [← hl1r]; exact hMc)
              refine ⟨hF1'.trans hF2, fun h0 => absurd (by rw [hd0]; rfl) h0, fun hr0 => ?_⟩
              obtain ⟨hM_out, hC_out⟩ := hR0 hr0
              exact ⟨hM_out, by rw [hl1r]; exact hC_out⟩
            · simp only [hd0, ite_false] at hok
              obtain ⟨a, b, c'⟩ := ihChild s1 nb1 nm1 kd1 na1 c 0#usize d l1 r s' hok (P :: B) P.l1
                hE1 hc6 (by simp) hPl1
                (fun j _ hj => by
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                hMc
              exact ⟨a, fun _ => b, c'⟩
          obtain ⟨hF_end, hD_end, h0_end⟩ := hfinish
          refine ⟨(hF0.trans hF1).trans hF_end, fun h0 => (hD_end h0).trans (hD1.trans (hi6d h0)), fun hr0 => ?_⟩
          obtain ⟨hM_PB, hC_PB⟩ := h0_end hr0
          have hY_all : ∀ Y, (dfsSys env).step P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
              WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L) := fun Y hst =>
            pop_list (dfsSys env) (childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0) (P :: B) hC_PB
              (hSteps Y hst)
          have hP_dead := WalkAbs.node_dead (dfsSys env) hncl hY_all
          exact ⟨hM_PB.pop hP_dead, hP_dead⟩
  · -- Step 2: `w3_children`
    intro f_dfsc f_children ihDfsc ihChild s nb nm kd na c i d l1 r s' hok B l1_par hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, rfl, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      have hi5e : i5 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi5, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na l1_par i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      have hi3v : i3.val = d.val + 1 := by
        have hd_le : d.val < 32 := by have := hYi_v.hdepth; have := env.hwr_le; omega
        exact (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : d + 1#usize ⦃ y => y.val = d.val + 1 ⦄) hi3 :)
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, hD1', hDfsc0⟩ := ihDfsc s i1 i2 i3 i4 l1 i5 v s1 hdfsc Yi
        (childrenFrom nb nm kd na l1_par c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by rw [hi3v, hYi_d])
        (by rw [hi4e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi5e]; exact hYi_a)
      have hD1 : s1.gw.w_dead1 = s.gw.w_dead1 := hD1' (by omega)
      change (if (v != 0#i32) = true then _ else _) = _ at hok
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true] at hok
        replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨hF1, hD1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
        have hi6v : i6.val = i.val + 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi6 :)
        obtain ⟨hF2, hD2, hRest0⟩ := ihChild s1 nb nm kd na c i6 d l1 r s' hok B l1_par
          (hE.of_frame hF1) hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi6v]; exact hM1)
        refine ⟨hF1.trans hF2, hD2.trans hD1, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi6v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na l1_par c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest
  · -- Step 3: `w3_root_children`
    intro f_dfsc f_root ihDfsc ihRoot s nb nm kd na c i l1 r s' hok B hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi3e : i3 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi3, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na env.l1_root i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, _, hDfsc0⟩ := ihDfsc s i1 i2 1#usize i3 l1 i4 v s1 hdfsc Yi
        (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by rw [hYi_d]; rfl)
        (by rw [hi3e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi4e]; exact hYi_a)
      change (if (v != 0#i32) = true then _ else _) = _ at hok
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true] at hok
        replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨hF1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
        try simp only [lift, bind_ok] at hok
        obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
        have hi7v : i7.val = i.val + 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi7 :)
        let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := s1.gw.w_dead1 ||| i5 } }
        have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
        obtain ⟨hF2, hRest0⟩ := ihRoot s1' nb nm kd na c i7 l1 r s' hok B
          ((hE.of_frame hF1).of_frame hF1') hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi7v]; exact hM1)
        refine ⟨(hF1.trans hF1').trans hF2, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi7v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest

/-- At the root `P0` with a fresh memo epoch, if any relaxed walk `Walk (dfsSys env) (P0 :: L_gap)`
exists (supplied by the gap walk), then `w3_dfsc` CANNOT return `0` (and preserves `DfsFrame`). -/
theorem w3_dfsc_root_not_zero (env : DfsEnv) (hCle : CleSpec) (s : Srch) (P0 : DfsState)
    (q l1 l2 : Std.I32) (hE : EnvMatch env s) (hV : ValidNode env P0)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep)
    (hPq : q.val = (P0.q : Int)) (hPm : P0.mask = 0) (hPd : P0.depth = 0)
    (hPl1 : l1.val = (P0.l1 : Int)) (hPl2 : l2.val = (P0.l2 : Int)) (hPa : P0.packA = 0)
    (hGap : ∃ L_gap, WalkAbs.Walk (dfsSys env) (P0 :: L_gap))
    {r : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w3_dfsc s q 0#u32 0#usize l1 l2 0#u32 = ok (r, s')) :
    DfsFrame s s' ∧ r ≠ 0#i32 := by
  have hM0 : MemoInv env [P0] s := MemoInv.of_fresh_epoch env [P0] s hfresh
  obtain ⟨hF, _, h0⟩ := (w3_dfsc_sound env hCle).1 s q 0#u32 0#usize l1 l2 0#u32 r s' hok P0 []
    hE hV hM0 hPq (by rw [hPm]; rfl) (by rw [hPd]; rfl) hPl1 hPl2 (by rw [hPa]; rfl)
  refine ⟨hF, fun hr0 => ?_⟩
  obtain ⟨_, hhit⟩ := h0 hr0
  obtain ⟨L_gap, hW⟩ := hGap
  exact WalkAbs.no_walk (dfsSys env) hhit L_gap hW

end WalkDfs
end U2rs
