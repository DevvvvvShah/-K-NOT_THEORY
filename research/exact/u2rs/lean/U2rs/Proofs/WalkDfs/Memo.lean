import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap
import U2rs.Proofs.WalkDfs.Common

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

set_option maxRecDepth 20000

scoped instance : Inhabited u2rs.search.XE := ⟨⟨0#u32, 0#u64, 0#u32⟩⟩

/-! ## 3. Goal 1: `w3c_memo_spec` and pre-order memo invariant `MemoInv` -/

/-- Specification interface for `gw3.cle` (componentwise `≤` on three packed 5-bit axis counts). -/
def CleSpec : Prop :=
  ∀ a b : Std.U32, ∀ r : Bool, u2rs.gw3.cle a b = ok r →
    (r = true ↔
      a.val % 32 ≤ b.val % 32 ∧
      (a.val / 32) % 32 ≤ (b.val / 32) % 32 ∧
      (a.val / 1024) % 32 ≤ (b.val / 1024) % 32)

private theorem u32_and_31_val (x : Std.U32) : (x &&& 31#u32).val = x.val % 32 := by
  have h : (x &&& 31#u32).val = x.val &&& 31 := rfl
  rw [h]; exact Nat.and_two_pow_sub_one_eq_mod (n := 5) x.val

private theorem u32_shr_eq_ok (x : Std.U32) (k : Std.I32) (hk0 : 0 ≤ k.val) (hk32 : k.val < 32)
    {r : Std.U32} (h : x >>> k = ok r) : r.val = x.val / 2 ^ k.val.toNat := by
  have hs : x >>> k ⦃ y => y.val = x.val / 2 ^ k.val.toNat ⦄ := by
    step as ⟨y, hy⟩
    rw [hy, Nat.shiftRight_eq_div_pow]
  rw [h] at hs
  exact (WP.spec_ok r).mp hs

/-- `cle_spec`: `u2rs.gw3.cle` implements componentwise `≤` on the three 5-bit fields. -/
theorem cle_spec : CleSpec := by
  intro a b r h
  unfold u2rs.gw3.cle at h
  simp only [lift, bind_ok] at h
  have h0a := u32_and_31_val a
  have h0b := u32_and_31_val b
  by_cases c0 : (a &&& 31#u32) <= (b &&& 31#u32)
  · simp only [c0, ite_true] at h
    have hc0 : a.val % 32 ≤ b.val % 32 := by
      have : (a &&& 31#u32).val ≤ (b &&& 31#u32).val := c0; omega
    obtain ⟨i2, hi2, h⟩ := bind_eq_ok h
    obtain ⟨i4, hi4, h⟩ := bind_eq_ok h
    have hi2v : i2.val = a.val / 32 := u32_shr_eq_ok a 5#i32 (by decide) (by decide) hi2
    have hi4v : i4.val = b.val / 32 := u32_shr_eq_ok b 5#i32 (by decide) (by decide) hi4
    have h1a : (i2 &&& 31#u32).val = (a.val / 32) % 32 := by rw [u32_and_31_val, hi2v]
    have h1b : (i4 &&& 31#u32).val = (b.val / 32) % 32 := by rw [u32_and_31_val, hi4v]
    by_cases c1 : (i2 &&& 31#u32) <= (i4 &&& 31#u32)
    · simp only [c1, ite_true] at h
      have hc1 : (a.val / 32) % 32 ≤ (b.val / 32) % 32 := by
        have : (i2 &&& 31#u32).val ≤ (i4 &&& 31#u32).val := c1; omega
      obtain ⟨i6, hi6, h⟩ := bind_eq_ok h
      obtain ⟨i8, hi8, h⟩ := bind_eq_ok h
      replace h := Aeneas.Std.Result.ok_injective h
      subst h
      have hi6v : i6.val = a.val / 1024 := u32_shr_eq_ok a 10#i32 (by decide) (by decide) hi6
      have hi8v : i8.val = b.val / 1024 := u32_shr_eq_ok b 10#i32 (by decide) (by decide) hi8
      have h2a : (i6 &&& 31#u32).val = (a.val / 1024) % 32 := by rw [u32_and_31_val, hi6v]
      have h2b : (i8 &&& 31#u32).val = (b.val / 1024) % 32 := by rw [u32_and_31_val, hi8v]
      constructor
      · intro hdec
        have hle : (i6 &&& 31#u32).val ≤ (i8 &&& 31#u32).val := of_decide_eq_true hdec
        exact ⟨hc0, hc1, by omega⟩
      · rintro ⟨_, _, hc2⟩
        exact decide_eq_true (show (i6 &&& 31#u32).val ≤ (i8 &&& 31#u32).val by omega)
    · simp only [c1, ite_false] at h
      replace h := Aeneas.Std.Result.ok_injective h
      subst h
      constructor
      · intro hf; cases hf
      · rintro ⟨_, hc1, _⟩
        exact absurd (show (i2 &&& 31#u32).val ≤ (i4 &&& 31#u32).val by omega) c1
  · simp only [c0, ite_false] at h
    replace h := Aeneas.Std.Result.ok_injective h
    subst h
    constructor
    · intro hf; cases hf
    · rintro ⟨hc0, _, _⟩
      exact absurd (show (a &&& 31#u32).val ≤ (b &&& 31#u32).val by omega) c0

/-- Pre-order memo invariant (I): every slot in `s.gw.gct` of the current epoch `s.gw.gh_ep`
corresponds to a valid child state `E` whose relaxed walks all hit the current stack `B`. -/
def MemoInv (env : DfsEnv) (B : List DfsState) (s : Srch) : Prop :=
  ∀ idx < s.gw.gct.val.length,
    let e := s.gw.gct.val[idx]!
    e.ep = s.gw.gh_ep →
    ∃ E : DfsState,
      ValidChild env.l1_root E ∧
      E.memoKey = e.key.val ∧
      E.packA = e.dm.val ∧
      ∀ L, WalkAbs.Walk (dfsSys env) (E :: L) → WalkAbs.Hit (dfsSys env) B (E :: L)

theorem MemoInv.mono {env : DfsEnv} {B B' : List DfsState} {s : Srch}
    (hB : ∀ A ∈ B, A ∈ B') (hM : MemoInv env B s) : MemoInv env B' s := by
  intro idx hidx _ hep
  obtain ⟨E, hV, hk, ha, hhit⟩ := hM idx hidx hep
  exact ⟨E, hV, hk, ha, fun L hw => WalkAbs.hit_mono (dfsSys env) hB (hhit L hw)⟩

theorem MemoInv.pop {env : DfsEnv} {P : DfsState} {B : List DfsState} {s : Srch}
    (hP : ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L)
    (hM : MemoInv env (P :: B) s) : MemoInv env B s := by
  intro idx hidx _ hep
  obtain ⟨E, hV, hk, ha, hhit⟩ := hM idx hidx hep
  exact ⟨E, hV, hk, ha, WalkAbs.pop_ok (dfsSys env) hP hhit⟩

theorem MemoInv.of_fresh_epoch (env : DfsEnv) (B : List DfsState) (s : Srch)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep) :
    MemoInv env B s :=
  fun idx hidx hep => absurd hep (hfresh idx hidx)

/-- Goal 1 (`w3c_memo_spec`): probe-loop specification for `w3c_memo`. -/
theorem w3c_memo_spec (env : DfsEnv) (hCle : CleSpec) (B : List DfsState)
    (s : Srch) (key : Std.U64) (a : Std.U32) (Y : DfsState)
    (hY : ValidChild env.l1_root Y) (hkey : key.val = Y.memoKey) (ha : a.val = Y.packA)
    (hM : MemoInv env B s)
    {enter : Bool} {s' : Srch}
    (hok : u2rs.gw3.Search.w3c_memo s key a = ok (enter, s')) :
    s' = { s with gw := { s.gw with gct := s'.gw.gct, w_cins := s'.gw.w_cins } } ∧
    (enter = false → s' = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
    (enter = true → MemoInv env (Y :: B) s') := by
  unfold u2rs.gw3.Search.w3c_memo at hok
  simp only [lift, bind_ok] at hok
  obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hloop, hok⟩ := bind_eq_ok hok
  have hloop_post : ∃ b_out s_out, res = (b_out, packSearch s_out) ∧
      s_out = { s with gw := { s.gw with gct := s_out.gw.gct, w_cins := s_out.gw.w_cins } } ∧
      (b_out = false → s_out = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
      (b_out = true → MemoInv env (Y :: B) s_out) := by
    unfold u2rs.gw3.Search.w3c_memo_loop at hloop
    refine loop_ok_inv
      (fun hsh => u2rs.gw3.Search.w3c_memo_loop.body s key a hsh)
      (fun _ => True)
      (fun p => ∃ b_out s_out, p = (b_out, packSearch s_out) ∧
        s_out = { s with gw := { s.gw with gct := s_out.gw.gct, w_cins := s_out.gw.w_cins } } ∧
        (b_out = false → s_out = s ∧ ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L)) ∧
        (b_out = true → MemoInv env (Y :: B) s_out))
      ?_ (UScalar.cast .Usize i1) res trivial hloop
    intro hsh cf _ hbody
    unfold u2rs.gw3.Search.w3c_memo_loop.body at hbody
    obtain ⟨e, he, hbody⟩ := bind_eq_ok hbody
    have hhsh_lt : hsh.val < s.gw.gct.val.length := by
      by_contra hge
      have hfail : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh = fail .arrayOutOfBounds := by
        simp only [alloc.vec.Vec.index, core.slice.index.SliceIndexUsizeSlice, core.slice.index.Usize.index, Slice.index_usize]
        rw [show s.gw.gct.slice[hsh]? = (s.gw.gct.slice).val[hsh.val]? from rfl,
          List.getElem?_eq_none (show (s.gw.gct.slice).val.length ≤ hsh.val from Nat.le_of_not_lt hge)]
      rw [hfail] at he; simp at he
    have he_eq : e = s.gw.gct.val[hsh.val]! := by
      have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
          ⦃ r => r = s.gw.gct.val[hsh.val]'hhsh_lt ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hhsh_lt | assumption | simp_all | skip)
      rw [ok_of_spec hs he, ← gb _ _ hhsh_lt]
    by_cases hep_ne : e.ep != s.gw.gh_ep
    · simp only [hep_ne, ite_true] at hbody
      obtain ⟨⟨_, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
      obtain ⟨cins1, _, hbody⟩ := bind_eq_ok hbody
      simp only [ok.injEq] at hbody; subst hbody
      have hfb_eq : fb { ep := s.gw.gh_ep, key := key, dm := a } =
          s.gw.gct.set hsh { ep := s.gw.gh_ep, key := key, dm := a } := by
        have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
            ⦃ p => p.2 { ep := s.gw.gh_ep, key := key, dm := a } =
              s.gw.gct.set hsh { ep := s.gw.gh_ep, key := key, dm := a } ⦄ := by
          step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hhsh_lt | assumption | simp_all | skip)
        have := ok_of_spec hs hfb
        exact this
      refine ⟨true, { s with gw := { s.gw with gct := fb _, w_cins := cins1 } }, rfl, rfl,
        fun h => by simp at h, ?_⟩
      intro _ idx hidx
      dsimp only
      intro hep
      try dsimp only at hidx hep ⊢
      rw [hfb_eq, alloc.vec.Vec.set_val_eq, List.length_set] at hidx
      rw [hfb_eq, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hhsh_lt] at hep ⊢
      by_cases hidx_eq : idx = hsh.val
      · subst hidx_eq
        rw [if_pos rfl]
        exact ⟨Y, hY, hkey.symm, ha.symm, fun L _ => ⟨Y, List.mem_cons_self, Y, List.mem_cons_self, (dfsSys env).dom_refl Y⟩⟩
      · rw [if_neg hidx_eq] at hep ⊢
        obtain ⟨E, hV, hk, hdm, hhit⟩ := hM idx hidx hep
        exact ⟨E, hV, hk, hdm, fun L hw => WalkAbs.hit_mono (dfsSys env) (fun _ h => List.mem_cons_of_mem _ h) (hhit L hw)⟩
    · simp only [hep_ne, ite_false] at hbody
      have hep_eq : e.ep = s.gw.gh_ep := by by_contra hc; exact hep_ne (bne_iff_ne.mpr hc)
      by_cases hkey_eq : e.key = key
      · simp only [hkey_eq, ite_true] at hbody
        obtain ⟨b, hb, hbody⟩ := bind_eq_ok hbody
        cases b with
        | true =>
          simp only [ite_true, ok.injEq] at hbody; subst hbody
          obtain ⟨E, hVE, hEk, hEa, hEhit⟩ := hM hsh.val hhsh_lt (by rw [← he_eq]; exact hep_eq)
          have hcle := (hCle e.dm a true hb).mp rfl
          have hEu := packA_unpack hVE.hax hVE.hay hVE.haz
          have hYu := packA_unpack hY.hax hY.hay hY.haz
          rw [← he_eq] at hEk hEa
          rw [← hEa, hEu.1, hEu.2.1, hEu.2.2, ha, hYu.1, hYu.2.1, hYu.2.2] at hcle
          have hdom : (dfsSys env).dom E Y := by
            have hk_eq : E.memoKey = Y.memoKey := by rw [hEk, hkey_eq, hkey]
            obtain ⟨hq, hm, hl1, hl2⟩ := dom_of_key_le hVE hY hk_eq hcle.1 hcle.2.1 hcle.2.2
            exact ⟨hq, hm, hl1, hl2, hcle.1, hcle.2.1, hcle.2.2⟩
          refine ⟨false, s, rfl, rfl, fun _ => ⟨rfl, fun L hw => ?_⟩, fun h => by simp at h⟩
          obtain ⟨L', hwL, hdom2⟩ := WalkAbs.transfer (dfsSys env) L hdom hw
          exact WalkAbs.hit_of_dom2 (dfsSys env) (show WalkAbs.Dom2 (dfsSys env) (E :: L') (Y :: L) from ⟨hdom, hdom2⟩)
            (hEhit L' hwL)
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at hbody
          obtain ⟨⟨x, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
          have hbody' := ok.injEq.mp hbody; subst hbody'
          have hfb_spec : x = e ∧ fb { x with dm := a } = s.gw.gct.set hsh { x with dm := a } := by
            have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice u2rs.search.XE) s.gw.gct hsh
                ⦃ p => p.1 = s.gw.gct.val[hsh.val]'hhsh_lt ∧ p.2 { p.1 with dm := a } =
                  s.gw.gct.set hsh { p.1 with dm := a } ⦄ := by
              step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hhsh_lt | assumption | simp_all | skip)
            obtain ⟨h1, h2⟩ := ok_of_spec hs hfb
            exact ⟨by rw [he_eq, gb _ _ hhsh_lt]; exact h1, h2⟩
          refine ⟨true, { s with gw := { s.gw with gct := fb { x with dm := a } } }, rfl, rfl,
            fun h => by simp at h, ?_⟩
          intro _ idx hidx
          dsimp only
          intro hep
          try dsimp only at hidx hep ⊢
          rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, List.length_set] at hidx
          rw [hfb_spec.2, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hhsh_lt] at hep ⊢
          by_cases hidx_eq : idx = hsh.val
          · subst hidx_eq
            rw [if_pos rfl]
            exact ⟨Y, hY, by dsimp only; rw [hfb_spec.1, hkey_eq, hkey], ha.symm,
              fun L _ => ⟨Y, List.mem_cons_self, Y, List.mem_cons_self, (dfsSys env).dom_refl Y⟩⟩
          · rw [if_neg hidx_eq] at hep ⊢
            obtain ⟨E, hV, hk, hdm, hhit⟩ := hM idx hidx hep
            exact ⟨E, hV, hk, hdm, fun L hw => WalkAbs.hit_mono (dfsSys env) (fun _ h => List.mem_cons_of_mem _ h) (hhit L hw)⟩
      · simp only [hkey_eq, ite_false] at hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
        simp only [lift, bind_ok, ok.injEq] at hbody; subst hbody
        trivial
  obtain ⟨b_out, s_out, hpack, hs_out, hf, ht⟩ := hloop_post
  rw [hpack] at hok
  have hok' : (ok (b_out, s_out) : Result (Bool × Srch)) = ok (enter, s') := hok
  have hpair := ok.injEq.mp hok'
  rw [Prod.mk.injEq] at hpair
  obtain ⟨rfl, rfl⟩ := hpair
  exact ⟨hs_out, hf, ht⟩

end U2rs.WalkDfs
