import U2rs.Proofs.Plane.StairStep
/-! # `-stair`: the runs and bad flags are true of every word that extends the node; soundness -/

set_option maxRecDepth 20000
set_option maxHeartbeats 2000000
open Aeneas Aeneas.Std Result

namespace U2rs.Plane
open Lean42.Spec L42 L42.SP

/-- an edge of the head's end run of axis b has direction e -/
def RunHead (w : List Nat) (H b e : Nat) : Prop :=
  ∃ i, i < H ∧ dir w i = e ∧ ∀ t, i ≤ t → t ≤ H → crd b (vtx w t) = crd b (vtx w H)

/-- an edge of the tail's end run of axis b has direction e, as seen from the tail end (the letter is rev e) -/
def RunTail (w : List Nat) (T b e : Nat) : Prop :=
  ∃ i, w.length - T ≤ i ∧ i < w.length ∧ dir w i = rev e ∧
    ∀ t, w.length - T ≤ t → t ≤ i + 1 → crd b (vtx w t) = crd b (vtx w (w.length - T))

/-- the runs and bad flags of s are true of w at its node (H, T) -/
structure StairW (s : Srch) (w : List Nat) (H T : Nat) : Prop where
  head : ∀ b, b < 3 → ∀ e, e < 6 → (runN s 0 b).testBit e = true → RunHead w H b e
  tail : ∀ b, b < 3 → ∀ e, e < 6 → (runN s 1 b).testBit e = true → RunTail w T b e
  bad : ∀ b, b < 3 → ∀ c : Int, -32 ≤ c → c ≤ 31 → badF s b c = true → BadLevel w b c

/-- the reset state -/
theorem stairW_root (s : Srch) (w : List Nat) (hrun : ∀ sd, sd < 2 → ∀ b, b < 3 → runN s sd b = 0)
    (hbad : ∀ b, b < 3 → ∀ i, i < 64 → badN s b i = 0) : StairW s w 0 0 := by
  refine ⟨?_, ?_, ?_⟩
  · intro b hb e _ h; rw [hrun 0 (by omega) b hb] at h; simp at h
  · intro b hb e _ h; rw [hrun 1 (by omega) b hb] at h; simp at h
  · intro b hb c h1 h2 h
    unfold badF at h
    have := hbad b hb (c + 32).toNat (by omega)
    unfold badN at this
    rw [this] at h
    simp at h

theorem rev_xor : ∀ d < 6, rev d = d ^^^ 1 ∧ rev (rev d) = d ∧ rev d < 6 := by decide

/-- the levels on the other axes are unchanged by the edge j -/
theorem level_keep {w : List Nat} (hw : IsPolygon w) {j b : Nat} (hj : j < w.length) (hb : b < 3)
    (hax : axis (dir w j) ≠ b) : crd b (vtx w (j + 1)) = crd b (vtx w j) := by
  have hu := (isCoord_crd hb).unit _ (dir_lt hw.2.1 j)
  rw [if_neg hax] at hu
  rw [vtx_succ hj, (isCoord_crd hb).add]; omega

theorem axis_half : ∀ d < 6, axis d = d / 2 := by decide
theorem axis_rev : ∀ d < 6, axis (rev d) = d / 2 := by decide

/-- a head step of w keeps the runs and flags true -/
theorem stairW_head {s s1 : Srch} {w : List Nat} (hw : IsPolygon w) {H T a d m : Nat} {cc : Nat → Int}
    (hS : StairB s m) (hW : StairW s w H T) (hD : StairDesc s s1 0 a d cc) (hH : H < w.length)
    (hd : d < 6) (ha : a = d / 2) (hdir : dir w H = d)
    (hcc : ∀ j, j < 3 → cc j = crd j (vtx w H)) : StairW s1 w (H + 1) T := by
  have keep : ∀ b, b < 3 → b ≠ a → crd b (vtx w (H + 1)) = crd b (vtx w H) := by
    intro b hb hba
    refine level_keep hw hH hb ?_
    rw [hdir, axis_half d hd]; omega
  have ext : ∀ b, b < 3 → b ≠ a → ∀ e, RunHead w H b e → RunHead w (H + 1) b e := by
    intro b hb hba e ⟨i, hi, he, hl⟩
    refine ⟨i, by omega, he, fun t h1 h2 => ?_⟩
    rw [keep b hb hba]
    by_cases ht : t ≤ H
    · exact hl t h1 ht
    · rw [show t = H + 1 by omega]; exact keep b hb hba
  refine ⟨?_, ?_, ?_⟩
  · intro b hb e he h
    rw [hD.run 0 (by omega) b hb, if_pos rfl] at h
    by_cases hba : b = a
    · rw [if_pos hba] at h; simp at h
    rw [if_neg hba] at h
    have h64 : runN s 0 b < 64 := by
      have := hS.run 0 (by omega) b hb
      unfold runN; omega
    rcases ((or_bit _ h64 d hd).2 e he h) with h | h
    · exact ext b hb hba e (hW.head b hb e he h)
    · subst h
      refine ⟨H, by omega, hdir, fun t h1 h2 => ?_⟩
      rw [keep b hb hba]
      by_cases ht : t ≤ H
      · rw [show t = H by omega]
      · rw [show t = H + 1 by omega]; exact keep b hb hba
  · intro b hb e he h
    rw [hD.run 1 (by omega) b hb, if_neg (by omega)] at h
    exact hW.tail b hb e he h
  · intro b hb c h1 h2 h
    have hbn := hD.bad b hb (c + 32).toNat (by omega)
    unfold badF at h
    rw [decide_eq_true_eq] at h
    unfold badN at hbn
    by_cases hold : ((s.badl.val[b]!).val[(c + 32).toNat]!).val = 0
    swap
    · exact hW.bad b hb c h1 h2 (decide_eq_true hold)
    rw [hold, Nat.zero_add] at hbn
    rw [hbn] at h
    split at h
    swap
    · exact absurd rfl h
    rename_i ht
    obtain ⟨ht, hc⟩ := ht
    unfold trig at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
    obtain ⟨⟨hba, hn1⟩, hn2⟩ := ht
    have h64 : runN s 0 b < 64 := by
      have := hS.run 0 (by omega) b hb
      unfold runN; omega
    have hbit := nm_new _ h64 d hd hn1 hn2
    have hr := rev_xor d hd
    rw [← hr.1] at hbit
    obtain ⟨i, hi, he, hl⟩ := hW.head b hb (rev d) hr.2.2 hbit
    have hcv : crd b (vtx w H) = c := by rw [← hcc b hb]; omega
    refine ⟨i, H, hi, hH, ?_, fun t t1 t2 => ?_⟩
    · rw [hdir, he, hr.2.1]
    · by_cases htH : t ≤ H
      · rw [hl t t1 htH, hcv]
      · rw [show t = H + 1 by omega, keep b hb hba, hcv]

/-- a tail step of w keeps the runs and flags true -/
theorem stairW_tail {s s1 : Srch} {w : List Nat} (hw : IsPolygon w) {H T a d m : Nat} {cc : Nat → Int}
    (hS : StairB s m) (hW : StairW s w H T) (hD : StairDesc s s1 1 a d cc) (hT : T < w.length)
    (hd : d < 6) (ha : a = d / 2) (hdir : dir w (w.length - T - 1) = rev d)
    (hcc : ∀ j, j < 3 → cc j = crd j (vtx w (w.length - T))) : StairW s1 w H (T + 1) := by
  have hj : w.length - T - 1 < w.length := by omega
  have e1 : w.length - (T + 1) = w.length - T - 1 := by omega
  have e2 : w.length - T - 1 + 1 = w.length - T := by omega
  have keep : ∀ b, b < 3 → b ≠ a → crd b (vtx w (w.length - T - 1)) = crd b (vtx w (w.length - T)) := by
    intro b hb hba
    have := level_keep hw hj hb (by rw [hdir, axis_rev d hd]; omega)
    rw [e2] at this
    exact this.symm
  have ext : ∀ b, b < 3 → b ≠ a → ∀ e, RunTail w T b e → RunTail w (T + 1) b e := by
    intro b hb hba e ⟨i, hi1, hi2, he, hl⟩
    refine ⟨i, by omega, hi2, he, fun t h1 h2 => ?_⟩
    rw [e1, keep b hb hba]
    by_cases ht : w.length - T ≤ t
    · exact hl t ht h2
    · rw [show t = w.length - T - 1 by omega]; exact keep b hb hba
  refine ⟨?_, ?_, ?_⟩
  · intro b hb e he h
    rw [hD.run 0 (by omega) b hb, if_neg (by omega)] at h
    exact hW.head b hb e he h
  · intro b hb e he h
    rw [hD.run 1 (by omega) b hb, if_pos rfl] at h
    by_cases hba : b = a
    · rw [if_pos hba] at h; simp at h
    rw [if_neg hba] at h
    have h64 : runN s 1 b < 64 := by
      have := hS.run 1 (by omega) b hb
      unfold runN; omega
    rcases ((or_bit _ h64 d hd).2 e he h) with h | h
    · exact ext b hb hba e (hW.tail b hb e he h)
    · subst h
      refine ⟨w.length - T - 1, by omega, hj, hdir, fun t h1 h2 => ?_⟩
      rw [e1, keep b hb hba]
      by_cases ht : w.length - T ≤ t
      · rw [show t = w.length - T by omega]
      · rw [show t = w.length - T - 1 by omega]; exact keep b hb hba
  · intro b hb c h1 h2 h
    have hbn := hD.bad b hb (c + 32).toNat (by omega)
    unfold badF at h
    rw [decide_eq_true_eq] at h
    unfold badN at hbn
    by_cases hold : ((s.badl.val[b]!).val[(c + 32).toNat]!).val = 0
    swap
    · exact hW.bad b hb c h1 h2 (decide_eq_true hold)
    rw [hold, Nat.zero_add] at hbn
    rw [hbn] at h
    split at h
    swap
    · exact absurd rfl h
    rename_i ht
    obtain ⟨ht, hc⟩ := ht
    unfold trig at ht
    simp only [Bool.and_eq_true, decide_eq_true_eq, Bool.not_eq_true'] at ht
    obtain ⟨⟨hba, hn1⟩, hn2⟩ := ht
    have h64 : runN s 1 b < 64 := by
      have := hS.run 1 (by omega) b hb
      unfold runN; omega
    have hbit := nm_new _ h64 d hd hn1 hn2
    have hr := rev_xor d hd
    rw [← hr.1] at hbit
    obtain ⟨i, hi1, hi2, he, hl⟩ := hW.tail b hb (rev d) hr.2.2 hbit
    have hcv : crd b (vtx w (w.length - T)) = c := by rw [← hcc b hb]; omega
    refine ⟨w.length - T - 1, i, by omega, hi2, ?_, fun t t1 t2 => ?_⟩
    · rw [hdir, he]
    · by_cases htT : w.length - T ≤ t
      · rw [hl t htT t2, hcv]
      · rw [show t = w.length - T - 1 by omega, keep b hb hba, hcv]

/-- **Soundness of `step_prime_in` with `-stair`.**  For a representative w that extends the node before the
step (runs and flags true at (H0, T0)) and after it (the node (H, T)), the step is not cut, and the runs and
flags are true at the new node. -/
theorem prime_sound_stair (s : Srch) (n : Nat) (hB : Book s (chainS s) n) (hS : StairB s n) (hn : n < 56)
    (hp : s.c.prime = true) (hst : s.c.stair = true)
    (side : Std.I32) (d : Std.I32) (au : Std.Usize) (from_ nx : Std.I32) (r : Std.I32)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hau : au.val = d.val.toNat / 2)
    (hf : Mid from_) (hfrom : ∀ a, a < 3 → axC a from_.val.toNat = endL side.val (chainS s a))
    (hnx : nx.val = from_.val + Geometry.delta d.val.toNat)
    (hnxB : ∀ a, a < 3 → -30 ≤ axC a nx.val.toNat ∧ axC a nx.val.toNat ≤ 30)
    (hr : -1000 ≤ r.val ∧ r.val ≤ 1000)
    (w : List Nat) (hw : IsPolygon w) (hpl : PlaneOK w) (hO : OuterRulesP w)
    (htau : s.zr4.val ≠ 0 → 4 ≤ crossCount w 2 0) (hreach : Reach s w) (hN : (w.length : Int) = n + r.val)
    (H0 T0 H T : Nat) (hW : StairW s w H0 T0) (hH : H + T < w.length) (hHT : H + T = n + 1)
    (hstep : (side.val = 0 ∧ H = H0 + 1 ∧ T = T0 ∧ dir w H0 = d.val.toNat ∧
        ∀ a, a < 3 → axC a from_.val.toNat = crd a (vtx w H0)) ∨
      (side.val = 1 ∧ H = H0 ∧ T = T0 + 1 ∧ dir w (w.length - T0 - 1) = rev d.val.toNat ∧
        ∀ a, a < 3 → axC a from_.val.toNat = crd a (vtx w (w.length - T0))))
    (hext : ∀ a, a < 3 → extL side.val (axC a nx.val.toNat) (chainS s a) = chainOf w a H T) :
    u2rs.search.Search.step_prime_in s side d au from_ r ⦃ res =>
      res.1.ok = true ∧ StairW res.2 w H T ⦄ := by
  have hside : side.val = 0 ∨ side.val = 1 := by rcases hstep with h | h <;> omega
  refine WP.spec_mono (prime_in_stair_spec s n hB hS hn hp hst side hside d au from_ nx r hd hau hf hfrom hnx
    hnxB hr) (fun res h => ?_)
  obtain ⟨s1, h⟩ := h
  obtain ⟨crs, cmn, cmx, cdef, badl, runm, e⟩ := h.frame
  have hd6 : d.val.toNat < 6 := by omega
  have hW1 : StairW s1 w H T := by
    rcases hstep with ⟨h0, hH', hT', hdir, hcc⟩ | ⟨h0, hH', hT', hdir, hcc⟩
    · have D := h.desc
      rw [h0] at D
      rw [hH', hT']
      exact stairW_head hw hS hW D (by omega) hd6 hau hdir hcc
    · have D := h.desc
      rw [h0] at D
      rw [hH', hT']
      exact stairW_tail hw hS hW D (by omega) hd6 hau hdir hcc
  have hR : Rep s1 w :=
    ⟨hw, hpl, fun _ => hO, by rw [e]; exact htau, Reach_frame hreach (by rw [e]) (by rw [e]),
      fun _ => hW1.bad⟩
  have B1 : BookC s1 (fun a => chainOf w a H T) (n + 1) := by
    have b := h.book.toBookC
    refine ⟨b.n_le, ?_, ?_, ?_, ?_, ?_, b.nlo, b.nhi⟩
    · intro a ha; show (chainOf w a H T).length = _; rw [← hext a ha]; exact b.len a ha
    · intro a ha; show ∀ x ∈ chainOf w a H T, _; rw [← hext a ha]; exact b.rng a ha
    · intro a ha p h1 h2; show _ = (crossL (chainOf w a H T) p : Int); rw [← hext a ha]; exact b.cr a ha p h1 h2
    · intro a ha; show _ = lmin (chainOf w a H T); rw [← hext a ha]; exact b.mn a ha
    · intro a ha; show _ = lmax (chainOf w a H T); rw [← hext a ha]; exact b.mx a ha
  have hs := owedSum_le hR hH hHT.symm B1
  cases hok : res.1.ok with
  | true =>
    refine ⟨rfl, ?_⟩
    rw [(h.keep hok).2.1]
    exact hW1
  | false =>
    have := (h.cut hok).1
    omega

end U2rs.Plane
