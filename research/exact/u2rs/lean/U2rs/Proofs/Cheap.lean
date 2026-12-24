import U2rs.Proofs.Rel
/-! # (c0) The cheap tests of a step against `headCheap` / `tailCheap`

`child_count_ok` is exactly L42 `cntOk` after the letter is counted. -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result

namespace U2rs

@[step] theorem imax_spec (a b : Std.I32) :
    u2rs.cfg.imax a b ⦃ r => r.val = max a.val b.val ⦄ := by
  unfold u2rs.cfg.imax
  split <;> (step*; (try simp_all [max_def]) <;> omega)

/-- `cntOk` after counting the letter `k`, as arithmetic on the three counts. -/
theorem cntOk_inc_iff (N rem k : Nat) (hk : k < 6) (c : L42.Cnt) :
    L42.cntOk N rem (c.inc (Lean42.Spec.axis k)) = true ↔
      ¬ (N < 2 * max (c.y + (if k / 2 = 1 then 1 else 0)) (c.z + (if 2 ≤ k / 2 then 1 else 0))
              + (c.z + (if 2 ≤ k / 2 then 1 else 0)) ∨
         c.y + (if k / 2 = 1 then 1 else 0) + rem < c.z + (if 2 ≤ k / 2 then 1 else 0) ∨
         c.x + (if k / 2 = 0 then 1 else 0) + rem < c.y + (if k / 2 = 1 then 1 else 0)) := by
  unfold L42.cntOk L42.Cnt.inc Lean42.Spec.axis
  rcases (by omega : k / 2 = 0 ∨ k / 2 = 1 ∨ k / 2 = 2) with h | h | h <;> simp [h]

set_option hygiene false in
macro "fin_tac" : tactic => `(tactic|
  (rw [Bool.eq_iff_iff, cntOk_inc_iff _ _ _ (by omega)]
   simp only [hk2]
   norm_num
   scalar_tac))

macro "mid_tac" : tactic => `(tactic|
  (all_goals first | scalar_tac | skip
   all_goals (split <;> (try step*) <;> (try (all_goals first | scalar_tac | skip)))))

set_option maxHeartbeats 8000000 in
/-- Rust `child_count_ok d r` equals L42 `cntOk N (r-1)` of the counts after the letter `d`. -/
theorem child_count_ok_spec (s : Srch) (d r : Std.I32) (c : L42.Cnt)
    (hd : 0 ≤ d.val ∧ d.val < 6) (hr : 1 ≤ r.val ∧ r.val ≤ maxN%)
    (hx : (s.cnt.val[0]!).val = c.x) (hy : (s.cnt.val[1]!).val = c.y) (hz : (s.cnt.val[2]!).val = c.z)
    (hcx : c.x ≤ 1000) (hcy : c.y ≤ 1000) (hcz : c.z ≤ 1000)
    (hn : 2 ≤ s.c.n.val ∧ s.c.n.val ≤ maxN%) :
    u2rs.search.Search.child_count_ok s d r
      ⦃ b => b = L42.cntOk s.c.n.val.toNat (r.val - 1).toNat (c.inc (Lean42.Spec.axis d.val.toNat)) ⦄ := by
  unfold u2rs.search.Search.child_count_ok
  have e0 : s.cnt.val[0]! = s.cnt.val[0] := gb _ _ (by simp)
  have e1 : s.cnt.val[1]! = s.cnt.val[1] := gb _ _ (by simp)
  have e2 : s.cnt.val[2]! = s.cnt.val[2] := gb _ _ (by simp)
  step*
  have ha : a.val = d.val / 2 := by rw [a_post]; simp [Int.shiftRight_eq_div_pow]
  have hcx' : cxx.val = c.x := by rw [cxx_post, ← e0]; exact hx
  have hcy' : cyy.val = c.y := by rw [cyy_post, ← e1]; exact hy
  have hcz' : czz.val = c.z := by rw [czz_post, ← e2]; exact hz
  clear cxx_post cyy_post czz_post a_post a_post1 e0 e1 e2
  obtain ⟨k, hk⟩ : ∃ k : Nat, d.val = k := ⟨d.val.toNat, by omega⟩
  have hk' : d.val.toNat = k := by omega
  rw [hk']
  have hk6 : k < 6 := by omega
  clear hk'
  split
  · rename_i h0
    have hk2 : k / 2 = 0 := by scalar_tac
    step*
    mid_tac
    all_goals fin_tac
  · split
    · rename_i h0 h1
      have hk2 : k / 2 = 1 := by scalar_tac
      step*
      mid_tac
      all_goals fin_tac
    · rename_i h0 h1
      have hk2 : k / 2 = 2 := by scalar_tac
      step*
      mid_tac
      all_goals fin_tac

end U2rs
