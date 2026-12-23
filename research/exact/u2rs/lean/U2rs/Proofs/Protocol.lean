/-! The claiming protocol of `range_worker` (driver.rs), written by hand as a transition system.
`next` is the atomic counter, `running` the claimed indices whose task has not ended, `done` those whose task ended
(the call of `run_prefix` returned and its words were taken).  Steps of different threads interleave freely.

Correspondence (trusted: `range_worker` is not translated, and the model takes the `SeqCst` counter as atomic):

| driver.rs | model |
|---|---|
| `next.fetch_add(1)` returns `t < target_hi`; `tasks.run(..)` starts | `claim` |
| the same with `t >= target_hi`; `break` | `leave` |
| `tasks.run` returned and `take_from(&mut s.out)` is done | `finish` |
| `stopping` or `-max-secs` breaks **before** `fetch_add` | no step: nothing was claimed |
| `std::thread::scope` returned | `running = []` |
| `done_hi = next.min(target_hi)` | `min s.next target` |

A panic in a thread ends the process (`panic = "abort"`), so no report is printed. -/

set_option autoImplicit false

namespace U2rs.Drv

structure PState where
  next : Nat
  running : List Nat
  done : List Nat

inductive PStep (target : Nat) : PState → PState → Prop
  /-- `t = next.fetch_add(1)` with `t < target_hi`: the thread runs task `t` -/
  | claim (s : PState) : s.next < target → PStep target s ⟨s.next + 1, s.next :: s.running, s.done⟩
  /-- `t = next.fetch_add(1)` with `t >= target_hi`: the thread leaves the loop -/
  | leave (s : PState) : target ≤ s.next → PStep target s ⟨s.next + 1, s.running, s.done⟩
  /-- the task of a claimed index ends -/
  | finish (s : PState) (a b : List Nat) (t : Nat) : s.running = a ++ t :: b →
      PStep target s ⟨s.next, a ++ b, t :: s.done⟩

inductive PSteps (target : Nat) : PState → PState → Prop
  | refl (s : PState) : PSteps target s s
  | tail {a b c : PState} : PSteps target a b → PStep target b c → PSteps target a c

/-- every claimed index below the target is running or done -/
def PInv (lo target : Nat) (s : PState) : Prop :=
  ∀ i, lo ≤ i → i < s.next → i < target → i ∈ s.running ∨ i ∈ s.done

theorem PStep.inv {lo target : Nat} {s s' : PState} (h : PStep target s s') (hi : PInv lo target s) :
    PInv lo target s' := by
  intro i h1 h2 h3
  cases h with
  | claim h =>
    by_cases e : i = s.next
    · exact Or.inl (by rw [e]; exact List.mem_cons_self)
    · rcases hi i h1 (by have : i < s.next + 1 := h2; omega) h3 with h | h
      · exact Or.inl (List.mem_cons_of_mem _ h)
      · exact Or.inr h
  | leave h => exact hi i h1 (by have : i < s.next + 1 := h2; omega) h3
  | finish a b t e =>
    rcases hi i h1 h2 h3 with h | h
    · rw [e, List.mem_append, List.mem_cons] at h
      rcases h with h | h | h
      · exact Or.inl (List.mem_append.2 (Or.inl h))
      · exact Or.inr (by rw [h]; exact List.mem_cons_self)
      · exact Or.inl (List.mem_append.2 (Or.inr h))
    · exact Or.inr (List.mem_cons_of_mem _ h)

theorem PSteps.inv {lo target : Nat} {s s' : PState} (h : PSteps target s s') (hi : PInv lo target s) :
    PInv lo target s' := by
  induction h with
  | refl => exact hi
  | tail _ hs ih => exact hs.inv ih

/-- **When all threads have ended, every index of the reported range `[lo, min next target)` was run.** -/
theorem reported_range_done {lo target : Nat} {s : PState} (h : PSteps target ⟨lo, [], []⟩ s)
    (hr : s.running = []) : ∀ i, lo ≤ i → i < min s.next target → i ∈ s.done := by
  have hi : PInv lo target s :=
    h.inv (fun i h1 h2 _ => absurd h2 (by show ¬ i < lo; omega))
  intro i h1 h2
  rcases hi i h1 (by omega) (by omega) with h | h
  · rw [hr] at h; cases h
  · exact h

end U2rs.Drv
