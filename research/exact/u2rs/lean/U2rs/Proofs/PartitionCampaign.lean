import U2rs.Proofs.Partition
import U2rs.Proofs.RangeCover

/-! # The campaign: running every task index of `[0, T)` gives every L42 word

`src/driver.rs` is hand-written and not translated by Aeneas.  `Driver.*` below transcribes its three pure
functions; the rest of what is assumed about it is the hypotheses of `campaign_covers`:

* D1 `hcol`: the task list is `collected` after `collect_prefixes(split)` on `Search::new(cfg)` (`s0`),
  and every volunteer has this same list (same binary, same `cfg`; the workflow checks only its length).
* D2 `hrun`, task text: task `idx` is run as `run_prefix` on `Driver.taskLetters (collected[idx])`
  (`Prefixes::new` packs 3 bits per letter, `Prefixes::run` unpacks; the round trip is proved).
  `Prefixes::new` asserts that all prefixes have the same length.
* D3 `hrun`, index: logical index `i` runs `idx = map_task_idx(i)`, `Driver.mapTaskIdx`, with the
  multiplier of `affine_multiplier(T)`, `Driver.affineMultiplier base T` (`base`, the `f64` golden-ratio
  quotient, is arbitrary).
* D4 `hrun`, state: every worker is one `Search` made by `Search::new(cfg)`, used for one task after the
  other, its `out` drained after each (`WorkerState`); threads do not share a `Search`.
* D5 `hrun`, output: a range `[lo, hi)` is reported only after each of its indices ran to completion
  (no panic) and every word of `s.out` was recorded (`Out`).  Merging, sorting, hashing and printing lose
  nothing.
* D6 `hcov`: the recorded ranges cover `[0, T)` (`coversCheck`, decidable). -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Main

namespace Driver

/-- `Prefixes::new`: `v |= d << (3 * i)`. -/
def packTask : List Nat → Nat
  | [] => 0
  | d :: p => d ||| (packTask p <<< 3)

/-- `Prefixes::run`: `buf[i] = (packed >> (3 * i)) & 7` for `i < len`. -/
def unpackTask (len packed : Nat) : List Nat :=
  (List.range len).map fun i => (packed >>> (3 * i)) &&& 7

theorem packTask_cons {d : Nat} (hd : d < 8) (p : List Nat) : packTask (d :: p) = d + 8 * packTask p := by
  have h := Nat.shiftLeft_add_eq_or_of_lt (i := 3) (b := d) (by simpa using hd) (packTask p)
  rw [packTask, Nat.or_comm, ← h, Nat.shiftLeft_eq]
  omega

theorem unpack_pack (p : List Nat) (h : ∀ d ∈ p, d < 8) : unpackTask p.length (packTask p) = p := by
  induction p with
  | nil => rfl
  | cons d p ih =>
    have hd := h d (by simp)
    have ih' := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    unfold unpackTask at ih' ⊢
    rw [List.length_cons, List.range_succ_eq_map, List.map_cons, List.map_map, packTask_cons hd]
    congr 1
    · rw [Nat.mul_zero, Nat.shiftRight_zero, show (7 : Nat) = 2 ^ 3 - 1 from rfl, Nat.and_two_pow_sub_one_eq_mod]
      omega
    · conv_rhs => rw [← ih']
      apply List.map_congr_left
      intro i _
      simp only [Function.comp, Nat.succ_eq_add_one]
      rw [show 3 * (i + 1) = 3 + 3 * i by omega, Nat.shiftRight_add,
        show (d + 8 * packTask p) >>> 3 = packTask p by rw [Nat.shiftRight_eq_div_pow]; omega]

/-- The packed word fits the `u64` when `len ≤ 21` (`MAX_SPLIT`). -/
theorem packTask_lt (p : List Nat) (h : ∀ d ∈ p, d < 8) : packTask p < 8 ^ p.length := by
  induction p with
  | nil => simp [packTask]
  | cons d p ih =>
    have hd := h d (by simp)
    have := ih (fun x hx => h x (List.mem_cons_of_mem _ hx))
    rw [packTask_cons hd, List.length_cons, Nat.pow_succ]
    omega

/-- The letters the driver passes to `run_prefix` for the collected prefix `v`. -/
def taskLetters (v : List Std.I32) : List Nat :=
  unpackTask v.length (packTask (v.map fun d => d.val.toNat))

theorem taskLetters_eq (v : List Std.I32) (h : ∀ d ∈ v, 0 ≤ d.val ∧ d.val < 6) :
    taskLetters v = v.map fun d => d.val.toNat := by
  unfold taskLetters
  have := unpack_pack (v.map fun d => d.val.toNat) (by
    intro x hx
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hx
    have := h d hd
    omega)
  simpa using this

/-- The candidates `affine_multiplier` tries, in order: `base`, `base+1`, `base-1`, ... -/
def candidates (base total : Nat) : List Nat :=
  base :: (List.range total).flatMap fun k => [base + (k + 1), base - (k + 1)]

/-- `affine_multiplier(total)`; the float `floor(total / phi)` is the parameter `base`. -/
def affineMultiplier (base total : Nat) : Nat :=
  if total ≤ 1 then 0 else
    ((candidates base total).find? fun a => decide (0 < a) && decide (a < total) && (Nat.gcd a total == 1)).getD 1

theorem affineMultiplier_coprime (base total : Nat) (h : 0 < total) :
    Nat.Coprime (affineMultiplier base total) total := by
  unfold affineMultiplier
  split
  · have e : total = 1 := by omega
    subst e; exact Nat.gcd_one_right 0
  · cases hf : (candidates base total).find? fun a =>
        decide (0 < a) && decide (a < total) && (Nat.gcd a total == 1) with
    | none => exact Nat.gcd_one_left total
    | some a =>
      have := List.find?_some hf
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at this
      exact this.2

/-- `map_task_idx` (`affine = true` is `-perm affine-phi-v1`). -/
def mapTaskIdx (affine : Bool) (base total i : Nat) : Nat :=
  if affine then
    if total ≤ 1 then 0 else (affineMultiplier base total * i) % total
  else i

/-- Every task index is the image of a logical index. -/
theorem mapTaskIdx_surj (affine : Bool) (base total j : Nat) (hj : j < total) :
    ∃ i < total, mapTaskIdx affine base total i = j := by
  have ht : 0 < total := by omega
  unfold mapTaskIdx
  cases affine with
  | false => exact ⟨j, hj, rfl⟩
  | true =>
    by_cases h1 : total ≤ 1
    · exact ⟨0, ht, by simp [h1]; omega⟩
    · obtain ⟨i, hi⟩ := RangeCover.affinePerm_surjective ht (affineMultiplier_coprime base total ht) ⟨j, hj⟩
      exact ⟨i.val, i.isLt, by simpa [h1, RangeCover.affinePerm] using congrArg Fin.val hi⟩

end Driver

/-- The states a worker of the driver can be in: `Search::new(cfg)`, then any number of tasks, `out`
drained after each. -/
inductive WorkerState (s0 : Srch) : Srch → Prop
  | new : WorkerState s0 s0
  | task {s pre s' out} : WorkerState s0 s → u2rs.search.Search.run_prefix s pre = ok s' →
      out.val = [] → WorkerState s0 { s' with out := out }

theorem i32_list_ext {a b : List Std.I32} (ha : ∀ d ∈ a, 0 ≤ d.val) (hb : ∀ d ∈ b, 0 ≤ d.val)
    (h : a.map (fun d => d.val.toNat) = b.map (fun d => d.val.toNat)) : a = b := by
  induction a generalizing b with
  | nil => simpa using h
  | cons x a ih =>
    cases b with
    | nil => simp at h
    | cons y b =>
      simp only [List.map_cons, List.cons.injEq] at h
      have hx := ha x (by simp)
      have hy := hb y (by simp)
      rw [ih (fun d hd => ha d (List.mem_cons_of_mem _ hd)) (fun d hd => hb d (List.mem_cons_of_mem _ hd)) h.2,
        show x = y from IScalar.eq_of_val_eq (by omega)]

/-- **The campaign misses no L42 word.**  If the recorded logical ranges cover `[0, T)` and every index
in them was run by some worker, then every word of the L42 search is among the recorded outputs.
The assumptions on the driver are D1-D6 above; those on the Rust kernel are `RefinementHyps`,
`AcceptHyps`, `FrameHyps` and `RootInv`. -/
theorem campaign_covers (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
    (hw : w ∈ (L42.searchPart cfg).out) (s0 s_col : Srch) (split : Std.I32)
    (hroot : ∀ s, WorkerState s0 s → RootInv NodeInv s)
    (h1 : 1 ≤ split.val) (h2 : split.val < cfg.N) (hN : cfg.N ≤ 57)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    (affine : Bool) (base : Nat) (ivs : List RangeCover.Interval)
    (hcov : RangeCover.coversCheck s_col.collected.val.length ivs = true)
    (Out : List Std.U8 → Prop)
    (hrun : ∀ iv ∈ ivs, ∀ i, iv.lo ≤ i → i < iv.hi → i < s_col.collected.val.length →
      ∃ (s_w s_run : Srch) (pre : Slice Std.I32),
        WorkerState s0 s_w ∧
        (∀ d ∈ pre.val, 0 ≤ d.val) ∧
        pre.val.map (fun d => d.val.toNat) = Driver.taskLetters
          (s_col.collected.val[Driver.mapTaskIdx affine base s_col.collected.val.length i]!).val ∧
        u2rs.search.Search.run_prefix s_w pre = ok s_run ∧
        ∀ v ∈ s_run.out.val, Out v.val) :
    Out (encodeWord w) := by
  have hR0 := hroot s0 .new
  obtain ⟨v, hv, hvl, hvd, hpath⟩ :=
    collect_complete cfg w NodeInv hRef hAcc hF hw s0 s_col split hR0 h1 h2 hN hcol
  obtain ⟨j, hj, hget⟩ := List.getElem_of_mem hv
  obtain ⟨i, hi, hij⟩ := Driver.mapTaskIdx_surj affine base s_col.collected.val.length j hj
  obtain ⟨iv, hiv, hlo, hhi⟩ :=
    RangeCover.coversFrom_sound ivs 0 _ hcov i (Nat.zero_le i) hi
  obtain ⟨s_w, s_run, pre, hW, hpre0, hpre, hr, hout⟩ := hrun iv hiv i hlo hhi hi
  have e : s_col.collected.val[Driver.mapTaskIdx affine base s_col.collected.val.length i]! = v := by
    rw [hij, List.getElem!_eq_getElem?_getD, List.getElem?_eq_getElem hj, hget]; rfl
  rw [e, Driver.taskLetters_eq v.val hvd] at hpre
  have epre : pre.val = v.val := i32_list_ext hpre0 (fun d hd => (hvd d hd).1) hpre
  obtain ⟨s_pre, s_sub, occ_pre, st_pre, f_rem, a1, a2, a3, a4, a5, a6, a7⟩ :=
    replay_complete cfg w NodeInv hRef hAcc hF hw s_w s_run (hroot s_w hW) pre
      (by rw [epre]; exact hpath) (by rw [epre]; exact hvd) (by rw [epre]; omega) hr
  obtain ⟨x, hx, hxe⟩ := dfs_contains_L42 cfg w (searchPart_head_ne4 cfg w hw) NodeInv hRef f_rem s_pre s_sub
    occ_pre st_pre a1 a2 a3 a4 a5 a6
  rw [← hxe]
  exact hout x (a7 x hx)

/-- The N = 48 campaign: `split = 12`. -/
theorem campaign48_covers (cfg : L42.Cfg) (hcfg : cfg.N = 48) (w : List Nat)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) (hAcc : AcceptHyps cfg w NodeInv) (hF : FrameHyps)
    (hw : w ∈ (L42.searchPart cfg).out) (s0 s_col : Srch) (hroot : ∀ s, WorkerState s0 s → RootInv NodeInv s)
    (hcol : u2rs.search.Search.collect_prefixes s0 12#i32 = ok s_col)
    (affine : Bool) (base : Nat) (ivs : List RangeCover.Interval)
    (hcov : RangeCover.coversCheck s_col.collected.val.length ivs = true)
    (Out : List Std.U8 → Prop)
    (hrun : ∀ iv ∈ ivs, ∀ i, iv.lo ≤ i → i < iv.hi → i < s_col.collected.val.length →
      ∃ (s_w s_run : Srch) (pre : Slice Std.I32),
        WorkerState s0 s_w ∧
        (∀ d ∈ pre.val, 0 ≤ d.val) ∧
        pre.val.map (fun d => d.val.toNat) = Driver.taskLetters
          (s_col.collected.val[Driver.mapTaskIdx affine base s_col.collected.val.length i]!).val ∧
        u2rs.search.Search.run_prefix s_w pre = ok s_run ∧
        ∀ v ∈ s_run.out.val, Out v.val) :
    Out (encodeWord w) :=
  campaign_covers cfg w NodeInv hRef hAcc hF hw s0 s_col 12#i32 hroot (by simp) (by simp [hcfg]) (by omega)
    hcol affine base ivs hcov Out hrun

end U2rs.Main
