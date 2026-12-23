# Component 1: replace the length 48 by any length from 6 to 50

For the implementing agent. You need nothing else from the high-level plan. Read
`/tmp/claude-0/s/007451722107/scratchpad/uproof_brief.md` first (locks, commits, no `sorry`/`axiom`/`native_decide` at the end).
Line numbers are those of `claude/ship-fast` at 08ace89f; they drift, so search for the quoted text.
`P/` means `research/exact/u2rs/lean/U2rs/Proofs/`.

## 1. Goal and background
The theorem "the translated Rust search outputs every surviving word" is proved only for words of 48 letters. The proof does not need 48.
We want it for every length 6 <= N <= 50, because N = 50 is the next campaign, and the lower bounds also need every even length below 48.
Nothing mathematical is new. The work is: one bound (48 -> 50) in the base files, then `48` -> `w.length` in Refine and WalkFinish, then the bridge.

Evenness is **not** a hypothesis: there are no polygons of odd length. The lower limit is 6, in `Opts`, because `Red.reducible_representative` (`-reduce`)
needs `6 ≤ n`. Lemmas without `Opts` get `4 ≤ w.length` from `Survive w` (`hS.1.1`).

## 2. Setup
- Work alone in P/Refine and P/WalkFinish: this change touches almost every file there. Ask the coordinator to confirm that nobody else edits them.
- Use a worktree that already has a build. `/home/user/chai314/wt-u-wire3` does; if the coordinator says it is idle:
  `git -C /home/user/chai314/wt-u-wire3 switch -c claude/uproof-anyN claude/ship-fast`.
- Do not edit Funs.lean, Types.lean, the Rust, lean44, or any `*Gen.lean` (I checked: no `*Gen.lean` in Refine contains 47 or 48).

## 3. The convention (use it everywhere)
**N is always `w.length`.** Do not add a variable N to `NodeInv`.

| Old | New |
|---|---|
| `(hN : w.length = 48)` in a lemma | `(hN : w.length ≤ 50)` |
| `48` meaning the length | `w.length` |
| `Rel s occ st 48` | `Rel s occ st w.length` |
| `47 - st.T` (index of the next tail letter) | `w.length - st.T - 1` (this order: it is the form in `L42.SP.tailStep_okA`) |
| `47 - st.H - st.T` (fuel) | `w.length - 1 - st.H - st.T` |
| `st.H + st.T ≤ 47` in a lemma about a node of w | `st.H + st.T + 1 ≤ w.length` |
| `(48 - st.H - st.T : Int)` | `(w.length - st.H - st.T : Int)` |
| `rw [hN, ...]` that turned `w.length` into 48 | drop `hN` from the list |
| `rw [hc.n]; show (48 : Int) - _ = _; omega` | use `Rel.hN : s.c.n.val = w.length`, then `omega` |
| `(le_refl _)` given for `48 ≤ 48` | `hN` (or `by omega`) |

Lemmas that mention no word (`sideAt`, `side_low`, `shift_loop`) get an explicit or implicit `N : Nat`.
If `omega` misses a lower bound on the length, add `have h4 : 4 ≤ w.length := hS.1.1`, or 6 from `hI.cfg.n` and `hI.rel.hN`.

### New statements
`Opts` (P/Refine/Node.lean): replace the fields `n`, `walk_hi`; the others stay.
```lean
  /-- the length (`Rel.hN` ties it to the length of the word); 6 is what the reducer proof needs -/
  n : 6 ≤ c.n.val ∧ c.n.val ≤ 50
  walk_hi : c.walk_hi.val ≤ 31
  /-- the walk search never runs before the first tail letter is placed (it would at depth 1 if `walk_hi = n - 1`) -/
  walk_hi_n : c.walk_hi.val + 2 ≤ c.n.val ∨ c.walk_hi.val < 8
```
`Campaign` (the old options): add `n48 : c.n = 48#i32`.

`AtWalk`: `len : w.length ≤ 50`, `rel : Rel s occ st w.length`, `hr1 : r1.val = (w.length - st.H - st.T : Int)`.
`NodeInv`: `rel : Rel s occ st w.length`.

Top theorem (P/WalkFinish/GapWalk.lean; the same shape in Top, Final, Finish, Finish2):
```lean
theorem campaign_misses_nothing_opts {c : u2rs.cfg.Cfg} (hc : Opts c)
    {s0 s_col : Srch} (h0 : u2rs.search.Search.new c = ok s0)
    {split : Std.I32} (hs1 : 1 ≤ split.val) (hs2 : split.val + 1 ≤ c.n.val)
    (hcol : u2rs.search.Search.collect_prefixes s0 split = ok s_col)
    {w : List Nat} (hS : Lean42.Spec.Survive w) (hN : (w.length : Int) = c.n.val) (hτ : Lean42.Spec.TauOK w)
    (hW : WordHyps c w) : ∃ v ∈ s_col.collected.val, ∀ s_w pre s_run, Worker c s_w → pre.val = v.val →
      u2rs.search.Search.run_prefix s_w pre = ok s_run → wordInOut w s_run
```
The split depth is any number from 1 to N - 1, so the theorem needs no table. For information, the preset uses 8 for N <= 34, then 9, 10, 11 for
36, 38, 40, and 12 from 42 on, and never more than N - 2.

**Why `walk_hi_n` is needed.** `AtWalk.ends` says that head and tail have a letter. At depth 1 the tail has none. The walk runs there if
`8 ≤ N - 1 ≤ walk_hi`. With rcFast (`walk_hi = N/2 + 6`) this happens for N <= 14. Without the condition `tail_node` is not provable for small N.
rcFull (`N/2 + 2`) satisfies it for every N >= 8, and N = 6 satisfies it because `walk_hi = 5 < 8`. rcFast satisfies it for N >= 16.

## 4. Which literals to leave alone
| Literal | Meaning |
|---|---|
| 52 (`w.length ≤ 52`) | bound of the L42 geometry lemmas; `by omega` from `≤ 50` |
| 56, 57, 58 | array lengths: `MAXN`, `dirs`, `pos` and the rows of `pend`, `ws`, `npend` |
| 60 | offset of `pb`, `lb` |
| 224, 226 | obligation table |
| 64, 32, 4096, 131072, 14368, 118784 | grid, origin, shift |
| 1024, `2 ^ kk`, 10 | subsets of kept obligations; `1024 * ..`, `32 * ..` also pack three 5-bit step counts |
| 31, 8 | `walk_hi` cap (5-bit counts) and `walk_lo` |
| 25, 26, 27 | cell box |
| 4 | `-alt 4` |
| `-48 - 100` in WalkFinish/TablesProof.lean (`hax3`) | a coordinate bound |
| `campaign48_covers` in PartitionCampaign.lean | an older statement, leave it |

Never use a global search and replace on 48 or 47.

## 5. Phase A: base bounds 48 -> 50 (one commit)
All edits here are weaker hypotheses or wider bounds, so the 48 proofs must still build afterwards. Make **all** edits before building: changing
Rel.lean rebuilds nearly everything (allow tens of minutes, once).

| File | Edit |
|---|---|
| Rel.lean | `n_rng : 2 ≤ .. ∧ .. ≤ 50`; `hHT : st.H + st.T ≤ 50`; comments |
| Geometry.lean `box_arith` | `N ≤ 50`, conclusion `\|x\| ≤ 25`. Checked: the same proof (`rw [abs_le] at *; omega`) works. `≤ 24` is false at N = 50 |
| Geo.lean | `geo_core`, `step_geom_ok_spec` and the lemma near line 448: `N ≤ 50`. `allowedB_of_R` already takes 25 |
| Child.lean | three `hN : N ≤ 50` |
| Cheap.lean `child_count_ok_spec` | both 48 -> 50 |
| Curt2.lean, Psi.lean | `hHT : .. ≤ 47` -> `≤ 49` (two each) |
| Update2.lean | `hHT : .. ≤ 48` -> `≤ 50` (two) |
| WalkTablesPrep/Entries.lean | `s.nt.val ≤ 48` -> `≤ 50` (lines 996, 1065) |
| Main.lean `RefinementHyps.node_cfg` | `cfg.N ≤ 50` |
| Refine/Upd2.lean | `H + T ≤ 47` -> `≤ 49` (three) |
| Refine/Rel2.lean | `st.H + st.T + 1 ≤ 48` -> `≤ 50` (lines 61, 136); in `inv_of_good` `hsum`, `hpl` -> 50 |

Expected breaks: `(le_refl _)` as the proof of `N ≤ 48` in Refine/Body.lean (`prune_true`, call of `step_geom_ok_spec`) and Refine/Tree.lean (`dfs_side`, two calls of
`count_children_L42`). Replace by `(by omega)`.

Check: `lf.py check <File> <decl> -g` for `box_arith`, `geo_core`, `child_count_ok_spec` first (they are the only ones with real arithmetic). Then
`flock .. lake build U2rs.Proofs.WalkFinish.GapWalk`. Commit when green.

## 6. Phase B: Refine and WalkFinish (in import order)
After phase A, edit in this order. For each file: edit, `lf.py file <File> -g`, fix, `lf.py verify --one <File>`, commit. A file can only be checked when the ones
before it are built. Until the end of the phase the later files do not build; that is expected, so commit as WIP.

1. **Refine/GapOK.lean** `tnode_of`: `hN : w.length ≤ 50`, `hR : Rel s occ st w.length`. Field `hn := hR.hN`.
2. **Refine/Rel2.lean** `inv_of_good`: `hN ≤ 50`, `Rel .. w.length`. `n_rng` needs `hS.1.1` for `2 ≤`.
3. **Refine/Node.lean**: `Opts`, `Campaign.n48`, `AtWalk`, `NodeInv` (section 3). The helper lemmas below are generic in N already.
4. **Refine/Step.lean** `tail_node`: convention. `hge : st1.H + st1.T + 1 ≤ w.length`. The one real change is `ends` in `hAW`:
   ```lean
   ends := hends (by
     have a : r1.val ≤ s4.c.walk_hi.val := hhi
     have b := hc4.walk_hi_n
     have e := hR4.hN
     omega)
   ```
   (`hr1` gives `r1 = w.length - H - T`; with `r1 ≥ 8` the second case is impossible, and the first gives `2 ≤ H + T`.)
5. **Refine/Enter.lean**: `pre1_accepts`, `face_accepts`, `good_ext`, `upd_head`, `tests_head`, `upd_tail`, `tests_tail`.
   The configuration `⟨48, 0, 1, 0, 1, 0, 0, false, false, false⟩` becomes `⟨w.length, 0, 1, ..⟩` with fuel `w.length - 1 - st.H - st.T`.
   In `good_ext` the last `rw [.., hG.c, ← hN]` loses `← hN`.
6. **Refine/Body.lean**: `prune_true` has no `w`: give it `{N : Nat} (hN : N ≤ 50)` and `Rel s occ st N`. Then `body_head`, `body_tail`.
   In `body_head` delete `rw [hN] at hst`. In `body_tail` delete `rw [hN, show 48 - st.T - 1 = ..] at hst`, since the letter now has the L42 form.
7. **Refine/Tree.lean**: definitions first:
   ```lean
   def sideAt (N : Nat) (occ : _root_.Array Bool) (st : L42.St) : Nat := L42.chooseSide occ N st (N - st.H - st.T)
   def letterAt (w : List Nat) (occ : _root_.Array Bool) (st : L42.St) : Nat :=
     if sideAt w.length occ st = 0 then Lean42.Spec.dir w st.H else L42.rv (Lean42.Spec.dir w (w.length - st.T - 1))
   ```
   `PathNode.step`: `st.H + st.T + 2 ≤ w.length` and `sideAt w.length`. `RepOk`, `ClosingFinds`, `dfs_level`, `dfs_finds`: `48` -> `w.length`.
   `side_01`: the final `rw [hN] at this` goes. `dfs_side`, `dfs_finds`: get `r` from `hI.rel.hN` instead of `hc.n`.
8. **Refine/StartNode.lean** `start_node`: replace `hN` by `(hN : w.length ≤ 50) (hNc : (w.length : Int) = s.c.n.val)`; in `hRel`, `hN := hNc.symm` (up to `show`).
9. **Refine/LeafOk.lean**: section 7. This and LeafNode are the only files with real proof work.
10. **Refine/LeafNode.lean**: section 7. Slow: a full check takes about 3 minutes, so use `lf.py check` per declaration.
11. **Refine/Restore.lean, TestsGw.lean**: no 48 in them; they should only need a rebuild.
12. **Refine/Top.lean**: `side_congr` takes N; `PathNode.good`, `unique`, `letter_congr`, `child_code` follow the convention
    (`have hl : 50 ≤ s_pre.code.val.length`). `collect_path`: `hk : k + 1 ≤ w.length`. `collect_finds`: `h2 : split.val + 1 ≤ s0.c.n.val` and `hNc`.
    `run_prefix_finds`: `hk : k + 1 ≤ w.length` and `hNc`; the fuel `47` becomes `w.length - 1`. `Worker.ready`: `(hN : (w.length : Int) = c.n.val)`.
    `campaign_finds`: as the top theorem, with `k := split.val.toNat`. Then the options lemmas (section 8).
13. **Refine/WalkLive.lean** `gap_facts`: `gapLen w st = w.length - st.H - st.T ∧ st.H + st.T < w.length`. Then **Refine/Final.lean**.
14. **WalkFinish/Finish.lean, Finish2.lean**: only the last theorem of each.
15. **WalkFinish/GapSite.lean** `gapLen_range`: last part `st.H + st.T + gapLen w st = w.length`. Every `have hrel' : .. := by rw [hA.len]; exact hrel` becomes `:= hrel`.
16. **WalkFinish/TablesProof.lean**: section variables `hN : w.length ≤ 50`, `hrel : Rel s occ st w.length`; both `hlen : .. = w.length`; `hrel48 := hrel`.
    Last bullet of `wc_gap`: `rw [T.c, hrel.hN]; omega` instead of the `48#i32` lines. Leave `hax3`.
17. **WalkFinish/GapWalk.lean**: in `tableHyps` `hN : w.length ≤ 50 := hA.len`, `hrel' := hrel`, `hHT48` and `negv` with 50. Then the four top theorems.
    `campaign_misses_nothing_final`, `search_misses_nothing_final` keep `w.length = 48` and get it from `Campaign.n48`; keep `12#i32` there.

## 7. The two leaf files
**The trap: `omega` and `% w.length`.** `omega` handles `% 48` but not `%` or `tmod` by a variable. Every place where `omega` used `% 48` or `.tmod 48` breaks.
Put these at the top of LeafOk.lean (all three checked in this toolchain):
```lean
theorem mod_cases {a n : Nat} (h : a < 2 * n) : (a < n ∧ a % n = a) ∨ (n ≤ a ∧ a % n = a - n) := by
  by_cases h1 : a < n
  · exact Or.inl ⟨h1, Nat.mod_eq_of_lt h1⟩
  · exact Or.inr ⟨by omega, by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]⟩
theorem tmod_small {a n : Int} (h1 : -n < a) (h2 : a < n) : a.tmod n = a := by
  rcases Int.le_total 0 a with h | h
  · exact Int.tmod_eq_of_lt h h2
  · have := Int.tmod_eq_of_lt (a := -a) (b := n) (by omega) (by omega)
    rw [Int.neg_tmod] at this; omega
theorem tmod_add {a n : Int} (h1 : 0 ≤ a) (h2 : a < n) : (a + n).tmod n = a := by
  rw [Int.tmod_eq_emod_of_nonneg (by omega), Int.add_emod_right, Int.emod_eq_of_lt h1 h2]
```
Use `Nat.mod_lt _ (by omega)` for goals `x % w.length < w.length`.

**LeafOk.lean**
- `Arr`: `n : s.c.n.val = w.length`, `dirs : ∀ j < w.length, ..`, `pos : ∀ j ≤ w.length, ..`.
- `n_usize (h : s.c.n.val = n) : (IScalar.hcast UScalarTy.Usize s.c.n).val = n` for `n : Nat`: get `r.val = s.c.n.val.toNat` as `hcast_nat` in LeafNode does, then `omega`.
- `no_back_ok`: `hA.dirs i3.val (by omega)` -> `(by rw [v3]; exact Nat.mod_lt _ (by omega))`; `rw [hN, ← v3] at h2'` -> `rw [← v3] at h2'`.
- `pos_box`: `m = w.length`; `rw [h2, ← hN]` -> `rw [h2]`.
- `pair_ok`: `(hT : T ≤ w.length)`, `% w.length`. Lines with `rw [hN ..]` lose `hN`. `hjT` comes from `mod_cases`. Replace the proof of `hkv` by (checked on an extracted copy):
  ```lean
  rw [n48] at w7 w8 wk       -- n48 : s.c.n.val = w.length
  have hjT : (j.val + T = j2.val) ∨ (j.val + T = j2.val + w.length) := by
    rcases mod_cases (show j.val + T < 2 * w.length by omega) with ⟨a, b⟩ | ⟨a, b⟩ <;> omega
  rw [tmod_small (by omega) (by omega)] at w7
  rcases hjT with h' | h'
  · rw [wk, w8, show i7.val = (T : Int) - 1 by omega, tmod_add (by omega) (by omega)]
  · rw [wk, w8, show i7.val + (w.length : Int) = (T : Int) - 1 by omega, tmod_small (by omega) (by omega)]
  ```
  It needs `hT2 : 2 ≤ T` and `hTlt : T < w.length`, which are above it. For T = 1 it is false, so do not drop `hT2`.
- Further down, `hm48 : i26.val < w.length`: from `v26` with `Nat.mod_lt`. If a later step used the value of `% 48`, use `mod_cases`.
- `axis_ok`: `(j.val + t) % 48 = j.val + t - 48 := by omega` -> `(mod_cases (by omega)).resolve_left (by omega) |>.2`.
- `full_ok_true`: `i1.val = w.length - 1`; `rw [hN] at h4` goes; `hS.2.2.1` already has `w.length - 1`.

**LeafNode.lean**
- `node_reads`: `48 - st.T + k` -> `w.length - st.T + k`; drop `hN`.
- `out_loop (hn : n.val = w.length)`; `shift_loop {N : Nat} (hn : n.val = N) (hN : N ≤ 50)`. In both: `v2 : i2.val = w.length := by rw [hcast_nat h2 (by omega)]; omega` (N in `shift_loop`).
- `leaf_finds`: `hlen : st.H + st.T + 1 = w.length`. Have `hcn : s.c.n.val = w.length := h.rel.hN` first and use it for `v3`, `n6v`, `Arr.n`, `FullNode.hn`, `shift_loop`, `out_loop`.
  The call of `Red.reducible_representative` needs `6 ≤ n6.val`: put `have h6 := hcf.n` in reach of its `omega`.
  `hPN : Pv w w.length = L42.ORG` without `← hN`.
- `closing_finds`: `hbl : st.backL.length = w.length - 1`; `hback : ∀ m < w.length - 1, .. ((st.H + w.length - 1 - m) % w.length)`, which is the form of `backL_eq`, so `hN` goes from its `rw`,
  and the final `rfl` may be unneeded. In `b0`, `b1` the argument `(by omega)` of `noU1`/`noU2` becomes `(Nat.mod_lt _ (by omega))`, and `rw [hN, ..]` loses `hN`.

If `scalar_tac` fails on `i.val < w.length`, use `have h' : i.val < i2.val := hlt; omega`.

## 8. The options are satisfiable
Keep `campaign_options` (now with `n48`) and replace the body of `campaign_options_fast` by an instance of:
```lean
theorem opts_any_n {c : u2rs.cfg.Cfg} (h : u2rs.cfg.Cfg.new = ok c) (n hi : Std.I32) (hn : 6 ≤ n.val ∧ n.val ≤ 50)
    (hh : hi.val ≤ 31) (hw : hi.val + 2 ≤ n.val ∨ hi.val < 8) :
    Opts { c with n := n, walk_hi := hi, /- the other fields as in campaign_options_fast -/ }
```
Add `example`s for (n, hi) = (48, 26), (48, 30), (50, 31), (8, 6), (6, 5). They guard against an empty theorem.

## 9. Phase C: the bridge (`research/exact/u2rs/bridge/Bridge/`)
Another agent may be adding a "no primality" version here. Agree with the coordinator who edits first.
- Join.lean `wordHyps_of_allRules`: replace `h8` by `(h8 : c.lib = true → 8 ≤ w.length)`. This is what lets n = 6 run with `-lib` off.
- `campaign_finds_allRules`: hypotheses `split`, `hs1`, `hs2`, `(hl : (w.length : Int) = c.n.val)`, `h8` as above.
- `campaign_finds_prime_knot`: `(hmin : ∀ u, KnotType P u → c.n.val ≤ u.length)`, `∃ u, KnotType P u ∧ (u.length : Int) = c.n.val`, and `h8 : c.lib = true → 8 ≤ c.n.val`.
  The case `w.length = 4` was closed by `omega` from 48; now `hc.n` gives `6 ≤ c.n.val`.
- Bound.lean: `Finished48 c t` -> `Finished c split t` (the same text with `split` and `(w.length : Int) = c.n.val`), and:
```lean
theorem lower_bound_of_campaigns (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ [])
    (H : ∀ n : Nat, 6 ≤ n → n < t.L → n % 2 = 0 → ∃ (c : u2rs.cfg.Cfg) (split : Std.I32), Opts c ∧ c.n.val = (n : Int) ∧
      (c.lib = true → 8 ≤ n) ∧ 1 ≤ split.val ∧ split.val + 1 ≤ n ∧ Finished c split t) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length
```
  It follows from `lower_bound_of_lengths`. It removes the hypothesis `hshort`. Delete `lower_bound_of_campaign48` or keep it as a corollary, whichever is shorter.
- Not in this task: letting each run have its own `Cfg`.

## 10. If something fails
| Symptom | Do |
|---|---|
| `omega` fails and the goal has `% w.length`, `.tmod` | section 7 lemmas; never `interval_cases w.length` |
| `omega` fails, counterexample with small `w.length` | add `hS.1.1` or `Opts.n`; if it is still possible for a real node, stop and report |
| `rw [hN]`: motive or pattern error | `hN` is now `≤`; delete it from the list |
| two forms `w.length - 1 - st.T` and `w.length - st.T - 1` | `rw [show .. = .. by omega]` once at the boundary; keep the second form for letters |
| `decide` fails on a goal with `w.length` or `c.n` | the old proof evaluated 48; use `omega` with `Rel.hN` |
| `rfl` fails after `rw [hcf.n]` | same: `Rel.hN` and `omega` |
| time-out or memory blow-up in LeafNode | `lf.py isolate Refine/LeafNode <decl>`; do not raise `maxHeartbeats` first |
| a base lemma in phase A fails at 50 | report the exact goal. I expect none: the box is 25 and coordinates are at most 25 at N = 50 |

If you must weaken a statement in a way not listed here, stop and report first.

## 11. Done means
1. `lake build U2rs` and `cd ../bridge && lake build` succeed, with no `sorry` (`lf.py health`).
2. `#print axioms` of `campaign_misses_nothing_opts` and `lower_bound_of_campaigns` shows only `propext`, `Classical.choice`, `Quot.sound`.
3. The statements are those of sections 3 and 9, and the five `example`s of section 8 check.
4. `grep -nE "\b(47|48)\b"` on P/Refine and P/WalkFinish shows only: comments, the `Campaign`/`_final` theorems, the options examples, and `-48 - 100`.
5. P/Refine/PROGRESS.md and PROOF_STATUS.md say "every length from 6 to 50" with the `walk_hi_n` condition; pushed on `claude/uproof-anyN`. Report the final statements verbatim.

Expected size: 300 to 500 changed lines, of which about 60 are real proof changes (LeafOk, LeafNode, `tail_node`).
