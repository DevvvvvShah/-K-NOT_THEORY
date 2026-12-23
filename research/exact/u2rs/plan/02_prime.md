# Components 2 and 3: `-prime -stair -plane4` (with `-face`, `-aotc`, `-aotp`) in the top theorem

For the implementing agent. Read `/tmp/claude-0/s/007451722107/scratchpad/uproof_brief.md` first (locks, commits, no `sorry` at the end).
`P/` = `research/exact/u2rs/lean/U2rs/Proofs/`. Line numbers are of ship-fast 751a3dee.

Two skeleton files come with this plan. **Every statement in them elaborates against the current build** (checked), with `sorry` for the open proofs:
- `02_skeleton_Undo.lean` -> `P/Plane/Undo.lean`
- `02_skeleton_NodeInv.lean` -> `P/Plane/NodeInv.lean`

## 1. What is missing
`Opts` pins `prime = false`, `plane4 = false`. The facts about the kernel functions are proved in P/Plane and P/Travel. Two things are open:
- **Restore (R):** every returned subtree, also one that has nothing to do with `w`, gives the plane fields back. The search needs this between siblings.
- **Soundness (S):** at a node of `w` the bookkeeping is true of `w`, so no test cuts it.

The plane fields are `crs, cmn, cmx, cdef, badl, runm`. `nlo, nhi, zr4` are saved by `step_push` and restored by `step_pop`.

**Do not follow the older note in Refine/PROGRESS.md that puts `Book` into `kept_sound`.** R needs no invariant: `step_prime_out` undoes exactly what `step_prime_in` did, from any
state, because both runs returned `ok`. R is proved by inverting `ok` runs.

## 2. What can run now, and what must wait
The any-N agent (`01_any_N.md`, branch `claude/uproof-anyN`) edits Rel, Geo, Child, Main, .., most of Refine, WalkFinish and the bridge.

| Phase | Files | When |
|---|---|---|
| 1 | new `P/Plane/Undo.lean` | now |
| 2 | `P/Refine/Restore.lean`, `P/Refine/TestsGw.lean` | now (any-N does not edit them) |
| 3 | new `P/Plane/NodeInv.lean` | now |
| 4 | `Node, Step, Enter, Body, LeafNode, StartNode, Tree, Top` | **after** any-N is merged into ship-fast |
| 5 | bridge | after any-N, and after the coordinator says who holds the bridge |

Work in your own worktree and branch `claude/uproof-prime` from ship-fast:
`git -C /home/user/chai314/wt-ship worktree add /home/user/chai314/wt-u-prime -b claude/uproof-prime claude/ship-fast`, then copy `lean/.lake` (about 1 GB) and `lean44/ci/.lake`
from wt-ship. Do not edit any file of phase 4 before the merge, not even `Node.lean`. New statements use `w.length`, which fits both versions
(today `w.length = 48`).

## 3. Phase 1: `P/Plane/Undo.lean`
Order (all statements are in the skeleton; those marked * are already proved there):

| Lemma | Says | How |
|---|---|---|
| `plane_undo_inv` | the exact result of `plane_undo` | unfold; `ok_bind_inv`, `arr_index_inv`, `arr_update_inv`, `isub_inv`; `index_mut`: `index_mut_eq` (Plane/Stair.lean) after the index is known |
| `plane_step_inv` | the exact result of `plane_step`; the saved values are the old ones | same; four branches (`c2 < smn`, `c2 > smx`). In a branch that does not write `cmn`, take `lo` = the old entry; setting an array entry to itself is `arr_ext_bang` + `arr_get_set` |
| `stair_step_inv` | the facts that `stair_undo_spec` asks for | the main work, see below |
| `stair_undo_of_step` * | undo after step | from `stair_undo_spec` |
| `plane_undo_of_step` * | undo after step | from the two inversions |
| `prime_in_inv` | **the result of the file** | partly done; the rest: split on `stair`, then on the cut; each undo by the two * lemmas |
| `prime_out_frame`, `plane_undo_frame` * | `step_prime_out` writes only plane fields | `loop_ok_inv` on `stair_undo_loop` |
| `face_frame_any` | `step_face` writes only `nlo, nhi, cdef`, and `cdef` only if it reports a change | as `Refine.face_frame` in Step.lean, two copies (`face`, `plane4`); the recompute loops return only an array |
| `restore_put` * | `DfsRestore` through the plane fields | |
| `leaf_plane` | `leaf` keeps the plane fields | copy the proof of `Main.leaf_keeps` |
| `closing_keeps` | `closing` restores everything, prime on or off | as `Sat.closing_restore_noprime` and `Restore.closing_gw`; with prime, `plane_undo_of_step` after `leaf` (use `leaf_keeps`, `leaf_plane`) |

**`stair_step_inv`.** Loop 0 copies `runm[sd]` and `cdef`; `stair_loop0_spec` is unconditional once `sd < 2`. Then `runm[sd][a] := 0`. Loop 1: use `Main.loop_ok_inv` with this invariant at axis k
(`rn, bdl, cdf, lev` are the loop variables):
- `rn[sd'] = s.runm[sd']` for `sd' ≠ sd`; `cdf[a] = s.cdef[a]`;
- `lev[j] = -1` for `j ≥ k`; `-1 ≤ lev[j] < 64` for all j;
- `bdl[j][i] = badN s j i + (if i = lev[j] then 1 else 0)`.

The level index comes from a cast `i32 -> usize`. `Push.hcast_idx_inv` turns "the array access succeeded" into `0 ≤ c < 64`. Call the loop's `owed` result `_`: its value does not matter.
You do not need `StairB`, `BookC` or any bound.

Checks: `lf.py check Plane/Undo <lemma> -g`; at the end `lf.py verify --one`. Then `U2rs.lean` gets the import.

## 4. Phase 2: Restore.lean and TestsGw.lean without `hc.prime`
After this phase neither file uses `Opts.prime` or `Opts.plane4`, although `Opts` still pins them.

1. **TestsGw `tests_any`**: use `face_frame_any`. `sC` also gets `cdef := cdef`, and the conclusion gets `(fchg = false → cdef = s.cdef)`. `tests_gw` only needs its pattern adjusted.
2. **Restore `Core`**: add `crs, cmn, cmx, badl, runm` to the tuple. `core_cl`, `aotK`, `tail_frame` should go through as they are (the `H` relations of the generated files keep these fields).
3. **Restore `tests_frame`**: `sC` differs from `s` in `cdef`, so start with `cC : Core { s with cdef := cdef } sC := by rw [eC]; rfl` and state `fin` with
   `Core { s with cdef := cdef } s'`. The field `cdef` of `TestsFrame` is then `fun h _ => by rw [a15, hcd h, hz]` (up to names). Add `PlaneKeep s s'` to the conclusion.
4. **`closing_gw`** goes; use `closing_keeps`.
5. **`Kept`**: new field `plane : U2rs.Plane.PlaneKeep s s'`; adjust `refl`, `trans`.
6. **`kept_sound`, step_body case**:
   - `obtain ⟨hPO, hcut, hout⟩ := prime_in_inv hpin`. If `pv.ok = false`: `hcut` gives the state `s`, so `Kept.refl`.
   - Otherwise `s1 := { s0 with st := st_n }`. `NodeOk s1` by `NodeOk.congr`, each equality from `hPO`. The rest of the proof runs from `s1` as today and gives `DfsRestore s1 s5`.
   - `PlaneKeep s1 s5`: push (`PushFrame`), tests (step 3), subtree (`Kept.plane`), pop (`PopFrame`).
   - `SameStair s0 s5` from this and `hR15.cdef`. Then `hout s5 s' _ _ hok` gives `s' = putPlane s s5`, and `restore_put hPO` gives `DfsRestore s s'`. `PlaneKeep s s'` is `rfl` for each field.
   - dfs case with `r = 1`: `closing_keeps`.

The truth of this rests on the order in Rust: `step_push` saves `cdef` **after** `step_prime_in`; `step_pop` puts it back only if `fchg` or `zr4` changed; then `step_prime_out` restores the value from before.
`TestsFrame.cdef` covers the case where nothing changed. If a goal asks for `cdef` in that case, look there first.

Leave `TreeFacts` (Tree.lean) alone for now. `treeFacts` still checks, since `Kept` only got stronger.
Check: `lake build U2rs.Proofs.WalkFinish.GapWalk`. **Commit and push here: R is complete and can be merged by itself.**

## 5. Phase 3: `P/Plane/NodeInv.lean`
Replace the local copy of `PlaneOnly` by `import U2rs.Proofs.Plane.Undo`. Definitions: `PrimeWord w` (word hypotheses), `PlaneInv w s H T` (`Book`, `StairB`, `StairW`, `Rep`), and
`PlaneAt w s H T`: with prime off `cdef ≤ 0`, with prime on `PlaneInv`. `PlaneAt` will replace `NodeInv.cdef0`, so the proofs in Refine need no case split on prime.

| Lemma | Use |
|---|---|
| `chainOf_head`, `chainOf_tail` | `List.range_succ` / `List.range_succ_eq_map`, `Gw`, `Nat.mod_eq_of_lt` |
| `shows_of_rel` | `Face.faceNode_of_rel` or the proof of `chain_of_rel`; `axC_pk` |
| `faceRng_of_rel` | positions from `Rel`; levels within 25 from `vtx_VB` |
| `planeInv_congr`, `planeAt_congr` | `chainS` reads `pb` only on -T .. H; all else is a listed field |
| `cdef_le` | `Book.cdef`, `owedP_le`; `gq w H T q` is `countAxis q (gapL w H T)`; the requirement from `owed_req` |
| `planeState_of_inv` | the adapter between P/Plane and P/Travel. `hreq` from `owed_req` after showing `Travel.req s q p mn mx = reqB s.c.stair s.zr4.val q (badF s q) mn mx p` (split all ifs). `hcr` from `BookC.cr` and `crossL_range`. Do **not** go through `planeState_of_rules` |
| `planeInv_face` | `face_sound`; `z ≥ 0` from `Survive` (`LexPos`); `badl`, `runm` unchanged for `StairB`, `StairW` |
| `planeInv_step` | `prime_sound_stair` gives `ok = true` and `StairW`; `prime_in_stair_spec` gives `Book`, `StairB`; then `chainS_head` / `chainS_tail` for the push, `chainOf_head` / `chainOf_tail` for `hext` |
| `start_plane` | as `start_loop_spec` in StartNode.lean, other components of the loop; `runm`, `zr4` are set after the loop |
| `planeInv_root` | `book_root`, `stairW_root`, `start_plane`; `Reach` is empty at 1000 / -1000 |
| `planeAt_cdef`, `planeAt_step`, `planeAt_face` | case split on prime. Off: `cdef` unchanged; `Face.step_face_spec` for the face test (`Refine.face_accepts` has the proof) |

Traps:
- At the tail Rust uses the mirrored letter: `d = rev (letter of w)`. `prime_sound_stair` has it as `dir w (w.length - T0 - 1) = rev d`, and so does `hstep`.
- `r`: in `step_prime_in` it is the number of letters missing **before** the step; `step_face` gets the same `r` after the push. So `hr` differs by one between `planeAt_step` and `planeAt_face`. Both are right in the skeleton.
- `Mid from_` needs `4096 ≤ from_`: vertices have `z ≥ 0`, so the cell is at least 12288.
- `prime_in_stair_spec` and `prime_sound_stair` are total specs (`⦃ ⦄`). Turn them into facts about `hin` by `rw [hin, WP.spec_ok] at hs`.
- `PlaneInv` says nothing of the closed chain. The state inside `closing` is not a node.

Check: `lf.py verify --one Plane/NodeInv`; commit; push.

## 6. Phase 4: wiring (after the any-N merge)
Merge ship-fast into your branch first. Order of files:

1. **Node.lean**
   - `Opts`: delete `prime`, `plane4`; add `stair : c.prime = true → c.stair = true` and `plane4 : c.plane4 = c.prime`.
     `Campaign`: add `prime : c.prime = false`.
   - `WordHyps`: add `prime : c.prime = true → U2rs.Plane.PrimeWord w`.
   - **Split `NodeInv`**: `structure NodeCore` = all fields except `cdef0`; `structure NodeInv extends NodeCore w s occ st` with `plane : U2rs.Plane.PlaneAt w s st.H st.T`.
     Reason: after `step_prime_in`, and inside `closing`, the state is a node except for the plane fields. Add
     `theorem NodeCore.planeOnly (h : NodeCore w s occ st) (e : PlaneOnly s s1) : NodeCore w s1 occ st`.
2. **Step.lean**
   - `face_frame` goes. `tests_inv` becomes generic in what the face test establishes:
     ```lean
     theorem tests_inv {Q : Srch → Prop} (hQ : ∀ y g z, Q y → Q { y with gw := g, st := z })
         (hface : ∀ x, u2rs.search.Search.step_face s side r = ok x → x.1.1 = true ∧ Q x.2)
         (hpre : ∀ s1 : Srch, s1 = { s with nlo := s1.nlo, nhi := s1.nhi, cdef := s1.cdef, gw := s1.gw, st := s1.st } → Q s1 →
           ∀ i n b1, i.val = T → n = s1.npend.val[i.val]! → u2rs.search.Search.pre1_ok s1 i n = ok b1 → b1 = true) .. :
         ∃ nlo nhi cdef q o l u x, ∃ r1 : Std.I32, r1.val = r.val - 1 ∧ Q { s with nlo := nlo, nhi := nhi, cdef := cdef, .. } ∧ (update2 .. = ok (b, s'))
     ```
     Use it with `Q := fun y => PlaneAt w y st1.H st1.T`.
   - `tail_node`: hypothesis `hcd2` becomes `PlaneAt w s2 st1.H st1.T`. `hcdef` from `planeAt_cdef`, `hplane` from `planeState_of_inv`; the chain equality from `Plane.chain_of_rel`.
     In `mk`, `plane` by `planeAt_congr` (`update2` writes no plane field while tau is off; `he` says so).
3. **Enter.lean**
   - `face_accepts` -> `planeAt_face`.
   - `pre1_accepts`: `hcd` becomes `∀ q < 3, (s1.cdef.val[q]!).val ≤ gq w st1.H st1.T q`, about `s1` (the state after the face test), and `e1` lists `cdef`.
   - `upd_head/tail`, `tests_head/tail`: parent `hI : NodeCore ..`; replace the `cdef ≤ 0` hypotheses by `PlaneAt` of the pushed state, a new hypothesis of `tests_head/tail`.
4. **Body.lean**: `prime_in_off` -> `planeAt_step` (gives `pv.ok = true`, `PlaneOnly s s1`, and `PlaneAt` after the push). Call `tests_head` with `hI.toNodeCore.planeOnly _`.
   `body_rest`: `prime_out_out` -> `prime_out_frame`.
5. **Tree.lean**: `TreeFacts.body`, `from_`, `dfs` also conclude `PlaneKeep s s'`; `NodeInv.restore` takes it and proves `plane` by `planeAt_congr` (`cdef, nlo, nhi, zr4, c, nh, nt, pb_old` are in `DfsRestore`).
   Then `treeFacts` in Restore.lean.
6. **StartNode.lean**: `plane` by `planeInv_root` and `start_plane`.
7. **LeafNode.lean**: `node_reads`, `leaf_finds` take `NodeCore`. In `closing_finds`, prime case: `plane_step` ran and returned `s1`; `Plane.closing_step` says the sum of `cdef` is 0, so the cut is not taken;
   `plane_step_inv` gives `PlaneOnly s s1`, so `leaf_finds` applies to `s1` through `NodeCore.planeOnly`; the final `plane_undo` keeps `out` (`plane_undo_frame`).
8. **Top.lean**: `NodeInv.flags`; the options lemmas. Add one instance with rcFull's flags except tau (`prime, stair, plane4, face, aotc, aotp` on).
9. WalkFinish: only rebuild. The walk proof does not read the plane fields.

Then phase 5, two lines in Bridge/Join.lean: `WordHyps.prime` from `planeOK_of_allRules`, `outerRulesP_of_allRules`, `plane4OK_of_allRules` (all exist in Copies.lean).

## 7. If something fails
| Symptom | Do |
|---|---|
| `plane_step_inv`: four copies of one goal | prove a lemma for "an array with entry a set to its old value is the array", then `refine ⟨.., rfl⟩` per branch |
| terms with 48 state fields make `simp` or `omega` slow | `generalize` the state fields, or `clear` the unfolded hypothesis; compare `restore_put` in the skeleton |
| `motive is not type correct` when rewriting with `PlaneOnly` | the equation is recursive (`s1` on both sides): generalise the six fields of `s1`, then `subst`, as in `restore_put` |
| `planeInv_step` needs a fact on `nlo`/`nhi` | they are unchanged by `step_prime_in`; `Reach_frame` |
| a goal asks for `cdef ≤ gq` of the state before the face test | wrong state: `pre1` runs after `step_face` |
| a needed statement looks false | stop and report. I found none that is false; the likeliest place is an off-by-one in `r` |

## 8. Definition of done
- **Phases 1 to 3** (mergeable now): both new files without `sorry`; Restore.lean and TestsGw.lean do not mention `Opts.prime`, `Opts.plane4`, `prime_in_off`, `prime_out_out`, `closing_restore_noprime`;
  `lake build U2rs.Proofs.WalkFinish.GapWalk` and `U2rs.Proofs.Plane.NodeInv` pass.
- **Phase 4**: `Opts` as in section 6; `campaign_misses_nothing_opts` keeps its statement; the old corollaries (`_final`, `campaign_options_fast`) still check; the new options instance checks.
- `#print axioms campaign_misses_nothing_opts`: only `propext`, `Classical.choice`, `Quot.sound`. `lake build U2rs` and the bridge build.
- Refine/PROGRESS.md and PROOF_STATUS.md: prime, stair, plane4, face, aotc, aotp covered; tau is what is left for rcFull and rcFast. Remove the old "Next concrete lemma for prime" section.
- Report: the final `Opts`, `WordHyps`, `NodeInv` text, and anything proved differently from this plan.

Size (rough): Undo 350 to 500 lines, Restore/TestsGw 100 to 150 changed, NodeInv 450 to 650, phase 4 250 to 400 changed.

## 9. For the tau component later (do not do it here)
`PlaneKeep` will also need "rows 0 .. H+T of `tst` are kept", and `PreOk` the invariant `zr4 ≠ 0 → tst[H+T] ≠ -1`; without it `tests_frame` is false once tau is on. `Rep` already carries the `zr4` fact, so `PlaneInv` will not change.
