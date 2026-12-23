# Component 4: `-tau 1` (`tauz`, `tauax`, the tau leaf test) in the top theorem

For the implementing agent. Read `/tmp/claude-0/s/007451722107/scratchpad/uproof_brief.md` first. `P/` = `research/exact/u2rs/lean/U2rs/Proofs/`.
Scope (SPEC.md): `tau = 1`, `tauz = tauax = true`, `prime = stair = true`. There is no `tau = 0` case in the final statement.

Skeletons, checked against the current build (every statement elaborates, `sorry` where open):
- `03_skeleton_Frame.lean` -> `P/Tau/Frame.lean`
- `03_skeleton_Ray.lean` -> `P/Tau/Ray.lean` (import Frame and delete the second copy of `tauPut`)

## 1. What the rule does and what is proved
`update2` calls `upd_tau` between `upd_crank` and `upd_lib`. `tst[t]` says whether the comparison of the word with its x-mirror is decided (-1 = not yet). When it is decided with "larger", the polygon must have a vertex
further out on the ray y = z = 0. The rule then adds an obligation with all free cells of the ray (`rayidx` = its index), and with `tauz`, `stair` sets `zr4 = 1` (plane z = 1/2 needs four crossings), raises `nhi[2]` to 1 and recomputes `cdef[2]`.
At the leaf, `tau_leaf_cut` drops the word if its mirror is smaller.

Done in P/Tau: `tau_dec_spec`, `upd_tau_spec` (does not cut `w`; describes the new obligation and the plane fields), `tau_leaf_cut_spec`.
`P/Tau/Aot.lean` and `P/Tau/Pop.lean` are not needed: `Travel.aot_ok_full_spec` already allows a ray obligation (`PreOK.ray`), and `Push.pop_inv` covers `step_pop`. Do not wire them.

## 2. What can run when
| Phase | Work | Needs |
|---|---|---|
| 1 | `Tau/Frame.lean`, `Tau/Ray.lean`, `Tau/Node.lean` (new files, and a folder nobody else edits) | nothing; can start now |
| 2 | adapter between the plane invariant and `ZrHyp` | prime phases 1-3 merged (`Plane/NodeInv.lean`) |
| 3 | restore side: Restore, TestsGw, Tree, `Main.InScope` | any-N **and** prime phases 1-3 merged, source switch done, prime phase 4 done |
| 4 | soundness side: Upd2, Node, Step, Enter, Body, StartNode, LeafNode, Top | the same |

After any-N alone nothing more opens up: the files of phases 3 and 4 are then taken by prime phase 4. Any-N changes only bounds in the files that phase 1 imports.
In phase 1 import only Refine/OblKeep, Refine/GapOK, Refine/Upd2 and P/Tau, P/Plane, as the skeletons do.
If the source switch (SPEC_PLAN.md, W5) comes in between, P/Tau is part of it: `Stats` gets a field `kh`, which `Tau/Upd.lean` spells out in its loop statements.

## 3. Phase 1
### `Tau/Frame.lean`: any state, no word
| Lemma | How |
|---|---|
| `leaf_keeps_any` | **proved in the skeleton.** Holds for every tau and also gives the plane fields and `tst`. It replaces `Main.leaf_keeps`. Tell the coordinator: the prime agent can use it for `leaf_plane` |
| `tau_dec_frame` | `tau_dec` returns the input with `tk` changed. Use the method of `leaf_keeps_any`: a closure predicate `G` with `gbind`, `gite`, then `repeat' first`. The loops return values, not states |
| `upd_tau_frame` | the same method, or by hand with `ok_bind_inv`. Each exit is one of: undecided (`tst[t]` copied), decided and nothing added (`tst[t] = 0`), ray added. `ht : tau = 1` removes the outermost `if`. Row `t - 1` is read, so `1 ≤ t` follows from the subtraction that succeeded |
| `upd_tau_obl` | as `crank_obl`, `lib_obl` (Refine/OblKeep.lean): writes only entry `nobs` of `obs` and row `t` of `pend` |
| `tstAt_step` | proved in the skeleton from `upd_tau_frame` |

**Why `TstAt` exists.** `step_pop` restores `cdef` only if the face test changed something or `zr4` changed. If the rule fired when `zr4` was already 1, `cdef[2]` would be recomputed and not restored. This cannot happen, because `zr4 ≠ 0` implies `tst ≠ -1`.
Without this invariant `tests_frame` is false.

### `Tau/Node.lean`: the spec for runs that return
`upd_tau_spec` is a total statement and needs `nn < 224`, `nobs < obs.length`, and bounds on two counters. The search does not know these. Turn it into `upd_tau_pspec` (statement in the Ray skeleton), and keep the old name only if something uses it.
- Work in place: `PSpec` (P/PSpec.lean) instead of `⦃ ⦄`. Use `PSpec.bind_spec` where the old proof has a spec, `PSpec.bind` where it had `step` on something that can fail.
- What can fail: `taudec + 1`, `tauob + 1` (values not needed), `index_mut` of `obs` at `nobs` (success gives `nobs < 224`), `index_mut` of the row at `nn` (gives `nn < 224`), `nn + 1`, `nobs + 1`.
- The mathematics of the proof does not change.

### `Tau/Ray.lean`
| Lemma | How |
|---|---|
| `up_of_plane4` | if all z are 0, apply `Plane4OK` with `A = 2, a = 0, i = 0, j = w.length - 1`: the arc is flat, its ends are neighbours (`l1 = 1`), so it needs `5 ≤ w.length - 1`; the conclusion gives a vertex with z < 0, against `LexPos` |
| `RayOk`, `RayOk.mono`, `rayOk_added` | defined and proved |
| `gapOK_ray` | copy `Refine.gapOK`; only the `ray` clause differs. There the obligation has a site that is a vertex `Pv w p` of the closed gap. `RayOk.line` gives y = z = 0 for it and `RayOk.c1` gives `c1[1] = c1[2] = 0`, so the level is that of `p` |
| `upd_tau_pspec` | above |
| `upd2Rest_tau` | copy `Refine.upd2Rest`. After the crank part, `FaceNode`, `TauNode` and `ZrHyp` carry over from `s` (no field they read has changed). Then `upd_tau_pspec`: in the case `Quiet` the lists stay; in the case `Added` use `pendRel_gap` with one new entry (`RayOb.new` is a `NewOb`). Then the `-lib` part as before, with `RayOk.mono` |

The frame in `upd2Rest_tau` is `Update2Frame (tauPut s s5) s5 t`, not `Update2Frame s s5 t`: `Update2Frame` says that `cdef`, `zr4`, `rayidx`, `nhi` are unchanged, which is false when the ray is added. `tauPut s s5` is the parent state with exactly
those fields taken from `s5`. This keeps `Update2Frame` and all lemmas about it as they are.

Checks: `lf.py check` per lemma, `lf.py verify --one` per file; the files join `U2rs.lean`. Phase 1 can be merged by itself.

## 4. Phase 2: plane invariant and `ZrHyp`
In `Tau/Plane.lean`, importing `Plane/NodeInv.lean`. Not checked against a build, since that file does not exist yet:
```lean
theorem zrHyp_of_inv (hw : PrimeWord w) (h6 : 6 ≤ w.length) (h : PlaneInv w s H T)
    (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : ZrHyp s w H T
theorem inv_of_zrHyp (h : PlaneInv w s H T) (z : ZrHyp s' w H T) (e : s'.pb = s.pb ∧ s'.nh = s.nh ∧ s'.nt = s.nt ∧
    s'.runm = s.runm ∧ s'.badl = s.badl) (hc : ∀ a, a < 3 → chainS s a = chainOf w a H T) : PlaneInv w s' H T
```
First: `up` from `up_of_plane4`, `rep` and `book` from the invariant, rewriting `chainS` to `chainOf`. Second: `book` and `rep` from `z`; `StairB`, `StairW` read only `runm`, `badl`.

## 5. Phase 3: restore side
1. `Main.lean`: `InScope` demanded `tau = 0`; only the leaf used it. With `leaf_keeps_any` nothing needs it. Set `def InScope (_ : u2rs.cfg.Cfg) : Prop := True`; `Sat.closing_restore_noprime` gets its own hypothesis or is deleted if unused.
2. `closing_keeps` (Plane/Undo.lean): drop `htau`, use `leaf_keeps_any`; it also gives `tst`.
3. `Restore.PreOk`: new field `tst : TstAt s (s.nh.val + s.nt.val).toNat`. `Restore.Kept`: new field `tst : ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!`.
4. `tests_frame`: replace `upd_tau_off` by `upd_tau_frame` and `upd_tau_obl`.
   - `Core` holds from the state after `upd_tau` on, relative to the parent with `tauPut` applied (the same device as for `cdef` in the prime work).
   - Input: `TstAt s (t - 1)` for the pushed state (`step_push` changes neither `zr4` nor `tst`, and `t` is the new depth).
   - New conclusions: rows of `tst` other than `t` are kept; if the result is `true`, then `TstAt s' t`. The `cdef` clause of `TestsFrame` comes from `tstAt_step`.
5. `TestsGw`: `upd_tau_frame` shows that `gw` is kept.
6. `kept_sound`: `PreOk` of the child is needed only where the subtree is run, so take `TstAt` from the case "tests returned true". When the tests cut, there is no subtree.
7. `TreeFacts`: each field takes `TstAt` as a hypothesis and gives the `tst` rows.

## 6. Phase 4: soundness side
1. `Node.lean`
   - `Opts`: `tau : c.tau = 1#i32`, `tauz : c.tauz = true`, `tauax : c.tauax = true`, and now `prime : c.prime = true`, `stair`, `plane4` true. (`tau = 1` with `stair` but without `prime` is not provable with our invariants and not in the scope.)
   - `NodeCore`: `ray : rayidx = -1` becomes `ray : RayOk s`; new field `tst : TstAt s (st.H + st.T)`.
   - `AtWalk`: delete `ray`. Its field `pend` has the type `Aot.PendRel`, which contains `no_ray`. Define a structure with the same fields without `no_ray` and use it there and in `aot_pendRel`. The walk proofs read only the other fields (checked: WalkLive.lean, GapSite.lean).
     The kernel's walk reads `rayidx` only for counters.
   - `Campaign` and the `_final` theorems have `tau = 0` and prime off: delete them.
2. `Upd2.lean`: `upd2Mid_head_pre`, `upd2Mid_tail_pre` take the hypotheses of `upd2Rest_tau` in place of `htau` and pass its conclusion on.
3. `Enter.lean`: `upd_head`, `upd_tail` need `hτ : TauOK w` (`body_head` has it). Build `TauNode` for the pushed state from `faceNode_of_rel` and the values of `hd`, `tl`. Call `tail_node` with `s2 := tauPut sC s5`:
   `Rel`, `LaOk`, `FaOk`, lengths and options do not read the tau fields; `PlaneAt` comes from `inv_of_zrHyp`.
4. `Step.lean`, `tail_node`: `hray` becomes `RayOk s4`; `gapOK` -> `gapOK_ray`. In `mk` the fields `ray`, `tst`. `pre1_accepts` likewise (the parent's ray, before `update2`).
5. `StartNode.lean`: `rayidx = -1`, `zr4 = 0`, so `RayOk` and `TstAt` are immediate.
6. `Tree.lean`, `NodeInv.restore`: `RayOk` by `mono` (`obs_old`, `nobs`, `rayidx` are in `DfsRestore`); `tst` from the kept row.
7. `LeafNode.lean`, `leaf_finds`: the tests are `cyc_ok`, `lib_leaf_ok`, then `tau_leaf_cut` if `tauleaf`. `tau_leaf_cut_spec` with `LeafData` from `Arr`; for `tauleaf = false` the branch is skipped. The two branches have their own copies of the output loops
   (`leaf_loop4 ..`, `leaf_loop7 ..`); show the copies equal by `rfl`, as for `crank_loop3_eq` in OblKeep.lean.
8. `Top.lean`: the options instance is now exactly rcFast. Add `example`s for N = 48, 50.

## 7. Traps
- `r1` in `upd_tau` is the number of letters missing after the step: `w.length - H - T` with the new H, T.
- `tst` has 58 rows and is an array, not a `Vec`.
- `nhi[2]` changes in `upd_tau` but `step_pop` always restores it; do not try to keep it in `Core`.
- An old ray obligation stays in `obs` after it is satisfied; `rayidx` still points to it. `RayOk` speaks about the table entry, not about the pending list, on purpose.
- On the path of `w` no fact about `tst` is needed for soundness; `TstAt` is there only for the subtrees.
- Bounds: `w.length ≤ 50` in P/Tau becomes 52 later (SPEC_PLAN.md, W7). The ray loops run to x = 27 and vertices have |x| ≤ 25 also at 52, so nothing else changes.
- A frame proof by `split at hok` on `leaf` does not work (tried: no progress, or minutes of run time). Use the closure method of `leaf_keeps_any`, which takes seconds.

## 8. Done means
- **Phase 1**: three files without `sorry`; `lake build U2rs` passes.
- **Phases 3 and 4**: `campaign_misses_nothing_opts` holds for `Opts` with every rule of rcFast on; nothing in Refine mentions `upd_tau_off`, `rayidx.val = -1` as an invariant, or `tau = 0`.
- `#print axioms`: only `propext`, `Classical.choice`, `Quot.sound`. The bridge builds; it needs no new word hypothesis (`TauOK` was already one, `up_of_plane4` uses `PrimeWord`).
- PROGRESS.md and PROOF_STATUS.md updated. Report the final `Opts` and top statement verbatim.

Size (rough): phase 1 500 to 750 lines, phase 2 60 to 100, phase 3 150 to 250 changed, phase 4 300 to 450 changed.
