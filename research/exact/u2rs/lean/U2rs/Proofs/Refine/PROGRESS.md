# Wiring the rcFast options into the top theorem (branch claude/uproof-wire)

Top theorem: `U2rs.Refine.campaign_misses_nothing_opts` (also `search_misses_nothing_opts`), WalkFinish/GapWalk.lean.
Hypotheses: `Opts c` (Refine/Node.lean), `WordHyps c w`, `Survive w`, `(w.length : Int) = c.n.val`, `TauOK w`, any split from 1 to n-1; runs that return.
Every length from 6 to 52, with `Opts.walk_hi_n`: `walk_hi + 2 <= n` or `walk_hi < 8` (see ../../../../PROOF_STATUS.md).
`Opts` requires tau = 1, tauz, tauax, prime, stair and plane4 (item E); `Campaign` and the `_final` theorems are gone.
Axioms: propext, Classical.choice, Quot.sound.
Source: `u2rs/src` of `a5a24329`; the Rust cell box equals `L42.allowedB`.

## Covered
| option | word hypothesis (`WordHyps`) | from `AllRules w` |
|---|---|---|
| -cycleaf | `FaceWord w` | CrankOK, FaceArcG clause, Survive |
| -reduce (any -bfs) | `IsPolygon w`, `Irred w` | yes |
| -face | `FaceWord w` | as above |
| -gwk K <= 10, any -gwsel | none | |
| -walk 8 hi, hi <= 32 (rcFull N48: 26; rcFast N50: 31; bound of `WalkDfs.gwalk3_not_dead`) | none | |
| -tour, -hk K <= 8, -hkw | none | |
| -pre1, -ax1d | none | |
| -aotc, -aotp | none | |
| -tau 1, -tauz, -tauax (required) | `TauOK w` (a hypothesis of the top theorem) | yes |
| -prime, together with -stair and -plane4 = -prime | `Plane.PrimeWord w` (Survive, PlaneOK, OuterRulesP, Plane4OK) | yes (bridge/Join.lean) |

`Opts` with all of these and the tau rule on is met: `opts_any_n` (Refine/Top.lean).
`FaceArcG`, `CrankOK` in Proofs/Face/Base.lean are copies of the MathPath definitions; no Lean theorem links them to
`rcFast_survivor`, because this Lake project does not build L42.MathPath.

## -lib and -crank (branch claude/uproof-wire2, done; `lake build U2rs` passes)
`Opts` no longer pins `crank`, `lib`; `campaign_options_fast` switches both on.

| option | word hypothesis (`WordHyps`) |
|---|---|
| -crank | `FaceWord w` |
| -lib (update and leaf test) | `Lib.LibWord w` (Survive, some `KnotClass T` with `T w`, `Irred w`, 8 <= length <= 52) |

As before, no Lean theorem links these hypotheses to `rcFast_survivor` (`L42.MathPath` is not built here).

How it works (for new obligations):
- Full tables are handled by partial correctness (`PSpec`, Proofs/PSpec.lean): a push at `nobs = 224` or at entry
  224 of a row fails, so runs that return need no room hypothesis.  `NodeInv.nobs, npend <= 224`.
- `Upd2Tau.upd2Mid_head_pre/tail_pre`: a run of `update2`'s middle gives `upd2Tail0 s5 .. = ok r` with the pending
  list `P2 ++ Q`, every entry of `Q` a one-site list in the gap (`pendRel_gap`).
- `Enter.good_ext`: the child node with `pend ++ Q` is still a node of `w` and passes `fine` and `aotOk`.  So
  `upd_head/tail`, `tests_head/tail` conclude `∃ st1x` with the same `H`, `T`.
- `OblKeep.crank_obl`, `lib_obl`: frames of both from any state (for Restore); `PreGen` now covers both.

## Not covered
N above 52.  The options of the preset are all covered (N = 52, L = 54: item F-D).

## -tau 1, -tauz, -tauax (claude/uproof-e)
`NodeCore` has `ray : Tau.RayOk s` and `tst : Tau.TstAt s (H + T)` (both in Tau/Inv.lean).  `update2` at a node is
`Refine/Upd2Tau.lean` (`Tau.upd2Rest_tau`; the frame is relative to `Tau.tauPut`), and `PlaneAt` after it comes from
`Tau.inv_of_zrHyp_tauPut`.  `Tau.gapOK_ray` allows the ray obligation in the obligation tests.  Restore side:
`upd_tau_any` (Refine/Restore.lean).  Leaf: `Tau.tau_leaf_cut_spec`.

## -prime, -stair, -plane4 (claude/uproof-d)
`Refine/Node.lean` has `NodeCore` (the invariant but for the six plane fields) and `NodeInv extends NodeCore` with
`plane : Plane.PlaneAt w s H T`.  `step_prime_in` and `plane_step` leave a `NodeCore` (`nodeCore_planeOnly`);
`planeAt_step` gives the invariant after the push, `planeAt_face` after the face test, `closing_step` that `closing`
goes on to `leaf`.  `Opts` requires them.

## N = 50 (claude/uproof-wire3)
Done: the word hypotheses `LibWord`, `FaceWord`, `Travel.TNode` and the Tau lemmas allow length <= 50 (before,
`-lib` and the face options were unsatisfiable at N = 50).  All Face, Travel, Tau, Plane, Lib modules build.
Done (claude/uproof-anyN): Refine, WalkFinish and bridge use `w.length` everywhere; `opts_any_n` and five examples
(Refine/Top.lean) show `Opts` is satisfiable.

## How -tour was wired
`tour_ok_spec` (Travel/Tour.lean) is now a partial-correctness statement (`PSpec`), so it needs no bound on the
counter `tour_giveup` or on the previous witness length.  `ws.val.length = 58` is in `NodeInv`; that the whole search
keeps it is `Refine/WsGen.lean` (generated, config `Ws`, about 5 minutes to build) through `Refine/WsLen.lean`.
