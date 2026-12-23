# Wiring the rcFast options into the top theorem (branch claude/uproof-wire)

Top theorem: `U2rs.Refine.campaign_misses_nothing_opts` (also `search_misses_nothing_opts`), WalkFinish/GapWalk.lean.
Hypotheses: `Opts c` (Refine/Node.lean), `WordHyps c w`, `Survive w`, `(w.length : Int) = c.n.val`, `TauOK w`, any split from 1 to n-1; runs that return.
Every length from 6 to 50, with `Opts.walk_hi_n`: `walk_hi + 2 <= n` or `walk_hi < 8` (see ../../../../PROOF_STATUS.md).
The old `campaign_misses_nothing_final` (`Campaign c`, everything off) is now a corollary.
Axioms: propext, Classical.choice, Quot.sound.
Source: `u2rs/src` of `a5a24329`; the Rust cell box equals `L42.allowedB`.

## Covered
| option | word hypothesis (`WordHyps`) | from `AllRules w` |
|---|---|---|
| -cycleaf | `FaceWord w` | CrankOK, FaceArcG clause, Survive |
| -reduce (any -bfs) | `IsPolygon w`, `Irred w` | yes |
| -face, only without -prime | `FaceWord w` | as above |
| -gwk K <= 10, any -gwsel | none | |
| -walk 8 hi, hi <= 31 (rcFull N48: 26; rcFast N50: 31; bound of `WalkDfs.gwalk3_not_dead`) | none | |
| -tour, -hk K <= 8, -hkw | none | |
| -pre1, -ax1d | none | |
| -aotc, -aotp, only without -prime | none | no-ops there: `cdef` stays 0 and -aotp needs prime |

`Opts` with all of these on is met by `campaign_options_fast` (Refine/Top.lean).
`FaceArcG`, `CrankOK` in Proofs/Face/Base.lean are copies of the MathPath definitions; no Lean theorem links them to
`rcFast_survivor`, because this Lake project does not build L42.MathPath.

## -lib and -crank (branch claude/uproof-wire2, done; `lake build U2rs` passes)
`Opts` no longer pins `crank`, `lib`; `campaign_options_fast` switches both on.

| option | word hypothesis (`WordHyps`) |
|---|---|
| -crank | `FaceWord w` |
| -lib (update and leaf test) | `Lib.LibWord w` (Survive, some `KnotClass T` with `T w`, `Irred w`, 8 <= length <= 50) |

As before, no Lean theorem links these hypotheses to `rcFast_survivor` (`L42.MathPath` is not built here).

How it works (for the options still to come, e.g. tau, which also adds obligations):
- Full tables are handled by partial correctness (`PSpec`, Proofs/PSpec.lean): a push at `nobs = 224` or at entry
  224 of a row fails, so runs that return need no room hypothesis.  `NodeInv.nobs, npend <= 224`.
- `Upd2.upd2Mid_head_pre/tail_pre`: a run of `update2`'s middle gives `upd2Tail0 s5 .. = ok r` with the pending
  list `P2 ++ Q`, every entry of `Q` a one-site list in the gap (`pendRel_gap`).
- `Enter.good_ext`: the child node with `pend ++ Q` is still a node of `w` and passes `fine` and `aotOk`.  So
  `upd_head/tail`, `tests_head/tail` conclude `∃ st1x` with the same `H`, `T`.
- `OblKeep.crank_obl`, `lib_obl`: frames of both from any state (for Restore); `PreGen` now covers both.

## Not covered: still pinned off, so the theorem does NOT cover the rcFast preset
prime, stair, plane4, face together with prime (the preset), tau 1 (tauz, tauax), aotc and aotp together with
prime, N = 52.

## N = 50 (claude/uproof-wire3)
Done: the word hypotheses `LibWord`, `FaceWord`, `Travel.TNode` and the Tau lemmas allow length <= 50 (before,
`-lib` and the face options were unsatisfiable at N = 50).  All Face, Travel, Tau, Plane, Lib modules build.
Done (claude/uproof-anyN): Refine, WalkFinish and bridge use `w.length` everywhere; `opts_any_n` and five examples
(Refine/Top.lean) show `Opts` is satisfiable.

## Next concrete lemma for prime (claude/uproof-wire3)
Done: `Plane.closing_step` (Proofs/Plane/Closing.lean): at the node of `w` with one letter missing, `plane_step` with the
closing letter leaves `cdef` zero and `plane_undo` gives the state back (hypotheses `Book`, `Rep`, chain of `w`).
Next, in order:
1. `closing` with prime: lift `closing_step` + `leaf` (leaf keeps crs, cmn, cmx, cdef) to `ClosingFinds` in
   Refine/LeafNode.lean.
2. `Main.DfsRestore` lacks crs, cmn, cmx, badl, runm: add them (with prime on they are restored by `step_prime_out`
   via `RestoresS`), which needs `Book` in the invariant of `Refine.kept_sound`.
3. `NodeInv`: replace `cdef0` by `prime = true → Book ∧ StairB ∧ StairW ∧ Reach` (else `cdef0`); add `zr4 = 0` while tau
   is off.  `WordHyps.prime`: `IsPolygon`, `PlaneOK`, `OuterRulesP`, `Plane4OK`, all z >= 0.
4. body_head/body_tail: `prime_sound_stair` in place of `prime_in_off`; tests: `face_sound` in place of `face_frame`.

## What blocks each
- aotc, aotp with prime: `cdef <= gq` (from `owed_spec`) must replace `NodeInv.cdef0`, and `PlaneState` must be
  derived (`planeState_of_rules`).  `PreOK`, `MultiOK` are done (Refine/GapOK.lean: `ObWF.mask` gives `c1`, `cm`).
- prime, stair, plane4: `step_prime_in/out`, `step_face` with the `cdef` recount (Proofs/Plane `Book`), and `closing`
  must be threaded through Body, Restore, LeafNode.  prime needs a prime knot (`PlanePrime`).
- tau: new obligations (add them to `Q` in `upd2Rest`) and the ray index `rayidx`, pinned to -1 in `NodeInv`.

## How -tour was wired
`tour_ok_spec` (Travel/Tour.lean) is now a partial-correctness statement (`PSpec`), so it needs no bound on the
counter `tour_giveup` or on the previous witness length.  `ws.val.length = 58` is in `NodeInv`; that the whole search
keeps it is `Refine/WsGen.lean` (generated, config `Ws`, about 5 minutes to build) through `Refine/WsLen.lean`.
