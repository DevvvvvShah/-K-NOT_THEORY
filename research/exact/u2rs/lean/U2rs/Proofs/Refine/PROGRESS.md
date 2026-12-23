# Wiring the rcFast options into the top theorem (branch claude/uproof-wire)

Top theorem: `U2rs.Refine.campaign_misses_nothing_opts` (also `search_misses_nothing_opts`), WalkFinish/GapWalk.lean.
Hypotheses: `Opts c` (Refine/Node.lean), `WordHyps c w`, `Survive w`, `w.length = 48`, `TauOK w`; runs that return.
The old `campaign_misses_nothing_final` (`Campaign c`, everything off) is now a corollary.
Axioms: propext, Classical.choice, Quot.sound.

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
| -lib (update and leaf test) | `Lib.LibWord w` (Survive, some `KnotClass T` with `T w`, `Irred w`, 8 <= length <= 48) |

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
prime, N other than 48.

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
