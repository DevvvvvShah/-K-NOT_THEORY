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
| -walk 8 hi, hi <= 30 (N/2+6) | none | |
| -tour, -hk K <= 8, -hkw | none | |
| -pre1, -ax1d | none | |
| -aotc, -aotp, only without -prime | none | no-ops there: `cdef` stays 0 and -aotp needs prime |

`Opts` with all of these on is met by `campaign_options_fast` (Refine/Top.lean).
`FaceArcG`, `CrankOK` in Proofs/Face/Base.lean are copies of the MathPath definitions; no Lean theorem links them to
`rcFast_survivor`, because this Lake project does not build L42.MathPath.

## Not covered: still pinned off, so the theorem does NOT cover the rcFast preset
prime, stair, plane4, face together with prime (the preset), lib, crank, tau 1 (tauz, tauax), aotc and aotp together with prime, N other than 48.

## What blocks each
- lib, crank: `NodeInv.nobs <= 2 (H+T)` and the `nobs + 2 <= 224` premise of Update2 fail once these add many
  obligations.  A full table makes curtain/psi panic, so Update2 must be restated for runs that return.
- aotc, aotp with prime: `cdef <= gq` (from `owed_spec`) must replace `NodeInv.cdef0`, and `PlaneState` must be
  derived (`planeState_of_rules`).  `PreOK`, `MultiOK` are done (Refine/GapOK.lean: `ObWF.mask` gives `c1`, `cm`).
- prime, stair, plane4: `step_prime_in/out`, `step_face` with the `cdef` recount (Proofs/Plane `Book`), and `closing`
  must be threaded through Body, Restore, LeafNode.  prime needs a prime knot (`PlanePrime`).
- tau: new obligations (same room problem) and the ray index `rayidx`, pinned to -1 in `NodeInv`.

## How -tour was wired
`tour_ok_spec` (Travel/Tour.lean) is now a partial-correctness statement (`PSpec`), so it needs no bound on the
counter `tour_giveup` or on the previous witness length.  `ws.val.length = 58` is in `NodeInv`; that the whole search
keeps it is `Refine/WsGen.lean` (generated, config `Ws`, about 5 minutes to build) through `Refine/WsLen.lean`.
