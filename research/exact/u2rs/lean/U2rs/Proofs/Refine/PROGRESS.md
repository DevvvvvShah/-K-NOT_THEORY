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

## Branch claude/uproof-wire2: analysis for -lib and -crank (step 1), not yet implemented
Only change so far: `upd2Pre_spec` no longer asks `npend + 2 <= 224` (only `npend <= 224`; the extra room was never used).

### What a proof of -lib / -crank needs (checked by reading the code)
1. L42 side needs no new theory.  `TInv`, `OInv` do not mention `pend`; `PathNode.step` only asks `Good` of the child;
   `Good.pend` is "every obligation has a site in the gap"; `headStep_okA`, `oblOk_gap`, `fine_gap`, `aotOk_gap`
   (lean44/L42/SP/Step.lean, Aot.lean) are generic in the pending list.  So the child node is
   `st1x := { st1 with pend := st1.pend ++ Q }` where `Q` are the obligations of `upd_crank` and `upd_lib`
   (their `Added`/`NewOb`: a site `Pv w p`, `H < p < n - T`, i.e. `Gap`).  Rust's `PendRel` is one directional, so the
   Rust row `P2 ++ Q` is related to `st1x.pend` directly (`Lib.Added.pendRel` already produces `P ++ Q`).
2. `tail_node` (Refine/Step.lean) can be reused with `st1x`: instead of `hfine`/`haot` from `headStep_parts`, derive
   `st1x.pend.all fine` and `aotOk` from `Good w occ' st1x` with `fine_gap` / `aotOk_gap`.  `Q` needs `PendNodup`
   (nonempty, distinct sites): add `Nodup` of the cells to the `NewOb` of Lib/Node.lean and Face/Crank.lean
   (the rows are built from distinct cells `base + k*delta b + delta c`).
3. `Body.body_head/body_tail` already hide `st1` in an `∃`; `tests_head/tests_tail/upd_head/upd_tail` (Enter.lean)
   must conclude `∃ st1x, st1x.H = st1.H ∧ st1x.T = st1.T ∧ st1x.hdE/tlE = .. ∧ NodeInv .. st1x ∧ Good ..`.
4. Room is the real obstacle.  `NodeInv.nobs <= 2*(H+T)` is false with lib/crank (lib adds up to LIB_MAXM-2 rows per
   key, crank 2, guard `nobs + 1 >= PW` in `lib_obs_from` leaves 223).  Replace by `nobs <= 224`, `npend <= 224`
   and make the primitives partial: for a run that returns, a push at `nobs = 224` or `nn = 224` fails, so no room
   hypothesis is needed.  Where the room hypotheses are consumed:
   `Psi.psi_add_spec` (`single_spec` needs `nobs < obs.length`, `add_block_spec` needs `nobs < 224`, `nn < 224`),
   the same in `Curt2` (`curtain_add`), `Face.Crank.upd_crank_spec` (`nobs + 2 <= len`, `nn + 2 <= 224`), and
   `Update2.upd2Mid_*_spec`, `Refine/Upd2.upd2Mid_*_pre` (`hnobs_room`, `hnn_room`).  `single` and `curtain2` /
   `crank_row` differ: `single` returns 1 (occupied) or -1 (not allowed) before touching `obs[oi]`, `curtain2` and
   `crank_row` write `obs[oi].cnt = 0` first, so they fail at `oi = 224`.  Plan: state `PSpec` versions
   (`Travel/Tour.lean` has `PSpec`, `PSpec.bind_spec`) of `psi_add_spec`, `curtain_add`, the two crank loops, with a
   lemma "`single s q 224 = ok (r, s2)` gives `r = 1` (occupied) or `r = -1` (not occupied, not allowed)"; then
   `upd_psi_head` etc. only change `WP.spec_bind` to `PSpec.bind_spec`.
5. `upd2Mid_head_pre/tail_pre` conclude `r = upd2Tail0 s4 t nn4 r1` after `upd_crank_off, upd_tau_off, upd2Tail_off`.
   The general form: `PSpec (upd2Mid ..) (fun r => ∃ s5 nn5 Q, upd2Tail0 s5 t nn5 r1 = ok r ∧ Inv s5 ∧ Update2Frame ..
   ∧ PendRel s5.obs s5.pend t nn5 (P2 ++ Q) ∧ ..)`; the callers then take `obtain` from `hupd`.
   Order in `update2`: curtain, psi, crank, tau, lib (so Rust's row is `P2 ++ Qcrank ++ [ray] ++ Qlib`).
6. `WordHyps` gets `crank : c.crank = true -> FaceWord w` and `lib : c.lib = true -> Lib.LibWord w`
   (`LibWord` needs `KnotClass`: for rcFast this is the prime-knot class).  `LibNode`/`FaceNode` of the child come from
   `libNode_of_rel` / `faceNode_of_rel` applied to `hRC`.
7. -lib also changes `-tour`/`-hk` rows? No: `Opts` fields `lib`, `crank` become free; `InScope` (Tree.lean:55) pins
   `c.lib`, drop it there.
