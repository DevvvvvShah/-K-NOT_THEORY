# Moving the N = 48 work to longer polygons

State of 2026-12-22. Line numbers drift; search for the quoted text.

## First decide which N is meant
A search at length N shows "no polygon of length <= N", so it settles targets of length **N + 2**.

| Goal | Search length | Targets (lean44/L42/Targets.lean) |
|---|---|---|
| finish the L = 50 targets | N = 48 (running) | 8_1, 8_2, 8_4, 8_5, 8_6, 8_8, 8_9, 8_10, 8_11, 8_13, 8_14, 8_16, 9_47 |
| finish the L = 52 targets | **N = 50** | 8_12, 8_15, 8_17, 8_18 |
| lower bounds of 54 | **N = 52** | none listed today |

(Composite targets are left out: the paper covers primes.) "Move to N = 52" therefore means N = 50 if the aim is
to complete the current list. Both columns are covered below.

## Code

| Where | Today | N = 50 | N = 52 |
|---|---|---|---|
| `u2rs/src/main.rs` `c.n > 50` ("N must be even, 4..50") | <= 50 | ok | raise; audit every array below |
| `u2rs/src/search.rs` box `x.abs() <= 27 && ... && z <= 24` | \|x\|,\|y\| <= 27, z <= 24 | check z (a vertex can be 25 above the start only in degenerate shapes) | **z must go to >= 25**; grid has 32 z-layers, origin at 3 |
| `cfg.rs` `MAXN = 56`, `PW = 4*MAXN`, `NS = 64*64*32`, `GHC` | | ok | ok by size; re-check index bounds, the walk memo key and `ghh` key widths |
| `main.rs` split table (`_ => 12`) | 12 | task time about 4x | about 16x: consider split 13 or 14 (changes task ids and the split theorem) |
| walk window `hi = N/2 + 2` (`vol-run.yml`, preset) | automatic | ok | ok |
| `gen_libtable.py`, `libtab.rs` | independent of N | ok | ok |

Any source change needs: regenerate the Lean (`u2rs/aeneas.sh`, `check_generated.sh`), rebuild the release
binaries (`vol-build.yml`), new hashes and `min_commit`.

## Lean, core library (`lean44`)

| Where | Today | N = 50 | N = 52 |
|---|---|---|---|
| `L42/SP/*.lean` `hN : w.length <= 50`, `L42/SP/Main.lean` `hlen` | <= 50 | ok | widen to 52 |
| `L42/SP/Walk.lean` `vtx_VB` (\|v\|_1 <= 25, coordinates <= 24; uses vertices 24 and 26) | proved for 50 | ok | **redo**: bounds become 26 and 25 |
| `L42/Search.lean` `allowedB` (\|x\|,\|y\| <= 24, z <= 24) | enough for 50 | ok | **widen to 25 or 26**; it is part of the search definition, so match the Rust box |
| `L42/Final.lean` `no_short2/3 (hL : t.L <= 52)` | <= 52 | ok (covers N = 50) | <= 54, and add targets |
| `L42/LibTable.lean` | needs only 8 <= length | ok | ok |

## Lean, Rust refinement (`u2rs/lean`): **stops at 48 today, so even N = 50 needs work**

| Where | Change |
|---|---|
| `Proofs/Rel.lean` `n_rng : ... s.c.n.val <= 48`, `hHT : st.H + st.T <= 48` | 50 / 52 |
| `Proofs/{Geometry,Geo,Child,Cheap}.lean` `hN : N <= 48` | the arithmetic lemmas (`box_arith`, `geo_core`) need checking against the box, not just renaming |
| `Proofs/Update2.lean` `st.H + st.T <= 48` | rename and recheck |
| `Proofs/WalkTablesPrep/Entries.lean` `s.nt.val <= 48` | recheck |
| `Proofs/Main.lean` `RefinementHyps.node_cfg`: `cfg.N <= 48` | 50 / 52 |
| `Proofs/WalkGap.lean`, `WalkDfs/Gwalk3.lean` `w.length <= 50` | ok for 50 |
| split theorem `campaign48_covers` (branch `claude/proof-part`, not merged): N = 48, split 12 | restate for the new N and split (`campaign_covers` is generic, needs N <= 57) |

After any `lean44` bound change, **rebuild `u2rs/lean` as well** (`lake build U2rs`): a bound change once broke it
without anyone noticing.

## Campaign and paper
- New campaign file on `vol/ledger` (N, `total_tasks` from `-count-tasks`, split, targets with L > N, `range_quorum`).
- `vol-run.yml` derives `split` from N (lines near `if [ "$N" -le 34 ]`); keep it equal to what the proof assumes.
- Witness polygons for any new target (`lean44/tools/witness_gen.py`).
- `verify_paper_bundle.py`, `paper_tables.py` and the certificate take N and the task count from the campaign.

## Cost (extrapolated, not measured)
N = 48 with the released binary averaged about 133 s per task on GitHub runners, 349,447 tasks: about 13,000
core-hours. Each +2 in N has cost about 4x so far, giving roughly 50,000 core-hours at N = 50 and 200,000 at
N = 52, before any speed-up (`rcFull` is about 4.8x faster and prime-only; its proofs are incomplete).

## Order of work
1. N = 50: widen the refinement bounds to 50 (no `lean44` or Rust change needed, except checking the z box).
2. Only for N = 52: Rust limit and box, then `allowedB`, `vtx_VB`, `lean44` bounds, then regenerate and repair.
