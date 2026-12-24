# HANDOFF: proving that the rcFast kernel misses no knot

This file is the description of [PR 26](https://github.com/srinjoysom11/-K-NOT_THEORY/pull/26).
**Whoever commits updates it in the same commit** (status boxes, "Log").

## Start here (fresh agent)
The repository's default branch does **not** have this work. Get the PR's branch first:
```bash
git clone --branch claude/issues https://github.com/srinjoysom11/-K-NOT_THEORY && cd -- -K-NOT_THEORY
```
Then read, pick a free item from the table below, and claim it in a PR comment.
To check proofs you need only `elan`; the first build fetches Aeneas (GitHub, commit `bdd300bd`) and Mathlib:
```bash
cd research/exact/u2rs/lean && lake update && lake exe cache get && lake build U2rs
```
This first-time setup has not been tried on a clean machine. A module build can take over 15 GB of memory.
Charon and Aeneas themselves ([`aeneas/SETUP.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/aeneas/SETUP.md)) are needed only to regenerate `Funs.lean` (item C).

## The goal
Show in Lean that the Aeneas translation of the Rust search `research/exact/u2rs` is correct: if the runs covering
all tasks return and report no word for a prime knot at length N, the knot has no lattice polygon of that length
(and a reported word is a witness). Target: commit `a5a24329`, `--preset rcFast -range LO HI -perm affine-phi-v1`,
with `gwk`, `split` and even `36 <= N <= 52` generic (lengths below 36 need no rule proofs; a lower bound still needs
finished runs for every even length below it, with any options the theorem allows). **Reached:**
`U2rsBridge.lower_bound_of_campaigns` meets "Definition of done" below; the trusted list is in `PROOF_STATUS.md`.

## Read these, in this order
1. [`CLAUDE.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/CLAUDE.md): rules and how to check Lean.
2. [`u2rs/plan/SPEC.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/SPEC.md): required scope. All rules must be proved.
3. This file, then for your item: **the lemma plan in `plan/lemmas/`** (newest, start there; its index is
   [`README.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/README.md)) and the older notes it refers to (all in [`u2rs/plan/`](https://github.com/srinjoysom11/-K-NOT_THEORY/tree/claude/issues/research/exact/u2rs/plan)).
4. [`u2rs/PROOF_STATUS.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/PROOF_STATUS.md): what each theorem covers.

`PROOF_PLAN.md`, `SPRINT.md`, `N52_UPGRADE.md` and `plan/HIGH_LEVEL.md` under `u2rs/` are history: do not plan from them.

## Code map (under `research/exact/`)
| Path | What it is |
|---|---|
| `u2rs/src/{search,gw3,reducer,cfg,main,driver}.rs` | the Rust kernel and driver (identical to `a5a24329`) |
| `u2rs/aeneas.sh`, `aeneas/SETUP.md` | translation and toolchain setup |
| `u2rs/lean/U2rs/{Funs,Types}.lean` | generated; never edit by hand |
| `u2rs/lean/U2rs/Proofs/Refine/Node.lean` | `structure Opts`: the options the top theorem allows |
| `u2rs/lean/U2rs/Proofs/Refine/Top.lean` | `campaign_finds` |
| `u2rs/lean/U2rs/Proofs/WalkFinish/GapWalk.lean` | `campaign_misses_nothing_opts`, the strongest code theorem |
| `u2rs/lean/U2rs/Proofs/{Plane,Tau,Travel,Lib,Face,Red,Select,WalkDfs}/` | one directory per rule family |
| `u2rs/lean/U2rs/Proofs/{Driver,Protocol,RangeCover}.lean`, `u2rs/drvcheck/` | task ranges and the range driver |
| `u2rs/bridge/Bridge/{Join,Bound,Campaign}.lean` | joins the code theorem to the knot maths |
| `lean44/L42/` | the maths (model search, `MathPath/`, `LemmaM/`); `lean44/ci` is its Mathlib-free build |

## Build and check
Lean 4.36.0 (`elan`). Aeneas from `/opt/aeneas/aeneas-src` if present, else fetched by the lakefile.
```bash
cd research/exact/u2rs/lean && lake build U2rs
```
```bash
cd research/exact/u2rs/bridge && lake build
```
While editing use `tools/leanfast/lf.py` (`check File decl -g`, `file`, `sweep`, `verify --one`), not repeated builds.
No `sorry`, `axiom` or `native_decide`. `#print axioms` must show only `propext`, `Classical.choice`, `Quot.sound`.

## Status
Proved and on `claude/issues`:
- [x] `campaign_misses_nothing_opts`, **every even N from 6 to 52, every `rcFast` rule on** (`opts_any_n`): `tau = 1`,
      `-tauz`, `-tauax`, `-prime`, `-stair`, `-plane4` and the rest; `gwk <= 10`, walk <= 32 steps.
- [x] Lower bound from finished searches: `lower_bound_of_finished` (same `Opts` limits).
- [x] Prime phases 1-3 (`Plane/Undo.lean`, `Plane/NodeInv.lean`: `planeAt_step`).
- [x] Tau phases 1 and 2 (`Tau/{Frame,Node,Ray,Plane}.lean`: `gapOK_ray`, `zrHyp_of_inv`, `inv_of_zrHyp_tauPut`).
- [x] Range driver: `driver_perm_bijective`, `reported_range_done`; `lower_bound_of_campaigns` (no kernel hypothesis;
      `bridge/Bridge/Kernel.lean`).

## Definition of done
1. The translated source is that of `a5a24329`.
2. The final lower-bound theorem in `u2rs/bridge` takes no "the kernel finds it" hypothesis. Its only assumptions are
   finished ranges (a stated hypothesis), `PlanePrime` and the reference polygon check.
3. It allows every `rcFast` rule, every `gwk` in 1..10, any `split` and every even N from 36 to 52, with examples
   showing the options are satisfiable at N = 36, 48, 50 and 52.
4. `lake build` passes in `u2rs/lean` and `u2rs/bridge`; `#print axioms` on the final theorem shows only `propext`,
   `Classical.choice`, `Quot.sound`; no `sorry`, `axiom` or `native_decide`.
5. `PROOF_STATUS.md` lists what stays trusted: no overflow, Charon and Aeneas, the driver's threads and task packing,
   the binary matching the source, the run ledger.

Not required: composite knots, rule proofs for N below 36, proving overflow impossible, finishing a search campaign or
its certificate, merging into chai314. Never weaken a theorem to make it compile; report a counterexample instead.

## Keeping agents and tools in order (coordinator, from time to time)
- Agents iterate with `tools/leanfast/lf.py` (`check`, `sweep -j 3`), never on `verify` or `lake build`; no fixed sleeps.
- Each agent has its item's lemma plan; correct the plan and this file when the code proves them wrong.
- After changing `lf.py` run `test_lf.py`.

## Open items
Order: **B -> C (alone) -> D and F-A in parallel -> E -> F-D -> G.**

| Item | Lemma plan (`plan/lemmas/`) | Older notes (`plan/`) | Files | Needs | State |
|---|---|---|---|---|---|
| A. any even N <= 50 | - | `01_any_N.md` | `Refine`, `WalkFinish`, `bridge` | - | done |
| B. tau phase 2 | [`B_tau_plane.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/B_tau_plane.md) | `03_tau.md` s.4 | new `Proofs/Tau/Plane.lean` | - | done |
| C. source `a5a24329` + L42 box | [`C_source_switch.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/C_source_switch.md) | `04_source_switch.md`, `04_lean44_box.patch` | `src/`, generated Lean, about 17 proof files | B; nothing else building | done |
| D. prime phase 4 | [`D_prime_wiring.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/D_prime_wiring.md) | `02_prime.md` | `Proofs/Refine`, `Bridge/Join` | C | done |
| F-A. 32-step walk | [`F_n52_walk32.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/F_n52_walk32.md) part A | `05_n52_smallN.md` part A | `WalkTables`, `WalkFinish`, `WalkDfs` | C | done |
| E. tau phases 3, 4 | [`E_tau_wiring.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/E_tau_wiring.md) | `03_tau.md` | `Refine` | B, C, D | done |
| F-D. bounds N <= 52, L <= 54 | [`F_n52_walk32.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/F_n52_walk32.md) part D | `05_n52_smallN.md` part D | rule bases, `lean44`, `bridge` | D, E, F-A | done |
| G. final theorem, certificates | [`G_top_bridge_certs.md`](https://github.com/srinjoysom11/-K-NOT_THEORY/blob/claude/issues/research/exact/u2rs/plan/lemmas/G_top_bridge_certs.md) | `07_top.md` | `Refine/Kernel.lean`, `bridge` | E, F-D | done; range certificates not made (need finished campaigns) |

Rules that hold across items:
- `IsTask` and `PathNode` must not depend on the configuration `c` (ranges from different calls are joined).
- A function that increments a statistics counter gets a partial spec, not a total one.
- Never edit `Funs.lean`, `Types.lean` or `*Gen.lean` by hand; `*Gen.lean` comes from `tools/leanfast/gwframes.py`.
- Never run a full `lake build` or Aeneas beside another one.
- The Rust source is frozen at `a5a24329` (confirmed by chai314). Production uses `gwk` 8 at N=50, 9 at N=52,
  `split` 12; the proof keeps both generic.

The line numbers in the older notes are stale: search by name. They mention `ship-fast`: use `claude/issues`.

## Traps
- The deployed binaries are built from `a5a24329`, which is now the translated source. `check42` runs made before the
  box change are evidence for the old box only.
- The finished N48-prime run used an older binary and will not be covered.
- Overflow is not proven impossible; a proof covers only runs where no checked operation fails.
- A change to a `lean44/L42` file that has a copy in `u2rs/bridge/port/` must be re-ported.
- Do not frame-prove `Search.leaf` with `split at hok`; use `Plane.leaf_keeps_any`.

## How to work on this
1. Comment on PR 26: which item, which files. Do not take files another claim holds.
2. Branch from `claude/issues`. Commit small, push often.
3. With each commit update the status and log here, and comment on PR 26 what changed, what was checked,
   and what is left. If your token can edit the PR description, copy this file into it.
4. Merge into `claude/issues` only when both builds pass (`lake build U2rs` in `u2rs/lean`, `lake build` in
   `u2rs/bridge`).
5. Stay current with chai314: `git pull https://github.com/chai314/-K-NOT_THEORY claude/issues`.

## Log (newest first)
- Item G done: the final theorem checked against "Definition of done"; `lake build` (19260 jobs) and bridge (19607 jobs) pass, standard axioms only, no `sorry`/`axiom`/`native_decide` in imported code; trusted list added to `PROOF_STATUS.md`. Optional left: range certificates, removing the unused `Partition*` files, a first-time setup from a clean clone.
- Item F-D done on `claude/uproof-fd`: even N <= 52 (`Opts.n`), `t.L <= 54`. `lean44/ci`, `lake build U2rs` and bridge `lake build` pass; `#print axioms` on the top, bridge and `lean44` lower-bound theorems shows the three standard ones (`MathPath/NoPrime.lean` is in no bridge glob: checked by compiling it directly). Then rebuilt and rechecked by the coordinator and merged into `claude/issues`.
- F-D (unbuilt): `lean44/ci` build and `lf.py sweep` (151 modules, no problems) pass; `lake build`, bridge and axiom check next.
- F-D (unbuilt), `claude/uproof-fd`: length bounds raised 50 -> 52 in the u2rs proofs and bridge, `t.L <= 54` in `lean44`. Sweep next.
- E verified and on `claude/issues`: the top theorem has every `rcFast` rule on. F-D claimed: it touches most files,
  please leave proof files alone until it lands.
- Item E done on `claude/uproof-e`: `Opts` requires tau = 1, tauz, tauax, prime, stair, plane4 (`opts_any_n` meets it with every `rcFast` flag); `lake build U2rs`, bridge `lake build` and the three standard axioms pass. Runs with tau = 0 or without -prime are no longer covered. N stays <= 50 until F-D.
- Item E phase 4 (unbuilt): `Opts` has tau = 1, tauz, tauax, prime, stair, plane4; `Refine/Upd2Tau.lean` and `Refine/OblBase.lean` are new (import cycle otherwise). Sweep running.
- Item E phase 3, `claude/uproof-e` (with `claude/issues` cbe9f7b3 merged): restore side takes `-tau` 0 or 1 (`TstOk` in the node invariant, `tst` rows kept, `InScope` empty); `lake build U2rs`, bridge `lake build` pass.
- G, first step: `bridge/Bridge/Kernel.lean` proves `kernelFinds` from `Opts`; `lower_bound_of_campaigns` no longer assumes
  anything about the kernel (bridge builds, standard axioms). Still `tau = 0` and N <= 50, as `Opts` is.
- D and F-A verified together and on `claude/issues`: prime rules allowed, walk_hi <= 32. E claimed.
- Item D done on `claude/uproof-d`, with F-A merged: the top theorem allows `-prime -stair -plane4` with `-face -aotc -aotp` (`opts_prime_any_n`); `lake build U2rs`, bridge `lake build` and the three standard axioms pass on the combined tree. Tau is what is left of rcFast; N stays <= 50.
- Item D (unbuilt): F-A merged into `claude/uproof-d`; `WalkStages` repaired (the new `Node` import made the generated `frm` macros clash) and `WordHyps.prime` filled in `Bridge/Join`. Combined build next.
- Item D (unbuilt): `Proofs/Refine` wired for `-prime -stair -plane4` (`NodeCore` + `PlaneAt`); edited files pass `lf.py`. Full builds, bridge and axiom check pending.
- Item F-A done on `claude/uproof-fa`: `Opts` allows `walk_hi <= 32` (`w_h >= 1` away from the end, so a pushed node has depth `< w_r`). `lake build U2rs`, bridge `lake build` and the three standard axioms pass on this branch. N stays <= 50 until F-D. `PROOF_STATUS.md` still says `walk_hi <= 31`.
- Item F-A (unbuilt): the one sweep error (a name clash in `w_h_frame_bounds`) is fixed; `lf.py` passes on the files it rechecked. Full builds next.
- Item F-A (unbuilt), `claude/uproof-fa`: walk files take `walk_hi <= 32`: `w_h >= 1` away from the end, kept by the `w_hc` cache, so a pushed node has depth `< w_r`. Sweep running.
- Item C landed: source `a5a24329`, cell box (27, 27, 24); u2rs, bridge and axiom checks pass. D and F-A claimed.
- Item C done on `claude/uproof-src`: source `a5a24329`, L42 box (27, 27, 24). Checked: `check_generated.sh`, `lake build U2rs`, bridge `lake build` and `MathPathX`, `ci` `L42`; the three standard axioms on `campaign_misses_nothing_opts` and the bridge lower-bound theorems; no `selfc` in `Types`/`Funs`. Changed statements: `Opts.selfc` gone; `Select.gw_dominate_total` now starts from a returned value (checked counter); two unused theorems about `gw_dominate` removed.
- Item C: `lake build U2rs` passes on `claude/uproof-src` (`a5a24329` source). Bridge build and axiom check next.
- Item C (unbuilt): `PROOF_STATUS.md`, `plan/SPEC.md`, `Refine/PROGRESS.md` name `a5a24329` as the source. Sweep still running; no proof errors listed so far.
- Item C step 3 (unbuilt): proofs edited for `selfc` removal, `Stats.kh`, the unified box (`geo_core`, `box_arith`, `allowedB_of_R` gone) and partial `gw_dominate`; the two unused `gw_dominate` totality statements are removed. Sweep running.
- Item C step 2: `src/` is now `a5a24329` and `Types`/`Funs` are regenerated (`check_generated.sh` passes, no `selfc`, `U2rs.Funs` builds). Words and node counts at N=28 and 30 rcFast equal the old binary. Proofs not yet repaired.
- Item C step 1: L42 cell box is now (27, 27, 24). The L42 tree is unchanged for N <= 50; finished `check42` runs are evidence for the old box only. `ci` build of `L42.SP.Main L42.Final` passes; U2rs not yet repaired, `L42.MathPath` not yet checked.
- leanfast: content-based freshness, `sweep -j`, `--cache`, `test_lf.py` (13 tests).
- Tau phase 2 landed (`Tau/Plane.lean`); full build and bridge pass. Item C claimed.
- Neon (chai314) added lemma plans for B to G in `plan/lemmas/`; names and sites spot-checked, not compiled.
- Any even N (6 to 50) verified by a second build (u2rs, bridge, axioms) and on `claude/issues`.
- Any even N from 6 to 50 merged (`opts_any_n`, `lower_bound_of_finished`).
- Item A (`claude/uproof-anyN`, includes `claude/issues` a69ae474): `campaign_misses_nothing_opts` for every N from 6 to 50 with any split, `walk_hi + 2 <= N` or `walk_hi < 8`; bridge's `lower_bound_of_campaigns` clash resolved by naming the new theorem `lower_bound_of_finished`. Checked: both builds, the three standard axioms. Left: merge into `claude/issues`; N = 8-14 under rcFast `walk_hi` and N = 52 (item F); prime and tau wiring (D, E).
- Tau phase 1 merged (`gapOK_ray`).
- Range driver proofs and campaign glue merged.
- Prime phases 1-3 merged.
