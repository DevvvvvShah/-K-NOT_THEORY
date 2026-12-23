# W9: the top theorem, the bridge and the range certificate

Starts after W7, W8 (all rules on, N up to 52) and W4. Attached: `07_skeleton_Campaign.lean`. The glue in it is **already proved**; one `sorry` is left (`8 ≤ n`, which `survive_len8` of W7 closes).
It was checked against the present build, so sections 2 and 3 can start before W7 and W8.
`U` = research/exact/u2rs, `P` = U/lean/U2rs/Proofs, `B` = U/bridge/Bridge.

## 1. The final statement
```lean
theorem lower_bound_of_campaigns (t : Target) (w0 : List Nat) (hw0 : IsPolygon w0) (hP : PlanePrime (wpoly w0))
    (href : RefOK t w0) (hq : t.qs ≠ []) (hL : t.L ≤ 54)
    (H : ∀ n, 8 ≤ n → n < t.L → n % 2 = 0 → ∃ F : FinishedRange n t, F.L ≠ []) :
    ∀ w, KnotType (wpoly w0) w → t.L ≤ w.length
```
In words: `w0` is a polygon of a prime knot whose colour counts are the allowed ones of `t`. For every even n from 8 to L - 2 a range campaign with the options `Opts` is finished,
and all its words were separated from `t`. Then no polygon of that knot type is shorter than L.

`FinishedRange n t` holds: the task list `L`, the multiplier `A` with `gcd(A, |L|) = 1`, the calls, the coverage check, and for each call that it built the list `L`, that every index `i` of its range ran
the task `L[A * i mod |L|]` to an `ok` end, and that `sepW t` holds for every word of the output.

### The trap in the old form
The present theorem says "for a configuration c there is a task v in **its** list, whose runs **with c** find w". Two calls with different `threads` could then have different v, and the coverage argument has a gap.
The skeleton avoids it: `KernelFinds` has two halves joined by `IsTask w k v`, which does not mention the configuration. `collect_finds` and `run_prefix_finds` in Refine/Top.lean already have this form. Do not go back to the joined form.

## 2. Step 1: the kernel theorem for the spec
1. `Opts` (Refine/Node.lean) at the end. Exactly the spec, nothing for "off":
   - `n : 4 ≤ .. ≤ 52`; `split : 1 ≤ c.split ∧ c.split ≤ 21 ∧ c.split < c.n`; `gwk : 1 ≤ .. ≤ 10`; `walk_hi ≤ 32`;
   - true: prime, stair, plane4, aot, aotm, aotc, aotp, face, crank, cycleaf, tauz, tauax, ax1d, pre1, reduce, tour, lib, walk, hkw, mstonly; `tau = 1`, `alt = 4`, `adapt = 1`, `walk_lo = 8`, `w3inc = 2`, `gwlim = 100000`, `hkk = 5`.
   A field that no proof reads (`gwsel`, `threads`, `bfs_limit`, `part_r`, `part_m`, and probably `hkw`, `mstonly`) is left free, with a comment. A free field makes the theorem stronger.
   Let `split < n` replace `split ≤ 47` in `collect_finds`. `main.rs` clamps to `n - 2`.
2. In Refine (new file `P/Refine/Kernel.lean`):
```lean
theorem collect_lists {c} (hc : Opts c) .. (hcol : collect_prefixes s0 c.split = ok s_col) (hS) (hN : (w.length : Int) = c.n.val) (hτ) (hW : WordHyps c w) :
    ∃ v ∈ s_col.collected.val, IsTask w c.split.val.toNat v.val
theorem task_runs {c} (hc : Opts c) .. (hw : Worker c s_w) (ht : IsTask w k pre.val) (hk : k < w.length) (hrun) : wordInOut w s_run
```
   Both are the existing lemmas with `tableHyps` filled in, 5 lines each.
3. `B/Join.lean`: `theorem kernelFinds {c} (hc : Opts c) : KernelFinds c c.split.val.toNat`, from step 2 and `wordHyps_of_allRules`. The word hypotheses for prime, plane4 and tau come from `Copies.lean` (`planeOK_of_allRules`, `outerRulesP_of_allRules`,
   `plane4OK_of_allRules`); `TauOK` is `h.2.1.1.2`.
4. Non-vacuity: `example : Opts {cfg of rcFast n}` for n = 8, 14, 34, 48, 50, 52, built from `Cfg.new = ok c` like `campaign_options_fast`. One generic lemma with n as a variable does not work for `gwk` and `split` (they depend on n); use separate examples.

## 3. Step 2: the bridge
1. `B/Campaign.lean` from the skeleton. Replace the field `kernel` by `opts : ∀ r ∈ calls, Opts r.c ∧ r.c.split.val = k` and use `kernelFinds`.
   Close `h8` by `survive_len8`.
2. Let the driver's functions appear in the statement: `A` comes from `u2drv.affine_multiplier_from T base = ok A` for some `base` (coprimality is then `multiplier_coprime`, no assumption). `pre` is the unpacked form of `pack (L[..])` (`unpack_pack` of W4 turns it into `L[..]`).
   If this makes the statement hard to read, keep the simple fields and prove a constructor lemma `RangeCall.ofDriver`.
3. An empty task list: `F.L ≠ []` is a hypothesis, because `coversCheck 0 [] = true` says nothing about a run. Our lengths have tasks.
4. `lower_bound_of_lengths` stays. Delete `Finished48`, `sep_of_finished48`, `lower_bound_of_campaign48` and `campaign_finds_prime_knot` when the new theorem builds, or restate the last one for any n (it is the easiest one to explain).

## 4. Step 3: the range certificate
Two different things carry this name.

**(a) Coverage.** A generated file `B/Cert/N50.lean` with the sorted intervals of `ranges.ndjson` and
`theorem cover : (Nat.gcd 201829 326566 == 1 && RangeCover.coversCheck 326566 ivs) = true := by decide +kernel`.
Measured with 3300 intervals: 1 s, no axioms. The generator `U/bridge/gen_cert.py`:
- reads the ledger rows; keeps only rows whose `u2rs_sha256` is the pinned binary and whose `perm` is `affine-phi-v1`;
- sorts by `lo`; refuses gaps;
- recomputes A from T with integer arithmetic (`floor(T/phi) = (isqrt(5 T^2) - T) / 2`, equal to the float value for all T < 400000, checked) and the +1, -1 search;
- writes N, T, A, the hashes and the date into the header.

**(b) The runs.** That each call returned and that its words are separated cannot be proved in the kernel: the words are not stored (N48-prime has 2.1 million; the ledger keeps their SHA-256).
So the final result is a conditional theorem plus a list of facts observed by the campaign. Write them as one structure, `CampaignEvidence`, a hypothesis and never an `axiom`:
the calls, `tasks`, `ran`. Name in its doc comment what supports each field: the attested run, the pinned hashes, `check42 --sep-range` (its test `sepBatch` is proved sound: `sepBatch_sound`).

## 5. Evidence for a real bound: what is missing today
Read from the local copy of the ledger branch (commit ea7bfd05, 2026-12-23 17:28 UTC).
1. **N = 48.** The campaign N48-prime is complete (3222 ranges, 324,710 of 324,710 tasks, no gaps), but with the binary of `3a41c4b4`, preset rcFull. That source has no `-gwsel`; its `gw3.rs` is not the target's. **The theorem will not cover it.** Choices for the user:
   - run N = 48 again with the target binary. The finished campaign took 1743 runner-hours; with the repository's own figure of 5.7x for rcFast that is about 300;
   - or translate `3a41c4b4` as well and port the proof (the size of W5, mainly Select and `gw_dominate`), and keep two libraries. I advise against it.
2. **N = 50.** N50-prime pins `a5a24329` and rcFast: the target. No range was recorded in that snapshot.
3. **Smaller lengths.** The theorem asks for every even n from 8 to L - 2, all with the target source. Small n are cheap (n = 30 is seconds). Runs with other binaries, and `check42` runs, do not count:
   `check42` results belong to the L42 theorem **with the old cell box**; W5 changes that definition, so after W5 they are not evidence for the new `runPart` either. Collect one table "n, binary, T, status" and run the missing lengths with the pinned binary.
4. **The audit job checks the wrong options.** In `.github/workflows/vol-audit.yml` at `a5a24329` the range audit runs u2rs with the fixed rcMain flags (and `-prime`), and ignores `runner.preset`. For a campaign with preset rcFull or rcFast it searches with fewer rules, so it can
   print more words, and then it reports a false "MISMATCH"; it never confirms a range of these campaigns by the right command. Tell the user; it is a two-line fix in the workflow, outside this proof.
5. **Reference polygons.** `RefOK t w0` needs, per target, `LQValid` for each quandle and `refCheck` (6 directions, 48 symmetries, 2 orientations: 576 diagrams). The kernel cannot evaluate `countCert` (it uses `for` loops; `WitnessCheck.lean` says so). Three ways:
   - leave `href` as a hypothesis checked by the compiled Lean program (cheap, one more trusted item);
   - generate certificates for `certOk` for all 576 diagrams per quandle, as WitnessData does for one. 17 targets with L ≥ 50, two quandles each: about 19,600 certificates. Try one target first and measure;
   - `native_decide`: not allowed.
   Do the first now. The words exist already (`WitnessData.lean`). `LQValid` is easy: for k = 1, give the inverse of T and `decide`.
6. **`PlanePrime (wpoly w0)`** stays a hypothesis for each knot: it says that the knot is prime, a standard fact, proved nowhere here. Composite targets (`isPrime = false`) are outside the theorem.
7. **The name of the knot.** The theorem speaks about the type of `w0`. That `w0` is, for example, 8_1 is not proved.
8. **Overflow.** The theorem covers runs that return `ok`, that is, without any integer overflow. The pinned binary is built without overflow checks (`pgo_build.sh`, release profile), so an overflow would wrap silently. Evidence only: checked builds gave the same words and counts for the lengths tested.
   To close it: a binary with `overflow-checks = true` for the campaign (about 2x CPU, measured at n = 30 and 34), or a proof. N50-prime has just started, so the choice is cheapest now.
9. **Termination** is observed: the process ended.

## 6. L = 54 and `lean44/L42/Final.lean`
Done in W7 part D. `lower_bound_of_campaigns` needs `hL : t.L ≤ 54` only for `n ≤ 52`. No target with L = 54 is in Targets.lean.

## 7. Cleaning up
- Delete `Campaign`, `campaign_options`, `Campaign.wordHyps`, `campaign_misses_nothing_final`, `search_misses_nothing_final` (all rules off), and the variants `_of_tables`, `_of_walk_tables` if nothing uses them.
- `P/PartitionCampaign.lean`: keep the model (`namespace Driver`) in `P/DriverModel.lean`; delete `campaign_covers`, `campaign48_covers`, `WorkerState`. They rest on unproved bundles (`RefinementHyps`, `AcceptHyps`, `FrameHyps`) and are replaced.
  Then check whether Partition.lean, PartitionFrame.lean and the end of Main.lean (`PartitionBridge` and the theorem that uses it) still have a user; if not, delete them. This removes the only assumption bundles that `lf.py health` lists.
- Delete the prime-off and tau-off branches that W6 and W8 kept only to stay green.
Do the deletions last, in one commit of their own.

## 8. The document for a reader
`U/PROOF_STATUS.md`, first page: the statement of section 1 in words; the table of what is trusted, in this order: Lean's kernel; Charon and Aeneas; the hand-written `FunsExternal.lean`; rustc; no overflow; the driver items of `06_driver.md` section 5; the ledger and attestations; compiled check42 and `refCheck`;
primality and the name of each reference polygon. Then the table of lengths with their campaigns.

## 9. Order, staffing, size
| Step | Can start | Size |
|---|---|---|
| Campaign.lean from the skeleton | now (new file) | done but for one `sorry` |
| `gen_cert.py` and the coverage file for N48-prime as a test | now | 80 lines Python |
| `Opts`, Kernel.lean, `kernelFinds` | after W7, W8 | 100 lines |
| driver in the statement | after W4 | 60 lines |
| examples | with `Opts` | 40 lines |
| cleaning up, documents | last | deletions |
One agent. Edits only new files, `Join.lean`, `Bound.lean`, the end of GapWalk.lean and `Node.lean`.

## 10. Definition of done
1. `lake build` in `U/lean` and `U/bridge` without `sorry`. `#print axioms lower_bound_of_campaigns` shows only `propext`, `Classical.choice`, `Quot.sound`.
2. No unproved bundle is a hypothesis of the theorem, except the ones named in section 4 (b) and `RefOK`, `PlanePrime`.
3. The examples show that `Opts` is satisfiable for rcFast at 8, 14, 34, 48, 50, 52.
4. The coverage file for N48-prime builds. Its header says that the binary is not the target; it is a test of the tool, not evidence.
5. Report the final statements word for word.

## 11. Failure points
| Symptom | Action |
|---|---|
| universe or `Prop`/`Type` errors with `∃ F : FinishedRange ..` | `FinishedRange` is a `Type`-valued structure; keep `∃ F, F.L ≠ []`, not `Nonempty` of a conjunction |
| `L[(A*i) % L.length]` with a dependent bound | the skeleton uses `simp only [hij']`; keep that form, do not `subst` |
| `Function.Bijective` clash | never import `L42.RangePerm` in U2rs or the bridge; use `U2rs.RangeCover` |
| `IsTask` depends on the options | it must not. If W8 or the N = 52 work puts `c` into `PathNode`, the argument of section 1 breaks: report it |
