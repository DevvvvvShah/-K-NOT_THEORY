# Item G: Final End-to-End Theorem, Bridge & Range Certificates

- **Status**: Free (starts after Items D, E, and F merge; `Bridge/Campaign.lean` skeleton and `Bridge/gen_cert.py` are already on `claude/issues`, with `FinishedRange.kernel` still a hypothesis).
- **Reference plan**: `../07_top.md`.
- **Files touched**: `Proofs/Refine/{Node,Kernel,Top}.lean`, `Bridge/{Join,Bound,Campaign}.lean`, `Bridge/Cert/N50.lean` (generated), cleanup of retired files.

---

## 1. Closing the Last Gap: Discharging `FinishedRange.kernel`

Right now `Bridge/Campaign.lean` already proves `lower_bound_of_campaigns` **modulo** `FinishedRange.kernel : ∀ r ∈ calls, KernelFinds r.c k` (no `sorry` — `survive_len8` is already wired in!).
Item G closes that gap end-to-end so the final theorem takes only `Opts` + `CampaignEvidence` + `RefOK` + `PlanePrime`.

### Lemma Dependency Chain

```mermaid
flowchart TD
    O["Refine/Node.lean<br/>Final rcFast Opts<br/>(all SPEC.md rules on, N <= 52, walk_hi <= 32, split < n)"] --> K["new Refine/Kernel.lean<br/>collect_lists & task_runs<br/>(fill tableHyps into Top.lean lemmas)"]
    K --> JF["Bridge/Join.lean<br/>kernelFinds : Opts c -> KernelFinds c c.split.val.toNat"]
    JF --> C["Bridge/Campaign.lean<br/>FinishedRange.opts replaces FinishedRange.kernel<br/>RangeCall.ofDriver connects u2drv.affine_multiplier_from + unpack_pack<br/>CampaignEvidence structure"]
    C --> T["lower_bound_of_campaigns<br/>(unconditional on KernelFinds)"]
    GEN["Bridge/gen_cert.py<br/>filter u2rs_sha256 + affine-phi-v1<br/>emit Bridge/Cert/N50.lean"] --> CERT["Cert/N50.lean<br/>theorem cover : decide +kernel"]
    CERT -.->|"discharges coprime & cover"| C
```

---

## 2. Step-by-Step Lemma Plan

### Step G1 — Final `Opts` & `Refine/Kernel.lean`
1. **`Refine/Node.lean`**: Lock `Opts` to the exact `SPEC.md` contract:
   - `n : 6 ≤ c.n.val ∧ c.n.val ≤ 52` (or `4 ≤ ...`), `split : 1 ≤ c.split.val ∧ c.split.val ≤ 21 ∧ c.split.val < c.n.val`, `gwk : 1 ≤ c.gwk.val ∧ c.gwk.val ≤ 10`, `walk_hi : c.walk_hi.val ≤ 32`, `walk_hi_n : c.walk_hi.val + 2 ≤ c.n.val ∨ c.walk_hi.val < 8`.
   - All `rcFast` flags pinned on (`prime, stair, plane4, aot, aotm, aotc, aotp, face, crank, cycleaf, tau = 1, tauz, tauax, ax1d, pre1, reduce, tour, lib, walk, hkk = 5, alt = 4, adapt = 1, walk_lo = 8, w3inc = 2, gwlim = 100000`).
   - Leave unused fields (`gwsel`, `threads`, `bfs_limit`, `part_r`, `part_m`, `hkw`, `mstonly`) free with a doc comment (stronger theorem!).
   - Replace `split ≤ 47` in `collect_finds` with `split < n`.
2. **New `Refine/Kernel.lean`** (~20 lines):
   - `collect_lists`: thin wrapper around `Top.collect_finds` with `WalkFinish.tableHyps` instantiated.
   - `task_runs`: thin wrapper around `Top.run_prefix_finds` with `WalkFinish.tableHyps` instantiated.
   - **Critical invariant**: Neither signature may leak `c` into `IsTask w k v`.
3. **Non-vacuity examples (`Refine/Top.lean`)**:
   - Prove `example : Opts c` from `Cfg.new = ok c` for `--preset rcFast` at `N = 36, 48, 50, 52` (and `N = 8, 14` with `walk_hi < 8` if needed for the lower-bound quantifier).

### Step G2 — `Bridge/Join.lean` & `Bridge/Campaign.lean`
1. **`Bridge/Join.lean`**:
   ```lean
   theorem kernelFinds {c : u2rs.cfg.Cfg} (hc : Opts c) :
       KernelFinds c c.split.val.toNat
   ```
   Combines `Kernel.collect_lists`, `Kernel.task_runs`, and `wordHyps_of_allRules` (with `WordHyps.prime` from `Copies.lean` and `TauOK` from `AllRules`).
2. **`Bridge/Campaign.lean`**:
   - Replace `FinishedRange.kernel : ∀ r ∈ calls, KernelFinds r.c k` with:
     ```lean
     opts : ∀ r ∈ calls, Opts r.c ∧ r.c.split.val = (k : Int)
     ```
     and discharge `KernelFinds` internally via `kernelFinds (F.opts r hr).1`.
   - Add `RangeCall.ofDriver` connecting `u2drv.affine_multiplier_from T base = ok A` (`multiplier_coprime`) and `unpack_pack` (`Proofs/Driver.lean`) to `RangeCall` without cluttering the top statement.
   - Package the empirical campaign observations (`calls`, `tasks`, `ran`) into a documented `CampaignEvidence` structure (a theorem hypothesis, **never** an `axiom`).
   - Retire obsolete `Finished48`, `sep_of_finished48`, `lower_bound_of_campaign48`.

### Step G3 — Range Coverage Certificates (`Bridge/Cert/*.lean`)
- Once `N50-prime` (and the clean `a5a24329` sweeps for `N ≤ 48`) complete on `chai314/-K-NOT_THEORY` `vol/ledger`, run `Bridge/gen_cert.py` filtered to `u2rs_sha256 = b89f67737b895bb2f5d01a1403860e005ac16f26a6e68316fdb526a6fe55f4cb` and `perm = affine-phi-v1` to emit `Bridge/Cert/N50.lean` (and companions) with:
  ```lean
  theorem cover : (Nat.gcd A T == 1 && RangeCover.coversCheck T ivs) = true := by decide +kernel
  ```

### Step G4 — Final Cleanup Commit (Last, Separate Commit)
- Delete retired all-rules-off lemmas (`Campaign`, `campaign_options`, `Campaign.wordHyps`, `campaign_misses_nothing_final`, `search_misses_nothing_final`).
- Move `namespace Driver` out of `PartitionCampaign.lean` into `DriverModel.lean`; delete `PartitionCampaign.lean` (and `Partition.lean`, `PartitionFrame.lean`, `PartitionBridge` if unused) so `lf.py health` reports zero unproved assumption bundles.
- Delete prime-off / tau-off compatibility branches left over from Items D and E.
- Update `PROOF_STATUS.md` with the final statement, full TCB table, and per-length campaign table.
- Final verification: `lake build U2rs`, `cd bridge && lake build`, and `#print axioms U2rsBridge.lower_bound_of_campaigns` = `{propext, Classical.choice, Quot.sound}`.
