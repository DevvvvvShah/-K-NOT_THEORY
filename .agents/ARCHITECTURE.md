# Repository Architecture Map

> **Parts of this map are not on `main`.** As of 2026-12-24 `main` has no `verify_paper_bundle.py`, and range results are written to `ranges.ndjson` rather than to `active.ndjson` and sealed epochs. `vol-collect` sends no telemetry. Check a path or feature exists before relying on it. For what is proved, see the table in [README.md](README.md).

```text
-K-NOT_THEORY/
├── .agents/                                  # Agent onboarding, architecture, conventions, merge safety
├── .github/workflows/
│   ├── vol-run.yml                           # Runs on volunteer forks: up to 20 VMs, 4 one-core lanes each, claiming tasks from the controller (u2rs + check42, Sigstore attestation)
│   ├── vol-collect.yml                       # Runs on main repo: verifies Sigstore attestation, commit ancestry, hashes, appends to vol/ledger, POSTs /collected
│   ├── vol-build.yml                         # Builds & attests release u2rs + check42 binaries and pins SHA-256 + targets into vol/ledger campaigns
│   ├── vol-campaign.yml                      # Creates/updates campaign.json + initial status.json on vol/ledger
│   ├── vol-audit.yml                         # Runs random recorded chunks again with an overflow-checked u2rs built from source_commit; audits.ndjson
│   └── patch-safety.yml                      # Automated PR merge-safety gate targeting main
└── research/exact/
    ├── u2rs/                                 # High-speed Rust cubic-lattice knot enumerator
    │   ├── Cargo.toml                        # Release build profile
    │   ├── src/
    │   │   ├── cfg.rs                        # [AENEAS KERNEL] Grid constants, RunCfg, bit helpers
    │   │   ├── search.rs                     # [AENEAS KERNEL] Canonical DFS, MST/AOT/plane/face pruning
    │   │   ├── gw3.rs                        # [AENEAS KERNEL] Multi-obligation GW3 witness reachability
    │   │   ├── reducer.rs                    # [AENEAS KERNEL] Optional BFS reducer (disabled under -noreduce)
    │   │   ├── driver.rs                     # [LAYER-2 RUNTIME] Multi-threaded range work-stealing, affine-phi-v1 perm, SHA-256 digest
    │   │   └── main.rs                       # [LAYER-2 RUNTIME] CLI flag parsing & dispatch
    │   └── lean/U2rs/Proofs/                 # Aeneas-generated Lean 4 proofs (actively developed on u2rs-proofs / patch/u2rs-proofs-wip)
    ├── lean44/                               # Lean 4 formal proof & check42 verifier
    │   ├── L42/
    │   │   ├── Final.lean                    # Core completeness theorems (CompCert2, sepW_sound, no_short2, no_short3)
    │   │   ├── Targets.lean                  # 44 knot targets (L=24..52) + RunCfg presets (rcMain, rcPlane, rcAotp, rcPlaneAotp)
    │   │   └── RangePerm.lean                # (on u2rs-proofs) Constructive bijection proof for affine-phi-v1 + verifyRangeCert_sound_eq
    │   ├── L42Check.lean                     # Executable `check42` (--sep-range, --sep-stdin, sepWordCached / sepBatch)
    │   └── tools/
    │       ├── quandle_counts.py             # Lattice-word diagram projection + Fox/Alexander coloring counter
    │       └── verify_targets_52.py          # Standalone Seifert + Artin braid + PD + lattice-word verifier for L<=52 targets
    ├── paper/
    │   └── L50_BLUEPRINT.md                  # Publication blueprint: LaTeX theorems, TCB audit table, SDC math, Zenodo checklist
    └── volunteer/                            # PanDMONium decentralized compute stack
        ├── controller/                       # Cloudflare Worker + D1 (zero-dep 4-layer acyclic ESM DAG)
        │   ├── schema.sql                    # D1 DDL (forks, assignments, settings, events, legacy wu tables)
        │   ├── wrangler.toml                 # Cloudflare Worker deployment config
        │   ├── bundle.mjs                    # Zero-dep topological IIFE bundler -> dist/pandmonium-worker.mjs
        │   ├── dist/pandmonium-worker.mjs    # Bundled single-file Worker (kept in sync via bundle.mjs)
        │   ├── worker.mjs                    # Layer 4: thin fetch() & scheduled() router
        │   ├── lib/                          # Layer 0: pure logic (zero D1/fetch)
        │   │   ├── util.mjs                  # Encoding, crypto helpers, regexes, time
        │   │   ├── intervals.mjs             # Interval merge/subtract/hole-first takeRanges(<=64)/coverageBins
        │   │   ├── alloc.mjs                 # Range mode: claim sizes, taking tasks from the pool or from another run
        │   │   ├── sizing.mjs                # Legacy WU sizing helpers
        │   │   └── velocity.mjs              # Per-fork speed from collected runs (sizes the first claims only)
        │   ├── infra/                        # Layer 1: I/O & auth adapters
        │   │   ├── db.mjs                    # D1 helpers, idempotent ensureIndexes() auto-migrations, finish(), prune()
        │   │   ├── github.mjs                # GitHub App JWT, installation tokens, fork merge-upstream sync, dispatchCollect
        │   │   └── auth.mjs                  # Webhook HMAC, GitHub OIDC RS256 JWKS, CF Access/admin auth
        │   ├── handlers/                     # Layer 2: domain workflows & HTTP endpoints
        │   │   ├── scheduler.mjs             # Cron & event-driven scheduling, campaign queue, collect queue, recovery
        │   │   ├── pool.mjs                  # The task pool of a range campaign: consistent reads, atomic moves (no lock)
        │   │   ├── webhooks.mjs              # installation*, workflow_run, push(main) auto-sync (workflow_job is 200 no-op)
        │   │   ├── callbacks.mjs             # /claim, /progress, /collected (accepted ranges, speed, witness and audit pause)
        │   │   └── status.mjs                # /status (SWR cached), /badge/<owner>.svg
        │   └── admin/                        # Layer 3: operator control panel (/admin & /admin/api/*)
        │       ├── index.mjs, state.mjs, commands.mjs, selfcheck.mjs, page.mjs
        ├── py/volunteer/                     # Python ledger, attestation verifier, Merkle compaction & CLI
        │   ├── attest.py                     # Sigstore + commit ancestry + binary SHA + perm_a + witness quarantine
        │   ├── epochs.py                     # Domain-separated (0x00/0x01/0x02) Merkle-epoch compaction & O(log K) bisect merge
        │   ├── transition.py                 # Rebuilds status.json + appends metrics.ndjson
        │   ├── ledger.py                     # Append-only NDJSON & sharded attestation I/O
        │   ├── audit.py                      # Range-mode stratified (3σ outlier + top 1% + PPS) & WU audit selection
        │   ├── campaign.py, checks.py, formats.py, targets.py, secrets_.py, cli.py
        │   └── tests/                        # Pure unittest suite (no network required)
        ├── scripts/
        │   ├── verify_paper_bundle.py        # Offline Merkle/epoch/audit verifier + L42/Cert<ID>.lean generator
        │   └── check_merge_safety.py         # Automated pre-merge safety gate for patch -> main
        └── web/                              # Public GitHub Pages Live-Timing board (index.html, style.css, js/board.js)
```

---

## End-to-End Runtime Data Flow (Liquid Range Mode)

1. **Build & Pin (`vol-build.yml`)**: Compiles `u2rs` and `check42` on `main`, generates Sigstore build provenance, publishes release binaries, and updates `vol/ledger:research/exact/volunteer/campaigns/<ID>/campaign.json` with `u2rs.sha256`, `check42.sha256`, `targets`, `source_commit`, and `min_commit`.
2. **Schedule (`controller/handlers/scheduler.mjs`)**:
   - Reads `status.json` (preferring GitHub Contents API to avoid raw CDN lag) and subtracts what live assignments hold and `accepted_ranges:<campaign>`.
   - Auto-syncs behind forks via `merge-upstream`.
   - Gives each fork without an active run one task per lane (`newRangeRun`); everything else is claimed. See "Range mode" in `volunteer/spec/FORKS.md`.
   - Dispatches `vol-run.yml` on each fork with `{campaign, assignment, wus}`.
3. **Execute (`vol-run.yml` on volunteer fork)**:
   - Downloads pinned `u2rs` + `check42` and verifies SHA-256.
   - Up to 20 VMs (`part` matrix), 4 lanes each. A lane claims tasks (`POST /claim`), runs 1 one-thread `u2rs -range lo hi -max-secs ..`, checks the chunk with `check42 --sep-range`, gives back what it did not finish, and claims again until the jittered `SOFT_LIMIT` (`290m + hash%15m`) or until nothing is left.
   - Sends 1 atomic `vm_done` summary POST to `/progress` (updating `assignments` counters with 0 `progress` rows).
   - `result` job aggregates chunks + per-VM telemetry (`vm_cv`, `mean_eff`), omits raw surviving words unless `ok=false`, uploads `result.json`, and signs it via `actions/attest-build-provenance`.
4. **Collect & Verify (`vol-collect.yml` on `main` repo)**:
   - Triggered by controller on `workflow_run.completed` (concurrency cap = 2; skips failed/cancelled runs with 0 artifacts).
   - Verifies Sigstore attestation (`--deny-self-hosted-runners`), commit ancestry (`min_commit <= S <= main`), explicit `campaign` match, `u2rs_sha256`, `check42_sha256`, `total_tasks`, and `perm_a`.
   - Appends verified chunks to `ledger/<ID>/active.ndjson`, writes sharded `attestations/<ab>/<sha>.json`, records `seen_runs.ndjson`, seals 2,000-row Merkle epochs, and the rest once the campaign is complete (`epochs/epoch-NNNN.ndjson.gz` + `manifest.ndjson`) inside the rebase-retry loop, regenerates `status.json` + `metrics.ndjson`, and POSTs `/collected` (with `curl -fsS --retry 5`) including `telemetry` for Dual-EWMA updates.
5. **Audit (`vol-audit.yml`) & Certify (`verify_paper_bundle.py`)**:
   - `vol-audit.yml` runs chunks again every night (random ones weighted by nodes, alternating with outliers and the largest) with a u2rs built from `runner.source_commit` with `-C overflow-checks=on`, and logs them to `audits.ndjson`. Another answer or a stopped run fails the job, pauses the scheduler and alerts.
   - When `done == total_tasks`, `verify_paper_bundle.py` verifies every epoch, hash chain, and audit log offline and emits `L42/Cert<ID>.lean` invoking `L42.verifyRangeCert_sound_eq` by `rfl`.

---

## `vol/ledger` Branch Layout

```text
research/exact/volunteer/
├── campaigns/<ID>/
│   └── campaign.json               # Campaign config: N, P, mode, total_tasks, perm, perm_a, pinned binaries, targets, min_commit
└── ledger/<ID>/
    ├── status.json                 # <50 KB live state: done, remaining, credit, nodes, core_s, head_epoch, totals
    ├── active.ndjson               # Hot append-only tail (0..1,999 rows; sealed at 2,000)
    ├── seen_runs.ndjson            # O(1) idempotent dedup by (assignment, run_id)
    ├── epochs/
    │   ├── manifest.ndjson         # Hash-chained epoch headers (prev_epoch_sha256, merkle_root, covered, agg)
    │   └── epoch-0001.ndjson.gz    # Write-once deterministic (mtime=0) gzipped raw chunks
    ├── attestations/<ab>/<sha>.json # 2-char sharded Sigstore attestation bundles
    ├── audits.ndjson               # Stratified PPS re-execution results + Merkle proofs
    ├── metrics.ndjson              # 1 compact time-series row per collect
    └── witnesses.ndjson            # Quarantined ok=false counterexamples (empty for proved bounds)
```
