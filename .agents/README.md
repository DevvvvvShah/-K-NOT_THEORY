# `.agents/` — Agent Onboarding & Repository Map

Welcome to **`chai314/-K-NOT_THEORY`**, a formally verified cubic-lattice knot minimal-length project establishing exact minimum polygon lengths up to **$L = 50$ ($N = 48$)** (expandable to $L = 52 / N = 50$) by combining:

1. **Rust Search Engine (`u2rs`)** + **Aeneas → Lean 4 Formal Proofs** (`u2rs-proofs`),
2. **Lean 4 Linear Quandle Separator (`check42` & `L42/Targets.lean`)**, and
3. **PanDMONium**, a zero-cost, untrusted-fork distributed compute platform (Cloudflare Worker + D1 + GitHub Actions + Sigstore Artifact Attestations + append-only `vol/ledger`).

---

## Read Order for New Agents

1. **[ARCHITECTURE.md](ARCHITECTURE.md)** — Exact map of every subsystem, file path, data flow, and ledger layout.
2. **[CONVENTIONS.md](CONVENTIONS.md)** — TCB boundaries, D1 free-tier rules, test commands, Windows/Lean gotchas, and PR hygiene.
3. **[MERGE_SAFETY.md](MERGE_SAFETY.md)** — Mandatory automated & operational gate before merging any patch branch into `main` while volunteer forks are live.

---

## Non-Negotiable Golden Rules

1. **Protect Running Forks (`main` is Production)**:
   - Volunteer forks (`chai314`, `theoryknot69`, `Hrishikesh1104`, `DevvvvvShah`, etc.) auto-sync from `origin/main` via GitHub `merge-upstream` and execute `.github/workflows/vol-run.yml`.
   - **Never push untested or breaking changes directly to `main`.** Develop on a `patch/*` or `feat/*` branch and pass `check_merge_safety.py` + `.github/workflows/patch-safety.yml` first.
   - If a PR changes `u2rs/src/`, `L42Check.lean`, or `L42/Targets.lean`, `vol-build.yml` MUST rebuild & re-pin binaries on `vol/ledger` immediately after merge, and `wrangler deploy` MUST deploy controller changes.
2. **Respect the Aeneas Formal TCB**:
   - **NEVER edit** `research/exact/u2rs/src/{cfg,search,gw3,reducer}.rs` unless you also re-run Aeneas (`u2rs/aeneas.sh`) and update the corresponding Lean 4 proofs on `u2rs-proofs`.
   - `u2rs/src/{main,driver}.rs` are outside the Aeneas kernel (they are Layer-2 runtime glue verified by unit/differential tests and `L42/RangePerm.lean`).
3. **Zero Trust in the Controller & Volunteers**:
   - `vol/ledger` is the append-only source of truth. The Cloudflare Worker + D1 is **outside the soundness TCB** (liveness/scheduling only).
   - Never weaken `vol-collect.yml` or `attest.py` verification (`--deny-self-hosted-runners`, commit ancestry, `campaign` match, `u2rs_sha256`, `check42_sha256`, `total_tasks`, `perm_a`).
4. **D1 Free-Tier Discipline**:
   - Stay well under Cloudflare D1 free limits (5M reads / 100k writes / 100k Worker requests per day).
   - Every new column in `controller/schema.sql` MUST have a matching idempotent `ALTER TABLE ... ADD COLUMN` in `controller/infra/db.mjs` `ensureIndexes()`.
   - Whenever you edit `controller/` modules, rebuild `controller/dist/pandmonium-worker.mjs` with `node research/exact/volunteer/controller/bundle.mjs`.
5. **Know the Two Ledger Roots**:
   - `campaign.json` lives at `research/exact/volunteer/campaigns/<ID>/campaign.json` on `vol/ledger`.
   - Ledger artifacts (`status.json`, `active.ndjson`, `seen_runs.ndjson`, `epochs/`, `attestations/`, `audits.ndjson`, `metrics.ndjson`, `witnesses.ndjson`) live at `research/exact/volunteer/ledger/<ID>/` on `vol/ledger`.

---

## Active Branch & Worktree Topology

| Branch | Purpose | Notes |
| :--- | :--- | :--- |
| `main` | **Production** — live volunteer forks sync here | Keep green & pinned on `vol/ledger` at all times |
| `vol/ledger` | **Append-only proof ledger** (orphan/data branch) | Updated only by `vol-build.yml`, `vol-campaign.yml`, `vol-collect.yml`, `vol-audit.yml` |
| `patch/mission-d-e-and-agent-setup` | Staging branch for Mission D telemetry, Mission E Merkle epochs & Dual-EWMA scheduler, `.agents/`, and merge-safety gate | Merge to `main` only after passing `MERGE_SAFETY.md` |
| `patch/u2rs-proofs-wip` | WIP Aeneas Lean 4 proofs (`Update2`, `Aot`, `WalkGap`, chunked `WalkTablesPrep`/`WalkTables`/`WalkDfs`, `Main`, generalized `M=50`, `L42/RangePerm.lean`) | Isolated in `.wt-proofs` worktree locally |
