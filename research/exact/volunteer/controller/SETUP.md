# Setting up PanDMONium for `chai314/-K-NOT_THEORY`

Step-by-step setup guide for deploying the PanDMONium decentralized fork-driven compute controller on a fresh Cloudflare account and GitHub App owned by `chai314`. The full protocol design is in [`../spec/FORKS.md`](../spec/FORKS.md).

Nothing secret goes into the repository. All secrets are entered directly into the Cloudflare and GitHub dashboards (or via `wrangler secret put`).

---

## Prerequisites

1. **Commit (if needed) and push `main` to `origin`** (`https://github.com/chai314/-K-NOT_THEORY/`):
   ```powershell
   git add .github/workflows/vol-collect.yml .github/workflows/vol-run.yml research/exact/site/index.html research/exact/volunteer/
   git commit -m "PanDMONium: retarget to chai314/-K-NOT_THEORY, link /compute/, update SETUP.md"
   git push origin main
   ```
   *(If `main` has no uncommitted changes, just run `git push origin main`.)*
2. **Enable GitHub Pages** on `chai314/-K-NOT_THEORY`:
   - Repository → **Settings** → **Pages** → **Build and deployment** → **Source: GitHub Actions**.
   - Confirm `.github/workflows/pages.yml` deploys:
     - `https://chai314.github.io/-K-NOT_THEORY/` (redirects to `/site/`, which links to `../compute/`)
     - `https://chai314.github.io/-K-NOT_THEORY/compute/` (live PanDMONium volunteer dashboard)
3. **Seed and push the `vol/ledger` branch** (used by `vol-collect.yml` and `vol-campaign.yml` to store campaign definitions and attested results) — no branch switch needed:
   ```powershell
   git push origin upstream/vol/ledger:refs/heads/vol/ledger
   ```
   *(If starting a brand-new empty ledger instead of copying `upstream/vol/ledger`, create `vol/ledger` from `main` and initialize campaigns via the `/admin` panel in Step 7.)*

---

## Step 1: Create the Cloudflare D1 Database and Worker

1. **Create D1 database**:
   - Cloudflare Dashboard → **Storage & Databases** → **D1** → **Create database**.
   - Name: `pandmonium`.
   - Copy the **Database ID** (you will paste it into `wrangler.toml` in Step 6 if deploying via CLI).
   - Open the database → **Console** tab → paste the entire contents of `research/exact/volunteer/controller/schema.sql` → **Execute**.
2. **Create Worker**:
   - Cloudflare Dashboard → **Workers & Pages** → **Create** → **Worker**.
   - Name: `pandmonium-controller`.
   - Deploy the default template, then click **Edit code**, replace everything with the contents of `research/exact/volunteer/controller/dist/pandmonium-worker.mjs`, and click **Deploy**.
   - *(CLI alternative: run `npx wrangler deploy` from `research/exact/volunteer/controller/` after filling in `wrangler.toml`.)*
   - Note your Worker URL (no trailing slash), e.g.:
     ```text
     https://pandmonium-controller.chai-piequals3.workers.dev
     ```
3. **Bind D1 to the Worker**:
   - Worker → **Settings** → **Bindings** → **Add** → **D1 database**.
   - Variable name: `DB`
   - Database: `pandmonium`
4. **Add Cron Trigger**:
   - Worker → **Settings** → **Trigger Events** → **Add Cron Trigger**.
   - Schedule: `*/15 * * * *` (every 15 minutes — ~96 runs/day out of the 100,000/day free limit; `*/30 * * * *` or `*/5 * * * *` also work since webhooks already trigger scheduling immediately).

---

## Step 2: Create and Install the GitHub App

On GitHub (`chai314`): **Settings** → **Developer settings** → **GitHub Apps** → **New GitHub App**.

*(GitHub App names are globally unique. If `PanDMONium` is taken, use `PanDMONium Runner` and note the slug `pandmonium-runner`.)*

| Field | Value |
|---|---|
| GitHub App name | `PanDMONium` (or `PanDMONium Runner`) |
| Homepage URL | `https://chai314.github.io/-K-NOT_THEORY/compute/` |
| Callback URL | *(leave empty)* |
| Setup URL | `https://chai314.github.io/-K-NOT_THEORY/compute/?installed=1` (tick **Redirect on update**) |
| Request user authorization (OAuth) during installation | unticked |
| Webhook → Active | ticked |
| Webhook URL | `https://pandmonium-controller.chai-piequals3.workers.dev/webhook` |
| Webhook secret | a long random string (save as `WEBHOOK_SECRET` for Step 4) |
| Repository permissions | **Actions: Read and write**, **Metadata: Read-only** *(optional for auto-syncing forks: **Contents: Read and write**, **Workflows: Read and write**)* |
| Subscribe to events | **Workflow run**, **Workflow job** *(optional for auto-syncing forks on push to `main`: **Push**)* |
| Where can this GitHub App be installed? | **Any account** |

After clicking **Create GitHub App**:
1. Record the **App ID** (integer at the top of the page).
2. Under **Private keys**, click **Generate a private key** to download the `.pem` file.
   - The Worker accepts both PKCS#1 (`BEGIN RSA PRIVATE KEY`) and PKCS#8 (`BEGIN PRIVATE KEY`).
   - Do **not** upload this file to any online converter.
3. **Install the App on the main repository only**:
   - On the App page → **Install App** → choose `chai314` → **Only select repositories** → select `chai314/-K-NOT_THEORY`.

---

## Step 3: *(Optional)* Zero Trust — Not Needed with `ADMIN_TOKEN`

You can **skip Cloudflare Zero Trust** completely (no card/bank details needed). Instead, set an `ADMIN_TOKEN` secret on the Worker in Step 4:

- Opening `https://pandmonium-controller.chai-piequals3.workers.dev/admin` shows a password prompt for `ADMIN_TOKEN`.
- Entering the secret sets an `HttpOnly; Secure; SameSite=Strict` session cookie (stored as a SHA-256 hash — rotating `ADMIN_TOKEN` immediately logs out all browsers).
- You can also call `/admin/api/*` with `Authorization: Bearer <ADMIN_TOKEN>` and `X-Admin: 1`.
- Cloudflare Access (`ACCESS_TEAM`, `ACCESS_AUD`, `ADMIN_EMAILS`) remains supported if you ever choose to add it later.

---

## Step 4: Set Cloudflare Worker Variables and Secrets

Worker (`pandmonium-controller`) → **Settings** → **Variables and Secrets**.

### Plain-text variables

| Name | Value |
|---|---|
| `REPO` | `chai314/-K-NOT_THEORY` |
| `APP_ID` | App ID from Step 2 |
| `CONTROLLER_URL` | `https://pandmonium-controller.chai-piequals3.workers.dev` *(no trailing `/`)* |
| `CAMPAIGN_URL` | `https://raw.githubusercontent.com/chai314/-K-NOT_THEORY/vol/ledger/research/exact/volunteer/campaigns/N36-pilot/campaign.json` |
| `STATUS_URL` | `https://raw.githubusercontent.com/chai314/-K-NOT_THEORY/vol/ledger/research/exact/volunteer/ledger/N36-pilot/status.json` |
| `ACCESS_TEAM` | *(optional — leave blank if skipping Zero Trust)* |
| `ACCESS_AUD` | *(optional — leave blank if skipping Zero Trust)* |
| `ADMIN_EMAILS` | *(optional — leave blank if skipping Zero Trust)* |

### Secrets

Generate a fresh random string for `COLLECTOR_TOKEN` (reuse the exact same value in Step 5 as `VOL_CONTROLLER_TOKEN`).

| Name | Value |
|---|---|
| `ADMIN_TOKEN` | new long random secret used to sign in to `/admin` |
| `APP_PRIVATE_KEY` | full contents of the `.pem` file from Step 2 (including BEGIN/END lines) |
| `WEBHOOK_SECRET` | webhook secret from Step 2 |
| `COLLECTOR_TOKEN` | new long random string |
| `ALERT_WEBHOOK` | *(optional)* Discord or Slack incoming-webhook URL for alerts |

---

## Step 5: Set GitHub Repository Actions Variables and Secrets

On `chai314/-K-NOT_THEORY` → **Settings** → **Secrets and variables** → **Actions**.

| Kind | Name | Value |
|---|---|---|
| Variable | `VOL_APP_ID` | App ID from Step 2 |
| Variable | `VOL_CONTROLLER_URL` | `https://pandmonium-controller.chai-piequals3.workers.dev` *(no trailing `/`)* |
| Secret | `VOL_APP_KEY` | full contents of the `.pem` file from Step 2 |
| Secret | `VOL_CONTROLLER_TOKEN` | exact same string as `COLLECTOR_TOKEN` in Step 4 |
| Secret | `VOL_SECRET` | random secret used by `vol-audit.yml` |

---

## Step 6: Update Live URLs in the Repository and Push

1. In `research/exact/volunteer/web/js/config.js`:
   - Replace `CONTROLLER_URL` with your live Worker URL (no trailing `/`).
   - If you had to use the fallback App name (`PanDMONium Runner`), change `APP_SLUG` from `'pandmonium'` to `'pandmonium-runner'`.
2. In `research/exact/volunteer/controller/wrangler.toml`:
   - Replace `database_id`, `CONTROLLER_URL`, and `APP_ID` placeholders (optional if deploying purely through the dashboard, recommended for keeping repo config in sync).
3. Commit and push to `main`. GitHub Actions (`pages.yml`) will automatically publish the updated `/compute/` dashboard.

---

## Step 7: Start a Search (1-Click) and Test on a Fork

No manual GitHub Actions runs or SHA/URL copy-pasting needed.

### 7A. Open `/admin` and click **Start search**
1. Open `https://pandmonium-controller.chai-piequals3.workers.dev/admin` and sign in with your `ADMIN_TOKEN`.
2. Expand **Setup check** if it opened automatically — fix any red `✗` before starting.
3. In the **Start a Search** card at the top:
   - Pick a preset (`DRYRUN (N=24)`, `N=36`, `N=42`, `N=48`, `N=50`) or type any `N` (`4..60`).
   - Click **`Start search (N=…)`**.
   - What happens automatically:
     - If the campaign is already open and pinned, work is dispatched to healthy forks **immediately**.
     - Otherwise, the controller dispatches `vol-build.yml` (idempotent — reuses an existing `check42-<commit12>` release in ~10s if already built, or builds once in ~5–10m), auto-creates/pins the campaign on `vol/ledger`, and starts scheduling forks as soon as the webhook fires.

### 7B. Connect a fork (end-to-end test)
1. Sign in to a **second GitHub account** (or ask a friend).
2. Open `https://github.com/chai314/-K-NOT_THEORY/fork` and click **Create fork** (must be **public**).
3. In the fork, click the **Actions** tab → **I understand my workflows, go ahead and enable them**.
4. Install the GitHub App on that fork only:
   - Open `https://github.com/apps/pandmonium-runner/installations/new`
   - Choose the second account → **Only select repositories** → pick `<second-account>/-K-NOT_THEORY` → **Install**.
5. Back in `/admin`:
   - Confirm the fork appears under **Fork Health** as `Healthy` (click **Check** if needed).
   - Click **Dry run** on that fork to test a single N=24 part (~1 min), or let the scheduler assign open work units from your active search.
6. Watch the live loop complete automatically:
   1. **Fork's Actions tab**: `vol-run` runs and uploads an attested `result.json`.
   2. **`chai314/-K-NOT_THEORY` Actions tab**: `vol-collect` verifies the attestation and commits to `vol/ledger`.
   3. **Live dashboard**: `https://chai314.github.io/-K-NOT_THEORY/compute/` updates automatically.

### Volunteer Credit Badge

Once active, any contributor can embed their live work-unit count in Markdown:

```markdown
![PanDMONium work units](https://pandmonium-controller.chai-piequals3.workers.dev/badge/<GITHUB-USER>.svg)
```
