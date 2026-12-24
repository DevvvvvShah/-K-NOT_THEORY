-- D1 tables of the PanDMONium controller (FORKS.md, section 6.2).
-- The controller's state is a schedule, not a record. The ledger on the vol/ledger branch is the record.

-- One row per volunteer fork with the App installed on it.
-- state: active, paused, suspended, removed.
CREATE TABLE IF NOT EXISTS forks (
  installation_id INTEGER PRIMARY KEY,
  repo TEXT UNIQUE,
  owner TEXT,
  state TEXT,
  budget_runs_per_day INTEGER DEFAULT 0, -- 0 = unlimited
  suspended_reason TEXT,
  created TEXT,
  default_branch TEXT DEFAULT 'main',  -- the branch the workflow is started on
  updated TEXT,                        -- last change of state (a paused fork is tried again after 6 hours)
  ewma_campaign TEXT,                  -- campaign id for ewma_tasks_ch / ewma_samples
  ewma_tasks_ch REAL,                  -- per-fork EWMA tasks / core-hour on ewma_campaign
  ewma_mnodes_cs REAL,                 -- campaign-invariant hardware speed (Mnodes / core-sec)
  ewma_cv REAL,                        -- within-sprint VM-to-VM speed CV [0.03, 0.35]
  ewma_eff REAL,                       -- effective compute uptime fraction [0.50, 0.98]
  ewma_samples INTEGER DEFAULT 0       -- completed sprints on ewma_campaign
);

-- One row per set of work units given to a fork.
-- state: dispatched, running, draining (range mode: nothing left to claim, the last tasks are ending),
-- collecting, done, failed, expired.
CREATE TABLE IF NOT EXISTS assignments (
  id TEXT PRIMARY KEY,                 -- random 128-bit hex string
  campaign TEXT,
  repo TEXT,
  wus TEXT,                            -- JSON list of work units, or of ranges "lo:hi" in hand-out order
  state TEXT,
  created TEXT,
  deadline TEXT,
  run_id INTEGER,
  attempts INTEGER,
  outcome TEXT,                        -- JSON, set when the collector has answered
  finished TEXT,
  requests INTEGER DEFAULT 0,          -- progress calls so far (limit 600)
  vms_done INTEGER DEFAULT 0,          -- range-mode atomic counter: completed VMs
  tasks_done INTEGER DEFAULT 0,        -- range-mode atomic counter: completed tasks
  nodes_done INTEGER DEFAULT 0,        -- range-mode atomic counter: total nodes
  cpu_secs INTEGER DEFAULT 0,          -- range-mode atomic counter: total elapsed seconds
  claim_cursor INTEGER DEFAULT 0       -- range mode: how many tasks of wus, in their order, have been handed out
);

-- A fork has at most one active assignment. The database enforces it, so that two cron runs
-- at the same time cannot give one fork two assignments. A draining or collecting one does not block the fork.
-- Migration: the Worker (infra/db.mjs, ensureIndexes) makes this index in an existing database and drops the
-- former one_live_assignment_per_fork; nothing has to be done by hand.
CREATE UNIQUE INDEX IF NOT EXISTS one_active_assignment_per_fork ON assignments(repo)
  WHERE state IN ('dispatched', 'running');

-- A work unit is in at most one live assignment. The assignment row and its live_wus rows are
-- inserted in one batch, so a duplicate work unit makes the whole batch fail and nothing is inserted.
-- The rows are deleted when the assignment ends (done, failed, expired, fork removed).
CREATE TABLE IF NOT EXISTS live_wus (
  campaign TEXT,
  wu INTEGER,
  assignment TEXT,
  PRIMARY KEY (campaign, wu)
);

-- Work units that a fork got accepted (filled by POST /collected). The scheduler does not give them out
-- again while status.json, which can lag behind the ledger by minutes, still lists them as open.
-- A row is deleted when status.json no longer lists its work unit as open. Only the work units that were
-- really accepted are held, not the whole assignment.
CREATE TABLE IF NOT EXISTS accepted (
  campaign TEXT,
  wu INTEGER,
  PRIMARY KEY (campaign, wu)
);

-- One row per assignment that waits for vol-collect.yml: when the collect was started last and how many
-- times it has been started. The scheduler starts it again after 20 minutes without an answer, at most
-- twice; then the assignment fails with "collect did not finish". Deleted when the assignment ends.
CREATE TABLE IF NOT EXISTS collecting (
  assignment TEXT PRIMARY KEY,
  since TEXT,
  dispatches INTEGER
);

-- One row per part of an assignment. state: pending, running, done, failed.
CREATE TABLE IF NOT EXISTS progress (
  assignment TEXT,
  R INTEGER,
  state TEXT,
  seconds REAL,
  nodes INTEGER,
  updated TEXT,
  PRIMARY KEY (assignment, R)
);

-- Range mode: the last answer of POST /claim to each lane of a run (job_id = lane, status = JSON), so that a
-- repeated request gets the same tasks. The workflow_job webhook that filled this table before is ignored now.
CREATE TABLE IF NOT EXISTS jobs (
  assignment TEXT,
  job_id INTEGER,
  status TEXT,
  PRIMARY KEY (assignment, job_id)
);

-- The log shown on the page. Only the last 1000 rows are kept.
CREATE TABLE IF NOT EXISTS events (
  t TEXT,
  kind TEXT,
  detail TEXT
);

-- Operator settings, set on the /admin page: paused, interval_min, campaign, assignment_wus,
-- deadline_hours; and what the controller last saw: last_pass, last_webhook (at most once a minute),
-- last_prune (the daily deletion of old progress and jobs rows).
CREATE TABLE IF NOT EXISTS settings (
  k TEXT PRIMARY KEY,
  v TEXT
);

-- Secondary indexes to prevent full-table scans on D1 (assignments, progress, live_wus).
CREATE INDEX IF NOT EXISTS idx_assignments_campaign_created ON assignments(campaign, created DESC);
CREATE INDEX IF NOT EXISTS idx_assignments_campaign_state ON assignments(campaign, state);
CREATE INDEX IF NOT EXISTS idx_assignments_created ON assignments(created DESC);
CREATE INDEX IF NOT EXISTS idx_assignments_repo_created ON assignments(repo, created DESC);
CREATE INDEX IF NOT EXISTS idx_assignments_state_created ON assignments(state, created);
CREATE INDEX IF NOT EXISTS idx_assignments_state_finished ON assignments(state, finished);
CREATE INDEX IF NOT EXISTS idx_assignments_run_id ON assignments(run_id);
CREATE INDEX IF NOT EXISTS idx_live_wus_assignment ON live_wus(assignment);
CREATE INDEX IF NOT EXISTS idx_progress_asg_state ON progress(assignment, state);
CREATE INDEX IF NOT EXISTS idx_forks_state ON forks(state);
