"""The ledger: the files of one campaign on the vol/ledger branch.

Layout, under <root>/<campaign>/:
  results.ndjson          results of the retired browser flow (read only; no new lines are written)
  blobs/<wu>/<acc>.json.gz  their submissions, gzipped (read only)
  trusted.ndjson          one line per part run on Actions and made public (appended by audit)
  ringers.json            hidden ringer checks: {hmac_id(R): hmac_canon(R, canon)} (written by audit)
  credit.ndjson           one line per work unit delivered by an attested fork run (vol-collect)
  conflicts.ndjson        one line per attested part whose canon differs from the trusted one
  attestations/<sha256>.json  the verified attestation bundle of an attested run
  state.json              per work unit decisions, plus strikes (rewritten by transition)
  status.json             the public status for the page (rewritten by transition)
"""
from __future__ import annotations

import gzip
import json
import re
from datetime import datetime, timezone
from pathlib import Path

ACCOUNT_RE = re.compile(r"^[a-z0-9-]{1,39}$")


def _ndjson_line(rec: dict) -> str:
    return json.dumps(rec, sort_keys=True, separators=(",", ":")) + "\n"


class Ledger:
    """Reads and writes the files of one campaign.  root is volunteer/ledger."""

    def __init__(self, root: Path, campaign_id: str):
        self.root = Path(root)
        self.campaign_id = campaign_id
        self.dir = self.root / campaign_id

    # --- helpers -------------------------------------------------------------------------------

    def _file(self, name: str) -> Path:
        return self.dir / name

    @staticmethod
    def _read_ndjson(path: Path) -> list[dict]:
        if not path.exists():
            return []
        return [json.loads(line) for line in path.read_text(encoding="utf-8").splitlines() if line.strip()]

    @staticmethod
    def _account(account: str) -> str:
        """The lowercased account name, checked against ^[a-z0-9-]{1,39}$ (ValueError otherwise)."""
        acc = account.lower()
        if not ACCOUNT_RE.match(acc):
            raise ValueError(f"bad account name {account!r}")
        return acc

    # --- results -------------------------------------------------------------------------------

    def results(self) -> list[dict]:
        """All accepted submissions, in the order they were appended."""
        return self._read_ndjson(self._file("results.ndjson"))

    def append_result(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        with open(self._file("results.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    # --- trusted parts -------------------------------------------------------------------------

    def trusted(self) -> dict[int, str]:
        """Part number R -> canon, for the parts run on Actions and made public.  Last line wins."""
        out: dict[int, str] = {}
        for rec in self._read_ndjson(self._file("trusted.ndjson")):
            out[int(rec["R"])] = str(rec["canon"])
        return out

    def append_trusted(self, R: int, canon: str, run_id: str, provenance: dict | None = None) -> None:
        """Record part R as trusted.  provenance says where the canon comes from; it is stored under
        "provenance" and is omitted for the audit runs (how "audit" is then implied).  For a part from
        a fork run it is {how: "attested", fork, run_id, assignment, source_commit, check42_sha256,
        attestation}."""
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = {"R": R, "canon": canon, "run_id": run_id,
               "time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
        if provenance is not None:
            rec["provenance"] = dict(provenance)
        with open(self._file("trusted.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def trusted_records(self) -> list[dict]:
        """The lines of trusted.ndjson, as written."""
        return self._read_ndjson(self._file("trusted.ndjson"))

    # --- credit, conflicts, attestations ------------------------------------------------------

    def credit(self) -> list[dict]:
        """The lines of credit.ndjson: {wu, account, run_id, time}."""
        return self._read_ndjson(self._file("credit.ndjson"))

    def append_credit(self, wu: int, account: str, run_id: str) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = {"wu": wu, "account": self._account(account), "run_id": run_id,
               "time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ")}
        with open(self._file("credit.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def conflicts(self) -> list[dict]:
        """The lines of conflicts.ndjson: {wu, R, trusted, new, fork, run_id, time}."""
        return self._read_ndjson(self._file("conflicts.ndjson"))

    def ranges(self) -> list[dict]:
        """Hot tail rows from legacy `ranges.ndjson` (if present) + `active.ndjson`."""
        return self._read_ndjson(self._file("ranges.ndjson")) + self._read_ndjson(self._file("active.ndjson"))

    def seen_runs(self) -> list[dict]:
        """Lines of seen_runs.ndjson: O(1) dedup records across sealed epochs."""
        return self._read_ndjson(self._file("seen_runs.ndjson"))

    def append_seen_run(self, assignment: str, run_id: str, attestation: str, ranges: list[list[int]]) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = {
            "assignment": assignment,
            "run_id": str(run_id),
            "attestation_sha256": attestation,
            "ranges": ranges,
            "time": datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"),
        }
        with open(self._file("seen_runs.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def has_range_submission(self, assignment: str, run_id: str, attestation: str) -> list[dict]:
        """Return existing range rows matching (assignment, run_id, attestation_sha256) in O(1)
        without decompressing sealed epochs (checks seen_runs.ndjson + active/legacy tail)."""
        run_s = str(run_id)
        for sr in self.seen_runs():
            if (sr.get("assignment") == assignment
                    and str(sr.get("run_id")) == run_s
                    and sr.get("attestation_sha256") == attestation):
                return [{"lo": int(lo), "hi": int(hi)} for lo, hi in (sr.get("ranges") or [])]
        return [
            r for r in self.ranges()
            if r.get("assignment") == assignment
            and str(r.get("run_id")) == run_s
            and (r.get("attestation_sha256") or r.get("attestation")) == attestation
        ]

    def append_range(self, rec: dict) -> bool:
        """Append a verified range record to `active.ndjson`, idempotent on
        (assignment, run_id, attestation_sha256, lo, hi). Returns True if written."""
        self.dir.mkdir(parents=True, exist_ok=True)
        att_id = rec.get("attestation_sha256") or rec.get("attestation")
        key = (rec.get("assignment"), str(rec.get("run_id")), att_id, int(rec["lo"]), int(rec["hi"]))
        for existing in self.ranges():
            ekey = (
                existing.get("assignment"),
                str(existing.get("run_id")),
                existing.get("attestation_sha256") or existing.get("attestation"),
                int(existing["lo"]),
                int(existing["hi"]),
            )
            if ekey == key:
                return False
        rec = dict(rec, time=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        with open(self._file("active.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))
        return True

    def witnesses(self) -> list[dict]:
        """The lines of witnesses.ndjson: quarantined counterexample runs (ok=false)."""
        return self._read_ndjson(self._file("witnesses.ndjson"))

    def append_witness(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = dict(rec, time=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        with open(self._file("witnesses.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def audits(self) -> list[dict]:
        """The lines of audits.ndjson: range-mode stratified audit records."""
        return self._read_ndjson(self._file("audits.ndjson"))

    def append_audit(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        if "at" not in rec:
            rec = dict(rec, at=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        with open(self._file("audits.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def metrics(self) -> list[dict]:
        """The lines of metrics.ndjson: time-series snapshots for paper plots."""
        return self._read_ndjson(self._file("metrics.ndjson"))

    def append_metrics(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        with open(self._file("metrics.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def append_conflict(self, rec: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        rec = dict(rec, time=datetime.now(timezone.utc).strftime("%Y-%m-%dT%H:%M:%SZ"))
        with open(self._file("conflicts.ndjson"), "a", encoding="utf-8") as f:
            f.write(_ndjson_line(rec))

    def record_range_conflict(self, lo: int, hi: int, owners: list[str]) -> None:
        """One conflicts.ndjson line per disagreeing range of a range_quorum campaign."""
        for r in self.conflicts():
            if r.get("kind") == "range_quorum_mismatch" and r.get("lo") == lo and r.get("hi") == hi:
                return
        self.append_conflict({"kind": "range_quorum_mismatch", "lo": lo, "hi": hi, "owners": owners})

    def has_attestation(self, sha256: str) -> bool:
        """Check both sharded `attestations/<ab>/<sha256>.json` and legacy `attestations/<sha256>.json`."""
        if not re.fullmatch(r"[0-9a-f]{64}", sha256):
            return False
        sharded = self.dir / "attestations" / sha256[:2] / f"{sha256}.json"
        legacy = self.dir / "attestations" / f"{sha256}.json"
        return sharded.exists() or legacy.exists()

    def write_attestation(self, sha256: str, bundle: dict) -> Path:
        """Store a verified attestation bundle as sharded attestations/<ab>/<sha256>.json."""
        if not re.fullmatch(r"[0-9a-f]{64}", sha256):
            raise ValueError("bad bundle hash")
        path = self.dir / "attestations" / sha256[:2] / f"{sha256}.json"
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_text(json.dumps(bundle, sort_keys=True, separators=(",", ":")) + "\n", encoding="utf-8")
        return path

    # --- ringers -------------------------------------------------------------------------------

    def ringers(self) -> dict[str, str]:
        """hmac_id -> hmac_canon for every ringer that has been built.  Empty if none."""
        path = self._file("ringers.json")
        if not path.exists():
            return {}
        return {str(k): str(v) for k, v in json.loads(path.read_text(encoding="utf-8")).items()}

    def set_ringer(self, hid: str, hcanon: str) -> None:
        r = self.ringers()
        r[hid] = hcanon
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("ringers.json").write_text(json.dumps(r, sort_keys=True, indent=1) + "\n", encoding="utf-8")

    # --- blobs ---------------------------------------------------------------------------------

    def blob_path(self, wu: int, account: str) -> Path:
        return self.dir / "blobs" / str(wu) / f"{self._account(account)}.json.gz"

    def write_blob(self, wu: int, account: str, submission_json: dict) -> Path:
        """Store the submission as gzip of its JSON.  mtime is 0, so the bytes are reproducible."""
        path = self.blob_path(wu, account)
        path.parent.mkdir(parents=True, exist_ok=True)
        data = json.dumps(submission_json, separators=(",", ":")).encode("utf-8")
        path.write_bytes(gzip.compress(data, mtime=0))
        return path

    def read_blob(self, wu: int, account: str) -> dict:
        return json.loads(gzip.decompress(self.blob_path(wu, account).read_bytes()).decode("utf-8"))

    # --- state and status ----------------------------------------------------------------------

    def read_state(self) -> dict | None:
        """The last state written by transition, or None if transition has not run."""
        path = self._file("state.json")
        return json.loads(path.read_text(encoding="utf-8")) if path.exists() else None

    def write_state(self, state: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("state.json").write_text(json.dumps(state, sort_keys=True, indent=1) + "\n", encoding="utf-8")

    def write_status(self, status: dict) -> None:
        self.dir.mkdir(parents=True, exist_ok=True)
        self._file("status.json").write_text(json.dumps(status, sort_keys=True, indent=1) + "\n", encoding="utf-8")
