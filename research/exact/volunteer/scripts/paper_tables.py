#!/usr/bin/env python3
"""LaTeX tables and scaling plots of a range campaign, from its ledger files.

Reads status.json, metrics.ndjson and audits.ndjson of one ledger directory and writes

    <out>/summary.tex   the campaign totals and the credit per account
    <out>/scaling.tex   coverage and CPU time against the date (needs pgfplots)

    python3 paper_tables.py --ledger-dir research/exact/volunteer/ledger/N48 --out figs
"""
from __future__ import annotations

import argparse
import json
from datetime import datetime
from pathlib import Path

_TEX = {"\\": r"\textbackslash{}", "&": r"\&", "%": r"\%", "$": r"\$", "#": r"\#", "_": r"\_",
        "{": r"\{", "}": r"\}", "~": r"\textasciitilde{}", "^": r"\textasciicircum{}"}


def tex(s: object) -> str:
    return "".join(_TEX.get(c, c) for c in str(s))


def _ndjson(path: Path) -> list[dict]:
    if not path.exists():
        return []
    return [json.loads(ln) for ln in path.read_text("utf-8").splitlines() if ln.strip()]


def summary(status: dict, audits: list[dict]) -> str:
    totals = status.get("totals") or {}
    done = status.get("done", status.get("covered_tasks", status.get("accepted", 0)))
    nodes_dict = status.get("nodes") if isinstance(status.get("nodes"), dict) else {}
    total_nodes = status.get("total_nodes", totals.get("nodes", sum(int(v) for v in nodes_dict.values())))
    elapsed_dict = status.get("elapsed_s") if isinstance(status.get("elapsed_s"), dict) else {}
    total_core_s = status.get("total_core_s", totals.get("core_s", 4.0 * sum(float(v) for v in elapsed_dict.values())))
    rows = [
        ("Campaign", status["campaign"]),
        ("Tasks covered", f"{done} of {status['total_tasks']}"),
        ("Chunks", status.get("chunks_accepted", status.get("total_chunks", 0))),
        ("Search nodes", total_nodes),
        ("Surviving words", status.get("total_words", totals.get("words", 0))),
        ("CPU hours", f"{total_core_s / 3600:.2f}"),
        ("Audited chunks", len(audits)),
        ("Audit mismatches", sum(1 for a in audits if not a.get("match", False))),
    ]
    out = [r"\begin{tabular}{lr}", r"\hline"]
    out += [f"{tex(k)} & {tex(v)} \\\\" for k, v in rows]
    out += [r"\hline", r"\end{tabular}", "", r"\begin{tabular}{lrr}", r"\hline",
            r"Account & Tasks & CPU hours \\", r"\hline"]
    cores = status.get("core_s") or {k: 4.0 * float(v) for k, v in elapsed_dict.items()}
    for acc, n in sorted((status.get("credit") or {}).items(), key=lambda kv: (-kv[1], kv[0])):
        out.append(f"{tex(acc)} & {n} & {float(cores.get(acc, 0.0)) / 3600:.2f} \\\\")
    out += [r"\hline", r"\end{tabular}", ""]
    return "\n".join(out)


def scaling(metrics: list[dict]) -> str:
    """Two pgfplots axes: percentage covered and CPU hours, against days since the first row."""
    def when(r: dict) -> datetime:
        return datetime.strptime(r["at"], "%Y-%m-%dT%H:%M:%SZ")

    rows = sorted(metrics, key=when)
    if not rows:
        return "% no metrics rows\n"
    t0 = when(rows[0])
    out = []
    for label, value in (
        ("tasks covered (\\%)", lambda r: 100.0 * r["done"] / max(1, r["total_tasks"])),
        ("CPU hours", lambda r: r["total_core_s"] / 3600.0),
    ):
        coords = " ".join(f"({(when(r) - t0).total_seconds() / 86400:.4f},{value(r):.3f})" for r in rows)
        out += [r"\begin{tikzpicture}", rf"\begin{{axis}}[xlabel={{days}}, ylabel={{{label}}}]",
                rf"\addplot coordinates {{{coords}}};", r"\end{axis}", r"\end{tikzpicture}",
                ""]  # a blank line: the two plots side by side are wider than a page
    return "\n".join(out) + "\n"


def main() -> None:
    p = argparse.ArgumentParser(description=__doc__.splitlines()[0])
    p.add_argument("--ledger-dir", required=True, type=Path)
    p.add_argument("--out", required=True, type=Path)
    a = p.parse_args()
    status = json.loads((a.ledger_dir / "status.json").read_text("utf-8"))
    if "total_tasks" not in status:
        p.error("this is a work-unit campaign; only range-mode campaigns are supported")
    a.out.mkdir(parents=True, exist_ok=True)
    (a.out / "summary.tex").write_text(summary(status, _ndjson(a.ledger_dir / "audits.ndjson")), "utf-8")
    (a.out / "scaling.tex").write_text(scaling(_ndjson(a.ledger_dir / "metrics.ndjson")), "utf-8")


if __name__ == "__main__":
    main()
