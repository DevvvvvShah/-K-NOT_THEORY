#!/usr/bin/env python3
"""Regenerate RangeCover.lean from lean44/L42/RangePerm.lean.  `--check` fails if it is stale."""
import pathlib, sys
here = pathlib.Path(__file__).resolve().parent
src = (here.parents[3] / 'lean44/L42/RangePerm.lean').read_text(encoding='utf-8')
body = src[src.index('\nnamespace L42.RangePerm\n'):src.index('/-! ### 4. Permuted Interval Cover Theorem')]
body = body[:body.index('/-- Main bijection theorem')] + body[body.index('/-! ### 3.'):]
body = body.replace('namespace L42.RangePerm', 'namespace U2rs.RangeCover')
out = ('''/-! GENERATED from `research/exact/lean44/L42/RangePerm.lean` (sections 1-3, namespace renamed) by
`gen_range_cover.py`; do not edit.  A copy is needed because `L42.RangePerm` declares
`Function.Bijective`, which clashes with Mathlib's, so it cannot be imported next to Aeneas. -/

''' + body + 'end U2rs.RangeCover\n')
dst = here / 'RangeCover.lean'
if '--check' in sys.argv:
    sys.exit(0 if dst.read_text(encoding='utf-8') == out else 'RangeCover.lean is stale')
dst.write_text(out, encoding='utf-8')
