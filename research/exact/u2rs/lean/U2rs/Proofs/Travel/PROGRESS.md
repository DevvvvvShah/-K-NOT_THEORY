# Travel / tour code proofs (branch claude/uproof-travel)

Checked (lake build, axioms standard):
- Pre1.lean `pre1_ok_spec`: `pre1_ok` returns true (with `-aotc`, ray obligation).
- Need3.lean `need3_gap_spec`: `need3` without `-ax1d` stays within the gap.
- Plane.lean `owed_plane_spec`; AotRc.lean `plane_route_need_spec`, `aot_ok_rc_spec` (`-aotc`, `-aotp`).
- Req.lean `planeState_of_rules`: crossing requirements from PlaneOK, OuterRules.
- TravelMath.lean: copy of `route`, `tree`. Prim.lean `mst_ok_spec`. HK.lean `hk_len_spec`.
- TourMaths.lean `gap_spans`, `gap_route`.

Left:
- Tour.lean: helpers check (single_site, mst_ready, hk_ready, the `-hkw` take/insert/cost specs); left: `tour_ok` itself.
- `-ax1d` (`need3_ax1d`, `ax1d_collect`, `ax1d_best`; maths: `window` in MathPath/Travel.lean).
- `owed` (justifies the hypothesis `cdef[q] <= gap letters` of the `-aotc` theorems).
- Deriving PreOK / MultiOK / TourOK / PlaneState hypotheses from the search invariant.

Check with: python3 research/exact/u2rs/tools/leanfast/lf.py file|check|verify (see tools/leanfast/README.md).
