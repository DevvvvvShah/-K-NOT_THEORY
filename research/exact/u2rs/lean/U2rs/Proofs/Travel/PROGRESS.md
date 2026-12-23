# Travel / tour code proofs of rcFast (branch claude/uproof-travel)

All 13 files pass `lf.py verify` (lake build, no sorry, standard axioms).

Top theorems (each: the kernel function does not cut the node of a representative word):
- `-pre1`: Pre1.lean `pre1_ok_spec`
- `-aotc -aotp -ax1d`: Ax1d.lean `aot_ok_full_spec`
- `-tour -hk -hkw`: Tour.lean `tour_ok_spec`
- `cdef` hypothesis of the two above: Owed.lean `owed_spec`
- crossing requirements (`-stair`, `-tau`): Req.lean `planeState_of_rules`

Left: derive the state hypotheses (TNode, PreOK, MultiOK, TourOK, PlaneState, cdef bound) from the search
invariant of the Refine proofs and connect these theorems to the top theorem.
