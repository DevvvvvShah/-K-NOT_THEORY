# prime / stair / plane4: phases 1 to 3 of plan/02_prime.md

Done, without `sorry`:
- `Plane/Undo.lean`: every `ok` run gives the plane fields back (`prime_in_inv`, `closing_keeps`, `leaf_keeps_any`,
  `face_frame_any`).
- `Refine/Restore.lean`, `Refine/TestsGw.lean`: the restore side no longer uses `Opts.prime` or `Opts.plane4`
  (`Kept` has a new field `plane`).
- `Plane/NodeInv.lean`: `PrimeWord`, `PlaneInv`, `PlaneAt`, `planeInv_root`, `planeAt_step`, `planeAt_face`,
  `planeAt_cdef`, `planeState_of_inv`.

Differences from the plan:
- The skeleton's third clause of `prime_in_inv` was false for a cut step: `step_prime_out` after a cut undoes a
  second time (`crs` goes down again). It now holds under `pv.ok = true`, the only case Rust calls it in.
- `leaf_keeps_any` (from plan/03_skeleton_Frame.lean) is copied into `Plane/Undo.lean`, so `leaf_plane` and
  `closing_keeps` need no `tau = 0`.

Left: phase 4 (wiring `Opts`, `WordHyps`, `NodeInv`), then the bridge. `U2rs.lean` does not yet import
`Plane.NodeInv` (`Plane.Undo` comes in through `Refine.TestsGw`).
