# Bridge: code theorem (U2rs) + maths theorem (L42.MathPath)

Status 2026-12-23: `lake build` here succeeds (no sorry; printed axioms: propext, Classical.choice, Quot.sound).

Run: `cd research/exact/u2rs/bridge && lake build` (uses the packages of `../lean`, builds U2rs if needed).

## Files
- `Bridge/Copies.lean`: every hand copy of a MathPath definition in U2rs is equivalent to its original;
  `FaceWord`, `PlaneOK`, `OuterRulesP`, `Plane4OK` follow from `AllRules`. No mismatch found.
- `Bridge/Join.lean`: `campaign_finds_prime_knot`.
- `Bridge/Bound.lean`: `lower_bound_of_lengths`, `lower_bound_of_finished` (`Sep`, `Finished`).
- `port/`: MathPath, Lean42 and Len52 sources were written for Lean v4.25; these copies repair proof steps for
  v4.36.0 (diff against the originals: proofs only, plus helper lemmas; no definition or kept statement changed).
  `port/extra/PortDiag.lean` redoes the two diagram loops of `L42.Col.diagram` for the new `do` elaborator.
  A change in an original of a ported file is NOT picked up here: re-port it.

## Not covered
- Length 52 and above: `U2rs` has no code theorem for them (6 to 50 are covered, see ../PROOF_STATUS.md).
- `Opts c` leaves `-prime -plane4 -selfc -tau` off: not the full `rcFast` preset.
- Termination; separation of the outputs; `PlanePrime`; `refCheck` for the target.
