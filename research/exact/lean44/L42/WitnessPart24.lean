/- Part of the check of L42/Witnesses.lean.  The parts import one another so that they are built one
   after the other: together they need more memory than one Lean process should take. -/
import L42.WitnessPart23

namespace L42

theorem witnessChunk24 : chunkOk 24 = true := by decide +kernel

end L42
