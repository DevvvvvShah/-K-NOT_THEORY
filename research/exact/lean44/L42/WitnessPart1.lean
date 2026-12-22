/- Part of the check of L42/Witnesses.lean.  The parts import one another so that they are built one
   after the other: together they need more memory than one Lean process should take. -/
import L42.WitnessPart0

namespace L42

theorem witnessChunk1 : chunkOk 1 = true := by decide +kernel

end L42
