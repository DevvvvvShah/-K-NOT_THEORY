/- Part of the check of L42/Witnesses.lean.  The parts import one another so that they are built one
   after the other: together they need more memory than one Lean process should take. -/
import L42.WitnessPart17

namespace L42

theorem witnessChunk18 : chunkOk 18 = true := by decide +kernel

end L42
