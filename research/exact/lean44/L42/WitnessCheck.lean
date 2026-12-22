/- L42.WitnessCheck — the Boolean check of L42/Witnesses.lean. -/
import L42.WitnessData

namespace L42
open L42.Col Lean42.Spec

/-- the word is a polygon with `t.L` edges and every certificate proves an allowed count -/
def witnessOk (t : Target) (w : Witness) : Bool :=
  decide (IsPolygon w.word) && w.word.length == t.L &&
    match firstDiagram w.word with
    | none => false
    | some cs =>
      w.certs.length == t.qs.length && (t.qs.zip w.certs).all fun p =>
        decide (0 < p.1.1.p) && certOk p.1.1.p (p.1.1.k * cs.length) (qRows p.1.1 cs) p.2.1 p.2.2.1 p.2.2.2 &&
          p.1.2.contains (p.1.1.p ^ p.2.1.length)

/-- the one target for which no polygon of length L has been found yet -/
def unwitnessed : String := "3_1#-5_2"

def entryOk (t : Target) : Option Witness → Bool
  | some w => witnessOk t w
  | none => t.name == unwitnessed

/-- the check on the four pairs from 4 k; one kernel evaluation of all of them needs too much memory -/
def chunkOk (k : Nat) : Bool := (((targets.zip witnesses).drop (4 * k)).take 4).all fun p => entryOk p.1 p.2

end L42
