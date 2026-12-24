import U2rs.Proofs.Face.Crank.Part1
import U2rs.Proofs.Face.Crank.Part2
import U2rs.Proofs.Face.Crank.Part3

/-! # `-crank`: the crankshaft obligations on the node of a representative word

`upd_crank_spec`: on a state that shows a node of a word with `FaceWord w`, the translated `upd_crank`
terminates without error, returns `true`, changes only `obs`, `pend` (row `t`) and `nobs`, and every obligation
it adds is well formed and has a site that is a vertex of the gap of `w`. -/
