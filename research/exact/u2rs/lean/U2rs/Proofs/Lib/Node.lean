import U2rs.Proofs.Lib.Node.Part1
import U2rs.Proofs.Lib.Node.Part2
import U2rs.Proofs.Lib.Node.Part3
import U2rs.Proofs.Lib.Node.Part4

/-! # `-lib`, node form: `upd_lib` on the node of a representative word

`upd_lib_spec`: on a state that shows the node of a word `w` satisfying the hypotheses of `libTable_holds`, the
translated `upd_lib` terminates without error, returns `true`, changes only `obs`, `pend` (row `t`) and `nobs`, and
every obligation it adds has a site that is a vertex of the gap of `w`. -/
