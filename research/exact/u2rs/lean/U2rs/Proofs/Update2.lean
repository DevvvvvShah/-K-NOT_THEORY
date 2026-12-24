import U2rs.Proofs.Update2.Part1
import U2rs.Proofs.Update2.Part2
import U2rs.Proofs.Update2.Part3

/-! # (A) Assembly of `update2`, first/last axis invariants `LaOk`/`FaOk`, and `Update2Frame`

This file completes Surface A (`SPRINT.md`):
1. `LaOk s st` and `FaOk s st`: Rust arrays `la[A]` and `fa[A]` track the most headward / most
   tailward signed index on each axis `A < 3` (matching L42's `firstOnAxis` on `st.backL` /
   `st.fwdL`). We prove preservation across `step_push` (head and tail), restoration across
   `step_pop` (via `push_pop_head` / `push_pop_tail`), and direct derivation of the `hla`
   precondition required by `upd_curtain_head` / `upd_curtain_tail`.
2. `Update2Frame` and `WalkFrame`: exact frame predicates showing `update2` leaves all fields
   needed by `Rel`, `Inv`, `LaOk`, `FaOk`, and `step_pop` unchanged (modifying only `obs` at
   slots `≥ s.nobs`, `nobs`, `pend` at row `t`, `npend` at index `t`, `nwit`, `aot_l`, `gw`, `st`,
   and never touching `cdef` or `zr4`).
3. Facts about `AddPost` and the tail (`upd2Tail_spec`).  The statements about a whole run of `update2` are in
   `Refine/Upd2.lean` (runs that return).
-/
