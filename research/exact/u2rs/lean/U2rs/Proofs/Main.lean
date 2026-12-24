import U2rs.Proofs.Main.Part1
import U2rs.Proofs.Main.Part2
import U2rs.Proofs.Main.Part3
import U2rs.Proofs.Main.Part4
import U2rs.Proofs.Main.Part5

/-! # (C / Main) Final Assembly: `rust_contains_L42_conditional`

This file connects Surfaces A (`Update2`), B (`Aot`), C (`Leaf`, `TreeL42`), and D (`WalkDfs`)
into the top-level containment theorem of `PROOF_PLAN.md`:

    w ∈ (L42.searchPart cfg).out  →  encodeWord w ∈ rustOut cfg

Structure of the proof:
1. `DfsRestore s s'`: exact state-restoration invariant preserved by every `ok` call to
   `step_body`, `dfs`, `dfs_from`, `closing`, and `leaf` (restores `c, allowed, occ, cinf, nh, nt,
   cnt, fa, la, nobs, zr4, rayidx, cdef, nlo, nhi, replay_len, replay, collect_on, split_depth`,
   the active prefix of `pb`/`lb`, parent rows of `pend`/`npend`, parent slots of `obs`, and grows
   `out` monotonically). Proved globally for ALL subtrees (including Rust-only subtrees) via mutual
   fixpoint induction (`dfs_restore_sound`).
2. `leaf_dirs_eq`, `leaf_pos_eq`, `leaf_sound`: connects `Leaf.lean` (`full_ok_model_of_leafOk`,
   `psi_of_leafOk`) to Aeneas's generated `search.Search.leaf`, proving that under the in-scope
   options (`-noreduce`, `-tau 0`, `-cycleaf` off), every word accepted by L42's `closeLeaf` is
   emitted into `s'.out` encoded through `DC`.
3. `step_body_head` / `step_body_tail`: combines `Push.lean`, `Child.lean` / `Geo.lean`, Surface A
   (`update2_head/tail` + `Update2Frame`, consuming Surfaces B & D), and `step_pop` restoration so
   every L42-accepted step is entered with `Rel` preserved and every subtree restores `DfsRestore`.
4. `dfs_head_preserved`, `dfs_from_contains_head`, `dfs_from_contains_tail`, `dfs_contains_L42`:
   induction on L42 fuel `f`, using `TreeL42.dfs_children`, `TreeL42.mem_rust_order` (tail order
   `1,0,3,2,5,4`), `TreeL42.searchPart_no4` (no output word starts with `4 = u`), and
   `Child.count_children_L42` (`chooseSide` agreement).
5. `start_spec`, `run_prefix_loop_spec`, `rust_dfs_contains_L42_conditional`, and `rust_contains_L42_conditional`:
   gives, CONDITIONALLY on the bundles `RefinementHyps` and `PartitionBridge`, both unsplit and partitioned (`collect_prefixes` + `run_prefix`, union over all
   parts `r < M`) containment.
-/
