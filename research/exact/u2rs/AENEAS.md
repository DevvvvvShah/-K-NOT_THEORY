# The Rust search through Charon and Aeneas

> **Proof plan.** The proof plan and its status are in `PROOF_PLAN.md`. That file is the authority.
> Target: every word that L42 outputs is output by the Rust run with the in-scope options.

Status on 2026-12-03. This note says what was translated, what had to change in the Rust, which
axioms the Lean code uses, and where the proof stands.

## What was done

The kernel of `u2rs` (`src/search.rs`, `gw3.rs`, `reducer.rs`, `cfg.rs`) is a library crate
(`src/lib.rs`). The binary (`main.rs`, `driver.rs`) uses it. Threads and I/O are only in the binary.

`./aeneas.sh` runs Charon (`charon cargo --preset=aeneas --start-from crate -- --lib`) and then Aeneas
(`-backend lean -split-files`). A full run takes about 5 minutes and about 10 GB peak memory. Run nothing
else beside it.

Aeneas translates the whole kernel with no error. The output is `lean/U2rs/Types.lean` (304 lines) and
`lean/U2rs/Funs.lean` (24,459 lines). Both files are committed. `./check_generated.sh` regenerates them in a
scratch directory and compares them with the committed files. The Lean project builds on Lean v4.36.0 with
the Aeneas Lean library. See `lean/README.md`.

The Rust computes what it computed before the rewrites. `./difftest.sh` prints ALL IDENTICAL (byte-identical
output to the C++ `enum_u.cpp`, 24 cases). At n = 30, one thread, production flags, the translated kernel
runs in 4.6 to 4.9 s. At commit e4bab208 it ran in 5.7 to 6.2 s. So the rewrites did not slow it down
(`PROOF_PLAN.md`, M1).

## What Aeneas could not take, and what was done

Aeneas translates loops and recursion, but several constructs fail. Each was rewritten without changing
the computation.

| Construct | Aeneas error | Rewrite |
|---|---|---|
| `return`, `break`, `continue` inside a loop, especially nested | "Returns inside of nested loops", "Continue to outer loops", "Breaks to outer loops" | A flag (`ok`, `found`, `done`, `res`) in the loop condition. Functions: `w3_dfsc`, `wit_pass`, `wit_genuine`, `tau_dec`, `tau_leaf_cut`, `full_ok`, `cyc_ok`, `mst_ok`, `update2`, `gw_collect`, reducer. |
| A loop nested in a loop, both reading or writing `self.field[..]` (arrays in `Search`, `Vec<Ob>`, `Vec<[i32; N]>`) | "Unimplemented", "Not implemented yet", "Could not match the contexts", "Could not compute a loop fixed point" | The inner loop became a function of its own (`find_site`, `ob_fine`, `free_nbrs`, `prim_pick`, `prim_relax`, `hkw_take`, `hkw_insert`, `gw_dominated`, `gw_insert_keep`, ...). Reads through `self.obs[o]` or `self.ws[i][j]` in a loop go through small getters (`ob_cnt`, `ob_site`, `ws_get`, `ws_set`). |
| A loop that carries two values updated by `if c < best { best = c; pos = q }`, with a call in the body | "Could not compute a loop fixed point" | A tail recursion (`best_pos_from`). Other loops with early exit also became tail recursions (`find_site`, `obs_fine_from`, `keep_shift`, `pad_lanes`). |
| A recursive call inside a loop (`w3_dfsc` calls itself in a loop over its children) | Lean: "Could not prove ... to be monotone in its recursive calls" | The loop over the children became the recursions `w3_children` and `w3_root_children`. |
| A loop that calls a function which calls back into the loop's caller (`dfs` / `step_body`) | Found in the M1 work (see `PROOF_PLAN.md`) | A tail recursion (`dfs_from`) in place of the child loop. |
| A reference into a `Vec` held across a loop (`let ob = &self.obs[i]`) | "Could not match the contexts" | Copy the needed fields first. |
| One very large function (`gwalk3_body`, `update2`) | Aeneas ran out of memory or time | Split into phases: `gw_collect`, `gw_dominate`, `gw_entries`, `gw_sites`, `gw_finish`; `upd_curtain`, `upd_psi`, `upd_crank`, `upd_tau`. |
| A Bool result built as `let ok = if a == b { ... }` | Lean elaborates the value as a `Prop`, not a `Bool` | Build the Bool by assignments: `let mut ok = true;` and then `ok = false` where a test fails. |
| `u64::MAX`, `!0u64`, and shifts by an `i32` amount | Not accepted by the translation | Helpers with the same meaning: `shl1`, `shr64` (`cfg.rs`), `win_mask` (`search.rs`). |
| A long chain of early returns in one function (`step_body`, about 20 returns; it ran Charon out of memory) | Charon or Aeneas run out of memory or time | Split the chain into phases, each a function of its own: `step_prune`, `step_nf_ok`, `step_geom_ok`, `step_start_ok`, `step_prime_in`, `step_prime_out`, `step_push`, `step_pop`, `step_face`, `step_tests`, `step_w`. |

`quick.sh f1 f2 ...` translates only the named functions (all others opaque, in a scratch copy). A check takes
10 to 60 seconds. This is how the rewrites were done one by one.

The marks `#[charon::opaque]` act only when `aeneas.sh` sets `--cfg charon`. A normal `cargo build` ignores them.
No mark is in the sources now.

## No opaque functions

Every Rust function of the kernel is translated. The ten functions that were opaque earlier are now
translated and split: `step_body`, `leaf`, `count_children`, `need3`, `full_ok`, `cyc_ok`, `wit_genuine`,
`wit_pass`, `w_prep_bv` and `wc_prep`. Their parts are separate Rust functions. For example, `need3` is
now `need3_lo`, `need3_hi`, `need3_trav`, `need3_ax1d` and `need3_multi`. `full_ok` and `cyc_ok` are
split too (`full_*` and `cyc_*` functions). `PROOF_PLAN.md` (M1) lists the new functions.

The search tree is no longer behind an axiom. `dfs`, `run_prefix` and `collect_prefixes` are translated
and depend only on the three standard axioms (see below).

## Axioms in the generated code

`lean/axioms.txt` (output of 2026-12-03) lists seven top-level functions. Each depends only on `propext`,
`Classical.choice` and `Quot.sound`:

- `dfs`, `run_prefix`, `collect_prefixes` (`u2rs.search.Search`),
- `update2` (`u2rs.search.Search`), `tour_ok` (`u2rs.search.Search`),
- `gwalk3` (`u2rs.gw3.Search`), `reducible` (`u2rs.reducer.Reducer`).

There are no other axioms in the Lean output.

The standard library functions the kernel uses are definitions, not axioms. They are in
`lean/U2rs/FunsExternal.lean`, which `Funs.lean` imports. That file has no `axiom`. Its definitions are:
`core.num.I16.abs`, `core.num.I32.abs`, `core.num.U64.count_ones`, `core.num.U64.trailing_zeros`,
`core.num.Usize.trailing_zeros`, `core.panicking.panic_bounds_check` and `alloc.vec.Vec.clear`. The file
`lean/U2rs/Proofs/StdSpecs.lean` proves that they agree with Rust. For example:
`i32_abs_spec` (abs overflows exactly on MIN), `u64_trailing_zeros_spec` (the lowest set bit, and 64 for 0),
`u64_count_ones_spec` (counts the set bits), `vec_clear_spec` (gives the empty vector) and
`panic_bounds_check_fails`.

`lean/U2rs/FunsExternal_Template.lean` is the file Aeneas writes. It still declares seven axioms. The
project does not build against it.

## Proof status

The proof pieces are in `lean/U2rs/Proofs/`: `Geometry.lean`, `Basic.lean`, `Push.lean` (occupancy and
undo), `Rel.lean`, `Cheap.lean` and `StdSpecs.lean`. `Cheap.lean` is still in progress: its
`child_count_ok_spec` is a `sorry`. `PROOF_PLAN.md`, section "M3 progress", says what is proved and where
the next piece starts.

## Next steps

The next steps are in `PROOF_PLAN.md`, section "M3: what comes next" and "M3 progress".
