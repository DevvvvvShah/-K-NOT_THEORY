# Proof plan: the Rust search outputs every word of the Lean search L42

Status on 2026-12-03. M0, M1 and M2 are done. M3 (refinement proof) is started: pieces (a) and (b) below are
proved (see "M3 progress"). M4 is not started.

## Target

For a Lean configuration `cfg` (`N`, `split`, `M`, `r`, `lo`, `hi`, `lim`, `plane`, `aotp`; `face` off) and the
Rust run `rustOut cfg` with the options below:

    w ∈ (searchPart cfg).out  →  w ∈ rustOut cfg      (taken over all parts r, see "Parts")

With `L42.SP.Main.shortest_found` this gives: every minimal polygon of the knot class is in the Rust output.
A Rust run whose every output word passes `sepW` gives the lower bound of `check42`. The corollary in the style of
`no_short2` will be stated for the Rust output, and `#print axioms` must show only `propext`, `Classical.choice`,
`Quot.sound`.

## The in-scope Rust option set (decided in M2)

    u2rs N -mstonly -noreduce -notour -tau 0 -threads 1 -aot -aotm -alt 4 -adapt 1 -split S [-prime [-aotp]]
           [-walk LO HI -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 -gwlim L] -part R M

| L42 field | Rust option | remark |
|---|---|---|
| `N` | positional `N` | even, 4..48 |
| `split` | `-split S` | Rust clamps to `[1, N-2]` |
| `M`, `r` | `-part R M` | the partitions differ (see Parts) |
| `gwLo`, `gwHi` | `-walk LO HI` (needs `-gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2`) | off in L42 = `lo > hi`; off in Rust = no `-walk` |
| `gwLim` | `-gwlim L` | the budgets count different things (L42 `cnt` per call, Rust `w_states`); to be proved |
| `plane` | `-prime` | the Lemma 3 rule; NOT `-plane4`, NOT `-aotc` |
| `aotp` | `-aotp` (needs `-prime`) | L42 `(plane=0, aotp=1)` has no Rust counterpart |
| `face` | none | out of scope (E1) |
| (always on in L42) `aotOk`, `multiNeed` | `-aot -aotm` | |

Why each fixed option:

* `-mstonly`: `main.rs` refuses to run without it. It selects the spanning-tree branch of the tour test.
* `-tau 0`: switches off both mirror cuts of Rust (`upd_tau` on prefixes and `tau_leaf_cut` on finished words).
  Rust then keeps both words of a mirror pair, as L42 does. L42's tau ray obligations are not used by Rust
  (a weaker prune, which is fine for containment). `-notauleaf` (new, default unchanged) switches off the leaf cut only;
  it alone is not enough (the prefix cut `upd_tau` drops the same words).
* `-noreduce`: the leaf reducer drops words that have a shorter polygon of the same type. L42 has no reducer.
* `-notour` (new, default unchanged): skips `tour_ok`, the spanning-tree / Held-Karp bound, which L42 does not have.
* `-w3ent 2 -w3nb 4 -w3inc 2 -gwv 1 -walkc 2`: mandatory with `-walk` (main.rs). They are the production walk
  settings; L42's `gwDfs` was written to mirror them. `-w3inc 2` (walk witnesses) has no separate L42 counterpart:
  to be checked in M3 (it can only skip a walk search whose result is known).

## Empirical gate (M2): result

`scaffold/l42diff.sh all` compares the word sets, union over parts (M = 2, split 8), n = 20, 22, 24, 26, 28, with the walk
off and on, for `(plane, aotp)` in `(0,0) (1,0) (1,1)`. Result: Rust ⊇ L42 everywhere; no L42 word is missing.
n = 20, 22: both sets are empty. n = 24: L42 37, Rust 56. n = 26: 108 and 168. n = 28: 467 and 712. Plane and aotp do not
change the counts at these lengths, so the plane/aotp rows test little. `scaffold/l42diff_result.txt` has the lines.

Re-run with `-notour` (n = 26 plane 1 aotp 1, n = 28 plane 0, walk on): same counts, still a superset.
n = 30 (split 8, M = 4, walk 8..17, lim 100000, all parts, one thread, in-scope options): L42 1715 words, Rust 2782, none
missing. Time: `search42` 61 s (part 0) + 120 s (parts 1 to 3) = 181 s; Rust 17.5 s (all four parts). The in-scope Rust run is
about 10 times faster than `search42` (single thread each), though it prunes less than the production Rust run.

Walk OFF (same options, no `-walk`), n = 30, all 4 parts, one thread: 397 s, the same 2782 words. That is 2.2 times
SLOWER than `search42` with its walk on (181 s). So the walk-off Rust run is not worth proving: the walk search
(`gw3.rs`, extension "E4: walk off" does not pay) must be in the first target, and the walk proof is needed
for the fast binary to replace `check42`.

## Parts

L42 part `r` is `{ w : key(w) mod M = r }` (key of the node at depth `split`). Rust part `r` is the set of prefixes
with index `t mod M = r` in the order of `collect_prefixes`. The partitions differ. The theorem is stated for the union
over all parts; the corollary needs only "there is a part r such that ...", which the union gives.

## Extensions (not in the target)

**E1. The face test (`-face`).** At n = 26 with `face = 1`: L42 108 words, Rust (otherwise in-scope options) 139,
19 L42 words missing. All 19 have a face in the cyclic polygon at the lowest level z = 0: a run of vertices at z = 0 whose arc
is at least 4 longer than the Manhattan distance of its end points. Rust `face_check` scans through the origin into the
other end; L42 `faceFail` scans on one side only. So the Rust test is stronger and valid by lemma F1 (cyclic polygon);
L42 is just weaker. The right statement: every L42 word with no cyclic lowest-level face is in the Rust output; minimal
polygons have no such face (F1). `scaffold/facefilter.py` implements the filter; `l42diff.sh` uses it for `face = 1` and then
finds no missing word.

**E2. The mirror reduction (`-tau 1`).** Rust keeps one word of each x-mirror pair. At n = 24 with `-tau 1` it
misses 7 of the 37 L42 words (for each, the mirror word `tauWord(w) < w` is in the Rust output). Sound for a lower bound if the
knot class is mirror closed and `sepW` is mirror invariant; the length is preserved. A proof needs `tauWord` facts from
`L42/Spec2.lean`.

**E3. `-plane4`, `-aotc`, `tour_ok`.** All three prune more than L42. `-plane4` (the widening of the level
range `nlo`/`nhi` of the plane debt by 1 on each face run, and the z = 0 face reject that it forces) removes 4 L42 words at n = 26
with the face test off:

    eeenunwwsseeednnwwsuuswwdd   eenuneesswwwndneesuuswwwdd
    eenuuneedsswwwnneesuswwwdd   nneesuuseeddwwwnuneesswwwd

None of them has a face. `-prime` alone (the L42 plane test) removes none. So `-plane4` assumes more than Lemma 3: it
assumes that the polygon reaches the levels `c - 1` and `c + 1` around each face run, an assumption of the C++
production runs (`-plane4`) that no Lean lemma covers yet. The counts of the old C++ runs that used `-plane4` therefore
rest on an unproved lemma. `-aotc` adds the plane debt `cdef` to the travel bound (no L42 counterpart). `tour_ok` is a
spanning-tree bound; it removed no L42 word at n <= 26 (checked before `-notour` existed).

## M1: the axioms are gone

All ten opaque functions are translated. `lean/axioms.txt`: `dfs`, `run_prefix`, `collect_prefixes`, `update2`,
`gwalk3`, `reducible`, `tour_ok` depend only on `propext`, `Classical.choice`, `Quot.sound`.
`FunsExternal.lean` has definitions (no axiom) for `abs`, `count_ones`, `trailing_zeros`, `Vec::clear`,
`panic_bounds_check`; `Proofs/StdSpecs.lean` proves they agree with Rust (abs overflows exactly on MIN; trailing_zeros is the
lowest set bit, 64 for 0; count_ones counts; clear gives the empty vector).
New Rust functions: `step_prune` (with `step_nf_ok`, `step_geom_ok`, `step_start_ok`, `child_count_ok`), `step_prime_in/out`,
`step_push`, `step_pop`, `step_face`, `step_w3inc`, `step_tests`, `collect_word`, `dfs_from` (tail recursion in place of the child
loop), `child_ok` family, `full_*`, `cyc_*`, `need3_*`, `ax1d_*`, `multi_need`, `wc_box`/`wc_entry`, `wg_*`, `wp_step`, the `prep_*`
functions. Aeneas patterns found: a Bool result must be built by assignments (`ok = false`), not by `if .. { a == b }` in
a `let` (Lean elaborates it as `Prop`); nested array writes with `&&` in the value need a helper; `u64::MAX`, `!0u64`
and shifts by `i32` are not accepted (use `shl1`, `shr64`, `win_mask`); a loop that calls a function which calls back
(`dfs` / `step_body`) must be a tail recursion. Speed: n = 30, one thread, production flags, part 0/1: 4.6 to 4.9 s
now against 5.7 to 6.2 s at commit e4bab208. No slowdown. `difftest.sh`: ALL IDENTICAL.

## M3: what comes next

Bottom up, as in `scaffold/FUNCMAP.md` (the map of each L42 function to the Rust one, with a grade). Order:
geometry and `allowed`; occupancy and undo; obligations; `aotOk`; `aotpOk`; the step functions above; `gwDfs`;
`leaf` tests and output; `dfs`; `run_prefix`. The first lemma to write is the abstraction relation between `search.Search`
and L42's `St`, and the invariants (array lengths, no overflow for N <= 46, `occ` restored after every step: `step_pop`
undoes `step_push`).

Remaining work, honest estimate: M3 is several thousand lines of Lean (the generated `Funs.lean` has 25,000
lines). Roughly 4 to 8 weeks of full-time work for one person who knows Aeneas; the walk search (`gw3.rs`, 1,300
lines with the Held-Karp tables) is about half of it.

## M3 progress (2026-12-03)

Build: `cd lean && export PATH=$HOME/.elan/bin:$PATH && lake build` (about 3 s once the base is built).
Files in `lean/U2rs/Proofs/`. No `sorry`, `axiom` or `native_decide`; the theorems below depend only on
`propext`, `Classical.choice`, `Quot.sound`. Aeneas in `/opt/aeneas` uses `step` / `step*` / `@[step]`
(the old name `progress` is deprecated).

**Done, piece (a), geometry.** `Geometry.lean`:
`cx_spec`, `cy_spec`, `cz_spec` (the Rust value equals L42 `cx cy cz` of the packed point, plus the range of
the value), `abs_step` (i32 `abs`, no panic unless MIN), `mdist_spec` (Rust `mdist` returns the L42 `mdist`
for two points in `[0, 131072)`, no panic), `delta`, `delta_spec` (`DELTA[d]` is the L42 step vector),
`mv_int` (L42 `mv p d = p + delta d`), `allowed_eq` (the L42 table `allowed p` equals `allowedB p`),
`box_arith` (see "Findings", item 3).

**Done, piece (b), occupancy and undo.** `Basic.lean`: list helpers (`gb`, `gs_self`, `gs_ne`, `list_ext_bang`),
specs of `OFS`, `NONE`, `ORG`, `NS`, `pp`, `lt`, and the `i32 -> usize` cast. `Push.lean`:
`push_head_A`, `push_head_B`, `push_tail` (what `step_push` does to `occ`, `cinf`, `nh`, `nt`, `cnt`, `fa`, `la`,
`pb`, and the saved `StepSave`; stated by `PushPostA`, `PushPostB`, `PushPostT`), `pop_loop_spec`, `pop_spec`
(`PopPost`), and the undo theorems `push_pop_head`, `push_pop_tail`: if `occ[nx] = 0` and bit 7 of `cinf[nx]`
is clear, then `step_pop` after `step_push` restores `occ`, `cinf`, `nh`, `nt`, `cnt`, `fa`, `la`, even when the
tests in between changed other fields. (They restore `nlo`, `nhi`, `nobs`, `zr4`, `rayidx` to the saved
values: that is the `PopPost` statement; `cdef` is restored only when `fchg` or `zr4` changed, see below.)

**Done, abstraction.** `Proofs/Rel.lean`: `Srch`, `Inv` (array lengths, ranges of `c.n`, `nh`, `nt`, `cnt`, positions
in the allowed set, `|cx/cy/cz p| <= |k|`), `allowedR` (the Rust table, a wider box), `allowedB_of_R`, `allowedR_of_B`,
and `Rel s occ st N` (Rust state `s` against L42 state `st`, occupancy `occ`, length `N`: `hp`, `tp`, `hd`, `td`
for `pb`/`lb`, `cx cy cz`, `occR`, `alw`, `cinfR`). All lemmas are one-directional (L42 accepts => Rust returns `ok`
with a related state).

**Done, piece (c1) cheap tests, files `Cheap`, `Nf`, `Start`, `Geo`, `Child`.**
`child_count_ok_spec` = `cntOk` of the counts after the letter. `step_nf_ok_spec` = the normal-form conjunct
(DMON1 side), for `t = H + T`. `step_start_ok_spec` = `startOkL` (DMON4). `step_geom_ok_spec` = `geoL` (cell free,
allowed, reach) `&& !(t = 0 && d = 4)`. `child_geom_ok_spec` = `geoL && startOkL`. `child_ok_spec`: for `H, T >= 1`,
`r >= 2`, `child_ok` returns `cheapOf` = `headCheap` (side 0) or `tailCheap` with the stored letter `rv d` (side 1);
`count_children_spec` and `count_children_L42` (the count equals `countP headCheap` / `countP tailCheap` over
`[0..5]`, using `countP_rv`). Helper lemmas: `nf_block0`, `nf_block1` (the inline normal-form blocks),
`startOkL_true`, `axis_rv`, `Rel.backL_get`, `Rel.fwdL_get`, `Rel.hdE_eq`, `Rel.tlE_eq`, `geo_core`.

**Done, piece (c2) obligation tests, file `Obl`** (one direction: L42 `fine` true => Rust true).
`free_nbrs_spec` (Rust count of free neighbours is in `[0, 2]` and is `>= 2` when L42 `avail >= 2`; uses the one-way
fact "Rust occupied => `occ'`" and `allowedB => allowedR`), helpers `uSum`, `avail_eq`, `uSum_succ`, `usable_le_one`,
`mdist_le`, `fine_iff`; `ob_cnt_spec`, `ob_site_spec`; `ob_fine_spec` (the L42 obligation `ob` is a subset of the Rust
sites; all Rust sites are `allowedR` cells; `r1 = R`); `ObAt s oi ob` (that relation); `obs_fine_from_spec` (by
induction on the L42 list `P`, with `Std.WP.dspec` because the function is a `partial_fixpoint`; gives
`P.all (fine ..) = true -> result = true`, which is the `pend.all` half of `oblOk`).

**Done, piece (c3) obligation updates, files `Curtain`, `Masks`, `Pend`, `Curt2`, `Psi`.**
`curtain2_spec` (the Rust curtain scan: early exit with 1 on an occupied window site, else the allowed sites, with
masks); `ob_masks_spec2`, `MaskOk`, `ob_has_site_spec`; `ObWF`, `siteOf`, `PendRel`, `u2loop_spec` (the filter of
row `t` by "nx is not a site"); `AddPost` (what `upd_curtain` and `upd_psi` change: at most one new obligation
`obs[nobs]`, put at entry `nn` of row `t`, well formed and with the sites of some obligation of the L42 list);
`add_block_spec`; `upd_curtain_head`, `upd_curtain_tail` (against `addCurtain`); `psi_site_spec` (the Rust corner
site is `cornerSite`, by the 36 letter pairs), `cornerSite_rng`, `single_spec`, `psi_add_spec`, `upd_psi_head`,
`upd_psi_tail` (against `cornerSite` and `addCorner`). Each is one-directional: L42 accepts => Rust returns
`true`, and its additions are covered by the L42 list.

**Not done: the `update2` assembly, then (d) to (g).** `upd_crank` and `upd_tau` are no-ops under the in-scope
options (crank off, tau 0). Rust has no `spanNeed` test, so that half of `oblOk` needs nothing.

**Resume at:** an invariant `LaOk`/`FaOk` for the Rust arrays `la`/`fa` (last and first index of a letter on each
axis), kept by push and pop, and its bridge to the hypothesis `hla` of `upd_curtain_head/tail` via `foa_eq`. Then
`update2` = filter loop + `upd_curtain` + `upd_psi` + `obs_fine_from` + `aot_ok` (d) + the walk (`gwalk3`, the
`WalkRel` hypothesis; the owner chose on 2026-12-04 to prove it by the shortcut "Rust is never dead at a node of
a real word", fallback lockstep, no check42 recheck: see SPRINT.md surface D). Then (d) `aot_ok`; frames for push/pop; the leaf tests against `closeLeaf`/`leafOk`; `dfs`
against L42 `dfs` (children as a set, `chooseSide`, the `t = 0, d = 4` lemma below); the top theorem. The `dfs`
proof needs one extra lemma: Rust `step_geom_ok` also rejects `t = 0, d = 4`; in L42 the u-first subtree dies one
step later.

### Findings that change the plan (read before continuing)

1. **The in-scope options need `-alt 4 -adapt 1`.** L42 `dfs` picks the side by `chooseSide`: parity for
   `t < 4`, then the one with fewer cheap letters (`c1 < c0` gives the tail), and the node is dead if either
   side has no cheap letter. Rust's default is `alt = 12`, `adapt = 0`: parity up to `t < 12`, no counting. Then
   Rust and L42 visit different nodes in the same word, and a node-by-node (lockstep) refinement is false. With
   `-alt 4 -adapt 1`, `dfs` (search.rs:2329) does the same as `chooseSide`, provided `count_children` equals
   `countP headCheap` / `countP tailCheap` exactly (an equality, not an implication: see item 3). A check at
   n = 24 (`-alt 4 -adapt 1`, in-scope options) gives the same 56 words, a superset of the 37 L42 words.
   The fast production run uses `adapt 0`, so the claim for the fast binary needs either this option or a
   proof that the output set does not depend on the side rule (much harder). To be decided by main.
2. **The tail letters are mirrored.** On side 1 Rust's loop variable `d` is the move direction; the stored
   letter is `e = d ^ 1`, and L42 `tailStep` is called with `e`. So Rust tries the tail children in the order
   `e = 1, 0, 3, 2, 5, 4`, not `0 .. 5`. The proof of `dfs` must therefore treat the six children as a set:
   output of the node = union over the children (L42 `foldl` threads `acc.out` and restores `occ` by `set! nx false`,
   so this union lemma is easy on the L42 side).
3. **The Rust box is wider (|x|, |y| <= 27, z <= 24 against 24).** The cell tests (`child_geom_ok`,
   `step_geom_ok`) are equal to L42's only together with the reach test `mdist nx other <= r - 1`:
   `Geometry.box_arith` shows that a vertex that passes the reach test lies in the L42 box when N <= 48. It needs
   the invariant `|coord(pp k)| <= |k|` (each end is within its step count of the origin); this follows from the
   relation `Rel` below. Without it the side counts `c0`, `c1` could differ.
4. **Partial correctness, not total.** Rust explores nodes that L42 prunes. For `w in L42 out -> w in Rust out`
   the Rust call must return `ok` on the whole tree, or the theorem must be stated for runs that return `ok`
   (`dfs s = ok s' -> ...`). The second form is enough for the corollary (a Rust run that finished gives the
   bound). But then, after a Rust-only subtree, the state must be restored for the next sibling, so a frame
   lemma is needed for every Rust call on an arbitrary state of the invariant: `step_body s = ok s'` implies
   `s'` equals `s` on all fields that `Rel` reads (this is what `push_pop_head/tail` and `pop_spec` start;
   `update2`, `plane_step/undo`, `stair_*` and the walk still need theirs).
5. **`cdef` is restored only conditionally** (`step_pop`: `if fchg || zr4 != saved`). Restoration of `cdef`
   needs the fact that `update2` leaves `cdef` alone when neither happens; this is part of the `update2` frame lemma.
6. **Proof pattern that works** (used in `Push.lean`): unfold the generated function, `step*` (needs `@[step]`
   specs for every callee; `Basic.lean` has the small ones), then close each goal with `simp only [..._post,
   alloc.vec.Vec.set_val_eq, Std.Array.set_val_eq]`, list lemmas, and `omega` / `scalar_tac`. Do not run
   `simp` or `scalar_tac` with a 40-field structure equation in context (max recursion): `clear` it first.
   Describe a function by `PostA`, `PostB`, ... pieces proved by separate lemmas; one big conjunction times out.
   Print goals with `grep -A3 '⊢'`: the contexts hold whole structure literals.

### Proposed `Rel` / `Inv` (not yet written down in Lean)

`Rel s occ st` (s the Rust `Search`, occ the L42 `Array Bool`, st the L42 `St`):
`s.nh = st.H`, `s.nt = st.T`; `pb[60 + k] = st.hp[H - k]` for `k <= H`, `pb[60 - k] = st.tp[T - k]` for `k <= T`;
`lb[60 + k] = st.hd[H - 1 - k]` for `k < H`, `lb[60 - k] = st.td[T - k]` for `1 <= k <= T`;
`cnt = (c.x, c.y, c.z)`; `occ`: `occ[p] != 0 <-> occ.getD p false` for `p < NS`; `cinf[p] & 0x80 != 0 <->
(occ[p] != 0 or allowed[p] = 0)` (this is the bit that `step_push` sets and `step_pop` clears; the proof of
`push_pop_*` already needs bit 7 clear on a free cell); the obligation lists `pend[t]` against `st.pend`; `tst[t]`
against `st.tau`. `Inv s` is the part that does not mention L42: array lengths (`occ`, `cinf`, `allowed` have
131072 entries), `0 <= nh, nt`, `nh + nt <= N <= 48`, `cnt[j] in [0, 1000]`, all placed positions in `[0, 131072)`,
`nobs <= PW`, `npend[t] <= PW`, and the epoch counters of the walk do not wrap.

### Side rule `-alt 4 -adapt 1` (decided 2026-12-03, added to the in-scope options)

`-alt 4 -adapt 1` is also the production rule (`difftest.sh` prod()). `scaffold/l42diff.sh` now passes it.
Gate rerun, union over parts, walk off and on, (plane, aotp) in (0,0) (1,0) (1,1): n = 24 (L42 37, Rust 56),
n = 26 (108, 168): Rust is a superset in all six cases. n = 28 (467, 712): superset for plane 0, walk off and on
(the plane 1 cases at n = 28 were not rerun: slow, and plane/aotp did not change counts before). n = 30
(split 8, M = 4, walk 8..17, lim 100000, in-scope options): L42 1715 words, Rust 2782, none missing.
Timing n = 30, all four parts, one thread, in-scope options with `-alt 4 -adapt 1`: Rust 18.0 s (was 17.5 s with the
default side rule).
