# Sprint plan: finish the Aeneas proof (Rust output contains every L42 word)

Written 2026-12-04. Authority for details: `PROOF_PLAN.md` (target, in-scope options, findings 1-6,
proof pattern) and `scaffold/FUNCMAP.md` (L42 function -> Rust function). This file only splits the
remaining work into three surfaces that can be proved in parallel and says what each one must prove.

## The shape of the whole proof (read once)

The theorem is one-directional: **whenever L42 accepts, Rust accepts.** L42's search is a tree: at each
node it extends the walk at the head or the tail by a letter, runs tests, and recurses. Rust walks the
same tree, with the same side rule (`-alt 4 -adapt 1`), but its tests are weaker or equal, so it keeps
every node L42 keeps (and some more). We prove it node by node:

1. **Step lemma** (surfaces A and B): if L42's `headStep occ N s d R` returns `some s'`, and the Rust
   state is related to `(occ, s)` by `Rel`, then Rust's `step_body` for the same letter returns `ok` with
   a state related to `(occ', s')`. A step is: push the vertex, the cheap tests (done), then `update2`
   = obligation filter + curtain + corner + `obs_fine` + `aot_ok` + walk.
2. **Leaf lemma** (surface C): when the walk closes, L42's `closeLeaf` puts `w` in `out` only if
   `leafOk`; then Rust's `leaf` puts `w` in its output.
3. **Tree lemma** (surface C then the lead): by induction on fuel, `w ∈ (dfs L42).out` implies `w ∈ Rust
   out`, using the step and leaf lemmas, the side rule (`chooseSide` = Rust's counts, already proved as
   `count_children_L42`), and children as a *set* (Rust tries tail letters in the order 1,0,3,2,5,4).
4. The walk search (`gwalk3`) stays a hypothesis `WalkRel` in surfaces A-C. **Decision (owner,
   2026-12-04): prove it, by the shortcut first, falling back to the lockstep proof; no recheck by
   check42.** See "Surface D" below. Nothing in A-C depends on how D is proved.

## Rules for everyone (from PROOF_PLAN.md, non-negotiable)

- Work only in `research/exact/u2rs/lean/U2rs/Proofs/`, one new file per surface (named below), plus
  imports in `U2rs.lean`. Do not edit generated files (`Funs.lean`, `Types.lean`) or other agents' files.
- No `sorry`, `axiom`, `native_decide`, `bv_decide` in committed files. A lemma you cannot finish is
  stated as an explicit hypothesis of the theorem that needs it, never sorried.
- Build: `cd research/exact/u2rs/lean && export PATH=$HOME/.elan/bin:$PATH && lake build` (seconds once
  the base is built). One `lake build` at a time on this machine.
- Proof pattern that works (finding 6): unfold the generated function, `step*`, close goals with
  `simp only [..._post, alloc.vec.Vec.set_val_eq, Std.Array.set_val_eq]`, list lemmas, `omega` /
  `scalar_tac`. `clear` big structure equations before `simp`/`scalar_tac`. Split a function's
  postcondition into `PostA`, `PostB`, ... lemmas; one big conjunction times out.
- Look at goals with `lake env lean File.lean 2>&1 | grep -A3 '⊢'`.
- Commit your own files by path (`git add <your files>`), never `git add -A`. Report back after 45 minutes
  stuck on one lemma, with the goal state.

## Surface A: `update2` assembly (critical path) — file `Proofs/Update2.lean`

**Math.** `update2` (search.rs:1581) is a sequence of tests on the new vertex `nx`, each of which may
reject. L42's `headStep` (Search.lean:507) does the same tests in the same order except that Rust also
runs `tour_ok` (off: `-notour`), crank and tau (no-ops: crank off, `-tau 0`). For each test we already
have a one-directional lemma: filter loop `u2loop_spec`, curtain `upd_curtain_head/tail`, corner
`upd_psi_head/tail`, `obs_fine_from_spec`. What is missing is (1) the invariant the curtain lemmas need
and (2) chaining them.

**Do, in order.**
1. `LaOk s st` / `FaOk s st`: Rust arrays `la[axis]`, `fa[axis]` hold the last / first index on each
   axis at which the walk used a letter of that axis (the meaning of L42's `firstOnAxis` / `lastOnAxis`).
   Prove it is kept by `step_push` (new letter updates its own axis only) and restored by `step_pop`
   (use `push_pop_head/tail`). Then derive the hypothesis `hla` of `upd_curtain_head/tail` (via `foa_eq`).
2. `update2_head` / `update2_tail`: if `headStep occ N s d R = some s'` (resp. `tailStep`), `Rel s occ st`,
   `Inv`, `LaOk`, `FaOk`, and the two hypotheses `hAot : <aot_ok returns true>` (surface B supplies it)
   and `hWalk : WalkRel ...`, then `update2 ... = ok (true, s2)` and `PendRel s2 st'.pend`.
   Thread the state through the five calls; each call's `Post` gives the next call's precondition.
3. Frame part (finding 4 and 5): `update2` changes only `obs`, `nobs`, `npend`, `pend`, the masks,
   `cdef` (only if `fchg` or `zr4` changed). State it as `Update2Frame s s2`.

## Surface B: the travel bound `aot_ok` — file `Proofs/Aot.lean`

**Math.** The rest of the walk goes from the head `a` to the tail `b` and visits one site of every
pending obligation. On one axis, a walk from `ca` to `cb` that covers `[l, h]` makes at least
`trav ca cb l h = min((ca-l)+(h-l)+(h-cb), (h-ca)+(h-l)+(cb-l))` steps (go to one end, then the other).
L42 (Search.lean:226-275): `axNeed co a b pl` = start from `[min(ca,cb), max(ca,cb)]`, widen by every
single-site obligation (`sglRange`), take `trav` of that range, and raise it to `minTrav` of every
multi-site obligation (the best site of that obligation, widening the range by it). Then
`aotOk N c a b pl`: `L_q = evenUp(c_q + axNeed_q)` for q = x, y, z, and with DMON5 (final counts sorted
z <= y <= x) the test is `x + y + L_z <= N` where `y = max L_y L_z`, `x = max L_x y`.
Rust (search.rs:750 `need3`, 831 `aot_ok`): the same, from the per-obligation data `cnt` (number of
sites), `c1` (coordinates of the site when `cnt = 1`) and `cm[q]` (bitmask of the q-coordinates of the
sites, offset +32). Under the in-scope options `-ax1d` is off (so `need3_multi`, not `need3_ax1d`),
`-aotc` is off (no `cdef` term), and `l = (cnt + t + 1) & !1` is `evenUp(cnt + t)` for `cnt + t >= 0`.
`multi_need` returns `t0` when some site coordinate lies in `[l, h]`, else the better of the nearest site
below and the nearest above: that is exactly `minTrav`, because `trav` is monotone (it only grows when
`l` decreases or `h` increases), so among the sites below the window the nearest one is best.

**The one inequality to prove: Rust's need on each axis <= L42's `axNeed`.** Then Rust's `L_q <= ` L42's
`L_q`, and the sorted test is monotone, so L42 accepts => Rust accepts. Why the inequality holds:
`PendRel` gives, for every Rust obligation, an L42 obligation whose sites are a subset of the Rust
sites (Rust never has fewer sites). So (i) Rust's single-site range is contained in L42's (a Rust
single is an L42 single with the same site; an L42 single may be a Rust multi), hence Rust's base
`trav` <= L42's by monotonicity; (ii) for a Rust multi-site obligation, its `minTrav` over more sites and a
smaller range is <= the L42 counterpart's (monotonicity again); if the counterpart is an L42 single `{s}`,
then `s` is inside L42's range and the bound is <= L42's base `trav`. Prove `trav_mono`, `minTrav` over a
superset of sites, and `minTrav` with a smaller range as separate lemmas first (pure Int, no Rust).
Watch out: `tauax` defaults to true in Rust; `widen_from` treats `oi == rayidx` specially. Under `-tau 0`
no ray obligation is ever created, so show `rayidx` never equals a pending obligation index (or carry it
as an invariant in `Inv`).

**Do.**
1. Pure lemmas: `trav_mono`, `evenUp` = Rust rounding, `minTrav` monotone (sites superset, range subset),
   `sglRange` over related lists, the sorted test monotone in `L_x, L_y, L_z`.
2. `multi_need_spec`: Rust `multi_need m c0 ct l h t0` equals L42 `minTrav` of the sites whose q-coordinates
   are the bits of `m` (uses `MaskOk`), when `t0 = trav c0 ct l h`.
3. `need3_spec` (per axis `<=`), then `aot_ok_spec`: `Rel`, `PendRel`, `aotOk N c a b pl = true` ⟹
   `aot_ok s li nn = ok (true, s')`, `s'` = `s` except `aot_l`.
4. Only then `-prime` (`aotOkP`, with the plane debts `max (axNeed) d_q`) and `-aotp` (`aotpOk`).

## Surface C: leaves and the L42 side of the tree — file `Proofs/Leaf.lean` and `Proofs/TreeL42.lean`

**Math (pure L42 part, `TreeL42.lean`, needs no Rust).** These are statements about L42's `dfs`
(Search.lean:829) only:
1. **Children as a set.** The `foldl` over letters `0..5` collects outputs; the result's `out` is the
   union of the children's outputs, and `occ` is restored after each child. So `w ∈ out` iff `w` is in the
   output of some child. Prove: for any permutation of the six letters (in particular `1,0,3,2,5,4` for the
   tail), the union is the same set. Start with `w ∈ (foldl ...).out ↔ ∃ d < 6, w ∈ child d`.
2. **`t = 0, d = 4`.** Rust's `step_geom_ok` rejects `u` (letter 4) as the first letter; L42 does not
   reject it at once, so we need: no word in L42's output starts with `u`. Letters: e=0, w=1, n=2, s=3,
   u=4, d=5, `rv` swaps 0<->1, 2<->3, 4<->5. `leafOk` checks DMON4 `dir 0 < rv (dir (n-1))`: with `dir 0 = 4`
   this forces `rv(w_{n-1}) = 5`, i.e. `w_{n-1} = 4 = u`, so `v_{n-1} = v_0 - (0,0,1)` has z = -1, which is
   not `allowed` (DMON3, also checked in `leafOk`). Prove `w ∈ (searchPart cfg).out → w.head? ≠ some 4`,
   via a lemma that every word put in `out` by `closeLeaf` passed `leafOk`.
3. `chooseSide` returns 2 (dead) exactly when one side has no cheap letter; with `count_children_L42`
   this matches Rust's side rule. State the bridge lemma.

**Math (leaf part, `Leaf.lean`).** When one letter is missing, L42's `closeLeaf` (Search.lean:807)
finds the letter `c` with `mv a c = b` and adds `w = hd.reverse ++ c :: td` if `leafOk occ w pos`
(Search.lean:765): DMON4, DMON5, DMON3 on all vertices, the cyclic curtains (DMON6), the corners at
v_1..v_{n-1} (DMON7). Rust's `leaf c` (search.rs:1865) rebuilds `dirs`/`pos` from the state, then under the
in-scope options only `full_ok` (search.rs:1638) can reject: `-cycleaf` is off by default, `-tau 0`
skips `tau_leaf_cut`, `-noreduce` skips the reducer. Then it emits the word through the letter table `DC`.
Prove (1) `dirs` / `pos` built by `leaf` equal L42's `w` / `pos` under `Rel` (head part reversed, then
`c`, then the tail part); (2) `leafOk occ w pos = true → full_ok = true`, check by check (one direction:
`full_ok` may check less); (3) the emitted word is `w` read through `DC`. Also find where Rust computes
`c` (the closing letter) and show it is L42's `find?` result.

## Order and merge

A1 (LaOk/FaOk) first; B1 and C1 in parallel from the start. The lead (main session) writes the top
theorem `rust_contains_L42` once A2, B2, C (leaf + tree) are in, with `WalkRel` as a hypothesis, then
updates PROOF_PLAN.md "Resume at".

## Surface D: the walk search `gwalk3` (owner's decision: the shortcut) — files `Proofs/Walk*.lean`

**Why a shortcut.** L42's `gwOk` and Rust's `gwalk3` are different programs (different lower bounds,
different memo, different site filter), so a lockstep proof would compare two searches line by line.
We do not need that. We only need: **at a node of a real word, Rust never says "dead".** That follows
from one fact: the rest of the word is itself a walk that passes every test of `gwalk3`. This is the
Rust copy of L42's `gwSound` (`L42/SP/GW/Gap.lean:469`), whose proof we mirror. The lockstep proof is the
fallback only for a piece that resists.

**Target.**
```
theorem gwalk3_not_dead (hS : Survive w) (hN : w.length ≤ 46) (hG : Good w occ s)
    (hR : Rel s occ st) (hP : PendRel s.pend st li nn) (hC : CinfClean st)   -- low 7 bits of cinf are 0
    (hA : AotLow w st)                    -- aot_l[q] ≤ the final number of q-letters of w
    (hW : st.c.walk_hi ≤ 31) (hr : r1 = w.length - s.H - s.T)
    (h : gwalk3 st r1 li nn = ok (dead, st')) : dead = false
```
This replaces the hypothesis `WalkRel` in `update2_head/tail`. Everything is under "the run returned
`ok`", so overflow and non-termination need no proof (Aeneas turns them into failure, not `ok`).

**The gap walk.** Let R = r1 and q_j = v_{H+j} (j = 0..R). Then q_0 = hd, q_R = tl, consecutive cells
differ by the letter w_{H+j}, the interior cells q_1..q_{R-1} are free (`cinf & 0x80 = 0`, via `Rel`)
and not tl, and the letter rules hold across both joins: no U-turn (`k ≠ l1^1`), no reversal of the
letter two back (`k ≠ l2^1`), and at the tail the `blocked` test of `w3_dfsc` is false (t0 = first tail
letter, t1 = second). Every Rust obligation has a site among q_1..q_{R-1} (`Good.pend` gives one for the
L42 obligation, `PendRel` says its sites are Rust sites). Its letters per axis are the final counts of w
minus `cnt`. Mirror L42's `box_Pv`, `src_gap`, `occIs_root`.

**Each place where `gwalk3` can say "dead", and why the gap walk rules it out.**
1. `gw_collect` status 2 (an obligation has no site with `mdist(hd,s) + mdist(s,tl) ≤ r1`): the gap walk's
   site q_j has `mdist(q_0,q_j) ≤ j` and `mdist(q_j,q_R) ≤ R-j`. (Status 1 returns "not dead": nothing to do.)
2. `gw_dominate` keeps a subset of the masks (each kept mask is some `msk[j]`): fewer obligations, so the
   gap walk still covers every kept one.
3. `gw_entries` (no entry cell): q_{R-1} is hd (R = 1) or free, and its letter k_R ≠ t1^1.
4. `ent_dist(x)` is a lower bound on the steps from x = q_j to tl: 1 if x is an entry cell; else
   q_{R-2} is in the list `w_f2` (its letters satisfy the filter of `gw_entry2_from`), so
   R - j ≥ mdist(x, q_{R-2}) + 2. Padding lanes (1000, copies of entry 0) change nothing.
5. **Held-Karp table.** `D[j][l]` = Manhattan distance + 2 unless both the first step out of one site
   and the last step into the other can go straight toward the other (free neighbour flags `w_f`). It is a
   lower bound on the walk length between two sites: a walk of exactly `mdist` steps goes toward the
   target at every step, and any other walk is longer by an even number (parity). `B[s][l]` (row `w_bv[s]`,
   `B[0][l] = min(ent_dist, 4000)`, `B[s][l] = min_j D[j][l] + B[s \ cov_j][j]` over sites j covering part
   of s) is a lower bound on the steps from site l to tl that cover the obligations in s: induction on |s|,
   take the first index after l where the walk meets a site covering part of s (it may be l itself, then
   D = 0). Same proof as L42's `hk` bound (`L42/SP/GW/Leg.lean`, `Build.lean`).
6. `w_hv`, `w_h`: lower bounds on the remaining steps from the current cell (the first site met covering
   `rem` is strictly later, because the cell's own cover bits are already in the mask; `penon = 0` at hd
   because hd is occupied, so its free flag is 0). `w_hc` caches `min(w_h, 255)` per (cell, mask): prove
   the invariant "every entry of the current epoch holds `min(w_h key, 255)`" (a smaller value is still a
   lower bound). Hence the root test `h0 > r1` never fires, and neither does `d + 1 + h ≤ w_r` on the
   gap walk.
7. `wc_pass`: on each axis the rest of the walk must reach coordinate ≤ `wc_l[rem]` (least of the largest
   site coordinates) and ≥ `wc_h[rem]`, so it uses at least `trav` letters on that axis; raised to `aot_l`
   (hypothesis `AotLow`) these are lower bounds on the final counts, so `d1 + fut ≤ R`, and the sorted test
   holds by DMON5 (final counts z ≤ y ≤ x, sum n). Same monotonicity as surface B.
8. `w3_dfsc` returns 0 only if no relaxed walk exists from the root. A *state* is (cell r, last letters
   k and l1, mask m, per-axis counts a); its depth is d = a_x + a_y + a_z. A *relaxed walk* from a state
   obeys the letter rules, steps only on free non-tl cells, ends at tl with full mask and not `blocked`, and
   passes the tests `d + 1 + H(r, m) ≤ R` and `wc_pass` at every step, where H(r, m) = min(w_h r m, 255)
   (the value `w_hc` returns, by the cache invariant of 6). It may revisit cells: the search never marks
   its own cells. Two facts:
   (M) *Monotone*: if a' ≤ a componentwise, a relaxed walk from (r, k, l1, m, a) is one from (r, k, l1, m, a')
   (both tests only get weaker when a and d decrease).
   (K) The memo key `((r*37 + l1*6 + k + 1) << 6) | m` is injective (r*37 + lk + 1 with lk + 1 ≤ 36 < 37).
   The memo `w3c_memo` stores a counts vector per key *when a state is entered* (pre-order, unlike L42's
   memo, which records dead states after the fact), and prunes a state when the stored vector is ≤ its
   counts. So a pruned state may be dominated by a state that is still being searched (an ancestor).
   Say a stack state A *dominates* Z if they have the same key and a_A ≤ a_Z. The invariant (I): for every
   memo entry of the current epoch, every relaxed walk from it passes through a state dominated by a state
   on the current DFS stack. The claim (C): if `w3_dfsc` at P returns 0, every relaxed walk from P passes,
   at a position ≥ 1, through a state dominated by a strict ancestor of P. Proof of C by induction on the
   DFS call, and inside it on the length of the walk: a walk from P that meets a state Q dominated by P
   itself can be cut at Q, and by (M) its rest is a shorter walk from P (with smaller counts, so whatever
   dominates the cut walk's states also dominates the original ones). At the root the stack is empty, so
   C says there is no relaxed walk at all, and the gap walk is one (6, 7). The fresh epoch (`gh_ep` is
   incremented, every stored epoch is ≤ the old one: an `Inv` field) makes the memo empty at the root.
   The budget returns -1 = "not dead": nothing to prove.
   Detail: the key maps l1 = 7 (no head letter, only when nh = 0) to 0, so it is injective only up to
   l2 ∈ {0, 7} at depth 1. Define "dominates" with that slack (a state with l2 = 7 has weaker letter rules,
   so it dominates the one with l2 = 0); the other way round cannot prune, because l2 = 7 happens only at
   depth 1 and a dominating state of depth ≤ 1 is itself at depth 1, with the same l2.
   The abstract part of 8 (states, steps, domination, the cut, claim C at one node) is pure Lean with no
   Aeneas: `Proofs/WalkAbs.lean` (lead).
9. `wit_genuine` / `wit_pass` true ⇒ "not dead": nothing to prove.
10. `gwalk3` restores `CinfClean` (the wrapper clears the low bits of every cell in `w_cl`, and `gw_sites`
   records there every cell whose low bits it sets) and changes no field outside `gw`, `cinf` low bits and
   the counters `st`: needed for the next node.

**Do, in order (each a separate file, pure lemmas first).**
- Done (lead): `WalkAbs.lean` (abstract memo completeness: `transfer`, `cut`, `node_dead`, `pop_ok`,
  `no_walk`), `WalkHK.lean` (`hk_bound`: the table recursion gives a lower bound), `WalkLeg.lean`
  (`legHalf_le`: the one-sided leg bound of `w_hv`). L42's `legD_le` (`L42/SP/GW/Leg.lean`) is the bound
  for Rust's `D` (Rust's `d_chunk` lane = `legD` of the two site cells, with `w_f` = `fmask`).
- D1 `WalkGap.lean`: the gap walk and its properties (from `Good`, `Survive`, `Rel`, `PendRel`). Reuse
  L42 `L42/SP/GW/Gap.lean`: `box_Pv`, `src_gap`, `L1_ok`, `L2_ok` (letter rules at the head join),
  `ent_last`, `ent2_last` (the last two cells are entry cells), and `L42/SP/Aot.lean` `trav_le` (letters on
  one axis ≥ `trav` when the walk attains lo and hi).
- D3 `WalkTables.lean`: specs of `gw_collect`, `gw_dominate`, `gw_entries`, `gw_sites`, `w_prep_bv`,
  `wc_prep` (what each array holds), then `w_h`/`w_hv`/`w_hc` as lower bounds via `hk_bound`,
  `legD_le`, `legHalf_le`.
- D4 `WalkDfs.lean`: `w3_dfsc` soundness (8), then `gwalk3_not_dead`.
  Tooling: `w3_dfsc`, `w3_children`, `w3_root_children` are one `mutual ... partial_fixpoint` block;
  Lean generates `gw3.Search.w3_dfsc.fixpoint_induct` (three motives). State the claim as a partial
  specification (Aeneas `dspec`: "if it returns `ok`, then ...") and use the Aeneas tactic
  `dspec_induction` (`Aeneas/Tactic/Step/DspecInduction.lean`), whose admissibility side goals are closed
  by `dspec_func_admissible`. The cache loops (`w_hc`, `w3c_memo`) are `loop` combinators: specs by a
  loop invariant over the probe sequence.
