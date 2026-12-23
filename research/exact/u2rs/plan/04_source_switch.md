# W5: switch the source to `a5a24329`, and give L42 the same cell box (27, 27, 24)

Paths: `U` = research/exact/u2rs, `P` = U/lean/U2rs/Proofs, `L` = research/exact/lean44.
Attached: `04_lean44_box.patch` (the complete lean44 change).

## 0. Preconditions
1. W1 (any-N), W2 (prime phases 1-3) and W3 (tau phase 1) are merged into one branch, and `lake build U2rs` passes there. If one is missing, wait:
   this package changes `Types.lean` and `Funs.lean`, which every file imports, so a later merge of an old branch would need the same repairs again.
2. No other Lean builder is running, and none starts until section 8 is finished. Aeneas needs about 10 GB of the 15 GB; run nothing beside it.
3. Work on a new branch (`claude/uproof-source`). Tag the start (`git tag w5-base`) so that the old state can be compared.

## 1. What changes in the source
| File | Change | Effect on proofs |
|---|---|---|
| cfg.rs | field `selfc` removed | every spelled-out list `x.c.selfc` loses an entry |
| gw3.rs | `self_end_ok`, `self_ok` removed; the two tests in `w3_dfsc` lose `selfc` | WalkDfs/Sound gets shorter |
| gw3.rs `gw_dominate` | `self.st.kh[if kk > 21 { 21 } else { kk }] += 1;` before `if kk > self.c.gwk` | one extra write of `st` |
| search.rs `Stats` | new last field `kh: [u64; 22]`; a loop in `Stats::add` | every spelled-out `st` list gains `x.st.kh` after `x.st.w3r` |
| search.rs `Search::new` | `z <= 24` instead of `z <= 26` | `allowedR`, StartNode |
| main.rs | rcFast `gwk` = 7, 8 (N >= 50), 9 (N >= 52); `-nolib` | not translated; read by the `example`s only |
| driver.rs | KHIST line | not translated (W4 copies from this version) |

`reducer.rs` and `libtab.rs` are identical.

`selfc` had to be off in our theorem, so removing it loses nothing: `Opts.selfc` disappears.

## 2. Step 1: lean44 (do this first; it is independent of the Rust)
`git apply 04_lean44_box.patch` from the repository root. Content:
- `L/L42/Search.lean`: `allowedB` has 27, 27, 24.
- `L/L42/SP/Basic.lean`: `allowed_pk` has 27, 27, 24.
- `L/L42/SP/GW/Cell.lean`: `Box` is 5..59, 5..59, 3..28 (one spare cell on each side, as before).
- `L/L42/SP/Walk.lean`: new `tvz_count`, `vtx_z8` (a representative word of at most 52 letters has height at most 8, from
  `countAxis 2 <= countAxis 1 <= countAxis 0` and closing), used by `allowed_vtx`. `VB` is unchanged (its users need no edit).
- `L/L42/SP/State.lean`: `countAxis_append`, `_single`, `_le`, `_sum` moved to Walk.lean (same names, same namespace).

Checked in a scratch copy: `L42.SP.Main` and `L42.Final` compile with it on Lean 4.36.0 (the `ci` build that U2rs uses) and on 4.25.2.
Not checked: `L42.MathPath` and the bridge.

Also fix the comments that state the old numbers: Cell.lean's header ("[8, 56] ... [3, 27]" → "[5, 59] ... [3, 28]").

`raySites` (`x <= 25`) stays as it is. Its cells only have to contain the word's vertices, and `VB` still gives x <= 25.

Three consequences to record in the commit message:
- The L42 search tree is unchanged for N <= 50: a cell with |x| > 25 fails the distance test, and one with z = 25 fails the count test. At N = 52 the
  L42 tree can be slightly larger; no campaign runs L42 there.
- Finished `check42` runs are evidence for `runPart` **with the old box**. After this change they are not evidence for the new definition (07_top.md, section 5).
- Released `check42` binaries are built from tagged commits and do not change. A rebuild from this commit gives a different binary, so do not
  rebuild one for a campaign that is under way.

### bridge/port
No file of `U/bridge/port/lean44` is a copy of a changed file: it holds `Lean42/*` and `L42/MathPath/Colour*` only. `port/lean/Len52/SP/Walk.lean`
is a copy of `research/exact/lean` (the frozen 5_2 proof, its own box); leave it. The bridge takes `L42.SP.*` from the U2rs dependency, so there is nothing to
re-port. Confirm with: `for f in Search SP/Basic SP/Walk SP/State SP/GW/Cell; do ls U/bridge/port/lean44/L42/$f.lean; done` (five "No such file").

Commit this step by itself.

## 3. Step 2: the Rust source and the translation
1. Take the four translated-side files and the two binary files exactly:
   `git checkout a5a24329 -- research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs`
   Then `git diff --cached --stat` must list cfg, driver, gw3, main, search only.
   `git diff a5a24329 -- research/exact/u2rs/src research/exact/u2rs/Cargo.toml` must be empty. If `Cargo.toml` or `lib.rs` differs, stop and report.
2. `cargo build --release` with its own target directory (`CARGO_TARGET_DIR`; a shared one gave a stale binary before).
   Compare with the old binary at `28 --preset rcFast` and `30 --preset rcFast`: the words and the node counts must be equal (8 and 46 words).
3. `cd U && ./aeneas.sh`. `FunsExternal.lean` is kept. If `FunsExternal_Template.lean` changed, a new library function appeared: compare with
   `git diff` and add a definition by hand in the style of the file. None is expected.
4. `./check_generated.sh` prints "generated files reproduce".
5. `grep -c selfc lean/U2rs/{Types,Funs}.lean` gives 0 and 0.
6. `lake build U2rs.Funs` alone, before any proof.

## 4. Step 3: mechanical edits of the proofs
Do these with one script over `P/**/*.lean`, **not** on `*Gen.lean`:
1. Delete the entry: `re.sub(r"[ \t]*\b(\w+)\.c\.selfc\b,?", "", text)`. It covers Tau/Dec, Plane/FaceStep, Select, Face/Cyc, Face/Crank and any new
   file of W2 and W3. In Select.lean the lists have commas: check that no `, ,` is left. Do not let it touch the four lines of step 3 below.
2. Insert the entry: `re.sub(r"\b(\w+)\.st\.w3r\b", r"\1.st.w3r \1.st.kh", text)`. Expected places: Main.lean (`LeafHyps`, 4), Tau/Upd.lean (2), and new files.
   This is right only in argument lists; look at every hit in the diff.
3. By hand, the field `hselfc`:
   - `P/WalkDfs/Sound.lean`: delete the field of `EnvMatch` (231) and its line in `of_frame` (255). At 746 and 780 drop `hEc.hselfc` from the `simp only`;
     at 889 delete `hsc1c` and drop it from the next `simp only`. The Rust `if` is now simply absent, so one `split`/`ite` level may go too.
   - `P/WalkFinish/Env.lean` 97 and 111, `WitInv.lean` 88 and 108, `GapWalk.lean` 489: delete the argument, field or component.
   - `P/Refine/Node.lean`: delete `Opts.selfc`; then in Top.lean delete `selfc := ..` from the example configurations.
4. Regenerate all frame files: `python3 U/tools/leanfast/gwframes.py` (no argument: all configurations). `git diff --stat` must show only `*Gen.lean`
   and `*Base.lean`. `kh` needs no entry in the script: its lists treat `st` as one field.

## 5. Step 4: the places that need thought

### 5.1 `gw_dominate` (Select/Select.lean 643, WalkTablesPrep/Dominate.lean 287)
After `gw_dominate_loop0` the state is now `{ s1 with st := { s1.st with kh := a } }`. The two statements stay the same: `GwPrepFrame` does not
mention `st`, and the second conjunct speaks of `gw`.
- Select: after the bind of loop0, peel the new binds (the `if` for the index, `index_mut`/`update` on an array of 22, the `u64` addition).
  `gw_dominate_total` is a *total* specification, and the new `u64` addition can overflow in principle. So the total statement is **false now** without a
  bound on `kh`. Do this:
  - change `gw_dominate_total` to the partial form (`∀ r, gw_dominate s k = ok r → ..`, or `PSpec` as in Plane/Undo);
  - keep `gw_dominate_spec_gen` word for word (it already assumes `= ok`);
  - `gw_dominate_returns` gets the hypothesis `∀ j < 22, (s.st.kh.val[j]!).val < 2^64 - 1`. It has no user outside the file.
- Apply the existing `finish` and loop1/`gw_select_total` lemmas to the state `x := { s1 with st := .. }`. They hold for every state;
  `Keeps .. s1 x` is `⟨GwPrepFrame by rfl fields, rfl, ..⟩`.
- Dominate.lean: the same peel. If `gw_dominate_spec` still has no user (check with grep; it had none), delete it instead of repairing it.
- `Only.H`, `Clean`, `Rows`, `Ep`, `Hc`, `Ln` keep working: they do not protect `st`.

### 5.2 The box (Rel.lean, Geometry.lean, Geo.lean, Refine/StartNode.lean)
- `allowedR`: `z ≤ 24`. Its body is now the body of `L42.allowedB`. Add
  ```lean
  theorem allowedR_eq (p : Nat) : allowedR p = L42.allowedB p := rfl
  ```
  Delete `allowedB_of_R`. Prove `allowedR_of_B` by `by rw [allowedR_eq]; exact h` and keep it (15 users).
  Keep the name `allowedR`, and do not make it an abbreviation: many proofs `unfold allowedR L42.cx ..`.
- StartNode.lean 102-116: `g3` is about `24#i32`, and `eib` says `≤ 24`.
- Geo.lean: `geo_core` is no longer needed. Replace its four uses (`exact geo_core ..`) by `exact (allowedR_eq _).symm.trans hA'` and delete the theorem.
  The hypothesis `hN : N ≤ 50` of `step_geom_ok_spec` and of the child specification may still be needed for `i32` bounds; raise it to 52 (W7 needs it).
- Geometry.lean `box_arith`: delete it when nothing uses it. This removes the only statement that would be false at N = 52 (it gives 26, the old box was 25).
- `P/Obl.lean`, `P/WalkGap.lean`, `P/Rel.lean` comments: "wider than L42" is now "equal to L42".
- `P/Tau/Upd.lean` `ray_allowed` (x ≤ 27, z = 0) is unaffected.

### 5.3 Statements that spell the state
`P/Main.lean` `LeafHyps` and `P/Tau/Upd.lean`: if the insertion of `kh` was right, they elaborate; a wrong position gives
"application type mismatch ... Array U64 22". The order is the order of `search.Stats` in Types.lean.

## 6. Order of building
1. `lake build L42.SP.Main L42.Final` in `L/ci` (one minute).
2. Rel, Geometry, Geo, Select, Dominate, WalkDfs/Sound with `lf.py check`/`file`, one declaration at a time.
3. `lf.py sweep` for the list of all broken files. Expect 15 to 25 files. Repair from the bottom of the import order.
4. `lake build U2rs`, one builder, nothing beside it. Everything rebuilds; expect tens of minutes. Slow files: LeafNode 165 s, WcTable 140 s.
5. `lake build` in `U/bridge`. This is the first check that `L42.MathPath` accepts the new box.

## 7. If something fails
| Symptom | Cause and action |
|---|---|
| Aeneas is killed | another process used memory; run it again alone |
| `maxRecDepth` in Funs.lean | `aeneas.sh` already passes 20000; do not edit Funs.lean |
| a generated frame lemma fails | a function was added or lost an argument; run gwframes.py again, then read the function in Funs.lean. Never edit `*Gen.lean` |
| `simp` leaves `if false = true ..` in Sound.lean | an old `hselfc` rewrite did work for a second `if`; use `Bool.false_eq_true, ite_false` alone |
| Sound.lean: binds are off by one | `self_ok` had its own binds; compare the generated `w3_dfsc_loop0.body` before and after |
| MathPath file fails in the bridge | it unfolds `allowedB` or `Box`; none does by grep. Report before editing the original |

## 8. Definition of done
- `git diff a5a24329 -- U/src` is empty, `check_generated.sh` passes, and `selfc` does not occur under `U/lean`.
- `lake build U2rs` and the bridge build pass. `Axioms.lean` prints only `propext`, `Classical.choice`, `Quot.sound`.
- Statements of the top theorems are unchanged, except that `Opts.selfc` is gone.
- `difftest.sh`: the C++ reference has neither the new z bound nor the KHIST line, so stderr differs by design. Record stdout only.
- PROOF_STATUS.md, Refine/PROGRESS.md and plan/SPEC.md name `a5a24329` as the source and say that the U2rs and L42 boxes are equal.

What this does not prove: that the deployed binary was compiled from this source. It records only that the proof is about the source of the target commit.

Size: lean44 60 lines (done), mechanical 150 to 250 lines, by hand 100 to 150 lines. Mostly machine time for the builds.
