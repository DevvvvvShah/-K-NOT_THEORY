# W4: the range driver

Goal (SPEC): `-range LO HI -perm affine-phi-v1` runs a bijection of the task indices, so ranges that cover `[0, total)` cover every task.
`U` = research/exact/u2rs, `P` = U/lean/U2rs/Proofs. Target source: `a5a24329`.

Attached, all in the plan folder:
| File | State |
|---|---|
| `06_crate/` (`Cargo.toml`, `gen.py`, `src/`, `lean_out/`) | complete; `cargo test` passes; Charon and Aeneas translate it in 3 s |
| `06_skeleton_Driver.lean` | statements, elaborate against the generated files; proofs open |
| `06_Protocol.lean` | complete, no `sorry`, core Lean only |

## 1. What already exists
`P/PartitionCampaign.lean` has a **hand-written** Lean model of the driver (`Driver.packTask`, `unpackTask`, `affineMultiplier`, `mapTaskIdx`) with the theorems
`unpack_pack`, `affineMultiplier_coprime`, `mapTaskIdx_surj`. `P/RangeCover.lean` has `affinePerm_injective`, `_surjective` and `coversCheck_sound`.
What is missing is the link from this model to the Rust text. W4 supplies it. The mathematics is done.

## 2. What can be translated
| Function in driver.rs | Treatment |
|---|---|
| `gcd_u128`, `map_task_idx` | copied verbatim, translated |
| `affine_multiplier` | verbatim, except that the two `f64` lines become an argument `base: i128`. The theorem holds for every `base` |
| `Prefixes::new`, `Prefixes::run` | the original uses iterators and Aeneas fails on it (tried: "Internal error"). Hand-written `while` mirrors `pack`, `unpack` are translated instead. A Rust test compares them with the original text: lengths 0 to 21, 20,000 random prefixes each |
| `range_worker`, threads, atomics, the lock | not translatable. `06_Protocol.lean` is a hand-written transition system of the claiming loop, with a proof |
| printing, sorting, SHA-256, file output | trusted |

The driver itself is not modified. `gen.py DRIVER_RS --check` fails if the copied functions no longer equal the driver's text, so the link is checked, not assumed.

## 3. Steps

### 3.1 The crate
1. Copy `06_crate/{Cargo.toml,gen.py,src}` to `U/drvcheck/`. Add `Cargo.lock`, `target/`, `*.llbc` to its `.gitignore`.
2. If W5 is not merged yet, `U/src/driver.rs` is the old text (no KHIST line). The copied functions are the same in both; `gen.py` passes on either. Run it on `U/src/driver.rs`.
3. Script `U/drvcheck/run.sh`: `gen.py ../src/driver.rs --check`, `cargo test`, `charon cargo --preset=aeneas -- --lib`,
   `aeneas -backend lean u2drv.llbc -dest <tmp> -split-files`, compare with the committed Lean files. Same tool paths as `U/aeneas.sh`. Light: seconds, little memory.

### 3.2 The Lean library
1. Put `lean_out/{Types,Funs}.lean` into `U/lean/U2drv/`. The generated import is `U2drv.Types`, so the folder name is fixed.
2. In `U/lean/lakefile.lean` add `lean_lib U2drv` before `lean_lib U2rs`. Do not mark it default; it is built through the import.
   No `FunsExternal` file is needed.

### 3.3 `P/Driver.lean` (from the skeleton)
In this order:
1. `gcd_spec`. `loop_ok_inv` with the invariant `Nat.gcd x.val y.val = Nat.gcd a.val b.val`. Step: `Nat.gcd_rec` and `UScalar` remainder. End: `b = 0`.
2. `multiplier_coprime`. `loop_ok_inv` with the trivial invariant and the postcondition `Nat.Coprime r t`. Every exit is either `1`, or a value v with
   `0 < v < t` and `gcd_u128 v t = 1`; use `gcd_spec`. Casts: `i128 → u128` and `i128 → usize` keep v because `0 < v < t = total`; one lemma for each cast, used for `base`, `hi`, `lo`.
   The body has 13 leaves. Prove one lemma `exit_ok` for a candidate v and close the leaves with `repeat' first`.
   Total 0 and 1 return 0 before the loop: `gcd 0 1 = 1`, and 0 is the excluded case.
3. `map_task_idx_spec`. The u128 product cannot overflow (two factors below 2^64), but the theorem starts from `= ok r`, so this is not needed. The cast back to `usize` keeps the value: it is below `total`.
4. `driver_perm_bijective` from 2 and `RangeCover.affinePerm_injective`, `_surjective`.
5. `pack_spec`. Invariant: `v = packTask (first i letters)`, `i ≤ len`, all earlier letters in 0..5.
   `packTask` recurses from the front, the loop adds at the back: first prove
   `packTask (p ++ [d]) = packTask p + d * 8 ^ p.length`, and `packTask p < 8 ^ p.length` is there (`packTask_lt`), so `|||` is `+` (`Nat.shiftLeft_add_eq_or_of_lt`).
   The bound 21 is needed: `d << 3i` keeps its bits only for `3i + 3 ≤ 63`.
6. `unpack_pack`. Invariant: the first i entries of `buf` are `Driver.unpackTask i v`. Then `Driver.unpack_pack`.

Do not use `step` on the whole body of the multiplier loop: 13 leaves with casts make it slow. Peel with `bind_eq_ok`.

### 3.4 `P/Protocol.lean`
Copy `06_Protocol.lean`. It proves `reported_range_done`: when all threads have ended, every index in `[lo, min next target)` was run. That is the interval the driver prints as `lo .. hi`.
Put the correspondence into the file header, line by line:
| driver.rs | model |
|---|---|
| `next.fetch_add(1)` returns `t < target_hi`; `tasks.run(..)` starts | `claim` |
| the same with `t >= target_hi`; `break` | `leave` |
| `tasks.run` returned and `take_from(&mut s.out)` is done | `finish` |
| `stopping` or `-max-secs` breaks **before** `fetch_add` | no step: nothing was claimed |
| `std::thread::scope` returned | `running = []` |
| `done_hi = next.min(target_hi)` | `min s.next target` |
A panic in a thread ends the process (`panic = "abort"`), so no report is printed.

## 4. The task list and `threads`
All calls of a campaign must have the same task list. The list is a function of `Cfg`, and calls differ in one field, `threads` (`-threads $cores`).
- The kernel never reads `threads`: in the sources it occurs only in cfg.rs (definition, default), main.rs and driver.rs. In Funs.lean it is only cloned and passed on.
- In Lean this is not a theorem. Proving "`threads` does not matter" means a commutation lemma for every function of the kernel. I do not recommend it.
- Do this instead: the certificate takes `L` as the list of every call (a field, see 07). Add to `run.sh` a check that `threads` does not occur in `src/{search,gw3,reducer,libtab}.rs` outside comments.
- The workflow checks only that the **number** of tasks agrees.

## 5. What stays trusted after W4 (write it into PROOF_STATUS.md)
1. The mirrors `pack`, `unpack` equal the iterator code (tested, not proved).
2. The transition system describes `range_worker` and the memory model of `SeqCst` counters.
3. One `Search` per thread, drained after each task, and the merged words are all printed.
4. All calls use one multiplier. The float expression is the same on every machine (IEEE `sqrt`, division, `floor`), but the ledger does not store `perm_a`. Expected values: N = 48: 200681 (T = 324710), N = 50: 201829 (T = 326566),
   N = 52: 202349 (T = 327409). For N = 50 the float gives 201828, which is not coprime, and the search moves to +1.
5. `main.rs`: the preset gives the `Cfg` that `Opts` describes. Compare by reading; it is 60 lines.

## 6. Failure points
| Symptom | Action |
|---|---|
| `Usize` bounds: `total < 2^64` not found | Aeneas leaves the width of `Usize` open; `scalar_tac` knows `Usize.max ≤ U64.max`. The cast `total as i128` needs only this |
| `massert` in `pack` | a failed assertion is `fail`, so `= ok` gives the bound; there is a lemma for `massert = ok ()`, or `unfold massert; split` |
| `gen.py` assertion on the float lines | the driver changed: stop and report |

## 7. Order, size, parallel work
The crate and Protocol first (half an hour), then Driver.lean 1 to 6. About 250 lines of proof. All files are new; only `lakefile.lean` and `U2rs.lean` (imports) are shared.
W4 can run now, beside W1, W3 and W5, in one Lean slot. It does not depend on `U2rs.Funs`; it imports PartitionCampaign only for the model. If that import costs rebuilds during W5, move `namespace Driver`
(up to `mapTaskIdx_surj`) into its own file `P/DriverModel.lean`. W9 needs that anyway.

## 8. Definition of done
- `run.sh` passes; the committed Lean files equal the generated ones.
- `Driver.lean` and `Protocol.lean` build without `sorry`; axioms are the three standard ones or fewer.
- The header D1-D6 of PartitionCampaign.lean is replaced by section 5 above.
