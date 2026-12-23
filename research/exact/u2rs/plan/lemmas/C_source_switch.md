# Item C: Source Switch to `a5a24329` + L42 Cell Box `(27, 27, 24)`

- **Status**: Free (starts once Item B merges; run **alone** — Aeneas + full `U2rs` rebuild requires ~10–15 GB RAM).
- **Reference plan**: `../04_source_switch.md`, `../04_lean44_box.patch`.
- **Target Rust commit**: `a5a24329` (`research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs`).

---

## 1. Why This Is Four Clean Sub-Problems

Inspecting `git diff a5a24329 -- research/exact/u2rs/src/` shows exactly 3 structural code changes affecting Lean proofs:
1. **Box unification (`search.rs`)**: `z <= 24` instead of `z <= 26` → matches `L42.allowedB` once `04_lean44_box.patch` is applied.
2. **`selfc` removal (`cfg.rs`, `gw3.rs`)**: `Cfg.selfc`, `self_end_ok`, `self_ok`, and two branches in `w3_dfsc` disappear.
3. **Histogram counter (`search.rs`, `gw3.rs`)**: `Stats.kh : [u64; 22]` added as last field of `Stats`, and `gw_dominate` increments `self.st.kh[min(kk, 21)] += 1` (checked `u64` addition!).

---

## 2. Lemma & Refactor Architecture

```mermaid
flowchart TD
    S1["1. Apply 04_lean44_box.patch<br/>L42.allowedB = (27,27,24)<br/>new vtx_z8 in L42/SP/Walk.lean"] --> S2["2. Checkout a5a24329 src/<br/>./aeneas.sh + ./check_generated.sh<br/>lake build U2rs.Funs"]
    S2 --> S3["3. Mechanical sweeps<br/>drop *.c.selfc, insert *.st.kh<br/>python3 gwframes.py"]
    S3 --> L1["4a. Box unification<br/>allowedR_eq : allowedR p = L42.allowedB p<br/>retire geo_core & box_arith"]
    S3 --> L2["4b. selfc deletion<br/>EnvMatch, WalkDfs/Sound,<br/>WalkFinish/{Env,WitInv,GapWalk}, Opts"]
    S3 --> L3["4c. Stats.kh partialization<br/>gw_dominate_total -> partial / PSpec<br/>Select.lean + Dominate.lean"]
    L1 --> B["5. lake build U2rs & bridge<br/>#print axioms check"]
    L2 --> B
    L3 --> B
```

---

## 3. Concrete Lemma Changes

### 3.1 L42 Cell Box Unification (`lean44` + `Rel`, `Geometry`, `Geo`, `StartNode`)
- **In `lean44`** (`git apply 04_lean44_box.patch`, commit alone first):
  - `L42.allowedB` and `L42.SP.allowed_pk` become `(27, 27, 24)`; `L42.SP.GW.Cell.Box` becomes `5..59, 5..59, 3..28`.
  - New `L42.SP.tvz_count` and `L42.SP.vtx_z8` (representative word with `len ≤ 52` has `z ≤ 8`) prove `allowed_vtx` under the tighter `z ≤ 24` box.
  - No `bridge/port/` file copies these 5 files; bridge consumes them through `U2rs`.
- **In `U2rs/Proofs`**:
  - `Rel.lean`: update `allowedR` to `z ≤ 24` (keep it a `def`, not `abbrev`, so `unfold allowedR` scripts stay intact), and add:
    ```lean
    theorem allowedR_eq (p : Nat) : allowedR p = L42.allowedB p := rfl
    ```
    Delete `allowedB_of_R`; prove `allowedR_of_B` as `by rw [allowedR_eq]; exact h`.
  - `Geo.lean`: replace the 4 uses of `geo_core` with `(allowedR_eq _).symm.trans hA'` and delete `geo_core`. Raise `hN` in `step_geom_ok_spec` to `52` while here (saves a second edit in Item F).
  - `Geometry.lean`: delete `box_arith` once unused (it was the only lemma that would fail at `N = 52`).
  - `Refine/StartNode.lean`: update `g3` (`24#i32`) and `eib` (`≤ 24`).

### 3.2 `selfc` Deletion (`WalkDfs/Sound`, `WalkFinish/*`, `Refine/{Node,Top}`)
- Delete `hselfc` from `EnvMatch` (`WalkDfs/Sound.lean`), `EnvBase` (`WalkFinish/Env.lean`), `WitInv.lean`, and `GapWalk.lean`.
- Delete `Opts.selfc` (`Refine/Node.lean`) and `selfc := ...` from `Top.lean` examples.
- In `WalkDfs/Sound.lean`, `w3_dfsc_loop0.body` loses the `self_ok` / `self_end_ok` binds and `if self.c.selfc` splits — simplify the bind chain directly.

### 3.3 `gw_dominate` Partialization (`Select/Select.lean`, `WalkTablesPrep/Dominate.lean`)
- **Key mathematical/Aeneas fact**: `self.st.kh[idx] += 1` is a checked `u64` addition in Aeneas. Therefore `gw_dominate` can now return `fail` on `u64` overflow, so `gw_dominate_total` (`⦃ ... ⦄`) is **unprovable without a `< 2^64 - 1` bound**.
- **Clean fix**:
  1. Convert `gw_dominate_total` to the partial form (`∀ kk s', gw_dominate s k = ok (kk, s') → ...`, or `PSpec`).
  2. Peel the new `kh` index/update/add binds between `gw_dominate_loop0` and `if kk0 > s1.c.gwk`, introducing `x := { s1 with st := { s1.st with kh := a } }`.
  3. Notice `GwPrepFrame` does **not** constrain `st`, so `Keeps ... s1 x` is trivial (`⟨GwPrepFrame by rfl, rfl, ...⟩`) and `gw_dominate_loop1_total` / `gw_select_total` apply unchanged to `x`.
  4. Keep `gw_dominate_spec_gen` verbatim (it is already partial); add `∀ j < 22, (s.st.kh.val[j]!).val < 2^64 - 1` to `gw_dominate_returns` (file-local).
  5. In `Dominate.lean`, delete `gw_dominate_spec` if unused (verify via grep), otherwise apply the same peel.
- **Generated frames**: Run `python3 U/tools/leanfast/gwframes.py` (regenerates `*Gen.lean` and `*Base.lean`; `st` is treated as a single field so `kh` needs no script edit).

---

## 4. Verification Order

1. `cd research/exact/lean44/ci && lake build L42.SP.Main L42.Final`
2. `git checkout a5a24329 -- research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs` → `./aeneas.sh` → `./check_generated.sh` → `lake build U2rs.Funs`
3. Check targeted files via `lf.py file`: `Rel`, `Geometry`, `Geo`, `Select/Select`, `WalkTablesPrep/Dominate`, `WalkDfs/Sound`
4. `lf.py sweep` to catch remaining `selfc`/`kh` hits in ~15–20 files, repair bottom-up
5. `lake build U2rs` and `cd ../bridge && lake build`; verify `#print axioms` and `grep -c selfc lean/U2rs/{Types,Funs}.lean` = `0, 0`.
