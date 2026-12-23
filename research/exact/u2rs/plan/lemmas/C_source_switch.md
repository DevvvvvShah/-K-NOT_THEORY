# Item C: Source Switch to `a5a24329` + L42 Cell Box `(27, 27, 24)`

- **Status**: Free (starts once Item B merges; run **alone** — Aeneas + full `U2rs` rebuild requires ~10–15 GB RAM).
- **Reference plan**: `../04_source_switch.md`, `../04_lean44_box.patch`.
- **Target Rust commit**: `a5a24329` (`research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs`).
- **Verified against live diff**: `Cargo.toml`, `reducer.rs`, and `libtab.rs` are identical to `a5a24329`; no new Rust stdlib calls are added, so `FunsExternal.lean` needs **zero** edits.

---

## 1. Exact Structural Changes in `a5a24329`

1. **Box unification (`search.rs:243`)**: `z <= 24` instead of `z <= 26` → identical to `L42.allowedB` once `04_lean44_box.patch` is applied.
2. **`selfc` removal (`cfg.rs`, `gw3.rs`)**: `Cfg.selfc`, `self_end_ok`, `self_ok`, and the two `&& (!self.c.selfc || ...)` guards in `w3_dfsc` disappear.
3. **Histogram counter (`search.rs`, `gw3.rs`)**: `Stats.kh : [u64; 22]` added as the last field of `Stats`, `Stats::add` gains a `q0 < 22` loop (zero Lean callers), and `gw_dominate` adds `self.st.kh[if kk > 21 { 21 } else { kk }] += 1` (checked `u64` addition!).

---

## 2. Lemma & Refactor Architecture

```mermaid
flowchart TD
    S1["1. Apply 04_lean44_box.patch<br/>L42.allowedB = (27,27,24)<br/>new vtx_z8 in L42/SP/Walk.lean"] --> S2["2. Checkout a5a24329 src/<br/>./aeneas.sh + ./check_generated.sh<br/>lake build U2rs.Funs"]
    S2 --> S3["3. Exact mechanical sweeps<br/>5 files s.c.selfc, 3 files st.w3r -> st.w3r st.kh<br/>python3 U/tools/leanfast/gwframes.py"]
    S3 --> L1["4a. Box unification<br/>allowedR_eq : allowedR p = L42.allowedB p<br/>delete geo_core + box_arith + allowedB_of_R"]
    S3 --> L2["4b. selfc deletion<br/>WalkDfs/Sound (check c1 tuple drop!)<br/>Env, WitInv, GapWalk, Node, Top"]
    S3 --> L3["4c. Stats.kh partialization<br/>Select.gw_dominate_total -> partial<br/>delete unused Dominate.gw_dominate_spec"]
    L1 --> B["5. lake build U2rs & bridge<br/>#print axioms check"]
    L2 --> B
    L3 --> B
```

---

## 3. Exact File & Line Hit Inventory (Audited on `claude/issues`)

### 3.1 Mechanical Sweeps (Do Not Hand-Edit `*Gen.lean`)
- **`s.c.selfc` in handwritten proof files (5 files)**:
  - `Face/Crank.lean` (628, 672)
  - `Face/Cyc.lean` (252, 383, 520, 541)
  - `Plane/FaceStep.lean` (2 hits)
  - `Tau/Dec.lean` (50, 90, 171, 257)
  - `Select/Select.lean` (465, 476 — **comma-separated** `s.c.lib, s.c.selfc, s.allowed`: ensure no `, ,` remains)
  - *(The 7 `*Gen.lean` files — `Clean/Ep/Hc/Ln/Only/Rows/WsGen.lean` — are regenerated automatically by `python3 U/tools/leanfast/gwframes.py`.)*
- **`s.st.w3r` → `s.st.w3r s.st.kh` (3 files — includes new Tau Phase 1 hit!)**:
  - `Main.lean` (`LeafHyps`: 337, 346, 356, 365)
  - `Tau/Upd.lean` (57–58, 124–125)
  - **`Tau/Frame.lean` (`sites_at`: 73–74)** — added after `04_source_switch.md` was written!
- **`hselfc` / `Opts.selfc` (6 files)**:
  - `Refine/Node.lean` (`Opts.selfc`), `Refine/Top.lean` (examples)
  - `WalkDfs/Sound.lean` (231, 255, 746, 780, 889)
  - `WalkFinish/Env.lean` (97, 111)
  - `WalkFinish/WitInv.lean` (88, 108)
  - `WalkFinish/GapWalk.lean` (489)

### 3.2 `WalkDfs/Sound.lean` Subtle Aeneas Tuple-Shape Trap (Lines 743–785 & 889)
- In `gw3.rs:658`, `if !blocked && (!self.c.selfc || self.self_end_ok(...))` collapses to `if !blocked`.
- **Oracle warning**: Because `self.c` is no longer read inside that inner `if` block, Aeneas may drop `c1` from the returned tuple at line 743 (`⟨a1, i4, fnd1⟩` instead of `⟨c1, a1, i4, fnd1⟩`). Inspect `w3_dfsc_loop0.body` in the regenerated `Funs.lean` at the `r = sc.tl` branch first: if `c1` is gone, delete `hc1` (lines 744–753) and `c := sc.c` in `hF_tl`.
- At line 889 (`if d + 1 + h <= w_r`), delete `hsc1c` and drop `hsc1c, Bool.false_eq_true, ite_false` from line 890 so `simp only [hH_ok, ite_true] at hbody` closes the branch cleanly.

### 3.3 `gw_dominate` Partialization (`Select/Select.lean`, `WalkTablesPrep/Dominate.lean`)
- **Caller audit**:
  - `Select.gw_dominate_spec_gen` (`Select.lean:688`) is the **only** theorem used outside `Select.lean`, and it is **already partial** (`= ok (kk, s')`).
  - `WalkTablesPrep/Dominate.lean:287` (`gw_dominate_spec`) has **zero callers anywhere** — delete it instead of repairing it!
  - `Select.gw_dominate_returns` (`Select.lean:704`) is file-local (zero external callers).
- **Exact Aeneas peel in `Select.gw_dominate_total` (`Select.lean:643`)**:
  - Because `self.st.kh[idx] += 1` is a checked `u64` addition, `gw_dominate_total` can no longer be total (`⦃ ... ⦄`) without a `< 2^64 - 1` bound on `kh`.
  - Change `gw_dominate_total` to partial (`{kk s'} (hok : u2rs.gw3.Search.gw_dominate s k = ok (kk, s')) → ...`), peel `gw_dominate_loop0` via `gw_dominate_loop0_total`, then peel the two new `ok_bind_inv`s (`Std.Array.index_mut_usize s1.st.kh idx` and `v + 1#u64`), set `x := { s1 with st := { s1.st with kh := kh1 } }`, and apply the existing `finish` / `gw_dominate_loop1_total` / `gw_select_total` unchanged (`GwPrepFrame` does not mention `st`, so `Keeps` holds on `x` by `rfl`).
  - `gw_dominate_spec_gen` becomes a 3-line wrapper around partial `gw_dominate_total`. Give `gw_dominate_returns` the hypothesis `∀ j < 22, (s.st.kh.val[j]!).val < 2^64 - 1` (or remove it).

### 3.4 L42 Cell Box Unification (All 3 Old Lemmas Delete Together)
- Apply `04_lean44_box.patch` first and commit alone (`cd research/exact/lean44/ci && lake build L42.SP.Main L42.Final`). Zero `bridge/port/` files copy the 5 patched files.
- `allowedB_of_R` (`Rel.lean:57`) and `box_arith` (`Geometry.lean:127`) are used **only** inside `geo_core` (`Geo.lean:75`), which has exactly **4** call sites (`Geo.lean:337, 432, 550, 647`).
- In `Rel.lean`: update `allowedR` to `z ≤ 24` (keep as `def`, not `abbrev`), add `theorem allowedR_eq (p : Nat) : allowedR p = L42.allowedB p := rfl`, prove `allowedR_of_B` as `by rw [allowedR_eq]; exact h`, and delete `allowedB_of_R`.
- In `Geo.lean`: replace the 4 `geo_core` calls with `exact (allowedR_eq _).symm.trans hA'`, delete `geo_core`, and bump `hN : N ≤ 50 → 52` in `step_geom_ok_spec` (saves touching `Geo.lean` again in Item F).
- In `Geometry.lean`: delete `box_arith`.
- In `Refine/StartNode.lean`: update `g3` (`24#i32`) and `eib` (`≤ 24`).

---

## 4. Verification Order

1. `cd research/exact/lean44/ci && lake build L42.SP.Main L42.Final`
2. `git checkout a5a24329 -- research/exact/u2rs/src/{cfg,driver,gw3,main,reducer,search}.rs` → `./aeneas.sh` → `./check_generated.sh` → `lake build U2rs.Funs`
3. Mechanical edits (`s.c.selfc`, `st.w3r`, `gwframes.py`), then `lf.py file` on `Rel`, `Geometry`, `Geo`, `Select/Select`, `WalkTablesPrep/Dominate`, `WalkDfs/Sound`, `Tau/Frame`
4. `lf.py sweep` to catch any remaining hits, repair bottom-up
5. `lake build U2rs` and `cd ../bridge && lake build`; verify `#print axioms` = `{propext, Classical.choice, Quot.sound}` and `grep -c selfc lean/U2rs/{Types,Funs}.lean` = `0, 0`.
