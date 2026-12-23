# High-Level Lemma Plan for PR #26 Open Items (B–G)

*Prepared by Neon against `srinjoysom11/-K-NOT_THEORY` branch `claude/issues` @ `304d3482`.*  
*Frozen Rust target: `chai314/-K-NOT_THEORY` `main` @ `a5a24329` (`--preset rcFast -range LO HI -perm affine-phi-v1`, prime knots `P = 1`, even `36 <= N <= 52`, `gwk <= 10`, symbolic `split`).*

This directory supplements the execution notes in `../02_prime.md`–`../07_top.md` with a **lemma-level architecture** for every open item in `HANDOFF.md`, grounded in the exact Lean signatures currently on `claude/issues` (post-Item A, post-Prime phases 1–3, post-Tau phase 1, and post-`RangeCover`/`Campaign` skeleton).

## Checked against the code (coordinator, at `698f92bf`)
The lemma names, the `upd_tau_off` and `len50` sites, the zero callers of `gw_dominate_spec` and the absence of
`bridge/port` copies of the patched `lean44` files were confirmed. The proof sketches and lemma statements were
**not** compiled: treat them as a plan. Corrections:
- `bridge/gen_cert.py` does not pin a binary hash. It takes `runner.u2rs.sha256` from the campaign file and keeps
  the rows that match; check that hash against the frozen binary yourself before using a certificate (item G).
- `Plane/FaceStep.lean` has one `s.c.selfc` hit, not two (item C).
- Builds: never run a full `lake build` or Aeneas beside another one. Two single-module jobs are fine
  (`lf.py` manages its slots).

---

## 1. Master Dependency DAG & Critical Path

```mermaid
flowchart TD
    A["Item A: Any even N <= 50 (DONE)"] --> C
    B["Item B: Tau Phase 2<br/>Proofs/Tau/Plane.lean<br/>(claimed on claude/uproof-tau1)"] --> C
    C["Item C: Source Switch to a5a24329<br/>+ L42 Cell Box (27,27,24)<br/>(REBUILDS EVERYTHING)"]
    C --> D["Item D: Prime Phase 4<br/>NodeCore + PlaneAt wiring<br/>(Proofs/Refine/*)"]
    C --> FA["Item F (Part A): 32-step walk<br/>h >= 1 away from tl<br/>(WalkTables / WalkFinish / WalkDfs)"]
    D --> E["Item E: Tau Phases 3 & 4<br/>TstAt + RayOk + upd2Rest_tau<br/>(Restore + Refine/*)"]
    FA --> FD["Item F (Part D): Bounds 50 -> 52<br/>and L <= 54<br/>(Rule/Base/L42/Bridge)"]
    E --> FD
    FD --> G["Item G: Final Theorem, Bridge<br/>& Range Certificates<br/>(Kernel.lean + Join + Campaign + Cert)"]
```

### Parallelism & Ordering Rules
1. **Wait for Item B before Item C**: Item C regenerates `U2rs/Types.lean` and `U2rs/Funs.lean`, which every proof file imports. Landing B first avoids rebasing `Tau/Plane.lean` across `Stats.kh` / `selfc`.
2. **Run Item C alone** (no concurrent Lean builds — Aeneas needs ~10 GB RAM).
3. **After Item C**, **Item D** (`Proofs/Refine/*`) and **Item F Part A** (`WalkTables/Heuristic`, `WalkFinish/*`, `WalkDfs/*`) are almost completely disjoint and can run in parallel (minor touch in `Refine/Node.lean` & `Refine/Step.lean` only at the end of F-A).
4. **Item E** follows Item D (same `Proofs/Refine/*` files).
5. **Item F Part D** (`50 -> 52`, `L <= 54`) touches `Rel.lean` (full rebuild); run once after D, E, and F-A land.
6. **Item G** lands last: discharges `FinishedRange.kernel` from `Opts`, generates `B/Cert/N50.lean`, and deletes retired `tau=0` / `prime=false` / `PartitionCampaign` code.

---

## 2. Index of Lemma Plans

| Item | Status on `304d3482` | Lemma Plan | Core Deliverable |
|---|---|---|---|
| **B** | Taken (`claude/uproof-tau1`) | [`B_tau_plane.md`](B_tau_plane.md) | `zrHyp_of_inv`, `inv_of_zrHyp` bridging `PlaneInv` ↔ `ZrHyp` |
| **C** | Free | [`C_source_switch.md`](C_source_switch.md) | `a5a24329` `Funs`/`Types`, `allowedR_eq`, `selfc` removal, partial `gw_dominate` |
| **D** | Free | [`D_prime_wiring.md`](D_prime_wiring.md) | `NodeCore` + `PlaneAt` split, generic `tests_inv`, full `-prime/-stair/-plane4` wiring |
| **E** | Free | [`E_tau_wiring.md`](E_tau_wiring.md) | `TstAt` restore invariant, `RayOk` + `upd2Rest_tau` + `tau_leaf_cut` wiring, full `rcFast` `Opts` |
| **F** | Free | [`F_n52_walk32.md`](F_n52_walk32.md) | Strict `w_h_pos` → `ValidNode.hdepth < w_r` (`walk_hi ≤ 32`), `50 → 52` & `L ≤ 54` sweep |
| **G** | Free | [`G_top_bridge_certs.md`](G_top_bridge_certs.md) | `Refine/Kernel.lean`, `Bridge/Join.kernelFinds`, `Campaign.lean` without `kernel` hyp, `Cert/N50.lean` |

---

## 3. Cross-Item Invariant Contracts (Do Not Break)

1. **`IsTask` must remain configuration-free**: `Bridge/Campaign.lean` joins `collect_prefixes` from one `RangeCall` to `run_prefix` on another call (which may differ in `threads`). Neither `PathNode` nor `IsTask` may depend on `c : u2rs.cfg.Cfg` across Items D, E, or F.
2. **No `sorry`, `axiom`, or `native_decide`**: `#print axioms` on top theorems must remain `{propext, Classical.choice, Quot.sound}`.
3. **Never frame-prove `Search.leaf` with `split at hok`**: Use `U2rs.Plane.leaf_keeps_any` (closure predicate method).
4. **No `total` spec on functions that increment `Stats` counters**: With `Stats.kh` added in Item C, `gw_dominate_total` becomes partial (`= ok` / `PSpec`), matching `Tau/Node.lean` (`upd_tau_pspec`).
5. **Small-N scope (`SPEC.md`)**: `L42/SP/Len8.lean` (`survive_len8`) is already merged and used in `Bridge/Campaign.lean`. Item F skips Parts B and C (`walk_hi_n` stays in `Opts` — for `n = 8..14`, `walk_hi < 8` satisfies `walk_hi_n` if those lengths are run with walk disabled, while `rcFast` covers `16 <= n <= 52` directly).
6. **Never edit `Funs.lean`, `Types.lean`, or `*Gen.lean` by hand**: Regenerate via `./aeneas.sh` and `gwframes.py`.

---

## 4. Agent Survival Kit (Lean 4.36 / Aeneas / 15 GB RAM)

- **Fast iteration loop**: Never run `lake build` while editing a lemma. Use `tools/leanfast/lf.py check <File> <decl> -g` per lemma → `lf.py file <File>` → `lf.py verify --one <File>` → `lf.py sweep` after wide refactors. Reserve `lake build U2rs` and `cd bridge && lake build` for final verification, and never run two full builds, or any build beside Aeneas (15 GB RAM ceiling).
- **48-field `Srch` record hygiene**:
  - Recursive frame equalities (`s1 = { s with f := s1.f, ... }`) fail `rw`/`subst` with `motive is not type correct` — always `generalize s1.f = x1 at e ⊢` for each listed field before `subst e` (see `Tau/Ray.lean:142` or `Plane/Undo.lean:restore_put`).
  - If `simp` or `omega` stalls on a goal containing `Srch`, `clear` unfolded monadic/record hypotheses or extract scalar facts (`have := ...`) before calling `omega`.
- **Zero `bridge/port/` re-porting needed for Items B–G**: None of the files edited in `lean44/L42/` (`Search`, `SP/Basic`, `SP/Walk`, `SP/State`, `SP/GW/Cell`, `Final`, `MathPath/{Capstone,Main,NoPrime}`) have copies in `u2rs/bridge/port/lean44/`.

