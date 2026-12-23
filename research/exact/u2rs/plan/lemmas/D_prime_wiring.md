# Item D: Prime Phase 4 — Wiring `-prime -stair -plane4` into `Proofs/Refine`

- **Status**: Free (starts after Item C merges; Prime phases 1–3 — `Plane/Undo.lean`, `Restore.Core`/`Kept.plane`, `Plane/NodeInv.lean` — are already merged on `claude/issues`).
- **Reference plan**: `../02_prime.md` (Section 6).
- **Files touched**: `Refine/{Node,Step,Enter,Body,Tree,Restore,StartNode,LeafNode,Top}.lean`, `Bridge/Join.lean`.

---

## 1. Core Architectural Insight

Currently `NodeInv` carries `cdef0 : ∀ q < 3, (s.cdef.val[q]!).val ≤ 0` and `Opts` pins `prime = false`, `plane4 = false`.
Prime Phase 3 already proved `PlaneAt w s H T` (`Plane/NodeInv.lean`), which uniformly abstracts both cases (`prime = false → cdef ≤ 0`, `prime = true → PlaneInv w s H T`).

The single key structural move in Item D is **splitting `NodeInv` into `NodeCore` + `PlaneAt`**:
- Between `step_prime_in` and `step_push` (and inside `closing` between `plane_step` and `plane_undo`), the search state satisfies every invariant *except* the plane fields (`PlaneOnly s s1`).
- Factoring out `NodeCore` lets `tests_head`/`tests_tail`/`leaf_finds` transport across `PlaneOnly` in one line (`NodeCore.planeOnly`) without duplicating invariants.

---

## 2. Lemma Dependency Graph

```mermaid
flowchart TD
    NC["Node.lean<br/>NodeCore + NodeInv.plane : PlaneAt<br/>NodeCore.planeOnly<br/>Opts: drop prime/plane4, add stair & plane4=prime<br/>WordHyps.prime"] --> ST
    NC --> SN["StartNode.lean<br/>planeInv_root + start_plane"]
    NC --> LN["LeafNode.lean<br/>node_reads & leaf_finds take NodeCore<br/>closing_finds: closing_step + plane_step_inv + plane_undo_frame"]
    ST["Step.lean<br/>tests_inv generic over Q : Srch -> Prop<br/>tail_node: PlaneAt -> planeAt_cdef + planeState_of_inv"] --> EN["Enter.lean<br/>face_accepts -> planeAt_face<br/>pre1_accepts: cdef <= gq on post-face s1<br/>tests_head/tail take NodeCore + PlaneAt"]
    EN --> BO["Body.lean<br/>prime_in_off -> planeAt_step<br/>body_rest: prime_out_out -> prime_out_frame"]
    NC --> TR["Tree.lean + Restore.lean<br/>TreeFacts.* conclude PlaneKeep<br/>NodeInv.restore uses planeAt_congr"]
    SN --> TOP["Top.lean<br/>NodeInv.flags + rcFull-minus-tau Opts example"]
    LN --> TOP
    BO --> TOP
    TR --> TOP
    TOP --> BR["Bridge/Join.lean<br/>WordHyps.prime from Copies.lean"]
```

---

## 3. File-by-File Lemma Plan

1. **`Refine/Node.lean`**:
   - `Opts`: remove `prime = false`, `plane4 = false`; add `stair : c.prime = true → c.stair = true` and `plane4 : c.plane4 = c.prime`. Keep `Campaign.prime : c.prime = false` until Item G deletes `Campaign`.
   - `WordHyps`: add `prime : c.prime = true → U2rs.Plane.PrimeWord w`.
   - Split `NodeInv` into `structure NodeCore w s occ st` (all fields except `cdef0`) and `structure NodeInv extends NodeCore w s occ st` with `plane : U2rs.Plane.PlaneAt w s st.H st.T`.
   - Add transport lemma:
     ```lean
     theorem NodeCore.planeOnly (h : NodeCore w s occ st) (e : U2rs.Plane.PlaneOnly s s1) :
         NodeCore w s1 occ st
     ```
     *(Tip: generalize the 6 plane fields of `s1` before `subst` to avoid dependent motive errors.)*

2. **`Refine/Step.lean`**:
   - Delete `face_frame`; generalize `tests_inv` over a post-face predicate `Q : Srch → Prop` preserved by `{ y with gw := g, st := z }` (instantiated with `Q := fun y => PlaneAt w y st1.H st1.T`), threading `Q` into `hpre` (`pre1_ok`) and the post-`update2` state.
   - In `tail_node`: replace `hcd2 : cdef ≤ 0` with `PlaneAt w s2 st1.H st1.T`; derive `hcdef` via `planeAt_cdef`, `hplane` via `planeState_of_inv` + `Plane.chain_of_rel`, and reconstruct `NodeInv.plane` via `planeAt_congr` (`update2` writes no plane fields while `tau = 0`).

3. **`Refine/Enter.lean`**:
   - `face_accepts` delegates directly to `U2rs.Plane.planeAt_face`.
   - `pre1_accepts`: weaken `cdef ≤ 0` to `∀ q < 3, (s1.cdef.val[q]!).val ≤ U2rs.Travel.gq w st1.H st1.T q` on the **post-face** state `s1` (not pre-face!).
   - `upd_head`, `upd_tail`, `tests_head`, `tests_tail`: take `hI : NodeCore ...` and the pushed state's `PlaneAt` as an explicit hypothesis.

4. **`Refine/Body.lean`**:
   - Replace `prime_in_off` with `U2rs.Plane.planeAt_step` (yields `pv.ok = true`, `PlaneOnly s s1`, and `step_push ... → PlaneAt w s2 H T`).
   - Pass `hI.toNodeCore.planeOnly po` into `tests_head` / `tests_tail`.
   - In `body_rest`: replace `prime_out_out` with `U2rs.Plane.prime_out_frame`.

5. **`Refine/Tree.lean` & `Refine/Restore.lean`**:
   - Extend `TreeFacts.body`, `TreeFacts.from_`, `TreeFacts.dfs` to conclude `PlaneKeep s s'` (already proved in `Restore.Kept.plane`!).
   - Update `NodeInv.restore` to re-establish `plane` via `planeAt_congr` using `PlaneKeep` + `DfsRestore` (`cdef, nlo, nhi, zr4, c, nh, nt, pb`).

6. **`Refine/StartNode.lean` & `Refine/LeafNode.lean`**:
   - `StartNode.lean`: build `NodeInv.plane` from `planeInv_root` + `start_plane`.
   - `LeafNode.lean`: generalize `node_reads` and `leaf_finds` to `NodeCore`. In `closing_finds` (`prime = true` branch): `Plane.closing_step` shows the `cdef` sum is 0 (no cut), `plane_step_inv` gives `PlaneOnly s s1`, `leaf_finds` applies via `NodeCore.planeOnly`, and `plane_undo_frame` preserves `out`.

7. **`Refine/Top.lean` & `Bridge/Join.lean`**:
   - Update `NodeInv.flags` and add an `Opts` example with `prime, stair, plane4, face, aotc, aotp` all `true` (`tau = 0`).
   - In `Bridge/Join.lean`: fill `WordHyps.prime` from `planeOK_of_allRules`, `outerRulesP_of_allRules`, `plane4OK_of_allRules` (all in `Bridge/Copies.lean`).

---

## 4. Forward-Compatibility Seam for Item E (Tau)

- Do **not** delete the `prime = false` branch of `PlaneAt` yet (wait for Item E/G cleanup).
- Keep `PlaneKeep` cleanly separated from `tst` rows; Item E will add `TstAt` and `tst`-row preservation alongside `PlaneKeep` in `Restore.lean` and `Tree.lean`.
- `WalkFinish` needs no edits — only a rebuild.
