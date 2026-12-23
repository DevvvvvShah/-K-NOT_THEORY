# Item D: Prime Phase 4 — Wiring `-prime -stair -plane4` into `Proofs/Refine`

- **Status**: Free (starts after Item C merges; Prime phases 1–3 — `Plane/Undo.lean`, `Restore.Core`/`Kept.plane`, `TestsGw.lean` (`face_frame_any`), and `Plane/NodeInv.lean` — are already merged on `claude/issues`).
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
    NC["Node.lean<br/>NodeCore + NodeInv.plane : PlaneAt<br/>NodeCore.planeOnly (generalize 6 fields!)<br/>Opts: drop prime/plane4, add stair & plane4=prime<br/>WordHyps.prime"] --> ST
    NC --> SN["StartNode.lean<br/>planeInv_root + start_plane"]
    NC --> LN["LeafNode.lean:425<br/>node_reads & leaf_finds take NodeCore<br/>closing_finds: Plane.closing_step + plane_step_inv + plane_undo_frame"]
    ST["Step.lean:154,229<br/>face_frame -> Plane.face_frame_any<br/>tests_inv generic over Q : Srch -> Prop<br/>tail_node: PlaneAt -> planeAt_cdef + planeState_of_inv"] --> EN["Enter.lean:31,66,284,479<br/>face_accepts -> planeAt_face<br/>pre1_accepts: cdef <= gq on POST-FACE s1<br/>tests_head/tail take NodeCore + PlaneAt"]
    EN --> BO["Body.lean:74,82,116,205,294<br/>prime_in_off -> planeAt_step<br/>body_rest: prime_out_out -> prime_out_frame"]
    NC --> TR["Tree.lean:44,61 + Restore.lean:633<br/>TreeFacts.* conclude PlaneKeep (already in Kept!)<br/>NodeInv.restore uses planeAt_congr"]
    SN --> TOP["Top.lean<br/>NodeInv.flags + rcFull-minus-tau Opts example"]
    LN --> TOP
    BO --> TOP
    TR --> TOP
    TOP --> BR["Bridge/Join.lean<br/>WordHyps.prime from Copies.lean"]
```

---

## 3. File-by-File Lemma & Oracle Checklist

1. **Restore side is already 90% done**:
   - `Plane/Undo.lean:780` (`closing_keeps`), `Restore.Kept.plane`, and `TestsGw.lean:78` (`Plane.face_frame_any`) are already on `claude/issues`.
   - Only `Refine/Tree.lean:44–52` (`TreeFacts.{body, from_, dfs}`) needs `PlaneKeep s s'` added to its conclusions, wired in `Restore.lean:633` (`treeFacts`), and consumed in `NodeInv.restore` (`Tree.lean:61`) via `planeAt_congr`.

2. **`Refine/Node.lean`**:
   - `Opts`: remove `prime = false`, `plane4 = false`; add `stair : c.prime = true → c.stair = true` and `plane4 : c.plane4 = c.prime`. Keep `Campaign.prime : c.prime = false` until Item G deletes `Campaign`.
   - `WordHyps`: add `prime : c.prime = true → U2rs.Plane.PrimeWord w`.
   - Split `NodeInv` into `structure NodeCore w s occ st` (all fields except `cdef0`) and `structure NodeInv extends NodeCore w s occ st` with `plane : U2rs.Plane.PlaneAt w s st.H st.T`.
   - Add `NodeCore.planeOnly (h : NodeCore w s occ st) (e : U2rs.Plane.PlaneOnly s s1) : NodeCore w s1 occ st`.
     - **Motive trap**: `PlaneOnly s s1` is recursive (`s1` appears on both sides). Always `generalize` the 6 plane fields (`crs, cmn, cmx, cdef, badl, runm`) of `s1` before `subst e` (exact idiom of `Plane/Undo.lean:restore_put`).

3. **`Refine/Step.lean` (lines 130, 154, 169, 229)**:
   - Delete `face_frame` (line 130); at line 169 use `U2rs.Plane.face_frame_any hx0` (returns `⟨nlo, nhi, cdef, hfr, hcd⟩`).
   - Parameterize `tests_inv` (line 154) by `Q : Srch → Prop` with `(hQ : ∀ y g z, Q y → Q { y with gw := g, st := z })`, instantiated at `Enter.lean:284,479` with `Q := fun y => PlaneAt w y st1.H st1.T`.
   - In `tail_node` (line 229): replace `hcd2 : cdef ≤ 0` with `PlaneAt w s2 st1.H st1.T`; derive `hcdef` via `planeAt_cdef`, `hplane` via `planeState_of_inv` + `Plane.chain_of_rel`, and reconstruct `NodeInv.plane` via `planeAt_congr` (`update2` writes no plane fields while `tau = 0`).

4. **`Refine/Enter.lean` (lines 31, 66, 284, 479)**:
   - `face_accepts` (line 66) delegates directly to `U2rs.Plane.planeAt_face`.
   - **Ordering trap in `pre1_accepts` (line 31)**: `pre1_ok` runs **after** `step_face`. Pass `∀ q < 3, (s1.cdef.val[q]!).val ≤ U2rs.Travel.gq w st1.H st1.T q` on the **post-face** state `s1` (from `planeAt_cdef` applied to `Q s1`), never the pre-face state.
   - `upd_head`, `upd_tail`, `tests_head`, `tests_tail`: take `hI : NodeCore ...` and the pushed state's `PlaneAt`.

5. **`Refine/Body.lean` (lines 74, 82, 116, 205, 294)**:
   - Replace `prime_in_off` (lines 205, 294) with `U2rs.Plane.planeAt_step` (yields `pv.ok = true`, `PlaneOnly s s1`, and `step_push ... → PlaneAt w s2 H T`), passing `hI.toNodeCore.planeOnly po` into `tests_head` / `tests_tail`.
   - In `body_rest` (line 116): replace `prime_out_out` with `U2rs.Plane.prime_out_frame`; delete `prime_in_off` and `prime_out_out`.

6. **`Refine/StartNode.lean` & `Refine/LeafNode.lean` (line 425)**:
   - `StartNode.lean`: build `NodeInv.plane` from `planeInv_root` + `start_plane`.
   - `LeafNode.lean`: generalize `node_reads` and `leaf_finds` to `NodeCore`. In `closing_finds` (`prime = true` branch): `Plane.closing_step` (`Plane/Closing.lean:17`) gives `cdef` sum `= 0` (no cut), `plane_step_inv` gives `PlaneOnly s s1`, `leaf_finds` applies via `h.toNodeCore.planeOnly po`, and `plane_undo_frame` preserves `out`.

7. **`Refine/Top.lean` & `Bridge/Join.lean`**:
   - Update `NodeInv.flags` and add an `Opts` example with `prime, stair, plane4, face, aotc, aotp` all `true` (`tau = 0`).
   - In `Bridge/Join.lean`: fill `WordHyps.prime` from `planeOK_of_allRules`, `outerRulesP_of_allRules`, `plane4OK_of_allRules` (all in `Bridge/Copies.lean`).

---

## 4. Forward-Compatibility Seam for Item E (Tau)

- Keep the `prime = false` branch of `PlaneAt` intact (Item G deletes it).
- `WalkFinish` needs no edits — only a rebuild.
