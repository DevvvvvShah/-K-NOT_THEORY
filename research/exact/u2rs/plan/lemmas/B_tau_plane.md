# Item B: Tau Phase 2 — Plane-to-Tau Adapter (`Proofs/Tau/Plane.lean`)

- **Status**: Claimed on branch `claude/uproof-tau1` (open on `claude/issues`). Included here for completeness and to pin the exact interface expected by Items C and E.
- **Target file**: new `research/exact/u2rs/lean/U2rs/Proofs/Tau/Plane.lean` (added to `U2rs.lean`).
- **Imports**: `U2rs.Proofs.Plane.NodeInv`, `U2rs.Proofs.Tau.Ray`.

---

## 1. Goal

Bridge the plane bookkeeping invariant (`U2rs.Plane.PlaneInv`, proved in Prime Phase 3) and the tau ray-addition precondition/postcondition (`U2rs.Tau.ZrHyp`, proved in Tau Phase 1), so that Item E can enter `upd2Rest_tau` from `PlaneInv` and re-establish `PlaneInv` from the post-tau state `tauPut sC s5`.

---

## 2. Lemma Dependency Graph

```mermaid
flowchart LR
    U["Tau.up_of_plane4<br/>(already in Tau/Ray.lean)"] --> Z["zrHyp_of_inv"]
    PI["PlaneInv w s H T<br/>(Book, StairB, StairW, Rep)"] --> Z
    CS["hc : ∀ a < 3, chainS s a = chainOf w a H T"] --> Z
    Z -.->|"used in Item E: Enter.lean"| E["upd2Rest_tau"]
    E -.->|"outputs ZrHyp s' w H T"| I["inv_of_zrHyp"]
    PI --> I
    FR["e : s'.pb/nh/nt/runm/badl = s.*"] --> I
    CS --> I
```

---

## 3. Target Lemmas

### Lemma B1 — `zrHyp_of_inv`
```lean
theorem zrHyp_of_inv {w : List Nat} {s : Srch} {H T : Nat}
    (hw : U2rs.Plane.PrimeWord w) (h6 : 6 ≤ w.length)
    (h : U2rs.Plane.PlaneInv w s H T)
    (hc : ∀ a, a < 3 → U2rs.Plane.chainS s a = U2rs.Plane.chainOf w a H T) :
    U2rs.Tau.ZrHyp s w H T
```
- **Proof sketch**:
  1. `ZrHyp.up` (`∃ t < w.length, 0 < (vtx w t).z`): apply `U2rs.Tau.up_of_plane4 hw.surv h6 hw.plane4`.
  2. `ZrHyp.rep`: directly `h.rep`.
  3. `ZrHyp.book`: rewrite `h.book : Book s (chainS s) (H + T)` along `hc` (using `Book` extensionality on the axis function `a < 3`).

### Lemma B2 — `inv_of_zrHyp`
```lean
theorem inv_of_zrHyp {w : List Nat} {s s' : Srch} {H T : Nat}
    (h : U2rs.Plane.PlaneInv w s H T)
    (z : U2rs.Tau.ZrHyp s' w H T)
    (e : s'.pb = s.pb ∧ s'.nh = s.nh ∧ s'.nt = s.nt ∧
         s'.runm = s.runm ∧ s'.badl = s.badl)
    (hc : ∀ a, a < 3 → U2rs.Plane.chainS s a = U2rs.Plane.chainOf w a H T) :
    U2rs.Plane.PlaneInv w s' H T
```
- **Proof sketch**:
  1. Show `chainS s' a = chainS s a` for `a < 3` from `e.1, e.2.1, e.2.2.1` (`pb`, `nh`, `nt` unchanged).
  2. `PlaneInv.book`: rewrite `z.book` back from `chainOf w a H T` to `chainS s' a` via `hc` and step 1.
  3. `PlaneInv.rep`: directly `z.rep`.
  4. `PlaneInv.stairB` and `PlaneInv.stairW`: carry over from `h.stairB`, `h.stairW` because both depend only on `runm` and `badl` (and `c.stair` / `pb` / `nh` / `nt` if read — check exact fields of `StairB`/`StairW`; include `s'.c.stair = s.c.stair` in `e` if needed by `StairB`/`StairW`).

---

## 4. Verification & Handoff

- Check: `lf.py verify --one Tau/Plane` and `lake build U2rs`.
- Zero `sorry`, zero new axioms.
- Note for Item E: `upd2Rest_tau` outputs `ZrHyp` on `self5` (with `pb`, `nh`, `nt`, `runm`, `badl`, `c` unchanged via `tauPut`), so `inv_of_zrHyp` plugs directly into `Enter.lean` to build `PlaneAt` on `tauPut sC s5`.
