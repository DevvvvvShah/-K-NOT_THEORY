# Item E: Tau Phases 3 & 4 — Restore & Soundness Wiring for `-tau 1`

- **Status**: Free (starts after Items B, C, and D merge; Tau Phase 1 — `Tau/{Frame,Node,Ray}.lean` — is already merged on `claude/issues`).
- **Reference plan**: `../03_tau.md` (Sections 5–6).
- **Scope (`SPEC.md`)**: `tau = 1`, `tauz = true`, `tauax = true`, `prime = true`, `stair = true`, `plane4 = true`. (No `tau = 0` case needed in the final theorem.)

---

## 1. The Two Key Ideas

1. **Restore side (Phase 3) — why `TstAt` is mandatory**:
   `step_pop` restores `cdef` *only* when `fchg = true` or `zr4` changed. If `upd_tau` fired when `zr4` was already `1`, `cdef[2]` would be recomputed and **not** restored by `step_pop`. This cannot happen because `TstAt s d` (`zr4 ≠ 0 → tst[d] ≠ -1`) holds at every depth `d = nh + nt`, and `upd_tau` fires only when `tst[d - 1] = -1`. Threading `TstAt` through `PreOk` / `Kept` / `TreeFacts` makes `tests_frame` true with `tau = 1`.
2. **Soundness side (Phase 4) — surgical `no_ray` decouple + `tauPut` glue**:
   - `Aot.PendRel.no_ray` (`Aot.lean:1367`) is read **only** in `Aot.lean:1962–1963` (`need3_lo_spec` / `need3_hi_spec`, unused by `WalkFinish`!). Factoring `no_ray` out of `AtWalk.pend` (`WalkPendRel`) and dropping `AtWalk.ray` lets **all of `WalkFinish` and `WalkDfs` compile with zero logic edits!**
   - `upd2Rest_tau` (`Tau/Ray.lean`) already packages `Update2Frame (tauPut s s5) s5 t`, and Item B's `Tau.inv_of_zrHyp_tauPut` turns its output `ZrHyp s5 w H T` into `PlaneInv w (tauPut sC s5) H T` in one line.

---

## 2. Lemma Dependency Graph

```mermaid
flowchart TD
    subgraph P3["Phase 3: Restore Side"]
        M["Main.lean:588 InScope := True<br/>Plane/Undo.lean:780 closing_keeps<br/>(ALREADY no htau! just add tst = tst)"] --> R["Restore.lean:321<br/>PreOk.tst : TstAt s (nh+nt)<br/>Kept.tst : tst rows <= nh+nt kept<br/>upd_tau_off -> upd_tau_shape + tauPut Core + tstAt_step"]
        TG["TestsGw.lean:361<br/>upd_tau_off -> upd_tau_shape (gw kept)"] --> R
        R --> TF["Tree.lean:44 TreeFacts takes TstAt, yields tst rows"]
    end
    subgraph P4["Phase 4: Soundness Side"]
        N["Node.lean<br/>Opts: tau=1, tauz/tauax/prime/stair/plane4=true<br/>NodeCore: RayOk + TstAt<br/>AtWalk: WalkPendRel (no no_ray), drop ray<br/>delete Campaign & _final"] --> U2["Upd2.lean:340,412,532<br/>upd_tau_off -> Tau.upd2Rest_tau"]
        U2 --> EN["Enter.lean:161,217,357,413<br/>build TauNode; s2 := tauPut sC s5<br/>PlaneInv via Item B inv_of_zrHyp_tauPut"]
        N --> ST["Step.lean<br/>tail_node: RayOk + gapOK_ray + TstAt<br/>pre1_accepts: parent RayOk"]
        EN --> ST
        N --> SN["StartNode.lean<br/>rayidx=-1, zr4=0 => RayOk & TstAt"]
        TF --> TR["Tree.lean:61 NodeInv.restore<br/>RayOk.mono + kept tst row"]
        N --> LN["LeafNode.lean<br/>leaf_finds: Tau/Leaf.tau_leaf_cut_spec<br/>loop4/loop7 eq by rfl"]
        ST --> TOP["Top.lean<br/>full rcFast Opts examples (N = 48, 50)"]
        SN --> TOP
        TR --> TOP
        LN --> TOP
    end
```

---

## 3. Exact Audit & Lemma Checklist

### Phase 3 — Restore Side (commit & build before Phase 4)
1. **`Plane/Undo.lean:780` (`closing_keeps`) — already updated!**:
   - Unlike `03_tau.md`, `closing_keeps` **already dropped `htau`** and already uses `leaf_keeps_any`! You only need to expose `s'.tst = s.tst` (already in `leaf_keeps_any`) in `closing_keeps`'s conclusion.
2. **`Main.lean:588`**: Set `def InScope (_ : u2rs.cfg.Cfg) : Prop := True` (`Opts.inScope` in `Tree.lean:54` becomes `trivial`; give `Sat.closing_restore_noprime` at `Sat.lean:212` its own `s.c.tau.val = 0` hypothesis or delete if unused).
3. **Exact `upd_tau_off` call sites (only 3 in the whole repo!)**:
   - **`Refine/TestsGw.lean:361`**: Replace `upd_tau_off` with `Tau.upd_tau_shape`; `Shape.frame` immediately gives `s4.gw = s3.gw`.
   - **`Refine/Restore.lean:321`**:
     - `PreOk`: add `tst : U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat`.
     - `Kept`: add `tst : ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!`.
     - `tests_frame`: replace `upd_tau_off` with `Tau.upd_tau_shape` and `Shape.obl`; anchor `Core` after `upd_tau` on `tauPut s0 s3_tau` (same pattern already used for `cdef` in Prime Phase 2); derive `TestsFrame.cdef` from `tstAt_step`; output `TstAt s' t` when result is `true` and `tst` rows `≠ t` preserved.
     - `kept_sound`: supply child `PreOk.tst` from the `tests = true` branch.
   - *(Third site `Refine/Upd2.lean:340` is replaced in Phase 4 below.)*
4. **`Refine/Tree.lean:44`**: Thread `TstAt` into `TreeFacts` hypotheses and `tst` row preservation into its conclusions.

### Phase 4 — Soundness Side
1. **`Refine/Node.lean`**:
   - `Opts`: set `tau : c.tau = 1#i32`, `tauz : c.tauz = true`, `tauax : c.tauax = true`, `prime : c.prime = true`, `stair : c.stair = true`, `plane4 : c.plane4 = true`.
   - `NodeCore`: replace `ray : s.rayidx.val = -1` with `ray : U2rs.Tau.RayOk s`, and add `tst : U2rs.Tau.TstAt s (st.H + st.T)`.
   - `AtWalk`: remove `ray`; define `structure WalkPendRel` (same fields as `Aot.PendRel` minus `no_ray`) and use it in `AtWalk.pend` and `aot_pendRel` (`Node.lean:258`). Confirmed by grep: nothing in `WalkFinish` or `WalkDfs` reads `.no_ray`.
   - Delete `Campaign` and `Campaign.wordHyps`.
2. **`Refine/Upd2.lean` (lines 340, 412, 532)**: Replace `upd_tau_off` with `Tau.upd2Rest_tau` in `upd2Mid_head_pre` / `upd2Mid_tail_pre`.
3. **`Refine/Enter.lean` (lines 161, 217, 357, 413)**: Pass `hτ : TauOK w` into `upd_head`/`upd_tail`; construct `TauNode` from `faceNode_of_rel` + `hd`/`tl`; invoke `tail_node` at `s2 := tauPut sC s5`, obtaining `PlaneInv w (tauPut sC s5) H T` in **one line** via Item B's `Tau.inv_of_zrHyp_tauPut`.
4. **`Refine/Step.lean`**: Update `tail_node` (`hray : RayOk s4`, `gapOK` → `Tau.gapOK_ray`, populate `ray` and `tst`) and `pre1_accepts` (parent `RayOk`).
5. **`Refine/StartNode.lean` & `Refine/Tree.lean:61`**: Trivial `RayOk` & `TstAt` at root (`rayidx = -1, zr4 = 0`); `NodeInv.restore` uses `RayOk.mono` + kept `tst` row.
6. **`Refine/LeafNode.lean`**: In `leaf_finds`, discharge `tau_leaf_cut` via `Tau.tau_leaf_cut_spec` (`Tau/Leaf.lean:336`, total!) with `LeafData` from `Arr` (already built for `cyc_ok`/`lib_leaf_ok`); equate the two generated output-loop copies (`leaf_loop4..` vs `leaf_loop7..`) by `rfl`.
7. **`Refine/Top.lean`**: Add `Opts` examples for `--preset rcFast` at `N = 48, 50`.

---

## 4. Traps to Watch

- `nhi[2]` changes inside `upd_tau` when `zr4` flips to `1`, and `step_pop` unconditionally restores it — do **not** put `nhi` into `Restore.Core`.
- `r1` in `upd_tau` is the remaining length **after** the step (`w.length - H - T` with updated `H, T`).
- `Bridge` needs **no** new word hypothesis (`TauOK` is already threaded through, and `up_of_plane4` uses `PrimeWord.plane4`).

---

## 5. Done: where the code differed from this plan

- `Upd2.lean` cannot call `Tau.upd2Rest_tau` (`Tau/Ray` imports it): `upd2Mid_head_pre`/`tail_pre` are in the new
  `Refine/Upd2Tau.lean`, and `upd2Rest` is deleted.
- `Tau/Frame` imported `Refine/OblKeep`, which is above `Refine/Enter`: `OblKeep`, `At`, `mut_eq` moved to the new
  `Refine/OblBase.lean`. `RayOk` and `TstAt` moved to `Tau/Inv.lean`, below `Refine/Node`.
- `upd2Rest_tau` did not give `TstAt` for the child; it now takes it for the parent row and returns it.
- `pre1_accepts` is in `Enter.lean`, not `Step.lean`. `tests_gw` moved from `TestsGw.lean` to `Restore.lean`.
- Phase 3 cannot use `upd_tau_shape` alone while `Opts` has `tau = 0`: it was built with a lemma for `tau` 0 or 1,
  dropped in phase 4.
- `leaf` has the output code twice per `-cycleaf` branch for `-tau` on; equating the copies before the proof
  (`rfl`, then `ite_self`) keeps one pass per branch and avoids a heartbeat timeout.
