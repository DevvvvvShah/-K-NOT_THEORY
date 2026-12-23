# Item E: Tau Phases 3 & 4 — Restore & Soundness Wiring for `-tau 1`

- **Status**: Free (starts after Items B, C, and D merge; Tau Phase 1 — `Tau/{Frame,Node,Ray}.lean` — is already merged on `claude/issues`).
- **Reference plan**: `../03_tau.md` (Sections 5–6).
- **Scope (`SPEC.md`)**: `tau = 1`, `tauz = true`, `tauax = true`, `prime = true`, `stair = true`, `plane4 = true`. (No `tau = 0` case needed in the final theorem.)

---

## 1. The Two Key Ideas

1. **Restore side (Phase 3) — why `TstAt` is mandatory**:
   `step_pop` restores `cdef` *only* when `fchg = true` or `zr4` changed. If `upd_tau` fired when `zr4` was already `1`, `cdef[2]` would be recomputed and **not** restored by `step_pop`. This is impossible because `TstAt s d` (`zr4 ≠ 0 → tst[d] ≠ -1`) holds at every depth `d = nh + nt`, and `upd_tau` fires only when `tst[d - 1] = -1`. Threading `TstAt` through `PreOk` / `Kept` / `TreeFacts` makes `tests_frame` true with `tau = 1`.
2. **Soundness side (Phase 4) — `tauPut` + `RayOk` without disturbing `WalkFinish`**:
   - `upd2Rest_tau` (`Tau/Ray.lean`) already packages `Update2Frame (tauPut s s5) s5 t`, so `Update2Frame` and all its lemmas stay intact!
   - `AtWalk` currently requires `ray : s.rayidx.val = -1` and `pend : Aot.PendRel ...` (which contains `no_ray`). Because `WalkDfs` / `WalkFinish` (`WalkLive.lean`, `GapSite.lean`) only read `rayidx` for stats counters and never use `no_ray`, dropping `ray` from `AtWalk` and factoring `no_ray` out of `AtWalk.pend` lets the entire walk proof compile untouched!

---

## 2. Lemma Dependency Graph

```mermaid
flowchart TD
    subgraph P3["Phase 3: Restore Side"]
        M["Main.lean: InScope := True<br/>Plane/Undo.lean: closing_keeps uses leaf_keeps_any"] --> R["Restore.lean<br/>PreOk.tst : TstAt s (nh+nt)<br/>Kept.tst : tst rows <= nh+nt kept<br/>tests_frame: upd_tau_shape + tauPut Core + tstAt_step"]
        TG["TestsGw.lean<br/>gw kept via upd_tau_shape"] --> R
        R --> TF["Tree.lean: TreeFacts takes TstAt, yields tst rows"]
    end
    subgraph P4["Phase 4: Soundness Side"]
        N["Node.lean<br/>Opts: tau=1, tauz/tauax/prime/stair/plane4=true<br/>NodeCore: RayOk + TstAt<br/>AtWalk: drop ray & no_ray<br/>delete Campaign & _final"] --> U2["Upd2.lean<br/>upd2Mid_head/tail_pre -> upd2Rest_tau"]
        U2 --> EN["Enter.lean<br/>build TauNode; s2 := tauPut sC s5<br/>PlaneAt via Tau/Plane.inv_of_zrHyp"]
        N --> ST["Step.lean<br/>tail_node: RayOk + gapOK_ray + TstAt<br/>pre1_accepts: parent RayOk"]
        EN --> ST
        N --> SN["StartNode.lean<br/>rayidx=-1, zr4=0 => RayOk & TstAt"]
        TF --> TR["Tree.lean: NodeInv.restore<br/>RayOk.mono + kept tst row"]
        N --> LN["LeafNode.lean<br/>leaf_finds: tau_leaf_cut_spec<br/>loop4/loop7 eq by rfl"]
        ST --> TOP["Top.lean<br/>full rcFast Opts examples (N = 48, 50)"]
        SN --> TOP
        TR --> TOP
        LN --> TOP
    end
```

---

## 3. Concrete Lemma Checklist

### Phase 3 — Restore Side (can be committed & built before Phase 4)
1. **`Main.lean`**: Set `def InScope (_ : u2rs.cfg.Cfg) : Prop := True` (only `leaf` needed `tau = 0`; `leaf_keeps_any` removed that need). Delete `Sat.closing_restore_noprime` if unused.
2. **`Plane/Undo.lean`**: Drop `htau` from `closing_keeps`, use `U2rs.Plane.leaf_keeps_any`, and add `tst` preservation to its conclusion.
3. **`Refine/TestsGw.lean`**: Replace `upd_tau_off` with `Tau.upd_tau_shape` to show `gw` is unchanged by `upd_tau`.
4. **`Refine/Restore.lean`**:
   - `PreOk`: add `tst : U2rs.Tau.TstAt s (s.nh.val + s.nt.val).toNat`.
   - `Kept`: add `tst : ∀ j : Nat, (j : Int) ≤ s.nh.val + s.nt.val → s'.tst.val[j]! = s.tst.val[j]!`.
   - `tests_frame`: replace `upd_tau_off` with `upd_tau_shape` (`Tau/Frame.lean`) and `Shape.obl`; anchor `Core` after `upd_tau` on `tauPut s s_tau` (same pattern already used for `cdef` in Prime Phase 2); derive `TestsFrame.cdef` from `tstAt_step`; output `TstAt s' t` when result is `true` and `tst` rows `≠ t` preserved.
   - `kept_sound`: supply child `PreOk.tst` from the `tests = true` branch.
5. **`Refine/Tree.lean`**: Thread `TstAt` into `TreeFacts` hypotheses and `tst` row preservation into its conclusions.

### Phase 4 — Soundness Side
1. **`Refine/Node.lean`**:
   - `Opts`: set `tau : c.tau = 1#i32`, `tauz : c.tauz = true`, `tauax : c.tauax = true`, `prime : c.prime = true`, `stair : c.stair = true`, `plane4 : c.plane4 = true`.
   - `NodeCore`: replace `ray : s.rayidx.val = -1` with `ray : U2rs.Tau.RayOk s`, and add `tst : U2rs.Tau.TstAt s (st.H + st.T)`.
   - `AtWalk`: remove `ray`; define a `PendRel` variant without `no_ray` for `AtWalk.pend` and `aot_pendRel` (preserving all other fields so `WalkFinish/WalkLive.lean` and `GapSite.lean` require zero logic changes).
   - Remove `Campaign` and `Campaign.wordHyps` (they pinned `tau = 0` and `prime = false`).
2. **`Refine/Upd2.lean`**: Swap `htau` in `upd2Mid_head_pre` / `upd2Mid_tail_pre` for the hypotheses of `Tau.upd2Rest_tau`.
3. **`Refine/Enter.lean`**: Pass `hτ : TauOK w` into `upd_head` / `upd_tail`; construct `TauNode` from `faceNode_of_rel` + `hd`/`tl`; invoke `tail_node` at `s2 := tauPut sC s5`, deriving `PlaneAt` from `Tau.inv_of_zrHyp` (Item B).
4. **`Refine/Step.lean`**: Update `tail_node` (`hray : RayOk s4`, `gapOK` → `Tau.gapOK_ray`, populate `ray` and `tst`) and `pre1_accepts` (parent `RayOk`).
5. **`Refine/StartNode.lean` & `Refine/Tree.lean`**: Trivial `RayOk` & `TstAt` at root (`rayidx = -1, zr4 = 0`); `NodeInv.restore` uses `RayOk.mono` + `TreeFacts` kept `tst` row.
6. **`Refine/LeafNode.lean`**: In `leaf_finds`, discharge `tau_leaf_cut` via `tau_leaf_cut_spec` when `tauleaf = true` (and skip when `false`); equate the two generated output-loop copies (`leaf_loop4..` vs `leaf_loop7..`) by `rfl`.
7. **`Refine/Top.lean`**: Add `Opts` examples for `--preset rcFast` at `N = 48, 50`.

---

## 4. Traps to Watch

- `nhi[2]` changes inside `upd_tau` when `zr4` flips to `1`, and `step_pop` unconditionally restores it — do **not** put `nhi` into `Restore.Core`.
- `r1` in `upd_tau` is the remaining length **after** the step (`w.length - H - T` with the updated `H, T`).
- `RayOk` describes the table entry `obs[rayidx]`, not membership in `pend` (an already-satisfied ray stays in `obs`).
- `Bridge` needs **no** new word hypothesis (`TauOK` is already threaded through, and `up_of_plane4` uses `PrimeWord.plane4`).
