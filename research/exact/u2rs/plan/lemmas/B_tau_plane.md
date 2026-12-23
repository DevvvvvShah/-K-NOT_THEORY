# Item B: Tau Phase 2 — Plane-to-Tau Adapter (`Proofs/Tau/Plane.lean`)

- **Status**: Claimed on branch `claude/uproof-tau1` (open on `claude/issues`).
- **Target file**: new `research/exact/u2rs/lean/U2rs/Proofs/Tau/Plane.lean` (added to `U2rs.lean`).
- **Imports**: `U2rs.Proofs.Plane.NodeInv`, `U2rs.Proofs.Tau.Ray`.

---

## 1. Goal

Bridge the plane bookkeeping invariant (`U2rs.Plane.PlaneInv`, proved in Prime Phase 3) and the tau ray-addition precondition/postcondition (`U2rs.Tau.ZrHyp`, proved in Tau Phase 1), so that Item E (`Enter.lean`) can:
1. Enter `Tau.upd2Rest_tau` from `PlaneInv w s H T` (`zrHyp_of_inv`), and
2. Re-establish `PlaneInv w (tauPut s s5) H T` from `upd2Rest_tau`'s output `ZrHyp s5 w H T` (`inv_of_zrHyp` + `inv_of_zrHyp_tauPut`).

---

## 2. Lemma Dependency Graph

```mermaid
flowchart LR
    BC["Helper B0a: book_congr_L<br/>(a < 3 axis extensionality,<br/>avoids book_frame funext trap)"] --> Z["B1: zrHyp_of_inv"]
    U["Tau.up_of_plane4<br/>(Tau/Ray.lean)"] --> Z
    PI["PlaneInv w s H T<br/>(Book, StairB, StairW, Rep)"] --> Z
    CS["Helper B0b: chainS_eq<br/>(pb, nh, nt -> chainS eq)"] --> I["B2: inv_of_zrHyp"]
    BC --> I
    SF["Plane/NodeInv.lean<br/>stairB_frame & stairW_frame<br/>(only need runm, badl)"] --> I
    I --> TP["B3 (bonus for Item E):<br/>inv_of_zrHyp_tauPut<br/>via Tau.zrHyp_frame"]
```

---

## 3. Exact Helper & Target Lemmas

### Helper B0a — `book_congr_L` (avoids the `book_frame` `funext` trap!)
**Trap**: `Plane/NodeInv.lean`'s `book_frame` demands `hL : ∀ a, L' a = L a` (for **all** `a : Nat`) and immediately runs `obtain rfl : L' = L := funext hL`. Here we only have `hc : ∀ a, a < 3 → chainS s a = chainOf w a H T`.
Checking `structure BookC` and `structure Book` in `Plane/Book.lean`, **every field mentioning `L`** (`len`, `rng`, `cr`, `mn`, `mx`) is already guarded by `∀ a, a < 3 → ...`:
```lean
theorem book_congr_L {s : Srch} {L L' : Nat → List Int} {n : Nat}
    (h : U2rs.Plane.Book s L n) (hL : ∀ a, a < 3 → L' a = L a) :
    U2rs.Plane.Book s L' n :=
  ⟨⟨h.n_le,
    fun a ha => by rw [hL a ha]; exact h.len a ha,
    fun a ha => by rw [hL a ha]; exact h.rng a ha,
    fun a ha => by rw [hL a ha]; exact h.cr a ha,
    fun a ha => by rw [hL a ha]; exact h.mn a ha,
    fun a ha => by rw [hL a ha]; exact h.mx a ha,
    h.nlo, h.nhi⟩, h.cdef⟩
```

### Helper B0b — `chainS_eq`
`chainS s a` (`Plane/Step.lean:20`) reads **only** `s.pb`, `s.nh`, `s.nt`:
```lean
theorem chainS_eq {s s' : Srch} (epb : s'.pb = s.pb) (enh : s'.nh = s.nh) (ent : s'.nt = s.nt) (a : Nat) :
    U2rs.Plane.chainS s' a = U2rs.Plane.chainS s a := by
  unfold U2rs.Plane.chainS; rw [epb, enh, ent]
```

### Lemma B1 — `zrHyp_of_inv`
```lean
theorem zrHyp_of_inv {w : List Nat} {s : Srch} {H T : Nat}
    (hw : U2rs.Plane.PrimeWord w) (h6 : 6 ≤ w.length)
    (h : U2rs.Plane.PlaneInv w s H T)
    (hc : ∀ a, a < 3 → U2rs.Plane.chainS s a = U2rs.Plane.chainOf w a H T) :
    U2rs.Tau.ZrHyp s w H T :=
  ⟨U2rs.Tau.up_of_plane4 hw.surv h6 hw.plane4,
   h.rep,
   book_congr_L h.book (fun a ha => (hc a ha).symm)⟩
```

### Lemma B2 — `inv_of_zrHyp`
`stairB_frame` and `stairW_frame` **already exist** in `Plane/NodeInv.lean` and depend **only** on `s'.runm = s.runm` and `s'.badl = s.badl` (neither reads `c.stair`, `pb`, `nh`, or `nt`):
```lean
theorem inv_of_zrHyp {w : List Nat} {s s' : Srch} {H T : Nat}
    (h : U2rs.Plane.PlaneInv w s H T)
    (z : U2rs.Tau.ZrHyp s' w H T)
    (e : s'.pb = s.pb ∧ s'.nh = s.nh ∧ s'.nt = s.nt ∧
         s'.runm = s.runm ∧ s'.badl = s.badl)
    (hc : ∀ a, a < 3 → U2rs.Plane.chainS s a = U2rs.Plane.chainOf w a H T) :
    U2rs.Plane.PlaneInv w s' H T :=
  ⟨book_congr_L z.book (fun a ha => (chainS_eq e.1 e.2.1 e.2.2.1 a).trans (hc a ha)),
   U2rs.Plane.stairB_frame h.stairB e.2.2.2.1 e.2.2.2.2,
   U2rs.Plane.stairW_frame h.stairW e.2.2.2.1 e.2.2.2.2,
   z.rep⟩
```

### Lemma B3 (High-Leverage Bonus for Item E) — `inv_of_zrHyp_tauPut`
In Item E (`Enter.lean`), `upd2Rest_tau` (`Tau/Ray.lean`) returns `s5` with:
- `ZrHyp s5 w H T`,
- `hs5 : s5 = { tauPut self2 s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend }`,
- `hself2 : self2 = { sC with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw }`,

while `tail_node` expects `PlaneInv w (tauPut sC s5) H T`.
Because `tauPut sC s5` differs from `s5` **only** in `obs, nobs, pend, gw` (ignored by `Tau.zrHyp_frame`, `Tau/Ray.lean:142`) and agrees definitionally (`rfl`) with `sC` on `pb, nh, nt, runm, badl`, this ~10-line corollary turns Item E's `Enter.lean` step into a 1-liner:
```lean
theorem inv_of_zrHyp_tauPut {w : List Nat} {s self2 s5 : Srch} {H T : Nat}
    (h : U2rs.Plane.PlaneInv w s H T) (z : U2rs.Tau.ZrHyp s5 w H T)
    (hself2 : self2 = { s with obs := self2.obs, nobs := self2.nobs, pend := self2.pend, gw := self2.gw })
    (hs5 : s5 = { U2rs.Tau.tauPut self2 s5 with obs := s5.obs, nobs := s5.nobs, pend := s5.pend })
    (hc : ∀ a, a < 3 → U2rs.Plane.chainS s a = U2rs.Plane.chainOf w a H T) :
    U2rs.Plane.PlaneInv w (U2rs.Tau.tauPut s s5) H T
```
- **Proof sketch**: Generalize `self2.{obs,nobs,pend,gw}` and `s5.{obs,nobs,pend}` before substituting `hself2` / rewriting `hs5` (exact idiom of `Tau/Ray.lean:142`) to show `tauPut s s5 = { s5 with obs := s.obs, nobs := s.nobs, pend := s.pend, gw := s.gw, tst := s5.tst, tk := s5.tk, st := s5.st, rayidx := s5.rayidx }`; apply `U2rs.Tau.zrHyp_frame z`; finish with `inv_of_zrHyp h _ ⟨rfl, rfl, rfl, rfl, rfl⟩ hc`.

---

## 4. Verification & Future-Proofing

- Check: `lf.py verify --one Tau/Plane` and `lake build U2rs`. Zero `sorry`, zero new axioms.
- **Zero-debt across Items C & F**: None of `book_congr_L`, `chainS_eq`, `zrHyp_of_inv`, `inv_of_zrHyp`, or `inv_of_zrHyp_tauPut` mentions `selfc`, `Stats.kh`, or `w.length ≤ 50` (`up_of_plane4` only needs `6 ≤ w.length`, and `chain_of_rel` in `Enter.lean` supplies `hc`). `Tau/Plane.lean` will compile untouched across both Item C and Item F.
