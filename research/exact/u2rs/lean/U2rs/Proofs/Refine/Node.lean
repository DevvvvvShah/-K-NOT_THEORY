import U2rs.Proofs.Lib.Node
import U2rs.Proofs.Lib.Leaf
import U2rs.Proofs.Refine.Step42
import U2rs.Proofs.WalkGap
import U2rs.Proofs.Face.Cyc
import U2rs.Proofs.Face.FaceCheck
import U2rs.Proofs.Red.Reducer
import U2rs.Proofs.Plane.NodeInv
import U2rs.Proofs.Tau.Inv

/-! # The node invariant of the refinement and the facts it needs about the walk search

`NodeInv w s occ st`: the Rust state `s` and the L42 node `(occ, st)` are the node of the word `w` with `st.H`
letters at the head and `st.T` at the tail. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result

namespace U2rs.Refine
open U2rs

/-- what the refinement needs of the options.  Fields not listed here are free: the theorems hold for every value.
The rules of `--preset rcFast` that are options of their own (`-face`, `-reduce`, `-lib`, ...) are free too. -/
structure Opts (c : u2rs.cfg.Cfg) : Prop where
  /-- the length (`Rel.hN` ties it to the length of the word); 6 is what the reducer proof needs -/
  n : 6 ≤ c.n.val ∧ c.n.val ≤ maxN%
  alt : c.alt = 4#i32
  adapt : c.adapt = 1#i32
  tau : c.tau = 1#i32
  tauz : c.tauz = true
  tauax : c.tauax = true
  aot : c.aot = true
  prime : c.prime = true
  stair : c.stair = true
  plane4 : c.plane4 = true
  /-- `-gwk K` at most `GWKMAX = 10`; any `-gwsel` -/
  gwk : c.gwk.val ≤ 10
  /-- `-hk K` with `K <= 8` when `-tour` is on (`main.rs` rejects a larger one) -/
  hkk : c.tour = true → c.hkk.val ≤ 8
  w3inc : c.w3inc = 2#i32
  walk : c.walk = true
  walk_lo : c.walk_lo = 8#i32
  walk_hi : c.walk_hi.val ≤ maxWalkHi%
  /-- the walk search never runs before the first tail letter is placed (it would at depth 1 if `walk_hi = n - 1`) -/
  walk_hi_n : c.walk_hi.val + 2 ≤ c.n.val ∨ c.walk_hi.val < 8
  gwlim : c.gwlim = 100000#u64

/-- the hypotheses on the representative word, one per option of `rcFast` that needs one; each is asked for only when
the option is on -/
structure WordHyps (c : u2rs.cfg.Cfg) (w : List Nat) : Prop where
  cycleaf : c.cycleaf = true → U2rs.Face.FaceWord w
  reduce : c.reduce = true → Lean42.Spec.IsPolygon w ∧ Lean42.Spec.Irred w
  face : c.face = true → U2rs.Face.FaceWord w
  crank : c.crank = true → U2rs.Face.FaceWord w
  lib : c.lib = true → U2rs.Lib.LibWord w
  prime : c.prime = true → U2rs.Plane.PrimeWord w

/-- `cinf` has its 131072 entries and no scratch bits; `cobl` has its 131072 entries, all zero -/
structure CinfClean (s : Srch) : Prop where
  len : s.cinf.val.length = 131072
  bytes : ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0
  cobl_len : s.cobl.val.length = 131072
  cobl0 : ∀ p < 131072, s.cobl.val[p]! = 0#u16

theorem CinfClean.congr {s s' : Srch} (h : CinfClean s) (e1 : s'.cinf = s.cinf) (e2 : s'.cobl = s.cobl) :
    CinfClean s' :=
  ⟨by rw [e1]; exact h.len, by rw [e1]; exact h.bytes, by rw [e2]; exact h.cobl_len, by rw [e2]; exact h.cobl0⟩

/-- The walk memories `gw` that a run can hold: `Gw::new`, then the writes of `step_w3inc` (the candidate), of
`update2` (`wi_ok`), and `ok` walks from clean states. Every invariant of the memory that the walk proof needs (table
sizes, epochs of the memo entries, `w_ncl = 0`) is to be proved by induction on this. -/
inductive GwReach : u2rs.gw3.Gw → Prop
  | new {g} : u2rs.gw3.Gw.new = ok g → GwReach g
  | mark {g} (a) : GwReach g → GwReach { g with wi_ok := a }
  | cand {g} (r o l t) : GwReach g → GwReach { g with cand_row := r, cand_off := o, cand_len := l, cand_t := t }
  | walk {s r1 li nn b s'} : GwReach s.gw → CinfClean s →
      u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s') → GwReach s'.gw

/-- row `j` of the walk memory: the witness flag and the dead first letters -/
def wiRow (g : u2rs.gw3.Gw) (j : Nat) : Bool × Std.U32 := (g.wi_ok.val[j]!, g.wi_dead.val[j]!)

/-- the dead letters recorded for the node of `w` with `H` head letters in row `t` do not include the letter of `w` -/
def WiOk (w : List Nat) (H t : Nat) (g : u2rs.gw3.Gw) : Prop :=
  g.wi_ok.val[t]! = true → (g.wi_dead.val[t]!).val.testBit (Lean42.Spec.dir w H) = false

/-- `Aot.PendRel` without `no_ray`: the walk search does not read `rayidx` but for counters, and with `-tau 1` a
pending obligation may be the ray obligation -/
structure WalkPendRel (s : Srch) (li np : Std.Usize) (pl : List L42.Ob) : Prop where
  hli : li.val < s.pend.val.length
  hnp : np.val ≤ 224
  nodup : U2rsLeaf.PendNodup pl
  hoi0 : ∀ k < np.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val
  hoi1 : ∀ k < np.val, ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length
  ob_cnt_le : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val ≤ 56
  ob_site_ok : ∀ k < np.val,
    ∀ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
      0 ≤ ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val < 131072
  ob_c1_ok : ∀ k < np.val,
    (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val = 1 →
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[0]!).val =
        L42.cx ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[1]!).val =
        L42.cy ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat ∧
      ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).c1.val[2]!).val =
        L42.cz ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[0]!).val.toNat
  ob_mask_ok : ∀ k < np.val,
    MaskOk (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!)
  ob_sub : ∀ k < np.val,
    ∃ C ∈ pl, ∀ p ∈ C,
      ∃ u < (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).cnt.val,
        ((s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!).site.val[u]!).val.toNat = p

/-- everything known when the campaign run calls `gwalk3` at a node of the word `w` -/
structure AtWalk (w : List Nat) (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (r1 : Std.I32)
    (li nn : Std.Usize) : Prop where
  surv : Lean42.Spec.Survive w
  len : w.length ≤ maxN%
  good : L42.SP.Good w occ st
  rel : Rel s occ st w.length
  inv : Inv s
  cfg : Opts s.c
  clean : CinfClean s
  gw : GwReach s.gw
  hd : s.hd.val = (st.hdE : Int)
  tl : s.tl.val = (st.tlE : Int)
  hli : li.val = st.H + st.T
  hr1 : r1.val = (w.length - st.H - st.T : Int)
  range : 8 ≤ r1.val ∧ r1.val ≤ 32
  ends : 1 ≤ st.H ∧ 1 ≤ st.T
  pend : WalkPendRel s li nn st.pend
  /-- `update2` clears the flag of the row before the walk; without this, a walk that stops early could leave an old
  row with any letters -/
  wi : s.gw.wi_ok.val[st.H + st.T]! = false
  low : U2rs.WalkGap.AotLow w s

/-- What the refinement needs of the walk search (surface D).
* `frame`: from a clean state an `ok` walk changes only `st` and `gw` (`cinf` comes back).
* `rows`: it writes the witness row of the current depth only.
* `alive`: at a node of a surviving word it does not answer "dead", and the first letters it records as dead do not
  include the next letter of the word. -/
structure WalkFacts : Prop where
  frame : ∀ s r1 li nn b s', GwReach s.gw → CinfClean s →
    u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s') → s' = { s with st := s'.st, gw := s'.gw }
  rows : ∀ s r1 li nn b s', 0 ≤ s.nh.val → 0 ≤ s.nt.val →
    u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s') →
    ∀ j : Nat, j < 58 → (j : Int) ≠ s.nh.val + s.nt.val → wiRow s'.gw j = wiRow s.gw j
  alive : ∀ w s occ st r1 li nn b s', AtWalk w s occ st r1 li nn →
    u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s') → b = false ∧ WiOk w st.H (st.H + st.T) s'.gw

/-- the third field alone: `frame` and `rows` are proved (`Rows2.gwalk3_rows`, `CleanSites.gwalk3_frame`), so this is
the only fact about the walk search that is still assumed -/
def WalkAlive : Prop :=
  ∀ w s occ st r1 li nn b s', AtWalk w s occ st r1 li nn →
    u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s') → b = false ∧ WiOk w st.H (st.H + st.T) s'.gw

/-- The node invariant but for the plane fields: `step_prime_in` and `plane_step` leave a state that satisfies this. -/
structure NodeCore (w : List Nat) (s : Srch) (occ : _root_.Array Bool) (st : L42.St) : Prop where
  good : L42.SP.Good w occ st
  rel : Rel s occ st w.length
  inv : Inv s
  tinv : L42.TreeL42.TInv st
  oinv : U2rsLeaf.OInv occ st
  la : LaOk s st
  fa : FaOk s st
  cfg : Opts s.c
  word : WordHyps s.c w
  clean : CinfClean s
  obs_len : s.obs.val.length = 224
  /-- the witness rows of `-hkw` -/
  wsl : s.ws.val.length = 58
  pend_len : s.pend.val.length = 58
  /-- the obligation table and a row of the pending table do not overflow (a run that returns) -/
  nobs : s.nobs.val ≤ 224
  npend : (s.npend.val[st.H + st.T]!).val ≤ 224
  pend : PendRel s.obs s.pend (st.H + st.T) (s.npend.val[st.H + st.T]!).val st.pend
  lt : PendLtNobs s.pend (st.H + st.T) (s.npend.val[st.H + st.T]!).val s.nobs.val
  nodup : U2rsLeaf.PendNodup st.pend
  ray : U2rs.Tau.RayOk s
  /-- `zr4` is set only when the tau state of this depth is decided (`step_pop` restores `cdef` only if `zr4` changed) -/
  tst : U2rs.Tau.TstAt s (st.H + st.T)
  gw : GwReach s.gw
  wi : WiOk w st.H (st.H + st.T) s.gw
  /-- the first four letters go to the head and the tail in turn -/
  ends : 2 ≤ st.H + st.T → 1 ≤ st.H ∧ 1 ≤ st.T

/-- The node invariant. -/
structure NodeInv (w : List Nat) (s : Srch) (occ : _root_.Array Bool) (st : L42.St) : Prop
    extends NodeCore w s occ st where
  /-- `cdef` is 0 without `-prime`; with it the plane bookkeeping is true of `w` -/
  plane : U2rs.Plane.PlaneAt w s st.H st.T

/-! ## Congruence: `Rel` and `Inv` read only some fields -/

theorem rel_congr {s s' : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (h : Rel s occ st N)
    (e : (s'.c, s'.nh, s'.nt, s'.pb, s'.lb, s'.cnt, s'.occ, s'.allowed, s'.cinf) =
      (s.c, s.nh, s.nt, s.pb, s.lb, s.cnt, s.occ, s.allowed, s.cinf)) : Rel s' occ st N := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e5, e6, e7, e8, e9⟩ := e
  exact {
    hN := by rw [e1]; exact h.hN
    hH := by rw [e2]; exact h.hH
    hT := by rw [e3]; exact h.hT
    hHT := h.hHT, hp_len := h.hp_len, tp_len := h.tp_len, hd_len := h.hd_len, td_len := h.td_len
    hd_small := h.hd_small, td_small := h.td_small
    hp := by rw [e4]; exact h.hp
    tp := by rw [e4]; exact h.tp
    hd := by rw [e5]; exact h.hd
    td := by rw [e5]; exact h.td
    cx := by rw [e6]; exact h.cx
    cy := by rw [e6]; exact h.cy
    cz := by rw [e6]; exact h.cz
    occR := by rw [e7]; exact h.occR
    alw := by rw [e8]; exact h.alw
    cinfR := by rw [e7, e8, e9]; exact h.cinfR }

theorem inv_congr {s s' : Srch} (h : Inv s)
    (e : (s'.c, s'.nh, s'.nt, s'.pb, s'.cnt, s'.occ, s'.allowed, s'.cinf) =
      (s.c, s.nh, s.nt, s.pb, s.cnt, s.occ, s.allowed, s.cinf))
    (hnobs : s'.nobs.val ≤ 224) : Inv s' := by
  simp only [Prod.mk.injEq] at e
  obtain ⟨e1, e2, e3, e4, e6, e7, e8, e9⟩ := e
  exact {
    occ_len := by rw [e7]; exact h.occ_len
    cinf_len := by rw [e9]; exact h.cinf_len
    allowed_len := by rw [e8]; exact h.allowed_len
    n_rng := by rw [e1]; exact h.n_rng
    nh_rng := by rw [e2]; exact h.nh_rng
    nt_rng := by rw [e3]; exact h.nt_rng
    nht_rng := by rw [e1, e2, e3]; exact h.nht_rng
    cnt_rng := by rw [e6]; exact h.cnt_rng
    pos_ok := by rw [e2, e3, e4, e8]; exact h.pos_ok
    pos_dist := by rw [e2, e3, e4]; exact h.pos_dist
    nobs_rng := hnobs }

/-! ## The obligation relation of `aot_ok` and of `obs_fine_from`, from `PendRel` -/

local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Std.Array.repeat 3#usize 0#i32, Std.Array.repeat 3#usize 0#u64, Std.Array.repeat 56#usize 0#i32⟩⟩

theorem occ'_set {occ : _root_.Array Bool} {nx : Nat} (h : nx < occ.size) (p : Nat) :
    L42.occ' (occ.set! nx true) nx p = L42.occ' occ nx p := by
  unfold L42.occ' L42.occAt
  rw [getD_set _ _ _ h]
  by_cases hp : p = nx
  · simp [hp]
  · rw [if_neg hp]

theorem fine_set {occ : _root_.Array Bool} {nx : Nat} (h : nx < occ.size) (a b R : Nat) :
    L42.fine (occ.set! nx true) nx a b R = L42.fine occ nx a b R := by
  funext ob
  unfold L42.fine L42.avail L42.usable
  simp only [occ'_set h]

theorem aot_pendRel {s : Srch} {li nn : Std.Usize} {P : List (List Nat)} (hl : li.val < s.pend.val.length)
    (hnn : nn.val ≤ 224) (hnd : U2rsLeaf.PendNodup P)
    (h : PendRel s.obs s.pend li.val nn.val P) : WalkPendRel s li nn P := by
  have wf : ∀ k < nn.val, 0 ≤ ((s.pend.val[li.val]!).val[k]!).val ∧
      ((s.pend.val[li.val]!).val[k]!).val.toNat < s.obs.val.length ∧
      ObWF (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!) ∧
      ∃ ob ∈ P, ∀ x ∈ ob, siteOf (s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]!) x := by
    intro k hk
    obtain ⟨h0, h1, h2, h3⟩ := h k hk
    have e : s.obs.val[((s.pend.val[li.val]!).val[k]!).val.toNat]! =
        s.obs.val[(pent s.pend li.val k).toNat]'h1 := gb _ _ h1
    rw [e]
    exact ⟨h0, h1, h2, h3⟩
  exact {
    hli := hl, hnp := hnn, nodup := hnd
    hoi0 := fun k hk => (wf k hk).1
    hoi1 := fun k hk => (wf k hk).2.1
    ob_cnt_le := fun k hk => (wf k hk).2.2.1.cnt_le
    ob_site_ok := fun k hk u hu => by
      obtain ⟨a, b⟩ := (wf k hk).2.2.1.site_ok u hu
      have := (wf k hk).2.2.1.site_ok u hu
      refine ⟨a, ?_⟩
      unfold allowedR at b
      simp only [Bool.and_eq_true, decide_eq_true_eq] at b
      have := b.1.1.1.1
      unfold L42.NS at this
      omega
    ob_c1_ok := fun k hk _ => (wf k hk).2.2.1.mask.2
    ob_mask_ok := fun k hk => (wf k hk).2.2.1.mask
    ob_sub := fun k hk => by
      obtain ⟨C, hC, hs⟩ := (wf k hk).2.2.2
      refine ⟨C, hC, fun p hp => ?_⟩
      obtain ⟨u, hu, e⟩ := hs p hp
      exact ⟨u, hu, by rw [e]; omega⟩ }

theorem exists_usize (n : Nat) (h : n < 224) : ∃ o : Std.Usize, o.val = n :=
  ⟨Std.Usize.ofNat n (by scalar_tac), by simp⟩

theorem fine_run {s : Srch} {occ0 : _root_.Array Bool} {st : L42.St} {N nx a b R : Nat} {t nn : Std.Usize}
    {r1 : Std.I32} {P : List (List Nat)} (hnx : nx < occ0.size) (hR : Rel s (occ0.set! nx true) st N) (hI : Inv s)
    (hol : s.obs.val.length = 224)
    (hhd : s.hd.val = a) (htl : s.tl.val = b) (ha : a < 131072) (hb : b < 131072) (hr1 : r1.val = R)
    (ht : t.val < s.pend.val.length) (hnn : nn.val ≤ 224)
    (hP : PendRel s.obs s.pend t.val nn.val P) (hf : P.all (L42.fine occ0 nx a b R) = true) :
    ∀ y, u2rs.search.Search.obs_fine_from s t 0#usize nn r1 = ok y → y = true := by
  intro y hy
  have hocc : ∀ p, p < 131072 → (s.occ.val[p]!).val ≠ 0 → L42.occ' (occ0.set! nx true) nx p = true := by
    intro p hp h0
    have := (hR.occR p hp).mp h0
    unfold L42.occ' L42.occAt
    rw [this, Bool.or_true]
  rw [← fine_set hnx] at hf
  have hch : ∀ k : Fin nn.val, ∃ ob ∈ P, ∃ oi : Std.Usize, 0 ≤ ((s.pend.val[t.val]'ht).val[k.val]!).val ∧
      oi.val = ((s.pend.val[t.val]'ht).val[k.val]!).val ∧ ObAt s oi ob := by
    intro k
    obtain ⟨h0, h1, h2, ob, hob, hs⟩ := hP k.val k.isLt
    have e : pent s.pend t.val k.val = ((s.pend.val[t.val]'ht).val[k.val]!).val := by
      unfold pent; rw [gb _ _ ht]
    have hmax : (pent s.pend t.val k.val).toNat < 224 := by rw [← hol]; exact h1
    obtain ⟨oi, ev⟩ : ∃ oi : Std.Usize, oi.val = (pent s.pend t.val k.val).toNat :=
      exists_usize _ hmax
    refine ⟨ob, hob, oi, by rw [← e]; exact h0, by rw [← e, ev]; omega, ?_⟩
    unfold ObAt
    simp only [ev]
    exact ⟨h1, h2.cnt_le, h2.site_ok, hs⟩
  choose f hfm hf2 using hch
  have hsp := obs_fine_from_spec hR hI nx a b R t nn r1 hocc hhd htl ha hb hr1 ht hnn (List.ofFn f) 0#usize
    (by simp) (by simp) (fun k hk => by
      have hk' : k < nn.val := by simpa using hk
      obtain ⟨oi, o0, o1, o2⟩ := hf2 ⟨k, hk'⟩
      refine ⟨oi, ?_, ?_, ?_⟩
      · simpa using o0
      · simpa using o1
      · simpa using o2)
  rw [hy] at hsp
  rw [Std.WP.dspec_ok] at hsp
  apply hsp
  rw [List.all_eq_true] at hf ⊢
  intro x hx
  obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
  exact hf _ (hfm k)

end U2rs.Refine
