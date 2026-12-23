import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42

/-! # (C / Main) Final Assembly: `rust_contains_L42_conditional`

This file connects Surfaces A (`Update2`), B (`Aot`), C (`Leaf`, `TreeL42`), and D (`WalkDfs`)
into the top-level containment theorem of `PROOF_PLAN.md`:

    w ∈ (L42.searchPart cfg).out  →  encodeWord w ∈ rustOut cfg

Structure of the proof:
1. `DfsRestore s s'`: exact state-restoration invariant preserved by every `ok` call to
   `step_body`, `dfs`, `dfs_from`, `closing`, and `leaf` (restores `c, allowed, occ, cinf, nh, nt,
   cnt, fa, la, nobs, zr4, rayidx, cdef, nlo, nhi, replay_len, replay, collect_on, split_depth`,
   the active prefix of `pb`/`lb`, parent rows of `pend`/`npend`, parent slots of `obs`, and grows
   `out` monotonically). Proved globally for ALL subtrees (including Rust-only subtrees) via mutual
   fixpoint induction (`dfs_restore_sound`).
2. `leaf_dirs_eq`, `leaf_pos_eq`, `leaf_sound`: connects `Leaf.lean` (`full_ok_model_of_leafOk`,
   `psi_of_leafOk`) to Aeneas's generated `search.Search.leaf`, proving that under the in-scope
   options (`-noreduce`, `-tau 0`, `-cycleaf` off), every word accepted by L42's `closeLeaf` is
   emitted into `s'.out` encoded through `DC`.
3. `step_body_head` / `step_body_tail`: combines `Push.lean`, `Child.lean` / `Geo.lean`, Surface A
   (`update2_head/tail` + `Update2Frame`, consuming Surfaces B & D), and `step_pop` restoration so
   every L42-accepted step is entered with `Rel` preserved and every subtree restores `DfsRestore`.
4. `dfs_head_preserved`, `dfs_from_contains_head`, `dfs_from_contains_tail`, `dfs_contains_L42`:
   induction on L42 fuel `f`, using `TreeL42.dfs_children`, `TreeL42.mem_rust_order` (tail order
   `1,0,3,2,5,4`), `TreeL42.searchPart_no4` (no output word starts with `4 = u`), and
   `Child.count_children_L42` (`chooseSide` agreement).
5. `start_spec`, `run_prefix_loop_spec`, `rust_dfs_contains_L42_conditional`, and `rust_contains_L42_conditional`:
   gives, CONDITIONALLY on the bundles `RefinementHyps` and `PartitionBridge`, both unsplit and partitioned (`collect_prefixes` + `run_prefix`, union over all
   parts `r < M`) containment.
-/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Main

/-! ## 1. `= ok` primitives, partial-fixpoint admissibility, and `DC` word encoding -/

theorem bind_eq_ok {α β : Type} {x : Result α} {f : α → Result β} {r : β}
    (h : (x >>= f) = ok r) : ∃ a, x = ok a ∧ f a = ok r := by
  have hm := congrArg Result.match h
  cases x with
  | ret a => exact ⟨a, rfl, by simpa using h⟩
  | vis e k =>
    have h1 : (vis e k >>= f).match = MatchResult.vis e (fun x => k x >>= f) := by
      simp [bind_vis, Result.match.vis]
    rw [h1, Result.match.ok] at hm; cases hm
  | div =>
    have h1 : (div >>= f).match = MatchResult.div := by
      simp [bind_div, Result.match.div]
    rw [h1, Result.match.ok] at hm; cases hm

theorem ok_of_spec {α : Type} {e : Result α} {P : α → Prop} {r : α}
    (hs : e ⦃ x => P x ⦄) (he : e = ok r) : P r := by
  rw [he] at hs
  simpa [WP.spec_ok] using hs

theorem admissible_result_ok {β : Type} (Q : β → Prop) :
    Lean.Order.admissible (fun r : Result β => ∀ y, r = ok y → Q y) := by
  intro c hc hP y hy
  unfold Result at *
  exact hP _ (Aeneas.Data.Coinductive.ITree.csup_ret_mem hc hy) y rfl

theorem gsetv {α} [Inhabited α] (l : List α) (i j : Nat) (v : α) (hi : i < l.length) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  by_cases h : j = i
  · subst h; rw [if_pos rfl, List.getElem!_eq_getElem?_getD, List.getElem?_set_self hi]; rfl
  · rw [if_neg h, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD,
      List.getElem?_set_ne (fun e => h e.symm)]

theorem push_ok_val {α : Type} {v : alloc.vec.Vec α} {x : α} {v1 : alloc.vec.Vec α}
    (h : alloc.vec.Vec.push v x = ok v1) : v1.val = v.val ++ [x] := by
  unfold alloc.vec.Vec.push at h
  dsimp only at h
  split at h
  · rw [ok.injEq] at h; subst h; simp
  · simp at h

theorem loop_ok_inv {α β : Type} (body : α → Result (ControlFlow α β))
    (Inv : α → Prop) (Post : β → Prop)
    (hstep : ∀ x cf, Inv x → body x = ok cf →
      match cf with
      | .cont x' => Inv x'
      | .done y => Post y) :
    ∀ x y, Inv x → loop body x = ok y → Post y := by
  have hmain : ∀ x y, loop body x = ok y → Inv x → Post y := by
    refine Aeneas.Std.loop.fixpoint_induct body
      (fun f => ∀ x y, f x = ok y → Inv x → Post y) ?_ ?_
    · exact Lean.Order.admissible_pi_apply
        (fun x r => ∀ y, r = ok y → Inv x → Post y)
        (fun x => admissible_result_ok (fun y => Inv x → Post y))
    · intro f ih x y hok hI
      obtain ⟨cf, hbody, hrest⟩ := bind_eq_ok hok
      have hs := hstep x cf hI hbody
      cases cf with
      | cont x' => exact ih x' y hrest hs
      | done y' =>
        simp only [ok.injEq] at hrest
        subst hrest
        exact hs
  exact fun x y hI hok => hmain x y hok hI

/-- ASCII byte for each direction `0..5` (`e, w, n, s, u, d`), matching Rust's `DC = b"ewnsud"`. -/
def dcByte : Nat → Std.U8
  | 0 => 101#u8
  | 1 => 119#u8
  | 2 => 110#u8
  | 3 => 115#u8
  | 4 => 117#u8
  | _ => 100#u8

/-- Encoded Rust byte word corresponding to an L42 direction word `w : List Nat`. -/
def encodeWord (w : List Nat) : List Std.U8 :=
  w.map dcByte

/-- `wordInOut w s`: the encoded word `encodeWord w` appears in `s.out`. -/
def wordInOut (w : List Nat) (s : Srch) : Prop :=
  ∃ v ∈ s.out.val, v.val = encodeWord w

theorem dcByte_inj {a b : Nat} (ha : a < 6) (hb : b < 6) (h : dcByte a = dcByte b) : a = b := by
  rcases L42.TreeL42.six_cases a ha with rfl | rfl | rfl | rfl | rfl | rfl <;>
  rcases L42.TreeL42.six_cases b hb with rfl | rfl | rfl | rfl | rfl | rfl <;>
    first | rfl | (exfalso; exact absurd (congrArg UScalar.val h) (by decide))

/-! ## 2. `DfsRestore`: state restoration across arbitrary subtrees -/

/-- Exact state restoration invariant of `step_body`, `dfs`, `dfs_from`, `closing`, and `leaf`:
every active search field (`c, allowed, occ, cinf, nh, nt, cnt, fa, la, nobs, zr4, rayidx, cdef,
nlo, nhi, replay_len, replay, collect_on, split_depth`), the active prefix of `pb`/`lb`, parent
rows `0 .. nh + nt` of `pend`/`npend`, and parent slots `0 .. nobs - 1` of `obs` are preserved;
`out` grows monotonically. -/
structure DfsRestore (s s' : Srch) : Prop where
  c : s'.c = s.c
  allowed : s'.allowed = s.allowed
  occ : s'.occ = s.occ
  cinf : s'.cinf = s.cinf
  cobl : s'.cobl = s.cobl
  nh : s'.nh = s.nh
  nt : s'.nt = s.nt
  cnt : s'.cnt = s.cnt
  fa : s'.fa = s.fa
  la : s'.la = s.la
  nobs : s'.nobs = s.nobs
  zr4 : s'.zr4 = s.zr4
  rayidx : s'.rayidx = s.rayidx
  cdef : s'.cdef = s.cdef
  nlo : s'.nlo = s.nlo
  nhi : s'.nhi = s.nhi
  replay_len : s'.replay_len = s.replay_len
  replay : s'.replay = s.replay
  collect_on : s'.collect_on = s.collect_on
  split_depth : s'.split_depth = s.split_depth
  obs_len : s'.obs.val.length = s.obs.val.length
  obs_old : ∀ o (h1 : o < s'.obs.val.length) (h2 : o < s.obs.val.length),
    o < s.nobs.val → s'.obs.val[o] = s.obs.val[o]
  pend_len : s'.pend.val.length = s.pend.val.length
  pend_old : ∀ j ≤ (s.nh.val + s.nt.val).toNat, s'.pend.val[j]! = s.pend.val[j]!
  npend_old : ∀ j ≤ (s.nh.val + s.nt.val).toNat, s'.npend.val[j]! = s.npend.val[j]!
  pb_old : ∀ k : Int, -s.nt.val ≤ k → k ≤ s.nh.val →
    s'.pb.val[(60 + k).toNat]! = s.pb.val[(60 + k).toNat]!
  lb_old : ∀ k : Int, -s.nt.val ≤ k → k < s.nh.val →
    s'.lb.val[(60 + k).toNat]! = s.lb.val[(60 + k).toNat]!
  out_mono : ∀ v ∈ s.out.val, v ∈ s'.out.val

theorem DfsRestore.refl (s : Srch) : DfsRestore s s :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
   fun _ _ _ => rfl, fun _ h => h⟩

theorem DfsRestore.trans {s1 s2 s3 : Srch} (h12 : DfsRestore s1 s2) (h23 : DfsRestore s2 s3) :
    DfsRestore s1 s3 where
  c := h23.c.trans h12.c
  allowed := h23.allowed.trans h12.allowed
  occ := h23.occ.trans h12.occ
  cinf := h23.cinf.trans h12.cinf
  cobl := h23.cobl.trans h12.cobl
  nh := h23.nh.trans h12.nh
  nt := h23.nt.trans h12.nt
  cnt := h23.cnt.trans h12.cnt
  fa := h23.fa.trans h12.fa
  la := h23.la.trans h12.la
  nobs := h23.nobs.trans h12.nobs
  zr4 := h23.zr4.trans h12.zr4
  rayidx := h23.rayidx.trans h12.rayidx
  cdef := h23.cdef.trans h12.cdef
  nlo := h23.nlo.trans h12.nlo
  nhi := h23.nhi.trans h12.nhi
  replay_len := h23.replay_len.trans h12.replay_len
  replay := h23.replay.trans h12.replay
  collect_on := h23.collect_on.trans h12.collect_on
  split_depth := h23.split_depth.trans h12.split_depth
  obs_len := h23.obs_len.trans h12.obs_len
  obs_old := fun o h3 h1 ho => by
    have h2 : o < s2.obs.val.length := by rw [← h23.obs_len]; exact h3
    have ho2 : o < s2.nobs.val := by rw [h12.nobs]; exact ho
    exact (h23.obs_old o h3 h2 ho2).trans (h12.obs_old o h2 h1 ho)
  pend_len := h23.pend_len.trans h12.pend_len
  pend_old := fun j hj => (h23.pend_old j (by rw [h12.nh, h12.nt]; exact hj)).trans (h12.pend_old j hj)
  npend_old := fun j hj => (h23.npend_old j (by rw [h12.nh, h12.nt]; exact hj)).trans (h12.npend_old j hj)
  pb_old := fun k h1 h2 =>
    (h23.pb_old k (by rw [h12.nt]; exact h1) (by rw [h12.nh]; exact h2)).trans (h12.pb_old k h1 h2)
  lb_old := fun k h1 h2 =>
    (h23.lb_old k (by rw [h12.nt]; exact h1) (by rw [h12.nh]; exact h2)).trans (h12.lb_old k h1 h2)
  out_mono := fun v hv => h23.out_mono v (h12.out_mono v hv)

theorem DfsRestore.wordInOut {s s' : Srch} {w : List Nat} (hR : DfsRestore s s')
    (hw : wordInOut w s) : wordInOut w s' := by
  obtain ⟨v, hv, he⟩ := hw
  exact ⟨v, hR.out_mono v hv, he⟩

theorem DfsRestore.preserves_rel {s s' : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat}
    (hD : DfsRestore s s') (hR : Rel s occ st N) : Rel s' occ st N where
  hN := by rw [hD.c]; exact hR.hN
  hH := by rw [hD.nh]; exact hR.hH
  hT := by rw [hD.nt]; exact hR.hT
  hHT := hR.hHT
  hp_len := hR.hp_len
  tp_len := hR.tp_len
  hd_len := hR.hd_len
  td_len := hR.td_len
  hd_small := hR.hd_small
  td_small := hR.td_small
  hp := fun k hk => by
    have hpb := hD.pb_old (k : Int) (by have := hR.hT; omega) (by have := hR.hH; omega)
    rw [show (60 + (k : Int)).toNat = 60 + k by omega] at hpb
    rw [hpb]; exact hR.hp k hk
  tp := fun k hk => by
    have hpb := hD.pb_old (-(k : Int)) (by have := hR.hT; omega) (by have := hR.hH; omega)
    rw [show (60 + -(k : Int)).toNat = 60 - k by have := hR.hHT; omega] at hpb
    rw [hpb]; exact hR.tp k hk
  hd := fun k hk => by
    have hlb := hD.lb_old (k : Int) (by have := hR.hT; omega) (by have := hR.hH; omega)
    rw [show (60 + (k : Int)).toNat = 60 + k by omega] at hlb
    rw [hlb]; exact hR.hd k hk
  td := fun k h1 hk => by
    have hlb := hD.lb_old (-(k : Int)) (by have := hR.hT; omega) (by have := hR.hH; omega)
    rw [show (60 + -(k : Int)).toNat = 60 - k by have := hR.hHT; omega] at hlb
    rw [hlb]; exact hR.td k h1 hk
  cx := by rw [hD.cnt]; exact hR.cx
  cy := by rw [hD.cnt]; exact hR.cy
  cz := by rw [hD.cnt]; exact hR.cz
  occR := by rw [hD.occ]; exact hR.occR
  alw := by rw [hD.allowed]; exact hR.alw
  cinfR := by rw [hD.cinf, hD.occ, hD.allowed]; exact hR.cinfR

/-! ## 3. Goal 2: `leaf_sound` and `leaf_restore` -/

/-- Under `Rel`, the directions array built by `leaf` (`dirs[0..H-1] = lt(0..H-1)`, `dirs[H] = c`,
`dirs[H+1..H+T] = lt(-T..-1)`) equals L42's word `st.hd.reverse ++ c :: st.td`. -/
theorem leaf_dirs_eq {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N cn : Nat}
    (hR : Rel s occ st N) (hlen : st.H + st.T + 1 = N)
    {dirs : Array Std.I32 57#usize}
    (h0 : ∀ i < st.H, dirs.val[i]! = s.lb.val[60 + i]!)
    (hc : (dirs.val[st.H]!).val = (cn : Int))
    (h1 : ∀ k < st.T, dirs.val[st.H + 1 + k]! = s.lb.val[60 - st.T + k]!) :
    ∀ i < N, (dirs.val[i]!).val = ((st.hd.reverse ++ cn :: st.td).getD i 0 : Int) := by
  intro i hi
  have hrev_len : st.hd.reverse.length = st.H := by rw [List.length_reverse, hR.hd_len]
  by_cases hlt : i < st.H
  · rw [h0 i hlt, hR.hd i hlt, U2rsLeaf.getD_app_left' _ _ _ _ (by omega)]
    rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
      List.getElem_reverse, gb st.hd (st.H - 1 - i) (by rw [hR.hd_len]; omega)]
    have e : st.hd.length - 1 - i = st.H - 1 - i := by rw [hR.hd_len]
    simp only [e]
  · by_cases heq : i = st.H
    · subst heq
      rw [hc, List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrev_len, Nat.sub_self]
      rfl
    · have hgt : st.H + 1 ≤ i := by omega
      set k := i - (st.H + 1)
      have hk : k < st.T := by omega
      have hik : i = st.H + 1 + k := by omega
      rw [hik, h1 k hk]
      have hidx : 60 - st.T + k = 60 - (st.T - k) := by have := hR.hHT; omega
      rw [hidx, hR.td (st.T - k) (by omega) (by omega), show st.T - (st.T - k) = k by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrev_len,
        show st.H + 1 + k - st.H = k + 1 by omega]
      simp only [List.getElem?_cons_succ]
      rw [List.getElem?_eq_getElem (by rw [hR.td_len]; exact hk), Option.getD_some,
        ← gb st.td k (by rw [hR.td_len]; exact hk)]

/-- Under `Rel` + `TInv`, the positions array built by `leaf` equals L42's
`(st.hp.reverse ++ st.tp.dropLast).toArray`. -/
theorem leaf_pos_eq {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat}
    (hR : Rel s occ st N) (hT : L42.TreeL42.TInv st) (hlen : st.H + st.T + 1 = N)
    {pos : Array Std.I32 58#usize}
    (h0 : (pos.val[0]!).val = (L42.ORG : Int))
    (h1 : ∀ i, 1 ≤ i → i ≤ st.H → pos.val[i]! = s.pb.val[60 + i]!)
    (h2 : ∀ k < st.T, pos.val[st.H + 1 + k]! = s.pb.val[60 - st.T + k]!) :
    ∀ i < N, (pos.val[i]!).val = ((st.hp.reverse ++ st.tp.dropLast).toArray.getD i 0 : Int) := by
  intro i hi
  have hrev_len : st.hp.reverse.length = st.H + 1 := by rw [List.length_reverse, hR.hp_len]
  have htot_len : (st.hp.reverse ++ st.tp.dropLast).length = N := by
    rw [List.length_append, hrev_len, List.length_dropLast, hR.tp_len]; omega
  have harr_get : ∀ j < N, (st.hp.reverse ++ st.tp.dropLast).toArray.getD j 0 =
      (st.hp.reverse ++ st.tp.dropLast).getD j 0 := by
    intro j hj
    simp [Array.getD, List.getD_eq_getElem?_getD, hj, htot_len]
  rw [harr_get i hi]
  by_cases hi0 : i = 0
  · subst hi0
    rw [h0, U2rsLeaf.getD_app_left' _ _ _ _ (by omega), U2rsLeaf.reverse_getD_ORG st.hp hT.2.2.2.2.1]
  · by_cases hle : i ≤ st.H
    · rw [h1 i (by omega) hle, hR.hp i hle, U2rsLeaf.getD_app_left' _ _ _ _ (by omega)]
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by omega), Option.getD_some,
        List.getElem_reverse, gb st.hp (st.H - i) (by rw [hR.hp_len]; omega)]
      have e : st.hp.length - 1 - i = st.H - i := by rw [hR.hp_len]; omega
      simp only [e]
    · set k := i - (st.H + 1)
      have hk : k < st.T := by omega
      have hik : i = st.H + 1 + k := by omega
      rw [hik, h2 k hk]
      have hidx : 60 - st.T + k = 60 - (st.T - k) := by have := hR.hHT; omega
      rw [hidx, hR.tp (st.T - k) (by omega), show st.T - (st.T - k) = k by omega]
      rw [List.getD_eq_getElem?_getD, List.getElem?_append_right (by omega), hrev_len,
        show st.H + 1 + k - (st.H + 1) = k by omega,
        List.getElem?_eq_getElem (by rw [List.length_dropLast, hR.tp_len]; omega), Option.getD_some]
      have hdl : st.tp.dropLast[k]'(by rw [List.length_dropLast, hR.tp_len]; omega) =
          st.tp[k]'(by rw [hR.tp_len]; omega) := by
        simp [List.getElem_dropLast]
      rw [hdl, ← gb st.tp k (by rw [hR.tp_len]; omega)]

/-- Explicit specs of the pre-L21796 loops inside `search.Search.leaf` (`leaf_loop0..3`,
`full_ok` connected to `U2rsLeaf.full_ok_model_of_leafOk` + `U2rsLeaf.psi_of_leafOk`, and
`leaf_loop21` encoding through `DC`). -/
structure LeafHyps (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N : Nat) (c : Std.I32) : Prop where
  loop0 : ∀ i a, u2rs.search.Search.leaf_loop0 s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
      s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st.ntest s.st.nodes
      i s.st.cand s.st.surv s.st.bfs_over s.st.giveup s.st.taudec s.st.tauob s.st.tauleaf
      s.st.w3calls s.st.w3wit s.st.w3wit2 s.st.w3d1 s.st.w3dead s.st.w3full s.st.w3fullray
      s.st.w3over s.st.w3overray s.st.w3states s.st.w3ray s.st.w3r s.st.kh s.red s.out s.hd s.tl s.tst
      s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean
      s.dirs s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr
      s.nh 0#i32 = ok a →
    ∀ j < st.H, a.val[j]! = s.lb.val[60 + j]!
  loop1 : ∀ i a1 a2, u2rs.search.Search.leaf_loop1 s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
      s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st.ntest s.st.nodes
      i s.st.cand s.st.surv s.st.bfs_over s.st.giveup s.st.taudec s.st.tauob s.st.tauleaf
      s.st.w3calls s.st.w3wit s.st.w3wit2 s.st.w3d1 s.st.w3dead s.st.w3full s.st.w3fullray
      s.st.w3over s.st.w3overray s.st.w3states s.st.w3ray s.st.w3r s.st.kh s.red s.out s.hd s.tl s.tst
      s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean
      a1 s.pos s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr
      s.nh s.nt 0#i32 = ok a2 →
    (∀ j ≤ st.H, a2.val[j]! = a1.val[j]!) ∧
    (∀ k < st.T, a2.val[st.H + 1 + k]! = s.lb.val[60 - st.T + k]!)
  loop2 : ∀ i a2 a3 a4, u2rs.search.Search.leaf_loop2 s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
      s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st.ntest s.st.nodes
      i s.st.cand s.st.surv s.st.bfs_over s.st.giveup s.st.taudec s.st.tauob s.st.tauleaf
      s.st.w3calls s.st.w3wit s.st.w3wit2 s.st.w3d1 s.st.w3dead s.st.w3full s.st.w3fullray
      s.st.w3over s.st.w3overray s.st.w3states s.st.w3ray s.st.w3r s.st.kh s.red s.out s.hd s.tl s.tst
      s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean
      a2 a3 s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr
      s.nh 1#i32 = ok a4 →
    a4.val[0]! = a3.val[0]! ∧ ∀ j, 1 ≤ j → j ≤ st.H → a4.val[j]! = s.pb.val[60 + j]!
  loop3 : ∀ i a2 a4 a5, u2rs.search.Search.leaf_loop3 s.c s.allowed s.occ s.cinf s.cobl s.pb s.lb s.nh s.nt
      s.cnt s.fa s.la s.obs s.nobs s.pend s.npend s.ws s.nwit s.tour_giveup s.st.ntest s.st.nodes
      i s.st.cand s.st.surv s.st.bfs_over s.st.giveup s.st.taudec s.st.tauob s.st.tauleaf
      s.st.w3calls s.st.w3wit s.st.w3wit2 s.st.w3d1 s.st.w3dead s.st.w3full s.st.w3fullray
      s.st.w3over s.st.w3overray s.st.w3states s.st.w3ray s.st.w3r s.st.kh s.red s.out s.hd s.tl s.tst
      s.zr4 s.rayidx s.tk s.crs s.cmn s.cmx s.cdef s.nlo s.nhi s.badl s.runm s.aot_l s.occ_clean
      a2 a4 s.code s.split_depth s.replay_len s.replay s.collect_on s.collected s.gw s.scr
      s.nh s.nt 0#i32 = ok a5 →
    (∀ j ≤ st.H, a5.val[j]! = a4.val[j]!) ∧
    (∀ k < st.T, a5.val[st.H + 1 + k]! = s.pb.val[60 - st.T + k]!)
  full_ok_complete : ∀ i a2 a6 b (w : List Nat) (pos : _root_.Array Nat),
    w.length = N →
    (∀ j < N, (a2.val[j]!).val = (w.getD j 0 : Int)) →
    (∀ j < N, (a6.val[j]!).val = (pos.getD j 0 : Int)) →
    w.getD 0 0 < L42.rv (w.getD (w.length - 1) 0) →
    (Lean42.Spec.countAxis 2 w ≤ Lean42.Spec.countAxis 1 w ∧ Lean42.Spec.countAxis 1 w ≤ Lean42.Spec.countAxis 0 w) →
    U2rsLeaf.NoBack w → (∀ j < w.length, U2rsLeaf.PairOk occ w pos j) → U2rsLeaf.PsiOk occ w pos →
    u2rs.search.Search.full_ok { s with st := { s.st with closed := i }, dirs := a2, pos := a6 } = ok b →
    b = true
  loop21 : ∀ a2 w_init w1 (w : List Nat),
    w.length = N → (∀ j < N, (a2.val[j]!).val = (w.getD j 0 : Int)) →
    u2rs.search.Search.leaf_loop21 s.c.n a2 w_init 0#usize = ok w1 →
    w1.val = encodeWord w

/-- With `-lib` off the leaf form of the library test passes. -/
theorem lib_leaf_ok_off (s : Srch) (h : s.c.lib = false) : u2rs.search.Search.lib_leaf_ok s = ok true := by
  unfold u2rs.search.Search.lib_leaf_ok
  simp [lift, h]

/-- Every `ok` call to `search.Search.leaf` (under `-tau 0`; any `-cycleaf`, `-lib`, `-noreduce` or not) preserves
`DfsRestore` (never mutates any active walk field, and `out` only grows). -/
theorem leaf_keeps (s : Srch) (c : Std.I32)
    (htau : s.c.tau.val = 0)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' ∧ (s'.gw, s'.collected, s'.code) = (s.gw, s.collected, s.code) := by
  unfold u2rs.search.Search.leaf at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨b, _, hok⟩ := bind_eq_ok hok
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  have closed : ∀ (i : Std.U64) (a : Std.Array Std.I32 57#usize) (p : Std.Array Std.I32 58#usize),
      DfsRestore s { s with st := { s.st with closed := i }, dirs := a, pos := p } ∧
        (s.gw, s.collected, s.code) = (s.gw, s.collected, s.code) := fun _ _ _ =>
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ h => h⟩, rfl⟩
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
    exact ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
      rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
      fun _ _ _ => rfl, fun _ h => h⟩, rfl⟩
  | true =>
    simp only [ite_true, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
    repeat
      any_goals
        first
          | (obtain ⟨⟨_, _⟩, _, hok⟩ := bind_eq_ok hok)
          | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
          | (split at hok)
          | (simp only [lift, bind_ok] at hok)
          | (dsimp only at hok)
          | (simp only [Std.uncurry_apply_pair, Std.uncurry] at hok)
    all_goals
      try simp only [ok.injEq] at hok
      subst hok
      refine ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
        rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
        fun _ _ _ => rfl, fun x hx => ?_⟩, rfl⟩
      first
        | exact hx
        | (dsimp only
           rw [push_ok_val (by assumption)]
           exact List.mem_append_left _ hx)

theorem leaf_restore (s : Srch) (c : Std.I32)
    (htau : s.c.tau.val = 0)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' := (leaf_keeps s c htau hok).1

set_option maxHeartbeats 2000000 in
/-- Goal 2 (`leaf_sound`): under the in-scope options (`-cycleaf` off, `-tau 0`, `-noreduce`),
whenever `leafOk` accepts `w = st.hd.reverse ++ cn :: st.td`, `search.Search.leaf s c` preserves
`DfsRestore` and emits `encodeWord w` into `s'.out`. -/
theorem leaf_sound (s : Srch) (occ : _root_.Array Bool) (st : L42.St) (N cn : Nat) (c : Std.I32)
    (hlib : s.c.lib = false)
    (hR : Rel s occ st N) (hT : L42.TreeL42.TInv st) (hO : U2rsLeaf.OInv occ st)
    (hlen : st.H + st.T + 1 = N) (hN3 : 3 ≤ N)
    (hc : c.val = (cn : Int)) (hc6 : cn < 6) (hmv : L42.mv st.hdE cn = st.tlE)
    (hleafOk : L42.leafOk occ (st.hd.reverse ++ cn :: st.td)
      (st.hp.reverse ++ st.tp.dropLast).toArray = true)
    (hcyc : s.c.cycleaf = false) (htau : s.c.tau.val = 0) (hred : s.c.reduce = false)
    (hH : LeafHyps s occ st N c)
    {s' : Srch} (hok : u2rs.search.Search.leaf s c = ok s') :
    DfsRestore s s' ∧ wordInOut (st.hd.reverse ++ cn :: st.td) s' := by
  have hRest := leaf_restore s c htau hok
  refine ⟨hRest, ?_⟩
  let w := st.hd.reverse ++ cn :: st.td
  let pos := (st.hp.reverse ++ st.tp.dropLast).toArray
  have hw_len : w.length = N := by
    simp only [w, List.length_append, List.length_reverse, List.length_cons, hR.hd_len, hR.td_len]; omega
  have hwalk := U2rsLeaf.leaf_walk occ st cn hT hO hmv
  have hP_len : (st.hp.reverse ++ st.tp.dropLast).length = w.length := by
    rw [hw_len, List.length_append, List.length_reverse, List.length_dropLast, hR.hp_len, hR.tp_len]; omega
  have hP_nodup : (st.hp.reverse ++ st.tp.dropLast).Nodup := by
    have hnd := hO.2.2.1
    have hrev : (st.hp.reverse ++ st.tp.dropLast).Nodup := by
      rw [List.nodup_append] at hnd ⊢
      exact ⟨List.nodup_reverse.mpr hnd.1, hnd.2.1, fun x hx => hnd.2.2 x (List.mem_reverse.mp hx)⟩
    exact hrev
  have hP_ge : ∀ x ∈ st.hp.reverse ++ st.tp.dropLast, 4096 ≤ x := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact (hO.2.2.2.1 x (List.mem_append_left _ (List.mem_reverse.mp hx))).1
    · exact (hO.2.2.2.1 x (List.mem_append_right _ (List.mem_of_mem_dropLast hx))).1
  have hW6 : ∀ x ∈ w, x < 6 := by
    intro x hx
    rcases List.mem_append.mp hx with hx | hx
    · exact hR.hd_small x (List.mem_reverse.mp hx)
    · rcases List.mem_cons.mp hx with rfl | hx
      · exact hc6
      · exact hR.td_small x hx
  obtain ⟨hNoAdj, hNoU⟩ := U2rsLeaf.noAdj_noU (st.hp.reverse ++ st.tp.dropLast) w hP_len hP_nodup
    hP_ge hW6 (by omega) hwalk
  obtain ⟨hdmon4, hcnts, hnoback, hpair⟩ := U2rsLeaf.full_ok_model_of_leafOk occ w pos hleafOk hNoU hNoAdj
  have hpsi := U2rsLeaf.psi_of_leafOk occ w pos hleafOk
  unfold u2rs.search.Search.leaf at hok
  obtain ⟨i, _, hok⟩ := bind_eq_ok hok
  obtain ⟨a, ha, hok⟩ := bind_eq_ok hok
  simp only [lift, bind_ok] at hok
  obtain ⟨a1, ha1, hok⟩ := bind_eq_ok hok
  obtain ⟨a2, ha2, hok⟩ := bind_eq_ok hok
  obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
  obtain ⟨a3, ha3, hok⟩ := bind_eq_ok hok
  obtain ⟨a4, ha4, hok⟩ := bind_eq_ok hok
  obtain ⟨a5, ha5, hok⟩ := bind_eq_ok hok
  obtain ⟨a6, ha6, hok⟩ := bind_eq_ok hok
  obtain ⟨b, hb, hok⟩ := bind_eq_ok hok
  have hnh_u : (IScalar.hcast UScalarTy.Usize s.nh).val = st.H := by
    have hs : lift (IScalar.hcast UScalarTy.Usize s.nh) ⦃ r => r.val = s.nh.val.toNat ⦄ := by
      step*; all_goals (have := hR.hH; omega)
    rw [ok_of_spec hs rfl, hR.hH]; omega
  have ha1e : a1 = a.set (IScalar.hcast .Usize s.nh) c := by
    have := hR.hHT
    have hb : (IScalar.hcast UScalarTy.Usize s.nh).val < a.length := by
      have := hR.hHT
      have hl : a.length = 57 := by simp
      rw [hnh_u, hl]; omega
    have hs : Array.update a (IScalar.hcast .Usize s.nh) c
        ⦃ r => r = a.set (IScalar.hcast .Usize s.nh) c ⦄ := by
      step; all_goals (first | assumption | exact hb)
    have h' := ok_of_spec hs ha1
    exact h'
  have hdirs : ∀ j < N, (a2.val[j]!).val = (w.getD j 0 : Int) := by
    obtain ⟨h1_pre, h1_tail⟩ := hH.loop1 i a1 a2 ha2
    have h0 := hH.loop0 i a ha
    refine leaf_dirs_eq hR hlen (fun j hj => ?_) ?_ h1_tail
    · rw [h1_pre j (by omega), ha1e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hnh_u]; have := hR.hHT; simp; omega),
        hnh_u, if_neg (by omega), h0 j hj]
    · rw [h1_pre st.H (le_refl _), ha1e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hnh_u]; have := hR.hHT; simp; omega),
        hnh_u, if_pos rfl, hc]
  have horg : i2.val = (L42.ORG : Int) := by
    have hs : u2rs.cfg.ORG ⦃ r => r.val = (L42.ORG : Int) ⦄ := by
      unfold u2rs.cfg.ORG
      step*
      all_goals (simp [L42.ORG]; omega)
    have h' := ok_of_spec hs hi2
    exact h'
  have ha3e : a3 = s.pos.set 0#usize i2 := by
    have hs : Array.update s.pos 0#usize i2 ⦃ r => r = s.pos.set 0#usize i2 ⦄ := by
      step; all_goals (first | assumption | (simp; omega) | omega)
    have h' := ok_of_spec hs ha3
    exact h'
  have hn_u : (IScalar.hcast UScalarTy.Usize s.c.n).val = N := by
    have hs : lift (IScalar.hcast UScalarTy.Usize s.c.n) ⦃ r => r.val = s.c.n.val.toNat ⦄ := by
      step*; all_goals (have := hR.hN; omega)
    rw [ok_of_spec hs rfl, hR.hN]; omega
  have ha6e : a6 = a5.set (IScalar.hcast .Usize s.c.n) i2 := by
    have := hR.hHT
    have hb : (IScalar.hcast UScalarTy.Usize s.c.n).val < a5.length := by
      have := hR.hHT
      have hl : a5.length = 58 := by simp
      rw [hn_u, hl]; omega
    have hs : Array.update a5 (IScalar.hcast .Usize s.c.n) i2
        ⦃ r => r = a5.set (IScalar.hcast .Usize s.c.n) i2 ⦄ := by
      step; all_goals (first | assumption | exact hb)
    have h' := ok_of_spec hs ha6
    exact h'
  have hpos : ∀ j < N, (a6.val[j]!).val = (pos.getD j 0 : Int) := by
    obtain ⟨h2_0, h2_hd⟩ := hH.loop2 i a2 a3 a4 ha4
    obtain ⟨h3_pre, h3_tl⟩ := hH.loop3 i a2 a4 a5 ha5
    have hlt58 : N < 58 := by have := hR.hHT; omega
    have ha6_get : ∀ j < N, a6.val[j]! = a5.val[j]! := fun j hj => by
      rw [ha6e, Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hn_u]; simp; omega), hn_u, if_neg (by omega)]
    refine leaf_pos_eq hR hT hlen ?_ (fun j h1 h2 => ?_) (fun k hk => ?_)
    · rw [ha6_get 0 (by omega), h3_pre 0 (by omega), h2_0, ha3e, Std.Array.set_val_eq,
        gsetv _ _ _ _ (by simp), if_pos (by simp), horg]
    · rw [ha6_get j (by omega), h3_pre j h2, h2_hd j h1 h2]
    · rw [ha6_get (st.H + 1 + k) (by omega), h3_tl k hk]
  have hb_true : b = true :=
    hH.full_ok_complete i a2 a6 b w pos hw_len hdirs hpos hdmon4 hcnts hnoback hpair hpsi hb
  subst hb_true
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  simp only [ite_true, hcyc, hred, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
  try rw [lib_leaf_ok_off _ (by exact hlib)] at hok
  try simp only [bind_ok, ite_true, hred, htau0, bne_self_eq_false, Bool.false_eq_true, ite_false] at hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  obtain ⟨w1, hw1, hok⟩ := bind_eq_ok hok
  obtain ⟨v, hv, hok⟩ := bind_eq_ok hok
  simp only [ok.injEq] at hok; subst hok
  have hv_push : v.val = s.out.val ++ [w1] := push_ok_val hv
  have hw1_enc : w1.val = encodeWord w := hH.loop21 a2 _ w1 w hw_len hdirs hw1
  exact ⟨w1, by dsimp only; rw [hv_push]; simp, hw1_enc⟩

/-! ## 4. Goal 1: `step_body` restoration (`dfs_restore_sound`) and `step_body_head` / `step_body_tail` -/

/-- The options of the in-scope run that the restoration proof uses: `-tau 0`, `-cycleaf` off, `-noreduce`. -/
def InScope (c : u2rs.cfg.Cfg) : Prop := c.tau.val = 0

/-- What `step_push` / `step_pop` need of a node in order to undo each other: a free allowed cell has
bit 7 of `cinf` clear (part of `Rel.cinfR`), the counters are non-negative, and the options are in scope. -/
structure NodeOk (s : Srch) : Prop where
  occ_len : s.occ.val.length = 131072
  cinf_len : s.cinf.val.length = 131072
  allowed_len : s.allowed.val.length = 131072
  clear : ∀ p < 131072, s.occ.val[p]! = 0#u8 → (s.allowed.val[p]!).val ≠ 0 → (s.cinf.val[p]!).val < 128
  /-- the walk's scratch bits are zero (`gwalk3` restores only a clean `cinf`) -/
  clean : ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0
  nh0 : 0 ≤ s.nh.val
  nt0 : 0 ≤ s.nt.val
  scope : InScope s.c

theorem NodeOk.congr {s s' : Srch} (h : NodeOk s) (ho : s'.occ = s.occ) (hc : s'.cinf = s.cinf)
    (ha : s'.allowed = s.allowed) (hh : s'.nh = s.nh) (ht : s'.nt = s.nt) (hcf : s'.c = s.c) : NodeOk s' :=
  ⟨by rw [ho]; exact h.occ_len, by rw [hc]; exact h.cinf_len, by rw [ha]; exact h.allowed_len,
   by rw [ho, hc, ha]; exact h.clear, by rw [hc]; exact h.clean,
   by rw [hh]; exact h.nh0, by rw [ht]; exact h.nt0, by rw [hcf]; exact h.scope⟩

theorem NodeOk.restore {s s' : Srch} (h : NodeOk s) (hR : DfsRestore s s') : NodeOk s' :=
  h.congr hR.occ hR.cinf hR.allowed hR.nh hR.nt hR.c

theorem u8_lt128_of_and (x : Std.U8) (h : (x.val &&& 128) = 0) : x.val < 128 := by
  have h8 : ∀ b : BitVec 8, b.toNat &&& 128 = 0 → b.toNat < 128 := by decide +kernel
  exact h8 x.bv h

theorem u8_low7_or128 (x : Std.U8) (h : x.val &&& 127 = 0) : (x ||| 128#u8).val &&& 127 = 0 := by
  have h8 : ∀ b : BitVec 8, b.toNat &&& 127 = 0 → (b ||| 128#8).toNat &&& 127 = 0 := by decide +kernel
  exact h8 x.bv h

/-- `Inv`, `Rel` and a clean `cinf` give `NodeOk`. -/
theorem NodeOk.of_rel {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat}
    (hI : Inv s) (hR : Rel s occ st N) (hs : InScope s.c)
    (hcl : ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0) : NodeOk s := by
  refine ⟨hI.occ_len, hI.cinf_len, hI.allowed_len, fun p hp ho ha => ?_, hcl, hI.nh_rng, hI.nt_rng, hs⟩
  apply u8_lt128_of_and
  by_contra hne
  rcases (hR.cinfR p hp).mp hne with h | h
  · exact h (by rw [ho]; rfl)
  · exact ha h

/-- What the tests (`step_tests`) between `step_push` and the recursion leave unchanged, relative to the
state `s` after the push and the saved values `sv`. -/
structure TestsFrame (s : Srch) (sv : u2rs.search.StepSave) (fchg : Bool) (s' : Srch) : Prop where
  c : s'.c = s.c
  allowed : s'.allowed = s.allowed
  occ : s'.occ = s.occ
  cinf : s'.cinf = s.cinf
  cobl : s'.cobl = s.cobl
  nh : s'.nh = s.nh
  nt : s'.nt = s.nt
  cnt : s'.cnt = s.cnt
  fa : s'.fa = s.fa
  la : s'.la = s.la
  replay_len : s'.replay_len = s.replay_len
  replay : s'.replay = s.replay
  collect_on : s'.collect_on = s.collect_on
  split_depth : s'.split_depth = s.split_depth
  nobs_mono : sv.nobs.val ≤ s'.nobs.val
  obs_len : s'.obs.val.length = s.obs.val.length
  obs_old : ∀ o (h1 : o < s'.obs.val.length) (h2 : o < s.obs.val.length), o < sv.nobs.val → s'.obs.val[o] = s.obs.val[o]
  pend_len : s'.pend.val.length = s.pend.val.length
  pend_old : ∀ j < (s.nh.val + s.nt.val).toNat, s'.pend.val[j]! = s.pend.val[j]!
  npend_old : ∀ j < (s.nh.val + s.nt.val).toNat, s'.npend.val[j]! = s.npend.val[j]!
  pb : s'.pb = s.pb
  lb : s'.lb = s.lb
  out_mono : ∀ v ∈ s.out.val, v ∈ s'.out.val
  cdef : fchg = false → s'.zr4 = sv.szr4 → s'.cdef = sv.svcd

/-- ASSUMED facts about the helpers of `step_body` and `dfs`. None of the three is proved.
`tests_frame` speaks only of states made by `step_push` from a `NodeOk` state (for arbitrary `sv` it is
false); `prime_in_out` claims `DfsRestore s s1` only when the step is cut (with `-prime`, a successful
`step_prime_in` changes `cdef`). -/
structure SearchStepHyps : Prop where
  closing_restore : ∀ s s', NodeOk s → u2rs.search.Search.closing s = ok s' → DfsRestore s s'
  prime_in_out : ∀ s side d au from_p r pv s1, NodeOk s →
    u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1) →
    (pv.ok = false → DfsRestore s s1) ∧
    (s1.occ = s.occ ∧ s1.cinf = s.cinf ∧ s1.allowed = s.allowed ∧ s1.nh = s.nh ∧ s1.nt = s.nt ∧ s1.c = s.c) ∧
    (∀ s2 s3, DfsRestore s1 s2 → u2rs.search.Search.step_prime_out s2 side au pv = ok s3 → DfsRestore s s3)
  tests_frame : ∀ s1 side d t r nx au sv s2 ok1 fchg s3,
    (side = 0#i32 ∨ side = 1#i32) → NodeOk s1 →
    u2rs.search.Search.step_push s1 side d t nx au = ok (sv, s2) →
    u2rs.search.Search.step_tests s2 side d t r nx sv = ok ((ok1, fchg), s3) →
    TestsFrame s2 sv fchg s3

theorem collect_word_loop_state (s : Srch) (t : Std.I32) (v0 : alloc.vec.Vec Std.I32) (i0 : Std.I32)
    {r : Srch × alloc.vec.Vec Std.I32} (h : u2rs.search.Search.collect_word_loop s t v0 i0 = ok r) : r.1 = s := by
  unfold u2rs.search.Search.collect_word_loop at h
  refine loop_ok_inv _ (fun _ => True) (fun r => r.1 = s) ?_ (v0, i0) r trivial h
  rintro ⟨v, i⟩ cf - hb
  unfold u2rs.search.Search.collect_word_loop.body at hb
  dsimp only at hb
  split at hb
  · obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    obtain ⟨_, _, hb⟩ := bind_eq_ok hb
    have h' := Aeneas.Std.Result.ok_injective hb
    subst h'; trivial
  · have h' := Aeneas.Std.Result.ok_injective hb
    subst h'; rfl

theorem collect_restore (s : Srch) (t : Std.I32) (s' : Srch)
    (h : u2rs.search.Search.collect_word s t = ok s') : DfsRestore s s' := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨i, _, h1⟩ := bind_eq_ok h
  obtain ⟨i1, _, h2⟩ := bind_eq_ok h1
  obtain ⟨⟨s1, v1⟩, hl, h3⟩ := bind_eq_ok h2
  have e : s1 = s := collect_word_loop_state _ _ _ _ hl
  change (Bind.bind (alloc.vec.Vec.push s1.collected v1) _) = ok s' at h3
  obtain ⟨c, _, h4⟩ := bind_eq_ok h3
  have h' := Aeneas.Std.Result.ok_injective h4
  subst h' e
  exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
    rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun _ _ _ => rfl, fun _ h => h⟩

/-- `step_pop` undoes `step_push` (with the tests and the subtree in between), from `push_pop_head` /
`push_pop_tail`. The new vertex `nx` must be free and have bit 7 of `cinf` clear. -/
theorem push_pop_restore (s1 : Srch) (side d t nx : Std.I32) (au : Std.Usize) (sv : u2rs.search.StepSave)
    (s2 : Srch) (fchg : Bool) (s3 s4 s5 : Srch)
    (hside : side = 0#i32 ∨ side = 1#i32) (hN : NodeOk s1)
    (hfree : s1.occ.val[nx.val.toNat]! = 0#u8) (hcin : (s1.cinf.val[nx.val.toNat]!).val < 128)
    (hpush : u2rs.search.Search.step_push s1 side d t nx au = ok (sv, s2))
    (hT : TestsFrame s2 sv fchg s3) (h34 : DfsRestore s3 s4)
    (hpop : u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s5) :
    DfsRestore s1 s5 := by
  have P := push_inv s1 side d t nx au hN.occ_len hN.cinf_len hpush
  have hlen2 : s2.occ.val.length = 131072 ∧ s2.cinf.val.length = 131072 := by
    rcases hside with hs | hs
    · have A := (P.head hs).1
      exact ⟨by rw [A.1, List.length_set]; exact hN.occ_len,
        by rw [A.2.1, List.length_set]; exact hN.cinf_len⟩
    · have A := (P.tail (by rw [hs]; decide)).1
      exact ⟨by rw [A.1, List.length_set]; exact hN.occ_len,
        by rw [A.2.1, List.length_set]; exact hN.cinf_len⟩
  obtain ⟨hPop, hFr⟩ := pop_inv s4 side au nx sv fchg
    (by rw [h34.occ, hT.occ]; exact hlen2.1) (by rw [h34.cinf, hT.cinf]; exact hlen2.2) hpop
  have hs2 : s4.occ = s2.occ ∧ s4.cinf = s2.cinf ∧ s4.nh = s2.nh ∧ s4.nt = s2.nt ∧ s4.cnt = s2.cnt ∧
      s4.fa = s2.fa ∧ s4.la = s2.la :=
    ⟨h34.occ.trans hT.occ, h34.cinf.trans hT.cinf, h34.nh.trans hT.nh, h34.nt.trans hT.nt,
     h34.cnt.trans hT.cnt, h34.fa.trans hT.fa, h34.la.trans hT.la⟩
  have core : s5.occ = s1.occ ∧ s5.cinf = s1.cinf ∧ s5.nh = s1.nh ∧ s5.nt = s1.nt ∧ s5.cnt = s1.cnt ∧
      s5.fa = s1.fa ∧ s5.la = s1.la := by
    rcases hside with hs | hs
    · obtain ⟨A, B, -⟩ := P.head hs
      exact push_pop_head s1 s2 s4 s5 sv d nx au fchg hN.occ_len hN.cinf_len P.nx_rng P.au_lt A B hs2
        (hs ▸ hPop) hfree hcin
    · have hs' : side ≠ 0#i32 := by rw [hs]; decide
      exact push_pop_tail s1 s2 s4 s5 sv d nx au fchg side hs' hN.occ_len hN.cinf_len P.nx_rng P.au_lt
        (P.tail hs').1 hs2 hPop hfree hcin
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ := core
  obtain ⟨-, -, -, -, -, -, -, q1, q2, q3, q4, q5, q6⟩ := hPop
  have f2 := P.frame
  have hnh := hN.nh0
  have hnt := hN.nt0
  obtain ⟨sv1, sv2, sv3, sv4, sv5, sv6⟩ := P.save
  dsimp only at sv1 sv2 sv3 sv4 sv5 sv6 f2
  -- the fields that neither push nor pop writes
  have k : ∀ {α : Type} (g : Srch → α), g s5 = g s4 → g s2 = g s1 → g s4 = g s3 → g s3 = g s2 → g s5 = g s1 :=
    fun g a b c d => a.trans (c.trans (d.trans b))
  have fc : s2.c = s1.c := by rw [f2]
  have fal : s2.allowed = s1.allowed := by rw [f2]
  have frl : s2.replay_len = s1.replay_len := by rw [f2]
  have fre : s2.replay = s1.replay := by rw [f2]
  have fco : s2.collect_on = s1.collect_on := by rw [f2]
  have fsd : s2.split_depth = s1.split_depth := by rw [f2]
  have fobs : s2.obs = s1.obs := by rw [f2]
  have fpend : s2.pend = s1.pend := by rw [f2]
  have fnpend : s2.npend = s1.npend := by rw [f2]
  have fout : s2.out = s1.out := by rw [f2]
  have gc : s5.c = s4.c := by rw [hFr]
  have gal : s5.allowed = s4.allowed := by rw [hFr]
  have grl : s5.replay_len = s4.replay_len := by rw [hFr]
  have gre : s5.replay = s4.replay := by rw [hFr]
  have gco : s5.collect_on = s4.collect_on := by rw [hFr]
  have gsd : s5.split_depth = s4.split_depth := by rw [hFr]
  have gobs : s5.obs = s4.obs := by rw [hFr]
  have gpend : s5.pend = s4.pend := by rw [hFr]
  have gnpend : s5.npend = s4.npend := by rw [hFr]
  have gpb : s5.pb = s4.pb := by rw [hFr]
  have glb : s5.lb = s4.lb := by rw [hFr]
  have gout : s5.out = s4.out := by rw [hFr]
  have hnh2 : s1.nh.val ≤ s2.nh.val ∧ s1.nt.val ≤ s2.nt.val ∧ s2.nh.val + s2.nt.val = s1.nh.val + s1.nt.val + 1 := by
    rcases hside with hs | hs
    · have A := (P.head hs).1
      have e1 := A.2.2.1; have e2 := A.2.2.2.1
      dsimp only at e1 e2
      rw [e2]; omega
    · have A := (P.tail (by rw [hs]; decide)).1
      have e1 := A.2.2.1; have e2 := A.2.2.2.1
      dsimp only at e1 e2
      rw [e2]; omega
  have hpblb : (∀ k : Int, -s1.nt.val ≤ k → k ≤ s1.nh.val → s2.pb.val[(60 + k).toNat]! = s1.pb.val[(60 + k).toNat]!) ∧
      (∀ k : Int, -s1.nt.val ≤ k → k < s1.nh.val → s2.lb.val[(60 + k).toNat]! = s1.lb.val[(60 + k).toNat]!) := by
    rcases hside with hs | hs
    · obtain ⟨A, -, h0, e, hlb⟩ := P.head hs
      have hpb := A.2.2.2.2.2
      dsimp only at hpb hlb
      refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
      · rw [hpb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      · rw [hlb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
    · obtain ⟨A, h0, e, hlb⟩ := P.tail (by rw [hs]; decide)
      have hpb := A.2.2.2.2.2.1
      dsimp only at hpb hlb
      refine ⟨fun k h1 h2 => ?_, fun k h1 h2 => ?_⟩
      · rw [hpb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
      · rw [hlb, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (by omega)]
  refine
    { c := k (·.c) gc fc h34.c hT.c
      allowed := k (·.allowed) gal fal h34.allowed hT.allowed
      occ := c1, cinf := c2, nh := c3, nt := c4, cnt := c5, fa := c6, la := c7
      cobl := k (·.cobl) (by rw [hFr]) (by rw [f2]) h34.cobl hT.cobl
      nobs := q3.trans sv1
      zr4 := q4.trans sv5
      rayidx := q5.trans sv6
      cdef := ?_
      nlo := q1.trans sv2
      nhi := q2.trans sv3
      replay_len := k (·.replay_len) grl frl h34.replay_len hT.replay_len
      replay := k (·.replay) gre fre h34.replay hT.replay
      collect_on := k (·.collect_on) gco fco h34.collect_on hT.collect_on
      split_depth := k (·.split_depth) gsd fsd h34.split_depth hT.split_depth
      obs_len := ?_, obs_old := ?_, pend_len := ?_, pend_old := ?_, npend_old := ?_, pb_old := ?_, lb_old := ?_,
      out_mono := ?_ }
  · rw [q6]
    split
    · exact sv4
    · rename_i hn
      have hf : fchg = false := by
        cases fchg
        · rfl
        · exact absurd (Or.inl rfl) hn
      have hz : s4.zr4 = sv.szr4 := by
        by_contra hz; exact hn (Or.inr hz)
      rw [h34.cdef, hT.cdef hf (h34.zr4 ▸ hz), sv4]
  · rw [gobs, h34.obs_len, hT.obs_len, fobs]
  · intro o a1 a2 a3
    have e5 : s5.obs.val.length = s4.obs.val.length := by rw [gobs]
    have l3 : s3.obs.val.length = s1.obs.val.length := by rw [hT.obs_len, fobs]
    have b4 : o < s4.obs.val.length := by omega
    have b3 : o < s3.obs.val.length := by omega
    have b2 : o < s2.obs.val.length := by rw [fobs]; exact a2
    have o3 : o < s3.nobs.val := by
      have := hT.nobs_mono; rw [sv1] at this; omega
    have E1 := h34.obs_old o b4 b3 o3
    have E2 := hT.obs_old o b3 b2 (by rw [sv1]; exact a3)
    simp only [gobs, E1, E2, fobs]
  · rw [gpend, h34.pend_len, hT.pend_len, fpend]
  · intro j hj
    rw [gpend, h34.pend_old j (by rw [hT.nh, hT.nt]; omega), hT.pend_old j (by omega), fpend]
  · intro j hj
    rw [gnpend, h34.npend_old j (by rw [hT.nh, hT.nt]; omega), hT.npend_old j (by omega), fnpend]
  · intro k' a1 a2
    rw [gpb, h34.pb_old k' (by rw [hT.nt]; omega) (by rw [hT.nh]; omega), hT.pb, hpblb.1 k' a1 a2]
  · intro k' a1 a2
    rw [glb, h34.lb_old k' (by rw [hT.nt]; omega) (by rw [hT.nh]; omega), hT.lb, hpblb.2 k' a1 a2]
  · intro v hv
    rw [gout]
    exact h34.out_mono v (hT.out_mono v (by rw [fout]; exact hv))

/-- A step that passes `step_prune` goes to a free allowed cell. -/
theorem prune_free (s : Srch) (side d t r from_p i1 nx : Std.I32) (i : Std.Usize)
    (hp : u2rs.search.Search.step_prune s side d t r = ok true)
    (hfrom : u2rs.search.Search.step_from s side = ok from_p)
    (hi : lift (IScalar.hcast .Usize d) = ok i)
    (hi1 : Std.Array.index_usize u2rs.cfg.DELTA i = ok i1)
    (hnx : from_p + i1 = ok nx)
    (hocc : s.occ.val.length = 131072) :
    nx.val.toNat < 131072 ∧ s.occ.val[nx.val.toNat]! = 0#u8 ∧ (s.allowed.val[nx.val.toNat]!).val ≠ 0 := by
  have hg : u2rs.search.Search.step_geom_ok s side d t r = ok true := by
    unfold u2rs.search.Search.step_prune at hp
    obtain ⟨b1, _, hp⟩ := bind_eq_ok hp
    obtain ⟨b2, h2, hp⟩ := bind_eq_ok hp
    obtain ⟨b3, h3, hp⟩ := bind_eq_ok hp
    cases b3 with
    | false => simp at hp
    | true =>
      cases b2 with
      | false => simp at h3
      | true =>
        cases b1 with
        | false => simp at h2
        | true => simpa using h2
  unfold u2rs.search.Search.step_geom_ok at hg
  rw [hfrom, bind_ok] at hg
  obtain ⟨other, _, hg⟩ := bind_eq_ok hg
  rw [hi, bind_ok, hi1, bind_ok, hnx, bind_ok] at hg
  obtain ⟨b, hb, hg⟩ := bind_eq_ok hg
  obtain ⟨o1, ho1, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨_, _, hg⟩ := bind_eq_ok hg
  obtain ⟨o2, ho2, hg⟩ := bind_eq_ok hg
  have h2t : o2 = true := by
    split at hg
    · split at hg
      · simp at hg
      · exact Aeneas.Std.Result.ok_injective hg
    · exact Aeneas.Std.Result.ok_injective hg
  subst h2t
  have h1t : o1 = true := by
    split at ho2
    · simp at ho2
    · exact Aeneas.Std.Result.ok_injective ho2
  subst h1t
  cases b with
  | true => simp at ho1
  | false =>
    simp only [Bool.false_eq_true, ite_false] at ho1
    obtain ⟨b1, hb1, ho1⟩ := bind_eq_ok ho1
    have hb1t : b1 = true := by
      cases b1
      · simp at ho1
      · rfl
    subst hb1t
    unfold u2rs.search.Search.occupied at hb
    unfold u2rs.search.Search.is_allowed at hb1
    simp only [lift, bind_ok, alloc.vec.Vec.index_slice_index] at hb hb1
    obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
    obtain ⟨y, hy, hb1⟩ := bind_eq_ok hb1
    have inv : ∀ (v : alloc.vec.Vec Std.U8) (j : Std.Usize) (z : Std.U8),
        alloc.vec.Vec.index_usize v j = ok z → j.val < v.val.length ∧ z = v.val[j.val]! := by
      intro v j z h
      unfold alloc.vec.Vec.index_usize at h
      split at h
      · simp at h
      · rename_i w hw
        have h' := Aeneas.Std.Result.ok_injective h
        subst h'
        obtain ⟨hlt, he⟩ := List.getElem?_eq_some_iff.mp hw
        exact ⟨hlt, by rw [gb _ _ hlt, he]⟩
    obtain ⟨l1, e1⟩ := inv _ _ _ hx
    obtain ⟨l2, e2⟩ := inv _ _ _ hy
    have en : (IScalar.hcast UScalarTy.Usize nx).val = nx.val.toNat :=
      (hcast_idx_inv nx (by rw [hocc] at l1; omega)).2
    rw [en] at e1 e2
    have hx0 : x = 0#u8 := by
      have := Aeneas.Std.Result.ok_injective hb
      simpa using this
    have hy0 : y ≠ 0#u8 := by
      have := Aeneas.Std.Result.ok_injective hb1
      simpa using this
    refine ⟨by omega, by rw [← e1, hx0], ?_⟩
    rw [← e2]
    intro h0
    apply hy0
    apply UScalar.eq_of_val_eq
    simpa using h0

/-- Global restoration theorem (proved by mutual fixpoint induction on `step_body`, `dfs`,
`dfs_from`): EVERY `ok` run of `step_body`, `dfs`, or `dfs_from` — including Rust-only subtrees —
restores `DfsRestore s s'` and preserves `out` monotonically. -/
theorem dfs_restore_sound (hH : SearchStepHyps) :
    (∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s') ∧
    (∀ s s', NodeOk s → u2rs.search.Search.dfs s = ok s' → DfsRestore s s') ∧
    (∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      u2rs.search.Search.dfs_from s side t r d = ok s' → DfsRestore s s') := by
  let M1 (f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → f1 s side d t r = ok s' → DfsRestore s s'
  let M2 (f2 : Srch → Result Srch) : Prop :=
    ∀ s s', NodeOk s → f2 s = ok s' → DfsRestore s s'
  let M3 (f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → f3 s side t r d = ok s' → DfsRestore s s'
  have hadm1 : Lean.Order.admissible M1 := by
    have h : Lean.Order.admissible (fun f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side d t r y, f1 s side d t r = ok y → (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun d => Lean.Order.admissible_pi_apply _ fun t =>
      Lean.Order.admissible_pi_apply _ fun r =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s s')
    intro c hc hP s side d t r y hside hN hok
    exact h c hc (fun f hf s side d t r y hok hside hN => hP f hf s side d t r y hside hN hok) s side d t r y hok hside hN
  have hadm2 : Lean.Order.admissible M2 := by
    have h : Lean.Order.admissible (fun f2 : Srch → Result Srch =>
        ∀ s y, f2 s = ok y → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => admissible_result_ok (fun s' => NodeOk s → DfsRestore s s')
    intro c hc hP s y hN hok
    exact h c hc (fun f hf s y hok hN => hP f hf s y hN hok) s y hok hN
  have hadm3 : Lean.Order.admissible M3 := by
    have h : Lean.Order.admissible (fun f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch =>
        ∀ s side t r d y, f3 s side t r d = ok y → (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s y) :=
      Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun t => Lean.Order.admissible_pi_apply _ fun r =>
      Lean.Order.admissible_pi_apply _ fun d =>
        admissible_result_ok (fun s' => (side = 0#i32 ∨ side = 1#i32) → NodeOk s → DfsRestore s s')
    intro c hc hP s side t r d y hside hN hok
    exact h c hc (fun f hf s side t r d y hok hside hN => hP f hf s side t r d y hside hN hok) s side t r d y hok hside hN
  refine u2rs.search.Search.step_body.mutual_fixpoint_induct M1 M2 M3 hadm1 hadm2 hadm3 ?_ ?_ ?_
  · -- Step 1: `step_body`
    intro f2 ihDfs s side d t r s' hside hN hok
    obtain ⟨b, hprune, hok⟩ := bind_eq_ok hok
    cases b with
    | false =>
      simp only [Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
      exact DfsRestore.refl s
    | true =>
      try simp only [ite_true] at hok
      obtain ⟨from_p, hfrom, hok⟩ := bind_eq_ok hok
      obtain ⟨i0, hi0, hok⟩ := bind_eq_ok hok
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨nx, hnx, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, _, hok⟩ := bind_eq_ok hok
      try simp only [lift, bind_ok] at hok
      obtain ⟨⟨pv, s1⟩, hpin, hok⟩ := bind_eq_ok hok
      change (if pv.ok = true then _ else ok s1) = ok s' at hok
      obtain ⟨hFp_in, ⟨po, pc, pa, ph, pt, pcf⟩, hFp_out⟩ :=
        hH.prime_in_out s side d (IScalar.hcast .Usize i2) from_p r pv s1 hN hpin
      obtain ⟨hnxlt, hfree, hallow⟩ := prune_free s side d t r from_p i1 nx i0 hprune hfrom hi0 hi1 hnx hN.occ_len
      cases hpv : pv.ok with
      | false =>
        simp only [hpv, Bool.false_eq_true, ite_false, ok.injEq] at hok; subst hok
        exact hFp_in hpv
      | true =>
        try simp only [hpv, ite_true] at hok
        obtain ⟨st_n, _, hok⟩ := bind_eq_ok hok
        obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := bind_eq_ok hok
        try dsimp only at hok
        obtain ⟨⟨⟨ok1, fchg⟩, s3⟩, htests, hok⟩ := bind_eq_ok hok
        try dsimp only at hok
        obtain ⟨s4, hrec, hok⟩ := bind_eq_ok hok
        obtain ⟨s5, hpop, hok⟩ := bind_eq_ok hok
        have hN1 : NodeOk { s1 with st := st_n } :=
          (hN.congr po pc pa ph pt pcf).congr rfl rfl rfl rfl rfl rfl
        have hfree1 : s1.occ.val[nx.val.toNat]! = 0#u8 := by rw [po]; exact hfree
        have hcin1 : (s1.cinf.val[nx.val.toNat]!).val < 128 := by
          rw [pc]; exact hN.clear _ hnxlt hfree hallow
        have hT := hH.tests_frame { s1 with st := st_n } side d t r nx (IScalar.hcast .Usize i2) sv s2 ok1 fchg s3
          hside hN1 hpush htests
        have P := push_inv { s1 with st := st_n } side d t nx (IScalar.hcast .Usize i2) hN1.occ_len hN1.cinf_len hpush
        have hN3 : NodeOk s3 := by
          have hf := P.frame
          have hal : s2.allowed = s1.allowed := by rw [show s2 = _ from hf]
          have hcc : s2.c = s1.c := by rw [show s2 = _ from hf]
          have key : s2.occ.val = s1.occ.val.set nx.val.toNat 1#u8 ∧
              s2.cinf.val = s1.cinf.val.set nx.val.toNat (s1.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
              0 ≤ s2.nh.val ∧ 0 ≤ s2.nt.val := by
            have h0 := hN1.nh0; have h1 := hN1.nt0
            rcases hside with hs | hs
            · have A := (P.head hs).1
              obtain ⟨a1, a2, a3, a4, -⟩ := A
              dsimp only at a1 a2 a3 a4 h0 h1
              exact ⟨a1, a2, by omega, by rw [a4]; exact h1⟩
            · have A := (P.tail (by rw [hs]; decide)).1
              obtain ⟨a1, a2, a3, a4, -⟩ := A
              dsimp only at a1 a2 a3 a4 h0 h1
              exact ⟨a1, a2, by rw [a4]; exact h0, by omega⟩
          obtain ⟨ko, kc, kh, kt⟩ := key
          refine ⟨by rw [hT.occ, ko, List.length_set, po]; exact hN.occ_len,
            by rw [hT.cinf, kc, List.length_set, pc]; exact hN.cinf_len,
            by rw [hT.allowed, hal, pa]; exact hN.allowed_len, ?_, ?_,
            by rw [hT.nh]; exact kh, by rw [hT.nt]; exact kt, by rw [hT.c, hcc, pcf]; exact hN.scope⟩
          intro p hp h0 ha
          rw [hT.occ, ko] at h0
          rw [hT.allowed, hal] at ha
          rw [hT.cinf, kc]
          by_cases hpn : p = nx.val.toNat
          · subst hpn
            rw [gsetv _ _ _ _ (by rw [po, hN.occ_len]; exact hp), if_pos rfl] at h0
            exact absurd h0 (by decide)
          · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
              ← List.getElem!_eq_getElem?_getD] at h0 ⊢
            rw [po] at h0; rw [pa] at ha; rw [pc]
            exact hN.clear p hp h0 ha
          · intro p hp
            rw [hT.cinf, kc, pc]
            by_cases hpn : p = nx.val.toNat
            · subst hpn
              rw [gsetv _ _ _ _ (by rw [hN.cinf_len]; exact hp), if_pos rfl]
              exact u8_low7_or128 _ (hN.clean _ hp)
            · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
                ← List.getElem!_eq_getElem?_getD]
              exact hN.clean p hp
        have hF34 : DfsRestore s3 s4 := by
          cases ok1 with
          | false =>
            simp only [Bool.false_eq_true, ite_false, ok.injEq] at hrec; subst hrec
            exact DfsRestore.refl s3
          | true =>
            try simp only [ite_true] at hrec
            obtain ⟨i3, _, hrec⟩ := bind_eq_ok hrec
            split at hrec
            · split at hrec
              · exact collect_restore s3 t s4 hrec
              · exact ihDfs s3 s4 hN3 hrec
            · exact ihDfs s3 s4 hN3 hrec
        have hF_st : DfsRestore s1 { s1 with st := st_n } :=
          ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
           rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
           fun _ _ _ => rfl, fun _ h => h⟩
        have hF_pop := push_pop_restore { s1 with st := st_n } side d t nx
          (IScalar.hcast .Usize i2) sv s2 fchg s3 s4 s5 hside hN1 hfree1 hcin1 hpush hT hF34 hpop
        exact hFp_out s5 s' (hF_st.trans hF_pop) hok
  · -- Step 2: `dfs`
    intro f3 ihFrom s s' hN hok
    obtain ⟨t, _, hok⟩ := bind_eq_ok hok
    obtain ⟨r, _, hok⟩ := bind_eq_ok hok
    by_cases hr1 : r = 1#i32
    · simp only [hr1, ite_true] at hok
      exact hH.closing_restore s s' hN hok
    · simp only [hr1, ite_false] at hok
      obtain ⟨side, hside, hok⟩ := bind_eq_ok hok
      have hside01 : side = 0#i32 ∨ side = 1#i32 := by
        split at hside
        · simp only [lift, bind_ok] at hside
          split at hside <;> (simp only [ok.injEq] at hside; subst hside; simp)
        · simp only [ok.injEq] at hside; subst hside; left; rfl
      by_cases had : s.c.adapt = 1#i32
      · simp only [had, ite_true] at hok
        by_cases halt : t >= s.c.alt
        · simp only [halt, ite_true] at hok
          by_cases ht2 : t >= 2#i32
          · simp only [ht2, ite_true] at hok
            obtain ⟨c0, _, hok⟩ := bind_eq_ok hok
            obtain ⟨c1, _, hok⟩ := bind_eq_ok hok
            by_cases hc0 : c0 = 0#i32
            · simp only [hc0, ite_true, ok.injEq] at hok; subst hok; exact DfsRestore.refl s
            · simp only [hc0, ite_false] at hok
              by_cases hc1 : c1 = 0#i32
              · simp only [hc1, ite_true, ok.injEq] at hok; subst hok; exact DfsRestore.refl s
              · simp only [hc1, ite_false] at hok
                obtain ⟨side1, hside1, hok⟩ := bind_eq_ok hok
                have hside1_01 : side1 = 0#i32 ∨ side1 = 1#i32 := by
                  split at hside1 <;> (simp only [ok.injEq] at hside1; subst hside1; simp)
                exact ihFrom s side1 t r 0#i32 s' hside1_01 hN hok
          · simp only [ht2, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
        · simp only [halt, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
      · simp only [had, ite_false] at hok; exact ihFrom s side t r 0#i32 s' hside01 hN hok
  · -- Step 3: `dfs_from`
    intro f1 f3 ihBody ihFrom s side t r d s' hside hN hok
    by_cases hd6 : d < 6#i32
    · simp only [hd6, ite_true] at hok
      obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
      obtain ⟨d1, _, hok⟩ := bind_eq_ok hok
      have hF1 : DfsRestore s s1 := by
        by_cases hrep : t < s.replay_len
        · simp only [hrep, ite_true, lift, bind_ok] at hs1
          obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
          split at hs1
          · simp only [ok.injEq] at hs1; subst hs1; exact DfsRestore.refl s
          · exact ihBody s side d t r s1 hside hN hs1
        · simp only [hrep, ite_false] at hs1
          exact ihBody s side d t r s1 hside hN hs1
      exact hF1.trans (ihFrom s1 side t r d1 s' hside (hN.restore hF1) hok)
    · simp only [hd6, ite_false, ok.injEq] at hok; subst hok
      exact DfsRestore.refl s

/-- ASSUMED simulation facts (not proved, and not proved satisfiable) for a target word `w`: the invariant
`NodeInv` of the Rust states at L42 nodes, the leaf (`closing_sound`) and the simulation of one child step
(`step_enter`). -/
structure RefinementHyps (cfg : L42.Cfg) (w : List Nat) (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) : Prop where
  step_hyps : SearchStepHyps
  node_rel : ∀ s occ st, NodeInv s occ st → Rel s occ st cfg.N ∧ Inv s ∧ L42.TreeL42.TInv st
  /-- the invariant survives a child step taken from the node (it does not survive arbitrary `DfsRestore`
  successors: `Inv` bounds the walk epochs, which `DfsRestore` does not mention) -/
  node_restore : ∀ s s' occ st (side d t r : Std.I32), NodeInv s occ st → (side = 0#i32 ∨ side = 1#i32) →
    u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s' → NodeInv s' occ st
  node_scope : ∀ s occ st, NodeInv s occ st → InScope s.c ∧ ∀ p < 131072, (s.cinf.val[p]!).val &&& 127 = 0
  node_cfg : ∀ s occ st, NodeInv s occ st →
    s.c.alt.val = 4 ∧ s.c.adapt.val = 1 ∧ s.c.n.val = cfg.N ∧ cfg.N ≤ 50 ∧
    (s.nh.val + s.nt.val ≥ 4 → 1 ≤ st.H ∧ 1 ≤ st.T)
  closing_sound : ∀ s occ st s', NodeInv s occ st → st.H + st.T + 1 = cfg.N →
    w ∈ (L42.closeLeaf occ st L42.TreeL42.emptyAcc).out →
    u2rs.search.Search.closing s = ok s' → wordInOut w s'
  step_enter : ∀ s occ st (side d_l42 f : Nat) st' (d_r t r : Std.I32),
    NodeInv s occ st → (side = 0 ∨ side = 1) → d_l42 < 6 →
    d_r.val = (if side = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)) →
    t.val = (st.H + st.T : Int) → r.val = (f + 1 : Int) → st.H + st.T + (f + 1) = cfg.N →
    ¬ (st.H + st.T = 0 ∧ d_l42 = 4) →
    L42.TreeL42.stepOpt cfg side f occ st d_l42 = some st' →
    w ∈ (L42.TreeL42.childRes cfg f (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out →
    ∀ (s_out : Srch),
      u2rs.search.Search.step_body s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok s_out →
      ∃ s_child s_after,
        NodeInv s_child (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' ∧
        s_child.replay_len = s.replay_len ∧ s_child.replay = s.replay ∧
        s_child.collect_on = s.collect_on ∧ s_child.split_depth = s.split_depth ∧
        (s_child.collect_on = false ∨ t.val + 1 ≠ s_child.split_depth.val →
          u2rs.search.Search.dfs s_child = ok s_after ∧
          (∀ v ∈ s_after.out.val, v ∈ s_out.out.val))

/-- Goal 1 (`step_body_head` / `step_body_tail`): if L42 accepts a head (side 0) or tail (side 1)
step into `st'` and `dfs` emits `w` from `st'`, then Rust's `step_body` emits `encodeWord w` and
restores `DfsRestore`. -/
theorem RefinementHyps.nodeOk {cfg : L42.Cfg} {w : List Nat}
    {NodeInv : Srch → _root_.Array Bool → L42.St → Prop} (hRef : RefinementHyps cfg w NodeInv)
    {s : Srch} {occ : _root_.Array Bool} {st : L42.St} (h : NodeInv s occ st) : NodeOk s :=
  let ⟨hR, hI, _⟩ := hRef.node_rel s occ st h
  NodeOk.of_rel hI hR (hRef.node_scope s occ st h).1 (hRef.node_scope s occ st h).2

theorem step_body_contains {cfg : L42.Cfg} {w : List Nat}
    {NodeInv : Srch → _root_.Array Bool → L42.St → Prop}
    (hRef : RefinementHyps cfg w NodeInv)
    {s s_out : Srch} {occ : _root_.Array Bool} {st st' : L42.St}
    {side d_l42 f : Nat} {d_r t r : Std.I32}
    (hInv : NodeInv s occ st) (hside : side = 0 ∨ side = 1) (hd6 : d_l42 < 6)
    (hdr : d_r.val = (if side = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)))
    (ht : t.val = (st.H + st.T : Int)) (hr : r.val = (f + 1 : Int))
    (hlen : st.H + st.T + (f + 1) = cfg.N)
    (hno4 : ¬ (st.H + st.T = 0 ∧ d_l42 = 4))
    (hcol_off : s.collect_on = false ∨ t.val + 1 ≠ s.split_depth.val)
    (hstep : L42.TreeL42.stepOpt cfg side f occ st d_l42 = some st')
    (hw_child : w ∈ (L42.TreeL42.childRes cfg f
      (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out)
    (ih : ∀ s_c s_a, NodeInv s_c (occ.set! (if side == 0 then st'.hdE else st'.tlE) true) st' →
      s_c.replay_len = s.replay_len → s_c.replay = s.replay →
      s_c.collect_on = s.collect_on → s_c.split_depth = s.split_depth →
      u2rs.search.Search.dfs s_c = ok s_a → wordInOut w s_a)
    (hok : u2rs.search.Search.step_body s (if side = 0 then 0#i32 else 1#i32) d_r t r = ok s_out) :
    DfsRestore s s_out ∧ wordInOut w s_out := by
  have hside_i32 : (if side = 0 then (0#i32 : Std.I32) else 1#i32) = 0#i32 ∨
      (if side = 0 then (0#i32 : Std.I32) else 1#i32) = 1#i32 := by
    rcases hside with rfl | rfl <;> simp
  have hRest := (dfs_restore_sound hRef.step_hyps).1 s _ d_r t r s_out hside_i32 (hRef.nodeOk hInv) hok
  obtain ⟨s_child, s_after, hInv_c, hrl, hrp, hco, hsd, hrec⟩ :=
    hRef.step_enter s occ st side d_l42 f st' d_r t r hInv hside hd6 hdr ht hr hlen hno4 hstep hw_child s_out hok
  obtain ⟨hdfs_ok, hout_sub⟩ := hrec (by rw [hco, hsd]; exact hcol_off)
  obtain ⟨v, hv_in, hv_eq⟩ := ih s_child s_after hInv_c hrl hrp hco hsd hdfs_ok
  exact ⟨hRest, v, hout_sub v hv_in, hv_eq⟩

/-! ## 5. Goal 3: `dfs_head_preserved` and `dfs_contains_L42` -/

/-- Pure L42 helper: once `st.hd` is non-empty, every word emitted by `L42.dfs` starts with
`st.hd.getLast?.getD 0` (used to rule out `d = 4` at `t = 0` via `TreeL42.searchPart_no4`). -/
theorem dfs_head_preserved (cfg : L42.Cfg) :
    ∀ f occ (st : L42.St) acc w,
      L42.TreeL42.TInv st → st.hd ≠ [] →
      w ∈ (L42.dfs cfg f occ st acc).2.out →
      w ∈ acc.out ∨ w.headD 0 = st.hd.getLast?.getD 0
  | 0, _, _, _, _, _, _, h => Or.inl h
  | f + 1, occ, st, acc, w, hT, hne, h => by
    have h0 := h
    rw [L42.TreeL42.dfs_succ] at h
    by_cases hf : f = 0
    · subst hf
      simp only [beq_self_eq_true, ite_true] at h
      unfold L42.closeLeaf at h
      dsimp only at h
      split at h
      · exact Or.inl h
      · rename_i c hc
        try dsimp only at h
        split at h
        · rcases List.mem_cons.mp h with rfl | h'
          · right
            have hrev : st.hd.reverse ≠ [] := by simp [hne]
            cases hr : st.hd.reverse with
            | nil => exact absurd hr hrev
            | cons a rest =>
              have hgl : st.hd.getLast? = some a := by
                have := congrArg List.head? hr
                rw [List.head?_reverse] at this
                simpa using this
              simp [hgl]
          · exact Or.inl h'
        · exact Or.inl h
    · have hf_b : (f == 0) = false := beq_false_of_ne hf
      simp only [hf_b, Bool.false_eq_true, ite_false] at h
      by_cases hs2 : L42.chooseSide occ cfg.N st (f + 1) = 2
      · simp only [hs2, beq_self_eq_true, ite_true] at h; exact Or.inl h
      · rw [L42.TreeL42.dfs_children cfg f occ st acc w hf hs2] at h0
        rcases h0 with h | ⟨d, hd, hstep⟩
        · exact Or.inl h
        · right
          have hd6 : d < 6 := by simp at hd; omega
          unfold L42.TreeL42.dfsStep at hstep
          cases hso : L42.TreeL42.stepOpt cfg (L42.chooseSide occ cfg.N st (f + 1)) f occ st d with
          | none => simp [hso, L42.TreeL42.emptyAcc] at hstep
          | some st' =>
            simp only [hso] at hstep
            split at hstep
            · simp [L42.TreeL42.emptyAcc] at hstep
            · have hT' := L42.TreeL42.stepOpt_TInv hT hd6 hso
              have hhd' : st'.hd ≠ [] ∧ st'.hd.getLast? = st.hd.getLast? := by
                unfold L42.TreeL42.stepOpt at hso
                split at hso
                · obtain ⟨_, _, _, _, hhd_eq, _, _, _⟩ := L42.TreeL42.headStep_spec hso
                  rw [hhd_eq]
                  exact ⟨List.cons_ne_nil _ _, L42.TreeL42.cons_getLast d st.hd hne⟩
                · obtain ⟨_, _, _, _, hhd_eq, _, _, _⟩ := L42.TreeL42.tailStep_spec hso
                  rw [hhd_eq]; exact ⟨hne, rfl⟩
              unfold L42.TreeL42.childRes at hstep
              try dsimp only at hstep
              repeat' split at hstep
              all_goals first
                | (simp [L42.TreeL42.emptyAcc] at hstep; done)
                | (rcases dfs_head_preserved cfg f _ st' _ w hT' hhd'.1 hstep with h' | h'
                   · simp [L42.TreeL42.emptyAcc] at h'
                   · rw [h', hhd'.2])

/-- `dfs_from` visits every Rust direction `d ∈ [d0..5]` (when `t ≥ replay_len`) and preserves
all previously emitted words via `dfs_restore_sound`. -/
theorem dfs_from_visits_dir (hH : SearchStepHyps) (side : Std.I32) (hside : side = 0#i32 ∨ side = 1#i32)
    (t r : Std.I32) (d_target : Nat) (hdt : d_target < 6) (P : Srch → Prop) (hPN : ∀ s, P s → NodeOk s)
    (hPstep : ∀ s s' d, P s → u2rs.search.Search.step_body s side d t r = ok s' → DfsRestore s s' → P s') :
    ∀ n (s s_out : Srch) (d0 : Std.I32),
      6 - d0.val.toNat ≤ n → 0 ≤ d0.val → d0.val.toNat ≤ d_target →
      s.replay_len.val ≤ t.val → P s →
      u2rs.search.Search.dfs_from s side t r d0 = ok s_out →
      ∃ (s_pre s_post : Srch) (d_i32 : Std.I32),
        d_i32.val = (d_target : Int) ∧
        DfsRestore s s_pre ∧ P s_pre ∧
        u2rs.search.Search.step_body s_pre side d_i32 t r = ok s_post ∧
        DfsRestore s_post s_out := by
  intro n
  induction n with
  | zero =>
    intro s s_out d0 hn h0 hle _ _ _
    omega
  | succ n ih =>
    intro s s_out d0 hn h0 hle hrep hPs hok
    rw [u2rs.search.Search.dfs_from] at hok
    have hdlt : d0 < 6#i32 := by scalar_tac
    simp only [hdlt, ite_true] at hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    obtain ⟨d1, hd1, hok⟩ := bind_eq_ok hok
    have hnot_rep : ¬ (t < s.replay_len) := by scalar_tac
    simp only [hnot_rep, ite_false] at hs1
    have hd1v : d1.val = d0.val + 1 := by
      have hs : d0 + 1#i32 ⦃ y => y.val = d0.val + 1 ⦄ := by
        step; all_goals omega
      have h' := ok_of_spec hs hd1
      exact h'
    have hF1 : DfsRestore s s1 := (dfs_restore_sound hH).1 s side d0 t r s1 hside (hPN s hPs) hs1
    have hPs1 : P s1 := hPstep s s1 d0 hPs hs1 hF1
    have hF2 : DfsRestore s1 s_out :=
      (dfs_restore_sound hH).2.2 s1 side t r d1 s_out hside (hPN s1 hPs1) hok
    by_cases heq : d0.val.toNat = d_target
    · exact ⟨s, s1, d0, by omega, DfsRestore.refl s, hPs, hs1, hF2⟩
    · obtain ⟨s_pre, s_post, d_i32, hd_v, hF_pre, hP_pre, hstep, hF_post⟩ :=
        ih s1 s_out d1 (by omega) (by omega) (by omega) (by rw [hF1.replay_len]; exact hrep) hPs1 hok
      exact ⟨s_pre, s_post, d_i32, hd_v, hF1.trans hF_pre, hP_pre, hstep, hF_post⟩

/-- Goal 3 (`dfs_contains_L42`): by induction on L42 fuel `f`, whenever `collect_on = false` and
`replay_len ≤ st.H + st.T`, every L42 word `w` (with `w.headD 0 ≠ 4`) emitted by `L42.dfs cfg f`
is emitted by Rust's `search.Search.dfs`. -/
theorem dfs_contains_L42 (cfg : L42.Cfg) (w : List Nat) (hw_no4 : w.headD 0 ≠ 4)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv) :
    ∀ f s s_out occ st,
      NodeInv s occ st →
      st.H + st.T + f = cfg.N →
      s.collect_on = false →
      s.replay_len.val ≤ (st.H + st.T : Int) →
      w ∈ (L42.dfs cfg f occ st L42.TreeL42.emptyAcc).2.out →
      u2rs.search.Search.dfs s = ok s_out →
      wordInOut w s_out := by
  intro f
  induction f with
  | zero =>
    intro _ _ _ _ _ _ _ _ hw _
    simp [L42.dfs, L42.TreeL42.emptyAcc] at hw
  | succ f ih =>
    intro s s_out occ st hInv hlen hcol hrep hw hok
    obtain ⟨hRel, hI, hT⟩ := hRef.node_rel s occ st hInv
    obtain ⟨halt4, had1, hN_eq, hN48, hHT_ge4⟩ := hRef.node_cfg s occ st hInv
    rw [u2rs.search.Search.dfs] at hok
    obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
    obtain ⟨r, hr, hok⟩ := bind_eq_ok hok
    have htv : t.val = (st.H + st.T : Int) := by
      have hs : s.nh + s.nt ⦃ y => y.val = s.nh.val + s.nt.val ⦄ := by
        step; all_goals (have := hRel.hH; have := hRel.hT; have := hRel.hHT; first | omega | scalar_tac | (simp_all; done) | (simp_all; omega))
      rw [ok_of_spec hs ht, hRel.hH, hRel.hT]
    have hrv : r.val = (f + 1 : Int) := by
      have hs : s.c.n - t ⦃ y => y.val = s.c.n.val - t.val ⦄ := by
        step; all_goals (have := hRel.hH; have := hRel.hT; have := hRel.hHT; have := htv; have := hN_eq; scalar_tac)
      rw [ok_of_spec hs hr, hN_eq, htv]; omega
    have hw0 := hw
    rw [L42.TreeL42.dfs_succ] at hw
    by_cases hf0 : f = 0
    · subst hf0
      simp only [beq_self_eq_true, ite_true] at hw
      have hr1 : r = 1#i32 := IScalar.eq_of_val_eq (by simp; omega)
      simp only [hr1, ite_true] at hok
      exact hRef.closing_sound s occ st s_out hInv (by omega) hw hok
    · have hf_b : (f == 0) = false := beq_false_of_ne hf0
      simp only [hf_b, Bool.false_eq_true, ite_false] at hw
      have hr_ne1 : ¬ (r = 1#i32) := fun h => by
        have := congrArg IScalar.val h
        have h1 : (1#i32).val = 1 := by simp
        omega
      simp only [hr_ne1, ite_false] at hok
      obtain ⟨side0, hside0, hok⟩ := bind_eq_ok hok
      -- Show Rust enters `dfs_from s side_r t r 0#i32` with `side_r` matching `L42.chooseSide`
      by_cases hs2 : L42.chooseSide occ cfg.N st (f + 1) = 2
      · simp only [hs2, beq_self_eq_true, ite_true, L42.TreeL42.emptyAcc] at hw
        cases hw
      · rw [L42.TreeL42.dfs_children cfg f occ st L42.TreeL42.emptyAcc w hf0 hs2] at hw0
        rcases hw0 with hw_empty | ⟨d_l42, hd_mem, hw_step⟩
        · cases hw_empty
        · have hd6 : d_l42 < 6 := by simp at hd_mem; omega
          set side_L := L42.chooseSide occ cfg.N st (f + 1) with hside_L_def
          have hside_L_eq : side_L = L42.TreeL42.sideRule (st.H + st.T)
              ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))
              ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) := rfl
          have hside_01 : side_L = 0 ∨ side_L = 1 := by
            unfold L42.TreeL42.sideRule at hside_L_eq
            split at hside_L_eq
            · omega
            · split at hside_L_eq
              · exact absurd hside_L_eq hs2
              · split at hside_L_eq <;> simp [hside_L_eq]
          -- Extract `dfs_from s (if side_L = 0 then 0#i32 else 1#i32) t r 0#i32 = ok s_out`
          have hdfs_from : u2rs.search.Search.dfs_from s (if side_L = 0 then 0#i32 else 1#i32) t r 0#i32 = ok s_out := by
            have had1' : s.c.adapt = 1#i32 := IScalar.eq_of_val_eq had1
            simp only [had1', ite_true] at hok
            by_cases ht4 : st.H + st.T < 4
            · have hlt_alt : t < s.c.alt := by scalar_tac
              have hnot_ge : ¬ (t >= s.c.alt) := by scalar_tac
              simp only [hlt_alt, ite_true, lift, bind_ok] at hside0
              simp only [hnot_ge, ite_false] at hok
              have hside0_eq : side0 = if side_L = 0 then 0#i32 else 1#i32 := by
                have hrule : side_L = (st.H + st.T) % 2 := by
                  rw [hside_L_eq]; unfold L42.TreeL42.sideRule; rw [if_pos ht4]
                have ht_lit : t = 0#i32 ∨ t = 1#i32 ∨ t = 2#i32 ∨ t = 3#i32 := by
                  rcases (show t.val = 0 ∨ t.val = 1 ∨ t.val = 2 ∨ t.val = 3 by omega) with h | h | h | h
                  · exact Or.inl (IScalar.eq_of_val_eq h)
                  · exact Or.inr (Or.inl (IScalar.eq_of_val_eq h))
                  · exact Or.inr (Or.inr (Or.inl (IScalar.eq_of_val_eq h)))
                  · exact Or.inr (Or.inr (Or.inr (IScalar.eq_of_val_eq h)))
                rcases ht_lit with h0 | h1 | h2 | h3
                · rw [h0] at hside0 htv; simp only [show (0#i32 &&& 1#i32 != 0#i32) = false by decide,
                    Bool.false_eq_true, ite_false, ok.injEq] at hside0
                  have : side_L = 0 := by simp at htv; omega
                  rw [← hside0, if_pos this]
                · rw [h1] at hside0 htv; simp only [show (1#i32 &&& 1#i32 != 0#i32) = true by decide,
                    ite_true, ok.injEq] at hside0
                  have : side_L = 1 := by simp at htv; omega
                  rw [← hside0, if_neg (by omega)]
                · rw [h2] at hside0 htv; simp only [show (2#i32 &&& 1#i32 != 0#i32) = false by decide,
                    Bool.false_eq_true, ite_false, ok.injEq] at hside0
                  have : side_L = 0 := by simp at htv; omega
                  rw [← hside0, if_pos this]
                · rw [h3] at hside0 htv; simp only [show (3#i32 &&& 1#i32 != 0#i32) = true by decide,
                    ite_true, ok.injEq] at hside0
                  have : side_L = 1 := by simp at htv; omega
                  rw [← hside0, if_neg (by omega)]
              rw [← hside0_eq]; exact hok
            · have hge4 : 4 ≤ st.H + st.T := by omega
              have hge_alt : t >= s.c.alt := by scalar_tac
              have hge2 : t >= 2#i32 := by scalar_tac
              simp only [hge_alt, hge2, ite_true] at hok
              obtain ⟨c0, hc0, hok⟩ := bind_eq_ok hok
              obtain ⟨c1, hc1, hok⟩ := bind_eq_ok hok
              obtain ⟨hH1, hT1⟩ := hHT_ge4 (by rw [hRel.hH, hRel.hT]; omega)
              have hc0v : c0.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1) : Nat) : Int) := by
                have hs := count_children_L42 hRel hI 0#i32 r (Or.inl rfl) (by omega) (by omega) hN48 hH1 hT1
                have h := ok_of_spec hs hc0
                simpa [show r.val.toNat = f + 1 by omega] using h
              have hc1v : c1.val = (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1) : Nat) : Int) := by
                have hs := count_children_L42 hRel hI 1#i32 r (Or.inr rfl) (by omega) (by omega) hN48 hH1 hT1
                have h := ok_of_spec hs hc1
                simpa [show r.val.toNat = f + 1 by omega] using h
              have hndead : ¬ ([0, 1, 2, 3, 4, 5].countP (fun d => L42.headCheap occ cfg.N st d (f + 1)) = 0 ∨
                  [0, 1, 2, 3, 4, 5].countP (fun d => L42.tailCheap occ cfg.N st d (f + 1)) = 0) := by
                intro hd
                exact hs2 ((L42.TreeL42.chooseSide_eq_two_iff occ cfg.N st (f + 1)).mpr ⟨hge4, hd⟩)
              have hc0_nz : ¬ (c0 = 0#i32) := fun h0 => hndead (Or.inl (by have := congrArg IScalar.val h0; simp at this; omega))
              have hc1_nz : ¬ (c1 = 0#i32) := fun h0 => hndead (Or.inr (by have := congrArg IScalar.val h0; simp at this; omega))
              simp only [hc0_nz, hc1_nz, ite_false] at hok
              obtain ⟨side1, hside1, hok⟩ := bind_eq_ok hok
              have hside1_eq : side1 = if side_L = 0 then 0#i32 else 1#i32 := by
                rw [hside_L_eq]; unfold L42.TreeL42.sideRule
                rw [if_neg (show ¬ st.H + st.T < 4 by omega)]
                have hzero_b : (([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1)) == 0 ||
                    ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) == 0) = false := by
                  simp only [Bool.or_eq_false_iff, beq_eq_false_iff_ne]; exact not_or.mp hndead
                rw [if_neg (ne_true_of_eq_false hzero_b)]
                by_cases hlt_c : c1 < c0
                · simp only [hlt_c, ite_true, ok.injEq] at hside1; subst hside1
                  have : ([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) <
                      ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1)) := by
                    have : c1.val < c0.val := by scalar_tac
                    omega
                  simp [this]
                · simp only [hlt_c, ite_false, ok.injEq] at hside1; subst hside1
                  have : ¬ (([0, 1, 2, 3, 4, 5].countP fun d => L42.tailCheap occ cfg.N st d (f + 1)) <
                      ([0, 1, 2, 3, 4, 5].countP fun d => L42.headCheap occ cfg.N st d (f + 1))) := by
                    have : c0.val ≤ c1.val := by scalar_tac
                    omega
                  simp [this]
              rw [← hside1_eq]; exact hok
          -- Unpack `hw_step` to get `stepOpt ... d_l42 = some st'` and `w ∈ childRes ...`
          unfold L42.TreeL42.dfsStep at hw_step
          cases hso : L42.TreeL42.stepOpt cfg side_L f occ st d_l42 with
          | none => simp [hso, L42.TreeL42.emptyAcc] at hw_step
          | some st' =>
            simp only [hso] at hw_step
            split at hw_step
            · simp [L42.TreeL42.emptyAcc] at hw_step
            · have hcr : w ∈ (L42.TreeL42.childRes cfg f
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out := by
                have e := L42.TreeL42.childRes_out cfg f (L42.TreeL42.dfs_out_append cfg f)
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                  { L42.TreeL42.emptyAcc with nodes := 1 }
                have h2 : w ∈ (L42.TreeL42.childRes cfg f
                    (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                    { L42.TreeL42.emptyAcc with nodes := 1 }).2.out := hw_step
                rw [e] at h2
                simpa [L42.TreeL42.emptyAcc] using h2
              have hdfs_w : w ∈ (L42.dfs cfg f
                  (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st' L42.TreeL42.emptyAcc).2.out := by
                have h3 := hcr
                unfold L42.TreeL42.childRes at h3
                dsimp only at h3
                generalize (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) = o1 at h3 ⊢
                repeat' split at h3
                all_goals first
                  | exact h3
                  | (simp [L42.TreeL42.emptyAcc] at h3; done)
                  | (rw [L42.TreeL42.dfs_out_append] at h3
                     simpa [L42.TreeL42.emptyAcc] using h3)
              have hno4_d : ¬ (st.H + st.T = 0 ∧ d_l42 = 4) := by
                rintro ⟨ht0, rfl⟩
                have hs0 : side_L = 0 := by rw [hside_L_eq]; unfold L42.TreeL42.sideRule; simp [ht0]
                rw [hs0] at hso
                unfold L42.TreeL42.stepOpt at hso
                simp only [beq_self_eq_true, ite_true] at hso
                have hT' := L42.TreeL42.inv_headStep hT (by decide) hso
                obtain ⟨_, _, _, _, hhd', _, _, _⟩ := L42.TreeL42.headStep_spec hso
                have hhd_nil : st.hd = [] := List.eq_nil_of_length_eq_zero (by rw [hRel.hd_len]; omega)
                rw [hhd_nil] at hhd'
                have hhw : w ∈ (L42.dfs cfg f (occ.set! st'.hdE true) st' L42.TreeL42.emptyAcc).2.out := by
                  simpa [hs0] using hdfs_w
                rcases dfs_head_preserved cfg f _ st' L42.TreeL42.emptyAcc w hT' (by rw [hhd']; simp) hhw with he | he
                · cases he
                · rw [hhd'] at he; exact hw_no4 he
              -- Rust's direction is `d_rust = if side_L = 0 then d_l42 else L42.rv d_l42`
              let d_rust : Nat := if side_L = 0 then d_l42 else L42.rv d_l42
              have hdr_lt6 : d_rust < 6 := by
                dsimp only [d_rust]; split; exact hd6; exact U2rsLeaf.rv_lt6 d_l42 hd6
              have hside_i : (if side_L = 0 then (0#i32 : Std.I32) else 1#i32) = 0#i32 ∨
                  (if side_L = 0 then (0#i32 : Std.I32) else 1#i32) = 1#i32 := by
                rcases hside_01 with h | h <;> simp [h]
              obtain ⟨s_pre, s_post, d_i32, hd_v, hF_pre, hInv_pre, hsb_ok, hF_post⟩ :=
                dfs_from_visits_dir hRef.step_hyps (if side_L = 0 then 0#i32 else 1#i32) hside_i
                  t r d_rust hdr_lt6 (fun s => NodeInv s occ st) (fun _ h => hRef.nodeOk h)
                  (fun a b d h hsb hR => hRef.node_restore a b occ st _ d t r h hside_i hsb hR)
                  6 s s_out 0#i32 (by decide) (by decide) (by simp)
                  (by omega) hInv hdfs_from
              have hlen' : st'.H + st'.T + f = cfg.N := by
                have := U2rsLeaf.stepOpt_len cfg side_L f occ st st' d_l42 hso; omega
              have hw_dfs' := hdfs_w
              have hw_cr := hcr
              have hd_v' : d_i32.val = (if side_L = 0 then (d_l42 : Int) else (L42.rv d_l42 : Int)) := by
                rw [hd_v]; dsimp only [d_rust]; split <;> rfl
              obtain ⟨_, hw_post⟩ := step_body_contains hRef hInv_pre hside_01 hd6 hd_v' htv hrv hlen
                hno4_d (Or.inl (by rw [hF_pre.collect_on]; exact hcol)) hso hw_cr
                (fun s_c s_a hInv_c hrl _ hco _ hdfs_c =>
                  ih s_c s_a (occ.set! (if side_L == 0 then st'.hdE else st'.tlE) true) st'
                    hInv_c hlen' (by rw [hco, hF_pre.collect_on]; exact hcol)
                    (by rw [hrl, hF_pre.replay_len]; omega) hw_dfs' hdfs_c)
                hsb_ok
              exact hF_post.wordInOut hw_post

/-! ## 6. Goal 4: `start`, `run_prefix`, `collect_prefixes`, and `rust_contains_L42_conditional` -/

/-- `run_prefix_loop` copies `pre[0..pre.len)` into `replay`. -/
theorem run_prefix_loop_spec (pre : Slice Std.I32) (v0 : alloc.vec.Vec Std.I32) (hv0 : v0.val = [])
    {v1 : alloc.vec.Vec Std.I32}
    (hok : u2rs.search.Search.run_prefix_loop v0 pre 0#usize = ok v1) :
    v1.val = pre.val := by
  unfold u2rs.search.Search.run_prefix_loop at hok
  refine loop_ok_inv
    (fun p => u2rs.search.Search.run_prefix_loop.body pre p.1 p.2)
    (fun p => p.2.val ≤ pre.val.length ∧ p.1.val = pre.val.take p.2.val)
    (fun r => r.val = pre.val)
    ?_ (v0, 0#usize) v1 ⟨by simp, by simp [hv0]⟩ hok
  rintro ⟨v, i⟩ cf ⟨hle, htake⟩ hbody
  unfold u2rs.search.Search.run_prefix_loop.body at hbody
  by_cases hilt : i < Slice.len pre
  · simp only [hilt, ite_true] at hbody
    have hilt' : i.val < pre.val.length := by scalar_tac
    obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
    obtain ⟨v', hv', hbody⟩ := bind_eq_ok hbody
    obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
    simp only [ok.injEq] at hbody; subst hbody
    have hi2e : i2 = pre.val[i.val]'hilt' := by
      have hs : Slice.index_usize pre i ⦃ y => y = pre.val[i.val]'hilt' ⦄ := by
        step; all_goals (first | assumption | (simp; omega) | omega)
      have h' := ok_of_spec hs hi2
      exact h'
    have hv'e : v'.val = v.val ++ [i2] := push_ok_val hv'
    have hi3v : i3.val = i.val + 1 := by
      have hs : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄ := by
        step; all_goals (first | assumption | (simp; omega) | omega)
      have h' := ok_of_spec hs hi3
      exact h'
    dsimp only at hle htake ⊢
    refine ⟨by omega, ?_⟩
    rw [hv'e, htake, hi2e, hi3v, List.take_succ, List.getElem?_eq_getElem hilt']
    simp
  · simp only [hilt, ite_false, ok.injEq] at hbody; subst hbody
    dsimp only at hle htake ⊢
    have hieq : i.val = pre.val.length := by scalar_tac
    rw [htake, hieq, List.take_length]

/-- Top-level unsplit containment theorem: running Rust's `dfs` from the started root state
(with `collect_on = false`, `replay_len = 0`) emits every word of `L42.searchPart cfg`. -/
theorem rust_dfs_contains_L42_conditional (cfg : L42.Cfg) (s_init s_start s_final : Srch)
    (w : List Nat) (hw : w ∈ (L42.searchPart cfg).out)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv)
    (hstart : u2rs.search.Search.start s_init = ok s_start)
    (hinit_inv : NodeInv s_start ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
      ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩)
    (hstart_flags : s_start.collect_on = false ∧ s_start.replay_len.val = 0)
    (hdfs : u2rs.search.Search.dfs s_start = ok s_final) :
    wordInOut w s_final := by
  have hno4_head : w.head? ≠ some 4 := L42.TreeL42.searchPart_no4 cfg w hw
  have hno4 : w.headD 0 ≠ 4 := by
    cases hw_c : w with
    | nil => simp
    | cons a rest =>
      rw [hw_c] at hno4_head
      simpa using hno4_head
  exact dfs_contains_L42 cfg w hno4 NodeInv hRef cfg.N s_start s_final
    ((_root_.Array.replicate L42.NS false).set! L42.ORG true)
    ⟨0, 0, [L42.ORG], [], [L42.ORG], [], ⟨0, 0, 0⟩, [], 0⟩
    hinit_inv (by simp) hstart_flags.1 (by omega) hw hdfs

/-- Partitioned Rust search output (union over all parts `r < M`, matching `src/driver.rs` `run`):
`rustOut s_init split M` is the set of encoded words emitted by `run_prefix` over all task prefixes
collected by `collect_prefixes s_init split` (each task index `t` belongs to part `r = t % M`). -/
def rustOut (s_init : Srch) (split : Std.I32) (M : Nat) (wb : List Std.U8) : Prop :=
  ∃ s_col tasks,
    u2rs.search.Search.collect_prefixes s_init split = ok s_col ∧
    tasks = s_col.collected.val ∧
    ∃ r < M, ∃ t < tasks.length, t % M = r ∧
      ∃ s_run, u2rs.search.Search.run_prefix s_init (alloc.vec.Vec.deref (tasks[t]!)) = ok s_run ∧
        ∃ v ∈ s_run.out.val, v.val = wb

/-- Replay/partition bridge hypothesis (matching `driver.rs` `collect_prefixes` + `run_prefix`):
for a word `w` found in L42, `collect_prefixes` collects its depth-`split` Rust task prefix `pre`
at some index `t`, and replaying `pre` via `run_prefix` reaches the depth-`split` node `(s_pre, occ_pre, st_pre)`
with `NodeInv` and `w` in `L42.dfs` from that node. -/
structure PartitionBridge (cfg : L42.Cfg) (s_init : Srch) (split : Std.I32) (w : List Nat)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop) : Prop where
  collected : ∃ s_col,
    u2rs.search.Search.collect_prefixes s_init split = ok s_col ∧
    ∃ t < s_col.collected.val.length,
      ∃ s_run s_pre s_sub occ_pre st_pre f_rem,
        u2rs.search.Search.run_prefix s_init (alloc.vec.Vec.deref (s_col.collected.val[t]!)) = ok s_run ∧
        NodeInv s_pre occ_pre st_pre ∧
        st_pre.H + st_pre.T + f_rem = cfg.N ∧
        s_pre.collect_on = false ∧
        s_pre.replay_len.val ≤ (st_pre.H + st_pre.T : Int) ∧
        w ∈ (L42.dfs cfg f_rem occ_pre st_pre L42.TreeL42.emptyAcc).2.out ∧
        u2rs.search.Search.dfs s_pre = ok s_sub ∧
        (∀ v ∈ s_sub.out.val, v ∈ s_run.out.val)

/-- CONDITIONAL form of Goal 4: containment over all parts `r < M` (`PROOF_PLAN.md` Target) GIVEN the
unproved bundles `RefinementHyps` (which contains `SearchStepHyps`) and `PartitionBridge`. Neither is
proved satisfiable, so this is not a proof that the Rust search outputs the L42 words.

    w ∈ (L42.searchPart cfg).out  →  encodeWord w ∈ rustOut s_init split M

-/
theorem rust_contains_L42_conditional (cfg : L42.Cfg) (s_init : Srch) (split : Std.I32) (M : Nat)
    (hM : 0 < M) (w : List Nat) (hw : w ∈ (L42.searchPart cfg).out)
    (NodeInv : Srch → _root_.Array Bool → L42.St → Prop)
    (hRef : RefinementHyps cfg w NodeInv)
    (hPart : PartitionBridge cfg s_init split w NodeInv) :
    rustOut s_init split M (encodeWord w) := by
  have hno4_head : w.head? ≠ some 4 := L42.TreeL42.searchPart_no4 cfg w hw
  have hno4 : w.headD 0 ≠ 4 := by
    cases hw_c : w with
    | nil => simp
    | cons a rest =>
      rw [hw_c] at hno4_head
      simpa using hno4_head
  obtain ⟨s_col, hcol, t, ht, s_run, s_pre, s_sub, occ_pre, st_pre, f_rem,
    hrun, hInv_pre, hlen_pre, hcol_f, hrep_le, hw_sub, hdfs_sub, hout_sub⟩ := hPart.collected
  obtain ⟨v, hv_in, hv_eq⟩ :=
    dfs_contains_L42 cfg w hno4 NodeInv hRef f_rem s_pre s_sub occ_pre st_pre
      hInv_pre hlen_pre hcol_f hrep_le hw_sub hdfs_sub
  exact ⟨s_col, s_col.collected.val, hcol, rfl, t % M, Nat.mod_lt t hM, t, ht, rfl,
    s_run, hrun, v, hout_sub v hv_in, hv_eq⟩

end U2rs.Main
