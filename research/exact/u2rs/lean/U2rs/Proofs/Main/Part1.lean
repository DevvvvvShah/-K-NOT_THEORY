import U2rs.Proofs.Rel
import U2rs.Proofs.Push
import U2rs.Proofs.Child
import U2rs.Proofs.Leaf
import U2rs.Proofs.TreeL42

/-! Part 1 of 5 of `U2rs.Proofs.Main` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace Main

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

end Main
end U2rs
