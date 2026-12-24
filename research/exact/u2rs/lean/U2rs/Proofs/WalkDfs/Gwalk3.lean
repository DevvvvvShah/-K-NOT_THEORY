import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap
import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.WalkDfs.Sound

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.WalkDfs

/-- `h : (.. let/match/if that computes to) ok a = ok b`: inject up to defeq, then substitute. -/
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
/-- discharge what `step` leaves open -/
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 5. Goals 3 & 4: `CinfClean` restoration (`gwalk3_loop`), `Gwalk3Frame`, and `gwalk3_not_dead` -/

/-- `CinfClean s`: low 7 scratch bits of every `cinf` entry are 0, and every `cobl` entry is 0. -/
def CinfClean (s : Srch) : Prop :=
  (∀ p < s.cinf.val.length, ((s.cinf.val[p]!).val &&& 127) = 0) ∧
  (∀ p < s.cobl.val.length, s.cobl.val[p]! = 0#u16)

/-- `CinfTracked cinf0 cobl0 s`: `cinf` is `cinf0`, and every modified `cobl` entry is listed in
`s.gw.w_cl[0..w_ncl)`. -/
def CinfTracked (cinf0 : alloc.vec.Vec Std.U8) (cobl0 : alloc.vec.Vec Std.U16) (s : Srch) : Prop :=
  s.cinf = cinf0 ∧
  s.cobl.val.length = cobl0.val.length ∧
  s.gw.w_ncl.val ≤ 64 ∧
  (∀ t < s.gw.w_ncl.val, 0 ≤ (s.gw.w_cl.val[t]!).val ∧ (s.gw.w_cl.val[t]!).val.toNat < cinf0.val.length ∧
    (s.gw.w_cl.val[t]!).val.toNat < cobl0.val.length) ∧
  (∀ p < cobl0.val.length, s.cobl.val[p]! ≠ cobl0.val[p]! →
    ∃ t < s.gw.w_ncl.val, (s.gw.w_cl.val[t]!).val = (p : Int))

/-- Frame of `gwalk3`: changes ONLY `gw` and `st` (every other field, INCLUDING `cinf` and `cobl` after
restoration, is identical to the input state). -/
def Gwalk3Frame (s s' : Srch) : Prop :=
  s' = { s with st := s'.st, gw := s'.gw }

theorem Gwalk3Frame.refl (s : Srch) : Gwalk3Frame s s := rfl

theorem Gwalk3Frame.trans {s1 s2 s3 : Srch} (h12 : Gwalk3Frame s1 s2) (h23 : Gwalk3Frame s2 s3) :
    Gwalk3Frame s1 s3 := by
  unfold Gwalk3Frame at *; rw [h23, h12]

/-- Frame of `gwalk3_body` before the cleanup loop: changes ONLY `cinf`, `cobl`, `st`, and `gw`. -/
def Gwalk3BodyFrame (s s' : Srch) : Prop :=
  s' = { s with cinf := s'.cinf, cobl := s'.cobl, st := s'.st, gw := s'.gw }

theorem Gwalk3BodyFrame.refl (s : Srch) : Gwalk3BodyFrame s s := rfl

theorem Gwalk3BodyFrame.trans {s1 s2 s3 : Srch}
    (h12 : Gwalk3BodyFrame s1 s2) (h23 : Gwalk3BodyFrame s2 s3) : Gwalk3BodyFrame s1 s3 := by
  unfold Gwalk3BodyFrame at *; rw [h23, h12]

/-- Cleanup loop `gwalk3_loop`: clears `cinf`'s low 7 bits and `cobl` at every cell in `w_cl[0..w_ncl)`,
restoring `cinf0` and `cobl0` without modifying any other field. -/
theorem gwalk3_loop_spec (cinf0 : alloc.vec.Vec Std.U8) (cobl0 : alloc.vec.Vec Std.U16) (s1 : Srch)
    (hclean0 : ∀ p < cinf0.val.length, ((cinf0.val[p]!).val &&& 127) = 0)
    (hcobl0 : ∀ p < cobl0.val.length, cobl0.val[p]! = 0#u16)
    (htrack : CinfTracked cinf0 cobl0 s1)
    {res} (hok : u2rs.gw3.Search.gwalk3_loop s1 0#usize = ok res) :
    res = packNoNcl { s1 with cinf := cinf0, cobl := cobl0 } := by
  obtain ⟨hcinf1, hlen0, hncl64, hcl_rng, hrec0⟩ := htrack
  unfold u2rs.gw3.Search.gwalk3_loop at hok
  refine loop_ok_inv
    _
    (fun p =>
      let sc := p.1; let i := p.2
      i.val ≤ s1.gw.w_ncl.val ∧ sc = { s1 with cobl := sc.cobl } ∧
      sc.cobl.val.length = cobl0.val.length ∧
      (∀ p < cobl0.val.length, sc.cobl.val[p]! ≠ cobl0.val[p]! →
        ∃ t, i.val ≤ t ∧ t < s1.gw.w_ncl.val ∧ (s1.gw.w_cl.val[t]!).val = (p : Int)))
    (fun r => r = packNoNcl { s1 with cinf := cinf0, cobl := cobl0 })
    ?_ (s1, 0#usize) res
    ⟨Nat.zero_le _, rfl, hlen0, fun p hp hne => let ⟨t, ht, htp⟩ := hrec0 p hp hne; ⟨t, Nat.zero_le _, ht, htp⟩⟩ hok
  rintro ⟨sc, i⟩ cf ⟨hile, hsc_eq, hlen, hrem⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.gwalk3_loop.body at hbody
  have hsc_cinf : sc.cinf = cinf0 := by rw [hsc_eq]; exact hcinf1
  by_cases hilt : i < sc.gw.w_ncl
  · simp only [hilt, ite_true] at hbody
    have hw : sc.gw = s1.gw := by rw [hsc_eq]
    have hilt' : i.val < s1.gw.w_ncl.val := by rw [← hw]; exact hilt
    obtain ⟨c_i32, hc_i32, hbody⟩ := bind_eq_ok hbody
    try simp only [lift, bind_ok] at hbody
    obtain ⟨⟨b8, fb⟩, hfb, hbody⟩ := bind_eq_ok hbody
    obtain ⟨⟨b16, fb1⟩, hfb1, hbody⟩ := bind_eq_ok hbody
    obtain ⟨i4, hi4, hbody⟩ := bind_eq_ok hbody
    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
    have hc_eq : c_i32 = s1.gw.w_cl.val[i.val]! := by
      have hs : Array.index_usize sc.gw.w_cl i ⦃ y => y = sc.gw.w_cl.val[i.val]'(by simp; omega) ⦄ := by (step <;> first | assumption | omega | scalar_tac | (simp; omega) | simp_all)
      rw [ok_of_spec hs hc_i32, ← gb _ _ (by simp; omega), hsc_eq]
    have hcr := hcl_rng i.val hilt'
    rw [← hc_eq] at hcr
    have hcu_v : (IScalar.hcast UScalarTy.Usize c_i32).val = c_i32.val.toNat := i32_hcast_usize_val c_i32 hcr.1
    have hfb_spec : fb (b8 &&& 128#u8) = sc.cinf := by
      have hcl : (IScalar.hcast UScalarTy.Usize c_i32).val < sc.cinf.val.length := by
        rw [hsc_cinf]; omega
      have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
          (IScalar.hcast .Usize c_i32)
          ⦃ p => p.1 = sc.cinf.val[(IScalar.hcast .Usize c_i32).val]'hcl ∧
                 p.2 (p.1 &&& 128#u8) = sc.cinf.set (IScalar.hcast .Usize c_i32) (p.1 &&& 128#u8) ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hcl | omega | exact ⟨p_post, by rw [p_post1]⟩)
      obtain ⟨h1, h2⟩ := (ok_of_spec hs hfb :)
      dsimp only at h1 h2
      have hb8 : b8 = sc.cinf.val[c_i32.val.toNat]! := by rw [h1, ← gb _ _ hcl, hcu_v]
      have hand : b8 &&& 128#u8 = b8 := by
        have := u8_clear_low7_eq (b0 := b8) (b := b8)
          (by rw [hb8, hsc_cinf]; exact hclean0 _ hcr.2.1) rfl
        exact this
      apply alloc.vec.Vec.ext
      apply list_ext_bang (by rw [h2, alloc.vec.Vec.set_val_eq, List.length_set])
      intro p hp
      rw [h2, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ hcl, hcu_v, hand]
      split
      · rename_i hpc; rw [hpc, hb8]
      · rfl
    have hfb1_spec : fb1 0#u16 = sc.cobl.set (IScalar.hcast .Usize c_i32) 0#u16 := by
      have hcl : (IScalar.hcast UScalarTy.Usize c_i32).val < sc.cobl.val.length := by omega
      have hs : alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice Std.U16) sc.cobl
          (IScalar.hcast .Usize c_i32)
          ⦃ p => p.2 0#u16 = sc.cobl.set (IScalar.hcast .Usize c_i32) 0#u16 ⦄ := by
        step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals (first | exact hcl | omega | rw [p_post1])
      exact (ok_of_spec hs hfb1 :)
    have hi4v : i4.val = i.val + 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi4 :)
    have hget_new : ∀ p, (fb1 0#u16).val[p]! =
        if p = c_i32.val.toNat then 0#u16 else sc.cobl.val[p]! := by
      intro p
      rw [hfb1_spec, alloc.vec.Vec.set_val_eq, gsetv _ _ _ _ (by omega), hcu_v]
    try dsimp only
    refine ⟨by omega, ?_, by (try dsimp only); rw [hfb1_spec, alloc.vec.Vec.set_val_eq, List.length_set, hlen],
      fun p hp hne => ?_⟩
    · try dsimp only
      rw [hfb_spec, hsc_cinf, ← hcinf1, hsc_eq]
    · try dsimp only at hne
      rw [hget_new] at hne
      by_cases hpc : p = c_i32.val.toNat
      · rw [if_pos hpc, hcobl0 p hp] at hne; exact absurd rfl hne
      · rw [if_neg hpc] at hne
        obtain ⟨t, ht1, ht2, htp⟩ := hrem p hp hne
        have hti : t ≠ i.val := by intro he; subst he; rw [← hc_eq] at htp; omega
        exact ⟨t, by omega, ht2, htp⟩
  · simp only [hilt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hieq : i.val = s1.gw.w_ncl.val := by
      have hw : sc.gw = s1.gw := by rw [hsc_eq]
      rw [hw] at hilt
      have : ¬ i.val < s1.gw.w_ncl.val := hilt
      omega
    have hcobl_eq : sc.cobl = cobl0 := by
      apply alloc.vec.Vec.ext
      apply list_ext_bang hlen
      intro p hp
      by_contra hne
      obtain ⟨t, ht1, ht2, _⟩ := hrem p (by omega) hne
      omega
    have hsc_fin : sc = { s1 with cinf := cinf0, cobl := cobl0 } := by
      rw [hsc_eq, hcobl_eq, ← hcinf1]
    rw [hsc_fin]; rfl

/-! The values that `gwalk3_body` really builds. The stage facts below speak only of these: a statement
for every state with the same `Gwalk3BodyFrame` is false (`gw_finish` answers "dead" for suitable `gw`). -/

/-- The memo tables `ghh`, `gct` at the start of `gwalk3_body` (allocated on the first call). -/
def ghInit (s0 : Srch) : Result (alloc.vec.Vec Std.U64 × alloc.vec.Vec u2rs.search.XE) := do
  let b ← alloc.vec.Vec.is_empty s0.gw.ghh
  if b
  then
    do
    let i ← u2rs.cfg.GHC
    let i1 ← i >>> 1#i32
    let v2 ← alloc.vec.from_elem_global core.clone.CloneU64 0#u64 i1
    let v3 ← alloc.vec.from_elem_global u2rs.search.XE.Insts.CoreCloneClone
        { ep := 0#u32, key := 0#u64, dm := 0#u32 } i
    ok (v2, v3)
  else ok (s0.gw.ghh, s0.gw.gct)

/-- The state after the prologue of `gwalk3_body` (tables set up, call counted). -/
def Base (s0 sb : Srch) : Prop :=
  ∃ v v1 i, ghInit s0 = ok (v, v1) ∧ s0.st.w3calls + 1#u64 = ok i ∧
    sb = { s0 with st := { s0.st with w3calls := i }, gw := { s0.gw with ghh := v, gct := v1 } }

/-- The states that reach `gw_collect`: directly, or after the candidate witness was rejected. -/
def PipeEntry (s0 : Srch) (r1 : Std.I32) (li nn : Std.Usize) (s_in : Srch) : Prop :=
  Base s0 s_in ∨ ∃ sb, Base s0 sb ∧
    u2rs.gw3.Search.wit_genuine sb s0.gw.cand_row s0.gw.cand_off s0.gw.cand_len r1 li nn = ok (false, s_in)

/-- The state handed to `gw_entries`, computed from the output of `gw_dominate` as in `gwalk3_body`. -/
def prep (s2 : Srch) (r1 : Std.I32) (kk : Std.Usize) : Result Srch := do
  let i2 ← s2.gw.gh_ep + 1#u32
  let i3 ← lift (i2 &&& 16777215#u32)
  let (i4, v2) ←
    if i3 = 0#u32 then do
      let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut s2.gw.ghh)
      let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
      let i5 ← i2 + 1#u32
      ok (i5, deref_mut_back s1)
    else ok (i2, s2.gw.ghh)
  let i5 ← 1#u32 <<< kk
  let i6 ← i5 - 1#u32
  let i7 ← u2rs.cfg.cx s2.tl
  let i8 ← u2rs.cfg.cy s2.tl
  let i9 ← u2rs.cfg.cz s2.tl
  ok { s2 with gw := { s2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }

/-- `s` is the state `gwalk3_body` gives to `gw_entries`, with `gw_collect`'s results `m`, `raypend`. -/
def AtEntries (s0 : Srch) (r1 : Std.I32) (li nn m : Std.Usize) (raypend : Bool) (kk : Std.Usize)
    (s : Srch) : Prop :=
  ∃ s_in status k s1 s2, PipeEntry s0 r1 li nn s_in ∧
    u2rs.gw3.Search.gw_collect s_in r1 li nn = ok ((status, m, k, raypend), s1) ∧ status ≠ 1#i32 ∧
    u2rs.gw3.Search.gw_dominate s1 k = ok (kk, s2) ∧ prep s2 r1 kk = ok s

/-- ASSUMED stage facts (D1 `WalkGap`, D3a `WalkTablesPrep`, D3b `WalkTables`, `w3_dfsc_root_not_zero`),
for the calls that `gwalk3_body s0` actually makes. Not proved, and not proved satisfiable. Note that
`entries.1` and `finish.1` are the substance of the claim "this node is not dead". -/
structure Gwalk3PipelineHyps (s0 : Srch) (r1 : Std.I32) (li nn : Std.Usize) : Prop where
  wit_frame : ∀ sb b s2, Base s0 sb →
    u2rs.gw3.Search.wit_genuine sb s0.gw.cand_row s0.gw.cand_off s0.gw.cand_len r1 li nn = ok (b, s2) →
    Gwalk3BodyFrame sb s2 ∧ s2.cinf = sb.cinf ∧ s2.cobl = sb.cobl ∧ s2.gw.w_ncl = sb.gw.w_ncl
  copy_frame : ∀ sb s1 i3 tt s2, Base s0 sb →
    u2rs.gw3.Search.wit_genuine sb s0.gw.cand_row s0.gw.cand_off s0.gw.cand_len r1 li nn = ok (true, s1) →
    u2rs.gw3.Search.copy_walk_from_cand { s1 with st := { s1.st with w3wit2 := i3 } } tt = ok s2 →
    Gwalk3BodyFrame { s1 with st := { s1.st with w3wit2 := i3 } } s2 ∧ s2.cinf = s1.cinf ∧ s2.cobl = s1.cobl ∧ s2.gw.w_ncl = s1.gw.w_ncl
  collect : ∀ s_in status m k ray s2, PipeEntry s0 r1 li nn s_in →
    u2rs.gw3.Search.gw_collect s_in r1 li nn = ok ((status, m, k, ray), s2) →
    status ≠ 2#i32 ∧ Gwalk3BodyFrame s_in s2 ∧ s2.cinf = s_in.cinf ∧ s2.cobl = s_in.cobl ∧ s2.gw.w_ncl = s_in.gw.w_ncl
  dominate : ∀ s_in status m k ray s1 kk s2, PipeEntry s0 r1 li nn s_in →
    u2rs.gw3.Search.gw_collect s_in r1 li nn = ok ((status, m, k, ray), s1) → status ≠ 1#i32 →
    u2rs.gw3.Search.gw_dominate s1 k = ok (kk, s2) →
    Gwalk3BodyFrame s1 s2 ∧ s2.cinf = s1.cinf ∧ s2.cobl = s1.cobl
  entries : ∀ m ray kk s b s3, AtEntries s0 r1 li nn m ray kk s →
    u2rs.gw3.Search.gw_entries s = ok (b, s3) →
    b = false ∧ Gwalk3BodyFrame s s3 ∧ s3.cinf = s.cinf ∧ s3.cobl = s.cobl ∧ s3.gw.w_ncl = 0#usize
  sites : ∀ m ray kk s s3 used s4, AtEntries s0 r1 li nn m ray kk s →
    u2rs.gw3.Search.gw_entries s = ok (false, s3) →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 →
    Gwalk3BodyFrame s3 s4 ∧ CinfTracked s0.cinf s0.cobl s4
  finish : ∀ m ray kk s s3 used s4 tt b s5, AtEntries s0 r1 li nn m ray kk s →
    u2rs.gw3.Search.gw_entries s = ok (false, s3) →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 →
    u2rs.gw3.Search.gw_finish s4 r1 tt kk ray = ok (b, s5) →
    b = false ∧ Gwalk3BodyFrame s4 s5 ∧ CinfTracked s0.cinf s0.cobl s5

theorem Base.frame {s0 sb : Srch} (h : Base s0 sb) :
    Gwalk3BodyFrame s0 sb ∧ sb.cinf = s0.cinf ∧ sb.cobl = s0.cobl ∧ sb.gw.w_ncl = s0.gw.w_ncl := by
  obtain ⟨v, v1, i, -, -, rfl⟩ := h
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Shared pipeline after the `wit_genuine` check in all 4 branches of `gwalk3_body`. -/
theorem gwalk3_pipeline_spec (s0 s_in : Srch) (r1 : Std.I32) (li nn tt : Std.Usize)
    (used_loop : Array Std.U64 224#usize → Std.Usize → Std.U64 → Std.Usize → Result Std.U64)
    (hHyps : Gwalk3PipelineHyps s0 r1 li nn)
    (hF_in : Gwalk3BodyFrame s0 s_in) (hcinf_in : s_in.cinf = s0.cinf) (hcobl_in : s_in.cobl = s0.cobl)
    (hncl_in : s_in.gw.w_ncl = 0#usize) (hE : PipeEntry s0 r1 li nn s_in)
    {dead : Bool} {s_out : Srch}
    (hok : (do
      let ((status, m, k, raypend), self1) ← u2rs.gw3.Search.gw_collect s_in r1 li nn
      if status = 1#i32 then ok (false, self1)
      else if status = 2#i32 then ok (true, self1)
      else
        let (kk, self2) ← u2rs.gw3.Search.gw_dominate self1 k
        let i2 ← self2.gw.gh_ep + 1#u32
        let i3 ← lift (i2 &&& 16777215#u32)
        let (i4, v2) ←
          if i3 = 0#u32 then do
            let (s, deref_mut_back) ← lift (alloc.vec.Vec.deref_mut self2.gw.ghh)
            let s1 ← core.slice.Slice.fill core.clone.CloneU64 s 0#u64
            let i5 ← i2 + 1#u32
            ok (i5, deref_mut_back s1)
          else ok (i2, self2.gw.ghh)
        let i5 ← 1#u32 <<< kk
        let i6 ← i5 - 1#u32
        let i7 ← u2rs.cfg.cx self2.tl
        let i8 ← u2rs.cfg.cy self2.tl
        let i9 ← u2rs.cfg.cz self2.tl
        let used ← used_loop self2.gw.keep kk 0#u64 0#usize
        let (b1, self3) ← u2rs.gw3.Search.gw_entries
          { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
        if b1 then ok (true, self3)
        else
          let self4 ← u2rs.gw3.Search.gw_sites self3 m kk used
          u2rs.gw3.Search.gw_finish self4 r1 tt kk raypend) = ok (dead, s_out)) :
    dead = false ∧ Gwalk3BodyFrame s0 s_out ∧ CinfTracked s0.cinf s0.cobl s_out := by
  obtain ⟨⟨⟨status, m, k, raypend⟩, self1⟩, hcol, hok⟩ := bind_eq_ok hok
  obtain ⟨hne2, hF1, hc1, hb1, hncl1⟩ := hHyps.collect s_in status m k raypend self1 hE hcol
  have hb01 : self1.cobl = s0.cobl := hb1.trans hcobl_in
  have hF01 := hF_in.trans hF1
  have hc01 : self1.cinf = s0.cinf := hc1.trans hcinf_in
  by_cases hs1 : status = 1#i32
  · change (if status = 1#i32 then _ else _) = _ at hok
    simp only [hs1, ite_true] at hok
    replace hok := Aeneas.Std.Result.ok_injective hok
    rw [Prod.mk.injEq] at hok
    obtain ⟨rfl, rfl⟩ := hok
    refine ⟨rfl, hF01, ?_⟩
    dsimp only [CinfTracked]
    rw [hc01, hb01, hncl1, hncl_in]
    exact ⟨rfl, rfl, by simp, fun _ h => by simp at h, fun _ _ h => absurd rfl h⟩
  · change (if status = 1#i32 then _ else _) = _ at hok
    simp only [hs1, ite_false, hne2] at hok
    obtain ⟨⟨kk, self2⟩, hdom, hok⟩ := bind_eq_ok hok
    obtain ⟨hF2, hc2, hb2⟩ := hHyps.dominate s_in status m k raypend self1 kk self2 hE hcol hs1 hdom
    have hF02 := hF01.trans hF2
    have hc02 : self2.cinf = s0.cinf := hc2.trans hc01
    obtain ⟨i2, h2, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    obtain ⟨⟨i4, v2⟩, h4, hok⟩ := bind_eq_ok hok
    obtain ⟨i5, h5, hok⟩ := bind_eq_ok hok
    obtain ⟨i6, h6, hok⟩ := bind_eq_ok hok
    obtain ⟨i7, h7, hok⟩ := bind_eq_ok hok
    obtain ⟨i8, h8, hok⟩ := bind_eq_ok hok
    obtain ⟨i9, h9, hok⟩ := bind_eq_ok hok
    obtain ⟨used, _, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨b1, self3⟩, hent, hok⟩ := bind_eq_ok hok
    let self2' : Srch := { self2 with gw := { self2.gw with gh_ep := i4, ghh := v2, w_k := kk, w_r := r1, w_tx := i7, w_ty := i8, w_tz := i9, w_full := i6, w_ncl := 0#usize } }
    have hF02' : Gwalk3BodyFrame s0 self2' := hF02.trans (show Gwalk3BodyFrame self2 self2' from rfl)
    have hprep : prep self2 r1 kk = ok self2' := by
      unfold prep
      simp only [h2, lift, bind_ok, h4, h5, h6, h7, h8, h9]
      rfl
    have hAt : AtEntries s0 r1 li nn m raypend kk self2' :=
      ⟨s_in, status, k, self1, self2, hE, hcol, hs1, hdom, hprep⟩
    obtain ⟨hb1_f, hF3, hc3, hb3, hncl3⟩ := hHyps.entries m raypend kk self2' b1 self3 hAt hent
    subst hb1_f
    try simp only [Bool.false_eq_true, ite_false] at hok
    obtain ⟨self4, hsites, hok⟩ := bind_eq_ok hok
    have hF03 := hF02'.trans hF3
    obtain ⟨hF4, htr4⟩ := hHyps.sites m raypend kk self2' self3 used self4 hAt hent hsites
    obtain ⟨hd_f, hF5, htr5⟩ :=
      hHyps.finish m raypend kk self2' self3 used self4 tt dead s_out hAt hent hsites hok
    exact ⟨hd_f, (hF03.trans hF4).trans hF5, htr5⟩

theorem gwalk3_body_not_dead (s : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hncl0 : s.gw.w_ncl = 0#usize)
    (hHyps : Gwalk3PipelineHyps s r1 li nn)
    {dead : Bool} {s1 : Srch}
    (hok : u2rs.gw3.Search.gwalk3_body s r1 li nn = ok (dead, s1)) :
    dead = false ∧ Gwalk3BodyFrame s s1 ∧ CinfTracked s.cinf s.cobl s1 := by
  unfold u2rs.gw3.Search.gwalk3_body at hok
  obtain ⟨b0, hb0, hok⟩ := bind_eq_ok hok
  obtain ⟨⟨v, v1⟩, hv, hok⟩ := bind_eq_ok hok
  obtain ⟨i, hi, hok⟩ := bind_eq_ok hok
  obtain ⟨i1, _, hok⟩ := bind_eq_ok hok
  try simp only [lift, bind_ok] at hok
  let s_base : Srch := { s with st := { s.st with w3calls := i }, gw := { s.gw with ghh := v, gct := v1 } }
  have hF_base : Gwalk3BodyFrame s s_base := rfl
  have hB : Base s s_base := by
    refine ⟨v, v1, i, ?_, hi, rfl⟩
    unfold ghInit
    rw [hb0, bind_ok]
    exact hv
  by_cases hw3 : s.c.w3inc >= 2#i32
  · simp only [hw3, ite_true] at hok
    by_cases haot : s.c.aot = true
    · simp only [haot, ite_true, lift, bind_ok] at hok
      by_cases hct : s.gw.cand_t = UScalar.hcast .I32 (IScalar.hcast .Usize i1)
      · simp only [if_pos hct] at hok
        obtain ⟨⟨b1, self1⟩, hwit, hok⟩ := bind_eq_ok hok
        obtain ⟨hFw, hcw', hbw', hnclw⟩ := hHyps.wit_frame s_base b1 self1 hB hwit
        have hcw : self1.cinf = s.cinf := hcw'
        have hbw : self1.cobl = s.cobl := hbw'
        change (if b1 = true then _ else _) = _ at hok
        cases b1 with
        | true =>
          try simp only [ite_true] at hok
          obtain ⟨i3, _, hok⟩ := bind_eq_ok hok
          obtain ⟨self2, hcp, hok⟩ := bind_eq_ok hok
          replace hok := Aeneas.Std.Result.ok_injective hok
          rw [Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          let self1' : Srch := { self1 with st := { self1.st with w3wit2 := i3 } }
          have hF1' : Gwalk3BodyFrame s self1' := (hF_base.trans hFw).trans (show Gwalk3BodyFrame self1 self1' from rfl)
          obtain ⟨hFcp, hccp, hbcp, hnclcp⟩ := hHyps.copy_frame s_base self1 i3 _ self2 hB hwit hcp
          refine ⟨rfl, (hF1'.trans hFcp).trans (show Gwalk3BodyFrame self2 _ from rfl), ?_⟩
          dsimp only [CinfTracked]
          rw [hccp, hbcp, hcw, hbw, hnclcp, hnclw, hncl0]
          exact ⟨rfl, rfl, by simp, fun _ h => by simp at h, fun _ _ h => absurd rfl h⟩
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at hok
          refine gwalk3_pipeline_spec s self1 r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop0
            hHyps (hF_base.trans hFw) hcw hbw (hnclw.trans hncl0) (Or.inr ⟨s_base, hB, hwit⟩) ?_
          simpa only [lift, bind_ok] using hok
      · simp only [if_neg hct] at hok
        refine gwalk3_pipeline_spec s s_base r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop1
          hHyps hF_base rfl rfl hncl0 (Or.inl hB) ?_
        simpa only [lift, bind_ok] using hok
    · simp only [haot, Bool.false_eq_true, ite_false] at hok
      refine gwalk3_pipeline_spec s s_base r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop2
        hHyps hF_base rfl rfl hncl0 (Or.inl hB) ?_
      simpa only [lift, bind_ok] using hok
  · simp only [hw3, Bool.false_eq_true, ite_false] at hok
    refine gwalk3_pipeline_spec s s_base r1 li nn (IScalar.hcast .Usize i1) u2rs.gw3.Search.gwalk3_body_loop3
      hHyps hF_base rfl rfl hncl0 (Or.inl hB) ?_
    simpa only [lift, bind_ok] using hok

/-- Goal 4 (`gwalk3_frame`): `gwalk3` restores `cinf` and `cobl` identically (hence
`CinfClean st'`), resets `w_ncl = 0`, and changes no field outside `gw` and `st`. -/
theorem gwalk3_frame (st : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hC : CinfClean st)
    (hbody : ∀ r s1, u2rs.gw3.Search.gwalk3_body st r1 li nn = ok (r, s1) →
      Gwalk3BodyFrame st s1 ∧ CinfTracked st.cinf st.cobl s1)
    {dead : Bool} {st' : Srch}
    (hok : u2rs.gw3.Search.gwalk3 st r1 li nn = ok (dead, st')) :
    Gwalk3Frame st st' ∧ st'.cinf = st.cinf ∧ CinfClean st' ∧ st'.gw.w_ncl = 0#usize := by
  unfold u2rs.gw3.Search.gwalk3 at hok
  obtain ⟨⟨r, s1⟩, hb, hok⟩ := bind_eq_ok hok
  obtain ⟨res, hl, hok⟩ := bind_eq_ok hok
  obtain ⟨hFb, htr⟩ := hbody r s1 hb
  have hpack := gwalk3_loop_spec st.cinf st.cobl s1 hC.1 hC.2 htr hl
  rw [hpack] at hok
  dsimp only [packNoNcl] at hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [Prod.mk.injEq] at hok
  obtain ⟨rfl, rfl⟩ := hok
  refine ⟨?_, rfl, ?_, rfl⟩
  · unfold Gwalk3Frame
    dsimp only
    rw [hFb]
  · exact hC

/-- Goal 3 (`gwalk3_not_dead`): Main Surface D theorem (`SPRINT.md`).
At any node `(s, occ)` of a `Survive` word `w` (`w.length ≤ L42.maxN`), whenever Rust's `gwalk3` returns
`ok (dead, st')`, it never declares the node dead (`dead = false`), restores `CinfClean`
(`st'.cinf = st.cinf`), and changes only `gw` and `st` (`Gwalk3Frame st st'`). -/
theorem gwalk3_not_dead {w : List Nat} {occ : _root_.Array Bool} {s : L42.St} {st st' : Srch}
    {r1 : Std.I32} {li nn : Std.Usize} {dead : Bool}
    (hS : Lean42.Spec.Survive w) (hN : w.length ≤ maxN%) (hG : L42.SP.Good w occ s)
    (hR : Rel st occ s w.length)
    (hC : CinfClean st)
    (hW : st.c.walk_hi.val ≤ maxWalkHi%)
    (hr : r1.val = (w.length - s.H - s.T : Int))
    (hncl0 : st.gw.w_ncl = 0#usize)
    (hHyps : Gwalk3PipelineHyps st r1 li nn)
    (h : u2rs.gw3.Search.gwalk3 st r1 li nn = ok (dead, st')) :
    dead = false ∧ Gwalk3Frame st st' ∧ st'.cinf = st.cinf ∧ CinfClean st' := by
  unfold u2rs.gw3.Search.gwalk3 at h
  obtain ⟨⟨r, s1⟩, hb, h⟩ := bind_eq_ok h
  obtain ⟨res, hl, h⟩ := bind_eq_ok h
  obtain ⟨hr_f, hFb, htr⟩ := gwalk3_body_not_dead st r1 li nn hncl0 hHyps hb
  have hpack := gwalk3_loop_spec st.cinf st.cobl s1 hC.1 hC.2 htr hl
  rw [hpack] at h
  dsimp only [packNoNcl] at h
  replace h := Aeneas.Std.Result.ok_injective h
  rw [Prod.mk.injEq] at h
  obtain ⟨rfl, rfl⟩ := h
  refine ⟨hr_f, ?_, rfl, ?_⟩
  · unfold Gwalk3Frame; dsimp only; rw [hFb]
  · exact hC

end U2rs.WalkDfs
