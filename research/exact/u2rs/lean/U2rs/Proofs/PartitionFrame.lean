import U2rs.Proofs.Main

/-! # Frame facts for the split: what a subtree leaves of `code` and `collected`

`DfsRestore` does not mention `code` (the path letters) or `collected` (the task prefixes).  Here: every
`ok` run of `dfs` from depth `k` keeps `code[0..k)` and only appends to `collected`.  `step_push` and
`step_pop` are proved; for `closing` and `step_tests` this is assumed (`FrameHyps`); the prime helpers are
the identity because the campaign runs with `-prime` off. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Main

/-- ASSUMED: neither `closing` nor the tests between push and recursion write `collected` or `code`. -/
structure FrameHyps : Prop where
  closing_frame : ∀ s s', NodeOk s → s.c.prime = false → u2rs.search.Search.closing s = ok s' →
    s'.collected = s.collected ∧ s'.code = s.code
  tests_frame : ∀ s side d t r nx sv x s', s.c.prime = false →
    u2rs.search.Search.step_tests s side d t r nx sv = ok (x, s') →
    s'.collected = s.collected ∧ s'.code = s.code

theorem prime_in_off (s : Srch) (side d from_p r : Std.I32) (au : Std.Usize) (hp : s.c.prime = false)
    {pv s1} (h : u2rs.search.Search.step_prime_in s side d au from_p r = ok (pv, s1)) :
    pv.ok = true ∧ s1 = s := by
  unfold u2rs.search.Search.step_prime_in at h
  simp only [hp, Bool.false_eq_true, ite_false, ok.injEq, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  exact ⟨by rw [← h1], h2.symm⟩

theorem prime_out_off (s : Srch) (side : Std.I32) (au : Std.Usize) (sv : u2rs.search.PrimeSave)
    (hp : s.c.prime = false) {s'} (h : u2rs.search.Search.step_prime_out s side au sv = ok s') : s' = s := by
  unfold u2rs.search.Search.step_prime_out at h
  simp [hp] at h
  exact h.symm

theorem hcast_usize_nonneg (t : Std.I32) (h0 : 0 ≤ t.val) : (IScalar.hcast .Usize t).val = t.val.toNat := by
  have h1 : t.val < 2 ^ 31 := by scalar_tac
  simp only [IScalar.hcast, UScalar.val, BitVec.toNat_signExtend]
  have hm : t.bv.msb = false := by
    rw [BitVec.msb_eq_toInt]
    have : t.bv.toInt = t.val := rfl
    simp [this]; omega
  have hn : (t.bv.toNat : Int) = t.val := by
    have := BitVec.toInt_eq_msb_cond t.bv
    have e : t.bv.toInt = t.val := rfl
    rw [hm, e] at this; simpa using this.symm
  simp only [BitVec.toNat_setWidth, hm, Bool.false_eq_true, ite_false, Nat.add_zero]
  have : t.bv.toNat < 2 ^ System.Platform.numBits := by
    have : (2:Nat) ^ 32 ≤ 2 ^ System.Platform.numBits :=
      Nat.pow_le_pow_right (by omega) (by rcases System.Platform.numBits_eq with h | h <;> omega)
    omega
  show t.bv.toNat % 2 ^ System.Platform.numBits = t.val.toNat
  rw [Nat.mod_eq_of_lt this]; omega

/-- `step_push` writes the letter `d` at `code[t]` and nothing else of `code`, and does not touch `collected`. -/
theorem push_code (s : Srch) (side d t nx : Std.I32) (au : Std.Usize)
    {r : u2rs.search.StepSave × Srch}
    (h : u2rs.search.Search.step_push s side d t nx au = ok r) :
    r.2.code.val = s.code.val.set (IScalar.hcast .Usize t).val d ∧
      (IScalar.hcast .Usize t).val < s.code.val.length := by
  have key : ∀ a : Std.Array Std.I32 57#usize, Std.Array.update s.code (IScalar.hcast .Usize t) d = ok a →
      a.val = s.code.val.set (IScalar.hcast .Usize t).val d ∧
        (IScalar.hcast .Usize t).val < s.code.val.length := by
    intro a ha
    unfold Std.Array.update at ha
    split at ha
    · simp at ha
    · rename_i x hx
      simp only [ok.injEq] at ha; subst ha
      refine ⟨by simp [Std.Array.set_val_eq], ?_⟩
      exact (List.getElem?_eq_some_iff.mp hx).1
  unfold u2rs.search.Search.step_push at h
  obtain ⟨e, -, h⟩ := bind_eq_ok h
  obtain ⟨ofa, -, h⟩ := bind_eq_ok h
  obtain ⟨ola, -, h⟩ := bind_eq_ok h
  simp only [lift, bind_ok] at h
  repeat'
    first
      | (split at h)
      | (obtain ⟨_, hx, h⟩ := bind_eq_ok h
         try (have hcode := key _ hx))
  all_goals
    first
      | (simp only [ok.injEq] at h; subst h; exact hcode)
      | skip

/-- `collect_word` appends `code[0 .. t]` to `collected` and writes nothing else. -/
theorem collect_word_spec (s : Srch) (t : Std.I32) (ht : 0 ≤ t.val) {s'}
    (h : u2rs.search.Search.collect_word s t = ok s') :
    s'.code = s.code ∧ ∃ v, s'.collected.val = s.collected.val ++ [v] ∧
      v.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!) := by
  unfold u2rs.search.Search.collect_word at h
  obtain ⟨i, -, h⟩ := bind_eq_ok h
  obtain ⟨i1, -, h⟩ := bind_eq_ok h
  obtain ⟨⟨s1, v1⟩, hl, h⟩ := bind_eq_ok h
  obtain ⟨v2, hv2, h⟩ := bind_eq_ok h
  simp only [ok.injEq] at h
  have hloop : s1 = s ∧ v1.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!) := by
    unfold u2rs.search.Search.collect_word_loop at hl
    refine loop_ok_inv
      (fun p => u2rs.search.Search.collect_word_loop.body s t p.1 p.2)
      (fun p => 0 ≤ p.2.val ∧ p.2.val ≤ t.val + 1 ∧
        p.1.val = (List.range p.2.val.toNat).map (fun i => s.code.val[i]!))
      (fun r => r.1 = s ∧ r.2.val = (List.range (t.val.toNat + 1)).map (fun i => s.code.val[i]!))
      ?_ _ _ ⟨by simp, by simp; omega, by simp [alloc.vec.Vec.with_capacity]⟩ hl
    rintro ⟨v, i⟩ cf ⟨h0, h1, hv⟩ hb
    unfold u2rs.search.Search.collect_word_loop.body at hb
    split at hb
    · rename_i hle
      have hle' : i.val ≤ t.val := by scalar_tac
      simp only [lift, bind_ok] at hb
      obtain ⟨x, hx, hb⟩ := bind_eq_ok hb
      obtain ⟨v', hv', hb⟩ := bind_eq_ok hb
      obtain ⟨i3, hi3, hb⟩ := bind_eq_ok hb
      simp only [ok.injEq] at hb; subst hb
      have hi3v : i3.val = i.val + 1 := by
        have h := IScalar.add_equiv i 1#i32
        rw [hi3] at h
        exact h.2.1
      have hxv : x = s.code.val[i.val.toNat]! := by
        unfold Std.Array.index_usize at hx
        split at hx
        · simp at hx
        · rename_i y hy
          simp only [ok.injEq] at hx; subst hx
          have hu : (IScalar.hcast .Usize i).val = i.val.toNat := hcast_usize_nonneg i h0
          change s.code.val[(IScalar.hcast .Usize i).val]? = some y at hy
          rw [hu] at hy
          rw [List.getElem!_eq_getElem?_getD, hy]; rfl
      dsimp only at hv h0 h1 hle' hi3v ⊢
      refine ⟨by omega, by omega, ?_⟩
      rw [push_ok_val hv', hv, show i3.val.toNat = i.val.toNat + 1 by omega, List.range_succ,
        List.map_append, List.map_singleton, hxv]
    · rename_i hle
      have hgt : t.val < i.val := by scalar_tac
      simp only [ok.injEq] at hb; subst hb
      refine ⟨rfl, ?_⟩
      dsimp only at hv h1 ⊢
      rw [hv, show i.val.toNat = t.val.toNat + 1 by omega]
  obtain ⟨e1, e2⟩ := hloop
  subst h
  rw [e1] at hv2 ⊢
  exact ⟨rfl, v1, push_ok_val hv2, e2⟩

/-! ## The subtree frame -/

/-- `code[0..k)` is kept and `collected` is only appended to. -/
structure Keep (k : Nat) (s s' : Srch) : Prop where
  collected : s.collected.val <+: s'.collected.val
  code : ∀ i < k, s'.code.val[i]! = s.code.val[i]!

theorem Keep.of_eq {k : Nat} {s s' : Srch} (h1 : s'.collected = s.collected) (h2 : s'.code = s.code) :
    Keep k s s' := ⟨by rw [h1], fun _ _ => by rw [h2]⟩

theorem Keep.refl (k : Nat) (s : Srch) : Keep k s s := Keep.of_eq rfl rfl

theorem Keep.trans {k : Nat} {a b c : Srch} (h1 : Keep k a b) (h2 : Keep k b c) : Keep k a c :=
  ⟨h1.collected.trans h2.collected, fun i hi => (h2.code i hi).trans (h1.code i hi)⟩

/-- `step_body` with its recursive call abstracted (the generated text, `dfs` replaced by `dfsF`). -/
def bodyWith (dfsF : u2rs.search.Search → Result u2rs.search.Search)
  (self : u2rs.search.Search) (side : Std.I32) (d : Std.I32) (t : Std.I32)
  (r : Std.I32) :
  Result u2rs.search.Search
  := do
  let b ← u2rs.search.Search.step_prune self side d t r
  if b
  then
    let «from» ← u2rs.search.Search.step_from self side
    let i ← lift (IScalar.hcast .Usize d)
    let i1 ← Array.index_usize u2rs.cfg.DELTA i
    let nx ← «from» + i1
    let i2 ← d >>> 1#i32
    let au ← lift (IScalar.hcast .Usize i2)
    let (pv, self1) ← u2rs.search.Search.step_prime_in self side d au «from» r
    if pv.ok
    then
      let s ←
        if t >= self1.replay_len
        then
          do
          let i3 ← self1.st.nodes + 1#u64
          ok { self1.st with nodes := i3 }
        else ok self1.st
      let (sv, self2) ←
        u2rs.search.Search.step_push { self1 with st := s } side d t nx au
      let ((ok1, fchg), self3) ←
        u2rs.search.Search.step_tests self2 side d t r nx sv
      let self4 ←
        if ok1
        then
          do
          let i3 ← t + 1#i32
          if i3 = self3.split_depth
          then
            if self3.collect_on
            then u2rs.search.Search.collect_word self3 t
            else dfsF self3
          else dfsF self3
        else ok self3
      let self5 ← u2rs.search.Search.step_pop self4 side au nx sv fchg
      u2rs.search.Search.step_prime_out self5 side au pv
    else ok self1
  else ok self

theorem step_body_eq (s : Srch) (side d t r : Std.I32) :
    u2rs.search.Search.step_body s side d t r = bodyWith u2rs.search.Search.dfs s side d t r := by
  rw [u2rs.search.Search.step_body]; rfl

/-- The states between `step_push` and the recursion of one `step_body` call. -/
structure Pushed (s : Srch) (side d t r nx : Std.I32) (au : Std.Usize) (sv : u2rs.search.StepSave)
    (s2 : Srch) (x fchg : Bool) (s3 : Srch) : Prop where
  geom : ∃ from_p i i1,
    u2rs.search.Search.step_from s side = ok from_p ∧ lift (IScalar.hcast .Usize d) = ok i ∧
    Std.Array.index_usize u2rs.cfg.DELTA i = ok i1 ∧ from_p + i1 = ok nx
  /-- `st_n` is exactly the statistics `step_body` pushes with: one more node unless replaying -/
  push : ∃ st_n,
    (if t >= s.replay_len then (do let i3 ← s.st.nodes + 1#u64; ok { s.st with nodes := i3 }) else ok s.st) = ok st_n ∧
    u2rs.search.Search.step_push { s with st := st_n } side d t nx au = ok (sv, s2)
  tests : u2rs.search.Search.step_tests s2 side d t r nx sv = ok ((x, fchg), s3)

/-- The recursion of `step_body`: collect at the split depth, else search the child. -/
def recurse (dfsF : Srch → Result Srch) (s3 : Srch) (t : Std.I32) : Result Srch := do
  let i ← t + 1#i32
  if i = s3.split_depth then
    if s3.collect_on then u2rs.search.Search.collect_word s3 t else dfsF s3
  else dfsF s3

/-- The node after the push is again a good node, one deeper. -/
theorem pushed_child (hH : SearchStepHyps) {s : Srch} {side d t r nx : Std.I32} {au : Std.Usize}
    {sv s2 x fchg s3} (hside : side = 0#i32 ∨ side = 1#i32) (hN : NodeOk s)
    (hprune : u2rs.search.Search.step_prune s side d t r = ok true)
    (hP : Pushed s side d t r nx au sv s2 x fchg s3) :
    NodeOk s3 ∧ TestsFrame s2 sv fchg s3 ∧ s3.nh.val + s3.nt.val = s.nh.val + s.nt.val + 1 ∧
      s2.c = s.c ∧ s2.replay = s.replay ∧ s2.replay_len = s.replay_len ∧
      s2.collect_on = s.collect_on ∧ s2.split_depth = s.split_depth ∧ s2.collected = s.collected ∧
      s2.out = s.out := by
  obtain ⟨from_p, i, i1, hfrom, hi, hi1, hnx⟩ := hP.geom
  obtain ⟨st_n, -, hpush⟩ := hP.push
  obtain ⟨hnxlt, hfree, hallow⟩ := prune_free s side d t r from_p i1 nx i hprune hfrom hi hi1 hnx hN.occ_len
  have hN1 : NodeOk { s with st := st_n } := hN.congr rfl rfl rfl rfl rfl rfl
  have hT := hH.tests_frame { s with st := st_n } side d t r nx au sv s2 x fchg s3 hside hN1 hpush hP.tests
  have P := push_inv { s with st := st_n } side d t nx au hN1.occ_len hN1.cinf_len hpush
  have hf := P.frame
  have hal : s2.allowed = s.allowed := by rw [show s2 = _ from hf]
  have hcc : s2.c = s.c := by rw [show s2 = _ from hf]
  have key : s2.occ.val = s.occ.val.set nx.val.toNat 1#u8 ∧
      s2.cinf.val = s.cinf.val.set nx.val.toNat (s.cinf.val[nx.val.toNat]! ||| 128#u8) ∧
      0 ≤ s2.nh.val ∧ 0 ≤ s2.nt.val ∧ s2.nh.val + s2.nt.val = s.nh.val + s.nt.val + 1 := by
    have h0 := hN.nh0; have h1 := hN.nt0
    rcases hside with hs | hs
    · have A := (P.head hs).1
      obtain ⟨a1, a2, a3, a4, -⟩ := A
      dsimp only at a1 a2 a3 a4
      exact ⟨a1, a2, by omega, by rw [a4]; exact h1, by rw [a4]; omega⟩
    · have A := (P.tail (by rw [hs]; decide)).1
      obtain ⟨a1, a2, a3, a4, -⟩ := A
      dsimp only at a1 a2 a3 a4
      exact ⟨a1, a2, by rw [a4]; exact h0, by omega, by rw [a4]; omega⟩
  obtain ⟨ko, kc, kh, kt, kd⟩ := key
  have hN3 : NodeOk s3 := by
    refine ⟨by rw [hT.occ, ko, List.length_set]; exact hN.occ_len,
      by rw [hT.cinf, kc, List.length_set]; exact hN.cinf_len,
      by rw [hT.allowed, hal]; exact hN.allowed_len, ?_, ?_,
      by rw [hT.nh]; exact kh, by rw [hT.nt]; exact kt, by rw [hT.c, hcc]; exact hN.scope⟩
    · intro p hp h0 ha
      rw [hT.occ, ko] at h0
      rw [hT.allowed, hal] at ha
      rw [hT.cinf, kc]
      by_cases hpn : p = nx.val.toNat
      · subst hpn
        rw [gsetv _ _ _ _ (by rw [hN.occ_len]; exact hp), if_pos rfl] at h0
        exact absurd h0 (by decide)
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
          ← List.getElem!_eq_getElem?_getD] at h0 ⊢
        exact hN.clear p hp h0 ha
    · intro p hp
      rw [hT.cinf, kc]
      by_cases hpn : p = nx.val.toNat
      · subst hpn
        rw [gsetv _ _ _ _ (by rw [hN.cinf_len]; exact hp), if_pos rfl]
        exact u8_low7_or128 _ (hN.clean _ hp)
      · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (fun e => hpn e.symm),
          ← List.getElem!_eq_getElem?_getD]
        exact hN.clean p hp
  exact ⟨hN3, hT, by rw [hT.nh, hT.nt]; exact kd, hcc, by rw [show s2 = _ from hf],
    by rw [show s2 = _ from hf], by rw [show s2 = _ from hf], by rw [show s2 = _ from hf],
    by rw [show s2 = _ from hf], by rw [show s2 = _ from hf]⟩

/-- The recursion restores the node and keeps `code` below it. -/
def GoodRec (dfsF : Srch → Result Srch) : Prop :=
  ∀ s s', dfsF s = ok s' → NodeOk s → s.c.prime = false →
    DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s'

theorem recurse_good {dfsF} (hG : GoodRec dfsF) {s3 s4 : Srch} {t : Std.I32} (hN : NodeOk s3)
    (hp : s3.c.prime = false) (ht : 0 ≤ t.val)
    (h : recurse dfsF s3 t = ok s4) :
    DfsRestore s3 s4 ∧ ∀ k : Nat, (k : Int) ≤ s3.nh.val + s3.nt.val → Keep k s3 s4 := by
  unfold recurse at h
  obtain ⟨i, _, h⟩ := bind_eq_ok h
  split at h
  · split at h
    · refine ⟨collect_restore s3 t s4 h, fun k _ => ?_⟩
      obtain ⟨e, v, hv, -⟩ := collect_word_spec s3 t ht h
      exact ⟨by rw [hv]; exact List.prefix_append _ _, fun _ _ => by rw [e]⟩
    · exact hG s3 s4 h hN hp
  · exact hG s3 s4 h hN hp

/-- What an `ok` run of `step_body` with `-prime` off did. -/
theorem step_body_cases (hH : SearchStepHyps) {dfsF} (hG : GoodRec dfsF) {s s' : Srch} {side d t r : Std.I32}
    (hside : side = 0#i32 ∨ side = 1#i32) (hN : NodeOk s) (hp : s.c.prime = false) (ht : 0 ≤ t.val)
    (hok : bodyWith dfsF s side d t r = ok s') :
    (u2rs.search.Search.step_prune s side d t r = ok false ∧ s' = s) ∨
    (u2rs.search.Search.step_prune s side d t r = ok true ∧
      ∃ nx au sv s2 x fchg s3 s4, Pushed s side d t r nx au sv s2 x fchg s3 ∧
        (if x then recurse dfsF s3 t else ok s3) = ok s4 ∧
        DfsRestore s3 s4 ∧ (∀ k : Nat, (k : Int) ≤ s3.nh.val + s3.nt.val → Keep k s3 s4) ∧
        u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s' ∧ DfsRestore s s') := by
  unfold bodyWith at hok
  obtain ⟨b, hprune, hok⟩ := bind_eq_ok hok
  cases b with
  | false =>
    simp only [Bool.false_eq_true, ite_false, ok.injEq] at hok
    exact Or.inl ⟨hprune, hok.symm⟩
  | true =>
    refine Or.inr ⟨hprune, ?_⟩
    simp only [ite_true] at hok
    obtain ⟨from_p, hfrom, hok⟩ := bind_eq_ok hok
    obtain ⟨i0, hi0, hok⟩ := bind_eq_ok hok
    obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
    obtain ⟨nx, hnx, hok⟩ := bind_eq_ok hok
    obtain ⟨i2, _, hok⟩ := bind_eq_ok hok
    try simp only [lift, bind_ok] at hok
    obtain ⟨⟨pv, s1⟩, hpin, hok⟩ := bind_eq_ok hok
    obtain ⟨hpv, hs1⟩ := prime_in_off s side d from_p r _ hp hpin
    subst s1
    change (if pv.ok = true then _ else ok s) = ok s' at hok
    simp only [hpv, ite_true] at hok
    obtain ⟨st_n, hstn, hok⟩ := bind_eq_ok hok
    obtain ⟨⟨sv, s2⟩, hpush, hok⟩ := bind_eq_ok hok
    try dsimp only at hok
    obtain ⟨⟨⟨x, fchg⟩, s3⟩, htests, hok⟩ := bind_eq_ok hok
    try dsimp only at hok
    obtain ⟨s4, hrec, hok⟩ := bind_eq_ok hok
    obtain ⟨s5, hpop, hok⟩ := bind_eq_ok hok
    have hPu : Pushed s side d t r nx (IScalar.hcast .Usize i2) sv s2 x fchg s3 :=
      ⟨⟨from_p, i0, i1, hfrom, hi0, hi1, hnx⟩, ⟨st_n, hstn, hpush⟩, htests⟩
    have hrec' : (if x then recurse dfsF s3 t else ok s3) = ok s4 := by
      cases x <;> exact hrec
    obtain ⟨hN3, hT, -, hcc, -⟩ := pushed_child hH hside hN hprune hPu
    have hp3 : s3.c.prime = false := by rw [hT.c, hcc]; exact hp
    have h34 : DfsRestore s3 s4 ∧ ∀ k : Nat, (k : Int) ≤ s3.nh.val + s3.nt.val → Keep k s3 s4 := by
      cases x with
      | false =>
        simp only [Bool.false_eq_true, ite_false, ok.injEq] at hrec'; subst hrec'
        exact ⟨DfsRestore.refl s3, fun k _ => Keep.refl k s3⟩
      | true => exact recurse_good hG hN3 hp3 ht (by simpa using hrec')
    have P := push_inv { s with st := st_n } side d t nx (IScalar.hcast .Usize i2) hN.occ_len hN.cinf_len hpush
    have hlen : s4.occ.val.length = 131072 ∧ s4.cinf.val.length = 131072 := by
      rw [h34.1.occ, h34.1.cinf]; exact ⟨hN3.occ_len, hN3.cinf_len⟩
    have hFr := (pop_inv s4 side _ nx sv fchg hlen.1 hlen.2 hpop).2
    have hc5 : s5.c = s4.c := by rw [show s5 = _ from hFr]
    have hp5 : s5.c.prime = false := by rw [hc5, h34.1.c]; exact hp3
    have e := prime_out_off s5 side _ pv hp5 hok
    subst e
    obtain ⟨from_p', i', i1', hfrom', hi', hi1', hnx'⟩ := hPu.geom
    obtain ⟨hnxlt, hfree, hallow⟩ := prune_free s side d t r from_p' i1' nx i' hprune hfrom' hi' hi1' hnx' hN.occ_len
    have hN1 : NodeOk { s with st := st_n } := hN.congr rfl rfl rfl rfl rfl rfl
    have hF_st : DfsRestore s { s with st := st_n } :=
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
       rfl, rfl, fun _ _ _ _ => rfl, rfl, fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
       fun _ _ _ => rfl, fun _ h => h⟩
    have hF_pop := push_pop_restore { s with st := st_n } side d t nx _ sv s2 fchg s3 s4 s' hside hN1 hfree
      (hN.clear _ hnxlt hfree hallow) hpush hT h34.1 hpop
    exact ⟨nx, _, sv, s2, x, fchg, s3, s4, hPu, hrec', h34.1, h34.2, hpop, hF_st.trans hF_pop⟩

/-- Push, tests, recursion and pop together keep `code` below the new letter and append to `collected`. -/
theorem keep_step (hH : SearchStepHyps) (hF : FrameHyps) {s s4 s' : Srch} {side d t r nx : Std.I32}
    {au : Std.Usize} {sv s2 x fchg s3} (hside : side = 0#i32 ∨ side = 1#i32) (hN : NodeOk s)
    (hp : s.c.prime = false) (hprune : u2rs.search.Search.step_prune s side d t r = ok true)
    (hPu : Pushed s side d t r nx au sv s2 x fchg s3)
    (hrec : DfsRestore s3 s4) (hpop : u2rs.search.Search.step_pop s4 side au nx sv fchg = ok s')
    (k : Nat) (hk : (k : Int) ≤ t.val) (h34 : Keep k s3 s4) : Keep k s s' := by
  have ht : 0 ≤ t.val := by omega
  obtain ⟨hN3, -, -, hcc, -, -, -, -, hcol, -⟩ := pushed_child hH hside hN hprune hPu
  obtain ⟨st_n, -, hpush⟩ := hPu.push
  have hpc := (push_code _ side d t nx au hpush).1
  dsimp only at hpc
  have hp2 : s2.c.prime = false := by rw [hcc]; exact hp
  obtain ⟨c3, d3⟩ := hF.tests_frame s2 side d t r nx sv _ s3 hp2 hPu.tests
  have hFr := (pop_inv s4 side au nx sv fchg (by rw [hrec.occ]; exact hN3.occ_len)
    (by rw [hrec.cinf]; exact hN3.cinf_len) hpop).2
  have e1 : s'.collected = s4.collected := by rw [show s' = _ from hFr]
  have e2 : s'.code = s4.code := by rw [show s' = _ from hFr]
  refine Keep.trans ?_ (Keep.trans h34 (Keep.of_eq e1 e2))
  refine ⟨by rw [c3, hcol], fun i hi => ?_⟩
  rw [d3, hpc, List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne]
  rw [hcast_usize_nonneg t ht]; omega

/-- Every `ok` run of `dfs` from a good node at depth `≥ k` keeps `code[0..k)` and only appends to
`collected` (and likewise for `step_body` and `dfs_from`, at letter index `t ≥ k`). -/
theorem dfs_keep (hH : SearchStepHyps) (hF : FrameHyps) :
    (∀ s side d t r s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → s.c.prime = false → 0 ≤ t.val →
      u2rs.search.Search.step_body s side d t r = ok s' →
      DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s') ∧
    GoodRec u2rs.search.Search.dfs ∧
    (∀ s side t r d s', (side = 0#i32 ∨ side = 1#i32) → NodeOk s → s.c.prime = false → 0 ≤ t.val →
      u2rs.search.Search.dfs_from s side t r d = ok s' →
      DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s') := by
  let M1 (f1 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side d t r s', f1 s side d t r = ok s' → (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      s.c.prime = false → 0 ≤ t.val →
      DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s'
  let M3 (f3 : Srch → Std.I32 → Std.I32 → Std.I32 → Std.I32 → Result Srch) : Prop :=
    ∀ s side t r d s', f3 s side t r d = ok s' → (side = 0#i32 ∨ side = 1#i32) → NodeOk s →
      s.c.prime = false → 0 ≤ t.val →
      DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s'
  have hadm1 : Lean.Order.admissible M1 :=
    Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun d => Lean.Order.admissible_pi_apply _ fun t =>
      Lean.Order.admissible_pi_apply _ fun r => admissible_result_ok (fun s' => _)
  have hadm2 : Lean.Order.admissible GoodRec :=
    Lean.Order.admissible_pi_apply _ fun s => admissible_result_ok (fun s' => _)
  have hadm3 : Lean.Order.admissible M3 :=
    Lean.Order.admissible_pi_apply _ fun s => Lean.Order.admissible_pi_apply _ fun side =>
      Lean.Order.admissible_pi_apply _ fun t => Lean.Order.admissible_pi_apply _ fun r =>
      Lean.Order.admissible_pi_apply _ fun d => admissible_result_ok (fun s' => _)
  have main : M1 u2rs.search.Search.step_body ∧ GoodRec u2rs.search.Search.dfs ∧ M3 u2rs.search.Search.dfs_from := by
    refine u2rs.search.Search.step_body.mutual_fixpoint_induct M1 GoodRec M3 hadm1 hadm2 hadm3 ?_ ?_ ?_
    · intro f2 ih s side d t r s' hok hside hN hp ht
      change bodyWith f2 s side d t r = ok s' at hok
      rcases step_body_cases hH ih hside hN hp ht hok with ⟨-, rfl⟩ |
        ⟨hprune, nx, au, sv, s2, x, fchg, s3, s4, hPu, -, h34, k34, hpop, hres⟩
      · exact ⟨DfsRestore.refl _, fun k _ _ => Keep.refl k _⟩
      · refine ⟨hres, fun k hk hk' => ?_⟩
        have hd := (pushed_child hH hside hN hprune hPu).2.2.1
        exact keep_step hH hF hside hN hp hprune hPu h34 hpop k hk (k34 k (by omega))
    · intro f3 ih s s' hok hN hp
      obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
      obtain ⟨r, _, hok⟩ := bind_eq_ok hok
      have htv : t.val = s.nh.val + s.nt.val := by
        have h := IScalar.add_equiv s.nh s.nt
        rw [ht] at h
        exact h.2.1
      have ht0 : 0 ≤ t.val := by rw [htv]; have := hN.nh0; have := hN.nt0; omega
      by_cases hr1 : r = 1#i32
      · simp only [hr1, ite_true] at hok
        refine ⟨hH.closing_restore s s' hN hok, fun k _ => ?_⟩
        exact Keep.of_eq (hF.closing_frame s s' hN hp hok).1 (hF.closing_frame s s' hN hp hok).2
      · simp only [hr1, ite_false] at hok
        obtain ⟨side, hside, hok⟩ := bind_eq_ok hok
        have hside01 : side = 0#i32 ∨ side = 1#i32 := by
          split at hside
          · simp only [lift, bind_ok] at hside
            split at hside
            · simp only [ok.injEq] at hside; exact Or.inr hside.symm
            · simp only [ok.injEq] at hside; exact Or.inl hside.symm
          · simp only [ok.injEq] at hside; exact Or.inl hside.symm
        have go : ∀ side', (side' = 0#i32 ∨ side' = 1#i32) → f3 s side' t r 0#i32 = ok s' →
            DfsRestore s s' ∧ ∀ k : Nat, (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s' := by
          intro side' hs' h
          obtain ⟨a, b⟩ := ih s side' t r 0#i32 s' h hs' hN hp ht0
          exact ⟨a, fun k hk => b k (by omega) hk⟩
        split at hok
        · split at hok
          · split at hok
            · obtain ⟨c0, _, hok⟩ := bind_eq_ok hok
              obtain ⟨c1, _, hok⟩ := bind_eq_ok hok
              split at hok
              · simp only [ok.injEq] at hok; subst hok
                exact ⟨DfsRestore.refl _, fun k _ => Keep.refl k _⟩
              · split at hok
                · simp only [ok.injEq] at hok; subst hok
                  exact ⟨DfsRestore.refl _, fun k _ => Keep.refl k _⟩
                · obtain ⟨side1, hs1, hok⟩ := bind_eq_ok hok
                  have : side1 = 0#i32 ∨ side1 = 1#i32 := by
                    split at hs1
                    · simp only [ok.injEq] at hs1; exact Or.inr hs1.symm
                    · simp only [ok.injEq] at hs1; exact Or.inl hs1.symm
                  exact go _ this hok
            · exact go _ hside01 hok
          · exact go _ hside01 hok
        · exact go _ hside01 hok
    · intro f1 f3 ih1 ih3 s side t r d s' hok hside hN hp ht
      by_cases hd6 : d < 6#i32
      · simp only [hd6, ite_true] at hok
        obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
        obtain ⟨d1, _, hok⟩ := bind_eq_ok hok
        have h1 : DfsRestore s s1 ∧ ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s1 := by
          have skip : ok s = ok s1 → DfsRestore s s1 ∧
              ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s1 := by
            intro h; simp only [ok.injEq] at h; subst h
            exact ⟨DfsRestore.refl _, fun k _ _ => Keep.refl k _⟩
          have run : f1 s side d t r = ok s1 → DfsRestore s s1 ∧
              ∀ k : Nat, (k : Int) ≤ t.val → (k : Int) ≤ s.nh.val + s.nt.val → Keep k s s1 :=
            fun h => ih1 s side d t r s1 h hside hN hp ht
          split at hs1
          · obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            obtain ⟨_, _, hs1⟩ := bind_eq_ok hs1
            split at hs1
            · exact skip hs1
            · exact run hs1
          · exact run hs1
        have hN1 : NodeOk s1 := hN.restore h1.1
        obtain ⟨h2, k2⟩ := ih3 s1 side t r d1 s' hok hside hN1 (by rw [h1.1.c]; exact hp) ht
        refine ⟨h1.1.trans h2, fun k hk hk' => (h1.2 k hk hk').trans (k2 k hk ?_)⟩
        rw [h1.1.nh, h1.1.nt]; exact hk'
      · simp only [hd6, ite_false, ok.injEq] at hok; subst hok
        exact ⟨DfsRestore.refl _, fun k _ _ => Keep.refl k _⟩
  exact ⟨fun s side d t r s' hs hN hp ht h => main.1 s side d t r s' h hs hN hp ht, main.2.1,
    fun s side t r d s' hs hN hp ht h => main.2.2 s side t r d s' h hs hN hp ht⟩

end U2rs.Main
