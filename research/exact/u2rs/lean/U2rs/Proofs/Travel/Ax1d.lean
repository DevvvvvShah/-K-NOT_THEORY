import U2rs.Proofs.Travel.AotRc
/-! # `-ax1d`: the joint escape bound of one axis stays within the gap

Every obligation that misses the window `[l, h]` of an axis has a site that the gap visits, below the window
(then at or below `b`, the highest site below) or above it (then at or above `c`, the lowest site above).  Let
`vmin`, `vmax` be the lowest and highest level of the gap on the axis.  At the first index `i` of the list, sorted
by decreasing `b`, with `b i < vmin`, the candidate of `ax1d_best` is at most the travel around `[vmin, vmax]`. -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

private local instance : Inhabited u2rs.search.Ob :=
  ⟨⟨0#usize, Array.repeat 3#usize 0#i32, Array.repeat 3#usize 0#u64, Array.repeat 56#usize 0#i32⟩⟩

theorem shl20a : (1#i32 <<< 20#i32) = ok 1048576#i32 := rfl

theorem usize_succ1 (a : Std.Usize) (h : a.val ≤ 100000) : ∃ a', a + 1#usize = ok a' ∧ a'.val = a.val + 1 := by
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have h1u : (1#usize).val = 1 := by simp
  exact ⟨r, hr, by omega⟩

theorem idx225 (a : Array Std.I32 225#usize) (i : Std.Usize) (h : i.val < 225) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 225 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec a i (show i.val < a.val.length by omega))
  rw [hr, e, ← U2rs.gb _ _ (by omega)]

theorem upd225 (a : Array Std.I32 225#usize) (i : Std.Usize) (v : Std.I32) (h : i.val < 225) :
    ∃ a', Array.update a i v = ok a' ∧ ∀ j < 225, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have la : a.val.length = 225 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec a i v (show i.val < a.val.length by omega))
  refine ⟨r, hr, fun j hj => ?_⟩
  rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]

/-- the two columns of the list -/
def Bv (x : Srch) (j : Nat) : Int := (x.scr.bb.val[j]!).val
def Av (x : Srch) (j : Nat) : Int := (x.scr.aa.val[j]!).val

/-- an entry of the list: some level `v` of the gap is at or below `b` or at or above `c` -/
def Good (w : List Nat) (H T q : Nat) (b c : Int) : Prop :=
  (b = -1048576 ∨ (-32 ≤ b ∧ b ≤ 31)) ∧ (c = 1048576 ∨ (-32 ≤ c ∧ c ≤ 95)) ∧
  ∃ v, GapLevel w H T q v ∧ (v ≤ b ∨ c ≤ v)

/-- the list of length `k`: good entries, `b` not increasing -/
structure Lst (w : List Nat) (H T q : Nat) (x : Srch) (k : Nat) : Prop where
  good : ∀ j < k, Good w H T q (Bv x j) (Av x j)
  sorted : ∀ j, j + 1 < k → Bv x (j + 1) ≤ Bv x j

theorem Lst.mono_b {w : List Nat} {H T q k : Nat} {x : Srch} (h : Lst w H T q x k) :
    ∀ i j, i ≤ j → j < k → Bv x j ≤ Bv x i := by
  intro i j hij
  induction j, hij using Nat.le_induction with
  | base => intro _; exact le_refl _
  | succ j _ ih =>
    intro hj
    exact le_trans (h.sorted j hj) (ih (by omega))

/-- the state with other list columns -/
def updL (s : Srch) (bb aa : Array Std.I32 225#usize) : Srch :=
  { s with scr := { s.scr with bb := bb, aa := aa } }

theorem insert_ax_spec (w : List Nat) (H T q : Nat) (x : Srch) (k : Std.Usize) (b c : Std.I32) (hk : k.val ≤ 224)
    (hl : Lst w H T q x k.val) (hg : Good w H T q b.val c.val) :
    u2rs.search.Search.ax1d_insert x k b c ⦃ r => (∃ bb aa, r = updL x bb aa) ∧ Lst w H T q r (k.val + 1) ⦄ := by
  unfold u2rs.search.Search.ax1d_insert u2rs.search.Search.ax1d_insert_loop
  apply WP.spec_bind (loop.spec_decr_nat (fun p => p.2.val)
    (fun p => p.2.val ≤ k.val ∧ (∃ bb aa, p.1 = updL x bb aa) ∧
      (∀ t < p.2.val, Bv p.1 t = Bv x t ∧ Av p.1 t = Av x t) ∧
      (∀ t, p.2.val < t → t ≤ k.val → Bv p.1 t = Bv x (t - 1) ∧ Av p.1 t = Av x (t - 1) ∧ Bv x (t - 1) < b.val))
    (post := fun r : Srch × Std.Usize => r.2.val ≤ k.val ∧ (∃ bb aa, r.1 = updL x bb aa) ∧
      (∀ t < r.2.val, Bv r.1 t = Bv x t ∧ Av r.1 t = Av x t) ∧
      (∀ t, r.2.val < t → t ≤ k.val → Bv r.1 t = Bv x (t - 1) ∧ Av r.1 t = Av x (t - 1) ∧ Bv x (t - 1) < b.val) ∧
      (r.2.val = 0 ∨ b.val ≤ Bv x (r.2.val - 1)))
    _ (x, k) ?body ⟨le_refl _, ⟨x.scr.bb, x.scr.aa, rfl⟩, fun t _ => ⟨rfl, rfl⟩,
      fun t (h1 : k.val < t) h2 => by omega⟩)
  case body =>
    rintro ⟨y, j⟩ ⟨hj, ⟨bb, aa, hy⟩, low, high⟩
    simp only at hj hy low high ⊢
    unfold u2rs.search.Search.ax1d_insert_loop.body
    by_cases hlt : j > 0#usize
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have j0 : j.val = 0 := by
        have : ¬ (0#usize).val < j.val := hlt
        have v0 : (0#usize).val = 0 := by simp
        omega
      exact ⟨hj, ⟨bb, aa, hy⟩, low, high, Or.inl j0⟩
    simp only [hlt, ite_true]
    have j0 : 0 < j.val := by
      have h : (0#usize).val < j.val := hlt
      have v0 : (0#usize).val = 0 := by simp
      omega
    have h1u : (1#usize).val = 1 := by simp
    obtain ⟨i, ei, vi⟩ : ∃ i : Std.Usize, j - 1#usize = ok i ∧ i.val = j.val - 1 := by
      obtain ⟨r, hr, e⟩ := wp_spec_to_exists
        (Std.Usize.sub_spec (x := j) (y := 1#usize) (show (1#usize).val ≤ j.val by omega))
      exact ⟨r, hr, by omega⟩
    rw [ei, bind_ok, idx225 y.scr.bb i (by omega), bind_ok]
    have ebi : (y.scr.bb.val[i.val]!).val = Bv x i.val := (low i.val (by omega)).1
    by_cases hc : y.scr.bb.val[i.val]! < b
    swap
    · rw [if_neg hc, WP.spec_ok]
      have : b.val ≤ (y.scr.bb.val[i.val]!).val := by
        have : ¬ (y.scr.bb.val[i.val]!).val < b.val := hc
        omega
      rw [ebi, vi] at this
      exact ⟨hj, ⟨bb, aa, hy⟩, low, high, Or.inr this⟩
    rw [if_pos hc]
    have hc' : Bv x i.val < b.val := by
      have : (y.scr.bb.val[i.val]!).val < b.val := hc
      rwa [ebi] at this
    obtain ⟨bb', eb, vb⟩ := upd225 y.scr.bb j (y.scr.bb.val[i.val]!) (by omega)
    obtain ⟨aa', ea, va⟩ := upd225 y.scr.aa j (y.scr.aa.val[i.val]!) (by omega)
    rw [bind_ok, eb, bind_ok, idx225 y.scr.aa i (by omega), bind_ok, ea, bind_ok, WP.spec_ok]
    dsimp only
    have nb : ∀ t < 225, Bv ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t =
        if t = j.val then Bv y i.val else Bv y t := by
      intro t ht
      show (bb'.val[t]!).val = _
      rw [vb t ht]; unfold Bv; split <;> rfl
    have na : ∀ t < 225, Av ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t =
        if t = j.val then Av y i.val else Av y t := by
      intro t ht
      show (aa'.val[t]!).val = _
      rw [va t ht]; unfold Av; split <;> rfl
    refine ⟨⟨by omega, ⟨bb', aa', by rw [hy]; rfl⟩, fun t ht => ?_, fun t h1 h2 => ?_⟩, by omega⟩
    · rw [nb t (by omega), na t (by omega), if_neg (by omega), if_neg (by omega)]
      exact low t (by omega)
    · rw [nb t (by omega), na t (by omega)]
      by_cases e : t = j.val
      · rw [if_pos e, if_pos e, e, ← vi]
        exact ⟨(low i.val (by omega)).1, (low i.val (by omega)).2, hc'⟩
      · rw [if_neg e, if_neg e]
        exact high t (by omega) h2
  rintro ⟨y, j⟩ ⟨hj, ⟨bb, aa, hy⟩, low, high, stop⟩
  dsimp only at hj hy low high stop ⊢
  obtain ⟨bb', eb, vb⟩ := upd225 y.scr.bb j b (by omega)
  obtain ⟨aa', ea, va⟩ := upd225 y.scr.aa j c (by omega)
  show WP.spec (do
    let a ← Array.update y.scr.bb j b
    let a1 ← Array.update y.scr.aa j c
    ok { y with scr := { y.scr with bb := a, aa := a1 } }) _
  rw [eb, bind_ok, ea, bind_ok, WP.spec_ok]
  refine ⟨⟨bb', aa', by rw [hy]; rfl⟩, ?_⟩
  have new : ∀ t ≤ k.val,
      Bv ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t =
        (if t = j.val then b.val else if t < j.val then Bv x t else Bv x (t - 1)) ∧
      Av ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t =
        (if t = j.val then c.val else if t < j.val then Av x t else Av x (t - 1)) := by
    intro t ht
    have e1 : Bv ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t = if t = j.val then b.val else Bv y t := by
      show (bb'.val[t]!).val = _
      rw [vb t (by omega)]; unfold Bv; split <;> rfl
    have e2 : Av ({ y with scr := { y.scr with bb := bb', aa := aa' } }) t = if t = j.val then c.val else Av y t := by
      show (aa'.val[t]!).val = _
      rw [va t (by omega)]; unfold Av; split <;> rfl
    rw [e1, e2]
    by_cases e : t = j.val
    · simp [e]
    rw [if_neg e, if_neg e, if_neg e, if_neg e]
    by_cases l : t < j.val
    · rw [if_pos l, if_pos l]; exact low t l
    · rw [if_neg l, if_neg l]
      have := high t (by omega) ht
      exact ⟨this.1, this.2.1⟩
  constructor
  · intro t ht
    rw [(new t (by omega)).1, (new t (by omega)).2]
    by_cases e : t = j.val
    · rw [if_pos e, if_pos e]; exact hg
    rw [if_neg e, if_neg e]
    by_cases l : t < j.val
    · rw [if_pos l, if_pos l]; exact hl.good t (by omega)
    · rw [if_neg l, if_neg l]; exact hl.good (t - 1) (by omega)
  · intro t ht
    rw [(new t (by omega)).1, (new (t + 1) (by omega)).1]
    by_cases e1 : t + 1 = j.val
    · rw [if_pos e1, if_neg (by omega), if_pos (by omega)]
      rcases stop with h | h
      · omega
      · rwa [show j.val - 1 = t by omega] at h
    rw [if_neg e1]
    by_cases e2 : t = j.val
    · rw [if_pos e2, if_neg (by omega), show t + 1 - 1 = t by omega]
      have := (high (t + 1) (by omega) (by omega)).2.2
      rw [show t + 1 - 1 = t by omega] at this
      omega
    rw [if_neg e2]
    by_cases l : t + 1 < j.val
    · rw [if_pos l, if_pos (by omega)]
      exact hl.sorted t (by omega)
    · rw [if_neg l, if_neg (by omega), show t + 1 - 1 = t - 1 + 1 by omega]
      exact hl.sorted (t - 1) (by omega)

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

theorem collect_spec (q li np : Std.Usize) (hq : q.val < 3) (hp : PreOK s w H T li np)
    (hm : MultiOK s w H T li np) (l h : Std.I32) (hl : GapLevel w H T q.val l.val)
    (hh : GapLevel w H T q.val h.val) (hlh : l.val ≤ h.val) :
    u2rs.search.Search.ax1d_collect s q l h li np ⦃ r => r.1.val ≤ np.val ∧ (∃ bb aa, r.2 = updL s bb aa) ∧
      Lst w H T q.val r.2 r.1.val ⦄ := by
  have lb := hN.gapLevel_bnd hq hl
  have hb' := hN.gapLevel_bnd hq hh
  unfold u2rs.search.Search.ax1d_collect
  rw [shl20a, bind_ok]
  obtain ⟨big, hbig⟩ : ∃ b : Std.I32, b = 1048576#i32 := ⟨_, rfl⟩
  rw [← hbig]
  have vbig : big.val = 1048576 := by rw [hbig]; rfl
  apply WP.spec_bind (add32 l 32#i32 (by have : (32#i32 : Std.I32).val = 32 := rfl; omega))
  intro lo32 hlo
  apply WP.spec_bind (add32 h 32#i32 (by have : (32#i32 : Std.I32).val = 32 := rfl; omega))
  intro hi32 hhi
  have v32 : (32#i32 : Std.I32).val = 32 := rfl
  unfold u2rs.search.Search.ax1d_collect_loop
  apply loop.spec_decr_nat (fun p => np.val - p.2.2.val)
    (fun p => p.2.2.val ≤ np.val ∧ p.2.1.val ≤ p.2.2.val ∧ (∃ bb aa, p.1 = updL s bb aa) ∧
      Lst w H T q.val p.1 p.2.1.val)
  case hBody =>
    rintro ⟨y, k, a⟩ ⟨ha, hka, ⟨bb, aa, hy⟩, lst⟩
    simp only at ha hka hy lst ⊢
    unfold u2rs.search.Search.ax1d_collect_loop.body
    by_cases hlt : a < np
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have : ¬ a.val < np.val := hlt
      exact ⟨by omega, ⟨bb, aa, hy⟩, lst⟩
    simp only [hlt, ite_true]
    have hk : a.val < np.val := hlt
    have epend : y.pend = s.pend := by rw [hy]; rfl
    have eobs : y.obs = s.obs := by rw [hy]; rfl
    rw [epend, eobs]
    have hli : li.val < s.pend.val.length := hp.hli
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.pend li (by simpa [alloc.vec.Vec.length] using hli))
    intro row hrow
    have erow : s.pend.val[li.val]! = row := by rw [U2rs.gb _ _ hli, hrow]
    have lrow : row.val.length = 224 := row.property
    have hnp := hp.hnp
    have hka' : a.val < row.val.length := by omega
    apply WP.spec_bind (Array.index_usize_spec row a (show a.val < row.val.length from hka'))
    intro oi hoi
    have eoi : (s.pend.val[li.val]!).val[a.val]! = oi := by rw [erow, U2rs.gb _ _ hka', hoi]
    have h0 := hp.hoi0 _ hk
    have h1 := hp.hoi1 _ hk
    have hmk := hm _ hk
    rw [eoi] at h0 h1 hmk
    apply WP.spec_bind (hcast_usize oi h0)
    intro i11 hi11'
    have hi11 : i11.val = oi.val.toNat := by rw [← hi11', Int.toNat_natCast]
    have ho : i11.val < s.obs.val.length := by omega
    apply WP.spec_bind (alloc.vec.Vec.index_usize_spec s.obs i11 (by simpa [alloc.vec.Vec.length] using ho))
    intro ob hob
    have eob : s.obs.val[oi.val.toNat]! = ob := by rw [← hi11, U2rs.gb _ _ ho, hob]
    rw [eob] at hmk
    have lcm : ob.cm.val.length = 3 := ob.cm.property
    apply WP.spec_bind (Array.index_usize_spec ob.cm q (show q.val < ob.cm.val.length by omega))
    intro m hmm
    have em : ob.cm.val[q.val]! = m := by rw [U2rs.gb _ _ (by omega), hmm]
    obtain ⟨a', ea, va⟩ := usize_succ1 a (by omega)
    have h1u : (1#usize).val = 1 := by simp
    by_cases hcnt : ob.cnt > 1#usize
    swap
    · rw [if_neg hcnt]
      refine WP.spec_bind (Pₘ := fun pr => pr = (y, k)) (by rw [WP.spec_ok]) ?_
      rintro ⟨x1, x2⟩ hx
      rw [(Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
      refine WP.spec_bind (Pₘ := fun z => z = a') (by
        first
        | rw [WP.spec_ok]
        | rw [ea, WP.spec_ok]) ?_
      intro z hz
      rw [hz, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, by omega, ⟨bb, aa, hy⟩, lst⟩, by omega⟩
    rw [if_pos hcnt]
    have hne : ob.cnt.val ≠ 1 := by
      have : (1#usize).val < ob.cnt.val := hcnt
      omega
    obtain ⟨t, t1, t2, tb⟩ := hmk hne
    have bit := tb q.val hq
    rw [em] at bit
    set v := crd q.val (vtx w t) with hv
    have gv : GapLevel w H T q.val v := ⟨t, t1, t2, rfl⟩
    have vb := hN.gapLevel_bnd hq gv
    have lo0 : 0 ≤ lo32.val := by omega
    have lo63 : lo32.val ≤ 63 := by omega
    have hi63 : hi32.val ≤ 63 := by omega
    obtain ⟨wm, ew, hwm⟩ := wp_spec_to_exists (win_mask_bits lo32 hi32 lo0 (by omega) hi63)
    obtain ⟨sh, es, hsh⟩ := wp_spec_to_exists (shr64_bv m lo32 lo0 lo63)
    rw [ew, bind_ok, es, bind_ok]
    simp only [lift, bind_ok]
    by_cases hin : sh &&& wm = 0#u64
    swap
    · rw [if_neg hin]
      refine WP.spec_bind (Pₘ := fun pr => pr = (y, k)) (by rw [WP.spec_ok]) ?_
      rintro ⟨x1, x2⟩ hx
      rw [(Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
      refine WP.spec_bind (Pₘ := fun z => z = a') (by
        first
        | rw [WP.spec_ok]
        | rw [ea, WP.spec_ok]) ?_
      intro z hz
      rw [hz, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, by omega, ⟨bb, aa, hy⟩, lst⟩, by omega⟩
    rw [if_pos hin]
    have hout : v < l.val ∨ h.val < v := by
      by_contra c
      push_neg at c
      have hj : (v + 32 - lo32.val).toNat < 64 := by omega
      have e1 : lo32.val.toNat + (v + 32 - lo32.val).toNat = (v + 32).toNat := by omega
      have hinb : (sh &&& wm).bv = sh.bv &&& wm.bv := rfl
      have hbitj : (sh &&& wm).bv.getLsbD (v + 32 - lo32.val).toNat = true := by
        rw [hinb, BitVec.getLsbD_and, hsh, BitVec.getLsbD_ushiftRight, e1, bit, hwm _ hj]
        simp only [Bool.and_eq_true, decide_eq_true_eq]
        exact ⟨trivial, by omega⟩
      have h0' : (sh &&& wm).bv = 0 := by rw [hin]; rfl
      rw [h0'] at hbitj
      simp at hbitj
    obtain ⟨nb, en, vn⟩ : ∃ nb : Std.I32, (-. big) = ok nb ∧ nb.val = -1048576 := by
      rw [hbig]; exact ⟨(-1048576)#i32, rfl, rfl⟩
    obtain ⟨sb, esb, sb1, sb2⟩ := wp_spec_to_exists (site_below_spec m lo32 nb lo0 lo63)
    obtain ⟨sa, esa, sa1, sa2⟩ := wp_spec_to_exists (site_above_spec m hi32 big (by omega) hi63)
    have good : Good w H T q.val sb.val sa.val := by
      refine ⟨by rcases sb1 with e | e; exacts [Or.inl (by omega), Or.inr e], ?_, v, gv, ?_⟩
      · rcases sa1 with e | e
        exacts [Or.inl (by omega), Or.inr e]
      · rcases hout with o | o
        · left
          have := sb2 (v + 32).toNat (by omega) bit
          omega
        · right
          have := sa2 (v + 32).toNat (by omega) (by omega) bit
          omega
    have klt : k.val ≤ 224 := by omega
    obtain ⟨y', eins, ⟨bb', aa', ey'⟩, lst'⟩ := wp_spec_to_exists
      (insert_ax_spec w H T q.val y k sb sa klt lst good)
    obtain ⟨k', ek, vk⟩ := usize_succ1 k (by omega)
    refine WP.spec_bind (Pₘ := fun pr => pr = (y', k')) (by
      rw [en, bind_ok, esb, bind_ok, esa, bind_ok, eins, bind_ok, ek, bind_ok, WP.spec_ok]) ?_
    rintro ⟨x1, x2⟩ hx
    rw [(Prod.mk.inj hx).1, (Prod.mk.inj hx).2]
    refine WP.spec_bind (Pₘ := fun z => z = a') (by rw [ea, WP.spec_ok]) ?_
    intro z hz
    rw [hz, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, by omega, ⟨bb', aa', by rw [ey', hy]; rfl⟩, by rw [vk]; exact lst'⟩, by omega⟩
  case hInv =>
    refine ⟨by simp, by simp, ⟨s.scr.bb, s.scr.aa, rfl⟩, ⟨fun j hj => by simp at hj, fun j hj => by simp at hj⟩⟩

end

/-- what `ax1d_best` needs of the suffix maxima: `suf i` is at most every bound of the `c` from `i` on -/
def Suf (x : Srch) (suf : Array Std.I32 226#usize) (k i : Nat) : Prop :=
  ((suf.val[i]!).val = -1048576 ∨ (suf.val[i]!).val = 1048576 ∨
    (-32 ≤ (suf.val[i]!).val ∧ (suf.val[i]!).val ≤ 95)) ∧
  ∀ M : Int, -1048576 ≤ M → (∀ j, i ≤ j → j < k → Av x j ≤ M) → (suf.val[i]!).val ≤ M

theorem idx226' (a : Array Std.I32 226#usize) (i : Std.Usize) (h : i.val < 226) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 226 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec a i (show i.val < a.val.length by omega))
  rw [hr, e, ← U2rs.gb _ _ (by omega)]

theorem upd226' (a : Array Std.I32 226#usize) (i : Std.Usize) (v : Std.I32) (h : i.val < 226) :
    ∃ a', Array.update a i v = ok a' ∧ ∀ j < 226, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have la : a.val.length = 226 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec a i v (show i.val < a.val.length by omega))
  refine ⟨r, hr, fun j hj => ?_⟩
  rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]

theorem suf_spec (w : List Nat) (H T q : Nat) (x : Srch) (k : Std.Usize) (hk : k.val ≤ 224)
    (hl : Lst w H T q x k.val) (a1 : Array Std.I32 226#usize) (ha : (a1.val[k.val]!).val = -1048576) :
    u2rs.search.Search.ax1d_best_loop0 x.scr.aa a1 k ⦃ r => ∀ i ≤ k.val, Suf x r k.val i ⦄ := by
  unfold u2rs.search.Search.ax1d_best_loop0
  apply loop.spec_decr_nat (fun p => p.2.val)
    (fun p => p.2.val ≤ k.val ∧ ∀ i, p.2.val ≤ i → i ≤ k.val → Suf x p.1 k.val i)
  case hBody =>
    rintro ⟨d, j⟩ ⟨hj, inv⟩
    simp only at hj inv ⊢
    unfold u2rs.search.Search.ax1d_best_loop0.body
    by_cases hlt : j > 0#usize
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have j0 : j.val = 0 := by
        have : ¬ (0#usize).val < j.val := hlt
        have v0 : (0#usize).val = 0 := by simp
        omega
      exact fun i hi => inv i (by omega) hi
    simp only [hlt, ite_true]
    have j0 : 0 < j.val := by
      have h : (0#usize).val < j.val := hlt
      have v0 : (0#usize).val = 0 := by simp
      omega
    have h1u : (1#usize).val = 1 := by simp
    obtain ⟨j1, ej, vj⟩ : ∃ i : Std.Usize, j - 1#usize = ok i ∧ i.val = j.val - 1 := by
      obtain ⟨r, hr, e⟩ := wp_spec_to_exists
        (Std.Usize.sub_spec (x := j) (y := 1#usize) (show (1#usize).val ≤ j.val by omega))
      exact ⟨r, hr, by omega⟩
    obtain ⟨j2, ej2, vj2⟩ := usize_succ1 j1 (by omega)
    have j2j : j2.val = j.val := by omega
    rw [ej, bind_ok, idx225 x.scr.aa j1 (by omega), bind_ok, ej2, bind_ok, idx226' d j2 (by omega), bind_ok]
    have nxt := inv j2.val (by omega) (by omega)
    have gd := hl.good j1.val (by omega)
    have av : (x.scr.aa.val[j1.val]!).val = Av x j1.val := rfl
    have rng : Av x j1.val = 1048576 ∨ (-32 ≤ Av x j1.val ∧ Av x j1.val ≤ 95) := gd.2.1
    have pick : ∃ v : Std.I32, (if x.scr.aa.val[j1.val]! > d.val[j2.val]! then ok (x.scr.aa.val[j1.val]!)
          else ok (d.val[j2.val]!)) = ok v ∧ v.val = max (Av x j1.val) ((d.val[j2.val]!).val) := by
      by_cases c : x.scr.aa.val[j1.val]! > d.val[j2.val]!
      · refine ⟨_, by rw [if_pos c], ?_⟩
        have : (d.val[j2.val]!).val < Av x j1.val := c
        rw [av]; omega
      · refine ⟨d.val[j2.val]!, by rw [if_neg c], ?_⟩
        have : ¬ (d.val[j2.val]!).val < Av x j1.val := c
        omega
    obtain ⟨v, ev, vv⟩ := pick
    obtain ⟨d', ed, vd⟩ := upd226' d j1 v (by omega)
    rw [ev, bind_ok, ed, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, fun i hi1 hi2 => ?_⟩, by omega⟩
    by_cases e : i = j1.val
    · have ee : d'.val[i]! = v := by rw [vd i (by omega), if_pos e]
      unfold Suf
      rw [ee, vv]
      refine ⟨?_, fun M hM hall => ?_⟩
      · have := nxt.1
        omega
      · have h1 := hall j1.val (by omega) (by omega)
        have h2 := nxt.2 M hM (fun t t1 t2 => hall t (by omega) t2)
        omega
    · have ee : d'.val[i]! = d.val[i]! := by rw [vd i (by omega), if_neg e]
      have := inv i (by omega) hi2
      unfold Suf at this ⊢
      rw [ee]
      exact this
  case hInv =>
    refine ⟨le_refl _, fun i hi1 hi2 => ?_⟩
    have e : i = k.val := by
      have : k.val ≤ i := hi1
      omega
    rw [e]
    unfold Suf
    rw [ha]
    exact ⟨Or.inl rfl, fun M hM _ => hM⟩

section
variable {s : Srch} {w : List Nat} {H T : Nat} (hN : TNode s w H T)
include hN

theorem best_spec (x : Srch) (q : Nat) (hq : q < 3) (k : Std.Usize) (hk : k.val ≤ 224)
    (hl : Lst w H T q x k.val) (c0 ct l h : Std.I32) (h0 : c0.val = crd q (vtx w H))
    (ht : ct.val = crd q (vtx w (w.length - T))) (gl : GapLevel w H T q l.val) (gh : GapLevel w H T q h.val)
    (l0 : l.val ≤ c0.val) (h0' : c0.val ≤ h.val) (lt : l.val ≤ ct.val) (ht' : ct.val ≤ h.val) :
    u2rs.search.Search.ax1d_best x k c0 ct l h ⦃ r => r.1.val ≤ gq w H T q ∧
      ∃ suf, r.2 = { x with scr := { x.scr with suf := suf } } ⦄ := by
  have hgap := hN.gap
  have lb := hN.gapLevel_bnd hq gl
  have hb := hN.gapLevel_bnd hq gh
  -- the lowest and the highest level of the gap
  set S := (Finset.Icc H (w.length - T)).image (fun t => crd q (vtx w t)) with hS
  have Sne : S.Nonempty := ⟨_, Finset.mem_image.2 ⟨H, Finset.mem_Icc.2 ⟨le_refl _, by omega⟩, rfl⟩⟩
  have inS : ∀ v, GapLevel w H T q v → v ∈ S := by
    rintro v ⟨t, a, b, rfl⟩
    exact Finset.mem_image.2 ⟨t, Finset.mem_Icc.2 ⟨a, b⟩, rfl⟩
  have ofS : ∀ v ∈ S, GapLevel w H T q v := by
    intro v hv
    obtain ⟨t, a, e⟩ := Finset.mem_image.1 hv
    rw [Finset.mem_Icc] at a
    exact ⟨t, a.1, a.2, e⟩
  set vmin := S.min' Sne with hvmin
  set vmax := S.max' Sne with hvmax
  have gmin : GapLevel w H T q vmin := ofS _ (S.min'_mem Sne)
  have gmax : GapLevel w H T q vmax := ofS _ (S.max'_mem Sne)
  have bmin := hN.gapLevel_bnd hq gmin
  have bmax := hN.gapLevel_bnd hq gmax
  have le_min : ∀ v, GapLevel w H T q v → vmin ≤ v ∧ v ≤ vmax := fun v hv =>
    ⟨S.min'_le _ (inS v hv), S.le_max' _ (inS v hv)⟩
  have gc0 : GapLevel w H T q c0.val := by rw [h0]; exact ⟨H, le_refl _, by omega, rfl⟩
  have gct : GapLevel w H T q ct.val := by rw [ht]; exact ⟨w.length - T, by omega, le_refl _, rfl⟩
  have key : L42.trav c0.val ct.val vmin vmax ≤ gq w H T q := by
    rw [h0, ht]
    exact hN.trav_le_gap hq gmin gmax (by rw [← h0]; exact (le_min _ gc0).1) (by rw [← h0]; exact (le_min _ gc0).2)
      (by rw [← ht]; exact (le_min _ gct).1) (by rw [← ht]; exact (le_min _ gct).2)
  -- the split index
  have hQ : ∃ i, i = k.val ∨ (i < k.val ∧ Bv x i < vmin) := ⟨k.val, Or.inl rfl⟩
  set i0 := Nat.find hQ with hi0
  have i0k : i0 ≤ k.val := Nat.find_min' hQ (Or.inl rfl)
  have below : ∀ i < i0, vmin ≤ Bv x i := by
    intro i hi
    have := Nat.find_min hQ hi
    push_neg at this
    exact this.2 (by omega)
  have above : ∀ j, i0 ≤ j → j < k.val → Av x j ≤ vmax := by
    intro j hij hjk
    have bi : Bv x i0 < vmin := by
      rcases Nat.find_spec hQ with e | ⟨_, b⟩
      · omega
      · exact b
    have bj : Bv x j < vmin := lt_of_le_of_lt (hl.mono_b i0 j hij hjk) bi
    obtain ⟨_, _, v, gv, o⟩ := hl.good j hjk
    have := le_min v gv
    rcases o with o | o <;> omega
  unfold u2rs.search.Search.ax1d_best
  obtain ⟨big, hbig⟩ : ∃ b : Std.I32, b = 1048576#i32 := ⟨_, rfl⟩
  have vbig : big.val = 1048576 := by rw [hbig]; rfl
  obtain ⟨nb, en, vn⟩ : ∃ nb : Std.I32, (-. big) = ok nb ∧ nb.val = -1048576 := by
    rw [hbig]; exact ⟨(-1048576)#i32, rfl, rfl⟩
  have eshl : (1#i32 <<< 20#i32) = ok big := by rw [hbig]; exact shl20a
  obtain ⟨a, ea, va⟩ := upd226' x.scr.suf k nb (by omega)
  have e1 : u2rs.search.Search.ax1d_best_loop0 x.scr.aa a k ⦃ r => ∀ i ≤ k.val, Suf x r k.val i ⦄ :=
    suf_spec w H T q x k hk hl a (by rw [va _ (by omega), if_pos rfl]; exact vn)
  show WP.spec (do
    let big ← 1#i32 <<< 20#i32
    let i ← -. big
    let a ← Array.update x.scr.suf k i
    let a1 ← u2rs.search.Search.ax1d_best_loop0 x.scr.aa a k
    let best ← u2rs.search.Search.ax1d_best_loop1 x.scr.bb a1 k c0 ct l h big big 0#usize false
    ok (best, { x with scr := { x.scr with suf := a1 } })) _
  rw [eshl, bind_ok, en, bind_ok, ea, bind_ok]
  apply WP.spec_bind e1
  intro suf hsuf
  unfold u2rs.search.Search.ax1d_best_loop1
  apply WP.spec_bind (loop.spec_decr_nat (fun p => (k.val + 1 - p.2.1.val) + (if p.2.2 = true then 0 else 1))
    (fun p => p.2.1.val ≤ k.val + 1 ∧ (if p.2.2 = true then p.1.val ≤ gq w H T q
      else (p.2.1.val ≤ i0 ∨ p.1.val ≤ gq w H T q)))
    (post := fun r : Std.I32 => r.val ≤ gq w H T q)
    _ (big, 0#usize, false) ?body ⟨by simp, by
      have v0 : (0#usize).val = 0 := by simp
      simp only [Bool.false_eq_true, ite_false]
      exact Or.inl (by rw [v0]; omega)⟩)
  case body =>
    rintro ⟨best, i, dn⟩ ⟨hi, inv⟩
    simp only at hi inv ⊢
    unfold u2rs.search.Search.ax1d_best_loop1.body
    by_cases hle : i <= k
    swap
    · simp only [hle, ite_false, WP.spec_ok]
      have : ¬ i.val ≤ k.val := hle
      cases dn
      · simp only [Bool.false_eq_true, ite_false] at inv
        rcases inv with c | c
        · omega
        · exact c
      · simpa using inv
    simp only [hle, ite_true]
    have hik : i.val ≤ k.val := hle
    cases dn
    swap
    · simp only [ite_true, WP.spec_ok]
      simpa using inv
    simp only [Bool.false_eq_true, ite_false] at inv ⊢
    have h1u : (1#usize).val = 1 := by simp
    have v0 : (0#usize).val = 0 := by simp
    -- the lower end of this candidate
    have low : ∃ l2 : Std.I32, (if i = 0#usize then ok l else do
          let i1 ← i - 1#usize
          Array.index_usize x.scr.bb i1) = ok l2 ∧
        (l2.val = -1048576 ∨ (-32 ≤ l2.val ∧ l2.val ≤ 31)) ∧ (i.val ≤ i0 → vmin ≤ l2.val) := by
      by_cases i00 : i = 0#usize
      · refine ⟨l, by rw [if_pos i00], Or.inr (by omega), fun _ => (le_min _ gl).1⟩
      have ip : 0 < i.val := by
        rcases Nat.eq_zero_or_pos i.val with c | c
        · exact absurd (UScalar.eq_of_val_eq (by rw [c, v0])) i00
        · exact c
      obtain ⟨i1, ei, vi⟩ : ∃ i1 : Std.Usize, i - 1#usize = ok i1 ∧ i1.val = i.val - 1 := by
        obtain ⟨r, hr, e⟩ := wp_spec_to_exists
          (Std.Usize.sub_spec (x := i) (y := 1#usize) (show (1#usize).val ≤ i.val by omega))
        exact ⟨r, hr, by omega⟩
      refine ⟨x.scr.bb.val[i1.val]!, by rw [if_neg i00, ei, bind_ok, idx225 x.scr.bb i1 (by omega)],
        (hl.good i1.val (by omega)).1, fun c => below i1.val (by omega)⟩
    obtain ⟨l2, el, rl2, ml2⟩ := low
    rw [el, bind_ok, en, bind_ok]
    by_cases hneg : l2 <= nb
    · rw [if_pos hneg, WP.spec_ok]
      dsimp only
      have hneg' : l2.val ≤ nb.val := hneg
      have : best.val ≤ gq w H T q := by
        rcases inv with c | c
        · have := ml2 c; omega
        · exact c
      refine ⟨⟨hi, by simpa using this⟩, ?_⟩
      simp only [Bool.false_eq_true, ite_false, ite_true]; omega
    rw [if_neg hneg]
    have hneg' : ¬ l2.val ≤ nb.val := hneg
    have rl : -32 ≤ l2.val ∧ l2.val ≤ 31 := by rcases rl2 with c | c <;> omega
    rw [idx226' suf i (by omega), bind_ok]
    have sf := hsuf i.val hik
    have cand : ∃ b1 : Std.I32, (if suf.val[i.val]! < big then do
          let h2 ← u2rs.cfg.imax (suf.val[i.val]!) h
          let b ← u2rs.cfg.trav c0 ct l2 h2
          if b < best then ok b else ok best
        else ok best) = ok b1 ∧ b1.val ≤ best.val ∧ (i.val = i0 → b1.val ≤ gq w H T q) := by
      have atsplit : i.val = i0 → (suf.val[i.val]!).val ≤ vmax := fun e =>
        sf.2 vmax (by omega) (fun j j1 j2 => above j (by omega) j2)
      by_cases c : suf.val[i.val]! < big
      swap
      · refine ⟨best, by rw [if_neg c], le_refl _, fun e => ?_⟩
        have : ¬ (suf.val[i.val]!).val < big.val := c
        have := atsplit e
        omega
      have c' : (suf.val[i.val]!).val < big.val := c
      obtain ⟨h2, eh, vh⟩ := wp_spec_to_exists (imax_spec (suf.val[i.val]!) h)
      have rh : -100 ≤ h2.val ∧ h2.val ≤ 100 := by
        have := sf.1
        omega
      have c0b := hN.gapLevel_bnd hq gc0
      have ctb := hN.gapLevel_bnd hq gct
      obtain ⟨b, eb, vb⟩ := wp_spec_to_exists (trav_spec c0 ct l2 h2 (by omega) (by omega) (by omega) rh)
      have vb' : b.val = L42.trav c0.val ct.val l2.val h2.val := vb
      have bnd : i.val = i0 → b.val ≤ gq w H T q := by
        intro e
        have s1 := atsplit e
        have s2 := ml2 (by omega)
        have s3 := (le_min _ gh).2
        rw [vb']
        exact le_trans (trav_mono _ _ _ _ _ _ s2 (by omega)) key
      by_cases d : b < best
      · have d' : b.val < best.val := d
        exact ⟨b, by rw [if_pos c, eh, bind_ok, eb, bind_ok, if_pos d], by omega, bnd⟩
      · have d' : ¬ b.val < best.val := d
        refine ⟨best, by rw [if_pos c, eh, bind_ok, eb, bind_ok, if_neg d], le_refl _, fun e => ?_⟩
        have := bnd e
        omega
    obtain ⟨b1, eb1, b1le, b1g⟩ := cand
    obtain ⟨i', ei, vi⟩ := usize_succ1 i (by omega)
    rw [eb1, bind_ok, ei, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, ?_⟩, ?_⟩
    · simp only [Bool.false_eq_true, ite_false]
      rcases inv with c | c
      · by_cases e : i.val = i0
        · exact Or.inr (b1g e)
        · exact Or.inl (by omega)
      · exact Or.inr (by omega)
    · simp only [Bool.false_eq_true, ite_false]; omega
  intro best hbest
  rw [WP.spec_ok]
  exact ⟨hbest, suf, rfl⟩

/-- **`need3_ax1d` keeps the need within the gap.** -/
theorem need3_ax1d_spec (li np : Std.Usize) (hp : PreOK s w H T li np) (hm : MultiOK s w H T li np)
    (c0 ct l h tq : Array Std.I32 3#usize) (box : Box w H T c0 ct l h)
    (htq : ∀ q < 3, 0 ≤ (tq.val[q]!).val ∧ (tq.val[q]!).val ≤ gq w H T q) :
    u2rs.search.Search.need3_ax1d s c0 ct l h tq li np ⦃ r => (∃ d, r.2 = { s with scr := d }) ∧
      ∀ q < 3, 0 ≤ (r.1.val[q]!).val ∧ (r.1.val[q]!).val ≤ gq w H T q ⦄ := by
  unfold u2rs.search.Search.need3_ax1d u2rs.search.Search.need3_ax1d_loop
  apply loop.spec_decr_nat (fun p => 3 - p.2.2.val)
    (fun p => p.2.2.val ≤ 3 ∧ (∃ d, p.1 = { s with scr := d }) ∧
      ∀ q < 3, 0 ≤ (p.2.1.val[q]!).val ∧ (p.2.1.val[q]!).val ≤ gq w H T q)
  case hBody =>
    rintro ⟨x, t, q⟩ ⟨hq3, ⟨d, hx⟩, inv⟩
    simp only at hq3 hx inv ⊢
    unfold u2rs.search.Search.need3_ax1d_loop.body
    by_cases hlt : q < 3#usize
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨⟨d, hx⟩, inv⟩
    simp only [hlt, ite_true]
    have hq : q.val < 3 := hlt
    have get : ∀ (a : Array Std.I32 3#usize), Array.index_usize a q = ok (a.val[q.val]!) := by
      intro a
      have la : a.val.length = 3 := a.property
      obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec a q (show q.val < a.val.length by omega))
      rw [hr, e, ← U2rs.gb _ _ (by omega)]
    rw [get l, bind_ok, get h, bind_ok]
    have hNx : TNode x w H T := by
      rw [hx]; exact ⟨hN.surv, hN.lenMax, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
    have hpx : PreOK x w H T li np := by
      rw [hx]; exact ⟨hp.hli, hp.hnp, hp.hoi0, hp.hoi1, hp.single, hp.ray⟩
    have hmx : MultiOK x w H T li np := by rw [hx]; exact hm
    have lh : (l.val[q.val]!).val ≤ (h.val[q.val]!).val := le_trans (box.l0 _ hq) (box.h0' _ hq)
    apply WP.spec_bind (collect_spec hNx q li np hq hpx hmx _ _ (box.hl _ hq) (box.hh _ hq) lh)
    rintro ⟨k, x1⟩ ⟨hk, ⟨bb, aa, hx1⟩, lst⟩
    dsimp only at hk hx1 lst
    have knp := hp.hnp
    have hx1' : ∃ d, x1 = { s with scr := d } := ⟨_, by rw [hx1, hx]; rfl⟩
    have h1u : (1#usize).val = 1 := by simp
    obtain ⟨q1, eq1, vq1⟩ := usize_succ1 q (by omega)
    show WP.spec (ite (k != 0#usize) _ _) _
    by_cases hk0 : (k != 0#usize) = true
    swap
    · rw [if_neg hk0, eq1, bind_ok, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, hx1', inv⟩, by omega⟩
    rw [if_pos hk0, get c0, bind_ok, get ct, bind_ok]
    have hNx1 : TNode x1 w H T := by
      obtain ⟨d', e⟩ := hx1'
      rw [e]; exact ⟨hN.surv, hN.lenMax, hN.gap, hN.hn, hN.hhd, hN.htl, hN.hcnt⟩
    apply WP.spec_bind (best_spec hNx1 x1 q.val hq k (by omega) lst _ _ _ _ (box.h0 _ hq) (box.ht _ hq)
      (box.hl _ hq) (box.hh _ hq) (box.l0 _ hq) (box.h0' _ hq) (box.lt _ hq) (box.ht' _ hq))
    rintro ⟨best, x2⟩ ⟨hbest, suf, hx2⟩
    dsimp only at hbest hx2
    have hx2' : ∃ d, x2 = { s with scr := d } := by
      obtain ⟨d', e⟩ := hx1'
      exact ⟨_, by rw [hx2, e]⟩
    show WP.spec (do
      let i4 ← Array.index_usize t q
      if best > i4 then do
        let a ← Array.update t q best
        let q1 ← q + 1#usize
        ok (ControlFlow.cont (β := Array Std.I32 3#usize × Srch) (x2, a, q1))
      else do
        let q1 ← q + 1#usize
        ok (ControlFlow.cont (x2, t, q1))) _
    rw [get t, bind_ok]
    by_cases hb : best > t.val[q.val]!
    swap
    · rw [if_neg hb, eq1, bind_ok, WP.spec_ok]
      dsimp only
      exact ⟨⟨by omega, hx2', inv⟩, by omega⟩
    rw [if_pos hb]
    have lt : t.val.length = 3 := t.property
    obtain ⟨t', et, vt⟩ := wp_spec_to_exists (Array.update_spec t q best (show q.val < t.val.length by omega))
    rw [et, bind_ok, eq1, bind_ok, WP.spec_ok]
    dsimp only
    have hb' : (t.val[q.val]!).val < best.val := hb
    refine ⟨⟨by omega, hx2', fun j hj => ?_⟩, by omega⟩
    rw [vt, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
    split
    · rename_i e
      have := (inv q.val hq).1
      rw [e]
      exact ⟨by omega, hbest⟩
    · exact inv j hj
  case hInv => exact ⟨by simp, ⟨s.scr, rfl⟩, htq⟩

/-- **`aot_ok` of rcFast never cuts**, whatever `-aotc`, `-aotp` and `-ax1d` are. -/
theorem aot_ok_full_spec (li nn : Std.Usize) (hp : PreOK s w H T li nn) (hm : MultiOK s w H T li nn)
    (hcdef : s.c.aotc = true → ∀ q < 3, (s.cdef.val[q]!).val ≤ gq w H T q)
    (hplane : s.c.aotp = true → s.c.prime = true → ∀ q < 3, PlaneState s w H T q) :
    u2rs.search.Search.aot_ok s li nn ⦃ r => r.1 = true ∧
      ∃ d l, r.2 = { s with scr := d, aot_l := l } ∧ ∀ j < 3, (l.val[j]!).val ≤ (countAxis j w : Int) ⦄ :=
  aot_ok_of_need3 hN li nn (need3_gap_spec hN li nn hp hm
    (fun _ c0 ct l h tq box htq => need3_ax1d_spec hN li nn hp hm c0 ct l h tq box htq)) hcdef hplane

end

end U2rs.Travel
