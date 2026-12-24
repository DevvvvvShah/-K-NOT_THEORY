import U2rs.Proofs.Update2Split
import U2rs.Proofs.Push
import U2rs.Proofs.Psi
import U2rs.Proofs.Update2.Part1

/-! Part 2 of 3 of `U2rs.Proofs.Update2` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result
namespace U2rs

/-- Frame of `update2` at depth `t`: every field needed by `Rel`, `Inv`, `LaOk`, `FaOk`, and
`step_pop` is unchanged (including `cdef` and `zr4`, which `update2` never touches); only `obs`
at indices `≥ s.nobs`, `nobs`, `pend` at row `t`, `npend` at index `t`, `nwit`, `aot_l`, `gw`,
and `st` may change. -/
structure Update2Frame (s s2 : Srch) (t : Nat) : Prop where
  c : s2.c = s.c
  allowed : s2.allowed = s.allowed
  occ : s2.occ = s.occ
  cinf : s2.cinf = s.cinf
  cobl : s2.cobl = s.cobl
  pb : s2.pb = s.pb
  lb : s2.lb = s.lb
  nh : s2.nh = s.nh
  nt : s2.nt = s.nt
  cnt : s2.cnt = s.cnt
  fa : s2.fa = s.fa
  la : s2.la = s.la
  hd : s2.hd = s.hd
  tl : s2.tl = s.tl
  cdef : s2.cdef = s.cdef
  zr4 : s2.zr4 = s.zr4
  rayidx : s2.rayidx = s.rayidx
  nlo : s2.nlo = s.nlo
  nhi : s2.nhi = s.nhi
  obs_len : s2.obs.val.length = s.obs.val.length
  obs_old : ∀ o (h1 : o < s2.obs.val.length) (h2 : o < s.obs.val.length),
    o < s.nobs.val → s2.obs.val[o] = s.obs.val[o]
  nobs_ge : s.nobs.val ≤ s2.nobs.val
  pend_len : s2.pend.val.length = s.pend.val.length
  pend_old : ∀ j, j ≠ t → s2.pend.val[j]! = s.pend.val[j]!
  npend_old : ∀ j, j ≠ t → s2.npend.val[j]! = s.npend.val[j]!

theorem Update2Frame.refl (s : Srch) (t : Nat) : Update2Frame s s t :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl,
   rfl, rfl, fun _ _ _ _ => rfl, le_refl _, rfl, fun _ _ => rfl, fun _ _ => rfl⟩

theorem Update2Frame.trans {s1 s2 s3 : Srch} {t : Nat}
    (h12 : Update2Frame s1 s2 t) (h23 : Update2Frame s2 s3 t) : Update2Frame s1 s3 t where
  c := h23.c.trans h12.c
  allowed := h23.allowed.trans h12.allowed
  occ := h23.occ.trans h12.occ
  cinf := h23.cinf.trans h12.cinf
  cobl := h23.cobl.trans h12.cobl
  pb := h23.pb.trans h12.pb
  lb := h23.lb.trans h12.lb
  nh := h23.nh.trans h12.nh
  nt := h23.nt.trans h12.nt
  cnt := h23.cnt.trans h12.cnt
  fa := h23.fa.trans h12.fa
  la := h23.la.trans h12.la
  hd := h23.hd.trans h12.hd
  tl := h23.tl.trans h12.tl
  cdef := h23.cdef.trans h12.cdef
  zr4 := h23.zr4.trans h12.zr4
  rayidx := h23.rayidx.trans h12.rayidx
  nlo := h23.nlo.trans h12.nlo
  nhi := h23.nhi.trans h12.nhi
  obs_len := h23.obs_len.trans h12.obs_len
  obs_old := fun o h3 h1 ho => by
    have h2 : o < s2.obs.val.length := by rw [← h23.obs_len]; exact h3
    have ho2 : o < s2.nobs.val := lt_of_lt_of_le ho h12.nobs_ge
    exact (h23.obs_old o h3 h2 ho2).trans (h12.obs_old o h2 h1 ho)
  nobs_ge := le_trans h12.nobs_ge h23.nobs_ge
  pend_len := h23.pend_len.trans h12.pend_len
  pend_old := fun j hj => (h23.pend_old j hj).trans (h12.pend_old j hj)
  npend_old := fun j hj => (h23.npend_old j hj).trans (h12.npend_old j hj)

/-- Projection of `Update2Frame` to the 7-field frame expected by `push_pop_head`/`push_pop_tail`. -/
theorem Update2Frame.to_push_pop {s s2 : Srch} {t : Nat} (h : Update2Frame s s2 t) :
    s2.occ = s.occ ∧ s2.cinf = s.cinf ∧ s2.nh = s.nh ∧ s2.nt = s.nt ∧ s2.cnt = s.cnt ∧
      s2.fa = s.fa ∧ s2.la = s.la :=
  ⟨h.occ, h.cinf, h.nh, h.nt, h.cnt, h.fa, h.la⟩

theorem Update2Frame.preserves_rel {s s2 : Srch} {occ : _root_.Array Bool} {st : L42.St} {N t : Nat}
    (hF : Update2Frame s s2 t) (hR : Rel s occ st N) : Rel s2 occ st N where
  hN := by rw [hF.c]; exact hR.hN
  hH := by rw [hF.nh]; exact hR.hH
  hT := by rw [hF.nt]; exact hR.hT
  hHT := hR.hHT
  hp_len := hR.hp_len
  tp_len := hR.tp_len
  hd_len := hR.hd_len
  td_len := hR.td_len
  hd_small := hR.hd_small
  td_small := hR.td_small
  hp := by rw [hF.pb]; exact hR.hp
  tp := by rw [hF.pb]; exact hR.tp
  hd := by rw [hF.lb]; exact hR.hd
  td := by rw [hF.lb]; exact hR.td
  cx := by rw [hF.cnt]; exact hR.cx
  cy := by rw [hF.cnt]; exact hR.cy
  cz := by rw [hF.cnt]; exact hR.cz
  occR := by rw [hF.occ]; exact hR.occR
  alw := by rw [hF.allowed]; exact hR.alw
  cinfR := by rw [hF.cinf, hF.occ, hF.allowed]; exact hR.cinfR

theorem Update2Frame.preserves_laOk {s s2 : Srch} {st : L42.St} {t : Nat}
    (hF : Update2Frame s s2 t) (h : LaOk s st) : LaOk s2 st := by
  unfold LaOk; rw [hF.la]; exact h

theorem Update2Frame.preserves_faOk {s s2 : Srch} {st : L42.St} {t : Nat}
    (hF : Update2Frame s s2 t) (h : FaOk s st) : FaOk s2 st := by
  unfold FaOk; rw [hF.fa]; exact h

/-- Frame of `gwalk3` (Surface D item 10): changes only `gw` and `st`, restores `cinf`, and
changes nothing else (the epoch counters may grow without a bound). -/
structure WalkFrame (s1 s2 : Srch) : Prop where
  c : s2.c = s1.c
  allowed : s2.allowed = s1.allowed
  occ : s2.occ = s1.occ
  cinf : s2.cinf = s1.cinf
  cobl : s2.cobl = s1.cobl
  pb : s2.pb = s1.pb
  lb : s2.lb = s1.lb
  nh : s2.nh = s1.nh
  nt : s2.nt = s1.nt
  cnt : s2.cnt = s1.cnt
  fa : s2.fa = s1.fa
  la : s2.la = s1.la
  obs : s2.obs = s1.obs
  nobs : s2.nobs = s1.nobs
  pend : s2.pend = s1.pend
  npend : s2.npend = s1.npend
  hd : s2.hd = s1.hd
  tl : s2.tl = s1.tl
  cdef : s2.cdef = s1.cdef
  zr4 : s2.zr4 = s1.zr4
  rayidx : s2.rayidx = s1.rayidx
  nlo : s2.nlo = s1.nlo
  nhi : s2.nhi = s1.nhi
  aot_l : s2.aot_l = s1.aot_l

theorem WalkFrame.to_update2Frame {s1 s2 : Srch} (h : WalkFrame s1 s2) (t : Nat) :
    Update2Frame s1 s2 t where
  c := h.c
  allowed := h.allowed
  occ := h.occ
  cinf := h.cinf
  cobl := h.cobl
  pb := h.pb
  lb := h.lb
  nh := h.nh
  nt := h.nt
  cnt := h.cnt
  fa := h.fa
  la := h.la
  hd := h.hd
  tl := h.tl
  cdef := h.cdef
  zr4 := h.zr4
  rayidx := h.rayidx
  nlo := h.nlo
  nhi := h.nhi
  obs_len := by rw [h.obs]
  obs_old := fun o _ _ _ => by simp only [h.obs]
  nobs_ge := by rw [h.nobs]
  pend_len := by rw [h.pend]
  pend_old := fun j _ => by rw [h.pend]
  npend_old := fun j _ => by rw [h.npend]

theorem WalkFrame.inv {s1 s2 : Srch} (hI : Inv s1) (h : WalkFrame s1 s2) : Inv s2 where
  occ_len := by rw [h.occ]; exact hI.occ_len
  cinf_len := by rw [h.cinf]; exact hI.cinf_len
  allowed_len := by rw [h.allowed]; exact hI.allowed_len
  n_rng := by rw [h.c]; exact hI.n_rng
  nh_rng := by rw [h.nh]; exact hI.nh_rng
  nt_rng := by rw [h.nt]; exact hI.nt_rng
  nht_rng := by rw [h.nh, h.nt, h.c]; exact hI.nht_rng
  cnt_rng := by rw [h.cnt]; exact hI.cnt_rng
  pos_ok := by rw [h.nh, h.nt, h.pb, h.allowed]; exact hI.pos_ok
  pos_dist := by rw [h.nh, h.nt, h.pb]; exact hI.pos_dist
  nobs_rng := by rw [h.nobs]; exact hI.nobs_rng

/-! ### Monotonicity of `addCurtain` / `addCorner` and preservation under `AddPost` -/

theorem addCurtain_sub {occ : _root_.Array Bool} {nx d : Nat} {isTail : Bool} {L V : List Nat}
    {pend0 P1 : List (List Nat)}
    (h : L42.addCurtain occ nx d isTail L V pend0 = some P1) : ∀ ob ∈ pend0, ob ∈ P1 := by
  unfold L42.addCurtain at h
  cases hfoa : L42.firstOnAxis (ax d) L 0 with
  | none =>
    simp only [hfoa, Option.some.injEq] at h
    subst h
    exact fun _ hob => hob
  | some pa =>
    simp only [hfoa] at h
    split at h
    · cases hco : L42.curtainOb occ nx (if isTail then d else pa.2) ((V.drop 1).take (pa.1 - 1)) with
      | none => simp only [hco, Option.some.injEq] at h; subst h; exact fun _ hob => hob
      | some ob =>
        cases ob with
        | nil => simp only [hco] at h; cases h
        | cons a tl => simp only [hco, Option.some.injEq] at h; subst h; intro x hx; simp [hx]
    · simp only [Option.some.injEq] at h; subst h; exact fun _ hob => hob

theorem addCorner_sub {occ : _root_.Array Bool} {nx : Nat} {cs : Option Nat}
    {pend0 P1 : List (List Nat)}
    (h : L42.addCorner occ nx cs pend0 = some P1) : ∀ ob ∈ pend0, ob ∈ P1 := by
  unfold L42.addCorner at h
  cases cs with
  | none =>
    simp only [Option.some.injEq] at h
    subst h
    exact fun _ hob => hob
  | some x =>
    dsimp only at h
    split at h
    · simp only [Option.some.injEq] at h; subst h; exact fun _ hob => hob
    · split at h
      · simp only [Option.some.injEq] at h; subst h; intro ob hob; simp [hob]
      · cases h

theorem AddPost.inv {s s' : Srch} {t nn nn' : Std.Usize} {P1 : List (List Nat)}
    (hI : Inv s) (hAdd : AddPost s s' t nn nn' P1) (hlen : s'.obs.val.length ≤ 224) :
    Inv s' := by
  obtain ⟨hs', -, -, hcase⟩ := hAdd
  have hnobs' : s'.nobs.val ≤ 224 := by
    rcases hcase with ⟨-, he, -⟩ | ⟨-, hinc, -, -, -, h, -⟩
    · rw [he]; exact hI.nobs_rng
    · omega
  exact
    { occ_len := by rw [hs']; exact hI.occ_len
      cinf_len := by rw [hs']; exact hI.cinf_len
      allowed_len := by rw [hs']; exact hI.allowed_len
      n_rng := by rw [hs']; exact hI.n_rng
      nh_rng := by rw [hs']; exact hI.nh_rng
      nt_rng := by rw [hs']; exact hI.nt_rng
      nht_rng := by rw [hs']; exact hI.nht_rng
      cnt_rng := by rw [hs']; exact hI.cnt_rng
      pos_ok := by rw [hs']; exact hI.pos_ok
      pos_dist := by rw [hs']; exact hI.pos_dist
      nobs_rng := hnobs' }

theorem AddPost.pendRel {s s' : Srch} {t nn nn' : Std.Usize} {P0 P1 : List (List Nat)}
    (hPR : PendRel s.obs s.pend t.val nn.val P0)
    (hLt : PendLtNobs s.pend t.val nn.val s.nobs.val)
    (hSub : ∀ ob ∈ P0, ob ∈ P1)
    (hAdd : AddPost s s' t nn nn' P1) :
    PendRel s'.obs s'.pend t.val nn'.val P1 ∧
      PendLtNobs s'.pend t.val nn'.val s'.nobs.val := by
  obtain ⟨-, hobs_len, hobs_eq, hcase⟩ := hAdd
  rcases hcase with ⟨hnn', hnobs', hpend'⟩ | ⟨hnn', hnobs', -, hpend_eq, hpend_new, hslot, hwf_new, hob_new⟩
  · subst hnn'
    refine ⟨?_, ?_⟩
    · intro k hk
      rw [hpend']
      obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hPR k hk
      have hne : (pent s.pend t.val k).toNat ≠ s.nobs.val := by
        have := hLt k hk; omega
      have hlt' : (pent s.pend t.val k).toNat < s'.obs.val.length := by omega
      have hob_eq := hobs_eq _ hlt' hlt hne
      refine ⟨h0, hlt', by rw [hob_eq]; exact hwf, ob, hSub ob hob, ?_⟩
      intro x hx
      rw [hob_eq]
      exact hsite x hx
    · intro k hk
      rw [hpend', hnobs']
      exact hLt k hk
  · refine ⟨?_, ?_⟩
    · intro k hk
      by_cases hkn : k < nn.val
      · have hpe : pent s'.pend t.val k = pent s.pend t.val k := hpend_eq t.val k (Or.inr (by omega))
        rw [hpe]
        obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hPR k hkn
        have hne : (pent s.pend t.val k).toNat ≠ s.nobs.val := by
          have := hLt k hkn; omega
        have hlt' : (pent s.pend t.val k).toNat < s'.obs.val.length := by omega
        have hob_eq := hobs_eq _ hlt' hlt hne
        refine ⟨h0, hlt', by rw [hob_eq]; exact hwf, ob, hSub ob hob, ?_⟩
        intro x hx
        rw [hob_eq]
        exact hsite x hx
      · have hkeq : k = nn.val := by omega
        subst hkeq
        rw [hpend_new]
        refine ⟨by omega, ?_, ?_, ?_⟩
        · simpa using hslot
        · simpa using hwf_new
        · obtain ⟨ob, hob, hsite⟩ := hob_new
          exact ⟨ob, hob, fun x hx => by simpa using hsite x hx⟩
    · intro k hk
      by_cases hkn : k < nn.val
      · have hpe : pent s'.pend t.val k = pent s.pend t.val k := hpend_eq t.val k (Or.inr (by omega))
        rw [hpe]
        have := hLt k hkn
        omega
      · have hkeq : k = nn.val := by omega
        subst hkeq
        rw [hpend_new]
        omega

theorem AddPost.frame {s s' : Srch} {t nn nn' : Std.Usize} {P1 : List (List Nat)}
    (hAdd : AddPost s s' t nn nn' P1) : Update2Frame s s' t.val := by
  obtain ⟨hs', hobs_len, hobs_eq, hcase⟩ := hAdd
  have hnobs_ge : s.nobs.val ≤ s'.nobs.val := by
    rcases hcase with ⟨-, he, -⟩ | ⟨-, he, -⟩
    · rw [he]
    · omega
  have hpend_len : s'.pend.val.length = s.pend.val.length := by
    rcases hcase with ⟨-, -, he⟩ | ⟨-, -, hl, -⟩
    · rw [he]
    · exact hl
  have hpend_old : ∀ j, j ≠ t.val → s'.pend.val[j]! = s.pend.val[j]! := by
    intro j hj
    rcases hcase with ⟨-, -, he⟩ | ⟨-, -, -, hpe, -⟩
    · rw [he]
    · apply Std.Array.ext
      have hl1 : (s'.pend.val[j]!).val.length = 224 := by simp
      have hl2 : (s.pend.val[j]!).val.length = 224 := by simp
      refine list_ext_bang (by omega) (fun k hk => ?_)
      apply IScalar.eq_of_val_eq
      exact hpe j k (Or.inl hj)
  exact
    { c := by rw [hs']
      allowed := by rw [hs']
      occ := by rw [hs']
      cinf := by rw [hs']
      cobl := by rw [hs']
      pb := by rw [hs']
      lb := by rw [hs']
      nh := by rw [hs']
      nt := by rw [hs']
      cnt := by rw [hs']
      fa := by rw [hs']
      la := by rw [hs']
      hd := by rw [hs']
      tl := by rw [hs']
      cdef := by rw [hs']
      zr4 := by rw [hs']
      rayidx := by rw [hs']
      nlo := by rw [hs']
      nhi := by rw [hs']
      obs_len := hobs_len
      obs_old := fun o h1 h2 ho => hobs_eq o h1 h2 (by omega)
      nobs_ge := hnobs_ge
      pend_len := hpend_len
      pend_old := hpend_old
      npend_old := fun _ _ => by rw [hs'] }

/-! ## 4. Filter loop (`u2loop_spec`), `lt`, `upd_crank`, `upd_tau` -/

theorem mem_filter_not_contains {P0 : List (List Nat)} {nx : Nat} {ob : List Nat}
    (hob : ob ∈ P0) (hnot : nx ∉ ob) :
    ob ∈ P0.filter (fun o => !o.contains nx) := by
  rw [List.mem_filter]
  refine ⟨hob, ?_⟩
  simp [hnot]

/-- Connect `u2loop_spec`'s postcondition to `PendRel` and `PendLtNobs` on the filtered list `P_filt`. -/
theorem pendRel_of_u2loop {s : Srch} {t no nn : Std.Usize} {nx : Std.I32}
    {v : alloc.vec.Vec (Std.Array Std.I32 224#usize)} {P0 P_filt : List (List Nat)}
    (hnx0 : 0 ≤ nx.val)
    (hP0 : PendRel s.obs s.pend (t.val - 1) no.val P0)
    (hLt0 : PendLtNobs s.pend (t.val - 1) no.val s.nobs.val)
    (hfilt : ∀ ob ∈ P0, nx.val.toNat ∉ ob → ob ∈ P_filt)
    (hkeep : ∀ k < nn.val, ∃ a < no.val, pent v t.val k = pent s.pend (t.val - 1) a ∧
      ∀ h : (pent s.pend (t.val - 1) a).toNat < s.obs.val.length,
        ∀ u < (s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).cnt.val,
          ((s.obs.val[(pent s.pend (t.val - 1) a).toNat]'h).site.val[u]!) ≠ nx) :
    PendRel s.obs v t.val nn.val P_filt ∧ PendLtNobs v t.val nn.val s.nobs.val := by
  refine ⟨?_, ?_⟩
  · intro k hk
    obtain ⟨a, ha, hpe, hne⟩ := hkeep k hk
    obtain ⟨h0, hlt, hwf, ob, hob, hsite⟩ := hP0 a ha
    rw [hpe]
    refine ⟨h0, hlt, hwf, ob, hfilt ob hob ?_, hsite⟩
    intro hmem
    obtain ⟨u, hu, hux⟩ := hsite nx.val.toNat hmem
    have hneq := hne hlt u hu
    apply hneq
    apply IScalar.eq_of_val_eq
    omega
  · intro k hk
    obtain ⟨a, ha, hpe, -⟩ := hkeep k hk
    rw [hpe]
    exact hLt0 a ha

/-- With `-crank` off (`s.c.crank = false`), `upd_crank` is a no-op returning `((true, nn), s)`. -/
theorem upd_crank_off (s : Srch) (side li : Std.I32) (t nn : Std.Usize) (e : Std.I32)
    (hcr : s.c.crank = false) :
    u2rs.search.Search.upd_crank s side li t nn e ⦃ p => p = ((true, nn), s) ⦄ := by
  unfold u2rs.search.Search.upd_crank
  rw [hcr]
  simp only [Bool.false_eq_true, ite_false, WP.spec_ok]

/-- With `-tau 0` (`s.c.tau.val = 0`), `upd_tau` is a no-op returning `((true, nn), s)`. -/
theorem upd_tau_off (s : Srch) (t : Std.Usize) (r1 : Std.I32) (nn : Std.Usize)
    (htau : s.c.tau.val = 0) :
    u2rs.search.Search.upd_tau s t r1 nn ⦃ p => p = ((true, nn), s) ⦄ := by
  have htau0 : s.c.tau = 0#i32 := IScalar.eq_of_val_eq htau
  unfold u2rs.search.Search.upd_tau
  rw [htau0]
  simp only [bne_self_eq_false, Bool.false_eq_true, ↓reduceIte, WP.spec_ok]

end U2rs
