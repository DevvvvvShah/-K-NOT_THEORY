#!/usr/bin/env python3
"""Generate frame lemmas for the Aeneas output: `python3 gwframes.py [CONFIG...]`.

For every function reachable from ROOTS that returns a search state (or the fields of one) it emits
`R self -> every ok result satisfies R`, for any R closed under `H` (equality of the listed fields), proved by the
tactic `frm` of Refine/RowsBase.lean.  Each configuration has its own namespace: a copy of RowsBase with its H, and a
generated file.  Functions in HAND write a protected field: they and their callers are left to hand-written files.
OWN holds proofs for the functions the generic tactic cannot do (recursions, loops that return all 107 fields)."""
import pathlib, re, sys
D = pathlib.Path(__file__).resolve().parents[2]/'lean/U2rs'
ALL = """c allowed occ cinf cobl pb lb nh nt cnt fa la obs nobs pend npend ws nwit tour_giveup st red out hd tl tst zr4 rayidx
tk crs cmn cmx cdef nlo nhi badl runm aot_l occ_clean dirs pos code split_depth replay_len replay collect_on collected gw
scr""".split()
# name -> (protected fields, roots, functions left out)
CONFIGS = {
  'Rows': ('nh nt gw.wi_ok gw.wi_dead'.split(), ['gw3.Search.gwalk3'], r'(copy_walk_from_cand|gw_finish|gwalk3_body|gwalk3)$'),
  'Only': ([f for f in ALL if f not in ('st', 'gw', 'cinf', 'cobl')], ['gw3.Search.gwalk3'], r'$^'),
  'Clean': ('cinf cobl gw.w_cl gw.w_ncl'.split(), ['gw3.Search.gwalk3'], r'(gw_sites|gwalk3_body|gwalk3|gwalk3_loop)(_loop\d*)*(\.body)?$'),
  # the memo epochs: every lemma also takes `hM : ClM R` (R is closed under an entry of the current epoch)
  'Ep': ('gw.gct gw.gh_ep'.split(), ['gw3.Search.gwalk3'], r'(gwalk3_body|gwalk3)$'),
  # the heuristic cache: every lemma that reaches `w_hc` also takes `hH : ClH R` (R is closed under an entry of the
  # current epoch)
  'Hc': ('gw.ghh gw.gh_ep'.split(), ['gw3.Search.gwalk3'], r'(gwalk3_body|gwalk3)$'),
  # the lengths of the Held-Karp vectors: the four functions that write them have their own lemmas
  'Ln': ('gw.w_d.val.length gw.w_bv.val.length gw.w_br.val.length'.split(), ['gw3.Search.gwalk3'],
         r'(prep_d_loop\.body|prep_b0_loop(\.body)?|w_prep_bv_loop0\.body|w_brow_loop(\.body)?|gwalk3_body|gwalk3)$'),
  # what `gw_entries` keeps: the sizes and tables that `gwalk3_body` set before it
  'En': ('cobl gw.w_k gw.w_r gw.w_tx gw.w_ty gw.w_tz gw.w_full gw.cell_c gw.w_ncl gw.keep gw.msk'.split(),
         ['gw3.Search.gw_entries'], r'$^'),
  'AotK': ([f for f in ALL if f not in ('aot_l', 'scr')], ['search.Search.aot_ok'], r'$^'),
  # `face_check` (-face) writes `nlo`, `nhi` only
  'FaceW': ([f for f in ALL if f not in ('nlo', 'nhi')], ['search.Search.face_check'], r'$^'),
  # the number of witness rows of `-hkw`, through the whole search
  'Ws': (['ws.val.length'], ['search.Search.dfs'], r'$^'),
  # `tour_ok` (-tour) writes only the witness rows, the scratch and a counter
  'TourW': ([f for f in ALL if f not in ('nwit', 'ws', 'scr', 'tour_giveup')], ['search.Search.tour_ok'], r'$^'),
  'Pre': ([f for f in ALL if f not in ('obs', 'nobs', 'pend', 'aot_l', 'scr')],
          ['search.Search.upd_curtain', 'search.Search.upd_psi', 'search.Search.aot_ok', 'search.Search.upd_crank',
           'search.Search.upd_lib'], r'$^'),
}
NAME = sys.argv[1] if len(sys.argv) > 1 else None
if NAME is None:
    import subprocess
    for n in CONFIGS: subprocess.run([sys.executable, __file__, n], check=True)
    sys.exit()
FIELDS, ROOTS, HAND = CONFIGS[NAME]
HAND = re.compile(HAND)
# functions whose proof is not the generated one
OWN = {
 'gw3.Search.keep_shift': '''theorem gw3_Search_keep_shift_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (b : Std.I32) (x : Std.U64) (y : Std.I32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.keep_shift self b x y) := by
  refine gw3.Search.keep_shift.fixpoint_induct x y (fun f => ∀ s b, R s → G (Kp.K R) (f s b)) (adm2 R _) ?_ self b h_self
  intro f ih self b h_self
  frm R (refine ih _ _ (by (kk; done)))
''',
 'gw3.Search.pad_lanes': '''theorem gw3_Search_pad_lanes_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (z : Std.Usize) (x0 : Std.I16) (y0 : Std.I16) (z0 : Std.I16) (h_self : R self) :
    G (Kp.K R) (gw3.Search.pad_lanes self z x0 y0 z0) := by
  refine gw3.Search.pad_lanes.fixpoint_induct x0 y0 z0 (fun f => ∀ s z, R s → G (Kp.K R) (f s z)) (adm2 R _) ?_ self z h_self
  intro f ih self z h_self
  frm R (refine ih _ _ (by (kk; done)))
''',
 'gw3.Search.w_h': '''theorem gw3_Search_w_h_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (q : Std.I32) (mask : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w_h self q mask) := by
  unfold gw3.Search.w_h
  refine G.ite (gw3_Search_w_hv_k hR _ _ _ h_self) ?_
  iterate 11 (refine G.pure (fun _ _ => ?_))
  refine G.ite (G.ok ⟨trivial, h_self⟩) ?_
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  exact G.ok ⟨trivial, h_self⟩
''',
 'gw3.Search.w_hc': '''theorem gw3_Search_w_hc_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (r : Std.I32) (m2 : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w_hc self r m2) := by
  unfold gw3.Search.w_hc
  iterate 8 (refine G.pure (fun _ _ => ?_))
  refine G.bindw ?_
  unfold gw3.Search.w_hc_loop
  refine G.loop (I := fun _ => True) (fun x _ => ?_) trivial
  unfold gw3.Search.w_hc_loop.body
  frm R (first | (refine G.bind (gw3_Search_w_h_k hR _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.ok ?_; refine G.ok ?_; kk; done))
''',
 'gw3.Search.w3c_memo': '''theorem gw3_Search_w3c_memo_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (key : Std.U64) (a : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w3c_memo self key a) := by
  unfold gw3.Search.w3c_memo
  iterate 3 (refine G.pure (fun _ _ => ?_))
  refine G.bindw ?_
  unfold gw3.Search.w3c_memo_loop
  refine G.loop (I := Kp.K R) (fun x hx => ?_) (by kk)
  obtain ⟨s1, h1⟩ := x
  unfold gw3.Search.w3c_memo_loop.body
  frm R (first | (refine G.ok ?_; refine G.ok ?_; kk; done))
''',
 'gw3.Search.w3_root_children': '',
 'gw3.Search.w3_children': '',
 'gw3.Search.w3_dfsc': '''theorem gw3_Search_w3_dfsc_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (q : Std.I32) (mask : Std.U32) (d : Std.Usize) (l1 : Std.I32) (l2 : Std.I32) (a : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w3_dfsc self q mask d l1 l2 a) := by
  refine (gw3.Search.w3_dfsc.mutual_fixpoint_induct
    (fun f => ∀ s q mask d l1 l2 a, R s → G (Kp.K R) (f s q mask d l1 l2 a))
    (fun f => ∀ s nb nm kd na c i d l1, R s → G (Kp.K R) (f s nb nm kd na c i d l1))
    (fun f => ∀ s nb nm kd na c i l1, R s → G (Kp.K R) (f s nb nm kd na c i l1))
    (adm7 R _) (adm9 R _) (adm8 R _) ?_ ?_ ?_).1 self q mask d l1 l2 a h_self
  · intro f g ihf ihg self q mask d l1 l2 a h_self
    frm R (first
      | (refine ihf _ _ _ _ _ _ _ _ _ (by (kk; done)))
      | (refine ihg _ _ _ _ _ _ _ _ (by (kk; done)))
      | (refine G.bind (gw3_Search_w3_dfsc_loop0_k hR _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)))
  · intro f g ihf ihg self nb nm kd na c i d l1 h_self
    frm R (first
      | (refine G.bind (ihf _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
      | (refine ihg _ _ _ _ _ _ _ _ _ (by (kk; done))))
  · intro f g ihf ihg self nb nm kd na c i l1 h_self
    frm R (first
      | (refine G.bind (ihf _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
      | (refine ihg _ _ _ _ _ _ _ _ (by (kk; done))))
''',
}
if NAME == 'Ep':
    PRE = '''/-- `R` is closed under a memo entry of the current epoch -/
def ClM (R : Srch → Prop) : Prop := ∀ (s s' : Srch) (i : Std.Usize) (x : search.XE), R s → x.ep = s.gw.gh_ep →
  (s'.gw.gct, s'.gw.gh_ep) = (s.gw.gct.set i x, s.gw.gh_ep) → R s'

instance : Inhabited search.XE := ⟨⟨0#u32, 0#u64, 0#u32⟩⟩

theorem idx_mut {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) :
    G (fun p => p.1 = v.val[i.val]! ∧ ∀ z, p.2 z = v.set i z) (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice α) v i) := by
  intro p h
  obtain ⟨-, h1, h2⟩ := vec_index_mut_inv h
  exact ⟨h1, fun z => congrFun h2 z⟩

theorem idx_get {α : Type} [Inhabited α] (v : alloc.vec.Vec α) (i : Std.Usize) :
    G (fun p => p = v.val[i.val]!) (alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice α) v i) := by
  intro p h
  rw [alloc.vec.Vec.index_slice_index] at h
  unfold alloc.vec.Vec.index_usize at h
  split at h
  · simp at h
  · rename_i w hw
    have hw' : v.val[i.val]? = some w := hw
    rw [← Aeneas.Std.Result.ok_injective h, List.getElem!_eq_getElem?_getD, hw']; rfl
'''
    OWN['gw3.Search.w3c_memo'] = '''theorem gw3_Search_w3c_memo_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (key : Std.U64) (a : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w3c_memo self key a) := by
  unfold gw3.Search.w3c_memo
  iterate 3 (refine G.pure (fun _ _ => ?_))
  refine G.bindw ?_
  unfold gw3.Search.w3c_memo_loop
  refine G.loop (I := fun _ => True) (fun h _ => ?_) trivial
  unfold gw3.Search.w3c_memo_loop.body
  refine G.bind (idx_get _ _) (fun e he => ?_)
  by_cases hc : (e.ep != self.gw.gh_ep) = true
  · rw [if_pos hc]
    refine G.bind (idx_mut _ _) (fun p hp => ?_)
    obtain ⟨x, b⟩ := p
    refine G.pure (fun i _ => ?_)
    refine G.ok ?_
    refine G.ok ?_
    exact ⟨trivial, hM self _ h { ep := self.gw.gh_ep, key := key, dm := a } h_self rfl (by exact Prod.ext (hp.2 _) rfl)⟩
  · rw [if_neg hc]
    have he' : e.ep = self.gw.gh_ep := by by_contra hne; exact hc (by simp only [bne_iff_ne]; exact hne)
    refine G.ite ?_ ?_
    · refine G.pure (fun b _ => ?_)
      refine G.ite ?_ ?_
      · refine G.ok ?_
        refine G.ok ?_
        exact ⟨trivial, h_self⟩
      · refine G.bind (idx_mut _ _) (fun p hp => ?_)
        obtain ⟨x, b⟩ := p
        refine G.ok ?_
        refine G.ok ?_
        exact ⟨trivial, hM self _ h { x with dm := a } h_self (by show x.ep = _; rw [show x = _ from hp.1, ← he]; exact he') (by exact Prod.ext (hp.2 _) rfl)⟩
    · iterate 4 (refine G.pure (fun _ _ => ?_))
      exact G.ok trivial
'''
if NAME == 'Hc':
    PRE = '''/-- `R` is closed under a cache entry of the current epoch -/
def ClH (R : Srch → Prop) : Prop := ∀ (s s' : Srch) (i : Std.Usize) (v : Std.U64), R s →
  v.val / 2 ^ 40 = s.gw.gh_ep.val &&& 16777215 → (s'.gw.ghh, s'.gw.gh_ep) = (s.gw.ghh.set i v, s.gw.gh_ep) → R s'
'''
    OWN['gw3.Search.w_hc'] = '''theorem gw3_Search_w_hc_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (r : Std.I32) (m2 : Std.U32) (h_self : R self) :
    G (Kp.K R) (gw3.Search.w_hc self r m2) := by
  intro p hp
  obtain ⟨h, s'⟩ := p
  obtain ⟨e, hw | ⟨i, v, hw, hv⟩⟩ := U2rs.WalkFinish.w_hc_write _ _ _ hp
  · exact ⟨trivial, hR self s' h_self (Prod.ext hw e)⟩
  · exact ⟨trivial, hH self s' i v h_self hv (Prod.ext hw e)⟩
'''
if NAME == 'Ws':
    OWN['search.Search.ws_set'] = '''theorem ws_set_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (i1 : Std.Usize) (q : Std.Usize) (v : Std.I32) (h_self : R self) :
    G (Kp.K R) (search.Search.ws_set self i1 q v) := by
  intro r h
  unfold search.Search.ws_set at h
  obtain ⟨⟨a, back⟩, h1, h⟩ := ok_bind_inv h
  obtain ⟨a1, -, h⟩ := ok_bind_inv h
  have e : back = _ := (vec_index_mut_inv h1).2.2
  rw [← Aeneas.Std.Result.ok_injective h]
  refine hR self _ h_self ?_
  show (back a1).val.length = self.ws.val.length
  rw [e]; simp
'''
    OWN['search.Search.hkw_take_loop.body'] = '''theorem hkw_take_loop_body_k {R : Srch → Prop} (hR : Cl R) (i1 : Std.Usize) (k : Std.Usize) (sp : Std.I32) (m2 : Std.Usize) (self : search.Search) (i : Std.Usize) (found : Bool) (h_self : R self) :
    G (fun cf => match cf with | .cont a => Kp.K R a | .done y => Kp.K R y) (search.Search.hkw_take_loop.body i1 k sp m2 self i found) := by
  intro r h
  unfold search.Search.hkw_take_loop.body at h
  have done : ∀ b : Bool, Kp.K R (b, self) := fun b => ⟨trivial, h_self⟩
  split at h
  · split at h
    · rw [← Aeneas.Std.Result.ok_injective h]; exact done _
    · obtain ⟨u, -, h⟩ := ok_bind_inv h
      split at h
      · obtain ⟨_, -, h⟩ := ok_bind_inv h
        rw [← Aeneas.Std.Result.ok_injective h]; exact ⟨h_self, trivial, trivial⟩
      · obtain ⟨_, -, h⟩ := ok_bind_inv h
        obtain ⟨_, -, h⟩ := ok_bind_inv h
        split at h
        · obtain ⟨_, -, h⟩ := ok_bind_inv h
          obtain ⟨⟨a1, back⟩, h1, h⟩ := ok_bind_inv h
          obtain ⟨a2, -, h⟩ := ok_bind_inv h
          obtain ⟨_, -, h⟩ := ok_bind_inv h
          have e : back = _ := (vec_index_mut_inv h1).2.2
          rw [← Aeneas.Std.Result.ok_injective h]
          refine ⟨hR self _ h_self ?_, trivial, trivial⟩
          show (back a2).val.length = self.ws.val.length
          rw [e]; simp
        · obtain ⟨_, -, h⟩ := ok_bind_inv h
          rw [← Aeneas.Std.Result.ok_injective h]; exact ⟨h_self, trivial, trivial⟩
  · rw [← Aeneas.Std.Result.ok_injective h]; exact done _
'''
    OWN['search.Search.step_body'] = ''
    OWN['search.Search.dfs_from'] = ''
    OWN['search.Search.dfs'] = '''theorem adm1 {A1 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → Result B => ∀ a1, R a1 → G Q (f a1)) := by
  have h : Lean.Order.admissible (fun f : A1 → Result B => ∀ a1 r, f a1 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 ha r hr
  exact h c hc (fun f hf a1 r hr ha => hP f hf a1 ha r hr) a1 r hr ha

theorem adm5 {A1 A2 A3 A4 A5 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → Result B => ∀ a1 a2 a3 a4 a5, R a1 → G Q (f a1 a2 a3 a4 a5)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → Result B =>
      ∀ a1 a2 a3 a4 a5 r, f a1 a2 a3 a4 a5 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 a3 a4 a5 ha r hr
  exact h c hc (fun f hf a1 a2 a3 a4 a5 r hr ha => hP f hf a1 a2 a3 a4 a5 ha r hr) a1 a2 a3 a4 a5 r hr ha

set_option maxHeartbeats 20000000 in
theorem mutual_k {R : Srch → Prop} (hR : Cl R) :
    (∀ s side d t r, R s → G (Kp.K R) (search.Search.step_body s side d t r)) ∧
    (∀ s, R s → G (Kp.K R) (search.Search.dfs s)) ∧
    (∀ s side t r d, R s → G (Kp.K R) (search.Search.dfs_from s side t r d)) := by
  refine search.Search.step_body.mutual_fixpoint_induct
    (fun f => ∀ s side d t r, R s → G (Kp.K R) (f s side d t r))
    (fun f => ∀ s, R s → G (Kp.K R) (f s))
    (fun f => ∀ s side t r d, R s → G (Kp.K R) (f s side t r d))
    (adm5 R _) (adm1 R _) (adm5 R _) ?_ ?_ ?_
  · intro f2 ih self side d t r h_self
    frm R (first | (refine G.bind (step_prime_in_k hR _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.bind (step_push_k hR _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.bind (step_tests_k hR _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.bind (collect_word_k hR _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.bind (ih _ (by (kk; done))) (fun _ _ => ?_)) | (refine ih _ (by (kk; done))) | (refine G.bind (step_pop_k hR _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine G.bind (step_prime_out_k hR _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine step_prime_out_k hR _ _ _ _ (by (kk; done))) | (refine step_pop_k hR _ _ _ _ _ _ (by (kk; done))) | (refine collect_word_k hR _ _ (by (kk; done))))
  · intro f3 ih3 self h_self
    frm R (first | (refine G.bind (closing_k hR _ (by (kk; done))) (fun _ _ => ?_)) | (refine closing_k hR _ (by (kk; done))) | (refine G.bind (ih3 _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine ih3 _ _ _ _ _ (by (kk; done))))
  · intro f1 f3 ih1 ih3 self side t r d h_self
    frm R (first | (refine G.bind (ih1 _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)) | (refine ih1 _ _ _ _ _ (by (kk; done))) | (refine ih3 _ _ _ _ _ (by (kk; done))) | (refine G.bind (ih3 _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_)))
'''
if NAME in ('Ws', 'Pre'):
    OWN['search.Search.lib_obs_from'] = '''theorem admL {A1 A2 A3 B : Type} (R : A1 → Prop) (Q : B → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → Result B => ∀ a1 a2 a3, R a1 → G Q (f a1 a2 a3)) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → Result B => ∀ a1 a2 a3 r, f a1 a2 a3 = Aeneas.Std.Result.ok r → R a1 → Q r) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun _ => Lean.Order.admissible_pi_apply _ fun _ =>
      admissible_result_ok (fun r => R a1 → Q r)
  intro c hc hP a1 a2 a3 ha r hr
  exact h c hc (fun f hf a1 a2 a3 r hr ha => hP f hf a1 a2 a3 ha r hr) a1 a2 a3 r hr ha

theorem lib_obs_from_k {R : Srch → Prop} (hR : Cl R) (self : search.Search) (i : Std.Usize) (key : Std.I32) (base : Std.I32) (t : Std.Usize) (nn : Std.Usize) (h_self : R self) :
    G (Kp.K R) (search.Search.lib_obs_from self i key base t nn) := by
  refine search.Search.lib_obs_from.fixpoint_induct key base t (fun f => ∀ s i nn, R s → G (Kp.K R) (f s i nn)) (admL R _) ?_ self i nn h_self
  intro f ih self i nn h_self
  frm R (first | (refine ih _ _ _ (by (kk; done))) | (refine G.bind (lib_row_k hR _ _ _ _ (by (kk; done))) (fun _ _ => ?_)))
'''
if NAME == 'Ln':
    for f, args, lem, a in [('prep_d_loop', '(w_m : Std.Usize) (nv : Std.Usize) (j : Std.Usize)', 'prep_d_loop_lens', 'w_m nv j'),
                            ('prep_b0', '(w_m : Std.Usize)', 'prep_b0_lens', 'w_m'),
                            ('w_prep_bv_loop0', '(w_m : Std.Usize) (full : Std.Usize) (nv : Std.Usize) (s : Std.Usize)', 'loop0_lens', 'w_m full nv s'),
                            ('w_brow', '(rem : Std.Usize)', 'w_brow_lens', 'rem')]:
        OWN['gw3.Search.' + f] = f'''theorem gw3_Search_{f}_k {{R : Srch → Prop}} (hR : Cl R) (self : search.Search) {args} (h_self : R self) :
    G (Kp.K R) (gw3.Search.{f} self {a}) :=
  fun r hr => hR self r h_self (U2rs.WalkFinish.{lem} _ {" ".join("_" for _ in a.split())} hr)
'''
src = (D/'Funs.lean').read_text()
defs = {}
for m in re.finditer(r'^def ([\w.«»]+)\b(.*?)(?=^/--|^def |^end |^mutual|^@|^partial_fixpoint|\Z)', src, re.M | re.S):
    defs[m.group(1)] = m.group(2)

def split_sig(t):
    head, body = t.split(':=', 1)
    binders, i = [], 0
    while True:
        while head[i].isspace(): i += 1
        if head[i] != '(': break
        d, j = 0, i
        while True:
            d += head[j] == '('
            d -= head[j] == ')'
            if d == 0: break
            j += 1
        names, ty = head[i+1:j].split(':', 1)
        binders += [(n, ' '.join(ty.split())) for n in names.split()]
        i = j + 1
    ret = ' '.join(head[i:].split()).lstrip(': ').strip()
    return binders, ret, body

def calls(n):
    return [c for c in dict.fromkeys(re.findall(r'[\w.]+', defs[n].split(':=', 1)[-1])) if c in defs and c != n]

order, done = [], set()
def visit(x):
    if x in done: return
    done.add(x)
    for c in calls(x): visit(c)
    order.append(x)
sys.setrecursionlimit(10000)
for r in ROOTS: visit(r)

def tuple_done(n):
    """done values that list the fields of the state: list of (state name, items)"""
    out = []
    for m in re.finditer(r'ok \(done \((self\w*\.c[.,].*?)\)\)[\s)]*?$', defs.get(n, ''), re.M | re.S):
        t = ' '.join(m.group(1).split())
        out.append([x.strip() for x in t.split(', ')])
    return out

info = {}   # name -> ('plain'|'tuple', post)
for n in order:
    binders, ret, body = split_sig(defs[n])
    tn = n if n.endswith('.body') else n + '.body'
    td = tuple_done(tn) if tn in defs else []
    if td:
        cols, ex = [], []
        for i in range(len(td[0])):
            vals = {re.sub(r'^self\w*\.', 's.', row[i]) for row in td}
            if len(vals) == 1 and min(vals).startswith('s.'):
                cols.append(min(vals))
            else:
                cols.append(f'e{i}'); ex.append(f'e{i}')
        q = '∃ s, R s ∧ ' + (f'∃ {" ".join(ex)}, ' if ex else '') + f'y = ({", ".join(cols)})'
        info[n] = ('tuple', q)
    elif re.search(r'search\.Search\b(?!\.)', ret):
        info[n] = ('plain', None)

def lname(n): return n.replace('search.Search.', '').replace('.', '_') + '_k'

def lemma(n):
    if n in OWN: return OWN[n]
    binders, ret, body = split_sig(defs[n])
    kind, post = info[n]
    st = [b for b, t in binders if t == 'search.Search']
    args = ' '.join(f'({b} : {t})' for b, t in binders)
    hyps = ' '.join(f'(h_{b} : R {b})' for b in st)
    app = f'{n} ' + ' '.join(b for b, _ in binders)
    cl = [c for c in calls(n) if c in info]
    loops = [c for c in cl if c.endswith('.body')]
    alts = [f'(refine {lname(c)} hR {" ".join("_" for _ in split_sig(defs[c])[0])} '
            + ' '.join('(by (kk; done))' for b, t in split_sig(defs[c])[0] if t == 'search.Search') + ')' for c in cl
            if not c.endswith('.body')]
    alts = [x for a in alts for x in (f'(refine G.bind ({a[8:-1]}) (fun _ _ => ?_))', a)]
    call = 'first ' + ' '.join('| ' + a for a in alts) if alts else 'fail'
    if kind == 'plain':
        concl = f'G (Kp.K R) ({app})'
    else:
        if n.endswith('.body'):
            concl = f'G (fun cf => match cf with | .cont a => Kp.K R a | .done y => {post}) ({app})'
        else:
            concl = f'G (fun y => {post}) ({app})'
    head = f'theorem {lname(n)} {{R : Srch → Prop}} (hR : Cl R) {args} {hyps} :\n    {concl} := by\n'
    if loops:
        b = loops[0]
        bb = split_sig(defs[b])[0]
        inv = 'Kp.K R'
        proof = f'  unfold {n}\n'
        lam = re.search(r'loop\s*\(fun (.*?) =>\s*(.*?)\)\s*\(', ' '.join(defs[n].split()))
        pat = lam.group(1)
        inner = lam.group(2)
        if pat.startswith('('):
            vs = [v.strip() for v in pat[1:-1].split(',')]
        else:
            vs = [pat]
        intro = 'x' if len(vs) > 1 else vs[0]
        proof += f'  refine G.loop (I := Kp.K R) (fun {intro} hx => ?_) (by kk)\n'
        if len(vs) > 1:
            proof += f'  obtain ⟨{", ".join(vs)}⟩ := x\n'
            proof += f'  repeat\' (obtain ⟨_, _⟩ := ‹Kp.K R (_, _)›)\n' if False else ''
        # arguments of the body call
        words = inner.split()[1:]
        sts = [w for w, (bn, t) in zip(words, bb) if t == 'search.Search']
        call_b = f'{lname(b)} hR {" ".join("_" for _ in bb)} ' + ' '.join('(by (kk; done))' for _ in sts)
        proof += f'  refine G.mono ({call_b}) (fun cf h => by cases cf <;> exact h)\n'
        return head + proof
    # body or straight-line function
    frm = 'frmw' if n in ('gw3.Search.gw_collect_loop1.body', 'gw3.Search.gw_select') else 'frm'
    if n == 'gw3.Search.w3_dfsc_loop0.body':
        # the branch that closes a walk returns the options (`self.c`) through a tuple: keep that equality
        keep_c = ('(refine G.bind (Q := fun p => p.1 = self.c) ?_ ?_; rotate_left; (intro p hp; obtain ⟨c1, a1, i1, f1⟩ := p; '
                  'dsimp only at hp; subst hp); rotate_left)')
        call = 'first | ' + keep_c + (' | ' + call[len('first | '):] if alts else '')
    proof = f'  unfold {n}\n  {frm} R ({call})\n'
    return head + proof

out = ['import U2rs.Proofs.Refine.' + NAME + 'Base', '', '/-! Generated by `tools/leanfast/gwframes.py`; do not edit. -/', '',
       'open Aeneas Aeneas.Std Result ControlFlow', 'open u2rs', '',
       'set_option maxHeartbeats 1000000', 'set_option maxRecDepth 100000', 'set_option linter.all false', 'set_option linter.unusedVariables false', '',
       'namespace U2rs.' + NAME, 'open U2rs.Main', '']
n_out = 0
# the functions that reach w3c_memo
MEMO = {'gw3.Search.w3c_memo', 'gw3.Search.w3_dfsc', 'gw3.Search.w3_children', 'gw3.Search.w3_root_children'}
if NAME == 'Hc':
    MEMO = {'gw3.Search.w_hc', 'gw3.Search.w3_dfsc', 'gw3.Search.w3_children', 'gw3.Search.w3_root_children'}
while True:
    more = {n for n in order if n not in MEMO and any(c in MEMO for c in calls(n))}
    if not more: break
    MEMO |= more
LIM = int(sys.argv[sys.argv.index('--upto') + 1]) if '--upto' in sys.argv else 10**9
for n in order:
    if re.search(r'(w_hc_loop|w3c_memo_loop)', n): continue
    if (n in info or n in OWN) and not HAND.search(n) and n_out < LIM:
        t = lemma(n)
        if NAME in ('Ep', 'Hc') and n in MEMO:
            h, ty = ('hM', 'ClM') if NAME == 'Ep' else ('hH', 'ClH')
            t = t.replace('(hR : Cl R)', f'(hR : Cl R) ({h} : {ty} R)')
            for c in MEMO: t = t.replace(f'{lname(c)} hR ', f'{lname(c)} hR {h} ')
        out.append(t); n_out += 1
        if '--mark' in sys.argv: out.append(f'#print "MARK {lname(n)}"\n')
out.append('end U2rs.' + NAME)
text = '\n'.join(out) + '\n'
if NAME == 'Ln':
    text = text.replace('import U2rs.Proofs.Refine.LnBase\n', 'import U2rs.Proofs.Refine.LnBase\nimport U2rs.Proofs.WalkFinish.LenLemmas\n', 1)
if NAME == 'Hc':
    text = text.replace('import U2rs.Proofs.Refine.HcBase\n', 'import U2rs.Proofs.Refine.HcBase\nimport U2rs.Proofs.WalkFinish.WhNonneg\n', 1)
if NAME in ('Ep', 'Hc'):
    text = text.replace("open U2rs.Main\n", "open U2rs.Main\n\n" + PRE, 1)
(D/f'Proofs/Refine/{NAME}Gen.lean').write_text(text)
if NAME != 'Rows':
    b = (D/'Proofs/Refine/RowsBase.lean').read_text().replace('U2rs.Rows', 'U2rs.' + NAME)
    tup = lambda s: '(' + ', '.join(f'{s}.{f}' for f in FIELDS) + ')'
    b = re.sub(r"\n  \(s'\.nh, .*?s\.gw\.wi_dead\)\n", lambda m: "\n  " + tup("s'") + " =\n    " + tup('s') + '\n', b, flags=re.S)
    b = b.replace('The witness rows of the walk memory and the counters that index them.', 'The fields kept (see tools/leanfast/gwframes.py).')
    (D/f'Proofs/Refine/{NAME}Base.lean').write_text(b)
print(NAME, n_out, 'lemmas')
