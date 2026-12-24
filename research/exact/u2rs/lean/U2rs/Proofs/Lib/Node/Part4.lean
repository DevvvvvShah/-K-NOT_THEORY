import U2rs.Proofs.Lib.Table
import U2rs.Proofs.Pend
import U2rs.Proofs.Geo
import L42.SP.State
import U2rs.Proofs.Lib.Node.Part3

/-! Part 4 of 4 of `U2rs.Proofs.Lib.Node` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP
namespace U2rs
namespace Lib

set_option maxHeartbeats 1000000 in
/-- **`-lib`, node form.** On the node of a representative word `upd_lib` terminates without error, returns `true`,
and every obligation it adds has a site in the gap. -/
theorem upd_lib_spec {w : List Nat} {H T : Nat} {s : Srch} (hw : LibWord w) (hL : LibNode s w H T)
    (side li : Std.I32) (hli : -60 ≤ li.val ∧ li.val ≤ 60) (t nn : Std.Usize) (ht : t.val < s.pend.val.length)
    (hobs : 224 ≤ s.obs.val.length) (hnobs : s.nobs.val ≤ 224) (hnn : nn.val ≤ 224) :
    u2rs.search.Search.upd_lib s side li t nn ⦃ p =>
      p.1.1 = true ∧ Added w H T s p.2 t.val nn.val p.1.2.val ⦄ := by
  have hgap := hL.gap
  have h50 := hw.lenMax
  have h8 := hw.len8
  unfold u2rs.search.Search.upd_lib
  by_cases hc : s.c.lib = true
  swap
  · simp only [hc, Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, Added.refl _ _ _ _ _ _⟩
  simp only [hc, ite_true]
  refine WP.spec_bind (Pₘ := fun q : Srch × Bool × Std.Usize =>
    q.2.1 = true ∧ Added w H T s q.1 t.val nn.val q.2.2.val) ?_ ?_
  swap
  · rintro ⟨s1, ok1, nn1⟩ h
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact h
  unfold u2rs.search.Search.upd_lib_loop
  apply loop.spec_decr_nat
    (fun p => 2 * (7 - p.2.2.2.2.2.1.val.toNat) + (if p.2.2.2.2.2.2 then 1 else 0))
    (fun p => ∃ code pw m : Nat, p.2.2.2.1.val = (code : Int) ∧ p.2.2.2.2.1.val = (pw : Int) ∧
      p.2.2.2.2.2.1.val = (m : Int) ∧
      code < 6 ^ (m - 1) ∧ pw ≤ 6 ^ (m - 1) ∧
      UpdInv w H T s side.val li.val t.val nn.val p.1 p.2.1 p.2.2.1.val code pw m p.2.2.2.2.2.2)
  swap
  · refine ⟨0, 1, 1, by simp, by simp, by simp, by simp, by simp, Added.refl _ _ _ _ _ _, rfl, by omega,
      fun _ _ => ⟨by omega, by simp, by omega, by simp [arc, codeL]⟩,
      fun _ _ => ⟨by omega, rfl, by omega, by simp [arc, codeL]⟩⟩
  rintro ⟨s1, ok1, nn1, code, pw, m, go⟩ ⟨cd, p6, mm, hcd, hpw, hmm, hcdlt, hpwle, inv⟩
  simp only at hcd hpw hmm inv ⊢
  have hok := inv.ok_true
  subst hok
  have hm17 := inv.m_rng
  unfold u2rs.search.Search.upd_lib_loop.body
  simp only [ite_true]
  cases go
  · simp only [Bool.false_eq_true, ite_false, WP.spec_ok]
    exact ⟨trivial, inv.added⟩
  simp only [ite_true]
  by_cases hm6 : m ≤ u2rs.libtab.LIB_MAXM
  swap
  · simp only [hm6, ite_false, WP.spec_ok]
    exact ⟨trivial, inv.added⟩
  simp only [hm6, ite_true]
  have hm6' : mm ≤ 6 := by
    have h1 : m.val ≤ u2rs.libtab.LIB_MAXM.val := hm6
    rw [lib_MAXM] at h1; omega
  have hmm1 := hm17.1
  have hL1 : LibNode s1 w H T := hL.congr inv.added.frame
  have hnt : s1.nt = s.nt := by rw [inv.added.frame]
  have hnh : s1.nh = s.nh := by rw [inv.added.frame]
  have hT := hL1.hT
  have hH := hL1.hH
  have hpow : 6 ^ (mm - 1) ≤ 7776 := by
    have : 6 ^ (mm - 1) ≤ 6 ^ 5 := Nat.pow_le_pow_right (by omega) (by omega)
    simpa using this
  -- the next index `j`
  have hj : (if side = 0#i32 then (do let i ← li - m; i + 1#i32) else (do let i ← li + m; i - 1#i32))
      ⦃ j => j.val = if side.val = 0 then li.val - mm + 1 else li.val + mm - 1 ⦄ := by
    have c1 : (1#i32 : Std.I32).val = 1 := by simp
    by_cases hs : side = 0#i32
    · have hs' : side.val = 0 := by rw [hs]; simp
      rw [if_pos hs, if_pos hs']
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      omega
    · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
      rw [if_neg hs, if_neg hs']
      step as ⟨i, hi⟩
      step as ⟨j, hj⟩
      omega
  refine WP.spec_bind hj ?_
  intro j hjv
  step as ⟨i, hi⟩
  have hiv : i.val = -(T : Int) := by rw [hi, hT]
  have stop : ∃ code' pw' m' : Nat, code.val = (code' : Int) ∧ pw.val = (pw' : Int) ∧ m.val = (m' : Int) ∧ code' < 6 ^ (m' - 1) ∧
      pw' ≤ 6 ^ (m' - 1) ∧ UpdInv w H T s side.val li.val t.val nn.val s1 true nn1.val code' pw' m' false :=
    ⟨cd, p6, mm, hcd, hpw, hmm, hcdlt, hpwle, inv.added, rfl, inv.m_rng, fun _ h => by simp at h,
      fun _ h => by simp at h⟩
  by_cases hji : j < i
  · simp only [hji, ite_true, WP.spec_ok]
    exact ⟨stop, by simp⟩
  simp only [hji, ite_false]
  have c1 : (1#i32 : Std.I32).val = 1 := by simp
  step as ⟨i1, hi1⟩
  have hi1v : i1.val = (H : Int) - 1 := by omega
  by_cases hji1 : j > i1
  · simp only [hji1, ite_true, WP.spec_ok]
    exact ⟨stop, by simp⟩
  simp only [hji1, ite_false]
  have hjlo : -(T : Int) ≤ j.val := by
    have : ¬ j.val < i.val := hji
    omega
  have hjhi : j.val ≤ (H : Int) - 1 := by
    have : ¬ i1.val < j.val := hji1
    omega
  refine WP.spec_bind (lt_spec s1 j (by omega)) ?_
  intro x hx
  have hxv : x.val = (dir w (idx w j.val) : Int) := by
    rw [hx]; exact hL1.letters j.val hjlo (by omega)
  have hw0 : 0 < w.length := by omega
  have hd6 : dir w (idx w j.val) < 6 := dir_lt hw.surv.1.2.1 _
  -- the new code and the arc it codes
  obtain ⟨j0, hj0⟩ : ∃ j0 : Int, j0 = if side.val = 0 then j.val else li.val := ⟨_, rfl⟩
  have hj0rng : -(T : Int) ≤ j0 ∧ j0 ≤ (H : Int) - 1 := by
    by_cases hs : side.val = 0
    · rw [if_pos hs] at hj0; omega
    · rw [if_neg hs] at hj0
      rw [if_neg hs] at hjv
      obtain ⟨h1, _, _, _⟩ := inv.tail hs rfl
      by_cases h2 : 2 ≤ mm
      · have := h1 h2; omega
      · have : mm = 1 := by omega
        omega
  have hcodelt : ∀ c' : Nat, c' = codeL (arc w (idx w j0) mm) → c' < 6 ^ mm := by
    intro c' h; rw [h]
    have := codeL_lt (arc w (idx w j0) mm) (arc_small hw _ _)
    rwa [length_arc] at this
  have hstep : (if side = 0#i32 then (do let i2 ← x * pw; let code2 ← code + i2; let pw2 ← pw * 6#i32; ok (code2, pw2))
      else (do let i2 ← code * 6#i32; let code2 ← i2 + x; ok (code2, pw)))
      ⦃ c2 p2 => c2.val = (codeL (arc w (idx w j0) mm) : Int) ∧
        p2.val = if side.val = 0 then ((6 ^ mm : Nat) : Int) else 1 ⦄ := by
    have hsub : mm - 1 + 1 = mm := by omega
    have c6 : (6#i32 : Std.I32).val = 6 := by simp
    by_cases hs : side = 0#i32
    · have hs' : side.val = 0 := by rw [hs]; simp
      obtain ⟨_, hp, _, hcode⟩ := inv.head hs' rfl
      rw [if_pos hs, if_pos hs']
      rw [if_pos hs'] at hjv hj0
      have harc : arc w (idx w j0) mm = dir w (idx w j.val) :: arc w (idx w (li.val - mm + 2)) (mm - 1) := by
        have := arc_cons w (idx w j.val) (mm - 1) (idx_lt w hw0 _)
        rw [hsub] at this
        rw [hj0, this, ← idx_add w hw0 j.val 1]
        congr 2
        congr 1
        omega
      have hcl : codeL (arc w (idx w j0) mm) = dir w (idx w j.val) * 6 ^ (mm - 1) + cd := by
        rw [harc, codeL_cons, length_arc, ← hcode]
      have hmul : (dir w (idx w j.val) : Int) * (p6 : Int) ≤ 5 * 7776 := by
        have h1 : (dir w (idx w j.val) : Int) ≤ 5 := by omega
        have h2 : (p6 : Int) ≤ 7776 := by rw [hp]; exact_mod_cast hpow
        exact Int.mul_le_mul h1 h2 (by omega) (by omega)
      have hmul0 : 0 ≤ (dir w (idx w j.val) : Int) * (p6 : Int) := Int.mul_nonneg (by omega) (by omega)
      have hxp : x.val * pw.val = (dir w (idx w j.val) : Int) * (p6 : Int) := by rw [hxv, hpw]
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (dir w (idx w j.val) : Int) * (p6 : Int) := by rw [hi2, hxp]
      step as ⟨c2, hc2⟩
      step as ⟨p2, hp2⟩
      try simp only [WP.spec_ok, Std.uncurry_apply_pair]
      refine ⟨?_, ?_⟩
      · rw [hcl, ← hp]
        push_cast
        omega
      · have : (6 : Nat) ^ mm = p6 * 6 := by rw [hp, ← Nat.pow_succ]; congr 1; omega
        rw [this]; push_cast; rw [hp2, hpw]; try rfl
    · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
      obtain ⟨_, hp, _, hcode⟩ := inv.tail hs' rfl
      rw [if_neg hs, if_neg hs']
      rw [if_neg hs'] at hjv hj0
      have harc : arc w (idx w j0) mm = arc w (idx w li.val) (mm - 1) ++ [dir w (idx w j.val)] := by
        have := arc_snoc w (idx w li.val) (mm - 1)
        rw [hsub] at this
        rw [hj0, this, ← idx_add w hw0 li.val (mm - 1)]
        congr 3
        congr 1
        omega
      have hcl : codeL (arc w (idx w j0) mm) = cd * 6 + dir w (idx w j.val) := by
        rw [harc, codeL_append, ← hcode]
      have hcd' : cd < 7776 := by omega
      step as ⟨i2, hi2⟩
      have hi2v : i2.val = (cd : Int) * 6 := by rw [hi2, hcd]; try rfl
      step as ⟨c2, hc2⟩
      try simp only [WP.spec_ok, Std.uncurry_apply_pair]
      refine ⟨?_, by rw [hpw, hp]; rfl⟩
      rw [hcl]
      push_cast
      omega
  refine WP.spec_bind hstep ?_
  rintro ⟨c2, p2⟩ ⟨hc2, hp2⟩
  simp only [Std.uncurry_apply_pair]
  have hc2lt := hcodelt _ rfl
  have hpow6 : 6 ^ mm ≤ 46656 := by
    have : 6 ^ mm ≤ 6 ^ 6 := Nat.pow_le_pow_right (by omega) hm6'
    simpa using this
  have c3 : (3#i32 : Std.I32).val = 3 := by simp
  -- the library call
  have hcall : (if m ≥ 3#i32 then (do
        let i2 ← m * 46656#i32
        let key ← i2 + c2
        let base ← if side = 0#i32 then u2rs.search.Search.pp s1 j else u2rs.search.Search.pp s1 li
        let i3 ← u2rs.search.Search.lib_find key
        let ((o, n2), self2) ← u2rs.search.Search.lib_obs_from s1 i3 key base t nn1
        ok (self2, o, n2))
      else ok (s1, true, nn1))
      ⦃ q => q.2.1 = true ∧ Added w H T s q.1 t.val nn.val q.2.2.val ⦄ := by
    by_cases h3 : m ≥ 3#i32
    swap
    · rw [if_neg h3, WP.spec_ok]
      exact ⟨rfl, inv.added⟩
    rw [if_pos h3]
    have h3' : 3 ≤ mm := by
      have : (3#i32 : Std.I32).val ≤ m.val := h3
      omega
    have c46 : (46656#i32 : Std.I32).val = 46656 := by simp
    step as ⟨i2, hi2⟩
    have hi2v : i2.val = (mm : Int) * 46656 := by rw [hi2, hmm]; try rfl
    step as ⟨key, hkey⟩
    have hkeyv : key.val = (mm * 46656 + codeL (arc w (idx w j0) mm) : Nat) := by
      push_cast; omega
    have hbase : (if side = 0#i32 then u2rs.search.Search.pp s1 j else u2rs.search.Search.pp s1 li)
        ⦃ b => b.val = (Pv w (idx w j0) : Int) ⦄ := by
      by_cases hs : side = 0#i32
      · have hs' : side.val = 0 := by rw [hs]; simp
        rw [if_pos hs]
        rw [if_pos hs'] at hj0
        refine WP.spec_mono (pp_spec s1 j (by omega)) ?_
        intro b hb
        rw [hb, hj0]; exact hL1.pos j.val hjlo (by omega)
      · have hs' : side.val ≠ 0 := fun h => hs (Std.IScalar.eq_of_val_eq (by rw [h]; simp))
        rw [if_neg hs]
        rw [if_neg hs'] at hj0
        refine WP.spec_mono (pp_spec s1 li (by omega)) ?_
        intro b hb
        rw [hb, hj0]; exact hL1.pos li.val (by omega) (by omega)
    refine WP.spec_bind hbase ?_
    intro base hb
    refine WP.spec_bind (lib_find_spec key) ?_
    intro i3 _
    have a := inv.added
    have hn := a.nobs_le
    have hn' := a.nn_le
    refine WP.spec_bind (lib_obs_from_spec hw base key t (idx w j0) mm (idx_lt w hw0 _) hb hm6' hkeyv _ i3 rfl s1 nn1
      hL1 (by rw [a.pend_len]; exact ht) (by rw [a.obs_len]; exact hobs) (by omega) (by omega)) ?_
    rintro ⟨⟨o, n2⟩, s2⟩ ⟨ho, had⟩
    simp only [Std.uncurry_apply_pair, WP.spec_ok]
    exact ⟨ho, a.trans had⟩
  refine WP.spec_bind hcall ?_
  rintro ⟨s2, ok2, nn2⟩ ⟨hok2, had2⟩
  simp only [Std.uncurry_apply_pair]
  dsimp only at hok2 had2
  step as ⟨m1, hm1⟩
  have hm1v : m1.val = ((mm + 1 : Nat) : Int) := by push_cast; omega
  have hp2n : p2.val = (if side.val = 0 then 6 ^ mm else 1 : Nat) := by
    rw [hp2]; split <;> simp
  refine ⟨⟨codeL (arc w (idx w j0) mm), if side.val = 0 then 6 ^ mm else 1, mm + 1, hc2, hp2n, hm1v,
    by simpa using hc2lt, ?_, had2, hok2, by omega, fun hs _ => ?_, fun hs _ => ?_⟩, ?_⟩
  · rw [Nat.add_sub_cancel]
    split
    · exact le_refl _
    · exact Nat.one_le_pow _ _ (by omega)
  · rw [if_pos hs] at hjv hj0 ⊢
    refine ⟨fun _ => ?_, rfl, fun _ => by push_cast; omega, ?_⟩
    · by_cases h2 : 2 ≤ mm
      · exact (inv.head hs rfl).1 h2
      · omega
    · rw [Nat.add_sub_cancel, show li.val - ((mm + 1 : Nat) : Int) + 2 = j0 by push_cast; omega]
  · rw [if_neg hs] at hjv hj0 ⊢
    refine ⟨fun _ => by omega, rfl, fun _ => by push_cast; omega, ?_⟩
    rw [Nat.add_sub_cancel, hj0]
  · simp only [if_true]
    omega

/-! ## Soundness of the pending list -/

/-- the sites of a Rust obligation as a list, the form of `L42.St.pend` -/
def siteList (ob : u2rs.search.Ob) : List Nat := (List.range ob.cnt.val).map fun u => (ob.site.val[u]!).val.toNat

theorem siteList_siteOf (ob : u2rs.search.Ob) (h : ObWF ob) : ∀ x ∈ siteList ob, siteOf ob x := by
  intro x hx
  obtain ⟨u, hu, rfl⟩ := List.mem_map.1 hx
  have hu' := List.mem_range.1 hu
  exact ⟨u, hu', (Int.toNat_of_nonneg (h.site_ok u hu').1).symm⟩

/-- after `upd_lib` the pending list is still the image of a sound L42 pending list: the old L42 obligations `P`
and new ones `Q`, each with a site in the gap (the `pend` clause of `L42.SP.Good`) -/
theorem Added.pendRel {w : List Nat} {H T : Nat} {s s' : Srch} {t nn nn' : Nat} (a : Added w H T s s' t nn nn')
    (P : List (List Nat)) (hP : PendRel s.obs s.pend t nn P) (hold : ∀ k < nn, pent s.pend t k < s.nobs.val)
    (hPg : ∀ ob ∈ P, ∃ x ∈ ob, L42.SP.Gap w H T x) :
    ∃ Q : List (List Nat), PendRel s'.obs s'.pend t nn' (P ++ Q) ∧ (∀ k < nn', pent s'.pend t k < s'.nobs.val) ∧
      ∀ ob ∈ P ++ Q, ∃ x ∈ ob, L42.SP.Gap w H T x := by
  refine ⟨(List.range (nn' - nn)).map
    (fun d => siteList (s'.obs.val[(pent s'.pend t (nn + d)).toNat]!)), ?_, ?_, ?_⟩
  · intro k hk
    by_cases h : k < nn
    · obtain ⟨h0, hl, hwf, ob, hob, hs⟩ := hP k h
      have hlt := hold k h
      have e := a.row_old k h
      rw [e]
      have hl' : (pent s.pend t k).toNat < s'.obs.val.length := by rw [a.obs_len]; exact hl
      have eo : s'.obs.val[(pent s.pend t k).toNat]'hl' = s.obs.val[(pent s.pend t k).toNat]'hl := by
        rw [← gb _ _ hl', ← gb _ _ hl]
        exact a.obs_old _ (by omega)
      exact ⟨h0, hl', by rw [eo]; exact hwf, ob, List.mem_append_left _ hob, by rw [eo]; exact hs⟩
    · obtain ⟨c1, c2, c3, c4⟩ := a.new k (by omega) hk
      rw [gb _ _ c3] at c4
      refine ⟨by omega, c3, c4.1, siteList (s'.obs.val[(pent s'.pend t k).toNat]!), ?_, ?_⟩
      · refine List.mem_append_right _ (List.mem_map.2 ⟨k - nn, List.mem_range.2 (by omega), ?_⟩)
        rw [show nn + (k - nn) = k by omega]
      · rw [gb _ _ c3]; exact siteList_siteOf _ c4.1
  · intro k hk
    by_cases h : k < nn
    · rw [a.row_old k h]
      have := hold k h
      have := a.nobs_le.1
      omega
    · exact (a.new k (by omega) hk).2.1
  · intro ob hob
    rcases List.mem_append.1 hob with h | h
    · exact hPg ob h
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.1 h
      have hd' := List.mem_range.1 hd
      obtain ⟨_, _, _, hn⟩ := a.new (nn + d) (by omega) (by omega)
      obtain ⟨hwf, p, hp1, hp2, u, hu, hue⟩ := hn
      refine ⟨Pv w p, List.mem_map.2 ⟨u, List.mem_range.2 hu, ?_⟩, p, hp1, hp2, rfl⟩
      rw [hue]; simp

end U2rs.Lib

#print axioms U2rs.Lib.upd_lib_spec


