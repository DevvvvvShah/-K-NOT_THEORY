import U2rs.Proofs.Refine.Rows

/-! # The witness rows across `gwalk3` -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow
open u2rs

set_option maxHeartbeats 4000000
set_option maxRecDepth 100000
set_option linter.all false

namespace U2rs.Rows
open U2rs.Main

theorem gwalk3_body_k {R : Srch → Prop} (hR : Cl R) (self : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hT : ∀ i, self.nh + self.nt = Aeneas.Std.Result.ok i → ClT R (IScalar.hcast .Usize i)) (h_self : R self) :
    G (Kp.K R) (gw3.Search.gwalk3_body self r1 li nn) := by
  unfold gw3.Search.gwalk3_body
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun _ _ => ?_)
  dpair
  refine G.pure (fun _ _ => ?_)
  refine G.pure (fun i1 hi1 => ?_)
  refine G.pure (fun tt htt => ?_)
  have hT' : ClT R tt := by
    have e := Aeneas.Std.Result.ok_injective htt
    rw [← e]; exact hT i1 hi1
  clear htt hi1 hT
  frm R (first
    | (refine G.bind (gw3_Search_wit_genuine_k hR _ _ _ _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (Q := R) (copy_walk_k _ tt hT' (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gw_collect_k hR _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gw_dominate_k hR _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gw_entries_k hR _ (by (kk; done))) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gw_sites_k hR _ _ _ _ (by (kk; done))) (fun _ _ => ?_))
    | (refine gw_finish_k hR _ _ tt _ _ hT' (by (kk; done))))

theorem gwalk3_k {R : Srch → Prop} (hR : Cl R) (self : Srch) (r1 : Std.I32) (li nn : Std.Usize)
    (hT : ∀ i, self.nh + self.nt = Aeneas.Std.Result.ok i → ClT R (IScalar.hcast .Usize i)) (h_self : R self) :
    G (Kp.K R) (gw3.Search.gwalk3 self r1 li nn) := by
  unfold gw3.Search.gwalk3
  frm R (first
    | (refine G.bind (gwalk3_body_k hR _ _ _ _ hT h_self) (fun _ _ => ?_))
    | (refine G.bind (gw3_Search_gwalk3_loop_k hR _ _ (by (kk; done))) (fun _ _ => ?_)))

end U2rs.Rows

namespace U2rs.Refine
open U2rs.Rows

/-- **`WalkFacts.rows`, proved**: `gwalk3` changes no witness row but the one of its own depth. -/
theorem gwalk3_rows {s s' : Srch} {r1 : Std.I32} {li nn : Std.Usize} {b : Bool} (h0 : 0 ≤ s.nh.val) (h1 : 0 ≤ s.nt.val)
    (h : u2rs.gw3.Search.gwalk3 s r1 li nn = ok (b, s')) :
    ∀ j : Nat, j < 58 → (j : Int) ≠ s.nh.val + s.nt.val →
      s'.gw.wi_ok.val[j]! = s.gw.wi_ok.val[j]! ∧ s'.gw.wi_dead.val[j]! = s.gw.wi_dead.val[j]! := by
  intro j hj hne
  let R : Srch → Prop := fun x => x.gw.wi_ok.val[j]! = s.gw.wi_ok.val[j]! ∧ x.gw.wi_dead.val[j]! = s.gw.wi_dead.val[j]!
  have hR : Cl R := by
    intro a b ha hb
    unfold Rows.H at hb
    simp only [Prod.mk.injEq] at hb
    show b.gw.wi_ok.val[j]! = _ ∧ b.gw.wi_dead.val[j]! = _
    rw [hb.2.2.1, hb.2.2.2]; exact ha
  refine (gwalk3_k hR s r1 li nn ?_ ⟨rfl, rfl⟩ (b, s') h).2
  intro i hi a c x y ha he
  have hiv := iadd_inv hi
  have hc : (IScalar.hcast UScalarTy.Usize i).val = i.val.toNat := by
    have hs : lift (IScalar.hcast UScalarTy.Usize i) ⦃ r => r.val = i.val.toNat ⦄ := by step*; omega
    rw [lift, WP.spec_ok] at hs; exact hs
  simp only [Prod.mk.injEq] at he
  show c.gw.wi_ok.val[j]! = _ ∧ c.gw.wi_dead.val[j]! = _
  have key : ∀ {α : Type} [Inhabited α] (l : List α) (k : Nat) (v : α), k ≠ j → (l.set k v)[j]! = l[j]! := by
    intro α _ l k v hk
    rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne hk]
  rw [he.2.2.1, he.2.2.2, Std.Array.set_val_eq, Std.Array.set_val_eq, key _ _ _ (by omega), key _ _ _ (by omega)]
  exact ha

end U2rs.Refine
