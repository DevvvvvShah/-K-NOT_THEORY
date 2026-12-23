import U2rs.Proofs.Travel.Common
import Mathlib
/-! # Prim's loop (`mst_ok`) rejects only when no spanning tree is short enough -/

set_option maxRecDepth 20000
set_option maxHeartbeats 1000000
open Aeneas Aeneas.Std Result Lean42.Spec L42 L42.SP U2rs.Aot

namespace U2rs.Travel

/-! ## Spanning trees as parent functions on `0 .. m`, rooted at `0` -/

/-- the weight of the tree `par` -/
def W (d : ℕ → ℕ → ℤ) (m : ℕ) (par : ℕ → ℕ) : ℤ := ∑ i ∈ Finset.range m, d (i + 1) (par (i + 1))

/-- `par` is a tree on `0 .. m` rooted at `0` -/
def Spans (m : ℕ) (par : ℕ → ℕ) : Prop := ∀ i, 1 ≤ i → i ≤ m → par i ≤ m ∧ ∃ r, par^[r] i = 0

theorem W_update (d : ℕ → ℕ → ℤ) (m : ℕ) (par : ℕ → ℕ) (x v : ℕ) (h1 : 1 ≤ x) (h2 : x ≤ m) :
    W d m (Function.update par x v) = W d m par - d x (par x) + d x v := by
  unfold W
  have hx : x - 1 ∈ Finset.range m := by rw [Finset.mem_range]; omega
  rw [← Finset.sum_erase_add _ _ hx, ← Finset.sum_erase_add (Finset.range m) (fun i => d (i + 1) (par (i + 1))) hx]
  have e : x - 1 + 1 = x := by omega
  rw [e, Function.update_self]
  have : ∑ i ∈ (Finset.range m).erase (x - 1), d (i + 1) (Function.update par x v (i + 1)) =
      ∑ i ∈ (Finset.range m).erase (x - 1), d (i + 1) (par (i + 1)) := by
    refine Finset.sum_congr rfl (fun i hi => ?_)
    have := (Finset.mem_erase.1 hi).1
    rw [Function.update_of_ne (by omega)]
  rw [this]; ring

/-- a node reaches the root in the changed tree if it does in the old one and every changed node does in the new
one -/
theorem reach_change (p q : ℕ → ℕ) (T : ℕ → Prop) (hag : ∀ x, ¬ T x → q x = p x)
    (hT : ∀ x, T x → ∃ r, q^[r] x = 0) : ∀ r x, p^[r] x = 0 → ∃ r', q^[r'] x = 0 := by
  intro r
  induction r with
  | zero => intro x h; exact ⟨0, h⟩
  | succ r ih =>
    intro x h
    by_cases hx : T x
    · exact hT x hx
    · obtain ⟨r', h'⟩ := ih (p x) (by rwa [Function.iterate_succ_apply] at h)
      exact ⟨r' + 1, by rw [Function.iterate_succ_apply, hag x hx]; exact h'⟩

/-- **The exchange step.** `S` holds the root and is closed under `par`; the path from `b` first enters `S`
after `k + 1` steps.  Then `b` can be hung under any `u` of `S`: the path is reversed and its edge into `S`
is dropped. -/
theorem reroot (d : ℕ → ℕ → ℤ) (hd : ∀ a b, d a b = d b a) (m : ℕ) (S : ℕ → Prop) (h0 : S 0) :
    ∀ k (par : ℕ → ℕ), Spans m par → (∀ i, S i → i ≠ 0 → S (par i)) → ∀ b, b ≤ m → S (par^[k + 1] b) →
      (∀ i ≤ k, ¬ S (par^[i] b)) → ∀ u, S u → u ≤ m →
      ∃ par', Spans m par' ∧ par' b = u ∧ (∀ x, (∀ i ≤ k, x ≠ par^[i] b) → par' x = par x) ∧
        ∃ y z, ¬ S y ∧ y ≤ m ∧ S z ∧ z ≤ m ∧ W d m par' = W d m par - d y z + d b u := by
  intro k
  induction k with
  | zero =>
    intro par hsp hcl b hb hin hout u hu hum
    have hbS : ¬ S b := hout 0 (le_refl _)
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (fun e => hbS (e ▸ h0))
    have hz : S (par b) := by simpa using hin
    have hagS : ∀ x, S x → Function.update par b u x = par x := by
      intro x hx
      rw [Function.update_of_ne]
      intro e; exact hbS (e ▸ hx)
    -- nodes of S reach the root
    have hSreach : ∀ r x, S x → par^[r] x = 0 → ∃ r', (Function.update par b u)^[r'] x = 0 := by
      intro r
      induction r with
      | zero => intro x _ h; exact ⟨0, h⟩
      | succ r ih =>
        intro x hx h
        by_cases hx0 : x = 0
        · exact ⟨0, hx0⟩
        obtain ⟨r', h'⟩ := ih (par x) (hcl x hx hx0) (by rwa [Function.iterate_succ_apply] at h)
        exact ⟨r' + 1, by rw [Function.iterate_succ_apply, hagS x hx]; exact h'⟩
    have hureach : ∃ r, (Function.update par b u)^[r] u = 0 := by
      by_cases hu0 : u = 0
      · exact ⟨0, hu0⟩
      obtain ⟨r, hr⟩ := (hsp u (by omega) hum).2
      exact hSreach r u hu hr
    have hbreach : ∃ r, (Function.update par b u)^[r] b = 0 := by
      obtain ⟨r, hr⟩ := hureach
      exact ⟨r + 1, by rw [Function.iterate_succ_apply, Function.update_self]; exact hr⟩
    refine ⟨Function.update par b u, ?_, Function.update_self _ _ _, ?_, b, par b, hbS, hb, hz,
      (hsp b hb1 hb).1, W_update d m par b u hb1 hb⟩
    · intro i h1 h2
      constructor
      · by_cases e : i = b
        · rw [e, Function.update_self]; exact hum
        · rw [Function.update_of_ne e]; exact (hsp i h1 h2).1
      · obtain ⟨r, hr⟩ := (hsp i h1 h2).2
        exact reach_change par _ (fun x => x = b) (fun x hx => Function.update_of_ne hx _ _)
          (fun x hx => hx ▸ hbreach) r i hr
    · intro x hx
      exact Function.update_of_ne (hx 0 (le_refl _)) _ _
  | succ k ih =>
    intro par hsp hcl b hb hin hout u hu hum
    have hbS : ¬ S b := hout 0 (Nat.zero_le _)
    have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (fun e => hbS (e ▸ h0))
    set c := par b with hc
    have hcS : ¬ S c := by have := hout 1 (by omega); simpa [hc] using this
    have hcm : c ≤ m := (hsp b hb1 hb).1
    have hc1 : 1 ≤ c := Nat.one_le_iff_ne_zero.2 (fun e => hcS (by rw [e]; exact h0))
    have hinc : S (par^[k + 1] c) := by rw [hc, ← Function.iterate_succ_apply]; exact hin
    have houtc : ∀ i ≤ k, ¬ S (par^[i] c) := by
      intro i hi
      rw [hc, ← Function.iterate_succ_apply]
      exact hout (i + 1) (by omega)
    -- the path does not return to b
    have hnot : ∀ i ≤ k + 1, par^[i + 1] b ≠ b := by
      intro i hi e
      have per : ∀ n, par^[n] b = par^[n % (i + 1)] b :=
        fun n => (Function.IsPeriodicPt.iterate_mod_apply (f := par) (n := i + 1) e n).symm
      have h := hin
      rw [per] at h
      have : (k + 1 + 1) % (i + 1) ≤ i := Nat.lt_succ_iff.1 (Nat.mod_lt _ (by omega))
      exact hout _ (by omega) h
    obtain ⟨p1, hsp1, hp1c, hag1, y, z, hy, hym, hz, hzm, hW1⟩ :=
      ih par hsp hcl c hcm hinc houtc u hu hum
    have hp1b : p1 b = c := by
      rw [hag1 b, ← hc]
      intro i hi e
      refine hnot i (by omega) ?_
      rw [Function.iterate_succ_apply, ← hc]; exact e.symm
    have hcb : c ≠ b := by
      have := hnot 0 (by omega)
      simpa [hc] using this
    have hagS : ∀ x, S x → Function.update (Function.update p1 b u) c b x = par x := by
      intro x hx
      rw [Function.update_of_ne (show x ≠ c from fun e => hcS (by rw [← e]; exact hx)),
        Function.update_of_ne (show x ≠ b from fun e => hbS (by rw [← e]; exact hx)), hag1]
      intro i hi e
      exact houtc i hi (e ▸ hx)
    set p2 := Function.update (Function.update p1 b u) c b with hp2
    have hSreach : ∀ r x, S x → par^[r] x = 0 → ∃ r', p2^[r'] x = 0 := by
      intro r
      induction r with
      | zero => intro x _ h; exact ⟨0, h⟩
      | succ r ih' =>
        intro x hx h
        by_cases hx0 : x = 0
        · exact ⟨0, hx0⟩
        obtain ⟨r', h'⟩ := ih' (par x) (hcl x hx hx0) (by rwa [Function.iterate_succ_apply] at h)
        exact ⟨r' + 1, by rw [Function.iterate_succ_apply, hagS x hx]; exact h'⟩
    have hureach : ∃ r, p2^[r] u = 0 := by
      by_cases hu0 : u = 0
      · exact ⟨0, hu0⟩
      obtain ⟨r, hr⟩ := (hsp u (by omega) hum).2
      exact hSreach r u hu hr
    have p2b : p2 b = u := by rw [hp2, Function.update_of_ne hcb.symm, Function.update_self]
    have p2c : p2 c = b := by rw [hp2, Function.update_self]
    have hbreach : ∃ r, p2^[r] b = 0 := by
      obtain ⟨r, hr⟩ := hureach
      exact ⟨r + 1, by rw [Function.iterate_succ_apply, p2b]; exact hr⟩
    have hcreach : ∃ r, p2^[r] c = 0 := by
      obtain ⟨r, hr⟩ := hbreach
      exact ⟨r + 1, by rw [Function.iterate_succ_apply, p2c]; exact hr⟩
    refine ⟨p2, ?_, p2b, ?_, y, z, hy, hym, hz, hzm, ?_⟩
    · intro i h1 h2
      constructor
      · by_cases e : i = c
        · rw [e, p2c]; exact hb
        · by_cases e' : i = b
          · rw [e', p2b]; exact hum
          · rw [hp2, Function.update_of_ne e, Function.update_of_ne e']
            exact (hsp1 i h1 h2).1
      · obtain ⟨r, hr⟩ := (hsp1 i h1 h2).2
        refine reach_change p1 p2 (fun x => x = b ∨ x = c) (fun x hx => ?_) (fun x hx => ?_) r i hr
        · push_neg at hx
          rw [hp2, Function.update_of_ne hx.2, Function.update_of_ne hx.1]
        · rcases hx with e | e
          · exact e ▸ hbreach
          · exact e ▸ hcreach
    · intro x hx
      have xb : x ≠ b := hx 0 (Nat.zero_le _)
      have xc : x ≠ c := by have := hx 1 (by omega); simpa [hc] using this
      rw [hp2, Function.update_of_ne xc, Function.update_of_ne xb, hag1]
      intro i hi
      rw [hc, ← Function.iterate_succ_apply]
      exact hx (i + 1) (by omega)
    · have e1 : Function.update p1 b u c = u := by rw [Function.update_of_ne hcb, hp1c]
      rw [hp2, W_update d m _ c b hc1 hcm, W_update d m _ b u hb1 hb, e1, hp1b, hW1, hd c b]
      ring

/-- the cut property: an edge `(u, b)` that is shortest among the edges leaving `S` can be put into a tree that
contains the edges of `S`, without making it heavier -/
theorem exchange (d : ℕ → ℕ → ℤ) (hd : ∀ a b, d a b = d b a) (m : ℕ) (S : ℕ → Prop) (h0 : S 0)
    (par : ℕ → ℕ) (hsp : Spans m par) (hcl : ∀ i, S i → i ≠ 0 → S (par i)) (b u : ℕ) (hb : b ≤ m)
    (hbS : ¬ S b) (hu : S u) (hum : u ≤ m)
    (hmin : ∀ y z, ¬ S y → y ≤ m → S z → z ≤ m → d u b ≤ d z y) :
    ∃ par', Spans m par' ∧ par' b = u ∧ (∀ i, S i → par' i = par i) ∧ W d m par' ≤ W d m par := by
  classical
  have hb1 : 1 ≤ b := Nat.one_le_iff_ne_zero.2 (fun e => hbS (e ▸ h0))
  have hex : ∃ r, S (par^[r] b) := by
    obtain ⟨r, hr⟩ := (hsp b hb1 hb).2
    exact ⟨r, by rw [hr]; exact h0⟩
  have hpos : Nat.find hex ≠ 0 := by
    intro e
    have := Nat.find_spec hex
    rw [e] at this
    exact hbS this
  set k := Nat.find hex - 1 with hk
  have hin : S (par^[k + 1] b) := by
    rw [show k + 1 = Nat.find hex by omega]; exact Nat.find_spec hex
  have hout : ∀ i ≤ k, ¬ S (par^[i] b) := fun i hi => Nat.find_min hex (by omega)
  obtain ⟨p', h1, h2, h3, y, z, hy, hym, hz, hzm, hW⟩ :=
    reroot d hd m S h0 k par hsp hcl b hb hin hout u hu hum
  refine ⟨p', h1, h2, fun i hi => h3 i (fun j hj e => hout j hj (e ▸ hi)), ?_⟩
  have := hmin y z hy hym hz hzm
  rw [hW, hd b u, hd y z]
  omega

/-! ## The Rust loop -/

/-- the point `a` of the scratch list -/
def pt (s : Srch) (a : ℕ) : ℕ := (s.scr.pts.val[a]!).val.toNat

/-- Manhattan distance of two scratch points -/
def dp (s : Srch) (a b : ℕ) : ℤ := (L42.mdist (pt s a) (pt s b) : ℤ)

def PtsOK (s : Srch) (np2 : ℕ) : Prop := ∀ a < np2, 0 ≤ (s.scr.pts.val[a]!).val ∧ (s.scr.pts.val[a]!).val < 131072

theorem dp_comm (s : Srch) (a b : ℕ) : dp s a b = dp s b a := by unfold dp L42.mdist L42.absd; split_ifs <;> omega

theorem dp_rng (s : Srch) (a b : ℕ) (ha : pt s a < 131072) (hb : pt s b < 131072) :
    0 ≤ dp s a b ∧ dp s a b ≤ 200 := by unfold dp L42.mdist L42.absd; split_ifs <;> omega

/-- the state with other `key` and `inn` -/
def upd (s : Srch) (k : Array Std.I32 226#usize) (i : Array Bool 226#usize) : Srch :=
  { s with scr := { s.scr with key := k, inn := i } }

theorem idx226 {α : Type} [Inhabited α] (a : Array α 226#usize) (i : Std.Usize) (h : i.val < 226) :
    Array.index_usize a i = ok (a.val[i.val]!) := by
  have la : a.val.length = 226 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.index_usize_spec a i (by scalar_tac))
  rw [hr, e, ← U2rs.gb _ _ (by omega)]

theorem upd226 {α : Type} [Inhabited α] (a : Array α 226#usize) (i : Std.Usize) (v : α) (h : i.val < 226) :
    ∃ a', Array.update a i v = ok a' ∧ ∀ j < 226, a'.val[j]! = if j = i.val then v else a.val[j]! := by
  have la : a.val.length = 226 := a.property
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Array.update_spec a i v (by scalar_tac))
  refine ⟨r, hr, fun j hj => ?_⟩
  rw [e, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]

theorem usize_succ (a : Std.Usize) (h : a.val ≤ 100000) : ∃ a', a + 1#usize = ok a' ∧ a'.val = a.val + 1 := by
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Std.Usize.add_spec (x := a) (y := 1#usize) (by scalar_tac))
  have h1u : (1#usize).val = 1 := by simp
  exact ⟨r, hr, by omega⟩

theorem mdist_pts (s : Srch) (np2 : ℕ) (hp : PtsOK s np2) (a b : ℕ) (ha : a < np2) (hb : b < np2) :
    ∃ r, u2rs.cfg.mdist (s.scr.pts.val[a]!) (s.scr.pts.val[b]!) = ok r ∧ r.val = dp s a b := by
  obtain ⟨r, hr, e⟩ := wp_spec_to_exists (Geometry.mdist_spec _ _ (hp a ha) (hp b hb))
  exact ⟨r, hr, e⟩

theorem pt_lt (s : Srch) (np2 : ℕ) (hp : PtsOK s np2) (a : ℕ) (ha : a < np2) : pt s a < 131072 := by
  have := hp a ha
  unfold pt; omega

theorem prim_pick_spec (s : Srch) (np2 : Std.Usize) (hn : np2.val ≤ 226)
    (hex : ∃ a < np2.val, s.scr.inn.val[a]! = false) :
    u2rs.search.Search.prim_pick s np2 ⦃ b => b.val < np2.val ∧ s.scr.inn.val[b.val]! = false ∧
      ∀ a < np2.val, s.scr.inn.val[a]! = false → (s.scr.key.val[b.val]!).val ≤ (s.scr.key.val[a]!).val ⦄ := by
  unfold u2rs.search.Search.prim_pick u2rs.search.Search.prim_pick_loop
  apply loop.spec_decr_nat (fun p => np2.val - p.2.val)
    (fun p => p.2.val ≤ np2.val ∧ ((p.1.val = np2.val ∧ ∀ a < p.2.val, s.scr.inn.val[a]! = true) ∨
      (p.1.val < p.2.val ∧ s.scr.inn.val[p.1.val]! = false ∧
        ∀ a < p.2.val, s.scr.inn.val[a]! = false → (s.scr.key.val[p.1.val]!).val ≤ (s.scr.key.val[a]!).val)))
  · rintro ⟨b, a⟩ ⟨ha, hinv⟩
    simp only at ha hinv ⊢
    unfold u2rs.search.Search.prim_pick_loop.body
    by_cases hlt : a < np2
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have e : a.val = np2.val := by scalar_tac
      rcases hinv with ⟨_, hall⟩ | ⟨h1, h2, h3⟩
      · obtain ⟨x, hx, hf⟩ := hex
        have := hall x (by omega)
        rw [this] at hf; cases hf
      · exact ⟨by omega, h2, fun x hx => h3 x (by omega)⟩
    simp only [hlt, ite_true]
    have ha' : a.val < np2.val := by scalar_tac
    obtain ⟨a', ea, va⟩ := usize_succ a (by omega)
    rw [idx226 s.scr.inn a (by omega), bind_ok]
    by_cases hin : s.scr.inn.val[a.val]! = true
    · rw [if_pos hin, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [va]
      rcases hinv with ⟨h1, h2⟩ | ⟨h1, h2, h3⟩
      · refine Or.inl ⟨h1, fun x hx => ?_⟩
        by_cases e : x = a.val
        · rw [e]; exact hin
        · exact h2 x (by omega)
      · refine Or.inr ⟨by omega, h2, fun x hx hf => ?_⟩
        by_cases e : x = a.val
        · rw [e, hin] at hf; cases hf
        · exact h3 x (by omega) hf
    rw [if_neg hin]
    have hinf : s.scr.inn.val[a.val]! = false := by simpa using hin
    by_cases hnone : b = np2
    · rw [if_pos hnone, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [va]
      have hbv : b.val = np2.val := by rw [hnone]
      rcases hinv with ⟨_, h2⟩ | ⟨h1, _, _⟩
      swap
      · omega
      refine Or.inr ⟨by omega, hinf, fun x hx hf => ?_⟩
      by_cases e : x = a.val
      · rw [e]
      · rw [h2 x (by omega)] at hf; cases hf
    rw [if_neg hnone]
    have hbv : b.val ≠ np2.val := fun e => hnone (by scalar_tac)
    rcases hinv with ⟨h1, _⟩ | ⟨h1, h2, h3⟩
    · exact absurd h1 hbv
    rw [idx226 s.scr.key a (by omega), bind_ok, idx226 s.scr.key b (by omega), bind_ok]
    by_cases hk : s.scr.key.val[a.val]! < s.scr.key.val[b.val]!
    · rw [if_pos hk, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [va]
      have hk' : (s.scr.key.val[a.val]!).val < (s.scr.key.val[b.val]!).val := by scalar_tac
      refine Or.inr ⟨by omega, hinf, fun x hx hf => ?_⟩
      by_cases e : x = a.val
      · rw [e]
      · have := h3 x (by omega) hf; omega
    · rw [if_neg hk, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, ?_⟩, by omega⟩
      rw [va]
      have hk' : (s.scr.key.val[b.val]!).val ≤ (s.scr.key.val[a.val]!).val := by scalar_tac
      refine Or.inr ⟨by omega, h2, fun x hx hf => ?_⟩
      by_cases e : x = a.val
      · rw [e]; exact hk'
      · exact h3 x (by omega) hf
  · exact ⟨by simp, Or.inl ⟨rfl, fun a ha => by simp at ha⟩⟩

theorem prim_relax_spec (s : Srch) (np2 b : Std.Usize) (hn : np2.val ≤ 226) (hp : PtsOK s np2.val)
    (hb : b.val < np2.val) :
    u2rs.search.Search.prim_relax s np2 b ⦃ r => ∃ k, r = upd s k s.scr.inn ∧
      ∀ a < np2.val, (k.val[a]!).val =
        if s.scr.inn.val[a]! = true then (s.scr.key.val[a]!).val
        else min (s.scr.key.val[a]!).val (dp s b.val a) ⦄ := by
  unfold u2rs.search.Search.prim_relax u2rs.search.Search.prim_relax_loop
  apply loop.spec_decr_nat (fun p => np2.val - p.2.val)
    (fun p => p.2.val ≤ np2.val ∧ ∃ k, p.1 = upd s k s.scr.inn ∧
      (∀ a < np2.val, (k.val[a]!).val =
        if a < p.2.val ∧ s.scr.inn.val[a]! = false then min (s.scr.key.val[a]!).val (dp s b.val a)
        else (s.scr.key.val[a]!).val))
  · rintro ⟨self, a⟩ ⟨ha, k, hself, hk⟩
    simp only at ha hself hk ⊢
    subst hself
    unfold u2rs.search.Search.prim_relax_loop.body
    by_cases hlt : a < np2
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have e : a.val = np2.val := by scalar_tac
      refine ⟨k, rfl, fun x hx => ?_⟩
      rw [hk x hx]
      cases h : s.scr.inn.val[x]! <;> simp [e, hx]
    simp only [hlt, ite_true]
    have ha' : a.val < np2.val := by scalar_tac
    obtain ⟨a', ea, va⟩ := usize_succ a (by omega)
    have e1 : (upd s k s.scr.inn).scr.inn = s.scr.inn := rfl
    have e2 : (upd s k s.scr.inn).scr.key = k := rfl
    have e3 : (upd s k s.scr.inn).scr.pts = s.scr.pts := rfl
    rw [e1, e2, e3, idx226 s.scr.inn a (by omega), bind_ok]
    have keep : (s.scr.inn.val[a.val]! = false → (s.scr.key.val[a.val]!).val ≤ dp s b.val a.val) →
        ∀ x < np2.val, (k.val[x]!).val =
          if x < a.val + 1 ∧ s.scr.inn.val[x]! = false then min (s.scr.key.val[x]!).val (dp s b.val x)
          else (s.scr.key.val[x]!).val := by
      intro h x hx
      rw [hk x hx]
      by_cases e : x = a.val
      · subst e
        by_cases hi : s.scr.inn.val[a.val]! = false
        · rw [if_neg (fun c => lt_irrefl _ c.1), if_pos ⟨by omega, hi⟩, min_eq_left (h hi)]
        · rw [if_neg (fun c => hi c.2), if_neg (fun c => hi c.2)]
      · have : x < a.val + 1 ↔ x < a.val := by omega
        simp only [this]
    by_cases hin : s.scr.inn.val[a.val]! = true
    · rw [if_pos hin, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, k, rfl, ?_⟩, by omega⟩
      rw [va]
      exact keep (fun h => by rw [hin] at h; cases h)
    rw [if_neg hin]
    have hinf : s.scr.inn.val[a.val]! = false := by simpa using hin
    obtain ⟨dd, ed, vd⟩ := mdist_pts s np2.val hp b.val a.val hb ha'
    have hka : (k.val[a.val]!).val = (s.scr.key.val[a.val]!).val := by
      rw [hk a.val ha', if_neg (fun h => absurd h.1 (lt_irrefl _))]
    simp only [idx226 s.scr.pts b (by omega), idx226 s.scr.pts a (by omega), ed, idx226 k a (by omega), bind_ok]
    by_cases hlt2 : dd < k.val[a.val]!
    · rw [if_pos hlt2]
      have hlt2' : dd.val < (k.val[a.val]!).val := by scalar_tac
      obtain ⟨k', ek, vk⟩ := upd226 k a dd (by omega)
      rw [ek, bind_ok]
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, k', rfl, ?_⟩, by omega⟩
      rw [va]
      intro x hx
      rw [vk x (by omega)]
      split
      · rename_i e
        subst e
        rw [if_pos ⟨by omega, hinf⟩, vd, min_eq_right (by omega)]
      · rename_i e
        rw [hk x hx]
        have : x < a.val + 1 ↔ x < a.val := by omega
        simp only [this]
    · rw [if_neg hlt2, bind_ok]
      have hge : (k.val[a.val]!).val ≤ dd.val := by scalar_tac
      rw [ea, bind_ok, WP.spec_ok]
      dsimp only
      refine ⟨⟨by omega, k, rfl, ?_⟩, by omega⟩
      rw [va]
      exact keep (fun _ => by omega)
  · refine ⟨by simp, s.scr.key, rfl, fun a _ => ?_⟩
    simp

/-- the invariant of the tree built by Prim's loop -/
structure PrimInv (s : Srch) (n : ℕ) (L : ℤ) (inn : Array Bool 226#usize) (key : Array Std.I32 226#usize)
    (total : ℤ) (r : ℕ) : Prop where
  root : inn.val[0]! = true
  count : ((Finset.range n).filter (fun x => inn.val[x]! = true)).card = r
  tree : ∃ par, Spans (n - 1) par ∧ W (dp s) (n - 1) par ≤ L ∧
    (∀ x < n, inn.val[x]! = true → x ≠ 0 → par x < n ∧ inn.val[par x]! = true) ∧
    total = ∑ x ∈ (Finset.range n).filter (fun x => inn.val[x]! = true), if x = 0 then 0 else dp s x (par x)
  low : ∀ a < n, inn.val[a]! = false →
    (∀ u < n, inn.val[u]! = true → (key.val[a]!).val ≤ dp s u a) ∧
    ∃ u < n, inn.val[u]! = true ∧ (key.val[a]!).val = dp s u a
  tot0 : 0 ≤ total

theorem sum_le_W (s : Srch) (n : ℕ) (hn : 1 ≤ n) (hp : PtsOK s n) (par : ℕ → ℕ) (hsp : Spans (n - 1) par)
    (P : ℕ → Prop) [DecidablePred P] :
    ∑ x ∈ (Finset.range n).filter P, (if x = 0 then (0 : ℤ) else dp s x (par x)) ≤ W (dp s) (n - 1) par := by
  have nn : ∀ x ∈ Finset.range n, (0 : ℤ) ≤ if x = 0 then 0 else dp s x (par x) := by
    intro x hx
    rw [Finset.mem_range] at hx
    split
    · exact le_refl _
    · rename_i h
      have := (hsp x (by omega) (by omega)).1
      exact (dp_rng s _ _ (pt_lt s n hp _ hx) (pt_lt s n hp _ (by omega))).1
  refine le_trans (Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun x hx _ => nn x hx)) ?_
  have e : (Finset.range n) = Finset.range (n - 1 + 1) := by rw [show n - 1 + 1 = n by omega]
  rw [e, Finset.sum_range_succ']
  unfold W
  simp

/-- one step of Prim keeps the invariant: the point `b` of least key joins -/
theorem prim_step (s : Srch) (n : ℕ) (L : ℤ) (hn : n ≤ 226) (hp : PtsOK s n)
    (inn : Array Bool 226#usize) (key : Array Std.I32 226#usize) (total : ℤ) (r b : ℕ)
    (h : PrimInv s n L inn key total r) (hb : b < n) (hbf : inn.val[b]! = false)
    (hmin : ∀ a < n, inn.val[a]! = false → (key.val[b]!).val ≤ (key.val[a]!).val)
    (inn' : Array Bool 226#usize) (hinn : ∀ j < 226, inn'.val[j]! = if j = b then true else inn.val[j]!) :
    total + (key.val[b]!).val ≤ L ∧ 0 ≤ (key.val[b]!).val ∧ (key.val[b]!).val ≤ 200 ∧
    ∀ key' : Array Std.I32 226#usize, (∀ a < n, inn'.val[a]! = false →
        (key'.val[a]!).val = min (key.val[a]!).val (dp s b a)) →
      PrimInv s n L inn' key' (total + (key.val[b]!).val) (r + 1) := by
  obtain ⟨par, hsp, hW, hcl, htot⟩ := h.tree
  obtain ⟨hlow, u, hu, hui, hukey⟩ := h.low b hb hbf
  have hn1 : 1 ≤ n := by omega
  have k_rng : 0 ≤ (key.val[b]!).val ∧ (key.val[b]!).val ≤ 200 := by
    rw [hukey]; exact dp_rng s _ _ (pt_lt s n hp _ hu) (pt_lt s n hp _ hb)
  -- exchange
  obtain ⟨par', hsp', hpb, hag, hW'⟩ := exchange (dp s) (dp_comm s) (n - 1)
    (fun x => x < n ∧ inn.val[x]! = true) ⟨by omega, h.root⟩ par hsp
    (fun i hi h0 => hcl i hi.1 hi.2 h0) b u (by omega) (fun k => by rw [hbf] at k; cases k.2) ⟨hu, hui⟩
    (by omega)
    (by
      intro y z hy hym hz hzm
      have hyn : y < n := by omega
      have hyf : inn.val[y]! = false := by
        cases e : inn.val[y]!
        · rfl
        · exact absurd ⟨hyn, e⟩ hy
      rw [← hukey]
      exact le_trans (hmin y hyn hyf) ((h.low y hyn hyf).1 z hz.1 hz.2))
  have hb0 : b ≠ 0 := fun e => by
    have := h.root
    rw [← e, hbf] at this
    cases this
  have S' : (Finset.range n).filter (fun x => inn'.val[x]! = true) =
      insert b ((Finset.range n).filter (fun x => inn.val[x]! = true)) := by
    ext x
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_range]
    constructor
    · rintro ⟨hx, e⟩
      rw [hinn x (by omega)] at e
      by_cases h : x = b
      · exact Or.inl h
      · rw [if_neg h] at e; exact Or.inr ⟨hx, e⟩
    · rintro (rfl | ⟨hx, e⟩)
      · exact ⟨hb, by rw [hinn x (by omega), if_pos rfl]⟩
      · refine ⟨hx, ?_⟩
        rw [hinn x (by omega)]
        split
        · rfl
        · exact e
  have bS : b ∉ (Finset.range n).filter (fun x => inn.val[x]! = true) := by
    simp only [Finset.mem_filter, not_and]
    intro _ e
    rw [hbf] at e; cases e
  have htot' : total + (key.val[b]!).val =
      ∑ x ∈ (Finset.range n).filter (fun x => inn'.val[x]! = true), if x = 0 then 0 else dp s x (par' x) := by
    rw [S', Finset.sum_insert bS, if_neg hb0, hpb, htot, hukey, add_comm (∑ x ∈ _, _), dp_comm s b u]
    congr 1
    refine Finset.sum_congr rfl (fun x hx => ?_)
    rw [Finset.mem_filter, Finset.mem_range] at hx
    rw [hag x ⟨hx.1, hx.2⟩]
  have hW2 : W (dp s) (n - 1) par' ≤ L := le_trans hW' hW
  refine ⟨?_, k_rng.1, k_rng.2, fun key' hk' => ?_⟩
  · rw [htot']
    exact le_trans (sum_le_W s n hn1 hp par' hsp' _) hW2
  have inn_of : ∀ x < n, inn.val[x]! = true → inn'.val[x]! = true := by
    intro x hx e
    rw [hinn x (by omega)]
    split
    · rfl
    · exact e
  have inn'b : inn'.val[b]! = true := by rw [hinn b (by omega), if_pos rfl]
  refine ⟨inn_of 0 (by omega) h.root, ?_, ⟨par', hsp', hW2, ?_, htot'⟩, ?_, ?_⟩
  · rw [S', Finset.card_insert_of_notMem bS, h.count]
  · intro x hx hxi hx0
    by_cases e : x = b
    · rw [e, hpb]; exact ⟨hu, inn_of u hu hui⟩
    · rw [hinn x (by omega), if_neg e] at hxi
      rw [hag x ⟨hx, hxi⟩]
      exact ⟨(hcl x hx hxi hx0).1, inn_of _ (hcl x hx hxi hx0).1 (hcl x hx hxi hx0).2⟩
  · intro a ha haf
    have hab : a ≠ b := fun e => by rw [e, inn'b] at haf; cases haf
    have haf0 : inn.val[a]! = false := by rwa [hinn a (by omega), if_neg hab] at haf
    obtain ⟨l1, v, hv, hvi, hvk⟩ := h.low a ha haf0
    rw [hk' a ha haf]
    constructor
    · intro x hx hxi
      by_cases e : x = b
      · rw [e]; exact min_le_right _ _
      · rw [hinn x (by omega), if_neg e] at hxi
        exact le_trans (min_le_left _ _) (l1 x hx hxi)
    · rcases le_total (key.val[a]!).val (dp s b a) with c | c
      · exact ⟨v, hv, inn_of v hv hvi, by rw [min_eq_left c]; exact hvk⟩
      · exact ⟨b, hb, inn'b, by rw [min_eq_right c]⟩
  · have := h.tot0; omega

/-- **`mst_ok` passes when some spanning tree of the scratch points is no longer than `r1`.** -/
theorem mst_ok_spec (s : Srch) (np2 : Std.Usize) (r1 : Std.I32) (h1 : 1 ≤ np2.val) (hn : np2.val ≤ 226)
    (hp : PtsOK s np2.val)
    (htree : ∃ par, Spans (np2.val - 1) par ∧ W (dp s) (np2.val - 1) par ≤ r1.val) :
    u2rs.search.Search.mst_ok s np2 r1 ⦃ r => r.1 = true ∧ ∃ k i, r.2 = upd s k i ⦄ := by
  have hr1 : r1.val ≤ 2147483647 := by scalar_tac
  unfold u2rs.search.Search.mst_ok u2rs.search.Search.mst_ok_loop0
  apply WP.spec_bind (loop.spec_decr_nat (fun p => np2.val - p.2.val)
    (fun p => p.2.val ≤ np2.val ∧ ∃ k i, p.1 = upd s k i ∧
      ∀ a < p.2.val, (k.val[a]!).val = dp s 0 a ∧ i.val[a]! = false)
    (post := fun r : Srch => ∃ k i, r = upd s k i ∧ ∀ a < np2.val, (k.val[a]!).val = dp s 0 a ∧ i.val[a]! = false)
    _ (s, 0#usize) ?body0 ⟨by simp, s.scr.key, s.scr.inn, rfl, fun a ha => by simp at ha⟩)
  case body0 =>
    rintro ⟨self, a⟩ ⟨ha, k, i, hself, hk⟩
    simp only at ha hself hk ⊢
    subst hself
    unfold u2rs.search.Search.mst_ok_loop0.body
    by_cases hlt : a < np2
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      have e : a.val = np2.val := by scalar_tac
      exact ⟨k, i, rfl, fun x hx => hk x (by omega)⟩
    simp only [hlt, ite_true]
    have ha' : a.val < np2.val := by scalar_tac
    obtain ⟨a', ea, va⟩ := usize_succ a (by omega)
    have e1 : (upd s k i).scr.inn = i := rfl
    have e2 : (upd s k i).scr.key = k := rfl
    have e3 : (upd s k i).scr.pts = s.scr.pts := rfl
    have v0 : (0#usize).val = 0 := by simp
    obtain ⟨dd, ed, vd⟩ := mdist_pts s np2.val hp 0 a.val (by omega) ha'
    obtain ⟨k', ek, vk⟩ := upd226 k a dd (by omega)
    obtain ⟨i', ei, vi⟩ := upd226 i a false (by omega)
    rw [e1, e2, e3, idx226 s.scr.pts 0#usize (by omega), bind_ok, idx226 s.scr.pts a (by omega), bind_ok, v0, ed,
      bind_ok, ek, bind_ok, ei, bind_ok, ea, bind_ok, WP.spec_ok]
    dsimp only
    refine ⟨⟨by omega, k', i', rfl, fun x hx => ?_⟩, by omega⟩
    rw [vk x (by omega), vi x (by omega)]
    split
    · rename_i e
      exact ⟨by rw [vd, e], rfl⟩
    · exact hk x (by omega)
  rintro self1 ⟨k, i, hself, hk⟩
  subst hself
  have v0 : (0#usize).val = 0 := by simp
  have v1 : (1#usize).val = 1 := by simp
  obtain ⟨i0, ei, vi⟩ := upd226 i 0#usize true (by omega)
  have e1 : (upd s k i).scr.inn = i := rfl
  rw [e1, ei, bind_ok]
  -- the tree of the root alone
  have S0 : (Finset.range np2.val).filter (fun x => i0.val[x]! = true) = {0} := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_singleton]
    constructor
    · rintro ⟨hx, e⟩
      by_contra h
      rw [vi x (by omega), v0, if_neg h, (hk x hx).2] at e
      cases e
    · rintro rfl
      exact ⟨by omega, by rw [vi 0 (by omega), v0, if_pos rfl]⟩
  have inv0 : PrimInv s np2.val r1.val i0 k 0 1 := by
    obtain ⟨par, hsp, hW⟩ := htree
    refine ⟨by rw [vi 0 (by omega), v0, if_pos rfl], by rw [S0]; rfl, ⟨par, hsp, hW, ?_, ?_⟩, ?_, le_refl _⟩
    · intro x hx e hx0
      rw [vi x (by omega), v0, if_neg hx0, (hk x hx).2] at e
      cases e
    · rw [S0, Finset.sum_singleton, if_pos rfl]
    · intro a ha haf
      have only0 : ∀ u < np2.val, i0.val[u]! = true → u = 0 := by
        intro u hu e
        by_contra h
        rw [vi u (by omega), v0, if_neg h, (hk u hu).2] at e
        cases e
      refine ⟨fun u hu e => ?_, 0, by omega, by rw [vi 0 (by omega), v0, if_pos rfl], (hk a ha).1⟩
      rw [only0 u hu e, (hk a ha).1]
  have h0z : (0#i32 : Std.I32).val ≤ 200 * (((1#usize).val : ℕ) : ℤ) := by
    have z : (0#i32 : Std.I32).val = 0 := rfl
    rw [v1, z]; omega
  unfold u2rs.search.Search.mst_ok_loop1
  apply WP.spec_bind (loop.spec_decr_nat (fun p => np2.val - p.2.2.1.val)
    (fun p => p.2.2.1.val ≤ np2.val ∧ p.2.2.2 = false ∧ p.2.1.val ≤ 200 * (p.2.2.1.val : ℤ) ∧
      ∃ k i, p.1 = upd s k i ∧ PrimInv s np2.val r1.val i k p.2.1.val p.2.2.1.val)
    (post := fun r : Srch × Bool => r.2 = false ∧ ∃ k i, r.1 = upd s k i)
    _ (upd s k i0, 0#i32, 1#usize, false) ?body1
    ⟨by simpa using h1, rfl, h0z, k, i0, rfl, by rw [v1]; exact inv0⟩)
  case body1 =>
    rintro ⟨self, total, r, ov⟩ ⟨hr, hov, htb, k, i, hself, inv⟩
    simp only at hr hov htb hself inv ⊢
    subst hself hov
    unfold u2rs.search.Search.mst_ok_loop1.body
    by_cases hlt : r < np2
    swap
    · simp only [hlt, ite_false, WP.spec_ok]
      exact ⟨trivial, k, i, rfl⟩
    simp only [hlt, ite_true, Bool.false_eq_true, ite_false]
    have hr' : r.val < np2.val := by scalar_tac
    have e1 : (upd s k i).scr.inn = i := rfl
    have e2 : (upd s k i).scr.key = k := rfl
    have e3 : (upd s k i).scr.pts = s.scr.pts := rfl
    have hex : ∃ a < np2.val, i.val[a]! = false := by
      by_contra hc
      push_neg at hc
      have : (Finset.range np2.val).filter (fun x => i.val[x]! = true) = Finset.range np2.val := by
        apply Finset.filter_true_of_mem
        intro x hx
        rw [Finset.mem_range] at hx
        simpa using hc x hx
      have c := inv.count
      rw [this, Finset.card_range] at c
      omega
    apply WP.spec_bind (prim_pick_spec (upd s k i) np2 hn hex)
    intro b ⟨hb, hbf, hmin⟩
    rw [e1] at hbf hmin ⊢
    rw [e2] at hmin ⊢
    have li : i.val.length = 226 := i.property
    have lk : k.val.length = 226 := k.property
    apply WP.spec_bind (Array.index_mut_usize_spec i b (by scalar_tac))
    rintro ⟨v, back⟩ ⟨_, hback⟩
    subst hback
    obtain ⟨i', ei', eback⟩ := wp_spec_to_exists (Array.update_spec i b true (by scalar_tac))
    have vi' : ∀ j < 226, i'.val[j]! = if j = b.val then true else i.val[j]! := by
      intro j hj
      rw [eback, Std.Array.set_val_eq, U2rs.gsetv _ _ _ _ (by omega)]
    have step := prim_step s np2.val r1.val hn hp i k total.val r.val b.val inv hb hbf hmin i' vi'
    obtain ⟨hle, k0, k200, hkeep⟩ := step
    try dsimp only
    try rw [idx226 k b (by omega)]
    simp only [bind_ok]
    have tot0 := inv.tot0
    obtain ⟨total1, et, vt⟩ := wp_spec_to_exists
      (IScalar.add_spec (x := total) (y := k.val[b.val]!) (by scalar_tac) (by scalar_tac))
    have hng : ¬ total1 > r1 := by
      intro c
      have : r1.val < total1.val := by scalar_tac
      omega
    simp only [et, bind_ok, hng, ite_false]
    have e4 : ({ upd s k i with scr := { (upd s k i).scr with inn := i' } } : Srch) = upd s k i' := rfl
    apply WP.spec_bind (Pₘ := fun p : Srch × Bool => p.2 = false ∧ ∃ k', p.1 = upd s k' i' ∧
      PrimInv s np2.val r1.val i' k' total1.val (r.val + 1))
    · have hp' : PtsOK (upd s k i') np2.val := hp
      obtain ⟨self2, e, k', hs2, hk'⟩ := wp_spec_to_exists (prim_relax_spec (upd s k i') np2 b hn hp' hb)
      show WP.spec (do
          let self2 ← u2rs.search.Search.prim_relax (upd s k (i.set b true)) np2 b
          ok (self2, false))
        (fun p : Srch × Bool => p.2 = false ∧ ∃ k', p.1 = upd s k' i' ∧
          PrimInv s np2.val r1.val i' k' total1.val (r.val + 1))
      rw [← eback, e, bind_ok, WP.spec_ok]
      refine ⟨rfl, k', hs2, ?_⟩
      rw [vt]
      refine hkeep k' (fun a ha haf => ?_)
      have := hk' a ha
      have e5 : (upd s k i').scr.inn = i' := rfl
      have e6 : (upd s k i').scr.key = k := rfl
      have e7 : dp (upd s k i') = dp s := rfl
      rw [e5, haf, e6, e7] at this
      simpa using this
    rintro ⟨self1, ov1⟩ ⟨ho, k', hs1, inv'⟩
    have ho : ov1 = false := ho
    have hs1 : self1 = upd s k' i' := hs1
    obtain ⟨r2, er, vr⟩ := usize_succ r (by omega)
    try simp only [er, bind_ok]
    show WP.spec (ok (ControlFlow.cont (self1, total1, r2, ov1))) _
    rw [WP.spec_ok]
    dsimp only
    have hk200 : total1.val ≤ 200 * r2.val := by rw [vt, vr]; push_cast; omega
    exact ⟨⟨by omega, ho, hk200, k', i', hs1, by rw [vr]; exact inv'⟩, by omega⟩
  rintro ⟨self2, ov⟩ ⟨ho, k', i', hs2⟩
  have ho' : ov = false := ho
  have hs' : self2 = upd s k' i' := hs2
  subst ho'
  show WP.spec (ok (decide (¬ false = true), self2)) (fun r => r.1 = true ∧ ∃ k i, r.2 = upd s k i)
  rw [WP.spec_ok]
  exact ⟨by simp, k', i', hs'⟩

end U2rs.Travel
