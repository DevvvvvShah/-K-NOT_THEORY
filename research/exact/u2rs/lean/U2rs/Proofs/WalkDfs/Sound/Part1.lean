import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap
import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.WalkDfs.Memo

/-! Part 1 of 3 of `U2rs.Proofs.WalkDfs.Sound` (split so that editing one lemma rechecks less). -/

set_option maxRecDepth 20000
open Aeneas Aeneas.Std Result ControlFlow
namespace U2rs
namespace WalkDfs
local macro "okinj " h:ident : tactic => `(tactic| first
  | (replace $h := Aeneas.Std.Result.ok_injective $h; subst $h)
  | (simp only [Bool.false_eq_true, ite_true, ite_false, ok.injEq] at $h:ident; subst $h)
  | (exfalso; simp at $h:ident; done))
local macro "stepd" : tactic => `(tactic| (step <;> first | assumption | omega | scalar_tac | simp_all))

/-! ## 4. Goal 2: `w3_dfsc_loop0` and mutual fixpoint induction `w3_dfsc_sound` -/

/-- The fields of `gw` that the walk search writes outside `w_hc`. -/
def OtherEq (s s' : Srch) : Prop :=
  s' = { s with gw := { s.gw with
    gct := s'.gw.gct, w_states := s'.gw.w_states, w_hins := s'.gw.w_hins, w_cins := s'.gw.w_cins,
    wpc := s'.gw.wpc, w_fl := s'.gw.w_fl, w_dead1 := s'.gw.w_dead1 } }

/-- The states that the walk search can reach: other writes, and successful `w_hc` calls (the only writes of the
heuristic cache `ghh` and of the lazy rows `w_br`, `w_brok`). A cache invariant is proved by induction on this. -/
inductive Reach : Srch → Srch → Prop
  | refl (s) : Reach s s
  | other {s s'} : OtherEq s s' → Reach s s'
  | hc {s r m2 h s'} : 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
      u2rs.gw3.Search.w_hc s r m2 = ok (h, s') → Reach s s'
  | trans {s1 s2 s3} : Reach s1 s2 → Reach s2 s3 → Reach s1 s3

/-- Frame of `w3_dfsc` / `w3_root_children` / `w3_children`. -/
def DfsFrame (s s' : Srch) : Prop :=
  (s' = { s with gw := { s.gw with
    ghh := s'.gw.ghh, gct := s'.gw.gct, w_states := s'.gw.w_states,
    w_hins := s'.gw.w_hins, w_cins := s'.gw.w_cins, w_br := s'.gw.w_br,
    w_brok := s'.gw.w_brok, wpc := s'.gw.wpc, w_fl := s'.gw.w_fl,
    w_dead1 := s'.gw.w_dead1 } }) ∧ Reach s s'

theorem DfsFrame.refl (s : Srch) : DfsFrame s s := ⟨rfl, Reach.refl s⟩

theorem DfsFrame.trans {s1 s2 s3 : Srch} (h12 : DfsFrame s1 s2) (h23 : DfsFrame s2 s3) :
    DfsFrame s1 s3 := by
  refine ⟨?_, h12.2.trans h23.2⟩
  have a := h12.1; have b := h23.1
  rw [b, a]

theorem DfsFrame.other {s s' : Srch} (h : OtherEq s s') : DfsFrame s s' := by
  refine ⟨?_, Reach.other h⟩
  unfold OtherEq at h
  rw [h]

/-- `w_brow` leaves the cycle memo table `gct` untouched. -/
theorem w_brow_gct (s s' : Srch) (rem : Std.Usize)
    (hok : u2rs.gw3.Search.w_brow s rem = ok s') : s'.gw.gct = s.gw.gct := by
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
  have hg : t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.gct := by
    unfold u2rs.gw3.Search.w_brow_loop at ht
    refine loop_ok_inv _ (fun _ => True) (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.gct) ?_ _ _ trivial ht
    intro x cf _ hbody
    cases cf with
    | cont _ => trivial
    | done y =>
      unfold u2rs.gw3.Search.w_brow_loop.body at hbody
      repeat' first
        | (obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody)
        | split at hbody
      all_goals first
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody; rfl)
        | (simp at hbody; done)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107⟩ := t
  obtain ⟨⟨_, _⟩, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  subst hok
  exact hg

theorem w_hv_gct (s s' : Srch) (q : Std.I32) (mask : Std.U32) (h : Std.I32)
    (hok : u2rs.gw3.Search.w_hv s q mask = ok (h, s')) : s'.gw.gct = s.gw.gct := by
  unfold u2rs.gw3.Search.w_hv at hok
  iterate 4 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; rfl
  · iterate 4 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    have h1 : s1.gw.gct = s.gw.gct := by
      split at hs1
      · replace hs1 := Aeneas.Std.Result.ok_injective hs1; subst hs1; rfl
      · exact w_brow_gct _ _ _ hs1
    repeat' first
      | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
      | split at hok
    all_goals first
      | (replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; exact h1)
      | (simp at hok; done)

theorem w_h_gct (s s' : Srch) (q : Std.I32) (mask : Std.U32) (h : Std.I32)
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) : s'.gw.gct = s.gw.gct := by
  unfold u2rs.gw3.Search.w_h at hok
  split at hok
  · exact w_hv_gct _ _ _ _ _ hok
  · repeat' first
      | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
      | split at hok
    all_goals first
      | (replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; rfl)
      | (simp at hok; done)

/-- `w_hc` leaves the cycle memo table `gct` untouched. -/
theorem w_hc_gct (s : Srch) (r : Std.I32) (m2 : Std.U32) (h : Std.I32) (s' : Srch)
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) : s'.gw.gct = s.gw.gct := by
  unfold u2rs.gw3.Search.w_hc at hok
  iterate 8 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
  have hg : t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.gct := by
    unfold u2rs.gw3.Search.w_hc_loop at ht
    refine loop_ok_inv _ (fun _ => True) (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.gct) ?_ _ _ trivial ht
    intro x cf _ hbody
    cases cf with
    | cont _ => trivial
    | done y =>
      unfold u2rs.gw3.Search.w_hc_loop.body at hbody
      repeat' first
        | (obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody)
        | split at hbody
      all_goals first
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody; rfl)
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody
           exact w_h_gct _ _ _ _ _ ‹u2rs.gw3.Search.w_h _ _ _ = ok _›)
        | (simp at hbody; done)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107⟩ := t
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [← (Prod.mk.inj hok).2]
  exact hg

theorem w_brow_dead1 (s s' : Srch) (rem : Std.Usize)
    (hok : u2rs.gw3.Search.w_brow s rem = ok s') : s'.gw.w_dead1 = s.gw.w_dead1 := by
  unfold u2rs.gw3.Search.w_brow at hok
  obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
  have hg : t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.w_dead1 := by
    unfold u2rs.gw3.Search.w_brow_loop at ht
    refine loop_ok_inv _ (fun _ => True) (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.w_dead1) ?_ _ _ trivial ht
    intro x cf _ hbody
    cases cf with
    | cont _ => trivial
    | done y =>
      unfold u2rs.gw3.Search.w_brow_loop.body at hbody
      repeat' first
        | (obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody)
        | split at hbody
      all_goals first
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody; rfl)
        | (simp at hbody; done)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107⟩ := t
  obtain ⟨⟨_, _⟩, _, hok⟩ := bind_eq_ok hok
  obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  replace hok := Aeneas.Std.Result.ok_injective hok
  subst hok
  exact hg

theorem w_hv_dead1 (s s' : Srch) (q : Std.I32) (mask : Std.U32) (h : Std.I32)
    (hok : u2rs.gw3.Search.w_hv s q mask = ok (h, s')) : s'.gw.w_dead1 = s.gw.w_dead1 := by
  unfold u2rs.gw3.Search.w_hv at hok
  iterate 4 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  split at hok
  · replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; rfl
  · iterate 4 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
    obtain ⟨s1, hs1, hok⟩ := bind_eq_ok hok
    have h1 : s1.gw.w_dead1 = s.gw.w_dead1 := by
      split at hs1
      · replace hs1 := Aeneas.Std.Result.ok_injective hs1; subst hs1; rfl
      · exact w_brow_dead1 _ _ _ hs1
    repeat' first
      | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
      | split at hok
    all_goals first
      | (replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; exact h1)
      | (simp at hok; done)

theorem w_h_dead1 (s s' : Srch) (q : Std.I32) (mask : Std.U32) (h : Std.I32)
    (hok : u2rs.gw3.Search.w_h s q mask = ok (h, s')) : s'.gw.w_dead1 = s.gw.w_dead1 := by
  unfold u2rs.gw3.Search.w_h at hok
  split at hok
  · exact w_hv_dead1 _ _ _ _ _ hok
  · repeat' first
      | (obtain ⟨_, _, hok⟩ := bind_eq_ok hok)
      | split at hok
    all_goals first
      | (replace hok := Aeneas.Std.Result.ok_injective hok; cases hok; rfl)
      | (simp at hok; done)

theorem w_hc_dead1 (s : Srch) (r : Std.I32) (m2 : Std.U32) (h : Std.I32) (s' : Srch)
    (hok : u2rs.gw3.Search.w_hc s r m2 = ok (h, s')) : s'.gw.w_dead1 = s.gw.w_dead1 := by
  unfold u2rs.gw3.Search.w_hc at hok
  iterate 8 obtain ⟨_, _, hok⟩ := bind_eq_ok hok
  obtain ⟨t, ht, hok⟩ := bind_eq_ok hok
  have hg : t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.w_dead1 := by
    unfold u2rs.gw3.Search.w_hc_loop at ht
    refine loop_ok_inv _ (fun _ => True) (fun t => t.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 = s.gw.w_dead1) ?_ _ _ trivial ht
    intro x cf _ hbody
    cases cf with
    | cont _ => trivial
    | done y =>
      unfold u2rs.gw3.Search.w_hc_loop.body at hbody
      repeat' first
        | (obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody)
        | split at hbody
      all_goals first
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody; rfl)
        | (replace hbody := Aeneas.Std.Result.ok_injective hbody; cases hbody
           exact w_h_dead1 _ _ _ _ _ ‹u2rs.gw3.Search.w_h _ _ _ = ok _›)
        | (simp at hbody; done)
  obtain ⟨x0, x1, x2, x3, x4, x5, x6, x7, x8, x9, x10, x11, x12, x13, x14, x15, x16, x17, x18, x19, x20, x21, x22, x23, x24, x25, x26, x27, x28, x29, x30, x31, x32, x33, x34, x35, x36, x37, x38, x39, x40, x41, x42, x43, x44, x45, x46, x47, x48, x49, x50, x51, x52, x53, x54, x55, x56, x57, x58, x59, x60, x61, x62, x63, x64, x65, x66, x67, x68, x69, x70, x71, x72, x73, x74, x75, x76, x77, x78, x79, x80, x81, x82, x83, x84, x85, x86, x87, x88, x89, x90, x91, x92, x93, x94, x95, x96, x97, x98, x99, x100, x101, x102, x103, x104, x105, x106, x107⟩ := t
  replace hok := Aeneas.Std.Result.ok_injective hok
  rw [← (Prod.mk.inj hok).2]
  exact hg

/-- Consistency of a Rust state `s` with the read-only `DfsEnv` (preserved by `DfsFrame`). -/
structure EnvMatch (env : DfsEnv) (s : Srch) : Prop where
  hhd : s.hd.val = (env.hd : Int)
  htl : s.tl.val = (env.tl : Int)
  hfull : s.gw.w_full.val = env.w_full
  hwr : s.gw.w_r.val = (env.w_r : Int)
  ht0 : s.gw.w3_t0.val = env.w3_t0
  ht1 : s.gw.w3_t1.val = env.w3_t1
  ht0_rng : env.w3_t0 < 6
  ht1_rng : env.w3_t1 < 6
  hcinf_len : s.cinf.val.length = 131072
  hcinf_eq : ∀ p < 131072, (s.cinf.val[p]!).val = env.cinf p
  hcobl_len : s.cobl.val.length = 131072
  hcobl_eq : ∀ p < 131072, (s.cobl.val[p]!).val = env.cov p
  hhc : ∀ s1 r m2 h s2, DfsFrame s s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.w_hc s1 r m2 = ok (h, s2) →
    DfsFrame s1 s2 ∧ 0 ≤ h.val ∧ (r.val ≠ (env.tl : Int) → 1 ≤ h.val) ∧
    ∀ d : Nat, (d : Int) + 1 + env.H r.val.toNat m2.val ≤ (env.w_r : Int) →
      (d : Int) + 1 + h.val ≤ (env.w_r : Int)
  hwc : ∀ s1 r m2 a2 d1 b, DfsFrame s s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.wc_pass s1 r m2 a2 d1 = ok b →
    env.wcPass r.val.toNat m2.val (a2.val % 32) ((a2.val / 32) % 32) ((a2.val / 1024) % 32) → b = true

theorem EnvMatch.of_frame {env : DfsEnv} {s s1 : Srch} (hE : EnvMatch env s) (hF : DfsFrame s s1) :
    EnvMatch env s1 where
  hhd := by rw [hF.1]; exact hE.hhd
  htl := by rw [hF.1]; exact hE.htl
  hfull := by rw [hF.1]; exact hE.hfull
  hwr := by rw [hF.1]; exact hE.hwr
  ht0 := by rw [hF.1]; exact hE.ht0
  ht1 := by rw [hF.1]; exact hE.ht1
  ht0_rng := hE.ht0_rng
  ht1_rng := hE.ht1_rng
  hcinf_len := by rw [hF.1]; exact hE.hcinf_len
  hcinf_eq := by rw [hF.1]; exact hE.hcinf_eq
  hcobl_len := by rw [hF.1]; exact hE.hcobl_len
  hcobl_eq := by rw [hF.1]; exact hE.hcobl_eq
  hhc := fun s2 r m2 h s3 hF12 => hE.hhc s2 r m2 h s3 (hF.trans hF12)
  hwc := fun s2 r m2 a2 d1 b hF12 => hE.hwc s2 r m2 a2 d1 b (hF.trans hF12)

/-- Validity of a node `P` visited by `w3_dfsc` (either the root at depth 0 or a valid child). -/
structure ValidNode (env : DfsEnv) (P : DfsState) : Prop where
  hq : P.q < 131072
  hq_ok : P.q = env.hd ∨ (env.cinf P.q &&& 128) = 0
  hmask : P.mask < 1024
  /-- strict: the step counts are packed into 5 bits, and `w_r` can be 32 -/
  hdepth : P.depth < env.w_r
  hl1 : P.l1 < 6 ∨ (P.depth = 0 ∧ P.l1 = 7)
  hl2 : P.l2 < 6 ∨ P.l2 = 7
  hroot_l1 : P.depth = 0 → P.l1 = env.l1_root

/-- `Y` is the child of `P` by the letter `Y.l1` (no pruning test). -/
def ChildOf (env : DfsEnv) (P Y : DfsState) : Prop :=
  Y.l1 < 6 ∧ (Y.q : Int) = (P.q : Int) + stepDelta Y.l1 ∧ Y.mask = (P.mask ||| env.cov Y.q) ∧ Y.l2 = P.l1 ∧
  Y.ax = P.ax + (if Y.l1 / 2 = 0 then 1 else 0) ∧ Y.ay = P.ay + (if Y.l1 / 2 = 1 then 1 else 0) ∧
  Y.az = P.az + (if Y.l1 / 2 = 2 then 1 else 0)

theorem ChildOf.eq {env : DfsEnv} {P A Y : DfsState} (hA : ChildOf env P A) (hY : ChildOf env P Y)
    (h : A.l1 = Y.l1) : A = Y := by
  obtain ⟨-, a1, a2, a3, a4, a5, a6⟩ := hA
  obtain ⟨-, y1, y2, y3, y4, y5, y6⟩ := hY
  have hq : A.q = Y.q := by rw [h] at a1; omega
  obtain ⟨aq, am, al1, al2, aax, aay, aaz⟩ := A
  obtain ⟨yq, ym, yl1, yl2, yax, yay, yaz⟩ := Y
  dsimp only at *
  subst h hq
  rw [DfsState.mk.injEq]
  exact ⟨rfl, by rw [a2, y2], rfl, by rw [a3, y3], by rw [a4, y4], by rw [a5, y5], by rw [a6, y6]⟩

/-- Child state stored at slot `j` of `(nb, nm, kd, na)` (with parent's `l1`). -/
def slotState (nb : Array Std.I32 6#usize) (nm : Array Std.U32 6#usize)
    (kd : Array Std.I32 6#usize) (na : Array Std.U32 6#usize) (l1_par : Nat) (j : Nat) : DfsState :=
  let a := (na.val[j]!).val
  { q := (nb.val[j]!).val.toNat, mask := (nm.val[j]!).val, l1 := (kd.val[j]!).val.toNat,
    l2 := l1_par, ax := a % 32, ay := (a / 32) % 32, az := (a / 1024) % 32 }

/-- List of the `c - i` remaining child states `slotState ... j` for `j = i, ..., c - 1`. -/
def childrenFrom (nb : Array Std.I32 6#usize) (nm : Array Std.U32 6#usize)
    (kd : Array Std.I32 6#usize) (na : Array Std.U32 6#usize) (l1_par c i : Nat) : List DfsState :=
  (List.range (c - i)).map (fun off => slotState nb nm kd na l1_par (i + off))

theorem childrenFrom_nil {nb nm kd na l1_par c i} (h : c ≤ i) :
    childrenFrom nb nm kd na l1_par c i = [] := by
  unfold childrenFrom
  rw [show c - i = 0 by omega]; rfl

theorem childrenFrom_cons {nb nm kd na l1_par c i} (h : i < c) :
    childrenFrom nb nm kd na l1_par c i =
      slotState nb nm kd na l1_par i :: childrenFrom nb nm kd na l1_par c (i + 1) := by
  unfold childrenFrom
  rw [show c - i = (c - (i + 1)) + 1 by omega, List.range_succ_eq_map, List.map_cons,
    List.map_map, Nat.add_zero]
  congr 1
  apply List.map_congr_left
  intro off _
  simp only [Function.comp_apply, show i + (off + 1) = (i + 1) + off by omega]

theorem mem_childrenFrom_iff {nb nm kd na l1_par c i Y} :
    Y ∈ childrenFrom nb nm kd na l1_par c i ↔
      ∃ j, i ≤ j ∧ j < c ∧ Y = slotState nb nm kd na l1_par j := by
  unfold childrenFrom
  rw [List.mem_map]
  constructor
  · rintro ⟨off, hoff, rfl⟩
    rw [List.mem_range] at hoff
    exact ⟨i + off, by omega, by omega, rfl⟩
  · rintro ⟨j, h1, h2, rfl⟩
    exact ⟨j - i, List.mem_range.mpr (by omega), by rw [show i + (j - i) = j by omega]⟩

end WalkDfs
end U2rs
