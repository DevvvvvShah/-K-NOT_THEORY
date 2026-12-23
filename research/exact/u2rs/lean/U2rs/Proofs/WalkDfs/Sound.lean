import U2rs.Proofs.Rel
import U2rs.Proofs.StdSpecs
import U2rs.Proofs.Masks
import U2rs.Proofs.WalkAbs
import L42.SP.GW.Gap
import U2rs.Proofs.WalkDfs.Common
import U2rs.Proofs.WalkDfs.Memo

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
  hselfc : s.c.selfc = false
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
    DfsFrame s1 s2 ∧ 0 ≤ h.val ∧
    ∀ d : Nat, (d : Int) + 1 + env.H r.val.toNat m2.val ≤ (env.w_r : Int) →
      (d : Int) + 1 + h.val ≤ (env.w_r : Int)
  hwc : ∀ s1 r m2 a2 d1 b, DfsFrame s s1 → 0 ≤ r.val → r.val < 131072 → m2.val < 1024 →
    u2rs.gw3.Search.wc_pass s1 r m2 a2 d1 = ok b →
    env.wcPass r.val.toNat m2.val (a2.val % 32) ((a2.val / 32) % 32) ((a2.val / 1024) % 32) → b = true

theorem EnvMatch.of_frame {env : DfsEnv} {s s1 : Srch} (hE : EnvMatch env s) (hF : DfsFrame s s1) :
    EnvMatch env s1 where
  hhd := by rw [hF.1]; exact hE.hhd
  htl := by rw [hF.1]; exact hE.htl
  hselfc := by rw [hF.1]; exact hE.hselfc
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
  hdepth : P.depth ≤ env.w_r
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

/-- Insertion-sort inner shift loop of `w3_dfsc_loop0`. -/
theorem w3_dfsc_loop0_loop0_spec
    (nb hv kd : Array Std.I32 6#usize) (nm na : Array Std.U32 6#usize) (h b0 : Std.I32)
    (c : Nat) (hc : c < 6) (hb0 : b0.val = (c : Int) - 1)
    {nb1 hv1 kd1 : Array Std.I32 6#usize} {nm1 na1 : Array Std.U32 6#usize} {b3 : Std.I32}
    (hok : u2rs.gw3.Search.w3_dfsc_loop0_loop0 nb hv kd nm na h b0 = ok (nb1, hv1, kd1, nm1, na1, b3)) :
    -1 ≤ b3.val ∧ b3.val + 1 ≤ c ∧
    (∀ j < c, ∃ j' < c + 1, j' ≠ (b3.val + 1).toNat ∧
      nb1.val[j']! = nb.val[j]! ∧ nm1.val[j']! = nm.val[j]! ∧
      kd1.val[j']! = kd.val[j]! ∧ na1.val[j']! = na.val[j]!) ∧
    (∀ j' < c + 1, j' ≠ (b3.val + 1).toNat → ∃ j < c,
      nb1.val[j']! = nb.val[j]! ∧ nm1.val[j']! = nm.val[j]! ∧
      kd1.val[j']! = kd.val[j]! ∧ na1.val[j']! = na.val[j]!) := by
  unfold u2rs.gw3.Search.w3_dfsc_loop0_loop0 at hok
  refine loop_ok_inv
    _
    (fun p =>
      let nb' := p.1
      let kd' := p.2.2.1
      let nm' := p.2.2.2.1
      let na' := p.2.2.2.2.1
      let b' := p.2.2.2.2.2
      (-1 : Int) ≤ b'.val ∧ b'.val + 1 ≤ (c : Int) ∧
      (∀ j < c, (j : Int) ≤ b'.val →
        nb'.val[j]! = nb.val[j]! ∧ nm'.val[j]! = nm.val[j]! ∧
        kd'.val[j]! = kd.val[j]! ∧ na'.val[j]! = na.val[j]!) ∧
      (∀ j < c, b'.val < (j : Int) →
        nb'.val[j + 1]! = nb.val[j]! ∧ nm'.val[j + 1]! = nm.val[j]! ∧
        kd'.val[j + 1]! = kd.val[j]! ∧ na'.val[j + 1]! = na.val[j]!))
    (fun r =>
      let nb' := r.1
      let kd' := r.2.2.1
      let nm' := r.2.2.2.1
      let na' := r.2.2.2.2.1
      let b' := r.2.2.2.2.2
      (-1 : Int) ≤ b'.val ∧ b'.val + 1 ≤ (c : Int) ∧
      (∀ j < c, ∃ j' < c + 1, j' ≠ (b'.val + 1).toNat ∧
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) ∧
      (∀ j' < c + 1, j' ≠ (b'.val + 1).toNat → ∃ j < c,
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!))
    ?_ (nb, hv, kd, nm, na, b0) (nb1, hv1, kd1, nm1, na1, b3)
    ⟨by show (-1 : Int) ≤ b0.val; omega, by show b0.val + 1 ≤ (c : Int); omega,
      fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun j h1 h2 => by change b0.val < (j : Int) at h2; omega⟩ hok
  rintro ⟨nb', hv', kd', nm', na', b'⟩ cf ⟨hblo, hbhi, hleft, hright⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w3_dfsc_loop0_loop0.body at hbody
  have hdone : ∀ (_ : cf = ControlFlow.done (nb', hv', kd', nm', na', b')),
      (-1 : Int) ≤ b'.val ∧ b'.val + 1 ≤ (c : Int) ∧
      (∀ j < c, ∃ j' < c + 1, j' ≠ (b'.val + 1).toNat ∧
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) ∧
      (∀ j' < c + 1, j' ≠ (b'.val + 1).toNat → ∃ j < c,
        nb'.val[j']! = nb.val[j]! ∧ nm'.val[j']! = nm.val[j]! ∧
        kd'.val[j']! = kd.val[j]! ∧ na'.val[j']! = na.val[j]!) := by
    intro _
    refine ⟨hblo, hbhi, fun j hj => ?_, fun j' hj' hne => ?_⟩
    · by_cases hle : (j : Int) ≤ b'.val
      · exact ⟨j, by omega, by omega, hleft j hj hle⟩
      · exact ⟨j + 1, by omega, by omega, hright j hj (by omega)⟩
    · by_cases hlt : j' < (b'.val + 1).toNat
      · exact ⟨j', by omega, hleft j' (by omega) (by omega)⟩
      · exact ⟨j' - 1, by omega, by
          have := hright (j' - 1) (by omega) (by omega)
          rwa [show j' - 1 + 1 = j' by omega] at this⟩
  by_cases hge : b' >= 0#i32
  · simp only [hge, ite_true, lift, bind_ok] at hbody
    have hb0' : 0 ≤ b'.val := by scalar_tac
    have hbu_v : (IScalar.hcast UScalarTy.Usize b').val = b'.val.toNat := i32_hcast_usize_val b' hb0'
    obtain ⟨i1, _, hbody⟩ := bind_eq_ok hbody
    by_cases hgt : i1 > h
    · simp only [hgt, ite_true, lift, bind_ok] at hbody
      obtain ⟨i2, hi2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i3, hi3, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a, ha, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i5, hi5, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i6, hi6, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a3, ha3, hbody⟩ := bind_eq_ok hbody
      obtain ⟨i7, hi7, hbody⟩ := bind_eq_ok hbody
      obtain ⟨a4, ha4, hbody⟩ := bind_eq_ok hbody
      obtain ⟨b1, hb1, hbody⟩ := bind_eq_ok hbody
      first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
      have hi3v : i3.val = b'.val.toNat + 1 := by
        have hs : IScalar.hcast .Usize b' + 1#usize ⦃ r => r.val = (IScalar.hcast .Usize b').val + 1 ⦄ := by
          have : (IScalar.hcast .Usize b').val + 1 ≤ Usize.max := by
            rw [hbu_v]; scalar_tac
          step
          exact ‹_›
        rw [ok_of_spec hs hi3, hbu_v]
      have hb1v : b1.val = b'.val - 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : b' - 1#i32 ⦃ r => r.val = b'.val - 1 ⦄) hb1 :)
      have hget : ∀ {α} [Inhabited α] (arr : Array α 6#usize) (v : α),
          Array.index_usize arr (IScalar.hcast .Usize b') = ok v → v = arr.val[b'.val.toNat]! := by
        intro α _ arr v hv
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize arr (IScalar.hcast .Usize b')
            ⦃ r => r = arr.val[(IScalar.hcast .Usize b').val]'(by rw [hbu_v]; simp; omega) ⦄) hv,
          ← gb _ _ (by rw [hbu_v]; simp; omega), hbu_v]
      have hupd : ∀ {α} [Inhabited α] (arr arr' : Array α 6#usize) (v : α),
          Array.update arr i3 v = ok arr' →
          ∀ t, arr'.val[t]! = if t = b'.val.toNat + 1 then v else arr.val[t]! := by
        intro α _ arr arr' v hup t
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.update arr i3 v ⦃ r => r = arr.set i3 v ⦄) hup,
          Std.Array.set_val_eq, gsetv _ _ _ _ (by simp; omega), hi3v]
      have hi2e := hget nb' i2 hi2; have hi5e := hget nm' i5 hi5
      have hi6e := hget kd' i6 hi6; have hi7e := hget na' i7 hi7
      have hae := hupd nb' a i2 ha; have ha2e := hupd nm' a2 i5 ha2
      have ha3e := hupd kd' a3 i6 ha3; have ha4e := hupd na' a4 i7 ha4
      try dsimp only
      refine ⟨by omega, by omega, fun j hj hle => ?_, fun j hj hgt' => ?_⟩
      · rw [hae, ha2e, ha3e, ha4e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
        exact hleft j hj (by omega)
      · by_cases hjb : j = b'.val.toNat
        · subst hjb
          rw [hae, ha2e, ha3e, ha4e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, hi2e, hi5e, hi6e, hi7e]
          exact hleft b'.val.toNat (by omega) (by omega)
        · rw [hae, ha2e, ha3e, ha4e, if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
          exact hright j hj (by omega)
    · simp only [hgt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
      exact hdone rfl
  · simp only [hge, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    exact hdone rfl

/-! Value lemmas for successful scalar operations, proved once in an empty context. -/
private theorem iadd_ok {ty} {x y z : IScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := IScalar.add_equiv x y; rw [h] at this; exact this.2.1
private theorem isub_ok {ty} {x y z : IScalar ty} (h : x - y = ok z) : z.val = x.val - y.val := by
  have := IScalar.sub_equiv x y; rw [h] at this; exact this.2.1
private theorem imul_ok {ty} {x y z : IScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := IScalar.mul_equiv x y
  change IScalar.mul x y = ok z at h; rw [h] at this; exact this.2.2.1
private theorem uadd_ok {ty} {x y z : UScalar ty} (h : x + y = ok z) : z.val = x.val + y.val := by
  have := UScalar.add_equiv x y; rw [h] at this; exact this.2.1
private theorem umul_ok {ty} {x y z : UScalar ty} (h : x * y = ok z) : z.val = x.val * y.val := by
  have := UScalar.mul_equiv x y
  change UScalar.mul x y = ok z at h; rw [h] at this; exact this.2.1
private theorem i32_hcast_u64_val (x : Std.I32) (h0 : 0 ≤ x.val) :
    (IScalar.hcast UScalarTy.U64 x).val = x.val.toNat := by
  rw [IScalar.hcast_val_eq]
  norm_num [UScalarTy.numBits]
  rw [Int.emod_eq_of_lt h0 (by have := IScalar.hBounds x; simp [IScalarTy.numBits] at this; omega)]

private theorem u64_shl10_ok {x y : Std.U64} (h : x <<< u2rs.cfg.GWKMAX = ok y) :
    y.val = (x.val * 2 ^ 10) % 2 ^ 64 := by
  have hs : x <<< u2rs.cfg.GWKMAX ⦃ y => y.val = (x.val * 2 ^ 10) % 2 ^ 64 ⦄ := by
    unfold u2rs.cfg.GWKMAX
    step; simp [*, Nat.shiftLeft_eq, U64.size, U64.numBits]
  exact (ok_of_spec hs h :)

/-- The insertion of the new child `Y` at its sorted position (memo-miss arm of `w3_dfsc_loop0`). -/
private theorem w3_dfsc_insert
    (nb hv kd : Array Std.I32 6#usize) (nm na : Array Std.U32 6#usize) (h b2 : Std.I32)
    (cc : Std.Usize) (hcc : cc.val < 6)
    (hb2 : (UScalar.hcast IScalarTy.I32 cc) - 1#i32 = ok b2)
    {nb2 hv2 kd2 : Array Std.I32 6#usize} {nm2 na2 : Array Std.U32 6#usize} {b3 i23 : Std.I32}
    (hshift : u2rs.gw3.Search.w3_dfsc_loop0_loop0 nb hv kd nm na h b2 = ok (nb2, hv2, kd2, nm2, na2, b3))
    (hi23 : b3 + 1#i32 = ok i23)
    {a1' a5' : Array Std.I32 6#usize} {a4' a6' : Array Std.U32 6#usize} {r k : Std.I32} {m2 a2 : Std.U32}
    (ha1' : Array.update nb2 (IScalar.hcast .Usize i23) r = ok a1')
    (ha4' : Array.update nm2 (IScalar.hcast .Usize i23) m2 = ok a4')
    (ha5' : Array.update kd2 (IScalar.hcast .Usize i23) k = ok a5')
    (ha6' : Array.update na2 (IScalar.hcast .Usize i23) a2 = ok a6')
    (l1 : Nat) (Y : DfsState) (hq : r.val = (Y.q : Int)) (hm : m2.val = Y.mask)
    (hl : k.val = (Y.l1 : Int)) (hl2 : Y.l2 = l1) (ha : a2.val = Y.packA)
    (hu : Y.packA % 32 = Y.ax ∧ Y.packA / 32 % 32 = Y.ay ∧ Y.packA / 1024 % 32 = Y.az) :
    (∀ X, X ∈ childrenFrom a1' a4' a5' a6' l1 (cc.val + 1) 0 ↔
      X = Y ∨ X ∈ childrenFrom nb nm kd na l1 cc.val 0) ∧
    ((∀ j < cc.val,
        (nb.val[j]!).val = ((slotState nb nm kd na l1 j).q : Int) ∧
        (nm.val[j]!).val = (slotState nb nm kd na l1 j).mask ∧
        (kd.val[j]!).val = ((slotState nb nm kd na l1 j).l1 : Int) ∧
        (na.val[j]!).val = (slotState nb nm kd na l1 j).packA) →
     ∀ j < cc.val + 1,
        (a1'.val[j]!).val = ((slotState a1' a4' a5' a6' l1 j).q : Int) ∧
        (a4'.val[j]!).val = (slotState a1' a4' a5' a6' l1 j).mask ∧
        (a5'.val[j]!).val = ((slotState a1' a4' a5' a6' l1 j).l1 : Int) ∧
        (a6'.val[j]!).val = (slotState a1' a4' a5' a6' l1 j).packA) := by
  have hb2v : b2.val = (cc.val : Int) - 1 := by
    have hv := usize_hcast_i32_val cc (by omega)
    rw [isub_ok hb2, hv]; rfl
  obtain ⟨hb3lo, hb3hi, hsh_fwd, hsh_bwd⟩ :=
    w3_dfsc_loop0_loop0_spec nb hv kd nm na h b2 cc.val hcc hb2v hshift
  have hi23v : i23.val = b3.val + 1 := (iadd_ok hi23 :)
  have hbuv : (IScalar.hcast UScalarTy.Usize i23).val = (b3.val + 1).toNat := by
    rw [i32_hcast_usize_val i23 (by omega), hi23v]
  have hupd : ∀ {α} [Inhabited α] (arr arr' : Array α 6#usize) (v : α),
      Array.update arr (IScalar.hcast .Usize i23) v = ok arr' →
      ∀ t, arr'.val[t]! = if t = (b3.val + 1).toNat then v else arr.val[t]! := by
    intro α _ arr arr' v hup t
    rw [ok_of_spec (Aeneas.Std.Array.update_spec arr (IScalar.hcast .Usize i23) v (by rw [hbuv]; simp; omega)) hup,
      Std.Array.set_val_eq, gsetv _ _ _ _ (by rw [hbuv]; simp; omega), hbuv]
  have ha1e := hupd nb2 a1' r ha1'
  have ha4e := hupd nm2 a4' m2 ha4'
  have ha5e := hupd kd2 a5' k ha5'
  have ha6e := hupd na2 a6' a2 ha6'
  have hslot_new : slotState a1' a4' a5' a6' l1 (b3.val + 1).toNat = Y := by
    unfold slotState
    rw [ha1e, ha4e, ha5e, ha6e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl, ha]
    dsimp only
    rw [hu.1, hu.2.1, hu.2.2]
    obtain ⟨yq, ym, yl1, yl2, yax, yay, yaz⟩ := Y
    dsimp only at hq hm hl hl2 ⊢
    rw [DfsState.mk.injEq]
    exact ⟨by omega, hm, by omega, hl2.symm, rfl, rfl, rfl⟩
  have hslot_old : ∀ j j', j' ≠ (b3.val + 1).toNat → nb2.val[j']! = nb.val[j]! → nm2.val[j']! = nm.val[j]! →
      kd2.val[j']! = kd.val[j]! → na2.val[j']! = na.val[j]! →
      a1'.val[j']! = nb.val[j]! ∧ a4'.val[j']! = nm.val[j]! ∧ a5'.val[j']! = kd.val[j]! ∧
      a6'.val[j']! = na.val[j]! ∧ slotState a1' a4' a5' a6' l1 j' = slotState nb nm kd na l1 j := by
    intro j j' hne e1 e2 e3 e4
    have f1 : a1'.val[j']! = nb.val[j]! := by rw [ha1e, if_neg hne, e1]
    have f2 : a4'.val[j']! = nm.val[j]! := by rw [ha4e, if_neg hne, e2]
    have f3 : a5'.val[j']! = kd.val[j]! := by rw [ha5e, if_neg hne, e3]
    have f4 : a6'.val[j']! = na.val[j]! := by rw [ha6e, if_neg hne, e4]
    refine ⟨f1, f2, f3, f4, ?_⟩
    unfold slotState
    rw [f1, f2, f3, f4]
  constructor
  · intro X
    constructor
    · intro hX
      rw [mem_childrenFrom_iff] at hX
      obtain ⟨j', _, hj'lt, rfl⟩ := hX
      by_cases hjb : j' = (b3.val + 1).toNat
      · subst hjb; exact Or.inl hslot_new
      · obtain ⟨j, hjc, e1, e2, e3, e4⟩ := hsh_bwd j' (by omega) hjb
        right
        rw [(hslot_old j j' hjb e1 e2 e3 e4).2.2.2.2]
        exact mem_childrenFrom_iff.mpr ⟨j, by omega, hjc, rfl⟩
    · intro hX
      rw [mem_childrenFrom_iff]
      rcases hX with rfl | hX
      · exact ⟨(b3.val + 1).toNat, by omega, by omega, hslot_new.symm⟩
      · rw [mem_childrenFrom_iff] at hX
        obtain ⟨j, _, hjc, rfl⟩ := hX
        obtain ⟨j', hj'lt, hj'ne, e1, e2, e3, e4⟩ := hsh_fwd j hjc
        exact ⟨j', by omega, by omega, (hslot_old j j' hj'ne e1 e2 e3 e4).2.2.2.2.symm⟩
  · intro hSlots j' hj'
    by_cases hjb : j' = (b3.val + 1).toNat
    · subst hjb
      rw [hslot_new, ha1e, ha4e, ha5e, ha6e, if_pos rfl, if_pos rfl, if_pos rfl, if_pos rfl]
      exact ⟨hq, hm, hl, ha⟩
    · obtain ⟨j, hjc, e1, e2, e3, e4⟩ := hsh_bwd j' (by omega) hjb
      obtain ⟨f1, f2, f3, f4, heq⟩ := hslot_old j j' hjb e1 e2 e3 e4
      rw [heq, f1, f2, f3, f4]
      exact hSlots j hjc

set_option maxHeartbeats 4000000 in
/-- Full specification of the direction-scanning loop `w3_dfsc_loop0` at valid node `P`. -/
theorem w3_dfsc_loop0_spec (env : DfsEnv) (hCle : CleSpec) (B : List DfsState)
    (s : Srch) (P : DfsState) (q l1 l2 : Std.I32) (mask a : Std.U32) (d : Std.Usize)
    (hE : EnvMatch env s) (hM : MemoInv env (P :: B) s) (hV : ValidNode env P)
    (hPq : q.val = (P.q : Int)) (hPm : mask.val = P.mask) (hPd : d.val = P.depth)
    (hPl1 : l1.val = (P.l1 : Int)) (hPl2 : l2.val = (P.l2 : Int)) (hPa : a.val = P.packA)
    {s1 : Srch} {nb1 kd1 : Array Std.I32 6#usize} {nm1 na1 : Array Std.U32 6#usize}
    {c : Std.Usize} {found : Bool}
    (hok : u2rs.gw3.Search.w3_dfsc_loop0 s q mask d l1 l2 a
      (Array.repeat 6#usize 0#i32) (Array.repeat 6#usize 0#i32) (Array.repeat 6#usize 0#i32)
      (Array.repeat 6#usize 0#u32) (Array.repeat 6#usize 0#u32) 0#usize 0#i32 false =
      ok (s1, nb1, kd1, nm1, na1, c, found)) :
    (DfsFrame s s1 ∧ s1.gw.w_dead1 = s.gw.w_dead1) ∧ c.val ≤ 6 ∧
    (found = false →
      let C := childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0
      ¬ dfsClose env P ∧
      MemoInv env (C ++ P :: B) s1 ∧
      ((∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 ∧ ChildOf env P Y) ∧
        C.toFinset.card = c.val) ∧
      (∀ j < c.val,
        (nb1.val[j]!).val = ((slotState nb1 nm1 kd1 na1 P.l1 j).q : Int) ∧
        (nm1.val[j]!).val = (slotState nb1 nm1 kd1 na1 P.l1 j).mask ∧
        (kd1.val[j]!).val = ((slotState nb1 nm1 kd1 na1 P.l1 j).l1 : Int) ∧
        (na1.val[j]!).val = (slotState nb1 nm1 kd1 na1 P.l1 j).packA) ∧
      (∀ Y, dfsStep env P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
        WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))) := by
  unfold u2rs.gw3.Search.w3_dfsc_loop0 at hok
  have hPax32 : P.ax ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  have hPay32 : P.ay ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  have hPaz32 : P.az ≤ 31 := by have := hV.hdepth; have := env.hwr_le; unfold DfsState.depth at *; omega
  refine loop_ok_inv
    _
    (fun p =>
      let sc := p.1; let nb' := p.2.1; let kd' := p.2.2.2.1; let nm' := p.2.2.2.2.1
      let na' := p.2.2.2.2.2.1; let cc := p.2.2.2.2.2.2.1; let k := p.2.2.2.2.2.2.2.1
      let fnd := p.2.2.2.2.2.2.2.2
      0 ≤ k.val ∧ k.val ≤ 6 ∧ cc.val ≤ k.val.toNat ∧ (DfsFrame s sc ∧ sc.gw.w_dead1 = s.gw.w_dead1) ∧
      (fnd = false →
        let C := childrenFrom nb' nm' kd' na' P.l1 cc.val 0
        (∀ dir < k.val.toNat, ¬ (dir ≠ P.l1 ^^^ 1 ∧ dir ≠ P.l2 ^^^ 1 ∧
          (P.q : Int) + stepDelta dir = (env.tl : Int) ∧ P.mask = env.w_full ∧
          ¬ ((0 ≤ env.w3_t0 ∧ ((dir : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
             (0 ≤ env.w3_t1 ∧ (dir : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) ∧
        MemoInv env (C ++ P :: B) sc ∧
        ((∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 ∧ ChildOf env P Y ∧
            Y.l1 < k.val.toNat) ∧ C.toFinset.card = cc.val) ∧
        (∀ j < cc.val,
          (nb'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).q : Int) ∧
          (nm'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).mask ∧
          (kd'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).l1 : Int) ∧
          (na'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).packA) ∧
        (∀ dir < k.val.toNat, ∀ Y, dfsStepDir env P Y dir →
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))))
    (fun r =>
      (DfsFrame s r.1 ∧ r.1.gw.w_dead1 = s.gw.w_dead1) ∧ r.2.2.2.2.2.1.val ≤ 6 ∧
      (r.2.2.2.2.2.2 = false →
        let C := childrenFrom r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 r.2.2.2.2.2.1.val 0
        ¬ dfsClose env P ∧
        MemoInv env (C ++ P :: B) r.1 ∧
        ((∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 ∧ ChildOf env P Y) ∧
            C.toFinset.card = r.2.2.2.2.2.1.val) ∧
        (∀ j < r.2.2.2.2.2.1.val,
          (r.2.1.val[j]!).val = ((slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).q : Int) ∧
          (r.2.2.2.1.val[j]!).val = (slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).mask ∧
          (r.2.2.1.val[j]!).val = ((slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).l1 : Int) ∧
          (r.2.2.2.2.1.val[j]!).val = (slotState r.2.1 r.2.2.2.1 r.2.2.1 r.2.2.2.2.1 P.l1 j).packA) ∧
        (∀ Y, dfsStep env P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
          WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))))
    ?_ (s, Array.repeat 6#usize 0#i32, Array.repeat 6#usize 0#i32, Array.repeat 6#usize 0#i32,
        Array.repeat 6#usize 0#u32, Array.repeat 6#usize 0#u32, 0#usize, 0#i32, false)
    (s1, nb1, kd1, nm1, na1, c, found)
    ⟨by show (0 : Int) ≤ 0; omega, by show (0 : Int) ≤ 6; omega, Nat.le_refl 0, ⟨DfsFrame.refl s, rfl⟩, fun _ =>
      ⟨fun _ h => by simp at h, by simpa [childrenFrom_nil] using hM,
       ⟨fun _ h => by simp [childrenFrom_nil] at h, by simp [childrenFrom_nil]⟩, fun _ h => by simp at h, fun _ h => by simp at h⟩⟩ hok
  rintro ⟨sc, nb', hv', kd', nm', na', cc, k, fnd⟩ cf ⟨hk0, hk6, hccle, hF, hinv⟩ hbody
  try dsimp only at *
  unfold u2rs.gw3.Search.w3_dfsc_loop0.body at hbody
  by_cases hklt : k < 6#i32
  · simp only [hklt, ite_true] at hbody
    have hk_lt : k.val < 6 := by scalar_tac
    cases fnd with
    | true =>
      okinj hbody
      exact ⟨hF, by show cc.val ≤ 6; omega, fun h => by cases h⟩
    | false =>
      try simp only [Bool.false_eq_true, ite_false, lift, bind_ok] at hbody
      obtain ⟨hncl, hMc, hCv, hSlots, hSteps⟩ := hinv rfl
      have hEc := hE.of_frame hF.1
      have hl1_x : (l1 ^^^ 1#i32).val = ((P.l1 ^^^ 1 : Nat) : Int) := by
        rw [i32_xor_one_val l1 (by omega) (by rcases hV.hl1 with h | ⟨_, h⟩ <;> omega),
          show l1.val.toNat = P.l1 by omega]
      have hl2_x : (l2 ^^^ 1#i32).val = ((P.l2 ^^^ 1 : Nat) : Int) := by
        rw [i32_xor_one_val l2 (by omega) (by rcases hV.hl2 with h | h <;> omega),
          show l2.val.toNat = P.l2 by omega]
      have hskip : ∀ (sc' : Srch) (k1 : Std.I32),
          (DfsFrame sc sc' ∧ sc'.gw.w_dead1 = sc.gw.w_dead1) → MemoInv env (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc' →
          k1.val = k.val + 1 →
          (¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
            (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧
            ¬ ((0 ≤ env.w3_t0 ∧ ((k.val.toNat : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                  (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
               (0 ≤ env.w3_t1 ∧ (k.val.toNat : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) →
          (∀ Y, dfsStepDir env P Y k.val.toNat →
            ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
              WalkAbs.Hit (dfsSys env) (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) (Y :: L)) →
          0 ≤ k1.val ∧ k1.val ≤ 6 ∧ cc.val ≤ k1.val.toNat ∧ (DfsFrame s sc' ∧ sc'.gw.w_dead1 = s.gw.w_dead1) ∧
          (false = false →
            let C := childrenFrom nb' nm' kd' na' P.l1 cc.val 0
            (∀ dir < k1.val.toNat, ¬ (dir ≠ P.l1 ^^^ 1 ∧ dir ≠ P.l2 ^^^ 1 ∧
              (P.q : Int) + stepDelta dir = (env.tl : Int) ∧ P.mask = env.w_full ∧
              ¬ ((0 ≤ env.w3_t0 ∧ ((dir : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                    (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
                 (0 ≤ env.w3_t1 ∧ (dir : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int))))) ∧
            MemoInv env (C ++ P :: B) sc' ∧
            ((∀ Y ∈ C, ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 ∧ ChildOf env P Y ∧
                Y.l1 < k1.val.toNat) ∧ C.toFinset.card = cc.val) ∧
            (∀ j < cc.val,
              (nb'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).q : Int) ∧
              (nm'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).mask ∧
              (kd'.val[j]!).val = ((slotState nb' nm' kd' na' P.l1 j).l1 : Int) ∧
              (na'.val[j]!).val = (slotState nb' nm' kd' na' P.l1 j).packA) ∧
            (∀ dir < k1.val.toNat, ∀ Y, dfsStepDir env P Y dir →
              ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (C ++ P :: B) (Y :: L))) := by
        intro sc' k1 hF' hM' hk1v hncl_k hst_k
        try dsimp only
        refine ⟨by omega, by omega, by omega, ⟨hF.1.trans hF'.1, hF'.2.trans hF.2⟩, fun _ => ⟨fun dir hdir => ?_, hM',
          ⟨fun Y hY => ?_, hCv.2⟩, hSlots, fun dir hdir => ?_⟩⟩
        · by_cases hd : dir = k.val.toNat
          · subst hd; exact hncl_k
          · exact hncl dir (by omega)
        · obtain ⟨a, b, c', d', e⟩ := hCv.1 Y hY
          exact ⟨a, b, c', d', by omega⟩
        · by_cases hd : dir = k.val.toNat
          · subst hd; exact hst_k
          · exact hSteps dir (by omega)
      by_cases hne1 : k != l1 ^^^ 1#i32
      · simp only [hne1, ite_true] at hbody
        have hk_ne1 : k.val.toNat ≠ P.l1 ^^^ 1 := by
          intro heq; apply bne_iff_ne.mp hne1; apply IScalar.eq_of_val_eq; rw [hl1_x]; omega
        by_cases hne2 : k != l2 ^^^ 1#i32
        · simp only [hne2, ite_true] at hbody
          have hk_ne2 : k.val.toNat ≠ P.l2 ^^^ 1 := by
            intro heq; apply bne_iff_ne.mp hne2; apply IScalar.eq_of_val_eq; rw [hl2_x]; omega
          obtain ⟨dv, hdv, hbody⟩ := bind_eq_ok hbody
          obtain ⟨r, hr_eq, hbody⟩ := bind_eq_ok hbody
          have hku : (IScalar.hcast UScalarTy.Usize k).val = k.val.toNat := i32_hcast_usize_val k hk0
          have hdv_v : dv.val = stepDelta k.val.toNat := by
            rw [ok_of_spec (Aeneas.Std.Array.index_usize_spec u2rs.cfg.DELTA (IScalar.hcast .Usize k) (by rw [hku]; simp; omega)) hdv,
              ← gb _ _ (by rw [hku]; simp; omega), hku]
            exact cfg_DELTA_val k.val.toNat (by omega)
          have hnb := env.hnb_in_range P.q hV.hq hV.hq_ok k.val.toNat (by omega)
          have hrv : r.val = (P.q : Int) + stepDelta k.val.toNat := by
            rw [iadd_ok hr_eq, hPq, hdv_v]
          have hr_rng : 0 ≤ r.val ∧ r.val < 131072 := by rw [hrv]; exact hnb
          by_cases htl_eq : r = sc.tl
          · simp only [htl_eq, ite_true] at hbody
            obtain ⟨⟨c1, a1, i4, fnd1⟩, hcl, hbody⟩ := bind_eq_ok hbody
            have hc1 : c1 = sc.c := by
              have h := hcl
              simp only [lift, bind_ok, hEc.hselfc, Bool.false_eq_true, ite_false] at h
              repeat' first
                | (obtain ⟨_, _, h⟩ := bind_eq_ok h)
                | split at h
              all_goals first
                | (replace h := Aeneas.Std.Result.ok_injective h; exact (congrArg Prod.fst h).symm)
                | (simp at h; done)
            subst hc1
            obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
            first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
            have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
            have hF_tl : DfsFrame sc { sc with c := sc.c, gw := { sc.gw with wpc := a1, w_fl := i4 } } :=
              DfsFrame.other rfl
            cases fnd1 with
            | true => exact ⟨by show 0 ≤ k1.val; omega, by show k1.val ≤ 6; omega, by show cc.val ≤ k1.val.toNat; omega, ⟨hF.1.trans hF_tl, hF.2⟩, fun h => by cases h⟩
            | false =>
              have hno_step_k : ∀ Y, dfsStepDir env P Y k.val.toNat → False := by
                intro Y hst
                have hreq : Y.q = env.tl := by
                  have h1 := hst.2.2.2.2.2.1
                  have h2 : r.val = (env.tl : Int) := by rw [htl_eq, hEc.htl]
                  omega
                exact hst.2.2.2.2.2.2.1 hreq
              have hncl_k : ¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
                  (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧
                  ¬ ((0 ≤ env.w3_t0 ∧ ((k.val.toNat : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                        (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
                     (0 ≤ env.w3_t1 ∧ (k.val.toNat : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int)))) := by
                rintro ⟨_, _, _, hm_eq, hnblk⟩
                have hmf : mask = sc.gw.w_full := UScalar.eq_of_val_eq (by rw [hPm, hEc.hfull, hm_eq])
                simp only [hmf, ite_true] at hcl
                obtain ⟨blk, hblk, hcl⟩ := bind_eq_ok hcl
                cases blk with
                | false =>
                  simp only [Bool.false_eq_true, ite_false, hEc.hselfc, lift, bind_ok] at hcl
                  obtain ⟨⟨_, _, _⟩, htup, hcl⟩ := bind_eq_ok hcl
                  obtain ⟨_, _, htup⟩ := bind_eq_ok htup
                  obtain ⟨_, _, htup⟩ := bind_eq_ok htup
                  obtain ⟨_, _, htup⟩ := bind_eq_ok htup
                  simp only [ok.injEq, Prod.mk.injEq] at htup
                  obtain ⟨_, _, rfl⟩ := htup
                  replace hcl := Aeneas.Std.Result.ok_injective hcl
                  simp only [Prod.mk.injEq] at hcl
                  exact absurd hcl.2.2.2 (by decide)
                | true =>
                  apply hnblk
                  by_cases ht0 : sc.gw.w3_t0 >= 0#i32
                  · simp only [ht0, ite_true, lift, bind_ok] at hblk
                    have ht0_0 : 0 ≤ env.w3_t0 := by rw [← hEc.ht0]; scalar_tac
                    have ht0_x : (sc.gw.w3_t0 ^^^ 1#i32).val = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) := by
                      rw [i32_xor_one_val sc.gw.w3_t0 (by rw [hEc.ht0]; exact ht0_0)
                        (by rw [hEc.ht0]; have := hEc.ht0_rng; omega), hEc.ht0]
                    by_cases hkt0 : k = sc.gw.w3_t0 ^^^ 1#i32
                    · left; refine ⟨ht0_0, Or.inl ?_⟩
                      have := congrArg IScalar.val hkt0; rw [ht0_x] at this; omega
                    · simp only [hkt0, ite_false] at hblk
                      by_cases hl1t0 : l1 = sc.gw.w3_t0 ^^^ 1#i32
                      · left; refine ⟨ht0_0, Or.inr ?_⟩
                        have := congrArg IScalar.val hl1t0; rw [hPl1, ht0_x] at this; exact this
                      · simp only [hl1t0, ite_false] at hblk
                        by_cases ht1 : sc.gw.w3_t1 >= 0#i32
                        · simp only [ht1, ite_true, lift, bind_ok, ok.injEq] at hblk
                          have ht1_0 : 0 ≤ env.w3_t1 := by rw [← hEc.ht1]; scalar_tac
                          have ht1_x : (sc.gw.w3_t1 ^^^ 1#i32).val = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int) := by
                            rw [i32_xor_one_val sc.gw.w3_t1 (by rw [hEc.ht1]; exact ht1_0)
                              (by rw [hEc.ht1]; have := hEc.ht1_rng; omega), hEc.ht1]
                          have hkt1 : k = sc.gw.w3_t1 ^^^ 1#i32 := of_decide_eq_true hblk
                          right; refine ⟨ht1_0, ?_⟩
                          have := congrArg IScalar.val hkt1; rw [ht1_x] at this; omega
                        · simp only [ht1, Bool.false_eq_true, ite_false, ok.injEq] at hblk
                  · simp only [ht0, ite_false] at hblk
                    by_cases ht1 : sc.gw.w3_t1 >= 0#i32
                    · simp only [ht1, ite_true, lift, bind_ok, ok.injEq] at hblk
                      have ht1_0 : 0 ≤ env.w3_t1 := by rw [← hEc.ht1]; scalar_tac
                      have ht1_x : (sc.gw.w3_t1 ^^^ 1#i32).val = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int) := by
                        rw [i32_xor_one_val sc.gw.w3_t1 (by rw [hEc.ht1]; exact ht1_0)
                          (by rw [hEc.ht1]; have := hEc.ht1_rng; omega), hEc.ht1]
                      have hkt1 : k = sc.gw.w3_t1 ^^^ 1#i32 := of_decide_eq_true hblk
                      right; refine ⟨ht1_0, ?_⟩
                      have := congrArg IScalar.val hkt1; rw [ht1_x] at this; omega
                    · simp only [ht1, Bool.false_eq_true, ite_false, ok.injEq] at hblk
              exact hskip _ k1 ⟨hF_tl, rfl⟩ hMc hk1v hncl_k (fun Y hst => (hno_step_k Y hst).elim)
          · simp only [htl_eq, ite_false] at hbody
            have hr_ne_tl : (P.q : Int) + stepDelta k.val.toNat ≠ (env.tl : Int) := fun he =>
              htl_eq (IScalar.eq_of_val_eq (by rw [hrv, hEc.htl, he]))
            have hncl_k : ¬ (k.val.toNat ≠ P.l1 ^^^ 1 ∧ k.val.toNat ≠ P.l2 ^^^ 1 ∧
                (P.q : Int) + stepDelta k.val.toNat = (env.tl : Int) ∧ P.mask = env.w_full ∧
                ¬ ((0 ≤ env.w3_t0 ∧ ((k.val.toNat : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int) ∨
                      (P.l1 : Int) = ((env.w3_t0.toNat ^^^ 1 : Nat) : Int))) ∨
                   (0 ≤ env.w3_t1 ∧ (k.val.toNat : Int) = ((env.w3_t1.toNat ^^^ 1 : Nat) : Int)))) :=
              fun ⟨_, _, he, _⟩ => hr_ne_tl he
            obtain ⟨ci, hci, hbody⟩ := bind_eq_ok hbody
            try simp only [lift, bind_ok] at hbody
            have hru_v : (IScalar.hcast UScalarTy.Usize r).val = r.val.toNat := i32_hcast_usize_val r hr_rng.1
            have hci_val : ci.val = env.cinf r.val.toNat := by
              have hcl := hEc.hcinf_len
              have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U8) sc.cinf
                  (IScalar.hcast .Usize r) ⦃ y => y = sc.cinf.val[(IScalar.hcast .Usize r).val]'(by omega) ⦄ := by
                step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals omega
              rw [ok_of_spec hs hci, ← gb _ _ (by omega), hru_v, hEc.hcinf_eq r.val.toNat (by omega)]
            by_cases hfr : (ci &&& 128#u8) = 0#u8
            · simp only [hfr, ite_true] at hbody
              have hci_fr : (env.cinf r.val.toNat &&& 128) = 0 := by
                rw [← hci_val, ← u8_and_128_eq_zero_iff]; exact hfr
              obtain ⟨cb, hcb, hbody⟩ := bind_eq_ok hbody
              try simp only [lift, bind_ok] at hbody
              have hcb_val : cb.val = env.cov r.val.toNat := by
                have hcl := hEc.hcobl_len
                have hs : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Std.U16) sc.cobl
                    (IScalar.hcast .Usize r) ⦃ y => y = sc.cobl.val[(IScalar.hcast .Usize r).val]'(by omega) ⦄ := by
                  step; all_goals (try simp only [alloc.vec.Vec.length]); all_goals omega
                rw [ok_of_spec hs hcb, ← gb _ _ (by omega), hru_v, hEc.hcobl_eq r.val.toNat (by omega)]
              have hcov_lt : env.cov r.val.toNat < 1024 := env.hcov_lt r.val.toNat (by omega)
              let m2_u : Std.U32 := mask ||| UScalar.cast .U32 cb
              have hm2_v : m2_u.val = P.mask ||| env.cov r.val.toNat := by
                change (mask ||| UScalar.cast .U32 cb).bv.toNat = _
                rw [UScalar.bv_or, BitVec.toNat_or]
                change mask.val ||| (UScalar.cast .U32 cb).val = _
                have hc : (UScalar.cast UScalarTy.U32 cb).val = cb.val := by
                  rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
                  exact Nat.mod_eq_of_lt (by have := cb.hBounds; simp [UScalarTy.numBits] at this; omega)
                rw [hc, hPm, hcb_val]
              have hm2_lt64 : m2_u.val < 1024 := by
                rw [hm2_v]; exact Nat.or_lt_two_pow (n := 10) hV.hmask hcov_lt
              obtain ⟨⟨h, sc1⟩, hhc_call, hbody⟩ := bind_eq_ok hbody
              obtain ⟨i8, hi8, hbody⟩ := bind_eq_ok hbody
              obtain ⟨i9, hi9, hbody⟩ := bind_eq_ok hbody
              obtain ⟨hF_hc, hh_nn, hhc_imp⟩ := hEc.hhc sc r m2_u h sc1 (DfsFrame.refl sc) hr_rng.1 hr_rng.2 hm2_lt64 hhc_call
              have hD_hc := w_hc_dead1 _ _ _ _ _ hhc_call
              have hMc1 : MemoInv env (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc1 := by
                have hgct := w_hc_gct _ _ _ _ _ hhc_call
                have hep_eq : sc1.gw.gh_ep = sc.gw.gh_ep := by rw [hF_hc.1]
                unfold MemoInv; rw [hgct, hep_eq]; exact hMc
              have hdi8 : i8.val = (P.depth : Int) + 1 := by
                have hd_v : (UScalar.hcast IScalarTy.I32 d).val = (P.depth : Int) := by
                  rw [usize_hcast_i32_val d (by have := hV.hdepth; have := env.hwr_le; omega), hPd]
                rw [iadd_ok hi8, hd_v]; rfl
              have hi9v : i9.val = (P.depth : Int) + 1 + h.val := by
                by_cases hb : IScalar.inBounds .I32 (i8.val + h.val)
                · obtain ⟨w, hw, hwv⟩ := StdSpecs.tryMk_ok hb
                  have : i8 + h = ok w := hw; rw [this] at hi9; replace hi9 := Aeneas.Std.Result.ok_injective hi9; subst hi9; rw [hwv, hdi8]
                · have : i8 + h = fail .integerOverflow := StdSpecs.tryMk_overflow hb; rw [this] at hi9; simp at hi9
              by_cases hH_ok : i9 <= sc1.gw.w_r
              · have hsc1c : sc1.c.selfc = false := by rw [hF_hc.1]; exact hEc.hselfc
                simp only [hH_ok, ite_true, hsc1c, Bool.false_eq_true, ite_false] at hbody
                have hd1_le : P.depth + 1 ≤ env.w_r := by
                  have h1 : i9.val ≤ sc1.gw.w_r.val := by scalar_tac
                  rw [hF_hc.1] at h1; rw [hEc.hwr] at h1; omega
                obtain ⟨i10, hi10, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i11, hi11, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i12, hi12, hbody⟩ := bind_eq_ok hbody
                obtain ⟨a2, ha2, hbody⟩ := bind_eq_ok hbody
                obtain ⟨i14, hi14, hbody⟩ := bind_eq_ok hbody
                obtain ⟨bwc, hbwc, hbody⟩ := bind_eq_ok hbody
                have hk_axis : i12.val = (if k.val.toNat / 2 = 0 then 1 else if k.val.toNat / 2 = 1 then 32 else 1024) := by
                  rcases (show k.val = 0 ∨ k.val = 1 ∨ k.val = 2 ∨ k.val = 3 ∨ k.val = 4 ∨ k.val = 5 by omega) with
                    h' | h' | h' | h' | h' | h'
                  · have hkl : k = 0#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                  · have hkl : k = 1#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                  · have hkl : k = 2#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                  · have hkl : k = 3#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                  · have hkl : k = 4#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                  · have hkl : k = 5#i32 := IScalar.eq_of_val_eq h'; subst hkl; replace hi10 : ok _ = ok i10 := hi10; replace hi10 := Aeneas.Std.Result.ok_injective hi10; subst hi10; replace hi11 : ok _ = ok i11 := hi11; replace hi11 := Aeneas.Std.Result.ok_injective hi11; subst hi11; replace hi12 : ok _ = ok i12 := hi12; replace hi12 := Aeneas.Std.Result.ok_injective hi12; subst hi12; decide
                let Y : DfsState :=
                  { q := r.val.toNat, mask := m2_u.val, l1 := k.val.toNat, l2 := P.l1,
                    ax := P.ax + if k.val.toNat / 2 = 0 then 1 else 0,
                    ay := P.ay + if k.val.toNat / 2 = 1 then 1 else 0,
                    az := P.az + if k.val.toNat / 2 = 2 then 1 else 0 }
                have hY_d : Y.depth = P.depth + 1 := by
                  dsimp [Y, DfsState.depth]
                  rcases (show k.val.toNat / 2 = 0 ∨ k.val.toNat / 2 = 1 ∨ k.val.toNat / 2 = 2 by omega) with h' | h' | h' <;>
                    simp [h'] <;> omega
                have hY_ax_lt : Y.ax < 32 ∧ Y.ay < 32 ∧ Y.az < 32 := by
                  have := env.hwr_le; dsimp only [Y, DfsState.depth] at hY_d hd1_le ⊢; omega
                have ha2_v : a2.val = Y.packA := by
                  rw [uadd_ok ha2, hPa, hk_axis]
                  dsimp only [Y, DfsState.packA]
                  rcases (show k.val.toNat / 2 = 0 ∨ k.val.toNat / 2 = 1 ∨ k.val.toNat / 2 = 2 by omega) with h' | h' | h' <;>
                    simp [h'] <;> omega
                have hY_valid : ValidChild env.l1_root Y :=
                  { hq := (by show r.val.toNat < 131072; omega), hmask := hm2_lt64
                    hl1 := (by show k.val.toNat < 6; omega)
                    hl2 := by rcases hV.hl1 with h' | ⟨_, h'⟩; exact Or.inl h'; exact Or.inr h'
                    hax := hY_ax_lt.1, hay := hY_ax_lt.2.1, haz := hY_ax_lt.2.2
                    hdepth_pos := by omega
                    hl2_depth1 := fun h7 => by
                      dsimp [Y] at h7
                      rcases hV.hl1 with h' | ⟨hd0, _⟩
                      · omega
                      · exact ⟨by omega, by rw [← hV.hroot_l1 hd0]; exact h7⟩
                    hl2_of_depth1 := fun hd1 => by
                      have hd0 : P.depth = 0 := by omega
                      exact hV.hroot_l1 hd0 }
                have hY_node : ValidNode env Y :=
                  { hq := (by show r.val.toNat < 131072; omega), hq_ok := Or.inr hci_fr, hmask := hm2_lt64
                    hdepth := (by rw [hY_d]; omega), hl1 := Or.inl (by show k.val.toNat < 6; omega)
                    hl2 := hY_valid.hl2, hroot_l1 := fun hd0 => by omega }
                have hY_unique : ∀ Y', dfsStepDir env P Y' k.val.toNat → Y' = Y := by
                  intro Y' hst
                  obtain ⟨yq, ym, yl1, yl2, yax, yay, yaz⟩ := Y'
                  dsimp only [dfsStepDir] at hst
                  have hq' : yq = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                  have hm' : ym = m2_u.val := by rw [hst.2.2.2.2.2.2.2.2.1, hm2_v, hq']
                  simp only [Y, DfsState.mk.injEq]
                  exact ⟨hq', hm', hst.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.1,
                    hst.2.2.2.2.2.2.2.2.2.2.2.1, hst.2.2.2.2.2.2.2.2.2.2.2.2.1,
                    hst.2.2.2.2.2.2.2.2.2.2.2.2.2.1⟩
                have hwc_iff := hEc.hwc sc1 r m2_u a2 i14 bwc hF_hc hr_rng.1 hr_rng.2 hm2_lt64 hbwc
                have hYu := packA_unpack hY_valid.hax hY_valid.hay hY_valid.haz
                rw [ha2_v, hYu.1, hYu.2.1, hYu.2.2] at hwc_iff
                cases bwc with
                | false =>
                  try simp only [Bool.false_eq_true, ite_false] at hbody
                  obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                  first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
                  have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
                  exact hskip sc1 k1 ⟨hF_hc, hD_hc⟩ hMc1 hk1v hncl_k (fun Y' hst => by
                    have := hY_unique Y' hst; subst this
                    have hT : false = true := hwc_iff hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2
                    cases hT)
                | true =>
                  try simp only [ite_true] at hbody
                  obtain ⟨l11, hl11, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i15, hi15, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨lk, hlk, hbody⟩ := bind_eq_ok hbody
                  try simp only [lift, bind_ok] at hbody
                  obtain ⟨i17, hi17, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i19, hi19, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i20, hi20, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨i21, hi21, hbody⟩ := bind_eq_ok hbody
                  obtain ⟨⟨bmemo, sc2⟩, hmemo, hbody⟩ := bind_eq_ok hbody
                  have hl11v : l11.val = (if P.l1 < 6 then (P.l1 : Int) else 0) := by
                    by_cases hl6 : l1 < 6#i32
                    · simp only [hl6, ite_true, ok.injEq] at hl11; subst hl11
                      have : P.l1 < 6 := by have : l1.val < 6 := (by scalar_tac); omega
                      rw [if_pos this, hPl1]
                    · simp only [hl6, Bool.false_eq_true, ite_false, ok.injEq] at hl11; subst hl11
                      have : ¬ (P.l1 < 6) := by have : 6 ≤ l1.val := (by scalar_tac); omega
                      rw [if_neg this]; rfl
                  have hlkv : lk.val = ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat : Int) := by
                    have hb : 0 ≤ l11.val ∧ l11.val < 6 := by rw [hl11v]; split <;> omega
                    have hi15v : i15.val = l11.val * 6 :=
                      (imul_ok hi15 :)
                    have hlk' : lk.val = i15.val + k.val :=
                      (iadd_ok hlk :)
                    rw [hlk', hi15v, hl11v]; split <;> omega
                  have hkey_v : (i21 ||| UScalar.cast .U64 m2_u).val = Y.memoKey := by
                    have hi16v : (IScalar.hcast UScalarTy.U64 r).val = r.val.toNat := i32_hcast_u64_val r hr_rng.1
                    have hi17v : i17.val = r.val.toNat * 37 := by
                      rw [umul_ok hi17, hi16v]; rfl
                    have hi18v : (IScalar.hcast UScalarTy.U64 lk).val = (if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat := by
                      rw [i32_hcast_u64_val lk (by rw [hlkv]; omega), hlkv]; omega
                    have hi19v : i19.val = r.val.toNat * 37 + ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat) := by
                      rw [uadd_ok hi19, hi17v, hi18v]
                    have hi20v : i20.val = r.val.toNat * 37 + ((if P.l1 < 6 then P.l1 else 0) * 6 + k.val.toNat) + 1 := by
                      rw [uadd_ok hi20, hi19v]; rfl
                    have hm64 : (UScalar.cast UScalarTy.U64 m2_u).val = m2_u.val := by
                      rw [UScalar.cast_val_eq]; simp only [UScalarTy.numBits]
                      exact Nat.mod_eq_of_lt (by omega)
                    have hi21v : i21.val = i20.val * 1024 := by
                      have h' := u64_shl10_ok hi21
                      have hlt64 : i20.val * 1024 < 2 ^ 64 := by
                        have hl6 : (if P.l1 < 6 then P.l1 else 0) < 6 := by
                          split
                          · assumption
                          · decide
                        rw [hi20v]; generalize (if P.l1 < 6 then P.l1 else 0) = z at hl6 ⊢
                        clear * - hl6 hr_rng hk0 hk_lt; omega
                      rw [show (2 ^ 10 : Nat) = 1024 by norm_num, Nat.mod_eq_of_lt hlt64] at h'
                      exact h'
                    show (i21 ||| UScalar.cast .U64 m2_u).bv.toNat = Y.memoKey
                    rw [UScalar.bv_or, BitVec.toNat_or]
                    show i21.val ||| (UScalar.cast .U64 m2_u).val = Y.memoKey
                    have hor_add : i21.val ||| m2_u.val = i21.val + m2_u.val := by
                      rw [hi21v, Nat.mul_comm]
                      exact (Nat.two_pow_add_eq_or_of_lt (i := 10) hm2_lt64 i20.val).symm
                    rw [hm64, hor_add, hi21v, hi20v]; rfl
                  obtain ⟨hsc2_eq, hmemo_f, hmemo_t⟩ := w3c_memo_spec env hCle
                    (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B) sc1 (i21 ||| UScalar.cast .U64 m2_u) a2 Y
                    hY_valid hkey_v ha2_v hMc1 hmemo
                  have hF_m : DfsFrame sc1 sc2 := DfsFrame.other (by
                    unfold OtherEq; rw [hsc2_eq])
                  have hD_m : sc2.gw.w_dead1 = sc.gw.w_dead1 := by
                    rw [hsc2_eq]; exact hD_hc
                  cases bmemo with
                  | false =>
                    try simp only [Bool.false_eq_true, ite_false] at hbody
                    obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
                    have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
                    obtain ⟨hsc2_same, hY_hit⟩ := hmemo_f rfl
                    exact hskip sc2 k1 ⟨hF_hc.trans hF_m, hD_m⟩ (by rw [hsc2_same]; exact hMc1) hk1v hncl_k
                      (fun Y' hst => by rw [hY_unique Y' hst]; exact hY_hit)
                  | true =>
                    try simp only [ite_true, lift, bind_ok] at hbody
                    obtain ⟨b2, hb2, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨⟨nb2, hv2, kd2, nm2, na2, b3⟩, hshift, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨i23, hi23, hbody⟩ := bind_eq_ok hbody
                    try simp only [lift, bind_ok] at hbody
                    obtain ⟨a1', ha1', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨_, _, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a4', ha4', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a5', ha5', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨a6', ha6', hbody⟩ := bind_eq_ok hbody
                    obtain ⟨c1, hc1, hbody⟩ := bind_eq_ok hbody
                    obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                    first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
                    have hc1v : c1.val = cc.val + 1 := (uadd_ok hc1 :)
                    have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
                    obtain ⟨hmem, hSlots'⟩ := w3_dfsc_insert nb' hv' kd' nm' na' h b2 cc
                      (by clear * - hccle hk0 hk_lt; omega)
                      hb2 hshift hi23 ha1' ha4' ha5' ha6' P.l1 Y
                      (by show r.val = (r.val.toNat : Int); clear * - hr_rng; omega) rfl
                      (by show k.val = (k.val.toNat : Int); clear * - hk0; omega) rfl ha2_v ⟨hYu.1, hYu.2.1, hYu.2.2⟩
                    have hB_sub : ∀ X ∈ Y :: (childrenFrom nb' nm' kd' na' P.l1 cc.val 0 ++ P :: B),
                        X ∈ childrenFrom a1' a4' a5' a6' P.l1 c1.val 0 ++ P :: B := by
                      intro X hX
                      rw [hc1v]
                      rcases List.mem_cons.mp hX with rfl | hX
                      · exact List.mem_append_left _ ((hmem _).mpr (Or.inl rfl))
                      · rcases List.mem_append.mp hX with hC | hPB
                        · exact List.mem_append_left _ ((hmem _).mpr (Or.inr hC))
                        · exact List.mem_append_right _ hPB
                    try dsimp only
                    refine ⟨by clear * - hk1v hk0; omega, by clear * - hk1v hk_lt; omega, by clear * - hk1v hc1v hccle hk0; omega, ⟨hF.1.trans (hF_hc.trans hF_m), hD_m.trans hF.2⟩, fun _ =>
                      ⟨fun dir hdir => ?_, (hmemo_t rfl).mono hB_sub, ⟨fun X hX => ?_, ?_⟩, fun j' hj' => ?_, fun dir hdir Y' hst L hw => ?_⟩⟩
                    · by_cases hd : dir = k.val.toNat
                      · subst hd; exact hncl_k
                      · exact hncl dir (by clear * - hdir hd hk1v hk0; omega)
                    · rw [hc1v, hmem] at hX
                      rcases hX with rfl | hX
                      · have hkk : Y.l1 = k.val.toNat := rfl
                        have hcvr : Y.mask = (P.mask ||| env.cov Y.q) := hm2_v
                        refine ⟨hY_node, hY_d, rfl, ⟨by rw [hkk]; omega,
                          by rw [hkk]; show ((r.val.toNat : Nat) : Int) = _; omega, hcvr, rfl, rfl, rfl, rfl⟩,
                          by rw [hkk]; omega⟩
                      · obtain ⟨a', b', c', d', e'⟩ := hCv.1 _ hX
                        exact ⟨a', b', c', d', by omega⟩
                    · have hins : (childrenFrom a1' a4' a5' a6' P.l1 c1.val 0).toFinset =
                          insert Y (childrenFrom nb' nm' kd' na' P.l1 cc.val 0).toFinset := by
                        apply Finset.ext
                        intro X
                        rw [Finset.mem_insert, List.mem_toFinset, List.mem_toFinset, hc1v, hmem]
                      have hnot : Y ∉ (childrenFrom nb' nm' kd' na' P.l1 cc.val 0).toFinset := by
                        intro hY
                        have h1 := (hCv.1 Y (List.mem_toFinset.mp hY)).2.2.2.2
                        have hkk : Y.l1 = k.val.toNat := rfl
                        omega
                      rw [hins, Finset.card_insert_of_notMem hnot, hCv.2, hc1v]
                    · exact hSlots' hSlots j' (by clear * - hj' hc1v; omega)
                    · by_cases hd : dir = k.val.toNat
                      · subst hd
                        have hYe := hY_unique Y' hst; subst hYe
                        exact ⟨Y, List.mem_cons_self, Y,
                          hB_sub Y List.mem_cons_self, (dfsSys env).dom_refl Y⟩
                      · exact WalkAbs.hit_mono (dfsSys env) (fun X hX => hB_sub X (List.mem_cons_of_mem _ hX))
                          (hSteps dir (by clear * - hdir hd hk1v hk0; omega) Y' hst L hw)
              · simp only [hH_ok, ite_false] at hbody
                obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
                first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
                have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
                have hnotH : ¬ ((P.depth : Int) + 1 + env.H r.val.toNat m2_u.val ≤ (env.w_r : Int)) := by
                  intro hc
                  have h2 := hhc_imp P.depth hc
                  have : sc1.gw.w_r.val < i9.val := by scalar_tac
                  rw [hF_hc.1] at this; rw [hEc.hwr] at this; omega
                exact hskip sc1 k1 ⟨hF_hc, hD_hc⟩ hMc1 hk1v hncl_k (fun Y' hst => by
                  exfalso; apply hnotH
                  have hq' : Y'.q = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                  have hm' : Y'.mask = m2_u.val := by rw [hst.2.2.2.2.2.2.2.2.1, hm2_v, hq']
                  rw [← hq', ← hm']; exact hst.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1)
            · simp only [hfr, ite_false] at hbody
              obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
              first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
              have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
              exact hskip sc k1 ⟨DfsFrame.refl sc, rfl⟩ hMc hk1v hncl_k (fun Y hst => by
                exfalso
                have hq' : Y.q = r.val.toNat := by rw [hst.2.2.2.2.2.1, ← hrv]
                apply hfr
                rw [u8_and_128_eq_zero_iff, hci_val, ← hq']
                exact hst.2.2.2.2.2.2.2.1)
        · simp only [hne2, ite_false] at hbody
          obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
          first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
          have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
          have heq2 : k.val.toNat = P.l2 ^^^ 1 := by
            have : k = l2 ^^^ 1#i32 := by by_contra hc; exact hne2 (bne_iff_ne.mpr hc)
            have := congrArg IScalar.val this; rw [hl2_x] at this; omega
          exact hskip sc k1 ⟨DfsFrame.refl sc, rfl⟩ hMc hk1v (fun ⟨_, h, _⟩ => h heq2)
            (fun _ hst => absurd heq2 hst.2.2.1)
      · simp only [hne1, ite_false] at hbody
        obtain ⟨k1, hk1, hbody⟩ := bind_eq_ok hbody
        first | (okinj hbody) | (have h' := ok.injEq.mp hbody; subst h')
        have hk1v : k1.val = k.val + 1 := (iadd_ok hk1 :)
        have heq1 : k.val.toNat = P.l1 ^^^ 1 := by
          have : k = l1 ^^^ 1#i32 := by by_contra hc; exact hne1 (bne_iff_ne.mpr hc)
          have := congrArg IScalar.val this; rw [hl1_x] at this; omega
        exact hskip sc k1 ⟨DfsFrame.refl sc, rfl⟩ hMc hk1v (fun ⟨h, _⟩ => h heq1)
          (fun _ hst => absurd heq1 hst.2.1)
  · simp only [hklt, Bool.false_eq_true, ite_false, ok.injEq] at hbody; subst hbody
    have hk6' : k.val = 6 := by scalar_tac
    refine ⟨hF, by show cc.val ≤ 6; omega, fun hf => ?_⟩
    obtain ⟨hncl, hMc, hCv, hSlots, hSteps⟩ := hinv hf
    refine ⟨fun ⟨dir, hdir, hrest⟩ => hncl dir (by omega) hrest, hMc,
      ⟨fun Y hY => ?_, hCv.2⟩, hSlots,
      fun Y ⟨dir, hst⟩ => hSteps dir (by have := hst.1; omega) Y hst⟩
    obtain ⟨a, b, c', d', _⟩ := hCv.1 Y hY
    exact ⟨a, b, c', d'⟩

/-! ### Three motives and mutual fixpoint induction for `w3_dfsc` -/

def MotiveDfsc (env : DfsEnv)
    (f1 : Srch → Std.I32 → Std.U32 → Std.Usize → Std.I32 → Std.I32 → Std.U32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s q mask d l1 l2 a r s',
    f1 s q mask d l1 l2 a = ok (r, s') →
    ∀ (P : DfsState) (B : List DfsState),
      EnvMatch env s → ValidNode env P → MemoInv env (P :: B) s →
      q.val = (P.q : Int) → mask.val = P.mask → d.val = P.depth →
      l1.val = (P.l1 : Int) → l2.val = (P.l2 : Int) → a.val = P.packA →
      DfsFrame s s' ∧ (d.val ≠ 0 → s'.gw.w_dead1 = s.gw.w_dead1) ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ L, WalkAbs.Walk (dfsSys env) (P :: L) → WalkAbs.Hit (dfsSys env) B L)

def MotiveRoot (env : DfsEnv)
    (f2 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i l1 r s',
    f2 s nb nm kd na c i l1 = ok (r, s') →
    ∀ (B : List DfsState),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (env.l1_root : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na env.l1_root j
        ValidNode env Y ∧ Y.depth = 1 ∧ Y.l2 = env.l1_root ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na env.l1_root c.val i.val ++ B) s →
      DfsFrame s s' ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na env.l1_root c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

def MotiveChild (env : DfsEnv)
    (f3 : Srch → Array Std.I32 6#usize → Array Std.U32 6#usize → Array Std.I32 6#usize →
      Array Std.U32 6#usize → Std.Usize → Std.Usize → Std.Usize → Std.I32 → Result (Std.I32 × Srch)) : Prop :=
  ∀ s nb nm kd na c i d l1 r s',
    f3 s nb nm kd na c i d l1 = ok (r, s') →
    ∀ (B : List DfsState) (l1_par : Nat),
      EnvMatch env s → c.val ≤ 6 → i.val ≤ c.val →
      l1.val = (l1_par : Int) →
      (∀ j, i.val ≤ j → j < c.val →
        let Y := slotState nb nm kd na l1_par j
        ValidNode env Y ∧ Y.depth = d.val + 1 ∧ Y.l2 = l1_par ∧
        (nb.val[j]!).val = (Y.q : Int) ∧ (nm.val[j]!).val = Y.mask ∧
        (kd.val[j]!).val = (Y.l1 : Int) ∧ (na.val[j]!).val = Y.packA) →
      MemoInv env (childrenFrom nb nm kd na l1_par c.val i.val ++ B) s →
      DfsFrame s s' ∧ s'.gw.w_dead1 = s.gw.w_dead1 ∧
      (r = 0#i32 → MemoInv env B s' ∧
        ∀ Y ∈ childrenFrom nb nm kd na l1_par c.val i.val,
          ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) B (Y :: L))

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok7 {A1 A2 A3 A4 A5 A6 A7 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 r s, f a1 a2 a3 a4 a5 a6 a7 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 p, f a1 a2 a3 a4 a5 a6 a7 = ok p → Q a1 a2 a3 a4 a5 a6 a7 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveDfsc (env : DfsEnv) : Lean.Order.admissible (MotiveDfsc env) := by
  unfold MotiveDfsc
  exact adm_ok7 _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok8 {A1 A2 A3 A4 A5 A6 A7 A8 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 r s, f a1 a2 a3 a4 a5 a6 a7 a8 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 a8 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 p, f a1 a2 a3 a4 a5 a6 a7 a8 = ok p → Q a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 => Lean.Order.admissible_pi_apply _ fun a8 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 a8 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveRoot (env : DfsEnv) : Lean.Order.admissible (MotiveRoot env) := by
  unfold MotiveRoot
  exact adm_ok8 _

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
private theorem adm_ok9 {A1 A2 A3 A4 A5 A6 A7 A8 A9 G D : Type} (Q : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → G → D → Prop) :
    Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 r s, f a1 a2 a3 a4 a5 a6 a7 a8 a9 = ok (r, s) → Q a1 a2 a3 a4 a5 a6 a7 a8 a9 r s) := by
  have h : Lean.Order.admissible (fun f : A1 → A2 → A3 → A4 → A5 → A6 → A7 → A8 → A9 → Result (G × D) =>
      ∀ a1 a2 a3 a4 a5 a6 a7 a8 a9 p, f a1 a2 a3 a4 a5 a6 a7 a8 a9 = ok p → Q a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2) :=
    Lean.Order.admissible_pi_apply _ fun a1 => Lean.Order.admissible_pi_apply _ fun a2 => Lean.Order.admissible_pi_apply _ fun a3 => Lean.Order.admissible_pi_apply _ fun a4 => Lean.Order.admissible_pi_apply _ fun a5 => Lean.Order.admissible_pi_apply _ fun a6 => Lean.Order.admissible_pi_apply _ fun a7 => Lean.Order.admissible_pi_apply _ fun a8 => Lean.Order.admissible_pi_apply _ fun a9 =>
      admissible_result_ok (fun p : G × D => Q a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2)
  intro c hc hP a1 a2 a3 a4 a5 a6 a7 a8 a9 r s hok
  exact h c hc (fun f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 p hok => hP f hf a1 a2 a3 a4 a5 a6 a7 a8 a9 p.1 p.2 hok) a1 a2 a3 a4 a5 a6 a7 a8 a9 (r, s) hok

set_option synthInstance.maxSize 4000 in
set_option synthInstance.maxHeartbeats 1000000 in
theorem admissible_motiveChild (env : DfsEnv) : Lean.Order.admissible (MotiveChild env) := by
  unfold MotiveChild
  exact adm_ok9 _

/-- Goal 2 (`w3_dfsc_sound`): mutual fixpoint induction proving claim (C) of `SPRINT.md` item 8:
if `w3_dfsc` at `P` (with stack `P :: B`) returns `0`, then every relaxed walk from `P` hits `B`
at a position `≥ 1`, and `MemoInv env B s'` holds on exit. -/
theorem w3_dfsc_sound (env : DfsEnv) (hCle : CleSpec) :
    MotiveDfsc env u2rs.gw3.Search.w3_dfsc ∧
    MotiveRoot env u2rs.gw3.Search.w3_root_children ∧
    MotiveChild env u2rs.gw3.Search.w3_children := by
  suffices h : MotiveDfsc env u2rs.gw3.Search.w3_dfsc ∧
      MotiveChild env u2rs.gw3.Search.w3_children ∧
      MotiveRoot env u2rs.gw3.Search.w3_root_children from ⟨h.1, h.2.2, h.2.1⟩
  refine u2rs.gw3.Search.w3_dfsc.mutual_fixpoint_induct
    (MotiveDfsc env) (MotiveChild env) (MotiveRoot env)
    (admissible_motiveDfsc env) (admissible_motiveChild env) (admissible_motiveRoot env)
    ?_ ?_ ?_
  · -- Step 1: `w3_dfsc`
    intro f_children f_root ihChild ihRoot s q mask d l1 l2 a r s' hok P B hE hV hM hPq hPm hPd hPl1 hPl2 hPa
    obtain ⟨wst, _, hok⟩ := bind_eq_ok hok
    by_cases hlim : wst > s.c.gwlim
    · simp only [hlim, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      exact ⟨DfsFrame.other rfl, fun _ => rfl, fun h => by exfalso; exact absurd h (by decide)⟩
    · simp only [hlim, ite_false] at hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      obtain ⟨_, _, hok⟩ := bind_eq_ok hok
      try simp only [lift, bind_ok] at hok
      obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
      by_cases hcins : s.gw.w_cins > i5
      · simp only [hcins, ite_true] at hok
        replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨DfsFrame.other rfl, fun _ => rfl, fun h => by exfalso; exact absurd h (by decide)⟩
      · simp only [hcins, ite_false] at hok
        obtain ⟨a1, _, hok⟩ := bind_eq_ok hok
        obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
        have hi6d : d.val ≠ 0 → i6 = s.gw.w_dead1 := by
          intro h0
          have hd : ¬ d = 0#usize := fun e => h0 (by rw [e]; rfl)
          rw [if_neg hd] at hi6
          exact (Aeneas.Std.Result.ok_injective hi6).symm
        obtain ⟨⟨s1, nb1, kd1, nm1, na1, c, found⟩, hloop0, hok⟩ := bind_eq_ok hok
        let s0 : Srch := { s with gw := { s.gw with w_states := wst, wpc := a1, w_dead1 := i6 } }
        have hF0 : DfsFrame s s0 := DfsFrame.other rfl
        have hE0 := hE.of_frame hF0
        have hM0 : MemoInv env (P :: B) s0 := hM
        obtain ⟨⟨hF1, hD1⟩, hc6, hloop_post⟩ := w3_dfsc_loop0_spec env hCle B s0 P q l1 l2 mask a d
          hE0 hM0 hV hPq hPm hPd hPl1 hPl2 hPa hloop0
        cases found with
        | true =>
          try simp only [ite_true] at hok
          replace hok := Aeneas.Std.Result.ok_injective hok
          rw [Prod.mk.injEq] at hok
          obtain ⟨rfl, rfl⟩ := hok
          exact ⟨hF0.trans hF1, fun h0 => hD1.trans (hi6d h0), fun h => by exfalso; exact absurd h (by decide)⟩
        | false =>
          try simp only [Bool.false_eq_true, ite_false] at hok
          obtain ⟨hncl, hMc, ⟨hCv0, _⟩, hSlots, hSteps⟩ := hloop_post rfl
          have hCv : ∀ Y ∈ childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0,
              ValidNode env Y ∧ Y.depth = P.depth + 1 ∧ Y.l2 = P.l1 :=
            fun Y hY => ⟨(hCv0 Y hY).1, (hCv0 Y hY).2.1, (hCv0 Y hY).2.2.1⟩
          have hE1 := hE0.of_frame hF1
          have hfinish : DfsFrame s1 s' ∧ (d.val ≠ 0 → s'.gw.w_dead1 = s1.gw.w_dead1) ∧
              (r = 0#i32 → MemoInv env (P :: B) s' ∧
                ∀ Y ∈ childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0,
                  ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) → WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L)) := by
            by_cases hd0 : d = 0#usize
            · simp only [hd0, ite_true] at hok
              obtain ⟨live, _, hok⟩ := bind_eq_ok hok
              try simp only [lift, bind_ok] at hok
              have hPd0 : P.depth = 0 := by rw [← hPd, hd0]; rfl
              have hl1r : P.l1 = env.l1_root := hV.hroot_l1 hPd0
              let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := 63#u32 &&& ~~~ live } }
              have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
              obtain ⟨hF2, hR0⟩ := ihRoot s1' nb1 nm1 kd1 na1 c 0#usize l1 r s' hok (P :: B)
                (hE1.of_frame hF1') hc6 (by simp) (by rw [hPl1, hl1r])
                (fun j _ hj => by
                  rw [← hl1r]
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                (by rw [← hl1r]; exact hMc)
              refine ⟨hF1'.trans hF2, fun h0 => absurd (by rw [hd0]; rfl) h0, fun hr0 => ?_⟩
              obtain ⟨hM_out, hC_out⟩ := hR0 hr0
              exact ⟨hM_out, by rw [hl1r]; exact hC_out⟩
            · simp only [hd0, ite_false] at hok
              obtain ⟨a, b, c'⟩ := ihChild s1 nb1 nm1 kd1 na1 c 0#usize d l1 r s' hok (P :: B) P.l1
                hE1 hc6 (by simp) hPl1
                (fun j _ hj => by
                  have hcv := hCv _ (mem_childrenFrom_iff.mpr ⟨j, by omega, hj, rfl⟩)
                  have hsl := hSlots j hj
                  exact ⟨hcv.1, by omega, hcv.2.2, hsl.1, hsl.2.1, hsl.2.2.1, hsl.2.2.2⟩)
                hMc
              exact ⟨a, fun _ => b, c'⟩
          obtain ⟨hF_end, hD_end, h0_end⟩ := hfinish
          refine ⟨(hF0.trans hF1).trans hF_end, fun h0 => (hD_end h0).trans (hD1.trans (hi6d h0)), fun hr0 => ?_⟩
          obtain ⟨hM_PB, hC_PB⟩ := h0_end hr0
          have hY_all : ∀ Y, (dfsSys env).step P Y → ∀ L, WalkAbs.Walk (dfsSys env) (Y :: L) →
              WalkAbs.Hit (dfsSys env) (P :: B) (Y :: L) := fun Y hst =>
            pop_list (dfsSys env) (childrenFrom nb1 nm1 kd1 na1 P.l1 c.val 0) (P :: B) hC_PB
              (hSteps Y hst)
          have hP_dead := WalkAbs.node_dead (dfsSys env) hncl hY_all
          exact ⟨hM_PB.pop hP_dead, hP_dead⟩
  · -- Step 2: `w3_children`
    intro f_dfsc f_children ihDfsc ihChild s nb nm kd na c i d l1 r s' hok B l1_par hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, rfl, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨i5, hi5, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      have hi5e : i5 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi5, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na l1_par i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      have hi3v : i3.val = d.val + 1 := by
        have hd_le : d.val < 32 := by have := hYi_v.hdepth; have := env.hwr_le; omega
        exact (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : d + 1#usize ⦃ y => y.val = d.val + 1 ⦄) hi3 :)
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, hD1', hDfsc0⟩ := ihDfsc s i1 i2 i3 i4 l1 i5 v s1 hdfsc Yi
        (childrenFrom nb nm kd na l1_par c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by rw [hi3v, hYi_d])
        (by rw [hi4e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi5e]; exact hYi_a)
      have hD1 : s1.gw.w_dead1 = s.gw.w_dead1 := hD1' (by omega)
      change (if (v != 0#i32) = true then _ else _) = _ at hok
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true] at hok
        replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨hF1, hD1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i6, hi6, hok⟩ := bind_eq_ok hok
        have hi6v : i6.val = i.val + 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi6 :)
        obtain ⟨hF2, hD2, hRest0⟩ := ihChild s1 nb nm kd na c i6 d l1 r s' hok B l1_par
          (hE.of_frame hF1) hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi6v]; exact hM1)
        refine ⟨hF1.trans hF2, hD2.trans hD1, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi6v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na l1_par c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest
  · -- Step 3: `w3_root_children`
    intro f_dfsc f_root ihDfsc ihRoot s nb nm kd na c i l1 r s' hok B hE hc6 hic hl1 hSlots hM
    by_cases hge : i >= c
    · simp only [hge, ite_true] at hok
      replace hok := Aeneas.Std.Result.ok_injective hok
      rw [Prod.mk.injEq] at hok
      obtain ⟨rfl, rfl⟩ := hok
      have hci : c.val ≤ i.val := by scalar_tac
      rw [childrenFrom_nil hci, List.nil_append] at hM
      exact ⟨DfsFrame.refl s, fun _ => ⟨hM, fun _ h => by simp [childrenFrom_nil hci] at h⟩⟩
    · simp only [hge, ite_false] at hok
      have hilt : i.val < c.val := by scalar_tac
      obtain ⟨i1, hi1, hok⟩ := bind_eq_ok hok
      obtain ⟨i2, hi2, hok⟩ := bind_eq_ok hok
      obtain ⟨i3, hi3, hok⟩ := bind_eq_ok hok
      obtain ⟨i4, hi4, hok⟩ := bind_eq_ok hok
      obtain ⟨⟨v, s1⟩, hdfsc, hok⟩ := bind_eq_ok hok
      have hi1e : i1 = nb.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nb i ⦃ y => y = nb.val[i.val]'(by simp; omega) ⦄) hi1, ← gb _ _ (by simp; omega)]
      have hi2e : i2 = nm.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize nm i ⦃ y => y = nm.val[i.val]'(by simp; omega) ⦄) hi2, ← gb _ _ (by simp; omega)]
      have hi3e : i3 = kd.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize kd i ⦃ y => y = kd.val[i.val]'(by simp; omega) ⦄) hi3, ← gb _ _ (by simp; omega)]
      have hi4e : i4 = na.val[i.val]! := by
        rw [ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : Array.index_usize na i ⦃ y => y = na.val[i.val]'(by simp; omega) ⦄) hi4, ← gb _ _ (by simp; omega)]
      set Yi := slotState nb nm kd na env.l1_root i.val
      obtain ⟨hYi_v, hYi_d, hYi_l2, hYi_q, hYi_m, hYi_l1, hYi_a⟩ := hSlots i.val (le_refl _) hilt
      rw [childrenFrom_cons hilt, List.cons_append] at hM
      obtain ⟨hF1, _, hDfsc0⟩ := ihDfsc s i1 i2 1#usize i3 l1 i4 v s1 hdfsc Yi
        (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1) ++ B)
        hE hYi_v hM (by rw [hi1e]; exact hYi_q) (by rw [hi2e]; exact hYi_m) (by rw [hYi_d]; rfl)
        (by rw [hi3e]; exact hYi_l1) (by rw [hl1, hYi_l2]) (by rw [hi4e]; exact hYi_a)
      change (if (v != 0#i32) = true then _ else _) = _ at hok
      by_cases hnz : v != 0#i32
      · simp only [hnz, ite_true] at hok
        replace hok := Aeneas.Std.Result.ok_injective hok
        rw [Prod.mk.injEq] at hok
        obtain ⟨rfl, rfl⟩ := hok
        exact ⟨hF1, fun hr0 => absurd hr0 (bne_iff_ne.mp hnz)⟩
      · simp only [hnz, ite_false] at hok
        have hv0 : v = 0#i32 := by by_contra hc; exact hnz (bne_iff_ne.mpr hc)
        obtain ⟨hM1, hYi_hit⟩ := hDfsc0 hv0
        obtain ⟨i5, _, hok⟩ := bind_eq_ok hok
        try simp only [lift, bind_ok] at hok
        obtain ⟨i7, hi7, hok⟩ := bind_eq_ok hok
        have hi7v : i7.val = i.val + 1 := (ok_of_spec (by step; all_goals (first | assumption | omega | (simp; omega) | simp_all) : i + 1#usize ⦃ y => y.val = i.val + 1 ⦄) hi7 :)
        let s1' : Srch := { s1 with gw := { s1.gw with w_dead1 := s1.gw.w_dead1 ||| i5 } }
        have hF1' : DfsFrame s1 s1' := DfsFrame.other rfl
        obtain ⟨hF2, hRest0⟩ := ihRoot s1' nb nm kd na c i7 l1 r s' hok B
          ((hE.of_frame hF1).of_frame hF1') hc6 (by omega) hl1
          (fun j h1 h2 => hSlots j (by omega) h2) (by rw [hi7v]; exact hM1)
        refine ⟨(hF1.trans hF1').trans hF2, fun hr0 => ?_⟩
        obtain ⟨hM_out, hRest_hit⟩ := hRest0 hr0
        rw [hi7v] at hRest_hit
        refine ⟨hM_out, fun Y hY => ?_⟩
        rw [childrenFrom_cons hilt] at hY
        rcases List.mem_cons.mp hY with rfl | hY_rest
        · exact pop_list (dfsSys env) (childrenFrom nb nm kd na env.l1_root c.val (i.val + 1)) B
            hRest_hit (fun L hw => WalkAbs.hit_cons (dfsSys env) (hYi_hit L hw))
        · exact hRest_hit Y hY_rest

/-- At the root `P0` with a fresh memo epoch, if any relaxed walk `Walk (dfsSys env) (P0 :: L_gap)`
exists (supplied by the gap walk), then `w3_dfsc` CANNOT return `0` (and preserves `DfsFrame`). -/
theorem w3_dfsc_root_not_zero (env : DfsEnv) (hCle : CleSpec) (s : Srch) (P0 : DfsState)
    (q l1 l2 : Std.I32) (hE : EnvMatch env s) (hV : ValidNode env P0)
    (hfresh : ∀ idx < s.gw.gct.val.length, (s.gw.gct.val[idx]!).ep ≠ s.gw.gh_ep)
    (hPq : q.val = (P0.q : Int)) (hPm : P0.mask = 0) (hPd : P0.depth = 0)
    (hPl1 : l1.val = (P0.l1 : Int)) (hPl2 : l2.val = (P0.l2 : Int)) (hPa : P0.packA = 0)
    (hGap : ∃ L_gap, WalkAbs.Walk (dfsSys env) (P0 :: L_gap))
    {r : Std.I32} {s' : Srch}
    (hok : u2rs.gw3.Search.w3_dfsc s q 0#u32 0#usize l1 l2 0#u32 = ok (r, s')) :
    DfsFrame s s' ∧ r ≠ 0#i32 := by
  have hM0 : MemoInv env [P0] s := MemoInv.of_fresh_epoch env [P0] s hfresh
  obtain ⟨hF, _, h0⟩ := (w3_dfsc_sound env hCle).1 s q 0#u32 0#usize l1 l2 0#u32 r s' hok P0 []
    hE hV hM0 hPq (by rw [hPm]; rfl) (by rw [hPd]; rfl) hPl1 hPl2 (by rw [hPa]; rfl)
  refine ⟨hF, fun hr0 => ?_⟩
  obtain ⟨_, hhit⟩ := h0 hr0
  obtain ⟨L_gap, hW⟩ := hGap
  exact WalkAbs.no_walk (dfsSys env) hhit L_gap hW

end U2rs.WalkDfs
