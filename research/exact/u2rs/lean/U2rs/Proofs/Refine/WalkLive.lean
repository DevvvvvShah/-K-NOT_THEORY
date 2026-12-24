import U2rs.Proofs.Refine.WalkStages
import U2rs.Proofs.WalkTablesPrep
import U2rs.Proofs.WalkGap
import U2rs.Proofs.Geometry

/-! # Two of the three stage facts: `gw_collect` and `gw_entries` do not answer "dead" at a node of a surviving word

What is left of the walk search is `WalkFinish`: the search `gw_finish` itself. -/

set_option maxRecDepth 20000

open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Refine
open U2rs U2rs.Main
open U2rs.WalkGap (gapV gapLen gapK gapV_zero gapV_end gapV_lt gapV_mdist_le box_gapV gap_entry1_ok rustT1)

/-- all fields but `st` and `gw` are those of `s` -/
def Fr (s x : Srch) : Prop := Only.H s x ∧ x.cinf = s.cinf

theorem fr_parts {s x : Srch} (h : Fr s x) :
    x.c = s.c ∧ x.allowed = s.allowed ∧ x.occ = s.occ ∧ x.pb = s.pb ∧ x.lb = s.lb ∧ x.nh = s.nh ∧ x.nt = s.nt ∧
      x.cnt = s.cnt ∧ x.obs = s.obs ∧ x.pend = s.pend ∧ x.hd = s.hd ∧ x.tl = s.tl ∧ x.cinf = s.cinf := by
  obtain ⟨h1, h2⟩ := h
  unfold Only.H at h1
  simp only [Prod.mk.injEq] at h1
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, h2⟩ <;> tauto

theorem fr_rel {s x : Srch} {occ : _root_.Array Bool} {st : L42.St} {N : Nat} (h : Fr s x) (hR : Rel s occ st N) :
    Rel x occ st N := by
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13⟩ := fr_parts h
  exact rel_congr hR (by rw [h1, h2, h3, h4, h5, h6, h7, h8, h13])

theorem cinf_cl (v : alloc.vec.Vec Std.U8) : Clean.Cl (fun x => x.cinf = v) := by
  intro a b ha hb
  unfold Clean.H at hb; simp only [Prod.mk.injEq] at hb
  exact hb.1.trans ha

theorem fr_entry {s x : Srch} {r1 : Std.I32} {li nn : Std.Usize} (h : WalkDfs.PipeEntry s r1 li nn x) : Fr s x := by
  have base : ∀ sb, WalkDfs.Base s sb → Fr s sb := by
    rintro sb ⟨v, v1, i, -, -, rfl⟩; exact ⟨rfl, rfl⟩
  rcases h with h | ⟨sb, hb, hw⟩
  · exact base x h
  · obtain ⟨a, b⟩ := base sb hb
    exact ⟨(Only.gw3_Search_wit_genuine_k (Only.cl_H s) sb _ _ _ _ _ _ a _ hw).2,
      (Clean.gw3_Search_wit_genuine_k (cinf_cl s.cinf) sb _ _ _ _ _ _ b _ hw).2⟩

theorem fr_atEntries {s x : Srch} {r1 : Std.I32} {li nn m kk : Std.Usize} {ray : Bool}
    (h : WalkDfs.AtEntries s r1 li nn m ray kk x) : Fr s x := by
  obtain ⟨s_in, status, k, s1, s2, hE, hc, -, hd, hp⟩ := h
  obtain ⟨a, b⟩ := fr_entry hE
  have a1 : Only.H s s1 := (Only.gw3_Search_gw_collect_k (Only.cl_H s) s_in _ _ _ a _ hc).2
  have b1 : s1.cinf = s.cinf := (Clean.gw3_Search_gw_collect_k (cinf_cl s.cinf) s_in _ _ _ b _ hc).2
  have a2 : Only.H s s2 := (Only.gw3_Search_gw_dominate_k (Only.cl_H s) s1 _ a1 _ hd).2
  have b2 : s2.cinf = s.cinf := (Clean.gw3_Search_gw_dominate_k (cinf_cl s.cinf) s1 _ b1 _ hd).2
  unfold WalkDfs.prep at hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨⟨_, _⟩, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  obtain ⟨_, -, hp⟩ := ok_bind_inv hp
  rw [← Aeneas.Std.Result.ok_injective hp]
  exact ⟨a2, b2⟩

theorem i32_of_nat (n : Nat) (h : n < 2147483648) : ∃ c : Std.I32, c.val = (n : Int) := by
  refine ⟨⟨BitVec.ofNat 32 n⟩, ?_⟩
  show (BitVec.ofNat 32 n).toInt = n
  have e : (BitVec.ofNat 32 n).toNat = n := by
    rw [BitVec.toNat_ofNat]; exact Nat.mod_eq_of_lt (by omega)
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [e]; omega), e]

theorem gap_facts {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {r1 : Std.I32} {li nn : Std.Usize}
    (h : AtWalk w s occ st r1 li nn) : w.length ≤ maxN% ∧ gapLen w st = (w.length - st.H - st.T) ∧ st.H + st.T < w.length := by
  have := h.good.gap
  have := h.len
  unfold gapLen
  exact ⟨by omega, by omega, by omega⟩

/-- **`gw_collect` does not answer "dead"**: the gap of `w` visits a site of every pending obligation in time. -/
theorem stage_collect {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {r1 : Std.I32} {li nn : Std.Usize}
    {s_in : Srch} {status : Std.I32} {m k : Std.Usize} {ray : Bool} {s2 : Srch} (hA : AtWalk w s occ st r1 li nn)
    (hE : WalkDfs.PipeEntry s r1 li nn s_in)
    (hok : u2rs.gw3.Search.gw_collect s_in r1 li nn = ok ((status, m, k, ray), s2)) : status ≠ 2#i32 := by
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := fr_parts (fr_entry hE)
  obtain ⟨hN, hgl, hlt⟩ := gap_facts hA
  have hS := hA.surv
  have hG := hA.good
  have hP := hA.pend
  have hd0 : gapV w st 0 = st.hdE := gapV_zero hS hN hG
  have hde : gapV w st (gapLen w st) = st.tlE := gapV_end hS hN hG
  have h1 : st.hdE < 131072 := by rw [← hd0]; exact gapV_lt hS hN hG (by omega)
  have h2 : st.tlE < 131072 := by rw [← hde]; exact gapV_lt hS hN hG (le_refl _)
  have hhd := hA.hd
  have htl := hA.tl
  have hspec := WalkTablesPrep.gw_collect_spec s_in r1 li nn
    (fun a b h1 h2 h3 h4 => Geometry.mdist_spec a b ⟨h1, h2⟩ ⟨h3, h4⟩)
    (by rw [f11, hhd]; omega) (by rw [f12, htl]; omega)
    (by rw [f10]; exact hP.hli) hP.hnp
    (by rw [f10]; exact hP.hoi0) (by rw [f10, f9]; exact hP.hoi1) (by rw [f10, f9]; exact hP.ob_cnt_le)
    (by rw [f10, f9]; exact hP.ob_site_ok)
    (by
      rw [f10, f9, f11, f12]
      intro a ha
      obtain ⟨C, hC, hsub⟩ := hP.ob_sub a ha
      obtain ⟨x, hx, p, hp1, hp2, rfl⟩ := hG.pend C hC
      obtain ⟨u, hu, hue⟩ := hsub _ hx
      refine ⟨u, hu, ?_⟩
      rw [hue, hhd, htl, hA.hr1]
      have e : L42.SP.Pv w p = gapV w st (p - st.H) := by unfold gapV; congr 1; omega
      have hlen := hA.len
      have g1 := gapV_mdist_le hS hN hG (a := 0) (b := p - st.H) (by omega) (by omega)
      have g2 := gapV_mdist_le hS hN hG (a := p - st.H) (b := gapLen w st) (by omega) (le_refl _)
      rw [hd0] at g1
      rw [hde] at g2
      rw [e]
      simp only [Int.toNat_natCast]
      omega)
    hok
  intro h
  exact hspec.1 (by rw [h]; rfl)

/-- **`gw_entries` does not answer "dead"**: the last gap vertex of `w` is an entry cell. -/
theorem stage_entries {w : List Nat} {s : Srch} {occ : _root_.Array Bool} {st : L42.St} {r1 : Std.I32} {li nn : Std.Usize}
    {m kk : Std.Usize} {ray b : Bool} {s2 s3 : Srch} (hA : AtWalk w s occ st r1 li nn)
    (hE : WalkDfs.AtEntries s r1 li nn m ray kk s2) (hok : u2rs.gw3.Search.gw_entries s2 = ok (b, s3)) : b = false := by
  have hfr := fr_atEntries hE
  obtain ⟨f1, f2, f3, f4, f5, f6, f7, f8, f9, f10, f11, f12, f13⟩ := fr_parts hfr
  have hR := fr_rel hfr hA.rel
  obtain ⟨hN, hgl, hlt⟩ := gap_facts hA
  have hS := hA.surv
  have hG := hA.good
  have hd0 : gapV w st 0 = st.hdE := gapV_zero hS hN hG
  have hde : gapV w st (gapLen w st) = st.tlE := gapV_end hS hN hG
  have h2 : st.tlE < 131072 := by rw [← hde]; exact gapV_lt hS hN hG (le_refl _)
  have hbox : L42.SP.Box st.tlE := by rw [← hde]; exact box_gapV hS hN hG (le_refl _)
  have htl : s2.tl.val = (st.tlE : Int) := by rw [f12]; exact hA.tl
  have hhd : s2.hd.val = (st.hdE : Int) := by rw [f11]; exact hA.hd
  have sd : ∀ k < 6, U2rs.WalkTablesPrep.stepDelta k = U2rs.WalkGap.stepDelta k := by
    intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl
  have bnd : ∀ k < 6, U2rs.WalkTablesPrep.stepDelta k ≤ 4096 ∧ -4096 ≤ U2rs.WalkTablesPrep.stepDelta k := by
    intro k hk; rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 by omega) with rfl | rfl | rfl | rfl | rfl | rfl <;> decide
  refine (WalkTablesPrep.gw_entries_spec s2 (fun s i hlo hhi => U2rs.lt_spec s i ⟨hlo, by omega⟩) (by rw [hR.hT]; have := hA.len; have := hA.good.gap; omega) (by rw [f13]; exact hA.clean.1)
    ?_ ?_ ?_ hok).1
  · intro k hk
    have := bnd k hk
    unfold L42.SP.Box at hbox
    rw [htl]; omega
  · intro c h0 h1 hc k hk
    refine WalkTablesPrep.allowedR_nb_in_range (c := c.val.toNat) ?_ k hk |>.imp (by omega) (by omega)
    by_contra hna
    have h3 : (s2.allowed.val[c.val.toNat]!).val = 0 := by
      by_contra h4; exact hna ((hR.alw _ (by omega)).1 h4)
    exact (hR.cinfR c.val.toNat (by omega)).2 (Or.inr h3) hc
  · intro t1 ht1
    obtain ⟨g1, g2, g3, g4⟩ := gap_entry1_ok hS hN hG hR
    have hcl : gapV w st (gapLen w st - 1) < 131072 := gapV_lt hS hN hG (by omega)
    obtain ⟨c, hc⟩ := i32_of_nat _ (show gapV w st (gapLen w st - 1) < 2147483648 by omega)
    refine ⟨_, c, g1, ?_, by rw [hc, htl, g3, sd _ g1], by omega, by omega, ?_⟩
    · have h1 : t1.val = rustT1 s2 := ht1
      rintro ⟨h0, h2⟩
      have hr : t1.val < 8 := by
        rw [h1]
        by_cases hT : 2 ≤ st.T
        · have := WalkGap.rustT1_eq hS hN hG hR hT
          have := L42.SP.dir_lt hS.1.2.1 (w.length - st.T + 1)
          have := U2rsLeaf.rv_lt6 _ this
          omega
        · have := WalkGap.rustT1_neg hS hN hG hR (by omega); omega
      apply g2
      refine ⟨by omega, ?_⟩
      rw [h2, WalkDfs.i32_xor_one_val t1 h0 hr, h1]
    · rw [hc, Int.toNat_natCast]
      rcases g4 with h | h
      · left; exact IScalar.eq_of_val_eq (by rw [hc, hhd, h])
      · right; exact h

/-- **The one fact about the walk search that is still open**: at a node of a surviving word, `gw_finish` (run on the
tables that the earlier stages made) does not answer "dead", and the first letters that it records as dead do not
include the next letter of the word. -/
def WalkFinish : Prop :=
  ∀ w s occ st r1 li nn m ray kk s2 s3 used s4 tt b s5, AtWalk w s occ st r1 li nn →
    WalkDfs.AtEntries s r1 li nn m ray kk s2 → u2rs.gw3.Search.gw_entries s2 = ok (false, s3) → UsedOk s2 kk used →
    u2rs.gw3.Search.gw_sites s3 m kk used = ok s4 → tt.val = st.H + st.T →
    u2rs.gw3.Search.gw_finish s4 r1 tt kk ray = ok (b, s5) →
    b = false ∧ (s5.gw.wi_ok.val[tt.val]! = true →
      (s5.gw.wi_dead.val[tt.val]!).val.testBit (Lean42.Spec.dir w st.H) = false)

theorem walkAlive_of_finish (h : WalkFinish) : WalkAlive :=
  walkAlive_of_stages {
    collect := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hA hE hok => stage_collect hA hE hok
    entries := fun _ _ _ _ _ _ _ _ _ _ _ _ _ hA hE hok => stage_entries hA hE hok
    finish := h }

end U2rs.Refine
