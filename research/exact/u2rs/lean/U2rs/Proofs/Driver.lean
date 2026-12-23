import U2drv.Funs
import U2rs.Proofs.PartitionCampaign

/-! # The pure functions of the range driver

`U2drv` is the Aeneas translation of `gcd_u128`, `affine_multiplier` (its `f64` quotient is the argument `base`) and
`map_task_idx` of `src/driver.rs`, and of `pack`, `unpack`, hand-written mirrors of the iterator code of
`Prefixes::new` and `Prefixes::run` (`drvcheck/`, `drvcheck/run.sh` compares the copies with the driver's text).
The claiming loop of `range_worker` is in `Protocol.lean`.

Theorems: the multiplier is coprime to the number of tasks for every `base`, so the index map of `-perm affine-phi-v1`
is a bijection; what `unpack` gives to `run_prefix` is the collected prefix. -/

set_option autoImplicit false
open Aeneas Aeneas.Std Result ControlFlow

namespace U2rs.Drv
open U2rs.Main

theorem gcd_spec (a b : Std.U128) {g : Std.U128} (h : u2drv.gcd_u128 a b = ok g) : g.val = Nat.gcd a.val b.val := by
  unfold u2drv.gcd_u128 u2drv.gcd_u128_loop at h
  refine loop_ok_inv (fun p => u2drv.gcd_u128_loop.body p.1 p.2)
    (fun p => Nat.gcd p.1.val p.2.val = Nat.gcd a.val b.val) (fun y => y.val = Nat.gcd a.val b.val)
    ?_ (a, b) g rfl h
  rintro ⟨x, y⟩ cf hI hb
  simp only [u2drv.gcd_u128_loop.body] at hb
  split at hb
  · rename_i hy
    have hy0 : y.val ≠ 0 := fun e => by
      have : y = 0#u128 := UScalar.eq_of_val_eq (by simp [e])
      simp [this] at hy
    obtain ⟨r, hr, hb⟩ := bind_eq_ok hb
    have hrv := ok_of_spec (UScalar.rem_spec x hy0) hr
    simp only [ok.injEq] at hb
    subst hb
    show Nat.gcd y.val r.val = _
    rw [hrv, Nat.gcd_comm y.val, ← Nat.gcd_rec y.val, Nat.gcd_comm]
    exact hI
  · rename_i hy
    have e : y.val = 0 := by simpa using hy
    simp only [ok.injEq] at hb
    subst hb
    show x.val = _
    rw [← hI]
    simp [e]

theorem usize_lt (x : Std.Usize) : x.val < 2 ^ 64 := by
  have h := x.hBounds
  rcases System.Platform.numBits_eq with e | e <;> simp only [UScalarTy.Usize_numBits_eq, e] at h <;> omega

/-- a value `0 < v < total` of the multiplier loop survives the casts -/
theorem cast_keep (total : Std.Usize) {t v : Std.I128} (ht : t.val = total.val) (h0 : 0 < v.val) (h1 : v.val < t.val) :
    (IScalar.hcast .U128 v).val = v.val.toNat ∧ (IScalar.hcast .Usize v).val = v.val.toNat := by
  have hT := total.hBounds
  simp only [UScalarTy.Usize_numBits_eq] at hT
  have h64 := usize_lt total
  refine ⟨?_, ?_⟩
  · rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega)]
    simp only [UScalarTy.U128_numBits_eq]
    omega
  · rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega)]
    simp only [UScalarTy.Usize_numBits_eq]
    have : (total.val : Int) < 2 ^ System.Platform.numBits := by exact_mod_cast hT
    omega

/-- what an exit through a candidate `v` gives -/
theorem exit_ok (total : Std.Usize) {t v : Std.I128} {g : Std.U128} (ht : t.val = total.val)
    (h0 : v > 0#i128) (h1 : v < t)
    (hg : u2drv.gcd_u128 (IScalar.hcast .U128 v) (IScalar.hcast .U128 t) = ok g) (h2 : g = 1#u128) :
    Nat.Coprime (IScalar.hcast .Usize v).val total.val := by
  have h0' : 0 < v.val := by simpa using h0
  have h1' : v.val < t.val := by simpa using h1
  obtain ⟨c1, c2⟩ := cast_keep total ht h0' h1'
  have ht0 : (IScalar.hcast .U128 t).val = total.val := by
    have h64 := usize_lt total
    rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega)]
    · omega
    · simp only [UScalarTy.U128_numBits_eq]
      omega
  have := gcd_spec _ _ hg
  rw [h2, c1, ht0] at this
  rw [Nat.Coprime, c2]
  simpa using this.symm

/-- for **every** `base` (the float), the multiplier is coprime to the number of tasks -/
theorem multiplier_coprime (total : Std.Usize) (base : Std.I128) {a : Std.Usize}
    (h : u2drv.affine_multiplier_from total base = ok a) : Nat.Coprime a.val total.val ∨ total.val = 0 := by
  unfold u2drv.affine_multiplier_from at h
  split at h
  · rename_i h1
    have h1' : total.val ≤ 1 := by simpa using h1
    simp only [ok.injEq] at h
    subst h
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 h1' with e | e
    · exact Or.inr e
    · left
      simp [e]
  · obtain ⟨t, ht', h⟩ := bind_eq_ok h
    have ht : t.val = total.val := by
      simp only [lift, ok.injEq] at ht'
      have h64 := usize_lt total
      rw [← ht', UScalar.hcast_val_eq]
      apply Int.bmod_eq_of_le
      · simp only [IScalarTy.I128_numBits_eq]; omega
      · simp only [IScalarTy.I128_numBits_eq]; omega
    left
    unfold u2drv.affine_multiplier_from_loop at h
    refine loop_ok_inv (fun off => u2drv.affine_multiplier_from_loop.body base t off)
      (fun _ => True) (fun y => Nat.Coprime y.val total.val) ?_ _ a trivial h
    intro off cf _ hb
    let G : ControlFlow Std.I128 Std.Usize → Prop := fun cf => ∀ y, cf = .done y → Nat.Coprime y.val total.val
    have key : G cf := by
      -- the two ways on: give up with 1, or take the next offset
      have step : ∀ cf, (do
            let off1 ← off + 1#i128
            if off1 > t then ok (done 1#usize) else ok (cont off1)) = ok cf →
          G cf := by
        intro cf hc y e
        subst e
        obtain ⟨o, -, hc⟩ := bind_eq_ok hc
        split at hc
        · simp only [ok.injEq, done.injEq] at hc
          subst hc
          simp
        · simp at hc
      -- the exit through a candidate
      have cand : ∀ (v : Std.I128) (rest : Result (ControlFlow Std.I128 Std.Usize)),
          v > 0#i128 → v < t → (∀ cf, rest = ok cf →
            G cf) → ∀ cf, (do
            let i ← lift (IScalar.hcast .U128 v)
            let i1 ← lift (IScalar.hcast .U128 t)
            let i2 ← u2drv.gcd_u128 i i1
            if i2 = 1#u128
            then let i3 ← lift (IScalar.hcast .Usize v)
                 ok (done i3)
            else rest) = ok cf →
          G cf := by
        intro v rest h0 h1 hrest cf hc
        obtain ⟨x, hx, hc1⟩ := bind_eq_ok hc
        obtain ⟨y, hy, hc2⟩ := bind_eq_ok hc1
        obtain ⟨g, hg, hc3⟩ := bind_eq_ok hc2
        simp only [lift, ok.injEq] at hx hy
        rw [← hx, ← hy] at hg
        split at hc3
        · rename_i h2
          obtain ⟨z, hz, hc4⟩ := bind_eq_ok hc3
          simp only [lift, ok.injEq] at hz hc4
          rw [← hc4, ← hz]
          intro y e
          cases e
          exact exit_ok total ht h0 h1 hg h2
        · exact hrest cf hc3
      unfold u2drv.affine_multiplier_from_loop.body at hb
      split at hb
      · split at hb
        · rename_i hv
          split at hb
          · rename_i hv'
            exact cand _ _ hv hv' step cf hb
          · exact step cf hb
        · exact step cf hb
      · obtain ⟨hi, -, hb⟩ := bind_eq_ok hb
        -- the second candidate, `base - off`, and then the next offset
        have low : ∀ cf, (do
              let lo ← base - off
              if lo > 0#i128 then
                if lo < t then
                  let i3 ← lift (IScalar.hcast .U128 lo)
                  let i4 ← lift (IScalar.hcast .U128 t)
                  let i5 ← u2drv.gcd_u128 i3 i4
                  if i5 = 1#u128
                  then let i6 ← lift (IScalar.hcast .Usize lo)
                       ok (done i6)
                  else
                    let off1 ← off + 1#i128
                    if off1 > t then ok (done 1#usize) else ok (cont off1)
                else
                  let off1 ← off + 1#i128
                  if off1 > t then ok (done 1#usize) else ok (cont off1)
              else
                let off1 ← off + 1#i128
                if off1 > t then ok (done 1#usize) else ok (cont off1)) = ok cf →
            G cf := by
          intro cf hc
          obtain ⟨lo, -, hc⟩ := bind_eq_ok hc
          split at hc
          · rename_i hv
            split at hc
            · rename_i hv'
              exact cand _ _ hv hv' step cf hc
            · exact step cf hc
          · exact step cf hc
        split at hb
        · rename_i hv
          split at hb
          · rename_i hv'
            exact cand _ _ hv hv' low cf hb
          · exact low cf hb
        · exact low cf hb
    cases cf with
    | cont _ => trivial
    | done y => exact key y rfl

/-- `map_task_idx` is `i ↦ A * i mod T` -/
theorem map_task_idx_spec (i total a : Std.Usize) (hi : i.val < total.val) {r : Std.Usize}
    (h : u2drv.map_task_idx i total a .AffinePhiV1 = ok r) : r.val = (a.val * i.val) % total.val := by
  unfold u2drv.map_task_idx at h
  simp only at h
  split at h
  · rename_i h1
    have h1' : total.val ≤ 1 := by simpa using h1
    simp only [ok.injEq] at h
    subst h
    have : total.val = 1 := by omega
    simp [this, Nat.mod_one]
  · have up : ∀ x : Std.Usize, (UScalar.cast .U128 x).val = x.val := fun x => by
      have := usize_lt x
      exact UScalar.cast_val_mod_pow_of_inBounds_eq .U128 x (by simp only [UScalarTy.U128_numBits_eq]; omega)
    obtain ⟨x, hx, h1⟩ := bind_eq_ok h
    obtain ⟨y, hy, h2⟩ := bind_eq_ok h1
    obtain ⟨m, hm, h3⟩ := bind_eq_ok h2
    obtain ⟨z, hz, h4⟩ := bind_eq_ok h3
    simp only [lift, ok.injEq] at hx hy hz
    rw [← hx, ← hy] at hm
    rw [← hz] at h4
    have hprod : (UScalar.cast .U128 a).val * (UScalar.cast .U128 i).val ≤ U128.max := by
      rw [up, up]
      have h1 := usize_lt a
      have h2 := usize_lt i
      have := Nat.mul_le_mul (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h1)) (Nat.le_of_lt_succ (Nat.lt_succ_of_lt h2))
      have e : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
      have : a.val * i.val ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := Nat.mul_le_mul (by omega) (by omega)
      omega
    have hmv : m.val = a.val * i.val := by
      have := ok_of_spec (U128.mul_spec hprod) hm
      rw [this, up, up]
    obtain ⟨q, hq, h5⟩ := bind_eq_ok h4
    have hT0 : (UScalar.cast .U128 total).val ≠ 0 := by rw [up]; omega
    have hqv : q.val = (a.val * i.val) % total.val := by
      have := ok_of_spec (UScalar.rem_spec m hT0) hq
      rw [this, hmv, up]
    simp only [ok.injEq] at h5
    rw [← h5]
    have hlt : q.val < total.val := by rw [hqv]; exact Nat.mod_lt _ (by omega)
    have hT := total.hBounds
    rw [UScalar.cast_val_mod_pow_of_inBounds_eq .Usize q (by
      simp only [UScalarTy.Usize_numBits_eq] at hT ⊢; omega), hqv]

/-- **the permutation of the driver is a bijection of the task indices** -/
theorem driver_perm_bijective (total : Std.Usize) (base : Std.I128) {a : Std.Usize} (hT : 0 < total.val)
    (h : u2drv.affine_multiplier_from total base = ok a) :
    Function.Bijective (RangeCover.affinePerm total.val a.val hT) := by
  have hc : Nat.Coprime a.val total.val := (multiplier_coprime total base h).resolve_right (by omega)
  exact ⟨RangeCover.affinePerm_injective hT hc, RangeCover.affinePerm_surjective hT hc⟩

theorem packTask_append_singleton (p : List Nat) (d : Nat) (h : ∀ x ∈ p, x < 8) :
    Driver.packTask (p ++ [d]) = Driver.packTask p + d * 8 ^ p.length := by
  induction p with
  | nil => simp [Driver.packTask]
  | cons x p ih =>
    have hx : x < 8 := h x (by simp)
    have hp : ∀ y ∈ p, y < 8 := fun y hy => h y (List.mem_cons_of_mem _ hy)
    rw [List.cons_append, Driver.packTask_cons hx, Driver.packTask_cons hx, ih hp, List.length_cons, Nat.pow_succ]
    rw [Nat.mul_add, ← Nat.mul_assoc, Nat.mul_comm 8 d, Nat.mul_assoc, Nat.mul_comm 8 (8 ^ p.length)]
    omega

/-- the letters of a prefix as naturals -/
abbrev letters (l : List Std.I32) : List Nat := l.map fun d => d.val.toNat

theorem pack_spec (p : Slice Std.I32) {v : Std.U64} (h : u2drv.pack p = ok v) (hl : p.val.length ≤ 21) :
    (∀ d ∈ p.val, 0 ≤ d.val ∧ d.val < 6) ∧ v.val = Driver.packTask (p.val.map fun d => d.val.toNat) := by
  unfold u2drv.pack u2drv.pack_loop at h
  refine loop_ok_inv (fun s => u2drv.pack_loop.body p s.1 s.2)
    (fun s => s.2.val ≤ p.val.length ∧ (∀ d ∈ p.val.take s.2.val, 0 ≤ d.val ∧ d.val < 6) ∧
      s.1.val = Driver.packTask (letters (p.val.take s.2.val)))
    (fun y => (∀ d ∈ p.val, 0 ≤ d.val ∧ d.val < 6) ∧ y.val = Driver.packTask (letters p.val))
    ?_ (0#u64, 0#usize) v ⟨by simp, by simp, by simp [Driver.packTask]⟩ h
  rintro ⟨w, i⟩ cf ⟨hile, hall, hw⟩ hb
  dsimp only at hile hall hw
  simp only [u2drv.pack_loop.body] at hb
  split at hb
  · rename_i hlt
    have hlt' : i.val < p.val.length := by simpa [Slice.len_val] using hlt
    obtain ⟨d, hd, hb⟩ := bind_eq_ok hb
    have hdv := ok_of_spec (Slice.index_usize_spec p i (by simpa using hlt')) hd
    obtain ⟨⟨⟩, h0, hb⟩ := bind_eq_ok hb
    obtain ⟨⟨⟩, h6, hb⟩ := bind_eq_ok hb
    have d0 : 0 ≤ d.val := by simpa using (massert_ok _).1 h0
    have d6 : d.val < 6 := by simpa using (massert_ok _).1 h6
    obtain ⟨c, hc, hb⟩ := bind_eq_ok hb
    simp only [lift, ok.injEq] at hc
    subst hc
    have hcv : (IScalar.hcast .U64 d).val = d.val.toNat := by
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt d0]
      simp only [UScalarTy.U64_numBits_eq]; omega
    obtain ⟨k, hk, hb⟩ := bind_eq_ok hb
    have hkv : k.val = 3 * i.val := by
      have hmax : (3#usize).val * i.val ≤ Usize.max := by
        have : 63 ≤ Usize.max := by scalar_tac
        rw [show (3#usize).val = 3 from rfl]
        omega
      have := ok_of_spec (Usize.mul_spec hmax) hk
      simpa using this
    obtain ⟨sh, hsh, hb⟩ := bind_eq_ok hb
    have hi20 : i.val ≤ 20 := by omega
    have hfit : d.val.toNat <<< (3 * i.val) < 2 ^ 64 := by
      rw [Nat.shiftLeft_eq]
      calc d.val.toNat * 2 ^ (3 * i.val) < 8 * 2 ^ (3 * i.val) :=
            Nat.mul_lt_mul_of_pos_right (by omega) (Nat.two_pow_pos _)
        _ = 2 ^ (3 * i.val + 3) := by rw [Nat.pow_add]; omega
        _ ≤ 2 ^ 64 := Nat.pow_le_pow_right (by omega) (by omega)
    have hshv : sh.val = d.val.toNat <<< (3 * i.val) := by
      have := (ok_of_spec (UScalar.ShiftLeft_spec (IScalar.hcast .U64 d) k _ (by
        simp only [UScalarTy.U64_numBits_eq]; omega) rfl) hsh).1
      rw [this, hcv, hkv, Nat.mod_eq_of_lt]
      simpa [U64.size, U64.numBits, UScalar.size] using hfit
    obtain ⟨o, ho, hb⟩ := bind_eq_ok hb
    simp only [lift, ok.injEq] at ho
    subst ho
    obtain ⟨j, hj, hb⟩ := bind_eq_ok hb
    have hjv : j.val = i.val + 1 := by
      have hmax : i.val + (1#usize).val ≤ Usize.max := by
        have : 63 ≤ Usize.max := by scalar_tac
        rw [show (1#usize).val = 1 from rfl]
        omega
      have := ok_of_spec (Usize.add_spec hmax) hj
      simpa using this
    simp only [ok.injEq] at hb
    subst hb
    have htake : p.val.take j.val = p.val.take i.val ++ [d] := by
      rw [hjv, List.take_succ_eq_append_getElem hlt', ← hdv]
    refine ⟨show j.val ≤ p.val.length by omega, ?_, ?_⟩
    · show ∀ x ∈ p.val.take j.val, 0 ≤ x.val ∧ x.val < 6
      rw [htake]
      intro x hx
      rcases List.mem_append.1 hx with hx | hx
      · exact hall x hx
      · rw [List.mem_singleton.1 hx]; exact ⟨d0, d6⟩
    · show (w ||| sh).val = Driver.packTask (letters (p.val.take j.val))
      have h8 : ∀ x ∈ letters (p.val.take i.val), x < 8 := by
        intro x hx
        obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
        have := hall y hy
        omega
      have hlen : (letters (p.val.take i.val)).length = i.val := by
        simp [letters, Nat.min_eq_left hile]
      have hwlt : w.val < 2 ^ (3 * i.val) := by
        have := Driver.packTask_lt _ h8
        rw [hlen, ← hw] at this
        rwa [Nat.pow_mul]
      have e : letters (p.val.take j.val) = letters (p.val.take i.val) ++ [d.val.toNat] := by
        rw [htake]; simp [letters]
      rw [e, packTask_append_singleton _ _ h8, hlen, ← hw, UScalar.val_or, hshv, Nat.or_comm,
        ← Nat.shiftLeft_add_eq_or_of_lt hwlt, Nat.shiftLeft_eq, Nat.pow_mul]
      exact Nat.add_comm _ _
  · rename_i hlt
    have hlt' : p.val.length ≤ i.val := by simpa [Slice.len_val] using hlt
    simp only [ok.injEq] at hb
    subst hb
    rw [List.take_of_length_le hlt'] at hall hw
    exact ⟨hall, hw⟩

/-- **what the driver passes to `run_prefix` is the collected prefix** -/
theorem unpack_pack (p : Slice Std.I32) {v : Std.U64} (h : u2drv.pack p = ok v) (hl : p.val.length ≤ 21)
    (len : Std.Usize) (hlen : len.val = p.val.length) {buf : Std.Array Std.I32 21#usize}
    (hb : u2drv.unpack v len = ok buf) : buf.val.take len.val = p.val := by
  obtain ⟨hd, hv⟩ := pack_spec p h hl
  have h8 : ∀ x ∈ letters p.val, x < 8 := by
    intro x hx
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hx
    have := hd y hy
    omega
  -- the digits of `v` are the letters of `p`
  have hdig : ∀ j (hj : j < p.val.length), (v.val >>> (3 * j)) &&& 7 = (p.val[j]).val.toNat := by
    intro j hj
    have e := Driver.unpack_pack (letters p.val) h8
    rw [← hv] at e
    have := congrArg (fun l => l[j]?) e
    simpa [Driver.unpackTask, letters, hj] using this
  unfold u2drv.unpack u2drv.unpack_loop at hb
  refine loop_ok_inv (fun s => u2drv.unpack_loop.body v len s.1 s.2)
    (fun s => s.2.val ≤ len.val ∧ s.1.val.take s.2.val = p.val.take s.2.val)
    (fun y => y.val.take len.val = p.val)
    ?_ (Array.repeat 21#usize 0#i32, 0#usize) buf ⟨by simp, by simp⟩ hb
  rintro ⟨b, i⟩ cf ⟨hile, hpre⟩ hbody
  dsimp only at hile hpre
  simp only [u2drv.unpack_loop.body] at hbody
  split at hbody
  · rename_i hlt
    have hlt' : i.val < len.val := by simpa using hlt
    have hip : i.val < p.val.length := by omega
    obtain ⟨k, hk, hbody⟩ := bind_eq_ok hbody
    have hkv : k.val = 3 * i.val := by
      have hmax : (3#usize).val * i.val ≤ Usize.max := by
        have : 63 ≤ Usize.max := by scalar_tac
        rw [show (3#usize).val = 3 from rfl]
        omega
      have := ok_of_spec (Usize.mul_spec hmax) hk
      simpa using this
    obtain ⟨sh, hsh, hbody⟩ := bind_eq_ok hbody
    have hshv : sh.val = v.val >>> (3 * i.val) := by
      have hk64 : k.val < UScalarTy.U64.numBits := by
        simp only [UScalarTy.U64_numBits_eq]; omega
      have := ok_of_spec (UScalar.ShiftRight_spec v k hk64) hsh
      rw [this.1, hkv]
    obtain ⟨m, hm, hbody⟩ := bind_eq_ok hbody
    simp only [lift, ok.injEq] at hm
    subst hm
    have hand : (sh &&& 7#u64).val = (p.val[i.val]).val.toNat := by
      rw [UScalar.val_and, hshv, ← hdig i.val hip]
      rfl
    have hletter := hd _ (List.getElem_mem hip)
    have hcast : UScalar.hcast .I32 (sh &&& 7#u64) = p.val[i.val] := by
      apply IScalar.eq_of_val_eq
      rw [UScalar.hcast_val_eq, hand, Int.toNat_of_nonneg hletter.1]
      apply Int.bmod_eq_of_le
      · simp only [IScalarTy.I32_numBits_eq]; omega
      · simp only [IScalarTy.I32_numBits_eq]; omega
    obtain ⟨m2, hm2, hbody⟩ := bind_eq_ok hbody
    simp only [lift, ok.injEq] at hm2
    rw [hcast] at hm2
    subst hm2
    obtain ⟨c, hc, hbody⟩ := bind_eq_ok hbody
    have hblen : b.val.length = 21 := by simp
    have hcv := ok_of_spec (Array.update_spec b i p.val[i.val] (by simp; omega)) hc
    obtain ⟨j, hj, hbody⟩ := bind_eq_ok hbody
    have hjv : j.val = i.val + 1 := by
      have hmax : i.val + (1#usize).val ≤ Usize.max := by
        have : 63 ≤ Usize.max := by scalar_tac
        rw [show (1#usize).val = 1 from rfl]
        omega
      have := ok_of_spec (Usize.add_spec hmax) hj
      simpa using this
    simp only [ok.injEq] at hbody
    subst hbody
    refine ⟨show j.val ≤ len.val by omega, ?_⟩
    show c.val.take j.val = p.val.take j.val
    have hib : i.val < (b.val.set i.val p.val[i.val]).length := by
      rw [List.length_set]; omega
    rw [hcv, Array.set_val_eq, hjv, List.take_succ_eq_append_getElem hib,
      List.take_succ_eq_append_getElem hip, List.take_set_of_le (Nat.le_refl _), hpre, List.getElem_set_self]
  · rename_i hlt
    have hlt' : len.val ≤ i.val := by simpa using hlt
    have e : i.val = len.val := by omega
    simp only [ok.injEq] at hbody
    subst hbody
    rw [e] at hpre
    show b.val.take len.val = p.val
    rw [hpre, List.take_of_length_le (by omega)]

end U2rs.Drv
