import U2rs.Funs

/-! # `update2` split at the tau stage (surface A)

`update2` is one generated do-block. To prove it in stages, `upd2Tail` names everything after the tau
stage (the `npend` update, `obs_fine_from`, `aot_ok`, `tour_ok`, the walk), and `update2Split` is `update2`
with that part replaced by a call to `upd2Tail`. `update2_eq_split` says the two are equal (by `rfl`).
A proof of `update2` can then `rw [update2_eq_split]`, go through the prefix, and finish with a separate
lemma about `upd2Tail`. -/

open Aeneas Aeneas.Std Result u2rs

namespace U2rs

/-- the part of `update2` after the tau stage -/
def upd2Tail (self4 : search.Search) (t nn4 : Std.Usize) (r1 : Std.I32) : Result (Bool × search.Search) := do
  let a1 ← Array.update self4.npend t nn4
  let b ←
    search.Search.obs_fine_from { self4 with npend := a1 } t 0#usize
      nn4 r1
  if b
  then
    if self4.c.aot
    then
      let (b1, self5) ←
        search.Search.aot_ok { self4 with npend := a1 } t nn4
      if b1
      then
        let (_, index_mut_back) ← Array.index_mut_usize self5.nwit t
        if self5.c.tour
        then
          if nn4 >= 2#usize
          then
            let a2 := index_mut_back 0#usize
            let (b2, self6) ←
              search.Search.tour_ok { self5 with nwit := a2 } t
                self5.hd t nn4 r1
            if b2
            then
              if self6.c.walk
              then
                if r1 >= self6.c.walk_lo
                then
                  if r1 <= self6.c.walk_hi
                  then
                    let (b3, self7) ←
                      gw3.Search.gwalk3 self6 r1 t nn4
                    if b3
                    then ok (false, self7)
                    else ok (true, self7)
                  else ok (true, self6)
                else ok (true, self6)
              else ok (true, self6)
            else ok (false, self6)
          else
            if self5.c.walk
            then
              if r1 >= self5.c.walk_lo
              then
                if r1 <= self5.c.walk_hi
                then
                  let a2 := index_mut_back 0#usize
                  let (b2, self6) ←
                    gw3.Search.gwalk3 { self5 with nwit := a2 } r1 t
                      nn4
                  if b2
                  then ok (false, self6)
                  else ok (true, self6)
                else
                  let a2 := index_mut_back 0#usize
                  ok (true, { self5 with nwit := a2 })
              else
                let a2 := index_mut_back 0#usize
                ok (true, { self5 with nwit := a2 })
            else
              let a2 := index_mut_back 0#usize
              ok (true, { self5 with nwit := a2 })
        else
          if self5.c.walk
          then
            if r1 >= self5.c.walk_lo
            then
              if r1 <= self5.c.walk_hi
              then
                let a2 := index_mut_back 0#usize
                let (b2, self6) ←
                  gw3.Search.gwalk3 { self5 with nwit := a2 } r1 t nn4
                if b2
                then ok (false, self6)
                else ok (true, self6)
              else
                let a2 := index_mut_back 0#usize
                ok (true, { self5 with nwit := a2 })
            else
              let a2 := index_mut_back 0#usize
              ok (true, { self5 with nwit := a2 })
          else
            let a2 := index_mut_back 0#usize
            ok (true, { self5 with nwit := a2 })
      else ok (false, self5)
    else
      let (_, index_mut_back) ← Array.index_mut_usize self4.nwit t
      if self4.c.tour
      then
        if nn4 >= 2#usize
        then
          let a2 := index_mut_back 0#usize
          let (b1, self5) ←
            search.Search.tour_ok
              { self4 with npend := a1, nwit := a2 } t self4.hd t nn4
              r1
          if b1
          then
            if self5.c.walk
            then
              if r1 >= self5.c.walk_lo
              then
                if r1 <= self5.c.walk_hi
                then
                  let (b2, self6) ← gw3.Search.gwalk3 self5 r1 t nn4
                  if b2
                  then ok (false, self6)
                  else ok (true, self6)
                else ok (true, self5)
              else ok (true, self5)
            else ok (true, self5)
          else ok (false, self5)
        else
          if self4.c.walk
          then
            if r1 >= self4.c.walk_lo
            then
              if r1 <= self4.c.walk_hi
              then
                let a2 := index_mut_back 0#usize
                let (b1, self5) ←
                  gw3.Search.gwalk3
                    { self4 with npend := a1, nwit := a2 } r1 t nn4
                if b1
                then ok (false, self5)
                else ok (true, self5)
              else
                let a2 := index_mut_back 0#usize
                ok (true, { self4 with npend := a1, nwit := a2 })
            else
              let a2 := index_mut_back 0#usize
              ok (true, { self4 with npend := a1, nwit := a2 })
          else
            let a2 := index_mut_back 0#usize
            ok (true, { self4 with npend := a1, nwit := a2 })
      else
        if self4.c.walk
        then
          if r1 >= self4.c.walk_lo
          then
            if r1 <= self4.c.walk_hi
            then
              let a2 := index_mut_back 0#usize
              let (b1, self5) ←
                gw3.Search.gwalk3
                  { self4 with npend := a1, nwit := a2 } r1 t nn4
              if b1
              then ok (false, self5)
              else ok (true, self5)
            else
              let a2 := index_mut_back 0#usize
              ok (true, { self4 with npend := a1, nwit := a2 })
          else
            let a2 := index_mut_back 0#usize
            ok (true, { self4 with npend := a1, nwit := a2 })
        else
          let a2 := index_mut_back 0#usize
          ok (true, { self4 with npend := a1, nwit := a2 })
  else ok (false, { self4 with npend := a1 })

/-- `update2` with its tail replaced by `upd2Tail` -/
def update2Split
  (self : search.Search) (side : Std.I32) (li : Std.I32) (nx : Std.I32)
  (ofa : Std.I32) (ola : Std.I32) (r1 : Std.I32) :
  Result (Bool × search.Search)
  := do
  let i ← self.nh + self.nt
  let t ← lift (IScalar.hcast .Usize i)
  let a ← Array.update self.gw.wi_ok t false
  let i1 ← t - 1#usize
  let no ← Array.index_usize self.npend i1
  let i2 ← cfg.cx nx
  let i3 ← i2 + 32#i32
  let nxb ← 1#u64 <<< i3
  let i4 ← cfg.cy nx
  let i5 ← i4 + 32#i32
  let nyb ← 1#u64 <<< i5
  let i6 ← cfg.cz nx
  let i7 ← i6 + 32#i32
  let nzb ← 1#u64 <<< i7
  let (v, nn) ←
    search.Search.update2_loop self.c self.allowed self.occ self.cinf 
      self.pb self.lb self.nh self.nt self.cnt self.fa self.la self.obs
      self.nobs self.pend self.npend self.ws self.nwit self.tour_giveup 
      self.st self.red self.out self.hd self.tl self.tst self.zr4 self.rayidx
      self.tk self.crs self.cmn self.cmx self.cdef self.nlo self.nhi 
      self.badl self.runm self.aot_l self.occ_clean self.dirs self.pos
      self.code self.split_depth self.replay_len self.replay self.collect_on
      self.collected self.gw.gh_ep self.gw.ghh self.gw.gct self.gw.w_m
      self.gw.w_k self.gw.w_r self.gw.w_tx self.gw.w_ty self.gw.w_tz
      self.gw.w_full self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_cell
      self.gw.w_st self.gw.w_cov self.gw.w_ob self.gw.w_states self.gw.w_hins
      self.gw.w_cins self.gw.w_hdp self.gw.w_nv self.gw.w_d self.gw.w_bv
      self.gw.w_br self.gw.w_brok self.gw.w_f self.gw.w_ne self.gw.w_ex
      self.gw.w_ey self.gw.w_ez self.gw.w_ne2 self.gw.w_fx self.gw.w_fy
      self.gw.w_fz self.gw.w_f2 self.gw.wc_l self.gw.wc_h self.gw.wc_bmn
      self.gw.wc_bmx self.gw.wg_ep self.gw.wg_epc self.gw.wi_c self.gw.wi_l
      self.gw.wi_dead a self.gw.cand_row self.gw.cand_off self.gw.cand_len
      self.gw.cand_t self.gw.wpc self.gw.w_fl self.gw.w_dead1 self.gw.w_cl
      self.gw.cell_c self.gw.w_ncl self.gw.w3_t0 self.gw.w3_t1 self.gw.msk
      self.gw.keep self.gw.ksz self.scr nx t no 0#usize nxb nyb nzb 0#usize
  let e ←
    search.Search.lt { self with pend := v, gw := { self.gw with wi_ok := a } }
      li
  let ((ok1, nn1), self1) ←
    search.Search.upd_curtain
      { self with pend := v, gw := { self.gw with wi_ok := a } } side li ofa
      ola t nn e
  if ok1
  then
    let ((ok2, nn2), self2) ← search.Search.upd_psi self1 side li nx t nn1 e
    if ok2
    then
      let ((ok3, nn3), self3) ← search.Search.upd_crank self2 side li t nn2 e
      if ok3
      then
        let ((ok4, nn4), self4) ← search.Search.upd_tau self3 t r1 nn3
        if ok4
        then
          upd2Tail self4 t nn4 r1
        else ok (false, self4)
      else ok (false, self3)
    else ok (false, self2)
  else ok (false, self1)

theorem update2_eq_split (self : search.Search) (side li nx ofa ola r1 : Std.I32) :
    search.Search.update2 self side li nx ofa ola r1 = update2Split self side li nx ofa ola r1 := by
  rfl

/-- the middle of `update2`: the `lt` read, curtain, psi, crank and tau, then `upd2Tail`. Its free
    variables are the inputs of `update2` and the values `t`, `a`, `v`, `nn` computed by the prefix. -/
def upd2Mid (self : search.Search) (side li nx ofa ola r1 : Std.I32) (t : Std.Usize)
    (a : Std.Array Bool 58#usize) (v : alloc.vec.Vec (Std.Array Std.I32 224#usize)) (nn : Std.Usize) :
    Result (Bool × search.Search) := do
  let e ←
    search.Search.lt { self with pend := v, gw := { self.gw with wi_ok := a } }
      li
  let ((ok1, nn1), self1) ←
    search.Search.upd_curtain
      { self with pend := v, gw := { self.gw with wi_ok := a } } side li ofa
      ola t nn e
  if ok1
  then
    let ((ok2, nn2), self2) ← search.Search.upd_psi self1 side li nx t nn1 e
    if ok2
    then
      let ((ok3, nn3), self3) ← search.Search.upd_crank self2 side li t nn2 e
      if ok3
      then
        let ((ok4, nn4), self4) ← search.Search.upd_tau self3 t r1 nn3
        if ok4
        then
          upd2Tail self4 t nn4 r1
        else ok (false, self4)
      else ok (false, self3)
    else ok (false, self2)
  else ok (false, self1)

/-- `update2` with everything after the filter loop replaced by `upd2Mid` -/
def update2Split2
  (self : search.Search) (side : Std.I32) (li : Std.I32) (nx : Std.I32)
  (ofa : Std.I32) (ola : Std.I32) (r1 : Std.I32) :
  Result (Bool × search.Search)
  := do
  let i ← self.nh + self.nt
  let t ← lift (IScalar.hcast .Usize i)
  let a ← Array.update self.gw.wi_ok t false
  let i1 ← t - 1#usize
  let no ← Array.index_usize self.npend i1
  let i2 ← cfg.cx nx
  let i3 ← i2 + 32#i32
  let nxb ← 1#u64 <<< i3
  let i4 ← cfg.cy nx
  let i5 ← i4 + 32#i32
  let nyb ← 1#u64 <<< i5
  let i6 ← cfg.cz nx
  let i7 ← i6 + 32#i32
  let nzb ← 1#u64 <<< i7
  let (v, nn) ←
    search.Search.update2_loop self.c self.allowed self.occ self.cinf 
      self.pb self.lb self.nh self.nt self.cnt self.fa self.la self.obs
      self.nobs self.pend self.npend self.ws self.nwit self.tour_giveup 
      self.st self.red self.out self.hd self.tl self.tst self.zr4 self.rayidx
      self.tk self.crs self.cmn self.cmx self.cdef self.nlo self.nhi 
      self.badl self.runm self.aot_l self.occ_clean self.dirs self.pos
      self.code self.split_depth self.replay_len self.replay self.collect_on
      self.collected self.gw.gh_ep self.gw.ghh self.gw.gct self.gw.w_m
      self.gw.w_k self.gw.w_r self.gw.w_tx self.gw.w_ty self.gw.w_tz
      self.gw.w_full self.gw.w_x self.gw.w_y self.gw.w_z self.gw.w_cell
      self.gw.w_st self.gw.w_cov self.gw.w_ob self.gw.w_states self.gw.w_hins
      self.gw.w_cins self.gw.w_hdp self.gw.w_nv self.gw.w_d self.gw.w_bv
      self.gw.w_br self.gw.w_brok self.gw.w_f self.gw.w_ne self.gw.w_ex
      self.gw.w_ey self.gw.w_ez self.gw.w_ne2 self.gw.w_fx self.gw.w_fy
      self.gw.w_fz self.gw.w_f2 self.gw.wc_l self.gw.wc_h self.gw.wc_bmn
      self.gw.wc_bmx self.gw.wg_ep self.gw.wg_epc self.gw.wi_c self.gw.wi_l
      self.gw.wi_dead a self.gw.cand_row self.gw.cand_off self.gw.cand_len
      self.gw.cand_t self.gw.wpc self.gw.w_fl self.gw.w_dead1 self.gw.w_cl
      self.gw.cell_c self.gw.w_ncl self.gw.w3_t0 self.gw.w3_t1 self.gw.msk
      self.gw.keep self.gw.ksz self.scr nx t no 0#usize nxb nyb nzb 0#usize
  upd2Mid self side li nx ofa ola r1 t a v nn

theorem update2_eq_split2 (self : search.Search) (side li nx ofa ola r1 : Std.I32) :
    search.Search.update2 self side li nx ofa ola r1 = update2Split2 self side li nx ofa ola r1 := by
  rfl

end U2rs
