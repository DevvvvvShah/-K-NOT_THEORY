//! The GW3 walk bound (-walk LO HI) with the production sub-options -gwv 1 -walkc 2 -pre1 -w3ent 2 -w3nb 4 -w3inc 2.
//! Mirrors the GW3 block of enum_u.cpp (gwalk3, w3_dfsc, w_prepBv, w_hv, wit_pass, wit_genuine, ...).
//! The AVX2 int16 vectors of the C++ are replaced by loops over padded int16 arrays (same values).

use crate::cfg::*;
use crate::search::*;

const WINF: i16 = 16000;

/// Loop state of wit_genuine (see wg_step).
pub struct WgState {
    pub i: i32,
    pub l1: i32,
    pub l2: i32,
    pub sc: [i32; 3],
    pub ok: bool,
    pub done: bool,
}

/// Loop state of wit_pass (see wp_step).
pub struct WpState {
    pub i: i32,
    pub l1: i32,
    pub l2: i32,
    pub mask: u32,
    pub a: u32,
    pub res: i32,
}

/// GW3 scratch state (the C++ members w_*, wc_*, wi*, gh*, ... of struct Search).
pub struct Gw {
    pub gh_ep: u32,
    pub ghh: Vec<u64>,
    pub gct: Vec<XE>,
    pub w_m: usize,
    pub w_k: usize,
    pub w_r: i32,
    pub w_tx: i32,
    pub w_ty: i32,
    pub w_tz: i32,
    pub w_full: u32,
    pub w_x: V16,
    pub w_y: V16,
    pub w_z: V16,
    pub w_cell: [i32; 64],
    pub w_st: [i32; 64],
    pub w_cov: [u16; 64],
    pub w_ob: [u64; GWKMAX],
    pub w_states: u64,
    pub w_hins: i32,
    pub w_cins: i32,
    pub w_hdp: bool,
    pub w_nv: usize,
    pub w_d: Vec<V16>,
    pub w_bv: Vec<V16>,
    pub w_br: Vec<V16>,
    pub w_brok: [bool; GWKN],
    pub w_f: [V16; 6],
    pub w_ne: usize,
    pub w_ex: [i16; 16],
    pub w_ey: [i16; 16],
    pub w_ez: [i16; 16],
    pub w_ne2: usize,
    pub w_fx: [[i16; 16]; 2],
    pub w_fy: [[i16; 16]; 2],
    pub w_fz: [[i16; 16]; 2],
    pub w_f2: [i32; 30],
    pub wc_l: [[i32; GWKN]; 3],
    pub wc_h: [[i32; GWKN]; 3],
    /// per axis and obligation: least / greatest site coordinate (wc_prep)
    pub wc_bmn: [[i32; GWKMAX]; 3],
    pub wc_bmx: [[i32; GWKMAX]; 3],
    pub wg_ep: Vec<u32>,
    pub wg_epc: u32,
    pub wi_c: Vec<[i32; XN]>,
    pub wi_l: [i32; XN],
    pub wi_dead: [u32; XN],
    pub wi_ok: [bool; XN],
    pub cand_row: usize,
    pub cand_off: usize,
    pub cand_len: i32,
    pub cand_t: i32,
    pub wpc: [i32; XN],
    pub w_fl: i32,
    pub w_dead1: u32,
    pub w_cl: [i32; 64],
    /// Distinct obligation sites collected by gw_collect (C++: the local `cell`).
    pub cell_c: [i32; 64],
    pub w_ncl: usize,
    pub w3_t0: i32,
    pub w3_t1: i32,
    pub msk: [u64; PW],
    pub keep: [u64; PW],
    pub ksz: [i32; PW],
    /// -gwsel: per kept obligation c(o) (min over its sites of mdist(hd,s)+mdist(s,tl)), its nearest-to-path site,
    /// and its Manhattan distance to the nearest-to-path sites already taken (gw_select).
    pub kc: [i32; PW],
    pub kns: [i32; PW],
    pub kdm: [i32; PW],
}

impl Gw {
    pub fn new() -> Gw {
        Gw {
            gh_ep: 0,
            ghh: Vec::new(),
            gct: Vec::new(),
            w_m: 0,
            w_k: 0,
            w_r: 0,
            w_tx: 0,
            w_ty: 0,
            w_tz: 0,
            w_full: 0,
            w_x: [[0; 16]; 4],
            w_y: [[0; 16]; 4],
            w_z: [[0; 16]; 4],
            w_cell: [0; 64],
            w_st: [0; 64],
            w_cov: [0; 64],
            w_ob: [0; GWKMAX],
            w_states: 0,
            w_hins: 0,
            w_cins: 0,
            w_hdp: false,
            w_nv: 0,
            w_d: vec![[[0; 16]; 4]; 64],
            w_bv: vec![[[0; 16]; 4]; GWKN],
            w_br: vec![[[0; 16]; 4]; GWKN],
            w_brok: [false; GWKN],
            w_f: [[[0; 16]; 4]; 6],
            w_ne: 0,
            w_ex: [1000; 16],
            w_ey: [1000; 16],
            w_ez: [1000; 16],
            w_ne2: 0,
            w_fx: [[0; 16]; 2],
            w_fy: [[0; 16]; 2],
            w_fz: [[0; 16]; 2],
            w_f2: [0; 30],
            wc_l: [[0; GWKN]; 3],
            wc_h: [[0; GWKN]; 3],
            wc_bmn: [[0; GWKMAX]; 3],
            wc_bmx: [[0; GWKMAX]; 3],
            wg_ep: Vec::new(),
            wg_epc: 0,
            wi_c: vec![[0; XN]; XN],
            wi_l: [0; XN],
            wi_dead: [0; XN],
            wi_ok: [false; XN],
            cand_row: 0,
            cand_off: 0,
            cand_len: 0,
            cand_t: -1,
            wpc: [0; XN],
            w_fl: 0,
            w_dead1: 0,
            w_cl: [0; 64],
            cell_c: [0; 64],
            w_ncl: 0,
            w3_t0: -1,
            w3_t1: -1,
            msk: [0; PW],
            keep: [0; PW],
            ksz: [0; PW],
            kc: [0; PW],
            kns: [0; PW],
            kdm: [0; PW],
        }
    }
}

#[inline(always)]
fn cle(o: u32, a: u32) -> bool {
    (o & 31) <= (a & 31) && ((o >> 5) & 31) <= ((a >> 5) & 31) && ((o >> 10) & 31) <= ((a >> 10) & 31)
}

impl Search {
    /// w_prep_bv, step 1: zero the unused lanes i .. mp of the site coordinates.
    fn prep_pad(&mut self, w_m: usize, mp: usize) {
        let mut i = w_m;
        while i < mp {
            self.gw.w_x[i >> 4][i & 15] = 0;
            self.gw.w_y[i >> 4][i & 15] = 0;
            self.gw.w_z[i >> 4][i & 15] = 0;
            i += 1;
        }
    }

    /// 1 iff the cell a is free (not occupied by the word) and not the tail end.
    fn free_flag(&self, a: i32) -> i16 {
        if a != self.tl && (self.cinf[a as usize] & 0x80) == 0 {
            1
        } else {
            0
        }
    }

    /// F[u][i] = 1 iff the neighbour of site i in direction u is free and allowed (and not Tl); one
    /// direction u, all sites.
    fn flag_row(&self, u: usize, w_m: usize) -> V16 {
        let mut row: V16 = [[0i16; 16]; 4];
        let mut i = 0;
        while i < w_m {
            let a = self.gw.w_cell[i] + DELTA[u];
            row[i >> 4][i & 15] = self.free_flag(a);
            i += 1;
        }
        row
    }

    /// w_prep_bv, step 2: the six flag rows into w_f.
    fn prep_flags(&mut self, w_m: usize) {
        self.gw.w_f = [self.flag_row(0, w_m), self.flag_row(1, w_m), self.flag_row(2, w_m), self.flag_row(3, w_m), self.flag_row(4, w_m), self.flag_row(5, w_m)];
    }

    /// The distance from site j to the 16 sites of chunk c, for D[j][c]: Manhattan distance plus 2 unless the
    /// walk can leave j and enter the other site in a free direction.
    fn d_chunk(&self, j: usize, c: usize) -> [i16; 16] {
        let xj = self.gw.w_x[j >> 4][j & 15];
        let yj = self.gw.w_y[j >> 4][j & 15];
        let zj = self.gw.w_z[j >> 4][j & 15];
        let fj = [
            self.gw.w_f[0][j >> 4][j & 15],
            self.gw.w_f[1][j >> 4][j & 15],
            self.gw.w_f[2][j >> 4][j & 15],
            self.gw.w_f[3][j >> 4][j & 15],
            self.gw.w_f[4][j >> 4][j & 15],
            self.gw.w_f[5][j >> 4][j & 15],
        ];
        let mut out = [0i16; 16];
        let mut l = 0;
        while l < 16 {
            let dx = self.gw.w_x[c][l] - xj;
            let dy = self.gw.w_y[c][l] - yj;
            let dz = self.gw.w_z[c][l] - zj;
            let ok_e = ((dx > 0) as i16 & fj[0])
                | ((dx < 0) as i16 & fj[1])
                | ((dy > 0) as i16 & fj[2])
                | ((dy < 0) as i16 & fj[3])
                | ((dz > 0) as i16 & fj[4])
                | ((dz < 0) as i16 & fj[5]);
            let ok_x = ((dx < 0) as i16 & self.gw.w_f[0][c][l])
                | ((dx > 0) as i16 & self.gw.w_f[1][c][l])
                | ((dy < 0) as i16 & self.gw.w_f[2][c][l])
                | ((dy > 0) as i16 & self.gw.w_f[3][c][l])
                | ((dz < 0) as i16 & self.gw.w_f[4][c][l])
                | ((dz > 0) as i16 & self.gw.w_f[5][c][l]);
            out[l] = dx.abs() + dy.abs() + dz.abs() + 2 * ((ok_e & ok_x) ^ 1);
            l += 1;
        }
        out
    }

    /// Row j of the site-to-site table D (nv chunks), with D[j][j] = 0.
    fn d_row(&self, j: usize, nv: usize) -> V16 {
        let mut row: V16 = [[0; 16]; 4];
        let mut c = 0;
        while c < nv {
            row[c] = self.d_chunk(j, c);
            c += 1;
        }
        row[j >> 4][j & 15] = 0;
        row
    }

    /// w_prep_bv, step 3: the table D.
    fn prep_d(&mut self, w_m: usize, nv: usize) {
        let mut j = 0;
        while j < w_m {
            self.gw.w_d[j] = self.d_row(j, nv);
            j += 1;
        }
    }

    /// w_prep_bv, step 4: B[0][i] = the start cost of site i (at most 4000).
    fn prep_b0(&mut self, w_m: usize) {
        let mut b0: V16 = [[WINF; 16]; 4];
        let mut i = 0;
        while i < w_m {
            let s = self.gw.w_st[i];
            b0[i >> 4][i & 15] = (if s < 4000 { s } else { 4000 }) as i16;
            i += 1;
        }
        self.gw.w_bv[0] = b0;
    }

    /// acc[l] = min(acc[l], d[l] + v) on the 16 lanes of one chunk.
    fn min_chunk(acc: [i16; 16], d: [i16; 16], v: i16) -> [i16; 16] {
        let mut out = acc;
        let mut l = 0;
        while l < 16 {
            out[l] = out[l].min(d[l] + v);
            l += 1;
        }
        out
    }

    /// One site j of the Held-Karp step for the obligation set s: acc improved by going from j.
    fn bv_site(&self, acc: V16, s: usize, j: usize, nv: usize) -> V16 {
        let cj = self.gw.w_cov[j] as usize;
        let mut acc = acc;
        if cj & s != 0 {
            let v = self.gw.w_bv[s & !cj][j >> 4][j & 15];
            let mut c = 0;
            while c < nv {
                acc[c] = Self::min_chunk(acc[c], self.gw.w_d[j][c], v);
                c += 1;
            }
        }
        acc
    }

    /// The row B[s] of the Held-Karp table for the obligation set s.
    fn bv_row(&self, s: usize, w_m: usize, nv: usize) -> V16 {
        let mut acc: V16 = [[WINF; 16]; 4];
        let mut j = 0;
        while j < w_m {
            acc = self.bv_site(acc, s, j, nv);
            j += 1;
        }
        acc
    }

    /// C++: w_prepBv with -w3nb 4 (site-to-site table D, Held-Karp table B over obligation subsets).
    /// Lanes are int16 in 4 chunks of 16, as the AVX2 vectors of the C++ (no value ever exceeds 16200).
    fn w_prep_bv(&mut self) {
        let w_m = self.gw.w_m;
        let full = self.gw.w_full as usize;
        let nv0 = (w_m + 15) >> 4;
        let nv = if nv0 > 4 { 4 } else { nv0 };
        self.gw.w_nv = nv;
        let mp = nv << 4;
        self.prep_pad(w_m, mp);
        self.prep_flags(w_m);
        self.prep_d(w_m, nv);
        self.prep_b0(w_m);
        let mut s = 1;
        while s <= full {
            self.gw.w_bv[s] = self.bv_row(s, w_m, nv);
            s += 1;
        }
        let mut rem = 1;
        while rem <= full {
            self.gw.w_brok[rem] = false;
            rem += 1;
        }
    }

    /// C++: w_Brow (row of w_Br built on first use).
    fn w_brow(&mut self, rem: usize) {
        let mut row: V16 = [[WINF; 16]; 4];
        let mut j = 0;
        while j < self.gw.w_m {
            let cj = self.gw.w_cov[j] as usize;
            if cj & rem != 0 {
                row[j >> 4][j & 15] = self.gw.w_bv[rem & !cj][j >> 4][j & 15];
            }
            j += 1;
        }
        self.gw.w_br[rem] = row;
        self.gw.w_brok[rem] = true;
    }

    /// C++: ent_dist with -w3ent 2 (distance to Tl through a usable entry cell).
    #[inline(always)]
    fn ent_dist(&self, x: i32, y: i32, z: i32) -> i32 {
        let g = &self.gw;
        let xq = x as i16;
        let yq = y as i16;
        let zq = z as i16;
        let mut hit = false;
        let mut l = 0;
        while l < 16 {
            hit |= (xq == g.w_ex[l]) & (yq == g.w_ey[l]) & (zq == g.w_ez[l]);
            l += 1;
        }
        if hit {
            return 1;
        }
        if g.w_ne2 == 0 {
            return WINF as i32;
        }
        let nc = if g.w_ne2 > 16 { 2 } else { 1 };
        let mut best = WINF;
        let mut c = 0;
        while c < nc {
            let mut l = 0;
            while l < 16 {
                best = best.min((xq - g.w_fx[c][l]).abs() + (yq - g.w_fy[c][l]).abs() + (zq - g.w_fz[c][l]).abs());
                l += 1;
            }
            c += 1;
        }
        best as i32 + 2
    }

    /// C++: w_hv (vector heuristic: Held-Karp-like bound over the unvisited obligations).
    fn w_hv(&mut self, q: i32, mask: u32) -> i32 {
        let x = cx(q);
        let y = cy(q);
        let z = cz(q);
        let h = self.ent_dist(x, y, z);
        if mask == self.gw.w_full {
            return h;
        }
        let rem = (self.gw.w_full & !mask) as usize;
        if !self.gw.w_brok[rem] {
            self.w_brow(rem);
        }
        let nv = self.gw.w_nv;
        let xq = x as i16;
        let yq = y as i16;
        let zq = z as i16;
        let penon: i16 = if q != self.hd { 2 } else { 0 };
        let g = &self.gw;
        let br = &g.w_br[rem];
        let mut best = WINF;
        let mut c = 0;
        while c < nv {
            let mut l = 0;
            while l < 16 {
                let dx = g.w_x[c][l] - xq;
                let dy = g.w_y[c][l] - yq;
                let dz = g.w_z[c][l] - zq;
                let ok = ((dx < 0) as i16 & g.w_f[0][c][l])
                    | ((dx > 0) as i16 & g.w_f[1][c][l])
                    | ((dy < 0) as i16 & g.w_f[2][c][l])
                    | ((dy > 0) as i16 & g.w_f[3][c][l])
                    | ((dz < 0) as i16 & g.w_f[4][c][l])
                    | ((dz > 0) as i16 & g.w_f[5][c][l]);
                best = best.min(dx.abs() + dy.abs() + dz.abs() + penon * (ok ^ 1) + br[c][l]);
                l += 1;
            }
            c += 1;
        }
        let b = best as i32;
        if b > h {
            b
        } else {
            h
        }
    }

    /// C++: w_h (scalar heuristic when fewer than two obligations, else w_hv).
    fn w_h(&mut self, q: i32, mask: u32) -> i32 {
        if self.gw.w_hdp {
            return self.w_hv(q, mask);
        }
        let x = cx(q);
        let y = cy(q);
        let z = cz(q);
        let mut h = (x - self.gw.w_tx).abs() + (y - self.gw.w_ty).abs() + (z - self.gw.w_tz).abs();
        if mask == self.gw.w_full {
            return h;
        }
        let mut v = [0i32; 64];
        let mut i = 0;
        while i < self.gw.w_m {
            v[i] = (x - self.gw.w_x[i >> 4][i & 15] as i32).abs()
                + (y - self.gw.w_y[i >> 4][i & 15] as i32).abs()
                + (z - self.gw.w_z[i >> 4][i & 15] as i32).abs()
                + self.gw.w_st[i];
            i += 1;
        }
        let mut o = 0;
        while o < self.gw.w_k {
            if (mask >> o) & 1 == 0 {
                let mut b = self.gw.w_ob[o];
                let mut mn = 1 << 20;
                while b != 0 {
                    let i = b.trailing_zeros() as usize;
                    b &= b - 1;
                    if v[i] < mn {
                        mn = v[i];
                    }
                }
                if mn > h {
                    h = mn;
                }
            }
            o += 1;
        }
        h
    }

    /// C++: w_hc (heuristic with a per-call cache).
    fn w_hc(&mut self, r: i32, m2: u32) -> i32 {
        let key = ((r as u32) << GWKMAX) + m2;
        let mut hsh = (key.wrapping_mul(2654435761u32) >> 18) as usize;
        let ep = (self.gw.gh_ep & 0xffffff) as u64;
        loop {
            let e = self.gw.ghh[hsh];
            if (e >> 40) != ep {
                let h = self.w_h(r, m2);
                self.gw.w_hins += 1;
                if self.gw.w_hins > (GHC >> 2) as i32 {
                    return h;
                }
                let hv = if h > 255 { 255 } else { h } as u64;
                self.gw.ghh[hsh] = (ep << 40) | ((key as u64) << 8) | hv;
                return h;
            }
            if ((e >> 8) & 0xffffffff) as u32 == key {
                return (e & 0xff) as i32;
            }
            hsh = (hsh + 1) & ((GHC >> 1) - 1);
        }
    }

    /// C++: w3c_memo (memo of the least step-count vector per state).
    fn w3c_memo(&mut self, key: u64, a: u32) -> bool {
        let mut hsh = (key.wrapping_mul(0x9E37_79B9_7F4A_7C15u64) >> 49) as usize;
        loop {
            let e = self.gw.gct[hsh];
            if e.ep != self.gw.gh_ep {
                self.gw.gct[hsh] = XE { ep: self.gw.gh_ep, key, dm: a };
                self.gw.w_cins += 1;
                return true;
            }
            if e.key == key {
                if cle(e.dm, a) {
                    return false;
                }
                self.gw.gct[hsh].dm = a;
                return true;
            }
            hsh = (hsh + 1) & (GHC - 1);
        }
    }

    /// The coordinates of site i (index into the w_x/w_y/w_z lanes).
    fn site_coords(&self, i: usize) -> [i32; 3] {
        [self.gw.w_x[i >> 4][i & 15] as i32, self.gw.w_y[i >> 4][i & 15] as i32, self.gw.w_z[i >> 4][i & 15] as i32]
    }

    /// The box of the sites in the bit set b: (least, greatest) coordinate on axis q.
    fn sites_box(&self, q: usize, b0: u64) -> (i32, i32) {
        let mut b = b0;
        let mut mn = 1000;
        let mut mx = -1000;
        while b != 0 {
            let i = b.trailing_zeros() as usize;
            b &= b - 1;
            let c = self.site_coords(i)[q];
            if c < mn {
                mn = c;
            }
            if c > mx {
                mx = c;
            }
        }
        (mn, mx)
    }

    /// wc_prep, step 1: wc_bmn / wc_bmx of obligation o.
    fn wc_box(&mut self, o: usize) {
        let (mn0, mx0) = self.sites_box(0, self.gw.w_ob[o]);
        let (mn1, mx1) = self.sites_box(1, self.gw.w_ob[o]);
        let (mn2, mx2) = self.sites_box(2, self.gw.w_ob[o]);
        self.gw.wc_bmn[0][o] = mn0;
        self.gw.wc_bmx[0][o] = mx0;
        self.gw.wc_bmn[1][o] = mn1;
        self.gw.wc_bmx[1][o] = mx1;
        self.gw.wc_bmn[2][o] = mn2;
        self.gw.wc_bmx[2][o] = mx2;
    }

    /// wc_prep, step 2: the entry rem of the tables wc_l, wc_h from the entry rem without its lowest
    /// obligation o.
    fn wc_entry(&mut self, rem: usize) {
        let o = rem.trailing_zeros() as usize;
        let r0 = rem & (rem - 1);
        self.gw.wc_l[0][rem] = imin(self.gw.wc_l[0][r0], self.gw.wc_bmx[0][o]);
        self.gw.wc_h[0][rem] = imax(self.gw.wc_h[0][r0], self.gw.wc_bmn[0][o]);
        self.gw.wc_l[1][rem] = imin(self.gw.wc_l[1][r0], self.gw.wc_bmx[1][o]);
        self.gw.wc_h[1][rem] = imax(self.gw.wc_h[1][r0], self.gw.wc_bmn[1][o]);
        self.gw.wc_l[2][rem] = imin(self.gw.wc_l[2][r0], self.gw.wc_bmx[2][o]);
        self.gw.wc_h[2][rem] = imax(self.gw.wc_h[2][r0], self.gw.wc_bmn[2][o]);
    }

    /// C++: wc_prep (per axis and set of unvisited obligations: least largest / greatest smallest site coordinate).
    fn wc_prep(&mut self) {
        let mut o = 0;
        while o < self.gw.w_k {
            self.wc_box(o);
            o += 1;
        }
        self.gw.wc_l[0][0] = 100;
        self.gw.wc_h[0][0] = -100;
        self.gw.wc_l[1][0] = 100;
        self.gw.wc_h[1][0] = -100;
        self.gw.wc_l[2][0] = 100;
        self.gw.wc_h[2][0] = -100;
        let mut rem = 1usize;
        while rem <= self.gw.w_full as usize {
            self.wc_entry(rem);
            rem += 1;
        }
    }

    /// C++: wc_pass with -walkc 2 (the per-axis step-count test of a walk step).
    fn wc_pass(&self, r: i32, m2: u32, a2: u32, d1: i32) -> bool {
        let ax = (a2 & 31) as i32;
        let ay = ((a2 >> 5) & 31) as i32;
        let az = ((a2 >> 10) & 31) as i32;
        let g = &self.gw;
        let rem = (g.w_full & !m2) as usize & (GWKN - 1);
        let mut fx = self.cnt[0] + ax + trav(cx(r), g.w_tx, imin(imin(cx(r), g.w_tx), g.wc_l[0][rem]), imax(imax(cx(r), g.w_tx), g.wc_h[0][rem]));
        let mut fy = self.cnt[1] + ay + trav(cy(r), g.w_ty, imin(imin(cy(r), g.w_ty), g.wc_l[1][rem]), imax(imax(cy(r), g.w_ty), g.wc_h[1][rem]));
        let mut fz = self.cnt[2] + az + trav(cz(r), g.w_tz, imin(imin(cz(r), g.w_tz), g.wc_l[2][rem]), imax(imax(cz(r), g.w_tz), g.wc_h[2][rem]));
        if fx < self.aot_l[0] {
            fx = self.aot_l[0];
        }
        if fy < self.aot_l[1] {
            fy = self.aot_l[1];
        }
        if fz < self.aot_l[2] {
            fz = self.aot_l[2];
        }
        let fut = fx + fy + fz - self.cnt[0] - self.cnt[1] - self.cnt[2] - d1;
        if d1 + fut > g.w_r {
            return false;
        }
        let y = imax(fy, fz);
        let x = imax(fx, y);
        x + y + fz <= self.c.n
    }

    /// -selfc at the last step of the walk (into Tl, with the first tail letter t0): the corners at q and at Tl need
    /// their psi sites; the walk can only have visited them earlier (at least 5 steps before the corner).
    fn self_end_ok(&self, q: i32, l1: i32, k: i32, t0: i32, d1: i32) -> bool {
        let mut ok = true;
        if l1 >= 0 && l1 < 6 {
            let s = psi_site(q - DELTA[l1 as usize], l1, k, self.tl);
            if s >= 0 && self.occ[s as usize] == 0 {
                ok = self.allowed[s as usize] != 0 && mdist(self.hd, s) + 7 <= d1;
            }
        }
        if ok && t0 >= 0 && t0 < 6 {
            let s = psi_site(q, k, t0, self.tl + DELTA[t0 as usize]);
            if s >= 0 && self.occ[s as usize] == 0 {
                ok = self.allowed[s as usize] != 0 && mdist(self.hd, s) + 6 <= d1;
            }
        }
        ok
    }

    /// -selfc: the corner (l1, k) that the walk makes at q needs its psi site s as a vertex. s is a known vertex, or
    /// the walk visits it before q (then at least 5 steps lie between s and the corner: a walk of 1 or 3 steps between
    /// adjacent points makes a reversal or a U-turn) or after r (the same).
    fn self_ok(&self, q: i32, l1: i32, k: i32, r: i32, h: i32, d1: i32) -> bool {
        if l1 >= 6 || l1 < 0 {
            return true;
        }
        let s = psi_site(q - DELTA[l1 as usize], l1, k, r);
        if s < 0 {
            return true;
        }
        if self.occ[s as usize] != 0 {
            return true;
        }
        if self.allowed[s as usize] == 0 {
            return false;
        }
        mdist(self.hd, s) + 7 + h <= self.gw.w_r || d1 + 5 + mdist(s, self.tl) <= self.gw.w_r
    }

    /// C++: w3_dfsc (depth-first walk search; 1 = walk found, 0 = none, -1 = state limit).
    /// Control flow: no `continue`, `break` or `return` inside a loop (Aeneas cannot translate them);
    /// the loop over the six directions stops through the flag `found`.
    fn w3_dfsc(&mut self, q: i32, mask: u32, d: usize, l1: i32, l2: i32, a: u32) -> i32 {
        self.gw.w_states += 1;
        if self.gw.w_states > self.c.gwlim || self.gw.w_cins > ((GHC * 3) >> 2) as i32 - 8 {
            return -1;
        }
        self.gw.wpc[d] = q;
        if d == 0 {
            self.gw.w_dead1 = 0;
        }
        let mut nb = [0i32; 6];
        let mut hv = [0i32; 6];
        let mut kd = [0i32; 6];
        let mut nm = [0u32; 6];
        let mut na = [0u32; 6];
        let mut c = 0usize;
        let mut k = 0i32;
        let mut found = false;
        while k < 6 && !found {
            if k != (l1 ^ 1) && k != (l2 ^ 1) {
                let r = q + DELTA[k as usize];
                if r == self.tl {
                    if mask == self.gw.w_full {
                        let t0 = self.gw.w3_t0;
                        let t1 = self.gw.w3_t1;
                        let blocked = (t0 >= 0 && (k == (t0 ^ 1) || l1 == (t0 ^ 1))) || (t1 >= 0 && k == (t1 ^ 1));
                        if !blocked && (!self.c.selfc || self.self_end_ok(q, l1, k, t0, d as i32 + 1)) {
                            self.gw.w_fl = d as i32 + 1;
                            self.gw.wpc[d + 1] = self.tl;
                            found = true;
                        }
                    }
                } else {
                    let ci = self.cinf[r as usize];
                    if ci & 0x80 == 0 {
                        let m2 = mask | self.cobl[r as usize] as u32;
                        let h = self.w_hc(r, m2);
                        if d as i32 + 1 + h <= self.gw.w_r && (!self.c.selfc || self.self_ok(q, l1, k, r, h, d as i32 + 1)) {
                            let a2 = a + (1u32 << (5 * (k >> 1)));
                            if self.wc_pass(r, m2, a2, d as i32 + 1) {
                                let lk = (if l1 < 6 { l1 } else { 0 }) * 6 + k;
                                let key = ((((r as u64) * 37 + lk as u64 + 1)) << GWKMAX) | m2 as u64;
                                if self.w3c_memo(key, a2) {
                                    // insertion sort by h (stable)
                                    let mut b = c as i32 - 1;
                                    while b >= 0 && hv[b as usize] > h {
                                        let bu = b as usize;
                                        nb[bu + 1] = nb[bu];
                                        hv[bu + 1] = hv[bu];
                                        nm[bu + 1] = nm[bu];
                                        kd[bu + 1] = kd[bu];
                                        na[bu + 1] = na[bu];
                                        b -= 1;
                                    }
                                    let bu = (b + 1) as usize;
                                    nb[bu] = r;
                                    hv[bu] = h;
                                    nm[bu] = m2;
                                    kd[bu] = k;
                                    na[bu] = a2;
                                    c += 1;
                                }
                            }
                        }
                    }
                }
            }
            k += 1;
        }
        if found {
            return 1;
        }
        if d == 0 {
            let mut live = 0u32;
            let mut i = 0;
            while i < c {
                live |= 1u32 << kd[i];
                i += 1;
            }
            self.gw.w_dead1 = 63u32 & !live;
            self.w3_root_children(nb, nm, kd, na, c, 0, l1)
        } else {
            self.w3_children(nb, nm, kd, na, c, 0, d, l1)
        }
    }

    /// The children of the root of w3_dfsc, tried in order from i on; a child that finds nothing is marked
    /// dead in w_dead1. A recursion in place of a loop: Aeneas cannot prove termination of a recursive call
    /// inside a loop.
    fn w3_root_children(&mut self, nb: [i32; 6], nm: [u32; 6], kd: [i32; 6], na: [u32; 6], c: usize, i: usize, l1: i32) -> i32 {
        if i >= c {
            0
        } else {
            let v = self.w3_dfsc(nb[i], nm[i], 1, kd[i], l1, na[i]);
            if v != 0 {
                v
            } else {
                self.gw.w_dead1 |= 1u32 << kd[i];
                self.w3_root_children(nb, nm, kd, na, c, i + 1, l1)
            }
        }
    }

    /// The children of a node of w3_dfsc at depth d >= 1, tried in order from i on.
    fn w3_children(&mut self, nb: [i32; 6], nm: [u32; 6], kd: [i32; 6], na: [u32; 6], c: usize, i: usize, d: usize, l1: i32) -> i32 {
        if i >= c {
            0
        } else {
            let v = self.w3_dfsc(nb[i], nm[i], d + 1, kd[i], l1, na[i]);
            if v != 0 {
                v
            } else {
                self.w3_children(nb, nm, kd, na, c, i + 1, d, l1)
            }
        }
    }

    /// Index u of the first direction with DELTA[u] == df, or -1. (C++: the inline loop with break.)
    fn dir_of(df: i32) -> i32 {
        let mut k = -1;
        let mut u = 0;
        while u < 6 && k < 0 {
            if DELTA[u] == df {
                k = u as i32;
            }
            u += 1;
        }
        k
    }

    /// The walk scan of wit_genuine: the state of the loop.
    /// i: next walk step; l1, l2: the last two letters; sc: letters per axis so far; ok: no test failed;
    /// done: the last step was reached.
    fn wg_step(&mut self, st: WgState, row: usize, off: usize, len: i32, t0: i32, t1: i32) -> WgState {
        let mut st = st;
        let df = self.gw.wi_c[row][off + st.i as usize] - self.gw.wi_c[row][off + st.i as usize - 1];
        let k = Self::dir_of(df);
        if k < 0 || k == (st.l1 ^ 1) || k == (st.l2 ^ 1) {
            st.ok = false;
        } else {
            st.sc[(k >> 1) as usize] += 1;
            if st.i == len {
                if t0 >= 0 && (k == (t0 ^ 1) || st.l1 == (t0 ^ 1)) {
                    st.ok = false;
                }
                if t1 >= 0 && k == (t1 ^ 1) {
                    st.ok = false;
                }
                st.done = true;
            } else {
                let ci = self.gw.wi_c[row][off + st.i as usize];
                if ci == self.tl || (self.cinf[ci as usize] & 0x80) != 0 {
                    st.ok = false;
                } else {
                    self.gw.wg_ep[ci as usize] = self.gw.wg_epc;
                    st.l2 = st.l1;
                    st.l1 = k;
                    st.i += 1;
                }
            }
        }
        st
    }

    /// wit_genuine: new epoch for the marks wg_ep (the cells of the walk).
    fn wg_new_epoch(&mut self) {
        if self.gw.wg_ep.is_empty() {
            self.gw.wg_ep = vec![0u32; NS];
        }
        self.gw.wg_epc += 1;
        if self.gw.wg_epc == 0 {
            self.gw.wg_ep.fill(0);
            self.gw.wg_epc = 1;
        }
    }

    /// wit_genuine: the obligation oi has a site marked in this epoch (it is met by the walk).
    fn wg_met(&self, oi: usize) -> bool {
        let mut hit = false;
        let mut u = 0;
        while u < self.obs[oi].cnt && !hit {
            hit = self.gw.wg_ep[self.obs[oi].site[u] as usize] == self.gw.wg_epc;
            u += 1;
        }
        hit
    }

    /// wit_genuine: every obligation of list li (first nn) is met by the walk.
    fn wg_all_met(&self, li: usize, nn: usize) -> bool {
        let mut ok = true;
        let mut a = 0;
        while a < nn && ok {
            ok = self.wg_met(self.pend[li][a] as usize);
            a += 1;
        }
        ok
    }

    /// wit_genuine: the travel test of the walk with sc letters per axis, within r1 steps.
    fn wg_final(&self, sc: [i32; 3], r1: i32) -> bool {
        let g0 = imax(self.cnt[0] + sc[0], self.aot_l[0]);
        let g1 = imax(self.cnt[1] + sc[1], self.aot_l[1]);
        let g2 = imax(self.cnt[2] + sc[2], self.aot_l[2]);
        if g0 + g1 + g2 - self.cnt[0] - self.cnt[1] - self.cnt[2] > r1 {
            return false;
        }
        let y = imax(g1, g2);
        let x = imax(g0, y);
        x + y + g2 <= self.c.n
    }

    /// C++: wit_genuine (-w3inc 2: is the parent's walk, cut by the step, a genuine walk of the relaxation?).
    fn wit_genuine(&mut self, row: usize, off: usize, len: i32, r1: i32, li: usize, nn: usize) -> bool {
        if len > r1 || len < 1 || self.gw.wi_c[row][off] != self.hd || self.gw.wi_c[row][off + len as usize] != self.tl {
            return false;
        }
        self.wg_new_epoch();
        let nh = self.nh;
        let nt = self.nt;
        let l1 = if nh >= 1 { self.lt(nh - 1) } else { 7 };
        let l2 = if nh >= 2 { self.lt(nh - 2) } else { 7 };
        let t0 = if nt >= 1 { self.lt(-nt) } else { -1 };
        let t1 = if nt >= 2 { self.lt(-nt + 1) } else { -1 };
        let mut st = WgState { i: 1, l1, l2, sc: [0; 3], ok: true, done: false };
        while st.i <= len && st.ok && !st.done {
            st = self.wg_step(st, row, off, len, t0, t1);
        }
        if !st.ok {
            return false;
        }
        if !self.wg_all_met(li, nn) {
            return false;
        }
        self.wg_final(st.sc, r1)
    }

    /// One step of wit_pass. res: -1 undecided, 0 false, 1 true.
    fn wp_step(&mut self, st: WpState, row: usize, off: usize, len: i32) -> WpState {
        let mut st = st;
        let df = self.gw.wi_c[row][off + st.i as usize] - self.gw.wi_c[row][off + st.i as usize - 1];
        let k = Self::dir_of(df);
        if k < 0 || k == (st.l1 ^ 1) || k == (st.l2 ^ 1) {
            st.res = 0;
        } else {
            let r = self.gw.wi_c[row][off + st.i as usize];
            if st.i == len {
                let t0 = self.gw.w3_t0;
                let t1 = self.gw.w3_t1;
                let blocked = (t0 >= 0 && (k == (t0 ^ 1) || st.l1 == (t0 ^ 1))) || (t1 >= 0 && k == (t1 ^ 1));
                st.res = if st.mask != self.gw.w_full || blocked { 0 } else { 1 };
            } else if r == self.tl || (self.cinf[r as usize] & 0x80) != 0 {
                st.res = 0;
            } else {
                let m2 = st.mask | self.cobl[r as usize] as u32;
                if st.i + self.w_hc(r, m2) > self.gw.w_r {
                    st.res = 0;
                } else {
                    let a2 = st.a + (1u32 << (5 * (k >> 1)));
                    if !self.wc_pass(r, m2, a2, st.i) {
                        st.res = 0;
                    } else {
                        st.mask = m2;
                        st.a = a2;
                        st.l2 = st.l1;
                        st.l1 = k;
                        st.i += 1;
                    }
                }
            }
        }
        st
    }

    /// C++: wit_pass (-w3inc: does the candidate walk pass every test of w3_dfsc?).
    fn wit_pass(&mut self, len: i32, l1i: i32, l2i: i32) -> bool {
        let row = self.gw.cand_row;
        let off = self.gw.cand_off;
        if len > self.gw.w_r || self.gw.wi_c[row][off] != self.hd || self.gw.wi_c[row][off + len as usize] != self.tl {
            return false;
        }
        let mut st = WpState { i: 1, l1: l1i, l2: l2i, mask: 0, a: 0, res: -1 };
        while st.i <= len && st.res < 0 {
            st = self.wp_step(st, row, off, len);
        }
        st.res == 1
    }

    /// C++: gwalk3 (true = the node is dead). Obligation list = pend[li][0..nn]. Wrapper: CinfClear.
    pub fn gwalk3(&mut self, r1: i32, li: usize, nn: usize) -> bool {
        let r = self.gwalk3_body(r1, li, nn);
        let mut i = 0;
        while i < self.gw.w_ncl {
            let c = self.gw.w_cl[i] as usize;
            self.cinf[c] &= 0x80;
            self.cobl[c] = 0;
            i += 1;
        }
        self.gw.w_ncl = 0;
        r
    }

    fn copy_walk_from_cand(&mut self, tt: usize) {
        let len = self.gw.cand_len as usize;
        let row = self.gw.cand_row;
        let off = self.gw.cand_off;
        self.gw.wi_l[tt] = len as i32;
        let mut i = 0;
        while i <= len {
            self.gw.wi_c[tt][i] = self.gw.wi_c[row][off + i];
            i += 1;
        }
        self.gw.wi_dead[tt] = 0;
        self.gw.wi_ok[tt] = true;
    }

    /// Index of s among the first m entries of cell, or -1.
    fn find_cell(cell: &[i32; 64], m: usize, s: i32) -> i32 {
        let mut f: i32 = -1;
        let mut i = 0;
        while i < m && f < 0 {
            if cell[i] == s {
                f = i as i32;
            }
            i += 1;
        }
        f
    }

    /// Only for the counters: with a ray obligation pending and the site table full, would the table
    /// still be full without the ray obligation? (C++: the block inside the `m >= 64` test.)
    fn ray_full_check(&mut self, li: usize, nn: usize, r1: i32) {
        let mut c2 = [0i32; 64];
        let mut m2 = 0usize;
        let mut full2 = false;
        let mut a2 = 0;
        while a2 < nn && !full2 {
            let o2 = self.pend[li][a2];
            a2 += 1;
            if o2 != self.rayidx {
                let mut u2 = 0;
                while u2 < self.obs[o2 as usize].cnt && !full2 {
                    let s2 = self.obs[o2 as usize].site[u2];
                    u2 += 1;
                    if mdist(self.hd, s2) + mdist(s2, self.tl) <= r1 && Self::find_cell(&c2, m2, s2) < 0 {
                        if m2 >= 64 {
                            full2 = true;
                        } else {
                            c2[m2] = s2;
                            m2 += 1;
                        }
                    }
                }
            }
        }
        if !full2 {
            self.st.w3fullray += 1;
        }
    }

    /// First phase of gwalk3_body: collects the distinct sites (into self.gw.cell_c) and, for each
    /// pending obligation, the bit mask of its sites within reach (into self.gw.msk).
    /// Returns (status, m, k, raypend): status 0 = go on, 1 = the site table overflowed (the caller
    /// returns false), 2 = an obligation has no site within reach (the caller returns true);
    /// m = number of sites, k = number of masks, raypend = a ray obligation is pending.
    /// Split out of gwalk3_body because Aeneas rejects `continue`, `break` and `return` in nested loops.
    fn gw_collect(&mut self, r1: i32, li: usize, nn: usize) -> (i32, usize, usize, bool) {
        let mut m = 0usize;
        let mut k = 0usize;
        let mut raypend = false;
        let mut status = 0;
        let mut a = 0;
        while a < nn && !raypend {
            if self.pend[li][a] == self.rayidx {
                raypend = true;
                self.st.w3ray += 1;
            }
            a += 1;
        }
        let mut a = 0;
        while a < nn && status == 0 {
            let oi = self.pend[li][a] as usize;
            let mut b = 0u64;
            let mut u = 0;
            while u < self.obs[oi].cnt && status == 0 {
                let s = self.obs[oi].site[u];
                u += 1;
                if mdist(self.hd, s) + mdist(s, self.tl) <= r1 {
                    let mut f = Self::find_cell(&self.gw.cell_c, m, s);
                    if f < 0 {
                        if m >= 64 {
                            self.st.w3full += 1;
                            if raypend {
                                self.ray_full_check(li, nn, r1);
                            }
                            status = 1;
                        } else {
                            self.gw.cell_c[m] = s;
                            f = m as i32;
                            m += 1;
                        }
                    }
                    if status == 0 {
                        b |= 1u64 << f;
                    }
                }
            }
            if status == 0 {
                if b == 0 {
                    self.st.w3dead += 1;
                    status = 2;
                } else {
                    self.gw.msk[k] = b;
                    k += 1;
                }
            }
            a += 1;
        }
        (status, m, k, raypend)
    }

    /// Sets lanes z..32 of the vectors w_fx, w_fy, w_fz to (x0, y0, z0). A tail recursion (Aeneas).
    fn pad_lanes(&mut self, z: usize, x0: i16, y0: i16, z0: i16) {
        if z < 32 {
            self.gw.w_fx[z >> 4][z & 15] = x0;
            self.gw.w_fy[z >> 4][z & 15] = y0;
            self.gw.w_fz[z >> 4][z & 15] = z0;
            self.pad_lanes(z + 1, x0, y0, z0);
        }
    }

    /// Insertion sort step: moves keep[a] (with its size ksz[a]) down to its place among keep[0..a], by size
    /// (stable). Split out of gwalk3_body because Aeneas rejects a loop nested in another loop here.
    fn gw_insert_keep(&mut self, a: usize) {
        let x = self.gw.keep[a];
        let y = self.gw.ksz[a];
        self.keep_shift(a as i32 - 1, x, y);
    }

    /// Shifts the entries b, b-1, ... of keep/ksz up by one while their size exceeds y, then stores (x, y).
    /// A tail recursion, because Aeneas rejects the equivalent loop.
    fn keep_shift(&mut self, b: i32, x: u64, y: i32) {
        if b >= 0 && self.gw.ksz[b as usize] > y {
            self.gw.keep[b as usize + 1] = self.gw.keep[b as usize];
            self.gw.ksz[b as usize + 1] = self.gw.ksz[b as usize];
            self.keep_shift(b - 1, x, y);
        } else {
            self.gw.keep[(b + 1) as usize] = x;
            self.gw.ksz[(b + 1) as usize] = y;
        }
    }

    /// Is mask j dominated by another mask i (a subset of j's sites; ties go to the lower index)?
    fn gw_dominated(&self, j: usize, k: usize) -> bool {
        let b = self.gw.msk[j];
        let mut dom = false;
        let mut i = 0;
        while i < k && !dom {
            if i != j {
                let a = self.gw.msk[i];
                if (a & !b) == 0 && (a != b || i < j) {
                    dom = true;
                }
            }
            i += 1;
        }
        dom
    }

    /// Drops the dominated obligations (a superset of another one's sites is weaker), keeps at most gwk (-gwk K, default GWKU)
    /// of them, the smallest first. Returns their number. Part of gwalk3_body, split out for Aeneas.
    fn gw_dominate(&mut self, k: usize) -> usize {
        let mut kk = 0usize;
        let mut j = 0;
        while j < k {
            let b = self.gw.msk[j];
            if !self.gw_dominated(j, k) {
                self.gw.keep[kk] = b;
                self.gw.ksz[kk] = b.count_ones() as i32;
                kk += 1;
            }
            j += 1;
        }
        if kk > self.c.gwk {
            if self.c.gwsel == 0 {
                let mut a = 1;
                while a < kk {
                    self.gw_insert_keep(a);
                    a += 1;
                }
            } else {
                self.gw_select(kk);
            }
            kk = self.c.gwk;
        }
        kk
    }

    /// -gwsel M (M >= 1): chooses which gwk of the kk obligations in keep[0..kk] are kept, and puts them first.
    /// 1: largest c(o); 2: greedy spread (the largest c(o) first, then the largest minimum Manhattan distance of the
    /// nearest-to-path site to the sites already taken); 3: gwk/2 fewest sites, then largest c(o).
    /// Ties go to the larger c(o), then to fewer sites. Only the choice changes; every choice is a sound relaxation.
    fn gw_select(&mut self, kk: usize) {
        self.gw_keysel(kk);
        let sel = self.c.gwsel;
        let mut pos = 0;
        if sel == 3 {
            self.gw_sort_ksz(kk);
            pos = self.c.gwk / 2;
        }
        while pos < self.c.gwk {
            let b = self.gw_best(pos, kk);
            self.gw_swap(pos, b);
            if sel == 2 {
                self.gw_dm_upd(pos + 1, kk, pos);
            }
            pos += 1;
        }
    }

    /// Insertion sort of keep[0..kk] by size (the -gwsel 3 first half).
    fn gw_sort_ksz(&mut self, kk: usize) {
        let mut a = 1;
        while a < kk {
            self.gw_insert_keep(a);
            a += 1;
        }
    }

    /// Sets kc, kns (the nearest-to-path site) for keep[0..kk] and resets kdm (no site taken yet).
    fn gw_keysel(&mut self, kk: usize) {
        let mut j = 0;
        while j < kk {
            let (c, s) = self.gw_site_c(self.gw.keep[j]);
            self.gw.kc[j] = c;
            self.gw.kns[j] = s;
            self.gw.kdm[j] = 1 << 20;
            j += 1;
        }
    }

    /// c(o) = min over the sites s of the obligation mask b of mdist(hd,s) + mdist(s,tl), and the minimising site.
    /// Ties go to the lowest site index.
    fn gw_site_c(&self, b: u64) -> (i32, i32) {
        let mut x = b;
        let mut best = 1 << 20;
        let mut bs = 0;
        while x != 0 {
            let i = x.trailing_zeros() as usize;
            x &= x - 1;
            let s = self.gw.cell_c[i];
            let d = mdist(self.hd, s) + mdist(s, self.tl);
            if d < best {
                best = d;
                bs = s;
            }
        }
        (best, bs)
    }

    /// Index of the best entry of keep[from..kk]: largest kdm, then largest kc, then fewest sites (first on ties).
    fn gw_best(&self, from: usize, kk: usize) -> usize {
        let mut best = from;
        let mut j = from + 1;
        while j < kk {
            let g = &self.gw;
            let better = g.kdm[j] > g.kdm[best]
                || (g.kdm[j] == g.kdm[best] && (g.kc[j] > g.kc[best] || (g.kc[j] == g.kc[best] && g.ksz[j] < g.ksz[best])));
            if better {
                best = j;
            }
            j += 1;
        }
        best
    }

    /// Exchanges the entries a and b of keep, ksz, kc, kns and kdm.
    fn gw_swap(&mut self, a: usize, b: usize) {
        let g = &mut self.gw;
        g.keep.swap(a, b);
        g.ksz.swap(a, b);
        g.kc.swap(a, b);
        g.kns.swap(a, b);
        g.kdm.swap(a, b);
    }

    /// kdm[j] = min(kdm[j], Manhattan distance of the nearest-to-path sites of j and of the entry t), j in from..kk.
    fn gw_dm_upd(&mut self, from: usize, kk: usize, t: usize) {
        let st = self.gw.kns[t];
        let mut j = from;
        while j < kk {
            let d = mdist(self.gw.kns[j], st);
            if d < self.gw.kdm[j] {
                self.gw.kdm[j] = d;
            }
            j += 1;
        }
    }

    /// -w3ent 2: usable entry cells of Tl and the cells two steps before Tl. Returns true if there is no
    /// entry cell at all (the relaxation is dead). Part of gwalk3_body, split out for Aeneas.
    fn gw_entries(&mut self) -> bool {
        let t1 = if self.nt >= 2 { self.lt(-self.nt + 1) } else { -1 };
        self.gw_entry1(t1);
        if self.gw.w_ne == 0 {
            self.st.w3dead += 1;
            return true;
        }
        let t0 = if self.nt >= 1 { self.lt(-self.nt) } else { -1 };
        self.gw.w_ne2 = 0;
        self.gw_entry2(t0, t1);
        // pad the lanes with copies of entry 0 (as the C++ vector copies)
        if self.gw.w_ne2 > 0 {
            let (x0, y0, z0) = (self.gw.w_fx[0][0], self.gw.w_fy[0][0], self.gw.w_fz[0][0]);
            self.pad_lanes(self.gw.w_ne2, x0, y0, z0);
        }
        false
    }

    /// The usable entry cells of Tl (w_ex, w_ey, w_ez; 1000 pads the unused lanes).
    fn gw_entry1(&mut self, t1: i32) {
        self.gw.w_ne = 0;
        let mut kq = 0i32;
        while kq < 6 {
            if !(t1 >= 0 && kq == (t1 ^ 1)) {
                let c = self.tl - DELTA[kq as usize];
                if c == self.hd || (self.cinf[c as usize] & 0x80) == 0 {
                    let n = self.gw.w_ne;
                    self.gw.w_ex[n] = cx(c) as i16;
                    self.gw.w_ey[n] = cy(c) as i16;
                    self.gw.w_ez[n] = cz(c) as i16;
                    self.gw.w_ne += 1;
                }
            }
            kq += 1;
        }
        let mut z = self.gw.w_ne;
        while z < 16 {
            self.gw.w_ex[z] = 1000;
            self.gw.w_ey[z] = 1000;
            self.gw.w_ez[z] = 1000;
            z += 1;
        }
    }

    /// The cells two steps before Tl (w_f2, w_fx, w_fy, w_fz), without duplicates.
    fn gw_entry2(&mut self, t0: i32, t1: i32) {
        let mut i = 0i32;
        while i < 6 {
            if !(t1 >= 0 && i == (t1 ^ 1)) {
                let c = self.tl - DELTA[i as usize];
                if (c == self.hd || (self.cinf[c as usize] & 0x80) == 0) && c != self.hd {
                    self.gw_entry2_from(i, c, t0);
                }
            }
            i += 1;
        }
    }

    /// The cells c2 next to the entry cell c (reached by direction i) that gw_entry2 adds.
    fn gw_entry2_from(&mut self, i: i32, c: i32, t0: i32) {
        let mut k2 = 0i32;
        while k2 < 6 {
            if k2 != (i ^ 1) && !(t0 >= 0 && k2 == (t0 ^ 1)) {
                let c2 = c - DELTA[k2 as usize];
                if !(c2 == self.tl || (c2 != self.hd && (self.cinf[c2 as usize] & 0x80) != 0)) && !self.gw_f2_has(c2) {
                    self.gw_f2_push(c2);
                }
            }
            k2 += 1;
        }
    }

    fn gw_f2_has(&self, c2: i32) -> bool {
        let mut dup = false;
        let mut z = 0;
        while z < self.gw.w_ne2 && !dup {
            if self.gw.w_f2[z] == c2 {
                dup = true;
            }
            z += 1;
        }
        dup
    }

    fn gw_f2_push(&mut self, c2: i32) {
        let n = self.gw.w_ne2;
        self.gw.w_f2[n] = c2;
        self.gw.w_fx[n >> 4][n & 15] = cx(c2) as i16;
        self.gw.w_fy[n >> 4][n & 15] = cy(c2) as i16;
        self.gw.w_fz[n >> 4][n & 15] = cz(c2) as i16;
        self.gw.w_ne2 += 1;
    }

    /// Builds the site table (w_x.. w_cov, w_cl) and the obligation masks w_ob over the sites that some
    /// kept obligation uses. m = number of collected sites, used = the union of the kept masks.
    /// Part of gwalk3_body, split out for Aeneas.
    fn gw_sites(&mut self, m: usize, kk: usize, used: u64) {
        let mut map = [0usize; 64];
        self.gw.w_m = 0;
        let mut i = 0;
        while i < m {
            if (used >> i) & 1 != 0 {
                let mut c = 0u16;
                let mut j = 0;
                while j < kk {
                    if (self.gw.keep[j] >> i) & 1 != 0 {
                        c |= 1u16 << j;
                    }
                    j += 1;
                }
                let s = self.gw.cell_c[i];
                let wm = self.gw.w_m;
                map[i] = wm;
                self.gw.w_x[wm >> 4][wm & 15] = cx(s) as i16;
                self.gw.w_y[wm >> 4][wm & 15] = cy(s) as i16;
                self.gw.w_z[wm >> 4][wm & 15] = cz(s) as i16;
                self.gw.w_cell[wm] = s;
                self.gw.w_st[wm] = self.ent_dist(cx(s), cy(s), cz(s));
                self.gw.w_cov[wm] = c;
                self.gw.w_m += 1;
                self.cobl[s as usize] |= c;
                let nc = self.gw.w_ncl;
                self.gw.w_cl[nc] = s;
                self.gw.w_ncl += 1;
            }
            i += 1;
        }
        let mut j = 0;
        while j < kk {
            let mut b = 0u64;
            let mut x = self.gw.keep[j];
            while x != 0 {
                let i = x.trailing_zeros() as usize;
                x &= x - 1;
                b |= 1u64 << map[i];
            }
            self.gw.w_ob[j] = b;
            j += 1;
        }
    }

    /// The last part of gwalk3_body: the distance bound, the search itself and the counters.
    /// Returns what gwalk3_body returns (true: the relaxation has no walk).
    fn gw_finish(&mut self, r1: i32, tt: usize, kk: usize, raypend: bool) -> bool {
        self.gw.w_states = 0;
        self.gw.w_hins = 0;
        self.gw.w_hdp = kk >= 2;
        if self.gw.w_hdp {
            self.w_prep_bv();
        }
        let h0 = self.w_h(self.hd, 0);
        if h0 > r1 {
            self.st.w3dead += 1;
            return true;
        }
        self.gw.w3_t0 = if self.nt >= 1 { self.lt(-self.nt) } else { -1 };
        self.gw.w3_t1 = if self.nt >= 2 { self.lt(-self.nt + 1) } else { -1 };
        let l1 = if self.nh >= 1 { self.lt(self.nh - 1) } else { 7 };
        let l2 = if self.nh >= 2 { self.lt(self.nh - 2) } else { 7 };
        self.gw.w_cins = 0;
        self.wc_prep();
        let v;
        if self.gw.cand_t == tt as i32 && self.wit_pass(self.gw.cand_len, l1, l2) {
            self.st.w3wit += 1;
            v = 1;
            self.copy_walk_from_cand(tt);
        } else {
            v = self.w3_dfsc(self.hd, 0, 0, l1, l2, 0);
            if v == 1 {
                let len = self.gw.w_fl as usize;
                self.gw.wi_l[tt] = len as i32;
                let mut i = 0;
                while i <= len {
                    self.gw.wi_c[tt][i] = self.gw.wpc[i];
                    i += 1;
                }
                self.gw.wi_dead[tt] = self.gw.w_dead1;
                self.gw.wi_ok[tt] = true;
            }
        }
        self.gw.cand_t = -1;
        let ru = r1 as usize;
        let ws = self.gw.w_states;
        self.st.w3states += ws;
        self.st.w3r[ru][0] += 1;
        if v == 0 {
            self.st.w3r[ru][1] += 1;
        }
        self.st.w3r[ru][2] += ws;
        if v < 0 {
            self.st.w3r[ru][3] += 1;
        }
        if v == 0 {
            self.st.w3r[ru][4] += ws;
        }
        if v < 0 {
            self.st.w3over += 1;
            if raypend {
                self.st.w3overray += 1;
            }
        }
        if v == 0 {
            self.st.w3dead += 1;
        }
        v == 0
    }

    fn gwalk3_body(&mut self, r1: i32, li: usize, nn: usize) -> bool {
        if self.gw.ghh.is_empty() {
            self.gw.ghh = vec![0u64; GHC >> 1];
            self.gw.gct = vec![XE { ep: 0, key: 0, dm: 0 }; GHC];
        }
        self.st.w3calls += 1;
        let tt = (self.nh + self.nt) as usize;
        if self.c.w3inc >= 2 && self.c.aot && self.gw.cand_t == tt as i32 {
            let (row, off, len) = (self.gw.cand_row, self.gw.cand_off, self.gw.cand_len);
            if self.wit_genuine(row, off, len, r1, li, nn) {
                self.st.w3wit2 += 1;
                self.copy_walk_from_cand(tt);
                self.gw.cand_t = -1;
                return false;
            }
        }
        let (status, m, k, raypend) = self.gw_collect(r1, li, nn);
        if status == 1 {
            return false;
        }
        if status == 2 {
            return true;
        }
        let kk = self.gw_dominate(k);
        self.gw.w_ncl = 0;
        self.gw.gh_ep += 1;
        if (self.gw.gh_ep & 0xffffff) == 0 {
            self.gw.ghh.fill(0);
            self.gw.gh_ep += 1;
        }
        self.gw.w_k = kk;
        self.gw.w_full = (1u32 << kk) - 1;
        self.gw.w_r = r1;
        self.gw.w_tx = cx(self.tl);
        self.gw.w_ty = cy(self.tl);
        self.gw.w_tz = cz(self.tl);
        let mut used = 0u64;
        let mut j = 0;
        while j < kk {
            used |= self.gw.keep[j];
            j += 1;
        }
        if self.gw_entries() {
            return true;
        }
        self.gw_sites(m, kk, used);
        self.gw_finish(r1, tt, kk, raypend)
    }

}
