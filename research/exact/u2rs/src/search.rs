//! The search kernel: state, node tests, depth-first search.
//! Sequential, safe Rust, no threads. Mirrors `struct Search` of enum_u.cpp (function by function; the GW3 walk
//! bound is in gw3.rs).

use crate::cfg::*;
use crate::libtab::*;
use crate::reducer::Reducer;

/// Extends the interval [lo, hi] to contain c.
fn widen1(lo: i32, hi: i32, c: i32) -> (i32, i32) {
    (if c < lo { c } else { lo }, if c > hi { c } else { hi })
}

/// C++: struct Ob (one obligation: a set of sites, one of which must be visited).
#[derive(Clone)]
pub struct Ob {
    pub cnt: usize,
    pub c1: [i32; 3],
    pub cm: [u64; 3],
    pub site: [i32; MAXN],
}

impl Ob {
    pub fn new() -> Ob {
        Ob { cnt: 0, c1: [0; 3], cm: [0; 3], site: [0; MAXN] }
    }
}

/// C++: ob_masks.
pub fn ob_masks(ob: &mut Ob) {
    ob.cm = [0; 3];
    let s0 = ob.site[0];
    ob.c1 = [cx(s0), cy(s0), cz(s0)];
    let mut u = 0;
    while u < ob.cnt {
        let s = ob.site[u];
        ob.cm[0] |= 1u64 << (cx(s) + 32);
        ob.cm[1] |= 1u64 << (cy(s) + 32);
        ob.cm[2] |= 1u64 << (cz(s) + 32);
        u += 1;
    }
}

/// C++: struct Stats (only the counters that are printed without -rejstats).
#[derive(Clone)]
pub struct Stats {
    pub ntest: u64,
    pub nodes: u64,
    pub closed: u64,
    pub cand: u64,
    pub surv: u64,
    pub bfs_over: u64,
    pub giveup: u64,
    pub taudec: u64,
    pub tauob: u64,
    pub tauleaf: u64,
    pub w3calls: u64,
    pub w3wit: u64,
    pub w3wit2: u64,
    pub w3d1: u64,
    pub w3dead: u64,
    pub w3full: u64,
    pub w3fullray: u64,
    pub w3over: u64,
    pub w3overray: u64,
    pub w3states: u64,
    pub w3ray: u64,
    pub w3r: [[u64; 5]; MAXN + 1],
    /// KHIST: histogram of the non-dominated obligation count before the cap (0..=20, 21 = more).
    pub kh: [u64; 22],
}

impl Stats {
    pub fn new() -> Stats {
        Stats {
            ntest: 0, nodes: 0, closed: 0, cand: 0, surv: 0, bfs_over: 0, giveup: 0, taudec: 0, tauob: 0,
            tauleaf: 0, w3calls: 0, w3wit: 0, w3wit2: 0, w3d1: 0, w3dead: 0, w3full: 0, w3fullray: 0,
            w3over: 0, w3overray: 0, w3states: 0, w3ray: 0, w3r: [[0; 5]; MAXN + 1], kh: [0; 22],
        }
    }
    /// C++: Stats::add.
    pub fn add(&mut self, o: &Stats) {
        self.ntest += o.ntest;
        self.nodes += o.nodes;
        self.closed += o.closed;
        self.cand += o.cand;
        self.surv += o.surv;
        self.bfs_over += o.bfs_over;
        self.giveup += o.giveup;
        self.taudec += o.taudec;
        self.tauob += o.tauob;
        self.tauleaf += o.tauleaf;
        self.w3calls += o.w3calls;
        self.w3wit += o.w3wit;
        self.w3wit2 += o.w3wit2;
        self.w3d1 += o.w3d1;
        self.w3dead += o.w3dead;
        self.w3full += o.w3full;
        self.w3fullray += o.w3fullray;
        self.w3over += o.w3over;
        self.w3overray += o.w3overray;
        self.w3states += o.w3states;
        self.w3ray += o.w3ray;
        let mut q0 = 0;
        while q0 < 22 {
            self.kh[q0] += o.kh[q0];
            q0 += 1;
        }
        let mut r = 0;
        while r <= MAXN {
            let mut q = 0;
            while q < 5 {
                self.w3r[r][q] += o.w3r[r][q];
                q += 1;
            }
            r += 1;
        }
    }
}

pub const OFS: i32 = MAXN as i32 + 4;
pub const XN: usize = MAXN + 2;

/// C++: struct XE (memo entry).
#[derive(Clone, Copy)]
pub struct XE {
    pub ep: u32,
    pub key: u64,
    pub dm: u32,
}

pub struct Search {
    pub c: Cfg,
    pub allowed: Vec<u8>,
    pub occ: Vec<u8>,
    pub cinf: Vec<u8>,
    /// Per cell: the GW3 obligations (bit j) that the cell covers (set by gw_sites, cleared by gwalk3).
    pub cobl: Vec<u16>,
    pub pb: [i32; 2 * MAXN + 10],
    pub lb: [i32; 2 * MAXN + 10],
    pub nh: i32, // H: head steps
    pub nt: i32, // T: tail steps
    pub cnt: [i32; 3],
    pub fa: [i32; 3],
    pub la: [i32; 3],
    pub obs: Vec<Ob>,
    pub nobs: usize,
    pub pend: Vec<[i32; PW]>,
    pub npend: [usize; XN],
    pub ws: Vec<[i32; PW]>,
    pub nwit: [usize; XN],
    pub tour_giveup: u64,
    pub st: Stats,
    pub red: Reducer,
    pub out: Vec<Vec<u8>>,
    pub hd: i32,
    pub tl: i32,
    pub tst: [i32; XN],
    pub zr4: i32,
    pub rayidx: i32,
    pub tk: i32,
    pub crs: [[i32; 64]; 3],
    pub cmn: [i32; 3],
    pub cmx: [i32; 3],
    pub cdef: [i32; 3],
    pub nlo: [i32; 3],
    pub nhi: [i32; 3],
    pub badl: [[u8; 64]; 3],
    pub runm: [[i32; 3]; 2],
    pub aot_l: [i32; 3],
    pub occ_clean: bool,
    pub dirs: [i32; MAXN + 1],
    pub pos: [i32; MAXN + 2],
    pub code: [i32; MAXN + 1],
    pub split_depth: i32,
    pub replay_len: i32,
    pub replay: Vec<i32>,
    pub collect_on: bool,
    pub collected: Vec<Vec<i32>>,
    // GW3 state (gw3.rs)
    pub gw: crate::gw3::Gw,
    pub scr: Scr,
}

/// Scratch arrays reused by every node (C++: stack arrays; here fields, so nothing is zeroed per call).
pub struct Scr {
    pub bb: [i32; PW + 1],
    pub aa: [i32; PW + 1],
    pub suf: [i32; PW + 2],
    pub dp: [[i32; 8]; 256],
    pub pts: [i32; PW + 2],
    pub key: [i32; PW + 2],
    pub inn: [bool; PW + 2],
    pub used: [bool; PW + 2],
}

/// What step_prime_in did (undone by step_prime_out).
pub struct PrimeSave {
    pub ok: bool,
    pub smn: i32,
    pub smx: i32,
    pub sdef: i32,
    pub pl: usize,
    pub ss: StairSave,
}

/// What step_push saved (undone by step_pop). li: the index of the new letter.
pub struct StepSave {
    pub ofa: i32,
    pub ola: i32,
    pub nobs: usize,
    pub li: i32,
    pub svlo: [i32; 3],
    pub svhi: [i32; 3],
    pub svcd: [i32; 3],
    pub szr4: i32,
    pub sray: i32,
}

/// C++: struct StairSave.
pub struct StairSave {
    pub rm: [i32; 3],
    pub cd: [i32; 3],
    pub lev: [i32; 3],
}

#[inline(always)]
fn nonmono(m: i32) -> bool {
    (m & (m >> 1) & 0x15) != 0
}

impl Search {
    /// C++: Search::Search() plus the table setup of main().
    pub fn new(c: &Cfg) -> Box<Search> {
        let mut allowed = vec![0u8; NS];
        let mut cinf = vec![0u8; NS];
        let mut p = 0usize;
        while p < NS {
            let x = cx(p as i32);
            let y = cy(p as i32);
            let z = cz(p as i32);
            let lexgt = z > 0 || (z == 0 && (y > 0 || (y == 0 && x > 0)));
            let inbox = x.abs() <= 27 && y.abs() <= 27 && z <= 24;
            allowed[p] = if lexgt && inbox { 1 } else { 0 };
            cinf[p] = if allowed[p] != 0 { 0 } else { 0x80 };
            p += 1;
        }
        Box::new(Search {
            c: c.clone(),
            allowed,
            occ: vec![0u8; NS],
            cinf,
            cobl: vec![0u16; NS],
            pb: [0; 2 * MAXN + 10],
            lb: [0; 2 * MAXN + 10],
            nh: 0,
            nt: 0,
            cnt: [0; 3],
            fa: [0; 3],
            la: [0; 3],
            obs: vec![Ob::new(); PW],
            nobs: 0,
            pend: vec![[0; PW]; XN],
            npend: [0; XN],
            ws: vec![[0; PW]; XN],
            nwit: [0; XN],
            tour_giveup: 0,
            st: Stats::new(),
            red: Reducer::new(c.bfs_limit),
            out: Vec::new(),
            hd: 0,
            tl: 0,
            tst: [0; XN],
            zr4: 0,
            rayidx: -1,
            tk: 0,
            crs: [[0; 64]; 3],
            cmn: [0; 3],
            cmx: [0; 3],
            cdef: [0; 3],
            nlo: [0; 3],
            nhi: [0; 3],
            badl: [[0; 64]; 3],
            runm: [[0; 3]; 2],
            aot_l: [0; 3],
            occ_clean: false,
            dirs: [0; MAXN + 1],
            pos: [0; MAXN + 2],
            code: [0; MAXN + 1],
            split_depth: -1,
            replay_len: 0,
            replay: Vec::new(),
            collect_on: false,
            collected: Vec::new(),
            gw: crate::gw3::Gw::new(),
            scr: Scr {
                bb: [0; PW + 1],
                aa: [0; PW + 1],
                suf: [0; PW + 2],
                dp: [[0; 8]; 256],
                pts: [0; PW + 2],
                key: [0; PW + 2],
                inn: [false; PW + 2],
                used: [false; PW + 2],
            },
        })
    }

    #[inline(always)]
    pub fn pp(&self, k: i32) -> i32 {
        self.pb[(OFS + k) as usize]
    }
    #[inline(always)]
    pub fn lt(&self, k: i32) -> i32 {
        self.lb[(OFS + k) as usize]
    }
    #[inline(always)]
    fn occupied(&self, p: i32) -> bool {
        self.occ[p as usize] != 0
    }
    #[inline(always)]
    fn is_allowed(&self, p: i32) -> bool {
        self.allowed[p as usize] != 0
    }

    // ---------------- plane-crossing lemma and stair rule ----------------

    /// C++: Search::owed.
    pub fn owed(&self, a: usize) -> i32 {
        let mut t = 0;
        let mn = imin(self.cmn[a], self.nlo[a]);
        let mx = imax(self.cmx[a], self.nhi[a]);
        let mut p = mn;
        while p < mx {
            let c = self.crs[a][(p + 32) as usize];
            let mut req = if p > mn && p < mx - 1 { 4 } else { 2 };
            if self.c.stair && req == 2 {
                if mx - mn == 1 {
                    if self.badl[a][(mn + 32) as usize] != 0 && self.badl[a][(mx + 32) as usize] != 0 {
                        req = 4;
                    }
                } else if p == mn {
                    if self.badl[a][(mn + 32) as usize] != 0 {
                        req = 4;
                    }
                } else if self.badl[a][(mx + 32) as usize] != 0 {
                    req = 4;
                }
            }
            if a == 2 && self.zr4 != 0 && p == 0 {
                req = 4;
            }
            t += if c >= req { c & 1 } else { req - c };
            p += 1;
        }
        t
    }

    /// C++: plane_step. Returns the saved (smn, smx, sdef, pl).
    pub fn plane_step(&mut self, a: usize, d: i32, from: i32) -> (i32, i32, i32, usize) {
        let c = coord(a as i32, from);
        let c2 = c + if (d & 1) != 0 { -1 } else { 1 };
        let pl = (imin(c, c2) + 32) as usize;
        let smn = self.cmn[a];
        let smx = self.cmx[a];
        let sdef = self.cdef[a];
        self.crs[a][pl] += 1;
        if c2 < self.cmn[a] {
            self.cmn[a] = c2;
        }
        if c2 > self.cmx[a] {
            self.cmx[a] = c2;
        }
        self.cdef[a] = self.owed(a);
        (smn, smx, sdef, pl)
    }

    /// C++: plane_undo.
    pub fn plane_undo(&mut self, a: usize, smn: i32, smx: i32, sdef: i32, pl: usize) {
        self.crs[a][pl] -= 1;
        self.cmn[a] = smn;
        self.cmx[a] = smx;
        self.cdef[a] = sdef;
    }

    /// C++: stair_step.
    pub fn stair_step(&mut self, sd: usize, a: usize, d: i32, from: i32) -> StairSave {
        let mut sv = StairSave { rm: [0; 3], cd: [0; 3], lev: [-1; 3] };
        let mut b = 0;
        while b < 3 {
            sv.rm[b] = self.runm[sd][b];
            sv.cd[b] = self.cdef[b];
            b += 1;
        }
        self.runm[sd][a] = 0;
        let mut b = 0;
        while b < 3 {
            if b != a {
                let old = self.runm[sd][b];
                let nw = old | (1 << d);
                self.runm[sd][b] = nw;
                if !nonmono(old) && nonmono(nw) {
                    let c = coord(b as i32, from) + 32;
                    self.badl[b][c as usize] += 1;
                    sv.lev[b] = c;
                    self.cdef[b] = self.owed(b);
                }
            }
            b += 1;
        }
        sv
    }

    /// C++: stair_undo.
    pub fn stair_undo(&mut self, sd: usize, a: usize, sv: &StairSave) {
        let mut b = 0;
        while b < 3 {
            self.runm[sd][b] = sv.rm[b];
            if sv.lev[b] >= 0 {
                self.badl[b][sv.lev[b] as usize] -= 1;
            }
            if b != a {
                self.cdef[b] = sv.cd[b];
            }
            b += 1;
        }
    }

    /// C++: face_check. Returns (ok, changed).
    pub fn face_check(&mut self, kn: i32, dir: i32) -> (bool, bool) {
        let nx = self.pp(kn);
        let mut changed = false;
        let mut a = 0;
        while a < 3 {
            let c = coord(a, nx);
            let mut l = 0;
            let mut ex = false;
            let mut k = kn - dir;
            while k >= -self.nt && k <= self.nh {
                let q = self.pp(k);
                if coord(a, q) != c {
                    break;
                }
                l += 1;
                if l - mdist(q, nx) >= 4 {
                    ex = true;
                    break;
                }
                k -= dir;
            }
            if ex {
                if a == 2 && c == cz(ORG) {
                    return (false, changed);
                }
                if self.c.plane4 {
                    if c - 1 < self.nlo[a as usize] {
                        self.nlo[a as usize] = c - 1;
                        changed = true;
                    }
                    if c + 1 > self.nhi[a as usize] {
                        self.nhi[a as usize] = c + 1;
                        changed = true;
                    }
                }
            }
            a += 1;
        }
        (true, changed)
    }

    // ---------------- obligations ----------------

    /// C++: curtain2. Fills obs[oi]; returns 1 satisfied, -1 impossible, 0 pending.
    fn curtain2(&mut self, j: i32, i: i32, back: i32, oi: usize) -> i32 {
        self.obs[oi].cnt = 0;
        let mut k = j + 2;
        while k <= i - 1 {
            let s = self.pp(k) + back;
            if self.occupied(s) {
                return 1;
            }
            if self.is_allowed(s) {
                let c = self.obs[oi].cnt;
                self.obs[oi].site[c] = s;
                self.obs[oi].cnt = c + 1;
            }
            k += 1;
        }
        if self.obs[oi].cnt > 0 {
            ob_masks(&mut self.obs[oi]);
        }
        if self.obs[oi].cnt > 0 {
            0
        } else {
            -1
        }
    }

    /// C++: crank_row.
    fn crank_row(&mut self, base: i32, b: i32, k: i32, c: i32, oi: usize) -> i32 {
        self.obs[oi].cnt = 0;
        let mut t = 0;
        while t <= k {
            let s = base + t * DELTA[b as usize] + DELTA[c as usize];
            if self.occupied(s) {
                return 1;
            }
            if self.is_allowed(s) {
                let cn = self.obs[oi].cnt;
                self.obs[oi].site[cn] = s;
                self.obs[oi].cnt = cn + 1;
            }
            t += 1;
        }
        if self.obs[oi].cnt > 0 {
            ob_masks(&mut self.obs[oi]);
        }
        if self.obs[oi].cnt > 0 {
            0
        } else {
            -1
        }
    }

    /// C++: single.
    fn single(&mut self, s: i32, oi: usize) -> i32 {
        if self.occupied(s) {
            return 1;
        }
        if !self.is_allowed(s) {
            return -1;
        }
        self.obs[oi].cnt = 1;
        self.obs[oi].site[0] = s;
        ob_masks(&mut self.obs[oi]);
        0
    }

    // ---------------- travel bounds ----------------

    /// Lower the corner lo to the point c1, on the axes q0 .. 2.
    fn widen_lo(lo: [i32; 3], c1: [i32; 3], q0: usize) -> [i32; 3] {
        let mut lo = lo;
        let mut q = q0;
        while q < 3 {
            if c1[q] < lo[q] {
                lo[q] = c1[q];
            }
            q += 1;
        }
        lo
    }

    /// Raise the corner hi to the point c1, on the axes q0 .. 2.
    fn widen_hi(hi: [i32; 3], c1: [i32; 3], q0: usize) -> [i32; 3] {
        let mut hi = hi;
        let mut q = q0;
        while q < 3 {
            if c1[q] > hi[q] {
                hi[q] = c1[q];
            }
            q += 1;
        }
        hi
    }

    /// First axis widened by an obligation with cnt sites and index oi: all axes for a single site,
    /// axes 1, 2 for the ray obligation (-tauax), none otherwise (3).
    fn widen_from(&self, cnt: usize, oi: i32) -> usize {
        if cnt == 1 {
            0
        } else if self.c.tauax && oi == self.rayidx {
            1
        } else {
            3
        }
    }

    /// The low corner of the box of the single-site obligations of list li (and of the ray obligation).
    fn need3_lo(&self, li: usize, np: usize) -> [i32; 3] {
        let mut lo = [cx(self.tl), cy(self.tl), cz(self.tl)];
        let mut a = 0;
        while a < np {
            let oi = self.pend[li][a];
            let cnt = self.obs[oi as usize].cnt;
            let c1 = self.obs[oi as usize].c1;
            let q0 = self.widen_from(cnt, oi);
            lo = Self::widen_lo(lo, c1, q0);
            a += 1;
        }
        lo
    }

    /// The high corner of the same box.
    fn need3_hi(&self, li: usize, np: usize) -> [i32; 3] {
        let mut hi = [cx(self.tl), cy(self.tl), cz(self.tl)];
        let mut a = 0;
        while a < np {
            let oi = self.pend[li][a];
            let cnt = self.obs[oi as usize].cnt;
            let c1 = self.obs[oi as usize].c1;
            let q0 = self.widen_from(cnt, oi);
            hi = Self::widen_hi(hi, c1, q0);
            a += 1;
        }
        hi
    }

    /// Some obligation of list li has more than one site.
    fn need3_multi_any(&self, li: usize, np: usize) -> bool {
        let mut multi = false;
        let mut a = 0;
        while a < np && !multi {
            let oi = self.pend[li][a];
            multi = self.obs[oi as usize].cnt != 1;
            a += 1;
        }
        multi
    }

    /// The travel need on each axis of a walk from c0 to ct that visits [l, h].
    fn need3_trav(c0: [i32; 3], ct: [i32; 3], l: [i32; 3], h: [i32; 3]) -> [i32; 3] {
        [trav(c0[0], ct[0], l[0], h[0]), trav(c0[1], ct[1], l[1], h[1]), trav(c0[2], ct[2], l[2], h[2])]
    }

    /// -ax1d: insert (b, c) into the list scr.bb/scr.aa (sorted by decreasing b) of length k.
    fn ax1d_insert(&mut self, k: usize, b: i32, c: i32) {
        let mut j = k;
        while j > 0 && self.scr.bb[j - 1] < b {
            self.scr.bb[j] = self.scr.bb[j - 1];
            self.scr.aa[j] = self.scr.aa[j - 1];
            j -= 1;
        }
        self.scr.bb[j] = b;
        self.scr.aa[j] = c;
    }

    /// -ax1d: for axis q, collect in scr.bb/scr.aa the (below, above) escape sites of the multi-site
    /// obligations that miss the window [l, h]; returns their number k.
    fn ax1d_collect(&mut self, q: usize, l: i32, h: i32, li: usize, np: usize) -> usize {
        let big: i32 = 1 << 20;
        let mut k = 0usize;
        let lb = l + 32;
        let hb = h + 32;
        let mut a = 0;
        while a < np {
            let oi = self.pend[li][a] as usize;
            let cnt = self.obs[oi].cnt;
            let m = self.obs[oi].cm[q];
            if cnt > 1 {
                let wmask: u64 = win_mask(lb, hb);
                let inside = shr64(m, lb) & wmask;
                if inside == 0 {
                    let b = site_below(m, lb, -big);
                    let c = site_above(m, hb, big);
                    self.ax1d_insert(k, b, c);
                    k += 1;
                }
            }
            a += 1;
        }
        k
    }

    /// -ax1d: the best (smallest) travel over the ways to leave the window to the escape sites
    /// collected by ax1d_collect (k of them) on axis q.
    fn ax1d_best(&mut self, k: usize, c0: i32, ct: i32, l: i32, h: i32) -> i32 {
        let big: i32 = 1 << 20;
        self.scr.suf[k] = -big;
        let mut j = k;
        while j > 0 {
            j -= 1;
            self.scr.suf[j] = if self.scr.aa[j] > self.scr.suf[j + 1] { self.scr.aa[j] } else { self.scr.suf[j + 1] };
        }
        let mut best = big;
        let mut i = 0;
        let mut done = false;
        while i <= k && !done {
            let l2 = if i == 0 { l } else { self.scr.bb[i - 1] };
            if l2 <= -big {
                done = true;
            } else {
                if self.scr.suf[i] < big {
                    let h2 = imax(self.scr.suf[i], h);
                    let b = trav(c0, ct, l2, h2);
                    if b < best {
                        best = b;
                    }
                }
                i += 1;
            }
        }
        best
    }

    /// -ax1d: the travel need tq raised by the multi-site obligations, axis by axis.
    fn need3_ax1d(&mut self, c0: [i32; 3], ct: [i32; 3], l: [i32; 3], h: [i32; 3], tq: [i32; 3], li: usize, np: usize) -> [i32; 3] {
        let mut tq = tq;
        let mut q = 0;
        while q < 3 {
            let k = self.ax1d_collect(q, l[q], h[q], li, np);
            if k != 0 {
                let best = self.ax1d_best(k, c0[q], ct[q], l[q], h[q]);
                if best > tq[q] {
                    tq[q] = best;
                }
            }
            q += 1;
        }
        tq
    }

    /// The travel need on axis q forced by one multi-site obligation with axis mask m: the cheaper of
    /// the nearest site below and the nearest site above the window [l, h]; t0 when a site is inside.
    fn multi_need(m: u64, c0: i32, ct: i32, l: i32, h: i32, t0: i32) -> i32 {
        let lb = l + 32;
        let hb = h + 32;
        let inside = shr64(m, lb) & win_mask(lb, hb);
        if inside != 0 {
            t0
        } else {
            let sb = site_below(m, lb, 100000);
            let sa = site_above(m, hb, 100000);
            let mut bst = 1 << 20;
            if sb != 100000 {
                bst = imin(bst, trav(c0, ct, sb, h));
            }
            if sa != 100000 {
                bst = imin(bst, trav(c0, ct, l, sa));
            }
            bst
        }
    }

    /// The travel need tq raised by each multi-site obligation of list li (each alone), axis by axis.
    fn need3_multi(&self, c0: [i32; 3], ct: [i32; 3], l: [i32; 3], h: [i32; 3], tq: [i32; 3], li: usize, np: usize) -> [i32; 3] {
        let t0 = tq;
        let mut tq = tq;
        let mut a = 0;
        while a < np {
            let oi = self.pend[li][a] as usize;
            let cnt = self.obs[oi].cnt;
            if cnt > 1 {
                let cm = self.obs[oi].cm;
                let mut q = 0;
                while q < 3 {
                    let best = Self::multi_need(cm[q], c0[q], ct[q], l[q], h[q], t0[q]);
                    if best > tq[q] {
                        tq[q] = best;
                    }
                    q += 1;
                }
            }
            a += 1;
        }
        tq
    }

    /// C++: need3 (one pass over the obligations of list li; also returns lo/hi).
    /// Returns (tq, lo, hi).
    pub fn need3(&mut self, from: i32, li: usize, np: usize) -> ([i32; 3], [i32; 3], [i32; 3]) {
        let c0 = [cx(from), cy(from), cz(from)];
        let ct = [cx(self.tl), cy(self.tl), cz(self.tl)];
        let lo = self.need3_lo(li, np);
        let hi = self.need3_hi(li, np);
        let multi = self.need3_multi_any(li, np);
        let mut l = [0i32; 3];
        let mut h = [0i32; 3];
        let mut q = 0;
        while q < 3 {
            l[q] = imin(lo[q], c0[q]);
            h[q] = imax(hi[q], c0[q]);
            q += 1;
        }
        let mut tq = Self::need3_trav(c0, ct, l, h);
        if self.c.aotm && multi && self.c.ax1d {
            tq = self.need3_ax1d(c0, ct, l, h, tq, li, np);
        } else if self.c.aotm && multi {
            tq = self.need3_multi(c0, ct, l, h, tq, li, np);
        }
        (tq, lo, hi)
    }

    /// C++: owed_plane.
    #[inline(always)]
    fn owed_plane(&self, a: usize, p: i32, mn: i32, mx: i32) -> i32 {
        if p < mn || p >= mx {
            return 0;
        }
        let c = self.crs[a][(p + 32) as usize];
        let mut req = if p > mn && p < mx - 1 { 4 } else { 2 };
        if self.c.stair && req == 2 {
            if mx - mn == 1 {
                if self.badl[a][(mn + 32) as usize] != 0 && self.badl[a][(mx + 32) as usize] != 0 {
                    req = 4;
                }
            } else if p == mn {
                if self.badl[a][(mn + 32) as usize] != 0 {
                    req = 4;
                }
            } else if self.badl[a][(mx + 32) as usize] != 0 {
                req = 4;
            }
        }
        if a == 2 && self.zr4 != 0 && p == 0 {
            req = 4;
        }
        if c >= req {
            c & 1
        } else {
            req - c
        }
    }

    /// C++: plane_route_need.
    fn plane_route_need(&self, q: usize, c0: i32, ct: i32, lo: i32, hi: i32) -> i32 {
        let l = imin(lo, c0);
        let h = imax(hi, c0);
        let mn = imin(self.cmn[q], self.nlo[q]);
        let mx = imax(self.cmx[q], self.nhi[q]);
        let a = imin(l, mn);
        let b = imax(h, mx);
        let mut tot0 = 0;
        let mut tot1 = 0;
        let mut p = a;
        while p < b {
            let ow = self.owed_plane(q, p, mn, mx);
            let s0 = c0 <= p;
            let sl = l <= p;
            let sh = h <= p;
            let st_ = ct <= p;
            let r0 = (s0 != sl) as i32 + (sl != sh) as i32 + (sh != st_) as i32;
            let r1 = (s0 != sh) as i32 + (sh != sl) as i32 + (sl != st_) as i32;
            tot0 += imax(r0, ow);
            tot1 += imax(r1, ow);
            p += 1;
        }
        imin(tot0, tot1)
    }

    /// C++: aot_ok (axis-ordered travel test on the obligation list li). Stores aot_l.
    pub fn aot_ok(&mut self, li: usize, nn: usize) -> bool {
        let (tq, lo, hi) = self.need3(self.hd, li, nn);
        let mut l = [0i32; 3];
        let mut q = 0;
        while q < 3 {
            let c0 = coord(q as i32, self.hd);
            let ct = coord(q as i32, self.tl);
            let mut t = tq[q];
            if self.c.aotc && self.cdef[q] > t {
                t = self.cdef[q];
            }
            if self.c.aotp && self.c.prime {
                let t2 = self.plane_route_need(q, c0, ct, lo[q], hi[q]);
                if t2 > t {
                    t = t2;
                }
            }
            l[q] = (self.cnt[q] + t + 1) & !1;
            q += 1;
        }
        self.aot_l = l;
        let z = l[2];
        let y = imax(l[1], z);
        let x = imax(l[0], y);
        x + y + z <= self.c.n
    }

    /// C++: pre1_ok (phase-1 aot bound on the parent obligation list).
    fn pre1_ok(&self, li: usize, np: usize) -> bool {
        let c0 = [cx(self.hd), cy(self.hd), cz(self.hd)];
        let ct = [cx(self.tl), cy(self.tl), cz(self.tl)];
        let mut lo = ct;
        let mut hi = ct;
        let tauax = self.c.tauax;
        let rayidx = self.rayidx;
        let mut a = 0;
        while a < np {
            let oi = self.pend[li][a];
            // single-site obligation: all three axes; the ray obligation (-tauax): axes 1 and 2 only
            let cnt = self.ob_cnt(oi as usize);
            let ray = tauax && oi == rayidx;
            let q0 = if cnt == 1 {
                0
            } else if ray {
                1
            } else {
                3
            };
            let c1 = [self.ob_c1(oi as usize, 0), self.ob_c1(oi as usize, 1), self.ob_c1(oi as usize, 2)];
            if q0 <= 0 {
                (lo[0], hi[0]) = widen1(lo[0], hi[0], c1[0]);
            }
            if q0 <= 1 {
                (lo[1], hi[1]) = widen1(lo[1], hi[1], c1[1]);
            }
            if q0 <= 2 {
                (lo[2], hi[2]) = widen1(lo[2], hi[2], c1[2]);
            }
            a += 1;
        }
        let mut l3 = [0i32; 3];
        let mut q = 0;
        while q < 3 {
            let l = imin(lo[q], c0[q]);
            let h = imax(hi[q], c0[q]);
            let mut t = trav(c0[q], ct[q], l, h);
            if self.c.aotc && self.cdef[q] > t {
                t = self.cdef[q];
            }
            l3[q] = (self.cnt[q] + t + 1) & !1;
            q += 1;
        }
        let z = l3[2];
        let y = imax(l3[1], z);
        let x = imax(l3[0], y);
        x + y + z <= self.c.n
    }

    /// C++: hk_len (exact shortest path from -> all k points -> Tl, Held-Karp over subsets).
    /// The k points are scr.pts[2..2+k]; the table is the scratch scr.dp (no zeroing per call).
    fn hk_len(&mut self, from: i32, k: usize) -> i32 {
        let full = (1usize << k) - 1;
        let mut dq = [[0i32; 8]; 8];
        let mut i = 0;
        while i < k {
            let mut j = 0;
            while j < k {
                dq[i][j] = mdist(self.scr.pts[2 + i], self.scr.pts[2 + j]);
                j += 1;
            }
            i += 1;
        }
        let mut i = 0;
        while i < k {
            self.scr.dp[1 << i][i] = mdist(from, self.scr.pts[2 + i]);
            i += 1;
        }
        let mut m = 1;
        while m <= full {
            if (m & (m - 1)) == 0 {
                m += 1;
                continue;
            }
            let mut i = 0;
            while i < k {
                if (m >> i) & 1 == 0 {
                    i += 1;
                    continue;
                }
                let m0 = m ^ (1 << i);
                let mut b = 1 << 20;
                let mut j = 0;
                while j < k {
                    if (m0 >> j) & 1 != 0 {
                        let v = self.scr.dp[m0][j] + dq[j][i];
                        if v < b {
                            b = v;
                        }
                    }
                    j += 1;
                }
                self.scr.dp[m][i] = b;
                i += 1;
            }
            m += 1;
        }
        let mut best = 1 << 20;
        let mut i = 0;
        while i < k {
            let v = self.scr.dp[full][i] + mdist(self.scr.pts[2 + i], self.tl);
            if v < best {
                best = v;
            }
            i += 1;
        }
        best
    }

    /// The site of the a-th pending obligation of list li if it has exactly one site, else -1
    /// (sites are lattice indices, never negative).
    fn single_site(&self, li: usize, a: usize) -> i32 {
        let o = self.pend[li][a] as usize;
        if self.obs[o].cnt == 1 {
            self.obs[o].site[0]
        } else {
            -1
        }
    }

    /// hkw: extra length of the path nx, row[0..m2], tl when s2 is inserted at position qq.
    fn ins_cost(row: &[i32; PW], tl: i32, nx: i32, s2: i32, m2: usize, qq: usize) -> i32 {
        let prev = if qq == 0 { nx } else { row[qq - 1] };
        let nxt = if qq == m2 { tl } else { row[qq] };
        mdist(prev, s2) + mdist(s2, nxt) - mdist(prev, nxt)
    }

    /// Sets entry q of the witness row i1.
    fn ws_set(&mut self, i1: usize, q: usize, v: i32) {
        self.ws[i1][q] = v;
    }

    /// Entry q of the witness row i1 (a plain read, kept in a function of its own for Aeneas).
    fn ws_get(&self, i1: usize, q: usize) -> i32 {
        self.ws[i1][q]
    }

    /// hkw: the first unused point among scr.pts[2..2+k] equal to sp is marked used and appended to
    /// the witness ws[i1] at position m2. Returns whether there was one. (C++: the inner loop with break.)
    fn hkw_take(&mut self, i1: usize, k: usize, sp: i32, m2: usize) -> bool {
        let mut i = 0;
        let mut found = false;
        while i < k && !found {
            if !self.scr.used[i] && self.scr.pts[2 + i] == sp {
                self.scr.used[i] = true;
                self.ws[i1][m2] = sp;
                found = true;
            }
            i += 1;
        }
        found
    }

    /// hkw: the cheapest position for s2 in the path nx, ws[i1][0..m2], Tl (the first one on ties).
    fn hkw_best_pos(&self, i1: usize, nx: i32, s2: i32, m2: usize) -> usize {
        Self::best_pos_from(&self.ws[i1], self.tl, nx, s2, m2, 0, 1048576, 0)
    }

    /// The scan of hkw_best_pos from position qq on, with the best cost bc found so far at position bp.
    /// Written as a tail recursion (a loop with a call and two carried values fails in Aeneas).
    fn best_pos_from(row: &[i32; PW], tl: i32, nx: i32, s2: i32, m2: usize, qq: usize, bc: i32, bp: usize) -> usize {
        if qq > m2 {
            bp
        } else {
            let c = Self::ins_cost(row, tl, nx, s2, m2, qq);
            if c < bc {
                Self::best_pos_from(row, tl, nx, s2, m2, qq + 1, c, qq)
            } else {
                Self::best_pos_from(row, tl, nx, s2, m2, qq + 1, bc, bp)
            }
        }
    }

    /// hkw: inserts the point s2 into the witness ws[i1][0..m2] (a path from nx to Tl) at the cheapest
    /// position, the first one on ties.
    fn hkw_insert(&mut self, i1: usize, nx: i32, s2: i32, m2: usize) {
        let bp = self.hkw_best_pos(i1, nx, s2, m2);
        let mut qq = m2;
        while qq > bp {
            let v = self.ws_get(i1, qq - 1);
            self.ws_set(i1, qq, v);
            qq -= 1;
        }
        self.ws_set(i1, bp, s2);
    }

    /// hkw: length of the path nx, ws[i1][0..m2], Tl.
    fn hkw_cost(&self, i1: usize, nx: i32, m2: usize) -> i32 {
        let mut cost = 0;
        let mut at = nx;
        let mut qq = 0;
        while qq < m2 {
            cost += mdist(at, self.ws[i1][qq]);
            at = self.ws[i1][qq];
            qq += 1;
        }
        cost + mdist(at, self.tl)
    }

    /// C++: tour_ok, the -mstonly branch (spanning tree / Held-Karp over head end, tail end and single sites).
    /// The loops that touch self.scr and self.ws are in the helpers hkw_take, hkw_insert, hkw_cost,
    /// mst_ok, prim_pick, prim_relax: Aeneas rejects such a loop nested in another loop.
    fn tour_ok(&mut self, i1: usize, nx: i32, li: usize, nn: usize, r1: i32) -> bool {
        self.nwit[i1] = 0;
        let mut np2 = 0usize;
        self.scr.pts[np2] = nx;
        np2 += 1;
        self.scr.pts[np2] = self.tl;
        np2 += 1;
        let mut a = 0;
        while a < nn {
            let s0 = self.single_site(li, a);
            if s0 >= 0 {
                self.scr.pts[np2] = s0;
                np2 += 1;
            }
            a += 1;
        }
        if np2 <= 3 {
            self.tour_giveup += 1;
            return true;
        }
        let k = np2 - 2;
        if self.c.hkw {
            let mut i = 0;
            while i < k {
                self.scr.used[i] = false;
                i += 1;
            }
            let mut m2 = 0usize;
            let mut a = 0;
            while a < self.nwit[i1 - 1] {
                let sp = self.ws[i1 - 1][a];
                if self.hkw_take(i1, k, sp, m2) {
                    m2 += 1;
                }
                a += 1;
            }
            let mut i = 0;
            while i < k {
                if !self.scr.used[i] {
                    let s2 = self.scr.pts[2 + i];
                    self.hkw_insert(i1, nx, s2, m2);
                    m2 += 1;
                }
                i += 1;
            }
            let cost = self.hkw_cost(i1, nx, m2);
            self.nwit[i1] = m2;
            if cost <= r1 {
                self.tour_giveup += 1;
                return true;
            }
        }
        if self.c.hkw && (k as i32) <= self.c.hkk {
            if !self.mst_ok(np2, r1) {
                return false;
            }
        }
        if (k as i32) <= self.c.hkk {
            if self.hk_len(nx, k) > r1 {
                return false;
            }
            self.tour_giveup += 1;
            return true;
        }
        if !self.mst_ok(np2, r1) {
            return false;
        }
        self.tour_giveup += 1;
        true
    }

    /// The Prim spanning-tree loop of tour_ok over scr.pts[0..np2]: false iff the tree is longer than r1.
    fn mst_ok(&mut self, np2: usize, r1: i32) -> bool {
        let mut a = 0;
        while a < np2 {
            self.scr.key[a] = mdist(self.scr.pts[0], self.scr.pts[a]);
            self.scr.inn[a] = false;
            a += 1;
        }
        self.scr.inn[0] = true;
        let mut total = 0;
        let mut r = 1;
        let mut over = false;
        while r < np2 && !over {
            let b = self.prim_pick(np2);
            self.scr.inn[b] = true;
            total += self.scr.key[b];
            if total > r1 {
                over = true;
            } else {
                self.prim_relax(np2, b);
            }
            r += 1;
        }
        !over
    }

    /// Prim step: the point outside the tree with the smallest key (the first one on ties), or np2 if none.
    /// Split out of mst_ok because Aeneas rejects a loop on `self` state nested in another loop.
    fn prim_pick(&self, np2: usize) -> usize {
        let mut b = np2; // none
        let mut a = 0;
        while a < np2 {
            if !self.scr.inn[a] && (b == np2 || self.scr.key[a] < self.scr.key[b]) {
                b = a;
            }
            a += 1;
        }
        b
    }

    /// Prim step: lowers the keys of the points outside the tree by their distance to b.
    fn prim_relax(&mut self, np2: usize, b: usize) {
        let mut a = 0;
        while a < np2 {
            if !self.scr.inn[a] {
                let dd = mdist(self.scr.pts[b], self.scr.pts[a]);
                if dd < self.scr.key[a] {
                    self.scr.key[a] = dd;
                }
            }
            a += 1;
        }
    }

    // ---------------- tau rule ----------------

    fn taul(c: i32) -> i32 {
        if c < 2 {
            c ^ 1
        } else {
            c
        }
    }

    /// C++: tau_dec. -1 undecided, 1 P > tau P, 0 P < tau P.
    /// Control flow: `res` is -2 while a scan is running; a scan stops as soon as it is set
    /// (no return inside a loop, which Aeneas cannot translate).
    fn tau_dec(&mut self) -> i32 {
        let n = self.c.n;
        if self.nh < 1 || self.nt < 1 {
            return -1;
        }
        let mut k = 0;
        while k < self.nh && self.lt(k) == 0 {
            k += 1;
        }
        if k == self.nh {
            return -1;
        }
        self.tk = k;
        let mut res = -2;
        if k == 0 {
            let mut j = 0;
            while j < 2 && res == -2 {
                if j >= self.nt {
                    res = -1;
                } else {
                    let c = self.lt(-1 - j) ^ 1;
                    if c < 2 {
                        res = (c == 1) as i32;
                    }
                }
                j += 1;
            }
            let mut i = 0;
            while i < n - 2 && res == -2 {
                if i >= self.nh {
                    res = -1;
                } else {
                    let c = self.lt(i);
                    if c < 2 {
                        res = (c == 1) as i32;
                    }
                }
                i += 1;
            }
        } else {
            let mut j = 0;
            while j < n - k && res == -2 {
                let p1 = k + j;
                let p2 = n - 1 - j;
                if !(p1 < self.nh || p1 >= n - self.nt) || !(p2 < self.nh || p2 >= n - self.nt) {
                    res = -1;
                } else {
                    let h = if p1 < self.nh { self.lt(p1) } else { self.lt(p1 - n) };
                    let t2 = if p2 < self.nh { self.lt(p2) } else { self.lt(p2 - n) };
                    let tt = Self::taul(t2 ^ 1);
                    if h != tt {
                        res = (h > tt) as i32;
                    }
                }
                j += 1;
            }
        }
        if res == -2 {
            0
        } else {
            res
        }
    }

    /// C++: tau_leaf_cut (exact rule on the finished word). Same control flow as tau_dec:
    /// `res` is -1 while a scan runs, then 0 (false) or 1 (true).
    fn tau_leaf_cut(&self) -> bool {
        let n = self.c.n;
        let mut k = 0;
        while self.dirs[k as usize] == 0 {
            k += 1;
        }
        if self.c.tau == 1 {
            let mut i = 0;
            let mut over = false;
            while i < n && !over {
                let p = self.pos[i as usize];
                if cz(p) == cz(ORG) && cy(p) == cy(ORG) && cx(p) - cx(ORG) > k {
                    over = true;
                }
                i += 1;
            }
            if over {
                return false;
            }
        }
        let mut res = -1;
        if k == 0 {
            let mut j = 0;
            while j < 2 && res < 0 {
                let c = self.dirs[(n - 1 - j) as usize] ^ 1;
                if c < 2 {
                    res = (c == 1) as i32;
                }
                j += 1;
            }
            let mut i = 0;
            while i < n - 2 && res < 0 {
                let c = self.dirs[i as usize];
                if c < 2 {
                    res = (c == 1) as i32;
                }
                i += 1;
            }
        } else {
            let mut j = 0;
            while j < n - k && res < 0 {
                let h = self.dirs[(k + j) as usize];
                let tt = Self::taul(self.dirs[(n - 1 - j) as usize] ^ 1);
                if h != tt {
                    res = (h > tt) as i32;
                }
                j += 1;
            }
        }
        res == 1
    }

    // ---------------- node update ----------------

    /// Number of sites of obligation o (a plain read: Aeneas needs the reads through self.obs in functions of their own).
    fn ob_cnt(&self, o: usize) -> usize {
        self.obs[o].cnt
    }

    /// Site u of obligation o.
    fn ob_site(&self, o: usize, u: usize) -> i32 {
        self.obs[o].site[u]
    }

    /// Coordinate q of the first site of obligation o (C++: Ob::c1).
    fn ob_c1(&self, o: usize, q: usize) -> i32 {
        self.obs[o].c1[q]
    }

    /// Do the pending obligations a..nn of list t all satisfy ob_fine? A recursion in place of a loop (Aeneas).
    fn obs_fine_from(&self, t: usize, a: usize, nn: usize, r1: i32) -> bool {
        if a >= nn {
            true
        } else {
            let oi = self.pend[t][a] as usize;
            self.ob_fine(oi, r1) && self.obs_fine_from(t, a + 1, nn, r1)
        }
    }

    /// Does obligation o contain the site nx? (nxb, nyb, nzb: the coordinate bits of nx, a quick filter.)
    fn ob_has_site(&self, o: usize, nx: i32, nxb: u64, nyb: u64, nzb: u64) -> bool {
        (self.obs[o].cm[0] & nxb) != 0
            && (self.obs[o].cm[1] & nyb) != 0
            && (self.obs[o].cm[2] & nzb) != 0
            && self.find_site(o, 0, self.ob_cnt(o), nx)
    }

    /// Is nx one of the sites u..cnt of obligation o? A tail recursion (Aeneas rejects the loop with the
    /// early exit here).
    fn find_site(&self, o: usize, u: usize, cnt: usize, nx: i32) -> bool {
        if u >= cnt {
            false
        } else if self.ob_site(o, u) == nx {
            true
        } else {
            self.find_site(o, u + 1, cnt, nx)
        }
    }

    /// Number of free neighbours of the site s, counted up to 2 (Hd and Tl count as free).
    fn free_nbrs(&self, s: i32) -> i32 {
        let mut av = 0;
        let mut q = 0;
        while q < 6 && av < 2 {
            let w = s + DELTA[q];
            if w == self.hd || w == self.tl || (!self.occupied(w) && self.is_allowed(w)) {
                av += 1;
            }
            q += 1;
        }
        av
    }

    /// Reach and two free neighbours: does obligation oi have a site within reach r1 with two free neighbours?
    fn ob_fine(&self, oi: usize, r1: i32) -> bool {
        let cnt = self.ob_cnt(oi);
        let mut fine = false;
        let mut u = 0;
        while u < cnt && !fine {
            let s = self.ob_site(oi, u);
            if mdist(self.hd, s) + mdist(s, self.tl) <= r1 {
                fine = self.free_nbrs(s) >= 2;
            }
            u += 1;
        }
        fine
    }

    /// C++: update2 (obligations and tests after the step that created letter li; side 0 head, 1 tail).
    /// The curtain obligations of the new step.
    /// Returns (false, _) if the node is cut, else (true, the new number of pending obligations).
    /// Part of update2, split out for Aeneas.
    fn upd_curtain(&mut self, side: i32, li: i32, ofa: i32, ola: i32, t: usize, mut nn: usize, e: i32) -> (bool, usize) {
        if side == 0 {
            let j = ola;
            if j != NONE && self.lt(j) == (e ^ 1) {
                let back = DELTA[(self.lt(j) ^ 1) as usize];
                let r = self.curtain2(j, li, back, self.nobs);
                if r == -1 {
                    return (false, nn);
                }
                if r == 0 {
                    self.pend[t][nn] = self.nobs as i32;
                    nn += 1;
                    self.nobs += 1;
                }
            }
        } else {
            let i = ofa;
            if i != NONE && self.lt(i) == (e ^ 1) {
                let back = DELTA[(e ^ 1) as usize];
                let r = self.curtain2(li, i, back, self.nobs);
                if r == -1 {
                    return (false, nn);
                }
                if r == 0 {
                    self.pend[t][nn] = self.nobs as i32;
                    nn += 1;
                    self.nobs += 1;
                }
            }
        }
        (true, nn)
    }

    /// The PSI obligation (DMON7).
    /// Returns (false, _) if the node is cut, else (true, the new number of pending obligations).
    /// Part of update2, split out for Aeneas.
    fn upd_psi(&mut self, side: i32, li: i32, nx: i32, t: usize, mut nn: usize, e: i32) -> (bool, usize) {
        // PSI (DMON7)
        {
            let mut s = -1;
            if side == 0 {
                if li >= 1 {
                    s = psi_site(self.pp(li - 1), self.lt(li - 1), e, nx);
                }
            } else if self.nt >= 2 {
                s = psi_site(nx, e, self.lt(li + 1), self.pp(li + 2));
            }
            if s >= 0 {
                let r = self.single(s, self.nobs);
                if r == -1 {
                    return (false, nn);
                }
                if r == 0 {
                    self.pend[t][nn] = self.nobs as i32;
                    nn += 1;
                    self.nobs += 1;
                }
            }
        }
        (true, nn)
    }

    /// The crank obligations.
    /// Returns (false, _) if the node is cut, else (true, the new number of pending obligations).
    /// Part of update2, split out for Aeneas.
    fn upd_crank(&mut self, side: i32, li: i32, t: usize, mut nn: usize, e: i32) -> (bool, usize) {
        if self.c.crank {
            let mut st0 = 0;
            let mut k = 0;
            let mut b = -1;
            let mut hat = false;
            if side == 0 && e == 5 {
                let mut j = li - 1;
                if j >= -self.nt && self.lt(j) < 4 {
                    b = self.lt(j);
                    while j >= -self.nt && self.lt(j) == b {
                        j -= 1;
                        k += 1;
                    }
                    if j >= -self.nt && self.lt(j) == 4 {
                        hat = true;
                        st0 = j;
                    }
                }
            } else if side == 1 && e == 4 {
                let mut j = li + 1;
                if j <= self.nh - 1 && self.lt(j) < 4 {
                    b = self.lt(j);
                    while j <= self.nh - 1 && self.lt(j) == b {
                        j += 1;
                        k += 1;
                    }
                    if j <= self.nh - 1 && self.lt(j) == 5 {
                        hat = true;
                        st0 = li;
                    }
                }
            }
            if hat {
                let base = self.pp(st0);
                let mut c = 0;
                let mut dead = false;
                while c < 4 && !dead {
                    if (c >> 1) != (b >> 1) {
                        let r = self.crank_row(base, b, k, c, self.nobs);
                        if r == -1 {
                            dead = true;
                        } else if r == 0 {
                            self.pend[t][nn] = self.nobs as i32;
                            nn += 1;
                            self.nobs += 1;
                        }
                    }
                    c += 1;
                }
                if dead {
                    return (false, nn);
                }
            }
        }
        (true, nn)
    }

    /// The tau rule: its decision and the ray obligation.
    /// Returns (false, _) if the node is cut, else (true, the new number of pending obligations).
    /// Part of update2, split out for Aeneas.
    fn upd_tau(&mut self, t: usize, r1: i32, mut nn: usize) -> (bool, usize) {
        if self.c.tau != 0 {
            self.tst[t] = self.tst[t - 1];
            if self.tst[t] == -1 {
                let d = self.tau_dec();
                if d != -1 {
                    self.tst[t] = 0;
                    if d == 1 {
                        self.st.taudec += 1;
                        let mut hit = false;
                        let mut x = self.tk + 1;
                        while x <= 27 && !hit {
                            if self.occupied(ORG + x) {
                                hit = true;
                            }
                            x += 1;
                        }
                        if !hit {
                            let oi = self.nobs;
                            self.obs[oi].cnt = 0;
                            let mut x = self.tk + 1;
                            while x <= 27 {
                                let s = ORG + x;
                                if self.is_allowed(s) && mdist(self.hd, s) + mdist(s, self.tl) <= r1 {
                                    let c = self.obs[oi].cnt;
                                    self.obs[oi].site[c] = s;
                                    self.obs[oi].cnt = c + 1;
                                }
                                x += 1;
                            }
                            if self.obs[oi].cnt == 0 {
                                return (false, nn);
                            }
                            self.st.tauob += 1;
                            ob_masks(&mut self.obs[oi]);
                            self.rayidx = oi as i32;
                            self.pend[t][nn] = oi as i32;
                            nn += 1;
                            self.nobs += 1;
                            if self.c.tauz && self.c.stair {
                                self.zr4 = 1;
                                if self.nhi[2] < 1 {
                                    self.nhi[2] = 1;
                                }
                                self.cdef[2] = self.owed(2);
                                if self.cdef[0] + self.cdef[1] + self.cdef[2] > r1 {
                                    return (false, nn);
                                }
                            }
                        }
                    }
                }
            }
        }
        (true, nn)
    }

    // ---------------- composed-move library (-lib) ----------------

    /// The first index i with LIB_KEY[i] >= key (binary search; LIB_N if none).
    fn lib_find(key: i32) -> usize {
        let mut lo = 0usize;
        let mut hi = LIB_N;
        while lo < hi {
            let mid = (lo + hi) / 2;
            if LIB_KEY[mid] < key {
                lo = mid + 1;
            } else {
                hi = mid;
            }
        }
        lo
    }

    /// The obligation of library entry i for the arc whose first vertex is base: fills obs[oi] with the free allowed
    /// cells. Returns 1 satisfied (a cell is a vertex), -1 impossible (no cell left), 0 pending. As crank_row.
    fn lib_row(&mut self, base: i32, i: usize, oi: usize) -> i32 {
        self.obs[oi].cnt = 0;
        let nc = LIB_NC[i] as usize;
        let mut res = 0;
        let mut k = 0;
        while k < nc && res == 0 {
            let s = base + LIB_C[4 * i + k];
            if self.occupied(s) {
                res = 1;
            } else if self.is_allowed(s) {
                let c = self.obs[oi].cnt;
                self.obs[oi].site[c] = s;
                self.obs[oi].cnt = c + 1;
            }
            k += 1;
        }
        if res == 0 {
            if self.obs[oi].cnt > 0 {
                ob_masks(&mut self.obs[oi]);
            } else {
                res = -1;
            }
        }
        res
    }

    /// The entries i, i+1, ... with key `key`, for the arc whose first vertex is base: their obligations are added
    /// to the list t. Returns (false, _) if one is impossible. A tail recursion (Aeneas: early exit). When the
    /// obligation arrays are full an entry is skipped, which only weakens the pruning.
    fn lib_obs_from(&mut self, i: usize, key: i32, base: i32, t: usize, nn: usize) -> (bool, usize) {
        if i >= LIB_N || LIB_KEY[i] != key {
            (true, nn)
        } else if self.nobs + 1 >= PW || nn + 1 >= PW {
            (true, nn)
        } else {
            let r = self.lib_row(base, i, self.nobs);
            if r == -1 {
                (false, nn)
            } else if r == 0 {
                self.pend[t][nn] = self.nobs as i32;
                self.nobs += 1;
                self.lib_obs_from(i + 1, key, base, t, nn + 1)
            } else {
                self.lib_obs_from(i + 1, key, base, t, nn)
            }
        }
    }

    /// The library obligations of the arcs of 3 .. LIB_MAXM letters that end with the new letter li (side 0) or begin
    /// with it (side 1). Returns (false, _) if the node is cut, else (true, the new number of pending obligations).
    /// Part of update2, split out for Aeneas.
    fn upd_lib(&mut self, side: i32, li: i32, t: usize, nn: usize) -> (bool, usize) {
        let mut ok = true;
        let mut nn = nn;
        if self.c.lib {
            let mut code = 0i32;
            let mut pw = 1i32;
            let mut m = 1i32;
            let mut go = true;
            while ok && go && m <= LIB_MAXM {
                let j = if side == 0 { li - m + 1 } else { li + m - 1 };
                if j < -self.nt || j > self.nh - 1 {
                    go = false;
                } else {
                    let x = self.lt(j);
                    if side == 0 {
                        code += x * pw;
                        pw *= 6;
                    } else {
                        code = code * 6 + x;
                    }
                    if m >= 3 {
                        let key = m * 46656 + code;
                        let base = if side == 0 { self.pp(j) } else { self.pp(li) };
                        let (o, n2) = self.lib_obs_from(Self::lib_find(key), key, base, t, nn);
                        ok = o;
                        nn = n2;
                    }
                    m += 1;
                }
            }
        }
        (ok, nn)
    }

    /// Does entry i, with the arc starting at the vertex base, have all its cells free? (leaf test)
    fn lib_free(&self, base: i32, i: usize) -> bool {
        let nc = LIB_NC[i] as usize;
        let mut free = true;
        let mut k = 0;
        while k < nc && free {
            if self.occupied(base + LIB_C[4 * i + k]) {
                free = false;
            }
            k += 1;
        }
        free
    }

    /// Is some entry i, i+1, ... with key `key` violated (all cells free) for the arc starting at base? Tail recursion.
    fn lib_bad_from(&self, i: usize, key: i32, base: i32) -> bool {
        if i >= LIB_N || LIB_KEY[i] != key {
            false
        } else if self.lib_free(base, i) {
            true
        } else {
            self.lib_bad_from(i + 1, key, base)
        }
    }

    /// The arcs of the finished word (dirs, pos) that start at letter i: is one of them violated?
    fn lib_bad_at(&self, i: usize) -> bool {
        let n = self.c.n as usize;
        let mut code = 0i32;
        let mut bad = false;
        let mut m = 1i32;
        while m <= LIB_MAXM && !bad {
            code = code * 6 + self.dirs[(i + m as usize - 1) % n];
            if m >= 3 {
                let key = m * 46656 + code;
                bad = self.lib_bad_from(Self::lib_find(key), key, self.pos[i]);
            }
            m += 1;
        }
        bad
    }

    /// Leaf form of -lib, on the cyclic word (the search sees only the arcs inside the head and the tail).
    fn lib_leaf_ok(&self) -> bool {
        let n = self.c.n as usize;
        let mut ok = true;
        if self.c.lib {
            let mut i = 0;
            while i < n && ok {
                if self.lib_bad_at(i) {
                    ok = false;
                }
                i += 1;
            }
        }
        ok
    }

    fn update2(&mut self, side: i32, li: i32, nx: i32, ofa: i32, ola: i32, r1: i32) -> bool {
        let t = (self.nh + self.nt) as usize;
        self.gw.wi_ok[t] = false;
        let no = self.npend[t - 1];
        let mut nn = 0usize;
        let nxb = 1u64 << (cx(nx) + 32);
        let nyb = 1u64 << (cy(nx) + 32);
        let nzb = 1u64 << (cz(nx) + 32);
        let mut a = 0;
        while a < no {
            let oi = self.pend[t - 1][a];
            let sat = self.ob_has_site(oi as usize, nx, nxb, nyb, nzb);
            if !sat {
                self.pend[t][nn] = oi;
                nn += 1;
            }
            a += 1;
        }
        let e = self.lt(li);
        let (ok, nn1) = self.upd_curtain(side, li, ofa, ola, t, nn, e);
        if !ok {
            return false;
        }
        let (ok, nn2) = self.upd_psi(side, li, nx, t, nn1, e);
        if !ok {
            return false;
        }
        let (ok, nn3) = self.upd_crank(side, li, t, nn2, e);
        if !ok {
            return false;
        }
        let (ok, nn4) = self.upd_tau(t, r1, nn3);
        if !ok {
            return false;
        }
        let (ok, nn) = self.upd_lib(side, li, t, nn4);
        if !ok {
            return false;
        }
        self.npend[t] = nn;
        // reach and two free neighbours for every pending obligation
        if !self.obs_fine_from(t, 0, nn, r1) {
            return false;
        }
        if self.c.aot && !self.aot_ok(t, nn) {
            return false;
        }
        self.nwit[t] = 0;
        if self.c.tour && nn >= 2 && !self.tour_ok(t, self.hd, t, nn, r1) {
            return false;
        }
        if self.c.walk && r1 >= self.c.walk_lo && r1 <= self.c.walk_hi && self.gwalk3(r1, t, nn) {
            return false;
        }
        true
    }

    // ---------------- finished polygon ----------------

    /// C++: full_ok (complete cyclic tests of a finished word). Each test is a function of its own
    /// (so that Aeneas and the proofs see one loop at a time); they run in the original order.
    fn full_ok(&self) -> bool {
        self.full_no_back(0)
            && (self.dirs[self.c.n as usize - 1] ^ 1) > self.dirs[0]
            && self.full_curtains(0)
            && self.full_psi(1)
            && self.full_counts()
    }

    /// No letter is followed, two places later, by its inverse (cyclically): i .. n-1.
    fn full_no_back(&self, i: usize) -> bool {
        let nu = self.c.n as usize;
        let mut ok = true;
        let mut i = i;
        while i < nu && ok {
            if self.dirs[i] == (self.dirs[(i + 2) % nu] ^ 1) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// The curtain test of axis a: two consecutive letters on axis a that are inverse of each other must
    /// have an occupied vertex next to the stretch between them. Axes a .. 2.
    fn full_curtains(&self, a: i32) -> bool {
        let mut ok = true;
        let mut a = a;
        while a < 3 && ok {
            ok = self.full_axis(a);
            a += 1;
        }
        ok
    }

    /// The positions of the letters on axis a, in order: ia[0..m]; returns (ia, m).
    fn axis_positions(&self, a: i32) -> ([usize; MAXN], usize) {
        let nu = self.c.n as usize;
        let mut ia = [0usize; MAXN];
        let mut m = 0usize;
        let mut i = 0;
        while i < nu {
            if (self.dirs[i] >> 1) == a {
                ia[m] = i;
                m += 1;
            }
            i += 1;
        }
        (ia, m)
    }

    fn full_axis(&self, a: i32) -> bool {
        let (ia, m) = self.axis_positions(a);
        let mut ok = true;
        let mut q = 0;
        while q < m && ok {
            ok = self.full_pair(ia[q], ia[(q + 1) % m]);
            q += 1;
        }
        ok
    }

    /// The curtain test of two cyclically consecutive letters of one axis, at positions j and j2.
    fn full_pair(&self, j: usize, j2: usize) -> bool {
        let n = self.c.n;
        let nu = n as usize;
        if self.dirs[j2] == (self.dirs[j] ^ 1) {
            let k = (((j2 as i32 - j as i32 - 1) % n) + n) % n;
            let back = DELTA[(self.dirs[j] ^ 1) as usize];
            let mut sat = false;
            let mut u = 2;
            while u <= k && !sat {
                if self.occupied(self.pos[(j + u as usize) % nu] + back) {
                    sat = true;
                }
                u += 1;
            }
            sat
        } else {
            true
        }
    }

    /// The PSI test at the vertices i .. n-1: the site psi_site of the corner must be occupied.
    fn full_psi(&self, i: usize) -> bool {
        let nu = self.c.n as usize;
        let mut ok = true;
        let mut i = i;
        while i < nu && ok {
            let s = psi_site(self.pos[i - 1], self.dirs[i - 1], self.dirs[i], self.pos[i + 1]);
            if s >= 0 && !self.occupied(s) {
                ok = false;
            }
            i += 1;
        }
        ok
    }

    /// The letters count z <= y <= x.
    fn full_counts(&self) -> bool {
        let nu = self.c.n as usize;
        let mut c = [0i32; 3];
        let mut i = 0;
        while i < nu {
            c[(self.dirs[i] >> 1) as usize] += 1;
            i += 1;
        }
        c[2] <= c[1] && c[1] <= c[0]
    }

    /// The lowest and highest coordinate of axis a over the vertices pos[0..n].
    fn cyc_range(&self, a: i32) -> (i32, i32) {
        let nu = self.c.n as usize;
        let mut lo = 1000;
        let mut hi = -1000;
        let mut i = 0;
        while i < nu {
            let c = coord(a, self.pos[i]);
            if c < lo {
                lo = c;
            }
            if c > hi {
                hi = c;
            }
            i += 1;
        }
        (lo, hi)
    }

    /// The run of vertices from i along axis a at one level: false if it is a face at the lowest level
    /// (axis z), or (-plane4) a face whose level +-1 is not reached by the polygon.
    fn cyc_run(&self, a: i32, i: usize, lo: i32, hi: i32) -> bool {
        let nu = self.c.n as usize;
        let c = coord(a, self.pos[i]);
        let mut ok = true;
        let mut l = 1usize;
        let mut stop = false;
        while l < nu && !stop {
            let q = self.pos[(i + l) % nu];
            if coord(a, q) != c {
                stop = true;
            } else if l as i32 - mdist(self.pos[i], q) >= 4 {
                if a == 2 && c == cz(ORG) {
                    ok = false;
                }
                if self.c.plane4 && !(lo <= c - 1 && hi >= c + 1) {
                    ok = false;
                }
                stop = true;
            } else {
                l += 1;
            }
        }
        ok
    }

    fn cyc_faces_axis(&self, a: i32) -> bool {
        let nu = self.c.n as usize;
        let (lo, hi) = self.cyc_range(a);
        let mut ok = true;
        let mut i = 0;
        while i < nu && ok {
            ok = self.cyc_run(a, i, lo, hi);
            i += 1;
        }
        ok
    }

    /// The crank test at position i: a 4 (u) followed by a run of k letters b < 4 and then 5 (d) needs
    /// an occupied vertex next to the run, for each of the two other axes.
    fn cyc_crank_at(&self, i: usize) -> bool {
        let nu = self.c.n as usize;
        let mut ok = true;
        if self.dirs[i] == 4 {
            let b = self.dirs[(i + 1) % nu];
            if b < 4 {
                let mut k = 0usize;
                while self.dirs[(i + 1 + k) % nu] == b {
                    k += 1;
                }
                if self.dirs[(i + 1 + k) % nu] == 5 {
                    let mut c = 0;
                    while c < 4 && ok {
                        if (c >> 1) != (b >> 1) {
                            ok = self.crank_hit(i, b, c, k);
                        }
                        c += 1;
                    }
                }
            }
        }
        ok
    }

    fn crank_hit(&self, i: usize, b: i32, c: i32, k: usize) -> bool {
        let mut hit = false;
        let mut t = 0;
        while t <= k && !hit {
            if self.occupied(self.pos[i] + t as i32 * DELTA[b as usize] + DELTA[c as usize]) {
                hit = true;
            }
            t += 1;
        }
        hit
    }

    /// C++: cyc_ok (-cycleaf: face/plane4/crank applied cyclically to the finished polygon).
    fn cyc_ok(&self) -> bool {
        let nu = self.c.n as usize;
        let mut ok = true;
        if self.c.face || self.c.plane4 {
            let mut a = 0;
            while a < 3 && ok {
                ok = self.cyc_faces_axis(a);
                a += 1;
            }
        }
        if ok && self.c.crank {
            let mut i = 0;
            while i < nu && ok {
                ok = self.cyc_crank_at(i);
                i += 1;
            }
        }
        ok
    }

    /// C++: leaf (a closed polygon with closing letter c).
    fn leaf(&mut self, c: i32) {
        self.st.closed += 1;
        let h = self.nh;
        let t = self.nt;
        let mut i = 0;
        while i < h {
            self.dirs[i as usize] = self.lt(i);
            i += 1;
        }
        self.dirs[h as usize] = c;
        let mut k = 0;
        while k < t {
            self.dirs[(h + 1 + k) as usize] = self.lt(-t + k);
            k += 1;
        }
        self.pos[0] = ORG;
        let mut i = 1;
        while i <= h {
            self.pos[i as usize] = self.pp(i);
            i += 1;
        }
        let mut k = 0;
        while k < t {
            self.pos[(h + 1 + k) as usize] = self.pp(-t + k);
            k += 1;
        }
        self.pos[self.c.n as usize] = ORG;
        if !self.full_ok() {
            return;
        }
        if self.c.cycleaf && !self.cyc_ok() {
            return;
        }
        if !self.lib_leaf_ok() {
            return;
        }
        if self.c.tau != 0 && self.c.tauleaf && self.tau_leaf_cut() {
            self.st.tauleaf += 1;
            return;
        }
        self.st.cand += 1;
        if self.c.reduce {
            let mut v = [0i32; MAXN];
            let shift = (32 - 3) * 4096;
            let mut i = 0;
            while i < self.c.n as usize {
                v[i] = self.pos[i] + shift;
                i += 1;
            }
            let r = self.red.reducible(&v, self.c.n as usize, self.c.bfs_limit);
            if r == 1 {
                return;
            }
            if r == -1 {
                self.st.bfs_over += 1;
            }
        }
        self.st.surv += 1;
        let mut w = Vec::with_capacity(self.c.n as usize);
        let mut i = 0;
        while i < self.c.n as usize {
            w.push(DC[self.dirs[i] as usize]);
            i += 1;
        }
        self.out.push(w);
    }

    /// C++: closing.
    fn closing(&mut self) {
        let hp = self.pp(self.nh);
        let tp = self.pp(-self.nt);
        if mdist(hp, tp) != 1 {
            return;
        }
        let mut c = -1;
        let mut d = 0;
        while d < 6 {
            if hp + DELTA[d as usize] == tp {
                c = d;
            }
            d += 1;
        }
        if self.nh + self.nt >= 1 && c == (self.lt(self.nh - 1) ^ 1) {
            return;
        }
        if self.nh + self.nt >= 2 && c == (self.lt(self.nh - 2) ^ 1) {
            return;
        }
        if self.nt == 0 && (c ^ 1) <= self.lt(0) {
            return;
        }
        self.st.nodes += 1;
        let mut saved = (0, 0, 0, 0usize);
        if self.c.prime {
            saved = self.plane_step((c >> 1) as usize, c, hp);
            if self.cdef[0] + self.cdef[1] + self.cdef[2] > 0 {
                self.plane_undo((c >> 1) as usize, saved.0, saved.1, saved.2, saved.3);
                return;
            }
        }
        self.leaf(c);
        if self.c.prime {
            self.plane_undo((c >> 1) as usize, saved.0, saved.1, saved.2, saved.3);
        }
    }

    // ---------------- search ----------------

    /// C++: count_children (letters at the given end that pass the cheap filters).
    fn count_children(&self, side: i32, r: i32) -> i32 {
        let mut c = 0;
        let mut d = 0;
        while d < 6 {
            if self.child_ok(side, d, r) {
                c += 1;
            }
            d += 1;
        }
        c
    }

    /// The letters d that count_children counts: not an inverse of one of the last two letters, and
    /// (unless r = 1) a free allowed vertex, close enough to the other end, the normal-form rule at the
    /// start of the word, and the counts per axis.
    fn child_ok(&self, side: i32, d: i32, r: i32) -> bool {
        let e = if side == 1 { d ^ 1 } else { d };
        let mut ok = true;
        if side == 0 {
            if d == (self.lt(self.nh - 1) ^ 1) || d == (self.lt(self.nh - 2) ^ 1) {
                ok = false;
            }
        } else if e == (self.lt(-self.nt) ^ 1) || e == (self.lt(-self.nt + 1) ^ 1) {
            ok = false;
        }
        if ok && r != 1 {
            ok = self.child_geom_ok(side, d, r);
            if ok {
                ok = self.child_count_ok(d, r);
            }
        }
        ok
    }

    /// child_ok, the geometric part: free allowed vertex, distance to the other end, start-of-word rule.
    fn child_geom_ok(&self, side: i32, d: i32, r: i32) -> bool {
        let from = self.step_from(side);
        let other = if side == 1 { self.pp(self.nh) } else { self.pp(-self.nt) };
        let nx = from + DELTA[d as usize];
        let mut ok = true;
        if self.occupied(nx) || !self.is_allowed(nx) {
            ok = false;
        }
        if mdist(nx, other) > r - 1 {
            ok = false;
        }
        if !self.step_start_ok(side, d) {
            ok = false;
        }
        ok
    }

    /// child_ok, the count part: the axis counts after the letter d stay within the bounds.
    fn child_count_ok(&self, d: i32, r: i32) -> bool {
        let a = d >> 1;
        let mut cxx = self.cnt[0];
        let mut cyy = self.cnt[1];
        let mut czz = self.cnt[2];
        if a == 0 {
            cxx += 1;
        } else if a == 1 {
            cyy += 1;
        } else {
            czz += 1;
        }
        let m = imax(cyy, czz);
        let mut ok = true;
        if 2 * m + czz > self.c.n {
            ok = false;
        }
        if czz > cyy + (r - 1) || cyy > cxx + (r - 1) {
            ok = false;
        }
        ok
    }

    /// The tests of step_body that look only at the state (no change): the new vertex is free and
    /// allowed, close enough to the other end, the normal-form rules for the first letters, and the
    /// counts per axis. True when the step goes on. C++: the early returns at the start of step_body.
    fn step_prune(&self, side: i32, d: i32, t: i32, r: i32) -> bool {
        let mut ok = self.step_nf_ok(side, d, t);
        if ok {
            ok = self.step_geom_ok(side, d, t, r);
        }
        if ok {
            ok = self.step_start_ok(side, d);
        }
        if ok {
            ok = self.child_count_ok(d, r);
        }
        ok
    }

    /// step_prune, normal form: the new letter is not the inverse of one of the last two letters of its end.
    fn step_nf_ok(&self, side: i32, d: i32, t: i32) -> bool {
        let e = if side == 1 { d ^ 1 } else { d };
        let mut ok = true;
        if t >= 1 {
            if side == 0 {
                if d == (self.lt(self.nh - 1) ^ 1) {
                    ok = false;
                }
            } else if e == (self.lt(-self.nt) ^ 1) {
                ok = false;
            }
        }
        if t >= 2 {
            if side == 0 {
                if d == (self.lt(self.nh - 2) ^ 1) {
                    ok = false;
                }
            } else if e == (self.lt(-self.nt + 1) ^ 1) {
                ok = false;
            }
        }
        ok
    }

    /// step_prune, geometry: the new vertex is free and allowed, within reach of the other end; the
    /// first letter is not u (4).
    fn step_geom_ok(&self, side: i32, d: i32, t: i32, r: i32) -> bool {
        let from = self.step_from(side);
        let other = if side == 1 { self.pp(self.nh) } else { self.pp(-self.nt) };
        let nx = from + DELTA[d as usize];
        let mut ok = true;
        if self.occupied(nx) || !self.is_allowed(nx) {
            ok = false;
        }
        if mdist(nx, other) > r - 1 {
            ok = false;
        }
        if t == 0 && d == 4 {
            ok = false;
        }
        ok
    }

    /// step_prune, the start-of-word rule between the first letter of the head and of the tail.
    fn step_start_ok(&self, side: i32, d: i32) -> bool {
        let mut ok = true;
        if side == 0 && self.nh == 0 && self.nt >= 1 && !((self.lt(-1) ^ 1) > d) {
            ok = false;
        }
        if side == 1 && self.nt == 0 && self.nh >= 1 && !(d > self.lt(0)) {
            ok = false;
        }
        ok
    }

    /// The vertex the new step starts from: the head end (side 0) or the tail end (side 1).
    fn step_from(&self, side: i32) -> i32 {
        if side == 1 { self.pp(-self.nt) } else { self.pp(self.nh) }
    }

    /// The -prime / -stair bookkeeping before the step. ok = false: the plane deficiency is too big;
    /// the bookkeeping is already undone then.
    fn step_prime_in(&mut self, side: i32, d: i32, au: usize, from: i32, r: i32) -> PrimeSave {
        let mut sv = PrimeSave { ok: true, smn: 0, smx: 0, sdef: 0, pl: 0usize, ss: StairSave { rm: [0; 3], cd: [0; 3], lev: [-1; 3] } };
        if self.c.prime {
            let p = self.plane_step(au, d, from);
            sv.smn = p.0;
            sv.smx = p.1;
            sv.sdef = p.2;
            sv.pl = p.3;
            if self.c.stair {
                sv.ss = self.stair_step(side as usize, au, d, from);
            }
            if self.cdef[0] + self.cdef[1] + self.cdef[2] > r - 1 {
                if self.c.stair {
                    self.stair_undo(side as usize, au, &sv.ss);
                }
                self.plane_undo(au, sv.smn, sv.smx, sv.sdef, sv.pl);
                sv.ok = false;
            }
        }
        sv
    }

    /// The -prime / -stair bookkeeping, undone after the step.
    fn step_prime_out(&mut self, side: i32, au: usize, sv: &PrimeSave) {
        if self.c.prime && self.c.stair {
            self.stair_undo(side as usize, au, &sv.ss);
        }
        if self.c.prime {
            self.plane_undo(au, sv.smn, sv.smx, sv.sdef, sv.pl);
        }
    }

    /// Put the new letter d and the new vertex nx at the head (side 0) or the tail (side 1); update the
    /// first/last letter of the axis, the axis count, the occupancy and the letter code. Returns what
    /// step_pop needs to undo it.
    fn step_push(&mut self, side: i32, d: i32, t: i32, nx: i32, au: usize) -> StepSave {
        let e = if side == 1 { d ^ 1 } else { d };
        let ofa = self.fa[au];
        let ola = self.la[au];
        let li;
        let sv = StepSave { li: 0, ofa, ola, nobs: self.nobs, svlo: self.nlo, svhi: self.nhi, svcd: self.cdef, szr4: self.zr4, sray: self.rayidx };
        if side == 0 {
            li = self.nh;
            self.lb[(OFS + li) as usize] = e;
            self.pb[(OFS + self.nh + 1) as usize] = nx;
            self.nh += 1;
            self.la[au] = li;
            if ofa == NONE {
                self.fa[au] = li;
            }
        } else {
            self.nt += 1;
            li = -self.nt;
            self.lb[(OFS + li) as usize] = e;
            self.pb[(OFS - self.nt) as usize] = nx;
            self.fa[au] = li;
            if ola == NONE {
                self.la[au] = li;
            }
        }
        self.cnt[au] += 1;
        self.occ[nx as usize] = 1;
        self.cinf[nx as usize] |= 0x80;
        self.code[t as usize] = d;
        self.hd = self.pp(self.nh);
        self.tl = self.pp(-self.nt);
        StepSave { li, ..sv }
    }

    /// Undo step_push and the changes of the tests (nlo, nhi, cdef, zr4, rayidx, nobs).
    fn step_pop(&mut self, side: i32, au: usize, nx: i32, sv: &StepSave, fchg: bool) {
        let mut b = 0;
        while b < 3 {
            self.nlo[b] = sv.svlo[b];
            self.nhi[b] = sv.svhi[b];
            b += 1;
        }
        if fchg || self.zr4 != sv.szr4 {
            self.cdef = sv.svcd;
        }
        self.zr4 = sv.szr4;
        self.rayidx = sv.sray;
        self.occ[nx as usize] = 0;
        self.cinf[nx as usize] &= 0x7f;
        self.cnt[au] -= 1;
        self.nobs = sv.nobs;
        self.fa[au] = sv.ofa;
        self.la[au] = sv.ola;
        if side == 0 {
            self.nh -= 1;
        } else {
            self.nt -= 1;
        }
    }

    /// The face / plane4 test of the new step. Returns (ok, fchg); fchg: the face test changed cdef.
    fn step_face(&mut self, side: i32, r: i32) -> (bool, bool) {
        let mut ok = true;
        let mut fchg = false;
        if self.c.face || self.c.plane4 {
            let kn = if side == 1 { -self.nt } else { self.nh };
            let dir = if side == 1 { -1 } else { 1 };
            let (o2, ch) = self.face_check(kn, dir);
            ok = o2;
            fchg = ch;
            if ok && fchg && self.c.prime {
                let mut b = 0;
                while b < 3 {
                    self.cdef[b] = self.owed(b);
                    b += 1;
                }
                if self.cdef[0] + self.cdef[1] + self.cdef[2] > r - 1 {
                    ok = false;
                }
            }
        }
        (ok, fchg)
    }

    /// The incremental walk-witness test (-w3inc): false when the new letter is a dead one for the
    /// witness of depth t; otherwise it may set the candidate row for the walk search.
    fn step_w3inc(&mut self, side: i32, d: i32, t: i32, nx: i32) -> bool {
        let mut ok = true;
        if self.c.w3inc != 0 && self.gw.wi_ok[t as usize] {
            let tu = t as usize;
            if side == 0 {
                if (self.gw.wi_dead[tu] >> d) & 1 != 0 {
                    ok = false;
                    self.st.w3d1 += 1;
                } else if self.gw.wi_l[tu] >= 2 && self.gw.wi_c[tu][1] == nx {
                    self.gw.cand_row = tu;
                    self.gw.cand_off = 1;
                    self.gw.cand_len = self.gw.wi_l[tu] - 1;
                    self.gw.cand_t = t + 1;
                }
            } else if self.gw.wi_l[tu] >= 2 && self.gw.wi_c[tu][(self.gw.wi_l[tu] - 1) as usize] == nx {
                self.gw.cand_row = tu;
                self.gw.cand_off = 0;
                self.gw.cand_len = self.gw.wi_l[tu] - 1;
                self.gw.cand_t = t + 1;
            }
        }
        ok
    }

    /// The tests after the push: face/plane4, w3inc, pre1 and the obligation update (update2).
    /// Returns (ok, fchg).
    fn step_tests(&mut self, side: i32, d: i32, t: i32, r: i32, nx: i32, sv: &StepSave) -> (bool, bool) {
        let (mut ok, fchg) = self.step_face(side, r);
        if ok {
            ok = self.step_w3inc(side, d, t, nx);
        }
        if ok && self.c.pre1 && self.c.aot && t + 1 > self.c.split && !self.pre1_ok(t as usize, self.npend[t as usize]) {
            ok = false;
        }
        if ok {
            self.st.ntest += 1;
            ok = self.update2(side, sv.li, nx, sv.ofa, sv.ola, r - 1);
        }
        (ok, fchg)
    }

    /// The word of length t + 1 is complete at the split depth: store it.
    fn collect_word(&mut self, t: i32) {
        let mut v = Vec::with_capacity((t + 1) as usize);
        let mut i = 0;
        while i <= t {
            v.push(self.code[i as usize]);
            i += 1;
        }
        self.collected.push(v);
    }

    /// C++: step_body (one extension of the head (side 0) or the tail (side 1) by letter d, then recursion).
    fn step_body(&mut self, side: i32, d: i32, t: i32, r: i32) {
        if !self.step_prune(side, d, t, r) {
            return;
        }
        let from = self.step_from(side);
        let nx = from + DELTA[d as usize];
        let au = (d >> 1) as usize;
        let pv = self.step_prime_in(side, d, au, from, r);
        if !pv.ok {
            return;
        }
        if t >= self.replay_len {
            self.st.nodes += 1;
        }
        let sv = self.step_push(side, d, t, nx, au);
        let (ok, fchg) = self.step_tests(side, d, t, r, nx, &sv);
        if ok {
            if t + 1 == self.split_depth && self.collect_on {
                self.collect_word(t);
            } else {
                self.dfs();
            }
        }
        self.step_pop(side, au, nx, &sv, fchg);
        self.step_prime_out(side, au, &pv);
    }

    /// C++: dfs.
    pub fn dfs(&mut self) {
        let t = self.nh + self.nt;
        let r = self.c.n - t;
        if r == 1 {
            self.closing();
            return;
        }
        let mut side = if t < self.c.alt && (t & 1) != 0 { 1 } else { 0 };
        if self.c.adapt == 1 && t >= self.c.alt && t >= 2 {
            let c0 = self.count_children(0, r);
            let c1 = self.count_children(1, r);
            if c0 == 0 || c1 == 0 {
                return;
            }
            side = if c1 < c0 { 1 } else { 0 };
        }
        self.dfs_from(side, t, r, 0);
    }

    /// The children d .. 5 of the node (tail recursion instead of a loop, so that the mutual recursion
    /// with step_body is a plain recursion for Aeneas). While replaying a prefix only its letter is tried.
    fn dfs_from(&mut self, side: i32, t: i32, r: i32, d: i32) {
        if d < 6 {
            if !(t < self.replay_len && d != self.replay[t as usize]) {
                self.step_body(side, d, t, r);
            }
            self.dfs_from(side, t, r, d + 1);
        }
    }

    /// C++: start.
    fn start(&mut self) {
        if !self.occ_clean {
            self.occ.fill(0);
            self.occ_clean = true;
        } else {
            self.occ[ORG as usize] = 0;
        }
        self.nh = 0;
        self.nt = 0;
        self.nobs = 0;
        self.npend[0] = 0;
        self.nwit[0] = 0;
        self.tst[0] = -1;
        self.zr4 = 0;
        self.rayidx = -1;
        let mut a = 0;
        while a < 3 {
            self.cnt[a] = 0;
            self.fa[a] = NONE;
            self.la[a] = NONE;
            self.crs[a] = [0; 64];
            self.badl[a] = [0; 64];
            self.cmn[a] = 0;
            self.cmx[a] = 0;
            self.cdef[a] = 0;
            self.nlo[a] = 1000;
            self.nhi[a] = -1000;
            a += 1;
        }
        self.runm = [[0; 3]; 2];
        self.pb[OFS as usize] = ORG;
        self.occ[ORG as usize] = 1;
        self.replay_len = 0;
        self.replay.clear();
        self.collect_on = false;
        self.split_depth = -1;
    }

    /// C++: run_prefix.
    pub fn run_prefix(&mut self, pre: &[i32]) {
        self.start();
        self.replay.clear();
        let mut i = 0;
        while i < pre.len() {
            self.replay.push(pre[i]);
            i += 1;
        }
        self.replay_len = pre.len() as i32;
        self.dfs();
    }

    /// C++: collect_prefixes. The prefixes are left in self.collected.
    pub fn collect_prefixes(&mut self, depth: i32) {
        self.start();
        self.split_depth = depth;
        self.collect_on = true;
        self.collected.clear();
        self.dfs();
        self.collect_on = false;
        self.split_depth = -1;
    }
}
