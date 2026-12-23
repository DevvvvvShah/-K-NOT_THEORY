//! Constants, geometry helpers and the option set.
//! Mirrors the global constants, `mdist`, `psi_site`, `trav` and the global flags of enum_u.cpp.

pub const NS: usize = 64 * 64 * 32;
pub const ORG: i32 = 32 + 64 * 32 + 4096 * 3;
pub const DELTA: [i32; 6] = [1, -1, 64, -64, 4096, -4096]; // e w n s u d
pub const DC: [u8; 6] = [b'e', b'w', b'n', b's', b'u', b'd'];
pub const MAXN: usize = 56;
pub const PW: usize = 4 * MAXN; // length of an obligation list
pub const NONE: i32 = 1 << 20;
pub const GHC: usize = 1 << 15;
pub const GWKU: usize = 6;
/// Largest obligation cap -gwk K (the obligation subsets are indexed by 1 << GWKMAX entries).
pub const GWKMAX: usize = 10;
pub const GWKN: usize = 1 << GWKMAX;
/// Up to 64 int16 lanes in 4 chunks of 16 (the C++ v16s vectors).
pub type V16 = [[i16; 16]; 4];

/// x coordinate of cell p (C++: CX[p]).
#[inline(always)]
pub fn cx(p: i32) -> i32 {
    (p & 63) - 32
}
#[inline(always)]
pub fn cy(p: i32) -> i32 {
    ((p >> 6) & 63) - 32
}
#[inline(always)]
pub fn cz(p: i32) -> i32 {
    (p >> 12) - 3
}
/// coordinate on axis a (C++: coord).
#[inline(always)]
pub fn coord(a: i32, p: i32) -> i32 {
    if a == 0 {
        cx(p)
    } else if a == 1 {
        cy(p)
    } else {
        cz(p)
    }
}
/// C++: mdist.
#[inline(always)]
pub fn mdist(a: i32, b: i32) -> i32 {
    (cx(a) - cx(b)).abs() + (cy(a) - cy(b)).abs() + (cz(a) - cz(b)).abs()
}

/// 2^k for 0 <= k < 64.
#[inline(always)]
pub fn shl1(k: i32) -> u64 {
    1u64 << (k as u32)
}

/// m >> k for 0 <= k < 64.
#[inline(always)]
pub fn shr64(m: u64, k: i32) -> u64 {
    m >> (k as u32)
}

/// The mask of the bits lb ..= hb (lb <= hb, 0 <= lb < 64), counted from bit 0.
#[inline(always)]
pub fn win_mask(lb: i32, hb: i32) -> u64 {
    if hb - lb >= 63 {
        0xFFFF_FFFF_FFFF_FFFFu64
    } else {
        shl1(hb - lb + 1) - 1
    }
}

/// The bits of m above bit hb, shifted down (0 when hb >= 63).
pub fn above_bits(m: u64, hb: i32) -> u64 {
    if hb >= 63 {
        0u64
    } else {
        shr64(m, hb + 1)
    }
}

/// The nearest set bit of m below bit lb, as a coordinate (bit - 32), or `none` if there is none.
pub fn site_below(m: u64, lb: i32, none: i32) -> i32 {
    let below = m & (shl1(lb) - 1);
    if below != 0 {
        63 - lz64(below) - 32
    } else {
        none
    }
}

/// The nearest set bit of m above bit hb, as a coordinate (bit - 32), or `none` if there is none.
pub fn site_above(m: u64, hb: i32, none: i32) -> i32 {
    let above = above_bits(m, hb);
    if above != 0 {
        hb + 1 + tz64(above) - 32
    } else {
        none
    }
}

/// Number of trailing zero bits of x (64 when x = 0), as i32.
#[inline(always)]
pub fn tz64(x: u64) -> i32 {
    x.trailing_zeros() as i32
}

/// Number of leading zero bits of x (64 when x = 0), as i32.
#[inline(always)]
pub fn lz64(x: u64) -> i32 {
    x.leading_zeros() as i32
}

#[inline(always)]
pub fn imin(a: i32, b: i32) -> i32 {
    if a < b {
        a
    } else {
        b
    }
}
#[inline(always)]
pub fn imax(a: i32, b: i32) -> i32 {
    if a > b {
        a
    } else {
        b
    }
}

/// C++: Search::psi_site (DMON7 corner support site, or -1).
#[inline(always)]
pub fn psi_site(prev: i32, p: i32, d: i32, next: i32) -> i32 {
    if p == 4 && d < 4 {
        return prev + DELTA[d as usize];
    }
    if d == 5 && p < 4 {
        return next - DELTA[p as usize];
    }
    if p == 2 && d < 2 {
        return prev + DELTA[d as usize];
    }
    if d == 3 && p < 2 {
        return next - DELTA[p as usize];
    }
    -1
}

/// C++: Search::trav (one-axis travel bound).
#[inline(always)]
pub fn trav(c0: i32, ct: i32, l: i32, h: i32) -> i32 {
    let a1 = (c0 - l) + (h - l) + (h - ct);
    let a2 = (h - c0) + (h - l) + (ct - l);
    if a1 < a2 {
        a1
    } else {
        a2
    }
}

/// The command line options (C++: the static globals set in main()).
#[derive(Clone)]
pub struct Cfg {
    pub n: i32,
    pub alt: i32,
    pub split: i32,
    pub part_r: usize,
    pub part_m: usize,
    pub threads: usize,
    pub bfs_limit: i32,
    pub reduce: bool,
    /// -notauleaf clears it: keep the words that the mirror cut of -tau would drop (the tau ray obligations stay).
    pub tauleaf: bool,
    /// -notour clears it: skip the spanning-tree / Held-Karp bound tour_ok (a prune that L42 lacks).
    pub tour: bool,
    pub aot: bool,
    pub aotm: bool,
    pub aotc: bool,
    pub aotp: bool,
    pub prime: bool,
    pub stair: bool,
    pub face: bool,
    pub plane4: bool,
    pub crank: bool,
    pub cycleaf: bool,
    pub adapt: i32,
    pub tau: i32,
    pub tauz: bool,
    pub tauax: bool,
    pub ax1d: bool,
    pub hkw: bool,
    pub hkk: i32,
    pub mstonly: bool,
    pub walk: bool,
    pub walk_lo: i32,
    pub walk_hi: i32,
    pub gwlim: u64,
    /// -gwk K: the number of obligations the GW3 walk keeps per call (default GWKU; at most GWKMAX).
    pub gwk: usize,
    /// -gwsel M: which obligations are kept when there are more than gwk (0 = the fewest sites; 1 = largest c(o);
    /// 2 = greedy spread of the nearest-to-path sites; 3 = gwk/2 fewest sites, then largest c(o)).
    pub gwsel: i32,
    pub pre1: bool,
    pub w3inc: i32,
    /// -lib: the composed-move obligations of libtab.rs (a least polygon visits a cell of every set of the arcs
    /// it contains; speedup/Reduce.lean).
    pub lib: bool,
    /// -selfc: the walk bound also asks the psi site of every corner the walk makes to be a vertex (Lemma S).
    pub selfc: bool,
}

impl Cfg {
    pub fn new() -> Cfg {
        Cfg {
            n: 0,
            alt: 12,
            split: 9,
            part_r: 0,
            part_m: 1,
            threads: 1,
            bfs_limit: 2000,
            reduce: true,
            tauleaf: true,
            tour: true,
            aot: false,
            aotm: false,
            aotc: false,
            aotp: false,
            prime: false,
            stair: false,
            face: false,
            plane4: false,
            crank: false,
            cycleaf: false,
            adapt: 0,
            tau: 0,
            tauz: true,
            tauax: true,
            ax1d: false,
            hkw: false,
            hkk: 0,
            mstonly: false,
            walk: false,
            walk_lo: 0,
            walk_hi: -1,
            gwlim: 100000,
            gwk: GWKU,
            gwsel: 0,
            pre1: false,
            w3inc: 0,
            lib: false,
            selfc: false,
        }
    }
}
