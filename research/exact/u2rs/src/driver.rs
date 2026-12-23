//! Driver: collects the task prefixes, runs the workers, merges the results, prints.
//! Mirrors main() of enum_u.cpp. This module is NOT part of the verified kernel: it owns the threads,
//! the atomic task counter, the lock and all I/O. The kernel (search.rs, gw3.rs, reducer.rs, cfg.rs)
//! is sequential and knows nothing about threads.

use u2rs::cfg::*;
use u2rs::search::*;
use std::io::Write;
use std::sync::atomic::{AtomicBool, AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub enum PermMode {
    Identity,
    AffinePhiV1,
}

impl PermMode {
    pub fn as_str(&self) -> &'static str {
        match self {
            PermMode::Identity => "identity",
            PermMode::AffinePhiV1 => "affine-phi-v1",
        }
    }
}

pub struct RunOpts {
    pub out: Option<String>,
    pub range: Option<(usize, usize)>,
    pub max_secs: Option<u64>,
    pub count_tasks: bool,
    pub perm: PermMode,
}

fn gcd_u128(mut a: u128, mut b: u128) -> u128 {
    while b != 0 {
        let r = a % b;
        a = b;
        b = r;
    }
    a
}

/// Deterministic coprime multiplier A nearest to floor(T / phi) for affine-phi-v1.
/// Searches outward 0, +1, -1, +2, -2, ... for the smallest offset with gcd(A, T) == 1 and 0 < A < T.
/// Returns 0 for T <= 1.
fn affine_multiplier(total: usize) -> usize {
    if total <= 1 {
        return 0;
    }
    let phi = (1.0_f64 + 5.0_f64.sqrt()) / 2.0_f64;
    let base = ((total as f64) / phi).floor() as i128;
    let t = total as i128;
    let mut off: i128 = 0;
    loop {
        if off == 0 {
            if base > 0 && base < t && gcd_u128(base as u128, t as u128) == 1 {
                return base as usize;
            }
        } else {
            let hi = base + off;
            if hi > 0 && hi < t && gcd_u128(hi as u128, t as u128) == 1 {
                return hi as usize;
            }
            let lo = base - off;
            if lo > 0 && lo < t && gcd_u128(lo as u128, t as u128) == 1 {
                return lo as usize;
            }
        }
        off += 1;
        if off > t {
            return 1;
        }
    }
}

#[inline]
fn map_task_idx(logical: usize, total: usize, perm_a: usize, mode: PermMode) -> usize {
    match mode {
        PermMode::Identity => logical,
        PermMode::AffinePhiV1 => {
            if total <= 1 {
                0
            } else {
                ((perm_a as u128 * logical as u128) % total as u128) as usize
            }
        }
    }
}

/// Longest prefix that fits in a u64 at 3 bits per letter.
pub const MAX_SPLIT: i32 = 21;

/// The task prefixes, all of one length, packed at 3 bits per letter into one word each.
struct Prefixes {
    len: usize,
    packed: Vec<u64>,
}

impl Prefixes {
    fn new(raw: Vec<Vec<i32>>) -> Prefixes {
        let len = match raw.first() {
            Some(p) => p.len(),
            None => 0,
        };
        assert!(len <= MAX_SPLIT as usize);
        let mut packed = Vec::with_capacity(raw.len());
        for p in raw {
            assert_eq!(p.len(), len);
            let mut v = 0u64;
            for (i, &d) in p.iter().enumerate() {
                assert!((0..6).contains(&d));
                v |= (d as u64) << (3 * i);
            }
            packed.push(v);
        }
        Prefixes { len, packed }
    }

    fn len(&self) -> usize {
        self.packed.len()
    }

    fn run(&self, idx: usize, s: &mut Search) {
        let mut buf = [0i32; MAX_SPLIT as usize];
        for i in 0..self.len {
            buf[i] = ((self.packed[idx] >> (3 * i)) & 7) as i32;
        }
        s.run_prefix(&buf[..self.len]);
    }
}

/// Surviving words in one buffer: every word of a run has the same length.
#[derive(Default)]
struct Words {
    stride: usize,
    bytes: Vec<u8>,
}

impl Words {
    fn take_from(&mut self, out: &mut Vec<Vec<u8>>) {
        for w in out.drain(..) {
            if self.stride == 0 {
                self.stride = w.len();
            }
            assert_eq!(w.len(), self.stride);
            self.bytes.extend_from_slice(&w);
        }
    }

    fn append(&mut self, other: Words) {
        if self.stride == 0 {
            self.stride = other.stride;
        }
        assert!(other.bytes.is_empty() || other.stride == self.stride);
        self.bytes.extend_from_slice(&other.bytes);
    }

    fn sorted(&self) -> Vec<&[u8]> {
        let mut v: Vec<&[u8]> = self.bytes.chunks_exact(self.stride.max(1)).collect();
        v.sort_unstable();
        v
    }
}

/// Sum of SHA-256(word) mod 2^256, as hex: independent of the order and of how a range is cut.
fn words_sum256(words: &[&[u8]]) -> String {
    let mut acc = [0u8; 32];
    for w in words {
        let h = sha256(w);
        let mut carry = 0u16;
        for i in (0..32).rev() {
            let t = acc[i] as u16 + h[i] as u16 + carry;
            acc[i] = t as u8;
            carry = t >> 8;
        }
    }
    hex(&acc)
}

fn hex(bytes: &[u8]) -> String {
    const HEX: &[u8; 16] = b"0123456789abcdef";
    let mut out = String::with_capacity(2 * bytes.len());
    for &byte in bytes {
        out.push(HEX[(byte >> 4) as usize] as char);
        out.push(HEX[(byte & 0x0f) as usize] as char);
    }
    out
}

/// Minimal pure-Rust FIPS 180-4 SHA-256 (zero external dependencies).
fn sha256(data: &[u8]) -> [u8; 32] {
    const K: [u32; 64] = [
        0x428a2f98, 0x71374491, 0xb5c0fbcf, 0xe9b5dba5, 0x3956c25b, 0x59f111f1, 0x923f82a4, 0xab1c5ed5,
        0xd807aa98, 0x12835b01, 0x243185be, 0x550c7dc3, 0x72be5d74, 0x80deb1fe, 0x9bdc06a7, 0xc19bf174,
        0xe49b69c1, 0xefbe4786, 0x0fc19dc6, 0x240ca1cc, 0x2de92c6f, 0x4a7484aa, 0x5cb0a9dc, 0x76f988da,
        0x983e5152, 0xa831c66d, 0xb00327c8, 0xbf597fc7, 0xc6e00bf3, 0xd5a79147, 0x06ca6351, 0x14292967,
        0x27b70a85, 0x2e1b2138, 0x4d2c6dfc, 0x53380d13, 0x650a7354, 0x766a0abb, 0x81c2c92e, 0x92722c85,
        0xa2bfe8a1, 0xa81a664b, 0xc24b8b70, 0xc76c51a3, 0xd192e819, 0xd6990624, 0xf40e3585, 0x106aa070,
        0x19a4c116, 0x1e376c08, 0x2748774c, 0x34b0bcb5, 0x391c0cb3, 0x4ed8aa4a, 0x5b9cca4f, 0x682e6ff3,
        0x748f82ee, 0x78a5636f, 0x84c87814, 0x8cc70208, 0x90befffa, 0xa4506ceb, 0xbef9a3f7, 0xc67178f2,
    ];
    let mut h: [u32; 8] = [
        0x6a09e667, 0xbb67ae85, 0x3c6ef372, 0xa54ff53a,
        0x510e527f, 0x9b05688c, 0x1f83d9ab, 0x5be0cd19,
    ];
    let bit_len = (data.len() as u64).wrapping_mul(8);
    let mut msg = Vec::with_capacity(data.len() + 72);
    msg.extend_from_slice(data);
    msg.push(0x80);
    while (msg.len() % 64) != 56 {
        msg.push(0);
    }
    msg.extend_from_slice(&bit_len.to_be_bytes());

    let mut w = [0u32; 64];
    for chunk in msg.chunks_exact(64) {
        let mut i = 0;
        while i < 16 {
            let j = i * 4;
            w[i] = u32::from_be_bytes([chunk[j], chunk[j + 1], chunk[j + 2], chunk[j + 3]]);
            i += 1;
        }
        while i < 64 {
            let s0 = w[i - 15].rotate_right(7) ^ w[i - 15].rotate_right(18) ^ (w[i - 15] >> 3);
            let s1 = w[i - 2].rotate_right(17) ^ w[i - 2].rotate_right(19) ^ (w[i - 2] >> 10);
            w[i] = w[i - 16].wrapping_add(s0).wrapping_add(w[i - 7]).wrapping_add(s1);
            i += 1;
        }
        let (mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut hh) =
            (h[0], h[1], h[2], h[3], h[4], h[5], h[6], h[7]);
        let mut r = 0;
        while r < 64 {
            let s1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
            let ch = (e & f) ^ ((!e) & g);
            let temp1 = hh.wrapping_add(s1).wrapping_add(ch).wrapping_add(K[r]).wrapping_add(w[r]);
            let s0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
            let maj = (a & b) ^ (a & c) ^ (b & c);
            let temp2 = s0.wrapping_add(maj);
            hh = g;
            g = f;
            f = e;
            e = d.wrapping_add(temp1);
            d = c;
            c = b;
            b = a;
            a = temp1.wrapping_add(temp2);
            r += 1;
        }
        h[0] = h[0].wrapping_add(a);
        h[1] = h[1].wrapping_add(b);
        h[2] = h[2].wrapping_add(c);
        h[3] = h[3].wrapping_add(d);
        h[4] = h[4].wrapping_add(e);
        h[5] = h[5].wrapping_add(f);
        h[6] = h[6].wrapping_add(g);
        h[7] = h[7].wrapping_add(hh);
    }
    let mut out = [0u8; 32];
    for (i, word) in h.iter().enumerate() {
        out[4 * i..4 * i + 4].copy_from_slice(&word.to_be_bytes());
    }
    out
}

/// One worker for -part mode: pulls task indices from the shared counter, runs the ones of its part.
/// C++: the lambda `worker`.
fn worker(cfg: &Cfg, tasks: &Prefixes, next: &AtomicUsize, shared: &Mutex<(Stats, Words)>) {
    let mut s = Search::new(cfg);
    let mut words = Words::default();
    loop {
        let t = next.fetch_add(1, Ordering::SeqCst);
        if t >= tasks.len() {
            break;
        }
        if t % cfg.part_m != cfg.part_r {
            continue;
        }
        tasks.run(t, &mut s);
        words.take_from(&mut s.out);
    }
    s.st.giveup = s.tour_giveup;
    let mut g = shared.lock().unwrap();
    g.0.add(&s.st);
    g.1.append(words);
}

/// One worker for -range mode: steals the next logical index in [lo, target_hi) until exhausted or stopping.
/// Every claimed index < target_hi is executed to completion so [lo, done_hi) has zero gaps.
fn range_worker(
    cfg: &Cfg,
    tasks: &Prefixes,
    lo: usize,
    target_hi: usize,
    perm_a: usize,
    perm_mode: PermMode,
    t0: Instant,
    max_secs: Option<u64>,
    next: &AtomicUsize,
    stopping: &AtomicBool,
    shared: &Mutex<(Stats, Words)>,
) {
    let mut s = Search::new(cfg);
    let mut words = Words::default();
    loop {
        if stopping.load(Ordering::Relaxed) {
            break;
        }
        if let Some(lim) = max_secs {
            // at least the task `lo` is run, so a call always makes progress
            if t0.elapsed().as_secs() >= lim && next.load(Ordering::SeqCst) > lo {
                stopping.store(true, Ordering::Relaxed);
                break;
            }
        }
        let t = next.fetch_add(1, Ordering::SeqCst);
        if t >= target_hi {
            break;
        }
        let idx = map_task_idx(t, tasks.len(), perm_a, perm_mode);
        tasks.run(idx, &mut s);
        words.take_from(&mut s.out);
    }
    s.st.giveup = s.tour_giveup;
    let mut g = shared.lock().unwrap();
    g.0.add(&s.st);
    g.1.append(words);
}

/// Runs the whole search for the options in cfg and prints words (stdout or -out file) and counters (stderr).
pub fn run(cfg: &Cfg, opts: &RunOpts) {
    let t0 = Instant::now();
    let mut total = Stats::new();
    let tasks: Prefixes;
    let prefix_nodes: u64;
    {
        let mut s0 = Search::new(cfg);
        s0.collect_prefixes(cfg.split);
        prefix_nodes = s0.st.nodes;
        total.add(&s0.st);
        // a -range call reports only its own nodes; the prefix walk is reported once, apart
        if opts.range.is_some() {
            total.nodes = 0;
        }
        tasks = Prefixes::new(std::mem::take(&mut s0.collected));
    }
    if opts.count_tasks {
        println!("TASKS={}", tasks.len());
        return;
    }
    let perm_a = match opts.perm {
        PermMode::Identity => 0,
        PermMode::AffinePhiV1 => affine_multiplier(tasks.len()),
    };
    let words: Words;
    let mut range_report: Option<(usize, usize, usize)> = None;
    if let Some((raw_lo, raw_hi)) = opts.range {
        let lo = raw_lo.min(tasks.len());
        let target_hi = raw_hi.min(tasks.len());
        let next = AtomicUsize::new(lo);
        let stopping = AtomicBool::new(false);
        let shared = Mutex::new((Stats::new(), Words::default()));
        let nthreads = if cfg.threads <= 1 { 1 } else { cfg.threads };
        if nthreads == 1 {
            range_worker(cfg, &tasks, lo, target_hi, perm_a, opts.perm, t0, opts.max_secs, &next, &stopping, &shared);
        } else {
            std::thread::scope(|sc| {
                let mut i = 0;
                while i < nthreads {
                    sc.spawn(|| {
                        range_worker(cfg, &tasks, lo, target_hi, perm_a, opts.perm, t0, opts.max_secs, &next, &stopping, &shared);
                    });
                    i += 1;
                }
            });
        }
        let done_hi = next.load(Ordering::SeqCst).min(target_hi);
        let (wst, w) = shared.into_inner().unwrap();
        total.add(&wst);
        words = w;
        range_report = Some((lo, done_hi, target_hi));
    } else {
        let next = AtomicUsize::new(0);
        let shared = Mutex::new((Stats::new(), Words::default()));
        if cfg.threads <= 1 {
            worker(cfg, &tasks, &next, &shared);
        } else {
            std::thread::scope(|sc| {
                let mut i = 0;
                while i < cfg.threads {
                    sc.spawn(|| worker(cfg, &tasks, &next, &shared));
                    i += 1;
                }
            });
        }
        let (wst, w) = shared.into_inner().unwrap();
        total.add(&wst);
        words = w;
    }
    let words = words.sorted();
    let words_sha256: String;
    {
        let mut buf: Vec<u8> = Vec::new();
        let mut i = 0;
        while i < words.len() {
            buf.extend_from_slice(words[i]);
            buf.push(b'\n');
            i += 1;
        }
        words_sha256 = hex(&sha256(&buf));
        match &opts.out {
            Some(path) => {
                std::fs::write(path, &buf).expect("cannot write output file");
            }
            None => {
                let so = std::io::stdout();
                let mut lk = so.lock();
                lk.write_all(&buf).expect("stdout");
                lk.flush().expect("stdout");
            }
        }
    }
    let mut err = String::new();
    if let Some((lo, done_hi, target_hi)) = range_report {
        let report_perm_a = match opts.perm {
            PermMode::Identity => 1,
            PermMode::AffinePhiV1 => perm_a,
        };
        err += &format!(
            "RANGE lo={} hi={} target_hi={} total_tasks={} elapsed_s={} nodes={} words_sha256={} perm={} perm_a={} prefix_nodes={} words_sum256={}\n",
            lo, done_hi, target_hi, tasks.len(), t0.elapsed().as_secs(), total.nodes, words_sha256, opts.perm.as_str(), report_perm_a, prefix_nodes, words_sum256(&words)
        );
    }
    if cfg.walk {
        err += &format!(
            "walk calls={} with_ray={} dead={} sitefull={} sitefull_by_ray={} limit={} limit_with_ray={} skip={} states={}\n",
            total.w3calls, total.w3ray, total.w3dead, total.w3full, total.w3fullray, total.w3over, total.w3overray, 0, total.w3states
        );
        let mut r = 0;
        while r <= MAXN {
            let w = &total.w3r[r];
            if w[0] != 0 {
                let c0 = w[0] as f64;
                err += &format!(
                    "w3 R1={} calls={} dead={} ({:.3}) states/call={:.1} limit={} states/dead={:.1} states/alive={:.1}\n",
                    r,
                    w[0],
                    w[1],
                    w[1] as f64 / c0,
                    w[2] as f64 / c0,
                    w[3],
                    w[4] as f64 / (w[1] as f64 + 1e-9),
                    (w[2] - w[4]) as f64 / ((w[0] - w[1]) as f64 + 1e-9)
                );
            }
            r += 1;
        }
    }
    if cfg.walk {
        let mut kh = String::from("KHIST");
        let mut q = 0;
        while q < 22 {
            let lab = if q == 21 { ">20".to_string() } else { q.to_string() };
            kh += &format!(" {}={}", lab, total.kh[q]);
            q += 1;
        }
        err += &kh;
        err += "\n";
    }
    if cfg.w3inc != 0 {
        err += &format!(
            "w3inc witness_reused={} deadfirst_pruned={} w3fast_big_reruns=0 witness_before_setup={} repaired=0\n",
            total.w3wit, total.w3d1, total.w3wit2
        );
    }
    err += &format!("fulltests={} ", total.ntest);
    err += &format!(
        "N={} alt={} tasks={} part={}/{} nodes={} closed={} candidates={} survivors={} bfs_limit_hits={} tour_giveups={} tau_decided={} tau_rayobs={} tau_leafcuts={}\n",
        cfg.n, cfg.alt, tasks.len(), cfg.part_r, cfg.part_m, total.nodes, total.closed, total.cand, total.surv,
        total.bfs_over, total.giveup, total.taudec, total.tauob, total.tauleaf
    );
    eprint!("{}", err);
}
