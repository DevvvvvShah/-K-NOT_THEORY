//! Library of reducible arcs: for a word u (an arc of the polygon) the sets S of cells such that, if no cell of S
//! is a vertex, at most K corner flips inside the arc lead to a U-turn removal / free curtain (shorter polygon)
//! or to a smaller (psiZ, psiY).  A least polygon must therefore visit a cell of every S.
use crate::cfg::DELTA;
use std::sync::OnceLock;
type Set = Vec<i32>;
pub struct Lib { pub m: usize, pub idx: Vec<Vec<u32>>, pub lists: Vec<Vec<Set>> }
static L: OnceLock<Lib> = OnceLock::new();
fn ev(n: &str, d: usize) -> usize { std::env::var(n).ok().and_then(|s| s.parse().ok()).unwrap_or(d) }
pub fn lib() -> &'static Lib { L.get_or_init(|| gen(ev("LIBM", 0), ev("LIBK", 1), ev("LIBS", 4), ev("LIBPSI", 1) == 1)) }
fn cells(v: &[u8]) -> Vec<i32> { let mut p = 0; let mut r = vec![0]; for &d in v { p += DELTA[d as usize]; r.push(p); } r }
fn sub(a: &Set, b: &Set) -> bool { a.iter().all(|x| b.contains(x)) }
fn add(s: &Set, c: i32) -> Set { let mut t = s.clone(); if !t.contains(&c) { t.push(c); t.sort(); } t }
fn minimal(mut v: Vec<Set>) -> Vec<Set> { v.sort_by(|a, b| (a.len(), a).cmp(&(b.len(), b))); v.dedup(); let mut r: Vec<Set> = vec![]; for s in v { if !r.iter().any(|t| sub(t, &s)) { r.push(s); } } r }
fn all(u: &[u8], k: usize, smax: usize, psi: bool) -> Vec<Set> {
    let a = cells(u); let m = u.len(); let mut out: Vec<Set> = vec![];
    let zy = |c: &Vec<i32>| { let mut z = 0; let mut y = 0; for p in c { let q = p + 32 + 64 * 32 + 4096 * 16; z += q >> 12; y += (q >> 6) & 63; } (z, y) };
    let z0 = zy(&a);
    let mut cur: Vec<(Vec<u8>, Set)> = vec![(u.to_vec(), vec![])]; let mut seen: std::collections::HashSet<(Vec<u8>, Set)> = Default::default();
    for dep in 0..=k {
        let mut nx = vec![];
        for (v, s) in &cur {
            let c = cells(v);
            if psi && dep > 0 && zy(&c) < z0 { out.push(s.clone()); continue; }
            for i in 0..m { let d = v[i]; let mut t = s.clone(); let mut j = 1;
                while i + j < m { let e = v[i + j]; if e >> 1 == d >> 1 { if e == d ^ 1 && j >= 2 { out.push(t.clone()); } break; }
                    if j >= 2 { let q = c[i + j] - DELTA[d as usize]; if c.contains(&q) { break; } if !a.contains(&q) { t = add(&t, q); } if t.len() > smax { break; } }
                    j += 1; } }
            if dep < k { for i in 0..m - 1 { if v[i] >> 1 == v[i + 1] >> 1 { continue; }
                let q = c[i] + DELTA[v[i + 1] as usize]; if c.contains(&q) { continue; }
                let t = if a.contains(&q) { s.clone() } else { add(s, q) }; if t.len() > smax { continue; }
                let mut w = v.clone(); w.swap(i, i + 1); if seen.insert((w.clone(), t.clone())) { nx.push((w, t)); } } }
        }
        cur = nx;
    }
    minimal(out)
}
fn gen(mm: usize, k: usize, smax: usize, psi: bool) -> Lib {
    let mut lib = Lib { m: mm, idx: vec![vec![]; mm + 1], lists: vec![vec![]] };
    if mm == 0 { return lib; }
    let mut prev: std::collections::HashMap<Vec<u8>, Vec<Set>> = Default::default();
    for d in 0..6u8 { prev.insert(vec![d], vec![]); }
    let mut hist = [0usize; 16];
    for m in 2..=mm {
        lib.idx[m] = vec![0u32; 6usize.pow(m as u32)];
        let mut cur: std::collections::HashMap<Vec<u8>, Vec<Set>> = Default::default();
        for (p, pl) in prev.iter() { for d in 0..6u8 {
            let mut u = p.clone(); u.push(d);
            if u[m - 2] == d ^ 1 || (m >= 3 && u[m - 3] == d ^ 1) { continue; }
            let right = match prev.get(&u[1..].to_vec()) { Some(r) => r, None => continue };
            let c = cells(&u); if c[..m].contains(&c[m]) { continue; }
            let sh = DELTA[u[0] as usize]; let mut have: Vec<Set> = pl.clone();
            for s in right { let mut t: Set = s.iter().map(|x| x + sh).collect(); t.sort(); if !t.iter().any(|q| *q == 0) { have.push(t); } }
            // sub-arc sets that contain a cell of the longer arc are satisfied
            have.retain(|s| !s.contains(&c[m]) && !s.contains(&0));
            let base = all(&u, 0, 99, false); let mut b1 = base; if psi { for s in all(&u, 1, 1, true) { if psi_single(&u, &s) { b1.push(s); } } }
            let full = all(&u, k, smax, psi);
            let new: Vec<Set> = full.iter().filter(|s| !have.iter().any(|t| sub(t, s)) && !b1.iter().any(|t| sub(t, s))).cloned().collect();
            if !new.is_empty() { let mut code = 0usize; for &x in &u { code = code * 6 + x as usize; } lib.idx[m][code] = lib.lists.len() as u32; for s in &new { hist[s.len().min(15)] += 1; } lib.lists.push(new); }
            let mut un = have; un.extend(full); un.extend(b1); cur.insert(u, minimal(un));
        } }
        prev = cur;
    }
    eprintln!("redlib M={} K={} smax={} psi={} words={} sizes={:?}", mm, k, smax, psi, lib.lists.len() - 1, &hist[..8]);
    lib
}
// is s the site of a psi corner (one flip, no curtain)?
fn psi_single(u: &[u8], s: &Set) -> bool { let c = cells(u); s.len() == 1 && (0..u.len() - 1).any(|i| { let (a, b) = (u[i], u[i + 1]); a >> 1 != b >> 1 && c[i] + DELTA[b as usize] == s[0] && ((a == 4 && b < 4) || (b == 5 && a < 4) || (a == 2 && b < 2) || (b == 3 && a < 2)) }) }

static OM: OnceLock<bool> = OnceLock::new();
#[inline(always)] pub fn om() -> bool { *OM.get_or_init(|| ev("ONEMAX", 0) == 1) }

static SC: OnceLock<usize> = OnceLock::new();
#[inline(always)] pub fn sc() -> usize { *SC.get_or_init(|| ev("SELF", 0)) }
