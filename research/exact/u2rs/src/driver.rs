//! Driver: collects the task prefixes, runs the workers, merges the results, prints.
//! Mirrors main() of enum_u.cpp. This module is NOT part of the verified kernel: it owns the threads,
//! the atomic task counter, the lock and all I/O. The kernel (search.rs, gw3.rs, reducer.rs, cfg.rs)
//! is sequential and knows nothing about threads.

use u2rs::cfg::*;
use u2rs::search::*;
use std::io::Write;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::Mutex;
use std::time::Instant;

pub struct RunOpts {
    pub out: Option<String>,
    pub range: Option<(usize, usize)>,
    pub max_secs: Option<u64>,
    pub count_tasks: bool,
}

/// One worker: pulls task indices from the shared counter, runs the ones of its part.
/// C++: the lambda `worker`.
fn worker(cfg: &Cfg, tasks: &Vec<Vec<i32>>, next: &AtomicUsize, shared: &Mutex<(Stats, Vec<Vec<u8>>)>) {
    let mut s = Search::new(cfg);
    loop {
        let t = next.fetch_add(1, Ordering::SeqCst);
        if t >= tasks.len() {
            break;
        }
        if t % cfg.part_m != cfg.part_r {
            continue;
        }
        s.run_prefix(&tasks[t]);
    }
    s.st.giveup = s.tour_giveup;
    let mut g = shared.lock().unwrap();
    g.0.add(&s.st);
    g.1.append(&mut s.out);
}

/// Runs the whole search for the options in cfg and prints words (stdout or -out file) and counters (stderr).
pub fn run(cfg: &Cfg, opts: &RunOpts) {
    let t0 = Instant::now();
    let mut total = Stats::new();
    let tasks: Vec<Vec<i32>>;
    {
        let mut s0 = Search::new(cfg);
        s0.collect_prefixes(cfg.split);
        total.add(&s0.st);
        tasks = std::mem::take(&mut s0.collected);
    }
    if opts.count_tasks {
        println!("TASKS={}", tasks.len());
        return;
    }
    let mut words: Vec<Vec<u8>>;
    let mut range_report: Option<(usize, usize, usize)> = None;
    if let Some((raw_lo, raw_hi)) = opts.range {
        let lo = raw_lo.min(tasks.len());
        let target_hi = raw_hi.min(tasks.len());
        let mut s = Search::new(cfg);
        let mut done_hi = lo;
        for t in lo..target_hi {
            if let Some(lim) = opts.max_secs {
                if t > lo && t0.elapsed().as_secs() >= lim {
                    break;
                }
            }
            s.run_prefix(&tasks[t]);
            done_hi = t + 1;
        }
        s.st.giveup = s.tour_giveup;
        total.add(&s.st);
        words = s.out;
        range_report = Some((lo, done_hi, target_hi));
    } else {
        let next = AtomicUsize::new(0);
        let shared = Mutex::new((Stats::new(), Vec::<Vec<u8>>::new()));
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
    words.sort();
    {
        let mut buf: Vec<u8> = Vec::new();
        let mut i = 0;
        while i < words.len() {
            buf.extend_from_slice(&words[i]);
            buf.push(b'\n');
            i += 1;
        }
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
        err += &format!(
            "RANGE lo={} hi={} target_hi={} total_tasks={} elapsed_s={} nodes={}\n",
            lo, done_hi, target_hi, tasks.len(), t0.elapsed().as_secs(), total.nodes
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
