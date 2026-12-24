//! u2rs: safe-Rust port of the lattice-knot search U2 (dmon2/enum_u.cpp).
//! main.rs: command line parsing (C++: the option loop of main()).
#![forbid(unsafe_code)]

mod driver;

use u2rs::cfg::{Cfg, GWKMAX};

fn arg_i(args: &Vec<String>, i: &mut usize) -> Result<i64, String> {
    *i += 1;
    if *i >= args.len() {
        return Err("missing option value".to_string());
    }
    let s = args[*i].trim();
    s.parse::<i64>().map_err(|_| format!("bad number {:?}", args[*i]))
}

fn parse(args: &Vec<String>) -> Result<(Cfg, driver::RunOpts), String> {
    if args.len() < 2 {
        return Err("usage: u2rs N [options]".to_string());
    }
    let mut c = Cfg::new();
    let mut opts = driver::RunOpts {
        out: None,
        range: None,
        max_secs: None,
        count_tasks: false,
        perm: driver::PermMode::Identity,
    };
    c.n = args[1].parse::<i32>().map_err(|_| format!("bad length {:?}", args[1]))?;
    c.threads = match std::thread::available_parallelism() {
        Ok(v) => v.get(),
        Err(_) => 1,
    };
    let (mut gwv, mut walkc, mut w3ent, mut w3nb) = (0i64, 0i64, 0i64, 0i64);
    let mut i = 2;
    while i < args.len() {
        let a = args[i].clone();
        match a.as_str() {
            // the run configurations of L42/Targets.lean, with the flags vol-run.yml gives them;
            // later options override. rcAotp and rcPlaneAotp have no u2rs counterpart.
            "--preset" => {
                let mut full = false;
                let mut fast = false;
                i += 1;
                if i >= args.len() {
                    return Err("missing option value".to_string());
                }
                match args[i].as_str() {
                    "rcMain" => {}
                    "rcPlane" => c.prime = true,
                    // every prune of the C++ production runs, plus the composed-move library (-lib). Soundness:
                    // -prime/-stair/-plane4/-aotp assume the knot is prime (Lemma 3, PlaneHyp); see speedup/README.md.
                    "rcFull" => full = true,
                    // rcFull plus a stronger walk: keep up to 7 obligations, chosen spread out (-gwsel 2), and run
                    // the walk up to r1 = N/2 + 6. Same relaxation, only stronger (research/exact/optim/LOG.md).
                    "rcFast" => {
                        full = true;
                        fast = true;
                    }
                    other => return Err(format!("unknown --preset {:?} (rcMain, rcPlane, rcFull or rcFast)", other)),
                }
                c.mstonly = true;
                c.reduce = false;
                c.tour = false;
                c.tau = 0;
                c.aot = true;
                c.aotm = true;
                c.alt = 4;
                c.adapt = 1;
                c.split = match c.n {
                    n if n <= 34 => 8,
                    36 => 9,
                    38 => 10,
                    40 => 11,
                    _ => 12,
                };
                c.walk = true;
                c.walk_lo = 8;
                c.walk_hi = c.n / 2 + 2;
                if fast {
                    // at most 32: the walk packs its three step counts 5 bits each (a longer walk bound changes only
                    // the speed, and the proof covers walk_hi <= 32)
                    c.walk_hi = (c.n / 2 + 6).min(32);
                    c.gwk = match c.n {
                        n if n >= 52 => 9,
                        n if n >= 50 => 8,
                        _ => 7,
                    };
                    c.gwsel = 2;
                }
                gwv = 1;
                walkc = 2;
                w3ent = 2;
                w3nb = 4;
                c.w3inc = 2;
                c.gwlim = 100000;
                if full {
                    c.prime = true;
                    c.stair = true;
                    c.aotc = true;
                    c.aotp = true;
                    c.face = true;
                    c.plane4 = true;
                    c.crank = true;
                    c.cycleaf = true;
                    c.tau = 1;
                    c.tauz = true;
                    c.tauax = true;
                    c.ax1d = true;
                    c.hkk = 5;
                    c.hkw = true;
                    c.pre1 = true;
                    c.tour = true;
                    c.reduce = true;
                    c.lib = true;
                }
            }
            "-alt" => c.alt = arg_i(args, &mut i)? as i32,
            "-aot" => c.aot = true,
            "-aotm" => {
                c.aot = true;
                c.aotm = true;
            }
            "-prime" => c.prime = true,
            "-stair" => {
                c.stair = true;
                c.prime = true;
            }
            "-aotc" => {
                c.aot = true;
                c.aotc = true;
            }
            "-noreduce" => c.reduce = false,
            "-notauleaf" => c.tauleaf = false,
            "-notour" => c.tour = false,
            "-face" => c.face = true,
            "-adapt" => c.adapt = arg_i(args, &mut i)? as i32,
            "-crank" => c.crank = true,
            "-cycleaf" => c.cycleaf = true,
            "-tau" => c.tau = arg_i(args, &mut i)? as i32,
            "-tauz" => c.tauz = arg_i(args, &mut i)? != 0,
            "-tauax" => c.tauax = arg_i(args, &mut i)? != 0,
            "-aotp" => c.aotp = true,
            "-plane4" => c.plane4 = true,
            "-nomst" => {}
            "-bfs" => c.bfs_limit = arg_i(args, &mut i)? as i32,
            "-tourcap" => {
                arg_i(args, &mut i)?;
            }
            "-split" => c.split = arg_i(args, &mut i)? as i32,
            "-part" => {
                c.part_r = arg_i(args, &mut i)? as usize;
                c.part_m = arg_i(args, &mut i)? as usize;
            }
            "-range" => {
                let lo = arg_i(args, &mut i)?;
                let hi = arg_i(args, &mut i)?;
                if lo < 0 || hi < lo {
                    return Err("-range LO HI needs 0 <= LO <= HI".to_string());
                }
                opts.range = Some((lo as usize, hi as usize));
            }
            "-max-secs" => {
                let s = arg_i(args, &mut i)?;
                if s > 0 {
                    opts.max_secs = Some(s as u64);
                }
            }
            "-count-tasks" => opts.count_tasks = true,
            "-perm" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing option value".to_string());
                }
                opts.perm = match args[i].as_str() {
                    "identity" => driver::PermMode::Identity,
                    "affine-phi-v1" => driver::PermMode::AffinePhiV1,
                    other => return Err(format!("unknown -perm mode {} (expected identity or affine-phi-v1)", other)),
                };
            }
            "-threads" => c.threads = arg_i(args, &mut i)? as usize,
            "-out" => {
                i += 1;
                if i >= args.len() {
                    return Err("missing option value".to_string());
                }
                opts.out = Some(args[i].clone());
            }
            "-ax1d" => c.ax1d = true,
            "-mstonly" => c.mstonly = true,
            "-hk" => c.hkk = arg_i(args, &mut i)? as i32,
            "-hkw" => c.hkw = true,
            "-walk" => {
                c.walk = true;
                c.walk_lo = arg_i(args, &mut i)? as i32;
                c.walk_hi = arg_i(args, &mut i)? as i32;
            }
            "-w3nb" => w3nb = arg_i(args, &mut i)?,
            "-w3ent" => w3ent = arg_i(args, &mut i)?,
            "-w3inc" => c.w3inc = arg_i(args, &mut i)? as i32,
            "-pre1" => c.pre1 = true,
            "-lib" => c.lib = true,
            "-nolib" => c.lib = false,
            "-walkc" => walkc = arg_i(args, &mut i)?,
            "-gwv" => gwv = arg_i(args, &mut i)?,
            "-gwlim" => c.gwlim = arg_i(args, &mut i)? as u64,
            "-gwk" => c.gwk = arg_i(args, &mut i)? as usize,
            "-gwsel" => c.gwsel = arg_i(args, &mut i)? as i32,
            _ => return Err(format!("unknown option {} (u2rs: option not supported, see README)", a)),
        }
        i += 1;
    }
    if c.n < 4 || c.n > 54 || (c.n & 1) != 0 {
        return Err("N must be even, 4..54".to_string());
    }
    // counts of 32 or more do not fit the 5-bit fields of the walk
    if c.walk && c.walk_hi > 32 {
        return Err("-walk LO HI needs HI <= 32".to_string());
    }
    if !c.mstonly {
        return Err("u2rs requires -mstonly".to_string());
    }
    if c.adapt != 0 && c.adapt != 1 {
        return Err("u2rs supports -adapt 0 and 1 only".to_string());
    }
    if c.tau != 0 && c.tau != 1 {
        return Err("u2rs supports -tau 0 and 1 only".to_string());
    }
    if c.walk && !(gwv == 1 && walkc == 2 && w3ent == 2 && w3nb == 4 && c.w3inc == 2 && c.aot) {
        return Err("u2rs with -walk requires -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 and -aot/-aotm/-aotc".to_string());
    }
    if !c.walk && (c.w3inc != 0) {
        // C++ prints the w3inc line whenever W3INC is set; keep that behaviour
    }
    if c.gwk < 1 || c.gwk > GWKMAX {
        return Err(format!("-gwk K needs 1 <= K <= {}", GWKMAX));
    }
    if c.gwsel < 0 || c.gwsel > 3 {
        return Err("-gwsel M needs 0 <= M <= 3".to_string());
    }
    if c.hkk > 8 {
        return Err("-hk K needs K <= 8".to_string());
    }
    if c.split > c.n - 2 {
        c.split = c.n - 2;
    }
    if c.split < 1 {
        c.split = 1;
    }
    if c.split > driver::MAX_SPLIT {
        return Err(format!("-split D needs D <= {} (packed prefixes)", driver::MAX_SPLIT));
    }
    if c.part_m == 0 {
        return Err("-part R M needs M >= 1".to_string());
    }
    if c.threads == 0 {
        c.threads = 1;
    }
    Ok((c, opts))
}

fn main() {
    let args: Vec<String> = std::env::args().collect();
    let (c, opts) = match parse(&args) {
        Ok(c) => c,
        Err(m) => {
            eprintln!("{}", m);
            std::process::exit(1);
        }
    };
    driver::run(&c, &opts);
}
