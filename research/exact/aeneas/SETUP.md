# Aeneas toolchain for the Rust search

Aeneas turns safe Rust into a Lean model of the same program. With it we can prove in Lean that the Rust
search (`research/exact/u2rs`) computes what the Lean search `L42` computes, and then let the fast Rust
binary replace `check42` in the volunteer runs. Until that proof exists, the pinned binary stays
`check42`.

The pipeline has two programs:
- **Charon** reads a Rust crate (through the Rust compiler) and writes its code to a `.llbc` file.
- **Aeneas** reads the `.llbc` file and writes Lean definitions, one per Rust function, that use the Lean
  library in `aeneas-src/backends/lean` (Mathlib-based).

## Build

```sh
research/exact/aeneas/build_toolchain.sh          # installs into /opt/aeneas; PREFIX=... to change
```

Most of the time goes to the Rust build of Charon. It needs:
- `git`, `rustup`, `elan`, and Nix (only for the OCaml packages);
- network access to `github.com`, `static.rust-lang.org`, `releases.nixos.org`, `cache.nixos.org`,
  `releases.lean-lang.org` and `cache.mathlib.org`.

The script does five steps:
1. It clones Aeneas at `bdd300b` and Charon at `c15e066`, the Charon commit that this Aeneas pins.
2. It builds Charon with the Rust nightly named in Charon's `rust-toolchain` file (`nightly-2026-11-25`).
3. It builds Aeneas with OCaml from nixpkgs (`shell.nix`). Two OCaml libraries are not in nixpkgs; the
   script clones them at the versions Aeneas asks for (`easy_logging` 0.8.2, `ppx_deriving_hash` 0.1.5).
   The `visitors` library of nixpkgs is 20251010 rather than the pinned 20260520; Aeneas builds with it.
4. It installs Lean v4.36.0 and builds the Aeneas Lean library, taking Mathlib from its build cache.
5. It runs the smoke test: the crate `smoke/` through Charon, Aeneas and Lean.

The script repeats the steps that were run by hand on 2026-12-03 in a cloud session. It has not yet
been run end to end as one script.

The official route, `nix build github:AeneasVerif/aeneas`, does the same in one command, but it needs
`api.github.com`, which the cloud sessions cannot reach.

## Use

```sh
cd <crate>
PATH=/opt/aeneas/charon/charon/target/release:$PATH charon cargo --preset=aeneas
/opt/aeneas/ws/_build/install/default/bin/aeneas -backend lean <crate>.llbc -dest out
```

`out/<Crate>.lean` starts with `import Aeneas`. A Lean project that uses it requires the Aeneas Lean
library (`aeneas-src/backends/lean`) and must be on Lean v4.36.0.

**Standard library functions.** Aeneas models most of `core` (integers with overflow checks, arrays,
slices, `Vec`). A function it has no model for becomes an `axiom` in the output. In the smoke test this
happens to `u64::count_ones`. Each such axiom must be replaced by a definition, with a proof that it
agrees with Rust, before a theorem may rest on it; `#print axioms` shows any that remain. The `u2rs`
kernel has done this: its standard functions are definitions with proofs (`lean/U2rs/FunsExternal.lean`,
`lean/U2rs/Proofs/StdSpecs.lean`), and `u2rs/lean/axioms.txt` shows only `propext`, `Classical.choice`
and `Quot.sound`.

**What Aeneas accepts.** Safe Rust only, no threads, no trait objects, no closures that capture by
mutable reference. The search kernel of `u2rs` (`search.rs`, `gw3.rs`, `reducer.rs`) is safe Rust
without threads; the thread pool lives in `driver.rs`. The kernel is a library crate (`u2rs/src/lib.rs`).
The `u2rs` translation is done: `u2rs/aeneas.sh` runs Charon and Aeneas on it, and `u2rs/AENEAS.md` says
what was rewritten and what is translated.

**Memory.** Charon runs the Rust compiler with extra analyses, and Aeneas is also heavy. A full
`u2rs/aeneas.sh` run takes about 5 minutes and about 10 GB peak memory. Run nothing else beside it. On the
whole `u2rs` crate, an earlier run was killed for lack of memory while other builds ran. Set a limit
around the run (see the pilot notes below).

## Notes from the `u2rs` pilot (2026-12-03)

- Charon needs the rustup component `miri` on the nightly: `rustup component add --toolchain nightly-2026-11-25 miri`.
- The command is `charon cargo --preset=aeneas --start-from crate -- --lib` (the `--lib` goes after `--`). `--start-from`
  does not accept inherent impl methods. (The method was then marked `#[charon::opaque]`; no function is
  opaque now, so no mark is used.) The marks need
  `RUSTFLAGS="--cfg charon -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(charon)"`; `u2rs/aeneas.sh` sets it.
- Set `ulimit -v 14000000` around Charon and Aeneas. A function with many early returns makes Charon or Aeneas
  grow without bound (Aeneas reached 12 GB after 34 minutes); the limit turns that into an error.
- The Lean project can use the Aeneas library by path with the packages directory of
  `aeneas-src/backends/lean` linked as `.lake/packages`; this avoids a second Mathlib download.
