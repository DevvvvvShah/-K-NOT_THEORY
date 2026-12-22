#!/usr/bin/env bash
# Two-stage PGO build of u2rs for x86-64-v3: instrumented build, training run, optimised build.
# The binary is left in target/release/u2rs. Needs the rustup component llvm-tools-preview.
set -euo pipefail
cd "$(dirname "$0")"
prof=$(mktemp -d)
trap 'rm -rf "$prof"' EXIT
profdata=$(find "$(rustc --print sysroot)" -name llvm-profdata -type f | head -n1)
[ -n "$profdata" ] || { echo "llvm-profdata not found: rustup component add llvm-tools-preview" >&2; exit 1; }
base="-C target-cpu=x86-64-v3"
RUSTFLAGS="$base -Cprofile-generate=$prof" cargo build --release --locked
target/release/u2rs 34 -mstonly -noreduce -notour -tau 0 -threads 1 -aot -aotm -alt 4 -adapt 1 -split 8 \
  -walk 8 19 -gwv 1 -walkc 2 -w3ent 2 -w3nb 4 -w3inc 2 -gwlim 100000 \
  -range 0 300 -perm affine-phi-v1 >/dev/null 2>&1
"$profdata" merge -o "$prof/merged.profdata" "$prof"/*.profraw
RUSTFLAGS="$base -Cprofile-use=$prof/merged.profdata" cargo build --release --locked
