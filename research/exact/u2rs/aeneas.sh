#!/bin/bash
# Charon + Aeneas on the kernel library. Usage: ./aeneas.sh [START_FROM [OUTDIR]]
# Output (Types.lean, Funs.lean, FunsExternal_Template.lean) goes to lean/U2rs; see lean/README.md.
# START_FROM defaults to "crate" (the whole kernel). Needs the toolchain of ../aeneas/SETUP.md.
cd "$(dirname "$0")" || exit 1
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:/opt/aeneas/charon/charon/target/release:$PATH
# `--cfg charon` switches on the #[charon::opaque] marks in the sources (see AENEAS.md).
export RUSTFLAGS="--cfg charon -Zcrate-attr=feature(register_tool) -Zcrate-attr=register_tool(charon)"
SF=${1:-crate}; OUT=${2:-lean/U2rs}
charon cargo --preset=aeneas --start-from "$SF" -- --lib || exit 1
mkdir -p "$OUT"; rm -f "$OUT/Types.lean" "$OUT/Funs.lean" "$OUT/FunsExternal_Template.lean"  # FunsExternal.lean is kept (hand-written)
/opt/aeneas/ws/_build/install/default/bin/aeneas -backend lean u2rs.llbc -dest "$OUT" -split-files -max-recdepth 20000
