#!/bin/bash
# Check that the translated driver functions (../lean/U2drv) are those of ../src/driver.rs.
# Needs the toolchain of ../aeneas.sh. Run: ./run.sh
cd "$(dirname "$0")" || exit 1
export PATH=$HOME/.elan/bin:$HOME/.cargo/bin:/opt/aeneas/charon/charon/target/release:$PATH

python3 gen.py ../src/driver.rs --check || exit 1
# The certificate takes one task list for all calls: the kernel must not read `threads` (plan/06_driver.md §4).
for f in search gw3 reducer libtab; do
  if sed 's://.*$::' "../src/$f.rs" | grep -nw threads; then echo "FAIL: src/$f.rs mentions threads"; exit 1; fi
done
cargo test --quiet || exit 1
charon cargo --preset=aeneas -- --lib || exit 1
tmp=$(mktemp -d) || exit 1
trap 'rm -rf "$tmp"' EXIT
/opt/aeneas/ws/_build/install/default/bin/aeneas -backend lean u2drv.llbc -dest "$tmp" -split-files || exit 1
for f in Types Funs; do
  diff -u "../lean/U2drv/$f.lean" "$tmp/$f.lean" || { echo "FAIL: ../lean/U2drv/$f.lean is stale"; exit 1; }
done
echo "OK: driver functions agree with ../lean/U2drv"
