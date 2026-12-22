#!/bin/bash
# bench.sh "<baseline flags>" "<new flags>" [new binary]   (complete runs, so both see the same search space)
#   e.g. tools/bench.sh "--preset rcFull" "--preset rcFull -selfc"        env NS="30 32 34"
set -euo pipefail
D=$(cd "$(dirname "$0")" && pwd); K=$D/../../u2rs; BASE=$1; NEW=$2; BIN=${3:-$K/target/release/u2rs}
[ -x "$K/target/release/u2rs" ] || (cd "$K" && cargo build --release)
T=$(mktemp -d); trap 'rm -rf "$T"' EXIT; TIMEFORMAT=%U
for n in ${NS:-30 32 34}; do
  a=$( { time "$K/target/release/u2rs" $n $BASE -threads 1 >"$T/a" 2>"$T/ae"; } 2>&1 )
  b=$( { time "$BIN" $n $NEW -threads 1 >"$T/b" 2>"$T/be"; } 2>&1 )
  na=$(grep -o ' nodes=[0-9]*' "$T/ae" | tail -1 | cut -d= -f2); nb=$(grep -o ' nodes=[0-9]*' "$T/be" | tail -1 | cut -d= -f2)
  printf 'N=%s cpu %s -> %s  nodes %s -> %s  words %s -> %s\n' $n $a $b $na $nb $(wc -l <"$T/a") $(wc -l <"$T/b")
  python3 "$D/knots.py" "$T/a" "$T/b" || echo "  LOST a knot type (fine only if the rule drops it on purpose)"
done
