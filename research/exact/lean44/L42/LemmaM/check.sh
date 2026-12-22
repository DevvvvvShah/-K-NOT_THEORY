#!/bin/bash
# usage: L42/LemmaM/check.sh File.lean [theorem ...]   (run in research/exact/lean44; at most 3 at a time)
# Prints errors, then one verdict line. Only "OK" means verified; names given get their axioms printed.
export PATH=$HOME/.elan/bin:$PATH
f=$1; shift; t=$(mktemp -d); cp "$f" $t/F.lean
for n in "$@"; do echo "#print axioms $n" >> $t/F.lean; done
while :; do for i in 1 2 3; do exec 9>/tmp/lemmam.slot$i; flock -n 9 && break 2; done; sleep 1; done
s=$(date +%s); timeout ${LIMIT:-400} lake env lean -DautoImplicit=false $t/F.lean > $t/out 2>&1; x=$?
grep -v 'linter' $t/out | cut -c1-${W:-220} | head -${N:-80}
bad=$(grep -nE '\b(sorry|axiom|native_decide|admit|unsafe|implemented_by|extern)\b' "$f" | head -5)
e=$(grep -c 'error' $t/out); q=$(grep -c "declaration uses 'sorry'\|declaration uses .sorry" $t/out)
v=FAILED; [ $x = 0 ] && [ $e = 0 ] && [ $q = 0 ] && [ -z "$bad" ] && v=OK
[ $x = 124 ] && v="FAILED(TIMED OUT, nothing verified)"
[ -n "$bad" ] && echo "forbidden words: $bad"
echo "== $v exit=$x errors=$e sorries=$q secs=$(( $(date +%s)-s ))"; rm -rf $t
