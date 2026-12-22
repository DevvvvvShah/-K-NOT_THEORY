#!/bin/bash
# r.sh TAG N flags.. (env LIBM LIBK LIBS LIBPSI)
S=${S:-$PWD}
TIMEFORMAT="%U"; { time ${BIN:-./target/release/u2rs} $n "$@" -threads 1 -out $S/out/$tag.$n.words >/dev/null 2> $S/out/$tag.$n.err; } 2> $S/out/$tag.$n.time
printf "%-26s N=%s nodes=%s cpu=%s words=%s %s\n" $tag $n $(grep -o ' nodes=[0-9]*' $S/out/$tag.$n.err | tail -1 | cut -d= -f2) $(cat $S/out/$tag.$n.time) $(wc -l < $S/out/$tag.$n.words) "$(grep -o 'sizes=.*' $S/out/$tag.$n.err)"
