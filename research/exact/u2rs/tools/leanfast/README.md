# leanfast: check one declaration of the u2rs proofs at a time

A `lake build` of a u2rs proof module takes minutes and can exceed 15 GB. `lf.py` checks one declaration in a
memory-capped `lean` process with everything before it stubbed. See the top of `lf.py` for the commands.

    python lf.py ls WalkDfs/Sound
    python lf.py check WalkDfs/Sound <decl> -g
    python lf.py verify U2rs/Proofs/WalkDfs/Sound.lean   # real lake build + axiom check

An `OK` from `check` trusts the earlier declarations and the imports: always finish with `verify`.
The imports must already be built. Supports both Linux (/proc + fcntl) and Windows (Lean `-M` cap + hardlink/copy overlay).
`rules.py` rewrites proof idioms from older Aeneas versions; review its diff before `-w`.

`lf.py verify --one` builds in one slot with one thread, next to the checks of other agents.
`gwframes.py` generates the frame lemmas of the walk and of `update2` (which fields a function keeps), see its header.

After a change that breaks many files (a kernel change), start with `lf.py sweep`: it reports the errors of every
file in one pass instead of stopping at the first module that fails, as `lake build` does.

## Freshness, parallel sweep, cache

A built `.olean` is used only if `lake build --no-build` says the module is up to date (content hashes, not file times);
a stale `Funs`/`Types` stops the check and names the `lake build` to run.

    python lf.py sweep -j 3           # checks run in 3 processes; a file that needed over 2 GB last time runs alone
    python lf.py sweep --cache        # do not recheck a file that passed with exactly the same inputs (prints CACHED)
    python lf.py sweep --all          # recheck current files too
    python test_lf.py                 # run after any change to lf.py; needs only elan, about 3 minutes

`lf.py` must never report OK, or skip a file, when `lake build` would fail. `lake build` stays the gate for merging.
