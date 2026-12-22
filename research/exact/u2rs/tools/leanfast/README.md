# leanfast: check one declaration of the u2rs proofs at a time

A `lake build` of a u2rs proof module takes minutes and can exceed 15 GB. `lf.py` checks one declaration in a
memory-capped `lean` process with everything before it stubbed. See the top of `lf.py` for the commands.

    python3 lf.py ls WalkDfs/Sound
    python3 lf.py check WalkDfs/Sound <decl> -g
    python3 lf.py verify U2rs/Proofs/WalkDfs/Sound.lean   # real lake build + axiom check

An `OK` from `check` trusts the earlier declarations and the imports: always finish with `verify`.
The imports must already be built. Linux only (reads /proc). `rules.py` rewrites proof idioms from older Aeneas
versions; review its diff before `-w`.
