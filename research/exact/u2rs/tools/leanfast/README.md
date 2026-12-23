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
