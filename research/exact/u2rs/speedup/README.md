# Kernel speed-up research (issue #7), prototypes

Nothing here changes the verified kernel in `../src`. Build the prototype from a copy of `..`:

    cp speedup/redlib.rs src/ && patch -p1 < speedup/kernel.patch && cargo build --release

Settings (environment): `LIBM=6 LIBK=2 LIBS=4` composed-move library (window, flips, cells); `ONEMAX=1` plane rule
for every knot type (Lemma M) in place of the prime one; `SELF=1` self-consistent walk bound.
`SELF=2` LOSES WORDS (149 of 212 kept at N=30): do not use.

* `redlib.rs`   for each arc of up to LIBM letters, the sets of cells of which one must be visited, because otherwise
                at most LIBK corner flips lead to a shorter polygon or a lower normal form.
* `Reduce.lean` `representative_kept`: every `KnotClass`, prime or not, has a shortest word that passes the normal form
                with tau, the face rule and all composed moves at once. Axioms: propext, Classical.choice, Quot.sound.
                Not proved: that the table in `redlib.rs` and the changed search implement this rule.
* `red.cpp`     how many flips expose a shorter polygon, for a list of words.
* `r.sh`, `big.sh`  the runs.

Work in progress; measurements follow.
