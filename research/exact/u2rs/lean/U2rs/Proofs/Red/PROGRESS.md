# uproof-red: progress

- (1) `Proofs/Select/Select.lean` (any -gwk, any -gwsel, total correctness of gw_dominate): DONE, verified (lake + axioms). Main: `U2rs.Select.gw_dominate_total`.
- (2) `-reduce` soundness (`Reducer::reducible` never answers 1 on an `Irred` word): not started. Plan:
  invariant "every block of n points in q is a translate of the vertices of a word reached from w (Reach)";
  flips = Reach.flip (corner 0 via rot), a window chord adjacent = U-turn = Reach.uturn, contradicting Irred.
  Hashing is irrelevant for soundness; partial correctness suffices.
