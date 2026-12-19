# JvRSW98 — The Writhe of Knots and Links
- **Authors:** E. J. Janse van Rensburg (York University, North York, Canada), D. W. Sumners (Florida State University, Tallahassee, USA), S. G. Whittington (University of Toronto, Toronto, Canada)
- **Venue / year / identifiers:** Chapter 5 in *Ideal Knots* (World Scientific, Series on Knots and Everything, Vol. 19, 1998), pp. 70–87.
- **File:** papers/rensburg1998.pdf   **Pages:** 18
- **Text layer:** ok (scanned/OCR'd book chapter; all formulas and Table 1 checked against page images)

## Abstract
We discuss the writhe of linked and knotted simple closed curves embedded in the simple cubic lattice, Z^3. We show that the writhe of a simple closed curve in Z^3 can be computed as the average of its linking numbers with certain pushoffs, and use this result to establish a lower bound on the rate of increase of the mean absolute writhe. We present Monte Carlo results on the distribution of writhe for particular knot types, and compare the mean values with values for ideal knots. Similar results are presented for links and we show that the mean writhe of (2, 2k) torus links increases linearly with crossing number.

## Notation and conventions
- **Simple cubic lattice Z^3:** polygons counted modulo translation; p_n = number of length-n polygons (p_4 = 3, p_6 = 22, p_8 = 207, p_n = 0 for n odd) (p. 2).
- **Writhe Wr(ω):** average over all projection directions (on S^2) of the signed crossing number of a regular orthogonal projection of ω (p. 3).
- **Pushoff ω_μ:** ω + μ for μ ∈ S^2 (sphere of radius 1/2); Lk(ω, ω_μ) is the linking number (p. 4).
- **⟨Wr⟩_n, ⟨|Wr|⟩_n, ⟨Wr^2⟩_n:** expected writhe, expected absolute writhe, and expected square writhe over P_n (length-n polygons in Z^3) (p. 6).
- **Curly-cue:** self-avoiding walk {i, i, −k, −j, −i, j, j, k, −i} (or any lattice rotation) inside a 3×3×3 cube C; closing with j gives polygon \mathcal{P} with Wr(\mathcal{P}) = 1/2 (mirror \mathcal{P}^\* has Wr(\mathcal{P}^\*) = −1/2) (p. 6).
- **BFACF parameter β:** fugacity parameter controlling expected polygon length; β < β_c keeps ⟨|ω|⟩_β finite, with limiting distribution Π_ω(K) = (1/Z_K(β)) |ω| β^{|ω|} \mathcal{I}(ω ∈ \mathcal{P}(K)) (pp. 10–12).
- **Symmetric / asymmetric two-component link:** symmetric if an ambient isotopy exchanges the two components (e.g. (2, 2k)-torus links); asymmetric otherwise (e.g. 7_8^2) (p. 15).

## Numbered statements
- **Claim 1 (p. 4, proved here).** If μ lies in the interior of any octant on S^2, then ω and ω_μ are disjoint space curves and Lk(ω, ω_μ) is defined.
- **Claim 2 (p. 5, proved here).** If μ and ν lie in the interior of the same octant, then Lk(ω, ω_μ) = Lk(ω, ω_ν).
- **Claim 3 (p. 5, proved here).** If μ is not on a coordinate plane, then Lk(ω, ω_μ) = Lk(ω, ω_{−μ}).
  Consequence of Claims 1–3 (p. 5): Wr(ω) is the average of linking numbers of ω with pushoffs into four mutually non-antipodal octants; hence 4 Wr(ω) is always an integer for ω ∈ Z^3.
- **Theorem 1 (p. 8, proved here).** The probability Prob(⟨|Wr|⟩_n ≤ f(n)) approaches zero as n → ∞ for any function f(n) = o(√n). (Note: eq. 5 on p. 9 writes Prob(⟨|Wr|⟩_n ≤ f(n)) ≤ (1 − e^{−γ n}) ⌈2 f(n) + 1⌉ / √⌊ε n⌋ + e^{−γ n} R, bounding the fraction of polygons with |Wr(ω)| ≤ f(n) via Kesten's pattern theorem.)
  Proof idea: By Kesten's pattern theorem [6], all but an exponentially small fraction e^{−γ n} of length-n polygons contain D ≥ ⌊ε n⌋ translates of curly-cue P or its mirror P^\*; truncating each curly-cue changes Wr by ±1/2 (eq. 2, p. 7), so coin-tossing bounds Prob(|Wr(ω)| ≤ f(n)) ≤ ⌈2 f(n) + 1⌉ / √⌊ε n⌋ (pp. 8–9).

## Key equations and quantitative claims outside numbered statements
- p. 6–7: Curly-cue truncation additivity (eq. 2): Wr(A) = Wr(A') + Wr(\mathcal{P}), with Wr(\mathcal{P}) = 1/2.
- pp. 9–10 (eqs. 6–9): Expected absolute writhe contribution from D curly-cues is E_ω(|2k − D|) = 2^{−D+1} D \binom{D−1}{(D−1)/2} (D odd) or 2^{−D} D \binom{D}{D/2} (D even) ~ n^{1/2}.
- p. 11 (eqs. 1–2): BFACF transition probability P(ω → ν) = (\mathcal{I}(|ω| ≥ |ν|) + β^2 \mathcal{I}(|ω| < |ν|)) / (4|ω|) and detailed balance |ω| β^{|ω|} P(ω → ν) = |ν| β^{|ν|} P(ν → ω).
- p. 12: Mean writhe of any achiral knot is 0 (if ⟨Wr⟩ ≠ 0 then K is chiral; converse not known).
- pp. 13–14 (numerical, BFACF up to n = 250): Distribution of writhe widens with n, while mean writhe ⟨Wr⟩ is nearly independent of n. Estimates: ⟨Wr(3_1^+)⟩ = 3.441 ± 0.025 (3.44 in Table 1), ⟨Wr(5_1^+)⟩ = 6.254 ± 0.011 (6.25 in Table 1).
- pp. 13–14 (numerical): Linear fit for (2, 2k+1)-torus knots (3_1, 5_1, 7_1, 9_1): ⟨Wr⟩ ≈ 1.409 C − 0.789 (residual deviance ≈ 2×10^{−5}). For even and odd twist knots (4_1, 6_1, 8_1, … and 3_1, 5_2, 7_2, …), slope of ⟨Wr⟩ vs crossing number C is ≈ 0.59. Linear behavior also observed for Conway families ⟨2k+1, 1, 2k⟩, ⟨2k−1, 1, 2k⟩, ⟨1, 2k−1, 1, 2k−1, 2⟩.
- p. 15 (numerical, composite knots): Writhe is additive under lattice concatenation [11] and numerically additive under connect sum: ⟨Wr(3_1^−)⟩ = −3.441 ± 0.025, ⟨Wr(5_1^−)⟩ = −6.254 ± 0.011, ⟨Wr(5_1^− # 3_1^−)⟩ = −9.657 ± 0.58, ⟨Wr(5_1^− # 3_1^+)⟩ = −2.790 ± 0.048.
- pp. 15–16 (quoted [13], links): Mean writhe of (2, 2k)-torus links (k = 2, 3, 4, 5, n ≤ 140) is nearly n-independent and increases roughly linearly with k. For unequal lengths in (2, 4)-torus link, 20-gon has ⟨Wr⟩ = 0.53 ± 0.03 and 40-gon has ⟨Wr⟩ = 3.35 ± 0.13.

## Methods / algorithms
1. **Exact lattice writhe (pp. 4–5, 13):** Average linking numbers with 4 pushoffs into mutually non-antipodal octants (e.g. (±1, ±1, +1)/2), computed in O(n log n) CPU time via heap sorting on vertex coordinates.
2. **BFACF Monte Carlo sampling (pp. 10–13):** Type I (±2 edges) and Type II (length-preserving) moves with Metropolis acceptance probability β^2 for +2 moves; multiple β values used to sample polygons of fixed knot type up to length n = 250; mean writhe estimated as the y-intercept of a linear least-squares fit vs n.

## Tables
- **Table 1 (p. 16)** — *Estimates of mean writhe for various chiral knots.*

| knot type | Janse van Rensburg et al (average) | Janse van Rensburg et al (minimal) | Le Bret | Katritch et al (ideal) | Katritch et al (5400bp) | Katritch et al (1800bp) |
| --- | --- | --- | --- | --- | --- | --- |
| 3_1 | 3.44 | 3.44 | 3.5 | 3.41 | 3.43 | 3.41 |
| 5_1 | 6.25 | 6.25 | 6.3 | 6.26 | 6.30 | 6.21 |
| 5_2 | 4.55 | 4.49 | 4.7 | 4.54 | 4.56 | 4.59 |
| 6_1 | 1.16 | 0.93 | | 1.23 | 1.20 | 1.18 |
| 6_2 | 2.83 | 2.69 | | 2.70 | 2.83 | 2.76 |
| 7_1 | 9.07 | 9.28 | | 9.15 | 9.10 | 8.95 |
| 7_2 | 5.74 | | | 5.82 | 5.79 | 5.77 |
| 8_1 | 2.35 | | | 2.33 | 2.47 | 2.43 |
| 8_{19} | 8.73 | | | 8.64 | | |
| 9_1 | 11.89 | | | 12.07 | 12.0 | |
| 9_2 | 6.95 | | | 6.84 | 6.94 | |
| 10_1 | 3.55 | | | 3.47 | 3.60 | |
| 10_{161} | 9.30 | | | 9.45 | | |
| 3_1 # 3_1 | 6.91 | | | 6.81 | | |

## Figures
- **Figure 1 (p. 3)** — "The sign-convention for projected arcs crossing each other in the plane." *What it shows:* Positive (+1) and negative (−1) crossing diagrams of two oriented perpendicular arcs.
- **Figure 2 (p. 7)** — "A curly-cue can be truncated from a polygon as shown here. The writhe of the polygon is additive with respect to this truncation." *What it shows:* 3D schematic of a curly-cue subwalk with dashed truncation edge.
- **Figure 3 (p. 7)** — "The projection in the xy-plane of a section of a polygon (and one of its push-offs) which contains a curly-cue. The curly-cue can be truncated at the dashed lines." *What it shows:* Planar projection of polygon A and its (i+j+k)/2 pushoff A_1 with the key crossing encircled.
- **Figure 4 (p. 10)** — "The elementary moves of the BFACF algorithm. Moves of type I can increase or decrease the length of the polygon by two edges. Moves of type II are length preserving." *What it shows:* Local lattice edge-replacement diagrams for Type I and Type II BFACF moves.
- **Figure 5 (p. 14)** — "The distribution of writhe for a lattice knot of type 5_1. The distribution for each value of n has been normalised to 1. Notice that the minimal number of edges to tie the knot in Z^3 is 34, so that there are no data for polygons shorter than 34 edges." *What it shows:* 3D surface/histogram of normalized writhe distribution (4 × writhe from −40 to +40) vs polygon length n (0 to 250).

## Stated limitations, open problems, future work
- p. 10: "An important open question is to derive an upper bound on the n-dependence of the absolute writhe of the polygon, rather than focussing on the curly-cues."
- p. 12 (footnote c): Converse of "nonzero mean writhe implies chiral" is not known to be true.
- p. 17: Results in §§5–6 (n-independence of mean writhe, additivity under connect sum, linearity in knot/link families) are numerical observations; rigorous proofs remain open.

## References worth following
- [1] V. Katritch et al., Geometry and physics of knots, Nature 384 (1996) 142–145.
- [2] V. Katritch et al., Properties of ideal composite knots, Nature 388 (1997) 148–151.
- [6] H. Kesten, The number of self-avoiding walks, J. Math. Phys. 4 (1963) 960.
- [9] E. J. Janse van Rensburg, S. G. Whittington, The BFACF algorithm and knotted polygons, J. Phys. A: Math. Gen. 24 (1991) 5553–5567.
- [11] E. J. Janse van Rensburg et al., The writhe of knots in the cubic lattice, J. Knot Theory Ramifications 6 (1997) 31–44.
- [13] M. Gee, S. G. Whittington, Induced writhe in linked polygons, J. Phys. A: Math. Gen. 30 (1997) L1–5.

## Extraction notes
- All 18 pages viewed and verified against page images.
- Table 1 verified cell by cell against p. 16 image.
- No figures rendered (no renderer available in sandbox).
