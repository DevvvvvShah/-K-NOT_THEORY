# JvRP99 — The Curvature of Lattice Knots
- **Authors:** E. J. Janse van Rensburg, S. D. Promislow (Department of Mathematics and Statistics, York University, North York, Ontario, Canada)
- **Venue / year / identifiers:** Journal of Knot Theory and Its Ramifications, Vol. 8, No. 4 (1999) 463–490 (Received 27 October 1997).
- **File:** papers/vanrensburg1999.pdf   **Pages:** 28
- **Text layer:** ok (scanned/OCR'd journal PDF; all formulas and tables checked against page images)

## Abstract
A result of Milnor [1] states that the infimum of the total curvature of a tame knot K is given by 2π μ(K), where μ(K) is the crookedness of the knot K. It is also known that μ(K) = b(K), where b(K) is the bridge index of K [2]. The situation appears to be quite different for knots realised as polygons in the cubic lattice. We study the total curvature of lattice knots by developing algebraic techniques to estimate minimal curvature in the cubic lattice. We perform simulations to estimate the minimal curvature of lattice knots, and conclude that the situation is very different than for tame knots in R^3.

## Notation and conventions
- **Cubic lattice Z^3:** vertices in Z^3 with unit-length edges; polygons counted modulo rotation and/or translation (girth = 4) (p. 1).
- **Curvature \mathcal{L}(K) and \mathcal{L}(\mathcal{K}):** number of right angles (corners, or equivalently straight line segments) in a lattice knot K, in units of π/2 (so total curvature is \mathcal{L}(K) · π/2); minimal lattice curvature of knot type \mathcal{K} is \mathcal{L}(\mathcal{K}) = min_{K ∈ \mathcal{K}} \mathcal{L}(K) (pp. 2, 15).
- **S_n, C_n:** S_n = {−n, …, −1, 1, …, n}; C_n = cyclic permutations of S_n viewed as 2n-vertex cycle graphs with edges e_i = (a_i, a_{i+1}) (p. 3).
- **Regular / semiregular weight function w:** assigns real weights w_i to edges e_i with ∑_{i=1}^{2n} w_i = 0 and w(−k, k) > 0 (regular) or w(−k, k) ≥ 0 (semiregular) for all k = 1, …, n (p. 4).
- **α(c):** min{α(w) | w is regular on c}, where α(w) is the number of edges with non-zero weight (p. 5).
- **Standard position:** w(−a, b) ≥ 0, w(a, −b) ≤ 0, w(a, b) = 0, w(−a, −b) = 0 for all edges (p. 5).
- **Pre-image (p. 6) and interlacing (p. 10):** operations on C_n sequences.
- **v(K), n(K, v), c(K, v), α(K, v):** unit vectors v giving regular projections π_v(K) onto v · x = 0; n(K, v) = crossing number of π_v(K); c(K, v) ∈ C_{n(K, v)} = signed crossing sequence (+ for overpass, − for underpass); α(K, v) = α(c(K, v)) (p. 15).
- **M(K):** minimal edge number necessary to realize a lattice knot of type K (p. 22).
- **ν_{\mathcal{K}}:** minimal lattice curvature index lim_{n→∞} \mathcal{L}(\mathcal{K}^n)/n (pp. 2, 24).

## Numbered statements
- **Lemma 1 (p. 4, proved in text).** The sum of a regular and a semiregular function is regular, and the sum of two semiregular weight functions is semiregular.
- **Lemma 2 (p. 5, proved here).** For all c ∈ C_n, α(c) ≤ n + 1.
- **Theorem 3 (p. 5, proved here).** For any regular weight function w there is a regular weight function w' in standard position such that α(w') ≤ α(w).
- **Lemma 4 (p. 6, proved here).** If c_n is a pre-image of c_k, then α(c_n) ≤ α(c_k).
- **Lemma 5 (pp. 6–7, proved here).** c is a pre-image of c_1 (the unique element of C_1) if and only if α(c) ≤ 2 (in this case, c consists of all positive entries followed by all negative entries).
- **Lemma 6 (p. 7, proved here).** Let c ∈ C_{n−1}. If the pair of labels {−n, n} are added to c to create the sequence d ∈ C_n, then α(c) ≤ α(d) ≤ α(c) + 2.
- **Theorem 7 (p. 8, proved here).** If c ∈ C_n then α(c) ≤ 3 if and only if there are sets A and B such that A ∪ B = {1, 2, …, n} and c = A^− B C or c = B A^− C, where A^− denotes the negated elements of A, in any order, and C denotes the union of the elements of A and the negated elements of B, in any order.
- **Corollary 8 (p. 8, proved here).** For any alternating sequence c ∈ C_n where n ≥ 2, α(c) > 3.
- **Lemma 9 (p. 9, proved here).** α(a_n) = n if n ≥ 5, and α(a_3) = 4 (where a_n = (−1, 2, −3, …, −n, 1, −2, 3, …, n) for odd n).
- **Lemma 10 (p. 9, proved here).** α(b_n) = n + 1 (where b_n = (−1, 2, −3, …, ±n, ∓n, …, 3, −2, 1)).
- **Lemma 11 (p. 9, proved here).** α(c_n) = α(a_{n−1}) (where c_n = (−1, 2, −3, …, n, 1, −2, 3, …, −n) for even n).
- **Lemma 12 (p. 10, proved here).** α(e) ≥ α(c) + α(d) − 4 (for e obtained by interlacing c and d).
- **Theorem 13 (p. 11, proved here).** Given sequences c_1, …, c_k with c_i = χ_{i,1} … χ_{i, n_i}, if e is any interlacing of these then α(e) ≥ ∑_{i=1}^k α(c_i) − ∑_{i=1}^k n_k ⚠ [printed `n_k`, likely `2k` or `2(k-1)`? Transcribed as printed].
- **Lemma 14 (p. 11, proved here).** s + t − 2 ≤ α(b_{s, t}) ≤ s + t, and α(b_{2, t}) = 2 + t.
- **Lemma 15 (p. 12, stated here).** Suppose t ≥ 5. Then α(a_{s, t}) ≥ s + t − 4 for all even s ≥ 4, and α(a_{2, t}) ≥ t.
- **Theorem 16 (p. 13, proved here).** Let σ ∈ S_n, m > 0, v = σ_m σ_{m−1} … σ_2 σ_1 where each σ_i ∈ {σ, τ} with τ(i) = σ(i + 1). Suppose v has p orbits, m_1 indices have σ_i = σ, and m_2 = m − m_1. If c is any alternating sequence with associated permutation σ, then α(c) ≥ p / max(m_1, m_2).
- **Theorem 17 (p. 16, proved here).** For any pair (K, v) in \mathcal{A}, \mathcal{L}(K) ≥ 3 α(K, v) − 2 n(K, v).
  Proof idea: Projection of unit steps along each of the 3 coordinate axes gives a regular weight function on c(K, v) with ≥ α(K, v) non-zero weights (each a right angle); each right angle involves two axes, overcounting by at most 2 n(K, v) (pp. 16–17).
- **Theorem 18 (p. 17, proved here).** For any lattice knot K ∈ \mathcal{S}: \mathcal{L}(K) ≥ min_{v ∈ v(K)} {3 α(K, v)}.
  Proof idea: Choose v = (r, s, t) with |t/r|, |t/s| > N + 1 (N = \mathcal{L}(K)); then occurrences of \hat{k} in T_{a, b} are isolated, so ≥ α(K, v) straight segments lie in the \hat{k}-direction, and similarly for \hat{i}, \hat{j} (p. 17).
- **Theorem 19 (p. 19, proved here).** If K is a knot and there exists a vector v such that α(K, v) ≤ 3, then K is the unknot.
  Proof idea: By Theorem 7, c(K, \hat{k}) = A^− B C, allowing a 3D lift where z increases monotonically from A^− through B and decreases monotonically through C back to A^− (pp. 19–20).
- **Corollary 20 (p. 20, proved here).** For any knot type \mathcal{K} [nontrivial], \mathcal{L}(\mathcal{K}) ≥ 12.
- **Theorem 21 (p. 21, proved here).** The minimal curvature of a lattice trefoil is 6π (i.e. \mathcal{L}(3_1) = 12).
- **Theorem 22 (p. 22, proved by anonymous referee).** Let the bridge number of a given knot type K be b(K). Then \mathcal{L}(K) ≥ 6 b(K).
  Proof idea: Crookedness equals b(K), giving ≥ b(K) local maxima (hence ≥ 2b(K) segments) in each of the x-, y-, and z-directions (p. 22).
- **Theorem 23 (p. 22, proved here).** \mathcal{L}(9_{47}) = 9π (i.e. 18 right angles, matching 6 b(9_{47}) = 18 via Fig. 5).
- **Lemma 24 (p. 23, proved here).** \mathcal{L}(K) is subadditive with respect to the connected sum of knots: \mathcal{L}(K_1 # K_2) ≤ \mathcal{L}(K_1) + \mathcal{L}(K_2).
- **Theorem 25 (p. 24, proved here).** Let \mathcal{K} be any lattice knot type. There exists a number ν_{\mathcal{K}} such that lim_{n→∞} \mathcal{L}(\mathcal{K}^n)/n = ν_{\mathcal{K}}. Moreover, ν_{\mathcal{K}} ≥ 4 if \mathcal{K} is not the unknot, ν_∅ = 0, and for any lattice knot of type \mathcal{K}, \mathcal{L}(\mathcal{K}^n) ≥ n ν_{\mathcal{K}}.

## Key equations and quantitative claims outside numbered statements
- p. 13 (Example 4): Alternating family with n = k^2 and σ(i) = (i + k) mod n^2 has α(c) ≤ 3k − 1, so α(c)/n → 0 as n → ∞.
- p. 19 (Examples 8, 9): For 10_{58} and 10_{123}, Theorem 16 gives α(c) ≥ 5, estimating minimal lattice curvature ≈ 15 right angles.
- p. 21: Direct 16-segment realization of 5_1: {3\hat{i}, 2\hat{j}, 2\hat{k}, −4\hat{i}, −\hat{j}, 2\hat{k}, 2\hat{i}, −5\hat{k}, −2\hat{j}, \hat{i}, 2\hat{k}, 4\hat{j}, −2\hat{i}, 2\hat{k}, −3\hat{j}, −3\hat{k}}.
- p. 22: Crossing-number lower bound: a lattice knot with \mathcal{L}(K) straight segments has at most \mathcal{L}(K)(\mathcal{L}(K) − 3)/2 crossings in any regular projection, so for crossing number C, \mathcal{L}(K) ≥ (3 + √(9 + 8C))/2.
- p. 24: Quoted from Adams et al. [18] and C. Lamm: \mathcal{L}(\mathcal{K}_1 # \mathcal{K}_2) ≤ \mathcal{L}(\mathcal{K}_1) + \mathcal{L}(\mathcal{K}_2) − 3. Properties of ν_{\mathcal{K}}: (1) ν_{\mathcal{K}} = 0 iff \mathcal{K} = ∅; (2) ν_{\mathcal{K}^n} = n ν_{\mathcal{K}}; (3) ν_{\mathcal{K}_1 # \mathcal{K}_2} ≤ ν_{\mathcal{K}_1} + ν_{\mathcal{K}_2}; (4) ν_{\mathcal{K}_1^n # \mathcal{K}_2} ≥ n A_{\mathcal{K}_1} for nontrivial \mathcal{K}_1.
- p. 25: Construction of C. Lamm [19] (Fig. 7): \mathcal{L}(3_1^n) ≤ 6n + 6, so 4 ≤ ν_{3_1} ≤ 6 (in units of π/2, i.e., 2π ≤ ν_{3_1} ≤ 3π).

## Methods / algorithms
Simulated annealing with BFACF Markov Chain Monte Carlo [14, 15, 5] (p. 22):
1. Search over lattice polygons of fixed knot type, minimizing curvature (number of right angles) while minimizing length.
2. Most minimal-curvature conformations occurred at minimal edge number M(K), except those marked with \* in Table 2.

## Tables
- **Table 1 (p. 18)** — *Sequences of Standard Projections and Estimated Lattice Curvatures*

| Knot | Sequence | Est. | UB |
| --- | --- | --- | --- |
| 3_1 | a_3 | 12 | 12 |
| 4_1 | b_{2,2} | 12 | 14 |
| 5_1 | a_5 | 15 | 16 |
| 5_2 | a_{2,3} | 12 | 17 |
| 6_1 | b_{2,4} | 18 | 19 |
| 6_2 | (−4,1,−5,2,−1,3,−6,4,−2,5,−3,6) | 12 | 18 |
| 6_3 | (−4,1,−3,2,−6,3,−5,4,−1,5,−2,6) | 12 | 18 |
| 7_1 | a_7 | 21 | 22 |
| 7_2 | a_{2,5} | 15 | 21 |
| 7_3 | a_{4,3} | 21 | 22 |
| 7_4 | (−3,1,−5,2,−6,3,−7,4,−2,5,−1,6,−4,7) | 12 | 20 |
| 7_5 | (−5,1,−6,2,−4,3,−7,4,−2,5,−1,6,−3,7) | 15 | 23 |
| 7_6 | (−6,1,−4,2,−7,3,−5,4,−2,5,−1,6,−3,7) | 12 | 20 |
| 7_7 | (−4,1,−6,2,−7,3,−1,4,−3,5,−2,6,−5,7) | 12 | 19 |
| 8_1 | b_{2,6} | 24 | 24 |
| 8_2 | (−5,1,−6,2,−7,3,−8,4,−3,5,−1,6,−2,7,−4,8) | 15 | 22 |
| 9_1 | a_9 | 27 | 27 |
| 9_2 | a_{2,7} | 21 | 26 |
| 10_1 | b_{2,8} | 30 | 29 |
| 10_2 | (−6,1,−7,2,−8,3,−9,4,−10,5,−4,6,−1,7,−2,8,−3,9,−5,10) | 21 | 26 |
| 11_1 | a_{11} | 33 | 32 |
| 11_2 | a_{2,9} | 27 | 31 |
| 12_1 | b_{2,10} | 36 | 33 |
| 12_2 | (−7,1,−8,2,−9,3,−10,4,−11,5,−12,6,−5,7,−1,8,−2,9,−3,10,−4,11,−6,12) | 27 | 32 |

- **Table 2 (p. 21)** — *Curvatures of Lattice Knots by Simulated Annealing* (\* = minimal curvature conformation found not at minimal length)

| Curvature | Knots |
| --- | --- |
| 12 | 3_1 |
| 14 | 4_1 |
| 16 | 5_1 |
| 17 | 5_2 |
| 18 | 6_2, 6_3, 9_{47} |
| 19 | 6_1, 7_7, 8_{20} |
| 20 | 7_4, 7_6, 8_{18}, 8_{19}, 8_{21} |
| 21 | 7_2, 8_8, 8_{13}, 8_{17}, 9_{42} |
| 22 | 7_1, 7_3, 8_2, 8_5^\*, 8_7^\*, 8_9, 8_{11}, 10_{161}^\* |
| 23 | 7_5^\*, 8_4, 8_6, 8_{10}, 8_{14}, 8_{16} |
| 24 | 8_1^\*, 8_3, 8_{12}^\*, 8_{15} |
| 26 | 9_2, 10_2^\* |
| 27 | 9_1 |
| 29 | 10_1 |
| 31 | 11_2 |
| 32 | 11_1, 12_2 |
| 33 | 12_1 |

## Figures
- **Figure 1 (p. 2)** — "This lattice trefoil has 24 edges and minimal curvature." *What it shows:* 3D cubic-lattice trefoil with 24 edges and 12 right-angle corners (curvature 6π).
- **Figure 2 (p. 4)** — "An element of C_3 with the semiregular weight δ_2 (left) and regular weight ∑_{l=1}^3 δ_l (right)." *What it shows:* Two 6-vertex cycle graphs labeled −1, −3, 1, 2, −2, 3 with edge weights.
- **Figure 3 (p. 16)** — "The (+)-trefoil (left) and the (−)-trefoil can both be described by the same sequence. …" *What it shows:* Oriented (+)- and (−)-trefoil diagrams with crossings labeled 1, 2, 3 and starting bullet.
- **Figure 4 (p. 20)** — "A 2-bridge projection of a lattice figure eight knot in the xy-plane. …" *What it shows:* Orthogonal 2D lattice projection of 4_1 with 18 right angles (starting arrow and bullet marked).
- **Figure 5 (p. 23)** — "The knot 9_{47} in its minimal lattice curvature conformation." *What it shows:* 3D cubic-lattice projection of 9_{47} with 18 right angles (curvature 9π).
- **Figure 6 (p. 24)** — "If we delete the top and bottom edges, and join the two knots along the dotted lines, then the total number of line segments in the two knots remains unchanged. …" *What it shows:* Local concatenation of top segment t and bottom segment b via two parallel x-segments.
- **Figure 7 (p. 25)** — "There is a total of six right angles in this conformation. …" *What it shows:* 6-corner building block S(N, M) between vectors A = (−N, 0, M) and B = (−N+1, 0, M+1) used to construct 3_1^M with 6M + 6 right angles.

## Stated limitations, open problems, future work
- p. 17: Theorem 18 cannot be applied directly to lattice knots without knowing which regular projection realizes minimal curvature.
- p. 22: "The non-alternating knots also have anomolously low measured lattice curvature; is it possible that knots with arbitrary high crossing number will have curvature below some given cut-off?"
- p. 26: "In particular, a lower bound on the minimal curvature is needed, and this can only be achieved by considering, in some sense, the entanglement complexity [o]f the knot, and substructures in it which will give rise to curvature".

## References worth following
- [1] J. W. Milnor, On the Total Curvature of Knots, Ann. Math. (2) 52 (1950) 248–257.
- [3] Y. Diao, Minimal Knotted Polygons on the Cubic Lattice, J. Knot Theory Ramifications 2 (1993) 413–425.
- [5] E. J. Janse van Rensburg, S. D. Promislow, Minimal Knots in the Cubic Lattice, J. Knot Theory Ramifications 4 (1995) 115–130.
- [18] C. C. Adams et al., Stick Numbers and Composition of Knots and Links, J. Knot Theory Ramifications 6 (1997) 149–161.

## Extraction notes
- All 28 pages viewed and verified against page images.
- ⚠ Internal discrepancies preserved as printed: p. 19 states twist knots 5_2, 7_2, 9_2 give estimates 9, 15, 21 from Lemma 15, whereas Table 1 (p. 18) gives 12, 15, 21; p. 22 states simulated annealing gave 17 for 5_1, whereas Table 2 (p. 21) lists 5_1 at curvature 16; p. 24 prints unresolved `[refLamm]` and writes `\mathcal{L}(K^n) ≥ 4` at the end of Theorem 25's proof (meaning `ν_K ≥ 4`); Theorem 13 (p. 11) prints `∑_{i=1}^k n_k`.
- Tables 1 and 2 verified cell by cell against pp. 18 and 21.
- No figures rendered (no renderer available in sandbox).
