# IPSSVAS17 — Bounds for minimum step number of knots confined to tubes in the simple cubic lattice
- **Authors:** Kai Ishihara (Yamaguchi University), Maxime Pouokam (UC Davis), Atsumi Suzuki (Saitama University), Robert Scharein (Hypnagogic Software, Vancouver), Mariel Vazquez (UC Davis), Javier Arsuaga (UC Davis), Koya Shimokawa (Saitama University)
- **Venue / year / identifiers:** J. Phys. A: Math. Theor. 50 (2017) 215601 (28pp) (Received 8 January 2017; revised 19 March 2017; accepted 30 March 2017; published 5 May 2017). doi:10.1088/1751-8121/aa6a4f.
- **File:** papers/ishihara2017.pdf   **Pages:** 29 (p. 1 is IOPscience download cover; journal pp. 1–28 = PDF pp. 2–29)
- **Text layer:** ok

## Abstract
Knots are ubiquitous in nature and their analysis has important implications in a wide variety of fields including fluid dynamics, material science and molecular and structural biology. In many systems particles are found in crowded environments hence it is natural to rigorously characterize the properties of knots in confined volumes. In this work we combine analytical and numerical work on the simple cubic lattice to determine the minimal number of lattice steps, minimum step number, needed to make a knot inside a tubular region. Our complementary approaches help us establish a detailed enumeration of minimal knot lengths and/or conformations of knots in tubular regions. Analytical results characterize the types of knots and links that can be embedded in a tubular regions and determines the minimum number of steps required to construct all 2-bridge knots and links up to ten crossings in the (2 × 1)-tube. Simulation results, on the other hand, estimate the minimum step number and provide exact trajectories of all knot types up to eight crossings for wider tubular regions. These findings not only determine what knots and links can be built in a highly confined volume but also provide further evidence that the minimum step number required to realize a knot type increases with confining volume.

## Notation and conventions
- **(m × n)-tube:** R × [0, m] × [0, n] ⊂ R^3 for positive integers m, n (p. 3). **M = (m + 1)(n + 1):** total number of lattice vertices on a plane x = c in the (m × n)-tube (p. 5).
- **ℓ_{m×n}(\mathcal{K}) (Definition 1, pp. 3–4):** minimum step number of a knot or link type \mathcal{K} in the (m × n)-tube.
- **Width (or span):** difference between maximum and minimum x-coordinates of vertices of a polygon (p. 4). **Equivalent in (m × n)-tube:** superimposable by rigid motions (translations, rotations, reflections) (p. 4).
- **Trunk (Definition 2, p. 4, after Ozawa [36]):** for h(x, y, z) = x, trunk(\mathcal{K}) = min_{K ∈ \mathcal{K}} max_{t ∈ R} |h^{-1}(t) ∩ K|; in general trunk(\mathcal{K}) ≤ 2 br(\mathcal{K}) where br(\mathcal{K}) is bridge number.
- **n-string braid:** generators σ_i (right-hand half-twist) and σ_i^{-1} (left-hand half-twist) between ith and (i+1)th strings (p. 4).
- **(m × n)-tube reducible / irreducible (Definition 3, p. 5):** reducible if step number can be reduced using only BFACF type 0 and type −2 moves within the (m × n)-tube; otherwise irreducible.
- **Shifted diagram (Definition 4, p. 8):** regular projection π'(x, y, z) = (x + εz, y + εz) (ε > 0 small) of L ⊂ R × [0, 2] × [0, 1].
- **Conway's normal form C(a_1, b_1, …, b_{n−1}, a_n):** 4-plat diagram whose top (4th) strand is straight (no σ_3); C(a) represents the (2, a)-torus knot/link (p. 9).
- **ε(a), δ(s_1, a, s_2):** ε(a) = 0 if a is even, 1 if a is odd; δ(s_1, a, s_2) = 1 if (s_1, a, s_2) = ±(1, −1, 1) (also written ±(−, 1, −) ⚠ on p. 12), else 0 (pp. 10, 12).
- **D_{k_1 … k_i}(σ):** shifted diagram of middle part M_i = L ∩ ([j, i+j] × [0, 2] × [0, 1]) representing braid σ using patterns k_1, …, k_i from Fig. 16 (p. 15).

## Numbered statements
- **Theorem 1 (p. 5, proved here).** A knot or link type \mathcal{K} can be confined to the (m × n)-tube if and only if trunk(\mathcal{K}) < (m + 1)(n + 1).
  Proof idea: If L lies in the (m × n)-tube and |h^{-1}(t) ∩ L| = M, an x-edge connecting two occupied strands allows a −2 move unless trivial, so trunk(\mathcal{K}) < M. Conversely, if trunk(\mathcal{K}) < M, realize an extended braid presentation with even number of generators using Lemmas 1 and 2 (pp. 7–8).
- **Corollary 1 (p. 5, proved here).** For any given integers m and n, there are infinitely many knots and links that cannot be confined to the (m × n)-tube.
  Proof idea: Consider torus links T(p, q) with p, q ≥ (m+1)(n+1)/2, since trunk(T(p, q)) = 2 min{p, q}.
- **Corollary 2 (p. 5, proved here).** A knot or link type \mathcal{K} can be confined in the (2 × 1)-tube if and only if \mathcal{K} is a trivial knot or link, a 2-bridge knot or link, or connected sum or split sum of 2-bridge knots and links.
- **Lemma 1 (p. 6, proved here).** Any k-braid with k ≤ M − 2 can be constructed in the (m × n)-tube.
  Proof idea: Arrange M − 2 strings in zigzag order leaving 2 empty vertices ∅_1, ∅_2, build σ_{2n−1}, and conjugate any σ_i to σ_{2n−1} via 15-puzzle-like rotations τ along a cylinder A = [0, ℓ] × c (p. 6, Figs. 2–3).
- **Lemma 2 (p. 6, proved here).** Suppose M is odd and 2 ≤ m, n. Any (M − 1)-braid corresponding to a word with even number of generators can be constructed in the (m × n)-tube.
  Proof idea: Leave 1 empty vertex ∅ and construct generators σ_i^2 and σ_i σ_{i+1} for even permutations by 15-puzzle rotations (p. 6, Fig. 4).
- **Theorem 2 (p. 10, proved here).**
  (1) For each a ∈ Z − {0}, there exists a set of lattice polygons L = L(a) such that L represents the link of Conway's normal form C(a) and
  width(L) = 2|a| + ε(a) − 1,  step(L) = 12|a| + 4ε(a) − 4.
  (2) For each Conway's normal form C(a_1, b_1, a_2, b_2, …, a_n) with n ≥ 2, a_i ≠ 0, b_i ≠ 0, (a_1, sgn(b_1)) ≠ ±(1, −1) and (a_n, sgn(b_{n−1})) ≠ ±(1, −1), there exists a set of lattice polygons L = L(a_1, b_1, a_2, b_2, …, a_n) representing C(a_1, b_1, …, a_n) with
  width(L) = 2 ∑_{i=1}^n |a_i| + 3 ∑_{i=1}^{n−1} |b_i| + ∑_{i=1}^{n−1} (sgn(a_i b_i) + sgn(b_i a_{i+1})) − ε(a_1) + ∑_{i=2}^{n−1} ε(a_i) − ε(a_n) − 2n + 3,
  step(L) = 12 ∑_{i=1}^n |a_i| + 18 ∑_{i=1}^{n−1} |b_i| + 6 ∑_{i=1}^{n−1} (sgn(a_i b_i) + sgn(b_i a_{i+1})) + 4(−ε(a_1) + ∑_{i=2}^{n−1} ε(a_i) − ε(a_n)) + 2 ∑_{i=2}^{n−1} δ(sgn(b_{i−1}), a_i, sgn(b_i)) − 12n + 16.
  Proof idea: Concatenate explicit (2 × 1)-tube building blocks A_{k_i} and B_{k_i k_{i+1}} (Figs. 10–15) (pp. 11–14).
- **Theorem 3 (p. 14, proved here).** For any non-trivial 2-bridge knot or link \mathcal{K}, there exists a sequence (a_1, b_1, …, b_{n−1}, a_n) of non zero integers such that C(a_1, b_1, …, b_{n−1}, a_n) represents \mathcal{K} and
  ℓ_{2×1}(\mathcal{K}) = 12 a_1 + 4ε(a_1) − 4 ⚠ [printed `a_1` without absolute value] if n = 1 i.e. \mathcal{K} = C(a_1),
  otherwise ℓ_{2×1}(\mathcal{K}) = 12 ∑_{i=1}^n |a_i| + 18 ∑_{i=1}^{n−1} |b_i| + 6 ∑_{i=1}^{n−1} (sgn(a_i b_i) + sgn(b_i a_{i+1})) + 4(−ε(a_1) + ∑_{i=2}^{n−1} ε(a_i) − ε(a_n)) − 12n + 16.
  Proof idea: Use Lemma 4 to eliminate forbidden patterns and pattern 5 from any minimal-step shifted diagram, putting it in Conway form L(a_1, …, a_n), then eliminate δ = 1 configurations which are non-minimal (p. 18).
- **Lemma 3 (p. 16, quoted from Suzuki et al. [50]).** Classification of all allowed consecutive pattern pairs D_{ij} in a (2 × 1)-tube irreducible polygon (cases (1)–(7) by x-step counts a, b ∈ {0, 2, 4}) and their corresponding 4-braid words.
- **Lemma 4 (p. 16, proved here).** Let D be the shifted diagram of a polygon L with minimum step number. Then D does not contain any of D_{46}(σ_1^{-1} σ_3), D_{64}(σ_1 σ_3^{-1}), D_{46}(1) and D_{64}(1). Moreover, we can change D by 0-moves so that D does not contain the pattern 5 in figure 16.
- **Corollary 3 (p. 18, proved here).** The minimum step number of a 2-bridge knot or link in the (2 × 1)-tube with crossing number c is at most 17c − 10.
  Proof idea: Write K as alternating Conway form with ∑|a_i| + ∑|b_i| = c and ∑|b_i| ≤ c/2 − 1, 2n ≤ c, and substitute into Theorem 2/3 (pp. 18–19).
- **Proposition 1 (p. 19, proved here).** Let c be the crossing number of a 2-bridge knot or link C(a_1, b_1, …, b_{n−1}, a_n), where n ≥ 2. Let L = L(a_1, b_1, …, b_{n−1}, a_n) and \hat{c} := ∑_{i=1}^n |a_i| + ∑_{i=1}^{n−1} |b_i| + ∑_{i=1}^{n−1} (sgn(a_i b_i) + sgn(b_i a_{i+1}) − 2)/2. Then \hat{c} ≥ c, and so step(L) ≥ 12c + 6 ∑_{i=1}^{n−1} |b_i| + 4(−ε(a_1) + ∑_{i=2}^{n−1} ε(a_i) − ε(a_n) + 1) ≥ 12c + 2.
- **Theorem 4 (pp. 20–21, proved here).**
  (1) For non zero integer a, ℓ_{2×1}(T_{2, a}) = 12|a| + 4ε(a) − 4 (realized by L(a)).
  (2) For a positive integer c with c ≥ 4, ℓ_{2×1}(Tw(c)) = 12c + 2 (realized by L(±(c−2), ±1, ±1) for c odd, L(±(c−1), ∓1, ∓1) for c even).

## Key equations and quantitative claims outside numbered statements
- p. 3: Quoted unconfined MSNs: ℓ(3_1) = 24 [14], ℓ(4_1) = 30 [57]; slab MSNs: ℓ_1(3_1) = 26, ℓ_2(3_1) = 24 [18].
- pp. 21–22 (Method I & II bounds): Any L(a_1, …, a_n) with step(L) ≤ S has n ≤ (S+10)/18, |a_i| ≤ (S − 18n + 22)/12, |b_i| ≤ (S − 18n + 28)/18. Exactly 2_{1}^2, 4_{1}^2, 6_{1}^2, 8_{1}^2 satisfy ℓ_{2×1} = 12c − 4; 3_1, 5_1, 7_1, 9_1 satisfy ℓ_{2×1} = 12c; and ℓ_{2×1}(K) = 12c + 2 iff K = C(2a_1−1, 1, 2a_2−1) or C(2a_1+1, −1, 2a_2+1).
- p. 22: Infinitely many ergodicity classes exist for each knot type in any (i × 1)-tube (i ≥ 2), by the same argument as the 1-slab [18].
- p. 23: BFACF parameters: z ∈ [0, z_c = 0.2134], p(0) = (1+z^2)/(2(1+3z^2)), p(2) = z^2/(1+3z^2), p(−2) = 1/(1+3z^2). Initial randomization at z = 0.208, then z ~ U(0.004, 0.21).
- pp. 23–26 (numerical): (5 × 1)-tube MSNs match 1-slab MSNs; confinement effects appear at (4 × 1) (5_1: 38 → 40; 7_1: 50 → 52). For (i × 2)-tubes, (4 × 2) matches 2-slab (except 8_{16}: 56 → 58, 8_{18}: 60 → 62 in Table 3); effects appear at (3 × 2). 3-bridge knots 8_5, 8_{10}, 8_{15}–8_{21} cannot fit in (2 × 1) (NA in Table 2).
- p. 27: Quoted from [50]: prime minimal-step polygons in (2 × 1)-tube with width w ≥ 3 satisfy 5w + 5 ≤ ℓ_{2×1}(\mathcal{K}) ≤ 6w + 2. Most knots ≤ 10 crossings satisfy 6w + 2 or 6w, giving 0 compressibility (unique box volume V_b = 2w): e.g. 3_1 (w = 6, 36 steps), 4_1 (w = 8, 50 steps), 5_1 (w = 10, 60 steps), 5_2 (w = 10, 62 steps). Minimal 3_1 fits in 2×2×4 in (2×2)-tube and 3×1×3 in (3×1)-tube (0 compressibility).

## Methods / algorithms
**Analytical enumeration in (2 × 1)-tube (§3.1.1–3.1.2, pp. 21–22):**
- **Method I:** Fix step bound S, enumerate all Conway sequences (a_1, …, a_n) within n ≤ (S+10)/18, |a_i| ≤ (S−18n+22)/12, |b_i| ≤ (S−18n+28)/18.
- **Method II:** Enumerate Conway sequences in increasing order of excess e = step(L) − 12c ∈ {6, 8, 12, 14, 16, 18, 20, 22, 24} to populate Table 1.

**Numerical simulated annealing in KnotPlot (§4, pp. 22–23):**
1. Embed a conformation of knot K from [42] into a wedge-shaped cavity of ((j−1)×m)-tube, ((j−2)×m)-tube, …, (n×m)-tube.
2. Randomize for several million BFACF iterations at z = 0.208 (or near z_c = 0.2134 for bold entries in Table 2), opportunistically advancing an impenetrable wall at x > x_m every 0.2–1.0 s to pack into the target tube.
3. Run BFACF with z ~ U(0.004, 0.21) to minimize step number.

## Tables
- **Table 1 (p. 21)** — *The minimum step number of knots with up to 10 crossings and links with up to 9 crossings in the (2 × 1)-tube.*

| \mathcal{K} | ℓ_{2×1}(\mathcal{K}) |
| --- | --- |
| 2_{1}^2 | 20 |
| 3_1 | 36 |
| 4_{1}^2 | 44 |
| 4_1 | 50 |
| 5_1 | 60 |
| 5_2 | 62 |
| 5_{1}^2, 6_{1}^2 | 68 |
| 6_1 | 74 |
| 6_2 | 78 |
| 6_{2}^2, 6_{3}^2 | 80 |
| 6_3, 7_1 | 84 |
| 7_2, 7_4 | 86 |
| 7_3 | 90 |
| 7_{1}^2, 7_{2}^2, 7_{3}^2, 7_{3}^2 ⚠, 8_{1}^2 | 92 |
| 7_5, 7_6 | 96 |
| 7_7, 8_1, 8_3 | 98 |
| 8_2, 8_4 | 102 |
| 8_{2}^2, 8_{3}^2, 8_{4}^2, 8_{5}^2, 8_{6}^2 | 104 |
| 8_6, 8_7, 8_8, 8_9, 9_1 | 108 |
| 8_{11}, 8_{12}, 8_{13}, 8_{14}, 9_2, 9_5 | 110 |
| 8_{7}^2 | 112 |
| 9_3, 9_4 | 114 |
| 8_{8}^2, 9_{1}^2, 9_{2}^2, 9_{3}^2, 9_{8}^2, 9_{10}^2 | 116 |
| 9_{4}^2 | 118 |
| 9_6, 9_7, 9_8, 9_9, 9_{11}, 9_{20}, 9_{9}^2 | 120 |
| 9_{10}, 9_{12}, 9_{13}, 9_{14}, 9_{15}, 9_{18}, 9_{19}, 9_{21}, 9_{23}, 10_1, 10_3 | 122 |
| 9_{6}^2 | 124 |
| 9_{17}, 9_{26}, 9_{27}, 10_2, 10_4 | 126 |
| 9_7, 9_{11}, 10_{12} ⚠ | 128 |
| 9_{31}, 10_5, 10_6, 10_9, 10_{12}, 10_{15}, 10_{17} | 132 |
| 10_{20}, 10_{22}, 10_{34} | 132 |
| 10_7, 10_{10}, 10_{11}, 10_{13}, 10_{16}, 10_{18}, 10_{24}, 10_{28}, 10_{30}, 10_{31}, 10_{33} | 134 |
| 10_{35}, 10_{36}, 10_{37}, 10_{38} | 134 |
| 10_{19} | 136 |
| 10_{14}, 10_{21}, 10_{23}, 10_{25}, 10_{26}, 10_{29}, 10_{32}, 10_{39}, 10_{41} | 138 |
| 10_{27}, 10_{40}, 10_{42}, 10_{43}, 10_{44} | 144 |
| 10_{45} | 146 |

- **Table 2 (p. 24)** — *Numerical data in the 1-slab as well as the minimum step numbers for knots in the (i × 1)-tube, i = 2, 3, 4, 5. Data is provided for all prime knots with up to eight crossings.* (Bold = z shifted near z_c; parentheses = analytical value from Table 1.)

| Knot | 1-slab | 2 × 1 | 3 × 1 | 4 × 1 | 5 × 1 |
| --- | --- | --- | --- | --- | --- |
| 0_1 | 4 | 4 | 4 | 4 | 4 |
| 3_1 | 26 | 36 | 26 | 26 | 26 |
| 4_1 | 36 | 50 | 36 | 36 | 36 |
| 5_1 | 38 | 60 | 42 | 40 | 38 |
| 5_2 | 42 | 62 | 42 | 42 | 42 |
| 6_1 | 48 | 74 | 48 | 48 | 48 |
| 6_2 | 48 | 78 | 50 | 48 | 48 |
| 6_3 | 50 | 84 | 56 | 50 | 50 |
| 7_1 | 50 | 84 | 58 | 52 | 50 |
| 7_2 | 54 | **86** | 62 | 54 | 54 |
| 7_3 | 54 | 90 | 60 | 54 | 54 |
| 7_4 | 54 | **94(86)** | 56 | 54 | 54 |
| 7_5 | 56 | 96 | 58 | 56 | 56 |
| 7_6 | 56 | **100(96)** | 62 | 56 | 56 |
| 7_7 | 58 | **102(98)** | 64 | 62 | 58 |
| 8_1 | 60 | **102(98)** | 68 | 64 | 60 |
| 8_2 | 60 | 102 | 70 | 62 | 60 |
| 8_3 | 60 | **98** | 68 | 60 | 60 |
| 8_4 | 60 | **110(102)** | 66 | 62 | 60 |
| 8_5 | 60 | NA | 72 | 66 | 60 |
| 8_6 | 62 | **112(108)** | 72 | 64 | 62 |
| 8_7 | 62 | **108** | 74 | 64 | 62 |
| 8_8 | 62 | **108** | 66 | 66 | 62 |
| 8_9 | 62 | **116(108)** | 66 | 62 | 62 |
| 8_{10} | 62 | NA | 78 | 74 | 62 |
| 8_{11} | 62 | **116(110)** | 72 | 66 | 62 |
| 8_{12} | 64 | **122(110)** | 70 | 70 | 64 |
| 8_{13} | 62 | **112(110)** | 70 | 64 | 64 |
| 8_{14} | 64 | **114(110)** | 74 | 70 | 64 |
| 8_{15} | 62 | NA | 80 | 72 | 62 |
| 8_{16} | 66 | NA | 100 | 76 | 66 |
| 8_{17} | 68 | NA | 90 | 78 | 68 |
| 8_{18} | 72 | NA | 128 | 88 | 72 |
| 8_{19} | 48 | NA | 62 | 52 | 48 |
| 8_{20} | 52 | NA | 72 | 54 | 52 |
| 8_{21} | 54 | NA | 78 | 60 | 54 |

- **Table 3 (p. 25)** — *Numerical data in the 2-slab as well as the minimum step numbers for knots in the (i × 2)-tube, i = 2, 3, 4. Data is provided for all prime knots with up to eight crossings.*

| Knot | 2-slab | 2 × 2 | 3 × 2 | 4 × 2 |
| --- | --- | --- | --- | --- |
| 0_1 | 4 | 4 | 4 | 4 |
| 3_1 | 24 | 24 | 24 | 24 |
| 4_1 | 32 | 32 | 32 | 32 |
| 5_1 | 34 | 38 | 34 | 34 |
| 5_2 | 36 | 40 | 36 | 36 |
| 6_1 | 42 | 46 | 42 | 42 |
| 6_2 | 42 | 46 | 44 | 42 |
| 6_3 | 44 | 48 | 44 | 44 |
| 7_1 | 44 | 52 | 46 | 44 |
| 7_2 | 48 | 52 | 48 | 48 |
| 7_3 | 48 | 54 | 48 | 48 |
| 7_4 | 46 | 54 | 46 | 46 |
| 7_5 | 48 | 54 | 48 | 48 |
| 7_6 | 48 | 54 | 48 | 48 |
| 7_7 | 50 | 56 | 52 | 50 |
| 8_1 | 52 | 60 | 52 | 52 |
| 8_2 | 54 | 60 | 54 | 54 |
| 8_3 | 52 | 60 | 52 | 52 |
| 8_4 | 52 | 60 | 52 | 52 |
| 8_5 | 56 | 64 | 56 | 56 |
| 8_6 | 52 | 62 | 52 | 52 |
| 8_7 | 54 | 60 | 56 | 54 |
| 8_8 | 54 | 60 | 56 | 54 |
| 8_9 | 54 | 62 | 56 | 54 |
| 8_{10} | 56 | 64 | 58 | 56 |
| 8_{11} | 54 | 62 | 56 | 54 |
| 8_{12} | 56 | 62 | 58 | 56 |
| 8_{13} | 54 | 62 | 54 | 54 |
| 8_{14} | 54 | 62 | 54 | 54 |
| 8_{15} | 56 | 66 | 58 | 56 |
| 8_{16} | 56 | 66 | 62 | 58 |
| 8_{17} | 58 | 68 | 58 | 58 |
| 8_{18} | 60 | 78 | 62 | 62 |
| 8_{19} | 44 | 50 | 44 | 44 |
| 8_{20} | 46 | 50 | 46 | 46 |
| 8_{21} | 48 | 50 | 48 | 48 |

## Figures
- **Figure 1 (p. 4)** — "The 4-string braid on the left is represented by σ_1^2 σ_3^{-1} σ_2^3 σ_1^2." *What it shows:* A 4-string braid diagram alongside definitions of generators σ_i and σ_i^{-1}.
- **Figure 2 (p. 5)** — "The left figure is σ_5 and the right figure is τ in the (3 × 3)-tube. …" *What it shows:* 3D lattice realizations in the (3 × 3)-tube of generator σ_5 and conjugation rotation τ.
- **Figure 3 (p. 5)** — "Illustration of σ_3^2 in the (2 × 2)-tube moving the vertices as determined by the motion of the squares in the 8-puzzle game." *What it shows:* 3D lattice realization of σ_3^2 in the (2 × 2)-tube with 8 cross-sectional 3×3 grids below showing the 8-puzzle permutations.
- **Figure 4 (p. 7)** — "The construction of σ_4 σ_5 in the (2 × 2)-tube." *What it shows:* 3D lattice realization of σ_4 σ_5 in the (2 × 2)-tube.
- **Figure 5 (p. 7)** — "Example of a braid with an odd number of generators (top) and transformations to complete to an even number of generators (bottom)." *What it shows:* Four-section extended braid diagram showing crossing shifts and R-II insertion to make generator counts even in each section.
- **Figure 6 (p. 8)** — "A polygon of the figure eight knot (4_1) with 50 steps and its shifted diagram." *What it shows:* 3D 50-step lattice 4_1 in the (2 × 1)-tube and its 2D shifted diagram below.
- **Figure 7 (p. 8)** — "Transformation of a shifted diagram into a braid." *What it shows:* End-cap replacements converting a shifted diagram into a 4-plat.
- **Figure 8 (p. 9)** — "Equivalence of knots in 4-plat form. A rational tangle is preserved after a flype." *What it shows:* 4-plat with rational tangle B_1 and flype equivalence swapping σ_1 and σ_3.
- **Figure 9 (p. 9)** — "Conway's normal form. Left: Conway's normal form for the 6_3^2. …" *What it shows:* C(2, −3, −2) and general odd/even-length Conway normal forms.
- **Figure 10 (p. 10)** — "Width and length of a (2, a)-torus knot or link." *What it shows:* Lattice realizations L(a) in (2 × 1)-tube and shifted diagrams for even a (width 2a−1, 12a−4 steps) and odd a (width 2a, 12a steps).
- **Figure 11 (p. 11)** — "Width and length for conformations of the type A_1(a, ±)." *What it shows:* Four lattice blocks A_1(a, +) and A_1(a, −) for odd/even a with widths and step counts.
- **Figure 12 (p. 12)** — "Width and length for conformations of the type B_{k_i k_{i+1}}(b_i) corresponding to σ_2^{-b_i}." *What it shows:* Lattice block B_{13}(b) (width 3b−1, 18b−8 steps) and its shifted diagram.
- **Figure 13 (p. 13)** — "Width and length for conformations of the type A_1(+, a, ±)." *What it shows:* Four lattice blocks for A_1(+, a, +) and A_1(+, a, −) (odd/even a).
- **Figure 14 (p. 14)** — "Width and length for conformations of the form A_1(−, a, ±)." *What it shows:* Four lattice blocks for A_1(−, a, +) and A_1(−, a, −) (odd/even a, including a=1 special case).
- **Figure 15 (p. 15)** — "Width and length for conformations of the form A_1(±, a)." *What it shows:* Four lattice blocks for A_1(+, a) and A_1(−, a) (odd/even a).
- **Figure 16 (p. 15)** — "Thirteen patterns of projections of x-steps in a (1 × 2 × 1)-box onto the xy-plane." *What it shows:* Patterns (∅) and (0)–(11) showing x-step multiplicities (1 or 2) on the three y-levels 0, 1, 2.
- **Figure 17 (p. 17)** — "The shifted diagrams of D_{k_1 k_2}(σ)'s with σ ∈ {σ_1, σ_2, σ_3 σ_2, σ_1^{-1} σ_3, 1}." *What it shows:* 13 local shifted-diagram tiles corresponding to the listed braid words.
- **Figure 18 (p. 17)** — "Replacements which keep the link type." *What it shows:* Three shifted-diagram reductions eliminating pattern 5 while reducing step count by 8 or 12.
- **Figure 19 (p. 18)** — "Reduction of the cases by 0-moves." *What it shows:* Three 0-move equivalences reducing other pattern-5 occurrences to the cases in Fig. 18.
- **Figure 20 (p. 23)** — "The figures illustrate Type 0, 2 and −2 moves from the BFACF algorithm. …" *What it shows:* Local square moves for BFACF type 0, +2, and −2.
- **Figure 21 (p. 26)** — "Relationship between the minimum step number and the crossing number for the (2 × 1) and the (2 × 2)-tube." *What it shows:* Two scatter plots of MSN vs crossing number (3 to 8): left (2×1) with theoretical upper/lower bounds 17c−10 and 12c+2 (dashed lines); right (2×2) showing roughly linear growth (except lower non-alternating 8-crossing knots).

## Stated limitations, open problems, future work
- p. 27: Develop analytical methods to determine MSNs in tubes other than (2 × 1) and rigorously establish the MSN–crossing-number relationship.
- p. 27: Extend simulations to study link formation in confinement.

## References worth following
- [14] Y. Diao, Minimal knotted polygons on the cubic lattice, J. Knot Theory Ramifications 2 (1993) 413–425.
- [18] K. Ishihara et al., Bounds for the minimum step number of knots confined to slabs in the simple cubic lattice, J. Phys. A: Math. Theor. 45 (2012) 065003.
- [36] M. Ozawa, Waist and trunk of knots, Geom. Dedicata 149 (2010) 85–94.
- [43] R. Scharein et al., Bounds for the minimum step number of knots in the simple cubic lattice, J. Phys. A: Math. Theor. 42 (2009) 457006.
- [50] A. Suzuki, K. Ishihara, M. Jun, M. Vazquez, K. Shimokawa (in preparation).

## Extraction notes
- All 29 pages viewed and verified against page images.
- ⚠ Minor internal inconsistencies preserved as printed: Theorem 3 (p. 14) writes `12a_1` without absolute value for n=1; Table 1 (p. 21) lists `7_3^2` twice in the `92` cell and `10_{12}` in both `128` and `132` cells; p. 12 writes `δ(s_1, a, s_2) = 1 if (s_1, a, s_2) = ±(−, 1, −)` whereas Theorem 2 (p. 10) writes `±(1, −1, 1)`.
- Tables 1, 2, 3 verified cell by cell against pp. 21, 24, 25.
- No figures rendered (no renderer available in sandbox).
