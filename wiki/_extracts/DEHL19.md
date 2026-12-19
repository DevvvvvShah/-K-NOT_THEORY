# DEHL19 — A diagrammatic approach for determining the braid index of alternating links
- **Authors:** Yuanan Diao (UNC Charlotte), Claus Ernst (Western Kentucky University), Gabor Hetyei (UNC Charlotte), Pengyu Liu (UNC Charlotte)
- **Venue / year / identifiers:** arXiv:1901.09778v1 [math.GT], 28 Jan 2019. MSC 2010: Primary 57M25; Secondary 57M27.
- **File:** papers/6_combinatorics_sap/Diao-Ernst-Hetyei-Liu_2019_Braid_index_alternating_links_1901.09778.pdf   **Pages:** 37
- **Text layer:** ok

## Abstract
It is well known that the braid index of a link equals the minimum number of Seifert circles among all link diagrams representing it. For a link with a reduced alternating diagram D, s(D), the number of Seifert circles in D, equals the braid index b(D) of D if D contains no *lone crossings* (a crossing in D is called a *lone crossing* if it is the only crossing between two Seifert circles in D). If D contains lone crossings, then b(D) is strictly less than s(D). However in general it is not known how s(D) is related to b(D). In this paper, we derive explicit formulas for many alternating links based on any minimum projections of these links. As an application of our results, we are able to determine the braid index for any alternating Montesinos link explicitly (which include all rational links and all alternating pretzel links).

## Notation and conventions
- **b(D) / b(L):** braid index of oriented link D (or L), equal to the minimum number of Seifert circles among all link diagrams of L (Yamada [28], pp. 1–2).
- **Lone crossing (l-crossing) / regular crossing (r-crossing):** in a reduced alternating diagram D, a crossing is a lone crossing if it is the only crossing between two Seifert circles; if there are ≥ 2 crossings between two Seifert circles, each is a regular crossing (p. 2).
- **H(D, z, a):** two-variable HOMFLY-PT Laurent polynomial (Proposition 2.1, pp. 2–3), with skein relations (2.1)–(2.2): H(D_+, z, a) = a^{−2} H(D_−, z, a) + a^{−1} z H(D_0, z, a) and H(D_−, z, a) = a^2 H(D_+, z, a) − a z H(D_0, z, a).
- **Diagram invariants (p. 3):** c(D) = crossings; c^−(D) = negative crossings; s(D) = Seifert circles; w(D) = c(D) − 2 c^−(D) = writhe; E(D), e(D) = max and min powers of a in H(D, z, a); H^h(D) = p^h(D, z) a^{E(D)}, H^ℓ(D) = p^ℓ(D, z) a^{e(D)}; p_0^h(D) = b^h z^{\deg(p^h)}, p_0^ℓ(D) = b^ℓ z^{\deg(p^ℓ)}; σ^+(D), σ^−(D) = number of pairs of Seifert circles sharing multiple positive / negative crossings.
- **∂^+S-components / ∂^−S-components (p. 4):** link components in D^+ (D^−) obtained by smoothing all negative (positive) crossings of an alternating diagram D.
- **Cycle of Seifert circles (Definition 2.3, p. 4):** sequence C_1, …, C_n where C_j shares ≥ 1 crossing with C_{j+1} (and C_n with C_1); always lies within a single ∂S-component and has even length 2n (Remark 2.4, pp. 4–5).
- **Reduction numbers r^−(D), r^+(D), r(D) = r^−(D) + r^+(D) (p. 5):** maximum number of Seifert circles that can be reduced by rerouting strands (M–P moves [22]) at negative / positive lone crossings.
- **Base link diagram (Definition 3.4, p. 6):** reduced alternating link diagram D satisfying E(D) = s(D) − w(D) − 1 − 2 r^−(D) (eq. 3.1) and e(D) = −s(D) − w(D) + 1 + 2 r^+(D) (eq. 3.2), hence b(D) = s(D) − r(D).
- **Strong base link diagram (Definition 4.7, p. 15):** base link diagram constructed from underlining Type A diagrams that remains a base link diagram with the same reduction numbers if the underlining Type A diagrams are replaced by any other Type A diagrams (preserving needed Seifert circle orientations).
- **Two-bridge link b(α, β) = (b_1, …, b_{2k+1}) (pp. 22–24):** standard odd-length continued fraction β/α = [a_1, …, a_n] with a_i > 0, signed vector b_i = ±a_i by crossing sign.
- **Alternating Montesinos link L = M(β_1/α_1, …, β_k/α_k, e) (pp. 26–28):** k rational tangles A_j(b_1^j, …, b_{2q_j+1}^j) with 0 < β_j/α_j < 1 and e horizontal half-twists, partitioned into Classes M1, M2, B by Seifert Parities 1, 2, 3 of the tangles.

## Numbered statements
- **Proposition 2.1 (pp. 2–3, quoted from [11, 12]).** Existence and uniqueness of the HOMFLY polynomial H(D, z, a).
- **Theorem 2.2 (p. 3, quoted from Morton [17]).** Let D be any link diagram, then E(D) ≤ s(D) − w(D) − 1 and e(D) ≥ −s(D) − w(D) + 1. (Implies the Morton–Williams–Franks (MWF) inequality b(D) ≥ (E(D) − e(D))/2 + 1, p. 4.)
- **Definition 2.3 (p. 4).** Cycle of Seifert circles.
- **Remark 2.4 (pp. 4–5).** Cycles of Seifert circles occur within a single ∂S-component and have even length.
- **Remark 2.5 (p. 5).** Each ∂S-component of an alternating link diagram is a special link diagram [19].
- **Remark 3.1–3.3 (p. 6).** Strategy for determining r^−(D), r^+(D) via (3.1)–(3.2) and relation to M–P moves [22].
- **Definition 3.4 (p. 6).** Base link diagram (satisfies eqs. (3.1) and (3.2)).
- **Theorem 3.5 (p. 6, proved here).** The reduction numbers are additive under the connected sum operation and the connected sum of two base link diagrams is again a base link diagram.
- **Theorem 4.1 (p. 7, quoted from Diao–Hetyei–Liu [7]).** If D is a Type A base link diagram [alternating, no lone crossings], then E(D) = s(D) − w(D) − 1 and e(D) = −s(D) − w(D) + 1. Furthermore, the degree and sign of p_0^h(D, z) are c(D) − 2σ^−(D) − s(D) + 1 and (−1)^{c^−(D)} respectively. On the other hand, the degree and sign of p_0^ℓ(D, z) are c(D) − 2σ^+(D) − s(D) + 1 and (−1)^{c^−(D) + s(D) − 1} respectively.
- **Definition 4.2 (p. 7).** Proper attachment of Seifert circles C_1, C_2 with m crossings (Type B link diagram: 2n ≥ 4 Type A diagrams attached in a cycle).
- **Theorem 4.3 (p. 8, proved here).** Let D be a Type B link diagram, then D is a base link diagram. Furthermore, if the cycle of Seifert circles used to define D has length 2n and k lone crossings, then r^−(D) = min{k, n−1} and r^+(D) = 0 if the lone crossings are of negative sign, and r^+(D) = min{k, n−1} and r^−(D) = 0 if the lone crossings are of positive sign.
- **Lemma 4.4 (p. 8, proved here).** Let D be a reduced alternating link diagram with reduction numbers r^−(D) and r^+(D) > 0, then E(D) ≤ s(D) − w(D) − 1 − 2 r^−(D) and e(D) ≥ −s(D) − w(D) + 1 + 2 r^+(D).
- **Remark 4.5 (p. 8).** For positive diagrams, E(D) = s(D) − w(D) − 1; for negative diagrams, e(D) = −s(D) − w(D) + 1.
- **Theorem 4.6 (p. 13, proved here).** A Type M link diagram D [m ≥ 2 strings attached to anchor Seifert circles C_1, C_2] is a base link diagram with the reduction numbers as defined above [Type M1: r^+ = ∑_{j=1}^m k_j; Type M2: r^+ = −m + 1 + ∑_{j=1}^m k_j for positive lone crossings, and symmetrically for negative]. Then b(D) = s(D) − r(D).
- **Definition 4.7 (p. 15).** Strong base link diagram.
- **Remark 4.8 (p. 15).** Any connected sum of Type A, B, and M link diagrams is a strong base link diagram.
- **Definition 4.9 (p. 15).** Type I string (2k−1 Seifert circles attached to C with lone crossings, except possibly one end with multiple crossings).
- **Theorem 4.10 (p. 15, proved here).** Let D_b be a strong base link diagram and let D be a link diagram obtained by attaching Type I strings to Seifert circles of the underlining Type A diagrams used to construct D_b, then D remains a strong base link diagram. Furthermore, the reduction numbers of D are the summations of the reduction numbers of D_b and those of the attached strings.
- **Definition 4.11 (p. 18).** Type II attachment (sequence of interlocked R-patterns on both sides of C), Type II(i) and Type II(ii) (with exceptions (i) and (ii) on the last R-pattern).
- **Theorem 4.12 (p. 18, proved here).** Let D be a link diagram obtained by Type II attachment operations without exceptions or Type II(i) attachment operations on a strong base link diagram D_b such that the attachments are made to Seifert circles in the underlining Type A link diagrams, then D remains a strong base link diagram, where the reduction numbers of D are the sum of the respective reduction numbers of D_b and the reduction numbers of the attached interlocked R-pattern sequences [∑_{j=1}^m k_j per R-pattern].
- **Lemma 4.13 (p. 18, proved here).** Single R-pattern attachment (with possible exception (i)) preserves strong base link diagrams.
- **Theorem 4.14 (p. 20, proved here).** If D_b and D'_b [obtained by deleting one crossing between C and C'] are both strong base link diagrams, then attaching an interlocked R-pattern with exception (ii) using C and C' results in a strong base link diagram.
- **Theorem 5.1 (p. 24, proved here).** Let K = b(α, β) be a two bridge link diagram with signed vector (b_1, b_2, …, b_{2k+1}) in the normal form, then the braid index is given by
  b(K) = 1 + (2 + sign(b_1) + sign(b_{2k+1})) / 4 + ∑_{b_{2j} > 0, 1 ≤ j ≤ k} (b_{2j} / 2) + ∑_{b_{2j+1} < 0, 0 ≤ j ≤ k} (|b_{2j+1}| / 2).  (eq. 5.1)
- **Remark 5.2 (p. 24).** Mirror-image normal form formula (eq. 5.2):
  b(K) = 1 + (2 − sign(b'_1) − sign(b'_{2k+1})) / 4 + ∑_{b'_{2j} < 0, 1 ≤ j ≤ k} (|b'_{2j}| / 2) + ∑_{b'_{2j+1} > 0, 0 ≤ j ≤ k} (b'_{2j+1} / 2).
- **Theorem 5.5 (p. 32, proved here).** An alternating Montesinos link L = M(β_1/α_1, …, β_k/α_k, e) is a strong base link diagram. In particular, we have b(L) = (E(L) − e(L))/2 + 1 = s(L) − r(L), where s(L) is the number of Seifert circles in the normal standard diagram of L and r(L) = r^−(L) + r^+(L) is the reduction number of the diagram.
- **Theorem 5.7 (pp. 33–34, proved here).** Let L = M(β_1/α_1, …, β_k/α_k, δ) = M(A_1, A_2, …, A_k, e) be an alternating Montesinos link with a normal standard diagram and the signed vector (b_1^j, b_2^j, …, b_{2q_j+1}^j) for A_j, we have:
  - (5.3) b(L) = 2 + ∑_{1 ≤ j ≤ k} Δ_1(A_j) if L is of Class M1;
  - (5.4) b(L) = 1 + ∑_{1 ≤ j ≤ k} Δ_2(A_j) if L is of Class M2;
  - (5.5) b(L) = Δ_0(L) + ∑_{A_j ∈ Ω_2} Δ_2(A_j) + ∑_{A_j ∈ Ω_3} Δ_3(A_j) if L is of Class B,
  where Ω_2, Ω_3 are the sets of Seifert Parity 2 and 3 tangles, η = |Ω_3|, Δ_0(L) = η + e − min{(η + e)/2 − 1, e},
  Δ_2(A_j) = (1 + sign(b_{2q_j+1}^j))/4 + ∑_{b_{2m}^j > 0, 1 ≤ m ≤ q_j} (b_{2m}^j / 2) + ∑_{b_{2m+1}^j < 0, 0 ≤ m ≤ q_j} (|b_{2m+1}^j| / 2),
  Δ_1(A_j) = Δ_3(A_j) = (−1 + sign(b_{2q_j+1}^j))/4 + ∑_{b_{2m}^j > 0, 1 ≤ m ≤ q_j} (b_{2m}^j / 2) + ∑_{b_{2m+1}^j < 0, 0 ≤ m ≤ q_j} (|b_{2m+1}^j| / 2).

## Key equations and quantitative claims outside numbered statements
- p. 3: Trivial n-component link has H(D, z, a) = ((a − a^{−1}) z^{−1})^{n−1}; H(D_1 # D_2) = H(D_1) H(D_2) (eq. 2.3); mirror H(D, z, a) = H(D', z, −a^{−1}) (eq. 2.4).
- p. 4: MWF inequality: b(D) ≥ (E(D) − e(D))/2 + 1.
- pp. 5–6: For a single cycle of length 2n with k lone crossings, reduction number is min{n − 1, k}. Base link diagrams satisfy s(D) − r(D) = (E(D) − e(D))/2 + 1 = b(D).
- p. 18: An R-pattern with m strings of lengths 2k_j contributes 1 + ∑_{j=1}^m 2k_j Seifert circles and reduction number ∑_{j=1}^m k_j.
- p. 25 (Example 5.3): Two-bridge link b(17426, 4117) = (4, 4, 3, 2, 1, 3, 3, 2, 3) has b = 10 under (−4, 4, −3, −2, −1, 3, 3, 2, 3) and b = 9 under (4, 4, 3, 2, 1, 3, −3, −2, −3).
- p. 32 (Remark 5.6) & p. 35 (Example 5.12): M(17/44, 7/10, 19/26, 2) has s = 12, r = 3, E = 8, e = −8, b = 9.
- p. 34 (Example 5.8): 12a_{304} = M(7/19, 1/3, 1/2, 0) has b = 5.
- p. 34 (Example 5.9): 12a_{252} = M(1/4, 3/5, 1/3, 1) has b = 4.
- pp. 34–35 (Example 5.10): M(12/19, 2/3, 2) = b(188, 79) has b = 5.
- p. 35 (Example 5.11): 12a_{83} = M(12/19, 2/3, 1/2) has b = 6.

## Methods / algorithms
**Diagrammatic braid-index framework (§3–5):**
1. Decompose reduced alternating diagram D into ∂^+S- and ∂^−S-components; locate lone crossings (which must lie on even-length cycles of Seifert circles).
2. Construct D from Type A building blocks (no lone crossings) via connected sums (Theorem 3.5), Type B cycles (Theorem 4.3), Type M multi-string attachments (Theorem 4.6), Type I strings (Theorem 4.10), and Type II / II(i) / II(ii) interlocked R-patterns (Theorems 4.12, 4.14).
3. Track E(D) and e(D) via partial HOMFLY skein-tree branching (Algorithm N, Remark 4.5, Lemma 4.4) to prove E(D) = s(D) − w(D) − 1 − 2r^−(D) and e(D) = −s(D) − w(D) + 1 + 2r^+(D), matching the MWF lower bound and giving b(D) = s(D) − r(D).
4. Apply to standard continued-fraction diagrams of 2-bridge links (Theorem 5.1) and alternating Montesinos links classified into Classes M1, M2, B (Theorems 5.5, 5.7).

## Tables
None.

## Figures
- **Figure 1 (p. 2)** — "The sign convention at a crossing of an oriented link and the splitting of the crossing: the crossing in D_+ (D_−) is positive (negative) and is assigned +1 (−1) in the calculation of the writhe of the link diagram." *What it shows:* Oriented crossings D_+, D_− and smoothed parallel arcs D_0.
- **Figure 2 (p. 4)** — "An alternating link diagram and its ∂S-components: the ∂^+S components are in D^+ and the ∂^−S components are in D^−. …" *What it shows:* Side-by-side diagrams of D, D^+, and D^− showing nested Seifert circles and ∂S-components.
- **Figure 3 (p. 5)** — "A systematic way to reduce the number of Seifert circles in a cycle of Seifert circles. …" *What it shows:* 8-circle cycle with 6 lone crossings before (left) and after (right) rerouting 3 overpasses to merge 4 circles into 1 (reduction number 3).
- **Figure 4 (p. 8)** — "Left: A Type B link diagram D with n = 3. … Right: The re-arranged diagram D after the flype moves …" *What it shows:* Cycle of 6 shaded disks D_1…D_6 with connecting twists, and its flyped rearrangement grouping lone crossings together.
- **Figure 5 (p. 10)** — "Branching at the m-crossings between two Seifert circles corresponding to two adjacent vertices in a cycle. …" *What it shows:* Skein-tree branching at m = 4 crossings between C_1 and C_2 yielding D_1^{max} (weight z^{m−2} a^{−m}) and D_2^{max} (weight z^{m−1} a^{−m+1}).
- **Figure 6 (p. 13)** — "Left: A Type M1 link diagram … Right: A Type M2 link diagram …" *What it shows:* Anchor Seifert circles C_1, C_2 (parallel on left, antiparallel on right) joined by m = 4 strings of even/odd Seifert circles.
- **Figure 7 (p. 13)** — "How an additional Seifert circle can be eliminated from the first string in a Type M2 base link diagram." *What it shows:* Oriented Type M2 diagram with dashed rerouting arrows eliminating an extra Seifert circle.
- **Figure 8 (p. 16)** — "Type I attachment of several strings to a single Seifert circle. …" *What it shows:* Multiple Type I strings attached to C (left) and nested/repeated Type I attachments (right).
- **Figure 9 (p. 17)** — "Five interlocked R-patterns are shown in the figure where the horizontal segment is part of the Seifert circle C. The arrows indicate where lone crossings must be used for the attachment." *What it shows:* Five R-patterns alternating above and below horizontal segment C with overlapping attachment intervals.
- **Figure 10 (p. 17)** — "The two exceptions to an end string in a sequence of interlocked R-patterns. …" *What it shows:* Exception (i) with shaded attachment region on C (left), and exception (ii) borrowing a dotted crossing between C and C' (right).
- **Figure 11 (p. 18)** — "An illustration of how the reduction numbers in a R-pattern may be achieved. …" *What it shows:* Four-stage diagram (Seifert circles, link, rerouted link, reduced Seifert circles) for an R-pattern.
- **Figure 12 (p. 22)** — "The two bridge link b(17426, 4117) given by (4, 4, 3, 2, 1, 3, 3, 2, 3)." *What it shows:* Standard 4-plat diagram of b(17426, 4117) with oriented bottom long arc.
- **Figure 13 (p. 23)** — "The Seifert circle decomposition of the two bridge link in Figure 12. …" *What it shows:* 15 Seifert circles (1 large, 3 medium, 11 small) with interlocked R-patterns between blocks B_1–B_4.
- **Figure 14 (p. 25)** — "From left to right: 1. (b_1, b_2, …, b_{2k+1}) consists of a single positive block; 2. A positive first block followed by a negative block must end with an odd b_{2j}; 3. A middle positive block must start and end with odd b_{2j}'s." *What it shows:* Three vertical 4-plat block schematics.
- **Figure 15 (p. 26)** — "A diagram depicting a general Montesinos link with s rational tangles and δ horizontal half-twists." *What it shows:* Horizontal chain of rational tangles A_1, A_2, …, A_s followed by δ half-twists, with top strand oriented right-to-left.
- **Figure 16 (p. 27)** — "Left: A standard drawing of the rational tangle 56/191 = A(3, 2, 2, 3, 3); Right: The denominator D(A(3, 2, 2, 3, 3)) is a standard diagram of the two bridge knot K(191, 56)." *What it shows:* Rational tangle with NW/NE/SW/SE ends (left) and its denominator 4-plat closure (right).
- **Figure 17 (p. 28)** — "Of the eight cases listed, (iii), (vi) and (viii) are not possible." *What it shows:* Eight orientation patterns (i)–(viii) of arcs entering/exiting a rational tangle.
- **Figure 18 (p. 29)** — "A Type II(i) attachment. Left: The tangle 49/169 = A(−3, +2, −4, +2, −2) with Seifert Parity 1 and odd b_1^j; Right: The realization of the tangle as an interlocked R-patterns attached to C_1 with exception (i) …" *What it shows:* Tangle diagram (left) and its Type M1 + Type II(i) Seifert circle realization (right).
- **Figure 19 (p. 29)** — "A Type II(ii) attachment. Left: The tangle 71/173 = A(−2, −2, −3, +2, −4) with Seifert Parity 1 and even b_1^j; Right: The realization of the tangle as an interlocked R-patterns attached to C_1 with exception (ii). …" *What it shows:* Tangle diagram (left) and its Type M1 + Type II(ii) realization with arrow at borrowed crossing (right).
- **Figure 20 (p. 30)** — "Top: The class B Montesinos link M(17/44, 7/10, 19/26, 2). … Bottom: The initial construction of D_B with no crossings." *What it shows:* Full link diagram (top) and its crossing-free Seifert circle skeleton D_B (bottom).
- **Figure 21 (p. 31)** — "Left: A standard drawing of the rational tangle 19/46 = A(2, 2, 2, 1, 2) with its Seifert circles; Right: Redrawn as an interlocked R-pattern with exception as displayed in Figure 10 on the right." *What it shows:* Tangle diagram (left) and Type II(ii) realization on C_1, C_2 (right).
- **Figure 22 (p. 31)** — "The continuation of the construction of D_B started in Figure 20. …" *What it shows:* D_B with e, |b_1^1 + 1|, |b_1^2| crossings added (top) and Type I attachment for the third tangle (bottom).
- **Figure 23 (p. 32)** — "The continuation of the construction of D_B started in Figure 20. …" *What it shows:* Complete diagram of M(17/44, 7/10, 19/26, 2) built via Type II(i) and Type II(ii) attachments.
- **Figure 24 (p. 34)** — "Left: The Montesinos knot K = 12a_{304} = M(7/19, 1/3, 1/2, 0) in its normal standard form; Right: The Seifert circle decomposition of K." *What it shows:* Knot diagram (left) and Seifert circles (right).
- **Figure 25 (p. 34)** — "Left: The Montesinos knot K = 12a_{252} = M(1/4, 3/5, 1/3, 1) in its normal standard form; Right: The Seifert circle decomposition of K." *What it shows:* Knot diagram (left) and Seifert circles (right).
- **Figure 26 (p. 35)** — "Left: The Montesinos knot K = M(12/19, 2/3, 2) = b(188, 79) in its normal standard form; Right: The Seifert circle decomposition of K." *What it shows:* Knot diagram (left) and Seifert circles (right).
- **Figure 27 (p. 35)** — "Left: The Montesinos knot K = 12a_{83} = M(12/19, 2/3, 1/2) in its normal standard form; Right: The Seifert circle decomposition of K." *What it shows:* Knot diagram (left) and Seifert circles (right).

## Stated limitations, open problems, future work
- p. 2, 36: Determining b(D) from s(D) for general alternating diagrams with lone crossings remains open.
- p. 15 (Remark 4.8): "we do not know whether all base link diagrams are strong".
- p. 36: Future work: extend to larger alternating classes (e.g. subfamilies of arborescent / Conway algebraic knots [3]) and to some non-alternating link families; establish equivalence with Murasugi's even-decomposition formula [21] in [8].

## References worth following
- [7] Y. Diao, G. Hetyei, P. Liu, The Braid Index Of Reduced Alternating Links, Math. Proc. Camb. Phil. Soc. (arXiv:1701.07366).
- [17] H. Morton, Seifert Circles and Knot Polynomials, Math. Proc. Camb. Phil. Soc. 99 (1986) 107–109.
- [21] K. Murasugi, On The Braid Index of Alternating Links, Trans. Amer. Math. Soc. 326 (1991) 237–260.
- [22] K. Murasugi, J. Przytycki, An Index of a Graph with Applications to Knot Theory, Mem. Amer. Math. Soc. 106(508) (1993).
- [28] S. Yamada, The Minimal Number of Seifert Circles Equals The Braid Index of A Link, Invent. Math. 89 (1987) 347–356.

## Extraction notes
- All 37 pages viewed and verified against page images.
- ⚠ Minor internal typos preserved/noted: p. 32 cites "Theorem 13" (actually Theorem 5.1) and p. 33 cites "Theorem 5.5" (actually Theorem 5.1); p. 35 Example 5.12 cites "(5.4)" and "Example 5.6" (actually (5.5) and Remark 5.6); Fig. 15 caption uses `s, δ` where text uses `k, e`.
- No figures rendered (no renderer available in sandbox).
