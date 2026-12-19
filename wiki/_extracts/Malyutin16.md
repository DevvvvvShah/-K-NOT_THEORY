# Malyutin16 — On the question of genericity of hyperbolic knots
- **Authors:** Andrei Malyutin
- **Venue / year / identifiers:** arXiv:1612.03368v1 [math.GT] 11 Dec 2016
- **File:** papers/6_combinatorics_sap/Malyutin_2016_Genericity_of_hyperbolic_knots_1612.03368.pdf   **Pages:** 22
- **Text layer:** ok

## Abstract
A well-known conjecture in knot theory says that the percentage of hyperbolic knots amongst all of the prime knots of $n$ or fewer crossings approaches $100$ as $n$ approaches infinity. In this paper, it is proved that this conjecture contradicts several other plausible conjectures, including the 120-year-old conjecture on additivity of the crossing number of knots under connected sum and the conjecture that the crossing number of a satellite knot is not less than that of its companion.

## Notation and conventions
- Category: PL or smooth; a knot $K$ is a circle embedded in $S^3$, a pair $(S^3, K)$, or a class of homeomorphic pairs; unoriented unless stated (p. 2).
- $\operatorname{cr}(X)$: crossing number of a knot $X$ (p. 2).
- $\lambda$-*regular* prime knot $P$: $\operatorname{cr}(K) \ge \lambda \cdot \operatorname{cr}(P)$ whenever $P$ is a factor of $K$ (p. 2). *Non-$\lambda$-regular*: there exists $K$ with factor $P$ and $\operatorname{cr}(K) < \lambda \cdot \operatorname{cr}(P)$ (p. 16).
- $\gamma$-*knot* over $K$ (Definition, p. 4): let $K \subset S^3$, $V \subset S^3$ an unknotted solid torus containing $K$ in its interior with winding number $\ge 2$, and $\psi: V \to W \subset S^3$ a homeomorphism onto a tubular neighbourhood $W$ of a hyperbolic knot sending a longitude of $V$ to a longitude of $W$; then $\psi(K) \subset S^3$ is a $\gamma$-knot over $K$.
- $p_n, h_n, s_n$: number of prime, hyperbolic, prime satellite knots with crossing number $n$; $P_n = \sum_{k=1}^n p_k$, $H_n = \sum_{k=1}^n h_k$, $S_n = \sum_{k=1}^n s_k$ (p. 5).
- $\rho$: maximal metric on the set $E(D)$ of edges of a regular knot projection $D \subset S^2$ with $\rho(I, J) = 1$ for consecutive edges $I, J$ (p. 9).
- *Weak property PT* (Definition, p. 12): a diagram $D \subset S^2$ has weak property PT if there exists a 2-disk $d \subset S^2$ whose boundary meets $D$ transversely in 4 points, $d \cap D$ is two disjoint simple arcs, and $(S^2 \setminus \operatorname{int}(d)) \cap D$ represents a 2-string tangle that is prime or trivial (not locally knotted). A knot has weak property PT if it has a minimal diagram with weak property PT.
- *Strong property PT* (Definition, p. 14): every 2-string tangle represented by a connected subdiagram $\delta \cap D$ is prime or trivial; a knot has strong property PT if all its minimal diagrams do.
- $u(K)$: unknotting number of $K$; *weakly (strictly) $U$-regular*, *weak (strict) BJ-property* (p. 17).

## Numbered statements
- **Conjecture 1 (p. 1).** The percentage of hyperbolic knots amongst all of the prime knots of $n$ or fewer crossings approaches $100$ as $n$ approaches infinity.
- **Conjecture 2 (p. 1).** The crossing number of knots is additive with respect to connected sum.
- **Conjecture 3 (p. 1).** The crossing number of a satellite knot is bigger (a weaker variant: not less) than that of its companion.
- **Conjecture 4 (p. 2).** The crossing number of a composite knot is bigger (a weaker variant: not less) than that of each of its factors.
- **Conjecture 5 (p. 2).** Each prime knot is $\tfrac{2}{3}$-regular.
- **Conjecture 6 (p. 2).** There exist $\varepsilon > 0$ and $N > 0$ such that, for all $n > N$, the percentage of $\tfrac{2}{3}$-regular knots amongst all of the hyperbolic knots of $n$ or fewer crossings is at least $\varepsilon$.
- **Theorem 1 (p. 2).** (proved here) *Conjecture 1 contradicts (each of) Conjectures 2, 3, 4, 5, and 6.*
  *Proof idea:* Conjectures 2–5 all imply Conjecture 6. Assuming Conjecture 6, Proposition 1 yields $S_{n+17} \ge \varepsilon_0 H_n$ for $n > N_0$; if Conjecture 1 also held ($H_n/P_n \to 1$), then $P_{n+17}/P_n \to +\infty$, contradicting Welsh's bound $\limsup_{n\to\infty} p_n^{1/n} < +\infty$ [Wel92] (pp. 5–6).
- **Proposition 1 (p. 5).** (proved here) (i) *Each $\gamma$-knot is a satellite knot.* (ii) *The sets of $\gamma$-knots over distinct non-satellite knots are disjoint.* (iii) *If $P$ is a $\tfrac{2}{3}$-regular prime knot, then there exists a prime $\gamma$-knot $P'$ over $P$ with $\operatorname{cr}(P') \le \operatorname{cr}(P) + 17$.*
- **Proposition 2 ([Bud06, Prop. 2.1]) (p. 8).** (quoted) Let $C_1, \dots, C_n$ be $n$ disjoint submanifolds of $S^3$ such that $K_i = \operatorname{clos}(S^3 \setminus C_i)$ is a non-trivially embedded solid torus in $S^3$. Then there exist $n$ disjointly embedded 3-balls $B_1, \dots, B_n \subset S^3$ with $C_i \subset B_i$ (each $C_i$ union a 2-handle around a meridional disk for $K_i$).
- **Lemma 1 (p. 9).** (proved here) *Any regular knot projection with $n > 0$ double points has a pair of neighboring edges $I$ and $J$ with $\rho(I, J) \ge 2n/3$.*
  *Proof idea:* Split the $2n$ edges into three consecutive chains $E_1, E_2, E_3$ of lengths $k = \lfloor 2n/3 \rfloor, k, 2n-2k$, define Voronoi-like regions $R_i = \{x \in S^2 : \operatorname{dist}(x, D_i) = \operatorname{dist}(x, D)\}$, and apply Lemma 2 to find $x \in R_1 \cap R_2 \cap R_3$.
- **Lemma 2 (p. 10).** (proved here from [Bog02, Thm 5]) *If a triple of pairwise intersecting closed connected sets cover a simply connected space, then these three sets have a common point.*
- **Theorem 2 ([Lick81, Theorem 1]) (p. 10).** (quoted) *A sum of two 2-string prime tangles is a prime link.*
- **Lemma 3 (p. 10).** (proved here) *Each nontrivial cable 2-string tangle is prime.*
- **Lemma 4 (p. 10).** (proved here) *No composite knot is a sum of a nontrivial cable 2-string tangle with the trivial 2-string tangle.*
- **Corollary 1 (p. 12).** (proved here) *No composite knot is a sum of two cable 2-string tangles.*
- **Proposition 3 (p. 12).** (proved here) *Each minimal diagram of each $\tfrac{2}{3}$-regular prime knot has weak property PT. In particular, each $\tfrac{2}{3}$-regular prime knot has weak property PT.*
- **Proposition 4 (p. 13).** (proved here) *If $P$ is a knot with weak property PT, then there exists a prime $\gamma$-knot $P'$ over $P$ with $\operatorname{cr}(P') \le \operatorname{cr}(P) + 17$.*
- **Proposition 5 (p. 14).** (proved here) 1. *Each minimal diagram of each $1$-regular prime knot has strong property PT.* 2. *Each minimal diagram with strong property PT has weak property PT.*
- **Conjecture 7 (p. 15).** *Each prime knot has strong property PT.*
- **Conjecture 8 (p. 15).** *Each prime knot has weak property PT.*
- **Conjecture 9 (p. 15).** *There exist $\varepsilon > 0$ and $N > 0$ such that, for all $n > N$, the percentage of knots with weak property PT amongst all of the hyperbolic knots of $n$ or fewer crossings is at least $\varepsilon$.*
- **Theorem 3 (p. 15).** (proved here) *Conjecture 1 contradicts (each of) Conjectures 2–9.*
- **Theorem 4 (p. 16).** (proved here) *If there exist $\varepsilon_0 > 0$ and $N_0 > 0$ such that, for all $n > N_0$, the number of non-$\tfrac{1}{4}$-regular knots of $n$ or fewer crossings is at least $\varepsilon_0 H_n$, where $H_n$ is the number of hyperbolic knots of $n$ or fewer crossings, then Conjecture 1 does not hold.*
  *Proof idea:* Using Lackenby's bound $\sum \operatorname{cr}(K_i)/152 \le \operatorname{cr}(K_1 \sharp \dots \sharp K_n)$ [La09], the map $K \mapsto f(K)$ with $\operatorname{cr}(f(K)) < \tfrac{1}{4}\operatorname{cr}(K)$ has fibers of size $< 38$, giving $\tfrac{\varepsilon_0}{38} H_{4n} < C_n < S_{4n+1}$ (via 2-strand cabling), hence $\tfrac{\varepsilon_0}{38} H_m < S_{m+4}$, contradicting Conjecture 1 (pp. 16–17).
- **Lemma 5 (p. 17).** (proved here) *Cable knots over distinct knots are distinct.*
- **Proposition 6 (p. 18).** (proved here) 1. *Each weakly $U$-regular prime knot with strict BJ-property has weak property PT.* 2. *Each strictly $U$-regular prime knot with weak BJ-property has weak property PT.*
- **Corollary 2 (p. 18).** (proved here) *If there exist $\varepsilon > 0$ and $N > 0$ such that, for all $n > N$, the percentage of weakly $U$-regular knots with strict BJ-property amongst all of the hyperbolic knots of $n$ or fewer crossings is at least $\varepsilon$, then Conjecture 1 does not hold.*
- **Corollary 3 (p. 19).** (proved here) *If there exist $\varepsilon > 0$ and $N > 0$ such that, for all $n > N$, the percentage of strictly $U$-regular knots with weak BJ-property amongst all of the hyperbolic knots of $n$ or fewer crossings is at least $\varepsilon$, then Conjecture 1 does not hold.*

## Key equations and quantitative claims outside numbered statements
- p. 2: Lackenby [La09] proved that each knot is $\frac{1}{152}$-regular (quoted).
- p. 4: Torus link $(p, q)$ ($2 \le p \le q$) has crossing number $(p-1)q$ [Mur91]; combined with exponential growth of prime knots [ES87, Wel92], torus knots have asymptotic percentage $0$ among prime knots of $\le n$ crossings.
- p. 6, eqs. (1)–(2): $P_{n+17} \ge H_{n+17} + \varepsilon_0 H_n \implies 1 \ge \frac{H_{n+17}}{P_{n+17}} + \varepsilon_0 \frac{H_n}{P_n}\frac{P_n}{P_{n+17}}$, which under $H_n/P_n \to 1$ forces $P_n^{1/n} \to +\infty$, contradicting $\limsup_{n\to\infty} p_n^{1/n} < +\infty$ [Wel92].
- p. 13, eqs. (3)–(5): $\operatorname{cr}(K_1) \le \operatorname{cr}(c_1)$, $\operatorname{cr}(P) = \operatorname{cr}(c_1) + \operatorname{cr}(c_2) + \operatorname{card}(c_1 \cap c_2)$, $\rho(I, J) = \min\{2\operatorname{cr}(c_1) + \operatorname{card}(c_1 \cap c_2), 2\operatorname{cr}(c_2) + \operatorname{card}(c_1 \cap c_2)\}$.
- p. 16, eq. (7): Lackenby's bound $\frac{\operatorname{cr}(K_1) + \dots + \operatorname{cr}(K_n)}{152} \le \operatorname{cr}(K_1 \sharp \dots \sharp K_n)$ [La09] (quoted).

## Methods / algorithms
1. **$\gamma$-knot construction (pp. 4–5, 13–14):** Apply the 16-crossing "double figure-eight move" (Fig. 1) to two parallel arcs of a minimal diagram $D_P$ (inserting a Type I Reidemeister twist of $+1$ crossing first if the orientations are opposite, Fig. 4, giving $\le 17$ extra crossings).
2. **Disjointness & primeness (pp. 6–14):** Prove $\gamma$-knots over distinct non-satellite knots are disjoint via companion tori, JSJ/hyperbolic annulus boundary-parallelism, and Budney's 3-ball lemma (Prop. 2). Prove primeness of $P'$ using weak property PT (from Lemma 1 + $\tfrac{2}{3}$-regularity) and tangle primeness (Theorem 2, Lemmas 3–4).
3. **Asymptotic contradiction (pp. 5–6, 15–19):** Any linear lower bound $S_{n+c} \ge \varepsilon_0 H_n$ contradicts $H_n/P_n \to 1$ because $P_n$ grows at most exponentially.

## Tables
- **Table 1 (p. 1)** — "Number of prime knots" (from [HTW98] / OEIS A002863, A052408, A051765, A051764).

| type \ $n =$ | 3 | 4 | 5 | 6 | 7 | 8 | 9 | 10 | 11 | 12 | 13 | 14 | 15 | 16 |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| all prime | 1 | 1 | 2 | 3 | 7 | 21 | 49 | 165 | 552 | 2 176 | 9 988 | 46 972 | 253 293 | 1 388 705 |
| hyperbolic | 0 | 1 | 1 | 3 | 6 | 20 | 48 | 164 | 551 | 2 176 | 9 985 | 46 969 | 253 285 | 1 388 694 |
| prime satellite | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 2 | 2 | 6 | 10 |
| torus | 1 | 0 | 1 | 0 | 1 | 1 | 1 | 1 | 1 | 0 | 1 | 1 | 2 | 1 |

## Figures
- **Figure 1 (p. 5)** — "Double figure-eight move." *What it shows:* Local move replacing two disjoint arcs in a disk (a) with a 16-crossing 2-string cable tangle patterned on the figure-eight knot (b).
- **Figure 2 (p. 5)** — "A composite $\gamma$-knot over the trefoil." *What it shows:* Applying the double figure-eight move to a trefoil diagram to produce a composite $\gamma$-knot.
- **Figure 3 (p. 11)** — "For the proof of Lemma 4." *What it shows:* Ambient isotopy of $(B \cup_{f_0} A, t \cup_{f_0} s)$ moving the trivializing sum of a cable tangle and trivial tangle to a geometric circle with $A$ as a regular neighborhood of a knotted diameter.
- **Figure 4 (p. 14)** — "Type I Reidemeister move plus double figure-eight move." *What it shows:* Inserting a Reidemeister I loop on one of two oppositely oriented arcs before applying the 16-crossing double figure-eight move (17 crossings total).

## Stated limitations, open problems, future work
- Conjectures 1–9 (pp. 1–2, 15): Theorem 3 shows Conjecture 1 contradicts each of Conjectures 2–9.
- p. 17: No examples of non-$U$-regular knots or counterexamples to the Bernhard–Jablan conjecture are known.

## References worth following
- [Ad94b] C. C. Adams, *The Knot Book*, W. H. Freeman (1994).
- [Bud06] R. Budney, *JSJ-decompositions of knot and link complements in $S^3$*, Enseign. Math. 52 (2006), 319–359.
- [ES87] C. Ernst, D. W. Sumners, *The growth of the number of prime knots*, Math. Proc. Camb. Phil. Soc. 102 (1987), 303–315.
- [HTW98] J. Hoste, M. Thistlethwaite, J. Weeks, *The first 1,701,936 knots*, Math. Intelligencer 20:4 (1998), 33–48.
- [La09] M. Lackenby, *The crossing number of composite knots*, J. Topol. 2 (2009), 747–768.
- [Lick81] W. B. R. Lickorish, *Prime knots and tangles*, Trans. Amer. Math. Soc. 267 (1981), 321–332.
- [Wel92] D. J. A. Welsh, *On the number of knots and links*, Colloq. Math. Soc. János Bolyai 60 (1992), 713–718.

## Extraction notes
- All 22 pages read and verified against page images.
- ⚠ On p. 6, `lim sup_{k→∞} p_n^{1/n} < +∞` and `lim sup_{k→∞} P_n^{1/n} ≤ B + 1 < +∞` print `k→∞` instead of `n→∞`.
- Table 1 (p. 1) verified cell by cell against page image.
- No figures rendered (no renderer available in sandbox).
