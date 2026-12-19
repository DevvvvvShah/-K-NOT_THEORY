# Pippenger89 — Knots in Random Walks
- **Authors:** Nicholas Pippenger (Department of Computer Science, University of British Columbia, 6356 Agricultural Road, Vancouver, British Columbia, Canada V6T 1W5)
- **Venue / year / identifiers:** Discrete Applied Mathematics 25 (1989) 273–278, North-Holland (Received 25 November 1987)
- **File:** papers/pippenger1989.pdf   **Pages:** 6
- **Text layer:** ok (verified against page images pp. 1–6)

## Abstract
For even $n \ge 4$, let $\pi_n$ denote the probability that a random self-avoiding polygon of $n$ steps on the three-dimensional cubic lattice is unknotted. We show that $\pi_n^{1/n} \to C$ as $n \to \infty$, for some constant $C < 1$.

## Notation and conventions
- Lattice: three-dimensional cubic lattice $\mathbb{Z}^3$; displacements $(\pm 1, 0, 0), (0, \pm 1, 0), (0, 0, \pm 1)$ each with probability $1/6$; $n$ is even and $n \ge 4$ (p. 1).
- Random self-avoiding polygon $P(n)$: walk of $n$ steps starting at the origin, conditioned on returning to the origin on the $n$th step without intersecting itself otherwise (p. 1).
- $\pi_n$: probability that a random self-avoiding polygon of $n$ steps is unknotted (p. 1).
- $b(n)$: number of self-avoiding polygons of $n$ steps in the cubic lattice; $a(n)$: number of these that are unknotted (p. 2). (Rooted/directed polygons, since $A'(n)$ is the set of orbits of $A(n)$ under the dihedral group of order $2n$, with $a'(n) = a(n)/2n$, p. 3.)
- $\beta$: connective constant, $b(n)^{1/n} \to \beta = 4.15\dots$ and $c(n)^{1/n} \to \beta$ (pp. 2, 5).
- $\alpha = \lim_{n\to\infty} a(n)^{1/n}$ (p. 3).
- $c(n)$: number of self-avoiding walks of $n$ steps on the cubic lattice (p. 5).

## Numbered statements
**Theorem 1.1 (p. 2).** (proved here) We have
$$\pi_n^{1/n} \to C \quad \text{as } n \to \infty \quad (1.1),$$
for some constant $C < 1$.
Proof idea: Show $n \mapsto a(n)/(8n)$ is supermultiplicative via Hammersley's concatenation of unknotted polygons (preserving unknottedness by Lemma 2.1), giving $a(n)^{1/n} \to \alpha$ by Fekete's lemma, hence $\pi_n^{1/n} \to \alpha/\beta = C$; then apply Kesten's pattern theorem to an explicit trefoil-producing pattern $w$ to get $\alpha \le \beta - \varepsilon < \beta$ (pp. 2–5).

**Lemma 2.1 (p. 2).** (proved here from Seifert [8] and Schubert [7]) Let $E$ be three-dimensional Euclidean space. Let $S$ be a sphere embedded in $E$. Let $K$ be a circle embedded in $E$, and suppose that $K$ meets $S$ at exactly two points $p$ and $q$, and that it does so transversally. Let $K'$ be an embedding of the circle obtained by closing the portion of $K$ lying inside $S$ with a path lying in $S$, and let $K''$ be an embedding of the circle obtained by closing the portion of $K$ lying outside $S$ with a path lying in $S$. Then $K$ is unknotted if and only if $K'$ and $K''$ are both unknotted.
Proof idea: Genus $g(L) = 0 \iff L$ is unknotted (Schubert [7]), and $g(K) = g(K') + g(K'')$ since $K', K''$ form a factorization of $K$ (p. 2).

## Key equations and quantitative claims outside numbered statements
- Quoted Monte Carlo estimate (p. 2): Vologodskiĭ et al. [9] found $1 - \pi_n = 0.365 \pm 0.023$ at $n = 140$, suggesting $C \approx (1 - (0.365 \pm 0.023))^{1/140} = 0.9968 \pm 0.0034$ (and p. 6: des Cloizeaux & Mehta [1] gave $\approx 0.996$ for Gaussian rings; Michels & Wiegel [4, 5] gave $0.99640 \pm 0.00002$ for a mechanical polymer model).
- Supermultiplicativity of unknotted polygons (p. 3): $a(n+m)/(8(n+m)) \ge (a(n)/(8n))(a(m)/(8m))$ (2.4), equivalently $a'(n+m) \ge \frac{1}{4} a'(n) a'(m)$ (2.5), hence $a(n)^{1/n} \to \alpha \le \beta$ (2.3) and $C = \alpha/\beta$.
- Explicit knotted pattern $w$ inside box $B = \{(\xi, \eta, \zeta) : \frac{1}{2} \le \xi \le \frac{7}{2}, -\frac{3}{2} \le \eta \le \frac{5}{2}, -\frac{3}{2} \le \zeta \le \frac{3}{2}\}$ (pp. 4–5):
  With $x=(1,0,0), y=(0,1,0), z=(0,0,1)$,
  $u = 3x, (z), 2y, -2z, -y, -x, -y, -x, -y, 2z, 2y, (-z), 3x$,
  and $w$ replaces $(z)$ by $-z, -y, -x, z, x, z, -x, y, x$ and $(-z)$ by $x, y, -x, -z, x, -z, -x, -y, z$ (length $k = 36$ steps). $Q$ visits all and only lattice points inside $B$ (except endpoints $(0,0,0)$ and $(4,1,0)$), meets $\partial B$ transversally at 2 points, and closing $u$ with $v = -2z, -x, -y, -x, 2z$ gives a trefoil knot $K$.
- Since $w^k$ is self-avoiding for all $k \ge 1$, Kesten [3, Theorem 1] yields $a(n) \le (\beta - \varepsilon)^{n-1}$ for $n \ge n_0$, so $C = \alpha/\beta \le (\beta - \varepsilon)/\beta < 1$ (p. 5).

## Methods / algorithms
1. Take dihedral orbits $A'(n)$ of unknotted $n$-step polygons ($a'(n) = a(n)/2n$), normalized so $\min(V(\omega)) = (0,0,0)$ in lexicographic order.
2. Concatenation (pp. 3–4): split into cases according to which edges leave $v = \max(V(\omega))$ and $(0,0,0) = \min(V(\phi))$; translate $\phi$ by $v + (1, -1, 0)$ (and rotate by $\frac{1}{4}$ turn in two cases), delete one edge from each, and adjoin two bridging edges. By Lemma 2.1 applied to the box bounding $\omega$, the merged polygon is unknotted, and the split hyperplane $\xi \le \xi_0 + \frac{1}{2}$ uniquely recovers $\omega$ and $\phi$, proving $a'(n+m) \ge \frac{1}{4} a'(n) a'(m)$.
3. Knotted pattern (pp. 4–5): construct $w$ filling $B$ so any polygon containing $w$ is knotted by Lemma 2.1, and apply Kesten [3, Theorem 1] to $a(n) \le c(n-1; \text{no } w) \le (\beta - \varepsilon)^{n-1}$.

## Tables
None.

## Figures
None.

## Stated limitations, open problems, future work
- p. 2: "In principle, rigorous bounds for $C$ could be deduced from our proof and those of the results upon which we rely, but because of the coarseness of many of the arguments, these bounds would be very weak."
- p. 6: "It is natural to conjecture that $\pi_{n+2}/\pi_n \to C^2$ as $n \to \infty$, in analogy with (2.2)." (Notes that Kesten's proof uses SAWs as well as polygons, and there is no serviceable notion of an "unknotted self-avoiding walk".)
- p. 6: Proving an analogous result for a continuous distribution without excluded volume (e.g., Gaussian random walks).

## References worth following
- [2] J. M. Hammersley, The number of polygons on a lattice, Proc. Cambridge Philos. Soc. 57 (1961) 516–523.
- [3] H. Kesten, On the number of self-avoiding walks, J. Math. Phys. 4 (1963) 960–969.
- [7] H. Schubert, Die eindeutige Zerlegbarkeit eines Knotens in Primknoten, Sitzungsber. Akad. Wiss. Heidelberg 3 (1949).
- [8] H. Seifert, Über das Geschlecht von Knoten, Math. Ann. 110 (1935) 571–592.
- [9] A. V. Vologodskiĭ, A. V. Lukashin, M. D. Frank-Kamenetskiĭ and V. V. Anshelevich, The knot problem in statistical mechanics of polymer chains, Soviet Phys. JETP 39 (1974) 1059–1063.

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 6 pages seen as page images; all equations, theorems, and lemmas verified against page images.
