# Kesten63 — On the Number of Self-Avoiding Walks
- **Authors:** Harry Kesten (Department of Mathematics, Cornell University, Ithaca, New York)
- **Venue / year / identifiers:** Journal of Mathematical Physics, Vol. 4, No. 7, July 1963, pp. 960–969; doi:10.1063/1.1704022 (Received 26 February 1963)
- **File:** papers/kesten1963.pdf   **Pages:** 11
- **Text layer:** ok (AIP cover page on p. 1; some OCR artifacts in subscripts/fractions on pp. 2–11; all formulas verified against page images)

## Abstract
Let $\chi_n$ be the number of self-avoiding walks on the integral points in Euclidean $d$ space and $\gamma_n$ the number of $n$-stepped self-avoiding polygons. It is shown that $\chi_{n+2}/\chi_n - \beta^2$ and $\gamma_{2n+3}/\gamma_{2n+1} - \beta^2$ tend to zero as $n \to \infty$ where $\beta = \lim_{n\to\infty} \chi_n^{1/n}$. Asymptotic estimates for these differences are given. $\beta$ is also characterized as the unique positive root of $\sum_{k=1}^\infty \lambda_k x^{-k} = 1$ where the $\lambda_k$ are the number of certain $k$-stepped self-avoiding walks.

## Notation and conventions
- Lattice: integral points in Euclidean $d$-dimensional space ($d \ge 2$); each step goes from $X = (X^{(1)}, \dots, X^{(d)}) \in \mathbb{Z}^d$ to one of its $2d$ nearest neighbors (p. 2).
- Self-avoiding walk $w$ ($w^n$) of length $n$: sequence of $(n+1)$ points $X_0 = 0, X_1, \dots, X_n$ with $|X_i - X_{i+1}| = 1$ ($0 \le i \le n-1$) and $X_i \ne X_j$ for $i \ne j$; $X_i(w)$ is the $i$th point of $w$ (p. 2).
- $\chi_n$: number of self-avoiding walks of length $n$ starting at $0$ (p. 2).
- Self-avoiding polygon $g$ ($g^n$) of length $n$: "a self-avoiding walk $w^n$ with $|X_n(w^n)| = 1$." The closed path $X_0, X_1, \dots, X_n, X_0$ has $(n+1)$ edges, so $\gamma_n = 0$ if $n$ is even (p. 2).
- $\gamma_n$: number of self-avoiding polygons of length $n$ (rooted at $0$ and directed, since they are counted as walks $w^n$ with $|X_n(w^n)| = 1$) (p. 2).
- $\beta = \lim_{n\to\infty} \chi_n^{1/n}$: connective constant (p. 2).
- $\nu_n$: number of self-avoiding walks $w^n$ in $N_n$ with $0 = X_0^{(1)}(w^n) < X_i^{(1)}(w^n) \le X_n^{(1)}(w^n)$ for $1 \le i \le n$ (p. 3, eq. (1.9); p. 5).
- $\eta_n$: number of $g^{n-1}$ with $X_0(g^{n-1}) = 0 \prec X_i(g^{n-1})$ for $1 \le i \le n-1$ in lexicographic order $\prec$ (corresponds to $2h_n$ of Hammersley [4]); $\eta_n = \gamma_{n-1}/n$ (p. 5, eq. (3.2)).
- $\gamma_n(Y)$: number of $w^n$ with $X_n(w^n) = Y$ for fixed $Y$ (p. 7, Remark).
- $L_n$: class of $w^n$ with $0 = X_0^{(1)}(w^n) < X_i^{(1)}(w^n) \le X_n^{(1)}(w^n)$ ($1 \le i \le n$) such that no $k < n$ exists with $0 < X_i^{(1)}(w^n) \le X_k^{(1)}(w^n) < X_j^{(1)}(w^n) \le X_n^{(1)}(w^n)$ whenever $0 < i \le k < j \le n$; $\lambda_n = |L_n|$ (p. 7).
- $\Lambda(x) = \sum_{k=1}^\infty \lambda_k x^k$, $N(x) = \sum_{n=0}^\infty \nu_n x^n$ ($\nu_0 = 1$); $\lambda_n^* = \lambda_n \beta^{-n}$, $\nu_n^* = \nu_n \beta^{-n}$, $\Lambda^*(x) = \sum_{n=1}^\infty \lambda_n^* x^n$, $N^*(x) = \sum_{n=0}^\infty \nu_n^* x^n$ (p. 7).
- Cube $D = \{X : c_i \le X^{(i)} \le c_i + b, 1 \le i \le d\}$; $C = \{X_i(C), 0 \le i \le k\}$ occurs at the $r$th step of $w^n$ if $X_{r+j}(w^n) - X_r(w^n) = X_j(C)$ for $j = 0, \dots, k$; $(C, D)$ occurs at the $r$th step if $C$ occurs at the $r$th step and $w^n$ occupies no points of $X_r(w^n) + (D - C)$ (p. 3).
- $\chi_n(j, C)$ [resp. $\chi_n(j, (C, D))$]: number of $w^n$ for which $C$ [resp. $(C, D)$] occurs at most at $j$ steps (p. 3, eq. (2.2)).
- $\phi_n = \chi_{n+2}/\chi_n$, $\psi_n = \gamma_{2n+3}/\gamma_{2n+1}$ (p. 4).

## Numbered statements
**Theorem 1 (p. 3).** (proved here in §5) Let $C = [X_i(C), 0 \le i \le k]$ be a self-avoiding path with $X_0(C) = 0$ and $D$ a cube such that $D$ has $0$ and $X_k(C)$ as two of its vertices and contains $C$. Then there exists an $a > 0$ such that
$$\limsup_{n\to\infty} \left[\frac{\chi_n(an, (C, D))}{\chi_n}\right]^{1/n} < 1 \quad (2.3), \qquad \text{equivalently } \limsup_{n\to\infty} \chi_n(an, (C, D))^{1/n} < \beta \quad (2.4).$$

**Theorem 2 (p. 4).** (proved here) There exist constants $B_1$ and $B_2$ such that for sufficiently large $n$
$$\phi_{n+2} \ge \phi_n - B_1/n \quad (2.5) \qquad \text{and} \qquad \psi_{n+1} \ge \psi_n - B_2/n \quad (2.6).$$
Proof idea: Replace one occurrence of $(C_1, D)$ (length 9) by $(C_2, D)$ (length 11) in $w^n$ with weight $1/(m_2(w^n)+1)$ to relate $\phi_n = \chi_{n+2}/\chi_n$ and $\phi_n \phi_{n+2} = \chi_{n+4}/\chi_n$, then apply Schwarz's inequality and Theorem 1 (p. 4).

**Lemma 1 (p. 5).** (proved here; (3.3) stronger form quoted from Hammersley [4]) For positive integers $m$ and $n$,
$$\gamma_{m+n} \ge (1/2d)\gamma_m \cdot \eta_n \quad (3.3) \qquad \text{and} \qquad \chi_{m+n} \ge (1/2d)\chi_m \cdot \eta_n \quad (3.4).$$

**Theorem 3 (p. 5).** (proved here; right-hand inequality proved in [4]) There exists a constant $0 < \alpha_4 < \infty$, depending on $d$, such that for odd $n$,
$$e^{-\alpha_4 n^{1/2}} \beta^n \le \gamma_n \le 2(d-1)(n+1)\beta^n \quad (3.5).$$
Proof idea: Concatenate two walks from $V_{2n}$ and $\tilde{V}_{2n}$ (walks in $N_{2n}$ with fixed endpoint $Y_0$ and maximal/minimal $X^{(2)}$) into a polygon of length $4n+1$ (Fig. 2), giving $\gamma_{4n+1} \ge (2n+1)^{-6d-2} \nu_n^4$ (3.7), then apply (1.10) and (3.3) (pp. 5–6).

**Theorem 4 (p. 6).** (proved here) There exist constants $A_3$–$A_5$ such that
$$|\chi_{n+2}/\chi_n - \beta^2| \le A_3 n^{-1/3} \quad (3.8)$$
and
$$-A_4 n^{-1/3} \le \gamma_{2n+3}/\gamma_{2n+1} - \beta^2 \le A_5 n^{-1/4} \quad (3.9).$$
Proof idea: Using Theorem 2 iteratively over $m \approx (\rho_n / 2B_1)n^{1/3}$ steps where $\phi_n = \beta^2 + \rho_n n^{-1/3}$ and comparing with $\chi_{n+2m} \le \chi_n \chi_{2m}$ and (1.1) bounds $\rho_n$ above and below (pp. 6–7).

**Lemma 2 (p. 7).** (proved here)
$$\nu_n = \sum_{k=1}^n \lambda_k \nu_{n-k}, \quad n = 1, 2, \dots \quad (4.1),$$
and consequently, for $|x| < \beta^{-1}$,
$$N(x) = \sum_{n=0}^\infty \nu_n x^n = \frac{1}{1 - \Lambda(x)} \quad (4.2),$$
where $\nu_0 = 1$ and $\Lambda(x) = \sum_{k=1}^\infty \lambda_k x^k$.

**Theorem 5 (p. 7).** (proved here) $\beta^{-1}$ is the unique positive root of $\Lambda(x) = 1$ (4.4).
Proof idea: $\Lambda^*(1) \le 1$ by de Bruijn–Erdős [8] and $\lim \nu_n^{*1/n} = 1$; if $\Lambda^*(1) < 1$ then $\sum \nu_n \beta^{-n} < \infty$, contradicting $\sum \chi_n \beta^{-n} = \infty$ via $\sum \chi_n x^n \le \exp 2[N(x)-1]$ (pp. 7–8).

**Corollary (p. 8).** (proved here, using Garsia–Orey–Rodemich [10] Theorem 3.1)
$$\lim_{n\to\infty} \frac{\nu_{n+1}}{\nu_n} = \beta \quad (4.10).$$

**Lemma 3 (p. 8).** (proved here) Let $D = \{X : 0 \le X^{(i)} \le b, 1 \le i \le d\}$ and $D' = \{X : -1 \le X^{(i)} \le b+1, 1 \le i \le d, X \notin D\}$. There exists a walk $w = w^k$, $k = (b+1)^d - 1$, such that $0 = X_0(w)$ and $X_k(w)$ are vertices of $D$, and $w$ exactly fills $D$. Moreover, for any $Y, Z \in D'$, $Y \ne Z$, there exists a self-avoiding path $w_1 = w_1^{k_1}$ from $Y$ to $Z$ staying in $D \cup D'$ that contains $w$, with $k_1 \le (b+3)^d$.

**Lemma 4 (p. 9).** (proved here) If $\liminf_{n\to\infty} [\chi_n(0, F)/\chi_n]^{1/n} < 1$, then there exist an $a_1 > 0$ and integer $n_1$ such that $\limsup_{n\to\infty} [\chi_n(a_1 n, F(n_1))/\chi_n]^{1/n} < 1$.

**Lemma 5 (p. 10).** (proved here) $\liminf_{n\to\infty} [\chi_n(0, E)/\chi_n]^{1/n} < 1$ (5.5), where $E$ is the event that $w$ fills a cube $D(r, c)$ of side $b$.

**Theorem 1 (generalized form, p. 11).** (proved here) Let $C'$ be a self-avoiding walk such that there exists a self-avoiding walk $C = \{X_i(C), 0 \le i \le k\}$ in which $C'$ occurs, and such that there exists a cube $D$ which has $X_0(C) = 0$ and $X_k(C)$ as two of its vertices and contains $C$. Then
$$\limsup_{n\to\infty} \left[\frac{\chi_n(a_6 n, (C, D))}{\chi_n}\right]^{1/n} < 1 \quad (5.13)$$
for some $a_6 > 0$. *A fortiori*, $\limsup_{n\to\infty} [\chi_n(a_6 n, C')/\chi_n]^{1/n} < 1$.

## Key equations and quantitative claims outside numbered statements
- Quoted from Hammersley [4] and Hammersley–Welsh [6] (p. 2): $\beta^n \le \chi_n \le e^{\alpha_1 n^{1/2}} \beta^n$ (1.1); $\gamma_n \le 2dn \beta^n$ and $\lim_{n\to\infty} \gamma_{2n-1}^{1/2n} = \beta$ (1.2).
- Conjectured ratio limits (p. 2): $\lim_{n\to\infty} \chi_{n+1}/\chi_n = \beta$ (1.4, still open on $\mathbb{Z}^d$) and $\lim_{n\to\infty} \gamma_{2n+3}/\gamma_{2n+1} = \beta^2$ (1.5, proved via (1.7)/(3.9)).
- Proved for other lattices without full details (p. 3): (1.4) holds for the plane triangular lattice, and $\lim_{n\to\infty} \chi_{n+2}/\chi_n = \beta^2$ for the tetrahedral lattice.
- Bound on $\nu_n$ (p. 3, eq. (1.10)): $e^{-\alpha_5 n^{1/2}} \beta^n \le \nu_n \le \beta^n$ for a suitable $\alpha_5$.
- Fixed-endpoint walks $\gamma_n(Y)$ (p. 7, Remark): $\gamma_{n+m}(Y) \ge (1/4d)\gamma_m(Y)\cdot\eta_n$, so $(A_6/n) e^{-\alpha_4 n^{1/2}} \beta^n \le \gamma_n(Y) \le \chi_n \le e^{\alpha_1 n^{1/2}} \beta^n$ for large $n$ of the same parity as $\sum_{i=1}^d Y^{(i)}$, and ratio bounds analogous to (2.6) and (3.9) hold.
- Ratio bounds for $\nu_n$ (p. 7): $\nu_{n+4}/\nu_{n+2} \ge \nu_{n+2}/\nu_n - B_3/n$ (3.11) and $\nu_{n+2}/\nu_n \le \beta^2 + A_8 n^{-1/3}$ (3.12).
- Lower bounds on $\beta$ (p. 8, Remark): if $\beta_N$ is the positive solution of $\sum_{n=1}^N \lambda_n \beta_N^{-n} = 1$, then $\beta_N \le \beta$.
- Note added in proof (p. 10, fn. 11): in eq. (5.11) and the remainder of Lemma 5's proof, $\chi_{2n_1}$ should be replaced by $\sum_{k=0}^{2n_1} \chi_k$, since $r'' - r' \le 2n_1$ rather than $r'' - r' = 2n_1$.

## Methods / algorithms
1. **Local pattern replacement (Theorem 2, pp. 3–4):** Fix two paths $C_1$ (length 9) and $C_2$ (length 11) inside $D = [0, 3]^d$. Replacing an isolated occurrence $(C_1, D)$ in $w^n$ by $(C_2, D)$ maps $w^n \mapsto w^{n+2}$ with multiplicity $m_2(w^{n+2}) = m_2(w^n)+1$; weighting by $1/(m_2+1)$ and applying Theorem 1 + Schwarz's inequality gives $\phi_{n+2} \ge \phi_n - B_1/n$.
2. **Cube-filling & pattern theorem (Section 5, pp. 8–11):**
   - Lemma 3 constructs a space-filling SAW in $[0,b]^d$ and a connector inside $[-1,b+1]^d$ between any two boundary points.
   - Lemma 4 boosts $\liminf [\chi_n(0, F)/\chi_n]^{1/n} < 1$ to an exponential bound on walks with at most $a_1 n$ local occurrences $F(n_1)$ by blocking into $s$ subwalks of length $n_1$.
   - Lemma 5 proves that walks avoiding filled cubes $E$ are exponentially rare, by taking the maximal $k_0 \le (b+3)^d - 1$ of points occupied in $D''(r,c)$ and splicing in Lemma 3's cube-filling path on $a_5 n$ disjoint cubes to get a contradiction via Stirling's formula.
   - Theorem 1 repeats the splicing argument on walks that fill $D''(r,c)$ often but contain $(C, D)$ rarely, inserting $(C, D)$ inside $D''(r,c)$ at $a_9 n$ disjoint locations.

## Tables
None.

## Figures
- **Fig. 1 (p. 3)** — "The paths $C_1$ and $C_2$." *What it shows:* Two 2D lattice paths in $[0,3]^2$ from $(0,0)$ to $(3,0)$: $C_1$ (length 9, tracing the outer top boundary) and $C_2$ (length 11, with a 2-step downward detour at the top middle).
- **Fig. 2 (p. 6)** — "Construction of the polygon $g$ by regrouping the pieces I–IV of $v$ and $\tilde{v}$." *What it shows:* A 2D schematic for $n=5, k_0=6$ showing two walks $v$ (pieces I, II) and $\tilde{v}$ (pieces III, IV) cut at their extremal $X^{(2)}$-vertices $Z$ and $\tilde{Z}$ and reassembled into a closed self-avoiding polygon $g$ of length $4n+1$.

## Stated limitations, open problems, future work
- p. 2: $\lim_{n\to\infty} \chi_{n+1}/\chi_n = \beta$ (eq. (1.4)) "still seems to be open" on $\mathbb{Z}^d$.
- p. 2: Bounds (1.1)–(1.3) "still seem quite far from the true results" $\chi_n \approx A_1 n^{\alpha_2} \beta^n$ and $\gamma_{2n-1} \approx A_2 n^{\alpha_3} \beta^{2n}$.

## References worth following
- [3] M. E. Fisher and M. F. Sykes, Phys. Rev. 114, 45 (1959).
- [4] J. M. Hammersley, Proc. Cambridge Phil. Soc. 57, 516 (1961).
- [5] J. M. Hammersley, Quart. J. Math., Oxford, Ser. 2 12, 250 (1961).
- [6] J. M. Hammersley and D. J. A. Welsh, Quart. J. Math., Oxford, Ser. 2 13, 108 (1962).
- [8] N. G. de Bruijn and P. Erdős, Indag. Math. 13, 374 (1951).
- [10] A. M. Garsia, S. Orey, and E. Rodemich, Ill. J. Math. 6, 620 (1962).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 11 pages seen as page images; all equations, theorems, lemmas, and figure captions verified against page images.
- Note on parity convention: Kesten defines a polygon of length $n$ as a walk $w^n$ ($n$ steps, $n+1$ vertices) with $|X_n(w^n)| = 1$, so the closed loop has $n+1$ edges and $\gamma_n = 0$ for even $n$ (unlike modern convention where $n$ is the number of edges and $p_n = 0$ for odd $n$).
