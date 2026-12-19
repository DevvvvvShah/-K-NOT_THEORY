# BES18 — Knotting statistics for polygons in lattice tubes
- **Authors:** N. R. Beaton, J. W. Eng, C. E. Soteros
- **Venue / year / identifiers:** arXiv:1811.12581v1 [cond-mat.stat-mech] 30 Nov 2018 (dated December 3, 2018)
- **File:** papers/6_combinatorics_sap/Beaton-Eng-Soteros_2018_Knotting_statistics_polygons_lattice_tubes_1811.12581.pdf   **Pages:** 24
- **Text layer:** ok

## Abstract
We study several related models of self-avoiding polygons in a tubular subgraph of the simple cubic lattice, with a particular interest in the asymptotics of the knotting statistics. Polygons in a tube can be characterised by a finite transfer matrix, and this allows for the derivation of pattern theorems, calculation of growth rates and exact enumeration. We also develop a static Monte Carlo method which allows us to sample polygons of a given size directly from a chosen Boltzmann distribution.
Using these methods we accurately estimate the growth rates of unknotted polygons in the $2 \times 1 \times \infty$ and $3 \times 1 \times \infty$ tubes, and confirm that these are the same for any fixed knot-type $K$. We also confirm that the entropic exponent for unknots is the same as that of all polygons, and that the exponent for fixed knot-type $K$ depends only on the number of prime factors in the knot decomposition of $K$. For the simplest knot-types, this leads to a good approximation for the polygon size at which the probability of the given knot-type is maximized, and in some cases we are able to sample sufficiently long polygons to observe this numerically.

## Notation and conventions
- $\mathbb{T}_{L, M} \equiv \mathbb{T} = \{(x, y, z) \in \mathbb{Z}^3 : x \ge 0, 0 \le y \le L, 0 \le z \le M\}$: semi-infinite $L \times M$ tube in $\mathbb{Z}^3$ ($L \ge M \ge 0$) (pp. 4–5).
- $\mathcal{P}_{\mathbb{T}}$: set of self-avoiding polygons (SAPs) in $\mathbb{T}$ occupying at least one vertex in $x = 0$; $\mathcal{P}_{\mathbb{T}, n}$: $n$-edge polygons in $\mathcal{P}_{\mathbb{T}}$ ($n$ even); $p_{\mathbb{T}, n} = |\mathcal{P}_{\mathbb{T}, n}|$ (counted up to $x$-translation) (pp. 3–4).
- $s(\pi)$: span of $\pi \in \mathcal{P}_{\mathbb{T}}$ (maximal $x$-coordinate); $|\pi|$: number of edges; $p_{\mathbb{T}, n}(s)$: polygons in $\mathcal{P}_{\mathbb{T}, n}$ with span $s$; $q_{\mathbb{T}, s}(K)$: span-$s$ polygons in $\mathbb{T}$ of knot-type $K$ (counted up to $x$-translation) (pp. 4, 7).
- $W_{\mathbb{T}} = (L+1)(M+1)$: number of vertices in an integer cross-section plane $x = i \ge 0$ (p. 5).
- Hamiltonian polygons: occupy every vertex in an $s \times L \times M$ subtube; $p_{\mathbb{T}, n}^{\mathrm{H}}$ ($n = (s+1)W_{\mathbb{T}}$), $p_{\mathbb{T}, n}^{\mathrm{H}}(K)$ (pp. 5, 7).
- Fixed-edge model: $Z_{\mathbb{T}, n}(f) = \sum_{|\pi|=n} e^{f s(\pi)}$, $\mathbb{P}_n^{(\mathrm{ed}, f)}(\pi) = e^{f s(\pi)}/Z_{\mathbb{T}, n}(f)$, limiting free energy $\mathcal{F}_{\mathbb{T}}(f) = \lim_{n\to\infty} \frac{1}{n}\log Z_{\mathbb{T}, n}(f)$ (p. 4).
- Fixed-span model: $Q_{\mathbb{T}, s}(g) = \sum_n p_{\mathbb{T}, n}(s) e^{gn}$, $\mathbb{P}_s^{(\mathrm{sp}, g)}(\pi) = e^{g|\pi|}/Q_{\mathbb{T}, s}(g)$, limiting free energy $\mathcal{G}_{\mathbb{T}}(g) = \lim_{s\to\infty} \frac{1}{s}\log Q_{\mathbb{T}, s}(g)$ (pp. 5–6).
- Growth constants / free energies: $\mu_{\mathbb{T}}$ ($\kappa_{\mathbb{T}} = \log\mu_{\mathbb{T}} = \mathcal{F}_{\mathbb{T}}(0)$), $\nu_{\mathbb{T}}$ ($\chi_{\mathbb{T}} = \log\nu_{\mathbb{T}} = \mathcal{G}_{\mathbb{T}}(0)$), $\mu_{\mathbb{T}}^{\mathrm{H}}$ ($\kappa_{\mathbb{T}}^{\mathrm{H}} = \log\mu_{\mathbb{T}}^{\mathrm{H}}$), $\nu_{\mathbb{T}}^{\mathrm{H}}$ ($\chi_{\mathbb{T}}^{\mathrm{H}} = \log\nu_{\mathbb{T}}^{\mathrm{H}} = W_{\mathbb{T}}\kappa_{\mathbb{T}}^{\mathrm{H}}$); subscript $\mathbb{T}, 0_1$ for unknots (pp. 4–7).
- $f_K$: number of prime knot factors in the prime decomposition of $K$ ($f_{0_1} = 0$) (p. 2).
- $2$-section at $k + \tfrac{1}{2}$: $\pi$ intersects $x = k + \tfrac{1}{2}$ in exactly 2 points; partitions $\pi$ into start, proper, and end *connect-sum patterns* (p. 7).
- $1$-pattern, $s$-pattern, *full* $s$-pattern ($(s-1)W_{\mathbb{T}}$ vertices), *Hamiltonian* $s$-pattern (pp. 11–12).

## Numbered statements
- **Lemma 1 (Alm and Janson [43]) (p. 13).** (quoted) Let $i$ and $j$ represent proper $1$-patterns such that $j$ can follow $i$. Let $\mathsf{p}_{ij}^{\mathrm{ed}}(n)$ be the probability that an occurrence of $i$ in a uniformly random polygon of length $n$ is followed by $j$. Then as $n \to \infty$, $\mathsf{p}_{ij}^{\mathrm{ed}}(n) \to \mathsf{p}_{ij}^{\mathrm{ed}} = x_0^{|j|} \xi_j / \xi_i$ (eq. 38), where $x_0$ is the smallest positive real $x$ making the spectral radius $\rho(\mathbf{M}(\log x)) = 1$ and $\xi$ ($\eta$) is its right (left) eigenvector. Furthermore, for a sequence $P = (\pi_1, \dots, \pi_b)$, $\mathsf{p}_P^{\mathrm{ed}}(n) \to \eta_{\pi_1} x_0^{|\pi_2|+\dots+|\pi_b|} \xi_{\pi_b}$ (eq. 39).
- **Lemma 2 (p. 13).** (proved here / adapted from Lemma 1) Let $i$ and $j$ represent proper $1$-patterns such that $j$ can follow $i$. Let $\mathsf{p}_{ij}^{\mathrm{sp}}(s)$ be the probability that an occurrence of $i$ in a uniformly random polygon of span $s$ is followed by $j$. Then as $s \to \infty$, $\mathsf{p}_{ij}^{\mathrm{sp}}(s) \to \mathsf{p}_{ij}^{\mathrm{sp}} = \lambda^{-1} \zeta_j / \zeta_i$ (eq. 40), where $\lambda$ is the dominant eigenvalue of $\mathbf{M}(0)$ and $\zeta$ its right eigenvector.

## Key equations and quantitative claims outside numbered statements
- **Quoted full-lattice asymptotics (p. 2):** $\mathbb{P}_n(K) \sim A_K (n - \Delta N(K))^{m(K)} \exp(-(n - \Delta N(K))/N_K)$ (eq. 1, [14–16]); $p_n(K) \sim C_K \mu_{0_1}^n n^{\alpha_{0_1}-3+f_K}$ (eq. 2); $p_n \sim C \mu^n n^{\alpha-3}$ (eq. 3, $\mu > \mu_{0_1}$ [7]); $\mathbb{P}_n(K) \sim A_K (n - \Delta N(K))^{f_K} \exp[-(n - \Delta N(K))(\log\mu - \log\mu_{0_1})]$ (eq. 4).
- **Quoted tube asymptotics (p. 3):** $p_{\mathbb{T}, n} \sim C_{\mathbb{T}} \mu_{\mathbb{T}}^n$ (eq. 6, [33]); for $\mathbb{T} = 2\times 1\times\infty$ and $K$ a 2-bridge knot with unknotting number 1 or connect-sum thereof, $B_K p_{\mathbb{T}, n}(0_1) n^{f_K} \le p_{\mathbb{T}, n}(K) \le D_K p_{\mathbb{T}, n}(0_1) n^{f_K}$ for $n$ sufficiently large (eq. 7, [35]). Conjectured: $p_{\mathbb{T}, n}(K) \sim C_{\mathbb{T}, K} n^{f_K} \mu_{\mathbb{T}, 0_1}^n$ (eq. 8) and $p_{\mathbb{T}, n}(0_1) \sim C_{\mathbb{T}, 0_1} \mu_{\mathbb{T}, 0_1}^n$ (eq. 9).
- **Rigorous tube free energy & pattern theorems (pp. 4–7):**
  - $\kappa_{\mathbb{T}} = \log\mu_{\mathbb{T}} < \lim_{n\to\infty} n^{-1}\log c_{\mathbb{T}, n} < \log\mu$ (eq. 12, [38, 28]).
  - $\max\{f/2, f/W_{\mathbb{T}} + \kappa_{\mathbb{T}}^{\mathrm{H}}\} \le \mathcal{F}_{\mathbb{T}}(f) \le \max\{f/W_{\mathbb{T}}, f/2\} + \mathcal{F}_{\mathbb{T}}(0)$ (eq. 14, [36]); $\lim_{f\to-\infty}\mathcal{F}_{\mathbb{T}}(f) = \beta_{\mathbb{T}}^{\mathrm{F}}/W_{\mathbb{T}} = \kappa_{\mathbb{T}}^{\mathrm{H}}$ for $5 \ge L \ge M \ge 0$ (eq. 15, [36]).
  - Pattern theorems (eqs. 21–23): $\mathcal{F}_{\mathbb{T}}(f; P, \epsilon_P) < \mathcal{F}_{\mathbb{T}}(f)$, $\mathcal{G}_{\mathbb{T}}(g; P, \tilde{\epsilon}_P) < \mathcal{G}_{\mathbb{T}}(g)$, $\limsup p_{\mathbb{T}, n}^{\mathrm{H}}(P, \hat{\epsilon}_P n) < \kappa_{\mathbb{T}}^{\mathrm{H}}$.
  - Unknot growth rates strictly smaller: $\kappa_{\mathbb{T}, 0_1} < \kappa_{\mathbb{T}}$, $\chi_{\mathbb{T}, 0_1} < \chi_{\mathbb{T}}$, $\kappa_{\mathbb{T}, 0_1}^{\mathrm{H}} < \kappa_{\mathbb{T}}^{\mathrm{H}}$ (eqs. 24–26, [41, 37, 40]).
- **Numerical comparison in $3 \times 1$ tube (p. 10, eqs. 27–29):**
  - Fixed-edge: $\log(\mu_{\mathbb{T}, 0_1}/\mu_{\mathbb{T}}) \approx -1.2 \times 10^{-7}$ (average edge density $\approx 4.11$).
  - Fixed-span: $\frac{1}{\langle O_{\mathbb{T}} \rangle}\log(\nu_{\mathbb{T}, 0_1}/\nu_{\mathbb{T}}) \approx -2.1 \times 10^{-5}$ ($\langle O_{\mathbb{T}} \rangle \approx 6.52$).
  - Hamiltonian: $\frac{1}{W_{\mathbb{T}}}\log(\nu_{\mathbb{T}, 0_1}^{\mathrm{H}}/\nu_{\mathbb{T}}^{\mathrm{H}}) \approx -8.9 \times 10^{-5}$ ($W_{\mathbb{T}} = 8$).
- **Numerical fits for unknot survival (pp. 15–17):**
  - $2\times 1$ Hamiltonian: $\log \mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1) \sim (-2.86753 \times 10^{-5} \pm 7.105 \times 10^{-9}) s + (1.81581 \times 10^{-4} \pm 3.372 \times 10^{-6})$ (no power-law correction needed).
  - $2\times 1$ fixed-span: $\log \mathbb{P}_s(0_1) \sim (-8.12115 \times 10^{-7}) s + 6.08976 \times 10^{-6}$ (Fig. 4(b)).
  - $3\times 1$ Hamiltonian: $\log \mathbb{P}_s^{\mathrm{H}}(0_1) \sim -0.000713454 s + 0.00270807$ (Fig. 5(a)).
  - $3\times 1$ fixed-span: $\log \mathbb{P}_s(0_1) \sim -0.000140075 s + 0.00063913$ (Fig. 5(b)).
  - $\log(\mu_{\mathbb{T}, 0_1}^{\mathrm{H}}/\mu_{\mathbb{T}}^{\mathrm{H}}) \approx -4.77922 \times 10^{-6}$ ($2\times 1$), $-8.91818 \times 10^{-5}$ ($3\times 1$) (eq. 45), compared to $\mathbb{Z}^3$ estimate $\log(\mu_{0_1}/\mu) = (-4.15 \pm 0.32)\times 10^{-6}$ [19] (eq. 44).
  - With $\langle O_{\mathbb{T}} \rangle = 4.8865$ ($2\times 1$) and $6.5244$ ($3\times 1$), $\frac{1}{\langle O_{\mathbb{T}} \rangle}\log(\nu_{\mathbb{T}, 0_1}/\nu_{\mathbb{T}}) \approx -1.6620 \times 10^{-7}$ ($2\times 1$) and $-2.1469 \times 10^{-5}$ ($3\times 1$) (eq. 46).
- **Entropic exponent fits for $k$-factor knots in $3\times 1$ (p. 18, Fig. 8):**
  - Log-log slopes of $\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(k\text{-factor})/\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$ for $s \ge 1000$: $1.00002$ ($k=1$), $2.00865$ ($k=2$), $3.02006$ ($k=3$).
  - Fixed-span slopes: $1.00012$ ($k=1$), $2.00284$ ($k=2$), $3.02684$ ($k=3$).
  - Peak location formula: $M_{\mathbb{T}}(K) \equiv -f_K / \log(\nu_{\mathbb{T}, 0_1}/\nu_{\mathbb{T}})$ (eq. 49).

## Methods / algorithms
1. **Transfer matrix construction (pp. 11–12):** Partition span-$s$ polygons at half-integer $x$-planes into start, proper, and end $1$-patterns; form $\mathbf{M}(g)$, $\mathbf{S}(g)$, $\mathbf{E}(g)$ (eq. 32). Growth constants $\nu_{\mathbb{T}}, \nu_{\mathbb{T}}^{\mathrm{H}}$ are dominant eigenvalues of $\mathbf{M}(0), \mathbf{M}^{\mathrm{H}}(0)$.
2. **Static Monte Carlo (Alm–Janson) sampling (pp. 13–14):** Sample i.i.d. span-$s$ polygons ($g=0$) by choosing $\pi_0$ uniformly among $S$ start $1$-patterns, accepting $\pi_1 \propto \zeta_{\pi_1}$ with rejection probability $r_1(\pi_0)$ (eq. 42), stepping $\pi_i$ with Markov transition $\mathsf{p}_{\pi_{i-1}, \pi_i}^{\mathrm{sp}} = \lambda^{-1}\zeta_{\pi_i}/\zeta_{\pi_{i-1}}$ for $i=2,\dots,s-1$, and accepting end pattern $\pi_s$ with rejection probability $r_s(\pi_{s-1})$.
3. **Knot-type determination (pp. 14–15):** Cut polygons at all $2$-sections into $p = O(s)$ connect-sum pieces; discard pieces of length $< 24$ (necessarily unknots [44]); shrink remaining pieces with length-decreasing BFACF moves (unconfined) and discard if $< 24$; identify remaining pieces via KnotPlot [46] polynomial invariants.

## Tables
- **Table 1 (p. 8)** — "Numbers of trefoil patterns of smallest spans in the $2 \times 1$ and $3 \times 1$ tubes, for all and Hamiltonian polygons"

| Tube Size | Span | Count | Ham. Count | Full Count |
|---|---|---|---|---|
| $2 \times 1$ | 5 | 116 | 32 | 36 |
| $2 \times 1$ | 6 | 5,888 | 748 | 788 |
| $2 \times 1$ | 7 | 156,224 | 9,408 | 9,928 |
| $3 \times 1$ | 3 | 1,964 | 232 | 276 |
| $3 \times 1$ | 4 | 792,256 | 19,016 | 22,888 |

- **Table 2 (p. 9)** — "SAP generation results."

| Tube | Span | Total | $3_1^+$ | $3_1^-$ | $4_1$ |
|---|---|---|---|---|---|
| $2 \times 1$ | 1 | 219 | 0 | 0 | 0 |
| $2 \times 1$ | 2 | 7,631 | 0 | 0 | 0 |
| $2 \times 1$ | 3 | 264,543 | 0 | 0 | 0 |
| $2 \times 1$ | 4 | 9,101,347 | 0 | 0 | 0 |
| $2 \times 1$ | 5 | 312,733,719 | 0 | 0 | 0 |
| $2 \times 1$ | 6 | 10,745,324,481 | 1,832 | 1,832 | 0 |
| $3 \times 1$ | 1 | 1,528 | 0 | 0 | 0 |
| $3 \times 1$ | 2 | 277,400 | 0 | 0 | 0 |
| $3 \times 1$ | 3 | 47,368,928 | 598 | 598 | 0 |
| $3 \times 1$ | 4 | 7,863,265,372 | 382,257 | 382,257 | 36 |
| $4 \times 1$ | 1 | 10,197 | 0 | 0 | 0 |
| $4 \times 1$ | 2 | 9,633,793 | 0 | 0 | 0 |
| $4 \times 1$ | 3 | 7,939,543,353 | 383,543 | 383,543 | 36 |
| $2 \times 2$ | 1 | 8,052 | 0 | 0 | 0 |
| $2 \times 2$ | 2 | 3,410,348 | 0 | 0 | 0 |
| $2 \times 2$ | 3 | 1,430,358,664 | 4,182 | 4,182 | 0 |

- **Table 3 (p. 10)** — "Hamiltonian SAP generation results."

| Tube | Span | Total | $3_1^+$ | $3_1^-$ | $4_1$ | $5_1^+$ | $5_1^-$ | $5_2^+$ | $5_2^-$ | $6_1^+$ | $6_1^-$ | $3_1^+\#3_1^-$ | $8_{19}^+$ | $8_{19}^-$ |
|---|---|---|---|---|---|---|---|---|---|---|---|---|---|---|
| $2 \times 1$ | 1 | 22 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 2 | 324 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 3 | 4,580 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 4 | 64,558 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 5 | 908,452 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 6 | 12,788,368 | 144 | 144 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 7 | 180,011,762 | 4,302 | 4,302 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 1$ | 8 | 2,533,935,102 | 96,620 | 96,620 | 72 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $3 \times 1$ | 1 | 82 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $3 \times 1$ | 2 | 4,580 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $3 \times 1$ | 3 | 232,908 | 58 | 58 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $3 \times 1$ | 4 | 11,636,834 | 5,710 | 5,710 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $3 \times 1$ | 5 | 578,377,118 | 458,980 | 458,980 | 3,216 | 32 | 32 | 70 | 70 | 2 | 2 | 36 | 0 | 0 |
| $4 \times 1$ | 1 | 306 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $4 \times 1$ | 2 | 64,558 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $4 \times 1$ | 3 | 11,636,834 | 5,710 | 5,710 | 16 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $4 \times 1$ | 4 | 2,040,327,632 | 2,264,820 | 2,264,820 | 35,816 | 3,148 | 3,148 | 8 | 8 | 0 | 0 | 0 | 4 | 4 |
| $2 \times 2$ | 1 | 324 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 2$ | 2 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 2$ | 3 | 3,918,744 | 96 | 96 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |
| $2 \times 2$ | 4 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 | 0 |

- **Table 4 (p. 15)** — "Growth rates for all and Hamiltonian polygons in the $2 \times 1$ and $3 \times 1$ tubes, counted by span."

| Tube Size | $\chi_{\mathbb{T}}$ | $\nu_{\mathbb{T}}$ | $\chi_{\mathbb{T}}^{\mathrm{H}}$ | $\nu_{\mathbb{T}}^{\mathrm{H}}$ |
|---|---|---|---|---|
| $2 \times 1$ | 3.53689835537159142 | 34.3601806741352594 | 2.644502344846937 | 14.07643812777425 |
| $3 \times 1$ | 5.10696921077147344 | 165.1690030762774319 | 3.904865602438742 | 49.643407510907971 |

- **Table 5 (p. 16)** — "Growth rates for all and Hamiltonian unknotted polygons in the $2 \times 1$ and $3 \times 1$ tubes, counted by span. Errors are expected to be confined to the last digit."

| Tube Size | $\nu_{\mathbb{T}, 0_1}$ | $\nu_{\mathbb{T}, 0_1}^{\mathrm{H}}$ |
|---|---|---|
| $2 \times 1$ | 34.3601527 | 14.0760345 |
| $3 \times 1$ | 165.14587 | 49.6080 |

- **Table 6 (p. 19)** — "Approximate values for $M_{\mathbb{T}}(K)$ and $M_{\mathbb{T}}^{\mathrm{H}}(K)$."

| Tube Size | $M_{\mathbb{T}}(K)$ | $M_{\mathbb{T}}^{\mathrm{H}}(K)$ |
|---|---|---|
| $2 \times 1$ | $(1.23 \times 10^6) f_K$ | $34900 f_K$ |
| $3 \times 1$ | $7140 f_K$ | $1400 f_K$ |

- **Table 7 (p. 21)** — "Estimates of amplitude ratios for $4$- and $5$-crossing prime knots in tubes. Insufficient data was available for useful estimates for all polygons in the $2 \times 1$ tube. Also included are estimates for the full lattice from [20]."

| Model | $C_{4_1}/C_{3_1}$ | $C_{5_1}/C_{3_1}$ | $C_{5_2}/C_{3_1}$ |
|---|---|---|---|
| $2 \times 1$ Ham. | 0.0035 | 0.00011 | $8 \times 10^{-5}$ |
| $3 \times 1$ Ham. | 0.020 | 0.0040 | 0.0026 |
| $3 \times 1$ | 0.008 | 0.0008 | 0.00045 |
| Full lattice | 0.036 | 0.0025 | 0.0036 |

## Figures
- **Figure 1 (p. 5)** — "A $36$-edge polygon $\pi$ that fits inside $\mathbb{T}_{L,M}$ with $L \ge 2$ and $M \ge 1$; the tube extends without bound to the right and the span $s(\pi) = 6$. The locations of the two pairs of vertical red lines divide the polygon into connect-sum patterns; in this example, the polygon can be decomposed into a start unknot pattern on the left, a proper connect-sum trefoil knot pattern in the middle, and an end unknot pattern on the right." *What it shows:* Perspective lattice diagram of a 36-edge polygon in a $2\times 1$ subtube with two $2$-sections marked by red vertical lines.
- **Figure 2 (p. 7)** — "A minimal-size Hamiltonian connect-sum trefoil pattern in the $2 \times 1$ tube. This is one of the $32$ counted in the first row of Table 1." *What it shows:* Perspective lattice diagram of a span-5 Hamiltonian proper connect-sum trefoil pattern in $\mathbb{T}_{2,1}$.
- **Figure 3 (p. 9)** — "Log scale plot of the probabilities of the smallest trefoil patterns in the $3 \times 1$ tube, as functions of $f$ (blue) and $-g$ (red)." *What it shows:* Monotonically decreasing curves on a log scale from a horizontal green line ($\sim 10^{-5}$, Hamiltonian limit) as $f$ and $-g$ increase from $-10$ to $10$, with $-g$ dropping much faster (down to $< 10^{-40}$ by $-g \approx 7$).
- **Figure 4 (p. 15)** — "Plots of (a) $\log \mathbb{P}_s^{\mathrm{H}}(0_1)$ and (b) $\log \mathbb{P}_{\mathbb{T}, s}^{(\mathrm{sp})}(0_1)$ against $s$ (span) for the $\mathbb{T} = 2 \times 1$ tube, together with a linear best fits." *What it shows:* Linear decay of $\log \mathbb{P}(0_1)$ vs $s \in [0, 1500]$, with slopes $-2.86753\times 10^{-5}$ (a) and $-8.12115\times 10^{-7}$ (b).
- **Figure 5 (p. 16)** — "Plots of (a) $\log \mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$ and (b) $\log \mathbb{P}_{\mathbb{T}, s}^{(\mathrm{sp})}(0_1)$ against $s$ (span) for the $\mathbb{T} = 3 \times 1$ tube, together with a linear best fits." *What it shows:* Linear decay up to $s = 5000$ (a, slope $-0.000713454$) and $s = 8000$ (b, slope $-0.000140075$).
- **Figure 6 (p. 17)** — "(a) A plot of $\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(3_1)/\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$ and $\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(4_1)/\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$ in the $2 \times 1$ tube, with the latter scaled by a constant factor for clarity. (b) A plot of $\mathbb{P}_{\mathbb{T}, s}^{(\mathrm{sp})}(3_1)/\mathbb{P}_{\mathbb{T}, s}^{(\mathrm{sp})}(0_1)$ in the $2 \times 1$ tube." *What it shows:* Straight lines through the origin up to $s = 1500$, confirming $s^{f_K}$ with $f_K = 1$ and $\Delta N(K) \approx 0$.
- **Figure 7 (p. 18)** — "(a) A plot of $\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(K)/\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$ for $K = 3_1, 4_1, 5_1$ and $5_2$ in the $3 \times 1$ tube, scaled by constant factors for clarity. (b) The corresponding plots for all polygons in the fixed-span model." *What it shows:* Linear growth with $s$ up to $s = 5000$ (a) and $s = 8000$ (b), with small error bars except at largest $s$ for $5$-crossing knots.
- **Figure 8 (p. 18)** — "(a) A log-log plot of $\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(k\text{ factor knot})/\mathbb{P}_{\mathbb{T}, s}^{\mathrm{H}}(0_1)$, for $k = 1, 2, 3$ in the $3 \times 1$ tube, together with straight line fits to the last few points (spans $\ge 1000$). (b) The corresponding plots for all polygons in the fixed-span model." *What it shows:* Three parallel-stepped lines on a log-log plot with slopes $\approx 1.00, 2.01, 3.02$ (a) and $1.00, 2.00, 3.03$ (b).
- **Figure 9 (p. 19)** — "Plots of (a) $\mathbb{P}_{\mathbb{T}}^{\mathrm{H}}(K)$ and (b) $\mathbb{P}_{\mathbb{T}}(K)$ for various prime knot types in the $3 \times 1$ tube, scaled by constant factors. The vertical lines at (a) $1400$ and (b) $7140$ indicate the predicted locations of the maxima, as per Table 6." *What it shows:* Unimodal probability curves peaking at the predicted vertical lines $s = 1400$ (a) and $s = 7140$ (b).
- **Figure 10 (p. 20)** — "Plots of (a) $\mathbb{P}_{\mathbb{T}}^{\mathrm{H}}(K)$ and (b) $\mathbb{P}_{\mathbb{T}}(K)$ for various $2$-factor knot types in the $3 \times 1$ tube, scaled by constants." *What it shows:* Curves for $3_1\#3_1$, $3_1\#4_1$, $4_1\#4_1$ peaking near $s \approx 2800$ in (a) and still rising toward $s \approx 14280$ in (b).
- **Figure 11 (p. 20)** — "Plots of (a) $\mathbb{P}_{\mathbb{T}}^{\mathrm{H}}(k\text{ factor knot})$ and (b) $\mathbb{P}_{\mathbb{T}}(k\text{ factor knot})$ for $k = 1, 2, 3$ in the $3 \times 1$ tube." *What it shows:* Unscaled $k$-factor probability curves peaking near $1400, 2800, 4200$ in (a) and $7140$ ($k=1$) in (b).

## Stated limitations, open problems, future work
- p. 16: Unlike $\nu_{\mathbb{T}}$ and $\nu_{\mathbb{T}}^{\mathrm{H}}$, it is unknown whether $\nu_{\mathbb{T}, 0_1}$ or $\nu_{\mathbb{T}, 0_1}^{\mathrm{H}}$ are algebraic numbers.
- p. 21: Transfer matrix size grows extremely quickly with tube size, limiting the static Monte Carlo method to very small tubes; PERM-based slice-by-slice growth algorithms are under investigation.
- p. 21: Whether amplitude ratios in fixed-span or Hamiltonian ensembles approach full-lattice values as tube size increases is unclear.

## References worth following
- [20] E. J. Janse van Rensburg, A. Rechnitzer, *On the universality of knot probability ratios*, J. Phys. A: Math. Theor. 44 (2011), 162002.
- [33] C. E. Soteros, *Knots in graphs in subsets of $\mathbb{Z}^3$*, IMA Vol. Math. Appl. 103 (1998), 101–133.
- [34] N. R. Beaton, J. W. Eng, K. Ishihara, K. Shimokawa, C. E. Soteros, *Characterising knotting properties of polymers in nanochannels*, Soft Matter 14 (2018), 5775–5785.
- [35] M. Atapour, N. R. Beaton, J. W. Eng, K. Ishihara, K. Shimokawa, C. E. Soteros, M. Vazquez, *Unknotting operations on 4-plat diagrams and the entanglement statistics of polygons in a lattice tube*, in preparation (= BIAEVSS22).
- [36] N. R. Beaton, J. W. Eng, C. E. Soteros, *Polygons in restricted geometries subjected to infinite forces*, J. Phys. A: Math. Theor. 49 (2016), 424002.
- [43] S. E. Alm, S. Janson, *Random self-avoiding walks on one-dimensional lattices*, Comm. Stats. Stochastic Models 6 (1990), 169–212.
- [47] K. Ishihara et al., *Bounds for minimum step number of knots confined to tubes in the simple cubic lattice*, J. Phys. A: Math. Theor. 50 (2017), 215601.

## Extraction notes
- All 24 pages read and verified against page images.
- All 7 tables verified cell by cell against page images.
- ⚠ In Fig. 5(a) (p. 16), the plot legend prints `-000713454s + 0.00270807` (missing decimal point for `-0.000713454s`).
- ⚠ In Table 3 (p. 10), the header for the last two columns prints `8_19` and `8^-_19` (chiral pair of $8_{19}$).
- No figures rendered (no renderer available in sandbox).
