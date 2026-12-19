# CDSSU26 — Random knotting in very long off-lattice self-avoiding polygons
- **Authors:** Jason Cantarella (University of Georgia), Tetsuo Deguchi (Ochanomizu University), Henrik Schumacher (RWTH Aachen University), Clayton Shonkwiler (Colorado State University), Erica Uehara (Kyoto University)
- **Venue / year / identifiers:** arXiv:2601.04102v1 [cond-mat.stat-mech], 7 Jan 2026 (Dated: January 8, 2026)
- **File:** papers/6_combinatorics_sap/Cantarella-Deguchi-Schumacher-Shonkwiler-Uehara_2026_Random_knotting_long_SAPs_2601.04102.pdf   **Pages:** 12
- **Text layer:** ok (verified against page images pp. 1–12)

## Abstract
We present experimental results on knotting in off-lattice self-avoiding polygons in the bead-chain model. Using Clisby's tree data structure and the scale-free pivot algorithm, for each $k$ between $10$ and $27$ we generated $2^{43-k}$ polygons of size $n = 2^k$. Using a new knot diagram simplification and invariant-free knot classification code, we were able to determine the precise knot type of each polygon. The results show that the number of prime summands of knot type $K$ in a random $n$-gon is very well described by a Poisson distribution. We estimate the characteristic length of knotting as $656\,500 \pm 2500$. We use the count of summands for large $n$ to measure knotting rates and amplitude ratios of knot probabilities more accurately than previous experiments. Our calculations agree quite well with previous on-lattice computations, and support both knot localization and the knot entropy conjecture.

## Notation and conventions
- Model: off-lattice "string of pearls" / "bead-chain" / "bead-necklace" self-avoiding polygon of $n$ vertices $v_1, \dots, v_n$: interior-disjoint unit-diameter spheres centered at $v_1, \dots, v_n$ where consecutive spheres $(v_i, v_{i+1})$ and $(v_n, v_1)$ are tangent (pp. 1, 3, 12 fn. [36]).
- $m_K^n$: number of prime summands of knot type $K$ in an $n$-gon; $\lambda_K(n) = \mathbb{E}[m_K^n]$; $R_K(n) = \lambda_K(n)/n$ (rate of production of summands of type $K$ per edge) (p. 2).
- Chiral knots are grouped with their mirror images (e.g. $3_1 / 3_1^m$) in all statistical analyses (p. 4).
- $P_{0_1}(n)$: probability of an unknot; $P_{\bar{K}}(n)$: probability of knot type $\bar{K}$ (prime or composite, with $m(\bar{K})$ prime factors, $m(0_1) = 0$) (p. 2).
- Knot entropy conjecture parameters (eqs. (4)–(5), p. 2):
  $P_{\bar{K}}(n) \approx C_{\bar{K}} n^{m(\bar{K})} P_{0_1}(n) (1 + \beta_{\bar{K}} n^{-\Delta} + \gamma_{\bar{K}} n^{-1})$, with $P_{0_1}(n) \approx A_{0_1} n^{\alpha_{0_1}} \mu_{0_1}^n$, characteristic length $N_{0_1} = n_0 := -1/\log \mu_{0_1}$ (pp. 2–3, 8).
- Total variation distance: $\operatorname{TV}(p_1, p_2) = \sum_m |p_1(m) - p_2(m)|$ (p. 6, Fig. 3 caption; note this is $2\times$ the standard $\frac{1}{2}\ell_1$ definition).

## Numbered statements
None (experimental/computational paper; Poisson model, knot entropy conjecture, and finite-size scaling equations are numbered (1)–(7) on pp. 2–3).

## Key equations and quantitative claims outside numbered statements
- Dataset size (pp. 1, 3, 4): for each $k \in \{10, 11, \dots, 27\}$, generated $2^{43-k}$ polygons of $n = 2^k$ edges ($\ge 2^{43} \approx 8.8 \times 10^{12}$ edges per $k$; $\approx 1.72 \times 10^{10}$ polygons total; $\approx 2.5 \times 10^8$ prime summands identified).
- Acceptance probability of polygonal fold move (p. 4): measured $\approx 0.63\, n^{-0.057}$.
- Complexity of $2^{27}$-gon projections (p. 4): average $\approx 2^{25}$ crossings; Clisby's tree requires $\approx 30\text{ GB}$ RAM for $2^{27}$-gons.
- Knot classification (p. 4): all but 17 of the $\approx 2.5 \times 10^8$ prime summands simplified to $\le 13$ crossings and were classified without invariants by diagram matching; the remaining 17 were hyperbolic and classified via `SnapPy`. Most complex summands observed: $16a_{61\,059}$ and $16n_{521\,027}$.
- Poisson approximation (pp. 3, 5–6):
  - $P(m_K^n = m) \approx (\lambda_K(n))^m e^{-\lambda_K(n)} / m!$ (eq. (1), p. 2).
  - Example: $\lambda_{3_1}(2^{27}) \approx 193.82 \pm 0.09$ (standard error, p. 3). Maximum relative standard error in $\lambda_K(n)$ across all analyzed $(K, n)$ is $< 3\%$ (p. 5).
  - $\operatorname{TV} < 0.01$ almost everywhere, up to $0.03$ for largest $n$ on $3_1/3_1^m$ and $4_1$; Pearson's $\chi^2$ test does not reject Poisson at $p = 0.05$ for $3_1/3_1^m$ ($2^{23} \le n \le 2^{27}$) and $4_1$ ($2^{18} \le n \le 2^{27}$) (pp. 5–7).
- Characteristic length of knotting (pp. 1, 3, 8):
  - $R_{\text{complex}}(n) := \sum_{K : \operatorname{cr}(K) > 6} R_K(n) < 10^{-8}$ for $2^{10} \le n \le 2^{21}$ (p. 8).
  - Estimated characteristic length $n_0 = 1/\sum_K C_K = 656\,500 \pm 2500$ (p. 1, 3, 8; compared to earlier $\approx 800\,000$ from $n \le 1000$ [14]).
  - No unknotted SAPs observed for $n > 2^{23}$ (p. 8).
- Finite-size scaling of $R_K(n)$ (pp. 3, 7, 9): $R_K(n) \approx C_K (1 + \beta_K n^{-\Delta} + \gamma_K n^{-1})$ (eq. (7)) with $\Delta = 0.5$ fits with adjusted $R^2 \ge 0.99962$ for all 7 prime knots with $\le 6$ crossings (Table II).
- Amplitude ratios $C_K / C_{K'}$ (p. 7, Table I): comparable to on-lattice SC/FCC/BCC estimates from Baiesi, Orlandini, Stella [52] and Janse van Rensburg, Rechnitzer [33], supporting universality across off-lattice and lattice models.

## Methods / algorithms
1. **Scale-free polygonal fold Markov chain (p. 4, `polyfold` [44]):**
   - Pick vertex $v_i$ uniformly; sample $x \sim \text{Uniform}[1, \log_2 n]$ and round $2^x$ to integer $k$; mobile arc = edges between $v_i$ and $v_{i\pm k}$.
   - Apply a uniform rotation around line $(v_i, v_{i\pm k})$ or reflection across a plane containing $(v_i, v_{i\pm k})$; accept if self-avoiding.
   - Burn in for $20n$ attempted steps; sample every $n/30$ attempted steps across 64 parallel chains (128 chains for $n = 2^{27}$), using Clisby's tree ($O(\log n)$ fold & collision check).
2. **Diagram simplification & knot identification (p. 4, `Knoodle` [44, 47]):**
   - Compute planar diagram code using Kahan's exact $2\times 2$ determinant algorithm [45, 46].
   - Iteratively apply pass-reduction moves (rerouting over-crossing arcs in $O(1)$ time/memory per move, roughly $O(n)$ total) and split 2-arc connect summands; if needed, re-embed as a lattice curve and rotate.
   - Match $\le 13$-crossing diagrams against a precomputed table [48]; identify $>13$-crossing diagrams via `SnapPy`.
3. **Statistical estimation (p. 5):** Geyer's IPS estimator [50] per chain, combined across independent parallel chains.

## Tables
- **Table I (p. 7)** — "This table gives the amplitude ratios $C_K / C_{K'}$, where $K$ is constant on rows, and $K'$ is constant on columns. Our data appears in the columns marked (new), the columns marked BOS contain simple cubic lattice data for $n$ up to 200 000 from Baiesi, Orlandini, and Stella [52]. The columns marked JvRR contain data for $n$ up to 512 on the SCC, FCC, and BCC lattices from Janse van Rensburg and Rechnitzer [33]. The fact that our data is comparable to these lattice studies supports the idea that the bead-chain and lattice models all belong to the same universality class."

| $-/-$ | $4_1$ (new) | $4_1$ BOS | $4_1$ JvRR | $5_1/5_1^m$ (new) | $5_1/5_1^m$ BOS | $5_1/5_1^m$ JvRR | $5_2/5_2^m$ (new) | $5_2/5_2^m$ BOS | $5_2/5_2^m$ JvRR | $6_1/6_1^m$ (new) | $6_1/6_1^m$ BOS | $6_2/6_2^m$ (new) | $6_2/6_2^m$ BOS | $6_3$ (new) | $6_3$ BOS |
|---|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $3_1/3_1^m$ | 22.9 | 22.12 | 28 | 248 | 197 | 400 | 156 | 140 | 280 | 1770 | 2633 | 2050 | 1668 | 4140 | 2677 |
| $4_1$ | - | - | - | 10.8 | 8.89 | 15 | 6.78 | 6.33 | 9 | 77.2 | 119 | 89.4 | 75.4 | 180 | 121 |
| $5_1/5_1^m$ | - | - | - | - | - | - | 0.626 | 0.712 | 0.67 | 7.13 | 13.39 | 8.25 | 8.48 | 16.7 | 13.61 |
| $5_2/5_2^m$ | - | - | - | - | - | - | - | - | - | 11.4 | 18.08 | 13.2 | 11.9 | 26.6 | 19.12 |
| $6_1/6_1^m$ | - | - | - | - | - | - | - | - | - | - | - | 1.16 | 0.63 | 2.34 | 1.01 |
| $6_2/6_2^m$ | - | - | - | - | - | - | - | - | - | - | - | - | - | 2.02 | 1.60 |

- **Table II (p. 9)** — "This table shows our final values for the amplitude $C_K$ and the finite-size correction coefficients $\beta_K$ and $\gamma_K$ computed by fitting the observed rate of knotting $R_K(n)$ from our dataset to (7). The last column shows the adjusted $R^2$ value for the fit to $R_K(n)$ rate as a function of $n$. These fits are extremely good. In parentheses, we see the corresponding values predicted by fitting (3) to our much more limited data on $P_K(n)$, with the last column showing the adjusted $R^2$ for the fit to $P_K(n)$. For the trefoil, these agree quite well. In the remaining cases, we think that the $R_K(n)$ predictions are more accurate, as we have data for much larger $n$ in these cases."

| $K$ | $C_K$ ($R_K$ fit) | $C_K$ ($P_K$ fit) | $\beta_K$ ($R_K$ fit) | $\beta_K$ ($P_K$ fit) | $\gamma_K$ ($R_K$ fit) | $\gamma_K$ ($P_K$ fit) | adj. $R^2$ ($R_K$) | adj. $R^2$ ($P_K$) |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| $3_1/3_1^m$ | $1.44\times 10^{-6}$ | $(1.44\times 10^{-6})$ | $9.85$ | $(8.36)$ | $-668.$ | $(-584.)$ | $1.$ | $(0.99991)$ |
| $4_1$ | $6.27\times 10^{-8}$ | $(6.71\times 10^{-8})$ | $19.4$ | $(-8.94)$ | $-2390.$ | $(-424.)$ | $0.99999$ | $(0.99837)$ |
| $5_1/5_1^m$ | $5.79\times 10^{-9}$ | $(6.53\times 10^{-9})$ | $17.1$ | $(-29.8)$ | $-3320.$ | $(67.8)$ | $0.99992$ | $(0.99651)$ |
| $5_2/5_2^m$ | $9.25\times 10^{-9}$ | $(1.06\times 10^{-8})$ | $17.9$ | $(-35.3)$ | $-3780.$ | $(219.)$ | $0.9999$ | $(0.99662)$ |
| $6_1/6_1^m$ | $8.12\times 10^{-10}$ | $(9.04\times 10^{-10})$ | $28.7$ | $(-37.1)$ | $-9370.$ | $(-520.)$ | $0.99981$ | $(0.99857)$ |
| $6_2/6_2^m$ | $7.02\times 10^{-10}$ | $(8.16\times 10^{-10})$ | $45.5$ | $(-48.1)$ | $-12800.$ | $(44.8)$ | $0.9998$ | $(0.99862)$ |
| $6_3$ | $3.48\times 10^{-10}$ | $(3.89\times 10^{-10})$ | $86.2$ | $(-14.4)$ | $-22600.$ | $(-4150.)$ | $0.99962$ | $(0.99915)$ |

## Figures
- **Fig. 1 (p. 5)** — "These plots show the probability $P(m_{3_1}(n) = m)$ of observing $m$ trefoil summands in off-lattice self-avoiding polygons of length $n$, together with the Poisson distribution function $(\lambda_K(n))^m e^{-\lambda_K(n)}/m!$ from (1). This is defined only at integer $m$, but we draw connecting curves as guides for the eye. The number of $n$-gons sampled ($2^{43}/n$) decreases with $n$, so the data appears rougher for large $n$." *What it shows:* Four panels covering $n = 2^{10}$–$2^{15}$, $2^{16}$–$2^{19}$, $2^{20}$–$2^{23}$, and $2^{24}$–$2^{27}$; empirical points lie tightly on the Poisson curves up to $m \approx 250$.
- **Fig. 2 (p. 6)** — "These plots show the probability $P(m_{4_1}(n) = m)$, $P(m_{5_1}(n) = m)$, $P(m_{5_2}(n) = m)$, and $P(m_{6_1}) = m)$ of observing $m$ summands of knot type $4_1$, $5_1/5_1^m$, $5_2/5_2^m$, or $6_1/6_1^m$ in off-lattice self-avoiding polygons of length $n$, together with the Poisson distribution functions $(\lambda_K(n))^m e^{-\lambda_K(n)}/m!$ from (1). Since these knots are much less probable than trefoils, only large values of $n$ are shown. The Poisson fit remains very good." *What it shows:* Four panels for $n = 2^{24}$–$2^{27}$, showing close agreement between empirical summand counts and Poisson curves.
- **Fig. 3 (p. 6)** — "This figure shows the total variation distance $\operatorname{TV}(p_1, p_2) = \sum_m |p_1(m) - p_2(m)|$ between the empirical distribution for the number of prime summands of knot type $K$ in an off-lattice self-avoiding $n$-gon $m_K^n$ and the corresponding Poisson model with mean $\lambda_K(n)$, using the estimate for $\lambda_K(n)$ from our dataset. We can see that almost all of these distances are very small, confirming that (1) is an accurate approximation for these $K$ and $n$." *What it shows:* Log-log plot of TV vs $n = 2^{10}$–$2^{27}$ for all 7 knot types; almost all points lie below $10^{-2}$ (horizontal dashed line), rising gently with $n$ due to smaller sample sizes $2^{43-k}$.
- **Fig. 4 (p. 7)** — "The log-log plot at left shows the rate of knotting per edge: $R_K(n) = \lambda_K(n)/n$ estimated by our experiment. 99% confidence intervals are included, but are too small to be visible on the plot. The fact that these values are becoming constant in $n$ supports our conclusion that the asymptotic knotting rate $C_K = \lim_{n\to\infty} \lambda_K(n)/n$ exists. Our estimates for $C_K$ appear with their knot types. The semilog plot at right shows this probability for trefoils only, along with our proposed fit to the finite-size correction (7)." *What it shows:* Left: $R_K(n)$ plateauing at $C_K$ for the 7 knot types across $n = 2^{10}$–$2^{27}$. Right: $R_{3_1/3_1^m}(n)$ approaching $1.44 \times 10^{-6}$ along $(1.44\times 10^{-6})(1 + 9.85 n^{-0.5} - 668 n^{-1})$.
- **Fig. 5 (p. 8)** — "Fraction of knots and unknots for $n$-edge SAPs, together with plots of $e^{-n/n_0}$ and $1 - e^{-n/n_0}$ with the characteristic length $n_0 = 656\,500$ estimated from knotting rates. The plot stops at $n = 2^{23}$ because we observed no unknotted SAPs for larger $n$." *What it shows:* Log-log plot of unknot and knot fractions vs $n \in [2^{10}, 2^{23}]$, crossing near $n \approx 2^{19}$ and matching $e^{-n/n_0}$ and $1 - e^{-n/n_0}$.
- **Fig. 6 (p. 9)** — "The probability of knot type $K = 3_1$ or $K = 3_1^m$, along with 99% confidence intervals, based on observed counts in our dataset (the errors were estimated with Geyer's IPS estimate for each Markov chain, then combined across parallel chains assuming independence). The data fits well to the standard model (3). The coefficient $C_K$ and the $\beta_K$ and $\gamma_K$ for the finite-size correction are comparable to those measured for $R_K(n)$ shown in Figure 4." *What it shows:* Semilog-x plot of $P_{3_1/3_1^m}(n)$ peaking near $0.36$ around $n = 2^{19}$–$2^{20}$ and matching $(1.44\times 10^{-6}) e^{-n/656500}(1 + 8.36 n^{-0.5} - 584 n^{-1})n$.

## Stated limitations, open problems, future work
- p. 4: Ergodicity of the polygonal fold algorithm (accessibility of every bead-chain SAP from the regular $n$-gon) is conjectured, not proved.
- p. 9: Burn-in of $20n$ attempted steps is the computational bottleneck for $2^{26}$- and $2^{27}$-gons; better starting-polygon generation is needed.
- p. 9: Resolving whether $R_K(n)$ continues to increase very slowly with $n$ (Whittington [28] suggestion) requires a theorem or much larger experiments.
- p. 10: Directly isolating prime summands geometrically and measuring their sizes in large polygons; applying `Knoodle` to non-self-avoiding polygons and large on-lattice polygons.

## References worth following
- [29] N. R. Beaton et al., A first proof of knot localization for polymers in a nanochannel, *J. Phys. A: Math. Theor.* 57, 38LT01 (2024).
- [31] E. Orlandini, M. C. Tesi, E. J. Janse van Rensburg, and S. G. Whittington, *J. Phys. A: Math. Gen.* 29, L299 (1996).
- [32] E. Orlandini, M. C. Tesi, E. J. Janse van Rensburg, and S. G. Whittington, *J. Phys. A: Math. Gen.* 31, 5953 (1998).
- [33] E. J. Janse van Rensburg and A. Rechnitzer, *J. Phys. A: Math. Gen.* 44, 162002 (2011).
- [38] N. Clisby, *J. Phys. A: Math. Theor.* 46, 245001 (2013).
- [52] M. Baiesi, E. Orlandini, and A. L. Stella, *J. Stat. Mech.* 2010, P06012 (2010).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 12 pages seen as page images; Tables I and II verified cell by cell against page images pp. 7, 9.
- ⚠ In Fig. 2 caption (p. 6), $P(m_{6_1}) = m)$ is printed without $(n)$ (kept verbatim in caption quote).
