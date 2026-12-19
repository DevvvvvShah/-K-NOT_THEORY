# Clisby17 — Scale-free Monte Carlo method for calculating the critical exponent $\gamma$ of self-avoiding walks
- **Authors:** Nathan Clisby (School of Mathematics and Statistics, The University of Melbourne, Victoria 3010, Australia)
- **Venue / year / identifiers:** arXiv:1701.08415v1 [cond-mat.stat-mech], 29 Jan 2017
- **File:** papers/6_combinatorics_sap/Clisby_2017_Scale-free_Monte_Carlo_critical_exponent_SAW_1701.08415.pdf   **Pages:** 11
- **Text layer:** ok (verified against page images pp. 1–11)

## Abstract
We implement a scale-free version of the pivot algorithm and use it to sample pairs of three-dimensional self-avoiding walks, for the purpose of efficiently calculating an observable that corresponds to the probability that pairs of self-avoiding walks remain self-avoiding when they are concatenated. We study the properties of this Markov chain, and then use it to find the critical exponent $\gamma$ for self-avoiding walks to unprecedented accuracy. Our final estimate for $\gamma$ is $1.15695300(95)$.

## Notation and conventions
- $N$-step SAW $\omega$: $\omega: \{0, 1, \dots, N\} \to \mathbb{Z}^d$ with $|\omega(i+1) - \omega(i)| = 1$, $\omega(0) = 0$, $\omega(i) \ne \omega(j)$ for $i \ne j$ (p. 1).
- $c_N$: number of $N$-step SAWs on $\mathbb{Z}^3$; assumed asymptotic form $c_N = A N^{\gamma-1} \mu^N (1 + a N^{-\Delta_1} + O(1/N))$ (eq. (1), p. 1).
- Concatenation $\omega_1 \circ \omega_2$: insert an additional bond between the innermost sites (labeled $0$) of $\omega_1$ and $\omega_2$, forming a $(2N+1)$-step walk (p. 2, Fig. 1).
- Indicator $B(\omega_1, \omega_2) = 1$ if $\omega_1 \circ \omega_2$ is self-avoiding, else $0$ (eq. (2), p. 2); $B_N = \langle B(\omega_1, \omega_2) \rangle_{|\omega_1|=N,|\omega_2|=N} = c_{2N+1} / (\Omega c_N^2)$ with coordination number $\Omega = 6$ on $\mathbb{Z}^3$ (eqs. (3)–(5), p. 2).
- $\tilde{B}_N \equiv \Omega B_N = c_{2N+1} / c_N^2 = \frac{2^{\gamma-1}\mu}{A} N^{1-\gamma} (1 + b N^{-\Delta_1} + O(1/N))$ (eqs. (6)–(8), p. 3).
- Autocorrelation function $\rho_B(t) = (\langle B_s B_{s+t} \rangle - \langle B \rangle^2) / \operatorname{var}(B)$, integrated autocorrelation time $\tau_{\text{int}}(B) = \frac{1}{2} + \sum_{t=1}^\infty \rho_B(t)$ (eqs. (10)–(11), p. 4).
- Improved observable: $\tilde{B}_N (\langle R_{\text{E}}^2 \rangle_N / \langle R_{\text{G}}^2 \rangle_N)^\kappa = K N^{1-\gamma} (1 + (b - d\kappa) N^{-\Delta_1} + O(1/N))$ with $K = (2^{\gamma-1}\mu/A)(D_{\text{E}}/D_{\text{G}})^\kappa$, where $\langle R_{\text{E}}^2 \rangle_N / \langle R_{\text{G}}^2 \rangle_N = (D_{\text{E}}/D_{\text{G}})(1 + d N^{-\Delta_1} + O(1/N))$ (eqs. (13)–(16), pp. 7–8).

## Numbered statements
None (no numbered theorems/conjectures; main results are numerical estimates and empirical scaling of $\tau_{\text{int}}(B)$).

## Key equations and quantitative claims outside numbered statements
- Final estimates on $\mathbb{Z}^3$ (numerical, pp. 1, 8, 9):
  - Critical exponent: $\gamma = 1.15695300(95)$ (p. 1, p. 8, Table 1).
  - Amplitude: $K = 1.469869(16)$ (at $\kappa = -0.585$) and $A = 1.215783(14)$ (using $\mu = 4.684039931(27)$ [14] and $D_{\text{E}}/D_{\text{G}} = 6.253531(10)$ [1]) (p. 8, Table 1).
  - Earlier unpublished run (non-improved $\tilde{B}_N$): $\gamma = 1.156957(9)$, $A = 1.21572(18)$ (p. 9).
- Auxiliary inputs/quoted values (p. 1, 3):
  - Leading correction exponent $\Delta_1 = 0.528(8)$ [1]; 2D exact $\gamma = 43/32$ (Nienhuis [3]) and series $\gamma = 1.343745(5)$ (Jensen [8]).
  - Pivot acceptance probability on $\mathbb{Z}^3$: $O(N^{-p})$ with $p \approx 0.11$ (printed as "$O(N^p)$ with $p \approx 0.11$" ⚠ on p. 3, and $\tau_{\text{int}} = O(N^p)$ for global observables; SAW-tree gives $O(\log N)$ CPU time per pivot attempt).
- Autocorrelation scaling (pp. 4–7):
  - Uniform pivot selection: $\tau_{\text{int}}(B) = O(N)$ due to minimal trapped walks (Fig. 2).
  - Scale-free `log+` sampling: earlier conjectured $\tau_{\text{int}}(B) = O(N^p \log N)$ [14], but batch-method data (Fig. 5, $N \le 3.35 \times 10^7$) show $\tau_{\text{int}}(B)$ grows slower than $O(\log N)$ (plausibly $O(\log N)$, and highly probably $o(N^p \log N)$) (p. 7).
- Compute budget (p. 7): 200,000 CPU hours (400,000 hyperthreaded CPU thread hours) on Dell PowerEdge FC630 (Intel Xeon E5-2680), totaling $1.60 \times 10^6$ batches of $10^8$ attempted pivots ($1.60 \times 10^{14}$ attempted pivots across $N \in [1023, 33554431]$).

## Methods / algorithms
1. **Initialization (p. 4):** Generate two $N$-step SAWs via `pseudo_dimerize` [12]; burn in with $\ge 20N$ successful uniform pivots (stopping criterion on attempted pivots).
2. **Scale-free `log+` sampling (pp. 5–6):**
   - Pick one walk uniformly at random;
   - Randomly pivot each walk around its innermost site (label $0$, always accepted);
   - Sample $x \sim \text{Uniform}(0, \log N)$, set pivot site $j = \lfloor e^x \rfloor \in [1, N-1]$;
   - Attempt lattice symmetry pivot on the free end via $O(\log N)$ SAW-tree [12, 13];
   - Evaluate $B(\omega_1, \omega_2)$ and update $\tilde{B}_N$.
   - (Note p. 6: main production run used a slightly sub-optimal variant allowing $j=0$ and identity symmetry on one global pivot.)
3. **Improved-observable fit (p. 8):** Combine $\tilde{B}_N$ (Table 2) with $\langle R_{\text{E}}^2 \rangle_N / \langle R_{\text{G}}^2 \rangle_N$ from [1]; tune $\kappa = -0.585$ so reduced $\chi^2 \approx 1$ for weighted nonlinear power-law fits over $N \ge N_{\min}$ ($N_{\min} \ge 2895$); extrapolate linear fit in $N_{\min}^{-1} \to 0$ (last 6 points) to get $\gamma$ and $K$, then $A$.

## Tables
- **Table 1 (p. 9)** — "Comparison of parameter estimates." (12 rows).

| Source | $\gamma$ | $A$ |
|---|---:|---:|
| This work | 1.15695300(95) | 1.215783(14) |
| Unpublished$^1$ | 1.156957(9) | 1.21572(18) |
| [23] MC (2004) | 1.1573(2) | |
| [11] MC (1998) | 1.1575(6) | |
| [24] Series $N \le 36$ (2011) | 1.15698(34) | 1.2150(22) |
| [2]$^2$ Series $N \le 30$ (2007) | 1.1569(6) | 1.2154(28) |
| [25] Series $N \le 26$ (2000) | 1.1585 | |
| [26] Series $N \le 23$ (1992) | 1.16193(10) | |
| [27] Series $N \le 21$ (1989) | 1.161(2) | |
| [28] FT $d = 3$ (1998) | 1.1596(20) | |
| [28] FT $\varepsilon$ (1998) | 1.1575(60) | |
| [28] FT $\varepsilon$ bc (1998) | 1.1571(30) | |

Footnotes: $^1$Earlier computer experiment with poorer statistics and non-improved observable. $^2$Using Eqs. (74) and (75) with $0.516 \le \Delta_1 \le 0.54$.

- **Table 2 (p. 10)** — "Estimates of $\tilde{B}_N$." (24 rows, $N = 1023$ to $33554431$).

| $N$ | $\tilde{B}_N$ |
|---:|---:|
| 1023 | 1.4507968(16) |
| 1447 | 1.3734488(17) |
| 2047 | 1.3002643(17) |
| 2895 | 1.2310935(18) |
| 4095 | 1.1656136(19) |
| 5791 | 1.1037063(19) |
| 8191 | 1.0450800(20) |
| 11583 | 0.9896313(20) |
| 16383 | 0.9371139(20) |
| 23167 | 0.8874326(21) |
| 32767 | 0.8403684(21) |
| 46335 | 0.7958358(22) |
| 65535 | 0.7536518(22) |
| 92671 | 0.7137264(22) |
| 131071 | 0.6759013(22) |
| 185343 | 0.6401084(22) |
| 262143 | 0.6061940(23) |
| 524287 | 0.5436837(23) |
| 1048575 | 0.4876280(23) |
| 2097151 | 0.4373552(23) |
| 4194303 | 0.3922662(23) |
| 8388607 | 0.3518267(23) |
| 16777215 | 0.3155514(23) |
| 33554431 | 0.2830274(22) |

## Figures
- **Fig. 1 (p. 3)** — "Examples of the concatenation of two walks of ten steps on the square lattice, with the labels of the innermost and outermost sites shown. For the pair of walks on the left $B(\omega_1, \omega_2) = 1$, while on the right $B(\omega_1, \omega_2) = 0$." *What it shows:* Two pairs of 10-step 2D walks joined at their $0$-labeled innermost sites by a dashed bond; disjoint on left, intersecting on right.
- **Fig. 2 (p. 4)** — "Minimal trapped walk of seven steps on the square lattice (solid line) with a possible extension (dashed line)." *What it shows:* 7-step spiral trapping the endpoint $(0)$ on $\mathbb{Z}^2$.
- **Fig. 3 (p. 6)** — "Autocorrelation function $\rho_B(t)$ for uniform and logarithmic choices of pivot site distribution for $N = 999$." *What it shows:* Log-log plot of $\rho_B(t)$ vs $t \in [0, 10^4]$ showing slow plateau then exponential cutoff for `uniform`, power-law decay for `log`, and an immediate $t=1$ drop to $\approx 0.1$ followed by power-law decay for `log+`.
- **Fig. 4 (p. 6)** — "Autocorrelation function $\rho_B(t)$ for uniform and logarithmic choices of pivot site distribution for $N = 99\,999$." *What it shows:* Same comparison at $N = 99\,999$ ($t$ up to $10^6$), showing the `uniform` plateau extending to $t \sim 10^5$ while `log` and `log+` decay rapidly.
- **Fig. 5 (p. 7)** — "Integrated autocorrelation time, $\tau_{\text{int}}(B)$. These data are from the full Monte Carlo computer experiment and are calculated via the batch method." *What it shows:* Semilog-x plot of $\tau_{\text{int}}(B)$ (ranging from $\approx 2.2$ to $\approx 5.0$) vs $N \in [10^3, 3.35 \times 10^7]$, appearing linear or slightly sublinear in $\log N$.
- **Fig. 6 (p. 8)** — "Estimates of the critical exponent $\gamma$, with the weighted least squares linear fit of the last six values shown. Our best estimate $\gamma = 1.15695300(95)$ is shown in bold on the $y$-axis." *What it shows:* Estimates of $\gamma$ vs $N_{\min}^{-1} \in [0, 0.0007]$, flat within error bars for $N_{\min}^{-1} \le 0.0003$, extrapolating to $1.15695300(95)$ at $N_{\min}^{-1} = 0$.
- **Fig. 7 (p. 8)** — "Estimates of the amplitude $K$, with the weighted least squares linear fit of the last six values shown. Our best estimate $K = 1.469869(16)$ is shown in bold on the $y$-axis." *What it shows:* Estimates of $K$ vs $N_{\min}^{-1}$, extrapolating linearly to $1.469869(16)$ at $N_{\min}^{-1} = 0$.

## Stated limitations, open problems, future work
- p. 6–7: Future experiments should use the clean `log+` procedure without $j=0$ or identity global moves; rigorous proof/explanation of $\tau_{\text{int}}(B) = O(\log N)$ vs $O(N^p \log N)$ remains open.
- p. 9: Scale-free moves could be applied to cut-and-paste moves, confined/tethered polymers, and branched polymers.

## References worth following
- [1] N. Clisby and B. Dünweg, *Phys. Rev. E* 94:052102 (2016).
- [2] N. Clisby, R. Liang, and G. Slade, *J. Phys. A: Math. Theor.* 40:10973–11017 (2007).
- [12] N. Clisby, *J. Stat. Phys.* 140:349–392 (2010).
- [13] N. Clisby, *Phys. Rev. Lett.* 104:055702 (2010).
- [14] N. Clisby, *J. Phys. A: Math. Theor.* 46:245001 (2013).
- [16] N. Madras and A. D. Sokal, *J. Stat. Phys.* 50:109–186 (1988).
- [24] R. D. Schram, G. T. Barkema, and R. H. Bisseling, *J. Stat. Mech.* P06019 (2011).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 11 pages seen as page images; Tables 1 and 2 verified cell by cell against page images pp. 9–10.
- ⚠ On p. 3, the text prints "the probability of a pivot move being successful is $O(N^p)$ with $p \approx 0.11$" (missing minus sign; Clisby 2013 p. 2 writes $O(N^{-p})$).
