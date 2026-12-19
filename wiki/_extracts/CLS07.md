# CLS07 — Self-avoiding walk enumeration via the lace expansion
- **Authors:** Nathan Clisby (University of Melbourne), Richard Liang (UC Berkeley), Gordon Slade (University of British Columbia)
- **Venue / year / identifiers:** J. Phys. A: Math. Theor. 40 (2007) 10973–11017; doi:10.1088/1751-8113/40/36/003 (Received 21 May 2007, Published 21 August 2007)
- **File:** papers/clisby2007.pdf   **Pages:** 46
- **Text layer:** ok (IOPscience cover page on p. 1; all formulas and tables verified against page images pp. 2–46)

## Abstract
We introduce a new method for the enumeration of self-avoiding walks based on the lace expansion. We also introduce an algorithmic improvement, called the two-step method, for self-avoiding walk enumeration problems. We obtain significant extensions of existing series on the cubic and hypercubic lattices in all dimensions $d \ge 3$: we enumerate 32-step self-avoiding polygons in $d = 3$, 26-step self-avoiding polygons in $d = 4$, 30-step self-avoiding walks in $d = 3$, and 24-step self-avoiding walks and polygons in *all* dimensions $d \ge 4$. We analyze these series to obtain estimates for the connective constant and various critical exponents and amplitudes in dimensions $3 \le d \le 8$. We also provide major extensions of $1/d$ expansions for the connective constant and for two critical amplitudes.

## Notation and conventions
- $n$-step SAW on $\mathbb{Z}^d$: $\omega: \{0, 1, \dots, n\} \to \mathbb{Z}^d$ with $|\omega(i+1) - \omega(i)| = 1$ (Euclidean norm) and $\omega(i) \ne \omega(j)$ for $i \ne j$ (p. 3).
- $c_n(x)$: number of $n$-step SAWs with $\omega(0) = 0$ and $\omega(n) = x$; $c_n = \sum_{x \in \mathbb{Z}^d} c_n(x)$ ($c_0(x) = \delta_{0,x}$); $\rho_n = \sum_{x \in \mathbb{Z}^d} |x|^2 c_n(x)$; $\bar{\rho}_n = \rho_n c_n^{-1}$ (mean-square displacement) (p. 3).
- $p_n$: number of unrooted undirected self-avoiding polygons (SAPs) of length $n$, i.e., $p_n = \frac{d}{n} c_{n-1}(e)$ where $e$ is a neighbor of $0$ in $\mathbb{Z}^d$ (p. 3), or $p_m = \frac{1}{2m} \pi_m^{(1)}$ for $m \ge 4$ (p. 6).
- $\mu = \lim_{n\to\infty} c_n^{1/n}$: connective constant; $z_c = 1/\mu$ (pp. 4, 16).
- $\alpha_d(\delta) = \prod_{j=0}^{\delta-1} (2d - 2j)$: symmetry factor for configurations exploring $\delta$ of $d$ dimensions; $c_{n,\delta}, \pi_{m,\delta}^{(N)}, r_{m,\delta}^{(N)}$ are contributions exploring $\delta$ dimensions (pp. 5, 13–14).
- Lace expansion coefficients: $\pi_m(x) = \sum_{N=1}^{m-1} (-1)^N \pi_m^{(N)}(x)$, $\pi_m = \sum_x \pi_m(x)$, $r_m = \sum_x |x|^2 \pi_m(x)$ (pp. 10–13).
- Two-step walk $\Omega$: SAW taking $n$ two-steps chosen from $\pm e_i \pm e_j$; weight $W(\Omega)$ = number of $2n$-step SAWs restricting to $\Omega$ at every second vertex; allocation graph $\mathcal{G}_\Omega$ with tree components $\mathcal{T}_\Omega$, single-cycle (no-loop) components $\mathcal{C}_\Omega$, single-loop (no-cycle) components $\mathcal{L}_\Omega$, and $\ge 2$-loop/cycle components $\mathcal{C}_\Omega^+$ (p. 7).

## Numbered statements
**Theorem 2.1 (p. 7).** (proved here) The weight of a two-step walk $\Omega$ is given by
$$W(\Omega) = I_\Omega 2^{|\mathcal{C}_\Omega|} \prod_{T \in \mathcal{T}_\Omega} N_T, \qquad (7)$$
where $N_T$ is the number of vertices of a tree $T$ and $I_\Omega = 1$ if $\mathcal{C}_\Omega^+ = \emptyset$ and $0$ otherwise.
Proof idea: A $2n$-step SAW consistent with $\Omega$ corresponds to an admissible orientation of $\mathcal{G}_\Omega$ (in-degree $\le 1$ at every vertex): $N_T$ choices for $T \in \mathcal{T}_\Omega$, $1$ for $\mathcal{L}_\Omega$, $2$ for $\mathcal{C}_\Omega$, and $0$ for $\mathcal{C}_\Omega^+$ (pp. 7–8).

**Error estimate (36) (pp. 17–20).** (proved here) For each $j \ge 2$, $N \ge 1$ there is a constant $C_{N,j}$, independent of large $d$, such that
$$\sum_{m=j}^\infty m \pi_m^{(N)} z_c^m \le C_{N,j} d^{-j/2}, \qquad \sum_{m=j}^\infty r_m^{(N)} z_c^m \le C_{N,j} d^{-j/2}. \qquad (36)$$
Proof idea: Decompose $m$ and $|x|^2$ across the $2N-1$ subwalks of the $N$-loop diagram, bound the first $j$ steps by simple random walk $D^{*j}$ using $\|D^{*j}\|_\infty \le c d^{-j/2}$ (eq. (44)), and bound the remaining SAW generating functions $G_{z_c}$ via the infrared bound (pp. 18–20).

## Key equations and quantitative claims outside numbered statements
- **New exact counts on $\mathbb{Z}^3$ (p. 3, Table A5):**
  $c_{30} = 270\,569\,905\,525\,454\,674\,614$, $p_{32} = 53\,424\,552\,150\,523\,386$. (Also $p_n$ to $n=26$ in $d=4$ and $c_n, \rho_n, p_n$ to $n=24$ in all $d \ge 4$; corrects [60] for $n=18$, $d=4,5,6,7$.)
- **Compute budget (p. 4):** 15,000 CPU hours total for $c_{30}$ in $d=3$ (450 h SAP + 14,400 h lace graphs; $p_{32}$ took 5,000 h) and 4,400 CPU hours for $c_{24}$ in all $d$ (980 h SAP + 3,400 h lace graphs).
- **Lace-graph reduction factor (p. 3):** ratio of SAWs to lace graphs is $\approx 36$ ($d=2, n=30$), $\approx 525$ ($d=3, n=30$), $\approx 1700$ ($d=4, n=24$), $\approx 6200$ ($d=5, n=24$), $\approx 20\,000$ ($d=6, n=24$). Single-loop fraction $r(m,\delta)$ (p. 14): $r(30,3) = 0.3393\dots$, $r(24,4) = 0.6008\dots$, $r(24,5) = 0.7493\dots$, $r(24,6) = 0.8407\dots$, overall $\sum_{\delta=1}^{12} \pi_{24,\delta}^{(1)} / \sum_{\delta=1}^{12}\sum_{N=1}^{23} \pi_{24,\delta}^{(N)} = 0.8718\dots$ (eq. (34)).
- **Two-step growth rate $\lambda_2$ (p. 9):** $\lambda_2 \le \sqrt{7} = 2.645\dots$ ($d=2$), $\lambda_2 \le \sqrt{17} = 4.123\dots < \mu$ ($d=3$); measured $\lambda_2 \approx 2.4$ ($d=2$), $\approx 4.0$ ($d=3$). Three-step upper bound $\lambda_3 \le \sqrt[3]{43} = 3.503\dots$ ($d=3$). Lower bound $\lambda_2 \ge \sqrt{d + \binom{d}{2}}$.
- **Rigorous $1/d$ expansions (pp. 4, 17):**
  $$\mu = 2d - 1 - \frac{1}{2d} - \frac{3}{(2d)^2} - \frac{16}{(2d)^3} - \frac{102}{(2d)^4} - \frac{729}{(2d)^5} - \frac{5533}{(2d)^6} - \frac{42\,229}{(2d)^7} - \frac{288\,761}{(2d)^8} - \frac{1026\,328}{(2d)^9} + \frac{21\,070\,667}{(2d)^{10}} + \frac{780\,280\,468}{(2d)^{11}} + O\left(\frac{1}{(2d)^{12}}\right) \quad (1)$$
  (note sign change at $(2d)^{-10}$), and $z_c = 1/\mu$ to $O((2d)^{-14})$ in eq. (39) (p. 17). For $d \ge 5$, $c_n = A\mu^n[1 + O(n^{-\epsilon})]$ and $\bar{\rho}_n = Dn[1 + O(n^{-\epsilon})]$ ($1 \le A \le 1.493$, $1.098 \le D \le 1.803$ at $d=5$ [31]), with rigorous expansions to $O((2d)^{-13})$ in eqs. (3)–(4) (p. 4).
- **Final $d=3$ series estimates (pp. 32, 36, 38; Tables 13–14):**
  - Final adopted $\mu = 4.684\,043(12)$ for $0.47 \le \theta \le 0.56$ (p. 38).
  - Linear $\theta$-dependence fits (eqs. (71)–(75), p. 32):
    $\mu(\theta) = 4.684\,0431 - 0.000\,0394(\theta - 0.5) \pm 0.000\,01$,
    $\gamma(\theta) = 1.156\,690 + 0.006\,779(\theta - 0.5) \pm 0.0005$,
    $A(\theta) = 1.217\,23 - 0.063\,79(\theta - 0.5) \pm 0.002$,
    $\nu(\theta) = 0.587\,506 + 0.008\,324(\theta - 0.5) \pm 0.000\,12$,
    $D(\theta) = 1.223\,30 - 0.197\,43(\theta - 0.5) \pm 0.003$.
  - Polygon exponent $\alpha$ in $d=3$ (p. 32, Table 12): biased first-order DA gives $\approx 0.232$ (direct fits suggest $0.23$–$0.24$, consistent with hyperscaling $d\nu = 2 - \alpha$).
- **Rigorous upper bounds on $\mu$ from eq. (77) [1] (p. 38):**
  $2d x^{n-1} = (c_n - (2d-2)c_{n-1})x + (2d-2)((2d-1)c_{n-1} - c_n)$ gives $\mu \le 4.7552, 6.8251, 8.8671, 10.8949, 12.9137, 14.9270, 16.9368, 18.9443, 20.9502, 22.9549$ for $d = 3, \dots, 12$ (weaker than $4.7387, 6.8179, 8.8602, 10.8886$ of [53, 56]; notes [47] erroneously claimed $c_{26}$ gives $\mu \le 4.7114$ whereas (77) gives $4.7626$).

## Methods / algorithms
1. **Two-step method for SAPs (pp. 6–8):** Partition positive step counts by direction; start in the direction with smallest sum of equal partition values; enumerate two-step walks $\Omega$ and compute $W(\Omega)$ in $O(n)$ time via allocation graph $\mathcal{G}_\Omega$ (Theorem 2.1).
2. **Lace expansion recursion (pp. 10–14):** Enumerate $\pi_{m,\delta}^{(N)}$ and $r_{m,\delta}^{(N)}$ by dimension $\delta$ (up to $m=30, \delta=3$ and $m=24, \delta \le 12$); compute $\pi_m, r_m$ for all $d$ via eq. (31), and recursively obtain $c_n, \rho_n$ via eqs. (16)–(17).
3. **Lace graph backtracking (`Enumerate_lace`, pp. 15–16):** Maintain two subwalks $\omega_1, \omega_2$ as doubly linked lists; forbid initial immediate return; prune dead-end configurations near root; unroll final 4 steps.
4. **Series analysis (pp. 20–25):** Unbiased/biased differential approximants (order $K=1,2,3$), Zinn-Justin ratio method, and direct fitting of $\log c_n$, $c_n/c_{n-1}$, $c_n/c_{n-2}$ (and $\rho_n, \bar{\rho}_n$) with optimal shift $\delta n$ minimizing $\Delta^2$ (eq. (70)).

## Tables
- **Table 1 (p. 25)** — "Differential approximants for $c_n$."

| $N$ | 2nd-order $\mu$ | 2nd-order $\gamma$ | 2nd-order $U/T$ | 3rd-order $\mu$ | 3rd-order $\gamma$ | 3rd-order $U/T$ |
|---:|---|---|---|---:|---|---|
| 21 | 4.683 846(51) | 1.161 98(47) | 35/45 | 4.683 831(56) | 1.162 13(53) | 76/87 |
| 22 | 4.683 920(43) | 1.161 25(47) | 40/44 | 4.683 87(11) | 1.161 4(11) | 88/99 |
| 23 | 4.683 921(22) | 1.161 19(34) | 41/44 | 4.683 904(45) | 1.161 31(59) | 76/104 |
| 24 | 4.683 927(16) | 1.161 12(25) | 37/45 | 4.683 890(38) | 1.161 57(39) | 74/107 |
| 25 | 4.683 931(58) | 1.160 92(97) | 38/44 | 4.683 937(69) | 1.160 6(11) | 76/113 |
| 26 | 4.683 974(33) | 1.160 24(78) | 42/44 | 4.684 017(41) | 1.159 0(12) | 98/116 |
| 27 | 4.683 999(55) | 1.159 4(14) | 40/45 | 4.684 017(32) | 1.159 07(96) | 90/114 |
| 28 | 4.683 997(34) | 1.159 73(94) | 39/44 | 4.684 022(13) | 1.159 01(47) | 96/111 |
| 29 | 4.684 038(21) | 1.158 42(86) | 37/44 | 4.684 0182(45) | 1.159 16(16) | 90/114 |
| 30 | 4.684 019(33) | 1.1591(15) | 44/45 | 4.684 0224(53) | 1.159 00(21) | 110/116 |

- **Table 2 (p. 26)** — "Smoothed coefficients in asymptotic expansion of $\log c_n$ with $\theta = 0.5$."

| $N$ | $\mu$ | $\gamma$ | $A$ | $q_0$ | $q_1$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 4.684 0569 | 1.156 53 | 1.218 59 | $-0.0693$ | 0.0304 | $-0.0641$ | $-0.0337$ | 0.0211 |
| 22 | 4.684 0526 | 1.156 67 | 1.217 73 | $-0.0676$ | 0.0288 | $-0.0643$ | $-0.0316$ | 0.0166 |
| 23 | 4.684 0343 | 1.157 09 | 1.215 20 | $-0.0628$ | 0.0250 | $-0.0645$ | $-0.0299$ | 0.0131 |
| 24 | 4.684 0385 | 1.156 99 | 1.215 77 | $-0.0639$ | 0.0259 | $-0.0646$ | $-0.0292$ | 0.0113 |
| 25 | 4.684 0356 | 1.157 07 | 1.215 34 | $-0.0630$ | 0.0252 | $-0.0646$ | $-0.0287$ | 0.0102 |
| 26 | 4.684 0364 | 1.157 05 | 1.215 45 | $-0.0632$ | 0.0253 | $-0.0647$ | $-0.0283$ | 0.0094 |
| 27 | 4.684 0371 | 1.157 02 | 1.215 62 | $-0.0636$ | 0.0257 | $-0.0647$ | $-0.0279$ | 0.0085 |
| 28 | 4.684 0375 | 1.157 01 | 1.215 66 | $-0.0637$ | 0.0257 | $-0.0648$ | $-0.0275$ | 0.0075 |
| 29 | 4.684 0376 | 1.157 01 | 1.215 71 | $-0.0638$ | 0.0259 | $-0.0648$ | $-0.0271$ | 0.0064 |
| 30 | 4.684 0381 | 1.156 99 | 1.215 79 | $-0.0639$ | 0.0260 | $-0.0648$ | $-0.0267$ | 0.0053 |

- **Table 3 (p. 26)** — "Smoothed coefficients in asymptotic expansion of $c_n/c_{n-1}$ with $\theta = 0.5$."

| $N$ | $\mu$ | $\gamma$ | $q_0$ | $q_1$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 4.684 0409 | 1.157 07 | 0.0307 | $-0.0279$ | $-0.1292$ | $-0.0559$ | 0.0168 |
| 22 | 4.684 0379 | 1.157 17 | 0.0301 | $-0.0268$ | $-0.1295$ | $-0.0527$ | 0.0101 |
| 23 | 4.684 0230 | 1.157 51 | 0.0281 | $-0.0237$ | $-0.1298$ | $-0.0503$ | 0.0049 |
| 24 | 4.684 0280 | 1.157 39 | 0.0288 | $-0.0248$ | $-0.1299$ | $-0.0495$ | 0.0030 |
| 25 | 4.684 0272 | 1.157 41 | 0.0287 | $-0.0247$ | $-0.1300$ | $-0.0491$ | 0.0023 |
| 26 | 4.684 0287 | 1.157 37 | 0.0290 | $-0.0251$ | $-0.1300$ | $-0.0490$ | 0.0020 |
| 27 | 4.684 0308 | 1.157 31 | 0.0294 | $-0.0258$ | $-0.1300$ | $-0.0488$ | 0.0014 |
| 28 | 4.684 0316 | 1.157 28 | 0.0295 | $-0.0261$ | $-0.1300$ | $-0.0484$ | 0.0005 |
| 29 | 4.684 0326 | 1.157 25 | 0.0298 | $-0.0266$ | $-0.1301$ | $-0.0480$ | $-0.0006$ |
| 30 | 4.684 0335 | 1.157 22 | 0.0299 | $-0.0269$ | $-0.1301$ | $-0.0475$ | $-0.0017$ |

- **Table 4 (p. 27)** — "Smoothed coefficients in asymptotic expansion of $c_n/c_{n-2}$ with $\theta = 0.5$."

| $N$ | $\mu$ | $\gamma$ | $q_0$ | $q_1$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 4.683 9688 | 1.159 06 | 0.0352 | $-0.0178$ | 0.2541 | 0.0826 | $-0.0150$ |
| 22 | 4.684 0099 | 1.158 16 | 0.0450 | $-0.0330$ | 0.2427 | 0.1768 | $-0.2080$ |
| 23 | 4.684 0051 | 1.158 27 | 0.0436 | $-0.0308$ | 0.2447 | 0.1587 | $-0.1687$ |
| 24 | 4.684 0037 | 1.158 30 | 0.0433 | $-0.0303$ | 0.2482 | 0.1282 | $-0.1018$ |
| 25 | 4.684 0086 | 1.158 18 | 0.0449 | $-0.0329$ | 0.2493 | 0.1183 | $-0.0799$ |
| 26 | 4.684 0114 | 1.158 10 | 0.0458 | $-0.0345$ | 0.2497 | 0.1145 | $-0.0709$ |
| 27 | 4.684 0151 | 1.157 99 | 0.0472 | $-0.0370$ | 0.2495 | 0.1168 | $-0.0768$ |
| 28 | 4.684 0183 | 1.157 90 | 0.0484 | $-0.0392$ | 0.2491 | 0.1205 | $-0.0853$ |
| 29 | 4.684 0206 | 1.157 82 | 0.0494 | $-0.0410$ | 0.2490 | 0.1216 | $-0.0883$ |
| 30 | 4.684 0228 | 1.157 75 | 0.0503 | $-0.0428$ | 0.2489 | 0.1225 | $-0.0903$ |

- **Table 5 (p. 27)** — "Estimates of $\mu$, $\gamma$ and $A$ from direct fits."

| Highest order terms | $\log c_n$: $\mu$ | $\log c_n$: $\gamma$ | $\log c_n$: $A$ | $c_n/c_{n-1}$: $\mu$ | $c_n/c_{n-1}$: $\gamma$ | $c_n/c_{n-2}$: $\mu$ | $c_n/c_{n-2}$: $\gamma$ |
|---|---:|---:|---:|---:|---:|---:|---:|
| $\{r_0\}$ | 4.683 8981 | 1.161 73 | 1.186 03 | 4.683 9027 | 1.161 66 | 4.683 9099 | 1.161 47 |
| $\{q_0,r_1\}$ | 4.684 0363 | 1.157 08 | 1.215 13 | 4.684 0307 | 1.157 34 | 4.684 0191 | 1.157 89 |
| $\{q_1,r_2\}$ | 4.684 0417 | 1.156 79 | 1.217 08 | 4.684 0444 | 1.156 61 | 4.684 0496 | 1.156 29 |

- **Table 6 (p. 29)** — "Biased differential approximants for $\bar{\rho}_n$."

| $N$ | 2nd-order $\nu$ | 2nd-order $U/T$ | 3rd-order $\nu$ | 3rd-order $U/T$ |
|---:|---|---|---|---:|
| 21 | 0.593 3(28) | 35/42 | 0.592 2(81) | 46/46 |
| 22 | 0.592 12(99) | 38/43 | 0.590 8(35) | 51/58 |
| 23 | 0.592 30(63) | 43/44 | 0.591 92(46) | 63/68 |
| 24 | 0.592 07(35) | 41/45 | 0.592 12(38) | 70/78 |
| 25 | 0.591 91(39) | 36/44 | 0.591 81(17) | 75/90 |
| 26 | 0.591 579(94) | 36/44 | 0.591 46(32) | 93/99 |
| 27 | 0.591 38(32) | 44/45 | 0.591 58(75) | 100/104 |
| 28 | 0.591 0(17) | 42/44 | 0.591 03(91) | 98/107 |
| 29 | 0.590 80(45) | 40/44 | 0.590 1(11) | 108/113 |
| 30 | 0.590 92(59) | 41/45 | 0.590 58(88) | 110/116 |

- **Table 7 (p. 30)** — "Differential approximants for $\bar{\rho}_n$, with $\theta = 0.5$."

| $N$ | 2nd-order $\nu$ | 2nd-order $U/T$ | 3rd-order $\nu$ | 3rd-order $U/T$ |
|---:|---|---|---|---|
| 21 | 0.589 3(23) | 35/42 | 0.585 0(22) | 32/33 |
| 22 | 0.588 1(14) | 36/43 | 0.586 1(14) | 40/46 |
| 23 | 0.587 68(93) | 38/44 | 0.585 82(52) | 50/58 |
| 24 | 0.588 05(40) | 40/45 | 0.585 7(15) | 58/68 |
| 25 | 0.587 76(45) | 43/44 | 0.588 1(40) | 74/78 |
| 26 | 0.587 61(18) | 39/44 | 0.587 24(87) | 78/90 |
| 27 | 0.587 47(21) | 43/45 | 0.586 98(58) | 93/99 |
| 28 | 0.587 43(42) | 44/44 | 0.587 02(66) | 98/104 |
| 29 | 0.587 433(91) | 42/44 | 0.587 25(40) | 90/107 |
| 30 | 0.587 434(90) | 43/45 | 0.587 56(32) | 105/113 |

- **Table 8 (p. 31)** — "Coefficients in asymptotic expansion of $\log \bar{\rho}_n$ with $\theta = 0.5$."

| $N$ | $\nu$ | $D$ | $q_0$ | $q_1$ | $q_2$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 0.587 27 | 1.226 63 | $-0.3628$ | $-0.1352$ | $-0.3395$ | 0.0645 | 0.0289 | $-0.0268$ |
| 22 | 0.587 38 | 1.224 88 | $-0.3571$ | $-0.1475$ | $-0.3277$ | 0.0646 | 0.0278 | $-0.0246$ |
| 23 | 0.587 48 | 1.223 30 | $-0.3522$ | $-0.1579$ | $-0.3179$ | 0.0647 | 0.0267 | $-0.0222$ |
| 24 | 0.587 47 | 1.223 36 | $-0.3523$ | $-0.1579$ | $-0.3178$ | 0.0648 | 0.0261 | $-0.0208$ |
| 25 | 0.587 50 | 1.222 90 | $-0.3508$ | $-0.1612$ | $-0.3146$ | 0.0648 | 0.0257 | $-0.0198$ |
| 26 | 0.587 50 | 1.222 94 | $-0.3509$ | $-0.1609$ | $-0.3148$ | 0.0649 | 0.0254 | $-0.0191$ |
| 27 | 0.587 50 | 1.222 96 | $-0.3510$ | $-0.1607$ | $-0.3151$ | 0.0649 | 0.0251 | $-0.0184$ |
| 28 | 0.587 50 | 1.222 93 | $-0.3509$ | $-0.1610$ | $-0.3146$ | 0.0649 | 0.0248 | $-0.0177$ |
| 29 | 0.587 50 | 1.222 93 | $-0.3509$ | $-0.1610$ | $-0.3148$ | 0.0650 | 0.0245 | $-0.0169$ |
| 30 | 0.587 50 | 1.222 92 | $-0.3508$ | $-0.1612$ | $-0.3145$ | 0.0650 | 0.0241 | $-0.0161$ |

- **Table 9 (p. 31)** — "Coefficients in asymptotic expansion of $\bar{\rho}_n/\bar{\rho}_{n-1}$ with $\theta = 0.5$."

| $N$ | $\nu$ | $q_0$ | $q_1$ | $q_2$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 0.587 30 | 0.1802 | 0.1884 | 0.5438 | 0.1303 | 0.0420 | 0.0126 |
| 22 | 0.587 41 | 0.1773 | 0.2007 | 0.5268 | 0.1304 | 0.0413 | 0.0141 |
| 23 | 0.587 50 | 0.1751 | 0.2098 | 0.5140 | 0.1305 | 0.0402 | 0.0163 |
| 24 | 0.587 50 | 0.1750 | 0.2103 | 0.5132 | 0.1306 | 0.0400 | 0.0168 |
| 25 | 0.587 52 | 0.1744 | 0.2129 | 0.5093 | 0.1306 | 0.0400 | 0.0169 |
| 26 | 0.587 53 | 0.1744 | 0.2130 | 0.5092 | 0.1306 | 0.0401 | 0.0165 |
| 27 | 0.587 52 | 0.1745 | 0.2123 | 0.5102 | 0.1305 | 0.0402 | 0.0163 |
| 28 | 0.587 52 | 0.1744 | 0.2128 | 0.5094 | 0.1305 | 0.0402 | 0.0163 |
| 29 | 0.587 52 | 0.1745 | 0.2124 | 0.5102 | 0.1306 | 0.0402 | 0.0165 |
| 30 | 0.587 52 | 0.1745 | 0.2126 | 0.5097 | 0.1306 | 0.0400 | 0.0168 |

- **Table 10 (p. 31)** — "Coefficients in asymptotic expansion of $\bar{\rho}_n/\bar{\rho}_{n-2}$ with $\theta = 0.5$."

| $N$ | $\nu$ | $q_0$ | $q_1$ | $q_2$ | $r_0$ | $r_1$ | $r_2$ |
|---:|---:|---:|---:|---:|---:|---:|---:|
| 21 | 0.587 56 | 0.3467 | 0.6716 | 1.1038 | $-0.2605$ | $-0.0202$ | 0.0328 |
| 22 | 0.587 38 | 0.3553 | 0.6377 | 1.1482 | $-0.2491$ | $-0.1113$ | 0.2148 |
| 23 | 0.587 48 | 0.3502 | 0.6592 | 1.1185 | $-0.2486$ | $-0.1150$ | 0.2214 |
| 24 | 0.587 53 | 0.3478 | 0.6694 | 1.1041 | $-0.2503$ | $-0.1007$ | 0.1913 |
| 25 | 0.587 54 | 0.3470 | 0.6727 | 1.0991 | $-0.2506$ | $-0.0975$ | 0.1842 |
| 26 | 0.587 55 | 0.3463 | 0.6757 | 1.0948 | $-0.2511$ | $-0.0937$ | 0.1758 |
| 27 | 0.587 55 | 0.3464 | 0.6753 | 1.0954 | $-0.2508$ | $-0.0956$ | 0.1802 |
| 28 | 0.587 55 | 0.3465 | 0.6751 | 1.0956 | $-0.2506$ | $-0.0979$ | 0.1856 |
| 29 | 0.587 55 | 0.3465 | 0.6751 | 1.0957 | $-0.2504$ | $-0.0999$ | 0.1904 |
| 30 | 0.587 55 | 0.3465 | 0.6747 | 1.0963 | $-0.2503$ | $-0.1012$ | 0.1936 |

- **Table 11 (p. 31)** — "Estimates of $\nu$, $D$ and $AD$ from direct fits with $\theta = 0.5$."

| Highest order terms | $\log \rho_n$: $AD$ | $\log \bar{\rho}_n$: $\nu$ | $\log \bar{\rho}_n$: $D$ | $\bar{\rho}_n/\bar{\rho}_{n-1}$: $\nu$ | $\bar{\rho}_n/\bar{\rho}_{n-2}$: $\nu$ |
|---|---:|---:|---:|---:|---:|
| $\{q_0, r_0\}$ | 1.429 61 | 0.588 75 | 1.202 17 | 0.588 78 | 0.588 71 |
| $\{q_1, r_1\}$ | 1.479 43 | 0.587 54 | 1.219 91 | 0.587 61 | 0.587 78 |
| $\{q_2, r_2\}$ | | 0.587 51 | 1.222 82 | 0.587 52 | 0.587 54 |

- **Table 12 (p. 32)** — "Biased estimates for $\alpha$ from first-order DA."

| $N$ | $\mu=4.684\,02$: $\alpha$ | $\mu=4.684\,02$: $U/T$ | $\mu=4.684\,04$: $\alpha$ | $\mu=4.684\,04$: $U/T$ | $\mu=4.684\,06$: $\alpha$ | $\mu=4.684\,06$: $U/T$ |
|---:|---|---|---|---|---|---|
| 24 | 0.242(28) | 10/10 | 0.241(28) | 10/10 | 0.241(28) | 10/10 |
| 26 | 0.230(11) | 13/13 | 0.229(11) | 13/13 | 0.229(11) | 13/13 |
| 28 | 0.232 5(16) | 13/14 | 0.232 1(16) | 13/14 | 0.231 7(16) | 13/14 |
| 30 | 0.232 51(56) | 15/15 | 0.232 08(54) | 15/15 | 0.231 66(53) | 15/15 |
| 32 | 0.232 51(18) | 15/15 | 0.232 02(16) | 15/15 | 0.231 53(13) | 15/15 |

- **Table 13 (p. 32)** — "Estimates of parameters for $d = 3$ from direct fits with $\theta = 0.5$. These are intermediate results which do not yet take into account variation in $\theta$, a dominant source of uncertainty."

| $\mu$ | $\gamma$ | $\nu$ | $A$ | $D$ |
|---|---|---|---|---|
| 4.684 0431(96) | 1.156 70(51) | 0.587 52(12) | 1.2171(20) | 1.2228(29) |

- **Table 14 (p. 36)** — "Estimates of parameters for $d = 3$. Our direct fit estimates using $c_n$ and $\bar{\rho}_n$ with $n \le 30$ are reported in the top two lines."

| Source | $\mu$ | $\gamma$ | $\nu$ | $A$ | $D$ |
|---|---|---|---|---|---|
| $0.47 \le \theta \le 0.5$ | 4.684 044(11) | 1.156 6(6) | 0.587 4(2) | 1.218(3) | 1.226(6) |
| $0.47 \le \theta \le 0.56$ | 4.684 043(12) | 1.156 8(8) | 0.587 6(5) | 1.216(5) | 1.220(12) |
| [47] $n \le 26$ (2000) | 4.684 04(9) | 1.158 5 | 0.587 55 | 1.205 | 1.225 |
| [46] $n \le 23$ (1992) | 4.683 869(22) | 1.161 93(10) | | | |
| [27] $n \le 21$ (1989) | 4.683 93(9) | 1.161(2) | 0.592(3) | | |
| [36] MC (2004) | 4.684 038(6) | | | | |
| [37] MC (2004) | | 1.157 3(2) | | | |
| [57] MC (2001) | | | 0.587 4(2) | | |
| [6] MC (1998) | | 1.157 5(6) | | | |
| [2] MC (1997) | | | 0.587 56(5) | | |
| [45] MC (1995) | | | 0.587 7(6) | | |
| [21] FT $d = 3$ (1998) | | 1.159 6(20) | 0.588 2(11) | | |
| [21] FT $\varepsilon$ (1998) | | 1.157 5(60) | 0.587 5(25) | | |
| [21] FT $\varepsilon$ bc (1998) | | 1.157 1(30) | 0.587 8(11) | | |

- **Table 15 (p. 37)** — "Estimates of parameters for $d \ge 4$. We use 'OP' to indicate Monte Carlo results of Owczarek and Prellberg [54], 'DA' for the method of differential approximants, 'ZJ' for the method of Zinn-Justin, 'direct' for the method of direct fitting, '1/d T' for the truncated $1/d$ expansion, and '1/d PB' for the $1/d$ Padé–Borel method. Entries without error indications have large uncertainties."

| Parameter | $d = 4$ | $d = 5$ | $d = 6$ | $d = 7$ | $d = 8$ |
|---|---|---|---|---|---|
| $\mu$ (OP) | 6.774 043(5) | 8.838 544(3) | 10.878 094(4) | 12.902 817(3) | 14.919 257(2) |
| $\mu$ (DA) | 6.775 2(16) | 8.838 56(21) | 10.878 086(12) | 12.902 828(16) | 14.919 255(5) |
| $\mu$ (ZJ) | 6.773 63 $\uparrow$ | 8.838 72 $\downarrow$ | 10.878 134 $\downarrow$ | 12.902 828 $\downarrow$ | 14.919 261 $\downarrow$ |
| $\mu$ (direct) | 6.774 168(32) | 8.838 5451(90) | 10.878 0919(21) | 12.902 8174(53) | 14.919 2552(11) |
| $\mu$ ($1/d$ T) | 6.687 | 8.823 | 10.8749 | 12.902 07 | 14.919 095 |
| $\mu$ ($1/d$ PB) | 6.78(1) | 8.837(3) | 10.877 5(20) | 12.902 8(2) | 14.919 25(10) |
| $A$ (direct) | 1.107 | 1.277 0(2) | 1.158 94(1) | 1.114 18(4) | 1.090 441(4) |
| $A$ ($1/d$ T) | – | 1.204 5 | 1.166 5 | 1.115 4 | 1.090 67 |
| $A$ ($1/d$ PB) | – | 1.231(3) | 1.153 7(10) | 1.113 62(15) | 1.094 10(15) |
| $D$ (OP) | – | 1.476 7(13) | 1.294 0(6) | 1.218 7(3) | 1.176 0(2) |
| $D$ (direct) | 1.035 | 1.477 22(8) | 1.294 52(4) | 1.218 78(1) | 1.176 177(5) |
| $D$ ($1/d$ T) | – | 1.3839 | 1.302 76 | 1.220 148 | 1.176 43 |
| $D$ ($1/d$ PB) | – | 1.42(1) | 1.288(2) | 1.218 0(5) | 1.176 1(1) |

- **Table A1 (p. 39)** — "$\pi_{m,\delta}$." ($m = 4$–$30$, $\delta = 2$–$7$).

| $m$ | $\delta = 2$ | $\delta = 3$ | $\delta = 4$ | $\delta = 5$ | $\delta = 6$ | $\delta = 7$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | $-1$ | 0 | 0 | 0 | 0 | 0 |
| 5 | 3 | 0 | 0 | 0 | 0 | 0 |
| 6 | $-8$ | $-4$ | 0 | 0 | 0 | 0 |
| 7 | 19 | 15 | 0 | 0 | 0 | 0 |
| 8 | $-50$ | $-86$ | $-27$ | 0 | 0 | 0 |
| 9 | 121 | 300 | 106 | 0 | 0 | 0 |
| 10 | $-305$ | $-1\,511$ | $-1\,340$ | $-248$ | 0 | 0 |
| 11 | 736 | 5 297 | 5 333 | 966 | 0 | 0 |
| 12 | $-1\,853$ | $-25\,566$ | $-52\,252$ | $-25\,020$ | $-2\,830$ | 0 |
| 13 | 4 531 | 91 234 | 211 403 | 100 988 | 10 755 | 0 |
| 14 | $-11\,444$ | $-435\,330$ | $-1\,907\,566$ | $-1\,850\,364$ | $-515\,509$ | $-38\,232$ |
| 15 | 28 294 | 1 586 306 | 7 854 601 | 7 635 822 | 2 029 500 | 141 271 |
| 16 | $-71\,803$ | $-7\,568\,792$ | $-68\,777\,498$ | $-123\,248\,980$ | $-64\,816\,437$ | $-11\,448\,832$ |
| 17 | 179 006 | 28 105 857 | 288 074 727 | 517 006 517 | 260 695 401 | 43 562 781 |
| 18 | $-455\,588$ | $-134\,512\,520$ | $-2\,498\,227\,824$ | $-7\,899\,351\,270$ | $-7\,074\,329\,136$ | $-2\,259\,048\,705$ |
| 19 | 1 142 357 | 507 675 751 | 10 626 960 167 | 33 569 520 427 | 28 860 719 280 | 8 752 861 880 |
| 20 | $-2\,914\,236$ | $-2\,438\,375\,322$ | $-92\,047\,793\,514$ | $-500\,752\,577\,733$ | $-724\,291\,034\,691$ | $-375\,104\,500\,306$ |
| 21 | 7 341 457 | 9 330 924 963 | 396 919 882 288 | 2 150 581 793 271 | 2 984 307 507 943 | 1 470 382 570 259 |
| 22 | $-18\,768\,621$ | $-44\,965\,008\,206$ | $-3\,445\,692\,397\,195$ | $-31\,789\,616\,257\,271$ | $-72\,005\,867\,458\,629$ | $-57\,134\,966\,511\,160$ |
| 23 | 47 466 002 | 174 103 216 625 | 15 035 569 992 917 | 137 713 940 393 321 | 298 797 296 949 195 | 225 664 948 525 652 |
| 24 | $-121\,579\,349$ | $-841\,380\,441\,626$ | $-130\,974\,140\,581\,412$ | $-2\,032\,548\,406\,479\,564$ | $-7\,072\,798\,632\,884\,530$ | $-8\,310\,727\,395\,423\,391$ |
| 25 | 308 478 355 | 3 290 830 791 268 | | | | |
| 26 | $-791\,455\,148$ | $-15\,941\,476\,401\,251$ | | | | |
| 27 | 2 013 666 265 | 62 897 919 980 935 | | | | |
| 28 | $-5\,174\,044\,897$ | $-305\,298\,415\,550\,796$ | | | | |
| 29 | 13 195 280 922 | 1 213 812 491 872 081 | | | | |
| 30 | $-33\,949\,508\,883$ | $-5\,901\,490\,794\,431\,276$ | | | | |

- **Table A2 (p. 40)** — "$\pi_{m,\delta}$." ($m = 16$–$24$, $\delta = 8$–$12$).

| $m$ | $\delta = 8$ | $\delta = 9$ | $\delta = 10$ | $\delta = 11$ | $\delta = 12$ |
|---:|---:|---:|---:|---:|---:|
| 16 | $-593\,859$ | 0 | 0 | 0 | 0 |
| 17 | 2 136 990 | 0 | 0 | 0 | 0 |
| 18 | $-272\,284\,377$ | $-10\,401\,712$ | 0 | 0 | 0 |
| 19 | 1 002 540 792 | 36 572 274 | 0 | 0 | 0 |
| 20 | $-79\,389\,607\,706$ | $-6\,916\,928\,958$ | $-202\,601\,898$ | 0 | 0 |
| 21 | 296 580 166 041 | 24 752 523 462 | 698 531 550 | 0 | 0 |
| 22 | $-18\,991\,828\,571\,041$ | $-2\,845\,232\,717\,076$ | $-187\,336\,983\,764$ | $-4\,342\,263\,000$ | 0 |
| 23 | 71 607 362 439 324 | 10 298 433 232 362 | 654 746 926 835 | 14 729 974 326 | 0 |
| 24 | $-4\,089\,518\,594\,710\,646$ | $-940\,637\,759\,037\,584$ | $-104\,821\,777\,374\,466$ | $-5\,399\,047\,490\,020$ | $-101\,551\,822\,350$ |

- **Table A3 (p. 41)** — "$r_{m,\delta}$." ($m = 4$–$30$, $\delta = 2$–$7$).

| $m$ | $\delta = 2$ | $\delta = 3$ | $\delta = 4$ | $\delta = 5$ | $\delta = 6$ | $\delta = 7$ |
|---:|---:|---:|---:|---:|---:|---:|
| 4 | 0 | 0 | 0 | 0 | 0 | 0 |
| 5 | 3 | 0 | 0 | 0 | 0 | 0 |
| 6 | $-2$ | 0 | 0 | 0 | 0 | 0 |
| 7 | 19 | 15 | 0 | 0 | 0 | 0 |
| 8 | $-20$ | $-4$ | 0 | 0 | 0 | 0 |
| 9 | 125 | 298 | 106 | 0 | 0 | 0 |
| 10 | $-142$ | $-116$ | 50 | 0 | 0 | 0 |
| 11 | 756 | 5 293 | 5 407 | 966 | 0 | 0 |
| 12 | $-908$ | $-1\,748$ | 2 596 | 1 092 | 0 | 0 |
| 13 | 4 651 | 92 352 | 217 915 | 103 652 | 10 755 | 0 |
| 14 | $-5\,866$ | $-20\,354$ | 131 382 | 123 752 | 17 014 | 0 |
| 15 | 29 298 | 1 635 204 | 8 259 099 | 8 006 364 | 2 087 098 | 141 271 |
| 16 | $-38\,772$ | $-151\,826$ | 6 388 800 | 10 689 852 | 3 502 180 | 259 148 |
| 17 | 187 890 | 29 528 009 | 309 549 227 | 553 251 595 | 273 897 083 | 44 651 913 |
| 18 | $-256\,882$ | 1 278 760 | 296 929 090 | 833 860 050 | 497 935 412 | 86 977 956 |
| 19 | 1 212 409 | 543 884 539 | 11 678 266 645 | 36 649 327 719 | 30 892 753 566 | 9 143 099 504 |
| 20 | $-1\,697\,476$ | 97 253 034 | 13 365 532 342 | 61 812 465 594 | 60 930 016 102 | 18 995 212 456 |
| 21 | 7 867 353 | 10 199 601 195 | 446 192 990 524 | 2 394 416 093 217 | 3 249 327 197 509 | 1 560 447 905 709 |
| 22 | $-11\,237\,646$ | 3 153 169 354 | 589 944 786 900 | 4 460 020 424 324 | 6 911 804 871 782 | 3 446 582 798 592 |
| 23 | 51 362 358 | 194 242 768 721 | 17 288 192 341 291 | 156 284 036 525 425 | 330 519 809 708 571 | 242 813 958 590 662 |
| 24 | $-74\,621\,132$ | 84 105 863 986 | 25 752 215 129 708 | 317 387 352 958 176 | 752 352 026 288 734 | 566 890 329 449 136 |
| 25 | 337 011 419 | 3 747 592 552 768 | | | | |
| 26 | $-496\,595\,594$ | 2 061 502 580 308 | | | | |
| 27 | 2 220 181 989 | 73 105 694 028 337 | | | | |
| 28 | $-3\,311\,032\,564$ | 48 288 532 248 224 | | | | |
| 29 | 14 677 154 178 | 1 439 625 055 822 687 | | | | |
| 30 | $-22\,116\,633\,042$ | 1 100 771 160 651 506 | | | | |

- **Table A4 (p. 42)** — "$r_{m,\delta}$." ($m = 16$–$24$, $\delta = 8$–$12$).

| $m$ | $\delta = 8$ | $\delta = 9$ | $\delta = 10$ | $\delta = 11$ | $\delta = 12$ |
|---:|---:|---:|---:|---:|---:|
| 16 | 0 | 0 | 0 | 0 | 0 |
| 17 | 2 136 990 | 0 | 0 | 0 | 0 |
| 18 | 4 145 208 | 0 | 0 | 0 | 0 |
| 19 | 1 022 582 952 | 36 572 274 | 0 | 0 | 0 |
| 20 | 2 101 078 756 | 71 405 424 | 0 | 0 | 0 |
| 21 | 307 217 748 067 | 25 128 377 158 | 698 531 550 | 0 | 0 |
| 22 | 666 147 872 258 | 51 671 531 788 | 1 337 713 388 | 0 | 0 |
| 23 | 75 123 854 243 770 | 10 580 731 025 256 | 662 104 401 197 | 14 729 974 326 | 0 |
| 24 | 170 927 657 160 212 | 22 755 445 969 576 | 1 325 124 449 256 | 27 337 708 760 | 0 |

- **Table A5 (p. 42)** — "Enumeration results for $d = 3$."

| $n$ | $p_n$ | $c_n$ | $\rho_n$ |
|---:|---:|---:|---:|
| 1 | 0 | 6 | 6 |
| 2 | 0 | 30 | 72 |
| 3 | 0 | 150 | 582 |
| 4 | 3 | 726 | 4 032 |
| 5 | 0 | 3 534 | 25 566 |
| 6 | 22 | 16 926 | 153 528 |
| 7 | 0 | 81 390 | 886 926 |
| 8 | 207 | 387 966 | 4 983 456 |
| 9 | 0 | 1 853 886 | 27 401 502 |
| 10 | 2 412 | 8 809 878 | 148 157 880 |
| 11 | 0 | 41 934 150 | 790 096 950 |
| 12 | 31 754 | 198 842 742 | 4 166 321 184 |
| 13 | 0 | 943 974 510 | 21 760 624 254 |
| 14 | 452 640 | 4 468 911 678 | 112 743 796 632 |
| 15 | 0 | 21 175 146 054 | 580 052 260 230 |
| 16 | 6 840 774 | 100 121 875 974 | 2 966 294 589 312 |
| 17 | 0 | 473 730 252 102 | 15 087 996 161 382 |
| 18 | 108 088 232 | 2 237 723 684 094 | 76 384 144 381 272 |
| 19 | 0 | 10 576 033 219 614 | 385 066 579 325 550 |
| 20 | 1 768 560 270 | 49 917 327 838 734 | 1 933 885 653 380 544 |
| 21 | 0 | 235 710 090 502 158 | 9 679 153 967 272 734 |
| 22 | 29 764 630 632 | 1 111 781 983 442 406 | 48 295 148 145 655 224 |
| 23 | 0 | 5 245 988 215 191 414 | 240 292 643 254 616 694 |
| 24 | 512 705 615 350 | 24 730 180 885 580 790 | 1 192 504 522 283 625 600 |
| 25 | 0 | 116 618 841 700 433 358 | 5 904 015 201 226 909 614 |
| 26 | 9 005 206 632 672 | 549 493 796 867 100 942 | 29 166 829 902 019 914 840 |
| 27 | 0 | 2 589 874 864 863 200 574 | 143 797 743 705 453 990 030 |
| 28 | 160 810 554 015 408 | 12 198 184 788 179 866 902 | 707 626 784 073 985 438 752 |
| 29 | 0 | 57 466 913 094 951 837 030 | 3 476 154 136 334 368 955 958 |
| 30 | 2 912 940 755 956 084 | 270 569 905 525 454 674 614 | 17 048 697 241 184 582 716 248 |
| 32 | 53 424 552 150 523 386 | | |

- **Table A6 (p. 43)** — "Enumeration results for $d = 4$."

| $n$ | $p_n$ | $c_n$ | $\rho_n$ |
|---:|---:|---:|---:|
| 1 | 0 | 8 | 8 |
| 2 | 0 | 56 | 128 |
| 3 | 0 | 392 | 1 416 |
| 4 | 6 | 2 696 | 13 568 |
| 5 | 0 | 18 584 | 119 960 |
| 6 | 76 | 127 160 | 1 009 440 |
| 7 | 0 | 871 256 | 8 205 656 |
| 8 | 1 434 | 5 946 200 | 65 068 352 |
| 9 | 0 | 40 613 816 | 506 193 144 |
| 10 | 32 616 | 276 750 536 | 3 879 735 776 |
| 11 | 0 | 1 886 784 200 | 29 378 067 080 |
| 12 | 844 432 | 12 843 449 288 | 220 265 711 040 |
| 13 | 0 | 87 456 597 656 | 1 637 726 387 096 |
| 14 | 23 919 864 | 594 876 193 016 | 12 091 336 503 584 |
| 15 | 0 | 4 047 352 264 616 | 88 727 095 777 896 |
| 16 | 723 317 892 | 27 514 497 698 984 | 647 661 676 223 168 |
| 17 | 0 | 187 083 712 725 224 | 4 705 654 523 841 704 |
| 18 | 22 985 014 408 | 1 271 271 096 363 128 | 34 049 855 885 188 128 |
| 19 | 0 | 8 639 846 411 760 440 | 245 482 626 441 965 048 |
| 20 | 759 455 943 180 | 58 689 235 680 164 600 | 1 764 039 730 476 165 824 |
| 21 | 0 | 398 715 967 140 863 864 | 12 638 999 670 514 091 256 |
| 22 | 25 896 526 976 232 | 2 707 661 592 937 721 288 | 90 314 929 495 362 821 216 |
| 23 | 0 | 18 389 434 921 635 285 800 | 643 797 168 943 155 174 632 |
| 24 | 906 280 281 013 716 | 124 852 857 467 211 187 784 | 4 579 056 522 808 853 475 648 |
| 26 | 32 415 166 885 106 016 | | |

- **Table A7 (p. 43)** — "Enumeration results for $d = 5$."

| $n$ | $p_n$ | $c_n$ | $\rho_n$ |
|---:|---:|---:|---:|
| 1 | 0 | 10 | 10 |
| 2 | 0 | 90 | 200 |
| 3 | 0 | 810 | 2 810 |
| 4 | 10 | 7 210 | 34 400 |
| 5 | 0 | 64 250 | 390 250 |
| 6 | 180 | 570 330 | 4 224 040 |
| 7 | 0 | 5 065 530 | 44 258 330 |
| 8 | 5 170 | 44 906 970 | 452 994 880 |
| 9 | 0 | 398 227 610 | 4 554 189 370 |
| 10 | 186 856 | 3 527 691 690 | 45 150 385 960 |
| 11 | 0 | 31 255 491 850 | 442 585 257 210 |
| 12 | 7 762 660 | 276 741 169 130 | 4 298 424 239 520 |
| 13 | 0 | 2 450 591 960 890 | 41 422 888 065 930 |
| 14 | 355 211 280 | 21 690 684 337 690 | 396 562 641 220 520 |
| 15 | 0 | 192 003 889 675 210 | 3 775 000 221 446 410 |
| 16 | 17 452 391 500 | 1 699 056 192 681 930 | 35 759 109 994 183 040 |
| 17 | 0 | 15 035 937 610 909 770 | 337 271 171 816 820 170 |
| 18 | 905 482 413 120 | 133 030 135 015 071 770 | 3 168 963 365 639 859 240 |
| 19 | 0 | 1 177 032 340 670 878 170 | 29 674 213 141 523 338 410 |
| 20 | 49 043 820 354 532 | 10 412 322 608 416 261 050 | 277 027 018 652 760 361 440 |
| 21 | 0 | 92 113 105 222 899 934 010 | 2 579 137 185 681 364 258 410 |
| 22 | 2 750 466 599 904 160 | 814 766 179 787 983 302 090 | 23 952 499 155 763 685 289 000 |
| 23 | 0 | 7 207 026 563 685 440 727 850 | 221 945 733 507 158 827 283 850 |
| 24 | 158 750 348 183 470 420 | 63 742 525 570 299 581 210 090 | 2 052 336 893 487 422 784 497 920 |

- **Table A8 (p. 44)** — "Enumeration results for $d = 6$."

| $n$ | $p_n$ | $c_n$ | $\rho_n$ |
|---:|---:|---:|---:|
| 1 | 0 | 12 | 12 |
| 2 | 0 | 132 | 288 |
| 3 | 0 | 1 452 | 4 908 |
| 4 | 15 | 15 852 | 73 152 |
| 5 | 0 | 173 172 | 1 012 980 |
| 6 | 350 | 1 887 492 | 13 402 992 |
| 7 | 0 | 20 578 452 | 171 862 548 |
| 8 | 13 545 | 224 138 292 | 2 154 376 608 |
| 9 | 0 | 2 441 606 532 | 26 543 662 692 |
| 10 | 679 716 | 26 583 605 772 | 322 653 340 560 |
| 11 | 0 | 289 455 960 492 | 3 879 491 118 732 |
| 12 | 39 976 300 | 3 150 796 704 012 | 46 230 423 160 608 |
| 13 | 0 | 34 298 615 880 372 | 546 792 606 800 628 |
| 14 | 2 617 358 820 | 373 292 253 262 692 | 6 426 234 180 376 752 |
| 15 | 0 | 4 062 873 240 668 412 | 75 112 752 191 837 340 |
| 16 | 185 273 093 790 | 44 214 072 776 280 252 | 873 794 699 391 076 512 |
| 17 | 0 | 481 167 126 859 845 852 | 10 122 684 403 923 474 108 |
| 18 | 13 920 089 014 540 | 5 235 893 033 922 430 692 | 116 838 193 175 893 802 928 |
| 19 | 0 | 56 975 931 806 991 140 292 | 1 344 159 773 521 989 828 132 |
| 20 | 1 096 290 450 188 094 | 619 957 835 069 070 600 132 | 15 418 548 294 824 495 850 720 |
| 21 | 0 | 6 745 858 105 534 183 489 092 | 176 395 640 689 420 430 956 932 |
| 22 | 89 700 671 592 514 860 | 73 398 893 398 168 440 782 892 | 2 013 229 649 322 045 469 598 928 |
| 23 | 0 | 798 629 075 137 768 054 499 292 | 22 927 303 036 559 662 145 100 348 |
| 24 | 7 575 158 745 971 797 850 | 8 689 265 092 167 904 101 731 532 | 260 584 818 024 344 531 410 575 072 |

## Figures
- **Fig. 1 (p. 7)** — "The allocation graph (solid lines) of a two-step walk (broken lines), with connected components $X$, $Y$ and $Z$." *What it shows:* A 2D lattice two-step walk (dashed diagonal/straight segments) and its allocation graph (solid edges/loop) decomposed into $X$ (with loop), $Y$ (with 4-cycle), and $Z$ (tree).
- **Fig. 2 (p. 8)** — "Admissible orientations of the connected components of the allocation graph of figure 1." *What it shows:* The 1 admissible orientation of $X$, 2 admissible orientations of $Y$, and 5 admissible orientations of $Z$.
- **Fig. 3 (p. 12)** — "Laces in $\mathcal{L}_m^{(N)}$ for $N = 1, 2, 3, 4$, with $s_1 = 0$ and $t_N = m$." *What it shows:* Four arc diagrams of intervals $[0, m]$ showing overlapping edges $s_l t_l$ for $N = 1, 2, 3, 4$.
- **Fig. 4 (p. 12)** — "Self-intersections required for a walk $\omega$ with $\prod_{st \in L} U_{st}(\omega) \ne 0$, for the laces with $N = 1, 2, 3, 4$ bonds depicted in figure 3. The picture for $N = 11$ is also shown. A slashed subwalk may have length zero." *What it shows:* Loop diagrams for $N=1$ (polygon), $N=2$ ($\theta$-graph), $N=3, 4$, and $N=11$ with slashed zero-or-more-step subwalks.
- **Fig. 5 (p. 15)** — "Generation of a lace graph via backtracking." *What it shows:* Schematic of $\omega_1$ (current target loop), $\omega_2$ (growing self-avoiding subwalk), and earlier erased subwalks (dashed).
- **Fig. 6 (p. 24)** — "Estimates for $\gamma$ for $d = 3$ from fit of $\log c_n$ with highest-order terms $\{q_1, r_2\}$ for different values of $\delta n$, where $\delta n = 0.69$ minimizes $\Delta^2$." *What it shows:* $\gamma$ vs $n^{-3/2}$ for $\delta n \in [0.39, 0.99]$, showing $\delta n = 0.69$ gives the flattest approach to $n \to \infty$.
- **Fig. 7 (p. 27)** — "Estimates for $\mu$ from $\{q_1, r_2\}$ direct fits." *What it shows:* $\mu$ vs $n^{-5/2}$ for $\log c_n$, $c_n/c_{n-1}$, and $c_n/c_{n-2}$, converging near $4.684\,04$–$4.684\,05$.
- **Fig. 8 (p. 28)** — "Estimates for $\gamma$ from $\{q_1, r_2\}$ direct fits." *What it shows:* $\gamma$ vs $n^{-3/2}$ for the three series forms, extrapolating to $1.1563$–$1.1568$.
- **Fig. 9 (p. 28)** — "Estimate for the amplitude $A$ from $\{q_1, r_2\}$ direct fit of $\log c_n$." *What it shows:* $A$ vs $n^{-3/2}$, extrapolating linearly to $\approx 1.2171$.
- **Fig. 10 (p. 29)** — "Estimates of $\gamma$ for biased values of $\mu$ from $\{q_1, r_2\}$ direct fits. Line acts as a guide for the eye only." *What it shows:* Linear dependence of $\gamma$ on biased $\mu \in [4.684\,02, 4.684\,06]$.
- **Fig. 11 (p. 30)** — "Estimates for $\mu$ from $\{q_1, r_1\}$ direct fits of $\rho_n$ series." *What it shows:* $\mu$ vs $n^{-5/2}$ from $\rho_n$ fits, converging near $4.684\,04$.
- **Fig. 12 (p. 33)** — "Estimates for $\mu$ from $\{q_1, r_2\}$ direct fits and the method of Zinn-Justin, plotted versus $\theta$. Line of best fit to the central estimates ('Best') is also shown." *What it shows:* Linear variation of $\mu$ with $\theta \in [0.46, 0.56]$.
- **Fig. 13 (p. 33)** — "Estimates for $\gamma$ from $\{q_1, r_2\}$ direct fits and the method of Zinn-Justin, plotted versus $\theta$. Line of best fit to the central estimates ('Best') is also shown." *What it shows:* Linear increase of $\gamma$ with $\theta \in [0.46, 0.56]$.
- **Fig. 14 (p. 34)** — "Estimates for $\nu$ from $\{q_2, r_2\}$ fits plotted versus $\theta$. Line of best fit to the central estimates ('Best') is also shown." *What it shows:* Linear increase of $\nu$ with $\theta \in [0.46, 0.56]$.

## Stated limitations, open problems, future work
- p. 4: Whether the $1/d$ expansion for $\mu$ has radius of convergence zero (and whether $\mu$ can be recovered from its $1/d$ coefficients) is open.
- p. 5: No rigorous proof in $d=3$ for $c_n \sim A \mu^n n^{\gamma-1}$, $\bar{\rho}_n \sim D n^{2\nu}$, or in $d=4$ for $c_n \sim A \mu^n (\log n)^{1/4}$, $\bar{\rho}_n \sim D n (\log n)^{1/4}$.
- p. 10: Whether subwalk graphs for $k \ge 3$ allow fast/sub-exponential maximum independent set enumeration.
- p. 20: Whether the alternating signs in $\pi_m$ persist for all $m$ (anti-ferromagnetic singularity at $-z_c$) is not proved.
- p. 36: $n \le 30$ series for $d=3$ have still not reached their asymptotic regimes; error bars on direct fits are not statistical error estimates.

## References worth following
- [1] R. Ahlberg and S. Janson, 1980 Upper bounds for the connective constant (unpublished).
- [4] D. C. Brydges and T. Spencer, *Commun. Math. Phys.* 97 (1985) 125–148.
- [31] T. Hara and G. Slade, *Commun. Math. Phys.* 147 (1992) 101–136.
- [32] T. Hara and G. Slade, *Comb. Probab. Comput.* 4 (1995) 197–215.
- [48] N. Madras and G. Slade, *The Self-Avoiding Walk* (Birkhäuser, 1993).
- [53] J. Noonan, *J. Stat. Phys.* 91 (1998) 871–888.
- [56] A. Pönitz and P. Tittmann, *Electron. J. Combin.* 7 (2000) R21.
- [59] G. Slade, *The Lace Expansion and its Applications*, Lecture Notes in Math. 1879 (Springer, 2006).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 46 pages seen as page images; all 15 main-text tables and 8 appendix tables (A1–A8) verified against page images.
