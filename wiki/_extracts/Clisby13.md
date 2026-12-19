# Clisby13 — Calculation of the connective constant for self-avoiding walks via the pivot algorithm
- **Authors:** Nathan Clisby (ARC Centre of Excellence for Mathematics and Statistics of Complex Systems, Department of Mathematics and Statistics, The University of Melbourne, VIC 3010, Australia)
- **Venue / year / identifiers:** arXiv:1302.2106v1 [cond-mat.stat-mech], 8 Feb 2013
- **File:** papers/6_combinatorics_sap/Clisby_2013_Connective_constant_SAW_pivot_algorithm_1302.2106.pdf   **Pages:** 10
- **Text layer:** ok (verified against page images pp. 1–10)

## Abstract
We calculate the connective constant for self-avoiding walks on the simple cubic lattice to unprecedented accuracy, using a novel application of the pivot algorithm. We estimate that $\mu = 4.684\,039\,931 \pm 0.000\,000\,027$. Our method also provides accurate estimates of the number of self-avoiding walks, even for walks with millions of steps.

## Notation and conventions
- $N$-step SAW $\omega$: map $\omega: \{0, 1, \dots, N\} \to \mathbb{Z}^3$ with $\omega(0) = 0$, $|\omega(i+1) - \omega(i)| = 1$, and $\omega(i) \ne \omega(j)$ for $i \ne j$ (p. 1).
- $c_N$: number of $N$-step SAWs on the simple cubic lattice; conjectured asymptotic form $c_N \sim A \mu^N N^{\gamma-1} (1 + O(N^{-\Delta_1}))$ (eq. (1), p. 1).
- $\Omega$: coordination number of the lattice ($\Omega = 6$ for the simple cubic lattice) (p. 3).
- Concatenation $\omega_1 \circ \omega_2$: place root of $\omega_1$ at $(0,0,0)$ and root of $\omega_2$ at $(1,0,0)$, fusing $M$- and $N$-step walks into an $(M+N+1)$-step walk (p. 2).
- Indicator $B(\omega_1, \omega_2) = 1$ if $\omega_1 \circ \omega_2$ is self-avoiding, else $0$ (eq. (2), p. 2).
- $B_{M,N} = \langle B(\omega_1, \omega_2) \rangle_{|\omega_1|=M, |\omega_2|=N} = c_{M+N+1} / (\Omega c_M c_N)$ (eqs. (3)–(6), p. 3).
- $\tilde{B}_N \equiv \Omega B_{N,N} = c_{2N+1} / c_N^2$ (eq. (7), p. 3).
- $\mu_N \equiv c_N^{1/N}$; $\log \mu_N^* = \log \mu_N - (\gamma^* - 1)\frac{\log N}{N} - \frac{\log A^*}{N}$ (eqs. (12)–(13), (23), pp. 3, 7).
- $\tau_{\text{int}}(A)$: integrated autocorrelation time for observable $A$; $\tilde{\tau}_{\text{int}}(B)$: in CPU units (pp. 2, 5).

## Numbered statements
**Conjecture 1 (p. 5).** (conjecture) Suppose we have an observable for a polymer system that depends on a single internal distance, $L$. Then the integrated autocorrelation time for this observable is of the same order as the time it takes to make successful pivots at all length scales with respect to this distance.

## Key equations and quantitative claims outside numbered statements
- Quoted prior estimates (p. 1):
  - Square lattice $\mu = 2.638\,158\,530\,35(2)$ (Clisby & Jensen [8], SAPs to 130 steps).
  - Simple cubic lattice: PERM $\mu = 4.684\,038\,6(11)$ (Grassberger [9]); exact enumeration to 36 steps $c_{36} = 2\,941\,370\,856\,334\,701\,726\,560\,670$ and $\mu = 4.684\,040\,1(50)$ (Schram, Barkema, Bisseling [10]).
- Final estimate of connective constant on $\mathbb{Z}^3$ (numerical, pp. 1, 8, 9):
  $$\mu = 4.684\,039\,931 \pm 0.000\,000\,027 \quad (\mu = 4.684\,039\,931(27)),$$
  taken from $\mu_{38797311}^*$, with error bar $\approx 40\times$ smaller than PERM [9].
- Auxiliary inputs used for $\mu_N^*$ (p. 7): $\gamma^* = 1.15696(1)$ (Clisby [17]), $A^* = 1.215(2)$ (Clisby, Liang, Slade [4]), $\Delta_1 = 0.528(12)$ (Clisby [14]).
- Telescoping identity (pp. 3–4, eqs. (8)–(11), (15)):
  $c_{73} = \tilde{B}_{36} c_{36}^2$, $c_{147} = \tilde{B}_{73} \tilde{B}_{36}^2 c_{36}^4$, ..., $c_{38797311} = \tilde{B}_{19398655} \tilde{B}_{9699327}^2 \cdots \tilde{B}_{36}^{2^{19}} c_{36}^{2^{20}}$.
- Autocorrelation scaling (pp. 2, 4–6):
  - Global observables: pivot acceptance probability $O(N^{-p})$ with $p \approx 0.11$ on $\mathbb{Z}^3$, so $\tau_{\text{int}} = O(N^p)$ (p. 2).
  - Concatenation indicator $B$ with uniform pivot selection: $\tau_{\text{int}}(B) = O(N)$ due to minimal zero-atmosphere walks (p. 4).
  - With scale-free pivot selection ($j = \lfloor e^x \rfloor$, $x \sim U(0, \log N)$): $\tau_{\text{int}}(B) = O(N^p \log N)$ and in CPU units $\tilde{\tau}_{\text{int}}(B) = O(N^p \log^2 N)$ using $O(\log N)$ SAW-tree [15] (p. 5).
  - Error contribution scaling: $\sigma(\frac{1}{N}\log \tilde{B}_N) = a_N / \sqrt{t_0}$ with $a_N \sim N^{-1 + (p + \gamma - 1)/2} \approx N^{-0.87}$ (eqs. (18)–(19), pp. 5–6).
- Compute budget (p. 7): 60,000 CPU hours on SunFire X4600M2 machines with 2.3 GHz AMD Opteron CPUs.
- Comparison at small $N$ (p. 9): $c_{295} = 2.014793(3) \times 10^{198}$ on $\mathbb{Z}^3$.

## Methods / algorithms
1. **Telescoping divide-and-conquer (p. 3):** Start from exact $c_{36}$ [10] and recursively double via $c_{2N+1} = \tilde{B}_N c_N^2$ for 20 levels up to $N = 38\,797\,311$.
2. **Initialization (p. 5):** For each length $N \in \{36, 73, \dots, 19\,398\,655\}$, generate two initial $N$-step SAWs via `pseudo_dimerize` [15] and equilibrate with $\ge 20N$ successful uniform pivots (stopping criterion based on attempted pivots to avoid bias).
3. **Scale-free pivot sampling (p. 5):**
   - Pick one of the two walks uniformly at random;
   - Sample $x \sim \text{Uniform}(0, \log N)$ and set pivot site $j = \lfloor e^x \rfloor$;
   - Attempt lattice symmetry pivot via SAW-tree ($O(\log N)$ CPU time);
   - Randomly pivot both walks around their root points (always accepted);
   - Evaluate $B(\omega_1, \omega_2)$ in $O(\log N)$ CPU time and update $\tilde{B}_N$.
4. **CPU allocation (p. 6):** Measure $a_N$ in short test runs and allocate time $t_i \propto a_i$ (eq. (21)) to minimize $\sigma^2 = \sum a_i^2 / t_i$, subject to $\ge 1\%$ of CPU time at each length. Most CPU time goes to $\tilde{B}_{36}$ and $\tilde{B}_{73}$.

## Tables
- **Table 1 (p. 7)** — "Estimates of $\tilde{B}_N$ and $c_N$ with statistical errors." (20 rows: $N = 73$ to $38\,797\,311$, columns: $N$, $\tilde{B}_{(N-1)/2}$, $c_N$, $c_N$ mantissa interval).

| $N$ | $\tilde{B}_{(N-1)/2}$ | $c_N$ | $c_N$ mantissa interval |
|---:|---:|---:|---|
| 73 | 2.47267030(65) | $2.139271\times 10^{49}$ | (2.139270, 2.139271) |
| 147 | 2.20753977(91) | $1.010276\times 10^{99}$ | (1.010275, 1.010277) |
| 295 | 1.9740142(14) | $2.014793\times 10^{198}$ | (2.014790, 2.014796) |
| 591 | 1.7668271(18) | $7.172241\times 10^{396}$ | (7.172218, 7.172264) |
| 1183 | 1.5823991(25) | $8.140025\times 10^{793}$ | (8.139971, 8.140078) |
| 2367 | 1.4178577(36) | $9.394724\times 10^{1587}$ | (9.394599, 9.394850) |
| 4735 | 1.2708081(58) | $1.121626\times 10^{3176}$ | (1.121595, 1.121656) |
| 9471 | 1.1392521(81) | $1.433230\times 10^{6352}$ | (1.433151, 1.433308) |
| 18943 | 1.0214669(91) | $2.098243\times 10^{12704}$ | (2.098013, 2.098474) |
| 37887 | 0.9159517(92) | $4.032592\times 10^{25408}$ | (4.031706, 4.033477) |
| 75775 | 0.8214372(97) | $1.335804\times 10^{50817}$ | (1.335217, 1.336391) |
| 151551 | 0.736643(10) | $1.314444\times 10^{101634}$ | (1.313290, 1.315600) |
| 303103 | 0.660651(10) | $1.141449\times 10^{203268}$ | (1.139445, 1.143457) |
| 606207 | 0.592531(11) | $7.720126\times 10^{406535}$ | (7.693038, 7.747310) |
| 1212415 | 0.531449(11) | $3.167451\times 10^{813071}$ | (3.145262, 3.189797) |
| 2424831 | 0.476654(11) | $4.782146\times 10^{1626142}$ | (4.715379, 4.849858) |
| 4849663 | 0.427497(11) | $9.776394\times 10^{3252284}$ | (9.505309, 1.005521) |
| 9699327 | 0.383408(12) | $3.664531\times 10^{6504569}$ | (3.464124, 3.876531) |
| 19398655 | 0.343919(12) | $4.618409\times 10^{13009138}$ | (4.127077, 5.168235) |
| 38797311 | 0.308455(11) | $6.579250\times 10^{26018276}$ | (5.253839, 8.239029) |

- **Table 2 (p. 8)** — "Estimates of $\mu_N^*$ with statistical error $\sigma(\mu_N^*)$, and contributions to the systematic error." (20 rows: $N = 73$ to $38\,797\,311$).

| $N$ | $\mu_N^*$ | $\sigma(\mu_N^*)$ | $\mu \sigma_\gamma \log N / N$ | $\mu \sigma_A / (AN)$ | $N^{-\Delta_1-1}$ |
|---:|---:|---:|---:|---:|---:|
| 73 | 4.68373253707 | $1.70\times 10^{-8}$ | $2.79\times 10^{-6}$ | $1.07\times 10^{-4}$ | $1.60\times 10^{-3}$ |
| 147 | 4.68392658487 | $2.13\times 10^{-8}$ | $1.60\times 10^{-6}$ | $5.28\times 10^{-5}$ | $5.61\times 10^{-4}$ |
| 295 | 4.68400034315 | $2.40\times 10^{-8}$ | $9.06\times 10^{-7}$ | $2.62\times 10^{-5}$ | $1.97\times 10^{-4}$ |
| 591 | 4.68402683289 | $2.53\times 10^{-8}$ | $5.07\times 10^{-7}$ | $1.31\times 10^{-5}$ | $6.96\times 10^{-5}$ |
| 1183 | 4.68403589477 | $2.60\times 10^{-8}$ | $2.80\times 10^{-7}$ | $6.52\times 10^{-6}$ | $2.46\times 10^{-5}$ |
| 2367 | 4.68403883775 | $2.64\times 10^{-8}$ | $1.54\times 10^{-7}$ | $3.26\times 10^{-6}$ | $8.68\times 10^{-6}$ |
| 4735 | 4.68403971655 | $2.68\times 10^{-8}$ | $8.37\times 10^{-8}$ | $1.63\times 10^{-6}$ | $3.07\times 10^{-6}$ |
| 9471 | 4.68403994072 | $2.70\times 10^{-8}$ | $4.53\times 10^{-8}$ | $8.14\times 10^{-7}$ | $1.08\times 10^{-6}$ |
| 18943 | 4.68403997588 | $2.71\times 10^{-8}$ | $2.44\times 10^{-8}$ | $4.07\times 10^{-7}$ | $3.84\times 10^{-7}$ |
| 37887 | 4.68403996593 | $2.71\times 10^{-8}$ | $1.30\times 10^{-8}$ | $2.04\times 10^{-7}$ | $1.36\times 10^{-7}$ |
| 75775 | 4.68403995443 | $2.71\times 10^{-8}$ | $6.95\times 10^{-9}$ | $1.02\times 10^{-7}$ | $4.79\times 10^{-8}$ |
| 151551 | 4.68403994395 | $2.71\times 10^{-8}$ | $3.69\times 10^{-9}$ | $5.09\times 10^{-8}$ | $1.69\times 10^{-8}$ |
| 303103 | 4.68403993749 | $2.72\times 10^{-8}$ | $1.95\times 10^{-9}$ | $2.54\times 10^{-8}$ | $5.99\times 10^{-9}$ |
| 606207 | 4.68403993406 | $2.72\times 10^{-8}$ | $1.03\times 10^{-9}$ | $1.27\times 10^{-8}$ | $2.12\times 10^{-9}$ |
| 1212415 | 4.68403993235 | $2.72\times 10^{-8}$ | $5.41\times 10^{-10}$ | $6.36\times 10^{-9}$ | $7.49\times 10^{-10}$ |
| 2424831 | 4.68403993145 | $2.72\times 10^{-8}$ | $2.84\times 10^{-10}$ | $3.18\times 10^{-9}$ | $2.65\times 10^{-10}$ |
| 4849663 | 4.68403993096 | $2.72\times 10^{-8}$ | $1.49\times 10^{-10}$ | $1.59\times 10^{-9}$ | $9.36\times 10^{-11}$ |
| 9699327 | 4.68403993069 | $2.72\times 10^{-8}$ | $7.77\times 10^{-11}$ | $7.95\times 10^{-10}$ | $3.31\times 10^{-11}$ |
| 19398655 | 4.68403993058 | $2.72\times 10^{-8}$ | $4.05\times 10^{-11}$ | $3.97\times 10^{-10}$ | $1.17\times 10^{-11}$ |
| 38797311 | 4.68403993052 | $2.72\times 10^{-8}$ | $2.11\times 10^{-11}$ | $1.99\times 10^{-10}$ | $4.14\times 10^{-12}$ |

## Figures
- **Fig. 1 (p. 3)** — "Concatenation of two walks on the square lattice. On the left the indicator function $B(\omega_1, \omega_2) = 1$, while on the right $B(\omega_1, \omega_2) = 0$." *What it shows:* Two pairs of 2D SAWs with root points (black dots) at $(0,0)$ and $(1,0)$ joined by a dashed unit step; on the left they are disjoint, on the right they intersect.
- **Fig. 2 (p. 4)** — "Minimal trapped walk of seven steps on the square lattice (solid line) with a possible extension (dashed line)." *What it shows:* A 7-step spiral walk starting at the black dot $(0,0)$ that visits all neighbors of $(0,0)$ in minimum steps, plus a dashed continuation.
- **Fig. 3 (p. 6)** — "Measured values of $a_N$, which measures the expected error of contributions to equation (15), in units of $\sqrt{\text{seconds}}$. A line of slope $(-1 + (p + \gamma - 1)/2) \approx -0.87$ is included in the plot for comparison." *What it shows:* Log-log plot of $a_N$ vs $N$ from $N \approx 36$ to $\approx 2\times 10^7$, decaying linearly parallel to the reference line of slope $-0.87$.

## Stated limitations, open problems, future work
- p. 8: Extending beyond $N \sim 10^8$ hits memory management and initialization time issues in SAW-tree.
- p. 9: Unclear whether this divide-and-conquer / global-move approach adapts to other approximate enumeration or free-energy problems.
- p. 9: Future optimizations include using a splay tree [24] so pivots near the walk ends take $O(1)$ time, forbidding immediate returns at the concatenation joint, and applying the method to BCC and FCC lattices (and star/confined polymers, plus estimating $\gamma$ in [17]).

## References worth following
- [4] N. Clisby, R. Liang, and G. Slade, *J. Phys. A: Math. Theor.* 40:10973–11017 (2007).
- [8] N. Clisby and I. Jensen, *J. Phys. A: Math. Theor.* 45:115202 (2012).
- [9] P. Grassberger, *J. Phys. A: Math. Gen.* 38:323–331 (2005).
- [10] R. D. Schram, G. T. Barkema, and R. H. Bisseling, *J. Stat. Mech.* 2011:P06019 (2011).
- [14] N. Clisby, *Phys. Rev. Lett.* 104:055702 (2010).
- [15] N. Clisby, *J. Stat. Phys.* 140:349–392 (2010).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 10 pages seen as page images; Tables 1 and 2 verified cell by cell against page images pp. 7–8.
