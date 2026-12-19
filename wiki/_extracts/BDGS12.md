# BDGS12 — Lectures on Self-Avoiding Walks
- **Authors:** Roland Bauerschmidt (University of British Columbia), Hugo Duminil-Copin (Université de Genève), Jesse Goodman (EURANDOM, Technische Universiteit Eindhoven), Gordon Slade (University of British Columbia)
- **Venue / year / identifiers:** arXiv:1206.2092v1 [math.PR], 11 Jun 2012 (Clay Mathematics Institute Summer School & XIV Brazilian Probability School, Búzios, Brazil, August 2010; MSC 2010: Primary 82B41, Secondary 60K35)
- **File:** papers/6_combinatorics_sap/Bauerschmidt-DuminilCopin-Goodman-Slade_2012_Lectures_self-avoiding_walks_1206.2092.pdf   **Pages:** 73
- **Text layer:** ok (verified against page images pp. 1–73)

## Abstract
These lecture notes provide a rapid introduction to a number of rigorous results on self-avoiding walks, with emphasis on the critical behaviour. Following an introductory overview of the central problems, an account is given of the Hammersley–Welsh bound on the number of self-avoiding walks and its consequences for the growth rates of bridges and self-avoiding polygons. A detailed proof that the connective constant on the hexagonal lattice equals $\sqrt{2+\sqrt{2}}$ is then provided. The lace expansion for self-avoiding walks is described, and its use in understanding the critical behaviour in dimensions $d > 4$ is discussed. Functional integral representations of the self-avoiding walk model are discussed and developed, and their use in a renormalisation group analysis in dimension 4 is sketched. Problems and solutions from tutorials are included.

## Notation and conventions
- $\Omega \subset \mathbb{Z}^d$: set of possible steps; nearest-neighbour $\Omega = \{x \in \mathbb{Z}^d : \|x\|_1 = 1\}$ and spread-out $\Omega = \{x \in \mathbb{Z}^d : 0 < \|x\|_\infty \le L\}$ (eq. (1.1), p. 2).
- $\mathcal{W}_n(0, x)$: $n$-step walks $\omega = (\omega(0), \dots, \omega(n))$ with $\omega(0) = 0, \omega(n) = x$; $\mathcal{W}_n = \bigcup_{x \in \mathbb{Z}^d} \mathcal{W}_n(0, x)$ (eqs. (1.2)–(1.3), p. 2).
- $U_{st}(\omega) = -1_{\{\omega(s) = \omega(t)\}}$; partition sums $c_n^{(\lambda)}(x) = \sum_{\omega \in \mathcal{W}_n(0,x)} \prod_{0 \le s < t \le n} (1 + \lambda U_{st}(\omega))$ for $\lambda \in [0, 1]$ ($\lambda = 0$ SRW, $\lambda \in (0,1)$ weakly SAW, $\lambda = 1$ strictly SAW, $c_n = c_n^{(1)}$); Boltzmann weight $g = -\log(1-\lambda)$ (pp. 2–3).
- $\mu_\lambda = \lim_{n\to\infty} (c_n^{(\lambda)})^{1/n}$, $\mu = \mu_1$ (connective constant); two-point function $G_z^{(\lambda)}(x) = \sum_{n=0}^\infty c_n^{(\lambda)}(x) z^n$, susceptibility $\chi^{(\lambda)}(z) = \sum_x G_z^{(\lambda)}(x)$, critical point $z_c^{(\lambda)} = \mu_\lambda^{-1}$ (pp. 3, 6).
- **Def. 2.1 (p. 11):** An $n$-step *bridge* is an $n$-step SAW $\omega$ with $\omega_1(0) < \omega_1(i) \le \omega_1(n)$ for $i = 1, \dots, n$; $b_n$ = number of $n$-step bridges with $\omega(0)=0$ ($b_0 = 1$), $\mu_{\text{Bridge}} = \lim b_n^{1/n} = \sup_{n \ge 1} b_n^{1/n}$.
- **Def. 2.2 (p. 12):** An $n$-step *half-space walk* is an $n$-step SAW $\omega$ with $\omega_1(0) < \omega_1(i)$ for $i = 1, \dots, n$; count $h_n$ ($h_0 = 1$).
- **Def. 2.3 (p. 12):** The *span* of $\omega$ is $\max_{0\le i\le n}\omega_1(i) - \min_{0\le i\le n}\omega_1(i)$; $b_{n,A}$ = number of $n$-step bridges with span $A$.
- Self-avoiding polygon (SAP, p. 15): $2n$-step self-avoiding return with orientation and origin forgotten; count $q_{2n} = \frac{2d c_{2n-1}(e_1)}{2 \cdot 2n}$ ($n \ge 2$), growth constant $\mu_{\text{Polygon}} = \lim q_{2n}^{1/2n}$ (eqs. (2.25)–(2.27), p. 15).
- Hexagonal lattice $\mathbb{H}$ (pp. 17–18): mid-edges $H$; **Def. 3.2 (p. 18):** winding $W_\omega(a, b)$ = total rotation in radians from $a$ to $b$; **Def. 3.3 (p. 18):** holomorphic observable $F_z(x) = \sum_{\omega \subset \Omega : a \to x} e^{-i\sigma W_\omega(a, x)} z^{\ell(\omega)}$.
- **Def. 4.3–4.4 (pp. 32–33):** $\mathcal{B}[a,b]$ graphs on $[a,b]$; $\Gamma$ is *connected* ($\Gamma \in \mathcal{G}[a,b]$) if $(a,b) = \bigcup_{st \in \Gamma} (s,t)$; a *lace* $L \in \mathcal{L}[a,b]$ is a minimally connected graph; $\mathcal{C}(L)$ = compatible edges.
- Bubble diagram $\mathsf{B}(z) = \sum_{x \in \mathbb{Z}^d} G_z(x)^2 = \int_{[-\pi,\pi]^d} |\hat{G}_z(k)|^2 \frac{d^d k}{(2\pi)^d}$ (pp. 27, 32).
- **Def. 6.4–6.5 (p. 46):** Integration $\int F$ of differential forms in Grassmann algebra $\mathcal{N}$ (top degree $2M$ only) and functions $F(K)$ of even forms via Taylor polynomial; **Def. 7.6 (p. 56):** circle product $(F \circ G)(\Lambda) = \sum_{U \in \mathcal{P}_j(\Lambda)} F(\Lambda \setminus U) G(U)$.

## Numbered statements
**Lemma 1.1 (p. 3).** (standard subadditivity, proof in Problem 1.1) If $a_1, a_2, \dots \in \mathbb{R}$ obey $a_{n+m} \le a_n + a_m$ for every $n, m$, then $\lim_{n\to\infty} a_n/n = \inf_{n \ge 1} a_n/n \in [-\infty, \infty)$.

**Theorem 1.2 (p. 4) / Theorem 3.1 (p. 17).** (quoted from Duminil-Copin & Smirnov [24]; proved in §3) The connective constant for the hexagonal lattice $\mathbb{H}$ is $\mu = \sqrt{2 + \sqrt{2}}$.
Proof idea: Show $\mu_{\text{Bridge}} = \mu$, prove the discrete holomorphicity identity (Lemma 3.4) for $F_{z_c}$ at $\sigma = 5/8, z_c = 1/\sqrt{2+\sqrt{2}}$, sum over a finite strip $S_{T,L}$ to get $1 = c_\alpha A_{T,L}(z_c) + B_{T,L}(z_c) + c_\epsilon E_{T,L}(z_c)$ (Lemma 3.5), and deduce $B(z) < \infty$ for $z < z_c$ and either $\chi(z_c) = \infty$ or $B(z_c) = \infty$ (pp. 17–22).

**Proposition 1.3 (p. 6).** (proved here) Fix $\lambda \in [0, 1]$, $z \in (0, z_c^{(\lambda)})$. Then $G_z^{(\lambda)}(x)$ decays exponentially in $x$.

**Theorem 1.4 (p. 8).** (quoted from König [52]) Let $d = 1$. For each $\lambda \in (0, 1)$, there exist $\theta(\lambda) \in (0, 1)$ and $\sigma(\lambda) \in (0, \infty)$ such that for all $u \in \mathbb{R}$,
$$\lim_{n\to\infty} \mathbb{Q}_n^{(\lambda)}\left(\frac{|\omega(n)| - n\theta}{\sigma\sqrt{n}} \le u\right) = \int_{-\infty}^u \frac{e^{-t^2/2}}{\sqrt{2\pi}}\,dt \quad (1.43).$$

**Conjecture 1.5 (p. 9).** (Lawler, Schramm, Werner [54]) For $z = z_c$, the random curve $\omega_\delta$ converges to $\text{SLE}_{8/3}$ from $a$ and $b$ in the domain $\Omega$.

**Theorem 2.4 (p. 12).** (quoted from Hardy & Ramanujan [37]) For an integer $A \ge 1$, let $P_D(A)$ denote the number of ways of writing $A = A_1 + \dots + A_k$ with $A_1 > \dots > A_k \ge 1$, for any $k \ge 1$. Then $\log P_D(A) \sim \pi (A/3)^{1/2}$ as $A \to \infty$ (2.7).

**Proposition 2.5 (p. 12).** (proved here) $h_n \le P_D(n) b_n$ for all $n \ge 1$.

**Theorem 2.6 (p. 13).** (Hammersley–Welsh bound [29], proved here) Fix $B > \pi (2/3)^{1/2}$. Then there is $n_0 = n_0(B)$ independent of the dimension $d \ge 2$ such that
$$c_n \le b_{n+1} e^{B\sqrt{n}} \le \mu^{n+1} e^{B\sqrt{n}} \quad \text{for } n \ge n_0 \quad (2.13).$$
Proof idea: Split a SAW at its last minimum $x_1$-coordinate into two half-space walks ($c_n \le \sum_{m=0}^n h_{n-m} h_{m+1}$, eq. (2.14)), apply Proposition 2.5 and $b_{n-m} b_{m+1} \le b_{n+1}$ (pp. 13–14).

**Corollary 2.7 (p. 14).** (proved here) For $n \ge n_0(B)$, $b_n \ge c_{n-1} e^{-B\sqrt{n-1}} \ge \mu^{n-1} e^{-B\sqrt{n-1}}$ (2.19). In particular, $b_n^{1/n} \to \mu$ and so $\mu_{\text{Bridge}} = \mu$.

**Corollary 2.8 (p. 14).** (proved here) Define the bridge generating function $B(z) = \sum_{n=0}^\infty b_n z^n$. Then $\chi(z) \le \frac{1}{z} e^{2(B(z)-1)}$ (2.20) and in particular $B(1/\mu) = \infty$.

**Theorem 2.9 (p. 16).** (proved here) There is a constant $K = K(d)$ such that, for all $n \ge 1$, $c_{2n+1}(e_1) \ge \frac{K}{n^{d+2}} b_n^2$ (2.28).
Proof idea: Take two $n$-step bridges $\omega, v$ ending at $x$, swap pieces at extremal $\cdot \mathbf{v}$ vertices ($\mathbf{v} \perp x$), and join with a unit step $u$ ($u \cdot \mathbf{v} > 0$) to get a $(2n+1)$-step SAW ending at $u$ (Fig. 4); apply Cauchy–Schwarz (pp. 16–17).

**Corollary 2.10 (p. 17).** (proved here) There is a $C > 0$ such that $\mu^{2n} e^{-C\sqrt{n}} \le c_{2n+1}(e_1) \le (n+1)\mu^{2n+2}$ (2.31). In particular, $\mu_{\text{Polygon}} = \mu$.

**Lemma 3.4 (p. 19).** (proved here, from [24]) If $z = z_c$ and $\sigma = 5/8$, then for every vertex $v \in V(\Omega)$, $(p-v)F_{z_c}(p) + (q-v)F_{z_c}(q) + (r-v)F_{z_c}(r) = 0$ (3.5), where $p, q, r$ are the mid-edges of the three edges adjacent to $v$.

**Lemma 3.5 (p. 20).** (proved here, from [24]) For $z = z_c$, $1 = c_\alpha A_{T,L}(z_c) + B_{T,L}(z_c) + c_\epsilon E_{T,L}(z_c)$ (3.16), where $c_\alpha = \cos(3\pi/8)$ and $c_\epsilon = \cos(\pi/4)$.

**Conjecture 3.6 (p. 23).** (based on Smirnov [70]) For $\Omega \subsetneq \mathbb{C}$ simply connected, $z \in \Omega$, $a, b \in \partial\Omega$ ($\partial\Omega$ smooth near $b$), $\lim_{\delta\to 0} F_\delta(a_\delta, z_\delta) / F_\delta(a_\delta, b_\delta) = (\Phi'(z)/\Phi'(b))^{5/8}$ (3.31), where $\Phi: \Omega \to \mathbb{H}_+$ maps $a \mapsto \infty, b \mapsto 0$.

**Conjecture 3.7 (p. 25).** (based on Smirnov [70]) For the loop $O(n)$ model ($n \in [0, 2]$) with interface $a \to b$: for $z = 1/\sqrt{2 + \sqrt{2-n}}$, the interface converges to $\text{SLE}_\kappa$ with $\kappa = \frac{4\pi}{2\pi - \arccos(-n/2)} \in [8/3, 4]$ (3.36); for $z > 1/\sqrt{2 + \sqrt{2-n}}$, to $\text{SLE}_\kappa$ with $\kappa = \frac{4\pi}{\arccos(-n/2)} \in [4, 8]$ (3.37).

**Theorem 4.1 (p. 26).** (quoted from Hara & Slade [33, 34]) Fix $d \ge 5$, and consider the nearest-neighbour SAW on $\mathbb{Z}^d$. There exist constants $A, D, \epsilon > 0$ such that, as $n \to \infty$,
$$c_n = A\mu^n [1 + O(n^{-\epsilon})] \quad (4.1), \qquad \mathbb{E}_n |\omega(n)|^2 = Dn [1 + O(n^{-\epsilon})] \quad (4.2).$$
Also, $(\omega(\lfloor nt \rfloor)/\sqrt{Dn})_{t \ge 0} \to (B_t)_{t \ge 0}$ in distribution (4.3), where $B_t$ is Brownian motion.

**Theorem 4.2 (p. 26).** (quoted from Hara [30]) Fix $d \ge 5$, and consider the nearest-neighbour SAW on $\mathbb{Z}^d$. There are constants $c, \epsilon > 0$ such that, as $x \to \infty$, $G_{z_c}(x) = \frac{c}{|x|^{d-2}}[1 + O(|x|^{-\epsilon})]$ (4.4).

**Theorem 5.1 (p. 35).** (diagrammatic estimates; $N=1,2$ proved here, general $N$ quoted from [69, Theorem 4.1]) For any $z \ge 0$, $\sum_x \Pi_z^{(1)}(x) \le z|\Omega|\|H_z\|_\infty$ (5.4), $\sum_x (1-\cos k\cdot x)\Pi_z^{(1)}(x) = 0$ (5.5), and for $N \ge 2$,
$$\sum_x \Pi_z^{(N)}(x) \le \|H_z\|_\infty \|G_z * H_z\|_\infty^{N-1} \quad (5.6), \qquad \sum_x (1-\cos k\cdot x)\Pi_z^{(N)}(x) \le N^2 \|(1-\cos k\cdot x)H_z\|_\infty \|G_z * H_z\|_\infty^{N-1} \quad (5.7).$$

**Proposition 5.2 (p. 36).** (quoted from [57, Lemma A.3] and [69, Prop. 5.3]) Let $d > 4$. Then $\int \frac{\hat{D}^2}{(1 - \hat{D})^2} \le \beta$ (5.15) where $\beta = K/(d-4)$ (nearest-neighbour) or $\beta = K/L^d$ (spread-out) (5.16).

**Theorem 5.3 (p. 37).** (proved in §5.3) There are constants $\beta_0$ and $C$, independent of $d$ and $L$, such that when (5.15) holds with $\beta \le \beta_0$ we have $\mathsf{B}(z_c) \le 1 + C\beta$.

**Corollary 5.4 (p. 37).** (proved via differential inequality (4.10)) When (5.15) holds with $\beta \le \beta_0$, then as $z \nearrow z_c$, $\chi(z) \asymp \frac{1}{1 - z/z_c}$ (5.17).

**Lemma 5.5 (p. 37).** (bootstrap lemma, proved via IVT) Let $a < b$ and $f$ continuous on $[z_1, z_2)$ with $f(z_1) \le a$. If $f(z) \le b \implies f(z) \le a$ for all $z \in (z_1, z_2)$, then $f(z) \le a$ on $[z_1, z_2)$.

**Lemma 5.6 (p. 38).** (proved/sketched pp. 39–40) The function $f(z) = \max\{f_1(z), f_2(z), f_3(z)\}$ (eqs. (5.22)–(5.24)) is continuous on $[0, z_c)$ with $f(0) = 1$, and for each $z \in (0, z_c)$, $f(z) \le 4 \implies f(z) \le 1 + O(\beta)$ (5.27).

**Lemma 6.1 (p. 43).** (proved here) For $C = A^{-1}$ with positive Hermitian part, $Z_C = (2\pi i)^M / \det A$ (6.7).

**Lemma 6.2 (p. 43).** (Gaussian integration by parts, proved here) $\int \bar{\varphi}_a F\,d\mu_C = \sum_{x=1}^M C_{ax} \int \frac{\partial F}{\partial \varphi_x}\,d\mu_C$ (6.11).

**Lemma 6.3 (p. 44).** (Wick's theorem / permanent, proved here) $\int \prod_{l=1}^k \bar{\varphi}_{x_l}\varphi_{y_l}\,d\mu_C = \sum_{\sigma \in S_k} \prod_{l=1}^k C_{x_l, y_{\sigma(l)}}$ (6.14).

**Lemma 6.7 (p. 47).** (self-normalisation, proved here) If $A$ is a complex $M \times M$ matrix with positive Hermitian part, then $\int e^{-S_A} = 1$ (6.32).

**Lemma 6.9 (p. 48).** (proved/sketched here; details [11, Prop. 4.4]) If $A$ has positive Hermitian part and $F: \mathbb{R}^M \to \mathbb{C}$ is nice, then $\int e^{-S_A} F(\tau) = F(0)$ (6.38).

**Lemma 6.10 (p. 48).** (quoted [11]) $\int e^{-S_A} \bar{\varphi}_a F = \sum_{x \in \Lambda} C_{ax} \int e^{-S_A} \frac{\partial F}{\partial \varphi_x}$ (6.41).

**Theorem 6.11 (p. 48).** (proved here) For $C = A^{-1}$ with positive Hermitian part and $a, b \in \Lambda$,
$$\sum_{\omega \in \mathcal{S}_{a,b}(\Lambda)} C^\omega = \int e^{-S_A} \bar{\varphi}_a \varphi_b \prod_{x \ne a,b} (1 + \tau_x) \quad (6.43).$$

**Theorem 7.1 (p. 50).** (quoted from Brydges & Slade [12, 13]; proof sketched in §7) Let $d \ge 4$. For $g \ge 0$ sufficiently small, there exists $c_g > 0$ such that for the continuous-time weakly SAW, $G_{\nu_c(g)}^{(g)}(x) = \frac{c_g}{|x|^{d-2}}(1 + o(1))$ as $|x| \to \infty$ (7.8).

**Theorem 7.2 (p. 51).** (finite-volume approximation via Simon–Lieb) Let $d \ge 1, g > 0, x \in \mathbb{Z}^d$. For all $\nu \ge \nu_c$, $G_\nu(x) = \lim_{\nu' \searrow \nu} \lim_{N\to\infty} G_{\nu'}^\Lambda(x)$ (7.10) on $\Lambda = \mathbb{Z}^d / L^N \mathbb{Z}^d$.

**Theorem 7.3 (p. 52).** (quoted [9]; [11, Thm 5.1]) For $\nu > \nu_c$ and $\Lambda$ large enough, $G_\nu^\Lambda(x) = \int e^{-\sum_{v \in \Lambda} (\tau_{\Delta,v} + g\tau_v^2 + \nu\tau_v)} \bar{\varphi}_0 \varphi_x$ (7.14).

**Proposition 7.4 (p. 53).** (quoted [9, 13]) Let $F \in \mathcal{N}$ and $C_1, C'$ have positive-definite Hermitian parts. Then $\mathbb{E}_{C' + C_1} F = \mathbb{E}_{C'}(\mathbb{E}_{C_1} \theta F)$ (7.27).

**Theorem 7.5 (p. 54).** (finite-range decomposition; extends [8], see [4, 13]) Let $d > 2, N \in \mathbb{Z}_+$, $\Lambda = \mathbb{Z}^d/L^N\mathbb{Z}^d$ ($L$ large dyadic), $m^2 > 0$, $C = (-\Delta + m^2)^{-1}$. There exist positive-definite $C_1, \dots, C_N$ such that $C = \sum_{j=1}^N C_j$, $C_j(x,y) = 0$ for $|x-y| \ge \frac{1}{2}L^j$, and for $j < N$, $|\nabla_x^\alpha \nabla_y^\beta C_j(x,y)| \le c L^{-(j-1)(2[\phi] - (|\alpha|_1 + |\beta|_1))}$ (7.31), where $[\phi] = \frac{1}{2}(d-2)$.

**Theorem 7.7 (p. 57).** (RG flow, quoted [13]) For $d \ge 4$ and $g > 0$ sufficiently small, there exist $V_j$ (eq. (7.40)) and $K_j: \mathcal{P}_j \to \mathcal{N}$ such that $Z_j(\Lambda) = (I_j \circ K_j)(\Lambda)$ obeys $Z_{j+1} = \mathbb{E}_{C_{j+1}} \theta Z_j$ and flow equations (7.42)–(7.45).

**Theorem 7.8 (p. 58).** (infrared asymptotic freedom, quoted [13]) If $g > 0$ is sufficiently small, there exists $z_0$ such that $\lim_{m^2 \searrow 0}\lim_{N\to\infty} V_N = \lambda_\infty(\sigma\bar{\varphi}_0 + \bar{\sigma}\varphi_x) + q_\infty \sigma\bar{\sigma}$ (7.46) with $\lambda_\infty > 0, q_\infty \sim \lambda_\infty^2 (-\Delta_{\mathbb{Z}^d})_{0x}^{-1}$ and $\lim_{m^2 \searrow 0}\lim_{N\to\infty} K_N(\Lambda) = 0$ (7.47).

## Key equations and quantitative claims outside numbered statements
- Bounds on $\mu$: $d \le \mu \le 2d - 1$ (eq. (1.13), p. 4); improved in Problem 1.2 (pp. 59–60) for $d=2$ to $17^{1/4} \le \mu \le 26^{1/3}$; rigorous $d=2$ bounds $\mu \in [2.625\,622, 2.679\,193]$ (eq. (1.14), p. 4, from Jensen [47] and Pönitz–Tittmann [64]); numerical $d=2$ estimate $\mu = 2.638\,158\,530\,31(3)$ [45] (eq. (1.15), p. 4); $d=3$ estimates $\mu = 4.684043(12)$, $\gamma = 1.1568(8)$, $\nu = 0.5876(5)$ [21] and MC $\gamma = 1.1575(6)$ [16], $\nu = 0.587597(7)$ [20] (p. 9).
- $1/d$ expansion and Graham's Borel-type error bound [26] (pp. 4–5): $\mu(d) \sim \sum_{i=-1}^\infty a_i (2d)^{-i}$ (1.19), $|z_c - \sum_{i=1}^{M-1} \alpha_i (2d)^{-i}| \le C^M M! (2d)^{-M}$ (1.20). Problem 5.1 derives $\mu = 2d - 1 - (2d)^{-1} + O((2d)^{-2})$ (eq. (5.43), p. 41).
- Kesten's ratio limit (1963) [50] (p. 4): $\lim_{n\to\infty} c_{n+2}/c_n = \mu^2$ (1.17), and Kesten's upper bound for $d \ge 3$: $\mu^n \le c_n \le \mu^n \exp(\kappa n^{2/(d+2)} \log n)$ (eq. (1.26), p. 6).
- Predicted critical exponents (pp. 5–8): $\gamma = 1$ ($d=1$), $43/32$ ($d=2$), $1.16\dots$ ($d=3$), $1$ ($d \ge 4$, with $(\log n)^{1/4}$ in $d=4$); $\nu = 1$ ($d=1$), $3/4$ ($d=2$), $0.588\dots$ ($d=3$), $1/2$ ($d \ge 4$, with $(\log n)^{1/4}$ in $d=4$); Fisher's relation $\gamma = (2-\eta)\nu$ (1.40). Best rigorous lower bound for $\mathbb{E}_n^{(1)}|\omega(n)|^2$: $c n^{4/3d}$ (Madras, unpublished, p. 6).
- Differential inequality for susceptibility (p. 27, eq. (4.10)): $\frac{d}{dz}(z\chi(z)) \ge \frac{\chi(z)^2}{\mathsf{B}(z)}$, implying $\chi(z) \le \frac{\mathsf{B}(z_c)}{1 - z/z_c}$ (4.11).
- Lace expansion identity (p. 29, eq. (4.16)): $c_n(x) = (c_1 * c_{n-1})(x) + \sum_{m=2}^n (\pi_m * c_{n-m})(x)$, and $\hat{G}_z(k) = (1 - z|\Omega|\hat{D}(k) - \hat{\Pi}_z(k))^{-1}$ (4.31), $z_c = |\Omega|^{-1}(1 - \hat{\Pi}_{z_c}(0))$ (4.36).
- Infrared bound (p. 40, eq. (5.38)): $\hat{G}_z(k) \le a \hat{C}_{p(z)}(k)$ for $k \in [-\pi,\pi]^d, z \in (0, z_c)$ in sufficiently high $d$.
- 4D hierarchical WSAW end-to-end distance (Brydges–Imbrie [9], p. 50, eq. (7.9)): $\sim c T^{1/2}(\log T)^{1/8}(1 + \frac{\log\log T}{32\log T} + O((\log T)^{-1}))$.

## Methods / algorithms
1. **Bridges & Hammersley–Welsh (§2, pp. 11–17):** Decompose half-space walks at alternating extrema and reflect to obtain bridges ($h_n \le P_D(n) b_n$); split SAWs at last minimum $x_1$-coordinate into two half-space walks to get $c_n \le b_{n+1} e^{B\sqrt{n}}$. Bridge-swapping gives $c_{2n+1}(e_1) \ge K n^{-(d+2)} b_n^2$ and $\mu_{\text{Polygon}} = \mu$.
2. **Hexagonal lattice connective constant (§3, pp. 17–22):** Define holomorphic observable $F_z(x)$ with winding weight $e^{-i\sigma W_\omega(a,x)}$; pair/triplet cancellation at $\sigma = 5/8, z_c = 1/\sqrt{2+\sqrt{2}}$ gives discrete analyticity; sum over strip $S_{T,L}$ and deduce $B(z_c) = \infty$ or $\chi(z_c) = \infty$.
3. **Lace expansion & bootstrap (§4–5, pp. 27–41):** Derive $\pi_m(y)$ by repeated inclusion-exclusion; bound $\Pi_z^{(N)}$ in terms of $G_z, H_z$ (Theorem 5.1); apply bootstrap Lemma 5.5 to $f = \max\{f_1, f_2, f_3\}$ coupled to SRW at $p(z)$ to prove $\mathsf{B}(z_c) < \infty$, infrared bound, and $\chi(z) \asymp (1 - z/z_c)^{-1}$.
4. **Supersymmetric integral representation & RG (§6–7, pp. 42–58):** Rewrite $G_\nu^\Lambda(x)$ using boson $(\varphi,\bar{\varphi})$ and fermion $(\psi,\bar{\psi})$ fields (Theorem 6.11, 7.3); decompose $C = (-\Delta + m^2)^{-1}$ into finite-range covariances $C_j$ (Theorem 7.5); integrate fluctuation fields scale-by-scale via circle product $Z_j = I_j \circ K_j$ to prove infrared asymptotic freedom in $d \ge 4$.

## Tables
None.

## Figures
- **Fig. 1 (p. 12)** — "A half-space walk is decomposed into bridges, which are reflected to form a single bridge." *What it shows:* A 2D half-space walk from $0$ decomposed at extrema $\omega(n_1), \omega(n_2), \omega(n_3)$ with spans $A_1, A_2, A_3$, and the reflected continuation (dashed).
- **Fig. 2 (p. 13)** — "The decomposition of a self-avoiding walk into two half-space walks." *What it shows:* A 2D walk from $0$ to $\omega(n)$ split at its last minimal $x_1$-vertex $\omega(m)$ with auxiliary vertex $\omega(m) - e_1$.
- **Fig. 3 (p. 15)** — "Concatenation of a 10-step polygon and a 14-step polygon to produce a 24-step polygon in $\mathbb{Z}^2$." *What it shows:* Two polygons joined by removing a rightmost/leftmost vertical bond and adding two horizontal bridging bonds.
- **Fig. 4 (p. 16)** — "Proof of Theorem 2.9. Here $n = 12$. (a) The $n$-step bridges $\omega$ and $v$, and the vector $\mathbf{v}$. (b) The derived walks $\overline{\omega}$ and $\overline{v}$. (c) The $(2n+1)$-step walk $\rho$; here $u = (1,0)$. The shaded lines are the hyperplanes orthogonal to $\mathbf{v}$." *What it shows:* Three-stage diagram illustrating the bridge-swapping and concatenation construction.
- **Fig. 5 (p. 18)** — "Left: A domain $\Omega$ whose boundary mid-edges are pictured by small black squares. Vertices of $V(\Omega)$ correspond to circles. Right: Winding of a SAW $\omega$." *What it shows:* Hexagonal lattice domain $\Omega$ and two paths illustrating $W_\gamma(a,b) = 0$ and $W_\gamma(a,b) = 2\pi$.
- **Fig. 6 (p. 19)** — "Left: a pair of walks visiting the three mid-edges and matched together. Right: a triplet of walks, one visiting one mid-edge, the two others visiting two mid-edges, which are matched together." *What it shows:* Schematic of the involution pairing $\gamma_1, \gamma_2$ and grouping $\gamma_1, \gamma_2, \gamma_3$ in Lemma 3.4.
- **Fig. 7 (p. 21)** — "Domain $S_{T,L}$ and boundary parts $\alpha, \beta, \epsilon$ and $\bar{\epsilon}$." *What it shows:* Parallelogram-shaped hexagonal strip domain $T$ cells wide and $L$ cells high with boundary mid-edges marked.
- **Fig. 8 (p. 25)** — "Phase diagram for $O(n)$ models." *What it shows:* $(z, n)$ plane for $n \in [0, 2]$ showing the critical curve $z = 1/\sqrt{2 + \sqrt{2-n}}$ separating the sub-critical phase from the dense $\text{SLE}_\kappa$ ($\kappa \in [4,8]$) phase, with dilute $\text{SLE}_\kappa$ ($\kappa \in [8/3,4]$) on the curve.
- **Fig. 9 (p. 37)** — "The definition of $p(z)$." *What it shows:* Plots of $\hat{C}_z(0)$ and $\chi(z)$ vs $z$, showing $p(z) < z_0$ matched horizontally to $\chi(z)$ at $z < z_c$.
- **Fig. 10 (p. 45)** — "Self-avoiding walk from $a$ to $b$ with loop background. Loops can have length zero. The loops will be eliminated by the use of differential forms." *What it shows:* A 2D grid with a SAW from $a$ to $b$ surrounded by closed loops and isolated occupied sites (zero-length loops).
- **Fig. 11 (p. 55)** — "The four small shaded squares represent a polymer in $\mathcal{P}_0$, and the three larger shaded squares represent its closure in $\mathcal{P}_1$." *What it shows:* Nested grid of $L \times L$ blocks illustrating $\mathcal{P}_0 \to \mathcal{P}_1$ closure.
- **Fig. 12 (p. 60)** — "Left: The walk does contain a unit square. Right: The walk only takes steps east, north, or in east-north-west-north patterns (thick line)." *What it shows:* Two 2D lattice paths illustrating the upper and lower bound constructions for $\mu$ in Problem 1.2.
- **Fig. 13 (p. 60)** — "Trapped walk." *What it shows:* A 2D spiral walk ending at a site with all neighbors occupied.
- **Fig. 14 (p. 63)** — "Laces in $\mathcal{L}^{(N)}[a,b]$ for $N = 1, 2, 3, 4$, with $s_1 = a$ and $t_N = b$." *What it shows:* Arc diagrams of minimal laces for $N=1,2,3,4$.
- **Fig. 15 (p. 64)** — "(a) A connected graph $\Gamma$ and its associated lace $L = \mathsf{L}_\Gamma$. (b) The dotted edges are compatible with the lace $L$. (c) The dotted edge is not compatible with the lace $L$." *What it shows:* Three arc diagrams on $[a,b]$ illustrating $\mathsf{L}_\Gamma$ and $\mathcal{C}(L)$.

## Stated limitations, open problems, future work
- p. 4: Open (for $d = 2, 3, 4$) to prove $\lim_{n\to\infty} c_{n+1}/c_n = \mu$ (1.18).
- pp. 4–5: Open whether the $1/d$ series for $\mu(d)$ has radius of convergence $0$, and extending Graham's Borel bound (1.20) to complex $d$.
- p. 6: Open to improve the Hammersley–Welsh bound (Theorem 2.6) in $d=2,3,4$ beyond Kesten's $\exp(\kappa n^{2/(d+2)} \log n)$ (1.26); open to prove $c n \le \mathbb{E}_n^{(1)}|\omega(n)|^2 \le C n^{2-\epsilon}$ (1.30) or even $c n^{2/d} \le \mathbb{E}_n^{(1)}|\omega(n)|^2$.
- p. 8: Open (in $d=1$) to prove $\theta(\lambda)$ is increasing in $\lambda$.
- pp. 8–9, 23, 25: Open to prove existence and conformal invariance of the 2D SAW scaling limit ($\text{SLE}_{8/3}$, Conjecture 1.5), Conjecture 3.6, and Conjecture 3.7 for $O(n)$ models.
- p. 9: For $d=3$, no rigorous results for critical exponents and no mathematically well-defined candidate for the scaling limit.
- p. 49: Work in progress to extend the 4D RG program to a spread-out discrete-time strictly SAW on $\mathbb{Z}^4$.

## References worth following
- [12] D. Brydges and G. Slade, Renormalisation group analysis of weakly self-avoiding walk in dimensions four and higher, *Proc. ICM* (2010).
- [14] D. C. Brydges and T. Spencer, *Commun. Math. Phys.* 97 (1985), 125–148.
- [21] N. Clisby, R. Liang, and G. Slade, *J. Phys. A: Math. Theor.* 40 (2007), 10973–11017.
- [24] H. Duminil-Copin and S. Smirnov, The connective constant of the hexagonal lattice equals $\sqrt{2+\sqrt{2}}$, arXiv:1007.0575 (2010).
- [29] J. M. Hammersley and D. J. A. Welsh, *Quart. J. Math. Oxford (2)* 13 (1962), 108–110.
- [30] T. Hara, *Ann. Probab.* 36 (2008), 530–593.
- [33] T. Hara and G. Slade, *Commun. Math. Phys.* 147 (1992), 101–136.
- [34] T. Hara and G. Slade, *Reviews in Math. Phys.* 4 (1992), 235–327.
- [50] H. Kesten, *J. Math. Phys.* 4 (1963), 960–969.
- [54] G. F. Lawler, O. Schramm, and W. Werner, *Proc. Symposia Pure Math.* 72 (2004), 339–364.
- [57] N. Madras and G. Slade, *The self-avoiding walk*, Birkhäuser (1993).
- [69] G. Slade, *The lace expansion and its applications*, Lecture Notes in Math. 1879, Springer (2006).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 73 pages seen as page images; all theorems, propositions, lemmas, corollaries, conjectures, and figure captions verified against page images.
- ⚠ In eq. (5.38) (p. 40), the range is printed as $k \in [\pi, \pi]^d$ (typo for $[-\pi, \pi]^d$).
