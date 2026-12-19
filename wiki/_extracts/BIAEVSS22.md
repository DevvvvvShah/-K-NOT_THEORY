# BIAEVSS22 — Entanglement statistics of polymers in a lattice tube and unknotting of 4-plats
- **Authors:** Nicholas R. Beaton, Kai Ishihara, Mahshid Atapour, Jeremy W. Eng, Mariel Vazquez, Koya Shimokawa, Christine E. Soteros
- **Venue / year / identifiers:** arXiv:2204.06186v3 [math.GT] 20 Jan 2025 (dated January 22, 2025)
- **File:** papers/6_combinatorics_sap/Beaton-Ishihara-et-al_2022_Entanglement_statistics_lattice_tube_4-plats_2204.06186.pdf   **Pages:** 42
- **Text layer:** ok

## Abstract
The Knot Entropy Conjecture states that the exponential growth rate of the number of $n$-edge lattice polygons with knot-type $K$ is the same as that for unknot polygons. Moreover, the next order growth follows a power law in $n$ with an exponent that increases by one for each prime knot in the knot decomposition of $K$. We provide the first proof of this conjecture by considering knots and non-split links in tube $\mathbb{T}^*$, an $\infty \times 2 \times 1$ sublattice of the simple cubic lattice. We establish upper and lower bounds relating the asymptotics of the number of $n$-edge polygons with fixed link-type in $\mathbb{T}^*$ to that of the number of $n$-edge unknots. For the upper bound, we prove that polygons can be unknotted by braid insertions. For the lower bound, we prove a pattern theorem for unknots using information from exact transfer-matrices. This work provides new knot theory results for 4-plats and new combinatorics results for lattice polygons. Connections to modelling polymers such as DNA in nanochannels are highlighted.

## Notation and conventions
- Polygons in $\mathbb{Z}^3$ are counted **up to translation**; $p_n$ = number of $n$-edge polygons, $p_n(K)$ = number with knot-type $K$, $f_K$ = number of prime knot factors in the prime decomposition of $K$ ($f_{0_1} \equiv 0$) (pp. 1–2, 5).
- $\mu = \lim_{n\to\infty} (p_n)^{1/n}$, $\mu_{0_1} = \lim_{n\to\infty} (p_n(0_1))^{1/n}$, $\kappa_{0_1} = \log\mu_{0_1}$; entropic exponent $\alpha$ written in $p_n = A n^\alpha \mu^n (1+o(1))$ (note footnote 1, p. 5: statistical mechanics usually writes $\alpha - 3$).
- $\mathbb{T}_{M_1, M_2} \equiv \mathbb{T} = \{(x,y,z) \in \mathbb{Z}^3 : x \ge 0, 0 \le y \le M_1, 0 \le z \le M_2\}$ ($M_1 \times M_2$ tube); $\mathbb{T}^* = \mathbb{T}_{2,1}$ is the $2 \times 1$ tube (pp. 6–7).
- $p_{\mathbb{T}, n}(L)$: number of $n$-edge embeddings of a non-split link type $L$ in $\mathbb{T}$ occupying at least one vertex in $x = 0$; $s(\pi)$: maximal $x$-coordinate (span); $f_L$: number of prime link factors in $L$ (pp. 3, 6–7).
- $\text{trunk}(L) = \min_E \max_{t \in \mathbb{R}} |h^{-1}(t) \cap E|$ where $h(x,y,z)=x$ (p. 7).
- *Hinge* $H_k$: edges/vertices in $x = k$; *section* $S_k$: $x$-edges between $H_{k-1}$ and $H_k$; $r$-*section*: section with $r$ edges; *hidden 2-section*: 4-section reducible to a 2-section by one Type I BFACF $-2$-move (pp. 7, 16–17).
- $1$-*block*, $s$-*block*, *connected sum pattern* (start/proper/end), *link-pattern*, *unknot-pattern* (pp. 7–8).
- $4$-*braid* word $w$ in $\sigma_i^{\pm 1}$ ($i=1,2,3$), *reverse* $\overline{w}$, *inverse* $w^{-1}$, *flipped* $\widehat{w}$ (for 3-braids without $\sigma_3^{\pm 1}$); $4$-*plat diagram* $[_i w]_j$ ($i, j \in \{1, 2\}$) (pp. 9–10).
- $\mathcal{K}_{w_0}(D) := \{\text{link type of } D' \mid w_0' \in S(w_0), D \xrightarrow{w_0'} D'\}$, where $S(w_0) = \{w_0, \overline{w_0}, \widehat{w_0}, \widehat{\overline{w_0}}\}$ (p. 13).
- $\kappa_{\mathbb{T}^*} \equiv \log\mu_{\mathbb{T}^*}$, $\kappa_{\mathbb{T}^*}(0_1) \equiv \log\mu_{\mathbb{T}^*, 0_1}$, $\hat{\kappa}_{\mathbb{T}^*} \equiv \log\hat{\mu}_{\mathbb{T}^*}$ (polygons with no 2-sections), $\hat{\kappa}_{\mathbb{T}^*}(0_1)$ (unknots with no 2-sections) (pp. 20–21, 25).
- Six $(y, z)$ coordinates in a hinge of $\mathbb{T}^*$: $\mathcal{V} = \{a, b, c, d, e, f\}$ (Fig. 14a, p. 23).
- $1$-pattern $\pi = (\beta, \rho)$ where $\beta$ is a 1-block and $\rho \in \Pi(\mathcal{E}_\beta)$; transfer matrices $T(x), A(x), B(x)$ and restricted matrices $\hat{T}(x), \hat{A}(x), \hat{B}(x)$ (pp. 22–24).
- $k(\pi)$: size of the linked part of $\pi$ (sum of sizes of non-trivial pieces when divided at all 2-sections); *localized* ($\langle k \rangle_n = o(n)$), *strongly localized* ($\langle k \rangle_n = O(1)$) (p. 34).

## Numbered statements
- **Conjecture 1 (Knot Entropy (KE) Conjecture [50, 51]) (p. 2).** For any given knot-type $K$, as $n \to \infty$, $p_n(K) = B_K n^{f_K} p_n(0_1)(1 + o(1))$ (1.1), and $p_n(0_1) = A_0 n^{\alpha_{0_1}} \mu_{0_1}^n (1 + o(1))$ (1.2).
- **Theorem 1 (p. 3).** (proved here) Let $L$ be any non-split link embeddable in the $2 \times 1$ tube $\mathbb{T}^*$. Then, for non-trivial $L$ there exist positive constants $\epsilon \in (0, 1)$, $b_L \in \mathbb{R}$, $d_L \in \mathbb{Z}$, $e_L \in \mathbb{Z}$ (independent of $n$) and $N_{L,\epsilon} > 0$ such that for any $n \ge N_{L,\epsilon}$,
  $$\frac{1}{2}\binom{\lfloor \epsilon(n - e_L) \rfloor}{f_L} p_{\mathbb{T}^*, n - e_L}(0_1) \le p_{\mathbb{T}^*, n}(L) \le b_L \binom{n}{f_L} p_{\mathbb{T}^*, n + d_L}(0_1), \qquad (1.3)$$
  where $f_L$ is the number of prime link factors in $L$. There exist $C_1, C_2$ such that for all sufficiently large $n$,
  $$C_1 n^{f_L} p_{\mathbb{T}^*, n}(0_1) \le p_{\mathbb{T}^*, n}(L) \le C_2 n^{f_L} p_{\mathbb{T}^*, n}(0_1). \qquad (1.4)$$
  *Proof idea:* Upper bound from Theorem 2 (inserting $f_L$ braid blocks to unknot $L$); lower bound from Theorem 5 (unknots have a positive density $\epsilon n$ of 2-sections) and Corollary 1 (inserting $f_L$ link-patterns); Corollary 3 (ratio limit) converts (1.3) to (1.4) (pp. 32–33).
- **Proposition 1 ([33, Theorem 1]) (p. 7).** (quoted) A link type $L$ can be confined to $\mathbb{T}_{M_1, M_2}$ if and only if $\text{trunk}(L) < (M_1 + 1)(M_2 + 1)$.
- **Conjecture 2 (KE Conjecture for Lattice Tubes [8]) (p. 7).** For $\mathbb{T} = \mathbb{T}_{M_1, M_2}$ and any non-split link $L$ embeddable in $\mathbb{T}$, $p_{\mathbb{T}, n}(L) = A_{\mathbb{T}, L} n^{\alpha_{\mathbb{T}, L}} (\mu_{\mathbb{T}, 0_1})^n (1 + o(1))$ (2.9) with $\alpha_{\mathbb{T}, 0_1} = 0$, $A_{\mathbb{T}, L} > 0$, $\mu_{\mathbb{T}, 0_1} > 0$, $\alpha_{\mathbb{T}, L} = \alpha_{\mathbb{T}, 0_1} + f_L$.
- **Proposition 2 ([9, Result 4]) (p. 8).** (quoted) For each prime link $L$ embeddable in $\mathbb{T}$, there is a link-pattern of $L$.
- **Proposition 3 ([33, Corollary 2]) (p. 8).** (quoted) If a link type $L$ can be embedded in $\mathbb{T}^*$ then each prime factor of $L$ is a 4-plat. Furthermore, there is an embedding of $L$ in $\mathbb{T}^*$ consisting of a connected sum of $f_L$ link-patterns, one per prime factor.
- **Corollary 1 (p. 8).** (proved here) Consider a link $L$ embeddable in $\mathbb{T}^*$. Any unknot polygon with at least one 2-section can be converted to an embedding of $L$ by $f_L$ insertions of link-patterns at one or more of the 2-sections of the polygon.
- **Theorem 2 (p. 10).** (proved here) Any lattice embedding of a non-split link $L$ in $\mathbb{T}^*$ can be converted to a lattice polygon of the unknot in $\mathbb{T}^*$ by $f_L$ insertions of braid $s$-blocks. The span ($s$) is bounded above by $3c + 8$, where $c$ is the maximum crossing number of the prime factors of $L$.
- **Theorem 3 (p. 10).** (proved here) For any 4-plat $L$, there exists a 3-braid word $w_0$ such that any 4-plat diagram of $L$ can be converted into a diagram of the unknot by inserting one of $w_0, \overline{w_0}, \widehat{w_0}$ and $\widehat{\overline{w_0}}$. Moreover, $w_0$ can be taken so that the number of crossings of $w_0$ is at most the crossing number of $L$.
- **Proposition 4 (p. 11).** (proved here) Let $w_0$ be a 3-braid word with $c$ crossings. There is a span-$3c$ braid block in $\mathbb{T}^*$ representing $w_0$. Moreover, for each type of 4-section there is a braid block in $\mathbb{T}^*$ with span at most $3c + 8$ such that it represents $w_0$ and can be inserted into the 4-section.
- **Lemma 1 (p. 12).** (proved here) Suppose that two 4-plat diagrams $D_1$ and $D_2$ are related by one of the moves $\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3, \mathcal{A}_4, \mathcal{B}_1, \mathcal{B}_2$ and $\mathcal{B}_3$ (Fig. 5). Then $D_1$ and $D_2$ represent the same link type.
- **Lemma 2 (p. 14).** (proved here) Let $D_0$ be a minimal-crossing 4-plat diagram of a non-trivial 4-plat $L$. There exists a 3-braid word $w_0$ (with crossings $\le \text{cr}(L)$) such that $D_0$ can be converted into a diagram of the unknot by inserting $w_0$.
- **Theorem 4 (p. 14).** (proved here) Suppose that $D$ and $D_0$ are 4-plat diagrams that represent the same link type, and that $D_0$ is a minimal-crossing diagram. Then $\mathcal{K}_{w_0}(D) \supseteq \mathcal{K}_{w_0}(D_0)$ (3.4) for any 3-braid word $w_0$.
- **Lemma 3 (p. 14).** (proved here) If $D_1, D_2$ are related by $\mathcal{A}_1, \mathcal{A}_2, \mathcal{A}_3$ or $\mathcal{A}_4$, then $\mathcal{K}_{w_0}(D_1) = \mathcal{K}_{w_0}(D_2)$ (3.5).
- **Proposition 5 (p. 15).** (proved here) If $D$ and $D_0$ are minimal-crossing 4-plat diagrams of the same link type, then $\mathcal{K}_{w_0}(D) = \mathcal{K}_{w_0}(D_0)$ (3.7).
- **Lemma 4 (p. 15).** (proved here) If $D_1$ is deformed into $D_2$ by $\mathcal{B}_1, \mathcal{B}_2$ or $\mathcal{B}_3$, then $\mathcal{K}_{w_0}(D_1) \supseteq \mathcal{K}_{w_0}(D_2)$ (3.8).
- **Lemma 5 (p. 17).** (proved here) A sufficient condition for an embedding of a link in $\mathbb{T}^*$ to have a shifted diagram which is a 4-plat diagram is that the embedding only has 4-sections and, except possibly for the first ($+x$ U-shape only) and last ($-x$ U-shape only) section, no sections are hidden 2-sections.
- **Proposition 6 (p. 18).** (proved here) If $P'$ (obtained by collapsing 6-sections of $P$) is unknotted by inserting a finite number of blocks, then $P$ is also unknotted by the same number of insertions.
- **Lemma 6 (p. 18).** (proved here) Let $P$ be a non-split 4-plat embedding. If every section of $P$ is either a 2-section or hidden 2-section then $P$ is an unknot.
- **Lemma 7 (p. 18).** (proved here) Let $P$ be an embedding of a non-trivial non-split link $L = L_1 \# \dots \# L_{f_L}$ in $\mathbb{T}^*$ without 6-sections. A set of embeddings $P_1, \dots, P_{f_L}$ can be determined with no interior 2-sections or hidden 2-sections, such that $P_i$ has link-type $L_i$ and $P_i$ minus its first and last hinge is a sub-block of $P$.
- **Theorem 5 (p. 20).** (proved here) Let $p_{\mathbb{T}^*, n}(0_1, \le k)$ be the number of unknots of length $n$ in $\mathbb{T}^*$ containing at most $k$ 2-sections. Then there exists $\epsilon > 0$ such that
  $$\limsup_{n\to\infty} \frac{1}{n} \log p_{\mathbb{T}^*, n}(0_1, \le \epsilon n) < \log \mu_{\mathbb{T}^*, 0_1} \qquad (4.1)$$
  ($n$ even).
- **Corollary 2 (p. 20).** (proved here, p. 31) Let $P$ be an unknot connected sum pattern in $\mathbb{T}^*$. Then there exists $\epsilon_P > 0$ such that $\limsup_{n\to\infty} \frac{1}{n}\log p_{\mathbb{T}^*, n}(0_1, P, \le \epsilon_P n) < \log \mu_{\mathbb{T}^*, 0_1}$ (4.2).
- **Lemma 8 (p. 21).** (proved here, p. 28) $\hat{\kappa}_{\mathbb{T}^*} < 0.446287$ (4.3).
- **Lemma 9 (p. 21).** (proved here, p. 28) $\kappa_{\mathbb{T}^*}(0_1) \ge 0.620044$ (4.5).
- **Lemma 10 (p. 21).** (proved here, p. 30) $p_{\mathbb{T}^*, n}(0_1, \le k) = \sum_{t=0}^k p_{\mathbb{T}^*, n}(0_1, t) \le \sum_{t=0}^k 2^t \binom{n/2}{t} p_{\mathbb{T}^*, n+Et}(0_1, 0)$ (4.9) for a constant $E$ ($E = 2C + 2D + 2$).
- **Lemma 11 (p. 25).** (proved here, p. 27) Concatenation of two polygons $P_1, P_2$ with no 2-sections in $\mathbb{T}^*$ into $P^*$ of length $n_1 + n_2 + 2C + 2$ ($2C+2 = 42$) and span $s_1 + s_2 + 9$ with no 2-sections and $K(P^*) = K(P_1)\# K(P_2)$.
- **Lemma 12 (p. 26).** (proved here) Any $n$-edge polygon $P$ with no 2-sections in $\mathbb{T}^*$ can be extended on the right by $C = 20$ edges (span $+4$) to $P'$ with no 2-sections, same knot type, and rightmost hinge $\{ab, df\}$.
- **Lemma 13 (p. 26).** (proved here) Symmetric left-extension of Lemma 12 with $C = 20$ edges and leftmost hinge $\{ab, ce\}$.
- **Lemma 14 (p. 28).** (proved here) A polygon $P$ with $t \ge 1$ 2-sections can be split at its leftmost 2-section into $P_1$ (no 2-sections, length $n_1 + D$) and $P_2$ ($t-1$ 2-sections, length $n_2 + D$) with $K(P) = K(P_1)\# K(P_2)$.
- **Corollary 3 (p. 32).** (proved here from Cor. 2 and Madras [43, Thm 2.2]) $\lim_{n\to\infty} p_{\mathbb{T}^*, n+2}(0_1)/p_{\mathbb{T}^*, n}(0_1) = (\mu_{\mathbb{T}^*, 0_1})^2$ (4.33), and $C_1 p_{\mathbb{T}^*, n}(0_1) \le p_{\mathbb{T}^*, n+m}(0_1) \le C_2 p_{\mathbb{T}^*, n}(0_1)$ (4.35) for even $m$ and large even $n$.
- **Corollary 4 (p. 33).** (proved here, p. 36) Pattern theorem for fixed non-split link $L$ in $\mathbb{T}^*$: for $P$ a 2-section or unknot connected sum pattern, $\exists \epsilon_{L,P} > 0$ with $\limsup_{n\to\infty} \frac{1}{n}\log p_{\mathbb{T}^*, n}(L, P, \le \epsilon_{L,P} n) < \lim_{n\to\infty} \frac{1}{n}\log p_{\mathbb{T}^*, n}(L) = \log \mu_{\mathbb{T}^*, 0_1}$ (6.1).
- **Corollary 5 (p. 36).** (proved here) Embeddings of $L$ in $\mathbb{T}^*$ with linked-part size $k_n = \lfloor \alpha n \rfloor$ ($\alpha \in (0, 1]$) satisfy $\limsup_{n\to\infty} \frac{1}{n}\log p_{\mathbb{T}^*, n}(L, \alpha n) < \log \mu_{\mathbb{T}^*, 0_1}$ (6.5) (exponentially rare).
- **Corollary 6 (p. 37).** (proved here) Strongly localized embeddings (linked part $\le N$, $N \ge m_L$) satisfy $C_{m_L} n^{f_L} p_{\mathbb{T}^*, n}(0_1) \le p_{\mathbb{T}^*, n}(L, \le N) \le C_2 n^{f_L} p_{\mathbb{T}^*, n}(0_1)$ (6.9).
- **Corollary 7 (p. 37).** (proved here) 1-filament and 2-filament modes of a prime 4-plat knot $K$ in $\mathbb{T}^*$ both satisfy $C_{K,i} n p_{\mathbb{T}^*, n}(0_1) \le p_{\mathbb{T}^*, n}(K; i) \le C_2 n p_{\mathbb{T}^*, n}(0_1)$ (6.10) ($i = 1, 2$).
- **Corollary 8 (p. 38).** (proved here) 1-polygon and 2-polygon modes of a 2-component non-split 4-plat link $L$ in $\mathbb{T}^*$ both satisfy $C_{L,i} n p_{\mathbb{T}^*, n}(0_1) \le p_{\mathbb{T}^*, n}^{(2)}(L; i) \le C_2 n p_{\mathbb{T}^*, n}(0_1)$ (6.11) ($i = 1, 2$).

## Key equations and quantitative claims outside numbered statements
- p. 6: In $\mathbb{T}^*$, $T(x)$ has dimensions $1829 \times 1829$, giving $A_{\mathbb{T}^*} = 2.330946 \times 10^{-4}$ and $\log(\mu_{\mathbb{T}^*}) = \kappa_{\mathbb{T}^*} = 0.82694822250681$ (also written $1/0.498950$ on p. 6 ⚠ see Extraction notes; p. 24 gives $\kappa_{\mathbb{T}^*} = 0.82694822250681$).
- p. 7: $\mu_{0_1} = \lim_{M\to\infty} \mu_{\mathbb{T}_{M,M}, 0_1}$ (eq. 2.8); any non-trivial non-split link has $\text{trunk}(L) > 3$ [53].
- p. 21: Every polygon of length $\le 34$ in $\mathbb{T}^*$ is an unknot [33]; brute-force enumeration gives $p_{\mathbb{T}^*, 24}(0_1) = 119\,796\,593$.
- pp. 25, 27–28: For $\mathbb{T}^*$, $\hat{T}(x)$ has dimensions $553 \times 553$ and is aperiodic and irreducible; numerical dominant root gives $\hat{\kappa}_{\mathbb{T}^*} = 0.43623880228124$ (p. 27). Rigorously, at $x = 0.64$ with $k = 10$, $\|\hat{T}(0.64)^{10}\|_\infty^{1/10} < 0.99485 < 1$, proving $\hat{x}_0 > 0.64$ and $\hat{\kappa}_{\mathbb{T}^*} < -\log 0.64 = 0.446287$ (eq. 4.22, p. 28).

## Methods / algorithms
1. **Upper bound (Section 3, pp. 10–19):**
   - Classify 4-plat diagram moves $\mathcal{A}_1$–$\mathcal{A}_4$, $\mathcal{B}_1$–$\mathcal{B}_3$ (Lemma 1) and prove any 4-plat diagram of $L$ is unknotted by inserting one of $S(w_0)$ with $|w_0| \le \text{cr}(L)$ (Theorems 3–4).
   - Collapse 6-sections (Prop. 6), decompose $P$ into $f_L$ sub-blocks $P_i$ without interior 2-sections or hidden 2-sections (Lemmas 5–7), and insert span $\le 3c + 8$ braid blocks (Prop. 4) to unknot $P$ (Theorem 2).
2. **Lower bound (Section 4, pp. 20–32):**
   - Build transfer matrix $T(x)$ ($1829 \times 1829$) and no-2-section matrix $\hat{T}(x)$ ($553 \times 553$).
   - Prove $\hat{T}(x)$ is irreducible via concatenation (Lemmas 11–13) and bound $\hat{\kappa}_{\mathbb{T}^*} < 0.446287$ via $\|\hat{T}(0.64)^{10}\|_\infty^{1/10} < 0.99485$ (Lemma 8).
   - Bound $\kappa_{\mathbb{T}^*}(0_1) \ge 0.620044$ via superadditivity and exact counts up to $n = 30$ (Lemma 9, Table 1).
   - Show 2-sections can be reversibly eliminated with $+E$ edges per 2-section (Lemmas 10, 14), yielding positive density of 2-sections (Theorem 5), general unknot pattern theorem (Corollary 2), and ratio limit (Corollary 3).

## Tables
- **Table 1 (p. 29)** — "The first few values in the sequences $p_{\mathbb{T}^*, n}(0_1)$ and $\frac{1}{n}\log p_{\mathbb{T}^*, n-6}(0_1)$ for $\mathbb{T}^*$, the $2 \times 1$ tube."

| $n$ | $p_{\mathbb{T}^*, n}(0_1)$ | $\frac{1}{n}\log p_{\mathbb{T}^*, n-6}(0_1)$ |
|---|---|---|
| 4 | 9 | $-\infty$ |
| 6 | 42 | $-\infty$ |
| 8 | 209 | $-\infty$ |
| 10 | 1,113 | 0.219722 |
| 12 | 5,835 | 0.311472 |
| 14 | 30,561 | 0.381595 |
| 16 | 160,119 | 0.438426 |
| 18 | 838,043 | 0.481757 |
| 20 | 4,383,657 | 0.516374 |
| 22 | 22,917,673 | 0.544712 |
| 24 | 119,796,593 | 0.568284 |
| 26 | ? | 0.588207 |
| 28 | ? | 0.605265 |
| 30 | ? | 0.620044 |

## Figures
- **Figure 1 (p. 3)** — A. 98-edge trefoil polygon in $\mathbb{T}^*$; B. 3-block 4-braid insert converting (A) to unknot; C. unknot polygon with 8 highlighted 2-sections; D. 7-block trefoil pattern insertable at any 2-section. *What it shows:* Visual summary of the upper-bound (braid-block insertion) and lower-bound (link-pattern insertion at 2-sections) constructions.
- **Figure 2 (p. 9)** — A. 98-edge $3_1$ polygon in $\mathbb{T}^*$; B. shifted knot diagram; C. 4-plat diagram; D. 4-plat diagram of unknot after half-twist insertion. *What it shows:* Pipeline from lattice polygon to shifted diagram to 4-plat diagram and unknotting insertion.
- **Figure 3 (p. 9)** — Elementary 4-braids $\sigma_1, \sigma_2, \sigma_3, \sigma_1^{-1}, \sigma_2^{-1}, \sigma_3^{-1}$ and closures $[_1, [_2, ]_1, ]_2$. *What it shows:* Diagrammatic conventions for 4-braid generators and plat closures.
- **Figure 4 (p. 11)** — Insertions of $w_0 = \sigma_2^{-2}$ and $w_0 = \sigma_2^{-1}\sigma_1^{-1}$ on 4-plat diagrams of $7_6$ and $6_3^2$ to obtain $0_1$. *What it shows:* Concrete unknotting 3-braid insertions.
- **Figure 5 (p. 12)** — Illustrations of the $\mathcal{A}_1$–$\mathcal{A}_4$ and $\mathcal{B}_1$–$\mathcal{B}_3$ moves on 4-plat diagrams. *What it shows:* Schematic diagrams of all 7 moves.
- **Figure 6 (p. 13)** — An $\mathcal{A}_1$ move preserves crossing number and link type via 180° rotation of a symmetric rational tangle. *What it shows:* Flype equivalence illustrating $\mathcal{A}_1$.
- **Figure 7 (p. 13)** — Two 4-plat diagrams from inserting $\sigma_3^{-1}\sigma_2\sigma_1^{-1}\sigma_3^{-1}\sigma_2$ vs. $\sigma_1^{-1}\sigma_2\sigma_1^{-2}\sigma_2$ related by two $\mathcal{A}_1$ moves. *What it shows:* Equivalence of 4-braid and 3-braid insertions.
- **Figure 8 (p. 16)** — Theorem 4 example: $D \to D_1 \to D_2 \to D_0$ via $\mathcal{A}_1$ and $\mathcal{B}_1$–$\mathcal{B}_3$ moves. *What it shows:* Step-by-step reduction of a non-minimal 4-plat diagram to Conway's normal form.
- **Figure 9 (p. 16)** — Type 0, 2, and $-2$ BFACF moves. *What it shows:* Local lattice edge moves preserving link type.
- **Figure 10 (p. 17)** — A hidden 2-section turning into a 2-section after one $-2$-move. *What it shows:* Lattice configuration before and after a Type I BFACF $-2$-move.
- **Figure 11 (p. 17)** — Decomposing a polygon at a hidden 2-section into two closed polygons. *What it shows:* Splitting at a hidden 2-section.
- **Figure 12 (p. 18)** — Squashing 6-sections onto a leftmost plane. *What it shows:* Isotopy removing 6-sections from $P$ to form $P'$.
- **Figure 13 (p. 20)** — 15 types of 4-sections (left) and span-3 braid blocks for $\sigma_1, \sigma_2, \sigma_1^{-1}, \sigma_2^{-1}$ (right). *What it shows:* Lattice realizations of all 4-sections and elementary 3-braid blocks in $\mathbb{T}^*$.
- **Figure 14 (p. 23)** — (a) Six vertices $\{a,b,c,d,e,f\}$ in a hinge of $\mathbb{T}^*$; (b) polygon $P$ and 1-block $\beta$ with pairings $\rho$ and $\rho'$. *What it shows:* Definition of 1-patterns in $\mathbb{T}^*$.
- **Figure 15 (p. 26)** — Bumping out edges (best-case and worst-case scenarios for Lemma 12). *What it shows:* 10 BFACF $+2$-moves stretching two hinge edges to $ab$ and $df$.
- **Figure 16 (p. 30)** — Construction in Lemma 14 splitting a polygon at a 2-section into $P_1$ and $P_2$ with $D = 17$ added edges. *What it shows:* Concrete example of 2-section elimination.
- **Figure 17 (p. 32)** — Unknot connected sum patterns $V$ and $U$ differing by $\pm 2$ edges. *What it shows:* Interchanging $V$ and $U$ for the ratio limit theorem.
- **Figure 18 (p. 35)** — (a) Smallest 2-filament trefoil pattern (span 5); (b) smallest 1-filament trefoil pattern (span 6) in $\mathbb{T}^*$. *What it shows:* Contrast between 2-filament and 1-filament knot modes.
- **Figure 19 (p. 35)** — Two modes of the Hopf link: two-polygon mode (top) and one-polygon mode (bottom). *What it shows:* Lattice configurations of the two linking modes in $\mathbb{T}^*$.

## Stated limitations, open problems, future work
- pp. 2, 4: Existence of exponential growth constants for non-trivial knots $K$ in $\mathbb{Z}^3$ and of the power-law exponent $\alpha_{0_1}$ (in $\mathbb{Z}^3$ and in $\mathbb{T}^*$) remain open problems.
- p. 38: Upper bound arguments do not easily extend to a $3 \times 1$ tube because extra configurational freedom complicates obtaining 4-plat diagrams; lower bound extension to larger small tubes ($3 \times 1$, up to $5 \times 1$ and $3 \times 2$) is expected to be feasible with existing computational resources, while large tubes are limited by computational resources.
- p. 38: Application to modeling co-transcriptional R-loops and DNA translocation through nanopores.

## References worth following
- [8] N. R. Beaton, J. W. Eng, C. E. Soteros, *Knotting statistics for polygons in lattice tubes*, J. Phys. A: Math. Theor. 52 (2019), 144003 (= BES18).
- [9] N. R. Beaton, J. W. Eng, K. Ishihara, K. Shimokawa, C. E. Soteros, *Characterising knotting properties of polymers in nanochannels*, Soft Matter 14 (2018), 5775–5785.
- [10] N. R. Beaton et al., *A first proof of knot localization for polymers in a nanochannel*, J. Phys. A: Math. Theor. 57 (2024), 38LT01.
- [33] K. Ishihara et al., *Bounds for minimum step number of knots confined to tubes in the simple cubic lattice*, J. Phys. A: Math. Theor. 50 (2017), 215601.
- [43] N. Madras, *A pattern theorem for lattice clusters*, Ann. Comb. 3 (1999), 357–384.
- [50] E. Orlandini, M. C. Tesi, E. J. Janse van Rensburg, S. G. Whittington, *Entropic exponents of lattice polygons with specified knot type*, J. Phys. A: Math. Gen. 29 (1996), L299.
- [59] C. E. Soteros, *Knots in graphs in subsets of $\mathbb{Z}^3$*, IMA Vol. Math. Appl. 103 (1998), 101–133.

## Extraction notes
- All 42 pages read and verified against page images.
- ⚠ On p. 6, $\log(\mu_{\mathbb{T}}) = 1/0.498950 \approx 2.0042$, which conflicts with $\kappa_{\mathbb{T}^*} = \log\mu_{\mathbb{T}^*} = 0.82694822250681$ on p. 24 (likely $1/0.498950$ was meant for $\mu_{\mathbb{T}^*}$ or similar, as $\exp(0.826948) \approx 2.2863$).
- ⚠ On p. 19 (Proof of Theorem 2), the text cites "From Lemma 6", which is actually Lemma 7.
- ⚠ On p. 33 (Proof of Theorem 1), the text refers to "Figure 12 (e)", which does not exist (Figure 13 is the 4-section/braid-block figure).
- Table 1 (p. 29) verified cell by cell against page image (`?` for $n=26,28,30$ as printed).
- No figures rendered (no renderer available in sandbox).
