# Zbarsky19 — Asymptotically faster algorithm for counting self-avoiding walks and self-avoiding polygons
- **Authors:** Samuel Zbarsky (Princeton University)
- **Venue / year / identifiers:** arXiv:1903.04054v3 [cs.DS], 26 Nov 2019 (date on title: November 27, 2019)
- **File:** papers/6_combinatorics_sap/Zbarsky_2019_Asymptotically_faster_counting_SAW_SAP_1903.04054.pdf   **Pages:** 7
- **Text layer:** ok (verified against page images pp. 1–7)

## Abstract
We give an algorithm for counting self-avoiding walks or self-avoiding polygons of length $n$ that runs in time $\exp(C\sqrt{n\log n})$ on 2-dimensional lattices and time $\exp(C_d n^{(d-1)/d}\log n)$ on $d$-dimensional lattices for $d > 2$.

## Notation and conventions
- Self-avoiding walk (SAW) of length $n$: walk in a lattice graph starting at the origin that never revisits a vertex; count $c_n$ (p. 1).
- Self-avoiding polygon (SAP) of length $n$: a SAW that returns to the origin on the $n$th step, counted up to choice of origin (unrooted); count $p_n$ (p. 1; note on p. 4, the inclusion-exclusion formula writes $c_n = \sum_{K \subseteq \{0,\dots,k-1\}, K \ne \emptyset} (-1)^{|K|+1} N_K$ for the total number of SAPs, and $N = N_{\{0\}} + \dots$ in the $k=4$ example).
- Conjectured asymptotics (p. 1): $c_n \sim A n^{\gamma-1} \mu^n$ and $p_n \sim B n^{\alpha-3} \mu^n$, with $\mu \approx 2.6$ (square lattice) and $\mu \approx 4.7$ (simple cubic lattice).
- Transfer matrix state set $A$ inside an $L \times W$ rectangle ($L, W \le n$): downward- and leftward-closed set of vertices (if $v \in A$, then vertices to its left and above it are in $A$); state records boundary edges crossing $A$–$\bar{A}$, their pairing inside $A$, edge count in $A$, and whether the SAP touches each of the four rectangle sides (pp. 2–3).
- Parameters for $d=2$: integer $2 \le k < n$, $q = \lfloor n/k \rfloor$; $C(P) = \{\alpha \in \{0, \dots, k-1\} \mid \text{every column } \equiv \alpha \pmod k \text{ has at most } q \text{ horizontal edges of } P \text{ crossing it}\}$ (p. 3).
- $N_K$: number of SAPs $P$ such that $K \subseteq C(P)$, for $\emptyset \ne K \subseteq \{0, \dots, k-1\}$ (p. 4).

## Numbered statements
None (no numbered theorems/lemmas/propositions; main runtime results are stated in the Abstract and Sections 2–3).

## Key equations and quantitative claims outside numbered statements
- Prior exact-enumeration complexities quoted (pp. 1–2):
  - Naive backtracking: $\mu^n$ (p. 1).
  - Square-lattice SAPs: Clisby & Jensen [1] up to $n=130$ with $C \le 1.2$ (improving Jensen & Guttmann [10], $C \approx 1.2$).
  - Square-lattice SAWs: Jensen [9] up to $n=79$ with $C \le 1.334$ (improving [8], $C \approx 1.334$); Conway, Enting, Guttmann [3] had $C = 3^{1/4} \approx 1.316$ (slower in practice).
  - 3D SAWs: doubling method of Schram, Barkema, Bisseling [4, 5] has $C = \sqrt{2\mu}$ on any lattice ($C \approx 3.06$ on simple cubic lattice, reaching $n = 36$); best 3D SAP count quoted is Clisby, Liang, Slade [2] up to $n = 32$ (p. 2).
- $d = 2$ SAP algorithm complexity (pp. 4–5):
  - At most $2q + k + 1$ edges cross the boundary of $A$ at any step, with at most $\binom{n}{q}^2 2^{k+1}$ edge-location possibilities and at most $2^{2q+k+1}$ balanced-parenthesis pairings (Catalan bound).
  - Number of states $S \le n^{O(1)} \binom{n}{q}^2 2^{k+1} 2^{2q+k+1} \le 2^{O((n\log n)/k + k + \log n)}$ (p. 5).
  - $O(n^2)$ update steps per $K$, over $2^k - 1$ nonempty subsets $K$; total runtime $2^{O((n\log n)/k + k + \log n)}$ (p. 5).
  - Setting $k = \sqrt{n\log n}$ yields runtime $\exp(C\sqrt{n\log n})$ (p. 5).
- $d \ge 3$ SAP algorithm complexity (p. 5):
  - Boundary of $A$ not in good hyperplanes has size at most $d k^{d-1}$; number of crossing edges bounded by $s = 2dn/k + d k^{d-1}$.
  - Without planarity, matchings on $s$ elements give $(s-1)!! \approx 2^{C s \log s}$ instead of $2^s$.
  - Optimizing $k = n^{1/d}$ yields runtime $\exp(C_d n^{(d-1)/d} \log n)$ (p. 5).
  - Remark (p. 5): pruning unreachable matchings requiring $>n$ edges could potentially replace $\log n$ by $(\log n)^\sigma$ for some $\sigma < 1$.
- Practicality for $d \ge 3$ (p. 5): for currently feasible $n$ in $d = 3$, $n^{2/3} \log n > n$ and there is a large polynomial prefactor, so the algorithm is unlikely to beat naive/existing algorithms in $d=3$ (and worse for $d>3$).

## Methods / algorithms
1. **2D Transfer-Matrix with Column Skipping & Inclusion-Exclusion (pp. 2–5):**
   - Fix $L, W \le n$, $2 \le k < n$, $q = \lfloor n/k \rfloor$. By the pigeonhole principle, every length-$n$ SAP has at least one residue class $\alpha \bmod k$ crossed by $\le q$ horizontal edges ($C(P) \ne \emptyset$).
   - For each nonempty $K \subseteq \{0, \dots, k-1\}$, compute $N_K$ by advancing the transfer-matrix boundary $A$ across columns, skipping columns $\beta \bmod k \notin K$ (advancing in chunks of at most $k$ columns, Fig. 3), and discarding states with $> q$ crossing edges at every column $\alpha \bmod k \in K$.
   - Combine via inclusion-exclusion: $\text{count} = \sum_{\emptyset \ne K \subseteq \{0,\dots,k-1\}} (-1)^{|K|+1} N_K$ (p. 4). Sum over $L, W \le n$.
2. **Higher Dimensions $d \ge 3$ (p. 5):**
   - Choose good hyperplanes in each of the $d$ coordinate directions; advance $A$ in rectangular-prism chunks of side at most $k$; track arbitrary matchings on up to $s = 2dn/k + d k^{d-1}$ boundary edges; combine via inclusion-exclusion.
3. **2D Practical Optimizations (p. 6):**
   - Integrate with Jensen [9] right-side connectivity and pruning; bound $q$ tighter using $2W$ edges needed to span $L \times W$ ($L \ge W$); track number $B$ of vertical edges and vary $(k, q)$ by $B$.

## Tables
None.

## Figures
- **Fig. 1 (p. 3)** — "The red line is the boundary of $A$. The black edges crossing it in the figure on the left are part of the state. The rest of the state is the fact that the path touches both the bottom and top of the rectangle, that there are 24 edges in the interior of $A$, and that among the edges shown, the first two connect, the 3rd connects to the 6th, and the 4th and 5th connect. The figure on the right is one possible arrangement inside $A$, so it contributes 1 to the number stored corresponding to this state." *What it shows:* Two $10 \times 5$ grid diagrams with a staircase red boundary separating $A$ (left) from $\bar{A}$ (right), showing 6 black horizontal edges crossing the boundary on the left and a complete compatible partial SAP inside $A$ on the right.
- **Fig. 2 (p. 3)** — "Order of expanding $A$ in previous algorithms. The figures proceed left to right row by row." *What it shows:* Five small grids showing the red boundary advancing vertex-by-vertex down a single column from top to bottom and then into the next column.
- **Fig. 3 (p. 4)** — "Order of expanding $A$ in our algorithm when skipping a single column. The figures proceed left to right row by row." *What it shows:* Eleven small grids showing the red boundary advancing two columns at a time (skipping an intermediate column) from top to bottom.
- **Fig. 4 (p. 4)** — "Columns we stop at when advancing $A$ for $k = 6$ when computing $N_{\{1,2,4\}}$" *What it shows:* A row of 12 grid columns with columns $1, 2, 4, 7, 8, 10$ (0-indexed mod 6) shaded red.

## Stated limitations, open problems, future work
- p. 5: Unlikely to be faster than naive/existing algorithms in $d = 3$ for currently feasible $n$ (since $n^{2/3}\log n > n$ and large polynomial prefactor), and worse for $d > 3$.
- p. 6: Unclear how to choose $(k, q)$ optimally as a function of vertical edge count $B$ in $d = 2$, and unclear if the optimizations suffice to beat Jensen's $n = 79$ record for square-lattice SAWs.

## References worth following
- [1] N. Clisby and I. Jensen, *J. Phys. A* 45(11):115202 (2012).
- [2] N. Clisby, R. Liang, and G. Slade, *J. Phys. A* 40(36):10973–11017 (2007).
- [4] R. D. Schram, G. Barkina, and R. H. Bisseling, *J. Stat. Mech.* (2011).
- [9] I. Jensen, arXiv:1309.6709v1 (2013).
- [11] N. Madras and G. Slade, *The Self-Avoiding Walk*, Birkhäuser (1993, reprint 2013).

## Extraction notes
- No figures rendered (no renderer available in sandbox).
- All 7 pages seen as page images; all formulas and figure captions verified against page images.
- ⚠ On p. 4, the inclusion-exclusion formula uses $c_n$ (and $N$ in the $k=4$ example) for the total number of SAPs, whereas p. 1 defined $c_n$ for SAWs and $p_n$ for SAPs.
