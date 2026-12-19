# DEY04 — Hamiltonian knot projections and lengths of thick knots
- **Authors:** Yuanan Diao (UNC Charlotte), Claus Ernst (Western Kentucky University), Xingxing Yu (Georgia Institute of Technology)
- **Venue / year / identifiers:** Topology and its Applications 136 (2004) 7–36 (Received 13 December 2002; received in revised form 27 May 2003). doi:10.1016/S0166-8641(03)00182-2. MSC: 57M25.
- **File:** papers/diao2004.pdf   **Pages:** 30
- **Text layer:** ok

## Abstract
For a knot or link K, L(K) denotes the rope length of K and Cr(K) denotes the crossing number of K. An important problem in geometric knot theory concerns the bound on L(K) in terms of Cr(K). It is well known that there exist positive constants c_1, c_2 such that for any knot or link K, c_1 · (Cr(K))^{3/4} ≤ L(K) ≤ c_2 · (Cr(K))^2. In this paper, we prove that there exists a constant c > 0 such that for any knot or link K, L(K) ≤ c · (Cr(K))^{3/2}. This is done through the study of regular projections of knots and links as 4-regular plane graphs. We show that for any knot or link K there exists a knot or link K' and a regular projection G of K' such that K' is of the same knot type as that of K, G has at most 4 · Cr(K) crossings, and G is a Hamiltonian graph. We then use this result to develop an embedding algorithm. Using this algorithm, we are able to embed any knot or link K into the simple cubic lattice such that the length of the embedded knot is of order at most O((Cr(K))^{3/2}). This result in turn establishes the above mentioned upper bound on L(K) for smooth knots and links. Moreover, for many knots and links with special Hamiltonian projections, our embedding algorithm ensures that the bound on L(K) can be of order O(Cr(K)). The study of Hamilton cycles in a regular knot projection plays a very important role and many questions can be raised in this direction.

## Notation and conventions
- **Disk thickness t(K):** for C^2 (extended to C^{1,1} [7]) knot K, t(K) = sup{r : D(x, r) ∩ D(y, r) = ∅ for all distinct x, y ∈ K} (p. 2).
- **Rope length L(K):** infimum of the length of K_0 taken over all thick realizations K_0 (unit disk thickness, i.e., radius 1; length/radius convention) of K (p. 2, §1.1).
- **Cr(K):** minimum crossing number of knot or link K; P(K) is a regular projection, minimum if it has Cr(K) crossings (pp. 2, 4).
- **RP-graph:** a 4-regular plane graph arising from a regular projection P(K) (crossings as vertices, arcs as edges); minimum RP-graph if from a minimum projection (p. 4). Loop edges are assumed removed via Reidemeister I.
- **Hamiltonian / minimally Hamiltonian knot:** K is Hamiltonian if some K' of the same knot type has a Hamiltonian RP-graph; minimally Hamiltonian if some K' of the same knot type has a Hamiltonian minimum RP-graph (p. 7).
- **Cubic lattice:** infinite graph in R^3 with vertex set Z^3 (denoted N^3 in text ⚠) and unit-length edges; x^+, x^-, y^+, y^-, z^+, z^- steps; **L(F)** = total number of lattice edges in a lattice graph F (pp. 4, 13).
- **Column / B-edge / U-edge:** for Hamiltonian RP-graph G with Hamilton cycle C in z = 0, n = |V(G)|, k = ⌈√n⌉; vertices placed at p_{i,j} = (3i, 3j, 0) (0 ≤ i < k, 1 ≤ j ≤ k). Edges in E(G) − E(C) are B-edges (bounded region of C) or U-edges (unbounded region of C) (pp. 13, 15).
- **Jump number J(e):** |i − j| for a U-edge connecting columns i and j (p. 17). **Level t(e):** recursive nesting depth of jump-0 U-edges inside region R_e (p. 18). **t_j^+(e), t_j^-(e):** number of U-edges starting/ending in column j contained in R_e (pp. 19–20). **Entrance index Y(e) ∈ {0, 1, …, 4k−1}:** distinct y-coordinate index for U-edges sharing a start or end column (p. 21–22).

## Numbered statements
- **Definition 1.1 (p. 2).** Thick realization (unit thickness) and rope length L(K).
- **Problem 1.2 (p. 3).** Does there exist a constant c > 0 such that for any knot or link K, we have L(K) ≤ c · Cr(K)?
- **Theorem 1.3 (p. 3, proved here).** There exists a constant c > 0 such that for any knot K, L(K) ≤ c · (Cr(K))^{3/2}.
- **Definition 2.1 (p. 5).** Opposite and adjacent edges at a vertex of an RP-graph.
- **Theorem 2.2 (p. 5, classical [4, 20]).** Any nontrivial knot K can be decomposed as K = K_1 # K_2 # … # K_j (j ≥ 1) into prime knots.
- **Theorem 2.3 (p. 5, quoted [18, 23, 28]).** Cr(K_1 # K_2) ≤ Cr(K_1) + Cr(K_2), with equality if K_1, K_2 are alternating. (Also true for torus knots [8].)
- **Lemma 2.4 (p. 6, proved here).** If G is a minimum RP-graph of a nontrivial knot or link K, then (a) G is 2-connected, (b) the edge connectivity of G is 2 or 4, and (c) if K is a prime knot or link, then G is 4-edge-connected.
- **Definition 3.1 (p. 7).** Hamiltonian knot and minimally Hamiltonian knot.
- **Theorem 3.2 (p. 8, proved here).** Not all prime knots are minimally Hamiltonian.
  Proof idea: 9_{35} is alternating with the non-Hamiltonian minimum RP-graph of 9_{46} (Fig. 5 left), and every flype preserves its RP-graph isomorphism class, so by Menasco–Thistlethwaite [22] no minimum RP-graph of 9_{35} is Hamiltonian (p. 8).
- **Theorem 3.3 (p. 8, proved here).** Suppose for each i ∈ {1, …, j}, K_i is a knot which admits a Hamiltonian RP-graph with n_i vertices. Then K = K_1 # K_2 # … # K_j admits a Hamiltonian RP-graph with n_1 + … + n_j vertices.
  Proof idea: Invert in a sphere to put a Hamilton-cycle edge on the unbounded face, mirror through the plane to restore knot type, and splice two Hamilton cycles (pp. 8–9, Fig. 7).
- **Theorem 3.4 (p. 9, quoted from Tutte [29]).** If G is a 4-connected plane graph, then G has a Hamilton cycle.
- **Theorem 3.5 (p. 9, proved here).** If K is a prime knot or link, then K admits a Hamiltonian RP-graph with at most 4 · Cr(K) vertices.
  Proof idea: Replace each vertex v of a minimum RP-graph G by a 5-vertex cluster Γ_v = {v, v_1, v_2, v_3, v_4} (Fig. 8); 2-connectivity and 4-edge-connectivity of G imply H is 4-connected, hence has a Hamilton cycle C (Theorem 3.4). At each cluster Γ_v, C enters/leaves once (type a: keep crossing) or twice (type b: modify locally via Reidemeister moves, Fig. 10), yielding a Hamiltonian RP-graph H' with ≤ 4 · Cr(K) vertices (pp. 9–12).
- **Theorem 3.6 (p. 12, proved here).** Every knot or link K admits a Hamiltonian RP-graph with at most 4 · Cr(K) vertices.
  Proof idea: Minimal counterexample K cannot be prime (Theorem 3.5), so G has edge-connectivity 2, splitting K into K_1, K_2 with Cr(K) = Cr(K_1) + Cr(K_2); apply induction and Theorem 3.3 (pp. 12–13).
- **Definition 4.1 (p. 13).** Embedding of a graph G into the cubic lattice and length L(F).
- **Notation 4.2 (p. 13).** G, C, n, k = ⌈√n⌉, B-edges, U-edges.
- **Example 4.3 (p. 13).** Embedding of 9_{32} in the cubic lattice (O(Cr(K)^2) planar scheme, Fig. 11).
- **Lemma 4.9 (p. 22, proved here).** There exists a function Y from the set of all U-edges of G to W = {0, 1, 2, …, 4k−1} such that Y(e_1) ≠ Y(e_2) for any distinct U-edges e_1 and e_2 which start or end in the same column.
- **Lemma 4.11 (p. 24, proved here).** Let e_1 and e_2 be distinct edges which are not B-edges, and let P_1, P_2 be the lattice paths onto which e_1, e_2 are embedded respectively as constructed above. Then P_1 and P_2 do not intersect except possibly at their ends.
- **Theorem 4.13 (p. 26, proved here).** The lattice graph F is ambient isotopic to G.
- **Theorem 4.14 (p. 27, proved here).** Let G be a Hamiltonian RP-graph with n vertices, then G can be embedded onto a lattice graph F such that L(F) ≤ 17 n^{3/2} + 19 n + 11 √n + 11.
- **Theorem 5.1 (p. 27, proved here).** Let K be a knot or a link, and assume that K has a Hamiltonian RP-graph G with n vertices. Then we can embed K into the cubic lattice with a total length at most 17 n^{3/2} + 21 n + 11 √n + 11.
  Proof idea: Replace each 4-valent vertex crossing v_1 v v_3 in F by either L_v (under-strand) or R_v (over-strand) using two extra x-steps per vertex, adding 2n edges (pp. 27–28, Fig. 18).
- **Theorem 5.2 (p. 28, proved here).** Let K be a knot or link. If K is minimally Hamiltonian then we can embed K into the cubic lattice with a length at most 17 (Cr(K))^{3/2} + 21 Cr(K) + 11 √(Cr(K)) + 11.
- **Theorem 5.3 (p. 28, proved here).** Let K be a knot or link. Then K can be embedded into the cubic lattice with length at most 136 (Cr(K))^{3/2} + 84 Cr(K) + 22 √(Cr(K)) + 11.
- **Theorem 5.4 (p. 28, proved here).** Let K be a knot or a link. Then the rope length of K is bounded above by 34 (Cr(K))^{3/2} + 42 Cr(K) + 22 √(Cr(K)) + 22 if K is minimally Hamiltonian. Otherwise the rope length of K is bounded above by 272 (Cr(K))^{3/2} + 168 Cr(K) + 44 √(Cr(K)) + 22.
- **Theorem 6.1 (p. 29, proved here).** Let {K_n} be a family of knots (or links). If there exists a constant m > 0 such that each K_n in this family admits a Hamiltonian projection G_n with at most m · Cr(K_n) vertices and a Hamilton cycle C_n such that every edge in G_n \ C_n has a level number at most m with at most m exceptions, then there exists a constant c > 0 such that L(K_n) ≤ c · Cr(K_n) for every K_n in this family.
- **Question 6.2 (p. 29).** Is it true that sup{L(K)/Cr(K)} = ∞ (where the supremum is taken over all knots and links)?
- **Question 6.3 (p. 29).** For any 1 < p ≤ 3/2, are there a constant a > 0 and an infinite family of knots and links such that for any member K in the family, L(K) ≥ a · (Cr(K))^p?
- **Question 6.4 (p. 29).** Is it possible to improve the embedding algorithm in Section 4 to give an upper bound O((Cr(K))^p) for some constant 1 ≤ p < 3/2?

## Key equations and quantitative claims outside numbered statements
- p. 2: Quoted lower bound: L(K) ≥ a · (Cr(K))^{3/4} [2, 3], with a ≥ 1.105 [3] improved to 2.135 [24]; achievable by infinite families [6, 9].
- p. 3: Quoted upper bound: L(K) ≤ a_2 · (Cr(K))^2 [15, 7] with a_2 ≈ 24 [7], improved to < 3 [5].
- p. 17: Embedding of Hamilton cycle C uses < 5n + 11k edges (at most 6k + 10 for v_n v_1, 7 or 9 for v_{ik} v_{ik+1}, 3 or 5 for other consecutive pairs).
- p. 19: Jump-0 U-edges lie in 0 ≤ z ≤ k+1, each of length ≤ 5k + 1.
- p. 20: Jump-1 U-edges lie in 0 ≤ z ≤ 2k, each of length ≤ 7k + 2.
- p. 24: Jump ≥ 2 U-edges lie in 0 ≤ z ≤ 3k−1, each of length ≤ 17k − 3.
- p. 27: Total length of F: (17k−3)n + 5n + 11k = 17n ⌈√n⌉ + 2n + 11 ⌈√n⌉ < 17 n^{3/2} + 19 n + 11 √n + 11 (or ≤ 18 n^{3/2} + 13 n for n ≥ 50).

## Methods / algorithms
Four-step cubic-lattice embedding of a Hamiltonian RP-graph G with n vertices and Hamilton cycle C (k = ⌈√n⌉) (§4.4–4.12, pp. 14–27):
1. **Place vertices in z = 0 (§4.4, p. 15):** Arrange v_1, …, v_n in a k×k snake-like grid at p_{i,j} = (3i, 3j, 0) (0 ≤ i < k, 1 ≤ j ≤ k), alternating up/down along y in even/odd columns.
2. **Embed C in −1 ≤ z ≤ 1 (§4.5, pp. 15–17):** Connect v_ℓ to v_{ℓ+1} by 3 or 5 edges (7 or 9 between columns) with z-detours according to vertex types (a) U+B, (b) U+U, (c) B+B so opposite edges at each vertex can use opposite lattice edges (y-steps and z-steps).
3. **Embed U-edges in z ≥ 0 (§4.6–4.10, pp. 17–24):**
   - Jump 0 (same column): route up to z = t(e) + 1 ≤ k + 1, along y, and down.
   - Jump 1 (adjacent columns): route up to z = t_j^+(e) ≤ 2k, across x by 3, along y, and down.
   - Jump ≥ 2: assign distinct entrance index Y(e) ∈ {0, …, 4k−1} (Lemma 4.9), step into plane y = Y(e), rise to z = 2k + J(e) ≤ 3k − 1, cross x by 3J(e) − 4, and descend to v_s.
4. **Embed B-edges in z ≤ 0 (§4.12, p. 26):** Mirror the U-edge construction into z ≤ 0 (swapping z^+ and z^-).
5. **Resolve crossings (§5, pp. 27–28):** Replace each vertex v's y^-–v–y^+ path by L_v or R_v (adding 2 x-steps per crossing); smooth corners with radius-1/2 quarter circles and scale by 2 for unit-thickness C^{1,1} realization (Theorem 5.4).

## Tables
None.

## Figures
- **Fig. 1 (p. 4)** — "Loop edges in RP-graphs are removable." *What it shows:* Four-step Reidemeister I reduction eliminating a loop edge at vertex w.
- **Fig. 2 (p. 5)** — "Pairs of opposite edges: {e_1, e_3}, {e_2, e_4}." *What it shows:* 4-valent vertex v with cyclically ordered incident edges e_1, e_2, e_3, e_4.
- **Fig. 3 (p. 5)** — "The connected sum K_1 # K_2 of K_1 and K_2." *What it shows:* Two knot components K_1, K_2 spliced via dashed arcs after cutting arcs marked X.
- **Fig. 4 (p. 6)** — "1-Connected RP-graph is not minimum." *What it shows:* Twisting tangle T at a cut vertex v in P(K) to reduce crossing number by 1.
- **Fig. 5 (p. 7)** — "Non-Hamiltonian and Hamiltonian minimum RP-graphs of 9_{46}." *What it shows:* Two knot diagrams of 9_{46} and their corresponding 4-regular RP-graphs (left non-Hamiltonian, right Hamiltonian).
- **Fig. 6 (p. 8)** — "A flype in a knot diagram." *What it shows:* Standard flype move flipping tangle T and moving a crossing from left to right.
- **Fig. 7 (p. 9)** — "Connecting two Hamilton cycles." *What it shows:* Two Hamiltonian RP-graphs G'_1, G'_2 spliced along outer edges u'_1 v'_1 and u'_2 v'_2 (Hamilton cycles thickened).
- **Fig. 8 (p. 10)** — "The graph H around a vertex cluster Γ_v." *What it shows:* Replacing a 4-valent vertex v by v and four surrounding vertices v_1, v_2, v_3, v_4 on a small circle γ_v.
- **Fig. 9 (p. 11)** — "No change to a crossing at v when Γ_v is of type (a)." *What it shows:* All 16 ways a Hamilton cycle (thickened) can enter and leave Γ_v once, leaving the crossing unchanged.
- **Fig. 10 (p. 12)** — "The changes to a crossing at v when Γ_v is of type (b)." *What it shows:* Four ways a Hamilton cycle enters and leaves Γ_v twice, and the local Reidemeister modifications replacing the crossing with 1, 2, or 4 crossings in H'.
- **Fig. 11 (p. 14)** — "A Hamiltonian RP-graph of 9_{32} and its realization in the cubic lattice." *What it shows:* Minimum RP-graph of 9_{32} with vertices 1–9 along a Hamilton cycle (top) and its planar-like cubic-lattice embedding along the y-axis (bottom).
- **Fig. 12 (p. 15)** — "The embedding of vertices of C for n = 14 and n = 23." *What it shows:* Snake-like 2D grid layouts of 14 vertices (4×4 grid) and 23 vertices (5×5 grid) in z = 0.
- **Fig. 13 (p. 16)** — "The local embedding of C." *What it shows:* Lattice paths in −1 ≤ z ≤ 1 between v_ℓ and v_{ℓ+1} for vertex types (a), (b), (c).
- **Fig. 14 (p. 18)** — "Examples of edges of different levels." *What it shows:* Nested U-edges of levels 1, 2, and 3 bounding regions R_e along C.
- **Fig. 15 (p. 19)** — "The embedding of jump 0 edges." *What it shows:* Perspective view of six jump-0 U-edges e_1–e_6 routed above C in the x = 3i plane.
- **Fig. 16 (p. 21)** — "The embedding of edges with jump number 1." *What it shows:* Four cases (a)–(d) of routing a jump-1 U-edge between v_r and v_s using v_r^\*, v_s^\* as needed.
- **Fig. 17 (p. 23)** — "The embedding of edges with jump number ≥ 2." *What it shows:* Four cases (a)–(d) of routing a jump ≥ 2 U-edge via the y = Y(e) plane.
- **Fig. 18 (p. 28)** — "Changing F into the embedding of a knot or link." *What it shows:* Local replacement of v_1 v v_3 at vertex v by R_v (over-strand) or L_v (under-strand) using two x-steps.

## Stated limitations, open problems, future work
- Problem 1.2 (p. 3) / Question 6.2 (p. 29): Whether L(K) ≤ c · Cr(K) for all knots/links (or sup L(K)/Cr(K) = ∞).
- Question 6.3 (p. 29): Whether for any 1 < p ≤ 3/2 there exists an infinite family with L(K) ≥ a · (Cr(K))^p.
- Question 6.4 (p. 29): Whether the embedding algorithm in §4 can be improved to O((Cr(K))^p) for 1 ≤ p < 3/2.
- p. 28: "There is apparently ample room left for the improvement of the constant we obtained here."

## References worth following
- [2] G. Buck, Four-thirds power law for knots and links, Nature 392 (1998) 238–239.
- [3] G. Buck, J. Simon, Thickness and crossing number of knots, Topology Appl. 91(3) (1999) 245–257.
- [7] J. Cantarella, R. B. Kusner, J. M. Sullivan, On the minimum ropelength of knots and links, Invent. Math. 150(2) (2002) 257–286.
- [13] Y. Diao, C. Ernst, M. Thistlethwaite, The linear growth in rope length of a family of knots, J. Knot Theory Ramifications (submitted).
- [15] H. Johnston, J. Cantarella, An upper bound on the minimal edge number of an n-crossing lattice knot, Preprint.
- [29] W. T. Tutte, A theorem on planar graphs, Trans. Amer. Math. Soc. 83 (1956) 99–116.

## Extraction notes
- All 30 pages viewed and verified against page images.
- ⚠ Minor internal typos preserved as printed: p. 4 defines Z^3 using symbol `N` ("Here, N is the set of all integers"); p. 10 cites "Theorem 2.4" (actually Lemma 2.4); p. 11 writes `Γ(v)` for `Γ_v` and "bottom portion of Fig. 11" (actually Fig. 10).
- No figures rendered (no renderer available in sandbox).
