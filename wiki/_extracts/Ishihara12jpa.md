# Ishihara12jpa — Bounds for the minimum step number of knots confined to slabs in the simple cubic lattice
- **Authors:** K Ishihara (Saitama University; present: Imperial College London), R Scharein (San Francisco State University), Y Diao (UNC Charlotte), J Arsuaga (SFSU), M Vazquez (SFSU), K Shimokawa (Saitama University)
- **Venue / year / identifiers:** J. Phys. A: Math. Theor. 45 (2012) 065003 (24pp) (Received 29 September 2011; final form 21 December 2011; published 26 January 2012). doi:10.1088/1751-8113/45/6/065003. PACS: 87.10.Hk, 87.10.Rt, 87.14.ep, 87.15.A−. MSC: 57M25, 92B99.
- **File:** papers/ishihara2012.pdf   **Pages:** 24
- **Text layer:** ok

## Abstract
Volume confinement is a key determinant of the topology and geometry of a polymer. However, the direct relationship between the two is not fully understood. For instance, recent experimental studies have constructed P4 cosmids, i.e. P4 bacteriophages whose genome sequence and length have been artificially engineered and have shown that upon extraction their DNA knot distribution differs from that of wild-type bacteriophage P4. In particular, it was observed that the complexity of the knots decreases sharply with the length of the packed genome. This problem is the motivation of this paper. Here, a polymer is modeled as a self-avoiding polygon on the simple cubic lattice and the confining condition is such that the polygon is bounded between two parallel planes (i.e. bounded within a slab). We estimate the minimum length required for such a polygon to realize a knot type. Our numerical simulations show that in order to realize a prime knot (with up to ten crossings) in a 1-slab (i.e. a slab of height 1), one needs a polygon of length strictly longer than the minimum length needed to realize the same knot when there is no confining condition. In the case of the trefoil knot, we can in fact establish this result analytically by proving that the minimum length required to tie a trefoil in the 1-slab is 26, which is greater than 24, the known minimum length required to tie a trefoil without a confinement condition. Additionally, we find that in the 1-slab not all geometrical realizations of a given knot type are equivalent under BFACF moves. This suggests that in certain confined volumes, knowing the topology of a polymer is not enough to describe all its states.

## Notation and conventions
- **Simple cubic lattice Z^3:** step = unit segment; step number n = length of polygon = a + b + c (total x-, y-, z-steps; assumed a ≤ b) (p. 3).
- **MSN ℓ(\mathcal{K}), ℓ_i(\mathcal{K}):** minimum step number of knot type \mathcal{K} in Z^3, and in the **i-slab** {(x, y, z) ∈ Z^3 | 0 ≤ z ≤ i, i ∈ N} (pp. 2–3).
- **Canonical lattice polygon (Definition 1, p. 3):** equivalence class under rigid motions (translations, rotations, reflections) — in the i-slab, rotations/shifts keeping K in the i-slab (p. 15).
- **Projection π_y(K) = G:** orthogonal projection onto x–z-plane; edge multiplicity m(e), vertex multiplicity m(v), total multiplicity ∑ m(e). **Regular lattice projection / diagram (Definition 2, p. 3):** m(e) = 1 for all edges and only transversal double points (with over/underpass info for diagram).
- **i-slab reducible / irreducible (Definition 3, p. 4):** reducible if step number can be reduced using only BFACF type 0 and type −2 moves within the i-slab; otherwise irreducible.
- **i-slab equivalent / ergodicity class E_i(K) (Definition 4, p. 12):** set of lattice polygons in the i-slab reachable from K by BFACF moves within the i-slab; E(K) = E_∞(K).
- **Standard conformation (Definition 5, p. 12):** every plane perpendicular to x–y-plane contains finitely many disjoint points and at most one connected path of K, and m(e) = 1 for all e ∈ E(G).
- **Span:** minimum extent in any coordinate direction over all minimal-step polygons of knot type \mathcal{K} in Z^3 (p. 15).
- **Δ_i(\mathcal{K}):** ℓ_i(\mathcal{K}) − ℓ(\mathcal{K}) (p. 16).

## Numbered statements
- **Proposition 1 (p. 4, adapted from [29]).** Let K be an n-step irreducible lattice polygon of nontrivial prime knot type \mathcal{K} that is contained in an i-slab. Then, there exist positive integers k and l such that 2 ≤ k ≤ n/6, k ≤ l ≤ (n−2k)/4 and K is contained in one of the following three rectangular boxes:
  (⌊l/2⌋ + 1) × (⌊(n − 2(k+l))/4⌋ + 1) × (min{i, ⌊k/2⌋ + 1}),
  (⌊k/2⌋ + 1) × (⌊(n − 2(k+1))/4⌋ + 1) × (min{i, ⌊l/2⌋ + 1}) ⚠ [printed `k+1` for `k+l`], or
  (⌊k/2⌋ + 1) × (⌊l/2⌋ + 1) × (min{i, ⌊(n − 2(k+l))/4⌋ + 1}).
  Moreover, K is always contained in a rectangular box of dimensions ⌊(n+4)/8⌋ × ⌊(n+4)/8⌋ × i.
- **Corollary 1 (p. 5, proved here).** Let K be an n-step irreducible lattice polygon of nontrivial prime knot type \mathcal{K} that is contained in an i-slab. Let a, b and c be the total number of x-, y- and z-steps in K, respectively. Then, G = π_y(K) is contained in a rectangle of dimensions ⌊(n+4)/8⌋ × i. Moreover, in the case that i ≥ 2 and a ≤ c ≤ b or i ≥ 2 and a ≤ b ≤ c, then G is contained in a rectangle of dimensions ⌊n/12 + 1⌋ × i or ⌊n/12 + 1⌋ × i, respectively.
- **Theorem 1 (p. 5, proved here).** The MSN of the 3_1 knot in the 1-slab is 26 (i.e. ℓ_1(3_1) = 26). Furthermore, the MSN of any nontrivial knot in the 1-slab is at least 26.
  Proof idea: Exhibit a 26-step trefoil in the 1-slab (Fig. 3), and rule out any 24-step nontrivial knot in the 1-slab using the MSN algorithm: Corollary 1 restricts G = π_y(K) to a 3×1 rectangle; 0-moves and Proposition 2 leave 67 weighted graphs (Fig. 9); Proposition 3 (c ≤ a, c ≤ b) narrows these to 36 graphs; enumerating diagrams with ≥ 3 crossings leaves 13 graphs (Fig. 12), of which all realizations are trivial except graph 4–1, which forces ≥ 7 distinct y-coordinates (≥ 12 y-steps, total ≥ 26 steps) (pp. 5–11).
- **Proposition 2 (p. 6, quoted from [30]).** Let e be an edge of G whose endpoints are v_1 and v_2. If 4m(e) > m(v_1) + m(v_2) then K is reducible. In particular, if 2m(e) ≥ m(v_1) and 2m(e) > m(v_2), then K is reducible.
- **Proposition 3 (p. 8, proved here).** Suppose an irreducible lattice knot K in 1-slab has at least six steps. Then, c ≤ a and c ≤ b.
  Proof idea: Count upper paths (c/2) and lower paths (c/2) and their x–y-projection intersections w_i, w'_j; irreducibility gives at least ∑(w_i + 1) − ∑(w'_j − 1) = c x-steps (and similarly y-steps) (pp. 8–9).
- **Theorem 2 (p. 12, proved here, extending [23, 32]).** Let K_1 and K_2 be any two lattice polygons of the same knot type in an i-slab where i ≥ 2; then, K_2 ∈ E_i(K_1). In other words, there is only one ergodicity class for each knot type in the i-slab if i ≥ 2.
  Proof idea: Adapt Janse van Rensburg–Whittington [32] to put K_1, K_2 into standard conformation within the i-slab and realize all lattice Reidemeister moves (including R-III, which needs height ≥ 2) via i-slab BFACF moves (pp. 12–13).
- **Theorem 3 (p. 13, proved here).** For each knot type \mathcal{K}, there are infinitely many ergodicity classes in the 1-slab.
  Proof idea: Combine Proposition 4 with the fact that in a projection onto Q = {εx + εy + z = 0} (0 < ε ≪ 1), every BFACF move in the 1-slab corresponds to planar isotopy or Reidemeister I/II, never Reidemeister III (p. 14).
- **Proposition 4 (p. 13, proved here; proof suggested by Chuichiro Hayashi).** For each knot type \mathcal{K}, there are infinitely many distinct pairs of diagrams (D_1(\mathcal{K}), D_2(\mathcal{K})), such that D_1(\mathcal{K}) and D_2(\mathcal{K}) are related by at least one Reidemeister III move.
  Proof idea: Use D # nA where A is the unknot diagram with D_4(A) = −1; by Proposition 5, D_4(D # nA) = D_4(D) − n, so transforming D # nA to D # mA requires ≥ |m − n| R-III moves (p. 14).
- **Proposition 5 (p. 14, quoted from Östlund [36]).** The invariant D_4 of knot diagrams is additive under the connected sum of knot diagrams and does not change under Reidemeister moves I and II.

## Key equations and quantitative claims outside numbered statements
- p. 2: Quoted unconfined MSNs: ℓ(3_1) = 24 [26], ℓ(4_1) = 30, ℓ(5_1) = 34 [30, 31].
- p. 4: BFACF parameters: fugacity z ∈ (0, z_c = 0.2134); p(0) = (1 + z^2)/(2(1 + 3z^2)), p(2) = z^2/(1 + 3z^2), p(−2) = 1/(1 + 3z^2).
- p. 4: Non-minimal 1-slab irreducible unknot exists at length 36 (Fig. 2).
- p. 12: Remark: Atsumi Suzuki verified all polygons in the 1-slab with ≤ 24 edges are 1-slab reducible. Proving MSNs for 4_1 and 5_1 in 1-slab via the MSN algorithm would require enumerating weighted graphs in 4×1 and 5×1 with total multiplicities up to 22 and 24, respectively.
- p. 15–16 (numerical): 110 unconfined starting polygons per prime knot up to 10 crossings, confined via wedge, then 100,000 BFACF iterations at z ~ U(0, 0.2) + 60,000 at z = 0.02. Estimated 1-slab MSN is strictly greater than unconfined MSN for every nontrivial prime knot ≤ 10 crossings (e.g., 10_{88}: 62 → 84; Table A1).
- p. 16 (numerical): Ergodicity classes at MSN in 1-slab for knots ≤ 8 crossings (Table A2): 10 knots have 1 class (3_1, 5_1, 6_2, 6_3, 7_1, 7_4, 7_7, 8_2, 8_21, plus 0_1), 2 knots have 2 classes (4_1, 7_6), and 7 knots have 4 classes (5_2, 6_1, 7_2, 7_3, 7_5, 8_1, 8_3); class sizes range from 1 (7_7) to 2,205 (7_2).
- p. 17–18 (numerical): Alternating vs non-alternating 1-slab MSNs (Table 1): 8 cr. alt 60–72 vs non-alt 48–54; 9 cr. alt 62–80 vs non-alt 58–70; 10 cr. alt 72–88 vs non-alt 56–76. Most non-alternating knots have span 3, and none have span 2 or 5 (Fig. 18).

## Methods / algorithms
**Exact MSN algorithm in the i-slab (§3, p. 5):**
- Step 0: Enumerate all rectangles satisfying Corollary 1.
- Step 1: Enumerate all weighted planar graphs in R with total multiplicity ≤ 2n/3.
- Step 2: Generate all knot diagrams K_G projecting to each G.
- Step 3: Enumerate lattice polygon realizations with ≤ n steps and determine knot types.

**Numerical BFACF search for i-slab MSNs and ergodicity classes (§6–7, pp. 14–15):**
1. Generate 110 unconfined polygons per knot type via BFACF switching between high and low z.
2. Confine from j-slab to i-slab (i = 1, 2, 3, 4) using a wedge region of height j+2 and sliding vertical confinement plane B (Fig. 15).
3. Run 100,000 BFACF iterations with z ~ U(0, 0.2) and 60,000 iterations at z = 0.02 inside the i-slab; record minimum-length polygons.
4. Standardize via lexicographically least NEWSUD string over 16 i-slab-preserving orientations/reversals × n cyclic shifts (×2 for reflections if achiral).
5. For 1-slab, test if minimal conformations belong to distinct BFACF ergodicity classes.

## Tables
- **Table 1 (p. 18)** — *Crossing numbers and MSNs of prime knots in 1-slab.*

| Crossing number | Alternating | Non-alternating |
| --- | --- | --- |
| 3 | 26 | – |
| 4 | 36 | – |
| 5 | 38–42 | – |
| 6 | 48–50 | – |
| 7 | 50–56 | – |
| 8 | 60–72 | 48–54 |
| 9 | 62–80 | 58–70 |
| 10 | 72–88 | 56–76 |

- **Table A1 (pp. 19–21)** — *Numerical data for unconfined span (s) as well as the MSN for knots (k) in unconfined space (u) and in the i-slab for i = 1, 2, 3, 4(1, 2, 3, 4). Data are provided for all prime knots with up to ten crossings.*
  Full 250-row table written to [../data/Ishihara12jpa_tableA1.csv](../data/Ishihara12jpa_tableA1.csv). First 10 rows:

| k | s | u | 4 | 3 | 2 | 1 |
| --- | --- | --- | --- | --- | --- | --- |
| 0_1 | 0 | 4 | 4 | 4 | 4 | 4 |
| 3_1 | 2 | 24 | 24 | 24 | 24 | 26 |
| 4_1 | 3 | 30 | 30 | 30 | 32 | 36 |
| 5_1 | 2 | 34 | 34 | 34 | 34 | 38 |
| 5_2 | 2 | 36 | 36 | 36 | 36 | 42 |
| 6_1 | 3 | 40 | 40 | 40 | 42 | 48 |
| 6_2 | 3 | 40 | 40 | 40 | 42 | 48 |
| 6_3 | 3 | 40 | 40 | 40 | 44 | 50 |
| 7_1 | 2 | 44 | 44 | 44 | 44 | 50 |
| 7_2 | 3 | 46 | 46 | 46 | 48 | 54 |

- **Table A2 (p. 22)** — *Number of ergodicity classes of knots with MSN in the 1-slab.*

| Knot | Length | Ergodicity class | Number of conformations |
| --- | --- | --- | --- |
| 0_1 | 4 | 1 | 1 |
| 3_1 | 26 | 1 | 6 |
| 4_1 | 36 | 2 | 43, 55 |
| 5_1 | 38 | 1 | 12 |
| 5_2 | 42 | 4 | 10, 34, 63, 795 |
| 6_1 | 48 | 4 | 10, 91, 546, 990 |
| 6_2 | 48 | 1 | 285 |
| 6_3 | 50 | 1 | 156 |
| 7_1 | 50 | 1 | 18 |
| 7_2 | 54 | 4 | 49, 120, 570, 2205 |
| 7_3 | 54 | 4 | 51, 123, 135, 402 |
| 7_4 | 54 | 1 | 1728 |
| 7_5 | 56 | 4 | 6, 149, 277, 388 |
| 7_6 | 56 | 2 | 191, 540 |
| 7_7 | 56 | 1 | 1 |
| 8_1 | 60 | 4 | 70, 124, 1602, 2073 |
| 8_2 | 60 | 1 | 336 |
| 8_3 | 60 | 4 | 51, 51, 1065, 1067 |
| 8_{21} | 54 | 1 | 4 |

- **Table A3 (p. 23)** — *Example of polygons in ergodicity classes with MSNs.*

| Class | Conf | NEWSUD form |
| --- | --- | --- |
| 3_1 | 6 | DEENNUNWWDSSEUEEDNNWWSUWSS |
| 4_1–1 | 43 | DEEEENNUWWSDWWWSSEEUNNNDEESUSSSWWWNN |
| 4_1–2 | 55 | DEEENNNWUNWWDSWSSEEUNNDNEEUSSWDWWUSS |
| 5_1 | 12 | DEENNUEEDNNWWSUWWDSSEUEEDNNUNWWDSSUWSS |
| 5_2–1 | 10 | DEEENNNUEESSWWWDNNUNWWDSSEUEEEDNNWWWSUWSSS |
| 5_2–2 | 34 | DEEEEUNNWDWWUSSSDWWNNEEEUNNDEESSWUSSSWWWNN |
| 5_2–3 | 63 | DEEEESSUWWNDWWWNNEEUNEESSSDSWWUNNENDNWWUSS |
| 5_2–4 | 795 | DEEENNNUWWDSSUSSDWWNNUNNDENEESSUWWDWWSSUEE |
| 6_1–1 | 10 | DEEENNNUNEEDSSWUWWWDWNNUEESDSSUEEENNWDNWWWSUWSSS |
| 6_1–2 | 91 | DEEEEUNNDNWWUSSDWWWSSEEUNNNDEEUNEEDSSWWUSSSWWWNN |
| 6_1–3 | 546 | DEEEESSUWWNDWWWNNEEUNNDEESSWUSWSSDEENUNNNWDWWUSS |
| 6_1–4 | 990 | DEEENNNUWWDSSUSSDWWNNUWNNDEESUEEDNNUWWSWSDWSSUEE |
| 6_2 | 285 | DEEENNUENNDWWSUSWSDWWNNUEEDSESUEEDNNWUNWWDWSSUSS |
| 6_3 | 156 | DEEEENNUWWDSWWUWNNDEESUSSSDWWNNNEUNEEDESSUSSSWWWNN |
| 7_1 | 18 | DEENNUEEDNNUNWWDSSUWWDSSEUEEDNNUEEDNNWWSUWWDSSUWSS |
| 7_2–1 | 49 | DEEEEUNNDENNUWWSSDWWUSSSDWWNNEEEUNNDEEUESSDWWUSSSWWWNN |
| 7_2–2 | 120 | DEEENNNUNEEDSSUSWWWDNNUNWWDSSEUEEEDSEENNUWWDNWWWSUWSSS |
| 7_2–3 | 570 | DEEEESSUWWNDWWWNNEEUNNDEESUSSSDSWWUNNENDEENNUWWSDWWUSS |
| 7_2–4 | 2205 | DEEENNNUWWDSSUSSDWWNNUWWDNNEEUENEDESSUWWDNNWUWSSDSSUEE |
| 7_3–1 | 51 | DEEENNNUWWDNWWUSSDSSSEEUNNNDENNUWWSDWWSSUEEDEEUSSSWWNN |
| 7_3–2 | 123 | DEEENNNUNEEDSSWUWWWDSWWNNUEEDNEEESUESSWWWDNNUNWWDSSUSS |
| 7_3–3 | 135 | DEEEEUENNDWWSUSSSDWWUSWWDNNEEUNENNEESDESSWWWUSSDWWNUNN |
| 7_3–4 | 402 | DEEEEUEEDSSWWUWWNNWNDWNNEEUSSDEEESSUSSDWWNNUNNNDWWUWSS |
| 7_4 | 1728 | DEEENUEEDNNWWSUWWDSWWNNUEEDNEEEUSSDSSUWWNDNNUNWWDSSUSS |
| 7_5–1 | 6 | DEEEENUNWWWSSSDWWNNEEEUSSDSSEEUNNDENNNWWSUSEESSDWWUWWWNN |
| 7_5–2 | 149 | DEEEESSSUEENNWWWDSSUSSDWWNNUNNDWWSSESUEEDEEENNUWWWDWWUNN |
| 7_5–3 | 277 | DEEENNNUWWDSSUSSDWWNNUNNNDEEESSUWWDWWUNNNEESSDWWWSSESUEE |
| 7_5–4 | 388 | DEEEESUSSDWWWUWSSDEENUNNNWDWSSSEUSEENNNDEENNUWWSDWSWUWNN |
| 7_6–1 | 191 | DEEEEUENNDWWSUSSDESSUWWNNDWWWNNEEUSSSDEEUEEDNNNWUNWWWWSS |
| 7_6–2 | 540 | DEEEENUENNDNWWWUWWDSWSSEEUNNDNNEEUSSDSSUSEEDNNWUWWDWWUSS |
| 7_7 | 1 | DEEEEEUNNWWWSDWWWSSEEUNNNDEESUSWSDSEEUNNNDEESSWWWUSWWWNN |
| 8_1–1 | 70 | DEEENNNUNEEDSSUESSDWWNNUWWWDWNNUEESDSSUEEEDENNUWWDNWWWSUWSSS |
| 8_1–2 | 124 | DEEEEUNNDEENNUWWSDWWUSSDWWWSSEEUNNNDEEUNNDEESUSSDWWUSSSWWWNN |
| 8_1–3 | 1602 | DEEEESSUWWNDWWWNNEEUNNDEEUESSDWWUSWSSDEENUNNNDENNUWWSSDWWUSS |
| 8_1–4 | 2073 | DEEENNNUWWDSSUSSDWWNNUWWDNNEUNNDEESSSUEEDNNUWWWDWWUSSEDSSUEE |
| 8_2 | 336 | DEEENNUEEDNNWUNWWDSSUSWSDWWNNUEEDSESUEEDNNUENNDWWSUWWDWSSUSS |
| 8_3–1 | 51 | DEEENNNUENNDWWSUWWWSDWSSEEEUNNDNNUEESDESSUWWDWWWUWNNDEESUSSS |
| 8_3–2 | 51 | DEEENNNUWWDNWWUSSDSSSEUSEENNNDWWUWWDNNEEUNEEDSSUWSSSDSWWUNNE |
| 8_3–3 | 1065 | DEEEEUEEDNNWWUWWSSWSDWWSSUEENDEEUNNNDNNEEUSSDSSWWWUSSDWWNUNN |
| 8_3–4 | 1067 | DEEEEUEEDSSWWUWWNNWNDWWNNUEESDEEUSSSDSSEEUNNDNNWWWUNNDWWSUSS |
| 8_{21} | 4 | DEEENUEENNNWWDWSSSUSEEDNNWNUWNWWDSSEUEEENDNNWWWSSUWSSS |

## Figures
- **Figure 1 (p. 4)** — "The figures illustrate type 0, 2 and −2 moves from the BFACF algorithm. A vertex in the figure marked by an open circle indicates a lattice point not occupied by the lattice polygon." *What it shows:* Local square-move diagrams for type 0 (corner flip) and type ±2 (pushing/pulling a unit edge).
- **Figure 2 (p. 4)** — "Irreducible trivial polygon of length 36 in the 1-slab." *What it shows:* 3D KnotPlot rendering of a 36-step unknotted polygon in the 1-slab.
- **Figure 3 (p. 6)** — "The figure shows a lattice realization K of the knot 3_1, where K has 26 steps and is embedded in the 1-slab. K projects onto a weighted graph G. The corresponding regular lattice diagram is shown on the bottom right." *What it shows:* 3D 26-step trefoil K in the 1-slab projecting vertically onto a 3×1 weighted graph G, plus its regular lattice diagram.
- **Figure 4 (p. 6)** — "The enumeration of all paths that are contained in a rectangle of size 3 × 1." *What it shows:* 22 simple lattice paths in a 3×1 rectangle.
- **Figure 5 (p. 7)** — "The enumeration of all trees (that are not paths) that are contained in a rectangle of size 3 × 1." *What it shows:* 37 lattice trees (non-paths) in a 3×1 rectangle.
- **Figure 6 (p. 7)** — "The enumeration of all planar graphs with cycles that are contained in a rectangle of size 3 × 1. For graphs other than G_1–G_8, the number of cycles can be increased by performing a 0-move on K in the 1-slab, or the corresponding K is reducible." *What it shows:* 30 cyclic subgraphs of the 3×1 grid, with G_1–G_8 labeled.
- **Figure 7 (p. 7)** — "A 0-move on P that increases the number of cycles in G by 1." *What it shows:* Local 3D lattice corner move creating an extra cycle in the projection.
- **Figure 8 (p. 8)** — "The figure on the left shows a weighted graph G with an edge e spanning two vertices v_1 and v_2. …" *What it shows:* Weighted graph example with m(e) = 4, m(v_1) = 8, m(v_2) = 6, its 3D lift K, and a second weighted graph example.
- **Figure 9 (p. 9)** — "The list of all possible cases for the weighted graph G = π_y(K) satisfying the conclusions of corollary 1 and proposition 2." *What it shows:* 67 weighted graphs grouped by G_1–G_8 (36 marked with asterisks).
- **Figure 10 (p. 10)** — "At least w_i + 1 (bold) x-steps are counted for the ith upper path." *What it shows:* Schematic of upper-path x-steps around projected intersections.
- **Figure 11 (p. 10)** — "At most w'_j − 1 (bold) x-steps are counted twice for the jth lower path." *What it shows:* Schematic of lower-path x-steps counted twice.
- **Figure 12 (p. 11)** — "The list of weighted graphs G (first row) with a regular lattice diagram having at least three crossings (third row). …" *What it shows:* 13 weighted graphs (top), their regular lattice projections (middle), and regular lattice diagrams with ≥ 3 crossings (bottom).
- **Figure 13 (p. 11)** — "A lattice knot K that projects onto the weighted graph 4–1 (shown under the knot, and in figure 9). The figure on the right shows the corresponding regular lattice diagram." *What it shows:* 3D lattice polygon projecting to graph 4–1 with steps s_1–s_7 labeled, and its regular lattice diagram.
- **Figure 14 (p. 13)** — "Top-left: a projection diagram of the trivial knot with an invariant D_4(A) = −1 from [36]. …" *What it shows:* Unknot diagram A, connected sum D # A, Gauss diagram G_A, crossing sign convention, and subdiagram d_4.
- **Figure 15 (p. 14)** — "A wedge region of Z^3." *What it shows:* Cross-section schematic of a knotted polygon inside a wedge of height j+2 with sliding vertical confinement plane B.
- **Figure 16 (p. 16)** — "The average of Δ_1(\mathcal{K}) increases with the minimum crossing number of \mathcal{K}. Bars shows the range of Δ_1(\mathcal{K})." *What it shows:* Scatter/error-bar plot of Δ_1(\mathcal{K}) vs crossing number (3 to 10), rising from 2 at c=3 to ~15.5 at c=10 (range up to 26).
- **Figure 17 (p. 17)** — "Two representatives of different ergodicity classes of knot type 4_1 of minimum length are shown. …" *What it shows:* Two 3D KnotPlot renderings of 36-step 4_1 knots in the 1-slab with blue starting vertices.
- **Figure 18 (p. 17)** — "This graph shows the behavior of alternating versus non-alternating prime knots with eight, nine and ten crossings with respect to their span." *What it shows:* 100% stacked bar chart of span 2, 3, 4, 5 percentages for 8-, 9-, and 10-crossing alternating vs non-alternating prime knots.

## Stated limitations, open problems, future work
- p. 18: Values in Tables A1 and A2 are numerical upper bounds on MSNs; analytical proof is only available for 3_1 in the 1-slab (ℓ_1(3_1) = 26).
- p. 18–19: Future work: associate ergodicity class counts with knot families; relate knot complexity to i-slab MSN; extend to other confined spaces and other lattices (BCC, FCC).

## References worth following
- [23] E. J. Janse van Rensburg, J. Math. Chem. 45 (2009) 7–38.
- [26] Y. Diao, Minimal knotted polygons on the cubic lattice, J. Knot Theory Ramifications 2 (1993) 413–425.
- [29] R. Scharein, K. Ishihara, J. Arsuaga, Y. Diao, K. Shimokawa, M. Vazquez, Bounds for the minimum step number of knots in the simple cubic lattice, J. Phys. A: Math. Theor. 42 (2009) 475006.
- [32] E. J. Janse van Rensburg, S. G. Whittington, The BFACF algorithm and knotted polygons, J. Phys. A: Math. Gen. 24 (1991) 5553–5567.
- [36] O.-P. Östlund, J. Knot Theory Ramifications 10 (2001) 1215–1227.

## Extraction notes
- All 24 pages viewed and verified against page images.
- Note: The existing [Ishihara12.md](Ishihara12.md) in `wiki/_extracts/` is only a 1-page technical-report cover; this extract covers the full 24-page *J. Phys. A* paper (`ishihara2012.pdf`).
- ⚠ Proposition 1 (p. 4) prints `n − 2(k+1)` in the second box formula (evident typo for `n − 2(k+l)`).
- Table A1 (250 rows) written to `wiki/data/Ishihara12jpa_tableA1.csv` and verified against pp. 19–21; Tables 1, A2, A3 verified cell by cell against pp. 18, 22, 23.
- No figures rendered (no renderer available in sandbox).
