# DEJvR99 — Thicknesses of knots
- **Authors:** Y. Diao (University of North Carolina at Charlotte), C. Ernst (Western Kentucky University), E. J. Janse van Rensburg (York University, North York, Ontario)
- **Venue / year / identifiers:** Math. Proc. Camb. Phil. Soc. 126 (1999), 293–310 (Received 13 June 1997; revised 24 November 1997).
- **File:** papers/diao1999.pdf   **Pages:** 18
- **Text layer:** ok

## Abstract
In this paper we define a set of radii called thickness for simple closed curves denoted by K, which are assumed to be differentiable. These radii capture a balanced view between the geometric and the topological properties of these curves. One can think of these radii as representing the thickness of a rope in space and of K as the core of the rope. Great care is taken to define our radii in order to gain freedom from small pieces with large curvature in the curve. Intuitively, this means that we tend to allow the surface of the ropes that represent the knots to deform into a non smooth surface. But as long as the radius of the rope is less than the thickness so defined, the surface of the rope will remain a two manifold and the rope (as a solid torus) can be deformed onto K via strong deformation retract. In this paper we explore basic properties of these thicknesses and discuss the relationship amongst them.

## Notation and conventions
- **c-neighbourhood K(c):** {x ∈ R^3 : d(x, K) ≤ c} for a C^1 knot K of length L parametrized by arc length α(t) (p. 3).
- **Maximum thickness t_m(K):** supremum over all c such that for any 0 < c' < c, K(c') is homotopic to K via strong deformation retract (p. 3).
- **Disk thickness t_D(K):** for a C^2 curve K, supremum over all r > 0 ("nice") such that normal disks D_x(r) and D_y(r) of radius r centered at x, y ∈ K are disjoint for all x ≠ y (p. 3).
- **D(K):** minimum over the distances between all doubly critical points on K (points x, y where the chord y − x is perpendicular to the tangents at x and y) (pp. 1–2, 3).
- **s(x, y):** length of the shorter arc on K between x and y (p. 4).
- **T_ε-thickness:** for a C^1 curve K and ε ∈ [0, 2π/3), c is **ε-nice** if D_x(c) ∩ D_y(c) = ∅ for all x, y ∈ K with s(x, y) ≥ ε c; T_ε(K) = sup{t : t is ε-nice}. T_0(K) = t_D(K) (p. 4).
- **d(x, y), θ(x, y):** Euclidean distance between x and y, and the smaller angle between α'(t_0) and y − x (p. 4).
- **t_ε-thickness:** for a C^1 curve K and ε ∈ [0, 2π/3),
  t_ε(K) = inf_{x, y ∈ K} { d(x, y) / (2 sin θ(x, y)) | 2 sin θ(x, y) s(x, y) / d(x, y) ≥ ε } (eq. 2, p. 5).
  The condition is the **controlling condition**, 2 sin θ(x, y) s(x, y) / d(x, y) is the **controlling function**, and M_ε ⊂ K × K is the set where it holds (p. 5).
- **C^k metric:** on unit-length C^k knots, d(K_1, K_2) = inf sup_{0 ≤ t ≤ 1} ∑_{j=0}^k |α^{(j)}(t) − β^{(j)}(t)| (eq. 10, p. 11).
- **E_{Proj}(K):** projection energy ∫_{K×K} (sin^2 θ(x, y) / d^2(x, y)) dx dy (eq. 35, p. 16).
- **t_ε(P):** discrete analogue for an equilateral polygon P with vertices V = {v_0, …, v_{n-1}}, |v_i − v_{i+1}| = 1, taking infimum over x, y ∈ V with tangent at v_i parallel to v_{i+1} − v_{i-1} (eq. 36, p. 16).
- **Thickness of a knot type \mathcal{K}:** normalized by length, sup t_ε(K)/L(K) or sup T_ε(K)/L(K) over all K of knot type \mathcal{K} (p. 15; radius/length convention, reciprocal of ropelength).

## Numbered statements
- **Theorem 2.1 (p. 3, quoted from Litherland–Simon–Durumeric–Rawdon [2]).** t_D(K) = min{ (1/2) D(K), 1/κ } where κ is the maximum curvature of K.
- **Theorem 3.1 (p. 6, proved here).** T_ε(K) defines a thickness of K, i.e., K(c) is a solid torus which is homotopic to K via a strong deformation retract for every c < T_ε(K) (for 0 < ε < 2π/3).
  Proof idea: Combine Lemmas 3.2–3.5: K(c) is a solid torus for small c ≤ c_0, (0, c_0) consists of ε-nice numbers, and ∂K(c) has no critical points for c < T_ε(K), so Ferry's theorem gives a strong deformation retract from K(c) to K(c_0) and hence to K (p. 6, 10).
- **Lemma 3.2 (p. 6, proved here).** Let K be a C^1 curve. There exists c_0 > 0 such that K(c) is a solid torus which is homotopic to K via strong deformation retract if 0 < c ≤ c_0.
  Proof idea: Partition K into m short arcs of length < δ_0 with minimum non-adjacent separation h; for c ≤ c_0 < h/4, show the path component E_x(c) of Σ_x ∩ K(c) is star-convex, meets K only at x, and is disjoint for distinct partition points, then tilt planes slightly to give K(c) a product structure K × P_x(c) (pp. 6–9).
- **Lemma 3.3 (p. 9, proved here).** For each 0 < ε < 2π/3 there exists an interval (0, c_0) of ε-nice numbers, so T_ε(K) > 0.
- **Lemma 3.4 (p. 9, proved here).** ∂K(c) contains no critical points for any c < T_ε(K) if ε < 2π/3.
- **Lemma 3.5 (p. 10, proved here).** For any c < T_ε(K), K(c) is a solid torus which is homotopic to K via strong deformation retract.
- **Theorem 3.6 (p. 10, proved here).** t_ε(K) also defines a thickness of K, i.e., K(c) is a solid torus which is homotopic to K via a strong deformation retract for every c < t_ε(K).
  Proof idea: Show t_ε(K) ≤ T_ε(K) for all ε > 0 (and t_0(K) ≤ T_0(K) as ε ↘ 0) and apply Theorem 3.1 (p. 10).
- **Theorem 4.1 (p. 11, proved here).** t_0(K) is continuous in C^2.
  Proof idea: Show 2 sin θ(α(t), α(t+h)) / d(α(t), α(t+h)) → |α''(t)| uniformly as h → 0, and deduce uniform convergence of 2 sin θ / d for C^2-convergent unit-length curves (pp. 11–12).
- **Theorem 4.2 (p. 13, proved here).** t_D(K) = t_0(K) = T_0(K) ≤ t_ε(K) ≤ T_ε(K) ≤ t_m(K). Furthermore, t_ε(K) and T_ε(K) are nondecreasing functions of ε for each fixed K.
  Proof idea: Show t_0(K) ≥ t_D(K) by proving that if t_0(K) is realized at (x_0, y_0) with x_0 ≠ y_0 and 2 sin θ_0 / d(x_0, y_0) > max κ, then θ(x_0, y_0) = θ(y_0, x_0) = π/2 (doubly critical), contradicting Theorem 2.1 (pp. 13–14).
- **Theorem 4.3 (p. 14, proved here).** If ε ≤ 2, then D(K)/2 ≥ T_ε(K) ≥ t_ε(K). (Fails for ε > 2, Example 3, p. 14–15.)
- **Theorem 4.4 (p. 15, proved here).** T_ε(K) ≤ L/2π for any 0 ≤ ε < 2π/3 and the equality holds only when K is a circle. The same holds for t_ε(K) and t_m(K).
- **Theorem 4.5 (p. 16, proved here, using E_{Proj}(K) ≥ 4π c(K) from Buck [7]).** t_0(K)/L(K) ≤ 1 / √(4π c(K)).

## Key equations and quantitative claims outside numbered statements
- p. 2, 6: Condition ε < 2π/3 is essential; for ε_0 > 2π/3, a slightly perturbed circle can have T_{ε_0}(K) ≈ 1 while K(c) is no longer a solid torus for c near 1 (Remark 4).
- p. 5: If ε > 0, t_ε(K) > 0 is attained at some (x_0, y_0) ∈ M_ε (Remark 1); M_ε ≠ ∅ for ε ∈ (0, 2π/3] (Note, p. 10).
- p. 14 (Example 2): For ellipse x^2/16 + y^2/9 = 1: t_0 = t_D = 9/4 = 2.25; t_{1.34} ≈ 2.40, T_{1.34} ≈ 2.50; t_{1.80} ≈ 2.53, T_{1.80} ≈ 2.75; t_{2.09} ≈ 2.63, T_{2.09} ≈ 2.90; t_m = 3.
- p. 15 (Example 4): For upper half of ellipse x^2/4 + y^2/0.01 = 1, max 2 sin θ(x, y) s(x, y) / d(x, y) ≈ 2.003; one can construct K with D(K) = 2 but t_ε(K) > 2 for ε > 2.003.
- p. 16: For a trefoil of unit length, t_0(K)/L(K) ≤ 1/√(12π) ≈ 0.163. For a unit-edge square, discrete t_0(□) = √2/2 (though polygonal thickness should not exceed 1/2).
- p. 17 (numerical, simulated annealing): Maximal t_ε-thickness of unit-length trefoil is approximately 0.030 (Table 1; nearly independent of ε for N = 32, 64, 128).
- p. 17: Non-maximal figure-eight knot conformations show strong ε-dependence: Fig. 8 has t_ε ≈ 0.0148 (ε ≤ 0.52) and t_ε ≈ 0.0248 in text ⚠ (Fig. 8 caption says 0.0234) for ε ≥ 0.53; Fig. 9 has t_{0.5} = 0.0103, t_{1.0} = 0.0128, t_{1.5} = 0.0149, t_{≥2} = 0.0192.

## Methods / algorithms
Simulated annealing Metropolis Monte Carlo on equilateral polygons (p. 17):
1. State space: equilateral polygons of fixed knot type with N ∈ {32, 64, 128} edges of length 1/N (unit total length).
2. Objective: maximize discrete t_ε(P) (eq. 36, p. 16) for ε ∈ {0.5, 1.0, 1.5, 2.0, 2.09}.
3. Sampling: Markov chain with Metropolis moves and simulated annealing to estimate maximal t_ε.

## Tables
- **Table 1 (p. 17)** — *t_ε-Thickness of the trefoil*

| N | ε = 0.5 | ε = 1.0 | ε = 1.5 | ε = 2.0 | ε = 2.09 |
| --- | --- | --- | --- | --- | --- |
| 32 | 0.0316 | 0.0316 | 0.0315 | 0.0316 | 0.0316 |
| 64 | 0.0305 | 0.0305 | 0.0303 | 0.0305 | 0.0306 |
| 128 | 0.305 ⚠ | 0.0302 | 0.0302 | 0.0302 | 0.0302 |

⚠ Table 1 prints `0·305` for N = 128, ε = 0.5 (evident typo for `0.0305`).

## Figures
- **Fig. 1 (p. 5)** — "O', x, y and α'(t_0) are on the page. If θ = θ(x, y) ≠ 0, then R = d(x, y)/2 sin θ(x, y)." *What it shows:* Circle of radius R centered at O' passing through x and y, tangent to α'(t_0) at x with angle θ between α'(t_0) and chord xy.
- **Fig. 2 (p. 7)** — "z is in E_x(c) and a distance 2c from x. Since there exists a point x' in K such that d(z, x') ≤ c, the distance between x and x' is at most 3c and φ is at least 1 radian." *What it shows:* Caricature of triangle xzx' with |x − z| = 2c, |z − x'| ≤ c, tangent α'(t) at x, and angle φ.
- **Fig. 3 (p. 8)** — "The distance between x and x_y is less than 3c; we can bound φ as in the text. Notice that, as in Figs 1 and 2, it may be that x_y is not in the same plane as α'(t) and y − x." *What it shows:* Triangle x y x_y with point z on xy, tangent α'(t), and angle φ.
- **Fig. 4 (p. 9)** — "z is an intersection point of D_x(c) and D_y(c). x, y and z are on the plane of the page but not necessarily T_x and T_y. The angle θ between T_x and T_y is greater than or equal to the angle θ' shown here. y − P is perpendicular to x − z and we have shown that d(y, P) > (3/4) c ε." *What it shows:* Two intersecting disks D_x(c), D_y(c) meeting at z with angle θ' at z and projection P of y onto xz.
- **Fig. 5 (p. 11)** — "A knotted arc can be constructed which contains the curve in (a) such that its T_ε-thickness is exactly r. By slightly perturbing the curve (let ε → (ε − δ), where δ is a very small angle) we obtain (b), and in this case the T_ε-thickness is not determined by any pair of points on this piece of the curve. The angle θ is equal to (ε − δ)/2." *What it shows:* Two local arc configurations (a) and (b) with radius-r normal-disk centers illustrating discontinuity of T_ε.
- **Fig. 6 (p. 15)** — "If K contains a line segment of length 2 with two quarter circles attached at each end as shown, then, if ε > 2 and r is small enough, T_ε(K) is not determined by any two points on this segment." *What it shows:* Straight segment of length 2 with quarter-circle arcs of radius r at both ends.
- **Fig. 7 (p. 16)** — "A polygonal trefoil with 32 edges and t_ε-thickness 0.0316, with ε = 1.0. This polygon was produced by simulated annealing to maximize the thickness." *What it shows:* 3D projection of a smooth-looking 32-edge polygonal trefoil.
- **Fig. 8 (p. 17)** — "A polygonal figure-eight knot with 128 edges and t_ε-thickness approximately 0.0148 if ε ≤ 0.52 and t_ε-thickness approximately 0.0234 if ε ≥ 0.53." *What it shows:* 3D projection of a relatively smooth 128-edge polygonal figure-eight knot.
- **Fig. 9 (p. 18)** — "A polygonal figure eight knot with 128 edges. The t_ε-thickness of this knot increases from 0.0103 if ε = 0.5 to a maximum of 0.0192 for ε ≥ 2." *What it shows:* 3D projection of a jagged 128-edge polygonal figure-eight knot.

## Stated limitations, open problems, future work
- p. 2: "it is an outstanding question whether one can define a thickness for C^1 curves which is continuous in the space of unit length C^1 curves."
- p. 16: "the thickness of a knotted C^1 curve remains analytically uncomputable, and we settle for a polygonal approximation as the best that we can do at this stage."
- p. 17: Conjecture that t_ε(K) and T_ε(K) agree on the maximal-thickness conformation for all ε ("seems to be a conjecture too hard to prove at this point").

## References worth following
- [2] R. A. Litherland, J. Simon, O. Durumeric, R. Rawdon, Thickness of knots, Topology Appl. 91 (1999) 233–244 (cited as preprint).
- [4] R. Kusner, J. M. Sullivan, On distortion and thickness of knots, in *Topology and Geometry in Polymer Science* (1998).
- [6] S. Ferry, When ε-boundaries are manifolds, Fund. Math. 90 (1976) 199–210.
- [7] G. Buck, Applications of the projection energy for knots, preprint (later Nature 395 (1998) / Four-thirds power law).
- [8] Y. Diao, C. Ernst, E. J. Janse van Rensburg, In search of a good polygonal knot energy function, J. Knot Theory Ramifications 6 (1997) 633–657.

## Extraction notes
- All 18 pages viewed and verified against page images.
- ⚠ Table 1 (p. 17) prints `0·305` for N = 128, ε = 0.5 (likely typo for `0.0305`).
- ⚠ On p. 17, text gives `0.0248` for Fig. 8 at ε ≥ 0.53, whereas Fig. 8 caption gives `0.0234`.
- No figures rendered (no renderer available in sandbox).
