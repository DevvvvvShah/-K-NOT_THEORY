# Knot enumeration, growth rates, and genericity

Exponential growth rates of prime, alternating, Montesinos, and satellite knots by crossing number $n$, classification theorems underpinning tangle enumeration, and structural results on knot groups. These results bound how many distinct knot types can be realised by lattice polygons of length $n$ in $\mathbb{Z}^3$.

## Growth of prime and alternating knots by crossing number

* **Prime knots grow at least exponentially ([ES87]):**
  * Exact 2-bridge knot counts: $TK_n^* = \tfrac{1}{3}(2^{n-2} + O(2^{n/2}))$ ([ES87] Thm 1); achiral 2-bridge counts $ATK_n \sim \tfrac{1}{3} 2^{(n-2)/2}$ (Thm 5, so $ATK_{2n}/TK_{2n} \to 0$).
  * Alternating Montesinos knots: $MK_n^* \ge \sum_{r=12}^n \sum_{k=3}^{\lfloor r/4 \rfloor} \frac{2^{r-2k-1}}{k 3^k} \binom{r-3k-1}{k-1}$ ([ES87] Thm 8), with a single summand $S_{20k,k} > 1.08 \cdot 2^n n^{-1.5}(1.06)^n$ (so $TK_n/MK_n \to 0$); non-invertible Montesinos knots also grow at least as $B(n-10)/2$ (Cor 11).
* **Exact growth rate of prime alternating links ([ST98]):**
  * Strong-equivalence prime alternating tangle types $a_n \sim \frac{3 c_1}{4\sqrt{\pi}} n^{-5/2} \lambda^{n-3/2}$ ([ST98] Thm 1), and prime unoriented alternating link types satisfy $\frac{a_{n-1}}{8(2n-3)} \le A_n \le \frac{a_{n-1}}{2}$, giving the exact exponential growth rate:
    $$\lim_{n\to\infty} A_n^{1/n} = \lambda = \frac{101+\sqrt{21001}}{40} = 6.1479304437\dots$$
    ([ST98] Thm 2; radius of convergence $r_0 = 1/\lambda = \frac{\sqrt{21001}-101}{270}$).
  * The generating function $w(z) = \sum a_n z^n$ satisfies $w(z) = \alpha(z, q(w(z)))$, where $\alpha(z,\zeta)$ enumerates flype-classes of algebraic templates (Prop 2.1) and $q(z) = C(z)/z$ enumerates basic polyhedral templates via Tutte's rooted $c$-nets; $w$ satisfies an irreducible quintic in $w$ (degree 4 in $z$) with Galois group $S_5$. Prime alternating links are exponentially scarce among all prime $n$-crossing links ([ST98] §7).

## Classification and crossing-number rigidity

* **Tait flyping conjecture ([MT93] Main Theorem, proved):** any orientation-preserving homeomorphism of pairs between reduced, prime, oriented, alternating link diagrams is a composite of flypes. Makes amphicheirality and reversibility decidable by finite flyping ([MT93] Cor 1.1) and justifies the flype-class enumeration in [ST98].
* **Adequate and semi-alternating links ([LT88]):** introduces *adequate* and *semi-alternating* diagrams; proves $c(L) = n$ for $n$-crossing semi-alternating links ([LT88] Thm 7) and reduced Montesinos diagrams (Thm 10), plus $V_{\mathfrak{W}K}(t) \ne 1$ for untwisted Whitehead doubles of adequate knots (Thm 3) and $F_K(a,z) \ne 1$ for Montesinos knots (Thm 11).

## Hyperbolic knots are not generic

* **Conditional obstructions ([Malyutin16]):** the conjecture that hyperbolic knots form 100% of prime knots of $\le n$ crossings (Conj 1) contradicts crossing-number additivity (Conj 2), satellite $\ge$ companion (Conj 3), $\frac{2}{3}$-regularity (Conjs 5–6), weak/strong property PT (Conjs 7–9), and even having $\ge \varepsilon_0 H_n$ non-$\frac{1}{4}$-regular knots (Thm 4). Uses the 16/17-crossing "double figure-eight move" to force $S_{n+17} \ge \varepsilon_0 H_n$, contradicting Welsh's finite exponential upper bound $\limsup p_n^{1/n} < \infty$.
* **Unconditional disproof ([BM19]):** every nontrivial knot diagram has an *insoluble* crossing (Lemma 1), hence every prime knot diagram has *weak property PT* (Cor 1). Therefore $\limsup_{n\to\infty} S_n/P_n > \frac{1}{2\cdot 10^{17}}$ and $\liminf_{n\to\infty} H_n/P_n < 1 - \frac{1}{2\cdot 10^{17}}$ ([BM19] Thm 1); for every nontrivial knot $K$, prime satellites of $K$ satisfy $\limsup S_n(K)/P_n > 10^{-26\operatorname{cr}(K)}$ ($> 10^{-7\operatorname{cr}(K)}$ if $K$ prime; Thm 2).

## Knot group epimorphisms ([SW06])

* Any realizable $\lambda \in G'' \cap Z(\mu)$ is realized by infinitely many distinct prime (and even hyperbolic) knots via $1/q$-surgery on a prime 2-component link $k \cup C$ ([SW06] Thm 2.2, Cor 2.4, Ex 2.6).
* Peripheral-preserving epimorphisms $k_1 \succeq k_2$ form a partial order on knot types ([SW06] Prop 3.2), satisfying $k \succeq \tilde{k}$ for satellites (Prop 3.4) and the descending chain condition on hyperbolic knots (Prop 3.8).
