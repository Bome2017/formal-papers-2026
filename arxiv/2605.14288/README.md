# How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves

Formalization in Lean 4 of Angelica Babei, Ujjawal Shah, and Malick Kebe, *How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves* (`arXiv:2605.14288`, 2026), proved completely under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`) with zero additional axioms and zero `sorry`s.

## Source & Attribution

- **Title**: *How Twist Class Redundancy Drives the Prediction of Traces of Frobenius of Elliptic Curves*
- **Author(s)**: Angelica Babei, Ujjawal Shah, Malick Kebe
- **Copyright**: Copyright © 2026 Angelica Babei, Ujjawal Shah, Malick Kebe (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.14288 (`arXiv:2605.14288`); arXiv math.NT (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all mathematical definitions, constructions, algebraic and information-theoretic properties, algorithms, worked examples, and empirical table consistency identities in `twists.tex` (`arXiv:2605.14288`):

1. **Elliptic Curves, Quadratic Twists, Isogenies, and Twist Hashes** (`Papers/arxiv_2605_14288/EllipticTwists.lean`):
   - Rational short Weierstrass models $y^2 = x^3 + A x + B$, integer conductor norms $N(E)$, good reduction and cofiniteness of bad-reduction places, local Euler factors $(1 - a_p(E) p^{-s} + p^{1 - 2s})^{-1}$, and Frobenius traces $a_p(E) = p + 1 - |E(\mathbb{F}_p)|$ with the Hasse bound $a_p(E)^2 \le 4p$.
   - Pointed rational isogeny equivalence (`IsIsogenous`), $L$-function and Frobenius trace invariance across isogeny classes, and an explicit degree-$2$ rational isogeny witness between curves with distinct $j$-invariants that remain non-isomorphic over $\mathbb{C}$ (Section 3 Remark).
   - Quadratic twists $E^{(d)}$ over $\mathbb{Q}$, $j$-invariance, short Weierstrass rescaling $y^2 = x^3 + A d^2 x + B d^3$, splitting over quadratic extensions, the Legendre-symbol trace formula $a_p(E^{(d)}) = (d/p)\,a_p(E)$ at odd good-reduction primes $p \nmid d$, cofiniteness of primes where $|a_p(E^{(d)})| \ne |a_p(E)|$, and invariance of the Booker–Sijsling–Sutherland–Voight–Yasaki twist hash modulo $P = 2^{61} - 1$ with base-$P$ digits of $\pi$.
2. **External Clustering Metrics & Tuple-Projection Monotonicity** (`Papers/arxiv_2605_14288/ClusteringMetrics.lean`):
   - Contingency tables, row and column marginals, and the Hubert–Arabie Adjusted Rand Index (ARI) with symmetry, denominator positivity characterization, upper bound $\mathrm{ARI} \le 1$, and self-agreement $\mathrm{ARI}(C, C) = 1$.
   - Vanishing of ARI on fully atomized singleton partitions ($\mathrm{ARI} = 0$ when every class has size $\le 1$) and restriction to the multi-instance subset of classes of size $\ge 2$ (Section 3.2).
   - Empirical Shannon entropy $H(C)$, conditional entropy $H(C \mid K)$, Rosenberg–Hirschberg homogeneity $h$, completeness $c$, and V-measure $V$, including unit-interval bounds, refinement characterizations, and monotone growth of homogeneity under extending $k$-feature tuples.
3. **Comparison Metrics, Matthews Correlation Coefficient, and Empirical Tables** (`Papers/arxiv_2605_14288/PerformanceMetrics.lean`):
   - Finite-sample MAE, RMSE (with Cauchy–Schwarz bound $\mathrm{MAE} \le \mathrm{RMSE}$), pairwise disagreement rate (pseudometric triangle inequality), and the four-cell agreement/disagreement contingency decomposition.
   - Binary Matthews correlation coefficient ($\mathrm{MCC} \in [-1, 1]$, $+1$/$-1$/$0$ characterizations, sign/swap symmetries) and Gorodkin's multiclass MCC ($\mathrm{MCC} \in [-1, 1]$, diagonal optimality, and exact reduction to binary MCC for $K = 2$).
   - Exact rational verification of the 25-prime twist-hash and $k = 8$ proxy MCC comparisons, unique strict MAE optimality of $k = 8$ across $k \in [7, 16]$, and all 25-prime four-cell contingency counts.
4. **Sign-Matching Classifiers, Exact Trace Recovery, and `ECQ7` Deduplication** (`Papers/arxiv_2605_14288/SignMatchingAlgorithm.lean`):
   - Sign vectors $\mathrm{sgn}(E)$, punctured sign vectors $\mathrm{sgn}(E, p)$, relative sign patterns $\mathrm{sgn}(E_1, E_2)$, and target sign relations $\mathrm{sgn}_p(E_1, E_2)$.
   - Keyed sign-matching classifiers (`Algorithm 1` via `twistHash` and `Algorithm 2` via $k$-largest-prime magnitude tuples), worked Section 3.1 examples at $p = 5$, exact deterministic trace recovery theorems (`deterministicSignMatchingPredict_eq_some_of_consistent`), and intended-domain instantiation on `11.a2`.
   - Quadratic-twist parity invariance $a_p(E^{(d)}) \equiv a_p(E) \pmod 2$ (Section 4.1) and conductor-ordered twist-hash deduplication (`dedupByTwistHash`) yielding unique minimal-conductor representatives per twist hash (Section 4.2).
