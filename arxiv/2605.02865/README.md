# Uncountably Many Conditionally Inaccessible Decisions Exist in Every Finite Probability Space

Formalization in Lean 4 of Zalán Gyenis, Miklós Rédei, and Leszek Wroński,
*Uncountably many conditionally inaccessible decisions exist in every finite probability space*
(`arXiv:2605.02865`), proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Formalization Notes

### 1. Converse of Theorem 4.4(2) and Corollary 4.5 for Arbitrary Utility Differences

- **Source location**: `main.tex`, Theorem 4.4 (lines 463–466 and proof lines 522–523) and Corollary 4.5 (lines 529–531 and proof lines 536–537) in `arXiv:2605.02865`.
- **Note**: In Theorem 4.4(2), after ordering $\mathcal{Q} = \{q^{(1)}, \dots, q^{(L)}\}$ so that $\mathbb{E}_{q^{(1)}}[g_\eta] < \cdots < \mathbb{E}_{q^{(L)}}[g_\eta]$ and setting $K_\ell = \sum_{j=1}^\ell m(q^{(j)})$, the text states that the set of degrees $\deg(d)$ realized by *some* $d$ with $\mathbb{E}_{p^*}[d] > 0$ is precisely $\{0, K_1, \dots, K_L\}$ (reasoning in the proof that *"any $d$ induces an ordering of $\mathcal{Q}$ and can only select unions of initial segments, counted with multiplicity"*), and Corollary 4.5 deduces that all degrees $\{0, 1, \dots, \mathrm{Bell}(n) - 2\}$ are achievable only if $m(q) = 1$ for all $q \in \mathcal{Q}$. While every $K_\ell$ is indeed realized by thresholding $d = g_\eta - c$ and no other degrees are realized by threshold functions of the form $d = g_\eta - c$, a general utility difference $d \colon X \to \mathbb{R}$ induces its *own* ordering of $\mathcal{Q}$ rather than the ordering induced by $g_\eta$. Consequently, $\deg(d)$ can be any subset sum $\sum_{q \in S} m(q)$ ($S = \{q \in \mathcal{Q} : \mathbb{E}_q[d] \le 0\}$) realizable by a separating hyperplane, not merely an initial-segment sum $K_\ell$ of the $g_\eta$-ordering.
- **Counterexample (`Papers/arxiv-2605.02865/Degrees.lean`)**: `Papers.arxiv_2605_02865.counterexample_degrees_arbitrary_d` constructs an explicit instance on $X = \mathrm{Fin}\,6$ with uniform strictly positive prior $p(i) = 1/6$ (`cePrior`) and strictly positive target $p^* = \frac{1}{100}(1, 39, 2, 38, 3, 17)$ (`ceTarget`), for which $r = p^*/p$ is injective. The two distinct partitions $\Pi_A = \{\{0,1\}, \{2,3\}, \{4,5\}\}$ (`cePartA`) and $\Pi_B = \{\{0,1,2,3\}, \{4,5\}\}$ (`cePartB`) produce the same posterior $q_* = \frac{1}{100}(20, 20, 20, 20, 10, 10)$ with multiplicity $m(q_*) \ge 2$ (`two_le_posteriorMultiplicity_cePosterior`), while $\Pi_{\text{uniq}} = \{\{1\}, \{3\}, \{5\}, \{4\}, \{0,2\}\}$ (`cePartUniq`) produces a distinct posterior $q_{\text{uniq}}$ of multiplicity $1$ (`posteriorMultiplicity_cePartUniq_eq_one`). Explicit utility differences `ceDecisionOne` and `ceDecisionTwo` satisfy $\mathbb{E}_{p^*}[d] > 0$ and realize both $\deg(\text{ceDecisionOne}) = 1$ and $\deg(\text{ceDecisionTwo}) = 2$, and the theorem proves that for any enumeration $q$ of $\mathcal{Q}$, placing $q_*$ first ($q(0) = q_*$) excludes $\deg(\text{ceDecisionOne}) = 1$ from the initial-segment sums $\{K_\ell : \ell \le L\}$, while placing $q_{\text{uniq}}$ first and $q_*$ second ($q(0) = q_{\text{uniq}},\, q(1) = q_*$) excludes $\deg(\text{ceDecisionTwo}) = 2$ from $\{K_\ell : \ell \le L\}$.
- **Amended formalization (`Papers/arxiv-2605.02865/Degrees.lean`)**:
  - `Papers.arxiv_2605_02865.degrees_threshold_characterization` proves that $\{0, K_1, \dots, K_L\}$ is the exact set of degrees realized by threshold decisions $d = g_\eta - c$ with $\mathbb{E}_{p^*}[d] > 0$.
  - `Papers.arxiv_2605_02865.inaccessibilityDegree_eq_sum_posteriorMultiplicity` proves that for every $d \colon X \to \mathbb{R}$, $\deg(d) = \sum_{q \in \mathcal{Q},\, \mathbb{E}_q[d] \le 0} m(q)$.
  - `Papers.arxiv_2605_02865.full_degrees_of_injective_posterior` and `Papers.arxiv_2605_02865.full_threshold_degrees_iff_injective_posterior` prove that injectivity of $\Pi \mapsto q_\Pi$ on $\mathfrak{P}$ implies full achievability of $\{0, 1, \dots, \mathrm{Bell}(|X|) - 2\}$ and is equivalent to full achievability by threshold decisions $d = g_\eta - c$.

## Source & Attribution

- **Title**: *Uncountably many conditionally inaccessible decisions exist in every finite probability space*
- **Author(s)**: Zalán Gyenis, Miklós Rédei, Leszek Wroński
- **Copyright**: Copyright © 2026 Zalán Gyenis, Miklós Rédei, Leszek Wroński (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.02865 (`arXiv:2605.02865`); arXiv math.ST (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope & Overview

This formalization covers all definitions, lemmas, theorems, corollaries, and proofs of `arXiv:2605.02865` on finite state spaces $X$ with $|X| \ge 3$ and strictly positive priors $p$:

- **Section 2 & Appendix (Conditional $p$-Inaccessibility and Prior Expectation)**:
  - Jeffrey conditioning $q_\Pi$ along proper non-trivial partitions $\Pi \in \mathfrak{P}$ (`jeffreyPosterior`, `properPartitions`, `card_properPartitions`).
  - Decision contexts, conditional $p$-inaccessibility, and strong conditional $p$-inaccessibility (`IsNonTrivialDecisionContext`, `IsCondInaccessible`, `IsStronglyCondInaccessible`).
  - Theorem 2.4 (`expectedUtility_prior_lt_zero`): whenever $\mathbb{E}_{p^*}[f_1 - f_2] > 0$ is conditionally $p$-inaccessible on a finite space with $|X| \ge 3$ and strictly positive prior $p$, the unconditioned prior expectation satisfies $\mathbb{E}_p[f_1 - f_2] < 0$, proved via the adjacent-pair partition decomposition (`exists_pos_weights_sub_eq_sum_adjacent`) for strictly positive $p^*$ and the convex mixture $\frac{1}{2}p^* + \frac{1}{2}p$ in the general case.
- **Section 3 (Bayes Blind Spot and Continuum Abundance)**:
  - Characterization of fixed points $q_\Pi = p^*$ via block constancy of $r = p^*/p$ (`jeffreyPosterior_eq_iff_constOnParts`) and characterization of the Bayes $p$-blind spot via injectivity of $r$ (`inBayesBlindSpot_iff_injective`).
  - Symmetric Kullback–Leibler divergence decomposition and strict inequality $\mathbb{E}_{q_\Pi}[g] < \mathbb{E}_{p^*}[g]$ for $g = \log(p^*/p)$ (`expectedUtility_sub_jeffreyPosterior_eq`, `expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt`).
  - Theorem 3.2 (`main_theorem_one`): equivalence between existence of conditionally $p$-inaccessible (and conditionally strongly $p$-inaccessible) decisions and $p^*$ lying in the Bayes $p$-blind spot, proved for arbitrary probability measures $p^*$ (including boundary measures with $p^*(i_0) = 0$).
  - Continuum cardinality (`cardinal_stronglyCondInaccessible_eq_continuum`, `exists_uncountable_blindSpot_and_decisions`) showing that for every strictly positive prior $p$ on $|X| \ge 3$, there exist continuum-many blind-spot targets $p^*$ and, for each such $p^*$, continuum-many conditionally strongly $p$-inaccessible decisions (settling Conjecture 7.3 of Rédei–Jing 2026).
- **Section 4 (Degree of Conditional $p$-Inaccessibility)**:
  - Existence of a posterior-separating utility function (`exists_separating_utility`) and Theorem 4.4 (`degrees_threshold_characterization`): for small perturbations $g_\eta = g + \eta u$ ($p, p^* > 0$, $r$ injective), threshold functions $d = g_\eta - c$ with $\mathbb{E}_{p^*}[d] > 0$ realize precisely the cumulative posterior multiplicities $\{0, K_1, \dots, K_L\}$.
  - Corollary 4.5 (`full_degrees_of_injective_posterior`, `full_threshold_degrees_iff_injective_posterior`): all degrees $\{0, 1, \dots, \mathrm{Bell}(|X|) - 2\}$ are realized by threshold decisions if and only if $\Pi \mapsto q_\Pi$ is injective on $\mathfrak{P}$ (settling Conjecture 7.2 of Rédei–Jing 2026).
  - See `## Formalization Notes` for a statement note regarding the ordered cumulative-sum converse in Theorem 4.4 / Corollary 4.5 for arbitrary (non-threshold) decisions $d$, together with a verified counterexample on `Fin 6` (`counterexample_degrees_arbitrary_d`).

## Module Map

| Source Section / Item | Lean Module | Key Declarations |
|:--- |:--- |:--- |
| Section 2 (`Defs. 2.1–2.3`), `Defs. 3.1, 4.1–4.3` | `Papers/arxiv-2605.02865/Defs.lean` | `properPartitions`, `card_properPartitions`, `expectedUtility`, `jeffreyPosterior`, `IsNonTrivialDecisionContext`, `IsCondInaccessible`, `IsStronglyCondInaccessible`, `InBayesBlindSpot`, `inaccessibilityDegree`, `AchievableDegrees`, `posteriorSet`, `posteriorMultiplicity` |
| Section 3 (`Lem. 3.3`, `Lem. 3.4`, `Thm. 3.2`, `Conj. 7.3`) | `Papers/arxiv-2605.02865/Existence.lean` | `jeffreyPosterior_eq_iff_constOnParts`, `inBayesBlindSpot_iff_injective`, `expectedUtility_jeffreyPosterior_logLikelihoodRatio_lt`, `main_theorem_one`, `cardinal_stronglyCondInaccessible_eq_continuum`, `exists_uncountable_blindSpot_and_decisions` |
| Section 4 (`Thm. 4.4`, `Cor. 4.5`, `Conj. 7.2`) | `Papers/arxiv-2605.02865/Degrees.lean` | `exists_separating_utility`, `inaccessibilityDegree_eq_sum_posteriorMultiplicity`, `degrees_threshold_characterization`, `full_degrees_of_injective_posterior`, `full_threshold_degrees_iff_injective_posterior`, `counterexample_degrees_arbitrary_d` |
| Section 2 (`Thm. 2.4`) & Appendix (`Lem. seged`) | `Papers/arxiv-2605.02865/PriorExpectation.lean` | `adjacentPairPartition`, `prefixMassDiff_pos`, `exists_pos_weights_sub_eq_sum_adjacent`, `expectedUtility_prior_lt_zero_of_pos`, `expectedUtility_prior_lt_zero` |
| Top-level export | `Papers/arxiv-2605.02865.lean` | Re-exports all four modules |
