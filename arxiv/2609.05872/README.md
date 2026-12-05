# Formalization of *An Algebraic Proof of Gauge-Fixing Independence* (`arXiv:2609.05872`)

## Formalization Notes

This section documents mathematical discrepancies and missing side-conditions identified during the
formalization of Jiuhe Liu, *"An Algebraic Proof of Gauge-Fixing Independence"*
(`arXiv:2609.05872v1`, `Algebraic_Proof_of_Gauge_Fixing_Independence.tex`) under standard Lean
axioms.

---

### Erratum 1: Definitions 3.1--3.2 (`G^k` truncation quotient vs. inverse-limit ring `R`)

- **Source location**: Section 3, Definitions 3.1--3.2, lines 184--213:
  > Definition 3.1 defines
  > $$G^k = h^k A[h^{-1}, X^1, \dots, X^{n+m}] \otimes \bigwedge^* A\{c, \bar{c}\} / \{\text{monomials of degree} > k\}$$
  > with $\deg h = 2, \deg X^i = 1, \deg c^a = \deg \bar{c}_b = 0$, and Definition 3.2 defines
  > $R := \varprojlim G^k$ via "sending every monomial of degree $k + 1$ to zero", asserting that
  > $R$ represents $A[h^{-1}][[h, X^1, \dots, X^{n+m}]] \otimes \bigwedge^* A\{c, \bar{c}\}$.
- **Discrepancy**: In $h^k A[h^{-1}, X^1, \dots, X^{n+m}]$, the exponent $\alpha \in \mathbb{Z}$ of
  $h^\alpha$ is already unrestricted because $h^{-1}$ is adjoined inside the brackets, so the naive
  factor $h^k$ does not depend on $k$: $h^k A[h^{-1}, X] = A[h, h^{-1}, X]$ for every $k \in
  \mathbb{Z}$. Moreover, $h^{-1}$ has total degree $-2$, so if $G^k$ kills only monomials of total
  degree $> k$, then $h^{-1}$ survives in $G^{-2}$ (`-2 <= -2`), whereas in the intended $h$-adic /
  degree-completed truncation `TruncationModule` ($A[h, h^{-1}, X] / (F_{k+1} \text{ or } \alpha
  \text{-cutoff})$) and in $h^k A[[h, X]]$, $h^{-1}$ enters at $k = -1$, not $k = -2$. Similarly,
  killing only monomials of degree *equal* to $k + 1$ is not well-defined unless degrees $> k + 1$
  are already zero in $G^{k+1}$ (total-degree upper cutoff $> k$).
- **Formal counterexample / discrepancy witness (proved under standard Lean axioms)**:
  - `Papers.arxiv_2609_05872.hInv_mem_truncationModule_neg_one_not_mem_neg_two`
    (`Papers/arxiv_2609_05872/FiltrationAndExp.lean`): proves over any nontrivial commutative ring
    $A$ that $h^{-1}$ belongs to the $k = -1$ generator span (`TruncationModule A n m (-1)`) while
    failing to lie in the $k = -2$ generator span (`TruncationModule A n m (-2)`), whereas its
    bosonic degree is $-2 \le -2$ (`DegreeTruncationModule`).
- **Repaired formalization**:
  - `FormalBRSTSeries A n m` (`Papers/arxiv_2609_05872/CompletedSuperRing.lean`) constructs $R$
    directly as the degree-completed supercommutative algebra in which every element has only
    finitely many nonzero coefficients of bosonic degree $2\alpha + |\beta| \le d$ for each
    $d \in \mathbb{Z}$, matching $A[h^{-1}][[h, X^1, \dots, X^{n+m}]] \otimes \bigwedge^* A\{c,
    \bar{c}\}$.
  - `FiltrationAndExp.lean` constructs both `DegreeTruncationModule` (total-degree cutoff $> k$)
    and `TruncationModule`, together with their inverse-system equivalences to `FormalBRSTSeries`.

---

### Erratum 2: Proposition 3.6 (missing even-parity hypothesis in $\partial_i(\exp(\theta)) = \partial_i(\theta)\exp(\theta)$)

- **Source location**: Section 3, Proposition 3.6, lines 231--237:
  > *"For any $\alpha, \beta \in R, \theta \in F_1$, $\partial_i(\exp(\theta)) =
  > \partial_i(\theta)\exp(\theta)$."*
- **Discrepancy**: The formal exponential $\exp(\theta) = \sum_{r=0}^\infty \frac{1}{r!} \theta^r$
  satisfies $\partial_i(\exp(\theta)) = \partial_i(\theta)\exp(\theta)$ when $\theta \in F_1 \cap
  R_0$ is **even** (which holds for every exponent $\frac{i}{h} S_{\mathrm{int}}$ used in the
  paper), because $\partial_i$ is an even derivation and $\theta$ commutes with $\partial_i(\theta)$
  when $\theta \in R_0$. For general $\theta \in F_1$ with a nonzero **odd** component, two odd
  series anticommute rather than commute, so $\partial_i(\theta^2) = \partial_i(\theta)\theta +
  \theta \partial_i(\theta)$ need not equal $2 \partial_i(\theta)\theta$.
- **Formal counterexample (proved under standard Lean axioms)**:
  - `Papers.arxiv_2609_05872.not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one`
    (`Papers/arxiv_2609_05872/FormalCalculus.lean`): constructs the explicit counterexample
    $\theta = X^0 c^0 + X^1 c^1 \in F_1$ in `FormalBRSTSeries ℂ 1 2` ($n = 1, m = 2$), proving
    $\partial_0(\exp(\theta)) \ne \exp(\theta)\partial_0(\theta)$.
- **Repaired theorem (proved under standard Lean axioms)**:
  - `Papers.arxiv_2609_05872.partialX_expSeries_of_even`
    (`Papers/arxiv_2609_05872/FormalCalculus.lean`): proves
    `partialX k (expSeries θ) = expSeries θ * partialX k θ` (and equally `partialX k θ * expSeries θ`
    since $\theta \in R_0$ implies $\exp(\theta) \in R_0$) for every $\theta \in F_1 \cap R_0$
    (`hθ : θ ∈ filtrationSubmodule 1`, `heven : θ ∈ paritySubmodule 0`).

---

### Expository Note: Section 6 Display on Line 1220

- **Source location**: Section 6, lines 1220--1222:
  $$\frac{i}{h} S = \frac{i}{h} f + c L \bar{c} = \frac{i}{h}\left(\frac{1}{2} a_2 \tilde{r}^2 + b_r \lambda \tilde{r} + b_\theta \lambda \theta\right) + c \bar{c} b_\theta + \frac{i}{h} S_{\mathrm{int}}.$$
- **Note**: The intermediate shorthand $\frac{i}{h} f + c L \bar{c}$ on line 1220 omits the
  Lagrange-multiplier term $+ \frac{i}{h} \lambda \phi$ (which is restored immediately on lines
  1221--1222 and in the interaction expansion on lines 1246--1249) and writes $c L \bar{c}$ in place
  of $c \bar{c} L$ (which equals $c \bar{c} L$ identically in $R$ because $L = \partial_\theta \phi
  \in R_0$ is even). Our formalization in `PolarFeynmanExample.lean` uses the exact Example 3.9
  definition `iOverHFaddeevPopovAction` ($\frac{i}{h}(f + \lambda \phi) + c \bar{c} L$) and proves
  the 14-vertex identity `polarIntAction_eq` matching lines 1245--1251 term-for-term.

## Source & Attribution

- **Title**: *An Algebraic Proof of Gauge-Fixing Independence*
- **Author(s)**: Jiuhe Liu
- **Copyright**: Copyright © 2026 Jiuhe Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2609.05872 (`arXiv:2609.05872v1`); arXiv math-ph (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and this companion `README.md` (including `## Formalization Notes`) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

---

## Overview

This directory provides a complete, self-contained Lean 4 formalization of all definitions,
propositions, lemmas, theorems, examples, remarks, Feynman-diagram identities, and appendices in
Jiuhe Liu's *"An Algebraic Proof of Gauge-Fixing Independence"* (`arXiv:2609.05872v1`,
`Algebraic_Proof_of_Gauge_Fixing_Independence.tex`).

Every declaration in `Papers.arxiv_2609_05872` is proved unconditionally under standard Lean
axioms, with zero `sorry`s, zero external axioms, and zero vacuous or surrogate hypotheses. Source
discrepancies identified during formalization (along with formal counterexamples and sharp repaired
theorems) are documented above in `## Formalization Notes`.

## Module Architecture

| Module | Scope |
| :--- | :--- |
| `GhostAlgebra.lean` | Grassmann algebra $\bigwedge^* A\{c, \bar{c}\}$, $\mathbb{Z}_2$-grading `ghostParity`, Koszul supercommutativity, bosonic multi-index `BosonIndex` and degree `bosonDeg` |
| `CompletedSuperRing.lean` | Completed BRST series ring $R = \texttt{FormalBRSTSeries}\ A\ n\ m$, Cauchy convolution, Proposition 3.3 (`GradedAlgebra`, `Superalgebra.IsSuperCommutative`) |
| `FiltrationAndExp.lean` | Definitions 3.1--3.2 (`DegreeTruncationModule`, `TruncationModule`, inverse limit equivalences, filtration $F_l$) and Proposition 3.4 (`expSeries`, `expSeries_add`, `expSeries_mul_neg`) |
| `FormalCalculus.lean` | Propositions 3.5--3.6 (`partialX`, `partialX_comm`, `partialX_mul`, `partialX_expSeries_of_even`, odd-parity counterexample), `seriesDeriv`, `LaurentPowerSeries` ($A((h))$) |
| `ContractionCombinatorics.lean` | Perfect-matching bosonic contraction sums `bosonPairingSum`, ghost determinant pairing `ghostWick`, Laplace row/column expansions |
| `WickExpectation.lean` | Definition 3.7 (`wickExpectation`) and Propositions 4.2, 4.3, 4.4 (`wickExpectation_prod_varX_even`, `wickExpectation_ghost_col_expansion`, `wickExpectation_ghost_row_expansion`, `wickExpectation_mul_ofGhost`) |
| `SymmetryIdentities.lean` | Example 3.9 (`faddeevPopovOp`, `iOverHFaddeevPopovAction`, `iOverHFaddeevPopovIntAction`), Definition 4.1 (`IsUnimodularLieStructure`, `IsFormalLieAction`, `IsInvariantSeries`, `IsInvariantDensity`), Propositions 4.6 & 4.8 |
| `GhostContractions.lean` | Odd exterior contractions `ghostContractC`, `ghostContractCBar`, graded involution `seriesInvolute`, lifted contractions `liftContractC`, `liftContractCBar`, `oddDeriv_expSeries` |
| `BRSTDifferentials.lean` | Definition 4.9 (`brstQC`), Remark 4.10 (`brstQC_sq_eq_zero`), Definition 4.15 (`brstQD`), Remark 4.16 (`brstQD_sq_eq_zero`) |
| `BRSTWardIdentities.lean` | Propositions 4.12 (`wickExpectation_brstQC_ofGhost`), 4.14 (`wickExpectation_brstQC_ward`), and 4.18 (`wickExpectation_brstQD_ward`) |
| `SmoothCoefficientAlgebra.lean` | Smooth algebra $C^\infty(I, \mathbb{C})$ (`SmoothComplexOn`), derivation `smoothDeriv`, Example 4.19 (`exists_smooth_wickExpectation_deriv_ne`), Remark 4.20 (`freeExponent`, `wickExpectation_seriesDeriv_freeExponent`) |
| `ActionBRSTLemmas.lean` | Lemmas 5.4, 5.6, 5.8, `brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero`, and Lemma 5.10 (`wickExpectation_exp_brst_sum_lemma`) |
| `VariationalWick.lean` | Jacobi/Laplace derivative of `ghostWick`, Proposition 4.21 (`seriesDeriv_wickExpectation`, `smoothDeriv_wickExpectation`), Remark 4.22 (`seriesDeriv_wickExpectation_covariance`) |
| `AlgebraicMainTheorem.lean` | Jacobi trace formula `deriv_det_eq_mul_trace_nonsing_inv`, Theorem 5.1 (`algebraic_gauge_fixing_independence`, `algebraic_gauge_fixing_independence_normalized`, smooth specializations), Section 7 Appendix (`coordinate_choice_independence`, `coordinate_choice_independence_normalized`) |
| `FormalTaylorJet.lean` | Iterated directional derivatives on $U \subseteq \mathbb{R}^n$, formal Taylor jet homomorphism `formalTaylorAlong` along a smooth moving critical curve $x_0 : I \to U$, chain rule `deriv_taylorTerm_comp_saddle` |
| `SmoothSaddleDeformation.lean` | Block Hessian--constraint invertibility, Theorem 5.12 (`gauge_fixing_independence_fixed_saddle`), Theorem 5.13 (`gauge_fixing_independence_moving_saddle`) |
| `PolarFeynmanExample.lean` | Section 6 $U(1)$ polar coordinates example, 7 propagators, 14-vertex interaction expansion, Figure 2--4 diagram amplitudes, $Q_D$/$Q_C$ diagram splits, cancellation theorem |
| `BerezinAppendix.lean` | Section 8 formal Berezin integral `berezinIntegral`, total-derivative vanishing, Gaussian determinant, 2-point & 4-point correlations, Lie-derivative action identity, unimodular Lie trace cancellation |

---

## TeX-to-Lean Correspondence

| TeX Item (`Algebraic_Proof_of_Gauge_Fixing_Independence.tex`) | Lean Declaration(s) (`Papers.arxiv_2609_05872`) | Module |
| :--- | :--- | :--- |
| Definition 3.1 (lines 184--196): Truncation module $G^k$ | `DegreeTruncationModule`, `TruncationModule`, `hInv_mem_truncationModule_neg_one_not_mem_neg_two` | `FiltrationAndExp.lean` |
| Definition 3.2 (lines 201--213): Inverse limit $R = \varprojlim G^k$ and filtration $F_l$ | `FormalBRSTSeries`, `FormalBRSTSeries.equivDegreeInverseSystem`, `FormalBRSTSeries.equivInverseSystem`, `FormalBRSTSeries.filtrationSubmodule` | `CompletedSuperRing.lean`, `FiltrationAndExp.lean` |
| Proposition 3.3 (lines 219--221): $R$ is a supercommutative ring | `FormalBRSTSeries.instGradedAlgebra`, `FormalBRSTSeries.instIsSuperCommutative`, `FormalBRSTSeries.commute_of_mem_paritySubmodule_zero`, `FormalBRSTSeries.anticommute_of_mem_paritySubmodule_one` | `CompletedSuperRing.lean` |
| Proposition 3.4 (lines 223--225): $\exp(\alpha) \in R$ for $\alpha \in F_1$ | `expSeries`, `expSeries_mem_filtrationSubmodule_zero`, `expSeries_add`, `expSeries_mul_neg` | `FiltrationAndExp.lean` |
| Proposition 3.5 (lines 227--229): $\partial_k = \partial / \partial X^k$ on $R$ | `partialX`, `partialX_comm`, `partialX_mem_filtrationSubmodule` | `FormalCalculus.lean` |
| Proposition 3.6 (lines 231--237): Leibniz rule and $\partial_i(\exp(\theta))$ | `partialX_mul`, `partialX_expSeries`, `partialX_expSeries_of_even`, `not_forall_partialX_expSeries_of_mem_filtrationSubmodule_one` | `FormalCalculus.lean` |
| Definition 3.7 (lines 248--320): Formal Wick expectation $\langle \cdot \rangle_{B, P}$ | `wickTrunc`, `wickExpectation`, `bosonPairingSum`, `ghostWick` | `ContractionCombinatorics.lean`, `WickExpectation.lean` |
| Example 3.9 (lines 332--376): Formal Faddeev--Popov perturbative expansion | `faddeevPopovOp`, `iOverHFaddeevPopovAction`, `iOverHFaddeevPopovIntAction`, `iOverHFaddeevPopovIntAction_mem_filtrationSubmodule_one`, `isUnit_wickExpectation_expSeries_mul` | `SymmetryIdentities.lean` |
| Definition 4.1 (lines 390--398): Unimodular Lie action, invariant functions & densities | `IsFormalPowerSeriesInX`, `IsUnimodularLieStructure`, `IsFormalLieAction`, `IsInvariantSeries`, `IsInvariantDensity` | `SymmetryIdentities.lean` |
| Proposition 4.2 (lines 400--406): Even bosonic Wick recursion | `wickExpectation_prod_varX_even`, `wickExpectation_varX_mul_varX` | `WickExpectation.lean` |
| Proposition 4.3 (lines 413--423): Ghost Wick Laplace expansions | `wickExpectation_ghost_col_expansion`, `wickExpectation_ghost_row_expansion` | `WickExpectation.lean` |
| Proposition 4.4 (lines 428--436): Boson--ghost factorization | `wickExpectation_mul_ofGhost` | `WickExpectation.lean` |
| Proposition 4.6 (lines 449--454): Formal Gaussian integration by parts | `wickExpectation_partialX_ibp` | `SymmetryIdentities.lean` |
| Proposition 4.8 (lines 489--495): Vector-field IBP with invariant density | `wickExpectation_invariantDensity_ibp` | `SymmetryIdentities.lean` |
| Definition 4.9 & Remark 4.10 (lines 519--535): Odd derivation $Q_C$ and $Q_C^2 = 0$ | `brstQC`, `brstQC_mul`, `brstQC_sq_eq_zero` | `BRSTDifferentials.lean` |
| Proposition 4.12 (lines 544--549): Unimodular ghost identity for $Q_C$ | `wickExpectation_brstQC_ofGhost` | `BRSTWardIdentities.lean` |
| Proposition 4.14 (lines 593--605): $Q_C$ Ward identity | `wickExpectation_brstQC_ward` | `BRSTWardIdentities.lean` |
| Definition 4.15 & Remark 4.16 (lines 629--644): Odd derivation $Q_D$ and $Q_D^2 = 0$ | `brstQD`, `brstQD_mul`, `brstQD_sq_eq_zero` | `BRSTDifferentials.lean` |
| Proposition 4.18 (lines 653--658): $Q_D$ Ward identity | `wickExpectation_brstQD_ward` | `BRSTWardIdentities.lean` |
| Example 4.19 & Remark 4.20 (lines 688--713): Smooth parameter family & free-exponent variation | `SmoothComplexOn`, `smoothDeriv`, `exists_smooth_wickExpectation_deriv_ne`, `freeExponent`, `seriesDeriv_freeExponent`, `wickExpectation_seriesDeriv_freeExponent` | `SmoothCoefficientAlgebra.lean` |
| Proposition 4.21 & Remark 4.22 (lines 715--733): Variational formula for $\partial_t \langle \theta \rangle_{B, P}$ and covariance form | `seriesDeriv_wickExpectation`, `smoothDeriv_wickExpectation`, `seriesDeriv_wickExpectation_covariance` | `VariationalWick.lean` |
| Theorem 5.1 (lines 835--863): Purely algebraic gauge-fixing independence | `algebraic_gauge_fixing_independence`, `algebraic_gauge_fixing_independence_normalized`, `smooth_algebraic_gauge_fixing_independence`, `smooth_algebraic_gauge_fixing_independence_normalized` | `AlgebraicMainTheorem.lean` |
| Lemma 5.4 (lines 878--883): Interacting $Q_C$ Ward lemma | `wickExpectation_exp_brstQC_lemma` | `ActionBRSTLemmas.lean` |
| Lemma 5.6 (lines 921--926): Interacting $Q_D$ Ward lemma | `wickExpectation_exp_brstQD_lemma` | `ActionBRSTLemmas.lean` |
| Lemma 5.8 (lines 959--964): Interacting $\partial_k$ Schwinger--Dyson lemma | `wickExpectation_exp_partialX_lemma` | `ActionBRSTLemmas.lean` |
| Lemma 5.10 (lines 991--996): Combined BRST $(Q_C + Q_D)$ Ward lemma | `brstQC_add_brstQD_iOverHFaddeevPopovAction_eq_zero`, `wickExpectation_exp_brst_sum_lemma` | `ActionBRSTLemmas.lean` |
| Theorem 5.12 (lines 1047--1109): Smooth fixed-saddle gauge-fixing independence | `isUnit_fixed_saddle_denominator`, `gauge_fixing_independence_fixed_saddle` | `FormalTaylorJet.lean`, `SmoothSaddleDeformation.lean` |
| Theorem 5.13 (lines 1115--1179): Smooth moving-saddle gauge-fixing independence | `isUnit_moving_saddle_denominator`, `gauge_fixing_independence_moving_saddle` | `FormalTaylorJet.lean`, `SmoothSaddleDeformation.lean` |
| Section 6 (lines 1181--1770, Figures 1--4): $U(1)$ polar example, 7 propagators, 14-vertex action, diagram derivatives & $Q_D$/$Q_C$ splits | `polar_propagator_rr`, `polar_propagator_r_theta`, `polar_propagator_r_lambda`, `polar_propagator_theta_theta`, `polar_propagator_theta_lambda`, `polar_propagator_lambda_lambda`, `polar_propagator_ghost`, `faddeevPopovOp_polarGaugeJet`, `polarIntAction_eq`, `polar_two_vertex_expectation`, `polarConnectedDiagram_eval`, `seriesDeriv_polarConnectedDiagram_const_BP`, `polar_deriv_exp_when_BP_const`, `polar_diagram_QD_identity`, `polar_diagram_QD_split`, `polar_diagram_QC_identity`, `polar_diagram_QC_split`, `polar_const_BP_deriv_eq_zero` | `PolarFeynmanExample.lean` |
| Section 7 Appendix (lines 1772--1791): Independence of the choice of coordinates | `coordinate_choice_independence`, `coordinate_choice_independence_normalized` | `AlgebraicMainTheorem.lean` |
| Section 8 Appendix (lines 1795--1890): Formal Berezin integral identities & unimodular Lie trace cancellation | `berezinIntegral`, `berezinIntegral_ghostContractCBar_eq_zero`, `berezinIntegral_ghostContractC_eq_zero`, `ghostBilExp_eq_sum_pow_div_factorial`, `berezinIntegral_ghostBilExp`, `berezinIntegral_ghostBilExp_two_point_adjugate`, `berezinIntegral_ghostBilExp_two_point`, `berezinIntegral_ghostBilExp_four_point`, `sum_varC_lieDeriv_iOverHFaddeevPopovAction`, `berezin_unimodular_lie_vanishing` | `BerezinAppendix.lean` |
