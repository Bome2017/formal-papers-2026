# Improved Regret Bounds for Structured Online Learning of Quantum States (`arXiv:2608.05740`)

## Source & Attribution

- **Title**: *Improved regret bounds for structured online learning of quantum states*
- **Author(s)**: Akshay Bansal, Jiahui Liu
- **Copyright**: Copyright © 2026 Akshay Bansal, Jiahui Liu (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2608.05740 (`arXiv:2608.05740`)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes all mathematical definitions, algorithms, lemmas, propositions, theorems, corollaries, and complexity/lower-bound observations of Akshay Bansal and Jiahui Liu, *Improved regret bounds for structured online learning of quantum states* (`arXiv:2608.05740`), unconditionally under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

All declarations live inside `namespace Papers.arxiv_2608_05740` and build directly on canonical carriers and theorems from `Mathlib`, `TauCeti`, and `CslibFrontier`:

- Quantum states (`Cslib.Quantum.IsDensityMatrix`), POVM readouts (`Cslib.Quantum.POVM`, `Cslib.Quantum.POVM.densityProb`), von Neumann entropy (`Cslib.Quantum.vonNeumannEntropy`), quantum relative entropy (`Cslib.Quantum.relativeEntropy`), quantum Pinsker's inequality (`Cslib.Quantum.traceNorm_sub_sq_div_two_le_relativeEntropy`), and trace-distance bounds (`Cslib.Quantum.POVM.abs_sum_densityProb_sub_le_traceDistance`).
- Metric projection onto complete convex sets (`Cslib.metricProjection`, `Cslib.metricProjection_eq_iff`, `Cslib.norm_metricProjection_sub_le`), Projected Online Gradient Descent (`Cslib.MachineLearning.OnlineLearning.OCO.ogd`, `ogd_two_mul_inner_le`, `ogd_regret_le_fixed`), Follow-the-Regularized-Leader (`Cslib.MachineLearning.OnlineLearning.OCO.IsFTRL`, `ftrl_regret_eq`, `IsFTRL.add_sum_le`), and online linear optimization lower bounds (`Cslib.MachineLearning.OnlineLearning.OCO.exists_oco_regret_ge`).

## Modules & Main Results

| Module | Source section / label | Key Lean declarations |
| :--- | :--- | :--- |
| `Papers/arxiv_2608_05740/Defs.lean` | §2–§4 (`D(X)`, effects, sub-POVMs, Frobenius geometry, `Π_{D(X)}`) | `densityMatrixSet`, `IsEffect`, `IsSubPOVM`, `FrobMatrix`, `stateProj`, `frobenius_norm_sub_le_sqrt_two`, `frobenius_norm_sub_le_two`, `IsSubderiv` |
| `Papers/arxiv_2608_05740/FrobeniusProjection.lean` | §4.1 (Claim 4.1, Lemma 4.2), Observation 2.2, Appendix B | `waterFillingThreshold`, `simplexProj_eq_max_sub`, `stateProj_eq_spectral_simplexProj`, `claim_frobeniusProjection_false`, `stateProj_commute`, `opSupport_posPart_eq_stateProj_iff`, `ogd_update_complexity_isBigO` |
| `Papers/arxiv_2608_05740/OGDRegret.lean` | Algorithm 1, §4.2 (Proposition 4.3, Claim 4.4, Theorem 4.5), §2 (Theorem 2.1), §5 Discussion lower bound | `opNorm_fderiv_le_of_lipschitzOn`, `opNorm_subgradient_le_of_lipschitzOn`, `quantumOGD`, `causalOGD`, `ogd_one_step_bound`, `pgd_regret_bound`, `pgd_regret_bound_diam_two`, `exists_pgd_regret_bound`, `pgd_regret_sInf_bound`, `single_qubit_ogd_regret_lower_bound` |
| `Papers/arxiv_2608_05740/StructuredCorollaries.lean` | §2 (Corollary 2.3 & Corollary 2.4: low-rank & sparse effects) + unconditional causal quantum RFTL `O(L √(n T))` bound | `frobenius_norm_le_sqrt_rank`, `frobenius_norm_le_sqrt_of_isEntrySparse`, `negEntropy_strongConvex_traceNorm`, `causalQuantumRFTL`, `exists_quantumRFTL_regret_le`, `corollary_low_rank_regret`, `corollary_sparse_regret`, `corollary_diag_sparse_regret` |
| `Papers/arxiv_2608_05740/MultiOutcomeFTL.lean` | §2 (Proposition 2.5) & Appendix A (Lemma A.1, unnumbered Proposition) | `lemma_lossesWithAdaptiveDecision_literal_false`, `be_the_leader_le`, `btlAvg`, `ftlAvg`, `norm_outcomeProbVec_le_one`, `ftl_sq_l2_regret_le`, `multiOutcome_ftl_regret_le`, `multiOutcome_ftl_regret_sInf_le`, `multiOutcome_ftl_regret_isBigO_log` |
| `Papers/arxiv_2608_05740/Witnesses.lean` | Non-degenerate joint-hypothesis witnesses | `witness_pgd_regret_two_qubit`, `witness_corollaries_two_qubit`, `witness_multiOutcome_ftl_three_outcome`, `witness_lemma_quadOverSimplex` |

## Formalization Notes

During formalization of `arXiv:2608.05740`, two intermediate lemma statements in `main.tex` were found to require minor statement refinements, while all main theorems, corollaries, and regret bounds hold unconditionally as proved in this package:

1. **Support equality in Claim 4.1 (`main.tex:281-288`, `arXiv:2608.05740`)**:
   The literal claim asserts $\operatorname{supp}(P_+) = \operatorname{supp}(\Pi_{\mathrm{D}(\mathcal{X})}(P))$ for every $P \in \mathrm{Herm}(\mathcal{X})$. In general, the water-filling formula $\Pi_{\mathrm{D}(\mathcal{X})}(P) = \sum_i \max(\lambda_i - \mu, 0) |\psi_i\rangle\langle\psi_i|$ can strictly shrink the support when $\operatorname{tr}(P_+) > 1$ (so $\mu > 0$) and strictly expand the support when $\operatorname{tr}(P_+) < 1$ (so $\mu < 0$). Both directions are witnessed on a single qubit (`Fin 2`) under standard Lean axioms in `Papers.arxiv_2608_05740.counterexample_frobeniusProjection_shrink` ($P = \operatorname{diag}(3, 1)$, where $\Pi_{\mathrm{D}}(P) = \operatorname{diag}(1, 0)$) and `Papers.arxiv_2608_05740.counterexample_frobeniusProjection_expand` ($P = \operatorname{diag}(1/2, 0)$, where $\Pi_{\mathrm{D}}(P) = \operatorname{diag}(3/4, 1/4)$), summarized in `Papers.arxiv_2608_05740.claim_frobeniusProjection_false`.
   - **Sharp repair & downstream validity**: The structural property needed for Lemma 4.2 is that $\Pi_{\mathrm{D}(\mathcal{X})}(P)$ commutes with $P$ (`Papers.arxiv_2608_05740.stateProj_commute`). Moreover, $\operatorname{supp}(\Pi_{\mathrm{D}}(P)) \subseteq \operatorname{supp}(P_+)$ whenever $\mu \ge 0$ (`supportLE_stateProj_posPart_of_threshold_nonneg`), $\operatorname{supp}(P_+) \subseteq \operatorname{supp}(\Pi_{\mathrm{D}}(P))$ whenever $\mu \le 0$ (`supportLE_posPart_stateProj_of_threshold_nonpos`), and exact support equality holds if and only if $\forall i,\; (\lambda_i > 0 \leftrightarrow \lambda_i > \mu)$ (`opSupport_posPart_eq_stateProj_iff`). Lemma 4.2 (`stateProj_eq_spectral_simplexProj`) is proved directly from the Hilbert–Schmidt variational inequality for any Hermitian operator (including repeated eigenvalues), without invoking the literal support equality.

2. **Index shift in Lemma A.1 (`main.tex:557-568`, `arXiv:2608.05740`) and round-1 initialization (`main.tex:550`)**:
   - The literal statement of Lemma A.1 sets $y_t = \arg\min_x \sum_{i=1}^{t-1} \ell_i(x)$ (excluding round $t$) and states $\sum_{t=1}^T \ell_t(y_t) \le \sum_{t=1}^T \ell_t(x_T)$. With the upper limit $t - 1$, this inequality fails on the 1D quadratic sequence $b = (0, 1, 0)$ at $T = 3$ (both for $x_T = y_3 = 1/2$ and for $x_T = \arg\min_x \sum_{i=1}^3 \ell_i(x) = 1/3$), as proved in `Papers.arxiv_2608_05740.lemma_lossesWithAdaptiveDecision_literal_false`. The subsequent derivation in `main.tex:597-624` (and the cited Lemma 1.2 of Orabona) uses the standard Be-the-Leader indexing $y_t = \arg\min_x \sum_{i=1}^t \ell_i(x)$ (including round $t$), which is proved in `Papers.arxiv_2608_05740.be_the_leader_le` and yields the exact squared-$L_2$ bound `ftl_sq_l2_regret_le` and `multiOutcome_ftl_regret_le`.
   - In Appendix A (`main.tex:550`), the round-1 prediction $x_1$ is described as arbitrary, while `main.tex:599` uses $\|x_t\|_2 \le B$. As proved in `Papers.arxiv_2608_05740.ftl_sq_l2_regret_le_arbitrary_init`, arbitrary $x_1$ contributes an additive term $\|x_1 - b_1\|_2^2$ (which can equal $K$ if $x_1 = (1, \dots, 1) \in [0, 1]^K$, see `counterexample_arbitrary_init_depends_on_K`). Choosing any norm-bounded initialization with $\|x_1\|_2 \le 1$ (such as $x_1 = 0$ or any point in the probability simplex $\Delta_K$) gives the dimension- and outcome-independent bound $R_T \le 8(1 + \log T)$ (`multiOutcome_ftl_regret_le`).

3. **Clarified conventions**:
   - In Corollary 2.4 (`main.tex:174-179`), $\kappa$-sparsity is formalized as entrywise $\kappa$-sparsity (`IsEntrySparse`: at most $\kappa$ nonzero matrix entries), together with the strictly weaker basis-support condition `IsDiagSparse` (at most $\kappa$ nonzero diagonal entries, implying $\operatorname{rank}(E) \le \kappa$ for PSD effects), both of which imply $\|E\|_F \le \sqrt{\kappa}$ and yield the $\mathcal{O}(L \sqrt{\min\{\kappa, n\} T})$ bound.
   - To prove the $\min\{r, n\}$ and $\min\{\kappa, n\}$ bounds in Corollary 2.3 and Corollary 2.4 unconditionally without external axioms, `StructuredCorollaries.lean` includes a complete self-contained proof of the $\mathcal{O}(L \sqrt{n T})$ quantum von Neumann RFTL regret bound (`exists_quantumRFTL_regret_le`) via $1$-strong convexity of negative von Neumann entropy in trace norm (`negEntropy_strongConvex_traceNorm`).
