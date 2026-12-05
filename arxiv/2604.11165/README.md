# Cost-optimal Sequential Testing via Doubly Robust Q-learning (`arXiv:2604.11165v1`)

Lean 4 formalization of the statistical identification theory, doubly robust pseudo-outcome
constructions, stage-wise oracle inequalities, Bellman optimality, and policy regret / margin
convergence rates for **COST-Q** (*Cost-Optimal Sequential Testing via Doubly Robust Q-learning*).

## Formalization Notes

- **Paper**: *Cost-optimal Sequential Testing via Doubly Robust Q-learning*
- **Authors**: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, Tianxi Cai
- **Source version**: `arXiv:2604.11165v1` (`main.tex`)

1. **Explicit `Positivity M` in Proposition 1 (`Identification.lean`)**: In the source paper, Proposition 1 (`thm:ignorable_invariance_all`) is stated under Assumption 1 (`SequentialMAR`) with the implicit convention that the conditioned subpopulations $\{S_1 = j\}$ and $\{S_1 = j, S_2 = j^c\}$ have strictly positive probability. In the formalization, `ignorable_invariance_all` and its component lemmas explicitly take `hPos : Positivity M` (along with measurability of `loss` and the predictive models `m₀`, `m₁`, `m₂`, `m₁₂`) so that `condMeasureStage1 j` and `condMeasurePath j (.acquire j.other)` are well-defined probability measures.
2. **Uniform nuisance propensity positivity in Proposition 2 and Theorems 1–2 (`Identification.lean`, `ContinuationApprox.lean`, `OracleInequalities.lean`)**: To ensure well-defined inverse probability weights and integrability for arbitrary nuisance estimators, `condExp_pseudoOutcomeStage2_sub_ae_eq`, `double_robustness_stage2`, `condExp_pseudoOutcomeStage1_sub_ae_eq`, `double_robustness_stage1` (Proposition 2), and `oracle_inequality_stage2` / `oracle_inequality_stage1` (Theorems 1–2) require a uniform lower bound `0 < c'` with `c' ≤ π` almost surely (together with nuisance measurability and integrability of `Δ`).
3. **Product-$L_2$ rate hypothesis `hprod_l2` in Theorems 1–2 (`OracleInequalities.lean`)**: In Section 3 of the source paper, $r_\pi$ and $r_\Delta$ are defined as marginal $L_2(P)$ norms, which alone do not bound the $L_2(P)$ norm of the product $(\pi - \pi^*)(\Delta - \Delta^*)$ without an additional boundedness or Cauchy–Schwarz condition. In `oracle_inequality_stage2` and `oracle_inequality_stage1`, the nuisance rates `r_π` and `r_Δ` are therefore abstracted via the explicit product-$L_2$ hypothesis `hprod_l2` (`‖|π_nuis - π*| * |Δ_nuis - Δ*|‖_{L₂(P)} ≤ r_π * r_Δ`), yielding the leading constant `L.boundConst / c'`.

## Source & Attribution

- **Title**: *Cost-optimal Sequential Testing via Doubly Robust Q-learning*
- **Author(s)**: Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, Tianxi Cai
- **Copyright**: Copyright © 2026 Doudou Zhou, Yiran Zhang, Dian Jin, Yingye Zheng, Lu Tian, Tianxi Cai (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.11165 (`arXiv:2604.11165v1`); arXiv stat.ML (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` is an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

All mathematical definitions, assumptions, propositions, theorems, corollaries, and the cross-fitted
policy value construction in Sections 2 and 3 of `arXiv:2604.11165v1` are formalized inside
`namespace Papers.arxiv_2604_11165` and proved under standard Lean axioms (`propext`,
`Classical.choice`, `Quot.sound`).

- **Sample space regularity**: Conditional independence under Sequential MAR (`SequentialMAR`) is
  stated on a standard Borel probability space (`[StandardBorelSpace Ω]`) so regular conditional
  probability kernels apply in Mathlib's probability framework.
- **Empirical sections**: The simulation experiments (Section 4) and clinical data application on
  the NCI-EDRN PCA3 trial (Section 5) are empirical evaluations outside the scope of mathematical
  theorem formalization.

## Module Map

- [`Papers/arxiv-2604.11165.lean`](Papers/arxiv_2604_11165/): root export module re-exporting all
  formalized components.
- [`Papers/arxiv-2604.11165/Setup.lean`](Papers/arxiv_2604_11165/Setup.lean): discrete test identifiers (`TestId`), actions
  (`Action`), valid paths (`IsValidPath`), information states (`InfoState`, Table 1), cumulative
  costs (`cumCost`), `SequentialTestingModel` with cost-augmented losses (`err0`, `err1`, `err2`,
  `err12`, Eq. 1), state-wise propensities (`propensityStage0`, `propensityStage2`), Sequential MAR
  (`SequentialMAR`, Assumption 1), and Positivity (`Positivity`, Assumption 2).
- [`Papers/arxiv-2604.11165/BellmanPolicy.lean`](Papers/arxiv_2604_11165/BellmanPolicy.lean): admissible sequential policies
  (`AdmissiblePolicy`), stage-wise contrast functions (`contrastStarStage2`,
  `contrastStarStage1`), Bellman optimal rules (`optRuleStage2`, `optRuleStage0`, `optPolicy`),
  value functions (`valueStage2`, `valueStage0`, `optValueStage2`, `oracleContinuation`), excess-loss
  identities (`valueStage2_sub_optValue_ae_eq`), global Bellman optimality
  (`valueStage0_optPolicy_le`), expected policy value (`policyValue`), and expected regret
  (`expectedRegret`).
- [`Papers/arxiv-2604.11165/Identification.lean`](Papers/arxiv_2604_11165/Identification.lean): conditional-mean invariance
  under Sequential MAR (`ignorable_invariance_all`, Proposition 1), path-specific inverse
  probability weights (`weightStage2`, `weightStage1`, Eqs. 6–7), doubly robust pseudo-outcomes
  (`pseudoOutcomeStage2`, `pseudoOutcomeStage1`), product bias identities
  (`condExp_pseudoOutcomeStage2_sub_ae_eq`, `condExp_pseudoOutcomeStage1_sub_ae_eq`), and double
  robustness (`double_robustness_stage2`, `double_robustness_stage1`, Proposition 2).
- [`Papers/arxiv-2604.11165/ContinuationApprox.lean`](Papers/arxiv_2604_11165/ContinuationApprox.lean): convergence in
  probability (`IsLittleOProb`), generic pseudo-outcome (`genericPseudoOutcome`), feasible
  continuation value (`estimatedContinuation`, Eq. 9), continuation-value $L_2(P)$ approximation
  bound (`approx_error_continuation_value`, Proposition 3), feasible first-stage pseudo-outcome
  (`feasiblePseudoOutcomeStage1`, Eq. 10), and stage-wise $L_2(P)$ conditional bias bounds
  (`l2Norm_condBias_stage2_le`, `l2Norm_condBias_stage1_le`).
- [`Papers/arxiv-2604.11165/OracleInequalities.lean`](Papers/arxiv_2604_11165/OracleInequalities.lean): operator-level
  stable regression learner (`StableStageLearner`, Supplementary S.2), stage-2 and stage-1 doubly
  robust oracle inequalities (`oracle_inequality_stage2`, Theorem 1; `oracle_inequality_stage1`,
  Theorem 2), and cross-fitted empirical policy value estimator (`foldSamplePolicyValue`,
  `crossFittedPolicyValue`, `integral_foldPolicyValue_eq_policyValue`, Remark 4).
- [`Papers/arxiv-2604.11165/PolicyPerformance.lean`](Papers/arxiv_2604_11165/PolicyPerformance.lean): stochastic boundedness
  (`IsBigOProb`), non-asymptotic and $O_{\mathbb{P}}$ expected regret bounds
  (`expected_regret_bound`, `expectedRegret_isBigOProb_of_sum`, Theorem 3), Tsybakov margin
  conditions (`HasTsybakovMarginStage2`, `HasTsybakovMarginStage0`), stage-2 regret and
  misclassification rates (`stage2_excess_regret_le`, `stage2_misclassification_rate`,
  Corollary 1), and stage-0 / polynomial asymptotic convergence rates
  (`stage0_misclassification_rate`, `asymptotic_convergence_rates`, Corollary 2).
- [`Papers/arxiv-2604.11165/NonVacuityWitness.lean`](Papers/arxiv_2604_11165/NonVacuityWitness.lean): concrete finite
  sample-space witness (`witnessModel` on `WitnessΩ`) jointly satisfying `SequentialMAR`,
  `Positivity`, and `StableStageLearner` (`exists_sequentialTestingModel_nonvacuous`).

## Statement Correspondence

| Source Reference (`main.tex`) | Lean Declaration (`Papers.arxiv_2604_11165`) |
|:--- |:--- |
| Table 1 (`tab:info_states`), Eq. 1 (`def:error`) | `TestId`, `Action`, `IsValidPath`, `InfoState`, `stateOfPath`, `cumCost`, `SequentialTestingModel`, `err0`, `err1`, `err2`, `err12` |
| Assumption 1 (`assump:id`, Sequential MAR) | `SequentialMAR` |
| Eqs. 2–5 & Section 2.2 (Bellman value functions, contrasts, optimal policy $\mathbf{d}^*$) | `AdmissiblePolicy`, `contrastStarStage2`, `contrastStarStage1`, `optRuleStage2`, `optRuleStage0`, `optPolicy`, `valueStage2`, `valueStage0`, `optValueStage2`, `valueStage0_optPolicy_le` |
| Proposition 1 (`thm:ignorable_invariance_all`) | `condExp_Y_stage1_ae_eq`, `condExp_Y_path_ae_eq`, `condExp_contrastLabelStage2_stage1_ae_eq`, `condExp_contrastLabelStage2_path_ae_eq`, `condExp_contrastLabelStage1_stage1_ae_eq`, `condExp_Y_fullPath_ae_eq`, `ignorable_invariance_all` |
| Eqs. `eq:po-generic`, `eq:w12`, `eq:w1`, `eq:phi_lj_o`, `eq:Qtilde`, `eq:phi_upq_j0` | `genericPseudoOutcome`, `weightStage2`, `weightStage1`, `pseudoOutcomeStage2`, `estimatedContinuation`, `feasiblePseudoOutcomeStage1` |
| Assumption 2 (`assump:positivity`, Positivity) | `Positivity` |
| Proposition 2 (`prop:dr_property`, Double robustness) | `condExp_pseudoOutcomeStage2_sub_ae_eq`, `double_robustness_stage2`, `condExp_pseudoOutcomeStage1_sub_ae_eq`, `double_robustness_stage1` |
| Theorem 1 (`thm:oracle-stage2`, Stage-2 oracle inequality) | `StableStageLearner`, `oracle_inequality_stage2` |
| Proposition 3 (`prop:upq-error`, Continuation approximation error) | `approx_error_continuation_value` |
| Theorem 2 (`thm:oracle-stage1`, Stage-1 oracle inequality) | `oracle_inequality_stage1` |
| Theorem 3 (`thm:policy_regret`, Expected regret bound) | `expectedRegret`, `expected_regret_bound`, `expectedRegret_isBigOProb_of_sum` |
| Corollary 1 (`thm:margin_rates_single`, Stage-2 margin rates) | `HasTsybakovMarginStage2`, `stage2_excess_regret_le`, `stage2_misclassification_rate` |
| Corollary 2 (`coro:margin_costq`, Stage-0 & asymptotic rates) | `stage0DecisionGap`, `HasTsybakovMarginStage0`, `stage0_misclassification_rate`, `asymptotic_convergence_rates` |
| Remark 4 (Estimated value of learned policy $\widehat{\mathcal{V}}(\widehat{\mathbf{d}})$) | `foldSamplePolicyValue`, `crossFittedPolicyValue`, `crossFittedPolicyValue_eq_fold_sum`, `integral_foldPolicyValue_eq_policyValue` |
| Joint non-vacuity witness | `witnessModel`, `witnessModel_sequentialMAR`, `witnessModel_positivity`, `exists_sequentialTestingModel_nonvacuous` |
