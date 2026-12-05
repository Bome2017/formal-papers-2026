# Formalization of `arXiv:2605.11617v3` (*MIST*)

Formalization in Lean 4 (`v4.36.0`) of *MIST: Reliable Streaming Decision Trees for Online
Class-Incremental Learning via McDiarmid Bound* (`arXiv:2605.11617v3`, originally written in
English), with every declaration placed inside `namespace Papers.arxiv_2605_11617`.

All definitions, theorems, propositions, lemmas, corollaries, and counterexamples are proved
completely without `sorry` under **standard Lean axioms** (`propext`, `Classical.choice`,
`Quot.sound`), with zero external axiomatized pillars (`0` megatheorems). Two minor statement
refinements in the preprint are documented with explicit counterexamples and sharp non-asymptotic
repairs in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *MIST: Reliable Streaming Decision Trees for Online Class-Incremental Learning via McDiarmid Bound*
- **Author(s)**: Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh
- **Copyright**: Copyright © 2026 Phu-Hoa Pham, Chi-Nguyen Tran, Nguyen Lam Phu Quy, Dao Sy Duy Minh, Huynh Trung Kiet, Long Tran-Thanh (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11617 (`arXiv:2605.11617v3`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Canonical Upstream Reuse

The formalization covers every compiled mathematical definition, bound, theorem, proposition,
corollary, lemma, remark, and algorithmic update in `arXiv:2605.11617`. Consistent
with Table `tab:assumptions` (`sections/appendix.tex:984-1015`), the KLL quantile sketch rank-error
guarantee (probability at least `1 - δ_sketch`) is parameterized directly as a measurable
probability-event hypothesis in `thm_composed_uniform`, `thm_composed`, `thm_composed_prod`, and
`cor_opt_displacement`. Empirical experiments, benchmark tables, literature surveys, diagnostic
plots, and checklist responses (`sections/experiments.tex`, `sections/rebuttal_evidence.tex`,
`sections/CLiterature.tex`, `sections/appendix.tex` Figures `fig:key-components`,
`fig:split-accuracy`, `fig:tree-size`, `fig:stress-vis`, prose in `sections/conclusion.tex`,
`sections/acknowledgements.tex`, and `checklist.tex`) are outside formal theorem scope.

Canonical shared mathematical carriers and theorems reused from upstream libraries:
- `PaperLib.Probability.Concentration.BoundedDifferences`:
  `ProbabilityTheory.HasBoundedDifferences`, `measureReal_abs_sub_integral_ge_le` (McDiarmid's
  bounded-differences inequality).
- `PaperLib.Probability.GaussianTail.MillsRatio`: `gaussianQ`, `millsRatio`,
  `sampford_strict_inequality`, `gaussianPDFReal_mul_gaussianQ_mul_sub_sq_lt_zero`,
  `mul_gaussianQ_lt_gaussianPDFReal`, `gaussianPDFReal_zero_div_gaussianQ_zero`.
- `PaperLib.Probability.Moments.TruncatedFirstMoment`: `ProbabilityTheory.condSetMean`.
- `TauCeti.Probability.Distributions.Gaussian.{Basic,Cdf}`: `cdf (gaussianReal m v)`,
  `hasDerivAt_cdf_gaussianReal`, `gaussianPDFReal_eq_gaussianPDFReal_zero_one`,
  `intervalIntegral_gaussianPDFReal`.
- `TauCeti.Probability.Distributions.Dirichlet.{Basic,Moments}`: `dirichletMeasure`,
  `variance_eval_dirichletMeasure`.
- `TauCeti.Probability.Distributions.StudentT.{Basic,Moments}`: `studentTMeasure`,
  `variance_id_studentTMeasure`, `not_integrable_sq_studentTMeasure`.
- `Mathlib.Probability.ConditionalProbability`: `ProbabilityTheory.cond`.

## Module Map & Source Correspondence

| Module | Source reference(s) | Main formalized declarations |
| :--- | :--- | :--- |
| [GiniDefs.lean](Papers/arxiv_2605_11617/GiniDefs.lean) | `sections/preliminaries.tex:17-23` (`eq:gain`), `sections/framework.tex:152-160` | `classCount`, `leftClassCount`, `rightClassCount`, `purityTerm`, `countGiniImpurity`, `countGiniGain`, `giniImpurity`, `giniSplitGain`, `popGiniGain`, `thresholdPred`, `measurable_giniSplitGain` |
| [GiniSensitivity.lean](Papers/arxiv_2605_11617/GiniSensitivity.lean) | `sections/theory.tex:12-42` (`thm:tight`, `rem:k-independence`), `sections/appendix.tex:1099-1140, 1307-1399` (`lem:impurity-tight`, `lem:caseB`, `eq:caseB-exact`, `rem:caseb-multiclass`) | `abs_giniImpurity_sub_update_le`, `lem_impurity_tight`, `abs_giniSplitGain_sub_update_le_of_same_{left,right}`, `caseB_binary_exact`, `caseB_abs_mul_sub_lt_two`, `abs_giniSplitGain_sub_update_le_of_cross`, `giniTightnessWitness`, `abs_giniSplitGain_tightness`, `thm_tight`, `thm_tight_scaled`, `thm_tight_of_card_ge_two` |
| [SplitCriterion.lean](Papers/arxiv_2605_11617/SplitCriterion.lean) | `sections/preliminaries.tex:24-31` (`eq:mcdiarmid`), `sections/framework.tex:17-56, 152-160` (`cor:radius`, `eq:radius`), `sections/appendix.tex:1148-1158` | `hasBoundedDifferences_giniSplitGain`, `measureReal_abs_giniSplitGain_sub_integral_ge_le`, `perTailRadius`, `gapTestRadius`, `measureReal_exists_abs_giniSplitGain_sub_integral_ge_le`, `cor_radius`, `cor_radius_best_candidate`, `adjacentMidpoints`, `sketchCandidateThresholds`, `cor_radius_threshold_family`, `cor_radius_nonvacuous` |
| [BayesianInheritance.lean](Papers/arxiv_2605_11617/BayesianInheritance.lean) | `sections/framework.tex:82-125` (`eq:mu_left_right`), `sections/theory.tex:92-129` (`prop:variance`), `sections/appendix.tex:12-61, 1017-1059, 1272-1305` (`alg:split`, `app:truncgauss`, `app:proof-variance`) | `condSetMean_gaussianReal_{Iic,Ici}`, `variance_id_cond_gaussianReal_{Iic,Ici}`, `variance_id_cond_gaussianReal_{Iic,Ici}_{pos,lt}`, `wrong_sign_right_truncVar_{neg_of_one_le,neg,zero_eq,zero_pos,zero_mem_Ioo,one_mem_Ioo,one_lt}`, `variance_id_cond_gaussianReal_zero_one_Ici_one_mem_Ioo`, `continuous_mass_conservation`, `categorical_mass_conservation`, `categorical_child_variance_zero`, `cond_map_nonSplit_of_indepFun`, `dirichlet_posterior_variance_{eq,bound}`, `dirichlet_posterior_variance_bound_{antitone,strictAnti}`, `studentT_posterior_variance_{eq,antitone,strictAnti}`, `not_integrable_sq_studentT_posterior`, `studentT_split_feature_variance_{pos,lt}_{Iic,Ici}`, `bayesian_inheritance_nonvacuous` |
| [ComposedError.lean](Papers/arxiv_2605_11617/ComposedError.lean) | `sections/theory.tex:46-91` (`thm:composed`, `eq:composed-error`, `cor:opt-displacement`, `eq:composed-full`), `sections/appendix.tex:1066-1097, 1142-1270` (`lem:gini-lipschitz`, `lem:routing-lipschitz`, `app:proof-composed`, `app:proof-displacement`) | `abs_purityTerm_sub_le`, `abs_popGiniGain_sub_le_two_div`, `lem_routing_lipschitz`, `abs_countGiniGain_sub_giniSplitGain_le`, `abs_giniSplitGain_sub_of_reroute`, `empLeftFrac`, `sketchGiniGain`, `abs_sketchGiniGain_sub_giniSplitGain_le`, `thm_composed_uniform`, `thm_composed`, `thm_composed_prod`, `not_lipschitz_empirical_giniSplitGain{,_of_n}`, `gaussianLeftMass`, `gaussianPopGiniGain`, `abs_gaussianPopGiniGain_sub_le_two_div`, `lipschitzWith_gaussianPopGiniGain`, `gaussian_median_displacement_gt_sqrt_two_pi`, `gaussian_median_displacement_le_of_{bound,le_quarter}`, `gaussianPopGiniGain_displacement_le`, `abs_expected_giniSplitGain_sub_popGiniGain_le`, `cor_opt_displacement`, `composedError_nonvacuous` |
| [MistAlgorithm.lean](Papers/arxiv_2605_11617/MistAlgorithm.lean) | `sections/framework.tex:82-115, 143-222` (`eq:mistk-likelihood`, `alg:mist`), `sections/appendix.tex:12-103, 539-562` (`alg:split`, `alg:mistk`, `app:memory-full`) | `mistkDirichletPrior`, `log_mistkDirichletPrior`, `mistkCatLikelihood`, `mistkIQS`, `mistkContLikelihood`, `log_mistkContLikelihood`, `mistkScore`, `mistkLogScore`, `exp_mistkLogScore_eq_mistkScore`, `welfordUpdateMean{,_eq}`, `welfordUpdateM2{,_eq}`, `splitMean{Left,Right}`, `splitVar{Left,Right}`, `splitMean_law_of_total_expectation`, `mistGapTest_sketch_guarantee`, `sketchMemory_le_worstCase`, `sketchMemory_lt_worstCase_of_purified`, `mistAlgorithm_nonvacuous` |

The root export module [Papers/arxiv_2605_11617.lean](Papers/arxiv_2605_11617/) imports all six
modules.

## Verification

```bash
lake build
lake exe runLinter --no-build
lake env .lake/build/bin/module-system Papers.arxiv_2605_11617
```

## Formalization Notes

All items below concern compiled text in `arXiv:2605.11617v3`
under all standing hypotheses of the paper, and are verified in Lean 4 under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`) with both explicit counterexamples and sharp
repairs. (In `v3`, the authors corrected the earlier $\zeta = 0$ bracket remark in
`sections/appendix.tex:1050-1052` to $1 - 2/\pi \approx 0.36 > 0$ and added the $\zeta = 1$
comparison $\approx -2.85$ vs. $\approx 0.20$; both values are verified in
[BayesianInheritance.lean](Papers/arxiv_2605_11617/BayesianInheritance.lean).)

### 1. Threshold Lipschitzness of Empirical vs. Population Gini Gain (Lemma J.1)

- **Source location**: Lemma J.1 (`sections/appendix.tex:1066-1083`), invoked
  in `sections/theory.tex:84-86` and `sections/appendix.tex:1226-1239`.
- **Source statement**: For a fixed finite sample set $S$, the paper states that the Gini split
  gain $v \mapsto F(S; v)$ is Lipschitz in the split threshold $v$ with constant
  $L_v = O(1/\sigma_{\min})$, writing in the proof that a displacement $\Delta v$ reroutes
  $\Delta_{\mathrm{total}} = n \hat{p}(v) |\Delta v|$ samples.
- **Discrepancy**: For any fixed finite sample $S$ of size $n \ge 2$, the predicate
  $x \le v$ changes only when $v$ crosses sample feature values, so $v \mapsto F(S; v)$ is a
  piecewise-constant step function with jump discontinuities and fails to be Lipschitz for any
  finite constant $L$.
- **Formal counterexample**: `Papers.arxiv_2605_11617.not_lipschitz_empirical_giniSplitGain_of_n`
  (and `Papers.arxiv_2605_11617.not_lipschitz_empirical_giniSplitGain` for $n = 2$ in
  [ComposedError.lean](Papers/arxiv_2605_11617/ComposedError.lean)) constructs, for every $n \ge 2$ and every $L \in \mathbb{R}$,
  a sample $S : \mathrm{Fin}\;n \to \mathbb{R} \times \mathrm{Bool}$ and thresholds $v_1, v_2$
  with $|F(S; v_1) - F(S; v_2)| > L |v_1 - v_2|$.
- **Sharp repair**: Replacing empirical counts by the Gaussian class-conditional population routing
  masses (`gaussianLeftMass`, `gaussianPopGiniGain`), the class CDFs are everywhere differentiable
  with density bounded above by $1 / (\sigma_{\min}\sqrt{2\pi})$. Combining this derivative bound
  with the sharp $2/(\sum_c \pi_c)$ routing Lipschitz bound (`abs_popGiniGain_sub_le_two_div`)
  yields the exact population Lipschitz constant $2 / (\sigma_{\min}\sqrt{2\pi}) \le 4 / (\sigma_{\min}\sqrt{2\pi})$
  in `Papers.arxiv_2605_11617.abs_gaussianPopGiniGain_sub_le_two_div`,
  `Papers.arxiv_2605_11617.lipschitzWith_gaussianPopGiniGain_two`, and
  `Papers.arxiv_2605_11617.lipschitzWith_gaussianPopGiniGain`.

### 2. Non-Asymptotic Gaussian Median Displacement (Corollary 5.4)

- **Source location**: Corollary 5.4 and Eq. (6) (`sections/theory.tex:68-91`), and
  Appendix J.4 (`sections/appendix.tex:1171-1270`).
- **Source statement**: In `sections/theory.tex:82-86` and `sections/appendix.tex:1196-1235`,
  Step (i) evaluates the Gaussian density at its median $p_c(q_{0.5,c}) = 1/(\sigma_c\sqrt{2\pi})$
  to deduce $|\hat{v}^* - v^*| \le \varepsilon_{\mathrm{sketch}}\sigma_{\max}\sqrt{2\pi}$ (noted
  in `sections/appendix.tex:1209-1210` as an asymptotic statement as $\varepsilon_{\mathrm{sketch}} \to 0$).
  Step (iii) then invokes Lemma J.1 on the empirical gain $F(S; \cdot)$, while
  Eq. (6) writes $F(S; v^*) - F(S; \hat{v}^*)$ in `sections/theory.tex:74`
  and $|F(S; \hat{v}^*) - F^*(v^*)|$ in `sections/appendix.tex:1246, 1260`.
- **Discrepancy**: Non-asymptotically, because the Gaussian PDF achieves its strict global
  maximum at the median, dividing a mass difference $\varepsilon > 0$ by the mode density
  $1/(\sigma\sqrt{2\pi})$ produces a strict *lower* bound rather than an upper bound:
  $\varepsilon\,\sigma\sqrt{2\pi} < |\hat{q} - \mu|$ for every $\varepsilon \in (0, 1/2)$. Moreover,
  the empirical split gain difference $F(S; v^*) - F(S; \hat{v}^*)$ cannot be bounded via a
  threshold Lipschitz constant on $F(S; \cdot)$ (Item 1 above), whereas comparing expected finite-sample
  gain against the population gain incurs an additional finite-sample Jensen bias of at most
  $2/n$.
- **Formal counterexample**: `Papers.arxiv_2605_11617.gaussian_median_displacement_gt_sqrt_two_pi`
  in [ComposedError.lean](Papers/arxiv_2605_11617/ComposedError.lean) proves for every $\mu \in \mathbb{R}$, $\sigma > 0$,
  and $z > 0$ that $\hat{q} = \mu + \sigma z$ satisfies $\varepsilon = |\Phi_{\mu,\sigma^2}(\hat{q}) - 1/2| = \Phi(z) - 1/2 \in (0, 1/2)$
  and $\varepsilon\,\sigma\sqrt{2\pi} < |\hat{q} - \mu|$.
- **Sharp repair**:
  1. For any cutoff $z_0 > 0$ with $\varepsilon \le \Phi(z_0) - 1/2$, bounding the standard normal
     density below by its endpoint value $\phi(z_0)$ yields
     $|\hat{q} - \mu| \le \exp(z_0^2 / 2)\,\varepsilon\,\sigma\sqrt{2\pi}$
     (`Papers.arxiv_2605_11617.gaussian_median_displacement_le_of_bound`).
  2. Proving $1/4 < \Phi(1) - 1/2$ (`Papers.arxiv_2605_11617.one_quarter_lt_cdf_gaussianReal_one_sub_half`)
     and $\exp(1/2) < 2$ gives the explicit non-asymptotic regime bound
     $|\hat{q} - \mu| \le 2\,\varepsilon\,\sigma\sqrt{2\pi}$ for all $\varepsilon \in [0, 1/4]$
     (`Papers.arxiv_2605_11617.gaussian_median_displacement_le_of_le_quarter`).
  3. Pairing this factor $2$ quantile displacement with the factor $2$ sharper population Lipschitz
     constant $2 / (\sigma_{\min}\sqrt{2\pi})$ from Item 1 gives $2 \cdot 2 = 4$, preserving the
     exact $4\kappa\,\varepsilon_{\mathrm{sketch}}$ population displacement bound
     (`Papers.arxiv_2605_11617.gaussianPopGiniGain_displacement_le`).
  4. Combining `thm_composed_uniform`, `gaussianPopGiniGain_displacement_le`, and the finite-sample
     expectation vs. population Gini bias bound
     $|\mathbb{E}[F(S)] - F_{\mathrm{pop}}| \le 2/n$
     (`Papers.arxiv_2605_11617.abs_expected_giniSplitGain_sub_popGiniGain_le`) yields both the
     split-plus-population-displacement bound $\eta + 4(1 + \kappa)\varepsilon_{\mathrm{sketch}}$ and
     the end-to-end population bound $\eta + 4(1 + \kappa)\varepsilon_{\mathrm{sketch}} + 2/n$ in
     `Papers.arxiv_2605_11617.cor_opt_displacement`.
