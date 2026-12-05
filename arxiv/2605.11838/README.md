# Gradient Clipping Beyond Vector Norms: A Spectral Approach for Matrix-Valued Parameters (`arXiv:2605.11838v1`)

Lean 4 formalization of *Gradient Clipping Beyond Vector Norms: A Spectral Approach for Matrix-Valued Parameters* by Alexander Yukhimchuk, Mladen Kolar, Martin Takáč, and Sayantan Choudhury (`arXiv:2605.11838v1`, `cs.LG` / `math.OC`, 2026-05-12).

## Scope

- **Mathematical scope**: All mathematical definitions, operators, assumptions, technical inequalities, convergence theorems, adaptive threshold algorithms, layer-wise extensions, and analytical problem instances in `neurips26_submission.tex` are formalized in `Papers/arxiv_2605_11838/` on canonical `Mathlib`, `TauCeti`, and `PaperLib` matrix/SVD, optimization smoothness, and conditional-expectation carriers. Section 6 empirical experiments (ResNet-18/CIFAR-10, NanoGPT/Shakespeare, GPT-2/FineWeb, synthetic MLP plots, and singular-value histograms) are outside mathematical theorem proving and are not formalized; the analytical trace-regression problem (`eq:trace_reg`) is formalized in full.
- **Discrepancies & repairs**: Headline Theorems 1 (`sgd_clipping_convergence`) and 2 Part 1 (`main_theorem_part1`) hold verbatim as stated in the paper. Two minor statement discrepancies in the source text—the sliding-window erase index `k - w - 1` (`eq:quantile_clip2`, `alg:SGDM_quantile`) and the one-sided parameter inequalities in Theorem 2 Part 2 (`eq:main_theorem_eq2`)—are documented with public counterexample theorems and sharp repairs under standard Lean axioms in [Formalization Notes](#formalization-notes).

## Source & Attribution

- **Title**: *Gradient Clipping Beyond Vector Norms: A Spectral Approach for Matrix-Valued Parameters*
- **Author(s)**: Alexander Yukhimchuk, Mladen Kolar, Martin Takáč, Sayantan Choudhury
- **Copyright**: Copyright © 2026 Alexander Yukhimchuk, Mladen Kolar, Martin Takáč, Sayantan Choudhury (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2605.11838 (`arXiv:2605.11838v1`); arXiv cs.LG (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Module Map

| Module | Mathematical Content | Key Declarations (`Papers.arxiv_2605_11838.*`) |
| :--- | :--- | :--- |
| [`Papers/arxiv_2605_11838.lean`](Papers/arxiv_2605_11838/) | Root re-export umbrella | Re-exports all 9 submodules |
| [`SpectralClipping.lean`](Papers/arxiv_2605_11838/SpectralClipping.lean) | Spectral clipping `C_τ`, SVD independence, `1`-Lipschitzness, norm/inner bounds | `clampThreshold`, `spectralClip`, `eq_spectralClip_of_variational`, `frobenius_norm_spectralClip_sub_le`, `half_mul_le_inner_spectralClip_self` |
| [`SpectralClippingCases.lean`](Papers/arxiv_2605_11838/SpectralClippingCases.lean) | Truncated-SVD clipping (Algorithm 2), `d × 1` norm-clipping recovery, `2 × 2` separation | `spectralClipTruncated`, `spectralClipTruncated_eq_spectralClip_of_singularValues_le`, `vecNormClip`, `spectralClip_vecToColMatrix`, `spectralClip_diagonal_fin_two` |
| [`AppendixInequalities.lean`](Papers/arxiv_2605_11838/AppendixInequalities.lean) | Appendix B unconditional & conditional inequalities (Young, CS, Jensen, Hölder, Markov) | `norm_add_sq_le_young`, `inner_le_young`, `jensen_convex_integral`, `condExp_rpow_le_rpow_condExp`, `condExp_mul_indicator_le`, `condExp_indicator_gt_le_div` |
| [`TechnicalLemmas.lean`](Papers/arxiv_2605_11838/TechnicalLemmas.lean) | Assumptions 1 & 2, clipped-SGD recurrence, iterate/gradient bounds & integrability | `IsLSmooth`, `IsLSmooth.of_hasLipschitzGrad`, `AssumptionBV`, `IsSpectralClippedSGD`, `norm_sub_init_le_of_clippedSGD`, `integrable_grad_of_clippedSGD` |
| [`AdaptiveAndAlgorithms.lean`](Papers/arxiv_2605_11838/AdaptiveAndAlgorithms.lean) | EMA & quantile adaptive thresholds, SGDM (Algorithms 1 & 3), layer-wise clipping, trace regression | `emaThreshold`, `empiricalQuantile`, `slidingWindow`, `quantileWindow_off_by_one_card`, `IsSGDMEma`, `IsSGDMQuantile`, `layerwiseSpectralClip`, `isLSmooth_traceRegressionObj` |
| [`SecondMoment.lean`](Papers/arxiv_2605_11838/SecondMoment.lean) | Lemma 7 second-moment bound & shared conditional descent/telescoping infrastructure | `CAlphaD`, `condExp_norm_sq_spectralClip_le`, `condExp_norm_sq_spectralClip_young_le`, `condExp_f_succ_le_inner`, `telescoping_inf_bound_condExp` |
| [`SGDConvergence.lean`](Papers/arxiv_2605_11838/SGDConvergence.lean) | Clipping bias `Δ_k`, Section 3 remarks, general-stepsize bound, and Theorem 1 | `clipBias`, `clipBias_eq_expected_clip_diff`, `unclipped_bias_eq_zero`, `alpha_two_CAlphaD_and_tau_indep`, `sgd_clipping_convergence_of_stepsize`, `sgd_clipping_convergence` |
| [`HeavyTailedConvergence.lean`](Papers/arxiv_2605_11838/HeavyTailedConvergence.lean) | Potential `φ(t) = min(t, t^2)` and Theorem 2 Part 1 under heavy-tailed noise | `phiPotential`, `main_theorem_part1` |
| [`HeavyTailedRates.lean`](Papers/arxiv_2605_11838/HeavyTailedRates.lean) | Theorem 2 Part 2 one-sided counterexample, sharp repaired rate & joint `2 × 2` witness | `main_theorem_part2_counterexample`, `main_theorem_part2_repaired`, `joint_nonvacuity_witness` |

## Source Correspondence

- **Spectral clipping & special cases (`sec:spectral_clip`, `eq:def_clamp`, `eq:sgd_clip`, `sec:gradientnorm_clip`, `alg:spectral_clipping_rsvd`)**: `spectralClip`, `spectralClip_eq_of_isCompactSVD`, `spectralNorm_spectralClip_le`, `frobenius_norm_spectralClip_le_sqrt_min_mul`, `spectralClip_vecToColMatrix`, `spectralClipTruncated`.
- **Assumptions & SGD recurrence (`assume:smooth`, `assume:BV`, `eq:SGD_sclipped`)**: `IsLSmooth`, `AssumptionBV`, `IsSpectralClippedSGD`.
- **Appendix B technical lemmas (`lemma:young-ineq`, `eq:CS1`, `lemma:CS2`, `eq:jensen_convex`, `eq:jensen_concave`, `eq:holder`, `eq:markov`)**: `norm_add_sq_le_young`, `norm_add_sq_le_two_mul`, `inner_le_norm_mul_norm`, `inner_le_young`, `jensen_convex_integral`, `jensen_concave_integral`, `integral_abs_mul_le_holder`, `condExp_mul_le_condExp_rpow_mul_rpow`, `prob_abs_ge_le_integral_div`, `condExp_indicator_ge_le_div`, `condExp_indicator_gt_le_div`.
- **Main convergence results (`lemma:bound_2_moment`, `theorem:SGD_clipping`, `eq:SGD_clipping`, `theorem:main_theorem`, `eq:main_theorem_eq1`, `eq:main_theorem_eq2`)**: `condExp_norm_sq_spectralClip_le`, `sgd_clipping_convergence`, `main_theorem_part1`, `main_theorem_part2_counterexample`, `main_theorem_part2_repaired`, `joint_nonvacuity_witness`.
- **Adaptive clipping & applications (`eq:ema_clip`, `alg:SGDM_ema`, `eq:quantile_clip1`, `eq:quantile_clip2`, `alg:SGDM_quantile`, `sec:layerwise_ema`, `eq:trace_reg`)**: `emaThreshold`, `IsSGDMEma`, `slidingWindow`, `IsSGDMQuantile`, `layerwiseEmaThreshold`, `layerwiseQuantileThreshold`, `layerwiseSpectralClipTruncated`, `isLSmooth_traceRegressionObj`.

## Formalization Notes

All discrepancy checks below refer to the compiled LaTeX source `neurips26_submission.tex` (`arXiv:2605.11838v1`, 2026-05-12). All counterexample and repair theorems compile under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Statement Discrepancies (with Formal Counterexamples and Repairs)

### 1.1 Sliding-Window Quantile Update Index (`eq:quantile_clip2`, `alg:SGDM_quantile`, lines 414 and 1232)

- **Source statement**: For `k ≥ w`, the quantile sliding-window rule (`eq:quantile_clip2`, `neurips26_submission.tex:414`; `alg:SGDM_quantile`, line 1232) updates the multiset of the last `w` top singular values via
  `S_k = (S_{k-1} \ {σ_max(G_{k - w - 1})}) ∪ {σ_max(G_k)}`.
- **Discrepancy**: At step `k = w` (after `S_{w-1} = {σ_max(G_0), ..., σ_max(G_{w-1})}` already has `w` elements), `k - w - 1 = -1` attempts to remove `σ_max(G_{-1})` instead of `σ_max(G_0)`, leaving `w + 1` elements in `S_w` whenever `σ_max(G_{-1})` does not appear among `{σ_max(G_0), ..., σ_max(G_w)}`.
- **Counterexample (`AdaptiveAndAlgorithms.lean`)**: `Papers.arxiv_2605_11838.quantileWindow_off_by_one_card` and `Papers.arxiv_2605_11838.exists_quantileWindow_off_by_one_witness` construct an explicit indexed matrix sequence `G : ℤ → Matrix (Fin m) (Fin n) ℝ` (`m, n, w ≥ 1`) for which the literal `(k - w - 1)` update produces cardinality `w + 1`. Additionally, `eq:quantile_clip1` (`neurips26_submission.tex:413`) indexes `τ_k = Q_q(S_{k-1})` whereas `alg:SGDM_quantile` (line 1234) sets `τ_k = Q_q(S_k)` after the update and uses `τ_{k-1}` in line 1228.
- **Repair (`AdaptiveAndAlgorithms.lean`)**: Defining `slidingWindow w g k` directly as the multiset of `{σ_max(g j)}` over `Finset.Icc (k + 1 - min (k + 1) w) k` proves exact cardinality `min (k + 1) w` (`slidingWindow_card`) and exact update recurrence deleting `σ_max(g (k - w))` for `k ≥ w` (`slidingWindow_update_of_le`).

### 1.2 One-Sided Parameter Inequalities in Theorem 2 Part 2 (`theorem:main_theorem`, `eq:main_theorem_eq2`, lines 382--386 and 1198--1210)

- **Source statement**: Theorem 2 Part 2 (`neurips26_submission.tex:382--386`) states that whenever `η ≤ min {1 / (4 d L), 1 / (τ^α L)}` and `τ ≥ max {2, 8σ, σ K^{1/(3α - 2)}}`,
  `min_{0 ≤ k ≤ K - 1} 𝔼[φ(‖∇f(X_k)‖_F)] = O(K^{(-2α + 2)/(3α - 2)})`.
- **Discrepancy**: Because both parameter conditions are stated as one-sided inequalities (`τ ≥ ...` and `η ≤ ...`), for any fixed `K` one may choose `τ` arbitrarily large (or `η` arbitrarily small independently of `K`), making `4(f(X_0) - f_*) / (η K)` remain bounded away from zero as `K → ∞`. Note that the proof in Appendix C (line 1206) implicitly treats these parameters at their threshold scaling rather than as arbitrary one-sided choices.
- **Counterexample (`HeavyTailedRates.lean`)**: `Papers.arxiv_2605_11838.main_theorem_part2_counterexample` constructs the concrete `1`-smooth `2 × 2` quadratic objective `f(X) = (1/2)‖X‖_F^2` (`L = 1, α = 2, σ = 1`) with fair-coin Rademacher gradient noise satisfying all standing hypotheses (`IsLSmooth`, `BddBelow`, `AssumptionBV`, `IsSpectralClippedSGD`) and shows that for every `C > 0` there exist `K ≥ 1`, `τ ≥ max {2, 8σ, σ K^{1/(3α-2)}}`, and `0 < η ≤ min {1/(4dL), 1/(τ^α L)}` with `C K^{(-2α+2)/(3α-2)} < min_{k < K} 𝔼[φ(‖∇f(X_k)‖_F)]`.
- **Repair (`HeavyTailedRates.lean`)**: Replacing the one-sided bounds with the exact equalities `τ = max {2, 8σ, σ K^{1/(3α - 2)}}` and `η = min {1 / (4 d L), 1 / (τ^α L)}` yields the explicit `O(K^{(-2α + 2)/(3α - 2)})` bound `Papers.arxiv_2605_11838.main_theorem_part2_repaired` for all `K ≥ 1`.

### 2. Proof Derivation Notes (Statements Verified Verbatim)

- **Theorem 1 Appendix Division Constant (`sec:proof_theorem:SGD_clipping`, line 961)**: Dividing `(η^2 L C_{α,d} τ^{2-α} σ^α K) / 2` by `η K / 4` yields `2 η L C_{α,d} τ^{2-α} σ^α` rather than `(η L C_{α,d} τ^{2-α} σ^α) / 2`. We formalize the corrected general-stepsize bound in `Papers.arxiv_2605_11838.sgd_clipping_convergence_of_stepsize` (`SGDConvergence.lean`). At the prescribed stepsize `η = 1 / (4 L √K)`, the headline Theorem 1 statement (`eq:SGD_clipping`) **holds verbatim** (`Papers.arxiv_2605_11838.sgd_clipping_convergence`), proved by splitting `K < 64` (via `‖∇f(X_0)‖_F^2 ≤ 2L(f(X_0) - f_*)`) and `K ≥ 64` (via Young parameter `ω = 1 / 7`).
- **Theorem 2 Part 1 Appendix Constants (`sec:proof_theorem:main_theorem`, lines 1056 and 1188)**: At line 1056, the Frobenius-indicator argument yields `C_{α,1} = 2^α d + 3 (2/3)^{α-1}`, which exceeds `8d` when `α = 2, d = 1`; at line 1188, dividing `(η^2 L / 2) C_{α,1} τ^{2-α} σ^α` by `η / 4` yields `2 η L C_{α,1}` rather than `η L C_{α,1}`. Nevertheless, the headline Theorem 2 Part 1 bound (`eq:main_theorem_eq1`) **holds verbatim** (`Papers.arxiv_2605_11838.main_theorem_part1`, `HeavyTailedConvergence.lean`) using the sharper variational projection bound `‖G_k - C_τ(G_k)‖_F ≤ ‖G_k - ∇f(X_k)‖_F` and Young weight `1 / 4`.
- **Jensen's Inequality Domain Type (`neurips26_submission.tex:803`)**: Line 803 writes `\rva ∈ \R` while `g : \R^{m × n} → \R`; `AppendixInequalities.lean` (`jensen_convex_integral`, `jensen_concave_integral`) formalizes integral Jensen for finite-dimensional real normed spaces, covering both `ℝ` and `Matrix (Fin m) (Fin n) ℝ`.
