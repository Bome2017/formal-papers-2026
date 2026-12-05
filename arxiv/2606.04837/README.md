# Maximal Minimal Spacing for Random Points (`arXiv:2606.04837v2`)

Lean 4 formalization of the paper *Maximal Minimal Spacing for Random Points* (`arXiv:2606.04837v2`, *Journal of Statistical Physics* 193, 118 (2026)).

## Source & Attribution

- **Title**: *Maximal Minimal Spacing for Random Points*
- **Author(s)**: Fabio Deelan Cunden, Noemi Cuppone, Giovanni Gramegna, Pierpaolo Vivo
- **Copyright**: Copyright © 2026 Fabio Deelan Cunden, Noemi Cuppone, Giovanni Gramegna, Pierpaolo Vivo (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2606.04837v2 (`arXiv:2606.04837v2`); DOI: https://doi.org/10.1007/s10955-026-03680-5; Journal of Statistical Physics 193, 118 (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope

This formalization covers **every compiled mathematical definition, lemma, proposition, theorem, corollary, algorithm, and figure-illustrated model** in `MaxMinSpacing_final_arXiv.tex` (`arXiv:2606.04837v2`) inside `namespace Papers.arxiv_2606_04837`, proved **under standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`) with zero `sorry`s and zero external axioms.

- Two $M = \lfloor \alpha N \rfloor$ asymptotic claims (Theorem 3.3 (`thm:LD`, `eq:right-box`, `eq:left-box`) and Section 4.2.2 (`eq:subleading-exp`, `eq:subleading-exp_rel`)) omit fractional-part correction terms when $\alpha N \notin \mathbb{Z}$; both literal statements are formally disproved and sharply repaired (for both $M = \lfloor \alpha N \rfloor$ and exact $M = \alpha N$), as documented in [Formalization Notes](#formalization-notes).
- Purely empirical Monte-Carlo simulation plots (`max-min-unif6.pdf`, `relmaxmin.pdf`, `RateF_subleading_bullet`, `largesize2.pdf`) and Section 7 open-problem remarks carry no unformalized theorems; the analytical distributions and Section 5 bisection algorithm they illustrate are fully formalized, together with concrete non-vacuity witnesses (`fig1Config` from Figure 1 `selectionhq.pdf`, `exists_shiftedGeometric_maxMinSpacing_witness`, `exists_thmLD_witness`).

## Module Structure

| Module | Contents |
| :--- | :--- |
| [`Papers.arxiv_2606_04837`](Papers/arxiv_2606_04837/) | Root import hub exporting all nine modules |
| [`Papers/arxiv_2606_04837/Defs.lean`](Papers/arxiv_2606_04837/Defs.lean) | Admissible selections `I_{M,N}`, `S^{(i)}`, `S^*`, `\widetilde{S}`, partial-sum walk `P_n`, endpoint optimality, scaling, measurability |
| [`Papers/arxiv_2606_04837/ResetWalk.lean`](Papers/arxiv_2606_04837/ResetWalk.lean) | Threshold-resetting walk `X_i^s`, crossing times `\tau_k(s)`, complete cycles `K_N(s)`, Lemma 2.1 (`lem:equiv`), Markov chain (`IsMarkovChain`), non-explosion, i.i.d. renewal cycles |
| [`Papers/arxiv_2606_04837/UniformAndRandom.lean`](Papers/arxiv_2606_04837/UniformAndRandom.lean) | Normalized exponential spacings, `Uniform(0, 1)` order-statistic equivalence (Remark 4.2, `rmk:unif`), random selection `S_rand` (`eq:Srand-tail*`) |
| [`Papers/arxiv_2606_04837/ExactFormula.lean`](Papers/arxiv_2606_04837/ExactFormula.lean) | First-passage PGF `p_s(z)`, distribution-free formula (Theorem 3.1, `thm:main`), telescopic PGF & entire analyticity (Lemma 3.2, `lem:telescopic`), Cauchy integrals (`eq:P`) |
| [`Papers/arxiv_2606_04837/DiscreteAndAlgorithm.lean`](Papers/arxiv_2606_04837/DiscreteAndAlgorithm.lean) | Shifted geometric gaps (`eq:pgf-geom`, `eq:max-min-bin*`, discrete Remark 4.5 `rem:memoryless`), Section 5 greedy test & bisection algorithm (`eq:greedy-indices`, `eq:feasibility-test`), Figure 1 witness |
| [`Papers/arxiv_2606_04837/TiltedSaddle.lean`](Papers/arxiv_2606_04837/TiltedSaddle.lean) | Tilted law `\tau_1(s, z)` (`eq:TiltedMeanVar`), variance positivity, saddle uniqueness, consecutive support & strict peak, positive-density Remark 3.4, `eq:wts`, `\psi(s) > 0`, quadratic expansion |
| [`Papers/arxiv_2606_04837/LargeDeviations.lean`](Papers/arxiv_2606_04837/LargeDeviations.lean) | Steepest-descent saddle asymptotics, sharp repaired Theorem 3.3 (`thm:LD`, `eq:right-box`, `eq:left-box`), exact `M = \alpha N` corollaries, `Exp(1)` witness, Note 1 disproofs |
| [`Papers/arxiv_2606_04837/ExponentialGaps.lean`](Papers/arxiv_2606_04837/ExponentialGaps.lean) | Selection density (`eq:density_S_i`), Theorem 4.1 (`thm:main-exp`, `Gamma(N-M+1, M)` & `Beta(N-M+1, M-1)`), Poisson tail (`eq:claimed_identity*`), Mellin convolution, Remark 4.2 (`rmk:unif`) densities, moments, `M=1`/`N` |
| [`Papers/arxiv_2606_04837/ExponentialAsymptotics.lean`](Papers/arxiv_2606_04837/ExponentialAsymptotics.lean) | Five typical fluctuation limits (Section 4.2.1: `eq:conv_S^*1`, `eq:conv_S^*2`, Gaussian limit for `\widetilde{S}`, `eq:conv_Stilde_alpha0`, `eq:conv_Stilde_alpha1`), Stirling density large deviations (`eq:psi-exp*`, `eq:subleading-exp*`), Note 2 disproofs & repairs |

## Source Correspondence Index

- **Section 1–2 (`I_MN`, `eq:min_spacing`, `eq:def_maxmin`, `eq:def_relmaxmin`, `def:RWP_i`, `eq:min_spac_gaps`)**: `IsAdmissibleSelection`, `admissibleSelections`, `card_admissibleSelections`, `selectionMinSpacing`, `maxMinSpacing`, `relMaxMinSpacing`, `walkPos`, `selectionMinSpacing_walkPos` (`Papers/arxiv_2606_04837/Defs.lean`).
- **Section 2.1 (`def:FirstPassageTime`, `def:ResetTime`, `def:ResetToZeroDef1/2`, `defKN`, Lemma 2.1 `lem:equiv`, Figure 2 `StochResNew.pdf`)**: `nextCrossing`, `crossingTime`, `cycleLength`, `completeCycles`, `lastResetTime`, `resetWalk`, `resetWalkRec`, `resetWalk_walkPos_eq_resetWalkRec`, `maxMinSpacing_ge_iff_crossingTime_le`, `maxMinSpacing_ge_iff_le_completeCycles`, `isMarkovChain_resetWalk`, `iIndepFun_cycleLengthNat`, `identDistrib_cycleLengthNat` (`Papers/arxiv_2606_04837/ResetWalk.lean`).
- **Section 3.1 (`eq:pgf_tau^s`, Theorem 3.1 `thm:main`, `eq:main`, Lemma 3.2 `lem:telescopic`, `eq:PL`, `eq:pgf-telescopic`, `eq:P`)**: `firstPassageProb`, `tauPgf`, `tauPgfReal`, `tauPowerSeries`, `maxMinSpacing_ge_eq_coeff_powerSeries`, `firstPassageProb_eq_sub`, `tauPgf_eq_telescopic_of_ae_pos`, `analyticOnNhd_tauPgf`, `maxMinSpacing_ge_eq_circleIntegral`, `maxMinSpacing_lt_eq_neg_circleIntegral` (`Papers/arxiv_2606_04837/ExactFormula.lean`).
- **Section 3.2 & Section 6 (`eq:TiltedMeanVar`, `eq:saddle`, `eq:typical`, Theorem 3.3 `thm:LD`, `eq:right-box`, `eq:left-box`, `eq:psi`, Remark 3.4, `eq:wts`, Figure 6 `Picture.pdf`)**: `tiltedPMF`, `tiltedMeasure`, `tiltedMean`, `tiltedVar`, `saddleRate`, `tiltedMean_eq_integral`, `tiltedVar_eq_variance`, `saddlePoint_unique`, `strict_norm_tauPgf_lt`, `existsUnique_saddle_of_pos_density`, `saddle_one_iff`, `saddleRate_pos_of_ne_sStar`, `clog_phaseRatio_local_bound` (`Papers/arxiv_2606_04837/TiltedSaddle.lean`); `tendsto_circleIntegral_saddle_asymptotic`, `thmLD_right_box_repaired`, `thmLD_left_box_repaired`, `thmLD_right_box_floor`, `thmLD_left_box_floor`, `thmLD_right_box_exact`, `thmLD_left_box_exact`, `exists_thmLD_witness`, `not_thmLD_literal_floor_right`, `not_thmLD_literal_floor_left` (`Papers/arxiv_2606_04837/LargeDeviations.lean`).
- **Section 4.2 (`eq:density_S_i`, Theorem 4.1 `thm:main-exp`, `eq:identity_S^*`, `eq:identity_Stilde`, `eq:density_S^*`, `eq:density_Stilde`, `eq:claimed_identity*`, Remark 4.2 `rmk:unif`, `eq:Srand-tail*`)**: `measureReal_le_selectionMinSpacing_eq_prod_gammaMeasure`, `pdf_selectionMinSpacing_exp`, `hasLaw_maxMinSpacing_exp`, `pdf_maxMinSpacing_exp`, `hasLaw_mul_relMaxMinSpacing_exp`, `mellinConvolution_beta_gamma_exp_Ioi_zero`, `pdf_relMaxMinSpacing_exp`, `hasLaw_mul_maxMinSpacing_unifOrderWalk`, `pdf_maxMinSpacing_unifOrderWalk`, `integral_maxMinSpacing_exp`, `variance_maxMinSpacing_exp`, `integral_relMaxMinSpacing_exp`, `variance_relMaxMinSpacing_exp` (`Papers/arxiv_2606_04837/ExponentialGaps.lean`); `identDistrib_relMaxMinSpacing_unifOrderWalk`, `randSelectionMinSpacing_ae_le_maxMinSpacing`, `measureReal_le_randSelectionMinSpacing_eq` (`Papers/arxiv_2606_04837/UniformAndRandom.lean`).
- **Section 4.2.1–4.2.2 (`eq:conv_S^*1/2`, Gaussian limit for `\widetilde{S}`, `eq:conv_Stilde_alpha0/1`, `eq:subleading-exp*`, `eq:psi-exp*`)**: `tendstoInDistribution_maxMinSpacing_exp`, `hasLaw_mul_maxMinSpacing_exp_of_sub_add_eq`, `tendstoInDistribution_relMaxMinSpacing_exp`, `tendstoInDistribution_one_sub_mul_relMaxMinSpacing_exp`, `tendstoInDistribution_mul_relMaxMinSpacing_exp_of_sub_add_eq`, `expRateFun`, `expRelRateFun`, `tendsto_subleading_exp_repaired`, `tendsto_subleading_exp_of_eq`, `tendsto_subleading_exp_rel_repaired`, `tendsto_subleading_exp_rel_of_eq`, `not_subleading_exp_literal_floor`, `not_subleading_exp_rel_literal_floor` (`Papers/arxiv_2606_04837/ExponentialAsymptotics.lean`).
- **Section 4.3 & Section 5 (`eq:pgf-geom`, `eq:max-min-bin*`, Remark 4.5 `rem:memoryless`, `eq:greedy-indices`, `eq:feasibility-test`, Figure 1 `selectionhq.pdf`)**: `tauPgf_shiftedGeometric`, `maxMinSpacing_ge_shiftedGeometric_eq_sum`, `maxMinSpacing_ge_shiftedGeometric_eq_binomial`, `hasLaw_firstPassageNat_sub_one_shiftedGeometric`, `greedyIndices`, `greedySelection`, `feasibility_test`, `selectionMinSpacing_greedySelection_eq_maxMinSpacing`, `bisectionInterval`, `bisectionApprox`, `tendsto_bisectionApprox`, `fig1_opt_witness`, `fig1_bisection_witness` (`Papers/arxiv_2606_04837/DiscreteAndAlgorithm.lean`).

## Building and Checking

```bash
lake build
lake exe runLinter --no-build
lake exe module-system Papers.arxiv_2606_04837
lake exe axioms --module Papers.arxiv_2606_04837
```

## Formalization Notes

Source: Fabio Deelan Cunden, Noemi Cuppone, Giovanni Gramegna, Pierpaolo Vivo, *Maximal Minimal Spacing for Random Points*, *Journal of Statistical Physics* 193, 118 (2026), DOI: `10.1007/s10955-026-03680-5`, [`arXiv:2606.04837v2`](https://arxiv.org/abs/2606.04837v2), `MaxMinSpacing_final_arXiv.tex`.

All disproofs and repairs below are formalized in Lean 4 under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).

### 1. Missing Fractional-Part Factor $p_s(z(s))^{M - \alpha N}$ in Theorem 3.3 (`thm:LD`: `eq:right-box`, `eq:left-box`)

- **Location**: `MaxMinSpacing_final_arXiv.tex`, Section 3.2, Theorem 3.3 (`thm:LD`, `eq:right-box`, `eq:left-box`) and Section 6 (Proof of Theorem 3.3).
- **Discrepancy**: Earlier in Section 3.2 and Section 6, the saddle-point calculation writes $M / N = \alpha$. However, Theorem 3.3 (`thm:LD`) specifies $M = \lfloor \alpha N \rfloor$ for general $\alpha \in (0, 1)$. Because
  $$\frac{p_s(z(s))^M}{z(s)^N} = p_s(z(s))^{M - \alpha N} \exp\bigl(-N \psi(s)\bigr), \qquad \psi(s) = \ln z(s) - \alpha \log p_s(z(s)),$$
  dropping $p_s(z(s))^{M - \alpha N}$ when $M = \lfloor \alpha N \rfloor$ leaves an oscillating $O(1)$ multiplicative discrepancy whenever $\alpha N \notin \mathbb{Z}$ and $p_s(z(s)) \neq 1$.
- **Formal disproofs & joint non-vacuity witness** (`Papers/arxiv_2606_04837/LargeDeviations.lean`):
  - `Papers.arxiv_2606_04837.exists_thmLD_witness`: verifies that i.i.d. $\mathrm{Exp}(1)$ increments (`expMeasure 1` on `ℕ → ℝ`) with $\alpha = 1/2$, $z(s) = 1/s$, and $s^* = 1$ jointly satisfy every standing and local hypothesis of Theorem 3.3 (`thm:LD`).
  - `Papers.arxiv_2606_04837.not_thmLD_literal_floor_right`: refutes the literal `eq:right-box` formula with $M = \lfloor \alpha N \rfloor$ at $s = 2 > s^* = 1$ (along odd $N = 2k + 1$, $M - \alpha N = -1/2$, so the literal ratio converges to $p_2(1/2)^{-1/2} = \sqrt{2e} \neq 1$).
  - `Papers.arxiv_2606_04837.not_thmLD_literal_floor_left`: refutes the literal `eq:left-box` formula with $M = \lfloor \alpha N \rfloor$ at $s = 1/2 < s^* = 1$ (along odd $N = 2k + 1$, the literal ratio converges to $p_{1/2}(2)^{-1/2} = (2e^{1/2})^{-1/2} \neq 1$).
- **Sharp repairs** (`Papers/arxiv_2606_04837/LargeDeviations.lean`):
  - For general $M(N) - \alpha N = o(\sqrt{N})$ (including `M N = ⌊α * N⌋₊`), restoring the missing factor $p_s(z(s))^{M - \alpha N}$ yields exact convergence to `1`: `Papers.arxiv_2606_04837.thmLD_right_box_repaired`, `Papers.arxiv_2606_04837.thmLD_left_box_repaired`, `Papers.arxiv_2606_04837.thmLD_right_box_floor`, and `Papers.arxiv_2606_04837.thmLD_left_box_floor` (plus `_isEquivalent` forms).
  - Under the exact rational assumption `∀ᶠ N, (M N : ℝ) = α * N`, the literal formulas hold without an extra factor: `Papers.arxiv_2606_04837.thmLD_right_box_exact` and `Papers.arxiv_2606_04837.thmLD_left_box_exact`.

### 2. Missing $O(1/N)$ Fractional-Part Term in Exponential Density Large Deviations (Section 4.2.2: `eq:subleading-exp`, `eq:subleading-exp_rel`)

- **Location**: `MaxMinSpacing_final_arXiv.tex`, Section 4.2.2 (`eq:subleading-exp`, `eq:subleading-exp_rel`).
- **Discrepancy**: With $M = \lfloor \alpha N \rfloor$ and $\alpha \in (0, 1)$, expanding $-\frac{1}{N} \log f_{S^*}(s)$ and $-\frac{1}{N} \log f_{M\widetilde{S}}(s)$ via Stirling's formula to $O(1/N)$ produces an extra $(\alpha N - M) / N$ contribution whenever $\alpha N \notin \mathbb{Z}$ and $s$ is away from the typical value ($s \neq (1 - \alpha)/\alpha$ for $S^*$; $s \neq 1 - \alpha$ for $M\widetilde{S}$):
  $$-\frac{1}{N}\log f_{S^*}(s) = \psi_{S^*}(s) - \frac{\alpha N - M}{N}\left(s + 1 - \frac{1}{\alpha} + \log\frac{\alpha s}{1 - \alpha}\right) + \frac{1}{N}\log\sqrt{\frac{2\pi(1-\alpha)}{\alpha^2 N}} + o\!\left(\frac{1}{N}\right),$$
  $$-\frac{1}{N}\log f_{M\widetilde{S}}(s) = \psi_{\widetilde{S}}(s) + \frac{\alpha N - M}{N}\log\frac{(1-\alpha)(1-s)}{\alpha s} + \frac{1}{N}\log\!\left((1-s)^2\sqrt{\frac{2\pi(1-\alpha)}{\alpha^3 N}}\right) + o\!\left(\frac{1}{N}\right).$$
  Note that for $\mathrm{Exp}(1)$ gaps, $-\bigl(s + 1 - \frac{1}{\alpha} + \log\frac{\alpha s}{1-\alpha}\bigr) = \log p_s(z(s))$, matching the $p_s(z(s))^{M - \alpha N}$ correction in Item 1.
- **Formal disproofs** (`Papers/arxiv_2606_04837/ExponentialAsymptotics.lean`):
  - `Papers.arxiv_2606_04837.not_subleading_exp_literal_floor` (via `not_subleading_exp_literal_floor_at_half_two` at $\alpha = 1/2$, $s = 2$, odd $N = 2k + 1$, where the $N$-scaled discrepancy converges to $-\frac{1}{2}(1 + \log 2) \neq 0$).
  - `Papers.arxiv_2606_04837.not_subleading_exp_rel_literal_floor` (via `not_subleading_exp_rel_literal_floor_at_half_quarter` at $\alpha = 1/2$, $s = 1/4$, odd $N = 2k + 1$, where the $N$-scaled discrepancy converges to $\frac{1}{2}\log 3 \neq 0$).
- **Sharp repairs** (`Papers/arxiv_2606_04837/ExponentialAsymptotics.lean`):
  - General $M(N) - \alpha N = O(1)$ (including `M N = ⌊α * N⌋₊`): `Papers.arxiv_2606_04837.tendsto_subleading_exp_repaired`, `Papers.arxiv_2606_04837.tendsto_subleading_exp_repaired_floor`, `Papers.arxiv_2606_04837.tendsto_subleading_exp_rel_repaired`, and `Papers.arxiv_2606_04837.tendsto_subleading_exp_rel_repaired_floor`.
  - Exact rational subsequences `(M k : ℝ) = α * N k`: `Papers.arxiv_2606_04837.tendsto_subleading_exp_of_eq` and `Papers.arxiv_2606_04837.tendsto_subleading_exp_rel_of_eq` recover the literal asymptotics.

### 3. Minor Scope Generalizations

- **Geometric gaps (Section 4.3)**: stated in the text for $0 < p < 1$, the generating function and binomial tail formulas hold for all $0 < p \le 1$ (including $p = 1$, deterministic unit increments); `Papers/arxiv_2606_04837/DiscreteAndAlgorithm.lean` proves them for $0 < (p : \mathbb{R}) \le 1$.
- **Bisection and greedy feasibility (Section 5)**: stated for $P_0 < P_1 < \cdots < P_N$, the greedy feasibility equivalence and bisection error bound hold for any non-decreasing configuration `Monotone P` (`Papers/arxiv_2606_04837/DiscreteAndAlgorithm.lean`).
