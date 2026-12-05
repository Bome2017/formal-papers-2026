# HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter Optimization for Statistical Computation (`arXiv:2606.10477`)

## Source & Attribution

- **Title**: *HE-DAP: Homomorphic Encryption-based Dynamic Adaptive Parameter Optimization for Statistical Computation*
- **Author(s)**: Yun-Soo Park, Hyunmin Choi, Hyoungshick Kim, Mun-Kyu Lee
- **Copyright**: Copyright © 2026 Yun-Soo Park, Hyunmin Choi, Hyoungshick Kim, Mun-Kyu Lee (`\copyrightyear{2026}`)
- **Source**: https://arxiv.org/abs/2606.10477 (`arXiv:2606.10477`); DOI: https://doi.org/10.1145/3748522.3779981
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Formalization License**: Apache-2.0
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion `README.md` are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Overview

This package formalizes the mathematical, algorithmic, statistical, and cryptographic results of Park, Choi, Kim, and Lee (*HE-DAP*, ACM SAC '26, `arXiv:2606.10477`) in Lean 4 (`v4.36.0`) under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`). All declarations live inside `namespace Papers.arxiv_2606_10477` and are re-exported by `Papers/arxiv_2606_10477.lean`.

The formalization directly builds on canonical upstream libraries:
- **`Mathlib`**: real analysis and derivatives (`HasDerivAt`), Chebyshev polynomials (`Polynomial.Chebyshev.T`, `T_real_cos`), logarithms/floors (`Real.logb`, `Int.floor`, `Int.fract`), finite Cauchy–Schwarz (`Finset.sum_mul_sq_le_sq_mul_sq`), and measure-theoretic moments (`ProbabilityTheory.variance`, `ProbabilityTheory.covariance`).
- **`CslibFrontier`**: uniform strict PPT computation (`Cslib.Probability.IsPPTOn`, `Turing.MultiTapeTM.ComputableInPolyTime`, framed word codecs `frame`/`unframe`/`dropFrame`), public-key chosen-plaintext security (`Cslib.Crypto.Encryption.INDCPAOn`, `Encryption.AdversaryOf`), and leveled bootstrappable homomorphic encryption (`Cslib.Crypto.Homomorphic.Leveled.scheme`, `Leveled.indCPA_scheme`).

## Module Structure

- `Papers/arxiv_2606_10477/CKKSLevels.lean` — CKKS level-budget parameters (`CKKSLevelConfig`), Lattigo and HEaaN FGb platform profiles (§2.1), Algorithm 3 level-regime partitioning and coverage (§4.2, §4.3, §6), leveled arithmetic circuits (`HECircuit`), and Chebyshev multiplicative depth `⌈log₂(d + 1)⌉ = d_e` (§3, §4.3).
- `Papers/arxiv_2606_10477/CryptoInvSqrt.lean` — Newton–Raphson derivation for `f(x) = x⁻² - a` (§2.2), Algorithm 1 (`CryptoInvSqrt`) circuit semantics and depth-2 consumption (§2.3, §4.2), monotone quadratic convergence on `(0, √(3/a))` (§2.2, §7), pre-normalization scaling by `B > 0` (§2.3, §5.1), Pre-BTS perturbation relative-error floor (§4.3), and Chebyshev initialization bridge (§2.3).
- `Papers/arxiv_2606_10477/AdaptiveOptimizer.lean` — `linspace`, `GetMRE` (`mre`), base-10 mantissa-exponent threshold `(⌊α⌋ + η) · 10^ℓ`, Algorithm 2 (`GetOptIter`), Algorithm 3 (`OptimizeParams`), exact exploration evaluation counts, accuracy–speed trade-off and baseline dominance theorems, hyperparameter monotonicity, sharpness counterexamples for `δ < 1`, and a concrete Lattigo level-7 trade-off witness (§4.2, §4.3, §6).
- `Papers/arxiv_2606_10477/StatisticalMeasures.lean` — Empirical sample mean, variance, covariance (bridged to `ProbabilityTheory.variance` and `ProbabilityTheory.covariance` under `uniformFinMeasure`), Z-score normalization (`ZNorm`), skewness (`Skew`), excess kurtosis (`Kurt`), Pearson correlation (`PCC`), positive-affine/scale invariance (including the `1/1000` Insurance `charges` rescaling), Cauchy–Schwarz `|PCC| ≤ 1`, and inverse-square-root relative-error propagation bounds (§1, §5.2, §5.3).
- `Papers/arxiv_2606_10477/Security.lean` — Semi-honest server IND-CPA confidentiality model (`HEDAPServerAdversary`, `hedapServerGameOn`, `HEDAPSemiHonestINDCPAOn`), tight zero-loss reduction (`toEncryptionAdversary`, `eval_hedapServerGameOn_eq_baseGameOn`, `hedap_semiHonest_indCPAOn`), direct leveled-FHE instantiation (`hedap_leveledFHE_semiHonest_indCPA`), and concrete PPT witness (`hedap_security_nonvacuous_witness`) (§8).
- `Papers/arxiv_2606_10477.lean` — Root re-export module.

## Main Formalized Results

| Source section / item (`main.tex`) | Lean declaration(s) (`Papers.arxiv_2606_10477.*`) | Summary |
| :--- | :--- | :--- |
| §2.1 Lattigo & HEaaN FGb configs (`main.tex:215-223`) | `lattigoConfig`, `heaanFGbConfig`, `lattigo_mode_counts`, `heaanFGb_mode_counts` | Platform level profiles (`N/2 = 32768`), 11 Lattigo levels (18 mode pairs) and 9 HEaaN FGb levels (14 mode pairs) |
| §2.2 Newton–Raphson step (`main.tex:225-231`) | `hasDerivAt_invSqrtObjective`, `invSqrtObjective_eq_zero_iff`, `newtonRaphson_eq_invSqrtStep` | Derivation of `y_{n+1} = 0.5 y_n (3 - a y_n^2)` from `f(x) = x⁻² - a` |
| §2.2, §7 Quadratic convergence (`main.tex:231, 981`) | `newtonInvSqrtIter_residual_sq_pow_le`, `newtonInvSqrtIter_relError_le`, `tendsto_newtonInvSqrtIter` | Monotone quadratic convergence on the open basin `0 < y₀ < √(3/a)` |
| §2.3 Algorithm 1 `alg:invSqrt` (`main.tex:243-273, 476`) | `cryptoInvSqrtIterCircuit_eval`, `cryptoInvSqrtIterCircuit_mulDepth`, `cryptoInvSqrtIterCircuit_levelAfter`, `cryptoInvSqrtPlaintext_eq_newtonIter` | Exact plaintext equivalence with Newton iteration and exact 2-level consumption per iteration |
| §2.3, §5.1 Pre-normalization scaling (`main.tex:240-241, 614`) | `invSqrt_preNormalized`, `newtonInvSqrtIter_preNormalized`, `relError_preNormalized` | Exact equivariance and relative-error invariance under scaling by `B > 0` |
| §3, §4.3 Chebyshev depth (`main.tex:318, 495, 499`) | `chebMulDepth_chebDegree`, `ppStat_cheb_depth`, `ppStat_level7_exceeds_budget`, `cryptoInvSqrt_converges_of_init_relError` | Degree `2^{d_e} - 2` (`d_e ≥ 2`) has depth `d_e`; depth `9 > 7` at level 7; Chebyshev convergence criterion |
| §4.2 Coverage remark (`main.tex:436-445, 475-478`) | `noPreBTSAllowed_iff_level_after_first_iter`, `preBTSAllowed_iff_lt_resultLevel`, `profiledLevels_covered_iff` | Exact equivalence of level coverage with `l_{BTS} + 4 ≤ l_{afterBTS}` |
| §4.2 Mantissa threshold (`main.tex:387-389, 447-449`) | `one_le_mantissa_and_lt_ten`, `le_mreThreshold_iff`, `lt_mreThreshold_of_one_le`, `mreThreshold_le_mul`, `mreThreshold_one_bounds`, `exists_mreThreshold_lt_of_lt_one` | Scientific-notation bounds, feasibility characterization, `(1 + η)x` bound, and sharpness for `η < 1` |
| §4.2 Algorithm 2 `alg:optimizing_iteration` (`main.tex:360-393`) | `getOptIter`, `getOptIter_spec`, `getOptIter_time_optimal`, `getOptIter_antitone_delta`, `getOptIter_none_sharpness` | Minimal feasible iteration, runtime optimality under monotone elapsed time, `δ`-monotonicity, and `δ < 1` sharpness |
| §4.2–4.3 Algorithm 3 `alg:optimizing_params` (`main.tex:410-490, 510, 557-558, 942`) | `optimizeParams`, `selectLevelParams_spec`, `accuracy_speed_tradeoff`, `hedap_dominates_fixed_baseline`, `totalEvaluations_lattigo_and_heaanFGb`, `hedap_level7_tradeoff_witness` | Optimality of `(u₁, u₂)`, strict speed-vs-MRE trade-off, dominance over static baselines, 108/84 evaluations, and level-7 witness |
| §4.3 Pre-BTS accuracy floor (`main.tex:501-506`) | `invSqrt_perturbation_relError`, `invSqrt_perturbation_relError_pos` | Exact irreducible relative-error floor from nonzero Pre-BTS input noise |
| §5.2–5.3 Statistical measures & PCC scale invariance (`main.tex:787-903`) | `sampleVariance_eq_variance`, `sampleCovariance_eq_covariance`, `pearsonCorr_affine_invariant`, `pearsonCorr_div_thousand`, `abs_pearsonCorr_le_one`, `sampleNormalKurtosisApprox_relError_le` | Mathlib moment bridge, affine/scale invariance of ZNorm/Skew/Kurt/PCC, Cauchy–Schwarz bound, and inverse-square-root error amplification |
| §8 Semi-honest security (`main.tex:991-999`) | `eval_hedapServerGameOn_eq_baseGameOn`, `hedap_semiHonest_indCPAOn`, `hedap_leveledFHE_semiHonest_indCPA`, `hedap_security_nonvacuous_witness` | Tight zero-loss IND-CPA reduction for the two-phase HE-DAP server view, instantiated on `CslibFrontier` leveled FHE |

## Formalization Notes

- **Scope relative to empirical sections (§3, §4.3, §5, §6):** Tables 1–10 and Figures 1–2 in the paper (`main.tex`) report hardware runtime and numerical MRE measurements collected on specific CPU/GPU implementations (HEaaN-CPU, HEaaN-GPU, and Lattigo). Those empirical benchmark measurements are outside the scope of deductive proof; this formalization proves the exact mathematical, algorithmic, statistical, and cryptographic statements of the paper under standard Lean axioms.
- **Mantissa threshold feasibility condition (`main.tex:387-390, 447-451, 509`):** Algorithms 2 and 3 define the MRE threshold as `(⌊α⌋ + η) · 10^ℓ` where `α = m_min / 10^ℓ ∈ [1, 10)` and `η ∈ {δ, θ}`. Because `⌊α⌋ ≤ α < ⌊α⌋ + 1`, the paper's setting `δ = θ = 1` (`main.tex:509`) always guarantees `m_min < mreThreshold 1 m_min ≤ 2 · m_min` (`mreThreshold_one_bounds`), making the threshold-constrained sets nonempty. Conversely, `exists_mreThreshold_lt_of_lt_one` and `getOptIter_none_sharpness` show that for any `η < 1`, there exist strictly positive MRE values with `mreThreshold η x < x` (leaving `{i | M[i] ≤ MRE_δ}` empty). Accordingly, `getOptIter` and `selectLevelParams` return `Option` and are proved to succeed (`some`) under the explicit sufficient hypotheses `1 ≤ δ`, `1 ≤ θ`, and strictly positive MREs.
- **Level-coverage condition (`main.tex:478`):** The remark that every profiled ciphertext level `l ∈ [l_{BTS} + 1, l_{max}]` falls into at least one of the `c = 0` (`l ≥ l_{BTS} + 3`) or `c = 1` (`l < l_{afterBTS} - 1`) branches holds if and only if `l_{BTS} + 4 ≤ l_{afterBTS}` (`profiledLevels_covered_iff`), which is verified for both Lattigo (`0 + 4 ≤ 11`) and HEaaN FGb (`3 + 4 ≤ 12`).
- **Pre-normalization rescaling (`main.tex:240-241, 614`):** For input scaling `a ↦ a / B` (`B > 0`), recovering `1 / √a` from `1 / √(a / B)` divides by `√B` (`invSqrt_preNormalized`), clarifying the informal phrasing "scale back the outputs by `√B`" on `main.tex:614`.
