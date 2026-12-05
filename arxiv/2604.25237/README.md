# Generalized Local Polynomial Regression with Decomposed Context-Aware Kernels (`arXiv:2604.25237v1`)

Lean 4 formalization of the theoretical framework, population identification results, finite-sample weighted least-squares characterization, asymptotic bias/variance/consistency theory, non-degenerate two-context example, and sharp counterexample-backed repairs for Yaniv Shulman, *Generalized Local Polynomial Regression with Decomposed Context-Aware Kernels* (`arXiv:2604.25237v1`), proved entirely under **standard Lean axioms** (`propext`, `Classical.choice`, `Quot.sound`).

## Formalization Notes

This note documents two technical discrepancies in the theoretical statements of Yaniv Shulman, *Generalized Local Polynomial Regression with Decomposed Context-Aware Kernels* (`arXiv:2604.25237v1`, `gclpr.tex`), together with the machine-checked counterexamples and adjusted formulations formalized under standard Lean axioms in `Papers/arxiv-2604.25237/`.

---

### 1. Unconditional Moments of the Unmodified Estimator (Section 5.2, Propositions 1–2 and Corollary 1)

### Source statement (`gclpr.tex:425-507`, Appendix `gclpr.tex:849-851, 928-932, 986-994`)

Proposition 1 (`gclpr.tex:432-447`), Proposition 2 (`gclpr.tex:463-467`), and Corollary 1 (`gclpr.tex:494-500`) state unconditional moment bounds and $L^2$ convergence directly for the unmodified GC-LPR intercept estimator $\hat{m}(x^\star) = e_1^\top G_n(x^\star)^{-1} \sum_{i=1}^n K_c(x^\star, X_i) r_p(Z_i - z) Y_i$:
- $\mathbb{E}[\hat{m}(x^\star)] - m_W(z; x^\star) = O(\|H\|^{p+1})$,
- $\mathrm{Var}\{\hat{m}(x^\star)\} = (n|H| f_Z(z))^{-1} e_1^\top M_0^{-1} \Omega_0 M_0^{-1} e_1 \Phi(x^\star) + o((n|H|)^{-1})$,
- $\mathbb{E}[(\hat{m}(x^\star) - m_W(z; x^\star))^2] = O(\|H\|^{2(p+1)}) + O((n|H|)^{-1})$ and $\hat{m}(x^\star) \xrightarrow{L^2} m_W(z; x^\star)$.

The argument in Appendix A.1 and A.4 (`gclpr.tex:849-851, 986-994`) derives $\mathbb{E}[\hat\vartheta(x) \mid \mathbb{X}] = S_n^{-1}\mathbb{E}[T_n \mid \mathbb{X}]$ and transfers the variance of the linearized score $S_n^{-1} T_n^\xi$ via Slutsky's theorem. However, convergence in probability ($S_n \xrightarrow{P} q_{x^\star}(z) M_0$ and $\mathbb{P}(\det G_n(x^\star) \neq 0) \to 1$, `gclpr.tex:196`) does not ensure uniform integrability or finite unconditional moments of $S_n^{-1}$: near-singular local designs with small nonzero probability can produce arbitrarily small $\det S_n$ and heavy inverse-moment tails.

### Counterexample 1 (`Papers/arxiv-2604.25237/CounterexampleMoments.lean` and `Counterexamples.lean`)

With $d = 1$, $p = 1$ (local linear), $J = 0$ (`standardLprKernel`), compactly supported Epanechnikov kernel $K_0(t) = \frac{3}{4}(1 - t^2)\mathbf{1}_{|t| \le 1}$, i.i.d. $Z_i \sim \mathrm{Uniform}(-1, 1)$, independent Rademacher responses $Y_i \in \{-1, 1\}$ ($\mathbb{E}[Y_i \mid Z_i] = 0$, $\sigma^2 = 1$), bandwidth $H_n = (n+2)^{-1/3}$, and query $z = 0$:
- Every Section 5.1 standing assumption (Assumptions 1–5) as well as compact support of $K_0$ holds (`Papers.arxiv_2604_25237.ce1_assumptions`), and $\mathbb{P}(\det G_n(0) \neq 0) \to 1$.
- On the disjoint events where $Z_0 \in [h_n/4, 3h_n/8]$, $Z_1 - Z_0 \in (h_n 2^{-(k+1)}, h_n 2^{-k}]$, all remaining $Z_i \in (h_n, 1]$, and $Y_0 = 1$, $Y_1 = -1$ ($k \ge 3$), the local Gram matrix $G_n(0)$ is strictly nonsingular while $|\hat{m}_n(0)| \ge 2^{k-1}$ and the event probability decays only as $2^{-(k+2)}$. Summing over $k \ge 3$ diverges.
- Consequently, for every $n \ge 2$, both the unmodified estimator $\hat{m}_n(0)$ and its restriction $\mathbf{1}_{\{\det G_n(0) \neq 0\}}\hat{m}_n(0)$ to the nonsingular-Gram event fail to lie in $L^1$ or $L^2$:
  - `Papers.arxiv_2604_25237.ce1_not_integrable_indicator_nonsingular`,
  - `Papers.arxiv_2604_25237.ce1_not_integrable_estimator`,
  - `Papers.arxiv_2604_25237.ce1_not_memLp_two_indicator_nonsingular`,
  - `Papers.arxiv_2604_25237.ce1_not_memLp_two_estimator`,
  - `Papers.arxiv_2604_25237.ce1_not_eventually_integrable_and_memLp`.

### Repair formalized (`BiasAndVariance.lean` and `Consistency.lean`)

Following standard asymptotic local polynomial theory, the formalization separates the asymptotic linear representation
$$L_n(x^\star) := m_W(z; x^\star) + e_1^\top (q_{x^\star}(z) M_0)^{-1} (T_n^\xi + T_n^R)$$
(`linearizedEstimator`) from the unmodified empirical estimator $\hat{m}_n(x^\star)$ (`sampleEstimator`):
- Propositions 1 and 2 and the $L^2$/MSE conclusions of Corollary 1 are proved for `linearizedEstimator` (`isBigO_bias_linearizedEstimator`, `isLittleO_var_linearizedEstimator`, `isBigO_mse_linearizedEstimator`, `tendsto_mse_linearizedEstimator`, `tendsto_eLpNorm_linearizedEstimator`, `tendstoInMeasure_linearizedEstimator`).
- A Slutsky coupling theorem (`tendstoInMeasure_sampleEstimator_sub_linearizedEstimator_div_rate`) establishes $|\hat{m}_n(x^\star) - L_n(x^\star)| = o_P(\|H_n\|^{p+1} + (n|H_n|)^{-1/2})$, yielding the matching stochastic-boundedness rate $\hat{m}_n(x^\star) - m_W(z; x^\star) = O_P(\|H_n\|^{p+1} + (n|H_n|)^{-1/2})$ (`boundedInProb_sampleEstimator_sub_div_rate`) and convergence in probability $\hat{m}_n(x^\star) \xrightarrow{P} m_W(z; x^\star)$ (`tendstoInMeasure_sampleEstimator`) for the unmodified estimator $\hat{m}_n(x^\star)$.

---

### 2. Consistency Without Compact Support or Tail Localization of $K_0$ (Section 5.1, Assumption 2 and Section 5.2)

### Source statement (Assumption 2, `gclpr.tex:343-354`; Section 5.2, `gclpr.tex:425-507`; Appendix `gclpr.tex:928, 975-978`)

Assumption 2 (`gclpr.tex:345-353`) only requires $K_0 : \mathbb{R}^d \to [0, \infty)$ to be even, integrable with finite moments up to order $p + 2$, satisfy $\int K_0 = 1$, and have finite $M_0, \Omega_0$ with $M_0$ nonsingular. Meanwhile, Assumptions 1 and 5 only constrain $m_W(\cdot; x^\star)$, $f_Z$, and $\nu_{x^\star}$ in a local neighborhood of $z = \psi_0(x^\star)$, leaving global behavior outside that neighborhood unconstrained. The proofs in Appendix A.3–A.4 (`gclpr.tex:928, 975-978`) implicitly neglect the tail region $\{|u - z| \ge \delta\}$ when shrinking $H_n \to 0$.

Without compact support on $K_0$ (or a matching kernel-tail decay condition relative to global growth of $|m_W|$ and $\nu_{x^\star}$), non-local observations in the tails of $f_Z$ can dominate the numerator of $\hat{m}_n(x^\star)$ even in probability.

### Counterexample 2 (`Papers/arxiv-2604.25237/Counterexamples.lean`)

With $d = 1$, $p = 0$ (Nadaraya–Watson / local constant), $J = 0$ (`standardLprKernel`), positive rational kernel $K_0(t) = \frac{2}{\pi}(1 + t^2)^{-2}$ (even, smooth, unit integral, finite moments through order $p + 2 = 2$, finite $M_0, \Omega_0$ with $M_0 = 1$, but lacking compact support), i.i.d. $Z_i \sim \mathrm{Uniform}(-1, 1)$, noiseless regression $Y_i = m(Z_i)$ with $m(u) = (1 - |u|)^{-4}\mathbf{1}_{3/4 \le |u| < 1}$, bandwidth $H_n = (n + 2)^{-1/3}$, and query $z = 0$:
- Every standing Section 5.1 assumption (Assumptions 1–5) holds at $z = 0$ (`Papers.arxiv_2604_25237.ce2_assumptions`), with $m_W(u; 0) = 0$ identically on $|u| < 3/4$ (so $m_W \in C^1$ near $0$ and $\nu_0 \equiv 0$ near $0$), $G_n(0)$ strictly nonsingular everywhere, and `¬ HasCompactSupport rationalKernel`.
- With probability at least $1/4$ for large $n$, some $Z_i$ falls in $(1 - 3/n, 1 - 1/n]$ (contributing weight $\gtrsim h_n^4$ and response $\ge (n/3)^4$) while the denominator satisfies $n^{-1}\sum K_0(Z_i/h_n) \le 2h_n$, forcing $\hat{m}_n(0) \gtrsim n^3 / (n+2) \ge 1$.
- Hence the unmodified estimator $\hat{m}_n(0)$ fails to converge in probability to $m_W(0; 0) = 0$:
  - `Papers.arxiv_2604_25237.ce2_not_tendstoInMeasure`.

### Repair formalized (`KernelAsymptotics.lean`, `SampleVectors.lean`, `BiasAndVariance.lean`, `Consistency.lean`)

All asymptotic theorems in Section 5.2 explicitly include the compact-support hypothesis `HasCompactSupport 𝒟.baseKernel`, which guarantees that for sufficiently small `‖H_n‖` the rescaled kernel support stays inside the local smoothness neighborhood of $z = \psi_0(x^\star)$. Under this hypothesis alongside Assumptions 1–5 (with Proposition 1's linearized bias theorems also taking Assumption 5, as detailed in Section 3 below), all results of Propositions 1–2 and Corollary 1 hold in the linearized/in-probability forms described above.

---

### 3. Additional Hypothesis Accounting in Proposition 1 (`BiasAndVariance.lean`)

- **Assumption 5 (`IsResidualMomentRegularAt`) in Proposition 1**: In the source paper, Proposition 1 (`gclpr.tex:432`) only cites Assumptions 1–4. In the formalization, `isBigO_bias_linearizedEstimator` and `isBigO_bias_linearizedEstimator_of_exactSelection` additionally take `hRes : IsResidualMomentRegularAt 𝒟 κ xStar` (Assumption 5) because `linearizedEstimator` sums `sampleScoreVec` ($T_n^\xi$) and `sampleTaylorVec` ($T_n^R$), and `eventually_expect_sampleScoreVec_eq_zero` / `eventually_memLp_sampleScoreVec` use local boundedness of the weighted conditional second moment $\nu_{x^\star}$ to guarantee $L^1$/$L^2$ integrability of the score term before applying $\mathbb{E}[T_n^\xi] = 0$.
- **Omission of `IsContextWeightPositiveAt` in `isBigO_bias_linearizedEstimator`**: Whereas `isBigO_bias_linearizedEstimator_of_exactSelection` requires `IsContextWeightPositiveAt` (Assumption 4) to divide by $\gamma_{x^\star}(z)$ in `smoothedMean_eq_mCond_of_exactSelection`, `isBigO_bias_linearizedEstimator` omits `IsContextWeightPositiveAt` because under Lean's `0⁻¹ = 0` convention for `(q_0 M_0)⁻¹`, the bias bound holds vacuously at $\gamma_{x^\star}(z) = 0$ as well.

## Source & Attribution

- **Title**: *Generalized Local Polynomial Regression with Decomposed Context-Aware Kernels*
- **Author(s)**: Yaniv Shulman
- **Copyright**: Copyright © 2026 Yaniv Shulman (retained under CC BY 4.0).
- **Source**: https://arxiv.org/abs/2604.25237 (`arXiv:2604.25237v1`); arXiv stat.ME (2026)
- **Source Paper License**: Creative Commons Attribution 4.0 International (CC BY 4.0) (https://creativecommons.org/licenses/by/4.0/, legal code: https://creativecommons.org/licenses/by/4.0/legalcode)
- **Disclaimer of Warranties**: Provided as-is without warranties of any kind (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
- **Modifications / Adaptation Notice**: These Lean 4 modules and companion [Formalization Notes](#formalization-notes) files are an AI-generated mathematical formalization adapted from the source preprint. No endorsement by or affiliation with the original authors or copyright holders is implied.

## Scope and Mathematical Notes

- **Axioms**: Every definition, theorem, lemma, corollary, and counterexample in `Papers/arxiv-2604.25237/` relies solely on standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
- **Source repairs (`## Formalization Notes`)**: As detailed in `## Formalization Notes` with full machine-checked counterexamples verifying every standing assumption of Section 5.1, the formalization incorporates two technical repairs to Section 5.2:
  1. Unmodified weighted least-squares intercept estimators `sampleEstimator` (`m̂_n(x★)`) need not possess finite unconditional `L¹` or `L²` moments on finite samples (even when restricted to nonsingular local Gram events), so unconditional moment bounds in Propositions 1–2 and the `L²` MSE rate in Corollary 1 are proved for the asymptotic linear representation `linearizedEstimator` (`L_n(x★)`), while `sampleEstimator` is linked to `L_n(x★)` via Slutsky coupling (`|m̂_n(x★) - L_n(x★)| = o_P(‖H_n‖^{p+1} + (n |det H_n|)^{-1/2})`) to establish the matching `O_P` rate and convergence in probability.
  2. Section 5.2 consistency requires compact support (or an explicit tail-decay condition) on the Euclidean base kernel `K_0`; accordingly, all Section 5.2 asymptotic theorems carry an explicit `HasCompactSupport 𝒟.baseKernel` hypothesis.
- **Section 6 & Appendix B**: Section 6 (`Applications and Experiments`) and Appendix B (`Experimental Implementation Details`) report empirical benchmarks and adaptive k-NN/graph implementations (California Housing, NYC Airbnb, US Airport Delay, Hungary Chickenpox) with no mathematical theorems; as noted in Section 5 (`gclpr.tex:280, 509`), those empirical pipelines lie outside the fixed-context-bandwidth i.i.d. asymptotic theory and are not formalized.

## Module Architecture

All declarations live inside `namespace Papers.arxiv_2604_25237` and are re-exported by [`Papers/arxiv-2604.25237.lean`](Papers/arxiv_2604_25237/):

| Module | Contents & Source Correspondence |
|:--- |:--- |
| [`Defs.lean`](Papers/arxiv_2604_25237/Defs.lean) | Multi-indices `MultiIndex` (`card_multiIndex`), monomial basis `monomialBasis`, `localPoly`, `interceptVec`, `rescaledKernel`, `DecomposedKernel`, classical `standardLprKernel` (`J = 0`), empirical weighted least-squares `loss`, `localGram`, `betaHat`, `estimator`, unique optimality `betaHat_isUniqueMin`, scale invariance `loss_rescale_contextFactors`, and scaled-basis quantities `scaledMomentMatrix`, `scaledVec`, `thetaHat` (Sections 2.1, 3.2; Appendix A.1). |
| [`Assumptions.lean`](Papers/arxiv_2604_25237/Assumptions.lean) | RSKLPR symmetric-density target `rsklprTarget` and `rsklprTarget_eq_mean_of_symmetric`, GRC-LPR separable extension `grcLprKernel` / `grcLprLoss_separable_equiv`, conditional population quantities (`condWeight`, `smoothedMean`, `effectiveDensity`, `residualMoment`, `residualFactor`, `popLoss`, `effectivePopLoss`), kernel moment matrices `kernelMomentMatrix` (`M_0`) and `kernelSqMomentMatrix` (`Ω_0`), and Section 5.1 assumptions (`IsDesignSmoothAt`, `IsObservationRegressionModel`, `IsEuclideanKernelRegular`, `IsContextKernelRegularAt`, `IsContextWeightPositiveAt`, `IsResidualMomentRegularAt`) (Sections 2.2, 3.1, 3.3, 5.0–5.1). |
| [`PopulationTarget.lean`](Papers/arxiv_2604_25237/PopulationTarget.lean) | Lemma 1 (`condWeightedLoss_decomp`, `smoothedMean_isUniqueMin_condWeightedLoss`, `condWeightedLoss_fn_decomp`), Lemma 2 (`popLoss_eq_popResidualConst_add_effectivePopLoss`), exact context selection (`smoothedMean_eq_mCond_of_exactSelection`), local positivity on a closed ball (`exists_ball_pos_condWeight_effectiveDensity`), and observation-model structural formulas for `Φ(x★)` (`residualFactor_eq_of_observationModel`, `residualFactor_eq_const_of_unitWeight_homoskedastic`, `residualFactor_pos_of_contextMixing`, `residualFactor_ge_of_weightInflation`) (Section 5.0–5.2; Appendix A.2, A.4). |
| [`ScaledBasis.lean`](Papers/arxiv_2604_25237/ScaledBasis.lean) | Invertible basis-scaling matrix `basisScaleMatrix` (`A_H`), linear independence `dotProduct_monomialBasis_eq_zero_iff`, algebraic equivalence (`localGram_eq_basisScaleMatrix_conj`, `thetaHat_eq_transpose_basisScaleMatrix_betaHat`, `estimator_eq_thetaHat_zero`), multivariate Taylor approximation `exists_localPoly_taylor_approx` on `EuclideanSpace ℝ (Fin d)`, and exact polynomial-reproduction error formula `estimator_sub_eq_scaled_error` (Appendix A.1, A.3). |
| [`KernelAsymptotics.lean`](Papers/arxiv_2604_25237/KernelAsymptotics.lean) | Compact-support kernel integrability, linear Haar change-of-variables `integral_rescaled_applyMatrix_inv`, DCT convergence `tendsto_integral_rescaled_of_continuousAt`, polynomial remainder bounds, disintegration `IsDesignSmoothAt.integral_sample_eq`, and convergence in `L²` and probability of `sampleScaledMomentMatrix` (`S_n → q_{x★}(z) M_0`) with `tendsto_prob_isUnit_sampleScaledMomentMatrix` (`P(det S_n ≠ 0) → 1`) (Sections 3.2, 5.1; Appendix A.4). |
| [`SampleVectors.lean`](Papers/arxiv_2604_25237/SampleVectors.lean) | Sample score vector `sampleScoreVec` (`T_n^ξ`) and Taylor remainder vector `sampleTaylorVec` (`T_n^R`), `L²(P)` membership, zero score expectation, `(n |det H_n|)⁻¹` covariance asymptotics (`tendsto_cov_sampleScoreVec`), and `O(‖H_n‖^{p+1})` expectation / `o((n |det H_n|)⁻¹)` variance bounds on `T_n^R` (Section 5.2; Appendix A.3–A.4). |
| [`BiasAndVariance.lean`](Papers/arxiv_2604_25237/BiasAndVariance.lean) | Empirical estimator `sampleEstimator`, linearized estimator `linearizedEstimator`, Proposition 1 (`isBigO_bias_linearizedEstimator`, `bias_linearizedEstimator_decomp`, `isBigO_bias_linearizedEstimator_of_exactSelection`), Proposition 2 (`tendsto_scaled_var_linearizedEstimator`, `isLittleO_var_linearizedEstimator`, `isLittleO_var_linearizedEstimator_of_observationModel`), and Slutsky coupling `tendstoInMeasure_sampleEstimator_sub_linearizedEstimator_div_rate` (Section 5.2; Appendix A.3–A.4). |
| [`Consistency.lean`](Papers/arxiv_2604_25237/Consistency.lean) | Corollary 1 in `L²`/MSE form for `linearizedEstimator` (`mse_linearizedEstimator_eq_var_add_bias_sq`, `isBigO_mse_linearizedEstimator`, `tendsto_mse_linearizedEstimator`, `tendsto_eLpNorm_linearizedEstimator`, `tendstoInMeasure_linearizedEstimator`), `O_P` rate and convergence in probability for unmodified `sampleEstimator` (`boundedInProb_sampleEstimator_sub_div_rate`, `tendstoInMeasure_sampleEstimator`, `tendstoInMeasure_sampleEstimator_of_exactSelection`), classical LPR specialization (`standardLprKernel_effectivePopLoss_eq`, `standardLpr_localLinear_bias_var`), and RSKLPR optimality (`rsklprTarget_isUniqueMin`) (Sections 2.1, 2.2, 5.2). |
| [`CounterexampleMoments.lean`](Papers/arxiv_2604_25237/CounterexampleMoments.lean) | Counterexample 1: `d = 1`, `p = 1` Epanechnikov kernel with `Uniform(-1, 1)` design and Rademacher `±1` noise satisfying all Section 5.1 assumptions (`ce1_assumptions`), yet `sampleEstimator` fails to be `L¹` or `L²` integrable for every `n ≥ 2` both unconditionally and on the nonsingular-Gram event (`ce1_not_integrable_estimator`, `ce1_not_memLp_two_estimator`). |
| [`Counterexamples.lean`](Papers/arxiv_2604_25237/Counterexamples.lean) | Counterexample 2: `d = 1`, `p = 0` positive rational kernel satisfying all standing Section 5.1 assumptions (`ce2_assumptions`) without compact support, giving a counterexample to consistency in probability (`ce2_not_tendstoInMeasure`); plus nonsingular-Gram asymptotics for Counterexample 1 (`ce1_tendsto_prob_isUnit_localGram`, `ce1_not_eventually_moments_sampleEstimator`) and deterministic nonsingularity for Counterexample 2 (`ce2_isUnit_localGram`). |
| [`TwoContextExample.lean`](Papers/arxiv_2604_25237/TwoContextExample.lean) | Concrete non-degenerate `d = 2`, `p = 1`, `J = 2` model mixing a continuous coordinate-sharing Cauchy factor and a discrete `Bool` Aitchison–Aitken factor (`twoCtxKernel`), verifying joint satisfiability of all seven Section 5.1 hypotheses (`twoCtx_assumptions`) and non-degenerate bias/variance/consistency (`twoCtx_nontriviality`: `m_W(0; x★) = 2/3 ≠ 1`, `Φ(x★) = 106/81 > 1`). |
