module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhenyu Liu, Huaze Tang, Shao-Lun Huang, "A
   Theoretical Interpretation of In-Context Learning via Probabilistic Modeling",
   arXiv:2606.28926 (v1), https://arxiv.org/abs/2606.28926. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

import Mathlib.Analysis.SpecificLimits.Basic
public import Papers.arxiv_2606_28926.AsymptoticBounds
public import Papers.arxiv_2606_28926.Defs
public import Papers.arxiv_2606_28926.ExpFamilyCalc
public import Papers.arxiv_2606_28926.GaussianFamily
public import Papers.arxiv_2606_28926.MatrixProperties
public import Papers.arxiv_2606_28926.NonAsymptoticCoeffs
public import Papers.arxiv_2606_28926.ScoreMoments

/-!
# Asymptotic Performance of Expected Excessive Risk (EER)

Formalizes Section III and the Appendix of *A Theoretical Interpretation of In-Context Learning
via Probabilistic Modeling* (Zhenyu Liu, Huaze Tang, Shao-Lun Huang, `arXiv:2606.28926v1`):
the $O(1/\sqrt{n})$ quantitative error bound and asymptotic EER limit for general parametric
conditional distributions (Theorem 1), the closed-form exponential-family EER coefficient and
asymptotic convergence (Corollary 1), monotonicity and determinant-constrained optimality of
the exponential-family EER coefficient (Corollary 2), and the multivariate Gaussian example
together with a concrete $K = 2$ joint non-vacuity witness.

## Main declarations

* `abs_mul_eer_sub_eerCoeff_le`, `tendsto_asymptotic_eer`: finite-$n$ $O(1/\sqrt{n})$ bound
  and asymptotic limit $\lim_{n \to \infty} (n\,\mathrm{EER}(x_{\mathrm{Q}}; x^n) -
  r(x_{\mathrm{Q}}; x^n)) = 0$ for general parametric conditional distributions (Theorem 1).
* `ConditionalExponentialFamily.sampleNegHessian_eq_avgDemFIM`,
  `ConditionalExponentialFamily.posDef_avgDemFIM`,
  `ConditionalExponentialFamily.eerCoeff_eq_expFamilyEERCoeff`,
  `ConditionalExponentialFamily.eerCoeff_eq_half_trace_hessian_logPartition`,
  `ConditionalExponentialFamily.abs_mul_eer_sub_expFamilyEERCoeff_le`,
  `ConditionalExponentialFamily.tendsto_asymptotic_eer_expFamily`: exponential-family EER
  coefficient identities, finite-$n$ bound, and Corollary 1.
* `ConditionalExponentialFamily.eerCoeff_mono_query_expFamily`,
  `ConditionalExponentialFamily.half_dim_le_eerCoeff_expFamily_of_det_le`,
  `ConditionalExponentialFamily.eerCoeff_expFamily_eq_half_dim_of_avgDemFIM_eq`: Corollary 2.
* `gaussianExpFamily_eerCoeff_eq`, `gaussianExpFamily_eer_eq_eerCoeff_div`,
  `gaussianExpFamily_tendsto_asymptotic_eer`,
  `gaussianExpFamily_eerCoeff_of_const_eq_arithMean`, `asymptoticEER_nonvacuity_witness_K2`:
  Section III multivariate Gaussian example and $K = 2$ non-vacuity witness.

## Source correspondence

* Section III, lines 212–339, Theorem `\label{prop:asymptotics_general}`,
  Eqs. `\label{eq:asymptotic_eer}`, `\label{eq:coefficient_general}`,
  Corollary `\label{cor:decay_coeff_exp}`, Eq. `\label{eq:coefficient_exp_family}`,
  Corollary `\label{cor:coefficient_properties}`, Eq. `\label{eq:pdf_gauss}`.
* Appendix, lines 397–499 (Proof of Theorem `\label{prop:asymptotics_general}`).

## Formalization notes

* **Section III, Gaussian EER coefficient (`ICL-ISIT-2026-V2.tex:338`)**: for the multivariate
  Gaussian example `\label{eq:pdf_gauss}` with heterogeneous demonstration scales $x_1, \dots, x_n$,
  Corollary 1 yields the harmonic-mean EER coefficient
  $r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\sum_{k=1}^K [x_{\mathrm{Q}}]_k^{-2}
  \bigl(\frac{1}{n}\sum_{i=1}^n [x_i]_k^{-2}\bigr)^{-1}$ (`gaussianExpFamily_eerCoeff_eq`),
  which equals the arithmetic-mean formula $\frac{1}{2n}\sum_{k=1}^K \sum_{i=1}^n
  [x_i]_k^2 / [x_{\mathrm{Q}}]_k^2$ stated on line 338 when all demonstrations share a common
  scale vector (`gaussianExpFamily_eerCoeff_of_const_eq_arithMean`), and is strictly smaller in
  general (`gaussian_expFamilyEERCoeff_ne_arithMean_counterexample` in `MatrixProperties.lean`).

All declarations in this module are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2606_28926

open Filter Matrix MeasureTheory ProbabilityTheory Real Topology
open scoped BigOperators ContDiff ENNReal InnerProductSpace MatrixOrder NNReal

private lemma nonempty_of_isProbabilityMeasure {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) [IsProbabilityMeasure μ] : Nonempty Ω := by
  by_contra h
  rw [not_nonempty_iff] at h
  have h1 : μ Set.univ = 1 := measure_univ
  rw [Set.univ_eq_empty_iff.mpr h, measure_empty] at h1
  exact zero_ne_one h1

private lemma nonneg_of_hasBoundedScoreFourthMoment {K n : ℕ} [NeZero n]
    {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴] {P : ConditionalDensityFamily K 𝒳 𝒴}
    {αTrue : Fin K → ℝ} {x : Fin n → 𝒳} {c₄ : ℝ}
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄) : 0 ≤ c₄ := by
  have h0 := ((P.hasBoundedScoreFourthMoment_iff αTrue x c₄).mp hFourth ⟨0, NeZero.pos n⟩).2
  exact (integral_nonneg fun y_i ↦ pow_nonneg (vecNorm_nonneg _) 4).trans h0

private lemma integrable_sq_vecNorm_avgScore_of_hasScoreCovarianceFIM
    {K n : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴] (P : ConditionalDensityFamily K 𝒳 𝒴)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain) {x : Fin n → 𝒳}
    (hCov : P.HasScoreCovarianceFIM αTrue x) :
    Integrable (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2)
      (P.jointCondMeasure αTrue x) := by
  rw [show (fun y : Fin n → 𝒴 ↦ vecNorm (P.avgScore αTrue x y) ^ 2) =
      fun y ↦ ((n : ℝ) ^ 2)⁻¹ * vecNorm (∑ i : Fin n, P.score αTrue (x i) (y i)) ^ 2 from
    funext fun y ↦ by
      rw [P.avgScore_eq_inv_smul_sum_score, vecNorm_smul, abs_inv, Nat.abs_cast,
        mul_pow, inv_pow]]
  exact (P.integrable_sq_vecNorm_sum_score hαTrue hCov Finset.univ).const_mul _

private lemma tendsto_asymptotic_error_bound_zero (K : ℕ) (c₁ c₂ c₃ c₄ : ℝ) :
    Tendsto
      (fun n : ℕ ↦
        (1 / 2 : ℝ) * Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) *
          (((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
            (c₃ * (K : ℝ) ^ (1.5 : ℝ))) *
            Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ)))))
      atTop (nhds 0) := by
  have h1 : Tendsto (fun n : ℕ ↦ ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ))
      atTop (nhds (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + 0)) :=
    tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat c₄)
  have hsqrt1 : Tendsto
      (fun n : ℕ ↦ Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)))
      atTop (nhds (Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + 0))) :=
    (Real.continuous_sqrt.tendsto _).comp h1
  have h2 : Tendsto (fun n : ℕ ↦ c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ))) atTop (nhds 0) := by
    have hdiv := tendsto_const_div_atTop_nhds_zero_nat (c₁ * (K : ℝ) / c₂ ^ 2)
    refine hdiv.congr fun n ↦ ?_
    ring
  have hsqrt2 : Tendsto (fun n : ℕ ↦ Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ))))
      atTop (nhds 0) := by
    have hcomp := (Real.continuous_sqrt.tendsto 0).comp h2
    rwa [Real.sqrt_zero] at hcomp
  have hL : Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) *
      Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)))
      atTop (nhds ((1 / 2 : ℝ) *
        Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + 0))) :=
    hsqrt1.const_mul (1 / 2 : ℝ)
  have hR : Tendsto (fun n : ℕ ↦
      ((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) * (c₃ * (K : ℝ) ^ (1.5 : ℝ))) *
        Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ))))
      atTop (nhds (((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
        (c₃ * (K : ℝ) ^ (1.5 : ℝ))) * 0)) :=
    hsqrt2.const_mul _
  simpa only [mul_zero] using hL.mul hR

/-! ### Part 1: Theorem 1 — General Parametric Asymptotic EER -/

namespace ConditionalDensityFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

private lemma abs_mul_eer_sub_eerCoeff_le_core (P : ConditionalDensityFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : P.HasBoundedFIM xQ x c₁) (hH : P.HasHessianSingularValueLowerBound x c₂)
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)} (hMeas : Measurable αMLE)
    (hMLE : ∀ y : Fin n → 𝒴, P.IsMLE x y (αMLE y))
    (hJQ_psd : (P.fim αTrue xQ).PosSemidef)
    (hKL_int : Integrable (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ)
      (P.jointCondMeasure αTrue x))
    (hKL_taylor : ∀ y : Fin n → 𝒴, ∃ Q₁ : Matrix (Fin K) (Fin K) ℝ, Q₁.IsSymm ∧
      P.condKLDiv αTrue (αMLE y) xQ =
        (1 / 2 : ℝ) * ((αMLE y - αTrue) ⬝ᵥ (Q₁ *ᵥ (αMLE y - αTrue))) ∧
      frobeniusNorm (Q₁ - P.fim αTrue xQ) ≤
        c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue)) :
    |(n : ℝ) * P.eer αTrue αMLE xQ x - P.eerCoeff αTrue xQ x| ≤
      (1 / 2 : ℝ) * Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) *
        (((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
          (c₃ * (K : ℝ) ^ (1.5 : ℝ))) *
          Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ)))) := by
  obtain ⟨hc₁, hFIM_Q, _⟩ := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  obtain ⟨hc₂, hH_lb⟩ := (P.hasHessianSingularValueLowerBound_iff x c₂).mp hH
  obtain ⟨hc₃, _, _⟩ := (P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird
  have hc₄ : 0 ≤ c₄ := nonneg_of_hasBoundedScoreFourthMoment hFourth
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hn_ne : (n : ℝ) ≠ 0 := hn_pos.ne'
  let μ := P.jointCondMeasure αTrue x
  have hInt_inv := P.integrable_inv_sampleNegHessian_mul_sampleScoreGram_mul_inv
    hOpen hαTrue hH hCov hSmooth
  have hInt_tr : Integrable (fun y : Fin n → 𝒴 ↦
      ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
        (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ).trace) μ := by
    simp_rw [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
    exact integrable_finsetSum Finset.univ fun j _ ↦
      integrable_finsetSum Finset.univ fun k _ ↦ (hInt_inv j k).mul_const (P.fim αTrue xQ k j)
  have hdiff_eq : (n : ℝ) * P.eer αTrue αMLE xQ x - P.eerCoeff αTrue xQ x =
      (1 / 2 : ℝ) * ∫ y : Fin n → 𝒴,
        (2 * (n : ℝ) * P.condKLDiv αTrue (αMLE y) xQ -
          ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
            (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ).trace) ∂μ := by
    rw [P.eer_def, P.eerCoeff_eq_half_integral_trace αTrue xQ x hInt_inv,
      integral_sub (hKL_int.const_mul (2 * (n : ℝ))) hInt_tr, integral_const_mul,
      mul_sub, ← mul_assoc]
    ring
  set C_L : ℝ :=
    (1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) * (c₃ * (K : ℝ) ^ (1.5 : ℝ))
  have hCL_nonneg : 0 ≤ C_L := by
    dsimp only [C_L]
    exact mul_nonneg (by positivity) (mul_nonneg hc₃ (Real.rpow_nonneg (Nat.cast_nonneg K) _))
  have hJQ_frob : frobeniusNorm (P.fim αTrue xQ) ≤ Real.sqrt (K : ℝ) * c₁ :=
    frobeniusNorm_le_sqrt_card_mul_of_posSemidef_sub hJQ_psd (hFIM_Q αTrue hαTrue) hc₁.le
  have hpoint : ∀ y : Fin n → 𝒴,
      |2 * (n : ℝ) * P.condKLDiv αTrue (αMLE y) xQ -
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹ * P.fim αTrue xQ).trace| ≤
        frobeniusNorm (P.sampleScoreGram αTrue x y) * (C_L * vecNorm (αMLE y - αTrue)) := by
    intro y
    obtain ⟨hStar_mem, _⟩ := (P.isMLE_iff x y (αMLE y)).mp (hMLE y)
    obtain ⟨Q₁, hQ₁_symm, hKL_quad, hQ₁_bound⟩ := hKL_taylor y
    let H₁ := P.avgIntegralHessian x y (αMLE y) αTrue
    let H₀ := P.avgHessian αTrue x y
    let Q₀ := P.fim αTrue xQ
    let M := P.sampleScoreGram αTrue x y
    have havgLogLik_c2 :
        ContDiffOn ℝ 2 (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) P.paramDomain := by
      rw [show (fun β ↦ (n : ℝ)⁻¹ * P.jointLogLikelihood β x y) =
          fun β ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, P.logDensity β (x i) (y i) from
        funext fun β ↦ by rw [P.jointLogLikelihood_def]]
      exact (contDiffOn_const.mul (ContDiffOn.sum fun i _ ↦ hSmooth i (y i))).of_le (by decide)
    have hH₁_symm : H₁⁻¹.IsSymm := by
      dsimp only [H₁]
      rw [P.avgIntegralHessian_def]
      exact (isSymm_integralHessian hOpen hConv havgLogLik_c2 hStar_mem hαTrue).inv
    have hT1 : 2 * (n : ℝ) * P.condKLDiv αTrue (αMLE y) xQ = (M * (H₁⁻¹ * Q₁ * H₁⁻¹)).trace := by
      have hsub := P.sub_eq_inv_avgIntegralHessian_mulVec_avgScore hOpen (fun i ↦ hSmooth i (y i))
        hConv hαTrue (hMLE y) hH
      have htr0 := trace_mul_vecMulVec_mul_mul_of_isSymm (P.avgScore αTrue x y) hH₁_symm Q₁
      rw [hQ₁_symm.eq] at htr0
      have hquad : (αMLE y - αTrue) ⬝ᵥ (Q₁ *ᵥ (αMLE y - αTrue)) =
          (H₁⁻¹ * Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y) *
            H₁⁻¹ * Q₁).trace := by
        rw [← neg_sub αTrue (αMLE y), Matrix.mulVec_neg, dotProduct_neg, neg_dotProduct,
          neg_neg, hsub, ← htr0]
      have hcomm :
          (H₁⁻¹ * Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y) *
            H₁⁻¹ * Q₁).trace =
          (Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y) *
            (H₁⁻¹ * Q₁ * H₁⁻¹)).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm H₁⁻¹
          (Matrix.vecMulVec (P.avgScore αTrue x y) (P.avgScore αTrue x y) * H₁⁻¹ * Q₁)
      rw [hKL_quad, hquad, hcomm]
      dsimp only [M]
      rw [P.sampleScoreGram_eq_smul_vecMulVec_avgScore αTrue x y, Matrix.smul_mul,
        Matrix.trace_smul, smul_eq_mul]
      ring
    have hT2 : ((P.sampleNegHessian αTrue x y)⁻¹ * M * (P.sampleNegHessian αTrue x y)⁻¹ *
        Q₀).trace = (M * (H₀⁻¹ * Q₀ * H₀⁻¹)).trace := by
      have hA : P.sampleNegHessian αTrue x y = -H₀ := by
        dsimp only [H₀]; rw [P.avgHessian_eq_neg_sampleNegHessian, neg_neg]
      rw [hA]
      have hcomm : ((-H₀)⁻¹ * M * (-H₀)⁻¹ * Q₀).trace = (M * ((-H₀)⁻¹ * Q₀ * (-H₀)⁻¹)).trace := by
        simpa only [Matrix.mul_assoc] using Matrix.trace_mul_comm (-H₀)⁻¹ (M * (-H₀)⁻¹ * Q₀)
      rw [hcomm, inv_neg_mul_mul_inv_neg]
    rw [hT1, hT2, ← Matrix.trace_sub, ← Matrix.mul_sub]
    have hstep1 := abs_trace_mul_le_frobeniusNorm_mul_frobeniusNorm M
      (H₁⁻¹ * Q₁ * H₁⁻¹ - H₀⁻¹ * Q₀ * H₀⁻¹)
    have hσ₁ : c₂ ≤ Matrix.minSingularValue H₁ :=
      P.le_minSingularValue_avgIntegralHessian hOpen (fun i ↦ hSmooth i (y i)) hConv hαTrue
        (hMLE y) hH
    have hσ₀ : c₂ ≤ Matrix.minSingularValue H₀ := hH_lb αTrue hαTrue y
    have hpert := frobeniusNorm_inv_mul_inv_sub_le_of_le_minSingularValue
      (Q₁ := Q₁) (Q₀ := Q₀) hc₂ hσ₁ hσ₀
    have hH_diff : frobeniusNorm (H₁ - H₀) ≤
        c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue) := by
      rw [vecNorm_sub_comm]
      exact P.frobeniusNorm_avgIntegralHessian_sub_avgHessian_le hOpen (fun i ↦ hSmooth i (y i))
        hConv hαTrue (hMLE y) hThird
    have hL_le : frobeniusNorm (H₁⁻¹ * Q₁ * H₁⁻¹ - H₀⁻¹ * Q₀ * H₀⁻¹) ≤
        C_L * vecNorm (αMLE y - αTrue) := by
      have ht1 : (1 / c₂ ^ 2) * frobeniusNorm (Q₁ - Q₀) ≤
          (1 / c₂ ^ 2) * (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue)) :=
        mul_le_mul_of_nonneg_left hQ₁_bound (by positivity)
      have ht2 : (2 * frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) ≤
          (2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
            (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue)) :=
        mul_le_mul (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hJQ_frob (by norm_num))
          (by positivity)) hH_diff (frobeniusNorm_nonneg _) (by positivity)
      calc frobeniusNorm (H₁⁻¹ * Q₁ * H₁⁻¹ - H₀⁻¹ * Q₀ * H₀⁻¹)
          ≤ (1 / c₂ ^ 2) * frobeniusNorm (Q₁ - Q₀) +
              (2 * frobeniusNorm Q₀ / c₂ ^ 3) * frobeniusNorm (H₁ - H₀) := hpert
        _ ≤ (1 / c₂ ^ 2) * (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue)) +
              (2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
                (c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αMLE y - αTrue)) := add_le_add ht1 ht2
        _ = C_L * vecNorm (αMLE y - αTrue) := by dsimp only [C_L]; ring
    exact hstep1.trans (mul_le_mul_of_nonneg_left hL_le (frobeniusNorm_nonneg M))
  have hf2_int : Integrable (fun y : Fin n → 𝒴 ↦
      frobeniusNorm (P.sampleScoreGram αTrue x y) ^ 2) μ := by
    simp_rw [P.sq_frobeniusNorm_sampleScoreGram αTrue x]
    exact (P.integrable_pow_four_vecNorm_avgScore hαTrue hCov hFourth).const_mul ((n : ℝ) ^ 2)
  have hg2_int : Integrable (fun y : Fin n → 𝒴 ↦
      (C_L * vecNorm (αMLE y - αTrue)) ^ 2) μ := by
    simp_rw [mul_pow]
    exact (P.integrable_sq_vecNorm_sub_of_isMLE hOpen hConv hαTrue hH hCov hSmooth hMeas
      hMLE).const_mul (C_L ^ 2)
  have hg2_le : ∫ y : Fin n → 𝒴, (C_L * vecNorm (αMLE y - αTrue)) ^ 2 ∂μ ≤
      C_L ^ 2 * (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ))) := by
    simp_rw [mul_pow, integral_const_mul]
    exact mul_le_mul_of_nonneg_left
      (P.integral_sq_vecNorm_sub_le hOpen hConv hReg hαTrue hFIM hH hCov hSmooth αMLE hMLE)
      (sq_nonneg C_L)
  have hcs := abs_integral_le_sqrt_mul_sqrt
    (A := ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ))
    (B := C_L ^ 2 * (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ))))
    (by positivity) (by positivity) hpoint hf2_int hg2_int
    (P.integral_sq_frobeniusNorm_sampleScoreGram_le hReg hαTrue hFIM hCov hFourth) hg2_le
  rw [Real.sqrt_mul (sq_nonneg C_L), Real.sqrt_sq hCL_nonneg] at hcs
  rw [hdiff_eq, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
  exact (mul_le_mul_of_nonneg_left hcs (by positivity)).trans_eq (by ring)

/-- Quantitative finite-$n$ $O(1/\sqrt{n})$ error bound for the scaled expected excessive risk
$n\,\mathrm{EER}(x_{\mathrm{Q}}; x^n)$ around $r(x_{\mathrm{Q}}; x^n)$ for general parametric
conditional distributions under Assumptions 1–5 and Bartlett's second identity. -/
theorem abs_mul_eer_sub_eerCoeff_le (P : ConditionalDensityFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : P.HasBoundedFIM xQ x c₁) (hH : P.HasHessianSingularValueLowerBound x c₂)
    (hThird : P.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : P.HasBoundedScoreFourthMoment αTrue x c₄)
    (hCov : P.HasScoreCovarianceFIM αTrue x)
    (hSmoothQ : ∀ y_q : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y_q) P.paramDomain)
    (hSmooth : ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain)
    (hTrue_int : Integrable (fun y_q ↦ P.logDensity αTrue xQ y_q) (P.condMeasure αTrue xQ))
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y_q ↦ P.logDensityHessian αTrue xQ y_q j k) (P.condMeasure αTrue xQ))
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)} (hMeas : Measurable αMLE)
    (hMLE : ∀ y : Fin n → 𝒴, P.IsMLE x y (αMLE y)) :
    |(n : ℝ) * P.eer αTrue αMLE xQ x - P.eerCoeff αTrue xQ x| ≤
      (1 / 2 : ℝ) * Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) *
        (((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
          (c₃ * (K : ℝ) ^ (1.5 : ℝ))) *
          Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ)))) := by
  refine P.abs_mul_eer_sub_eerCoeff_le_core hOpen hConv hReg hαTrue hFIM hH hThird hFourth
    hCov hSmooth hMeas hMLE
    (P.posSemidef_fim_of_expectedLogDensity hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int
      hHessQ_int)
    (P.integrable_condKLDiv_of_isMLE hOpen hConv hReg hαTrue hFIM hH hThird hCov hFourth
      hSmoothQ hSmooth hTrue_int hHessQ_int hMeas hMLE)
    fun y ↦ ?_
  obtain ⟨hStar_mem, _⟩ := (P.isMLE_iff x y (αMLE y)).mp (hMLE y)
  obtain ⟨ξ, hξ, hKL⟩ := P.exists_memLineSegment_condKLDiv_eq_neg_half_hessian_expectedLogDensity
    hOpen hConv hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int hStar_mem
  refine ⟨-hessian (P.expectedLogDensity αTrue xQ) ξ, ?_, ?_, ?_⟩
  · exact (isSymm_hessian_of_contDiffOn hOpen ((P.contDiffOn_expectedLogDensity_three hOpen hConv
      hαTrue hThird hSmoothQ hReg hTrue_int hHessQ_int).of_le (by decide))
      (mem_of_memLineSegment hConv hαTrue hStar_mem hξ)).neg
  · rw [hKL, Matrix.neg_mulVec, dotProduct_neg]; ring
  · exact P.frobeniusNorm_neg_hessian_expectedLogDensity_sub_fim_le hOpen hConv hαTrue hThird
      hSmoothQ hReg hTrue_int hHessQ_int hStar_mem hξ

/-- **Theorem 1** (Section III, `\label{prop:asymptotics_general}`,
Eq. `\label{eq:asymptotic_eer}`): under Assumptions 1–5 (uniform across $n \ge 1$) and Bartlett's
second identity, the expected excessive risk decays at rate $r(x_{\mathrm{Q}}; x^n) / n$, i.e.
$$\lim_{n \to \infty} \bigl(n\,\mathrm{EER}(x_{\mathrm{Q}}; x^n) -
  r(x_{\mathrm{Q}}; x^n)\bigr) = 0.$$ -/
theorem tendsto_asymptotic_eer (P : ConditionalDensityFamily K 𝒳 𝒴)
    (hOpen : IsOpen P.paramDomain) (hConv : Convex ℝ P.paramDomain)
    (hReg : P.HasZeroMeanScore) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ P.paramDomain)
    (xQ : 𝒳) (x : ∀ n : ℕ, Fin n → 𝒳)
    (αMLE : ∀ n : ℕ, (Fin n → 𝒴) → (Fin K → ℝ)) {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : ∀ n : ℕ, 1 ≤ n → P.HasBoundedFIM xQ (x n) c₁)
    (hH : ∀ n : ℕ, 1 ≤ n → P.HasHessianSingularValueLowerBound (x n) c₂)
    (hThird : ∀ n : ℕ, 1 ≤ n → P.HasBoundedThirdPartialDeriv xQ (x n) c₃)
    (hFourth : ∀ n : ℕ, 1 ≤ n → P.HasBoundedScoreFourthMoment αTrue (x n) c₄)
    (hCov : ∀ n : ℕ, 1 ≤ n → P.HasScoreCovarianceFIM αTrue (x n))
    (hSmoothQ : ∀ y_q : 𝒴, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y_q) P.paramDomain)
    (hSmooth : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n, ∀ y_i : 𝒴,
      ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x n i) y_i) P.paramDomain)
    (hTrue_int : Integrable (fun y_q ↦ P.logDensity αTrue xQ y_q) (P.condMeasure αTrue xQ))
    (hHessQ_int : ∀ j k : Fin K,
      Integrable (fun y_q ↦ P.logDensityHessian αTrue xQ y_q j k) (P.condMeasure αTrue xQ))
    (hMeas : ∀ n : ℕ, 1 ≤ n → Measurable (αMLE n))
    (hMLE : ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → 𝒴, P.IsMLE (x n) y (αMLE n y)) :
    Tendsto
      (fun n : ℕ ↦ (n : ℝ) * P.eer αTrue (αMLE n) xQ (x n) - P.eerCoeff αTrue xQ (x n))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_asymptotic_error_bound_zero K c₁ c₂ c₃ c₄)
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  rw [Real.norm_eq_abs]
  exact P.abs_mul_eer_sub_eerCoeff_le hOpen hConv hReg hαTrue (hFIM n hn) (hH n hn)
    (hThird n hn) (hFourth n hn) (hCov n hn) hSmoothQ (hSmooth n hn) hTrue_int hHessQ_int
    (hMeas n hn) (hMLE n hn)

end ConditionalDensityFamily

export ConditionalDensityFamily (abs_mul_eer_sub_eerCoeff_le tendsto_asymptotic_eer)

/-! ### Part 2: Exponential-Family EER Coefficient Identity and Corollary 1 -/

namespace ConditionalExponentialFamily

variable {K : ℕ} {𝒳 𝒴 : Type*} [MeasurableSpace 𝒴]

/-- Automatic Bartlett second identity (`HasScoreCovarianceFIM`) for every conditional exponential
family on its parameter domain. -/
theorem hasScoreCovarianceFIM_toConditionalDensityFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) (x : Fin n → 𝒳) :
    E.toConditionalDensityFamily.HasScoreCovarianceFIM αTrue x := by
  rw [ConditionalDensityFamily.hasScoreCovarianceFIM_iff]
  refine ⟨fun i k ↦ ?_, fun i j k ↦ ?_, fun i j k ↦ ?_⟩
  · exact ((ConditionalDensityFamily.hasZeroMeanScore_iff _).mp
      E.hasZeroMeanScore_toConditionalDensityFamily (x i) αTrue
      (by rwa [toConditionalDensityFamily_paramDomain]) k).1
  · rw [toConditionalDensityFamily_condMeasure]
    exact E.integrable_score_mul_score_condMeasure hα (x i) j k
  · rw [toConditionalDensityFamily_condMeasure]
    exact E.integral_score_mul_score_eq_fim hα (x i) j k

/-- For a conditional exponential family, the sample negative Hessian $A_n$ is deterministic and
equals the average demonstration Fisher information matrix $\bar{J}(\alpha; x^n)$. -/
theorem sampleNegHessian_eq_avgDemFIM (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : Fin n → 𝒳) (y : Fin n → 𝒴) :
    E.toConditionalDensityFamily.sampleNegHessian α x y =
      E.toConditionalDensityFamily.avgDemFIM α x := by
  ext j k
  rw [ConditionalDensityFamily.sampleNegHessian_apply, ConditionalDensityFamily.avgHessian_apply,
    ConditionalDensityFamily.avgDemFIM_apply]
  simp_rw [E.logDensityHessian_toConditionalDensityFamily hα, Matrix.neg_apply,
    Finset.sum_neg_distrib, mul_neg, neg_neg, E.fim_toConditionalDensityFamily hα]

/-- Positive semidefiniteness of the average demonstration Fisher information matrix
$\bar{J}(\alpha; x^n)$ for a conditional exponential family. -/
theorem posSemidef_avgDemFIM (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) (x : Fin n → 𝒳) :
    (E.toConditionalDensityFamily.avgDemFIM α x).PosSemidef := by
  rw [ConditionalDensityFamily.avgDemFIM_def, Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, fun v ↦ ?_⟩
  · rw [Matrix.IsHermitian, Matrix.conjTranspose_smul, star_trivial, Matrix.conjTranspose_sum]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    exact (E.posSemidef_fim_toConditionalDensityFamily hα (x i)).isHermitian
  · rw [Matrix.smul_mulVec, dotProduct_smul, smul_eq_mul, Matrix.sum_mulVec, dotProduct_sum]
    refine mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg n)) (Finset.sum_nonneg fun i _ ↦ ?_)
    exact (E.posSemidef_fim_toConditionalDensityFamily hα (x i)).dotProduct_mulVec_nonneg v

/-- Positive definiteness of the average demonstration Fisher information matrix
$\bar{J}(\alpha; x^n)$ under Assumption 3 for a conditional exponential family. -/
theorem posDef_avgDemFIM (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    {α : Fin K → ℝ} (hα : α ∈ E.paramDomain) {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂) :
    (E.toConditionalDensityFamily.avgDemFIM α x).PosDef := by
  obtain ⟨hc₂, hH_lb⟩ :=
    (ConditionalDensityFamily.hasHessianSingularValueLowerBound_iff _ _ _).mp hH
  have hprob := E.isProbabilityMeasure_condMeasure hα (x ⟨0, NeZero.pos n⟩)
  have hne : Nonempty 𝒴 := nonempty_of_isProbabilityMeasure (E.condMeasure α (x ⟨0, NeZero.pos n⟩))
  let y₀ : Fin n → 𝒴 := fun _ ↦ Classical.arbitrary 𝒴
  have hσ : c₂ ≤ Matrix.minSingularValue (E.toConditionalDensityFamily.avgDemFIM α x) := by
    rw [← E.sampleNegHessian_eq_avgDemFIM hα x y₀,
      ConditionalDensityFamily.minSingularValue_sampleNegHessian]
    exact hH_lb α (by rwa [toConditionalDensityFamily_paramDomain]) y₀
  have hpsd := E.posSemidef_avgDemFIM hα x
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  have hv_pos : 0 < vecNorm v ^ 2 := by
    have hv_ne : vecNorm v ≠ 0 := by
      intro h0
      exact hv (congrArg WithLp.ofLp (norm_eq_zero.mp h0))
    exact sq_pos_of_ne_zero hv_ne
  calc (0 : ℝ) < c₂ * vecNorm v ^ 2 := mul_pos hc₂ hv_pos
    _ ≤ Matrix.minSingularValue (E.toConditionalDensityFamily.avgDemFIM α x) * vecNorm v ^ 2 :=
      mul_le_mul_of_nonneg_right hσ (sq_nonneg _)
    _ ≤ star v ⬝ᵥ (E.toConditionalDensityFamily.avgDemFIM α x *ᵥ v) := by
      simpa only [star_trivial] using
        minSingularValue_mul_sq_vecNorm_le_dotProduct_mulVec_of_posSemidef hpsd v

/-- Reduction of the general EER coefficient $r(x_{\mathrm{Q}}; x^n)$ to `expFamilyEERCoeff`
whenever $\bar{J}(\alpha_{\mathrm{true}}; x^n)$ is positive definite. -/
theorem eerCoeff_eq_expFamilyEERCoeff_of_posDef (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) (xQ : 𝒳) {x : Fin n → 𝒳}
    (hPosDef : (E.toConditionalDensityFamily.avgDemFIM αTrue x).PosDef) :
    E.toConditionalDensityFamily.eerCoeff αTrue xQ x =
      expFamilyEERCoeff (E.toConditionalDensityFamily.fim αTrue xQ)
        (E.toConditionalDensityFamily.avgDemFIM αTrue x) := by
  let P := E.toConditionalDensityFamily
  let Jbar := P.avgDemFIM αTrue x
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hReg : P.HasZeroMeanScore := E.hasZeroMeanScore_toConditionalDensityFamily
  have hCov : P.HasScoreCovarianceFIM αTrue x :=
    E.hasScoreCovarianceFIM_toConditionalDensityFamily hα x
  have hentry : ∀ j k : Fin K,
      ∫ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹) j k ∂(P.jointCondMeasure αTrue x) = Jbar⁻¹ j k := by
    intro j k
    have hcongr : ∀ y : Fin n → 𝒴,
        ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
          (P.sampleNegHessian αTrue x y)⁻¹) j k =
        ∑ m : Fin K, ∑ l : Fin K,
          Jbar⁻¹ j l * (P.sampleScoreGram αTrue x y l m) * Jbar⁻¹ m k := by
      intro y
      have hneg : P.sampleNegHessian αTrue x y = Jbar :=
        E.sampleNegHessian_eq_avgDemFIM hα x y
      rw [hneg]
      simp only [Matrix.mul_apply, Finset.sum_mul]
    simp_rw [hcongr]
    rw [integral_finsetSum Finset.univ fun m _ ↦ integrable_finsetSum Finset.univ fun l _ ↦
      ((P.integrable_sampleScoreGram_apply hαP hCov l m).const_mul (Jbar⁻¹ j l)).mul_const
        (Jbar⁻¹ m k)]
    have hinner : ∀ m : Fin K,
        ∫ y : Fin n → 𝒴,
          (∑ l : Fin K, Jbar⁻¹ j l * P.sampleScoreGram αTrue x y l m * Jbar⁻¹ m k)
          ∂(P.jointCondMeasure αTrue x) =
        ∑ l : Fin K, Jbar⁻¹ j l * Jbar l m * Jbar⁻¹ m k := by
      intro m
      rw [integral_finsetSum Finset.univ fun l _ ↦
        ((P.integrable_sampleScoreGram_apply hαP hCov l m).const_mul (Jbar⁻¹ j l)).mul_const
          (Jbar⁻¹ m k)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      rw [integral_mul_const, integral_const_mul,
        P.integral_sampleScoreGram_apply hReg hαP hCov l m]
    simp_rw [hinner]
    have hmul : (∑ m : Fin K, ∑ l : Fin K, Jbar⁻¹ j l * Jbar l m * Jbar⁻¹ m k) =
        (Jbar⁻¹ * Jbar * Jbar⁻¹) j k := by
      simp only [Matrix.mul_apply, Finset.sum_mul]
    rw [hmul, Matrix.nonsing_inv_mul Jbar (isUnit_iff_ne_zero.mpr hPosDef.det_pos.ne'),
      Matrix.one_mul]
  rw [ConditionalDensityFamily.eerCoeff_def, expFamilyEERCoeff_def]
  have hmat : Matrix.of (fun j k ↦ ∫ y : Fin n → 𝒴,
      ((P.sampleNegHessian αTrue x y)⁻¹ * P.sampleScoreGram αTrue x y *
        (P.sampleNegHessian αTrue x y)⁻¹) j k ∂(P.jointCondMeasure αTrue x)) = Jbar⁻¹ := by
    ext j k; exact hentry j k
  rw [hmat, Matrix.trace_mul_comm]

/-- Exponential-family EER coefficient identity (Section III,
`\label{eq:coefficient_exp_family}`): under Assumption 3,
$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\bigl\{
J(\underline{\alpha}_{\mathrm{true}}; x_{\mathrm{Q}})\,
\bar{J}(\underline{\alpha}_{\mathrm{true}}; x^n)^{-1}\bigr\}$. -/
theorem eerCoeff_eq_expFamilyEERCoeff (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) (xQ : 𝒳) {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂) :
    E.toConditionalDensityFamily.eerCoeff αTrue xQ x =
      expFamilyEERCoeff (E.toConditionalDensityFamily.fim αTrue xQ)
        (E.toConditionalDensityFamily.avgDemFIM αTrue x) :=
  E.eerCoeff_eq_expFamilyEERCoeff_of_posDef hα xQ (E.posDef_avgDemFIM hα hH)

/-- Explicit log-partition Hessian form of Eq. `\label{eq:coefficient_exp_family}`:
$$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\Bigl\{\nabla^2 b(\underline{\alpha},
  x_{\mathrm{Q}})\Bigl(\frac{1}{n}\sum_{i=1}^n \nabla^2 b(\underline{\alpha}, x_i)\Bigr)^{-1}
  \Bigr\}.$$ -/
theorem eerCoeff_eq_half_trace_hessian_logPartition (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) (xQ : 𝒳)
    {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂) :
    E.toConditionalDensityFamily.eerCoeff αTrue xQ x =
      (1 / 2 : ℝ) *
        (hessian (fun α' ↦ E.logPartition α' xQ) αTrue *
          ((n : ℝ)⁻¹ • ∑ i : Fin n, hessian (fun α' ↦ E.logPartition α' (x i)) αTrue)⁻¹).trace := by
  rw [E.eerCoeff_eq_expFamilyEERCoeff hα xQ hH, expFamilyEERCoeff_def,
    ConditionalDensityFamily.avgDemFIM_def, E.fim_toConditionalDensityFamily hα xQ]
  simp_rw [E.fim_toConditionalDensityFamily hα]

private lemma exists_kl_taylor_expFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (hConv : Convex ℝ E.paramDomain) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₃ : ℝ}
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    {αEst : Fin K → ℝ} (hαEst : αEst ∈ E.paramDomain) :
    ∃ Q₁ : Matrix (Fin K) (Fin K) ℝ, Q₁.IsSymm ∧
      E.toConditionalDensityFamily.condKLDiv αTrue αEst xQ =
        (1 / 2 : ℝ) * ((αEst - αTrue) ⬝ᵥ (Q₁ *ᵥ (αEst - αTrue))) ∧
      frobeniusNorm (Q₁ - E.toConditionalDensityFamily.fim αTrue xQ) ≤
        c₃ * (K : ℝ) ^ (1.5 : ℝ) * vecNorm (αEst - αTrue) := by
  obtain ⟨hc₃, h3Q, _⟩ :=
    (ConditionalDensityFamily.hasBoundedThirdPartialDeriv_iff _ _ _ _).mp hThird
  have hprob := E.isProbabilityMeasure_condMeasure hαTrue xQ
  have hne : Nonempty 𝒴 := nonempty_of_isProbabilityMeasure (E.condMeasure αTrue xQ)
  let y₀ : 𝒴 := Classical.arbitrary 𝒴
  have hb3 := E.contDiffOn_logPartition_three xQ
  have hseg : ∀ ζ, MemLineSegment αTrue αEst ζ → ζ ∈ E.paramDomain :=
    fun ζ hζ ↦ mem_of_memLineSegment hConv hαTrue hαEst hζ
  obtain ⟨ξ, hξ, hTaylor⟩ := exists_memLineSegment_taylor_second_order_of_segment
    (φ := fun α' ↦ E.logPartition α' xQ) (α₀ := αTrue) (α₁ := αEst)
    (fun ζ hζ ↦ diffAt_of_contDiffOn E.isOpen_paramDomain hb3 (hseg ζ hζ))
    (fun ζ hζ j ↦ diffAt_partialDeriv_of_contDiffOn E.isOpen_paramDomain hb3 j (hseg ζ hζ))
  refine ⟨hessian (fun α' ↦ E.logPartition α' xQ) ξ, ?_, ?_, ?_⟩
  · exact isSymm_hessian_of_contDiffOn E.isOpen_paramDomain (hb3.of_le (by decide)) (hseg ξ hξ)
  · rw [E.condKLDiv_toConditionalDensityFamily hαTrue hαEst xQ, hTaylor]
  · rw [E.fim_toConditionalDensityFamily hαTrue xQ]
    have hseg' : ∀ ζ, MemLineSegment αTrue ξ ζ → ζ ∈ E.paramDomain :=
      fun ζ hζ ↦ mem_of_memLineSegment hConv hαTrue (hseg ξ hξ) hζ
    have h3b : ∀ ζ, MemLineSegment αTrue ξ ζ → ∀ j k l : Fin K,
        |partialDeriv3 j k l (fun α' ↦ E.logPartition α' xQ) ζ| ≤ c₃ := by
      intro ζ hζ j k l
      have hζ_mem := hseg' ζ hζ
      rw [← abs_neg, ← E.partialDeriv3_toConditionalDensityFamily hζ_mem xQ y₀ j k l]
      exact h3Q ζ (by rwa [toConditionalDensityFamily_paramDomain]) y₀ j k l
    exact (frobeniusNorm_hessian_sub_le_of_segment hc₃
      (fun ζ hζ j k ↦ diffAt_partialDeriv2_of_contDiffOn E.isOpen_paramDomain hb3 j k (hseg' ζ hζ))
      h3b).trans (mul_le_mul_of_nonneg_left (vecNorm_sub_le_of_memLineSegment hξ)
        (mul_nonneg hc₃ (Real.rpow_nonneg (Nat.cast_nonneg K) _)))

private lemma integrable_condKLDiv_expFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ}
    (hConv : Convex ℝ E.paramDomain) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    Integrable (fun y : Fin n → 𝒴 ↦ E.toConditionalDensityFamily.condKLDiv αTrue (αMLE y) xQ)
      (E.toConditionalDensityFamily.jointCondMeasure αTrue x) := by
  let P := E.toConditionalDensityFamily
  have hαP : αTrue ∈ P.paramDomain := by rwa [toConditionalDensityFamily_paramDomain]
  have hOpenP : IsOpen P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact E.isOpen_paramDomain
  have hConvP : Convex ℝ P.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact hConv
  have := P.isProbabilityMeasure_jointCondMeasure hαP x
  obtain ⟨hc₁, hFIM_Q, _⟩ := (P.hasBoundedFIM_iff xQ x c₁).mp hFIM
  obtain ⟨hc₃, _, _⟩ := (P.hasBoundedThirdPartialDeriv_iff xQ x c₃).mp hThird
  have hCov : P.HasScoreCovarianceFIM αTrue x :=
    E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x
  have hMeas : Measurable αMLE := E.measurable_of_isMLE hConv hH hMLE
  have hmem_all : ∀ y, αMLE y ∈ E.paramDomain := fun y ↦ by
    have hm := ((P.isMLE_iff x y (αMLE y)).mp (hMLE y)).1
    rwa [toConditionalDensityFamily_paramDomain] at hm
  have hKL_meas : Measurable (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) := by
    rw [show (fun y : Fin n → 𝒴 ↦ P.condKLDiv αTrue (αMLE y) xQ) =
        fun y ↦ E.logPartition (αMLE y) xQ - E.logPartition αTrue xQ -
          ∑ k : Fin K, grad (fun α' ↦ E.logPartition α' xQ) αTrue k * (αMLE y k - αTrue k)
      from funext fun y ↦ E.condKLDiv_toConditionalDensityFamily hαTrue (hmem_all y) xQ]
    refine ((measurable_comp_of_continuousOn_open E.isOpen_paramDomain
      (E.contDiffOn_logPartition_three xQ).continuousOn hMeas hmem_all).sub measurable_const).sub ?_
    exact Finset.measurable_sum Finset.univ fun k _ ↦
      measurable_const.mul (((measurable_pi_apply k).comp hMeas).sub measurable_const)
  let C₂ : ℝ := (1 / 2 : ℝ) * c₁ * (c₂⁻¹) ^ 2
  let C₃ : ℝ := (1 / 2 : ℝ) * c₃ * (K : ℝ) ^ (1.5 : ℝ)
  refine (((integrable_sq_vecNorm_avgScore_of_hasScoreCovarianceFIM P hαP hCov).const_mul C₂).add
    (((integrable_const (1 : ℝ)).add ((P.integrable_pow_four_vecNorm_avgScore hαP hCov
      hFourth).const_mul ((c₂⁻¹) ^ 4))).const_mul C₃)).mono'
    hKL_meas.aestronglyMeasurable (ae_of_all _ fun y ↦ ?_)
  rw [Real.norm_of_nonneg (P.condKLDiv_nonneg αTrue (αMLE y) xQ)]
  simp only [Pi.add_apply]
  obtain ⟨Q₁, _, hKL, hQ₁_le⟩ :=
    E.exists_kl_taylor_expFamily hConv hαTrue hThird (hmem_all y)
  let v := αMLE y - αTrue
  let D := Q₁ - P.fim αTrue xQ
  have hv_le : vecNorm v ≤ c₂⁻¹ * vecNorm (P.avgScore αTrue x y) := by
    dsimp only [v]; rw [vecNorm_sub_comm]
    refine P.vecNorm_sub_le_inv_mul_vecNorm_avgScore hOpenP (fun i ↦ ?_) hConvP hαP (hMLE y) hH
    rw [toConditionalDensityFamily_paramDomain]
    exact E.contDiffOn_logDensity_three (x i) (y i)
  have hKL' : P.condKLDiv αTrue (αMLE y) xQ =
      (1 / 2 : ℝ) * (v ⬝ᵥ (P.fim αTrue xQ *ᵥ v)) + (1 / 2 : ℝ) * (v ⬝ᵥ (D *ᵥ v)) := by
    rw [hKL, show Q₁ = P.fim αTrue xQ + D by dsimp only [D]; abel,
      Matrix.add_mulVec, dotProduct_add, mul_add]
  have hterm1 : (1 / 2 : ℝ) * (v ⬝ᵥ (P.fim αTrue xQ *ᵥ v)) ≤
      C₂ * vecNorm (P.avgScore αTrue x y) ^ 2 := by
    have h1 := dotProduct_mulVec_le_of_posSemidef_sub (hFIM_Q αTrue hαP) v
    rw [show v ⬝ᵥ v = vecNorm v ^ 2 by
      rw [sq_vecNorm, dotProduct]; exact Finset.sum_congr rfl fun k _ ↦ by ring] at h1
    have h2 : vecNorm v ^ 2 ≤ (c₂⁻¹) ^ 2 * vecNorm (P.avgScore αTrue x y) ^ 2 :=
      (pow_le_pow_left₀ (vecNorm_nonneg _) hv_le 2).trans_eq (by ring)
    dsimp only [C₂]; nlinarith
  have hterm2 : (1 / 2 : ℝ) * (v ⬝ᵥ (D *ᵥ v)) ≤
      C₃ * (1 + (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4) := by
    have hquad_le : v ⬝ᵥ (D *ᵥ v) ≤ frobeniusNorm D * vecNorm v ^ 2 :=
      ((le_abs_self _).trans ((abs_dotProduct_le_vecNorm_mul_vecNorm v (D *ᵥ v)).trans
        (mul_le_mul_of_nonneg_left (vecNorm_mulVec_le_frobeniusNorm_mul_vecNorm D v)
          (vecNorm_nonneg v)))).trans_eq (by ring)
    have h34 : vecNorm v ^ 3 ≤ 1 + (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4 := by
      have h0 : 0 ≤ (vecNorm v - 1) ^ 2 * ((vecNorm v + 1 / 2) ^ 2 + 3 / 4) + vecNorm v := by
        have := vecNorm_nonneg v; positivity
      have h4 : vecNorm v ^ 4 ≤ (c₂⁻¹) ^ 4 * vecNorm (P.avgScore αTrue x y) ^ 4 :=
        (pow_le_pow_left₀ (vecNorm_nonneg _) hv_le 4).trans_eq (by ring)
      linarith
    exact ((mul_le_mul_of_nonneg_left (hquad_le.trans
      (mul_le_mul_of_nonneg_right hQ₁_le (sq_nonneg _))) (by positivity)).trans_eq
        (by dsimp only [C₃]; ring)).trans (mul_le_mul_of_nonneg_left h34 (by
          dsimp only [C₃]
          exact mul_nonneg (by positivity) (Real.rpow_nonneg (Nat.cast_nonneg K) _)))
  rw [hKL']; exact add_le_add hterm1 hterm2

/-- Quantitative finite-$n$ $O(1/\sqrt{n})$ error bound for the scaled expected excessive risk
around `expFamilyEERCoeff` for a conditional exponential family, requiring only convexity of
$\mathcal{A}$, Assumptions 2–5, and `IsMLE`. -/
theorem abs_mul_eer_sub_expFamilyEERCoeff_le (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] (hConv : Convex ℝ E.paramDomain)
    {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    {xQ : 𝒳} {x : Fin n → 𝒳} {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : E.toConditionalDensityFamily.HasBoundedFIM xQ x c₁)
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hThird : E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ x c₃)
    (hFourth : E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue x c₄)
    {αMLE : (Fin n → 𝒴) → (Fin K → ℝ)}
    (hMLE : ∀ y : Fin n → 𝒴, E.toConditionalDensityFamily.IsMLE x y (αMLE y)) :
    |(n : ℝ) * E.toConditionalDensityFamily.eer αTrue αMLE xQ x -
        expFamilyEERCoeff (E.toConditionalDensityFamily.fim αTrue xQ)
          (E.toConditionalDensityFamily.avgDemFIM αTrue x)| ≤
      (1 / 2 : ℝ) * Real.sqrt (((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2 + c₄ / (n : ℝ)) *
        (((1 / c₂ ^ 2 + 2 * (Real.sqrt (K : ℝ) * c₁) / c₂ ^ 3) *
          (c₃ * (K : ℝ) ^ (1.5 : ℝ))) *
          Real.sqrt (c₁ * (K : ℝ) / (c₂ ^ 2 * (n : ℝ)))) := by
  have hOpenP : IsOpen E.toConditionalDensityFamily.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact E.isOpen_paramDomain
  have hConvP : Convex ℝ E.toConditionalDensityFamily.paramDomain := by
    rw [toConditionalDensityFamily_paramDomain]; exact hConv
  rw [← E.eerCoeff_eq_expFamilyEERCoeff hαTrue xQ hH]
  refine E.toConditionalDensityFamily.abs_mul_eer_sub_eerCoeff_le_core
    hOpenP hConvP E.hasZeroMeanScore_toConditionalDensityFamily
    (by rwa [toConditionalDensityFamily_paramDomain]) hFIM hH hThird hFourth
    (E.hasScoreCovarianceFIM_toConditionalDensityFamily hαTrue x)
    (fun i y_i ↦ by
      rw [toConditionalDensityFamily_paramDomain]
      exact E.contDiffOn_logDensity_three (x i) y_i)
    (E.measurable_of_isMLE hConv hH hMLE) hMLE
    (E.posSemidef_fim_toConditionalDensityFamily hαTrue xQ)
    (E.integrable_condKLDiv_expFamily hConv hαTrue hFIM hH hThird hFourth hMLE)
    fun y ↦ E.exists_kl_taylor_expFamily hConv hαTrue hThird ?_
  have hm := ((E.toConditionalDensityFamily.isMLE_iff x y (αMLE y)).mp (hMLE y)).1
  rwa [toConditionalDensityFamily_paramDomain] at hm

/-- **Corollary 1** (Section III, `\label{cor:decay_coeff_exp}`,
Eq. `\label{eq:coefficient_exp_family}`): for a conditional exponential family on a convex open
parameter domain satisfying Assumptions 2–5 uniformly across $n \ge 1$, the scaled expected
excessive risk converges to the closed-form exponential-family EER coefficient
$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2}\,\mathrm{tr}\bigl\{J(\underline{\alpha}; x_{\mathrm{Q}})
\bar{J}(\underline{\alpha}; x^n)^{-1}\bigr\}$. -/
theorem tendsto_asymptotic_eer_expFamily (E : ConditionalExponentialFamily K 𝒳 𝒴)
    (hConv : Convex ℝ E.paramDomain) {αTrue : Fin K → ℝ} (hαTrue : αTrue ∈ E.paramDomain)
    (xQ : 𝒳) (x : ∀ n : ℕ, Fin n → 𝒳)
    (αMLE : ∀ n : ℕ, (Fin n → 𝒴) → (Fin K → ℝ)) {c₁ c₂ c₃ c₄ : ℝ}
    (hFIM : ∀ n : ℕ, 1 ≤ n → E.toConditionalDensityFamily.HasBoundedFIM xQ (x n) c₁)
    (hH : ∀ n : ℕ, 1 ≤ n →
      E.toConditionalDensityFamily.HasHessianSingularValueLowerBound (x n) c₂)
    (hThird : ∀ n : ℕ, 1 ≤ n →
      E.toConditionalDensityFamily.HasBoundedThirdPartialDeriv xQ (x n) c₃)
    (hFourth : ∀ n : ℕ, 1 ≤ n →
      E.toConditionalDensityFamily.HasBoundedScoreFourthMoment αTrue (x n) c₄)
    (hMLE : ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → 𝒴,
      E.toConditionalDensityFamily.IsMLE (x n) y (αMLE n y)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * E.toConditionalDensityFamily.eer αTrue (αMLE n) xQ (x n) -
          expFamilyEERCoeff (E.toConditionalDensityFamily.fim αTrue xQ)
            (E.toConditionalDensityFamily.avgDemFIM αTrue (x n)))
      atTop (nhds 0) := by
  refine squeeze_zero_norm' ?_ (tendsto_asymptotic_error_bound_zero K c₁ c₂ c₃ c₄)
  refine Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  rw [Real.norm_eq_abs]
  exact E.abs_mul_eer_sub_expFamilyEERCoeff_le hConv hαTrue (hFIM n hn) (hH n hn)
    (hThird n hn) (hFourth n hn) (hMLE n hn)

/-! ### Part 3: Corollary 2 — Properties of the Exponential-Family EER Coefficient -/

/-- **Corollary 2(i)** (Section III, `\label{cor:coefficient_properties}`): monotonicity of the
exponential-family EER coefficient in the query Fisher information matrix. If
$J(\underline{\alpha}; x_{\mathrm{Q}}') \preceq J(\underline{\alpha}; x_{\mathrm{Q}})$, then
$r(x_{\mathrm{Q}}'; x^n) \le r(x_{\mathrm{Q}}; x^n)$. -/
theorem eerCoeff_mono_query_expFamily (E : ConditionalExponentialFamily K 𝒳 𝒴) {n : ℕ} [NeZero n]
    {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) {xQ xQ' : 𝒳} {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (h_le : (E.toConditionalDensityFamily.fim αTrue xQ -
      E.toConditionalDensityFamily.fim αTrue xQ').PosSemidef) :
    E.toConditionalDensityFamily.eerCoeff αTrue xQ' x ≤
      E.toConditionalDensityFamily.eerCoeff αTrue xQ x := by
  rw [E.eerCoeff_eq_expFamilyEERCoeff hα xQ' hH, E.eerCoeff_eq_expFamilyEERCoeff hα xQ hH]
  exact expFamilyEERCoeff_le_of_posDef_of_posSemidef_sub (E.posDef_avgDemFIM hα hH) h_le

/-- **Corollary 2(ii), lower bound** (Section III, `\label{cor:coefficient_properties}`): under the
determinant constraint
$\det(\bar{J}(\underline{\alpha}; x^n)) \le \det(J(\underline{\alpha}; x_{\mathrm{Q}}))$,
the exponential-family EER coefficient satisfies $r(x_{\mathrm{Q}}; x^n) \ge K / 2$. -/
theorem half_dim_le_eerCoeff_expFamily_of_det_le (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) {xQ : 𝒳}
    {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (hdet : (E.toConditionalDensityFamily.avgDemFIM αTrue x).det ≤
      (E.toConditionalDensityFamily.fim αTrue xQ).det) :
    (K : ℝ) / 2 ≤ E.toConditionalDensityFamily.eerCoeff αTrue xQ x := by
  rw [E.eerCoeff_eq_expFamilyEERCoeff hα xQ hH]
  exact half_dim_le_expFamilyEERCoeff_of_det_le
    (E.posSemidef_fim_toConditionalDensityFamily hα xQ) (E.posDef_avgDemFIM hα hH) hdet

/-- **Corollary 2(ii), equality attainment** (Section III, `\label{cor:coefficient_properties}`):
when the average demonstration FIM matches the query FIM,
$\bar{J}(\underline{\alpha}; x^n) = J(\underline{\alpha}; x_{\mathrm{Q}})$, the exponential-family
EER coefficient achieves the lower bound $r(x_{\mathrm{Q}}; x^n) = K / 2$. -/
theorem eerCoeff_expFamily_eq_half_dim_of_avgDemFIM_eq (E : ConditionalExponentialFamily K 𝒳 𝒴)
    {n : ℕ} [NeZero n] {αTrue : Fin K → ℝ} (hα : αTrue ∈ E.paramDomain) {xQ : 𝒳}
    {x : Fin n → 𝒳} {c₂ : ℝ}
    (hH : E.toConditionalDensityFamily.HasHessianSingularValueLowerBound x c₂)
    (heq : E.toConditionalDensityFamily.avgDemFIM αTrue x =
      E.toConditionalDensityFamily.fim αTrue xQ) :
    E.toConditionalDensityFamily.eerCoeff αTrue xQ x = (K : ℝ) / 2 := by
  rw [E.eerCoeff_eq_expFamilyEERCoeff hα xQ hH]
  exact expFamilyEERCoeff_eq_half_dim_of_eq (E.posDef_avgDemFIM hα hH) heq

end ConditionalExponentialFamily

export ConditionalExponentialFamily
  (hasScoreCovarianceFIM_toConditionalDensityFamily sampleNegHessian_eq_avgDemFIM
   posSemidef_avgDemFIM posDef_avgDemFIM eerCoeff_eq_expFamilyEERCoeff_of_posDef
   eerCoeff_eq_expFamilyEERCoeff eerCoeff_eq_half_trace_hessian_logPartition
   abs_mul_eer_sub_expFamilyEERCoeff_le tendsto_asymptotic_eer_expFamily
   eerCoeff_mono_query_expFamily half_dim_le_eerCoeff_expFamily_of_det_le
   eerCoeff_expFamily_eq_half_dim_of_avgDemFIM_eq)

/-! ### Part 4: Section III Gaussian Example and $K = 2$ Non-Vacuity Witness -/

private lemma posDef_gaussianExpFamily_avgDemFIM {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (x : Fin n → PosScaleVec K) :
    (gaussianExpFamily.toConditionalDensityFamily.avgDemFIM αTrue x).PosDef := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (NeZero.pos n)
  have hdiag : gaussianExpFamily.toConditionalDensityFamily.avgDemFIM αTrue x =
      Matrix.diagonal (fun k : Fin K ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) := by
    rw [gaussianExpFamily_avgDemFIM_eq]
    ext j k
    by_cases hjk : j = k
    · subst hjk; simp [gaussianDiagInvSq_apply_same, Matrix.sum_apply]
    · simp [gaussianDiagInvSq_apply_of_ne _ hjk, Matrix.sum_apply, hjk]
  rw [hdiag, Matrix.posDef_diagonal_iff]
  intro k
  exact mul_pos (inv_pos.mpr hn_pos) (sum_inv_sq_pos x k)

/-- Exact harmonic-mean formula for the EER coefficient of `gaussianExpFamily`
(Section III, Eq. `\label{eq:pdf_gauss}`):
$$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2} \sum_{k=1}^K [x_{\mathrm{Q}}]_k^{-2}
  \Bigl(\frac{1}{n} \sum_{i=1}^n [x_i]_k^{-2}\Bigr)^{-1}.$$ -/
theorem gaussianExpFamily_eerCoeff_eq {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x =
      (1 / 2 : ℝ) * ∑ k : Fin K,
        (xQ.val k)⁻¹ ^ 2 * ((n : ℝ)⁻¹ * ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹ := by
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  rw [gaussianExpFamily.eerCoeff_eq_expFamilyEERCoeff_of_posDef hmem xQ
      (posDef_gaussianExpFamily_avgDemFIM αTrue x),
    gaussianExpFamily_fim_eq, gaussianExpFamily_avgDemFIM_eq]
  exact expFamilyEERCoeff_gaussianDiagInvSq_eq xQ.val (x := fun i ↦ (x i).val)
    fun i k ↦ (x i).ne_zero k

/-- Exact non-asymptotic identity for the Gaussian model with `gaussianMLE`: for every $n \ge 1$,
$$\mathrm{EER}(x_{\mathrm{Q}}; x^n) = \frac{r(x_{\mathrm{Q}}; x^n)}{n}.$$ -/
theorem gaussianExpFamily_eer_eq_eerCoeff_div {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : Fin n → PosScaleVec K) :
    gaussianExpFamily.toConditionalDensityFamily.eer αTrue (gaussianMLE x) xQ x =
      gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x / (n : ℝ) := by
  have hn_ne : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne n)
  let P := (gaussianExpFamily (K := K)).toConditionalDensityFamily
  have hmemP : αTrue ∈ P.paramDomain := by
    rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain,
      gaussianExpFamily_paramDomain]
    exact Set.mem_univ αTrue
  have hReg : P.HasZeroMeanScore := gaussianExpFamily_hasZeroMeanScore
  have hCov : P.HasScoreCovarianceFIM αTrue x := gaussianExpFamily_hasScoreCovarianceFIM αTrue x
  rw [ConditionalDensityFamily.eer_def]
  simp_rw [gaussianExpFamily_condKLDiv_gaussianMLE x _ αTrue xQ]
  rw [integral_const_mul, integral_finsetSum Finset.univ fun k _ ↦ ?_]
  · rw [gaussianExpFamily_eerCoeff_eq, mul_div_assoc, Finset.sum_div]
    congr 1
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [integral_const_mul]
    have hsq : ∫ y : Fin n → Fin K → ℝ,
        (∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) ^ 2
        ∂(P.jointCondMeasure αTrue x) = ∑ i : Fin n, ((x i).val k)⁻¹ ^ 2 := by
      have hrewrite : (fun y : Fin n → Fin K → ℝ ↦
          (∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) ^ 2) =
          fun y ↦ (∑ i : Fin n, P.score αTrue (x i) (y i) k) *
            (∑ i : Fin n, P.score αTrue (x i) (y i) k) := by
        ext y; simp_rw [P, gaussianExpFamily_score_eq, sq]
      rw [hrewrite, P.integral_sum_score_mul_sum_score hReg hmemP hCov Finset.univ k k]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      dsimp only [P]
      rw [gaussianExpFamily_fim_eq, gaussianDiagInvSq_apply_same]
    rw [hsq]
    have hw_ne : (∑ i : Fin n, ((x i).val k)⁻¹ ^ 2) ≠ 0 := (sum_inv_sq_pos x k).ne'
    rw [mul_inv, inv_inv]
    field_simp [hn_ne, hw_ne]
  · have hint := P.integrable_sum_score_mul_sum_score hmemP hCov Finset.univ k k
    have hrewrite : (fun y : Fin n → Fin K → ℝ ↦
        (xQ.val k)⁻¹ ^ 2 * ((∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹) ^ 2 *
          (∑ i : Fin n, gaussianScore αTrue (x i).val (y i) k) ^ 2) =
        fun y ↦ ((xQ.val k)⁻¹ ^ 2 * ((∑ i : Fin n, ((x i).val k)⁻¹ ^ 2)⁻¹) ^ 2) *
          ((∑ i : Fin n, P.score αTrue (x i) (y i) k) *
            (∑ i : Fin n, P.score αTrue (x i) (y i) k)) := by
      ext y; simp_rw [P, gaussianExpFamily_score_eq, sq]
    rw [hrewrite]
    exact hint.const_mul _

/-- Asymptotic EER convergence for `gaussianExpFamily` under uniform scale bounds
$c_1^{-1/2} \le [x]_k \le c_2^{-1/2}$ (Section III, lines 329–339). -/
theorem gaussianExpFamily_tendsto_asymptotic_eer {K : ℕ} [NeZero K]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (x : ∀ n : ℕ, Fin n → PosScaleVec K)
    (αMLE : ∀ n : ℕ, (Fin n → Fin K → ℝ) → (Fin K → ℝ)) {c₁ c₂ : ℝ}
    (hc₂ : 0 < c₂) (hc₂₁ : c₂ < c₁)
    (hxQ : ∀ k : Fin K, c₁ ^ (-(1 / 2 : ℝ)) ≤ xQ.val k ∧ xQ.val k ≤ c₂ ^ (-(1 / 2 : ℝ)))
    (hx : ∀ n : ℕ, 1 ≤ n → ∀ i : Fin n, ∀ k : Fin K,
      c₁ ^ (-(1 / 2 : ℝ)) ≤ (x n i).val k ∧ (x n i).val k ≤ c₂ ^ (-(1 / 2 : ℝ)))
    (hMLE : ∀ n : ℕ, 1 ≤ n → ∀ y : Fin n → Fin K → ℝ,
      gaussianExpFamily.toConditionalDensityFamily.IsMLE (x n) y (αMLE n y)) :
    Tendsto
      (fun n : ℕ ↦
        (n : ℝ) * gaussianExpFamily.toConditionalDensityFamily.eer αTrue (αMLE n) xQ (x n) -
          gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ (x n))
      atTop (nhds 0) := by
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  have hconv : Convex ℝ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact convex_univ
  have hT := gaussianExpFamily.tendsto_asymptotic_eer_expFamily hconv hmem
    xQ x αMLE
    (c₁ := c₁) (c₂ := c₂) (c₃ := 0) (c₄ := ((K : ℝ) ^ 2 + 2 * (K : ℝ)) * c₁ ^ 2)
    (fun n hn ↦ by
      have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
      exact (gaussianExpFamily_joint_assumptions αTrue hc₂ hc₂₁ hxQ (hx n hn)).2.1)
    (fun n hn ↦ by
      have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
      exact (gaussianExpFamily_joint_assumptions αTrue hc₂ hc₂₁ hxQ (hx n hn)).2.2.1)
    (fun n hn ↦ by
      have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
      exact (gaussianExpFamily_joint_assumptions αTrue hc₂ hc₂₁ hxQ (hx n hn)).2.2.2.1)
    (fun n hn ↦ by
      have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
      exact (gaussianExpFamily_joint_assumptions αTrue hc₂ hc₂₁ hxQ (hx n hn)).2.2.2.2.1)
    hMLE
  refine hT.congr' (Filter.eventually_atTop.mpr ⟨1, fun n hn ↦ ?_⟩)
  have : NeZero n := ⟨Nat.pos_iff_ne_zero.mp hn⟩
  dsimp only
  rw [gaussianExpFamily.eerCoeff_eq_expFamilyEERCoeff_of_posDef hmem xQ
    (posDef_gaussianExpFamily_avgDemFIM αTrue (x n))]

/-- Equal-demonstration specialization of the Gaussian EER coefficient (matching Section III,
line 338 when all demonstrations share a common scale vector $x_i = x_0$):
$$r(x_{\mathrm{Q}}; x^n) = \frac{1}{2n} \sum_{k=1}^K \sum_{i=1}^n
  \frac{[x_i]_k^2}{[x_{\mathrm{Q}}]_k^2}.$$ -/
theorem gaussianExpFamily_eerCoeff_of_const_eq_arithMean {K n : ℕ} [NeZero n]
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) {x : Fin n → PosScaleVec K} {x₀ : PosScaleVec K}
    (hconst : ∀ i : Fin n, x i = x₀) :
    gaussianExpFamily.toConditionalDensityFamily.eerCoeff αTrue xQ x =
      (1 / (2 * (n : ℝ))) * ∑ k : Fin K, ∑ i : Fin n,
        (x i).val k ^ 2 / xQ.val k ^ 2 := by
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  rw [gaussianExpFamily.eerCoeff_eq_expFamilyEERCoeff_of_posDef hmem xQ
      (posDef_gaussianExpFamily_avgDemFIM αTrue x),
    gaussianExpFamily_fim_eq, gaussianExpFamily_avgDemFIM_eq]
  exact expFamilyEERCoeff_gaussianDiagInvSq_of_const xQ.val (x := fun i ↦ (x i).val)
    (x₀ := x₀.val) (fun i ↦ congrArg Subtype.val (hconst i)) (fun k ↦ x₀.ne_zero k)

private lemma integrable_gaussianExpFamily_logDensity {K : ℕ}
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) :
    Integrable (fun y_q ↦ gaussianExpFamily.toConditionalDensityFamily.logDensity αTrue xQ y_q)
      (gaussianExpFamily.toConditionalDensityFamily.condMeasure αTrue xQ) := by
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  have hprob := gaussianExpFamily.isProbabilityMeasure_condMeasure hmem xQ
  rw [ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
  have hlog : (fun y_q : Fin K → ℝ ↦
      gaussianExpFamily.toConditionalDensityFamily.logDensity αTrue xQ y_q) =
      fun y_q ↦ -((K : ℝ) * Real.log (Real.sqrt (2 * Real.pi)) +
          ∑ k : Fin K, Real.log (xQ.val k)) -
        (1 / 2 : ℝ) * ∑ k : Fin K,
          (xQ.val k) ^ 2 *
            (gaussianExpFamily.toConditionalDensityFamily.score αTrue xQ y_q k *
              gaussianExpFamily.toConditionalDensityFamily.score αTrue xQ y_q k) := by
    ext y_q
    rw [gaussianExpFamily_logDensity_eq, log_gaussianCondDensity_eq αTrue xQ.property y_q,
      gaussianBaseDensity_def, gaussianLogPartition_eq_sum]
    have hpi : 0 < Real.sqrt (2 * Real.pi) ^ K :=
      pow_pos (Real.sqrt_pos.mpr (mul_pos two_pos Real.pi_pos)) K
    rw [Real.log_mul (inv_ne_zero hpi.ne') (Real.exp_pos _).ne', Real.log_inv, Real.log_pow,
      Real.log_exp]
    have hdot_y : y_q ⬝ᵥ (gaussianDiagInvSq xQ.val *ᵥ y_q) =
        ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * y_q k ^ 2 := by
      rw [dotProduct_gaussianDiagInvSq_mulVec]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hdot_α : αTrue ⬝ᵥ gaussianEmbedding xQ.val y_q =
        ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * (αTrue k * y_q k) := by
      simp only [dotProduct, gaussianEmbedding_apply]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    have hscore_sum :
        ∑ k : Fin K, (xQ.val k) ^ 2 *
          (gaussianExpFamily.toConditionalDensityFamily.score αTrue xQ y_q k *
            gaussianExpFamily.toConditionalDensityFamily.score αTrue xQ y_q k) =
        ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * (y_q k - αTrue k) ^ 2 := by
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [gaussianExpFamily_score_eq, gaussianScore_apply]
      have hx_ne : xQ.val k ≠ 0 := xQ.ne_zero k
      field_simp [hx_ne]
    rw [hdot_y, hdot_α, hscore_sum]
    have hdiff_sum :
        -(1 / 2 : ℝ) * ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * y_q k ^ 2 +
            ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * (αTrue k * y_q k) -
          (1 / 2 : ℝ) * ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * αTrue k ^ 2 =
        -(1 / 2 : ℝ) * ∑ k : Fin K, (xQ.val k)⁻¹ ^ 2 * (y_q k - αTrue k) ^ 2 := by
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
        ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun k _ ↦ by ring
    linarith
  rw [hlog]
  refine (integrable_const _).sub ((integrable_finsetSum Finset.univ fun k _ ↦ ?_).const_mul _)
  exact (gaussianExpFamily.integrable_score_mul_score_condMeasure hmem xQ k k).const_mul
    ((xQ.val k) ^ 2)

private lemma integrable_gaussianExpFamily_logDensityHessian {K : ℕ}
    (αTrue : Fin K → ℝ) (xQ : PosScaleVec K) (j k : Fin K) :
    Integrable
      (fun y_q ↦ gaussianExpFamily.toConditionalDensityFamily.logDensityHessian αTrue xQ y_q j k)
      (gaussianExpFamily.toConditionalDensityFamily.condMeasure αTrue xQ) := by
  have hmem : αTrue ∈ (gaussianExpFamily (K := K)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  have hprob := gaussianExpFamily.isProbabilityMeasure_condMeasure hmem xQ
  simp_rw [gaussianExpFamily_logDensityHessian_eq, Matrix.neg_apply,
    ConditionalExponentialFamily.toConditionalDensityFamily_condMeasure]
  exact integrable_const _

/-- Concrete $K = 2$ non-vacuity witness on `gaussianExpFamily` simultaneously inhabiting every
hypothesis of Theorem 1 (including `hTrue_int` and `hHessQ_int`), Corollary 1, and Corollary 2
(with $x_{\mathrm{Q}} = (1, 1/2)$, $x_{\mathrm{Q}}' = (1, 1)$, and heterogeneous demonstrations
$x_0 = (1, 1)$, $x_1 = (1/2, 1)$ giving $J_{\mathrm{Q}} = \mathrm{diag}(1, 4)$,
$J_{\mathrm{Q}}' = \mathrm{diag}(1, 1) \preceq J_{\mathrm{Q}}$,
$\bar{J} = \mathrm{diag}(5/2, 1)$, $\det \bar{J} = 5/2 \le 4 = \det J_{\mathrm{Q}}$,
$r(x_{\mathrm{Q}}; x^2) = 11/5 \ge 1$, and $r(x_{\mathrm{Q}}'; x^2) \le r(x_{\mathrm{Q}}; x^2)$).
-/
theorem asymptoticEER_nonvacuity_witness_K2 (αTrue : Fin 2 → ℝ) :
    let P := (gaussianExpFamily (K := 2)).toConditionalDensityFamily
    let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
    let xQ' : PosScaleVec 2 := ⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩
    let x : Fin 2 → PosScaleVec 2 :=
      ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
        ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
    IsOpen P.paramDomain ∧
      Convex ℝ P.paramDomain ∧
      P.HasZeroMeanScore ∧
      αTrue ∈ P.paramDomain ∧
      P.HasBoundedFIM xQ x 4 ∧
      P.HasHessianSingularValueLowerBound x 1 ∧
      P.HasBoundedThirdPartialDeriv xQ x 0 ∧
      P.HasBoundedScoreFourthMoment αTrue x 128 ∧
      P.HasScoreCovarianceFIM αTrue x ∧
      (∀ y_q, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' xQ y_q) P.paramDomain) ∧
      (∀ i : Fin 2, ∀ y_i, ContDiffOn ℝ 3 (fun α' ↦ P.logDensity α' (x i) y_i) P.paramDomain) ∧
      Integrable (fun y_q ↦ P.logDensity αTrue xQ y_q) (P.condMeasure αTrue xQ) ∧
      (∀ j k : Fin 2,
        Integrable (fun y_q ↦ P.logDensityHessian αTrue xQ y_q j k) (P.condMeasure αTrue xQ)) ∧
      Measurable (gaussianMLE x) ∧
      (∀ y, P.IsMLE x y (gaussianMLE x y)) ∧
      (P.fim αTrue xQ - P.fim αTrue xQ').PosSemidef ∧
      (P.avgDemFIM αTrue x).det ≤ (P.fim αTrue xQ).det ∧
      P.eerCoeff αTrue xQ' x ≤ P.eerCoeff αTrue xQ x ∧
      (2 : ℝ) / 2 ≤ P.eerCoeff αTrue xQ x ∧
      P.eerCoeff αTrue xQ x = 11 / 5 := by
  dsimp only
  let P := (gaussianExpFamily (K := 2)).toConditionalDensityFamily
  let xQ : PosScaleVec 2 := ⟨![1, 1 / 2], fun k ↦ by fin_cases k <;> norm_num⟩
  let xQ' : PosScaleVec 2 := ⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩
  let x : Fin 2 → PosScaleVec 2 :=
    ![⟨![1, 1], fun k ↦ by fin_cases k <;> norm_num⟩,
      ⟨![1 / 2, 1], fun k ↦ by fin_cases k <;> norm_num⟩]
  have hmemE : αTrue ∈ (gaussianExpFamily (K := 2)).paramDomain := by
    rw [gaussianExpFamily_paramDomain]; exact Set.mem_univ αTrue
  have hmemP : αTrue ∈ P.paramDomain := by
    rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain]; exact hmemE
  have hjoint := gaussianExpFamily_joint_assumptions_witness αTrue
  obtain ⟨hReg, hFIM, hH, hThird, hFourth, hCov⟩ := hjoint
  have hOpen : IsOpen P.paramDomain := by
    rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain,
      gaussianExpFamily_paramDomain]
    exact isOpen_univ
  have hConv : Convex ℝ P.paramDomain := by
    rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain,
      gaussianExpFamily_paramDomain]
    exact convex_univ
  have hMeas : Measurable (gaussianMLE x) :=
    gaussianExpFamily.measurable_of_isMLE
      (by rw [gaussianExpFamily_paramDomain]; exact convex_univ) hH (isMLE_gaussianMLE x)
  have hDiff_psd : (P.fim αTrue xQ - P.fim αTrue xQ').PosSemidef := by
    have hdiag : P.fim αTrue xQ - P.fim αTrue xQ' =
        Matrix.diagonal (fun k : Fin 2 ↦ (xQ.val k)⁻¹ ^ 2 - (xQ'.val k)⁻¹ ^ 2) := by
      dsimp only [P]
      rw [gaussianExpFamily_fim_eq, gaussianExpFamily_fim_eq, gaussianDiagInvSq_def,
        gaussianDiagInvSq_def]
      ext j k
      by_cases hjk : j = k
      · subst hjk; simp
      · simp [hjk]
    rw [hdiag, Matrix.posSemidef_diagonal_iff]
    intro k; fin_cases k <;> norm_num [xQ, xQ']
  have hDet : (P.avgDemFIM αTrue x).det ≤ (P.fim αTrue xQ).det := by
    have hJQ_det : (P.fim αTrue xQ).det = 4 := by
      dsimp only [P]
      rw [gaussianExpFamily_fim_eq, gaussianDiagInvSq_def, Matrix.det_diagonal,
        Fin.prod_univ_two]
      norm_num [xQ]
    have hJbar_det : (P.avgDemFIM αTrue x).det = 5 / 2 := by
      have hdiag : P.avgDemFIM αTrue x =
          Matrix.diagonal (fun k : Fin 2 ↦ (2 : ℝ)⁻¹ * ∑ i : Fin 2, ((x i).val k)⁻¹ ^ 2) := by
        dsimp only [P]
        rw [gaussianExpFamily_avgDemFIM_eq]
        ext j k
        by_cases hjk : j = k
        · subst hjk; simp [gaussianDiagInvSq_apply_same]
        · simp [gaussianDiagInvSq_apply_of_ne _ hjk, hjk]
      rw [hdiag, Matrix.det_diagonal, Fin.prod_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num [x]
    rw [hJbar_det, hJQ_det]; norm_num
  have hMono : P.eerCoeff αTrue xQ' x ≤ P.eerCoeff αTrue xQ x :=
    gaussianExpFamily.eerCoeff_mono_query_expFamily hmemE hH hDiff_psd
  have hLower : (2 : ℝ) / 2 ≤ P.eerCoeff αTrue xQ x :=
    gaussianExpFamily.half_dim_le_eerCoeff_expFamily_of_det_le hmemE hH hDet
  have hVal : P.eerCoeff αTrue xQ x = 11 / 5 := by
    dsimp only [P]
    rw [gaussianExpFamily_eerCoeff_eq, Fin.sum_univ_two, Fin.sum_univ_two, Fin.sum_univ_two]
    norm_num [xQ, x]
  exact ⟨hOpen, hConv, hReg, hmemP, hFIM, hH, hThird, hFourth, hCov,
    fun y_q ↦ by
      rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain]
      exact gaussianExpFamily.contDiffOn_logDensity_three xQ y_q,
    fun i y_i ↦ by
      rw [ConditionalExponentialFamily.toConditionalDensityFamily_paramDomain]
      exact gaussianExpFamily.contDiffOn_logDensity_three (x i) y_i,
    integrable_gaussianExpFamily_logDensity αTrue xQ,
    fun j k ↦ integrable_gaussianExpFamily_logDensityHessian αTrue xQ j k,
    hMeas, isMLE_gaussianMLE x, hDiff_psd, hDet, hMono, hLower, hVal⟩

end Papers.arxiv_2606_28926

end
