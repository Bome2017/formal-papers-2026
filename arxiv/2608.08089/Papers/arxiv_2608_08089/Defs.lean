module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Srijan Chattopadhyay, Sifan Liu, and Snigdha Panigrahi, "On the optimality of antithetic
randomization for cross-validation", arXiv:2608.08089 (2026-08-08),
https://arxiv.org/abs/2608.08089. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (Section 5;
see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
and proofs translated and formalized in Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
public import TauCeti.Probability.Distributions.Gaussian.Independence
public import TauCeti.Probability.Exchangeability.Family

import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Independence
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Normal-Means Cross-Validation, Antithetic Randomization, and Regularity Assumptions

Core definitions, moment and MSE decompositions, train–test randomization schemes, regularity
hypotheses, control-variate adjustments, and non-vacuity witnesses for normal-means
cross-validation with exchangeable normal randomization.

## Main declarations

- **Prediction error & MSE decomposition**: `cvPredictionError`, `cvPredictionError_def`,
  `cvPredictionError_eq_risk_add`, `mse_eq_bias_sq_add_svar_add_rvar`.
- **Train–test folds & CV estimator**: `cvTrainFold`, `cvTrainFold_def`, `cvTrainFold_apply`,
  `measurable_cvTrainFold`, `cvTestFold`, `cvTestFold_def`, `cvTestFold_apply`,
  `measurable_cvTestFold`, `hasLaw_cvTrainFold`, `hasLaw_cvTestFold`,
  `indepFun_cvTrainFold_cvTestFold`, `cvEstimator`, `cvEstimator_def`, `cvEstimator_apply`,
  `measurable_cvEstimator`, `cvEstimator_eq`.
- **Exchangeable normal randomization**: `IsExchangeableNormalRandomization`,
  `isExchangeableNormalRandomization_iff`, `exchangeableFamily_fin_iff_perm`, `omegaBar`,
  `omegaBar_def`, `omegaBar_apply`, `measurable_omegaBar`, `covariance_coord_omegaBar`,
  `integral_omegaBar`, `integral_norm_sq_omegaBar`, `sum_omega_ae_eq_zero_of_rho_eq`,
  `sum_omega_ae_eq_zero_iff`.
- **Weak differentiability, piecewise smoothness & control variates**: `frobeniusSq`,
  `frobeniusSq_def`, `norm_toEuclideanLin_sq_le`, `norm_toEuclideanLin_mul_le`,
  `abs_dotProduct_mulVec_le`, `IsWeaklyDiffWithMoments`, `isWeaklyDiffWithMoments_iff`,
  `piecewiseSmoothEstimator`, `piecewiseSmoothEstimator_def`, `piecewiseSmoothEstimator_apply`,
  `measurable_piecewiseSmoothEstimator`, `IsPiecewiseSmoothComponents`,
  `isPiecewiseSmoothComponents_iff`, `IsPiecewiseSmooth`, `isPiecewiseSmooth_iff`,
  `cvControlVariateTerm`, `cvControlVariateTerm_def`, `cvControlVariateTerm_apply`,
  `cvControlVariate`, `cvControlVariate_def`, `cvControlVariate_apply`, `adjustedCvEstimator`,
  `adjustedCvEstimator_def`, `adjustedCvEstimator_apply`,
  `condExp_cvControlVariateTerm_ae_eq_zero`, `condExp_cvControlVariate_ae_eq_zero`.
- **Non-vacuity witnesses**: `witnessMeasure`, `witnessY`, `witnessOmega`,
  `isExchangeableNormalRandomization_witness`, `witnessEstimator`,
  `isWeaklyDiffWithMoments_witness`, `witness_nondegen`.

## Source correspondence

- `main.tex` (`arXiv:2608.08089`), Sections 2–5:
  - Eq.  and Section 2.1: `cvPredictionError`,
    `cvPredictionError_eq_risk_add`;
  - Eqs.  and : `cvTrainFold`, `cvTestFold`,
    `hasLaw_cvTrainFold`, `hasLaw_cvTestFold`, `indepFun_cvTrainFold_cvTestFold`, `cvEstimator`,
    `cvEstimator_eq`;
  - Assumption 2.1: `IsExchangeableNormalRandomization`,
    `omegaBar`, `covariance_coord_omegaBar`, `integral_norm_sq_omegaBar`,
    `sum_omega_ae_eq_zero_iff`;
  - Section 3 MSE decomposition: `mse_eq_bias_sq_add_svar_add_rvar`;
  - Assumption 3.1: `IsWeaklyDiffWithMoments`;
  - Eq.  and Assumption 5.1:
    `piecewiseSmoothEstimator`, `IsPiecewiseSmoothComponents`, `IsPiecewiseSmooth`;
  - Section 5.2 and Eq. : `cvControlVariateTerm`,
    `cvControlVariate`, `adjustedCvEstimator`, `condExp_cvControlVariate_ae_eq_zero`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Finset
open scoped MeasureTheory ProbabilityTheory ENNReal NNReal InnerProductSpace Matrix

namespace Papers.arxiv_2608_08089

/-! ### 1. Normal-Means Prediction Error and MSE Decomposition -/

section PredictionError

variable {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}

/-- Prediction error `𝔼[‖g(Y) - Ytilde‖²]` of an estimator `g` evaluated at an independent
copy `Ytilde` under measure `P`. -/
def cvPredictionError (P : Measure Ω) (Y Ytilde : Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ x, ‖g (Y x) - Ytilde x‖ ^ 2 ∂P

/-- Unfolding lemma for `cvPredictionError`. -/
theorem cvPredictionError_def (P : Measure Ω) (Y Ytilde : Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) :
    cvPredictionError P Y Ytilde g = ∫ x, ‖g (Y x) - Ytilde x‖ ^ 2 ∂P :=
  rfl

private lemma memLp_coord {E : Type*} [Fintype E] {X : Ω → EuclideanSpace ℝ E} {P : Measure Ω}
    (hX : MemLp X 2 P) (i : E) : MemLp (fun x ↦ X x i) 2 P := by
  simpa only [Function.comp_def, EuclideanSpace.coe_proj] using
    hX.continuousLinearMap_comp (𝕜 := ℝ) (EuclideanSpace.proj i)

private lemma integral_coord_eq_eval_integral {X : Ω → EuclideanSpace ℝ (Fin n)} {P : Measure Ω}
    (hX : Integrable X P) (i : Fin n) : ∫ x, X x i ∂P = (∫ x, X x ∂P) i := by
  simpa using (EuclideanSpace.proj (𝕜 := ℝ) i).integral_comp_comm hX

/-- When `Y` and `Ytilde` are independent `N(μ, σ² Iₙ)` vectors and `g` is measurable with
`g ∘ Y ∈ L²(P)`, the prediction error decomposes as the estimation risk `𝔼[‖g(Y) - μ‖²]`
plus the noise floor `n * σ²`. -/
theorem cvPredictionError_eq_risk_add {P : Measure Ω}
    {Y Ytilde : Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hYtilde : HasLaw Ytilde (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y Ytilde P)
    (hg_meas : Measurable g)
    (hg_memLp : MemLp (g ∘ Y) 2 P) :
    cvPredictionError P Y Ytilde g = (∫ x, ‖g (Y x) - μ‖ ^ 2 ∂P) + (n : ℝ) * σ ^ 2 := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hYt_lp : MemLp Ytilde 2 P := hYtilde.hasGaussianLaw.memLp_two
  have hYt_mean : ∫ x, Ytilde x ∂P = μ :=
    TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hYtilde
  let X₁ : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ g (Y x) - μ
  let X₂ : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ Ytilde x - μ
  have hX1 : MemLp X₁ 2 P := hg_memLp.sub (memLp_const μ)
  have hX2 : MemLp X₂ 2 P := hYt_lp.sub (memLp_const μ)
  have hsq1 : Integrable (fun x ↦ ‖X₁ x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX1.aestronglyMeasurable).1 hX1
  have hsq2 : Integrable (fun x ↦ ‖X₂ x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm hX2.aestronglyMeasurable).1 hX2
  have hX1i (i : Fin n) : MemLp (fun x ↦ X₁ x i) 2 P := memLp_coord hX1 i
  have hX2i (i : Fin n) : MemLp (fun x ↦ X₂ x i) 2 P := memLp_coord hX2 i
  have hint_prod (i : Fin n) : Integrable (fun x ↦ X₁ x i * X₂ x i) P :=
    (hX1i i).integrable_mul (hX2i i)
  have hcross_int : Integrable (fun x ↦ 2 * ⟪X₁ x, X₂ x⟫_ℝ) P := by
    have hsum_int : Integrable (fun x ↦ ∑ i : Fin n, X₁ x i * X₂ x i) P :=
      integrable_finsetSum Finset.univ fun i _ ↦ hint_prod i
    have heq : (fun x ↦ 2 * ⟪X₁ x, X₂ x⟫_ℝ) = fun x ↦ 2 * ∑ i : Fin n, X₁ x i * X₂ x i := by
      ext x
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
    rw [heq]
    exact hsum_int.const_mul 2
  have hcross_zero : ∫ x, 2 * ⟪X₁ x, X₂ x⟫_ℝ ∂P = 0 := by
    have hind_sub : IndepFun X₁ X₂ P :=
      hIndep.comp (measurable_id.sub_const μ |>.comp hg_meas) (measurable_id.sub_const μ)
    have hint_X2i (i : Fin n) : ∫ x, X₂ x i ∂P = 0 := by
      have h1 : ∫ x, X₂ x i ∂P = ∫ x, (Ytilde x i - μ i) ∂P := rfl
      rw [h1, integral_sub (memLp_coord hYt_lp i |>.integrable one_le_two) (integrable_const _),
        integral_coord_eq_eval_integral (hYt_lp.integrable one_le_two) i, hYt_mean,
        integral_const, probReal_univ, one_smul, sub_self]
    have hsum_zero : ∫ x, ⟪X₁ x, X₂ x⟫_ℝ ∂P = 0 := by
      have heq : (fun x ↦ ⟪X₁ x, X₂ x⟫_ℝ) = fun x ↦ ∑ i : Fin n, X₁ x i * X₂ x i := by
        ext x
        simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, mul_comm]
      rw [heq, integral_finsetSum Finset.univ fun i _ ↦ hint_prod i]
      refine Finset.sum_eq_zero fun i _ ↦ ?_
      have hind_i : IndepFun (fun x ↦ X₁ x i) (fun x ↦ X₂ x i) P :=
        hind_sub.comp (EuclideanSpace.proj i).continuous.measurable
          (EuclideanSpace.proj i).continuous.measurable
      change ∫ x, ((fun z ↦ X₁ z i) * (fun z ↦ X₂ z i)) x ∂P = 0
      rw [hind_i.integral_mul_eq_mul_integral (hX1i i).aestronglyMeasurable
        (hX2i i).aestronglyMeasurable]
      change (∫ x, X₁ x i ∂P) * (∫ x, X₂ x i ∂P) = 0
      rw [hint_X2i i, mul_zero]
    rw [integral_const_mul, hsum_zero, mul_zero]
  have hnoise : ∫ x, ‖X₂ x‖ ^ 2 ∂P = (n : ℝ) * σ ^ 2 := by
    have hmap : ∫ x, ‖Ytilde x - μ‖ ^ 2 ∂P =
        ∫ y, ‖y - μ‖ ^ 2 ∂(multivariateGaussian μ (σ ^ 2 • 1)) := by
      rw [← hYtilde.map_eq, integral_map hYtilde.aemeasurable (by fun_prop)]
    rw [show (fun x ↦ ‖X₂ x‖ ^ 2) = fun x ↦ ‖Ytilde x - μ‖ ^ 2 from rfl, hmap]
    have hm_lp : MemLp id 2 (multivariateGaussian μ (σ ^ 2 • 1)) := IsGaussian.memLp_two_id
    rw [TauCeti.integral_norm_sub_sq_eq_norm_integral_sub_sq_add_trace_covMatrix _ hm_lp μ,
      integral_id_multivariateGaussian, sub_self, norm_zero, sq, mul_zero, zero_add,
      TauCeti.Probability.covMatrix_multivariateGaussian μ hS]
    simp [Matrix.trace, Matrix.diag_apply]
  have hexp : (fun x ↦ ‖g (Y x) - Ytilde x‖ ^ 2) =
      fun x ↦ (‖X₁ x‖ ^ 2 - 2 * ⟪X₁ x, X₂ x⟫_ℝ) + ‖X₂ x‖ ^ 2 := by
    ext x
    have hsub : g (Y x) - Ytilde x = X₁ x - X₂ x := by simp [X₁, X₂]
    rw [hsub, norm_sub_sq_real]
  rw [cvPredictionError_def, hexp,
    integral_add (f := fun x ↦ ‖X₁ x‖ ^ 2 - 2 * ⟪X₁ x, X₂ x⟫_ℝ) (g := fun x ↦ ‖X₂ x‖ ^ 2)
      (hsq1.sub hcross_int) hsq2,
    integral_sub hsq1 hcross_int, hcross_zero, sub_zero, hnoise]

/-- Mean-squared-error decomposition of any square-integrable estimator `cv` around `pe`
given `Y`: `𝔼[(cv - pe)²] = (𝔼[cv] - pe)² + Var[𝔼[cv | Y]] + 𝔼[Var[cv | Y]]`. -/
theorem mse_eq_bias_sq_add_svar_add_rvar {γ : Type*} [MeasurableSpace γ]
    {P : Measure Ω} [IsProbabilityMeasure P] {Y : Ω → γ} (hY : Measurable Y)
    {cv : Ω → ℝ} (hcv : MemLp cv 2 P) (pe : ℝ) :
    ∫ x, (cv x - pe) ^ 2 ∂P =
      (∫ x, cv x ∂P - pe) ^ 2 +
        Var[P[cv | MeasurableSpace.comap Y inferInstance]; P] +
        ∫ x, Var[cv; P | MeasurableSpace.comap Y inferInstance] x ∂P := by
  let mcv : ℝ := ∫ x, cv x ∂P
  let d : Ω → ℝ := fun x ↦ cv x - mcv
  have hd_lp : MemLp d 2 P := hcv.sub (memLp_const mcv)
  have hd_sq : Integrable (fun x ↦ d x ^ 2) P := hd_lp.integrable_sq
  have hd_int : Integrable d P := hd_lp.integrable one_le_two
  have hd_mean : ∫ x, d x ∂P = 0 := by
    rw [show d = fun x ↦ cv x - mcv from rfl,
      integral_sub (hcv.integrable one_le_two) (integrable_const mcv),
      integral_const, probReal_univ, one_smul, sub_self]
  have hlin_int : Integrable (fun x ↦ 2 * (mcv - pe) * d x) P := hd_int.const_mul _
  have hsum_int : Integrable (fun x ↦ d x ^ 2 + 2 * (mcv - pe) * d x) P := hd_sq.add hlin_int
  have hexp : (fun x ↦ (cv x - pe) ^ 2) =
      fun x ↦ (d x ^ 2 + 2 * (mcv - pe) * d x) + (mcv - pe) ^ 2 := by
    ext x
    simp only [d]
    ring
  have hvar_mse : ∫ x, (cv x - pe) ^ 2 ∂P = (mcv - pe) ^ 2 + Var[cv; P] := by
    rw [hexp, integral_add (f := fun x ↦ d x ^ 2 + 2 * (mcv - pe) * d x)
        (g := fun _ ↦ (mcv - pe) ^ 2) hsum_int (integrable_const _),
      integral_add hd_sq hlin_int, integral_const_mul, hd_mean, mul_zero, add_zero,
      integral_const, probReal_univ, one_smul,
      ← variance_eq_integral hcv.aemeasurable]
    ring
  have htot := integral_condVarGiven_add_variance (μ := P) hY hcv
  rw [condVarGiven_def, condExpGiven_def] at htot
  linarith [hvar_mse, htot]

end PredictionError

/-! ### 2. Train–Test Folds and Cross-Validation Estimator -/

section TrainTestFolds

variable {Ω : Type*} {n K : ℕ}

/-- Randomized training fold `Y + √α • ω`. -/
def cvTrainFold (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ Y x + √α • ω x

/-- Unfolding lemma for `cvTrainFold`. -/
theorem cvTrainFold_def (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    cvTrainFold Y ω α = fun x ↦ Y x + √α • ω x :=
  rfl

/-- Pointwise evaluation of `cvTrainFold`. -/
@[simp, grind =]
theorem cvTrainFold_apply (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : Ω) :
    cvTrainFold Y ω α x = Y x + √α • ω x :=
  rfl

/-- Measurability of `cvTrainFold`. -/
@[fun_prop]
theorem measurable_cvTrainFold [MeasurableSpace Ω]
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable Y) (hω : Measurable ω) (α : ℝ) :
    Measurable (cvTrainFold Y ω α) :=
  hY.add (hω.const_smul (√α))

/-- Randomized test fold `Y - (√α)⁻¹ • ω`. -/
def cvTestFold (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ Y x - (√α)⁻¹ • ω x

/-- Unfolding lemma for `cvTestFold`. -/
theorem cvTestFold_def (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    cvTestFold Y ω α = fun x ↦ Y x - (√α)⁻¹ • ω x :=
  rfl

/-- Pointwise evaluation of `cvTestFold`. -/
@[simp, grind =]
theorem cvTestFold_apply (Y ω : Ω → EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : Ω) :
    cvTestFold Y ω α x = Y x - (√α)⁻¹ • ω x :=
  rfl

/-- Measurability of `cvTestFold`. -/
@[fun_prop]
theorem measurable_cvTestFold [MeasurableSpace Ω]
    {Y ω : Ω → EuclideanSpace ℝ (Fin n)} (hY : Measurable Y) (hω : Measurable ω) (α : ℝ) :
    Measurable (cvTestFold Y ω α) :=
  hY.sub (hω.const_smul (√α)⁻¹)

section FoldLaws

variable [MeasurableSpace Ω] {P : Measure Ω} {Y ω : Ω → EuclideanSpace ℝ (Fin n)}
  {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}

private lemma covariance_inner_linear_comb
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y ω P) (a₁ b₁ a₂ b₂ : ℝ)
    (u v : EuclideanSpace ℝ (Fin n)) :
    cov[fun x ↦ ⟪u, a₁ • Y x + b₁ • ω x⟫_ℝ,
        fun x ↦ ⟪v, a₂ • Y x + b₂ • ω x⟫_ℝ; P] =
      (a₁ * a₂ + b₁ * b₂) * σ ^ 2 * ⟪u, v⟫_ℝ := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have huY : MemLp (fun x ↦ ⟪u, Y x⟫_ℝ) 2 P :=
    (hY.hasGaussianLaw.map_fun (innerSL ℝ u)).memLp_two
  have huω : MemLp (fun x ↦ ⟪u, ω x⟫_ℝ) 2 P :=
    (hω.hasGaussianLaw.map_fun (innerSL ℝ u)).memLp_two
  have hvY : MemLp (fun x ↦ ⟪v, Y x⟫_ℝ) 2 P :=
    (hY.hasGaussianLaw.map_fun (innerSL ℝ v)).memLp_two
  have hvω : MemLp (fun x ↦ ⟪v, ω x⟫_ℝ) 2 P :=
    (hω.hasGaussianLaw.map_fun (innerSL ℝ v)).memLp_two
  have hcovY : cov[fun x ↦ ⟪u, Y x⟫_ℝ, fun x ↦ ⟪v, Y x⟫_ℝ; P] = σ ^ 2 * ⟪u, v⟫_ℝ := by
    have hmap : cov[fun x ↦ ⟪u, Y x⟫_ℝ, fun x ↦ ⟪v, Y x⟫_ℝ; P] =
        cov[fun y ↦ ⟪u, y⟫_ℝ, fun y ↦ ⟪v, y⟫_ℝ; multivariateGaussian μ (σ ^ 2 • 1)] := by
      rw [← hY.map_eq, covariance_map (by fun_prop) (by fun_prop) hY.aemeasurable]
      rfl
    rw [hmap, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.smul_mulVec, dotProduct_comm]
  have hcovω : cov[fun x ↦ ⟪u, ω x⟫_ℝ, fun x ↦ ⟪v, ω x⟫_ℝ; P] = σ ^ 2 * ⟪u, v⟫_ℝ := by
    have hmap : cov[fun x ↦ ⟪u, ω x⟫_ℝ, fun x ↦ ⟪v, ω x⟫_ℝ; P] =
        cov[fun y ↦ ⟪u, y⟫_ℝ, fun y ↦ ⟪v, y⟫_ℝ; multivariateGaussian 0 (σ ^ 2 • 1)] := by
      rw [← hω.map_eq, covariance_map (by fun_prop) (by fun_prop) hω.aemeasurable]
      rfl
    rw [hmap, ← covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covarianceBilin_multivariateGaussian hS]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.smul_mulVec, dotProduct_comm]
  have hcovYω : cov[fun x ↦ ⟪u, Y x⟫_ℝ, fun x ↦ ⟪v, ω x⟫_ℝ; P] = 0 :=
    (hIndep.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero huY hvω
  have hcovωY : cov[fun x ↦ ⟪u, ω x⟫_ℝ, fun x ↦ ⟪v, Y x⟫_ℝ; P] = 0 :=
    (hIndep.symm.comp (innerSL ℝ u).continuous.measurable
      (innerSL ℝ v).continuous.measurable).covariance_eq_zero huω hvY
  have hsplit1 : (fun x ↦ ⟪u, a₁ • Y x + b₁ • ω x⟫_ℝ) =
      (fun x ↦ a₁ * ⟪u, Y x⟫_ℝ) + (fun x ↦ b₁ * ⟪u, ω x⟫_ℝ) := by
    ext x
    simp [inner_add_right, real_inner_smul_right]
  have hsplit2 : (fun x ↦ ⟪v, a₂ • Y x + b₂ • ω x⟫_ℝ) =
      (fun x ↦ a₂ * ⟪v, Y x⟫_ℝ) + (fun x ↦ b₂ * ⟪v, ω x⟫_ℝ) := by
    ext x
    simp [inner_add_right, real_inner_smul_right]
  rw [hsplit1, hsplit2, covariance_add_left (huY.const_mul a₁) (huω.const_mul b₁)
      ((hvY.const_mul a₂).add (hvω.const_mul b₂)),
    covariance_add_right (huY.const_mul a₁) (hvY.const_mul a₂) (hvω.const_mul b₂),
    covariance_add_right (huω.const_mul b₁) (hvY.const_mul a₂) (hvω.const_mul b₂)]
  simp only [covariance_const_mul_left, covariance_const_mul_right,
    hcovY, hcovω, hcovYω, hcovωY]
  ring

private lemma hasLaw_linear_comb
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y ω P) (a b : ℝ) :
    HasLaw (fun x ↦ a • Y x + b • ω x)
      (multivariateGaussian (a • μ) (((a ^ 2 + b ^ 2) * σ ^ 2) • 1)) P := by
  have hP : IsProbabilityMeasure P := hY.isProbabilityMeasure
  let E := EuclideanSpace ℝ (Fin n)
  let L : E × E →L[ℝ] E := a • ContinuousLinearMap.fst ℝ E E + b • ContinuousLinearMap.snd ℝ E E
  have hPair : HasGaussianLaw (fun x ↦ (Y x, ω x)) P :=
    hIndep.hasGaussianLaw hY.hasGaussianLaw hω.hasGaussianLaw
  have hG : HasGaussianLaw (fun x ↦ a • Y x + b • ω x) P := by
    simpa [L, Function.comp_def] using hPair.map_fun L
  refine ⟨hG.aemeasurable, ?_⟩
  have hS : (((a ^ 2 + b ^ 2) * σ ^ 2) • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (mul_nonneg (add_nonneg (sq_nonneg a) (sq_nonneg b)) (sq_nonneg σ))
  have h_isG : IsGaussian (P.map (fun x ↦ a • Y x + b • ω x)) := hG.isGaussian_map
  apply IsGaussian.ext
  · have hY_int : Integrable Y P := hY.hasGaussianLaw.integrable
    have hω_int : Integrable ω P := hω.hasGaussianLaw.integrable
    have hmeanY : ∫ x, Y x ∂P = μ := TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hY
    have hmeanω : ∫ x, ω x ∂P = 0 := TauCeti.Probability.integral_of_hasLaw_multivariateGaussian hω
    rw [integral_map hG.aemeasurable aestronglyMeasurable_id]
    simp only [id_eq]
    rw [integral_id_multivariateGaussian,
      integral_add (f := fun x ↦ a • Y x) (g := fun x ↦ b • ω x) (hY_int.smul a) (hω_int.smul b),
      integral_smul, integral_smul, hmeanY, hmeanω, smul_zero, add_zero]
  · ext u v
    rw [covarianceBilin_apply_eq_cov IsGaussian.memLp_two_id,
      covariance_map (by fun_prop) (by fun_prop) hG.aemeasurable,
      covarianceBilin_multivariateGaussian hS]
    have hcov := covariance_inner_linear_comb hY hω hIndep a b a b u v
    simp only [Function.comp_def] at hcov ⊢
    rw [hcov]
    simp [EuclideanSpace.inner_eq_star_dotProduct, Matrix.smul_mulVec, sq, dotProduct_comm]

/-- Marginal Gaussian law of the randomized training fold `Y + √α • ω`. -/
theorem hasLaw_cvTrainFold {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y ω P) :
    HasLaw (cvTrainFold Y ω α) (multivariateGaussian μ (((1 + α) * σ ^ 2) • 1)) P := by
  have h := hasLaw_linear_comb hY hω hIndep 1 (√α)
  simpa [cvTrainFold_def, one_smul, Real.sq_sqrt hα.le] using h

/-- Marginal Gaussian law of the randomized test fold `Y - (√α)⁻¹ • ω`. -/
theorem hasLaw_cvTestFold {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y ω P) :
    HasLaw (cvTestFold Y ω α) (multivariateGaussian μ (((1 + α⁻¹) * σ ^ 2) • 1)) P := by
  have h := hasLaw_linear_comb hY hω hIndep 1 (-(√α)⁻¹)
  have hsq : (-(√α)⁻¹) ^ 2 = α⁻¹ := by rw [neg_sq, inv_pow, Real.sq_sqrt hα.le]
  simpa [cvTestFold_def, one_smul, sub_eq_add_neg, neg_smul, hsq] using h

/-- Independence of the randomized training and test folds `Y + √α • ω` and `Y - (√α)⁻¹ • ω`
for independent Gaussian `Y` and centered Gaussian `ω`. -/
theorem indepFun_cvTrainFold_cvTestFold {α : ℝ} (hα : 0 < α)
    (hY : HasLaw Y (multivariateGaussian μ (σ ^ 2 • 1)) P)
    (hω : HasLaw ω (multivariateGaussian 0 (σ ^ 2 • 1)) P)
    (hIndep : IndepFun Y ω P) :
    IndepFun (cvTrainFold Y ω α) (cvTestFold Y ω α) P := by
  let E := EuclideanSpace ℝ (Fin n)
  let L₁ : E × E →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E E + √α • ContinuousLinearMap.snd ℝ E E
  let L₂ : E × E →L[ℝ] E :=
    ContinuousLinearMap.fst ℝ E E - (√α)⁻¹ • ContinuousLinearMap.snd ℝ E E
  have hPair : HasGaussianLaw (fun x ↦ (Y x, ω x)) P :=
    hIndep.hasGaussianLaw hY.hasGaussianLaw hω.hasGaussianLaw
  have hJoint : HasGaussianLaw (fun x ↦ (cvTrainFold Y ω α x, cvTestFold Y ω α x)) P := by
    simpa [L₁, L₂, cvTrainFold_def, cvTestFold_def, Function.comp_def] using
      hPair.map_fun (L₁.prod L₂)
  refine hJoint.indepFun_of_covariance_inner fun u v ↦ ?_
  have hcov := covariance_inner_linear_comb hY hω hIndep 1 (√α) 1 (-(√α)⁻¹) u v
  simp only [one_smul, neg_smul, ← sub_eq_add_neg] at hcov
  rw [cvTrainFold_def, cvTestFold_def, hcov]
  have hsqrt : √α ≠ 0 := (Real.sqrt_pos.mpr hα).ne'
  field_simp [hsqrt]
  ring

end FoldLaws

/-- K-fold randomized cross-validation estimator `cvEstimator` of prediction error. -/
def cvEstimator (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) : Ω → ℝ :=
  fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K,
    (‖g (cvTrainFold Y (ω k) α x) - cvTestFold Y (ω k) α x‖ ^ 2 - α⁻¹ * ‖ω k x‖ ^ 2)

/-- Unfolding lemma for `cvEstimator`. -/
theorem cvEstimator_def (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) :
    cvEstimator Y ω g α = fun x ↦ ((K : ℝ))⁻¹ * ∑ k : Fin K,
      (‖g (cvTrainFold Y (ω k) α x) - cvTestFold Y (ω k) α x‖ ^ 2 - α⁻¹ * ‖ω k x‖ ^ 2) :=
  rfl

/-- Pointwise evaluation of `cvEstimator`. -/
@[simp, grind =]
theorem cvEstimator_apply (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)) (α : ℝ) (x : Ω) :
    cvEstimator Y ω g α x = ((K : ℝ))⁻¹ * ∑ k : Fin K,
      (‖g (cvTrainFold Y (ω k) α x) - cvTestFold Y (ω k) α x‖ ^ 2 - α⁻¹ * ‖ω k x‖ ^ 2) :=
  rfl

/-- Measurability of `cvEstimator`. -/
@[fun_prop]
theorem measurable_cvEstimator [MeasurableSpace Ω]
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hω : ∀ k : Fin K, Measurable (ω k)) (hg : Measurable g) (α : ℝ) :
    Measurable (cvEstimator Y ω g α) := by
  refine measurable_const.mul (Finset.measurable_sum Finset.univ fun k _ ↦ ?_)
  exact (((hg.comp (measurable_cvTrainFold hY (hω k) α)).sub
    (measurable_cvTestFold hY (hω k) α)).norm.pow_const 2).sub
    (measurable_const.mul ((hω k).norm.pow_const 2))

/-- Algebraic expansion of `cvEstimator` for `0 < α` in terms of training residuals and the
cross-term inner products `⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ`. -/
theorem cvEstimator_eq {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α : ℝ} (hα : 0 < α) (x : Ω) :
    cvEstimator Y ω g α x = ((K : ℝ))⁻¹ * ∑ k : Fin K,
      (‖Y x - g (Y x + √α • ω k x)‖ ^ 2 +
        (2 / √α) * ⟪ω k x, g (Y x + √α • ω k x) - Y x⟫_ℝ) := by
  rw [cvEstimator_apply]
  congr 1
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  let u := g (Y x + √α • ω k x) - Y x
  let w := ω k x
  have hdiff : g (cvTrainFold Y (ω k) α x) - cvTestFold Y (ω k) α x = u + (√α)⁻¹ • w := by
    simp only [cvTrainFold_apply, cvTestFold_apply, u, w]
    abel
  have hnorm_u : ‖u‖ ^ 2 = ‖Y x - g (Y x + √α • ω k x)‖ ^ 2 := by
    rw [norm_sub_rev]
  have hnorm_w : ‖(√α)⁻¹ • w‖ ^ 2 = α⁻¹ * ‖w‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr (Real.sqrt_nonneg α)),
      mul_pow, inv_pow, Real.sq_sqrt hα.le]
  have hinner : 2 * ⟪u, (√α)⁻¹ • w⟫_ℝ = (2 / √α) * ⟪w, u⟫_ℝ := by
    rw [real_inner_smul_right, real_inner_comm]
    ring
  rw [hdiff, norm_add_sq_real, hnorm_u, hnorm_w, hinner]
  ring

end TrainTestFolds

/-! ### 3. Exchangeable Normal Randomization Schemes -/

section OmegaBarDef

variable {Ω : Type*} {n K : ℕ}

/-- Average randomization vector `ω̄ = K⁻¹ ∑ k, ω k`. -/
def omegaBar (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) :
    Ω → EuclideanSpace ℝ (Fin n) :=
  fun x ↦ ((K : ℝ))⁻¹ • ∑ k : Fin K, ω k x

/-- Unfolding lemma for `omegaBar`. -/
theorem omegaBar_def (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) :
    omegaBar ω = fun x ↦ ((K : ℝ))⁻¹ • ∑ k : Fin K, ω k x :=
  rfl

/-- Pointwise evaluation of `omegaBar`. -/
@[simp, grind =]
theorem omegaBar_apply (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) (x : Ω) :
    omegaBar ω x = ((K : ℝ))⁻¹ • ∑ k : Fin K, ω k x :=
  rfl

/-- Measurability of `omegaBar`. -/
@[fun_prop]
theorem measurable_omegaBar [MeasurableSpace Ω] {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    (hω : ∀ k : Fin K, Measurable (ω k)) : Measurable (omegaBar ω) :=
  (Finset.measurable_sum Finset.univ fun k _ ↦ hω k).const_smul ((K : ℝ))⁻¹

end OmegaBarDef

section RandomizationScheme

variable {Ω : Type*} [MeasurableSpace Ω] {n K : ℕ}

/-- Exchangeable normal randomization scheme with `K ≥ 2` folds, noise standard deviation
`σ > 0`, and pairwise equicorrelation `ρ ∈ [-1/(K-1), 1]`, independent of `Y`. -/
structure IsExchangeableNormalRandomization (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) (σ ρ : ℝ) : Prop where
  /-- At least two folds are used. -/
  two_le_folds : 2 ≤ K
  /-- Noise standard deviation is strictly positive. -/
  sigma_pos : 0 < σ
  /-- Pairwise correlation lies in the PSD range `[-1 / (K - 1), 1]`. -/
  rho_mem : ρ ∈ Set.Icc (-(1 / ((K : ℝ) - 1))) 1
  /-- The randomization ensemble `(ω¹,…,ωᴷ)` is independent of the data `Y`. -/
  indep_data : IndepFun (fun x k ↦ ω k x) Y P
  /-- The randomization family `(ω¹,…,ωᴷ)` is exchangeable under `P`. -/
  exchangeable : TauCeti.Probability.ExchangeableFamily P ω
  /-- Each fold has marginal distribution `N(0, σ² Iₙ)`. -/
  marginal_gaussian : ∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P
  /-- Distinct folds have entrywise cross-covariance `ρ σ² Iₙ`. -/
  equicovariance : ∀ ⦃k k' : Fin K⦄, k ≠ k' → ∀ i j : Fin n,
    cov[fun x ↦ ω k x i, fun x ↦ ω k' x j; P] = if i = j then ρ * σ ^ 2 else 0

/-- Equivalence characterization of `IsExchangeableNormalRandomization`. -/
theorem isExchangeableNormalRandomization_iff (P : Measure Ω)
    (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)) (σ ρ : ℝ) :
    IsExchangeableNormalRandomization P Y ω σ ρ ↔
      2 ≤ K ∧ 0 < σ ∧ ρ ∈ Set.Icc (-(1 / ((K : ℝ) - 1))) 1 ∧
        IndepFun (fun x k ↦ ω k x) Y P ∧
        TauCeti.Probability.ExchangeableFamily P ω ∧
        (∀ k : Fin K, HasLaw (ω k) (multivariateGaussian 0 (σ ^ 2 • 1)) P) ∧
        (∀ ⦃k k' : Fin K⦄, k ≠ k' → ∀ i j : Fin n,
          cov[fun x ↦ ω k x i, fun x ↦ ω k' x j; P] = if i = j then ρ * σ ^ 2 else 0) :=
  ⟨fun h ↦ ⟨h.two_le_folds, h.sigma_pos, h.rho_mem, h.indep_data, h.exchangeable,
      h.marginal_gaussian, h.equicovariance⟩,
    fun ⟨h1, h2, h3, h4, h5, h6, h7⟩ ↦ ⟨h1, h2, h3, h4, h5, h6, h7⟩⟩

namespace IsExchangeableNormalRandomization

variable {P : Measure Ω} {Y : Ω → EuclideanSpace ℝ (Fin n)}
  {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}

/-- The number of folds `K` is positive. -/
theorem k_pos (h : IsExchangeableNormalRandomization P Y ω σ ρ) : 0 < K :=
  lt_of_lt_of_le (by norm_num) h.two_le_folds

/-- `(K : ℝ) - 1` is strictly positive. -/
theorem k_sub_one_pos (h : IsExchangeableNormalRandomization P Y ω σ ρ) : 0 < (K : ℝ) - 1 := by
  have hk : (2 : ℝ) ≤ K := by exact_mod_cast h.two_le_folds
  linarith

/-- `P` is a probability measure. -/
theorem isProbabilityMeasure (h : IsExchangeableNormalRandomization P Y ω σ ρ) :
    IsProbabilityMeasure P :=
  (h.marginal_gaussian ⟨0, h.k_pos⟩).isProbabilityMeasure

/-- Each randomization vector `ω k` is `P`-a.e. measurable. -/
theorem aemeasurable_omega (h : IsExchangeableNormalRandomization P Y ω σ ρ) (k : Fin K) :
    AEMeasurable (ω k) P :=
  (h.marginal_gaussian k).aemeasurable

/-- Each randomization vector `ω k` has a Gaussian law under `P`. -/
theorem hasGaussianLaw_omega (h : IsExchangeableNormalRandomization P Y ω σ ρ) (k : Fin K) :
    HasGaussianLaw (ω k) P :=
  (h.marginal_gaussian k).hasGaussianLaw

/-- Each randomization vector `ω k` belongs to `L²(P)`. -/
theorem memLp_omega (h : IsExchangeableNormalRandomization P Y ω σ ρ) (k : Fin K) :
    MemLp (ω k) 2 P :=
  (h.hasGaussianLaw_omega k).memLp_two

/-- Each randomization vector `ω k` has mean `0`. -/
theorem integral_omega (h : IsExchangeableNormalRandomization P Y ω σ ρ) (k : Fin K) :
    ∫ x, ω k x ∂P = 0 :=
  TauCeti.Probability.integral_of_hasLaw_multivariateGaussian (h.marginal_gaussian k)

/-- Each individual randomization fold `ω k` is independent of `Y`. -/
theorem indep_fold (h : IsExchangeableNormalRandomization P Y ω σ ρ) (k : Fin K) :
    IndepFun (ω k) Y P :=
  h.indep_data.comp (measurable_pi_apply k) measurable_id

/-- Within-fold coordinate covariance is `σ²` on the diagonal and `0` off-diagonal. -/
theorem covariance_coord_self (h : IsExchangeableNormalRandomization P Y ω σ ρ)
    (k : Fin K) (i j : Fin n) :
    cov[fun x ↦ ω k x i, fun x ↦ ω k x j; P] = if i = j then σ ^ 2 else 0 := by
  have hS : (σ ^ 2 • (1 : Matrix (Fin n) (Fin n) ℝ)).PosSemidef :=
    Matrix.PosSemidef.one.smul (sq_nonneg σ)
  have hmap : cov[fun x ↦ ω k x i, fun x ↦ ω k x j; P] =
      cov[fun z ↦ z i, fun z ↦ z j; multivariateGaussian 0 (σ ^ 2 • 1)] := by
    rw [← (h.marginal_gaussian k).map_eq,
      covariance_map (by fun_prop) (by fun_prop) (h.aemeasurable_omega k)]
    rfl
  rw [hmap, covariance_eval_multivariateGaussian hS]
  by_cases hij : i = j <;> simp [hij]

/-- Full fold-and-coordinate covariance formula for `(ω¹,…,ωᴷ)`. -/
theorem covariance_coord (h : IsExchangeableNormalRandomization P Y ω σ ρ)
    (k k' : Fin K) (i j : Fin n) :
    cov[fun x ↦ ω k x i, fun x ↦ ω k' x j; P] =
      if i = j then (if k = k' then σ ^ 2 else ρ * σ ^ 2) else 0 := by
  by_cases hkk : k = k'
  · subst hkk
    simpa using h.covariance_coord_self k i j
  · simpa [hkk] using h.equicovariance hkk i j

/-- Under `IsExchangeableNormalRandomization`, `omegaBar` belongs to `L²(P)`. -/
theorem memLp_omegaBar (h : IsExchangeableNormalRandomization P Y ω σ ρ) :
    MemLp (omegaBar ω) 2 P := by
  have hsum : MemLp (fun x ↦ ∑ k : Fin K, ω k x) 2 P :=
    memLp_finsetSum Finset.univ fun k _ ↦ h.memLp_omega k
  convert hsum.const_smul ((K : ℝ))⁻¹
  ext x
  rfl

end IsExchangeableNormalRandomization

private lemma exists_perm_comp_eq_of_injective {m K : ℕ}
    {k l : Fin m → Fin K} (hk : Function.Injective k) (hl : Function.Injective l) :
    ∃ π : Equiv.Perm (Fin K), ∀ i : Fin m, π (l i) = k i := by
  classical
  let e_l := Equiv.ofInjective l hl
  let e_k := Equiv.ofInjective k hk
  let e₁ : Set.range l ≃ Set.range k := e_l.symm.trans e_k
  have hcard_compl : Fintype.card (↥(Set.range l)ᶜ) = Fintype.card (↥(Set.range k)ᶜ) := by
    have hl_c := Fintype.card_subtype_compl (fun x : Fin K ↦ x ∈ Set.range l)
    have hk_c := Fintype.card_subtype_compl (fun x : Fin K ↦ x ∈ Set.range k)
    have hcard_sub : Fintype.card { x : Fin K // x ∈ Set.range l } =
        Fintype.card { x : Fin K // x ∈ Set.range k } := Fintype.card_congr e₁
    rw [hcard_sub] at hl_c
    exact hl_c.trans hk_c.symm
  let e₂ : ↥(Set.range l)ᶜ ≃ ↥(Set.range k)ᶜ := Fintype.equivOfCardEq hcard_compl
  let π : Equiv.Perm (Fin K) :=
    (Equiv.Set.sumCompl (Set.range l)).symm.trans
      ((e₁.sumCongr e₂).trans (Equiv.Set.sumCompl (Set.range k)))
  refine ⟨π, fun i ↦ ?_⟩
  have hi_mem : l i ∈ Set.range l := ⟨i, rfl⟩
  have h1 : (Equiv.Set.sumCompl (Set.range l)).symm (l i) = Sum.inl ⟨l i, hi_mem⟩ :=
    (Equiv.Set.sumCompl (Set.range l)).symm_apply_eq.mpr rfl
  have h2 : e_l.symm ⟨l i, hi_mem⟩ = i := e_l.symm_apply_apply i
  simp only [π, Equiv.trans_apply, h1, Equiv.sumCongr_apply, Sum.map_inl,
    Equiv.Set.sumCompl_apply_inl]
  change (e₁ ⟨l i, hi_mem⟩ : Fin K) = k i
  simp only [e₁, Equiv.trans_apply, h2, e_k, Equiv.ofInjective_apply]

/-- For a finite family `ω : Fin K → Ω → α` with a.e. measurable coordinates,
`ExchangeableFamily P ω` is equivalent to invariance of the joint law under all permutations
`Equiv.Perm (Fin K)`. -/
theorem exchangeableFamily_fin_iff_perm {α : Type*} [MeasurableSpace α]
    {P : Measure Ω} {ω : Fin K → Ω → α} (hω : ∀ k : Fin K, AEMeasurable (ω k) P) :
    TauCeti.Probability.ExchangeableFamily P ω ↔
      ∀ π : Equiv.Perm (Fin K), P.map (fun x k ↦ ω (π k) x) = P.map (fun x k ↦ ω k x) := by
  constructor
  · intro hexch π
    simpa [TauCeti.Probability.blockLaw_def] using
      hexch.blockLaw_eq π id π.injective Function.injective_id
  · intro hperm
    refine TauCeti.Probability.ExchangeableFamily.intro fun m k l hk hl ↦ ?_
    obtain ⟨π, hπ⟩ := exists_perm_comp_eq_of_injective hk hl
    let proj : (Fin K → α) → (Fin m → α) := fun y i ↦ y (l i)
    have hproj : Measurable proj := Measurable.of_eval fun i ↦ measurable_pi_apply (l i)
    have hπ_ae : AEMeasurable (fun x j ↦ ω (π j) x) P := AEMeasurable.of_eval fun j ↦ hω (π j)
    have hid_ae : AEMeasurable (fun x j ↦ ω j x) P := AEMeasurable.of_eval fun j ↦ hω j
    have hcomp_k : (fun x i ↦ ω (k i) x) = proj ∘ (fun x j ↦ ω (π j) x) := by
      ext x i
      simp [proj, hπ i]
    have hcomp_l : (fun x i ↦ ω (l i) x) = proj ∘ (fun x j ↦ ω j x) := rfl
    rw [TauCeti.Probability.blockLaw_def, TauCeti.Probability.blockLaw_def,
      hcomp_k, hcomp_l,
      ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hπ_ae,
      ← AEMeasurable.map_map_of_aemeasurable hproj.aemeasurable hid_ae,
      hperm π]

/-- Coordinate covariance of `omegaBar` under `IsExchangeableNormalRandomization`. -/
theorem covariance_coord_omegaBar {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (h : IsExchangeableNormalRandomization P Y ω σ ρ) (i j : Fin n) :
    cov[fun x ↦ omegaBar ω x i, fun x ↦ omegaBar ω x j; P] =
      if i = j then (σ ^ 2 / K) * (1 + (K - 1) * ρ) else 0 := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.k_pos.ne'
  have hcoord_lp (k : Fin K) (m : Fin n) : MemLp (fun x ↦ ω k x m) 2 P :=
    memLp_coord (h.memLp_omega k) m
  have heval (m : Fin n) : (fun x ↦ omegaBar ω x m) =
      fun x ↦ (K : ℝ)⁻¹ * ∑ k : Fin K, ω k x m := by
    ext x
    simp [omegaBar_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_apply]
  rw [heval i, heval j, covariance_const_mul_left, covariance_const_mul_right,
    covariance_fun_sum_fun_sum (fun k ↦ hcoord_lp k i) (fun k ↦ hcoord_lp k j)]
  simp_rw [h.covariance_coord]
  by_cases hij : i = j
  · subst hij
    simp only [↓reduceIte]
    have hsum : ∑ k : Fin K, ∑ k' : Fin K, (if k = k' then σ ^ 2 else ρ * σ ^ 2) =
        (K : ℝ) * (σ ^ 2 + ((K : ℝ) - 1) * (ρ * σ ^ 2)) := by
      have hinner (k : Fin K) :
          ∑ k' : Fin K, (if k = k' then σ ^ 2 else ρ * σ ^ 2) =
            σ ^ 2 + ((K : ℝ) - 1) * (ρ * σ ^ 2) := by
        rw [← Finset.add_sum_erase Finset.univ _ (Finset.mem_univ k)]
        simp only [↓reduceIte]
        have hrest : ∑ k' ∈ Finset.univ.erase k, (if k = k' then σ ^ 2 else ρ * σ ^ 2) =
            ∑ _k' ∈ Finset.univ.erase k, (ρ * σ ^ 2) :=
          Finset.sum_congr rfl fun k' hk' ↦ by simp [(Finset.ne_of_mem_erase hk').symm]
        rw [hrest, Finset.sum_const, Finset.card_erase_of_mem (Finset.mem_univ k),
          Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
          Nat.cast_sub (show 1 ≤ K from h.k_pos), Nat.cast_one]
      simp_rw [hinner, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    rw [hsum]
    field_simp [hK]
  · simp [hij]

/-- Under `IsExchangeableNormalRandomization`, `𝔼[ω̄] = 0`. -/
theorem integral_omegaBar {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (h : IsExchangeableNormalRandomization P Y ω σ ρ) :
    ∫ x, omegaBar ω x ∂P = 0 := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hint (k : Fin K) : Integrable (ω k) P := (h.memLp_omega k).integrable one_le_two
  rw [omegaBar_def, integral_smul, integral_finsetSum Finset.univ fun k _ ↦ hint k]
  simp [h.integral_omega]

/-- Expected squared norm of `ω̄` under `IsExchangeableNormalRandomization`. -/
theorem integral_norm_sq_omegaBar {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (h : IsExchangeableNormalRandomization P Y ω σ ρ) :
    ∫ x, ‖omegaBar ω x‖ ^ 2 ∂P = (n : ℝ) * (σ ^ 2 / K) * (1 + (K - 1) * ρ) := by
  have hP : IsProbabilityMeasure P := h.isProbabilityMeasure
  have hbar_lp : MemLp (omegaBar ω) 2 P := h.memLp_omegaBar
  have hcoord_lp (i : Fin n) : MemLp (fun x ↦ omegaBar ω x i) 2 P := memLp_coord hbar_lp i
  have hcoord_sq (i : Fin n) : Integrable (fun x ↦ omegaBar ω x i ^ 2) P :=
    (hcoord_lp i).integrable_sq
  have hmean_i (i : Fin n) : ∫ x, omegaBar ω x i ∂P = 0 := by
    rw [integral_coord_eq_eval_integral (hbar_lp.integrable one_le_two) i, integral_omegaBar h]
    simp
  have hvar_i (i : Fin n) :
      ∫ x, omegaBar ω x i ^ 2 ∂P = (σ ^ 2 / K) * (1 + (K - 1) * ρ) := by
    rw [← variance_of_integral_eq_zero (hcoord_lp i).aestronglyMeasurable.aemeasurable
        (hmean_i i),
      ← covariance_self (hcoord_lp i).aestronglyMeasurable.aemeasurable,
      covariance_coord_omegaBar h i i]
    simp
  have hnorm_eq : (fun x ↦ ‖omegaBar ω x‖ ^ 2) = fun x ↦ ∑ i : Fin n, omegaBar ω x i ^ 2 := by
    ext x
    rw [EuclideanSpace.real_norm_sq_eq]
  rw [hnorm_eq, integral_finsetSum Finset.univ fun i _ ↦ hcoord_sq i]
  simp_rw [hvar_i]
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_assoc]

/-- At the antithetic endpoint `ρ = -1 / (K - 1)`, the randomization sum `∑ k, ω k` vanishes
`P`-almost surely. -/
theorem sum_omega_ae_eq_zero_of_rho_eq {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (h : IsExchangeableNormalRandomization P Y ω σ ρ)
    (hρ : ρ = -(1 / ((K : ℝ) - 1))) :
    ∀ᵐ x ∂P, ∑ k : Fin K, ω k x = 0 := by
  have hK1 : (K : ℝ) - 1 ≠ 0 := h.k_sub_one_pos.ne'
  have hK : (K : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr h.k_pos.ne'
  have hfactor : 1 + ((K : ℝ) - 1) * ρ = 0 := by
    rw [hρ]
    field_simp [hK1]
    ring
  have hint_zero : ∫ x, ‖omegaBar ω x‖ ^ 2 ∂P = 0 := by
    rw [integral_norm_sq_omegaBar h, hfactor, mul_zero]
  have hsq_int : Integrable (fun x ↦ ‖omegaBar ω x‖ ^ 2) P :=
    (memLp_two_iff_integrable_sq_norm h.memLp_omegaBar.aestronglyMeasurable).1 h.memLp_omegaBar
  have hae : ∀ᵐ x ∂P, ‖omegaBar ω x‖ ^ 2 = 0 :=
    (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hsq_int).1 hint_zero
  filter_upwards [hae] with x hx
  have hbar0 : omegaBar ω x = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hx)
  rw [omegaBar_apply, smul_eq_zero] at hbar0
  rcases hbar0 with hinv | hsum
  · exact absurd (inv_eq_zero.mp hinv) hK
  · exact hsum

/-- When `0 < n`, `∑ k, ω k = 0` `P`-almost surely if and only if `ρ = -1 / (K - 1)`. -/
theorem sum_omega_ae_eq_zero_iff {P : Measure Ω}
    {Y : Ω → EuclideanSpace ℝ (Fin n)} {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)} {σ ρ : ℝ}
    (h : IsExchangeableNormalRandomization P Y ω σ ρ) (hn : 0 < n) :
    (∀ᵐ x ∂P, ∑ k : Fin K, ω k x = 0) ↔ ρ = -(1 / ((K : ℝ) - 1)) := by
  refine ⟨fun hzero ↦ ?_, sum_omega_ae_eq_zero_of_rho_eq h⟩
  have hbar0 : ∀ᵐ x ∂P, ‖omegaBar ω x‖ ^ 2 = 0 := by
    filter_upwards [hzero] with x hx
    simp [omegaBar_apply, hx]
  have hint0 : ∫ x, ‖omegaBar ω x‖ ^ 2 ∂P = 0 := by
    rw [integral_congr_ae hbar0, integral_zero]
  rw [integral_norm_sq_omegaBar h] at hint0
  have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
  have hσ0 : σ ^ 2 / (K : ℝ) ≠ 0 :=
    div_ne_zero (pow_ne_zero 2 h.sigma_pos.ne') (Nat.cast_ne_zero.mpr h.k_pos.ne')
  have hK1 : (K : ℝ) - 1 ≠ 0 := h.k_sub_one_pos.ne'
  have hfac : 1 + ((K : ℝ) - 1) * ρ = 0 := by
    rcases mul_eq_zero.mp hint0 with hns | hfac
    · exact absurd hns (mul_ne_zero hn0 hσ0)
    · exact hfac
  field_simp [hK1]
  linarith

end RandomizationScheme

/-! ### 4. Weak Differentiability, Piecewise Smoothness, and Control Variates -/

section RegularityAndControlVariates

/-- Squared Frobenius norm `∑ i, ∑ j, A i j ^ 2` of a real `m × n` matrix. -/
def frobeniusSq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2

/-- Unfolding lemma for `frobeniusSq`. -/
theorem frobeniusSq_def {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    frobeniusSq A = ∑ i : Fin m, ∑ j : Fin n, A i j ^ 2 :=
  rfl

/-- `frobeniusSq` is nonnegative. -/
theorem frobeniusSq_nonneg {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ) :
    0 ≤ frobeniusSq A :=
  Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- Squared Euclidean action bound `‖A.toEuclideanLin v‖² ≤ frobeniusSq A * ‖v‖²`. -/
theorem norm_toEuclideanLin_sq_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ^ 2 ≤ frobeniusSq A * ‖v‖ ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, EuclideanSpace.real_norm_sq_eq, frobeniusSq_def,
    Finset.sum_mul]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have hcoord : (A.toEuclideanLin v) i = ∑ j : Fin n, A i j * v j := by
    rw [show (A.toEuclideanLin v) i = (A *ᵥ v.ofLp) i from
      congrArg (fun y : EuclideanSpace ℝ (Fin m) ↦ y i) (Matrix.toLpLin_apply 2 2 A v)]
    simp [Matrix.mulVec, dotProduct]
  rw [hcoord]
  exact Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j ↦ A i j) (fun j ↦ v j)

/-- Euclidean operator bound `‖A.toEuclideanLin v‖ ≤ √(frobeniusSq A) * ‖v‖`. -/
theorem norm_toEuclideanLin_mul_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (v : EuclideanSpace ℝ (Fin n)) :
    ‖A.toEuclideanLin v‖ ≤ √(frobeniusSq A) * ‖v‖ := by
  refine le_of_sq_le_sq ?_ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))
  rw [mul_pow, Real.sq_sqrt (frobeniusSq_nonneg A)]
  exact norm_toEuclideanLin_sq_le A v

/-- Quadratic-form bound `|u ⬝ᵥ A *ᵥ v| ≤ √(frobeniusSq A) * ‖u‖ * ‖v‖`. -/
theorem abs_dotProduct_mulVec_le {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (u : EuclideanSpace ℝ (Fin m)) (v : EuclideanSpace ℝ (Fin n)) :
    |u.ofLp ⬝ᵥ A *ᵥ v.ofLp| ≤ √(frobeniusSq A) * ‖u‖ * ‖v‖ := by
  have hinner : u.ofLp ⬝ᵥ A *ᵥ v.ofLp = ⟪u, A.toEuclideanLin v⟫_ℝ := by
    rw [show A.toEuclideanLin v = WithLp.toLp 2 (A *ᵥ v.ofLp) from
      Matrix.toLpLin_apply 2 2 A v]
    simp [PiLp.inner_apply, dotProduct, mul_comm]
  calc |u.ofLp ⬝ᵥ A *ᵥ v.ofLp| = |⟪u, A.toEuclideanLin v⟫_ℝ| := by rw [hinner]
    _ ≤ ‖u‖ * ‖A.toEuclideanLin v‖ := abs_real_inner_le_norm u (A.toEuclideanLin v)
    _ ≤ ‖u‖ * (√(frobeniusSq A) * ‖v‖) :=
      mul_le_mul_of_nonneg_left (norm_toEuclideanLin_mul_le A v) (norm_nonneg u)
    _ = √(frobeniusSq A) * ‖u‖ * ‖v‖ := by ring

/-- Weak differentiability along lines with finite fourth moment of `g` and finite squared
Frobenius norm of `Dg` under an inflated Gaussian `N(μ, (1 + α₀) σ² Iₙ)`. -/
structure IsWeaklyDiffWithMoments {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) : Prop where
  /-- `g` is Borel measurable. -/
  measurable_val : Measurable g
  /-- `Dg` is Borel measurable. -/
  measurable_deriv : Measurable Dg
  /-- Fundamental theorem of calculus along almost every line segment. -/
  line_integral_ae :
    ∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
      ∀ i : Fin n,
        IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j)
          volume 0 1 ∧
        g (p.1 + p.2) i - g p.1 i =
          ∫ t in (0 : ℝ)..1, ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j
  /-- There exists `α₀ > 0` at which `‖g‖⁴` and `‖Dg‖_F²` are `N(μ, (1 + α₀) σ² Iₙ)`-integrable. -/
  exists_inflated_moments :
    ∃ alpha0 : ℝ, 0 < alpha0 ∧
      Integrable (fun y ↦ ‖g y‖ ^ 4)
        (multivariateGaussian μ (((1 + alpha0) * σ ^ 2) • 1)) ∧
      Integrable (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, Dg y i j ^ 2)
        (multivariateGaussian μ (((1 + alpha0) * σ ^ 2) • 1))

/-- Equivalence characterization of `IsWeaklyDiffWithMoments`. -/
theorem isWeaklyDiffWithMoments_iff {n : ℕ} (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (g : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Dg : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ) :
    IsWeaklyDiffWithMoments μ σ g Dg ↔
      Measurable g ∧ Measurable Dg ∧
      (∀ᵐ p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ∂(volume.prod volume),
        ∀ i : Fin n,
          IntervalIntegrable (fun t : ℝ ↦ ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j)
            volume 0 1 ∧
          g (p.1 + p.2) i - g p.1 i =
            ∫ t in (0 : ℝ)..1, ∑ j : Fin n, p.2 j * Dg (p.1 + t • p.2) i j) ∧
      ∃ alpha0 : ℝ, 0 < alpha0 ∧
        Integrable (fun y ↦ ‖g y‖ ^ 4)
          (multivariateGaussian μ (((1 + alpha0) * σ ^ 2) • 1)) ∧
        Integrable (fun y ↦ ∑ i : Fin n, ∑ j : Fin n, Dg y i j ^ 2)
          (multivariateGaussian μ (((1 + alpha0) * σ ^ 2) • 1)) :=
  ⟨fun h ↦ ⟨h.measurable_val, h.measurable_deriv, h.line_integral_ae, h.exists_inflated_moments⟩,
    fun ⟨h1, h2, h3, h4⟩ ↦ ⟨h1, h2, h3, h4⟩⟩

/-- Piecewise-smooth estimator `g(y) = f₀(y) + ∑ l, aₗ(y) 1{hₗ(y) > 0}`. -/
def piecewiseSmoothEstimator {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) :=
  fun y ↦ f₀ y + ∑ l : Fin m, if 0 < h l y then a l y else 0

/-- Unfolding lemma for `piecewiseSmoothEstimator`. -/
theorem piecewiseSmoothEstimator_def {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    piecewiseSmoothEstimator f₀ a h =
      fun y ↦ f₀ y + ∑ l : Fin m, if 0 < h l y then a l y else 0 :=
  rfl

/-- Pointwise evaluation of `piecewiseSmoothEstimator`. -/
@[simp, grind =]
theorem piecewiseSmoothEstimator_apply {n m : ℕ}
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    piecewiseSmoothEstimator f₀ a h y =
      f₀ y + ∑ l : Fin m, if 0 < h l y then a l y else 0 :=
  rfl

/-- Measurability of `piecewiseSmoothEstimator`. -/
@[fun_prop]
theorem measurable_piecewiseSmoothEstimator {n m : ℕ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hf₀ : Measurable f₀) (ha : ∀ l : Fin m, Measurable (a l))
    (hh : ∀ l : Fin m, Measurable (h l)) :
    Measurable (piecewiseSmoothEstimator f₀ a h) := by
  refine hf₀.add (Finset.measurable_sum Finset.univ fun l _ ↦ ?_)
  exact Measurable.ite (measurableSet_lt measurable_const (hh l)) (ha l) measurable_const

/-- Regularity of the smooth and threshold components of a piecewise-smooth estimator. -/
structure IsPiecewiseSmoothComponents {n m : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Smooth baseline component `f₀` is weakly differentiable with inflated moments. -/
  f₀_weakDiff : IsWeaklyDiffWithMoments μ σ f₀ Df₀
  /-- Each jump amplitude `aₗ` is weakly differentiable with inflated moments. -/
  a_weakDiff : ∀ l : Fin m, IsWeaklyDiffWithMoments μ σ (a l) (Da l)
  /-- Each threshold score `hₗ` is measurable. -/
  h_measurable : ∀ l : Fin m, Measurable (h l)

/-- Equivalence characterization of `IsPiecewiseSmoothComponents`. -/
theorem isPiecewiseSmoothComponents_iff {n m : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h ↔
      IsWeaklyDiffWithMoments μ σ f₀ Df₀ ∧
      (∀ l : Fin m, IsWeaklyDiffWithMoments μ σ (a l) (Da l)) ∧
      (∀ l : Fin m, Measurable (h l)) :=
  ⟨fun hc ↦ ⟨hc.f₀_weakDiff, hc.a_weakDiff, hc.h_measurable⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Measurability of the piecewise-smooth estimator under `IsPiecewiseSmoothComponents`. -/
theorem IsPiecewiseSmoothComponents.measurable_estimator {n m : ℕ}
    {μ : EuclideanSpace ℝ (Fin n)} {σ : ℝ}
    {f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hc : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h) :
    Measurable (piecewiseSmoothEstimator f₀ a h) :=
  measurable_piecewiseSmoothEstimator hc.f₀_weakDiff.measurable_val
    (fun l ↦ (hc.a_weakDiff l).measurable_val) hc.h_measurable

/-- Full piecewise-smooth regularity: smooth components, Lipschitz thresholds, and locally
bounded density-weighted conditional jump second moments near `{hₗ = 0}`. -/
structure IsPiecewiseSmooth {n m : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) : Prop where
  /-- Smoothness of `f₀`, `aₗ`, and measurability of `hₗ`. -/
  components : IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h
  /-- Each threshold function `hₗ` is globally Lipschitz. -/
  threshold_lipschitz : ∀ l : Fin m, ∃ L : ℝ≥0, LipschitzWith L (h l)
  /-- Near `0`, `hₗ(Y)` has a Lebesgue density `p` such that `p(s) 𝔼[‖aₗ(Y)‖² | hₗ(Y) = s]` is
  essentially bounded on `[-t₀, t₀]`. -/
  local_boundary_density : ∀ l : Fin m, ∃ t₀ : ℝ, 0 < t₀ ∧
    ∃ p mCond : ℝ → ℝ, Measurable p ∧ Measurable mCond ∧ (∀ s, 0 ≤ p s) ∧
      ((multivariateGaussian μ (σ ^ 2 • 1)).map (h l)).restrict (Set.Ioo (-t₀) t₀) =
        (volume.restrict (Set.Ioo (-t₀) t₀)).withDensity (fun s ↦ ENNReal.ofReal (p s)) ∧
      (fun y ↦ mCond (h l y)) =ᵐ[multivariateGaussian μ (σ ^ 2 • 1)]
        condExpGiven (h l) (fun y ↦ ‖a l y‖ ^ 2) (multivariateGaussian μ (σ ^ 2 • 1)) ∧
      ∃ C : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (-t₀) t₀)), p s * mCond s ≤ C

/-- Equivalence characterization of `IsPiecewiseSmooth`. -/
theorem isPiecewiseSmooth_iff {n m : ℕ}
    (μ : EuclideanSpace ℝ (Fin n)) (σ : ℝ)
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Df₀ : EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (Da : Fin m → EuclideanSpace ℝ (Fin n) → Matrix (Fin n) (Fin n) ℝ)
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) :
    IsPiecewiseSmooth μ σ f₀ Df₀ a Da h ↔
      IsPiecewiseSmoothComponents μ σ f₀ Df₀ a Da h ∧
      (∀ l : Fin m, ∃ L : ℝ≥0, LipschitzWith L (h l)) ∧
      (∀ l : Fin m, ∃ t₀ : ℝ, 0 < t₀ ∧
        ∃ p mCond : ℝ → ℝ, Measurable p ∧ Measurable mCond ∧ (∀ s, 0 ≤ p s) ∧
          ((multivariateGaussian μ (σ ^ 2 • 1)).map (h l)).restrict (Set.Ioo (-t₀) t₀) =
            (volume.restrict (Set.Ioo (-t₀) t₀)).withDensity (fun s ↦ ENNReal.ofReal (p s)) ∧
          (fun y ↦ mCond (h l y)) =ᵐ[multivariateGaussian μ (σ ^ 2 • 1)]
            condExpGiven (h l) (fun y ↦ ‖a l y‖ ^ 2) (multivariateGaussian μ (σ ^ 2 • 1)) ∧
          ∃ C : ℝ, ∀ᵐ s ∂(volume.restrict (Set.Icc (-t₀) t₀)), p s * mCond s ≤ C) :=
  ⟨fun hs ↦ ⟨hs.components, hs.threshold_lipschitz, hs.local_boundary_density⟩,
    fun ⟨h1, h2, h3⟩ ↦ ⟨h1, h2, h3⟩⟩

/-- Centered indicator-weighted randomization residual
`rₗ(ωᵏ, Y) = 𝔼[ωᵏ 1{h(Y + √α ωᵏ) > 0} | Y] - ωᵏ 1{h(Y + √α ωᵏ) > 0}`. -/
def cvControlVariateTerm {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y ωk : Ω → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Ω → EuclideanSpace ℝ (Fin n) :=
  let f : Ω → EuclideanSpace ℝ (Fin n) :=
    fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0
  fun x ↦ P[f | MeasurableSpace.comap Y inferInstance] x - f x

/-- Unfolding lemma for `cvControlVariateTerm`. -/
theorem cvControlVariateTerm_def {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y ωk : Ω → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    cvControlVariateTerm P Y ωk h α =
      fun x ↦ P[fun z ↦ if 0 < h (Y z + √α • ωk z) then ωk z else 0 |
        MeasurableSpace.comap Y inferInstance] x -
        (if 0 < h (Y x + √α • ωk x) then ωk x else 0) :=
  rfl

/-- Pointwise evaluation of `cvControlVariateTerm`. -/
@[simp, grind =]
theorem cvControlVariateTerm_apply {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    (P : Measure Ω) (Y ωk : Ω → EuclideanSpace ℝ (Fin n))
    (h : EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) (x : Ω) :
    cvControlVariateTerm P Y ωk h α x =
      P[fun z ↦ if 0 < h (Y z + √α • ωk z) then ωk z else 0 |
        MeasurableSpace.comap Y inferInstance] x -
        (if 0 < h (Y x + √α • ωk x) then ωk x else 0) :=
  rfl

/-- Control variate `V_α = (2 / (K √α)) ∑ k, ∑ l, ⟪aₗ(Y), rₗ(ωᵏ, Y)⟫`. -/
def cvControlVariate {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Ω → ℝ :=
  fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ l : Fin m,
    ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ

/-- Unfolding lemma for `cvControlVariate`. -/
theorem cvControlVariate_def {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    cvControlVariate P Y ω a h α =
      fun x ↦ (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `cvControlVariate`. -/
@[simp, grind =]
theorem cvControlVariate_apply {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) (x : Ω) :
    cvControlVariate P Y ω a h α x =
      (2 / ((K : ℝ) * √α)) * ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ :=
  rfl

/-- Control-variate-adjusted cross-validation estimator `CV_α + V_α`. -/
def adjustedCvEstimator {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) : Ω → ℝ :=
  fun x ↦ cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α x +
    cvControlVariate P Y ω a h α x

/-- Unfolding lemma for `adjustedCvEstimator`. -/
theorem adjustedCvEstimator_def {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) :
    adjustedCvEstimator P Y ω f₀ a h α =
      fun x ↦ cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α x +
        cvControlVariate P Y ω a h α x :=
  rfl

/-- Pointwise evaluation of `adjustedCvEstimator`. -/
@[simp, grind =]
theorem adjustedCvEstimator_apply {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    (P : Measure Ω) (Y : Ω → EuclideanSpace ℝ (Fin n))
    (ω : Fin K → Ω → EuclideanSpace ℝ (Fin n))
    (f₀ : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ) (α : ℝ) (x : Ω) :
    adjustedCvEstimator P Y ω f₀ a h α x =
      cvEstimator Y ω (piecewiseSmoothEstimator f₀ a h) α x +
        cvControlVariate P Y ω a h α x :=
  rfl

private lemma memLp_indicator_pos_threshold {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} {Y ωk : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hωk : MemLp ωk 2 P) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) (α : ℝ) :
    MemLp (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) 2 P := by
  have hscore : AEMeasurable (fun x ↦ h (Y x + √α • ωk x)) P :=
    hh.comp_aemeasurable
      (hY.aemeasurable.add (hωk.aestronglyMeasurable.aemeasurable.const_smul (√α)))
  let g' : Ω → ℝ := hscore.mk (fun x ↦ h (Y x + √α • ωk x))
  let s' : Set Ω := {x | 0 < g' x}
  have hs' : MeasurableSet s' := measurableSet_lt measurable_const hscore.measurable_mk
  have hae : (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) =ᵐ[P] s'.indicator ωk := by
    filter_upwards [hscore.ae_eq_mk] with x hx
    by_cases hpos : 0 < g' x
    · have hpos' : 0 < h (Y x + √α • ωk x) := by rwa [hx]
      simp [s', hpos, hpos']
    · have hpos' : ¬ 0 < h (Y x + √α • ωk x) := by rwa [hx]
      simp [s', hpos, hpos']
  have haesm : AEStronglyMeasurable
      (fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0) P :=
    (hωk.aestronglyMeasurable.indicator hs').congr hae.symm
  refine hωk.mono haesm (.of_forall fun x ↦ ?_)
  by_cases hpos : 0 < h (Y x + √α • ωk x) <;> simp [hpos]

/-- Each vector control-variate residual `cvControlVariateTerm` has `P`-a.e. zero conditional
expectation given `Y`. -/
theorem condExp_cvControlVariateTerm_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y ωk : Ω → EuclideanSpace ℝ (Fin n)}
    (hY : Measurable Y) (hωk : MemLp ωk 2 P) {h : EuclideanSpace ℝ (Fin n) → ℝ}
    (hh : Measurable h) (α : ℝ) :
    P[cvControlVariateTerm P Y ωk h α | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
  let f : Ω → EuclideanSpace ℝ (Fin n) := fun x ↦ if 0 < h (Y x + √α • ωk x) then ωk x else 0
  have hf_lp : MemLp f 2 P := memLp_indicator_pos_threshold hY hωk hh α
  have hf_int : Integrable f P := hf_lp.integrable one_le_two
  have hterm : cvControlVariateTerm P Y ωk h α =
      P[f | MeasurableSpace.comap Y inferInstance] - f := rfl
  rw [hterm]
  have hidem : P[P[f | MeasurableSpace.comap Y inferInstance] |
      MeasurableSpace.comap Y inferInstance] = P[f | MeasurableSpace.comap Y inferInstance] :=
    condExp_of_stronglyMeasurable hY.comap_le stronglyMeasurable_condExp integrable_condExp
  filter_upwards [condExp_sub integrable_condExp hf_int
      (MeasurableSpace.comap Y inferInstance)] with x hx
  simp only [Pi.sub_apply, Pi.zero_apply] at hx ⊢
  rw [hx, hidem, sub_self]

/-- The scalar control variate `cvControlVariate` has `P`-a.e. zero conditional expectation
given `Y`. -/
theorem condExp_cvControlVariate_ae_eq_zero {Ω : Type*} [MeasurableSpace Ω] {n K m : ℕ}
    {P : Measure Ω} [IsFiniteMeasure P] {Y : Ω → EuclideanSpace ℝ (Fin n)}
    {ω : Fin K → Ω → EuclideanSpace ℝ (Fin n)}
    {a : Fin m → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {h : Fin m → EuclideanSpace ℝ (Fin n) → ℝ}
    (hY : Measurable Y) (hω : ∀ k : Fin K, MemLp (ω k) 2 P)
    (ha_meas : ∀ l : Fin m, Measurable (a l))
    (ha_lp : ∀ l : Fin m, MemLp (fun x ↦ a l (Y x)) 2 P)
    (hh : ∀ l : Fin m, Measurable (h l)) (α : ℝ) :
    P[cvControlVariate P Y ω a h α | MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
  have hr_lp (k : Fin K) (l : Fin m) :
      MemLp (cvControlVariateTerm P Y (ω k) (h l) α) 2 P := by
    let f : Ω → EuclideanSpace ℝ (Fin n) :=
      fun x ↦ if 0 < h l (Y x + √α • ω k x) then ω k x else 0
    have hf_lp : MemLp f 2 P := memLp_indicator_pos_threshold hY (hω k) (hh l) α
    exact (hf_lp.condExp one_le_two).sub hf_lp
  have hinter_int (k : Fin K) (l : Fin m) :
      Integrable (fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) P := by
    have haesm : AEStronglyMeasurable
        (fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) P :=
      (ha_lp l).aestronglyMeasurable.inner (hr_lp k l).aestronglyMeasurable
    have hnorm_prod : Integrable
        (fun x ↦ ‖a l (Y x)‖ * ‖cvControlVariateTerm P Y (ω k) (h l) α x‖) P :=
      (ha_lp l).norm.integrable_mul (hr_lp k l).norm
    refine hnorm_prod.mono' haesm (.of_forall fun x ↦ ?_)
    simpa only [Real.norm_eq_abs] using
      abs_real_inner_le_norm (a l (Y x)) (cvControlVariateTerm P Y (ω k) (h l) α x)
  have hterm_zero (k : Fin K) (l : Fin m) :
      P[fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    have ha_sm : StronglyMeasurable[MeasurableSpace.comap Y inferInstance]
        (fun x ↦ a l (Y x)) :=
      ((ha_meas l).comp (comap_measurable Y)).stronglyMeasurable
    have hpull := condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) ha_sm
      (hinter_int k l) ((hr_lp k l).integrable one_le_two)
    have hce0 := condExp_cvControlVariateTerm_ae_eq_zero hY (hω k) (hh l) α
    filter_upwards [hpull, hce0] with x hx1 hx2
    change P[fun z ↦ ⟪a l (Y z), cvControlVariateTerm P Y (ω k) (h l) α z⟫_ℝ |
        MeasurableSpace.comap Y inferInstance] x =
      ⟪a l (Y x), P[cvControlVariateTerm P Y (ω k) (h l) α |
        MeasurableSpace.comap Y inferInstance] x⟫_ℝ at hx1
    simp only [Pi.zero_apply] at hx2 ⊢
    rw [hx1, hx2, inner_zero_right]
  have hinner_sum (k : Fin K) :
      P[fun x ↦ ∑ l : Fin m, ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    have hrewrite :
        (fun x ↦ ∑ l : Fin m, ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) =
          ∑ l : Fin m, fun x ↦ ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ := by
      ext x
      simp
    rw [hrewrite]
    have hsum0 : ∀ᵐ x ∂P, ∀ l : Fin m,
        P[fun z ↦ ⟪a l (Y z), cvControlVariateTerm P Y (ω k) (h l) α z⟫_ℝ |
          MeasurableSpace.comap Y inferInstance] x = 0 :=
      ae_all_iff.2 fun l ↦ hterm_zero k l
    filter_upwards [condExp_finsetSum (fun l _ ↦ hinter_int k l)
        (MeasurableSpace.comap Y inferInstance), hsum0] with x hx1 hx2
    simp only [Finset.sum_apply, Pi.zero_apply] at hx1 ⊢
    rw [hx1]
    exact Finset.sum_eq_zero fun l _ ↦ hx2 l
  have houter_sum :
      P[fun x ↦ ∑ k : Fin K, ∑ l : Fin m,
          ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ |
        MeasurableSpace.comap Y inferInstance] =ᵐ[P] 0 := by
    have hrewrite :
        (fun x ↦ ∑ k : Fin K, ∑ l : Fin m,
            ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) =
          ∑ k : Fin K, fun x ↦ ∑ l : Fin m,
            ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ := by
      ext x
      simp
    rw [hrewrite]
    have hint_k (k : Fin K) :
        Integrable (fun x ↦ ∑ l : Fin m,
          ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ) P :=
      integrable_finsetSum Finset.univ fun l _ ↦ hinter_int k l
    have hsum0 : ∀ᵐ x ∂P, ∀ k : Fin K,
        P[fun z ↦ ∑ l : Fin m, ⟪a l (Y z), cvControlVariateTerm P Y (ω k) (h l) α z⟫_ℝ |
          MeasurableSpace.comap Y inferInstance] x = 0 :=
      ae_all_iff.2 fun k ↦ hinner_sum k
    filter_upwards [condExp_finsetSum (fun k _ ↦ hint_k k)
        (MeasurableSpace.comap Y inferInstance), hsum0] with x hx1 hx2
    simp only [Finset.sum_apply, Pi.zero_apply] at hx1 ⊢
    rw [hx1]
    exact Finset.sum_eq_zero fun k _ ↦ hx2 k
  have hcv_eq : cvControlVariate P Y ω a h α = (2 / ((K : ℝ) * √α)) •
      fun x ↦ ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ := by
    ext x
    simp [cvControlVariate_apply]
  rw [hcv_eq]
  filter_upwards [condExp_smul (2 / ((K : ℝ) * √α))
      (fun x ↦ ∑ k : Fin K, ∑ l : Fin m,
        ⟪a l (Y x), cvControlVariateTerm P Y (ω k) (h l) α x⟫_ℝ)
      (MeasurableSpace.comap Y inferInstance),
    houter_sum] with x hx1 hx2
  simp only [Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hx1 hx2 ⊢
  rw [hx1, hx2, mul_zero]

end RegularityAndControlVariates

/-! ### 5. Non-Vacuity Witnesses (`n = 2`, `K = 2`) -/

section Witness

/-- Product of two standard `2`-dimensional Gaussian measures as a concrete witness space. -/
def witnessMeasure : Measure (EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2)) :=
  (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1).prod
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) 1)

/-- Data observation `Y(y, z) = y` on the witness space. -/
def witnessY : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  Prod.fst

/-- Antithetic `2`-fold randomization `ω⁰(y, z) = z`, `ω¹(y, z) = -z` on the witness space. -/
def witnessOmega :
    Fin 2 → EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)
  | 0, p => p.2
  | 1, p => -p.2

/-- Non-degenerate `n = 2`, `K = 2`, `σ = 1`, `ρ = -1` witness for
`IsExchangeableNormalRandomization`. -/
theorem isExchangeableNormalRandomization_witness :
    IsExchangeableNormalRandomization witnessMeasure witnessY witnessOmega 1 (-1) := by
  let γ : Measure (EuclideanSpace ℝ (Fin 2)) := multivariateGaussian 0 1
  have hP : IsProbabilityMeasure witnessMeasure := by
    rw [witnessMeasure]
    infer_instance
  have hγ_neg : γ.map (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) = γ := by
    have h := TauCeti.Probability.map_add_smul_multivariateGaussian
      (0 : EuclideanSpace ℝ (Fin 2)) Matrix.PosSemidef.one 0 (-1)
    simpa [γ] using h
  have h_snd : HasLaw Prod.snd γ witnessMeasure :=
    (measurePreserving_snd (μ := γ) (ν := γ)).hasLaw
  have h_marg (k : Fin 2) :
      HasLaw (witnessOmega k)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) ((1 : ℝ) ^ 2 • 1))
        witnessMeasure := by
    rw [one_pow, one_smul]
    fin_cases k
    · exact h_snd
    · refine ⟨measurable_snd.neg.aemeasurable, ?_⟩
      change witnessMeasure.map ((fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) ∘ Prod.snd) = γ
      rw [← Measure.map_map (by fun_prop) (by fun_prop), h_snd.map_eq, hγ_neg]
  have h_meas (k : Fin 2) : Measurable (witnessOmega k) := by
    fin_cases k <;> [exact measurable_snd; exact measurable_snd.neg]
  refine
    { two_le_folds := le_rfl
      sigma_pos := one_pos
      rho_mem := by norm_num
      indep_data := ?_
      exchangeable := ?_
      marginal_gaussian := h_marg
      equicovariance := ?_ }
  · let f : EuclideanSpace ℝ (Fin 2) → Fin 2 → EuclideanSpace ℝ (Fin 2) :=
      fun z k ↦ if k = 0 then z else -z
    have hf : Measurable f := by
      refine Measurable.of_eval fun k ↦ ?_
      fin_cases k <;> simp only [f] <;> fun_prop
    have hω_eq : (fun p k ↦ witnessOmega k p) = f ∘ Prod.snd := by
      ext p k i
      fin_cases k <;> rfl
    rw [hω_eq]
    exact (indepFun_prod₀ measurable_id.aemeasurable measurable_id.aemeasurable).symm.comp
      hf measurable_id
  · rw [exchangeableFamily_fin_iff_perm (fun k ↦ (h_meas k).aemeasurable)]
    intro π
    have h_fin2 (x : Fin 2) : x = 0 ∨ x = 1 := by
      fin_cases x <;> simp
    by_cases h0 : π 0 = 0
    · have h1 : π 1 = 1 := by
        have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
        rw [h0] at hne
        rcases h_fin2 (π 1) with hp | hp
        · exact absurd hp hne
        · exact hp
      have hid : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          fun k : Fin 2 ↦ witnessOmega (π k) p) =
          (fun p k ↦ witnessOmega k p) := by
        ext p k i
        fin_cases k <;> simp [h0, h1]
      rw [hid]
    · have h0' : π 0 = 1 := by
        rcases h_fin2 (π 0) with hp | hp
        · exact absurd hp h0
        · exact hp
      have h1 : π 1 = 0 := by
        have hne : π 1 ≠ π 0 := π.injective.ne (by decide)
        rw [h0'] at hne
        rcases h_fin2 (π 1) with hp | hp
        · exact hp
        · exact absurd hp hne
      have hswap_eq : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
          fun k : Fin 2 ↦ witnessOmega (π k) p) =
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦
            fun k : Fin 2 ↦ witnessOmega k p) ∘
            (fun p ↦ (p.1, -p.2)) := by
        ext p k i
        fin_cases k <;> simp [h0', h1, witnessOmega]
      have hflip : witnessMeasure.map
          (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (p.1, -p.2)) =
          witnessMeasure := by
        have hprod : (fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ (p.1, -p.2)) =
            Prod.map id (fun z : EuclideanSpace ℝ (Fin 2) ↦ -z) := rfl
        rw [witnessMeasure, hprod, ← Measure.map_prod_map _ _ (by fun_prop) (by fun_prop),
          Measure.map_id, hγ_neg]
      rw [hswap_eq, ← Measure.map_map (Measurable.of_eval h_meas) (by fun_prop), hflip]
  · intro k k' hkk i j
    have hcov_snd :
        cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i,
          fun p ↦ p.2 j; witnessMeasure] = if i = j then 1 else 0 := by
      have hmap :
          cov[fun z : EuclideanSpace ℝ (Fin 2) ↦ z i, fun z ↦ z j;
            witnessMeasure.map Prod.snd] =
            cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i,
              fun p ↦ p.2 j; witnessMeasure] :=
        covariance_map (by fun_prop) (by fun_prop) h_snd.aemeasurable
      rw [← hmap, h_snd.map_eq, covariance_eval_multivariateGaussian Matrix.PosSemidef.one]
      by_cases hij : i = j <;> simp [hij, Matrix.one_apply]
    fin_cases k <;> fin_cases k'
    · exact absurd rfl hkk
    · change cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ p.2 i,
          fun p ↦ -(p.2 j); witnessMeasure] = _
      rw [covariance_fun_neg_right, hcov_snd]
      by_cases hij : i = j <;> simp [hij]
    · change cov[fun p : EuclideanSpace ℝ (Fin 2) × EuclideanSpace ℝ (Fin 2) ↦ -(p.2 i),
          fun p ↦ p.2 j; witnessMeasure] = _
      rw [covariance_fun_neg_left, hcov_snd]
      by_cases hij : i = j <;> simp [hij]
    · exact absurd rfl hkk

/-- Non-degenerate affine estimator `g(y) = y + e₁` on `ℝ²`. -/
def witnessEstimator : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
  fun y ↦ y + EuclideanSpace.single 0 (1 : ℝ)

/-- Verification of `IsWeaklyDiffWithMoments` on `witnessEstimator` with Jacobian `1`. -/
theorem isWeaklyDiffWithMoments_witness :
    IsWeaklyDiffWithMoments (0 : EuclideanSpace ℝ (Fin 2)) 1 witnessEstimator (fun _ ↦ 1) := by
  refine
    { measurable_val := measurable_id.add measurable_const
      measurable_deriv := measurable_const
      line_integral_ae := Eventually.of_forall fun p i ↦ ?_
      exists_inflated_moments := ⟨1, one_pos, ?_, ?_⟩ }
  · have hsum : (fun _ : ℝ ↦ ∑ j : Fin 2, p.2 j * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j) =
        fun _ ↦ p.2 i := by
      ext t
      simp [Matrix.one_apply]
    rw [hsum]
    refine ⟨intervalIntegrable_const, ?_⟩
    rw [intervalIntegral.integral_const, sub_zero, one_smul]
    simp [witnessEstimator]
  · let ν : Measure (EuclideanSpace ℝ (Fin 2)) :=
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin 2)) (((1 + (1 : ℝ)) * 1 ^ 2) • 1)
    have h4 : MemLp witnessEstimator 4 ν :=
      (IsGaussian.memLp_id ν 4 (by simp)).add (memLp_const _)
    exact h4.integrable_norm_pow (by norm_num)
  · exact integrable_const _

/-- Non-degeneracy of the witness estimator:
`𝔼[‖witnessEstimator (witnessY p) - witnessY p‖²] = 1 > 0`. -/
theorem witness_nondegen :
    0 < ∫ p, ‖witnessEstimator (witnessY p) - witnessY p‖ ^ 2 ∂witnessMeasure := by
  have hP : IsProbabilityMeasure witnessMeasure := by
    rw [witnessMeasure]
    infer_instance
  have hint : (fun p ↦ ‖witnessEstimator (witnessY p) - witnessY p‖ ^ 2) = fun _ ↦ (1 : ℝ) := by
    ext p
    simp [witnessEstimator]
  rw [hint, integral_const, probReal_univ, one_smul]
  exact one_pos

end Witness

end Papers.arxiv_2608_08089
