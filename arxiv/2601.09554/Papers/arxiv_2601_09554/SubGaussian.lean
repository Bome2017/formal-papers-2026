module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from:
  Rayan Chouity, Charbel Hannoun, Jihad Fahs, Ibrahim Abou-Faycal,
  "On Linear Estimators for some Stable Vectors",
  arXiv:2601.09554 (v1), https://arxiv.org/abs/2601.09554.
Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See Papers/arxiv_2601_09554/README.md for full attribution and scope. -/

public import Papers.arxiv_2601_09554.SubGaussianCond
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Stable.Moments

/-!
# Linear Estimators for Sub-Gaussian Symmetric Alpha-Stable Vectors

This module formalizes Corollary 1 (`\label{corr:condmean}`), Theorem 3 (Section IV-B,
dispersion-optimal linear estimator), and Theorem 4 (Section IV-C, maximum a posteriori linear
estimator) of Chouity, Hannoun, Fahs, and Abou-Faycal, *On Linear Estimators for some Stable
Vectors* (`arXiv:2601.09554v1`), using standard Lean axioms.

Starting directly from the canonical sub-Gaussian symmetric `α`-stable (`SαS`) vector model
`(X, Y) = √A (G₁, G₂)` with `A ~ subordinatorMeasure α s` independent of
`G = (G₁, G₂) ~ multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)` (defined in
`Papers.arxiv_2601_09554.SubGaussianDefs` and disintegrated in
`Papers.arxiv_2601_09554.SubGaussianCond`), we establish:

* **Section IV-A (Corollary 1, `\label{corr:condmean}`)**: For all `0 < α < 2`, `id` is
  integrable under the genuine regular conditional distribution `condDistrib X Y P y` and
  `∫ x, x ∂(condDistrib X Y P y) = β y` for `P.map Y`-almost every `y`, where `β = ρ σ₁ / σ₂`.
  For `1 < α < 2`, `X` is integrable on `P` and the Bochner conditional expectation satisfies
  `P[X | σ(Y)] =ᵐ[P] β Y`.
* **Section IV-B (Theorem 3)**: For any linear estimator `b Y`, the estimation error
  `E = √A (b G₂ - G₁) = b Y - X` is centered symmetric `α`-stable with dispersion
  `√(1 / 2 * σ_G²(b) * γ_A)`, uniquely minimized globally at `b = β`.
* **Section IV-C (Theorem 4)**: The genuine regular conditional distribution `condDistrib X Y P y`
  has Lebesgue density `subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y`, which is uniquely maximized
  globally at `x = β y`.

## Main declarations

* `Papers.arxiv_2601_09554.integral_subGaussianCondMeasure`,
  `integral_condDistrib_subGaussian_ae_eq`, `integral_condDistrib_subGaussian_cosScale_ae_eq`,
  `integrable_sqrt_subordinatorMeasure_of_one_lt`, `condExp_subGaussian_ae_eq`,
  `condExp_subGaussian_cosScale_ae_eq`:
  linear conditional mean for all `0 < α < 2` and Bochner conditional expectation for `1 < α < 2`.
* `Papers.arxiv_2601_09554.subGaussianEstError`, `subGaussianErrorVar`, `subGaussianErrorObj`,
  `subGaussianErrorDispersion`, `hasLaw_subGaussian_error_gaussian`, `charFun_subGaussianEstError`,
  `hasLaw_subGaussianEstError`, `hasLaw_subGaussianEstError_cosScale`, `hasLaw_subGaussianX`,
  `hasLaw_subGaussianY`, `hasLaw_subGaussianX_cosScale`, `hasLaw_subGaussianY_cosScale`,
  `hasLaw_subGaussian_linearComb_cosScale`, `isMinOn_subGaussianErrorDispersion`,
  `subGaussianErrorDispersion_gt_of_ne`, `optimal_subGaussian_dispersion_estimator`,
  `optimal_subGaussian_dispersion_estimator_cosScale`,
  `subordinator_cosScale_laplace_ne_paper_formula`, `subGaussianEstError_charFun_ne_paper_formula`,
  `subGaussianEstError_dispersion_ne_paper_formula`,
  `subGaussianEstError_dispersion_ne_rpow_half_alpha`:
  marginal and joint linear-combination `SαS` laws, dispersion-optimal linear estimator, and
  refutations of intermediate proof-step typos in Theorem 3.
* `Papers.arxiv_2601_09554.subGaussianCondPDFGivenYA`, `subGaussianPosteriorPDFReal`,
  `subGaussianPosteriorPDFReal_nonneg`, `integrableOn_subGaussianPosteriorPDF_integrand`,
  `subGaussianCondMeasure_eq_withDensity_posteriorPDF`,
  `integral_subGaussianPosteriorPDFReal_eq_one`,
  `condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF`,
  `subGaussianPosteriorPDFReal_le_self_at_slope`, `subGaussianPosteriorPDFReal_lt_of_ne`,
  `subGaussianPosteriorPDFReal_eq_max_iff`, `isMaxOn_subGaussianPosteriorPDFReal`,
  `optimal_subGaussian_map_estimator`, `optimal_subGaussian_map_estimator_cosScale`:
  posterior Lebesgue density of `condDistrib X Y P` and linear MAP optimality.
* `Papers.arxiv_2601_09554.subGaussian_intendedDomain_witness`:
  concrete non-degenerate intended-domain witness on `ℝ × EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

* Equation `\eqref{eq:subGauss}` -> `hasLaw_subGaussianX`, `hasLaw_subGaussianY`,
  `hasLaw_subGaussianX_cosScale`, `hasLaw_subGaussianY_cosScale`,
  `hasLaw_subGaussian_linearComb_cosScale`
* Corollary `\label{corr:condmean}` -> `integral_subGaussianCondMeasure`,
  `integral_condDistrib_subGaussian_ae_eq`, `integral_condDistrib_subGaussian_cosScale_ae_eq`,
  `integrable_sqrt_subordinatorMeasure_of_one_lt`, `condExp_subGaussian_ae_eq`,
  `condExp_subGaussian_cosScale_ae_eq`
* Section IV-B (Theorem 3) -> `subGaussianEstError`, `subGaussianErrorVar`, `subGaussianErrorObj`,
  `subGaussianErrorDispersion`, `hasLaw_subGaussian_error_gaussian`, `charFun_subGaussianEstError`,
  `hasLaw_subGaussianEstError`, `hasLaw_subGaussianEstError_cosScale`,
  `isMinOn_subGaussianErrorDispersion`, `subGaussianErrorDispersion_gt_of_ne`,
  `optimal_subGaussian_dispersion_estimator`, `optimal_subGaussian_dispersion_estimator_cosScale`,
  `subordinator_cosScale_laplace_ne_paper_formula`, `subGaussianEstError_charFun_ne_paper_formula`,
  `subGaussianEstError_dispersion_ne_paper_formula`,
  `subGaussianEstError_dispersion_ne_rpow_half_alpha`
* Section IV-C (Theorem 4) -> `subGaussianCondPDFGivenYA`, `subGaussianPosteriorPDFReal`,
  `subGaussianPosteriorPDFReal_nonneg`, `subGaussianCondMeasure_eq_withDensity_posteriorPDF`,
  `integral_subGaussianPosteriorPDFReal_eq_one`,
  `condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF`,
  `subGaussianPosteriorPDFReal_le_self_at_slope`, `subGaussianPosteriorPDFReal_lt_of_ne`,
  `subGaussianPosteriorPDFReal_eq_max_iff`, `isMaxOn_subGaussianPosteriorPDFReal`,
  `optimal_subGaussian_map_estimator`, `optimal_subGaussian_map_estimator_cosScale`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter
open scoped NNReal ENNReal Real Topology ProbabilityTheory

namespace Papers.arxiv_2601_09554

private theorem isProbabilityMeasure_map_ae {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} [IsProbabilityMeasure μ] {f : α → β} (hf : AEMeasurable f μ) :
    IsProbabilityMeasure (μ.map f) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ, preimage_univ, measure_univ]⟩

private theorem gaussianPDFReal_zero_le_inv_sqrt {σ₂ y a : ℝ} (hσ₂ : 0 < σ₂) (ha : 0 < a) :
    gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y ≤
      (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹ := by
  have hva : 0 < a * σ₂ ^ 2 := mul_pos ha (sq_pos_of_pos hσ₂)
  rw [gaussianPDFReal_def]
  simp only [sub_zero, Real.coe_toNNReal _ hva.le]
  have hexp : Real.exp (-y ^ 2 / (2 * (a * σ₂ ^ 2))) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg y)) (by positivity))
  have hsqrt : Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)) =
      (Real.sqrt (2 * Real.pi) * σ₂) * Real.sqrt a := by
    have h1 : 2 * Real.pi * (a * σ₂ ^ 2) = (2 * Real.pi) * σ₂ ^ 2 * a := by ring
    rw [h1, Real.sqrt_mul (by positivity), Real.sqrt_mul (by positivity), Real.sqrt_sq hσ₂.le]
  calc (Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)))⁻¹ * Real.exp (-y ^ 2 / (2 * (a * σ₂ ^ 2)))
      ≤ (Real.sqrt (2 * Real.pi * (a * σ₂ ^ 2)))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹ := by rw [mul_one, hsqrt, mul_inv]

section ConditionalMean

/-- The first moment of the conditional law `subGaussianCondMeasure α s ρ σ₁ σ₂ y` equals
`subGaussianSlope ρ σ₁ σ₂ * y` for all `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`. -/
theorem integral_subGaussianCondMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (ρ σ₁ y : ℝ) :
    ∫ x : ℝ, x ∂(subGaussianCondMeasure α s ρ σ₁ σ₂ y) = subGaussianSlope ρ σ₁ σ₂ * y := by
  let _ : IsProbabilityMeasure (subordinatorCondMeasure α s σ₂ y) :=
    isProbabilityMeasure_subordinatorCondMeasure hα hs hσ₂ y
  rw [subGaussianCondMeasure_apply, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_const _) (integrable_subGaussian_residual_prod hα hs hσ₂ ρ σ₁ y),
    integral_const, probReal_univ, one_smul,
    integral_prod_mul (f := Real.sqrt) (g := fun z : ℝ ↦ z), integral_id_gaussianReal,
    mul_zero, add_zero]

/-- Corollary 1 (`\label{corr:condmean}`) for all `α ∈ (0, 2)`, including the heavy-tailed regime
`0 < α ≤ 1` where `X` is not globally integrable on `P`: for `P.map Y`-almost every `y`, `id` is
integrable under `condDistrib X Y P y` and its conditional mean equals
`subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem integral_condDistrib_subGaussian_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      Integrable id
        (condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y) ∧
      ∫ x : ℝ, x ∂(condDistrib (subGaussianX A (fun ω ↦ G ω 0))
          (subGaussianY A (fun ω ↦ G ω 1)) P y) =
        subGaussianSlope ρ σ₁ σ₂ * y := by
  filter_upwards [integrable_id_subGaussian_condDistrib hα hs hσ₂ hρ hA hG hind,
    condDistrib_subGaussianX_ae_eq hα hs hσ₂ hρ hA hG hind] with y hy_int hy_eq
  refine ⟨hy_int, ?_⟩
  rw [hy_eq, subGaussianCondKernel_apply, integral_subGaussianCondMeasure hα hs hσ₂ ρ σ₁ y]

/-- For `α ∈ (1, 2)`, the square root `a ↦ √a` is integrable under the positive `(α / 2)`-stable
subordinator law `subordinatorMeasure α s`. -/
theorem integrable_sqrt_subordinatorMeasure_of_one_lt {α : ℝ} (hα : α ∈ Ioo 1 2) (s : ℝ≥0) :
    Integrable Real.sqrt (subordinatorMeasure α s) := by
  have hα02 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hq : Integrable (fun a : ℝ ↦ |a| ^ (1 / 2 : ℝ)) (subordinatorMeasure α s) := by
    rw [subordinatorMeasure_def,
      integrable_abs_rpow_stableMeasure_iff ⟨by linarith [hα.1], by linarith [hα.2]⟩
        (by simp) (by norm_num)]
    exact Or.inr (Or.inr (by linarith [hα.1]))
  refine hq.congr ?_
  filter_upwards [ae_nonneg_subordinatorMeasure hα02 s] with a ha
  rw [abs_of_nonneg ha, ← Real.sqrt_eq_rpow]

/-- Corollary 1 (`\label{corr:condmean}`) in Bochner conditional expectation form for `α ∈ (1, 2)`:
on the canonical probability space `P`, `P[X | σ(Y)] =ᵐ[P] β Y`. -/
theorem condExp_subGaussian_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 1 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P)
    (hY : Measurable (subGaussianY A (fun ω ↦ G ω 1)) := by fun_prop) :
    P[subGaussianX A (fun ω ↦ G ω 0) |
        MeasurableSpace.comap (subGaussianY A (fun ω ↦ G ω 1)) inferInstance] =ᵐ[P]
      fun ω ↦ subGaussianSlope ρ σ₁ σ₂ * subGaussianY A (fun ω ↦ G ω 1) ω := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hα02 : α ∈ Ioo 0 2 := ⟨by linarith [hα.1], hα.2⟩
  have hG₁ := hasLaw_subGaussian_G1_coord hρ hG
  have hindAG₁ : IndepFun A (fun ω ↦ G ω 0) P :=
    hind.comp (φ := id) (ψ := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 0) measurable_id (by fun_prop)
  have hind_sqrt : IndepFun (fun ω ↦ Real.sqrt (A ω)) (fun ω ↦ G ω 0) P :=
    hindAG₁.comp Real.continuous_sqrt.measurable measurable_id
  have hsqrt_int : Integrable (fun ω ↦ Real.sqrt (A ω)) P :=
    (integrable_map_measure (by fun_prop) hA.aemeasurable).mp
      (by rw [hA.map_eq]; exact integrable_sqrt_subordinatorMeasure_of_one_lt hα s)
  have hG₁_int : Integrable (fun ω ↦ G ω 0) P :=
    (integrable_map_measure (g := id) (by fun_prop) hG₁.aemeasurable).mp
      (by rw [hG₁.map_eq]; exact (memLp_id_gaussianReal 1).integrable le_rfl)
  have hX_int : Integrable (subGaussianX A (fun ω ↦ G ω 0)) P := by
    rw [subGaussianX_def]
    exact hind_sqrt.integrable_mul hsqrt_int hG₁_int
  have hce := condExp_ae_eq_integral_condDistrib' hY hX_int
  have hae := ae_of_ae_map hY.aemeasurable
    (integral_condDistrib_subGaussian_ae_eq hα02 hs hσ₂ hρ hA hG hind)
  filter_upwards [hce, hae] with ω hω1 hω2
  rw [hω1, hω2.2]

/-- Specialization of `integral_condDistrib_subGaussian_ae_eq` to the canonical cosine subordinator
scale `s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)`. -/
theorem integral_condDistrib_subGaussian_cosScale_ae_eq {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      Integrable id
        (condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y) ∧
      ∫ x : ℝ, x ∂(condDistrib (subGaussianX A (fun ω ↦ G ω 0))
          (subGaussianY A (fun ω ↦ G ω 1)) P y) =
        subGaussianSlope ρ σ₁ σ₂ * y :=
  integral_condDistrib_subGaussian_ae_eq hα (subordinatorCosScale_pos hα) hσ₂ hρ hA hG hind

/-- Specialization of `condExp_subGaussian_ae_eq` to the canonical cosine subordinator scale
`s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)` for `α ∈ (1, 2)`. -/
theorem condExp_subGaussian_cosScale_ae_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 1 2) {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P)
    (hY : Measurable (subGaussianY A (fun ω ↦ G ω 1)) := by fun_prop) :
    P[subGaussianX A (fun ω ↦ G ω 0) |
        MeasurableSpace.comap (subGaussianY A (fun ω ↦ G ω 1)) inferInstance] =ᵐ[P]
      fun ω ↦ subGaussianSlope ρ σ₁ σ₂ * subGaussianY A (fun ω ↦ G ω 1) ω :=
  condExp_subGaussian_ae_eq hα (subordinatorCosScale_pos ⟨zero_lt_one.trans hα.1, hα.2⟩) hσ₂ hρ hA
    hG hind hY

end ConditionalMean

section DispersionOptimal

variable {Ω : Type*}

/-- Pointwise estimation error `E ω = √(A ω) * (b * G₂ ω - G₁ ω)` of the linear estimator
`b * Y` in the sub-Gaussian model. -/
def subGaussianEstError (b : ℝ) (A G₁ G₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (A ω) * (b * G₂ ω - G₁ ω)

theorem subGaussianEstError_def (b : ℝ) (A G₁ G₂ : Ω → ℝ) :
    subGaussianEstError b A G₁ G₂ = fun ω ↦ Real.sqrt (A ω) * (b * G₂ ω - G₁ ω) := by rfl

@[simp, grind =]
theorem subGaussianEstError_apply (b : ℝ) (A G₁ G₂ : Ω → ℝ) (ω : Ω) :
    subGaussianEstError b A G₁ G₂ ω = Real.sqrt (A ω) * (b * G₂ ω - G₁ ω) := by rfl

/-- The estimation error `subGaussianEstError b A G₁ G₂ ω` equals `b * Y ω - X ω`. -/
theorem subGaussianEstError_eq_sub (b : ℝ) (A G₁ G₂ : Ω → ℝ) (ω : Ω) :
    subGaussianEstError b A G₁ G₂ ω = b * subGaussianY A G₂ ω - subGaussianX A G₁ ω := by
  simp only [subGaussianEstError_apply, subGaussianX_apply, subGaussianY_apply]
  ring

/-- The variance `σ_G²(b) = Var(b G₂ - G₁) = b² σ₂² + σ₁² - 2 b ρ σ₁ σ₂` of the underlying
Gaussian linear error `b G₂ - G₁`. -/
def subGaussianErrorVar (ρ σ₁ σ₂ b : ℝ) : ℝ :=
  b ^ 2 * σ₂ ^ 2 + σ₁ ^ 2 - 2 * b * ρ * σ₁ * σ₂

theorem subGaussianErrorVar_def (ρ σ₁ σ₂ : ℝ) :
    subGaussianErrorVar ρ σ₁ σ₂ = fun b ↦ b ^ 2 * σ₂ ^ 2 + σ₁ ^ 2 - 2 * b * ρ * σ₁ * σ₂ := by rfl

@[simp, grind =]
theorem subGaussianErrorVar_apply (ρ σ₁ σ₂ b : ℝ) :
    subGaussianErrorVar ρ σ₁ σ₂ b = b ^ 2 * σ₂ ^ 2 + σ₁ ^ 2 - 2 * b * ρ * σ₁ * σ₂ := by rfl

/-- Completion of the square for `subGaussianErrorVar`:
`σ_G²(b) = (b * σ₂ - ρ * σ₁)² + σ₁² * (1 - ρ²)`. -/
theorem subGaussianErrorVar_eq_sq_add (ρ σ₁ σ₂ b : ℝ) :
    subGaussianErrorVar ρ σ₁ σ₂ b = (b * σ₂ - ρ * σ₁) ^ 2 + σ₁ ^ 2 * (1 - ρ ^ 2) := by
  simp only [subGaussianErrorVar_apply]
  ring

/-- For `|ρ| ≤ 1`, the Gaussian error variance `subGaussianErrorVar ρ σ₁ σ₂ b` is nonnegative. -/
theorem subGaussianErrorVar_nonneg {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ b : ℝ) :
    0 ≤ subGaussianErrorVar ρ σ₁ σ₂ b := by
  rw [subGaussianErrorVar_eq_sq_add]
  have h1 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sq_nonneg σ₁) (sub_nonneg.mpr h1))

/-- At the optimal slope `b = subGaussianSlope ρ σ₁ σ₂` (with `σ₂ ≠ 0`), the Gaussian error
variance equals the conditional variance `σ₁² * (1 - ρ²)`. -/
theorem subGaussianErrorVar_slope {ρ σ₁ σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) :
    subGaussianErrorVar ρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂) = σ₁ ^ 2 * (1 - ρ ^ 2) := by
  rw [subGaussianErrorVar_eq_sq_add, subGaussianSlope_def]
  have h : ρ * (σ₁ / σ₂) * σ₂ - ρ * σ₁ = 0 := by field_simp [hσ₂]; ring
  rw [h, zero_pow two_ne_zero, zero_add]

/-- The characteristic exponent scale factor `γ(b) = (1 / 2 * σ_G²(b) * γ_A) ^ (α / 2)` of the
estimation error in the sub-Gaussian model. -/
def subGaussianErrorObj (α ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) (b : ℝ) : ℝ :=
  (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ)) ^ (α / 2)

theorem subGaussianErrorObj_def (α ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) :
    subGaussianErrorObj α ρ σ₁ σ₂ γ_A =
      fun b ↦ (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ)) ^ (α / 2) := by rfl

@[simp, grind =]
theorem subGaussianErrorObj_apply (α ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) (b : ℝ) :
    subGaussianErrorObj α ρ σ₁ σ₂ γ_A b =
      (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ)) ^ (α / 2) := by rfl

/-- The Nolan `S₀` scale parameter `√(1 / 2 * σ_G²(b) * γ_A)` of the symmetric `α`-stable
estimation error `E = √A (b G₂ - G₁)`. -/
def subGaussianErrorDispersion (ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) (b : ℝ) : ℝ≥0 :=
  (Real.sqrt (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ))).toNNReal

theorem subGaussianErrorDispersion_def (ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) :
    subGaussianErrorDispersion ρ σ₁ σ₂ γ_A =
      fun b ↦ (Real.sqrt (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ))).toNNReal := by rfl

@[simp, grind =]
theorem coe_subGaussianErrorDispersion (ρ σ₁ σ₂ : ℝ) (γ_A : ℝ≥0) (b : ℝ) :
    (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b : ℝ) =
      Real.sqrt (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ)) :=
  Real.coe_toNNReal _ (Real.sqrt_nonneg _)

/-- Raising `subGaussianErrorDispersion` to the power `α` recovers `subGaussianErrorObj`. -/
theorem subGaussianErrorDispersion_rpow {ρ : ℝ} (hρ : |ρ| ≤ 1) (α σ₁ σ₂ : ℝ)
    (γ_A : ℝ≥0) (b : ℝ) :
    (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b : ℝ) ^ α =
      subGaussianErrorObj α ρ σ₁ σ₂ γ_A b := by
  have hnn : 0 ≤ 1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (γ_A : ℝ) :=
    mul_nonneg (mul_nonneg (by norm_num) (subGaussianErrorVar_nonneg hρ σ₁ σ₂ b)) γ_A.coe_nonneg
  rw [coe_subGaussianErrorDispersion, subGaussianErrorObj_apply, Real.sqrt_eq_rpow,
    ← Real.rpow_mul hnn]
  congr 1
  ring

/-- For a centered bivariate Gaussian vector `G = (G₁, G₂) ~ N(0, Σ)`, the linear combination
`b G₂ - G₁` has law `N(0, σ_G²(b))`. -/
theorem hasLaw_subGaussian_error_gaussian [MeasurableSpace Ω] {P : Measure Ω}
    {G : Ω → EuclideanSpace ℝ (Fin 2)} {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1) (b : ℝ)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    HasLaw (fun ω ↦ b * G ω 1 - G ω 0)
      (gaussianReal 0 (subGaussianErrorVar ρ σ₁ σ₂ b).toNNReal) P := by
  have hG₂ := hasLaw_subGaussian_G2_coord hρ hG
  have hZ := hasLaw_subGaussian_orthogResidual hσ₂ hρ hG
  have hindGZ := indepFun_subGaussian_G2_orthogResidual hσ₂ hρ hG
  have h₁ := gaussianReal_const_mul hG₂ (b - subGaussianSlope ρ σ₁ σ₂)
  have h₂ := gaussianReal_const_mul hZ (-1)
  have hmap := gaussianReal_add_gaussianReal_of_indepFun
    (hindGZ.comp (by fun_prop) (by fun_prop)) h₁ h₂
  have hvar : .mk ((b - subGaussianSlope ρ σ₁ σ₂) ^ 2) (sq_nonneg _) * (σ₂ ^ 2).toNNReal +
      .mk ((-1 : ℝ) ^ 2) (sq_nonneg _) * subGaussianCondVar ρ σ₁ =
      (subGaussianErrorVar ρ σ₁ σ₂ b).toNNReal := by
    rw [← NNReal.coe_inj, NNReal.coe_add, NNReal.coe_mul, NNReal.coe_mul,
      NNReal.coe_mk, NNReal.coe_mk, Real.coe_toNNReal _ (sq_nonneg _),
      coe_subGaussianCondVar hρ, Real.coe_toNNReal _ (subGaussianErrorVar_nonneg hρ σ₁ σ₂ b),
      subGaussianErrorVar_eq_sq_add, subGaussianSlope_def]
    field_simp [hσ₂.ne']
  rw [mul_zero, mul_zero, zero_add, hvar] at hmap
  have hfun : (fun ω ↦ b * G ω 1 - G ω 0) =
      (fun ω ↦ (b - subGaussianSlope ρ σ₁ σ₂) * G ω 1) +
        (fun ω ↦ (-1 : ℝ) * subGaussianOrthogResidual ρ σ₁ σ₂ G ω) := by
    ext ω
    simp only [Pi.add_apply, subGaussianOrthogResidual_apply]
    ring
  rw [hfun]
  exact ⟨h₁.aemeasurable.add h₂.aemeasurable, hmap⟩

private theorem charFun_sqrt_mul_gaussianReal_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {A G' : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioo 0 2) {s γ_A : ℝ≥0}
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {v : ℝ} (hv : 0 ≤ v) (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG' : HasLaw G' (gaussianReal 0 v.toNNReal) P) (hind : IndepFun A G' P) (t : ℝ) :
    charFun (P.map (fun ω ↦ Real.sqrt (A ω) * G' ω)) t =
      Complex.exp (-(((1 / 2 * v * (γ_A : ℝ)) ^ (α / 2) * |t| ^ α : ℝ) : ℂ)) := by
  let _ : IsProbabilityMeasure P := hG'.isProbabilityMeasure
  let _ : IsProbabilityMeasure (subordinatorMeasure α s) :=
    isProbabilityMeasure_subordinatorMeasure hα s
  have hprod := (indepFun_iff_hasLaw_prodMk_prod hA hG').mp hind
  have hmap : P.map (fun ω ↦ Real.sqrt (A ω) * G' ω) =
      ((subordinatorMeasure α s).prod (gaussianReal 0 v.toNNReal)).map
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) := by
    have hcomp : (fun ω ↦ Real.sqrt (A ω) * G' ω) =
        (fun p : ℝ × ℝ ↦ Real.sqrt p.1 * p.2) ∘ (fun ω ↦ (A ω, G' ω)) := rfl
    rw [hcomp, ← AEMeasurable.map_map_of_aemeasurable (by fun_prop) hprod.aemeasurable,
      hprod.map_eq]
  have hint : Integrable
      (fun p : ℝ × ℝ ↦ Complex.exp ((t : ℂ) * ((Real.sqrt p.1 * p.2 : ℝ) : ℂ) * Complex.I))
      ((subordinatorMeasure α s).prod (gaussianReal 0 v.toNNReal)) := by
    refine Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun p ↦ ?_)
    rw [← Complex.ofReal_mul, Complex.norm_exp_ofReal_mul_I]
  rw [hmap, charFun_apply_real, integral_map (by fun_prop) (by fun_prop), integral_prod _ hint]
  set u : ℝ := 1 / 2 * v * t ^ 2
  have hu : 0 ≤ u := mul_nonneg (mul_nonneg (by norm_num) hv) (sq_nonneg t)
  have hinner : ∀ᵐ a ∂(subordinatorMeasure α s),
      (∫ g : ℝ, Complex.exp ((t : ℂ) * ((Real.sqrt a * g : ℝ) : ℂ) * Complex.I)
        ∂gaussianReal 0 v.toNNReal) = ((Real.exp (-u * a) : ℝ) : ℂ) := by
    filter_upwards [ae_nonneg_subordinatorMeasure hα s] with a ha
    have hrew : (fun g : ℝ ↦ Complex.exp ((t : ℂ) * ((Real.sqrt a * g : ℝ) : ℂ) * Complex.I)) =
        fun g : ℝ ↦ Complex.exp (((Real.sqrt a * t : ℝ) : ℂ) * (g : ℂ) * Complex.I) := by
      ext g; congr 1; push_cast; ring
    rw [hrew, ← charFun_apply_real, charFun_gaussianReal, Complex.ofReal_exp]
    congr 1
    have hsq : ((Real.sqrt a * t : ℝ) : ℂ) ^ 2 = ((a * t ^ 2 : ℝ) : ℂ) := by
      norm_cast; rw [mul_pow, Real.sq_sqrt ha]
    rw [hsq]; push_cast; rw [Real.coe_toNNReal _ hv]; dsimp [u]; push_cast; ring
  have h_ofReal : ∫ a, ((Real.exp (-u * a) : ℝ) : ℂ) ∂(subordinatorMeasure α s) =
      ((∫ a, Real.exp (-u * a) ∂(subordinatorMeasure α s) : ℝ) : ℂ) := integral_ofReal
  rw [integral_congr_ae hinner, h_ofReal,
    integral_exp_neg_mul_subordinatorMeasure_of_scale_eq hα hs hu,
    Complex.ofReal_exp, Complex.ofReal_neg]
  congr 2
  have hmul : (γ_A : ℝ) * u = (1 / 2 * v * (γ_A : ℝ)) * |t| ^ (2 : ℝ) := by
    dsimp [u]; rw [Real.rpow_two, sq_abs]; ring
  rw [hmul, Real.mul_rpow (mul_nonneg (mul_nonneg (by norm_num) hv) γ_A.coe_nonneg)
      (Real.rpow_nonneg (abs_nonneg t) _),
    ← Real.rpow_mul (abs_nonneg t), mul_div_cancel₀ _ two_ne_zero]

/-- Characteristic function of the sub-Gaussian estimation error `E = √A (b G₂ - G₁)`:
`φ_E(t) = exp (- (1 / 2 * σ_G²(b) * γ_A) ^ (α / 2) * |t| ^ α)`. -/
theorem charFun_subGaussianEstError [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2) {s γ_A : ℝ≥0}
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1) (b : ℝ)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) (t : ℝ) :
    charFun (P.map (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))) t =
      Complex.exp (-((subGaussianErrorObj α ρ σ₁ σ₂ γ_A b * |t| ^ α : ℝ) : ℂ)) := by
  have hG_err := hasLaw_subGaussian_error_gaussian hσ₂ hρ b hG
  have hindAG : IndepFun A (fun ω ↦ b * G ω 1 - G ω 0) P :=
    hind.comp (φ := id) (ψ := fun v : EuclideanSpace ℝ (Fin 2) ↦ b * v 1 - v 0)
      measurable_id (by fun_prop)
  simpa only [subGaussianEstError_def, subGaussianErrorObj_apply] using
    charFun_sqrt_mul_gaussianReal_eq hα hs (subGaussianErrorVar_nonneg hρ σ₁ σ₂ b) hA hG_err
      hindAG t

/-- The estimation error `E = √A (b G₂ - G₁)` follows the centered symmetric `α`-stable law
`stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b) 0`. -/
theorem hasLaw_subGaussianEstError [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2) {s γ_A : ℝ≥0}
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1) (b : ℝ)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b) 0) P := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG_err := hasLaw_subGaussian_error_gaussian hσ₂ hρ b hG
  have hae : AEMeasurable (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1)) P :=
    (Real.continuous_sqrt.measurable.comp_aemeasurable hA.aemeasurable).mul hG_err.aemeasurable
  let _ : IsProbabilityMeasure (P.map (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))) :=
    isProbabilityMeasure_map_ae hae
  refine ⟨hae, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  rw [charFun_subGaussianEstError hα hs hσ₂ hρ b hA hG hind t]
  have hα_Ioc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  set sE := subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b
  have hψ : stableCharacteristicExponent α 0 (sE * t) = ((-|sE * t| ^ α : ℝ) : ℂ) :=
    Complex.ext (by simp [hα.1.ne']) (by rw [stableCharacteristicExponent_im_eq_mul]; simp)
  rw [charFun_stableMeasure hα_Ioc (by simp), hψ, abs_mul, abs_of_nonneg sE.coe_nonneg,
    Real.mul_rpow sE.coe_nonneg (abs_nonneg t),
    subGaussianErrorDispersion_rpow hρ α σ₁ σ₂ γ_A b]
  congr 1; simp

/-- Specialization of `hasLaw_subGaussianEstError` to the canonical cosine subordinator scale
`subordinatorCosScale α = cos(π α / 4) ^ (2 / α)` (`γ_A = 1`). -/
theorem hasLaw_subGaussianEstError_cosScale [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1) (b : ℝ)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ 1 b) 0) P := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  exact hasLaw_subGaussianEstError hα hs hσ₂ hρ b hA hG hind

/-- Marginal centered symmetric `α`-stable law of the first coordinate `X = √A G₁` in the
sub-Gaussian model (`\eqref{eq:subGauss}`). -/
theorem hasLaw_subGaussianX [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2) {s γ_A : ℝ≥0}
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianX A (fun ω ↦ G ω 0))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A 0) 0) P := by
  have hneg := hasLaw_neg_stableMeasure (hasLaw_subGaussianEstError hα hs hσ₂ hρ 0 hA hG hind)
  have hfun : (fun ω ↦ -subGaussianEstError 0 A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1) ω) =
      subGaussianX A (fun ω ↦ G ω 0) := by
    ext ω; simp [subGaussianEstError_apply, subGaussianX_apply]
  simpa only [hfun, neg_zero] using hneg

/-- Marginal centered symmetric `α`-stable law of the second coordinate `Y = √A G₂` in the
sub-Gaussian model (`\eqref{eq:subGauss}`). -/
theorem hasLaw_subGaussianY [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2) {s γ_A : ℝ≥0}
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianY A (fun ω ↦ G ω 1))
      (stableMeasure α 0 (Real.sqrt (1 / 2 * σ₂ ^ 2 * (γ_A : ℝ))).toNNReal 0) P := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG₂ := hasLaw_subGaussian_G2_coord hρ hG
  have hindAG₂ : IndepFun A (fun ω ↦ G ω 1) P :=
    hind.comp (φ := id) (ψ := fun v : EuclideanSpace ℝ (Fin 2) ↦ v 1) measurable_id (by fun_prop)
  have hae : AEMeasurable (subGaussianY A (fun ω ↦ G ω 1)) P := by
    rw [subGaussianY_def]
    exact (Real.continuous_sqrt.measurable.comp_aemeasurable hA.aemeasurable).mul hG₂.aemeasurable
  let _ : IsProbabilityMeasure (P.map (subGaussianY A (fun ω ↦ G ω 1))) :=
    isProbabilityMeasure_map_ae hae
  refine ⟨hae, ?_⟩
  apply Measure.ext_of_charFun
  funext t
  have hcf := charFun_sqrt_mul_gaussianReal_eq hα hs (sq_nonneg σ₂) hA hG₂ hindAG₂ t
  rw [subGaussianY_def, hcf]
  set sY : ℝ≥0 := (Real.sqrt (1 / 2 * σ₂ ^ 2 * (γ_A : ℝ))).toNNReal
  have hsY_rpow : (sY : ℝ) ^ α = (1 / 2 * σ₂ ^ 2 * (γ_A : ℝ)) ^ (α / 2) := by
    rw [Real.coe_toNNReal _ (Real.sqrt_nonneg _), Real.sqrt_eq_rpow,
      ← Real.rpow_mul (by positivity)]
    congr 1; ring
  have hα_Ioc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  have hψ : stableCharacteristicExponent α 0 (sY * t) = ((-|sY * t| ^ α : ℝ) : ℂ) :=
    Complex.ext (by simp [hα.1.ne']) (by rw [stableCharacteristicExponent_im_eq_mul]; simp)
  rw [charFun_stableMeasure hα_Ioc (by simp), hψ, abs_mul, abs_of_nonneg sY.coe_nonneg,
    Real.mul_rpow sY.coe_nonneg (abs_nonneg t), hsY_rpow]
  congr 1; simp

/-- For `σ₂ ≠ 0`, `subGaussianSlope ρ σ₁ σ₂ = ρ * (σ₁ / σ₂)` minimizes `subGaussianErrorVar`
globally over `ℝ`. -/
theorem isMinOn_subGaussianErrorVar {σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (ρ σ₁ : ℝ) :
    IsMinOn (subGaussianErrorVar ρ σ₁ σ₂) univ (subGaussianSlope ρ σ₁ σ₂) := by
  intro b _
  change subGaussianErrorVar ρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂) ≤ subGaussianErrorVar ρ σ₁ σ₂ b
  rw [subGaussianErrorVar_slope hσ₂, subGaussianErrorVar_eq_sq_add]
  linarith [sq_nonneg (b * σ₂ - ρ * σ₁)]

/-- For `σ₂ ≠ 0`, `subGaussianSlope ρ σ₁ σ₂` is the strict unique global minimizer of
`subGaussianErrorVar`. -/
theorem subGaussianErrorVar_gt_of_ne {σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (ρ σ₁ : ℝ)
    {b : ℝ} (hb : b ≠ subGaussianSlope ρ σ₁ σ₂) :
    subGaussianErrorVar ρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂) <
      subGaussianErrorVar ρ σ₁ σ₂ b := by
  rw [subGaussianErrorVar_slope hσ₂, subGaussianErrorVar_eq_sq_add]
  have hne : b * σ₂ - ρ * σ₁ ≠ 0 := by
    have hfactor : b * σ₂ - ρ * σ₁ = (b - subGaussianSlope ρ σ₁ σ₂) * σ₂ := by
      rw [subGaussianSlope_def]
      field_simp [hσ₂]
    rw [hfactor]
    exact mul_ne_zero (sub_ne_zero.mpr hb) hσ₂
  linarith [sq_pos_of_ne_zero hne]

/-- For `0 < α`, `σ₂ ≠ 0`, and `|ρ| ≤ 1`, `subGaussianSlope ρ σ₁ σ₂` globally minimizes the
characteristic exponent scale objective `subGaussianErrorObj α ρ σ₁ σ₂ γ_A`. -/
theorem isMinOn_subGaussianErrorObj {α ρ σ₁ σ₂ : ℝ} (hα : 0 < α) (hσ₂ : σ₂ ≠ 0)
    (hρ : |ρ| ≤ 1) (γ_A : ℝ≥0) :
    IsMinOn (subGaussianErrorObj α ρ σ₁ σ₂ γ_A) univ (subGaussianSlope ρ σ₁ σ₂) := by
  intro b hb
  change subGaussianErrorObj α ρ σ₁ σ₂ γ_A (subGaussianSlope ρ σ₁ σ₂) ≤
    subGaussianErrorObj α ρ σ₁ σ₂ γ_A b
  simp only [subGaussianErrorObj_apply]
  refine Real.rpow_le_rpow
    (mul_nonneg (mul_nonneg (by norm_num)
      (subGaussianErrorVar_nonneg hρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂))) γ_A.coe_nonneg)
    (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (isMinOn_subGaussianErrorVar hσ₂ ρ σ₁ hb) (by norm_num))
      γ_A.coe_nonneg) (div_nonneg hα.le zero_le_two)

/-- For `0 < α`, `σ₂ ≠ 0`, `|ρ| ≤ 1`, and `0 < γ_A`, `subGaussianSlope ρ σ₁ σ₂` is the strict
unique global minimizer of `subGaussianErrorObj α ρ σ₁ σ₂ γ_A`. -/
theorem subGaussianErrorObj_gt_of_ne {α ρ σ₁ σ₂ : ℝ} (hα : 0 < α) (hσ₂ : σ₂ ≠ 0)
    (hρ : |ρ| ≤ 1) {γ_A : ℝ≥0} (hγ_A : 0 < γ_A)
    {b : ℝ} (hb : b ≠ subGaussianSlope ρ σ₁ σ₂) :
    subGaussianErrorObj α ρ σ₁ σ₂ γ_A (subGaussianSlope ρ σ₁ σ₂) <
      subGaussianErrorObj α ρ σ₁ σ₂ γ_A b := by
  simp only [subGaussianErrorObj_apply]
  refine Real.rpow_lt_rpow
    (mul_nonneg (mul_nonneg (by norm_num)
      (subGaussianErrorVar_nonneg hρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂))) γ_A.coe_nonneg)
    (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (subGaussianErrorVar_gt_of_ne hσ₂ ρ σ₁ hb) (by norm_num))
      (NNReal.coe_pos.mpr hγ_A)) (div_pos hα two_pos)

/-- For `σ₂ ≠ 0`, `subGaussianSlope ρ σ₁ σ₂` globally minimizes the error dispersion
`subGaussianErrorDispersion ρ σ₁ σ₂ γ_A`. -/
theorem isMinOn_subGaussianErrorDispersion {σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (ρ σ₁ : ℝ) (γ_A : ℝ≥0) :
    IsMinOn (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A) univ (subGaussianSlope ρ σ₁ σ₂) := by
  intro b hb
  change subGaussianErrorDispersion ρ σ₁ σ₂ γ_A (subGaussianSlope ρ σ₁ σ₂) ≤
    subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b
  rw [← NNReal.coe_le_coe, coe_subGaussianErrorDispersion, coe_subGaussianErrorDispersion]
  exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (isMinOn_subGaussianErrorVar hσ₂ ρ σ₁ hb) (by norm_num))
    γ_A.coe_nonneg)

/-- For `σ₂ ≠ 0`, `|ρ| ≤ 1`, and `0 < γ_A`, `subGaussianSlope ρ σ₁ σ₂` is the strict unique
global minimizer of `subGaussianErrorDispersion ρ σ₁ σ₂ γ_A`. -/
theorem subGaussianErrorDispersion_gt_of_ne {ρ σ₁ σ₂ : ℝ} (hσ₂ : σ₂ ≠ 0) (hρ : |ρ| ≤ 1)
    {γ_A : ℝ≥0} (hγ_A : 0 < γ_A) {b : ℝ} (hb : b ≠ subGaussianSlope ρ σ₁ σ₂) :
    subGaussianErrorDispersion ρ σ₁ σ₂ γ_A (subGaussianSlope ρ σ₁ σ₂) <
      subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b := by
  rw [← NNReal.coe_lt_coe, coe_subGaussianErrorDispersion, coe_subGaussianErrorDispersion]
  exact (Real.sqrt_lt_sqrt_iff
    (mul_nonneg (mul_nonneg (by norm_num)
      (subGaussianErrorVar_nonneg hρ σ₁ σ₂ (subGaussianSlope ρ σ₁ σ₂))) γ_A.coe_nonneg)).mpr
    (mul_lt_mul_of_pos_right
      (mul_lt_mul_of_pos_left (subGaussianErrorVar_gt_of_ne hσ₂ ρ σ₁ hb) (by norm_num))
      (NNReal.coe_pos.mpr hγ_A))

/-- **Theorem 3 (Section IV-B, Dispersion-Optimal Linear Estimator for Sub-Gaussian `SαS`
Vectors).**
For the sub-Gaussian `SαS` vector `(X, Y) = √A (G₁, G₂)` with `α ∈ (0, 2)`,
`s = γ_A * cos(π α / 4) ^ (2 / α)`, `0 < γ_A`, `0 < σ₂`, and `|ρ| ≤ 1`:
1. For every `b : ℝ`, the estimation error `E = b Y - X = √A (b G₂ - G₁)` has centered symmetric
   `α`-stable law `stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b) 0`.
2. The error dispersion is globally minimized at `b = subGaussianSlope ρ σ₁ σ₂`.
3. `subGaussianSlope ρ σ₁ σ₂` is the strict unique global minimizer of the error dispersion. -/
theorem optimal_subGaussian_dispersion_estimator [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s γ_A : ℝ≥0} (hγ_A : 0 < γ_A)
    (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    (∀ b : ℝ, HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b) 0) P) ∧
    IsMinOn (subGaussianErrorDispersion ρ σ₁ σ₂ γ_A) univ (subGaussianSlope ρ σ₁ σ₂) ∧
    (∀ b ≠ subGaussianSlope ρ σ₁ σ₂,
      subGaussianErrorDispersion ρ σ₁ σ₂ γ_A (subGaussianSlope ρ σ₁ σ₂) <
        subGaussianErrorDispersion ρ σ₁ σ₂ γ_A b) :=
  ⟨fun b ↦ hasLaw_subGaussianEstError hα hs hσ₂ hρ b hA hG hind,
    isMinOn_subGaussianErrorDispersion hσ₂.ne' ρ σ₁ γ_A,
    fun _ hb ↦ subGaussianErrorDispersion_gt_of_ne hσ₂.ne' hρ hγ_A hb⟩

/-- Specialization of `hasLaw_subGaussianX` to the canonical cosine subordinator scale
`s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)` (`γ_A = 1`). -/
theorem hasLaw_subGaussianX_cosScale [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianX A (fun ω ↦ G ω 0))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ 1 0) 0) P := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  exact hasLaw_subGaussianX hα hs hσ₂ hρ hA hG hind

/-- Specialization of `hasLaw_subGaussianY` to the canonical cosine subordinator scale
`s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)` (`γ_A = 1`). -/
theorem hasLaw_subGaussianY_cosScale [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    HasLaw (subGaussianY A (fun ω ↦ G ω 1))
      (stableMeasure α 0 (Real.sqrt (1 / 2 * σ₂ ^ 2)).toNNReal 0) P := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  simpa only [NNReal.coe_one, mul_one] using hasLaw_subGaussianY hα hs hσ₂ hρ hA hG hind

/-- Joint elliptically contoured `SαS` property (`\eqref{eq:subGauss}`): for every linear
combination `(t₁, t₂) : ℝ × ℝ`, `t₁ X + t₂ Y = √A (t₁ G₁ + t₂ G₂)` follows a centered
symmetric `α`-stable law with dispersion
`√(1 / 2 * (t₁² σ₁² + 2 ρ t₁ t₂ σ₁ σ₂ + t₂² σ₂²))`. -/
theorem hasLaw_subGaussian_linearComb_cosScale [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) (t₁ t₂ : ℝ) :
    HasLaw (fun ω ↦ t₁ * subGaussianX A (fun ω ↦ G ω 0) ω +
        t₂ * subGaussianY A (fun ω ↦ G ω 1) ω)
      (stableMeasure α 0
        (Real.sqrt (1 / 2 * (t₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * t₁ * t₂ * σ₁ * σ₂ +
          t₂ ^ 2 * σ₂ ^ 2))).toNNReal 0) P := by
  by_cases ht₁ : t₁ = 0
  · subst ht₁
    have haff := hasLaw_affine_stableMeasure 0 t₂ (Or.inr ⟨⟨hα.1, hα.2.le⟩, by simp⟩)
      (hasLaw_subGaussianY_cosScale hα hσ₂ hρ hA hG hind)
    have hfun : (fun ω ↦ (0 : ℝ) + t₂ * subGaussianY A (fun ω ↦ G ω 1) ω) =
        fun ω ↦ 0 * subGaussianX A (fun ω ↦ G ω 0) ω + t₂ * subGaussianY A (fun ω ↦ G ω 1) ω := by
      ext ω; ring
    have hscale : ‖t₂‖₊ * (Real.sqrt (1 / 2 * σ₂ ^ 2)).toNNReal =
        (Real.sqrt (1 / 2 * (0 ^ 2 * σ₁ ^ 2 + 2 * ρ * 0 * t₂ * σ₁ * σ₂ +
          t₂ ^ 2 * σ₂ ^ 2))).toNNReal := by
      ext
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      rw [← Real.sqrt_sq_eq_abs t₂, ← Real.sqrt_mul (sq_nonneg t₂)]
      congr 1; ring
    rw [← hfun, ← hscale]
    simpa only [mul_zero, zero_add] using haff
  · have haff := hasLaw_affine_stableMeasure 0 (-t₁) (Or.inl (neg_ne_zero.mpr ht₁))
      (hasLaw_subGaussianEstError_cosScale hα hσ₂ hρ (-t₂ / t₁) hA hG hind)
    have hfun : (fun ω ↦ (0 : ℝ) + -t₁ *
          subGaussianEstError (-t₂ / t₁) A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1) ω) =
        fun ω ↦ t₁ * subGaussianX A (fun ω ↦ G ω 0) ω +
          t₂ * subGaussianY A (fun ω ↦ G ω 1) ω := by
      ext ω; rw [subGaussianEstError_eq_sub]; field_simp [ht₁]; ring
    have hscale : ‖-t₁‖₊ * subGaussianErrorDispersion ρ σ₁ σ₂ 1 (-t₂ / t₁) =
        (Real.sqrt (1 / 2 * (t₁ ^ 2 * σ₁ ^ 2 + 2 * ρ * t₁ * t₂ * σ₁ * σ₂ +
          t₂ ^ 2 * σ₂ ^ 2))).toNNReal := by
      ext
      simp only [NNReal.coe_mul, coe_nnNorm, Real.norm_eq_abs, abs_neg,
        coe_subGaussianErrorDispersion, NNReal.coe_one, mul_one,
        Real.coe_toNNReal _ (Real.sqrt_nonneg _)]
      rw [← Real.sqrt_sq_eq_abs t₁, ← Real.sqrt_mul (sq_nonneg t₁)]
      congr 1; rw [subGaussianErrorVar_apply]; field_simp [ht₁]; ring
    rw [← hfun, ← hscale]
    simpa only [mul_zero, zero_add] using haff

/-- Direct specialization of `optimal_subGaussian_dispersion_estimator` to the canonical cosine
subordinator scale `s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)` (`γ_A = 1`). -/
theorem optimal_subGaussian_dispersion_estimator_cosScale [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    (∀ b : ℝ, HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
      (stableMeasure α 0 (subGaussianErrorDispersion ρ σ₁ σ₂ 1 b) 0) P) ∧
    IsMinOn (subGaussianErrorDispersion ρ σ₁ σ₂ 1) univ (subGaussianSlope ρ σ₁ σ₂) ∧
    (∀ b ≠ subGaussianSlope ρ σ₁ σ₂,
      subGaussianErrorDispersion ρ σ₁ σ₂ 1 (subGaussianSlope ρ σ₁ σ₂) <
        subGaussianErrorDispersion ρ σ₁ σ₂ 1 b) := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  exact optimal_subGaussian_dispersion_estimator hα one_pos hs hσ₂ hρ hA hG hind

private theorem cos_pi_mul_div_four_lt_one {α : ℝ} (hα : α ∈ Ioo 0 2) :
    Real.cos (Real.pi * α / 4) < 1 := by
  have harg_pos : 0 < Real.pi * α / 4 := by positivity [Real.pi_pos, hα.1]
  have harg_le : Real.pi * α / 4 ≤ Real.pi := by nlinarith [Real.pi_pos, hα.2]
  simpa only [Real.cos_zero] using
    Real.strictAntiOn_cos ⟨le_rfl, Real.pi_pos.le⟩ ⟨harg_pos.le, harg_le⟩ harg_pos

private theorem cos_pi_mul_div_four_pos' {α : ℝ} (hα : α ∈ Ioo 0 2) :
    0 < Real.cos (Real.pi * α / 4) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 : 0 < Real.pi * α / 4 := div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
  have h2 : Real.pi * α < Real.pi * 2 := mul_lt_mul_of_pos_left hα.2 Real.pi_pos
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

private theorem subGaussianErrorVar_pos_of_lt {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hρ : |ρ| < 1)
    (b : ℝ) : 0 < subGaussianErrorVar ρ σ₁ σ₂ b := by
  rw [subGaussianErrorVar_eq_sq_add]
  have h1 : 0 < 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  linarith [sq_nonneg (b * σ₂ - ρ * σ₁), mul_pos (sq_pos_of_pos hσ₁) h1]

/-- Counterexample for the intermediate Laplace-transform typo in the proof of Theorem 3
(`Heavy-Tailed-Estimation.tex:1052`): the paper writes `E[e^{-u A}] = exp(-|γ_A u|^{α/2})`
instead of `exp(-u^{α/2})` when `γ_A = cos(π α / 4)^{2 / α}`. -/
theorem subordinator_cosScale_laplace_ne_paper_formula [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {α : ℝ} (hα : α ∈ Ioo 0 2)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    {u : ℝ} (hu : 0 < u) :
    ∫ ω, Real.exp (-u * A ω) ∂P ≠
      Real.exp (-|((subordinatorCosScale α : ℝ) * u)| ^ (α / 2)) := by
  have hcos_lt := cos_pi_mul_div_four_lt_one hα
  have hcos_pos := cos_pi_mul_div_four_pos' hα
  have hlhs : ∫ ω, Real.exp (-u * A ω) ∂P = Real.exp (-(u ^ (α / 2))) := by
    have hcomp := hA.integral_comp (f := fun a : ℝ ↦ Real.exp (-u * a))
      (by fun_prop)
    rw [Function.comp_def] at hcomp
    rw [hcomp, integral_exp_neg_mul_subordinatorMeasure_cosScale hα hu.le]
  have hrhs_exp : |((subordinatorCosScale α : ℝ) * u)| ^ (α / 2) =
      Real.cos (Real.pi * α / 4) * u ^ (α / 2) := by
    have hs_pos : 0 < (subordinatorCosScale α : ℝ) :=
      NNReal.coe_pos.mpr (subordinatorCosScale_pos hα)
    rw [abs_of_pos (mul_pos hs_pos hu), coe_subordinatorCosScale hα,
      Real.mul_rpow (Real.rpow_pos_of_pos hcos_pos _).le hu.le, ← Real.rpow_mul hcos_pos.le,
      div_mul_div_cancel₀ hα.1.ne', div_self two_ne_zero, Real.rpow_one]
  rw [hlhs, hrhs_exp]
  intro hEq
  have hlin := neg_inj.mp (Real.exp_strictMono.injective hEq)
  have hu_pos : 0 < u ^ (α / 2) := Real.rpow_pos_of_pos hu _
  nlinarith

/-- Counterexample for the intermediate characteristic-function typo in the proof of Theorem 3
(`Heavy-Tailed-Estimation.tex:1057`): the paper writes `exp(-(1/2 * σ_G²(b) * γ_A)^{α/2} |t|^α)`
with `γ_A = cos(π α / 4)^{2 / α}` instead of `exp(-(1/2 * σ_G²(b))^{α/2} |t|^α)`. -/
theorem subGaussianEstError_charFun_ne_paper_formula [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) (b : ℝ)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) {t : ℝ} (ht : t ≠ 0) :
    charFun (P.map (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))) t ≠
      Complex.exp (-(((1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b *
        (subordinatorCosScale α : ℝ)) ^ (α / 2) * |t| ^ α : ℝ) : ℂ)) := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  have hcf := charFun_subGaussianEstError hα hs hσ₂ hρ.le b hA hG hind t
  have hvar_pos := subGaussianErrorVar_pos_of_lt hσ₁ hρ (σ₂ := σ₂) b
  have hs_lt_one : (subordinatorCosScale α : ℝ) ^ (α / 2) < 1 := by
    rw [coe_subordinatorCosScale hα, ← Real.rpow_mul (cos_pi_mul_div_four_pos' hα).le,
      div_mul_div_cancel₀ hα.1.ne', div_self two_ne_zero, Real.rpow_one]
    exact cos_pi_mul_div_four_lt_one hα
  intro hEq
  rw [hcf] at hEq
  have hnorm := congrArg norm hEq
  simp only [Complex.norm_exp, Complex.neg_re, Complex.ofReal_re] at hnorm
  have hlin := neg_inj.mp (Real.exp_strictMono.injective hnorm)
  have hlhs_pos : 0 < subGaussianErrorObj α ρ σ₁ σ₂ 1 b * |t| ^ α := by
    rw [subGaussianErrorObj_apply, NNReal.coe_one, mul_one]
    exact mul_pos (Real.rpow_pos_of_pos (mul_pos (by norm_num) hvar_pos) _)
      (Real.rpow_pos_of_pos (abs_pos.mpr ht) _)
  have hsplit : (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b * (subordinatorCosScale α : ℝ)) ^ (α / 2) *
      |t| ^ α =
      (subGaussianErrorObj α ρ σ₁ σ₂ 1 b * |t| ^ α) * (subordinatorCosScale α : ℝ) ^ (α / 2) := by
    rw [subGaussianErrorObj_apply, NNReal.coe_one, mul_one,
      Real.mul_rpow (mul_pos (by norm_num) hvar_pos).le
        (NNReal.coe_nonneg (subordinatorCosScale α))]
    ring
  rw [hsplit] at hlin
  nlinarith

/-- Counterexample for the scale claimed in the proof of Theorem 3
(`Heavy-Tailed-Estimation.tex:1057, 1061`): writing `γ(b) = (1/2 * σ_G²(b) * γ_A)^{α/2}` (with
`γ_A = cos(π α / 4)^{2 / α}`) as the Nolan `S₀` scale of `E` is false whenever
`(1/2 * σ_G²(b) * γ_A)^α ≠ 1/2 * σ_G²(b)`. -/
theorem subGaussianEstError_dispersion_ne_paper_formula [MeasurableSpace Ω] {P : Measure Ω}
    {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)} {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) (b : ℝ)
    (hne : (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b *
      (subordinatorCosScale α : ℝ)) ^ α ≠ 1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ¬ HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
        (stableMeasure α 0
          ((1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b *
            (subordinatorCosScale α : ℝ)) ^ (α / 2)).toNNReal 0) P := by
  intro hBad
  have hGood := hasLaw_subGaussianEstError_cosScale hα hσ₂ hρ.le b hA hG hind
  have hcf := congrArg (fun μ : Measure ℝ ↦ ‖charFun μ 1‖) (hGood.map_eq.symm.trans hBad.map_eq)
  have hα_Ioc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  rw [norm_charFun_stableMeasure hα_Ioc (by simp), norm_charFun_stableMeasure hα_Ioc (by simp)]
    at hcf
  have hlin := neg_inj.mp (Real.exp_strictMono.injective hcf)
  have hvar_pos : 0 < 1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b :=
    mul_pos (by norm_num) (subGaussianErrorVar_pos_of_lt hσ₁ hρ b)
  have hbad_nn : 0 ≤ (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b *
      (subordinatorCosScale α : ℝ)) ^ (α / 2) :=
    Real.rpow_nonneg (mul_nonneg hvar_pos.le (NNReal.coe_nonneg _)) _
  rw [mul_one, mul_one, NNReal.abs_eq, NNReal.abs_eq, coe_subGaussianErrorDispersion,
    NNReal.coe_one, mul_one, Real.coe_toNNReal _ hbad_nn,
    Real.sqrt_eq_rpow, ← Real.rpow_mul hvar_pos.le,
    ← Real.rpow_mul (mul_nonneg hvar_pos.le (NNReal.coe_nonneg _))] at hlin
  have hpow : (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b) ^ (α / 2) =
      ((1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b *
        (subordinatorCosScale α : ℝ)) ^ α) ^ (α / 2) := by
    have h1 : (1 / 2 : ℝ) * α = α / 2 := by ring
    have h2 : α / 2 * α = α * (α / 2) := by ring
    rw [h1, h2, Real.rpow_mul (mul_nonneg hvar_pos.le (NNReal.coe_nonneg _))] at hlin
    exact hlin
  have hinj := (Real.rpow_left_inj hvar_pos.le
    (Real.rpow_nonneg (mul_nonneg hvar_pos.le (NNReal.coe_nonneg _)) _)
    (div_pos hα.1 two_pos).ne').mp hpow
  exact hne hinj.symm

/-- Counterexample for interpreting `(1 / 2 * σ_G²(b)) ^ (α / 2)` (rather than
`√(1 / 2 * σ_G²(b))`) as the Nolan `S₀` scale of `E`: whenever `α ≠ 1` and
`1 / 2 * σ_G²(b) ≠ 1`, `(1 / 2 * σ_G²(b)) ^ (α / 2) ≠ (1 / 2 * σ_G²(b)) ^ (1 / 2)`. -/
theorem subGaussianEstError_dispersion_ne_rpow_half_alpha [MeasurableSpace Ω]
    {P : Measure Ω} {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) (hα1 : α ≠ 1)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1) (b : ℝ)
    (hvar : 1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b ≠ 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ¬ HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
        (stableMeasure α 0
          ((1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b) ^ (α / 2)).toNNReal 0) P := by
  intro hBad
  have hGood := hasLaw_subGaussianEstError_cosScale hα hσ₂ hρ.le b hA hG hind
  have hcf := congrArg (fun μ : Measure ℝ ↦ ‖charFun μ 1‖) (hGood.map_eq.symm.trans hBad.map_eq)
  have hα_Ioc : α ∈ Ioc 0 2 := ⟨hα.1, hα.2.le⟩
  rw [norm_charFun_stableMeasure hα_Ioc (by simp), norm_charFun_stableMeasure hα_Ioc (by simp)]
    at hcf
  have hlin := neg_inj.mp (Real.exp_strictMono.injective hcf)
  have hvar_pos : 0 < 1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b :=
    mul_pos (by norm_num) (subGaussianErrorVar_pos_of_lt hσ₁ hρ b)
  have hbad_nn : 0 ≤ (1 / 2 * subGaussianErrorVar ρ σ₁ σ₂ b) ^ (α / 2) :=
    (Real.rpow_pos_of_pos hvar_pos _).le
  rw [mul_one, mul_one, NNReal.abs_eq, NNReal.abs_eq, coe_subGaussianErrorDispersion,
    NNReal.coe_one, mul_one, Real.coe_toNNReal _ hbad_nn, Real.sqrt_eq_rpow] at hlin
  have hpow := (Real.rpow_left_inj (Real.rpow_pos_of_pos hvar_pos _).le hbad_nn
    hα.1.ne').mp hlin
  have hdiv : (1 / 2 : ℝ) = α / 2 := (Real.rpow_right_inj hvar_pos hvar).mp hpow
  exact hα1 (by linarith)

end DispersionOptimal

section LinearMAP

/-- The conditional density `p_{X | (Y, A)}(x | (y, a)) = N(β y, a τ²)(x)` of `X` given
`(Y = y, A = a)`. -/
def subGaussianCondPDFGivenYA (ρ σ₁ σ₂ y a x : ℝ) : ℝ :=
  gaussianPDFReal (subGaussianSlope ρ σ₁ σ₂ * y) (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal x

theorem subGaussianCondPDFGivenYA_def (ρ σ₁ σ₂ y a : ℝ) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a =
      gaussianPDFReal (subGaussianSlope ρ σ₁ σ₂ * y)
        (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal := by rfl

@[simp, grind =]
theorem subGaussianCondPDFGivenYA_apply (ρ σ₁ σ₂ y a x : ℝ) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x =
      gaussianPDFReal (subGaussianSlope ρ σ₁ σ₂ * y)
        (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal x := by rfl

/-- The conditional density `subGaussianCondPDFGivenYA` is everywhere nonnegative. -/
theorem subGaussianCondPDFGivenYA_nonneg (ρ σ₁ σ₂ y a x : ℝ) :
    0 ≤ subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x :=
  gaussianPDFReal_nonneg _ _ _

/-- Value of `subGaussianCondPDFGivenYA` at its conditional mean `x = β y`. -/
theorem subGaussianCondPDFGivenYA_at_slope (ρ σ₁ σ₂ y a : ℝ) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a (subGaussianSlope ρ σ₁ σ₂ * y) =
      (Real.sqrt (2 * Real.pi * ((a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal : ℝ)))⁻¹ := by
  rw [subGaussianCondPDFGivenYA_apply, gaussianPDFReal_def]
  simp

/-- For all `a, x : ℝ`, `subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x` is bounded above by its value at
`x = subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem subGaussianCondPDFGivenYA_le (ρ σ₁ σ₂ y a x : ℝ) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x ≤
      subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a (subGaussianSlope ρ σ₁ σ₂ * y) := by
  rw [subGaussianCondPDFGivenYA_apply, subGaussianCondPDFGivenYA_at_slope, gaussianPDFReal_def]
  set v := ((a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal : ℝ)
  have hexp : Real.exp (-(x - subGaussianSlope ρ σ₁ σ₂ * y) ^ 2 / (2 * v)) ≤ 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x - subGaussianSlope ρ σ₁ σ₂ * y) ^ 2 / (2 * v))
      ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 :=
        mul_le_mul_of_nonneg_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _

/-- For `0 < σ₁`, `|ρ| < 1`, `0 < a`, and `x ≠ subGaussianSlope ρ σ₁ σ₂ * y`,
`subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x` is strictly smaller than its value at
`subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem subGaussianCondPDFGivenYA_lt_of_ne {ρ σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hρ : |ρ| < 1)
    (σ₂ y : ℝ) {a : ℝ} (ha : 0 < a) {x : ℝ} (hx : x ≠ subGaussianSlope ρ σ₁ σ₂ * y) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x <
      subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a (subGaussianSlope ρ σ₁ σ₂ * y) := by
  rw [subGaussianCondPDFGivenYA_apply, subGaussianCondPDFGivenYA_at_slope, gaussianPDFReal_def]
  have hva : 0 < a * (subGaussianCondVar ρ σ₁ : ℝ) :=
    mul_pos ha (NNReal.coe_pos.mpr (subGaussianCondVar_pos hσ₁ hρ))
  set v := ((a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal : ℝ)
  have hv_pos : 0 < v := Real.toNNReal_pos.mpr hva
  have hexp : Real.exp (-(x - subGaussianSlope ρ σ₁ σ₂ * y) ^ 2 / (2 * v)) < 1 := by
    rw [← Real.exp_zero]
    exact Real.exp_lt_exp.mpr (div_neg_of_neg_of_pos
      (neg_neg_of_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hx))) (by positivity))
  calc (Real.sqrt (2 * Real.pi * v))⁻¹ *
        Real.exp (-(x - subGaussianSlope ρ σ₁ σ₂ * y) ^ 2 / (2 * v))
      < (Real.sqrt (2 * Real.pi * v))⁻¹ * 1 := mul_lt_mul_of_pos_left hexp (by positivity)
    _ = (Real.sqrt (2 * Real.pi * v))⁻¹ := mul_one _

private theorem subGaussianCondPDFGivenYA_le_inv_sqrt {ρ σ₁ : ℝ} (σ₂ y : ℝ)
    {a : ℝ} (ha : 0 < a) (x : ℝ) :
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x ≤
      (Real.sqrt (2 * Real.pi * (subGaussianCondVar ρ σ₁ : ℝ)))⁻¹ * (Real.sqrt a)⁻¹ := by
  refine (subGaussianCondPDFGivenYA_le ρ σ₁ σ₂ y a x).trans_eq ?_
  rw [subGaussianCondPDFGivenYA_at_slope,
    Real.coe_toNNReal _ (mul_nonneg ha.le (NNReal.coe_nonneg _))]
  have h1 : 2 * Real.pi * (a * (subGaussianCondVar ρ σ₁ : ℝ)) =
      (2 * Real.pi * (subGaussianCondVar ρ σ₁ : ℝ)) * a := by ring
  rw [h1, Real.sqrt_mul (by positivity), mul_inv]

/-- The posterior density
`p_{X | Y}(x | y) = ∫_{a > 0} p_{X | (Y, A)}(x | (y, a)) p_{A | Y=y}(a) da`
of `X` given `Y = y`. -/
def subGaussianPosteriorPDFReal (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y x : ℝ) : ℝ :=
  ∫ a in Ioi (0 : ℝ),
    subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a

theorem subGaussianPosteriorPDFReal_def (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y : ℝ) :
    subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y =
      fun x ↦ ∫ a in Ioi (0 : ℝ),
        subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a := by rfl

@[simp, grind =]
theorem subGaussianPosteriorPDFReal_apply (α : ℝ) (s : ℝ≥0) (ρ σ₁ σ₂ y x : ℝ) :
    subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x =
      ∫ a in Ioi (0 : ℝ),
        subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a := by rfl

private theorem measurable_subGaussianCondPDFGivenYA (ρ σ₁ σ₂ y x : ℝ) :
    Measurable (fun a : ℝ ↦ subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x) :=
  measurable_uncurry_gaussianPDFReal.comp
    (measurable_const.prodMk
      ((measurable_id.mul_const (subGaussianCondVar ρ σ₁ : ℝ)).real_toNNReal.prodMk
        measurable_const))

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, the integrand of `subGaussianPosteriorPDFReal` is
integrable on `(0, ∞)`. -/
theorem integrableOn_subGaussianPosteriorPDF_integrand {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) (ρ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y x : ℝ) :
    IntegrableOn
      (fun a : ℝ ↦ subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a)
      (Ioi 0) := by
  set K := (Real.sqrt (2 * Real.pi * (subGaussianCondVar ρ σ₁ : ℝ)))⁻¹ *
    ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y)
  have hbound := (integrableOn_inv_mul_subordinatorPDFReal hα hs).const_mul K
  have hmeas := (measurable_subGaussianCondPDFGivenYA ρ σ₁ σ₂ y x).mul
    (measurable_subordinatorCondPDFReal α s σ₂ y)
  refine hbound.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
  rw [mem_Ioi] at ha
  have hobs_pos := subGaussianObsPDFReal_pos hα hs hσ₂ y
  rw [Real.norm_eq_abs, abs_of_nonneg
    (mul_nonneg (subGaussianCondPDFGivenYA_nonneg _ _ _ _ _ _)
      (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a))]
  have hcond_le : subordinatorCondPDFReal α s σ₂ y a ≤
      ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y) *
        ((Real.sqrt a)⁻¹ * subordinatorPDFReal α s a) := by
    rw [subordinatorCondPDFReal_apply]
    simp only [ha, ↓reduceIte]
    calc (gaussianPDFReal 0 (a * σ₂ ^ 2).toNNReal y * subordinatorPDFReal α s a) /
          subGaussianObsPDFReal α s σ₂ y
        ≤ ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ * (Real.sqrt a)⁻¹ * subordinatorPDFReal α s a) /
            subGaussianObsPDFReal α s σ₂ y :=
          div_le_div_of_nonneg_right
            (mul_le_mul_of_nonneg_right (gaussianPDFReal_zero_le_inv_sqrt hσ₂ ha)
              (subordinatorPDFReal_nonneg α s a)) hobs_pos.le
      _ = ((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y) *
            ((Real.sqrt a)⁻¹ * subordinatorPDFReal α s a) := by ring
  calc subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a
      ≤ ((Real.sqrt (2 * Real.pi * (subGaussianCondVar ρ σ₁ : ℝ)))⁻¹ * (Real.sqrt a)⁻¹) *
          (((Real.sqrt (2 * Real.pi) * σ₂)⁻¹ / subGaussianObsPDFReal α s σ₂ y) *
            ((Real.sqrt a)⁻¹ * subordinatorPDFReal α s a)) :=
        mul_le_mul (subGaussianCondPDFGivenYA_le_inv_sqrt σ₂ y ha x) hcond_le
          (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a) (by positivity)
    _ = K * (((Real.sqrt a)⁻¹ * (Real.sqrt a)⁻¹) * subordinatorPDFReal α s a) := by
        dsimp [K]
        ring
    _ = K * (a⁻¹ * subordinatorPDFReal α s a) := by
        rw [← mul_inv, Real.mul_self_sqrt ha.le]

/-- For `α ∈ (0, 2)`, `0 < s`, `0 < σ₁`, `0 < σ₂`, `|ρ| < 1`, and every `y : ℝ`, the conditional
measure `subGaussianCondMeasure α s ρ σ₁ σ₂ y` has Lebesgue density
`subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y`. -/
theorem subGaussianCondMeasure_eq_withDensity_posteriorPDF {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (y : ℝ) :
    subGaussianCondMeasure α s ρ σ₁ σ₂ y =
      volume.withDensity (fun x ↦ ENNReal.ofReal (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x))
        := by
  let φ : ℝ × ℝ → ℝ := fun p ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt p.1 * p.2
  have hφ_meas : Measurable φ := by fun_prop
  let f : ℝ × ℝ → ℝ≥0∞ := fun p ↦ if 0 < p.1 then
      ENNReal.ofReal
        (subGaussianCondPDFGivenYA ρ σ₁ σ₂ y p.1 p.2 * subordinatorCondPDFReal α s σ₂ y p.1)
    else 0
  have hf_meas : Measurable f := by
    classical
    have hf' : f = fun p : ℝ × ℝ ↦ if p ∈ Prod.fst ⁻¹' Ioi (0 : ℝ) then
        ENNReal.ofReal
          (subGaussianCondPDFGivenYA ρ σ₁ σ₂ y p.1 p.2 * subordinatorCondPDFReal α s σ₂ y p.1)
      else 0 := by ext ⟨a, x⟩; simp [f]
    rw [hf']
    refine Measurable.ite (measurableSet_Ioi.preimage measurable_fst) ?_ measurable_const
    exact ENNReal.measurable_ofReal.comp <|
      (measurable_uncurry_gaussianPDFReal.comp
        (measurable_const.prodMk
          ((measurable_fst.mul_const (subGaussianCondVar ρ σ₁ : ℝ)).real_toNNReal.prodMk
            measurable_snd))).mul
        ((measurable_subordinatorCondPDFReal α s σ₂ y).comp measurable_fst)
  ext B hB
  rw [subGaussianCondMeasure_apply, Measure.map_apply hφ_meas hB, Measure.prod_apply (hφ_meas hB),
    subordinatorCondMeasure_apply,
    lintegral_withDensity_eq_lintegral_mul _
      (f := fun a ↦ ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a))
      (ENNReal.measurable_ofReal.comp (measurable_subordinatorCondPDFReal α s σ₂ y))
      (measurable_measure_prodMk_left (hφ_meas hB))]
  have hslice : ∀ a : ℝ,
      ENNReal.ofReal (subordinatorCondPDFReal α s σ₂ y a) *
        (gaussianReal 0 (subGaussianCondVar ρ σ₁)) (Prod.mk a ⁻¹' (φ ⁻¹' B)) =
      ∫⁻ x, (univ ×ˢ B).indicator f (a, x) ∂volume := by
    intro a
    by_cases ha : 0 < a
    · have hpre : Prod.mk a ⁻¹' (φ ⁻¹' B) =
          (fun z : ℝ ↦ subGaussianSlope ρ σ₁ σ₂ * y + Real.sqrt a * z) ⁻¹' B := rfl
      have hv_ne : (a * (subGaussianCondVar ρ σ₁ : ℝ)).toNNReal ≠ 0 :=
        (Real.toNNReal_pos.mpr
          (mul_pos ha (NNReal.coe_pos.mpr (subGaussianCondVar_pos hσ₁ hρ)))).ne'
      rw [hpre, ← Measure.map_apply (by fun_prop) hB, map_subGaussianCondYA ρ σ₁ σ₂ y ha.le,
        gaussianReal_of_var_ne_zero _ hv_ne, withDensity_apply _ hB, gaussianPDF_def,
        ← lintegral_indicator hB, ← lintegral_const_mul _ (by fun_prop)]
      refine lintegral_congr fun x ↦ ?_
      by_cases hx : x ∈ B
      · have hax : (a, x) ∈ (univ : Set ℝ) ×ˢ B := ⟨mem_univ a, hx⟩
        simp only [Set.indicator_of_mem hx, Set.indicator_of_mem hax, f, ha, ↓reduceIte,
          subGaussianCondPDFGivenYA_apply]
        rw [← ENNReal.ofReal_mul (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a), mul_comm]
      · have hax : (a, x) ∉ (univ : Set ℝ) ×ˢ B := fun h ↦ hx h.2
        simp [Set.indicator_of_notMem hx, Set.indicator_of_notMem hax]
    · have hzero_pdf : subordinatorCondPDFReal α s σ₂ y a = 0 := by
        rw [subordinatorCondPDFReal_apply]; simp [ha]
      rw [hzero_pdf, ENNReal.ofReal_zero, zero_mul]
      symm
      have hzero : (fun x : ℝ ↦ (univ ×ˢ B).indicator f (a, x)) = fun _ ↦ 0 := by
        ext x; by_cases hx : (a, x) ∈ (univ : Set ℝ) ×ˢ B <;> simp [hx, f, ha]
      rw [hzero, lintegral_zero]
  simp only [Pi.mul_apply]; simp_rw [hslice]
  rw [lintegral_lintegral_swap (f := fun a x ↦ (univ ×ˢ B).indicator f (a, x))
      (hf_meas.indicator (MeasurableSet.univ.prod hB)).aemeasurable,
    withDensity_apply _ hB, ← lintegral_indicator hB]
  refine lintegral_congr fun x ↦ ?_
  by_cases hx : x ∈ B
  · rw [Set.indicator_of_mem hx, subGaussianPosteriorPDFReal_apply]
    have hinner :
        (fun a : ℝ ↦ ((univ : Set ℝ) ×ˢ B).indicator f (a, x)) =
        (Ioi (0 : ℝ)).indicator (fun a ↦ ENNReal.ofReal
          (subGaussianCondPDFGivenYA ρ σ₁ σ₂ y a x * subordinatorCondPDFReal α s σ₂ y a)) := by
      ext a; by_cases ha : 0 < a <;> simp [hx, ha, f]
    rw [hinner, lintegral_indicator measurableSet_Ioi,
      ← ofReal_integral_eq_lintegral_ofReal
        (integrableOn_subGaussianPosteriorPDF_integrand hα hs ρ σ₁ hσ₂ y x)
        (ae_of_all _ fun a ↦ mul_nonneg (subGaussianCondPDFGivenYA_nonneg _ _ _ _ _ _)
          (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a))]
  · rw [Set.indicator_of_notMem hx]
    have hzero : (fun a : ℝ ↦ ((univ : Set ℝ) ×ˢ B).indicator f (a, x)) = fun _ ↦ 0 := by
      ext a; simp [hx]
    rw [hzero, lintegral_zero]

/-- Theorem 4 (density link): for `P.map Y`-almost every `y`, the genuine regular conditional
distribution `condDistrib X Y P y` equals `volume.withDensity` of
`subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y`. -/
theorem condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    ∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x)) := by
  filter_upwards [condDistrib_subGaussianX_ae_eq hα hs hσ₂ hρ.le hA hG hind] with y hy
  rw [hy, subGaussianCondKernel_apply,
    subGaussianCondMeasure_eq_withDensity_posteriorPDF hα hs hσ₁ hσ₂ hρ y]

private theorem setIntegral_Ioi_lt_of_forall_lt {f g : ℝ → ℝ}
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0))
    (hlt : ∀ a ∈ Ioi (0 : ℝ), f a < g a) :
    ∫ a in Ioi (0 : ℝ), f a < ∫ a in Ioi (0 : ℝ), g a := by
  rw [← sub_pos, ← integral_sub hg hf]
  have hnn : ∀ᵐ a ∂(volume.restrict (Ioi (0 : ℝ))), 0 ≤ g a - f a := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with a ha
    exact sub_nonneg.mpr (hlt a ha).le
  rw [setIntegral_pos_iff_support_of_nonneg_ae hnn (hg.sub hf)]
  have hsupp : Ioi (0 : ℝ) ⊆ Function.support (fun a ↦ g a - f a) := by
    intro a ha
    rw [Function.mem_support]
    exact (sub_pos.mpr (hlt a ha)).ne'
  rw [inter_eq_self_of_subset_right hsupp, Real.volume_Ioi]
  exact ENNReal.zero_lt_top

/-- For `α ∈ (0, 2)`, `0 < s`, and `0 < σ₂`, `subGaussianPosteriorPDFReal` is bounded above by its
value at `x = subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem subGaussianPosteriorPDFReal_le_self_at_slope {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) (ρ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y x : ℝ) :
    subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x ≤
      subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y (subGaussianSlope ρ σ₁ σ₂ * y) := by
  rw [subGaussianPosteriorPDFReal_apply, subGaussianPosteriorPDFReal_apply]
  refine setIntegral_mono_on
    (integrableOn_subGaussianPosteriorPDF_integrand hα hs ρ σ₁ hσ₂ y x)
    (integrableOn_subGaussianPosteriorPDF_integrand hα hs ρ σ₁ hσ₂ y
      (subGaussianSlope ρ σ₁ σ₂ * y)) measurableSet_Ioi fun a _ ↦
    mul_le_mul_of_nonneg_right (subGaussianCondPDFGivenYA_le ρ σ₁ σ₂ y a x)
      (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a)

/-- For `α ∈ (0, 2)`, `0 < s`, `0 < σ₁`, `0 < σ₂`, `|ρ| < 1`, and
`x ≠ subGaussianSlope ρ σ₁ σ₂ * y`, `subGaussianPosteriorPDFReal` is strictly smaller than its
value at `subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem subGaussianPosteriorPDFReal_lt_of_ne {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (y : ℝ) {x : ℝ} (hx : x ≠ subGaussianSlope ρ σ₁ σ₂ * y) :
    subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x <
      subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y (subGaussianSlope ρ σ₁ σ₂ * y) := by
  rw [subGaussianPosteriorPDFReal_apply, subGaussianPosteriorPDFReal_apply]
  refine setIntegral_Ioi_lt_of_forall_lt
    (integrableOn_subGaussianPosteriorPDF_integrand hα hs ρ σ₁ hσ₂ y x)
    (integrableOn_subGaussianPosteriorPDF_integrand hα hs ρ σ₁ hσ₂ y
      (subGaussianSlope ρ σ₁ σ₂ * y)) fun a ha ↦
    mul_lt_mul_of_pos_right (subGaussianCondPDFGivenYA_lt_of_ne hσ₁ hρ σ₂ y ha hx)
      (subordinatorCondPDFReal_pos_of_pos hα hs hσ₂ y ha)

/-- `subGaussianPosteriorPDFReal` attains its maximum value at `x` if and only if
`x = subGaussianSlope ρ σ₁ σ₂ * y`. -/
theorem subGaussianPosteriorPDFReal_eq_max_iff {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (y x : ℝ) :
    subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x =
      subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y (subGaussianSlope ρ σ₁ σ₂ * y) ↔
      x = subGaussianSlope ρ σ₁ σ₂ * y := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  exact (subGaussianPosteriorPDFReal_lt_of_ne hα hs hσ₁ hσ₂ hρ y hne).ne h

/-- Global MAP optimality of `x^*(y) = subGaussianSlope ρ σ₁ σ₂ * y` for
`subGaussianPosteriorPDFReal`. -/
theorem isMaxOn_subGaussianPosteriorPDFReal {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) (ρ σ₁ : ℝ) {σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y : ℝ) :
    IsMaxOn (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y) univ
      (subGaussianSlope ρ σ₁ σ₂ * y) :=
  fun x _ ↦ subGaussianPosteriorPDFReal_le_self_at_slope hα hs ρ σ₁ hσ₂ y x

/-- **Theorem 4 (Section IV-C, Linear Maximum A Posteriori Estimator).**
For the sub-Gaussian `SαS` vector `(X, Y) = √A (G₁, G₂)` with `α ∈ (0, 2)`, `0 < s`, `0 < σ₁`,
`0 < σ₂`, and `|ρ| < 1`:
1. For `P.map Y`-almost every `y`, the regular conditional distribution `condDistrib X Y P y` has
   Lebesgue density `subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y`.
2. For every `y : ℝ`, the posterior density `x ↦ p_{X | Y}(x | y)` is globally maximized at
   `x^*(y) = subGaussianSlope ρ σ₁ σ₂ * y`.
3. For every `y : ℝ` and `x ≠ subGaussianSlope ρ σ₁ σ₂ * y`,
   `p_{X | Y}(x | y) < p_{X | Y}(x^*(y) | y)`.
4. For all `y, x : ℝ`, `p_{X | Y}(x | y) = p_{X | Y}(x^*(y) | y) ↔ x = x^*(y)`. -/
theorem optimal_subGaussian_map_estimator {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (hA : HasLaw A (subordinatorMeasure α s) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    (∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x))) ∧
    (∀ y : ℝ, IsMaxOn (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y) univ
      (subGaussianSlope ρ σ₁ σ₂ * y)) ∧
    (∀ y : ℝ, ∀ x ≠ subGaussianSlope ρ σ₁ σ₂ * y,
      subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x <
        subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y (subGaussianSlope ρ σ₁ σ₂ * y)) ∧
    (∀ y x : ℝ,
      subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x =
        subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y (subGaussianSlope ρ σ₁ σ₂ * y) ↔
        x = subGaussianSlope ρ σ₁ σ₂ * y) :=
  ⟨condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF hα hs hσ₁ hσ₂ hρ hA hG hind,
    fun y ↦ isMaxOn_subGaussianPosteriorPDFReal hα hs ρ σ₁ hσ₂ y,
    fun y _ hx ↦ subGaussianPosteriorPDFReal_lt_of_ne hα hs hσ₁ hσ₂ hρ y hx,
    fun y x ↦ subGaussianPosteriorPDFReal_eq_max_iff hα hs hσ₁ hσ₂ hρ y x⟩

/-- The posterior density `subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x` is everywhere
nonnegative. -/
theorem subGaussianPosteriorPDFReal_nonneg {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (y x : ℝ) :
    0 ≤ subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x := by
  rw [subGaussianPosteriorPDFReal_apply]
  exact integral_nonneg_of_ae (ae_of_all _ fun a ↦ mul_nonneg
    (subGaussianCondPDFGivenYA_nonneg _ _ _ _ _ _)
    (subordinatorCondPDFReal_nonneg hα hs hσ₂ y a))

/-- The posterior density `subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y` integrates to `1` over
`ℝ`. -/
theorem integral_subGaussianPosteriorPDFReal_eq_one {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s : ℝ≥0} (hs : 0 < s) {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (y : ℝ) :
    ∫ x : ℝ, subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x = 1 := by
  have hprob_cond : IsProbabilityMeasure (subGaussianCondMeasure α s ρ σ₁ σ₂ y) := by
    rw [← subGaussianCondKernel_apply]
    exact (isMarkovKernel_subGaussianCondKernel hα hs ρ σ₁ hσ₂).isProbabilityMeasure y
  have hwd : IsProbabilityMeasure
      (volume.withDensity
        (fun x ↦ ENNReal.ofReal (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x))) := by
    rw [← subGaussianCondMeasure_eq_withDensity_posteriorPDF hα hs hσ₁ hσ₂ hρ y]
    exact hprob_cond
  have hjoint : Measurable (fun p : ℝ × ℝ ↦
      subGaussianCondPDFGivenYA ρ σ₁ σ₂ y p.2 p.1 * subordinatorCondPDFReal α s σ₂ y p.2) :=
    (measurable_uncurry_gaussianPDFReal.comp
      (measurable_const.prodMk
        ((measurable_snd.mul_const (subGaussianCondVar ρ σ₁ : ℝ)).real_toNNReal.prodMk
          measurable_fst))).mul
      ((measurable_subordinatorCondPDFReal α s σ₂ y).comp measurable_snd)
  have hmeas_post : Measurable (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y) := by
    rw [subGaussianPosteriorPDFReal_def]
    exact hjoint.stronglyMeasurable.integral_prod_right.measurable
  have hlint : ∫⁻ x : ℝ, ENNReal.ofReal (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x) = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using
      hwd.measure_univ
  have hint_post : Integrable (subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y) := by
    rw [← lintegral_ofReal_ne_top_iff_integrable hmeas_post.aestronglyMeasurable
      (ae_of_all _ (subGaussianPosteriorPDFReal_nonneg hα hs hσ₂ y))]
    rw [hlint]
    exact ENNReal.one_ne_top
  have hofReal :
      ENNReal.ofReal (∫ x : ℝ, subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x) =
        ENNReal.ofReal 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hint_post
      (ae_of_all _ (subGaussianPosteriorPDFReal_nonneg hα hs hσ₂ y)), hlint, ENNReal.ofReal_one]
  have h_nn : 0 ≤ ∫ x : ℝ, subGaussianPosteriorPDFReal α s ρ σ₁ σ₂ y x :=
    integral_nonneg (subGaussianPosteriorPDFReal_nonneg hα hs hσ₂ y)
  exact (ENNReal.ofReal_eq_ofReal_iff h_nn zero_le_one).mp hofReal

/-- Direct specialization of `optimal_subGaussian_map_estimator` to the canonical cosine
subordinator scale `s = subordinatorCosScale α = cos(π α / 4) ^ (2 / α)`. -/
theorem optimal_subGaussian_map_estimator_cosScale {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsFiniteMeasure P] {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {α : ℝ} (hα : α ∈ Ioo 0 2)
    {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂) (hρ : |ρ| < 1)
    (hA : HasLaw A (subordinatorMeasure α (subordinatorCosScale α)) P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    (∀ᵐ y ∂(P.map (subGaussianY A (fun ω ↦ G ω 1))),
      condDistrib (subGaussianX A (fun ω ↦ G ω 0)) (subGaussianY A (fun ω ↦ G ω 1)) P y =
        volume.withDensity
          (fun x ↦ ENNReal.ofReal
            (subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y x))) ∧
    (∀ y : ℝ, IsMaxOn (subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y) univ
      (subGaussianSlope ρ σ₁ σ₂ * y)) ∧
    (∀ y : ℝ, ∀ x ≠ subGaussianSlope ρ σ₁ σ₂ * y,
      subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y x <
        subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y
          (subGaussianSlope ρ σ₁ σ₂ * y)) ∧
    (∀ y x : ℝ,
      subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y x =
        subGaussianPosteriorPDFReal α (subordinatorCosScale α) ρ σ₁ σ₂ y
          (subGaussianSlope ρ σ₁ σ₂ * y) ↔
        x = subGaussianSlope ρ σ₁ σ₂ * y) :=
  optimal_subGaussian_map_estimator hα (subordinatorCosScale_pos hα) hσ₁ hσ₂ hρ hA hG hind

end LinearMAP

section IntendedDomainWitness

/-- Concrete non-degenerate intended-domain witness on the canonical product space
`Ω = ℝ × EuclideanSpace ℝ (Fin 2)` with `ρ = 1 / 2`, `σ₁ = 2`, `σ₂ = 3` (`β = 1 / 3`) across both
the heavy-tailed regime `α = 1` (`P₁`) and the `L¹` Bochner conditional-expectation regime
`α = 3 / 2` (`P₂`), jointly instantiating Lemma 1, Lemma 2, Corollary 1, Theorem 3, and
Theorem 4. -/
theorem subGaussian_intendedDomain_witness :
    let s₁ : ℝ≥0 := subordinatorCosScale 1
    let s₂ : ℝ≥0 := subordinatorCosScale (3 / 2)
    let _ : IsProbabilityMeasure (subordinatorMeasure 1 s₁) :=
      isProbabilityMeasure_subordinatorMeasure ⟨by norm_num, by norm_num⟩ s₁
    let _ : IsProbabilityMeasure (subordinatorMeasure (3 / 2) s₂) :=
      isProbabilityMeasure_subordinatorMeasure ⟨by norm_num, by norm_num⟩ s₂
    let covMat : Matrix (Fin 2) (Fin 2) ℝ := subGaussianCovMatrix (1 / 2) 2 3
    let P₁ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      (subordinatorMeasure 1 s₁).prod (multivariateGaussian 0 covMat)
    let P₂ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
      (subordinatorMeasure (3 / 2) s₂).prod (multivariateGaussian 0 covMat)
    let A : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := Prod.fst
    let G : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := Prod.snd
    let X : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := subGaussianX A (fun ω ↦ G ω 0)
    let Y : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ := subGaussianY A (fun ω ↦ G ω 1)
    0 < s₁ ∧ 0 < s₂ ∧ subGaussianSlope (1 / 2) 2 3 = 1 / 3 ∧
      IsProbabilityMeasure P₁ ∧ IsProbabilityMeasure P₂ ∧
      HasLaw A (subordinatorMeasure 1 s₁) P₁ ∧ HasLaw G (multivariateGaussian 0 covMat) P₁ ∧
      IndepFun A G P₁ ∧
      HasLaw A (subordinatorMeasure (3 / 2) s₂) P₂ ∧ HasLaw G (multivariateGaussian 0 covMat) P₂ ∧
      IndepFun A G P₂ ∧
      (∀ᵐ y ∂(P₁.map Y),
        condDistrib X Y P₁ y =
          ((condDistrib A Y P₁ y).prod (gaussianReal 0 (subGaussianCondVar (1 / 2) 2))).map
            (fun p : ℝ × ℝ ↦ (1 / 3 : ℝ) * y + Real.sqrt p.1 * p.2)) ∧
      (∀ᵐ y ∂(P₁.map Y),
        Integrable id (condDistrib X Y P₁ y) ∧
          ∫ x : ℝ, x ∂(condDistrib X Y P₁ y) = (1 / 3 : ℝ) * y) ∧
      (P₂[X | MeasurableSpace.comap Y inferInstance] =ᵐ[P₂] fun ω ↦ (1 / 3 : ℝ) * Y ω) ∧
      (∀ b : ℝ, HasLaw (subGaussianEstError b A (fun ω ↦ G ω 0) (fun ω ↦ G ω 1))
        (stableMeasure 1 0 (subGaussianErrorDispersion (1 / 2) 2 3 1 b) 0) P₁) ∧
      IsMinOn (subGaussianErrorDispersion (1 / 2) 2 3 1) univ (1 / 3) ∧
      (∀ b ≠ (1 / 3 : ℝ), subGaussianErrorDispersion (1 / 2) 2 3 1 (1 / 3) <
        subGaussianErrorDispersion (1 / 2) 2 3 1 b) ∧
      (∀ᵐ y ∂(P₁.map Y),
        condDistrib X Y P₁ y =
          volume.withDensity
            (fun x ↦ ENNReal.ofReal (subGaussianPosteriorPDFReal 1 s₁ (1 / 2) 2 3 y x))) ∧
      (∀ y : ℝ, IsMaxOn (subGaussianPosteriorPDFReal 1 s₁ (1 / 2) 2 3 y) univ (1 / 3 * y) ∧
        ∀ x ≠ 1 / 3 * y, subGaussianPosteriorPDFReal 1 s₁ (1 / 2) 2 3 y x <
          subGaussianPosteriorPDFReal 1 s₁ (1 / 2) 2 3 y (1 / 3 * y)) := by
  dsimp only
  have hα₁ : (1 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  have hα₂ : (3 / 2 : ℝ) ∈ Ioo 1 2 := ⟨by norm_num, by norm_num⟩
  have hα₂02 : (3 / 2 : ℝ) ∈ Ioo 0 2 := ⟨by norm_num, by norm_num⟩
  set s₁ : ℝ≥0 := subordinatorCosScale 1
  set s₂ : ℝ≥0 := subordinatorCosScale (3 / 2)
  have hs₁ : 0 < s₁ := subordinatorCosScale_pos hα₁
  have hs₂ : 0 < s₂ := subordinatorCosScale_pos hα₂02
  have hslope : subGaussianSlope (1 / 2) 2 3 = 1 / 3 := by rw [subGaussianSlope_def]; norm_num
  have hσ₁ : (0 : ℝ) < 2 := by norm_num
  have hσ₂ : (0 : ℝ) < 3 := by norm_num
  have hρ_lt : |(1 / 2 : ℝ)| < 1 := by norm_num
  have hρ_le : |(1 / 2 : ℝ)| ≤ 1 := hρ_lt.le
  let _ : IsProbabilityMeasure (subordinatorMeasure 1 s₁) :=
    isProbabilityMeasure_subordinatorMeasure hα₁ s₁
  let _ : IsProbabilityMeasure (subordinatorMeasure (3 / 2) s₂) :=
    isProbabilityMeasure_subordinatorMeasure hα₂02 s₂
  set covMat : Matrix (Fin 2) (Fin 2) ℝ := subGaussianCovMatrix (1 / 2) 2 3
  set P₁ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (subordinatorMeasure 1 s₁).prod (multivariateGaussian 0 covMat)
  set P₂ : Measure (ℝ × EuclideanSpace ℝ (Fin 2)) :=
    (subordinatorMeasure (3 / 2) s₂).prod (multivariateGaussian 0 covMat)
  have hP₁ : IsProbabilityMeasure P₁ := inferInstance
  have hP₂ : IsProbabilityMeasure P₂ := inferInstance
  have hA₁ : HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (subordinatorMeasure 1 s₁) P₁ := MeasureTheory.measurePreserving_fst.hasLaw
  have hG₁ : HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 covMat) P₁ := MeasureTheory.measurePreserving_snd.hasLaw
  have hind₁ : IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P₁ :=
    (indepFun_iff_hasLaw_prodMk_prod hA₁ hG₁).mpr ⟨aemeasurable_id, Measure.map_id⟩
  have hA₂ : HasLaw (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (subordinatorMeasure (3 / 2) s₂) P₂ := MeasureTheory.measurePreserving_fst.hasLaw
  have hG₂ : HasLaw (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (multivariateGaussian 0 covMat) P₂ := MeasureTheory.measurePreserving_snd.hasLaw
  have hind₂ : IndepFun (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ)
      (Prod.snd : ℝ × EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) P₂ :=
    (indepFun_iff_hasLaw_prodMk_prod hA₂ hG₂).mpr ⟨aemeasurable_id, Measure.map_id⟩
  have hY_meas : Measurable
      (subGaussianY (Prod.fst : ℝ × EuclideanSpace ℝ (Fin 2) → ℝ) (fun ω ↦ ω.2 1)) := by
    rw [subGaussianY_def]; fun_prop
  refine ⟨hs₁, hs₂, hslope, hP₁, hP₂, hA₁, hG₁, hind₁, hA₂, hG₂, hind₂,
    ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · simpa only [hslope] using
      condDistrib_subGaussianX_ae_eq_condRep hα₁ hs₁ hσ₂ hρ_le hA₁ hG₁ hind₁
  · simpa only [hslope] using
      integral_condDistrib_subGaussian_ae_eq hα₁ hs₁ hσ₂ hρ_le hA₁ hG₁ hind₁
  · simpa only [hslope] using
      condExp_subGaussian_ae_eq hα₂ hs₂ hσ₂ hρ_le hA₂ hG₂ hind₂ hY_meas
  · intro b
    exact hasLaw_subGaussianEstError_cosScale hα₁ hσ₂ hρ_le b hA₁ hG₁ hind₁
  · simpa only [hslope] using isMinOn_subGaussianErrorDispersion hσ₂.ne' (1 / 2) 2 1
  · intro b hb
    have hb' : b ≠ subGaussianSlope (1 / 2) 2 3 := by rwa [hslope]
    simpa only [hslope] using subGaussianErrorDispersion_gt_of_ne hσ₂.ne' hρ_le one_pos hb'
  · exact condDistrib_subGaussianX_ae_eq_withDensity_posteriorPDF hα₁ hs₁ hσ₁ hσ₂ hρ_lt
      hA₁ hG₁ hind₁
  · intro y
    refine ⟨?_, ?_⟩
    · simpa only [hslope] using isMaxOn_subGaussianPosteriorPDFReal hα₁ hs₁ (1 / 2) 2 hσ₂ y
    · intro x hx
      have hx' : x ≠ subGaussianSlope (1 / 2) 2 3 * y := by rwa [hslope]
      simpa only [hslope] using
        subGaussianPosteriorPDFReal_lt_of_ne hα₁ hs₁ hσ₁ hσ₂ hρ_lt y hx'

end IntendedDomainWitness

end Papers.arxiv_2601_09554
