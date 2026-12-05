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

public import TauCeti.Probability.Distributions.Stable.Operations
public import TauCeti.Probability.Distributions.Stable.PDF
public import TauCeti.Probability.Distributions.Stable.Support
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
import Mathlib.Probability.Independence.Integration
import TauCeti.Probability.Distributions.Stable.Laplace
import TauCeti.Probability.Distributions.Stable.LaplaceIntegral

/-!
# Sub-Gaussian Symmetric Alpha-Stable Vector Model Definitions

This module defines the sub-Gaussian symmetric `α`-stable (`SαS`) vector model from Section II
(`\eqref{eq:subGauss}`) and Section IV of Chouity, Hannoun, Fahs, and Abou-Faycal,
*On Linear Estimators for some Stable Vectors* (`arXiv:2601.09554v1`).

Given a positive `(α / 2)`-stable subordinator `A ~ S(α / 2, 1, cos(π α / 4) ^ (2 / α), 0)`
(`0 < α < 2`) and an independent bivariate centered Gaussian vector
`G = (G₁, G₂) ~ N(0, Σ)` with covariance matrix
`Σ = [[σ₁², ρ σ₁ σ₂], [ρ σ₁ σ₂, σ₂²]]`, we define `(X, Y) = √A (G₁, G₂)`, establish the Laplace
transform and support properties of `A`, and derive the canonical orthogonal Gaussian
decomposition `G₁ = β G₂ + Z` with `β = ρ σ₁ / σ₂` and `Z ~ N(0, σ₁² (1 - ρ²))` independent of
`(A, G₂)` directly from `HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P` and
`IndepFun A G P`.

## Main declarations

* `Papers.arxiv_2601_09554.subordinatorCosScale`,
  `Papers.arxiv_2601_09554.subordinatorMeasure`,
  `Papers.arxiv_2601_09554.subordinatorPDFReal`,
  `Papers.arxiv_2601_09554.integral_exp_neg_mul_subordinatorMeasure`,
  `Papers.arxiv_2601_09554.integral_exp_neg_mul_subordinatorMeasure_cosScale`,
  `Papers.arxiv_2601_09554.integral_exp_neg_mul_subordinatorMeasure_of_scale_eq`:
  positive `(α / 2)`-stable subordinator law, density, support, and Laplace transform.
* `Papers.arxiv_2601_09554.subGaussianCovMatrix`,
  `Papers.arxiv_2601_09554.subGaussianCovMatrix_posSemidef`,
  `Papers.arxiv_2601_09554.subGaussianCovMatrix_posDef`:
  canonical `2 × 2` Gaussian covariance matrix `Σ`.
* `Papers.arxiv_2601_09554.subGaussianSlope`,
  `Papers.arxiv_2601_09554.subGaussianCondVar`,
  `Papers.arxiv_2601_09554.subGaussianX`,
  `Papers.arxiv_2601_09554.subGaussianY`:
  sub-Gaussian model regression slope, conditional variance, and coordinates.
* `Papers.arxiv_2601_09554.subGaussianOrthogResidual`,
  `Papers.arxiv_2601_09554.hasLaw_subGaussian_G1_coord`,
  `Papers.arxiv_2601_09554.hasLaw_subGaussian_G2_coord`,
  `Papers.arxiv_2601_09554.hasLaw_subGaussian_orthogResidual`,
  `Papers.arxiv_2601_09554.indepFun_subGaussian_G2_orthogResidual`,
  `Papers.arxiv_2601_09554.indepFun_subGaussian_A_G2_orthogResidual`,
  `Papers.arxiv_2601_09554.indepFun_subGaussian_AG2_orthogResidual`:
  orthogonal decomposition `G₁ = β G₂ + Z` derived from `G ~ N(0, Σ)` and `A ⊥ G`.

## Source correspondence

* Equation `\eqref{eq:subGauss}` -> `Papers.arxiv_2601_09554.subordinatorCosScale`,
  `Papers.arxiv_2601_09554.subordinatorMeasure`,
  `Papers.arxiv_2601_09554.subGaussianCovMatrix`,
  `Papers.arxiv_2601_09554.subGaussianX`, `Papers.arxiv_2601_09554.subGaussianY`
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory TauCeti.Probability Set Filter Matrix
open scoped NNReal ENNReal Real Topology

namespace Papers.arxiv_2601_09554

section Subordinator

private theorem half_mem_Ioo_zero_one {α : ℝ} (hα : α ∈ Ioo 0 2) : α / 2 ∈ Ioo 0 1 :=
  ⟨by linarith [hα.1], by linarith [hα.2]⟩

private theorem half_mem_Ioo_zero_two {α : ℝ} (hα : α ∈ Ioo 0 2) : α / 2 ∈ Ioo 0 2 :=
  ⟨by linarith [hα.1], by linarith [hα.2]⟩

private theorem half_mem_Ioc_zero_two {α : ℝ} (hα : α ∈ Ioo 0 2) : α / 2 ∈ Ioc 0 2 :=
  ⟨by linarith [hα.1], by linarith [hα.2]⟩

private theorem cos_pi_mul_div_four_pos {α : ℝ} (hα : α ∈ Ioo 0 2) :
    0 < Real.cos (Real.pi * α / 4) := by
  apply Real.cos_pos_of_mem_Ioo
  have h1 : 0 < Real.pi * α / 4 := div_pos (mul_pos Real.pi_pos hα.1) (by norm_num)
  have h2 : Real.pi * α < Real.pi * 2 := mul_lt_mul_of_pos_left hα.2 Real.pi_pos
  exact ⟨by linarith [Real.pi_pos], by linarith⟩

/-- The canonical cosine scale parameter `cos(π α / 4) ^ (2 / α)` of the positive `(α / 2)`-stable
subordinator in the sub-Gaussian symmetric `α`-stable model. -/
def subordinatorCosScale (α : ℝ) : ℝ≥0 :=
  (Real.cos (Real.pi * α / 4) ^ (2 / α)).toNNReal

theorem subordinatorCosScale_def (α : ℝ) :
    subordinatorCosScale α = (Real.cos (Real.pi * α / 4) ^ (2 / α)).toNNReal := by rfl

@[simp, grind =]
theorem coe_subordinatorCosScale {α : ℝ} (hα : α ∈ Ioo 0 2) :
    (subordinatorCosScale α : ℝ) = Real.cos (Real.pi * α / 4) ^ (2 / α) :=
  Real.coe_toNNReal _ (Real.rpow_pos_of_pos (cos_pi_mul_div_four_pos hα) _).le

/-- For `α ∈ (0, 2)`, the canonical subordinator cosine scale is strictly positive. -/
theorem subordinatorCosScale_pos {α : ℝ} (hα : α ∈ Ioo 0 2) : 0 < subordinatorCosScale α := by
  rw [← NNReal.coe_pos, coe_subordinatorCosScale hα]
  exact Real.rpow_pos_of_pos (cos_pi_mul_div_four_pos hα) _

/-- The probability law of a positive `(α / 2)`-stable subordinator with scale `s` and zero `S₁`
location, represented in Nolan's `S₀` parameterization with location `s * tan(π α / 4)`. -/
def subordinatorMeasure (α : ℝ) (s : ℝ≥0) : Measure ℝ :=
  stableMeasure (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4))

theorem subordinatorMeasure_def (α : ℝ) (s : ℝ≥0) :
    subordinatorMeasure α s =
      stableMeasure (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4)) := by rfl

/-- The real density of the positive `(α / 2)`-stable subordinator `subordinatorMeasure α s`. -/
def subordinatorPDFReal (α : ℝ) (s : ℝ≥0) (a : ℝ) : ℝ :=
  stablePDFReal (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4)) a

theorem subordinatorPDFReal_def (α : ℝ) (s : ℝ≥0) :
    subordinatorPDFReal α s =
      stablePDFReal (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4)) := by rfl

@[simp, grind =]
theorem subordinatorPDFReal_apply (α : ℝ) (s : ℝ≥0) (a : ℝ) :
    subordinatorPDFReal α s a =
      stablePDFReal (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4)) a := by rfl

/-- For `α ∈ (0, 2)`, the subordinator law `subordinatorMeasure α s` is a probability measure. -/
theorem isProbabilityMeasure_subordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) (s : ℝ≥0) :
    IsProbabilityMeasure (subordinatorMeasure α s) :=
  isProbabilityMeasure_stableMeasure (half_mem_Ioc_zero_two hα) (by simp) s _

/-- The `S₁` location of `subordinatorMeasure α s` vanishes for `α ∈ (0, 2)`. -/
theorem stableS1Location_subordinator {α : ℝ} (hα : α ∈ Ioo 0 2) (s : ℝ≥0) :
    stableS1Location (α / 2) 1 s ((s : ℝ) * Real.tan (Real.pi * α / 4)) = 0 := by
  rw [stableS1Location_of_ne_one (half_mem_Ioo_zero_one hα).2.ne]
  have hangle : Real.pi * (α / 2) / 2 = Real.pi * α / 4 := by ring
  rw [hangle]
  ring

/-- For `α ∈ (0, 2)` and positive scale `s`, the topological support of `subordinatorMeasure α s`
is the nonnegative half-line `[0, ∞)`. -/
@[simp]
theorem support_subordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) :
    (subordinatorMeasure α s).support = Ici 0 := by
  rw [subordinatorMeasure_def, support_stableMeasure_one_of_lt_one (half_mem_Ioo_zero_one hα) hs,
    stableS1Location_subordinator hα]

/-- Under `subordinatorMeasure α s` with `α ∈ (0, 2)`, the sample value is almost everywhere
nonnegative. -/
theorem ae_nonneg_subordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) (s : ℝ≥0) :
    ∀ᵐ a ∂(subordinatorMeasure α s), 0 ≤ a := by
  rcases eq_zero_or_pos s with rfl | hs
  · rw [subordinatorMeasure_def, NNReal.coe_zero, zero_mul,
      stableMeasure_zero_scale (half_mem_Ioc_zero_two hα) (by simp)]
    simp
  · have hsupp := support_subordinatorMeasure hα hs
    have hset : {a : ℝ | ¬0 ≤ a} = (Ici (0 : ℝ))ᶜ := by ext a; simp
    rw [ae_iff, hset, ← hsupp]
    exact Measure.measure_compl_support

/-- The subordinator density is everywhere nonnegative. -/
theorem subordinatorPDFReal_nonneg (α : ℝ) (s : ℝ≥0) (a : ℝ) :
    0 ≤ subordinatorPDFReal α s a :=
  stablePDFReal_nonneg _ _ _ _ _

/-- The subordinator density is continuous on `ℝ`. -/
@[fun_prop]
theorem continuous_subordinatorPDFReal (α : ℝ) (s : ℝ≥0) :
    Continuous (subordinatorPDFReal α s) :=
  continuous_stablePDFReal _ _ _ _

/-- The subordinator density is measurable on `ℝ`. -/
@[fun_prop]
theorem measurable_subordinatorPDFReal (α : ℝ) (s : ℝ≥0) :
    Measurable (subordinatorPDFReal α s) :=
  measurable_stablePDFReal _ _ _ _

/-- The subordinator density is integrable on `ℝ`. -/
theorem integrable_subordinatorPDFReal (α : ℝ) (s : ℝ≥0) :
    Integrable (subordinatorPDFReal α s) :=
  integrable_stablePDFReal _ _ _ _

/-- For positive scale `s`, `subordinatorMeasure α s` has Lebesgue density
`subordinatorPDFReal`. -/
theorem subordinatorMeasure_eq_withDensity_ofReal (α : ℝ) {s : ℝ≥0} (hs : 0 < s) :
    subordinatorMeasure α s =
      volume.withDensity (fun a ↦ ENNReal.ofReal (subordinatorPDFReal α s a)) :=
  stableMeasure_eq_withDensity_ofReal _ _ hs _

/-- For `α ∈ (0, 2)` and positive scale `s`, the subordinator density is strictly positive on and
only on `(0, ∞)`. -/
theorem subordinatorPDFReal_pos_iff {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s) (a : ℝ) :
    0 < subordinatorPDFReal α s a ↔ 0 < a := by
  rw [subordinatorPDFReal_apply,
    stablePDFReal_one_pos_iff_of_lt_one (half_mem_Ioo_zero_one hα) hs,
    stableS1Location_subordinator hα]

/-- For `α ∈ (0, 2)` and positive scale `s`, the subordinator density vanishes on `(-∞, 0]`. -/
theorem subordinatorPDFReal_eq_zero_of_nonpos {α : ℝ} (hα : α ∈ Ioo 0 2) {s : ℝ≥0} (hs : 0 < s)
    {a : ℝ} (ha : a ≤ 0) :
    subordinatorPDFReal α s a = 0 := by
  apply le_antisymm _ (subordinatorPDFReal_nonneg α s a)
  by_contra hlt
  push Not at hlt
  exact not_lt.mpr ha ((subordinatorPDFReal_pos_iff hα hs a).mp hlt)

/-- Laplace transform of the positive `(α / 2)`-stable subordinator `subordinatorMeasure α s`:
for `α ∈ (0, 2)` and `0 ≤ u`,
`∫ a, exp (-u * a) ∂(subordinatorMeasure α s) = exp (-((s * u) ^ (α / 2) / cos (π α / 4)))`. -/
theorem integral_exp_neg_mul_subordinatorMeasure {α : ℝ} (hα : α ∈ Ioo 0 2) (s : ℝ≥0)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ a, Real.exp (-u * a) ∂(subordinatorMeasure α s) =
      Real.exp (-(((s : ℝ) * u) ^ (α / 2) / Real.cos (Real.pi * α / 4))) := by
  have hα_half : α / 2 ∈ Ioo 0 2 := half_mem_Ioo_zero_two hα
  have hα_ne : α / 2 ≠ 1 := (half_mem_Ioo_zero_one hα).2.ne
  have hβ : |(1 : ℝ)| = 1 := abs_one
  have ht : (1 : ℝ) * (-u) ≤ 0 := by linarith
  have hst : (1 : ℝ) * ((s : ℝ) * (-u)) ≤ 0 := by nlinarith [s.coe_nonneg]
  have hmgf := mgf_id_stableMeasure_eq_exp_integral hα_half hβ s
    ((s : ℝ) * Real.tan (Real.pi * α / 4)) ht
  simp only [mgf, id_eq] at hmgf
  rw [subordinatorMeasure_def, hmgf,
    integral_exp_mul_sub_one_sub_mul_sin_stableLevyMeasure_of_ne_one hα_half hα_ne hβ hst]
  congr 1
  have hangle : Real.pi * (α / 2) / 2 = Real.pi * α / 4 := by ring
  have habs : |(s : ℝ) * -u| = (s : ℝ) * u := by
    rw [mul_neg, abs_neg, abs_of_nonneg (mul_nonneg s.coe_nonneg hu)]
  rw [hangle, habs]
  ring

/-- When the subordinator scale satisfies `s = γ_A * cos(π α / 4) ^ (2 / α)`, the Laplace transform
of `subordinatorMeasure α s` simplifies to `exp (-((γ_A * u) ^ (α / 2)))` for `0 ≤ u`. -/
theorem integral_exp_neg_mul_subordinatorMeasure_of_scale_eq {α : ℝ} (hα : α ∈ Ioo 0 2)
    {s γ_A : ℝ≥0} (hs : (s : ℝ) = (γ_A : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α))
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ a, Real.exp (-u * a) ∂(subordinatorMeasure α s) =
      Real.exp (-((γ_A : ℝ) * u) ^ (α / 2)) := by
  rw [integral_exp_neg_mul_subordinatorMeasure hα s hu]
  congr 2
  have hcos : 0 < Real.cos (Real.pi * α / 4) := cos_pi_mul_div_four_pos hα
  have hmul : (s : ℝ) * u = ((γ_A : ℝ) * u) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [hs]; ring
  rw [hmul, Real.mul_rpow (mul_nonneg γ_A.coe_nonneg hu) (Real.rpow_pos_of_pos hcos _).le,
    ← Real.rpow_mul hcos.le, div_mul_div_cancel₀ hα.1.ne', div_self two_ne_zero, Real.rpow_one,
    mul_div_cancel_right₀ _ hcos.ne']

/-- For the canonical cosine scale `subordinatorCosScale α = cos(π α / 4) ^ (2 / α)`, the Laplace
transform of `subordinatorMeasure α (subordinatorCosScale α)` is `exp (-(u ^ (α / 2)))` for
`0 ≤ u`. -/
theorem integral_exp_neg_mul_subordinatorMeasure_cosScale {α : ℝ} (hα : α ∈ Ioo 0 2)
    {u : ℝ} (hu : 0 ≤ u) :
    ∫ a, Real.exp (-u * a) ∂(subordinatorMeasure α (subordinatorCosScale α)) =
      Real.exp (-(u ^ (α / 2))) := by
  have hs : (subordinatorCosScale α : ℝ) =
      ((1 : ℝ≥0) : ℝ) * Real.cos (Real.pi * α / 4) ^ (2 / α) := by
    rw [NNReal.coe_one, one_mul, coe_subordinatorCosScale hα]
  simpa only [NNReal.coe_one, one_mul] using
    integral_exp_neg_mul_subordinatorMeasure_of_scale_eq hα hs hu

end Subordinator

section ModelDefinitions

variable {Ω : Type*}

/-- Canonical `2 × 2` covariance matrix `Σ = [[σ₁², ρ σ₁ σ₂], [ρ σ₁ σ₂, σ₂²]]` of the underlying
centered bivariate Gaussian vector `(G₁, G₂) ~ N(0, Σ)`. -/
def subGaussianCovMatrix (ρ σ₁ σ₂ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    if i = 0 then (if j = 0 then σ₁ ^ 2 else ρ * σ₁ * σ₂)
    else (if j = 0 then ρ * σ₁ * σ₂ else σ₂ ^ 2)

theorem subGaussianCovMatrix_def (ρ σ₁ σ₂ : ℝ) :
    subGaussianCovMatrix ρ σ₁ σ₂ =
      Matrix.of fun i j ↦
        if i = 0 then (if j = 0 then σ₁ ^ 2 else ρ * σ₁ * σ₂)
        else (if j = 0 then ρ * σ₁ * σ₂ else σ₂ ^ 2) := by rfl

@[simp, grind =]
theorem subGaussianCovMatrix_apply (ρ σ₁ σ₂ : ℝ) (i j : Fin 2) :
    subGaussianCovMatrix ρ σ₁ σ₂ i j =
      if i = 0 then (if j = 0 then σ₁ ^ 2 else ρ * σ₁ * σ₂)
      else (if j = 0 then ρ * σ₁ * σ₂ else σ₂ ^ 2) := by rfl

/-- The covariance matrix `subGaussianCovMatrix ρ σ₁ σ₂` is Hermitian (symmetric). -/
theorem subGaussianCovMatrix_isHermitian (ρ σ₁ σ₂ : ℝ) :
    (subGaussianCovMatrix ρ σ₁ σ₂).IsHermitian := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp

/-- For `|ρ| ≤ 1`, the covariance matrix `subGaussianCovMatrix ρ σ₁ σ₂` is positive
semidefinite. -/
theorem subGaussianCovMatrix_posSemidef {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ σ₂ : ℝ) :
    (subGaussianCovMatrix ρ σ₁ σ₂).PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨subGaussianCovMatrix_isHermitian ρ σ₁ σ₂, fun x ↦ ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, subGaussianCovMatrix_apply,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have h1 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have hquad :
      x 0 * (σ₁ ^ 2 * x 0 + ρ * σ₁ * σ₂ * x 1) +
        x 1 * (ρ * σ₁ * σ₂ * x 0 + σ₂ ^ 2 * x 1) =
      (ρ * σ₁ * x 0 + σ₂ * x 1) ^ 2 + (1 - ρ ^ 2) * (σ₁ * x 0) ^ 2 := by
    ring
  rw [hquad]
  exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr h1) (sq_nonneg _))

/-- For `0 < σ₁`, `0 < σ₂`, and `|ρ| < 1`, the covariance matrix `subGaussianCovMatrix ρ σ₁ σ₂`
is strictly positive definite. -/
theorem subGaussianCovMatrix_posDef {ρ σ₁ σ₂ : ℝ} (hσ₁ : 0 < σ₁) (hσ₂ : 0 < σ₂)
    (hρ : |ρ| < 1) :
    (subGaussianCovMatrix ρ σ₁ σ₂).PosDef := by
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨subGaussianCovMatrix_isHermitian ρ σ₁ σ₂, fun x hx ↦ ?_⟩
  simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_two, subGaussianCovMatrix_apply,
    ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
  have h1 : 0 < 1 - ρ ^ 2 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  have hquad :
      x 0 * (σ₁ ^ 2 * x 0 + ρ * σ₁ * σ₂ * x 1) +
        x 1 * (ρ * σ₁ * σ₂ * x 0 + σ₂ ^ 2 * x 1) =
      (ρ * σ₁ * x 0 + σ₂ * x 1) ^ 2 + (1 - ρ ^ 2) * (σ₁ * x 0) ^ 2 := by
    ring
  rw [hquad]
  by_cases hx0 : x 0 = 0
  · have hx1 : x 1 ≠ 0 := by
      intro h
      apply hx
      ext i
      fin_cases i
      · exact hx0
      · exact h
    rw [hx0]
    have hpos : 0 < (σ₂ * x 1) ^ 2 := sq_pos_of_ne_zero (mul_ne_zero hσ₂.ne' hx1)
    nlinarith
  · have hpos : 0 < (1 - ρ ^ 2) * (σ₁ * x 0) ^ 2 :=
      mul_pos h1 (sq_pos_of_ne_zero (mul_ne_zero hσ₁.ne' hx0))
    linarith [sq_nonneg (ρ * σ₁ * x 0 + σ₂ * x 1)]

/-- The linear regression slope `β = ρ * (σ₁ / σ₂)` of the sub-Gaussian model. -/
def subGaussianSlope (ρ σ₁ σ₂ : ℝ) : ℝ := ρ * (σ₁ / σ₂)

theorem subGaussianSlope_def (ρ σ₁ σ₂ : ℝ) :
    subGaussianSlope ρ σ₁ σ₂ = ρ * (σ₁ / σ₂) := by rfl

/-- The conditional Gaussian variance `τ² = σ₁² * (1 - ρ²)` of `G₁` given `G₂`. -/
def subGaussianCondVar (ρ σ₁ : ℝ) : ℝ≥0 :=
  (σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal

theorem subGaussianCondVar_def (ρ σ₁ : ℝ) :
    subGaussianCondVar ρ σ₁ = (σ₁ ^ 2 * (1 - ρ ^ 2)).toNNReal := by rfl

@[simp, grind =]
theorem coe_subGaussianCondVar {ρ : ℝ} (hρ : |ρ| ≤ 1) (σ₁ : ℝ) :
    (subGaussianCondVar ρ σ₁ : ℝ) = σ₁ ^ 2 * (1 - ρ ^ 2) := by
  have h1 : ρ ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  exact Real.coe_toNNReal _ (mul_nonneg (sq_nonneg σ₁) (sub_nonneg.mpr h1))

/-- For `0 < σ₁` and `|ρ| < 1`, the conditional variance `subGaussianCondVar ρ σ₁` is strictly
positive. -/
theorem subGaussianCondVar_pos {ρ σ₁ : ℝ} (hσ₁ : 0 < σ₁) (hρ : |ρ| < 1) :
    0 < subGaussianCondVar ρ σ₁ := by
  rw [← NNReal.coe_pos, coe_subGaussianCondVar hρ.le]
  have h1 : ρ ^ 2 < 1 := by rw [← sq_abs]; nlinarith [abs_nonneg ρ]
  exact mul_pos (sq_pos_of_pos hσ₁) (sub_pos.mpr h1)

/-- The first coordinate `X ω = √(A ω) * G₁ ω` of the sub-Gaussian vector `(X, Y)`. -/
def subGaussianX (A G₁ : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (A ω) * G₁ ω

theorem subGaussianX_def (A G₁ : Ω → ℝ) :
    subGaussianX A G₁ = fun ω ↦ Real.sqrt (A ω) * G₁ ω := by rfl

@[simp, grind =]
theorem subGaussianX_apply (A G₁ : Ω → ℝ) (ω : Ω) :
    subGaussianX A G₁ ω = Real.sqrt (A ω) * G₁ ω := by rfl

/-- The second coordinate `Y ω = √(A ω) * G₂ ω` (observation) of the sub-Gaussian vector
`(X, Y)`. -/
def subGaussianY (A G₂ : Ω → ℝ) (ω : Ω) : ℝ :=
  Real.sqrt (A ω) * G₂ ω

theorem subGaussianY_def (A G₂ : Ω → ℝ) :
    subGaussianY A G₂ = fun ω ↦ Real.sqrt (A ω) * G₂ ω := by rfl

@[simp, grind =]
theorem subGaussianY_apply (A G₂ : Ω → ℝ) (ω : Ω) :
    subGaussianY A G₂ ω = Real.sqrt (A ω) * G₂ ω := by rfl

/-- Orthogonal Gaussian residual `Z ω = G ω 0 - β * G ω 1` associated with a bivariate Gaussian
vector `G = (G₁, G₂) ~ N(0, Σ)`. -/
def subGaussianOrthogResidual (ρ σ₁ σ₂ : ℝ) (G : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) : ℝ :=
  G ω 0 - subGaussianSlope ρ σ₁ σ₂ * G ω 1

theorem subGaussianOrthogResidual_def (ρ σ₁ σ₂ : ℝ) (G : Ω → EuclideanSpace ℝ (Fin 2)) :
    subGaussianOrthogResidual ρ σ₁ σ₂ G =
      fun ω ↦ G ω 0 - subGaussianSlope ρ σ₁ σ₂ * G ω 1 := by rfl

@[simp, grind =]
theorem subGaussianOrthogResidual_apply (ρ σ₁ σ₂ : ℝ) (G : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    subGaussianOrthogResidual ρ σ₁ σ₂ G ω = G ω 0 - subGaussianSlope ρ σ₁ σ₂ * G ω 1 := by rfl

/-- Pointwise decomposition `G ω 0 = β * G ω 1 + Z ω`. -/
theorem subGaussian_G1_eq_slope_mul_G2_add_residual (ρ σ₁ σ₂ : ℝ)
    (G : Ω → EuclideanSpace ℝ (Fin 2)) (ω : Ω) :
    G ω 0 = subGaussianSlope ρ σ₁ σ₂ * G ω 1 + subGaussianOrthogResidual ρ σ₁ σ₂ G ω := by
  simp only [subGaussianOrthogResidual_apply]
  ring

end ModelDefinitions

section BivariateGaussianDecomposition

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}

/-- The first coordinate `G₁ = (fun ω ↦ G ω 0)` of `G ~ N(0, Σ)` has law `N(0, σ₁²)`. -/
theorem hasLaw_subGaussian_G1_coord {G : Ω → EuclideanSpace ℝ (Fin 2)} {ρ σ₁ σ₂ : ℝ}
    (hρ : |ρ| ≤ 1)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    HasLaw (fun ω ↦ G ω 0) (gaussianReal 0 (σ₁ ^ 2).toNNReal) P := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (subGaussianCovMatrix_posSemidef hρ σ₁ σ₂) (i := (0 : Fin 2))
  simpa [Function.comp_def] using hmp.hasLaw.comp hG

/-- The second coordinate `G₂ = (fun ω ↦ G ω 1)` of `G ~ N(0, Σ)` has law `N(0, σ₂²)`. -/
theorem hasLaw_subGaussian_G2_coord {G : Ω → EuclideanSpace ℝ (Fin 2)} {ρ σ₁ σ₂ : ℝ}
    (hρ : |ρ| ≤ 1)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    HasLaw (fun ω ↦ G ω 1) (gaussianReal 0 (σ₂ ^ 2).toNNReal) P := by
  have hmp := measurePreserving_eval_multivariateGaussian (μ := (0 : EuclideanSpace ℝ (Fin 2)))
    (subGaussianCovMatrix_posSemidef hρ σ₁ σ₂) (i := (1 : Fin 2))
  simpa [Function.comp_def] using hmp.hasLaw.comp hG

/-- Joint distribution of `(G₂, Z)` where `Z = G₁ - β G₂` for `G ~ N(0, Σ)`:
`(G₂, Z)` has product law `N(0, σ₂²) × N(0, σ₁² (1 - ρ²))`. -/
theorem hasLaw_subGaussian_G2_orthogResidual_prod {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    HasLaw (fun ω ↦ (G ω 1, subGaussianOrthogResidual ρ σ₁ σ₂ G ω))
      ((gaussianReal 0 (σ₂ ^ 2).toNNReal).prod (gaussianReal 0 (subGaussianCondVar ρ σ₁))) P := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  let toE : ℝ × ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun p ↦ WithLp.toLp 2 (fun i : Fin 2 ↦ if i = 0 then p.1 else p.2)
  let fromE : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ := fun v ↦ (v 0, v 1)
  let T : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) :=
    fun v ↦ WithLp.toLp 2 (fun i : Fin 2 ↦
      if i = 0 then v 1 else v 0 - subGaussianSlope ρ σ₁ σ₂ * v 1)
  have htoE_meas : Measurable toE :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact continuous_fst
      · exact continuous_snd)).measurable
  have hfromE_meas : Measurable fromE := by
    change Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦ (v 0, v 1))
    fun_prop
  have hT_meas : Measurable T :=
    ((PiLp.continuous_toLp 2 (fun _ : Fin 2 ↦ ℝ)).comp (continuous_pi fun i ↦ by
      fin_cases i
      · exact (continuous_apply (1 : Fin 2)).comp (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))
      · exact ((continuous_apply (0 : Fin 2)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ))).sub
          (continuous_const.mul ((continuous_apply (1 : Fin 2)).comp
            (PiLp.continuous_ofLp 2 (fun _ : Fin 2 ↦ ℝ)))))).measurable
  have hleft_inv : fromE ∘ toE = id := by
    ext ⟨a, b⟩ <;> simp [fromE, toE]
  have hcomp_T : (fun ω ↦ (G ω 1, subGaussianOrthogResidual ρ σ₁ σ₂ G ω)) = fromE ∘ (T ∘ G) := by
    ext ω <;> simp [fromE, T, subGaussianOrthogResidual_apply]
  have hmap_E :
      (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)).map T =
        ((gaussianReal 0 (σ₂ ^ 2).toNNReal).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map toE := by
    let _ : IsProbabilityMeasure ((multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)).map T) :=
      ⟨by rw [Measure.map_apply hT_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    let _ : IsProbabilityMeasure
        (((gaussianReal 0 (σ₂ ^ 2).toNNReal).prod
          (gaussianReal 0 (subGaussianCondVar ρ σ₁))).map toE) :=
      ⟨by rw [Measure.map_apply htoE_meas MeasurableSet.univ, preimage_univ, measure_univ]⟩
    apply Measure.ext_of_charFun
    funext u
    rw [charFun_apply, charFun_apply,
      integral_map hT_meas.aemeasurable (by fun_prop),
      integral_map htoE_meas.aemeasurable (by fun_prop)]
    let w : EuclideanSpace ℝ (Fin 2) :=
      WithLp.toLp 2 (fun i : Fin 2 ↦
        if i = 0 then u 1 else u 0 - subGaussianSlope ρ σ₁ σ₂ * u 1)
    have hinner_lhs (v : EuclideanSpace ℝ (Fin 2)) :
        inner ℝ (T v) u = inner ℝ v w := by
      rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
      simp only [star_trivial, dotProduct, Fin.sum_univ_two, T, w,
        ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
      ring
    have hlhs :
        ∫ v, Complex.exp ((inner ℝ (T v) u : ℂ) * Complex.I)
          ∂(multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) =
        charFun (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) w := by
      rw [charFun_apply]
      refine integral_congr_ae (ae_of_all _ fun v ↦ ?_)
      dsimp only
      rw [hinner_lhs v]
    have hrhs :
        ∫ p, Complex.exp ((inner ℝ (toE p) u : ℂ) * Complex.I)
          ∂((gaussianReal 0 (σ₂ ^ 2).toNNReal).prod
            (gaussianReal 0 (subGaussianCondVar ρ σ₁))) =
        charFun (gaussianReal 0 (σ₂ ^ 2).toNNReal) (u 0) *
          charFun (gaussianReal 0 (subGaussianCondVar ρ σ₁)) (u 1) := by
      have hsplit (p : ℝ × ℝ) :
          Complex.exp ((inner ℝ (toE p) u : ℂ) * Complex.I) =
            Complex.exp (((u 0 * p.1 : ℝ) : ℂ) * Complex.I) *
              Complex.exp (((u 1 * p.2 : ℝ) : ℂ) * Complex.I) := by
        rw [← Complex.exp_add]
        congr 1
        rw [EuclideanSpace.inner_eq_star_dotProduct]
        simp only [star_trivial, dotProduct, Fin.sum_univ_two, toE,
          ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide]
        push_cast
        ring
      simp_rw [hsplit]
      rw [integral_prod_mul (f := fun x : ℝ ↦ Complex.exp (((u 0 * x : ℝ) : ℂ) * Complex.I))
        (g := fun y : ℝ ↦ Complex.exp (((u 1 * y : ℝ) : ℂ) * Complex.I)),
        charFun_apply_real, charFun_apply_real]
      congr 1 <;> refine integral_congr_ae (ae_of_all _ fun x ↦ ?_) <;>
        (dsimp only; congr 1; push_cast; ring)
    rw [hlhs, hrhs, charFun_multivariateGaussian (subGaussianCovMatrix_posSemidef hρ σ₁ σ₂),
      charFun_gaussianReal, charFun_gaussianReal, ← Complex.exp_add]
    congr 1
    simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, zero_sub,
      mul_zero, Real.coe_toNNReal _ (sq_nonneg _), coe_subGaussianCondVar hρ]
    have hquad :
        (w.ofLp ⬝ᵥ subGaussianCovMatrix ρ σ₁ σ₂ *ᵥ w.ofLp : ℝ) =
          σ₂ ^ 2 * (u 0) ^ 2 + σ₁ ^ 2 * (1 - ρ ^ 2) * (u 1) ^ 2 := by
      simp only [dotProduct, mulVec, Fin.sum_univ_two, subGaussianCovMatrix_apply,
        w, ↓reduceIte, show (1 : Fin 2) ≠ 0 by decide, subGaussianSlope_def]
      field_simp [hσ₂.ne']
      ring
    rw [hquad]
    push_cast
    ring
  have hae : AEMeasurable (fun ω ↦ (G ω 1, subGaussianOrthogResidual ρ σ₁ σ₂ G ω)) P := by
    rw [hcomp_T]
    exact hfromE_meas.comp_aemeasurable (hT_meas.comp_aemeasurable hG.aemeasurable)
  refine ⟨hae, ?_⟩
  rw [hcomp_T, ← AEMeasurable.map_map_of_aemeasurable hfromE_meas.aemeasurable
      (hT_meas.comp_aemeasurable hG.aemeasurable),
    ← AEMeasurable.map_map_of_aemeasurable hT_meas.aemeasurable hG.aemeasurable,
    hG.map_eq, hmap_E, Measure.map_map hfromE_meas htoE_meas, hleft_inv, Measure.map_id]

/-- The orthogonal Gaussian residual `Z = G₁ - β G₂` has law `N(0, σ₁² (1 - ρ²))`. -/
theorem hasLaw_subGaussian_orthogResidual {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    HasLaw (subGaussianOrthogResidual ρ σ₁ σ₂ G)
      (gaussianReal 0 (subGaussianCondVar ρ σ₁)) P := by
  have hprod := hasLaw_subGaussian_G2_orthogResidual_prod hσ₂ hρ hG
  exact MeasureTheory.measurePreserving_snd.hasLaw.comp hprod

/-- The second Gaussian coordinate `G₂` and the orthogonal residual `Z = G₁ - β G₂` are
independent. -/
theorem indepFun_subGaussian_G2_orthogResidual {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P) :
    IndepFun (fun ω ↦ G ω 1) (subGaussianOrthogResidual ρ σ₁ σ₂ G) P := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  exact (indepFun_iff_hasLaw_prodMk_prod
    (hasLaw_subGaussian_G2_coord hρ hG)
    (hasLaw_subGaussian_orthogResidual hσ₂ hρ hG)).mpr
    (hasLaw_subGaussian_G2_orthogResidual_prod hσ₂ hρ hG)

/-- When `A` is independent of `G`, `A` is independent of the pair `(G₂, Z)`. -/
theorem indepFun_subGaussian_A_G2_orthogResidual {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    (ρ σ₁ σ₂ : ℝ) (hind : IndepFun A G P) :
    IndepFun A (fun ω ↦ (G ω 1, subGaussianOrthogResidual ρ σ₁ σ₂ G ω)) P := by
  let T : EuclideanSpace ℝ (Fin 2) → ℝ × ℝ :=
    fun v ↦ (v 1, v 0 - subGaussianSlope ρ σ₁ σ₂ * v 1)
  have hT_meas : Measurable T := by
    change Measurable (fun v : EuclideanSpace ℝ (Fin 2) ↦
      (v 1, v 0 - subGaussianSlope ρ σ₁ σ₂ * v 1))
    fun_prop
  exact hind.comp measurable_id hT_meas

/-- When `A ~ μ_A` is independent of `G ~ N(0, Σ)`, the pair `(A, G₂)` is independent of the
orthogonal residual `Z = G₁ - β G₂`. -/
theorem indepFun_subGaussian_AG2_orthogResidual {A : Ω → ℝ} {G : Ω → EuclideanSpace ℝ (Fin 2)}
    {μA : Measure ℝ} {ρ σ₁ σ₂ : ℝ} (hσ₂ : 0 < σ₂) (hρ : |ρ| ≤ 1)
    (hA : HasLaw A μA P)
    (hG : HasLaw G (multivariateGaussian 0 (subGaussianCovMatrix ρ σ₁ σ₂)) P)
    (hind : IndepFun A G P) :
    IndepFun (fun ω ↦ (A ω, G ω 1)) (subGaussianOrthogResidual ρ σ₁ σ₂ G) P := by
  let _ : IsProbabilityMeasure P := hG.isProbabilityMeasure
  have hG₂ := hasLaw_subGaussian_G2_coord hρ hG
  have hZ := hasLaw_subGaussian_orthogResidual hσ₂ hρ hG
  have hGZ := hasLaw_subGaussian_G2_orthogResidual_prod hσ₂ hρ hG
  have hindA_GZ := indepFun_subGaussian_A_G2_orthogResidual ρ σ₁ σ₂ hind
  have hA_GZ := (indepFun_iff_hasLaw_prodMk_prod hA hGZ).mp hindA_GZ
  have hindA_G₂ : IndepFun A (fun ω ↦ G ω 1) P :=
    hindA_GZ.comp measurable_id measurable_fst
  have hAG₂ : HasLaw (fun ω ↦ (A ω, G ω 1)) (μA.prod (gaussianReal 0 (σ₂ ^ 2).toNNReal)) P :=
    (indepFun_iff_hasLaw_prodMk_prod hA hG₂).mp hindA_G₂
  refine (indepFun_iff_hasLaw_prodMk_prod hAG₂ hZ).mpr ?_
  have hmp := (MeasureTheory.measurePreserving_prodAssoc
    (μa := μA) (μb := gaussianReal 0 (σ₂ ^ 2).toNNReal)
    (μc := gaussianReal 0 (subGaussianCondVar ρ σ₁))).symm
  exact hmp.hasLaw.comp hA_GZ

end BivariateGaussianDecomposition

end Papers.arxiv_2601_09554
