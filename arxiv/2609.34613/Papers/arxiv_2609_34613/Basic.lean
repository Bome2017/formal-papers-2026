module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zeyuan Yu, Zhi Chang, Shiwei Lan,
   "Probabilistic Geodesic Flow Matching on Location-Scale Families", arXiv:2609.34613 (v1),
   https://arxiv.org/abs/2609.34613. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.Distributions.ExponentialPower.Basic
public import PaperLib.Probability.Distributions.ExponentialPower.FisherMetric
public import PaperLib.Probability.Distributions.ExponentialPower.Moments

import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.PosDef
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.MeasureTheory.Measure.WithDensity
import TauCeti.Probability.Density
import TauCeti.Probability.HasLaw

/-!
# Location–Scale Families, Exponential Power Laws, and Flow Matching Preliminaries

This module formalizes the foundational definitions and distributional properties in Zeyuan Yu,
Zhi Chang, and Shiwei Lan, *Probabilistic Geodesic Flow Matching on Location-Scale Families*
(`arXiv:2609.34613v1`), under standard Lean axioms.

## Main declarations

* `locationScaleTransform`, `locationScaleMeasure`, `locationScaleMeasure_orthant_cdf`,
  `locationScalePDF`, `locationScaleMeasure_withDensity_eq`: location–scale affine maps,
  pushforward laws, orthant cumulative distribution identity, and Lebesgue density scaling.
* `isoExpPowerMeasure`, `isoExpPowerMeasure_eq_locationScaleMeasure`,
  `expPowerMeasure_two_eq_gaussian`, `isoExpPowerMeasure_two_eq_gaussian`: isotropic exponential
  power family and Gaussian specialization at `q = 2`.
* `expPower_mean_and_cov`, `isoExpPower_mean_and_cov`,
  `expPower_generative_law_of_mul_transpose`,
  `expPower_mahalanobis_direction_decomp_of_mul_transpose`, `isoExpPower_prop_epd`,
  `isoExpPower_prop_epd_of_mul_transpose`: mean, covariance, and radial–spherical decomposition
  for any factor `L * Lᵀ = Sigma`.
* `isoExpPower_fisherRao_metric`, `isoExpPower_fisherRao_metric_of_two_le`: Fisher–Rao metric,
  negative expected scale Hessian, and `q = 2` hyperbolic distance specialization.
* `locationScaleVectorField`, `affineFlow`, `otInterpolantLoc`, `otInterpolantScale`,
  `sinusoidalLoc`, `sinusoidalScale`, `euclideanFlowEnergy`, `fisherRaoFlowEnergy`,
  `fisherScaleKappa`: velocity fields, interpolants, and flow energy functionals.

## Source correspondence

* `pgFM_arXiv.tex` (`arXiv:2609.34613v1`): Section 2.1, Section 2.2
  (location–scale family definition, exponential power density, Gaussian remark, and
  `\label{prop:epd_prop}`), Section 3, Section 4, and Appendix A (`\label{eq:prob_locscal}`, and
  Gaussian Fisher–Rao distance remark).

## Formalization Notes

* In `\label{lem:frmetric}` (`pgFM_arXiv.tex:2555–2576`), finiteness and positivity of the
  location Fisher information constant `c_μ(d, q)` require `(d - 2) / q + 2 > 0`, which holds for
  all `q > 0` when `d ≥ 2` (`isoExpPower_fisherRao_metric_of_two_le`) and reduces to `q > 1 / 2`
  when `d = 1`; see `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2609_34613

open MeasureTheory ProbabilityTheory Matrix Real Set
open scoped ENNReal RealInnerProductSpace MatrixOrder

/-! ### Location–Scale Families (Definition 2.1 and `eq:prob_locscal`) -/

section LocationScale

/-- Location–scale affine transformation `z ↦ μ + σ • z` on `EuclideanSpace ℝ ι`. -/
def locationScaleTransform {ι : Type*} (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (z : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := μ + σ • z
/-- Unapplied definitional expansion of `locationScaleTransform`. -/
theorem locationScaleTransform_def {ι : Type*} (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    locationScaleTransform μ σ = fun z ↦ μ + σ • z := by rfl
/-- Pointwise evaluation of `locationScaleTransform`. -/
@[simp] theorem locationScaleTransform_apply {ι : Type*} (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    (z : EuclideanSpace ℝ ι) : locationScaleTransform μ σ z = μ + σ • z := by rfl
/-- At zero location and unit scale, `locationScaleTransform` is the identity. -/
theorem locationScaleTransform_zero_one {ι : Type*} (z : EuclideanSpace ℝ ι) :
    locationScaleTransform (0 : EuclideanSpace ℝ ι) 1 z = z := by simp
/-- Continuity of `locationScaleTransform μ σ`. -/
theorem continuous_locationScaleTransform {ι : Type*} [Finite ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) : Continuous (locationScaleTransform μ σ) := by
  cases nonempty_fintype ι; rw [locationScaleTransform_def]; fun_prop
/-- Measurability of `locationScaleTransform μ σ`. -/
theorem measurable_locationScaleTransform {ι : Type*} [Finite ι]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) : Measurable (locationScaleTransform μ σ) := by
  cases nonempty_fintype ι; exact (continuous_locationScaleTransform μ σ).measurable

/-- Pushforward measure `P₀.map (locationScaleTransform μ σ)` in a location–scale family. -/
def locationScaleMeasure {ι : Type*} (P₀ : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  P₀.map (locationScaleTransform μ σ)
/-- Definitional expansion of `locationScaleMeasure`. -/
theorem locationScaleMeasure_def {ι : Type*} (P₀ : Measure (EuclideanSpace ℝ ι))
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    locationScaleMeasure P₀ μ σ = P₀.map (locationScaleTransform μ σ) := by rfl
/-- Evaluation of `locationScaleMeasure` on a measurable set. -/
@[simp] theorem locationScaleMeasure_apply {ι : Type*} [Finite ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) (μ : EuclideanSpace ℝ ι) (σ : ℝ)
    {s : Set (EuclideanSpace ℝ ι)} (hs : MeasurableSet s) :
    locationScaleMeasure P₀ μ σ s = P₀ (locationScaleTransform μ σ ⁻¹' s) := by
  rw [locationScaleMeasure_def]
  exact Measure.map_apply (measurable_locationScaleTransform μ σ) hs
/-- At zero location and unit scale, `locationScaleMeasure` recovers `P₀`. -/
theorem locationScaleMeasure_zero_one {ι : Type*} (P₀ : Measure (EuclideanSpace ℝ ι)) :
    locationScaleMeasure P₀ 0 1 = P₀ := by
  rw [locationScaleMeasure_def, locationScaleTransform_def]; simp
/-- Pushing a probability measure forward by `locationScaleTransform μ σ` yields a probability
measure. -/
instance isProbabilityMeasure_locationScaleMeasure {ι : Type*} [Finite ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure P₀]
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) : IsProbabilityMeasure (locationScaleMeasure P₀ μ σ) := by
  rw [locationScaleMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_locationScaleTransform μ σ).aemeasurable).mpr inferInstance

/-- Orthant cumulative distribution identity for a location–scale family (`0 < σ`). -/
theorem locationScaleMeasure_orthant_cdf {ι : Type*} [Finite ι]
    (P₀ : Measure (EuclideanSpace ℝ ι)) (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ ι) :
    locationScaleMeasure P₀ μ σ {y | ∀ i, y i ≤ x i} =
      P₀ {z | ∀ i, z i ≤ (x i - μ i) / σ} := by
  cases nonempty_fintype ι
  have hm : MeasurableSet {y : EuclideanSpace ℝ ι | ∀ i, y i ≤ x i} := by
    have heq : {y : EuclideanSpace ℝ ι | ∀ i, y i ≤ x i} =
        ⋂ i : ι, (fun y : EuclideanSpace ℝ ι ↦ y i) ⁻¹' Iic (x i) := by ext y; simp
    rw [heq]; exact MeasurableSet.iInter fun i ↦ measurableSet_Iic.preimage (by fun_prop)
  rw [locationScaleMeasure_apply P₀ μ σ hm]
  congr 1; ext z
  simp only [mem_preimage, mem_ofPred, locationScaleTransform_apply, PiLp.add_apply,
    PiLp.smul_apply, smul_eq_mul]
  refine forall_congr' fun i ↦ ?_
  rw [le_div_iff₀ hσ]
  exact ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Rescaled Lebesgue density `σ ^ (-d) * p₀ (σ⁻¹ • (x - μ))` of a location–scale law. -/
def locationScalePDF {ι : Type*} (p₀ : EuclideanSpace ℝ ι → ℝ) (d : ℕ)
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) : ℝ :=
  σ ^ (-(d : ℝ)) * p₀ (σ⁻¹ • (x - μ))
/-- Unapplied definitional expansion of `locationScalePDF`. -/
theorem locationScalePDF_def {ι : Type*} (p₀ : EuclideanSpace ℝ ι → ℝ) (d : ℕ)
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    locationScalePDF p₀ d μ σ = fun x ↦ σ ^ (-(d : ℝ)) * p₀ (σ⁻¹ • (x - μ)) := by rfl
/-- Pointwise evaluation of `locationScalePDF`. -/
@[simp] theorem locationScalePDF_apply {ι : Type*} (p₀ : EuclideanSpace ℝ ι → ℝ) (d : ℕ)
    (μ : EuclideanSpace ℝ ι) (σ : ℝ) (x : EuclideanSpace ℝ ι) :
    locationScalePDF p₀ d μ σ x = σ ^ (-(d : ℝ)) * p₀ (σ⁻¹ • (x - μ)) := by rfl
/-- Nonnegativity of `locationScalePDF` for positive scale and nonnegative base density. -/
theorem locationScalePDF_nonneg {ι : Type*} {p₀ : EuclideanSpace ℝ ι → ℝ}
    (hnn : ∀ z, 0 ≤ p₀ z) (d : ℕ) (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ)
    (x : EuclideanSpace ℝ ι) : 0 ≤ locationScalePDF p₀ d μ σ x := by
  rw [locationScalePDF_apply]; exact mul_nonneg (Real.rpow_nonneg hσ.le _) (hnn _)
/-- Measurability of `locationScalePDF` when `p₀` is measurable. -/
theorem measurable_locationScalePDF {ι : Type*} [Finite ι] {p₀ : EuclideanSpace ℝ ι → ℝ}
    (hp₀ : Measurable p₀) (d : ℕ) (μ : EuclideanSpace ℝ ι) (σ : ℝ) :
    Measurable (locationScalePDF p₀ d μ σ) := by
  cases nonempty_fintype ι; rw [locationScalePDF_def]; fun_prop

/-- Density pushforward formula for location–scale families (`0 < σ`). -/
theorem locationScaleMeasure_withDensity_eq {ι : Type*} [Fintype ι]
    (p₀ : EuclideanSpace ℝ ι → ℝ) (μ : EuclideanSpace ℝ ι) {σ : ℝ} (hσ : 0 < σ) :
    locationScaleMeasure (volume.withDensity fun z ↦ ENNReal.ofReal (p₀ z)) μ σ =
      volume.withDensity fun x ↦
        ENNReal.ofReal (locationScalePDF p₀ (Fintype.card ι) μ σ x) := by
  let A : EuclideanSpace ℝ ι ≃L[ℝ] EuclideanSpace ℝ ι :=
    { toFun := fun z ↦ σ • z, invFun := fun x ↦ σ⁻¹ • x
      left_inv := fun z ↦ inv_smul_smul₀ hσ.ne' z
      right_inv := fun x ↦ smul_inv_smul₀ hσ.ne' x
      map_add' := fun x y ↦ smul_add σ x y, map_smul' := fun a x ↦ smul_comm σ a x }
  have hdet : LinearMap.det (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) =
      σ ^ Fintype.card ι := by
    have hlin : (A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι) = σ • LinearMap.id :=
      LinearMap.ext fun _ ↦ rfl
    rw [hlin, LinearMap.det_smul, LinearMap.det_id, mul_one, finrank_euclideanSpace]
  have hAfun : locationScaleTransform μ σ = fun z ↦ μ + A z := by ext z i; simp [A]
  rw [locationScaleMeasure_def, hAfun, Measure.map_affine_withDensity]
  refine withDensity_congr_ae (.of_forall fun x ↦ ?_)
  dsimp only
  have hdet_inv : |(A : EuclideanSpace ℝ ι →ₗ[ℝ] EuclideanSpace ℝ ι).det|⁻¹ =
      σ ^ (-(Fintype.card ι : ℝ)) := by
    rw [hdet, abs_of_pos (pow_pos hσ _), ← Real.rpow_natCast, ← Real.rpow_neg hσ.le]
  rw [abs_inv, hdet_inv, ← ENNReal.ofReal_mul (Real.rpow_nonneg hσ.le _)]; rfl

end LocationScale

/-! ### Exponential Power Family and Proposition 2.1 -/

section ExponentialPower

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Isotropic multivariate exponential power distribution `expPowerMeasure μ ((σ ^ 2) • 1) q`. -/
def isoExpPowerMeasure (μ : EuclideanSpace ℝ ι) (σ q : ℝ) : Measure (EuclideanSpace ℝ ι) :=
  expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q
/-- Definitional expansion of `isoExpPowerMeasure`. -/
theorem isoExpPowerMeasure_def (μ : EuclideanSpace ℝ ι) (σ q : ℝ) :
    isoExpPowerMeasure μ σ q = expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q := by rfl
/-- Evaluation of `isoExpPowerMeasure` agrees with `expPowerMeasure μ ((σ ^ 2) • 1) q`. -/
@[simp] theorem isoExpPowerMeasure_apply_eq (μ : EuclideanSpace ℝ ι) (σ q : ℝ)
    (s : Set (EuclideanSpace ℝ ι)) :
    isoExpPowerMeasure μ σ q s = expPowerMeasure μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) q s := by rfl

/-- For `[Nonempty ι]`, `0 < σ`, and `0 < q`, `isoExpPowerMeasure μ σ q` is a probability
measure. -/
theorem isProbabilityMeasure_isoExpPowerMeasure [Nonempty ι] {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) (μ : EuclideanSpace ℝ ι) :
    IsProbabilityMeasure (isoExpPowerMeasure μ σ q) := by
  rw [isoExpPowerMeasure_def]
  exact isProbabilityMeasure_expPowerMeasure hq (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) μ

/-- Lebesgue density representation of `isoExpPowerMeasure μ σ q` in terms of
`r(x) = ‖x - μ‖ ^ 2 / σ ^ 2`. -/
theorem isoExpPowerMeasure_withDensity_eq {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (μ : EuclideanSpace ℝ ι) :
    isoExpPowerMeasure μ σ q =
      volume.withDensity fun x ↦
        ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * σ ^ (-(Fintype.card ι : ℝ)) *
          Real.exp (- (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2) / 2)) := by
  rw [isoExpPowerMeasure_def, expPowerMeasure_def]; congr 1; funext x
  rw [expPowerPDF_def, expPowerPDFReal_smul_one hq hσ, ← div_pow,
    Real.sq_rpow_div_two (div_nonneg (norm_nonneg _) hσ.le) q]

/-- Location–scale representation of `isoExpPowerMeasure μ σ q` from `expPowerMeasure 0 1 q`. -/
theorem isoExpPowerMeasure_eq_locationScaleMeasure {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    locationScaleMeasure (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q) μ σ =
      isoExpPowerMeasure μ σ q := by
  rw [locationScaleMeasure_def, locationScaleTransform_def, isoExpPowerMeasure_def,
    map_smul_add_expPowerMeasure_zero_one hq hσ μ]

/-- At shape `q = 2`, `expPowerMeasure μ Sigma 2` equals `multivariateGaussian μ Sigma`. -/
theorem expPowerMeasure_two_eq_gaussian [Nonempty ι] {Sigma : Matrix ι ι ℝ}
    (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    expPowerMeasure μ Sigma 2 = multivariateGaussian μ Sigma :=
  expPowerMeasure_two hS μ

/-- At shape `q = 2` and `0 < σ`, `isoExpPowerMeasure μ σ 2` equals
`multivariateGaussian μ ((σ ^ 2) • 1)`. -/
theorem isoExpPowerMeasure_two_eq_gaussian [Nonempty ι] {σ : ℝ} (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    isoExpPowerMeasure μ σ 2 = multivariateGaussian μ ((σ ^ 2) • (1 : Matrix ι ι ℝ)) := by
  rw [isoExpPowerMeasure_def]
  exact expPowerMeasure_two (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) μ

/-- Mean vector `μ` and covariance matrix `expPowerVarScale d q • Sigma` of a positive-definite
multivariate exponential power distribution. -/
theorem expPower_mean_and_cov [Nonempty ι] {q : ℝ} {Sigma : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (μ : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(expPowerMeasure μ Sigma q) = μ ∧
      TauCeti.covMatrix (expPowerMeasure μ Sigma q) =
        expPowerVarScale (Fintype.card ι) q • Sigma :=
  ⟨integral_id_expPowerMeasure hq hS μ, covMatrix_expPowerMeasure hq hS μ⟩

/-- Mean vector, isotropic covariance matrix, and expected squared Euclidean deviation of
`isoExpPowerMeasure μ σ q`. -/
theorem isoExpPower_mean_and_cov [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) :
    ∫ x, x ∂(isoExpPowerMeasure μ σ q) = μ ∧
      TauCeti.covMatrix (isoExpPowerMeasure μ σ q) =
        (expPowerVarScale (Fintype.card ι) q * σ ^ 2) • (1 : Matrix ι ι ℝ) ∧
      ∫ x, ‖x - μ‖ ^ 2 ∂(isoExpPowerMeasure μ σ q) =
        (Fintype.card ι : ℝ) * expPowerVarScale (Fintype.card ι) q * σ ^ 2 := by
  rw [isoExpPowerMeasure_def]
  exact ⟨integral_id_expPowerMeasure hq (Matrix.PosDef.one.smul (sq_pos_of_pos hσ)) μ,
    covMatrix_isoExpPowerMeasure hq hσ μ, integral_norm_sub_sq_isoExpPowerMeasure hq hσ μ⟩

private lemma det_ne_zero_of_mul_transpose {Sigma L : Matrix ι ι ℝ}
    (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) : L.det ≠ 0 := by
  intro h0
  have hdet : Sigma.det = 0 := by rw [← hL, Matrix.det_mul, Matrix.det_transpose, h0, zero_mul]
  exact hS.det_pos.ne' hdet

private lemma norm_inv_toEuclideanLin_sq_of_mul_transpose {Sigma L : Matrix ι ι ℝ}
    (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) (v : EuclideanSpace ℝ ι) :
    ‖L⁻¹.toEuclideanLin v‖ ^ 2 = ⟪v, Sigma⁻¹.toEuclideanLin v⟫ := by
  have hLunit : IsUnit L.det := isUnit_iff_ne_zero.mpr (det_ne_zero_of_mul_transpose hS hL)
  have h1 : Lᵀ * (L⁻¹)ᵀ = 1 := by
    rw [← Matrix.transpose_mul, Matrix.nonsing_inv_mul L hLunit, Matrix.transpose_one]
  have hSinv : Sigma⁻¹ = (L⁻¹)ᵀ * L⁻¹ := by
    refine Matrix.inv_eq_right_inv ?_
    calc
      Sigma * ((L⁻¹)ᵀ * L⁻¹) = L * (Lᵀ * (L⁻¹)ᵀ) * L⁻¹ := by rw [← hL]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [h1, Matrix.mul_one, Matrix.mul_nonsing_inv L hLunit]
  have hconj : (L⁻¹).conjTranspose * 1 * L⁻¹ = Sigma⁻¹ := by
    rw [Matrix.mul_one, Matrix.conjTranspose_eq_transpose_of_trivial, hSinv]
  rw [← real_inner_self_eq_norm_sq, ← hconj, ← Matrix.inner_toEuclideanLin_toEuclideanLin L⁻¹ 1 v]
  simp

/-- General elliptical affine transport for exponential power laws (`L * Lᵀ = Sigma`). -/
theorem map_affine_expPowerMeasure_zero_one_of_mul_transpose {q : ℝ} {Sigma L : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) (μ : EuclideanSpace ℝ ι) :
    (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map (fun z ↦ μ + L.toEuclideanLin z) =
      expPowerMeasure μ Sigma q := by
  let R := CFC.sqrt Sigma
  have hR : R.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg Sigma)
  have hRR : R * R = Sigma := CFC.sqrt_mul_sqrt_self Sigma hS.posSemidef.nonneg
  have hRdet : R.det ≠ 0 := by
    have hdetR : R.det = √Sigma.det := by simpa [R] using hS.posSemidef.det_sqrt
    rw [hdetR]; exact (Real.sqrt_pos.mpr hS.det_pos).ne'
  have hRunit : IsUnit R.det := isUnit_iff_ne_zero.mpr hRdet
  let Q : Matrix ι ι ℝ := R⁻¹ * L
  have hQ : Q ∈ Matrix.unitaryGroup ι ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    have hRinv_star : star R⁻¹ = R⁻¹ := by change R⁻¹ᴴ = R⁻¹; exact hR.isHermitian.inv.eq
    have hL_star : star L = Lᵀ := by ext i j; simp
    dsimp only [Q]; rw [star_mul, hRinv_star, hL_star]
    calc
      (R⁻¹ * L) * (Lᵀ * R⁻¹) = R⁻¹ * (L * Lᵀ) * R⁻¹ := by simp [Matrix.mul_assoc]
      _ = R⁻¹ * (R * R) * R⁻¹ := by rw [hL, ← hRR]
      _ = (R⁻¹ * R) * (R * R⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [Matrix.nonsing_inv_mul _ hRunit, Matrix.mul_nonsing_inv _ hRunit, mul_one]
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv ⟨Q, hQ⟩
  have hsymm : (expPowerMeasure 0 (1 : Matrix ι ι ℝ) q).map U =
      expPowerMeasure 0 (1 : Matrix ι ι ℝ) q := by
    simpa using (isSphericallySymmetric_expPowerMeasure_zero_smul (ι := ι) 1 q).map_eq U
  have hcomp : (fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z) =
      (fun w : EuclideanSpace ℝ ι ↦ μ + Matrix.toEuclideanCLM (𝕜 := ℝ) R w) ∘ U := by
    funext z; simp only [Function.comp_apply]
    have hUz : U z = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) L z) := by
      calc
        U z = Matrix.toEuclideanCLM (𝕜 := ℝ) Q z := by
          rw [Matrix.toEuclideanCLM_apply]
          exact Matrix.UnitaryGroup.toLinearIsometryEquiv_apply ⟨Q, hQ⟩ z
        _ = Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹ (Matrix.toEuclideanCLM (𝕜 := ℝ) L z) := by
          dsimp only [Q]; rw [map_mul, mul_apply_eq_comp]
    rw [hUz, Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hRdet,
      Matrix.toEuclideanCLM_apply]
  have hmeas1 : Measurable (fun w : EuclideanSpace ℝ ι ↦
      μ + Matrix.toEuclideanCLM (𝕜 := ℝ) R w) := by fun_prop
  rw [hcomp, ← Measure.map_map hmeas1 U.continuous.measurable, hsymm]
  exact map_affine_expPowerMeasure_zero_one hq hS μ

/-- Generative radial–spherical law for any matrix factor `L` satisfying `L * Lᵀ = Sigma`:
pushing `(gammaMeasure (d / q) (1 / 2)).prod uniformSphereMeasure` forward along
`(s, u) ↦ μ + √(s ^ (2 / q)) • L u` yields `expPowerMeasure μ Sigma q`. -/
theorem expPower_generative_law_of_mul_transpose [Nonempty ι] {q : ℝ} {Sigma L : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) (μ : EuclideanSpace ℝ ι) :
    ((gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))).map
        (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
          μ + √(p.1 ^ (2 / q)) • L.toEuclideanLin (p.2 : EuclideanSpace ℝ ι)) =
      expPowerMeasure μ Sigma q := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by simpa using congrArg (fun v ↦ v i₀) h⟩⟩
  let e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1 :=
    ⟨EuclideanSpace.single i₀ (1 : ℝ), by simp [PiLp.norm_single]⟩
  let f : ℝ × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 → EuclideanSpace ℝ ι := fun p ↦
    μ + √(p.1 ^ (2 / q)) • L.toEuclideanLin (p.2 : EuclideanSpace ℝ ι)
  have hf_meas : Measurable f := by
    have : Continuous L.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hprod : (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) =
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q).map
        (fun z ↦ (‖z‖ ^ q, TauCeti.sphereDirection e z)) := by
    rw [← Measure.prod_swap, ← map_sphereDirection_prod_norm_rpow_expPowerMeasure hq e,
      Measure.map_map measurable_swap
        ((TauCeti.measurable_sphereDirection e).prodMk (by fun_prop))]
    rfl
  rw [hprod, Measure.map_map hf_meas
    ((by fun_prop : Measurable fun z : EuclideanSpace ℝ ι ↦ ‖z‖ ^ q).prodMk
      (TauCeti.measurable_sphereDirection e))]
  have hcomp : f ∘ (fun z : EuclideanSpace ℝ ι ↦ (‖z‖ ^ q, TauCeti.sphereDirection e z)) =
      fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z := by
    funext z; simp only [Function.comp_apply, f]
    have hsqrt : √((‖z‖ ^ q) ^ (2 / q)) = ‖z‖ := by
      rw [← Real.rpow_mul (norm_nonneg z), mul_div_cancel₀ (2 : ℝ) hq.ne', Real.rpow_two,
        Real.sqrt_sq (norm_nonneg z)]
    rw [hsqrt, ← LinearMap.map_smul, TauCeti.norm_smul_sphereDirection e z]
  rw [hcomp, map_affine_expPowerMeasure_zero_one_of_mul_transpose hq hS hL μ]

private lemma hasLaw_inv_mul_transpose_expPowerMeasure {q : ℝ} {Sigma L : Matrix ι ι ℝ}
    (hq : 0 < q) (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma) (μ : EuclideanSpace ℝ ι) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ L⁻¹.toEuclideanLin (x - μ))
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q)
      (expPowerMeasure μ Sigma q) := by
  have hLdet : L.det ≠ 0 := det_ne_zero_of_mul_transpose hS hL
  have hLunit : IsUnit L.det := isUnit_iff_ne_zero.mpr hLdet
  have hLinv_det : L⁻¹.det ≠ 0 := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']; exact inv_ne_zero hLdet
  have hmeas_inv : Measurable (fun x : EuclideanSpace ℝ ι ↦ L⁻¹.toEuclideanLin (x - μ)) := by
    have : Continuous L⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _; fun_prop
  have hmeas_fwd : Measurable (fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z) := by
    have : Continuous L.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _; fun_prop
  refine ⟨hmeas_inv.aemeasurable, ?_⟩
  rw [← map_affine_expPowerMeasure_zero_one_of_mul_transpose hq hS hL μ,
    Measure.map_map hmeas_inv hmeas_fwd]
  have hcomp : (fun x : EuclideanSpace ℝ ι ↦ L⁻¹.toEuclideanLin (x - μ)) ∘
      (fun z : EuclideanSpace ℝ ι ↦ μ + L.toEuclideanLin z) = id := by
    funext z
    simp only [Function.comp_apply, add_sub_cancel_left, id_eq, ← Matrix.toEuclideanCLM_apply]
    have hinv2 : (L⁻¹)⁻¹ = L := Matrix.nonsing_inv_nonsing_inv L hLunit
    have happ := Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply hLinv_det z
    rwa [hinv2] at happ
  rw [hcomp, Measure.map_id]

/-- Mahalanobis radius and directional decomposition under `expPowerMeasure μ Sigma q` for any
factorization `L * Lᵀ = Sigma`: `r(x) ^ (q / 2)` has law `gammaMeasure (d / q) (1 / 2)`,
`u_L(x) = sphereDirection e (L⁻¹ (x - μ))` is uniform on the unit sphere, `√(r(x))` and `u_L(x)`
are independent, and `x = μ + √(r(x)) • L (u_L(x))` holds pointwise. -/
theorem expPower_mahalanobis_direction_decomp_of_mul_transpose [Nonempty ι] {q : ℝ}
    {Sigma L : Matrix ι ι ℝ} (hq : 0 < q) (hS : Sigma.PosDef) (hL : L * Lᵀ = Sigma)
    (μ : EuclideanSpace ℝ ι) (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2))
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2))
        (expPowerMeasure μ Sigma q) ∧
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
        (expPowerMeasure μ Sigma q) ∧
      IndepFun (fun x : EuclideanSpace ℝ ι ↦ √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫)
        (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)))
        (expPowerMeasure μ Sigma q) ∧
      ∀ x : EuclideanSpace ℝ ι,
        x = μ + √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ •
          L.toEuclideanLin (TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)) :
            EuclideanSpace ℝ ι) := by
  obtain ⟨i₀⟩ := ‹Nonempty ι›
  have : Nontrivial (EuclideanSpace ℝ ι) :=
    ⟨⟨EuclideanSpace.single i₀ (1 : ℝ), 0, fun h ↦ by simpa using congrArg (fun v ↦ v i₀) h⟩⟩
  have hprobP := isProbabilityMeasure_expPowerMeasure hq hS μ
  have hprobG := isProbabilityMeasure_gammaMeasure
    (a := (Fintype.card ι : ℝ) / q) (r := 1 / 2)
    (div_pos (Nat.cast_pos.mpr Fintype.card_pos) hq) one_half_pos
  have hstd := hasLaw_inv_mul_transpose_expPowerMeasure hq hS hL μ
  have hpolar0 : HasLaw (fun z : EuclideanSpace ℝ ι ↦ (TauCeti.sphereDirection e z, ‖z‖ ^ q))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)))
      (expPowerMeasure (0 : EuclideanSpace ℝ ι) (1 : Matrix ι ι ℝ) q) :=
    ⟨((TauCeti.measurable_sphereDirection e).prodMk (by fun_prop)).aemeasurable,
      map_sphereDirection_prod_norm_rpow_expPowerMeasure hq e⟩
  have hjoint : HasLaw
      (fun x : EuclideanSpace ℝ ι ↦
        (TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)),
          ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2)))
      ((TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)).prod
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)))
      (expPowerMeasure μ Sigma q) := by
    refine (hpolar0.fun_comp hstd).congr (.of_forall fun x ↦ ?_); dsimp only
    rw [← norm_inv_toEuclideanLin_sq_of_mul_transpose hS hL (x - μ),
      Real.sq_rpow_div_two (norm_nonneg _) q]
  have hlaw_u :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
        (expPowerMeasure μ Sigma q) := measurePreserving_fst.hasLaw.fun_comp hjoint
  have hlaw_r :
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2))
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2))
        (expPowerMeasure μ Sigma q) := measurePreserving_snd.hasLaw.fun_comp hjoint
  have hind_rpow :
      IndepFun (fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2))
        (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)))
        (expPowerMeasure μ Sigma q) :=
    ((indepFun_iff_hasLaw_prodMk_prod hlaw_u hlaw_r).2 hjoint).symm
  have hind_sqrt :
      IndepFun (fun x : EuclideanSpace ℝ ι ↦ √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫)
        (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (x - μ)))
        (expPowerMeasure μ Sigma q) := by
    have hcomp : (fun x : EuclideanSpace ℝ ι ↦ √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫) =
        (fun s : ℝ ↦ s ^ (1 / q)) ∘
          fun x : EuclideanSpace ℝ ι ↦ ⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ ^ (q / 2) := by
      funext x; simp only [Function.comp_apply]
      rw [← norm_inv_toEuclideanLin_sq_of_mul_transpose hS hL (x - μ),
        Real.sq_rpow_div_two (norm_nonneg _) q, one_div,
        Real.rpow_rpow_inv (norm_nonneg _) hq.ne', Real.sqrt_sq (norm_nonneg _)]
    rw [hcomp]; exact hind_rpow.comp (by fun_prop) measurable_id
  refine ⟨hlaw_r, hlaw_u, hind_sqrt, fun x ↦ ?_⟩
  rw [← norm_inv_toEuclideanLin_sq_of_mul_transpose hS hL (x - μ), Real.sqrt_sq (norm_nonneg _),
    ← LinearMap.map_smul, TauCeti.norm_smul_sphereDirection e, ← Matrix.toEuclideanCLM_apply,
    ← Matrix.toEuclideanCLM_apply,
    Matrix.toEuclideanCLM_apply_toEuclideanCLM_nonsing_inv_apply
      (det_ne_zero_of_mul_transpose hS hL), add_sub_cancel]

/-- Isotropic specialization of the exponential power moments and stochastic radial–spherical
decomposition with `Sigma = (σ ^ 2) • 1` and `L = σ • 1` (`0 < σ`, `0 < q`). -/
theorem isoExpPower_prop_epd [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) :
    ∫ x, x ∂(isoExpPowerMeasure μ σ q) = μ ∧
      TauCeti.covMatrix (isoExpPowerMeasure μ σ q) =
        (expPowerVarScale (Fintype.card ι) q * σ ^ 2) • (1 : Matrix ι ι ℝ) ∧
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2))
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2))
        (isoExpPowerMeasure μ σ q) ∧
      HasLaw (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (σ⁻¹ • (x - μ)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))
        (isoExpPowerMeasure μ σ q) ∧
      IndepFun (fun x : EuclideanSpace ℝ ι ↦ √(‖x - μ‖ ^ 2 / σ ^ 2))
        (fun x : EuclideanSpace ℝ ι ↦ TauCeti.sphereDirection e (σ⁻¹ • (x - μ)))
        (isoExpPowerMeasure μ σ q) ∧
      ∀ x : EuclideanSpace ℝ ι,
        x = μ + √(‖x - μ‖ ^ 2 / σ ^ 2) •
          ((σ • (1 : Matrix ι ι ℝ)).toEuclideanLin
            (TauCeti.sphereDirection e (σ⁻¹ • (x - μ)) : EuclideanSpace ℝ ι)) := by
  have hS : ((σ ^ 2) • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hL : (σ • (1 : Matrix ι ι ℝ)) * (σ • (1 : Matrix ι ι ℝ))ᵀ =
      (σ ^ 2) • (1 : Matrix ι ι ℝ) := by
    rw [Matrix.transpose_smul, Matrix.transpose_one, smul_mul_smul_comm, Matrix.mul_one, sq]
  have hmc := isoExpPower_mean_and_cov hq hσ μ
  have hdec := expPower_mahalanobis_direction_decomp_of_mul_transpose hq hS hL μ e
  have hSinv : ((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹ = (σ ^ 2)⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ (pow_ne_zero 2 hσ.ne'), one_smul]
  have hLinv : (σ • (1 : Matrix ι ι ℝ))⁻¹ = σ⁻¹ • (1 : Matrix ι ι ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, Matrix.mul_one, mul_inv_cancel₀ hσ.ne', one_smul]
  have hquad : ∀ x : EuclideanSpace ℝ ι,
      ⟪x - μ, (((σ ^ 2) • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (x - μ)⟫ =
        ‖x - μ‖ ^ 2 / σ ^ 2 := fun x ↦ by
    rw [hSinv, ← Matrix.toEuclideanCLM_apply, map_smul, map_one, smul_apply, one_apply_eq_self,
      real_inner_smul_right, real_inner_self_eq_norm_sq, div_eq_inv_mul]
  have hdir : ∀ x : EuclideanSpace ℝ ι,
      ((σ • (1 : Matrix ι ι ℝ))⁻¹).toEuclideanLin (x - μ) = σ⁻¹ • (x - μ) := fun x ↦ by
    rw [hLinv, ← Matrix.toEuclideanCLM_apply, map_smul, map_one, smul_apply, one_apply_eq_self]
  rw [isoExpPowerMeasure_def] at hmc ⊢; simp_rw [hquad, hdir] at hdec
  exact ⟨hmc.1, hmc.2.1, hdec.1, hdec.2.1, hdec.2.2.1, hdec.2.2.2⟩

/-- Random-variable form of Proposition 2.1 (`prop:epd_prop`) for any `X : Ω → EuclideanSpace ℝ ι`
with law `isoExpPowerMeasure μ σ q` and any factorization `L * Lᵀ = (σ ^ 2) • 1`. -/
theorem isoExpPower_prop_epd_of_mul_transpose {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Nonempty ι] {q σ : ℝ} (hq : 0 < q) (hσ : 0 < σ)
    (μ : EuclideanSpace ℝ ι) {L : Matrix ι ι ℝ} (hL : L * Lᵀ = (σ ^ 2) • (1 : Matrix ι ι ℝ))
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) {X : Ω → EuclideanSpace ℝ ι}
    (hX : HasLaw X (isoExpPowerMeasure μ σ q) P) :
    let Sigma : Matrix ι ι ℝ := (σ ^ 2) • (1 : Matrix ι ι ℝ)
    ∫ ω, X ω ∂P = μ ∧
      TauCeti.covMatrix (P.map X) =
        (expPowerVarScale (Fintype.card ι) q * σ ^ 2) • (1 : Matrix ι ι ℝ) ∧
      HasLaw (fun ω ↦ ⟪X ω - μ, Sigma⁻¹.toEuclideanLin (X ω - μ)⟫ ^ (q / 2))
        (gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)) P ∧
      HasLaw (fun ω ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (X ω - μ)))
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) P ∧
      IndepFun (fun ω ↦ √⟪X ω - μ, Sigma⁻¹.toEuclideanLin (X ω - μ)⟫)
        (fun ω ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (X ω - μ))) P ∧
      P.map X =
        ((gammaMeasure ((Fintype.card ι : ℝ) / q) (1 / 2)).prod
            (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))).map
          (fun p : ℝ × Metric.sphere (0 : EuclideanSpace ℝ ι) 1 ↦
            μ + √(p.1 ^ (2 / q)) • L.toEuclideanLin (p.2 : EuclideanSpace ℝ ι)) ∧
      ∀ ω, X ω = μ + √⟪X ω - μ, Sigma⁻¹.toEuclideanLin (X ω - μ)⟫ •
        L.toEuclideanLin (TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (X ω - μ)) :
          EuclideanSpace ℝ ι) := by
  intro Sigma
  have hS : Sigma.PosDef := Matrix.PosDef.one.smul (sq_pos_of_pos hσ)
  have hX' : HasLaw X (expPowerMeasure μ Sigma q) P := by
    rw [isoExpPowerMeasure_def] at hX; exact hX
  have hmc := expPower_mean_and_cov hq hS μ
  have hdec := expPower_mahalanobis_direction_decomp_of_mul_transpose hq hS hL μ e
  have hprobS := isProbabilityMeasure_expPowerMeasure hq hS μ
  have hr_meas : Measurable fun x : EuclideanSpace ℝ ι ↦
      √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫ := by
    have : Continuous Sigma⁻¹.toEuclideanLin := LinearMap.continuous_of_finiteDimensional _
    fun_prop
  have hlaw_r : HasLaw (fun ω ↦ √⟪X ω - μ, Sigma⁻¹.toEuclideanLin (X ω - μ)⟫)
      ((expPowerMeasure μ Sigma q).map
        (fun x : EuclideanSpace ℝ ι ↦ √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫)) P :=
    (hasLaw_map hr_meas.aemeasurable).fun_comp hX'
  have hlaw_u : HasLaw (fun ω ↦ TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (X ω - μ)))
      (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι)) P :=
    hdec.2.1.fun_comp hX'
  have hjoint : HasLaw
      (fun ω ↦ (√⟪X ω - μ, Sigma⁻¹.toEuclideanLin (X ω - μ)⟫,
        TauCeti.sphereDirection e (L⁻¹.toEuclideanLin (X ω - μ))))
      (((expPowerMeasure μ Sigma q).map
        (fun x : EuclideanSpace ℝ ι ↦ √⟪x - μ, Sigma⁻¹.toEuclideanLin (x - μ)⟫)).prod
        (TauCeti.Probability.uniformSphereMeasure (EuclideanSpace ℝ ι))) P :=
    ((indepFun_iff_hasLaw_prodMk_prod (hasLaw_map hr_meas.aemeasurable) hdec.2.1).1
      hdec.2.2.1).fun_comp hX'
  refine ⟨hX'.integral_eq.trans hmc.1, ?_, hdec.1.fun_comp hX', hlaw_u,
    (indepFun_iff_hasLaw_prodMk_prod hlaw_r hlaw_u).2 hjoint,
    hX'.map_eq.trans (expPower_generative_law_of_mul_transpose hq hS hL μ).symm,
    fun ω ↦ hdec.2.2.2 (X ω)⟩
  rw [hX'.map_eq, hmc.2, smul_smul]

end ExponentialPower

/-! ### Fisher–Rao Metric of Isotropic Exponential Power Laws (Lemma A.1) -/

section FisherRaoMetric

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Fisher–Rao metric and hyperbolic distance specialization for `isoExpPowerMeasure μ σ q`:
Lebesgue density formula, directional Fisher information inner product, negative expected scale
Hessian, and `q = 2` Gaussian constants and closed-form Fisher–Rao distance. -/
theorem isoExpPower_fisherRao_metric [Nonempty ι] (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1)
    (μ : EuclideanSpace ℝ ι) {σ q : ℝ} (hσ : 0 < σ) (hq : 0 < q)
    (hqd : 0 < ((Fintype.card ι : ℝ) - 2) / q + 2) :
    isoExpPowerMeasure μ σ q =
        (volume.withDensity fun x ↦
          ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * σ ^ (-(Fintype.card ι : ℝ)) *
            Real.exp (- (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2) / 2))) ∧
      (∀ u v : EuclideanSpace ℝ ι × ℝ,
        ∫ x, (⟪u.1, expPowerScoreLoc e μ σ q x⟫ +
              u.2 * expPowerScoreScale (Fintype.card ι) μ σ q x) *
            (⟪v.1, expPowerScoreLoc e μ σ q x⟫ +
              v.2 * expPowerScoreScale (Fintype.card ι) μ σ q x)
            ∂(isoExpPowerMeasure μ σ q) =
          (expPowerFisherLocConst (Fintype.card ι) q * ⟪u.1, v.1⟫ +
            expPowerFisherScaleConst (Fintype.card ι) q * (u.2 * v.2)) / σ ^ 2) ∧
      (- ∫ x, ((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖x - μ‖ / σ) ^ q) / σ ^ 2
          ∂(isoExpPowerMeasure μ σ q) =
        expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2) ∧
      (expPowerFisherLocConst (Fintype.card ι) 2 = 1 ∧
        expPowerFisherScaleConst (Fintype.card ι) 2 = 2 * (Fintype.card ι : ℝ)) ∧
      (∀ μ₀ μ₁ : EuclideanSpace ℝ ι, ∀ σ₀ σ₁ : ℝ,
        expPowerFisherRaoDist (Fintype.card ι) 2 μ₀ σ₀ μ₁ σ₁ =
          √(2 * (Fintype.card ι : ℝ)) *
            Real.arcosh (1 + (‖μ₁ - μ₀‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * |σ₁ - σ₀| ^ 2) /
              (4 * (Fintype.card ι : ℝ) * σ₀ * σ₁))) := by
  refine ⟨isoExpPowerMeasure_withDensity_eq hσ hq μ, ?_, ?_, ?_, ?_⟩
  · intro u v
    rw [isoExpPowerMeasure_def,
      integral_directionalScore_mul_eq_expPowerFisherInner e μ hσ hq hqd,
      expPowerFisherInner_def]
  · rw [isoExpPowerMeasure_def]; exact neg_integral_hessScale_isoExpPower μ hσ hq
  · exact ⟨expPowerFisherLocConst_two Fintype.card_pos,
      expPowerFisherScaleConst_two (Fintype.card ι)⟩
  · intro μ₀ μ₁ σ₀ σ₁; exact expPowerFisherRaoDist_two Fintype.card_pos μ₀ σ₀ μ₁ σ₁

/-- In dimension `2 ≤ Fintype.card ι`, the Fisher–Rao metric and hyperbolic distance identities of
`isoExpPower_fisherRao_metric` hold for every shape `0 < q` without further restriction on `q`. -/
theorem isoExpPower_fisherRao_metric_of_two_le (hd : 2 ≤ Fintype.card ι)
    (e : Metric.sphere (0 : EuclideanSpace ℝ ι) 1) (μ : EuclideanSpace ℝ ι) {σ q : ℝ}
    (hσ : 0 < σ) (hq : 0 < q) :
    isoExpPowerMeasure μ σ q =
        (volume.withDensity fun x ↦
          ENNReal.ofReal (expPowerNormConst (Fintype.card ι) q * σ ^ (-(Fintype.card ι : ℝ)) *
            Real.exp (- (‖x - μ‖ ^ 2 / σ ^ 2) ^ (q / 2) / 2))) ∧
      (∀ u v : EuclideanSpace ℝ ι × ℝ,
        ∫ x, (⟪u.1, expPowerScoreLoc e μ σ q x⟫ +
              u.2 * expPowerScoreScale (Fintype.card ι) μ σ q x) *
            (⟪v.1, expPowerScoreLoc e μ σ q x⟫ +
              v.2 * expPowerScoreScale (Fintype.card ι) μ σ q x)
            ∂(isoExpPowerMeasure μ σ q) =
          (expPowerFisherLocConst (Fintype.card ι) q * ⟪u.1, v.1⟫ +
            expPowerFisherScaleConst (Fintype.card ι) q * (u.2 * v.2)) / σ ^ 2) ∧
      (- ∫ x, ((Fintype.card ι : ℝ) - (q / 2) * (1 + q) * (‖x - μ‖ / σ) ^ q) / σ ^ 2
          ∂(isoExpPowerMeasure μ σ q) =
        expPowerFisherScaleConst (Fintype.card ι) q / σ ^ 2) ∧
      (expPowerFisherLocConst (Fintype.card ι) 2 = 1 ∧
        expPowerFisherScaleConst (Fintype.card ι) 2 = 2 * (Fintype.card ι : ℝ)) ∧
      (∀ μ₀ μ₁ : EuclideanSpace ℝ ι, ∀ σ₀ σ₁ : ℝ,
        expPowerFisherRaoDist (Fintype.card ι) 2 μ₀ σ₀ μ₁ σ₁ =
          √(2 * (Fintype.card ι : ℝ)) *
            Real.arcosh (1 + (‖μ₁ - μ₀‖ ^ 2 + 2 * (Fintype.card ι : ℝ) * |σ₁ - σ₀| ^ 2) /
              (4 * (Fintype.card ι : ℝ) * σ₀ * σ₁))) := by
  have : Nonempty ι := Fintype.card_pos_iff.mp (by omega)
  have hd2 : (0 : ℝ) ≤ (Fintype.card ι : ℝ) - 2 := sub_nonneg.mpr (by exact_mod_cast hd)
  exact isoExpPower_fisherRao_metric e μ hσ hq (by positivity)

end FisherRaoMetric

/-! ### Shared Flow Matching Curves, Vector Fields, and Energy Functionals -/

section FlowMatchingDefs

/-- Velocity field `deriv μ t + (deriv σ t / σ t) • (x - μ t)` generating `(μ t, σ t)`. -/
def locationScaleVectorField {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι :=
  deriv μ t + (deriv σ t / σ t) • (x - μ t)
/-- Unapplied definitional expansion of `locationScaleVectorField`. -/
theorem locationScaleVectorField_def {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) :
    locationScaleVectorField μ σ = fun t x ↦ deriv μ t + (deriv σ t / σ t) • (x - μ t) := by rfl
/-- Pointwise evaluation of `locationScaleVectorField`. -/
@[simp] theorem locationScaleVectorField_apply {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι)
    (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    locationScaleVectorField μ σ t x = deriv μ t + (deriv σ t / σ t) • (x - μ t) := by rfl

/-- Time-indexed affine sample flow `φ_t(x) = μ t + σ t • x`. -/
def affineFlow {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : EuclideanSpace ℝ ι := μ t + σ t • x
/-- Unapplied definitional expansion of `affineFlow`. -/
theorem affineFlow_def {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) :
    affineFlow μ σ = fun t x ↦ μ t + σ t • x := by rfl
/-- Pointwise evaluation of `affineFlow`. -/
@[simp] theorem affineFlow_apply {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ ι) : affineFlow μ σ t x = μ t + σ t • x := by rfl
/-- At each time `t`, `affineFlow μ σ t` coincides with `locationScaleTransform (μ t) (σ t)`. -/
theorem affineFlow_eq_locationScaleTransform {ι : Type*} (μ : ℝ → EuclideanSpace ℝ ι)
    (σ : ℝ → ℝ) (t : ℝ) (x : EuclideanSpace ℝ ι) :
    affineFlow μ σ t x = locationScaleTransform (μ t) (σ t) x := by rfl

/-- Linear location interpolant `(1 - t) • μ₀ + t • μ₁` between `μ₀` and `μ₁`. -/
def otInterpolantLoc {ι : Type*} (μ₀ μ₁ : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  (1 - t) • μ₀ + t • μ₁
/-- Unapplied definitional expansion of `otInterpolantLoc`. -/
theorem otInterpolantLoc_def {ι : Type*} (μ₀ μ₁ : EuclideanSpace ℝ ι) :
    otInterpolantLoc μ₀ μ₁ = fun t ↦ (1 - t) • μ₀ + t • μ₁ := by rfl
/-- Pointwise evaluation of `otInterpolantLoc`. -/
@[simp] theorem otInterpolantLoc_apply {ι : Type*} (μ₀ μ₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    otInterpolantLoc μ₀ μ₁ t = (1 - t) • μ₀ + t • μ₁ := by rfl

/-- Linear scale interpolant `(1 - t) * σ₀ + t * σ₁` between `σ₀` and `σ₁`. -/
def otInterpolantScale (σ₀ σ₁ t : ℝ) : ℝ := (1 - t) * σ₀ + t * σ₁
/-- Unapplied definitional expansion of `otInterpolantScale`. -/
theorem otInterpolantScale_def (σ₀ σ₁ : ℝ) :
    otInterpolantScale σ₀ σ₁ = fun t ↦ (1 - t) * σ₀ + t * σ₁ := by rfl
/-- Pointwise evaluation of `otInterpolantScale`. -/
@[simp] theorem otInterpolantScale_apply (σ₀ σ₁ t : ℝ) :
    otInterpolantScale σ₀ σ₁ t = (1 - t) * σ₀ + t * σ₁ := by rfl

/-- Sinusoidal location schedule `sin(π * t / 2) • x₁` targeting `x₁` at `t = 1`. -/
def sinusoidalLoc {ι : Type*} (x₁ : EuclideanSpace ℝ ι) (t : ℝ) : EuclideanSpace ℝ ι :=
  Real.sin (Real.pi * t / 2) • x₁
/-- Unapplied definitional expansion of `sinusoidalLoc`. -/
theorem sinusoidalLoc_def {ι : Type*} (x₁ : EuclideanSpace ℝ ι) :
    sinusoidalLoc x₁ = fun t ↦ Real.sin (Real.pi * t / 2) • x₁ := by rfl
/-- Pointwise evaluation of `sinusoidalLoc`. -/
@[simp] theorem sinusoidalLoc_apply {ι : Type*} (x₁ : EuclideanSpace ℝ ι) (t : ℝ) :
    sinusoidalLoc x₁ t = Real.sin (Real.pi * t / 2) • x₁ := by rfl

/-- Cosine scale schedule `cos(π * t / 2)`. -/
def sinusoidalScale (t : ℝ) : ℝ := Real.cos (Real.pi * t / 2)
/-- Unapplied definitional expansion of `sinusoidalScale`. -/
theorem sinusoidalScale_def : sinusoidalScale = fun t ↦ Real.cos (Real.pi * t / 2) := by rfl
/-- Pointwise evaluation of `sinusoidalScale`. -/
@[simp] theorem sinusoidalScale_apply (t : ℝ) :
    sinusoidalScale t = Real.cos (Real.pi * t / 2) := by rfl

/-- Kinetic Euclidean flow energy `∫ t in Icc 0 1, ∫ x, ‖v t x‖ ^ 2 ∂(P t)`. -/
def euclideanFlowEnergy {ι : Type*} [Fintype ι] (P : ℝ → Measure (EuclideanSpace ℝ ι))
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(P t)
/-- Unapplied definitional expansion of `euclideanFlowEnergy`. -/
theorem euclideanFlowEnergy_def {ι : Type*} [Fintype ι] :
    euclideanFlowEnergy (ι := ι) =
      fun P v ↦ ∫ t in Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(P t) := by rfl
/-- Evaluation of `euclideanFlowEnergy`. -/
@[simp] theorem euclideanFlowEnergy_apply {ι : Type*} [Fintype ι]
    (P : ℝ → Measure (EuclideanSpace ℝ ι))
    (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι) :
    euclideanFlowEnergy P v = ∫ t in Icc (0 : ℝ) 1, ∫ x, ‖v t x‖ ^ 2 ∂(P t) := by rfl

/-- Fubini equivalence for `euclideanFlowEnergy` when `P t` has nonnegative density `p t`. -/
theorem euclideanFlowEnergy_withDensity_eq {ι : Type*} [Fintype ι]
    (P : ℝ → Measure (EuclideanSpace ℝ ι))
    (p : ℝ → EuclideanSpace ℝ ι → ℝ) (v : ℝ → EuclideanSpace ℝ ι → EuclideanSpace ℝ ι)
    (hP : ∀ t ∈ Icc (0 : ℝ) 1, P t = volume.withDensity fun x ↦ ENNReal.ofReal (p t x))
    (hp_meas : ∀ t ∈ Icc (0 : ℝ) 1, AEMeasurable (p t) volume)
    (hp_nonneg : ∀ t ∈ Icc (0 : ℝ) 1, ∀ x, 0 ≤ p t x)
    (hint : Integrable (fun q : ℝ × EuclideanSpace ℝ ι ↦ p q.1 q.2 * ‖v q.1 q.2‖ ^ 2)
      ((volume.restrict (Icc (0 : ℝ) 1)).prod volume)) :
    euclideanFlowEnergy P v = ∫ x, ∫ t in Icc (0 : ℝ) 1, p t x * ‖v t x‖ ^ 2 := by
  rw [euclideanFlowEnergy_apply]
  have hcongr : EqOn (fun t ↦ ∫ x, ‖v t x‖ ^ 2 ∂(P t))
      (fun t ↦ ∫ x, p t x * ‖v t x‖ ^ 2) (Icc (0 : ℝ) 1) := by
    intro t ht; dsimp only
    rw [hP t ht, TauCeti.Probability.integral_withDensity_ofReal (hp_meas t ht)
      (ae_of_all _ (hp_nonneg t ht))]
    simp only [smul_eq_mul]
  rw [setIntegral_congr_fun measurableSet_Icc hcongr]
  exact integral_integral_swap hint

/-- Variational Fisher–Rao energy functional along `(μ, σ)`. -/
def fisherRaoFlowEnergy {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) : ℝ :=
  ∫ t in Icc (0 : ℝ) 1, expPowerFisherNormSq d q (σ t) (deriv μ t, deriv σ t)
/-- Unapplied definitional expansion of `fisherRaoFlowEnergy`. -/
theorem fisherRaoFlowEnergy_def {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ) :
    fisherRaoFlowEnergy (ι := ι) d q =
      fun μ σ ↦ ∫ t in Icc (0 : ℝ) 1, expPowerFisherNormSq d q (σ t) (deriv μ t, deriv σ t) := by
  rfl
/-- Evaluation of `fisherRaoFlowEnergy`. -/
@[simp] theorem fisherRaoFlowEnergy_apply {ι : Type*} [Fintype ι] (d : ℕ) (q : ℝ)
    (μ : ℝ → EuclideanSpace ℝ ι) (σ : ℝ → ℝ) :
    fisherRaoFlowEnergy d q μ σ =
      ∫ t in Icc (0 : ℝ) 1, expPowerFisherNormSq d q (σ t) (deriv μ t, deriv σ t) := by rfl

/-- Dimension-and-shape comparison constant
`κ_{q,d} = max (1 / c_μ(d, q)) (s_{q,d} * d / c_σ(d, q))`. -/
def fisherScaleKappa (d : ℕ) (q : ℝ) : ℝ :=
  max (1 / expPowerFisherLocConst d q)
    (expPowerVarScale d q * (d : ℝ) / expPowerFisherScaleConst d q)
/-- Unapplied definitional expansion of `fisherScaleKappa`. -/
theorem fisherScaleKappa_def :
    fisherScaleKappa = fun d q ↦
      max (1 / expPowerFisherLocConst d q)
        (expPowerVarScale d q * (d : ℝ) / expPowerFisherScaleConst d q) := by rfl
/-- Evaluation of `fisherScaleKappa`. -/
@[simp] theorem fisherScaleKappa_apply (d : ℕ) (q : ℝ) :
    fisherScaleKappa d q =
      max (1 / expPowerFisherLocConst d q)
        (expPowerVarScale d q * (d : ℝ) / expPowerFisherScaleConst d q) := by rfl

/-- Strict positivity of `fisherScaleKappa d q` whenever `0 < expPowerFisherLocConst d q`. -/
theorem fisherScaleKappa_pos {d : ℕ} {q : ℝ} (hμc : 0 < expPowerFisherLocConst d q) :
    0 < fisherScaleKappa d q := by
  rw [fisherScaleKappa_apply]; exact lt_max_of_lt_left (one_div_pos.mpr hμc)

/-- At Gaussian shape `q = 2` and positive dimension `0 < d`, `fisherScaleKappa d 2 = 1`. -/
theorem fisherScaleKappa_two {d : ℕ} (hd : 0 < d) : fisherScaleKappa d 2 = 1 := by
  have hd0 : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hd.ne'
  rw [fisherScaleKappa_apply, expPowerFisherLocConst_two hd, expPowerVarScale_two hd,
    expPowerFisherScaleConst_two]
  have hdiv : 1 * (d : ℝ) / (2 * (d : ℝ)) = 1 / 2 := by field_simp
  rw [hdiv, div_one]; exact max_eq_left (by norm_num)

/-- Pointwise comparison between the instantaneous Euclidean velocity moment and the Fisher–Rao
norm squared for `0 < c_μ`, `0 < c_σ`, and `σ ≠ 0`. -/
theorem norm_sq_add_varScale_le_fisherScaleKappa_mul_fisherNormSq {ι : Type*} [Fintype ι]
    {d : ℕ} {q σ : ℝ} (hμc : 0 < expPowerFisherLocConst d q)
    (hσc : 0 < expPowerFisherScaleConst d q) (hσ : σ ≠ 0) (vμ : EuclideanSpace ℝ ι) (vσ : ℝ) :
    ‖vμ‖ ^ 2 + expPowerVarScale d q * (d : ℝ) * vσ ^ 2 ≤
      σ ^ 2 * fisherScaleKappa d q * expPowerFisherNormSq d q σ (vμ, vσ) := by
  have h1 : 1 ≤ fisherScaleKappa d q * expPowerFisherLocConst d q := by
    have hle : 1 / expPowerFisherLocConst d q ≤ fisherScaleKappa d q := by
      rw [fisherScaleKappa_apply]; exact le_max_left _ _
    rwa [div_le_iff₀ hμc] at hle
  have h2 : expPowerVarScale d q * (d : ℝ) ≤
      fisherScaleKappa d q * expPowerFisherScaleConst d q := by
    have hle : expPowerVarScale d q * (d : ℝ) / expPowerFisherScaleConst d q ≤
        fisherScaleKappa d q := by
      rw [fisherScaleKappa_apply]; exact le_max_right _ _
    rwa [div_le_iff₀ hσc] at hle
  have hσ2 : σ ^ 2 ≠ 0 := pow_ne_zero 2 hσ
  rw [expPowerFisherNormSq_def]
  have hrhs : σ ^ 2 * fisherScaleKappa d q *
      ((expPowerFisherLocConst d q * ‖vμ‖ ^ 2 + expPowerFisherScaleConst d q * vσ ^ 2) / σ ^ 2) =
      fisherScaleKappa d q * expPowerFisherLocConst d q * ‖vμ‖ ^ 2 +
        fisherScaleKappa d q * expPowerFisherScaleConst d q * vσ ^ 2 := by field_simp [hσ2]
  rw [hrhs]; nlinarith [sq_nonneg ‖vμ‖, sq_nonneg vσ]

end FlowMatchingDefs

end Papers.arxiv_2609_34613

end

end
