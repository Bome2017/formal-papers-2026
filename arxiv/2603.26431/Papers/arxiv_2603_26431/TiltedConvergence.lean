module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Luc de Montella, Sebastian Sager,
   "Adjoint-Compatible Surrogates of the Expected Information Gain for Optimal Experimental
   Design", arXiv:2603.26431 (arXiv:2603.26431v3), https://arxiv.org/abs/2603.26431. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import PaperLib.MeasureTheory.OptimalTransport.MomentConvergence
public import Mathlib.MeasureTheory.Measure.Tilted
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Space
public import TauCeti.Probability.Distributions.Gaussian.Density
public import TauCeti.Probability.Distributions.Gaussian.QuadraticForm

import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.MeasureTheory.Constructions.HaarToSphere
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Mathlib.Topology.MetricSpace.Pseudo.Basic
import Mathlib.Topology.UniformSpace.LocallyUniformConvergence
import Mathlib.Topology.UniformSpace.UniformApproximation
import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Quadratic Gaussian Tilting and Weak Convergence under $W_2$

This module formalizes the quadratic Gaussian tilting surrogate distribution and Appendix
Lemma 2 of de Montella and Sager (`arXiv:2603.26431v3`, Section 3.2 and Appendix A), under
standard Lean axioms.

## Main declarations

1. **Quadratic Gaussian tilting and exact Gaussian closure**:
   - `Papers.«arxiv-2603.26431».quadTiltExponent`,
     `Papers.«arxiv-2603.26431».gaussianTiltFactor`,
     `Papers.«arxiv-2603.26431».tiltPartitionZ`,
     `Papers.«arxiv-2603.26431».tiltedMeasure`
   - `Papers.«arxiv-2603.26431».tiltPartitionZ_multivariateGaussian_eq`
   - `Papers.«arxiv-2603.26431».tiltedMeasure_multivariateGaussian_eq`
2. **Convergence of expectations under tilted $W_2$-convergent priors**:
   - `Papers.«arxiv-2603.26431».tendsto_tiltPartitionZ_of_tendsto_wassersteinEDist`
   - `Papers.«arxiv-2603.26431».tendsto_integral_tiltedMeasure_of_tendsto_wassersteinEDist`
   - `Papers.«arxiv-2603.26431».tendsto_integral_tiltedMeasure_multivariateGaussian`
   - `Papers.«arxiv-2603.26431».exists_integral_norm_sq_tiltedMeasure_le`

## Source correspondence

- `sections/eig_approximations.tex` (Gaussian tilting factor, partition function, tilted
  surrogate measure, and exact Gaussian precision update).
- `sections/appendix.tex` (convergence of tilted expectations under $W_2$).
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Real Filter Set Topology
open scoped ENNReal NNReal RealInnerProductSpace MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2603_26431

/-! ### 1. Quadratic Gaussian Information Factor, Partition Function, and Tilted Measure -/

section TiltedMeasure

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Quadratic exponent `-(2⁻¹) * ⟪θ - θ_ref, F (θ - θ_ref)⟫` of the Gaussian tilting factor. -/
def quadTiltExponent (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  -(2⁻¹ : ℝ) * ⟪θ - θ_ref, F.toEuclideanLin (θ - θ_ref)⟫

/-- Definitional equation for `quadTiltExponent`. -/
theorem quadTiltExponent_def (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) :
    quadTiltExponent θ_ref F θ = -(2⁻¹ : ℝ) * ⟪θ - θ_ref, F.toEuclideanLin (θ - θ_ref)⟫ := by
  rfl

/-- Unnormalized Gaussian information factor `φ(θ) = exp (-(1/2) ⟨θ - θ_ref, F (θ - θ_ref)⟩)`. -/
def gaussianTiltFactor (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : ℝ :=
  Real.exp (quadTiltExponent θ_ref F θ)

/-- Definitional equation for `gaussianTiltFactor`. -/
theorem gaussianTiltFactor_def (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) :
    gaussianTiltFactor θ_ref F θ = Real.exp (quadTiltExponent θ_ref F θ) := by
  rfl

/-- Partition function `Z = ∫ φ(θ) dp₀(θ)` normalizing the Gaussian-tilted surrogate. -/
def tiltPartitionZ (p₀ : Measure (EuclideanSpace ℝ ι)) (θ_ref : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) : ℝ :=
  ∫ θ, gaussianTiltFactor θ_ref F θ ∂p₀

/-- Definitional equation for `tiltPartitionZ`. -/
theorem tiltPartitionZ_def (p₀ : Measure (EuclideanSpace ℝ ι)) (θ_ref : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) :
    tiltPartitionZ p₀ θ_ref F = ∫ θ, gaussianTiltFactor θ_ref F θ ∂p₀ := by
  rfl

/-- Surrogate posterior obtained by exponentially tilting `p₀` by the quadratic information
factor centered at `θ_ref` with precision increment `F`. -/
def tiltedMeasure (p₀ : Measure (EuclideanSpace ℝ ι)) (θ_ref : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) : Measure (EuclideanSpace ℝ ι) :=
  p₀.tilted (quadTiltExponent θ_ref F)

/-- Definitional equation for `tiltedMeasure`. -/
theorem tiltedMeasure_def (p₀ : Measure (EuclideanSpace ℝ ι)) (θ_ref : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) :
    tiltedMeasure p₀ θ_ref F = p₀.tilted (quadTiltExponent θ_ref F) := by
  rfl

/-- Unfolding of `tiltedMeasure` as a `withDensity` measure in terms of `gaussianTiltFactor` and
`tiltPartitionZ`. -/
theorem tiltedMeasure_eq_withDensity (p₀ : Measure (EuclideanSpace ℝ ι))
    (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    tiltedMeasure p₀ θ_ref F =
      p₀.withDensity (fun θ ↦
        ENNReal.ofReal (gaussianTiltFactor θ_ref F θ / tiltPartitionZ p₀ θ_ref F)) := by
  rfl

@[fun_prop]
theorem continuous_quadTiltExponent (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    Continuous (quadTiltExponent θ_ref F) := by
  unfold quadTiltExponent
  refine continuous_const.mul ((continuous_id.sub continuous_const).inner ?_)
  exact F.toEuclideanLin.continuous_of_finiteDimensional.comp (continuous_id.sub continuous_const)

@[fun_prop]
theorem measurable_quadTiltExponent (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    Measurable (quadTiltExponent θ_ref F) :=
  (continuous_quadTiltExponent θ_ref F).measurable

@[fun_prop]
theorem continuous_gaussianTiltFactor (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    Continuous (gaussianTiltFactor θ_ref F) :=
  Real.continuous_exp.comp (continuous_quadTiltExponent θ_ref F)

@[fun_prop]
theorem measurable_gaussianTiltFactor (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    Measurable (gaussianTiltFactor θ_ref F) :=
  (continuous_gaussianTiltFactor θ_ref F).measurable

theorem inner_toEuclideanLin_nonneg_of_posSemidef {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    (v : EuclideanSpace ℝ ι) : 0 ≤ ⟪v, F.toEuclideanLin v⟫ := by
  simpa [EuclideanSpace.inner_eq_star_dotProduct, Matrix.ofLp_toLpLin, Matrix.toLin'_apply,
    dotProduct_comm] using hF.dotProduct_mulVec_nonneg v.ofLp

theorem quadTiltExponent_nonpos (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) (θ : EuclideanSpace ℝ ι) :
    quadTiltExponent θ_ref F θ ≤ 0 := by
  rw [quadTiltExponent_def]
  have h0 := inner_toEuclideanLin_nonneg_of_posSemidef hF (θ - θ_ref)
  nlinarith

@[simp, grind =]
theorem quadTiltExponent_zero (θ_ref θ : EuclideanSpace ℝ ι) :
    quadTiltExponent θ_ref 0 θ = 0 := by
  simp [quadTiltExponent_def]

@[simp, grind =]
theorem quadTiltExponent_self (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    quadTiltExponent θ_ref F θ_ref = 0 := by
  simp [quadTiltExponent_def]

theorem gaussianTiltFactor_pos (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : 0 < gaussianTiltFactor θ_ref F θ :=
  Real.exp_pos _

theorem gaussianTiltFactor_nonneg (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ)
    (θ : EuclideanSpace ℝ ι) : 0 ≤ gaussianTiltFactor θ_ref F θ :=
  (gaussianTiltFactor_pos θ_ref F θ).le

theorem gaussianTiltFactor_le_one (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) (θ : EuclideanSpace ℝ ι) :
    gaussianTiltFactor θ_ref F θ ≤ 1 := by
  rw [gaussianTiltFactor_def, Real.exp_le_one_iff]
  exact quadTiltExponent_nonpos θ_ref hF θ

@[simp, grind =]
theorem gaussianTiltFactor_zero (θ_ref θ : EuclideanSpace ℝ ι) :
    gaussianTiltFactor θ_ref 0 θ = 1 := by
  simp [gaussianTiltFactor_def]

@[simp, grind =]
theorem gaussianTiltFactor_self (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) :
    gaussianTiltFactor θ_ref F θ_ref = 1 := by
  simp [gaussianTiltFactor_def]

theorem integrable_gaussianTiltFactor (p₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure p₀]
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    Integrable (gaussianTiltFactor θ_ref F) p₀ := by
  refine (integrable_const (1 : ℝ)).mono'
    (measurable_gaussianTiltFactor θ_ref F).aestronglyMeasurable (ae_of_all _ fun θ ↦ ?_)
  rw [Real.norm_of_nonneg (gaussianTiltFactor_nonneg θ_ref F θ)]
  exact gaussianTiltFactor_le_one θ_ref hF θ

theorem tiltPartitionZ_pos (p₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure p₀] [NeZero p₀]
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    0 < tiltPartitionZ p₀ θ_ref F := by
  rw [tiltPartitionZ_def]
  exact integral_exp_pos (integrable_gaussianTiltFactor p₀ θ_ref hF)

theorem tiltPartitionZ_le_one (p₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p₀]
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    tiltPartitionZ p₀ θ_ref F ≤ 1 := by
  rw [tiltPartitionZ_def]
  calc ∫ θ, gaussianTiltFactor θ_ref F θ ∂p₀
      ≤ ∫ _, (1 : ℝ) ∂p₀ :=
        integral_mono (integrable_gaussianTiltFactor p₀ θ_ref hF) (integrable_const 1)
          (gaussianTiltFactor_le_one θ_ref hF)
    _ = 1 := by simp

@[simp, grind =]
theorem tiltPartitionZ_zero (p₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p₀]
    (θ_ref : EuclideanSpace ℝ ι) :
    tiltPartitionZ p₀ θ_ref 0 = 1 := by
  simp [tiltPartitionZ_def]

theorem isProbabilityMeasure_tiltedMeasure (p₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure p₀] [NeZero p₀] (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ}
    (hF : F.PosSemidef) :
    IsProbabilityMeasure (tiltedMeasure p₀ θ_ref F) :=
  isProbabilityMeasure_tilted (integrable_gaussianTiltFactor p₀ θ_ref hF)

@[simp, grind =]
theorem tiltedMeasure_zero (p₀ : Measure (EuclideanSpace ℝ ι)) [IsProbabilityMeasure p₀]
    (θ_ref : EuclideanSpace ℝ ι) :
    tiltedMeasure p₀ θ_ref 0 = p₀ := by
  have hfun : quadTiltExponent θ_ref 0 = 0 := funext (quadTiltExponent_zero θ_ref)
  rw [tiltedMeasure_def, hfun, MeasureTheory.tilted_zero]

theorem tiltedMeasure_le_smul (p₀ : Measure (EuclideanSpace ℝ ι)) [IsFiniteMeasure p₀] [NeZero p₀]
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    tiltedMeasure p₀ θ_ref F ≤ ENNReal.ofReal ((tiltPartitionZ p₀ θ_ref F)⁻¹) • p₀ := by
  rw [tiltedMeasure_eq_withDensity]
  have hZ : 0 < tiltPartitionZ p₀ θ_ref F := tiltPartitionZ_pos p₀ θ_ref hF
  calc p₀.withDensity
        (fun θ ↦ ENNReal.ofReal (gaussianTiltFactor θ_ref F θ / tiltPartitionZ p₀ θ_ref F))
      ≤ p₀.withDensity (fun _ ↦ ENNReal.ofReal ((tiltPartitionZ p₀ θ_ref F)⁻¹)) := by
        refine withDensity_mono (ae_of_all _ fun θ ↦ ENNReal.ofReal_le_ofReal ?_)
        rw [div_eq_mul_inv]
        exact mul_le_of_le_one_left (inv_nonneg.2 hZ.le) (gaussianTiltFactor_le_one θ_ref hF θ)
    _ = ENNReal.ofReal ((tiltPartitionZ p₀ θ_ref F)⁻¹) • p₀ := withDensity_const _

theorem hasFiniteMoment_tiltedMeasure {p : ℝ≥0∞} (p₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure p₀] [NeZero p₀] (h₀ : TauCeti.HasFiniteMoment p p₀)
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    TauCeti.HasFiniteMoment p (tiltedMeasure p₀ θ_ref F) := by
  obtain ⟨x₀, hx₀⟩ := TauCeti.hasFiniteMoment_def.1 h₀
  exact TauCeti.hasFiniteMoment_def.2 ⟨x₀, hx₀.of_measure_le_smul ENNReal.ofReal_ne_top
    (tiltedMeasure_le_smul p₀ θ_ref hF)⟩

theorem memLp_id_tiltedMeasure {p : ℝ≥0∞} (p₀ : Measure (EuclideanSpace ℝ ι))
    [IsFiniteMeasure p₀] [NeZero p₀] (h₀ : MemLp id p p₀)
    (θ_ref : EuclideanSpace ℝ ι) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    MemLp id p (tiltedMeasure p₀ θ_ref F) := by
  have _ : IsProbabilityMeasure (tiltedMeasure p₀ θ_ref F) :=
    isProbabilityMeasure_tiltedMeasure p₀ θ_ref hF
  have hm : TauCeti.HasFiniteMoment p p₀ := by
    refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
    refine h₀.congr_eNorm measurable_edist_right.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp [eDist_eq_eNorm_sub]
  exact (hasFiniteMoment_tiltedMeasure p₀ hm θ_ref hF).memLp_id

theorem integral_tiltedMeasure (p₀ : Measure (EuclideanSpace ℝ ι)) (θ_ref : EuclideanSpace ℝ ι)
    (F : Matrix ι ι ℝ) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : EuclideanSpace ℝ ι → E) :
    ∫ θ, g θ ∂(tiltedMeasure p₀ θ_ref F) =
      (tiltPartitionZ p₀ θ_ref F)⁻¹ • ∫ θ, gaussianTiltFactor θ_ref F θ • g θ ∂p₀ := by
  rw [tiltedMeasure_def, MeasureTheory.integral_tilted]
  simp_rw [tiltPartitionZ_def, gaussianTiltFactor_def, div_eq_mul_inv,
    mul_comm _ (∫ x, Real.exp (quadTiltExponent θ_ref F x) ∂p₀)⁻¹, mul_smul]
  exact integral_smul _ _

theorem integral_tiltedMeasure_real (p₀ : Measure (EuclideanSpace ℝ ι))
    (θ_ref : EuclideanSpace ℝ ι) (F : Matrix ι ι ℝ) (g : EuclideanSpace ℝ ι → ℝ) :
    ∫ θ, g θ ∂(tiltedMeasure p₀ θ_ref F) =
      (∫ θ, gaussianTiltFactor θ_ref F θ * g θ ∂p₀) / tiltPartitionZ p₀ θ_ref F := by
  rw [integral_tiltedMeasure, smul_eq_mul, div_eq_inv_mul]
  rfl

/-! #### Exact Gaussian Tilting Closure -/

theorem posDef_inv_add_of_posSemidef {S F : Matrix ι ι ℝ} (hS : S.PosDef)
    (hF : F.PosSemidef) : (S⁻¹ + F).PosDef :=
  hS.inv.add_posSemidef hF

theorem tiltPartitionZ_multivariateGaussian_eq (m₀ : EuclideanSpace ℝ ι) {S F : Matrix ι ι ℝ}
    (hS : S.PosSemidef) (hF : F.PosSemidef) :
    tiltPartitionZ (multivariateGaussian m₀ S) m₀ F = (1 + S * F).det ^ (-(1 : ℝ) / 2) := by
  have hmap : multivariateGaussian m₀ S =
      (multivariateGaussian 0 S).map (fun z ↦ m₀ + z) := by
    have hm := TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ ι)
      hS m₀ 1
    simpa only [one_smul, one_pow, add_zero] using hm.symm
  rw [tiltPartitionZ_def, hmap,
    integral_map (measurable_const_add m₀).aemeasurable
      (continuous_gaussianTiltFactor m₀ F).aestronglyMeasurable]
  have hshift :
      (fun z : EuclideanSpace ℝ ι ↦ gaussianTiltFactor m₀ F (m₀ + z)) =
        fun z ↦ Real.exp ((-2⁻¹ : ℝ) * ⟪z, F.toEuclideanLin z⟫) := by
    funext z
    simp [gaussianTiltFactor_def, quadTiltExponent_def]
  rw [hshift]
  have hneg : (1 - (2 * (-2⁻¹ : ℝ)) • (CFC.sqrt S * F * CFC.sqrt S)).PosDef := by
    have hmul : (2 * (-2⁻¹ : ℝ)) = (-1 : ℝ) := by norm_num
    rw [hmul, neg_one_smul, sub_neg_eq_add]
    have hsqrt : (CFC.sqrt S * F * CFC.sqrt S).PosSemidef := by
      have hconj := hF.conjTranspose_mul_mul_same (CFC.sqrt S)
      have hherm : (CFC.sqrt S).conjTranspose = CFC.sqrt S :=
        (Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)).isHermitian.eq
      rw [hherm] at hconj
      exact hconj
    exact Matrix.PosDef.one.add_posSemidef hsqrt
  have hmgf := TauCeti.Probability.mgf_inner_toEuclideanLin_multivariateGaussian hS
    hF.isHermitian hneg
  rw [mgf] at hmgf
  have h2 : (2 * (-2⁻¹ : ℝ)) = (-1 : ℝ) := by norm_num
  rw [h2, neg_one_smul, sub_neg_eq_add] at hmgf
  have hdet_comm : (1 + F * S).det = (1 + S * F).det :=
    Matrix.det_one_add_mul_comm F S
  rw [hdet_comm] at hmgf
  simpa only [mul_comm (-2⁻¹ : ℝ) _, neg_div] using hmgf

theorem det_mul_inv_add_eq_det_one_add_mul {S F : Matrix ι ι ℝ} (hS : S.PosDef) :
    S.det * (S⁻¹ + F).det = (1 + S * F).det := by
  have hunit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS.det_pos.ne'
  rw [← Matrix.det_mul, Matrix.mul_add, Matrix.mul_nonsing_inv S hunit]

theorem tiltedMeasure_multivariateGaussian_eq (m₀ : EuclideanSpace ℝ ι) {S F : Matrix ι ι ℝ}
    (hS : S.PosDef) (hF : F.PosSemidef) :
    tiltedMeasure (multivariateGaussian m₀ S) m₀ F =
      multivariateGaussian m₀ (S⁻¹ + F)⁻¹ := by
  have hpost : (S⁻¹ + F).PosDef := posDef_inv_add_of_posSemidef hS hF
  have hcov : (S⁻¹ + F)⁻¹.PosDef := hpost.inv
  have hZ : tiltPartitionZ (multivariateGaussian m₀ S) m₀ F =
      (S.det * (S⁻¹ + F).det) ^ (-(1 : ℝ) / 2) := by
    rw [tiltPartitionZ_multivariateGaussian_eq m₀ hS.posSemidef hF,
      det_mul_inv_add_eq_det_one_add_mul hS]
  rw [tiltedMeasure_eq_withDensity, hZ,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hS m₀,
    TauCeti.Probability.multivariateGaussian_eq_withDensity hcov m₀,
    ← MeasureTheory.withDensity_mul (volume : Measure (EuclideanSpace ℝ ι))
      (TauCeti.Probability.measurable_multivariateGaussianPDF m₀ S)
      (((measurable_gaussianTiltFactor m₀ F).div_const _).ennreal_ofReal)]
  refine withDensity_congr_ae (.of_forall fun θ ↦ ?_)
  have hdetS : 0 < S.det := hS.det_pos
  have hdetP : 0 < (S⁻¹ + F).det := hpost.det_pos
  have hdet_inv : ((S⁻¹ + F)⁻¹).det = (S⁻¹ + F).det⁻¹ := by
    rw [Matrix.det_nonsing_inv, Ring.inverse_eq_inv']
  have hrpow : (S.det * (S⁻¹ + F).det) ^ (-(1 : ℝ) / 2) =
      S.det ^ (-(1 : ℝ) / 2) * (S⁻¹ + F).det ^ (-(1 : ℝ) / 2) :=
    Real.mul_rpow hdetS.le hdetP.le
  have hrpow_inv : ((S⁻¹ + F)⁻¹).det ^ (-(1 : ℝ) / 2) =
      ((S⁻¹ + F).det ^ (-(1 : ℝ) / 2))⁻¹ := by
    rw [hdet_inv, Real.inv_rpow hdetP.le]
  have hinv_inv : ((S⁻¹ + F)⁻¹)⁻¹ = S⁻¹ + F :=
    Matrix.nonsing_inv_nonsing_inv (S⁻¹ + F) (isUnit_iff_ne_zero.mpr hdetP.ne')
  have hquad : ⟪θ - m₀, ((S⁻¹ + F)⁻¹)⁻¹.toEuclideanLin (θ - m₀)⟫ =
      ⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ + ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫ := by
    rw [hinv_inv, map_add, LinearMap.add_apply, inner_add_right]
  rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def,
    ← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg m₀ S θ)]
  congr 1
  simp only [TauCeti.Probability.multivariateGaussianPDFReal_def, gaussianTiltFactor_def,
    quadTiltExponent_def]
  rw [hrpow, hrpow_inv, hquad]
  have hexp_eq :
      Real.exp (-⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ / 2) *
        Real.exp (-(2⁻¹ : ℝ) * ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫) =
        Real.exp (-(⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ +
          ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫) / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hSr : S.det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdetS _).ne'
  have hPr : (S⁻¹ + F).det ^ (-(1 : ℝ) / 2) ≠ 0 := (Real.rpow_pos_of_pos hdetP _).ne'
  calc (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * S.det ^ (-(1 : ℝ) / 2) *
          Real.exp (-⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ / 2) *
          (Real.exp (-(2⁻¹ : ℝ) * ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫) /
            (S.det ^ (-(1 : ℝ) / 2) * (S⁻¹ + F).det ^ (-(1 : ℝ) / 2)))
      = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * ((S⁻¹ + F).det ^ (-(1 : ℝ) / 2))⁻¹ *
          (Real.exp (-⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ / 2) *
            Real.exp (-(2⁻¹ : ℝ) * ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫)) := by
          field_simp [hSr, hPr]
    _ = (2 * π) ^ (-(Fintype.card ι : ℝ) / 2) * ((S⁻¹ + F).det ^ (-(1 : ℝ) / 2))⁻¹ *
          Real.exp (-(⟪θ - m₀, S⁻¹.toEuclideanLin (θ - m₀)⟫ +
            ⟪θ - m₀, F.toEuclideanLin (θ - m₀)⟫) / 2) := by
          rw [hexp_eq]

end TiltedMeasure

/-! ### 2. Convergence of Tilted Expectations under $W_2$ (Appendix Lemma 2) -/

section TiltedConvergenceW2

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem abs_gaussianTiltFactor_sub_le (m₁ m₂ : EuclideanSpace ℝ ι)
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) (θ : EuclideanSpace ℝ ι) :
    |gaussianTiltFactor m₁ F θ - gaussianTiltFactor m₂ F θ| ≤
      2⁻¹ * ‖F.toEuclideanLin.toContinuousLinearMap‖ * (‖θ - m₁‖ + ‖θ - m₂‖) * ‖m₁ - m₂‖ := by
  have hexp_lip : ∀ a b : ℝ, a ≤ 0 → b ≤ 0 → |Real.exp a - Real.exp b| ≤ |a - b| := by
    intro a b ha hb
    wlog hab : a ≤ b generalizing a b
    · simpa only [abs_sub_comm] using this b a hb ha (le_of_not_ge hab)
    rw [abs_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 hab)),
      abs_of_nonpos (sub_nonpos.2 hab), neg_sub, neg_sub]
    have hmul : Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := by
      rw [mul_sub, mul_one, ← Real.exp_add, add_sub_cancel]
    have hexp_neg : 1 - Real.exp (a - b) ≤ b - a := by
      have h := Real.one_sub_le_exp_neg (b - a)
      rw [show -(b - a) = a - b by ring] at h
      linarith
    calc Real.exp b - Real.exp a = Real.exp b * (1 - Real.exp (a - b)) := hmul
      _ ≤ 1 * (b - a) := mul_le_mul (Real.exp_le_one_iff.2 hb) hexp_neg
            (sub_nonneg.2 (Real.exp_le_one_iff.2 (sub_nonpos.2 hab))) zero_le_one
      _ = b - a := by ring
  set L := F.toEuclideanLin.toContinuousLinearMap
  have hquad_lip :
      |quadTiltExponent m₁ F θ - quadTiltExponent m₂ F θ| ≤
        2⁻¹ * ‖L‖ * (‖θ - m₁‖ + ‖θ - m₂‖) * ‖m₁ - m₂‖ := by
    set u := θ - m₁
    set v := θ - m₂
    have huv : u - v = m₂ - m₁ := by simp only [u, v]; abel
    have hsym : F.toEuclideanLin.IsSymmetric :=
      Matrix.isSymmetric_toEuclideanLin_iff.mpr hF.isHermitian
    have hdiff : ⟪u, F.toEuclideanLin u⟫ - ⟪v, F.toEuclideanLin v⟫ =
        ⟪u - v, F.toEuclideanLin (u + v)⟫ := by
      have hcross : ⟪v, F.toEuclideanLin u⟫ = ⟪u, F.toEuclideanLin v⟫ := by
        calc ⟪v, F.toEuclideanLin u⟫ = ⟪F.toEuclideanLin u, v⟫ := real_inner_comm _ _
          _ = ⟪u, F.toEuclideanLin v⟫ := hsym u v
      calc ⟪u, F.toEuclideanLin u⟫ - ⟪v, F.toEuclideanLin v⟫
          = ⟪u, F.toEuclideanLin u⟫ + ⟪u, F.toEuclideanLin v⟫ -
              (⟪v, F.toEuclideanLin u⟫ + ⟪v, F.toEuclideanLin v⟫) := by linarith [hcross]
        _ = ⟪u, F.toEuclideanLin (u + v)⟫ - ⟪v, F.toEuclideanLin (u + v)⟫ := by
              rw [map_add, inner_add_right, inner_add_right]
        _ = ⟪u - v, F.toEuclideanLin (u + v)⟫ := (inner_sub_left _ _ _).symm
    rw [quadTiltExponent_def, quadTiltExponent_def, ← mul_sub, abs_mul,
      abs_of_neg (by norm_num : -(2⁻¹ : ℝ) < 0), neg_neg, hdiff, huv]
    calc 2⁻¹ * |⟪m₂ - m₁, L (u + v)⟫|
        ≤ 2⁻¹ * (‖m₂ - m₁‖ * ‖L (u + v)‖) := by
          gcongr; exact abs_real_inner_le_norm _ _
      _ ≤ 2⁻¹ * (‖m₂ - m₁‖ * (‖L‖ * ‖u + v‖)) := by
          gcongr; exact L.le_opNorm _
      _ ≤ 2⁻¹ * (‖m₂ - m₁‖ * (‖L‖ * (‖u‖ + ‖v‖))) := by
          gcongr; exact norm_add_le u v
      _ = 2⁻¹ * ‖L‖ * (‖θ - m₁‖ + ‖θ - m₂‖) * ‖m₁ - m₂‖ := by
          rw [norm_sub_rev m₂ m₁]; ring
  exact (hexp_lip _ _ (quadTiltExponent_nonpos m₁ hF θ)
    (quadTiltExponent_nonpos m₂ hF θ)).trans hquad_lip

theorem tendstoLocallyUniformly_gaussianTiltFactor
    {m : ℕ → EuclideanSpace ℝ ι} {m₀ : EuclideanSpace ℝ ι}
    (hm : Tendsto m atTop (𝓝 m₀)) {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    TendstoLocallyUniformly (fun k ↦ gaussianTiltFactor (m k) F)
      (gaussianTiltFactor m₀ F) atTop := by
  rw [tendstoLocallyUniformly_iff_forall_isCompact]
  intro K hK
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : EuclideanSpace ℝ ι)
  have hbound_K : ∀ θ ∈ K, ‖θ‖ ≤ R := fun θ hθ ↦ by
    simpa [Metric.mem_closedBall, dist_zero_right] using hR hθ
  have hm_ev : ∀ᶠ k in atTop, ‖m k - m₀‖ < 1 :=
    (Metric.tendsto_nhds.1 hm) 1 zero_lt_one |>.mono fun k hk ↦ by
      simpa [dist_eq_norm] using hk
  set L := F.toEuclideanLin.toContinuousLinearMap
  set C_K : ℝ := 2⁻¹ * ‖L‖ * (2 * max R 0 + 2 * ‖m₀‖ + 1) + 1
  have hC_K : 0 < C_K := by positivity
  have hm_eps : ∀ᶠ k in atTop, ‖m k - m₀‖ < ε / C_K :=
    (Metric.tendsto_nhds.1 hm) (ε / C_K) (div_pos hε hC_K) |>.mono fun k hk ↦ by
      simpa [dist_eq_norm] using hk
  filter_upwards [hm_ev, hm_eps] with k hk1 hk2 θ hθ
  have hθR : ‖θ‖ ≤ max R 0 := (hbound_K θ hθ).trans (le_max_left R 0)
  have hmk : ‖m k‖ ≤ ‖m₀‖ + 1 := by
    calc ‖m k‖ = ‖(m k - m₀) + m₀‖ := by rw [sub_add_cancel]
      _ ≤ ‖m k - m₀‖ + ‖m₀‖ := norm_add_le _ _
      _ ≤ 1 + ‖m₀‖ := by linarith
      _ = ‖m₀‖ + 1 := add_comm _ _
  have hsum : ‖θ - m k‖ + ‖θ - m₀‖ ≤ 2 * max R 0 + 2 * ‖m₀‖ + 1 := by
    have h1 : ‖θ - m k‖ ≤ ‖θ‖ + ‖m k‖ := norm_sub_le _ _
    have h2 : ‖θ - m₀‖ ≤ ‖θ‖ + ‖m₀‖ := norm_sub_le _ _
    linarith
  rw [Real.dist_eq, abs_sub_comm]
  calc |gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ|
      ≤ 2⁻¹ * ‖L‖ * (‖θ - m k‖ + ‖θ - m₀‖) * ‖m k - m₀‖ :=
        abs_gaussianTiltFactor_sub_le (m k) m₀ hF θ
    _ ≤ 2⁻¹ * ‖L‖ * (2 * max R 0 + 2 * ‖m₀‖ + 1) * ‖m k - m₀‖ := by
        gcongr
    _ ≤ C_K * ‖m k - m₀‖ := by
        refine mul_le_mul_of_nonneg_right (by dsimp only [C_K]; linarith) (norm_nonneg _)
    _ < C_K * (ε / C_K) := mul_lt_mul_of_pos_left hk2 hC_K
    _ = ε := mul_div_cancel₀ ε hC_K.ne'

omit [DecidableEq ι] in
private theorem tendsto_integral_id_of_tendsto_wassersteinEDist
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0)) :
    Tendsto (fun k ↦ ∫ θ, θ ∂(p k)) atTop (𝓝 (∫ θ, θ ∂p₀)) := by
  refine tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
    (Eventually.of_forall hp) h₀ hW 0 (q := 1) (C := 1) zero_le_one (by norm_num) continuous_id
    fun θ ↦ ?_
  rw [dist_zero_right, Real.rpow_one, one_mul]
  exact le_add_of_nonneg_left zero_le_one

private theorem tendsto_integral_mul_tilt_of_tendsto_wassersteinEDist
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {f₀ : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : ∀ k, Continuous (f k))
    (hf_unif : TendstoLocallyUniformly f f₀ atTop)
    {C : ℝ} (hC_bound : ∀ k θ, |f k θ| ≤ C * (1 + ‖θ‖ ^ 2)) :
    Tendsto (fun k ↦ ∫ θ, f k θ * gaussianTiltFactor (∫ x, x ∂(p k)) F θ ∂(p k)) atTop
      (𝓝 (∫ θ, f₀ θ * gaussianTiltFactor (∫ x, x ∂p₀) F θ ∂p₀)) := by
  classical
  set m : ℕ → EuclideanSpace ℝ ι := fun k ↦ ∫ θ, θ ∂(p k)
  set m₀ : EuclideanSpace ℝ ι := ∫ θ, θ ∂p₀
  have hf₀_cont : Continuous f₀ :=
    hf_unif.continuous (Frequently.of_forall hf_cont)
  have hm_conv : Tendsto m atTop (𝓝 m₀) :=
    tendsto_integral_id_of_tendsto_wassersteinEDist hp h₀ hW
  have hφ_unif : TendstoLocallyUniformly (fun k ↦ gaussianTiltFactor (m k) F)
      (gaussianTiltFactor m₀ F) atTop :=
    tendstoLocallyUniformly_gaussianTiltFactor hm_conv hF
  set C' : ℝ := max C 1
  have hC' : 0 < C' := zero_lt_one.trans_le (le_max_right C 1)
  have hC_bound' : ∀ k θ, |f k θ| ≤ C' * (1 + ‖θ‖ ^ 2) := fun k θ ↦
    (hC_bound k θ).trans (mul_le_mul_of_nonneg_right (le_max_left C 1) (by positivity))
  have hf₀_bound' : ∀ θ, |f₀ θ| ≤ C' * (1 + ‖θ‖ ^ 2) := fun θ ↦
    le_of_tendsto (continuous_abs.continuousAt.tendsto.comp
      (hf_unif.tendstoLocallyUniformlyOn.tendsto_at (Set.mem_univ θ)))
      (Eventually.of_forall fun k ↦ hC_bound' k θ)
  have hfin : ∀ᶠ k in atTop, TauCeti.wassersteinEDist 2 (p k) p₀ < ∞ :=
    hW.eventually (gt_mem_nhds (by simp))
  have hmom_k : ∀ᶠ k in atTop, TauCeti.HasFiniteMoment 2 (p k) := by
    refine hfin.mono fun k hk ↦ ?_
    have _ : IsProbabilityMeasure (p k) := hp k
    rw [TauCeti.wassersteinEDist_comm measurable_edist] at hk
    exact (TauCeti.hasFiniteMoment_iff_wassersteinEDist_ne_top_of_hasFiniteMoment
      measurable_edist h₀).2 hk.ne
  let μs : ℕ → ProbabilityMeasure (EuclideanSpace ℝ ι) := fun k ↦ ⟨p k, hp k⟩
  let μ₀ : ProbabilityMeasure (EuclideanSpace ℝ ι) := ⟨p₀, inferInstance⟩
  let _ : Fact (1 ≤ (2 : ℝ≥0∞)) := ⟨one_le_two⟩
  let w₀ : TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) :=
    TauCeti.WassersteinSpace.mk μ₀ h₀
  have hw₀ : ((w₀ : ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) = p₀ :=
    TauCeti.WassersteinSpace.coe_mk μ₀ h₀ ▸ rfl
  let ws : ℕ → TauCeti.WassersteinSpace 2 (EuclideanSpace ℝ ι) := fun k ↦
    if h : TauCeti.HasFiniteMoment 2 (p k) then TauCeti.WassersteinSpace.mk (μs k) h else w₀
  have hcoe : (fun k ↦ ((ws k : ProbabilityMeasure (EuclideanSpace ℝ ι)) :
      Measure (EuclideanSpace ℝ ι))) =ᶠ[atTop] p := by
    filter_upwards [hmom_k] with k hk
    have hws_k : ws k = TauCeti.WassersteinSpace.mk (μs k) hk := dite_eq_left hk
    rw [hws_k, show (TauCeti.WassersteinSpace.mk (μs k) hk :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) = μs k from TauCeti.WassersteinSpace.coe_mk _ _]
    rfl
  have hws : Tendsto ws atTop (𝓝 w₀) := by
    rw [tendsto_iff_edist_tendsto_0]
    refine hW.congr' (hcoe.mono fun k hk ↦ ?_)
    dsimp only at hk ⊢
    rw [TauCeti.WassersteinSpace.edist_def, hk, hw₀]
  have hsplit := (TauCeti.WassersteinSpace.tendsto_iff_tendsto_toProbabilityMeasure_and_lintegral
    ENNReal.ofNat_ne_top (0 : EuclideanSpace ℝ ι)).1 hws
  have hμ₀_lin : ∫⁻ θ, edist (0 : EuclideanSpace ℝ ι) θ ^ (2 : ℝ≥0∞).toReal ∂((w₀ :
      ProbabilityMeasure (EuclideanSpace ℝ ι)) : Measure (EuclideanSpace ℝ ι)) ≠ ∞ := by
    rw [hw₀]
    exact (TauCeti.hasFiniteMoment_iff_lintegral_edist_rpow_ne_top two_ne_zero
      ENNReal.ofNat_ne_top 0 p₀).1 h₀
  have hterm3 :
      Tendsto (fun k ↦ ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂(p k)) atTop
        (𝓝 (∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀)) := by
    refine tendsto_integral_of_tendsto_wassersteinEDist one_le_two ENNReal.ofNat_ne_top
      (Eventually.of_forall hp) h₀ hW 0 (q := 2) (C := C') (by positivity) (by simp)
      (hf₀_cont.mul (continuous_gaussianTiltFactor m₀ F)) fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianTiltFactor_pos m₀ F θ), dist_zero_right]
    calc |f₀ θ| * gaussianTiltFactor m₀ F θ
        ≤ (C' * (1 + ‖θ‖ ^ 2)) * 1 :=
          mul_le_mul (hf₀_bound' θ) (gaussianTiltFactor_le_one m₀ hF θ)
            (gaussianTiltFactor_nonneg m₀ F θ) (by positivity)
      _ = C' * (1 + ‖θ‖ ^ 2) := mul_one _
      _ = C' * (1 + ‖θ‖ ^ (2 : ℝ)) := by norm_num
  rw [Metric.tendsto_nhds]
  intro ε hε
  have htol : 0 < ε / (16 * C') := div_pos hε (by positivity)
  obtain ⟨R, hR1, hR_tail⟩ := exists_setIntegral_one_add_dist_rpow_le_of_tendsto_lintegral
    hsplit.1 (0 : EuclideanSpace ℝ ι) hμ₀_lin hsplit.2 (q := 2) (by simp) htol
  have htail_p : ∀ᶠ k in atTop,
      ∫ θ in {θ : EuclideanSpace ℝ ι | (R : ℝ) ≤ ‖θ‖}, (1 + ‖θ‖ ^ 2) ∂(p k) ≤ ε / (16 * C') := by
    filter_upwards [hR_tail, hcoe] with k hk hck
    have hset : {θ : EuclideanSpace ℝ ι | (R : ℝ) ≤ ‖θ‖} =
        {θ : EuclideanSpace ℝ ι | (R : ℝ) ≤ dist θ 0} := by
      simp [dist_zero_right]
    have hfun : (fun θ : EuclideanSpace ℝ ι ↦ 1 + ‖θ‖ ^ 2) =
        fun θ ↦ 1 + dist θ 0 ^ (2 : ℝ) := by
      ext θ; simp [dist_zero_right]
    rw [← hck]
    simpa only [hset, hfun, hw₀] using hk
  let K : Set (EuclideanSpace ℝ ι) := Metric.closedBall (0 : EuclideanSpace ℝ ι) R
  have hK : IsCompact K := isCompact_closedBall _ _
  have hRK_bound : 0 < C' * (1 + (R : ℝ) ^ 2) := by positivity
  have hφ_K : ∀ᶠ k in atTop, ∀ θ ∈ K,
      |gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ| <
        ε / (4 * (C' * (1 + (R : ℝ) ^ 2))) := by
    have hu := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hφ_unif) K hK)
      (ε / (4 * (C' * (1 + (R : ℝ) ^ 2)))) (div_pos hε (by positivity))
    exact hu.mono fun k hk θ hθ ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hk θ hθ
  have hf_K : ∀ᶠ k in atTop, ∀ θ ∈ K, |f k θ - f₀ θ| < ε / 4 := by
    have hu := Metric.tendstoUniformlyOn_iff.1
      ((tendstoLocallyUniformly_iff_forall_isCompact.1 hf_unif) K hK) (ε / 4) (by linarith)
    exact hu.mono fun k hk θ hθ ↦ by simpa only [Real.dist_eq, abs_sub_comm] using hk θ hθ
  have hterm3_ev : ∀ᶠ k in atTop,
      |∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂(p k) -
        ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀| < ε / 4 :=
    (Metric.tendsto_nhds.1 hterm3) (ε / 4) (by linarith) |>.mono fun k hk ↦ by
      simpa only [Real.dist_eq] using hk
  filter_upwards [hmom_k, htail_p, hφ_K, hf_K, hterm3_ev] with k hmk htailk hφk hfk ht3k
  have _ : IsProbabilityMeasure (p k) := hp k
  have hK_meas : MeasurableSet K := measurableSet_closedBall
  have hKc_meas : MeasurableSet Kᶜ := hK_meas.compl
  have hKc_eq : Kᶜ = {θ : EuclideanSpace ℝ ι | (R : ℝ) < ‖θ‖} := by
    ext θ; simp [K, Metric.mem_closedBall, dist_zero_right]
  have hKc_sub : Kᶜ ⊆ {θ : EuclideanSpace ℝ ι | (R : ℝ) ≤ ‖θ‖} := fun θ hθ ↦ by
    rw [hKc_eq] at hθ
    exact le_of_lt (by simpa only [Set.mem_ofPred_eq] using hθ)
  have hint_fk : Integrable (fun θ ↦ f k θ * gaussianTiltFactor (m k) F θ) (p k) := by
    refine integrable_of_norm_le_one_add_dist_rpow hmk zero_le_two (by simp)
      ((hf_cont k).mul (continuous_gaussianTiltFactor (m k) F)).aestronglyMeasurable
      (C := C') (x₀ := 0) fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianTiltFactor_pos (m k) F θ), dist_zero_right]
    simpa only [Real.rpow_two, mul_one] using
      mul_le_mul (hC_bound' k θ) (gaussianTiltFactor_le_one (m k) hF θ)
        (gaussianTiltFactor_nonneg (m k) F θ) (by positivity)
  have hint_f₀ : Integrable (fun θ ↦ f₀ θ * gaussianTiltFactor m₀ F θ) (p k) := by
    refine integrable_of_norm_le_one_add_dist_rpow hmk zero_le_two (by simp)
      (hf₀_cont.mul (continuous_gaussianTiltFactor m₀ F)).aestronglyMeasurable
      (C := C') (x₀ := 0) fun θ ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (gaussianTiltFactor_pos m₀ F θ), dist_zero_right]
    simpa only [Real.rpow_two, mul_one] using
      mul_le_mul (hf₀_bound' θ) (gaussianTiltFactor_le_one m₀ hF θ)
        (gaussianTiltFactor_nonneg m₀ F θ) (by positivity)
  have hint_diff : Integrable (fun θ ↦
      f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ) (p k) :=
    hint_fk.sub hint_f₀
  have h1_int : Integrable (fun θ : EuclideanSpace ℝ ι ↦ 1 + ‖θ‖ ^ 2) (p k) := by
    refine integrable_of_norm_le_one_add_dist_rpow (p := 2) (q := 2) (C := 1) hmk
      zero_le_two (by simp)
      (continuous_const.add ((continuous_norm).pow 2)).aestronglyMeasurable (x₀ := 0) fun θ ↦ by
        rw [Real.norm_of_nonneg (by positivity), one_mul, dist_zero_right, Real.rpow_two]
  have hsplit_int :
      ∫ θ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k) =
        ∫ θ in K, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ)
          ∂(p k) +
        ∫ θ in Kᶜ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ)
          ∂(p k) :=
    (integral_add_compl hK_meas hint_diff).symm
  have hbound_K :
      |∫ θ in K, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ)
          ∂(p k)| ≤ ε / 2 := by
    calc |∫ θ in K, (f k θ * gaussianTiltFactor (m k) F θ -
            f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k)|
        ≤ ∫ θ in K, |f k θ * gaussianTiltFactor (m k) F θ -
            f₀ θ * gaussianTiltFactor m₀ F θ| ∂(p k) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ _ in K, (ε / 4 + ε / 4) ∂(p k) := by
          refine setIntegral_mono_on hint_diff.abs.integrableOn (integrable_const _).integrableOn
            hK_meas fun θ hθ ↦ ?_
          have hθnorm : ‖θ‖ ≤ R := by
            simpa only [K, Metric.mem_closedBall, dist_zero_right] using hθ
          have htri : |f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ| ≤
              |f k θ| * |gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ| +
              |f k θ - f₀ θ| * |gaussianTiltFactor m₀ F θ| := by
            have hdecomp : f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ =
                f k θ * (gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ) +
                (f k θ - f₀ θ) * gaussianTiltFactor m₀ F θ := by ring
            rw [hdecomp]
            exact (abs_add_le _ _).trans (by rw [abs_mul, abs_mul])
          have ht1 : |f k θ| * |gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ| ≤
              ε / 4 := by
            have hfk_bd : |f k θ| ≤ C' * (1 + (R : ℝ) ^ 2) :=
              (hC_bound' k θ).trans (by gcongr)
            calc |f k θ| * |gaussianTiltFactor (m k) F θ - gaussianTiltFactor m₀ F θ|
                ≤ (C' * (1 + (R : ℝ) ^ 2)) * (ε / (4 * (C' * (1 + (R : ℝ) ^ 2)))) :=
                  mul_le_mul hfk_bd (hφk θ hθ).le (abs_nonneg _) hRK_bound.le
              _ = ε / 4 := by field_simp [hRK_bound.ne']
          have ht2 : |f k θ - f₀ θ| * |gaussianTiltFactor m₀ F θ| ≤ ε / 4 := by
            rw [abs_of_pos (gaussianTiltFactor_pos m₀ F θ)]
            calc |f k θ - f₀ θ| * gaussianTiltFactor m₀ F θ
                ≤ (ε / 4) * 1 := mul_le_mul (hfk θ hθ).le (gaussianTiltFactor_le_one m₀ hF θ)
                  (gaussianTiltFactor_nonneg m₀ F θ) (by linarith)
              _ = ε / 4 := mul_one _
          linarith
      _ = (ε / 2) * (p k).real K := by
          rw [setIntegral_const, smul_eq_mul, mul_comm]; ring_nf
      _ ≤ (ε / 2) * 1 := by
          gcongr
          exact measureReal_le_one
      _ = ε / 2 := mul_one _
  have hbound_Kc :
      |∫ θ in Kᶜ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ)
          ∂(p k)| ≤ ε / 8 := by
    calc |∫ θ in Kᶜ, (f k θ * gaussianTiltFactor (m k) F θ -
            f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k)|
        ≤ ∫ θ in Kᶜ, |f k θ * gaussianTiltFactor (m k) F θ -
            f₀ θ * gaussianTiltFactor m₀ F θ| ∂(p k) :=
          abs_integral_le_integral_abs
      _ ≤ ∫ θ in Kᶜ, (2 * C') * (1 + ‖θ‖ ^ 2) ∂(p k) := by
          refine setIntegral_mono_on hint_diff.abs.integrableOn
            (h1_int.const_mul (2 * C')).integrableOn hKc_meas fun θ _ ↦ ?_
          have h1 : |f k θ * gaussianTiltFactor (m k) F θ| ≤ C' * (1 + ‖θ‖ ^ 2) := by
            rw [abs_mul, abs_of_pos (gaussianTiltFactor_pos (m k) F θ)]
            exact (mul_le_mul (hC_bound' k θ) (gaussianTiltFactor_le_one (m k) hF θ)
              (gaussianTiltFactor_nonneg (m k) F θ) (by positivity)).trans_eq (mul_one _)
          have h2 : |f₀ θ * gaussianTiltFactor m₀ F θ| ≤ C' * (1 + ‖θ‖ ^ 2) := by
            rw [abs_mul, abs_of_pos (gaussianTiltFactor_pos m₀ F θ)]
            exact (mul_le_mul (hf₀_bound' θ) (gaussianTiltFactor_le_one m₀ hF θ)
              (gaussianTiltFactor_nonneg m₀ F θ) (by positivity)).trans_eq (mul_one _)
          exact (abs_sub _ _).trans (by linarith)
      _ = (2 * C') * ∫ θ in Kᶜ, (1 + ‖θ‖ ^ 2) ∂(p k) := integral_const_mul _ _
      _ ≤ (2 * C') * ∫ θ in {θ : EuclideanSpace ℝ ι | (R : ℝ) ≤ ‖θ‖},
            (1 + ‖θ‖ ^ 2) ∂(p k) := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact setIntegral_mono_set h1_int.integrableOn (ae_of_all _ fun _ ↦ by positivity)
            (Eventually.of_forall hKc_sub)
      _ ≤ (2 * C') * (ε / (16 * C')) :=
          mul_le_mul_of_nonneg_left htailk (by positivity)
      _ = ε / 8 := by
          rw [mul_div_assoc', show (2 * C') * ε = C' * (2 * ε) by ring,
            show (16 * C') = C' * 16 by ring, mul_div_mul_left _ _ hC'.ne',
            show (2 * ε) / 16 = ε / 8 by ring]
  rw [Real.dist_eq]
  have hmain_eq :
      ∫ θ, f k θ * gaussianTiltFactor (m k) F θ ∂(p k) -
        ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀ =
      (∫ θ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k)) +
        (∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂(p k) -
          ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀) := by
    rw [integral_sub hint_fk hint_f₀]
    ring
  rw [hmain_eq]
  have h12 :
      |∫ θ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k)| ≤
        ε / 2 + ε / 8 := by
    rw [hsplit_int]
    exact (abs_add_le _ _).trans (add_le_add hbound_K hbound_Kc)
  calc |∫ θ, (f k θ * gaussianTiltFactor (m k) F θ - f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k) +
          (∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂(p k) -
            ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀)|
      ≤ |∫ θ, (f k θ * gaussianTiltFactor (m k) F θ -
            f₀ θ * gaussianTiltFactor m₀ F θ) ∂(p k)| +
          |∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂(p k) -
            ∫ θ, f₀ θ * gaussianTiltFactor m₀ F θ ∂p₀| :=
        abs_add_le _ _
    _ < (ε / 2 + ε / 8) + ε / 4 := add_lt_add_of_le_of_lt h12 ht3k
    _ < ε := by linarith

/-- Convergence of the normalizing partition functions `Z^(k) → Z^(0) > 0` under $W_2$ prior
convergence. -/
theorem tendsto_tiltPartitionZ_of_tendsto_wassersteinEDist
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    Tendsto (fun k ↦ tiltPartitionZ (p k) (∫ θ, θ ∂(p k)) F) atTop
      (𝓝 (tiltPartitionZ p₀ (∫ θ, θ ∂p₀) F)) := by
  have hconst : TendstoLocallyUniformly (fun (_ : ℕ) (_ : EuclideanSpace ℝ ι) ↦ (1 : ℝ))
      (fun _ ↦ 1) atTop :=
    (tendsto_const_nhds.tendstoUniformly_const).tendstoLocallyUniformly
  have hlim := tendsto_integral_mul_tilt_of_tendsto_wassersteinEDist hp h₀ hW hF
    (f := fun _ _ ↦ (1 : ℝ)) (f₀ := fun _ ↦ 1) (fun _ ↦ continuous_const) hconst
    (C := 1) fun _ _ ↦ by rw [abs_one, one_mul]; exact le_add_of_nonneg_right (sq_nonneg _)
  simpa only [tiltPartitionZ_def, one_mul] using hlim

/-- **Wasserstein convergence of tilted expectations** for any finite-second-moment limit law
`p₀`: if `p_k → p₀` in `W₂`, `F` is positive semidefinite, and `f_k → f₀` locally uniformly with
uniform quadratic growth `|f_k θ| ≤ C (1 + ‖θ‖²)`, then `∫ f_k d q_k → ∫ f₀ d q₀`. -/
theorem tendsto_integral_tiltedMeasure_of_tendsto_wassersteinEDist
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {f₀ : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : ∀ k, Continuous (f k))
    (hf_unif : TendstoLocallyUniformly f f₀ atTop)
    {C : ℝ} (hC_bound : ∀ k θ, |f k θ| ≤ C * (1 + ‖θ‖ ^ 2)) :
    Tendsto (fun k ↦ ∫ θ, f k θ ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F)) atTop
      (𝓝 (∫ θ, f₀ θ ∂(tiltedMeasure p₀ (∫ x, x ∂p₀) F))) := by
  have hnum := tendsto_integral_mul_tilt_of_tendsto_wassersteinEDist hp h₀ hW hF hf_cont hf_unif
    hC_bound
  have hden := tendsto_tiltPartitionZ_of_tendsto_wassersteinEDist hp h₀ hW hF
  have hZ₀_ne : tiltPartitionZ p₀ (∫ x, x ∂p₀) F ≠ 0 :=
    (tiltPartitionZ_pos p₀ _ hF).ne'
  have hdiv := hnum.div hden hZ₀_ne
  have hcomm_k : ∀ k,
      (∫ θ, gaussianTiltFactor (∫ x, x ∂p k) F θ * f k θ ∂p k) /
        tiltPartitionZ (p k) (∫ x, x ∂p k) F =
      (∫ θ, f k θ * gaussianTiltFactor (∫ x, x ∂p k) F θ ∂p k) /
        tiltPartitionZ (p k) (∫ x, x ∂p k) F := fun k ↦ by
    congr 1
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  have hcomm₀ :
      (∫ θ, gaussianTiltFactor (∫ x, x ∂p₀) F θ * f₀ θ ∂p₀) /
        tiltPartitionZ p₀ (∫ x, x ∂p₀) F =
      (∫ θ, f₀ θ * gaussianTiltFactor (∫ x, x ∂p₀) F θ ∂p₀) /
        tiltPartitionZ p₀ (∫ x, x ∂p₀) F := by
    congr 1
    exact integral_congr_ae (ae_of_all _ fun θ ↦ mul_comm _ _)
  simp_rw [integral_tiltedMeasure_real, hcomm_k, hcomm₀]
  exact hdiv

/-- **Wasserstein convergence of tilted expectations** specialized to a Gaussian limit law
`p₀ = multivariateGaussian m₀ S`. -/
theorem tendsto_integral_tiltedMeasure_multivariateGaussian
    {p : ℕ → Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k))
    (m₀ : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) (multivariateGaussian m₀ S))
      atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef)
    {f : ℕ → EuclideanSpace ℝ ι → ℝ} {f₀ : EuclideanSpace ℝ ι → ℝ}
    (hf_cont : ∀ k, Continuous (f k))
    (hf_unif : TendstoLocallyUniformly f f₀ atTop)
    {C : ℝ} (hC_bound : ∀ k θ, |f k θ| ≤ C * (1 + ‖θ‖ ^ 2)) :
    Tendsto (fun k ↦ ∫ θ, f k θ ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F)) atTop
      (𝓝 (∫ θ, f₀ θ ∂(tiltedMeasure (multivariateGaussian m₀ S) m₀ F))) := by
  have h₀ : TauCeti.HasFiniteMoment 2 (multivariateGaussian m₀ S) := by
    refine TauCeti.hasFiniteMoment_def.2 ⟨0, ?_⟩
    refine (IsGaussian.memLp_id (multivariateGaussian m₀ S) 2 ENNReal.ofNat_ne_top).congr_eNorm
      measurable_edist_right.aestronglyMeasurable (.of_forall fun x ↦ ?_)
    simp [eDist_eq_eNorm_sub]
  have hmean : ∫ x, x ∂(multivariateGaussian m₀ S) = m₀ := integral_id_multivariateGaussian
  simpa only [hmean] using tendsto_integral_tiltedMeasure_of_tendsto_wassersteinEDist hp h₀ hW hF
    hf_cont hf_unif hC_bound

/-- Uniform second-moment bound for the tilted sequence `q_k = tiltedMeasure (p k) m_k F`. -/
theorem exists_integral_norm_sq_tiltedMeasure_le
    {p : ℕ → Measure (EuclideanSpace ℝ ι)} {p₀ : Measure (EuclideanSpace ℝ ι)}
    (hp : ∀ k, IsProbabilityMeasure (p k)) [IsProbabilityMeasure p₀]
    (h₀ : TauCeti.HasFiniteMoment 2 p₀)
    (hW : Tendsto (fun k ↦ TauCeti.wassersteinEDist 2 (p k) p₀) atTop (𝓝 0))
    {F : Matrix ι ι ℝ} (hF : F.PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ k, ∫ θ, ‖θ‖ ^ 2 ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F) ≤ M := by
  have hconst : TendstoLocallyUniformly (fun (_ : ℕ) (θ : EuclideanSpace ℝ ι) ↦ ‖θ‖ ^ 2)
      (fun θ ↦ ‖θ‖ ^ 2) atTop := fun u hu x ↦
    ⟨Set.univ, Filter.univ_mem, Eventually.of_forall fun _ y _ ↦ mem_uniformity_of_eq hu rfl⟩
  have hconv := tendsto_integral_tiltedMeasure_of_tendsto_wassersteinEDist hp h₀ hW hF
    (f := fun _ θ ↦ ‖θ‖ ^ 2) (f₀ := fun θ ↦ ‖θ‖ ^ 2)
    (fun _ ↦ continuous_norm.pow 2) hconst
    (C := 1) fun _ θ ↦ by
      rw [abs_of_nonneg (sq_nonneg _), one_mul]
      exact le_add_of_nonneg_left zero_le_one
  have hbdd : BddAbove (Set.range fun k ↦
      ∫ θ, ‖θ‖ ^ 2 ∂(tiltedMeasure (p k) (∫ x, x ∂(p k)) F)) :=
    hconv.bddAbove_range
  obtain ⟨B, hB⟩ := hbdd
  refine ⟨max B 1, by positivity, fun k ↦ ?_⟩
  exact (hB ⟨k, rfl⟩).trans (le_max_left B 1)

end TiltedConvergenceW2

end Papers.arxiv_2603_26431
