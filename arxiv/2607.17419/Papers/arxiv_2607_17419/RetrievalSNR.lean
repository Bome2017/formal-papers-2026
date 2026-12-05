module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayoub Ghriss, Sourav Chakraborty,
   "Kernelized Linear Attention: Breaking the Capacity Wall with Symmetric Cones",
   arXiv:2607.17419 (v1), https://arxiv.org/abs/2607.17419. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.Conic.SecondOrderCone
public import PaperLib.Optimization.Conic.SemidefiniteCone
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Signal-to-Noise Retrieval, Softmax Sharpening, Cone Taylor Series, and RoPE Attenuation

This module formalizes the probabilistic and deterministic retrieval signal-to-noise analysis,
Welch-scale capacity thresholds, temperature-scaled softmax sharpening, symmetric-cone Taylor
decomposition of the exponential kernel, and single-plane rotary position embedding (RoPE)
attenuation from `arXiv:2607.17419v1` under standard Lean axioms:

1. **Probabilistic and deterministic power SNR**: `expectedPowerSNR`, `coeffPowerSNR`,
   `IsIdeallyRetrievable`, `IsIdeallyRetrievableCoeff`, the product isotropic Gaussian value
   distribution `isotropicGaussianValueMeasure` with canonical random value vectors
   `isotropicGaussianValues`, expected unit norm and cross-token orthogonality, reduction of
   probabilistic `expectedPowerSNR` to `coeffPowerSNR`, and the deterministic orthonormal-value
   identity.
2. **Idealized Welch-scale retrieval**: squared Welch interference `welchSqCorr`, exact linear and
   rank-one positive semidefinite `expectedPowerSNR` formulas, linear capacity criterion
   `T < 2 * p`, exact positive quadratic threshold `psdRetrievalThreshold`, and sharp quadratic
   `O(p⁻¹)` bounds.
3. **Softmax sharpening at the Welch scale**: temperature-scaled weights `softmaxWeights`, shift
   invariance and Lorentz bias nonnegativity, partition-function cancellation in `coeffPowerSNR`,
   exact Welch-scale softmax `expectedPowerSNR`, ideal retrievability criterion, asymptotic capacity
   limit as `T → ∞`, and logarithmic inverse-temperature threshold.
4. **Softmax Taylor cone decomposition and RoPE attenuation**: vectorized `r`-fold tensor power
   `tensorVec`, rank-one PSD outer-product factorization of even Taylor monomials, antipodal sign
   failure of odd monomials, boundary Lorentz lift `lorentzLift`, tensored cone feature
   `lorentzPsdAtom`, convergent cone-gated Taylor decomposition of `Real.exp`, and single-plane
   `ropeRotate` KATA vs. softmax relative attenuation.

## Main declarations

- `Papers.arxiv_2607_17419.expectedPowerSNR`, `Papers.arxiv_2607_17419.coeffPowerSNR`,
  `Papers.arxiv_2607_17419.IsIdeallyRetrievable`,
  `Papers.arxiv_2607_17419.IsIdeallyRetrievableCoeff`,
  `Papers.arxiv_2607_17419.isotropicGaussianTokenMeasure`,
  `Papers.arxiv_2607_17419.isotropicGaussianValueMeasure`,
  `Papers.arxiv_2607_17419.isotropicGaussianValues`,
  `Papers.arxiv_2607_17419.expectedPowerSNR_isotropicGaussian`,
  `Papers.arxiv_2607_17419.orthonormal_powerSNR_eq_coeffPowerSNR`.
- `Papers.arxiv_2607_17419.welchSqCorr`, `Papers.arxiv_2607_17419.psdRetrievalThreshold`,
  `Papers.arxiv_2607_17419.linear_welch_expectedPowerSNR`,
  `Papers.arxiv_2607_17419.linear_welch_retrievable_iff`,
  `Papers.arxiv_2607_17419.psd_welch_expectedPowerSNR`,
  `Papers.arxiv_2607_17419.psd_welch_retrievable_iff_threshold`,
  `Papers.arxiv_2607_17419.psdRetrievalThreshold_bounds`.
- `Papers.arxiv_2607_17419.softmaxWeights`, `Papers.arxiv_2607_17419.welchCorr`,
  `Papers.arxiv_2607_17419.softmax_welch_sharpening`,
  `Papers.arxiv_2607_17419.tendsto_softmax_welch_capacity`.
- `Papers.arxiv_2607_17419.tensorVec`, `Papers.arxiv_2607_17419.lorentzLift`,
  `Papers.arxiv_2607_17419.lorentzPsdAtom`,
  `Papers.arxiv_2607_17419.exp_taylor_cone_tsum`,
  `Papers.arxiv_2607_17419.exp_inner_cone_atom_tsum`,
  `Papers.arxiv_2607_17419.ropeRotate`,
  `Papers.arxiv_2607_17419.rope_kata_score_ratio`,
  `Papers.arxiv_2607_17419.rope_softmax_attenuation`.

## Source correspondence

Formalizes `arXiv:2607.17419v1`:
- `sections/03_expressivity.tex`:
  `expectedPowerSNR`, `coeffPowerSNR`, `IsIdeallyRetrievable`, `isotropicGaussianValueMeasure`,
  `isotropicGaussianValues`, `expectedPowerSNR_of_uncorrelated_unit_values`,
  `expectedPowerSNR_isotropicGaussian`, `orthonormal_powerSNR_eq_coeffPowerSNR`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`: `welchSqCorr`,
  `psdRetrievalThreshold`,
  `linear_welch_expectedPowerSNR`, `linear_welch_retrievable_iff`, `psd_welch_expectedPowerSNR`,
  `psd_welch_retrievable_iff_quadratic`, `psd_welch_retrievable_iff_threshold`,
  `psdRetrievalThreshold_bounds`.
- `sections/03_expressivity.tex` & `sections/99_appendix.tex`:
  `softmaxWeights`, `welchCorr`, `softmaxWeights_shift_invariant`,
  `coeffPowerSNR_softmaxWeights`, `softmax_welch_expectedPowerSNR`,
  `softmax_welch_retrievable_iff`, `tendsto_softmax_welch_capacity`,
  `softmax_welch_required_inv_temp_iff`, `softmax_welch_sharpening`.
- `sections/99_appendix.tex`: `tensorVec`, `inner_tensorVec`,
  `even_monomial_eq_inner_outerSelf_tensorVec`, `odd_monomial_antipodal_neg`, `lorentzLift`,
  `lorentzPsdAtom`, `inner_lorentzPsdAtom`, `summable_taylor_lorentz_psd`,
  `summable_taylor_even_psd`, `exp_taylor_cone_tsum`, `exp_inner_cone_atom_tsum`.
- `sections/05_experiments.tex` (RoPE single-plane attenuation): `ropeRotate`, `norm_ropeRotate`,
  `inner_ropeRotate_unit`, `rope_kata_score_ratio`, `rope_softmax_attenuation`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2607_17419

open MeasureTheory ProbabilityTheory Filter
open scoped RealInnerProductSpace Topology NNReal

/-! ### Probabilistic and deterministic power signal-to-noise ratio -/

/-- Expected power signal-to-noise ratio of a linear readout `∑ j, a j • V j ω` at matched token
index `star`, defined as the ratio of expected matched-token value power to expected aggregate
distractor value power under `μ`. -/
noncomputable def expectedPowerSNR {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v)) : ℝ :=
  (∫ ω, ‖a star • V star ω‖ ^ 2 ∂μ) /
    (∫ ω, ‖∑ j ∈ Finset.univ.erase star, a j • V j ω‖ ^ 2 ∂μ)

lemma expectedPowerSNR_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} :
    expectedPowerSNR μ (T := T) (d_v := d_v) = fun a star V ↦
      (∫ ω, ‖a star • V star ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖∑ j ∈ Finset.univ.erase star, a j • V j ω‖ ^ 2 ∂μ) := rfl

@[simp, grind =]
lemma expectedPowerSNR_apply {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v)) :
    expectedPowerSNR μ a star V =
      (∫ ω, ‖a star • V star ω‖ ^ 2 ∂μ) /
        (∫ ω, ‖∑ j ∈ Finset.univ.erase star, a j • V j ω‖ ^ 2 ∂μ) := rfl

/-- Closed-form coefficient power signal-to-noise ratio `|a star| ^ 2 / ∑_{j ≠ star} |a j| ^ 2`
associated with attention weights `a : Fin T → ℝ` at matched index `star`. -/
noncomputable def coeffPowerSNR {T : ℕ} (a : Fin T → ℝ) (star : Fin T) : ℝ :=
  |a star| ^ 2 / ∑ j ∈ Finset.univ.erase star, |a j| ^ 2

lemma coeffPowerSNR_def {T : ℕ} :
    coeffPowerSNR (T := T) = fun a star ↦
      |a star| ^ 2 / ∑ j ∈ Finset.univ.erase star, |a j| ^ 2 := rfl

@[simp, grind =]
lemma coeffPowerSNR_apply {T : ℕ} (a : Fin T → ℝ) (star : Fin T) :
    coeffPowerSNR a star = |a star| ^ 2 / ∑ j ∈ Finset.univ.erase star, |a j| ^ 2 := rfl

/-- Probabilistic ideal retrievability predicate `1 < expectedPowerSNR μ a star V`, meaning that
the matched value carries strictly greater expected power than the aggregate distractors. -/
def IsIdeallyRetrievable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v)) : Prop :=
  1 < expectedPowerSNR μ a star V

lemma isIdeallyRetrievable_def {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v)) :
    IsIdeallyRetrievable μ a star V ↔ 1 < expectedPowerSNR μ a star V := .rfl

@[simp, grind =]
lemma isIdeallyRetrievable_iff {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω)
    {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v)) :
    IsIdeallyRetrievable μ a star V ↔ 1 < expectedPowerSNR μ a star V := .rfl

/-- Deterministic coefficient-level ideal retrievability predicate `1 < coeffPowerSNR a star`. -/
def IsIdeallyRetrievableCoeff {T : ℕ} (a : Fin T → ℝ) (star : Fin T) : Prop :=
  1 < coeffPowerSNR a star

lemma isIdeallyRetrievableCoeff_def {T : ℕ} (a : Fin T → ℝ) (star : Fin T) :
    IsIdeallyRetrievableCoeff a star ↔ 1 < coeffPowerSNR a star := .rfl

@[simp, grind =]
lemma isIdeallyRetrievableCoeff_iff {T : ℕ} (a : Fin T → ℝ) (star : Fin T) :
    IsIdeallyRetrievableCoeff a star ↔ 1 < coeffPowerSNR a star := .rfl

private lemma integrable_inner_of_integrable_norm_sq {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {X Y : Ω → E} (hX : AEStronglyMeasurable X μ) (hY : AEStronglyMeasurable Y μ)
    (hX2 : Integrable (fun ω ↦ ‖X ω‖ ^ 2) μ) (hY2 : Integrable (fun ω ↦ ‖Y ω‖ ^ 2) μ) :
    Integrable (fun ω ↦ ⟪X ω, Y ω⟫) μ := by
  refine (hX2.add hY2).mono' (hX.inner hY) (ae_of_all μ fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hcs : |⟪X ω, Y ω⟫| ≤ ‖X ω‖ * ‖Y ω‖ := abs_real_inner_le_norm (X ω) (Y ω)
  have ham : ‖X ω‖ * ‖Y ω‖ ≤ ‖X ω‖ ^ 2 + ‖Y ω‖ ^ 2 := by
    nlinarith [sq_nonneg (‖X ω‖ - ‖Y ω‖), norm_nonneg (X ω), norm_nonneg (Y ω)]
  exact hcs.trans ham

private lemma integral_norm_sum_smul_sq_of_uncorrelated {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T d_v : ℕ} (s : Finset (Fin T)) (a : Fin T → ℝ)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v))
    (hmeas : ∀ j, AEStronglyMeasurable (V j) μ)
    (hint : ∀ j, Integrable (fun ω ↦ ‖V j ω‖ ^ 2) μ)
    (hunit : ∀ j, ∫ ω, ‖V j ω‖ ^ 2 ∂μ = 1)
    (horth : ∀ j k, j ≠ k → ∫ ω, ⟪V j ω, V k ω⟫ ∂μ = 0) :
    ∫ ω, ‖∑ j ∈ s, a j • V j ω‖ ^ 2 ∂μ = ∑ j ∈ s, |a j| ^ 2 := by
  have hpoint : ∀ ω, ‖∑ j ∈ s, a j • V j ω‖ ^ 2 =
      ∑ j ∈ s, ∑ k ∈ s, (a j * a k) * ⟪V j ω, V k ω⟫ := fun ω ↦ by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [inner_sum]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [real_inner_smul_left, real_inner_smul_right]
    ring
  simp_rw [hpoint]
  rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun k _ ↦
    (integrable_inner_of_integrable_norm_sq (hmeas j) (hmeas k) (hint j) (hint k)).const_mul _]
  refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [integral_finsetSum _ fun k _ ↦
    (integrable_inner_of_integrable_norm_sq (hmeas j) (hmeas k) (hint j) (hint k)).const_mul _]
  rw [Finset.sum_eq_single j]
  · simp_rw [integral_const_mul, real_inner_self_eq_norm_sq, hunit j, mul_one, ← sq, sq_abs]
  · intro k _ hkj
    rw [integral_const_mul, horth j k hkj.symm, mul_zero]
  · intro hj'
    exact absurd hj hj'

/-- For any family of square-integrable, pairwise uncorrelated, unit-power random value vectors,
the expected power SNR equals the closed-form coefficient ratio `coeffPowerSNR a star`. -/
theorem expectedPowerSNR_of_uncorrelated_unit_values {Ω : Type*} [MeasurableSpace Ω]
    (μ : Measure Ω) {T d_v : ℕ} (a : Fin T → ℝ) (star : Fin T)
    (V : Fin T → Ω → EuclideanSpace ℝ (Fin d_v))
    (hmeas : ∀ j, AEStronglyMeasurable (V j) μ)
    (hint : ∀ j, Integrable (fun ω ↦ ‖V j ω‖ ^ 2) μ)
    (hunit : ∀ j, ∫ ω, ‖V j ω‖ ^ 2 ∂μ = 1)
    (horth : ∀ j k, j ≠ k → ∫ ω, ⟪V j ω, V k ω⟫ ∂μ = 0) :
    expectedPowerSNR μ a star V = coeffPowerSNR a star := by
  rw [expectedPowerSNR_apply, coeffPowerSNR_apply]
  have hnum : ∫ ω, ‖a star • V star ω‖ ^ 2 ∂μ = |a star| ^ 2 := by
    have hpt : (fun ω ↦ ‖a star • V star ω‖ ^ 2) = fun ω ↦ |a star| ^ 2 * ‖V star ω‖ ^ 2 := by
      ext ω
      rw [norm_smul, Real.norm_eq_abs, mul_pow]
    rw [hpt, integral_const_mul, hunit star, mul_one]
  rw [hnum,
    integral_norm_sum_smul_sq_of_uncorrelated μ (Finset.univ.erase star) a V hmeas hint hunit horth]

/-- Single-token isotropic Gaussian measure on `Fin d_v → ℝ` with i.i.d. coordinates
`𝒩(0, 1 / d_v)`. -/
noncomputable def isotropicGaussianTokenMeasure (d_v : ℕ) : Measure (Fin d_v → ℝ) :=
  Measure.pi fun _ : Fin d_v ↦ gaussianReal 0 ⟨1 / (d_v : ℝ), by positivity⟩

lemma isotropicGaussianTokenMeasure_def (d_v : ℕ) :
    isotropicGaussianTokenMeasure d_v =
      Measure.pi fun _ : Fin d_v ↦ gaussianReal 0 ⟨1 / (d_v : ℝ), by positivity⟩ := rfl

/-- `isotropicGaussianTokenMeasure d_v` is a probability measure for every `d_v`. -/
instance instIsProbabilityMeasureIsotropicGaussianTokenMeasure (d_v : ℕ) :
    IsProbabilityMeasure (isotropicGaussianTokenMeasure d_v) :=
  @Measure.pi.instIsProbabilityMeasure (Fin d_v) (fun _ ↦ ℝ) _ _
    (fun _ ↦ gaussianReal 0 ⟨1 / (d_v : ℝ), by positivity⟩)
    (fun _ ↦ instIsProbabilityMeasureGaussianReal _ _)

/-- Product measure on `Fin T → Fin d_v → ℝ` modeling `T` independent isotropic Gaussian value
vectors with distribution `𝒩(0, I_{d_v} / d_v)` (coordinate variance `1 / d_v`). -/
noncomputable def isotropicGaussianValueMeasure (T d_v : ℕ) : Measure (Fin T → Fin d_v → ℝ) :=
  Measure.pi fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v

lemma isotropicGaussianValueMeasure_def (T d_v : ℕ) :
    isotropicGaussianValueMeasure T d_v =
      Measure.pi fun _ : Fin T ↦
        Measure.pi fun _ : Fin d_v ↦ gaussianReal 0 ⟨1 / (d_v : ℝ), by positivity⟩ := rfl

/-- Canonical random value vectors `V_j(ω) ∈ ℝ^{d_v}` on the sample space `Fin T → Fin d_v → ℝ`. -/
noncomputable def isotropicGaussianValues (T d_v : ℕ) (j : Fin T)
    (ω : Fin T → Fin d_v → ℝ) : EuclideanSpace ℝ (Fin d_v) :=
  WithLp.toLp 2 (ω j)

lemma isotropicGaussianValues_def (T d_v : ℕ) :
    isotropicGaussianValues T d_v = fun j ω ↦ WithLp.toLp 2 (ω j) := rfl

@[simp, grind =]
lemma isotropicGaussianValues_apply (T d_v : ℕ) (j : Fin T) (ω : Fin T → Fin d_v → ℝ)
    (c : Fin d_v) :
    (isotropicGaussianValues T d_v j ω).ofLp c = ω j c := rfl

/-- The product isotropic Gaussian value distribution is a probability measure for all `T, d_v`. -/
instance instIsProbabilityMeasureIsotropicGaussianValueMeasure (T d_v : ℕ) :
    IsProbabilityMeasure (isotropicGaussianValueMeasure T d_v) :=
  @Measure.pi.instIsProbabilityMeasure (Fin T) (fun _ ↦ Fin d_v → ℝ) _ _
    (fun _ ↦ isotropicGaussianTokenMeasure d_v)
    (fun _ ↦ instIsProbabilityMeasureIsotropicGaussianTokenMeasure d_v)

private lemma integrable_coord_sq_isotropicGaussian (T d_v : ℕ) (j : Fin T) (c : Fin d_v) :
    Integrable (fun ω : Fin T → Fin d_v → ℝ ↦ (ω j c) ^ 2)
      (isotropicGaussianValueMeasure T d_v) := by
  let v : ℝ≥0 := ⟨1 / (d_v : ℝ), by positivity⟩
  have h1 : Integrable (fun u : ℝ ↦ u ^ 2) (gaussianReal 0 v) := by
    simpa [Real.norm_eq_abs, sq_abs] using (memLp_id_gaussianReal (μ := 0) (v := v) 2).integrable_sq
  have h2 : Integrable (fun x : Fin d_v → ℝ ↦ (x c) ^ 2) (isotropicGaussianTokenMeasure d_v) := by
    rw [isotropicGaussianTokenMeasure_def]
    exact integrable_comp_eval (μ := fun _ : Fin d_v ↦ gaussianReal 0 v) (i := c)
      (f := fun u : ℝ ↦ u ^ 2) h1
  exact integrable_comp_eval (μ := fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v) (i := j)
    (f := fun x : Fin d_v → ℝ ↦ (x c) ^ 2) h2

/-- Each isotropic Gaussian value vector `v_j ~ 𝒩(0, I_{d_v} / d_v)` has square-integrable
Euclidean norm under `isotropicGaussianValueMeasure T d_v`. -/
theorem integrable_norm_sq_isotropicGaussianValues (T d_v : ℕ) (j : Fin T) :
    Integrable (fun ω ↦ ‖isotropicGaussianValues T d_v j ω‖ ^ 2)
      (isotropicGaussianValueMeasure T d_v) := by
  have hpt : (fun ω ↦ ‖isotropicGaussianValues T d_v j ω‖ ^ 2) =
      fun ω : Fin T → Fin d_v → ℝ ↦ ∑ c : Fin d_v, (ω j c) ^ 2 := by
    ext ω
    simp [EuclideanSpace.norm_sq_eq, isotropicGaussianValues_apply, Real.norm_eq_abs, sq_abs]
  rw [hpt]
  exact integrable_finsetSum _ fun c _ ↦ integrable_coord_sq_isotropicGaussian T d_v j c

/-- For `1 ≤ d_v`, each isotropic Gaussian value vector `v_j ~ 𝒩(0, I_{d_v} / d_v)` has unit
expected squared Euclidean norm `𝔼 ‖v_j‖² = 1`. -/
theorem integral_norm_sq_isotropicGaussianValues {T d_v : ℕ} (hd : 1 ≤ d_v) (j : Fin T) :
    ∫ ω, ‖isotropicGaussianValues T d_v j ω‖ ^ 2 ∂isotropicGaussianValueMeasure T d_v = 1 := by
  let v : ℝ≥0 := ⟨1 / (d_v : ℝ), by positivity⟩
  have hpt : (fun ω ↦ ‖isotropicGaussianValues T d_v j ω‖ ^ 2) =
      fun ω : Fin T → Fin d_v → ℝ ↦ ∑ c : Fin d_v, (ω j c) ^ 2 := by
    ext ω
    simp [EuclideanSpace.norm_sq_eq, isotropicGaussianValues_apply, Real.norm_eq_abs, sq_abs]
  rw [hpt, integral_finsetSum _ fun c _ ↦ integrable_coord_sq_isotropicGaussian T d_v j c]
  have hcoord : ∀ c : Fin d_v,
      ∫ ω, (ω j c) ^ 2 ∂isotropicGaussianValueMeasure T d_v = 1 / (d_v : ℝ) := fun c ↦ by
    change ∫ ω, (ω j c) ^ 2 ∂(Measure.pi fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v) =
      1 / (d_v : ℝ)
    rw [integral_comp_eval (μ := fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v) (i := j)
      (f := fun x : Fin d_v → ℝ ↦ (x c) ^ 2)
      (((continuous_pow 2).comp (continuous_apply c)).aestronglyMeasurable)]
    rw [isotropicGaussianTokenMeasure_def,
      integral_comp_eval (μ := fun _ : Fin d_v ↦ gaussianReal 0 v) (i := c)
        (f := fun u : ℝ ↦ u ^ 2) ((continuous_pow 2).aestronglyMeasurable)]
    rw [TauCeti.Probability.integral_sq_gaussianReal 0 v]
    change 1 / (d_v : ℝ) + 0 ^ 2 = 1 / (d_v : ℝ)
    ring
  simp_rw [hcoord, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d_v : ℝ) ≠ 0 := by positivity
  field_simp [hd0]

/-- Distinct isotropic Gaussian value vectors `v_j, v_k` (`j ≠ k`) have vanishing expected inner
product `𝔼 ⟪v_j, v_k⟫ = 0`. -/
theorem integral_inner_isotropicGaussianValues_of_ne {T d_v : ℕ} {j k : Fin T} (hjk : j ≠ k) :
    ∫ ω, ⟪isotropicGaussianValues T d_v j ω, isotropicGaussianValues T d_v k ω⟫
      ∂isotropicGaussianValueMeasure T d_v = 0 := by
  let v : ℝ≥0 := ⟨1 / (d_v : ℝ), by positivity⟩
  have hpt : (fun ω ↦ ⟪isotropicGaussianValues T d_v j ω, isotropicGaussianValues T d_v k ω⟫) =
      fun ω : Fin T → Fin d_v → ℝ ↦ ∑ c : Fin d_v, ω j c * ω k c := by
    ext ω
    simp [PiLp.inner_apply, isotropicGaussianValues_apply, mul_comm]
  have hint_prod : ∀ c : Fin d_v, Integrable (fun ω : Fin T → Fin d_v → ℝ ↦ ω j c * ω k c)
      (isotropicGaussianValueMeasure T d_v) := fun c ↦ by
    refine ((integrable_coord_sq_isotropicGaussian T d_v j c).add
      (integrable_coord_sq_isotropicGaussian T d_v k c)).mono'
      (by fun_prop : Continuous fun ω : Fin T → Fin d_v → ℝ ↦ ω j c * ω k c).aestronglyMeasurable
      (ae_of_all _ fun ω ↦ ?_)
    rw [Real.norm_eq_abs, Pi.add_apply]
    refine abs_le.mpr ⟨by nlinarith [sq_nonneg (ω j c + ω k c)],
      by nlinarith [sq_nonneg (ω j c - ω k c)]⟩
  rw [hpt, integral_finsetSum _ fun c _ ↦ hint_prod c]
  refine Finset.sum_eq_zero fun c _ ↦ ?_
  have hindep_all : iIndepFun (fun (i : Fin T) (ω : Fin T → Fin d_v → ℝ) ↦ ω i c)
      (isotropicGaussianValueMeasure T d_v) :=
    iIndepFun_pi (μ := fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v)
      fun _ ↦ (measurable_pi_apply c).aemeasurable
  have hindep : IndepFun (fun ω : Fin T → Fin d_v → ℝ ↦ ω j c)
      (fun ω : Fin T → Fin d_v → ℝ ↦ ω k c) (isotropicGaussianValueMeasure T d_v) :=
    hindep_all.indepFun hjk
  rw [hindep.integral_fun_mul_eq_mul_integral
    (by fun_prop : Continuous fun ω : Fin T → Fin d_v → ℝ ↦ ω j c).aestronglyMeasurable
    (by fun_prop : Continuous fun ω : Fin T → Fin d_v → ℝ ↦ ω k c).aestronglyMeasurable]
  have hmean : ∫ ω, ω j c ∂isotropicGaussianValueMeasure T d_v = 0 := by
    change ∫ ω, ω j c ∂(Measure.pi fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v) = 0
    rw [integral_comp_eval (μ := fun _ : Fin T ↦ isotropicGaussianTokenMeasure d_v) (i := j)
      (f := fun x : Fin d_v → ℝ ↦ x c) (continuous_apply c).aestronglyMeasurable]
    rw [isotropicGaussianTokenMeasure_def,
      integral_comp_eval (μ := fun _ : Fin d_v ↦ gaussianReal 0 v) (i := c)
        (f := fun u : ℝ ↦ u) continuous_id.aestronglyMeasurable]
    exact integral_id_gaussianReal
  rw [hmean, zero_mul]

/-- Under the independent isotropic Gaussian value model `v_j ~ 𝒩(0, I_{d_v} / d_v)` with
`1 ≤ d_v`, the probabilistic power SNR equals `|a star| ^ 2 / ∑_{j ≠ star} |a j| ^ 2`. -/
theorem expectedPowerSNR_isotropicGaussian {T d_v : ℕ} (hd : 1 ≤ d_v) (a : Fin T → ℝ)
    (star : Fin T) :
    expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a star
      (isotropicGaussianValues T d_v) = coeffPowerSNR a star := by
  refine expectedPowerSNR_of_uncorrelated_unit_values (isotropicGaussianValueMeasure T d_v) a star
    (isotropicGaussianValues T d_v)
    (fun j ↦ ((PiLp.continuous_toLp 2 fun _ : Fin d_v ↦ ℝ).comp
      (continuous_apply j)).aestronglyMeasurable)
    (integrable_norm_sq_isotropicGaussianValues T d_v)
    (integral_norm_sq_isotropicGaussianValues hd)
    fun _ _ hjk ↦ integral_inner_isotropicGaussianValues_of_ne hjk

/-- Under `isotropicGaussianValueMeasure T d_v` with `1 ≤ d_v`, probabilistic ideal retrievability
is equivalent to `IsIdeallyRetrievableCoeff a star`. -/
theorem isIdeallyRetrievable_isotropicGaussian_iff {T d_v : ℕ} (hd : 1 ≤ d_v) (a : Fin T → ℝ)
    (star : Fin T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) a star
      (isotropicGaussianValues T d_v) ↔ IsIdeallyRetrievableCoeff a star := by
  rw [isIdeallyRetrievable_iff, isIdeallyRetrievableCoeff_iff,
    expectedPowerSNR_isotropicGaussian hd]

/-- Deterministic orthonormal value vectors `v : Fin T → ℝ^{d_v}` produce the exact same power
signal-to-noise ratio `coeffPowerSNR a star` as the isotropic Gaussian value expectation. -/
theorem orthonormal_powerSNR_eq_coeffPowerSNR {T d_v : ℕ} {v : Fin T → EuclideanSpace ℝ (Fin d_v)}
    (hv : Orthonormal ℝ v) (a : Fin T → ℝ) (star : Fin T) :
    ‖a star • v star‖ ^ 2 / ‖∑ j ∈ Finset.univ.erase star, a j • v j‖ ^ 2 =
      coeffPowerSNR a star := by
  rw [coeffPowerSNR_apply]
  have hnum : ‖a star • v star‖ ^ 2 = |a star| ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, hv.1 star, mul_one]
  have hden : ‖∑ j ∈ Finset.univ.erase star, a j • v j‖ ^ 2 =
      ∑ j ∈ Finset.univ.erase star, |a j| ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    refine Finset.sum_congr rfl fun j hj ↦ ?_
    rw [inner_sum, Finset.sum_eq_single j]
    · rw [real_inner_smul_left, real_inner_smul_right, real_inner_self_eq_norm_sq, hv.1 j,
        one_pow, mul_one, ← sq, sq_abs]
    · intro k _ hkj
      rw [real_inner_smul_left, real_inner_smul_right, hv.2 hkj.symm, mul_zero, mul_zero]
    · intro hj'
      exact absurd hj hj'
  rw [hnum, hden]

/-- When `T ≤ d_v`, there exists an orthonormal value family
`v : Fin T → EuclideanSpace ℝ (Fin d_v)` realizing the deterministic power SNR identity. -/
theorem exists_orthonormal_values {T d_v : ℕ} (hTd : T ≤ d_v) :
    ∃ v : Fin T → EuclideanSpace ℝ (Fin d_v), Orthonormal ℝ v := by
  refine ⟨fun j ↦ EuclideanSpace.single ⟨j.1, lt_of_lt_of_le j.2 hTd⟩ 1, ?_⟩
  refine ⟨fun j ↦ by simp, fun {i j} hij ↦ ?_⟩
  have hij' : (⟨i.1, lt_of_lt_of_le i.2 hTd⟩ : Fin d_v) ≠ ⟨j.1, lt_of_lt_of_le j.2 hTd⟩ := by
    intro h
    exact hij (Fin.ext (Fin.mk.inj h))
  dsimp only
  simp [EuclideanSpace.inner_single_right, hij'.symm]

/-! ### Idealized Welch-scale retrieval for linear and rank-one PSD readouts -/

/-- Squared Welch interference `(T - p) / (p * (T - 1))` for `T` unit vectors in ambient feature
dimension `p`. -/
noncomputable def welchSqCorr (p T : ℕ) : ℝ :=
  ((T : ℝ) - p) / ((p : ℝ) * ((T : ℝ) - 1))

lemma welchSqCorr_def :
    welchSqCorr = fun p T : ℕ ↦ ((T : ℝ) - p) / ((p : ℝ) * ((T : ℝ) - 1)) := rfl

@[simp, grind =]
lemma welchSqCorr_apply (p T : ℕ) :
    welchSqCorr p T = ((T : ℝ) - p) / ((p : ℝ) * ((T : ℝ) - 1)) := rfl

/-- For `2 ≤ p` and `p < T`, the squared Welch correlation `welchSqCorr p T` is strictly
positive. -/
theorem welchSqCorr_pos {p T : ℕ} (hp : 2 ≤ p) (hT : p < T) : 0 < welchSqCorr p T := by
  rw [welchSqCorr_apply]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  refine div_pos (by linarith) (mul_pos (by linarith) (by linarith))

/-- For `2 ≤ p` and `p < T`, `welchSqCorr p T < 1 / p` and `1 / p < 1`. -/
theorem welchSqCorr_lt_one_div_and_one {p T : ℕ} (hp : 2 ≤ p) (hT : p < T) :
    welchSqCorr p T < 1 / (p : ℝ) ∧ 1 / (p : ℝ) < 1 := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  refine ⟨?_, ?_⟩
  · rw [welchSqCorr_apply, div_lt_div_iff₀ (by nlinarith) (by linarith)]
    nlinarith
  · rw [div_lt_iff₀ (by linarith)]
    linarith

/-- For `2 ≤ p` and `p < T`, `welchSqCorr p T < 1`. -/
theorem welchSqCorr_lt_one {p T : ℕ} (hp : 2 ≤ p) (hT : p < T) : welchSqCorr p T < 1 :=
  (welchSqCorr_lt_one_div_and_one hp hT).1.trans (welchSqCorr_lt_one_div_and_one hp hT).2

private lemma card_erase_star_cast {T : ℕ} (hT : 1 ≤ T) (star : Fin T) :
    ((Finset.univ.erase star).card : ℝ) = (T : ℝ) - 1 := by
  rw [Finset.card_erase_of_mem (Finset.mem_univ star), Finset.card_univ, Fintype.card_fin,
    Nat.cast_sub hT, Nat.cast_one]

/-- Idealized Welch-scale retrieval for linear attention: when `|a star| = 1` and all `T - 1`
distractors have squared correlation `a j ^ 2 = welchSqCorr p T`, the expected power SNR equals
both `1 / ((T - 1) * welchSqCorr p T)` and `p / (T - p)`. -/
theorem linear_welch_expectedPowerSNR {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    {a : Fin T → ℝ} {star : Fin T} (hstar : |a star| = 1)
    (hdist : ∀ j, j ≠ star → a j ^ 2 = welchSqCorr p T) :
    expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a star (isotropicGaussianValues T d_v) =
        1 / (((T : ℝ) - 1) * welchSqCorr p T) ∧
      expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a star
        (isotropicGaussianValues T d_v) = (p : ℝ) / ((T : ℝ) - p) := by
  have hT1 : 1 ≤ T := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ j ∈ Finset.univ.erase star, |a j| ^ 2 = ((T : ℝ) - 1) * welchSqCorr p T := by
    have hcongr : ∑ j ∈ Finset.univ.erase star, |a j| ^ 2 =
        ∑ _j ∈ Finset.univ.erase star, welchSqCorr p T :=
      Finset.sum_congr rfl fun j hj ↦ by rw [sq_abs, hdist j (Finset.mem_erase.mp hj).1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_star_cast hT1 star]
  have hfirst :
      expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a star
        (isotropicGaussianValues T d_v) = 1 / (((T : ℝ) - 1) * welchSqCorr p T) := by
    rw [expectedPowerSNR_isotropicGaussian hd, coeffPowerSNR_apply, hstar, one_pow, hsum]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, welchSqCorr_apply]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hTm1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hTmp : (T : ℝ) - p ≠ 0 := by linarith
  field_simp [hp0, hTm1, hTmp]

/-- Linear attention at the Welch scale is ideally retrievable (`pSNR > 1`) if and only if
`T < 2 * p`. -/
theorem linear_welch_retrievable_iff {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    {a : Fin T → ℝ} {star : Fin T} (hstar : |a star| = 1)
    (hdist : ∀ j, j ≠ star → a j ^ 2 = welchSqCorr p T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) a star
      (isotropicGaussianValues T d_v) ↔ T < 2 * p := by
  rw [isIdeallyRetrievable_iff, (linear_welch_expectedPowerSNR hp hT hd hstar hdist).2]
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  rw [one_lt_div (by linarith)]
  constructor
  · intro h
    have h' : (T : ℝ) < (2 * p : ℕ) := by push_cast; linarith
    exact_mod_cast h'
  · intro h
    have h' : (T : ℝ) < 2 * (p : ℝ) := by exact_mod_cast h
    linarith

/-- Idealized Welch-scale retrieval for rank-one PSD attention: when `a_psd star = 1` and all
`T - 1` distractors have score `a_psd j = welchSqCorr p T`, the expected power SNR equals both
`1 / ((T - 1) * welchSqCorr p T ^ 2)` and `p ^ 2 * (T - 1) / (T - p) ^ 2`. -/
theorem psd_welch_expectedPowerSNR {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    {a_psd : Fin T → ℝ} {star : Fin T} (hstar : a_psd star = 1)
    (hdist : ∀ j, j ≠ star → a_psd j = welchSqCorr p T) :
    expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a_psd star
        (isotropicGaussianValues T d_v) = 1 / (((T : ℝ) - 1) * welchSqCorr p T ^ 2) ∧
      expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a_psd star
        (isotropicGaussianValues T d_v) = (p : ℝ) ^ 2 * ((T : ℝ) - 1) / ((T : ℝ) - p) ^ 2 := by
  have hT1 : 1 ≤ T := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  have hsum : ∑ j ∈ Finset.univ.erase star, |a_psd j| ^ 2 =
      ((T : ℝ) - 1) * welchSqCorr p T ^ 2 := by
    have hcongr : ∑ j ∈ Finset.univ.erase star, |a_psd j| ^ 2 =
        ∑ _j ∈ Finset.univ.erase star, welchSqCorr p T ^ 2 :=
      Finset.sum_congr rfl fun j hj ↦ by rw [sq_abs, hdist j (Finset.mem_erase.mp hj).1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_star_cast hT1 star]
  have hfirst :
      expectedPowerSNR (isotropicGaussianValueMeasure T d_v) a_psd star
        (isotropicGaussianValues T d_v) = 1 / (((T : ℝ) - 1) * welchSqCorr p T ^ 2) := by
    rw [expectedPowerSNR_isotropicGaussian hd, coeffPowerSNR_apply, hstar, abs_one, one_pow, hsum]
  refine ⟨hfirst, ?_⟩
  rw [hfirst, welchSqCorr_apply]
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hTm1 : (T : ℝ) - 1 ≠ 0 := by linarith
  have hTmp : (T : ℝ) - p ≠ 0 := by linarith
  field_simp [hp0, hTm1, hTmp]

/-- Rank-one PSD attention at the Welch scale satisfies `pSNR > 1` if and only if
`T ^ 2 - (p ^ 2 + 2 * p) * T + 2 * p ^ 2 < 0`. -/
theorem psd_welch_retrievable_iff_quadratic {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    {a_psd : Fin T → ℝ} {star : Fin T} (hstar : a_psd star = 1)
    (hdist : ∀ j, j ≠ star → a_psd j = welchSqCorr p T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) a_psd star
      (isotropicGaussianValues T d_v) ↔
      (T : ℝ) ^ 2 - ((p : ℝ) ^ 2 + 2 * p) * T + 2 * (p : ℝ) ^ 2 < 0 := by
  rw [isIdeallyRetrievable_iff, (psd_welch_expectedPowerSNR hp hT hd hstar hdist).2]
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  rw [one_lt_div (sq_pos_of_pos (by linarith))]
  constructor <;> intro h <;> nlinarith

/-- Exact upper root `((p ^ 2 + 2 * p) + p * √(p ^ 2 + 4 * p - 4)) / 2` of the Welch-scale
rank-one PSD unit-SNR quadratic `T ^ 2 - (p ^ 2 + 2 * p) * T + 2 * p ^ 2 = 0`. -/
noncomputable def psdRetrievalThreshold (p : ℕ) : ℝ :=
  ((p : ℝ) ^ 2 + 2 * p + p * √((p : ℝ) ^ 2 + 4 * p - 4)) / 2

lemma psdRetrievalThreshold_def :
    psdRetrievalThreshold = fun p : ℕ ↦
      ((p : ℝ) ^ 2 + 2 * p + p * √((p : ℝ) ^ 2 + 4 * p - 4)) / 2 := rfl

@[simp, grind =]
lemma psdRetrievalThreshold_apply (p : ℕ) :
    psdRetrievalThreshold p =
      ((p : ℝ) ^ 2 + 2 * p + p * √((p : ℝ) ^ 2 + 4 * p - 4)) / 2 := rfl

/-- For `2 ≤ p` and `p < T`, rank-one PSD attention at the Welch scale is ideally retrievable if
and only if `(T : ℝ) < psdRetrievalThreshold p`. -/
theorem psd_welch_retrievable_iff_threshold {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    {a_psd : Fin T → ℝ} {star : Fin T} (hstar : a_psd star = 1)
    (hdist : ∀ j, j ≠ star → a_psd j = welchSqCorr p T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) a_psd star
      (isotropicGaussianValues T d_v) ↔ (T : ℝ) < psdRetrievalThreshold p := by
  rw [psd_welch_retrievable_iff_quadratic hp hT hd hstar hdist, psdRetrievalThreshold_apply]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  set s := √((p : ℝ) ^ 2 + 4 * p - 4)
  have hdisc : 0 ≤ (p : ℝ) ^ 2 + 4 * p - 4 := by nlinarith
  have hs_sq : s ^ 2 = (p : ℝ) ^ 2 + 4 * p - 4 := Real.sq_sqrt hdisc
  have hfac : (T : ℝ) ^ 2 - ((p : ℝ) ^ 2 + 2 * p) * T + 2 * (p : ℝ) ^ 2 =
      ((T : ℝ) - ((p : ℝ) ^ 2 + 2 * p - p * s) / 2) *
        ((T : ℝ) - ((p : ℝ) ^ 2 + 2 * p + p * s) / 2) := by
    nlinarith [hs_sq]
  have hp_lt_s : (p : ℝ) < s :=
    lt_of_pow_lt_pow_left₀ 2 (Real.sqrt_nonneg _) (by nlinarith [hs_sq])
  have hr1_lt_T : 0 < (T : ℝ) - ((p : ℝ) ^ 2 + 2 * p - p * s) / 2 := by
    nlinarith [hp_lt_s]
  rw [hfac, mul_neg_iff]
  constructor
  · rintro (⟨_, h2⟩ | ⟨h1, _⟩) <;> linarith
  · intro h2
    exact Or.inl ⟨hr1_lt_T, by linarith⟩

/-- Sharp `Θ(p²)` sandwich `p ^ 2 + 2 * p - 2 < psdRetrievalThreshold p < p ^ 2 + 2 * p - 2 + 4 / p`
for every `2 ≤ p`, establishing the asymptotic expansion `p ^ 2 + 2 * p - 2 + O(p⁻¹)`. -/
theorem psdRetrievalThreshold_bounds {p : ℕ} (hp : 2 ≤ p) :
    (p : ℝ) ^ 2 + 2 * p - 2 < psdRetrievalThreshold p ∧
      psdRetrievalThreshold p < (p : ℝ) ^ 2 + 2 * p - 2 + 4 / (p : ℝ) := by
  rw [psdRetrievalThreshold_apply]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  set x : ℝ := (p : ℝ)
  set s := √(x ^ 2 + 4 * x - 4)
  have hdisc : 0 ≤ x ^ 2 + 4 * x - 4 := by nlinarith
  have hs_sq : s ^ 2 = x ^ 2 + 4 * x - 4 := Real.sq_sqrt hdisc
  have hs_nonneg : 0 ≤ s := Real.sqrt_nonneg _
  have hx0 : 0 < x := by linarith
  refine ⟨?_, ?_⟩
  · suffices h : x ^ 2 + 2 * x - 4 < x * s by linarith
    have hsq : (x ^ 2 + 2 * x - 4) ^ 2 < (x * s) ^ 2 := by
      rw [mul_pow, hs_sq]
      nlinarith
    exact lt_of_pow_lt_pow_left₀ 2 (mul_nonneg hx0.le hs_nonneg) hsq
  · suffices h : x ^ 2 * s < x ^ 3 + 2 * x ^ 2 - 4 * x + 8 by
      have hdiv : x * s < x ^ 2 + 2 * x - 4 + 8 / x := by
        have heq : x ^ 2 + 2 * x - 4 + 8 / x = ((x ^ 2 + 2 * x - 4) * x + 8) / x := by
          field_simp [hx0.ne']
        rw [heq, lt_div_iff₀ hx0]
        nlinarith
      have h84 : 8 / x = 2 * (4 / x) := by ring
      linarith
    have hrhs_pos : 0 ≤ x ^ 3 + 2 * x ^ 2 - 4 * x + 8 := by
      nlinarith [sq_nonneg (x - 2)]
    have hsq : (x ^ 2 * s) ^ 2 < (x ^ 3 + 2 * x ^ 2 - 4 * x + 8) ^ 2 := by
      rw [mul_pow, hs_sq]
      nlinarith [sq_nonneg (x - 2), sq_nonneg x]
    exact lt_of_pow_lt_pow_left₀ 2 hrhs_pos hsq

/-! ### Softmax sharpening at the Welch scale -/

/-- Temperature-`τ` softmax attention weights `exp (z_j / τ) / ∑_l exp (z_l / τ)`. -/
noncomputable def softmaxWeights (τ : ℝ) {T : ℕ} (z : Fin T → ℝ) (j : Fin T) : ℝ :=
  Real.exp (z j / τ) / ∑ l : Fin T, Real.exp (z l / τ)

lemma softmaxWeights_def (τ : ℝ) {T : ℕ} :
    softmaxWeights τ (T := T) = fun z j ↦
      Real.exp (z j / τ) / ∑ l : Fin T, Real.exp (z l / τ) := rfl

@[simp, grind =]
lemma softmaxWeights_apply (τ : ℝ) {T : ℕ} (z : Fin T → ℝ) (j : Fin T) :
    softmaxWeights τ z j = Real.exp (z j / τ) / ∑ l : Fin T, Real.exp (z l / τ) := rfl

/-- Adding a common scalar bias `b` to every logit leaves `softmaxWeights τ` unchanged. -/
theorem softmaxWeights_shift_invariant (τ b : ℝ) {T : ℕ} (z : Fin T → ℝ) :
    softmaxWeights τ (fun j ↦ z j + b) = softmaxWeights τ z := by
  ext j
  simp only [softmaxWeights_apply, add_div, Real.exp_add, ← Finset.sum_mul]
  exact mul_div_mul_right _ _ (Real.exp_ne_zero (b / τ))

/-- Root-Welch correlation `μ* = √(welchSqCorr p T)` between a matched query and worst-case
Welch-scale distractors. -/
noncomputable def welchCorr (p T : ℕ) : ℝ :=
  √(welchSqCorr p T)

lemma welchCorr_def : welchCorr = fun p T : ℕ ↦ √(welchSqCorr p T) := rfl

@[simp, grind =]
lemma welchCorr_apply (p T : ℕ) : welchCorr p T = √(welchSqCorr p T) := rfl

/-- For `2 ≤ p` and `p < T`, `0 < welchCorr p T` and `welchCorr p T < 1`. -/
theorem welchCorr_pos_and_lt_one {p T : ℕ} (hp : 2 ≤ p) (hT : p < T) :
    0 < welchCorr p T ∧ welchCorr p T < 1 := by
  rw [welchCorr_apply]
  refine ⟨Real.sqrt_pos.mpr (welchSqCorr_pos hp hT), ?_⟩
  rw [← Real.sqrt_one]
  exact Real.sqrt_lt_sqrt (welchSqCorr_pos hp hT).le (welchSqCorr_lt_one hp hT)

/-- Partition-function cancellation in `coeffPowerSNR`: the common softmax denominator cancels,
leaving `exp (2 * z_star / τ) / ∑_{j ≠ star} exp (2 * z_j / τ)`. -/
theorem coeffPowerSNR_softmaxWeights (τ : ℝ) {T : ℕ} (z : Fin T → ℝ) (star : Fin T) :
    coeffPowerSNR (softmaxWeights τ z) star =
      Real.exp (2 * z star / τ) / ∑ j ∈ Finset.univ.erase star, Real.exp (2 * z j / τ) := by
  rw [coeffPowerSNR_apply]
  set Z : ℝ := ∑ l : Fin T, Real.exp (z l / τ)
  have hZ_pos : 0 < Z :=
    Finset.sum_pos (fun l _ ↦ Real.exp_pos _) ⟨star, Finset.mem_univ star⟩
  have hsq_exp : ∀ j : Fin T, |softmaxWeights τ z j| ^ 2 = Real.exp (2 * z j / τ) / Z ^ 2 :=
    fun j ↦ by
      rw [softmaxWeights_apply, sq_abs, div_pow]
      congr 1
      rw [sq, ← Real.exp_add]
      congr 1
      ring
  simp_rw [hsq_exp, ← Finset.sum_div]
  exact div_div_div_cancel_right₀ (pow_ne_zero 2 hZ_pos.ne') _ _

/-- Exact expected power SNR of temperature-`τ` softmax at the Welch scale with matched score `1`
and harmful distractor scores `+√(welchSqCorr p T)`. -/
theorem softmax_welch_expectedPowerSNR {p T d_v : ℕ} (hd : 1 ≤ d_v) (τ : ℝ)
    {z : Fin T → ℝ} {star : Fin T} (hT1 : 1 ≤ T) (hstar : z star = 1)
    (hdist : ∀ j, j ≠ star → z j = welchCorr p T) :
    expectedPowerSNR (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
      (isotropicGaussianValues T d_v) =
      Real.exp (2 * (1 - welchCorr p T) / τ) / ((T : ℝ) - 1) := by
  rw [expectedPowerSNR_isotropicGaussian hd, coeffPowerSNR_softmaxWeights, hstar]
  have hsum : ∑ j ∈ Finset.univ.erase star, Real.exp (2 * z j / τ) =
      ((T : ℝ) - 1) * Real.exp (2 * welchCorr p T / τ) := by
    have hcongr : ∑ j ∈ Finset.univ.erase star, Real.exp (2 * z j / τ) =
        ∑ _j ∈ Finset.univ.erase star, Real.exp (2 * welchCorr p T / τ) :=
      Finset.sum_congr rfl fun j hj ↦ by rw [hdist j (Finset.mem_erase.mp hj).1]
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_erase_star_cast hT1 star]
  rw [hsum, div_mul_eq_div_div_swap, ← Real.exp_sub]
  congr 2
  ring

/-- Ideal retrievability criterion for Welch-scale softmax: `pSNR_Soft > 1` holds if and only if
`T - 1 < exp (2 * (1 - √(welchSqCorr p T)) / τ)`. -/
theorem softmax_welch_retrievable_iff {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) (hd : 1 ≤ d_v)
    (τ : ℝ) {z : Fin T → ℝ} {star : Fin T} (hstar : z star = 1)
    (hdist : ∀ j, j ≠ star → z j = welchCorr p T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
      (isotropicGaussianValues T d_v) ↔
      (T : ℝ) - 1 < Real.exp (2 * (1 - welchCorr p T) / τ) := by
  have hT1 : 1 ≤ T := by omega
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  rw [isIdeallyRetrievable_iff, softmax_welch_expectedPowerSNR hd τ hT1 hstar hdist,
    one_lt_div (by linarith)]

/-- Asymptotic Welch-scale softmax capacity limit as `T → ∞`:
`1 + exp (2 * (1 - √(welchSqCorr p T)) / τ) → 1 + exp (2 * (1 - 1 / √p) / τ)`. -/
theorem tendsto_softmax_welch_capacity {p : ℕ} (hp : 2 ≤ p) (τ : ℝ) :
    Tendsto (fun T : ℕ ↦ 1 + Real.exp (2 * (1 - √(welchSqCorr p T)) / τ)) atTop
      (𝓝 (1 + Real.exp (2 * (1 - 1 / √(p : ℝ)) / τ))) := by
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : (p : ℝ) ≠ 0 := by linarith
  have hwelch : Tendsto (fun T : ℕ ↦ welchSqCorr p T) atTop (𝓝 (1 / (p : ℝ))) := by
    have hsub : Tendsto (fun T : ℕ ↦ (T : ℝ) - 1) atTop atTop :=
      tendsto_atTop_add_const_right atTop (-1 : ℝ) tendsto_natCast_atTop_atTop
    have hinv : Tendsto (fun T : ℕ ↦ ((T : ℝ) - 1)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hsub
    have haux0 : Tendsto (fun T : ℕ ↦ (1 / (p : ℝ)) * (1 - ((p : ℝ) - 1) * ((T : ℝ) - 1)⁻¹))
        atTop (𝓝 ((1 / (p : ℝ)) * (1 - ((p : ℝ) - 1) * 0))) :=
      (tendsto_const_nhds.sub (hinv.const_mul _)).const_mul _
    have haux : Tendsto (fun T : ℕ ↦ (1 / (p : ℝ)) * (1 - ((p : ℝ) - 1) * ((T : ℝ) - 1)⁻¹))
        atTop (𝓝 (1 / (p : ℝ))) := by
      simpa using haux0
    refine haux.congr' ?_
    filter_upwards [eventually_ge_atTop 2] with T hT2
    have hT2' : (2 : ℝ) ≤ T := by exact_mod_cast hT2
    have hTm1 : (T : ℝ) - 1 ≠ 0 := by linarith
    rw [welchSqCorr_apply]
    field_simp [hp0, hTm1]
    ring
  have hcont : Continuous (fun x : ℝ ↦ 1 + Real.exp (2 * (1 - √x) / τ)) := by fun_prop
  have hval : (1 + Real.exp (2 * (1 - √(1 / (p : ℝ))) / τ)) =
      1 + Real.exp (2 * (1 - 1 / √(p : ℝ)) / τ) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
  rw [← hval]
  exact (hcont.tendsto (1 / (p : ℝ))).comp hwelch

/-- Required inverse-temperature threshold at the Welch scale: for `2 ≤ p < T` and `0 < τ`,
ideal softmax retrievability holds iff `log (T - 1) / (2 * (1 - μ*)) < 1 / τ`. -/
theorem softmax_welch_required_inv_temp_iff {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) {τ : ℝ}
    (hτ : 0 < τ) (hd : 1 ≤ d_v) {z : Fin T → ℝ} {star : Fin T} (hstar : z star = 1)
    (hdist : ∀ j, j ≠ star → z j = welchCorr p T) :
    IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
      (isotropicGaussianValues T d_v) ↔
      Real.log ((T : ℝ) - 1) / (2 * (1 - welchCorr p T)) < 1 / τ := by
  rw [softmax_welch_retrievable_iff hp hT hd τ hstar hdist]
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have hT' : (p : ℝ) < T := by exact_mod_cast hT
  have hTm1_pos : 0 < (T : ℝ) - 1 := by linarith
  have hμ_lt : welchCorr p T < 1 := (welchCorr_pos_and_lt_one hp hT).2
  have hmargin : 0 < 2 * (1 - welchCorr p T) := by linarith
  rw [← Real.log_lt_iff_lt_exp hTm1_pos, div_lt_iff₀ hmargin]
  have hrw : (1 / τ) * (2 * (1 - welchCorr p T)) = 2 * (1 - welchCorr p T) / τ := by
    field_simp [hτ.ne']
  rw [hrw]

/-- Combined Welch-scale softmax sharpening characterization: exact `expectedPowerSNR`, exponential
sequence-length threshold, and logarithmic inverse-temperature scale. -/
theorem softmax_welch_sharpening {p T d_v : ℕ} (hp : 2 ≤ p) (hT : p < T) {τ : ℝ} (hτ : 0 < τ)
    (hd : 1 ≤ d_v) {z : Fin T → ℝ} {star : Fin T} (hstar : z star = 1)
    (hdist : ∀ j, j ≠ star → z j = welchCorr p T) :
    expectedPowerSNR (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
        (isotropicGaussianValues T d_v) =
        Real.exp (2 * (1 - welchCorr p T) / τ) / ((T : ℝ) - 1) ∧
      (IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
        (isotropicGaussianValues T d_v) ↔
        (T : ℝ) - 1 < Real.exp (2 * (1 - welchCorr p T) / τ)) ∧
      (IsIdeallyRetrievable (isotropicGaussianValueMeasure T d_v) (softmaxWeights τ z) star
        (isotropicGaussianValues T d_v) ↔
        Real.log ((T : ℝ) - 1) / (2 * (1 - welchCorr p T)) < 1 / τ) :=
  ⟨softmax_welch_expectedPowerSNR hd τ (by omega) hstar hdist,
    softmax_welch_retrievable_iff hp hT hd τ hstar hdist,
    softmax_welch_required_inv_temp_iff hp hT hτ hd hstar hdist⟩

/-! ### Softmax Taylor cone decomposition -/

/-- Vectorized `r`-fold Euclidean tensor power `vec(x^{⊗ r}) ∈ ℝ^{d^r}` indexed by tuples
`idx : Fin r → Fin d`. -/
noncomputable def tensorVec (r : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (Fin r → Fin d) :=
  WithLp.toLp 2 fun idx : Fin r → Fin d ↦ ∏ m : Fin r, x.ofLp (idx m)

lemma tensorVec_def (r : ℕ) {d : ℕ} :
    tensorVec r (d := d) = fun x ↦
      WithLp.toLp 2 fun idx : Fin r → Fin d ↦ ∏ m : Fin r, x.ofLp (idx m) := rfl

@[simp, grind =]
lemma tensorVec_apply (r : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) (idx : Fin r → Fin d) :
    (tensorVec r x).ofLp idx = ∏ m : Fin r, x.ofLp (idx m) := rfl

/-- The Euclidean inner product of `r`-fold tensor powers equals the `r`-th power of the base
inner product: `⟪tensorVec r q, tensorVec r k⟫ = ⟪q, k⟫ ^ r`. -/
theorem inner_tensorVec (r : ℕ) {d : ℕ} (q k : EuclideanSpace ℝ (Fin d)) :
    ⟪tensorVec r q, tensorVec r k⟫ = ⟪q, k⟫ ^ r := by
  simp only [PiLp.inner_apply, tensorVec_apply, RCLike.inner_apply, conj_trivial]
  rw [Finset.sum_pow', Fintype.piFinset_univ]
  refine Finset.sum_congr rfl fun idx _ ↦ ?_
  rw [← Finset.prod_mul_distrib]

/-- The Euclidean norm of `tensorVec r x` equals `‖x‖ ^ r`. -/
@[simp]
theorem norm_tensorVec (r : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    ‖tensorVec r x‖ = ‖x‖ ^ r := by
  have hsq : ‖tensorVec r x‖ ^ 2 = (‖x‖ ^ r) ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_tensorVec, real_inner_self_eq_norm_sq, ← pow_mul,
      mul_comm 2 r, pow_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (pow_nonneg (norm_nonneg _) r)).mp hsq

/-- Frobenius inner product of two rank-one symmetric outer products equals the squared Euclidean
inner product `⟪u, v⟫ ^ 2`. -/
theorem inner_outerSelf_outerSelf {n : Type*} [Fintype n] (u v : EuclideanSpace ℝ n) :
    ⟪Matrix.SymmFrobenius.outerSelf u, Matrix.SymmFrobenius.outerSelf v⟫ = ⟪u, v⟫ ^ 2 := by
  rw [Matrix.SymmFrobenius.inner_eq_sum]
  simp only [Matrix.SymmFrobenius.toMatrix_outerSelf_apply, PiLp.inner_apply, RCLike.inner_apply,
    conj_trivial, sq]
  calc ∑ i : n, ∑ j : n, u.ofLp i * u.ofLp j * (v.ofLp i * v.ofLp j)
    _ = ∑ i : n, ∑ j : n, (u.ofLp i * v.ofLp i) * (u.ofLp j * v.ofLp j) :=
        Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ by ring
    _ = (∑ i : n, u.ofLp i * v.ofLp i) * (∑ j : n, u.ofLp j * v.ofLp j) := by
        rw [Finset.sum_mul]
        exact Finset.sum_congr rfl fun i _ ↦ (Finset.mul_sum _ _ _).symm
    _ = (∑ i : n, v.ofLp i * u.ofLp i) * (∑ j : n, v.ofLp j * u.ofLp j) := by
        simp only [mul_comm]

/-- Every even Taylor monomial `⟪q, k⟫ ^ (2 * r)` factors as the Frobenius inner product of two
rank-one atoms in `ProperCone.psdCone (Fin r → Fin d)`. -/
theorem even_monomial_eq_inner_outerSelf_tensorVec (r : ℕ) {d : ℕ}
    (q k : EuclideanSpace ℝ (Fin d)) :
    ⟪q, k⟫ ^ (2 * r) =
      ⟪Matrix.SymmFrobenius.outerSelf (tensorVec r q),
        Matrix.SymmFrobenius.outerSelf (tensorVec r k)⟫ ∧
      Matrix.SymmFrobenius.outerSelf (tensorVec r q) ∈ ProperCone.psdCone (Fin r → Fin d) ∧
      Matrix.SymmFrobenius.outerSelf (tensorVec r k) ∈ ProperCone.psdCone (Fin r → Fin d) := by
  refine ⟨?_, ProperCone.outerSelf_mem_psdCone _, ProperCone.outerSelf_mem_psdCone _⟩
  rw [inner_outerSelf_outerSelf, inner_tensorVec, ← pow_mul, mul_comm]

/-- Odd Taylor monomials violate nonnegativity on the unit sphere: for any unit vector `q`, the
antipodal unit vector `k = -q` gives `⟪q, -q⟫ ^ (2 * r + 1) = -1 < 0`. -/
theorem odd_monomial_antipodal_neg (r : ℕ) {d : ℕ} {q : EuclideanSpace ℝ (Fin d)}
    (hq : ‖q‖ = 1) :
    ‖-q‖ = 1 ∧ ⟪q, -q⟫ ^ (2 * r + 1) = -1 ∧ ⟪q, -q⟫ ^ (2 * r + 1) < 0 := by
  have hinner : ⟪q, -q⟫ = -1 := by
    rw [inner_neg_right, real_inner_self_eq_norm_sq, hq, one_pow]
  have hpow : ⟪q, -q⟫ ^ (2 * r + 1) = -1 := by
    rw [hinner, Odd.neg_pow ⟨r, rfl⟩, one_pow]
  exact ⟨by rw [norm_neg, hq], hpow, by linarith⟩

/-- In any nontrivial dimension `1 ≤ d`, there exist unit vectors `q, k ∈ 𝕊^{d-1}` on which the
odd monomial `⟪q, k⟫ ^ (2 * r + 1)` evaluates to `-1 < 0`. -/
theorem exists_unit_odd_monomial_neg (r : ℕ) {d : ℕ} (hd : 1 ≤ d) :
    ∃ q k : EuclideanSpace ℝ (Fin d),
      ‖q‖ = 1 ∧ ‖k‖ = 1 ∧ ⟪q, k⟫ ^ (2 * r + 1) = -1 ∧ ⟪q, k⟫ ^ (2 * r + 1) < 0 := by
  let q : EuclideanSpace ℝ (Fin d) := EuclideanSpace.single ⟨0, hd⟩ 1
  have hq : ‖q‖ = 1 := by simp [q]
  obtain ⟨hk, hval, hneg⟩ := odd_monomial_antipodal_neg r hq
  exact ⟨q, -q, hq, hk, hval, hneg⟩

/-- Boundary Lorentz second-order cone lift `ℓ(x) = (1, x) ∈ ℝ × ℝ^d`. -/
noncomputable def lorentzLift {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    WithLp 2 (ℝ × EuclideanSpace ℝ (Fin d)) :=
  WithLp.toLp 2 (1, x)

lemma lorentzLift_def {d : ℕ} :
    lorentzLift (d := d) = fun x : EuclideanSpace ℝ (Fin d) ↦ WithLp.toLp 2 (1, x) := rfl

@[simp, grind =]
lemma lorentzLift_fst {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (lorentzLift x).fst = 1 := rfl

@[simp, grind =]
lemma lorentzLift_snd {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) : (lorentzLift x).snd = x := rfl

/-- For `‖x‖ ≤ 1`, `lorentzLift x` belongs to
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))`. -/
theorem lorentzLift_mem_secondOrderCone {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ ≤ 1) :
    lorentzLift x ∈ ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) := by
  rw [ProperCone.mem_secondOrderCone_iff, lorentzLift_fst, lorentzLift_snd]
  exact hx

/-- For unit `x` (`‖x‖ = 1`), `lorentzLift x` lies outside the interior of
`ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d))` (on the light-cone boundary). -/
theorem lorentzLift_not_mem_interior_secondOrderCone {d : ℕ} {x : EuclideanSpace ℝ (Fin d)}
    (hx : ‖x‖ = 1) :
    lorentzLift x ∉
      interior (ProperCone.secondOrderCone (EuclideanSpace ℝ (Fin d)) : Set _) := by
  rw [ProperCone.mem_interior_secondOrderCone_iff, lorentzLift_fst, lorentzLift_snd, hx]
  exact lt_irrefl 1

/-- Inner product of Lorentz lifts: `⟪lorentzLift q, lorentzLift k⟫ = 1 + ⟪q, k⟫`, which equals
`2 * ⟪ψ_Lor(q), ψ_Lor(k)⟫` for `ψ_Lor(x) = (1 / √2) • lorentzLift x`. -/
theorem inner_lorentzLift {d : ℕ} (q k : EuclideanSpace ℝ (Fin d)) :
    ⟪lorentzLift q, lorentzLift k⟫ = 1 + ⟪q, k⟫ ∧
      2 * ⟪(1 / √2 : ℝ) • lorentzLift q, (1 / √2 : ℝ) • lorentzLift k⟫ = 1 + ⟪q, k⟫ := by
  have h1 : ⟪lorentzLift q, lorentzLift k⟫ = 1 + ⟪q, k⟫ := by
    simp [lorentzLift, WithLp.prod_inner_apply]
  refine ⟨h1, ?_⟩
  rw [real_inner_smul_left, real_inner_smul_right, h1, one_div]
  have h2 : 2 * (√2)⁻¹ * (√2)⁻¹ = 1 := by
    have hsq : √2 * √2 = 2 := Real.mul_self_sqrt (by positivity)
    field_simp [(Real.sqrt_pos.mpr (by positivity : (0 : ℝ) < 2)).ne']
    linarith
  calc 2 * ((√2)⁻¹ * ((√2)⁻¹ * (1 + ⟪q, k⟫)))
    _ = (2 * (√2)⁻¹ * (√2)⁻¹) * (1 + ⟪q, k⟫) := by ring
    _ = 1 + ⟪q, k⟫ := by rw [h2, one_mul]

/-- For vectors in the closed unit ball, the Lorentz-lift inner product `⟪lorentzLift q,
lorentzLift k⟫` is nonnegative. -/
theorem inner_lorentzLift_nonneg {d : ℕ} {q k : EuclideanSpace ℝ (Fin d)}
    (hq : ‖q‖ ≤ 1) (hk : ‖k‖ ≤ 1) :
    0 ≤ ⟪lorentzLift q, lorentzLift k⟫ := by
  rw [(inner_lorentzLift q k).1]
  have hcs : ⟪-q, k⟫ ≤ ‖-q‖ * ‖k‖ := real_inner_le_norm (-q) k
  rw [inner_neg_left, norm_neg] at hcs
  have hmul : ‖q‖ * ‖k‖ ≤ 1 := by nlinarith [norm_nonneg q, norm_nonneg k]
  linarith

/-- Tensored PSD-Lorentz cone feature `Φ_r(x) = (t_r(x) t_r(x)ᵀ) ⊗ ℓ(x)` represented in the
Euclidean Kronecker space indexed by `((Fin r → Fin d) × (Fin r → Fin d)) × (Unit ⊕ Fin d)`. -/
noncomputable def lorentzPsdAtom (r : ℕ) {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    EuclideanSpace ℝ (((Fin r → Fin d) × (Fin r → Fin d)) × (Unit ⊕ Fin d)) :=
  WithLp.toLp 2 fun ⟨(I, J), s⟩ ↦
    (Matrix.SymmFrobenius.outerSelf (tensorVec r x)).toMatrix I J *
      match s with
      | Sum.inl () => 1
      | Sum.inr c => x.ofLp c

lemma lorentzPsdAtom_def (r : ℕ) {d : ℕ} :
    lorentzPsdAtom r (d := d) = fun x ↦
      WithLp.toLp 2 fun ⟨(I, J), s⟩ ↦
        (Matrix.SymmFrobenius.outerSelf (tensorVec r x)).toMatrix I J *
          match s with
          | Sum.inl () => 1
          | Sum.inr c => x.ofLp c := rfl

/-- The Euclidean inner product of `lorentzPsdAtom r` factors as the product of the rank-one PSD
atom kernel and the Lorentz lift kernel, evaluating to `⟪q, k⟫ ^ (2 * r) * (1 + ⟪q, k⟫)`. -/
theorem inner_lorentzPsdAtom (r : ℕ) {d : ℕ} (q k : EuclideanSpace ℝ (Fin d)) :
    ⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫ =
        ⟪Matrix.SymmFrobenius.outerSelf (tensorVec r q),
          Matrix.SymmFrobenius.outerSelf (tensorVec r k)⟫ * ⟪lorentzLift q, lorentzLift k⟫ ∧
      ⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫ = ⟪q, k⟫ ^ (2 * r) * (1 + ⟪q, k⟫) := by
  have hprod : ⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫ =
      ⟪Matrix.SymmFrobenius.outerSelf (tensorVec r q),
        Matrix.SymmFrobenius.outerSelf (tensorVec r k)⟫ * ⟪lorentzLift q, lorentzLift k⟫ := by
    rw [PiLp.inner_apply, Fintype.sum_prod_type]
    have hfactor : ∀ p : (Fin r → Fin d) × (Fin r → Fin d),
        (∑ s : Unit ⊕ Fin d,
          inner ℝ ((lorentzPsdAtom r q).ofLp (p, s)) ((lorentzPsdAtom r k).ofLp (p, s))) =
          ((Matrix.SymmFrobenius.outerSelf (tensorVec r q)).toMatrix p.1 p.2 *
            (Matrix.SymmFrobenius.outerSelf (tensorVec r k)).toMatrix p.1 p.2) *
            ⟪lorentzLift q, lorentzLift k⟫ := fun ⟨I, J⟩ ↦ by
      rw [Fintype.sum_sum_type, Fintype.sum_unique, (inner_lorentzLift q k).1, PiLp.inner_apply]
      simp only [lorentzPsdAtom, WithLp.ofLp_toLp, RCLike.inner_apply, conj_trivial]
      rw [mul_add, mul_one, Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun c _ ↦ by ring
    simp_rw [hfactor, ← Finset.sum_mul, Fintype.sum_prod_type, Matrix.SymmFrobenius.inner_eq_sum]
  refine ⟨hprod, ?_⟩
  rw [hprod, ← (even_monomial_eq_inner_outerSelf_tensorVec r q k).1, (inner_lorentzLift q k).1]

/-- For vectors in the closed unit ball (in particular on the unit sphere), the tensored cone
kernel `⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫` is nonnegative. -/
theorem inner_lorentzPsdAtom_nonneg (r : ℕ) {d : ℕ} {q k : EuclideanSpace ℝ (Fin d)}
    (hq : ‖q‖ ≤ 1) (hk : ‖k‖ ≤ 1) :
    0 ≤ ⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫ := by
  rw [(inner_lorentzPsdAtom r q k).2, pow_mul]
  exact mul_nonneg (pow_nonneg (sq_nonneg _) r)
    ((inner_lorentzLift q k).1 ▸ inner_lorentzLift_nonneg hq hk)

private lemma summable_even_div_odd_factorial (z : ℝ) :
    Summable fun r : ℕ ↦ z ^ (2 * r) / ((2 * r + 1).factorial : ℝ) := by
  have heven : Summable fun r : ℕ ↦ |z| ^ (2 * r) / ((2 * r).factorial : ℝ) :=
    (Real.summable_pow_div_factorial |z|).comp_injective (mul_right_injective₀ two_ne_zero)
  refine heven.of_norm_bounded fun r ↦ ?_
  rw [Real.norm_eq_abs, abs_div, abs_pow, Nat.abs_cast]
  refine div_le_div_of_nonneg_left (pow_nonneg (abs_nonneg z) _)
    (Nat.cast_pos.mpr (Nat.factorial_pos _)) ?_
  exact_mod_cast Nat.factorial_le (Nat.le_succ (2 * r))

/-- Summability of the Lorentz-gated PSD Taylor series
`∑_{r=0}^∞ z^{2r} (1 + z) / (2r + 1)!` for every `z : ℝ`. -/
theorem summable_taylor_lorentz_psd (z : ℝ) :
    Summable fun r : ℕ ↦ z ^ (2 * r) * (1 + z) / ((2 * r + 1).factorial : ℝ) := by
  have hodd : Summable fun r : ℕ ↦ z ^ (2 * r + 1) / ((2 * r + 1).factorial : ℝ) :=
    (Real.summable_pow_div_factorial z).comp_injective
      ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  refine ((summable_even_div_odd_factorial z).add hodd).congr fun r ↦ ?_
  rw [pow_succ]
  ring

/-- Summability of the pure-PSD even residual Taylor series
`∑_{r=0}^∞ 2(r + 1) z^{2(r + 1)} / (2(r + 1) + 1)!` for every `z : ℝ`. -/
theorem summable_taylor_even_psd (z : ℝ) :
    Summable fun r : ℕ ↦
      (2 * ((r + 1) : ℝ) * z ^ (2 * (r + 1))) / ((2 * (r + 1) + 1).factorial : ℝ) := by
  have heven : Summable fun r : ℕ ↦ z ^ (2 * (r + 1)) / ((2 * (r + 1)).factorial : ℝ) :=
    (Real.summable_pow_div_factorial z).comp_injective
      ((mul_right_injective₀ two_ne_zero).comp (add_left_injective 1))
  have ha1 : Summable fun r : ℕ ↦ z ^ (2 * (r + 1)) / ((2 * (r + 1) + 1).factorial : ℝ) :=
    (summable_even_div_odd_factorial z).comp_injective (add_left_injective 1)
  refine (heven.sub ha1).congr fun r ↦ ?_
  have hfac : (((2 * (r + 1) + 1).factorial : ℕ) : ℝ) =
      (2 * ((r + 1) : ℝ) + 1) * ((2 * (r + 1)).factorial : ℝ) := by
    rw [Nat.factorial_succ]
    push_cast
    ring
  have hf0 : ((2 * (r + 1)).factorial : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have h2r1 : (2 * ((r + 1) : ℝ) + 1) ≠ 0 := by positivity
  rw [hfac]
  field_simp [hf0, h2r1]
  ring

/-- When `-1 ≤ z`, every term of both cone-decomposed Taylor series is nonnegative. -/
theorem taylor_cone_terms_nonneg {z : ℝ} (hz : -1 ≤ z) (r : ℕ) :
    0 ≤ z ^ (2 * r) * (1 + z) / ((2 * r + 1).factorial : ℝ) ∧
      0 ≤ (2 * ((r + 1) : ℝ) * z ^ (2 * (r + 1))) / ((2 * (r + 1) + 1).factorial : ℝ) := by
  refine ⟨?_, ?_⟩
  · refine div_nonneg (mul_nonneg ?_ (by linarith)) (by positivity)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg z) r
  · refine div_nonneg (mul_nonneg (by positivity) ?_) (by positivity)
    rw [pow_mul]
    exact pow_nonneg (sq_nonneg z) (r + 1)

/-- Exact convergent Taylor cone decomposition of `Real.exp z` into Lorentz-gated PSD terms and
even-order pure PSD terms. -/
theorem exp_taylor_cone_tsum (z : ℝ) :
    Real.exp z =
      (∑' r : ℕ, z ^ (2 * r) * (1 + z) / ((2 * r + 1).factorial : ℝ)) +
        (∑' r : ℕ, (2 * ((r + 1) : ℝ) * z ^ (2 * (r + 1))) /
          ((2 * (r + 1) + 1).factorial : ℝ)) := by
  let f : ℕ → ℝ := fun n ↦ z ^ n / (n.factorial : ℝ)
  let feven : ℕ → ℝ := fun r ↦ f (2 * r)
  let fodd : ℕ → ℝ := fun r ↦ f (2 * r + 1)
  let a : ℕ → ℝ := fun r ↦ z ^ (2 * r) / ((2 * r + 1).factorial : ℝ)
  have hf : Summable f := Real.summable_pow_div_factorial z
  have hfeven : Summable feven := hf.comp_injective (mul_right_injective₀ two_ne_zero)
  have hfodd : Summable fodd :=
    hf.comp_injective ((add_left_injective 1).comp (mul_right_injective₀ two_ne_zero))
  have ha : Summable a := summable_even_div_odd_factorial z
  have hfeven_shift : Summable (fun r ↦ feven (r + 1)) :=
    hfeven.comp_injective (add_left_injective 1)
  have ha_shift : Summable (fun r ↦ a (r + 1)) := ha.comp_injective (add_left_injective 1)
  have hg1_eq : (∑' r : ℕ, z ^ (2 * r) * (1 + z) / ((2 * r + 1).factorial : ℝ)) =
      (∑' r : ℕ, a r) + (∑' r : ℕ, fodd r) := by
    rw [← ha.tsum_add hfodd]
    refine tsum_congr fun r ↦ ?_
    dsimp [a, fodd, f]
    rw [pow_succ]
    ring
  have hg2_eq : (∑' r : ℕ, (2 * ((r + 1) : ℝ) * z ^ (2 * (r + 1))) /
      ((2 * (r + 1) + 1).factorial : ℝ)) =
      (∑' r : ℕ, feven (r + 1)) - (∑' r : ℕ, a (r + 1)) := by
    rw [← hfeven_shift.tsum_sub ha_shift]
    refine tsum_congr fun r ↦ ?_
    dsimp [feven, a, f]
    have hfac : (((2 * (r + 1) + 1).factorial : ℕ) : ℝ) =
        (2 * ((r + 1) : ℝ) + 1) * ((2 * (r + 1)).factorial : ℝ) := by
      rw [Nat.factorial_succ]
      push_cast
      ring
    have hf0 : ((2 * (r + 1)).factorial : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
    have h2r1 : (2 * ((r + 1) : ℝ) + 1) ≠ 0 := by positivity
    rw [hfac]
    field_simp [hf0, h2r1]
    ring
  have ha_split : (∑' r : ℕ, a r) = a 0 + ∑' r : ℕ, a (r + 1) :=
    (HasSum.zero_add ha_shift.hasSum).tsum_eq
  have hfeven_split : (∑' r : ℕ, feven r) = feven 0 + ∑' r : ℕ, feven (r + 1) :=
    (HasSum.zero_add hfeven_shift.hasSum).tsum_eq
  have ha0 : a 0 = feven 0 := by simp [a, feven, f]
  have hexp : Real.exp z = ∑' n : ℕ, f n := by
    rw [Real.exp_eq_exp_ℝ, NormedSpace.exp_eq_tsum_div]
  have heven_odd : (∑' n : ℕ, f n) = (∑' r : ℕ, feven r) + (∑' r : ℕ, fodd r) :=
    (hfeven.hasSum.even_add_odd hfodd.hasSum).tsum_eq
  rw [hexp, heven_odd, hg1_eq, hg2_eq, ha_split, hfeven_split, ha0]
  ring

/-- Cone-atom series representation of the exponential attention kernel `Real.exp ⟪q, k⟫` in terms
of `lorentzPsdAtom` and rank-one `outerSelf (tensorVec ...)` inner products. -/
theorem exp_inner_cone_atom_tsum {d : ℕ} (q k : EuclideanSpace ℝ (Fin d)) :
    Real.exp ⟪q, k⟫ =
      (∑' r : ℕ, ⟪lorentzPsdAtom r q, lorentzPsdAtom r k⟫ / ((2 * r + 1).factorial : ℝ)) +
        (∑' r : ℕ,
          (2 * ((r + 1) : ℝ) *
            ⟪Matrix.SymmFrobenius.outerSelf (tensorVec (r + 1) q),
              Matrix.SymmFrobenius.outerSelf (tensorVec (r + 1) k)⟫) /
            ((2 * (r + 1) + 1).factorial : ℝ)) := by
  rw [exp_taylor_cone_tsum ⟪q, k⟫]
  congr 1
  · refine tsum_congr fun r ↦ ?_
    rw [(inner_lorentzPsdAtom r q k).2]
  · refine tsum_congr fun r ↦ ?_
    rw [← (even_monomial_eq_inner_outerSelf_tensorVec (r + 1) q k).1]

/-! ### Single-plane rotary position embedding (RoPE) relative attenuation -/

/-- Planar rotary position embedding rotation `R(θ) u` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def ropeRotate (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1,
    Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1]

lemma ropeRotate_def (θ : ℝ) :
    ropeRotate θ = fun u : EuclideanSpace ℝ (Fin 2) ↦
      WithLp.toLp 2 ![Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1,
        Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1] := rfl

@[simp, grind =]
lemma ropeRotate_apply_zero (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (ropeRotate θ u).ofLp 0 = Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1 := rfl

@[simp, grind =]
lemma ropeRotate_apply_one (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    (ropeRotate θ u).ofLp 1 = Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1 := rfl

/-- `ropeRotate θ` is an Euclidean norm isometry (`‖ropeRotate θ u‖ = ‖u‖`). -/
@[simp]
theorem norm_ropeRotate (θ : ℝ) (u : EuclideanSpace ℝ (Fin 2)) :
    ‖ropeRotate θ u‖ = ‖u‖ := by
  have hsq : ‖ropeRotate θ u‖ ^ 2 = ‖u‖ ^ 2 := by
    simp only [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs,
      ropeRotate_apply_zero, ropeRotate_apply_one]
    calc (Real.cos θ * u.ofLp 0 - Real.sin θ * u.ofLp 1) ^ 2 +
          (Real.sin θ * u.ofLp 0 + Real.cos θ * u.ofLp 1) ^ 2
      _ = (Real.cos θ ^ 2 + Real.sin θ ^ 2) * (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by ring
      _ = u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 := by rw [Real.cos_sq_add_sin_sq, one_mul]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For an aligned unit vector `u ∈ 𝕊¹`, rotating by `ω * i` and `ω * j` produces inner product
`cos (ω * |j - i|)`. -/
theorem inner_ropeRotate_unit (ω i j : ℝ) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪ropeRotate (ω * i) u, ropeRotate (ω * j) u⟫ = Real.cos (ω * |j - i|) := by
  have hu_sq : u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2 = 1 := by
    have h := congrArg (· ^ 2) hu
    simpa [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two, Real.norm_eq_abs, sq_abs] using h
  have hinner : ⟪ropeRotate (ω * i) u, ropeRotate (ω * j) u⟫ = Real.cos (ω * (j - i)) := by
    simp only [PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      ropeRotate_apply_zero, ropeRotate_apply_one]
    have hsub : Real.cos (ω * (j - i)) =
        Real.cos (ω * j) * Real.cos (ω * i) + Real.sin (ω * j) * Real.sin (ω * i) := by
      rw [← Real.cos_sub]
      congr 1
      ring
    calc (Real.cos (ω * j) * u.ofLp 0 - Real.sin (ω * j) * u.ofLp 1) *
          (Real.cos (ω * i) * u.ofLp 0 - Real.sin (ω * i) * u.ofLp 1) +
        (Real.sin (ω * j) * u.ofLp 0 + Real.cos (ω * j) * u.ofLp 1) *
          (Real.sin (ω * i) * u.ofLp 0 + Real.cos (ω * i) * u.ofLp 1)
      _ = (Real.cos (ω * j) * Real.cos (ω * i) + Real.sin (ω * j) * Real.sin (ω * i)) *
          (u.ofLp 0 ^ 2 + u.ofLp 1 ^ 2) := by ring
      _ = Real.cos (ω * (j - i)) := by rw [hu_sq, mul_one, hsub]
  rw [hinner]
  rcases le_or_gt 0 (j - i) with h | h
  · rw [abs_of_nonneg h]
  · rw [abs_of_neg h, mul_neg, Real.cos_neg]

/-- Relative to zero offset `Δ = 0`, the single-plane rank-one PSD KATA attention score on an
aligned unit query/key pair attenuates by `cos (ω * |j - i|) ^ 2`. -/
theorem rope_kata_score_ratio (ω i j : ℝ) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ⟪Matrix.SymmFrobenius.outerSelf (ropeRotate (ω * i) u),
      Matrix.SymmFrobenius.outerSelf (ropeRotate (ω * j) u)⟫ /
      ⟪Matrix.SymmFrobenius.outerSelf (ropeRotate (ω * i) u),
        Matrix.SymmFrobenius.outerSelf (ropeRotate (ω * i) u)⟫ =
      Real.cos (ω * |j - i|) ^ 2 := by
  rw [inner_outerSelf_outerSelf, inner_outerSelf_outerSelf, inner_ropeRotate_unit ω i j hu,
    inner_ropeRotate_unit ω i i hu, sub_self, abs_zero, mul_zero, Real.cos_zero, one_pow, div_one]

/-- Relative to zero offset `Δ = 0`, the unnormalized temperature-`τ` (`0 < τ`) softmax score on an
aligned unit query/key pair attenuates by `exp ((cos (ω * |j - i|) - 1) / τ) ≤ 1`. -/
theorem rope_softmax_attenuation (ω i j : ℝ) {τ : ℝ} (hτ : 0 < τ)
    {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    Real.exp (⟪ropeRotate (ω * i) u, ropeRotate (ω * j) u⟫ / τ) /
        Real.exp (⟪ropeRotate (ω * i) u, ropeRotate (ω * i) u⟫ / τ) =
        Real.exp ((Real.cos (ω * |j - i|) - 1) / τ) ∧
      Real.exp ((Real.cos (ω * |j - i|) - 1) / τ) ≤ 1 := by
  refine ⟨?_, ?_⟩
  · rw [inner_ropeRotate_unit ω i j hu, inner_ropeRotate_unit ω i i hu, sub_self, abs_zero,
      mul_zero, Real.cos_zero, ← Real.exp_sub, sub_div]
  · rw [Real.exp_le_one_iff]
    exact div_nonpos_of_nonpos_of_nonneg (by linarith [Real.cos_le_one (ω * |j - i|)]) hτ.le

end Papers.arxiv_2607_17419
