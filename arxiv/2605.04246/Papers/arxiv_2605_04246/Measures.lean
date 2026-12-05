module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Globally Solving Unbalanced Optimal Transport and Density Control for Gaussian
   Distributions", arXiv:2605.04246, https://arxiv.org/abs/2605.04246. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Measures with Finite Second Moments and Unbalanced Gaussian Relative Entropy

This module provides the measure-theoretic and relative-entropy foundations in Lean with standard
axioms for unbalanced optimal transport and unbalanced density control between multivariate
Gaussian distributions on `EuclideanSpace ℝ ι`:

1. **Finite second-moment measures**: `HasFiniteSecondMoment`, `totalMass`, `normalizeMeasure`,
   and `unbalancedGaussian`, together with scaling, affine pushforward, marginal, and quadratic
   cost integrability lemmas.
2. **Automatic covariance positive-definiteness and unbalanced Gaussian relative entropy**:
   `posDef_covMatrix_of_absolutelyContinuous_volume`, `massKLTerm`, scaling decomposition
   `klDiv_eq_smul_klDiv_normalizeMeasure_add`, closed-form unbalanced Gaussian relative entropy
   `klDiv_unbalancedGaussian` and `toReal_klDiv_unbalancedGaussian`, and the unbalanced Gaussian
   moment-projection optimality inequalities.

## Main declarations

* `Papers.arxiv_2605_04246.HasFiniteSecondMoment`,
  `Papers.arxiv_2605_04246.totalMass`,
  `Papers.arxiv_2605_04246.normalizeMeasure`,
  `Papers.arxiv_2605_04246.unbalancedGaussian`.
* `Papers.arxiv_2605_04246.posDef_covMatrix_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2605_04246.posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top`,
  `Papers.arxiv_2605_04246.massKLTerm`,
  `Papers.arxiv_2605_04246.klDiv_eq_smul_klDiv_normalizeMeasure_add`,
  `Papers.arxiv_2605_04246.toReal_klDiv_unbalancedGaussian`,
  `Papers.arxiv_2605_04246.klDiv_unbalancedGaussian`,
  `Papers.arxiv_2605_04246.klDiv_unbalancedGaussian_le_klDiv`,
  `Papers.arxiv_2605_04246.klDiv_unbalancedGaussian_covMatrix_le_klDiv`.

## Source correspondence

* `\label{sec:prob_form}`, `\label{subsec:notation}` in `sections/2-Problem_Setup.tex`:
  `HasFiniteSecondMoment`, `totalMass`, `normalizeMeasure`, `unbalancedGaussian`.
* `\label{prop:gauss-min-kl}` in `sections/3-Glob_Sol_UOT.tex`:
  `klDiv_unbalancedGaussian_le_klDiv`, `klDiv_unbalancedGaussian_covMatrix_le_klDiv`.
* `\label{eq:uot-def-of-m-c-psi}` in `sections/3-Glob_Sol_UOT.tex`: `massKLTerm`.

## Formalization Notes

None.
-/

@[expose] public section

open MeasureTheory ProbabilityTheory InformationTheory Real Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

namespace Papers.arxiv_2605_04246

/-! ### 1. Finite second-moment measures, total mass, normalization, and unbalanced Gaussians -/

section FiniteSecondMoment

/-- A measure `μ` on a normed additive group `E` belongs to the space of finite nonnegative
measures with finite second moment when `μ` is finite and `id` belongs to `L²(μ)`. -/
def HasFiniteSecondMoment {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧ MemLp id 2 μ

/-- Definitional unfolding of `HasFiniteSecondMoment`. -/
theorem hasFiniteSecondMoment_def {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    (μ : Measure E) : HasFiniteSecondMoment μ ↔ IsFiniteMeasure μ ∧ MemLp id 2 μ := Iff.rfl

/-- Every measure satisfying `HasFiniteSecondMoment` is a finite measure. -/
theorem HasFiniteSecondMoment.isFiniteMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h : HasFiniteSecondMoment μ) : IsFiniteMeasure μ := h.1

/-- Every measure satisfying `HasFiniteSecondMoment` has square-integrable identity map. -/
theorem HasFiniteSecondMoment.memLp_two {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : HasFiniteSecondMoment μ) : MemLp id 2 μ := h.2

/-- Every measure satisfying `HasFiniteSecondMoment` has Bochner-integrable identity map. -/
theorem HasFiniteSecondMoment.integrable_id {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : HasFiniteSecondMoment μ) : Integrable (fun x : E ↦ x) μ := by
  have := h.isFiniteMeasure
  exact h.memLp_two.integrable one_le_two

/-- Every measure satisfying `HasFiniteSecondMoment` integrates `x ↦ ‖x‖ ^ 2`. -/
theorem HasFiniteSecondMoment.integrable_norm_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h : HasFiniteSecondMoment μ) :
    Integrable (fun x : E ↦ ‖x‖ ^ 2) μ :=
  (memLp_two_iff_integrable_sq_norm h.memLp_two.aestronglyMeasurable).mp h.memLp_two

@[simp]
theorem hasFiniteSecondMoment_zero {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] :
    HasFiniteSecondMoment (0 : Measure E) := ⟨inferInstance, memLp_measure_zero⟩

/-- Scaling a finite-second-moment measure by `c : ℝ≥0` preserves `HasFiniteSecondMoment`. -/
theorem HasFiniteSecondMoment.smul_nnreal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : HasFiniteSecondMoment μ) (c : ℝ≥0) :
    HasFiniteSecondMoment (c • μ) := by
  have := h.isFiniteMeasure
  refine ⟨inferInstance, ?_⟩
  rw [← Measure.coe_nnreal_smul]
  exact h.memLp_two.smul_measure ENNReal.coe_ne_top

/-- Scaling a finite-second-moment measure by `ENNReal.ofReal c` preserves
`HasFiniteSecondMoment`. -/
theorem HasFiniteSecondMoment.smul_ofReal {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : HasFiniteSecondMoment μ) (c : ℝ) :
    HasFiniteSecondMoment (ENNReal.ofReal c • μ) := by
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul]; exact h.smul_nnreal c.toNNReal

@[simp]
theorem hasFiniteSecondMoment_nnreal_smul_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {c : ℝ≥0} (hc : c ≠ 0) :
    HasFiniteSecondMoment (c • μ) ↔ HasFiniteSecondMoment μ := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.smul_nnreal c⟩
  have heq : μ = c⁻¹ • (c • μ) := by rw [smul_smul, inv_mul_cancel₀ hc, one_smul]
  exact heq ▸ h.smul_nnreal c⁻¹

@[simp]
theorem hasFiniteSecondMoment_ofReal_smul_iff {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} {c : ℝ} (hc : 0 < c) :
    HasFiniteSecondMoment (ENNReal.ofReal c • μ) ↔ HasFiniteSecondMoment μ := by
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul]
  exact hasFiniteSecondMoment_nnreal_smul_iff (Real.toNNReal_pos.mpr hc).ne'

@[simp]
theorem hasFiniteSecondMoment_multivariateGaussian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    HasFiniteSecondMoment (multivariateGaussian m S) := ⟨inferInstance, IsGaussian.memLp_two_id⟩

/-- Pushforward of a finite-second-moment measure under an affine map `x ↦ L x + b` with continuous
linear part `L` has finite second moment. -/
theorem HasFiniteSecondMoment.map_affine {E F : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F] [MeasurableSpace F]
    [BorelSpace F] [SecondCountableTopology F] {μ : Measure E}
    (h : HasFiniteSecondMoment μ) (L : E →L[ℝ] F) (b : F) :
    HasFiniteSecondMoment (μ.map fun x ↦ L x + b) := by
  have := h.isFiniteMeasure
  have haff : MemLp (fun x ↦ L x + b) 2 μ := (L.comp_memLp' h.memLp_two).add (memLp_const b)
  exact ⟨inferInstance, (memLp_map_measure_iff aestronglyMeasurable_id
    haff.aestronglyMeasurable.aemeasurable).mpr haff⟩

/-- Pushforward of a finite-second-moment measure under a continuous linear map has finite second
moment. -/
theorem HasFiniteSecondMoment.map_continuousLinearMap {E F : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [MeasurableSpace E] [NormedAddCommGroup F] [NormedSpace ℝ F]
    [MeasurableSpace F] [BorelSpace F] [SecondCountableTopology F] {μ : Measure E}
    (h : HasFiniteSecondMoment μ) (L : E →L[ℝ] F) :
    HasFiniteSecondMoment (μ.map L) := by
  simpa only [add_zero] using h.map_affine L 0

/-- First marginal of a finite-second-moment measure on a product of normed spaces has finite
second moment. -/
theorem HasFiniteSecondMoment.fst {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [OpensMeasurableSpace E₁] [SecondCountableTopology E₁] [NormedAddCommGroup E₂]
    [MeasurableSpace E₂] {p : Measure (E₁ × E₂)} (h : HasFiniteSecondMoment p) :
    HasFiniteSecondMoment p.fst := by
  have := h.isFiniteMeasure
  have hfst : MemLp Prod.fst 2 p := MemLp.mono' h.memLp_two.norm
    (continuous_fst.comp_aestronglyMeasurable h.memLp_two.aestronglyMeasurable)
    (.of_forall norm_fst_le)
  exact ⟨inferInstance,
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_fst.aemeasurable).mpr hfst⟩

/-- Second marginal of a finite-second-moment measure on a product of normed spaces has finite
second moment. -/
theorem HasFiniteSecondMoment.snd {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [MeasurableSpace E₁]
    [NormedAddCommGroup E₂] [MeasurableSpace E₂] [OpensMeasurableSpace E₂]
    [SecondCountableTopology E₂] {p : Measure (E₁ × E₂)} (h : HasFiniteSecondMoment p) :
    HasFiniteSecondMoment p.snd := by
  have := h.isFiniteMeasure
  have hsnd : MemLp Prod.snd 2 p := MemLp.mono' h.memLp_two.norm
    (continuous_snd.comp_aestronglyMeasurable h.memLp_two.aestronglyMeasurable)
    (.of_forall norm_snd_le)
  exact ⟨inferInstance,
    (memLp_map_measure_iff aestronglyMeasurable_id measurable_snd.aemeasurable).mpr hsnd⟩

/-- Under any measure `p` on `E × E` with finite second moment, the quadratic transport cost
`(x₁, x₂) ↦ ‖x₂ - x₁‖ ^ 2` is Bochner-integrable. -/
theorem HasFiniteSecondMoment.integrable_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {p : Measure (E × E)} (h : HasFiniteSecondMoment p) :
    Integrable (fun z : E × E ↦ ‖z.2 - z.1‖ ^ 2) p := by
  have h1 : MemLp Prod.fst 2 p := MemLp.mono' h.memLp_two.norm
    (continuous_fst.comp_aestronglyMeasurable h.memLp_two.aestronglyMeasurable)
    (.of_forall norm_fst_le)
  have h2 : MemLp Prod.snd 2 p := MemLp.mono' h.memLp_two.norm
    (continuous_snd.comp_aestronglyMeasurable h.memLp_two.aestronglyMeasurable)
    (.of_forall norm_snd_le)
  have hsub : MemLp (fun z : E × E ↦ z.2 - z.1) 2 p := h2.sub h1
  exact (memLp_two_iff_integrable_sq_norm hsub.aestronglyMeasurable).mp hsub

end FiniteSecondMoment

section TotalMassAndNormalization

/-- Real-valued total mass `μ.real Set.univ` of a measure `μ`. -/
noncomputable def totalMass {X : Type*} [MeasurableSpace X] (μ : Measure X) : ℝ := μ.real Set.univ

/-- Definitional unfolding of `totalMass`. -/
theorem totalMass_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    totalMass μ = μ.real Set.univ := rfl

@[simp, grind =]
theorem totalMass_zero {X : Type*} [MeasurableSpace X] : totalMass (0 : Measure X) = 0 := by
  simp [totalMass_def]

/-- Total mass is always nonnegative. -/
theorem totalMass_nonneg {X : Type*} [MeasurableSpace X] (μ : Measure X) : 0 ≤ totalMass μ :=
  measureReal_nonneg

@[simp, grind =]
theorem totalMass_prob {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsProbabilityMeasure μ] :
    totalMass μ = 1 := by simp [totalMass_def]

/-- For a finite measure `μ`, `totalMass μ = 0` if and only if `μ = 0`. -/
theorem totalMass_eq_zero_iff {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : totalMass μ = 0 ↔ μ = 0 := by
  rw [totalMass_def, measureReal_def, ENNReal.toReal_eq_zero_iff]
  simp [measure_ne_top μ Set.univ]

/-- For a finite measure `μ`, `0 < totalMass μ` if and only if `μ ≠ 0`. -/
theorem totalMass_pos_iff {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] :
    0 < totalMass μ ↔ μ ≠ 0 := by
  rw [(totalMass_nonneg μ).lt_iff_ne', Ne, totalMass_eq_zero_iff]

@[simp, grind =]
theorem totalMass_nnreal_smul {X : Type*} [MeasurableSpace X] (c : ℝ≥0) (μ : Measure X) :
    totalMass (c • μ) = (c : ℝ) * totalMass μ := by simp [totalMass_def]

@[simp, grind =]
theorem totalMass_ofReal_smul {X : Type*} [MeasurableSpace X] {c : ℝ} (hc : 0 ≤ c)
    (μ : Measure X) : totalMass (ENNReal.ofReal c • μ) = c * totalMass μ := by
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul, totalMass_nnreal_smul, Real.coe_toNNReal c hc]

@[simp, grind =]
theorem totalMass_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) : totalMass p.fst = totalMass p := by
  simp [totalMass_def, measureReal_def, Measure.fst_univ]

@[simp, grind =]
theorem totalMass_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) : totalMass p.snd = totalMass p := by
  simp [totalMass_def, measureReal_def, Measure.snd_univ]

/-- Normalized measure `(μ Set.univ)⁻¹ • μ`, which is a probability measure whenever `μ` is finite
and has positive total mass. -/
noncomputable def normalizeMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X) : Measure X :=
  (μ Set.univ)⁻¹ • μ

/-- Definitional unfolding of `normalizeMeasure`. -/
theorem normalizeMeasure_def {X : Type*} [MeasurableSpace X] (μ : Measure X) :
    normalizeMeasure μ = (μ Set.univ)⁻¹ • μ := rfl

@[simp, grind =]
theorem normalizeMeasure_zero {X : Type*} [MeasurableSpace X] :
    normalizeMeasure (0 : Measure X) = 0 := by simp [normalizeMeasure_def]

@[simp, grind =]
theorem normalizeMeasure_of_isProbabilityMeasure {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] : normalizeMeasure μ = μ := by
  simp [normalizeMeasure_def]

/-- When `μ` is finite with `0 < totalMass μ`, `normalizeMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_normalizeMeasure {X : Type*} [MeasurableSpace X] {μ : Measure X}
    [IsFiniteMeasure μ] (h : 0 < totalMass μ) : IsProbabilityMeasure (normalizeMeasure μ) := by
  refine ⟨?_⟩
  have h0 : μ Set.univ ≠ 0 := by
    rw [ne_eq, Measure.measure_univ_eq_zero]; exact (totalMass_pos_iff μ).mp h
  rw [normalizeMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel h0 (measure_ne_top μ Set.univ)]

/-- Reconstructing a finite measure `μ` from its `ℝ≥0` total mass and `normalizeMeasure μ`. -/
theorem nnreal_smul_normalizeMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : (totalMass μ).toNNReal • normalizeMeasure μ = μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have h0 : μ Set.univ ≠ 0 := by simpa [Measure.measure_univ_eq_zero] using hμ
    rw [normalizeMeasure_def, ← Measure.coe_nnreal_smul, smul_smul, totalMass_def, measureReal_def,
      ← ENNReal.ofReal_coe_nnreal, Real.coe_toNNReal _ ENNReal.toReal_nonneg,
      ENNReal.ofReal_toReal (measure_ne_top μ Set.univ),
      ENNReal.mul_inv_cancel h0 (measure_ne_top μ Set.univ), one_smul]

/-- Reconstructing a finite measure `μ` from `ENNReal.ofReal (totalMass μ)` and
`normalizeMeasure μ`. -/
theorem ofReal_smul_normalizeMeasure {X : Type*} [MeasurableSpace X] (μ : Measure X)
    [IsFiniteMeasure μ] : ENNReal.ofReal (totalMass μ) • normalizeMeasure μ = μ := by
  rw [ENNReal.ofReal, Measure.coe_nnreal_smul, nnreal_smul_normalizeMeasure]

/-- `MemLp id 2` is preserved under `normalizeMeasure` for any measure `μ`. -/
theorem memLp_two_normalizeMeasure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    {μ : Measure E} (h : MemLp id 2 μ) : MemLp id 2 (normalizeMeasure μ) := by
  rcases eq_or_ne (μ Set.univ) 0 with h0 | h0
  · simp [Measure.measure_univ_eq_zero.mp h0]
  · exact h.smul_measure (ENNReal.inv_ne_top.mpr h0)

/-- `HasFiniteSecondMoment` is preserved under `normalizeMeasure`. -/
theorem HasFiniteSecondMoment.normalizeMeasure {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] {μ : Measure E} (h : HasFiniteSecondMoment μ) :
    HasFiniteSecondMoment (normalizeMeasure μ) := by
  have := h.isFiniteMeasure
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have := isProbabilityMeasure_normalizeMeasure ((totalMass_pos_iff μ).mpr hμ)
    exact ⟨inferInstance, memLp_two_normalizeMeasure h.memLp_two⟩

/-- First marginal commutes with `normalizeMeasure`. -/
theorem normalizeMeasure_fst {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) : normalizeMeasure p.fst = (normalizeMeasure p).fst := by
  rw [normalizeMeasure_def, normalizeMeasure_def, Measure.fst_univ, Measure.fst, Measure.fst,
    Measure.map_smul]
  exact measurable_fst.aemeasurable

/-- Second marginal commutes with `normalizeMeasure`. -/
theorem normalizeMeasure_snd {X Y : Type*} [MeasurableSpace X] [MeasurableSpace Y]
    (p : Measure (X × Y)) : normalizeMeasure p.snd = (normalizeMeasure p).snd := by
  rw [normalizeMeasure_def, normalizeMeasure_def, Measure.snd_univ, Measure.snd, Measure.snd,
    Measure.map_smul]
  exact measurable_snd.aemeasurable

end TotalMassAndNormalization

section UnbalancedGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- An unbalanced multivariate Gaussian measure `c • N(m, S)` on `EuclideanSpace ℝ ι` with mass
parameter `c : ℝ`, mean `m`, and covariance parameter `S`. -/
noncomputable def unbalancedGaussian (c : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal c • multivariateGaussian m S

/-- Definitional unfolding of `unbalancedGaussian`. -/
theorem unbalancedGaussian_def (c : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    unbalancedGaussian c m S = ENNReal.ofReal c • multivariateGaussian m S := rfl

/-- For `c ≤ 0`, `unbalancedGaussian c m S` is the zero measure. -/
theorem unbalancedGaussian_of_nonpos {c : ℝ} (hc : c ≤ 0) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : unbalancedGaussian c m S = 0 := by
  simp [unbalancedGaussian_def, ENNReal.ofReal_eq_zero.mpr hc]

@[simp, grind =]
theorem unbalancedGaussian_zero (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    unbalancedGaussian 0 m S = 0 := unbalancedGaussian_of_nonpos le_rfl m S

@[simp, grind =]
theorem unbalancedGaussian_one (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    unbalancedGaussian 1 m S = multivariateGaussian m S := by simp [unbalancedGaussian_def]

/-- Every unbalanced Gaussian measure is a finite Borel measure. -/
instance instIsFiniteMeasureUnbalancedGaussian (c : ℝ) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : IsFiniteMeasure (unbalancedGaussian c m S) := by
  rw [unbalancedGaussian_def, ENNReal.ofReal, Measure.coe_nnreal_smul]; infer_instance

/-- Explicit theorem form of `instIsFiniteMeasureUnbalancedGaussian`. -/
theorem isFiniteMeasure_unbalancedGaussian (c : ℝ) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : IsFiniteMeasure (unbalancedGaussian c m S) := inferInstance

@[simp]
theorem hasFiniteSecondMoment_unbalancedGaussian (c : ℝ) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : HasFiniteSecondMoment (unbalancedGaussian c m S) :=
  (hasFiniteSecondMoment_multivariateGaussian m S).smul_ofReal c

/-- For `0 ≤ c`, the total mass of `unbalancedGaussian c m S` equals `c`. -/
@[simp]
theorem totalMass_unbalancedGaussian {c : ℝ} (hc : 0 ≤ c) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : totalMass (unbalancedGaussian c m S) = c := by
  rw [unbalancedGaussian_def, totalMass_ofReal_smul hc, totalMass_prob, mul_one]

/-- For `0 < c`, normalizing `unbalancedGaussian c m S` recovers `multivariateGaussian m S`. -/
@[simp]
theorem normalizeMeasure_unbalancedGaussian {c : ℝ} (hc : 0 < c) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) :
    normalizeMeasure (unbalancedGaussian c m S) = multivariateGaussian m S := by
  rw [normalizeMeasure_def, unbalancedGaussian_def, smul_apply, measure_univ, smul_eq_mul,
    mul_one, smul_smul,
    ENNReal.inv_mul_cancel (ENNReal.ofReal_pos.mpr hc).ne' ENNReal.ofReal_ne_top, one_smul]

/-- Pushforward of an unbalanced Gaussian under a rectangular affine map `x ↦ L x + b`. -/
@[simp]
theorem map_affine_unbalancedGaussian {κ : Type*} [Fintype κ] [DecidableEq κ] (c : ℝ)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosSemidef) (L : Matrix κ ι ℝ)
    (b : EuclideanSpace ℝ κ) :
    (unbalancedGaussian c m S).map (fun x ↦ L.toEuclideanLin x + b) =
      unbalancedGaussian c (L.toEuclideanLin m + b) (L * S * L.transpose) := by
  rw [unbalancedGaussian_def, unbalancedGaussian_def, Measure.map_smul,
    TauCeti.Probability.map_affine_multivariateGaussian m hS L b]
  fun_prop

end UnbalancedGaussian

/-! ### 2. Covariance positive-definiteness and unbalanced Gaussian relative entropy -/

section UnbalancedGaussianKL

variable {ι : Type*} [Fintype ι]

/-- Any Borel probability measure `P` on `EuclideanSpace ℝ ι` with finite second moment that is
absolutely continuous with respect to Lebesgue measure has a positive-definite covariance matrix. -/
theorem posDef_covMatrix_of_absolutelyContinuous_volume {P : Measure (EuclideanSpace ℝ ι)}
    [IsProbabilityMeasure P] (hP : MemLp id 2 P) (hac : P ≪ volume) :
    (TauCeti.covMatrix P).PosDef := by
  classical
  have hpsd : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hpsd.isHermitian fun v hv ↦ ?_
  refine (hpsd.dotProduct_mulVec_nonneg v).lt_of_ne' fun hzero ↦ ?_
  let u : EuclideanSpace ℝ ι := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun hu0 ↦ hv (by ext i; exact congrArg (fun w : EuclideanSpace ℝ ι ↦ w i) hu0)
  set m : EuclideanSpace ℝ ι := P[id]
  have hquad : covarianceBilin P u u = 0 := by
    rw [TauCeti.covarianceBilin_eq_covMatrix P hP u u]
    have hinner : ⟪u, (TauCeti.covMatrix P).toEuclideanLin u⟫ =
        star v ⬝ᵥ ((TauCeti.covMatrix P).mulVec v) := by
      simp only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        star_trivial, dotProduct, mul_comm]
      rfl
    rw [hinner, hzero]
  have hmem_lin : MemLp (fun x : EuclideanSpace ℝ ι ↦ ⟪u, x - m⟫) 2 P :=
    (innerSL ℝ u).comp_memLp' (hP.sub (memLp_const m))
  have hint0 : ∫ x, ⟪u, x - m⟫ * ⟪u, x - m⟫ ∂P = 0 := by
    rw [← covarianceBilin_apply hP u u]; exact hquad
  have hae_zero : ∀ᵐ x ∂P, ⟪u, x - m⟫ = 0 :=
    ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun x ↦ mul_self_nonneg ⟪u, x - m⟫)
      (hmem_lin.integrable_mul hmem_lin)).mp hint0).mono fun x hx ↦ mul_self_eq_zero.mp hx
  let sub : Submodule ℝ (EuclideanSpace ℝ ι) := LinearMap.ker (innerSL ℝ u).toLinearMap
  have hptop : sub ≠ ⊤ := fun htop ↦ hu (inner_self_eq_zero.mp (htop ▸ Submodule.mem_top : u ∈ sub))
  let H : AffineSubspace ℝ (EuclideanSpace ℝ ι) := AffineSubspace.mk' m sub
  have hHtop : H ≠ ⊤ := fun htop ↦ hptop <| by
    rw [← AffineSubspace.direction_mk' m sub, show AffineSubspace.mk' m sub = H from rfl, htop,
      AffineSubspace.direction_top]
  have hPH0 : P (H : Set (EuclideanSpace ℝ ι)) = 0 :=
    hac (Measure.addHaar_affineSubspace volume H hHtop)
  have hPHc0 : P (H : Set (EuclideanSpace ℝ ι))ᶜ = 0 := mem_ae_iff.mp <|
    hae_zero.mono fun x hx ↦ by
      simp only [sub, vsub_eq_sub, LinearMap.mem_ker, ContinuousLinearMap.coe_coe,
        innerSL_apply_apply]
      exact hx
  exact one_ne_zero <| le_antisymm (by
    calc (1 : ℝ≥0∞) = P Set.univ := measure_univ.symm
      _ = P ((H : Set (EuclideanSpace ℝ ι)) ∪ (H : Set (EuclideanSpace ℝ ι))ᶜ) := by
          rw [Set.union_compl_self]
      _ ≤ P (H : Set (EuclideanSpace ℝ ι)) + P (H : Set (EuclideanSpace ℝ ι))ᶜ :=
          measure_union_le _ _
      _ = 0 := by rw [hPH0, hPHc0, add_zero]) bot_le

section WithDecidableEq

variable [DecidableEq ι]

/-- If `klDiv p (unbalancedGaussian c' m' S') ≠ ⊤` with `0 < c'` and `S'.PosDef`, then
`normalizeMeasure p` is absolutely continuous with respect to Lebesgue measure. -/
theorem absolutelyContinuous_volume_normalizeMeasure_of_klDiv_ne_top
    {p : Measure (EuclideanSpace ℝ ι)} {c' : ℝ} (_hc' : 0 < c') {m' : EuclideanSpace ℝ ι}
    {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (hkl : klDiv p (unbalancedGaussian c' m' S') ≠ ⊤) : normalizeMeasure p ≪ volume := by
  have hac_norm : normalizeMeasure p ≪ p := fun s hs ↦ by simp [normalizeMeasure_def, hs]
  have hac_unbal : unbalancedGaussian c' m' S' ≪ multivariateGaussian m' S' := fun s hs ↦ by
    simp [unbalancedGaussian_def, hs]
  exact ((hac_norm.trans (klDiv_ne_top_iff.mp hkl).1).trans hac_unbal).trans
    (multivariateGaussian_absolutelyContinuous_volume m' hS')

/-- If `p` has finite second moment, positive mass, and finite relative entropy against a
nondegenerate unbalanced Gaussian `unbalancedGaussian c' m' S'` (`0 < c'`, `S'.PosDef`), then the
covariance matrix of `normalizeMeasure p` is automatically positive definite. -/
theorem posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top {p : Measure (EuclideanSpace ℝ ι)}
    (hpi : HasFiniteSecondMoment p) (hc : 0 < totalMass p) {c' : ℝ} (hc' : 0 < c')
    {m' : EuclideanSpace ℝ ι} {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (hkl : klDiv p (unbalancedGaussian c' m' S') ≠ ⊤) :
    (TauCeti.covMatrix (normalizeMeasure p)).PosDef := by
  have := hpi.isFiniteMeasure
  have := isProbabilityMeasure_normalizeMeasure hc
  exact posDef_covMatrix_of_absolutelyContinuous_volume (memLp_two_normalizeMeasure hpi.memLp_two)
    (absolutelyContinuous_volume_normalizeMeasure_of_klDiv_ne_top hc' hS' hkl)

end WithDecidableEq

/-- Scalar mass relative-entropy penalty `c * log(c / c') - c + c'`. -/
noncomputable def massKLTerm (c' c : ℝ) : ℝ := c * Real.log (c / c') - c + c'

/-- Definitional unfolding of `massKLTerm`. -/
theorem massKLTerm_def (c' c : ℝ) : massKLTerm c' c = c * Real.log (c / c') - c + c' := rfl

@[simp, grind =]
theorem massKLTerm_zero (c' : ℝ) : massKLTerm c' 0 = c' := by simp [massKLTerm_def]

@[simp, grind =]
theorem massKLTerm_self (c : ℝ) : massKLTerm c c = 0 := by
  rcases eq_or_ne c 0 with rfl | hc <;> simp [massKLTerm_def, *]

/-- Nonnegativity of `massKLTerm c' c` for `0 ≤ c` and `0 < c'`. -/
theorem massKLTerm_nonneg {c' c : ℝ} (hc' : 0 < c') (hc : 0 ≤ c) : 0 ≤ massKLTerm c' c := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [hc'.le]
  · have hmul := mul_le_mul_of_nonneg_left
      (Real.log_le_sub_one_of_pos (div_pos hc' hc_pos)) hc_pos.le
    have hrew : c * Real.log (c' / c) = -c * Real.log (c / c') := by
      rw [Real.log_div hc'.ne' hc_pos.ne', Real.log_div hc_pos.ne' hc'.ne']; ring
    have hrhs : c * (c' / c - 1) = c' - c := by field_simp [hc_pos.ne']
    rw [massKLTerm_def]; linarith

/-- For `0 ≤ c` and `0 < c'`, `massKLTerm c' c = 0` if and only if `c = c'`. -/
theorem massKLTerm_eq_zero_iff {c' c : ℝ} (hc' : 0 < c') (hc : 0 ≤ c) :
    massKLTerm c' c = 0 ↔ c = c' := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ massKLTerm_self c'⟩
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp [hc'.ne'] at h
  · by_contra hne
    have hdiv_ne : c' / c ≠ 1 := fun hd ↦ hne ((div_eq_one_iff_eq hc_pos.ne').mp hd).symm
    have hmul := mul_lt_mul_of_pos_left
      (Real.log_lt_sub_one_of_pos (div_pos hc' hc_pos) hdiv_ne) hc_pos
    have hrew : c * Real.log (c' / c) = -c * Real.log (c / c') := by
      rw [Real.log_div hc'.ne' hc_pos.ne', Real.log_div hc_pos.ne' hc'.ne']; ring
    have hrhs : c * (c' / c - 1) = c' - c := by field_simp [hc_pos.ne']
    rw [massKLTerm_def] at h; linarith

/-- Exact scaling decomposition of relative entropy for any finite measure `p` against an
unbalanced reference `ENNReal.ofReal c' • Q` (`0 < c'`, `IsProbabilityMeasure Q`), valid whether
`klDiv (normalizeMeasure p) Q` is finite or `⊤` and including the `p = 0` boundary case. -/
theorem klDiv_eq_smul_klDiv_normalizeMeasure_add {X : Type*} [MeasurableSpace X]
    (p : Measure X) [IsFiniteMeasure p] (Q : Measure X) [IsProbabilityMeasure Q]
    {c' : ℝ} (hc' : 0 < c') :
    klDiv p (ENNReal.ofReal c' • Q) =
      ENNReal.ofReal (totalMass p) * klDiv (normalizeMeasure p) Q +
        ENNReal.ofReal (massKLTerm c' (totalMass p)) := by
  have : IsFiniteMeasure (ENNReal.ofReal c' • Q) := by
    rw [ENNReal.ofReal, Measure.coe_nnreal_smul]; infer_instance
  rcases eq_or_ne p 0 with rfl | hp0
  · rw [klDiv_zero_left, smul_apply, measure_univ, smul_eq_mul, mul_one]; simp
  have hc : 0 < totalMass p := (totalMass_pos_iff p).mpr hp0
  let P : Measure X := normalizeMeasure p
  have : IsProbabilityMeasure P := isProbabilityMeasure_normalizeMeasure hc
  set k₁ : ℝ≥0 := (totalMass p).toNNReal
  set k₂ : ℝ≥0 := c'.toNNReal
  have hk₁ : k₁ ≠ 0 := (Real.toNNReal_pos.mpr hc).ne'
  have hk₂ : k₂ ≠ 0 := (Real.toNNReal_pos.mpr hc').ne'
  set r : ℝ≥0 := k₂⁻¹ * k₁
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hk₂) hk₁
  have hscale : klDiv p (ENNReal.ofReal c' • Q) = (k₂ : ℝ≥0∞) * klDiv (r • P) Q := by
    rw [← nnreal_smul_normalizeMeasure p, ENNReal.ofReal, Measure.coe_nnreal_smul]
    change klDiv (k₁ • P) (k₂ • Q) = (k₂ : ℝ≥0∞) * klDiv (r • P) Q
    rw [klDiv_smul_right_eq_smul_left hk₂, smul_smul]
  by_cases hkl : klDiv P Q = ⊤
  · have hrPQ_top : klDiv (r • P) Q = ⊤ := by
      rw [klDiv_eq_top_iff] at hkl ⊢
      intro hac hint
      have hP_eq : P = r⁻¹ • (r • P) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hPQ : P ≪ Q := hP_eq ▸ hac.smul_left r⁻¹
      refine hkl hPQ ?_
      have hintP0 : Integrable (llr (r • P) Q) P := by
        have h1 : Integrable (llr (r • P) Q) (r⁻¹ • (r • P)) := hint.smul_measure_nnreal
        rwa [← hP_eq] at h1
      have hint' : Integrable (fun x ↦ llr P Q x + Real.log r) P :=
        (integrable_congr (llr_smul_nnreal_left hPQ r hr)).mp hintP0
      have hsub : llr P Q = fun x ↦ (llr P Q x + Real.log r) - Real.log r :=
        funext fun x ↦ by ring
      exact hsub ▸ hint'.sub (integrable_const (Real.log r))
    rw [hscale, hrPQ_top, ENNReal.mul_top (by simpa using hk₂),
      show klDiv (normalizeMeasure p) Q = ⊤ from hkl,
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', top_add]
  · obtain ⟨hPQ, hint⟩ := klDiv_ne_top_iff.mp hkl
    have hr_int : Integrable (llr (r • P) Q) (r • P) := by
      refine Integrable.smul_measure_nnreal ?_
      rw [integrable_congr (llr_smul_nnreal_left hPQ r hr)]
      exact hint.add (integrable_const _)
    have hr_ne_top : klDiv (r • P) Q ≠ ⊤ := klDiv_ne_top (hPQ.smul_left r) hr_int
    have htoReal := toReal_klDiv_smul_left hPQ hint r
    rw [probReal_univ, probReal_univ, mul_one, mul_one] at htoReal
    have hk₁_coe : (k₁ : ℝ) = totalMass p := Real.coe_toNNReal _ hc.le
    have hk₂_coe : (k₂ : ℝ) = c' := Real.coe_toNNReal _ hc'.le
    have hr_coe : (r : ℝ) = totalMass p / c' := by
      simp only [r, NNReal.coe_mul, NNReal.coe_inv, hk₁_coe, hk₂_coe]; ring
    have hprod_real : (k₂ : ℝ) * (klDiv (r • P) Q).toReal =
        totalMass p * (klDiv P Q).toReal + massKLTerm c' (totalMass p) := by
      rw [htoReal, hk₂_coe, hr_coe, massKLTerm_def]; field_simp [hc'.ne']; ring
    rw [hscale, ← ENNReal.ofReal_coe_nnreal, ← ENNReal.ofReal_toReal hr_ne_top,
      ← ENNReal.ofReal_mul (NNReal.coe_nonneg k₂), hprod_real,
      ENNReal.ofReal_add (mul_nonneg hc.le ENNReal.toReal_nonneg) (massKLTerm_nonneg hc' hc.le),
      ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hkl]

section GaussianKLResults

variable [DecidableEq ι]

@[grind =]
theorem klDiv_zero_unbalancedGaussian (c' : ℝ) (m' : EuclideanSpace ℝ ι) (S' : Matrix ι ι ℝ) :
    klDiv 0 (unbalancedGaussian c' m' S') = ENNReal.ofReal c' := by
  rw [klDiv_zero_left, unbalancedGaussian_def, smul_apply, measure_univ, smul_eq_mul, mul_one]

/-- Relative entropy between two nondegenerate unbalanced Gaussians (`0 ≤ c`, `0 < c'`,
`S.PosDef`, `S'.PosDef`) is finite. -/
theorem klDiv_unbalancedGaussian_ne_top {c c' : ℝ} (hc : 0 ≤ c) (hc' : 0 < c')
    {m m' : EuclideanSpace ℝ ι} {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') ≠ ⊤ := by
  rcases hc.eq_or_lt with rfl | hc_pos
  · simp
  · rw [unbalancedGaussian_def c' m' S', klDiv_eq_smul_klDiv_normalizeMeasure_add _ _ hc',
      totalMass_unbalancedGaussian hc_pos.le, normalizeMeasure_unbalancedGaussian hc_pos]
    exact ENNReal.add_ne_top.mpr
      ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (klDiv_multivariateGaussian_ne_top hS hS'),
        ENNReal.ofReal_ne_top⟩

/-- Extended-nonnegative closed-form relative entropy between two positive-mass nondegenerate
unbalanced Gaussian measures on `EuclideanSpace ℝ ι`. -/
theorem klDiv_unbalancedGaussian {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ ι) {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') =
      ENNReal.ofReal (c * (2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
        (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫)) + massKLTerm c' c) := by
  have hinner_nonneg : 0 ≤ 2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
      (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫) :=
    toReal_klDiv_multivariateGaussian m m' hS hS' ▸ ENNReal.toReal_nonneg
  rw [unbalancedGaussian_def c' m' S', klDiv_eq_smul_klDiv_normalizeMeasure_add _ _ hc',
    totalMass_unbalancedGaussian hc.le, normalizeMeasure_unbalancedGaussian hc,
    klDiv_multivariateGaussian m m' hS hS', ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (mul_nonneg hc.le hinner_nonneg) (massKLTerm_nonneg hc' hc.le)]

/-- Real-valued closed-form relative entropy between two positive-mass nondegenerate unbalanced
Gaussian measures on `EuclideanSpace ℝ ι`. -/
theorem toReal_klDiv_unbalancedGaussian {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ ι) {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    (klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S')).toReal =
      c * (2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
        (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫)) + massKLTerm c' c := by
  have hinner_nonneg : 0 ≤ 2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
      (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫) :=
    toReal_klDiv_multivariateGaussian m m' hS hS' ▸ ENNReal.toReal_nonneg
  rw [klDiv_unbalancedGaussian hc hc' m m' hS hS',
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hc.le hinner_nonneg)
      (massKLTerm_nonneg hc' hc.le))]

/-- **Unbalanced Gaussian Pythagorean identity**: for any finite-second-moment measure `p` of
mass `c > 0` whose normalized measure has mean `m` and positive-definite covariance `S`, and any
nondegenerate unbalanced Gaussian reference `unbalancedGaussian c' m' S'` (`c' > 0`, `S'.PosDef`),
`klDiv p (unbalancedGaussian c' m' S')` equals `klDiv p (unbalancedGaussian c m S)` plus
`klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S')`. -/
theorem klDiv_eq_klDiv_unbalancedGaussian_add {p : Measure (EuclideanSpace ℝ ι)}
    (hp : HasFiniteSecondMoment p) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmass : totalMass p = c) (hm : ∫ x, x ∂normalizeMeasure p = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure p) = S)
    (m' : EuclideanSpace ℝ ι) {S' : Matrix ι ι ℝ} (hS' : S'.PosDef) :
    klDiv p (unbalancedGaussian c' m' S') =
      klDiv p (unbalancedGaussian c m S) +
        klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') := by
  have := hp.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure p) :=
    isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  have hmem : MemLp id 2 (normalizeMeasure p) := memLp_two_normalizeMeasure hp.memLp_two
  rw [unbalancedGaussian_def c' m' S', klDiv_eq_smul_klDiv_normalizeMeasure_add p _ hc',
    klDiv_eq_smul_klDiv_normalizeMeasure_add (unbalancedGaussian c m S) _ hc',
    unbalancedGaussian_def c m S, klDiv_eq_smul_klDiv_normalizeMeasure_add p _ hc,
    hmass, massKLTerm_self, ENNReal.ofReal_zero, add_zero,
    ← unbalancedGaussian_def c m S, totalMass_unbalancedGaussian hc.le,
    normalizeMeasure_unbalancedGaussian hc,
    klDiv_eq_klDiv_multivariateGaussian_add hmem hS hm hcov m' hS', mul_add, add_assoc]

/-- **Unbalanced Gaussian moment-projection optimality** (parameterized positive-definite form):
among all finite-second-moment measures `p` of mass `c > 0` whose normalized measure has mean `m`
and positive-definite covariance `S`, `unbalancedGaussian c m S` minimizes relative entropy
against `unbalancedGaussian c' m' S'`. -/
theorem klDiv_unbalancedGaussian_le_klDiv {p : Measure (EuclideanSpace ℝ ι)}
    (hp : HasFiniteSecondMoment p) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmass : totalMass p = c) (hm : ∫ x, x ∂normalizeMeasure p = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure p) = S)
    (m' : EuclideanSpace ℝ ι) {S' : Matrix ι ι ℝ} (hS' : S'.PosDef) :
    klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') ≤
      klDiv p (unbalancedGaussian c' m' S') := by
  rw [klDiv_eq_klDiv_unbalancedGaussian_add hp hc hc' hS hmass hm hcov m' hS']
  exact le_add_self

/-- **Unique attainment in unbalanced Gaussian moment projection** (parameterized form): when
`klDiv p (unbalancedGaussian c' m' S') ≠ ⊤`, equality with the unbalanced Gaussian lower bound
holds if and only if `p = unbalancedGaussian c m S`. -/
theorem klDiv_eq_klDiv_unbalancedGaussian_iff {p : Measure (EuclideanSpace ℝ ι)}
    (hp : HasFiniteSecondMoment p) {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    {m : EuclideanSpace ℝ ι} {S : Matrix ι ι ℝ} (hS : S.PosDef)
    (hmass : totalMass p = c) (hm : ∫ x, x ∂normalizeMeasure p = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure p) = S)
    {m' : EuclideanSpace ℝ ι} {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (hfin : klDiv p (unbalancedGaussian c' m' S') ≠ ⊤) :
    klDiv p (unbalancedGaussian c' m' S') =
        klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') ↔
      p = unbalancedGaussian c m S := by
  have := hp.isFiniteMeasure
  refine ⟨fun heq ↦ ?_, fun hp_eq ↦ by rw [hp_eq]⟩
  have hne : klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S') ≠ ⊤ := heq ▸ hfin
  rw [klDiv_eq_klDiv_unbalancedGaussian_add hp hc hc' hS hmass hm hcov m' hS'] at heq
  nth_rw 2 [← zero_add (klDiv (unbalancedGaussian c m S) (unbalancedGaussian c' m' S'))] at heq
  exact klDiv_eq_zero_iff.mp ((ENNReal.add_left_inj hne).mp heq)

/-- **Unconditional unbalanced Gaussian moment-projection optimality**: for *every* measure `p`
with `HasFiniteSecondMoment p` (including `totalMass p = 0` and degenerate covariances where the
right-hand side is automatically `⊤`), the moment-matched unbalanced Gaussian with mass
`totalMass p`, mean `∫ x, x ∂normalizeMeasure p`, and covariance
`TauCeti.covMatrix (normalizeMeasure p)` attains less or equal relative entropy against
`unbalancedGaussian c' m' S'`. -/
theorem klDiv_unbalancedGaussian_covMatrix_le_klDiv {p : Measure (EuclideanSpace ℝ ι)}
    (hp : HasFiniteSecondMoment p) {c' : ℝ} (hc' : 0 < c') (m' : EuclideanSpace ℝ ι)
    {S' : Matrix ι ι ℝ} (hS' : S'.PosDef) :
    klDiv (unbalancedGaussian (totalMass p) (∫ x, x ∂normalizeMeasure p)
        (TauCeti.covMatrix (normalizeMeasure p)))
        (unbalancedGaussian c' m' S') ≤
      klDiv p (unbalancedGaussian c' m' S') := by
  have := hp.isFiniteMeasure
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm
    subst hp0; simp
  · by_cases hkl : klDiv p (unbalancedGaussian c' m' S') = ⊤
    · rw [hkl]; exact le_top
    · exact klDiv_unbalancedGaussian_le_klDiv hp hc hc'
        (posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hp hc hc' hS' hkl) rfl rfl rfl m' hS'

/-- **Unconditional equality characterization for unbalanced Gaussian moment projection**: when
`klDiv p (unbalancedGaussian c' m' S') ≠ ⊤`, equality with the moment-matched unbalanced Gaussian
lower bound holds if and only if `p` equals its moment-matched unbalanced Gaussian. -/
theorem klDiv_eq_klDiv_unbalancedGaussian_covMatrix_iff {p : Measure (EuclideanSpace ℝ ι)}
    (hp : HasFiniteSecondMoment p) {c' : ℝ} (hc' : 0 < c') {m' : EuclideanSpace ℝ ι}
    {S' : Matrix ι ι ℝ} (hS' : S'.PosDef)
    (hfin : klDiv p (unbalancedGaussian c' m' S') ≠ ⊤) :
    klDiv p (unbalancedGaussian c' m' S') =
        klDiv (unbalancedGaussian (totalMass p) (∫ x, x ∂normalizeMeasure p)
            (TauCeti.covMatrix (normalizeMeasure p)))
          (unbalancedGaussian c' m' S') ↔
      p = unbalancedGaussian (totalMass p) (∫ x, x ∂normalizeMeasure p)
          (TauCeti.covMatrix (normalizeMeasure p)) := by
  have := hp.isFiniteMeasure
  rcases (totalMass_nonneg p).eq_or_lt with h0 | hc
  · have hp0 : p = 0 := (totalMass_eq_zero_iff p).mp h0.symm
    subst hp0; simp
  · exact klDiv_eq_klDiv_unbalancedGaussian_iff hp hc hc'
      (posDef_covMatrix_normalizeMeasure_of_klDiv_ne_top hp hc hc' hS' hfin) rfl rfl rfl hS' hfin

end GaussianKLResults

end UnbalancedGaussianKL

end Papers.arxiv_2605_04246
