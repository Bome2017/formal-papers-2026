module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, Kenji
   Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems",
   arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Haruto Nakashima, Siddhartha Ganguly, and
Kenji Kashima, "Unbalanced Optimal Transport and Density Control for Discrete-Time Linear
Systems", arXiv:2605.06391, https://arxiv.org/abs/2605.06391. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See Papers/arxiv_2605_06391/README.md.
-/
public import PaperLib.InformationTheory.KullbackLeibler.MultivariateGaussian
public import TauCeti.MeasureTheory.OptimalTransport.Wasserstein.Gaussian.Basic

import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Finite-Moment Measures, Scaled Gaussians, and Generalized KL Divergence

This module formalizes the measure-theoretic preliminaries, scaled Gaussian measures, and the
Gaussian minimum-KL projection theorem of Haruto Nakashima, Siddhartha Ganguly, and Kenji Kashima,
*Unbalanced Optimal Transport and Density Control for Discrete-Time Linear Systems*
(`arXiv:2605.06391`, Sections 2 and 4.1).

## Main declarations

* `Papers.arxiv_2605_06391.MemFiniteMomentPlus`, `Papers.arxiv_2605_06391.measureMass`,
  `Papers.arxiv_2605_06391.normalizeMeasure`, `Papers.arxiv_2605_06391.scaledGaussian`,
  `Papers.arxiv_2605_06391.posDef_covMatrix_of_absolutelyContinuous_volume`,
  `Papers.arxiv_2605_06391.posDef_covMatrix_normalizeMeasure_of_ac_volume`.
* `Papers.arxiv_2605_06391.massScalarDiv`,
  `Papers.arxiv_2605_06391.klDiv_eq_mul_klDiv_normalizeMeasure_add`,
  `Papers.arxiv_2605_06391.klDiv_scaledGaussian`,
  `Papers.arxiv_2605_06391.toReal_klDiv_scaledGaussian`,
  `Papers.arxiv_2605_06391.klDiv_scaledGaussian_le_klDiv`,
  `Papers.arxiv_2605_06391.klDiv_eq_klDiv_scaledGaussian_iff`.

## Source correspondence

* Section 2 in `arXiv:2605.06391`:
  `MemFiniteMomentPlus`, `measureMass`, `normalizeMeasure`, `scaledGaussian`,
  `massScalarDiv`, `klDiv_eq_mul_klDiv_normalizeMeasure_add`.
* Section 4.1, Proposition 2 in `arXiv:2605.06391`:
  `klDiv_scaledGaussian`, `toReal_klDiv_scaledGaussian`,
  `klDiv_scaledGaussian_le_klDiv`, `klDiv_eq_klDiv_scaledGaussian_iff`.

## Formalization Notes

* **Generalized KL mass-correction sign typo in Section 2**: In
  `arXiv:2605.06391`, the unnumbered display in Section 2 writes
  $-\int_{\mathbb{R}^d} \mathrm{d}\beta + \int_{\mathbb{R}^d} \mathrm{d}\alpha$, whereas the rest
  of the paper (notably $\phi_\nu(c) = c \log(c / c_\nu) - c + c_\nu$ in `\label{eq:def-of-psi}`)
  uses the standard nonnegative Csiszár generalized relative entropy convention
  $+\int_{\mathbb{R}^d} \mathrm{d}\beta - \int_{\mathbb{R}^d} \mathrm{d}\alpha$, formalized by
  `InformationTheory.klDiv`.
* **Unbound reference mass $c' > 0$ in Proposition 2**: In
  `arXiv:2605.06391`, $c'$ appears in $D_{\mathrm{KL}}(\pi \parallel c'\mathcal{N}(m', \Sigma'))$
  without being listed in the preamble `Fix c > 0, ...`; we include `hc' : 0 < c'` explicitly,
  matching Section 3.1's positivity condition on Gaussian reference masses.
-/

public section

namespace Papers.arxiv_2605_06391

open MeasureTheory ProbabilityTheory InformationTheory Matrix Ring Set
open scoped ENNReal NNReal MatrixOrder RealInnerProductSpace

/-! ### 1. Finite-moment nonnegative measures, mass, normalization, and scaled Gaussians -/

section FiniteMomentPlusBasic

variable {E : Type*} [MeasurableSpace E] [NormedAddCommGroup E]

/-- A nonnegative Borel measure `μ` on a normed group `E` belongs to $\mathcal{M}_p^+(E)$
(`MemFiniteMomentPlus p μ`) when `μ` is finite and `x ↦ ‖x‖ ^ p` is `μ`-integrable. -/
def MemFiniteMomentPlus (p : ℝ) (μ : Measure E) : Prop :=
  IsFiniteMeasure μ ∧ Integrable (fun x ↦ ‖x‖ ^ p) μ

theorem memFiniteMomentPlus_def (p : ℝ) (μ : Measure E) :
    MemFiniteMomentPlus p μ = (IsFiniteMeasure μ ∧ Integrable (fun x ↦ ‖x‖ ^ p) μ) := (rfl)

@[simp, grind =] theorem memFiniteMomentPlus_iff {p : ℝ} {μ : Measure E} :
    MemFiniteMomentPlus p μ ↔ IsFiniteMeasure μ ∧ Integrable (fun x ↦ ‖x‖ ^ p) μ := Iff.rfl

theorem MemFiniteMomentPlus.isFiniteMeasure {p : ℝ} {μ : Measure E}
    (hμ : MemFiniteMomentPlus p μ) : IsFiniteMeasure μ := hμ.1

theorem MemFiniteMomentPlus.integrable_norm_rpow {p : ℝ} {μ : Measure E}
    (hμ : MemFiniteMomentPlus p μ) : Integrable (fun x ↦ ‖x‖ ^ p) μ := hμ.2

/-- The zero measure belongs to `MemFiniteMomentPlus p` for every exponent `p`. -/
theorem memFiniteMomentPlus_zero (p : ℝ) : MemFiniteMomentPlus p (0 : Measure E) :=
  ⟨inferInstance, integrable_zero_measure⟩

/-- Scaling by a finite scalar in `ℝ≥0∞` preserves `MemFiniteMomentPlus p`. -/
theorem MemFiniteMomentPlus.smul {p : ℝ} {μ : Measure E} (hμ : MemFiniteMomentPlus p μ)
    {c : ℝ≥0∞} (hc : c ≠ ∞) : MemFiniteMomentPlus p (c • μ) := by
  have := hμ.1
  refine ⟨⟨?_⟩, hμ.2.smul_measure hc⟩
  rw [smul_apply, smul_eq_mul]; exact ENNReal.mul_lt_top hc.lt_top (measure_lt_top μ Set.univ)

/-- Scaling by `ENNReal.ofReal c` preserves `MemFiniteMomentPlus p`. -/
theorem MemFiniteMomentPlus.smul_ofReal {p : ℝ} {μ : Measure E} (hμ : MemFiniteMomentPlus p μ)
    (c : ℝ) : MemFiniteMomentPlus p (ENNReal.ofReal c • μ) :=
  hμ.smul ENNReal.ofReal_ne_top

end FiniteMomentPlusBasic

section FiniteMomentPlusSecond

/-- On a second-countable space with measurable open sets, `MemFiniteMomentPlus 2 μ` is equivalent
to `IsFiniteMeasure μ ∧ MemLp id 2 μ`. -/
theorem memFiniteMomentPlus_two_iff_memLp {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E} :
    MemFiniteMomentPlus 2 μ ↔ IsFiniteMeasure μ ∧ MemLp id 2 μ := by
  rw [memFiniteMomentPlus_iff, memLp_two_iff_integrable_sq_norm aestronglyMeasurable_id]
  simp only [id_eq, Real.rpow_two]

/-- Every measure in `MemFiniteMomentPlus 2` on a second-countable space with measurable open sets
satisfies `MemLp id 2`. -/
theorem MemFiniteMomentPlus.memLp_two {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    (hμ : MemFiniteMomentPlus 2 μ) : MemLp id 2 μ :=
  (memFiniteMomentPlus_two_iff_memLp.mp hμ).2

/-- First marginal of a `MemFiniteMomentPlus p` product measure (`0 ≤ p`) belongs to
`MemFiniteMomentPlus p`. -/
theorem MemFiniteMomentPlus.fst {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace X]
    {p : ℝ} {π : Measure (X × Y)} (hπ : MemFiniteMomentPlus p π) (hp : 0 ≤ p) :
    MemFiniteMomentPlus p π.fst := by
  have := hπ.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.fst, integrable_map_measure (by fun_prop) measurable_fst.aemeasurable]
  refine hπ.2.mono' ((by fun_prop : Measurable fun x : X ↦ ‖x‖ ^ p).comp
    measurable_fst).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_fst_le z) hp

/-- Second marginal of a `MemFiniteMomentPlus p` product measure (`0 ≤ p`) belongs to
`MemFiniteMomentPlus p`. -/
theorem MemFiniteMomentPlus.snd {X Y : Type*} [NormedAddCommGroup X] [NormedAddCommGroup Y]
    [MeasurableSpace X] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    {p : ℝ} {π : Measure (X × Y)} (hπ : MemFiniteMomentPlus p π) (hp : 0 ≤ p) :
    MemFiniteMomentPlus p π.snd := by
  have := hπ.1
  refine ⟨inferInstance, ?_⟩
  rw [Measure.snd, integrable_map_measure (by fun_prop) measurable_snd.aemeasurable]
  refine hπ.2.mono' ((by fun_prop : Measurable fun y : Y ↦ ‖y‖ ^ p).comp
    measurable_snd).aestronglyMeasurable (.of_forall fun z ↦ ?_)
  dsimp only [Function.comp_apply]
  rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) _)]
  exact Real.rpow_le_rpow (norm_nonneg _) (norm_snd_le z) hp

/-- Under any `MemFiniteMomentPlus 2` measure on `E × E`, the quadratic displacement cost
`z ↦ ‖z.2 - z.1‖ ^ 2` is integrable. -/
theorem MemFiniteMomentPlus.integrable_norm_sub_sq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} (hπ : MemFiniteMomentPlus 2 π) :
    Integrable (fun z ↦ ‖z.2 - z.1‖ ^ 2) π := by
  have hnorm : Integrable (fun z : E × E ↦ 4 * ‖z‖ ^ 2) π := by
    simpa only [Real.rpow_two] using hπ.2.const_mul 4
  refine hnorm.mono' (by fun_prop) (.of_forall fun z ↦ ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  have hle : ‖z.2 - z.1‖ ≤ 2 * ‖z‖ :=
    (norm_sub_le _ _).trans ((add_le_add (norm_snd_le z) (norm_fst_le z)).trans_eq (by ring))
  nlinarith [norm_nonneg (z.2 - z.1), norm_nonneg z]

/-- Under any `MemFiniteMomentPlus 2` measure on `E × E`, the lower integral of
`ENNReal.ofReal (‖z.2 - z.1‖ ^ 2)` equals `ENNReal.ofReal` of the Bochner integral. -/
theorem MemFiniteMomentPlus.lintegral_norm_sub_sq_eq {E : Type*} [NormedAddCommGroup E]
    [MeasurableSpace E] [OpensMeasurableSpace E] [SecondCountableTopology E]
    {π : Measure (E × E)} (hπ : MemFiniteMomentPlus 2 π) :
    ∫⁻ z, ENNReal.ofReal (‖z.2 - z.1‖ ^ 2) ∂π = ENNReal.ofReal (∫ z, ‖z.2 - z.1‖ ^ 2 ∂π) :=
  (ofReal_integral_eq_lintegral_ofReal hπ.integrable_norm_sub_sq
    (.of_forall fun _ ↦ sq_nonneg _)).symm

end FiniteMomentPlusSecond

section MassAndNormalization

variable {α : Type*} [MeasurableSpace α]

/-- Real total mass $\int \mathrm{d}\mu = \mu(\mathrm{univ}).\mathrm{toReal}$ of a measure `μ`. -/
noncomputable def measureMass (μ : Measure α) : ℝ := μ.real Set.univ

theorem measureMass_def (μ : Measure α) : measureMass μ = μ.real Set.univ := (rfl)

theorem measureMass_nonneg (μ : Measure α) : 0 ≤ measureMass μ := measureReal_nonneg

@[simp, grind =] theorem measureMass_zero : measureMass (0 : Measure α) = 0 := by
  simp [measureMass_def]

@[simp, grind =] theorem measureMass_prob (μ : Measure α) [IsProbabilityMeasure μ] :
    measureMass μ = 1 := by simp [measureMass_def]

@[simp, grind =] theorem measureMass_smul (c : ℝ≥0∞) (μ : Measure α) :
    measureMass (c • μ) = c.toReal * measureMass μ := by
  simp [measureMass_def, measureReal_def, ENNReal.toReal_mul]

@[simp, grind =] theorem measureMass_nnreal_smul (c : ℝ≥0) (μ : Measure α) :
    measureMass (c • μ) = c * measureMass μ := by simp [measureMass_def]

theorem measureMass_ofReal_smul {c : ℝ} (hc : 0 ≤ c) (μ : Measure α) :
    measureMass (ENNReal.ofReal c • μ) = c * measureMass μ := by
  rw [measureMass_smul, ENNReal.toReal_ofReal hc]

@[simp, grind =] theorem measureMass_fst {β : Type*} [MeasurableSpace β] (π : Measure (α × β)) :
    measureMass π.fst = measureMass π := by
  simp [measureMass_def, measureReal_def, Measure.fst_univ]

@[simp, grind =] theorem measureMass_snd {β : Type*} [MeasurableSpace β] (π : Measure (α × β)) :
    measureMass π.snd = measureMass π := by
  simp [measureMass_def, measureReal_def, Measure.snd_univ]

theorem measureMass_map_of_aemeasurable {β : Type*} [MeasurableSpace β] {f : α → β}
    {μ : Measure α} (hf : AEMeasurable f μ) : measureMass (μ.map f) = measureMass μ := by
  simp [measureMass_def, measureReal_def, Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]

@[simp, grind =] theorem measureMass_map {β : Type*} [MeasurableSpace β] {f : α → β}
    (hf : Measurable f) (μ : Measure α) : measureMass (μ.map f) = measureMass μ :=
  measureMass_map_of_aemeasurable hf.aemeasurable

@[simp, grind =] theorem ofReal_measureMass (μ : Measure α) [IsFiniteMeasure μ] :
    ENNReal.ofReal (measureMass μ) = μ Set.univ :=
  ENNReal.ofReal_toReal (measure_ne_top μ Set.univ)

/-- A finite measure has strictly positive `measureMass` if and only if it is nonzero. -/
theorem measureMass_pos_iff {μ : Measure α} [IsFiniteMeasure μ] :
    0 < measureMass μ ↔ μ ≠ 0 := by
  rw [measureMass_def, measureReal_def, ENNReal.toReal_pos_iff, ne_eq,
    ← Measure.measure_univ_eq_zero, pos_iff_ne_zero]
  exact ⟨fun h ↦ h.1, fun h ↦ ⟨h, measure_lt_top μ Set.univ⟩⟩

/-- Normalized measure $(\mu(\mathrm{univ}))^{-1} \cdot \mu$ associated with `μ`. -/
noncomputable def normalizeMeasure (μ : Measure α) : Measure α := (μ Set.univ)⁻¹ • μ

theorem normalizeMeasure_def (μ : Measure α) : normalizeMeasure μ = (μ Set.univ)⁻¹ • μ := (rfl)

@[simp, grind =] theorem normalizeMeasure_zero : normalizeMeasure (0 : Measure α) = 0 := by
  simp [normalizeMeasure_def]

@[simp, grind =] theorem normalizeMeasure_of_isProbabilityMeasure (μ : Measure α)
    [IsProbabilityMeasure μ] : normalizeMeasure μ = μ := by simp [normalizeMeasure_def]

/-- `normalizeMeasure μ` is a finite measure whenever `μ` is finite. -/
instance instIsFiniteMeasureNormalizeMeasure (μ : Measure α) [IsFiniteMeasure μ] :
    IsFiniteMeasure (normalizeMeasure μ) := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · rw [normalizeMeasure_zero]; infer_instance
  · have huniv : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
    refine ⟨?_⟩
    rw [normalizeMeasure_def, smul_apply, smul_eq_mul,
      ENNReal.inv_mul_cancel huniv (measure_ne_top μ Set.univ)]
    exact ENNReal.one_lt_top

/-- When a finite measure `μ` has positive mass, `normalizeMeasure μ` is a probability measure. -/
theorem isProbabilityMeasure_normalizeMeasure {μ : Measure α} [IsFiniteMeasure μ]
    (hpos : 0 < measureMass μ) : IsProbabilityMeasure (normalizeMeasure μ) := by
  have huniv : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp (measureMass_pos_iff.mp hpos)
  refine ⟨?_⟩
  rw [normalizeMeasure_def, smul_apply, smul_eq_mul,
    ENNReal.inv_mul_cancel huniv (measure_ne_top μ Set.univ)]

@[simp, grind =] theorem measure_univ_smul_normalizeMeasure (μ : Measure α) [IsFiniteMeasure μ] :
    μ Set.univ • normalizeMeasure μ = μ := by
  rcases eq_or_ne μ 0 with rfl | hμ
  · simp
  · have huniv : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hμ
    rw [normalizeMeasure_def, smul_smul,
      ENNReal.mul_inv_cancel huniv (measure_ne_top μ Set.univ), one_smul]

/-- Scaling `normalizeMeasure μ` by `ENNReal.ofReal (measureMass μ)` recovers `μ`. -/
@[grind =] theorem smul_normalizeMeasure (μ : Measure α) [IsFiniteMeasure μ] :
    ENNReal.ofReal (measureMass μ) • normalizeMeasure μ = μ := by
  rw [ofReal_measureMass, measure_univ_smul_normalizeMeasure]

@[simp, grind =] theorem normalizeMeasure_ofReal_smul_prob {c : ℝ} (hc : 0 < c) (μ : Measure α)
    [IsProbabilityMeasure μ] : normalizeMeasure (ENNReal.ofReal c • μ) = μ := by
  have hc0 : ENNReal.ofReal c ≠ 0 := (ENNReal.ofReal_pos.mpr hc).ne'
  rw [normalizeMeasure_def, smul_apply, measure_univ, smul_eq_mul, mul_one, smul_smul,
    ENNReal.inv_mul_cancel hc0 ENNReal.ofReal_ne_top, one_smul]

/-- For any finite measure `μ`, `normalizeMeasure μ ≪ ν` is equivalent to `μ ≪ ν`. -/
theorem absolutelyContinuous_normalizeMeasure_iff {μ ν : Measure α} [IsFiniteMeasure μ] :
    normalizeMeasure μ ≪ ν ↔ μ ≪ ν :=
  ⟨fun h ↦ smul_normalizeMeasure μ ▸ h.smul_left _, fun h ↦ normalizeMeasure_def μ ▸ h.smul_left _⟩

end MassAndNormalization

/-- Normalizing a `MemFiniteMomentPlus 2` measure yields a square-integrable identity map. -/
theorem memLp_two_normalizeMeasure {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E]
    [OpensMeasurableSpace E] [SecondCountableTopology E] {μ : Measure E}
    (hμ : MemFiniteMomentPlus 2 μ) : MemLp id 2 (normalizeMeasure μ) := by
  have := hμ.1
  rcases eq_or_ne μ 0 with rfl | hne
  · simp
  · have huniv : μ Set.univ ≠ 0 := mt Measure.measure_univ_eq_zero.mp hne
    rw [normalizeMeasure_def]
    exact hμ.memLp_two.smul_measure (ENNReal.inv_lt_top.mpr (pos_iff_ne_zero.mpr huniv)).ne

section ScaledGaussian

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Nonnegative Gaussian measure $c\,\mathcal{N}(m, S)$ on `EuclideanSpace ℝ ι` obtained by scaling
`multivariateGaussian m S` by `ENNReal.ofReal c`. -/
noncomputable def scaledGaussian (c : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    Measure (EuclideanSpace ℝ ι) :=
  ENNReal.ofReal c • multivariateGaussian m S

theorem scaledGaussian_def (c : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    scaledGaussian c m S = ENNReal.ofReal c • multivariateGaussian m S := (rfl)

/-- Every `scaledGaussian c m S` is a finite measure. -/
instance instIsFiniteMeasureScaledGaussian (c : ℝ) (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    IsFiniteMeasure (scaledGaussian c m S) :=
  ⟨by rw [scaledGaussian_def, smul_apply, measure_univ, smul_eq_mul, mul_one]
      exact ENNReal.ofReal_lt_top⟩

@[simp] theorem scaledGaussian_zero_left {c : ℝ} (hc : c ≤ 0) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : scaledGaussian c m S = 0 := by
  rw [scaledGaussian_def, ENNReal.ofReal_eq_zero.mpr hc, zero_smul]

@[simp, grind =] theorem scaledGaussian_one_left (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    scaledGaussian 1 m S = multivariateGaussian m S := by
  rw [scaledGaussian_def, ENNReal.ofReal_one, one_smul]

@[simp, grind =] theorem measureMass_scaledGaussian {c : ℝ} (hc : 0 ≤ c) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : measureMass (scaledGaussian c m S) = c := by
  rw [scaledGaussian_def, measureMass_ofReal_smul hc, measureMass_prob, mul_one]

@[simp, grind =] theorem normalizeMeasure_scaledGaussian {c : ℝ} (hc : 0 < c)
    (m : EuclideanSpace ℝ ι) (S : Matrix ι ι ℝ) :
    normalizeMeasure (scaledGaussian c m S) = multivariateGaussian m S := by
  rw [scaledGaussian_def, normalizeMeasure_ofReal_smul_prob hc]

/-- Every `scaledGaussian c m S` belongs to `MemFiniteMomentPlus 2`. -/
theorem memFiniteMomentPlus_two_scaledGaussian (c : ℝ) (m : EuclideanSpace ℝ ι)
    (S : Matrix ι ι ℝ) : MemFiniteMomentPlus 2 (scaledGaussian c m S) :=
  (memFiniteMomentPlus_two_iff_memLp.mpr ⟨inferInstance, IsGaussian.memLp_two_id⟩).smul_ofReal c

/-- Every `scaledGaussian` with positive-definite covariance is Lebesgue absolutely continuous. -/
theorem scaledGaussian_absolutelyContinuous_volume (c : ℝ) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) : scaledGaussian c m S ≪ volume :=
  scaledGaussian_def c m S ▸ (multivariateGaussian_absolutelyContinuous_volume m hS).smul_left _

/-- Lebesgue measure is absolutely continuous with respect to `scaledGaussian c m S` (`0 < c`,
`S.PosDef`). -/
theorem volume_absolutelyContinuous_scaledGaussian {c : ℝ} (hc : 0 < c) (m : EuclideanSpace ℝ ι)
    {S : Matrix ι ι ℝ} (hS : S.PosDef) :
    (volume : Measure (EuclideanSpace ℝ ι)) ≪ scaledGaussian c m S :=
  scaledGaussian_def c m S ▸ (volume_absolutelyContinuous_multivariateGaussian m hS).smul_right
    (ENNReal.ofReal_pos.mpr hc).ne'

/-- Absolute continuity against `scaledGaussian c m S` (`0 < c`, `S.PosDef`) is equivalent to
absolute continuity against Lebesgue measure. -/
theorem absolutelyContinuous_scaledGaussian_iff_volume {c : ℝ} (hc : 0 < c)
    (m : EuclideanSpace ℝ ι) {S : Matrix ι ι ℝ} (hS : S.PosDef)
    {μ : Measure (EuclideanSpace ℝ ι)} : μ ≪ scaledGaussian c m S ↔ μ ≪ volume :=
  ⟨fun h ↦ h.trans (scaledGaussian_absolutelyContinuous_volume c m hS),
    fun h ↦ h.trans (volume_absolutelyContinuous_scaledGaussian hc m hS)⟩

end ScaledGaussian

/-- **Lebesgue-absolutely-continuous probability laws have positive-definite covariance**: if `P`
is a Borel probability measure on `EuclideanSpace ℝ (Fin d)` with finite second moment (`MemLp id 2
P`) and `P ≪ volume`, then `(TauCeti.covMatrix P).PosDef`. -/
theorem posDef_covMatrix_of_absolutelyContinuous_volume {d : ℕ}
    {P : Measure (EuclideanSpace ℝ (Fin d))} [IsProbabilityMeasure P]
    (hP : MemLp id 2 P) (hac : P ≪ volume) :
    (TauCeti.covMatrix P).PosDef := by
  have hpsd : (TauCeti.covMatrix P).PosSemidef := TauCeti.posSemidef_covMatrix P hP
  rw [Matrix.posDef_iff_dotProduct_mulVec]
  refine ⟨hpsd.isHermitian, fun v hv ↦ ?_⟩
  let u : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 v
  have hu : u ≠ 0 := fun h0 ↦ hv (congrArg WithLp.ofLp h0)
  have hquad_eq : star v ⬝ᵥ (TauCeti.covMatrix P).mulVec v =
      ∫ z, ⟪u, z - ∫ y, y ∂P⟫ ^ 2 ∂P := by
    have h1 : star v ⬝ᵥ (TauCeti.covMatrix P).mulVec v =
        ⟪u, (TauCeti.covMatrix P).toEuclideanLin u⟫ := by
      simp only [u, PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, star_trivial]
      exact Finset.sum_congr rfl fun i _ ↦ mul_comm _ _
    rw [h1, ← TauCeti.covarianceBilin_eq_covMatrix P hP u u, covarianceBilin_apply hP u u]
    exact integral_congr_ae (.of_forall fun z ↦ by simp [sq, id_eq])
  have hlin_mem : MemLp (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z - ∫ y, y ∂P⟫) 2 P :=
    (hP.sub (memLp_const _)).const_inner u
  have hint : Integrable (fun z : EuclideanSpace ℝ (Fin d) ↦ ⟪u, z - ∫ y, y ∂P⟫ ^ 2) P := by
    simpa only [Pi.mul_def, sq] using hlin_mem.integrable_mul hlin_mem
  have hnonneg : 0 ≤ star v ⬝ᵥ (TauCeti.covMatrix P).mulVec v :=
    hquad_eq ▸ integral_nonneg fun _ ↦ sq_nonneg _
  rcases hnonneg.eq_or_lt with hzero | hpos
  · exfalso
    have hae0 : ∀ᵐ z ∂P, ⟪u, z - ∫ y, y ∂P⟫ ^ 2 = 0 :=
      (integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _) hint).mp (hquad_eq ▸ hzero.symm)
    let p : Submodule ℝ (EuclideanSpace ℝ (Fin d)) := LinearMap.ker (innerSL ℝ u).toLinearMap
    have hptop : p ≠ ⊤ := fun htop ↦ hu <| inner_self_eq_zero.mp <|
      show ⟪u, u⟫ = 0 from (htop ▸ Submodule.mem_top : u ∈ p)
    set A : AffineSubspace ℝ (EuclideanSpace ℝ (Fin d)) :=
      AffineSubspace.mk' (∫ y, y ∂P) p with hA
    have hAtop : A ≠ ⊤ := fun h ↦ hptop <| by
      rw [← AffineSubspace.direction_mk' (∫ y, y ∂P) p, ← hA, h, AffineSubspace.direction_top]
    have hPA : P (A : Set (EuclideanSpace ℝ (Fin d))) = 0 :=
      hac (Measure.addHaar_affineSubspace volume A hAtop)
    have hPAc : P (A : Set (EuclideanSpace ℝ (Fin d)))ᶜ = 0 := by
      rw [← mem_ae_iff]
      filter_upwards [hae0] with z hz
      rw [hA, SetLike.mem_coe, AffineSubspace.mem_mk', vsub_eq_sub]
      exact sq_eq_zero_iff.mp hz
    have h1 : (1 : ℝ≥0∞) ≤ 0 :=
      calc (1 : ℝ≥0∞) = P ((A : Set (EuclideanSpace ℝ (Fin d))) ∪ (A : Set _)ᶜ) := by
              rw [Set.union_compl_self, measure_univ]
        _ ≤ P (A : Set _) + P (A : Set _)ᶜ := measure_union_le _ _
        _ = 0 := by rw [hPA, hPAc, add_zero]
    exact absurd h1 (by simp)
  · exact hpos

/-- For any `MemFiniteMomentPlus 2` measure `μ` on `EuclideanSpace ℝ (Fin d)` of positive mass that
is absolutely continuous with respect to Lebesgue measure, `TauCeti.covMatrix (normalizeMeasure μ)`
is positive definite. -/
theorem posDef_covMatrix_normalizeMeasure_of_ac_volume {d : ℕ}
    {μ : Measure (EuclideanSpace ℝ (Fin d))} (hpos : 0 < measureMass μ)
    (hμ : MemFiniteMomentPlus 2 μ) (hac : μ ≪ volume) :
    (TauCeti.covMatrix (normalizeMeasure μ)).PosDef := by
  have := hμ.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure μ) := isProbabilityMeasure_normalizeMeasure hpos
  exact posDef_covMatrix_of_absolutelyContinuous_volume (memLp_two_normalizeMeasure hμ)
    (absolutelyContinuous_normalizeMeasure_iff.mpr hac)

/-! ### 2. Scaled KL divergence decomposition and Gaussian minimum-KL projection -/

section MassScalarDiv

/-- Scalar mass divergence $\phi_\nu(c) = c \log(c / c_0) - c + c_0$ governing the total-mass
penalty in unbalanced relative entropy. -/
noncomputable def massScalarDiv (c c₀ : ℝ) : ℝ := c * Real.log (c / c₀) - c + c₀

/-- Definitional unfolding of `massScalarDiv`. -/
theorem massScalarDiv_def (c c₀ : ℝ) :
    massScalarDiv c c₀ = c * Real.log (c / c₀) - c + c₀ := (rfl)

@[simp, grind =] theorem massScalarDiv_zero_left (c₀ : ℝ) : massScalarDiv 0 c₀ = c₀ := by
  simp [massScalarDiv_def]

@[simp, grind =] theorem massScalarDiv_self (c : ℝ) : massScalarDiv c c = 0 := by
  by_cases hc : c = 0 <;> simp [massScalarDiv_def, hc]

theorem massScalarDiv_eq_mul_klFun {c c₀ : ℝ} (hc₀ : c₀ ≠ 0) :
    massScalarDiv c c₀ = c₀ * klFun (c / c₀) := by
  rw [massScalarDiv_def, klFun_apply]; field_simp; ring

theorem massScalarDiv_nonneg_of_nonneg {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 < c₀) :
    0 ≤ massScalarDiv c c₀ :=
  massScalarDiv_eq_mul_klFun hc₀.ne' ▸
    mul_nonneg hc₀.le (klFun_nonneg (div_nonneg hc hc₀.le))

/-- Nonnegativity of `massScalarDiv c c₀` for positive masses `0 < c` and `0 < c₀`. -/
theorem massScalarDiv_nonneg {c c₀ : ℝ} (hc : 0 < c) (hc₀ : 0 < c₀) :
    0 ≤ massScalarDiv c c₀ :=
  massScalarDiv_nonneg_of_nonneg hc.le hc₀

@[simp, grind =] theorem massScalarDiv_eq_zero_iff {c c₀ : ℝ} (hc : 0 ≤ c) (hc₀ : 0 < c₀) :
    massScalarDiv c c₀ = 0 ↔ c = c₀ := by
  rw [massScalarDiv_eq_mul_klFun hc₀.ne', mul_eq_zero, or_iff_right hc₀.ne',
    klFun_eq_zero_iff (div_nonneg hc hc₀.le), div_eq_one_iff_eq hc₀.ne']

end MassScalarDiv

/-- **Mass–probability splitting of generalized Kullback–Leibler divergence**: for any finite
measure `μ` of positive mass `c = measureMass μ`, any positive scalar `c'`, and any probability
measure `ν₀`, `klDiv μ (ENNReal.ofReal c' • ν₀)` decomposes in `ℝ≥0∞` into
`ENNReal.ofReal c * klDiv (normalizeMeasure μ) ν₀ + ENNReal.ofReal (massScalarDiv c c')`. -/
theorem klDiv_eq_mul_klDiv_normalizeMeasure_add {α : Type*} [MeasurableSpace α]
    {μ : Measure α} [IsFiniteMeasure μ] {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (hmass : measureMass μ = c) (ν₀ : Measure α) [IsProbabilityMeasure ν₀] :
    klDiv μ (ENNReal.ofReal c' • ν₀) =
      ENNReal.ofReal c * klDiv (normalizeMeasure μ) ν₀ +
        ENNReal.ofReal (massScalarDiv c c') := by
  set μ₀ := normalizeMeasure μ
  have : IsProbabilityMeasure μ₀ := isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  let cn : ℝ≥0 := ⟨c, hc.le⟩; let c'n : ℝ≥0 := ⟨c', hc'.le⟩
  have hcn : cn ≠ 0 := NNReal.coe_ne_zero.mp hc.ne'
  have hc'n : c'n ≠ 0 := NNReal.coe_ne_zero.mp hc'.ne'
  have hcn_coe : (cn : ℝ) = c := rfl; have hc'n_coe : (c'n : ℝ) = c' := rfl
  have hμ_eq : μ = cn • μ₀ := by
    change μ = (cn : ℝ≥0∞) • μ₀
    rw [← ENNReal.ofReal_coe_nnreal, hcn_coe]; exact (hmass ▸ smul_normalizeMeasure μ).symm
  have hν_eq : ENNReal.ofReal c' • ν₀ = c'n • ν₀ := by
    change ENNReal.ofReal c' • ν₀ = (c'n : ℝ≥0∞) • ν₀
    rw [← ENNReal.ofReal_coe_nnreal, hc'n_coe]
  let r : ℝ≥0 := c'n⁻¹ * cn
  have hr : r ≠ 0 := mul_ne_zero (inv_ne_zero hc'n) hcn
  have hscale : klDiv μ (ENNReal.ofReal c' • ν₀) = c'n * klDiv (r • μ₀) ν₀ := by
    rw [hμ_eq, hν_eq, klDiv_smul_right_eq_smul_left hc'n, smul_smul]
  by_cases hfin₀ : klDiv μ₀ ν₀ = ∞
  · have hr_top : klDiv (r • μ₀) ν₀ = ∞ := by
      by_contra hr_ne
      obtain ⟨hac_r, hint_r⟩ := klDiv_ne_top_iff.mp hr_ne
      have h1 : μ₀ = r⁻¹ • (r • μ₀) := by rw [smul_smul, inv_mul_cancel₀ hr, one_smul]
      have hμ₀_ac : μ₀ ≪ ν₀ := h1 ▸ hac_r.smul_left _
      have hint' : Integrable (llr (r • μ₀) ν₀) (r⁻¹ • (r • μ₀)) := hint_r.smul_measure_nnreal
      rw [smul_smul, inv_mul_cancel₀ hr, one_smul,
        integrable_congr (llr_smul_nnreal_left hμ₀_ac r hr)] at hint'
      have hsub := hint'.sub (integrable_const (Real.log r))
      have hint_μ₀ : Integrable (llr μ₀ ν₀) μ₀ :=
        (integrable_congr (.of_forall fun x ↦ by dsimp only [Pi.sub_apply]; ring)).mpr hsub
      exact absurd hfin₀ (klDiv_ne_top hμ₀_ac hint_μ₀)
    rw [hscale, hr_top, hfin₀, ENNReal.mul_top (ENNReal.coe_ne_zero.mpr hc'n),
      ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', top_add]
  · obtain ⟨hac₀, hint₀⟩ := klDiv_ne_top_iff.mp hfin₀
    have hint_r : Integrable (llr (r • μ₀) ν₀) (r • μ₀) :=
      ((integrable_congr (llr_smul_nnreal_left hac₀ r hr)).mpr
        (hint₀.add (integrable_const _))).smul_measure_nnreal
    have hr_ne : klDiv (r • μ₀) ν₀ ≠ ∞ := klDiv_ne_top (hac₀.smul_left r) hint_r
    have hr_coe : (r : ℝ) = c / c' := div_eq_inv_mul c c' ▸ rfl
    have htoReal : (c' : ℝ) * (klDiv (r • μ₀) ν₀).toReal =
        c * (klDiv μ₀ ν₀).toReal + massScalarDiv c c' := by
      rw [toReal_klDiv_smul_left hac₀ hint₀ r, probReal_univ, probReal_univ, mul_one, mul_one,
        hr_coe, massScalarDiv_def]; field_simp [hc'.ne']; ring
    calc klDiv μ (ENNReal.ofReal c' • ν₀)
        = (c'n : ℝ≥0∞) * ENNReal.ofReal (klDiv (r • μ₀) ν₀).toReal := by
          rw [hscale, ENNReal.ofReal_toReal hr_ne]
      _ = ENNReal.ofReal (c' * (klDiv (r • μ₀) ν₀).toReal) := by
          rw [← ENNReal.ofReal_coe_nnreal, hc'n_coe, ← ENNReal.ofReal_mul hc'.le]
      _ = ENNReal.ofReal c * klDiv μ₀ ν₀ + ENNReal.ofReal (massScalarDiv c c') := by
          rw [htoReal, ENNReal.ofReal_add (by positivity) (massScalarDiv_nonneg hc hc'),
            ENNReal.ofReal_mul hc.le, ENNReal.ofReal_toReal hfin₀]

section ScaledGaussianKL

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Generalized KL divergence between two positive-mass nondegenerate `scaledGaussian` measures is
finite. -/
theorem klDiv_scaledGaussian_ne_top {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ ι) {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    klDiv (scaledGaussian c m S) (scaledGaussian c' m' S') ≠ ∞ := by
  rw [scaledGaussian_def c' m' S',
    klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' (measureMass_scaledGaussian hc.le m S),
    normalizeMeasure_scaledGaussian hc]
  exact ENNReal.add_ne_top.mpr
    ⟨ENNReal.mul_ne_top ENNReal.ofReal_ne_top (klDiv_multivariateGaussian_ne_top hS hS'),
      ENNReal.ofReal_ne_top⟩

/-- Extended-nonnegative closed-form formula for the generalized KL divergence between two
positive-mass nondegenerate `scaledGaussian` measures. -/
theorem klDiv_scaledGaussian {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ ι) {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    klDiv (scaledGaussian c m S) (scaledGaussian c' m' S') =
      ENNReal.ofReal (c * (2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
        (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫)) +
        massScalarDiv c c') := by
  have hkl_nn : 0 ≤ 2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
      (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫) :=
    toReal_klDiv_multivariateGaussian m m' hS hS' ▸ ENNReal.toReal_nonneg
  rw [scaledGaussian_def c' m' S',
    klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' (measureMass_scaledGaussian hc.le m S),
    normalizeMeasure_scaledGaussian hc, klDiv_multivariateGaussian m m' hS hS',
    ← ENNReal.ofReal_mul hc.le,
    ← ENNReal.ofReal_add (mul_nonneg hc.le hkl_nn) (massScalarDiv_nonneg hc hc')]

/-- Real-valued closed-form formula for the generalized KL divergence between two positive-mass
nondegenerate `scaledGaussian` measures. -/
theorem toReal_klDiv_scaledGaussian {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ ι) {S S' : Matrix ι ι ℝ} (hS : S.PosDef) (hS' : S'.PosDef) :
    (klDiv (scaledGaussian c m S) (scaledGaussian c' m' S')).toReal =
      c * (2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
        (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫)) +
        massScalarDiv c c' := by
  have hkl_nn : 0 ≤ 2⁻¹ * (Real.log (S'.det / S.det) - (Fintype.card ι : ℝ) +
      (S'⁻¹ * S).trace + ⟪m' - m, S'⁻¹.toEuclideanLin (m' - m)⟫) :=
    toReal_klDiv_multivariateGaussian m m' hS hS' ▸ ENNReal.toReal_nonneg
  rw [klDiv_scaledGaussian hc hc' m m' hS hS',
    ENNReal.toReal_ofReal (add_nonneg (mul_nonneg hc.le hkl_nn) (massScalarDiv_nonneg hc hc'))]

end ScaledGaussianKL

/-- **Gaussian optimality for generalized KL divergence under fixed mass, mean, and covariance**:
among all `MemFiniteMomentPlus 2` measures `π` on `EuclideanSpace ℝ (Fin d)` of mass `c > 0` whose
normalized probability measure `normalizeMeasure π` has mean `m` and positive-semidefinite
covariance `S`, `scaledGaussian c m S` minimizes `klDiv · (scaledGaussian c' m' S')` for every
`c' > 0` and positive-definite `S'`. -/
theorem klDiv_scaledGaussian_le_klDiv {d : ℕ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ (Fin d)) {S S' : Matrix (Fin d) (Fin d) ℝ}
    (hS : S.PosSemidef) (hS' : S'.PosDef) {π : Measure (EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hmass : measureMass π = c)
    (hmean : ∫ x, x ∂normalizeMeasure π = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure π) = S) :
    klDiv (scaledGaussian c m S) (scaledGaussian c' m' S') ≤
      klDiv π (scaledGaussian c' m' S') := by
  have := hπ.isFiniteMeasure
  have hpos : 0 < measureMass π := by rwa [hmass]
  have : IsProbabilityMeasure (normalizeMeasure π) := isProbabilityMeasure_normalizeMeasure hpos
  by_cases hdet : S.det = 0
  · have hnot_ac : ¬ (π ≪ scaledGaussian c' m' S') := fun hac ↦ by
      have hac_vol := (absolutelyContinuous_scaledGaussian_iff_volume hc' m' hS').mp hac
      exact (hcov ▸ posDef_covMatrix_normalizeMeasure_of_ac_volume hpos hπ hac_vol).det_pos.ne' hdet
    rw [klDiv_of_not_ac hnot_ac]
    exact le_top
  · have hSpd : S.PosDef := hS.posDef_iff_det_ne_zero.mpr hdet
    rw [scaledGaussian_def c' m' S',
      klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' (measureMass_scaledGaussian hc.le m S),
      klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' hmass,
      normalizeMeasure_scaledGaussian hc]
    gcongr
    exact klDiv_multivariateGaussian_le_klDiv (memLp_two_normalizeMeasure hπ) hSpd hmean hcov m' hS'

/-- Direct-moment form of `klDiv_scaledGaussian_le_klDiv`. -/
theorem klDiv_scaledGaussian_covMatrix_le_klDiv {d : ℕ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m' : EuclideanSpace ℝ (Fin d)) {S' : Matrix (Fin d) (Fin d) ℝ} (hS' : S'.PosDef)
    {π : Measure (EuclideanSpace ℝ (Fin d))} (hπ : MemFiniteMomentPlus 2 π)
    (hmass : measureMass π = c) :
    klDiv (scaledGaussian c (∫ x, x ∂normalizeMeasure π) (TauCeti.covMatrix (normalizeMeasure π)))
        (scaledGaussian c' m' S') ≤
      klDiv π (scaledGaussian c' m' S') := by
  have := hπ.isFiniteMeasure
  have : IsProbabilityMeasure (normalizeMeasure π) :=
    isProbabilityMeasure_normalizeMeasure (hmass ▸ hc)
  exact klDiv_scaledGaussian_le_klDiv hc hc' _ m'
    (TauCeti.posSemidef_covMatrix _ (memLp_two_normalizeMeasure hπ)) hS' hπ hmass rfl rfl

/-- **Equality characterization in Gaussian KL minimization**: when
`klDiv π (scaledGaussian c' m' S') ≠ ∞`, equality with the Gaussian lower bound holds if and only
if `π = scaledGaussian c m S`. -/
theorem klDiv_eq_klDiv_scaledGaussian_iff {d : ℕ} {c c' : ℝ} (hc : 0 < c) (hc' : 0 < c')
    (m m' : EuclideanSpace ℝ (Fin d)) {S S' : Matrix (Fin d) (Fin d) ℝ}
    (hS' : S'.PosDef) {π : Measure (EuclideanSpace ℝ (Fin d))}
    (hπ : MemFiniteMomentPlus 2 π) (hmass : measureMass π = c)
    (hmean : ∫ x, x ∂normalizeMeasure π = m)
    (hcov : TauCeti.covMatrix (normalizeMeasure π) = S)
    (hfin : klDiv π (scaledGaussian c' m' S') ≠ ∞) :
    klDiv π (scaledGaussian c' m' S') =
        klDiv (scaledGaussian c m S) (scaledGaussian c' m' S') ↔
      π = scaledGaussian c m S := by
  refine ⟨fun heq ↦ ?_, fun hπ_eq ↦ by rw [hπ_eq]⟩
  have := hπ.isFiniteMeasure
  have hpos : 0 < measureMass π := by rwa [hmass]
  have : IsProbabilityMeasure (normalizeMeasure π) := isProbabilityMeasure_normalizeMeasure hpos
  have hac_vol : π ≪ volume :=
    (absolutelyContinuous_scaledGaussian_iff_volume hc' m' hS').mp (klDiv_ne_top_iff.mp hfin).1
  have hSpd : S.PosDef := hcov ▸ posDef_covMatrix_normalizeMeasure_of_ac_volume hpos hπ hac_vol
  have hfin_norm : klDiv (normalizeMeasure π) (multivariateGaussian m' S') ≠ ∞ := fun htop ↦
    hfin <| by rw [scaledGaussian_def c' m' S', klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc'
      hmass, htop, ENNReal.mul_top (ENNReal.ofReal_pos.mpr hc).ne', top_add]
  have hsplit := heq
  rw [scaledGaussian_def c' m' S',
    klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' hmass,
    klDiv_eq_mul_klDiv_normalizeMeasure_add hc hc' (measureMass_scaledGaussian hc.le m S),
    normalizeMeasure_scaledGaussian hc] at hsplit
  have hmul_cancel := (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hc).ne'
    ENNReal.ofReal_ne_top).mp ((ENNReal.add_left_inj ENNReal.ofReal_ne_top).mp hsplit)
  have hnorm_eq : normalizeMeasure π = multivariateGaussian m S :=
    (klDiv_eq_klDiv_multivariateGaussian_iff (memLp_two_normalizeMeasure hπ) hSpd hmean hcov hS'
      hfin_norm).mp hmul_cancel
  calc π = ENNReal.ofReal (measureMass π) • normalizeMeasure π := (smul_normalizeMeasure π).symm
    _ = scaledGaussian c m S := by rw [hmass, hnorm_eq, scaledGaussian_def]

end Papers.arxiv_2605_06391

end
