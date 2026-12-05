module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rohan Hore, Rina Foygel Barber,
   "Distribution-free certificate of similarity between distributions with blurred total
   variation distance", arXiv:2602.05862 (v3), https://arxiv.org/abs/2602.05862. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Function.L1Space.Integrable
public import Mathlib.MeasureTheory.Group.Convolution
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2602_05862.ProbTV

import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Probability.Distributions.Gaussian.Affine
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Core Definitions and Density Bridges for Blurred Total Variation Distance

This module introduces smoothing kernels (`IsKernel`, `kernelMeasure`, `scaledKernel`,
`scaledKernelMeasure`, `gaussianKernel`), blurred total variation distance (`blurredTvDist`), and
smoothed convolution densities (`blurredDensity`, `ratioDensity`), together with the convolution
density identity and Monte Carlo expectation representation.

## Main declarations

- `Papers.«arxiv-2602.05862».IsKernel`, `kernelMeasure`, `scaledKernel`, `scaledKernelMeasure`,
  `gaussianKernel`, `blurredTvDist`, `blurredDensity`, `ratioDensity`
- `Papers.«arxiv-2602.05862».conv_scaledKernelMeasure_eq_withDensity`,
  `Papers.«arxiv-2602.05862».blurredTvDist_eq_half_integral_abs_sub`,
  `Papers.«arxiv-2602.05862».blurredTvDist_eq_integral_posPart`,
  `Papers.«arxiv-2602.05862».blurredTvDist_eq_mcExpectation`

## Source correspondence

- `main.tex` (`arXiv:2602.05862v3`):
  - `\label{kernel:gaussian}`, `\label{def:blurred_tv}`, `\label{eqn:smoothed_TV}`: `IsKernel`,
    `gaussianKernel`, `scaledKernelMeasure`, `blurredTvDist`.
  - `\label{sec:monte_carlo_approximation}`: `blurredTvDist_eq_mcExpectation`.

## Formalization notes

None.
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2602_05862

/-! ### Kernels, Gaussian Kernel, and Blurred Total Variation Distance -/

section KernelsAndBlurredTV

/-- A smoothing kernel `ψ` on `ℝ^d` is a nonnegative measurable function integrating to `1`
under Lebesgue measure (`\mathcal{K}_d`). -/
structure IsKernel (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) : Prop where
  measurable : Measurable ψ
  nonneg : ∀ x, 0 ≤ ψ x
  integral_eq_one : ∫ x, ψ x = 1

@[simp]
theorem isKernel_iff {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} :
    IsKernel d ψ ↔ Measurable ψ ∧ (∀ x, 0 ≤ ψ x) ∧ ∫ x, ψ x = 1 :=
  ⟨fun h ↦ ⟨h.1, h.2, h.3⟩, fun h ↦ ⟨h.1, h.2.1, h.2.2⟩⟩

/-- Any kernel `ψ` satisfying `IsKernel d ψ` is Lebesgue-integrable. -/
theorem IsKernel.integrable {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) :
    Integrable ψ := by
  by_contra hnot
  have hzero := integral_undef hnot
  linarith [hψ.integral_eq_one]

/-- The probability measure on `EuclideanSpace ℝ (Fin d)` with Lebesgue density `ψ`. -/
def kernelMeasure {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  volume.withDensity fun x ↦ ENNReal.ofReal (ψ x)

theorem kernelMeasure_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelMeasure ψ = volume.withDensity fun x ↦ ENNReal.ofReal (ψ x) := by
  rfl

/-- `kernelMeasure ψ` is absolutely continuous with respect to Lebesgue measure. -/
theorem kernelMeasure_absolutelyContinuous {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    kernelMeasure ψ ≪ volume := by
  rw [kernelMeasure_def]
  exact withDensity_absolutelyContinuous _ _

/-- For `hψ : IsKernel d ψ`, `kernelMeasure ψ` is a probability measure. -/
theorem IsKernel.isProbabilityMeasure_kernelMeasure {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) : IsProbabilityMeasure (kernelMeasure ψ) := by
  refine ⟨?_⟩
  rw [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hψ.integrable (Eventually.of_forall hψ.nonneg),
    hψ.integral_eq_one, ENNReal.ofReal_one]

/-- The rescaled kernel `ψ_h(u) = h^{-d} ψ(u / h)`. -/
def scaledKernel (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  h⁻¹ ^ d * ψ (h⁻¹ • u)

theorem scaledKernel_def (d : ℕ) (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ)
    (u : EuclideanSpace ℝ (Fin d)) :
    scaledKernel d ψ h u = h⁻¹ ^ d * ψ (h⁻¹ • u) := by
  rfl

/-- The rescaled kernel probability measure: pushforward of `kernelMeasure ψ` by `x ↦ h • x`. -/
def scaledKernelMeasure {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    Measure (EuclideanSpace ℝ (Fin d)) :=
  (kernelMeasure ψ).map (h • ·)

theorem scaledKernelMeasure_def {d : ℕ} (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    scaledKernelMeasure ψ h = (kernelMeasure ψ).map (h • ·) := by
  rfl

/-- For `h > 0`, `scaledKernelMeasure ψ h` has Lebesgue density `scaledKernel d ψ h`. -/
theorem scaledKernelMeasure_eq_withDensity {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    scaledKernelMeasure ψ h = volume.withDensity fun u ↦ ENNReal.ofReal (scaledKernel d ψ h u) := by
  have hm_smul : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ h • x) :=
    continuous_const_smul h |>.measurable
  have hm_inv : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ h⁻¹ • x) :=
    continuous_const_smul h⁻¹ |>.measurable
  rw [scaledKernelMeasure_def, kernelMeasure_def]
  ext s hs
  rw [Measure.map_apply hm_smul hs, withDensity_apply _ (hm_smul hs), withDensity_apply _ hs,
    ← lintegral_indicator (hm_smul hs), ← lintegral_indicator hs]
  have hpre : (fun x : EuclideanSpace ℝ (Fin d) ↦
      ((h • ·) ⁻¹' s).indicator (fun z ↦ ENNReal.ofReal (ψ z)) x) =
      fun x ↦ s.indicator (fun u ↦ ENNReal.ofReal (ψ (h⁻¹ • u))) (h • x) := by
    ext x
    by_cases hx : h • x ∈ s <;> simp [hx, hh.ne']
  rw [hpre]
  have hvol : (volume : Measure (EuclideanSpace ℝ (Fin d))).map (h • ·) =
      ENNReal.ofReal (h⁻¹ ^ d) • (volume : Measure (EuclideanSpace ℝ (Fin d))) := by
    ext t ht
    rw [Measure.map_apply hm_smul ht, Measure.addHaar_preimage_smul volume hh.ne', smul_apply,
      smul_eq_mul, finrank_euclideanSpace_fin, abs_of_pos (inv_pos.2 (pow_pos hh d)), inv_pow]
  have hlint : ∫⁻ x, s.indicator (fun u ↦ ENNReal.ofReal (ψ (h⁻¹ • u))) (h • x)
        ∂(volume : Measure (EuclideanSpace ℝ (Fin d))) =
      ∫⁻ u, s.indicator (fun u ↦ ENNReal.ofReal (ψ (h⁻¹ • u))) u
        ∂((volume : Measure (EuclideanSpace ℝ (Fin d))).map (h • ·)) := by
    rw [lintegral_map _ hm_smul]
    exact (Measurable.indicator (ENNReal.measurable_ofReal.comp
      (hψ.measurable.comp hm_inv)) hs)
  rw [hlint, hvol, lintegral_smul_measure, smul_eq_mul,
    ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  refine lintegral_congr fun u ↦ ?_
  by_cases hu : u ∈ s
  · simp only [Set.indicator_of_mem hu, scaledKernel_def]
    rw [ENNReal.ofReal_mul (pow_nonneg (inv_pos.2 hh).le d)]
  · simp [hu]

/-- For `hψ : IsKernel d ψ`, `scaledKernelMeasure ψ h` is a probability measure. -/
theorem IsKernel.isProbabilityMeasure_scaledKernelMeasure {d : ℕ}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    IsProbabilityMeasure (scaledKernelMeasure ψ h) := by
  have := hψ.isProbabilityMeasure_kernelMeasure
  rw [scaledKernelMeasure_def]
  exact (Measure.isProbabilityMeasure_map_iff (continuous_const_smul h).measurable.aemeasurable).2
    inferInstance

/-- For `h > 0`, `scaledKernel d ψ h` is again a kernel in `IsKernel d`. -/
theorem isKernel_scaledKernel {d : ℕ} {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    {h : ℝ} (hh : 0 < h) : IsKernel d (scaledKernel d ψ h) := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hm : Measurable (scaledKernel d ψ h) := by
    change Measurable fun u ↦ h⁻¹ ^ d * ψ (h⁻¹ • u)
    exact measurable_const.mul (hψ.measurable.comp (continuous_const_smul h⁻¹).measurable)
  have hnn : ∀ u, 0 ≤ scaledKernel d ψ h u := fun u ↦ by
    rw [scaledKernel_def]
    exact mul_nonneg (pow_nonneg (inv_pos.2 hh).le _) (hψ.nonneg _)
  have hint_top : ∫⁻ u, ENNReal.ofReal (scaledKernel d ψ h u) = 1 := by
    have hsm := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ univ)
      (scaledKernelMeasure_eq_withDensity hψ hh)
    simpa [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using hsm.symm
  have hint : Integrable (scaledKernel d ψ h) := by
    refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun u ↦ ?_)
      (hint_top ▸ ENNReal.one_lt_top)⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn u)]
  have heq : ∫ u, scaledKernel d ψ h u = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
    rw [hint_top, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).1 hof
  exact ⟨hm, hnn, heq⟩

/-- The canonical isotropic Gaussian density on `EuclideanSpace ℝ (Fin d)`. -/
def gaussianKernel (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)

theorem gaussianKernel_def (d : ℕ) (u : EuclideanSpace ℝ (Fin d)) :
    gaussianKernel d u = (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2) := by
  rfl

/-- The kernel measure of `gaussianKernel d` equals `stdGaussian (EuclideanSpace ℝ (Fin d))`. -/
theorem kernelMeasure_gaussianKernel (d : ℕ) :
    kernelMeasure (gaussianKernel d) = stdGaussian (EuclideanSpace ℝ (Fin d)) := by
  rw [kernelMeasure_def, TauCeti.Probability.stdGaussian_eq_withDensity]
  simp only [Fintype.card_fin, gaussianKernel_def]

/-- `gaussianKernel d` satisfies `IsKernel d`. -/
theorem isKernel_gaussianKernel (d : ℕ) : IsKernel d (gaussianKernel d) := by
  have hm : Measurable (gaussianKernel d) := by
    change Measurable fun u : EuclideanSpace ℝ (Fin d) ↦
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖u‖ ^ 2 / 2)
    fun_prop
  have hnn : ∀ u, 0 ≤ gaussianKernel d u := fun u ↦ by rw [gaussianKernel_def]; positivity
  have hint_top : ∫⁻ u, ENNReal.ofReal (gaussianKernel d u) = 1 := by
    have h := congrArg (fun μ : Measure (EuclideanSpace ℝ (Fin d)) ↦ μ univ)
      (kernelMeasure_gaussianKernel d)
    simpa [kernelMeasure_def, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using h
  have hint : Integrable (gaussianKernel d) := by
    refine ⟨hm.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun u ↦ ?_)
      (hint_top ▸ ENNReal.one_lt_top)⟩
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hnn u)]
  have heq : ∫ u, gaussianKernel d u = 1 := by
    have hof := ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall hnn)
    rw [hint_top, ← ENNReal.ofReal_one] at hof
    exact (ENNReal.ofReal_eq_ofReal_iff (integral_nonneg hnn) zero_le_one).1 hof
  exact ⟨hm, hnn, heq⟩

/-- Scaling `gaussianKernel d` by `h` gives `multivariateGaussian 0 (h ^ 2 • 1)`. -/
theorem scaledKernelMeasure_gaussianKernel (d : ℕ) (h : ℝ) :
    scaledKernelMeasure (gaussianKernel d) h =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d))
        ((h ^ 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  rw [scaledKernelMeasure_def, kernelMeasure_gaussianKernel, ← multivariateGaussian_zero_one]
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one (0 : EuclideanSpace ℝ (Fin d)) h
  simpa using hmap

/-- The blurred total variation distance `\dtv^h(P, Q) = \dtv(P ∗ ψ_h, Q ∗ ψ_h)` for `h > 0`,
and `\dtv(P, Q)` when `h ≤ 0` (covering `h = 0`). -/
def blurredTvDist {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) : ℝ :=
  if 0 < h then probTvDist (P ∗ scaledKernelMeasure ψ h) (Q ∗ scaledKernelMeasure ψ h)
  else probTvDist P Q

theorem blurredTvDist_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    blurredTvDist P Q ψ h =
      if 0 < h then probTvDist (P ∗ scaledKernelMeasure ψ h) (Q ∗ scaledKernelMeasure ψ h)
      else probTvDist P Q := by
  rfl

@[simp]
theorem blurredTvDist_of_pos {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h =
      probTvDist (P ∗ scaledKernelMeasure ψ h) (Q ∗ scaledKernelMeasure ψ h) := by
  simp only [blurredTvDist_def, hh, ↓reduceIte]

@[simp]
theorem blurredTvDist_zero {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) :
    blurredTvDist P Q ψ 0 = probTvDist P Q := by
  simp only [blurredTvDist_def, lt_irrefl, ↓reduceIte]

theorem blurredTvDist_nonneg {d : ℕ} {P Q : Measure (EuclideanSpace ℝ (Fin d))}
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} {h : ℝ} : 0 ≤ blurredTvDist P Q ψ h := by
  rw [blurredTvDist_def]; split_ifs <;> exact probTvDist_nonneg _ _

@[simp]
theorem blurredTvDist_self {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) : blurredTvDist P P ψ h = 0 := by
  rw [blurredTvDist_def]; split_ifs <;> simp

theorem blurredTvDist_comm {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) :
    blurredTvDist P Q ψ h = blurredTvDist Q P ψ h := by
  rw [blurredTvDist_def, blurredTvDist_def]; split_ifs <;> exact probTvDist_comm _ _

theorem blurredTvDist_triangle {d : ℕ} (P R Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure R] {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    blurredTvDist P Q ψ h ≤ blurredTvDist P R ψ h + blurredTvDist R Q ψ h := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  simp_rw [blurredTvDist_def]
  split_ifs
  · exact probTvDist_triangle (P ∗ scaledKernelMeasure ψ h) (R ∗ scaledKernelMeasure ψ h)
      (Q ∗ scaledKernelMeasure ψ h)
  · exact probTvDist_triangle P R Q

theorem blurredTvDist_le_one {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) (h : ℝ) :
    blurredTvDist P Q ψ h ≤ 1 := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  rw [blurredTvDist_def]
  split_ifs
  · exact probTvDist_le_one (P ∗ scaledKernelMeasure ψ h) (Q ∗ scaledKernelMeasure ψ h)
  · exact probTvDist_le_one P Q

/-- The convolution density `blurredDensity P ψ h z = ∫ x, ψ_h(z - x) ∂P`. -/
def blurredDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∫ x, scaledKernel d ψ h (z - x) ∂P

theorem blurredDensity_def {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (z : EuclideanSpace ℝ (Fin d)) :
    blurredDensity P ψ h z = ∫ x, scaledKernel d ψ h (z - x) ∂P := by
  rfl

/-- `blurredDensity` is nonnegative when `ψ` is nonnegative and `0 < h`. -/
theorem blurredDensity_nonneg {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (z : EuclideanSpace ℝ (Fin d)) : 0 ≤ blurredDensity P ψ h z := by
  rw [blurredDensity_def]
  refine integral_nonneg fun x ↦ ?_
  rw [scaledKernel_def]
  exact mul_nonneg (pow_nonneg (inv_pos.2 hh).le _) (hψ.nonneg _)

/-- `blurredDensity` of a scaled-kernel convolution against an `SFinite` measure is measurable. -/
theorem measurable_blurredDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d))) [SFinite P]
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    Measurable (blurredDensity P ψ h) := by
  have hk := isKernel_scaledKernel hψ hh
  have hm2 : StronglyMeasurable
      (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦ scaledKernel d ψ h (z - x)) :=
    (hk.measurable.comp (measurable_fst.sub measurable_snd)).stronglyMeasurable
  have hm := (hm2.integral_prod_right (ν := P)).measurable
  convert hm using 1
  ext z
  exact blurredDensity_def P ψ h z

/-- `blurredDensity` of a scaled-kernel convolution against a finite measure is integrable. -/
theorem integrable_blurredDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    {h : ℝ} (hh : 0 < h) :
    Integrable (blurredDensity P ψ h) volume := by
  have hk := isKernel_scaledKernel hψ hh
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      scaledKernel d ψ h (p.1 - p.2)) :=
    hk.measurable.comp (measurable_fst.sub measurable_snd)
  have hm_bd := measurable_blurredDensity P hψ hh
  refine ⟨hm_bd.aestronglyMeasurable, ?_⟩
  have hle : (∫⁻ z, ‖blurredDensity P ψ h z‖ₑ ∂volume) ≤
      ∫⁻ z, ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P ∂volume := by
    refine lintegral_mono fun z ↦ ?_
    rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (blurredDensity_nonneg P hψ hh z),
      blurredDensity_def]
    by_cases hint : Integrable (fun x ↦ scaledKernel d ψ h (z - x)) P
    · rw [ofReal_integral_eq_lintegral_ofReal hint (Eventually.of_forall fun _ ↦ hk.nonneg _)]
    · rw [integral_undef hint, ENNReal.ofReal_zero]; exact zero_le
  refine lt_of_le_of_lt hle ?_
  rw [lintegral_lintegral_swap hm2.ennreal_ofReal.aemeasurable]
  have hinner (x : EuclideanSpace ℝ (Fin d)) :
      ∫⁻ z, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂volume = 1 := by
    rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (scaledKernel d ψ h u)) x,
      ← ofReal_integral_eq_lintegral_ofReal hk.integrable (Eventually.of_forall hk.nonneg),
      hk.integral_eq_one, ENNReal.ofReal_one]
  simp_rw [hinner, lintegral_one]
  exact measure_lt_top P univ

/-- **Convolution density identity**: for any finite measure `P`, `hψ : IsKernel d ψ`, and
`h > 0`, `P ∗ scaledKernelMeasure ψ h` has density `blurredDensity P ψ h`. -/
theorem conv_scaledKernelMeasure_eq_withDensity {d : ℕ} (P : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    {h : ℝ} (hh : 0 < h) :
    P ∗ scaledKernelMeasure ψ h =
      volume.withDensity fun z ↦ ENNReal.ofReal (blurredDensity P ψ h z) := by
  have hk := isKernel_scaledKernel hψ hh
  have hm2 : Measurable (fun p : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
      scaledKernel d ψ h (p.1 - p.2)) :=
    hk.measurable.comp (measurable_fst.sub measurable_snd)
  have hton_lt : ∫⁻ z, ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P ∂volume < ⊤ := by
    rw [lintegral_lintegral_swap hm2.ennreal_ofReal.aemeasurable]
    have hinner (x : EuclideanSpace ℝ (Fin d)) :
        ∫⁻ z, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂volume = 1 := by
      rw [lintegral_sub_right_eq_self (fun u ↦ ENNReal.ofReal (scaledKernel d ψ h u)) x,
        ← ofReal_integral_eq_lintegral_ofReal hk.integrable (Eventually.of_forall hk.nonneg),
        hk.integral_eq_one, ENNReal.ofReal_one]
    simp_rw [hinner, lintegral_one]
    exact measure_lt_top P univ
  have hae_fin : ∀ᵐ z ∂volume, ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P < ⊤ :=
    ae_lt_top (hm2.ennreal_ofReal.lintegral_prod_right') hton_lt.ne
  have hae_eq : (fun z ↦ ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P) =ᵐ[volume]
      fun z ↦ ENNReal.ofReal (blurredDensity P ψ h z) := by
    filter_upwards [hae_fin] with z hz
    have hmeas_sec : Measurable fun x ↦ scaledKernel d ψ h (z - x) :=
      hk.measurable.comp (measurable_const.sub measurable_id)
    have hint_sec : Integrable (fun x ↦ scaledKernel d ψ h (z - x)) P := by
      refine ⟨hmeas_sec.aestronglyMeasurable, lt_of_le_of_lt (lintegral_mono fun x ↦ ?_) hz⟩
      rw [Real.eNorm_eq_ofReal_abs, abs_of_nonneg (hk.nonneg _)]
    rw [blurredDensity_def]
    exact (ofReal_integral_eq_lintegral_ofReal hint_sec
      (Eventually.of_forall fun x ↦ hk.nonneg _)).symm
  rw [scaledKernelMeasure_eq_withDensity hψ hh]
  ext A hA
  rw [← lintegral_indicator_one hA, Measure.lintegral_conv (measurable_one.indicator hA),
    withDensity_apply _ hA, ← lintegral_indicator hA]
  have hind : (∫⁻ z, A.indicator (fun z ↦ ENNReal.ofReal (blurredDensity P ψ h z)) z ∂volume) =
      ∫⁻ z, A.indicator (fun z ↦ ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P) z
        ∂volume := by
    refine lintegral_congr_ae ?_
    filter_upwards [hae_eq] with z hz
    by_cases hzA : z ∈ A <;> simp [hzA, hz]
  rw [hind]
  have hswap_inner : (fun x ↦ ∫⁻ y, A.indicator 1 (x + y) ∂volume.withDensity
        (fun u ↦ ENNReal.ofReal (scaledKernel d ψ h u))) =
      fun x ↦ ∫⁻ z, A.indicator
        (fun w ↦ ENNReal.ofReal (scaledKernel d ψ h (w - x))) z ∂volume := by
    ext x
    have hgm : Measurable (fun y : EuclideanSpace ℝ (Fin d) ↦
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + y)) :=
      (measurable_one.indicator hA).comp (measurable_const_add x)
    rw [lintegral_withDensity_eq_lintegral_mul _ (hk.measurable.ennreal_ofReal) hgm]
    simp only [Pi.mul_apply]
    rw [← lintegral_add_left_eq_self (fun z ↦ ENNReal.ofReal (scaledKernel d ψ h z) *
        A.indicator (1 : EuclideanSpace ℝ (Fin d) → ℝ≥0∞) (x + z)) (-x)]
    refine lintegral_congr fun z ↦ ?_
    have heq2 : -x + z = z - x := by abel
    by_cases hz : z ∈ A <;> simp [hz, heq2]
  have h1 : ∫⁻ z, A.indicator (fun z ↦ ∫⁻ x, ENNReal.ofReal (scaledKernel d ψ h (z - x)) ∂P) z
        ∂volume =
      ∫⁻ z, ∫⁻ x, A.indicator
        (fun w ↦ ENNReal.ofReal (scaledKernel d ψ h (w - x))) z ∂P ∂volume := by
    refine lintegral_congr fun z ↦ ?_
    by_cases hz : z ∈ A <;> simp [hz]
  have hm_ind : Measurable (Function.uncurry fun z x : EuclideanSpace ℝ (Fin d) ↦
      A.indicator (fun w ↦ ENNReal.ofReal (scaledKernel d ψ h (w - x))) z) := by
    convert hm2.ennreal_ofReal.indicator (measurable_fst hA) using 1
    ext ⟨z, x⟩
    by_cases hz : z ∈ A <;> simp [hz]
  rw [h1, lintegral_lintegral_swap hm_ind.aemeasurable]
  refine lintegral_congr fun x ↦ ?_
  exact congrFun hswap_inner x

/-- Exact `L¹` integral representation of `blurredTvDist` for `h > 0`. -/
theorem blurredTvDist_eq_half_integral_abs_sub {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h =
      (1 / 2 : ℝ) * ∫ z, |blurredDensity P ψ h z - blurredDensity Q ψ h z| := by
  rw [blurredTvDist_of_pos P Q ψ hh, conv_scaledKernelMeasure_eq_withDensity P hψ hh,
    conv_scaledKernelMeasure_eq_withDensity Q hψ hh]
  exact probTvDist_withDensity_eq_half_integral_abs_sub volume
    (integrable_blurredDensity P hψ hh) (integrable_blurredDensity Q hψ hh)
    (blurredDensity_nonneg P hψ hh) (blurredDensity_nonneg Q hψ hh)

/-- Exact positive-part integral representation of `blurredTvDist` for probability measures. -/
theorem blurredTvDist_eq_integral_posPart {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h = ∫ z, max (blurredDensity P ψ h z - blurredDensity Q ψ h z) 0 := by
  have hP := conv_scaledKernelMeasure_eq_withDensity P hψ hh
  have hQ := conv_scaledKernelMeasure_eq_withDensity Q hψ hh
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hm (R : Measure (EuclideanSpace ℝ (Fin d))) [IsProbabilityMeasure R] :
      ∫ z, blurredDensity R ψ h z = 1 := by
    have h1 : (R ∗ scaledKernelMeasure ψ h) univ = 1 := measure_univ
    rw [conv_scaledKernelMeasure_eq_withDensity R hψ hh,
      withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal (integrable_blurredDensity R hψ hh)
        (Eventually.of_forall (blurredDensity_nonneg R hψ hh)),
      ← ENNReal.ofReal_one] at h1
    exact (ENNReal.ofReal_eq_ofReal_iff
      (integral_nonneg (blurredDensity_nonneg R hψ hh)) zero_le_one).1 h1
  rw [blurredTvDist_of_pos P Q ψ hh, hP, hQ]
  exact probTvDist_withDensity_eq_integral_posPart volume
    (integrable_blurredDensity P hψ hh) (integrable_blurredDensity Q hψ hh)
    (blurredDensity_nonneg P hψ hh) (blurredDensity_nonneg Q hψ hh)
    (by rw [hm P, hm Q])

/-- Density likelihood ratio `|p(u) - q(u)| / ((p(u) + q(u)) / 2)` appearing in the Monte Carlo
representation of `blurredTvDist`. -/
def ratioDensity {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) : ℝ :=
  if blurredDensity P ψ h u + blurredDensity Q ψ h u = 0 then 0
  else |blurredDensity P ψ h u - blurredDensity Q ψ h u| /
    ((blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2)

theorem ratioDensity_def {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    (ψ : EuclideanSpace ℝ (Fin d) → ℝ) (h : ℝ) (u : EuclideanSpace ℝ (Fin d)) :
    ratioDensity P Q ψ h u =
      if blurredDensity P ψ h u + blurredDensity Q ψ h u = 0 then 0
      else |blurredDensity P ψ h u - blurredDensity Q ψ h u| /
        ((blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2) := by
  rfl

theorem ratioDensity_nonneg {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin d)) :
    0 ≤ ratioDensity P Q ψ h u := by
  rw [ratioDensity_def]; split_ifs
  · exact le_rfl
  · have hp := blurredDensity_nonneg P hψ hh u
    have hq := blurredDensity_nonneg Q hψ hh u
    exact div_nonneg (abs_nonneg _) (div_nonneg (add_nonneg hp hq) zero_le_two)

theorem ratioDensity_le_two {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h)
    (u : EuclideanSpace ℝ (Fin d)) :
    ratioDensity P Q ψ h u ≤ 2 := by
  rw [ratioDensity_def]; split_ifs with h0
  · norm_num
  · have hp := blurredDensity_nonneg P hψ hh u
    have hq := blurredDensity_nonneg Q hψ hh u
    have hpos : 0 < (blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2 :=
      half_pos (lt_of_le_of_ne (add_nonneg hp hq) (Ne.symm h0))
    rw [div_le_iff₀ hpos]
    calc |blurredDensity P ψ h u - blurredDensity Q ψ h u|
        ≤ blurredDensity P ψ h u + blurredDensity Q ψ h u := by
          rw [abs_le]; constructor <;> linarith
      _ = 2 * ((blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2) := by ring

theorem measurable_ratioDensity {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [SFinite P] [SFinite Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ} (hψ : IsKernel d ψ)
    {h : ℝ} (hh : 0 < h) :
    Measurable (ratioDensity P Q ψ h) := by
  have hmP := measurable_blurredDensity P hψ hh
  have hmQ := measurable_blurredDensity Q hψ hh
  change Measurable fun u ↦
    if blurredDensity P ψ h u + blurredDensity Q ψ h u = 0 then 0
    else |blurredDensity P ψ h u - blurredDensity Q ψ h u| /
      ((blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2)
  refine Measurable.ite (measurableSet_eq_fun (hmP.add hmQ) measurable_const) measurable_const ?_
  exact (continuous_abs.measurable.comp (hmP.sub hmQ)).div ((hmP.add hmQ).div_const 2)

/-- Exact Monte Carlo expectation identity for `blurredTvDist P Q ψ h`:
`blurredTvDist P Q ψ h = (1/2) * ∫ u, ratioDensity P Q ψ h u ∂(((1/2) • P + (1/2) • Q) ∗ ψ_h)`. -/
theorem blurredTvDist_eq_mcExpectation {d : ℕ} (P Q : Measure (EuclideanSpace ℝ (Fin d)))
    [IsFiniteMeasure P] [IsFiniteMeasure Q] {ψ : EuclideanSpace ℝ (Fin d) → ℝ}
    (hψ : IsKernel d ψ) {h : ℝ} (hh : 0 < h) :
    blurredTvDist P Q ψ h =
      (1 / 2 : ℝ) * ∫ u, ratioDensity P Q ψ h u
        ∂(((1 / 2 : ℝ≥0∞) • P + (1 / 2 : ℝ≥0∞) • Q) ∗ scaledKernelMeasure ψ h) := by
  have := hψ.isProbabilityMeasure_scaledKernelMeasure h
  have hmP := measurable_blurredDensity P hψ hh
  have hmQ := measurable_blurredDensity Q hψ hh
  have hsm_conv (c : ℝ≥0∞) (μ ρ : Measure (EuclideanSpace ℝ (Fin d)))
      [SFinite μ] [SFinite ρ] : (c • μ) ∗ ρ = c • (μ ∗ ρ) := by
    ext s hs
    simp_rw [smul_apply, ← lintegral_indicator_one hs,
      Measure.lintegral_conv (measurable_one.indicator hs), lintegral_smul_measure]
  have hadd_conv (μ ν ρ : Measure (EuclideanSpace ℝ (Fin d)))
      [SFinite μ] [SFinite ν] [SFinite ρ] : (μ + ν) ∗ ρ = μ ∗ ρ + ν ∗ ρ := by
    ext s hs
    simp_rw [add_apply, ← lintegral_indicator_one hs,
      Measure.lintegral_conv (measurable_one.indicator hs), lintegral_add_measure]
  have hconv : ((1 / 2 : ℝ≥0∞) • P + (1 / 2 : ℝ≥0∞) • Q) ∗ scaledKernelMeasure ψ h =
      volume.withDensity fun u ↦
        ENNReal.ofReal ((blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2) := by
    rw [hadd_conv, hsm_conv, hsm_conv,
      conv_scaledKernelMeasure_eq_withDensity P hψ hh,
      conv_scaledKernelMeasure_eq_withDensity Q hψ hh]
    have hsm : ∀ (R : Measure (EuclideanSpace ℝ (Fin d))) [IsFiniteMeasure R],
        (1 / 2 : ℝ≥0∞) • (volume.withDensity fun u ↦ ENNReal.ofReal (blurredDensity R ψ h u)) =
          volume.withDensity fun u ↦ ENNReal.ofReal (blurredDensity R ψ h u / 2) := by
      intro R _
      rw [← withDensity_smul' (1 / 2 : ℝ≥0∞) _ (by norm_num)]
      congr 1; ext u
      simp only [Pi.smul_apply, smul_eq_mul]
      rw [show (1 / 2 : ℝ≥0∞) = ENNReal.ofReal (1 / 2) by
            rw [one_div, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_inv_of_pos two_pos, one_div],
        ← ENNReal.ofReal_mul (by norm_num)]
      ring_nf
    rw [hsm P, hsm Q, ← withDensity_add_left]
    · congr 1; ext u
      rw [Pi.add_apply, ← ENNReal.ofReal_add
        (div_nonneg (blurredDensity_nonneg P hψ hh u) two_pos.le)
        (div_nonneg (blurredDensity_nonneg Q hψ hh u) two_pos.le)]
      congr 1; ring
    · exact (hmP.div_const 2).ennreal_ofReal
  have hm_dens : Measurable fun u ↦ (blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2 :=
    (hmP.add hmQ).div_const 2
  have hint_wd := integral_withDensity_eq_integral_toReal_smul
    (μ := (volume : Measure (EuclideanSpace ℝ (Fin d)))) hm_dens.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top) (ratioDensity P Q ψ h)
  rw [blurredTvDist_eq_half_integral_abs_sub P Q hψ hh, hconv, hint_wd]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun u ↦ ?_)
  dsimp only
  rw [ENNReal.toReal_ofReal (div_nonneg (add_nonneg (blurredDensity_nonneg P hψ hh u)
    (blurredDensity_nonneg Q hψ hh u)) two_pos.le), smul_eq_mul, ratioDensity_def]
  split_ifs with h0
  · have hp := blurredDensity_nonneg P hψ hh u
    have hq := blurredDensity_nonneg Q hψ hh u
    have hp0 : blurredDensity P ψ h u = 0 := by linarith
    have hq0 : blurredDensity Q ψ h u = 0 := by linarith
    simp [hp0, hq0]
  · have hpos : (blurredDensity P ψ h u + blurredDensity Q ψ h u) / 2 ≠ 0 :=
      fun h ↦ h0 (by linarith)
    field_simp [hpos]

end KernelsAndBlurredTV

end Papers.arxiv_2602_05862
