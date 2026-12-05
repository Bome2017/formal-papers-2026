module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natesh S. Pillai, "Microergodicity implies
   orthogonality of Matérn fields on bounded domains in $\mathbb{R}^4$", arXiv:2603.23959,
   https://arxiv.org/abs/2603.23959v1. Original paper copyright (c) 2026 Natesh S. Pillai,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Fourier.MaternKernel
public import PaperLib.MeasureTheory.MeasurableSpace.ContinuousMap
public import PaperLib.Probability.StochasticProcess.Modification
public import PaperLib.Probability.StochasticProcess.ProjectiveLimit.Gaussian
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.MeasureTheory.Measure.MutuallySingular

import PaperLib.Probability.StochasticProcess.KolmogorovContinuity.Euclidean
import Mathlib.Analysis.Complex.Norm
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.Probability.Distributions.Gaussian.HasGaussianLaw.Basic
import Mathlib.Topology.Algebra.Order.Floor

/-!
# Matérn Gaussian Fields on $\mathbb{R}^4$: Spectral Density, Path Law, and Dense Observations

This module formalizes the stationary isotropic Matérn Gaussian field model on $\mathbb{R}^4$,
existence of continuous sample-path modifications on $\mathbb{R}^4$ and on domain closures
$\overline{D}$, uniqueness of the induced path law on $C(\overline{D}, \mathbb{R})$, Borel
generation by countable dense evaluations, and transfer of mutual singularity from path space to
countable dense observation sets (including the dyadic grid $D_\infty$).

## Main declarations

* `Papers.arxiv_2603_23959.maternSpectralDensity4`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_def`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_eq`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_pos`,
  `Papers.arxiv_2603_23959.maternSpectralDensity4_neg`,
  `Papers.arxiv_2603_23959.integrable_maternSpectralDensity4`,
  `Papers.arxiv_2603_23959.integral_cexp_inner_mul_maternSpectralDensity4`,
  `Papers.arxiv_2603_23959.integral_maternSpectralDensity4`: four-dimensional Matérn spectral
  density, positivity, integrability, and Fourier inversion.
* `Papers.arxiv_2603_23959.maternCov`, `Papers.arxiv_2603_23959.maternCov_def`,
  `Papers.arxiv_2603_23959.maternCov_self`, `Papers.arxiv_2603_23959.maternCov_symm`,
  `Papers.arxiv_2603_23959.isCovarianceKernel_maternCov`,
  `Papers.arxiv_2603_23959.IsCenteredStationaryMaternField`,
  `Papers.arxiv_2603_23959.canonicalMaternLaw`,
  `Papers.arxiv_2603_23959.canonicalMaternLaw_def`,
  `Papers.arxiv_2603_23959.isCenteredStationaryMaternField_eval`: stationary Matérn covariance
  kernel on $\mathbb{R}^4$, positive semidefiniteness, field predicate, and canonical Kolmogorov
  realization.
* `Papers.arxiv_2603_23959.integral_sq_sub_eq`,
  `Papers.arxiv_2603_23959.integral_sq_sub_eq_spectral`,
  `Papers.arxiv_2603_23959.integral_sq_sub_le`,
  `Papers.arxiv_2603_23959.exists_continuous_modification`,
  `Papers.arxiv_2603_23959.exists_continuous_modification_closure`,
  `Papers.arxiv_2603_23959.ae_forall_mem_of_continuous_modification`: spectral increment second
  moments, Kolmogorov–Chentsov continuity on $\mathbb{R}^4$, and continuous modifications on
  $\overline{D}$.
* `Papers.arxiv_2603_23959.canonicalContinuousMod`,
  `Papers.arxiv_2603_23959.canonicalContinuousMod_measurable`,
  `Papers.arxiv_2603_23959.canonicalContinuousMod_ae_eq`,
  `Papers.arxiv_2603_23959.maternPathLaw`, `Papers.arxiv_2603_23959.maternPathLaw_def`,
  `Papers.arxiv_2603_23959.map_continuous_modification_eq_maternPathLaw`,
  `Papers.arxiv_2603_23959.isGaussianProcess_eval_maternPathLaw`,
  `Papers.arxiv_2603_23959.integral_eval_maternPathLaw`,
  `Papers.arxiv_2603_23959.covariance_eval_maternPathLaw`,
  `Papers.arxiv_2603_23959.borel_continuousMap_closure_eq_comap_dense`,
  `Papers.arxiv_2603_23959.maternObsLaw`, `Papers.arxiv_2603_23959.maternObsLaw_def`,
  `Papers.arxiv_2603_23959.maternObsLaw_eq_map_maternPathLaw`,
  `Papers.arxiv_2603_23959.mutuallySingular_maternObsLaw_of_pathLaw`,
  `Papers.arxiv_2603_23959.dyadicGridInDomain`,
  `Papers.arxiv_2603_23959.dyadicGridInDomain_def`,
  `Papers.arxiv_2603_23959.mem_dyadicGridInDomain_iff`,
  `Papers.arxiv_2603_23959.dyadicGridInDomain_subset`,
  `Papers.arxiv_2603_23959.countable_dyadicGridInDomain`,
  `Papers.arxiv_2603_23959.dense_dyadicGridInDomain`,
  `Papers.arxiv_2603_23959.dense_dyadicGridInDomain_of_isOpen`: canonical path-space law on
  $C(\overline{D}, \mathbb{R})$, Borel $\sigma$-algebra generation by dense subsets, pushforward
  identification for countable dense observation sets, singularity transfer, and the dyadic grid
  $D_\infty$.

## Source correspondence

* `Maternd4.tex`:
  - Section 1, Section 2, and Section 4 Fourier convention: `maternSpectralDensity4`,
    `maternSpectralDensity4_eq`, `integral_cexp_inner_mul_maternSpectralDensity4`, `maternCov`,
    `isCovarianceKernel_maternCov`, `IsCenteredStationaryMaternField`, `canonicalMaternLaw`,
    `isCenteredStationaryMaternField_eval`.
  - Section 4, `\label{lem:continuous-modification}`: `integral_sq_sub_eq_spectral`,
    `integral_sq_sub_le`, `exists_continuous_modification`,
    `exists_continuous_modification_closure`.
  - Section 4, `\label{lem:borel-generated}`: `borel_continuousMap_closure_eq_comap_dense`.
  - Section 4, `\label{cor:dense-observations-from-paths}`: `maternPathLaw`,
    `map_continuous_modification_eq_maternPathLaw`, `maternObsLaw`,
    `maternObsLaw_eq_map_maternPathLaw`, `mutuallySingular_maternObsLaw_of_pathLaw`.
  - Section 2, Theorem, dense dyadic grid $D_\infty$: `dyadicGridInDomain`,
    `dyadicGridInDomain_subset`, `countable_dyadicGridInDomain`, `dense_dyadicGridInDomain`.

## Formalization Notes

None.
-/

public section

noncomputable section

open ComplexConjugate Filter MeasureTheory ProbabilityTheory Set TopologicalSpace
open scoped ComplexOrder InnerProductSpace NNReal Real Topology

namespace Papers.arxiv_2603_23959

/-! ### Four-dimensional Matérn spectral density -/

section MaternSpectralDensity4

/-- The four-dimensional Matérn spectral density with marginal standard deviation `σ`, inverse
scale `α`, and smoothness `ν`, normalized for the $(2\pi)^{-4}$ Fourier inversion convention. -/
def maternSpectralDensity4 (σ α ν : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  (2 * π) ^ 4 * σ ^ 2 * Real.maternSpectralDensity 4 ν α ξ

/-- Definitional expansion of `maternSpectralDensity4`. -/
theorem maternSpectralDensity4_def (σ α ν : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    maternSpectralDensity4 σ α ν ξ =
      (2 * π) ^ 4 * σ ^ 2 * Real.maternSpectralDensity 4 ν α ξ := by rfl

/-- Closed-form expression for the four-dimensional Matérn spectral density in terms of `Gamma`
and `(α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2))`. -/
theorem maternSpectralDensity4_eq (σ α ν : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    maternSpectralDensity4 σ α ν ξ =
      ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
        σ ^ 2 * α ^ (2 * ν) * (α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2)) := by
  rw [maternSpectralDensity4_def, Real.maternSpectralDensity_def]
  have h4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
  have hpi : π ^ (2 : ℝ) = π ^ 2 := Real.rpow_two π
  have hden : ((α ^ 2 + ‖ξ‖ ^ 2) ^ (ν + 2))⁻¹ = (α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2)) :=
    (Real.rpow_neg (by positivity) (ν + 2)).symm
  rw [h4, hpi, div_eq_mul_inv, div_eq_mul_inv, hden]
  ring

/-- For positive parameters `0 < σ`, `0 < α`, and `0 < ν`, the four-dimensional Matérn spectral
density is strictly positive at every frequency `ξ`. -/
theorem maternSpectralDensity4_pos {σ α ν : ℝ} (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (ξ : EuclideanSpace ℝ (Fin 4)) :
    0 < maternSpectralDensity4 σ α ν ξ := by
  rw [maternSpectralDensity4_def]
  have hf := Real.maternSpectralDensity_pos 4 hν hα ξ
  positivity

/-- The four-dimensional Matérn spectral density is even in the frequency variable `ξ`. -/
@[simp, grind =]
theorem maternSpectralDensity4_neg (σ α ν : ℝ) (ξ : EuclideanSpace ℝ (Fin 4)) :
    maternSpectralDensity4 σ α ν (-ξ) = maternSpectralDensity4 σ α ν ξ := by
  simp [maternSpectralDensity4_def]

/-- For `0 < α` and `0 < ν`, `maternSpectralDensity4 σ α ν` is Lebesgue integrable on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem integrable_maternSpectralDensity4 (σ : ℝ) {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    Integrable (maternSpectralDensity4 σ α ν) := by
  have hint := Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 4)) hν hα
  rw [finrank_euclideanSpace_fin] at hint
  exact hint.const_mul ((2 * π) ^ 4 * σ ^ 2)

/-- Fourier inversion formula for the four-dimensional Matérn spectral density:
`(2 * π)⁻¹ ^ 4 • ∫ ξ, exp (i ⟪ξ, h⟫) * f(ξ) dξ = σ² * M_{ν, α}(h)`. -/
theorem integral_cexp_inner_mul_maternSpectralDensity4 (σ : ℝ) {α ν : ℝ}
    (hα : 0 < α) (hν : 0 < ν) (h : EuclideanSpace ℝ (Fin 4)) :
    ((2 * π) ^ 4)⁻¹ •
        ∫ ξ : EuclideanSpace ℝ (Fin 4),
          Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (maternSpectralDensity4 σ α ν ξ : ℂ) =
      (σ ^ 2 * Real.maternCorrelation ν α h : ℂ) := by
  have h2pi : (2 * π) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  have hrewrite :
      (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (maternSpectralDensity4 σ α ν ξ : ℂ)) =
      fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        (((2 * π) ^ 4 * σ ^ 2 : ℝ) : ℂ) *
          (Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) *
            (Real.maternSpectralDensity 4 ν α ξ : ℂ)) := by
    ext ξ
    simp only [maternSpectralDensity4_def, Complex.ofReal_mul]
    ring
  rw [hrewrite, integral_const_mul,
    Real.integral_cexp_inner_mul_maternSpectralDensity_euclideanSpace 4 hν hα h,
    Complex.real_smul]
  push_cast
  field_simp [h2pi]

/-- Total integral of `maternSpectralDensity4 σ α ν` over `EuclideanSpace ℝ (Fin 4)` equals
`(2 * π) ^ 4 * σ ^ 2`. -/
@[simp]
theorem integral_maternSpectralDensity4 (σ : ℝ) {α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ∫ ξ : EuclideanSpace ℝ (Fin 4), maternSpectralDensity4 σ α ν ξ = (2 * π) ^ 4 * σ ^ 2 := by
  have h0 := integral_cexp_inner_mul_maternSpectralDensity4 σ hα hν 0
  simp only [inner_zero_right, Complex.ofReal_zero, zero_mul, Complex.exp_zero, one_mul,
    Real.maternCorrelation_zero, mul_one, integral_complex_ofReal, Complex.real_smul,
    ← Complex.ofReal_pow, ← Complex.ofReal_mul] at h0
  have hreal := Complex.ofReal_injective h0
  have h2pi : (2 * π) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  field_simp [h2pi] at hreal ⊢
  linarith

end MaternSpectralDensity4

/-! ### Stationary Matérn Gaussian fields on $\mathbb{R}^4$ and canonical realization -/

section StationaryMaternField

/-- Stationary isotropic Matérn covariance kernel `K(s, t) = σ² * M_{ν, α}(t - s)` on
`EuclideanSpace ℝ (Fin 4)`. -/
def maternCov (σ α ν : ℝ) (s t : EuclideanSpace ℝ (Fin 4)) : ℝ :=
  σ ^ 2 * Real.maternCorrelation ν α (t - s)

/-- Definitional formula for `maternCov`. -/
theorem maternCov_def (σ α ν : ℝ) (s t : EuclideanSpace ℝ (Fin 4)) :
    maternCov σ α ν s t = σ ^ 2 * Real.maternCorrelation ν α (t - s) := by rfl

/-- Diagonal value of the stationary Matérn covariance kernel: `maternCov σ α ν t t = σ²`. -/
@[simp]
theorem maternCov_self (σ α ν : ℝ) (t : EuclideanSpace ℝ (Fin 4)) :
    maternCov σ α ν t t = σ ^ 2 := by
  simp [maternCov_def]

/-- Symmetry of the stationary Matérn covariance kernel:
`maternCov σ α ν s t = maternCov σ α ν t s`. -/
theorem maternCov_symm (σ α ν : ℝ) (s t : EuclideanSpace ℝ (Fin 4)) :
    maternCov σ α ν s t = maternCov σ α ν t s := by
  rw [maternCov_def, maternCov_def, ← neg_sub s t, Real.maternCorrelation_neg]

/-- For `0 < α` and `0 < ν`, `maternCov σ α ν` is a positive-semidefinite covariance kernel on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem isCovarianceKernel_maternCov {σ α ν : ℝ} (hα : 0 < α) (hν : 0 < ν) :
    ProbabilityTheory.IsCovarianceKernel (maternCov σ α ν) := by
  intro I
  refine Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
    (Matrix.IsHermitian.ext fun i j ↦ by simpa using maternCov_symm σ α ν j.1 i.1) fun c ↦ ?_
  have hF := Real.isPositiveDefiniteSub_maternCorrelation (E := EuclideanSpace ℝ (Fin 4)) hν hα
  have hsum := hF.sum_nonneg (fun i : I ↦ (c i : ℂ)) (fun i : I ↦ i.1)
  have hre : 0 ≤ (∑ i : I, ∑ j : I,
      (c i : ℂ) * conj (c j : ℂ) * (Real.maternCorrelation ν α (i.1 - j.1) : ℂ)).re :=
    (Complex.nonneg_iff.mp hsum).1
  have hcast :
      (∑ i : I, ∑ j : I,
        (c i : ℂ) * conj (c j : ℂ) * (Real.maternCorrelation ν α (i.1 - j.1) : ℂ)) =
      ((∑ i : I, ∑ j : I, c i * c j * Real.maternCorrelation ν α (i.1 - j.1) : ℝ) : ℂ) := by
    push_cast
    simp only [Complex.conj_ofReal]
  rw [hcast, Complex.ofReal_re] at hre
  have hquad :
      star c ⬝ᵥ Matrix.mulVec (Matrix.of fun i j : I ↦ maternCov σ α ν i.1 j.1) c =
        σ ^ 2 * ∑ i : I, ∑ j : I, c i * c j * Real.maternCorrelation ν α (i.1 - j.1) := by
    simp only [dotProduct, Matrix.mulVec, Matrix.of_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    rw [maternCov_def, ← neg_sub i.1 j.1, Real.maternCorrelation_neg]
    ring
  rw [hquad]
  exact mul_nonneg (sq_nonneg σ) hre

/-- Predicate characterizing a mean-zero stationary isotropic Matérn Gaussian random field on
`EuclideanSpace ℝ (Fin 4)` with marginal standard deviation `σ`, inverse scale `α`, and
smoothness `ν`. -/
structure IsCenteredStationaryMaternField {Ω : Type*} [MeasurableSpace Ω]
    (Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ) (P : Measure Ω) (σ α ν : ℝ) : Prop where
  /-- Joint finite-dimensional marginals of `Y` are Gaussian. -/
  isGaussianProcess : ProbabilityTheory.IsGaussianProcess Y P
  /-- Every coordinate `Y t` is measurable. -/
  measurable : ∀ t, Measurable (Y t)
  /-- Every coordinate `Y t` has zero expectation. -/
  mean_zero : ∀ t, ∫ ω, Y t ω ∂P = 0
  /-- Covariance between `Y s` and `Y t` equals `maternCov σ α ν s t`. -/
  covariance_eq : ∀ s t, cov[Y s, Y t; P] = maternCov σ α ν s t

/-- Canonical Kolmogorov projective-limit probability law on `EuclideanSpace ℝ (Fin 4) → ℝ` of a
centered stationary Matérn Gaussian field with parameters `(σ, α, ν)`. -/
noncomputable def canonicalMaternLaw (σ α ν : ℝ) (hα : 0 < α) (hν : 0 < ν) :
    Measure (EuclideanSpace ℝ (Fin 4) → ℝ) :=
  ProbabilityTheory.gaussianProcessLaw 0 (maternCov σ α ν) (isCovarianceKernel_maternCov hα hν)

/-- Definitional formula for `canonicalMaternLaw`. -/
theorem canonicalMaternLaw_def (σ α ν : ℝ) (hα : 0 < α) (hν : 0 < ν) :
    canonicalMaternLaw σ α ν hα hν =
      ProbabilityTheory.gaussianProcessLaw 0 (maternCov σ α ν)
        (isCovarianceKernel_maternCov hα hν) := by rfl

/-- `canonicalMaternLaw σ α ν hα hν` is a probability measure. -/
instance instIsProbabilityMeasureCanonicalMaternLaw (σ α ν : ℝ) (hα : 0 < α) (hν : 0 < ν) :
    IsProbabilityMeasure (canonicalMaternLaw σ α ν hα hν) :=
  ProbabilityTheory.instIsProbabilityMeasureGaussianProcessLaw _ _ _

/-- The coordinate evaluation process `(t, ω) ↦ ω t` under `canonicalMaternLaw σ α ν hα hν` is a
centered stationary Matérn Gaussian field on `EuclideanSpace ℝ (Fin 4)`. -/
theorem isCenteredStationaryMaternField_eval (σ α ν : ℝ) (hα : 0 < α) (hν : 0 < ν) :
    IsCenteredStationaryMaternField (fun t (ω : EuclideanSpace ℝ (Fin 4) → ℝ) ↦ ω t)
      (canonicalMaternLaw σ α ν hα hν) σ α ν where
  isGaussianProcess := ProbabilityTheory.isGaussianProcess_eval_gaussianProcessLaw _ _ _
  measurable := measurable_pi_apply
  mean_zero := fun t ↦ ProbabilityTheory.integral_eval_gaussianProcessLaw _ _ _ t
  covariance_eq := fun s t ↦ ProbabilityTheory.covariance_eval_gaussianProcessLaw _ _ _ s t

end StationaryMaternField

/-! ### Continuous sample-path modifications on $\mathbb{R}^4$ and $\overline{D}$ -/

section ContinuousModification

private lemma norm_cexp_ofReal_mul_I_sub_one_le (θ : ℝ) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := by
  have hsq : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ^ 2 = (2 * |Real.sin (θ / 2)|) ^ 2 := by
    have hexp : Complex.exp ((θ : ℂ) * Complex.I) - 1 =
        ((Real.cos θ - 1 : ℝ) : ℂ) + (Real.sin θ : ℂ) * Complex.I := by
      rw [Complex.exp_ofReal_mul_I]
      push_cast
      ring
    rw [← Complex.normSq_eq_norm_sq, hexp, Complex.normSq_add_mul_I]
    have hcos_half : Real.cos θ = 1 - 2 * Real.sin (θ / 2) ^ 2 := by
      have h2 := Real.cos_two_mul (θ / 2)
      have hsc := Real.cos_sq_add_sin_sq (θ / 2)
      rw [show 2 * (θ / 2) = θ by ring] at h2
      linarith
    have hsc : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := Real.cos_sq_add_sin_sq θ
    calc (Real.cos θ - 1) ^ 2 + Real.sin θ ^ 2
        = (Real.cos θ ^ 2 + Real.sin θ ^ 2) - 2 * Real.cos θ + 1 := by ring
      _ = 1 - 2 * (1 - 2 * Real.sin (θ / 2) ^ 2) + 1 := by rw [hsc, hcos_half]
      _ = 4 * Real.sin (θ / 2) ^ 2 := by ring
      _ = (2 * |Real.sin (θ / 2)|) ^ 2 := by rw [mul_pow, sq_abs]; ring
  have habs : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| :=
    (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp hsq
  calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ = 2 * |Real.sin (θ / 2)| := habs
    _ ≤ 2 * |θ / 2| := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := θ / 2)) zero_le_two
    _ = |θ| := by rw [abs_div, abs_of_pos (zero_lt_two' ℝ)]; ring

private lemma norm_cexp_ofReal_mul_I_sub_one_le_two_mul_rpow (θ : ℝ) {β : ℝ}
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 * |θ| ^ β := by
  by_cases hθ : |θ| ≤ 1
  · have hrpow : |θ| ≤ |θ| ^ β := by
      rcases eq_or_lt_of_le hβ0 with rfl | hβ_pos
      · simpa using hθ
      · rcases eq_or_lt_of_le (abs_nonneg θ) with h0 | hpos
        · rw [← h0, Real.zero_rpow hβ_pos.ne']
        · conv_lhs => rw [← Real.rpow_one |θ|]
          exact Real.rpow_le_rpow_of_exponent_ge hpos hθ hβ1
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ |θ| := norm_cexp_ofReal_mul_I_sub_one_le θ
      _ ≤ |θ| ^ β := hrpow
      _ ≤ 2 * |θ| ^ β := le_mul_of_one_le_left (by positivity) one_le_two
  · push Not at hθ
    have h2 : ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
      calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖
          ≤ ‖Complex.exp ((θ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
        _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
        _ = 2 := by norm_num
    have h1 : 1 ≤ |θ| ^ β := Real.one_le_rpow hθ.le hβ0
    calc ‖Complex.exp ((θ : ℂ) * Complex.I) - 1‖ ≤ 2 := h2
      _ = 2 * 1 := (mul_one 2).symm
      _ ≤ 2 * |θ| ^ β := mul_le_mul_of_nonneg_left h1 zero_le_two

private lemma integral_even_pow_eq_variance_pow_mul {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {X : Ω → ℝ} (hX_meas : Measurable X) (hX_gauss : HasGaussianLaw X P)
    (hX_mean : ∫ ω, X ω ∂P = 0) (k : ℕ) :
    Integrable (fun ω ↦ |X ω| ^ (2 * k)) P ∧
      ∫ ω, |X ω| ^ (2 * k) ∂P =
        (∫ ω, X ω ^ 2 ∂P) ^ k * ∫ z : ℝ, z ^ (2 * k) ∂(gaussianReal 0 1) := by
  have : IsProbabilityMeasure P := hX_gauss.isProbabilityMeasure
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · simp only [mul_zero, pow_zero, one_mul]
    exact ⟨integrable_const 1, by simp⟩
  · have hmem : MemLp X (2 * k : ℕ) P :=
      hX_gauss.memLp (ENNReal.natCast_ne_top _)
    have hint : Integrable (fun ω ↦ |X ω| ^ (2 * k)) P := by
      simpa [Real.norm_eq_abs] using hmem.integrable_norm_pow'
    set v : ℝ := ∫ ω, X ω ^ 2 ∂P
    have hv_nonneg : 0 ≤ v := integral_nonneg fun ω ↦ sq_nonneg (X ω)
    have hvar : Var[X; P] = v := by
      rw [variance_eq_integral hX_meas.aemeasurable, hX_mean]
      simp [v]
    have hmap : P.map X = (gaussianReal 0 1).map (√v * ·) := by
      rw [hX_gauss.map_eq_gaussianReal, hX_mean, hvar, gaussianReal_map_const_mul, mul_zero]
      congr 1
      ext
      simp [Real.sq_sqrt hv_nonneg, Real.coe_toNNReal v hv_nonneg]
    have habs_eq : (fun ω ↦ |X ω| ^ (2 * k)) = fun ω ↦ X ω ^ (2 * k) :=
      funext fun ω ↦ (even_two_mul k).pow_abs (X ω)
    have himg1 : ∫ x : ℝ, x ^ (2 * k) ∂(P.map X) = ∫ ω, X ω ^ (2 * k) ∂P :=
      integral_map hX_meas.aemeasurable (by fun_prop)
    have himg2 :
        ∫ x : ℝ, x ^ (2 * k) ∂((gaussianReal 0 1).map (√v * ·)) =
          ∫ z : ℝ, (√v * z) ^ (2 * k) ∂(gaussianReal 0 1) :=
      integral_map (by fun_prop) (by fun_prop)
    have hcalc : ∫ ω, |X ω| ^ (2 * k) ∂P =
        v ^ k * ∫ z : ℝ, z ^ (2 * k) ∂(gaussianReal 0 1) := by
      rw [habs_eq, ← himg1, hmap, himg2]
      have hmul : (fun z : ℝ ↦ (√v * z) ^ (2 * k)) = fun z : ℝ ↦ (√v) ^ (2 * k) * z ^ (2 * k) :=
        funext fun z ↦ mul_pow (√v) z (2 * k)
      rw [hmul, integral_const_mul]
      congr 1
      rw [pow_mul, Real.sq_sqrt hv_nonneg]
    exact ⟨hint, hcalc⟩

/-- Exact increment second moment for a centered stationary Matérn field on
`EuclideanSpace ℝ (Fin 4)`:
`∫ ω, (Y t ω - Y s ω) ^ 2 ∂P = 2 * σ² * (1 - M_{ν, α}(t - s))`. -/
theorem integral_sq_sub_eq {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    (s t : EuclideanSpace ℝ (Fin 4)) :
    ∫ ω, (Y t ω - Y s ω) ^ 2 ∂P = 2 * σ ^ 2 * (1 - Real.maternCorrelation ν α (t - s)) := by
  have : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  have ht2 : MemLp (Y t) 2 P := (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two
  have hs2 : MemLp (Y s) 2 P := (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two
  have hint_tt : Integrable (fun ω ↦ Y t ω ^ 2) P :=
    (ht2.integrable_mul ht2).congr (.of_forall fun ω ↦ (sq (Y t ω)).symm)
  have hint_ss : Integrable (fun ω ↦ Y s ω ^ 2) P :=
    (hs2.integrable_mul hs2).congr (.of_forall fun ω ↦ (sq (Y s ω)).symm)
  have hint_ts : Integrable (fun ω ↦ Y t ω * Y s ω) P := ht2.integrable_mul hs2
  have hexp :
      (fun ω ↦ (Y t ω - Y s ω) ^ 2) =
        fun ω ↦ (Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) + Y s ω ^ 2 := by
    ext ω; ring
  have hadd :
      ∫ ω, ((Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) + Y s ω ^ 2) ∂P =
        (∫ ω, (Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) ∂P) + ∫ ω, Y s ω ^ 2 ∂P :=
    integral_add (hint_tt.sub (hint_ts.const_mul 2)) hint_ss
  have hsub :
      ∫ ω, (Y t ω ^ 2 - 2 * (Y t ω * Y s ω)) ∂P =
        (∫ ω, Y t ω ^ 2 ∂P) - 2 * ∫ ω, Y t ω * Y s ω ∂P := by
    rw [integral_sub hint_tt (hint_ts.const_mul 2), integral_const_mul]
  rw [hexp, hadd, hsub]
  have hcov_eq (u w : EuclideanSpace ℝ (Fin 4)) :
      ∫ ω, Y u ω * Y w ω ∂P = maternCov σ α ν u w := by
    have hu := (hY.isGaussianProcess.hasGaussianLaw_eval u).memLp_two
    have hw := (hY.isGaussianProcess.hasGaussianLaw_eval w).memLp_two
    have hcov := covariance_eq_sub hu hw
    rw [hY.covariance_eq u w, hY.mean_zero u, hY.mean_zero w, mul_zero, sub_zero] at hcov
    exact hcov.symm
  have htt := hcov_eq t t
  have hss := hcov_eq s s
  have hts := hcov_eq t s
  simp only [← sq] at htt hss
  rw [htt, hss, hts, maternCov_self, maternCov_self, maternCov_symm σ α ν t s, maternCov_def]
  ring

/-- Spectral representation of the increment second moment for a centered stationary Matérn field
on `EuclideanSpace ℝ (Fin 4)`. -/
theorem integral_sq_sub_eq_spectral {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν) (hα : 0 < α) (hν : 0 < ν)
    (s t : EuclideanSpace ℝ (Fin 4)) :
    ∫ ω, (Y t ω - Y s ω) ^ 2 ∂P =
      ((2 * π) ^ 4)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin 4),
          ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
            maternSpectralDensity4 σ α ν ξ := by
  set h : EuclideanSpace ℝ (Fin 4) := t - s
  set f : EuclideanSpace ℝ (Fin 4) → ℝ := maternSpectralDensity4 σ α ν
  have hf_int : Integrable f := integrable_maternSpectralDensity4 σ hα hν
  have hexp_int (u : EuclideanSpace ℝ (Fin 4)) :
      Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
        Complex.exp ((⟪ξ, u⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) := by
    refine hf_int.norm.mono' ?_ (.of_forall fun ξ ↦ ?_)
    · exact (Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const)).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable hf_int.aestronglyMeasurable)
    · rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, Complex.norm_real]
  have hid (ξ : EuclideanSpace ℝ (Fin 4)) :
      ((‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 * f ξ : ℝ) : ℂ) =
        2 * (f ξ : ℂ) -
          Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) -
          Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) := by
    set z : ℂ := Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I)
    have hconj : conj z = Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) := by
      dsimp [z]
      rw [← Complex.exp_conj, map_mul, Complex.conj_ofReal, Complex.conj_I, inner_neg_right,
        Complex.ofReal_neg]
      ring_nf
    have hzz : z * conj z = 1 := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.norm_exp_ofReal_mul_I, one_pow,
        Complex.ofReal_one]
    rw [Complex.ofReal_mul, ← Complex.normSq_eq_norm_sq, ← Complex.mul_conj, map_sub, map_one]
    have hsub : (z - 1) * (conj z - 1) = 2 - z - conj z := by
      linear_combination hzz
    rw [hsub, hconj]
    ring
  have hspec :
      ((∫ ξ : EuclideanSpace ℝ (Fin 4),
          ‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 * f ξ : ℝ) : ℂ) =
        2 * (∫ ξ : EuclideanSpace ℝ (Fin 4), (f ξ : ℂ)) -
          (∫ ξ : EuclideanSpace ℝ (Fin 4),
            Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) -
          (∫ ξ : EuclideanSpace ℝ (Fin 4),
            Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) := by
    have hsub1 :
        ∫ ξ : EuclideanSpace ℝ (Fin 4),
          (2 * (f ξ : ℂ) - Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) -
            Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) =
          (∫ ξ : EuclideanSpace ℝ (Fin 4),
            2 * (f ξ : ℂ) - Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) -
            ∫ ξ : EuclideanSpace ℝ (Fin 4),
              Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) :=
      integral_sub ((hf_int.ofReal.const_mul 2).sub (hexp_int h)) (hexp_int (-h))
    have hsub2 :
        ∫ ξ : EuclideanSpace ℝ (Fin 4),
          2 * (f ξ : ℂ) - Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) =
          (∫ ξ : EuclideanSpace ℝ (Fin 4), 2 * (f ξ : ℂ)) -
            ∫ ξ : EuclideanSpace ℝ (Fin 4),
              Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) :=
      integral_sub (hf_int.ofReal.const_mul 2) (hexp_int h)
    have hfun :
        (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
          ((‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 * f ξ : ℝ) : ℂ)) =
        fun ξ : EuclideanSpace ℝ (Fin 4) ↦
          (2 * (f ξ : ℂ) - Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) -
            Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ) := funext hid
    rw [← integral_complex_ofReal, hfun, hsub1, hsub2, integral_const_mul]
  have h2pi : (2 * π) ^ 4 ≠ 0 := pow_ne_zero 4 (by positivity)
  have h2piℂ : ((2 * π : ℂ) ^ 4) ≠ 0 := pow_ne_zero 4 (by positivity)
  have h_inv_h := integral_cexp_inner_mul_maternSpectralDensity4 σ hα hν h
  have h_inv_nh := integral_cexp_inner_mul_maternSpectralDensity4 σ hα hν (-h)
  rw [Real.maternCorrelation_neg] at h_inv_nh
  have h0 : ∫ ξ : EuclideanSpace ℝ (Fin 4), (f ξ : ℂ) = (((2 * π) ^ 4 * σ ^ 2 : ℝ) : ℂ) := by
    rw [integral_complex_ofReal, integral_maternSpectralDensity4 σ hα hν]
  have h_int_h :
      (∫ ξ : EuclideanSpace ℝ (Fin 4),
        Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) =
      (((2 * π) ^ 4 * (σ ^ 2 * Real.maternCorrelation ν α h) : ℝ) : ℂ) := by
    rw [Complex.real_smul] at h_inv_h
    push_cast at h_inv_h ⊢
    rw [← h_inv_h, ← mul_assoc, mul_inv_cancel₀ h2piℂ, one_mul]
  have h_int_nh :
      (∫ ξ : EuclideanSpace ℝ (Fin 4),
        Complex.exp ((⟪ξ, -h⟫_ℝ : ℂ) * Complex.I) * (f ξ : ℂ)) =
      (((2 * π) ^ 4 * (σ ^ 2 * Real.maternCorrelation ν α h) : ℝ) : ℂ) := by
    rw [Complex.real_smul] at h_inv_nh
    push_cast at h_inv_nh ⊢
    rw [← h_inv_nh, ← mul_assoc, mul_inv_cancel₀ h2piℂ, one_mul]
  rw [h0, h_int_h, h_int_nh] at hspec
  have hspec' :
      ((∫ ξ : EuclideanSpace ℝ (Fin 4),
          ‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 * f ξ : ℝ) : ℂ) =
        ((2 * ((2 * π) ^ 4 * σ ^ 2) -
          (2 * π) ^ 4 * (σ ^ 2 * Real.maternCorrelation ν α h) -
          (2 * π) ^ 4 * (σ ^ 2 * Real.maternCorrelation ν α h) : ℝ) : ℂ) := by
    rw [hspec]
    push_cast
    ring
  have hreal := Complex.ofReal_injective hspec'
  rw [integral_sq_sub_eq hY s t]
  change 2 * σ ^ 2 * (1 - Real.maternCorrelation ν α h) =
    ((2 * π) ^ 4)⁻¹ * ∫ ξ : EuclideanSpace ℝ (Fin 4),
      ‖Complex.exp ((⟪ξ, h⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 * f ξ
  rw [hreal]
  field_simp [h2pi]
  ring

/-- Second-moment Hölder increment bound for a centered stationary Matérn field on
`EuclideanSpace ℝ (Fin 4)`: with `β = min (ν / 2) (1 / 2)`, there exists `C ≥ 0` such that
`∫ ω, (Y t ω - Y s ω) ^ 2 ∂P ≤ C * dist t s ^ (2 * β)` for all `s, t`. -/
theorem integral_sq_sub_le {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ s t : EuclideanSpace ℝ (Fin 4),
        ∫ ω, (Y t ω - Y s ω) ^ 2 ∂P ≤ C * dist t s ^ (2 * min (ν / 2) (1 / 2)) := by
  set β : ℝ := min (ν / 2) (1 / 2)
  have hβ_pos : 0 < β := lt_min (half_pos hν) (by norm_num)
  have hβ_le_half : β ≤ 1 / 2 := min_le_right _ _
  have hβ_le_one : β ≤ 1 := hβ_le_half.trans (by norm_num)
  have hβ_lt_ν : β < ν := (min_le_left _ _).trans_lt (half_lt_self hν)
  have hνβ_pos : 0 < ν - β := sub_pos.mpr hβ_lt_ν
  set K₀ : ℝ :=
    ((2 * π) ^ 4 * Real.Gamma (ν + 2) / Real.Gamma ν) *
      (Real.Gamma (ν - β) / Real.Gamma ((ν - β) + 2)) *
      σ ^ 2 * α ^ (2 * β)
  have hγ1 := Real.Gamma_pos_of_pos hν
  have hγ2 := Real.Gamma_pos_of_pos (by positivity : 0 < ν + 2)
  have hγ3 := Real.Gamma_pos_of_pos hνβ_pos
  have hγ4 := Real.Gamma_pos_of_pos (by positivity : 0 < (ν - β) + 2)
  have hK₀_pos : 0 < K₀ := by positivity
  set C : ℝ := ((2 * π) ^ 4)⁻¹ * (4 * K₀)
  refine ⟨C, by positivity, fun s t ↦ ?_⟩
  rw [integral_sq_sub_eq_spectral hY hα hν s t]
  have hint_shifted : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      Real.maternSpectralDensity 4 (ν - β) α ξ) := by
    have h := Real.integrable_maternSpectralDensity (E := EuclideanSpace ℝ (Fin 4)) hνβ_pos hα
    rwa [finrank_euclideanSpace_fin] at h
  have hint_dom : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      (4 * K₀ * dist t s ^ (2 * β)) * Real.maternSpectralDensity 4 (ν - β) α ξ) :=
    hint_shifted.const_mul _
  have hint_lhs : Integrable (fun ξ : EuclideanSpace ℝ (Fin 4) ↦
      ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
        maternSpectralDensity4 σ α ν ξ) := by
    refine ((integrable_maternSpectralDensity4 σ hα hν).const_mul 4).mono' ?_
      (.of_forall fun ξ ↦ ?_)
    · exact ((Complex.continuous_exp.comp
        ((Complex.continuous_ofReal.comp
          (continuous_id.inner continuous_const)).mul continuous_const)).sub
        continuous_const).norm.pow 2 |>.aestronglyMeasurable.mul
        (integrable_maternSpectralDensity4 σ hα hν).aestronglyMeasurable
    · have h4 : ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 ≤ 4 := by
        have h2 : ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ≤ 2 := by
          calc ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖
              ≤ ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I)‖ + ‖(1 : ℂ)‖ := norm_sub_le _ _
            _ = 1 + 1 := by rw [Complex.norm_exp_ofReal_mul_I, norm_one]
            _ = 2 := by norm_num
        nlinarith [norm_nonneg (Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1)]
      have hf_nn : 0 ≤ maternSpectralDensity4 σ α ν ξ :=
        (maternSpectralDensity4_pos hσ hα hν ξ).le
      rw [Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) hf_nn)]
      exact mul_le_mul_of_nonneg_right h4 hf_nn
  have hpt : ∀ ξ : EuclideanSpace ℝ (Fin 4),
      ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
        maternSpectralDensity4 σ α ν ξ ≤
      (4 * K₀ * dist t s ^ (2 * β)) * Real.maternSpectralDensity 4 (ν - β) α ξ := by
    intro ξ
    have hf_nn : 0 ≤ maternSpectralDensity4 σ α ν ξ :=
      (maternSpectralDensity4_pos hσ hα hν ξ).le
    have htrig : ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 ≤
        4 * |⟪ξ, t - s⟫_ℝ| ^ (2 * β) := by
      have h1 := norm_cexp_ofReal_mul_I_sub_one_le_two_mul_rpow (⟪ξ, t - s⟫_ℝ) hβ_pos.le hβ_le_one
      have hsq : ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 ≤
          (2 * |⟪ξ, t - s⟫_ℝ| ^ β) ^ 2 :=
        sq_le_sq' (by linarith [norm_nonneg (Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1)]) h1
      rw [mul_pow, ← Real.rpow_natCast (|⟪ξ, t - s⟫_ℝ| ^ β) 2,
        ← Real.rpow_mul (abs_nonneg _),
        show β * ((2 : ℕ) : ℝ) = 2 * β by push_cast; ring] at hsq
      norm_num at hsq
      exact hsq
    have hcs : |⟪ξ, t - s⟫_ℝ| ^ (2 * β) ≤ ‖ξ‖ ^ (2 * β) * dist t s ^ (2 * β) := by
      have hinner : |⟪ξ, t - s⟫_ℝ| ≤ ‖ξ‖ * dist t s := by
        rw [dist_eq_norm]
        exact abs_real_inner_le_norm ξ (t - s)
      rw [← Real.mul_rpow (norm_nonneg ξ) dist_nonneg]
      exact Real.rpow_le_rpow (abs_nonneg _) hinner (by positivity)
    have hbase : ‖ξ‖ ^ (2 * β) ≤ (α ^ 2 + ‖ξ‖ ^ 2) ^ β := by
      have hsq : ‖ξ‖ ^ (2 * β) = (‖ξ‖ ^ 2) ^ β := by
        rw [← Real.rpow_natCast ‖ξ‖ 2, ← Real.rpow_mul (norm_nonneg ξ),
          show ((2 : ℕ) : ℝ) * β = 2 * β by push_cast; ring]
      rw [hsq]
      exact Real.rpow_le_rpow (sq_nonneg _) (by linarith [sq_nonneg α]) hβ_pos.le
    have hprod_eq :
        (α ^ 2 + ‖ξ‖ ^ 2) ^ β * maternSpectralDensity4 σ α ν ξ =
          K₀ * Real.maternSpectralDensity 4 (ν - β) α ξ := by
      rw [maternSpectralDensity4_eq, Real.maternSpectralDensity_def]
      have h4 : ((4 : ℕ) : ℝ) / 2 = 2 := by norm_num
      have hpi : π ^ (2 : ℝ) = π ^ 2 := Real.rpow_two π
      have hpos_b : 0 < α ^ 2 + ‖ξ‖ ^ 2 := by positivity
      have hrpow_b :
          (α ^ 2 + ‖ξ‖ ^ 2) ^ β * (α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2)) =
            ((α ^ 2 + ‖ξ‖ ^ 2) ^ ((ν - β) + 2))⁻¹ := by
        rw [← Real.rpow_add hpos_b, ← Real.rpow_neg hpos_b.le]
        congr 1
        ring
      have hrpow_a : α ^ (2 * β) * α ^ (2 * (ν - β)) = α ^ (2 * ν) := by
        rw [← Real.rpow_add hα]
        congr 1
        ring
      rw [h4, hpi]
      calc (α ^ 2 + ‖ξ‖ ^ 2) ^ β *
            (((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
              σ ^ 2 * α ^ (2 * ν) * (α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2)))
          = ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
              σ ^ 2 * α ^ (2 * ν) *
              ((α ^ 2 + ‖ξ‖ ^ 2) ^ β * (α ^ 2 + ‖ξ‖ ^ 2) ^ (-(ν + 2))) := by ring
        _ = ((2 * π) ^ 4 * Real.Gamma (ν + 2) / (π ^ 2 * Real.Gamma ν)) *
              σ ^ 2 * (α ^ (2 * β) * α ^ (2 * (ν - β))) *
              ((α ^ 2 + ‖ξ‖ ^ 2) ^ ((ν - β) + 2))⁻¹ := by rw [hrpow_b, hrpow_a]
        _ = K₀ * ((Real.Gamma ((ν - β) + 2) / (π ^ 2 * Real.Gamma (ν - β))) *
              (α ^ (2 * (ν - β)) / (α ^ 2 + ‖ξ‖ ^ 2) ^ ((ν - β) + 2))) := by
            dsimp [K₀]
            rw [div_eq_mul_inv]
            field_simp [hγ1.ne', hγ3.ne', hγ4.ne', Real.pi_ne_zero]
    calc ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
          maternSpectralDensity4 σ α ν ξ
        ≤ (4 * (‖ξ‖ ^ (2 * β) * dist t s ^ (2 * β))) *
            maternSpectralDensity4 σ α ν ξ := by
          gcongr
          exact htrig.trans (mul_le_mul_of_nonneg_left hcs zero_le_four)
      _ = 4 * dist t s ^ (2 * β) * (‖ξ‖ ^ (2 * β) * maternSpectralDensity4 σ α ν ξ) := by ring
      _ ≤ 4 * dist t s ^ (2 * β) *
            ((α ^ 2 + ‖ξ‖ ^ 2) ^ β * maternSpectralDensity4 σ α ν ξ) := by
          gcongr
      _ = (4 * K₀ * dist t s ^ (2 * β)) * Real.maternSpectralDensity 4 (ν - β) α ξ := by
          rw [hprod_eq]; ring
  have hint_le :
      ∫ ξ : EuclideanSpace ℝ (Fin 4),
        ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
          maternSpectralDensity4 σ α ν ξ ≤
      4 * K₀ * dist t s ^ (2 * β) := by
    have hm := integral_mono hint_lhs hint_dom hpt
    rw [integral_const_mul,
      Real.integral_maternSpectralDensity_euclideanSpace 4 hνβ_pos hα, mul_one] at hm
    exact hm
  calc ((2 * π) ^ 4)⁻¹ *
        ∫ ξ : EuclideanSpace ℝ (Fin 4),
          ‖Complex.exp ((⟪ξ, t - s⟫_ℝ : ℂ) * Complex.I) - 1‖ ^ 2 *
            maternSpectralDensity4 σ α ν ξ
      ≤ ((2 * π) ^ 4)⁻¹ * (4 * K₀ * dist t s ^ (2 * β)) := by gcongr
    _ = C * dist t s ^ (2 * β) := by dsimp [C]; ring

/-- **Global Continuous Modification on $\mathbb{R}^4$**: every centered stationary Matérn
Gaussian field on `EuclideanSpace ℝ (Fin 4)` with `0 < σ`, `0 < α`, and `0 < ν` admits a
coordinatewise measurable modification whose sample paths are everywhere continuous on
`EuclideanSpace ℝ (Fin 4)`. -/
theorem exists_continuous_modification {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    ∃ Y_cont : EuclideanSpace ℝ (Fin 4) → Ω → ℝ,
      (∀ x, Measurable (Y_cont x)) ∧ IsModification P Y Y_cont ∧
        ∀ ω, Continuous (Y_cont · ω) := by
  have : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  obtain ⟨C₂, hC₂_nn, hsq_le⟩ := integral_sq_sub_le hY hσ hα hν
  set β : ℝ := min (ν / 2) (1 / 2)
  have hβ_pos : 0 < β := lt_min (half_pos hν) (by norm_num)
  set k : ℕ := Nat.ceil (4 / (2 * β)) + 1
  have hk_pos : 0 < k := Nat.succ_pos _
  set p : ℝ := ((2 * k : ℕ) : ℝ)
  set q : ℝ := ((2 * k : ℕ) : ℝ) * β
  have hp_pos : 0 < p := by positivity
  have hq_gt : ((4 : ℕ) : ℝ) < q := by
    have hceil : 4 / (2 * β) ≤ (Nat.ceil (4 / (2 * β)) : ℝ) := Nat.le_ceil _
    have hk_gt : 4 / (2 * β) < (k : ℝ) := by
      dsimp [k]
      push_cast
      linarith
    have hmul : (4 / (2 * β)) * (2 * β) < (k : ℝ) * (2 * β) :=
      mul_lt_mul_of_pos_right hk_gt (by positivity)
    rw [div_mul_cancel₀ _ (by positivity)] at hmul
    dsimp [q]
    push_cast
    linarith
  have hq_pos : 0 < q := lt_of_le_of_lt (by norm_num) hq_gt
  set C_k : ℝ := ∫ z : ℝ, z ^ (2 * k) ∂(gaussianReal 0 1)
  have hC_k_nn : 0 ≤ C_k :=
    integral_nonneg fun z ↦ by rw [mul_comm 2 k, pow_mul]; exact sq_nonneg (z ^ k)
  set M_real : ℝ := C_k * C₂ ^ k
  have hM_nn : 0 ≤ M_real := mul_nonneg hC_k_nn (pow_nonneg hC₂_nn k)
  have hmoment : ∀ s t : EuclideanSpace ℝ (Fin 4),
      Integrable (fun ω ↦ |Y s ω - Y t ω| ^ p) P ∧
        ∫ ω, |Y s ω - Y t ω| ^ p ∂P ≤ M_real * dist s t ^ q := by
    intro s t
    have hX_meas : Measurable (fun ω ↦ Y s ω - Y t ω) :=
      (hY.measurable s).sub (hY.measurable t)
    have hX_gauss : HasGaussianLaw (fun ω ↦ Y s ω - Y t ω) P :=
      hY.isGaussianProcess.hasGaussianLaw_fun_sub
    have hX_mean : ∫ ω, (Y s ω - Y t ω) ∂P = 0 := by
      have hs_int : Integrable (Y s) P :=
        (hY.isGaussianProcess.hasGaussianLaw_eval s).memLp_two.integrable one_le_two
      have ht_int : Integrable (Y t) P :=
        (hY.isGaussianProcess.hasGaussianLaw_eval t).memLp_two.integrable one_le_two
      rw [integral_sub hs_int ht_int, hY.mean_zero s, hY.mean_zero t, sub_zero]
    obtain ⟨hint_nat, heq_nat⟩ := integral_even_pow_eq_variance_pow_mul hX_meas hX_gauss hX_mean k
    have hrpow_eq : (fun ω ↦ |Y s ω - Y t ω| ^ p) = fun ω ↦ |Y s ω - Y t ω| ^ (2 * k) :=
      funext fun ω ↦ Real.rpow_natCast |Y s ω - Y t ω| (2 * k)
    refine ⟨hrpow_eq ▸ hint_nat, ?_⟩
    rw [hrpow_eq, heq_nat]
    have hv_nn : 0 ≤ ∫ ω, (Y s ω - Y t ω) ^ 2 ∂P := integral_nonneg fun ω ↦ sq_nonneg _
    have hv_pow : (∫ ω, (Y s ω - Y t ω) ^ 2 ∂P) ^ k ≤ C₂ ^ k * dist s t ^ q := by
      calc (∫ ω, (Y s ω - Y t ω) ^ 2 ∂P) ^ k
          ≤ (C₂ * dist s t ^ (2 * β)) ^ k := pow_le_pow_left₀ hv_nn (hsq_le t s) k
        _ = C₂ ^ k * (dist s t ^ (2 * β)) ^ k := by rw [mul_pow]
        _ = C₂ ^ k * dist s t ^ q := by
            congr 1
            rw [← Real.rpow_natCast (dist s t ^ (2 * β)) k,
              ← Real.rpow_mul dist_nonneg]
            congr 1
            dsimp [q]
            push_cast
            ring
    calc (∫ ω, (Y s ω - Y t ω) ^ 2 ∂P) ^ k * C_k
        = C_k * (∫ ω, (Y s ω - Y t ω) ^ 2 ∂P) ^ k := mul_comm _ _
      _ ≤ C_k * (C₂ ^ k * dist s t ^ q) := mul_le_mul_of_nonneg_left hv_pow hC_k_nn
      _ = M_real * dist s t ^ q := by dsimp [M_real]; ring
  have hkol : IsKolmogorovProcess Y P p q ⟨M_real, hM_nn⟩ := by
    refine IsKolmogorovProcess.mk_of_secondCountableTopology hY.measurable (fun s t ↦ ?_)
      hp_pos hq_pos
    have hpt (ω : Ω) : edist (Y s ω) (Y t ω) ^ p = ENNReal.ofReal (|Y s ω - Y t ω| ^ p) := by
      rw [edist_dist, Real.dist_eq, ENNReal.ofReal_rpow_of_nonneg (abs_nonneg _) hp_pos.le]
    rw [lintegral_congr hpt, ← ofReal_integral_eq_lintegral_ofReal (hmoment s t).1
      (.of_forall fun _ ↦ Real.rpow_nonneg (abs_nonneg _) p)]
    refine (ENNReal.ofReal_le_ofReal (hmoment s t).2).trans_eq ?_
    rw [ENNReal.ofReal_mul hM_nn, ENNReal.ofReal_eq_coe_nnreal hM_nn,
      ← ENNReal.ofReal_rpow_of_nonneg dist_nonneg hq_pos.le, ← edist_dist s t]
    rfl
  let e : EuclideanSpace ℝ (Fin 4) ≃L[ℝ] (Fin 4 → ℝ) := EuclideanSpace.equiv (Fin 4) ℝ
  have h_lip : LipschitzWith 2 (e.symm : (Fin 4 → ℝ) → EuclideanSpace ℝ (Fin 4)) := by
    refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin 4, dist (e.symm u i) (e.symm v i) ^ 2 ≤ 4 * dist u v ^ 2 := by
      calc ∑ i : Fin 4, dist (e.symm u i) (e.symm v i) ^ 2
          = ∑ i : Fin 4, dist (u i) (v i) ^ 2 := rfl
        _ ≤ ∑ _i : Fin 4, dist u v ^ 2 :=
          Finset.sum_le_sum fun i _ ↦ pow_le_pow_left₀ dist_nonneg (dist_le_pi_dist u v i) 2
        _ = 4 * dist u v ^ 2 := by simp
    calc √(∑ i : Fin 4, dist (e.symm u i) (e.symm v i) ^ 2)
        ≤ √(4 * dist u v ^ 2) := Real.sqrt_le_sqrt hsum
      _ = ((2 : ℝ≥0) : ℝ) * dist u v := by
          rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq dist_nonneg,
            show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
          norm_num
  have hX_pi : IsAEKolmogorovProcess (fun u ↦ Y (e.symm u)) P p q
      (⟨M_real, hM_nn⟩ * (2 : ℝ≥0) ^ q) :=
    hkol.IsAEKolmogorovProcess.comp_lipschitzWith h_lip
  obtain ⟨Z, hZ_mod, hZ_meas, hZ_cont, _, _, _⟩ :=
    ProbabilityTheory.exists_measurable_locallyHolder_modification_pi_real
      (Ω := Ω) (P := P) (E := ℝ) (d := 4) (p := p) (q := q)
      (X := fun u ↦ Y (e.symm u)) hq_gt fun R _ ↦
        ⟨⟨M_real, hM_nn⟩ * (2 : ℝ≥0) ^ q, by
          have hiso : Isometry (fun (u : Fin 4 → Icc (-(R : ℝ)) (R : ℝ)) (i : Fin 4) ↦ (u i).1) :=
            Isometry.of_dist_eq fun u v ↦ le_antisymm
              ((dist_pi_le_iff dist_nonneg).mpr fun i ↦ dist_le_pi_dist u v i)
              ((dist_pi_le_iff dist_nonneg).mpr fun i ↦
                dist_le_pi_dist (fun j ↦ (u j).1) (fun j ↦ (v j).1) i)
          simpa using hX_pi.comp_lipschitzWith hiso.lipschitzWith⟩
  let Y_cont : EuclideanSpace ℝ (Fin 4) → Ω → ℝ := fun x ω ↦ Z (e x) ω
  have hY_cont_meas : ∀ x, Measurable (Y_cont x) := fun x ↦ hZ_meas (e x)
  have hY_cont_mod : IsModification P Y Y_cont :=
    isModification_iff.mpr fun x ↦ by
      simpa [Y_cont, e.symm_apply_apply] using isModification_iff.mp hZ_mod (e x)
  have hY_cont_paths : ∀ ω, Continuous (Y_cont · ω) := fun ω ↦
    (hZ_cont ω).comp e.continuous
  exact ⟨Y_cont, hY_cont_meas, hY_cont_mod, hY_cont_paths⟩

/-- **Continuous Modification on $\overline{D}$**: for any
`D : Set (EuclideanSpace ℝ (Fin 4))` and any centered stationary Matérn Gaussian field `Y` with
`0 < σ`, `0 < α`, and `0 < ν`, there exists a Borel measurable map `Y_tilde : Ω → C(closure D, ℝ)`
such that `Y_tilde · x =ᵐ[P] Y x.1` for every `x : closure D`. -/
theorem exists_continuous_modification_closure {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (D : Set (EuclideanSpace ℝ (Fin 4))) :
    ∃ Y_tilde : Ω → C(closure D, ℝ),
      Measurable Y_tilde ∧ ∀ x : closure D, (fun ω ↦ Y_tilde ω x) =ᵐ[P] Y x.1 := by
  obtain ⟨Y_cont, hY_cont_meas, hY_cont_mod, hY_cont_paths⟩ :=
    exists_continuous_modification hY hσ hα hν
  let Y_tilde : Ω → C(closure D, ℝ) := fun ω ↦
    ⟨fun x : closure D ↦ Y_cont x.1 ω, (hY_cont_paths ω).comp continuous_subtype_val⟩
  have hlc : LocallyCompactSpace (closure D) := isClosed_closure.locallyCompactSpace
  have hmeas : Measurable Y_tilde := by
    rw [ContinuousMap.measurable_iff_subtype_eval_of_dense
      (dense_univ : Dense (univ : Set (closure D)))]
    intro x
    exact hY_cont_meas x.1.1
  exact ⟨Y_tilde, hmeas, fun x ↦ (hY_cont_mod x.1).symm⟩

/-- On any countable subset `S ⊆ closure D`, a continuous modification agrees with `Y`
simultaneously at every point of `S` almost surely. -/
theorem ae_forall_mem_of_continuous_modification {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {P : Measure Ω} {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ}
    {D S : Set (EuclideanSpace ℝ (Fin 4))} (hS : S.Countable) (hSD : S ⊆ closure D)
    {Y_tilde : Ω → C(closure D, ℝ)}
    (hY_tilde_ae : ∀ x : closure D, (fun ω ↦ Y_tilde ω x) =ᵐ[P] Y x.1) :
    ∀ᵐ ω ∂P, ∀ t : S, Y_tilde ω ⟨t.1, hSD t.2⟩ = Y t.1 ω := by
  have : Countable S := hS.to_subtype
  exact ae_all_iff.mpr fun t : S ↦ hY_tilde_ae ⟨t.1, hSD t.2⟩

end ContinuousModification

/-! ### Canonical path-space law on $C(\overline{D}, \mathbb{R})$ and dense observations -/

section PathLawAndDenseObservations

private lemma covariance_congr_ae {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsProbabilityMeasure P] {X₁ X₂ Y₁ Y₂ : Ω → ℝ} (hX₁ : MemLp X₁ 2 P) (hY₁ : MemLp Y₁ 2 P)
    (hX : X₁ =ᵐ[P] X₂) (hY : Y₁ =ᵐ[P] Y₂) :
    cov[X₁, Y₁; P] = cov[X₂, Y₂; P] := by
  rw [covariance_eq_sub hX₁ hY₁, covariance_eq_sub (hX₁.ae_eq hX) (hY₁.ae_eq hY),
    integral_congr_ae (hX.mul hY), integral_congr_ae hX, integral_congr_ae hY]

/-- Canonical measurable continuous modification on `closure D` of the canonical Matérn field on
`EuclideanSpace ℝ (Fin 4) → ℝ`. -/
noncomputable def canonicalContinuousMod (D : Set (EuclideanSpace ℝ (Fin 4)))
    (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    (EuclideanSpace ℝ (Fin 4) → ℝ) → C(closure D, ℝ) :=
  Classical.choose
    (exists_continuous_modification_closure
      (isCenteredStationaryMaternField_eval σ α ν hα hν) hσ hα hν D)

/-- Measurability of `canonicalContinuousMod`. -/
theorem canonicalContinuousMod_measurable (D : Set (EuclideanSpace ℝ (Fin 4)))
    (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    Measurable (canonicalContinuousMod D σ α ν hσ hα hν) :=
  (Classical.choose_spec
    (exists_continuous_modification_closure
      (isCenteredStationaryMaternField_eval σ α ν hα hν) hσ hα hν D)).1

/-- Pointwise `canonicalMaternLaw`-a.e. agreement of `canonicalContinuousMod` with coordinate
evaluation on `closure D`. -/
theorem canonicalContinuousMod_ae_eq (D : Set (EuclideanSpace ℝ (Fin 4)))
    (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) (x : closure D) :
    (fun ω ↦ canonicalContinuousMod D σ α ν hσ hα hν ω x) =ᵐ[canonicalMaternLaw σ α ν hα hν]
      fun ω ↦ ω x.1 :=
  (Classical.choose_spec
    (exists_continuous_modification_closure
      (isCenteredStationaryMaternField_eval σ α ν hα hν) hσ hα hν D)).2 x

/-- **Canonical Matérn Path-Space Law** on $C(\overline{D}, \mathbb{R})$ for a bounded subset
$D \subset \mathbb{R}^4$: the pushforward of `canonicalMaternLaw σ α ν hα hν` under its canonical
continuous modification on `closure D`. -/
noncomputable def maternPathLaw (D : Set (EuclideanSpace ℝ (Fin 4)))
    (_hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    Measure C(closure D, ℝ) :=
  (canonicalMaternLaw σ α ν hα hν).map (canonicalContinuousMod D σ α ν hσ hα hν)

/-- Definitional formula for `maternPathLaw`. -/
theorem maternPathLaw_def (D : Set (EuclideanSpace ℝ (Fin 4)))
    (hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    maternPathLaw D hD σ α ν hσ hα hν =
      (canonicalMaternLaw σ α ν hα hν).map (canonicalContinuousMod D σ α ν hσ hα hν) := by rfl

/-- `maternPathLaw D hD σ α ν hσ hα hν` is a probability measure on $C(\overline{D}, \mathbb{R})$.
-/
instance instIsProbabilityMeasureMaternPathLaw (D : Set (EuclideanSpace ℝ (Fin 4)))
    (hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    IsProbabilityMeasure (maternPathLaw D hD σ α ν hσ hα hν) :=
  ⟨by rw [maternPathLaw_def,
    Measure.map_apply (canonicalContinuousMod_measurable D σ α ν hσ hα hν) MeasurableSet.univ,
    Set.preimage_univ, measure_univ]⟩

private lemma map_eval_continuous_modification_eq
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    {D : Set (EuclideanSpace ℝ (Fin 4))}
    {Yt : Ω → C(closure D, ℝ)} (hYt_meas : Measurable Yt)
    (hYt_ae : ∀ x : closure D, (fun ω ↦ Yt ω x) =ᵐ[P] Y x.1) :
    ∃ hK : ProbabilityTheory.IsCovarianceKernel (fun x y : closure D ↦ maternCov σ α ν x.1 y.1),
      (P.map Yt).map (fun (f : C(closure D, ℝ)) (x : closure D) ↦ f x) =
        ProbabilityTheory.gaussianProcessLaw 0 (fun x y : closure D ↦ maternCov σ α ν x.1 y.1)
          hK := by
  have : IsProbabilityMeasure P := hY.isGaussianProcess.isProbabilityMeasure
  let eval : C(closure D, ℝ) → (closure D → ℝ) := fun f x ↦ f x
  have heval_meas : Measurable eval :=
    measurable_pi_iff.mpr fun x ↦ ContinuousMap.measurable_eval x
  rw [Measure.map_map heval_meas hYt_meas]
  let Z : closure D → Ω → ℝ := fun x ω ↦ Yt ω x
  have hZ_meas : ∀ x : closure D, Measurable (Z x) := fun x ↦
    (ContinuousMap.measurable_eval x).comp hYt_meas
  have hZ_gp : ProbabilityTheory.IsGaussianProcess Z P :=
    (hY.isGaussianProcess.comp_right Subtype.val).congr fun x ↦ (hYt_ae x).symm
  have hZ_mem (x : closure D) : MemLp (Z x) 2 P :=
    (hZ_gp.hasGaussianLaw_eval x).memLp_two
  have hZ_mean : ∀ x : closure D, ∫ ω, Z x ω ∂P = 0 := fun x ↦ by
    rw [integral_congr_ae (hYt_ae x), hY.mean_zero x.1]
  have hZ_cov : ∀ x y : closure D, cov[Z x, Z y; P] = maternCov σ α ν x.1 y.1 := fun x y ↦ by
    rw [covariance_congr_ae (hZ_mem x) (hZ_mem y) (hYt_ae x) (hYt_ae y),
      hY.covariance_eq x.1 y.1]
  exact ProbabilityTheory.map_eq_gaussianProcessLaw_of_isGaussianProcess
    hZ_meas hZ_gp hZ_mean hZ_cov

/-- **Uniqueness of the Matérn Path-Space Law on $C(\overline{D}, \mathbb{R})$**: for any
centered stationary Matérn field `Y` on `(Ω, P)` with parameters `(σ, α, ν)` and any measurable
continuous modification `Y_tilde : Ω → C(closure D, ℝ)`, the pushforward law `P.map Y_tilde` equals
`maternPathLaw D hD σ α ν hσ hα hν`. -/
theorem map_continuous_modification_eq_maternPathLaw
    {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : Bornology.IsBounded D)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    {Y_tilde : Ω → C(closure D, ℝ)} (hY_tilde_meas : Measurable Y_tilde)
    (hY_tilde_ae : ∀ x : closure D, (fun ω ↦ Y_tilde ω x) =ᵐ[P] Y x.1) :
    P.map Y_tilde = maternPathLaw D hD σ α ν hσ hα hν := by
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.isCompact_closure
  let eval : C(closure D, ℝ) → (closure D → ℝ) := fun f x ↦ f x
  have heval_meas : Measurable eval :=
    measurable_pi_iff.mpr fun x ↦ ContinuousMap.measurable_eval x
  have hborel_eq : (inferInstance : MeasurableSpace C(closure D, ℝ)) =
      MeasurableSpace.comap eval MeasurableSpace.pi := by
    have h1 := ContinuousMap.borel_eq_comap_eval_compactSpace
      (K := closure D) (Y := ℝ) (dense_univ : Dense (univ : Set (closure D)))
    have h2 :
        MeasurableSpace.comap
          (fun (f : C(closure D, ℝ)) (x : (univ : Set (closure D))) ↦ f x)
          MeasurableSpace.pi =
        MeasurableSpace.comap eval MeasurableSpace.pi := by
      dsimp only [MeasurableSpace.pi]
      rw [MeasurableSpace.comap_iSup, MeasurableSpace.comap_iSup, iSup_subtype]
      simp only [mem_univ, iSup_pos]
      refine iSup_congr fun x ↦ ?_
      rw [MeasurableSpace.comap_comp, MeasurableSpace.comap_comp]
      rfl
    change borel C(closure D, ℝ) = _
    exact h1.trans h2
  obtain ⟨hK₁, hpush₁⟩ :=
    map_eval_continuous_modification_eq hY hY_tilde_meas hY_tilde_ae
  obtain ⟨hK₂, hpush₂⟩ :=
    map_eval_continuous_modification_eq (isCenteredStationaryMaternField_eval σ α ν hα hν)
      (canonicalContinuousMod_measurable D σ α ν hσ hα hν)
      (canonicalContinuousMod_ae_eq D σ α ν hσ hα hν)
  have hpush_eq : (P.map Y_tilde).map eval = (maternPathLaw D hD σ α ν hσ hα hν).map eval :=
    hpush₁.trans (by rw [Subsingleton.elim hK₁ hK₂]; exact hpush₂.symm)
  ext A hA
  change @MeasurableSet C(closure D, ℝ) inferInstance A at hA
  rw [hborel_eq, MeasurableSpace.measurableSet_comap] at hA
  rcases hA with ⟨B, hB, rfl⟩
  rw [← Measure.map_apply heval_meas hB, ← Measure.map_apply heval_meas hB, hpush_eq]

/-- Under `maternPathLaw D hD σ α ν hσ hα hν`, the evaluation process
`(x, f) ↦ f x` on `closure D × C(closure D, ℝ)` is a Gaussian process. -/
theorem isGaussianProcess_eval_maternPathLaw (D : Set (EuclideanSpace ℝ (Fin 4)))
    (hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν) :
    ProbabilityTheory.IsGaussianProcess
      (fun (x : closure D) (f : C(closure D, ℝ)) ↦ f x)
      (maternPathLaw D hD σ α ν hσ hα hν) where
  hasGaussianLaw I := by
    let P₀ := canonicalMaternLaw σ α ν hα hν
    let Yt := canonicalContinuousMod D σ α ν hσ hα hν
    have hYt_meas := canonicalContinuousMod_measurable D σ α ν hσ hα hν
    have hYt_ae := canonicalContinuousMod_ae_eq D σ α ν hσ hα hν
    have hY₀ := isCenteredStationaryMaternField_eval σ α ν hα hν
    have hZ_gp : ProbabilityTheory.IsGaussianProcess (fun (x : closure D) ω ↦ Yt ω x) P₀ :=
      (hY₀.isGaussianProcess.comp_right Subtype.val).congr fun x ↦ (hYt_ae x).symm
    let r : C(closure D, ℝ) → (I → ℝ) := fun f x ↦ f x.1
    have hr_meas : Measurable r :=
      measurable_pi_iff.mpr fun x ↦ ContinuousMap.measurable_eval x.1
    refine ⟨hr_meas.aemeasurable, ?_⟩
    change IsGaussian ((P₀.map Yt).map r)
    rw [Measure.map_map hr_meas hYt_meas]
    exact (hZ_gp.hasGaussianLaw I).isGaussian_map

/-- Under `maternPathLaw D hD σ α ν hσ hα hν`, the evaluation `f ↦ f x` has mean zero for every
`x : closure D`. -/
@[simp]
theorem integral_eval_maternPathLaw (D : Set (EuclideanSpace ℝ (Fin 4)))
    (hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (x : closure D) :
    ∫ f, f x ∂(maternPathLaw D hD σ α ν hσ hα hν) = 0 := by
  rw [maternPathLaw_def,
    integral_map (canonicalContinuousMod_measurable D σ α ν hσ hα hν).aemeasurable
      (ContinuousMap.measurable_eval x).aestronglyMeasurable,
    integral_congr_ae (canonicalContinuousMod_ae_eq D σ α ν hσ hα hν x)]
  exact (isCenteredStationaryMaternField_eval σ α ν hα hν).mean_zero x.1

/-- Under `maternPathLaw D hD σ α ν hσ hα hν`, the evaluation covariance
`cov[fun f ↦ f x, fun f ↦ f y; maternPathLaw]` equals `maternCov σ α ν x.1 y.1`. -/
@[simp]
theorem covariance_eval_maternPathLaw (D : Set (EuclideanSpace ℝ (Fin 4)))
    (hD : Bornology.IsBounded D) (σ α ν : ℝ) (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    (x y : closure D) :
    cov[fun f ↦ f x, fun f ↦ f y; maternPathLaw D hD σ α ν hσ hα hν] =
      maternCov σ α ν x.1 y.1 := by
  have hm := canonicalContinuousMod_measurable D σ α ν hσ hα hν
  have hY₀ := isCenteredStationaryMaternField_eval σ α ν hα hν
  have hmem (u : closure D) :
      MemLp (fun ω ↦ canonicalContinuousMod D σ α ν hσ hα hν ω u) 2
        (canonicalMaternLaw σ α ν hα hν) :=
    (hY₀.isGaussianProcess.hasGaussianLaw_eval u.1).memLp_two.ae_eq
      (canonicalContinuousMod_ae_eq D σ α ν hσ hα hν u).symm
  rw [maternPathLaw_def,
    covariance_map (ContinuousMap.measurable_eval x).aestronglyMeasurable
      (ContinuousMap.measurable_eval y).aestronglyMeasurable hm.aemeasurable]
  change cov[fun ω ↦ canonicalContinuousMod D σ α ν hσ hα hν ω x,
      fun ω ↦ canonicalContinuousMod D σ α ν hσ hα hν ω y;
      canonicalMaternLaw σ α ν hα hν] = maternCov σ α ν x.1 y.1
  rw [covariance_congr_ae (hmem x) (hmem y)
      (canonicalContinuousMod_ae_eq D σ α ν hσ hα hν x)
      (canonicalContinuousMod_ae_eq D σ α ν hσ hα hν y)]
  exact hY₀.covariance_eq x.1 y.1

/-- **Borel $\sigma$-Algebra Generation on $C(K, \mathbb{R})$ by Dense Evaluations**: for any
compact metric space `K` and dense subset `S : Set K`, the Borel $\sigma$-algebra on `C(K, ℝ)`
coincides with the pullback of `MeasurableSpace.pi` along point evaluations on `S`. -/
theorem borel_continuousMap_closure_eq_comap_dense {K : Type*} [MetricSpace K] [CompactSpace K]
    {S : Set K} (hS : Dense S) :
    borel C(K, ℝ) =
      MeasurableSpace.comap (fun (f : C(K, ℝ)) (x : S) ↦ f x) MeasurableSpace.pi :=
  ContinuousMap.borel_eq_comap_eval_compactSpace hS

/-- **Observation Law on a Subset $S \subset \mathbb{R}^4$**: the law of the coordinate process
`{Y(t) : t ∈ S}` on `S → ℝ`. -/
noncomputable def maternObsLaw {Ω : Type*} [MeasurableSpace Ω]
    (Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ) (P : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin 4))) : Measure (S → ℝ) :=
  P.map (fun ω (t : S) ↦ Y t.1 ω)

/-- Definitional formula for `maternObsLaw`. -/
theorem maternObsLaw_def {Ω : Type*} [MeasurableSpace Ω]
    (Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ) (P : Measure Ω)
    (S : Set (EuclideanSpace ℝ (Fin 4))) :
    maternObsLaw Y P S = P.map (fun ω (t : S) ↦ Y t.1 ω) := by rfl

/-- **Pushforward Characterization of Countable Observation Laws**: for a countable subset `S ⊆ D`,
the coordinate-process law `maternObsLaw Y P S` equals the pushforward of `maternPathLaw` under the
restriction map `f ↦ (f(t))_{t ∈ S}`. -/
theorem maternObsLaw_eq_map_maternPathLaw {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    {Y : EuclideanSpace ℝ (Fin 4) → Ω → ℝ} {σ α ν : ℝ}
    (hY : IsCenteredStationaryMaternField Y P σ α ν)
    {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : Bornology.IsBounded D)
    (hσ : 0 < σ) (hα : 0 < α) (hν : 0 < ν)
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hSD : S ⊆ D) (hS_count : S.Countable) :
    maternObsLaw Y P S =
      (maternPathLaw D hD σ α ν hσ hα hν).map
        (fun f (t : S) ↦ f ⟨t.1, subset_closure (hSD t.2)⟩) := by
  obtain ⟨Y_tilde, hY_tilde_meas, hY_tilde_ae⟩ :=
    exists_continuous_modification_closure hY hσ hα hν D
  have hpath :=
    map_continuous_modification_eq_maternPathLaw hY hD hσ hα hν hY_tilde_meas hY_tilde_ae
  let E_S : C(closure D, ℝ) → (S → ℝ) := fun f (t : S) ↦ f ⟨t.1, subset_closure (hSD t.2)⟩
  have hE_meas : Measurable E_S :=
    measurable_pi_iff.mpr fun t ↦
      ContinuousMap.measurable_eval (X := closure D) (Y := ℝ) ⟨t.1, subset_closure (hSD t.2)⟩
  have hae_S : (E_S ∘ Y_tilde) =ᵐ[P] (fun ω (t : S) ↦ Y t.1 ω) := by
    filter_upwards [ae_forall_mem_of_continuous_modification hS_count
      (hSD.trans subset_closure) hY_tilde_ae] with ω hω
    ext t
    exact hω t
  rw [← hpath, Measure.map_map hE_meas hY_tilde_meas, Measure.map_congr hae_S, maternObsLaw_def]

/-- **Singularity Transfer from Path Space to Countable Dense Observations**: if `S ⊆ D` is
countable and dense in `D` (`D ⊆ closure S`), and two Matérn path laws on
$C(\overline{D}, \mathbb{R})$ are mutually singular, then the induced coordinate-process laws on
`S → ℝ` are mutually singular. -/
theorem mutuallySingular_maternObsLaw_of_pathLaw
    {Ω₁ Ω₂ : Type*} {mΩ₁ : MeasurableSpace Ω₁} {mΩ₂ : MeasurableSpace Ω₂}
    {P₁ : Measure Ω₁} {P₂ : Measure Ω₂}
    {Y₁ : EuclideanSpace ℝ (Fin 4) → Ω₁ → ℝ}
    {Y₂ : EuclideanSpace ℝ (Fin 4) → Ω₂ → ℝ}
    {σ₁ α₁ σ₂ α₂ ν : ℝ}
    (hY₁ : IsCenteredStationaryMaternField Y₁ P₁ σ₁ α₁ ν)
    (hY₂ : IsCenteredStationaryMaternField Y₂ P₂ σ₂ α₂ ν)
    {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : Bornology.IsBounded D)
    (hσ₁ : 0 < σ₁) (hα₁ : 0 < α₁) (hσ₂ : 0 < σ₂) (hα₂ : 0 < α₂) (hν : 0 < ν)
    {S : Set (EuclideanSpace ℝ (Fin 4))} (hSD : S ⊆ D)
    (hS_count : S.Countable) (hDS : D ⊆ closure S)
    (hperp : Measure.MutuallySingular
      (maternPathLaw D hD σ₁ α₁ ν hσ₁ hα₁ hν)
      (maternPathLaw D hD σ₂ α₂ ν hσ₂ hα₂ hν)) :
    Measure.MutuallySingular (maternObsLaw Y₁ P₁ S) (maternObsLaw Y₂ P₂ S) := by
  have : CompactSpace (closure D) := isCompact_iff_compactSpace.mp hD.isCompact_closure
  let S_cl : Set (closure D) := Subtype.val ⁻¹' S
  have hS_cl_dense : Dense S_cl := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨x, hxU⟩
    obtain ⟨V, hV, rfl⟩ := isOpen_induced_iff.mp hU
    have hxS : x.1 ∈ closure S := closure_minimal hDS isClosed_closure x.2
    obtain ⟨y, hyV, hyS⟩ := mem_closure_iff.mp hxS V hV hxU
    exact ⟨⟨y, subset_closure (hSD hyS)⟩, hyV, hyS⟩
  rcases hperp with ⟨A, hA_meas, hA₁, hA₂⟩
  obtain ⟨B₀, hB₀_meas, hB₀_eq⟩ :=
    ContinuousMap.measurableSet_iff_exists_preimage_eval_compactSpace hS_cl_dense A |>.mp hA_meas
  let e : S ≃ S_cl :=
    { toFun := fun t ↦ ⟨⟨t.1, subset_closure (hSD t.2)⟩, t.2⟩
      invFun := fun x ↦ ⟨x.1.1, x.2⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  let φ : (S → ℝ) ≃ᵐ (S_cl → ℝ) := MeasurableEquiv.piCongrLeft (fun _ ↦ ℝ) e
  let E_S : C(closure D, ℝ) → (S → ℝ) := fun f (t : S) ↦ f ⟨t.1, subset_closure (hSD t.2)⟩
  have hE_meas : Measurable E_S :=
    measurable_pi_iff.mpr fun t ↦
      ContinuousMap.measurable_eval (X := closure D) (Y := ℝ) ⟨t.1, subset_closure (hSD t.2)⟩
  let B : Set (S → ℝ) := φ ⁻¹' B₀
  have hB_meas : MeasurableSet B := φ.measurable hB₀_meas
  have hEB_eq : E_S ⁻¹' B = A := by
    rw [← hB₀_eq]
    ext f
    simp only [mem_preimage, B, φ, MeasurableEquiv.coe_piCongrLeft, E_S]
    constructor
    · intro hf
      convert hf using 1
      ext ⟨x, hx⟩
      rfl
    · intro hf
      convert hf using 1
      ext t
      rfl
  rw [maternObsLaw_eq_map_maternPathLaw hY₁ hD hσ₁ hα₁ hν hSD hS_count,
    maternObsLaw_eq_map_maternPathLaw hY₂ hD hσ₂ hα₂ hν hSD hS_count]
  refine ⟨B, hB_meas, ?_, ?_⟩
  · rw [Measure.map_apply hE_meas hB_meas, hEB_eq, hA₁]
  · rw [Measure.map_apply hE_meas hB_meas.compl, preimage_compl, hEB_eq, hA₂]

/-- The countable dense grid `D_∞ := ⋃ n ≥ 1, D ∩ n⁻¹ ℤ⁴` inside `D ⊆ ℝ⁴`, indexed by `n : ℕ`
with mesh `(n + 1)⁻¹`. -/
def dyadicGridInDomain (D : Set (EuclideanSpace ℝ (Fin 4))) :
    Set (EuclideanSpace ℝ (Fin 4)) :=
  ⋃ n : ℕ, D ∩ {x | ∀ i : Fin 4, ∃ z : ℤ, x i = ((n : ℝ) + 1)⁻¹ * (z : ℝ)}

/-- Definitional formula for `dyadicGridInDomain`. -/
theorem dyadicGridInDomain_def (D : Set (EuclideanSpace ℝ (Fin 4))) :
    dyadicGridInDomain D =
      ⋃ n : ℕ, D ∩ {x | ∀ i : Fin 4, ∃ z : ℤ, x i = ((n : ℝ) + 1)⁻¹ * (z : ℝ)} := by rfl

/-- Membership characterization of `dyadicGridInDomain`. -/
@[simp, grind =]
theorem mem_dyadicGridInDomain_iff {D : Set (EuclideanSpace ℝ (Fin 4))}
    {x : EuclideanSpace ℝ (Fin 4)} :
    x ∈ dyadicGridInDomain D ↔
      x ∈ D ∧ ∃ n : ℕ, ∀ i : Fin 4, ∃ z : ℤ, x i = ((n : ℝ) + 1)⁻¹ * (z : ℝ) := by
  simp only [dyadicGridInDomain_def, mem_iUnion, mem_inter_iff, mem_ofPred_eq]
  aesop

/-- The grid `dyadicGridInDomain D` is a subset of `D`. -/
theorem dyadicGridInDomain_subset (D : Set (EuclideanSpace ℝ (Fin 4))) :
    dyadicGridInDomain D ⊆ D :=
  iUnion_subset fun _ ↦ inter_subset_left

/-- The grid `dyadicGridInDomain D` is countable for any `D : Set (EuclideanSpace ℝ (Fin 4))`. -/
theorem countable_dyadicGridInDomain (D : Set (EuclideanSpace ℝ (Fin 4))) :
    (dyadicGridInDomain D).Countable := by
  refine countable_iUnion fun n ↦ ?_
  let gridPt : (Fin 4 → ℤ) → EuclideanSpace ℝ (Fin 4) :=
    fun z ↦ WithLp.toLp 2 fun i : Fin 4 ↦ ((n : ℝ) + 1)⁻¹ * (z i : ℝ)
  refine (countable_range gridPt).mono ?_
  rintro x ⟨_, hx⟩
  choose z hz using hx
  exact ⟨z, PiLp.ext (fun i ↦ (hz i).symm)⟩

/-- Density of `dyadicGridInDomain D` in `D` whenever `D ⊆ closure (interior D)` (in particular,
for any open domain `D ⊆ ℝ⁴`). -/
theorem dense_dyadicGridInDomain {D : Set (EuclideanSpace ℝ (Fin 4))}
    (hD : D ⊆ closure (interior D)) :
    D ⊆ closure (dyadicGridInDomain D) := by
  intro x hxD
  rw [Metric.mem_closure_iff]
  intro ε hε
  obtain ⟨y, hy_int, hxy⟩ := Metric.mem_closure_iff.mp (hD hxD) (ε / 2) (half_pos hε)
  obtain ⟨δ, hδ_pos, hball⟩ := Metric.mem_nhds_iff.mp (isOpen_interior.mem_nhds hy_int)
  set r : ℝ := min (ε / 2) δ
  have hr_pos : 0 < r := lt_min (half_pos hε) hδ_pos
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (by positivity : 0 < r / 2)
  rw [one_div] at hn
  have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  let z : Fin 4 → ℤ := fun i ↦ ⌊((n : ℝ) + 1) * y i⌋
  let p : EuclideanSpace ℝ (Fin 4) :=
    WithLp.toLp 2 fun i : Fin 4 ↦ ((n : ℝ) + 1)⁻¹ * (z i : ℝ)
  have hcoord (i : Fin 4) : |p i - y i| < ((n : ℝ) + 1)⁻¹ := by
    have hlo : (z i : ℝ) ≤ ((n : ℝ) + 1) * y i := Int.floor_le _
    have hhi : ((n : ℝ) + 1) * y i < (z i : ℝ) + 1 := Int.lt_floor_add_one _
    have hdiff : p i - y i = ((n : ℝ) + 1)⁻¹ * ((z i : ℝ) - ((n : ℝ) + 1) * y i) := by
      simp only [p]
      field_simp [hn_pos.ne']
    rw [hdiff, abs_mul, abs_of_pos (inv_pos.mpr hn_pos)]
    have habs : |(z i : ℝ) - ((n : ℝ) + 1) * y i| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
    simpa using mul_lt_mul_of_pos_left habs (inv_pos.mpr hn_pos)
  have hdist_py : dist p y < r := by
    rw [EuclideanSpace.dist_eq]
    have hsum : ∑ i : Fin 4, dist (p i) (y i) ^ 2 < 4 * (((n : ℝ) + 1)⁻¹) ^ 2 := by
      have hterm (i : Fin 4) : dist (p i) (y i) ^ 2 < (((n : ℝ) + 1)⁻¹) ^ 2 := by
        rw [Real.dist_eq]
        exact sq_lt_sq' (by linarith [abs_nonneg (p i - y i), hcoord i]) (hcoord i)
      calc ∑ i : Fin 4, dist (p i) (y i) ^ 2
          < ∑ _i : Fin 4, (((n : ℝ) + 1)⁻¹) ^ 2 :=
            Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ hterm i
        _ = 4 * (((n : ℝ) + 1)⁻¹) ^ 2 := by simp
    have hsqrt_lt : √(∑ i : Fin 4, dist (p i) (y i) ^ 2) < 2 * ((n : ℝ) + 1)⁻¹ := by
      calc √(∑ i : Fin 4, dist (p i) (y i) ^ 2)
          < √(4 * (((n : ℝ) + 1)⁻¹) ^ 2) := Real.sqrt_lt_sqrt (Finset.sum_nonneg fun i _ ↦
            sq_nonneg _) hsum
        _ = 2 * ((n : ℝ) + 1)⁻¹ := by
            rw [Real.sqrt_mul (by norm_num), Real.sqrt_sq (by positivity),
              show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    linarith
  have hp_mem : p ∈ dyadicGridInDomain D := by
    rw [mem_dyadicGridInDomain_iff]
    refine ⟨interior_subset (hball (Metric.mem_ball.mpr (hdist_py.trans_le (min_le_right _ _)))),
      n, fun i ↦ ⟨z i, rfl⟩⟩
  refine ⟨p, hp_mem, ?_⟩
  calc dist x p ≤ dist x y + dist y p := dist_triangle x y p
    _ = dist x y + dist p y := by rw [dist_comm y p]
    _ < ε / 2 + ε / 2 := add_lt_add hxy (hdist_py.trans_le (min_le_left _ _))
    _ = ε := add_halves ε

/-- Density of `dyadicGridInDomain D` in `D` for any open set `D : Set (EuclideanSpace ℝ (Fin 4))`.
-/
theorem dense_dyadicGridInDomain_of_isOpen {D : Set (EuclideanSpace ℝ (Fin 4))} (hD : IsOpen D) :
    D ⊆ closure (dyadicGridInDomain D) :=
  dense_dyadicGridInDomain (by rw [hD.interior_eq]; exact subset_closure)

end PathLawAndDenseObservations

end Papers.arxiv_2603_23959

end
