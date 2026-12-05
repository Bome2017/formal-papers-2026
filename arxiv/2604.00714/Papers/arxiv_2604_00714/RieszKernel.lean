module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniel Cao Labora, Marc Jornet,
   "Characterizations of fractional operators via integral transforms", arXiv:2604.00714,
   https://arxiv.org/abs/2604.00714. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Distribution.SchwartzSpace.Fourier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.MeasureTheory.Function.LocallyIntegrable
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import TauCeti.Analysis.Distribution.SchwartzSpace.Gaussian

import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.Distribution.SchwartzSpace.Deriv
import Mathlib.Analysis.SpecialFunctions.Gaussian.FourierTransform
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.SpecialFunctions.Beta.Basic
import TauCeti.MeasureTheory.Integral.NormRpow
import TauCeti.MeasureTheory.Integral.RpowLaplace

/-!
# Riesz Kernel, Distributional Fourier Transform, and Semigroup Identity

This module provides the analytic foundation for Section 6 of Daniel Cao Labora and Marc Jornet,
*Characterizations of fractional operators via integral transforms* (`arXiv:2604.00714v2`),
in Lean with standard axioms.

For dimension $n \ge 1$ and fractional order $\alpha \in (0, n)$, we define the Samko normalizing
constant `rieszConst n α`, the real-valued Riesz kernel `rieszKernel n α`, the real and complex
Riesz potentials `rieszPotential n α` and `rieszPotentialComplex n α` on
`EuclideanSpace ℝ (Fin n)`, and the angular Fourier transform `angularFourier` with phase
$e^{-i \langle y, x \rangle}$. We establish local integrability of radial powers $\|y\|^{-\beta}$
($\beta < n$) and of `rieszKernel n α`, prove that `rieszKernel n α` has distributional angular
Fourier symbol $x \mapsto \|x\|^{-\alpha}$ via Gaussian subordination and Fubini's theorem, and
prove the Riesz kernel and potential semigroup law $I^\alpha \circ I^\beta = I^{\alpha + \beta}$
for $\alpha, \beta, \alpha + \beta \in (0, n)$ via Tonelli's theorem and Euler's beta integral.

## Main declarations

* `Papers.arxiv_2604_00714.rieszConst`, `Papers.arxiv_2604_00714.rieszKernel`,
  `Papers.arxiv_2604_00714.rieszPotential`, `Papers.arxiv_2604_00714.rieszPotentialComplex`
* `Papers.arxiv_2604_00714.angularFourier`, `Papers.arxiv_2604_00714.angularFourierCLM`,
  `Papers.arxiv_2604_00714.surjective_angularFourier_schwartz`
* `Papers.arxiv_2604_00714.realGaussianSchwartz`,
  `Papers.arxiv_2604_00714.exists_schwartz_angularFourier_ne_zero`
* `Papers.arxiv_2604_00714.HasAngularFourier`,
  `Papers.arxiv_2604_00714.HasDistributionalAngularFourier`
* `Papers.arxiv_2604_00714.integrableOn_norm_rpow_ball`,
  `Papers.arxiv_2604_00714.locallyIntegrable_norm_rpow`,
  `Papers.arxiv_2604_00714.rieszKernel_hasDistributionalAngularFourier`
* `Papers.arxiv_2604_00714.integral_rieszKernel_mul_rieszKernel`,
  `Papers.arxiv_2604_00714.rieszPotential_comp_rieszPotential`

## Source correspondence

* `formato_plano_sin_color.tex`, Section 6 (lines 528–552):
  Riesz kernel and potential definitions, distributional Fourier transform of $K_\alpha$, and
  semigroup law $\mathcal{I}^\alpha \circ \mathcal{I}^\beta = \mathcal{I}^{\alpha + \beta}$.
-/

@[expose] public section

open Filter MeasureTheory Metric Set
open scoped ComplexOrder ENNReal FourierTransform RealInnerProductSpace SchwartzMap Topology

namespace Papers.arxiv_2604_00714

/-! ### 1. Riesz Constant, Riesz Kernel, Riesz Potential, and Angular Fourier Transform -/

/-- The Samko normalization constant
`γ_n(α) = 2^α π^(n/2) Γ(α/2) / Γ((n - α)/2)` for the Riesz potential on `ℝ^n`. -/
noncomputable def rieszConst (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) /
    Real.Gamma (((n : ℝ) - α) / 2)

/-- Definitional unfolding of `rieszConst`. -/
theorem rieszConst_def (n : ℕ) (α : ℝ) :
    rieszConst n α =
      (2 : ℝ) ^ α * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) /
        Real.Gamma (((n : ℝ) - α) / 2) := rfl

/-- For `0 < α < n`, `rieszConst n α` is strictly positive. -/
theorem rieszConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) : 0 < rieszConst n α := by
  rw [rieszConst_def]
  have h1 : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  have h2 : 0 < Real.Gamma (((n : ℝ) - α) / 2) :=
    Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))
  positivity

/-- For `0 < α < n`, `rieszConst n α` is nonzero. -/
theorem rieszConst_ne_zero {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    rieszConst n α ≠ 0 :=
  (rieszConst_pos hα hαn).ne'

/-- The real-valued Riesz kernel `K_α(y) = ‖y‖ ^ (α - n) / γ_n(α)` on
`EuclideanSpace ℝ (Fin n)`. -/
noncomputable def rieszKernel (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α

/-- Definitional unfolding of `rieszKernel`. -/
theorem rieszKernel_def (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α y = ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α := rfl

/-- Pointwise evaluation of `rieszKernel`. -/
@[simp, grind =]
theorem rieszKernel_apply (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α y = ‖y‖ ^ (α - (n : ℝ)) / rieszConst n α := rfl

/-- For `0 < α < n`, `rieszKernel n α` is everywhere nonnegative. -/
theorem rieszKernel_nonneg {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ rieszKernel n α y :=
  div_nonneg (Real.rpow_nonneg (norm_nonneg y) _) (rieszConst_pos hα hαn).le

/-- For `0 < α < n` and `y ≠ 0`, `rieszKernel n α y` is strictly positive. -/
theorem rieszKernel_pos {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) : 0 < rieszKernel n α y :=
  div_pos (Real.rpow_pos_of_pos (norm_pos_iff.mpr hy) _) (rieszConst_pos hα hαn)

/-- At `y = 0` with `α < n`, `rieszKernel n α 0 = 0`. -/
theorem rieszKernel_zero {n : ℕ} {α : ℝ} (hαn : α < n) : rieszKernel n α 0 = 0 := by
  simp [rieszKernel_apply, Real.zero_rpow (sub_ne_zero.mpr hαn.ne)]

/-- The Riesz kernel is even. -/
theorem rieszKernel_neg (n : ℕ) (α : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    rieszKernel n α (-y) = rieszKernel n α y := by
  simp [rieszKernel_apply]

/-- The Riesz kernel is Borel measurable. -/
@[fun_prop]
theorem measurable_rieszKernel (n : ℕ) (α : ℝ) : Measurable (rieszKernel n α) := by
  unfold rieszKernel; fun_prop

/-- The real-valued Riesz potential `I^α f x = ∫ y, rieszKernel n α (x - y) * f y`. -/
noncomputable def rieszPotential (n : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y

/-- Definitional unfolding of `rieszPotential`. -/
theorem rieszPotential_def (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y := rfl

/-- Pointwise evaluation of `rieszPotential`. -/
@[simp, grind =]
theorem rieszPotential_apply (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotential n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), rieszKernel n α (x - y) * f y := rfl

/-- The complex-valued Riesz potential `I^α f x = ∫ y, (rieszKernel n α (x - y) : ℂ) * f y`. -/
noncomputable def rieszPotentialComplex (n : ℕ) (α : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y

/-- Definitional unfolding of `rieszPotentialComplex`. -/
theorem rieszPotentialComplex_def (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialComplex n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y := rfl

/-- Pointwise evaluation of `rieszPotentialComplex`. -/
@[simp, grind =]
theorem rieszPotentialComplex_apply (n : ℕ) (α : ℝ) (f : EuclideanSpace ℝ (Fin n) → ℂ)
    (x : EuclideanSpace ℝ (Fin n)) :
    rieszPotentialComplex n α f x =
      ∫ y : EuclideanSpace ℝ (Fin n), (rieszKernel n α (x - y) : ℂ) * f y := rfl

/-- The angular-frequency Fourier transform `φ ↦ 𝓕 φ ((2π)⁻¹ • x)`, matching the integral
`∫ y, exp (-i ⟪y, x⟫) * φ y`. -/
noncomputable def angularFourier {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) : ℂ :=
  FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x)

/-- Definitional unfolding of `angularFourier`. -/
theorem angularFourier_def {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x = FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x) := rfl

/-- Pointwise evaluation of `angularFourier`. -/
@[simp, grind =]
theorem angularFourier_apply {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x = FourierTransform.fourier f ((2 * Real.pi)⁻¹ • x) := rfl

/-- Integral representation of `angularFourier`. -/
theorem angularFourier_eq_integral {n : ℕ}
    (f : EuclideanSpace ℝ (Fin n) → ℂ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier f x =
      ∫ y : EuclideanSpace ℝ (Fin n), Complex.exp (-Complex.I * ⟪y, x⟫) * f y := by
  rw [angularFourier_apply, Real.fourier_eq']
  refine integral_congr_ae (.of_forall fun y ↦ ?_)
  dsimp only
  rw [real_inner_smul_right, smul_eq_mul]
  have hpi : (2 * Real.pi) ≠ 0 := mul_ne_zero two_ne_zero Real.pi_ne_zero
  congr 2; push_cast; field_simp

/-- The angular-frequency Fourier transform as a continuous `ℂ`-linear map on Schwartz space. -/
noncomputable def angularFourierCLM (n : ℕ) :
    𝓢(EuclideanSpace ℝ (Fin n), ℂ) →L[ℂ] 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  (SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
    { toFun := fun x ↦ (2 * Real.pi)⁻¹ • x
      invFun := fun x ↦ (2 * Real.pi) • x
      left_inv := fun x ↦ by
        dsimp; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      right_inv := fun x ↦ by
        dsimp; rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
      map_add' := fun _ _ ↦ smul_add _ _ _
      map_smul' := fun _ _ ↦ smul_comm _ _ _
      continuous_toFun := continuous_const_smul _
      continuous_invFun := continuous_const_smul _ }) ∘L
    (FourierTransform.fourierCLM ℂ 𝓢(EuclideanSpace ℝ (Fin n), ℂ))

/-- Pointwise evaluation of `angularFourierCLM`. -/
@[simp, grind =]
theorem angularFourierCLM_apply {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourierCLM n φ x = angularFourier φ x := by
  simp [angularFourierCLM, angularFourier_apply, SchwartzMap.fourier_coe]

/-- `angularFourier` is integrable for every Schwartz function. -/
theorem integrable_angularFourier {n : ℕ} (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ)) :
    Integrable (fun x ↦ angularFourier φ x) volume := by
  have h : (fun x ↦ angularFourier φ x) = ⇑(angularFourierCLM n φ) :=
    funext fun x ↦ (angularFourierCLM_apply φ x).symm
  rw [h]; exact (angularFourierCLM n φ).integrable

/-- `angularFourierCLM n` maps `𝓢(EuclideanSpace ℝ (Fin n), ℂ)` surjectively onto itself. -/
theorem surjective_angularFourier_schwartz (n : ℕ) :
    Function.Surjective (angularFourierCLM n) := by
  intro ψ
  let ψs : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.compCLMOfContinuousLinearEquiv ℂ
      { toFun := fun x ↦ (2 * Real.pi) • x
        invFun := fun x ↦ (2 * Real.pi)⁻¹ • x
        left_inv := fun x ↦ by
          dsimp; rw [smul_smul, inv_mul_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
        right_inv := fun x ↦ by
          dsimp; rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]
        map_add' := fun _ _ ↦ smul_add _ _ _
        map_smul' := fun _ _ ↦ smul_comm _ _ _
        continuous_toFun := continuous_const_smul _
        continuous_invFun := continuous_const_smul _ } ψ
  refine ⟨𝓕⁻ ψs, ?_⟩
  ext x
  rw [angularFourierCLM_apply, angularFourier_apply, ← SchwartzMap.fourier_coe,
    FourierInvPair.fourier_fourierInv_eq]
  change ψ ((2 * Real.pi) • ((2 * Real.pi)⁻¹ • x)) = ψ x
  rw [smul_smul, mul_inv_cancel₀ (mul_ne_zero two_ne_zero Real.pi_ne_zero), one_smul]

/-- Self-adjointness of `angularFourier` for integrable functions. -/
theorem angularFourier_selfAdjoint {n : ℕ} {g φ : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : Integrable g volume) (hφ : Integrable φ volume) :
    ∫ y, g y * angularFourier φ y = ∫ x, angularFourier g x * φ x := by
  simp_rw [angularFourier_eq_integral]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      g p.1 * (Complex.exp (-Complex.I * ⟪p.2, p.1⟫) * φ p.2)) (volume.prod volume) := by
    refine (hg.norm.mul_prod hφ.norm).mono ?_ (.of_forall fun p ↦ ?_)
    · exact hg.1.comp_fst.mul ((Continuous.aestronglyMeasurable (by fun_prop)).mul hφ.1.comp_snd)
    · have hexp : ‖Complex.exp (-Complex.I * ⟪p.2, p.1⟫)‖ = 1 := by
        rw [show (-Complex.I * ⟪p.2, p.1⟫) = ((-⟪p.2, p.1⟫ : ℝ) : ℂ) * Complex.I by
          push_cast; ring, Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp, one_mul,
        Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))]
  calc ∫ y, g y * ∫ x, Complex.exp (-Complex.I * ⟪x, y⟫) * φ x
      = ∫ y, ∫ x, g y * (Complex.exp (-Complex.I * ⟪x, y⟫) * φ x) := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; rw [← integral_const_mul]
    _ = ∫ x, ∫ y, g y * (Complex.exp (-Complex.I * ⟪x, y⟫) * φ x) :=
        integral_integral_swap hint
    _ = ∫ x, (∫ y, Complex.exp (-Complex.I * ⟪y, x⟫) * g y) * φ x := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [← integral_mul_const]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [real_inner_comm x y]; ring

/-- The real Gaussian Schwartz function `y ↦ Real.exp (-π ‖y‖^2)` on `EuclideanSpace ℝ (Fin n)`. -/
noncomputable def realGaussianSchwartz (n : ℕ) : 𝓢(EuclideanSpace ℝ (Fin n), ℝ) :=
  (SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := (Real.pi : ℂ))
    (by simpa using Real.pi_pos)).postcompCLM Complex.reCLM

/-- Pointwise evaluation of `realGaussianSchwartz`. -/
@[simp, grind =]
theorem realGaussianSchwartz_apply (n : ℕ) (y : EuclideanSpace ℝ (Fin n)) :
    realGaussianSchwartz n y = Real.exp (-Real.pi * ‖y‖ ^ 2) := by
  simp only [realGaussianSchwartz, SchwartzMap.postcompCLM_apply, SchwartzMap.gaussian_apply,
    Complex.reCLM_apply]
  rw [show -(Real.pi : ℂ) * (‖y‖ : ℂ) ^ 2 = ((-Real.pi * ‖y‖ ^ 2 : ℝ) : ℂ) by push_cast; ring,
    ← Complex.ofReal_exp, Complex.ofReal_re]

/-- The angular Fourier transform of the complexified `realGaussianSchwartz n` is
`x ↦ exp (-‖x‖^2 / (4π))`. -/
theorem angularFourier_realGaussianSchwartz (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun y ↦ (realGaussianSchwartz n y : ℂ)) x =
      Complex.exp (-(‖x‖ ^ 2 / (4 * Real.pi) : ℝ)) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (realGaussianSchwartz n y : ℂ)) =
      fun y ↦ Complex.exp (-(Real.pi : ℂ) * ‖y‖ ^ 2) := by
    ext y; rw [realGaussianSchwartz_apply, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [angularFourier_apply, heq, fourier_gaussian_innerProductSpace (by simpa using Real.pi_pos)]
  have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
  rw [div_self hpi, Complex.one_cpow, one_mul]
  congr 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity)]
  have hpiR : Real.pi ≠ 0 := Real.pi_ne_zero
  push_cast; field_simp; ring

/-- For every `x`, `angularFourier (fun y ↦ (realGaussianSchwartz n y : ℂ)) x ≠ 0`. -/
theorem angularFourier_realGaussianSchwartz_ne_zero (n : ℕ) (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun y ↦ (realGaussianSchwartz n y : ℂ)) x ≠ 0 := by
  rw [angularFourier_realGaussianSchwartz]; exact Complex.exp_ne_zero _

/-- Existence of a real Schwartz function whose complexification has everywhere nonvanishing
`angularFourier`. -/
theorem exists_schwartz_angularFourier_ne_zero (n : ℕ) :
    ∃ g : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      ∀ x : EuclideanSpace ℝ (Fin n), angularFourier (fun y ↦ (g y : ℂ)) x ≠ 0 :=
  ⟨realGaussianSchwartz n, angularFourier_realGaussianSchwartz_ne_zero n⟩

/-! ### 2. Distributional Angular Fourier Transform and Integrability of Radial Powers -/

/-- A function `g : EuclideanSpace ℝ (Fin n) → ℂ` has distributional angular Fourier transform
`g_hat` if for every Schwartz test function `φ`, `g * angularFourier φ` and `g_hat * φ` are
integrable and `∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x`. -/
def HasAngularFourier {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) : Prop :=
  ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
    Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
      Integrable (fun x ↦ g_hat x * φ x) volume ∧
      ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x

/-- Definitional unfolding of `HasAngularFourier`. -/
theorem hasAngularFourier_def {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasAngularFourier g g_hat ↔
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
          Integrable (fun x ↦ g_hat x * φ x) volume ∧
          ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x := Iff.rfl

/-- Equivalence characterization of `HasAngularFourier`. -/
theorem hasAngularFourier_iff {n : ℕ} (g g_hat : EuclideanSpace ℝ (Fin n) → ℂ) :
    HasAngularFourier g g_hat ↔
      ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
        Integrable (fun z ↦ g z * angularFourier φ z) volume ∧
          Integrable (fun x ↦ g_hat x * φ x) volume ∧
          ∫ z, g z * angularFourier φ z = ∫ x, g_hat x * φ x := Iff.rfl

private noncomputable def bumpSchwartz {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) (R : ℝ)
    (hR : 0 < R) : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
  let b : ContDiffBump c := ⟨R, R + 1, hR, lt_add_one R⟩
  (b.hasCompactSupport.comp_left Complex.ofReal_zero).toSchwartzMap
    (Complex.ofRealCLM.contDiff.comp b.contDiff)

private theorem bumpSchwartz_apply_eq_one {n : ℕ} (c : EuclideanSpace ℝ (Fin n)) {R : ℝ}
    (hR : 0 < R) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ Metric.closedBall c R) :
    bumpSchwartz c R hR x = 1 := by
  let b : ContDiffBump c := ⟨R, R + 1, hR, lt_add_one R⟩
  change (b x : ℂ) = 1
  rw [b.one_of_mem_closedBall hx, Complex.ofReal_one]

/-- A function whose product with every Schwartz test function is integrable is locally
integrable. -/
theorem locallyIntegrable_of_forall_schwartz_mul {n : ℕ}
    {g : EuclideanSpace ℝ (Fin n) → ℂ}
    (hg : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ g x * ψ x) volume) :
    LocallyIntegrable g volume := by
  rw [locallyIntegrable_iff]
  intro K hK
  obtain ⟨R, hRpos, hKR⟩ := hK.isBounded.subset_closedBall_lt (0 : ℝ) (0 : EuclideanSpace ℝ (Fin n))
  refine ((hg (bumpSchwartz 0 R hRpos)).integrableOn (s := K)).congr_fun (fun x hx ↦ ?_)
    hK.measurableSet
  dsimp only
  rw [bumpSchwartz_apply_eq_one 0 hRpos (hKR hx), mul_one]

/-- Two real functions whose pairings against all complex Schwartz functions agree and are
integrable are almost everywhere equal. -/
theorem ae_eq_of_forall_schwartz_mul_real_eq {n : ℕ}
    {g₁ g₂ : EuclideanSpace ℝ (Fin n) → ℝ}
    (h₁ : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ (g₁ x : ℂ) * ψ x) volume)
    (h₂ : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ), Integrable (fun x ↦ (g₂ x : ℂ) * ψ x) volume)
    (heq : ∀ ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      ∫ x, (g₁ x : ℂ) * ψ x = ∫ x, (g₂ x : ℂ) * ψ x) :
    g₁ =ᵐ[volume] g₂ := by
  have hl₁ : LocallyIntegrable g₁ volume := by
    have hC := locallyIntegrable_of_forall_schwartz_mul h₁
    rw [locallyIntegrable_iff] at hC ⊢
    exact fun K hK ↦ (hC K hK).re
  have hl₂ : LocallyIntegrable g₂ volume := by
    have hC := locallyIntegrable_of_forall_schwartz_mul h₂
    rw [locallyIntegrable_iff] at hC ⊢
    exact fun K hK ↦ (hC K hK).re
  refine ae_eq_of_integral_contDiff_smul_eq hl₁ hl₂ fun b hb hbc ↦ ?_
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hbc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hb)
  have h1 := congrArg Complex.re (heq ψ)
  have hre : ∀ g : EuclideanSpace ℝ (Fin n) → ℝ,
      (∫ x, (g x : ℂ) * ψ x).re = ∫ x, b x • g x := fun g ↦ by
    have heq' : (fun x ↦ (g x : ℂ) * ψ x) = fun x ↦ ((b x • g x : ℝ) : ℂ) := by
      ext x; change (g x : ℂ) * (b x : ℂ) = ((b x * g x : ℝ) : ℂ); push_cast; ring
    rw [heq', integral_complex_ofReal, Complex.ofReal_re]
  rwa [hre g₁, hre g₂] at h1

/-- Uniqueness of the distributional angular Fourier transform up to a.e. equality. -/
theorem HasAngularFourier.ae_eq_right {n : ℕ} {g g_hat₁ g_hat₂ : EuclideanSpace ℝ (Fin n) → ℂ}
    (h₁ : HasAngularFourier g g_hat₁) (h₂ : HasAngularFourier g g_hat₂) :
    g_hat₁ =ᵐ[volume] g_hat₂ := by
  have hloc₁ := locallyIntegrable_of_forall_schwartz_mul fun ψ ↦ (h₁ ψ).2.1
  have hloc₂ := locallyIntegrable_of_forall_schwartz_mul fun ψ ↦ (h₂ ψ).2.1
  refine ae_eq_of_integral_contDiff_smul_eq hloc₁ hloc₂ fun b hb hbc ↦ ?_
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    (hbc.comp_left Complex.ofReal_zero).toSchwartzMap (Complex.ofRealCLM.contDiff.comp hb)
  have heq : ∫ x, g_hat₁ x * ψ x = ∫ x, g_hat₂ x * ψ x := (h₁ ψ).2.2.symm.trans (h₂ ψ).2.2
  have hswap : ∀ f : EuclideanSpace ℝ (Fin n) → ℂ,
      ∫ x, b x • f x = ∫ x, f x * ψ x := fun f ↦
    integral_congr_ae (.of_forall fun x ↦ by
      change b x • f x = f x * (b x : ℂ)
      rw [Complex.real_smul, mul_comm])
  rwa [hswap g_hat₁, hswap g_hat₂]

/-- Changing the function `g` almost everywhere preserves `HasAngularFourier`. -/
theorem HasAngularFourier.congr_left {n : ℕ} {g₁ g₂ g_hat : EuclideanSpace ℝ (Fin n) → ℂ}
    (h : g₁ =ᵐ[volume] g₂) (hg₁ : HasAngularFourier g₁ g_hat) :
    HasAngularFourier g₂ g_hat := by
  intro φ
  have hmul : (fun z ↦ g₁ z * angularFourier φ z) =ᵐ[volume] fun z ↦ g₂ z * angularFourier φ z :=
    h.mono fun z hz ↦ by dsimp only; rw [hz]
  refine ⟨(hg₁ φ).1.congr hmul, (hg₁ φ).2.1, ?_⟩
  rw [← integral_congr_ae hmul]
  exact (hg₁ φ).2.2

/-- A real kernel `K` and real symbol `m` form a distributional angular Fourier pair if both are
locally integrable, `m` is continuous away from `0`, `K * f` is pointwise integrable for every
real Schwartz `f`, `K` has distributional angular Fourier transform `m`, and `K * f` has
distributional angular Fourier transform `m * angularFourier f`. -/
def HasDistributionalAngularFourier {n : ℕ} (K m : EuclideanSpace ℝ (Fin n) → ℝ) : Prop :=
  LocallyIntegrable K volume ∧
    LocallyIntegrable m volume ∧
    ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
      Integrable (fun y ↦ K (x - y) * f y) volume) ∧
    HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
    (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
      HasAngularFourier
        (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
        (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x))

/-- Definitional unfolding of `HasDistributionalAngularFourier`. -/
theorem hasDistributionalAngularFourier_def {n : ℕ}
    (K m : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasDistributionalAngularFourier K m ↔
      LocallyIntegrable K volume ∧
      LocallyIntegrable m volume ∧
      ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ K (x - y) * f y) volume) ∧
      HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        HasAngularFourier
          (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
          (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x)) := Iff.rfl

/-- Equivalence characterization of `HasDistributionalAngularFourier`. -/
theorem hasDistributionalAngularFourier_iff {n : ℕ}
    (K m : EuclideanSpace ℝ (Fin n) → ℝ) :
    HasDistributionalAngularFourier K m ↔
      LocallyIntegrable K volume ∧
      LocallyIntegrable m volume ∧
      ContinuousOn m {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ), ∀ x : EuclideanSpace ℝ (Fin n),
        Integrable (fun y ↦ K (x - y) * f y) volume) ∧
      HasAngularFourier (fun y ↦ (K y : ℂ)) (fun x ↦ (m x : ℂ)) ∧
      (∀ f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ),
        HasAngularFourier
          (fun z ↦ ((∫ y, K (z - y) * f y : ℝ) : ℂ))
          (fun x ↦ (m x : ℂ) * angularFourier (fun y ↦ (f y : ℂ)) x)) := Iff.rfl

/-- For `1 ≤ n`, `β < n`, and `R > 0`, `y ↦ ‖y‖ ^ (-β)` is integrable on `Metric.ball 0 R`. -/
theorem integrableOn_norm_rpow_ball {n : ℕ} (hn : 1 ≤ n) {β R : ℝ} (hβ : β < n) (_hR : 0 < R) :
    IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-β))
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have _ := hn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]; linarith
  exact TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs

/-- For `1 ≤ n` and `β < n`, `y ↦ ‖y‖ ^ (-β)` is locally integrable. -/
theorem locallyIntegrable_norm_rpow {n : ℕ} (hn : 1 ≤ n) {β : ℝ} (hβ : β < n) :
    LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (-β)) volume := by
  have _ := hn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < -β := by
    rw [finrank_euclideanSpace_fin]; linarith
  simpa using TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) hs 0

/-- For `0 < α < n`, `rieszKernel n α` is integrable on every ball about `0`. -/
theorem integrableOn_rieszKernel_ball {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) (R : ℝ) :
    IntegrableOn (rieszKernel n α) (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) R) volume := by
  have _ := hα; have _ := hαn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have h0 : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (α - (n : ℝ)))
      (Metric.ball 0 R) volume := TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs
  change Integrable (rieszKernel n α) (volume.restrict (Metric.ball 0 R))
  refine (h0.mul_const (rieszConst n α)⁻¹).congr (.of_forall fun y ↦ ?_)
  rw [rieszKernel_apply, div_eq_mul_inv]

/-- For `0 < α < n`, `rieszKernel n α` is locally integrable. -/
theorem locallyIntegrable_rieszKernel {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    LocallyIntegrable (rieszKernel n α) volume := by
  have _ := hα; have _ := hαn
  have hs : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < α - (n : ℝ) := by
    rw [finrank_euclideanSpace_fin]; linarith
  have hloc : LocallyIntegrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ (α - (n : ℝ)))
      volume := by
    simpa using TauCeti.locallyIntegrable_norm_sub_rpow (mu := volume) hs 0
  have heq : rieszKernel n α = fun y ↦ (rieszConst n α)⁻¹ • ‖y‖ ^ (α - (n : ℝ)) := by
    ext y; rw [rieszKernel_apply, div_eq_mul_inv, smul_eq_mul, mul_comm]
  rw [heq]; exact hloc.smul (rieszConst n α)⁻¹

private theorem integrable_norm_rpow_mul_of_bounded_integrable {n : ℕ} {s : ℝ}
    (hs : -(n : ℝ) < s) (hs0 : s ≤ 0) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {g : EuclideanSpace ℝ (Fin n) → E} (hg_int : Integrable g volume)
    {C : ℝ} (hg_bdd : ∀ y, ‖g y‖ ≤ C) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s • g y) volume := by
  have hs' : -(Module.finrank ℝ (EuclideanSpace ℝ (Fin n)) : ℝ) < s := by
    rw [finrank_euclideanSpace_fin]; exact hs
  have hball : IntegrableOn (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s)
      (Metric.ball 0 1) volume := TauCeti.integrableOn_norm_rpow_ball (mu := volume) hs'
  have hm : AEStronglyMeasurable (fun y : EuclideanSpace ℝ (Fin n) ↦ ‖y‖ ^ s • g y) volume :=
    (Measurable.aestronglyMeasurable (by fun_prop)).smul hg_int.1
  have h1 : IntegrableOn (fun y ↦ ‖y‖ ^ s • g y) (Metric.ball 0 1) volume := by
    refine (hball.const_mul C).mono' hm.restrict ?_
    filter_upwards with y
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _), mul_comm C]
    exact mul_le_mul_of_nonneg_left (hg_bdd y) (Real.rpow_nonneg (norm_nonneg y) _)
  have h2 : IntegrableOn (fun y ↦ ‖y‖ ^ s • g y)
      (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ volume := by
    refine (hg_int.norm.integrableOn (s := (Metric.ball 0 1)ᶜ)).mono' hm.restrict ?_
    filter_upwards [ae_restrict_mem measurableSet_ball.compl] with y hy
    have hy1 : 1 ≤ ‖y‖ := by simpa [Metric.mem_ball, dist_zero_right] using hy
    have hpow : ‖y‖ ^ s ≤ 1 := by simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hy1 hs0
    rw [norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg y) _)]
    exact mul_le_of_le_one_left (norm_nonneg _) hpow
  rw [← integrableOn_univ, ← Set.union_compl_self (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)]
  exact h1.union h2

/-- For `0 < α < n` and any real Schwartz function `f`, `y ↦ rieszKernel n α (x - y) * f y`
is integrable. -/
theorem rieszKernel_smul_schwartz_integrable {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ rieszKernel n α (x - y) * f y) volume := by
  have hpres := Measure.measurePreserving_sub_left (volume : Measure (EuclideanSpace ℝ (Fin n))) x
  have hemb := (MeasurableEquiv.subLeft x :
    EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
  have hf_int : Integrable (fun u ↦ f (x - u)) volume := by
    simpa [Function.comp_def] using (hpres.integrable_comp_emb hemb).mpr f.integrable
  have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := α - (n : ℝ))
    (by linarith) (by linarith) hf_int (fun u ↦ f.norm_le_seminorm ℝ _)
  have hmain' := hmain.const_mul (rieszConst n α)⁻¹
  rw [← hpres.integrable_comp_emb hemb]
  refine hmain'.congr (.of_forall fun u ↦ ?_)
  dsimp only [Function.comp_def]
  rw [sub_sub_cancel, rieszKernel_apply, div_eq_mul_inv, smul_eq_mul]
  ring

private noncomputable def gauss {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Real.exp (-(t / 2) * ‖y‖ ^ 2)

private lemma gauss_nonneg {n : ℕ} (t : ℝ) (y : EuclideanSpace ℝ (Fin n)) : 0 ≤ gauss t y :=
  (Real.exp_pos _).le

private lemma integrable_gauss {n : ℕ} {t : ℝ} (ht : 0 < t) :
    Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) volume := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) =
      ⇑(SchwartzMap.gaussian (V := EuclideanSpace ℝ (Fin n)) (b := ((t / 2 : ℝ) : ℂ))
        (by simpa using half_pos ht)) := by
    ext y; rw [SchwartzMap.gaussian_apply, gauss, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [heq]; exact SchwartzMap.integrable _

private lemma angularFourier_gauss {n : ℕ} {t : ℝ} (ht : 0 < t)
    (x : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) x =
      (((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t) : ℝ) : ℂ) := by
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ (gauss t y : ℂ)) =
      fun y ↦ Complex.exp (-((t / 2 : ℝ) : ℂ) * ‖y‖ ^ 2) := by
    ext y; rw [gauss, Complex.ofReal_exp]; congr 1; push_cast; ring
  rw [angularFourier_apply, heq, fourier_gaussian_innerProductSpace (by simpa using half_pos ht),
    finrank_euclideanSpace_fin]
  have hcpow : ((Real.pi : ℂ) / ((t / 2 : ℝ) : ℂ)) ^ ((n : ℂ) / 2) =
      (((2 * Real.pi / t) ^ ((n : ℝ) / 2) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_div, Complex.ofReal_cpow (by positivity)]
    congr 1
    · congr 1; field_simp
    · push_cast; ring
  have hexp : Complex.exp (-(Real.pi : ℂ) ^ 2 * ‖(2 * Real.pi)⁻¹ • x‖ ^ 2 / ((t / 2 : ℝ) : ℂ)) =
      ((Real.exp (-(‖x‖ ^ 2 / 2) / t) : ℝ) : ℂ) := by
    conv_rhs => rw [Complex.ofReal_exp]
    congr 1
    rw [norm_smul, Real.norm_of_nonneg (by positivity)]
    have hpi : Real.pi ≠ 0 := Real.pi_ne_zero
    have ht0 : t ≠ 0 := ht.ne'
    push_cast; field_simp
  rw [hcpow, hexp, ← Complex.ofReal_mul]

private noncomputable def rieszSubordConst (n : ℕ) (α : ℝ) : ℝ :=
  (2 : ℝ) ^ (((n : ℝ) + α) / 2) * Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2)

private lemma rieszSubordConst_pos {n : ℕ} {α : ℝ} (hα : 0 < α) : 0 < rieszSubordConst n α := by
  unfold rieszSubordConst
  have hΓ : 0 < Real.Gamma (α / 2) := Real.Gamma_pos_of_pos (half_pos hα)
  positivity

private lemma rieszSubordConst_eq {n : ℕ} {α : ℝ} (hαn : α < n) :
    2 ^ (((n : ℝ) - α) / 2) * Real.Gamma (((n : ℝ) - α) / 2) * rieszConst n α =
      rieszSubordConst n α := by
  have hΓ : Real.Gamma (((n : ℝ) - α) / 2) ≠ 0 :=
    (Real.Gamma_pos_of_pos (half_pos (sub_pos.mpr hαn))).ne'
  rw [rieszConst_def, rieszSubordConst]
  calc 2 ^ (((n : ℝ) - α) / 2) * Real.Gamma (((n : ℝ) - α) / 2) * ((2 : ℝ) ^ α *
        Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) / Real.Gamma (((n : ℝ) - α) / 2))
      = (2 ^ (((n : ℝ) - α) / 2) * (2 : ℝ) ^ α) *
          Real.pi ^ ((n : ℝ) / 2) * Real.Gamma (α / 2) := by field_simp [hΓ]
    _ = _ := by rw [← Real.rpow_add two_pos]; congr 3; ring

private lemma integral_kernelSubord {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y =
      rieszSubordConst n α * rieszKernel n α y := by
  have hy2 : 0 < ‖y‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hy]
  have ha : 0 < ((n : ℝ) - α) / 2 := half_pos (sub_pos.mpr hαn)
  have heq : (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y) =
      fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * Real.exp (-((‖y‖ ^ 2 / 2) * t)) := by
    ext t; rw [gauss]; ring_nf
  rw [heq, Real.integral_rpow_mul_exp_neg_mul_Ioi ha hy2, one_div, Real.inv_rpow hy2.le,
    ← Real.rpow_neg hy2.le, Real.div_rpow (sq_nonneg ‖y‖) zero_le_two,
    ← Real.rpow_natCast ‖y‖ 2, ← Real.rpow_mul (norm_nonneg y),
    show ((2 : ℕ) : ℝ) * (-(((n : ℝ) - α) / 2)) = α - (n : ℝ) by push_cast; ring,
    Real.rpow_neg zero_le_two, div_inv_eq_mul, ← rieszSubordConst_eq hαn, rieszKernel_apply]
  field_simp [rieszConst_ne_zero hα hαn]

private lemma integrableOn_kernelSubord {n : ℕ} {α : ℝ} (hαn : α < n)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y) (Ioi 0) := by
  have hy2 : 0 < ‖y‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hy]
  refine (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi (half_pos (sub_pos.mpr hαn))
    hy2).congr_fun (fun t _ ↦ by rw [gauss]; ring_nf) measurableSet_Ioi

private lemma freqSubord_rewrite {n : ℕ} {α : ℝ} {x : EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (ht : 0 < t) :
    t ^ (((n : ℝ) - α) / 2 - 1) *
        ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (t ^ (-(α / 2 + 1)) * Real.exp (-((‖x‖ ^ 2 / 2) / t))) := by
  rw [Real.div_rpow (by positivity) ht.le, div_eq_mul_inv _ (t ^ ((n : ℝ) / 2)),
    ← Real.rpow_neg ht.le]
  have htpow : t ^ (((n : ℝ) - α) / 2 - 1) * t ^ (-((n : ℝ) / 2)) = t ^ (-(α / 2 + 1)) := by
    rw [← Real.rpow_add ht]; congr 1; ring
  calc t ^ (((n : ℝ) - α) / 2 - 1) * ((2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (-((n : ℝ) / 2)) *
        Real.exp (-(‖x‖ ^ 2 / 2) / t))
      = (2 * Real.pi) ^ ((n : ℝ) / 2) * ((t ^ (((n : ℝ) - α) / 2 - 1) *
          t ^ (-((n : ℝ) / 2))) * Real.exp (-((‖x‖ ^ 2 / 2) / t))) := by rw [neg_div]; ring
    _ = _ := by rw [htpow]

private lemma integral_freqSubord {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    ∫ t in Ioi (0 : ℝ), t ^ (((n : ℝ) - α) / 2 - 1) *
        ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) =
      rieszSubordConst n α * (1 / ‖x‖ ^ α) := by
  have hx2 : 0 < ‖x‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hx]
  rw [setIntegral_congr_fun measurableSet_Ioi (fun _ ht ↦ freqSubord_rewrite ht),
    integral_const_mul, TauCeti.integral_rpow_mul_exp_neg_div_Ioi (half_pos hα) hx2,
    Real.div_rpow zero_le_one hx2.le, Real.one_rpow,
    Real.div_rpow (sq_nonneg ‖x‖) zero_le_two, ← Real.rpow_natCast ‖x‖ 2,
    ← Real.rpow_mul (norm_nonneg x),
    show ((2 : ℕ) : ℝ) * (α / 2) = α by push_cast; ring,
    Real.mul_rpow zero_le_two Real.pi_pos.le, rieszSubordConst]
  have h2pow : (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α / 2) = (2 : ℝ) ^ (((n : ℝ) + α) / 2) := by
    rw [← Real.rpow_add two_pos]; congr 1; ring
  have hxα : ‖x‖ ^ α ≠ 0 := (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
  rw [one_div_div]
  calc (2 : ℝ) ^ ((n : ℝ) / 2) * Real.pi ^ ((n : ℝ) / 2) *
        ((2 : ℝ) ^ (α / 2) / ‖x‖ ^ α * Real.Gamma (α / 2))
      = ((2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (α / 2)) * Real.pi ^ ((n : ℝ) / 2) *
          Real.Gamma (α / 2) * (1 / ‖x‖ ^ α) := by field_simp [hxα]
    _ = _ := by rw [h2pow]

private lemma integrableOn_freqSubord {n : ℕ} {α : ℝ} (hα : 0 < α)
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0) :
    IntegrableOn (fun t : ℝ ↦ t ^ (((n : ℝ) - α) / 2 - 1) *
      ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t))) (Ioi 0) := by
  have hx2 : 0 < ‖x‖ ^ 2 / 2 := by positivity [norm_pos_iff.mpr hx]
  have h : IntegrableOn (fun t : ℝ ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) *
      (t ^ (-(α / 2 + 1)) * Real.exp (-((‖x‖ ^ 2 / 2) / t)))) (Ioi 0) volume :=
    (TauCeti.integrableOn_rpow_mul_exp_neg_div_Ioi (half_pos hα) hx2).const_mul _
  exact h.congr_fun (fun t (ht : 0 < t) ↦ (freqSubord_rewrite ht).symm) measurableSet_Ioi

/-- Almost every point of `EuclideanSpace ℝ (Fin n)` (`1 ≤ n`) is nonzero. -/
theorem ae_ne_zero_euclidean {n : ℕ} (hn : 1 ≤ n) :
    ∀ᵐ x : EuclideanSpace ℝ (Fin n) ∂volume, x ≠ 0 := by
  have _ : Nontrivial (EuclideanSpace ℝ (Fin n)) :=
    Module.nontrivial_of_finrank_pos (R := ℝ) (by rw [finrank_euclideanSpace_fin]; exact hn)
  exact Measure.ae_ne volume 0

private lemma integrable_subord_swap_aux {n : ℕ} (hn : 1 ≤ n)
    {K : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {L : EuclideanSpace ℝ (Fin n) → ℝ} {C : ℝ}
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hKm : Measurable (Function.uncurry K))
    (hwm : AEStronglyMeasurable w volume)
    (hK_int : ∀ y ≠ 0, IntegrableOn (fun t ↦ K t y) (Ioi 0))
    (hK_nn : ∀ t > 0, ∀ y, 0 ≤ K t y) (hL_nn : ∀ y, 0 ≤ L y)
    (hK_eq : ∀ y ≠ 0, ∫ t in Ioi (0 : ℝ), K t y = C * L y)
    (hwL : Integrable (fun y ↦ (L y : ℂ) * w y) volume) :
    Integrable (Function.uncurry fun t y ↦ ((K t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) := by
  have hm : AEStronglyMeasurable (Function.uncurry fun t y ↦ ((K t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
    (Complex.continuous_ofReal.measurable.comp hKm).aestronglyMeasurable.mul hwm.comp_snd
  rw [integrable_prod_iff' hm]
  refine ⟨?_, (hwL.norm.const_mul C).congr ?_⟩
  · filter_upwards [ae_ne_zero_euclidean hn] with y hy
    dsimp only [Function.uncurry]
    exact ((hK_int y hy).ofReal (𝕜 := ℂ)).mul_const _
  · filter_upwards [ae_ne_zero_euclidean hn] with y hy
    dsimp only [Function.uncurry]
    have hnorm : (fun t : ℝ ↦ ‖((K t y : ℝ) : ℂ) * w y‖) = fun t ↦ |K t y| * ‖w y‖ :=
      funext fun t ↦ by rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have hpos : EqOn (fun t : ℝ ↦ |K t y|) (fun t : ℝ ↦ K t y) (Ioi 0) := fun t (ht : 0 < t) ↦
      abs_of_nonneg (hK_nn t ht y)
    rw [hnorm, integral_mul_const, setIntegral_congr_fun measurableSet_Ioi hpos,
      hK_eq y hy, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hL_nn y), mul_assoc]

private lemma integrable_kernelSubord_swap {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n)
    (hn : 1 ≤ n) {w : EuclideanSpace ℝ (Fin n) → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw_ker : Integrable (fun y ↦ (rieszKernel n α y : ℂ) * w y) volume) :
    Integrable (Function.uncurry fun t y ↦
      ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) * w y)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  integrable_subord_swap_aux hn (by unfold Function.uncurry gauss; fun_prop) hwm
    (fun _ hy ↦ integrableOn_kernelSubord hαn hy)
    (fun t ht y ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t y))
    (rieszKernel_nonneg hα hαn) (fun _ hy ↦ integral_kernelSubord hα hαn hy) hw_ker

private lemma integrable_freqSubord_swap {n : ℕ} {α : ℝ} (hα : 0 < α) (hn : 1 ≤ n)
    {w : EuclideanSpace ℝ (Fin n) → ℂ} (hwm : AEStronglyMeasurable w volume)
    (hw_sym : Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * w x) volume) :
    Integrable (Function.uncurry fun t x ↦
      ((t ^ (((n : ℝ) - α) / 2 - 1) * ((2 * Real.pi / t) ^ ((n : ℝ) / 2) *
        Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) * w x)
      ((volume.restrict (Ioi (0 : ℝ))).prod volume) :=
  integrable_subord_swap_aux hn (by unfold Function.uncurry; fun_prop) hwm
    (fun _ hx ↦ integrableOn_freqSubord hα hx)
    (fun t ht _ ↦ mul_nonneg (Real.rpow_nonneg ht.le _) (by positivity))
    (fun _ ↦ by positivity) (fun _ hx ↦ integral_freqSubord hα hx) hw_sym

private lemma angularFourier_pairing_mul {n : ℕ}
    (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ)) (φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ))
    (u : EuclideanSpace ℝ (Fin n)) :
    angularFourier (fun x ↦ angularFourier (fun y ↦ (f y : ℂ)) x * φ x) u =
      ∫ y, (f y : ℂ) * angularFourier φ (u + y) := by
  simp_rw [angularFourier_eq_integral]
  have hint : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
      (Complex.exp (-Complex.I * ⟪p.1, u⟫) * Complex.exp (-Complex.I * ⟪p.2, p.1⟫)) *
        ((f p.2 : ℂ) * φ p.1)) (volume.prod volume) := by
    refine (φ.integrable.norm.mul_prod f.integrable.norm).mono ?_ (.of_forall fun p ↦ ?_)
    · exact (Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.comp_snd.mul
          φ.continuous.aestronglyMeasurable.comp_fst)
    · have hexp : ∀ r : ℝ, ‖Complex.exp (-Complex.I * (r : ℂ))‖ = 1 := fun r ↦ by
        rw [show (-Complex.I * (r : ℂ)) = ((-r : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I]
      rw [norm_mul, norm_mul, hexp ⟪p.1, u⟫, hexp ⟪p.2, p.1⟫, one_mul, one_mul, norm_mul,
        Complex.norm_real, Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _)),
        mul_comm ‖φ p.1‖]
  calc ∫ x, Complex.exp (-Complex.I * ⟪x, u⟫) *
          ((∫ y, Complex.exp (-Complex.I * ⟪y, x⟫) * (f y : ℂ)) * φ x)
      = ∫ x, ∫ y, (Complex.exp (-Complex.I * ⟪x, u⟫) * Complex.exp (-Complex.I * ⟪y, x⟫)) *
          ((f y : ℂ) * φ x) := by
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [← integral_mul_const, ← integral_const_mul]
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only; ring
    _ = ∫ y, ∫ x, (Complex.exp (-Complex.I * ⟪x, u⟫) * Complex.exp (-Complex.I * ⟪y, x⟫)) *
          ((f y : ℂ) * φ x) := integral_integral_swap hint
    _ = ∫ y, (f y : ℂ) * ∫ x, Complex.exp (-Complex.I * ⟪x, u + y⟫) * φ x := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        rw [← integral_const_mul]
        refine integral_congr_ae (.of_forall fun x ↦ ?_); dsimp only
        rw [inner_add_right, real_inner_comm y x]
        push_cast; rw [mul_add, Complex.exp_add]; ring

/-- For `0 < α < n`, the Riesz kernel `rieszKernel n α` and the radial symbol
`x ↦ 1 / ‖x‖ ^ α` satisfy `HasDistributionalAngularFourier`. -/
theorem rieszKernel_hasDistributionalAngularFourier {n : ℕ} {α : ℝ} (hα : 0 < α) (hαn : α < n) :
    HasDistributionalAngularFourier (rieszKernel n α) (fun x ↦ 1 / ‖x‖ ^ α) := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := hα.trans hαn
    exact_mod_cast this
  have hm_eq : (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α) = fun x ↦ ‖x‖ ^ (-α) := by
    ext x; by_cases hx : x = 0
    · subst hx; simp [Real.zero_rpow hα.ne', Real.zero_rpow (neg_ne_zero.mpr hα.ne')]
    · rw [Real.rpow_neg (norm_nonneg x), one_div]
  have hlocm : LocallyIntegrable (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α) volume := by
    rw [hm_eq]; exact locallyIntegrable_norm_rpow hn hαn
  have hcontm : ContinuousOn (fun x : EuclideanSpace ℝ (Fin n) ↦ 1 / ‖x‖ ^ α)
      {x : EuclideanSpace ℝ (Fin n) | x ≠ 0} := by
    refine ContinuousOn.div continuousOn_const
      ((continuous_norm.rpow_const fun x ↦ Or.inr hα.le).continuousOn) fun x hx ↦ ?_
    exact (Real.rpow_pos_of_pos (norm_pos_iff.mpr hx) α).ne'
  have hsch := rieszKernel_smul_schwartz_integrable hα hαn
  have hker_int : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun y ↦ (rieszKernel n α y : ℂ) * angularFourier φ y) volume := fun φ ↦ by
    have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := α - (n : ℝ))
      (by linarith) (by linarith) (integrable_angularFourier φ) fun y ↦ by
        rw [← angularFourierCLM_apply]; exact (angularFourierCLM n φ).norm_le_seminorm ℝ y
    refine (hmain.const_mul ((rieszConst n α)⁻¹ : ℂ)).congr (.of_forall fun y ↦ ?_)
    dsimp only
    rw [rieszKernel_apply, div_eq_mul_inv, Complex.real_smul, Complex.ofReal_mul,
      Complex.ofReal_inv]
    ring
  have hsym_int : ∀ φ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ),
      Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) * φ x) volume := fun φ ↦ by
    have hmain := integrable_norm_rpow_mul_of_bounded_integrable (n := n) (s := -α)
      (by linarith) (by linarith) φ.integrable fun x ↦ φ.norm_le_seminorm ℝ x
    refine hmain.congr (.of_forall fun x ↦ ?_)
    dsimp only; rw [← congrFun hm_eq x, Complex.real_smul]
  have hC0pos : 0 < rieszSubordConst n α := rieszSubordConst_pos hα
  have hC0ne : (rieszSubordConst n α : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hC0pos.ne'
  have hK_pair : HasAngularFourier (fun y ↦ (rieszKernel n α y : ℂ))
      (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ)) := fun φ ↦ by
    refine ⟨hker_int φ, hsym_int φ, ?_⟩
    have hF_int := integrable_kernelSubord_swap hα hαn hn
      (integrable_angularFourier φ).1 (hker_int φ)
    have hG_int := integrable_freqSubord_swap hα hn φ.continuous.aestronglyMeasurable (hsym_int φ)
    have hLHS : (rieszSubordConst n α : ℂ) *
        ∫ y, (rieszKernel n α y : ℂ) * angularFourier φ y =
        ∫ t in Ioi (0 : ℝ), ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) *
          angularFourier φ y := by
      have hF_swap := integral_integral_swap hF_int
      rw [hF_swap, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclidean hn] with y hy
      rw [integral_mul_const, integral_complex_ofReal, integral_kernelSubord hα hαn hy]
      push_cast; ring
    have hMID : (∫ t in Ioi (0 : ℝ), ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) *
          angularFourier φ y) =
        ∫ t in Ioi (0 : ℝ), ∫ x, ((t ^ (((n : ℝ) - α) / 2 - 1) *
          ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) *
            φ x := by
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      calc ∫ y, ((t ^ (((n : ℝ) - α) / 2 - 1) * gauss t y : ℝ) : ℂ) * angularFourier φ y
          = ((t ^ (((n : ℝ) - α) / 2 - 1) : ℝ) : ℂ) *
              ∫ y, (gauss t y : ℂ) * angularFourier φ y := by
            rw [← integral_const_mul]
            exact integral_congr_ae (.of_forall fun y ↦ by push_cast; ring)
        _ = ((t ^ (((n : ℝ) - α) / 2 - 1) : ℝ) : ℂ) *
              ∫ x, angularFourier (fun y ↦ (gauss t y : ℂ)) x * φ x := by
            rw [angularFourier_selfAdjoint (integrable_gauss ht) φ.integrable]
        _ = _ := by
            rw [← integral_const_mul]
            refine integral_congr_ae (.of_forall fun x ↦ ?_)
            dsimp only; rw [angularFourier_gauss ht x]; push_cast; ring
    have hRHS : (∫ t in Ioi (0 : ℝ), ∫ x, ((t ^ (((n : ℝ) - α) / 2 - 1) *
          ((2 * Real.pi / t) ^ ((n : ℝ) / 2) * Real.exp (-(‖x‖ ^ 2 / 2) / t)) : ℝ) : ℂ) * φ x) =
        (rieszSubordConst n α : ℂ) * ∫ x, ((1 / ‖x‖ ^ α : ℝ) : ℂ) * φ x := by
      have hG_swap := integral_integral_swap hG_int
      rw [hG_swap, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_ne_zero_euclidean hn] with x hx
      rw [integral_mul_const, integral_complex_ofReal, integral_freqSubord hα hx]
      push_cast; ring
    exact mul_left_cancel₀ hC0ne (hLHS.trans (hMID.trans hRHS))
  refine ⟨locallyIntegrable_rieszKernel hα hαn, hlocm, hcontm, hsch, hK_pair, fun f φ ↦ ?_⟩
  let ψ : 𝓢(EuclideanSpace ℝ (Fin n), ℂ) :=
    SchwartzMap.pairing (ContinuousLinearMap.mul ℂ ℂ)
      (angularFourierCLM n (f.postcompCLM Complex.ofRealCLM)) φ
  have hψ_val : ∀ x, ψ x = angularFourier (fun y ↦ (f y : ℂ)) x * φ x := fun x ↦ by
    change angularFourierCLM n (f.postcompCLM Complex.ofRealCLM) x * φ x = _
    rw [angularFourierCLM_apply, angularFourier_apply, ← angularFourier_apply]
    rfl
  have hRHS_int : Integrable (fun x ↦ ((1 / ‖x‖ ^ α : ℝ) : ℂ) *
      angularFourier (fun y ↦ (f y : ℂ)) x * φ x) volume :=
    (hK_pair ψ).2.1.congr (.of_forall fun x ↦ by dsimp only; rw [hψ_val, mul_assoc])
  let H : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun u y ↦ (rieszKernel n α u : ℂ) * (f y : ℂ) * angularFourier φ (u + y)
  have hφc : Continuous (angularFourier φ) :=
    (angularFourierCLM n φ).continuous.congr fun x ↦ angularFourierCLM_apply φ x
  have hHm : AEStronglyMeasurable (Function.uncurry H) (volume.prod volume) := by
    have hf_meas : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (rieszKernel n α p.1 : ℂ) * (f p.2 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_rieszKernel n α).comp measurable_fst)).mul
        (Complex.continuous_ofReal.measurable.comp (f.continuous.measurable.comp measurable_snd))
    exact hf_meas.aestronglyMeasurable.mul
      (hφc.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
  have hH_int : Integrable (Function.uncurry H) (volume.prod volume) := by
    let Mφ : ℝ := SchwartzMap.seminorm ℝ 0 0 (angularFourierCLM n φ)
    have hφ_bdd : ∀ x, ‖angularFourier φ x‖ ≤ Mφ := fun x ↦ by
      rw [← angularFourierCLM_apply]; exact (angularFourierCLM n φ).norm_le_seminorm ℝ x
    have h1 : IntegrableOn (Function.uncurry H)
        (Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1 ×ˢ Set.univ) (volume.prod volume) := by
      have hKball : Integrable (fun u : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α u * Mφ)
          (volume.restrict (Metric.ball 0 1)) :=
        (integrableOn_rieszKernel_ball hα hαn 1).mul_const Mφ
      have hprod := hKball.mul_prod ((f.integrable (μ := volume)).norm.integrableOn (s := Set.univ))
      rw [Measure.prod_restrict] at hprod
      refine hprod.mono' hHm.restrict ?_
      filter_upwards with ⟨u, y⟩
      simp only [Function.uncurry_apply_pair, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        abs_of_nonneg (rieszKernel_nonneg hα hαn _)]
      rw [mul_comm (rieszKernel n α u * Mφ)]
      calc rieszKernel n α u * |f y| * ‖angularFourier φ (u + y)‖
          ≤ rieszKernel n α u * |f y| * Mφ :=
            mul_le_mul_of_nonneg_left (hφ_bdd _)
              (mul_nonneg (rieszKernel_nonneg hα hαn _) (abs_nonneg _))
        _ = |f y| * (rieszKernel n α u * Mφ) := by ring
    have h2 : IntegrableOn (Function.uncurry H)
        ((Metric.ball (0 : EuclideanSpace ℝ (Fin n)) 1)ᶜ ×ˢ Set.univ) (volume.prod volume) := by
      have hbase_m : AEStronglyMeasurable
          (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
            ‖(f p.2 : ℂ)‖ * ‖angularFourier φ (p.1 + p.2)‖) (volume.prod volume) :=
        (Complex.continuous_ofReal.comp f.continuous).aestronglyMeasurable.norm.comp_snd.mul
          (hφc.norm.comp (continuous_fst.add continuous_snd)).aestronglyMeasurable
      have hbase : Integrable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
          (rieszConst n α)⁻¹ * (‖(f p.2 : ℂ)‖ * ‖angularFourier φ (p.1 + p.2)‖))
          (volume.prod volume) := by
        refine Integrable.const_mul ?_ _
        rw [integrable_prod_iff' hbase_m]
        refine ⟨.of_forall fun y ↦ ?_, ?_⟩
        · change Integrable (fun u ↦ ‖(f y : ℂ)‖ * ‖angularFourier φ (u + y)‖) volume
          exact ((integrable_angularFourier φ).norm.comp_add_right y).const_mul ‖(f y : ℂ)‖
        · refine (f.integrable.norm.mul_const (∫ z, ‖angularFourier φ z‖)).congr
            (.of_forall fun y ↦ ?_)
          dsimp only
          have hnn : (fun x ↦ ‖‖(f y : ℂ)‖ * ‖angularFourier φ (x + y)‖‖) =
              fun x ↦ ‖(f y : ℂ)‖ * ‖angularFourier φ (x + y)‖ := funext fun x ↦
            Real.norm_of_nonneg (mul_nonneg (norm_nonneg _) (norm_nonneg _))
          rw [hnn, integral_const_mul,
            integral_add_right_eq_self (fun z ↦ ‖angularFourier φ z‖) y, Complex.norm_real]
      refine hbase.integrableOn.mono' hHm.restrict ?_
      filter_upwards [ae_restrict_mem (measurableSet_ball.compl.prod MeasurableSet.univ)] with
        ⟨u, y⟩ ⟨hu, _⟩
      have hu1 : 1 ≤ ‖u‖ := by simpa [Metric.mem_ball, dist_zero_right] using hu
      have hpow : ‖u‖ ^ (α - (n : ℝ)) ≤ 1 := by
        simpa using Real.rpow_le_rpow_of_nonpos zero_lt_one hu1 (by linarith)
      simp only [Function.uncurry_apply_pair, H, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        rieszKernel_apply, div_eq_mul_inv]
      rw [abs_of_nonneg (Real.rpow_nonneg (norm_nonneg u) _),
        abs_of_nonneg (inv_nonneg.mpr (rieszConst_pos hα hαn).le)]
      calc ‖u‖ ^ (α - (n : ℝ)) * (rieszConst n α)⁻¹ * |f y| * ‖angularFourier φ (u + y)‖
          ≤ 1 * (rieszConst n α)⁻¹ * (|f y| * ‖angularFourier φ (u + y)‖) := by
            rw [mul_assoc (‖u‖ ^ _ * _)]
            refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hpow
              (inv_nonneg.mpr (rieszConst_pos hα hαn).le)) (mul_nonneg (abs_nonneg _)
              (norm_nonneg _))
        _ = (rieszConst n α)⁻¹ * (|f y| * ‖angularFourier φ (u + y)‖) := by rw [one_mul]
    rw [← integrableOn_univ,
      show (Set.univ : Set (EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n))) =
        Metric.ball 0 1 ×ˢ Set.univ ∪ (Metric.ball 0 1)ᶜ ×ˢ Set.univ by
        ext ⟨u, y⟩; simp [lt_or_ge]]
    exact h1.union h2
  let H' : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℂ :=
    fun z y ↦ (rieszKernel n α (z - y) : ℂ) * (f y : ℂ) * angularFourier φ z
  have hH'm : AEStronglyMeasurable (Function.uncurry H') (volume.prod volume) := by
    have hm1 : Measurable (fun p : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin n) ↦
        (rieszKernel n α (p.1 - p.2) : ℂ) * (f p.2 : ℂ)) :=
      (Complex.continuous_ofReal.measurable.comp
        ((measurable_rieszKernel n α).comp (measurable_fst.sub measurable_snd))).mul
        (Complex.continuous_ofReal.measurable.comp (f.continuous.measurable.comp measurable_snd))
    exact hm1.aestronglyMeasurable.mul hφc.aestronglyMeasurable.comp_fst
  have hH'_int : Integrable (Function.uncurry H') (volume.prod volume) := by
    rw [integrable_prod_iff' hH'm]
    have hH_prod := (integrable_prod_iff' hHm).mp hH_int
    refine ⟨?_, ?_⟩
    · filter_upwards [hH_prod.1] with y hy
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
      have hemb := (MeasurableEquiv.addRight y :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      rw [← hpres.integrable_comp_emb hemb]
      exact hy.congr (.of_forall fun u ↦ by
        dsimp only [Function.comp_def, Function.uncurry, H, H']; rw [add_sub_cancel_right])
    · refine hH_prod.2.congr ?_
      filter_upwards with y
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
      have hemb := (MeasurableEquiv.addRight y :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      dsimp only [Function.uncurry]
      conv_rhs => rw [← hpres.integral_comp hemb]
      exact integral_congr_ae (.of_forall fun u ↦ by
        dsimp only [Function.comp_def, H, H']; rw [add_sub_cancel_right])
  have hLHS_int : Integrable
      (fun z ↦ ((∫ y, rieszKernel n α (z - y) * f y : ℝ) : ℂ) * angularFourier φ z) volume := by
    refine hH'_int.integral_prod_left.congr (.of_forall fun z ↦ ?_)
    dsimp only [Function.uncurry, H']
    rw [← integral_complex_ofReal, ← integral_mul_const]
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    push_cast; ring
  refine ⟨hLHS_int, hRHS_int, ?_⟩
  calc ∫ z, ((∫ y, rieszKernel n α (z - y) * f y : ℝ) : ℂ) * angularFourier φ z
      = ∫ z, ∫ y, H' z y := by
        refine integral_congr_ae (.of_forall fun z ↦ ?_); dsimp only [H']
        rw [← integral_complex_ofReal, ← integral_mul_const]
        exact integral_congr_ae (.of_forall fun y ↦ by push_cast; ring)
    _ = ∫ y, ∫ z, H' z y := integral_integral_swap hH'_int
    _ = ∫ y, ∫ u, H u y := by
        refine integral_congr_ae (.of_forall fun y ↦ ?_); dsimp only
        have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) y
        have hemb := (MeasurableEquiv.addRight y :
          EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
        rw [← hpres.integral_comp hemb]
        refine integral_congr_ae (.of_forall fun u ↦ ?_)
        dsimp only [Function.comp_def, H, H']; rw [add_sub_cancel_right]
    _ = ∫ u, ∫ y, H u y := (integral_integral_swap hH_int).symm
    _ = ∫ u, (rieszKernel n α u : ℂ) * angularFourier (⇑ψ) u := by
        refine integral_congr_ae (.of_forall fun u ↦ ?_); dsimp only [H]
        simp_rw [mul_assoc]
        rw [integral_const_mul, ← angularFourier_pairing_mul f φ u]
        rfl
    _ = ∫ x, ((1 / ‖x‖ ^ α : ℝ) : ℂ) * ψ x := (hK_pair ψ).2.2
    _ = _ := integral_congr_ae (.of_forall fun x ↦ by dsimp only; rw [hψ_val, mul_assoc])

/-! ### 3. Riesz Kernel and Potential Semigroup Identity -/

private lemma gauss_mul_gauss_identity {n : ℕ} (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (u y : EuclideanSpace ℝ (Fin n)) :
    gauss t (u - y) * gauss s y =
      gauss (t + s) (y - (t / (t + s)) • u) *
        Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)) := by
  have hts : t + s ≠ 0 := (add_pos ht hs).ne'
  simp only [gauss, ← Real.exp_add]
  congr 1
  have hsq1 : ‖u - y‖ ^ 2 = ‖u‖ ^ 2 - 2 * ⟪u, y⟫ + ‖y‖ ^ 2 := norm_sub_sq_real u y
  have hsq2 : ‖y - (t / (t + s)) • u‖ ^ 2 =
      ‖y‖ ^ 2 - 2 * (t / (t + s)) * ⟪y, u⟫ + (t / (t + s)) ^ 2 * ‖u‖ ^ 2 := by
    rw [norm_sub_sq_real, inner_smul_right, norm_smul, Real.norm_of_nonneg (by positivity), mul_pow]
    ring
  rw [hsq1, hsq2, real_inner_comm u y]; field_simp [hts]; ring

private lemma integral_gauss_mul_gauss {n : ℕ} (t s : ℝ) (ht : 0 < t) (hs : 0 < s)
    (u : EuclideanSpace ℝ (Fin n)) :
    ∫ y : EuclideanSpace ℝ (Fin n), gauss t (u - y) * gauss s y =
      (2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
        Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)) := by
  simp_rw [gauss_mul_gauss_identity t s ht hs u, integral_mul_const,
    integral_sub_right_eq_self _ ((t / (t + s)) • u)]
  have hb : 0 < (t + s) / 2 := half_pos (add_pos ht hs)
  have h1 := GaussianFourier.integral_rexp_neg_mul_sq_norm (V := EuclideanSpace ℝ (Fin n)) hb
  rw [finrank_euclideanSpace_fin] at h1
  have heq : (fun y : EuclideanSpace ℝ (Fin n) ↦ gauss (t + s) y) =
      fun y ↦ Real.exp (-((t + s) / 2) * ‖y‖ ^ 2) := rfl
  rw [heq, h1, show Real.pi / ((t + s) / 2) = 2 * Real.pi / (t + s) by
    field_simp [(add_pos ht hs).ne']]

private lemma semigroup_s_to_v_integrand {n : ℕ} {α β t v : ℝ} (ht : 0 < t) (hv : 0 < v)
    (u : EuclideanSpace ℝ (Fin n)) :
    t * (t ^ (((n : ℝ) - α) / 2 - 1) * (t * v) ^ (((n : ℝ) - β) / 2 - 1) *
      ((2 * Real.pi / (t + t * v)) ^ ((n : ℝ) / 2) *
        Real.exp (-(t * (t * v) / (t + t * v)) * (‖u‖ ^ 2 / 2)))) =
      (2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
        (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
          Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))) := by
  rw [Real.mul_rpow ht.le hv.le, Real.div_rpow (by positivity) (by positivity),
    show t + t * v = t * (1 + v) by ring, Real.mul_rpow ht.le (by positivity),
    div_eq_mul_inv _ (_ * _), mul_inv, ← Real.rpow_neg ht.le,
    ← Real.rpow_neg (by positivity : (0 : ℝ) ≤ 1 + v)]
  have hexp : -(t * (t * v) / (t * (1 + v))) * (‖u‖ ^ 2 / 2) =
      -((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t) := by
    have ht0 : t ≠ 0 := ht.ne'; field_simp [ht0]
  have ht_pow : t * t ^ (((n : ℝ) - α) / 2 - 1) * t ^ (((n : ℝ) - β) / 2 - 1) *
      t ^ (-((n : ℝ) / 2)) = t ^ (((n : ℝ) - (α + β)) / 2 - 1) := by
    nth_rw 1 [← Real.rpow_one t]
    rw [← Real.rpow_add ht, ← Real.rpow_add ht, ← Real.rpow_add ht]
    congr 1; ring
  rw [hexp, ← ht_pow]; ring

private lemma semigroup_s_to_v_step {n : ℕ} {α β t : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) (ht : 0 < t) (u : EuclideanSpace ℝ (Fin n)) :
    (∫⁻ s in Ioi (0 : ℝ),
      ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
        ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
          Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2))))) =
      ∫⁻ v in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))) := by
  have ha : 0 < ((n : ℝ) - β) / 2 := half_pos (sub_pos.mpr (by linarith))
  have hb : 0 < β / 2 := half_pos hβ
  let g : ℝ → ℝ := fun s ↦ t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
    ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
      Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)))
  let h : ℝ → ℝ := fun v ↦ (2 * Real.pi) ^ ((n : ℝ) / 2) *
    (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
    (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
      Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))
  have hh_int : IntegrableOn h (Ioi 0) := by
    have hbeta := (TauCeti.integrableOn_rpow_mul_one_add_rpow ha hb).const_mul
      ((2 * Real.pi) ^ ((n : ℝ) / 2) * t ^ (((n : ℝ) - (α + β)) / 2 - 1))
    refine hbeta.mono' (Measurable.aestronglyMeasurable (by unfold h; fun_prop)) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    have hexp : Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
    rw [Real.norm_of_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity))]
    have hneg_n : -((n : ℝ) / 2) = -((((n : ℝ) - β) / 2) + β / 2) := by ring
    calc h v ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) * 1) := by dsimp [h]; gcongr
      _ = _ := by rw [mul_one, hneg_n]; ring
  have hg_int : IntegrableOn g (Ioi 0) := by
    rw [show (0 : ℝ) = t * 0 by rw [mul_zero], ← integrableOn_Ioi_comp_mul_left_iff g 0 ht]
    have hh' : IntegrableOn (fun v ↦ t⁻¹ * h v) (Ioi 0) volume := hh_int.const_mul t⁻¹
    refine hh'.congr_fun (fun v (hv : 0 < v) ↦ ?_) measurableSet_Ioi
    dsimp [g, h]; rw [← semigroup_s_to_v_integrand ht hv u, inv_mul_cancel_left₀ ht.ne']
  have hg_nn : ∀ᵐ s ∂(volume.restrict (Ioi 0)), 0 ≤ g s := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with s (hs : 0 < s)
    exact mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))
      (by positivity)
  have hh_nn : ∀ᵐ v ∂(volume.restrict (Ioi 0)), 0 ≤ h v := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity)
  have hsub : ∫ s in Ioi (0 : ℝ), g s = ∫ v in Ioi (0 : ℝ), h v := by
    calc ∫ s in Ioi (0 : ℝ), g s
        = t * ∫ v in Ioi (0 : ℝ), g (t * v) := by
          rw [integral_comp_mul_left_Ioi g 0 ht, mul_zero, smul_eq_mul,
            mul_inv_cancel_left₀ ht.ne']
      _ = ∫ v in Ioi (0 : ℝ), t * g (t * v) := (integral_const_mul t _).symm
      _ = ∫ v in Ioi (0 : ℝ), h v :=
          setIntegral_congr_fun measurableSet_Ioi fun v (hv : 0 < v) ↦
            semigroup_s_to_v_integrand ht hv u
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int hg_nn, hsub,
    ofReal_integral_eq_lintegral_ofReal hh_int hh_nn]

private lemma semigroup_v_t_eval {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β) (hαβ : α + β < n)
    {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    (∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
      ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
        (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
          Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))))) =
      ENNReal.ofReal (rieszSubordConst n α * rieszSubordConst n β *
        rieszKernel n (α + β) u) := by
  have haγ : 0 < ((n : ℝ) - (α + β)) / 2 := half_pos (sub_pos.mpr hαβ)
  have hinner : ∀ v ∈ Ioi (0 : ℝ),
      (∫⁻ t in Ioi (0 : ℝ),
        ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
          (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
          (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))))) =
      ENNReal.ofReal (((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (2 ^ (((n : ℝ) - (α + β)) / 2) * Real.Gamma (((n : ℝ) - (α + β)) / 2)) *
        ‖u‖ ^ (α + β - (n : ℝ))) *
        (v ^ (α / 2 - 1) * (1 + v) ^ (-(α / 2 + β / 2)))) := by
    intro v (hv : 0 < v)
    have hr : 0 < v / (1 + v) * (‖u‖ ^ 2 / 2) := by positivity [norm_pos_iff.mpr hu]
    have ht_int := (TauCeti.integrableOn_rpow_mul_exp_neg_mul_Ioi haγ hr).const_mul
      ((2 * Real.pi) ^ ((n : ℝ) / 2) *
        (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))))
    have ht_nn : ∀ᵐ t ∂(volume.restrict (Ioi 0)),
        0 ≤ (2 * Real.pi) ^ ((n : ℝ) / 2) * (v ^ (((n : ℝ) - β) / 2 - 1) *
          (1 + v) ^ (-((n : ℝ) / 2))) * (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
            Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t))) := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (mul_nonneg (by positivity)
        (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))) (by positivity)
    have hrpow : (v / (1 + v) * (‖u‖ ^ 2 / 2)) ^ (-(((n : ℝ) - (α + β)) / 2)) =
        ((1 + v) ^ (((n : ℝ) - (α + β)) / 2) / v ^ (((n : ℝ) - (α + β)) / 2)) *
          (‖u‖ ^ (α + β - (n : ℝ)) * 2 ^ (((n : ℝ) - (α + β)) / 2)) := by
      rw [Real.mul_rpow (div_pos hv (by positivity)).le (div_nonneg (sq_nonneg ‖u‖) zero_le_two),
        Real.rpow_neg (div_pos hv (by positivity)).le, Real.div_rpow hv.le (by positivity), inv_div,
        Real.div_rpow (sq_nonneg ‖u‖) zero_le_two, ← Real.rpow_natCast ‖u‖ 2,
        ← Real.rpow_mul (norm_nonneg u),
        show ((2 : ℕ) : ℝ) * (-(((n : ℝ) - (α + β)) / 2)) = α + β - (n : ℝ) by push_cast; ring,
        Real.rpow_neg zero_le_two, div_inv_eq_mul]
    rw [← ofReal_integral_eq_lintegral_ofReal ht_int ht_nn, integral_const_mul,
      Real.integral_rpow_mul_exp_neg_mul_Ioi haγ hr, one_div, Real.inv_rpow hr.le,
      ← Real.rpow_neg hr.le, hrpow]
    have hv1 : v ^ (((n : ℝ) - β) / 2 - 1) / v ^ (((n : ℝ) - (α + β)) / 2) =
        v ^ (α / 2 - 1) := by
      rw [div_eq_mul_inv, ← Real.rpow_neg hv.le, ← Real.rpow_add hv]; congr 1; ring
    have h1v : (1 + v) ^ (-((n : ℝ) / 2)) * (1 + v) ^ (((n : ℝ) - (α + β)) / 2) =
        (1 + v) ^ (-(α / 2 + β / 2)) := by
      rw [← Real.rpow_add (by positivity : (0 : ℝ) < 1 + v)]; congr 1; ring
    congr 1; rw [← hv1, ← h1v]; ring
  rw [setLIntegral_congr_fun measurableSet_Ioi hinner]
  let C' : ℝ := (2 * Real.pi) ^ ((n : ℝ) / 2) *
    (2 ^ (((n : ℝ) - (α + β)) / 2) * Real.Gamma (((n : ℝ) - (α + β)) / 2)) *
    ‖u‖ ^ (α + β - (n : ℝ))
  have hv_int :=
    (TauCeti.integrableOn_rpow_mul_one_add_rpow (half_pos hα) (half_pos hβ)).const_mul C'
  have hv_nn : ∀ᵐ v ∂(volume.restrict (Ioi 0)),
      0 ≤ C' * (v ^ (α / 2 - 1) * (1 + v) ^ (-(α / 2 + β / 2))) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with v (hv : 0 < v)
    exact mul_nonneg (mul_nonneg (mul_nonneg (by positivity)
      (mul_nonneg (by positivity) (Real.Gamma_pos_of_pos haγ).le))
      (Real.rpow_nonneg (norm_nonneg u) _)) (mul_nonneg (Real.rpow_nonneg hv.le _) (by positivity))
  rw [← ofReal_integral_eq_lintegral_ofReal hv_int hv_nn, integral_const_mul,
    TauCeti.integral_rpow_mul_one_add_rpow (half_pos hα) (half_pos hβ), ProbabilityTheory.beta]
  congr 1
  have h2ab_c : (2 : ℝ) ^ (((n : ℝ) + α) / 2) * (2 : ℝ) ^ (((n : ℝ) + β) / 2) =
      (2 : ℝ) ^ ((n : ℝ) / 2) * (2 : ℝ) ^ (((n : ℝ) - (α + β)) / 2) * (2 : ℝ) ^ (α + β) := by
    rw [← Real.rpow_add two_pos, ← Real.rpow_add two_pos, ← Real.rpow_add two_pos]
    congr 1; ring
  simp only [C', rieszSubordConst, rieszKernel_apply, rieszConst_def]
  rw [Real.mul_rpow two_pos.le Real.pi_pos.le, show α / 2 + β / 2 = (α + β) / 2 by ring]
  field_simp [(Real.Gamma_pos_of_pos (half_pos (add_pos hα hβ))).ne',
    (Real.Gamma_pos_of_pos haγ).ne', (Real.rpow_pos_of_pos Real.pi_pos ((n : ℝ) / 2)).ne',
    (Real.rpow_pos_of_pos two_pos ((n : ℝ) / 2)).ne', (Real.rpow_pos_of_pos two_pos (α + β)).ne']
  exact h2ab_c.symm

/-- **Riesz kernel semigroup identity**: for `0 < α`, `0 < β`, `α + β < n`, and `u ≠ 0`,
`y ↦ rieszKernel n α (u - y) * rieszKernel n β y` is integrable and integrates to
`rieszKernel n (α + β) u`. -/
theorem integral_rieszKernel_mul_rieszKernel {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) {u : EuclideanSpace ℝ (Fin n)} (hu : u ≠ 0) :
    Integrable (fun y ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume ∧
      ∫ y, rieszKernel n α (u - y) * rieszKernel n β y = rieszKernel n (α + β) u := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := (add_pos hα hβ).trans hαβ
    exact_mod_cast this
  have hαn : α < n := by linarith
  have hβn : β < n := by linarith
  have hCα_pos : 0 < rieszSubordConst n α := rieszSubordConst_pos hα
  have hCβ_pos : 0 < rieszSubordConst n β := rieszSubordConst_pos hβ
  have hsub_K (γ : ℝ) (hγ : 0 < γ) (hγn : γ < n) {w : EuclideanSpace ℝ (Fin n)} (hw : w ≠ 0) :
      ENNReal.ofReal (rieszKernel n γ w) =
        ENNReal.ofReal (rieszSubordConst n γ)⁻¹ *
          ∫⁻ t in Ioi (0 : ℝ), ENNReal.ofReal (t ^ (((n : ℝ) - γ) / 2 - 1) * gauss t w) := by
    have hnn : ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        0 ≤ t ^ (((n : ℝ) - γ) / 2 - 1) * gauss t w := by
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
      exact mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t w)
    rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_kernelSubord hγn hw) hnn,
      integral_kernelSubord hγ hγn hw,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (rieszSubordConst_pos hγ).le),
      inv_mul_cancel_left₀ (rieszSubordConst_pos hγ).ne']
  have hae : ∀ᵐ y : EuclideanSpace ℝ (Fin n) ∂volume, y ≠ 0 ∧ u - y ≠ 0 := by
    have hsub := (Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) u).quasiMeasurePreserving.ae
      (ae_ne_zero_euclidean hn)
    exact (ae_ne_zero_euclidean hn).and hsub
  have hlintegral_eq :
      ∫⁻ y : EuclideanSpace ℝ (Fin n),
        ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) =
        ENNReal.ofReal (rieszKernel n (α + β) u) := by
    have hstep1 :
        ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) =
        ENNReal.ofReal ((rieszSubordConst n α)⁻¹ * (rieszSubordConst n β)⁻¹) *
          ∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
            ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
              (gauss t (u - y) * gauss s y)) := by
      rw [← lintegral_const_mul _ (by unfold gauss; fun_prop)]
      refine lintegral_congr_ae ?_
      filter_upwards [hae] with y ⟨hy0, huy⟩
      rw [ENNReal.ofReal_mul (rieszKernel_nonneg hα hαn _),
        hsub_K α hα hαn huy, hsub_K β hβ hβn hy0, mul_mul_mul_comm,
        ← ENNReal.ofReal_mul (inv_nonneg.mpr hCα_pos.le)]
      congr 1
      rw [← lintegral_mul_const _ (by unfold gauss; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦ ?_
      rw [← lintegral_const_mul _ (by unfold gauss; fun_prop)]
      refine setLIntegral_congr_fun measurableSet_Ioi fun s _ ↦ ?_
      rw [← ENNReal.ofReal_mul (mul_nonneg (Real.rpow_nonneg ht.le _) (gauss_nonneg t _))]
      congr 1; ring
    have hstep2 :
        (∫⁻ y : EuclideanSpace ℝ (Fin n), ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y)) := by
      have hswap1 := lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
        (f := fun y t ↦ ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) (by
        refine (Measurable.lintegral_prod_right'
          (f := fun (p : (EuclideanSpace ℝ (Fin n) × ℝ) × ℝ) ↦
            ENNReal.ofReal (p.1.2 ^ (((n : ℝ) - α) / 2 - 1) * p.2 ^ (((n : ℝ) - β) / 2 - 1) *
              (gauss p.1.2 (u - p.1.1) * gauss p.2 p.1.1))) ?_).aemeasurable
        unfold gauss; fun_prop)
      rw [hswap1]
      exact setLIntegral_congr_fun measurableSet_Ioi fun t _ ↦
        lintegral_lintegral_swap (μ := volume) (ν := volume.restrict (Ioi (0 : ℝ)))
          (f := fun y s ↦ ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) *
            s ^ (((n : ℝ) - β) / 2 - 1) * (gauss t (u - y) * gauss s y)))
          (Measurable.aemeasurable (by unfold gauss; fun_prop))
    have hstep3 :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ), ∫⁻ y : EuclideanSpace ℝ (Fin n),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y))) =
        ∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
              Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2)))) := by
      refine setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        setLIntegral_congr_fun measurableSet_Ioi fun s (hs : 0 < s) ↦ ?_
      have hy_int : Integrable (fun y : EuclideanSpace ℝ (Fin n) ↦
          t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            (gauss t (u - y) * gauss s y)) volume := by
        refine ((integrable_gauss hs).norm.mono
          (Measurable.aestronglyMeasurable (by unfold gauss; fun_prop))
          (.of_forall fun y ↦ ?_)).const_mul _
        simp_rw [Complex.norm_real,
          Real.norm_of_nonneg (mul_nonneg (gauss_nonneg t _) (gauss_nonneg s _)),
          Real.norm_of_nonneg (gauss_nonneg s y)]
        have hgt : gauss t (u - y) ≤ 1 := by
          unfold gauss
          exact Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (half_pos ht).le) (sq_nonneg _))
        exact mul_le_of_le_one_left (gauss_nonneg s y) hgt
      rw [← ofReal_integral_eq_lintegral_ofReal hy_int (.of_forall fun y ↦
          mul_nonneg (mul_nonneg (Real.rpow_nonneg ht.le _) (Real.rpow_nonneg hs.le _))
            (mul_nonneg (gauss_nonneg t _) (gauss_nonneg s _))),
        integral_const_mul, integral_gauss_mul_gauss t s ht hs u]
    have hstep4 :
        (∫⁻ t in Ioi (0 : ℝ), ∫⁻ s in Ioi (0 : ℝ),
          ENNReal.ofReal (t ^ (((n : ℝ) - α) / 2 - 1) * s ^ (((n : ℝ) - β) / 2 - 1) *
            ((2 * Real.pi / (t + s)) ^ ((n : ℝ) / 2) *
              Real.exp (-(t * s / (t + s)) * (‖u‖ ^ 2 / 2))))) =
        ∫⁻ v in Ioi (0 : ℝ), ∫⁻ t in Ioi (0 : ℝ),
          ENNReal.ofReal ((2 * Real.pi) ^ ((n : ℝ) / 2) *
            (v ^ (((n : ℝ) - β) / 2 - 1) * (1 + v) ^ (-((n : ℝ) / 2))) *
            (t ^ (((n : ℝ) - (α + β)) / 2 - 1) *
              Real.exp (-((v / (1 + v) * (‖u‖ ^ 2 / 2)) * t)))) := by
      rw [setLIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) ↦
        semigroup_s_to_v_step hα hβ hαβ ht u]
      exact lintegral_lintegral_swap (Measurable.aemeasurable (by fun_prop))
    rw [hstep1, hstep2, hstep3, hstep4, semigroup_v_t_eval hα hβ hαβ hu,
      ← ENNReal.ofReal_mul (mul_nonneg (inv_nonneg.mpr hCα_pos.le) (inv_nonneg.mpr hCβ_pos.le))]
    congr 1; field_simp [hCα_pos.ne', hCβ_pos.ne']
  have hmeas : AEStronglyMeasurable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume :=
    Measurable.aestronglyMeasurable (by fun_prop)
  have hint : Integrable
      (fun y : EuclideanSpace ℝ (Fin n) ↦ rieszKernel n α (u - y) * rieszKernel n β y) volume := by
    refine ⟨hmeas, ?_⟩
    have heq_enorm : (fun y ↦ ‖rieszKernel n α (u - y) * rieszKernel n β y‖ₑ) =
        fun y ↦ ENNReal.ofReal (rieszKernel n α (u - y) * rieszKernel n β y) := by
      ext y
      rw [Real.eNorm_eq_ofReal_abs,
        abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))]
    rw [HasFiniteIntegral, heq_enorm, hlintegral_eq]
    exact ENNReal.ofReal_lt_top
  refine ⟨hint, ?_⟩
  have heq_int := ofReal_integral_eq_lintegral_ofReal hint
    (.of_forall fun y ↦ mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))
  rw [hlintegral_eq] at heq_int
  exact (ENNReal.ofReal_eq_ofReal_iff
    (integral_nonneg fun y ↦ mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _))
    (rieszKernel_nonneg (add_pos hα hβ) hαβ u)).mp heq_int

/-- **Riesz potential semigroup law**: for `0 < α`, `0 < β`, `α + β < n`, and `f : 𝓢(V, ℝ)`,
`y ↦ rieszKernel n α (x - y) * rieszPotential n β f y` is integrable at every `x` and integrates
to `rieszPotential n (α + β) f x`. -/
theorem rieszPotential_comp_rieszPotential {n : ℕ} {α β : ℝ} (hα : 0 < α) (hβ : 0 < β)
    (hαβ : α + β < n) (f : 𝓢(EuclideanSpace ℝ (Fin n), ℝ))
    (x : EuclideanSpace ℝ (Fin n)) :
    Integrable (fun y ↦ rieszKernel n α (x - y) * rieszPotential n β f y) volume ∧
      ∫ y, rieszKernel n α (x - y) * rieszPotential n β f y = rieszPotential n (α + β) f x := by
  have hn : 1 ≤ n := by
    have : (0 : ℝ) < n := (add_pos hα hβ).trans hαβ
    exact_mod_cast this
  have hαn : α < n := by linarith
  have hβn : β < n := by linarith
  let G : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n) → ℝ :=
    fun y z ↦ rieszKernel n α (x - y) * rieszKernel n β (y - z) * f z
  have hGm : AEStronglyMeasurable (Function.uncurry G) (volume.prod volume) :=
    Measurable.aestronglyMeasurable (by unfold Function.uncurry G; fun_prop)
  have hae_z : ∀ᵐ z : EuclideanSpace ℝ (Fin n) ∂volume, x - z ≠ 0 :=
    (Measure.measurePreserving_sub_left
      (volume : Measure (EuclideanSpace ℝ (Fin n))) x).quasiMeasurePreserving.ae
      (ae_ne_zero_euclidean hn)
  have heq_w (z w : EuclideanSpace ℝ (Fin n)) :
      G (w + z) z = (rieszKernel n α ((x - z) - w) * rieszKernel n β w) * f z := by
    simp only [G, add_sub_cancel_right]; rw [sub_add_eq_sub_sub, sub_right_comm]
  have hG_int : Integrable (Function.uncurry G) (volume.prod volume) := by
    rw [integrable_prod_iff' hGm]
    have hinner : ∀ z, x - z ≠ 0 → Integrable (fun y ↦ G y z) volume ∧
        ∫ y, ‖G y z‖ = rieszKernel n (α + β) (x - z) * ‖f z‖ := fun z hxz ↦ by
      have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) z
      have hemb := (MeasurableEquiv.addRight z :
        EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
      obtain ⟨hker_int, hker_eq⟩ := integral_rieszKernel_mul_rieszKernel hα hβ hαβ hxz
      have hint_z : Integrable (fun y ↦ G y z) volume := by
        rw [← hpres.integrable_comp_emb hemb]
        exact (hker_int.mul_const (f z)).congr (.of_forall fun w ↦ (heq_w z w).symm)
      refine ⟨hint_z, ?_⟩
      rw [← hpres.integral_comp hemb]
      have hnn : (fun w ↦ ‖(fun y ↦ G y z) (w + z)‖) =
          fun w ↦ (rieszKernel n α ((x - z) - w) * rieszKernel n β w) * ‖f z‖ := funext fun w ↦ by
        dsimp only; rw [heq_w, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (mul_nonneg (rieszKernel_nonneg hα hαn _) (rieszKernel_nonneg hβ hβn _)),
          Real.norm_eq_abs]
      rw [hnn, integral_mul_const, hker_eq]
    refine ⟨hae_z.mono fun z hz ↦ (hinner z hz).1, ?_⟩
    refine ((rieszKernel_smul_schwartz_integrable (add_pos hα hβ) hαβ f x).norm).congr ?_
    filter_upwards [hae_z] with z hz
    dsimp only [Function.uncurry]
    rw [(hinner z hz).2, Real.norm_eq_abs, abs_mul,
      abs_of_nonneg (rieszKernel_nonneg (add_pos hα hβ) hαβ _), Real.norm_eq_abs]
  have h1' : Integrable (fun y ↦ rieszKernel n α (x - y) * rieszPotential n β f y) volume := by
    refine hG_int.integral_prod_left.congr (.of_forall fun y ↦ ?_)
    dsimp only [Function.uncurry, G]; rw [rieszPotential_apply]; simp_rw [mul_assoc]
    rw [integral_const_mul]
  refine ⟨h1', ?_⟩
  have hLHS : ∫ y, ∫ z, G y z = ∫ y, rieszKernel n α (x - y) * rieszPotential n β f y := by
    refine integral_congr_ae (.of_forall fun y ↦ ?_)
    simp only [G, rieszPotential_apply, mul_assoc]; rw [integral_const_mul]
  have hRHS : ∫ z, ∫ y, G y z = rieszPotential n (α + β) f x := by
    rw [rieszPotential_apply]
    refine integral_congr_ae ?_
    filter_upwards [hae_z] with z hxz
    have hpres := measurePreserving_add_right (volume : Measure (EuclideanSpace ℝ (Fin n))) z
    have hemb := (MeasurableEquiv.addRight z :
      EuclideanSpace ℝ (Fin n) ≃ᵐ EuclideanSpace ℝ (Fin n)).measurableEmbedding
    rw [← hpres.integral_comp hemb]
    change ∫ w, G (w + z) z = _
    simp_rw [heq_w z]
    rw [integral_mul_const, (integral_rieszKernel_mul_rieszKernel hα hβ hαβ hxz).2]
  exact hLHS.symm.trans ((integral_integral_swap hG_int).trans hRHS)

end Papers.arxiv_2604_00714
