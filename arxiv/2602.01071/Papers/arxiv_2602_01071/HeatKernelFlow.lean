module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tsuyoshi Yoneda, "Vortex Stretching in the
   Navier-Stokes Equations and Information Dissipation in Diffusion Models: A Reformulation from
   a Partial Differential Equation Viewpoint", arXiv:2602.01071,
   https://arxiv.org/abs/2602.01071. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.PDE.IncompressibleFluid
public import TauCeti.Analysis.Calculus.Gradient
public import TauCeti.Analysis.PDE.HeatKernel.Basic
public import TauCeti.Probability.Distributions.Gaussian.Density

import TauCeti.Probability.Distributions.Gaussian.Affine

/-!
# Heat Kernel Fundamental Solution, Discrete Lagrangian Flow, and Score Function

This module formalizes the heat-equation score reformulation and discrete Lagrangian flow
representation on finite-dimensional real inner product spaces and Euclidean spaces:

1. **Scaled heat kernel**: `scaledHeatKernel ν t x = TauCeti.heatKernel (ν * t) x` as the
   fundamental solution $(4\pi\nu t)^{-d/2} \exp(-\|x\|^2 / (4\nu t))$ of
   $\partial_t \rho = \nu \Delta_x \rho$, together with positivity, unit integral, and the
   viscosity-scaled heat equation.
2. **Discrete Lagrangian transition**: `discreteHeatTransition x ν Δt ε = x + √(2νΔt) • ε`,
   its multivariate Gaussian law $\mathcal{N}(x, 2\nu\Delta t\,I_d)$, and identification of its
   Lebesgue density with the shifted scaled heat kernel `scaledHeatKernel ν Δt (xTilde - x)`.
3. **Score function and backward Lagrangian velocity**:
   `discreteBackwardVelocity Δt x xTilde = (Δt)⁻¹ • (x - xTilde)`, the explicit score gradient
   $\nabla_{\tilde{x}} \log \rho(\Delta t, \tilde{x}) = -(\tilde{x} - x)/(2\nu\Delta t)$, the
   score-velocity identity $\tilde{b}(x, \tilde{x}) = 2\nu \nabla_{\tilde{x}} \log \rho$, and
   the noise representation $\tilde{b}(x, \tilde{x}) = -\sqrt{2\nu/\Delta t}\,\varepsilon$.
4. **Pointwise divergence and continuous-limit blow-up**:
   $\mathrm{div}_{\tilde{x}} \tilde{b}(x, \tilde{x}) = -d / \Delta t$ and divergence to
   $-\infty$ as $\Delta t \to 0^+$.
5. **Planar witness**: explicit evaluation of the transition law, Lebesgue density, score
   gradient, backward velocity, and pointwise divergence on $\mathbb{R}^2$.

## Main declarations

* `Papers.arxiv_2602_01071.scaledHeatKernel`: viscosity-scaled heat kernel on `E`.
* `Papers.arxiv_2602_01071.scaledHeatKernel_eq`, `scaledHeatKernel_pos`,
  `integral_scaledHeatKernel`, `hasDerivAt_scaledHeatKernel_heatEq`: explicit formula, positivity,
  mass conservation, and heat equation $\partial_t \rho = \nu \Delta \rho$.
* `Papers.arxiv_2602_01071.discreteHeatTransition`, `hasLaw_discreteHeatTransition`,
  `hasLaw_discreteHeatTransition_of_nonneg`, `pdf_discreteHeatTransition`: discrete Gaussian
  Lagrangian transition, law pushforward, and Lebesgue density identification.
* `Papers.arxiv_2602_01071.discreteBackwardVelocity`, `gradient_log_scaledHeatKernel`,
  `discreteBackwardVelocity_eq_score`, `discreteBackwardVelocity_eq_noise`: backward Lagrangian
  velocity and score-function identities.
* `Papers.arxiv_2602_01071.pointwiseDiv_discreteBackwardVelocity`,
  `tendsto_pointwiseDiv_discreteBackwardVelocity_atBot`: constant negative divergence $-d/\Delta t$
  and blow-up to $-\infty$ as $\Delta t \to 0^+$.
* `Papers.arxiv_2602_01071.witness_discreteHeatTransition_euclideanFinTwo`,
  `witness_backwardVelocity_euclideanFinTwo`: non-vacuity witnesses on
  `EuclideanSpace ℝ (Fin 2)`.

## Source correspondence

- Source file: `main.tex`, Section 2.3 (`\subsection{Reformulation
  of the score function via a discrete Lagrangian flow representation of the heat equation
  solution}`).

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open MeasureTheory ProbabilityTheory Real
open scoped Gradient InnerProductSpace Laplacian MatrixOrder

namespace Papers.arxiv_2602_01071

/-! ### 1. Scaled Heat Kernel Fundamental Solution -/

section ScaledHeatKernel

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The viscosity-scaled heat kernel on a finite-dimensional real inner product space `E`,
defined by $G_\nu(t, x) = K_{\nu t}(x) = (4\pi\nu t)^{-d/2} \exp(-\|x\|^2 / (4\nu t))$ for
diffusivity $\nu > 0$ and time $t > 0$. -/
def scaledHeatKernel (ν t : ℝ) (x : E) : ℝ :=
  TauCeti.heatKernel (ν * t) x

/-- Function-level defining identity for `scaledHeatKernel`. -/
theorem scaledHeatKernel_def (ν t : ℝ) :
    scaledHeatKernel (E := E) ν t = TauCeti.heatKernel (ν * t) := rfl

/-- Pointwise evaluation formula for `scaledHeatKernel`. -/
@[simp, grind =]
theorem scaledHeatKernel_apply (ν t : ℝ) (x : E) :
    scaledHeatKernel ν t x = TauCeti.heatKernel (ν * t) x := rfl

/-- Explicit closed-form expression for the viscosity-scaled heat kernel on `E`. -/
theorem scaledHeatKernel_eq (ν t : ℝ) (x : E) :
    scaledHeatKernel ν t x =
      (4 * π * ν * t) ^ (-(Module.finrank ℝ E : ℝ) / 2) *
        Real.exp (-‖x‖ ^ 2 / (4 * ν * t)) := by
  rw [scaledHeatKernel_apply, TauCeti.heatKernel_apply]
  ring_nf

/-- Positivity of the viscosity-scaled heat kernel for positive diffusivity and positive time. -/
theorem scaledHeatKernel_pos {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : E) :
    0 < scaledHeatKernel ν t x :=
  TauCeti.heatKernel_pos (mul_pos hν ht) x

/-- Unit total mass of the viscosity-scaled heat kernel on `E` for `ν > 0` and `t > 0`. -/
theorem integral_scaledHeatKernel [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) :
    ∫ x : E, scaledHeatKernel ν t x = 1 :=
  TauCeti.integral_heatKernel (mul_pos hν ht)

/-- Parabolic heat equation $\partial_t G_\nu(t, x) = \nu \Delta_x G_\nu(t, x)$ for `ν > 0` and
`t > 0`. -/
theorem hasDerivAt_scaledHeatKernel_heatEq [FiniteDimensional ℝ E]
    {ν t : ℝ} (hν : 0 < ν) (ht : 0 < t) (x : E) :
    HasDerivAt (fun s ↦ scaledHeatKernel ν s x)
      (ν * Δ (scaledHeatKernel ν t : E → ℝ) x) t := by
  have hmul : HasDerivAt (fun s : ℝ ↦ ν * s) ν t := by
    simpa using (hasDerivAt_id t).const_mul ν
  have hcomp := (TauCeti.hasDerivAt_heatKernel (mul_pos hν ht) x).comp t hmul
  exact hcomp.congr_deriv (mul_comm _ _)

end ScaledHeatKernel

/-! ### 2. Probabilistic Discrete Lagrangian Flow Representation -/

section DiscreteLagrangianFlow

/-- Discrete Lagrangian forward transition $\tilde{x} = x + \sqrt{2\nu\Delta t}\,\varepsilon$
associated with diffusivity $\nu$, time step $\Delta t$, initial position $x$, and noise
$\varepsilon$. -/
def discreteHeatTransition {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d)) (ν Δt : ℝ)
    (ε : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) : EuclideanSpace ℝ (Fin d) :=
  x + Real.sqrt (2 * ν * Δt) • ε ω

/-- Function-level defining identity for `discreteHeatTransition`. -/
theorem discreteHeatTransition_def {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (ν Δt : ℝ) (ε : Ω → EuclideanSpace ℝ (Fin d)) :
    discreteHeatTransition x ν Δt ε = fun ω ↦ x + Real.sqrt (2 * ν * Δt) • ε ω := rfl

/-- Pointwise evaluation formula for `discreteHeatTransition`. -/
@[simp, grind =]
theorem discreteHeatTransition_apply {d : ℕ} {Ω : Type*} (x : EuclideanSpace ℝ (Fin d))
    (ν Δt : ℝ) (ε : Ω → EuclideanSpace ℝ (Fin d)) (ω : Ω) :
    discreteHeatTransition x ν Δt ε ω = x + Real.sqrt (2 * ν * Δt) • ε ω := rfl

/-- If $\varepsilon \sim \mathcal{N}(0, I_d)$, then the discrete Lagrangian transition
$\tilde{x} = x + \sqrt{2\nu\Delta t}\,\varepsilon$ has multivariate Gaussian law
$\mathcal{N}(x, (\sqrt{2\nu\Delta t})^2 I_d)$. -/
theorem hasLaw_discreteHeatTransition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : EuclideanSpace ℝ (Fin d)) (ν Δt : ℝ)
    {ε : Ω → EuclideanSpace ℝ (Fin d)}
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (discreteHeatTransition x ν Δt ε)
      (multivariateGaussian x
        ((Real.sqrt (2 * ν * Δt)) ^ 2 • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have haff : Measurable (fun z : EuclideanSpace ℝ (Fin d) ↦
      x + Real.sqrt (2 * ν * Δt) • z) := by fun_prop
  have hstd : stdGaussian (EuclideanSpace ℝ (Fin d)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) (1 : Matrix (Fin d) (Fin d) ℝ) := by
    simp
  have hmap := TauCeti.Probability.map_add_smul_multivariateGaussian
    (0 : EuclideanSpace ℝ (Fin d)) Matrix.PosSemidef.one x (Real.sqrt (2 * ν * Δt))
  rw [smul_zero, add_zero, ← hstd] at hmap
  have hcomp : HasLaw ((fun z : EuclideanSpace ℝ (Fin d) ↦
      x + Real.sqrt (2 * ν * Δt) • z) ∘ ε)
      ((stdGaussian (EuclideanSpace ℝ (Fin d))).map
        (fun z : EuclideanSpace ℝ (Fin d) ↦ x + Real.sqrt (2 * ν * Δt) • z)) P :=
    HasLaw.comp ⟨haff.aemeasurable, rfl⟩ hε
  rw [hmap] at hcomp
  exact hcomp

/-- When `0 ≤ ν` and `0 ≤ Δt`, the covariance of the discrete Lagrangian transition simplifies
to $(2\nu\Delta t) I_d$. -/
theorem hasLaw_discreteHeatTransition_of_nonneg {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : EuclideanSpace ℝ (Fin d)) {ν Δt : ℝ} (hν : 0 ≤ ν) (hΔt : 0 ≤ Δt)
    {ε : Ω → EuclideanSpace ℝ (Fin d)}
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    HasLaw (discreteHeatTransition x ν Δt ε)
      (multivariateGaussian x ((2 * ν * Δt) • (1 : Matrix (Fin d) (Fin d) ℝ))) P := by
  have hsq : (Real.sqrt (2 * ν * Δt)) ^ 2 = 2 * ν * Δt :=
    Real.sq_sqrt (by positivity)
  simpa [hsq] using hasLaw_discreteHeatTransition x ν Δt hε

/-- Pointwise identification between the multivariate Gaussian density of
$\mathcal{N}(x, (2\nu\Delta t) I_d)$ and the shifted scaled heat kernel
$G_\nu(\Delta t, \tilde{x} - x)$ for `ν > 0` and `Δt > 0`. -/
theorem multivariateGaussianPDFReal_eq_scaledHeatKernel {d : ℕ}
    (x xTilde : EuclideanSpace ℝ (Fin d)) {ν Δt : ℝ} (hν : 0 < ν) (hΔt : 0 < Δt) :
    TauCeti.Probability.multivariateGaussianPDFReal x
        ((2 * ν * Δt) • (1 : Matrix (Fin d) (Fin d) ℝ)) xTilde =
      scaledHeatKernel ν Δt (xTilde - x) := by
  set c : ℝ := 2 * ν * Δt
  have hc : 0 < c := by positivity
  have hdet : (c • (1 : Matrix (Fin d) (Fin d) ℝ)).det = c ^ d := by
    rw [Matrix.det_smul, Matrix.det_one, mul_one, Fintype.card_fin]
  have hdet_rpow : ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      c ^ (-(d : ℝ) / 2) := by
    rw [hdet, ← Real.rpow_natCast, ← Real.rpow_mul hc.le]
    ring_nf
  have hpref : (2 * π) ^ (-(Fintype.card (Fin d) : ℝ) / 2) *
      ((c • (1 : Matrix (Fin d) (Fin d) ℝ)).det) ^ (-(1 : ℝ) / 2) =
      (4 * π * ν * Δt) ^ (-(Module.finrank ℝ (EuclideanSpace ℝ (Fin d)) : ℝ) / 2) := by
    rw [hdet_rpow, Fintype.card_fin, finrank_euclideanSpace_fin,
      ← Real.mul_rpow (by positivity) hc.le]
    congr 1
    simp only [c]
    ring
  have hinv : (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ = c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    refine Matrix.inv_eq_right_inv ?_
    rw [smul_mul_smul_comm, mul_one, mul_inv_cancel₀ hc.ne', one_smul]
  have hlin : (c⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)).toEuclideanLin (xTilde - x) =
      c⁻¹ • (xTilde - x) := by
    ext i
    simp
  have hquad : -⟪xTilde - x,
      (c • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹.toEuclideanLin (xTilde - x)⟫_ℝ / 2 =
      -‖xTilde - x‖ ^ 2 / (4 * ν * Δt) := by
    rw [hinv, hlin, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [c]
    field_simp
    ring
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  rw [hpref, hquad, scaledHeatKernel_eq]

/-- Almost-everywhere identification of the Lebesgue probability density of
`discreteHeatTransition x ν Δt ε` with the shifted scaled heat kernel
`ENNReal.ofReal (scaledHeatKernel ν Δt (xTilde - x))` for `ν > 0` and `Δt > 0`. -/
theorem pdf_discreteHeatTransition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : EuclideanSpace ℝ (Fin d)) {ν Δt : ℝ} (hν : 0 < ν) (hΔt : 0 < Δt)
    {ε : Ω → EuclideanSpace ℝ (Fin d)}
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    MeasureTheory.pdf (discreteHeatTransition x ν Δt ε) P volume =ᵐ[volume]
      fun xTilde ↦ ENNReal.ofReal (scaledHeatKernel ν Δt (xTilde - x)) := by
  have hS : ((2 * ν * Δt) • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef :=
    Matrix.PosDef.one.smul (by positivity)
  have hlaw := hasLaw_discreteHeatTransition_of_nonneg x hν.le hΔt.le hε
  have hpdf := TauCeti.Probability.pdf_eq_multivariateGaussianPDF_of_hasLaw_multivariateGaussian
    hS hlaw
  refine hpdf.mono fun xTilde hxTilde ↦ ?_
  dsimp only
  rw [hxTilde, TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [multivariateGaussianPDFReal_eq_scaledHeatKernel x xTilde hν hΔt]

/-- Real-valued Lebesgue density identification for `discreteHeatTransition x ν Δt ε`. -/
theorem toReal_pdf_discreteHeatTransition {d : ℕ} {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} (x : EuclideanSpace ℝ (Fin d)) {ν Δt : ℝ} (hν : 0 < ν) (hΔt : 0 < Δt)
    {ε : Ω → EuclideanSpace ℝ (Fin d)}
    (hε : HasLaw ε (stdGaussian (EuclideanSpace ℝ (Fin d))) P) :
    (fun xTilde ↦ (MeasureTheory.pdf (discreteHeatTransition x ν Δt ε) P volume xTilde).toReal)
      =ᵐ[volume] fun xTilde ↦ scaledHeatKernel ν Δt (xTilde - x) := by
  refine (pdf_discreteHeatTransition x hν hΔt hε).mono fun xTilde hxTilde ↦ ?_
  dsimp only
  rw [hxTilde, ENNReal.toReal_ofReal (scaledHeatKernel_pos hν hΔt _).le]

end DiscreteLagrangianFlow

/-! ### 3. Spatial Score Function and Discrete Backward Lagrangian Velocity -/

section ScoreAndBackwardVelocity

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Discrete backward-in-time Lagrangian velocity field
$\tilde{b}(x, \tilde{x}) = \frac{x - \tilde{x}}{\Delta t}$ pulling $\tilde{x}$ toward $x$
over time step $\Delta t$. -/
def discreteBackwardVelocity (Δt : ℝ) (x xTilde : E) : E :=
  (Δt)⁻¹ • (x - xTilde)

/-- Function-level defining identity for `discreteBackwardVelocity`. -/
theorem discreteBackwardVelocity_def (Δt : ℝ) (x : E) :
    discreteBackwardVelocity Δt x = fun xTilde ↦ (Δt)⁻¹ • (x - xTilde) := rfl

/-- Pointwise evaluation formula for `discreteBackwardVelocity`. -/
@[simp, grind =]
theorem discreteBackwardVelocity_apply (Δt : ℝ) (x xTilde : E) :
    discreteBackwardVelocity Δt x xTilde = (Δt)⁻¹ • (x - xTilde) := rfl

/-- Exact spatial score gradient of the shifted heat kernel density on a finite-dimensional real
inner product space:
$\nabla_{\tilde{x}} \log G_\nu(\Delta t, \tilde{x} - x) = -\frac{\tilde{x} - x}{2\nu\Delta t}$. -/
theorem gradient_log_scaledHeatKernel [FiniteDimensional ℝ E]
    {ν Δt : ℝ} (hν : 0 < ν) (hΔt : 0 < Δt) (x xTilde : E) :
    ∇ (fun y ↦ Real.log (scaledHeatKernel ν Δt (y - x))) xTilde =
      (-(1 / (2 * ν * Δt))) • (xTilde - x) := by
  set c : ℝ := Real.log ((4 * π * ν * Δt) ^ (-(Module.finrank ℝ E : ℝ) / 2))
  have hlog : (fun y ↦ Real.log (scaledHeatKernel ν Δt (y - x))) =
      fun y ↦ c + (-(4 * ν * Δt)⁻¹) * ⟪y - x, y - x⟫_ℝ := by
    funext y
    rw [scaledHeatKernel_eq, Real.log_mul (by positivity) (by positivity), Real.log_exp,
      real_inner_self_eq_norm_sq]
    simp only [c]
    ring
  have hsub : HasFDerivAt (fun y : E ↦ y - x) (ContinuousLinearMap.id ℝ E) xTilde :=
    (hasFDerivAt_id xTilde).sub_const x
  have hinner : HasFDerivAt (fun y : E ↦ ⟪y - x, y - x⟫_ℝ)
      ((2 : ℝ) • InnerProductSpace.toDual ℝ E (xTilde - x)) xTilde := by
    have h1 := hsub.inner ℝ hsub
    have h2 : fderivInnerCLM ℝ (xTilde - x, xTilde - x) ∘SL
        (ContinuousLinearMap.id ℝ E).prod (ContinuousLinearMap.id ℝ E) =
        (2 : ℝ) • InnerProductSpace.toDual ℝ E (xTilde - x) := by
      ext v
      simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
        ContinuousLinearMap.id_apply, fderivInnerCLM_apply, smul_apply, smul_eq_mul]
      change ⟪xTilde - x, v⟫_ℝ + ⟪v, xTilde - x⟫_ℝ = 2 * ⟪xTilde - x, v⟫_ℝ
      rw [real_inner_comm v]
      ring
    rw [h2] at h1
    exact h1
  have hfull : HasFDerivAt (fun y : E ↦ c + (-(4 * ν * Δt)⁻¹) * ⟪y - x, y - x⟫_ℝ)
      (InnerProductSpace.toDual ℝ E ((-(1 / (2 * ν * Δt))) • (xTilde - x))) xTilde := by
    have hsmul : (-(4 * ν * Δt)⁻¹) • ((2 : ℝ) • InnerProductSpace.toDual ℝ E (xTilde - x)) =
        InnerProductSpace.toDual ℝ E ((-(1 / (2 * ν * Δt))) • (xTilde - x)) := by
      rw [map_smul, smul_smul]
      congr 1
      ring
    have h0 := (hinner.const_mul (-(4 * ν * Δt)⁻¹)).const_add c
    rw [hsmul] at h0
    exact h0
  rw [hlog, hfull.hasGradientAt.gradient, LinearIsometryEquiv.symm_apply_apply]

/-- Bridge between the discrete backward Lagrangian velocity and the spatial score function:
$\tilde{b}(x, \tilde{x}) = 2\nu \nabla_{\tilde{x}} \log G_\nu(\Delta t, \tilde{x} - x)$. -/
theorem discreteBackwardVelocity_eq_score [FiniteDimensional ℝ E]
    {ν Δt : ℝ} (hν : 0 < ν) (hΔt : 0 < Δt) (x xTilde : E) :
    discreteBackwardVelocity Δt x xTilde =
      (2 * ν) • ∇ (fun y ↦ Real.log (scaledHeatKernel ν Δt (y - x))) xTilde := by
  rw [gradient_log_scaledHeatKernel hν hΔt x xTilde, discreteBackwardVelocity_apply, smul_smul,
    ← neg_sub xTilde x, smul_neg, ← neg_smul]
  congr 1
  field_simp

/-- Noise representation of the discrete backward Lagrangian velocity along a forward transition
$\tilde{x} = x + \sqrt{2\nu\Delta t}\,\varepsilon$:
$\tilde{b}(x, \tilde{x}) = -\sqrt{2\nu / \Delta t}\,\varepsilon$. -/
theorem discreteBackwardVelocity_eq_noise {ν Δt : ℝ} (hν : 0 ≤ ν) (hΔt : 0 < Δt)
    (x ε : E) {xTilde : E} (hx : xTilde = x + Real.sqrt (2 * ν * Δt) • ε) :
    discreteBackwardVelocity Δt x xTilde = (-Real.sqrt (2 * ν / Δt)) • ε := by
  rw [discreteBackwardVelocity_apply, hx, sub_add_cancel_left, smul_neg, ← neg_smul, smul_smul]
  congr 1
  have hsqrt : Real.sqrt (2 * ν / Δt) = Real.sqrt (2 * ν * Δt) * Δt⁻¹ := by
    have hdiv : 2 * ν / Δt = (2 * ν * Δt) * (Δt⁻¹) ^ 2 := by
      field_simp
    rw [hdiv, Real.sqrt_mul (by positivity), Real.sqrt_sq (inv_pos.2 hΔt).le]
  rw [hsqrt]
  ring

end ScoreAndBackwardVelocity

/-! ### 4. Pointwise Divergence and Continuous-Limit Blow-Up -/

section DivergenceAndLimit

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Constant negative pointwise divergence of the discrete backward Lagrangian velocity:
$\mathrm{div}_{\tilde{x}} \tilde{b}(x, \tilde{x}) = -d / \Delta t$ for $\Delta t \neq 0$. -/
theorem pointwiseDiv_discreteBackwardVelocity {Δt : ℝ} (hΔt : Δt ≠ 0) (x xTilde : E) :
    TauCeti.PDE.pointwiseDiv (discreteBackwardVelocity Δt x) xTilde =
      -((Module.finrank ℝ E : ℝ) / Δt) := by
  have hfun : discreteBackwardVelocity Δt x =
      fun y : E ↦ (Δt)⁻¹ • x + (-(Δt)⁻¹) • y := by
    funext y
    rw [discreteBackwardVelocity_apply, smul_sub, neg_smul, sub_eq_add_neg]
  have hfderiv : fderiv ℝ (discreteBackwardVelocity Δt x) xTilde =
      (-(Δt)⁻¹) • ContinuousLinearMap.id ℝ E := by
    rw [hfun]
    exact (((hasFDerivAt_id xTilde).const_smul (-(Δt)⁻¹)).const_add ((Δt)⁻¹ • x)).fderiv
  rw [TauCeti.PDE.pointwiseDiv_apply, hfderiv]
  change LinearMap.trace ℝ E ((-(Δt)⁻¹) • (LinearMap.id : E →ₗ[ℝ] E)) =
    -((Module.finrank ℝ E : ℝ) / Δt)
  rw [map_smul, LinearMap.trace_id, smul_eq_mul]
  field_simp

/-- In any nontrivial finite-dimensional inner product space ($d \ge 1$), the pointwise divergence
$\mathrm{div}_{\tilde{x}} \tilde{b}(x, \tilde{x}) = -d / \Delta t$ diverges to $-\infty$ as
$\Delta t \to 0^+$. -/
theorem tendsto_pointwiseDiv_discreteBackwardVelocity_atBot [Nontrivial E] (x xTilde : E) :
    Filter.Tendsto (fun Δt ↦ TauCeti.PDE.pointwiseDiv (discreteBackwardVelocity Δt x) xTilde)
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot := by
  have hdim : 0 < (Module.finrank ℝ E : ℝ) := Nat.cast_pos.mpr Module.finrank_pos
  have hlim : Filter.Tendsto (fun Δt : ℝ ↦ -((Module.finrank ℝ E : ℝ) * Δt⁻¹))
      (nhdsWithin 0 (Set.Ioi 0)) Filter.atBot :=
    Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.const_mul_atTop hdim tendsto_inv_nhdsGT_zero)
  refine hlim.congr' (eventually_nhdsWithin_of_forall fun Δt (hΔt : 0 < Δt) ↦ ?_)
  dsimp only
  rw [pointwiseDiv_discreteBackwardVelocity hΔt.ne' x xTilde]
  ring

end DivergenceAndLimit

/-! ### 5. Non-Vacuity Witness on `EuclideanSpace ℝ (Fin 2)` -/

section NonVacuityWitness

/-- Concrete planar witness (`d = 2`, `ν = 1`, `Δt = 1/2`, `x = 0`, `ε = id`) verifying that the
discrete Lagrangian transition recovers the standard Gaussian law and its Lebesgue density
agrees almost everywhere with `scaledHeatKernel 1 (1 / 2)`. -/
theorem witness_discreteHeatTransition_euclideanFinTwo :
    HasLaw (discreteHeatTransition (0 : EuclideanSpace ℝ (Fin 2)) 1 (1 / 2) id)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (stdGaussian (EuclideanSpace ℝ (Fin 2))) ∧
    MeasureTheory.pdf (discreteHeatTransition (0 : EuclideanSpace ℝ (Fin 2)) 1 (1 / 2) id)
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) volume =ᵐ[volume]
      fun xTilde ↦ ENNReal.ofReal (scaledHeatKernel 1 (1 / 2) xTilde) := by
  have hε : HasLaw (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (stdGaussian (EuclideanSpace ℝ (Fin 2))) (stdGaussian (EuclideanSpace ℝ (Fin 2))) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  have hlaw := hasLaw_discreteHeatTransition_of_nonneg (0 : EuclideanSpace ℝ (Fin 2))
    (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 2) hε
  have hcov : (2 * (1 : ℝ) * (1 / 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) = 1 := by
    norm_num
  rw [hcov] at hlaw
  refine ⟨by simpa using hlaw, ?_⟩
  have hpdf := pdf_discreteHeatTransition (0 : EuclideanSpace ℝ (Fin 2))
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 1 / 2) hε
  simpa only [sub_zero] using hpdf

/-- Concrete planar witness (`d = 2`, `ν = 1`, `Δt = 1/2`, `x = 0`) evaluating the scaled heat
kernel, score gradient, discrete backward Lagrangian velocity, and its constant negative pointwise
divergence `-4`. -/
theorem witness_backwardVelocity_euclideanFinTwo (xTilde : EuclideanSpace ℝ (Fin 2)) :
    scaledHeatKernel 1 (1 / 2) xTilde = (2 * π)⁻¹ * Real.exp (-‖xTilde‖ ^ 2 / 2) ∧
    ∇ (fun y : EuclideanSpace ℝ (Fin 2) ↦ Real.log (scaledHeatKernel 1 (1 / 2) (y - 0))) xTilde =
      -xTilde ∧
    discreteBackwardVelocity (1 / 2) (0 : EuclideanSpace ℝ (Fin 2)) xTilde = (-2 : ℝ) • xTilde ∧
    TauCeti.PDE.pointwiseDiv
      (discreteBackwardVelocity (1 / 2) (0 : EuclideanSpace ℝ (Fin 2))) xTilde = -4 := by
  have hν : (0 : ℝ) < 1 := by norm_num
  have hΔt : (0 : ℝ) < 1 / 2 := by norm_num
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [scaledHeatKernel_eq, finrank_euclideanSpace_fin]
    have hexp : -(((2 : ℕ) : ℝ) / 2) = -1 := by norm_num
    have h2π : 4 * π * (1 : ℝ) * (1 / 2) = 2 * π := by ring
    rw [neg_div, hexp, h2π, Real.rpow_neg_one]
    ring_nf
  · rw [gradient_log_scaledHeatKernel hν hΔt 0 xTilde, sub_zero]
    have hcoeff : -(1 / (2 * (1 : ℝ) * (1 / 2))) = -1 := by norm_num
    rw [hcoeff, neg_one_smul]
  · rw [discreteBackwardVelocity_apply, zero_sub, smul_neg, ← neg_smul]
    norm_num
  · rw [pointwiseDiv_discreteBackwardVelocity hΔt.ne' 0 xTilde, finrank_euclideanSpace_fin]
    norm_num

end NonVacuityWitness

end Papers.arxiv_2602_01071

end
