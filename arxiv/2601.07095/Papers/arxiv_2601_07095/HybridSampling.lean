module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tadashi Wadayama, Takumi Takahashi,
   "Score-Based VAMP with Fisher-Information-Based Onsager Correction", arXiv:2601.07095 (v1),
   https://arxiv.org/abs/2601.07095. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Statistics.Bayesian.RidgePrecision
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Papers.arxiv_2601_07095.SisoDerivation
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-!
# Hybrid AutoDiff Observation Model and Langevin Posterior Sampling (`arXiv:2601.07095v1`)

Formalization of Appendix `sec:autodiff` ("Hybrid Approach with Automatic Differentiation") for
Tadashi Wadayama and Takumi Takahashi, *"Score-Based VAMP with Fisher-Information-Based Onsager
Correction"* (`arXiv:2601.07095v1`, `main.tex` lines 1635–1723).

## Main declarations

- **Differentiable observation model & VJP identity**: `nonlinearLogLikelihood`,
  `nonlinearLikelihood`, `log_nonlinearLikelihood_eq`, `hasGradientAt_nonlinearLogLikelihood`,
  `gradient_nonlinearLogLikelihood_eq_vjp`, `gradient_nonlinearLogLikelihood_matrix_vjp`,
  `scoreFn_nonlinearLikelihood_eq_vjp`.
- **Hybrid log-posterior, posterior measure & gradient**: `hybridUnnormLogPosterior`,
  `hasGradientAt_hybridUnnormLogPosterior`, `gradient_hybridUnnormLogPosterior`,
  `scoreFn_hybridPosterior_eq_gradient`, `scoreFn_hybridPosterior_eq`, `hybridPosteriorMeasure`,
  `condSmoothedJointDensity_nonlinearLikelihood_pos`,
  `isProbabilityMeasure_hybridPosteriorMeasure`, `integral_id_hybridPosteriorMeasure`.
- **ULA transition law, Monte Carlo mean & linear-Gaussian consistency**: `ulaStep`,
  `ulaTransitionLaw`, `ulaMonteCarloMean`, `ulaMonteCarloMean_const`,
  `ulaStep_linear_eq`, `ulaStep_linear_fixedPoint`, `integral_ulaStep_linear_eq`,
  `integral_ulaStep_linear_fixedPoint`, `witness_hybridSampling`.

## Source correspondence

- `main.tex`:
  - Appendix (, lines 1646–1663, `\eqref{eq:vjp}`):
    `nonlinearLogLikelihood`, `nonlinearLikelihood`, `log_nonlinearLikelihood_eq`,
    `hasGradientAt_nonlinearLogLikelihood`, `gradient_nonlinearLogLikelihood_eq_vjp`,
    `gradient_nonlinearLogLikelihood_matrix_vjp`, `scoreFn_nonlinearLikelihood_eq_vjp`.
  - Appendix (, lines 1669–1682): `hybridUnnormLogPosterior`,
    `hasGradientAt_hybridUnnormLogPosterior`, `gradient_hybridUnnormLogPosterior`,
    `scoreFn_hybridPosterior_eq_gradient`, `scoreFn_hybridPosterior_eq`, `hybridPosteriorMeasure`,
    `condSmoothedJointDensity_nonlinearLikelihood_pos`,
    `isProbabilityMeasure_hybridPosteriorMeasure`, `integral_id_hybridPosteriorMeasure`.
  - Appendix (, lines 1684–1707): `ulaStep`, `ulaTransitionLaw`,
    `ulaMonteCarloMean`, `ulaMonteCarloMean_const`, `ulaStep_linear_eq`,
    `ulaStep_linear_fixedPoint`, `integral_ulaStep_linear_eq`,
    `integral_ulaStep_linear_fixedPoint`, `witness_hybridSampling`.

## Formalization Notes

None.
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal RealInnerProductSpace Matrix Topology

namespace Papers.arxiv_2601_07095

/-! ### 1. Differentiable Nonlinear Observation Model and VJP Identity -/

section NonlinearLikelihoodAndVJP

/-- Unnormalized log-likelihood $-\frac{1}{2\sigma_n^2}\|\bm{y} - f(\bm{x})\|^2$ for the
nonlinear additive white Gaussian observation model $\bm{y} = f(\bm{x}) + \bm{n}$ with
$\bm{n} \sim \mathcal{N}(\bm{0}, \sigma_n^2 \bm{I}_M)$. -/
noncomputable def nonlinearLogLikelihood {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  -(2 * sigmaN2)⁻¹ * ‖y - f x‖ ^ 2

theorem nonlinearLogLikelihood_def {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    nonlinearLogLikelihood f sigmaN2 y = fun x ↦ -(2 * sigmaN2)⁻¹ * ‖y - f x‖ ^ 2 := by rfl

@[simp, grind =]
theorem nonlinearLogLikelihood_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    nonlinearLogLikelihood f sigmaN2 y x = -(2 * sigmaN2)⁻¹ * ‖y - f x‖ ^ 2 := by rfl

/-- Conditional Gaussian observation density
$p(\bm{y} \mid \bm{x}) = \mathcal{N}(\bm{y} \mid f(\bm{x}), \sigma_n^2 \bm{I}_M)$ for the
nonlinear model $\bm{y} = f(\bm{x}) + \bm{n}$. -/
noncomputable def nonlinearLikelihood {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  gaussKernel M sigmaN2 y (f x)

theorem nonlinearLikelihood_def {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) :
    nonlinearLikelihood f sigmaN2 y = fun x ↦ gaussKernel M sigmaN2 y (f x) := by rfl

@[simp, grind =]
theorem nonlinearLikelihood_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 : ℝ)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    nonlinearLikelihood f sigmaN2 y x = gaussKernel M sigmaN2 y (f x) := by rfl

/-- Exact log-likelihood decomposition for `0 < sigmaN2`:
$\log p(\bm{y} \mid \bm{x}) = -\frac{1}{2\sigma_n^2}\|\bm{y} - f(\bm{x})\|^2 -
\frac{M}{2}\log(2\pi\sigma_n^2)$. -/
theorem log_nonlinearLikelihood_eq {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) {sigmaN2 : ℝ} (hσ : 0 < sigmaN2)
    (y : EuclideanSpace ℝ (Fin M)) (x : EuclideanSpace ℝ (Fin N)) :
    Real.log (nonlinearLikelihood f sigmaN2 y x) =
      nonlinearLogLikelihood f sigmaN2 y x -
        ((M : ℝ) / 2) * Real.log (2 * Real.pi * sigmaN2) := by
  have h1 : 0 < (2 * Real.pi * sigmaN2) ^ (-(M : ℝ) / 2) := by positivity
  rw [nonlinearLikelihood_apply, gaussKernel_of_pos hσ, Real.log_mul h1.ne' (Real.exp_pos _).ne',
    Real.log_rpow (by positivity : 0 < 2 * Real.pi * sigmaN2), Real.log_exp,
    nonlinearLogLikelihood_apply]
  ring

/-- Vector-Jacobian product (VJP) gradient witness for `nonlinearLogLikelihood`: if `f` has
Fréchet derivative `J` at `x`, then `nonlinearLogLikelihood f sigmaN2 y` has gradient
$\sigma_n^{-2} J^\top (\bm{y} - f(\bm{x}))$ at `x`. -/
theorem hasGradientAt_nonlinearLogLikelihood {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    (sigmaN2 : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (fun u ↦ nonlinearLogLikelihood f sigmaN2 y u)
      (sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x)) x := by
  have hsub : HasFDerivAt (fun u ↦ y - f u) (-J) x := hf.const_sub y
  have hnorm : HasFDerivAt (fun u ↦ ‖y - f u‖ ^ 2)
      ((2 • innerSL ℝ (y - f x)).comp (-J)) x := hsub.norm_sq
  have hmul : HasFDerivAt (fun u ↦ nonlinearLogLikelihood f sigmaN2 y u)
      ((-(2 * sigmaN2)⁻¹) • ((2 • innerSL ℝ (y - f x)).comp (-J))) x := by
    simpa only [nonlinearLogLikelihood_apply] using hnorm.const_mul (-(2 * sigmaN2)⁻¹)
  have hdual : (-(2 * sigmaN2)⁻¹) • ((2 • innerSL ℝ (y - f x)).comp (-J)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x)) := by
    ext w
    simp only [smul_apply, ContinuousLinearMap.comp_apply, neg_apply, innerSL_apply_apply,
      smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply, map_smul,
      inner_neg_right, ContinuousLinearMap.adjoint_inner_left]
    by_cases hσ : sigmaN2 = 0
    · simp [hσ]
    · field_simp [hσ]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using (hmul.congr_fderiv hdual).hasGradientAt

/-- Vector-Jacobian product (VJP) identity (`\eqref{eq:vjp}`):
$\nabla_{\bm{x}} \log p(\bm{y} \mid \bm{x}) = \sigma_n^{-2} J^\top (\bm{y} - f(\bm{x}))$. -/
theorem gradient_nonlinearLogLikelihood_eq_vjp {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    (sigmaN2 : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    gradient (fun u ↦ nonlinearLogLikelihood f sigmaN2 y u) x =
      sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x) :=
  (hasGradientAt_nonlinearLogLikelihood hf sigmaN2 y).gradient

private lemma adjoint_toEuclideanLin_eq_transpose {M N : ℕ} (Jf : Matrix (Fin M) (Fin N) ℝ)
    (v : EuclideanSpace ℝ (Fin M)) :
    (ContinuousLinearMap.adjoint Jf.toEuclideanLin.toContinuousLinearMap) v =
      Jfᵀ.toEuclideanLin v := by
  refine ext_inner_right ℝ fun w ↦ ?_
  rw [ContinuousLinearMap.adjoint_inner_left, LinearMap.coe_toContinuousLinearMap',
    ← Matrix.conjTranspose_eq_transpose_of_trivial Jf,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← LinearMap.adjoint_inner_left]

/-- Matrix Jacobian specialization of the VJP gradient identity (`\eqref{eq:vjp}`): when the
Fréchet derivative of `f` at `x` is given by a matrix `Jf : Matrix (Fin M) (Fin N) ℝ`, the
likelihood gradient equals $\sigma_n^{-2} J_f^\top (\bm{y} - f(\bm{x}))$. -/
theorem gradient_nonlinearLogLikelihood_matrix_vjp {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {Jf : Matrix (Fin M) (Fin N) ℝ} {x : EuclideanSpace ℝ (Fin N)}
    (hf : HasFDerivAt f Jf.toEuclideanLin.toContinuousLinearMap x)
    (sigmaN2 : ℝ) (y : EuclideanSpace ℝ (Fin M)) :
    gradient (fun u ↦ nonlinearLogLikelihood f sigmaN2 y u) x =
      sigmaN2⁻¹ • Jfᵀ.toEuclideanLin (y - f x) := by
  rw [gradient_nonlinearLogLikelihood_eq_vjp hf sigmaN2 y, adjoint_toEuclideanLin_eq_transpose]

/-- Score function of `nonlinearLikelihood` coincides with the VJP gradient of
`nonlinearLogLikelihood` whenever `0 < sigmaN2`. -/
theorem scoreFn_nonlinearLikelihood_eq_vjp {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    {sigmaN2 : ℝ} (hσ : 0 < sigmaN2) (y : EuclideanSpace ℝ (Fin M)) :
    scoreFn (fun u ↦ nonlinearLikelihood f sigmaN2 y u) x =
      sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x) := by
  have heq : (fun u ↦ Real.log (nonlinearLikelihood f sigmaN2 y u)) =
      fun u ↦ nonlinearLogLikelihood f sigmaN2 y u -
        ((M : ℝ) / 2) * Real.log (2 * Real.pi * sigmaN2) :=
    funext fun u ↦ log_nonlinearLikelihood_eq f hσ y u
  rw [scoreFn_apply, heq]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    ((hasGradientAt_nonlinearLogLikelihood hf sigmaN2 y).hasFDerivAt.sub_const
      (((M : ℝ) / 2) * Real.log (2 * Real.pi * sigmaN2))).hasGradientAt.gradient

end NonlinearLikelihoodAndVJP

/-! ### 2. Hybrid Unnormalized Log-Posterior, Posterior Measure, and Gradient -/

section HybridPosterior

/-- Unnormalized log-posterior
$\log p(\bm{y} \mid \bm{x}) - \frac{1}{2v_{\mathrm{in}}}\|\bm{x} - \bm{x}_{\mathrm{in}}\|^2$
(up to $\bm{x}$-independent constants) for Module A given Gaussian input $\bm{x}_{\mathrm{in}}$
and observation $\bm{y}$. -/
noncomputable def hybridUnnormLogPosterior {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) : ℝ :=
  nonlinearLogLikelihood f sigmaN2 y x - (2 * vIn)⁻¹ * ‖x - xIn‖ ^ 2

theorem hybridUnnormLogPosterior_def {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    hybridUnnormLogPosterior f sigmaN2 vIn xIn y =
      fun x ↦ nonlinearLogLikelihood f sigmaN2 y x - (2 * vIn)⁻¹ * ‖x - xIn‖ ^ 2 := by rfl

@[simp, grind =]
theorem hybridUnnormLogPosterior_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (x : EuclideanSpace ℝ (Fin N)) :
    hybridUnnormLogPosterior f sigmaN2 vIn xIn y x =
      nonlinearLogLikelihood f sigmaN2 y x - (2 * vIn)⁻¹ * ‖x - xIn‖ ^ 2 := by rfl

private lemma hasGradientAt_half_inv_norm_sq {N : ℕ} (vIn : ℝ)
    (xIn x : EuclideanSpace ℝ (Fin N)) :
    HasGradientAt (fun u ↦ (2 * vIn)⁻¹ * ‖u - xIn‖ ^ 2) (vIn⁻¹ • (x - xIn)) x := by
  have hsub : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ u - xIn)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin N))) x := (hasFDerivAt_id x).sub_const xIn
  have hnorm : HasFDerivAt (fun u : EuclideanSpace ℝ (Fin N) ↦ ‖u - xIn‖ ^ 2)
      (2 • innerSL ℝ (x - xIn)) x := by
    simpa only [ContinuousLinearMap.comp_id] using hsub.norm_sq
  have hmul := hnorm.const_mul (2 * vIn)⁻¹
  have hdual : (2 * vIn)⁻¹ • (2 • innerSL ℝ (x - xIn)) =
      InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N)) (vIn⁻¹ • (x - xIn)) := by
    ext w
    simp only [smul_apply, innerSL_apply_apply, smul_eq_mul, nsmul_eq_mul,
      Nat.cast_ofNat, InnerProductSpace.toDual_apply_apply, map_smul]
    by_cases hv : vIn = 0
    · simp [hv]
    · field_simp [hv]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using (hmul.congr_fderiv hdual).hasGradientAt

/-- Exact Fréchet gradient witness for the unnormalized log-posterior
$\nabla_{\bm{x}} \log p(\bm{x} \mid \bm{x}_{\mathrm{in}}, \bm{y}) =
\sigma_n^{-2} J^\top (\bm{y} - f(\bm{x})) - v_{\mathrm{in}}^{-1}(\bm{x} - \bm{x}_{\mathrm{in}})$.
-/
theorem hasGradientAt_hybridUnnormLogPosterior {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    (sigmaN2 vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    HasGradientAt (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u)
      (sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x) - vIn⁻¹ • (x - xIn)) x := by
  have hsub : HasFDerivAt (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin N))
        (sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x) - vIn⁻¹ • (x - xIn))) x :=
    ((hasGradientAt_nonlinearLogLikelihood hf sigmaN2 y).hasFDerivAt.fun_sub
      (hasGradientAt_half_inv_norm_sq vIn xIn x).hasFDerivAt).congr_fderiv (map_sub _ _ _).symm
  simpa only [LinearIsometryEquiv.symm_apply_apply] using hsub.hasGradientAt

/-- Exact gradient formula for the hybrid unnormalized log-posterior:
$\nabla_{\bm{x}} \log p(\bm{x} \mid \bm{x}_{\mathrm{in}}, \bm{y}) =
\sigma_n^{-2} J^\top (\bm{y} - f(\bm{x})) - v_{\mathrm{in}}^{-1}(\bm{x} - \bm{x}_{\mathrm{in}})$.
-/
theorem gradient_hybridUnnormLogPosterior {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)}
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    (sigmaN2 vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) x =
      sigmaN2⁻¹ • (ContinuousLinearMap.adjoint J) (y - f x) - vIn⁻¹ • (x - xIn) :=
  (hasGradientAt_hybridUnnormLogPosterior hf sigmaN2 vIn xIn y).gradient

/-- Posterior target measure $p(\bm{x} \mid \bm{x}_{\mathrm{in}}, \bm{y}) \propto
p(\bm{y} \mid \bm{x}) \mathcal{N}(\bm{x}_{\mathrm{in}} \mid \bm{x}, v_{\mathrm{in}} \bm{I}_N)$
with respect to Lebesgue measure `volume` for Module A. -/
noncomputable def hybridPosteriorMeasure {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    Measure (EuclideanSpace ℝ (Fin N)) :=
  condPosteriorMeasure volume (nonlinearLikelihood f sigmaN2 y) vIn xIn

theorem hybridPosteriorMeasure_def {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    hybridPosteriorMeasure f sigmaN2 vIn xIn y =
      condPosteriorMeasure volume (nonlinearLikelihood f sigmaN2 y) vIn xIn := by rfl

@[simp, grind =]
theorem hybridPosteriorMeasure_apply {M N : ℕ}
    (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)) (sigmaN2 vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    hybridPosteriorMeasure f sigmaN2 vIn xIn y =
      condPosteriorMeasure volume (nonlinearLikelihood f sigmaN2 y) vIn xIn := by rfl

private lemma continuous_gaussKernel_second {K : ℕ} (v : ℝ) (u : EuclideanSpace ℝ (Fin K)) :
    Continuous (fun w ↦ gaussKernel K v u w) := by
  simp only [gaussKernel_def]
  exact (InformationTheory.contDiff_isotropicGaussianPDF v (k := 0)).continuous.comp
    (continuous_const.sub continuous_id)

private lemma integrable_gaussKernel_volume {N : ℕ} (vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) :
    Integrable (fun x ↦ gaussKernel N vIn xIn x) volume := by
  refine ((InformationTheory.integrable_isotropicGaussianPDF vIn).comp_sub_right xIn).congr
    (ae_of_all volume fun x ↦ ?_)
  dsimp only
  rw [← gaussKernel_apply N vIn x xIn, gaussKernel_symm]

private lemma integrable_gaussKernel_mul_nonlinearLikelihood {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf : Continuous f)
    {sigmaN2 : ℝ} (hσ : 0 < sigmaN2) (vIn : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    Integrable (fun x ↦ gaussKernel N vIn xIn x * nonlinearLikelihood f sigmaN2 y x) volume := by
  let C : ℝ := (2 * Real.pi * sigmaN2) ^ (-(M : ℝ) / 2)
  have hlik_meas : Measurable (nonlinearLikelihood f sigmaN2 y) :=
    ((continuous_gaussKernel_second sigmaN2 y).comp hf).measurable
  have hgauss_meas : Measurable (fun x ↦ gaussKernel N vIn xIn x) :=
    (continuous_gaussKernel_second vIn xIn).measurable
  refine ((integrable_gaussKernel_volume vIn xIn).const_mul C).mono'
    (hgauss_meas.mul hlik_meas).aestronglyMeasurable (ae_of_all volume fun x ↦ ?_)
  have hle : nonlinearLikelihood f sigmaN2 y x ≤ C := by
    rw [nonlinearLikelihood_apply, gaussKernel_of_pos hσ]
    exact (mul_le_mul_of_nonneg_left (Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))) (by positivity)).trans_eq (mul_one _)
  have hnn : 0 ≤ nonlinearLikelihood f sigmaN2 y x := gaussKernel_nonneg sigmaN2 y (f x)
  rw [Real.norm_of_nonneg (mul_nonneg (gaussKernel_nonneg vIn xIn x) hnn), mul_comm C]
  exact mul_le_mul_of_nonneg_left hle (gaussKernel_nonneg vIn xIn x)

/-- Strictly positive normalizing joint density
$p(\bm{x}_{\mathrm{in}}, \bm{y}) = \int p(\bm{x}_{\mathrm{in}} \mid \bm{x})
p(\bm{y} \mid \bm{x})\,\mathrm{d}\bm{x} > 0$ for any continuous `f`, `0 < sigmaN2`, and
`0 < vIn`. -/
theorem condSmoothedJointDensity_nonlinearLikelihood_pos {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf : Continuous f)
    {sigmaN2 vIn : ℝ} (hσ : 0 < sigmaN2) (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    0 < condSmoothedJointDensity volume (nonlinearLikelihood f sigmaN2 y) vIn xIn := by
  have hint := integrable_gaussKernel_mul_nonlinearLikelihood hf hσ vIn xIn y
  have hsupp : Function.support
      (fun x ↦ gaussKernel N vIn xIn x * nonlinearLikelihood f sigmaN2 y x) = Set.univ :=
    Set.eq_univ_iff_forall.mpr fun x ↦
      mul_ne_zero (gaussKernel_pos hv xIn x).ne' (gaussKernel_pos hσ y (f x)).ne'
  have hnn : ∀ᵐ x ∂volume, 0 ≤ gaussKernel N vIn xIn x * nonlinearLikelihood f sigmaN2 y x :=
    ae_of_all volume fun x ↦
      mul_nonneg (gaussKernel_nonneg vIn xIn x) (gaussKernel_nonneg sigmaN2 y (f x))
  rw [condSmoothedJointDensity_apply, integral_pos_iff_support_of_nonneg_ae hnn hint, hsupp]
  exact isOpen_univ.measure_pos volume Set.univ_nonempty

/-- `hybridPosteriorMeasure f sigmaN2 vIn xIn y` is a genuine probability measure on
`EuclideanSpace ℝ (Fin N)` for any continuous `f`, `0 < sigmaN2`, and `0 < vIn`. -/
theorem isProbabilityMeasure_hybridPosteriorMeasure {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf : Continuous f)
    {sigmaN2 vIn : ℝ} (hσ : 0 < sigmaN2) (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    IsProbabilityMeasure (hybridPosteriorMeasure f sigmaN2 vIn xIn y) := by
  have hint := integrable_gaussKernel_mul_nonlinearLikelihood hf hσ vIn xIn y
  have hpos := condSmoothedJointDensity_nonlinearLikelihood_pos hf hσ hv xIn y
  refine ⟨?_⟩
  rw [hybridPosteriorMeasure_apply, condPosteriorMeasure_apply, smul_apply, smul_eq_mul,
    withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all volume fun x ↦
      mul_nonneg (gaussKernel_nonneg vIn xIn x) (gaussKernel_nonneg sigmaN2 y (f x))),
    ← condSmoothedJointDensity_apply, ← ENNReal.ofReal_mul (inv_nonneg.mpr hpos.le),
    inv_mul_cancel₀ hpos.ne', ENNReal.ofReal_one]

/-- Posterior expectation under `hybridPosteriorMeasure` equals `condSmoothedPosteriorMean`
with respect to Lebesgue measure `volume`. -/
theorem integral_id_hybridPosteriorMeasure {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf : Continuous f)
    (sigmaN2 vIn : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ∫ x, x ∂(hybridPosteriorMeasure f sigmaN2 vIn xIn y) =
      condSmoothedPosteriorMean volume (nonlinearLikelihood f sigmaN2 y) vIn xIn :=
  integral_id_condPosteriorMeasure volume
    ((continuous_gaussKernel_second sigmaN2 y).comp hf).measurable
    (fun x ↦ gaussKernel_nonneg sigmaN2 y (f x)) vIn xIn

/-- Score of the normalized Bayesian posterior density
$p(\bm{x} \mid \bm{x}_{\mathrm{in}}, \bm{y})$ equals the gradient of
`hybridUnnormLogPosterior`. -/
theorem scoreFn_hybridPosterior_eq_gradient {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf_cont : Continuous f)
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    {sigmaN2 vIn : ℝ} (hσ : 0 < sigmaN2) (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    scoreFn (fun u ↦
        (condSmoothedJointDensity volume (nonlinearLikelihood f sigmaN2 y) vIn xIn)⁻¹ *
          (gaussKernel N vIn xIn u * nonlinearLikelihood f sigmaN2 y u)) x =
      gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) x := by
  let Z := condSmoothedJointDensity volume (nonlinearLikelihood f sigmaN2 y) vIn xIn
  have hZ : 0 < Z := condSmoothedJointDensity_nonlinearLikelihood_pos hf_cont hσ hv xIn y
  let C : ℝ := Real.log Z + ((N : ℝ) / 2) * Real.log (2 * Real.pi * vIn) +
    ((M : ℝ) / 2) * Real.log (2 * Real.pi * sigmaN2)
  have heq : (fun u ↦ Real.log (Z⁻¹ * (gaussKernel N vIn xIn u *
      nonlinearLikelihood f sigmaN2 y u))) =
      fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u - C := by
    ext u
    have hg_pos : 0 < gaussKernel N vIn xIn u := gaussKernel_pos hv xIn u
    have hl_pos : 0 < nonlinearLikelihood f sigmaN2 y u := gaussKernel_pos hσ y (f u)
    have hlog_g : Real.log (gaussKernel N vIn xIn u) = -(2 * vIn)⁻¹ * ‖u - xIn‖ ^ 2 -
        ((N : ℝ) / 2) * Real.log (2 * Real.pi * vIn) := by
      have h1 : 0 < (2 * Real.pi * vIn) ^ (-(N : ℝ) / 2) := by positivity
      rw [gaussKernel_of_pos hv, Real.log_mul h1.ne' (Real.exp_pos _).ne',
        Real.log_rpow (by positivity : 0 < 2 * Real.pi * vIn), Real.log_exp, norm_sub_rev]
      ring
    rw [Real.log_mul (inv_ne_zero hZ.ne') (mul_pos hg_pos hl_pos).ne', Real.log_inv,
      Real.log_mul hg_pos.ne' hl_pos.ne', hlog_g, log_nonlinearLikelihood_eq f hσ y u,
      hybridUnnormLogPosterior_apply]
    simp only [C]; ring
  rw [scoreFn_apply, heq, gradient_hybridUnnormLogPosterior hf sigmaN2 vIn xIn y]
  simpa only [LinearIsometryEquiv.symm_apply_apply] using
    ((hasGradientAt_hybridUnnormLogPosterior hf sigmaN2 vIn xIn y).hasFDerivAt.sub_const C
      ).hasGradientAt.gradient

/-- Exact posterior score decomposition (, line 1679):
$\nabla_{\bm{x}} \log p(\bm{x} \mid \bm{x}_{\mathrm{in}}, \bm{y}) =
\nabla_{\bm{x}} \log p(\bm{y} \mid \bm{x}) -
\frac{\bm{x} - \bm{x}_{\mathrm{in}}}{v_{\mathrm{in}}}$. -/
theorem scoreFn_hybridPosterior_eq {M N : ℕ}
    {f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M)} (hf_cont : Continuous f)
    {J : EuclideanSpace ℝ (Fin N) →L[ℝ] EuclideanSpace ℝ (Fin M)}
    {x : EuclideanSpace ℝ (Fin N)} (hf : HasFDerivAt f J x)
    {sigmaN2 vIn : ℝ} (hσ : 0 < sigmaN2) (hv : 0 < vIn)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    scoreFn (fun u ↦
        (condSmoothedJointDensity volume (nonlinearLikelihood f sigmaN2 y) vIn xIn)⁻¹ *
          (gaussKernel N vIn xIn u * nonlinearLikelihood f sigmaN2 y u)) x =
      scoreFn (fun u ↦ nonlinearLikelihood f sigmaN2 y u) x - vIn⁻¹ • (x - xIn) := by
  rw [scoreFn_hybridPosterior_eq_gradient hf_cont hf hσ hv xIn y,
    gradient_hybridUnnormLogPosterior hf sigmaN2 vIn xIn y,
    scoreFn_nonlinearLikelihood_eq_vjp hf hσ y]

end HybridPosterior

/-! ### 3. Unadjusted Langevin Algorithm, Monte Carlo Mean, and Linear Consistency -/

section LangevinAndLinearConsistency

/-- One step of the Unadjusted Langevin Algorithm (ULA) with step size `delta` and noise
vector `zk`:
$\bm{x}^{(k+1)} = \bm{x}^{(k)} + \delta \nabla_{\bm{x}} \log p(\bm{x}^{(k)} \mid
\bm{x}_{\mathrm{in}}, \bm{y}) + \sqrt{2\delta}\,\bm{z}^{(k)}$. -/
noncomputable def ulaStep {M N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (sigmaN2 vIn delta : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk zk : EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  xk + delta • gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) xk +
    Real.sqrt (2 * delta) • zk

theorem ulaStep_def {M N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (sigmaN2 vIn delta : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk : EuclideanSpace ℝ (Fin N)) :
    ulaStep f sigmaN2 vIn delta xIn y xk = fun zk ↦
      xk + delta • gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) xk +
        Real.sqrt (2 * delta) • zk := by rfl

@[simp, grind =]
theorem ulaStep_apply {M N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (sigmaN2 vIn delta : ℝ) (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk zk : EuclideanSpace ℝ (Fin N)) :
    ulaStep f sigmaN2 vIn delta xIn y xk zk =
      xk + delta • gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) xk +
        Real.sqrt (2 * delta) • zk := by rfl

/-- Exact Gaussian transition kernel law of one ULA step driven by
$\bm{z}^{(k)} \sim \mathcal{N}(\bm{0}, \bm{I}_N)$ for `0 ≤ delta`: the pushforward law is
$\mathcal{N}(\bm{x}^{(k)} + \delta \nabla \log p(\bm{x}^{(k)} \mid \bm{x}_{\mathrm{in}}, \bm{y}),
2\delta \bm{I}_N)$. -/
theorem ulaTransitionLaw {M N : ℕ} (f : EuclideanSpace ℝ (Fin N) → EuclideanSpace ℝ (Fin M))
    (sigmaN2 vIn : ℝ) {delta : ℝ} (hδ : 0 ≤ delta) (xIn : EuclideanSpace ℝ (Fin N))
    (y : EuclideanSpace ℝ (Fin M)) (xk : EuclideanSpace ℝ (Fin N)) :
    (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)).map
        (fun zk ↦ ulaStep f sigmaN2 vIn delta xIn y xk zk) =
      ProbabilityTheory.multivariateGaussian
        (xk + delta • gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) xk)
        ((2 * delta) • (1 : Matrix (Fin N) (Fin N) ℝ)) := by
  let m := xk + delta • gradient (fun u ↦ hybridUnnormLogPosterior f sigmaN2 vIn xIn y u) xk
  simpa only [ulaStep_apply, smul_zero, add_zero, Real.sq_sqrt (by linarith : 0 ≤ 2 * delta)]
    using TauCeti.Probability.map_add_smul_multivariateGaussian (0 : EuclideanSpace ℝ (Fin N))
      (Matrix.PosSemidef.one (R := ℝ) (n := Fin N)) m (Real.sqrt (2 * delta))

/-- Monte Carlo empirical average $\frac{1}{K} \sum_{k=1}^K \bm{x}^{(k)}$ approximating the
posterior expectation $\bm{x}_{\mathrm{post}} = \mathbb{E}[\bm{X} \mid \bm{x}_{\mathrm{in}},
\bm{y}]$. -/
noncomputable def ulaMonteCarloMean {N : ℕ} (K : ℕ)
    (xs : Fin K → EuclideanSpace ℝ (Fin N)) : EuclideanSpace ℝ (Fin N) :=
  (K : ℝ)⁻¹ • ∑ k : Fin K, xs k

theorem ulaMonteCarloMean_def {N : ℕ} (K : ℕ) :
    ulaMonteCarloMean (N := N) K = fun xs ↦ (K : ℝ)⁻¹ • ∑ k : Fin K, xs k := by rfl

@[simp, grind =]
theorem ulaMonteCarloMean_apply {N : ℕ} (K : ℕ) (xs : Fin K → EuclideanSpace ℝ (Fin N)) :
    ulaMonteCarloMean K xs = (K : ℝ)⁻¹ • ∑ k : Fin K, xs k := by rfl

/-- Constant-sample consistency of `ulaMonteCarloMean` for `0 < K`. -/
theorem ulaMonteCarloMean_const {N K : ℕ} (hK : 0 < K) (c : EuclideanSpace ℝ (Fin N)) :
    ulaMonteCarloMean K (fun _ ↦ c) = c := by
  rw [ulaMonteCarloMean_apply, Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ K c,
    smul_smul, inv_mul_cancel₀ (Nat.cast_pos.mpr hK).ne', one_smul]

private lemma posDef_lmmsePrecision {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2) :
    (lmmsePrecision A vIn sigmaN2).PosDef := by
  have heq : lmmsePrecision A vIn sigmaN2 =
      sigmaN2⁻¹ • ridgePrecision A (fun _ ↦ sigmaN2 * vIn⁻¹) := by
    ext i j
    simp only [lmmsePrecision_apply, ridgePrecision_apply, Matrix.add_apply, Matrix.smul_apply,
      Matrix.one_apply, Matrix.diagonal_apply, smul_eq_mul]
    split_ifs with h
    · subst h; field_simp [hσ.ne', hv.ne']; ring
    · simp
  rw [heq]
  exact (posDef_ridgePrecision A (fun _ ↦ mul_pos hσ (inv_pos.mpr hv))).smul (inv_pos.mpr hσ)

private lemma lmmsePrecision_mul_lmmseEstimator {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    (lmmsePrecision A vIn sigmaN2).toEuclideanLin (lmmseEstimator A vIn sigmaN2 xIn y) =
      vIn⁻¹ • xIn + sigmaN2⁻¹ • Aᵀ.toEuclideanLin y := by
  have hmul : lmmsePrecision A vIn sigmaN2 * lmmsePosteriorCov A vIn sigmaN2 = 1 := by
    rw [lmmsePosteriorCov_apply]
    exact (lmmsePrecision A vIn sigmaN2).mul_nonsing_inv
      (isUnit_iff_ne_zero.mpr (posDef_lmmsePrecision A hv hσ).det_pos.ne')
  rw [lmmseEstimator_apply, ← LinearMap.comp_apply,
    ← Matrix.toLpLin_mul 2 2 2 (lmmsePrecision A vIn sigmaN2) (lmmsePosteriorCov A vIn sigmaN2),
    hmul, Matrix.toLpLin_one, LinearMap.id_apply]

private lemma gradient_hybridUnnormLogPosterior_linear_eq {M N : ℕ}
    (A : Matrix (Fin M) (Fin N) ℝ) {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk : EuclideanSpace ℝ (Fin N)) :
    gradient (fun u ↦ hybridUnnormLogPosterior (fun v ↦ A.toEuclideanLin v) sigmaN2 vIn xIn y u)
        xk =
      -((lmmsePrecision A vIn sigmaN2).toEuclideanLin
        (xk - lmmseEstimator A vIn sigmaN2 xIn y)) := by
  let L := A.toEuclideanLin.toContinuousLinearMap
  have hgrad := gradient_hybridUnnormLogPosterior (L.hasFDerivAt (x := xk)) sigmaN2 vIn xIn y
  have hadj : ContinuousLinearMap.adjoint L (y - L xk) =
      Aᵀ.toEuclideanLin (y - A.toEuclideanLin xk) := by
    simpa only [L, LinearMap.coe_toContinuousLinearMap'] using
      adjoint_toEuclideanLin_eq_transpose A (y - A.toEuclideanLin xk)
  change gradient (fun u ↦ hybridUnnormLogPosterior L sigmaN2 vIn xIn y u) xk = _
  rw [hgrad, hadj]
  have hP_sub : (lmmsePrecision A vIn sigmaN2).toEuclideanLin
      (xk - lmmseEstimator A vIn sigmaN2 xIn y) =
      (vIn⁻¹ • xk + sigmaN2⁻¹ • Aᵀ.toEuclideanLin (A.toEuclideanLin xk)) -
        (vIn⁻¹ • xIn + sigmaN2⁻¹ • Aᵀ.toEuclideanLin y) := by
    rw [map_sub, lmmsePrecision_mul_lmmseEstimator A hv hσ xIn y]
    congr 1
    rw [lmmsePrecision_apply, map_add, LinearMap.add_apply, map_smul, map_smul,
      LinearMap.smul_apply, LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply,
      Matrix.toLpLin_mul 2 2 2 Aᵀ A, LinearMap.comp_apply]
  rw [hP_sub]
  simp only [map_sub, smul_sub]
  abel

/-- Linear-Gaussian ULA consistency: when $f(\bm{x}) = \bm{A}\bm{x}$ and
$v_{\mathrm{in}}, \sigma_n^2 > 0$, one ULA step expresses the iterate residual around the exact
Wiener/LMMSE estimator $\hat{\bm{x}}_{\mathrm{LMMSE}}$ via the contraction factor
$\bm{I}_N - \delta \bm{\Sigma}_{\mathrm{post}}^{-1}$. -/
theorem ulaStep_linear_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2) (delta : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk zk : EuclideanSpace ℝ (Fin N)) :
    ulaStep (fun u ↦ A.toEuclideanLin u) sigmaN2 vIn delta xIn y xk zk =
      lmmseEstimator A vIn sigmaN2 xIn y +
        (1 - delta • lmmsePrecision A vIn sigmaN2).toEuclideanLin
          (xk - lmmseEstimator A vIn sigmaN2 xIn y) +
        Real.sqrt (2 * delta) • zk := by
  rw [ulaStep_apply, gradient_hybridUnnormLogPosterior_linear_eq A hv hσ xIn y xk,
    map_sub Matrix.toEuclideanLin, map_smul Matrix.toEuclideanLin, LinearMap.sub_apply,
    LinearMap.smul_apply, Matrix.toLpLin_one, LinearMap.id_apply, smul_neg]
  abel

/-- `lmmseEstimator A vIn sigmaN2 xIn y` is the exact fixed point of the deterministic ULA
update (`zk = 0`) in the linear-Gaussian model $f(\bm{x}) = \bm{A}\bm{x}$. -/
theorem ulaStep_linear_fixedPoint {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2) (delta : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ulaStep (fun u ↦ A.toEuclideanLin u) sigmaN2 vIn delta xIn y
        (lmmseEstimator A vIn sigmaN2 xIn y) 0 =
      lmmseEstimator A vIn sigmaN2 xIn y := by
  rw [ulaStep_linear_eq A hv hσ delta xIn y, sub_self, map_zero, smul_zero, add_zero, add_zero]

/-- Exact expected one-step ULA mean recursion in the linear-Gaussian model
$f(\bm{x}) = \bm{A}\bm{x}$ under $\bm{z}_k \sim \mathcal{N}(\bm{0}, \bm{I}_N)$. -/
theorem integral_ulaStep_linear_eq {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2) (delta : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M))
    (xk : EuclideanSpace ℝ (Fin N)) :
    ∫ zk, ulaStep (fun u ↦ A.toEuclideanLin u) sigmaN2 vIn delta xIn y xk zk
        ∂(ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) =
      lmmseEstimator A vIn sigmaN2 xIn y +
        (1 - delta • lmmsePrecision A vIn sigmaN2).toEuclideanLin
          (xk - lmmseEstimator A vIn sigmaN2 xIn y) := by
  let m := lmmseEstimator A vIn sigmaN2 xIn y +
    (1 - delta • lmmsePrecision A vIn sigmaN2).toEuclideanLin
      (xk - lmmseEstimator A vIn sigmaN2 xIn y)
  have hpt : (fun zk ↦ ulaStep (fun u ↦ A.toEuclideanLin u) sigmaN2 vIn delta xIn y xk zk) =
      fun zk ↦ m + Real.sqrt (2 * delta) • zk :=
    funext fun zk ↦ ulaStep_linear_eq A hv hσ delta xIn y xk zk
  have hint : Integrable (fun zk : EuclideanSpace ℝ (Fin N) ↦ Real.sqrt (2 * delta) • zk)
      (ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) :=
    Integrable.smul (Real.sqrt (2 * delta)) IsGaussian.integrable_id
  rw [hpt, integral_add (integrable_const m) hint, integral_const, Measure.real_def,
    measure_univ, ENNReal.toReal_one, one_smul, integral_smul,
    integral_id_multivariateGaussian, smul_zero, add_zero]

/-- Fixed-point property of the ULA mean recursion at `lmmseEstimator A vIn sigmaN2 xIn y`. -/
theorem integral_ulaStep_linear_fixedPoint {M N : ℕ} (A : Matrix (Fin M) (Fin N) ℝ)
    {vIn sigmaN2 : ℝ} (hv : 0 < vIn) (hσ : 0 < sigmaN2) (delta : ℝ)
    (xIn : EuclideanSpace ℝ (Fin N)) (y : EuclideanSpace ℝ (Fin M)) :
    ∫ zk, ulaStep (fun u ↦ A.toEuclideanLin u) sigmaN2 vIn delta xIn y
        (lmmseEstimator A vIn sigmaN2 xIn y) zk
        ∂(ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin N) (Fin N) ℝ)) =
      lmmseEstimator A vIn sigmaN2 xIn y := by
  rw [integral_ulaStep_linear_eq A hv hσ delta xIn y, sub_self, map_zero, add_zero]

end LangevinAndLinearConsistency

/-! ### 4. Non-Vacuity Witness (`N = 2, M = 1`, Nonlinear `f`) -/

section Witness

/-- Concrete non-vacuity witness on `N = 2`, `M = 1` with nonlinear forward map
$f(\bm{x}) = \|\bm{x}\|^2 \bm{e}_0$: non-linearity of `f`, strict positivity of the normalizing
joint density, genuine probability-measure posterior, explicit nonzero log-posterior VJP gradient,
and Gaussian ULA transition law all hold jointly. -/
theorem witness_hybridSampling :
    let e₀ : EuclideanSpace ℝ (Fin 1) := EuclideanSpace.single 0 1
    let f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 1) := fun x ↦ (‖x‖ ^ 2) • e₀
    let xIn : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let y : EuclideanSpace ℝ (Fin 1) := (3 : ℝ) • e₀
    let xk : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 1]
    (f ((2 : ℝ) • xIn) ≠ (2 : ℝ) • f xIn) ∧
      (0 < condSmoothedJointDensity volume (nonlinearLikelihood f 1 y) 1 xIn) ∧
      IsProbabilityMeasure (hybridPosteriorMeasure f 1 1 xIn y) ∧
      (gradient (fun u ↦ hybridUnnormLogPosterior f 1 1 xIn y u) xk =
        (2 : ℝ) • xk - (xk - xIn)) ∧
      ((ProbabilityTheory.multivariateGaussian 0 (1 : Matrix (Fin 2) (Fin 2) ℝ)).map
          (fun zk ↦ ulaStep f 1 1 (1 / 2) xIn y xk zk) =
        ProbabilityTheory.multivariateGaussian
          (xk + (1 / 2 : ℝ) • ((2 : ℝ) • xk - (xk - xIn)))
          ((1 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
  intro e₀ f xIn y xk
  have hf_cont : Continuous f := (continuous_norm.pow 2).smul continuous_const
  have hf_nl : f ((2 : ℝ) • xIn) ≠ (2 : ℝ) • f xIn := by
    intro h
    have hn := congr_arg (fun v : EuclideanSpace ℝ (Fin 1) ↦ ‖v‖) h
    simp only [f, norm_smul, Real.norm_eq_abs, show ‖e₀‖ = 1 by simp [e₀],
      show ‖xIn‖ = 1 by simp [xIn], mul_one] at hn
    norm_num at hn
  let J : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 1) :=
    (2 • innerSL ℝ xk).smulRight e₀
  have hxk_sq : ‖xk‖ ^ 2 = 2 := by
    rw [PiLp.norm_sq_eq_of_L2]; simp [xk, Fin.sum_univ_two]; norm_num
  have hadj : ContinuousLinearMap.adjoint J (y - f xk) = (2 : ℝ) • xk := by
    refine ext_inner_right ℝ fun w ↦ ?_
    rw [ContinuousLinearMap.adjoint_inner_left]
    simp only [J, ContinuousLinearMap.smulRight_apply, smul_apply, innerSL_apply_apply,
      nsmul_eq_mul, Nat.cast_ofNat, f, hxk_sq, y]
    rw [← sub_smul, show (3 : ℝ) - 2 = 1 by norm_num, one_smul, real_inner_smul_right,
      real_inner_smul_left]
    simp only [e₀, EuclideanSpace.inner_single_left, PiLp.single_apply, starRingEnd_apply,
      star_trivial, ↓reduceIte]
    ring
  have hgrad : gradient (fun u ↦ hybridUnnormLogPosterior f 1 1 xIn y u) xk =
      (2 : ℝ) • xk - (xk - xIn) := by
    rw [gradient_hybridUnnormLogPosterior
      ((hasStrictFDerivAt_norm_sq xk).hasFDerivAt.smul_const e₀) 1 1 xIn y, hadj,
      inv_one, one_smul, one_smul]
  have hlaw := ulaTransitionLaw f 1 1 (by norm_num : (0 : ℝ) ≤ 1 / 2) xIn y xk
  rw [hgrad, show 2 * (1 / 2 : ℝ) = 1 by norm_num] at hlaw
  exact ⟨hf_nl, condSmoothedJointDensity_nonlinearLikelihood_pos hf_cont one_pos one_pos xIn y,
    isProbabilityMeasure_hybridPosteriorMeasure hf_cont one_pos one_pos xIn y, hgrad, hlaw⟩

end Witness

end Papers.arxiv_2601_07095
