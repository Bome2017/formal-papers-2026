module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anming Gu, Kevin Tian, Hubert Yang, Yusong
   Zhu, "The Tractability Landscape of Sampling with Inexact Scores", arXiv:2607.19004 (v1),
   https://arxiv.org/abs/2607.19004. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.Convex.Strong
public import Mathlib.MeasureTheory.Measure.TotalVariation.Basic
public import TauCeti.Probability.Concentration.Poincare.LogSobolev
public import TauCeti.Probability.Distributions.Gaussian.Density

import PaperLib.Probability.LogSobolev.Gaussian
import Mathlib.Analysis.Convex.Integral
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Function.LpSpace.Complete
import TauCeti.MeasureTheory.Measure.TotalVariation.Basic
import TauCeti.Probability.Distributions.Gaussian.Smooth

/-!
# Preliminaries: Scores, Log-Smoothness, Strong Log-Concavity, and Score Error Models

This module formalizes Section 1 (*Introduction* and *Preliminaries*) of
*The Tractability Landscape of Sampling with Inexact Scores* (`arXiv:2607.19004v1`):

1. **Canonical Lebesgue densities, negative log-densities, and true scores**:
   `densityOf`, `negLogDensity`, and `trueScore` ($\mathbf{s}_\pi := \nabla \log \pi$) on any
   finite-dimensional real inner product space $E$ (specializing to $\mathbb{R}$ and
   $\mathbb{R}^d = \mathrm{EuclideanSpace}\ \mathbb{R}\ (\mathrm{Fin}\ d)$), together with exact
   characterizations for continuous Lebesgue densities and closed-form evaluations for univariate
   Gaussian distributions $\mathcal{N}(m, 1)$ (`ProbabilityTheory.gaussianReal m 1`) and
   multivariate isotropic Gaussian distributions $\mathcal{N}(\mathbf{m}, I_d)$
   (`ProbabilityTheory.multivariateGaussian m 1`).
2. **$L$-log-smoothness, $\mu$-strong log-concavity, and $\mu$-LSI**:
   `IsLogSmooth`, `IsStronglyLogConcave`, and `MeasureTheory.Measure.LogSobolevInequality`, along
   with equivalence to Lipschitzness of the true score (`IsLogSmooth.lipschitzWith_trueScore`) and
   verification that $\mathcal{N}(m, 1)$ and $\mathcal{N}(\mathbf{m}, I_d)$ are $1$-log-smooth,
   $1$-strongly log-concave, and satisfy $1$-LSI.
3. **Total variation distance**:
   `totalVariation` ($\mathsf{TV}(\mu, \pi) = \frac{1}{2}\,\mathrm{tvDist}(\mu, \pi)$), its
   $L^1$ density representation $\frac{1}{2} \int |\mu(\mathbf{x}) - \pi(\mathbf{x})|\,\mathrm{d}
   \mathbf{x}$, metric properties, eventwise lower bound
   $|\mu(A) - \pi(A)| \le \mathsf{TV}(\mu, \pi)$, and pointwise-minimum overlap formula
   $\int \min(\mu(\mathbf{x}), \pi(\mathbf{x}))\,\mathrm{d}\mathbf{x} = 1 - \mathsf{TV}(\mu, \pi)$.
4. **Score error definitions and relations**:
   - **Definition 1 (`\label{def:lp_error}`)**: `SatisfiesLpError` ($\varepsilon$-$L^p$ error),
   - **Definition 2 (`\label{def:mgf_error}`)**: `SatisfiesMGFError`
     ($\varepsilon$-$(\beta, r)$-MGF error),
   - **Lemma 1 (`\label{lem:mgf_to_lp}`)**: `lem_mgf_to_lp` and
     `satisfiesLpError_of_satisfiesMGFError_one` proving that
     $\varepsilon$-$(1, p / \varepsilon)$ MGF error implies $\varepsilon$-$L^p$ error via
     $\log x \le x - 1 \implies x^p \le e^{-p + px}$,
   - **Monotonicity properties (Section 1)**: monotonicity of $\varepsilon$-$L^p$ error in $p$ and
     monotonicity of $\varepsilon$-$(\beta, r)$-MGF error in $r$ by Jensen's inequality.
-/

public section

noncomputable section

namespace Papers.arxiv_2607_19004

open Filter Function InnerProductSpace MeasureTheory ProbabilityTheory Set
open scoped ContDiff ENNReal Gradient MatrixOrder NNReal RealInnerProductSpace Topology

/-! ### Canonical Lebesgue density, negative log-density, and true score -/

section DensityOnly

variable {E : Type*} [TopologicalSpace E] [MeasureSpace E]

/-- Canonical real-valued Lebesgue density representative of a measure `π` on `E`: when `π` is
presented by a continuous nonnegative Lebesgue density `ρ : E → ℝ`, returns that unique continuous
density `ρ`; otherwise defaults to `fun x ↦ (π.rnDeriv volume x).toReal`. -/
def densityOf (π : Measure E) : E → ℝ := by
  classical
  exact if h : ∃ ρ : E → ℝ, Continuous ρ ∧ 0 ≤ ρ ∧
      π = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x)) then
    Classical.choose h
  else
    fun x ↦ (π.rnDeriv volume x).toReal

/-- When `π = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))` for a continuous nonnegative
function `ρ : E → ℝ` on an open-positive σ-finite Lebesgue space, `densityOf π` equals `ρ`
pointwise everywhere. -/
theorem densityOf_eq_of_withDensity [BorelSpace E] [SigmaFinite (volume : Measure E)]
    [(volume : Measure E).IsOpenPosMeasure] {π : Measure E} {ρ : E → ℝ}
    (hcont : Continuous ρ) (hnn : 0 ≤ ρ)
    (hπ : π = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ x))) :
    densityOf π = ρ := by
  classical
  have hex : ∃ ρ' : E → ℝ, Continuous ρ' ∧ 0 ≤ ρ' ∧
      π = volume.withDensity (fun x ↦ ENNReal.ofReal (ρ' x)) := ⟨ρ, hcont, hnn, hπ⟩
  rw [densityOf, dite_eq_left hex]
  obtain ⟨hc, h0, heq⟩ := Classical.choose_spec hex
  exact continuous_eq_of_withDensity_ofReal_eq hc hcont h0 hnn (heq.symm.trans hπ)

/-- `densityOf π` is always nonnegative at every point `x : E`. -/
theorem densityOf_nonneg (π : Measure E) (x : E) : 0 ≤ densityOf π x := by
  classical
  rw [densityOf]
  split_ifs with h
  · exact (Classical.choose_spec h).2.1 x
  · exact ENNReal.toReal_nonneg

/-- Negative log-density potential $-\log \pi(\mathbf{x})$ of a measure $\pi$ on $E$. -/
def negLogDensity (π : Measure E) (x : E) : ℝ :=
  -Real.log (densityOf π x)

/-- Definitional expansion of `negLogDensity`. -/
theorem negLogDensity_def (π : Measure E) (x : E) :
    negLogDensity π x = -Real.log (densityOf π x) := by rfl

end DensityOnly

section DensityAndScore

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasureSpace E]

/-- The **true score** $\mathbf{s}_\pi := \nabla \log \pi$ of a distribution $\pi$ on $E$, defined
as the gradient of $\mathbf{x} \mapsto \log \pi(\mathbf{x})$. -/
def trueScore (π : Measure E) (x : E) : E :=
  gradient (fun y ↦ Real.log (densityOf π y)) x

/-- Definitional expansion of `trueScore`. -/
theorem trueScore_def (π : Measure E) (x : E) :
    trueScore π x = gradient (fun y ↦ Real.log (densityOf π y)) x := by rfl

/-- On $\mathbb{R}$, the true score $s_\pi(x) = \nabla \log \pi(x)$ coincides with the ordinary
scalar derivative $\frac{\mathrm{d}}{\mathrm{d}x} \log \pi(x)$. -/
theorem trueScore_real_eq_deriv (π : Measure ℝ) (x : ℝ) :
    trueScore π x = deriv (fun y ↦ Real.log (densityOf π y)) x :=
  gradient_eq_deriv'

/-- The gradient of the negative log-density equals the negated true score:
$\nabla(-\log \pi)(\mathbf{x}) = -\mathbf{s}_\pi(\mathbf{x})$. -/
theorem gradient_negLogDensity_eq_neg_trueScore (π : Measure E) (x : E) :
    gradient (negLogDensity π) x = -trueScore π x := by
  rw [trueScore_def]
  change gradient (fun y ↦ -Real.log (densityOf π y)) x = _
  rw [gradient, gradient, fderiv_fun_neg, map_neg]

/-- A distribution $\pi$ on $E$ is **$L$-log-smooth** if it is a probability measure with a
strictly positive continuous Lebesgue density whose negative log-density $-\log \pi$ is
differentiable and has $L$-Lipschitz gradient (equivalently, $\mathbf{s}_\pi = \nabla \log \pi$ is
$L$-Lipschitz). -/
def IsLogSmooth (π : Measure E) (L : ℝ≥0) : Prop :=
  IsProbabilityMeasure π ∧
    Continuous (densityOf π) ∧
    (∀ x, 0 < densityOf π x) ∧
    π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
    Differentiable ℝ (negLogDensity π) ∧
    LipschitzWith L (gradient (negLogDensity π))

/-- Definitional expansion of `IsLogSmooth`. -/
theorem isLogSmooth_def (π : Measure E) (L : ℝ≥0) :
    IsLogSmooth π L =
      (IsProbabilityMeasure π ∧
        Continuous (densityOf π) ∧
        (∀ x, 0 < densityOf π x) ∧
        π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
        Differentiable ℝ (negLogDensity π) ∧
        LipschitzWith L (gradient (negLogDensity π))) := by rfl

/-- Characterization of `IsLogSmooth`. -/
@[simp]
theorem isLogSmooth_iff {π : Measure E} {L : ℝ≥0} :
    IsLogSmooth π L ↔
      IsProbabilityMeasure π ∧
        Continuous (densityOf π) ∧
        (∀ x, 0 < densityOf π x) ∧
        π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
        Differentiable ℝ (negLogDensity π) ∧
        LipschitzWith L (gradient (negLogDensity π)) := by rfl

/-- An $L$-log-smooth distribution is a probability measure. -/
theorem IsLogSmooth.isProbabilityMeasure {π : Measure E} {L : ℝ≥0} (h : IsLogSmooth π L) :
    IsProbabilityMeasure π := h.1

/-- An $L$-log-smooth distribution has $L$-Lipschitz true score $\mathbf{s}_\pi = \nabla \log \pi$
(Section 1, line 39). -/
theorem IsLogSmooth.lipschitzWith_trueScore {π : Measure E} {L : ℝ≥0} (h : IsLogSmooth π L) :
    LipschitzWith L (trueScore π) := by
  have hneg : trueScore π = fun x ↦ -gradient (negLogDensity π) x :=
    funext fun x ↦ by rw [gradient_negLogDensity_eq_neg_trueScore, neg_neg]
  rw [hneg]
  exact h.2.2.2.2.2.neg

end DensityAndScore

section StrongLogConcavity

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasureSpace E]

/-- A distribution $\pi$ on $E$ is **$\mu$-strongly log-concave** if it is a probability measure
with a strictly positive continuous Lebesgue density whose negative log-density $-\log \pi$ is
$\mu$-strongly convex on $E$ (`StrongConvexOn Set.univ μ (negLogDensity π)`). -/
def IsStronglyLogConcave (π : Measure E) (μ : ℝ) : Prop :=
  IsProbabilityMeasure π ∧
    Continuous (densityOf π) ∧
    (∀ x, 0 < densityOf π x) ∧
    π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
    StrongConvexOn Set.univ μ (negLogDensity π)

/-- Definitional expansion of `IsStronglyLogConcave`. -/
theorem isStronglyLogConcave_def (π : Measure E) (μ : ℝ) :
    IsStronglyLogConcave π μ =
      (IsProbabilityMeasure π ∧
        Continuous (densityOf π) ∧
        (∀ x, 0 < densityOf π x) ∧
        π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
        StrongConvexOn Set.univ μ (negLogDensity π)) := by rfl

/-- Characterization of `IsStronglyLogConcave`. -/
@[simp]
theorem isStronglyLogConcave_iff {π : Measure E} {μ : ℝ} :
    IsStronglyLogConcave π μ ↔
      IsProbabilityMeasure π ∧
        Continuous (densityOf π) ∧
        (∀ x, 0 < densityOf π x) ∧
        π = volume.withDensity (fun x ↦ ENNReal.ofReal (densityOf π x)) ∧
        StrongConvexOn Set.univ μ (negLogDensity π) := by rfl

/-- A $\mu$-strongly log-concave distribution is a probability measure. -/
theorem IsStronglyLogConcave.isProbabilityMeasure {π : Measure E} {μ : ℝ}
    (h : IsStronglyLogConcave π μ) :
    IsProbabilityMeasure π := h.1

end StrongLogConcavity

/-! ### Univariate Gaussian density, score, log-smoothness, strong log-concavity, and LSI -/

section UnivariateGaussian

/-- The canonical density of `gaussianReal m v` (`v ≠ 0`) is `gaussianPDFReal m v`. -/
@[simp]
theorem densityOf_gaussianReal (m : ℝ) {v : ℝ≥0} (hv : v ≠ 0) :
    densityOf (gaussianReal m v) = gaussianPDFReal m v := by
  refine densityOf_eq_of_withDensity
    (TauCeti.Probability.contDiff_gaussianPDFReal m v (n := 1)).continuous
    (fun x ↦ gaussianPDFReal_nonneg m v x) ?_
  rw [gaussianReal_of_var_ne_zero m hv, gaussianPDF_def]

/-- Closed-form log-density of $\mathcal{N}(m, 1)$ on $\mathbb{R}$:
$\log \pi(x) = -\log(\sqrt{2\pi}) - \frac{(x - m)^2}{2}$. -/
theorem log_densityOf_gaussianReal_one (m x : ℝ) :
    Real.log (densityOf (gaussianReal m 1) x) =
      -Real.log (Real.sqrt (2 * Real.pi)) - (x - m) ^ 2 / 2 := by
  rw [densityOf_gaussianReal m one_ne_zero, gaussianPDFReal]
  simp only [NNReal.coe_one, mul_one]
  rw [Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_inv, Real.log_exp]; ring

/-- Closed-form negative log-density of $\mathcal{N}(m, 1)$ on $\mathbb{R}$:
$-\log \pi(x) = \log(\sqrt{2\pi}) + \frac{(x - m)^2}{2}$. -/
theorem negLogDensity_gaussianReal_one (m x : ℝ) :
    negLogDensity (gaussianReal m 1) x =
      Real.log (Real.sqrt (2 * Real.pi)) + (x - m) ^ 2 / 2 := by
  rw [negLogDensity_def, log_densityOf_gaussianReal_one]; ring

/-- The true score of $\mathcal{N}(m, 1)$ on $\mathbb{R}$ is $s_{\mathcal{N}(m, 1)}(x) = -(x - m)$.
-/
@[simp]
theorem trueScore_gaussianReal_one (m x : ℝ) :
    trueScore (gaussianReal m 1) x = -(x - m) := by
  rw [trueScore_real_eq_deriv, funext (log_densityOf_gaussianReal_one m)]
  have h1 : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2 / 2) (x - m) x :=
    (((hasDerivAt_id x).sub_const m).pow 2 |>.div_const 2).congr_deriv (by dsimp; ring)
  exact (((hasDerivAt_const x (-Real.log (Real.sqrt (2 * Real.pi)))).sub h1).congr_deriv
    (by ring)).deriv

/-- At $m = 0$, the true score of $\mathcal{N}(0, 1)$ is $s_{\mathcal{N}(0, 1)}(x) = -x$. -/
theorem trueScore_gaussianReal_zero_one (x : ℝ) :
    trueScore (gaussianReal 0 1) x = -x := by simp

/-- Every unit-variance Gaussian $\mathcal{N}(m, 1)$ on $\mathbb{R}$ is $1$-log-smooth. -/
theorem isLogSmooth_gaussianReal_one (m : ℝ) :
    IsLogSmooth (gaussianReal m 1) 1 := by
  have hdens := densityOf_gaussianReal m one_ne_zero
  have hneg := funext (negLogDensity_gaussianReal_one m)
  have hderiv : ∀ x : ℝ, HasDerivAt (negLogDensity (gaussianReal m 1)) (x - m) x := fun x ↦ by
    rw [hneg]
    have h1 : HasDerivAt (fun y : ℝ ↦ (y - m) ^ 2 / 2) (x - m) x :=
      (((hasDerivAt_id x).sub_const m).pow 2 |>.div_const 2).congr_deriv (by dsimp; ring)
    exact ((hasDerivAt_const x (Real.log (Real.sqrt (2 * Real.pi)))).add h1).congr_deriv (by ring)
  have hgrad : gradient (negLogDensity (gaussianReal m 1)) = fun x : ℝ ↦ x - m :=
    funext fun x ↦ by rw [gradient_eq_deriv', (hderiv x).deriv]
  refine ⟨inferInstance, ?_, ?_, ?_, fun x ↦ (hderiv x).differentiableAt, ?_⟩
  · rw [hdens]; exact (TauCeti.Probability.contDiff_gaussianPDFReal m 1 (n := 1)).continuous
  · intro x; rw [hdens]; exact gaussianPDFReal_pos m 1 x one_ne_zero
  · rw [hdens, gaussianReal_of_var_ne_zero m one_ne_zero, gaussianPDF_def]
  · rw [hgrad]; exact (LipschitzWith.id.sub (LipschitzWith.const m)).weaken (by norm_num)

/-- Every unit-variance Gaussian $\mathcal{N}(m, 1)$ on $\mathbb{R}$ is $1$-strongly log-concave. -/
theorem isStronglyLogConcave_gaussianReal_one (m : ℝ) :
    IsStronglyLogConcave (gaussianReal m 1) 1 := by
  have hsmooth := isLogSmooth_gaussianReal_one m
  refine ⟨hsmooth.1, hsmooth.2.1, hsmooth.2.2.1, hsmooth.2.2.2.1, ?_⟩
  rw [strongConvexOn_iff_convex]
  have hlin : (fun x : ℝ ↦ negLogDensity (gaussianReal m 1) x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x : ℝ ↦ (-m) * x + (Real.log (Real.sqrt (2 * Real.pi)) + m ^ 2 / 2) := by
    ext x; rw [negLogDensity_gaussianReal_one, Real.norm_eq_abs, sq_abs]; ring
  rw [hlin]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [smul_eq_mul]
  linear_combination -(Real.log (Real.sqrt (2 * Real.pi)) + m ^ 2 / 2) * hab

/-- Every unit-variance Gaussian $\mathcal{N}(m, 1)$ on $\mathbb{R}$ satisfies the $1$-logarithmic
Sobolev inequality. -/
theorem logSobolevInequality_gaussianReal_one (m : ℝ) :
    (gaussianReal m 1).LogSobolevInequality 1 :=
  ProbabilityTheory.logSobolevInequality_gaussianReal m 1

end UnivariateGaussian

/-! ### Multivariate isotropic Gaussian density, score, log-smoothness, strong log-concavity -/

section MultivariateGaussian

variable {d : ℕ}

/-- The canonical density of `multivariateGaussian m 1` on `EuclideanSpace ℝ (Fin d)` is
`TauCeti.Probability.multivariateGaussianPDFReal m 1`. -/
@[simp]
theorem densityOf_multivariateGaussian_one (m : EuclideanSpace ℝ (Fin d)) :
    densityOf (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) =
      TauCeti.Probability.multivariateGaussianPDFReal m 1 := by
  refine densityOf_eq_of_withDensity ?_
    (fun x ↦ TauCeti.Probability.multivariateGaussianPDFReal_nonneg m 1 x) ?_
  · rw [TauCeti.Probability.multivariateGaussianPDFReal_def]
    fun_prop
  · rw [TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m,
      TauCeti.Probability.multivariateGaussianPDF_def]

/-- Closed-form point evaluation of `densityOf (multivariateGaussian m 1)` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem densityOf_multivariateGaussian_one_apply (m x : EuclideanSpace ℝ (Fin d)) :
    densityOf (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      (2 * Real.pi) ^ (-(d : ℝ) / 2) * Real.exp (-‖x - m‖ ^ 2 / 2) := by
  rw [densityOf_multivariateGaussian_one,
    congrFun (TauCeti.Probability.multivariateGaussianPDFReal_def m 1) x]
  simp [Fintype.card_fin]

/-- Closed-form log-density of $\mathcal{N}(\mathbf{m}, I_d)$ on `EuclideanSpace ℝ (Fin d)`. -/
theorem log_densityOf_multivariateGaussian_one (m x : EuclideanSpace ℝ (Fin d)) :
    Real.log (densityOf (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) x) =
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) - ‖x - m‖ ^ 2 / 2 := by
  rw [densityOf_multivariateGaussian_one_apply,
    Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  ring

/-- Closed-form negative log-density of $\mathcal{N}(\mathbf{m}, I_d)$ on
`EuclideanSpace ℝ (Fin d)`. -/
theorem negLogDensity_multivariateGaussian_one (m x : EuclideanSpace ℝ (Fin d)) :
    negLogDensity (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) x =
      -Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) + ‖x - m‖ ^ 2 / 2 := by
  rw [negLogDensity_def, log_densityOf_multivariateGaussian_one]; ring

private lemma hasGradientAt_half_norm_sub_sq
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E] (m x : E) :
    HasGradientAt (fun y : E ↦ ‖y - m‖ ^ 2 / 2) (x - m) x := by
  rw [hasGradientAt_iff_hasFDerivAt,
    show (fun y : E ↦ ‖y - m‖ ^ 2 / 2) = fun y : E ↦ (2 : ℝ)⁻¹ * ‖y - m‖ ^ 2 by ext; ring]
  refine (((hasFDerivAt_id x).sub_const m).norm_sq.const_mul (2 : ℝ)⁻¹).congr_fderiv ?_
  ext v; simp [toDual_apply_apply]

/-- The true score of $\mathcal{N}(\mathbf{m}, I_d)$ on `EuclideanSpace ℝ (Fin d)` is
$\mathbf{s}_{\mathcal{N}(\mathbf{m}, I_d)}(\mathbf{x}) = -(\mathbf{x} - \mathbf{m})$. -/
@[simp]
theorem trueScore_multivariateGaussian_one (m x : EuclideanSpace ℝ (Fin d)) :
    trueScore (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) x = -(x - m) := by
  rw [trueScore_def, funext (log_densityOf_multivariateGaussian_one m)]
  have hgrad : HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) - ‖y - m‖ ^ 2 / 2) (-(x - m)) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_const (Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2))) x).sub
      (hasGradientAt_half_norm_sub_sq m x).hasFDerivAt).congr_fderiv (by ext v; simp)
  exact hgrad.gradient

/-- Every unit-covariance Gaussian $\mathcal{N}(\mathbf{m}, I_d)$ on `EuclideanSpace ℝ (Fin d)` is
$1$-log-smooth. -/
theorem isLogSmooth_multivariateGaussian_one (m : EuclideanSpace ℝ (Fin d)) :
    IsLogSmooth (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) 1 := by
  have hdens := densityOf_multivariateGaussian_one m
  have hneg := funext (negLogDensity_multivariateGaussian_one m)
  have hgrad_at : ∀ x : EuclideanSpace ℝ (Fin d),
      HasGradientAt (negLogDensity (multivariateGaussian m 1)) (x - m) x := fun x ↦ by
    rw [hneg, hasGradientAt_iff_hasFDerivAt]
    refine ((hasFDerivAt_const (-Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2))) x).add
      (hasGradientAt_half_norm_sub_sq m x).hasFDerivAt).congr_fderiv (by ext v; simp)
  have hgrad : gradient (negLogDensity (multivariateGaussian m 1)) = fun x ↦ x - m :=
    funext fun x ↦ (hgrad_at x).gradient
  refine ⟨inferInstance, ?_, ?_, ?_, fun x ↦ (hgrad_at x).differentiableAt, ?_⟩
  · rw [funext (densityOf_multivariateGaussian_one_apply m)]; fun_prop
  · intro x; rw [densityOf_multivariateGaussian_one_apply]; positivity
  · rw [hdens, TauCeti.Probability.multivariateGaussian_eq_withDensity Matrix.PosDef.one m,
      TauCeti.Probability.multivariateGaussianPDF_def]
  · rw [hgrad]; exact (LipschitzWith.id.sub (LipschitzWith.const m)).weaken (by norm_num)

/-- Every unit-covariance Gaussian $\mathcal{N}(\mathbf{m}, I_d)$ on `EuclideanSpace ℝ (Fin d)` is
$1$-strongly log-concave. -/
theorem isStronglyLogConcave_multivariateGaussian_one (m : EuclideanSpace ℝ (Fin d)) :
    IsStronglyLogConcave (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)) 1 := by
  have hsmooth := isLogSmooth_multivariateGaussian_one m
  refine ⟨hsmooth.1, hsmooth.2.1, hsmooth.2.2.1, hsmooth.2.2.2.1, ?_⟩
  rw [strongConvexOn_iff_convex]
  set C : ℝ := -Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2)) + ‖m‖ ^ 2 / 2
  have hlin : (fun x : EuclideanSpace ℝ (Fin d) ↦
        negLogDensity (multivariateGaussian m 1) x - 1 / (2 : ℝ) * ‖x‖ ^ 2) =
      fun x ↦ -⟪x, m⟫ + C := by
    ext x; dsimp only [C]; rw [negLogDensity_multivariateGaussian_one, norm_sub_sq_real]; ring
  rw [hlin]
  refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
  simp only [inner_add_left, real_inner_smul_left, smul_eq_mul]
  linear_combination -C * hab

/-- Every unit-covariance Gaussian $\mathcal{N}(\mathbf{m}, I_d)$ on `EuclideanSpace ℝ (Fin d)`
satisfies the $1$-logarithmic Sobolev inequality. -/
theorem logSobolevInequality_multivariateGaussian_one (m : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ)).LogSobolevInequality 1 := by
  have h : multivariateGaussian m (1 : Matrix (Fin d) (Fin d) ℝ) =
      (stdGaussian (EuclideanSpace ℝ (Fin d))).map (m + ·) := by simp [multivariateGaussian]
  rw [h]
  exact Measure.LogSobolevInequality.map_add_left
    (ProbabilityTheory.logSobolevInequality_stdGaussian (E := EuclideanSpace ℝ (Fin d))) m

end MultivariateGaussian

/-! ### Total variation distance $\mathsf{TV}(\mu, \pi)$ -/

section TotalVariation

variable {α : Type*} [MeasurableSpace α]

/-- The paper's normalized **total variation distance**
$\mathsf{TV}(\mu, \pi) := \frac{1}{2}\,\mathrm{tvDist}(\mu, \pi) \in [0, 1]$ between finite
measures $\mu, \pi$ on $\alpha$. -/
def totalVariation (μ π : Measure α) : ℝ :=
  tvDist μ π / 2

/-- Definitional expansion of `totalVariation`. -/
theorem totalVariation_def (μ π : Measure α) :
    totalVariation μ π = tvDist μ π / 2 := by rfl

/-- Total variation distance is nonnegative. -/
@[simp]
theorem totalVariation_nonneg (μ π : Measure α) : 0 ≤ totalVariation μ π :=
  div_nonneg tvDist_nonneg zero_le_two

/-- Total variation distance from any measure to itself is zero. -/
@[simp]
theorem totalVariation_self (μ : Measure α) : totalVariation μ μ = 0 := by
  simp [totalVariation]

/-- Total variation distance is symmetric. -/
theorem totalVariation_comm (μ π : Measure α) :
    totalVariation μ π = totalVariation π μ := by
  rw [totalVariation, totalVariation, tvDist_comm]

/-- Triangle inequality for total variation distance. -/
theorem totalVariation_triangle (μ ν π : Measure α) [IsFiniteMeasure ν] :
    totalVariation μ π ≤ totalVariation μ ν + totalVariation ν π := by
  rw [totalVariation, totalVariation, totalVariation, ← add_div]
  exact div_le_div_of_nonneg_right (tvDist_triangle μ ν π) zero_le_two

/-- **Eventwise difference bound**: for any probability measures $\mu$ and $\pi$ and any measurable
event $s$, $|\mu(s) - \pi(s)| \le \mathsf{TV}(\mu, \pi)$. -/
theorem abs_measureReal_sub_le_totalVariation (μ π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {s : Set α} (hs : MeasurableSet s) :
    |μ.real s - π.real s| ≤ totalVariation μ π := by
  have hdecomp := tvDist_restrict_add_compl (μ := μ) (ν := π) hs
  have h1 : |μ.real s - π.real s| ≤ tvDist (μ.restrict s) (π.restrict s) := by
    simpa [Measure.restrict_apply_univ] using
      abs_measureReal_sub_le_tvDist (μ := μ.restrict s) (ν := π.restrict s) MeasurableSet.univ
  have h2 : |μ.real s - π.real s| ≤ tvDist (μ.restrict sᶜ) (π.restrict sᶜ) := by
    have hcompl := abs_measureReal_sub_le_tvDist
      (μ := μ.restrict sᶜ) (ν := π.restrict sᶜ) MeasurableSet.univ
    simp only [Measure.real, Measure.restrict_apply_univ, prob_compl_eq_one_sub hs,
      ENNReal.toReal_sub_of_le prob_le_one ENNReal.one_ne_top, ENNReal.toReal_one] at hcompl
    rwa [show 1 - (μ s).toReal - (1 - (π s).toReal) = -((μ s).toReal - (π s).toReal) by ring,
      abs_neg] at hcompl
  rw [totalVariation]
  linarith

/-- One-sided eventwise lower bound on total variation distance between probability measures:
$\mu(s) - \pi(s) \le \mathsf{TV}(\mu, \pi)$ for every measurable set $s$. -/
theorem measureReal_sub_le_totalVariation (μ π : Measure α)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure π] {s : Set α} (hs : MeasurableSet s) :
    μ.real s - π.real s ≤ totalVariation μ π :=
  (le_abs_self _).trans (abs_measureReal_sub_le_totalVariation μ π hs)

/-- **$L^1$ density representation of total variation distance**: for measures
$\mu = \mathrm{volume.withDensity}(\rho_\mu)$ and $\pi = \mathrm{volume.withDensity}(\rho_\pi)$
presented by nonnegative integrable densities $\rho_\mu, \rho_\pi$ against a reference measure
$\nu$, $\mathsf{TV}(\mu, \pi) = \frac{1}{2} \int |\rho_\mu(x) - \rho_\pi(x)|\,\mathrm{d}\nu(x)$. -/
theorem totalVariation_withDensity_eq_half_integral_abs {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g) :
    totalVariation (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))
      (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) =
      (1 / 2 : ℝ) * ∫ x, |f x - g x| ∂ν := by
  set μ₁ := ν.withDensity (fun x ↦ ENNReal.ofReal (f x))
  set μ₂ := ν.withDensity (fun x ↦ ENNReal.ofReal (g x))
  have hfin₁ : IsFiniteMeasure μ₁ := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal hf (.of_forall hf0)) ▸ ENNReal.ofReal_ne_top)
  have hfin₂ : IsFiniteMeasure μ₂ := isFiniteMeasure_withDensity
    ((ofReal_integral_eq_lintegral_ofReal hg (.of_forall hg0)) ▸ ENNReal.ofReal_ne_top)
  let s : Set α := {x | hf.aemeasurable.mk f x ≤ hg.aemeasurable.mk g x}
  have hs : MeasurableSet s :=
    measurableSet_le hf.aemeasurable.measurable_mk hg.aemeasurable.measurable_mk
  have hs_le : ∀ᵐ x ∂ν, x ∈ s → f x ≤ g x := by
    filter_upwards [hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk] with x hfx hgx hxs
    exact hfx.symm ▸ hgx.symm ▸ hxs
  have hs_ge : ∀ᵐ x ∂ν, x ∈ sᶜ → g x ≤ f x := by
    filter_upwards [hf.aemeasurable.ae_eq_mk, hg.aemeasurable.ae_eq_mk] with x hfx hgx hxs
    exact le_of_not_ge (hfx.symm ▸ hgx.symm ▸ hxs)
  have hhahn : IsHahnDecomposition μ₁ μ₂ s := by
    refine ⟨hs, ?_, ?_⟩
    · rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs), withDensity_apply _ (ht.inter hs)]
      refine lintegral_mono_ae ((ae_restrict_iff' (ht.inter hs)).mpr ?_)
      filter_upwards [hs_le] with x hx hxt
      exact ENNReal.ofReal_le_ofReal (hx hxt.2)
    · rw [Measure.le_iff]
      intro t ht
      rw [Measure.restrict_apply ht, Measure.restrict_apply ht,
        withDensity_apply _ (ht.inter hs.compl), withDensity_apply _ (ht.inter hs.compl)]
      refine lintegral_mono_ae ((ae_restrict_iff' (ht.inter hs.compl)).mpr ?_)
      filter_upwards [hs_ge] with x hx hxt
      exact ENNReal.ofReal_le_ofReal (hx hxt.2)
  have h1s : μ₁.real s = ∫ x in s, f x ∂ν :=
    TauCeti.Probability.measureReal_withDensity_ofReal
      (.of_forall hf0) hs hf.integrableOn.aemeasurable
  have h2s : μ₂.real s = ∫ x in s, g x ∂ν :=
    TauCeti.Probability.measureReal_withDensity_ofReal
      (.of_forall hg0) hs hg.integrableOn.aemeasurable
  have h1sc : μ₁.real sᶜ = ∫ x in sᶜ, f x ∂ν :=
    TauCeti.Probability.measureReal_withDensity_ofReal
      (.of_forall hf0) hs.compl hf.integrableOn.aemeasurable
  have h2sc : μ₂.real sᶜ = ∫ x in sᶜ, g x ∂ν :=
    TauCeti.Probability.measureReal_withDensity_ofReal
      (.of_forall hg0) hs.compl hg.integrableOn.aemeasurable
  have hint_s : ∫ x in s, g x ∂ν - ∫ x in s, f x ∂ν = ∫ x in s, |f x - g x| ∂ν := by
    rw [← integral_sub hg.integrableOn hf.integrableOn]
    refine setIntegral_congr_ae hs ?_
    filter_upwards [hs_le] with x hx hxs
    rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr (hx hxs))]
  have hint_sc : ∫ x in sᶜ, f x ∂ν - ∫ x in sᶜ, g x ∂ν = ∫ x in sᶜ, |f x - g x| ∂ν := by
    rw [← integral_sub hf.integrableOn hg.integrableOn]
    refine setIntegral_congr_ae hs.compl ?_
    filter_upwards [hs_ge] with x hx hxs
    rw [abs_of_nonneg (sub_nonneg.mpr (hx hxs))]
  have hadd : (∫ x in s, |f x - g x| ∂ν) + ∫ x in sᶜ, |f x - g x| ∂ν =
      ∫ x, |f x - g x| ∂ν := integral_add_compl hs (hf.sub hg).abs
  rw [totalVariation_def, hhahn.tvDist_eq, h1s, h2s, h1sc, h2sc, hint_s, hint_sc, hadd,
    div_eq_inv_mul, one_div]

/-- **Density overlap identity**: for probability measures $\mu$ and $\pi$ presented by nonnegative
integrable densities $f, g$ against $\nu$,
$\int \min(f(x), g(x))\,\mathrm{d}\nu(x) = 1 - \mathsf{TV}(\mu, \pi)$. -/
theorem integral_min_withDensity_eq_one_sub_totalVariation {ν : Measure α}
    {f g : α → ℝ} (hf : Integrable f ν) (hg : Integrable g ν)
    (hf0 : 0 ≤ f) (hg0 : 0 ≤ g)
    (hf1 : ∫ x, f x ∂ν = 1) (hg1 : ∫ x, g x ∂ν = 1) :
    ∫ x, min (f x) (g x) ∂ν =
      1 - totalVariation (ν.withDensity (fun x ↦ ENNReal.ofReal (f x)))
        (ν.withDensity (fun x ↦ ENNReal.ofReal (g x))) := by
  have hmin_eq : (fun x ↦ min (f x) (g x)) =
      fun x ↦ (1 / 2 : ℝ) * (f x + g x) - (1 / 2 : ℝ) * |f x - g x| := by
    ext x
    rcases le_total (f x) (g x) with hfg | hgf
    · rw [min_eq_left hfg, abs_of_nonpos (sub_nonpos.mpr hfg)]
      ring
    · rw [min_eq_right hgf, abs_of_nonneg (sub_nonneg.mpr hgf)]
      ring
  have hsub : (∫ x, (1 / 2 : ℝ) * (f x + g x) - (1 / 2 : ℝ) * |f x - g x| ∂ν) =
      (∫ x, (1 / 2 : ℝ) * (f x + g x) ∂ν) - ∫ x, (1 / 2 : ℝ) * |f x - g x| ∂ν :=
    integral_sub ((hf.add hg).const_mul (1 / 2)) ((hf.sub hg).abs.const_mul (1 / 2))
  have hadd : (∫ x, f x + g x ∂ν) = (∫ x, f x ∂ν) + ∫ x, g x ∂ν := integral_add hf hg
  rw [hmin_eq, hsub, integral_const_mul, integral_const_mul, hadd, hf1, hg1,
    totalVariation_withDensity_eq_half_integral_abs hf hg hf0 hg0]
  ring

end TotalVariation

/-! ### Score error definitions (`\label{def:lp_error}`, `\label{def:mgf_error}`) and Lemma 1 -/

section ScoreError

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [MeasureSpace E]

/-- **Definition 1 ($L^p$ error, `\label{def:lp_error}`)**: for an approximate score
$\mathbf{s} : E \to E$, distribution $\pi$ on $E$, $\varepsilon > 0$, and $p > 0$, the pair
$(\mathbf{s}, \pi)$ satisfies an **$\varepsilon$-$L^p$ error** if
$\|\mathbf{s} - \mathbf{s}_\pi\|_2^p$ is $\pi$-integrable and
$\mathbb{E}_\pi[\|\mathbf{s} - \mathbf{s}_\pi\|_2^p]^{1/p} \le \varepsilon$. -/
def SatisfiesLpError (s : E → E) (π : Measure E) (ε p : ℝ) : Prop :=
  Integrable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π ∧
    (∫ x, ‖s x - trueScore π x‖ ^ p ∂π) ^ (1 / p) ≤ ε

/-- Definitional expansion of `SatisfiesLpError`. -/
theorem satisfiesLpError_def (s : E → E) (π : Measure E) (ε p : ℝ) :
    SatisfiesLpError s π ε p =
      (Integrable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π ∧
        (∫ x, ‖s x - trueScore π x‖ ^ p ∂π) ^ (1 / p) ≤ ε) := by rfl

/-- Characterization of `SatisfiesLpError`. -/
@[simp]
theorem satisfiesLpError_iff {s : E → E} {π : Measure E} {ε p : ℝ} :
    SatisfiesLpError s π ε p ↔
      Integrable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π ∧
        (∫ x, ‖s x - trueScore π x‖ ^ p ∂π) ^ (1 / p) ≤ ε := by rfl

/-- **Definition 2 (MGF error, `\label{def:mgf_error}`)**: for an approximate score
$\mathbf{s} : E \to E$, distribution $\pi$ on $E$, $\varepsilon > 0$, $r > 0$, and $\beta > 0$, the
pair $(\mathbf{s}, \pi)$ satisfies an **$\varepsilon$-$(\beta, r)$-MGF error** if
$\exp(r \|\mathbf{s} - \mathbf{s}_\pi\|_2^\beta)$ is $\pi$-integrable and
$(\frac{1}{r} \log \mathbb{E}_\pi[\exp(r \|\mathbf{s} - \mathbf{s}_\pi\|_2^\beta)])^{1/\beta} \le
\varepsilon$. -/
def SatisfiesMGFError (s : E → E) (π : Measure E) (ε β r : ℝ) : Prop :=
  Integrable (fun x ↦ Real.exp (r * ‖s x - trueScore π x‖ ^ β)) π ∧
    ((1 / r) * Real.log (∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π)) ^ (1 / β) ≤ ε

/-- Definitional expansion of `SatisfiesMGFError`. -/
theorem satisfiesMGFError_def (s : E → E) (π : Measure E) (ε β r : ℝ) :
    SatisfiesMGFError s π ε β r =
      (Integrable (fun x ↦ Real.exp (r * ‖s x - trueScore π x‖ ^ β)) π ∧
        ((1 / r) * Real.log (∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π)) ^ (1 / β) ≤ ε) := by
  rfl

/-- Characterization of `SatisfiesMGFError`. -/
@[simp]
theorem satisfiesMGFError_iff {s : E → E} {π : Measure E} {ε β r : ℝ} :
    SatisfiesMGFError s π ε β r ↔
      Integrable (fun x ↦ Real.exp (r * ‖s x - trueScore π x‖ ^ β)) π ∧
        ((1 / r) * Real.log (∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ β) ∂π)) ^ (1 / β) ≤ ε := by
  rfl

/-- Under `SatisfiesMGFError s π ε β r` with $\beta > 0$ and $r > 0$, the score error norm
$\mathbf{x} \mapsto \|\mathbf{s}(\mathbf{x}) - \mathbf{s}_\pi(\mathbf{x})\|$ is
$\pi$-almost-everywhere strongly measurable. -/
theorem SatisfiesMGFError.aestronglyMeasurable_norm_sub {s : E → E} {π : Measure E}
    {ε β r : ℝ} (h : SatisfiesMGFError s π ε β r) (hβ : 0 < β) (hr : 0 < r) :
    AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π := by
  have hmeas_fn : Measurable (fun y : ℝ ↦ (Real.log y / r) ^ (1 / β)) := by fun_prop
  have hcomp : AEStronglyMeasurable
      (fun x ↦ (Real.log (Real.exp (r * ‖s x - trueScore π x‖ ^ β)) / r) ^ (1 / β)) π :=
    (hmeas_fn.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable
  refine hcomp.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [Real.log_exp, mul_div_cancel_left₀ _ hr.ne',
    ← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hβ.ne', Real.rpow_one]

/-- Under `SatisfiesLpError s π ε p` with $p > 0$, the score error norm
$\mathbf{x} \mapsto \|\mathbf{s}(\mathbf{x}) - \mathbf{s}_\pi(\mathbf{x})\|$ is
$\pi$-almost-everywhere strongly measurable. -/
theorem SatisfiesLpError.aestronglyMeasurable_norm_sub {s : E → E} {π : Measure E}
    {ε p : ℝ} (h : SatisfiesLpError s π ε p) (hp : 0 < p) :
    AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π := by
  have hmeas_fn : Measurable (fun y : ℝ ↦ y ^ (1 / p)) := by fun_prop
  have hcomp : AEStronglyMeasurable
      (fun x ↦ (‖s x - trueScore π x‖ ^ p) ^ (1 / p)) π :=
    (hmeas_fn.comp_aemeasurable h.1.aemeasurable).aestronglyMeasurable
  refine hcomp.congr (.of_forall fun x ↦ ?_)
  dsimp only
  rw [← Real.rpow_mul (norm_nonneg _), mul_one_div_cancel hp.ne', Real.rpow_one]

/-- Pointwise inequality $x^p \le \exp(-p + p x)$ for all $x \ge 0$ and $p > 0$, used in the proof
of Lemma 1 (`\label{lem:mgf_to_lp}`). -/
theorem rpow_le_exp_neg_add_mul {x p : ℝ} (hx : 0 ≤ x) (hp : 0 < p) :
    x ^ p ≤ Real.exp (-p + p * x) := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [Real.zero_rpow hp.ne']
    exact (Real.exp_pos _).le
  · rw [Real.rpow_def_of_pos hx_pos]
    exact Real.exp_le_exp.mpr (by nlinarith [Real.log_le_sub_one_of_pos hx_pos])

/-- Concrete $(\beta, r) = (1, p / \varepsilon)$ form of **Lemma 1 (`\label{lem:mgf_to_lp}`)**:
for $\varepsilon > 0$ and $p > 0$, if $(\mathbf{s}, \pi)$ satisfies an
$\varepsilon$-$(1, p / \varepsilon)$-MGF error, then $(\mathbf{s}, \pi)$ satisfies an
$\varepsilon$-$L^p$ error. -/
theorem satisfiesLpError_of_satisfiesMGFError_one {s : E → E} {π : Measure E}
    [IsProbabilityMeasure π] {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p)
    (hmgf : SatisfiesMGFError s π ε 1 (p / ε)) :
    SatisfiesLpError s π ε p := by
  set r : ℝ := p / ε
  have hr : 0 < r := div_pos hp hε
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π :=
    hmgf.aestronglyMeasurable_norm_sub zero_lt_one hr
  have hmeas_p : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π :=
    ((by fun_prop : Measurable fun y : ℝ ↦ y ^ p).comp_aemeasurable
      hmeas.aemeasurable).aestronglyMeasurable
  have hpt : ∀ x : E, ‖s x - trueScore π x‖ ^ p ≤
      ε ^ p * Real.exp (-p) * Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) := fun x ↦ by
    have h1 := rpow_le_exp_neg_add_mul (div_nonneg (norm_nonneg (s x - trueScore π x)) hε.le) hp
    rw [Real.div_rpow (norm_nonneg _) hε.le, div_le_iff₀ (Real.rpow_pos_of_pos hε p)] at h1
    have h2 : Real.exp (-p + p * (‖s x - trueScore π x‖ / ε)) * ε ^ p =
        ε ^ p * Real.exp (-p) * Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) := by
      rw [Real.rpow_one, Real.exp_add, show p * (‖s x - trueScore π x‖ / ε) =
        r * ‖s x - trueScore π x‖ by dsimp [r]; ring]
      ring
    linarith
  have hint_dom : Integrable
      (fun x ↦ ε ^ p * Real.exp (-p) * Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ))) π :=
    hmgf.1.const_mul (ε ^ p * Real.exp (-p))
  have hint_p : Integrable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π := by
    refine hint_dom.mono' hmeas_p (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hpt x
  refine ⟨hint_p, ?_⟩
  have hmgf_bound := hmgf.2
  rw [div_self one_ne_zero, Real.rpow_one, one_div_mul_eq_div, div_le_iff₀ hr] at hmgf_bound
  have hre : ε * r = p := mul_div_cancel₀ p hε.ne'
  rw [hre] at hmgf_bound
  have hint_exp_pos : 0 < ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) ∂π := by
    have h1le : ∀ x : E, (1 : ℝ) ≤ Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) := fun x ↦
      Real.one_le_exp (mul_nonneg hr.le (Real.rpow_nonneg (norm_nonneg _) 1))
    calc (0 : ℝ) < 1 := zero_lt_one
      _ = ∫ _ : E, (1 : ℝ) ∂π := by simp
      _ ≤ ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) ∂π :=
        integral_mono (integrable_const 1) hmgf.1 h1le
  have hint_exp_le : ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) ∂π ≤ Real.exp p := by
    rw [← Real.exp_log hint_exp_pos]
    exact Real.exp_le_exp.mpr hmgf_bound
  have hint_p_le : ∫ x, ‖s x - trueScore π x‖ ^ p ∂π ≤ ε ^ p := by
    calc ∫ x, ‖s x - trueScore π x‖ ^ p ∂π
        ≤ ∫ x, ε ^ p * Real.exp (-p) * Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) ∂π :=
          integral_mono hint_p hint_dom hpt
      _ = ε ^ p * Real.exp (-p) * ∫ x, Real.exp (r * ‖s x - trueScore π x‖ ^ (1 : ℝ)) ∂π :=
          integral_const_mul _ _
      _ ≤ ε ^ p * Real.exp (-p) * Real.exp p :=
          mul_le_mul_of_nonneg_left hint_exp_le (by positivity)
      _ = ε ^ p := by rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  calc (∫ x, ‖s x - trueScore π x‖ ^ p ∂π) ^ (1 / p)
      ≤ (ε ^ p) ^ (1 / p) := Real.rpow_le_rpow
        (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_p_le
        (one_div_nonneg.mpr hp.le)
    _ = ε := by rw [← Real.rpow_mul hε.le, mul_one_div_cancel hp.ne', Real.rpow_one]

/-- **Lemma 1 (`\label{lem:mgf_to_lp}`)**: for any $\varepsilon > 0$ and $p > 0$, there exist
$\beta \in (0, 2)$ and $r > 0$ (namely $\beta = 1$ and $r = p / \varepsilon$) such that for every
probability distribution $\pi$ on $E$ and score field $\mathbf{s} : E \to E$, if $(\mathbf{s}, \pi)$
satisfies an $\varepsilon$-$(\beta, r)$-MGF error, then $(\mathbf{s}, \pi)$ also satisfies an
$\varepsilon$-$L^p$ error. -/
theorem lem_mgf_to_lp {ε p : ℝ} (hε : 0 < ε) (hp : 0 < p) :
    ∃ β ∈ Set.Ioo (0 : ℝ) 2, ∃ r > 0,
      ∀ (s : E → E) (π : Measure E) [IsProbabilityMeasure π],
        SatisfiesMGFError s π ε β r → SatisfiesLpError s π ε p :=
  ⟨1, ⟨zero_lt_one, one_lt_two⟩, p / ε, div_pos hp hε, fun _ _ _ h ↦
    satisfiesLpError_of_satisfiesMGFError_one hε hp h⟩

/-- **Monotonicity of Definition 1 (`\label{def:lp_error}`) in $p$ (Section 1, line 93)**:
by Jensen's inequality on $[0, \infty)$, for $0 < p \le q$ and any probability distribution $\pi$,
if $(\mathbf{s}, \pi)$ satisfies an $\varepsilon$-$L^q$ error, then it also satisfies an
$\varepsilon$-$L^p$ error. -/
theorem SatisfiesLpError.of_le_exponent {s : E → E} {π : Measure E} [IsProbabilityMeasure π]
    {ε p q : ℝ} (hp : 0 < p) (hpq : p ≤ q) (hq : SatisfiesLpError s π ε q) :
    SatisfiesLpError s π ε p := by
  have hq_pos : 0 < q := hp.trans_le hpq
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π :=
    hq.aestronglyMeasurable_norm_sub hq_pos
  have hmeas_p : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π :=
    ((by fun_prop : Measurable fun y : ℝ ↦ y ^ p).comp_aemeasurable
      hmeas.aemeasurable).aestronglyMeasurable
  have hpt : ∀ x : E, ‖s x - trueScore π x‖ ^ p ≤ 1 + ‖s x - trueScore π x‖ ^ q := fun x ↦ by
    rcases le_or_gt ‖s x - trueScore π x‖ 1 with hle | hgt
    · have h1 : ‖s x - trueScore π x‖ ^ p ≤ 1 := Real.rpow_le_one (norm_nonneg _) hle hp.le
      have h2 : 0 ≤ ‖s x - trueScore π x‖ ^ q := Real.rpow_nonneg (norm_nonneg _) q
      linarith
    · have h1 : ‖s x - trueScore π x‖ ^ p ≤ ‖s x - trueScore π x‖ ^ q :=
        Real.rpow_le_rpow_of_exponent_le hgt.le hpq
      linarith
  have hint_p : Integrable (fun x ↦ ‖s x - trueScore π x‖ ^ p) π := by
    refine ((integrable_const (1 : ℝ)).add hq.1).mono' hmeas_p (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.rpow_nonneg (norm_nonneg _) p)]
    exact hpt x
  refine ⟨hint_p, ?_⟩
  set a : ℝ := q / p
  have ha : 1 ≤ a := (one_le_div hp).mpr hpq
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ a) := convexOn_rpow ha
  have hcont_cvx : ContinuousOn (fun u : ℝ ↦ u ^ a) (Set.Ici (0 : ℝ)) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (zero_le_one.trans ha)).continuousOn
  have hcomp_eq : (fun x ↦ (‖s x - trueScore π x‖ ^ p) ^ a) =
      fun x ↦ ‖s x - trueScore π x‖ ^ q := by
    ext x
    rw [← Real.rpow_mul (norm_nonneg _),
      show p * a = q by dsimp [a]; exact mul_div_cancel₀ q hp.ne']
  have hjensen : (∫ x, ‖s x - trueScore π x‖ ^ p ∂π) ^ a ≤
      ∫ x, (‖s x - trueScore π x‖ ^ p) ^ a ∂π :=
    hcvx.map_integral_le hcont_cvx isClosed_Ici
      (.of_forall fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) hint_p
      (by change Integrable (fun x ↦ (‖s x - trueScore π x‖ ^ p) ^ a) π; rw [hcomp_eq]; exact hq.1)
  rw [hcomp_eq] at hjensen
  have hpow := Real.rpow_le_rpow
    (Real.rpow_nonneg (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p) a)
    hjensen (one_div_nonneg.mpr hq_pos.le)
  rw [← Real.rpow_mul (integral_nonneg fun x ↦ Real.rpow_nonneg (norm_nonneg _) p),
    show a * (1 / q) = 1 / p by dsimp [a]; field_simp [hp.ne', hq_pos.ne']] at hpow
  exact hpow.trans hq.2

/-- **Monotonicity of Definition 2 (`\label{def:mgf_error}`) in $r$ (Section 1, line 93)**:
by Jensen's inequality on $[0, \infty)$, for $0 < r_1 \le r_2$, $\beta > 0$, and any probability
distribution $\pi$, if $(\mathbf{s}, \pi)$ satisfies an $\varepsilon$-$(\beta, r_2)$-MGF error,
then it also satisfies an $\varepsilon$-$(\beta, r_1)$-MGF error. -/
theorem SatisfiesMGFError.of_le_rate {s : E → E} {π : Measure E} [IsProbabilityMeasure π]
    {ε β r₁ r₂ : ℝ} (hβ : 0 < β) (hr₁ : 0 < r₁) (hr : r₁ ≤ r₂)
    (hmgf : SatisfiesMGFError s π ε β r₂) :
    SatisfiesMGFError s π ε β r₁ := by
  have hr₂ : 0 < r₂ := hr₁.trans_le hr
  have hmeas : AEStronglyMeasurable (fun x ↦ ‖s x - trueScore π x‖) π :=
    hmgf.aestronglyMeasurable_norm_sub hβ hr₂
  have hmeas_exp₁ : AEStronglyMeasurable
      (fun x ↦ Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β)) π :=
    ((by fun_prop : Measurable fun u : ℝ ↦ Real.exp (r₁ * u ^ β)).comp_aemeasurable
      hmeas.aemeasurable).aestronglyMeasurable
  have hpt : ∀ x : E,
      Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ≤
        Real.exp (r₂ * ‖s x - trueScore π x‖ ^ β) := fun x ↦
    Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right hr (Real.rpow_nonneg (norm_nonneg _) β))
  have hint₁ : Integrable (fun x ↦ Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β)) π := by
    refine hmgf.1.mono' hmeas_exp₁ (.of_forall fun x ↦ ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _)]; exact hpt x
  refine ⟨hint₁, ?_⟩
  set a : ℝ := r₂ / r₁
  have ha : 1 ≤ a := (one_le_div hr₁).mpr hr
  have hcvx : ConvexOn ℝ (Set.Ici (0 : ℝ)) (fun u : ℝ ↦ u ^ a) := convexOn_rpow ha
  have hcont_cvx : ContinuousOn (fun u : ℝ ↦ u ^ a) (Set.Ici (0 : ℝ)) :=
    (Continuous.rpow_const continuous_id fun _ ↦ Or.inr (zero_le_one.trans ha)).continuousOn
  have hcomp_eq : (fun x ↦ (Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β)) ^ a) =
      fun x ↦ Real.exp (r₂ * ‖s x - trueScore π x‖ ^ β) := by
    ext x
    rw [← Real.exp_mul, show r₁ * ‖s x - trueScore π x‖ ^ β * a =
      (r₁ * a) * ‖s x - trueScore π x‖ ^ β by ring,
      show r₁ * a = r₂ by dsimp [a]; exact mul_div_cancel₀ r₂ hr₁.ne']
  have hjensen : (∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π) ^ a ≤
      ∫ x, (Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β)) ^ a ∂π :=
    hcvx.map_integral_le hcont_cvx isClosed_Ici
      (.of_forall fun _ ↦ Real.exp_nonneg _) hint₁
      (by change Integrable (fun x ↦ (Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β)) ^ a) π
          rw [hcomp_eq]; exact hmgf.1)
  rw [hcomp_eq] at hjensen
  have h1le₁ : 1 ≤ ∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π := by
    calc (1 : ℝ) = ∫ _ : E, (1 : ℝ) ∂π := by simp
      _ ≤ ∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π :=
        integral_mono (integrable_const 1) hint₁ fun x ↦
          Real.one_le_exp (mul_nonneg hr₁.le (Real.rpow_nonneg (norm_nonneg _) β))
  have hpos₁ : 0 < ∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π := zero_lt_one.trans_le h1le₁
  have hlog := Real.log_le_log (Real.rpow_pos_of_pos hpos₁ a) hjensen
  rw [Real.log_rpow hpos₁] at hlog
  have hdiv : (1 / r₁) * Real.log (∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π) ≤
      (1 / r₂) * Real.log (∫ x, Real.exp (r₂ * ‖s x - trueScore π x‖ ^ β) ∂π) := by
    have hlog_eq : (1 / r₁) * Real.log (∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π) =
        (1 / r₂) * (a * Real.log (∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π)) := by
      dsimp [a]; field_simp [hr₁.ne', hr₂.ne']
    rw [hlog_eq]
    exact mul_le_mul_of_nonneg_left hlog (by positivity)
  have hnn₁ : 0 ≤ (1 / r₁) * Real.log (∫ x, Real.exp (r₁ * ‖s x - trueScore π x‖ ^ β) ∂π) :=
    mul_nonneg (by positivity) (Real.log_nonneg h1le₁)
  exact (Real.rpow_le_rpow hnn₁ hdiv (one_div_nonneg.mpr hβ.le)).trans hmgf.2

end ScoreError

end Papers.arxiv_2607_19004
