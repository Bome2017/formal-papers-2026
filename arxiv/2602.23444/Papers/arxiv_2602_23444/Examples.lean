module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang and Alp Yurtsever,
"Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization",
arXiv:2602.23444 (v1), https://arxiv.org/abs/2602.23444. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode,
Section 5). Modifications: mathematical statements and proofs translated and formalized in
Lean 4; no endorsement by the original authors is implied.
See README.md. -/

public import Papers.arxiv_2602_23444.ConvexConstant
public import Papers.arxiv_2602_23444.ConvexVarying
public import Papers.arxiv_2602_23444.Nonconvex

import PaperLib.Optimization.FirstOrder.ConvexGradient
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Binary Logistic Regression and Concrete Multi-Dimensional Instantiations

Binary logistic regression objective, Hilbert-space smoothness and convexity properties, and
full-batch parameter admissibility and `O(1 / t)` / `O(1 / t ^ 2)` convergence guarantees from
Section 6.1 of Zimeng Wang and Alp Yurtsever, *Generalized Stochastic Gradient Descent with Momentum
Methods for Smooth Optimization* (`arXiv:2602.23444v1`), together with concrete two-dimensional
Euclidean (`EuclideanSpace ℝ (Fin 2)`) and polymorphic Rademacher positive-variance
stochastic-oracle instantiations covering constant-parameter convex, time-varying convex,
nonconvex, and Polyak–Łojasiewicz bounds.

## Main declarations

* `Papers.arxiv_2602_23444.logisticSampleLoss`, `Papers.arxiv_2602_23444.binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.differentiable_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.differentiable_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.gradient_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.gradient_binaryLogisticRisk`: binary logistic sample loss and
  finite-sample risk (expressed via `Papers.arxiv_2602_23444.empiricalRisk`), global Fréchet
  differentiability, and explicit Hilbert-space gradient formulas.
* `Papers.arxiv_2602_23444.convexOn_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.convexOn_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.isLSmooth_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.isLSmooth_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.isLSmooth_binaryLogisticRisk_of_unit_of_binary`: global convexity and
  global `(1 / 4)`-smoothness of binary logistic regression under `‖a i‖ ≤ 1` and `|b i| ≤ 1`
  (covering unit-`ℓ_2`-normalized features and `{0, 1}` binary labels).
* `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_gd`,
  `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_heavyBall`,
  `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_nag_const`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_gd_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_heavyBall_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_nag_const_det`,
  `Papers.arxiv_2602_23444.suboptimality_binaryLogisticRisk_varying_det`: admissibility of the
  full-batch constant-parameter configurations (`GD`, `HB-const`, `NAG-const`), resulting
  deterministic `O(1 / t)` ergodic suboptimality bounds, and the deterministic `O(1 / t ^ 2)`
  `SGDM-varying` lookahead bound on `binaryLogisticRisk`.
* `Papers.arxiv_2602_23444.rademacherProb`, `Papers.arxiv_2602_23444.rademacherFiltration`,
  `Papers.arxiv_2602_23444.integral_rademacherProb`,
  `Papers.arxiv_2602_23444.rademacherStochGrad`,
  `Papers.arxiv_2602_23444.isConstStochasticGradOracle_rademacherStochGrad`,
  `Papers.arxiv_2602_23444.integral_norm_rademacherStochGrad_one_sub_sq`,
  `Papers.arxiv_2602_23444.rademacherVaryingStochGrad`,
  `Papers.arxiv_2602_23444.isStochasticGradOracle_rademacherVaryingStochGrad`,
  `Papers.arxiv_2602_23444.integral_norm_rademacherVaryingStochGrad_one_sub_sq`: concrete
  positive-variance filtered probability space on `Bool` and closed-loop constant-parameter and
  polymorphic time-varying unbiased stochastic gradient oracles with first-step variance `σ ^ 2`.
* `Papers.arxiv_2602_23444.gsgdmGenEta_ne_zero_of_eq_inv_three_mul`: uniform nonvanishing
  (`k ≥ 2`) of `gsgdmGenEta L 0 (1 / (3 * L)) k` for all `0 < L`.
* `Papers.arxiv_2602_23444.quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.strongConvexOn_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.convexOn_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.isLSmooth_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.isMinOn_quadTwoDimObjective_iff`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.suboptimality_varying_quadTwoDimObjective_det`,
  `Papers.arxiv_2602_23444.suboptimality_varying_quadTwoDimObjective_stoch`: `2`-strongly convex
  `4`-smooth anisotropic quadratic on `EuclideanSpace ℝ (Fin 2)` and instantiated constant and
  time-varying deterministic and stochastic convergence bounds.
* `Papers.arxiv_2602_23444.plTwoDimObjective`,
  `Papers.arxiv_2602_23444.not_convexOn_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.isLSmooth_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.isPolyakLojasiewicz_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.avg_grad_norm_sq_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.suboptimality_pl_plTwoDimObjective`: genuinely nonconvex `8`-smooth
  `(1 / 32)`-Polyak–Łojasiewicz objective on `EuclideanSpace ℝ (Fin 2)` and instantiated
  stationarity and linear function-gap convergence bounds.

## Source correspondence

From `main.tex`:

* Section 6.1 (`\eqref{prob:logistic}`, lines 1086–1115):
  `Papers.arxiv_2602_23444.logisticSampleLoss`, `Papers.arxiv_2602_23444.binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.gradient_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.gradient_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.convexOn_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.convexOn_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.isLSmooth_logisticSampleLoss`,
  `Papers.arxiv_2602_23444.isLSmooth_binaryLogisticRisk`,
  `Papers.arxiv_2602_23444.isLSmooth_binaryLogisticRisk_of_unit_of_binary`,
  `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_gd`,
  `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_heavyBall`,
  `Papers.arxiv_2602_23444.fullBatch_stepSize_admissible_nag_const`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_gd_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_heavyBall_det`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_binaryLogisticRisk_nag_const_det`,
  `Papers.arxiv_2602_23444.suboptimality_binaryLogisticRisk_varying_det`.
* Sections 3, 4.1, 4.2, and 5 (`\label{ass:s-bv}`, `\label{thm:pl}` concrete Euclidean
  instantiations):
  `Papers.arxiv_2602_23444.rademacherProb`, `Papers.arxiv_2602_23444.rademacherFiltration`,
  `Papers.arxiv_2602_23444.integral_rademacherProb`,
  `Papers.arxiv_2602_23444.rademacherStochGrad`,
  `Papers.arxiv_2602_23444.isConstStochasticGradOracle_rademacherStochGrad`,
  `Papers.arxiv_2602_23444.integral_norm_rademacherStochGrad_one_sub_sq`,
  `Papers.arxiv_2602_23444.rademacherVaryingStochGrad`,
  `Papers.arxiv_2602_23444.isStochasticGradOracle_rademacherVaryingStochGrad`,
  `Papers.arxiv_2602_23444.integral_norm_rademacherVaryingStochGrad_one_sub_sq`,
  `Papers.arxiv_2602_23444.gsgdmGenEta_ne_zero_of_eq_inv_three_mul`,
  `Papers.arxiv_2602_23444.quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.strongConvexOn_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.convexOn_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.isLSmooth_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.isMinOn_quadTwoDimObjective_iff`,
  `Papers.arxiv_2602_23444.ergodic_suboptimality_quadTwoDimObjective`,
  `Papers.arxiv_2602_23444.suboptimality_varying_quadTwoDimObjective_det`,
  `Papers.arxiv_2602_23444.suboptimality_varying_quadTwoDimObjective_stoch`,
  `Papers.arxiv_2602_23444.plTwoDimObjective`,
  `Papers.arxiv_2602_23444.not_convexOn_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.isLSmooth_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.isPolyakLojasiewicz_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.avg_grad_norm_sq_plTwoDimObjective`,
  `Papers.arxiv_2602_23444.suboptimality_pl_plTwoDimObjective`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Finset MeasureTheory Set
open scoped ENNReal InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2602_23444

/-! ### Scalar logistic loss calculus helpers -/

private lemma hasDerivAt_scalar_logistic (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) (-(1 + Real.exp s)⁻¹) s := by
  have hpos : 0 < 1 + Real.exp (-s) := by positivity
  have hexp : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp (-t)) (-Real.exp (-s)) s := by
    simpa using ((Real.hasDerivAt_exp (-s)).comp s (hasDerivAt_neg s)).const_add 1
  have hlog := (Real.hasDerivAt_log hpos.ne').comp s hexp
  have heq : (1 + Real.exp (-s))⁻¹ * (-Real.exp (-s)) = -(1 + Real.exp s)⁻¹ := by
    rw [Real.exp_neg]
    have he0 : Real.exp s ≠ 0 := (Real.exp_pos s).ne'
    have h1 : 1 + (Real.exp s)⁻¹ ≠ 0 := by positivity
    have h2 : 1 + Real.exp s ≠ 0 := by positivity
    field_simp [he0, h1, h2]; ring
  change HasDerivAt (fun t : ℝ ↦ Real.log (1 + Real.exp (-t)))
    ((1 + Real.exp (-s))⁻¹ * (-Real.exp (-s))) s at hlog
  rwa [heq] at hlog

private lemma hasDerivAt_neg_inv_one_add_exp (s : ℝ) :
    HasDerivAt (fun t : ℝ ↦ -(1 + Real.exp t)⁻¹) (Real.exp s / (1 + Real.exp s) ^ 2) s := by
  have hden : 1 + Real.exp s ≠ 0 := by positivity
  have hu : HasDerivAt (fun t : ℝ ↦ 1 + Real.exp t) (Real.exp s) s := by
    simpa using (Real.hasDerivAt_exp s).const_add 1
  have hneg := (hu.inv hden).neg
  change HasDerivAt (fun t : ℝ ↦ -(1 + Real.exp t)⁻¹) (-(-Real.exp s / (1 + Real.exp s) ^ 2)) s
    at hneg
  rwa [neg_div, neg_neg] at hneg

private lemma monotone_neg_inv_one_add_exp : Monotone (fun s : ℝ ↦ -(1 + Real.exp s)⁻¹) :=
  fun _ _ hst ↦ neg_le_neg (inv_anti₀ (by positivity) (by linarith [Real.exp_le_exp.mpr hst]))

private lemma abs_neg_inv_one_add_exp_sub_le (s t : ℝ) :
    |-(1 + Real.exp s)⁻¹ - -(1 + Real.exp t)⁻¹| ≤ (1 / 4 : ℝ) * |s - t| := by
  have hbd : ∀ u : ℝ, ‖Real.exp u / (1 + Real.exp u) ^ 2‖ ≤ (1 / 4 : ℝ) := fun u ↦ by
    rw [Real.norm_of_nonneg (by positivity), div_le_iff₀ (by positivity)]
    linarith [sq_nonneg (Real.exp u - 1)]
  have hmvt := Convex.norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun u ↦ -(1 + Real.exp u)⁻¹) (f' := fun u ↦ Real.exp u / (1 + Real.exp u) ^ 2)
    (fun u _ ↦ (hasDerivAt_neg_inv_one_add_exp u).hasDerivWithinAt)
    (fun u _ ↦ hbd u) convex_univ (Set.mem_univ t) (Set.mem_univ s)
  simpa only [Real.norm_eq_abs] using hmvt

private lemma convexOn_scalar_logistic :
    ConvexOn ℝ Set.univ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) := by
  have hdiff : Differentiable ℝ (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) :=
    fun s ↦ (hasDerivAt_scalar_logistic s).differentiableAt
  have hderiv : deriv (fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) = fun s ↦ -(1 + Real.exp s)⁻¹ :=
    funext fun s ↦ (hasDerivAt_scalar_logistic s).deriv
  exact Monotone.convexOn_univ_of_deriv hdiff (hderiv ▸ monotone_neg_inv_one_add_exp)

/-! ### Binary logistic regression objective, gradient, convexity, and smoothness -/

section LogisticInnerProduct

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Binary logistic sample loss `Real.log (1 + Real.exp (-b * ⟪x, a⟫_ℝ))` for feature vector `a : E`
and scalar label `b : ℝ`. -/
def logisticSampleLoss (a : E) (b : ℝ) (x : E) : ℝ :=
  Real.log (1 + Real.exp (-b * ⟪x, a⟫_ℝ))

theorem logisticSampleLoss_def (a : E) (b : ℝ) :
    logisticSampleLoss a b = fun x ↦ Real.log (1 + Real.exp (-b * ⟪x, a⟫_ℝ)) := rfl

@[simp, grind =] theorem logisticSampleLoss_apply (a : E) (b : ℝ) (x : E) :
    logisticSampleLoss a b x = Real.log (1 + Real.exp (-b * ⟪x, a⟫_ℝ)) := rfl

/-- Finite-sample binary logistic regression risk defined via `empiricalRisk`:
`(n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪x, a i⟫_ℝ))`. -/
def binaryLogisticRisk (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ) (x : E) : ℝ :=
  empiricalRisk n (fun x i ↦ logisticSampleLoss (a i) (b i) x) id x

theorem binaryLogisticRisk_def (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ) :
    binaryLogisticRisk n a b =
      empiricalRisk n (fun x i ↦ logisticSampleLoss (a i) (b i) x) id := rfl

@[simp, grind =] theorem binaryLogisticRisk_apply (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ)
    (x : E) :
    binaryLogisticRisk n a b x =
      (n : ℝ)⁻¹ * ∑ i : Fin n, Real.log (1 + Real.exp (-b i * ⟪x, a i⟫_ℝ)) := by
  simp only [binaryLogisticRisk_def, empiricalRisk_apply, logisticSampleLoss_apply, id_eq]

private lemma hasFDerivAt_logisticSampleLoss (a : E) (b : ℝ) (x : E) :
    HasFDerivAt (logisticSampleLoss a b)
      (innerSL ℝ ((-b * (1 + Real.exp (b * ⟪x, a⟫_ℝ))⁻¹) • a)) x := by
  have hlin : HasFDerivAt (fun y : E ↦ b * ⟪y, a⟫_ℝ) (innerSL ℝ (b • a)) x := by
    have heq : (fun y : E ↦ b * ⟪y, a⟫_ℝ) = fun y ↦ innerSL ℝ (b • a) y := by
      ext y; simp [real_inner_comm]
    exact heq ▸ (innerSL ℝ (b • a)).hasFDerivAt
  have hcomp := (hasDerivAt_scalar_logistic (b * ⟪x, a⟫_ℝ)).comp_hasFDerivAt x hlin
  have hfn : ((fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) ∘ fun y : E ↦ b * ⟪y, a⟫_ℝ) =
      logisticSampleLoss a b := by ext y; simp [logisticSampleLoss_apply, neg_mul]
  rw [hfn] at hcomp
  refine hcomp.congr_fderiv ?_
  ext v; simp only [smul_apply, innerSL_apply_apply, real_inner_smul_left, smul_eq_mul]; ring

/-- Global Fréchet differentiability of `logisticSampleLoss a b` on any real inner product space. -/
theorem differentiable_logisticSampleLoss (a : E) (b : ℝ) :
    Differentiable ℝ (logisticSampleLoss a b) :=
  fun x ↦ (hasFDerivAt_logisticSampleLoss a b x).differentiableAt

/-- Global Fréchet differentiability of `binaryLogisticRisk n a b` on any real inner product
space. -/
theorem differentiable_binaryLogisticRisk (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ) :
    Differentiable ℝ (binaryLogisticRisk n a b) := fun x ↦ by
  have hsum : DifferentiableAt ℝ (fun y ↦ ∑ i : Fin n, logisticSampleLoss (a i) (b i) y) x := by
    convert DifferentiableAt.sum (u := (Finset.univ : Finset (Fin n)))
      (A := fun i (y : E) ↦ logisticSampleLoss (a i) (b i) y)
      (fun i _ ↦ differentiable_logisticSampleLoss (a i) (b i) x) using 1
    ext y; simp
  have hfn : binaryLogisticRisk n a b =
      fun y ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, logisticSampleLoss (a i) (b i) y := by ext y; simp
  exact hfn ▸ hsum.const_mul (n : ℝ)⁻¹

/-- Global convexity of `logisticSampleLoss a b` on `Set.univ`. -/
theorem convexOn_logisticSampleLoss (a : E) (b : ℝ) :
    ConvexOn ℝ Set.univ (logisticSampleLoss a b) := by
  let L : E →ₗ[ℝ] ℝ := (b • innerSL ℝ a).toLinearMap
  have hfn : ((fun t : ℝ ↦ Real.log (1 + Real.exp (-t))) ∘ L) = logisticSampleLoss a b := by
    ext x; simp [L, real_inner_comm, neg_mul]
  simpa only [Set.preimage_univ, hfn] using convexOn_scalar_logistic.comp_linearMap L

/-- Global convexity of `binaryLogisticRisk n a b` on `Set.univ`. -/
theorem convexOn_binaryLogisticRisk (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ) :
    ConvexOn ℝ Set.univ (binaryLogisticRisk n a b) := by
  rw [binaryLogisticRisk_def]
  exact convexOn_empiricalRisk n fun i ↦ convexOn_logisticSampleLoss (a i) (b i)

end LogisticInnerProduct

section LogisticHilbert

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Explicit Hilbert-space gradient of `logisticSampleLoss a b` at `x : E`. -/
@[simp, grind =] theorem gradient_logisticSampleLoss (a : E) (b : ℝ) (x : E) :
    gradient (logisticSampleLoss a b) x = (-b * (1 + Real.exp (b * ⟪x, a⟫_ℝ))⁻¹) • a :=
  (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_logisticSampleLoss a b x)).gradient

/-- Explicit Hilbert-space gradient of `binaryLogisticRisk n a b` at `x : E`. -/
theorem gradient_binaryLogisticRisk (n : ℕ) (a : Fin n → E) (b : Fin n → ℝ) (x : E) :
    gradient (binaryLogisticRisk n a b) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, (-b i * (1 + Real.exp (b i * ⟪x, a i⟫_ℝ))⁻¹) • a i := by
  rw [binaryLogisticRisk_def,
    gradient_empiricalRisk n (fun i ↦ differentiable_logisticSampleLoss (a i) (b i) x)]
  simp only [id_eq, gradient_logisticSampleLoss]

private lemma norm_gradient_logisticSampleLoss_sub_le (a : E) (b : ℝ) (x y : E) :
    ‖gradient (logisticSampleLoss a b) y - gradient (logisticSampleLoss a b) x‖ ≤
      (b ^ 2 * ‖a‖ ^ 2 / 4) * ‖y - x‖ := by
  rw [gradient_logisticSampleLoss, gradient_logisticSampleLoss, ← sub_smul, norm_smul,
    Real.norm_eq_abs]
  have hsub : -b * (1 + Real.exp (b * ⟪y, a⟫_ℝ))⁻¹ - -b * (1 + Real.exp (b * ⟪x, a⟫_ℝ))⁻¹ =
      b * (-(1 + Real.exp (b * ⟪y, a⟫_ℝ))⁻¹ - -(1 + Real.exp (b * ⟪x, a⟫_ℝ))⁻¹) := by ring
  rw [hsub, abs_mul]
  have hlip := abs_neg_inv_one_add_exp_sub_le (b * ⟪y, a⟫_ℝ) (b * ⟪x, a⟫_ℝ)
  have hinner : |b * ⟪y, a⟫_ℝ - b * ⟪x, a⟫_ℝ| ≤ |b| * (‖y - x‖ * ‖a‖) := by
    rw [← mul_sub, ← inner_sub_left, abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_real_inner_le_norm (y - x) a) (abs_nonneg b)
  have hstep1 : |b| * |-(1 + Real.exp (b * ⟪y, a⟫_ℝ))⁻¹ - -(1 + Real.exp (b * ⟪x, a⟫_ℝ))⁻¹| ≤
      |b| * ((1 / 4 : ℝ) * (|b| * (‖y - x‖ * ‖a‖))) :=
    mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hinner (by positivity)))
      (abs_nonneg b)
  have hmul := mul_le_mul_of_nonneg_right hstep1 (norm_nonneg a)
  have halg : |b| * ((1 / 4 : ℝ) * (|b| * (‖y - x‖ * ‖a‖))) * ‖a‖ =
      (b ^ 2 * ‖a‖ ^ 2 / 4) * ‖y - x‖ := by
    calc |b| * ((1 / 4 : ℝ) * (|b| * (‖y - x‖ * ‖a‖))) * ‖a‖
        = ((|b| ^ 2) * ‖a‖ ^ 2 / 4) * ‖y - x‖ := by ring
      _ = (b ^ 2 * ‖a‖ ^ 2 / 4) * ‖y - x‖ := by rw [sq_abs]
  rwa [halg] at hmul

/-- Global `(1 / 4)`-smoothness of `logisticSampleLoss a b` whenever `‖a‖ ≤ 1` and `|b| ≤ 1`. -/
theorem isLSmooth_logisticSampleLoss {a : E} {b : ℝ} (ha : ‖a‖ ≤ 1) (hb : |b| ≤ 1) :
    IsLSmooth (1 / 4) (logisticSampleLoss a b) := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, differentiable_logisticSampleLoss a b, fun x y ↦ ?_⟩
  have hb2 : b ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg b]
  have ha2 : ‖a‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg a]
  have hprod : b ^ 2 * ‖a‖ ^ 2 / 4 ≤ 1 / 4 := by nlinarith [sq_nonneg b, sq_nonneg ‖a‖]
  exact (norm_gradient_logisticSampleLoss_sub_le a b x y).trans
    (mul_le_mul_of_nonneg_right hprod (norm_nonneg (y - x)))

/-- Global `(1 / 4)`-smoothness of `binaryLogisticRisk n a b` whenever every feature vector
satisfies `‖a i‖ ≤ 1` and every label satisfies `|b i| ≤ 1`. -/
theorem isLSmooth_binaryLogisticRisk {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1) :
    IsLSmooth (1 / 4) (binaryLogisticRisk n a b) := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, differentiable_binaryLogisticRisk n a b, fun x y ↦ ?_⟩
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [gradient_binaryLogisticRisk]
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr hn
    rw [gradient_binaryLogisticRisk, gradient_binaryLogisticRisk, ← smul_sub,
      ← Finset.sum_sub_distrib, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hn_pos.le)]
    have hsum : ‖∑ i : Fin n,
        (((-b i * (1 + Real.exp (b i * ⟪y, a i⟫_ℝ))⁻¹) • a i) -
          ((-b i * (1 + Real.exp (b i * ⟪x, a i⟫_ℝ))⁻¹) • a i))‖ ≤
        ∑ _i : Fin n, (1 / 4 : ℝ) * ‖y - x‖ := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun i _ ↦ ?_)
      simpa only [gradient_logisticSampleLoss] using
        (isLSmooth_logisticSampleLoss (ha i) (hb i)).lipschitz_gradient x y
    have hmul := mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr hn_pos.le)
    simpa [Finset.sum_const, nsmul_eq_mul, hn_pos.ne'] using hmul

/-- Global `(1 / 4)`-smoothness of `binaryLogisticRisk n a b` for unit-`ℓ_2`-normalized feature
vectors `‖a i‖ = 1` and binary labels `b i ∈ ({0, 1} : Set ℝ)`. -/
theorem isLSmooth_binaryLogisticRisk_of_unit_of_binary {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ}
    (ha : ∀ i : Fin n, ‖a i‖ = 1) (hb : ∀ i : Fin n, b i ∈ ({0, 1} : Set ℝ)) :
    IsLSmooth (1 / 4) (binaryLogisticRisk n a b) := by
  refine isLSmooth_binaryLogisticRisk (fun i ↦ (ha i).le) fun i ↦ ?_
  rcases hb i with h0 | h1
  · rw [h0]; norm_num
  · rw [Set.mem_singleton_iff.mp h1]; norm_num

/-! ### Full-batch parameter admissibility and `O(1 / t)` logistic regression convergence -/

private lemma fullBatch_stepSize_admissible_gd {L : ℝ} (hL : 0 < L) :
    (0 : ℝ) ∈ Set.Ico 0 1 ∧ 0 ≤ 1 / L ∧ 1 / L ≤ 1 / L ∧ -(1 / L) < 0 ∧
      (0 : ℝ) ≤ 1 / L + (2 * 0 - 1) / (1 - 0) * (1 / L) := by
  refine ⟨⟨le_rfl, zero_lt_one⟩, by positivity, le_rfl, neg_lt_zero.mpr (by positivity), ?_⟩
  ring_nf; exact le_rfl

private lemma fullBatch_stepSize_admissible_heavyBall {L β : ℝ} (hL : 0 < L)
    (hβ : β ∈ Set.Ico 0 1) :
    β ∈ Set.Ico 0 1 ∧ (0 : ℝ) ≤ 0 ∧ 0 ≤ 1 / L ∧ -(0 : ℝ) < 1 / L ∧
      1 / L ≤ 1 / L + (2 * β - 1) / (1 - β) * 0 :=
  ⟨hβ, le_rfl, by positivity, by simpa using one_div_pos.mpr hL, by simp⟩

private lemma fullBatch_stepSize_admissible_nag_const {L β : ℝ} (hL : 0 < L)
    (hβ : β ∈ Set.Ico 0 1) :
    β ∈ Set.Ico 0 1 ∧ 0 ≤ 1 / L ∧ 1 / L ≤ 1 / L ∧ -(1 / L) < β / ((1 - β) * L) ∧
      β / ((1 - β) * L) ≤ 1 / L + (2 * β - 1) / (1 - β) * (1 / L) := by
  have h1β : 0 < 1 - β := sub_pos.mpr hβ.2
  have hη_nn : 0 ≤ β / ((1 - β) * L) := div_nonneg hβ.1 (mul_pos h1β hL).le
  refine ⟨hβ, by positivity, le_rfl, lt_of_lt_of_le (neg_lt_zero.mpr (by positivity)) hη_nn, ?_⟩
  have h1β0 : 1 - β ≠ 0 := h1β.ne'
  have hL0 : L ≠ 0 := hL.ne'
  have heq : 1 / L + (2 * β - 1) / (1 - β) * (1 / L) = β / ((1 - β) * L) := by
    field_simp [h1β0, hL0]; ring
  rw [heq]

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for constant-parameter generalized SGDM on
`binaryLogisticRisk n a b` with `‖a i‖ ≤ 1`, `|b i| ≤ 1`, `β ∈ [0, 1)`, `0 ≤ γ ≤ 4`, and
`-γ < η ≤ 4 + (2 * β - 1) / (1 - β) * γ`. -/
theorem ergodic_suboptimality_binaryLogisticRisk_det
    {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ} {β γ η : ℝ} {x₁ xStar : E}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hmin : IsMinOn (binaryLogisticRisk n a b) Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1) (hγ0 : 0 ≤ γ) (hγ4 : γ ≤ 4)
    (hη_gt : -γ < η) (hη_le : η ≤ 4 + (2 * β - 1) / (1 - β) * γ)
    {t : ℕ} (ht : 1 ≤ t) :
    binaryLogisticRisk n a b
        (ergodicAvg (gsgdmConstDetIter β γ η x₁ (gradient (binaryLogisticRisk n a b))) t) -
        binaryLogisticRisk n a b xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (2 * (γ + η) * t) +
        β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
          γ * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2 / 2) / ((1 - β) * t) := by
  have h4 : (4 : ℝ) = 1 / (1 / 4 : ℝ) := by norm_num
  exact ergodic_suboptimality_convex_const_det (isLSmooth_binaryLogisticRisk ha hb)
    (convexOn_binaryLogisticRisk n a b) hmin hβ hγ0 (h4 ▸ hγ4) hη_gt (h4 ▸ hη_le) ht

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for full-batch gradient descent
(`β = 0, γ = 1 / L = 4, η = 0`) on `binaryLogisticRisk n a b`. -/
theorem ergodic_suboptimality_binaryLogisticRisk_gd_det
    {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ} {x₁ xStar : E}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hmin : IsMinOn (binaryLogisticRisk n a b) Set.univ xStar) {t : ℕ} (ht : 1 ≤ t) :
    binaryLogisticRisk n a b
        (ergodicAvg (gsgdmConstDetIter 0 4 0 x₁ (gradient (binaryLogisticRisk n a b))) t) -
        binaryLogisticRisk n a b xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (8 * t) := by
  obtain ⟨hβ0, hγ0, hγL, hη_gt, hη_le⟩ :=
    fullBatch_stepSize_admissible_gd (L := 1 / 4) (by norm_num)
  have h4 : 1 / (1 / 4 : ℝ) = 4 := by norm_num
  rw [h4] at hγ0 hγL hη_gt hη_le
  have h := ergodic_suboptimality_binaryLogisticRisk_det (x₁ := x₁) ha hb hmin hβ0 hγ0 hγL
    hη_gt hη_le ht
  have hrhs : ‖x₁ - xStar‖ ^ 2 / (2 * ((4 : ℝ) + 0) * t) +
      0 * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
        4 * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2 / 2) / ((1 - 0) * t) =
      ‖x₁ - xStar‖ ^ 2 / (8 * t) := by ring
  rwa [hrhs] at h

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for full-batch constant-parameter
heavy-ball (`γ = 0, η = 1 / L = 4`) on `binaryLogisticRisk n a b` with `β ∈ [0, 1)`. -/
theorem ergodic_suboptimality_binaryLogisticRisk_heavyBall_det
    {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ} {β : ℝ} {x₁ xStar : E}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hmin : IsMinOn (binaryLogisticRisk n a b) Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1) {t : ℕ} (ht : 1 ≤ t) :
    binaryLogisticRisk n a b
        (ergodicAvg (gsgdmConstDetIter β 0 4 x₁ (gradient (binaryLogisticRisk n a b))) t) -
        binaryLogisticRisk n a b xStar ≤
      ‖x₁ - xStar‖ ^ 2 / (8 * t) +
        β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar) / ((1 - β) * t) := by
  obtain ⟨_, hγ0, hγL, hη_gt, hη_le⟩ :=
    fullBatch_stepSize_admissible_heavyBall (L := 1 / 4) (by norm_num) hβ
  have h4 : 1 / (1 / 4 : ℝ) = 4 := by norm_num
  rw [h4] at hγL hη_gt hη_le
  have h := ergodic_suboptimality_binaryLogisticRisk_det (x₁ := x₁) ha hb hmin hβ hγ0 hγL
    hη_gt hη_le ht
  have hrhs : ‖x₁ - xStar‖ ^ 2 / (2 * ((0 : ℝ) + 4) * t) +
      β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
        0 * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2 / 2) / ((1 - β) * t) =
      ‖x₁ - xStar‖ ^ 2 / (8 * t) +
        β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar) / ((1 - β) * t) := by
    ring
  rwa [hrhs] at h

/-- Deterministic `O(1 / t)` ergodic suboptimality bound for full-batch constant-parameter Nesterov
accelerated gradient (`γ = 1 / L = 4, η = β / ((1 - β) * L) = 4 * β / (1 - β)`) on
`binaryLogisticRisk n a b` with `β ∈ [0, 1)`. -/
theorem ergodic_suboptimality_binaryLogisticRisk_nag_const_det
    {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ} {β : ℝ} {x₁ xStar : E}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hmin : IsMinOn (binaryLogisticRisk n a b) Set.univ xStar)
    (hβ : β ∈ Set.Ico 0 1) {t : ℕ} (ht : 1 ≤ t) :
    binaryLogisticRisk n a b
        (ergodicAvg (gsgdmConstDetIter β 4 (4 * β / (1 - β)) x₁
          (gradient (binaryLogisticRisk n a b))) t) -
        binaryLogisticRisk n a b xStar ≤
      (1 - β) * ‖x₁ - xStar‖ ^ 2 / (8 * t) +
        β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
          2 * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2) / ((1 - β) * t) := by
  have h := ergodic_suboptimality_nag_const_det (x₁ := x₁) (γ := 4)
    (isLSmooth_binaryLogisticRisk ha hb) (convexOn_binaryLogisticRisk n a b) hmin hβ
    (by norm_num) (by norm_num) ht
  have hη : β * 4 / (1 - β) = 4 * β / (1 - β) := by ring
  have hrhs : (1 - β) * ‖x₁ - xStar‖ ^ 2 / (2 * 4 * (t : ℝ)) +
      β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
        4 * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2 / 2) / ((1 - β) * t) =
      (1 - β) * ‖x₁ - xStar‖ ^ 2 / (8 * t) +
        β * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
          2 * ‖gradient (binaryLogisticRisk n a b) x₁‖ ^ 2) / ((1 - β) * t) := by ring
  rwa [hη, hrhs] at h

/-- Deterministic `O(1 / t ^ 2)` convergence at the lookahead point `y_t` for full-batch
time-varying generalized SGDM (`SGDM-varying`, `γ = 1 / L = 4`) on `binaryLogisticRisk n a b`
with `‖a i‖ ≤ 1`, `|b i| ≤ 1`, and `β₁ ∈ [0, 1)` relative to any comparison point `xStar : E`. -/
theorem suboptimality_binaryLogisticRisk_varying_det
    {n : ℕ} {a : Fin n → E} {b : Fin n → ℝ} {β₁ : ℝ} {x₁ xStar : E}
    (ha : ∀ i : Fin n, ‖a i‖ ≤ 1) (hb : ∀ i : Fin n, |b i| ≤ 1)
    (hβ₁ : β₁ ∈ Set.Ico 0 1) {t : ℕ} (ht : 1 ≤ t) :
    let β := gsgdmGenBeta (1 / 4) β₁ 4
    let γ : ℕ → ℝ := fun _ ↦ 4
    let η := gsgdmGenEta (1 / 4) β₁ 4
    binaryLogisticRisk n a b
        (gsgdmLookaheadY β γ η x₁
          (fun k ↦ gradient (binaryLogisticRisk n a b)
            (gsgdmDetIter β γ η x₁ (gradient (binaryLogisticRisk n a b)) k)) t) -
        binaryLogisticRisk n a b xStar ≤
      2 * (binaryLogisticRisk n a b x₁ - binaryLogisticRisk n a b xStar +
          (1 / 4) * ‖x₁ - xStar‖ ^ 2) / ((t : ℝ) * ((t : ℝ) + 1)) := by
  dsimp only
  have h := suboptimality_convex_varying_det (x₁ := x₁) (xStar := xStar)
    (isLSmooth_binaryLogisticRisk ha hb) (convexOn_binaryLogisticRisk n a b) hβ₁ ht
  have h4 : 1 / (1 / 4 : ℝ) = 4 := by norm_num
  rw [h4] at h
  exact h

end LogisticHilbert

/-! ### Positive-variance Rademacher filtered probability space and stochastic oracle on `ℝ²` -/

section RademacherOracle

/-- Uniform probability measure `(1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)` on
`Bool`. -/
def rademacherProb : Measure Bool :=
  (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false)

theorem rademacherProb_def :
    rademacherProb = (1 / 2 : ℝ≥0∞) • (Measure.dirac true + Measure.dirac false) := rfl

instance instIsProbabilityMeasureRademacherProb : IsProbabilityMeasure rademacherProb where
  measure_univ := by
    rw [rademacherProb_def, smul_apply, add_apply, Measure.dirac_apply' _ .univ,
      Measure.dirac_apply' _ .univ]
    simp only [Set.mem_univ, Set.indicator_of_mem, Pi.one_apply, smul_eq_mul, one_div]
    rw [show (1 : ℝ≥0∞) + 1 = 2 by norm_num]
    exact ENNReal.inv_mul_cancel (by norm_num) (by norm_num)

/-- Two-stage filtration on `Bool` with `rademacherFiltration 0 = ⊥` and
`rademacherFiltration (k + 1) = ⊤`. -/
def rademacherFiltration : Filtration ℕ (inferInstance : MeasurableSpace Bool) where
  seq
    | 0 => ⊥
    | _ + 1 => ⊤
  mono' i j hij := by
    cases i with
    | zero => exact bot_le
    | succ _ => cases j with | zero => omega | succ _ => exact le_rfl
  le' i := by cases i <;> exact le_top

@[simp, grind =] theorem rademacherFiltration_zero : rademacherFiltration 0 = ⊥ := rfl

@[simp, grind =] theorem rademacherFiltration_succ (k : ℕ) :
    rademacherFiltration (k + 1) = ⊤ := rfl

theorem rademacherFiltration_def (k : ℕ) :
    rademacherFiltration k = if k = 0 then ⊥ else ⊤ := by cases k <;> rfl

private lemma stronglyMeasurable_of_bool {F : Type*} [NormedAddCommGroup F] (φ : Bool → F) :
    StronglyMeasurable φ := by
  have heq : φ = Set.indicator {true} (fun _ ↦ φ true) +
      Set.indicator {true}ᶜ (fun _ ↦ φ false) := by ext b; cases b <;> simp
  have ht : MeasurableSet ({true} : Set Bool) := trivial
  exact heq ▸ (stronglyMeasurable_const.indicator ht).add
    (stronglyMeasurable_const.indicator ht.compl)

/-- Closed-form Bochner integral `(1 / 2 : ℝ) • (φ true + φ false)` over `rademacherProb`. -/
theorem integral_rademacherProb {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [CompleteSpace F] (φ : Bool → F) :
    ∫ ω, φ ω ∂rademacherProb = (1 / 2 : ℝ) • (φ true + φ false) := by
  have hsm := stronglyMeasurable_of_bool φ
  have ht : Integrable φ (Measure.dirac true) := ⟨hsm.aestronglyMeasurable, by simp⟩
  have hf : Integrable φ (Measure.dirac false) := ⟨hsm.aestronglyMeasurable, by simp⟩
  rw [rademacherProb_def, integral_smul_measure, integral_add_measure ht hf,
    integral_dirac' φ true hsm, integral_dirac' φ false hsm,
    show (1 / 2 : ℝ≥0∞).toReal = (1 / 2 : ℝ) by norm_num]

private lemma memLp_rademacherProb {F : Type*} [NormedAddCommGroup F] (φ : Bool → F) :
    MemLp φ 2 rademacherProb := by
  refine MemLp.of_bound (stronglyMeasurable_of_bool φ).aestronglyMeasurable
    (max ‖φ true‖ ‖φ false‖) (Filter.Eventually.of_forall fun ω ↦ ?_)
  cases ω <;> [exact le_max_right _ _; exact le_max_left _ _]

private lemma gsgdmConstMomentum_congr_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℝ) {g₁ g₂ : ℕ → E} :
    ∀ {k : ℕ}, (∀ j ≤ k, g₁ j = g₂ j) → gsgdmConstMomentum β g₁ k = gsgdmConstMomentum β g₂ k
  | 0, _ => by simp
  | n + 1, h => by
    rw [gsgdmConstMomentum_succ, gsgdmConstMomentum_succ,
      gsgdmConstMomentum_congr_le β (fun j hj ↦ h j (Nat.le_succ_of_le hj)), h (n + 1) le_rfl]

private lemma gsgdmConstIter_congr_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β γ η : ℝ) (x₁ : E) {g₁ g₂ : ℕ → E} :
    ∀ {k : ℕ}, (∀ j < k, g₁ j = g₂ j) → gsgdmConstIter β γ η x₁ g₁ k = gsgdmConstIter β γ η x₁ g₂ k
  | 0, _ => by simp
  | 1, _ => by simp
  | n + 2, h => by
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [gsgdmConstIter_succ_of_one_le _ _ _ _ _ hn1, gsgdmConstIter_succ_of_one_le _ _ _ _ _ hn1,
      gsgdmConstIter_congr_lt β γ η x₁ (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h (n + 1) (Nat.lt_succ_self (n + 1)),
      gsgdmConstMomentum_congr_le β (fun j hj ↦ h j (Nat.lt_succ_of_le hj))]

/-- Closed-loop stochastic gradient sequence on `(Bool, rademacherProb)` injecting Rademacher noise
`(if ω then σ else -σ) • EuclideanSpace.single 0 1` at step `k = 1` and evaluating exact gradients
along the resulting constant-parameter G-SGDM trajectory for `k ≥ 2`. -/
def rademacherStochGrad (f : EuclideanSpace ℝ (Fin 2) → ℝ) (σ β γ η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin 2)) : ℕ → Bool → EuclideanSpace ℝ (Fin 2)
  | 0, _ => 0
  | 1, ω => gradient f x₁ + (if ω then σ else -σ) • EuclideanSpace.single 0 1
  | n + 2, ω =>
    gradient f (gsgdmConstIter β γ η x₁
      (fun j ↦ if j < n + 2 then rademacherStochGrad f σ β γ η x₁ j ω else 0) (n + 2))
termination_by k _ => k

@[simp, grind =] theorem rademacherStochGrad_zero (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    rademacherStochGrad f σ β γ η x₁ 0 ω = 0 := by rw [rademacherStochGrad]

@[simp, grind =] theorem rademacherStochGrad_one (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    rademacherStochGrad f σ β γ η x₁ 1 ω =
      gradient f x₁ + (if ω then σ else -σ) • EuclideanSpace.single 0 1 := by
  rw [rademacherStochGrad]

/-- For every `k ≥ 2`, `rademacherStochGrad` evaluates the exact gradient along the trajectory. -/
@[simp, grind =] theorem rademacherStochGrad_of_two_le (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) {k : ℕ} (hk : 2 ≤ k) (ω : Bool) :
    rademacherStochGrad f σ β γ η x₁ k ω =
      gradient f (gsgdmConstIter β γ η x₁
        (fun j ↦ rademacherStochGrad f σ β γ η x₁ j ω) k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [rademacherStochGrad]
  congr 1
  exact gsgdmConstIter_congr_lt β γ η x₁ fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h

theorem rademacherStochGrad_def (f : EuclideanSpace ℝ (Fin 2) → ℝ) (σ β γ η : ℝ)
    (x₁ : EuclideanSpace ℝ (Fin 2)) (k : ℕ) (ω : Bool) :
    rademacherStochGrad f σ β γ η x₁ k ω =
      if k = 0 then 0
      else if k = 1 then gradient f x₁ + (if ω then σ else -σ) • EuclideanSpace.single 0 1
      else gradient f (gsgdmConstIter β γ η x₁
        (fun j ↦ rademacherStochGrad f σ β γ η x₁ j ω) k) := by
  match k with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [rademacherStochGrad_of_two_le f σ β γ η x₁ (by omega : 2 ≤ n + 2) ω,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

private lemma norm_single_zero_fin_two_sq :
    ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ ^ 2 = 1 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; simp

/-- Pointwise squared norm `σ ^ 2` of the step-1 Rademacher stochastic gradient noise. -/
theorem norm_rademacherStochGrad_one_sub_sq (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) (ω : Bool) :
    ‖rademacherStochGrad f σ β γ η x₁ 1 ω - gradient f x₁‖ ^ 2 = σ ^ 2 := by
  rw [rademacherStochGrad_one, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
    norm_single_zero_fin_two_sq, mul_one]
  cases ω <;> simp

/-- Exact variance `σ ^ 2` of the step-1 Rademacher stochastic gradient on `(Bool, rademacherProb)`.
For `0 < σ`, this variance is strictly positive. -/
theorem integral_norm_rademacherStochGrad_one_sub_sq (f : EuclideanSpace ℝ (Fin 2) → ℝ)
    (σ β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    ∫ ω, ‖rademacherStochGrad f σ β γ η x₁ 1 ω - gradient f x₁‖ ^ 2 ∂rademacherProb = σ ^ 2 := by
  simp only [norm_rademacherStochGrad_one_sub_sq, integral_const, probReal_univ, one_smul]

/-- For any `L`-smooth objective `f : EuclideanSpace ℝ (Fin 2) → ℝ` and `0 ≤ σ`,
`rademacherStochGrad f σ β γ η x₁` satisfies `IsConstStochasticGradOracle` with respect to
`rademacherFiltration` and `rademacherProb`. -/
theorem isConstStochasticGradOracle_rademacherStochGrad
    {f : EuclideanSpace ℝ (Fin 2) → ℝ} {L σ : ℝ} (hsmooth : IsLSmooth L f) (hσ : 0 ≤ σ)
    (β γ η : ℝ) (x₁ : EuclideanSpace ℝ (Fin 2)) :
    IsConstStochasticGradOracle rademacherFiltration rademacherProb f L σ β γ η x₁
      (rademacherStochGrad f σ β γ η x₁) := by
  rw [isConstStochasticGradOracle_iff, isStochasticGradOracle_iff]
  let g := rademacherStochGrad f σ β γ η x₁
  have htop_eq : (⊤ : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) :=
    top_unique fun _ _ ↦ trivial
  refine ⟨hsmooth, hσ, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [rademacherFiltration_succ, htop_eq]
    exact stronglyMeasurable_of_bool (g (n + 1))
  · exact fun k _ ↦ memLp_rademacherProb (g k)
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, rademacherFiltration_zero, condExp_bot]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only
      rw [gsgdmIter_one, integral_rademacherProb]
      simp only [rademacherStochGrad_one, ↓reduceIte, Bool.false_eq_true]
      module
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hfilt : rademacherFiltration (n + 2 - 1) = (inferInstance : MeasurableSpace Bool) :=
        (rademacherFiltration_succ n).trans htop_eq
      rw [hfilt, condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_of_bool (g (n + 2)))
        ((memLp_rademacherProb (g (n + 2))).integrable one_le_two)]
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa only [g, gsgdmConstIter_eq] using
          rademacherStochGrad_of_two_le f σ β γ η x₁ (by omega : 2 ≤ n + 2) ω
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hfn : (fun ω ↦ ‖g 1 ω -
          gradient f (gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ (fun j ↦ g j ω) 1)‖ ^ 2) =
          fun _ ↦ σ ^ 2 := by
        ext ω
        simpa only [g, gsgdmIter_one] using norm_rademacherStochGrad_one_sub_sq f σ β γ η x₁ ω
      rw [Nat.sub_self, rademacherFiltration_zero, hfn, condExp_bot]
      exact Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [integral_const, probReal_univ, one_smul]
    · have hfn : (fun ω ↦ ‖g k ω -
          gradient f (gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ (fun j ↦ g j ω) k)‖ ^ 2) =
          0 := by
        ext ω
        have heq := rademacherStochGrad_of_two_le f σ β γ η x₁ hk2 ω
        rw [gsgdmConstIter_eq] at heq; simp [g, heq]
      rw [hfn, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg σ

end RademacherOracle

private lemma gsgdmMomentum_congr_le {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β : ℕ → ℝ) {g₁ g₂ : ℕ → E} :
    ∀ {k : ℕ}, (∀ j ≤ k, g₁ j = g₂ j) → gsgdmMomentum β g₁ k = gsgdmMomentum β g₂ k
  | 0, _ => by simp
  | n + 1, h => by
    rw [gsgdmMomentum_succ, gsgdmMomentum_succ,
      gsgdmMomentum_congr_le β (fun j hj ↦ h j (Nat.le_succ_of_le hj)), h (n + 1) le_rfl]

private lemma gsgdmIter_congr_lt {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β γ η : ℕ → ℝ) (x₁ : E) {g₁ g₂ : ℕ → E} :
    ∀ {k : ℕ}, (∀ j < k, g₁ j = g₂ j) → gsgdmIter β γ η x₁ g₁ k = gsgdmIter β γ η x₁ g₂ k
  | 0, _ => by simp
  | 1, _ => by simp
  | n + 2, h => by
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hn1, gsgdmIter_succ_of_one_le _ _ _ _ _ hn1,
      gsgdmIter_congr_lt β γ η x₁ (fun j hj ↦ h j (Nat.lt_succ_of_lt hj)),
      h (n + 1) (Nat.lt_succ_self (n + 1)),
      gsgdmMomentum_congr_le β (fun j hj ↦ h j (Nat.lt_succ_of_le hj))]

section RademacherVaryingOracle

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Closed-loop time-varying stochastic gradient sequence on `(Bool, rademacherProb)` injecting
Rademacher noise `(if ω then σ else -σ) • dir` at step `k = 1` along unit vector `dir : E` and
evaluating exact gradients along the resulting `gsgdmIter` trajectory for `k ≥ 2`. -/
def rademacherVaryingStochGrad (f : E → ℝ) (σ : ℝ) (β γ η : ℕ → ℝ)
    (x₁ dir : E) : ℕ → Bool → E
  | 0, _ => 0
  | 1, ω => gradient f x₁ + (if ω then σ else -σ) • dir
  | n + 2, ω =>
    gradient f (gsgdmIter β γ η x₁
      (fun j ↦ if j < n + 2 then rademacherVaryingStochGrad f σ β γ η x₁ dir j ω else 0)
      (n + 2))
termination_by k _ => k

@[simp, grind =] theorem rademacherVaryingStochGrad_zero (f : E → ℝ) (σ : ℝ) (β γ η : ℕ → ℝ)
    (x₁ dir : E) (ω : Bool) : rademacherVaryingStochGrad f σ β γ η x₁ dir 0 ω = 0 := by
  rw [rademacherVaryingStochGrad]

@[simp, grind =] theorem rademacherVaryingStochGrad_one (f : E → ℝ) (σ : ℝ) (β γ η : ℕ → ℝ)
    (x₁ dir : E) (ω : Bool) :
    rademacherVaryingStochGrad f σ β γ η x₁ dir 1 ω =
      gradient f x₁ + (if ω then σ else -σ) • dir := by
  rw [rademacherVaryingStochGrad]

/-- For every `k ≥ 2`, `rademacherVaryingStochGrad` evaluates the exact gradient along the
trajectory. -/
@[simp, grind =] theorem rademacherVaryingStochGrad_of_two_le (f : E → ℝ) (σ : ℝ)
    (β γ η : ℕ → ℝ) (x₁ dir : E) {k : ℕ} (hk : 2 ≤ k) (ω : Bool) :
    rademacherVaryingStochGrad f σ β γ η x₁ dir k ω =
      gradient f (gsgdmIter β γ η x₁
        (fun j ↦ rademacherVaryingStochGrad f σ β γ η x₁ dir j ω) k) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  rw [rademacherVaryingStochGrad]
  congr 1
  exact gsgdmIter_congr_lt β γ η x₁ fun j hj ↦ ite_eq_left_iff.mpr fun h ↦ absurd hj h

theorem rademacherVaryingStochGrad_def (f : E → ℝ) (σ : ℝ) (β γ η : ℕ → ℝ)
    (x₁ dir : E) (k : ℕ) (ω : Bool) :
    rademacherVaryingStochGrad f σ β γ η x₁ dir k ω =
      if k = 0 then 0
      else if k = 1 then gradient f x₁ + (if ω then σ else -σ) • dir
      else gradient f (gsgdmIter β γ η x₁
        (fun j ↦ rademacherVaryingStochGrad f σ β γ η x₁ dir j ω) k) := by
  match k with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [rademacherVaryingStochGrad_of_two_le f σ β γ η x₁ dir (by omega : 2 ≤ n + 2) ω,
      ite_eq_right_iff.mpr fun h ↦ by omega, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Pointwise squared norm `σ ^ 2` of the step-1 time-varying Rademacher stochastic gradient noise
for a unit direction `dir : E`. -/
theorem norm_rademacherVaryingStochGrad_one_sub_sq (f : E → ℝ) (σ : ℝ) (β γ η : ℕ → ℝ)
    (x₁ dir : E) (hdir : ‖dir‖ = 1) (ω : Bool) :
    ‖rademacherVaryingStochGrad f σ β γ η x₁ dir 1 ω - gradient f x₁‖ ^ 2 = σ ^ 2 := by
  rw [rademacherVaryingStochGrad_one, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, hdir,
    mul_one, sq_abs]
  cases ω <;> simp

/-- Exact variance `σ ^ 2` of the step-1 time-varying Rademacher stochastic gradient on
`(Bool, rademacherProb)`. For `0 < σ`, this variance is strictly positive. -/
theorem integral_norm_rademacherVaryingStochGrad_one_sub_sq (f : E → ℝ) (σ : ℝ)
    (β γ η : ℕ → ℝ) (x₁ dir : E) (hdir : ‖dir‖ = 1) :
    ∫ ω, ‖rademacherVaryingStochGrad f σ β γ η x₁ dir 1 ω - gradient f x₁‖ ^ 2
        ∂rademacherProb =
      σ ^ 2 := by
  simp only [norm_rademacherVaryingStochGrad_one_sub_sq f σ β γ η x₁ dir hdir,
    integral_const, probReal_univ, one_smul]

/-- For any `L`-smooth objective `f : E → ℝ`, `0 ≤ σ`, and unit direction `dir : E`,
`rademacherVaryingStochGrad f σ β γ η x₁ dir` satisfies `IsStochasticGradOracle` with respect to
`rademacherFiltration` and `rademacherProb`. -/
theorem isStochasticGradOracle_rademacherVaryingStochGrad
    {f : E → ℝ} {L σ : ℝ} (hsmooth : IsLSmooth L f) (hσ : 0 ≤ σ)
    (β γ η : ℕ → ℝ) (x₁ dir : E) (hdir : ‖dir‖ = 1) :
    IsStochasticGradOracle rademacherFiltration rademacherProb f L σ β γ η x₁
      (rademacherVaryingStochGrad f σ β γ η x₁ dir) := by
  rw [isStochasticGradOracle_iff]
  let g := rademacherVaryingStochGrad f σ β γ η x₁ dir
  have htop_eq : (⊤ : MeasurableSpace Bool) = (inferInstance : MeasurableSpace Bool) :=
    top_unique fun _ _ ↦ trivial
  refine ⟨hsmooth, hσ, ?_, ?_, ?_, ?_⟩
  · intro k hk
    obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
    rw [rademacherFiltration_succ, htop_eq]
    exact stronglyMeasurable_of_bool (g (n + 1))
  · exact fun k _ ↦ memLp_rademacherProb (g k)
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · rw [Nat.sub_self, rademacherFiltration_zero, condExp_bot]
      refine Filter.Eventually.of_forall fun ω ↦ ?_
      dsimp only
      rw [gsgdmIter_one, integral_rademacherProb]
      simp only [rademacherVaryingStochGrad_one, ↓reduceIte, Bool.false_eq_true]
      module
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hfilt : rademacherFiltration (n + 2 - 1) = (inferInstance : MeasurableSpace Bool) :=
        (rademacherFiltration_succ n).trans htop_eq
      rw [hfilt, condExp_of_stronglyMeasurable le_rfl (stronglyMeasurable_of_bool (g (n + 2)))
        ((memLp_rademacherProb (g (n + 2))).integrable one_le_two)]
      exact Filter.Eventually.of_forall fun ω ↦ by
        simpa only [g] using
          rademacherVaryingStochGrad_of_two_le f σ β γ η x₁ dir (by omega : 2 ≤ n + 2) ω
  · intro k hk
    rcases eq_or_lt_of_le hk with rfl | hk2
    · have hfn : (fun ω ↦ ‖g 1 ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) 1)‖ ^ 2) =
          fun _ ↦ σ ^ 2 := by
        ext ω
        simpa only [g, gsgdmIter_one] using
          norm_rademacherVaryingStochGrad_one_sub_sq f σ β γ η x₁ dir hdir ω
      rw [Nat.sub_self, rademacherFiltration_zero, hfn, condExp_bot]
      exact Filter.Eventually.of_forall fun _ ↦ by
        dsimp only; rw [integral_const, probReal_univ, one_smul]
    · have hfn : (fun ω ↦ ‖g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2) =
          0 := by
        ext ω
        have heq := rademacherVaryingStochGrad_of_two_le f σ β γ η x₁ dir hk2 ω
        simp [g, heq]
      rw [hfn, condExp_zero]
      exact Filter.Eventually.of_forall fun _ ↦ sq_nonneg σ

end RademacherVaryingOracle

section VaryingNonvanishing

private def thirdEtaNum : ℕ → ℤ
  | 0 => 0
  | 1 => -24
  | k + 2 => thirdEtaNum (k + 1) +
      (((k + 2 : ℕ) : ℤ) + 1) * (((k + 2 : ℕ) : ℤ) + 2) * (((k + 2 : ℕ) : ℤ) - 5)

private lemma thirdEtaNum_ge_seventy : ∀ m : ℕ, 70 ≤ thirdEtaNum (m + 7)
  | 0 => by decide
  | n + 1 => by
    have ih := thirdEtaNum_ge_seventy n
    have hstep : thirdEtaNum (n + 1 + 7) = thirdEtaNum (n + 7) +
        (((n + 8 : ℕ) : ℤ) + 1) * (((n + 8 : ℕ) : ℤ) + 2) * (((n + 8 : ℕ) : ℤ) - 5) := rfl
    have hpos : (0 : ℤ) ≤
        (((n + 8 : ℕ) : ℤ) + 1) * (((n + 8 : ℕ) : ℤ) + 2) * (((n + 8 : ℕ) : ℤ) - 5) := by
      have h5 : (0 : ℤ) ≤ ((n + 8 : ℕ) : ℤ) - 5 := by omega
      positivity
    linarith

private lemma gsgdmGenEta_eq_of_eq_inv_three_mul {L : ℝ} (hL : L ≠ 0) :
    ∀ {k : ℕ}, 1 ≤ k →
      gsgdmGenEta L 0 (1 / (3 * L)) k =
        (thirdEtaNum k : ℝ) / (9 * L * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3))
  | 0, hk => by omega
  | 1, _ => by
    rw [gsgdmGenEta_one]
    have hZ : thirdEtaNum 1 = -24 := rfl
    rw [hZ]
    push_cast
    field_simp [hL]
    ring
  | m + 2, _ => by
    have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
    have ih := gsgdmGenEta_eq_of_eq_inv_three_mul hL hm1
    rw [gsgdmGenEta_of_two_le L 0 (1 / (3 * L)) (by omega : 2 ≤ m + 2),
      show m + 2 - 1 = m + 1 by rfl, ih]
    have hcast : (thirdEtaNum (m + 2) : ℝ) =
        (thirdEtaNum (m + 1) : ℝ) + ((m : ℝ) + 3) * ((m : ℝ) + 4) * ((m : ℝ) - 3) := by
      have hZ : thirdEtaNum (m + 2) = thirdEtaNum (m + 1) +
          (((m + 2 : ℕ) : ℤ) + 1) * (((m + 2 : ℕ) : ℤ) + 2) * (((m + 2 : ℕ) : ℤ) - 5) := rfl
      rw [hZ]
      push_cast
      ring
    rw [hcast]
    push_cast
    have hm2 : (m : ℝ) + 2 ≠ 0 := by positivity
    have hm3 : (m : ℝ) + 3 ≠ 0 := by positivity
    have hm4 : (m : ℝ) + 4 ≠ 0 := by positivity
    have hm5 : (m : ℝ) + 5 ≠ 0 := by positivity
    field_simp [hL, hm2, hm3, hm4, hm5]
    ring

/-- Uniform nonvanishing `gsgdmGenEta L 0 (1 / (3 * L)) k ≠ 0` for all `k ≥ 2` and `0 < L`. -/
theorem gsgdmGenEta_ne_zero_of_eq_inv_three_mul {L : ℝ} (hL : 0 < L) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmGenEta L 0 (1 / (3 * L)) k ≠ 0 := by
  rw [gsgdmGenEta_eq_of_eq_inv_three_mul hL.ne' (by omega)]
  have hnum : thirdEtaNum k ≠ 0 := by
    match k with
    | 0 | 1 => omega
    | 2 | 3 | 4 | 5 | 6 => decide
    | n + 7 => linarith [thirdEtaNum_ge_seventy n]
  have hnumR : (thirdEtaNum k : ℝ) ≠ 0 := Int.cast_ne_zero.mpr hnum
  have hdenR : 9 * L * ((k : ℝ) + 1) * ((k : ℝ) + 2) * ((k : ℝ) + 3) ≠ 0 := by positivity
  exact div_ne_zero hnumR hdenR

end VaryingNonvanishing

/-! ### Strongly convex quadratic and nonconvex Polyak–Łojasiewicz instantiations on `ℝ²` -/

private lemma inner_fin_two (u v : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, v⟫_ℝ = u 0 * v 0 + u 1 * v 1 := by
  rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [mul_comm]

private lemma norm_sq_fin_two (u : EuclideanSpace ℝ (Fin 2)) :
    ‖u‖ ^ 2 = (u 0) ^ 2 + (u 1) ^ 2 := by
  rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]

private lemma hasDerivAt_sq_real (t : ℝ) : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by
  have h := (hasDerivAt_id' t).mul (hasDerivAt_id' t)
  have hfn : ((fun s : ℝ ↦ s) * fun s : ℝ ↦ s) = fun s : ℝ ↦ s ^ 2 := by ext s; simp [sq]
  rwa [hfn, show 1 * t + t * 1 = 2 * t by ring] at h

section QuadraticTwoDim

/-- Strongly convex anisotropic quadratic `x ↦ (x 0) ^ 2 + 2 * (x 1) ^ 2` on
`EuclideanSpace ℝ (Fin 2)`. -/
def quadTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (x 0) ^ 2 + 2 * (x 1) ^ 2

theorem quadTwoDimObjective_def :
    quadTwoDimObjective = fun x : EuclideanSpace ℝ (Fin 2) ↦ (x 0) ^ 2 + 2 * (x 1) ^ 2 := rfl

@[simp, grind =] theorem quadTwoDimObjective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    quadTwoDimObjective x = (x 0) ^ 2 + 2 * (x 1) ^ 2 := rfl

/-- Evaluation at `0` of `quadTwoDimObjective`. -/
theorem quadTwoDimObjective_zero : quadTwoDimObjective 0 = 0 := by
  simp [quadTwoDimObjective_apply]

private lemma hasFDerivAt_quadTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt quadTwoDimObjective
      (innerSL ℝ ((2 * x 0) • EuclideanSpace.single 0 1 +
        (4 * x 1) • EuclideanSpace.single 1 1)) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hd0 := hasDerivAt_sq_real (x 0)
  have hd1 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (4 * x 1) (x 1) := by
    simpa [show (2 : ℝ) * (2 * x 1) = 4 * x 1 by ring] using
      (hasDerivAt_sq_real (x 1)).const_mul 2
  refine ((hd0.comp_hasFDerivAt x hp0).add (hd1.comp_hasFDerivAt x hp1)).congr_fderiv ?_
  ext v; simp [inner_fin_two]

/-- Explicit gradient `(2 * x 0) • e₀ + (4 * x 1) • e₁` of `quadTwoDimObjective`. -/
@[simp, grind =] theorem gradient_quadTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient quadTwoDimObjective x =
      (2 * x 0) • EuclideanSpace.single 0 1 + (4 * x 1) • EuclideanSpace.single 1 1 :=
  (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_quadTwoDimObjective x)).gradient

/-- Global `2`-strong convexity of `quadTwoDimObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem strongConvexOn_quadTwoDimObjective :
    StrongConvexOn Set.univ 2 quadTwoDimObjective := by
  rw [strongConvexOn_univ_iff_gradient_lower
    (fun x ↦ (hasFDerivAt_quadTwoDimObjective x).differentiableAt)]
  intro x y
  rw [quadTwoDimObjective_apply, quadTwoDimObjective_apply, gradient_quadTwoDimObjective,
    inner_fin_two, norm_sq_fin_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one,
    mul_zero, add_zero, zero_add]
  nlinarith [sq_nonneg (y 1 - x 1)]

/-- Global convexity of `quadTwoDimObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem convexOn_quadTwoDimObjective : ConvexOn ℝ Set.univ quadTwoDimObjective := by
  rw [convexOn_univ_iff_gradient_lower
    (fun x ↦ (hasFDerivAt_quadTwoDimObjective x).differentiableAt)]
  intro x y
  rw [quadTwoDimObjective_apply, quadTwoDimObjective_apply, gradient_quadTwoDimObjective,
    inner_fin_two]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  nlinarith [sq_nonneg (y 0 - x 0), sq_nonneg (y 1 - x 1)]

/-- Global `4`-smoothness of `quadTwoDimObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLSmooth_quadTwoDimObjective : IsLSmooth 4 quadTwoDimObjective := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, fun x ↦ (hasFDerivAt_quadTwoDimObjective x).differentiableAt, fun x y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  rw [mul_pow, norm_sq_fin_two, norm_sq_fin_two, gradient_quadTwoDimObjective,
    gradient_quadTwoDimObjective]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  nlinarith [sq_nonneg (y 0 - x 0)]

/-- Unique global minimizer characterization
`IsMinOn quadTwoDimObjective Set.univ xStar ↔ xStar = 0`. -/
@[simp, grind =] theorem isMinOn_quadTwoDimObjective_iff {xStar : EuclideanSpace ℝ (Fin 2)} :
    IsMinOn quadTwoDimObjective Set.univ xStar ↔ xStar = 0 := by
  rw [isMinOn_univ_iff]
  constructor
  · intro hmin
    have hle : quadTwoDimObjective xStar ≤ 0 := by
      simpa only [quadTwoDimObjective_zero] using hmin 0
    rw [quadTwoDimObjective_apply] at hle
    have hx0 : xStar 0 = 0 := by nlinarith [sq_nonneg (xStar 0), sq_nonneg (xStar 1)]
    have hx1 : xStar 1 = 0 := by nlinarith [sq_nonneg (xStar 0), sq_nonneg (xStar 1)]
    ext i
    fin_cases i
    · exact hx0
    · exact hx1
  · rintro rfl y
    rw [quadTwoDimObjective_zero, quadTwoDimObjective_apply]; positivity

/-- Concrete stochastic ergodic convergence bound on `quadTwoDimObjective` (`L = 4`, unique
minimizer `0`) with positive-variance Rademacher noise `σ = 1 > 0`, momentum `β = 1 / 2`, step sizes
`γ = 1 / 8`, `η = 1 / 8`, and initial iterate `x₁ = EuclideanSpace.single 0 1`. -/
theorem ergodic_suboptimality_quadTwoDimObjective {t : ℕ} (ht : 1 ≤ t) :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g := rademacherStochGrad quadTwoDimObjective 1 (1 / 2) (1 / 8) (1 / 8) x₁
    ∫ ω, quadTwoDimObjective
        (ergodicAvg (fun k ↦ gsgdmConstIter (1 / 2) (1 / 8) (1 / 8) x₁ (fun j ↦ g j ω) k) t)
        ∂rademacherProb ≤
      3 / (t : ℝ) + 5 / 16 := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have horacle := isConstStochasticGradOracle_rademacherStochGrad
    isLSmooth_quadTwoDimObjective zero_le_one (1 / 2) (1 / 8) (1 / 8) x₁
  have hmin : IsMinOn quadTwoDimObjective Set.univ 0 := isMinOn_quadTwoDimObjective_iff.mpr rfl
  have hbd := ergodic_suboptimality_convex_const horacle convexOn_quadTwoDimObjective hmin
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) (by norm_num) ht
  have hx1_norm : ‖x₁ - 0‖ ^ 2 = 1 := by rw [sub_zero]; exact norm_single_zero_fin_two_sq
  have hx1_val : quadTwoDimObjective x₁ = 1 := by rw [quadTwoDimObjective_apply]; simp [x₁]
  rw [quadTwoDimObjective_zero, sub_zero, hx1_norm, hx1_val, sub_zero] at hbd
  have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hrhs : (1 : ℝ) / (2 * (1 / 8 + 1 / 8) * t) + (1 / 2) * 1 / ((1 - 1 / 2) * t) +
      (3 * (1 / 2) * (1 / 8) / (2 * (1 - 1 / 2)) + (1 / 8 + 1 / 8) / 2) * 1 ^ 2 =
      3 / (t : ℝ) + 5 / 16 := by field_simp [ht0]; ring
  rwa [hrhs] at hbd

/-- Concrete deterministic `O(1 / t ^ 2)` convergence bound at the lookahead point `y_t` for
time-varying G-SGDM (`γ = 1 / 4`) on `quadTwoDimObjective` (`L = 4`) for any `β₁ ∈ [0, 1)` and
initial iterate `x₁ = EuclideanSpace.single 0 1`. -/
theorem suboptimality_varying_quadTwoDimObjective_det {β₁ : ℝ} (hβ₁ : β₁ ∈ Set.Ico 0 1)
    {t : ℕ} (ht : 1 ≤ t) :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let β := gsgdmGenBeta 4 β₁ (1 / 4)
    let γ : ℕ → ℝ := fun _ ↦ 1 / 4
    let η := gsgdmGenEta 4 β₁ (1 / 4)
    quadTwoDimObjective (gsgdmLookaheadY β γ η x₁
        (fun k ↦ gradient quadTwoDimObjective
          (gsgdmDetIter β γ η x₁ (gradient quadTwoDimObjective) k)) t) ≤
      10 / ((t : ℝ) * ((t : ℝ) + 1)) := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hbd := suboptimality_convex_varying_det (x₁ := x₁)
    (xStar := (0 : EuclideanSpace ℝ (Fin 2))) isLSmooth_quadTwoDimObjective
    convexOn_quadTwoDimObjective hβ₁ ht
  dsimp only at hbd
  have hx1_norm : ‖x₁ - 0‖ ^ 2 = 1 := by rw [sub_zero]; exact norm_single_zero_fin_two_sq
  have hx1_val : quadTwoDimObjective x₁ = 1 := by rw [quadTwoDimObjective_apply]; simp [x₁]
  rw [quadTwoDimObjective_zero, sub_zero, hx1_norm, hx1_val, sub_zero] at hbd
  have halg : 2 * (1 + (4 : ℝ) * 1) / ((t : ℝ) * ((t : ℝ) + 1)) =
      10 / ((t : ℝ) * ((t : ℝ) + 1)) := by ring
  rwa [halg] at hbd

/-- Concrete stochastic `O(1 / t ^ 2 + σ / √t)` convergence bound at the lookahead point `y_t` for
time-varying G-SGDM on `quadTwoDimObjective` (`L = 4`, minimizer `0`) with positive-variance
Rademacher noise `σ = 1 > 0`, `β₁ = 0`, `C = 16 / 9`, horizon `t = 16` (`γ = 1 / 12 < 1 / L` and
`η_k ≠ 0` for all `k ≥ 2`), and initial iterate `x₁ = EuclideanSpace.single 0 1`. -/
theorem suboptimality_varying_quadTwoDimObjective_stoch :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let β := gsgdmGenBeta 4 0 (gsgdmStochStep 4 1 (16 / 9) 16)
    let γ : ℕ → ℝ := fun _ ↦ gsgdmStochStep 4 1 (16 / 9) 16
    let η := gsgdmGenEta 4 0 (gsgdmStochStep 4 1 (16 / 9) 16)
    let g := rademacherVaryingStochGrad quadTwoDimObjective 1 β γ η x₁
      (EuclideanSpace.single 0 1)
    ∫ ω, quadTwoDimObjective (gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) 16) ∂rademacherProb ≤
      28607 / 14688 := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have hpow : ((16 : ℕ) : ℝ) ^ (-(3 / 4 : ℝ)) = 1 / 8 := by
    rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num, ← Real.rpow_natCast 2 4,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      show ((4 : ℕ) : ℝ) * (-(3 / 4 : ℝ)) = -((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_neg (by norm_num), Real.rpow_natCast]
    norm_num
  have hsqrt : Real.sqrt ((16 / 9 : ℝ) / (1 * 4)) = 2 / 3 := by
    rw [show (16 / 9 : ℝ) / (1 * 4) = (2 / 3) ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  have hstep : gsgdmStochStep 4 1 (16 / 9) 16 = 1 / 12 := by
    rw [gsgdmStochStep_apply, hpow, hsqrt]
    norm_num
  have hη : ∀ k, 2 ≤ k → gsgdmGenEta 4 0 (gsgdmStochStep 4 1 (16 / 9) 16) k ≠ 0 := by
    intro k hk
    rw [hstep, show (1 / 12 : ℝ) = 1 / (3 * 4) by norm_num]
    exact gsgdmGenEta_ne_zero_of_eq_inv_three_mul (by norm_num : (0 : ℝ) < 4) hk
  have hdir : ‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
    have hmul : (‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ - 1) *
        (‖(EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))‖ + 1) = 0 := by
      linarith [norm_single_zero_fin_two_sq]
    rcases mul_eq_zero.mp hmul with h | h
    · linarith
    · linarith [norm_nonneg (EuclideanSpace.single 0 (1 : ℝ) : EuclideanSpace ℝ (Fin 2))]
  have horacle := isStochasticGradOracle_rademacherVaryingStochGrad
    isLSmooth_quadTwoDimObjective zero_le_one
    (gsgdmGenBeta 4 0 (gsgdmStochStep 4 1 (16 / 9) 16))
    (fun _ ↦ gsgdmStochStep 4 1 (16 / 9) 16)
    (gsgdmGenEta 4 0 (gsgdmStochStep 4 1 (16 / 9) 16)) x₁ (EuclideanSpace.single 0 1) hdir
  have hbd := suboptimality_convex_varying_stoch (xStar := (0 : EuclideanSpace ℝ (Fin 2)))
    horacle convexOn_quadTwoDimObjective ⟨le_rfl, zero_lt_one⟩ zero_lt_one (by norm_num) hη
    (by omega : 1 ≤ 16)
  have hx1_norm : ‖x₁ - 0‖ ^ 2 = 1 := by rw [sub_zero]; exact norm_single_zero_fin_two_sq
  have hx1_val : quadTwoDimObjective x₁ = 1 := by rw [quadTwoDimObjective_apply]; simp [x₁]
  have hsqrt16 : Real.sqrt ((16 : ℕ) : ℝ) = 4 := by
    rw [show ((16 : ℕ) : ℝ) = 4 ^ 2 by norm_num]
    exact Real.sqrt_sq (by norm_num)
  rw [quadTwoDimObjective_zero, sub_zero, hx1_norm, hx1_val, sub_zero, hsqrt16] at hbd
  have halg : 2 * (1 + (4 : ℝ) * 1) / (((16 : ℕ) : ℝ) * (((16 : ℕ) : ℝ) + 1)) +
      (1 / 4) * (2 * 1 / (16 / 9) + 11 * (16 / 9) / 3) = 28607 / 14688 := by norm_num
  rwa [halg] at hbd

end QuadraticTwoDim

section NonconvexPLTwoDim

/-- Genuinely nonconvex smooth Polyak–Łojasiewicz objective
`x ↦ TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2` on `EuclideanSpace ℝ (Fin 2)`. -/
def plTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2

theorem plTwoDimObjective_def :
    plTwoDimObjective =
      fun x : EuclideanSpace ℝ (Fin 2) ↦ TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 := rfl

@[simp, grind =] theorem plTwoDimObjective_apply (x : EuclideanSpace ℝ (Fin 2)) :
    plTwoDimObjective x = TauCeti.plNonconvexWitness (x 0) + (x 1) ^ 2 := rfl

/-- Evaluation at `0` of `plTwoDimObjective`. -/
theorem plTwoDimObjective_zero : plTwoDimObjective 0 = 0 := by
  simp [plTwoDimObjective_apply]

private lemma hasFDerivAt_plTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt plTwoDimObjective
      (innerSL ℝ ((gradient TauCeti.plNonconvexWitness (x 0)) • EuclideanSpace.single 0 1 +
        (2 * x 1) • EuclideanSpace.single 1 1)) x := by
  have hp0 := (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt (x := x)
  have hp1 := (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt (x := x)
  have hd0 : HasDerivAt TauCeti.plNonconvexWitness
      (gradient TauCeti.plNonconvexWitness (x 0)) (x 0) := by
    rw [gradient_plNonconvexWitness]; exact TauCeti.hasDerivAt_plNonconvexWitness (x 0)
  have hd1 := hasDerivAt_sq_real (x 1)
  refine ((hd0.comp_hasFDerivAt x hp0).add (hd1.comp_hasFDerivAt x hp1)).congr_fderiv ?_
  ext v; simp [inner_fin_two]

/-- Explicit gradient of `plTwoDimObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp, grind =] theorem gradient_plTwoDimObjective (x : EuclideanSpace ℝ (Fin 2)) :
    gradient plTwoDimObjective x =
      (gradient TauCeti.plNonconvexWitness (x 0)) • EuclideanSpace.single 0 1 +
        (2 * x 1) • EuclideanSpace.single 1 1 :=
  (PaperLib.Optimization.FirstOrder.hasGradientAt_iff_hasFDerivAt_innerSL.mpr
    (hasFDerivAt_plTwoDimObjective x)).gradient

/-- `plTwoDimObjective` is genuinely nonconvex on `EuclideanSpace ℝ (Fin 2)`. -/
theorem not_convexOn_plTwoDimObjective : ¬ ConvexOn ℝ Set.univ plTwoDimObjective := by
  intro hconv
  apply TauCeti.not_convexOn_plNonconvexWitness
  refine ⟨convex_univ, fun s _ t _ a b ha hb hab ↦ ?_⟩
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have h2 := hconv.2 (Set.mem_univ (s • e₀)) (Set.mem_univ (t • e₀)) ha hb hab
  have hval : ∀ u : ℝ, plTwoDimObjective (u • e₀) = TauCeti.plNonconvexWitness u := fun u ↦ by
    rw [plTwoDimObjective_apply]; simp [e₀]
  have hlin : a • (s • e₀) + b • (t • e₀) = (a * s + b * t) • e₀ := by module
  rw [hlin, hval, hval, hval] at h2
  simpa only [smul_eq_mul] using h2

/-- Global `8`-smoothness of `plTwoDimObjective` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem isLSmooth_plTwoDimObjective : IsLSmooth 8 plTwoDimObjective := by
  rw [isLSmooth_iff]
  refine ⟨by norm_num, fun x ↦ (hasFDerivAt_plTwoDimObjective x).differentiableAt, fun x y ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp ?_
  have hlip0 := isLSmooth_plNonconvexWitness.lipschitz_gradient (x 0) (y 0)
  have hsq0 : (gradient TauCeti.plNonconvexWitness (y 0) -
      gradient TauCeti.plNonconvexWitness (x 0)) ^ 2 ≤ 64 * (y 0 - x 0) ^ 2 := by
    have hm := pow_le_pow_left₀ (norm_nonneg _) hlip0 2
    simpa only [Real.norm_eq_abs, sq_abs, mul_pow, show (8 : ℝ) ^ 2 = 64 by norm_num] using hm
  rw [mul_pow, norm_sq_fin_two, norm_sq_fin_two, gradient_plTwoDimObjective,
    gradient_plTwoDimObjective]
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply,
    Fin.isValue, ↓reduceIte, one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero,
    add_zero, zero_add]
  nlinarith [sq_nonneg (y 1 - x 1)]

/-- Global `(1 / 32)`-Polyak–Łojasiewicz dominance of `plTwoDimObjective` with optimal value `0`. -/
theorem isPolyakLojasiewicz_plTwoDimObjective :
    TauCeti.IsPolyakLojasiewicz (1 / 32) 0 plTwoDimObjective (gradient plTwoDimObjective) := by
  rw [TauCeti.isPolyakLojasiewicz_iff]
  refine ⟨by norm_num, fun x ↦ ?_⟩
  have h0_nn := isPolyakLojasiewicz_gradient_plNonconvexWitness.le_apply (x 0)
  have h0_pl := isPolyakLojasiewicz_gradient_plNonconvexWitness.two_mul_sub_le_norm_sq (x 0)
  rw [sub_zero, Real.norm_eq_abs, sq_abs] at h0_pl
  refine ⟨by rw [plTwoDimObjective_apply]; positivity, ?_⟩
  rw [plTwoDimObjective_apply, sub_zero, norm_sq_fin_two, gradient_plTwoDimObjective]
  simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, Fin.isValue, ↓reduceIte,
    one_ne_zero, zero_ne_one, smul_eq_mul, mul_one, mul_zero, add_zero, zero_add]
  nlinarith [sq_nonneg (x 1)]

/-- Concrete sublinear stationarity bound on the nonconvex objective `plTwoDimObjective` (`L = 8`,
`fStar = 0`) with Rademacher noise `σ = 1 > 0`, momentum `β = 1 / 2`, step sizes `γ = 1 / 256`,
`η = 1 / 256`, and initial iterate `x₁ = EuclideanSpace.single 0 1`. -/
theorem avg_grad_norm_sq_plTwoDimObjective {t : ℕ} (ht : 1 ≤ t) :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g := rademacherStochGrad plTwoDimObjective 1 (1 / 2) (1 / 256) (1 / 256) x₁
    (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t,
        ∫ ω, ‖gradient plTwoDimObjective
          (gsgdmConstIter (1 / 2) (1 / 256) (1 / 256) x₁ (fun j ↦ g j ω) k)‖ ^ 2
          ∂rademacherProb ≤
      256 * plTwoDimObjective x₁ / t + 13 / 192 := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have horacle := isConstStochasticGradOracle_rademacherStochGrad
    isLSmooth_plTwoDimObjective zero_le_one (1 / 2) (1 / 256) (1 / 256) x₁
  have hbd := avg_grad_norm_sq_nonconvex_const horacle
    isPolyakLojasiewicz_plTwoDimObjective.le_apply
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) ht
  have ht0 : (t : ℝ) ≠ 0 := (Nat.cast_pos.mpr (by omega)).ne'
  have hrhs : 2 * (plTwoDimObjective x₁ - 0) / ((1 / 256 + 1 / 256 : ℝ) * t) +
      ((1 / 2 : ℝ) ^ 2 * 8 * (1 / 256) / (1 + 1 / 2) + 8 * (1 / 256 + 1 / 256)) * 1 ^ 2 =
      256 * plTwoDimObjective x₁ / t + 13 / 192 := by field_simp [ht0]; ring
  rwa [hrhs] at hbd

/-- Concrete linear convergence bound to a variance neighborhood on the genuinely nonconvex
Polyak–Łojasiewicz objective `plTwoDimObjective` (`L = 8`, `μ = 1 / 32`, `fStar = 0`) with
Rademacher noise `σ = 1 > 0`, momentum `β = 1 / 2 ∈ Set.Ioo 0 1`, step sizes `γ = 1 / 256`,
`η = 1 / 256`, and initial iterate `x₁ = EuclideanSpace.single 0 1`. -/
theorem suboptimality_pl_plTwoDimObjective (t : ℕ) :
    let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let g := rademacherStochGrad plTwoDimObjective 1 (1 / 2) (1 / 256) (1 / 256) x₁
    ∫ ω, plTwoDimObjective
        (gsgdmAuxW (1 / 2) (1 / 256) (1 / 256) x₁ (fun j ↦ g j ω) (t + 1))
        ∂rademacherProb ≤
      (1 - 1 / 73728 : ℝ) ^ t * plTwoDimObjective x₁ + 45 / 2 := by
  dsimp only
  let x₁ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
  have horacle := isConstStochasticGradOracle_rademacherStochGrad
    isLSmooth_plTwoDimObjective zero_le_one (1 / 2) (1 / 256) (1 / 256) x₁
  have hbd := suboptimality_pl_const_min horacle isPolyakLojasiewicz_plTwoDimObjective
    ⟨by norm_num, by norm_num⟩ (by norm_num) (by norm_num) (by norm_num) t
  have hrate : 1 - (1 / 32 : ℝ) * (1 / 256 + 1 / 256) / 18 = 1 - 1 / 73728 := by norm_num
  have hnoise : (3 * (1 / 2 : ℝ) ^ 2 * (1 / 256) / (1 + 1 / 2) + (1 / 256) + (1 / 256)) *
      (9 * 8 / (1 / 32)) * 1 ^ 2 = 45 / 2 := by norm_num
  simpa only [sub_zero, hrate, hnoise] using hbd

end NonconvexPLTwoDim

end Papers.arxiv_2602_23444

end
