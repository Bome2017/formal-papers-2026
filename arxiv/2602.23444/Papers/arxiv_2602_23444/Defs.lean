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

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Probability.Process.Filtration

import PaperLib.Optimization.FirstOrder.ConvexGradient
import PaperLib.Optimization.FirstOrder.StrongSmooth
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut
import Mathlib.MeasureTheory.Function.Holder

/-!
# Generalized SGDM Framework, Smoothness Preliminaries, and Stochastic Oracle API

Core problem definitions, Hilbert-space smoothness and Bregman co-coercivity preliminaries,
generalized stochastic gradient descent with momentum (G-SGDM) trajectories and special-case
reductions, auxiliary sequences, and filtered stochastic-gradient oracle regularity and
orthogonality identities from Sections 1–3 and Section 5 of Zimeng Wang and Alp Yurtsever,
*Generalized Stochastic Gradient Descent with Momentum Methods for Smooth Optimization*
(`arXiv:2602.23444v1`).

## Main declarations

* `Papers.arxiv_2602_23444.empiricalRisk`, `Papers.arxiv_2602_23444.expectedLoss`,
  `Papers.arxiv_2602_23444.gradient_empiricalRisk`,
  `Papers.arxiv_2602_23444.convexOn_empiricalRisk`: finite-sample empirical risk and population
  expected loss objectives, gradient linearity, and convexity preservation.
* `Papers.arxiv_2602_23444.IsLSmooth`, `Papers.arxiv_2602_23444.IsGLipschitz`,
  `Papers.arxiv_2602_23444.strongConvexOn_univ_iff_gradient_lower`,
  `Papers.arxiv_2602_23444.convexOn_univ_iff_gradient_lower`: global `L`-smoothness, `G`-Lipschitz
  continuity, and first-order Hilbert-gradient characterizations of convexity and `μ`-strong
  convexity.
* `Papers.arxiv_2602_23444.IsLSmooth.apply_le_add_inner_add_half_norm_sq`,
  `Papers.arxiv_2602_23444.IsLSmooth.add_inner_add_div_two_mul_norm_grad_sub_sq_le`,
  `Papers.arxiv_2602_23444.IsLSmooth.gradient_eq_zero_of_isMinOn`,
  `Papers.arxiv_2602_23444.IsLSmooth.div_two_mul_norm_grad_sub_sq_add_sub_le_inner`,
  `Papers.arxiv_2602_23444.IsLSmooth.div_two_mul_norm_grad_sq_add_sub_le_inner`,
  `Papers.arxiv_2602_23444.IsLSmooth.norm_gradient_sq_le_two_mul_sub`: quadratic upper bound,
  convex Bregman co-coercivity, global-minimizer stationarity, and nonconvex gradient self-bounding
  inequality.
* `Papers.arxiv_2602_23444.gsgdmMomentum`, `Papers.arxiv_2602_23444.gsgdmConstMomentum`,
  `Papers.arxiv_2602_23444.gsgdmConstMomentum_eq_sum`, `Papers.arxiv_2602_23444.gsgdmIter`,
  `Papers.arxiv_2602_23444.gsgdmConstIter`, `Papers.arxiv_2602_23444.gsgdmDetMomentum`,
  `Papers.arxiv_2602_23444.gsgdmDetIter`, `Papers.arxiv_2602_23444.gsgdmConstDetIter`,
  `Papers.arxiv_2602_23444.gsgdmLookaheadY`: open-loop and closed-loop generalized SGDM momentum,
  iterate, and lookahead sequences.
* `Papers.arxiv_2602_23444.gsgdmIter_sgd_of_beta_zero`,
  `Papers.arxiv_2602_23444.gsgdmIter_sgd_of_eta_zero`,
  `Papers.arxiv_2602_23444.gsgdmIter_eq_lookahead_three_term`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_two_step`,
  `Papers.arxiv_2602_23444.gsgdmIter_polyak_hb`,
  `Papers.arxiv_2602_23444.gsgdmIter_nesterov`, `Papers.arxiv_2602_23444.gsgdmConstIter_sum`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_qhm`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_mass`: unified reductions of generalized SGDM to vanilla
  SGD, Polyak heavy-ball, Nesterov momentum, SUM, QHM, and MASS.
* `Papers.arxiv_2602_23444.gsgdmAuxW`, `Papers.arxiv_2602_23444.gsgdmAuxW_succ`,
  `Papers.arxiv_2602_23444.gsgdmAuxW_eq_iter_sub_momentum`,
  `Papers.arxiv_2602_23444.ergodicAvg`,
  `Papers.arxiv_2602_23444.apply_ergodicAvg_le_of_convexOn`: auxiliary SGD-like sequence `w_k`,
  its one-step recurrence and momentum shift identity, and ergodic average with Jensen's inequality.
* `Papers.arxiv_2602_23444.IsStochasticGradOracle`,
  `Papers.arxiv_2602_23444.IsConstStochasticGradOracle`,
  `Papers.arxiv_2602_23444.stochGradNoise`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_inner_stochGradNoise_right_eq_zero`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_inner_stochGradNoise_ne_eq_zero`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_norm_stochGrad_sq_eq`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_norm_stochGrad_sq_le`:
  filtered unbiased bounded-variance stochastic gradient oracle, trajectory `L^2` regularity,
  martingale-difference orthogonality, and second-moment decomposition.

## Source correspondence

From `main.tex`:

* Section 1 (`\eqref{eq:main-prob}`): `Papers.arxiv_2602_23444.expectedLoss`,
  `Papers.arxiv_2602_23444.empiricalRisk`, `Papers.arxiv_2602_23444.gradient_empiricalRisk`,
  `Papers.arxiv_2602_23444.convexOn_empiricalRisk`.
* Section 2 (`\label{sec:preliminary}`, Definition 1, `\eqref{eq: cvx-L}`,
  `\eqref{eq:cvx-const-1}`, `\eqref{eq:cvx-const-2}`): `Papers.arxiv_2602_23444.IsLSmooth`,
  `Papers.arxiv_2602_23444.IsGLipschitz`,
  `Papers.arxiv_2602_23444.strongConvexOn_univ_iff_gradient_lower`,
  `Papers.arxiv_2602_23444.convexOn_univ_iff_gradient_lower`,
  `Papers.arxiv_2602_23444.IsLSmooth.apply_le_add_inner_add_half_norm_sq`,
  `Papers.arxiv_2602_23444.IsLSmooth.add_inner_add_div_two_mul_norm_grad_sub_sq_le`,
  `Papers.arxiv_2602_23444.IsLSmooth.gradient_eq_zero_of_isMinOn`,
  `Papers.arxiv_2602_23444.IsLSmooth.div_two_mul_norm_grad_sub_sq_add_sub_le_inner`,
  `Papers.arxiv_2602_23444.IsLSmooth.div_two_mul_norm_grad_sq_add_sub_le_inner`,
  `Papers.arxiv_2602_23444.IsLSmooth.norm_gradient_sq_le_two_mul_sub`.
* Section 3 (`\label{sec:algorithm}`, `\eqref{alg:g-sgdm}`, `\eqref{alg:sgd}`,
  `\eqref{eq:sgdm}`, `\eqref{alg:sgd-hb}`,
  `\eqref{alg:sgd-nesterov}`, `\eqref{alg:sum}`, `\eqref{alg:qhm}`, `\eqref{alg:mass}`):
  `Papers.arxiv_2602_23444.gsgdmMomentum`, `Papers.arxiv_2602_23444.gsgdmConstMomentum`,
  `Papers.arxiv_2602_23444.gsgdmIter`, `Papers.arxiv_2602_23444.gsgdmConstIter`,
  `Papers.arxiv_2602_23444.gsgdmDetMomentum`, `Papers.arxiv_2602_23444.gsgdmDetIter`,
  `Papers.arxiv_2602_23444.gsgdmConstDetIter`, `Papers.arxiv_2602_23444.gsgdmLookaheadY`,
  `Papers.arxiv_2602_23444.gsgdmIter_sgd_of_beta_zero`,
  `Papers.arxiv_2602_23444.gsgdmIter_sgd_of_eta_zero`,
  `Papers.arxiv_2602_23444.gsgdmIter_eq_lookahead_three_term`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_two_step`,
  `Papers.arxiv_2602_23444.gsgdmIter_polyak_hb`,
  `Papers.arxiv_2602_23444.gsgdmIter_polyak_hb_of_one_le`,
  `Papers.arxiv_2602_23444.gsgdmIter_nesterov`,
  `Papers.arxiv_2602_23444.gsgdmIter_nesterov_of_one_le`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_sum`, `Papers.arxiv_2602_23444.gsgdmConstIter_qhm`,
  `Papers.arxiv_2602_23444.gsgdmConstIter_mass`.
* Section 3 (`\label{ass:s-bv}`, `\eqref{eq:g-bound}`):
  `Papers.arxiv_2602_23444.IsStochasticGradOracle`,
  `Papers.arxiv_2602_23444.IsConstStochasticGradOracle`,
  `Papers.arxiv_2602_23444.stochGradNoise`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_norm_stochGrad_sq_eq`,
  `Papers.arxiv_2602_23444.IsStochasticGradOracle.integral_norm_stochGrad_sq_le`.
* Section 4 & Section 5 (`\eqref{def:wk}`, `\eqref{def:yk}`,
  `\eqref{eq:wk-xk}`): `Papers.arxiv_2602_23444.gsgdmAuxW`,
  `Papers.arxiv_2602_23444.gsgdmAuxW_succ`,
  `Papers.arxiv_2602_23444.gsgdmAuxW_eq_iter_sub_momentum`,
  `Papers.arxiv_2602_23444.ergodicAvg`,
  `Papers.arxiv_2602_23444.apply_ergodicAvg_le_of_convexOn`,
  `Papers.arxiv_2602_23444.gsgdmConstMomentum_eq_sum`.

## Formalization Notes

None.
-/

@[expose] public section

noncomputable section

open Filter Finset MeasureTheory Set Topology
open PaperLib.Optimization.FirstOrder
open scoped InnerProductSpace NNReal ProbabilityTheory

namespace Papers.arxiv_2602_23444

/-! ### Empirical risk and population expected loss objectives -/

section ObjectiveDefs

/-- Empirical risk objective `(n : ℝ)⁻¹ * ∑ i : Fin n, ℓ x (ξ i)` over `ξ : Fin n → Z`. -/
def empiricalRisk {E Z : Type*} (n : ℕ) (ℓ : E → Z → ℝ) (ξ : Fin n → Z) (x : E) : ℝ :=
  (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ x (ξ i)

theorem empiricalRisk_def {E Z : Type*} (n : ℕ) (ℓ : E → Z → ℝ) (ξ : Fin n → Z) :
    empiricalRisk n ℓ ξ = fun x ↦ (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ x (ξ i) := rfl

@[simp, grind =] theorem empiricalRisk_apply {E Z : Type*} (n : ℕ) (ℓ : E → Z → ℝ) (ξ : Fin n → Z)
    (x : E) : empiricalRisk n ℓ ξ x = (n : ℝ)⁻¹ * ∑ i : Fin n, ℓ x (ξ i) := rfl

/-- Population expected loss objective `∫ z, ℓ x z ∂𝒟` with respect to a measure `𝒟` on `Z`. -/
def expectedLoss {E Z : Type*} [MeasurableSpace Z] (𝒟 : Measure Z) (ℓ : E → Z → ℝ) (x : E) : ℝ :=
  ∫ z, ℓ x z ∂𝒟

theorem expectedLoss_def {E Z : Type*} [MeasurableSpace Z] (𝒟 : Measure Z) (ℓ : E → Z → ℝ) :
    expectedLoss 𝒟 ℓ = fun x ↦ ∫ z, ℓ x z ∂𝒟 := rfl

@[simp, grind =] theorem expectedLoss_apply {E Z : Type*} [MeasurableSpace Z] (𝒟 : Measure Z)
    (ℓ : E → Z → ℝ) (x : E) : expectedLoss 𝒟 ℓ x = ∫ z, ℓ x z ∂𝒟 := rfl

/-- Convexity of each component loss `x ↦ ℓ x (ξ i)` on `Set.univ` implies convexity of
`empiricalRisk n ℓ ξ` on `Set.univ`. -/
theorem convexOn_empiricalRisk {E Z : Type*} [AddCommMonoid E] [Module ℝ E]
    (n : ℕ) {ℓ : E → Z → ℝ} {ξ : Fin n → Z}
    (hℓ : ∀ i : Fin n, ConvexOn ℝ univ (fun x ↦ ℓ x (ξ i))) :
    ConvexOn ℝ univ (empiricalRisk n ℓ ξ) := by
  have hsum : ∀ s : Finset (Fin n), ConvexOn ℝ univ (fun x ↦ ∑ i ∈ s, ℓ x (ξ i)) := fun s ↦ by
    induction s using Finset.induction with
    | empty => simpa only [Finset.sum_empty] using convexOn_const (0 : ℝ) convex_univ
    | @insert a s ha ih =>
      convert (hℓ a).add ih using 1
      ext x; simp [Finset.sum_insert ha]
  rw [empiricalRisk_def]
  exact (hsum Finset.univ).smul (inv_nonneg.mpr (Nat.cast_nonneg n))

/-- Linearity of the Hilbert-space gradient across `empiricalRisk`: if every sample loss
`y ↦ ℓ y (ξ i)` is differentiable at `x`, then `gradient (empiricalRisk n ℓ ξ) x` equals the
empirical average of the component gradients. -/
theorem gradient_empiricalRisk {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (n : ℕ) {ℓ : E → Z → ℝ} {ξ : Fin n → Z} {x : E}
    (hℓ : ∀ i : Fin n, DifferentiableAt ℝ (fun y ↦ ℓ y (ξ i)) x) :
    gradient (empiricalRisk n ℓ ξ) x =
      (n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fun y ↦ ℓ y (ξ i)) x := by
  have hsum : HasFDerivAt (fun y ↦ ∑ i : Fin n, ℓ y (ξ i))
      (∑ i : Fin n, innerSL ℝ (gradient (fun y ↦ ℓ y (ξ i)) x)) x := by
    convert HasFDerivAt.sum (u := (Finset.univ : Finset (Fin n))) (fun i _ ↦
      hasGradientAt_iff_hasFDerivAt_innerSL.mp (hℓ i).hasGradientAt) using 1
    ext y; simp
  have hfd : HasFDerivAt (empiricalRisk n ℓ ξ)
      (innerSL ℝ ((n : ℝ)⁻¹ • ∑ i : Fin n, gradient (fun y ↦ ℓ y (ξ i)) x)) x := by
    rw [empiricalRisk_def]
    refine (hsum.const_smul (n : ℝ)⁻¹).congr_fderiv ?_
    ext v; simp [Finset.mul_sum]
  exact (hasGradientAt_iff_hasFDerivAt_innerSL.mpr hfd).gradient

end ObjectiveDefs

/-! ### Global Lipschitz continuity, `L`-smoothness, and first-order convex bridges -/

section LipschitzDefs

variable {E : Type*} [NormedAddCommGroup E]

/-- Global `G`-Lipschitz continuity of `f : E → ℝ` with `0 < G` and `|f y - f x| ≤ G * ‖y - x‖`. -/
def IsGLipschitz (G : ℝ) (f : E → ℝ) : Prop :=
  0 < G ∧ ∀ x y : E, |f y - f x| ≤ G * ‖y - x‖

theorem isGLipschitz_def (G : ℝ) (f : E → ℝ) :
    IsGLipschitz G f = (0 < G ∧ ∀ x y : E, |f y - f x| ≤ G * ‖y - x‖) := rfl

@[simp, grind =] theorem isGLipschitz_iff {G : ℝ} {f : E → ℝ} :
    IsGLipschitz G f ↔ 0 < G ∧ ∀ x y : E, |f y - f x| ≤ G * ‖y - x‖ := Iff.rfl

namespace IsGLipschitz

/-- Positivity `0 < G` of the Lipschitz constant in `IsGLipschitz G f`. -/
theorem pos {G : ℝ} {f : E → ℝ} (h : IsGLipschitz G f) : 0 < G := h.1

/-- Pointwise Lipschitz bound `|f y - f x| ≤ G * ‖y - x‖`. -/
theorem abs_sub_le {G : ℝ} {f : E → ℝ} (h : IsGLipschitz G f) (x y : E) :
    |f y - f x| ≤ G * ‖y - x‖ := h.2 x y

/-- Bundled `LipschitzWith` form of `IsGLipschitz G f`. -/
theorem lipschitzWith {G : ℝ} {f : E → ℝ} (h : IsGLipschitz G f) :
    LipschitzWith (Real.toNNReal G) f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G h.pos.le, abs_sub_comm, norm_sub_rev]
    exact h.abs_sub_le x y

end IsGLipschitz

/-- Equivalence between `IsGLipschitz G f` and `0 < G ∧ LipschitzWith (Real.toNNReal G) f`. -/
theorem isGLipschitz_iff_lipschitzWith {G : ℝ} {f : E → ℝ} :
    IsGLipschitz G f ↔ 0 < G ∧ LipschitzWith (Real.toNNReal G) f := by
  refine ⟨fun h ↦ ⟨h.pos, h.lipschitzWith⟩, fun ⟨hG, hlip⟩ ↦ ⟨hG, fun x y ↦ ?_⟩⟩
  have hd := hlip.dist_le_mul y x
  rwa [Real.dist_eq, dist_eq_norm, Real.coe_toNNReal G hG.le] at hd

end LipschitzDefs

section SmoothnessBridges

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Global `L`-smoothness of `f : E → ℝ` on a real Hilbert space: `0 < L`, `f` is Fréchet
differentiable everywhere, and `gradient f` is globally `L`-Lipschitz. -/
def IsLSmooth (L : ℝ) (f : E → ℝ) : Prop :=
  0 < L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖

theorem isLSmooth_def (L : ℝ) (f : E → ℝ) :
    IsLSmooth L f =
      (0 < L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖) := rfl

@[simp, grind =] theorem isLSmooth_iff {L : ℝ} {f : E → ℝ} :
    IsLSmooth L f ↔
      0 < L ∧ Differentiable ℝ f ∧ ∀ x y : E, ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ :=
  Iff.rfl

/-- First-order Hilbert-gradient characterization of global `μ`-strong convexity on `Set.univ`
for differentiable functions `f : E → ℝ`. -/
theorem strongConvexOn_univ_iff_gradient_lower {μ : ℝ} {f : E → ℝ} (hf : Differentiable ℝ f) :
    StrongConvexOn Set.univ μ f ↔
      ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ + μ / 2 * ‖y - x‖ ^ 2 ≤ f y := by
  simpa using strongConvexOn_iff_tangent_le_of_hasGradientAt convex_univ (m := μ)
    (fun x _ ↦ (hf x).hasGradientAt)

/-- First-order Hilbert-gradient characterization of global convexity on `Set.univ` for
differentiable functions `f : E → ℝ`. -/
theorem convexOn_univ_iff_gradient_lower {f : E → ℝ} (hf : Differentiable ℝ f) :
    ConvexOn ℝ Set.univ f ↔ ∀ x y : E, f x + ⟪gradient f x, y - x⟫_ℝ ≤ f y := by
  simpa using convexOn_iff_tangent_le_of_hasGradientAt convex_univ
    (fun x _ ↦ (hf x).hasGradientAt)

namespace IsLSmooth

variable {L : ℝ} {f : E → ℝ}

/-- Strict positivity `0 < L` of the smoothness parameter. -/
theorem pos (h : IsLSmooth L f) : 0 < L := h.1

/-- Global Fréchet differentiability of an `L`-smooth function. -/
theorem differentiable (h : IsLSmooth L f) : Differentiable ℝ f := h.2.1

/-- Global `L`-Lipschitz bound `‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖` on the gradient. -/
theorem lipschitz_gradient (h : IsLSmooth L f) (x y : E) :
    ‖gradient f y - gradient f x‖ ≤ L * ‖y - x‖ := h.2.2 x y

/-- Every `L`-smooth function admits `gradient f x` as its Hilbert gradient at `x`. -/
theorem hasGradientAt (h : IsLSmooth L f) (x : E) : HasGradientAt f (gradient f x) x :=
  (h.differentiable x).hasGradientAt

/-- Fréchet derivative representation `HasFDerivAt f (innerSL ℝ (gradient f x)) x`. -/
theorem hasFDerivAt (h : IsLSmooth L f) (x : E) :
    HasFDerivAt f (innerSL ℝ (gradient f x)) x :=
  hasGradientAt_iff_hasFDerivAt_innerSL.mp (h.hasGradientAt x)

/-- Bridge from `IsLSmooth L f` to `TauCeti.HasLipschitzGrad L f (gradient f)`. -/
theorem hasLipschitzGrad (h : IsLSmooth L f) : TauCeti.HasLipschitzGrad L f (gradient f) :=
  TauCeti.hasLipschitzGrad_iff.mpr ⟨h.pos.le, h.hasFDerivAt, fun x y ↦ h.lipschitz_gradient y x⟩

/-- Continuity of an `L`-smooth function `f`. -/
theorem continuous (h : IsLSmooth L f) : Continuous f := h.hasLipschitzGrad.continuous

/-- Continuity of `gradient f` for an `L`-smooth function `f`. -/
theorem continuous_gradient (h : IsLSmooth L f) : Continuous (gradient f) :=
  h.hasLipschitzGrad.continuous_grad

/-- Continuous differentiability (`C^1`) of an `L`-smooth function on a real Hilbert space. -/
theorem contDiff_one (h : IsLSmooth L f) : ContDiff ℝ 1 f := by
  rw [contDiff_one_iff_fderiv]
  refine ⟨h.differentiable, ?_⟩
  have hfd : fderiv ℝ f = fun x ↦ innerSL ℝ (gradient f x) :=
    funext fun x ↦ (h.hasFDerivAt x).fderiv
  rw [hfd]
  exact (innerSL ℝ).continuous.comp h.continuous_gradient

/-- Smooth quadratic upper bound `f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2`. -/
theorem apply_le_add_inner_add_half_norm_sq (h : IsLSmooth L f) (x y : E) :
    f y ≤ f x + ⟪gradient f x, y - x⟫_ℝ + L / 2 * ‖y - x‖ ^ 2 :=
  h.hasLipschitzGrad.apply_le_add_inner_add_div_norm_sq x y

/-- Convex `L`-smooth Bregman co-coercivity lower bound:
`f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y`. -/
theorem add_inner_add_div_two_mul_norm_grad_sub_sq_le (h : IsLSmooth L f)
    (hf : ConvexOn ℝ Set.univ f) (x y : E) :
    f x + ⟪gradient f x, y - x⟫_ℝ + 1 / (2 * L) * ‖gradient f y - gradient f x‖ ^ 2 ≤ f y := by
  linarith [TauCeti.div_two_mul_norm_grad_sub_sq_le_bregman h.pos hf h.hasFDerivAt
    h.apply_le_add_inner_add_half_norm_sq x y]

/-- First-order stationarity `gradient f xStar = 0` at any global minimizer `xStar` of `f`. -/
theorem gradient_eq_zero_of_isMinOn (h : IsLSmooth L f)
    {xStar : E} (hmin : IsMinOn f Set.univ xStar) : gradient f xStar = 0 :=
  h.hasLipschitzGrad.grad_eq_zero_of_isMin hmin

/-- Rearranged convex `L`-smooth co-coercivity inequality between arbitrary points `x, y : E`:
`1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 + (f x - f y) ≤ ⟪gradient f x, x - y⟫_ℝ`. -/
theorem div_two_mul_norm_grad_sub_sq_add_sub_le_inner (h : IsLSmooth L f)
    (hf : ConvexOn ℝ Set.univ f) (x y : E) :
    1 / (2 * L) * ‖gradient f x - gradient f y‖ ^ 2 + (f x - f y) ≤ ⟪gradient f x, x - y⟫_ℝ := by
  have hb := h.add_inner_add_div_two_mul_norm_grad_sub_sq_le hf x y
  rw [norm_sub_rev (gradient f y) (gradient f x), show y - x = -(x - y) by abel,
    inner_neg_right] at hb
  linarith

/-- Convex `L`-smooth co-coercivity anchored at a global minimizer `xStar`:
`1 / (2 * L) * ‖gradient f x‖ ^ 2 + (f x - f xStar) ≤ ⟪gradient f x, x - xStar⟫_ℝ`. -/
theorem div_two_mul_norm_grad_sq_add_sub_le_inner (h : IsLSmooth L f)
    (hf : ConvexOn ℝ Set.univ f) {xStar : E} (hmin : IsMinOn f Set.univ xStar) (x : E) :
    1 / (2 * L) * ‖gradient f x‖ ^ 2 + (f x - f xStar) ≤ ⟪gradient f x, x - xStar⟫_ℝ := by
  simpa [h.gradient_eq_zero_of_isMinOn hmin] using
    h.div_two_mul_norm_grad_sub_sq_add_sub_le_inner hf x xStar

/-- Self-bounding gradient inequality `‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar)` for any global
lower bound `fStar` of an `L`-smooth (not necessarily convex) function `f`. -/
theorem norm_gradient_sq_le_two_mul_sub {fStar : ℝ} (h : IsLSmooth L f)
    (hlow : ∀ z : E, fStar ≤ f z) (x : E) :
    ‖gradient f x‖ ^ 2 ≤ 2 * L * (f x - fStar) := by
  have hL : 0 < L := h.pos
  have hub := h.apply_le_add_inner_add_half_norm_sq x (x - (1 / L) • gradient f x)
  have hfl := hlow (x - (1 / L) • gradient f x)
  rw [show x - (1 / L) • gradient f x - x = -((1 / L) • gradient f x) by abel,
    inner_neg_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_neg,
    norm_smul, Real.norm_of_nonneg (by positivity : 0 ≤ 1 / L), mul_pow, add_assoc] at hub
  have hL0 : L ≠ 0 := hL.ne'
  have halg : -(1 / L * ‖gradient f x‖ ^ 2) + L / 2 * ((1 / L) ^ 2 * ‖gradient f x‖ ^ 2) =
      -(1 / (2 * L)) * ‖gradient f x‖ ^ 2 := by field_simp; ring
  rw [halg] at hub
  have hdiv : 1 / (2 * L) * ‖gradient f x‖ ^ 2 ≤ f x - fStar := by linarith
  have hmul := mul_le_mul_of_nonneg_left hdiv (by positivity : 0 ≤ 2 * L)
  rwa [← mul_assoc, mul_one_div_cancel (by positivity : 2 * L ≠ 0), one_mul] at hmul

/-- If `Z : Ω → E` lies in `L^2(P)` on a finite measure space, then `ω ↦ gradient f (Z ω)` lies in
`L^2(P)`. -/
theorem memLp_gradient_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (h : IsLSmooth L f) {Z : Ω → E} (hZ : MemLp Z 2 P) :
    MemLp (fun ω ↦ gradient f (Z ω)) 2 P := by
  have hbd : MemLp (fun ω ↦ ‖gradient f 0‖ + L * ‖Z ω‖) 2 P :=
    (memLp_const ‖gradient f 0‖).add (hZ.norm.const_mul L)
  refine hbd.mono' (h.continuous_gradient.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  have hlip := h.lipschitz_gradient 0 (Z ω); rw [sub_zero] at hlip
  linarith [norm_le_insert' (gradient f (Z ω)) (gradient f 0)]

/-- If `Z : Ω → E` lies in `L^2(P)` on a finite measure space, then `ω ↦ f (Z ω)` is integrable
with respect to `P`. -/
theorem integrable_comp {Ω : Type*} {mΩ : MeasurableSpace Ω} {P : Measure Ω}
    [IsFiniteMeasure P] (h : IsLSmooth L f) {Z : Ω → E} (hZ : MemLp Z 2 P) :
    Integrable (fun ω ↦ f (Z ω)) P := by
  have hdom : Integrable (fun ω ↦ |f 0| + ‖gradient f 0‖ * ‖Z ω‖ + L / 2 * ‖Z ω‖ ^ 2) P :=
    ((integrable_const |f 0|).add ((hZ.integrable one_le_two).norm.const_mul ‖gradient f 0‖)).add
      ((hZ.integrable_norm_pow (by norm_num)).const_mul (L / 2))
  refine hdom.mono' (h.continuous.comp_aestronglyMeasurable hZ.aestronglyMeasurable)
    (Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_eq_abs]
  have hsand := h.hasLipschitzGrad.abs_sub_sub_inner_le 0 (Z ω); rw [sub_zero] at hsand
  have hcs := abs_real_inner_le_norm (gradient f 0) (Z ω)
  have h1 : |f (Z ω)| ≤ |f (Z ω) - f 0 - ⟪gradient f 0, Z ω⟫_ℝ| + |f 0 + ⟪gradient f 0, Z ω⟫_ℝ| :=
    by
      simpa only [sub_add_add_cancel, sub_add_cancel] using
        abs_add_le (f (Z ω) - f 0 - ⟪gradient f 0, Z ω⟫_ℝ) (f 0 + ⟪gradient f 0, Z ω⟫_ℝ)
  linarith [abs_add_le (f 0) ⟪gradient f 0, Z ω⟫_ℝ]

end IsLSmooth

end SmoothnessBridges

/-! ### Generalized SGDM trajectories, special-case reductions, and auxiliary sequences -/

section Trajectory

variable {E : Type*} [AddCommGroup E] [Module ℝ E]

/-- Momentum sequence `m_k` of generalized SGDM (`m_0 = 0` and
`m_k = β_k • m_{k - 1} + (1 - β_k) • g_k` for `k ≥ 1`). -/
def gsgdmMomentum (β : ℕ → ℝ) (g : ℕ → E) : ℕ → E
  | 0 => 0
  | k + 1 => β (k + 1) • gsgdmMomentum β g k + (1 - β (k + 1)) • g (k + 1)

@[simp, grind =] theorem gsgdmMomentum_zero (β : ℕ → ℝ) (g : ℕ → E) : gsgdmMomentum β g 0 = 0 :=
  rfl

@[simp, grind =] theorem gsgdmMomentum_succ (β : ℕ → ℝ) (g : ℕ → E) (k : ℕ) :
    gsgdmMomentum β g (k + 1) = β (k + 1) • gsgdmMomentum β g k + (1 - β (k + 1)) • g (k + 1) := rfl

theorem gsgdmMomentum_def (β : ℕ → ℝ) (g : ℕ → E) (k : ℕ) :
    gsgdmMomentum β g k =
      if k = 0 then 0 else β k • gsgdmMomentum β g (k - 1) + (1 - β k) • g k := by
  cases k <;> simp

/-- Recurrence `m_k = β_k • m_{k - 1} + (1 - β_k) • g_k` for `k ≥ 1`. -/
theorem gsgdmMomentum_of_one_le (β : ℕ → ℝ) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmMomentum β g k = β k • gsgdmMomentum β g (k - 1) + (1 - β k) • g k := by
  cases k with | zero => omega | succ _ => rfl

/-- First momentum iterate `m_1 = (1 - β_1) • g_1`. -/
theorem gsgdmMomentum_one (β : ℕ → ℝ) (g : ℕ → E) : gsgdmMomentum β g 1 = (1 - β 1) • g 1 := by
  simp

/-- Constant-momentum specialization `m_k = β • m_{k - 1} + (1 - β) • g_k` with `m_0 = 0`. -/
def gsgdmConstMomentum (β : ℝ) (g : ℕ → E) : ℕ → E := gsgdmMomentum (fun _ ↦ β) g

theorem gsgdmConstMomentum_def (β : ℝ) (g : ℕ → E) :
    gsgdmConstMomentum β g = gsgdmMomentum (fun _ ↦ β) g := rfl

theorem gsgdmConstMomentum_eq (β : ℝ) (g : ℕ → E) (k : ℕ) :
    gsgdmConstMomentum β g k = gsgdmMomentum (fun _ ↦ β) g k := rfl

@[simp, grind =] theorem gsgdmConstMomentum_zero (β : ℝ) (g : ℕ → E) :
    gsgdmConstMomentum β g 0 = 0 := rfl

@[simp, grind =] theorem gsgdmConstMomentum_succ (β : ℝ) (g : ℕ → E) (k : ℕ) :
    gsgdmConstMomentum β g (k + 1) = β • gsgdmConstMomentum β g k + (1 - β) • g (k + 1) := rfl

/-- Constant-momentum recurrence for `k ≥ 1`. -/
theorem gsgdmConstMomentum_of_one_le (β : ℝ) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmConstMomentum β g k = β • gsgdmConstMomentum β g (k - 1) + (1 - β) • g k :=
  gsgdmMomentum_of_one_le (fun _ ↦ β) g hk

/-- First constant-momentum iterate `m_1 = (1 - β) • g_1`. -/
theorem gsgdmConstMomentum_one (β : ℝ) (g : ℕ → E) : gsgdmConstMomentum β g 1 = (1 - β) • g 1 := by
  simp

/-- Closed-form geometric expansion `m_k = (1 - β) • ∑ j ∈ Icc 1 k, β ^ (k - j) • g j` of
constant-parameter momentum for every `k : ℕ`. -/
theorem gsgdmConstMomentum_eq_sum (β : ℝ) (g : ℕ → E) (k : ℕ) :
    gsgdmConstMomentum β g k = (1 - β) • ∑ j ∈ Finset.Icc 1 k, β ^ (k - j) • g j := by
  induction k with
  | zero => simp
  | succ n ih =>
    rw [gsgdmConstMomentum_succ, ih, Finset.sum_Icc_succ_top (Nat.le_add_left 1 n)]
    have hshift : ∑ j ∈ Finset.Icc 1 n, β ^ (n + 1 - j) • g j =
        β • ∑ j ∈ Finset.Icc 1 n, β ^ (n - j) • g j := by
      rw [Finset.smul_sum]
      exact Finset.sum_congr rfl fun j hj ↦ by
        rw [Nat.succ_sub (Finset.mem_Icc.mp hj).2, pow_succ', mul_smul]
    rw [hshift, Nat.sub_self, pow_zero, one_smul, smul_add, smul_comm (1 - β) β]

/-- Iterate sequence `x_k` of generalized SGDM (`x_0 = x_1 = x₁` and
`x_{k + 1} = x_k - γ_k • g_k - η_k • m_k` for `k ≥ 1`). -/
def gsgdmIter (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) : ℕ → E
  | 0 => x₁
  | 1 => x₁
  | k + 2 => gsgdmIter β γ η x₁ g (k + 1) - γ (k + 1) • g (k + 1) -
      η (k + 1) • gsgdmMomentum β g (k + 1)

@[simp, grind =] theorem gsgdmIter_zero (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmIter β γ η x₁ g 0 = x₁ := rfl

@[simp, grind =] theorem gsgdmIter_one (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmIter β γ η x₁ g 1 = x₁ := rfl

theorem gsgdmIter_def (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) :
    gsgdmIter β γ η x₁ g k = if k ≤ 1 then x₁
      else gsgdmIter β γ η x₁ g (k - 1) - γ (k - 1) • g (k - 1) -
        η (k - 1) • gsgdmMomentum β g (k - 1) := by
  match k with | 0 => simp | 1 => simp | _ + 2 => rfl

/-- One-step generalized SGDM update `x_{k + 1} = x_k - γ_k • g_k - η_k • m_k` for `k ≥ 1`. -/
theorem gsgdmIter_succ_of_one_le (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmIter β γ η x₁ g (k + 1) =
      gsgdmIter β γ η x₁ g k - γ k • g k - η k • gsgdmMomentum β g k := by
  cases k with | zero => omega | succ _ => rfl

/-- Explicit formula `x_2 = x₁ - (γ_1 + (1 - β_1) * η_1) • g_1` for the second iterate. -/
theorem gsgdmIter_two (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmIter β γ η x₁ g 2 = x₁ - (γ 1 + (1 - β 1) * η 1) • g 1 := by
  rw [gsgdmIter_succ_of_one_le β γ η x₁ g le_rfl, gsgdmIter_one, gsgdmMomentum_one]; module

/-- Constant-parameter iterate sequence of generalized SGDM. -/
def gsgdmConstIter (β γ η : ℝ) (x₁ : E) (g : ℕ → E) : ℕ → E :=
  gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g

theorem gsgdmConstIter_def (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmConstIter β γ η x₁ g = gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g := rfl

theorem gsgdmConstIter_eq (β γ η : ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) :
    gsgdmConstIter β γ η x₁ g k = gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g k := rfl

@[simp, grind =] theorem gsgdmConstIter_zero (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmConstIter β γ η x₁ g 0 = x₁ := rfl

@[simp, grind =] theorem gsgdmConstIter_one (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmConstIter β γ η x₁ g 1 = x₁ := rfl

/-- One-step constant-parameter generalized SGDM update for `k ≥ 1`. -/
theorem gsgdmConstIter_succ_of_one_le (β γ η : ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmConstIter β γ η x₁ g (k + 1) =
      gsgdmConstIter β γ η x₁ g k - γ • g k - η • gsgdmConstMomentum β g k :=
  gsgdmIter_succ_of_one_le (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g hk

/-- Explicit formula `x_2 = x₁ - (γ + (1 - β) * η) • g_1` for constant-parameter generalized
SGDM. -/
theorem gsgdmConstIter_two (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmConstIter β γ η x₁ g 2 = x₁ - (γ + (1 - β) * η) • g 1 :=
  gsgdmIter_two (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g

mutual

/-- Closed-loop deterministic generalized SGDM iterate sequence driven by `gradF : E → E`. -/
def gsgdmDetIter (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) : ℕ → E
  | 0 => x₁
  | 1 => x₁
  | k + 2 => gsgdmDetIter β γ η x₁ gradF (k + 1) -
      γ (k + 1) • gradF (gsgdmDetIter β γ η x₁ gradF (k + 1)) -
      η (k + 1) • gsgdmDetMomentum β γ η x₁ gradF (k + 1)
termination_by k => 2 * k

/-- Closed-loop deterministic generalized SGDM momentum sequence driven by `gradF : E → E`. -/
def gsgdmDetMomentum (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) : ℕ → E
  | 0 => 0
  | k + 1 => β (k + 1) • gsgdmDetMomentum β γ η x₁ gradF k +
      (1 - β (k + 1)) • gradF (gsgdmDetIter β γ η x₁ gradF (k + 1))
termination_by k => 2 * k + 1

end

@[simp, grind =] theorem gsgdmDetIter_zero (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmDetIter β γ η x₁ gradF 0 = x₁ := by rw [gsgdmDetIter]

@[simp, grind =] theorem gsgdmDetIter_one (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmDetIter β γ η x₁ gradF 1 = x₁ := by rw [gsgdmDetIter]

@[simp, grind =] theorem gsgdmDetMomentum_zero (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmDetMomentum β γ η x₁ gradF 0 = 0 := by rw [gsgdmDetMomentum]

@[simp, grind =] theorem gsgdmDetMomentum_succ (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) (k : ℕ) :
    gsgdmDetMomentum β γ η x₁ gradF (k + 1) = β (k + 1) • gsgdmDetMomentum β γ η x₁ gradF k +
      (1 - β (k + 1)) • gradF (gsgdmDetIter β γ η x₁ gradF (k + 1)) := by rw [gsgdmDetMomentum]

theorem gsgdmDetMomentum_def (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) (k : ℕ) :
    gsgdmDetMomentum β γ η x₁ gradF k = if k = 0 then 0
      else β k • gsgdmDetMomentum β γ η x₁ gradF (k - 1) +
        (1 - β k) • gradF (gsgdmDetIter β γ η x₁ gradF k) := by cases k <;> simp

/-- One-step update for closed-loop deterministic `gsgdmDetIter` when `k ≥ 1`. -/
theorem gsgdmDetIter_succ_of_one_le (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmDetIter β γ η x₁ gradF (k + 1) =
      gsgdmDetIter β γ η x₁ gradF k - γ k • gradF (gsgdmDetIter β γ η x₁ gradF k) -
        η k • gsgdmDetMomentum β γ η x₁ gradF k := by
  cases k with | zero => omega | succ _ => rw [gsgdmDetIter]

theorem gsgdmDetIter_def (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) (k : ℕ) :
    gsgdmDetIter β γ η x₁ gradF k = if k ≤ 1 then x₁
      else gsgdmDetIter β γ η x₁ gradF (k - 1) -
        γ (k - 1) • gradF (gsgdmDetIter β γ η x₁ gradF (k - 1)) -
        η (k - 1) • gsgdmDetMomentum β γ η x₁ gradF (k - 1) := by
  match k with
  | 0 => simp
  | 1 => simp
  | n + 2 =>
    rw [gsgdmDetIter_succ_of_one_le _ _ _ _ _ (Nat.le_add_left 1 n),
      ite_eq_right_iff.mpr fun h ↦ by omega]
    rfl

/-- Exact agreement between `gsgdmDetMomentum` and open-loop `gsgdmMomentum` fed with the gradient
evaluations `k ↦ gradF (gsgdmDetIter β γ η x₁ gradF k)`. -/
theorem gsgdmDetMomentum_eq_gsgdmMomentum (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmDetMomentum β γ η x₁ gradF =
      gsgdmMomentum β (fun k ↦ gradF (gsgdmDetIter β γ η x₁ gradF k)) := by
  ext k; induction k with | zero => simp | succ _ ih => simp [ih]

/-- Exact agreement between `gsgdmDetIter` and open-loop `gsgdmIter` fed with the gradient
evaluations `k ↦ gradF (gsgdmDetIter β γ η x₁ gradF k)`. -/
theorem gsgdmDetIter_eq_gsgdmIter (β γ η : ℕ → ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmDetIter β γ η x₁ gradF =
      gsgdmIter β γ η x₁ (fun k ↦ gradF (gsgdmDetIter β γ η x₁ gradF k)) := by
  ext k; induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simp
    | 1 => simp
    | n + 2 =>
      rw [gsgdmDetIter_succ_of_one_le _ _ _ _ _ (Nat.le_add_left 1 n),
        gsgdmIter_succ_of_one_le _ _ _ _ _ (Nat.le_add_left 1 n),
        ih (n + 1) (Nat.lt_succ_self (n + 1)), gsgdmDetMomentum_eq_gsgdmMomentum]

/-- Constant-parameter closed-loop deterministic generalized SGDM iterate sequence. -/
def gsgdmConstDetIter (β γ η : ℝ) (x₁ : E) (gradF : E → E) : ℕ → E :=
  gsgdmDetIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ gradF

theorem gsgdmConstDetIter_def (β γ η : ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmConstDetIter β γ η x₁ gradF =
      gsgdmDetIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ gradF := rfl

theorem gsgdmConstDetIter_eq (β γ η : ℝ) (x₁ : E) (gradF : E → E) (k : ℕ) :
    gsgdmConstDetIter β γ η x₁ gradF k =
      gsgdmDetIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ gradF k := rfl

@[simp, grind =] theorem gsgdmConstDetIter_zero (β γ η : ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmConstDetIter β γ η x₁ gradF 0 = x₁ := by simp [gsgdmConstDetIter_def]

@[simp, grind =] theorem gsgdmConstDetIter_one (β γ η : ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmConstDetIter β γ η x₁ gradF 1 = x₁ := by simp [gsgdmConstDetIter_def]

/-- Exact agreement between `gsgdmConstDetIter` and `gsgdmConstIter` fed with deterministic
gradients along the trajectory. -/
theorem gsgdmConstDetIter_eq_gsgdmConstIter (β γ η : ℝ) (x₁ : E) (gradF : E → E) :
    gsgdmConstDetIter β γ η x₁ gradF =
      gsgdmConstIter β γ η x₁ (fun k ↦ gradF (gsgdmConstDetIter β γ η x₁ gradF k)) :=
  gsgdmDetIter_eq_gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ gradF

/-- Lookahead sequence `y_k` associated with generalized SGDM (`y_k = x₁` for `k ≤ 1` and
`y_k = x_{k - 1} - γ_{k - 1} • g_{k - 1}` for `k ≥ 2`). -/
def gsgdmLookaheadY (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) : E :=
  if k ≤ 1 then x₁ else gsgdmIter β γ η x₁ g (k - 1) - γ (k - 1) • g (k - 1)

theorem gsgdmLookaheadY_def (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) :
    gsgdmLookaheadY β γ η x₁ g k =
      if k ≤ 1 then x₁ else gsgdmIter β γ η x₁ g (k - 1) - γ (k - 1) • g (k - 1) := rfl

@[simp, grind =] theorem gsgdmLookaheadY_zero (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmLookaheadY β γ η x₁ g 0 = x₁ := rfl

@[simp, grind =] theorem gsgdmLookaheadY_one (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmLookaheadY β γ η x₁ g 1 = x₁ := rfl

@[simp, grind =] theorem gsgdmLookaheadY_succ_of_one_le (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) :
    gsgdmLookaheadY β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k - γ k • g k := by
  rw [gsgdmLookaheadY_def, ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel]

/-- Difference identity `y_k - x_k = η_{k - 1} • m_{k - 1}` for every `k ≥ 1`. -/
theorem gsgdmLookaheadY_sub_gsgdmIter (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmLookaheadY β γ η x₁ g k - gsgdmIter β γ η x₁ g k =
      η (k - 1) • gsgdmMomentum β g (k - 1) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hn1, gsgdmIter_succ_of_one_le _ _ _ _ _ hn1]
    change (gsgdmIter β γ η x₁ g (n + 1) - γ (n + 1) • g (n + 1)) -
      (gsgdmIter β γ η x₁ g (n + 1) - γ (n + 1) • g (n + 1) -
        η (n + 1) • gsgdmMomentum β g (n + 1)) = η (n + 1) • gsgdmMomentum β g (n + 1)
    abel

/-- Reduction of generalized SGDM to vanilla SGD `x_{k + 1} = x_k - (γ_k + η_k) • g_k` when
`β_j = 0` for all `j ≥ 1`. -/
theorem gsgdmIter_sgd_of_beta_zero {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    (hβ : ∀ j, 1 ≤ j → β j = 0) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k - (γ k + η k) • g k := by
  rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hk, gsgdmMomentum_of_one_le _ _ hk, hβ k hk]; module

/-- Reduction of generalized SGDM to vanilla SGD `x_{k + 1} = x_k - γ_k • g_k` when `η_j = 0` for
all `j ≥ 1`. -/
theorem gsgdmIter_sgd_of_eta_zero {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    (hη : ∀ j, 1 ≤ j → η j = 0) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k - γ k • g k := by
  rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hk, hη k hk, zero_smul, sub_zero]

/-- Three-term lookahead representation of generalized SGDM for `k ≥ 1` and `η (k - 1) ≠ 0`:
`x_{k + 1} = y_{k + 1} + (β_k * η_k / η_{k - 1}) • (y_{k + 1} - y_k) +
((β_k * η_k / η_{k - 1}) * γ_k - (1 - β_k) * η_k) • g_k`. -/
theorem gsgdmIter_eq_lookahead_three_term_of_one_le {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (hη : η (k - 1) ≠ 0) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmLookaheadY β γ η x₁ g (k + 1) +
      (β k * η k / η (k - 1)) •
        (gsgdmLookaheadY β γ η x₁ g (k + 1) - gsgdmLookaheadY β γ η x₁ g k) +
      ((β k * η k / η (k - 1)) * γ k - (1 - β k) * η k) • g k := by
  have hm : η k • gsgdmMomentum β g k =
      (β k * η k / η (k - 1)) • (gsgdmLookaheadY β γ η x₁ g k - gsgdmIter β γ η x₁ g k) +
        ((1 - β k) * η k) • g k := by
    rw [gsgdmLookaheadY_sub_gsgdmIter _ _ _ _ _ hk, gsgdmMomentum_of_one_le _ _ hk, smul_add,
      smul_smul, smul_smul, smul_smul, div_mul_cancel₀ _ hη]
    congr 2 <;> ring
  rw [gsgdmIter_succ_of_one_le _ _ _ _ _ hk, hm, gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hk]
  module

/-- Three-term lookahead representation of generalized SGDM for `k ≥ 2` and `η (k - 1) ≠ 0`. -/
theorem gsgdmIter_eq_lookahead_three_term {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 2 ≤ k) (hη : η (k - 1) ≠ 0) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmLookaheadY β γ η x₁ g (k + 1) +
      (β k * η k / η (k - 1)) •
        (gsgdmLookaheadY β γ η x₁ g (k + 1) - gsgdmLookaheadY β γ η x₁ g k) +
      ((β k * η k / η (k - 1)) * γ k - (1 - β k) * η k) • g k :=
  gsgdmIter_eq_lookahead_three_term_of_one_le x₁ g (by omega) hη

/-- Division-free two-step recurrence for constant-parameter generalized SGDM when `k ≥ 2`:
`x_{k + 1} = x_k + β • (x_k - x_{k - 1}) - (γ + (1 - β) * η) • g_k + (β * γ) • g_{k - 1}`. -/
theorem gsgdmConstIter_two_step (β γ η : ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmConstIter β γ η x₁ g (k + 1) = gsgdmConstIter β γ η x₁ g k +
      β • (gsgdmConstIter β γ η x₁ g k - gsgdmConstIter β γ η x₁ g (k - 1)) -
      (γ + (1 - β) * η) • g k + (β * γ) • g (k - 1) := by
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
  have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
  have hn2 : 1 ≤ n + 2 := by omega
  have hstep1 := gsgdmConstIter_succ_of_one_le β γ η x₁ g hn2
  have hstep0 := gsgdmConstIter_succ_of_one_le β γ η x₁ g hn1
  rw [hstep1, gsgdmConstMomentum_of_one_le β g hn2]
  change gsgdmConstIter β γ η x₁ g (n + 2) - γ • g (n + 2) -
      η • (β • gsgdmConstMomentum β g (n + 1) + (1 - β) • g (n + 2)) =
    gsgdmConstIter β γ η x₁ g (n + 2) +
      β • (gsgdmConstIter β γ η x₁ g (n + 2) - gsgdmConstIter β γ η x₁ g (n + 1)) -
      (γ + (1 - β) * η) • g (n + 2) + (β * γ) • g (n + 1)
  have hm : η • gsgdmConstMomentum β g (n + 1) =
      gsgdmConstIter β γ η x₁ g (n + 1) - gsgdmConstIter β γ η x₁ g (n + 2) - γ • g (n + 1) := by
    rw [hstep0]; module
  have hbm : η • (β • gsgdmConstMomentum β g (n + 1) + (1 - β) • g (n + 2)) =
      β • (η • gsgdmConstMomentum β g (n + 1)) + ((1 - β) * η) • g (n + 2) := by module
  rw [hbm, hm]; module

/-- Polyak heavy-ball (SGD-HB) reduction of generalized SGDM for `k ≥ 1` when `γ_j = 0` for all
`j ≥ 1` and `η (k - 1) ≠ 0`. -/
theorem gsgdmIter_polyak_hb_of_one_le {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (hη : η (k - 1) ≠ 0) (hγ : ∀ j, 1 ≤ j → γ j = 0) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k +
      (β k * η k / η (k - 1)) • (gsgdmIter β γ η x₁ g k - gsgdmIter β γ η x₁ g (k - 1)) -
      ((1 - β k) * η k) • g k := by
  have hy1 : gsgdmLookaheadY β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k := by
    rw [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hk, hγ k hk, zero_smul, sub_zero]
  have hy0 : gsgdmLookaheadY β γ η x₁ g k = gsgdmIter β γ η x₁ g (k - 1) := by
    rcases eq_or_lt_of_le hk with rfl | hk2
    · simp
    · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
      have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
      rw [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hn1, hγ (n + 1) hn1, zero_smul, sub_zero]; rfl
  rw [gsgdmIter_eq_lookahead_three_term_of_one_le x₁ g hk hη, hy1, hy0, hγ k hk, mul_zero,
    zero_sub, neg_smul, ← sub_eq_add_neg]

/-- Polyak heavy-ball (SGD-HB) reduction of generalized SGDM for `k ≥ 2` when `γ_j = 0` for all
`j ≥ 1` and `η (k - 1) ≠ 0`. -/
theorem gsgdmIter_polyak_hb {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 2 ≤ k) (hη : η (k - 1) ≠ 0) (hγ : ∀ j, 1 ≤ j → γ j = 0) :
    gsgdmIter β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k +
      (β k * η k / η (k - 1)) • (gsgdmIter β γ η x₁ g k - gsgdmIter β γ η x₁ g (k - 1)) -
      ((1 - β k) * η k) • g k :=
  gsgdmIter_polyak_hb_of_one_le x₁ g (by omega) hη hγ

/-- Nesterov momentum (SGD-N) reduction of generalized SGDM for `k ≥ 1` when `η (k - 1) ≠ 0`,
`β k ≠ 0`, and `γ k = (1 - β k) * η (k - 1) / β k`. -/
theorem gsgdmIter_nesterov_of_one_le {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) (hη : η (k - 1) ≠ 0) (hβ : β k ≠ 0)
    (hγ : γ k = (1 - β k) * η (k - 1) / β k) :
    gsgdmLookaheadY β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k - γ k • g k ∧
      gsgdmIter β γ η x₁ g (k + 1) = gsgdmLookaheadY β γ η x₁ g (k + 1) +
        (β k * η k / η (k - 1)) •
          (gsgdmLookaheadY β γ η x₁ g (k + 1) - gsgdmLookaheadY β γ η x₁ g k) := by
  refine ⟨gsgdmLookaheadY_succ_of_one_le β γ η x₁ g hk, ?_⟩
  have hcancel : (β k * η k / η (k - 1)) * γ k - (1 - β k) * η k = 0 := by
    rw [hγ]; field_simp [hη, hβ]; ring
  rw [gsgdmIter_eq_lookahead_three_term_of_one_le x₁ g hk hη, hcancel, zero_smul, add_zero]

/-- Nesterov momentum (SGD-N) reduction of generalized SGDM for `k ≥ 2` when `η (k - 1) ≠ 0`,
`β k ≠ 0`, and `γ k = (1 - β k) * η (k - 1) / β k`. -/
theorem gsgdmIter_nesterov {β γ η : ℕ → ℝ} (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 2 ≤ k) (hη : η (k - 1) ≠ 0) (hβ : β k ≠ 0)
    (hγ : γ k = (1 - β k) * η (k - 1) / β k) :
    gsgdmLookaheadY β γ η x₁ g (k + 1) = gsgdmIter β γ η x₁ g k - γ k • g k ∧
      gsgdmIter β γ η x₁ g (k + 1) = gsgdmLookaheadY β γ η x₁ g (k + 1) +
        (β k * η k / η (k - 1)) •
          (gsgdmLookaheadY β γ η x₁ g (k + 1) - gsgdmLookaheadY β γ η x₁ g k) :=
  gsgdmIter_nesterov_of_one_le x₁ g (by omega) hη hβ hγ

/-- Stochastic unified momentum (SUM) reduction of constant-parameter generalized SGDM with
`β ≠ 1`, `γ = s * α`, and `η = α / (1 - β) - s * α` for every `k ≥ 1`. -/
theorem gsgdmConstIter_sum {β s α : ℝ} (hβ : β ≠ 1) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    let x := gsgdmConstIter β (s * α) (α / (1 - β) - s * α) x₁ g
    let ysum : ℕ → E := fun j ↦ if j ≤ 1 then x₁ else x (j - 1) - α • g (j - 1)
    let zsum : ℕ → E := fun j ↦ if j ≤ 1 then x₁ else x (j - 1) - (s * α) • g (j - 1)
    ysum (k + 1) = x k - α • g k ∧ zsum (k + 1) = x k - (s * α) • g k ∧
      x (k + 1) = ysum (k + 1) + β • (zsum (k + 1) - zsum k) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hcoef : s * α + (1 - β) * (α / (1 - β) - s * α) = (1 + s * β) * α := by
    field_simp [h1β]; ring
  dsimp only
  refine ⟨by rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel],
    by rw [ite_eq_right_iff.mpr fun h ↦ by omega, Nat.add_sub_cancel], ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [gsgdmConstIter_two, hcoef]
    simp only [Nat.reduceAdd, Nat.not_ofNat_le_one, ↓reduceIte, Nat.add_one_sub_one,
      gsgdmConstIter_one, le_refl]
    module
  · rw [gsgdmConstIter_two_step _ _ _ _ _ hk2, hcoef,
      ite_eq_right_iff.mpr fun h : k + 1 ≤ 1 ↦ by omega,
      ite_eq_right_iff.mpr fun h : k + 1 ≤ 1 ↦ by omega,
      ite_eq_right_iff.mpr fun h : k ≤ 1 ↦ by omega, Nat.add_sub_cancel]
    module

/-- Quasi-hyperbolic momentum (QHM) reduction of constant-parameter generalized SGDM with
`γ = α * (1 - ν)` and `η = α * ν` for every `k ≥ 1`. -/
theorem gsgdmConstIter_qhm (β α ν : ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmConstMomentum β g k = β • gsgdmConstMomentum β g (k - 1) + (1 - β) • g k ∧
      gsgdmConstIter β (α * (1 - ν)) (α * ν) x₁ g (k + 1) =
        gsgdmConstIter β (α * (1 - ν)) (α * ν) x₁ g k -
          α • ((1 - ν) • g k + ν • gsgdmConstMomentum β g k) := by
  refine ⟨gsgdmConstMomentum_of_one_le β g hk, ?_⟩
  rw [gsgdmConstIter_succ_of_one_le _ _ _ _ _ hk]; module

/-- Momentum-added stochastic solver (MASS) reduction of constant-parameter generalized SGDM with
`β ≠ 1`, `γ = α`, and `η = (β * α - lam) / (1 - β)` for every `k ≥ 1`. -/
theorem gsgdmConstIter_mass {β α lam : ℝ} (hβ : β ≠ 1) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    let x := gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g
    let ymass := gsgdmLookaheadY (fun _ ↦ β) (fun _ ↦ α) (fun _ ↦ (β * α - lam) / (1 - β)) x₁ g
    ymass (k + 1) = x k - α • g k ∧
      x (k + 1) = (1 + β) • ymass (k + 1) - β • ymass k + lam • g k := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  have hcoef : α + (1 - β) * ((β * α - lam) / (1 - β)) = (1 + β) * α - lam := by
    field_simp [h1β]; ring
  dsimp only
  refine ⟨gsgdmLookaheadY_succ_of_one_le _ _ _ x₁ g hk, ?_⟩
  rcases eq_or_lt_of_le hk with rfl | hk2
  · rw [gsgdmConstIter_two, hcoef, gsgdmLookaheadY_succ_of_one_le _ _ _ x₁ g le_rfl,
      gsgdmLookaheadY_one, gsgdmIter_one]
    module
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    have hn2 : 1 ≤ n + 2 := by omega
    rw [gsgdmConstIter_two_step _ _ _ _ _ hk2, hcoef,
      gsgdmLookaheadY_succ_of_one_le _ _ _ x₁ g hn2,
      gsgdmLookaheadY_succ_of_one_le _ _ _ x₁ g hn1,
      ← gsgdmConstIter_eq, ← gsgdmConstIter_eq]
    change gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g (n + 2) +
        β • (gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g (n + 2) -
          gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g (n + 1)) -
        ((1 + β) * α - lam) • g (n + 2) + (β * α) • g (n + 1) =
      (1 + β) • (gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g (n + 2) - α • g (n + 2)) -
        β • (gsgdmConstIter β α ((β * α - lam) / (1 - β)) x₁ g (n + 1) - α • g (n + 1)) +
        lam • g (n + 2)
    module

/-- Auxiliary SGD-like sequence `w_k` for constant-parameter generalized SGDM (`w_k = x₁` for
`k ≤ 1` and `w_k = (1 / (1 - β)) • (x_k - β • x_{k - 1} + (β * γ) • g_{k - 1})` for `k ≥ 2`). -/
def gsgdmAuxW (β γ η : ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) : E :=
  if k ≤ 1 then x₁ else (1 / (1 - β)) •
    (gsgdmConstIter β γ η x₁ g k - β • gsgdmConstIter β γ η x₁ g (k - 1) + (β * γ) • g (k - 1))

theorem gsgdmAuxW_def (β γ η : ℝ) (x₁ : E) (g : ℕ → E) (k : ℕ) :
    gsgdmAuxW β γ η x₁ g k = if k ≤ 1 then x₁ else (1 / (1 - β)) •
      (gsgdmConstIter β γ η x₁ g k - β • gsgdmConstIter β γ η x₁ g (k - 1) +
        (β * γ) • g (k - 1)) := rfl

@[simp, grind =] theorem gsgdmAuxW_zero (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmAuxW β γ η x₁ g 0 = x₁ := rfl

@[simp, grind =] theorem gsgdmAuxW_one (β γ η : ℝ) (x₁ : E) (g : ℕ → E) :
    gsgdmAuxW β γ η x₁ g 1 = x₁ := rfl

/-- Explicit formula for `gsgdmAuxW` when `k ≥ 2`. -/
theorem gsgdmAuxW_of_two_le (β γ η : ℝ) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 2 ≤ k) :
    gsgdmAuxW β γ η x₁ g k = (1 / (1 - β)) •
      (gsgdmConstIter β γ η x₁ g k - β • gsgdmConstIter β γ η x₁ g (k - 1) +
        (β * γ) • g (k - 1)) := by
  rw [gsgdmAuxW_def, ite_eq_right_iff.mpr fun h ↦ by omega]

/-- Momentum-shift representation `w_k = x_k - (β * η / (1 - β)) • m_{k - 1}` of the auxiliary
sequence for `β ≠ 1` and `k ≥ 1`. -/
theorem gsgdmAuxW_eq_iter_sub_momentum {β : ℝ} (γ η : ℝ) (hβ : β ≠ 1) (x₁ : E) (g : ℕ → E)
    {k : ℕ} (hk : 1 ≤ k) :
    gsgdmAuxW β γ η x₁ g k =
      gsgdmConstIter β γ η x₁ g k - (β * η / (1 - β)) • gsgdmConstMomentum β g (k - 1) := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    rw [gsgdmAuxW_of_two_le _ _ _ _ _ hk2]
    have hstep := gsgdmConstIter_succ_of_one_le β γ η x₁ g hn1
    have hdiff : gsgdmConstIter β γ η x₁ g (n + 2) - gsgdmConstIter β γ η x₁ g (n + 1) =
        -γ • g (n + 1) - η • gsgdmConstMomentum β g (n + 1) := by rw [hstep]; module
    have hcomb : gsgdmConstIter β γ η x₁ g (n + 2) - β • gsgdmConstIter β γ η x₁ g (n + 1) +
          (β * γ) • g (n + 1) =
        (1 - β) • gsgdmConstIter β γ η x₁ g (n + 2) - (β * η) • gsgdmConstMomentum β g (n + 1) :=
      calc
        gsgdmConstIter β γ η x₁ g (n + 2) - β • gsgdmConstIter β γ η x₁ g (n + 1) +
            (β * γ) • g (n + 1)
          = (1 - β) • gsgdmConstIter β γ η x₁ g (n + 2) +
              β • (gsgdmConstIter β γ η x₁ g (n + 2) - gsgdmConstIter β γ η x₁ g (n + 1)) +
              (β * γ) • g (n + 1) := by module
        _ = (1 - β) • gsgdmConstIter β γ η x₁ g (n + 2) -
              (β * η) • gsgdmConstMomentum β g (n + 1) := by rw [hdiff]; module
    change (1 / (1 - β)) •
        (gsgdmConstIter β γ η x₁ g (n + 2) - β • gsgdmConstIter β γ η x₁ g (n + 1) +
          (β * γ) • g (n + 1)) =
      gsgdmConstIter β γ η x₁ g (n + 2) - (β * η / (1 - β)) • gsgdmConstMomentum β g (n + 1)
    rw [hcomb, smul_sub, smul_smul, smul_smul, one_div_mul_cancel h1β, one_smul,
      one_div_mul_eq_div]

/-- SGD-like one-step recurrence `w_{k + 1} = w_k - (γ + η) • g_k` for `gsgdmAuxW` when `β ≠ 1`
and `k ≥ 1`. -/
theorem gsgdmAuxW_succ {β : ℝ} (γ η : ℝ) (hβ : β ≠ 1) (x₁ : E) (g : ℕ → E) {k : ℕ} (hk : 1 ≤ k) :
    gsgdmAuxW β γ η x₁ g (k + 1) = gsgdmAuxW β γ η x₁ g k - (γ + η) • g k := by
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  rw [gsgdmAuxW_eq_iter_sub_momentum γ η hβ x₁ g (by omega : 1 ≤ k + 1),
    gsgdmAuxW_eq_iter_sub_momentum γ η hβ x₁ g hk, Nat.add_sub_cancel,
    gsgdmConstIter_succ_of_one_le _ _ _ _ _ hk, gsgdmConstMomentum_of_one_le _ _ hk]
  have hc1 : η + β * η / (1 - β) = η / (1 - β) := by field_simp [h1β]; ring
  have hc2 : (η / (1 - β)) * (1 - β) = η := div_mul_cancel₀ η h1β
  have hc3 : (η / (1 - β)) * β = β * η / (1 - β) := by ring
  calc
    gsgdmConstIter β γ η x₁ g k - γ • g k -
        η • (β • gsgdmConstMomentum β g (k - 1) + (1 - β) • g k) -
        (β * η / (1 - β)) • (β • gsgdmConstMomentum β g (k - 1) + (1 - β) • g k)
      = gsgdmConstIter β γ η x₁ g k - γ • g k -
          (η + β * η / (1 - β)) • (β • gsgdmConstMomentum β g (k - 1) + (1 - β) • g k) := by
          module
    _ = gsgdmConstIter β γ η x₁ g k - γ • g k -
          ((η / (1 - β)) * β) • gsgdmConstMomentum β g (k - 1) -
          ((η / (1 - β)) * (1 - β)) • g k := by rw [hc1]; module
    _ = gsgdmConstIter β γ η x₁ g k - (β * η / (1 - β)) • gsgdmConstMomentum β g (k - 1) -
          (γ + η) • g k := by rw [hc2, hc3]; module

/-- Ergodic average `(t : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 t, x k` of iterates `x_1, …, x_t`. -/
def ergodicAvg (x : ℕ → E) (t : ℕ) : E := (t : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 t, x k

theorem ergodicAvg_def (x : ℕ → E) (t : ℕ) :
    ergodicAvg x t = (t : ℝ)⁻¹ • ∑ k ∈ Finset.Icc 1 t, x k := rfl

@[simp, grind =] theorem ergodicAvg_zero (x : ℕ → E) : ergodicAvg x 0 = 0 := by
  simp [ergodicAvg_def]

@[simp, grind =] theorem ergodicAvg_one (x : ℕ → E) : ergodicAvg x 1 = x 1 := by
  simp [ergodicAvg_def]

/-- Jensen's inequality for the ergodic average of a globally convex function `f : E → ℝ` when
`t ≥ 1`. -/
theorem apply_ergodicAvg_le_of_convexOn {f : E → ℝ} (hf : ConvexOn ℝ Set.univ f)
    (x : ℕ → E) {t : ℕ} (ht : 1 ≤ t) :
    f (ergodicAvg x t) ≤ (t : ℝ)⁻¹ * ∑ k ∈ Finset.Icc 1 t, f (x k) := by
  have ht_pos : (0 : ℝ) < t := Nat.cast_pos.mpr (by omega)
  have hw0 : ∀ k ∈ Finset.Icc 1 t, 0 ≤ (t : ℝ)⁻¹ := fun _ _ ↦ by positivity
  have hw1 : ∑ _ ∈ Finset.Icc 1 t, (t : ℝ)⁻¹ = 1 := by
    rw [Finset.sum_const, Nat.card_Icc, show t + 1 - 1 = t by omega, nsmul_eq_mul,
      mul_inv_cancel₀ ht_pos.ne']
  have hj := hf.map_sum_le hw0 hw1 (fun k _ ↦ mem_univ (x k))
  simp only [smul_eq_mul, ← Finset.mul_sum] at hj
  rwa [← Finset.smul_sum, ← ergodicAvg_def] at hj

end Trajectory

/-! ### Filtered stochastic-gradient oracle regularity and martingale orthogonality -/

section StochasticOracleDefs

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Filtered unbiased bounded-variance stochastic first-order oracle condition along the
generalized SGDM trajectory `x_k = gsgdmIter β γ η x₁ (fun j ↦ g j ω) k`. -/
def IsStochasticGradOracle (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (f : E → ℝ) (L σ : ℝ) (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → Ω → E) : Prop :=
  IsLSmooth L f ∧ 0 ≤ σ ∧ (∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (g k)) ∧
    (∀ k, 1 ≤ k → MemLp (g k) 2 P) ∧
    (∀ k, 1 ≤ k → P[g k | ℱ (k - 1)] =ᵐ[P]
      fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)) ∧
    (∀ k, 1 ≤ k → P[fun ω ↦ ‖g k ω -
      gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 | ℱ (k - 1)] ≤ᵐ[P] fun _ ↦ σ ^ 2)

theorem isStochasticGradOracle_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (f : E → ℝ) (L σ : ℝ) (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → Ω → E) :
    IsStochasticGradOracle ℱ P f L σ β γ η x₁ g =
      (IsLSmooth L f ∧ 0 ≤ σ ∧ (∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (g k)) ∧
        (∀ k, 1 ≤ k → MemLp (g k) 2 P) ∧
        (∀ k, 1 ≤ k → P[g k | ℱ (k - 1)] =ᵐ[P]
          fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)) ∧
        (∀ k, 1 ≤ k → P[fun ω ↦ ‖g k ω -
          gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
            fun _ ↦ σ ^ 2)) := rfl

@[simp, grind =] theorem isStochasticGradOracle_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E} :
    IsStochasticGradOracle ℱ P f L σ β γ η x₁ g ↔
      IsLSmooth L f ∧ 0 ≤ σ ∧ (∀ k, 1 ≤ k → StronglyMeasurable[ℱ k] (g k)) ∧
        (∀ k, 1 ≤ k → MemLp (g k) 2 P) ∧
        (∀ k, 1 ≤ k → P[g k | ℱ (k - 1)] =ᵐ[P]
          fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)) ∧
        (∀ k, 1 ≤ k → P[fun ω ↦ ‖g k ω -
          gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
            fun _ ↦ σ ^ 2) := Iff.rfl

/-- Constant-parameter specialization of `IsStochasticGradOracle`. -/
def IsConstStochasticGradOracle (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (f : E → ℝ) (L σ β γ η : ℝ) (x₁ : E) (g : ℕ → Ω → E) : Prop :=
  IsStochasticGradOracle ℱ P f L σ (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g

theorem isConstStochasticGradOracle_def (ℱ : Filtration ℕ mΩ) (P : Measure Ω)
    (f : E → ℝ) (L σ β γ η : ℝ) (x₁ : E) (g : ℕ → Ω → E) :
    IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g =
      IsStochasticGradOracle ℱ P f L σ (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g := rfl

@[simp, grind =] theorem isConstStochasticGradOracle_iff {ℱ : Filtration ℕ mΩ} {P : Measure Ω}
    {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E} :
    IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g ↔
      IsStochasticGradOracle ℱ P f L σ (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g := Iff.rfl

/-- Stochastic gradient noise `ε_k(ω) = g_k(ω) - gradient f (x_k(ω))` along the generalized SGDM
trajectory. -/
def stochGradNoise (f : E → ℝ) (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → Ω → E) (k : ℕ) (ω : Ω) : E :=
  g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)

theorem stochGradNoise_def (f : E → ℝ) (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → Ω → E) (k : ℕ) :
    stochGradNoise f β γ η x₁ g k =
      fun ω ↦ g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) := rfl

@[simp, grind =] theorem stochGradNoise_apply (f : E → ℝ) (β γ η : ℕ → ℝ) (x₁ : E) (g : ℕ → Ω → E)
    (k : ℕ) (ω : Ω) :
    stochGradNoise f β γ η x₁ g k ω =
      g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) := rfl

end StochasticOracleDefs

section StochasticAdaptedness

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω}

namespace IsStochasticGradOracle

variable {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- Underlying `L`-smoothness of `f` from `IsStochasticGradOracle`. -/
theorem isLSmooth (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) : IsLSmooth L f := h.1

/-- Nonnegativity `0 ≤ σ` of the variance bound parameter. -/
theorem sigma_nonneg (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) : 0 ≤ σ := h.2.1

/-- Strong measurability of `g k` with respect to `ℱ k` for `k ≥ 1`. -/
theorem stronglyMeasurable_grad (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) : StronglyMeasurable[ℱ k] (g k) := h.2.2.1 k hk

/-- Square-integrability `MemLp (g k) 2 P` of `g k` for `k ≥ 1`. -/
theorem memLp_grad (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) : MemLp (g k) 2 P := h.2.2.2.1 k hk

/-- Conditional unbiasedness `P[g k | ℱ (k - 1)] =ᵐ[P] gradient f (x_k)` for `k ≥ 1`. -/
theorem condExp_grad (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) {k : ℕ} (hk : 1 ≤ k) :
    P[g k | ℱ (k - 1)] =ᵐ[P] fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) :=
  h.2.2.2.2.1 k hk

/-- Conditional variance bound `P[‖g k - gradient f (x_k)‖ ^ 2 | ℱ (k - 1)] ≤ᵐ[P] σ ^ 2` for
`k ≥ 1`. -/
theorem condExp_norm_sub_sq_le (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    P[fun ω ↦ ‖g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 | ℱ (k - 1)] ≤ᵐ[P]
      fun _ ↦ σ ^ 2 := h.2.2.2.2.2 k hk

/-- Strong `ℱ k`-measurability of the momentum sequence `m_k` for every `k : ℕ`. -/
theorem stronglyMeasurable_gsgdmMomentum (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (k : ℕ) : StronglyMeasurable[ℱ k] (fun ω ↦ gsgdmMomentum β (fun j ↦ g j ω) k) := by
  induction k with
  | zero =>
    simpa only [gsgdmMomentum_zero] using (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] _)
  | succ n ih =>
    simp only [gsgdmMomentum_succ]
    exact ((ih.mono (ℱ.mono (Nat.le_succ n))).const_smul (β (n + 1))).add
      ((h.stronglyMeasurable_grad (Nat.le_add_left 1 n)).const_smul (1 - β (n + 1)))

/-- Square-integrability `MemLp (m_k) 2 P` of the momentum sequence for every `k : ℕ`. -/
theorem memLp_gsgdmMomentum (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    MemLp (fun ω ↦ gsgdmMomentum β (fun j ↦ g j ω) k) 2 P := by
  induction k with
  | zero => simp only [gsgdmMomentum_zero]; exact MemLp.zero'
  | succ n ih =>
    simp only [gsgdmMomentum_succ]
    exact (ih.const_smul (β (n + 1))).add
      ((h.memLp_grad (Nat.le_add_left 1 n)).const_smul (1 - β (n + 1)))

/-- Predictability (`ℱ (k - 1)`-strong measurability) of the generalized SGDM iterate `x_k` for
every `k ≥ 1`. -/
theorem stronglyMeasurable_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) := by
  have hpred : ∀ n : ℕ,
      StronglyMeasurable[ℱ n] (fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) (n + 1)) := fun n ↦ by
    induction n with
    | zero =>
      simpa only [Nat.zero_add, gsgdmIter_one] using
        (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] _)
    | succ m ih =>
      have hm1 : 1 ≤ m + 1 := Nat.le_add_left 1 m
      simp only [gsgdmIter_succ_of_one_le _ _ _ _ _ hm1]
      exact ((ih.mono (ℱ.mono (Nat.le_succ m))).sub
        ((h.stronglyMeasurable_grad hm1).const_smul (γ (m + 1)))).sub
        ((h.stronglyMeasurable_gsgdmMomentum (m + 1)).const_smul (η (m + 1)))
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  simpa only [Nat.add_sub_cancel] using hpred n

/-- Predictability (`ℱ (k - 1)`-strong measurability) of the lookahead point `y_k` for every
`k ≥ 1`. -/
theorem stronglyMeasurable_gsgdmLookaheadY (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa only [Nat.sub_self, gsgdmLookaheadY_one] using
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] _)
  · obtain ⟨n, rfl⟩ : ∃ n, k = n + 2 := ⟨k - 2, by omega⟩
    have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
    simp only [gsgdmLookaheadY_succ_of_one_le _ _ _ _ _ hn1]
    exact ((h.stronglyMeasurable_gsgdmIter hn1).mono (ℱ.mono (by omega : n ≤ n + 1))).sub
      ((h.stronglyMeasurable_grad hn1).const_smul (γ (n + 1)))

/-- Strong `ℱ k`-measurability of `stochGradNoise` for every `k ≥ 1`. -/
theorem stronglyMeasurable_stochGradNoise (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ k] (stochGradNoise f β γ η x₁ g k) := by
  rw [stochGradNoise_def]
  exact (h.stronglyMeasurable_grad hk).sub
    (h.isLSmooth.continuous_gradient.comp_stronglyMeasurable
      ((h.stronglyMeasurable_gsgdmIter hk).mono (ℱ.mono (Nat.sub_le k 1))))

end IsStochasticGradOracle

namespace IsConstStochasticGradOracle

variable {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- View `IsConstStochasticGradOracle` as a general `IsStochasticGradOracle`. -/
theorem isStochasticGradOracle (h : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g) :
    IsStochasticGradOracle ℱ P f L σ (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ g := h

/-- Predictability (`ℱ (k - 1)`-strong measurability) of the auxiliary iterate `w_k` for every
`k ≥ 1`. -/
theorem stronglyMeasurable_gsgdmAuxW (h : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    StronglyMeasurable[ℱ (k - 1)] (fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simpa only [Nat.sub_self, gsgdmAuxW_one] using
      (stronglyMeasurable_const : StronglyMeasurable[ℱ 0] _)
  · simp only [gsgdmAuxW_of_two_le _ _ _ _ _ hk2, gsgdmConstIter_eq]
    have hk1 : 1 ≤ k - 1 := by omega
    have hx_prev := (h.isStochasticGradOracle.stronglyMeasurable_gsgdmIter hk1).mono
      (ℱ.mono (by omega : k - 1 - 1 ≤ k - 1))
    exact (((h.isStochasticGradOracle.stronglyMeasurable_gsgdmIter hk).sub
      (hx_prev.const_smul β)).add
      ((h.isStochasticGradOracle.stronglyMeasurable_grad hk1).const_smul (β * γ))).const_smul
      (1 / (1 - β))

end IsConstStochasticGradOracle

end StochasticAdaptedness

private lemma memLp_finset_sum_two {Ω E ι : Type*} {mΩ : MeasurableSpace Ω}
    [NormedAddCommGroup E] {P : Measure Ω} (s : Finset ι) {F : ι → Ω → E}
    (hF : ∀ i ∈ s, MemLp (F i) 2 P) : MemLp (fun ω ↦ ∑ i ∈ s, F i ω) 2 P := by
  classical
  induction s using Finset.induction with
  | empty => simp only [Finset.sum_empty]; exact MemLp.zero'
  | @insert a s ha ih =>
    simp only [Finset.sum_insert ha]
    exact (hF a (Finset.mem_insert_self a s)).add
      (ih fun i hi ↦ hF i (Finset.mem_insert_of_mem hi))

section StochasticMomentsAndOrthogonality

variable {Ω E : Type*} {mΩ : MeasurableSpace Ω}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  {ℱ : Filtration ℕ mΩ} {P : Measure Ω} [IsProbabilityMeasure P]

namespace IsStochasticGradOracle

variable {f : E → ℝ} {L σ : ℝ} {β γ η : ℕ → ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- Square-integrability `MemLp (x_k) 2 P` of every generalized SGDM iterate `x_k`. -/
theorem memLp_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    MemLp (fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) 2 P := by
  induction k using Nat.strong_induction_on with
  | ind k ih =>
    match k with
    | 0 => simpa only [gsgdmIter_zero] using memLp_const x₁
    | 1 => simpa only [gsgdmIter_one] using memLp_const x₁
    | n + 2 =>
      have hn1 : 1 ≤ n + 1 := Nat.le_add_left 1 n
      simp only [gsgdmIter_succ_of_one_le _ _ _ _ _ hn1]
      exact ((ih (n + 1) (Nat.lt_succ_self (n + 1))).sub
        ((h.memLp_grad hn1).const_smul (γ (n + 1)))).sub
        ((h.memLp_gsgdmMomentum (n + 1)).const_smul (η (n + 1)))

/-- Square-integrability `MemLp (y_k) 2 P` of every lookahead point `y_k`. -/
theorem memLp_gsgdmLookaheadY (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    MemLp (fun ω ↦ gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k) 2 P := by
  by_cases hk : k ≤ 1
  · have heq : (fun ω ↦ gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k) = fun _ ↦ x₁ := by
      ext ω; rw [gsgdmLookaheadY_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [heq]; exact memLp_const x₁
  · have hk1 : 1 ≤ k - 1 := by omega
    have heq : (fun ω ↦ gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k) =
        (fun ω ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) (k - 1)) - γ (k - 1) • g (k - 1) := by
      ext ω; rw [gsgdmLookaheadY_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; rfl
    rw [heq]
    exact (h.memLp_gsgdmIter (k - 1)).sub ((h.memLp_grad hk1).const_smul (γ (k - 1)))

/-- Square-integrability `MemLp (\bar{x}_t) 2 P` of the ergodic average of generalized SGDM
iterates. -/
theorem memLp_ergodicAvg_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (t : ℕ) :
    MemLp (fun ω ↦ ergodicAvg (fun k ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) t) 2 P := by
  simp only [ergodicAvg_def]
  exact (memLp_finset_sum_two (Finset.Icc 1 t) fun k _ ↦ h.memLp_gsgdmIter k).const_smul (t : ℝ)⁻¹

/-- Square-integrability of `ω ↦ gradient f (x_k(ω))` for every `k : ℕ`. -/
theorem memLp_gradient_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    MemLp (fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)) 2 P :=
  h.isLSmooth.memLp_gradient_comp (h.memLp_gsgdmIter k)

/-- Integrability of `ω ↦ f (x_k(ω))` for every `k : ℕ`. -/
theorem integrable_apply_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    Integrable (fun ω ↦ f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)) P :=
  h.isLSmooth.integrable_comp (h.memLp_gsgdmIter k)

/-- Integrability of `ω ↦ f (y_k(ω))` for every `k : ℕ`. -/
theorem integrable_apply_gsgdmLookaheadY (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (k : ℕ) : Integrable (fun ω ↦ f (gsgdmLookaheadY β γ η x₁ (fun j ↦ g j ω) k)) P :=
  h.isLSmooth.integrable_comp (h.memLp_gsgdmLookaheadY k)

/-- Integrability of `ω ↦ f (\bar{x}_t(ω))` for every `t : ℕ`. -/
theorem integrable_apply_ergodicAvg_gsgdmIter (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    (t : ℕ) :
    Integrable (fun ω ↦ f (ergodicAvg (fun k ↦ gsgdmIter β γ η x₁ (fun j ↦ g j ω) k) t)) P :=
  h.isLSmooth.integrable_comp (h.memLp_ergodicAvg_gsgdmIter t)

/-- Square-integrability `MemLp (stochGradNoise f β γ η x₁ g k) 2 P` for `k ≥ 1`. -/
theorem memLp_stochGradNoise (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) : MemLp (stochGradNoise f β γ η x₁ g k) 2 P :=
  (h.memLp_grad hk).sub (h.memLp_gradient_gsgdmIter k)

/-- Martingale-difference property `P[stochGradNoise f β γ η x₁ g k | ℱ (k - 1)] =ᵐ[P] 0` for
`k ≥ 1`. -/
theorem condExp_stochGradNoise_ae_eq_zero (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) : P[stochGradNoise f β γ η x₁ g k | ℱ (k - 1)] =ᵐ[P] 0 := by
  let gradX : Ω → E := fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)
  have hg_int : Integrable (g k) P := (h.memLp_grad hk).integrable one_le_two
  have hgrad_int : Integrable gradX P := (h.memLp_gradient_gsgdmIter k).integrable one_le_two
  have hgrad_meas : StronglyMeasurable[ℱ (k - 1)] gradX :=
    h.isLSmooth.continuous_gradient.comp_stronglyMeasurable (h.stronglyMeasurable_gsgdmIter hk)
  have hsub := condExp_sub hg_int hgrad_int (ℱ (k - 1))
  have hself : P[gradX | ℱ (k - 1)] = gradX :=
    condExp_of_stronglyMeasurable (ℱ.le (k - 1)) hgrad_meas hgrad_int
  rw [stochGradNoise_def]
  change P[g k - gradX | ℱ (k - 1)] =ᵐ[P] 0
  filter_upwards [hsub, h.condExp_grad hk] with ω hω1 hω2
  simp [Pi.sub_apply, hω1, hω2, hself, gradX]

/-- Orthogonality `∫ ω, ⟪Z ω, stochGradNoise … k ω⟫_ℝ ∂P = 0` against any `ℱ (k - 1)`-measurable
`Z ∈ L^2(P)` for `k ≥ 1`. -/
theorem integral_inner_stochGradNoise_left_eq_zero
    (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) {k : ℕ} (hk : 1 ≤ k)
    {Z : Ω → E} (hZ_meas : StronglyMeasurable[ℱ (k - 1)] Z) (hZ_L2 : MemLp Z 2 P) :
    ∫ ω, ⟪Z ω, stochGradNoise f β γ η x₁ g k ω⟫_ℝ ∂P = 0 := by
  have hε_L2 := h.memLp_stochGradNoise hk
  have hint : Integrable (fun ω ↦ ⟪Z ω, stochGradNoise f β γ η x₁ g k ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hZ_L2 hε_L2)
  have hpull : P[fun ω ↦ ⟪Z ω, stochGradNoise f β γ η x₁ g k ω⟫_ℝ | ℱ (k - 1)] =ᵐ[P]
      fun ω ↦ ⟪Z ω, P[stochGradNoise f β γ η x₁ g k | ℱ (k - 1)] ω⟫_ℝ :=
    condExp_bilin_of_stronglyMeasurable_left (innerSL ℝ) hZ_meas hint
      (hε_L2.integrable one_le_two)
  have hzero : P[fun ω ↦ ⟪Z ω, stochGradNoise f β γ η x₁ g k ω⟫_ℝ | ℱ (k - 1)] =ᵐ[P] 0 := by
    filter_upwards [hpull, h.condExp_stochGradNoise_ae_eq_zero hk] with ω hp hz
    simp only [Pi.zero_apply] at hz ⊢; rw [hp, hz, inner_zero_right]
  rw [← integral_condExp (ℱ.le (k - 1)), integral_congr_ae hzero]
  simp

/-- Orthogonality `∫ ω, ⟪stochGradNoise … k ω, Z ω⟫_ℝ ∂P = 0` against any `ℱ (k - 1)`-measurable
`Z ∈ L^2(P)` for `k ≥ 1`. -/
theorem integral_inner_stochGradNoise_right_eq_zero
    (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g) {k : ℕ} (hk : 1 ≤ k)
    {Z : Ω → E} (hZ_meas : StronglyMeasurable[ℱ (k - 1)] Z) (hZ_L2 : MemLp Z 2 P) :
    ∫ ω, ⟪stochGradNoise f β γ η x₁ g k ω, Z ω⟫_ℝ ∂P = 0 := by
  simpa only [real_inner_comm (Z _)] using
    h.integral_inner_stochGradNoise_left_eq_zero hk hZ_meas hZ_L2

/-- Tower identity `∫ ω, ⟪g k ω, Z ω⟫_ℝ ∂P = ∫ ω, ⟪gradient f (x_k ω), Z ω⟫_ℝ ∂P` for any
`ℱ (k - 1)`-measurable `Z ∈ L^2(P)` when `k ≥ 1`. -/
theorem integral_inner_stochGrad_right_eq (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) {Z : Ω → E} (hZ_meas : StronglyMeasurable[ℱ (k - 1)] Z)
    (hZ_L2 : MemLp Z 2 P) :
    ∫ ω, ⟪g k ω, Z ω⟫_ℝ ∂P =
      ∫ ω, ⟪gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k), Z ω⟫_ℝ ∂P := by
  have hε_int : Integrable (fun ω ↦ ⟪stochGradNoise f β γ η x₁ g k ω, Z ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 (h.memLp_stochGradNoise hk) hZ_L2)
  have hgrad_int :
      Integrable (fun ω ↦ ⟪gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k), Z ω⟫_ℝ) P :=
    memLp_one_iff_integrable.mp
      ((innerSL ℝ).memLp_of_bilin 1 (h.memLp_gradient_gsgdmIter k) hZ_L2)
  have hsplit : (fun ω ↦ ⟪g k ω, Z ω⟫_ℝ) =
      fun ω ↦ ⟪stochGradNoise f β γ η x₁ g k ω, Z ω⟫_ℝ +
        ⟪gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k), Z ω⟫_ℝ := by
    ext ω; rw [← inner_add_left, stochGradNoise_apply, sub_add_cancel]
  rw [hsplit, integral_add hε_int hgrad_int,
    h.integral_inner_stochGradNoise_right_eq_zero hk hZ_meas hZ_L2, zero_add]

/-- Tower identity `∫ ω, ⟪Z ω, g k ω⟫_ℝ ∂P = ∫ ω, ⟪Z ω, gradient f (x_k ω)⟫_ℝ ∂P` for any
`ℱ (k - 1)`-measurable `Z ∈ L^2(P)` when `k ≥ 1`. -/
theorem integral_inner_stochGrad_left_eq (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) {Z : Ω → E} (hZ_meas : StronglyMeasurable[ℱ (k - 1)] Z)
    (hZ_L2 : MemLp Z 2 P) :
    ∫ ω, ⟪Z ω, g k ω⟫_ℝ ∂P =
      ∫ ω, ⟪Z ω, gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)⟫_ℝ ∂P := by
  simpa only [real_inner_comm _ (Z _)] using
    h.integral_inner_stochGrad_right_eq hk hZ_meas hZ_L2

/-- Unconditional noise variance bound `∫ ω, ‖stochGradNoise f β γ η x₁ g k ω‖ ^ 2 ∂P ≤ σ ^ 2`
for `k ≥ 1`. -/
theorem integral_norm_stochGradNoise_sq_le (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖stochGradNoise f β γ η x₁ g k ω‖ ^ 2 ∂P ≤ σ ^ 2 := by
  rw [← integral_condExp (ℱ.le (k - 1))]
  simpa using integral_mono_ae integrable_condExp (integrable_const (σ ^ 2))
    (h.condExp_norm_sub_sq_le hk)

/-- Pairwise martingale-difference orthogonality
`∫ ω, ⟪stochGradNoise … i ω, stochGradNoise … j ω⟫_ℝ ∂P = 0` for distinct indices `i ≠ j` with
`i, j ≥ 1`. -/
theorem integral_inner_stochGradNoise_ne_eq_zero
    (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {i j : ℕ} (hi : 1 ≤ i) (hj : 1 ≤ j) (hij : i ≠ j) :
    ∫ ω, ⟪stochGradNoise f β γ η x₁ g i ω, stochGradNoise f β γ η x₁ g j ω⟫_ℝ ∂P = 0 := by
  rcases lt_or_gt_of_ne hij with hlt | hgt
  · exact h.integral_inner_stochGradNoise_left_eq_zero hj
      ((h.stronglyMeasurable_stochGradNoise hi).mono (ℱ.mono (by omega : i ≤ j - 1)))
      (h.memLp_stochGradNoise hi)
  · exact h.integral_inner_stochGradNoise_right_eq_zero hi
      ((h.stronglyMeasurable_stochGradNoise hj).mono (ℱ.mono (by omega : j ≤ i - 1)))
      (h.memLp_stochGradNoise hj)

/-- Pythagorean second-moment decomposition
`∫ ω, ‖g k ω‖ ^ 2 ∂P = ∫ ω, ‖gradient f (x_k ω)‖ ^ 2 ∂P + ∫ ω, ‖g k ω - gradient f (x_k ω)‖ ^ 2 ∂P`
for `k ≥ 1`. -/
theorem integral_norm_stochGrad_sq_eq (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖g k ω‖ ^ 2 ∂P =
      (∫ ω, ‖gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P) +
        ∫ ω, ‖g k ω - gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P := by
  let gradX : Ω → E := fun ω ↦ gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)
  let ε : Ω → E := stochGradNoise f β γ η x₁ g k
  have hgrad_L2 : MemLp gradX 2 P := h.memLp_gradient_gsgdmIter k
  have hε_L2 : MemLp ε 2 P := h.memLp_stochGradNoise hk
  have hgrad_meas : StronglyMeasurable[ℱ (k - 1)] gradX :=
    h.isLSmooth.continuous_gradient.comp_stronglyMeasurable (h.stronglyMeasurable_gsgdmIter hk)
  have h1 : Integrable (fun ω ↦ ‖gradX ω‖ ^ 2) P := hgrad_L2.integrable_norm_pow (by norm_num)
  have h2 : Integrable (fun ω ↦ 2 * ⟪gradX ω, ε ω⟫_ℝ) P :=
    (memLp_one_iff_integrable.mp ((innerSL ℝ).memLp_of_bilin 1 hgrad_L2 hε_L2)).const_mul 2
  have h12 : Integrable (fun ω ↦ ‖gradX ω‖ ^ 2 + 2 * ⟪gradX ω, ε ω⟫_ℝ) P := h1.add h2
  have h3 : Integrable (fun ω ↦ ‖ε ω‖ ^ 2) P := hε_L2.integrable_norm_pow (by norm_num)
  have hexp : (fun ω ↦ ‖g k ω‖ ^ 2) =
      fun ω ↦ (‖gradX ω‖ ^ 2 + 2 * ⟪gradX ω, ε ω⟫_ℝ) + ‖ε ω‖ ^ 2 := by
    ext ω; rw [show g k ω = gradX ω + ε ω by simp [gradX, ε], norm_add_sq_real]
  rw [hexp, integral_add h12 h3, integral_add h1 h2, integral_const_mul,
    h.integral_inner_stochGradNoise_left_eq_zero hk hgrad_meas hgrad_L2, mul_zero, add_zero]
  rfl

/-- Unconditional second-moment bound
`∫ ω, ‖g k ω‖ ^ 2 ∂P ≤ (∫ ω, ‖gradient f (x_k ω)‖ ^ 2 ∂P) + σ ^ 2` for `k ≥ 1`. -/
theorem integral_norm_stochGrad_sq_le (h : IsStochasticGradOracle ℱ P f L σ β γ η x₁ g)
    {k : ℕ} (hk : 1 ≤ k) :
    ∫ ω, ‖g k ω‖ ^ 2 ∂P ≤
      (∫ ω, ‖gradient f (gsgdmIter β γ η x₁ (fun j ↦ g j ω) k)‖ ^ 2 ∂P) + σ ^ 2 := by
  have heq := h.integral_norm_stochGrad_sq_eq hk
  have hbd := h.integral_norm_stochGradNoise_sq_le hk
  simp only [stochGradNoise_apply] at hbd
  linarith

end IsStochasticGradOracle

namespace IsConstStochasticGradOracle

variable {f : E → ℝ} {L σ β γ η : ℝ} {x₁ : E} {g : ℕ → Ω → E}

/-- Square-integrability `MemLp (w_k) 2 P` of the auxiliary iterate `w_k` for every `k : ℕ`. -/
theorem memLp_gsgdmAuxW (h : IsConstStochasticGradOracle ℱ P f L σ β γ η x₁ g) (k : ℕ) :
    MemLp (fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) 2 P := by
  by_cases hk : k ≤ 1
  · have heq : (fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) = fun _ ↦ x₁ := by
      ext ω; rw [gsgdmAuxW_def, ite_eq_left_iff.mpr fun h ↦ absurd hk h]
    rw [heq]; exact memLp_const x₁
  · have hk1 : 1 ≤ k - 1 := by omega
    have heq : (fun ω ↦ gsgdmAuxW β γ η x₁ (fun j ↦ g j ω) k) =
        (1 / (1 - β)) •
          (((fun ω ↦ gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁ (fun j ↦ g j ω) k) -
              β • fun ω ↦ gsgdmIter (fun _ ↦ β) (fun _ ↦ γ) (fun _ ↦ η) x₁
                (fun j ↦ g j ω) (k - 1)) +
            (β * γ) • g (k - 1)) := by
      ext ω; rw [gsgdmAuxW_def, ite_eq_right_iff.mpr fun h ↦ absurd h hk]; rfl
    rw [heq]
    exact (((h.isStochasticGradOracle.memLp_gsgdmIter k).sub
      ((h.isStochasticGradOracle.memLp_gsgdmIter (k - 1)).const_smul β)).add
      ((h.isStochasticGradOracle.memLp_grad hk1).const_smul (β * γ))).const_smul (1 / (1 - β))

end IsConstStochasticGradOracle

end StochasticMomentsAndOrthogonality

end Papers.arxiv_2602_23444

end
