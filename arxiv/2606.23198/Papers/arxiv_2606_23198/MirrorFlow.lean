module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raphaël Berthier, Loucas Pillaud-Vivien,
   "Incremental Learning in Mirror Flows", arXiv:2606.23198, https://arxiv.org/abs/2606.23198.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Papers.arxiv_2606_23198.ConvexPrelims
public import Papers.arxiv_2606_23198.SubgradientFlow

import Mathlib.Analysis.BoundedVariation
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import TauCeti.Analysis.Convex.Differentiability

/-!
# Mirror Flows with Convex Quadratic Losses, Dual Subgradient Reductions, and Existence Theory

This module formalizes under standard Lean axioms the theory of smooth and generalized non-smooth
mirror flows driven by a convex quadratic loss and a proper, convex, lower semicontinuous mirror
potential, their preconditioned and reduced dual subgradient-flow characterizations, the
existence and uniqueness of Lipschitz dual mirror-flow trajectories, and the variational
characterization of associated primal trajectories as time-varying quadratic-loss minimizers over
dual subdifferentials.

All definitions and theorems are developed first over a finite-dimensional real inner product space
`E` (or a general real inner product space where finite dimensionality is unnecessary), followed by
explicit specializations to `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ`.

## Main declarations

* `Papers.arxiv_2606_23198.quadLoss`, `Papers.arxiv_2606_23198.gradQuadLoss`,
  `Papers.arxiv_2606_23198.hasGradientAt_quadLoss`,
  `Papers.arxiv_2606_23198.convexOn_quadLoss`,
  `Papers.arxiv_2606_23198.norm_psdSqrt_sub_psdPinverseSqrt_sq`,
  `Papers.arxiv_2606_23198.bddBelow_quadLoss`,
  `Papers.arxiv_2606_23198.strictConvexOn_quadLoss_of_ker_eq_bot`: convex quadratic loss
  `ℓ(x) = (1/2) ⟪x, M x⟫ - ⟪q, x⟫ + c`, gradient `∇ℓ(x) = M x - q`, completion-of-the-square
  identity, lower boundedness under `q ∈ range M`, and strict convexity when `ker M = ⊥`.
* `Papers.arxiv_2606_23198.IsSmoothMirrorFlowWithPrimal`,
  `Papers.arxiv_2606_23198.IsSmoothMirrorFlow`,
  `Papers.arxiv_2606_23198.IsMirrorFlowWithPrimal`,
  `Papers.arxiv_2606_23198.IsMirrorFlow`,
  `Papers.arxiv_2606_23198.IsMirrorFlowWithPrimal.rescale`: smooth and generalized
  almost-everywhere mirror flows and simultaneous time-and-potential rescaling.
* `Papers.arxiv_2606_23198.IsPreconditionedDualFlow`,
  `Papers.arxiv_2606_23198.IsReducedSubgradientDualFlow`,
  `Papers.arxiv_2606_23198.isMirrorFlow_iff_isPreconditionedDualFlow`,
  `Papers.arxiv_2606_23198.mem_range_sub_of_lipschitz_of_isMirrorFlow`,
  `Papers.arxiv_2606_23198.equivalences_mirrorFlow_of_mem_range`,
  `Papers.arxiv_2606_23198.equivalences_mirrorFlow_lipschitz`,
  `Papers.arxiv_2606_23198.equivalences_mirrorFlow_of_ker_eq_bot`,
  `Papers.arxiv_2606_23198.not_equivalences_mirrorFlow_subgradientFlow_unconditional`:
  equivalences between mirror flows, preconditioned dual differential inclusions, and reduced
  subgradient flows, automatic `range M` confinement for Lipschitz trajectories, and the explicit
  `ℝ²` counterexample when `ker M ≠ {0}` without range confinement.
* `Papers.arxiv_2606_23198.mirrorFlowTrajectory`,
  `Papers.arxiv_2606_23198.existence_uniqueness_mirrorFlow`,
  `Papers.arxiv_2606_23198.existsUnique_lipschitz_mirrorFlow_Ici`,
  `Papers.arxiv_2606_23198.primal_argmin_of_mirrorFlow`,
  `Papers.arxiv_2606_23198.mem_mirrorFlow_init_of_mem_intrinsicInterior`,
  `Papers.arxiv_2606_23198.ae_eq_gradQuadLoss_and_quadLoss_of_primal`,
  `Papers.arxiv_2606_23198.ae_eq_primal_of_ker_eq_bot`: existence and uniqueness of Lipschitz
  mirror-flow solutions, almost-everywhere minimization `x(t) ∈ Argmin_{y ∈ ∂h*(w(t))} ℓ(y)`, and
  almost-everywhere uniqueness of loss gradients, loss values, and (when `ker M = ⊥`) primal
  trajectories.

## Source correspondence

Read against `mirror-flows.tex` (`arXiv:2606.23198`):

* Section 3.1 (lines 106–125, 144–154), and
  Section 5.3.2 Eq. `\eqref{eq:aux-4}` (lines 790–798): `quadLoss`, `gradQuadLoss`,
  `IsSmoothMirrorFlowWithPrimal`, `IsSmoothMirrorFlow`, `IsMirrorFlowWithPrimal`, `IsMirrorFlow`,
  and `IsMirrorFlowWithPrimal.rescale`.
* Section 3.1 Proposition 3.4 (`\label{prop:equivalences-mf-gf}`, lines 182–203) and Section 5.1
  (`\label{sec:proof-equivalences-mf-gf}`, lines 597–645): `IsPreconditionedDualFlow`,
  `IsReducedSubgradientDualFlow`, `isMirrorFlow_iff_isPreconditionedDualFlow`,
  `equivalences_mirrorFlow_of_mem_range`, `equivalences_mirrorFlow_lipschitz`,
  `equivalences_mirrorFlow_of_ker_eq_bot`, and `_euclidean` specializations.
* Section 3.1 Theorem 3.5 (`\label{thm:existence-mirror-flow}`, lines 204–223) and Section 5.2.2
  (`\label{subsec:proof-existence-mirror-flow}`, lines 677–711): `mirrorFlowTrajectory`,
  `existence_uniqueness_mirrorFlow`, `existsUnique_lipschitz_mirrorFlow_Ici`,
  `primal_argmin_of_mirrorFlow`, `mem_mirrorFlow_init_of_mem_intrinsicInterior`,
  `ae_eq_gradQuadLoss_and_quadLoss_of_primal`, `ae_eq_primal_of_ker_eq_bot`, and `_euclidean`
  specializations.

## Formalization Notes

In Proposition 3.4 (`\label{prop:equivalences-mf-gf}`, lines 184–198 of `arXiv:2606.23198`), when
`ker M ≠ {0}`, equivalence with item `(c)` requires the range-confinement condition
`∀ t ≥ 0, w(t) - w(0) ∈ Span M` (`w(t) = w(0) + M^{1/2} u(t)`), which is noted in the prose
immediately following Proposition 3.4 (line 200) and used in the `(b) ⇒ (c)` and `(c) ⇒ (a)` steps
of Section 5.1 (lines 634 and 637). Equivalence `(a) ⇔ (b)` holds unconditionally
(`isMirrorFlow_iff_isPreconditionedDualFlow`), and `∀ t ≥ 0, w(t) - w(0) ∈ Span M` holds
automatically for every locally absolutely continuous / Lipschitz solution of `(a)` or `(b)`
(`mem_range_sub_of_lipschitz_of_isMirrorFlow`). When `(c)` is assumed alone for a singular `M`, an
arbitrary component in `ker M = (Span M)ᗮ` is annihilated by `(M†)^{1/2}`, as witnessed by the
smooth Lipschitz trajectory on `ℝ²` in `not_equivalences_mirrorFlow_subgradientFlow_unconditional`.
-/

public section

noncomputable section

open Filter Function MeasureTheory Metric Set Topology
open scoped ENNReal Gradient InnerProductSpace MatrixOrder NNReal Pointwise

namespace Papers.arxiv_2606_23198

/-! ### Convex quadratic loss and positive semidefinite completion of the square -/

section QuadLossGeneral

/-- Convex quadratic loss functional `ℓ(x) = (1/2) ⟪x, M x⟫_ℝ - ⟪q, x⟫_ℝ + c` on a real inner
product space `E`. -/
def quadLoss {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (c : ℝ) (x : E) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ - ⟪q, x⟫_ℝ + c
/-- Definitional formula of `quadLoss`. -/
theorem quadLoss_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (c : ℝ) (x : E) :
    quadLoss M q c x = (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ - ⟪q, x⟫_ℝ + c := (rfl)
/-- Pointwise evaluation of `quadLoss`. -/
@[simp, grind =] theorem quadLoss_apply {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (c : ℝ) (x : E) :
    quadLoss M q c x = (1 / 2 : ℝ) * ⟪x, M x⟫_ℝ - ⟪q, x⟫_ℝ + c := (rfl)

/-- Formal gradient map `∇ℓ(x) = M x - q` of the quadratic loss `quadLoss M q c`. -/
def gradQuadLoss {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (x : E) : E := M x - q
/-- Definitional formula of `gradQuadLoss`. -/
theorem gradQuadLoss_def {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (x : E) : gradQuadLoss M q x = M x - q := (rfl)
/-- Pointwise evaluation of `gradQuadLoss`. -/
@[simp, grind =] theorem gradQuadLoss_apply {E : Type*} [AddCommGroup E] [Module ℝ E]
    (M : E →ₗ[ℝ] E) (q : E) (x : E) : gradQuadLoss M q x = M x - q := (rfl)

/-- Whenever `q ∈ LinearMap.range M`, every gradient value `gradQuadLoss M q x = M x - q` lies in
`LinearMap.range M`. -/
theorem gradQuadLoss_mem_range {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : E →ₗ[ℝ] E} {q : E} (hq : q ∈ LinearMap.range M) (x : E) :
    gradQuadLoss M q x ∈ LinearMap.range M := by
  rw [gradQuadLoss_apply]
  exact (LinearMap.range M).sub_mem (LinearMap.mem_range_self M x) hq

/-- When `LinearMap.ker M = ⊥`, `gradQuadLoss M q` is injective. -/
theorem gradQuadLoss_injective_of_ker_eq_bot {E : Type*} [AddCommGroup E] [Module ℝ E]
    {M : E →ₗ[ℝ] E} (hker : LinearMap.ker M = ⊥) (q : E) :
    Injective (gradQuadLoss M q) := by
  intro x₁ x₂ h
  simp only [gradQuadLoss_apply, sub_left_inj] at h
  exact LinearMap.ker_eq_bot.1 hker h

section InnerProductQuadLoss

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Exact second-order expansion of `quadLoss M q c` for symmetric positive semidefinite `M`. -/
theorem quadLoss_add {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) (x v : E) :
    quadLoss M q c (x + v) =
      quadLoss M q c x + ⟪gradQuadLoss M q x, v⟫_ℝ + (1 / 2 : ℝ) * ⟪v, M v⟫_ℝ := by
  simp only [quadLoss_apply, gradQuadLoss_apply, map_add, inner_add_left, inner_add_right,
    inner_sub_left]
  have hsym₁ : ⟪x, M v⟫_ℝ = ⟪M x, v⟫_ℝ := (hM.isSymmetric x v).symm
  have hsym₂ : ⟪v, M x⟫_ℝ = ⟪M x, v⟫_ℝ := real_inner_comm (M x) v
  linarith

private lemma quadLoss_combo_sub_eq (M : E →ₗ[ℝ] E) (q : E) (c : ℝ) (x y : E) {a b : ℝ}
    (hab : a + b = 1) :
    a * quadLoss M q c x + b * quadLoss M q c y - quadLoss M q c (a • x + b • y) =
      (1 / 2 : ℝ) * a * b * ⟪x - y, M (x - y)⟫_ℝ := by
  simp only [quadLoss_apply, map_add, map_smul, map_sub, inner_add_left, inner_add_right,
    inner_sub_left, inner_sub_right, real_inner_smul_left, real_inner_smul_right]
  have hb_eq : b = 1 - a := by linarith
  subst hb_eq; ring

private lemma inner_eq_zero_iff_apply_eq_zero_of_isSymmPSD {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    (z : E) : ⟪z, M z⟫_ℝ = 0 ↔ M z = 0 := by
  refine ⟨fun hz ↦ ?_, fun hz ↦ by simp [hz]⟩
  set a : ℝ := ‖M z‖ ^ 2
  set b : ℝ := ⟪M z, M (M z)⟫_ℝ
  have hb : 0 ≤ b := hM.inner_nonneg (M z)
  have hnn : 0 ≤ ⟪(b + 1) • z - a • M z, M ((b + 1) • z - a • M z)⟫_ℝ :=
    hM.inner_nonneg ((b + 1) • z - a • M z)
  simp only [map_sub, map_smul, inner_sub_left, inner_sub_right, real_inner_smul_left,
    real_inner_smul_right, hz] at hnn
  have hsym : ⟪M z, M z⟫_ℝ = a := real_inner_self_eq_norm_sq (M z)
  have hsym2 : ⟪z, M (M z)⟫_ℝ = a := by rw [← hM.isSymmetric z (M z), hsym]
  rw [hsym, hsym2] at hnn
  have ha_sq : a ^ 2 ≤ 0 := by nlinarith
  have ha0 : a = 0 := sq_eq_zero_iff.1 (le_antisymm ha_sq (sq_nonneg a))
  exact norm_eq_zero.1 (sq_eq_zero_iff.1 ha0)

/-- For symmetric positive semidefinite `M`, `quadLoss M q c` is convex on `E`. -/
theorem convexOn_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) :
    ConvexOn ℝ univ (quadLoss M q c) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := quadLoss_combo_sub_eq M q c x y hab
  have hnn : 0 ≤ (1 / 2 : ℝ) * a * b * ⟪x - y, M (x - y)⟫_ℝ :=
    mul_nonneg (mul_nonneg (mul_nonneg (by positivity) ha) hb) (hM.inner_nonneg (x - y))
  linarith

/-- When `IsSymmPSD M` and `LinearMap.ker M = ⊥`, `quadLoss M q c` is strictly convex on `E`. -/
theorem strictConvexOn_quadLoss_of_ker_eq_bot {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    (hker : LinearMap.ker M = ⊥) (q : E) (c : ℝ) :
    StrictConvexOn ℝ univ (quadLoss M q c) := by
  refine ⟨convex_univ, fun x _ y _ hxy a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul]
  have hdiff := quadLoss_combo_sub_eq M q c x y hab
  have hMz_ne : M (x - y) ≠ 0 := fun h0 ↦
    hxy (sub_eq_zero.1 (by simpa [hker] using LinearMap.mem_ker.2 h0))
  have hpos_in : 0 < ⟪x - y, M (x - y)⟫_ℝ :=
    lt_of_le_of_ne (hM.inner_nonneg (x - y))
      (Ne.symm ((inner_eq_zero_iff_apply_eq_zero_of_isSymmPSD hM (x - y)).not.2 hMz_ne))
  have hpos : 0 < (1 / 2 : ℝ) * a * b * ⟪x - y, M (x - y)⟫_ℝ := by positivity
  linarith
end InnerProductQuadLoss
end QuadLossGeneral

section QuadLossFiniteDimensional
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Gradient derivative formula `HasGradientAt (quadLoss M q c) (gradQuadLoss M q x) x` for
symmetric positive semidefinite `M` on a finite-dimensional real inner product space. -/
theorem hasGradientAt_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) (x : E) :
    HasGradientAt (quadLoss M q c) (gradQuadLoss M q x) x := by
  rw [hasGradientAt_iff_hasFDerivAt, hasFDerivAt_iff_isLittleO_nhds_zero]
  let L : E →L[ℝ] E := M.toContinuousLinearMap
  have hrem (v : E) : quadLoss M q c (x + v) - quadLoss M q c x -
      (InnerProductSpace.toDual ℝ E (gradQuadLoss M q x)) v = (1 / 2 : ℝ) * ⟪v, L v⟫_ℝ := by
    rw [quadLoss_add hM q c x v, InnerProductSpace.toDual_apply_apply]
    simp only [L, LinearMap.coe_toContinuousLinearMap']; ring
  simp_rw [hrem]
  refine Asymptotics.isLittleO_iff.2 fun ε hε ↦ ?_
  by_cases hL0 : ‖L‖ = 0
  · refine Eventually.of_forall fun v ↦ ?_
    have hLv : L v = 0 := norm_eq_zero.1 (le_antisymm
      ((L.le_opNorm v).trans_eq (by rw [hL0, zero_mul])) (norm_nonneg _))
    rw [hLv, inner_zero_right, mul_zero, norm_zero]; positivity
  · have hL_pos : 0 < ‖L‖ := lt_of_le_of_ne (norm_nonneg L) (Ne.symm hL0)
    filter_upwards [Metric.ball_mem_nhds (0 : E) (show 0 < 2 * ε / ‖L‖ by positivity)] with v hv
    have hv_lt : ‖v‖ < 2 * ε / ‖L‖ := by simpa [dist_zero_right] using Metric.mem_ball.1 hv
    have hcoeff : (1 / 2 : ℝ) * ‖L‖ * ‖v‖ ≤ ε := by
      have := (lt_div_iff₀ hL_pos).1 hv_lt; linarith
    calc ‖(1 / 2 : ℝ) * ⟪v, L v⟫_ℝ‖
        = (1 / 2 : ℝ) * |⟪v, L v⟫_ℝ| := by
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 1 / 2)]
      _ ≤ (1 / 2 : ℝ) * (‖v‖ * ‖L v‖) :=
          mul_le_mul_of_nonneg_left (abs_real_inner_le_norm v (L v)) (by positivity)
      _ ≤ (1 / 2 : ℝ) * (‖v‖ * (‖L‖ * ‖v‖)) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left (L.le_opNorm v) (norm_nonneg v)) (by positivity)
      _ = ((1 / 2 : ℝ) * ‖L‖ * ‖v‖) * ‖v‖ := by ring
      _ ≤ ε * ‖v‖ := mul_le_mul_of_nonneg_right hcoeff (norm_nonneg v)

/-- `quadLoss M q c` is differentiable everywhere for symmetric positive semidefinite `M`. -/
theorem differentiable_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) :
    Differentiable ℝ (quadLoss M q c) :=
  fun x ↦ (hasGradientAt_quadLoss hM q c x).differentiableAt

/-- `quadLoss M q c` is continuous for symmetric positive semidefinite `M`. -/
theorem continuous_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) :
    Continuous (quadLoss M q c) := (differentiable_quadLoss hM q c).continuous
/-- Pointwise gradient identity `∇ (quadLoss M q c) x = gradQuadLoss M q x`. -/
@[simp] theorem gradient_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) (c : ℝ) (x : E) :
    ∇ (quadLoss M q c) x = gradQuadLoss M q x := (hasGradientAt_quadLoss hM q c x).gradient
/-- Action of `(M†)^{1/2}` on the quadratic-loss gradient:
`(M†)^{1/2} (M x - q) = M^{1/2} x - (M†)^{1/2} q`. -/
theorem psdPinverseSqrt_gradQuadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q x : E) :
    psdPinverseSqrt M (gradQuadLoss M q x) = psdSqrt M x - psdPinverseSqrt M q := by
  rw [gradQuadLoss_apply, map_sub, psdPinverseSqrt_self_apply hM]
/-- Reconstruction of `gradQuadLoss M q x` from its `(M†)^{1/2}`-image when `q ∈ range M`. -/
theorem psdSqrt_psdPinverseSqrt_gradQuadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) (x : E) :
    psdSqrt M (psdPinverseSqrt M (gradQuadLoss M q x)) = gradQuadLoss M q x :=
  psdSqrt_psdPinverseSqrt_eq_of_mem_range hM (gradQuadLoss_mem_range hq x)

/-- Completion-of-the-square identity for the convex quadratic loss: when `IsSymmPSD M` and
`q ∈ LinearMap.range M`, `‖M^{1/2} y - (M†)^{1/2} q‖² = 2 ℓ(y) - 2 c + ⟪q, M† q⟫_ℝ`. -/
theorem norm_psdSqrt_sub_psdPinverseSqrt_sq {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) (y : E) :
    ‖psdSqrt M y - psdPinverseSqrt M q‖ ^ 2 =
      2 * quadLoss M q c y - 2 * c + ⟪q, psdPinverse M q⟫_ℝ := by
  rw [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right, inner_sub_right]
  have h1 : ⟪psdSqrt M y, psdSqrt M y⟫_ℝ = ⟪y, M y⟫_ℝ := by
    rw [(isSymmPSD_psdSqrt hM).isSymmetric, psdSqrt_psdSqrt_apply hM]
  have h2 : ⟪psdSqrt M y, psdPinverseSqrt M q⟫_ℝ = ⟪q, y⟫_ℝ := by
    rw [(isSymmPSD_psdSqrt hM).isSymmetric, psdSqrt_psdPinverseSqrt_eq_of_mem_range hM hq,
      real_inner_comm]
  have h3 : ⟪psdPinverseSqrt M q, psdSqrt M y⟫_ℝ = ⟪q, y⟫_ℝ := by rw [real_inner_comm, h2]
  have h4 : ⟪psdPinverseSqrt M q, psdPinverseSqrt M q⟫_ℝ = ⟪q, psdPinverse M q⟫_ℝ := by
    rw [(isSymmPSD_psdPinverseSqrt hM).isSymmetric, psdPinverseSqrt_psdPinverseSqrt_apply hM]
  rw [h1, h2, h3, h4, quadLoss_apply]; ring

/-- Representation of `quadLoss M q c y` in terms of `‖(M†)^{1/2} ∇ℓ(y)‖²` when `q ∈ range M`. -/
theorem quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) (y : E) :
    quadLoss M q c y =
      (1 / 2 : ℝ) * ‖psdPinverseSqrt M (gradQuadLoss M q y)‖ ^ 2 + c -
        (1 / 2 : ℝ) * ⟪q, psdPinverse M q⟫_ℝ := by
  have hsq := norm_psdSqrt_sub_psdPinverseSqrt_sq hM hq c y
  rw [← psdPinverseSqrt_gradQuadLoss hM q y] at hsq; linarith
/-- Global minimum attainment of `quadLoss M q c` at `psdPinverse M q` when `q ∈ range M`. -/
theorem quadLoss_psdPinverse_le {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) (y : E) :
    quadLoss M q c (psdPinverse M q) ≤ quadLoss M q c y := by
  rw [quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hM hq c (psdPinverse M q),
    quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hM hq c y,
    gradQuadLoss_apply, self_psdPinverse_eq_of_mem_range hM hq, sub_self, map_zero, norm_zero]
  have hnn : 0 ≤ (1 / 2 : ℝ) * ‖psdPinverseSqrt M (gradQuadLoss M q y)‖ ^ 2 := by positivity
  linarith
/-- When `IsSymmPSD M` and `q ∈ LinearMap.range M`, `quadLoss M q c` is bounded below on `E`. -/
theorem bddBelow_quadLoss {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) :
    BddBelow (range (quadLoss M q c)) := by
  refine ⟨quadLoss M q c (psdPinverse M q), ?_⟩
  rintro _ ⟨y, rfl⟩; exact quadLoss_psdPinverse_le hM hq c y
end QuadLossFiniteDimensional

/-! ### Smooth and generalized non-smooth mirror flows and rescaling -/

section MirrorFlowDefs
section SmoothMirrorFlow
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

/-- Smooth mirror-flow relation between a dual trajectory `w : ℝ → E` and a primal trajectory
`x : ℝ → E`: for all `t ≥ 0`, `w` is differentiable at `t`, `w'(t) = -∇ℓ(x(t))`, `x(t) ∈ dom h`,
and `h.toReal` has gradient `w(t)` at `x(t)`. -/
def IsSmoothMirrorFlowWithPrimal (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w x : ℝ → E) : Prop :=
  ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ w t ∧ deriv w t = -gradQuadLoss M q (x t) ∧
    x t ∈ effDom h ∧ HasGradientAt (fun y ↦ (h y).toReal) (w t) (x t)
/-- Definitional unfolding of `IsSmoothMirrorFlowWithPrimal`. -/
theorem isSmoothMirrorFlowWithPrimal_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w x : ℝ → E) :
    IsSmoothMirrorFlowWithPrimal h M q w x ↔
      ∀ t ≥ (0 : ℝ), DifferentiableAt ℝ w t ∧ deriv w t = -gradQuadLoss M q (x t) ∧
        x t ∈ effDom h ∧ HasGradientAt (fun y ↦ (h y).toReal) (w t) (x t) := (Iff.rfl)

/-- Smooth mirror flow for a dual trajectory `w : ℝ → E`, asserting existence of an associated
smooth primal trajectory `x : ℝ → E`. -/
def IsSmoothMirrorFlow (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) : Prop :=
  ∃ x : ℝ → E, IsSmoothMirrorFlowWithPrimal h M q w x
/-- Definitional unfolding of `IsSmoothMirrorFlow`. -/
theorem isSmoothMirrorFlow_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) :
    IsSmoothMirrorFlow h M q w ↔ ∃ x : ℝ → E, IsSmoothMirrorFlowWithPrimal h M q w x := (Iff.rfl)

end SmoothMirrorFlow

section GeneralizedMirrorFlow

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Generalized non-smooth mirror-flow relation with explicit primal variable `x : ℝ → E`: for
Lebesgue-almost every `t ≥ 0`, `w` is differentiable at `t`, `w'(t) = -∇ℓ(x(t))`, and
`w(t) ∈ ∂h(x(t))`. -/
def IsMirrorFlowWithPrimal (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w x : ℝ → E) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
    DifferentiableAt ℝ w t ∧ deriv w t = -gradQuadLoss M q (x t) ∧ w t ∈ subdiff h (x t)
/-- Definitional unfolding of `IsMirrorFlowWithPrimal`. -/
theorem isMirrorFlowWithPrimal_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w x : ℝ → E) :
    IsMirrorFlowWithPrimal h M q w x ↔
      ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ w t ∧ deriv w t = -gradQuadLoss M q (x t) ∧
          w t ∈ subdiff h (x t) := (Iff.rfl)

/-- Generalized non-smooth mirror flow for a dual trajectory `w : ℝ → E`, asserting existence of
an associated primal trajectory `x : ℝ → E` satisfying `IsMirrorFlowWithPrimal h M q w x`. -/
def IsMirrorFlow (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) : Prop :=
  ∃ x : ℝ → E, IsMirrorFlowWithPrimal h M q w x
/-- Definitional unfolding of `IsMirrorFlow`. -/
theorem isMirrorFlow_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) :
    IsMirrorFlow h M q w ↔ ∃ x : ℝ → E, IsMirrorFlowWithPrimal h M q w x := (Iff.rfl)

/-- Since `{0}` has Lebesgue measure zero, `IsMirrorFlowWithPrimal` on `[0, ∞)` is equivalent to
the same almost-everywhere differential-inclusion condition on `(0, ∞)`. -/
theorem isMirrorFlowWithPrimal_iff_ae_Ioi {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E} {w x : ℝ → E} :
    IsMirrorFlowWithPrimal h M q w x ↔
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        DifferentiableAt ℝ w t ∧ deriv w t = -gradQuadLoss M q (x t) ∧
          w t ∈ subdiff h (x t) := by
  rw [isMirrorFlowWithPrimal_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Congruence of `IsMirrorFlowWithPrimal` under equality of dual and primal trajectories on
`(0, ∞)`. -/
theorem IsMirrorFlowWithPrimal.congr_Ioi {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    {w₁ w₂ x₁ x₂ : ℝ → E} (hflow : IsMirrorFlowWithPrimal h M q w₁ x₁)
    (hw : EqOn w₁ w₂ (Ioi 0)) (hx : EqOn x₁ x₂ (Ioi 0)) :
    IsMirrorFlowWithPrimal h M q w₂ x₂ := by
  rw [isMirrorFlowWithPrimal_iff_ae_Ioi, ae_restrict_iff' measurableSet_Ioi] at hflow ⊢
  filter_upwards [hflow] with t ht ht_pos
  have hev : w₁ =ᶠ[𝓝 t] w₂ := Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht_pos) hw
  obtain ⟨hdw, hderiv, hsub⟩ := ht ht_pos
  refine ⟨(hev.hasDerivAt_iff.1 hdw.hasDerivAt).differentiableAt, ?_, ?_⟩
  · rwa [← hev.deriv_eq, ← hx ht_pos]
  · rwa [← hw ht_pos, ← hx ht_pos]

/-- Congruence of `IsMirrorFlowWithPrimal` under equality of dual and primal trajectories on
`[0, ∞)`. -/
theorem IsMirrorFlowWithPrimal.congr_Ici {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    {w₁ w₂ x₁ x₂ : ℝ → E} (hflow : IsMirrorFlowWithPrimal h M q w₁ x₁)
    (hw : EqOn w₁ w₂ (Ici 0)) (hx : EqOn x₁ x₂ (Ici 0)) :
    IsMirrorFlowWithPrimal h M q w₂ x₂ :=
  hflow.congr_Ioi (hw.mono Ioi_subset_Ici_self) (hx.mono Ioi_subset_Ici_self)

/-- Congruence of `IsMirrorFlow` under equality of dual trajectories on `(0, ∞)`. -/
theorem IsMirrorFlow.congr_Ioi {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E} {w₁ w₂ : ℝ → E}
    (hflow : IsMirrorFlow h M q w₁) (hw : EqOn w₁ w₂ (Ioi 0)) :
    IsMirrorFlow h M q w₂ := by
  obtain ⟨x, hx⟩ := hflow; exact ⟨x, hx.congr_Ioi hw (eqOn_refl x (Ioi 0))⟩

/-- Congruence of `IsMirrorFlow` under equality of dual trajectories on `[0, ∞)`. -/
theorem IsMirrorFlow.congr_Ici {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E} {w₁ w₂ : ℝ → E}
    (hflow : IsMirrorFlow h M q w₁) (hw : EqOn w₁ w₂ (Ici 0)) :
    IsMirrorFlow h M q w₂ :=
  hflow.congr_Ioi (hw.mono Ioi_subset_Ici_self)

/-- Every smooth mirror-flow pair `(w, x)` for a convex extended-real potential `h` avoiding `⊥`
satisfies the generalized non-smooth mirror-flow condition `IsMirrorFlowWithPrimal h M q w x`. -/
theorem IsSmoothMirrorFlowWithPrimal.isMirrorFlowWithPrimal [CompleteSpace E] {h : E → EReal}
    (hh_conv : Convex ℝ {p : E × ℝ | h p.1 ≤ p.2}) (hh_bot : ∀ y, h y ≠ ⊥)
    {M : E →ₗ[ℝ] E} {q : E} {w x : ℝ → E}
    (hflow : IsSmoothMirrorFlowWithPrimal h M q w x) :
    IsMirrorFlowWithPrimal h M q w x := by
  rw [isMirrorFlowWithPrimal_def, ae_restrict_iff' measurableSet_Ici]
  refine Eventually.of_forall fun t ht ↦ ?_
  obtain ⟨hdw, hderiv, hx_dom, hgrad⟩ := hflow t ht
  refine ⟨hdw, hderiv, ?_⟩
  rw [subdiff_def, ← hgrad.gradient]
  exact TauCeti.gradient_toReal_mem_subdifferential hh_conv hh_bot
    (mem_effDom_iff.1 hx_dom) hgrad.differentiableAt

/-- Smooth mirror flows for `h ∈ Γ₀(E)` are generalized non-smooth mirror flows. -/
theorem IsSmoothMirrorFlow.isMirrorFlow [CompleteSpace E] {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} {q : E} {w : ℝ → E} (hflow : IsSmoothMirrorFlow h M q w) :
    IsMirrorFlow h M q w := by
  obtain ⟨x, hx⟩ := hflow
  exact ⟨x, hx.isMirrorFlowWithPrimal hh.convex_epigraph hh.ne_bot⟩

/-- **Time-and-potential rescaling of mirror flows.** If `(w, x)` solves the mirror flow with
potential `h` and `0 < μ`, then `(s ↦ μ⁻¹ • w (μ * s), s ↦ x (μ * s))` solves the mirror flow
with rescaled potential `y ↦ μ⁻¹ * h y` and the same quadratic loss `(M, q)`. -/
theorem IsMirrorFlowWithPrimal.rescale {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E} {w x : ℝ → E}
    (hflow : IsMirrorFlowWithPrimal h M q w x) {μ : ℝ} (hμ : 0 < μ) :
    IsMirrorFlowWithPrimal (fun y ↦ ((μ⁻¹ : ℝ) : EReal) * h y) M q
      (fun s ↦ μ⁻¹ • w (μ * s)) (fun s ↦ x (μ * s)) := by
  rw [isMirrorFlowWithPrimal_def, ae_restrict_iff' measurableSet_Ici] at hflow ⊢
  have hscaled := (Measure.quasiMeasurePreserving_smul volume hμ.ne').ae hflow
  filter_upwards [hscaled] with s hs (hs_nonneg : 0 ≤ s)
  obtain ⟨hdw, hderiv, hsub⟩ := hs (mul_nonneg hμ.le hs_nonneg)
  have hmul_d := ((hasDerivAt_id s).const_mul μ).congr_deriv (mul_one μ)
  have hw_comp : HasDerivAt (fun r : ℝ ↦ μ⁻¹ • w (μ * r)) (μ⁻¹ • (μ • deriv w (μ * s))) s :=
    (hdw.hasDerivAt.scomp s hmul_d).const_smul μ⁻¹
  rw [inv_smul_smul₀ hμ.ne'] at hw_comp
  refine ⟨hw_comp.differentiableAt, hw_comp.deriv.trans hderiv, ?_⟩
  rw [subdiff_coe_mul (inv_pos.2 hμ)]
  exact Set.smul_mem_smul_set hsub

/-- Existential dual-trajectory form of `IsMirrorFlowWithPrimal.rescale`. -/
theorem IsMirrorFlow.rescale {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E} {w : ℝ → E}
    (hflow : IsMirrorFlow h M q w) {μ : ℝ} (hμ : 0 < μ) :
    IsMirrorFlow (fun y ↦ ((μ⁻¹ : ℝ) : EReal) * h y) M q (fun s ↦ μ⁻¹ • w (μ * s)) := by
  obtain ⟨x, hx⟩ := hflow; exact ⟨fun s ↦ x (μ * s), hx.rescale hμ⟩

end GeneralizedMirrorFlow

end MirrorFlowDefs

/-! ### Dual subgradient-flow equivalences, automatic range confinement, and counterexample -/

section EquivalencesAndCounterexample

section DualFlowEquivalences

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Preconditioned dual differential-inclusion formulation of a mirror flow: for Lebesgue-almost
every `t ≥ 0`, `w` is differentiable at `t` and `0 ∈ w'(t) + M ∂Φ(w(t))` where
`Φ(v) = h^*(v) - ⟪M† q, v⟫_ℝ`. -/
def IsPreconditionedDualFlow (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) : Prop :=
  ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
    DifferentiableAt ℝ w t ∧
      (0 : E) ∈ (fun z ↦ deriv w t + M z) ''
        subdiff (fun v ↦ fenchelConj h v - (⟪psdPinverse M q, v⟫_ℝ : EReal)) (w t)
/-- Definitional unfolding of `IsPreconditionedDualFlow`. -/
theorem isPreconditionedDualFlow_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) :
    IsPreconditionedDualFlow h M q w ↔
      ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
        DifferentiableAt ℝ w t ∧
          (0 : E) ∈ (fun z ↦ deriv w t + M z) ''
            subdiff (fun v ↦ fenchelConj h v - (⟪psdPinverse M q, v⟫_ℝ : EReal)) (w t) :=
  (Iff.rfl)

/-- Equivalent `(0, ∞)` almost-everywhere characterization of `IsPreconditionedDualFlow`. -/
theorem isPreconditionedDualFlow_iff_ae_Ioi {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    {w : ℝ → E} :
    IsPreconditionedDualFlow h M q w ↔
      ∀ᵐ t ∂(volume.restrict (Ioi (0 : ℝ))),
        DifferentiableAt ℝ w t ∧
          (0 : E) ∈ (fun z ↦ deriv w t + M z) ''
            subdiff (fun v ↦ fenchelConj h v - (⟪psdPinverse M q, v⟫_ℝ : EReal)) (w t) := by
  rw [isPreconditionedDualFlow_def, Measure.restrict_congr_set Ioi_ae_eq_Ici.symm]

/-- Congruence of `IsPreconditionedDualFlow` under equality of trajectories on `[0, ∞)`. -/
theorem IsPreconditionedDualFlow.congr_Ici {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    {w₁ w₂ : ℝ → E} (hflow : IsPreconditionedDualFlow h M q w₁) (hw : EqOn w₁ w₂ (Ici 0)) :
    IsPreconditionedDualFlow h M q w₂ := by
  rw [isPreconditionedDualFlow_iff_ae_Ioi, ae_restrict_iff' measurableSet_Ioi] at hflow ⊢
  filter_upwards [hflow] with t ht ht_pos
  have hev : w₁ =ᶠ[𝓝 t] w₂ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht_pos) (hw.mono Ioi_subset_Ici_self)
  obtain ⟨hdw, hmem⟩ := ht ht_pos
  refine ⟨(hev.hasDerivAt_iff.1 hdw.hasDerivAt).differentiableAt, ?_⟩
  rwa [← hev.deriv_eq, ← hw ht_pos.le]

/-- Reduced dual subgradient-flow formulation of a mirror flow: `u(t) = (M†)^{1/2}(w(t) - w(0))`
solves the subgradient flow of `φ(u) = h^*(w(0) + M^{1/2} u) - ⟪(M†)^{1/2} q, u⟫_ℝ`. -/
def IsReducedSubgradientDualFlow (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) : Prop :=
  IsSubgradientFlow (mirrorReducedPotential h M q (w 0))
    (fun t ↦ psdPinverseSqrt M (w t - w 0))
/-- Definitional unfolding of `IsReducedSubgradientDualFlow`. -/
theorem isReducedSubgradientDualFlow_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q : E) (w : ℝ → E) :
    IsReducedSubgradientDualFlow h M q w ↔
      IsSubgradientFlow (mirrorReducedPotential h M q (w 0))
        (fun t ↦ psdPinverseSqrt M (w t - w 0)) := (Iff.rfl)

/-- Congruence of `IsReducedSubgradientDualFlow` under equality of trajectories on `[0, ∞)`. -/
theorem IsReducedSubgradientDualFlow.congr_Ici {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    {w₁ w₂ : ℝ → E} (hflow : IsReducedSubgradientDualFlow h M q w₁) (hw : EqOn w₁ w₂ (Ici 0)) :
    IsReducedSubgradientDualFlow h M q w₂ := by
  rw [isReducedSubgradientDualFlow_def] at hflow ⊢
  have hw0 : w₁ 0 = w₂ 0 := hw (le_rfl : (0 : ℝ) ∈ Ici 0)
  rw [← hw0]
  exact hflow.congr_Ici fun t ht ↦ by simp [hw ht, hw0]

private lemma subdiff_fenchelConj_sub_inner_psdPinverse (h : E → EReal) (M : E →ₗ[ℝ] E)
    (q v₀ : E) :
    subdiff (fun v : E ↦ fenchelConj h v - (⟪psdPinverse M q, v⟫_ℝ : EReal)) v₀ =
      (fun y : E ↦ y - psdPinverse M q) '' subdiff (fenchelConj h) v₀ := by
  have hrew : (fun v : E ↦ fenchelConj h v - (⟪psdPinverse M q, v⟫_ℝ : EReal)) =
      fun v : E ↦ fenchelConj h v + ((innerₗ E v (-psdPinverse M q) + 0 : ℝ) : EReal) := by
    ext v; simp [innerₗ_apply_apply, real_inner_comm, sub_eq_add_neg]
  ext z
  rw [hrew, subdiff_def, TauCeti.mem_subdifferential_add_affine_iff, ← subdiff_def]
  simp only [sub_neg_eq_add, mem_image]
  exact ⟨fun hz ↦ ⟨z + psdPinverse M q, hz, by abel⟩,
    fun ⟨y, hy, hyz⟩ ↦ (sub_eq_iff_eq_add.1 hyz) ▸ hy⟩

/-- **Unconditional equivalence between generalized mirror flows and preconditioned dual flows.**
For `h ∈ Γ₀(E)`, symmetric positive semidefinite `M`, and `q ∈ LinearMap.range M`, a curve
`w : ℝ → E` solves `IsMirrorFlow h M q w` if and only if it solves
`IsPreconditionedDualFlow h M q w` (with no initialization or range-confinement restriction). -/
theorem isMirrorFlow_iff_isPreconditionedDualFlow {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) (w : ℝ → E) :
    IsMirrorFlow h M q w ↔ IsPreconditionedDualFlow h M q w := by
  constructor
  · rintro ⟨x, hx⟩
    rw [isMirrorFlowWithPrimal_def] at hx
    rw [isPreconditionedDualFlow_def]
    filter_upwards [hx] with t ⟨hdw, hderiv, hsub⟩
    refine ⟨hdw, ?_⟩
    rw [subdiff_fenchelConj_sub_inner_psdPinverse, mem_image]
    refine ⟨x t - psdPinverse M q, ⟨x t,
      (hh.mem_subdiff_iff_mem_subdiff_fenchelConj).1 hsub, rfl⟩, ?_⟩
    rw [hderiv, gradQuadLoss_apply, map_sub, self_psdPinverse_eq_of_mem_range hM hq]
    abel
  · intro hb
    classical
    rw [isPreconditionedDualFlow_def] at hb
    let P (t : ℝ) (y : E) : Prop :=
      y ∈ subdiff (fenchelConj h) (w t) ∧ deriv w t = -gradQuadLoss M q y
    let x : ℝ → E := fun t ↦ if ht : ∃ y, P t y then Classical.choose ht else 0
    refine ⟨x, ?_⟩
    rw [isMirrorFlowWithPrimal_def]
    filter_upwards [hb] with t ⟨hdw, hmem⟩
    rw [subdiff_fenchelConj_sub_inner_psdPinverse] at hmem
    obtain ⟨_, ⟨y, hy_sub, rfl⟩, hzero⟩ := hmem
    dsimp only at hzero
    have hy_deriv : deriv w t = -gradQuadLoss M q y := by
      rw [map_sub, self_psdPinverse_eq_of_mem_range hM hq] at hzero
      rw [gradQuadLoss_apply]; exact eq_neg_of_add_eq_zero_left hzero
    have hex : ∃ y', P t y' := ⟨y, hy_sub, hy_deriv⟩
    have hx_spec : P t (x t) := by
      dsimp only [x]; rw [dite_eq_left hex]; exact Classical.choose_spec hex
    exact ⟨hdw, hx_spec.2, (hh.mem_subdiff_iff_mem_subdiff_fenchelConj).2 hx_spec.1⟩

private lemma mem_submodule_sub_of_lipschitz_of_ae_deriv_mem (V : Submodule ℝ E) {w : ℝ → E}
    {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hderiv : ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), DifferentiableAt ℝ w t ∧ deriv w t ∈ V) :
    ∀ t ≥ (0 : ℝ), w t - w 0 ∈ V := by
  intro T hT
  rcases hT.eq_or_lt with rfl | hT_pos
  · simp
  have _ : V.HasOrthogonalProjection := Submodule.HasOrthogonalProjection.ofCompleteSpace V
  rw [← V.orthogonal_orthogonal]
  refine (Submodule.mem_orthogonal Vᗮ (w T - w 0)).2 fun z hz ↦ ?_
  set g : ℝ → ℝ := fun t ↦ ⟪z, w t⟫_ℝ
  have hg_lip : LipschitzOnWith (‖z‖₊ * K) g (uIcc 0 T) := by
    rw [uIcc_of_le hT_pos.le]
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    rw [Real.dist_eq, show g s - g t = ⟪z, w s - w t⟫_ℝ by simp [g, inner_sub_right]]
    calc |⟪z, w s - w t⟫_ℝ|
        ≤ ‖z‖ * ‖w s - w t‖ := abs_real_inner_le_norm z (w s - w t)
      _ = ‖z‖ * dist (w s) (w t) := by rw [dist_eq_norm]
      _ ≤ ‖z‖ * ((K : ℝ) * dist s t) :=
          mul_le_mul_of_nonneg_left
            (hLip.dist_le_mul s (Icc_subset_Ici_self hs) t (Icc_subset_Ici_self ht))
            (norm_nonneg z)
      _ = ((‖z‖₊ * K : ℝ≥0) : ℝ) * dist s t := by rw [NNReal.coe_mul, coe_nnNorm, mul_assoc]
  have hg_ac : AbsolutelyContinuousOnInterval g 0 T := hg_lip.absolutelyContinuousOnInterval
  have hae_Ioc : ∀ᵐ t ∂volume, t ∈ uIoc 0 T → deriv g t = 0 := by
    rw [uIoc_of_le hT_pos.le, ← ae_restrict_iff' measurableSet_Ioc]
    filter_upwards [ae_restrict_of_ae_restrict_of_subset
      (Ioc_subset_Icc_self.trans Icc_subset_Ici_self) hderiv] with t ⟨hdw, hmemV⟩
    have hgd : HasDerivAt g ⟪z, deriv w t⟫_ℝ t :=
      ((hasDerivAt_const t z).inner ℝ hdw.hasDerivAt).congr_deriv (by simp)
    rw [hgd.deriv, real_inner_comm]
    exact (Submodule.mem_orthogonal V z).1 hz (deriv w t) hmemV
  have hint0 : ∫ t in (0 : ℝ)..T, deriv g t = 0 := by
    rw [intervalIntegral.integral_congr_ae hae_Ioc, intervalIntegral.integral_zero]
  have hsub := hg_ac.integral_deriv_eq_sub
  rw [hint0] at hsub
  simpa only [g, inner_sub_right] using hsub.symm

/-- **Automatic `range M` confinement for Lipschitz mirror flows.** If `q ∈ LinearMap.range M` and
`w : ℝ → E` is Lipschitz on `[0, ∞)` and solves `IsMirrorFlow h M q w`, then
`w t - w 0 ∈ LinearMap.range M` for every `t ≥ 0`. -/
theorem mem_range_sub_of_lipschitz_of_isMirrorFlow {h : E → EReal} {M : E →ₗ[ℝ] E} {q : E}
    (hq : q ∈ LinearMap.range M) {w : ℝ → E} {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hflow : IsMirrorFlow h M q w) :
    ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M := by
  obtain ⟨x, hx⟩ := hflow
  rw [isMirrorFlowWithPrimal_def] at hx
  refine mem_submodule_sub_of_lipschitz_of_ae_deriv_mem (LinearMap.range M) hLip ?_
  filter_upwards [hx] with t ⟨hdw, hderiv, _⟩
  exact ⟨hdw, hderiv ▸ (LinearMap.range M).neg_mem (gradQuadLoss_mem_range hq (x t))⟩

/-- Automatic `range M` confinement for Lipschitz solutions of `IsPreconditionedDualFlow`. -/
theorem mem_range_sub_of_lipschitz_of_isPreconditionedDualFlow {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w : ℝ → E}
    {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hflow : IsPreconditionedDualFlow h M q w) :
    ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M :=
  mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip
    ((isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w).2 hflow)

/-- Equivalence between `IsPreconditionedDualFlow` and `IsReducedSubgradientDualFlow` under
`w 0 ∈ ri(dom h^*) + range M` and trajectory range confinement `∀ t ≥ 0, w t - w 0 ∈ range M`. -/
theorem isPreconditionedDualFlow_iff_isReducedSubgradientDualFlow_of_mem_range
    {h : E → EReal} (hh : IsGammaZero h) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {q : E} (hq : q ∈ LinearMap.range M) {w : ℝ → E}
    (hw0 : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))
    (hrange : ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M) :
    IsPreconditionedDualFlow h M q w ↔ IsReducedSubgradientDualFlow h M q w := by
  let u : ℝ → E := fun t ↦ psdPinverseSqrt M (w t - w 0)
  let L₁ : E →L[ℝ] E := (psdPinverseSqrt M).toContinuousLinearMap
  let L₂ : E →L[ℝ] E := (psdSqrt M).toContinuousLinearMap
  have hrec : ∀ {t : ℝ}, 0 ≤ t → w 0 + psdSqrt M (u t) = w t := fun {t} ht ↦ by
    dsimp only [u]; rw [psdSqrt_psdPinverseSqrt_eq_of_mem_range hM (hrange t ht), add_sub_cancel]
  rw [isPreconditionedDualFlow_iff_ae_Ioi, isReducedSubgradientDualFlow_def, isSubgradientFlow_def]
  rw [ae_restrict_iff' measurableSet_Ioi, ae_restrict_iff' measurableSet_Ioi]
  constructor
  · intro hb
    filter_upwards [hb] with t ht ht_pos
    obtain ⟨hdw, hmem⟩ := ht ht_pos
    have hdu : HasDerivAt u (psdPinverseSqrt M (deriv w t)) t := by
      simpa only [u, Function.comp_def, L₁, LinearMap.coe_toContinuousLinearMap'] using
        L₁.hasFDerivAt.comp_hasDerivAt t (hdw.hasDerivAt.sub_const (w 0))
    refine ⟨hdu.differentiableAt, ?_⟩
    rw [← subdiff_def, subdiff_mirrorReducedPotential hh hM q hw0 (u t), hrec ht_pos.le, hdu.deriv]
    rw [subdiff_fenchelConj_sub_inner_psdPinverse] at hmem
    obtain ⟨_, ⟨y, hy_sub, rfl⟩, hzero⟩ := hmem
    dsimp only at hzero
    have hdw_eq : deriv w t = -(M y - q) := by
      rw [map_sub, self_psdPinverse_eq_of_mem_range hM hq] at hzero
      exact eq_neg_of_add_eq_zero_left hzero
    refine ⟨y, hy_sub, ?_⟩
    rw [hdw_eq, map_neg, neg_neg, map_sub, psdPinverseSqrt_self_apply hM]
  · intro hc
    filter_upwards [hc] with t ht ht_pos
    obtain ⟨hdu, hsub⟩ := ht ht_pos
    have hev_w : (fun s ↦ w 0 + psdSqrt M (u s)) =ᶠ[𝓝 t] w := by
      filter_upwards [isOpen_Ioi.mem_nhds ht_pos] with s hs
      exact hrec (mem_Ioi.1 hs).le
    have hdw : HasDerivAt w (psdSqrt M (deriv u t)) t := by
      refine hev_w.hasDerivAt_iff.1 ?_
      simpa only [u, Function.comp_def, L₂, LinearMap.coe_toContinuousLinearMap'] using
        (L₂.hasFDerivAt.comp_hasDerivAt t hdu.hasDerivAt).const_add (w 0)
    refine ⟨hdw.differentiableAt, ?_⟩
    rw [← subdiff_def, subdiff_mirrorReducedPotential hh hM q hw0 (u t), hrec ht_pos.le] at hsub
    obtain ⟨y, hy_sub, hy_eq⟩ := hsub
    have hdu_eq : deriv u t = -(psdSqrt M y - psdPinverseSqrt M q) :=
      neg_eq_iff_eq_neg.1 hy_eq.symm
    rw [subdiff_fenchelConj_sub_inner_psdPinverse]
    refine ⟨y - psdPinverse M q, ⟨y, hy_sub, rfl⟩, ?_⟩
    dsimp only
    rw [hdw.deriv, hdu_eq, map_neg, map_sub, psdSqrt_psdSqrt_apply hM,
      psdSqrt_psdPinverseSqrt_eq_of_mem_range hM hq, map_sub,
      self_psdPinverse_eq_of_mem_range hM hq]
    abel

/-- **Equivalences between mirror flows and dual subgradient flows under range confinement.**
When `h ∈ Γ₀(E)`, `IsSymmPSD M`, `q ∈ range M`, `w 0 ∈ ri(dom h^*) + range M`, and
`∀ t ≥ 0, w t - w 0 ∈ range M`, all three formulations (`IsMirrorFlow`, `IsPreconditionedDualFlow`,
and `IsReducedSubgradientDualFlow`) are mutually equivalent. -/
theorem equivalences_mirrorFlow_of_mem_range {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w : ℝ → E}
    (hw0 : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))
    (hrange : ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M) :
    (IsMirrorFlow h M q w ↔ IsPreconditionedDualFlow h M q w) ∧
      (IsPreconditionedDualFlow h M q w ↔ IsReducedSubgradientDualFlow h M q w) :=
  ⟨isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w,
    isPreconditionedDualFlow_iff_isReducedSubgradientDualFlow_of_mem_range hh hM hq hw0 hrange⟩

/-- **Equivalences for Lipschitz trajectories.** For any curve `w : ℝ → E` that is Lipschitz on
`[0, ∞)` with `w 0 ∈ ri(dom h^*) + range M`, `IsMirrorFlow h M q w` is equivalent to
`IsPreconditionedDualFlow h M q w` and to the conjunction
`IsReducedSubgradientDualFlow h M q w ∧ ∀ t ≥ 0, w t - w 0 ∈ range M`. -/
theorem equivalences_mirrorFlow_lipschitz {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w : ℝ → E}
    {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hw0 : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) :
    (IsMirrorFlow h M q w ↔ IsPreconditionedDualFlow h M q w) ∧
      (IsMirrorFlow h M q w ↔
        (IsReducedSubgradientDualFlow h M q w ∧
          ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M)) := by
  have hab := isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w
  refine ⟨hab, ⟨fun ha ↦ ?_, fun ⟨hc, hrange⟩ ↦ ?_⟩⟩
  · have hrange := mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip ha
    exact ⟨(isPreconditionedDualFlow_iff_isReducedSubgradientDualFlow_of_mem_range
      hh hM hq hw0 hrange).1 (hab.1 ha), hrange⟩
  · exact hab.2 ((isPreconditionedDualFlow_iff_isReducedSubgradientDualFlow_of_mem_range
      hh hM hq hw0 hrange).2 hc)

private lemma range_eq_top_of_isSymmPSD_of_ker_eq_bot {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    (hker : LinearMap.ker M = ⊥) : LinearMap.range M = ⊤ := by
  calc LinearMap.range M
      = LinearMap.range M.adjoint := by rw [hM.adjoint_eq]
    _ = (LinearMap.ker M)ᗮ := M.orthogonal_ker.symm
    _ = (⊥ : Submodule ℝ E)ᗮ := by rw [hker]
    _ = ⊤ := Submodule.bot_orthogonal_eq_top

private lemma mem_intrinsicInterior_add_range_of_ker_eq_bot {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (hker : LinearMap.ker M = ⊥) (a : E) :
    a ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E) := by
  obtain ⟨v₀, hv₀⟩ := hh.fenchelConj.effDom_nonempty.intrinsicInterior hh.fenchelConj.convex_effDom
  rw [range_eq_top_of_isSymmPSD_of_ker_eq_bot hM hker]
  exact ⟨v₀, hv₀, a - v₀, Submodule.mem_top, add_sub_cancel v₀ a⟩

/-- **Unconditional equivalences when `LinearMap.ker M = ⊥`.** When `M` is symmetric positive
definite (`IsSymmPSD M` and `LinearMap.ker M = ⊥`), `LinearMap.range M = ⊤`, so all three
formulations (`IsMirrorFlow`, `IsPreconditionedDualFlow`, `IsReducedSubgradientDualFlow`) are
unconditionally equivalent for every `q : E` and every trajectory `w : ℝ → E`. -/
theorem equivalences_mirrorFlow_of_ker_eq_bot {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (hker : LinearMap.ker M = ⊥) (q : E) (w : ℝ → E) :
    (IsMirrorFlow h M q w ↔ IsPreconditionedDualFlow h M q w) ∧
      (IsPreconditionedDualFlow h M q w ↔ IsReducedSubgradientDualFlow h M q w) := by
  have htop := range_eq_top_of_isSymmPSD_of_ker_eq_bot hM hker
  have hq : q ∈ LinearMap.range M := htop ▸ Submodule.mem_top
  have hw0 := mem_intrinsicInterior_add_range_of_ker_eq_bot hh hM hker (w 0)
  have hrange : ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M :=
    fun _ _ ↦ htop ▸ Submodule.mem_top
  exact equivalences_mirrorFlow_of_mem_range hh hM hq hw0 hrange

end DualFlowEquivalences

section SingularCounterexample

private lemma half_norm_sq_fenchelConj {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (v : E) :
    fenchelConj (fun x : E ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) v =
      (((1 / 2 : ℝ) * ‖v‖ ^ 2 : ℝ) : EReal) := by
  rw [fenchelConj_apply]
  refine le_antisymm (iSup_le fun x ↦ ?_) ?_
  · rw [← EReal.coe_sub, EReal.coe_le_coe_iff]
    have hid : ⟪v, x⟫_ℝ - (1 / 2 : ℝ) * ‖x‖ ^ 2 =
        (1 / 2 : ℝ) * ‖v‖ ^ 2 - (1 / 2 : ℝ) * ‖x - v‖ ^ 2 := by
      simp only [← real_inner_self_eq_norm_sq, inner_sub_left, inner_sub_right]
      rw [real_inner_comm x v]; ring
    linarith [sq_nonneg ‖x - v‖]
  · refine le_trans ?_ (le_iSup
      (fun x : E ↦ (⟪v, x⟫_ℝ : EReal) - (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)) v)
    rw [← EReal.coe_sub, real_inner_self_eq_norm_sq, EReal.coe_le_coe_iff]; linarith

private lemma psd_projection_pinverse_and_sqrt {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] {P : E →ₗ[ℝ] E} (hP : IsSymmPSD P)
    (hidem : P ∘ₗ P = P) :
    psdSqrt P = P ∧ psdPinverse P = P ∧ psdPinverseSqrt P = P := by
  have hsqrt : psdSqrt P = P := by
    rw [psdSqrt_of_isSymmPSD hP]
    exact (hP.isPositive.sqrt_unique hP.isPositive hidem).symm
  have hmp : P.IsMoorePenroseInverse P := by
    refine ⟨?_, ?_, ?_, ?_⟩
    · rw [← LinearMap.comp_assoc, hidem, hidem]
    · rw [← LinearMap.comp_assoc, hidem, hidem]
    · rw [hidem]; exact hP.isSymmetric
    · rw [hidem]; exact hP.isSymmetric
  have hpinv : psdPinverse P = P := by
    rw [psdPinverse_def]
    exact ((LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse P).1 hmp).symm
  refine ⟨hsqrt, hpinv, ?_⟩
  rw [psdPinverseSqrt_def, hpinv, hsqrt]

/-- **Counterexample to unconditional reduced-flow equivalence when `ker M ≠ {0}`.**
On `ℝ² = EuclideanSpace ℝ (Fin 2)` with `M = diag(1, 0)`, `q = (1, 0)`, quadratic potential
`h(x) = (1/2) ‖x‖²` (`h ∈ Γ₀(ℝ²)` with closed effective domain `ℝ²`), and smooth globally
Lipschitz-on-`[0, ∞)` trajectory `w(t) = (1 - e^{-t}, t)`:
* all standing hypotheses hold (`M` is positive semidefinite, `q ∈ range M`, and
  `w(0) ∈ ri(dom h^*) + range M`);
* `w` satisfies the reduced dual subgradient-flow condition `IsReducedSubgradientDualFlow`;
* yet `w(t) - w(0) ∉ range M` for `t > 0`, and `w` satisfies neither `IsMirrorFlow` nor
  `IsPreconditionedDualFlow`. -/
theorem not_equivalences_mirrorFlow_subgradientFlow_unconditional :
    let M : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 0]
    let q : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
    let h : EuclideanSpace ℝ (Fin 2) → EReal :=
      fun x ↦ (((1 / 2 : ℝ) * ‖x‖ ^ 2 : ℝ) : EReal)
    let w : ℝ → EuclideanSpace ℝ (Fin 2) :=
      fun t ↦ WithLp.toLp 2 ![1 - Real.exp (-t), t]
    (IsGammaZero h ∧ IsClosed (effDom h)) ∧
      (M.PosSemidef ∧ q ∈ LinearMap.range M.toEuclideanLin) ∧
      w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
        (LinearMap.range M.toEuclideanLin : Set (EuclideanSpace ℝ (Fin 2))) ∧
      ((∃ K : ℝ≥0, LipschitzOnWith K w (Ici 0)) ∧ ContDiff ℝ ⊤ w) ∧
      IsReducedSubgradientDualFlow h M.toEuclideanLin q w ∧
      (¬ IsMirrorFlow h M.toEuclideanLin q w ∧
        ¬ IsPreconditionedDualFlow h M.toEuclideanLin q w) := by
  intro M q h w
  let E₂ := EuclideanSpace ℝ (Fin 2)
  let L : E₂ →ₗ[ℝ] E₂ := M.toEuclideanLin
  let e₀ : E₂ := WithLp.toLp 2 ![1, 0]
  let e₁ : E₂ := WithLp.toLp 2 ![0, 1]
  have hM_psd : M.PosSemidef :=
    Matrix.posSemidef_diagonal_iff.2 fun i ↦ by fin_cases i <;> norm_num
  have hL_psd : IsSymmPSD L := isSymmPSD_toEuclideanLin hM_psd
  have hL_apply : ∀ x : E₂, L x = (x.ofLp 0) • e₀ := fun x ↦ by
    ext i
    rw [show L x = M.toLpLin 2 2 x from rfl, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
      WithLp.ofLp_smul]
    fin_cases i <;> simp [M, e₀, Matrix.mulVec_diagonal]
  have hLq : L q = q := by rw [hL_apply]; simp [q, e₀]
  have hL_idem : L ∘ₗ L = L := LinearMap.ext fun x ↦ by
    rw [LinearMap.comp_apply, hL_apply x, map_smul, show L e₀ = e₀ from hLq]
  obtain ⟨hsqrtL, _, hpinvSqrtL⟩ := psd_projection_pinverse_and_sqrt hL_psd hL_idem
  have hq_range : q ∈ LinearMap.range L := ⟨q, hLq⟩
  let g : E₂ → ℝ := quadLoss (LinearMap.id : E₂ →ₗ[ℝ] E₂) 0 0
  have hid_psd : IsSymmPSD (LinearMap.id : E₂ →ₗ[ℝ] E₂) :=
    isSymmPSD_iff.2 ⟨fun _ _ ↦ rfl, fun x ↦ by simp⟩
  have hg_eq : ∀ x : E₂, g x = (1 / 2 : ℝ) * ‖x‖ ^ 2 := fun x ↦ by simp [g]
  have hh_eq : h = fun x : E₂ ↦ (g x : EReal) := by ext x; simp [h, hg_eq]
  have hg_conv : ConvexOn ℝ univ g := convexOn_quadLoss hid_psd 0 0
  have hg_cont : Continuous g := continuous_quadLoss hid_psd 0 0
  have hdom_h : effDom h = univ := by
    ext x; simp only [mem_effDom_iff, hh_eq, ne_eq, EReal.coe_ne_top, not_false_eq_true, mem_univ]
  have hh_gamma : IsGammaZero h := by
    refine isGammaZero_iff.2 ⟨TauCeti.isProper_iff.2 ⟨fun x ↦ EReal.coe_ne_bot _,
      ⟨0, EReal.coe_ne_top _⟩⟩, ?_, ?_⟩
    · rw [hh_eq]
      simpa only [mem_univ, ite_true] using TauCeti.convexOn_iff_convex_epigraph_ite.1 hg_conv
    · rw [hh_eq]
      exact (continuous_coe_real_ereal.comp hg_cont).lowerSemicontinuous
  have hconj_h : fenchelConj h = h := funext half_norm_sq_fenchelConj
  have hw0_ri : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range L : Set E₂) := by
    have huniv : intrinsicInterior ℝ (univ : Set E₂) = univ :=
      intrinsicInterior_submodule (⊤ : Submodule ℝ E₂)
    rw [hconj_h, hdom_h, huniv]
    exact ⟨w 0, mem_univ _, 0, (LinearMap.range L).zero_mem, add_zero _⟩
  have hw_decomp : w = fun t : ℝ ↦ (1 - Real.exp (-t)) • e₀ + t • e₁ := by
    ext t i
    rw [WithLp.ofLp_add, WithLp.ofLp_smul, WithLp.ofLp_smul]
    fin_cases i <;> simp [w, e₀, e₁]
  have hw0_zero : w 0 = 0 := by rw [hw_decomp]; simp
  have he₀_norm : ‖e₀‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₀, Fin.sum_univ_two]
  have he₁_norm : ‖e₁‖ = 1 := by rw [EuclideanSpace.norm_eq]; simp [e₁, Fin.sum_univ_two]
  have hw_contDiff : ContDiff ℝ ⊤ w := by
    rw [hw_decomp]
    exact ((contDiff_const.sub (Real.contDiff_exp.comp contDiff_id.neg)).smul contDiff_const).add
      (contDiff_id.smul contDiff_const)
  have hw_lip : LipschitzOnWith 2 w (Ici 0) := by
    refine LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ ?_
    wlog hst : s ≤ t generalizing s t
    · rw [dist_comm, dist_comm s t]; exact this t ht s hs (le_of_not_ge hst)
    have hexp_s : Real.exp (-s) ≤ 1 := Real.exp_le_one_iff.2 (neg_nonpos.2 (mem_Ici.1 hs))
    have hexp_nn : 0 ≤ Real.exp (-s) - Real.exp (-t) :=
      sub_nonneg.2 (Real.exp_le_exp.2 (neg_le_neg hst))
    have hexp_diff : Real.exp (-s) - Real.exp (-t) ≤ t - s := by
      have h1 : 1 - Real.exp (s - t) ≤ t - s := by linarith [Real.add_one_le_exp (s - t)]
      have h2 := mul_le_mul_of_nonneg_left h1 (Real.exp_nonneg (-s))
      have hmul : Real.exp (-s) * (1 - Real.exp (s - t)) = Real.exp (-s) - Real.exp (-t) := by
        rw [mul_sub, mul_one, ← Real.exp_add, show -s + (s - t) = -t by ring]
      rw [hmul] at h2
      exact h2.trans (mul_le_of_le_one_left (sub_nonneg.2 hst) hexp_s)
    rw [dist_eq_norm, hw_decomp, Real.dist_eq, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
    dsimp only
    have hdiff_vec : ((1 - Real.exp (-s)) • e₀ + s • e₁) - ((1 - Real.exp (-t)) • e₀ + t • e₁) =
        (Real.exp (-t) - Real.exp (-s)) • e₀ + (s - t) • e₁ := by module
    rw [hdiff_vec]
    calc ‖(Real.exp (-t) - Real.exp (-s)) • e₀ + (s - t) • e₁‖
        ≤ ‖(Real.exp (-t) - Real.exp (-s)) • e₀‖ + ‖(s - t) • e₁‖ := norm_add_le _ _
      _ = |Real.exp (-t) - Real.exp (-s)| + |s - t| := by
          rw [norm_smul, norm_smul, he₀_norm, he₁_norm, mul_one, mul_one, Real.norm_eq_abs,
            Real.norm_eq_abs]
      _ = (Real.exp (-s) - Real.exp (-t)) + (t - s) := by
          rw [abs_sub_comm, abs_of_nonneg hexp_nn, abs_sub_comm, abs_of_nonneg (sub_nonneg.2 hst)]
      _ ≤ (2 : ℝ≥0) * (t - s) := by push_cast; linarith
  have hsub_h : ∀ v : E₂, subdiff h v = {v} := fun v ↦ by
    have hgrad : HasGradientAt g v v := by simpa [g] using hasGradientAt_quadLoss hid_psd 0 0 v
    rw [hh_eq]; exact subdiff_coe_eq_singleton_of_hasGradientAt hg_conv hgrad
  have hred : IsReducedSubgradientDualFlow h L q w := by
    have hu_eq : (fun s : ℝ ↦ psdPinverseSqrt L (w s - w 0)) =
        fun s : ℝ ↦ (1 - Real.exp (-s)) • e₀ := by
      ext s; rw [hpinvSqrtL, hw0_zero, sub_zero, hL_apply]; simp [w]
    rw [isReducedSubgradientDualFlow_def, hu_eq, isSubgradientFlow_def,
      ae_restrict_iff' measurableSet_Ioi]
    refine Eventually.of_forall fun t _ ↦ ?_
    have hexp := ((hasDerivAt_const t (1 : ℝ)).sub (((hasDerivAt_id t).neg).exp)).congr_deriv
      (by ring)
    have hdu : HasDerivAt (fun s : ℝ ↦ (1 - Real.exp (-s)) • e₀) (Real.exp (-t) • e₀) t :=
      hexp.smul_const e₀
    refine ⟨hdu.differentiableAt, ?_⟩
    rw [← subdiff_def, subdiff_mirrorReducedPotential hh_gamma hL_psd q hw0_ri,
      hw0_zero, zero_add, hsqrtL, hpinvSqrtL, hLq, hconj_h]
    have hLu : L ((1 - Real.exp (-t)) • e₀) = (1 - Real.exp (-t)) • e₀ := by
      rw [map_smul, show L e₀ = e₀ from hLq]
    rw [hLu, hsub_h, image_singleton, mem_singleton_iff, hLu, hdu.deriv, show q = e₀ from rfl]
    module
  have hnot_mf : ¬ IsMirrorFlow h L q w := fun hmf ↦ by
    have hmem := mem_range_sub_of_lipschitz_of_isMirrorFlow hq_range hw_lip hmf 1 zero_le_one
    rw [hw0_zero, sub_zero] at hmem
    obtain ⟨z, hz⟩ := hmem
    have hcoord := congrArg (fun v : E₂ ↦ v.ofLp 1) hz
    rw [hL_apply, WithLp.ofLp_smul] at hcoord
    simp [w, e₀] at hcoord
  have hnot_prec : ¬ IsPreconditionedDualFlow h L q w :=
    (isMirrorFlow_iff_isPreconditionedDualFlow hh_gamma hL_psd hq_range w).not.1 hnot_mf
  exact ⟨⟨hh_gamma, hdom_h ▸ isClosed_univ⟩, ⟨hM_psd, hq_range⟩, hw0_ri,
    ⟨⟨2, hw_lip⟩, hw_contDiff⟩, hred, ⟨hnot_mf, hnot_prec⟩⟩

end SingularCounterexample

end EquivalencesAndCounterexample

/-! ### Existence and uniqueness of Lipschitz mirror flows and primal minimization -/

section ExistenceAndPrimalMinimization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

/-- Canonical dual mirror-flow trajectory `w(t) = w₀ + M^{1/2} u(t)` constructed from the
`0`-EVI / Brézis subgradient flow `u` of `mirrorReducedPotential h M q w₀` started at `0`. -/
noncomputable def mirrorFlowTrajectory (h : E → EReal) (M : E →ₗ[ℝ] E) (q w₀ : E) : ℝ → E :=
  fun t ↦ w₀ + psdSqrt M (TauCeti.eviFlow 0 (mirrorReducedPotential h M q w₀) t.toNNReal 0)
/-- Definitional formula of `mirrorFlowTrajectory`. -/
theorem mirrorFlowTrajectory_def (h : E → EReal) (M : E →ₗ[ℝ] E) (q w₀ : E) :
    mirrorFlowTrajectory h M q w₀ =
      fun t ↦ w₀ + psdSqrt M
        (TauCeti.eviFlow 0 (mirrorReducedPotential h M q w₀) t.toNNReal 0) := (rfl)
/-- Pointwise evaluation of `mirrorFlowTrajectory`. -/
@[simp, grind =]
theorem mirrorFlowTrajectory_apply (h : E → EReal) (M : E →ₗ[ℝ] E) (q w₀ : E) (t : ℝ) :
    mirrorFlowTrajectory h M q w₀ t =
      w₀ + psdSqrt M (TauCeti.eviFlow 0 (mirrorReducedPotential h M q w₀) t.toNNReal 0) := (rfl)
/-- Initial value `mirrorFlowTrajectory h M q w₀ 0 = w₀`. -/
theorem mirrorFlowTrajectory_zero (h : E → EReal) (M : E →ₗ[ℝ] E) (q w₀ : E) :
    mirrorFlowTrajectory h M q w₀ 0 = w₀ := by simp [mirrorFlowTrajectory_apply]

/-- For symmetric positive semidefinite `M`, `mirrorFlowTrajectory h M q w₀ t - w₀` lies in
`LinearMap.range M` for all `t : ℝ`. -/
theorem mirrorFlowTrajectory_sub_mem_range (h : E → EReal) {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    (q w₀ : E) (t : ℝ) :
    mirrorFlowTrajectory h M q w₀ t - w₀ ∈ LinearMap.range M := by
  rw [mirrorFlowTrajectory_apply, add_sub_cancel_left, ← range_psdSqrt hM]
  exact LinearMap.mem_range_self (psdSqrt M) _

private lemma psdPinverseSqrt_psdSqrt_eq_of_mem_range {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M)
    {v : E} (hv : v ∈ LinearMap.range M) :
    psdPinverseSqrt M (psdSqrt M v) = v := by
  rw [← range_psdSqrt hM] at hv
  obtain ⟨z, rfl⟩ := hv
  rw [psdSqrt_psdSqrt_apply hM, psdPinverseSqrt_self_apply hM]

private lemma nonempty_subdiff_mirrorReducedPotential_zero {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))) :
    (TauCeti.subdifferential (innerₗ E) (mirrorReducedPotential h M q w₀) 0).Nonempty := by
  rw [← subdiff_def, subdiff_mirrorReducedPotential hh hM q hw₀.2 0, map_zero, add_zero]
  exact (mem_subdiffDom_iff.1 hw₀.1).image _

/-- Global Lipschitz regularity of `mirrorFlowTrajectory h M q w₀` on `ℝ`. -/
theorem lipschitzWith_mirrorFlowTrajectory {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (q : E) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))) :
    LipschitzWith (‖(psdSqrt M).toContinuousLinearMap‖₊ *
      (2 * ‖minNormSubgradient (mirrorReducedPotential h M q w₀) 0‖₊))
      (mirrorFlowTrajectory h M q w₀) := by
  set φ := mirrorReducedPotential h M q w₀
  have hφ : IsGammaZero φ := isGammaZero_mirrorReducedPotential hh hM q hw₀.2
  have hu₀ := nonempty_subdiff_mirrorReducedPotential_zero hh hM q hw₀
  have hg₀ := minNormSubgradient_mem hu₀
  have hu_lip :=
    lipschitzWith_eviFlow_zero hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous hg₀
  let L₂ : E →L[ℝ] E := (psdSqrt M).toContinuousLinearMap
  have hL_lip : LipschitzWith ‖L₂‖₊ (fun v : E ↦ w₀ + L₂ v) :=
    LipschitzWith.of_dist_le_mul fun x y ↦ by
      simpa only [dist_eq_norm, add_sub_add_left_eq_sub, ← map_sub, coe_nnNorm] using
        L₂.le_opNorm (x - y)
  simpa only [mirrorFlowTrajectory_def, Function.comp_def, L₂,
    LinearMap.coe_toContinuousLinearMap'] using hL_lip.comp hu_lip

/-- `mirrorFlowTrajectory h M q w₀` solves `IsMirrorFlow h M q` under `q ∈ LinearMap.range M` and
`w₀ ∈ dom ∂h^* ∩ (ri(dom h^*) + range M)`. -/
theorem isMirrorFlow_mirrorFlowTrajectory {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))) :
    IsMirrorFlow h M q (mirrorFlowTrajectory h M q w₀) := by
  set φ := mirrorReducedPotential h M q w₀
  set u : ℝ → E := fun t ↦ TauCeti.eviFlow 0 φ t.toNNReal 0
  have hφ : IsGammaZero φ := isGammaZero_mirrorReducedPotential hh hM q hw₀.2
  have hu₀ := nonempty_subdiff_mirrorReducedPotential_zero hh hM q hw₀
  have hg₀ := minNormSubgradient_mem hu₀
  have hu_evi := TauCeti.isEVISolution_eviFlow
    (mem_eviDomain_zero_of_nonempty hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous hu₀)
  have hu_lip :=
    lipschitzWith_eviFlow_zero hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous hg₀
  have hu_flow : IsSubgradientFlow φ u :=
    isSubgradientFlow_of_isEVISolution_of_lipschitz hφ.isProper hu_evi hu_lip
  have hu_range : ∀ t ≥ (0 : ℝ), u t ∈ LinearMap.range M := by
    have hsub := mem_submodule_sub_of_lipschitz_of_ae_deriv_mem (LinearMap.range M)
      hu_lip.lipschitzOnWith (by
        rw [isSubgradientFlow_iff_ae_Ici] at hu_flow
        filter_upwards [hu_flow] with t ⟨hdu, hmem⟩
        refine ⟨hdu, ?_⟩
        rw [← subdiff_def, subdiff_mirrorReducedPotential hh hM q hw₀.2 (u t)] at hmem
        obtain ⟨y, _, hy_eq⟩ := hmem
        have hneg : -deriv u t ∈ LinearMap.range M := by
          rw [← hy_eq]
          exact (LinearMap.range M).sub_mem
            ((range_psdSqrt hM) ▸ LinearMap.mem_range_self (psdSqrt M) y)
            ((range_psdPinverseSqrt hM) ▸ LinearMap.mem_range_self (psdPinverseSqrt M) q)
        simpa using (LinearMap.range M).neg_mem hneg)
    intro t ht; simpa [u] using hsub t ht
  have hw0_init : mirrorFlowTrajectory h M q w₀ 0 = w₀ := mirrorFlowTrajectory_zero h M q w₀
  have hred : IsReducedSubgradientDualFlow h M q (mirrorFlowTrajectory h M q w₀) := by
    rw [isReducedSubgradientDualFlow_def, hw0_init]
    refine hu_flow.congr_Ici fun t ht ↦ ?_
    rw [mirrorFlowTrajectory_apply, add_sub_cancel_left]
    exact (psdPinverseSqrt_psdSqrt_eq_of_mem_range hM (hu_range t ht)).symm
  have hequiv := equivalences_mirrorFlow_of_mem_range hh hM hq
    (w := mirrorFlowTrajectory h M q w₀) (hw0_init.symm ▸ hw₀.2)
    (fun t _ ↦ hw0_init.symm ▸ mirrorFlowTrajectory_sub_mem_range h hM q w₀ t)
  exact hequiv.1.2 (hequiv.2.2 hred)

/-- Uniqueness on `[0, ∞)` of Lipschitz mirror flows starting at `w₀` (note that uniqueness itself
requires only `w₀ ∈ ri(dom h^*) + range M`, while `mirrorFlowTrajectory` realizes the canonical
solution when `w₀ ∈ dom ∂h^*`). -/
theorem eqOn_of_lipschitz_isMirrorFlow {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w₀ : E}
    (hw₀_ri : w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))
    {w₁ w₂ : ℝ → E} {K₁ K₂ : ℝ≥0} (hLip₁ : LipschitzOnWith K₁ w₁ (Ici 0))
    (hLip₂ : LipschitzOnWith K₂ w₂ (Ici 0)) (hflow₁ : IsMirrorFlow h M q w₁)
    (hflow₂ : IsMirrorFlow h M q w₂) (hw₁0 : w₁ 0 = w₀) (hw₂0 : w₂ 0 = w₀) :
    EqOn w₁ w₂ (Ici 0) := by
  have hr₁ := mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip₁ hflow₁
  have hr₂ := mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip₂ hflow₂
  have hred₁ : IsReducedSubgradientDualFlow h M q w₁ :=
    (equivalences_mirrorFlow_of_mem_range hh hM hq (hw₁0.symm ▸ hw₀_ri) hr₁).2.1
      ((isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w₁).1 hflow₁)
  have hred₂ : IsReducedSubgradientDualFlow h M q w₂ :=
    (equivalences_mirrorFlow_of_mem_range hh hM hq (hw₂0.symm ▸ hw₀_ri) hr₂).2.1
      ((isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w₂).1 hflow₂)
  rw [isReducedSubgradientDualFlow_def, hw₁0] at hred₁
  rw [isReducedSubgradientDualFlow_def, hw₂0] at hred₂
  let L₁ : E →L[ℝ] E := (psdPinverseSqrt M).toContinuousLinearMap
  have hu₁_lip : LipschitzOnWith (‖L₁‖₊ * K₁) (fun t ↦ psdPinverseSqrt M (w₁ t - w₀)) (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm, show psdPinverseSqrt M (w₁ s - w₀) - psdPinverseSqrt M (w₁ t - w₀) =
        L₁ (w₁ s - w₁ t) by simp [L₁, ← map_sub]]
      exact (L₁.le_opNorm (w₁ s - w₁ t)).trans
        (by simpa [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
          mul_le_mul_of_nonneg_left (hLip₁.dist_le_mul s hs t ht) (norm_nonneg L₁))
  have hu₂_lip : LipschitzOnWith (‖L₁‖₊ * K₂) (fun t ↦ psdPinverseSqrt M (w₂ t - w₀)) (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm, show psdPinverseSqrt M (w₂ s - w₀) - psdPinverseSqrt M (w₂ t - w₀) =
        L₁ (w₂ s - w₂ t) by simp [L₁, ← map_sub]]
      exact (L₁.le_opNorm (w₂ s - w₂ t)).trans
        (by simpa [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
          mul_le_mul_of_nonneg_left (hLip₂.dist_le_mul s hs t ht) (norm_nonneg L₁))
  have hu_eq := eqOn_of_isSubgradientFlow hu₁_lip hu₂_lip hred₁ hred₂ (by simp [hw₁0, hw₂0])
  intro t ht
  have ht₁ : w₁ t - w₀ ∈ LinearMap.range M := hw₁0 ▸ hr₁ t ht
  have ht₂ : w₂ t - w₀ ∈ LinearMap.range M := hw₂0 ▸ hr₂ t ht
  have hu_t : psdPinverseSqrt M (w₁ t - w₀) = psdPinverseSqrt M (w₂ t - w₀) := hu_eq ht
  calc w₁ t = w₀ + psdSqrt M (psdPinverseSqrt M (w₁ t - w₀)) := by
          rw [psdSqrt_psdPinverseSqrt_eq_of_mem_range hM ht₁, add_sub_cancel]
    _ = w₀ + psdSqrt M (psdPinverseSqrt M (w₂ t - w₀)) := by rw [hu_t]
    _ = w₂ t := by rw [psdSqrt_psdPinverseSqrt_eq_of_mem_range hM ht₂, add_sub_cancel]

/-- Any Lipschitz mirror-flow solution `w'` on `[0, ∞)` with `w' 0 = w₀` coincides on `[0, ∞)` with
`mirrorFlowTrajectory h M q w₀`. -/
theorem eqOn_mirrorFlowTrajectory_of_lipschitz {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)))
    {w' : ℝ → E} {K' : ℝ≥0} (hLip' : LipschitzOnWith K' w' (Ici 0))
    (hflow' : IsMirrorFlow h M q w') (hw'0 : w' 0 = w₀) :
    EqOn w' (mirrorFlowTrajectory h M q w₀) (Ici 0) :=
  eqOn_of_lipschitz_isMirrorFlow hh hM hq hw₀.2 hLip'
    (lipschitzWith_mirrorFlowTrajectory hh hM q hw₀).lipschitzOnWith hflow'
    (isMirrorFlow_mirrorFlowTrajectory hh hM hq hw₀) hw'0
    (mirrorFlowTrajectory_zero h M q w₀)

/-- **Existence and uniqueness of Lipschitz mirror-flow solutions.** For `h ∈ Γ₀(E)`, symmetric
positive semidefinite `M`, `q ∈ LinearMap.range M`, and
`w₀ ∈ subdiffDom (fenchelConj h) ∩ (ri(dom h^*) + range M)`, there exists a Lipschitz dual
mirror-flow solution `w : ℝ → E` starting at `w₀` with `w(t) - w₀ ∈ range M` for all `t ≥ 0`, and
it is unique on `[0, ∞)` among all trajectories Lipschitz on `[0, ∞)`. -/
theorem existence_uniqueness_mirrorFlow {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))) :
    ∃ (w : ℝ → E) (K : ℝ≥0),
      LipschitzOnWith K w (Ici 0) ∧ w 0 = w₀ ∧ IsMirrorFlow h M q w ∧
      (∀ t ≥ (0 : ℝ), w t - w₀ ∈ LinearMap.range M) ∧
      ∀ (w' : ℝ → E) (K' : ℝ≥0),
        LipschitzOnWith K' w' (Ici 0) → IsMirrorFlow h M q w' → w' 0 = w₀ →
          EqOn w' w (Ici 0) :=
  ⟨mirrorFlowTrajectory h M q w₀, _,
    (lipschitzWith_mirrorFlowTrajectory hh hM q hw₀).lipschitzOnWith,
    mirrorFlowTrajectory_zero h M q w₀,
    isMirrorFlow_mirrorFlowTrajectory hh hM hq hw₀,
    fun t _ ↦ mirrorFlowTrajectory_sub_mem_range h hM q w₀ t,
    fun _ _ hLip' hflow' hw'0 ↦ eqOn_mirrorFlowTrajectory_of_lipschitz hh hM hq hw₀ hLip'
      hflow' hw'0⟩

/-- **Literal `∃!` formulation of mirror-flow existence and uniqueness on `Ici (0 : ℝ) → E`.** -/
theorem existsUnique_lipschitz_mirrorFlow_Ici {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))) :
    ∃! w : Ici (0 : ℝ) → E, (∃ K : ℝ≥0, LipschitzWith K w) ∧
      IsMirrorFlow h M q (fun t ↦ w ⟨max t 0, le_max_right t 0⟩) ∧ w ⟨0, le_rfl⟩ = w₀ := by
  let w_raw := mirrorFlowTrajectory h M q w₀
  have hLip_raw := lipschitzWith_mirrorFlowTrajectory hh hM q hw₀
  let w_sub : Ici (0 : ℝ) → E := fun t ↦ w_raw t.1
  have hw_sub_lip := hLip_raw.comp (LipschitzWith.subtype_val (Ici (0 : ℝ)))
  refine ⟨w_sub, ⟨⟨_, hw_sub_lip⟩,
    (isMirrorFlow_mirrorFlowTrajectory hh hM hq hw₀).congr_Ici
      (fun t ht ↦ by simp [w_sub, w_raw, max_eq_left ht]),
    mirrorFlowTrajectory_zero h M q w₀⟩, ?_⟩
  rintro v ⟨⟨K', hLip_v⟩, hflow_v, hv0⟩
  have hclamp_lip : LipschitzWith 1 (fun t : ℝ ↦ (⟨max t 0, le_max_right t 0⟩ : Ici (0 : ℝ))) :=
    LipschitzWith.of_dist_le_mul fun s t ↦ by
      simp only [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq]
      exact abs_max_sub_max_le_abs s t 0
  have hv_ext_lip : LipschitzOnWith K' (fun t ↦ v ⟨max t 0, le_max_right t 0⟩) (Ici 0) :=
    (by simpa only [Function.comp_def, mul_one] using hLip_v.comp hclamp_lip :
      LipschitzWith K' (fun t ↦ v ⟨max t 0, le_max_right t 0⟩)).lipschitzOnWith
  have heq := eqOn_mirrorFlowTrajectory_of_lipschitz hh hM hq hw₀ hv_ext_lip hflow_v
    (by simpa using hv0)
  ext ⟨t, ht⟩
  simpa [w_sub, w_raw, max_eq_left ht] using heq ht

/-- **Primal minimization property and reduced kinetic-energy identity for mirror flows.**
Let `w` be any Lipschitz mirror-flow trajectory starting at
`w₀ ∈ subdiffDom (fenchelConj h) ∩ (ri(dom h^*) + range M)` and let `x` be any associated primal
trajectory (`IsMirrorFlowWithPrimal h M q w x`). Then for Lebesgue-almost every `t ≥ 0`:
1. `x t ∈ argminSet (subdiff (fenchelConj h) (w t)) (quadLoss M q c)`;
2. `subdiff (fenchelConj h) (w t)` is nonempty, `quadLoss M q c` is bounded below on it, and
   `quadLoss M q c (x t) = sInf (quadLoss M q c '' subdiff (fenchelConj h) (w t))`;
3. `‖deriv (fun s ↦ psdPinverseSqrt M (w s - w₀)) t‖ ^ 2 =
     2 * quadLoss M q c (x t) - 2 * c + ⟪q, psdPinverse M q⟫_ℝ`. -/
theorem primal_argmin_of_mirrorFlow {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)))
    {w x : ℝ → E} {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0)) (hw0 : w 0 = w₀)
    (hx : IsMirrorFlowWithPrimal h M q w x) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      x t ∈ argminSet (subdiff (fenchelConj h) (w t)) (quadLoss M q c) ∧
      ((subdiff (fenchelConj h) (w t)).Nonempty ∧
        BddBelow (quadLoss M q c '' subdiff (fenchelConj h) (w t)) ∧
        quadLoss M q c (x t) = sInf (quadLoss M q c '' subdiff (fenchelConj h) (w t))) ∧
      ‖deriv (fun s ↦ psdPinverseSqrt M (w s - w₀)) t‖ ^ 2 =
        2 * quadLoss M q c (x t) - 2 * c + ⟪q, psdPinverse M q⟫_ℝ := by
  set φ := mirrorReducedPotential h M q w₀
  set u : ℝ → E := fun s ↦ psdPinverseSqrt M (w s - w₀)
  have hφ : IsGammaZero φ := isGammaZero_mirrorReducedPotential hh hM q hw₀.2
  have hu₀ := nonempty_subdiff_mirrorReducedPotential_zero hh hM q hw₀
  obtain ⟨u_br, _, _, _, _, _, hae_min_br, huniq_br⟩ :=
    brezis_subgradient_flow hφ.isProper hφ.convex_epigraph hφ.lowerSemicontinuous hu₀
  have hrange : ∀ t ≥ (0 : ℝ), w t - w₀ ∈ LinearMap.range M :=
    hw0 ▸ mem_range_sub_of_lipschitz_of_isMirrorFlow hq hLip ⟨x, hx⟩
  have hred : IsSubgradientFlow φ u := by
    have hr := (equivalences_mirrorFlow_of_mem_range hh hM hq (hw0.symm ▸ hw₀.2)
      (hw0.symm ▸ hrange)).2.1
      ((isMirrorFlow_iff_isPreconditionedDualFlow hh hM hq w).1 ⟨x, hx⟩)
    rwa [isReducedSubgradientDualFlow_def, hw0] at hr
  let L₁ : E →L[ℝ] E := (psdPinverseSqrt M).toContinuousLinearMap
  have hu_lip : LipschitzOnWith (‖L₁‖₊ * K) u (Ici 0) :=
    LipschitzOnWith.of_dist_le_mul fun s hs t ht ↦ by
      rw [dist_eq_norm, show u s - u t = L₁ (w s - w t) by simp [u, L₁, ← map_sub]]
      exact (L₁.le_opNorm (w s - w t)).trans
        (by simpa [dist_eq_norm, NNReal.coe_mul, coe_nnNorm, mul_assoc] using
          mul_le_mul_of_nonneg_left (hLip.dist_le_mul s hs t ht) (norm_nonneg L₁))
  have hu_eq_br : EqOn u u_br (Ici 0) := huniq_br u _ hu_lip hred (by simp [u, hw0])
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici] at hae_min_br ⊢
  rw [isMirrorFlowWithPrimal_iff_ae_Ioi] at hx
  rw [ae_restrict_iff' measurableSet_Ioi] at hae_min_br hx ⊢
  filter_upwards [hx, hae_min_br] with t ht_x ht_br ht_pos
  obtain ⟨hdw, hderiv_w, hx_sub⟩ := ht_x ht_pos
  obtain ⟨_, hmin_br⟩ := ht_br ht_pos
  have hev_u : u =ᶠ[𝓝 t] u_br :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht_pos) (hu_eq_br.mono Ioi_subset_Ici_self)
  have hdu : HasDerivAt u (psdPinverseSqrt M (deriv w t)) t := by
    simpa only [u, Function.comp_def, L₁, LinearMap.coe_toContinuousLinearMap'] using
      L₁.hasFDerivAt.comp_hasDerivAt t (hdw.hasDerivAt.sub_const w₀)
  have hdu_min : -deriv u t = minNormSubgradient φ (u t) := by
    rw [hev_u.deriv_eq, hu_eq_br ht_pos.le]
    exact neg_eq_iff_add_eq_zero.2 hmin_br
  have hx_conj : x t ∈ subdiff (fenchelConj h) (w t) :=
    (hh.mem_subdiff_iff_mem_subdiff_fenchelConj).1 hx_sub
  have hneg_du : -deriv u t = psdSqrt M (x t) - psdPinverseSqrt M q := by
    rw [hdu.deriv, hderiv_w, map_neg, neg_neg, psdPinverseSqrt_gradQuadLoss hM q (x t)]
  have hnorm_du_sq : ‖deriv u t‖ ^ 2 =
      2 * quadLoss M q c (x t) - 2 * c + ⟪q, psdPinverse M q⟫_ℝ := by
    rw [← norm_neg, hneg_du, norm_psdSqrt_sub_psdPinverseSqrt_sq hM hq c (x t)]
  have hrec_wt : w₀ + psdSqrt M (u t) = w t := by
    dsimp only [u]
    rw [psdSqrt_psdPinverseSqrt_eq_of_mem_range hM (hrange t ht_pos.le), add_sub_cancel]
  have hmin_x : ∀ y ∈ subdiff (fenchelConj h) (w t), quadLoss M q c (x t) ≤ quadLoss M q c y := by
    intro y hy
    have hz_mem :
        psdSqrt M y - psdPinverseSqrt M q ∈ TauCeti.subdifferential (innerₗ E) φ (u t) := by
      rw [← subdiff_def, subdiff_mirrorReducedPotential hh hM q hw₀.2 (u t), hrec_wt]
      exact ⟨y, hy, rfl⟩
    have hle_norm : ‖-deriv u t‖ ≤ ‖psdSqrt M y - psdPinverseSqrt M q‖ := by
      rw [hdu_min]; exact norm_minNormSubgradient_le hz_mem
    have hle_sq : ‖deriv u t‖ ^ 2 ≤ ‖psdSqrt M y - psdPinverseSqrt M q‖ ^ 2 := by
      rw [← norm_neg]; exact pow_le_pow_left₀ (norm_nonneg _) hle_norm 2
    rw [hnorm_du_sq, norm_psdSqrt_sub_psdPinverseSqrt_sq hM hq c y] at hle_sq
    linarith
  have hbdd : BddBelow (quadLoss M q c '' subdiff (fenchelConj h) (w t)) := by
    refine ⟨quadLoss M q c (x t), ?_⟩
    rintro _ ⟨y, hy, rfl⟩; exact hmin_x y hy
  have hsinf : quadLoss M q c (x t) = sInf (quadLoss M q c '' subdiff (fenchelConj h) (w t)) := by
    refine le_antisymm ?_ (csInf_le hbdd ⟨x t, hx_conj, rfl⟩)
    refine le_csInf ⟨quadLoss M q c (x t), ⟨x t, hx_conj, rfl⟩⟩ ?_
    rintro _ ⟨y, hy, rfl⟩; exact hmin_x y hy
  exact ⟨mem_argminSet_iff.2 ⟨hx_conj, hmin_x⟩, ⟨⟨x t, hx_conj⟩, hbdd, hsinf⟩, hnorm_du_sq⟩

/-! ### Post-existence initialization and primal-uniqueness corollaries -/

/-- Any `w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h))` automatically satisfies the mirror-flow
initialization condition `w₀ ∈ subdiffDom (fenchelConj h) ∩ (ri(dom h^*) + range M)`. -/
theorem mem_mirrorFlow_init_of_mem_intrinsicInterior {h : E → EReal} (hh : IsGammaZero h)
    (M : E →ₗ[ℝ] E) {w₀ : E}
    (hw₀ : w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h))) :
    w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) :=
  ⟨intrinsicInterior_effDom_subset_subdiffDom hh.fenchelConj hw₀,
    ⟨w₀, hw₀, 0, (LinearMap.range M).zero_mem, add_zero w₀⟩⟩

/-- When `IsSymmPSD M` and `LinearMap.ker M = ⊥`, any `w₀ ∈ subdiffDom (fenchelConj h)` satisfies
the mirror-flow initialization condition. -/
theorem mem_mirrorFlow_init_of_ker_eq_bot {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (hker : LinearMap.ker M = ⊥) {w₀ : E}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h)) :
    w₀ ∈ subdiffDom (fenchelConj h) ∩
      (intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E)) :=
  ⟨hw₀, mem_intrinsicInterior_add_range_of_ker_eq_bot hh hM hker w₀⟩

/-- **Almost-everywhere uniqueness of loss gradients and loss values along primal trajectories.**
For any two Lipschitz mirror-flow solutions `(w₁, x₁)` and `(w₂, x₂)` starting at the same
`w₀ ∈ ri(dom h^*) + range M`, `gradQuadLoss M q (x₁ t) = gradQuadLoss M q (x₂ t)` and
`quadLoss M q c (x₁ t) = quadLoss M q c (x₂ t)` for Lebesgue-almost every `t ≥ 0`. -/
theorem ae_eq_gradQuadLoss_and_quadLoss_of_primal {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) {q : E} (hq : q ∈ LinearMap.range M) (c : ℝ) {w₀ : E}
    (hw₀_ri : w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) + (LinearMap.range M : Set E))
    {w₁ w₂ x₁ x₂ : ℝ → E} {K₁ K₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith K₁ w₁ (Ici 0)) (hLip₂ : LipschitzOnWith K₂ w₂ (Ici 0))
    (hw₁0 : w₁ 0 = w₀) (hw₂0 : w₂ 0 = w₀)
    (hx₁ : IsMirrorFlowWithPrimal h M q w₁ x₁) (hx₂ : IsMirrorFlowWithPrimal h M q w₂ x₂) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      gradQuadLoss M q (x₁ t) = gradQuadLoss M q (x₂ t) ∧
        quadLoss M q c (x₁ t) = quadLoss M q c (x₂ t) := by
  have hw_eq := eqOn_of_lipschitz_isMirrorFlow hh hM hq hw₀_ri hLip₁ hLip₂ ⟨x₁, hx₁⟩ ⟨x₂, hx₂⟩
    hw₁0 hw₂0
  rw [← Measure.restrict_congr_set Ioi_ae_eq_Ici]
  rw [isMirrorFlowWithPrimal_iff_ae_Ioi] at hx₁ hx₂
  rw [ae_restrict_iff' measurableSet_Ioi] at hx₁ hx₂ ⊢
  filter_upwards [hx₁, hx₂] with t ht₁ ht₂ ht_pos
  have hev : w₁ =ᶠ[𝓝 t] w₂ :=
    Filter.eventuallyEq_of_mem (isOpen_Ioi.mem_nhds ht_pos) (hw_eq.mono Ioi_subset_Ici_self)
  obtain ⟨_, hderiv₁, _⟩ := ht₁ ht_pos
  obtain ⟨_, hderiv₂, _⟩ := ht₂ ht_pos
  have hgrad_eq : gradQuadLoss M q (x₁ t) = gradQuadLoss M q (x₂ t) :=
    neg_inj.1 (by rw [← hderiv₁, ← hderiv₂, hev.deriv_eq])
  refine ⟨hgrad_eq, ?_⟩
  rw [quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hM hq c (x₁ t),
    quadLoss_eq_half_norm_psdPinverseSqrt_gradQuadLoss_sq hM hq c (x₂ t), hgrad_eq]

/-- **Almost-everywhere uniqueness of the primal trajectory when `LinearMap.ker M = ⊥`.**
When `M` is symmetric positive definite (`IsSymmPSD M` and `LinearMap.ker M = ⊥`), any two primal
trajectories `x₁, x₂` associated with Lipschitz mirror flows starting at `w₀` satisfy
`x₁ t = x₂ t` for Lebesgue-almost every `t ≥ 0`. -/
theorem ae_eq_primal_of_ker_eq_bot {h : E → EReal} (hh : IsGammaZero h)
    {M : E →ₗ[ℝ] E} (hM : IsSymmPSD M) (hker : LinearMap.ker M = ⊥) (q w₀ : E)
    {w₁ w₂ x₁ x₂ : ℝ → E} {K₁ K₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith K₁ w₁ (Ici 0)) (hLip₂ : LipschitzOnWith K₂ w₂ (Ici 0))
    (hw₁0 : w₁ 0 = w₀) (hw₂0 : w₂ 0 = w₀)
    (hx₁ : IsMirrorFlowWithPrimal h M q w₁ x₁) (hx₂ : IsMirrorFlowWithPrimal h M q w₂ x₂) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), x₁ t = x₂ t := by
  have htop := range_eq_top_of_isSymmPSD_of_ker_eq_bot hM hker
  have hq : q ∈ LinearMap.range M := htop ▸ Submodule.mem_top
  have hw₀_ri := mem_intrinsicInterior_add_range_of_ker_eq_bot hh hM hker w₀
  filter_upwards [ae_eq_gradQuadLoss_and_quadLoss_of_primal hh hM hq 0 hw₀_ri hLip₁ hLip₂
    hw₁0 hw₂0 hx₁ hx₂] with t ⟨hgrad, _⟩
  exact gradQuadLoss_injective_of_ker_eq_bot hker q hgrad

end ExistenceAndPrimalMinimization

/-! ### Explicit specializations to `EuclideanSpace ℝ (Fin d)` and `Matrix (Fin d) (Fin d) ℝ` -/

section EuclideanMatrixSpecializations
variable {d : ℕ}

/-- Matrix specialization of `hasGradientAt_quadLoss` on `EuclideanSpace ℝ (Fin d)`. -/
theorem hasGradientAt_quadLoss_euclidean {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (q : EuclideanSpace ℝ (Fin d)) (c : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (quadLoss M.toEuclideanLin q c) (gradQuadLoss M.toEuclideanLin q x) x :=
  hasGradientAt_quadLoss (isSymmPSD_toEuclideanLin hM) q c x
/-- Matrix specialization of `convexOn_quadLoss` on `EuclideanSpace ℝ (Fin d)`. -/
theorem convexOn_quadLoss_euclidean {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    (q : EuclideanSpace ℝ (Fin d)) (c : ℝ) : ConvexOn ℝ univ (quadLoss M.toEuclideanLin q c) :=
  convexOn_quadLoss (isSymmPSD_toEuclideanLin hM) q c
/-- Matrix specialization of `bddBelow_quadLoss` on `EuclideanSpace ℝ (Fin d)`. -/
theorem bddBelow_quadLoss_euclidean {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosSemidef)
    {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin) (c : ℝ) :
    BddBelow (range (quadLoss M.toEuclideanLin q c)) :=
  bddBelow_quadLoss (isSymmPSD_toEuclideanLin hM) hq c

/-- Matrix specialization of `isMirrorFlow_iff_isPreconditionedDualFlow` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem isMirrorFlow_iff_isPreconditionedDualFlow_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (w : ℝ → EuclideanSpace ℝ (Fin d)) :
    IsMirrorFlow h M.toEuclideanLin q w ↔ IsPreconditionedDualFlow h M.toEuclideanLin q w :=
  isMirrorFlow_iff_isPreconditionedDualFlow hh (isSymmPSD_toEuclideanLin hM) hq w

/-- Matrix specialization of `equivalences_mirrorFlow_of_mem_range` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem equivalences_mirrorFlow_of_mem_range_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {w : ℝ → EuclideanSpace ℝ (Fin d)}
    (hw0 : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _))
    (hrange : ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M.toEuclideanLin) :
    (IsMirrorFlow h M.toEuclideanLin q w ↔ IsPreconditionedDualFlow h M.toEuclideanLin q w) ∧
      (IsPreconditionedDualFlow h M.toEuclideanLin q w ↔
        IsReducedSubgradientDualFlow h M.toEuclideanLin q w) :=
  equivalences_mirrorFlow_of_mem_range hh (isSymmPSD_toEuclideanLin hM) hq hw0 hrange

/-- Matrix specialization of `equivalences_mirrorFlow_lipschitz` on `EuclideanSpace ℝ (Fin d)`. -/
theorem equivalences_mirrorFlow_lipschitz_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {w : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0} (hLip : LipschitzOnWith K w (Ici 0))
    (hw0 : w 0 ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _)) :
    (IsMirrorFlow h M.toEuclideanLin q w ↔ IsPreconditionedDualFlow h M.toEuclideanLin q w) ∧
      (IsMirrorFlow h M.toEuclideanLin q w ↔
        (IsReducedSubgradientDualFlow h M.toEuclideanLin q w ∧
          ∀ t ≥ (0 : ℝ), w t - w 0 ∈ LinearMap.range M.toEuclideanLin)) :=
  equivalences_mirrorFlow_lipschitz hh (isSymmPSD_toEuclideanLin hM) hq hLip hw0

/-- Matrix specialization of `equivalences_mirrorFlow_of_ker_eq_bot` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem equivalences_mirrorFlow_of_ker_eq_bot_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hker : LinearMap.ker M.toEuclideanLin = ⊥)
    (q : EuclideanSpace ℝ (Fin d)) (w : ℝ → EuclideanSpace ℝ (Fin d)) :
    (IsMirrorFlow h M.toEuclideanLin q w ↔ IsPreconditionedDualFlow h M.toEuclideanLin q w) ∧
      (IsPreconditionedDualFlow h M.toEuclideanLin q w ↔
        IsReducedSubgradientDualFlow h M.toEuclideanLin q w) :=
  equivalences_mirrorFlow_of_ker_eq_bot hh (isSymmPSD_toEuclideanLin hM) hker q w

/-- Matrix specialization of `existence_uniqueness_mirrorFlow` on `EuclideanSpace ℝ (Fin d)`. -/
theorem existence_uniqueness_mirrorFlow_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩ (intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _))) :
    ∃ (w : ℝ → EuclideanSpace ℝ (Fin d)) (K : ℝ≥0),
      LipschitzOnWith K w (Ici 0) ∧ w 0 = w₀ ∧ IsMirrorFlow h M.toEuclideanLin q w ∧
      (∀ t ≥ (0 : ℝ), w t - w₀ ∈ LinearMap.range M.toEuclideanLin) ∧
      ∀ (w' : ℝ → EuclideanSpace ℝ (Fin d)) (K' : ℝ≥0),
        LipschitzOnWith K' w' (Ici 0) → IsMirrorFlow h M.toEuclideanLin q w' → w' 0 = w₀ →
          EqOn w' w (Ici 0) :=
  existence_uniqueness_mirrorFlow hh (isSymmPSD_toEuclideanLin hM) hq hw₀

/-- Matrix specialization of `existsUnique_lipschitz_mirrorFlow_Ici` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem existsUnique_lipschitz_mirrorFlow_Ici_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩ (intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _))) :
    ∃! w : Ici (0 : ℝ) → EuclideanSpace ℝ (Fin d), (∃ K : ℝ≥0, LipschitzWith K w) ∧
      IsMirrorFlow h M.toEuclideanLin q (fun t ↦ w ⟨max t 0, le_max_right t 0⟩) ∧
      w ⟨0, le_rfl⟩ = w₀ :=
  existsUnique_lipschitz_mirrorFlow_Ici hh (isSymmPSD_toEuclideanLin hM) hq hw₀

/-- Matrix specialization of `primal_argmin_of_mirrorFlow` on `EuclideanSpace ℝ (Fin d)`. -/
theorem primal_argmin_of_mirrorFlow_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (c : ℝ) {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀ : w₀ ∈ subdiffDom (fenchelConj h) ∩ (intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _)))
    {w x : ℝ → EuclideanSpace ℝ (Fin d)} {K : ℝ≥0}
    (hLip : LipschitzOnWith K w (Ici 0)) (hw0 : w 0 = w₀)
    (hx : IsMirrorFlowWithPrimal h M.toEuclideanLin q w x) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      x t ∈ argminSet (subdiff (fenchelConj h) (w t)) (quadLoss M.toEuclideanLin q c) ∧
      ((subdiff (fenchelConj h) (w t)).Nonempty ∧
        BddBelow (quadLoss M.toEuclideanLin q c '' subdiff (fenchelConj h) (w t)) ∧
        quadLoss M.toEuclideanLin q c (x t) =
          sInf (quadLoss M.toEuclideanLin q c '' subdiff (fenchelConj h) (w t))) ∧
      ‖deriv (fun s ↦ psdPinverseSqrt M.toEuclideanLin (w s - w₀)) t‖ ^ 2 =
        2 * quadLoss M.toEuclideanLin q c (x t) - 2 * c +
          ⟪q, psdPinverse M.toEuclideanLin q⟫_ℝ :=
  primal_argmin_of_mirrorFlow hh (isSymmPSD_toEuclideanLin hM) hq c hw₀ hLip hw0 hx

/-- Matrix specialization of `ae_eq_gradQuadLoss_and_quadLoss_of_primal` on
`EuclideanSpace ℝ (Fin d)`. -/
theorem ae_eq_gradQuadLoss_and_quadLoss_of_primal_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) {q : EuclideanSpace ℝ (Fin d)} (hq : q ∈ LinearMap.range M.toEuclideanLin)
    (c : ℝ) {w₀ : EuclideanSpace ℝ (Fin d)}
    (hw₀_ri : w₀ ∈ intrinsicInterior ℝ (effDom (fenchelConj h)) +
      (LinearMap.range M.toEuclideanLin : Set _))
    {w₁ w₂ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} {K₁ K₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith K₁ w₁ (Ici 0)) (hLip₂ : LipschitzOnWith K₂ w₂ (Ici 0))
    (hw₁0 : w₁ 0 = w₀) (hw₂0 : w₂ 0 = w₀)
    (hx₁ : IsMirrorFlowWithPrimal h M.toEuclideanLin q w₁ x₁)
    (hx₂ : IsMirrorFlowWithPrimal h M.toEuclideanLin q w₂ x₂) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))),
      gradQuadLoss M.toEuclideanLin q (x₁ t) = gradQuadLoss M.toEuclideanLin q (x₂ t) ∧
        quadLoss M.toEuclideanLin q c (x₁ t) = quadLoss M.toEuclideanLin q c (x₂ t) :=
  ae_eq_gradQuadLoss_and_quadLoss_of_primal hh (isSymmPSD_toEuclideanLin hM) hq c hw₀_ri
    hLip₁ hLip₂ hw₁0 hw₂0 hx₁ hx₂

/-- Matrix specialization of `ae_eq_primal_of_ker_eq_bot` on `EuclideanSpace ℝ (Fin d)`. -/
theorem ae_eq_primal_of_ker_eq_bot_euclidean
    {h : EuclideanSpace ℝ (Fin d) → EReal} (hh : IsGammaZero h) {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : M.PosSemidef) (hker : LinearMap.ker M.toEuclideanLin = ⊥)
    (q w₀ : EuclideanSpace ℝ (Fin d))
    {w₁ w₂ x₁ x₂ : ℝ → EuclideanSpace ℝ (Fin d)} {K₁ K₂ : ℝ≥0}
    (hLip₁ : LipschitzOnWith K₁ w₁ (Ici 0)) (hLip₂ : LipschitzOnWith K₂ w₂ (Ici 0))
    (hw₁0 : w₁ 0 = w₀) (hw₂0 : w₂ 0 = w₀)
    (hx₁ : IsMirrorFlowWithPrimal h M.toEuclideanLin q w₁ x₁)
    (hx₂ : IsMirrorFlowWithPrimal h M.toEuclideanLin q w₂ x₂) :
    ∀ᵐ t ∂(volume.restrict (Ici (0 : ℝ))), x₁ t = x₂ t :=
  ae_eq_primal_of_ker_eq_bot hh (isSymmPSD_toEuclideanLin hM) hker q w₀ hLip₁ hLip₂ hw₁0 hw₂0
    hx₁ hx₂

end EuclideanMatrixSpecializations
end Papers.arxiv_2606_23198
end
end
