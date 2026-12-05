

/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Krishan Kumar, Ishan Bajaj, "A Cubic
   Underestimator for Deterministic Global Optimization", arXiv:2610.33836,
   https://arxiv.org/abs/2610.33836. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.DomainTaylor
public import PaperLib.Optimization.EdgeConcave

import Mathlib.Analysis.Calculus.Deriv.Pow
import TauCeti.Analysis.Calculus.Gradient

/-!
# Cubic Underestimator and Edge-Concavity Analysis (`arxiv-2610.33836`)

Formalization of Sections 2–3 of Krishan Kumar and Ishan Bajaj,
*A Cubic Underestimator for Deterministic Global Optimization* (`arXiv:2610.33836`):

1. **Coordinate gradient and Hessian bridges**: component evaluation of `gradientWithin`,
   second-order Fréchet derivative identification of `TauCeti.hessianMatrixWithin`, and
   equivalence between `TauCeti.HasLipschitzHessianOn` and the `ℓ²` operator-norm Lipschitz
   condition on `TauCeti.hessianMatrixWithin`.
2. **Convex-box second-order Taylor bounds**: quadratic gradient and cubic remainder estimates
   on any strict `Optimization.Hyperbox` under `TauCeti.HasLipschitzHessianOn`.
3. **Cubic underestimator and overestimator**: `Optimization.cubicUnderestimator` and
   `Optimization.cubicOverestimator`, self-evaluation, continuity, ordering, set congruence,
   subset invariance, global `gradient`/`TauCeti.hessianOperator` formulas, remainder
   decompositions, validity inequalities, and cubic error bounds.
4. **Edge-concavity characterization and counterexample**: `Optimization.maxDiagHessianWithin`,
   `Optimization.paperEdgeConcaveThetaThreshold`, a general refutation whenever a diagonal Hessian
   entry at the expansion point is positive, an explicit counterexample on `[-1, 1]^2` refuting the
   sufficient condition of Section 3, and the sharp necessary and sufficient equivalence for
   edge-concavity of `Optimization.cubicUnderestimator`.
5. **Vertex minimization**: attainment and finite vertex-minimum bounds for edge-concave cubic
   underestimators.

## Main declarations

- Coordinate bridges: `Optimization.gradientWithin_apply`,
  `Optimization.hessianMatrixWithin_apply_eq_fderivWithin`,
  `Optimization.hasLipschitzHessianOn_of_l2OpNorm_hessianMatrixWithin`,
  `Optimization.l2OpNorm_hessianMatrixWithin_sub_le`,
  `Optimization.hasLipschitzHessianOn_iff_l2OpNorm_hessianMatrixWithin`.
- Second-order Taylor bounds: `Optimization.cubic_taylor_grad_bound`,
  `Optimization.cubic_taylor_remainder_bound`.
- Cubic estimators and validity: `Optimization.cubicUnderestimator`,
  `Optimization.cubicOverestimator`, `Optimization.cubicUnderestimator_def`,
  `Optimization.cubicOverestimator_def`, `Optimization.cubicUnderestimator_self`,
  `Optimization.cubicOverestimator_self`, `Optimization.continuous_cubicUnderestimator`,
  `Optimization.continuous_cubicOverestimator`,
  `Optimization.cubicUnderestimator_le_cubicOverestimator`,
  `Optimization.cubicUnderestimator_congr_set`, `Optimization.cubicOverestimator_congr_set`,
  `Optimization.cubicUnderestimator_eq_of_subset`, `Optimization.cubicOverestimator_eq_of_subset`,
  `Optimization.cubicUnderestimator_univ`, `Optimization.cubicOverestimator_univ`,
  `Optimization.cubicUnderestimator_eq_global`, `Optimization.cubicOverestimator_eq_global`,
  `Optimization.f_sub_cubicUnderestimator_eq`, `Optimization.cubicOverestimator_sub_f_eq`,
  `Optimization.cubicUnderestimator_le`, `Optimization.le_cubicOverestimator`,
  `Optimization.cubicUnderestimator_le_and_le_over`,
  `Optimization.f_sub_cubicUnderestimator_bounds`,
  `Optimization.cubicOverestimator_sub_f_bounds`,
  `Optimization.abs_f_sub_cubicUnderestimator_le`,
  `Optimization.abs_cubicOverestimator_sub_f_le`.
- Edge-concavity and vertex minimum: `Optimization.maxDiagHessianWithin`,
  `Optimization.maxDiagHessianWithin_def`,
  `Optimization.hessianMatrixWithin_diag_le_maxDiagHessianWithin`,
  `Optimization.le_maxDiagHessianWithin_iff`, `Optimization.maxDiagHessianWithin_le_iff`,
  `Optimization.paperEdgeConcaveThetaThreshold`,
  `Optimization.paperEdgeConcaveThetaThreshold_def`,
  `Optimization.isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos`,
  `Optimization.isEdgeConcaveOn_cubicUnderestimator_of_maxDiag_nonpos`,
  `Optimization.not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag`,
  `Optimization.cubicUnderestimator_isEdgeConcaveOn_iff`,
  `Optimization.not_thm_edgeconcavity_counterexample`,
  `Optimization.not_thm_edgeconcavity_forall`,
  `Optimization.cubicUnderestimator_exists_isMinOn_vertex`,
  `Optimization.cubicUnderestimator_sInf_eq_inf'_vertex`,
  `Optimization.cubicUnderestimator_vertex_inf'_le`,
  `Optimization.cubicUnderestimator_vertex_inf'_le_sInf`.

## Source correspondence

From `Main_format.tex`:
- `\label{eq:Grad}`: `Optimization.gradientWithin_apply`.
- `\label{eq:Hessian}`: `Optimization.hessianMatrixWithin_apply_eq_fderivWithin`.
- `\label{ass:lipschitz}`: `Optimization.hasLipschitzHessianOn_of_l2OpNorm_hessianMatrixWithin`,
  `Optimization.l2OpNorm_hessianMatrixWithin_sub_le`,
  `Optimization.hasLipschitzHessianOn_iff_l2OpNorm_hessianMatrixWithin`.
- `\label{lem:taylor}`, `\label{eq:taylorbound}`:
  `Optimization.cubic_taylor_grad_bound`, `Optimization.cubic_taylor_remainder_bound`.
- `\label{def:undover}`, `\label{eq:over}`:
  `Optimization.cubicUnderestimator`, `Optimization.cubicOverestimator`.
- `\label{thm:under}`: `Optimization.cubicUnderestimator_le`,
  `Optimization.le_cubicOverestimator`, `Optimization.cubicUnderestimator_le_and_le_over`.
- `\label{thm:edgeconcavity}`, `\label{eq:theta-condition}`:
  `Optimization.maxDiagHessianWithin`, `Optimization.paperEdgeConcaveThetaThreshold`,
  `Optimization.not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag`,
  `Optimization.not_thm_edgeconcavity_counterexample`,
  `Optimization.cubicUnderestimator_isEdgeConcaveOn_iff`.
- Remark 1 (vertex minimum of edge-concave cubic underestimators):
  `Optimization.cubicUnderestimator_exists_isMinOn_vertex`,
  `Optimization.cubicUnderestimator_sInf_eq_inf'_vertex`,
  `Optimization.cubicUnderestimator_vertex_inf'_le`.

## Formalization Notes

- **Section 3**: The stated sufficient
  condition `Θ ≥ max { L, (3 / 5) * max_i (∂²f / ∂x_i²)(x) / ω(P) }` does not guarantee
  edge-concavity of `m_x` on `P`. Along any coordinate direction `e_i` passing through `x ∈ P`,
  the slice `t ↦ m_x(x + t e_i)` has leading quadratic term `(1 / 2) * (∂²f / ∂x_i²)(x) * t ^ 2`
  while the cubic term `-(Θ / 6) * |t| ^ 3` is higher order at `t = 0`. Hence whenever
  `(∂²f / ∂x_i²)(x) > 0` on a strict box `P`, `m_x` fails coordinatewise concavity near `x` for
  every `Θ ≥ 0` (`Optimization.not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag`). In the
  proof in `Main_format.tex`, passing from the first-order concavity inequality to
  `\label{ec2}` replaces `-(\Theta / 6) ‖y + t_2 e_i - x‖^3` and
  `-(\Theta / 2) ‖y + t_2 e_i - x‖ (y_i + t_2 - x_i)(t_1 - t_2)` by positive upper bounds rather
  than lower bounds. A concrete counterexample on `P = [-1, 1]^2` with
  `f(y) = y_0 ^ 2 + y_0 ^ 3 / 6`, `L = 1`, and `x = (0, 0)` gives threshold `1` yet fails
  edge-concavity for every `Θ ≥ 1` (`Optimization.not_thm_edgeconcavity_counterexample`). Under
  `P.IsStrict`, `x ∈ P`, and `0 ≤ Θ`, `m_x` is edge-concave on `P` if and only if
  `∀ i, (∂²f / ∂x_i²)(x) ≤ 0` (`Optimization.cubicUnderestimator_isEdgeConcaveOn_iff`).
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped InnerProductSpace RealInnerProductSpace

namespace Optimization

/-! ### Coordinate Bridges and Lipschitz-Hessian Equivalence -/

section CoordinateBridges

/-- Coordinate evaluation of the domain-restricted gradient `gradientWithin f s x` in the `i`-th
standard basis direction. -/
@[simp, grind =]
theorem gradientWithin_apply {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    gradientWithin f s x i = fderivWithin ℝ f s x (EuclideanSpace.single i 1) := by
  simp [← inner_gradientWithin_left, EuclideanSpace.inner_single_right]

/-- Entry evaluation of `TauCeti.hessianMatrixWithin` as the iterated domain Fréchet derivative at
any point of unique differentiability within `s`. -/
theorem hessianMatrixWithin_apply_eq_fderivWithin {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hxs : UniqueDiffWithinAt ℝ s x) (i j : Fin n) :
    TauCeti.hessianMatrixWithin f s x i j =
      fderivWithin ℝ (fderivWithin ℝ f s) s x
        (EuclideanSpace.single j 1) (EuclideanSpace.single i 1) := by
  rw [TauCeti.hessianMatrixWithin_apply, TauCeti.inner_hessianOperatorWithin_left hxs]

section L2OperatorNorm

open scoped Matrix.Norms.L2Operator

/-- Equivalence bridge from the spectral (`ℓ²`) operator-norm Lipschitz condition on
`TauCeti.hessianMatrixWithin` to `TauCeti.HasLipschitzHessianOn`. -/
theorem hasLipschitzHessianOn_of_l2OpNorm_hessianMatrixWithin {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hL : 0 ≤ L) (hf : ContDiffOn ℝ 2 f s)
    (hlip : ∀ x ∈ s, ∀ y ∈ s,
      ‖TauCeti.hessianMatrixWithin f s x - TauCeti.hessianMatrixWithin f s y‖ ≤ L * ‖x - y‖) :
    TauCeti.HasLipschitzHessianOn L f s := by
  refine ⟨hL, hf, fun x hx y hy ↦ ?_⟩
  rw [TauCeti.norm_hessianOperatorWithin_sub_eq_l2OpNorm]
  exact hlip x hx y hy

/-- Spectral (`ℓ²`) operator-norm Lipschitz bound on `TauCeti.hessianMatrixWithin` implied by
`TauCeti.HasLipschitzHessianOn`. -/
theorem l2OpNorm_hessianMatrixWithin_sub_le {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    (hLip : TauCeti.HasLipschitzHessianOn L f s) {x y : EuclideanSpace ℝ (Fin n)}
    (hx : x ∈ s) (hy : y ∈ s) :
    ‖TauCeti.hessianMatrixWithin f s x - TauCeti.hessianMatrixWithin f s y‖ ≤ L * ‖x - y‖ := by
  rw [← TauCeti.norm_hessianOperatorWithin_sub_eq_l2OpNorm]
  exact hLip.lipschitz_hessian hx hy

/-- Equivalence between `TauCeti.HasLipschitzHessianOn L f s` and the spectral (`ℓ²`) operator-norm
Lipschitz condition on `TauCeti.hessianMatrixWithin`. -/
theorem hasLipschitzHessianOn_iff_l2OpNorm_hessianMatrixWithin {n : ℕ} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))} :
    TauCeti.HasLipschitzHessianOn L f s ↔
      0 ≤ L ∧ ContDiffOn ℝ 2 f s ∧
        ∀ x ∈ s, ∀ y ∈ s,
          ‖TauCeti.hessianMatrixWithin f s x - TauCeti.hessianMatrixWithin f s y‖ ≤
            L * ‖x - y‖ :=
  ⟨fun h ↦ ⟨h.nonneg, h.contDiffOn, fun _ hx _ hy ↦ l2OpNorm_hessianMatrixWithin_sub_le h hx hy⟩,
    fun ⟨hL, hf, hlip⟩ ↦ hasLipschitzHessianOn_of_l2OpNorm_hessianMatrixWithin hL hf hlip⟩

end L2OperatorNorm

end CoordinateBridges

/-! ### Convex-Box Second-Order Taylor Bounds -/

section TaylorBounds

/-- Quadratic Taylor bound on the gradient increment over a strict hyperbox `P` for a function
with `L`-Lipschitz Hessian on `P`. -/
theorem cubic_taylor_grad_bound {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    ‖gradientWithin f P y - gradientWithin f P x -
        TauCeti.hessianOperatorWithin f P x (y - x)‖ ≤ (L / 2) * ‖y - x‖ ^ 2 :=
  hLip.norm_gradientWithin_sub_sub_hessianWithin_le P.convex (P.uniqueDiffOn hP) hx hy

/-- Cubic bound on the second-order Taylor remainder over a strict hyperbox `P` for a function
with `L`-Lipschitz Hessian on `P`. -/
theorem cubic_taylor_remainder_bound {n : ℕ} {P : Hyperbox n} {L : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    |f y - f x - ⟪gradientWithin f P x, y - x⟫_ℝ -
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f P x (y - x), y - x⟫_ℝ| ≤
      (L / 6) * ‖y - x‖ ^ 3 :=
  hLip.abs_sub_taylor2Within_le P.convex (P.uniqueDiffOn hP) hx hy

end TaylorBounds

/-! ### Cubic Underestimator, Overestimator, Validity, and Error Bounds -/

section Estimators

/-- Cubic underestimator of `f` centered at `x` relative to domain `s` with cubic parameter
`Θ : ℝ`. -/
def cubicUnderestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪gradientWithin f s x, y - x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ -
    (Θ / 6) * ‖y - x‖ ^ 3

/-- Cubic overestimator of `f` centered at `x` relative to domain `s` with cubic parameter
`Θ : ℝ`. -/
def cubicOverestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) : ℝ :=
  f x + ⟪gradientWithin f s x, y - x⟫_ℝ +
    (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ +
    (Θ / 6) * ‖y - x‖ ^ 3

/-- Definitional unfolding of `Optimization.cubicUnderestimator`. -/
theorem cubicUnderestimator_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f s Θ x y =
      f x + ⟪gradientWithin f s x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ -
        (Θ / 6) * ‖y - x‖ ^ 3 := rfl

/-- Definitional unfolding of `Optimization.cubicOverestimator`. -/
theorem cubicOverestimator_def {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f s Θ x y =
      f x + ⟪gradientWithin f s x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ +
        (Θ / 6) * ‖y - x‖ ^ 3 := rfl

@[simp, grind =]
theorem cubicUnderestimator_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f s Θ x x = f x := by
  simp [cubicUnderestimator_def]

@[simp, grind =]
theorem cubicOverestimator_self {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f s Θ x x = f x := by
  simp [cubicOverestimator_def]

/-- Continuity of `y ↦ cubicUnderestimator f s Θ x y`. -/
theorem continuous_cubicUnderestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (cubicUnderestimator f s Θ x) := by
  change Continuous fun y ↦ cubicUnderestimator f s Θ x y
  simp only [cubicUnderestimator_def]
  fun_prop

/-- Continuity of `y ↦ cubicOverestimator f s Θ x y`. -/
theorem continuous_cubicOverestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    Continuous (cubicOverestimator f s Θ x) := by
  change Continuous fun y ↦ cubicOverestimator f s Θ x y
  simp only [cubicOverestimator_def]
  fun_prop

/-- Ordering between the cubic underestimator and overestimator when `0 ≤ Θ`. -/
theorem cubicUnderestimator_le_cubicOverestimator {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) {Θ : ℝ} (hΘ : 0 ≤ Θ)
    (x y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f s Θ x y ≤ cubicOverestimator f s Θ x y := by
  rw [cubicUnderestimator_def, cubicOverestimator_def]
  have hnonneg : 0 ≤ (Θ / 6) * ‖y - x‖ ^ 3 := by positivity
  linarith

private lemma gradient_and_hessianWithin_congr_set {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (h : s =ᶠ[𝓝 x] t) :
    gradientWithin f s x = gradientWithin f t x ∧
      TauCeti.hessianOperatorWithin f s x = TauCeti.hessianOperatorWithin f t x := by
  have hgrad_ev : gradientWithin f s =ᶠ[𝓝 x] gradientWithin f t :=
    (fderivWithin_eventually_congr_set (𝕜 := ℝ) (f := f) h).mono fun z hz ↦ by
      dsimp [gradientWithin]
      rw [hz]
  refine ⟨hgrad_ev.eq_of_nhds, ?_⟩
  rw [TauCeti.hessianOperatorWithin_def, TauCeti.hessianOperatorWithin_def,
    (hgrad_ev.filter_mono nhdsWithin_le_nhds).fderivWithin_eq hgrad_ev.eq_of_nhds,
    fderivWithin_congr_set h]

private lemma gradient_and_hessianWithin_eq_of_subset {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hx : x ∈ t) :
    gradientWithin f t x = gradientWithin f s x ∧
      TauCeti.hessianOperatorWithin f t x = TauCeti.hessianOperatorWithin f s x := by
  have hgrad_eq : ∀ w ∈ t, gradientWithin f t w = gradientWithin f s w := fun w hw ↦ by
    rw [gradientWithin, gradientWithin, fderivWithin_subset hts (ht w hw)
      ((hf w (hts hw)).differentiableWithinAt (by norm_num))]
  have hfd_s : HasFDerivWithinAt (gradientWithin f s) (TauCeti.hessianOperatorWithin f s x) s
      x := by
    have hfd2 : DifferentiableWithinAt ℝ (fderivWithin ℝ f s) s x :=
      ((hf x (hts hx)).fderivWithin_right hs (by norm_num) (hts hx)).differentiableWithinAt
        one_ne_zero
    have hcomp := (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)))
      |>.symm.toContinuousLinearEquiv.differentiableAt.comp_differentiableWithinAt x hfd2
    have hfd_g : HasFDerivWithinAt (gradientWithin f s)
        (fderivWithin ℝ (gradientWithin f s) s x) s x := hcomp.hasFDerivWithinAt
    rwa [← TauCeti.hessianOperatorWithin_def] at hfd_g
  refine ⟨hgrad_eq x hx, ?_⟩
  have hfd_t := (hfd_s.mono hts).congr hgrad_eq (hgrad_eq x hx)
  rw [TauCeti.hessianOperatorWithin_def, hfd_t.fderivWithin (ht x hx)]

/-- Local set congruence for `Optimization.cubicUnderestimator`. -/
theorem cubicUnderestimator_congr_set {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (h : s =ᶠ[𝓝 x] t)
    (Θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f s Θ x y = cubicUnderestimator f t Θ x y := by
  obtain ⟨hg, hh⟩ := gradient_and_hessianWithin_congr_set f h
  rw [cubicUnderestimator_def, cubicUnderestimator_def, hg, hh]

/-- Local set congruence for `Optimization.cubicOverestimator`. -/
theorem cubicOverestimator_congr_set {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)} (h : s =ᶠ[𝓝 x] t)
    (Θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f s Θ x y = cubicOverestimator f t Θ x y := by
  obtain ⟨hg, hh⟩ := gradient_and_hessianWithin_congr_set f h
  rw [cubicOverestimator_def, cubicOverestimator_def, hg, hh]

/-- Subset invariance of `Optimization.cubicUnderestimator` for `C²` functions on `UniqueDiffOn`
sets. -/
theorem cubicUnderestimator_eq_of_subset {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hx : x ∈ t) (Θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f t Θ x y = cubicUnderestimator f s Θ x y := by
  obtain ⟨hg, hh⟩ := gradient_and_hessianWithin_eq_of_subset hts ht hs hf hx
  rw [cubicUnderestimator_def, cubicUnderestimator_def, hg, hh]

/-- Subset invariance of `Optimization.cubicOverestimator` for `C²` functions on `UniqueDiffOn`
sets. -/
theorem cubicOverestimator_eq_of_subset {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s t : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hts : t ⊆ s) (ht : UniqueDiffOn ℝ t) (hs : UniqueDiffOn ℝ s)
    (hf : ContDiffOn ℝ 2 f s) (hx : x ∈ t) (Θ : ℝ) (y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f t Θ x y = cubicOverestimator f s Θ x y := by
  obtain ⟨hg, hh⟩ := gradient_and_hessianWithin_eq_of_subset hts ht hs hf hx
  rw [cubicOverestimator_def, cubicOverestimator_def, hg, hh]

@[simp]
theorem cubicUnderestimator_univ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f Set.univ Θ x y =
      f x + ⟪gradient f x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ -
        (Θ / 6) * ‖y - x‖ ^ 3 := by
  rw [cubicUnderestimator_def, gradientWithin_univ, TauCeti.hessianOperatorWithin_univ]

@[simp]
theorem cubicOverestimator_univ {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f Set.univ Θ x y =
      f x + ⟪gradient f x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ +
        (Θ / 6) * ‖y - x‖ ^ 3 := by
  rw [cubicOverestimator_def, gradientWithin_univ, TauCeti.hessianOperatorWithin_univ]

/-- Global `gradient`/`TauCeti.hessianOperator` representation of `cubicUnderestimator` when `f`
is `C²` at `x ∈ s` on a `UniqueDiffOn` set `s`. -/
theorem cubicUnderestimator_eq_global {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (Θ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    cubicUnderestimator f s Θ x y =
      f x + ⟪gradient f x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ -
        (Θ / 6) * ‖y - x‖ ^ 3 := by
  rw [cubicUnderestimator_def,
    TauCeti.gradientWithin_eq_gradient (hf.differentiableAt (by norm_num)) (hs x hx),
    TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf hs hx]

/-- Global `gradient`/`TauCeti.hessianOperator` representation of `cubicOverestimator` when `f`
is `C²` at `x ∈ s` on a `UniqueDiffOn` set `s`. -/
theorem cubicOverestimator_eq_global {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {s : Set (EuclideanSpace ℝ (Fin n))} {x : EuclideanSpace ℝ (Fin n)}
    (hf : ContDiffAt ℝ 2 f x) (hs : UniqueDiffOn ℝ s) (hx : x ∈ s) (Θ : ℝ)
    (y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f s Θ x y =
      f x + ⟪gradient f x, y - x⟫_ℝ +
        (1 / 2 : ℝ) * ⟪TauCeti.hessianOperator f x (y - x), y - x⟫_ℝ +
        (Θ / 6) * ‖y - x‖ ^ 3 := by
  rw [cubicOverestimator_def,
    TauCeti.gradientWithin_eq_gradient (hf.differentiableAt (by norm_num)) (hs x hx),
    TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf hs hx]

/-- Exact Taylor-remainder decomposition of `f y - cubicUnderestimator f s Θ x y`. -/
theorem f_sub_cubicUnderestimator_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    f y - cubicUnderestimator f s Θ x y =
      (f y - f x - ⟪gradientWithin f s x, y - x⟫_ℝ -
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ) +
        (Θ / 6) * ‖y - x‖ ^ 3 := by
  rw [cubicUnderestimator_def]; ring

/-- Exact Taylor-remainder decomposition of `cubicOverestimator f s Θ x y - f y`. -/
theorem cubicOverestimator_sub_f_eq {n : ℕ} (f : EuclideanSpace ℝ (Fin n) → ℝ)
    (s : Set (EuclideanSpace ℝ (Fin n))) (Θ : ℝ) (x y : EuclideanSpace ℝ (Fin n)) :
    cubicOverestimator f s Θ x y - f y =
      (Θ / 6) * ‖y - x‖ ^ 3 -
        (f y - f x - ⟪gradientWithin f s x, y - x⟫_ℝ -
          (1 / 2 : ℝ) * ⟪TauCeti.hessianOperatorWithin f s x (y - x), y - x⟫_ℝ) := by
  rw [cubicOverestimator_def]; ring

/-- Validity of `Optimization.cubicUnderestimator`: for `Θ ≥ L`, `m_x(y) ≤ f(y)` on a strict
hyperbox `P`. -/
theorem cubicUnderestimator_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    cubicUnderestimator f P Θ x y ≤ f y := by
  have hrem := abs_le.mp (cubic_taylor_remainder_bound hP hLip hx hy)
  have hcubic : (L / 6) * ‖y - x‖ ^ 3 ≤ (Θ / 6) * ‖y - x‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hΘ (by norm_num))
      (pow_nonneg (norm_nonneg _) 3)
  rw [cubicUnderestimator_def]
  linarith [hrem.1]

/-- Validity of `Optimization.cubicOverestimator`: for `Θ ≥ L`, `f(y) ≤ M_x(y)` on a strict
hyperbox `P`. -/
theorem le_cubicOverestimator {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    f y ≤ cubicOverestimator f P Θ x y := by
  have hrem := abs_le.mp (cubic_taylor_remainder_bound hP hLip hx hy)
  have hcubic : (L / 6) * ‖y - x‖ ^ 3 ≤ (Θ / 6) * ‖y - x‖ ^ 3 :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hΘ (by norm_num))
      (pow_nonneg (norm_nonneg _) 3)
  rw [cubicOverestimator_def]
  linarith [hrem.2]

/-- Combined enclosure validity of the cubic underestimator and overestimator on a strict
hyperbox `P` for `Θ ≥ L`. -/
theorem cubicUnderestimator_le_and_le_over {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    cubicUnderestimator f P Θ x y ≤ f y ∧ f y ≤ cubicOverestimator f P Θ x y :=
  ⟨cubicUnderestimator_le hP hLip hΘ hx hy, le_cubicOverestimator hP hLip hΘ hx hy⟩

/-- Pointwise two-sided cubic error bounds for `f y - cubicUnderestimator f P Θ x y`. -/
theorem f_sub_cubicUnderestimator_bounds {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    0 ≤ f y - cubicUnderestimator f P Θ x y ∧
      f y - cubicUnderestimator f P Θ x y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3 := by
  have hrem := abs_le.mp (cubic_taylor_remainder_bound hP hLip hx hy)
  refine ⟨sub_nonneg.mpr (cubicUnderestimator_le hP hLip hΘ hx hy), ?_⟩
  rw [f_sub_cubicUnderestimator_eq]
  linarith [hrem.2]

/-- Pointwise two-sided cubic error bounds for `cubicOverestimator f P Θ x y - f y`. -/
theorem cubicOverestimator_sub_f_bounds {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    0 ≤ cubicOverestimator f P Θ x y - f y ∧
      cubicOverestimator f P Θ x y - f y ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3 := by
  have hrem := abs_le.mp (cubic_taylor_remainder_bound hP hLip hx hy)
  refine ⟨sub_nonneg.mpr (le_cubicOverestimator hP hLip hΘ hx hy), ?_⟩
  rw [cubicOverestimator_sub_f_eq]
  linarith [hrem.1]

/-- Absolute cubic error bound
`|f y - cubicUnderestimator f P Θ x y| ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3`. -/
theorem abs_f_sub_cubicUnderestimator_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    |f y - cubicUnderestimator f P Θ x y| ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3 := by
  have hb := f_sub_cubicUnderestimator_bounds hP hLip hΘ hx hy
  rw [abs_of_nonneg hb.1]
  exact hb.2

/-- Absolute cubic error bound
`|cubicOverestimator f P Θ x y - f y| ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3`. -/
theorem abs_cubicOverestimator_sub_f_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P) :
    |cubicOverestimator f P Θ x y - f y| ≤ ((L + Θ) / 6) * ‖y - x‖ ^ 3 := by
  have hb := cubicOverestimator_sub_f_bounds hP hLip hΘ hx hy
  rw [abs_of_nonneg hb.1]
  exact hb.2

end Estimators

/-! ### Edge-Concavity Analysis, Counterexample, and Sharp Characterization -/

section EdgeConcavityAnalysis

/-- Maximum diagonal entry of `TauCeti.hessianMatrixWithin f s x` in positive dimension
`[NeZero n]`. -/
def maxDiagHessianWithin {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ TauCeti.hessianMatrixWithin f s x i i

/-- Definitional unfolding of `Optimization.maxDiagHessianWithin`. -/
theorem maxDiagHessianWithin_def {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) :
    maxDiagHessianWithin f s x =
      Finset.univ.sup' Finset.univ_nonempty fun i ↦ TauCeti.hessianMatrixWithin f s x i i := rfl

/-- Every diagonal entry of `TauCeti.hessianMatrixWithin f s x` is at most
`maxDiagHessianWithin f s x`. -/
theorem hessianMatrixWithin_diag_le_maxDiagHessianWithin {n : ℕ} [NeZero n]
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (s : Set (EuclideanSpace ℝ (Fin n)))
    (x : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    TauCeti.hessianMatrixWithin f s x i i ≤ maxDiagHessianWithin f s x :=
  Finset.le_sup' (fun j ↦ TauCeti.hessianMatrixWithin f s x j j) (Finset.mem_univ i)

/-- Lower-bound characterization of `Optimization.maxDiagHessianWithin`. -/
theorem le_maxDiagHessianWithin_iff {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    c ≤ maxDiagHessianWithin f s x ↔
      ∃ i : Fin n, c ≤ TauCeti.hessianMatrixWithin f s x i i := by
  simp [maxDiagHessianWithin_def]

/-- Upper-bound characterization of `Optimization.maxDiagHessianWithin`. -/
theorem maxDiagHessianWithin_le_iff {n : ℕ} [NeZero n]
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {s : Set (EuclideanSpace ℝ (Fin n))}
    {x : EuclideanSpace ℝ (Fin n)} {c : ℝ} :
    maxDiagHessianWithin f s x ≤ c ↔
      ∀ i : Fin n, TauCeti.hessianMatrixWithin f s x i i ≤ c := by
  simp [maxDiagHessianWithin_def]

/-- Candidate threshold `max L ((3 / 5) * maxDiagHessianWithin f P x / diam(P))` in positive
dimension `[NeZero n]`. -/
def paperEdgeConcaveThetaThreshold {n : ℕ} [NeZero n] (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n)
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  max L ((3 / 5 : ℝ) * (maxDiagHessianWithin f P x /
    Metric.diam (P : Set (EuclideanSpace ℝ (Fin n)))))

/-- Definitional unfolding of `Optimization.paperEdgeConcaveThetaThreshold`. -/
theorem paperEdgeConcaveThetaThreshold_def {n : ℕ} [NeZero n] (L : ℝ)
    (f : EuclideanSpace ℝ (Fin n) → ℝ) (P : Hyperbox n)
    (x : EuclideanSpace ℝ (Fin n)) :
    paperEdgeConcaveThetaThreshold L f P x =
      max L ((3 / 5 : ℝ) * (maxDiagHessianWithin f P x /
        Metric.diam (P : Set (EuclideanSpace ℝ (Fin n))))) := rfl

private lemma toLp_update_sub_eq_add_smul {n : ℕ} (y x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) :
    WithLp.toLp 2 (Function.update y.ofLp i t) - x =
      (WithLp.toLp 2 (Function.update y.ofLp i (0 : ℝ)) - x) +
        t • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j
  simp only [PiLp.sub_apply, PiLp.add_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp; ring
  · simp [hj]

private lemma toLp_update_self_sub_eq_smul {n : ℕ} (x : EuclideanSpace ℝ (Fin n))
    (i : Fin n) (t : ℝ) :
    WithLp.toLp 2 (Function.update x.ofLp i t) - x =
      (t - x i) • EuclideanSpace.single i (1 : ℝ) := by
  classical
  ext j
  simp only [PiLp.sub_apply, PiLp.smul_apply, PiLp.single_apply, smul_eq_mul]
  by_cases hj : j = i
  · subst hj; simp
  · simp [hj]

/-- Sufficient condition for edge-concavity of `Optimization.cubicUnderestimator`: if `0 ≤ Θ`
and every diagonal entry of `TauCeti.hessianMatrixWithin f P x` is nonpositive, then
`cubicUnderestimator f P Θ x` is edge-concave on `P`. -/
theorem isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos {n : ℕ}
    {P : Hyperbox n} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΘ : 0 ≤ Θ)
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ x) := by
  let g := gradientWithin f P x
  let H := TauCeti.hessianOperatorWithin f P x
  have haff : IsEdgeConcaveOn P.lower P.upper (fun y ↦ (f x - ⟪g, x⟫_ℝ) + ⟪g, y⟫_ℝ) :=
    isEdgeConcaveOn_affine P.lower P.upper (f x - ⟪g, x⟫_ℝ) g
  have hcub : IsEdgeConcaveOn P.lower P.upper (fun y ↦ (Θ / 6) * (-‖y - x‖ ^ 3)) :=
    (isEdgeConcaveOn_neg_norm_cube P.lower P.upper x).smul_nonneg (by positivity)
  have hquad : IsEdgeConcaveOn P.lower P.upper
      (fun y ↦ (1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ) := by
    rw [isEdgeConcaveOn_iff]
    intro y _ i
    refine ⟨convex_Icc _ _, fun s _ t _ α β hα hβ hαβ ↦ ?_⟩
    let v : EuclideanSpace ℝ (Fin n) :=
      WithLp.toLp 2 (Function.update y.ofLp i (0 : ℝ)) - x
    let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
    have hform : ∀ r : ℝ,
        (1 / 2 : ℝ) * ⟪H (WithLp.toLp 2 (Function.update y.ofLp i r) - x),
            WithLp.toLp 2 (Function.update y.ofLp i r) - x⟫_ℝ =
          (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ +
            ((1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ)) * r +
            ((1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i) * r ^ 2 := fun r ↦ by
      rw [toLp_update_sub_eq_add_smul y x i r, map_add, map_smul, inner_add_left,
        inner_add_right, inner_add_right, real_inner_smul_left, real_inner_smul_right,
        real_inner_smul_left, real_inner_smul_right, TauCeti.hessianMatrixWithin_apply]
      ring
    simp only [smul_eq_mul, hform]
    have hlin : α * ((1 / 2 : ℝ) * ⟪H v, v⟫_ℝ +
          ((1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ)) * s) +
        β * ((1 / 2 : ℝ) * ⟪H v, v⟫_ℝ +
          ((1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ)) * t) =
        (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ +
          ((1 / 2 : ℝ) * (⟪H v, e⟫_ℝ + ⟪H e, v⟫_ℝ)) * (α * s + β * t) := by
      linear_combination (1 / 2 : ℝ) * ⟪H v, v⟫_ℝ * hαβ
    have hsq : α * s ^ 2 + β * t ^ 2 - (α * s + β * t) ^ 2 = α * β * (s - t) ^ 2 := by
      calc α * s ^ 2 + β * t ^ 2 - (α * s + β * t) ^ 2
          = α * (α + β) * s ^ 2 + β * (α + β) * t ^ 2 - (α * s + β * t) ^ 2 := by
            rw [hαβ, mul_one, mul_one]
        _ = α * β * (s - t) ^ 2 := by ring
    have hquad_le : α * (((1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i) * s ^ 2) +
        β * (((1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i) * t ^ 2) ≤
        ((1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i) * (α * s + β * t) ^ 2 := by
      have hdiff_nn : 0 ≤ α * β * (s - t) ^ 2 := mul_nonneg (mul_nonneg hα hβ) (sq_nonneg _)
      have hai : (1 / 2 : ℝ) * TauCeti.hessianMatrixWithin f P x i i ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by norm_num) (hdiag i)
      nlinarith [hsq, mul_nonpos_of_nonpos_of_nonneg hai hdiff_nn]
    linarith
  have heq : cubicUnderestimator f P Θ x =
      fun y ↦ ((f x - ⟪g, x⟫_ℝ) + ⟪g, y⟫_ℝ) +
        ((1 / 2 : ℝ) * ⟪H (y - x), y - x⟫_ℝ + (Θ / 6) * (-‖y - x‖ ^ 3)) := by
    ext y
    rw [cubicUnderestimator_def, inner_sub_right]
    ring
  rw [heq]
  exact haff.add (hquad.add hcub)

/-- Maximum-diagonal form of `isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos`. -/
theorem isEdgeConcaveOn_cubicUnderestimator_of_maxDiag_nonpos {n : ℕ} [NeZero n]
    {P : Hyperbox n} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hΘ : 0 ≤ Θ)
    (hmax : maxDiagHessianWithin f P x ≤ 0) :
    IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ x) :=
  isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos hΘ (maxDiagHessianWithin_le_iff.mp hmax)

/-- Necessary failure of edge-concavity whenever some diagonal entry of
`TauCeti.hessianMatrixWithin f P x` is strictly positive on a strict hyperbox `P`. -/
theorem not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag {n : ℕ}
    {P : Hyperbox n} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hP : P.IsStrict) (hx : x ∈ P) (hΘ : 0 ≤ Θ)
    (hpos : ∃ i : Fin n, 0 < TauCeti.hessianMatrixWithin f P x i i) :
    ¬ IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ x) := by
  intro hEC
  obtain ⟨i, hai⟩ := hpos
  let a : ℝ := TauCeti.hessianMatrixWithin f P x i i
  have ha : 0 < a := hai
  have hxi : x i ∈ Icc (P.lower i) (P.upper i) := mem_hyperbox_iff.mp hx i
  have hlt : P.lower i < P.upper i := (Hyperbox.isStrict_iff.mp hP) i
  have hΘ1 : 0 < Θ + 1 := by linarith
  have hex : ∃ (σ s : ℝ), |σ| = 1 ∧ 0 < s ∧
      x i + σ * s ∈ Icc (P.lower i) (P.upper i) ∧ s ≤ a / (Θ + 1) := by
    rcases lt_or_ge (x i) (P.upper i) with hxu | hux
    · let s : ℝ := min (P.upper i - x i) (a / (Θ + 1))
      refine ⟨1, s, by norm_num, lt_min (sub_pos.mpr hxu) (div_pos ha hΘ1),
        ⟨by linarith [hxi.1, lt_min (sub_pos.mpr hxu) (div_pos ha hΘ1)],
         by linarith [min_le_left (P.upper i - x i) (a / (Θ + 1))]⟩,
        min_le_right _ _⟩
    · have hlx : P.lower i < x i := lt_of_lt_of_le hlt hux
      let s : ℝ := min (x i - P.lower i) (a / (Θ + 1))
      refine ⟨-1, s, by norm_num, lt_min (sub_pos.mpr hlx) (div_pos ha hΘ1),
        ⟨by linarith [min_le_left (x i - P.lower i) (a / (Θ + 1))],
         by linarith [hxi.2, lt_min (sub_pos.mpr hlx) (div_pos ha hΘ1)]⟩,
        min_le_right _ _⟩
  obtain ⟨σ, s, hσ_abs, hs_pos, hs_mem, hs_le⟩ := hex
  have hσ_sq : σ ^ 2 = 1 := by nlinarith [sq_abs σ, hσ_abs]
  have hconc := ((isEdgeConcaveOn_iff.mp hEC) x hx i).2 hxi hs_mem
    (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
  let e : EuclideanSpace ℝ (Fin n) := EuclideanSpace.single i (1 : ℝ)
  have he_norm : ‖e‖ = 1 := by simp [e]
  have hslice : ∀ r : ℝ,
      cubicUnderestimator f P Θ x (WithLp.toLp 2 (Function.update x.ofLp i (x i + r))) =
        f x + r * ⟪gradientWithin f P x, e⟫_ℝ + (a / 2) * r ^ 2 - (Θ / 6) * |r| ^ 3 := by
    intro r
    rw [cubicUnderestimator_def, toLp_update_self_sub_eq_smul, add_sub_cancel_left,
      real_inner_smul_right, map_smul, real_inner_smul_left, real_inner_smul_right,
      ← TauCeti.hessianMatrixWithin_apply f P x i i, norm_smul, he_norm, mul_one,
      Real.norm_eq_abs]
    change f x + r * ⟪gradientWithin f P x, e⟫_ℝ +
        (1 / 2 : ℝ) * (r * (r * a)) - (Θ / 6) * |r| ^ 3 = _
    ring
  have hslice0 :
      cubicUnderestimator f P Θ x (WithLp.toLp 2 (Function.update x.ofLp i (x i))) = f x := by
    have hupd : WithLp.toLp 2 (Function.update x.ofLp i (x i)) = x := by
      ext j
      by_cases hj : j = i <;> simp [hj]
    rw [hupd, cubicUnderestimator_self]
  have hmid : (1 / 2 : ℝ) • x i + (1 / 2 : ℝ) • (x i + σ * s) = x i + σ * (s / 2) := by
    simp only [smul_eq_mul]; ring
  dsimp only at hconc
  rw [smul_eq_mul, smul_eq_mul, hmid, hslice0, hslice (σ * s), hslice (σ * (s / 2))] at hconc
  have hpow1 : |σ * s| ^ 3 = s ^ 3 := by
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos hs_pos]
  have hpow2 : |σ * (s / 2)| ^ 3 = (s / 2) ^ 3 := by
    rw [abs_mul, hσ_abs, one_mul, abs_of_pos (half_pos hs_pos)]
  rw [hpow1, hpow2] at hconc
  have hsq1 : (σ * s) ^ 2 = s ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
  have hsq2 : (σ * (s / 2)) ^ 2 = (s / 2) ^ 2 := by rw [mul_pow, hσ_sq, one_mul]
  rw [hsq1, hsq2] at hconc
  have hgap : s ^ 2 * (2 * a - Θ * s) ≤ 0 := by linarith
  have hΘs : Θ * s < 2 * a := by
    have hmul : Θ * s ≤ Θ * (a / (Θ + 1)) := mul_le_mul_of_nonneg_left hs_le hΘ
    have hlt1 : Θ * (a / (Θ + 1)) < a := by
      calc Θ * (a / (Θ + 1)) = a * (Θ / (Θ + 1)) := by ring
        _ < a * 1 := mul_lt_mul_of_pos_left ((div_lt_one hΘ1).mpr (by linarith)) ha
        _ = a := mul_one a
    linarith
  have hpos_prod : 0 < s ^ 2 * (2 * a - Θ * s) := mul_pos (sq_pos_of_pos hs_pos) (sub_pos.mpr hΘs)
  linarith

/-- Sharp necessary and sufficient characterization of edge-concavity for
`Optimization.cubicUnderestimator`: under `P.IsStrict`, `x ∈ P`, and `0 ≤ Θ`, `m_x` is
edge-concave on `P` if and only if every diagonal entry of `TauCeti.hessianMatrixWithin f P x` is
nonpositive. -/
theorem cubicUnderestimator_isEdgeConcaveOn_iff {n : ℕ}
    {P : Hyperbox n} {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hP : P.IsStrict) (hx : x ∈ P) (hΘ : 0 ≤ Θ) :
    IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ x) ↔
      ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0 := by
  refine ⟨fun hEC ↦ ?_, isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos hΘ⟩
  by_contra hneg
  push Not at hneg
  exact not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag hP hx hΘ hneg hEC

private lemma cubic_counterexample_hessianOperator (y : EuclideanSpace ℝ (Fin 2)) :
    TauCeti.hessianOperator (fun z : EuclideanSpace ℝ (Fin 2) ↦ (z 0) ^ 2 + (z 0) ^ 3 / 6) y =
      (2 + y 0) • (EuclideanSpace.proj (0 : Fin 2)).smulRight
        (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) := by
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun z ↦ (z 0) ^ 2 + (z 0) ^ 3 / 6
  let g₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hg₀ : ∀ z : EuclideanSpace ℝ (Fin 2), HasFDerivAt g₀ g₀ z := fun z ↦ g₀.hasFDerivAt
  have hgrad : ∀ z : EuclideanSpace ℝ (Fin 2),
      gradient f z = (2 * z 0 + (z 0) ^ 2 / 2) • e₀ := fun z ↦ by
    have hp : HasDerivAt (fun t : ℝ ↦ t ^ 2 + t ^ 3 / 6) (2 * z 0 + (z 0) ^ 2 / 2) (g₀ z) := by
      convert (hasDerivAt_pow 2 (g₀ z)).add ((hasDerivAt_pow 3 (g₀ z)).div_const 6) using 1
      change 2 * g₀ z + (g₀ z) ^ 2 / 2 = _
      ring
    have hsum : HasFDerivAt f ((2 * z 0 + (z 0) ^ 2 / 2) • g₀) z :=
      hp.comp_hasFDerivAt z (hg₀ z)
    have hdual : innerSL ℝ ((2 * z 0 + (z 0) ^ 2 / 2) • e₀) =
        (2 * z 0 + (z 0) ^ 2 / 2) • g₀ := by
      ext v
      simp [e₀, g₀, EuclideanSpace.inner_single_left]
    exact (hasGradientAt_iff_hasFDerivAt.mpr (hdual ▸ hsum)).gradient
  have hfun : gradient f = fun z ↦ (2 * g₀ z + (g₀ z) ^ 2 / 2) • e₀ := funext hgrad
  rw [← TauCeti.fderiv_gradient, hfun]
  have hp2 : HasDerivAt (fun t : ℝ ↦ 2 * t + t ^ 2 / 2) (2 + y 0) (g₀ y) := by
    convert ((hasDerivAt_id' (g₀ y)).const_mul 2).add ((hasDerivAt_pow 2 (g₀ y)).div_const 2) using
      1
    change 2 + g₀ y = _
    ring
  have hcoef : HasFDerivAt (fun z ↦ 2 * g₀ z + (g₀ z) ^ 2 / 2) ((2 + y 0) • g₀) y :=
    hp2.comp_hasFDerivAt y (hg₀ y)
  convert (hcoef.smul_const e₀).fderiv using 1
  ext v i
  fin_cases i <;> simp [ContinuousLinearMap.smulRight_apply, e₀, g₀]

/-- Concrete counterexample on `n = 2`, `P = [-1, 1]^2`, `f(y) = y_0 ^ 2 + y_0 ^ 3 / 6`, `L = 1`,
and midpoint `x = 0`: every assumption holds and `paperEdgeConcaveThetaThreshold 1 f P 0 = 1`, yet
`cubicUnderestimator f P Θ 0` is not edge-concave on `P` for any `Θ ≥ 1`. -/
theorem not_thm_edgeconcavity_counterexample :
    let P : Hyperbox 2 :=
      ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
    let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + (y 0) ^ 3 / 6
    P.IsStrict ∧ ContDiff ℝ ⊤ f ∧ (0 : ℝ) < 1 ∧
      TauCeti.HasLipschitzHessianOn 1 f (P : Set (EuclideanSpace ℝ (Fin 2))) ∧
      (0 : EuclideanSpace ℝ (Fin 2)) ∈ P ∧
      P.midpoint = 0 ∧
      paperEdgeConcaveThetaThreshold 1 f P 0 = 1 ∧
      ∀ Θ : ℝ, paperEdgeConcaveThetaThreshold 1 f P 0 ≤ Θ →
        ¬ IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ 0) := by
  let P : Hyperbox 2 :=
    ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + (y 0) ^ 3 / 6
  let g₀ : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj (0 : Fin 2)
  let e₀ : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single (0 : Fin 2) (1 : ℝ)
  have hP_strict : P.IsStrict := fun _ ↦ by norm_num [P]
  have hf_smooth : ContDiff ℝ ⊤ f := by
    have hcomp : f = fun y ↦ (g₀ y) ^ 2 + (g₀ y) ^ 3 / 6 := rfl
    rw [hcomp]
    fun_prop
  have hT_norm : ‖g₀.smulRight e₀‖ ≤ 1 := by
    refine ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun v ↦ ?_
    rw [ContinuousLinearMap.smulRight_apply, norm_smul, one_mul, Real.norm_eq_abs]
    have he0 : ‖e₀‖ = 1 := by simp [e₀]
    rw [he0, mul_one]
    exact PiLp.norm_apply_le v 0
  have hLip : TauCeti.HasLipschitzHessianOn 1 f (P : Set (EuclideanSpace ℝ (Fin 2))) := by
    have hf2 : ContDiff ℝ 2 f := hf_smooth.of_le le_top
    rw [TauCeti.hasLipschitzHessianOn_iff]
    refine ⟨zero_le_one, hf2.contDiffOn, fun x hx y hy ↦ ?_⟩
    rw [TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt
        (P.uniqueDiffOn hP_strict) hx,
      TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn hf2.contDiffAt
        (P.uniqueDiffOn hP_strict) hy,
      cubic_counterexample_hessianOperator x, cubic_counterexample_hessianOperator y,
      ← sub_smul, norm_smul, Real.norm_eq_abs, one_mul]
    have hsub : |(2 + x 0) - (2 + y 0)| = |(x - y) 0| := by
      simp [PiLp.sub_apply]
    calc |(2 + x 0) - (2 + y 0)| * ‖g₀.smulRight e₀‖
        ≤ |(x - y) 0| * 1 := by
          rw [hsub]; exact mul_le_mul_of_nonneg_left hT_norm (abs_nonneg _)
      _ ≤ ‖x - y‖ := by
          rw [mul_one]
          exact PiLp.norm_apply_le (x - y) 0
  have h0_mem : (0 : EuclideanSpace ℝ (Fin 2)) ∈ P := fun _ ↦ by norm_num [P]
  have hmid : P.midpoint = 0 := by
    ext i
    simp [P, Hyperbox.midpoint_apply]
  have hhess0 : TauCeti.hessianMatrixWithin f P 0 0 0 = 2 := by
    rw [TauCeti.hessianMatrixWithin_apply,
      TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn
        (hf_smooth.of_le le_top).contDiffAt (P.uniqueDiffOn hP_strict) h0_mem,
      cubic_counterexample_hessianOperator]
    simp [EuclideanSpace.inner_single_right]
  have hhess1 : TauCeti.hessianMatrixWithin f P 0 1 1 = 0 := by
    rw [TauCeti.hessianMatrixWithin_apply,
      TauCeti.hessianOperatorWithin_eq_hessianOperator_of_uniqueDiffOn
        (hf_smooth.of_le le_top).contDiffAt (P.uniqueDiffOn hP_strict) h0_mem,
      cubic_counterexample_hessianOperator]
    simp
  have hmax_diag : maxDiagHessianWithin f P 0 = 2 := by
    refine le_antisymm ?_ (hhess0 ▸ hessianMatrixWithin_diag_le_maxDiagHessianWithin f P 0 0)
    rw [maxDiagHessianWithin_le_iff, Fin.forall_fin_two]
    exact ⟨hhess0.le, by linarith [hhess1]⟩
  have hdiam : Metric.diam (P : Set (EuclideanSpace ℝ (Fin 2))) = Real.sqrt 8 := by
    rw [P.diam_eq_sqrt]
    congr 1
    simp [P]
    norm_num
  have hthresh : paperEdgeConcaveThetaThreshold 1 f P 0 = 1 := by
    rw [paperEdgeConcaveThetaThreshold_def, hmax_diag, hdiam]
    refine max_eq_left ?_
    have hsqrt : (2 : ℝ) < Real.sqrt 8 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    rw [mul_div_assoc', div_le_one (by positivity)]
    linarith
  refine ⟨hP_strict, hf_smooth, one_pos, hLip, h0_mem, hmid, hthresh, fun Θ hΘ ↦ ?_⟩
  have hΘ_nonneg : 0 ≤ Θ := by linarith [hthresh ▸ hΘ]
  exact not_isEdgeConcaveOn_cubicUnderestimator_of_pos_diag hP_strict h0_mem hΘ_nonneg
    ⟨0, by linarith [hhess0]⟩

/-- Universal negation of the paper's edge-concavity threshold statement. -/
theorem not_thm_edgeconcavity_forall :
    ¬ ∀ (n : ℕ) [NeZero n] (P : Hyperbox n) (f : EuclideanSpace ℝ (Fin n) → ℝ)
      (L : ℝ) (x : EuclideanSpace ℝ (Fin n)) (Θ : ℝ),
      P.IsStrict → 0 < L →
        TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))) →
        x ∈ P → paperEdgeConcaveThetaThreshold L f P x ≤ Θ →
        IsEdgeConcaveOn P.lower P.upper (cubicUnderestimator f P Θ x) := by
  intro hall
  let P : Hyperbox 2 :=
    ⟨fun _ ↦ (-1 : ℝ), fun _ ↦ (1 : ℝ), fun _ ↦ neg_le_self zero_le_one⟩
  let f : EuclideanSpace ℝ (Fin 2) → ℝ := fun y ↦ (y 0) ^ 2 + (y 0) ^ 3 / 6
  obtain ⟨hP, _, hL, hLip, hx, _, _, hfail⟩ := not_thm_edgeconcavity_counterexample
  exact hfail (paperEdgeConcaveThetaThreshold 1 f P 0) le_rfl
    (hall 2 P f 1 0 (paperEdgeConcaveThetaThreshold 1 f P 0) hP hL hLip hx le_rfl)

end EdgeConcavityAnalysis

/-! ### Vertex Minimization for Edge-Concave Cubic Underestimators -/

section VertexMinimum

/-- Whenever `0 ≤ Θ` and all diagonal Hessian entries at `x` are nonpositive,
`Optimization.cubicUnderestimator f P Θ x` attains its global minimum over `P` at a vertex in
`P.vertexFinset`. -/
theorem cubicUnderestimator_exists_isMinOn_vertex {n : ℕ} {P : Hyperbox n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΘ : 0 ≤ Θ) (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    ∃ v ∈ P.vertexFinset,
      IsMinOn (cubicUnderestimator f P Θ x) (P : Set (EuclideanSpace ℝ (Fin n))) v :=
  (isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos hΘ hdiag).exists_isMinOn_vertex

/-- Whenever `0 ≤ Θ` and all diagonal Hessian entries at `x` are nonpositive, the infimum of
`Optimization.cubicUnderestimator f P Θ x` over `P` equals its finite minimum over
`P.vertexFinset`. -/
theorem cubicUnderestimator_sInf_eq_inf'_vertex {n : ℕ} {P : Hyperbox n}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} {Θ : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hΘ : 0 ≤ Θ) (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    sInf ((cubicUnderestimator f P Θ x) '' (P : Set (EuclideanSpace ℝ (Fin n)))) =
      P.vertexFinset.inf' P.vertexFinset_nonempty (cubicUnderestimator f P Θ x) :=
  (isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos hΘ hdiag).sInf_eq_inf'_vertex

/-- Valid lower bound by vertex evaluation: on a strict hyperbox `P`, when `L ≤ Θ` and all
diagonal Hessian entries at `x ∈ P` are nonpositive, the finite minimum over `P.vertexFinset`
bounds `f y` for every `y ∈ P`. -/
theorem cubicUnderestimator_vertex_inf'_le {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x y : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P) (hy : y ∈ P)
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    P.vertexFinset.inf' P.vertexFinset_nonempty (cubicUnderestimator f P Θ x) ≤ f y := by
  have hEC := isEdgeConcaveOn_cubicUnderestimator_of_diag_nonpos (hLip.nonneg.trans hΘ) hdiag
  obtain ⟨v, hv, hv_le⟩ := P.exists_vertex_le hEC hy
  exact (Finset.inf'_le (cubicUnderestimator f P Θ x) hv).trans
    (hv_le.trans (cubicUnderestimator_le hP hLip hΘ hx hy))

/-- Infimum lower bound by vertex evaluation: under the same hypotheses, the vertex minimum of
`Optimization.cubicUnderestimator f P Θ x` bounds `sInf (f '' P)` from below. -/
theorem cubicUnderestimator_vertex_inf'_le_sInf {n : ℕ} {P : Hyperbox n} {L Θ : ℝ}
    {f : EuclideanSpace ℝ (Fin n) → ℝ} (hP : P.IsStrict)
    (hLip : TauCeti.HasLipschitzHessianOn L f (P : Set (EuclideanSpace ℝ (Fin n))))
    (hΘ : L ≤ Θ) {x : EuclideanSpace ℝ (Fin n)} (hx : x ∈ P)
    (hdiag : ∀ i : Fin n, TauCeti.hessianMatrixWithin f P x i i ≤ 0) :
    P.vertexFinset.inf' P.vertexFinset_nonempty (cubicUnderestimator f P Θ x) ≤
      sInf (f '' (P : Set (EuclideanSpace ℝ (Fin n)))) :=
  le_csInf (P.nonempty.image f) fun _ ⟨_, hy, hyf⟩ ↦
    hyf ▸ cubicUnderestimator_vertex_inf'_le hP hLip hΘ hx hy hdiag

end VertexMinimum

end Optimization

end
