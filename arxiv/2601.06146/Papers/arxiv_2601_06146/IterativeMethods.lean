module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Flavio Barbosa, Fernando Nogueira, "New
   ideas to the design of algorithms based on derivatives", arXiv:2601.06146 (v1),
   https://arxiv.org/abs/2601.06146. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2601_06146.Cardano
public import Papers.arxiv_2601_06146.GeneralizedDerivative

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue
import TauCeti.Analysis.Calculus.Taylor.Basic

/-!
# Quadratic Gradient and Cubic Newton-Raphson Iterative Methods

This module formalizes Sections 3 and 4 ("Formulation of Quadratic G Method" and "Formulation of
Cubic NR Method") of Flávio Barbosa and Fernando Nogueira, *New Ideas to the Design of Algorithms
Based on Derivatives* (`arXiv:2601.06146v1`), under standard Lean axioms.

Replacing the tangent line in gradient-based optimization and Newton-Raphson root finding by
higher-order Generalized Derivatives yields curvature-aware iterative operators:

* **Linear Gradient (L-G) and Quadratic Gradient (Q-G) methods**: L-G steps along `linearDerivA1`
  with step size `a`, whereas Q-G moves directly to the vertex of `quadDerivator y x` without
  step-size tuning, coinciding on `C^2` functions with Newton's method on `deriv y` and converging
  locally quadratically to nondegenerate critical points (both minima and maxima).
* **Linear NR (L-NR), Generalized NR, and Cubic NR (C-NR) methods**: Generalized NR selects a real
  root of a chosen Derivator Function closest to the current iterate. While Quadratic NR fails when
  the osculating parabola has negative discriminant, every genuine Cubic Derivator has a real root
  via Cardano's closed-form selector `closestRealCubicRoot`, yielding a C-NR step that solves cubic
  polynomials in one iteration and achieves local fourth-order convergence near simple roots.

## Main declarations

* **L-G method**: `linearGradMinStep`, `linearGradMinIter`, `linearGradMaxStep`,
  `linearGradMaxIter`, `linearGradMinStep_eq`, `linearGradMaxStep_eq`,
  `linearGradMinStep_eq_self_iff`, `linearGradMaxStep_eq_self_iff`,
  `abs_linearGradMinStep_sq_sub_of_mem_Ioo`, `tendsto_linearGradMinIter_sq_of_mem_Ioo`,
  `abs_linearGradMinStep_sq_sub_gt_of_one_lt`,
  `tendsto_abs_linearGradMinIter_sq_sub_atTop_of_one_lt`.
* **Q-G method and local quadratic convergence**: `quadGradStep`, `quadGradVertexVal`,
  `quadGradIter`, `deriv_quadDerivator_quadGradStep`, `deriv_quadDerivator_eq_zero_iff`,
  `quadDerivator_eq_vertex_form`, `quadDerivator_quadGradStep_eq_quadGradVertexVal`,
  `quadDerivator_gt_of_pos`, `quadDerivator_lt_of_neg`, `printedQuadGradStep`,
  `printedQuadGradStep_eq_two_mul_quadGradStep`, `printedQuadGradStep_ne_self_of_deriv_eq_zero`,
  `printedQuadGradStep_shifted_sq_counterexample`, `quadGradStep_eq_newton_deriv`,
  `quadGradVertexVal_eq`, `quadGradStep_eq_self_iff`, `quadGradStep_quadratic`,
  `quadGradVertexVal_quadratic`, `abs_quadGradStep_sub_le`, `quadGradIter_mem_closedBall`,
  `abs_quadGradIter_sub_le`, `tendsto_quadGradIter`.
* **L-NR, Generalized NR, and Q-NR obstruction**: `linearNRStep`, `linearNRIter`,
  `linearNRStep_eq`, `linearDerivator_linearNRStep`, `linearNRStep_affine`,
  `abs_linearNRStep_sub_le`, `isGenNRStep`, `quadDeriv_discriminant_eq`,
  `quadDerivator_ne_zero_of_disc_neg`, `not_exists_isGenNRStep_quadDerivator_of_disc_neg`,
  `quadNR_obstruction_witness`.
* **C-NR method, cubic exactness, and local fourth-order convergence**: `cubicNRStep`,
  `cubicNRIter`, `cubicDerivator_cubicNRStep`, `abs_cubicNRStep_sub_le`,
  `isGenNRStep_cubicNRStep`, `cubicNRStep_eq_self_iff`, `cubicNRStep_eq_add_closestRealCubicRoot`,
  `eval_cubic_cubicNRStep`, `cubicNRIter_cubic_succ`, `cubicNRStep_cubic_eq_of_unique_root`,
  `abs_sub_le_fourth_order_of_cubicDerivator_eq_zero`, `abs_cubicNRStep_sub_le_fourth_order`,
  `cubicNRIter_mem_closedBall`, `abs_cubicNRIter_succ_sub_le_fourth_order`,
  `mul_abs_cubicNRIter_sub_pow_three_le`, `abs_cubicNRIter_sub_le`, `tendsto_cubicNRIter`,
  `exists_pos_forall_tendsto_cubicNRIter`.

## Source correspondence

All declarations correspond to `barbosa_et_al.tex`
(`arXiv:2601.06146v1`), Sections 3 and 4 (lines 274–401) and Figures 2 and 3:

* Section 3, and step-size stability (line 295): L-G
  definitions, contraction for `0 < a < 1`, and overshooting divergence for `a > 1`.
* Section 3, Q-G vertex formulation (lines 310–326) and Figure 2 (`\label{G}`,
  `figuras/gq_geom.eps.png`): `quadGradStep`, `quadGradVertexVal`, `quadGradIter`,
  `printedQuadGradStep`, parabola vertex optimality, Newton-on-`deriv y` equivalence, one-step
  quadratic exactness, and local quadratic convergence.
* Section 4, L-NR update (lines 350–359), C-NR update `\label{cubica}` (lines 360–387), Figure 3
  (`\label{NR}`, `figuras/nrc_geom.eps.png`), and Generalized NR / Q-NR obstruction (lines
  389–397): `linearNRStep`, `isGenNRStep`, `quadNR_obstruction_witness`, `cubicNRStep`,
  `cubicNRIter`, shift invariance, one-step cubic exactness, and local fourth-order convergence.

## Formalization Notes

In Section 3 of `arXiv:2601.06146v1` (line 315), the Q-G abscissa update is printed as
`x_{n+1} = -a_1(x_n) / a_2(x_n)` (`printedQuadGradStep`), omitting the factor of `2` in the
denominator of the parabola vertex abscissa `-a_1(x_n) / (2 a_2(x_n))` (`quadGradStep`) depicted in
Figure 2, whereas the ordinate display `y_{n+1} = -(a_1^2 - 4 a_2 a_0) / (4 a_2)`
(line 320, `quadGradVertexVal`) is exact. Since `printedQuadGradStep y x = 2 * quadGradStep y x`,
at every nonzero critical point `x* ≠ 0` of a `C^2` function with `iteratedDeriv 2 y x* ≠ 0` one
has `printedQuadGradStep y x* = 2 * x* ≠ x*` (`printedQuadGradStep_ne_self_of_deriv_eq_zero`); on
`y(t) = (t - 1)^2` with unique global minimum `x* = 1`, `printedQuadGradStep` evaluates to `2 ≠ 1`
for every `x` and misses the parabola vertex (`printedQuadGradStep_shifted_sq_counterexample`).
-/

public section

namespace Papers.arxiv_2601_06146

/-! ### Private Analytic and Algebraic Helpers -/

private lemma taylorWithinEval_one_univ_aux (f : ℝ → ℝ) (x z : ℝ) :
    taylorWithinEval f 1 Set.univ x z = f x + deriv f x * (z - x) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, pow_one,
    one_mul, iteratedDerivWithin_univ, iteratedDeriv_one, smul_eq_mul]
  ring

private lemma contDiffAt_two_deriv_of_three {y : ℝ → ℝ} {t : ℝ} (hy : ContDiffAt ℝ 3 y t) :
    ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (deriv y) t := by
  have hyw : ContDiffWithinAt ℝ 3 y Set.univ t := hy.contDiffWithinAt
  have hdw := hyw.derivWithin uniqueDiffOn_univ (m := (2 : ℕ)) (by norm_num) (Set.mem_univ t)
  rw [derivWithin_univ] at hdw
  exact contDiffWithinAt_univ.mp hdw

private lemma deriv_shifted_sq (xStar x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (t - xStar) ^ 2) (2 * (x - xStar)) x := by
  have hsub : HasDerivAt (fun t : ℝ ↦ t - xStar) 1 x := by
    simpa using (hasDerivAt_id x).sub_const xStar
  have hpow := hsub.pow 2
  change HasDerivAt (fun t : ℝ ↦ (t - xStar) ^ 2) ((2 : ℕ) * (x - xStar) ^ (2 - 1) * 1) x at hpow
  convert hpow using 1; ring

private lemma two_pow_sub_one_ge_id : ∀ n : ℕ, n ≤ 2 ^ n - 1
  | 0 => le_rfl
  | n + 1 => by
    have ih := two_pow_sub_one_ge_id n
    have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow
    omega

private lemma uIcc_subset_closedBall_left {xStar x r : ℝ}
    (hx : x ∈ Metric.closedBall xStar r) :
    Set.uIcc xStar x ⊆ Metric.closedBall xStar r := by
  intro t ht
  rw [Metric.mem_closedBall, Real.dist_eq] at hx ⊢
  have hr : 0 ≤ r := (abs_nonneg _).trans hx
  obtain ⟨hx1, hx2⟩ := abs_le.mp hx
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;>
    exact abs_le.mpr ⟨by linarith, by linarith⟩

/-! ### 1. Linear Gradient (L-G) Method -/

/-- Single minimization step `x - a * a_1(x)` of the Linear Gradient (L-G) method with step size
`a`, using the Linear Generalized Derivative coefficient `linearDerivA1`. -/
noncomputable def linearGradMinStep (y : ℝ → ℝ) (a x : ℝ) : ℝ := x - a * linearDerivA1 y x

/-- Definitional unfolding of `linearGradMinStep`. -/
theorem linearGradMinStep_def (y : ℝ → ℝ) (a x : ℝ) :
    linearGradMinStep y a x = x - a * linearDerivA1 y x := by rfl

/-- `n`-th iterate of the Linear Gradient minimization operator `linearGradMinStep y a` starting
from initial estimate `x0`. -/
noncomputable def linearGradMinIter (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) : ℝ :=
  (linearGradMinStep y a)^[n] x0

/-- Definitional unfolding of `linearGradMinIter`. -/
theorem linearGradMinIter_def (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMinIter y a n x0 = (linearGradMinStep y a)^[n] x0 := by rfl

/-- Zeroth iterate of `linearGradMinIter` returns `x0`. -/
@[simp, grind =]
theorem linearGradMinIter_zero (y : ℝ → ℝ) (a x0 : ℝ) : linearGradMinIter y a 0 x0 = x0 := by rfl

/-- One-step recursion for `linearGradMinIter`. -/
@[simp, grind =]
theorem linearGradMinIter_succ (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMinIter y a (n + 1) x0 = linearGradMinStep y a (linearGradMinIter y a n x0) :=
  Function.iterate_succ_apply' (linearGradMinStep y a) n x0

/-- Single maximization step `x + a * a_1(x)` of the Linear Gradient (L-G) method with step size
`a`, using the Linear Generalized Derivative coefficient `linearDerivA1`. -/
noncomputable def linearGradMaxStep (y : ℝ → ℝ) (a x : ℝ) : ℝ := x + a * linearDerivA1 y x

/-- Definitional unfolding of `linearGradMaxStep`. -/
theorem linearGradMaxStep_def (y : ℝ → ℝ) (a x : ℝ) :
    linearGradMaxStep y a x = x + a * linearDerivA1 y x := by rfl

/-- `n`-th iterate of the Linear Gradient maximization operator `linearGradMaxStep y a` starting
from initial estimate `x0`. -/
noncomputable def linearGradMaxIter (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) : ℝ :=
  (linearGradMaxStep y a)^[n] x0

/-- Definitional unfolding of `linearGradMaxIter`. -/
theorem linearGradMaxIter_def (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMaxIter y a n x0 = (linearGradMaxStep y a)^[n] x0 := by rfl

/-- Zeroth iterate of `linearGradMaxIter` returns `x0`. -/
@[simp, grind =]
theorem linearGradMaxIter_zero (y : ℝ → ℝ) (a x0 : ℝ) : linearGradMaxIter y a 0 x0 = x0 := by rfl

/-- One-step recursion for `linearGradMaxIter`. -/
@[simp, grind =]
theorem linearGradMaxIter_succ (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMaxIter y a (n + 1) x0 = linearGradMaxStep y a (linearGradMaxIter y a n x0) :=
  Function.iterate_succ_apply' (linearGradMaxStep y a) n x0

/-- Sign-reversal duality between `linearGradMaxStep` and `linearGradMinStep`. -/
theorem linearGradMaxStep_eq_linearGradMinStep_neg (y : ℝ → ℝ) (a x : ℝ) :
    linearGradMaxStep y a x = linearGradMinStep y (-a) x := by
  rw [linearGradMaxStep_def, linearGradMinStep_def]; ring

/-- Sign-reversal duality between `linearGradMaxIter` and `linearGradMinIter`. -/
theorem linearGradMaxIter_eq_linearGradMinIter_neg (y : ℝ → ℝ) (a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMaxIter y a n x0 = linearGradMinIter y (-a) n x0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [linearGradMaxIter_succ, linearGradMinIter_succ, ih,
      linearGradMaxStep_eq_linearGradMinStep_neg]

/-- When `y` is differentiable at `x`, `linearGradMinStep y a x` coincides with the classical
gradient descent update `x - a * deriv y x`. -/
theorem linearGradMinStep_eq {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) (a : ℝ) :
    linearGradMinStep y a x = x - a * deriv y x := by
  rw [linearGradMinStep_def, linearDerivA1_eq_deriv hy]

/-- When `y` is differentiable at `x`, `linearGradMaxStep y a x` coincides with the classical
gradient ascent update `x + a * deriv y x`. -/
theorem linearGradMaxStep_eq {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) (a : ℝ) :
    linearGradMaxStep y a x = x + a * deriv y x := by
  rw [linearGradMaxStep_def, linearDerivA1_eq_deriv hy]

/-- Fixed-point characterization of `linearGradMinStep` for `a ≠ 0` when `y` is differentiable at
`x`: `x` is a fixed point if and only if `deriv y x = 0`. -/
theorem linearGradMinStep_eq_self_iff {y : ℝ → ℝ} {a x : ℝ} (hy : DifferentiableAt ℝ y x)
    (ha : a ≠ 0) :
    linearGradMinStep y a x = x ↔ deriv y x = 0 := by
  rw [linearGradMinStep_eq hy]
  refine ⟨fun h ↦ (mul_eq_zero.mp (by linarith : a * deriv y x = 0)).resolve_left ha, fun h ↦ ?_⟩
  rw [h, mul_zero, sub_zero]

/-- Fixed-point characterization of `linearGradMaxStep` for `a ≠ 0` when `y` is differentiable at
`x`: `x` is a fixed point if and only if `deriv y x = 0`. -/
theorem linearGradMaxStep_eq_self_iff {y : ℝ → ℝ} {a x : ℝ} (hy : DifferentiableAt ℝ y x)
    (ha : a ≠ 0) :
    linearGradMaxStep y a x = x ↔ deriv y x = 0 := by
  rw [linearGradMaxStep_eq hy]
  refine ⟨fun h ↦ (mul_eq_zero.mp (by linarith : a * deriv y x = 0)).resolve_left ha, fun h ↦ ?_⟩
  rw [h, mul_zero, add_zero]

/-- Exact error evolution of a single L-G minimization step on the quadratic model
`t ↦ (t - xStar)^2`. -/
theorem linearGradMinStep_sq_sub (xStar a x : ℝ) :
    linearGradMinStep (fun t : ℝ ↦ (t - xStar) ^ 2) a x - xStar = (1 - 2 * a) * (x - xStar) := by
  have hd := deriv_shifted_sq xStar x
  rw [linearGradMinStep_eq hd.differentiableAt, hd.deriv]; ring

/-- Closed-form error of the `n`-th L-G minimization iterate on `t ↦ (t - xStar)^2`. -/
theorem linearGradMinIter_sq_sub (xStar a : ℝ) (n : ℕ) (x0 : ℝ) :
    linearGradMinIter (fun t : ℝ ↦ (t - xStar) ^ 2) a n x0 - xStar =
      (1 - 2 * a) ^ n * (x0 - xStar) := by
  induction n with
  | zero => simp
  | succ n ih => rw [linearGradMinIter_succ, linearGradMinStep_sq_sub, ih]; ring

/-- Step-size contraction on `t ↦ (t - xStar)^2`: for `a ∈ (0, 1)`, a single L-G minimization step
contracts distance to `xStar` by the factor `|1 - 2 * a| < 1`. -/
theorem abs_linearGradMinStep_sq_sub_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (xStar x : ℝ) :
    |linearGradMinStep (fun t : ℝ ↦ (t - xStar) ^ 2) a x - xStar| =
        |1 - 2 * a| * |x - xStar| ∧
      |1 - 2 * a| < 1 := by
  rw [linearGradMinStep_sq_sub, abs_mul]
  exact ⟨rfl, abs_lt.mpr ⟨by linarith, by linarith⟩⟩

/-- For `a ∈ (0, 1)`, the L-G minimization iterates on `t ↦ (t - xStar)^2` converge to `xStar`
from every starting point `x0`. -/
theorem tendsto_linearGradMinIter_sq_of_mem_Ioo {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (xStar x0 : ℝ) :
    Filter.Tendsto (fun n ↦ linearGradMinIter (fun t : ℝ ↦ (t - xStar) ^ 2) a n x0)
      Filter.atTop (nhds xStar) := by
  have hlt : |1 - 2 * a| < 1 := abs_lt.mpr ⟨by linarith, by linarith⟩
  have hpow := ((tendsto_pow_atTop_nhds_zero_of_abs_lt_one hlt).mul_const (x0 - xStar)).add_const
    xStar
  rw [zero_mul, zero_add] at hpow
  exact hpow.congr fun n ↦ by linarith [linearGradMinIter_sq_sub xStar a n x0]

/-- Step-size overshooting instability on `t ↦ (t - xStar)^2`: whenever `1 < a` and `x ≠ xStar`,
a single L-G minimization step expands the error to `(2 * a - 1) * |x - xStar| > |x - xStar|`. -/
theorem abs_linearGradMinStep_sq_sub_gt_of_one_lt {a : ℝ} (ha : 1 < a) {xStar x : ℝ}
    (hx : x ≠ xStar) :
    |linearGradMinStep (fun t : ℝ ↦ (t - xStar) ^ 2) a x - xStar| =
        (2 * a - 1) * |x - xStar| ∧
      |x - xStar| < |linearGradMinStep (fun t : ℝ ↦ (t - xStar) ^ 2) a x - xStar| := by
  have habs_factor : |1 - 2 * a| = 2 * a - 1 := by rw [abs_of_neg (by linarith)]; ring
  have hstep : |linearGradMinStep (fun t : ℝ ↦ (t - xStar) ^ 2) a x - xStar| =
      (2 * a - 1) * |x - xStar| := by
    rw [linearGradMinStep_sq_sub, abs_mul, habs_factor]
  refine ⟨hstep, ?_⟩
  rw [hstep]
  have hpos : 0 < |x - xStar| := abs_pos.mpr (sub_ne_zero.mpr hx)
  nlinarith

/-- Multi-step divergence of L-G minimization under excessive step size: for `1 < a` and
`x0 ≠ xStar`, `|linearGradMinIter (fun t ↦ (t - xStar)^2) a n x0 - xStar|` diverges to `+∞` as
`n → ∞`. -/
theorem tendsto_abs_linearGradMinIter_sq_sub_atTop_of_one_lt {a : ℝ} (ha : 1 < a) {xStar x0 : ℝ}
    (hx0 : x0 ≠ xStar) :
    Filter.Tendsto (fun n ↦ |linearGradMinIter (fun t : ℝ ↦ (t - xStar) ^ 2) a n x0 - xStar|)
      Filter.atTop Filter.atTop := by
  have hgt : 1 < 2 * a - 1 := by linarith
  have habs_factor : |1 - 2 * a| = 2 * a - 1 := by rw [abs_of_neg (by linarith)]; ring
  have hpos : 0 < |x0 - xStar| := abs_pos.mpr (sub_ne_zero.mpr hx0)
  have hpow := (tendsto_pow_atTop_atTop_of_one_lt hgt).atTop_mul_pos hpos tendsto_const_nhds
  refine hpow.congr fun n ↦ ?_
  rw [linearGradMinIter_sq_sub, abs_mul, abs_pow, habs_factor]

/-! ### 2. Quadratic Gradient (Q-G) Method and Source Discrepancy Analysis -/

/-- Abscissa update `-a_1(x) / (2 * a_2(x))` of the Quadratic Gradient (Q-G) method, moving to the
vertex abscissa of the osculating Quadratic Derivator parabola `quadDerivator y x`. -/
noncomputable def quadGradStep (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  -quadDerivA1 y x / (2 * quadDerivA2 y x)

/-- Definitional unfolding of `quadGradStep`. -/
theorem quadGradStep_def (y : ℝ → ℝ) (x : ℝ) :
    quadGradStep y x = -quadDerivA1 y x / (2 * quadDerivA2 y x) := by rfl

/-- Vertex ordinate `-(a_1(x)^2 - 4 * a_2(x) * a_0(x)) / (4 * a_2(x))` of the Quadratic Derivator
parabola `quadDerivator y x`. -/
noncomputable def quadGradVertexVal (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  -((quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x) / (4 * quadDerivA2 y x)

/-- Definitional unfolding of `quadGradVertexVal`. -/
theorem quadGradVertexVal_def (y : ℝ → ℝ) (x : ℝ) :
    quadGradVertexVal y x =
      -((quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x) /
        (4 * quadDerivA2 y x) := by rfl

/-- `n`-th iterate of the Quadratic Gradient operator `quadGradStep y` starting from `x0`. -/
noncomputable def quadGradIter (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) : ℝ := (quadGradStep y)^[n] x0

/-- Definitional unfolding of `quadGradIter`. -/
theorem quadGradIter_def (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    quadGradIter y n x0 = (quadGradStep y)^[n] x0 := by rfl

/-- Zeroth iterate of `quadGradIter` returns `x0`. -/
@[simp, grind =]
theorem quadGradIter_zero (y : ℝ → ℝ) (x0 : ℝ) : quadGradIter y 0 x0 = x0 := by rfl

/-- One-step recursion for `quadGradIter`. -/
@[simp, grind =]
theorem quadGradIter_succ (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    quadGradIter y (n + 1) x0 = quadGradStep y (quadGradIter y n x0) :=
  Function.iterate_succ_apply' (quadGradStep y) n x0

/-- Stationarity of the Quadratic Derivator at `quadGradStep y x` when `quadDerivA2 y x ≠ 0`. -/
theorem deriv_quadDerivator_quadGradStep {y : ℝ → ℝ} {x : ℝ} (ha2 : quadDerivA2 y x ≠ 0) :
    deriv (quadDerivator y x) (quadGradStep y x) = 0 := by
  rw [deriv_quadDerivator, quadGradStep_def]; field_simp [ha2]; ring

/-- When `quadDerivA2 y x ≠ 0`, `quadGradStep y x` is the unique stationary point of the Quadratic
Derivator parabola `quadDerivator y x`. -/
theorem deriv_quadDerivator_eq_zero_iff {y : ℝ → ℝ} {x : ℝ} (ha2 : quadDerivA2 y x ≠ 0) (t : ℝ) :
    deriv (quadDerivator y x) t = 0 ↔ t = quadGradStep y x := by
  rw [deriv_quadDerivator, quadGradStep_def]
  have h2a2 : 2 * quadDerivA2 y x ≠ 0 := mul_ne_zero two_ne_zero ha2
  refine ⟨fun h ↦ (eq_div_iff h2a2).mpr (by linarith), ?_⟩
  rintro rfl; field_simp [ha2]; ring

/-- Canonical vertex-form completion of the square for `quadDerivator y x` when
`quadDerivA2 y x ≠ 0`. -/
theorem quadDerivator_eq_vertex_form {y : ℝ → ℝ} {x : ℝ} (ha2 : quadDerivA2 y x ≠ 0) (t : ℝ) :
    quadDerivator y x t =
      quadDerivA2 y x * (t - quadGradStep y x) ^ 2 + quadGradVertexVal y x := by
  rw [quadDerivator_def, quadGradStep_def, quadGradVertexVal_def]; field_simp [ha2]; ring

/-- Evaluating the Quadratic Derivator parabola at `quadGradStep y x` yields `quadGradVertexVal y x`
whenever `quadDerivA2 y x ≠ 0`. -/
theorem quadDerivator_quadGradStep_eq_quadGradVertexVal {y : ℝ → ℝ} {x : ℝ}
    (ha2 : quadDerivA2 y x ≠ 0) :
    quadDerivator y x (quadGradStep y x) = quadGradVertexVal y x := by
  rw [quadDerivator_eq_vertex_form ha2]; ring

/-- Strict global minimum property of `quadGradStep y x` for `quadDerivator y x` when
`0 < quadDerivA2 y x`. -/
theorem quadDerivator_gt_of_pos {y : ℝ → ℝ} {x : ℝ} (ha2 : 0 < quadDerivA2 y x) {t : ℝ}
    (ht : t ≠ quadGradStep y x) :
    quadDerivator y x (quadGradStep y x) < quadDerivator y x t := by
  rw [quadDerivator_quadGradStep_eq_quadGradVertexVal ha2.ne',
    quadDerivator_eq_vertex_form ha2.ne']
  linarith [mul_pos ha2 (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))]

/-- Global minimum inequality of `quadGradStep y x` for `quadDerivator y x` when
`0 < quadDerivA2 y x`. -/
theorem quadDerivator_ge_of_pos {y : ℝ → ℝ} {x : ℝ} (ha2 : 0 < quadDerivA2 y x) (t : ℝ) :
    quadDerivator y x (quadGradStep y x) ≤ quadDerivator y x t := by
  rcases eq_or_ne t (quadGradStep y x) with rfl | ht
  · exact le_rfl
  · exact (quadDerivator_gt_of_pos ha2 ht).le

/-- Strict global maximum property of `quadGradStep y x` for `quadDerivator y x` when
`quadDerivA2 y x < 0`. -/
theorem quadDerivator_lt_of_neg {y : ℝ → ℝ} {x : ℝ} (ha2 : quadDerivA2 y x < 0) {t : ℝ}
    (ht : t ≠ quadGradStep y x) :
    quadDerivator y x t < quadDerivator y x (quadGradStep y x) := by
  rw [quadDerivator_quadGradStep_eq_quadGradVertexVal ha2.ne, quadDerivator_eq_vertex_form ha2.ne]
  linarith [mul_neg_of_neg_of_pos ha2 (sq_pos_of_ne_zero (sub_ne_zero.mpr ht))]

/-- Global maximum inequality of `quadGradStep y x` for `quadDerivator y x` when
`quadDerivA2 y x < 0`. -/
theorem quadDerivator_le_of_neg {y : ℝ → ℝ} {x : ℝ} (ha2 : quadDerivA2 y x < 0) (t : ℝ) :
    quadDerivator y x t ≤ quadDerivator y x (quadGradStep y x) := by
  rcases eq_or_ne t (quadGradStep y x) with rfl | ht
  · exact le_rfl
  · exact (quadDerivator_lt_of_neg ha2 ht).le

/-- Verbatim printed Q-G abscissa ratio `-a_1(x) / a_2(x)`, omitting the denominator factor `2` of
the parabola vertex `quadGradStep`. -/
noncomputable def printedQuadGradStep (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  -quadDerivA1 y x / quadDerivA2 y x

/-- Definitional unfolding of `printedQuadGradStep`. -/
theorem printedQuadGradStep_def (y : ℝ → ℝ) (x : ℝ) :
    printedQuadGradStep y x = -quadDerivA1 y x / quadDerivA2 y x := by rfl

/-- Exact factor-of-two relation `printedQuadGradStep y x = 2 * quadGradStep y x`. -/
theorem printedQuadGradStep_eq_two_mul_quadGradStep (y : ℝ → ℝ) (x : ℝ) :
    printedQuadGradStep y x = 2 * quadGradStep y x := by
  rw [printedQuadGradStep_def, quadGradStep_def]
  by_cases ha2 : quadDerivA2 y x = 0
  · simp [ha2]
  · field_simp [ha2]

/-- On `C^2` functions with `iteratedDeriv 2 y x ≠ 0`, `quadGradStep y x` equals the classical
Newton step `x - deriv y x / iteratedDeriv 2 y x` applied to `deriv y`. -/
theorem quadGradStep_eq_newton_deriv {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x)
    (h2 : iteratedDeriv 2 y x ≠ 0) :
    quadGradStep y x = x - deriv y x / iteratedDeriv 2 y x := by
  rw [quadGradStep_def, quadDerivA1_eq hy, quadDerivA2_eq hy]; field_simp [h2]; ring

/-- On `C^2` functions with `iteratedDeriv 2 y x ≠ 0`, the vertex ordinate `quadGradVertexVal y x`
equals `y x - (deriv y x)^2 / (2 * iteratedDeriv 2 y x)`. -/
theorem quadGradVertexVal_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x)
    (h2 : iteratedDeriv 2 y x ≠ 0) :
    quadGradVertexVal y x = y x - (deriv y x) ^ 2 / (2 * iteratedDeriv 2 y x) := by
  rw [quadGradVertexVal_def, quadDerivA2_eq hy, quadDerivA1_eq hy, quadDerivA0_eq hy]
  field_simp [h2]; ring

/-- Fixed-point theorem for `quadGradStep` on `C^2` functions with `iteratedDeriv 2 y x ≠ 0`:
`quadGradStep y x = x` if and only if `deriv y x = 0`, inherently capturing both local minima and
local maxima. -/
theorem quadGradStep_eq_self_iff {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x)
    (h2 : iteratedDeriv 2 y x ≠ 0) :
    quadGradStep y x = x ↔ deriv y x = 0 := by
  rw [quadGradStep_eq_newton_deriv hy h2]
  refine ⟨fun h ↦ (div_eq_zero_iff.mp (by linarith)).resolve_right h2, fun h ↦ ?_⟩
  rw [h, zero_div, sub_zero]

/-- On `C^2` functions with `iteratedDeriv 2 y x ≠ 0`, `printedQuadGradStep` doubles the Newton-on-
`deriv` update: `printedQuadGradStep y x = 2 * (x - deriv y x / iteratedDeriv 2 y x)`. -/
theorem printedQuadGradStep_eq_two_mul_newton_deriv {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x)
    (h2 : iteratedDeriv 2 y x ≠ 0) :
    printedQuadGradStep y x = 2 * (x - deriv y x / iteratedDeriv 2 y x) := by
  rw [printedQuadGradStep_eq_two_mul_quadGradStep, quadGradStep_eq_newton_deriv hy h2]

/-- At any critical point `xStar` (`deriv y xStar = 0`) of a `C^2` function with
`iteratedDeriv 2 y xStar ≠ 0`, `printedQuadGradStep y xStar = 2 * xStar`. -/
theorem printedQuadGradStep_eq_two_mul_of_deriv_eq_zero {y : ℝ → ℝ} {xStar : ℝ}
    (hy : ContDiffAt ℝ 2 y xStar) (hcrit : deriv y xStar = 0)
    (h2 : iteratedDeriv 2 y xStar ≠ 0) :
    printedQuadGradStep y xStar = 2 * xStar := by
  rw [printedQuadGradStep_eq_two_mul_newton_deriv hy h2, hcrit, zero_div, sub_zero]

/-- General non-fixed-point discrepancy for `printedQuadGradStep`: at every nonzero critical point
`xStar ≠ 0` of a `C^2` function with `iteratedDeriv 2 y xStar ≠ 0`,
`printedQuadGradStep y xStar ≠ xStar`. -/
theorem printedQuadGradStep_ne_self_of_deriv_eq_zero {y : ℝ → ℝ} {xStar : ℝ}
    (hy : ContDiffAt ℝ 2 y xStar) (hcrit : deriv y xStar = 0)
    (h2 : iteratedDeriv 2 y xStar ≠ 0) (hxStar : xStar ≠ 0) :
    printedQuadGradStep y xStar ≠ xStar := by
  rw [printedQuadGradStep_eq_two_mul_of_deriv_eq_zero hy hcrit h2]
  exact fun h ↦ hxStar (by linarith)

/-- Concrete smooth counterexample for `printedQuadGradStep` on `y(t) = (t - 1)^2`: although `1` is
the unique strict global minimum with `deriv y 1 = 0` and `iteratedDeriv 2 y 1 = 2 > 0`,
`printedQuadGradStep` evaluates to `2 ≠ 1` at `x = 1` (and at every `x`), fails to hit the parabola
vertex at `x = 0` (`deriv = 2 ≠ 0`), whereas `quadGradStep` reaches `1` in one step from any `x`. -/
theorem printedQuadGradStep_shifted_sq_counterexample :
    let y : ℝ → ℝ := fun t ↦ (t - 1) ^ 2
    (∀ t : ℝ, t ≠ 1 → y 1 < y t) ∧
      deriv y 1 = 0 ∧
      iteratedDeriv 2 y 1 = 2 ∧
      (∀ x : ℝ, printedQuadGradStep y x = 2) ∧
      printedQuadGradStep y 1 ≠ 1 ∧
      deriv (quadDerivator y 0) (printedQuadGradStep y 0) = 2 ∧
      deriv (quadDerivator y 0) (printedQuadGradStep y 0) ≠ 0 ∧
      (∀ x : ℝ, quadGradStep y x = 1) := by
  intro y
  have hy_quad : y = fun t : ℝ ↦ 1 * t ^ 2 + (-2) * t + 1 := by ext t; dsimp only [y]; ring
  have hmin : ∀ t : ℝ, t ≠ 1 → y 1 < y t := fun t ht ↦ by
    dsimp only [y]
    linarith [sq_pos_of_ne_zero (sub_ne_zero.mpr ht), show ((1 : ℝ) - 1) ^ 2 = 0 by ring]
  have hd1 : deriv y 1 = 0 := by
    have hd := (deriv_shifted_sq 1 1).deriv; dsimp only [y]; rw [hd]; ring
  have hd2 : iteratedDeriv 2 y 1 = 2 := by
    have hcont : ContDiffAt ℝ 2 y 1 := by dsimp only [y]; fun_prop
    have ha2 : quadDerivA2 y 1 = 1 := by rw [hy_quad, quadDerivA2_quadratic]
    linarith [quadDerivA2_eq hcont]
  have hprint : ∀ x : ℝ, printedQuadGradStep y x = 2 := fun x ↦ by
    rw [printedQuadGradStep_def, hy_quad, quadDerivA1_quadratic, quadDerivA2_quadratic]; norm_num
  have hqstep : ∀ x : ℝ, quadGradStep y x = 1 := fun x ↦ by
    rw [quadGradStep_def, hy_quad, quadDerivA1_quadratic, quadDerivA2_quadratic]; norm_num
  have hderiv0 : deriv (quadDerivator y 0) (printedQuadGradStep y 0) = 2 := by
    rw [hprint 0, deriv_quadDerivator, hy_quad, quadDerivA2_quadratic, quadDerivA1_quadratic]
    norm_num
  exact ⟨hmin, hd1, hd2, hprint, by rw [hprint 1]; norm_num, hderiv0, by rw [hderiv0]; norm_num,
    hqstep⟩

/-- One-step abscissa exactness of `quadGradStep` on any quadratic polynomial
`t ↦ c2 * t^2 + c1 * t + c0`. -/
theorem quadGradStep_quadratic (c2 c1 c0 x : ℝ) :
    quadGradStep (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x = -c1 / (2 * c2) := by
  rw [quadGradStep_def, quadDerivA1_quadratic, quadDerivA2_quadratic]

/-- One-step ordinate exactness of `quadGradVertexVal` on a quadratic polynomial
`t ↦ c2 * t^2 + c1 * t + c0` with `c2 ≠ 0`. -/
theorem quadGradVertexVal_quadratic {c2 : ℝ} (hc2 : c2 ≠ 0) (c1 c0 x : ℝ) :
    quadGradVertexVal (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x = c0 - c1 ^ 2 / (4 * c2) := by
  rw [quadGradVertexVal_def, quadDerivA2_quadratic, quadDerivA1_quadratic, quadDerivA0_quadratic]
  field_simp [hc2]; ring

/-- Every iterate of order `n + 1` of `quadGradIter` on `t ↦ c2 * t^2 + c1 * t + c0` equals the
exact vertex `-c1 / (2 * c2)` regardless of the starting point `x0`. -/
theorem quadGradIter_quadratic_succ (c2 c1 c0 : ℝ) (n : ℕ) (x0 : ℝ) :
    quadGradIter (fun t ↦ c2 * t ^ 2 + c1 * t + c0) (n + 1) x0 = -c1 / (2 * c2) := by
  rw [quadGradIter_succ, quadGradStep_quadratic]

/-! ### 3. Local Quadratic Convergence of the Q-G Method -/

/-- Single-step quadratic error bound for the Q-G method: if `y` is `C^3` along the segment between
a critical point `xStar` (`deriv y xStar = 0`) and `x`, with `|iteratedDeriv 2 y x| ≥ m > 0` and
`|iteratedDeriv 3 y t| ≤ M3` strictly between `xStar` and `x`, then
`|quadGradStep y x - xStar| ≤ (M3 / (2 * m)) * |x - xStar|^2`. -/
theorem abs_quadGradStep_sub_le {y : ℝ → ℝ} {xStar x m M3 : ℝ}
    (hy : ∀ t ∈ Set.uIcc xStar x, ContDiffAt ℝ 3 y t) (hcrit : deriv y xStar = 0)
    (hm_pos : 0 < m) (hm : m ≤ |iteratedDeriv 2 y x|)
    (hM3 : ∀ t ∈ Set.uIoo xStar x, |iteratedDeriv 3 y t| ≤ M3) :
    |quadGradStep y x - xStar| ≤ (M3 / (2 * m)) * |x - xStar| ^ 2 := by
  have hy2_x : ContDiffAt ℝ 2 y x := (hy x Set.right_mem_uIcc).of_le (by norm_num)
  have h2_ne : iteratedDeriv 2 y x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hm)
  rcases eq_or_ne x xStar with rfl | hne
  · rw [(quadGradStep_eq_self_iff hy2_x h2_ne).mpr hcrit, sub_self, abs_zero, sq, mul_zero,
      mul_zero]
  · have hM3_nonneg : 0 ≤ M3 := by
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_uIoo.mpr hne.symm
      exact (abs_nonneg _).trans (hM3 t₀ ht₀)
    have hf : ∀ t ∈ Set.uIcc x xStar, ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) (deriv y) t :=
      fun t ht ↦ by rw [Set.uIcc_comm] at ht; exact contDiffAt_two_deriv_of_three (hy t ht)
    have hM : ∀ t ∈ Set.uIoo x xStar, |iteratedDeriv (1 + 1) (deriv y) t| ≤ M3 := fun t ht ↦ by
      rw [Set.uIoo_comm] at ht; rw [← iteratedDeriv_succ']; exact hM3 t ht
    have htaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hf hM
    rw [taylorWithinEval_one_univ_aux, hcrit, zero_sub, abs_neg] at htaylor
    have hd2_eq : deriv (deriv y) x = iteratedDeriv 2 y x := by
      rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
    rw [hd2_eq, abs_sub_comm xStar x] at htaylor
    have hstep_diff :
        quadGradStep y x - xStar =
          -(deriv y x + iteratedDeriv 2 y x * (xStar - x)) / iteratedDeriv 2 y x := by
      rw [quadGradStep_eq_newton_deriv hy2_x h2_ne]; field_simp [h2_ne]; ring
    rw [hstep_diff, abs_div, abs_neg]
    have hnum_nonneg : 0 ≤ M3 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ) := by
      positivity
    calc
      |deriv y x + iteratedDeriv 2 y x * (xStar - x)| / |iteratedDeriv 2 y x|
          ≤ (M3 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ)) /
              |iteratedDeriv 2 y x| := by gcongr
      _ ≤ (M3 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ)) / m :=
            div_le_div_of_nonneg_left hnum_nonneg hm_pos hm
      _ = (M3 / (2 * m)) * |x - xStar| ^ 2 := by norm_num [Nat.factorial]; ring

section QuadGradTrajectory

variable {y : ℝ → ℝ} {xStar r m M3 x0 : ℝ} (hr : 0 < r)
  (hy : ∀ t ∈ Metric.closedBall xStar r, ContDiffAt ℝ 3 y t) (hcrit : deriv y xStar = 0)
  (hm_pos : 0 < m) (hm : ∀ t ∈ Metric.closedBall xStar r, m ≤ |iteratedDeriv 2 y t|)
  (hM3 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 3 y t| ≤ M3)
  (hx0 : x0 ∈ Metric.closedBall xStar r) (hq : (M3 / (2 * m)) * |x0 - xStar| < 1)

include hr hy hcrit hm_pos hm hM3 hx0 hq

private lemma quadGradIter_ball_and_bound (n : ℕ) :
    quadGradIter y n x0 ∈ Metric.closedBall xStar r ∧
      |quadGradIter y n x0 - xStar| ≤
        ((M3 / (2 * m)) * |x0 - xStar|) ^ (2 ^ n - 1) * |x0 - xStar| := by
  have hxStar_mem : xStar ∈ Metric.closedBall xStar r := Metric.mem_closedBall_self hr.le
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 xStar hxStar_mem)
  set C := M3 / (2 * m)
  set q := C * |x0 - xStar|
  have hq_nonneg : 0 ≤ q := by positivity
  induction n with
  | zero => exact ⟨hx0, by simp⟩
  | succ n ih =>
    obtain ⟨hmem, hbound⟩ := ih
    set xn := quadGradIter y n x0
    have hseg := uIcc_subset_closedBall_left hmem
    have hstep := abs_quadGradStep_sub_le
      (fun t ht ↦ hy t (hseg ht)) hcrit hm_pos (hm xn hmem)
      (fun t ht ↦ hM3 t (hseg (Set.uIoo_subset_uIcc_self ht)))
    have hexp : 1 + 2 * (2 ^ n - 1) = 2 ^ (n + 1) - 1 := by
      have hpos : 1 ≤ 2 ^ n := Nat.one_le_two_pow; omega
    have hnext_bound : |quadGradIter y (n + 1) x0 - xStar| ≤
        q ^ (2 ^ (n + 1) - 1) * |x0 - xStar| := by
      rw [quadGradIter_succ]
      calc
        |quadGradStep y xn - xStar| ≤ C * |xn - xStar| ^ 2 := hstep
        _ ≤ C * (q ^ (2 ^ n - 1) * |x0 - xStar|) ^ 2 := by gcongr
        _ = (C * |x0 - xStar|) * q ^ (2 * (2 ^ n - 1)) * |x0 - xStar| := by ring
        _ = q ^ (1 + 2 * (2 ^ n - 1)) * |x0 - xStar| := by rw [pow_add, pow_one]
        _ = q ^ (2 ^ (n + 1) - 1) * |x0 - xStar| := by rw [hexp]
    refine ⟨?_, hnext_bound⟩
    rw [Metric.mem_closedBall, Real.dist_eq]
    have hx0_le_r : |x0 - xStar| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx0
    have hpow_le_one : q ^ (2 ^ (n + 1) - 1) ≤ 1 := pow_le_one₀ hq_nonneg hq.le
    calc
      |quadGradIter y (n + 1) x0 - xStar| ≤ q ^ (2 ^ (n + 1) - 1) * |x0 - xStar| := hnext_bound
      _ ≤ 1 * |x0 - xStar| := by gcongr
      _ ≤ r := by linarith

/-- Ball invariance of the Q-G trajectory under the local quadratic convergence hypotheses. -/
theorem quadGradIter_mem_closedBall (n : ℕ) : quadGradIter y n x0 ∈ Metric.closedBall xStar r :=
  (quadGradIter_ball_and_bound hr hy hcrit hm_pos hm hM3 hx0 hq n).1

/-- Stepwise quadratic error decay along the Q-G trajectory inside `Metric.closedBall xStar r`. -/
theorem abs_quadGradIter_succ_sub_le (n : ℕ) :
    |quadGradIter y (n + 1) x0 - xStar| ≤
      (M3 / (2 * m)) * |quadGradIter y n x0 - xStar| ^ 2 := by
  have hmem := quadGradIter_mem_closedBall hr hy hcrit hm_pos hm hM3 hx0 hq n
  have hseg := uIcc_subset_closedBall_left hmem
  rw [quadGradIter_succ]
  exact abs_quadGradStep_sub_le (fun t ht ↦ hy t (hseg ht)) hcrit hm_pos (hm _ hmem)
    (fun t ht ↦ hM3 t (hseg (Set.uIoo_subset_uIcc_self ht)))

/-- Doubly-exponential error bound `|quadGradIter y n x0 - xStar| ≤
((M3 / (2 * m)) * |x0 - xStar|)^(2^n - 1) * |x0 - xStar|` for the Q-G trajectory. -/
theorem abs_quadGradIter_sub_le (n : ℕ) :
    |quadGradIter y n x0 - xStar| ≤
      ((M3 / (2 * m)) * |x0 - xStar|) ^ (2 ^ n - 1) * |x0 - xStar| :=
  (quadGradIter_ball_and_bound hr hy hcrit hm_pos hm hM3 hx0 hq n).2

/-- Local quadratic convergence of `quadGradIter y n x0` to `xStar` as `n → ∞`. -/
theorem tendsto_quadGradIter :
    Filter.Tendsto (fun n ↦ quadGradIter y n x0) Filter.atTop (nhds xStar) := by
  have hxStar_mem : xStar ∈ Metric.closedBall xStar r := Metric.mem_closedBall_self hr.le
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 xStar hxStar_mem)
  set q := (M3 / (2 * m)) * |x0 - xStar|
  have hq_nonneg : 0 ≤ q := by positivity
  have hpow_tendsto : Filter.Tendsto (fun n : ℕ ↦ q ^ n * |x0 - xStar|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq_nonneg hq).mul_const |x0 - xStar|
  have habs_tendsto :
      Filter.Tendsto (fun n ↦ |quadGradIter y n x0 - xStar|) Filter.atTop (nhds 0) := by
    refine squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ ?_) hpow_tendsto
    have hb := abs_quadGradIter_sub_le hr hy hcrit hm_pos hm hM3 hx0 hq n
    have hmono : q ^ (2 ^ n - 1) ≤ q ^ n :=
      pow_le_pow_of_le_one hq_nonneg hq.le (two_pow_sub_one_ge_id n)
    exact hb.trans (mul_le_mul_of_nonneg_right hmono (abs_nonneg _))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_tendsto

end QuadGradTrajectory

/-! ### 4. Linear NR, Generalized NR, and Quadratic NR Obstruction -/

/-- Single step `x - y(x) / a_1(x)` of the Linear Newton-Raphson (L-NR) method, computing the root
of the Linear Derivator tangent line at `x`. -/
noncomputable def linearNRStep (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  x - y x / linearDerivA1 y x

/-- Definitional unfolding of `linearNRStep`. -/
theorem linearNRStep_def (y : ℝ → ℝ) (x : ℝ) :
    linearNRStep y x = x - y x / linearDerivA1 y x := by rfl

/-- `n`-th iterate of the Linear Newton-Raphson operator `linearNRStep y` starting from `x0`. -/
noncomputable def linearNRIter (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) : ℝ :=
  (linearNRStep y)^[n] x0

/-- Definitional unfolding of `linearNRIter`. -/
theorem linearNRIter_def (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    linearNRIter y n x0 = (linearNRStep y)^[n] x0 := by rfl

/-- Zeroth iterate of `linearNRIter` returns `x0`. -/
@[simp, grind =]
theorem linearNRIter_zero (y : ℝ → ℝ) (x0 : ℝ) :
    linearNRIter y 0 x0 = x0 := by rfl

/-- One-step recursion for `linearNRIter`. -/
@[simp, grind =]
theorem linearNRIter_succ (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    linearNRIter y (n + 1) x0 = linearNRStep y (linearNRIter y n x0) :=
  Function.iterate_succ_apply' (linearNRStep y) n x0

/-- When `y` is differentiable at `x`, `linearNRStep y x` coincides with the classical
Newton-Raphson update `x - y x / deriv y x`. -/
theorem linearNRStep_eq {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    linearNRStep y x = x - y x / deriv y x := by
  rw [linearNRStep_def, linearDerivA1_eq_deriv hy]

/-- Tangent-root property of L-NR: when `y` is differentiable at `x` with `deriv y x ≠ 0`,
`linearNRStep y x` is a root of `linearDerivator y x`. -/
theorem linearDerivator_linearNRStep {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x)
    (hd : deriv y x ≠ 0) :
    linearDerivator y x (linearNRStep y x) = 0 := by
  rw [linearDerivator_eq hy, linearNRStep_eq hy]; field_simp [hd]; ring

/-- Unique root characterization of `linearDerivator y x` when `y` is differentiable at `x` with
`deriv y x ≠ 0`. -/
theorem linearDerivator_eq_zero_iff {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x)
    (hd : deriv y x ≠ 0) (t : ℝ) :
    linearDerivator y x t = 0 ↔ t = linearNRStep y x := by
  rw [linearDerivator_eq hy, linearNRStep_eq hy]
  refine ⟨fun h ↦ ?_, ?_⟩
  · have hsub : y x / deriv y x = x - t := (div_eq_iff hd).mpr (by linarith)
    linarith
  · rintro rfl; field_simp [hd]; ring

/-- Fixed-point characterization of `linearNRStep` when `y` is differentiable at `x` and
`deriv y x ≠ 0`: `linearNRStep y x = x` if and only if `y x = 0`. -/
theorem linearNRStep_eq_self_iff {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x)
    (hd : deriv y x ≠ 0) :
    linearNRStep y x = x ↔ y x = 0 := by
  rw [linearNRStep_eq hy]
  refine ⟨fun h ↦ (div_eq_zero_iff.mp (by linarith)).resolve_right hd, fun h ↦ ?_⟩
  rw [h, zero_div, sub_zero]

/-- One-step affine exactness of `linearNRStep` for `t ↦ c1 * t + c0` with `c1 ≠ 0`. -/
theorem linearNRStep_affine {c1 : ℝ} (hc1 : c1 ≠ 0) (c0 x : ℝ) :
    linearNRStep (fun t ↦ c1 * t + c0) x = -c0 / c1 := by
  rw [linearNRStep_def, linearDerivA1_affine]; field_simp [hc1]; ring

/-- Evaluating an affine function `t ↦ c1 * t + c0` (`c1 ≠ 0`) at `linearNRStep` yields `0` in one
step from every `x`. -/
theorem eval_affine_linearNRStep {c1 : ℝ} (hc1 : c1 ≠ 0) (c0 x : ℝ) :
    (fun t ↦ c1 * t + c0) (linearNRStep (fun t ↦ c1 * t + c0) x) = 0 := by
  rw [linearNRStep_affine hc1]; field_simp [hc1]; ring

/-- Single-step quadratic error bound for L-NR: if `y` is `C^2` along `Set.uIcc xStar x`,
`y xStar = 0`, `|deriv y x| ≥ m > 0`, and `|iteratedDeriv 2 y t| ≤ M2` on `Set.uIoo xStar x`, then
`|linearNRStep y x - xStar| ≤ (M2 / (2 * m)) * |x - xStar|^2`. -/
theorem abs_linearNRStep_sub_le {y : ℝ → ℝ} {xStar x m M2 : ℝ}
    (hy : ∀ t ∈ Set.uIcc xStar x, ContDiffAt ℝ 2 y t) (hroot : y xStar = 0)
    (hm_pos : 0 < m) (hm : m ≤ |deriv y x|)
    (hM2 : ∀ t ∈ Set.uIoo xStar x, |iteratedDeriv 2 y t| ≤ M2) :
    |linearNRStep y x - xStar| ≤ (M2 / (2 * m)) * |x - xStar| ^ 2 := by
  have hdiff_x : DifferentiableAt ℝ y x := (hy x Set.right_mem_uIcc).differentiableAt (by simp)
  have hd_ne : deriv y x ≠ 0 := abs_pos.mp (lt_of_lt_of_le hm_pos hm)
  rcases eq_or_ne x xStar with rfl | hne
  · rw [(linearNRStep_eq_self_iff hdiff_x hd_ne).mpr hroot, sub_self, abs_zero, sq, mul_zero,
      mul_zero]
  · have hM2_nonneg : 0 ≤ M2 := by
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_uIoo.mpr hne.symm
      exact (abs_nonneg _).trans (hM2 t₀ ht₀)
    have hf : ∀ t ∈ Set.uIcc x xStar, ContDiffAt ℝ ((1 + 1 : ℕ) : WithTop ℕ∞) y t := fun t ht ↦ by
      rw [Set.uIcc_comm] at ht
      have heq : ((1 + 1 : ℕ) : WithTop ℕ∞) = 2 := by norm_num
      rw [heq]; exact hy t ht
    have hM : ∀ t ∈ Set.uIoo x xStar, |iteratedDeriv (1 + 1) y t| ≤ M2 := fun t ht ↦ by
      rw [Set.uIoo_comm] at ht; exact hM2 t ht
    have htaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 1) hf hM
    rw [taylorWithinEval_one_univ_aux, hroot, zero_sub, abs_neg, abs_sub_comm xStar x] at htaylor
    have hstep_diff :
        linearNRStep y x - xStar = -(y x + deriv y x * (xStar - x)) / deriv y x := by
      rw [linearNRStep_eq hdiff_x]; field_simp [hd_ne]; ring
    rw [hstep_diff, abs_div, abs_neg]
    have hnum_nonneg : 0 ≤ M2 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ) := by
      positivity
    calc
      |y x + deriv y x * (xStar - x)| / |deriv y x|
          ≤ (M2 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ)) / |deriv y x| := by gcongr
      _ ≤ (M2 * |x - xStar| ^ (1 + 1) / (Nat.factorial (1 + 1) : ℝ)) / m :=
            div_le_div_of_nonneg_left hnum_nonneg hm_pos hm
      _ = (M2 / (2 * m)) * |x - xStar| ^ 2 := by norm_num [Nat.factorial]; ring

/-- Relational specification of a Generalized Newton-Raphson step with respect to an arbitrary
`derivator` family: `xNext` is a real root of `derivator y x` minimizing distance `|xNext - x|`
among all real roots of `derivator y x`. -/
def isGenNRStep (derivator : (ℝ → ℝ) → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x xNext : ℝ) : Prop :=
  derivator y x xNext = 0 ∧ ∀ r : ℝ, derivator y x r = 0 → |xNext - x| ≤ |r - x|

/-- Definitional unfolding of `isGenNRStep`. -/
theorem isGenNRStep_def (derivator : (ℝ → ℝ) → ℝ → ℝ → ℝ) (y : ℝ → ℝ) (x xNext : ℝ) :
    isGenNRStep derivator y x xNext =
      (derivator y x xNext = 0 ∧ ∀ r : ℝ, derivator y x r = 0 → |xNext - x| ≤ |r - x|) := by rfl

/-- Logical characterization of `isGenNRStep`. -/
@[simp, grind =]
theorem isGenNRStep_iff {derivator : (ℝ → ℝ) → ℝ → ℝ → ℝ} {y : ℝ → ℝ} {x xNext : ℝ} :
    isGenNRStep derivator y x xNext ↔
      derivator y x xNext = 0 ∧ ∀ r : ℝ, derivator y x r = 0 → |xNext - x| ≤ |r - x| := by rfl

/-- When `y` is differentiable at `x` with `deriv y x ≠ 0`, `linearNRStep y x` satisfies the
Generalized NR relational step `isGenNRStep linearDerivator y x`. -/
theorem isGenNRStep_linearNRStep {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x)
    (hd : deriv y x ≠ 0) :
    isGenNRStep linearDerivator y x (linearNRStep y x) := by
  rw [isGenNRStep_iff]
  refine ⟨linearDerivator_linearNRStep hy hd, fun r hr ↦ ?_⟩
  rw [(linearDerivator_eq_zero_iff hy hd r).mp hr]

/-- Translation-invariant discriminant identity for the Quadratic Derivator of a `C^2` function:
`a_1(x)^2 - 4 * a_2(x) * a_0(x) = (deriv y x)^2 - 2 * y x * iteratedDeriv 2 y x`. -/
theorem quadDeriv_discriminant_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    (quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x =
      (deriv y x) ^ 2 - 2 * y x * iteratedDeriv 2 y x := by
  rw [quadDerivA2_eq hy, quadDerivA1_eq hy, quadDerivA0_eq hy]; ring

/-- Quadratic NR real-root obstruction: whenever `(quadDerivA1 y x)^2 -
4 * quadDerivA2 y x * quadDerivA0 y x < 0`, the Quadratic Derivator `quadDerivator y x` has no real
roots. -/
theorem quadDerivator_ne_zero_of_disc_neg {y : ℝ → ℝ} {x : ℝ}
    (hdisc : (quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x < 0) (r : ℝ) :
    quadDerivator y x r ≠ 0 := by
  intro hr; rw [quadDerivator_def] at hr
  have h4 :
      4 * quadDerivA2 y x * (quadDerivA2 y x * r ^ 2 + quadDerivA1 y x * r + quadDerivA0 y x) =
        (2 * quadDerivA2 y x * r + quadDerivA1 y x) ^ 2 -
          ((quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x) := by ring
  rw [hr, mul_zero] at h4
  nlinarith [sq_nonneg (2 * quadDerivA2 y x * r + quadDerivA1 y x)]

/-- Whenever `(quadDerivA1 y x)^2 - 4 * quadDerivA2 y x * quadDerivA0 y x < 0`, no real Generalized
NR step exists for `quadDerivator` at `x`. -/
theorem not_exists_isGenNRStep_quadDerivator_of_disc_neg {y : ℝ → ℝ} {x : ℝ}
    (hdisc : (quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x < 0) :
    ¬ ∃ xNext : ℝ, isGenNRStep quadDerivator y x xNext := by
  rintro ⟨xNext, hxNext⟩
  exact quadDerivator_ne_zero_of_disc_neg hdisc xNext (isGenNRStep_iff.mp hxNext).1

/-- Taylor-form Quadratic NR obstruction: for `y` of class `C^2` at `x`, if
`(deriv y x)^2 - 2 * y x * iteratedDeriv 2 y x < 0`, then `quadDerivator y x` has no real roots and
admits no real Generalized NR step at `x`. -/
theorem not_exists_isGenNRStep_quadDerivator_of_taylor_disc_neg {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 2 y x) (hdisc : (deriv y x) ^ 2 - 2 * y x * iteratedDeriv 2 y x < 0) :
    (∀ r : ℝ, quadDerivator y x r ≠ 0) ∧
      ¬ ∃ xNext : ℝ, isGenNRStep quadDerivator y x xNext := by
  have hdisc' : (quadDerivA1 y x) ^ 2 - 4 * quadDerivA2 y x * quadDerivA0 y x < 0 := by
    rwa [quadDeriv_discriminant_eq hy]
  exact ⟨quadDerivator_ne_zero_of_disc_neg hdisc',
    not_exists_isGenNRStep_quadDerivator_of_disc_neg hdisc'⟩

/-! ### 5. Cubic Newton-Raphson (C-NR) Method and Cubic Exactness -/

/-- Single step of the Cubic Newton-Raphson (C-NR) method, selecting via `closestRealCubicRoot` the
real root of `cubicDerivator y x` closest to `x`. -/
noncomputable def cubicNRStep (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  closestRealCubicRoot (cubicDerivA3 y x) (cubicDerivA2 y x) (cubicDerivA1 y x)
    (cubicDerivA0 y x) x

/-- Definitional unfolding of `cubicNRStep`. -/
theorem cubicNRStep_def (y : ℝ → ℝ) (x : ℝ) :
    cubicNRStep y x =
      closestRealCubicRoot (cubicDerivA3 y x) (cubicDerivA2 y x) (cubicDerivA1 y x)
        (cubicDerivA0 y x) x := by rfl

/-- `n`-th iterate of the Cubic Newton-Raphson operator `cubicNRStep y` starting from `x0`. -/
noncomputable def cubicNRIter (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) : ℝ :=
  (cubicNRStep y)^[n] x0

/-- Definitional unfolding of `cubicNRIter`. -/
theorem cubicNRIter_def (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    cubicNRIter y n x0 = (cubicNRStep y)^[n] x0 := by rfl

/-- Zeroth iterate of `cubicNRIter` returns `x0`. -/
@[simp, grind =]
theorem cubicNRIter_zero (y : ℝ → ℝ) (x0 : ℝ) :
    cubicNRIter y 0 x0 = x0 := by rfl

/-- One-step recursion for `cubicNRIter`. -/
@[simp, grind =]
theorem cubicNRIter_succ (y : ℝ → ℝ) (n : ℕ) (x0 : ℝ) :
    cubicNRIter y (n + 1) x0 = cubicNRStep y (cubicNRIter y n x0) :=
  Function.iterate_succ_apply' (cubicNRStep y) n x0

/-- When `cubicDerivA3 y x = 0`, `cubicNRStep y x` returns `x`. -/
theorem cubicNRStep_of_cubicDerivA3_eq_zero {y : ℝ → ℝ} {x : ℝ} (ha3 : cubicDerivA3 y x = 0) :
    cubicNRStep y x = x := by
  rw [cubicNRStep_def, ha3, closestRealCubicRoot_zero_left]

/-- For `cubicDerivA3 y x ≠ 0`, `cubicNRStep y x` is an exact real root of `cubicDerivator y x`. -/
theorem cubicDerivator_cubicNRStep {y : ℝ → ℝ} {x : ℝ} (ha3 : cubicDerivA3 y x ≠ 0) :
    cubicDerivator y x (cubicNRStep y x) = 0 := by
  rw [cubicDerivator_def, cubicNRStep_def]; exact evalCubic_closestRealCubicRoot ha3 _ _ _ _

/-- Distance-minimality of `cubicNRStep`: when `cubicDerivA3 y x ≠ 0`, `cubicNRStep y x` is at
least as close to `x` as any real root `r` of `cubicDerivator y x`. -/
theorem abs_cubicNRStep_sub_le {y : ℝ → ℝ} {x r : ℝ} (ha3 : cubicDerivA3 y x ≠ 0)
    (hr : cubicDerivator y x r = 0) :
    |cubicNRStep y x - x| ≤ |r - x| := by
  rw [cubicNRStep_def]; rw [cubicDerivator_def] at hr
  exact abs_closestRealCubicRoot_sub_le ha3 hr

/-- Tie-breaking order of `cubicNRStep`: if `cubicDerivA3 y x ≠ 0` and `r` is a real root of
`cubicDerivator y x` at equal distance from `x`, then `cubicNRStep y x ≤ r`. -/
theorem cubicNRStep_le_of_abs_eq {y : ℝ → ℝ} {x r : ℝ} (ha3 : cubicDerivA3 y x ≠ 0)
    (hr : cubicDerivator y x r = 0) (heq : |r - x| = |cubicNRStep y x - x|) :
    cubicNRStep y x ≤ r := by
  rw [cubicNRStep_def] at heq ⊢; rw [cubicDerivator_def] at hr
  exact closestRealCubicRoot_le_of_abs_eq ha3 hr heq

/-- For `cubicDerivA3 y x ≠ 0`, `cubicNRStep y x` satisfies `isGenNRStep cubicDerivator y x`. -/
theorem isGenNRStep_cubicNRStep {y : ℝ → ℝ} {x : ℝ} (ha3 : cubicDerivA3 y x ≠ 0) :
    isGenNRStep cubicDerivator y x (cubicNRStep y x) :=
  isGenNRStep_iff.mpr ⟨cubicDerivator_cubicNRStep ha3, fun _ hr ↦ abs_cubicNRStep_sub_le ha3 hr⟩

/-- When `y` is `C^3` at `x` with `iteratedDeriv 3 y x ≠ 0`, `cubicDerivA3 y x ≠ 0`. -/
theorem cubicDerivA3_ne_zero_of_iteratedDeriv_three_ne_zero {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 3 y x) (h3 : iteratedDeriv 3 y x ≠ 0) :
    cubicDerivA3 y x ≠ 0 := by
  rw [cubicDerivA3_eq hy]; exact div_ne_zero h3 (by norm_num)

/-- When `y` is `C^3` at `x` with `iteratedDeriv 3 y x ≠ 0`, `cubicNRStep y x` is a real root of
`cubicDerivator y x` satisfying `isGenNRStep cubicDerivator y x`. -/
theorem isGenNRStep_cubicNRStep_of_contDiffAt {y : ℝ → ℝ} {x : ℝ}
    (hy : ContDiffAt ℝ 3 y x) (h3 : iteratedDeriv 3 y x ≠ 0) :
    isGenNRStep cubicDerivator y x (cubicNRStep y x) :=
  isGenNRStep_cubicNRStep (cubicDerivA3_ne_zero_of_iteratedDeriv_three_ne_zero hy h3)

/-- Fixed-point property of `cubicNRStep` at any `C^3` root `y x = 0`. -/
theorem cubicNRStep_eq_self_of_eq_zero {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x)
    (hx : y x = 0) :
    cubicNRStep y x = x := by
  by_cases ha3 : cubicDerivA3 y x = 0
  · exact cubicNRStep_of_cubicDerivA3_eq_zero ha3
  · rw [cubicNRStep_def]
    have hself : cubicDerivator y x x = 0 := by rw [cubicDerivator_self hy, hx]
    rw [cubicDerivator_def] at hself
    exact closestRealCubicRoot_self ha3 hself

/-- Exact fixed-point characterization of `cubicNRStep` when `y` is `C^3` at `x` and
`iteratedDeriv 3 y x ≠ 0`: `cubicNRStep y x = x` if and only if `y x = 0`. -/
theorem cubicNRStep_eq_self_iff {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x)
    (h3 : iteratedDeriv 3 y x ≠ 0) :
    cubicNRStep y x = x ↔ y x = 0 := by
  refine ⟨fun h ↦ ?_, cubicNRStep_eq_self_of_eq_zero hy⟩
  have hroot := cubicDerivator_cubicNRStep
    (cubicDerivA3_ne_zero_of_iteratedDeriv_three_ne_zero hy h3)
  rwa [h, cubicDerivator_self hy] at hroot

/-- Taylor-increment shift-invariance formula for C-NR: when `y` is `C^3` at `x`, `cubicNRStep y x`
equals `x` plus the closest real root to `0` of the centered third-order Taylor cubic
`(iteratedDeriv 3 y x / 6) * u^3 + (iteratedDeriv 2 y x / 2) * u^2 + deriv y x * u + y x = 0`. -/
theorem cubicNRStep_eq_add_closestRealCubicRoot {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicNRStep y x =
      x + closestRealCubicRoot (iteratedDeriv 3 y x / 6) (iteratedDeriv 2 y x / 2)
        (deriv y x) (y x) 0 := by
  by_cases h3 : iteratedDeriv 3 y x = 0
  · have ha3 : cubicDerivA3 y x = 0 := by rw [cubicDerivA3_eq hy, h3, zero_div]
    rw [cubicNRStep_of_cubicDerivA3_eq_zero ha3, h3, zero_div, closestRealCubicRoot_zero_left,
      add_zero]
  · have ha3 : cubicDerivA3 y x ≠ 0 := cubicDerivA3_ne_zero_of_iteratedDeriv_three_ne_zero hy h3
    have hb3 : iteratedDeriv 3 y x / 6 ≠ 0 := div_ne_zero h3 (by norm_num)
    set r1 := cubicNRStep y x
    set u2 := closestRealCubicRoot (iteratedDeriv 3 y x / 6) (iteratedDeriv 2 y x / 2)
      (deriv y x) (y x) 0
    have hbridge : ∀ r : ℝ,
        cubicDerivator y x r =
          (iteratedDeriv 3 y x / 6) * (r - x) ^ 3 + (iteratedDeriv 2 y x / 2) * (r - x) ^ 2 +
            deriv y x * (r - x) + y x := fun r ↦ by rw [cubicDerivator_eq hy r]; ring
    have hu1_root :
        (iteratedDeriv 3 y x / 6) * (r1 - x) ^ 3 + (iteratedDeriv 2 y x / 2) * (r1 - x) ^ 2 +
          deriv y x * (r1 - x) + y x = 0 := by
      rw [← hbridge r1]; exact cubicDerivator_cubicNRStep ha3
    have hu2_root :
        (iteratedDeriv 3 y x / 6) * u2 ^ 3 + (iteratedDeriv 2 y x / 2) * u2 ^ 2 +
          deriv y x * u2 + y x = 0 := evalCubic_closestRealCubicRoot hb3 _ _ _ 0
    have hr2_root : cubicDerivator y x (x + u2) = 0 := by
      rw [hbridge (x + u2), add_sub_cancel_left]; exact hu2_root
    have hle1 : |r1 - x| ≤ |u2| := by simpa using abs_cubicNRStep_sub_le ha3 hr2_root
    have hle2 : |u2| ≤ |r1 - x| := by
      simpa [u2] using abs_closestRealCubicRoot_sub_le hb3 (x := 0) hu1_root
    have habs_eq1 : |(x + u2) - x| = |r1 - x| := by simpa using le_antisymm hle2 hle1
    have habs_eq2 : |(r1 - x) - 0| = |u2 - 0| := by simpa using (le_antisymm hle2 hle1).symm
    have hord1 : r1 ≤ x + u2 := cubicNRStep_le_of_abs_eq ha3 hr2_root habs_eq1
    have hord2 : u2 ≤ r1 - x := closestRealCubicRoot_le_of_abs_eq hb3 hu1_root habs_eq2
    linarith

/-- On any cubic polynomial `P(t) = c3 * t^3 + c2 * t^2 + c1 * t + c0`, `cubicNRStep P x0`
reduces directly to `closestRealCubicRoot c3 c2 c1 c0 x0`. -/
theorem cubicNRStep_cubic_eq_closestRealCubicRoot (c3 c2 c1 c0 x0 : ℝ) :
    cubicNRStep (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x0 =
      closestRealCubicRoot c3 c2 c1 c0 x0 := by
  rw [cubicNRStep_def, cubicDerivA3_cubic, cubicDerivA2_cubic, cubicDerivA1_cubic,
    cubicDerivA0_cubic]

/-- One-step root exactness of C-NR on cubic polynomials: for every `c3 ≠ 0` and every initial
guess `x0 : ℝ`, `cubicNRStep` produces an exact real root of `t ↦ c3 * t^3 + c2 * t^2 + c1 * t + c0`
in a single iteration. -/
theorem eval_cubic_cubicNRStep {c3 : ℝ} (hc3 : c3 ≠ 0) (c2 c1 c0 x0 : ℝ) :
    (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0)
      (cubicNRStep (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x0) = 0 := by
  rw [cubicNRStep_cubic_eq_closestRealCubicRoot]
  exact evalCubic_closestRealCubicRoot hc3 c2 c1 c0 x0

/-- Distance-minimality of the one-step C-NR solution on cubic polynomials: for `c3 ≠ 0`,
`cubicNRStep` selects a real root of `P` closest to `x0`. -/
theorem abs_cubicNRStep_cubic_sub_le {c3 : ℝ} (hc3 : c3 ≠ 0) {c2 c1 c0 r : ℝ}
    (hr : c3 * r ^ 3 + c2 * r ^ 2 + c1 * r + c0 = 0) (x0 : ℝ) :
    |cubicNRStep (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x0 - x0| ≤ |r - x0| := by
  rw [cubicNRStep_cubic_eq_closestRealCubicRoot]
  exact abs_closestRealCubicRoot_sub_le hc3 hr

/-- Immediate stationarity after one C-NR step on any cubic polynomial (`c3 ≠ 0`): for all `n : ℕ`,
`cubicNRIter P (n + 1) x0 = cubicNRStep P x0`. -/
theorem cubicNRIter_cubic_succ {c3 : ℝ} (hc3 : c3 ≠ 0) (c2 c1 c0 : ℝ) (n : ℕ) (x0 : ℝ) :
    cubicNRIter (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) (n + 1) x0 =
      cubicNRStep (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x0 := by
  set P : ℝ → ℝ := fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0
  induction n with
  | zero => simp
  | succ n ih =>
    rw [cubicNRIter_succ, ih]
    have hcont : ContDiffAt ℝ 3 P (cubicNRStep P x0) := by dsimp only [P]; fun_prop
    exact cubicNRStep_eq_self_of_eq_zero hcont (eval_cubic_cubicNRStep hc3 c2 c1 c0 x0)

/-- Global one-step convergence of C-NR to `xStar` from every `x0 : ℝ` whenever a cubic polynomial
(`c3 ≠ 0`) has a unique real root `xStar`. -/
theorem cubicNRStep_cubic_eq_of_unique_root {c3 : ℝ} (hc3 : c3 ≠ 0) {c2 c1 c0 xStar : ℝ}
    (huniq : ∀ t : ℝ, c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 = 0 ↔ t = xStar) (x0 : ℝ) :
    cubicNRStep (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x0 = xStar :=
  (huniq _).mp (eval_cubic_cubicNRStep hc3 c2 c1 c0 x0)

/-- Concrete smooth witness contrasting Quadratic NR obstruction with one-step Cubic NR success:
for `y(t) = t^3 + t^2 + 4`, `-2` is an exact real root (`y(-2) = 0`), yet at `x = 0` the Quadratic
Derivator `quadDerivator y 0 r = r^2 + 4 > 0` has no real roots (so Q-NR fails to produce a real
iterate), whereas `cubicNRStep y 0 = -2` finds the exact root in one step. -/
theorem quadNR_obstruction_witness :
    let y : ℝ → ℝ := fun t ↦ t ^ 3 + t ^ 2 + 4
    y (-2) = 0 ∧
      (∀ r : ℝ, quadDerivator y 0 r = r ^ 2 + 4) ∧
      (∀ r : ℝ, quadDerivator y 0 r ≠ 0) ∧
      (¬ ∃ xNext : ℝ, isGenNRStep quadDerivator y 0 xNext) ∧
      cubicNRStep y 0 = -2 := by
  intro y
  have hy_cub : y = fun t : ℝ ↦ 1 * t ^ 3 + 1 * t ^ 2 + 0 * t + 4 := by ext t; dsimp only [y]; ring
  have hy_root : y (-2) = 0 := by dsimp only [y]; norm_num
  have hcont3 : ContDiffAt ℝ 3 y 0 := by dsimp only [y]; fun_prop
  have hcont2 : ContDiffAt ℝ 2 y 0 := hcont3.of_le (by norm_num)
  have hy0 : y 0 = 4 := by dsimp only [y]; norm_num
  have ha3 : cubicDerivA3 y 0 = 1 := by rw [hy_cub, cubicDerivA3_cubic]
  have ha2 : cubicDerivA2 y 0 = 1 := by rw [hy_cub, cubicDerivA2_cubic]
  have ha1 : cubicDerivA1 y 0 = 0 := by rw [hy_cub, cubicDerivA1_cubic]
  have hd3 : iteratedDeriv 3 y 0 = 6 := by linarith [cubicDerivA3_eq hcont3]
  have hd2 : iteratedDeriv 2 y 0 = 2 := by linarith [cubicDerivA2_eq hcont3]
  have hd1 : deriv y 0 = 0 := by linarith [cubicDerivA1_eq hcont3]
  have hq : ∀ r : ℝ, quadDerivator y 0 r = r ^ 2 + 4 := fun r ↦ by
    rw [quadDerivator_eq hcont2 r, hy0, hd1, hd2]; ring
  have hdisc : (deriv y 0) ^ 2 - 2 * y 0 * iteratedDeriv 2 y 0 < 0 := by
    rw [hy0, hd1, hd2]; norm_num
  obtain ⟨hne, hno_step⟩ := not_exists_isGenNRStep_quadDerivator_of_taylor_disc_neg hcont2 hdisc
  have hcnr : cubicNRStep y 0 = -2 := by
    rw [hy_cub]
    refine cubicNRStep_cubic_eq_of_unique_root one_ne_zero (fun t ↦ ?_) 0
    have hfac : 1 * t ^ 3 + 1 * t ^ 2 + 0 * t + 4 = (t - (-2)) * ((t - 1 / 2) ^ 2 + 7 / 4) := by
      ring
    rw [hfac, mul_eq_zero, sub_eq_zero]
    have hpos : 0 < (t - 1 / 2) ^ 2 + 7 / 4 := by positivity
    exact ⟨fun h ↦ h.resolve_right hpos.ne', Or.inl⟩
  exact ⟨hy_root, hq, hne, hno_step, hcnr⟩

/-! ### 6. Local Fourth-Order Convergence of the C-NR Method -/

private noncomputable def cubicDivDiff (y : ℝ → ℝ) (x t1 t2 : ℝ) : ℝ :=
  deriv y x + (iteratedDeriv 2 y x / 2) * ((t1 - x) + (t2 - x)) +
    (iteratedDeriv 3 y x / 6) * ((t1 - x) ^ 2 + (t1 - x) * (t2 - x) + (t2 - x) ^ 2)

private lemma cubicDerivator_sub_factor {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x)
    (t1 t2 : ℝ) :
    cubicDerivator y x t1 - cubicDerivator y x t2 = (t1 - t2) * cubicDivDiff y x t1 t2 := by
  rw [cubicDerivator_eq hy t1, cubicDerivator_eq hy t2]; dsimp only [cubicDivDiff]; ring

private lemma abs_cubicDivDiff_sub_deriv_le {y : ℝ → ℝ} {x M2 M3 t1 t2 R : ℝ}
    (hd2 : |iteratedDeriv 2 y x| ≤ M2) (hd3 : |iteratedDeriv 3 y x| ≤ M3) (hR : 0 ≤ R)
    (hu1 : |t1 - x| ≤ R) (hu2 : |t2 - x| ≤ R) :
    |cubicDivDiff y x t1 t2 - deriv y x| ≤ M2 * R + (M3 / 2) * R ^ 2 := by
  set u1 := t1 - x
  set u2 := t2 - x
  have hM2_nonneg : 0 ≤ M2 := (abs_nonneg _).trans hd2
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans hd3
  have hsum1 : |u1 + u2| ≤ 2 * R := by linarith [abs_add_le u1 u2]
  have hsum2 : |u1 ^ 2 + u1 * u2 + u2 ^ 2| ≤ 3 * R ^ 2 := by
    have h1 : |u1| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu1 2
    have h2 : |u1| * |u2| ≤ R * R := mul_le_mul hu1 hu2 (abs_nonneg _) hR
    have h3 : |u2| ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (abs_nonneg _) hu2 2
    calc
      |u1 ^ 2 + u1 * u2 + u2 ^ 2| ≤ |u1 ^ 2 + u1 * u2| + |u2 ^ 2| := abs_add_le _ _
      _ ≤ |u1 ^ 2| + |u1 * u2| + |u2 ^ 2| := by linarith [abs_add_le (u1 ^ 2) (u1 * u2)]
      _ = |u1| ^ 2 + |u1| * |u2| + |u2| ^ 2 := by rw [abs_pow, abs_mul, abs_pow]
      _ ≤ 3 * R ^ 2 := by linarith
  have hterm1 : |(iteratedDeriv 2 y x / 2) * (u1 + u2)| ≤ M2 * R := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
    calc
      |iteratedDeriv 2 y x| / 2 * |u1 + u2| ≤ M2 / 2 * (2 * R) :=
        mul_le_mul (div_le_div_of_nonneg_right hd2 (by norm_num)) hsum1 (abs_nonneg _)
          (by positivity)
      _ = M2 * R := by ring
  have hterm2 : |(iteratedDeriv 3 y x / 6) * (u1 ^ 2 + u1 * u2 + u2 ^ 2)| ≤ (M3 / 2) * R ^ 2 := by
    rw [abs_mul, abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 6)]
    calc
      |iteratedDeriv 3 y x| / 6 * |u1 ^ 2 + u1 * u2 + u2 ^ 2| ≤ M3 / 6 * (3 * R ^ 2) :=
        mul_le_mul (div_le_div_of_nonneg_right hd3 (by norm_num)) hsum2 (abs_nonneg _)
          (by positivity)
      _ = (M3 / 2) * R ^ 2 := by ring
  have hsub_eq : cubicDivDiff y x t1 t2 - deriv y x =
      (iteratedDeriv 2 y x / 2) * (u1 + u2) +
        (iteratedDeriv 3 y x / 6) * (u1 ^ 2 + u1 * u2 + u2 ^ 2) := by
    dsimp only [cubicDivDiff, u1, u2]; ring
  rw [hsub_eq]; exact (abs_add_le _ _).trans (by linarith)

private lemma abs_cubicDerivator_root_le_taylor {y : ℝ → ℝ} {xStar x M4 : ℝ}
    (hy : ∀ t ∈ Set.uIcc xStar x, ContDiffAt ℝ 4 y t) (hroot : y xStar = 0)
    (hM4 : ∀ t ∈ Set.uIoo xStar x, |iteratedDeriv 4 y t| ≤ M4) :
    |cubicDerivator y x xStar| ≤ (M4 / 24) * |x - xStar| ^ 4 := by
  have hy3_x : ContDiffAt ℝ 3 y x := (hy x Set.right_mem_uIcc).of_le (by norm_num)
  have hf : ∀ t ∈ Set.uIcc x xStar, ContDiffAt ℝ ((3 + 1 : ℕ) : WithTop ℕ∞) y t := fun t ht ↦ by
    rw [Set.uIcc_comm] at ht
    have heq : ((3 + 1 : ℕ) : WithTop ℕ∞) = 4 := by norm_num
    rw [heq]; exact hy t ht
  have hM : ∀ t ∈ Set.uIoo x xStar, |iteratedDeriv (3 + 1) y t| ≤ M4 := fun t ht ↦ by
    rw [Set.uIoo_comm] at ht; exact hM4 t ht
  have htaylor := TauCeti.abs_sub_taylorWithinEval_le (n := 3) hf hM
  rw [← cubicDerivator_eq_taylorWithinEval hy3_x xStar, hroot, zero_sub, abs_neg,
    abs_sub_comm xStar x] at htaylor
  calc
    |cubicDerivator y x xStar| ≤ M4 * |x - xStar| ^ (3 + 1) / (Nat.factorial (3 + 1) : ℝ) :=
      htaylor
    _ = (M4 / 24) * |x - xStar| ^ 4 := by norm_num [Nat.factorial]; ring

/-- Fourth-order error bound for any real root `xNext` of `cubicDerivator y x` satisfying
`|xNext - x| ≤ |xStar - x|` near a simple root `xStar` of `y`. -/
theorem abs_sub_le_fourth_order_of_cubicDerivator_eq_zero {y : ℝ → ℝ}
    {xStar x xNext m1 M2 M3 M4 : ℝ}
    (hy : ∀ t ∈ Set.uIcc xStar x, ContDiffAt ℝ 4 y t) (hroot : y xStar = 0)
    (hm1_pos : 0 < m1) (hm1 : m1 ≤ |deriv y x|)
    (hM2 : |iteratedDeriv 2 y x| ≤ M2) (hM3 : |iteratedDeriv 3 y x| ≤ M3)
    (hM4 : ∀ t ∈ Set.uIoo xStar x, |iteratedDeriv 4 y t| ≤ M4)
    (hsmall : M2 * |x - xStar| + (M3 / 2) * |x - xStar| ^ 2 ≤ m1 / 2)
    (hxNext_root : cubicDerivator y x xNext = 0) (hxNext_close : |xNext - x| ≤ |xStar - x|) :
    |xNext - xStar| ≤ (M4 / (12 * m1)) * |x - xStar| ^ 4 := by
  rcases eq_or_ne x xStar with rfl | hne
  · rw [sub_self, abs_zero] at hxNext_close ⊢
    have hxNext_eq : xNext = x :=
      sub_eq_zero.mp (abs_eq_zero.mp (le_antisymm hxNext_close (abs_nonneg _)))
    simp [hxNext_eq]
  · have hM4_nonneg : 0 ≤ M4 := by
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_uIoo.mpr hne.symm
      exact (abs_nonneg _).trans (hM4 t₀ ht₀)
    have hy3_x : ContDiffAt ℝ 3 y x := (hy x Set.right_mem_uIcc).of_le (by norm_num)
    have hfac := cubicDerivator_sub_factor hy3_x xNext xStar
    rw [hxNext_root, zero_sub] at hfac
    set Q := cubicDivDiff y x xNext xStar
    have hv : |xStar - x| ≤ |x - xStar| := by rw [abs_sub_comm]
    have hpert : |Q - deriv y x| ≤ m1 / 2 :=
      (abs_cubicDivDiff_sub_deriv_le hM2 hM3 (abs_nonneg _) (hxNext_close.trans hv) hv).trans
        hsmall
    have hQ_ge : m1 / 2 ≤ |Q| := by
      have htri : |deriv y x| ≤ |Q| + |deriv y x - Q| := by
        simpa using abs_add_le Q (deriv y x - Q)
      rw [abs_sub_comm] at htri; linarith
    have hQ_pos : 0 < |Q| := lt_of_lt_of_le (by positivity) hQ_ge
    have hprod_abs : |xNext - xStar| * |Q| ≤ (M4 / 24) * |x - xStar| ^ 4 := by
      rw [← abs_mul, ← hfac, abs_neg]; exact abs_cubicDerivator_root_le_taylor hy hroot hM4
    calc
      |xNext - xStar| ≤ ((M4 / 24) * |x - xStar| ^ 4) / |Q| := (le_div_iff₀ hQ_pos).mpr hprod_abs
      _ ≤ ((M4 / 24) * |x - xStar| ^ 4) / (m1 / 2) :=
            div_le_div_of_nonneg_left (by positivity) (by positivity) hQ_ge
      _ = (M4 / (12 * m1)) * |x - xStar| ^ 4 := by field_simp [hm1_pos.ne']; ring

/-- Single-step local fourth-order error bound for the Cubic Newton-Raphson method (`cubicNRStep`):
near a simple root `xStar` (`y xStar = 0`, `m1 ≤ |deriv y x|`) with `iteratedDeriv 3 y x ≠ 0`,
under smallness of `|x - xStar|` the osculating Cubic Derivator admits a unique real root inside the
monotonicity neighborhood of `x` and `cubicNRStep y x` selects it, achieving
`|cubicNRStep y x - xStar| ≤ (M4 / (12 * m1)) * |x - xStar|^4`. -/
theorem abs_cubicNRStep_sub_le_fourth_order {y : ℝ → ℝ} {xStar x m1 M2 M3 M4 : ℝ}
    (hy : ∀ t ∈ Set.uIcc xStar x, ContDiffAt ℝ 4 y t) (hroot : y xStar = 0)
    (hm1_pos : 0 < m1) (hm1 : m1 ≤ |deriv y x|)
    (hM2 : |iteratedDeriv 2 y x| ≤ M2) (hM3 : |iteratedDeriv 3 y x| ≤ M3)
    (hM4 : ∀ t ∈ Set.uIoo xStar x, |iteratedDeriv 4 y t| ≤ M4)
    (h3_ne : iteratedDeriv 3 y x ≠ 0)
    (hsmall1 : 2 * M2 * |x - xStar| + 2 * M3 * |x - xStar| ^ 2 ≤ m1 / 2)
    (hsmall2 : (M4 / (12 * m1)) * |x - xStar| ^ 3 ≤ 1) :
    |cubicNRStep y x - xStar| ≤ (M4 / (12 * m1)) * |x - xStar| ^ 4 := by
  have hy3_x : ContDiffAt ℝ 3 y x := (hy x Set.right_mem_uIcc).of_le (by norm_num)
  rcases eq_or_ne x xStar with rfl | hne
  · simp [cubicNRStep_eq_self_of_eq_zero hy3_x hroot]
  · have hM4_nonneg : 0 ≤ M4 := by
      obtain ⟨t₀, ht₀⟩ := Set.nonempty_uIoo.mpr hne.symm
      exact (abs_nonneg _).trans (hM4 t₀ ht₀)
    set δ := |x - xStar|
    have hδ_pos : 0 < δ := abs_pos.mpr (sub_ne_zero.mpr hne)
    set η := (M4 / (12 * m1)) * δ ^ 4
    have hη_nonneg : 0 ≤ η := by positivity
    have hη_le_δ : η ≤ δ := by
      calc
        η = ((M4 / (12 * m1)) * δ ^ 3) * δ := by dsimp only [η]; ring
        _ ≤ 1 * δ := mul_le_mul_of_nonneg_right hsmall2 hδ_pos.le
        _ = δ := one_mul δ
    have hD_xStar : |cubicDerivator y x xStar| ≤ (m1 / 2) * η := by
      have h1 := abs_cubicDerivator_root_le_taylor hy hroot hM4
      have h2 : (M4 / 24) * δ ^ 4 = (m1 / 2) * η := by
        dsimp only [η]; field_simp [hm1_pos.ne']; ring
      linarith
    have hslope_pert : ∀ t1 t2 : ℝ, |t1 - x| ≤ 2 * δ → |t2 - x| ≤ 2 * δ →
        |cubicDivDiff y x t1 t2 - deriv y x| ≤ m1 / 2 := fun t1 t2 ht1 ht2 ↦ by
      have hb := abs_cubicDivDiff_sub_deriv_le hM2 hM3 (by positivity : 0 ≤ 2 * δ) ht1 ht2
      have hsimp : M2 * (2 * δ) + (M3 / 2) * (2 * δ) ^ 2 = 2 * M2 * δ + 2 * M3 * δ ^ 2 := by ring
      rw [hsimp] at hb; exact hb.trans hsmall1
    set tL := xStar - η
    set tR := xStar + η
    have htL_le_tR : tL ≤ tR := by dsimp only [tL, tR]; linarith
    have hxStar_dist : |xStar - x| ≤ 2 * δ := by rw [abs_sub_comm]; linarith
    have htL_dist : |tL - x| ≤ 2 * δ := by
      have heq : tL - x = (xStar - x) - η := by dsimp only [tL]; ring
      rw [heq]
      calc
        |(xStar - x) - η| ≤ |xStar - x| + |η| := abs_sub _ _
        _ = δ + η := by rw [abs_sub_comm, abs_of_nonneg hη_nonneg]
        _ ≤ 2 * δ := by linarith
    have htR_dist : |tR - x| ≤ 2 * δ := by
      have heq : tR - x = (xStar - x) + η := by dsimp only [tR]; ring
      rw [heq]
      calc
        |(xStar - x) + η| ≤ |xStar - x| + |η| := abs_add_le _ _
        _ = δ + η := by rw [abs_sub_comm, abs_of_nonneg hη_nonneg]
        _ ≤ 2 * δ := by linarith
    have hcontD : ContinuousOn (cubicDerivator y x) (Set.Icc tL tR) := by
      have hc : Continuous (cubicDerivator y x) := by
        have hfun : cubicDerivator y x = fun t ↦
            cubicDerivA3 y x * t ^ 3 + cubicDerivA2 y x * t ^ 2 +
              cubicDerivA1 y x * t + cubicDerivA0 y x := funext (cubicDerivator_def y x)
        rw [hfun]; fun_prop
      exact hc.continuousOn
    have hex_root : ∃ rNear ∈ Set.Icc tL tR, cubicDerivator y x rNear = 0 := by
      have hD_bounds := abs_le.mp hD_xStar
      set SL := cubicDivDiff y x tL xStar
      set SR := cubicDivDiff y x tR xStar
      have hpertL := abs_le.mp (hslope_pert tL xStar htL_dist hxStar_dist)
      have hpertR := abs_le.mp (hslope_pert tR xStar htR_dist hxStar_dist)
      have hfacL : cubicDerivator y x tL - cubicDerivator y x xStar = -(η * SL) := by
        have hf := cubicDerivator_sub_factor hy3_x tL xStar
        have hsubL : tL - xStar = -η := by dsimp only [tL]; ring
        rw [hsubL] at hf; linarith
      have hfacR : cubicDerivator y x tR - cubicDerivator y x xStar = η * SR := by
        have hf := cubicDerivator_sub_factor hy3_x tR xStar
        have hsubR : tR - xStar = η := by dsimp only [tR]; ring
        rwa [hsubR] at hf
      rcases le_or_gt 0 (deriv y x) with hd_nonneg | hd_neg
      · have hd_ge : m1 ≤ deriv y x := by rwa [abs_of_nonneg hd_nonneg] at hm1
        have hmL := mul_le_mul_of_nonneg_left (by linarith : m1 / 2 ≤ SL) hη_nonneg
        have hmR := mul_le_mul_of_nonneg_left (by linarith : m1 / 2 ≤ SR) hη_nonneg
        exact intermediate_value_Icc htL_le_tR hcontD ⟨by linarith, by linarith⟩
      · have hd_le : deriv y x ≤ -m1 := by rw [abs_of_neg hd_neg] at hm1; linarith
        have hmL := mul_le_mul_of_nonneg_left (by linarith : SL ≤ -(m1 / 2)) hη_nonneg
        have hmR := mul_le_mul_of_nonneg_left (by linarith : SR ≤ -(m1 / 2)) hη_nonneg
        exact intermediate_value_Icc' htL_le_tR hcontD ⟨by linarith, by linarith⟩
    obtain ⟨rNear, hrNear_mem, hrNear_root⟩ := hex_root
    have hrNear_xStar : |rNear - xStar| ≤ η :=
      abs_le.mpr ⟨by linarith [hrNear_mem.1], by linarith [hrNear_mem.2]⟩
    have hrNear_x : |rNear - x| ≤ 2 * δ := by
      have heq : rNear - x = (rNear - xStar) + (xStar - x) := by ring
      rw [heq]
      calc
        |(rNear - xStar) + (xStar - x)| ≤ |rNear - xStar| + |xStar - x| := abs_add_le _ _
        _ ≤ η + δ := by rw [abs_sub_comm xStar x]; linarith
        _ ≤ 2 * δ := by linarith
    have ha3 : cubicDerivA3 y x ≠ 0 :=
      cubicDerivA3_ne_zero_of_iteratedDeriv_three_ne_zero hy3_x h3_ne
    have hstep_root : cubicDerivator y x (cubicNRStep y x) = 0 := cubicDerivator_cubicNRStep ha3
    have hstep_x : |cubicNRStep y x - x| ≤ 2 * δ :=
      (abs_cubicNRStep_sub_le ha3 hrNear_root).trans hrNear_x
    have hfac_eq := cubicDerivator_sub_factor hy3_x (cubicNRStep y x) rNear
    rw [hstep_root, hrNear_root, sub_self] at hfac_eq
    have hS_ne : cubicDivDiff y x (cubicNRStep y x) rNear ≠ 0 := by
      have hp := hslope_pert (cubicNRStep y x) rNear hstep_x hrNear_x
      intro hzero; rw [hzero, zero_sub, abs_neg] at hp; linarith
    have hstep_eq_rNear : cubicNRStep y x = rNear :=
      sub_eq_zero.mp ((mul_eq_zero.mp hfac_eq.symm).resolve_right hS_ne)
    rwa [hstep_eq_rNear]

section CubicNRTrajectory

variable {y : ℝ → ℝ} {xStar r m1 M2 M3 M4 x0 : ℝ} (hr : 0 < r)
  (hy : ∀ t ∈ Metric.closedBall xStar r, ContDiffAt ℝ 4 y t) (hroot : y xStar = 0)
  (hm1_pos : 0 < m1) (hm1 : ∀ t ∈ Metric.closedBall xStar r, m1 ≤ |deriv y t|)
  (hM2 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 2 y t| ≤ M2)
  (hM3 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 3 y t| ≤ M3)
  (hM4 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 4 y t| ≤ M4)
  (h3_ne : ∀ t ∈ Metric.closedBall xStar r, iteratedDeriv 3 y t ≠ 0)
  (hx0 : x0 ∈ Metric.closedBall xStar r)
  (hsmall1 : 2 * M2 * |x0 - xStar| + 2 * M3 * |x0 - xStar| ^ 2 ≤ m1 / 2)
  (hq : (M4 / (12 * m1)) * |x0 - xStar| ^ 3 < 1)

include hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq

private lemma cubicNRIter_trajectory_props (n : ℕ) :
    cubicNRIter y n x0 ∈ Metric.closedBall xStar r ∧
      |cubicNRIter y n x0 - xStar| ≤
        ((M4 / (12 * m1)) * |x0 - xStar| ^ 3) ^ n * |x0 - xStar| ∧
      (M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar| ^ 3 ≤
        ((M4 / (12 * m1)) * |x0 - xStar| ^ 3) ^ (4 ^ n) ∧
      |cubicNRIter y (n + 1) x0 - xStar| ≤
        (M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar| ^ 4 := by
  have hxStar_mem : xStar ∈ Metric.closedBall xStar r := Metric.mem_closedBall_self hr.le
  have hM2_nonneg : 0 ≤ M2 := (abs_nonneg _).trans (hM2 xStar hxStar_mem)
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 xStar hxStar_mem)
  have hM4_nonneg : 0 ≤ M4 := (abs_nonneg _).trans (hM4 xStar hxStar_mem)
  set C := M4 / (12 * m1)
  have hC_nonneg : 0 ≤ C := by positivity
  set q := C * |x0 - xStar| ^ 3
  have hq_nonneg : 0 ≤ q := by positivity
  have hstep_of : ∀ z ∈ Metric.closedBall xStar r, |z - xStar| ≤ |x0 - xStar| →
      |cubicNRStep y z - xStar| ≤ C * |z - xStar| ^ 4 := fun z hz hz_le ↦ by
    have hseg := uIcc_subset_closedBall_left hz
    have hsq := pow_le_pow_left₀ (abs_nonneg _) hz_le 2
    have hcb := pow_le_pow_left₀ (abs_nonneg _) hz_le 3
    exact abs_cubicNRStep_sub_le_fourth_order (fun t ht ↦ hy t (hseg ht)) hroot hm1_pos
      (hm1 z hz) (hM2 z hz) (hM3 z hz) (fun t ht ↦ hM4 t (hseg (Set.uIoo_subset_uIcc_self ht)))
      (h3_ne z hz)
      (by linarith [mul_le_mul_of_nonneg_left hz_le (by positivity : 0 ≤ 2 * M2),
        mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ 2 * M3)])
      ((mul_le_mul_of_nonneg_left hcb hC_nonneg).trans hq.le)
  induction n with
  | zero =>
    refine ⟨hx0, by simp, by simp [q, C], ?_⟩
    rw [cubicNRIter_succ, cubicNRIter_zero]; exact hstep_of x0 hx0 le_rfl
  | succ n ih =>
    obtain ⟨hmem, hlin, hsuper, hstep⟩ := ih
    set xn := cubicNRIter y n x0
    have hqn_le_one : q ^ n ≤ 1 := pow_le_one₀ hq_nonneg hq.le
    have hxn_le_x0 : |xn - xStar| ≤ |x0 - xStar| :=
      hlin.trans (by simpa using mul_le_mul_of_nonneg_right hqn_le_one (abs_nonneg _))
    have hcube : |xn - xStar| ^ 3 ≤ |x0 - xStar| ^ 3 :=
      pow_le_pow_left₀ (abs_nonneg _) hxn_le_x0 3
    have hnext_lin : |cubicNRIter y (n + 1) x0 - xStar| ≤ q ^ (n + 1) * |x0 - xStar| := by
      calc
        |cubicNRIter y (n + 1) x0 - xStar| ≤ C * |xn - xStar| ^ 4 := hstep
        _ = (C * |xn - xStar| ^ 3) * |xn - xStar| := by ring
        _ ≤ q * (q ^ n * |x0 - xStar|) :=
              mul_le_mul (mul_le_mul_of_nonneg_left hcube hC_nonneg) hlin (abs_nonneg _)
                (by positivity)
        _ = q ^ (n + 1) * |x0 - xStar| := by rw [pow_succ']; ring
    have hnext_super : C * |cubicNRIter y (n + 1) x0 - xStar| ^ 3 ≤ q ^ (4 ^ (n + 1)) := by
      have hp3 : |cubicNRIter y (n + 1) x0 - xStar| ^ 3 ≤ (C * |xn - xStar| ^ 4) ^ 3 :=
        pow_le_pow_left₀ (abs_nonneg _) hstep 3
      calc
        C * |cubicNRIter y (n + 1) x0 - xStar| ^ 3 ≤ C * (C * |xn - xStar| ^ 4) ^ 3 :=
              mul_le_mul_of_nonneg_left hp3 hC_nonneg
        _ = (C * |xn - xStar| ^ 3) ^ 4 := by ring
        _ ≤ (q ^ (4 ^ n)) ^ 4 := pow_le_pow_left₀ (by positivity) hsuper 4
        _ = q ^ (4 ^ n * 4) := (pow_mul q (4 ^ n) 4).symm
        _ = q ^ (4 ^ (n + 1)) := by rw [pow_succ]
    have hqn1_le_one : q ^ (n + 1) ≤ 1 := pow_le_one₀ hq_nonneg hq.le
    have hxn1_le_x0 : |cubicNRIter y (n + 1) x0 - xStar| ≤ |x0 - xStar| :=
      hnext_lin.trans (by simpa using mul_le_mul_of_nonneg_right hqn1_le_one (abs_nonneg _))
    have hmem_next : cubicNRIter y (n + 1) x0 ∈ Metric.closedBall xStar r := by
      rw [Metric.mem_closedBall, Real.dist_eq] at hx0 ⊢; exact hxn1_le_x0.trans hx0
    refine ⟨hmem_next, hnext_lin, hnext_super, ?_⟩
    rw [cubicNRIter_succ]; exact hstep_of _ hmem_next hxn1_le_x0

/-- Ball invariance of the C-NR trajectory `cubicNRIter y n x0` near a simple root `xStar`. -/
theorem cubicNRIter_mem_closedBall (n : ℕ) : cubicNRIter y n x0 ∈ Metric.closedBall xStar r :=
  (cubicNRIter_trajectory_props hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq n).1

/-- Fourth-order stepwise error decay `|cubicNRIter y (n + 1) x0 - xStar| ≤
(M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar|^4` along the C-NR trajectory. -/
theorem abs_cubicNRIter_succ_sub_le_fourth_order (n : ℕ) :
    |cubicNRIter y (n + 1) x0 - xStar| ≤
      (M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar| ^ 4 :=
  (cubicNRIter_trajectory_props hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq n).2.2.2

/-- Super-exponential fourth-order error decay `(M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar|^3 ≤
((M4 / (12 * m1)) * |x0 - xStar|^3)^(4^n)` along the C-NR trajectory. -/
theorem mul_abs_cubicNRIter_sub_pow_three_le (n : ℕ) :
    (M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar| ^ 3 ≤
      ((M4 / (12 * m1)) * |x0 - xStar| ^ 3) ^ (4 ^ n) :=
  (cubicNRIter_trajectory_props hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq n).2.2.1

/-- Contractive error bound `|cubicNRIter y n x0 - xStar| ≤
((M4 / (12 * m1)) * |x0 - xStar|^3)^n * |x0 - xStar|` along the C-NR trajectory. -/
theorem abs_cubicNRIter_sub_le (n : ℕ) :
    |cubicNRIter y n x0 - xStar| ≤
      ((M4 / (12 * m1)) * |x0 - xStar| ^ 3) ^ n * |x0 - xStar| :=
  (cubicNRIter_trajectory_props hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq n).2.1

/-- Local convergence of `cubicNRIter y n x0` to `xStar` as `n → ∞`. -/
theorem tendsto_cubicNRIter :
    Filter.Tendsto (fun n ↦ cubicNRIter y n x0) Filter.atTop (nhds xStar) := by
  have hxStar_mem : xStar ∈ Metric.closedBall xStar r := Metric.mem_closedBall_self hr.le
  have hM4_nonneg : 0 ≤ M4 := (abs_nonneg _).trans (hM4 xStar hxStar_mem)
  set q := (M4 / (12 * m1)) * |x0 - xStar| ^ 3
  have hpow_tendsto : Filter.Tendsto (fun n : ℕ ↦ q ^ n * |x0 - xStar|) Filter.atTop (nhds 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hq).mul_const |x0 - xStar|
  have habs_tendsto :
      Filter.Tendsto (fun n ↦ |cubicNRIter y n x0 - xStar|) Filter.atTop (nhds 0) :=
    squeeze_zero (fun _ ↦ abs_nonneg _)
      (abs_cubicNRIter_sub_le hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hsmall1 hq)
      hpow_tendsto
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using habs_tendsto

end CubicNRTrajectory

/-- Local basin of fourth-order attraction for C-NR: on any closed ball `Metric.closedBall xStar r`
(`0 < r`) where `y` is `C^4` with `y xStar = 0`, `m1 ≤ |deriv y t|` (`0 < m1`), bounded second,
third, and fourth derivatives, and nonvanishing third derivative, there exists an explicit positive
radius `δ ≤ r` such that for every `x0 ∈ Metric.closedBall xStar δ`, `cubicNRIter y n x0` converges
to `xStar` with fourth-order step decay `|cubicNRIter y (n + 1) x0 - xStar| ≤
(M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar|^4`. -/
theorem exists_pos_forall_tendsto_cubicNRIter {y : ℝ → ℝ} {xStar r m1 M2 M3 M4 : ℝ}
    (hr : 0 < r) (hy : ∀ t ∈ Metric.closedBall xStar r, ContDiffAt ℝ 4 y t) (hroot : y xStar = 0)
    (hm1_pos : 0 < m1) (hm1 : ∀ t ∈ Metric.closedBall xStar r, m1 ≤ |deriv y t|)
    (hM2 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 2 y t| ≤ M2)
    (hM3 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 3 y t| ≤ M3)
    (hM4 : ∀ t ∈ Metric.closedBall xStar r, |iteratedDeriv 4 y t| ≤ M4)
    (h3_ne : ∀ t ∈ Metric.closedBall xStar r, iteratedDeriv 3 y t ≠ 0) :
    ∃ δ > 0, δ ≤ r ∧ ∀ x0 ∈ Metric.closedBall xStar δ,
      (∀ n : ℕ,
        |cubicNRIter y (n + 1) x0 - xStar| ≤
          (M4 / (12 * m1)) * |cubicNRIter y n x0 - xStar| ^ 4) ∧
      Filter.Tendsto (fun n ↦ cubicNRIter y n x0) Filter.atTop (nhds xStar) := by
  have hxStar_mem : xStar ∈ Metric.closedBall xStar r := Metric.mem_closedBall_self hr.le
  have hM2_nonneg : 0 ≤ M2 := (abs_nonneg _).trans (hM2 xStar hxStar_mem)
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 xStar hxStar_mem)
  have hM4_nonneg : 0 ≤ M4 := (abs_nonneg _).trans (hM4 xStar hxStar_mem)
  let δ1 := m1 / (4 * (M2 + M3 + 1))
  let δ2 := (6 * m1) / (M4 + 1)
  let δ := min 1 (min r (min δ1 δ2))
  have hδ1_pos : 0 < δ1 := by positivity
  have hδ2_pos : 0 < δ2 := by positivity
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have hδ_le_one : δ ≤ 1 := min_le_left _ _
  have hδ_le_r : δ ≤ r := (min_le_right _ _).trans (min_le_left _ _)
  have hδ_le_δ1 : δ ≤ δ1 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _))
  have hδ_le_δ2 : δ ≤ δ2 :=
    (min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _))
  refine ⟨δ, hδ_pos, hδ_le_r, fun x0 hx0 ↦ ?_⟩
  have hx0_r : x0 ∈ Metric.closedBall xStar r := Metric.closedBall_subset_closedBall hδ_le_r hx0
  have hd_le_δ : |x0 - xStar| ≤ δ := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx0
  have hd_le_one : |x0 - xStar| ≤ 1 := hd_le_δ.trans hδ_le_one
  have hd2_le_d : |x0 - xStar| ^ 2 ≤ |x0 - xStar| := by
    simpa [sq] using mul_le_mul_of_nonneg_left hd_le_one (abs_nonneg (x0 - xStar))
  have hd3_le_d : |x0 - xStar| ^ 3 ≤ |x0 - xStar| := by
    calc
      |x0 - xStar| ^ 3 = |x0 - xStar| ^ 2 * |x0 - xStar| := by ring
      _ ≤ |x0 - xStar| * 1 := mul_le_mul hd2_le_d hd_le_one (abs_nonneg _) (abs_nonneg _)
      _ = |x0 - xStar| := mul_one _
  have hsmall1 : 2 * M2 * |x0 - xStar| + 2 * M3 * |x0 - xStar| ^ 2 ≤ m1 / 2 := by
    have hd_le_δ1 : |x0 - xStar| ≤ δ1 := hd_le_δ.trans hδ_le_δ1
    have hdenom_pos : 0 < 4 * (M2 + M3 + 1) := by positivity
    calc
      2 * M2 * |x0 - xStar| + 2 * M3 * |x0 - xStar| ^ 2
          ≤ 2 * (M2 + M3 + 1) * |x0 - xStar| := by
            linarith [mul_le_mul_of_nonneg_left hd2_le_d (by positivity : 0 ≤ 2 * M3),
              abs_nonneg (x0 - xStar)]
      _ ≤ 2 * (M2 + M3 + 1) * δ1 := mul_le_mul_of_nonneg_left hd_le_δ1 (by positivity)
      _ = m1 / 2 := by dsimp only [δ1]; field_simp [hdenom_pos.ne']; ring
  have hq : (M4 / (12 * m1)) * |x0 - xStar| ^ 3 < 1 := by
    have hd_le_δ2 : |x0 - xStar| ≤ δ2 := hd_le_δ.trans hδ_le_δ2
    have hdenom_pos : 0 < M4 + 1 := by positivity
    calc
      (M4 / (12 * m1)) * |x0 - xStar| ^ 3 ≤ (M4 / (12 * m1)) * |x0 - xStar| :=
            mul_le_mul_of_nonneg_left hd3_le_d (by positivity)
      _ ≤ ((M4 + 1) / (12 * m1)) * δ2 :=
            mul_le_mul (div_le_div_of_nonneg_right (by linarith) (by positivity)) hd_le_δ2
              (abs_nonneg _) (by positivity)
      _ = 1 / 2 := by dsimp only [δ2]; field_simp [hm1_pos.ne', hdenom_pos.ne']; ring
      _ < 1 := by norm_num
  exact ⟨abs_cubicNRIter_succ_sub_le_fourth_order hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne
      hx0_r hsmall1 hq,
    tendsto_cubicNRIter hr hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0_r hsmall1 hq⟩

end Papers.arxiv_2601_06146
