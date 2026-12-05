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

public import Mathlib.Analysis.Calculus.LocalExtr.Basic
public import Papers.arxiv_2601_06146.IterativeMethods

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.DerivativeTest
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Order.IntermediateValue

/-!
# Benchmark Quartic Analysis and Certified Iterative Convergence

This module formalizes Section 5 ("Example of application", including Sections 5.1 and 5.2) of
Flávio Barbosa and Fernando Nogueira, *New Ideas to the Design of Algorithms Based on Derivatives*
(`arXiv:2601.06146v1`), under standard Lean axioms.

The authors evaluate the Generalized Derivative algorithms on the quartic benchmark polynomial
`benchmarkQuartic (x) = x^4 - 21 x^3 + 149 x^2 - 419 x + 290` under the consecutive-iterate
stopping criterion `|x_n - x_{n-1}| ≤ 10^{-4}`:

* **Algebraic structure, derivatives, and real roots**: `benchmarkQuartic` is smooth of all orders,
  factors over `ℝ` as `(x - 1)(x - 10)((x - 5)^2 + 4)`, and has exact real root set `{1, 10}`, both
  roots being simple (`deriv benchmarkQuartic 1 = -180`, `deriv benchmarkQuartic 10 = 261`).
* **Complete critical-point and local-extremum classification**: `deriv benchmarkQuartic` has
  exactly three real roots `x_1^* < x_2^* < x_3^*`, isolated in `(2.59, 2.60)`, `(4.87, 4.88)`, and
  `(8.28, 8.29)` and further localized to `(2.595, 2.600)`, `(4.870, 4.875)`, and `(8.280, 8.285)`
  (certifying their two-decimal roundings `2.60`, `4.87`, and `8.28`). By the second-derivative
  test, `x_1^*` and `x_3^*` are strict local minima (`IsLocalMin` and `¬ IsLocalMax`) while `x_2^*`
  is a strict local maximum (`IsLocalMax` and `¬ IsLocalMin`), matching Figure 4
  (`figuras/f2G.eps.png`) and Section 5.1.
* **Quadratic Gradient (Q-G) vs. Linear Gradient (L-G)**: `tendsto_quadGradIter` is instantiated on
  closed balls of radius `1 / 5` around all three critical points `x_1^*`, `x_2^*`, and `x_3^*`,
  certifying quadratic convergence to both local minima and the local maximum and meeting the
  `10^{-4}` stopping criterion within `3` iterations from `5 / 2`, `5`, and `83 / 10`. By contrast,
  L-G minimization is repelled away from `x_2^*` across `(x_1^*, x_3^*) \ {x_2^*}` for every
  `a > 0`; at the printed step size `a = 0.05 = 1 / 20`, both local minima violate linear stability
  (`|1 - (1 / 20) y''| > 1`) and `x_0 = 0` diverges to infinity, whereas at `a = 0.005 = 1 / 200`
  (matching Figure 4's `[0, 10]` trajectory statistics) L-G contracts geometrically on
  `Metric.closedBall x_1^* (1 / 5)` and `Metric.closedBall x_3^* (1 / 5)` (including grid points
  `13 / 5 = 2.6` and `41 / 5 = 8.2`).
* **Cubic Newton-Raphson (C-NR) vs. Linear Newton-Raphson (L-NR)**: `tendsto_cubicNRIter` and
  `abs_cubicNRStep_sub_le_fourth_order` are instantiated on `Metric.closedBall 1 (1 / 10)` and
  `Metric.closedBall 10 (1 / 10)`, certifying fourth-order convergence and proving that from
  `x_0 = 9 / 10`, `x_0 = 99 / 10` (`9.9 ∈ [0, 10]`), and `x_0 = 101 / 10`, C-NR meets the
  `10^{-4}` stopping criterion at `n = 2` while L-NR fails at `n = 1, 2` and requires `n = 3`.
  Furthermore, `cubicDerivator benchmarkQuartic x t = benchmarkQuartic t - (t - x)^4` yields global
  C-NR convergence to `10` for every `x_0 > 21 / 4` (including `x_0 = 27 / 5 = 5.4`, which is
  closer to `1`), while L-NR jumps from `x_0 = 3` (`|3 - 1| < |3 - 10|`) to `10` in one step.

## Main declarations

* **Benchmark quartic, derivatives, and real roots**: `benchmarkQuartic`, `benchmarkQuartic_def`,
  `contDiff_benchmarkQuartic`, `deriv_benchmarkQuartic`, `iteratedDeriv_two_benchmarkQuartic`,
  `iteratedDeriv_three_benchmarkQuartic`, `iteratedDeriv_four_benchmarkQuartic`,
  `benchmarkQuartic_eq_mul`, `benchmarkQuartic_eq_zero_iff`, `realRootSet_benchmarkQuartic`,
  `deriv_benchmarkQuartic_one`, `deriv_benchmarkQuartic_ten`.
* **Critical points and local extrema**: `existsUnique_critical_benchmarkQuartic_left`,
  `existsUnique_critical_benchmarkQuartic_mid`, `existsUnique_critical_benchmarkQuartic_right`,
  `critical_benchmarkQuartic_two_decimal_rounding`,
  `mem_critical_intervals_of_deriv_benchmarkQuartic_eq_zero`,
  `exists_three_critical_points_benchmarkQuartic`, `critical_benchmarkQuartic_left_props`,
  `critical_benchmarkQuartic_mid_props`, `critical_benchmarkQuartic_right_props`,
  `not_isLocalMax_benchmarkQuartic_left_decimal`, `not_isLocalMin_benchmarkQuartic_mid_decimal`,
  `not_isLocalMax_benchmarkQuartic_right_decimal`.
* **Stopping criterion and Q-G vs. L-G evaluation**: `meetsStoppingCriterion`,
  `meetsStoppingCriterion_def`, `meetsStoppingCriterion_iff`, `not_meetsStoppingCriterion_zero`,
  `benchmarkTolerance`, `benchmarkTolerance_def`, `quadGradStep_benchmarkQuartic`,
  `linearGradMinStep_benchmarkQuartic`, `meetsStoppingCriterion_quadGradIter_five_three`,
  `abs_sub_lt_abs_linearGradMinStep_benchmarkQuartic_sub_mid`,
  `one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_left`,
  `one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_right`,
  `tendsto_abs_linearGradMinIter_benchmarkQuartic_twentieth_zero_atTop`,
  `abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_left`,
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_left`,
  `abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_right`,
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_right`,
  `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_grid`,
  `tendsto_quadGradIter_benchmarkQuartic_left`, `tendsto_quadGradIter_benchmarkQuartic_mid`,
  `tendsto_quadGradIter_benchmarkQuartic_right`,
  `meetsStoppingCriterion_quadGradIter_left_three`,
  `meetsStoppingCriterion_quadGradIter_right_three`.
* **C-NR vs. L-NR evaluation and basin structure**: `linearNRStep_benchmarkQuartic`,
  `cubicDerivator_benchmarkQuartic_eq`, `tendsto_cubicNRIter_benchmarkQuartic_one`,
  `tendsto_cubicNRIter_benchmarkQuartic_ten`, `tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt`,
  `cubicNRIter_benchmarkQuartic_closest_root_counterexample`,
  `stopping_separation_benchmarkQuartic_nine_tenths`,
  `stopping_separation_benchmarkQuartic_nine_point_nine`,
  `stopping_separation_benchmarkQuartic_ten_point_one`,
  `linearNRStep_benchmarkQuartic_three`, `linearNRIter_benchmarkQuartic_three_succ`.

## Source correspondence

All declarations correspond to `barbosa_et_al.tex`
(`arXiv:2601.06146v1`), Section 5 (lines 402–485) and Figures 4 and 5:

* Section 5, `\label{func}` (lines 407–413): `benchmarkQuartic`, its derivatives, factorization,
  simple real roots `{1, 10}`, and three local extrema rounding to `2.60`, `4.87`, and `8.28`.
* Section 5, stopping criterion displays (lines 420–428): `meetsStoppingCriterion` and
  `benchmarkTolerance` (`10^{-4}`).
* Section 5.1 (lines 434–464) and Figure 4 (`\label{f3}`, `figuras/f2G.eps.png`): Q-G local
  quadratic convergence to all three extrema versus L-G repulsion from `4.87`, step-size stability
  (`a = 0.05` vs. `a = 0.005`), and geometric convergence to the two local minima.
* Section 5.2 (lines 465–484) and Figure 5 (`\label{f2}`, `figuras/f2NR.eps.png`): C-NR local
  fourth-order convergence, stopping-time separation against L-NR, global C-NR attraction to `10`
  above the inflection point `21 / 4`, and L-NR interior basin switching at `x_0 = 3`.

## Formalization Notes

Three discrepancies in Section 5 of `arXiv:2601.06146v1` are documented and resolved:

1. **Extremum classification (Section 5, lines 412–413)**: The introductory text states that
   `y(x) = x^4 - 21 x^3 + 149 x^2 - 419 x + 290` has "local maxima at `x = 2.60` and `x = 8.28`,
   and a local minimum at `x = 4.87`". Because `y(x)` is monic of even degree `4`, its outer
   critical points in `(2.595, 2.600)` and `(8.280, 8.285)` have `y'' > 0` (`IsLocalMin` and
   `¬ IsLocalMax`) and its middle critical point in `(4.870, 4.875)` has `y'' < 0` (`IsLocalMax`
   and `¬ IsLocalMin`), matching Figure 4 and line 460; at the rounded rationals
   `260 / 100`, `487 / 100`, and `828 / 100`, `y' ≠ 0` so no local extremum occurs there.
2. **L-G step size `a = 0.05` vs. `a = 0.005` (Section 5.1, line 436 vs. line 460 and Figure 4)**:
   Line 436 prints `a = 0.05` (`1 / 20`), whereas line 460 and Figure 4 (`figuras/f2G.eps.png`)
   report L-G convergence to both local minima across `[0, 10]` (mean `25`, maximum `53`, standard
   deviation `8.29`), which corresponds to `a = 0.005` (`1 / 200`). At `a = 1 / 20`, both local
   minima satisfy `y'' > 40` and `|1 - (1 / 20) y''| > 1`
   (`one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_left`,
   `one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_right`), and the L-G trajectory from
   `x_0 = 0` diverges (`tendsto_abs_linearGradMinIter_benchmarkQuartic_twentieth_zero_atTop`);
   with `a = 1 / 200`, L-G contracts geometrically on `Metric.closedBall x_1^* (1 / 5)` and
   `Metric.closedBall x_3^* (1 / 5)`
   (`tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_left`,
   `tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_right`).
3. **C-NR basin boundary at `21 / 4 = 5.25` vs. closest-root prose (Section 5.2, line 469 and
   Figure 5)**: Line 469 states that C-NR "consistently converged to the root closest to the
   initial estimate". Since `cubicDerivator benchmarkQuartic x t = benchmarkQuartic t - (t - x)^4`
   changes leading cubic sign at `x = 21 / 4 = 5.25` while the midpoint of `{1, 10}` is
   `11 / 2 = 5.50`, C-NR converges to `10` for every `x_0 > 21 / 4`
   (`tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt`). At the `[0, 10]` grid point `x_0 = 27 / 5`
   (`5.4`, visible in Figure 5), `|27 / 5 - 1| = 22 / 5 < 23 / 5 = |27 / 5 - 10|` yet C-NR
   converges to `10` (`cubicNRIter_benchmarkQuartic_closest_root_counterexample`), reflecting a
   single non-oscillatory basin boundary at `21 / 4`.
-/

public section

namespace Papers.arxiv_2601_06146

/-! ### Private Calculus and Polynomial Helpers -/

private lemma hasDerivAt_quartic_poly (c4 c3 c2 c1 c0 x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c4 * t ^ 4 + c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0)
      (4 * c4 * x ^ 3 + 3 * c3 * x ^ 2 + 2 * c2 * x + c1) x := by
  convert (((((hasDerivAt_pow 4 x).const_mul c4).add ((hasDerivAt_pow 3 x).const_mul c3)).add
    ((hasDerivAt_pow 2 x).const_mul c2)).add ((hasDerivAt_id x).const_mul c1)).add
    (hasDerivAt_const x c0) using 1
  · ext t; simp [Pi.add_apply]
  · norm_num; ring

private lemma hasDerivAt_benchmarkQuartic_aux (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ t ^ 4 - 21 * t ^ 3 + 149 * t ^ 2 - 419 * t + 290)
      (4 * x ^ 3 - 63 * x ^ 2 + 298 * x - 419) x := by
  convert hasDerivAt_quartic_poly 1 (-21) 149 (-419) 290 x using 1 <;> [ext t; skip] <;> ring

private lemma hasDerivAt_cubic_deriv_aux (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 4 * t ^ 3 - 63 * t ^ 2 + 298 * t - 419)
      (12 * x ^ 2 - 126 * x + 298) x := by
  convert hasDerivAt_quartic_poly 0 4 (-63) 298 (-419) x using 1 <;> [ext t; skip] <;> ring

private lemma hasDerivAt_quad_deriv_aux (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ 12 * t ^ 2 - 126 * t + 298) (24 * x - 126) x := by
  convert hasDerivAt_quartic_poly 0 0 12 (-126) 298 x using 1 <;> [ext t; skip] <;> ring

private lemma hasDerivAt_lin_deriv_aux (x : ℝ) : HasDerivAt (fun t : ℝ ↦ 24 * t - 126) 24 x := by
  convert hasDerivAt_quartic_poly 0 0 0 24 (-126) x using 1 <;> [ext t; skip] <;> ring

private lemma existsUnique_Ioo_eq_zero_of_deriv_pos {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (ha : f a < 0) (hb : 0 < f b)
    (hpos : ∀ t ∈ Set.Ioo a b, 0 < deriv f t) : ∃! x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc hab.le hc ⟨ha.le, hb.le⟩
  have hx_ioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx_mem.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hx_mem.2 (fun h ↦ by subst h; linarith)⟩
  have hmono : StrictMonoOn f (Set.Ioo a b) :=
    strictMonoOn_of_deriv_pos (convex_Ioo a b) (hc.mono Set.Ioo_subset_Icc_self) fun t ht ↦ by
      rw [interior_Ioo] at ht; exact hpos t ht
  exact ⟨x, ⟨hx_ioo, hx0⟩, fun y ⟨hy_ioo, hy0⟩ ↦ hmono.injOn hy_ioo hx_ioo (hy0.trans hx0.symm)⟩

private lemma existsUnique_Ioo_eq_zero_of_deriv_neg {f : ℝ → ℝ} {a b : ℝ} (hab : a < b)
    (hc : ContinuousOn f (Set.Icc a b)) (ha : 0 < f a) (hb : f b < 0)
    (hneg : ∀ t ∈ Set.Ioo a b, deriv f t < 0) : ∃! x ∈ Set.Ioo a b, f x = 0 := by
  obtain ⟨x, hx_mem, hx0⟩ := intermediate_value_Icc' hab.le hc ⟨hb.le, ha.le⟩
  have hx_ioo : x ∈ Set.Ioo a b := ⟨lt_of_le_of_ne hx_mem.1 (fun h ↦ by subst h; linarith),
    lt_of_le_of_ne hx_mem.2 (fun h ↦ by subst h; linarith)⟩
  have hanti : StrictAntiOn f (Set.Ioo a b) :=
    strictAntiOn_of_deriv_neg (convex_Ioo a b) (hc.mono Set.Ioo_subset_Icc_self) fun t ht ↦ by
      rw [interior_Ioo] at ht; exact hneg t ht
  exact ⟨x, ⟨hx_ioo, hx0⟩, fun y ⟨hy_ioo, hy0⟩ ↦ hanti.injOn hy_ioo hx_ioo (hy0.trans hx0.symm)⟩

private lemma cubic_factor_of_three_roots {a b c d r1 r2 r3 : ℝ}
    (h1 : a * r1 ^ 3 + b * r1 ^ 2 + c * r1 + d = 0)
    (h2 : a * r2 ^ 3 + b * r2 ^ 2 + c * r2 + d = 0)
    (h3 : a * r3 ^ 3 + b * r3 ^ 2 + c * r3 + d = 0)
    (h12 : r1 < r2) (h23 : r2 < r3) (t : ℝ) :
    a * t ^ 3 + b * t ^ 2 + c * t + d = a * (t - r1) * (t - r2) * (t - r3) := by
  set B := b + a * (r1 + r2 + r3); set C1 := c - a * (r1 * r2 + r1 * r3 + r2 * r3)
  set D := d + a * (r1 * r2 * r3)
  have q1 : B * r1 ^ 2 + C1 * r1 + D = 0 := by dsimp only [B, C1, D]; linarith
  have q2 : B * r2 ^ 2 + C1 * r2 + D = 0 := by dsimp only [B, C1, D]; linarith
  have q3 : B * r3 ^ 2 + C1 * r3 + D = 0 := by dsimp only [B, C1, D]; linarith
  have hl12 : B * (r1 + r2) + C1 = 0 := (mul_eq_zero.mp (by
    calc (r1 - r2) * (B * (r1 + r2) + C1) =
          (B * r1 ^ 2 + C1 * r1 + D) - (B * r2 ^ 2 + C1 * r2 + D) := by ring
      _ = 0 := by rw [q1, q2, sub_self])).resolve_left (sub_ne_zero.mpr h12.ne)
  have hl23 : B * (r2 + r3) + C1 = 0 := (mul_eq_zero.mp (by
    calc (r2 - r3) * (B * (r2 + r3) + C1) =
          (B * r2 ^ 2 + C1 * r2 + D) - (B * r3 ^ 2 + C1 * r3 + D) := by ring
      _ = 0 := by rw [q2, q3, sub_self])).resolve_left (sub_ne_zero.mpr h23.ne)
  have hB : B = 0 := (mul_eq_zero.mp (show B * (r1 - r3) = 0 by linarith)).resolve_right
    (sub_ne_zero.mpr (h12.trans h23).ne)
  have hC1 : C1 = 0 := by linarith [show B * (r1 + r2) = 0 by rw [hB, zero_mul]]
  have hD : D = 0 := by
    linarith [show B * r1 ^ 2 = 0 by rw [hB, zero_mul], show C1 * r1 = 0 by rw [hC1, zero_mul]]
  rw [show b = -a * (r1 + r2 + r3) by dsimp only [B] at hB; linarith,
    show c = a * (r1 * r2 + r1 * r3 + r2 * r3) by dsimp only [C1] at hC1; linarith,
    show d = -a * (r1 * r2 * r3) by dsimp only [D] at hD; linarith]; ring

private lemma not_isLocalMin_and_isLocalMax_of_iteratedDeriv_two_ne_zero {f : ℝ → ℝ} {x : ℝ}
    (h2 : iteratedDeriv 2 f x ≠ 0) (hmin : IsLocalMin f x) (hmax : IsLocalMax f x) : False := by
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.mp (by
    filter_upwards [hmin, hmax] with y hy1 hy2 using le_antisymm hy2 hy1)
  have hd1 : ∀ᶠ y in nhds x, deriv f y = 0 := by
    filter_upwards [Metric.ball_mem_nhds x hε] with y hy
    exact (Filter.EventuallyEq.deriv_eq (by
      filter_upwards [IsOpen.mem_nhds Metric.isOpen_ball hy] with z hz using hball hz)).trans
      (deriv_const y (f x))
  have hd2 : deriv (deriv f) x = 0 :=
    (Filter.EventuallyEq.deriv_eq hd1).trans (deriv_const x 0)
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one] at h2
  exact h2 hd2

private lemma mem_Icc_of_mem_closedBall {xStar r t : ℝ} (ht : t ∈ Metric.closedBall xStar r) :
    xStar - r ≤ t ∧ t ≤ xStar + r := by
  rw [Metric.mem_closedBall, Real.dist_eq] at ht
  exact ⟨by linarith [(abs_le.mp ht).1], by linarith [(abs_le.mp ht).2]⟩

/-! ### 1. Benchmark Quartic, Derivatives, Factorization, and Real Roots -/

/-- The quartic benchmark polynomial `y(x) = x^4 - 21 * x^3 + 149 * x^2 - 419 * x + 290` used to
compare Generalized-Derivative optimization and root-finding methods against classical schemes. -/
def benchmarkQuartic (x : ℝ) : ℝ :=
  x ^ 4 - 21 * x ^ 3 + 149 * x ^ 2 - 419 * x + 290

/-- Definitional unfolding of `benchmarkQuartic`. -/
theorem benchmarkQuartic_def (x : ℝ) :
    benchmarkQuartic x = x ^ 4 - 21 * x ^ 3 + 149 * x ^ 2 - 419 * x + 290 := by rfl

/-- `benchmarkQuartic` is smooth (`C^n` for every `n : ℕ`) on all of `ℝ`. -/
theorem contDiff_benchmarkQuartic (n : ℕ) : ContDiff ℝ n benchmarkQuartic := by
  rw [funext benchmarkQuartic_def]; fun_prop

/-- `benchmarkQuartic` is differentiable everywhere on `ℝ`. -/
theorem differentiable_benchmarkQuartic : Differentiable ℝ benchmarkQuartic :=
  (contDiff_benchmarkQuartic 1).differentiable (by simp)

/-- `benchmarkQuartic` is continuous everywhere on `ℝ`. -/
theorem continuous_benchmarkQuartic : Continuous benchmarkQuartic :=
  (contDiff_benchmarkQuartic 0).continuous

/-- Closed-form first derivative `deriv benchmarkQuartic x = 4 * x^3 - 63 * x^2 + 298 * x - 419`. -/
theorem deriv_benchmarkQuartic (x : ℝ) :
    deriv benchmarkQuartic x = 4 * x ^ 3 - 63 * x ^ 2 + 298 * x - 419 := by
  rw [funext benchmarkQuartic_def]; exact (hasDerivAt_benchmarkQuartic_aux x).deriv

private lemma deriv_deriv_benchmarkQuartic (x : ℝ) :
    deriv (deriv benchmarkQuartic) x = 12 * x ^ 2 - 126 * x + 298 := by
  rw [funext deriv_benchmarkQuartic]; exact (hasDerivAt_cubic_deriv_aux x).deriv

/-- Closed-form second derivative `iteratedDeriv 2 benchmarkQuartic x = 12 * x^2 - 126 * x + 298`.
-/
theorem iteratedDeriv_two_benchmarkQuartic (x : ℝ) :
    iteratedDeriv 2 benchmarkQuartic x = 12 * x ^ 2 - 126 * x + 298 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  exact deriv_deriv_benchmarkQuartic x

/-- Closed-form third derivative `iteratedDeriv 3 benchmarkQuartic x = 24 * x - 126`. -/
theorem iteratedDeriv_three_benchmarkQuartic (x : ℝ) :
    iteratedDeriv 3 benchmarkQuartic x = 24 * x - 126 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ, funext iteratedDeriv_two_benchmarkQuartic]
  exact (hasDerivAt_quad_deriv_aux x).deriv

/-- Closed-form fourth derivative `iteratedDeriv 4 benchmarkQuartic x = 24`, showing that
`benchmarkQuartic` has nonvanishing fourth derivative everywhere on `ℝ`. -/
theorem iteratedDeriv_four_benchmarkQuartic (x : ℝ) :
    iteratedDeriv 4 benchmarkQuartic x = 24 := by
  rw [show (4 : ℕ) = 3 + 1 from rfl, iteratedDeriv_succ,
    funext iteratedDeriv_three_benchmarkQuartic]
  exact (hasDerivAt_lin_deriv_aux x).deriv

/-- Real irreducible-factor decomposition of `benchmarkQuartic` into two linear factors `(x - 1)`
and `(x - 10)` and the strictly positive quadratic factor `(x - 5)^2 + 4`. -/
theorem benchmarkQuartic_eq_mul (x : ℝ) :
    benchmarkQuartic x = (x - 1) * (x - 10) * ((x - 5) ^ 2 + 4) := by
  rw [benchmarkQuartic_def]; ring

/-- `x = 1` is an exact real root of `benchmarkQuartic`. -/
theorem benchmarkQuartic_one : benchmarkQuartic 1 = 0 := by rw [benchmarkQuartic_eq_mul]; ring

/-- `x = 10` is an exact real root of `benchmarkQuartic`. -/
theorem benchmarkQuartic_ten : benchmarkQuartic 10 = 0 := by rw [benchmarkQuartic_eq_mul]; ring

/-- Complete real root characterization for `benchmarkQuartic`: `benchmarkQuartic x = 0` if and
only if `x = 1` or `x = 10`. -/
theorem benchmarkQuartic_eq_zero_iff (x : ℝ) :
    benchmarkQuartic x = 0 ↔ x = 1 ∨ x = 10 := by
  rw [benchmarkQuartic_eq_mul, mul_eq_zero, mul_eq_zero]
  have hpos : (0 : ℝ) < (x - 5) ^ 2 + 4 := by positivity
  refine ⟨fun h ↦ ?_, by rintro (rfl | rfl) <;> simp⟩
  rcases h.resolve_right hpos.ne' with h1 | h10
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The set of real roots of `benchmarkQuartic` is `{1, 10}`. -/
theorem realRootSet_benchmarkQuartic : {x : ℝ | benchmarkQuartic x = 0} = {1, 10} := by
  ext x; simp [benchmarkQuartic_eq_zero_iff]

/-- Simple-root derivative evaluation `deriv benchmarkQuartic 1 = -180 ≠ 0`. -/
theorem deriv_benchmarkQuartic_one : deriv benchmarkQuartic 1 = -180 := by
  rw [deriv_benchmarkQuartic]; norm_num

/-- Simple-root derivative evaluation `deriv benchmarkQuartic 10 = 261 ≠ 0`. -/
theorem deriv_benchmarkQuartic_ten : deriv benchmarkQuartic 10 = 261 := by
  rw [deriv_benchmarkQuartic]; norm_num

/-! ### 2. Isolation and Classification of Critical Points and Local Extrema -/

private lemma iteratedDeriv_two_pos_of_le_280 {t : ℝ} (ht : t ≤ 280 / 100) :
    39 ≤ iteratedDeriv 2 benchmarkQuartic t := by
  rw [iteratedDeriv_two_benchmarkQuartic]
  nlinarith [show 12 * t ^ 2 - 126 * t + 298 - 1964 / 50 = (14 / 5 - t) * (924 / 10 - 12 * t) by
    ring]

private lemma iteratedDeriv_two_neg_of_mem_mid {t : ℝ} (ht1 : 467 / 100 ≤ t)
    (ht2 : t ≤ 508 / 100) : iteratedDeriv 2 benchmarkQuartic t ≤ -28 := by
  rw [iteratedDeriv_two_benchmarkQuartic]
  nlinarith [show 12 * t ^ 2 - 126 * t + 298 = 12 * (t - 21 / 4) ^ 2 - 131 / 4 by ring]

private lemma iteratedDeriv_two_pos_of_ge_808 {t : ℝ} (ht : 808 / 100 ≤ t) :
    63 ≤ iteratedDeriv 2 benchmarkQuartic t := by
  rw [iteratedDeriv_two_benchmarkQuartic]
  nlinarith [show 12 * t ^ 2 - 126 * t + 298 = 12 * (t - 21 / 4) ^ 2 - 131 / 4 by ring]

private lemma continuous_deriv_benchmarkQuartic : Continuous (deriv benchmarkQuartic) := by
  rw [funext deriv_benchmarkQuartic]; fun_prop

private lemma existsUnique_critical_of_iteratedDeriv_two_pos {a b : ℝ} (hab : a < b)
    (ha : deriv benchmarkQuartic a < 0) (hb : 0 < deriv benchmarkQuartic b)
    (h2 : ∀ t ∈ Set.Ioo a b, 0 < iteratedDeriv 2 benchmarkQuartic t) :
    ∃! x ∈ Set.Ioo a b, deriv benchmarkQuartic x = 0 :=
  existsUnique_Ioo_eq_zero_of_deriv_pos hab continuous_deriv_benchmarkQuartic.continuousOn ha hb
    fun t ht ↦ by
      rw [deriv_deriv_benchmarkQuartic, ← iteratedDeriv_two_benchmarkQuartic]; exact h2 t ht

private lemma localMin_props_of_iteratedDeriv_two_pos {x : ℝ}
    (hd2_pos : 0 < iteratedDeriv 2 benchmarkQuartic x) (hcrit : deriv benchmarkQuartic x = 0) :
    0 < iteratedDeriv 2 benchmarkQuartic x ∧
      IsLocalMin benchmarkQuartic x ∧ ¬ IsLocalMax benchmarkQuartic x := by
  have hdd_pos : 0 < deriv (deriv benchmarkQuartic) x := by
    rwa [deriv_deriv_benchmarkQuartic, ← iteratedDeriv_two_benchmarkQuartic]
  have hmin := isLocalMin_of_deriv_deriv_pos hdd_pos hcrit continuous_benchmarkQuartic.continuousAt
  exact ⟨hd2_pos, hmin, fun hmax ↦
    not_isLocalMin_and_isLocalMax_of_iteratedDeriv_two_ne_zero hd2_pos.ne' hmin hmax⟩

/-- Existence and uniqueness of the left critical point of `benchmarkQuartic` in
`(259 / 100, 260 / 100)`. -/
theorem existsUnique_critical_benchmarkQuartic_left :
    ∃! x ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100), deriv benchmarkQuartic x = 0 :=
  existsUnique_critical_of_iteratedDeriv_two_pos (by norm_num)
    (by rw [deriv_benchmarkQuartic]; norm_num) (by rw [deriv_benchmarkQuartic]; norm_num)
    fun _ ht ↦ by linarith [iteratedDeriv_two_pos_of_le_280 (ht.2.le.trans (by norm_num))]

/-- Existence and uniqueness of the middle critical point of `benchmarkQuartic` in
`(487 / 100, 488 / 100)`. -/
theorem existsUnique_critical_benchmarkQuartic_mid :
    ∃! x ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100), deriv benchmarkQuartic x = 0 := by
  refine existsUnique_Ioo_eq_zero_of_deriv_neg (by norm_num)
    continuous_deriv_benchmarkQuartic.continuousOn (by rw [deriv_benchmarkQuartic]; norm_num)
    (by rw [deriv_benchmarkQuartic]; norm_num) fun t ht ↦ ?_
  rw [deriv_deriv_benchmarkQuartic, ← iteratedDeriv_two_benchmarkQuartic]
  linarith [iteratedDeriv_two_neg_of_mem_mid ((by norm_num : (467 / 100 : ℝ) ≤ 487 / 100).trans
    ht.1.le) (ht.2.le.trans (by norm_num))]

/-- Existence and uniqueness of the right critical point of `benchmarkQuartic` in
`(828 / 100, 829 / 100)`. -/
theorem existsUnique_critical_benchmarkQuartic_right :
    ∃! x ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100), deriv benchmarkQuartic x = 0 :=
  existsUnique_critical_of_iteratedDeriv_two_pos (by norm_num)
    (by rw [deriv_benchmarkQuartic]; norm_num) (by rw [deriv_benchmarkQuartic]; norm_num)
    fun _ ht ↦ by
      have hlo : (808 / 100 : ℝ) ≤ _ := (by norm_num : (808 / 100 : ℝ) ≤ 828 / 100).trans ht.1.le
      linarith [iteratedDeriv_two_pos_of_ge_808 hlo]

/-- Half-ULP localization of the three critical points of `benchmarkQuartic` in
`(2595 / 1000, 2600 / 1000)`, `(4870 / 1000, 4875 / 1000)`, and `(8280 / 1000, 8285 / 1000)`,
justifying their two-decimal roundings `2.60`, `4.87`, and `8.28`. -/
theorem critical_benchmarkQuartic_two_decimal_rounding {x1 x2 x3 : ℝ}
    (hx1_mem : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hx1 : deriv benchmarkQuartic x1 = 0)
    (hx2_mem : x2 ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100)) (hx2 : deriv benchmarkQuartic x2 = 0)
    (hx3_mem : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hx3 : deriv benchmarkQuartic x3 = 0) :
    x1 ∈ Set.Ioo (2595 / 1000 : ℝ) (2600 / 1000) ∧
      x2 ∈ Set.Ioo (4870 / 1000 : ℝ) (4875 / 1000) ∧
      x3 ∈ Set.Ioo (8280 / 1000 : ℝ) (8285 / 1000) := by
  obtain ⟨y1, ⟨hy1_mem, hy1_zero⟩, _⟩ := existsUnique_critical_of_iteratedDeriv_two_pos
    (by norm_num : (2595 / 1000 : ℝ) < 2600 / 1000)
    (by rw [deriv_benchmarkQuartic]; norm_num) (by rw [deriv_benchmarkQuartic]; norm_num)
    fun _ ht ↦ by linarith [iteratedDeriv_two_pos_of_le_280 (ht.2.le.trans (by norm_num))]
  obtain ⟨y2, ⟨hy2_mem, hy2_zero⟩, _⟩ := existsUnique_Ioo_eq_zero_of_deriv_neg
    (by norm_num : (4870 / 1000 : ℝ) < 4875 / 1000) continuous_deriv_benchmarkQuartic.continuousOn
    (by rw [deriv_benchmarkQuartic]; norm_num) (by rw [deriv_benchmarkQuartic]; norm_num)
    fun t ht ↦ by
      rw [deriv_deriv_benchmarkQuartic, ← iteratedDeriv_two_benchmarkQuartic]
      linarith [iteratedDeriv_two_neg_of_mem_mid
        ((by norm_num : (467 / 100 : ℝ) ≤ 4870 / 1000).trans ht.1.le) (ht.2.le.trans (by norm_num))]
  obtain ⟨y3, ⟨hy3_mem, hy3_zero⟩, _⟩ := existsUnique_critical_of_iteratedDeriv_two_pos
    (by norm_num : (8280 / 1000 : ℝ) < 8285 / 1000)
    (by rw [deriv_benchmarkQuartic]; norm_num) (by rw [deriv_benchmarkQuartic]; norm_num)
    fun t ht ↦ by
      have hlo : (808 / 100 : ℝ) ≤ t := (by norm_num : (808 / 100 : ℝ) ≤ 8280 / 1000).trans ht.1.le
      linarith [iteratedDeriv_two_pos_of_ge_808 hlo]
  exact ⟨((existsUnique_critical_benchmarkQuartic_left.choose_spec.2 x1 ⟨hx1_mem, hx1⟩).trans
      (existsUnique_critical_benchmarkQuartic_left.choose_spec.2 y1
        ⟨⟨by linarith [hy1_mem.1], by linarith [hy1_mem.2]⟩, hy1_zero⟩).symm) ▸ hy1_mem,
    ((existsUnique_critical_benchmarkQuartic_mid.choose_spec.2 x2 ⟨hx2_mem, hx2⟩).trans
      (existsUnique_critical_benchmarkQuartic_mid.choose_spec.2 y2
        ⟨⟨by linarith [hy2_mem.1], by linarith [hy2_mem.2]⟩, hy2_zero⟩).symm) ▸ hy2_mem,
    ((existsUnique_critical_benchmarkQuartic_right.choose_spec.2 x3 ⟨hx3_mem, hx3⟩).trans
      (existsUnique_critical_benchmarkQuartic_right.choose_spec.2 y3
        ⟨⟨by linarith [hy3_mem.1], by linarith [hy3_mem.2]⟩, hy3_zero⟩).symm) ▸ hy3_mem⟩

private lemma deriv_benchmarkQuartic_eq_mul_critical {x1 x2 x3 : ℝ}
    (hx1_mem : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hx1 : deriv benchmarkQuartic x1 = 0)
    (hx2_mem : x2 ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100)) (hx2 : deriv benchmarkQuartic x2 = 0)
    (hx3_mem : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hx3 : deriv benchmarkQuartic x3 = 0)
    (x : ℝ) :
    deriv benchmarkQuartic x = 4 * (x - x1) * (x - x2) * (x - x3) := by
  rw [deriv_benchmarkQuartic] at hx1 hx2 hx3 ⊢
  have hfac := cubic_factor_of_three_roots
    (show (4 : ℝ) * x1 ^ 3 + (-63) * x1 ^ 2 + 298 * x1 + (-419) = 0 by linarith)
    (show (4 : ℝ) * x2 ^ 3 + (-63) * x2 ^ 2 + 298 * x2 + (-419) = 0 by linarith)
    (show (4 : ℝ) * x3 ^ 3 + (-63) * x3 ^ 2 + 298 * x3 + (-419) = 0 by linarith)
    (by linarith [hx1_mem.2, hx2_mem.1]) (by linarith [hx2_mem.2, hx3_mem.1]) x
  linarith

/-- Every critical point of `benchmarkQuartic` on `ℝ` lies in one of the three isolating intervals
`(259 / 100, 260 / 100)`, `(487 / 100, 488 / 100)`, or `(828 / 100, 829 / 100)`. -/
theorem mem_critical_intervals_of_deriv_benchmarkQuartic_eq_zero {x : ℝ}
    (hx : deriv benchmarkQuartic x = 0) :
    x ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100) ∨
      x ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100) ∨
      x ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100) := by
  obtain ⟨x1, ⟨hx1_mem, hx1_zero⟩, _⟩ := existsUnique_critical_benchmarkQuartic_left
  obtain ⟨x2, ⟨hx2_mem, hx2_zero⟩, _⟩ := existsUnique_critical_benchmarkQuartic_mid
  obtain ⟨x3, ⟨hx3_mem, hx3_zero⟩, _⟩ := existsUnique_critical_benchmarkQuartic_right
  rw [deriv_benchmarkQuartic_eq_mul_critical hx1_mem hx1_zero hx2_mem hx2_zero hx3_mem hx3_zero x]
    at hx
  rcases mul_eq_zero.mp hx with h12_prod | hx3_eq
  · rcases mul_eq_zero.mp h12_prod with h1_prod | hx2_eq
    · have hx1_eq := (mul_eq_zero.mp h1_prod).resolve_left (by norm_num)
      exact Or.inl (by rwa [show x = x1 by linarith])
    · exact Or.inr (Or.inl (by rwa [show x = x2 by linarith]))
  · exact Or.inr (Or.inr (by rwa [show x = x3 by linarith]))

/-- Strict local-minimum classification for the left critical point of `benchmarkQuartic`: any
critical point `x ∈ (259 / 100, 260 / 100)` has strictly positive second derivative, is a local
minimum, and is not a local maximum. -/
theorem critical_benchmarkQuartic_left_props {x : ℝ}
    (hx_mem : x ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hcrit : deriv benchmarkQuartic x = 0) :
    0 < iteratedDeriv 2 benchmarkQuartic x ∧
      IsLocalMin benchmarkQuartic x ∧
      ¬ IsLocalMax benchmarkQuartic x :=
  localMin_props_of_iteratedDeriv_two_pos
    (by linarith [iteratedDeriv_two_pos_of_le_280 (hx_mem.2.le.trans (by norm_num))]) hcrit

/-- Strict local-maximum classification for the middle critical point of `benchmarkQuartic`: any
critical point `x ∈ (487 / 100, 488 / 100)` has strictly negative second derivative, is a local
maximum, and is not a local minimum. -/
theorem critical_benchmarkQuartic_mid_props {x : ℝ}
    (hx_mem : x ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100)) (hcrit : deriv benchmarkQuartic x = 0) :
    iteratedDeriv 2 benchmarkQuartic x < 0 ∧
      IsLocalMax benchmarkQuartic x ∧
      ¬ IsLocalMin benchmarkQuartic x := by
  have hd2_neg : iteratedDeriv 2 benchmarkQuartic x < 0 := by
    linarith [iteratedDeriv_two_neg_of_mem_mid
      ((by norm_num : (467 / 100 : ℝ) ≤ 487 / 100).trans hx_mem.1.le)
      (hx_mem.2.le.trans (by norm_num))]
  have hdd_neg : deriv (deriv benchmarkQuartic) x < 0 := by
    rwa [deriv_deriv_benchmarkQuartic, ← iteratedDeriv_two_benchmarkQuartic]
  have hmax := isLocalMax_of_deriv_deriv_neg hdd_neg hcrit continuous_benchmarkQuartic.continuousAt
  exact ⟨hd2_neg, hmax, fun hmin ↦
    not_isLocalMin_and_isLocalMax_of_iteratedDeriv_two_ne_zero hd2_neg.ne hmin hmax⟩

/-- Strict local-minimum classification for the right critical point of `benchmarkQuartic`: any
critical point `x ∈ (828 / 100, 829 / 100)` has strictly positive second derivative, is a local
minimum, and is not a local maximum. -/
theorem critical_benchmarkQuartic_right_props {x : ℝ}
    (hx_mem : x ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hcrit : deriv benchmarkQuartic x = 0) :
    0 < iteratedDeriv 2 benchmarkQuartic x ∧
      IsLocalMin benchmarkQuartic x ∧
      ¬ IsLocalMax benchmarkQuartic x :=
  localMin_props_of_iteratedDeriv_two_pos
    (by
      have hlo : (808 / 100 : ℝ) ≤ x := by linarith [hx_mem.1]
      linarith [iteratedDeriv_two_pos_of_ge_808 hlo]) hcrit

/-- Complete three-extremum classification of `benchmarkQuartic`: there exist `x1 < x2 < x3` in
`(2.59, 2.60)`, `(4.87, 4.88)`, and `(8.28, 8.29)` exhausting `{x | deriv benchmarkQuartic x = 0}`
such that `x1` and `x3` are local minima (and not local maxima) and `x2` is a local maximum (and
not a local minimum). -/
theorem exists_three_critical_points_benchmarkQuartic :
    ∃ x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100),
      ∃ x2 ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100),
        ∃ x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100),
          x1 < x2 ∧ x2 < x3 ∧
          {x : ℝ | deriv benchmarkQuartic x = 0} = {x1, x2, x3} ∧
          IsLocalMin benchmarkQuartic x1 ∧ ¬ IsLocalMax benchmarkQuartic x1 ∧
          IsLocalMax benchmarkQuartic x2 ∧ ¬ IsLocalMin benchmarkQuartic x2 ∧
          IsLocalMin benchmarkQuartic x3 ∧ ¬ IsLocalMax benchmarkQuartic x3 := by
  obtain ⟨x1, ⟨hx1_mem, hx1_zero⟩, hx1_uniq⟩ := existsUnique_critical_benchmarkQuartic_left
  obtain ⟨x2, ⟨hx2_mem, hx2_zero⟩, hx2_uniq⟩ := existsUnique_critical_benchmarkQuartic_mid
  obtain ⟨x3, ⟨hx3_mem, hx3_zero⟩, hx3_uniq⟩ := existsUnique_critical_benchmarkQuartic_right
  obtain ⟨_, hx1_min, hx1_nmax⟩ := critical_benchmarkQuartic_left_props hx1_mem hx1_zero
  obtain ⟨_, hx2_max, hx2_nmin⟩ := critical_benchmarkQuartic_mid_props hx2_mem hx2_zero
  obtain ⟨_, hx3_min, hx3_nmax⟩ := critical_benchmarkQuartic_right_props hx3_mem hx3_zero
  refine ⟨x1, hx1_mem, x2, hx2_mem, x3, hx3_mem,
    by linarith [hx1_mem.2, hx2_mem.1], by linarith [hx2_mem.2, hx3_mem.1], ?_,
    hx1_min, hx1_nmax, hx2_max, hx2_nmin, hx3_min, hx3_nmax⟩
  ext x
  simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
  refine ⟨fun hx ↦ ?_, by rintro (rfl | rfl | rfl) <;> assumption⟩
  rcases mem_critical_intervals_of_deriv_benchmarkQuartic_eq_zero hx with h1 | h2 | h3
  · exact Or.inl (hx1_uniq x ⟨h1, hx⟩)
  · exact Or.inr (Or.inl (hx2_uniq x ⟨h2, hx⟩))
  · exact Or.inr (Or.inr (hx3_uniq x ⟨h3, hx⟩))

/-- At the rounded two-decimal value `260 / 100` (`2.60`), `benchmarkQuartic` does not have a local
maximum (`deriv benchmarkQuartic (260 / 100) = 28 / 125 ≠ 0`). -/
theorem not_isLocalMax_benchmarkQuartic_left_decimal :
    ¬ IsLocalMax benchmarkQuartic (260 / 100) := fun h ↦ by
  have hd := h.deriv_eq_zero; rw [deriv_benchmarkQuartic] at hd; norm_num at hd

/-- At the rounded two-decimal value `487 / 100` (`4.87`), `benchmarkQuartic` does not have a local
minimum (`deriv benchmarkQuartic (487 / 100) = 3141 / 31250 ≠ 0`). -/
theorem not_isLocalMin_benchmarkQuartic_mid_decimal :
    ¬ IsLocalMin benchmarkQuartic (487 / 100) := fun h ↦ by
  have hd := h.deriv_eq_zero; rw [deriv_benchmarkQuartic] at hd; norm_num at hd

/-- At the rounded two-decimal value `828 / 100` (`8.28`), `benchmarkQuartic` does not have a local
maximum (`deriv benchmarkQuartic (828 / 100) = -1328 / 15625 ≠ 0`). -/
theorem not_isLocalMax_benchmarkQuartic_right_decimal :
    ¬ IsLocalMax benchmarkQuartic (828 / 100) := fun h ↦ by
  have hd := h.deriv_eq_zero; rw [deriv_benchmarkQuartic] at hd; norm_num at hd

/-! ### 3. Stopping Criterion and Q-G vs. L-G Comparison on `benchmarkQuartic` -/

/-- Consecutive-iterate convergence criterion `1 ≤ n ∧ |seq n - seq (n - 1)| ≤ tol` used to halt
iterative optimization and root-finding trajectories at step `n`. -/
def meetsStoppingCriterion (seq : ℕ → ℝ) (tol : ℝ) (n : ℕ) : Prop :=
  1 ≤ n ∧ |seq n - seq (n - 1)| ≤ tol

/-- Definitional unfolding of `meetsStoppingCriterion`. -/
theorem meetsStoppingCriterion_def (seq : ℕ → ℝ) (tol : ℝ) (n : ℕ) :
    meetsStoppingCriterion seq tol n = (1 ≤ n ∧ |seq n - seq (n - 1)| ≤ tol) := by rfl

/-- Logical characterization of `meetsStoppingCriterion`. -/
@[simp, grind =]
theorem meetsStoppingCriterion_iff {seq : ℕ → ℝ} {tol : ℝ} {n : ℕ} :
    meetsStoppingCriterion seq tol n ↔ 1 ≤ n ∧ |seq n - seq (n - 1)| ≤ tol := by rfl

/-- The stopping criterion cannot hold at iteration `0` since no predecessor iterate `n - 1` exists.
-/
theorem not_meetsStoppingCriterion_zero (seq : ℕ → ℝ) (tol : ℝ) :
    ¬ meetsStoppingCriterion seq tol 0 := by simp

/-- Benchmark convergence tolerance `10^{-4} = (10 : ℝ)⁻¹ ^ 4`. -/
noncomputable def benchmarkTolerance : ℝ := (10 : ℝ)⁻¹ ^ 4

/-- Definitional unfolding of `benchmarkTolerance`. -/
theorem benchmarkTolerance_def : benchmarkTolerance = (10 : ℝ)⁻¹ ^ 4 := by rfl

/-- Rational evaluation `benchmarkTolerance = 1 / 10000`. -/
theorem benchmarkTolerance_eq : benchmarkTolerance = 1 / 10000 := by
  rw [benchmarkTolerance_def]; norm_num

/-- Strict positivity of `benchmarkTolerance`. -/
theorem benchmarkTolerance_pos : 0 < benchmarkTolerance := by rw [benchmarkTolerance_eq]; norm_num

/-- Explicit closed-form formula for the Quadratic Gradient step `quadGradStep benchmarkQuartic x`
at every point where `12 * x^2 - 126 * x + 298 ≠ 0`. -/
theorem quadGradStep_benchmarkQuartic {x : ℝ} (h2 : 12 * x ^ 2 - 126 * x + 298 ≠ 0) :
    quadGradStep benchmarkQuartic x =
      x - (4 * x ^ 3 - 63 * x ^ 2 + 298 * x - 419) / (12 * x ^ 2 - 126 * x + 298) := by
  have hd2 : iteratedDeriv 2 benchmarkQuartic x ≠ 0 := by rwa [iteratedDeriv_two_benchmarkQuartic]
  rw [quadGradStep_eq_newton_deriv (contDiff_benchmarkQuartic 2).contDiffAt hd2,
    deriv_benchmarkQuartic, iteratedDeriv_two_benchmarkQuartic]

/-- Explicit closed-form formula for the Linear Gradient minimization step
`linearGradMinStep benchmarkQuartic a x` with step size `a`. -/
theorem linearGradMinStep_benchmarkQuartic (a x : ℝ) :
    linearGradMinStep benchmarkQuartic a x = x - a * (4 * x ^ 3 - 63 * x ^ 2 + 298 * x - 419) := by
  rw [linearGradMinStep_eq (differentiable_benchmarkQuartic x), deriv_benchmarkQuartic]

/-- First Q-G iterate on `benchmarkQuartic` from `x0 = 5`: `quadGradIter benchmarkQuartic 1 5 =
39 / 8` (`4.875`). -/
theorem quadGradIter_benchmarkQuartic_one_five : quadGradIter benchmarkQuartic 1 5 = 39 / 8 := by
  rw [quadGradIter_succ, quadGradIter_zero, quadGradStep_benchmarkQuartic (by norm_num)]; norm_num

/-- Second Q-G iterate on `benchmarkQuartic` from `x0 = 5`: `quadGradIter benchmarkQuartic 2 5 =
346 / 71` (`≈ 4.8732394`). -/
theorem quadGradIter_benchmarkQuartic_two_five : quadGradIter benchmarkQuartic 2 5 = 346 / 71 := by
  rw [quadGradIter_succ benchmarkQuartic 1 5, quadGradIter_benchmarkQuartic_one_five,
    quadGradStep_benchmarkQuartic (by norm_num)]; norm_num

/-- Third Q-G iterate on `benchmarkQuartic` from `x0 = 5`: `quadGradIter benchmarkQuartic 3 5 =
54151071 / 11111926` (`≈ 4.8732390`). -/
theorem quadGradIter_benchmarkQuartic_three_five :
    quadGradIter benchmarkQuartic 3 5 = 54151071 / 11111926 := by
  rw [quadGradIter_succ benchmarkQuartic 2 5, quadGradIter_benchmarkQuartic_two_five,
    quadGradStep_benchmarkQuartic (by norm_num)]; norm_num

/-- From `x0 = 5`, Q-G does not yet meet `benchmarkTolerance` at step `n = 1`
(`|x_1 - x_0| = 1 / 8 > 10^{-4}`). -/
theorem not_meetsStoppingCriterion_quadGradIter_five_one :
    ¬ meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n 5) benchmarkTolerance 1 := by
  rw [meetsStoppingCriterion_iff, benchmarkTolerance_eq, Nat.sub_self,
    quadGradIter_benchmarkQuartic_one_five, quadGradIter_zero]; norm_num

/-- From `x0 = 5`, Q-G does not yet meet `benchmarkTolerance` at step `n = 2`
(`|x_2 - x_1| = 1 / 568 > 10^{-4}`). -/
theorem not_meetsStoppingCriterion_quadGradIter_five_two :
    ¬ meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n 5) benchmarkTolerance 2 := by
  rw [meetsStoppingCriterion_iff, benchmarkTolerance_eq, show (2 - 1 : ℕ) = 1 from rfl,
    quadGradIter_benchmarkQuartic_two_five, quadGradIter_benchmarkQuartic_one_five]; norm_num

/-- Certified rapid convergence of Q-G to the local maximum in `(4.87, 4.88)` from `x0 = 5`: Q-G
meets `benchmarkTolerance` (`10^{-4}`) at iteration `n = 3` with iterate inside `(4.87, 4.88)`. -/
theorem meetsStoppingCriterion_quadGradIter_five_three :
    meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n 5) benchmarkTolerance 3 ∧
      quadGradIter benchmarkQuartic 3 5 ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100) := by
  refine ⟨?_, by rw [quadGradIter_benchmarkQuartic_three_five]; constructor <;> norm_num⟩
  rw [meetsStoppingCriterion_iff, benchmarkTolerance_eq, show (3 - 1 : ℕ) = 2 from rfl,
    quadGradIter_benchmarkQuartic_three_five, quadGradIter_benchmarkQuartic_two_five]
  exact ⟨by omega, by norm_num⟩

/-- Repulsion of L-G minimization (`a = 1 / 20 = 0.05`) from the local maximum region at `x0 = 5`:
`linearGradMinStep benchmarkQuartic (1 / 20) 5 = 26 / 5 = 5.2`, moving strictly away from
`(487 / 100, 488 / 100)`. -/
theorem linearGradMinStep_benchmarkQuartic_five :
    linearGradMinStep benchmarkQuartic (1 / 20) 5 = 26 / 5 ∧
      ∀ xStar ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100),
        |5 - xStar| < |linearGradMinStep benchmarkQuartic (1 / 20) 5 - xStar| := by
  have hval : linearGradMinStep benchmarkQuartic (1 / 20) 5 = 26 / 5 := by
    rw [linearGradMinStep_benchmarkQuartic]; norm_num
  refine ⟨hval, fun xStar hxStar ↦ ?_⟩
  rw [hval, abs_of_pos (by linarith [hxStar.2]), abs_of_pos (by linarith [hxStar.2])]; linarith

/-- Global repulsion of `linearGradMinStep benchmarkQuartic a` (for every positive step size
`a > 0`, including `a = 1 / 20 = 0.05`) from the local maximum `x2`: for every non-stationary point
`x ∈ (x1, x3)` strictly between the two local minima with `x ≠ x2`, a single L-G minimization step
strictly increases distance to `x2`. -/
theorem abs_sub_lt_abs_linearGradMinStep_benchmarkQuartic_sub_mid
    {x1 x2 x3 a x : ℝ}
    (hx1_mem : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hx1 : deriv benchmarkQuartic x1 = 0)
    (hx2_mem : x2 ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100)) (hx2 : deriv benchmarkQuartic x2 = 0)
    (hx3_mem : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hx3 : deriv benchmarkQuartic x3 = 0)
    (ha : 0 < a) (hx_in : x ∈ Set.Ioo x1 x3) (hne : x ≠ x2) :
    |x - x2| < |linearGradMinStep benchmarkQuartic a x - x2| := by
  have hd_fac := deriv_benchmarkQuartic_eq_mul_critical hx1_mem hx1 hx2_mem hx2 hx3_mem hx3 x
  rw [linearGradMinStep_eq (differentiable_benchmarkQuartic x)]
  have hf1 : 0 < x - x1 := sub_pos.mpr hx_in.1
  have hf3 : x - x3 < 0 := sub_neg.mpr hx_in.2
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hd_pos : 0 < deriv benchmarkQuartic x := by
      rw [hd_fac]
      exact mul_pos_of_neg_of_neg (mul_neg_of_pos_of_neg (by positivity) (sub_neg.mpr hlt)) hf3
    have had_pos : 0 < a * deriv benchmarkQuartic x := mul_pos ha hd_pos
    rw [abs_of_neg (sub_neg.mpr hlt), abs_of_neg (by linarith)]; linarith
  · have hf2 : 0 < x - x2 := sub_pos.mpr hgt
    have hd_neg : deriv benchmarkQuartic x < 0 := by
      rw [hd_fac]; exact mul_neg_of_pos_of_neg (by positivity) hf3
    have had_neg : a * deriv benchmarkQuartic x < 0 := mul_neg_of_pos_of_neg ha hd_neg
    rw [abs_of_pos hf2, abs_of_pos (by linarith)]; linarith

/-- Linear-stability violation of L-G minimization at `a = 1 / 20` (`0.05`) across the left
critical-point interval `(259 / 100, 260 / 100)`: `40 < iteratedDeriv 2 benchmarkQuartic x` and
`1 < |1 - (1 / 20) * iteratedDeriv 2 benchmarkQuartic x|`. -/
theorem one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_left {x : ℝ}
    (hx : x ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) :
    40 < iteratedDeriv 2 benchmarkQuartic x ∧
      1 < |1 - (1 / 20 : ℝ) * iteratedDeriv 2 benchmarkQuartic x| := by
  have hd2 : 40 < iteratedDeriv 2 benchmarkQuartic x := by
    rw [iteratedDeriv_two_benchmarkQuartic]
    nlinarith [hx.2, show 12 * x ^ 2 - 126 * x + 298 = 12 * (21 / 4 - x) ^ 2 - 131 / 4 by ring]
  exact ⟨hd2, by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Linear-stability violation of L-G minimization at `a = 1 / 20` (`0.05`) across the right
critical-point interval `(828 / 100, 829 / 100)`: `40 < iteratedDeriv 2 benchmarkQuartic x` and
`1 < |1 - (1 / 20) * iteratedDeriv 2 benchmarkQuartic x|`. -/
theorem one_lt_abs_one_sub_twentieth_mul_iteratedDeriv_two_right {x : ℝ}
    (hx : x ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) :
    40 < iteratedDeriv 2 benchmarkQuartic x ∧
      1 < |1 - (1 / 20 : ℝ) * iteratedDeriv 2 benchmarkQuartic x| := by
  have hd2 : 40 < iteratedDeriv 2 benchmarkQuartic x := by
    have hlo : (808 / 100 : ℝ) ≤ x := by linarith [hx.1]
    linarith [iteratedDeriv_two_pos_of_ge_808 hlo]
  exact ⟨hd2, by rw [abs_of_neg (by linarith)]; linarith⟩

/-- Divergence of the L-G minimization trajectory on `benchmarkQuartic` at the step size
`a = 1 / 20` (`0.05`) from the initial grid point `x0 = 0`:
`|linearGradMinIter benchmarkQuartic (1 / 20) n 0| → +∞` as `n → ∞`. -/
theorem tendsto_abs_linearGradMinIter_benchmarkQuartic_twentieth_zero_atTop :
    Filter.Tendsto (fun n ↦ |linearGradMinIter benchmarkQuartic (1 / 20) n 0|)
      Filter.atTop Filter.atTop := by
  have hstep_grow : ∀ x : ℝ, 15 ≤ |x - 5| →
      2 * |x - 5| ≤ |linearGradMinStep benchmarkQuartic (1 / 20) x - 5| := fun x hx ↦ by
    set u := x - 5
    rw [show linearGradMinStep benchmarkQuartic (1 / 20) x - 5 = -(1 / 5) * u ^ 3 +
      (3 / 20) * u ^ 2 + (13 / 5) * u + 1 / 5 by
      rw [linearGradMinStep_benchmarkQuartic, show x = u + 5 by dsimp only [u]; ring]; ring]
    rcases le_or_gt 0 u with hu | hu
    · rw [abs_of_nonneg hu] at hx ⊢
      have hneg : -(1 / 5) * u ^ 3 + (3 / 20) * u ^ 2 + (13 / 5) * u + 1 / 5 ≤ -2 * u := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ u - 15) (sq_nonneg u),
          mul_nonneg hu (by linarith : 0 ≤ u - 15)]
      rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_neg hu] at hx ⊢
      have hpos : 2 * (-u) ≤ -(1 / 5) * u ^ 3 + (3 / 20) * u ^ 2 + (13 / 5) * u + 1 / 5 := by
        nlinarith [mul_nonneg (by linarith : 0 ≤ -15 - u) (sq_nonneg u),
          mul_nonneg (by linarith : 0 ≤ -u) (by linarith : 0 ≤ -15 - u)]
      rw [abs_of_pos (by linarith)]; exact hpos
  have hiter_grow : ∀ k : ℕ,
      (2 : ℝ) ^ k * 15 ≤ |linearGradMinIter benchmarkQuartic (1 / 20) (k + 1) 0 - 5| := fun k ↦ by
    induction k with
    | zero =>
      rw [pow_zero, one_mul, linearGradMinIter_succ, linearGradMinIter_zero,
        linearGradMinStep_benchmarkQuartic]; norm_num
    | succ k ih =>
      rw [linearGradMinIter_succ, pow_succ']
      linarith [hstep_grow _ (by linarith [one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2) (n := k)])]
  have hlower : ∀ n : ℕ,
      5 * (2 : ℝ) ^ n + (-5) ≤ |linearGradMinIter benchmarkQuartic (1 / 20) n 0| := by
    rintro (_ | k)
    · simp
    · have hk := hiter_grow k
      have htri := abs_sub (linearGradMinIter benchmarkQuartic (1 / 20) (k + 1) 0) 5
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 5)] at htri
      rw [pow_succ']; linarith [show (0 : ℝ) ≤ (2 : ℝ) ^ k by positivity]
  exact Filter.tendsto_atTop_mono hlower
    (((tendsto_pow_atTop_atTop_of_one_lt one_lt_two).const_mul_atTop
      (by norm_num : (0 : ℝ) < 5)).atTop_add tendsto_const_nhds)

private lemma uIcc_subset_closedBall_self {xStar r x : ℝ} (hx : x ∈ Metric.closedBall xStar r) :
    Set.uIcc xStar x ⊆ Metric.closedBall xStar r := fun t ht ↦ by
  obtain ⟨hx1, hx2⟩ := mem_Icc_of_mem_closedBall hx; rw [Metric.mem_closedBall, Real.dist_eq]
  rcases Set.mem_uIcc.mp ht with ⟨h1, h2⟩ | ⟨h1, h2⟩ <;> exact abs_le.mpr ⟨by linarith, by linarith⟩

private lemma hasDerivAt_linearGradMinStep_benchmarkQuartic (a t : ℝ) :
    HasDerivAt (linearGradMinStep benchmarkQuartic a) (1 - a * iteratedDeriv 2 benchmarkQuartic t)
      t := by
  rw [funext (linearGradMinStep_benchmarkQuartic a), iteratedDeriv_two_benchmarkQuartic]
  exact (hasDerivAt_id t).sub ((hasDerivAt_cubic_deriv_aux t).const_mul a)

private lemma abs_sub_le_of_deriv_le_Ioo {g : ℝ → ℝ} {a b q : ℝ} (hab : a < b)
    (hg : Differentiable ℝ g) (hd : ∀ c ∈ Set.Ioo a b, |deriv g c| ≤ q) :
    |g b - g a| ≤ q * (b - a) := by
  obtain ⟨c, hc, hslope⟩ :=
    exists_deriv_eq_slope g hab hg.continuous.continuousOn hg.differentiableOn
  have hpos : 0 < b - a := sub_pos.mpr hab
  rw [((eq_div_iff hpos.ne').mp hslope).symm, abs_mul, abs_of_pos hpos]
  exact mul_le_mul_of_nonneg_right (hd c hc) hpos.le

private lemma linearGradMinIter_contraction_of_deriv_le {a xStar r q x0 : ℝ} (hq0 : 0 ≤ q)
    (hq1 : q < 1) (hcrit : deriv benchmarkQuartic xStar = 0)
    (hd : ∀ t ∈ Metric.closedBall xStar r, |deriv (linearGradMinStep benchmarkQuartic a) t| ≤ q)
    (hx0 : x0 ∈ Metric.closedBall xStar r) :
    (∀ n : ℕ, linearGradMinIter benchmarkQuartic a n x0 ∈ Metric.closedBall xStar r) ∧
      (∀ n : ℕ, |linearGradMinIter benchmarkQuartic a n x0 - xStar| ≤ q ^ n * |x0 - xStar|) ∧
      Filter.Tendsto (fun n ↦ linearGradMinIter benchmarkQuartic a n x0)
        Filter.atTop (nhds xStar) := by
  set g := linearGradMinStep benchmarkQuartic a
  have hg_diff : Differentiable ℝ g :=
    fun t ↦ (hasDerivAt_linearGradMinStep_benchmarkQuartic a t).differentiableAt
  have hg_fix : g xStar = xStar := by
    dsimp only [g]
    rw [linearGradMinStep_eq (differentiable_benchmarkQuartic xStar), hcrit, mul_zero, sub_zero]
  have hstep : ∀ x ∈ Metric.closedBall xStar r, |g x - xStar| ≤ q * |x - xStar| := fun x hx ↦ by
    rcases lt_trichotomy x xStar with hlt | rfl | hgt
    · have hb := abs_sub_le_of_deriv_le_Ioo hlt hg_diff fun c hc ↦ hd c
        (uIcc_subset_closedBall_self hx (Set.uIcc_of_ge hlt.le ▸ Set.Ioo_subset_Icc_self hc))
      rw [hg_fix, abs_sub_comm] at hb; rwa [abs_of_neg (sub_neg.mpr hlt), neg_sub]
    · simp [hg_fix]
    · have hb := abs_sub_le_of_deriv_le_Ioo hgt hg_diff fun c hc ↦ hd c
        (uIcc_subset_closedBall_self hx (Set.uIcc_of_le hgt.le ▸ Set.Ioo_subset_Icc_self hc))
      rwa [hg_fix, ← abs_of_pos (sub_pos.mpr hgt)] at hb
  have hx0_r : |x0 - xStar| ≤ r := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx0
  have htraj : ∀ n : ℕ, linearGradMinIter benchmarkQuartic a n x0 ∈ Metric.closedBall xStar r ∧
      |linearGradMinIter benchmarkQuartic a n x0 - xStar| ≤ q ^ n * |x0 - xStar| := fun n ↦ by
    induction n with
    | zero => rw [linearGradMinIter_zero]; exact ⟨hx0, by simp⟩
    | succ n ih =>
      rw [linearGradMinIter_succ]
      have hnext : |g (linearGradMinIter benchmarkQuartic a n x0) - xStar| ≤
          q ^ (n + 1) * |x0 - xStar| := by
        rw [pow_succ', mul_assoc]; exact (hstep _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hq0)
      refine ⟨?_, hnext⟩; rw [Metric.mem_closedBall, Real.dist_eq]
      exact hnext.trans ((mul_le_mul_of_nonneg_right (pow_le_one₀ hq0 hq1.le)
        (abs_nonneg _)).trans (by linarith))
  refine ⟨fun n ↦ (htraj n).1, fun n ↦ (htraj n).2, ?_⟩
  rw [tendsto_iff_norm_sub_tendsto_zero]
  have hpow : Filter.Tendsto (fun n : ℕ ↦ q ^ n * |x0 - xStar|) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hq0 hq1).mul_const |x0 - xStar|
  simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) (fun n ↦ (htraj n).2) hpow

/-- Uniform derivative contraction bound `|deriv (linearGradMinStep benchmarkQuartic (1 / 200)) t|
≤ 81 / 100` on `Metric.closedBall x1 (1 / 5)` around the left critical point `x1`. -/
theorem abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_left {x1 t : ℝ}
    (hx1 : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (ht : t ∈ Metric.closedBall x1 (1 / 5)) :
    |deriv (linearGradMinStep benchmarkQuartic (1 / 200)) t| ≤ 81 / 100 := by
  obtain ⟨ht1, ht2⟩ := mem_Icc_of_mem_closedBall ht
  have hd2_low := iteratedDeriv_two_pos_of_le_280 (by linarith [hx1.2] : t ≤ 280 / 100)
  have hd2_high : iteratedDeriv 2 benchmarkQuartic t ≤ 66 := by
    rw [iteratedDeriv_two_benchmarkQuartic]
    nlinarith [hx1.1, hx1.2, show 12 * t ^ 2 - 126 * t + 298 = 12 * (21 / 4 - t) ^ 2 - 131 / 4 by
      ring]
  rw [(hasDerivAt_linearGradMinStep_benchmarkQuartic (1 / 200) t).deriv]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Certified local contraction and geometric convergence of L-G minimization at `a = 1 / 200`
(`0.005`) to the left local minimum `x1` on `Metric.closedBall x1 (1 / 5)`. -/
theorem tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_left {x1 x0 : ℝ}
    (hx1 : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hcrit : deriv benchmarkQuartic x1 = 0)
    (hx0 : x0 ∈ Metric.closedBall x1 (1 / 5)) :
    (∀ n : ℕ, linearGradMinIter benchmarkQuartic (1 / 200) n x0 ∈ Metric.closedBall x1 (1 / 5)) ∧
      (∀ n : ℕ, |linearGradMinIter benchmarkQuartic (1 / 200) n x0 - x1| ≤
        (81 / 100 : ℝ) ^ n * |x0 - x1|) ∧
      Filter.Tendsto (fun n ↦ linearGradMinIter benchmarkQuartic (1 / 200) n x0)
        Filter.atTop (nhds x1) :=
  linearGradMinIter_contraction_of_deriv_le (by norm_num) (by norm_num) hcrit
    (fun _ ht ↦ abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_left hx1 ht) hx0

/-- Uniform derivative contraction bound `|deriv (linearGradMinStep benchmarkQuartic (1 / 200)) t|
≤ 69 / 100` on `Metric.closedBall x3 (1 / 5)` around the right critical point `x3`. -/
theorem abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_right {x3 t : ℝ}
    (hx3 : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (ht : t ∈ Metric.closedBall x3 (1 / 5)) :
    |deriv (linearGradMinStep benchmarkQuartic (1 / 200)) t| ≤ 69 / 100 := by
  obtain ⟨ht1, ht2⟩ := mem_Icc_of_mem_closedBall ht
  have hd2_low := iteratedDeriv_two_pos_of_ge_808 (by linarith [hx3.1] : (808 / 100 : ℝ) ≤ t)
  have hd2_high : iteratedDeriv 2 benchmarkQuartic t ≤ 94 := by
    rw [iteratedDeriv_two_benchmarkQuartic]
    nlinarith [hx3.1, hx3.2, show 12 * t ^ 2 - 126 * t + 298 = 12 * (t - 21 / 4) ^ 2 - 131 / 4 by
      ring]
  rw [(hasDerivAt_linearGradMinStep_benchmarkQuartic (1 / 200) t).deriv]
  exact abs_le.mpr ⟨by linarith, by linarith⟩

/-- Certified local contraction and geometric convergence of L-G minimization at `a = 1 / 200`
(`0.005`) to the right local minimum `x3` on `Metric.closedBall x3 (1 / 5)`. -/
theorem tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_right {x3 x0 : ℝ}
    (hx3 : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hcrit : deriv benchmarkQuartic x3 = 0)
    (hx0 : x0 ∈ Metric.closedBall x3 (1 / 5)) :
    (∀ n : ℕ, linearGradMinIter benchmarkQuartic (1 / 200) n x0 ∈ Metric.closedBall x3 (1 / 5)) ∧
      (∀ n : ℕ, |linearGradMinIter benchmarkQuartic (1 / 200) n x0 - x3| ≤
        (69 / 100 : ℝ) ^ n * |x0 - x3|) ∧
      Filter.Tendsto (fun n ↦ linearGradMinIter benchmarkQuartic (1 / 200) n x0)
        Filter.atTop (nhds x3) :=
  linearGradMinIter_contraction_of_deriv_le (by norm_num) (by norm_num) hcrit
    (fun _ ht ↦ abs_deriv_linearGradMinStep_benchmarkQuartic_two_hundredth_le_right hx3 ht) hx0

/-- Convergence of L-G minimization (`a = 1 / 200 = 0.005`) to both local minima `x1` and `x3`
from the `[0, 10]` grid points `x0 = 13 / 5` (`2.6`) and `x0 = 41 / 5` (`8.2`). -/
theorem tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_grid {x1 x3 : ℝ}
    (hx1 : x1 ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) (hcrit1 : deriv benchmarkQuartic x1 = 0)
    (hx3 : x3 ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) (hcrit3 : deriv benchmarkQuartic x3 = 0) :
    Filter.Tendsto (fun n ↦ linearGradMinIter benchmarkQuartic (1 / 200) n (13 / 5))
        Filter.atTop (nhds x1) ∧
      Filter.Tendsto (fun n ↦ linearGradMinIter benchmarkQuartic (1 / 200) n (41 / 5))
        Filter.atTop (nhds x3) :=
  ⟨(tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_left hx1 hcrit1 (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hx1.2], by linarith [hx1.1]⟩)).2.2,
    (tendsto_linearGradMinIter_benchmarkQuartic_two_hundredth_right hx3 hcrit3 (by
      rw [Metric.mem_closedBall, Real.dist_eq]
      exact abs_le.mpr ⟨by linarith [hx3.2], by linarith [hx3.1]⟩)).2.2⟩

private lemma quadGrad_bounds_left {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100)) :
    (∀ t ∈ Metric.closedBall xStar (1 / 5), ContDiffAt ℝ 3 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), (39 : ℝ) ≤ |iteratedDeriv 2 benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), |iteratedDeriv 3 benchmarkQuartic t| ≤ 69) :=
  ⟨fun _ _ ↦ (contDiff_benchmarkQuartic 3).contDiffAt,
    fun t ht ↦ (iteratedDeriv_two_pos_of_le_280 (by
      linarith [(mem_Icc_of_mem_closedBall ht).2, hxStar.2])).trans (le_abs_self _),
    fun t ht ↦ by
      obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_three_benchmarkQuartic]
      exact abs_le.mpr ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩⟩

private lemma quadGrad_bounds_mid {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100)) :
    (∀ t ∈ Metric.closedBall xStar (1 / 5), ContDiffAt ℝ 3 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), (28 : ℝ) ≤ |iteratedDeriv 2 benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), |iteratedDeriv 3 benchmarkQuartic t| ≤ 14) :=
  ⟨fun _ _ ↦ (contDiff_benchmarkQuartic 3).contDiffAt,
    fun t ht ↦ by
      obtain ⟨ht1, ht2⟩ := mem_Icc_of_mem_closedBall ht
      have hlo : (467 / 100 : ℝ) ≤ t := by linarith [hxStar.1]
      have hhi : t ≤ 508 / 100 := by linarith [hxStar.2]
      have hd2 := iteratedDeriv_two_neg_of_mem_mid hlo hhi
      rw [abs_of_neg (by linarith)]; linarith,
    fun t ht ↦ by
      obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_three_benchmarkQuartic]
      exact abs_le.mpr ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩⟩

private lemma quadGrad_bounds_right {xStar : ℝ}
    (hxStar : xStar ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100)) :
    (∀ t ∈ Metric.closedBall xStar (1 / 5), ContDiffAt ℝ 3 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), (63 : ℝ) ≤ |iteratedDeriv 2 benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), |iteratedDeriv 3 benchmarkQuartic t| ≤ 78) :=
  ⟨fun _ _ ↦ (contDiff_benchmarkQuartic 3).contDiffAt,
    fun t ht ↦ (iteratedDeriv_two_pos_of_ge_808 (by
      linarith [(mem_Icc_of_mem_closedBall ht).1, hxStar.1])).trans (le_abs_self _),
    fun t ht ↦ by
      obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_three_benchmarkQuartic]
      exact abs_le.mpr ⟨by linarith [hxStar.1], by linarith [hxStar.2]⟩⟩

private lemma tendsto_quadGradIter_benchmarkQuartic_aux {xStar x0 m M3 C : ℝ}
    (hm_pos : 0 < m) (hC : M3 / (2 * m) = C) (hM3_bound : (M3 / (2 * m)) * (1 / 5) < 1)
    (hbounds : (∀ t ∈ Metric.closedBall xStar (1 / 5), ContDiffAt ℝ 3 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), m ≤ |iteratedDeriv 2 benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 5), |iteratedDeriv 3 benchmarkQuartic t| ≤ M3))
    (hcrit : deriv benchmarkQuartic xStar = 0) (hx0 : x0 ∈ Metric.closedBall xStar (1 / 5)) :
    (∀ n : ℕ, |quadGradIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      C * |quadGradIter benchmarkQuartic n x0 - xStar| ^ 2) ∧
      Filter.Tendsto (fun n ↦ quadGradIter benchmarkQuartic n x0) Filter.atTop (nhds xStar) := by
  obtain ⟨hy, hm, hM3⟩ := hbounds
  have hx0_le : |x0 - xStar| ≤ 1 / 5 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx0
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 x0 hx0)
  have hq : (M3 / (2 * m)) * |x0 - xStar| < 1 :=
    (mul_le_mul_of_nonneg_left hx0_le (by positivity)).trans_lt hM3_bound
  refine ⟨fun n ↦ hC ▸ abs_quadGradIter_succ_sub_le (by norm_num) hy hcrit hm_pos hm hM3 hx0 hq n,
    tendsto_quadGradIter (by norm_num) hy hcrit hm_pos hm hM3 hx0 hq⟩

/-- Certified basin of quadratic convergence of `quadGradIter benchmarkQuartic` to the left local
minimum `xStar ∈ (259 / 100, 260 / 100)` on `Metric.closedBall xStar (1 / 5)` (containing e.g.
`x0 = 5 / 2`), instantiating `tendsto_quadGradIter` and `abs_quadGradIter_succ_sub_le`. -/
theorem tendsto_quadGradIter_benchmarkQuartic_left {xStar x0 : ℝ}
    (hxStar : xStar ∈ Set.Ioo (259 / 100 : ℝ) (260 / 100))
    (hcrit : deriv benchmarkQuartic xStar = 0) (hx0 : x0 ∈ Metric.closedBall xStar (1 / 5)) :
    (∀ n : ℕ, |quadGradIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      (23 / 26 : ℝ) * |quadGradIter benchmarkQuartic n x0 - xStar| ^ 2) ∧
      Filter.Tendsto (fun n ↦ quadGradIter benchmarkQuartic n x0) Filter.atTop (nhds xStar) :=
  tendsto_quadGradIter_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num)
    (quadGrad_bounds_left hxStar) hcrit hx0

/-- Certified basin of quadratic convergence of `quadGradIter benchmarkQuartic` to the middle local
maximum `xStar ∈ (487 / 100, 488 / 100)` on `Metric.closedBall xStar (1 / 5)` (containing `x0 = 5`),
instantiating `tendsto_quadGradIter` on a genuine strict local maximum. -/
theorem tendsto_quadGradIter_benchmarkQuartic_mid {xStar x0 : ℝ}
    (hxStar : xStar ∈ Set.Ioo (487 / 100 : ℝ) (488 / 100))
    (hcrit : deriv benchmarkQuartic xStar = 0) (hx0 : x0 ∈ Metric.closedBall xStar (1 / 5)) :
    (∀ n : ℕ, |quadGradIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      (1 / 4 : ℝ) * |quadGradIter benchmarkQuartic n x0 - xStar| ^ 2) ∧
      Filter.Tendsto (fun n ↦ quadGradIter benchmarkQuartic n x0) Filter.atTop (nhds xStar) :=
  tendsto_quadGradIter_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num)
    (quadGrad_bounds_mid hxStar) hcrit hx0

/-- Certified basin of quadratic convergence of `quadGradIter benchmarkQuartic` to the right local
minimum `xStar ∈ (828 / 100, 829 / 100)` on `Metric.closedBall xStar (1 / 5)` (containing e.g.
`x0 = 83 / 10`), instantiating `tendsto_quadGradIter` and `abs_quadGradIter_succ_sub_le`. -/
theorem tendsto_quadGradIter_benchmarkQuartic_right {xStar x0 : ℝ}
    (hxStar : xStar ∈ Set.Ioo (828 / 100 : ℝ) (829 / 100))
    (hcrit : deriv benchmarkQuartic xStar = 0) (hx0 : x0 ∈ Metric.closedBall xStar (1 / 5)) :
    (∀ n : ℕ, |quadGradIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      (13 / 21 : ℝ) * |quadGradIter benchmarkQuartic n x0 - xStar| ^ 2) ∧
      Filter.Tendsto (fun n ↦ quadGradIter benchmarkQuartic n x0) Filter.atTop (nhds xStar) :=
  tendsto_quadGradIter_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num)
    (quadGrad_bounds_right hxStar) hcrit hx0

private lemma meetsStoppingCriterion_succ_of_abs_sub_le {seq : ℕ → ℝ} {xStar tol : ℝ} {n : ℕ}
    (hsum : |seq (n + 1) - xStar| + |seq n - xStar| ≤ tol) :
    meetsStoppingCriterion seq tol (n + 1) := by
  rw [meetsStoppingCriterion_iff, Nat.add_sub_cancel]; refine ⟨by omega, ?_⟩
  rw [show seq (n + 1) - seq n = (seq (n + 1) - xStar) - (seq n - xStar) by ring]
  exact (abs_sub _ _).trans hsum

private lemma not_meetsStoppingCriterion_succ_of_lt_abs_sub {seq : ℕ → ℝ} {xStar tol : ℝ} {n : ℕ}
    (hdiff : tol < |seq n - xStar| - |seq (n + 1) - xStar|) :
    ¬ meetsStoppingCriterion seq tol (n + 1) := by
  rw [meetsStoppingCriterion_iff, Nat.add_sub_cancel]; intro ⟨_, hle⟩
  have htri : |seq n - xStar| ≤ |seq (n + 1) - xStar| + |seq (n + 1) - seq n| := by
    rw [show seq n - xStar = (seq (n + 1) - xStar) - (seq (n + 1) - seq n) by ring]
    exact abs_sub _ _
  linarith

private lemma meetsStoppingCriterion_quadGradIter_three_aux {xStar x0 m M3 : ℝ}
    (hm_pos : 0 < m)
    (hy : ∀ t ∈ Metric.closedBall xStar (1 / 5), ContDiffAt ℝ 3 benchmarkQuartic t)
    (hcrit : deriv benchmarkQuartic xStar = 0)
    (hm : ∀ t ∈ Metric.closedBall xStar (1 / 5), m ≤ |iteratedDeriv 2 benchmarkQuartic t|)
    (hM3 : ∀ t ∈ Metric.closedBall xStar (1 / 5), |iteratedDeriv 3 benchmarkQuartic t| ≤ M3)
    (hx0_dist : |x0 - xStar| ≤ 1 / 10) (hq_bound : (M3 / (2 * m)) * |x0 - xStar| ≤ 1 / 11) :
    meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n x0) benchmarkTolerance 3 := by
  have hx0_ball : x0 ∈ Metric.closedBall xStar (1 / 5) := by
    rw [Metric.mem_closedBall, Real.dist_eq]; linarith
  have hM3_nonneg : 0 ≤ M3 := (abs_nonneg _).trans (hM3 x0 hx0_ball)
  have hq : (M3 / (2 * m)) * |x0 - xStar| < 1 := by linarith
  have hb2 := (abs_quadGradIter_sub_le (by norm_num : (0 : ℝ) < 1 / 5) hy hcrit hm_pos hm hM3
    hx0_ball hq 2).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hq_bound 3) hx0_dist
    (abs_nonneg _) (by norm_num))
  have hb3 := (abs_quadGradIter_sub_le (by norm_num : (0 : ℝ) < 1 / 5) hy hcrit hm_pos hm hM3
    hx0_ball hq 3).trans (mul_le_mul (pow_le_pow_left₀ (by positivity) hq_bound 7) hx0_dist
    (abs_nonneg _) (by norm_num))
  refine meetsStoppingCriterion_succ_of_abs_sub_le (xStar := xStar) ?_
  rw [benchmarkTolerance_eq]; linarith [show ((1 / 11 : ℝ) ^ 7 * (1 / 10)) +
    ((1 / 11 : ℝ) ^ 3 * (1 / 10)) ≤ 1 / 10000 by norm_num]

/-- From `x0 = 5 / 2` near the left local minimum, Q-G converges to the left critical point and
meets `benchmarkTolerance` (`10^{-4}`) at iteration `n = 3`. -/
theorem meetsStoppingCriterion_quadGradIter_left_three :
    meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n (5 / 2))
      benchmarkTolerance 3 := by
  obtain ⟨xStar, ⟨hxStar_mem, hcrit⟩, _⟩ := existsUnique_critical_benchmarkQuartic_left
  obtain ⟨hy, hm, hM3⟩ := quadGrad_bounds_left hxStar_mem
  have hd : |(5 / 2 : ℝ) - xStar| ≤ 1 / 10 :=
    abs_le.mpr ⟨by linarith [hxStar_mem.2], by linarith [hxStar_mem.1]⟩
  exact meetsStoppingCriterion_quadGradIter_three_aux (by norm_num) hy hcrit hm hM3 hd (by linarith)

/-- From `x0 = 83 / 10` near the right local minimum, Q-G converges to the right critical point and
meets `benchmarkTolerance` (`10^{-4}`) at iteration `n = 3`. -/
theorem meetsStoppingCriterion_quadGradIter_right_three :
    meetsStoppingCriterion (fun n ↦ quadGradIter benchmarkQuartic n (83 / 10))
      benchmarkTolerance 3 := by
  obtain ⟨xStar, ⟨hxStar_mem, hcrit⟩, _⟩ := existsUnique_critical_benchmarkQuartic_right
  obtain ⟨hy, hm, hM3⟩ := quadGrad_bounds_right hxStar_mem
  have hx0_dist : |(83 / 10 : ℝ) - xStar| ≤ 1 / 50 :=
    abs_le.mpr ⟨by linarith [hxStar_mem.2], by linarith [hxStar_mem.1]⟩
  exact meetsStoppingCriterion_quadGradIter_three_aux (by norm_num) hy hcrit hm hM3
    (by linarith) (by linarith)

/-! ### 4. C-NR vs. L-NR Fourth-Order Convergence and Stopping-Time Separation -/

/-- Explicit closed-form formula for the Linear Newton-Raphson step
`linearNRStep benchmarkQuartic x`. -/
theorem linearNRStep_benchmarkQuartic (x : ℝ) :
    linearNRStep benchmarkQuartic x =
      x - (x ^ 4 - 21 * x ^ 3 + 149 * x ^ 2 - 419 * x + 290) /
        (4 * x ^ 3 - 63 * x ^ 2 + 298 * x - 419) := by
  rw [linearNRStep_eq (differentiable_benchmarkQuartic x), benchmarkQuartic_def,
    deriv_benchmarkQuartic]

private lemma cubicNR_bounds_three {xStar M3 : ℝ} (hxStar : |24 * xStar - 126| + 24 / 10 ≤ M3)
    (hne : 0 < |24 * xStar - 126| - 24 / 10) :
    (∀ t ∈ Metric.closedBall xStar (1 / 10), |iteratedDeriv 3 benchmarkQuartic t| ≤ M3) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), iteratedDeriv 3 benchmarkQuartic t ≠ 0) :=
  ⟨fun t ht ↦ by
    obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_three_benchmarkQuartic]
    have htri := abs_add_le (24 * xStar - 126) (24 * (t - xStar))
    rw [show (24 * xStar - 126) + 24 * (t - xStar) = 24 * t - 126 by ring, abs_mul,
      abs_of_pos (by norm_num : (0 : ℝ) < 24)] at htri
    have hdist : |t - xStar| ≤ 1 / 10 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith,
   fun t ht h0 ↦ by
    obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_three_benchmarkQuartic] at h0
    have h1 := abs_add_le (24 * t - 126) (24 * (xStar - t))
    rw [show (24 * t - 126) + 24 * (xStar - t) = 24 * xStar - 126 by ring, h0, abs_zero,
      zero_add, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 24)] at h1
    have hdist : |xStar - t| ≤ 1 / 10 := by
      rw [abs_sub_comm]; exact abs_le.mpr ⟨by linarith, by linarith⟩
    linarith⟩

private lemma cubicNR_bounds_one :
    (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), ContDiffAt ℝ 4 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), (162 : ℝ) ≤ |deriv benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), |iteratedDeriv 2 benchmarkQuartic t| ≤ 195) ∧
      (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), |iteratedDeriv 3 benchmarkQuartic t| ≤ 105) ∧
      (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), |iteratedDeriv 4 benchmarkQuartic t| ≤ 24) ∧
      (∀ t ∈ Metric.closedBall (1 : ℝ) (1 / 10), iteratedDeriv 3 benchmarkQuartic t ≠ 0) := by
  have h3 := cubicNR_bounds_three (xStar := 1) (M3 := 105) (by norm_num) (by norm_num)
  refine ⟨fun _ _ ↦ (contDiff_benchmarkQuartic 4).contDiffAt, fun t ht ↦ ?_, fun t ht ↦ ?_,
    h3.1, fun t _ ↦ by rw [iteratedDeriv_four_benchmarkQuartic]; norm_num, h3.2⟩
  · obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht
    have hd_le : deriv benchmarkQuartic t ≤ -162 := by
      rw [deriv_benchmarkQuartic]
      linarith [sq_nonneg (11 / 10 - t), pow_nonneg (by linarith : 0 ≤ 11 / 10 - t) 3,
        show 4 * t ^ 3 - 63 * t ^ 2 + 298 * t - 419 = -81053 / 500 - 4348 / 25 * (11 / 10 - t) -
          249 / 5 * (11 / 10 - t) ^ 2 - 4 * (11 / 10 - t) ^ 3 by ring]
    rw [abs_of_neg (by linarith)]; linarith
  · obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_two_benchmarkQuartic]
    exact abs_le.mpr ⟨by nlinarith [show 12 * t ^ 2 - 126 * t + 298 - 17392 / 100 =
        (11 / 10 - t) * (564 / 5 - 12 * t) by ring],
      by nlinarith [show 19432 / 100 - (12 * t ^ 2 - 126 * t + 298) =
        (t - 9 / 10) * (576 / 5 - 12 * t) by ring]⟩

private lemma cubicNR_bounds_ten :
    (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), ContDiffAt ℝ 4 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), (237 : ℝ) ≤ |deriv benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), |iteratedDeriv 2 benchmarkQuartic t| ≤ 250) ∧
      (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), |iteratedDeriv 3 benchmarkQuartic t| ≤ 117) ∧
      (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), |iteratedDeriv 4 benchmarkQuartic t| ≤ 24) ∧
      (∀ t ∈ Metric.closedBall (10 : ℝ) (1 / 10), iteratedDeriv 3 benchmarkQuartic t ≠ 0) := by
  have h3 := cubicNR_bounds_three (xStar := 10) (M3 := 117) (by norm_num) (by norm_num)
  refine ⟨fun _ _ ↦ (contDiff_benchmarkQuartic 4).contDiffAt, fun t ht ↦ ?_, fun t ht ↦ ?_,
    h3.1, fun t _ ↦ by rw [iteratedDeriv_four_benchmarkQuartic]; norm_num, h3.2⟩
  · obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht
    have hd_ge : (237 : ℝ) ≤ deriv benchmarkQuartic t := by
      rw [deriv_benchmarkQuartic]
      linarith [sq_nonneg (t - 99 / 10), pow_nonneg (by linarith : 0 ≤ t - 99 / 10) 3,
        show 4 * t ^ 3 - 63 * t ^ 2 + 298 * t - 419 = 118883 / 500 + 5668 / 25 * (t - 99 / 10) +
          279 / 5 * (t - 99 / 10) ^ 2 + 4 * (t - 99 / 10) ^ 3 by ring]
    exact hd_ge.trans (le_abs_self _)
  · obtain ⟨_, _⟩ := mem_Icc_of_mem_closedBall ht; rw [iteratedDeriv_two_benchmarkQuartic]
    exact abs_le.mpr ⟨by nlinarith [show 12 * t ^ 2 - 126 * t + 298 - 22672 / 100 =
        (t - 99 / 10) * (12 * t - 36 / 5) by ring],
      by nlinarith [show 24952 / 100 - (12 * t ^ 2 - 126 * t + 298) =
        (101 / 10 - t) * (12 * t - 24 / 5) by ring]⟩

private lemma tendsto_cubicNRIter_benchmarkQuartic_aux {xStar x0 m1 M2 M3 M4 C : ℝ}
    (hm1_pos : 0 < m1) (hC : M4 / (12 * m1) = C)
    (hsmall1 : 2 * M2 * (1 / 10) + 2 * M3 * (1 / 10) ^ 2 ≤ m1 / 2)
    (hq : (M4 / (12 * m1)) * (1 / 10) ^ 3 < 1)
    (hbounds : (∀ t ∈ Metric.closedBall xStar (1 / 10), ContDiffAt ℝ 4 benchmarkQuartic t) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), m1 ≤ |deriv benchmarkQuartic t|) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), |iteratedDeriv 2 benchmarkQuartic t| ≤ M2) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), |iteratedDeriv 3 benchmarkQuartic t| ≤ M3) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), |iteratedDeriv 4 benchmarkQuartic t| ≤ M4) ∧
      (∀ t ∈ Metric.closedBall xStar (1 / 10), iteratedDeriv 3 benchmarkQuartic t ≠ 0))
    (hroot : benchmarkQuartic xStar = 0) (hx0 : x0 ∈ Metric.closedBall xStar (1 / 10)) :
    (∀ n : ℕ, |cubicNRIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      C * |cubicNRIter benchmarkQuartic n x0 - xStar| ^ 4) ∧
      Filter.Tendsto (fun n ↦ cubicNRIter benchmarkQuartic n x0) Filter.atTop (nhds xStar) := by
  obtain ⟨hy, hm1, hM2, hM3, hM4, h3_ne⟩ := hbounds
  have hx0_dist : |x0 - xStar| ≤ 1 / 10 := by simpa [Metric.mem_closedBall, Real.dist_eq] using hx0
  have hM2_nn : 0 ≤ M2 := (abs_nonneg _).trans (hM2 x0 hx0)
  have hM3_nn : 0 ≤ M3 := (abs_nonneg _).trans (hM3 x0 hx0)
  have hM4_nn : 0 ≤ M4 := (abs_nonneg _).trans (hM4 x0 hx0)
  have hs : 2 * M2 * |x0 - xStar| + 2 * M3 * |x0 - xStar| ^ 2 ≤ m1 / 2 :=
    (add_le_add (mul_le_mul_of_nonneg_left hx0_dist (by positivity)) (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (abs_nonneg _) hx0_dist 2) (by positivity))).trans hsmall1
  have hq' : (M4 / (12 * m1)) * |x0 - xStar| ^ 3 < 1 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hx0_dist 3)
      (by positivity)).trans_lt hq
  exact ⟨fun n ↦ hC ▸ abs_cubicNRIter_succ_sub_le_fourth_order (by norm_num) hy hroot hm1_pos hm1
    hM2 hM3 hM4 h3_ne hx0 hs hq' n,
    tendsto_cubicNRIter (by norm_num) hy hroot hm1_pos hm1 hM2 hM3 hM4 h3_ne hx0 hs hq'⟩

/-- Certified fourth-order convergence of `cubicNRIter benchmarkQuartic` to the simple root `1`
across `Metric.closedBall 1 (1 / 10)`, instantiating `tendsto_cubicNRIter` and
`abs_cubicNRIter_succ_sub_le_fourth_order` on a degree-four polynomial with nonzero fourth
derivative. -/
theorem tendsto_cubicNRIter_benchmarkQuartic_one {x0 : ℝ}
    (hx0 : x0 ∈ Metric.closedBall (1 : ℝ) (1 / 10)) :
    (∀ n : ℕ, |cubicNRIter benchmarkQuartic (n + 1) x0 - 1| ≤
      (1 / 81 : ℝ) * |cubicNRIter benchmarkQuartic n x0 - 1| ^ 4) ∧
      Filter.Tendsto (fun n ↦ cubicNRIter benchmarkQuartic n x0) Filter.atTop (nhds 1) :=
  tendsto_cubicNRIter_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cubicNR_bounds_one benchmarkQuartic_one hx0

/-- Certified single-step fourth-order error bound of `cubicNRStep benchmarkQuartic` on
`Metric.closedBall 1 (1 / 10)`: `|cubicNRStep benchmarkQuartic x - 1| ≤ (1 / 81) * |x - 1|^4`. -/
theorem abs_cubicNRStep_benchmarkQuartic_sub_one_le {x : ℝ}
    (hx : x ∈ Metric.closedBall (1 : ℝ) (1 / 10)) :
    |cubicNRStep benchmarkQuartic x - 1| ≤ (1 / 81 : ℝ) * |x - 1| ^ 4 := by
  simpa using (tendsto_cubicNRIter_benchmarkQuartic_one hx).1 0

/-- Certified fourth-order convergence of `cubicNRIter benchmarkQuartic` to the simple root `10`
across `Metric.closedBall 10 (1 / 10)`, instantiating `tendsto_cubicNRIter` and
`abs_cubicNRIter_succ_sub_le_fourth_order` at the second real root of `benchmarkQuartic`. -/
theorem tendsto_cubicNRIter_benchmarkQuartic_ten {x0 : ℝ}
    (hx0 : x0 ∈ Metric.closedBall (10 : ℝ) (1 / 10)) :
    (∀ n : ℕ, |cubicNRIter benchmarkQuartic (n + 1) x0 - 10| ≤
      (2 / 237 : ℝ) * |cubicNRIter benchmarkQuartic n x0 - 10| ^ 4) ∧
      Filter.Tendsto (fun n ↦ cubicNRIter benchmarkQuartic n x0) Filter.atTop (nhds 10) :=
  tendsto_cubicNRIter_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    cubicNR_bounds_ten benchmarkQuartic_ten hx0

/-- Certified single-step fourth-order error bound of `cubicNRStep benchmarkQuartic` on
`Metric.closedBall 10 (1 / 10)`: `|cubicNRStep benchmarkQuartic x - 10| ≤ (2 / 237) * |x - 10|^4`.
-/
theorem abs_cubicNRStep_benchmarkQuartic_sub_ten_le {x : ℝ}
    (hx : x ∈ Metric.closedBall (10 : ℝ) (1 / 10)) :
    |cubicNRStep benchmarkQuartic x - 10| ≤ (2 / 237 : ℝ) * |x - 10| ^ 4 := by
  simpa using (tendsto_cubicNRIter_benchmarkQuartic_ten hx).1 0

private lemma cubicNRIter_stopping_one_two {xStar x0 C : ℝ}
    (hdist : |x0 - xStar| = 1 / 10) (hC : C ≤ 1 / 80)
    (hstep : ∀ n : ℕ, |cubicNRIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      C * |cubicNRIter benchmarkQuartic n x0 - xStar| ^ 4) :
    ¬ meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n x0) benchmarkTolerance 1 ∧
      meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n x0) benchmarkTolerance 2 := by
  have hb1 : |cubicNRIter benchmarkQuartic 1 x0 - xStar| ≤ 1 / 800000 := by
    have h0 := hstep 0; rw [cubicNRIter_zero, hdist] at h0; linarith
  have hb2 : |cubicNRIter benchmarkQuartic 2 x0 - xStar| ≤ 1 / 800000 :=
    (hstep 1).trans ((mul_le_mul hC (pow_le_pow_left₀ (abs_nonneg _) hb1 4) (by positivity)
      (by norm_num)).trans (by norm_num))
  refine ⟨not_meetsStoppingCriterion_succ_of_lt_abs_sub (xStar := xStar) ?_,
    meetsStoppingCriterion_succ_of_abs_sub_le (xStar := xStar) ?_⟩
  · rw [cubicNRIter_zero, hdist, benchmarkTolerance_eq]; linarith
  · rw [benchmarkTolerance_eq]; linarith

private lemma linearNRIter_stopping_two_three {xStar x0 C : ℝ} (hC : C ≤ 2 / 3)
    (hstep_le : ∀ x ∈ Metric.closedBall xStar (1 / 10),
      |linearNRStep benchmarkQuartic x - xStar| ≤ C * |x - xStar| ^ 2)
    (hx1_low : (4 / 1000 : ℝ) ≤ |linearNRIter benchmarkQuartic 1 x0 - xStar|)
    (hx1_high : |linearNRIter benchmarkQuartic 1 x0 - xStar| ≤ 1 / 200) :
    ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n x0) benchmarkTolerance 2 ∧
      meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n x0) benchmarkTolerance 3 := by
  have hx1_ball : linearNRIter benchmarkQuartic 1 x0 ∈ Metric.closedBall xStar (1 / 10) := by
    rw [Metric.mem_closedBall, Real.dist_eq]; linarith
  have hx2_le : |linearNRIter benchmarkQuartic 2 x0 - xStar| ≤ 1 / 50000 := by
    rw [linearNRIter_succ benchmarkQuartic 1 x0]
    exact (hstep_le _ hx1_ball).trans ((mul_le_mul hC (pow_le_pow_left₀ (abs_nonneg _) hx1_high 2)
      (by positivity) (by norm_num)).trans (by norm_num))
  have hx2_ball : linearNRIter benchmarkQuartic 2 x0 ∈ Metric.closedBall xStar (1 / 10) := by
    rw [Metric.mem_closedBall, Real.dist_eq]; linarith
  have hx3_le : |linearNRIter benchmarkQuartic 3 x0 - xStar| ≤ 1 / 50000 := by
    rw [linearNRIter_succ benchmarkQuartic 2 x0]
    exact (hstep_le _ hx2_ball).trans ((mul_le_mul hC (pow_le_pow_left₀ (abs_nonneg _) hx2_le 2)
      (by positivity) (by norm_num)).trans (by norm_num))
  refine ⟨not_meetsStoppingCriterion_succ_of_lt_abs_sub (xStar := xStar) ?_,
    meetsStoppingCriterion_succ_of_abs_sub_le (xStar := xStar) ?_⟩ <;>
    · rw [benchmarkTolerance_eq]; linarith

private lemma abs_linearNRStep_benchmarkQuartic_sub_one_le {x : ℝ}
    (hx : x ∈ Metric.closedBall (1 : ℝ) (1 / 10)) :
    |linearNRStep benchmarkQuartic x - 1| ≤ (65 / 108 : ℝ) * |x - 1| ^ 2 := by
  obtain ⟨_, hm1, hM2, _, _, _⟩ := cubicNR_bounds_one
  convert abs_linearNRStep_sub_le (fun _ _ ↦ (contDiff_benchmarkQuartic 2).contDiffAt)
    benchmarkQuartic_one (by norm_num : (0 : ℝ) < 162) (hm1 x hx)
    (fun t ht ↦ hM2 t (uIcc_subset_closedBall_self hx (Set.uIoo_subset_uIcc_self ht))) using 2
  norm_num

private lemma abs_linearNRStep_benchmarkQuartic_sub_ten_le {x : ℝ}
    (hx : x ∈ Metric.closedBall (10 : ℝ) (1 / 10)) :
    |linearNRStep benchmarkQuartic x - 10| ≤ (125 / 237 : ℝ) * |x - 10| ^ 2 := by
  obtain ⟨_, hm1, hM2, _, _, _⟩ := cubicNR_bounds_ten
  convert abs_linearNRStep_sub_le (fun _ _ ↦ (contDiff_benchmarkQuartic 2).contDiffAt)
    benchmarkQuartic_ten (by norm_num : (0 : ℝ) < 237) (hm1 x hx)
    (fun t ht ↦ hM2 t (uIcc_subset_closedBall_self hx (Set.uIoo_subset_uIcc_self ht))) using 2
  norm_num

private lemma stopping_separation_benchmarkQuartic_aux {xStar x0 C_cnr C_lnr : ℝ}
    (hdist : |x0 - xStar| = 1 / 10) (hC_cnr : C_cnr ≤ 1 / 80) (hC_lnr : C_lnr ≤ 2 / 3)
    (hcnr_step : ∀ n : ℕ, |cubicNRIter benchmarkQuartic (n + 1) x0 - xStar| ≤
      C_cnr * |cubicNRIter benchmarkQuartic n x0 - xStar| ^ 4)
    (hlnr_step : ∀ x ∈ Metric.closedBall xStar (1 / 10),
      |linearNRStep benchmarkQuartic x - xStar| ≤ C_lnr * |x - xStar| ^ 2)
    (hx1_low : (4 / 1000 : ℝ) ≤ |linearNRIter benchmarkQuartic 1 x0 - xStar|)
    (hx1_high : |linearNRIter benchmarkQuartic 1 x0 - xStar| ≤ 1 / 200)
    (hstep1 : benchmarkTolerance < |linearNRIter benchmarkQuartic 1 x0 - x0|) :
    ¬ meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n x0) benchmarkTolerance 1 ∧
      meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n x0) benchmarkTolerance 2 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n x0) benchmarkTolerance 1 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n x0) benchmarkTolerance 2 ∧
      meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n x0) benchmarkTolerance 3 := by
  have hcnr := cubicNRIter_stopping_one_two hdist hC_cnr hcnr_step
  have hlnr := linearNRIter_stopping_two_three hC_lnr hlnr_step hx1_low hx1_high
  refine ⟨hcnr.1, hcnr.2, ?_, hlnr.1, hlnr.2⟩
  rw [meetsStoppingCriterion_iff, Nat.sub_self, linearNRIter_zero]
  exact fun h ↦ hstep1.not_ge h.2

/-- Exact first L-NR iterate on `benchmarkQuartic` from `x0 = 9 / 10`:
`linearNRIter benchmarkQuartic 1 (9 / 10) = 1979597 / 1989140`. -/
theorem linearNRIter_benchmarkQuartic_one_nine_tenths :
    linearNRIter benchmarkQuartic 1 (9 / 10) = 1979597 / 1989140 := by
  rw [linearNRIter_succ, linearNRIter_zero, linearNRStep_benchmarkQuartic]; norm_num

/-- Stopping-time separation between C-NR and L-NR at `x0 = 9 / 10` near root `1`: C-NR fails at
`n = 1` and meets `benchmarkTolerance` (`10^{-4}`) at `n = 2`, whereas L-NR fails at `n = 1` and
`n = 2` and requires `n = 3`. -/
theorem stopping_separation_benchmarkQuartic_nine_tenths :
    ¬ meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (9 / 10))
        benchmarkTolerance 1 ∧
      meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (9 / 10))
        benchmarkTolerance 2 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (9 / 10))
          benchmarkTolerance 1 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (9 / 10))
          benchmarkTolerance 2 ∧
      meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (9 / 10))
        benchmarkTolerance 3 :=
  stopping_separation_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num)
    (tendsto_cubicNRIter_benchmarkQuartic_one
      (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num)).1
    (fun _ ↦ abs_linearNRStep_benchmarkQuartic_sub_one_le)
    (by rw [linearNRIter_benchmarkQuartic_one_nine_tenths]; norm_num)
    (by rw [linearNRIter_benchmarkQuartic_one_nine_tenths]; norm_num)
    (by rw [linearNRIter_benchmarkQuartic_one_nine_tenths, benchmarkTolerance_eq]; norm_num)

/-- Stopping-time separation between C-NR and L-NR at the interior point `x0 = 99 / 10 ∈ [0, 10]`
near root `10`: C-NR fails at `n = 1` and meets `benchmarkTolerance` (`10^{-4}`) at `n = 2`,
whereas L-NR fails at `n = 1` and `n = 2` and requires `n = 3`. -/
theorem stopping_separation_benchmarkQuartic_nine_point_nine :
    (99 / 10 : ℝ) ∈ Set.Icc 0 10 ∧
      ¬ meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (99 / 10))
          benchmarkTolerance 1 ∧
      meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (99 / 10))
        benchmarkTolerance 2 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (99 / 10))
          benchmarkTolerance 1 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (99 / 10))
          benchmarkTolerance 2 ∧
      meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (99 / 10))
        benchmarkTolerance 3 := by
  have hx1 : linearNRIter benchmarkQuartic 1 (99 / 10) = 23788123 / 2377660 := by
    rw [linearNRIter_succ, linearNRIter_zero, linearNRStep_benchmarkQuartic]; norm_num
  exact ⟨by constructor <;> norm_num, stopping_separation_benchmarkQuartic_aux (by norm_num)
    (by norm_num) (by norm_num) (tendsto_cubicNRIter_benchmarkQuartic_ten
      (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num)).1
    (fun _ ↦ abs_linearNRStep_benchmarkQuartic_sub_ten_le)
    (by rw [hx1]; norm_num) (by rw [hx1]; norm_num)
    (by rw [hx1, benchmarkTolerance_eq]; norm_num)⟩

/-- Exact first L-NR iterate on `benchmarkQuartic` from `x0 = 101 / 10`:
`linearNRIter benchmarkQuartic 1 (101 / 10) = 28549683 / 2853740`. -/
theorem linearNRIter_benchmarkQuartic_one_ten_point_one :
    linearNRIter benchmarkQuartic 1 (101 / 10) = 28549683 / 2853740 := by
  rw [linearNRIter_succ, linearNRIter_zero, linearNRStep_benchmarkQuartic]; norm_num

/-- Stopping-time separation between C-NR and L-NR at `x0 = 101 / 10` near root `10`: C-NR fails
at `n = 1` and meets `benchmarkTolerance` (`10^{-4}`) at `n = 2`, whereas L-NR fails at `n = 1`
and `n = 2` and requires `n = 3`. -/
theorem stopping_separation_benchmarkQuartic_ten_point_one :
    ¬ meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (101 / 10))
        benchmarkTolerance 1 ∧
      meetsStoppingCriterion (fun n ↦ cubicNRIter benchmarkQuartic n (101 / 10))
        benchmarkTolerance 2 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (101 / 10))
          benchmarkTolerance 1 ∧
      ¬ meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (101 / 10))
          benchmarkTolerance 2 ∧
      meetsStoppingCriterion (fun n ↦ linearNRIter benchmarkQuartic n (101 / 10))
        benchmarkTolerance 3 :=
  stopping_separation_benchmarkQuartic_aux (by norm_num) (by norm_num) (by norm_num)
    (tendsto_cubicNRIter_benchmarkQuartic_ten
      (by rw [Metric.mem_closedBall, Real.dist_eq]; norm_num)).1
    (fun _ ↦ abs_linearNRStep_benchmarkQuartic_sub_ten_le)
    (by rw [linearNRIter_benchmarkQuartic_one_ten_point_one]; norm_num)
    (by rw [linearNRIter_benchmarkQuartic_one_ten_point_one]; norm_num)
    (by rw [linearNRIter_benchmarkQuartic_one_ten_point_one, benchmarkTolerance_eq]; norm_num)

/-! ### 5. Global C-NR Basin Above `21 / 4` and Interior Basin-Switching Comparisons -/

/-- At the interior point `x0 = 3`, a single Linear Newton-Raphson step jumps across all three
critical points directly onto the distant root `10`. -/
theorem linearNRStep_benchmarkQuartic_three : linearNRStep benchmarkQuartic 3 = 10 := by
  rw [linearNRStep_benchmarkQuartic]; norm_num

/-- Interior basin-switching witness for L-NR at `x0 = 3 ∈ [0, 10]`: although `3` is strictly
closer to root `1` than to root `10` (`|3 - 1| = 2 < 7 = |3 - 10|`), `linearNRIter` lands at `10`
in one step and remains stationary at `10` for all `n ≥ 1`. -/
theorem linearNRIter_benchmarkQuartic_three_succ :
    (3 : ℝ) ∈ Set.Icc 0 10 ∧ |(3 : ℝ) - 1| < |(3 : ℝ) - 10| ∧
      ∀ n : ℕ, linearNRIter benchmarkQuartic (n + 1) 3 = 10 := by
  refine ⟨by constructor <;> norm_num, by norm_num, fun n ↦ ?_⟩
  induction n with
  | zero => rw [linearNRIter_succ, linearNRIter_zero, linearNRStep_benchmarkQuartic_three]
  | succ n ih => rw [linearNRIter_succ, ih, linearNRStep_benchmarkQuartic]; norm_num

/-- Exact fourth-order Taylor remainder identity for the Cubic Derivator of `benchmarkQuartic`:
since `benchmarkQuartic` is monic of degree `4`, `cubicDerivator benchmarkQuartic x t =
benchmarkQuartic t - (t - x)^4` for all `x, t : ℝ`. -/
theorem cubicDerivator_benchmarkQuartic_eq (x t : ℝ) :
    cubicDerivator benchmarkQuartic x t = benchmarkQuartic t - (t - x) ^ 4 := by
  rw [cubicDerivator_eq (contDiff_benchmarkQuartic 3).contDiffAt t, benchmarkQuartic_def x,
    benchmarkQuartic_def t, deriv_benchmarkQuartic, iteratedDeriv_two_benchmarkQuartic,
    iteratedDeriv_three_benchmarkQuartic]; ring

private lemma cubicDerivA3_benchmarkQuartic (x : ℝ) :
    cubicDerivA3 benchmarkQuartic x = 4 * x - 21 := by
  rw [cubicDerivA3_eq (contDiff_benchmarkQuartic 3).contDiffAt,
    iteratedDeriv_three_benchmarkQuartic]; ring

private lemma cubicDerivator_benchmarkQuartic_neg_of_le_ten {x t : ℝ} (hx : 21 / 4 < x)
    (ht : t ≤ 10) (hne : x ≠ 10 ∨ t ≠ 10) : cubicDerivator benchmarkQuartic x t < 0 := by
  rw [cubicDerivator_benchmarkQuartic_eq, sub_lt_zero]
  rcases lt_or_ge t 1 with ht1 | ht1
  · set u := 1 - t; set d := x - 21 / 4
    have hu : 0 < u := by dsimp only [u]; linarith
    have hd : 0 < d := by dsimp only [d]; linarith
    have hid : (t - x) ^ 4 - benchmarkQuartic t = 4 * d * u ^ 3 + (131 / 8 + 51 * d + 6 * d ^ 2)
      * u ^ 2 + (2033 / 16 + 867 / 4 * d + 51 * d ^ 2 + 4 * d ^ 3) * u + (17 / 4 + d) ^ 4 := by
      rw [benchmarkQuartic_def]; dsimp only [u, d]; ring
    linarith [show 0 < (t - x) ^ 4 - benchmarkQuartic t by rw [hid]; positivity]
  · rw [benchmarkQuartic_eq_mul]; have hq_pos : 0 < (t - 5) ^ 2 + 4 := by positivity
    rcases eq_or_lt_of_le ht1 with rfl | ht1_lt
    · have hpos4 : 0 < (1 - x) ^ 4 := by
        simpa [← pow_mul] using sq_pos_of_ne_zero (pow_ne_zero 2 (by linarith : (1 : ℝ) - x ≠ 0))
      linarith [show (1 - 1 : ℝ) * (1 - 10) * ((1 - 5) ^ 2 + 4) = 0 by ring]
    · rcases eq_or_lt_of_le ht with rfl | ht10_lt
      · have hx10 : (10 : ℝ) - x ≠ 0 :=
          hne.elim (fun h ↦ sub_ne_zero.mpr h.symm) (fun h ↦ absurd rfl h)
        have hpos4 : 0 < (10 - x) ^ 4 := by
          simpa [← pow_mul] using sq_pos_of_ne_zero (pow_ne_zero 2 hx10)
        linarith [show (10 - 1 : ℝ) * (10 - 10) * ((10 - 5) ^ 2 + 4) = 0 by ring]
      · linarith [mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by linarith : 0 < t - 1)
          (by linarith : t - 10 < 0)) hq_pos, show 0 ≤ (t - x) ^ 4 by positivity]

private lemma cubicNRStep_benchmarkQuartic_mem_Ioo_of_gt_ten {x : ℝ} (hx : 10 < x) :
    cubicNRStep benchmarkQuartic x ∈ Set.Ioo 10 ((x + 10) / 2) := by
  have ha3 : cubicDerivA3 benchmarkQuartic x ≠ 0 := by rw [cubicDerivA3_benchmarkQuartic]; linarith
  have hroot := cubicDerivator_cubicNRStep ha3
  refine ⟨lt_of_not_ge fun hle ↦ (cubicDerivator_benchmarkQuartic_neg_of_le_ten (by linarith) hle
    (Or.inl hx.ne')).ne hroot, lt_of_not_ge fun hge ↦ ?_⟩
  set d := (x - 10) / 2; set w := cubicNRStep benchmarkQuartic x - (x + 10) / 2
  have hd : 0 < d := by dsimp only [d]; linarith
  have hw : 0 ≤ w := by dsimp only [w]; linarith
  have hid : cubicDerivator benchmarkQuartic x (cubicNRStep benchmarkQuartic x) =
      8 * d ^ 3 * w + 8 * d * w ^ 3 + 19 * (d + w) ^ 3 + 119 * (d + w) ^ 2 + 261 * (d + w) := by
    rw [cubicDerivator_benchmarkQuartic_eq, benchmarkQuartic_eq_mul]; dsimp only [d, w]; ring
  exact (show 0 < cubicDerivator benchmarkQuartic x (cubicNRStep benchmarkQuartic x) by
    rw [hid]; positivity).ne' hroot

/-- Global right-half-line attraction of C-NR to root `10`: for every initial estimate
`x0 > 21 / 4`, `cubicNRIter benchmarkQuartic n x0` converges to `10` as `n → ∞`. -/
theorem tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt {x0 : ℝ} (hx0 : 21 / 4 < x0) :
    Filter.Tendsto (fun n ↦ cubicNRIter benchmarkQuartic n x0) Filter.atTop (nhds 10) := by
  have h10_fix : cubicNRStep benchmarkQuartic 10 = 10 :=
    cubicNRStep_eq_self_of_eq_zero (contDiff_benchmarkQuartic 3).contDiffAt benchmarkQuartic_ten
  have hx1_ge : 10 ≤ cubicNRStep benchmarkQuartic x0 := by
    rcases eq_or_ne x0 10 with rfl | hne
    · rw [h10_fix]
    · have ha3 : cubicDerivA3 benchmarkQuartic x0 ≠ 0 := by
        rw [cubicDerivA3_benchmarkQuartic]; linarith
      exact le_of_not_gt fun hlt ↦ (cubicDerivator_benchmarkQuartic_neg_of_le_ten hx0 hlt.le
        (Or.inl hne)).ne (cubicDerivator_cubicNRStep ha3)
  have hstep_ten : ∀ x : ℝ, 10 ≤ x → 10 ≤ cubicNRStep benchmarkQuartic x ∧
      cubicNRStep benchmarkQuartic x - 10 ≤ (1 / 2) * (x - 10) := fun x hx ↦ by
    rcases eq_or_lt_of_le hx with rfl | hgt
    · rw [h10_fix]; exact ⟨le_rfl, by norm_num⟩
    · obtain ⟨h1, h2⟩ := cubicNRStep_benchmarkQuartic_mem_Ioo_of_gt_ten hgt
      exact ⟨h1.le, by linarith⟩
  have hiter : ∀ k : ℕ, 10 ≤ cubicNRIter benchmarkQuartic (k + 1) x0 ∧
      cubicNRIter benchmarkQuartic (k + 1) x0 - 10 ≤
        (1 / 2 : ℝ) ^ k * (cubicNRStep benchmarkQuartic x0 - 10) := fun k ↦ by
    induction k with
    | zero => rw [cubicNRIter_succ, cubicNRIter_zero]; exact ⟨hx1_ge, by simp⟩
    | succ k ih =>
      rw [cubicNRIter_succ]; obtain ⟨hge, hle⟩ := hstep_ten _ ih.1
      refine ⟨hge, hle.trans ?_⟩; rw [pow_succ']
      linarith [mul_le_mul_of_nonneg_left ih.2 (by norm_num : (0 : ℝ) ≤ 1 / 2)]
  set M := max |x0 - 10| (2 * (cubicNRStep benchmarkQuartic x0 - 10))
  have hbound : ∀ n : ℕ, |cubicNRIter benchmarkQuartic n x0 - 10| ≤ (1 / 2 : ℝ) ^ n * M := by
    rintro (_ | k)
    · rw [cubicNRIter_zero, pow_zero, one_mul]; exact le_max_left _ _
    · obtain ⟨hge, hle⟩ := hiter k; rw [abs_of_nonneg (sub_nonneg.mpr hge)]
      have h1 : cubicNRIter benchmarkQuartic (k + 1) x0 - 10 ≤
          (1 / 2 : ℝ) ^ (k + 1) * (2 * (cubicNRStep benchmarkQuartic x0 - 10)) := by
        rw [pow_succ']; linarith
      exact h1.trans (mul_le_mul_of_nonneg_left (le_max_right _ _) (by positivity))
  have hpow : Filter.Tendsto (fun n : ℕ ↦ (1 / 2 : ℝ) ^ n * M) Filter.atTop (nhds 0) := by
    simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 1 / 2)
      (by norm_num : (1 / 2 : ℝ) < 1)).mul_const M
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa [Real.norm_eq_abs] using squeeze_zero (fun _ ↦ abs_nonneg _) hbound hpow

/-- Closest-root counterexample for C-NR on `benchmarkQuartic` at the grid point
`x0 = 27 / 5 = 5.4 ∈ [0, 10]`: `27 / 5` is strictly closer to root `1` than to root `10`
(`|27 / 5 - 1| = 22 / 5 < 23 / 5 = |27 / 5 - 10|`), `{1, 10}` are the only real roots of
`benchmarkQuartic`, yet `cubicNRIter benchmarkQuartic n (27 / 5)` converges to `10`. -/
theorem cubicNRIter_benchmarkQuartic_closest_root_counterexample :
    |(27 / 5 : ℝ) - 1| < |(27 / 5 : ℝ) - 10| ∧
      (∀ r : ℝ, benchmarkQuartic r = 0 → r = 1 ∨ r = 10) ∧
      Filter.Tendsto (fun n ↦ cubicNRIter benchmarkQuartic n (27 / 5)) Filter.atTop (nhds 10) :=
  ⟨by norm_num, fun r hr ↦ (benchmarkQuartic_eq_zero_iff r).mp hr,
    tendsto_cubicNRIter_benchmarkQuartic_ten_of_gt (by norm_num)⟩

end Papers.arxiv_2601_06146
