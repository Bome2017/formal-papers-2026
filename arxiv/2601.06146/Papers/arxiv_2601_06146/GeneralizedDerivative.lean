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

public import Mathlib.Algebra.Polynomial.Eval.Defs
public import Mathlib.Analysis.Calculus.Taylor
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Convex.SpecificFunctions.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Order.Field

/-!
# Generalized Derivatives and Polynomial Derivator Operators

This module formalizes Section 2 ("Generalized Derivative") of Flávio Barbosa and Fernando
Nogueira, *New Ideas to the Design of Algorithms Based on Derivatives* (`arXiv:2601.06146v1`), in
standard Lean axioms.

Given a real-valued function `y : ℝ → ℝ` and a base point `x : ℝ`, the Generalized Derivative
framework fits a polynomial interpolant through uniformly spaced forward sample points
`(x + k * delta, y (x + k * delta))` (`k = 0, ..., m`) for `delta ≠ 0` and takes the punctured
limit `delta → 0` of each polynomial coefficient. Evaluating the limiting polynomial ("Derivator
Function") at `t : ℝ` produces the osculating Taylor approximation of order `m = 1, 2, 3` in the
monomial basis `1, t, t^2, t^3`.

## Main declarations

* **Linear Generalized Derivative**:
  `isLinearInterpSystem`, `linearApproxA0`, `linearApproxA1`,
  `isLinearInterpSystem_iff_of_ne_zero`, `linearDerivA0`, `linearDerivA1`, `linearDerivator`,
  `linearDerivatorPoly`, `linearDerivA1_eq_deriv`, `linearDerivA0_eq`, `linearDerivator_eq`,
  `linearDerivator_eq_taylorWithinEval`, `linearDerivator_self`, `deriv_linearDerivator_self`,
  `linearDerivator_affine`.
* **Quadratic Generalized Derivative**:
  `isQuadInterpSystem`, `quadWeightK0`, `quadWeightK1`, `quadWeightK2`, `quadApproxA2`,
  `quadApproxA1`, `quadApproxA0`, `isQuadInterpSystem_iff_of_ne_zero`, `printedQuadApproxA1`,
  `printedQuadApproxA0`, `quadDerivA2`, `quadDerivA1`, `quadDerivA0`, `quadDerivator`,
  `quadDerivatorPoly`, `quadDerivA2_eq`, `quadDerivA1_eq`, `quadDerivA0_eq`, `quadDerivator_eq`,
  `quadDerivator_eq_taylorWithinEval`, `quadDerivator_self`, `deriv_quadDerivator_self`,
  `iteratedDeriv_two_quadDerivator_self`, `quadDerivator_sub_linearDerivator`,
  `quadDerivator_quadratic`.
* **Cubic Generalized Derivative**:
  `isCubicInterpSystem`, `cubicApproxA3`, `cubicApproxA2`, `cubicApproxA1`, `cubicApproxA0`,
  `isCubicInterpSystem_iff_of_ne_zero`, `cubicDerivA3`, `cubicDerivA2`, `cubicDerivA1`,
  `cubicDerivA0`, `cubicDerivator`, `cubicDerivatorPoly`, `cubicDerivA3_eq`, `cubicDerivA2_eq`,
  `cubicDerivA1_eq`, `cubicDerivA0_eq`, `cubicDerivator_eq`,
  `cubicDerivator_eq_taylorWithinEval`, `cubicDerivator_self`, `deriv_cubicDerivator_self`,
  `iteratedDeriv_two_cubicDerivator_self`, `iteratedDeriv_three_cubicDerivator_self`,
  `cubicDerivator_cubic`.

## Source correspondence

All declarations correspond to `barbosa_et_al.tex`
(`arXiv:2601.06146v1`), Section 2 (lines 65–219) and Figure 1 (`figuras/int_geom.eps.png`):

* `\label{sistema_linear1}` (`S_1`): `isLinearInterpSystem`, `isLinearInterpSystem_iff_of_ne_zero`.
* `\label{a_0}`, `\label{a_1}`: `linearApproxA0`, `linearApproxA1`.
* `\label{a0a}`, `\label{a1a}` and linear Derivator `a_1 x + a_0`: `linearDerivA0`,
  `linearDerivA1`, `linearDerivator`, `linearDerivatorPoly`, `linearDerivA1_eq_deriv`,
  `linearDerivA0_eq`, `linearDerivator_eq`, `linearDerivator_eq_taylorWithinEval`.
* `\label{sistema_par}` (`S_2`): `isQuadInterpSystem`, `isQuadInterpSystem_iff_of_ne_zero`.
* `\label{a2q}`, `\label{a0q}` and quadratic Derivator `a_2 x^2 + a_1 x + a_0`:
  `quadWeightK0`, `quadWeightK1`, `quadWeightK2`, `quadApproxA2`, `quadApproxA1`, `quadApproxA0`,
  `printedQuadApproxA1`, `printedQuadApproxA0`, `quadDerivA2`, `quadDerivA1`, `quadDerivA0`,
  `quadDerivator`, `quadDerivatorPoly`, `quadDerivA2_eq`, `quadDerivA1_eq`, `quadDerivA0_eq`,
  `quadDerivator_eq`, `quadDerivator_eq_taylorWithinEval`.
* `\label{geometrica}` (Figure 1, first- and second-order osculation at `(x_0, y_0)`):
  `linearDerivator_self`, `deriv_linearDerivator_self`, `quadDerivator_self`,
  `deriv_quadDerivator_self`, `iteratedDeriv_two_quadDerivator_self`,
  `quadDerivator_sub_linearDerivator`.
* `\label{dersin}`, `\label{sistema_C}` (`S_3`): `isCubicInterpSystem`,
  `isCubicInterpSystem_iff_of_ne_zero`, `cubicDerivator`, `cubicDerivatorPoly`.
* `\label{a3c}` through `\label{a0c}` (including the intermediate `a_2(x)` and `a_1(x)` limit
  displays): `cubicApproxA3`, `cubicApproxA2`, `cubicApproxA1`, `cubicApproxA0`, `cubicDerivA3`,
  `cubicDerivA2`, `cubicDerivA1`, `cubicDerivA0`, `cubicDerivA3_eq`, `cubicDerivA2_eq`,
  `cubicDerivA1_eq`, `cubicDerivA0_eq`, `cubicDerivator_eq`, `cubicDerivator_eq_taylorWithinEval`.

## Formalization Notes

In Section 2 of `arXiv:2601.06146v1`, the displayed difference quotients `\label{a1q}` and
`\label{a0q}` for the quadratic interpolation system `\label{sistema_par}` (`S_2`) exhibit two
algebraic discrepancies relative to the exact solution of `S_2`:

1. **Sign in `\label{a1q}`**: solving `S_2` for `a_1` yields
   `-(1 / 2) * ((k_0 y(x) - k_1 y(x + \Delta) + k_2 y(x + 2\Delta)) / \Delta^2)` (`quadApproxA1`),
   whereas `\label{a1q}` omits the leading minus sign (`printedQuadApproxA1`). For the smooth
   linear function `y(t) = t` (`id`), `S_2` holds with `(a_2, a_1, a_0) = (0, 1, 0)`, yet
   `printedQuadApproxA1 id x delta = -1` for all `delta ≠ 0`, so its punctured limit as
   `delta → 0` is `-1 ≠ 1` (`limUnder_printedQuadApproxA1_id_ne_one`).
2. **Numerator in `\label{a0q}`**: solving `S_2` for `a_0` yields the Lagrange constant term
   `((x + \Delta)(x + 2\Delta) y(x) - 2 x (x + 2\Delta) y(x + \Delta)`
   `+ x (x + \Delta) y(x + 2\Delta)) / (2 \Delta^2)` (`quadApproxA0`), whereas `\label{a0q}` prints
   `(1 / 2) * ((k_0 y(x) + k_1 y(x + \Delta) + k_2 y(x + 2\Delta)) / \Delta^2)`
   (`printedQuadApproxA0`), whose numerator has degree `1` rather than `2` in `(x, \Delta)`. For
   the constant polynomial `y(t) = 1`, `S_2` holds with `(a_2, a_1, a_0) = (0, 0, 1)`, yet
   `printedQuadApproxA0 (fun _ ↦ 1) 1 delta = (4 + 4 * delta) / delta ^ 2` diverges in absolute
   value to `+∞` as `delta → 0` (`tendsto_abs_printedQuadApproxA0_const_one_atTop`), and at `x = 0`
   equals `4 / delta` for `delta ≠ 0`, admitting no finite punctured limit at `0`
   (`not_exists_tendsto_printedQuadApproxA0_const_one_zero`).

By contrast, all four printed formulas for the cubic system `S_3` (`\label{a3c}`–`\label{a0c}`)
are algebraically exact (`isCubicInterpSystem_iff_of_ne_zero`).
-/

public section

namespace Papers.arxiv_2601_06146

/-! ### Private Taylor and Derivative Helpers -/

private lemma taylorWithinEval_one_univ (y : ℝ → ℝ) (x z : ℝ) :
    taylorWithinEval y 1 Set.univ x z = y x + deriv y x * (z - x) := by
  rw [taylorWithinEval_succ, taylor_within_zero_eval]
  simp only [Nat.cast_zero, zero_add, Nat.factorial_zero, Nat.cast_one, mul_one, inv_one, pow_one,
    one_mul, iteratedDerivWithin_univ, iteratedDeriv_one, smul_eq_mul]
  ring

private lemma taylorWithinEval_two_univ (y : ℝ → ℝ) (x z : ℝ) :
    taylorWithinEval y 2 Set.univ x z =
      y x + deriv y x * (z - x) + iteratedDeriv 2 y x / 2 * (z - x) ^ 2 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, taylorWithinEval_succ, taylorWithinEval_one_univ]
  simp only [Nat.cast_one, Nat.factorial_one, mul_one, iteratedDerivWithin_univ, smul_eq_mul]
  ring

private lemma taylorWithinEval_three_univ (y : ℝ → ℝ) (x z : ℝ) :
    taylorWithinEval y 3 Set.univ x z =
      y x + deriv y x * (z - x) + iteratedDeriv 2 y x / 2 * (z - x) ^ 2 +
        iteratedDeriv 3 y x / 6 * (z - x) ^ 3 := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, taylorWithinEval_succ, taylorWithinEval_two_univ]
  simp only [Nat.cast_ofNat, Nat.factorial_two, iteratedDerivWithin_univ, smul_eq_mul]
  ring

private lemma tendsto_taylor_rem_scaled {y : ℝ → ℝ} {x : ℝ} {n : ℕ}
    (hy : ContDiffAt ℝ (n : ℕ) y x) (c : ℝ) :
    Filter.Tendsto
      (fun h ↦ (y (x + c * h) - taylorWithinEval y n Set.univ x (x + c * h)) / h ^ n)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 0) := by
  by_cases hc : c = 0
  · subst hc
    have hzero :
        (fun h : ℝ ↦ (y (x + 0 * h) - taylorWithinEval y n Set.univ x (x + 0 * h)) / h ^ n) =
          fun _ ↦ 0 := by
      ext h
      simp
    rw [hzero]
    exact tendsto_const_nhds
  · obtain ⟨u, hu_nhds, hy_u⟩ := hy.contDiffOn (m := (n : ℕ)) le_rfl (by simp)
    obtain ⟨r, hr_pos, hr_sub⟩ := Metric.mem_nhds_iff.mp hu_nhds
    let s : Set ℝ := Metric.ball x r
    have hs_open : IsOpen s := Metric.isOpen_ball
    have hs_conv : Convex ℝ s := convex_ball x r
    have hx_s : x ∈ s := Metric.mem_ball_self hr_pos
    have hy_s : ContDiffOn ℝ n y s := hy_u.mono hr_sub
    have hs_nhds : s ∈ nhds x := Metric.ball_mem_nhds x hr_pos
    have htaylor_eq : ∀ z : ℝ, taylorWithinEval y n s x z = taylorWithinEval y n Set.univ x z := by
      intro z
      simp_rw [taylor_within_apply, iteratedDerivWithin_univ]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      rw [iteratedDerivWithin_of_isOpen hs_open hx_s]
    have htend :
        Filter.Tendsto (fun z ↦ (y z - taylorWithinEval y n Set.univ x z) / (z - x) ^ n)
          (nhds x) (nhds 0) := by
      have h1 := Real.taylor_tendsto hs_conv hx_s hy_s
      rw [nhdsWithin_eq_nhds.mpr hs_nhds] at h1
      refine h1.congr fun z ↦ ?_
      rw [htaylor_eq z]
    have hshift :
        Filter.Tendsto (fun h : ℝ ↦ x + c * h) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds x) := by
      have hcont : Continuous (fun h : ℝ ↦ x + c * h) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hcomp := (htend.comp hshift).const_mul (c ^ n)
    rw [mul_zero] at hcomp
    refine hcomp.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
    dsimp only [Function.comp_def]
    have hsub : x + c * h - x = c * h := by ring
    rw [hsub, mul_pow]
    have hcn : c ^ n ≠ 0 := pow_ne_zero n hc
    have hhn : h ^ n ≠ 0 := pow_ne_zero n hh
    field_simp

private lemma not_exists_tendsto_nhds_of_tendsto_abs_atTop {f : ℝ → ℝ}
    (h : Filter.Tendsto (fun d ↦ |f d|) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) Filter.atTop) :
    ¬ ∃ L : ℝ, Filter.Tendsto f (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds L) := by
  rintro ⟨L, hL⟩
  have habs : Filter.Tendsto (fun d ↦ |f d|) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds |L|) := hL.abs
  have h1 : ∀ᶠ d in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, |L| + 1 ≤ |f d| :=
    h.eventually (Filter.eventually_ge_atTop (|L| + 1))
  have h2 : ∀ᶠ d in nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ, |f d| < |L| + 1 :=
    habs.eventually (gt_mem_nhds (lt_add_one |L|))
  obtain ⟨d, hd1, hd2⟩ := (h1.and h2).exists
  exact (not_lt_of_ge hd1) hd2

private lemma limUnder_nhdsNE_zero_eq_of_ne_zero {f : ℝ → ℝ} {c : ℝ}
    (hf : ∀ {delta : ℝ}, delta ≠ 0 → f delta = c) :
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder f = c := by
  have h : Filter.Tendsto f (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds c) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with delta hdelta
    exact (hf hdelta).symm
  exact h.limUnder_eq

private lemma deriv_affine_aux (a1 a0 t : ℝ) :
    deriv (fun u : ℝ ↦ a1 * u + a0) t = a1 := by
  have h : HasDerivAt (fun u : ℝ ↦ a1 * u + a0) (a1 * 1 + 0) t :=
    ((hasDerivAt_id t).const_mul a1).add (hasDerivAt_const t a0)
  rw [h.deriv]
  ring

private lemma deriv_quad_aux (a2 a1 a0 t : ℝ) :
    deriv (fun u : ℝ ↦ a2 * u ^ 2 + a1 * u + a0) t = 2 * a2 * t + a1 := by
  have h2 : HasDerivAt (fun u : ℝ ↦ a2 * u ^ 2) (a2 * (2 * t ^ (2 - 1))) t :=
    ((hasDerivAt_pow 2 t).const_mul a2)
  have h1 : HasDerivAt (fun u : ℝ ↦ a1 * u) (a1 * 1) t := (hasDerivAt_id t).const_mul a1
  have h0 : HasDerivAt (fun _ : ℝ ↦ a0) 0 t := hasDerivAt_const t a0
  have h := (h2.add h1).add h0
  convert h.deriv using 1
  ring

private lemma deriv_cubic_aux (a3 a2 a1 a0 t : ℝ) :
    deriv (fun u : ℝ ↦ a3 * u ^ 3 + a2 * u ^ 2 + a1 * u + a0) t =
      3 * a3 * t ^ 2 + 2 * a2 * t + a1 := by
  have h3 : HasDerivAt (fun u : ℝ ↦ a3 * u ^ 3) (a3 * (3 * t ^ (3 - 1))) t :=
    (hasDerivAt_pow 3 t).const_mul a3
  have h2 : HasDerivAt (fun u : ℝ ↦ a2 * u ^ 2) (a2 * (2 * t ^ (2 - 1))) t :=
    (hasDerivAt_pow 2 t).const_mul a2
  have h1 : HasDerivAt (fun u : ℝ ↦ a1 * u) (a1 * 1) t := (hasDerivAt_id t).const_mul a1
  have h0 : HasDerivAt (fun _ : ℝ ↦ a0) 0 t := hasDerivAt_const t a0
  have h := ((h3.add h2).add h1).add h0
  convert h.deriv using 1
  ring

/-! ### 1. Linear Generalized Derivative -/

/-- Two-point affine interpolation condition at `x` and `x + delta` for `y : ℝ → ℝ` with slope
`a1` and intercept `a0`. -/
def isLinearInterpSystem (y : ℝ → ℝ) (x delta a1 a0 : ℝ) : Prop :=
  y x = a1 * x + a0 ∧ y (x + delta) = a1 * (x + delta) + a0

/-- Definitional unfolding of `isLinearInterpSystem`. -/
theorem isLinearInterpSystem_def (y : ℝ → ℝ) (x delta a1 a0 : ℝ) :
    isLinearInterpSystem y x delta a1 a0 =
      (y x = a1 * x + a0 ∧ y (x + delta) = a1 * (x + delta) + a0) := by
  rfl

@[simp, grind =]
theorem isLinearInterpSystem_iff {y : ℝ → ℝ} {x delta a1 a0 : ℝ} :
    isLinearInterpSystem y x delta a1 a0 ↔
      y x = a1 * x + a0 ∧ y (x + delta) = a1 * (x + delta) + a0 := by
  rfl

/-- Finite-difference intercept ratio solving the two-point linear interpolation system at step
`delta`. -/
noncomputable def linearApproxA0 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (y x * (x + delta) - y (x + delta) * x) / delta

/-- Definitional unfolding of `linearApproxA0`. -/
theorem linearApproxA0_def (y : ℝ → ℝ) (x delta : ℝ) :
    linearApproxA0 y x delta = (y x * (x + delta) - y (x + delta) * x) / delta := by
  rfl

/-- Forward finite-difference slope solving the two-point linear interpolation system at step
`delta`. -/
noncomputable def linearApproxA1 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (y (x + delta) - y x) / delta

/-- Definitional unfolding of `linearApproxA1`. -/
theorem linearApproxA1_def (y : ℝ → ℝ) (x delta : ℝ) :
    linearApproxA1 y x delta = (y (x + delta) - y x) / delta := by
  rfl

/-- For any nonzero step `delta`, the finite-difference intercept `linearApproxA0` equals
`y x - x * linearApproxA1 y x delta`. -/
theorem linearApproxA0_eq_sub_mul_linearApproxA1 {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    linearApproxA0 y x delta = y x - x * linearApproxA1 y x delta := by
  rw [linearApproxA0_def, linearApproxA1_def]
  field_simp
  ring

/-- For `delta ≠ 0`, a pair `(a1, a0)` satisfies the two-point linear interpolation system if and
only if `a0 = linearApproxA0 y x delta` and `a1 = linearApproxA1 y x delta`. -/
theorem isLinearInterpSystem_iff_of_ne_zero {y : ℝ → ℝ} {x delta a1 a0 : ℝ} (hdelta : delta ≠ 0) :
    isLinearInterpSystem y x delta a1 a0 ↔
      a0 = linearApproxA0 y x delta ∧ a1 = linearApproxA1 y x delta := by
  rw [isLinearInterpSystem_iff, linearApproxA0_def, linearApproxA1_def]
  constructor
  · rintro ⟨h0, h1⟩
    rw [h0, h1]
    constructor <;> · field_simp; ring
  · rintro ⟨rfl, rfl⟩
    constructor <;> · field_simp; ring

/-- Constant coefficient `a_0(x)` of the Linear Generalized Derivative, defined as the punctured
limit of `linearApproxA0 y x delta` as `delta → 0`. -/
noncomputable def linearDerivA0 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (linearApproxA0 y x)

/-- Definitional unfolding of `linearDerivA0`. -/
theorem linearDerivA0_def (y : ℝ → ℝ) (x : ℝ) :
    linearDerivA0 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (linearApproxA0 y x) := by
  rfl

/-- Angular coefficient `a_1(x)` of the Linear Generalized Derivative, defined as the punctured
limit of `linearApproxA1 y x delta` as `delta → 0`. -/
noncomputable def linearDerivA1 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (linearApproxA1 y x)

/-- Definitional unfolding of `linearDerivA1`. -/
theorem linearDerivA1_def (y : ℝ → ℝ) (x : ℝ) :
    linearDerivA1 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (linearApproxA1 y x) := by
  rfl

/-- Linear Derivator function `t ↦ a_1(x) * t + a_0(x)` associated with `y` at base point `x`. -/
noncomputable def linearDerivator (y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  linearDerivA1 y x * t + linearDerivA0 y x

/-- Definitional unfolding of `linearDerivator`. -/
theorem linearDerivator_def (y : ℝ → ℝ) (x t : ℝ) :
    linearDerivator y x t = linearDerivA1 y x * t + linearDerivA0 y x := by
  rfl

/-- Linear Derivator polynomial `a_1(x) X + a_0(x)` over `ℝ` associated with `y` at `x`. -/
noncomputable def linearDerivatorPoly (y : ℝ → ℝ) (x : ℝ) : Polynomial ℝ :=
  Polynomial.C (linearDerivA1 y x) * Polynomial.X + Polynomial.C (linearDerivA0 y x)

/-- Definitional unfolding of `linearDerivatorPoly`. -/
theorem linearDerivatorPoly_def (y : ℝ → ℝ) (x : ℝ) :
    linearDerivatorPoly y x =
      Polynomial.C (linearDerivA1 y x) * Polynomial.X + Polynomial.C (linearDerivA0 y x) := by
  rfl

@[simp, grind =]
theorem eval_linearDerivatorPoly (y : ℝ → ℝ) (x t : ℝ) :
    (linearDerivatorPoly y x).eval t = linearDerivator y x t := by
  simp [linearDerivatorPoly_def, linearDerivator_def]

/-- If `y` has derivative `y'` at `x`, then `linearApproxA1 y x` tends to `y'` along the punctured
neighborhood of `0`. -/
theorem tendsto_linearApproxA1_of_hasDerivAt {y : ℝ → ℝ} {x y' : ℝ} (hy : HasDerivAt y y' x) :
    Filter.Tendsto (linearApproxA1 y x) (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds y') := by
  refine hy.tendsto_slope_zero.congr fun delta ↦ ?_
  rw [linearApproxA1_def, smul_eq_mul, div_eq_inv_mul]

/-- If `y` has derivative `y'` at `x`, then `linearApproxA0 y x` tends to `y x - x * y'` along the
punctured neighborhood of `0`. -/
theorem tendsto_linearApproxA0_of_hasDerivAt {y : ℝ → ℝ} {x y' : ℝ} (hy : HasDerivAt y y' x) :
    Filter.Tendsto (linearApproxA0 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (y x - x * y')) := by
  have h1 :=
    (tendsto_const_nhds (x := y x)).sub ((tendsto_linearApproxA1_of_hasDerivAt hy).const_mul x)
  refine h1.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (linearApproxA0_eq_sub_mul_linearApproxA1 hdelta).symm

/-- If `y` has derivative `y'` at `x`, then `linearDerivA1 y x = y'`. -/
theorem linearDerivA1_eq_of_hasDerivAt {y : ℝ → ℝ} {x y' : ℝ} (hy : HasDerivAt y y' x) :
    linearDerivA1 y x = y' :=
  (tendsto_linearApproxA1_of_hasDerivAt hy).limUnder_eq

/-- If `y` has derivative `y'` at `x`, then `linearDerivA0 y x = y x - x * y'`. -/
theorem linearDerivA0_eq_of_hasDerivAt {y : ℝ → ℝ} {x y' : ℝ} (hy : HasDerivAt y y' x) :
    linearDerivA0 y x = y x - x * y' :=
  (tendsto_linearApproxA0_of_hasDerivAt hy).limUnder_eq

/-- When `y` is differentiable at `x`, the Linear Generalized Derivative coefficient
`linearDerivA1 y x` coincides with the classical derivative `deriv y x`. -/
theorem linearDerivA1_eq_deriv {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    linearDerivA1 y x = deriv y x :=
  linearDerivA1_eq_of_hasDerivAt hy.hasDerivAt

/-- When `y` is differentiable at `x`, the constant coefficient `linearDerivA0 y x` equals the
tangent intercept `y x - x * deriv y x`. -/
theorem linearDerivA0_eq {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    linearDerivA0 y x = y x - x * deriv y x :=
  linearDerivA0_eq_of_hasDerivAt hy.hasDerivAt

/-- When `y` is differentiable at `x`, the Linear Derivator evaluates to the classical tangent
line `y x + deriv y x * (t - x)`. -/
theorem linearDerivator_eq {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) (t : ℝ) :
    linearDerivator y x t = y x + deriv y x * (t - x) := by
  rw [linearDerivator_def, linearDerivA1_eq_deriv hy, linearDerivA0_eq hy]
  ring

/-- When `y` is differentiable at `x`, the Linear Derivator coincides with the first-order Taylor
polynomial `taylorWithinEval y 1 Set.univ x`. -/
theorem linearDerivator_eq_taylorWithinEval {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x)
    (t : ℝ) :
    linearDerivator y x t = taylorWithinEval y 1 Set.univ x t := by
  rw [linearDerivator_eq hy, taylorWithinEval_one_univ]

@[simp, grind =]
theorem deriv_linearDerivator (y : ℝ → ℝ) (x t : ℝ) :
    deriv (linearDerivator y x) t = linearDerivA1 y x :=
  deriv_affine_aux (linearDerivA1 y x) (linearDerivA0 y x) t

/-- Zeroth-order contact of the Linear Derivator at the expansion point `x`. -/
theorem linearDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    linearDerivator y x x = y x := by
  rw [linearDerivator_eq hy]
  ring

/-- First-order contact of the Linear Derivator at the expansion point `x`. -/
theorem deriv_linearDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : DifferentiableAt ℝ y x) :
    deriv (linearDerivator y x) x = deriv y x := by
  rw [deriv_linearDerivator, linearDerivA1_eq_deriv hy]

private lemma isLinearInterpSystem_affine (c1 c0 x delta : ℝ) :
    isLinearInterpSystem (fun t ↦ c1 * t + c0) x delta c1 c0 := by
  rw [isLinearInterpSystem_iff]
  exact ⟨rfl, rfl⟩

/-- Exact recovery of the slope `c1` of an affine function `t ↦ c1 * t + c0` by `linearDerivA1`. -/
theorem linearDerivA1_affine (c1 c0 x : ℝ) :
    linearDerivA1 (fun t ↦ c1 * t + c0) x = c1 := by
  rw [linearDerivA1_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isLinearInterpSystem_iff_of_ne_zero hdelta).mp
      (isLinearInterpSystem_affine c1 c0 x _)).2.symm

/-- Exact recovery of the intercept `c0` of an affine function `t ↦ c1 * t + c0` by
`linearDerivA0`. -/
theorem linearDerivA0_affine (c1 c0 x : ℝ) :
    linearDerivA0 (fun t ↦ c1 * t + c0) x = c0 := by
  rw [linearDerivA0_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isLinearInterpSystem_iff_of_ne_zero hdelta).mp
      (isLinearInterpSystem_affine c1 c0 x _)).1.symm

/-- Exact reproduction of any affine function `u ↦ c1 * u + c0` by its Linear Derivator. -/
theorem linearDerivator_affine (c1 c0 x t : ℝ) :
    linearDerivator (fun u ↦ c1 * u + c0) x t = c1 * t + c0 := by
  rw [linearDerivator_def, linearDerivA1_affine, linearDerivA0_affine]

/-! ### 2. Quadratic Generalized Derivative and Source Discrepancy Analysis -/

/-- Three-point quadratic interpolation condition at `x`, `x + delta`, and `x + 2 * delta` for
`y : ℝ → ℝ` with coefficients `(a2, a1, a0)`. -/
def isQuadInterpSystem (y : ℝ → ℝ) (x delta a2 a1 a0 : ℝ) : Prop :=
  y x = a2 * x ^ 2 + a1 * x + a0 ∧
    y (x + delta) = a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
    y (x + 2 * delta) = a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0

/-- Definitional unfolding of `isQuadInterpSystem`. -/
theorem isQuadInterpSystem_def (y : ℝ → ℝ) (x delta a2 a1 a0 : ℝ) :
    isQuadInterpSystem y x delta a2 a1 a0 =
      (y x = a2 * x ^ 2 + a1 * x + a0 ∧
        y (x + delta) = a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
        y (x + 2 * delta) = a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0) := by
  rfl

@[simp, grind =]
theorem isQuadInterpSystem_iff {y : ℝ → ℝ} {x delta a2 a1 a0 : ℝ} :
    isQuadInterpSystem y x delta a2 a1 a0 ↔
      y x = a2 * x ^ 2 + a1 * x + a0 ∧
        y (x + delta) = a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
        y (x + 2 * delta) = a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0 := by
  rfl

/-- First linear weight `k_0 = 2 * x + 3 * delta` in the quadratic finite-difference formulas. -/
def quadWeightK0 (x delta : ℝ) : ℝ :=
  2 * x + 3 * delta

/-- Definitional unfolding of `quadWeightK0`. -/
theorem quadWeightK0_def (x delta : ℝ) :
    quadWeightK0 x delta = 2 * x + 3 * delta := by
  rfl

/-- Second linear weight `k_1 = 4 * x + 4 * delta` in the quadratic finite-difference formulas. -/
def quadWeightK1 (x delta : ℝ) : ℝ :=
  4 * x + 4 * delta

/-- Definitional unfolding of `quadWeightK1`. -/
theorem quadWeightK1_def (x delta : ℝ) :
    quadWeightK1 x delta = 4 * x + 4 * delta := by
  rfl

/-- Third linear weight `k_2 = 2 * x + delta` in the quadratic finite-difference formulas. -/
def quadWeightK2 (x delta : ℝ) : ℝ :=
  2 * x + delta

/-- Definitional unfolding of `quadWeightK2`. -/
theorem quadWeightK2_def (x delta : ℝ) :
    quadWeightK2 x delta = 2 * x + delta := by
  rfl

/-- Second-order forward difference quotient solving the three-point quadratic interpolation
system for `a2` at step `delta`. -/
noncomputable def quadApproxA2 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (1 / 2) * ((y x - 2 * y (x + delta) + y (x + 2 * delta)) / delta ^ 2)

/-- Definitional unfolding of `quadApproxA2`. -/
theorem quadApproxA2_def (y : ℝ → ℝ) (x delta : ℝ) :
    quadApproxA2 y x delta =
      (1 / 2) * ((y x - 2 * y (x + delta) + y (x + 2 * delta)) / delta ^ 2) := by
  rfl

/-- Exact finite-difference quotient solving the three-point quadratic interpolation system for
`a1` at step `delta`. -/
noncomputable def quadApproxA1 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  -(1 / 2) *
    ((quadWeightK0 x delta * y x - quadWeightK1 x delta * y (x + delta) +
        quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2)

/-- Definitional unfolding of `quadApproxA1`. -/
theorem quadApproxA1_def (y : ℝ → ℝ) (x delta : ℝ) :
    quadApproxA1 y x delta =
      -(1 / 2) *
        ((quadWeightK0 x delta * y x - quadWeightK1 x delta * y (x + delta) +
            quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2) := by
  rfl

/-- Exact Lagrange constant-term quotient solving the three-point quadratic interpolation system
for `a0` at step `delta`. -/
noncomputable def quadApproxA0 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (1 / 2) *
    (((x + delta) * (x + 2 * delta) * y x - 2 * x * (x + 2 * delta) * y (x + delta) +
        x * (x + delta) * y (x + 2 * delta)) / delta ^ 2)

/-- Definitional unfolding of `quadApproxA0`. -/
theorem quadApproxA0_def (y : ℝ → ℝ) (x delta : ℝ) :
    quadApproxA0 y x delta =
      (1 / 2) *
        (((x + delta) * (x + 2 * delta) * y x - 2 * x * (x + 2 * delta) * y (x + delta) +
            x * (x + delta) * y (x + 2 * delta)) / delta ^ 2) := by
  rfl

/-- Newton forward-difference decomposition of `quadApproxA1` in terms of `linearApproxA1` and
`quadApproxA2` for `delta ≠ 0`. -/
theorem quadApproxA1_eq_newton {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    quadApproxA1 y x delta =
      linearApproxA1 y x delta - (2 * x + delta) * quadApproxA2 y x delta := by
  rw [quadApproxA1_def, quadWeightK0_def, quadWeightK1_def, quadWeightK2_def,
    linearApproxA1_def, quadApproxA2_def]
  field_simp
  ring

/-- Newton forward-difference decomposition of `quadApproxA0` in terms of `y x`,
`linearApproxA1`, and `quadApproxA2` for `delta ≠ 0`. -/
theorem quadApproxA0_eq_newton {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    quadApproxA0 y x delta =
      y x - x * linearApproxA1 y x delta + x * (x + delta) * quadApproxA2 y x delta := by
  rw [quadApproxA0_def, linearApproxA1_def, quadApproxA2_def]
  field_simp
  ring

/-- For `delta ≠ 0`, a triple `(a2, a1, a0)` satisfies the three-point quadratic interpolation
system if and only if it equals `(quadApproxA2 y x delta, quadApproxA1 y x delta,
quadApproxA0 y x delta)`. -/
theorem isQuadInterpSystem_iff_of_ne_zero {y : ℝ → ℝ} {x delta a2 a1 a0 : ℝ}
    (hdelta : delta ≠ 0) :
    isQuadInterpSystem y x delta a2 a1 a0 ↔
      a2 = quadApproxA2 y x delta ∧
        a1 = quadApproxA1 y x delta ∧
        a0 = quadApproxA0 y x delta := by
  rw [isQuadInterpSystem_iff, quadApproxA2_def, quadApproxA1_def, quadApproxA0_def,
    quadWeightK0_def, quadWeightK1_def, quadWeightK2_def]
  constructor
  · rintro ⟨h0, h1, h2⟩
    rw [h0, h1, h2]
    refine ⟨?_, ?_, ?_⟩ <;> · field_simp; ring
  · rintro ⟨rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_⟩ <;> · field_simp; ring

/-- Verbatim printed difference quotient for the linear coefficient in the quadratic system,
differing from `quadApproxA1` by an overall sign. -/
noncomputable def printedQuadApproxA1 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (1 / 2) *
    ((quadWeightK0 x delta * y x - quadWeightK1 x delta * y (x + delta) +
        quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2)

/-- Definitional unfolding of `printedQuadApproxA1`. -/
theorem printedQuadApproxA1_def (y : ℝ → ℝ) (x delta : ℝ) :
    printedQuadApproxA1 y x delta =
      (1 / 2) *
        ((quadWeightK0 x delta * y x - quadWeightK1 x delta * y (x + delta) +
            quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2) := by
  rfl

/-- Verbatim printed difference quotient for the constant coefficient in the quadratic system,
formed with degree-one weights `(k_0, k_1, k_2)`. -/
noncomputable def printedQuadApproxA0 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (1 / 2) *
    ((quadWeightK0 x delta * y x + quadWeightK1 x delta * y (x + delta) +
        quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2)

/-- Definitional unfolding of `printedQuadApproxA0`. -/
theorem printedQuadApproxA0_def (y : ℝ → ℝ) (x delta : ℝ) :
    printedQuadApproxA0 y x delta =
      (1 / 2) *
        ((quadWeightK0 x delta * y x + quadWeightK1 x delta * y (x + delta) +
            quadWeightK2 x delta * y (x + 2 * delta)) / delta ^ 2) := by
  rfl

/-- `printedQuadApproxA1` is the exact negation of `quadApproxA1`. -/
theorem printedQuadApproxA1_eq_neg_quadApproxA1 (y : ℝ → ℝ) (x delta : ℝ) :
    printedQuadApproxA1 y x delta = -quadApproxA1 y x delta := by
  rw [printedQuadApproxA1_def, quadApproxA1_def]
  ring

/-- The identity function `id` satisfies the three-point quadratic interpolation system with
exact coefficients `(a2, a1, a0) = (0, 1, 0)`. -/
theorem isQuadInterpSystem_id (x delta : ℝ) :
    isQuadInterpSystem id x delta 0 1 0 := by
  rw [isQuadInterpSystem_iff]
  simp

/-- Counterexample for `printedQuadApproxA1`: for `y = id` and every `delta ≠ 0`,
`printedQuadApproxA1 id x delta = -1` rather than `1`. -/
theorem printedQuadApproxA1_id_of_ne_zero (x : ℝ) {delta : ℝ} (hdelta : delta ≠ 0) :
    printedQuadApproxA1 id x delta = -1 := by
  rw [printedQuadApproxA1_def, quadWeightK0_def, quadWeightK1_def, quadWeightK2_def]
  simp only [id_eq]
  field_simp
  ring

/-- Punctured limit of `printedQuadApproxA1 id x` at `0`, evaluating to `-1`. -/
theorem limUnder_printedQuadApproxA1_id (x : ℝ) :
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (printedQuadApproxA1 id x) = -1 :=
  limUnder_nhdsNE_zero_eq_of_ne_zero (printedQuadApproxA1_id_of_ne_zero x)

/-- Discrepancy witness for `printedQuadApproxA1`: on `y = id`, the punctured limit of
`printedQuadApproxA1` at `0` is `-1`, which does not equal the true coefficient `a1 = 1`. -/
theorem limUnder_printedQuadApproxA1_id_ne_one (x : ℝ) :
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (printedQuadApproxA1 id x) ≠ 1 := by
  rw [limUnder_printedQuadApproxA1_id]
  norm_num

/-- The constant function `fun _ ↦ 1` satisfies the three-point quadratic interpolation system
with exact coefficients `(a2, a1, a0) = (0, 0, 1)`. -/
theorem isQuadInterpSystem_const_one (x delta : ℝ) :
    isQuadInterpSystem (fun _ ↦ (1 : ℝ)) x delta 0 0 1 := by
  rw [isQuadInterpSystem_iff]
  simp

/-- Closed form of `printedQuadApproxA0` on the constant function `fun _ ↦ 1`. -/
theorem printedQuadApproxA0_const_one (x delta : ℝ) :
    printedQuadApproxA0 (fun _ ↦ (1 : ℝ)) x delta = (4 * x + 4 * delta) / delta ^ 2 := by
  rw [printedQuadApproxA0_def, quadWeightK0_def, quadWeightK1_def, quadWeightK2_def]
  ring

/-- At `x = 0` and for `delta ≠ 0`, `printedQuadApproxA0 (fun _ ↦ 1) 0 delta` equals `4 / delta`. -/
theorem printedQuadApproxA0_const_one_zero_of_ne_zero {delta : ℝ} (hdelta : delta ≠ 0) :
    printedQuadApproxA0 (fun _ ↦ (1 : ℝ)) 0 delta = 4 / delta := by
  rw [printedQuadApproxA0_const_one]
  field_simp
  ring

/-- Divergence witness for `printedQuadApproxA0`: on the constant function `fun _ ↦ 1` at `x = 1`,
`|printedQuadApproxA0 (fun _ ↦ 1) 1 delta|` tends to `+∞` as `delta → 0` (`delta ≠ 0`). -/
theorem tendsto_abs_printedQuadApproxA0_const_one_atTop :
    Filter.Tendsto (fun delta ↦ |printedQuadApproxA0 (fun _ ↦ (1 : ℝ)) 1 delta|)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) Filter.atTop := by
  have hsq_pos : Filter.Tendsto (fun delta : ℝ ↦ delta ^ 2)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : Continuous (fun delta : ℝ ↦ delta ^ 2) := by fun_prop
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with delta (hdelta : delta ≠ 0)
      exact sq_pos_of_ne_zero hdelta
  have hinv : Filter.Tendsto (fun delta : ℝ ↦ (delta ^ 2)⁻¹)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) Filter.atTop :=
    hsq_pos.inv_tendsto_nhdsGT_zero
  have hnum : Filter.Tendsto (fun delta : ℝ ↦ |(4 : ℝ) + 4 * delta|)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds 4) := by
    have hcont : Continuous (fun delta : ℝ ↦ |(4 : ℝ) + 4 * delta|) := by fun_prop
    have h0 : |(4 : ℝ) + 4 * 0| = 4 := by norm_num
    simpa [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hprod := hinv.atTop_mul_pos (by norm_num : (0 : ℝ) < 4) hnum
  refine hprod.congr fun delta ↦ ?_
  rw [printedQuadApproxA0_const_one, mul_one, abs_div, abs_sq, div_eq_inv_mul]

/-- `printedQuadApproxA0 (fun _ ↦ 1) 1` has no finite punctured limit at `0`. -/
theorem not_exists_tendsto_printedQuadApproxA0_const_one_one :
    ¬ ∃ L : ℝ,
      Filter.Tendsto (printedQuadApproxA0 (fun _ ↦ (1 : ℝ)) 1)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds L) :=
  not_exists_tendsto_nhds_of_tendsto_abs_atTop tendsto_abs_printedQuadApproxA0_const_one_atTop

/-- At `x = 0`, `printedQuadApproxA0 (fun _ ↦ 1) 0` (which equals `4 / delta` for `delta ≠ 0`)
admits no finite punctured limit at `0`. -/
theorem not_exists_tendsto_printedQuadApproxA0_const_one_zero :
    ¬ ∃ L : ℝ,
      Filter.Tendsto (printedQuadApproxA0 (fun _ ↦ (1 : ℝ)) 0)
        (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds L) := by
  apply not_exists_tendsto_nhds_of_tendsto_abs_atTop
  have habs_pos : Filter.Tendsto (fun delta : ℝ ↦ |delta|)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhdsWithin (0 : ℝ) (Set.Ioi 0)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · simpa using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with delta (hdelta : delta ≠ 0)
      exact abs_pos.mpr hdelta
  have hprod := habs_pos.inv_tendsto_nhdsGT_zero.atTop_mul_pos (by norm_num : (0 : ℝ) < 4)
    (tendsto_const_nhds (x := (4 : ℝ)))
  refine hprod.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta (hdelta : delta ≠ 0)
  rw [printedQuadApproxA0_const_one_zero_of_ne_zero hdelta, abs_div, abs_of_pos (by norm_num),
    Pi.inv_apply, div_eq_mul_inv, mul_comm]

/-- Leading coefficient `a_2(x)` of the Quadratic Generalized Derivative, defined as the punctured
limit of `quadApproxA2 y x delta` as `delta → 0`. -/
noncomputable def quadDerivA2 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA2 y x)

/-- Definitional unfolding of `quadDerivA2`. -/
theorem quadDerivA2_def (y : ℝ → ℝ) (x : ℝ) :
    quadDerivA2 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA2 y x) := by
  rfl

/-- Linear coefficient `a_1(x)` of the Quadratic Generalized Derivative, defined as the punctured
limit of `quadApproxA1 y x delta` as `delta → 0`. -/
noncomputable def quadDerivA1 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA1 y x)

/-- Definitional unfolding of `quadDerivA1`. -/
theorem quadDerivA1_def (y : ℝ → ℝ) (x : ℝ) :
    quadDerivA1 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA1 y x) := by
  rfl

/-- Constant coefficient `a_0(x)` of the Quadratic Generalized Derivative, defined as the
punctured limit of `quadApproxA0 y x delta` as `delta → 0`. -/
noncomputable def quadDerivA0 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA0 y x)

/-- Definitional unfolding of `quadDerivA0`. -/
theorem quadDerivA0_def (y : ℝ → ℝ) (x : ℝ) :
    quadDerivA0 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (quadApproxA0 y x) := by
  rfl

/-- Quadratic Derivator function `t ↦ a_2(x) * t^2 + a_1(x) * t + a_0(x)` associated with `y` at
base point `x`. -/
noncomputable def quadDerivator (y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  quadDerivA2 y x * t ^ 2 + quadDerivA1 y x * t + quadDerivA0 y x

/-- Definitional unfolding of `quadDerivator`. -/
theorem quadDerivator_def (y : ℝ → ℝ) (x t : ℝ) :
    quadDerivator y x t = quadDerivA2 y x * t ^ 2 + quadDerivA1 y x * t + quadDerivA0 y x := by
  rfl

/-- Quadratic Derivator polynomial `a_2(x) X^2 + a_1(x) X + a_0(x)` over `ℝ` associated with `y`
at `x`. -/
noncomputable def quadDerivatorPoly (y : ℝ → ℝ) (x : ℝ) : Polynomial ℝ :=
  Polynomial.C (quadDerivA2 y x) * Polynomial.X ^ 2 +
    Polynomial.C (quadDerivA1 y x) * Polynomial.X +
    Polynomial.C (quadDerivA0 y x)

/-- Definitional unfolding of `quadDerivatorPoly`. -/
theorem quadDerivatorPoly_def (y : ℝ → ℝ) (x : ℝ) :
    quadDerivatorPoly y x =
      Polynomial.C (quadDerivA2 y x) * Polynomial.X ^ 2 +
        Polynomial.C (quadDerivA1 y x) * Polynomial.X +
        Polynomial.C (quadDerivA0 y x) := by
  rfl

@[simp, grind =]
theorem eval_quadDerivatorPoly (y : ℝ → ℝ) (x t : ℝ) :
    (quadDerivatorPoly y x).eval t = quadDerivator y x t := by
  simp [quadDerivatorPoly_def, quadDerivator_def]

/-- If `y` is `C^2` at `x`, then `quadApproxA2 y x` converges to `iteratedDeriv 2 y x / 2` as
`delta → 0` (`delta ≠ 0`). -/
theorem tendsto_quadApproxA2 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    Filter.Tendsto (quadApproxA2 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (iteratedDeriv 2 y x / 2)) := by
  have hy2 : ContDiffAt ℝ (2 : ℕ) y x := by simpa using hy
  have hr1 := tendsto_taylor_rem_scaled hy2 1
  have hr2 := tendsto_taylor_rem_scaled hy2 2
  have hcomb :=
    ((tendsto_const_nhds (x := iteratedDeriv 2 y x / 2)).sub hr1).add (hr2.const_mul (1 / 2))
  have hlim : iteratedDeriv 2 y x / 2 - 0 + 1 / 2 * 0 = iteratedDeriv 2 y x / 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [quadApproxA2_def, taylorWithinEval_two_univ, taylorWithinEval_two_univ, one_mul]
  field_simp
  ring

/-- If `y` is `C^2` at `x`, then `quadApproxA1 y x` converges to
`deriv y x - x * iteratedDeriv 2 y x` as `delta → 0` (`delta ≠ 0`). -/
theorem tendsto_quadApproxA1 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    Filter.Tendsto (quadApproxA1 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (deriv y x - x * iteratedDeriv 2 y x)) := by
  have hdiff : DifferentiableAt ℝ y x := hy.differentiableAt (by simp)
  have h1 := tendsto_linearApproxA1_of_hasDerivAt hdiff.hasDerivAt
  have h2 := tendsto_quadApproxA2 hy
  have hw : Filter.Tendsto (fun delta : ℝ ↦ 2 * x + delta)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (2 * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ 2 * x + delta) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb := h1.sub (hw.mul h2)
  have hlim : deriv y x - 2 * x * (iteratedDeriv 2 y x / 2) =
      deriv y x - x * iteratedDeriv 2 y x := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (quadApproxA1_eq_newton hdelta).symm

/-- If `y` is `C^2` at `x`, then `printedQuadApproxA1 y x` converges to the negated coefficient
`-(deriv y x - x * iteratedDeriv 2 y x)` as `delta → 0` (`delta ≠ 0`). -/
theorem tendsto_printedQuadApproxA1 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    Filter.Tendsto (printedQuadApproxA1 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (-(deriv y x - x * iteratedDeriv 2 y x))) := by
  refine (tendsto_quadApproxA1 hy).neg.congr fun delta ↦ ?_
  exact (printedQuadApproxA1_eq_neg_quadApproxA1 y x delta).symm

/-- If `y` is `C^2` at `x`, the punctured limit of `printedQuadApproxA1 y x` at `0` equals
`-(deriv y x - x * iteratedDeriv 2 y x)`. -/
theorem limUnder_printedQuadApproxA1 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (printedQuadApproxA1 y x) =
      -(deriv y x - x * iteratedDeriv 2 y x) :=
  (tendsto_printedQuadApproxA1 hy).limUnder_eq

/-- If `y` is `C^2` at `x`, then `quadApproxA0 y x` converges to
`y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2` as `delta → 0` (`delta ≠ 0`). -/
theorem tendsto_quadApproxA0 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    Filter.Tendsto (quadApproxA0 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2)) := by
  have hdiff : DifferentiableAt ℝ y x := hy.differentiableAt (by simp)
  have h1 := tendsto_linearApproxA1_of_hasDerivAt hdiff.hasDerivAt
  have h2 := tendsto_quadApproxA2 hy
  have hw : Filter.Tendsto (fun delta : ℝ ↦ x * (x + delta))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (x * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ x * (x + delta)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb := ((tendsto_const_nhds (x := y x)).sub (h1.const_mul x)).add (hw.mul h2)
  have hlim : y x - x * deriv y x + x * x * (iteratedDeriv 2 y x / 2) =
      y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (quadApproxA0_eq_newton hdelta).symm

/-- For `y` of class `C^2` at `x`, `quadDerivA2 y x = iteratedDeriv 2 y x / 2`. -/
theorem quadDerivA2_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    quadDerivA2 y x = iteratedDeriv 2 y x / 2 :=
  (tendsto_quadApproxA2 hy).limUnder_eq

/-- For `y` of class `C^2` at `x`, `quadDerivA1 y x = deriv y x - x * iteratedDeriv 2 y x`. -/
theorem quadDerivA1_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    quadDerivA1 y x = deriv y x - x * iteratedDeriv 2 y x :=
  (tendsto_quadApproxA1 hy).limUnder_eq

/-- For `y` of class `C^2` at `x`,
`quadDerivA0 y x = y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2`. -/
theorem quadDerivA0_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    quadDerivA0 y x = y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 :=
  (tendsto_quadApproxA0 hy).limUnder_eq

/-- For `y` of class `C^2` at `x`, the Quadratic Derivator equals the second-order Taylor
expansion `y x + deriv y x * (t - x) + iteratedDeriv 2 y x / 2 * (t - x) ^ 2`. -/
theorem quadDerivator_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) (t : ℝ) :
    quadDerivator y x t =
      y x + deriv y x * (t - x) + iteratedDeriv 2 y x / 2 * (t - x) ^ 2 := by
  rw [quadDerivator_def, quadDerivA2_eq hy, quadDerivA1_eq hy, quadDerivA0_eq hy]
  ring

/-- For `y` of class `C^2` at `x`, the Quadratic Derivator coincides with
`taylorWithinEval y 2 Set.univ x`. -/
theorem quadDerivator_eq_taylorWithinEval {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) (t : ℝ) :
    quadDerivator y x t = taylorWithinEval y 2 Set.univ x t := by
  rw [quadDerivator_eq hy, taylorWithinEval_two_univ]

@[simp, grind =]
theorem deriv_quadDerivator (y : ℝ → ℝ) (x t : ℝ) :
    deriv (quadDerivator y x) t = 2 * quadDerivA2 y x * t + quadDerivA1 y x :=
  deriv_quad_aux (quadDerivA2 y x) (quadDerivA1 y x) (quadDerivA0 y x) t

@[simp, grind =]
theorem iteratedDeriv_two_quadDerivator (y : ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 2 (quadDerivator y x) t = 2 * quadDerivA2 y x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd : deriv (quadDerivator y x) = fun u ↦ (2 * quadDerivA2 y x) * u + quadDerivA1 y x := by
    ext u
    exact deriv_quadDerivator y x u
  rw [hd, deriv_affine_aux]

/-- Zeroth-order osculation of the Quadratic Derivator at the base point `x`. -/
theorem quadDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    quadDerivator y x x = y x := by
  rw [quadDerivator_eq hy]
  ring

/-- First-order osculation of the Quadratic Derivator at the base point `x`. -/
theorem deriv_quadDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    deriv (quadDerivator y x) x = deriv y x := by
  rw [deriv_quadDerivator, quadDerivA2_eq hy, quadDerivA1_eq hy]
  ring

/-- Second-order osculation of the Quadratic Derivator at the base point `x`. -/
theorem iteratedDeriv_two_quadDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) :
    iteratedDeriv 2 (quadDerivator y x) x = iteratedDeriv 2 y x := by
  rw [iteratedDeriv_two_quadDerivator, quadDerivA2_eq hy]
  ring

/-- Geometric curvature increment between the Quadratic Derivator parabola and the Linear
Derivator tangent line at `x`. -/
theorem quadDerivator_sub_linearDerivator {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 2 y x) (t : ℝ) :
    quadDerivator y x t - linearDerivator y x t = iteratedDeriv 2 y x / 2 * (t - x) ^ 2 := by
  have hdiff : DifferentiableAt ℝ y x := hy.differentiableAt (by simp)
  rw [quadDerivator_eq hy, linearDerivator_eq hdiff]
  ring

private lemma isQuadInterpSystem_quadratic (c2 c1 c0 x delta : ℝ) :
    isQuadInterpSystem (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x delta c2 c1 c0 := by
  rw [isQuadInterpSystem_iff]
  exact ⟨rfl, rfl, rfl⟩

/-- Exact recovery of the leading coefficient `c2` of a quadratic polynomial by `quadDerivA2`. -/
theorem quadDerivA2_quadratic (c2 c1 c0 x : ℝ) :
    quadDerivA2 (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x = c2 := by
  rw [quadDerivA2_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isQuadInterpSystem_iff_of_ne_zero hdelta).mp
      (isQuadInterpSystem_quadratic c2 c1 c0 x _)).1.symm

/-- Exact recovery of the linear coefficient `c1` of a quadratic polynomial by `quadDerivA1`. -/
theorem quadDerivA1_quadratic (c2 c1 c0 x : ℝ) :
    quadDerivA1 (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x = c1 := by
  rw [quadDerivA1_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isQuadInterpSystem_iff_of_ne_zero hdelta).mp
      (isQuadInterpSystem_quadratic c2 c1 c0 x _)).2.1.symm

/-- Exact recovery of the constant coefficient `c0` of a quadratic polynomial by `quadDerivA0`. -/
theorem quadDerivA0_quadratic (c2 c1 c0 x : ℝ) :
    quadDerivA0 (fun t ↦ c2 * t ^ 2 + c1 * t + c0) x = c0 := by
  rw [quadDerivA0_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isQuadInterpSystem_iff_of_ne_zero hdelta).mp
      (isQuadInterpSystem_quadratic c2 c1 c0 x _)).2.2.symm

/-- Exact reproduction of any quadratic polynomial `u ↦ c2 * u^2 + c1 * u + c0` by its Quadratic
Derivator. -/
theorem quadDerivator_quadratic (c2 c1 c0 x t : ℝ) :
    quadDerivator (fun u ↦ c2 * u ^ 2 + c1 * u + c0) x t = c2 * t ^ 2 + c1 * t + c0 := by
  rw [quadDerivator_def, quadDerivA2_quadratic, quadDerivA1_quadratic, quadDerivA0_quadratic]

/-! ### 3. Cubic Generalized Derivative -/

/-- Four-point cubic interpolation condition at `x`, `x + delta`, `x + 2 * delta`, and
`x + 3 * delta` for `y : ℝ → ℝ` with coefficients `(a3, a2, a1, a0)`. -/
def isCubicInterpSystem (y : ℝ → ℝ) (x delta a3 a2 a1 a0 : ℝ) : Prop :=
  y x = a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 ∧
    y (x + delta) = a3 * (x + delta) ^ 3 + a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
    y (x + 2 * delta) =
      a3 * (x + 2 * delta) ^ 3 + a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0 ∧
    y (x + 3 * delta) =
      a3 * (x + 3 * delta) ^ 3 + a2 * (x + 3 * delta) ^ 2 + a1 * (x + 3 * delta) + a0

/-- Definitional unfolding of `isCubicInterpSystem`. -/
theorem isCubicInterpSystem_def (y : ℝ → ℝ) (x delta a3 a2 a1 a0 : ℝ) :
    isCubicInterpSystem y x delta a3 a2 a1 a0 =
      (y x = a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 ∧
        y (x + delta) = a3 * (x + delta) ^ 3 + a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
        y (x + 2 * delta) =
          a3 * (x + 2 * delta) ^ 3 + a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0 ∧
        y (x + 3 * delta) =
          a3 * (x + 3 * delta) ^ 3 + a2 * (x + 3 * delta) ^ 2 + a1 * (x + 3 * delta) + a0) := by
  rfl

@[simp, grind =]
theorem isCubicInterpSystem_iff {y : ℝ → ℝ} {x delta a3 a2 a1 a0 : ℝ} :
    isCubicInterpSystem y x delta a3 a2 a1 a0 ↔
      y x = a3 * x ^ 3 + a2 * x ^ 2 + a1 * x + a0 ∧
        y (x + delta) = a3 * (x + delta) ^ 3 + a2 * (x + delta) ^ 2 + a1 * (x + delta) + a0 ∧
        y (x + 2 * delta) =
          a3 * (x + 2 * delta) ^ 3 + a2 * (x + 2 * delta) ^ 2 + a1 * (x + 2 * delta) + a0 ∧
        y (x + 3 * delta) =
          a3 * (x + 3 * delta) ^ 3 + a2 * (x + 3 * delta) ^ 2 + a1 * (x + 3 * delta) + a0 := by
  rfl

/-- Third-order forward difference quotient solving the four-point cubic interpolation system for
`a3` at step `delta`. -/
noncomputable def cubicApproxA3 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (3 * y (x + delta) - y x - 3 * y (x + 2 * delta) + y (x + 3 * delta)) / (6 * delta ^ 3)

/-- Definitional unfolding of `cubicApproxA3`. -/
theorem cubicApproxA3_def (y : ℝ → ℝ) (x delta : ℝ) :
    cubicApproxA3 y x delta =
      (3 * y (x + delta) - y x - 3 * y (x + 2 * delta) + y (x + 3 * delta)) / (6 * delta ^ 3) := by
  rfl

/-- Finite-difference quotient solving the four-point cubic interpolation system for `a2` at step
`delta`. -/
noncomputable def cubicApproxA2 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  -((5 * delta * y (x + delta) + 3 * x * y (x + delta) - 2 * delta * y x -
      4 * delta * y (x + 2 * delta) + delta * y (x + 3 * delta) - x * y x -
      3 * x * y (x + 2 * delta) + x * y (x + 3 * delta)) / (2 * delta ^ 3))

/-- Definitional unfolding of `cubicApproxA2`. -/
theorem cubicApproxA2_def (y : ℝ → ℝ) (x delta : ℝ) :
    cubicApproxA2 y x delta =
      -((5 * delta * y (x + delta) + 3 * x * y (x + delta) - 2 * delta * y x -
          4 * delta * y (x + 2 * delta) + delta * y (x + 3 * delta) - x * y x -
          3 * x * y (x + 2 * delta) + x * y (x + 3 * delta)) / (2 * delta ^ 3)) := by
  rfl

/-- Finite-difference quotient solving the four-point cubic interpolation system for `a1` at step
`delta`. -/
noncomputable def cubicApproxA1 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  -((3 * x ^ 2 * y x + 9 * x ^ 2 * y (x + 2 * delta) - 3 * x ^ 2 * y (x + 3 * delta) -
      18 * delta ^ 2 * y (x + delta) - 9 * x ^ 2 * y (x + delta) + 11 * delta ^ 2 * y x +
      9 * delta ^ 2 * y (x + 2 * delta) - 2 * delta ^ 2 * y (x + 3 * delta) -
      30 * delta * x * y (x + delta) + 12 * delta * x * y x +
      24 * delta * x * y (x + 2 * delta) - 6 * delta * x * y (x + 3 * delta)) /
    (6 * delta ^ 3))

/-- Definitional unfolding of `cubicApproxA1`. -/
theorem cubicApproxA1_def (y : ℝ → ℝ) (x delta : ℝ) :
    cubicApproxA1 y x delta =
      -((3 * x ^ 2 * y x + 9 * x ^ 2 * y (x + 2 * delta) - 3 * x ^ 2 * y (x + 3 * delta) -
          18 * delta ^ 2 * y (x + delta) - 9 * x ^ 2 * y (x + delta) + 11 * delta ^ 2 * y x +
          9 * delta ^ 2 * y (x + 2 * delta) - 2 * delta ^ 2 * y (x + 3 * delta) -
          30 * delta * x * y (x + delta) + 12 * delta * x * y x +
          24 * delta * x * y (x + 2 * delta) - 6 * delta * x * y (x + 3 * delta)) /
        (6 * delta ^ 3)) := by
  rfl

/-- Finite-difference quotient solving the four-point cubic interpolation system for `a0` at step
`delta`. -/
noncomputable def cubicApproxA0 (y : ℝ → ℝ) (x delta : ℝ) : ℝ :=
  (x ^ 3 * y x + 3 * x ^ 3 * y (x + 2 * delta) - x ^ 3 * y (x + 3 * delta) -
      3 * x ^ 3 * y (x + delta) + 6 * delta ^ 3 * y x + 6 * delta * x ^ 2 * y x +
      11 * delta ^ 2 * x * y x + 12 * delta * x ^ 2 * y (x + 2 * delta) +
      9 * delta ^ 2 * x * y (x + 2 * delta) - 3 * delta * x ^ 2 * y (x + 3 * delta) -
      2 * delta ^ 2 * x * y (x + 3 * delta) - 15 * delta * x ^ 2 * y (x + delta) -
      18 * delta ^ 2 * x * y (x + delta)) / (6 * delta ^ 3)

/-- Definitional unfolding of `cubicApproxA0`. -/
theorem cubicApproxA0_def (y : ℝ → ℝ) (x delta : ℝ) :
    cubicApproxA0 y x delta =
      (x ^ 3 * y x + 3 * x ^ 3 * y (x + 2 * delta) - x ^ 3 * y (x + 3 * delta) -
          3 * x ^ 3 * y (x + delta) + 6 * delta ^ 3 * y x + 6 * delta * x ^ 2 * y x +
          11 * delta ^ 2 * x * y x + 12 * delta * x ^ 2 * y (x + 2 * delta) +
          9 * delta ^ 2 * x * y (x + 2 * delta) - 3 * delta * x ^ 2 * y (x + 3 * delta) -
          2 * delta ^ 2 * x * y (x + 3 * delta) - 15 * delta * x ^ 2 * y (x + delta) -
          18 * delta ^ 2 * x * y (x + delta)) / (6 * delta ^ 3) := by
  rfl

/-- Newton forward-difference decomposition of `cubicApproxA2` for `delta ≠ 0`. -/
theorem cubicApproxA2_eq_newton {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    cubicApproxA2 y x delta =
      quadApproxA2 y x delta - 3 * (x + delta) * cubicApproxA3 y x delta := by
  rw [cubicApproxA2_def, quadApproxA2_def, cubicApproxA3_def]
  field_simp
  ring

/-- Newton forward-difference decomposition of `cubicApproxA1` for `delta ≠ 0`. -/
theorem cubicApproxA1_eq_newton {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    cubicApproxA1 y x delta =
      linearApproxA1 y x delta - (2 * x + delta) * quadApproxA2 y x delta +
        (3 * x ^ 2 + 6 * x * delta + 2 * delta ^ 2) * cubicApproxA3 y x delta := by
  rw [cubicApproxA1_def, linearApproxA1_def, quadApproxA2_def, cubicApproxA3_def]
  field_simp
  ring

/-- Newton forward-difference decomposition of `cubicApproxA0` for `delta ≠ 0`. -/
theorem cubicApproxA0_eq_newton {y : ℝ → ℝ} {x delta : ℝ} (hdelta : delta ≠ 0) :
    cubicApproxA0 y x delta =
      y x - x * linearApproxA1 y x delta + x * (x + delta) * quadApproxA2 y x delta -
        x * (x + delta) * (x + 2 * delta) * cubicApproxA3 y x delta := by
  rw [cubicApproxA0_def, linearApproxA1_def, quadApproxA2_def, cubicApproxA3_def]
  field_simp
  ring

/-- For `delta ≠ 0`, a quadruple `(a3, a2, a1, a0)` satisfies the four-point cubic interpolation
system if and only if it equals `(cubicApproxA3 y x delta, cubicApproxA2 y x delta,
cubicApproxA1 y x delta, cubicApproxA0 y x delta)`. -/
theorem isCubicInterpSystem_iff_of_ne_zero {y : ℝ → ℝ} {x delta a3 a2 a1 a0 : ℝ}
    (hdelta : delta ≠ 0) :
    isCubicInterpSystem y x delta a3 a2 a1 a0 ↔
      a3 = cubicApproxA3 y x delta ∧
        a2 = cubicApproxA2 y x delta ∧
        a1 = cubicApproxA1 y x delta ∧
        a0 = cubicApproxA0 y x delta := by
  rw [isCubicInterpSystem_iff, cubicApproxA3_def, cubicApproxA2_def, cubicApproxA1_def,
    cubicApproxA0_def]
  constructor
  · rintro ⟨h0, h1, h2, h3⟩
    rw [h0, h1, h2, h3]
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring
  · rintro ⟨rfl, rfl, rfl, rfl⟩
    refine ⟨?_, ?_, ?_, ?_⟩ <;> · field_simp; ring

/-- Cubic coefficient `a_3(x)` of the Cubic Generalized Derivative, defined as the punctured limit
of `cubicApproxA3 y x delta` as `delta → 0`. -/
noncomputable def cubicDerivA3 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA3 y x)

/-- Definitional unfolding of `cubicDerivA3`. -/
theorem cubicDerivA3_def (y : ℝ → ℝ) (x : ℝ) :
    cubicDerivA3 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA3 y x) := by
  rfl

/-- Quadratic coefficient `a_2(x)` of the Cubic Generalized Derivative, defined as the punctured
limit of `cubicApproxA2 y x delta` as `delta → 0`. -/
noncomputable def cubicDerivA2 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA2 y x)

/-- Definitional unfolding of `cubicDerivA2`. -/
theorem cubicDerivA2_def (y : ℝ → ℝ) (x : ℝ) :
    cubicDerivA2 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA2 y x) := by
  rfl

/-- Linear coefficient `a_1(x)` of the Cubic Generalized Derivative, defined as the punctured
limit of `cubicApproxA1 y x delta` as `delta → 0`. -/
noncomputable def cubicDerivA1 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA1 y x)

/-- Definitional unfolding of `cubicDerivA1`. -/
theorem cubicDerivA1_def (y : ℝ → ℝ) (x : ℝ) :
    cubicDerivA1 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA1 y x) := by
  rfl

/-- Constant coefficient `a_0(x)` of the Cubic Generalized Derivative, defined as the punctured
limit of `cubicApproxA0 y x delta` as `delta → 0`. -/
noncomputable def cubicDerivA0 (y : ℝ → ℝ) (x : ℝ) : ℝ :=
  (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA0 y x)

/-- Definitional unfolding of `cubicDerivA0`. -/
theorem cubicDerivA0_def (y : ℝ → ℝ) (x : ℝ) :
    cubicDerivA0 y x = (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ).limUnder (cubicApproxA0 y x) := by
  rfl

/-- Cubic Derivator function `t ↦ a_3(x) * t^3 + a_2(x) * t^2 + a_1(x) * t + a_0(x)` associated
with `y` at base point `x`. -/
noncomputable def cubicDerivator (y : ℝ → ℝ) (x t : ℝ) : ℝ :=
  cubicDerivA3 y x * t ^ 3 + cubicDerivA2 y x * t ^ 2 + cubicDerivA1 y x * t + cubicDerivA0 y x

/-- Definitional unfolding of `cubicDerivator`. -/
theorem cubicDerivator_def (y : ℝ → ℝ) (x t : ℝ) :
    cubicDerivator y x t =
      cubicDerivA3 y x * t ^ 3 + cubicDerivA2 y x * t ^ 2 + cubicDerivA1 y x * t +
        cubicDerivA0 y x := by
  rfl

/-- Cubic Derivator polynomial `a_3(x) X^3 + a_2(x) X^2 + a_1(x) X + a_0(x)` over `ℝ` associated
with `y` at `x`. -/
noncomputable def cubicDerivatorPoly (y : ℝ → ℝ) (x : ℝ) : Polynomial ℝ :=
  Polynomial.C (cubicDerivA3 y x) * Polynomial.X ^ 3 +
    Polynomial.C (cubicDerivA2 y x) * Polynomial.X ^ 2 +
    Polynomial.C (cubicDerivA1 y x) * Polynomial.X +
    Polynomial.C (cubicDerivA0 y x)

/-- Definitional unfolding of `cubicDerivatorPoly`. -/
theorem cubicDerivatorPoly_def (y : ℝ → ℝ) (x : ℝ) :
    cubicDerivatorPoly y x =
      Polynomial.C (cubicDerivA3 y x) * Polynomial.X ^ 3 +
        Polynomial.C (cubicDerivA2 y x) * Polynomial.X ^ 2 +
        Polynomial.C (cubicDerivA1 y x) * Polynomial.X +
        Polynomial.C (cubicDerivA0 y x) := by
  rfl

@[simp, grind =]
theorem eval_cubicDerivatorPoly (y : ℝ → ℝ) (x t : ℝ) :
    (cubicDerivatorPoly y x).eval t = cubicDerivator y x t := by
  simp [cubicDerivatorPoly_def, cubicDerivator_def]

/-- If `y` is `C^3` at `x`, then `cubicApproxA3 y x` converges to `iteratedDeriv 3 y x / 6` as
`delta → 0` (`delta ≠ 0`). -/
theorem tendsto_cubicApproxA3 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    Filter.Tendsto (cubicApproxA3 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (iteratedDeriv 3 y x / 6)) := by
  have hy3 : ContDiffAt ℝ (3 : ℕ) y x := by simpa using hy
  have hr1 := tendsto_taylor_rem_scaled hy3 1
  have hr2 := tendsto_taylor_rem_scaled hy3 2
  have hr3 := tendsto_taylor_rem_scaled hy3 3
  have hcomb :=
    (((tendsto_const_nhds (x := iteratedDeriv 3 y x / 6)).add
        (hr1.const_mul (1 / 2))).sub (hr2.const_mul (1 / 2))).add
      (hr3.const_mul (1 / 6))
  have hlim :
      iteratedDeriv 3 y x / 6 + 1 / 2 * 0 - 1 / 2 * 0 + 1 / 6 * 0 =
        iteratedDeriv 3 y x / 6 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h (hh : h ≠ 0)
  rw [cubicApproxA3_def, taylorWithinEval_three_univ, taylorWithinEval_three_univ,
    taylorWithinEval_three_univ, one_mul]
  field_simp
  ring

/-- If `y` is `C^3` at `x`, then `cubicApproxA2 y x` converges to
`(iteratedDeriv 2 y x - x * iteratedDeriv 3 y x) / 2` as `delta → 0` (`delta ≠ 0`). -/
theorem tendsto_cubicApproxA2 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    Filter.Tendsto (cubicApproxA2 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds ((iteratedDeriv 2 y x - x * iteratedDeriv 3 y x) / 2)) := by
  have hy2 : ContDiffAt ℝ 2 y x := hy.of_le (by norm_num)
  have h2 := tendsto_quadApproxA2 hy2
  have h3 := tendsto_cubicApproxA3 hy
  have hw : Filter.Tendsto (fun delta : ℝ ↦ 3 * (x + delta))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (3 * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ 3 * (x + delta)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb := h2.sub (hw.mul h3)
  have hlim : iteratedDeriv 2 y x / 2 - 3 * x * (iteratedDeriv 3 y x / 6) =
      (iteratedDeriv 2 y x - x * iteratedDeriv 3 y x) / 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (cubicApproxA2_eq_newton hdelta).symm

/-- If `y` is `C^3` at `x`, then `cubicApproxA1 y x` converges to
`deriv y x - x * iteratedDeriv 2 y x + x ^ 2 * iteratedDeriv 3 y x / 2` as `delta → 0`
(`delta ≠ 0`). -/
theorem tendsto_cubicApproxA1 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    Filter.Tendsto (cubicApproxA1 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (deriv y x - x * iteratedDeriv 2 y x + x ^ 2 * iteratedDeriv 3 y x / 2)) := by
  have hy2 : ContDiffAt ℝ 2 y x := hy.of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ y x := hy.differentiableAt (by simp)
  have h1 := tendsto_linearApproxA1_of_hasDerivAt hdiff.hasDerivAt
  have h2 := tendsto_quadApproxA2 hy2
  have h3 := tendsto_cubicApproxA3 hy
  have hw2 : Filter.Tendsto (fun delta : ℝ ↦ 2 * x + delta)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (2 * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ 2 * x + delta) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw3 : Filter.Tendsto (fun delta : ℝ ↦ 3 * x ^ 2 + 6 * x * delta + 2 * delta ^ 2)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (3 * x ^ 2)) := by
    have hcont : Continuous (fun delta : ℝ ↦ 3 * x ^ 2 + 6 * x * delta + 2 * delta ^ 2) := by
      fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb := (h1.sub (hw2.mul h2)).add (hw3.mul h3)
  have hlim : deriv y x - 2 * x * (iteratedDeriv 2 y x / 2) +
      3 * x ^ 2 * (iteratedDeriv 3 y x / 6) =
      deriv y x - x * iteratedDeriv 2 y x + x ^ 2 * iteratedDeriv 3 y x / 2 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (cubicApproxA1_eq_newton hdelta).symm

/-- If `y` is `C^3` at `x`, then `cubicApproxA0 y x` converges to
`y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 - x ^ 3 * iteratedDeriv 3 y x / 6` as
`delta → 0` (`delta ≠ 0`). -/
theorem tendsto_cubicApproxA0 {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    Filter.Tendsto (cubicApproxA0 y x)
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ)
      (nhds (y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 -
        x ^ 3 * iteratedDeriv 3 y x / 6)) := by
  have hy2 : ContDiffAt ℝ 2 y x := hy.of_le (by norm_num)
  have hdiff : DifferentiableAt ℝ y x := hy.differentiableAt (by simp)
  have h1 := tendsto_linearApproxA1_of_hasDerivAt hdiff.hasDerivAt
  have h2 := tendsto_quadApproxA2 hy2
  have h3 := tendsto_cubicApproxA3 hy
  have hw2 : Filter.Tendsto (fun delta : ℝ ↦ x * (x + delta))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (x * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ x * (x + delta)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hw3 : Filter.Tendsto (fun delta : ℝ ↦ x * (x + delta) * (x + 2 * delta))
      (nhdsWithin (0 : ℝ) {(0 : ℝ)}ᶜ) (nhds (x * x * x)) := by
    have hcont : Continuous (fun delta : ℝ ↦ x * (x + delta) * (x + 2 * delta)) := by fun_prop
    simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
  have hcomb :=
    (((tendsto_const_nhds (x := y x)).sub (h1.const_mul x)).add (hw2.mul h2)).sub (hw3.mul h3)
  have hlim : y x - x * deriv y x + x * x * (iteratedDeriv 2 y x / 2) -
      x * x * x * (iteratedDeriv 3 y x / 6) =
      y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 -
        x ^ 3 * iteratedDeriv 3 y x / 6 := by ring
  rw [hlim] at hcomb
  refine hcomb.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with delta hdelta
  exact (cubicApproxA0_eq_newton hdelta).symm

/-- For `y` of class `C^3` at `x`, `cubicDerivA3 y x = iteratedDeriv 3 y x / 6`. -/
theorem cubicDerivA3_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicDerivA3 y x = iteratedDeriv 3 y x / 6 :=
  (tendsto_cubicApproxA3 hy).limUnder_eq

/-- For `y` of class `C^3` at `x`,
`cubicDerivA2 y x = (iteratedDeriv 2 y x - x * iteratedDeriv 3 y x) / 2`. -/
theorem cubicDerivA2_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicDerivA2 y x = (iteratedDeriv 2 y x - x * iteratedDeriv 3 y x) / 2 :=
  (tendsto_cubicApproxA2 hy).limUnder_eq

/-- For `y` of class `C^3` at `x`,
`cubicDerivA1 y x = deriv y x - x * iteratedDeriv 2 y x + x ^ 2 * iteratedDeriv 3 y x / 2`. -/
theorem cubicDerivA1_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicDerivA1 y x = deriv y x - x * iteratedDeriv 2 y x + x ^ 2 * iteratedDeriv 3 y x / 2 :=
  (tendsto_cubicApproxA1 hy).limUnder_eq

/-- For `y` of class `C^3` at `x`, the constant coefficient `cubicDerivA0 y x` equals the
third-order Taylor intercept at `0`. -/
theorem cubicDerivA0_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicDerivA0 y x =
      y x - x * deriv y x + x ^ 2 * iteratedDeriv 2 y x / 2 -
        x ^ 3 * iteratedDeriv 3 y x / 6 :=
  (tendsto_cubicApproxA0 hy).limUnder_eq

/-- For `y` of class `C^3` at `x`, the Cubic Derivator equals the third-order Taylor polynomial
centered at `x`. -/
theorem cubicDerivator_eq {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) (t : ℝ) :
    cubicDerivator y x t =
      y x + deriv y x * (t - x) + iteratedDeriv 2 y x / 2 * (t - x) ^ 2 +
        iteratedDeriv 3 y x / 6 * (t - x) ^ 3 := by
  rw [cubicDerivator_def, cubicDerivA3_eq hy, cubicDerivA2_eq hy, cubicDerivA1_eq hy,
    cubicDerivA0_eq hy]
  ring

/-- For `y` of class `C^3` at `x`, the Cubic Derivator coincides with
`taylorWithinEval y 3 Set.univ x`. -/
theorem cubicDerivator_eq_taylorWithinEval {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) (t : ℝ) :
    cubicDerivator y x t = taylorWithinEval y 3 Set.univ x t := by
  rw [cubicDerivator_eq hy, taylorWithinEval_three_univ]

@[simp, grind =]
theorem deriv_cubicDerivator (y : ℝ → ℝ) (x t : ℝ) :
    deriv (cubicDerivator y x) t =
      3 * cubicDerivA3 y x * t ^ 2 + 2 * cubicDerivA2 y x * t + cubicDerivA1 y x :=
  deriv_cubic_aux (cubicDerivA3 y x) (cubicDerivA2 y x) (cubicDerivA1 y x) (cubicDerivA0 y x) t

@[simp, grind =]
theorem iteratedDeriv_two_cubicDerivator (y : ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 2 (cubicDerivator y x) t = 6 * cubicDerivA3 y x * t + 2 * cubicDerivA2 y x := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, iteratedDeriv_succ, iteratedDeriv_one]
  have hd :
      deriv (cubicDerivator y x) =
        fun u ↦ (3 * cubicDerivA3 y x) * u ^ 2 + (2 * cubicDerivA2 y x) * u + cubicDerivA1 y x := by
    ext u
    exact deriv_cubicDerivator y x u
  rw [hd, deriv_quad_aux]
  ring

@[simp, grind =]
theorem iteratedDeriv_three_cubicDerivator (y : ℝ → ℝ) (x t : ℝ) :
    iteratedDeriv 3 (cubicDerivator y x) t = 6 * cubicDerivA3 y x := by
  rw [show (3 : ℕ) = 2 + 1 from rfl, iteratedDeriv_succ]
  have hd :
      iteratedDeriv 2 (cubicDerivator y x) =
        fun u ↦ (6 * cubicDerivA3 y x) * u + 2 * cubicDerivA2 y x := by
    ext u
    exact iteratedDeriv_two_cubicDerivator y x u
  rw [hd, deriv_affine_aux]

/-- Zeroth-order osculation of the Cubic Derivator at the base point `x`. -/
theorem cubicDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    cubicDerivator y x x = y x := by
  rw [cubicDerivator_eq hy]
  ring

/-- First-order osculation of the Cubic Derivator at the base point `x`. -/
theorem deriv_cubicDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    deriv (cubicDerivator y x) x = deriv y x := by
  rw [deriv_cubicDerivator, cubicDerivA3_eq hy, cubicDerivA2_eq hy, cubicDerivA1_eq hy]
  ring

/-- Second-order osculation of the Cubic Derivator at the base point `x`. -/
theorem iteratedDeriv_two_cubicDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    iteratedDeriv 2 (cubicDerivator y x) x = iteratedDeriv 2 y x := by
  rw [iteratedDeriv_two_cubicDerivator, cubicDerivA3_eq hy, cubicDerivA2_eq hy]
  ring

/-- Third-order osculation of the Cubic Derivator at the base point `x`. -/
theorem iteratedDeriv_three_cubicDerivator_self {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) :
    iteratedDeriv 3 (cubicDerivator y x) x = iteratedDeriv 3 y x := by
  rw [iteratedDeriv_three_cubicDerivator, cubicDerivA3_eq hy]
  ring

/-- Difference between the Cubic Derivator and the Quadratic Derivator at `x`. -/
theorem cubicDerivator_sub_quadDerivator {y : ℝ → ℝ} {x : ℝ} (hy : ContDiffAt ℝ 3 y x) (t : ℝ) :
    cubicDerivator y x t - quadDerivator y x t = iteratedDeriv 3 y x / 6 * (t - x) ^ 3 := by
  have hy2 : ContDiffAt ℝ 2 y x := hy.of_le (by norm_num)
  rw [cubicDerivator_eq hy, quadDerivator_eq hy2]
  ring

private lemma isCubicInterpSystem_cubic (c3 c2 c1 c0 x delta : ℝ) :
    isCubicInterpSystem (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x delta c3 c2 c1 c0 := by
  rw [isCubicInterpSystem_iff]
  exact ⟨rfl, rfl, rfl, rfl⟩

/-- Exact recovery of the cubic coefficient `c3` of a cubic polynomial by `cubicDerivA3`. -/
theorem cubicDerivA3_cubic (c3 c2 c1 c0 x : ℝ) :
    cubicDerivA3 (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x = c3 := by
  rw [cubicDerivA3_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isCubicInterpSystem_iff_of_ne_zero hdelta).mp
      (isCubicInterpSystem_cubic c3 c2 c1 c0 x _)).1.symm

/-- Exact recovery of the quadratic coefficient `c2` of a cubic polynomial by `cubicDerivA2`. -/
theorem cubicDerivA2_cubic (c3 c2 c1 c0 x : ℝ) :
    cubicDerivA2 (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x = c2 := by
  rw [cubicDerivA2_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isCubicInterpSystem_iff_of_ne_zero hdelta).mp
      (isCubicInterpSystem_cubic c3 c2 c1 c0 x _)).2.1.symm

/-- Exact recovery of the linear coefficient `c1` of a cubic polynomial by `cubicDerivA1`. -/
theorem cubicDerivA1_cubic (c3 c2 c1 c0 x : ℝ) :
    cubicDerivA1 (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x = c1 := by
  rw [cubicDerivA1_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isCubicInterpSystem_iff_of_ne_zero hdelta).mp
      (isCubicInterpSystem_cubic c3 c2 c1 c0 x _)).2.2.1.symm

/-- Exact recovery of the constant coefficient `c0` of a cubic polynomial by `cubicDerivA0`. -/
theorem cubicDerivA0_cubic (c3 c2 c1 c0 x : ℝ) :
    cubicDerivA0 (fun t ↦ c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0) x = c0 := by
  rw [cubicDerivA0_def]
  exact limUnder_nhdsNE_zero_eq_of_ne_zero fun hdelta ↦
    ((isCubicInterpSystem_iff_of_ne_zero hdelta).mp
      (isCubicInterpSystem_cubic c3 c2 c1 c0 x _)).2.2.2.symm

/-- Exact reproduction of any cubic polynomial `u ↦ c3 * u^3 + c2 * u^2 + c1 * u + c0` by its
Cubic Derivator. -/
theorem cubicDerivator_cubic (c3 c2 c1 c0 x t : ℝ) :
    cubicDerivator (fun u ↦ c3 * u ^ 3 + c2 * u ^ 2 + c1 * u + c0) x t =
      c3 * t ^ 3 + c2 * t ^ 2 + c1 * t + c0 := by
  rw [cubicDerivator_def, cubicDerivA3_cubic, cubicDerivA2_cubic, cubicDerivA1_cubic,
    cubicDerivA0_cubic]

end Papers.arxiv_2601_06146
