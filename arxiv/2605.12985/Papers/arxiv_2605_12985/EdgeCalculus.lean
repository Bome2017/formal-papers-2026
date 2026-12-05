module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tommy Murphy, Kevin Tran, "An optimization
   problem for triangles", arXiv:2605.12985, https://arxiv.org/abs/2605.12985. Public domain
   dedication under CC0 1.0 (https://creativecommons.org/publicdomain/zero/1.0/), provided
   without warranties (see https://creativecommons.org/publicdomain/zero/1.0/legalcode).
   Modifications: formalized in Lean 4; no endorsement by the original authors is implied. See
   Papers/arxiv_2605_12985/README.md.
-/

public import Mathlib.Algebra.Polynomial.Roots
public import Mathlib.Analysis.Convex.Deriv
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Papers.arxiv_2605_12985.Setup

import Mathlib.Algebra.Polynomial.FieldDivision
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Topology.Algebra.Polynomial

/-!
# One-Dimensional Edge Calculus and Critical-Point Classification

This module develops the one-dimensional calculus along an edge in adapted coordinates for
Tommy Murphy and Kevin Tran, *An optimization problem for triangles* (`arXiv:2605.12985`).

## Main declarations

* `edgeDx`, `edgePhi`, `edgeLogPhi`, `edgeCubic`: the vertex-distance factor $d_x$, the edge
  distance-product $\varphi(x) = x(1 - x) d_x$, its logarithm $\phi(x) = \ln \varphi(x)$, and the
  numerator cubic polynomial characterizing critical points on $(0, 1)$.
* `hasDerivAt_edgePhi`, `deriv_edgePhi_eq_zero_iff`, `hasDerivAt_edgeLogPhi`,
  `deriv_edgeLogPhi_eq_div`, `hasDerivAt_edgeLogPhiDeriv`, `second_deriv_edgeLogPhi_le`: first and
  second derivatives of `edgePhi` and `edgeLogPhi`.
* `strictConcaveOn_edgeLogPhi_of_second_deriv_neg`, `prop_noninterior_opposite`,
  `prop_obtuse_opposite`, `prop_acute_or_right_opposite`, `prop_all_acute`: strict concavity of
  $\ln \varphi$ and uniqueness of the interior local maximum when $a \le 0$, $a \ge 1$, or
  $0 < a < 1$ with $a(1 - a) \le b^2$.
* `edgeCritPts`, `edgeLocalMaxPts`, `edgeLocalMinPts`, `edgePhi_localExtrema_dichotomy`,
  `edgePhi_two_critPts_inflection`: finiteness, disjointness, the general local-extrema dichotomy
  on $(0, 1)$, and the horizontal inflection phenomenon when there are two interior critical points.

## Source correspondence

* Section 2 (adapted-coordinate edge formula and cubic critical-point equation): `edgeDx`,
  `edgePhi`, `edgeCubic`, `hasDerivAt_edgePhi`, `deriv_edgePhi_eq_zero_iff`.
* Section 4 (logarithmic second-derivative test and uniqueness propositions): `edgeLogPhi`,
  `hasDerivAt_edgeLogPhi`, `hasDerivAt_edgeLogPhiDeriv`, `second_deriv_edgeLogPhi_le`,
  `strictConcaveOn_edgeLogPhi_of_second_deriv_neg`, `prop_obtuse_opposite`, `prop_all_acute`.
* Proof of Main Theorem (classification of interior critical points and local extrema on an edge):
  `edgeCritPts`, `edgeLocalMaxPts`, `edgeLocalMinPts`, `edgePhi_localExtrema_dichotomy`,
  `edgePhi_two_critPts_inflection`.

## Formalization Notes

None.
-/

public section

noncomputable section

open Polynomial

namespace Papers.arxiv_2605_12985

/-! ### 1D edge functions and cubic critical-point polynomial -/

/-- Distance $d_x = \sqrt{(x - a)^2 + b^2}$ from $(x, 0)$ to the opposite vertex $(a, b)$. -/
@[expose] def edgeDx (a b x : ℝ) : ℝ := √((x - a) ^ 2 + b ^ 2)

/-- Definitional unfolding of `edgeDx`. -/
theorem edgeDx_def (a b x : ℝ) : edgeDx a b x = √((x - a) ^ 2 + b ^ 2) := rfl

/-- Nonnegativity of `edgeDx a b x`. -/
theorem edgeDx_nonneg (a b x : ℝ) : 0 ≤ edgeDx a b x := Real.sqrt_nonneg _

/-- Strict positivity of `edgeDx a b x` when $b \ne 0$. -/
theorem edgeDx_pos {a b : ℝ} (hb : b ≠ 0) (x : ℝ) : 0 < edgeDx a b x := by
  rw [edgeDx_def, Real.sqrt_pos]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

/-- Nonvanishing of `edgeDx a b x` when $b \ne 0$. -/
theorem edgeDx_ne_zero {a b : ℝ} (hb : b ≠ 0) (x : ℝ) : edgeDx a b x ≠ 0 :=
  (edgeDx_pos hb x).ne'

/-- Squared vertex distance $(d_x)^2 = (x - a)^2 + b^2$. -/
theorem edgeDx_sq (a b x : ℝ) : (edgeDx a b x) ^ 2 = (x - a) ^ 2 + b ^ 2 :=
  Real.sq_sqrt (by positivity)

/-- Continuity of $x \mapsto d_x$ on $\mathbb{R}$. -/
theorem continuous_edgeDx (a b : ℝ) : Continuous (edgeDx a b) := by unfold edgeDx; fun_prop

/-- One-dimensional edge distance product $\varphi(x) = x(1 - x) d_x$. -/
@[expose] def edgePhi (a b x : ℝ) : ℝ := x * (1 - x) * edgeDx a b x

/-- Definitional unfolding of `edgePhi`. -/
theorem edgePhi_def (a b x : ℝ) : edgePhi a b x = x * (1 - x) * edgeDx a b x := rfl

/-- Agreement of `edgePhi a b x` with `coordPhi a b x 0` for $x \in [0, 1]$. -/
theorem edgePhi_eq_coordPhi_zero (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) :
    edgePhi a b x = coordPhi a b x 0 :=
  (coordPhi_zero_of_mem_Icc a b hx).symm

/-- Continuity of $x \mapsto \varphi(x)$ on $\mathbb{R}$. -/
theorem continuous_edgePhi (a b : ℝ) : Continuous (edgePhi a b) := by
  unfold edgePhi edgeDx; fun_prop

/-- Strict positivity of `edgePhi a b x` on $(0, 1)$ when $b \ne 0$. -/
theorem edgePhi_pos {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    0 < edgePhi a b x :=
  mul_pos (mul_pos hx.1 (sub_pos.mpr hx.2)) (edgeDx_pos hb x)

/-- Nonvanishing of `edgePhi a b x` on $(0, 1)$ when $b \ne 0$. -/
theorem edgePhi_ne_zero {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    edgePhi a b x ≠ 0 :=
  (edgePhi_pos hb hx).ne'

/-- Nonnegativity of `edgePhi a b x` on $[0, 1]$. -/
theorem edgePhi_nonneg (a b : ℝ) {x : ℝ} (hx : x ∈ Set.Icc (0 : ℝ) 1) : 0 ≤ edgePhi a b x :=
  mul_nonneg (mul_nonneg hx.1 (sub_nonneg.mpr hx.2)) (edgeDx_nonneg a b x)

/-- Endpoint vanishing of `edgePhi a b` at $x = 0$. -/
@[simp] theorem edgePhi_zero (a b : ℝ) : edgePhi a b 0 = 0 := by simp [edgePhi_def]

/-- Endpoint vanishing of `edgePhi a b` at $x = 1$. -/
@[simp] theorem edgePhi_one (a b : ℝ) : edgePhi a b 1 = 0 := by simp [edgePhi_def]

/-- Reflection symmetry of `edgePhi` under $a \mapsto 1 - a$ and $x \mapsto 1 - x$. -/
theorem edgePhi_reflection (a b x : ℝ) : edgePhi a b x = edgePhi (1 - a) b (1 - x) := by
  rw [edgePhi_def, edgePhi_def, edgeDx_def, edgeDx_def]
  have hsq : ((1 - x) - (1 - a)) ^ 2 = (x - a) ^ 2 := by ring
  rw [hsq]; ring

/-- Logarithmic edge objective $\phi(x) = \ln \varphi(x)$. -/
@[expose] def edgeLogPhi (a b x : ℝ) : ℝ := Real.log (edgePhi a b x)

/-- Definitional unfolding of `edgeLogPhi`. -/
theorem edgeLogPhi_def (a b x : ℝ) : edgeLogPhi a b x = Real.log (edgePhi a b x) := rfl

/-- Continuity of `edgeLogPhi a b` on $(0, 1)$ when $b \ne 0$. -/
theorem continuousOn_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) :
    ContinuousOn (edgeLogPhi a b) (Set.Ioo (0 : ℝ) 1) :=
  (continuous_edgePhi a b).continuousOn.log fun _ hx => edgePhi_ne_zero hb hx

/-- Expansion of `edgeLogPhi a b x` as a sum of logarithms on $(0, 1)$ when $b \ne 0$. -/
theorem edgeLogPhi_eq_sum {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    edgeLogPhi a b x =
      Real.log x + Real.log (1 - x) + (1 / 2 : ℝ) * Real.log ((x - a) ^ 2 + b ^ 2) := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd : edgeDx a b x ≠ 0 := edgeDx_ne_zero hb x
  rw [edgeLogPhi_def, edgePhi_def, Real.log_mul (mul_ne_zero hx0 h1x) hd, Real.log_mul hx0 h1x,
    edgeDx_def, Real.log_sqrt (by positivity)]
  ring

/-- Cubic numerator polynomial whose roots give the critical points of `edgePhi a b`. -/
@[expose] def edgeCubic (a b : ℝ) : Polynomial ℝ :=
  C (-3) * X ^ 3 + C (5 * a + 2) * X ^ 2 +
    C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X + C (a ^ 2 + b ^ 2)

/-- Definitional unfolding of `edgeCubic`. -/
theorem edgeCubic_def (a b : ℝ) : edgeCubic a b =
    C (-3) * X ^ 3 + C (5 * a + 2) * X ^ 2 +
      C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X + C (a ^ 2 + b ^ 2) := rfl

/-- Factored evaluation formula for `edgeCubic a b` at any $x \in \mathbb{R}$. -/
theorem eval_edgeCubic (a b x : ℝ) :
    (edgeCubic a b).eval x = (1 - 2 * x) * ((x - a) ^ 2 + b ^ 2) - x * (x - 1) * (x - a) := by
  simp only [edgeCubic, eval_add, eval_mul, eval_C, eval_pow, eval_X]; ring

private theorem edgeCubic_split (a b : ℝ) :
    edgeCubic a b = C (-3) * X ^ 3 +
      (C (5 * a + 2) * X ^ 2 + C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X + C (a ^ 2 + b ^ 2)) := by
  simp only [edgeCubic]; ring

private theorem degree_edgeCubic_tail_lt (a b : ℝ) :
    (C (5 * a + 2) * X ^ 2 + C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X +
      C (a ^ 2 + b ^ 2)).degree < (C (-3 : ℝ) * X ^ 3).degree := by
  rw [degree_C_mul_X_pow 3 (by norm_num : (-3 : ℝ) ≠ 0)]
  have h2 : (C (5 * a + 2) * X ^ 2).degree ≤ (2 : WithBot ℕ) := degree_C_mul_X_pow_le 2 _
  have h1 : (C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X).degree ≤ (1 : WithBot ℕ) :=
    degree_C_mul_X_le _
  have h12 : (C (5 * a + 2) * X ^ 2 +
      C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X).degree ≤ (2 : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le h2 (h1.trans (by decide)))
  have h123 : (C (5 * a + 2) * X ^ 2 + C (-(2 * a ^ 2 + 2 * b ^ 2 + 3 * a)) * X +
      C (a ^ 2 + b ^ 2)).degree ≤ (2 : WithBot ℕ) :=
    (degree_add_le _ _).trans (max_le h12 (degree_C_le.trans (by decide)))
  exact h123.trans_lt (by decide)

/-- Exact degree $3$ of the polynomial `edgeCubic a b`. -/
theorem natDegree_edgeCubic (a b : ℝ) : (edgeCubic a b).natDegree = 3 := by
  rw [edgeCubic_split, natDegree_add_eq_left_of_degree_lt (degree_edgeCubic_tail_lt a b)]
  exact natDegree_C_mul_X_pow 3 (-3) (by norm_num)

/-- Leading coefficient $-3$ of the polynomial `edgeCubic a b`. -/
theorem leadingCoeff_edgeCubic (a b : ℝ) : (edgeCubic a b).leadingCoeff = -3 := by
  rw [edgeCubic_split, leadingCoeff_add_of_degree_lt' (degree_edgeCubic_tail_lt a b),
    leadingCoeff_C_mul_X_pow]

/-- The cubic polynomial `edgeCubic a b` is nonzero for all $a, b \in \mathbb{R}$. -/
theorem edgeCubic_ne_zero (a b : ℝ) : edgeCubic a b ≠ 0 := fun h => by
  have hd := congrArg Polynomial.natDegree h
  rw [natDegree_edgeCubic, natDegree_zero] at hd; omega

/-- Value of `edgeCubic a b` at $x = 0$. -/
theorem eval_edgeCubic_zero (a b : ℝ) : (edgeCubic a b).eval 0 = a ^ 2 + b ^ 2 := by
  rw [eval_edgeCubic]; ring

/-- Strict positivity of `(edgeCubic a b).eval 0` when $b \ne 0$. -/
theorem eval_edgeCubic_zero_pos {a b : ℝ} (hb : b ≠ 0) : 0 < (edgeCubic a b).eval 0 := by
  rw [eval_edgeCubic_zero]
  exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)

/-- Value of `edgeCubic a b` at $x = 1$. -/
theorem eval_edgeCubic_one (a b : ℝ) : (edgeCubic a b).eval 1 = -((1 - a) ^ 2 + b ^ 2) := by
  rw [eval_edgeCubic]; ring

/-- Strict negativity of `(edgeCubic a b).eval 1` when $b \ne 0$. -/
theorem eval_edgeCubic_one_neg {a b : ℝ} (hb : b ≠ 0) : (edgeCubic a b).eval 1 < 0 := by
  rw [eval_edgeCubic_one]
  exact neg_lt_zero.mpr (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb))

/-- Antisymmetry of `edgeCubic` under $a \mapsto 1 - a$ and $x \mapsto 1 - x$. -/
theorem eval_edgeCubic_reflection (a b x : ℝ) :
    (edgeCubic a b).eval x = -(edgeCubic (1 - a) b).eval (1 - x) := by
  rw [eval_edgeCubic, eval_edgeCubic]; ring

/-- Strict positivity of `(edgeCubic a b).eval x` for $x \le 0$ when $0 \le a \le 1$ and
$b \ne 0$. -/
theorem eval_edgeCubic_pos_of_nonpos {a b : ℝ} (hb : b ≠ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : ℝ} (hx : x ≤ 0) : 0 < (edgeCubic a b).eval x := by
  rw [eval_edgeCubic]
  have h1 : 0 < (1 - 2 * x) * ((x - a) ^ 2 + b ^ 2) :=
    mul_pos (by linarith) (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb))
  have hax : 0 ≤ a - x := by
    rw [show a - x = (-x) * (1 - a) + (1 - x) * a by ring]
    exact add_nonneg (mul_nonneg (neg_nonneg.mpr hx) (sub_nonneg.mpr ha1))
      (mul_nonneg (by linarith) ha0)
  have h2 : 0 ≤ -(x * (x - 1) * (x - a)) := by
    rw [show -(x * (x - 1) * (x - a)) = (-x) * (1 - x) * (a - x) by ring]
    exact mul_nonneg (mul_nonneg (neg_nonneg.mpr hx) (by linarith)) hax
  linarith

/-- Strict negativity of `(edgeCubic a b).eval x` for $x \ge 1$ when $0 \le a \le 1$ and
$b \ne 0$. -/
theorem eval_edgeCubic_neg_of_one_le {a b : ℝ} (hb : b ≠ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    {x : ℝ} (hx : 1 ≤ x) : (edgeCubic a b).eval x < 0 := by
  rw [eval_edgeCubic_reflection]
  exact neg_lt_zero.mpr (eval_edgeCubic_pos_of_nonpos hb (sub_nonneg.mpr ha1)
    (sub_le_self 1 ha0) (sub_nonpos.mpr hx))

/-! ### First and second derivatives of `edgePhi` and `edgeLogPhi` -/

private theorem hasDerivAt_edgeDx {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (edgeDx a b) ((2 * (x - a) ^ (2 - 1) * 1) / (2 * √((x - a) ^ 2 + b ^ 2))) x := by
  have hrad : HasDerivAt (fun t : ℝ => (t - a) ^ 2 + b ^ 2) (2 * (x - a) ^ (2 - 1) * 1) x :=
    (((hasDerivAt_id x).sub_const a).pow 2).add_const (b ^ 2)
  have hrad_ne : (x - a) ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)).ne'
  change HasDerivAt (fun t => √((t - a) ^ 2 + b ^ 2)) _ x
  exact hrad.sqrt hrad_ne

/-- First derivative of `edgePhi a b` at any $x \in \mathbb{R}$ when $b \ne 0$, given by the
cubic numerator divided by $d_x$. -/
theorem hasDerivAt_edgePhi {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    HasDerivAt (edgePhi a b) ((edgeCubic a b).eval x / edgeDx a b x) x := by
  have hpoly : HasDerivAt (fun t : ℝ => t * (1 - t)) (1 * (1 - x) + x * (0 - 1)) x :=
    (hasDerivAt_id x).fun_mul ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id x))
  have hprod : HasDerivAt (fun t => t * (1 - t) * edgeDx a b t)
      ((1 * (1 - x) + x * (0 - 1)) * edgeDx a b x + (x * (1 - x)) *
        ((2 * (x - a) ^ (2 - 1) * 1) / (2 * √((x - a) ^ 2 + b ^ 2)))) x :=
    hpoly.fun_mul (hasDerivAt_edgeDx hb x)
  change HasDerivAt (fun t => t * (1 - t) * edgeDx a b t) _ x
  refine hprod.congr_deriv ?_
  have hd_ne : edgeDx a b x ≠ 0 := edgeDx_ne_zero hb x
  have hsq : (edgeDx a b x) ^ 2 = (x - a) ^ 2 + b ^ 2 := edgeDx_sq a b x
  rw [eval_edgeCubic, ← edgeDx_def]
  field_simp [hd_ne]
  rw [hsq]; ring

/-- Differentiability of `edgePhi a b` on $\mathbb{R}$ when $b \ne 0$. -/
theorem differentiable_edgePhi {a b : ℝ} (hb : b ≠ 0) : Differentiable ℝ (edgePhi a b) :=
  fun x => (hasDerivAt_edgePhi hb x).differentiableAt

/-- Formula for `deriv (edgePhi a b) x` at any $x \in \mathbb{R}$ when $b \ne 0$. -/
theorem deriv_edgePhi {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    deriv (edgePhi a b) x = (edgeCubic a b).eval x / edgeDx a b x :=
  (hasDerivAt_edgePhi hb x).deriv

/-- Critical-point equation $\varphi'(x) = 0$ expressed as $(1 - 2x) d_x^2 = x(x - 1)(x - a)$
when $b \ne 0$. -/
theorem deriv_edgePhi_eq_zero_iff {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    deriv (edgePhi a b) x = 0 ↔ (1 - 2 * x) * (edgeDx a b x) ^ 2 = x * (x - 1) * (x - a) := by
  rw [deriv_edgePhi hb x, div_eq_zero_iff, or_iff_left (edgeDx_ne_zero hb x),
    eval_edgeCubic, edgeDx_sq, sub_eq_zero]

/-- Equivalence between critical points of `edgePhi a b` and roots of `edgeCubic a b` when
$b \ne 0$. -/
theorem deriv_edgePhi_eq_zero_iff_eval {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    deriv (edgePhi a b) x = 0 ↔ (edgeCubic a b).eval x = 0 := by
  rw [deriv_edgePhi hb x, div_eq_zero_iff, or_iff_left (edgeDx_ne_zero hb x)]

/-- Equivalence between `0 < deriv (edgePhi a b) x` and `0 < (edgeCubic a b).eval x` when
$b \ne 0$. -/
theorem deriv_edgePhi_pos_iff {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    0 < deriv (edgePhi a b) x ↔ 0 < (edgeCubic a b).eval x := by
  rw [deriv_edgePhi hb x, div_pos_iff_of_pos_right (edgeDx_pos hb x)]

/-- Equivalence between `deriv (edgePhi a b) x < 0` and `(edgeCubic a b).eval x < 0` when
$b \ne 0$. -/
theorem deriv_edgePhi_neg_iff {a b : ℝ} (hb : b ≠ 0) (x : ℝ) :
    deriv (edgePhi a b) x < 0 ↔ (edgeCubic a b).eval x < 0 := by
  rw [deriv_edgePhi hb x, div_lt_iff₀ (edgeDx_pos hb x), zero_mul]

/-- First derivative of `edgeLogPhi a b` on $(0, 1)$ when $b \ne 0$. -/
theorem hasDerivAt_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (edgeLogPhi a b)
      (1 / x - 1 / (1 - x) + (x - a) / ((x - a) ^ 2 + b ^ 2)) x := by
  have hlog : HasDerivAt (fun t => Real.log (edgePhi a b t))
      (((edgeCubic a b).eval x / edgeDx a b x) / edgePhi a b x) x :=
    (hasDerivAt_edgePhi hb x).log (edgePhi_ne_zero hb hx)
  change HasDerivAt (fun t => Real.log (edgePhi a b t)) _ x
  refine hlog.congr_deriv ?_
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hd_ne : edgeDx a b x ≠ 0 := edgeDx_ne_zero hb x
  have hden : (x - a) ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)).ne'
  rw [edgePhi_def, eval_edgeCubic]
  field_simp [hx0, h1x, hd_ne, hden]
  rw [edgeDx_sq]; ring

/-- Explicit formula for `deriv (edgeLogPhi a b) x` on $(0, 1)$ when $b \ne 0$. -/
theorem deriv_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (edgeLogPhi a b) x = 1 / x - 1 / (1 - x) + (x - a) / ((x - a) ^ 2 + b ^ 2) :=
  (hasDerivAt_edgeLogPhi hb hx).deriv

/-- Logarithmic derivative identity $\phi'(x) = \varphi'(x) / \varphi(x)$ on $(0, 1)$ when
$b \ne 0$. -/
theorem deriv_edgeLogPhi_eq_div {a b : ℝ} (hb : b ≠ 0) {x : ℝ} (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    deriv (edgeLogPhi a b) x = deriv (edgePhi a b) x / edgePhi a b x := by
  have hlog : HasDerivAt (fun t => Real.log (edgePhi a b t))
      (deriv (edgePhi a b) x / edgePhi a b x) x := by
    rw [deriv_edgePhi hb x]
    exact (hasDerivAt_edgePhi hb x).log (edgePhi_ne_zero hb hx)
  exact hlog.deriv

/-- Differentiability of `edgeLogPhi a b` at any $x \in (0, 1)$ when $b \ne 0$. -/
theorem differentiableAt_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) : DifferentiableAt ℝ (edgeLogPhi a b) x :=
  (hasDerivAt_edgeLogPhi hb hx).differentiableAt

/-- Derivative of the closed-form formula for $\phi'(x)$ at $x \in (0, 1)$ when $b \ne 0$. -/
theorem hasDerivAt_edgeLogPhiDeriv {a b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (fun t : ℝ => 1 / t - 1 / (1 - t) + (t - a) / ((t - a) ^ 2 + b ^ 2))
      ((b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 - (1 / x ^ 2 + 1 / (1 - x) ^ 2)) x := by
  have hx0 : x ≠ 0 := hx.1.ne'
  have h1x : 1 - x ≠ 0 := (sub_pos.mpr hx.2).ne'
  have hden : (x - a) ^ 2 + b ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)).ne'
  have h1 : HasDerivAt (fun t : ℝ => 1 / t) (-1 / x ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div (hasDerivAt_id x) hx0).congr_deriv
      (by simp only [id_eq]; ring)
  have h2 : HasDerivAt (fun t : ℝ => 1 / (1 - t)) (1 / (1 - x) ^ 2) x :=
    ((hasDerivAt_const x (1 : ℝ)).fun_div
      ((hasDerivAt_const x 1).fun_sub (hasDerivAt_id x)) h1x).congr_deriv
      (by simp only [id_eq]; ring)
  have h3 : HasDerivAt (fun t : ℝ => (t - a) / ((t - a) ^ 2 + b ^ 2))
      ((b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2) x :=
    (((hasDerivAt_id x).sub_const a).fun_div
      ((((hasDerivAt_id x).sub_const a).pow 2).add_const (b ^ 2)) hden).congr_deriv
        (by simp only [id_eq, Pi.pow_apply, Nat.add_one_sub_one, pow_one, mul_one]; ring)
  exact ((h1.fun_sub h2).fun_add h3).congr_deriv (by ring)

/-- Derivative of `deriv (edgeLogPhi a b)` at $x \in (0, 1)$ when $b \ne 0$. -/
theorem hasDerivAt_deriv_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    HasDerivAt (deriv (edgeLogPhi a b))
      ((b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 - (1 / x ^ 2 + 1 / (1 - x) ^ 2)) x := by
  have heq : deriv (edgeLogPhi a b) =ᶠ[nhds x]
      (fun t : ℝ => 1 / t - 1 / (1 - t) + (t - a) / ((t - a) ^ 2 + b ^ 2)) :=
    Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hx) fun _ ht => deriv_edgeLogPhi hb ht
  exact (hasDerivAt_edgeLogPhiDeriv hb hx).congr_of_eventuallyEq heq

/-- Second derivative formula for `edgeLogPhi a b` on $(0, 1)$ when $b \ne 0$. -/
theorem second_deriv_edgeLogPhi {a b : ℝ} (hb : b ≠ 0) {x : ℝ}
    (hx : x ∈ Set.Ioo (0 : ℝ) 1) :
    (deriv^[2] (edgeLogPhi a b)) x =
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 - (1 / x ^ 2 + 1 / (1 - x) ^ 2) :=
  (hasDerivAt_deriv_edgeLogPhi hb hx).deriv

/-- Strict upper bound on the algebraic second-derivative expression for `edgeLogPhi` whenever
$x \ne a$. -/
theorem second_deriv_edgeLogPhi_lt {a b x : ℝ} (hxa : x ≠ a) :
    (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 - (1 / x ^ 2 + 1 / (1 - x) ^ 2) <
      1 / ((x - a) ^ 2 + b ^ 2) - (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
  have hpos : 0 < (x - a) ^ 2 + b ^ 2 :=
    add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero (sub_ne_zero.mpr hxa)) (sq_nonneg _)
  have hdiff : 1 / ((x - a) ^ 2 + b ^ 2) -
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 =
      2 * (x - a) ^ 2 / ((x - a) ^ 2 + b ^ 2) ^ 2 := by
    rw [div_sub_div _ _ hpos.ne' (pow_ne_zero 2 hpos.ne'),
      div_eq_div_iff (mul_ne_zero hpos.ne' (pow_ne_zero 2 hpos.ne')) (pow_ne_zero 2 hpos.ne')]
    ring
  have hlt : (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 < 1 / ((x - a) ^ 2 + b ^ 2) := by
    rw [← sub_pos, hdiff]; exact div_pos (by positivity) (pow_pos hpos 2)
  linarith

/-- Nonstrict upper bound on the algebraic second-derivative expression for `edgeLogPhi` for all
$a, b, x \in \mathbb{R}$. -/
theorem second_deriv_edgeLogPhi_le (a b x : ℝ) :
    (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 - (1 / x ^ 2 + 1 / (1 - x) ^ 2) ≤
      1 / ((x - a) ^ 2 + b ^ 2) - (1 / x ^ 2 + 1 / (1 - x) ^ 2) := by
  by_cases hxa : x = a
  · subst hxa
    have h : (b ^ 2 - (x - x) ^ 2) / ((x - x) ^ 2 + b ^ 2) ^ 2 = 1 / ((x - x) ^ 2 + b ^ 2) := by
      simp only [sub_self, zero_pow two_ne_zero, sub_zero, zero_add]
      by_cases hb : b = 0
      · simp [hb]
      · rw [div_eq_div_iff (pow_ne_zero 2 (pow_ne_zero 2 hb)) (pow_ne_zero 2 hb)]; ring
    linarith
  · exact (second_deriv_edgeLogPhi_lt hxa).le

/-! ### Monotonicity, interior maxima, and local-extremum helpers -/

private theorem strictMonoOn_Icc_union {f : ℝ → ℝ} {u v w : ℝ}
    (h1 : StrictMonoOn f (Set.Icc u v)) (h2 : StrictMonoOn f (Set.Icc v w))
    (huv : u ≤ v) (hvw : v ≤ w) : StrictMonoOn f (Set.Icc u w) := by
  intro x hx y hy hxy
  rcases le_or_gt y v with hyv | hvy
  · exact h1 ⟨hx.1, hxy.le.trans hyv⟩ ⟨hx.1.trans hxy.le, hyv⟩ hxy
  · rcases le_or_gt v x with hvx | hxv
    · exact h2 ⟨hvx, hxy.le.trans hy.2⟩ ⟨hvx.trans hxy.le, hy.2⟩ hxy
    · exact (h1 ⟨hx.1, hxv.le⟩ ⟨huv, le_rfl⟩ hxv).trans (h2 ⟨le_rfl, hvw⟩ ⟨hvy.le, hy.2⟩ hvy)

private theorem strictAntiOn_Icc_union {f : ℝ → ℝ} {u v w : ℝ}
    (h1 : StrictAntiOn f (Set.Icc u v)) (h2 : StrictAntiOn f (Set.Icc v w))
    (huv : u ≤ v) (hvw : v ≤ w) : StrictAntiOn f (Set.Icc u w) := by
  simpa only [neg_neg] using (strictMonoOn_Icc_union h1.neg h2.neg huv hvw).neg

private theorem not_isLocalMinOn_of_strictMonoOn_left {f : ℝ → ℝ} {u v x : ℝ}
    (hm : StrictMonoOn f (Set.Icc u v)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hux : u < x) (hxv : x ≤ v) : ¬IsLocalMinOn f (Set.Ioo (0 : ℝ) 1) x := by
  intro hmin
  rw [IsLocalMinOn, IsMinFilter, Filter.eventually_iff, nhdsWithin,
    Filter.mem_inf_principal, Metric.mem_nhds_iff] at hmin
  obtain ⟨δ, hδ, hball⟩ := hmin
  set d := min (δ / 2) ((x - u) / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hux))
  set z := x - d
  have hzu : u < z := by dsimp [z, d]; linarith [min_le_right (δ / 2) ((x - u) / 2)]
  have hzx : z < x := sub_lt_self x hd_pos
  have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.trans_lt hzu, hzx.trans_le (hxv.trans hv)⟩
  have hz_ball : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (sub_pos.mpr hzx)]
    dsimp [z, d]; linarith [min_le_left (δ / 2) ((x - u) / 2)]
  exact (hm ⟨hzu.le, hzx.le.trans hxv⟩ ⟨hux.le, hxv⟩ hzx).not_ge (hball hz_ball hz_mem)

private theorem not_isLocalMaxOn_of_strictMonoOn_right {f : ℝ → ℝ} {u v x : ℝ}
    (hm : StrictMonoOn f (Set.Icc u v)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hux : u ≤ x) (hxv : x < v) : ¬IsLocalMaxOn f (Set.Ioo (0 : ℝ) 1) x := by
  intro hmax
  rw [IsLocalMaxOn, IsMaxFilter, Filter.eventually_iff, nhdsWithin,
    Filter.mem_inf_principal, Metric.mem_nhds_iff] at hmax
  obtain ⟨δ, hδ, hball⟩ := hmax
  set d := min (δ / 2) ((v - x) / 2)
  have hd_pos : 0 < d := lt_min (half_pos hδ) (half_pos (sub_pos.mpr hxv))
  set z := x + d
  have hxz : x < z := lt_add_of_pos_right x hd_pos
  have hzv : z < v := by dsimp [z, d]; linarith [min_le_right (δ / 2) ((v - x) / 2)]
  have hz_mem : z ∈ Set.Ioo (0 : ℝ) 1 := ⟨hu.trans_lt (hux.trans_lt hxz), hzv.trans_le hv⟩
  have hz_ball : z ∈ Metric.ball x δ := by
    rw [Metric.mem_ball, Real.dist_eq, abs_of_pos (sub_pos.mpr hxz)]
    dsimp [z, d]; linarith [min_le_left (δ / 2) ((v - x) / 2)]
  exact (hm ⟨hux, hxv.le⟩ ⟨hux.trans hxz.le, hzv.le⟩ hxz).not_ge (hball hz_ball hz_mem)

private theorem not_isLocalMaxOn_of_strictAntiOn_left {f : ℝ → ℝ} {u v x : ℝ}
    (ha : StrictAntiOn f (Set.Icc u v)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hux : u < x) (hxv : x ≤ v) : ¬IsLocalMaxOn f (Set.Ioo (0 : ℝ) 1) x :=
  fun h => not_isLocalMinOn_of_strictMonoOn_left ha.neg hu hv hux hxv h.neg

private theorem not_isLocalMinOn_of_strictAntiOn_right {f : ℝ → ℝ} {u v x : ℝ}
    (ha : StrictAntiOn f (Set.Icc u v)) (hu : 0 ≤ u) (hv : v ≤ 1)
    (hux : u ≤ x) (hxv : x < v) : ¬IsLocalMinOn f (Set.Ioo (0 : ℝ) 1) x :=
  fun h => not_isLocalMaxOn_of_strictMonoOn_right ha.neg hu hv hux hxv h.neg

private theorem isLocalMaxOn_of_strictMonoOn_strictAntiOn {f : ℝ → ℝ} {u x v : ℝ}
    (hm : StrictMonoOn f (Set.Icc u x)) (ha : StrictAntiOn f (Set.Icc x v))
    (hux : u < x) (hxv : x < v) : IsLocalMaxOn f (Set.Ioo (0 : ℝ) 1) x := by
  have hmem : Set.Ioo u v ∈ nhdsWithin x (Set.Ioo (0 : ℝ) 1) :=
    nhdsWithin_le_nhds (isOpen_Ioo.mem_nhds ⟨hux, hxv⟩)
  refine Filter.Eventually.mono hmem fun y hy => ?_
  rcases le_or_gt y x with hyx | hxy
  · exact hm.monotoneOn ⟨hy.1.le, hyx⟩ ⟨hux.le, le_rfl⟩ hyx
  · exact ha.antitoneOn ⟨le_rfl, hxv.le⟩ ⟨hxy.le, hy.2.le⟩ hxy.le

private theorem isLocalMinOn_of_strictAntiOn_strictMonoOn {f : ℝ → ℝ} {u x v : ℝ}
    (ha : StrictAntiOn f (Set.Icc u x)) (hm : StrictMonoOn f (Set.Icc x v))
    (hux : u < x) (hxv : x < v) : IsLocalMinOn f (Set.Ioo (0 : ℝ) 1) x := by
  simpa only [neg_neg] using
    (isLocalMaxOn_of_strictMonoOn_strictAntiOn ha.neg hm.neg hux hxv).neg

private theorem strictMonoOn_edgePhi_of_eval_pos {a b u v : ℝ} (hb : b ≠ 0)
    (hpos : ∀ x ∈ Set.Ioo u v, 0 < (edgeCubic a b).eval x) :
    StrictMonoOn (edgePhi a b) (Set.Icc u v) := by
  refine strictMonoOn_of_deriv_pos (convex_Icc u v) (continuous_edgePhi a b).continuousOn ?_
  intro x hx; rw [interior_Icc] at hx
  exact (deriv_edgePhi_pos_iff hb x).mpr (hpos x hx)

private theorem strictAntiOn_edgePhi_of_eval_neg {a b u v : ℝ} (hb : b ≠ 0)
    (hneg : ∀ x ∈ Set.Ioo u v, (edgeCubic a b).eval x < 0) :
    StrictAntiOn (edgePhi a b) (Set.Icc u v) := by
  refine strictAntiOn_of_deriv_neg (convex_Icc u v) (continuous_edgePhi a b).continuousOn ?_
  intro x hx; rw [interior_Icc] at hx
  exact (deriv_edgePhi_neg_iff hb x).mpr (hneg x hx)

private theorem extrema_sets_of_mono_anti {a b x₀ : ℝ} (hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1)
    (hm : StrictMonoOn (edgePhi a b) (Set.Icc 0 x₀))
    (ha : StrictAntiOn (edgePhi a b) (Set.Icc x₀ 1)) :
    {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ := by
  constructor
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_singleton_iff]
    constructor
    · rintro ⟨hx, hmax⟩
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · exact absurd hmax (not_isLocalMaxOn_of_strictMonoOn_right hm le_rfl hx₀.2.le hx.1.le hlt)
      · rfl
      · exact absurd hmax (not_isLocalMaxOn_of_strictAntiOn_left ha hx₀.1.le le_rfl hgt hx.2.le)
    · rintro rfl; exact ⟨hx₀, isLocalMaxOn_of_strictMonoOn_strictAntiOn hm ha hx₀.1 hx₀.2⟩
  · ext x; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
    rintro ⟨hx, hmin⟩
    rcases le_or_gt x x₀ with hle | hgt
    · exact not_isLocalMinOn_of_strictMonoOn_left hm le_rfl hx₀.2.le hx.1 hle hmin
    · exact not_isLocalMinOn_of_strictAntiOn_right ha hx₀.1.le le_rfl hgt.le hx.2 hmin

private theorem exists_isMaxOn_edgePhi_Ioo {a b : ℝ} (hb : b ≠ 0) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      IsMaxOn (edgePhi a b) (Set.Icc 0 1) x₀ ∧ deriv (edgePhi a b) x₀ = 0 := by
  obtain ⟨x₀, hx₀_icc, hmax⟩ := isCompact_Icc.exists_isMaxOn
    ⟨(0 : ℝ), Set.left_mem_Icc.mpr zero_le_one⟩ (continuous_edgePhi a b).continuousOn
  have hmid : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos : 0 < edgePhi a b (1 / 2) := edgePhi_pos hb ⟨by norm_num, by norm_num⟩
  have hle : edgePhi a b (1 / 2) ≤ edgePhi a b x₀ := hmax hmid
  have hx₀_ne0 : x₀ ≠ 0 := fun h0 => by rw [h0, edgePhi_zero] at hle; linarith
  have hx₀_ne1 : x₀ ≠ 1 := fun h1 => by rw [h1, edgePhi_one] at hle; linarith
  have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨lt_of_le_of_ne hx₀_icc.1 hx₀_ne0.symm, lt_of_le_of_ne hx₀_icc.2 hx₀_ne1⟩
  have hloc : IsLocalMax (edgePhi a b) x₀ :=
    hmax.isLocalMaxOn.isLocalMax (Icc_mem_nhds hx₀.1 hx₀.2)
  exact ⟨x₀, hx₀, hmax, hloc.deriv_eq_zero⟩

/-! ### Uniqueness from strict concavity of `edgeLogPhi` and Propositions 4.1 & 4.2 -/

/-- Strict concavity of `edgeLogPhi a b` on $(0, 1)$ whenever $b \ne 0$ and the second
derivative expression is strictly negative on $(0, 1)$. -/
theorem strictConcaveOn_edgeLogPhi_of_second_deriv_neg {a b : ℝ} (hb : b ≠ 0)
    (h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0) :
    StrictConcaveOn ℝ (Set.Ioo (0 : ℝ) 1) (edgeLogPhi a b) := by
  refine strictConcaveOn_of_deriv2_neg' (convex_Ioo 0 1) (continuousOn_edgeLogPhi hb) ?_
  intro x hx; rw [second_deriv_edgeLogPhi hb hx]; exact h2 x hx

/-- Uniqueness of the interior critical point and local maximum on $(0, 1)$ (with strict
monotonicity on $[0, x_0]$ and $[x_0, 1]$, global maximum on $[0, 1]$, and no interior local minima)
whenever $b \ne 0$ and the second derivative of `edgeLogPhi a b` is strictly negative on
$(0, 1)$. -/
theorem edgePhi_extrema_of_second_deriv_neg {a b : ℝ} (hb : b ≠ 0)
    (h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
      StrictMonoOn (edgePhi a b) (Set.Icc 0 x₀) ∧
      StrictAntiOn (edgePhi a b) (Set.Icc x₀ 1) ∧
      IsMaxOn (edgePhi a b) (Set.Icc 0 1) x₀ ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ := by
  have hconc := strictConcaveOn_edgeLogPhi_of_second_deriv_neg hb h2
  have hanti : StrictAntiOn (deriv (edgeLogPhi a b)) (Set.Ioo (0 : ℝ) 1) :=
    hconc.strictAntiOn_deriv fun x hx => differentiableAt_edgeLogPhi hb hx
  obtain ⟨x₀, hx₀, hmax, hderiv0⟩ := exists_isMaxOn_edgePhi_Ioo hb
  have hlog0 : deriv (edgeLogPhi a b) x₀ = 0 := by
    rw [deriv_edgeLogPhi_eq_div hb hx₀, hderiv0, zero_div]
  have huniq : ∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀ := by
    intro x hx; constructor
    · intro hdx
      have hlx : deriv (edgeLogPhi a b) x = 0 := by
        rw [deriv_edgeLogPhi_eq_div hb hx, hdx, zero_div]
      rcases lt_trichotomy x x₀ with hlt | rfl | hgt
      · exact absurd (hlx.trans hlog0.symm) (hanti hx hx₀ hlt).ne'
      · rfl
      · exact absurd (hlx.trans hlog0.symm) (hanti hx₀ hx hgt).ne
    · rintro rfl; exact hderiv0
  have hm : StrictMonoOn (edgePhi a b) (Set.Icc 0 x₀) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc 0 x₀) (continuous_edgePhi a b).continuousOn ?_
    intro x hx; rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx.1, hx.2.trans hx₀.2⟩
    have hlpos : 0 < deriv (edgeLogPhi a b) x := by
      simpa only [hlog0] using hanti hx_ioo hx₀ hx.2
    rw [deriv_edgeLogPhi_eq_div hb hx_ioo] at hlpos
    exact (div_pos_iff_of_pos_right (edgePhi_pos hb hx_ioo)).mp hlpos
  have ha : StrictAntiOn (edgePhi a b) (Set.Icc x₀ 1) := by
    refine strictAntiOn_of_deriv_neg (convex_Icc x₀ 1) (continuous_edgePhi a b).continuousOn ?_
    intro x hx; rw [interior_Icc] at hx
    have hx_ioo : x ∈ Set.Ioo (0 : ℝ) 1 := ⟨hx₀.1.trans hx.1, hx.2⟩
    have hlneg : deriv (edgeLogPhi a b) x < 0 := by
      simpa only [hlog0] using hanti hx₀ hx_ioo hx.1
    rw [deriv_edgeLogPhi_eq_div hb hx_ioo, div_lt_iff₀ (edgePhi_pos hb hx_ioo), zero_mul] at hlneg
    exact hlneg
  obtain ⟨hsmax, hsmin⟩ := extrema_sets_of_mono_anti hx₀ hm ha
  exact ⟨x₀, hx₀, huniq, hm, ha, hmax, hsmax, hsmin⟩

/-- Existence and uniqueness of a critical point of `edgePhi a b` in $(0, 1)$ whenever
$b \ne 0$ and the second derivative of `edgeLogPhi a b` is strictly negative on $(0, 1)$. -/
theorem existsUnique_critPt_of_second_deriv_neg {a b : ℝ} (hb : b ≠ 0)
    (h2 : ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0) :
    ∃! x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 := by
  obtain ⟨x₀, hx₀, huniq, -⟩ := edgePhi_extrema_of_second_deriv_neg hb h2
  exact ⟨x₀, ⟨hx₀, (huniq x₀ hx₀).mpr rfl⟩, fun y hy => (huniq y hy.1).mp hy.2⟩

private theorem second_deriv_neg_of_noninterior {a b : ℝ} (hb : b ≠ 0) (ha : a ≤ 0 ∨ 1 ≤ a) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0 := by
  intro x hx
  have h1 := second_deriv_edgeLogPhi_le a b x
  have hb2 : 0 < b ^ 2 := sq_pos_of_ne_zero hb
  have hx2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.1.ne'
  have h1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_pos.mpr hx.2).ne'
  rcases ha with ha0 | ha1
  · have hinv := one_div_lt_one_div_of_lt hx2 (by nlinarith [hx.1] : x ^ 2 < (x - a) ^ 2 + b ^ 2)
    linarith [one_div_pos.mpr h1x2]
  · have hinv := one_div_lt_one_div_of_lt h1x2
      (by nlinarith [sub_pos.mpr hx.2] : (1 - x) ^ 2 < (x - a) ^ 2 + b ^ 2)
    linarith [one_div_pos.mpr hx2]

/-- Unique interior critical point and local maximum of `edgePhi a b` on $(0, 1)$ (with no
interior local minima) when $b \ne 0$ and $a \le 0$ or $a \ge 1$. -/
theorem prop_noninterior_opposite {a b : ℝ} (hb : b ≠ 0) (ha : a ≤ 0 ∨ 1 ≤ a) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ :=
  let ⟨x₀, hx₀, huniq, _, _, _, hmax, hmin⟩ :=
    edgePhi_extrema_of_second_deriv_neg hb (second_deriv_neg_of_noninterior hb ha)
  ⟨x₀, hx₀, huniq, hmax, hmin⟩

/-- Unique interior critical point and local maximum of `edgePhi a b` on $(0, 1)$ (with no
interior local minima) when $b \ne 0$ and $a < 0$ or $a > 1$. -/
theorem prop_obtuse_opposite {a b : ℝ} (hb : b ≠ 0) (ha : a < 0 ∨ 1 < a) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ :=
  prop_noninterior_opposite hb (ha.elim (fun h => Or.inl h.le) (fun h => Or.inr h.le))

private theorem second_deriv_neg_of_acute_or_right {a b : ℝ} (hb : b ≠ 0)
    (ha0 : 0 < a) (ha1 : a < 1) (hab : a * (1 - a) ≤ b ^ 2) :
    ∀ x ∈ Set.Ioo (0 : ℝ) 1,
      (b ^ 2 - (x - a) ^ 2) / ((x - a) ^ 2 + b ^ 2) ^ 2 -
        (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0 := by
  intro x hx
  have h1 := second_deriv_edgeLogPhi_le a b x
  have hpos_x2 : 0 < x ^ 2 := sq_pos_of_ne_zero hx.1.ne'
  have hpos_1x2 : 0 < (1 - x) ^ 2 := sq_pos_of_ne_zero (sub_pos.mpr hx.2).ne'
  have hpos_d : 0 < (x - a) ^ 2 + b ^ 2 :=
    add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_ne_zero hb)
  have hnum : 0 < ((x - a) ^ 2 + b ^ 2) * (x ^ 2 + (1 - x) ^ 2) - x ^ 2 * (1 - x) ^ 2 := by
    have hid : ((x - a) ^ 2 + b ^ 2) * (x ^ 2 + (1 - x) ^ 2) - x ^ 2 * (1 - x) ^ 2 =
        (1 - a) * x ^ 4 + a * (1 - x) ^ 4 + (b ^ 2 - a * (1 - a)) * (x ^ 2 + (1 - x) ^ 2) := by
      ring
    linarith [mul_pos (sub_pos.mpr ha1) (pow_pos hx.1 4),
      mul_pos ha0 (pow_pos (sub_pos.mpr hx.2) 4),
      mul_nonneg (sub_nonneg.mpr hab) (by positivity : 0 ≤ x ^ 2 + (1 - x) ^ 2)]
  have hdiff : 1 / x ^ 2 + 1 / (1 - x) ^ 2 - 1 / ((x - a) ^ 2 + b ^ 2) =
      (((x - a) ^ 2 + b ^ 2) * (x ^ 2 + (1 - x) ^ 2) - x ^ 2 * (1 - x) ^ 2) /
        (x ^ 2 * (1 - x) ^ 2 * ((x - a) ^ 2 + b ^ 2)) := by
    rw [div_add_div _ _ hpos_x2.ne' hpos_1x2.ne',
      div_sub_div _ _ (mul_ne_zero hpos_x2.ne' hpos_1x2.ne') hpos_d.ne']
    ring
  have hlt : 1 / ((x - a) ^ 2 + b ^ 2) - (1 / x ^ 2 + 1 / (1 - x) ^ 2) < 0 := by
    rw [← neg_pos, show -(1 / ((x - a) ^ 2 + b ^ 2) - (1 / x ^ 2 + 1 / (1 - x) ^ 2)) =
      1 / x ^ 2 + 1 / (1 - x) ^ 2 - 1 / ((x - a) ^ 2 + b ^ 2) by ring, hdiff]
    exact div_pos hnum (mul_pos (mul_pos hpos_x2 hpos_1x2) hpos_d)
  linarith

/-- Unique interior critical point and local maximum of `edgePhi a b` on $(0, 1)$ (with no
interior local minima) when $b \ne 0$, $0 < a < 1$, and $a(1 - a) \le b^2$. -/
theorem prop_acute_or_right_opposite {a b : ℝ} (hb : b ≠ 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a * (1 - a) ≤ b ^ 2) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ :=
  let ⟨x₀, hx₀, huniq, _, _, _, hmax, hmin⟩ :=
    edgePhi_extrema_of_second_deriv_neg hb (second_deriv_neg_of_acute_or_right hb ha0 ha1 hab)
  ⟨x₀, hx₀, huniq, hmax, hmin⟩

/-- Unique interior critical point and local maximum of `edgePhi a b` on $(0, 1)$ (with no
interior local minima) when $b \ne 0$, $0 < a < 1$, and $a(1 - a) < b^2$. -/
theorem prop_all_acute {a b : ℝ} (hb : b ≠ 0) (ha0 : 0 < a) (ha1 : a < 1)
    (hab : a * (1 - a) < b ^ 2) :
    ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1,
      (∀ x ∈ Set.Ioo (0 : ℝ) 1, deriv (edgePhi a b) x = 0 ↔ x = x₀) ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = {x₀} ∧
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} = ∅ :=
  prop_acute_or_right_opposite hb ha0 ha1 hab.le

/-! ### General cubic dichotomy on `(0, 1)` -/

/-- Set of interior critical points of `edgePhi a b` on $(0, 1)$. -/
@[expose] def edgeCritPts (a b : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | deriv (edgePhi a b) x = 0}

/-- Set of interior local maxima of `edgePhi a b` on $(0, 1)$. -/
@[expose] def edgeLocalMaxPts (a b : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x}

/-- Set of interior local minima of `edgePhi a b` on $(0, 1)$. -/
@[expose] def edgeLocalMinPts (a b : ℝ) : Set ℝ :=
  {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x}

/-- Definitional unfolding of `edgeCritPts`. -/
theorem edgeCritPts_def (a b : ℝ) :
    edgeCritPts a b = {x ∈ Set.Ioo (0 : ℝ) 1 | deriv (edgePhi a b) x = 0} := rfl

/-- Definitional unfolding of `edgeLocalMaxPts`. -/
theorem edgeLocalMaxPts_def (a b : ℝ) :
    edgeLocalMaxPts a b =
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} := rfl

/-- Definitional unfolding of `edgeLocalMinPts`. -/
theorem edgeLocalMinPts_def (a b : ℝ) :
    edgeLocalMinPts a b =
      {x ∈ Set.Ioo (0 : ℝ) 1 | IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x} := rfl

/-- Inclusion of `edgeCritPts a b` into the root set of `edgeCubic a b` when $b \ne 0$. -/
theorem edgeCritPts_subset_roots {a b : ℝ} (hb : b ≠ 0) :
    edgeCritPts a b ⊆ ((edgeCubic a b).roots.toFinset : Set ℝ) := fun x hx => by
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots (edgeCubic_ne_zero a b), IsRoot]
  exact (deriv_edgePhi_eq_zero_iff_eval hb x).mp hx.2

/-- Finiteness of `edgeCritPts a b` when $b \ne 0$. -/
theorem edgeCritPts_finite {a b : ℝ} (hb : b ≠ 0) : (edgeCritPts a b).Finite :=
  ((edgeCubic a b).roots.toFinset.finite_toSet).subset (edgeCritPts_subset_roots hb)

/-- Cardinality upper bound `(edgeCritPts a b).ncard ≤ 3` when $b \ne 0$. -/
theorem edgeCritPts_ncard_le {a b : ℝ} (hb : b ≠ 0) : (edgeCritPts a b).ncard ≤ 3 :=
  calc
    (edgeCritPts a b).ncard ≤ ((edgeCubic a b).roots.toFinset : Set ℝ).ncard :=
      Set.ncard_le_ncard (edgeCritPts_subset_roots hb) (edgeCubic a b).roots.toFinset.finite_toSet
    _ = (edgeCubic a b).roots.toFinset.card := Set.ncard_coe_finset _
    _ ≤ (edgeCubic a b).roots.card := Multiset.toFinset_card_le _
    _ ≤ (edgeCubic a b).natDegree := card_roots' _
    _ = 3 := natDegree_edgeCubic a b

/-- Nonemptiness of `edgeCritPts a b` when $b \ne 0$. -/
theorem edgeCritPts_nonempty {a b : ℝ} (hb : b ≠ 0) : (edgeCritPts a b).Nonempty :=
  let ⟨x₀, hx₀, _, hderiv⟩ := exists_isMaxOn_edgePhi_Ioo hb; ⟨x₀, hx₀, hderiv⟩

/-- Every interior local maximum of `edgePhi a b` on $(0, 1)$ is a critical point. -/
theorem edgeLocalMaxPts_subset_edgeCritPts (a b : ℝ) : edgeLocalMaxPts a b ⊆ edgeCritPts a b :=
  fun _ ⟨hx, hmax⟩ => ⟨hx, (hmax.isLocalMax (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero⟩

/-- Every interior local minimum of `edgePhi a b` on $(0, 1)$ is a critical point. -/
theorem edgeLocalMinPts_subset_edgeCritPts (a b : ℝ) : edgeLocalMinPts a b ⊆ edgeCritPts a b :=
  fun _ ⟨hx, hmin⟩ => ⟨hx, (hmin.isLocalMin (isOpen_Ioo.mem_nhds hx)).deriv_eq_zero⟩

/-- Finiteness of `edgeLocalMaxPts a b` when $b \ne 0$. -/
theorem edgeLocalMaxPts_finite {a b : ℝ} (hb : b ≠ 0) : (edgeLocalMaxPts a b).Finite :=
  (edgeCritPts_finite hb).subset (edgeLocalMaxPts_subset_edgeCritPts a b)

/-- Finiteness of `edgeLocalMinPts a b` when $b \ne 0$. -/
theorem edgeLocalMinPts_finite {a b : ℝ} (hb : b ≠ 0) : (edgeLocalMinPts a b).Finite :=
  (edgeCritPts_finite hb).subset (edgeLocalMinPts_subset_edgeCritPts a b)

/-- Disjointness of interior local maxima and interior local minima of `edgePhi a b` on
$(0, 1)$ when $b \ne 0$. -/
theorem edgeLocalMaxPts_disjoint_edgeLocalMinPts {a b : ℝ} (hb : b ≠ 0) :
    Disjoint (edgeLocalMaxPts a b) (edgeLocalMinPts a b) := by
  refine Set.disjoint_left.mpr fun x hmax hmin => ?_
  have hx : x ∈ Set.Ioo (0 : ℝ) 1 := hmax.1
  have hev : ∀ᶠ y in nhds x, edgePhi a b y = edgePhi a b x := by
    filter_upwards [hmax.2.isLocalMax (isOpen_Ioo.mem_nhds hx),
      hmin.2.isLocalMin (isOpen_Ioo.mem_nhds hx)] with y hy1 hy2
    exact le_antisymm hy1 hy2
  rw [Filter.eventually_iff, Metric.mem_nhds_iff] at hev
  obtain ⟨δ, hδ, hball⟩ := hev
  set u := max (0 : ℝ) (x - δ); set v := min (1 : ℝ) (x + δ)
  have huv : u < v := max_lt (lt_min zero_lt_one (by linarith [hx.1]))
    (lt_min (by linarith [hx.2]) (by linarith))
  have hsub : Set.Ioo u v ⊆ edgeCritPts a b := fun y hy => by
    have hy01 : y ∈ Set.Ioo (0 : ℝ) 1 :=
      ⟨(le_max_left 0 (x - δ)).trans_lt hy.1, hy.2.trans_le (min_le_left 1 (x + δ))⟩
    have hy_ball : y ∈ Metric.ball x δ := by
      rw [Metric.mem_ball, Real.dist_eq, abs_sub_lt_iff]
      exact ⟨by linarith [hy.2.trans_le (min_le_right 1 (x + δ))],
        by linarith [(le_max_right 0 (x - δ)).trans_lt hy.1]⟩
    have hconst : edgePhi a b =ᶠ[nhds y] fun _ => edgePhi a b x :=
      Filter.Eventually.mono (Metric.isOpen_ball.mem_nhds hy_ball) fun _ hz => hball hz
    exact ⟨hy01, by rw [hconst.deriv_eq, deriv_const]⟩
  exact (Set.Ioo_infinite huv) ((edgeCritPts_finite hb).subset hsub)

private theorem edgeCubic_roots_subset_Ioo {a b : ℝ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : b ≠ 0) {r : ℝ} (hr : r ∈ (edgeCubic a b).roots) : r ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [mem_roots (edgeCubic_ne_zero a b), IsRoot] at hr
  refine ⟨?_, ?_⟩
  · by_contra h; rw [not_lt] at h; exact (eval_edgeCubic_pos_of_nonpos hb ha0 ha1 h).ne' hr
  · by_contra h; rw [not_lt] at h; exact (eval_edgeCubic_neg_of_one_le hb ha0 ha1 h).ne hr

private theorem edgeCritPts_eq_toFinset_of_Icc {a b : ℝ} (hb : b ≠ 0)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) :
    edgeCritPts a b = ((edgeCubic a b).roots.toFinset : Set ℝ) := by
  ext x
  simp only [edgeCritPts_def, Set.mem_ofPred_eq, Finset.mem_coe, Multiset.mem_toFinset,
    mem_roots (edgeCubic_ne_zero a b), IsRoot, deriv_edgePhi_eq_zero_iff_eval hb]
  refine ⟨fun h => h.2, fun hx => ⟨edgeCubic_roots_subset_Ioo ha0 ha1 hb ?_, hx⟩⟩
  rw [mem_roots (edgeCubic_ne_zero a b), IsRoot]; exact hx

private theorem edgeCubic_roots_card_cases {a b : ℝ} (hb : b ≠ 0) :
    (edgeCubic a b).roots.card = 1 ∨ (edgeCubic a b).roots.card = 3 := by
  have hle : (edgeCubic a b).roots.card ≤ 3 :=
    (card_roots' _).trans_eq (natDegree_edgeCubic a b)
  have hne0 : (edgeCubic a b).roots.card ≠ 0 := fun h0 => by
    obtain ⟨x₀, hx₀, hderiv⟩ := edgeCritPts_nonempty hb
    have hmem := edgeCritPts_subset_roots hb ⟨hx₀, hderiv⟩
    rw [Finset.mem_coe, Multiset.mem_toFinset, Multiset.card_eq_zero.mp h0] at hmem
    exact Multiset.notMem_zero x₀ hmem
  have hne2 : (edgeCubic a b).roots.card ≠ 2 := fun h2 => by
    obtain ⟨q, -, hdeg, hqroots⟩ := (edgeCubic a b).exists_prod_multiset_X_sub_C_mul
    rw [h2, natDegree_edgeCubic] at hdeg
    have hq1 : q.natDegree = 1 := by omega
    obtain ⟨r, hr⟩ := exists_root_of_natDegree_eq_one hq1
    have hq0 : q ≠ 0 := fun h => by rw [h, natDegree_zero] at hq1; omega
    have hmem : r ∈ q.roots := (mem_roots hq0).mpr hr
    rw [hqroots] at hmem; exact Multiset.notMem_zero r hmem
  omega

private theorem multiset_three_sorted (u v w : ℝ) :
    ∃ r₁ r₂ r₃ : ℝ, r₁ ≤ r₂ ∧ r₂ ≤ r₃ ∧ ({u, v, w} : Multiset ℝ) = {r₁, r₂, r₃} := by
  have swap12 : ∀ x y z : ℝ, ({x, y, z} : Multiset ℝ) = {y, x, z} := fun x y z => by
    simpa only [Multiset.insert_eq_cons] using Multiset.cons_swap x y {z}
  have swap23 : ∀ x y z : ℝ, ({x, y, z} : Multiset ℝ) = {x, z, y} := fun x y z => by
    simp only [Multiset.insert_eq_cons]
    exact congrArg (x ::ₘ ·) (Multiset.cons_swap y z 0)
  rcases le_total u v with huv | hvu
  · rcases le_total w u with hwu | huw
    · exact ⟨w, u, v, hwu, huv, by rw [swap23, swap12]⟩
    · rcases le_total w v with hwv | hvw
      · exact ⟨u, w, v, huw, hwv, by rw [swap23]⟩
      · exact ⟨u, v, w, huv, hvw, rfl⟩
  · rcases le_total w v with hwv | hvw
    · exact ⟨w, v, u, hwv, hvu, by rw [swap23, swap12, swap23]⟩
    · rcases le_total w u with hwu | huw
      · exact ⟨v, w, u, hvw, hwu, by rw [swap12, swap23]⟩
      · exact ⟨v, u, w, hvu, huw, by rw [swap12]⟩

private theorem eval_edgeCubic_of_roots_three {a b r₁ r₂ r₃ : ℝ}
    (hroots : (edgeCubic a b).roots = {r₁, r₂, r₃}) (x : ℝ) :
    (edgeCubic a b).eval x = -3 * ((x - r₁) * (x - r₂) * (x - r₃)) := by
  have hcard : (edgeCubic a b).roots.card = (edgeCubic a b).natDegree := by
    rw [hroots, natDegree_edgeCubic]; simp
  have hfac := C_leadingCoeff_mul_prod_multiset_X_sub_C hcard
  rw [leadingCoeff_edgeCubic, hroots] at hfac
  have hev := congrArg (eval x) hfac.symm
  rw [eval_mul, eval_C] at hev
  have hprod : (Multiset.map (fun a : ℝ => X - C a) {r₁, r₂, r₃}).prod.eval x =
      (x - r₁) * (x - r₂) * (x - r₃) := by
    rw [Multiset.insert_eq_cons, Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_cons,
      Multiset.map_singleton, Multiset.prod_cons, Multiset.prod_cons, Multiset.prod_singleton,
      eval_mul, eval_mul, eval_sub, eval_sub, eval_sub, eval_X, eval_C, eval_C, eval_C]
    ring
  rw [hprod] at hev
  simpa only [mul_assoc] using hev

private theorem hasDerivAt_zero_of_double_root {a b r₁ r₂ : ℝ} (hb : b ≠ 0)
    (heval : ∀ t : ℝ, (edgeCubic a b).eval t = -3 * (t - r₁) ^ 2 * (t - r₂)) :
    deriv (deriv (edgePhi a b)) r₁ = 0 := by
  have hfun : deriv (edgePhi a b) =
      fun t : ℝ => (-3 * (t - r₁) ^ 2 * (t - r₂)) / edgeDx a b t := by
    ext t; rw [deriv_edgePhi hb t, heval t]
  have hsq : HasDerivAt (fun t : ℝ => (t - r₁) ^ 2) (2 * (r₁ - r₁) ^ (2 - 1) * 1) r₁ :=
    ((hasDerivAt_id r₁).sub_const r₁).pow 2
  have hsq0 : HasDerivAt (fun t : ℝ => -3 * (t - r₁) ^ 2) 0 r₁ :=
    (hsq.const_mul (-3 : ℝ)).congr_deriv (by simp)
  have hlin : HasDerivAt (fun t : ℝ => t - r₂) (1 - 0) r₁ :=
    (hasDerivAt_id r₁).fun_sub (hasDerivAt_const r₁ r₂)
  have hnum0 : HasDerivAt (fun t : ℝ => -3 * (t - r₁) ^ 2 * (t - r₂)) 0 r₁ :=
    (hsq0.fun_mul hlin).congr_deriv (by simp)
  have hdiv := hnum0.fun_div (hasDerivAt_edgeDx (a := a) hb r₁) (edgeDx_ne_zero (a := a) hb r₁)
  have hdiv0 : HasDerivAt (deriv (edgePhi a b)) 0 r₁ := by
    rw [hfun]; refine hdiv.congr_deriv ?_; simp
  exact hdiv0.deriv

private theorem edgePhi_card_one {a b x₀ : ℝ} (hb : b ≠ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hroots : (edgeCubic a b).roots = {x₀}) :
    x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ edgeCritPts a b = {x₀} ∧
      edgeLocalMaxPts a b = {x₀} ∧ edgeLocalMinPts a b = ∅ := by
  have hx₀ : x₀ ∈ Set.Ioo (0 : ℝ) 1 :=
    edgeCubic_roots_subset_Ioo ha0 ha1 hb (by rw [hroots]; exact Multiset.mem_singleton_self _)
  have huniq : ∀ x : ℝ, (edgeCubic a b).eval x = 0 → x = x₀ := fun x hx => by
    have hm : x ∈ (edgeCubic a b).roots := (mem_roots (edgeCubic_ne_zero a b)).mpr hx
    rw [hroots, Multiset.mem_singleton] at hm; exact hm
  have hcrit : edgeCritPts a b = {x₀} := by
    rw [edgeCritPts_eq_toFinset_of_Icc hb ha0 ha1, hroots]; ext x; simp
  have hm : StrictMonoOn (edgePhi a b) (Set.Icc 0 x₀) :=
    strictMonoOn_edgePhi_of_eval_pos (u := 0) (v := x₀) hb fun x hx => by
      by_contra hle; rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hx.2.ne (huniq x heq)
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.1.le
          (edgeCubic a b).continuousOn ⟨hlt.le, (eval_edgeCubic_zero_pos hb).le⟩
        exact (lt_of_le_of_lt hc.2 hx.2).ne (huniq c hc0)
  have ha : StrictAntiOn (edgePhi a b) (Set.Icc x₀ 1) :=
    strictAntiOn_edgePhi_of_eval_neg (u := x₀) (v := 1) hb fun x hx => by
      by_contra hle; rw [not_lt] at hle
      rcases eq_or_lt_of_le hle with heq | hlt
      · exact hx.1.ne' (huniq x heq.symm)
      · obtain ⟨c, hc, hc0⟩ := intermediate_value_Icc' hx.2.le
          (edgeCubic a b).continuousOn ⟨(eval_edgeCubic_one_neg hb).le, hlt.le⟩
        exact (lt_of_lt_of_le hx.1 hc.1).ne' (huniq c hc0)
  exact ⟨hx₀, hcrit, extrema_sets_of_mono_anti hx₀ hm ha⟩

private theorem edgePhi_roots_three_summary {a b : ℝ} (hb : b ≠ 0) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (h3 : (edgeCubic a b).roots.card = 3) :
    (∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, edgeCritPts a b = {x₀} ∧
      edgeLocalMaxPts a b = {x₀} ∧ edgeLocalMinPts a b = ∅) ∨
    (∃ x₀ x₁ : ℝ, x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ≠ x₁ ∧
      edgeCritPts a b = {x₀, x₁} ∧ edgeLocalMaxPts a b = {x₀} ∧ edgeLocalMinPts a b = ∅ ∧
      ¬IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x₁ ∧
      ¬IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x₁ ∧
      deriv (deriv (edgePhi a b)) x₁ = 0) ∨
    (∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
      edgeCritPts a b = {x₁, x₂, x₃} ∧ edgeLocalMaxPts a b = {x₁, x₃} ∧
      edgeLocalMinPts a b = {x₂}) := by
  obtain ⟨u, v, w, huvw⟩ := Multiset.card_eq_three.mp h3
  obtain ⟨r₁, r₂, r₃, h12, h23, hsort⟩ := multiset_three_sorted u v w
  have hroots : (edgeCubic a b).roots = {r₁, r₂, r₃} := huvw.trans hsort
  have hev := eval_edgeCubic_of_roots_three hroots
  have hcrit_eq := edgeCritPts_eq_toFinset_of_Icc hb ha0 ha1
  have hr₁ : r₁ ∈ Set.Ioo (0 : ℝ) 1 := edgeCubic_roots_subset_Ioo ha0 ha1 hb (by rw [hroots]; simp)
  have hr₂ : r₂ ∈ Set.Ioo (0 : ℝ) 1 := edgeCubic_roots_subset_Ioo ha0 ha1 hb (by rw [hroots]; simp)
  have hr₃ : r₃ ∈ Set.Ioo (0 : ℝ) 1 := edgeCubic_roots_subset_Ioo ha0 ha1 hb (by rw [hroots]; simp)
  rcases eq_or_lt_of_le h12 with rfl | h12lt
  · rcases eq_or_lt_of_le h23 with rfl | h23lt
    · have hev' : ∀ x : ℝ, (edgeCubic a b).eval x = -3 * (x - r₁) ^ 3 := fun x => by rw [hev]; ring
      have hm := strictMonoOn_edgePhi_of_eval_pos (u := 0) (v := r₁) hb fun x hx => by
        rw [hev']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne), sub_neg.mpr hx.2]
      have ha := strictAntiOn_edgePhi_of_eval_neg (u := r₁) (v := 1) hb fun x hx => by
        rw [hev']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne'), sub_pos.mpr hx.1]
      exact Or.inl ⟨r₁, hr₁, by rw [hcrit_eq, hroots]; ext x; simp,
        extrema_sets_of_mono_anti hr₁ hm ha⟩
    · have hev' : ∀ x : ℝ, (edgeCubic a b).eval x = -3 * (x - r₁) ^ 2 * (x - r₃) :=
        fun x => by rw [hev]; ring
      have hm1 := strictMonoOn_edgePhi_of_eval_pos (u := 0) (v := r₁) hb fun x hx => by
        rw [hev']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne),
          sub_neg.mpr (hx.2.trans h23lt)]
      have hm2 := strictMonoOn_edgePhi_of_eval_pos (u := r₁) (v := r₃) hb fun x hx => by
        rw [hev']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne'), sub_neg.mpr hx.2]
      have hm := strictMonoOn_Icc_union hm1 hm2 hr₁.1.le h23lt.le
      have ha := strictAntiOn_edgePhi_of_eval_neg (u := r₃) (v := 1) hb fun x hx => by
        rw [hev']; nlinarith [sq_pos_of_ne_zero (sub_ne_zero.mpr (h23lt.trans hx.1).ne'),
          sub_pos.mpr hx.1]
      obtain ⟨hmax, hmin⟩ := extrema_sets_of_mono_anti hr₃ hm ha
      have hcrit : edgeCritPts a b = {r₃, r₁} := by rw [hcrit_eq, hroots]; ext x; simp [or_comm]
      exact Or.inr (Or.inl ⟨r₃, r₁, hr₃, hr₁, h23lt.ne', hcrit, hmax, hmin,
        not_isLocalMaxOn_of_strictMonoOn_right hm le_rfl hr₃.2.le hr₁.1.le h23lt,
        not_isLocalMinOn_of_strictMonoOn_left hm le_rfl hr₃.2.le hr₁.1 h23lt.le,
        hasDerivAt_zero_of_double_root hb hev'⟩)
  · rcases eq_or_lt_of_le h23 with rfl | h23lt
    · have hev' : ∀ x : ℝ, (edgeCubic a b).eval x = -3 * (x - r₁) * (x - r₂) ^ 2 :=
        fun x => by rw [hev]; ring
      have hm := strictMonoOn_edgePhi_of_eval_pos (u := 0) (v := r₁) hb fun x hx => by
        rw [hev']; nlinarith [sub_neg.mpr hx.2,
          sq_pos_of_ne_zero (sub_ne_zero.mpr (hx.2.trans h12lt).ne)]
      have ha1 := strictAntiOn_edgePhi_of_eval_neg (u := r₁) (v := r₂) hb fun x hx => by
        rw [hev']; nlinarith [sub_pos.mpr hx.1, sq_pos_of_ne_zero (sub_ne_zero.mpr hx.2.ne)]
      have ha2 := strictAntiOn_edgePhi_of_eval_neg (u := r₂) (v := 1) hb fun x hx => by
        rw [hev']; nlinarith [sub_pos.mpr (h12lt.trans hx.1),
          sq_pos_of_ne_zero (sub_ne_zero.mpr hx.1.ne')]
      have ha := strictAntiOn_Icc_union ha1 ha2 h12lt.le hr₂.2.le
      obtain ⟨hmax, hmin⟩ := extrema_sets_of_mono_anti hr₁ hm ha
      have hcrit : edgeCritPts a b = {r₁, r₂} := by rw [hcrit_eq, hroots]; ext x; simp
      exact Or.inr (Or.inl ⟨r₁, r₂, hr₁, hr₂, h12lt.ne, hcrit, hmax, hmin,
        not_isLocalMaxOn_of_strictAntiOn_left ha hr₁.1.le le_rfl h12lt hr₂.2.le,
        not_isLocalMinOn_of_strictAntiOn_right ha hr₁.1.le le_rfl h12lt.le hr₂.2,
        hasDerivAt_zero_of_double_root hb (fun x => by rw [hev' x]; ring)⟩)
    · have hm1 := strictMonoOn_edgePhi_of_eval_pos (u := 0) (v := r₁) hb fun x hx => by
        rw [hev]; nlinarith [mul_pos (sub_pos.mpr hx.2)
          (mul_pos (sub_pos.mpr (hx.2.trans h12lt)) (sub_pos.mpr (hx.2.trans (h12lt.trans h23lt))))]
      have ha1 := strictAntiOn_edgePhi_of_eval_neg (u := r₁) (v := r₂) hb fun x hx => by
        rw [hev]; nlinarith [mul_pos (sub_pos.mpr hx.1)
          (mul_pos (sub_pos.mpr hx.2) (sub_pos.mpr (hx.2.trans h23lt)))]
      have hm2 := strictMonoOn_edgePhi_of_eval_pos (u := r₂) (v := r₃) hb fun x hx => by
        rw [hev]; nlinarith [mul_pos (sub_pos.mpr (h12lt.trans hx.1))
          (mul_pos (sub_pos.mpr hx.1) (sub_pos.mpr hx.2))]
      have ha2 := strictAntiOn_edgePhi_of_eval_neg (u := r₃) (v := 1) hb fun x hx => by
        rw [hev]; nlinarith [mul_pos (sub_pos.mpr (h12lt.trans (h23lt.trans hx.1)))
          (mul_pos (sub_pos.mpr (h23lt.trans hx.1)) (sub_pos.mpr hx.1))]
      have hx1_max : r₁ ∈ edgeLocalMaxPts a b :=
        ⟨hr₁, isLocalMaxOn_of_strictMonoOn_strictAntiOn hm1 ha1 hr₁.1 h12lt⟩
      have hx2_min : r₂ ∈ edgeLocalMinPts a b :=
        ⟨hr₂, isLocalMinOn_of_strictAntiOn_strictMonoOn ha1 hm2 h12lt h23lt⟩
      have hx3_max : r₃ ∈ edgeLocalMaxPts a b :=
        ⟨hr₃, isLocalMaxOn_of_strictMonoOn_strictAntiOn hm2 ha2 h23lt hr₃.2⟩
      have hcrit : edgeCritPts a b = {r₁, r₂, r₃} := by rw [hcrit_eq, hroots]; ext x; simp
      have hdisj : Disjoint (edgeLocalMaxPts a b) (edgeLocalMinPts a b) :=
        edgeLocalMaxPts_disjoint_edgeLocalMinPts hb
      have hmax : edgeLocalMaxPts a b = {r₁, r₃} := by
        ext x; simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
        refine ⟨fun hx => ?_, fun h => h.elim (fun e => e ▸ hx1_max) (fun e => e ▸ hx3_max)⟩
        have hxc := edgeLocalMaxPts_subset_edgeCritPts a b hx; rw [hcrit] at hxc
        rcases hxc with rfl | rfl | rfl
        exacts [Or.inl rfl, absurd hx (Set.disjoint_right.mp hdisj hx2_min), Or.inr rfl]
      have hmin : edgeLocalMinPts a b = {r₂} := by
        ext x; simp only [Set.mem_singleton_iff]
        refine ⟨fun hx => ?_, fun e => e ▸ hx2_min⟩
        have hxc := edgeLocalMinPts_subset_edgeCritPts a b hx; rw [hcrit] at hxc
        rcases hxc with rfl | rfl | rfl
        exacts [absurd hx (Set.disjoint_left.mp hdisj hx1_max), rfl,
          absurd hx (Set.disjoint_left.mp hdisj hx3_max)]
      exact Or.inr (Or.inr ⟨r₁, r₂, r₃, hr₁.1, h12lt, h23lt, hr₃.2, hcrit, hmax, hmin⟩)

/-- Classification of interior local extrema of `edgePhi a b` on $(0, 1)$ when $b \ne 0$:
either a unique local maximum with no local minima, or three ordered critical points
$x_1 < x_2 < x_3$ in $(0, 1)$ with two local maxima at $x_1, x_3$ and one local minimum at
$x_2$. -/
theorem edgePhi_localExtrema_dichotomy {a b : ℝ} (hb : b ≠ 0) :
    ((edgeLocalMaxPts a b).ncard = 1 ∧ edgeLocalMinPts a b = ∅ ∧
      ∃ x₀ ∈ Set.Ioo (0 : ℝ) 1, edgeLocalMaxPts a b = {x₀}) ∨
    ((edgeLocalMaxPts a b).ncard = 2 ∧ (edgeLocalMinPts a b).ncard = 1 ∧
      ∃ x₁ x₂ x₃ : ℝ, 0 < x₁ ∧ x₁ < x₂ ∧ x₂ < x₃ ∧ x₃ < 1 ∧
        edgeCritPts a b = {x₁, x₂, x₃} ∧
        edgeLocalMaxPts a b = {x₁, x₃} ∧
        edgeLocalMinPts a b = {x₂}) := by
  by_cases ha : a ≤ 0 ∨ 1 ≤ a
  · obtain ⟨x₀, hx₀, -, hmax, hmin⟩ := prop_noninterior_opposite hb ha
    exact Or.inl ⟨by rw [edgeLocalMaxPts_def, hmax, Set.ncard_singleton], hmin, x₀, hx₀, hmax⟩
  · rw [not_or, not_le, not_le] at ha
    rcases edgeCubic_roots_card_cases hb with h1 | h3
    · obtain ⟨x₀, hroots⟩ := Multiset.card_eq_one.mp h1
      obtain ⟨hx₀, -, hmax, hmin⟩ := edgePhi_card_one hb ha.1.le ha.2.le hroots
      exact Or.inl ⟨by rw [hmax, Set.ncard_singleton], hmin, x₀, hx₀, hmax⟩
    · rcases edgePhi_roots_three_summary hb ha.1.le ha.2.le h3 with
        ⟨x₀, hx₀, -, hmax, hmin⟩ | ⟨x₀, _, hx₀, _, _, _, hmax, hmin, -, -, -⟩ |
        ⟨x₁, x₂, x₃, h01, h12, h23, h31, hcrit, hmax, hmin⟩
      · exact Or.inl ⟨by rw [hmax, Set.ncard_singleton], hmin, x₀, hx₀, hmax⟩
      · exact Or.inl ⟨by rw [hmax, Set.ncard_singleton], hmin, x₀, hx₀, hmax⟩
      · exact Or.inr ⟨by rw [hmax, Set.ncard_pair (h12.trans h23).ne],
          by rw [hmin, Set.ncard_singleton], x₁, x₂, x₃, h01, h12, h23, h31, hcrit, hmax, hmin⟩

/-- Horizontal inflection characterization when `edgePhi a b` has exactly two interior
critical points on $(0, 1)$ (with $b \ne 0$): one point $x_0$ is the unique local maximum
(with no local minima), and the other point $x_1$ is neither a local maximum nor a local
minimum on $(0, 1)$ and satisfies `deriv (deriv (edgePhi a b)) x₁ = 0`. -/
theorem edgePhi_two_critPts_inflection {a b : ℝ} (hb : b ≠ 0)
    (hcard : (edgeCritPts a b).ncard = 2) :
    ∃ x₀ x₁ : ℝ, x₀ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₁ ∈ Set.Ioo (0 : ℝ) 1 ∧ x₀ ≠ x₁ ∧
      edgeCritPts a b = {x₀, x₁} ∧ edgeLocalMaxPts a b = {x₀} ∧ edgeLocalMinPts a b = ∅ ∧
      ¬IsLocalMaxOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x₁ ∧
      ¬IsLocalMinOn (edgePhi a b) (Set.Ioo (0 : ℝ) 1) x₁ ∧
      deriv (deriv (edgePhi a b)) x₁ = 0 := by
  have ha : 0 < a ∧ a < 1 := by
    by_contra hnot; rw [not_and_or, not_lt, not_lt] at hnot
    obtain ⟨x₀, hx₀, huniq, -, -⟩ := prop_noninterior_opposite hb hnot
    have hcrit : edgeCritPts a b = {x₀} := by
      ext x; simp only [edgeCritPts_def, Set.mem_ofPred_eq, Set.mem_singleton_iff]
      exact ⟨fun h => (huniq x h.1).mp h.2, fun h => h ▸ ⟨hx₀, (huniq x₀ hx₀).mpr rfl⟩⟩
    rw [hcrit, Set.ncard_singleton] at hcard; omega
  have h3 : (edgeCubic a b).roots.card = 3 := by
    rcases edgeCubic_roots_card_cases hb with h1 | h3
    · have hle := (Multiset.toFinset_card_le (edgeCubic a b).roots).trans_eq h1
      rw [edgeCritPts_eq_toFinset_of_Icc hb ha.1.le ha.2.le, Set.ncard_coe_finset] at hcard; omega
    · exact h3
  rcases edgePhi_roots_three_summary hb ha.1.le ha.2.le h3 with
    ⟨x₀, _, hcrit, -, -⟩ | hres | ⟨x₁, x₂, x₃, _, h12, h23, _, hcrit, -, -⟩
  · rw [hcrit, Set.ncard_singleton] at hcard; omega
  · exact hres
  · have h3card : ({x₁, x₂, x₃} : Set ℝ).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem (by simp [h12.ne, (h12.trans h23).ne]),
        Set.ncard_pair h23.ne]
    rw [hcrit, h3card] at hcard; omega

end Papers.arxiv_2605_12985
