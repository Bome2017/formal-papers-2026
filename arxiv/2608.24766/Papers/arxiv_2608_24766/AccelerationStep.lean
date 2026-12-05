module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Barsha Shaw, Md Abu Talhamainuddin Ansary,
   Soundararajan Ganesan, Minvydas Ragulskis, "A Novel Fractional-Order Accelerated Gradient
   Descent Method for Nonlinear Optimization with Application to Posture Recognition",
   arXiv:2608.24766, https://arxiv.org/abs/2608.24766.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2608_24766.FractionalGradient

import Mathlib.Analysis.Calculus.MeanValue

/-!
# Caputo Fractional Acceleration Step, Scaling Model, and Curvature Estimates

Formalizes Section 3 (`\label{sec2}`, `main.tex:166-287`) and the Hessian-free secant curvature
derivation in Section 4 (`main.tex:325-400`) of `arXiv:2608.24766` under standard Lean axioms:

- Coordinate-wise adaptive update rule `adaptiveBetaUpdate` for the fractional parameter vector
  $\beta^k$, with per-coordinate step bound $|\beta_i^{k+1} - \beta_i^k| \le 1/10$ and dead-zone
  invariance when $|x_i^{k+1} - x_i^k| < 1/2$.
- Complete analysis of the two-dimensional strongly convex quadratic benchmark `remark31Quad`
  from Remark 3.1, including its gradient `remark31Grad`, exact global minimizer
  `remark31Minimizer = (13/15, 4/15)`, exact minimum value `-19/15`, sum-of-squares certificate,
  strong convexity with modulus `3/2`, and two-sided quadratic bounds `(3/2, 9)`.
- Search direction `cfagdDirection`, descent predicate `IsDescentDirection`, and standard and
  scaled Armijo conditions `SatisfiesStandardArmijo` and `SatisfiesScaledArmijo`.
- Quadratic step-scaling model `accelModel`, connection to first- and second-order Taylor
  expansions (`\eqref{equation3}`, `\eqref{equation4}`, `\eqref{equation5}`), strict convexity
  for `0 < b`, unique minimizer `optimalScaling a b = a / b`, optimal decrease
  `-(a - b)^2 / (2 * b)`, and combined step-reduction inequality (`\eqref{equation6}`).
- Step-size admissibility: both the explicit upper threshold on
  `ς * η` and existential existence of an admissible interval `(0, η₀)`.
- Hessian-free secant curvature identity `-(η * ⟪y, d⟫_ℝ) = C * η^2 * ⟪H d, d⟫_ℝ`.

## Main declarations

- `Papers.arxiv_2608_24766.adaptiveBetaUpdate`: coordinate-wise adaptive update for $\beta^k$.
- `Papers.arxiv_2608_24766.remark31Quad`, `Papers.arxiv_2608_24766.remark31Grad`,
  `Papers.arxiv_2608_24766.remark31Minimizer`: Remark 3.1 quadratic benchmark and minimizer.
- `Papers.arxiv_2608_24766.cfagdDirection`, `Papers.arxiv_2608_24766.IsDescentDirection`,
  `Papers.arxiv_2608_24766.SatisfiesStandardArmijo`,
  `Papers.arxiv_2608_24766.SatisfiesScaledArmijo`: descent direction and Armijo conditions.
- `Papers.arxiv_2608_24766.accelModel`, `Papers.arxiv_2608_24766.optimalScaling`: quadratic
  scaling model $\mathcal{A}_k(\varsigma)$ and its unique minimizer $\varsigma_m = a_k / b_k$.
- `Papers.arxiv_2608_24766.lemma32_stepsize_bound`,
  `Papers.arxiv_2608_24766.lemma32_exists_stepsize`: step-size admissibility results.
- `Papers.arxiv_2608_24766.secant_curvature_eq`: Hessian-free secant curvature identity.

## Source correspondence

- `main.tex` (`\label{sec2}`, lines 166–287):
  - Adaptive $\beta^k$ update (`main.tex:168-172`): `adaptiveBetaUpdate`,
    `abs_adaptiveBetaUpdate_sub_le`, `adaptiveBetaUpdate_apply_of_abs_lt`.
  - Benchmark quadratic (`main.tex:174-185`): `remark31Quad`, `remark31Grad`,
    `remark31Minimizer`, `remark31Quad_minimizer`, `remark31Quad_eq_sum_squares`,
    `remark31Minimizer_isMin`, `strongConvexOn_remark31Quad`,
    `hasTwoSidedQuadBoundOn_remark31Quad`.
  - Search direction and Armijo line search (`main.tex:186-201`, `\eqref{eq6}`, `main.tex:242-244`):
    `cfagdDirection`, `IsDescentDirection`, `SatisfiesStandardArmijo`, `SatisfiesScaledArmijo`.
  - Quadratic scaling model and optimal step-size (`\eqref{Taylor2}`–`\eqref{equation6}`,
    `main.tex:203-239`): `accelModel`, `taylor_scaled_eq_unscaled_add_accelModel`,
    `strictConvexOn_accelModel`, `optimalScaling`, `accelModel_optimalScaling`,
    `scaled_step_descent_bound`.
  - Admissible step-size bound (`\label{lem:stepsize_lb}`, `main.tex:247-281`):
    `lemma32_stepsize_bound`, `lemma32_exists_stepsize_of_quadUpper`, `lemma32_exists_stepsize`.
- `main.tex` (`\label{sec3}`, lines 325–400):
  - Hessian-free curvature via gradient difference: `secant_grad_diff_eq`,
    `secant_curvature_eq`, `secant_curvature_of_grad_taylor`.

## Formalization notes

- In `main.tex:215`, the text defines $a_k$ as $-\eta_k d^{k\top} d^k$ and immediately notes
  $a_k \ge 0$; for $d^k = -g_k$, the nonnegative quantity is $a_k = -\eta_k \langle g_k, d^k \rangle
  = \eta_k \|d^k\|^2 \ge 0$ (`accelA_eq_eta_norm_sq`).
- In `main.tex:279`, the denominator of the upper bound on $\varsigma_k \eta_k$ contains a
  typographical extra factor $\varsigma_k \eta_k$; cancelling $\varsigma_k \eta_k > 0$ from
  `main.tex:272-273` yields the exact threshold $2(1 - c_1)(-\langle g_k, d^k \rangle) /
  (C_{\alpha,\beta} \langle H(\xi) d^k, d^k \rangle)$ (`lemma32_stepsize_bound`).
-/

public section

open Filter Set
open scoped InnerProductSpace Topology

namespace Papers.arxiv_2608_24766

/-! ### Coordinate-Wise Adaptive Parameter Update -/

/-- Coordinate-wise adaptive update rule for the fractional parameter vector $\beta^k$:
increments $\beta_i$ by $1/10$ when $x_i^{k+1} - x_i^k \ge 1/2$, decrements by $1/10$ when
$x_i^{k+1} - x_i^k \le -1/2$, and leaves $\beta_i$ unchanged otherwise. -/
@[expose] noncomputable def adaptiveBetaUpdate {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  WithLp.toLp 2 fun i : Fin n ↦
    if (1 / 2 : ℝ) ≤ xNext i - x i then β i + (1 / 10 : ℝ)
    else if xNext i - x i ≤ -(1 / 2 : ℝ) then β i - (1 / 10 : ℝ)
    else β i

/-- Definitional unfolding of `adaptiveBetaUpdate`. -/
lemma adaptiveBetaUpdate_def {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) :
    adaptiveBetaUpdate β x xNext =
      WithLp.toLp 2 fun i : Fin n ↦
        if (1 / 2 : ℝ) ≤ xNext i - x i then β i + (1 / 10 : ℝ)
        else if xNext i - x i ≤ -(1 / 2 : ℝ) then β i - (1 / 10 : ℝ)
        else β i := rfl

/-- Coordinate evaluation of `adaptiveBetaUpdate`. -/
@[simp]
theorem adaptiveBetaUpdate_apply {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    adaptiveBetaUpdate β x xNext i =
      if (1 / 2 : ℝ) ≤ xNext i - x i then β i + (1 / 10 : ℝ)
      else if xNext i - x i ≤ -(1 / 2 : ℝ) then β i - (1 / 10 : ℝ)
      else β i := rfl

/-- When `1 / 2 ≤ xNext i - x i`, `adaptiveBetaUpdate` increments `β i` by `1 / 10`. -/
theorem adaptiveBetaUpdate_apply_of_ge {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (h : (1 / 2 : ℝ) ≤ xNext i - x i) :
    adaptiveBetaUpdate β x xNext i = β i + 1 / 10 := by
  simp only [adaptiveBetaUpdate_apply]
  split_ifs with h1 <;> linarith

/-- When `xNext i - x i ≤ -(1 / 2)`, `adaptiveBetaUpdate` decrements `β i` by `1 / 10`. -/
theorem adaptiveBetaUpdate_apply_of_le {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (h : xNext i - x i ≤ -(1 / 2 : ℝ)) :
    adaptiveBetaUpdate β x xNext i = β i - 1 / 10 := by
  simp only [adaptiveBetaUpdate_apply]
  split_ifs with h1 <;> linarith

/-- Inside the dead zone `|xNext i - x i| < 1 / 2`, `adaptiveBetaUpdate` preserves `β i`. -/
theorem adaptiveBetaUpdate_apply_of_abs_lt {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) {i : Fin n}
    (h : |xNext i - x i| < 1 / 2) :
    adaptiveBetaUpdate β x xNext i = β i := by
  rw [abs_lt] at h
  simp only [adaptiveBetaUpdate_apply]
  split_ifs with h1 <;> linarith

/-- With zero iterate displacement, `adaptiveBetaUpdate` leaves `β` unchanged. -/
@[simp]
theorem adaptiveBetaUpdate_self {n : ℕ} (β x : EuclideanSpace ℝ (Fin n)) :
    adaptiveBetaUpdate β x x = β := by
  ext i
  exact adaptiveBetaUpdate_apply_of_abs_lt β x x (by norm_num)

/-- Each coordinate of `β` changes by at most `1 / 10` under `adaptiveBetaUpdate`. -/
theorem abs_adaptiveBetaUpdate_sub_le {n : ℕ}
    (β x xNext : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    |adaptiveBetaUpdate β x xNext i - β i| ≤ 1 / 10 := by
  simp only [adaptiveBetaUpdate_apply]
  split_ifs with h1 h2
  · norm_num
  · norm_num
  · simp

/-! ### Two-Dimensional Strongly Convex Quadratic Benchmark -/

/-- Two-dimensional quadratic objective $f(x) = 4x_2^2 + x_1^2 + x_1 x_2 - 2x_1 - 3x_2$
on `EuclideanSpace ℝ (Fin 2)`. -/
@[expose] noncomputable def remark31Quad (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  4 * (x 1) ^ 2 + (x 0) ^ 2 + x 0 * x 1 - 2 * x 0 - 3 * x 1

/-- Definitional unfolding of `remark31Quad`. -/
lemma remark31Quad_def (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Quad x = 4 * (x 1) ^ 2 + (x 0) ^ 2 + x 0 * x 1 - 2 * x 0 - 3 * x 1 := rfl

/-- Exact Euclidean gradient $\nabla f(x) = (2x_1 + x_2 - 2,\, x_1 + 8x_2 - 3)^\top$ of
`remark31Quad`. -/
@[expose] noncomputable def remark31Grad (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![2 * x 0 + x 1 - 2, x 0 + 8 * x 1 - 3]

/-- Definitional unfolding of `remark31Grad`. -/
lemma remark31Grad_def (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Grad x = WithLp.toLp 2 ![2 * x 0 + x 1 - 2, x 0 + 8 * x 1 - 3] := rfl

/-- First coordinate of `remark31Grad`. -/
@[simp]
theorem remark31Grad_apply_zero (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Grad x 0 = 2 * x 0 + x 1 - 2 := rfl

/-- Second coordinate of `remark31Grad`. -/
@[simp]
theorem remark31Grad_apply_one (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Grad x 1 = x 0 + 8 * x 1 - 3 := rfl

/-- Exact global minimizer $x^* = (13/15, 4/15)^\top$ of `remark31Quad`. -/
@[expose] noncomputable def remark31Minimizer : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![13 / 15, 4 / 15]

/-- Definitional unfolding of `remark31Minimizer`. -/
lemma remark31Minimizer_def :
    remark31Minimizer = WithLp.toLp 2 ![13 / 15, 4 / 15] := rfl

/-- First coordinate of `remark31Minimizer` equals `13 / 15`. -/
@[simp]
theorem remark31Minimizer_apply_zero : remark31Minimizer 0 = 13 / 15 := rfl

/-- Second coordinate of `remark31Minimizer` equals `4 / 15`. -/
@[simp]
theorem remark31Minimizer_apply_one : remark31Minimizer 1 = 4 / 15 := rfl

/-- The gradient of `remark31Quad` vanishes at `remark31Minimizer`. -/
@[simp]
theorem remark31Grad_minimizer : remark31Grad remark31Minimizer = 0 := by
  ext i
  fin_cases i <;> simp <;> norm_num

/-- Exact minimum value $f(x^*) = -19/15$ of `remark31Quad` at `remark31Minimizer`. -/
@[simp]
theorem remark31Quad_minimizer : remark31Quad remark31Minimizer = -19 / 15 := by
  rw [remark31Quad_def]
  simp only [remark31Minimizer_apply_zero, remark31Minimizer_apply_one]
  norm_num

/-- Sum-of-squares decomposition of `remark31Quad` around `remark31Minimizer`. -/
theorem remark31Quad_eq_sum_squares (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Quad x =
      (x 0 + x 1 / 2 - 1) ^ 2 + (15 / 4 : ℝ) * (x 1 - 4 / 15) ^ 2 - 19 / 15 := by
  rw [remark31Quad_def]
  ring

/-- Global optimality of `-19 / 15` for `remark31Quad` on `EuclideanSpace ℝ (Fin 2)`. -/
theorem remark31Minimizer_isMin (x : EuclideanSpace ℝ (Fin 2)) :
    -19 / 15 ≤ remark31Quad x := by
  rw [remark31Quad_eq_sum_squares]
  have h1 : 0 ≤ (x 0 + x 1 / 2 - 1) ^ 2 := sq_nonneg _
  have h2 : 0 ≤ (x 1 - 4 / 15) ^ 2 := sq_nonneg _
  linarith

/-- Uniqueness of the global minimizer `remark31Minimizer` of `remark31Quad`. -/
theorem remark31Quad_eq_min_iff (x : EuclideanSpace ℝ (Fin 2)) :
    remark31Quad x = -19 / 15 ↔ x = remark31Minimizer := by
  constructor
  · intro h
    rw [remark31Quad_eq_sum_squares] at h
    have h1 : 0 ≤ (x 0 + x 1 / 2 - 1) ^ 2 := sq_nonneg _
    have h2 : 0 ≤ (x 1 - 4 / 15) ^ 2 := sq_nonneg _
    have hs1 : x 0 + x 1 / 2 - 1 = 0 := by nlinarith
    have hs2 : x 1 - 4 / 15 = 0 := by nlinarith
    ext i
    fin_cases i
    · change x 0 = remark31Minimizer 0
      rw [remark31Minimizer_apply_zero]
      linarith
    · change x 1 = remark31Minimizer 1
      rw [remark31Minimizer_apply_one]
      linarith
  · rintro rfl
    exact remark31Quad_minimizer

/-- Squared Euclidean norm identity on `EuclideanSpace ℝ (Fin 2)`. -/
private lemma fin2_norm_sq (x : EuclideanSpace ℝ (Fin 2)) :
    ‖x‖ ^ 2 = (x 0) ^ 2 + (x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simp [Real.norm_eq_abs, sq_abs]

/-- `remark31Quad` is strongly convex on `Set.univ` with strong convexity parameter `3 / 2`. -/
theorem strongConvexOn_remark31Quad :
    StrongConvexOn Set.univ (3 / 2) remark31Quad := by
  rw [strongConvexOn_iff_convex]
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩
  simp only [smul_eq_mul, PiLp.add_apply, PiLp.smul_apply, remark31Quad_def, fin2_norm_sq]
  have ha_eq : a = 1 - b := by linarith
  have hsub :
      a * (4 * x 1 ^ 2 + x 0 ^ 2 + x 0 * x 1 - 2 * x 0 - 3 * x 1 -
          3 / 2 / 2 * (x 0 ^ 2 + x 1 ^ 2)) +
        b * (4 * y 1 ^ 2 + y 0 ^ 2 + y 0 * y 1 - 2 * y 0 - 3 * y 1 -
          3 / 2 / 2 * (y 0 ^ 2 + y 1 ^ 2)) -
        (4 * (a * x 1 + b * y 1) ^ 2 + (a * x 0 + b * y 0) ^ 2 +
          (a * x 0 + b * y 0) * (a * x 1 + b * y 1) - 2 * (a * x 0 + b * y 0) -
          3 * (a * x 1 + b * y 1) -
          3 / 2 / 2 * ((a * x 0 + b * y 0) ^ 2 + (a * x 1 + b * y 1) ^ 2)) =
      a * b * ((1 / 4 : ℝ) * (x 0 - y 0 + 2 * (x 1 - y 1)) ^ 2 +
        (9 / 4 : ℝ) * (x 1 - y 1) ^ 2) := by
    subst ha_eq
    ring
  have hnonneg :
      0 ≤ a * b * ((1 / 4 : ℝ) * (x 0 - y 0 + 2 * (x 1 - y 1)) ^ 2 +
        (9 / 4 : ℝ) * (x 1 - y 1) ^ 2) := by
    positivity
  linarith

/-- Directional derivative of `remark31Quad` along `r ↦ x + r • v`. -/
private lemma hasDerivAt_remark31Quad_line (x v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ remark31Quad (x + s • v))
      ⟪remark31Grad (x + r • v), v⟫_ℝ r := by
  have h0 : HasDerivAt (fun s : ℝ ↦ x 0 + s * v 0) (v 0) r :=
    ((hasDerivAt_const r (x 0)).add ((hasDerivAt_id r).mul_const (v 0))).congr_deriv (by ring)
  have h1 : HasDerivAt (fun s : ℝ ↦ x 1 + s * v 1) (v 1) r :=
    ((hasDerivAt_const r (x 1)).add ((hasDerivAt_id r).mul_const (v 1))).congr_deriv (by ring)
  have hquad : HasDerivAt
      (fun s : ℝ ↦ 4 * (x 1 + s * v 1) ^ 2 + (x 0 + s * v 0) ^ 2 +
        (x 0 + s * v 0) * (x 1 + s * v 1) - 2 * (x 0 + s * v 0) - 3 * (x 1 + s * v 1))
      (4 * (v 1 * (x 1 + r * v 1) + (x 1 + r * v 1) * v 1) +
        (v 0 * (x 0 + r * v 0) + (x 0 + r * v 0) * v 0) +
        (v 0 * (x 1 + r * v 1) + (x 0 + r * v 0) * v 1) - 2 * v 0 - 3 * v 1) r := by
    have h1sq : HasDerivAt (fun s : ℝ ↦ (x 1 + s * v 1) ^ 2)
        (v 1 * (x 1 + r * v 1) + (x 1 + r * v 1) * v 1) r :=
      (h1.mul h1).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
    have h0sq : HasDerivAt (fun s : ℝ ↦ (x 0 + s * v 0) ^ 2)
        (v 0 * (x 0 + r * v 0) + (x 0 + r * v 0) * v 0) r :=
      (h0.mul h0).congr_of_eventuallyEq (Filter.Eventually.of_forall fun s ↦ by dsimp; ring)
    exact (((h1sq.const_mul 4).add h0sq).add (h0.mul h1)).sub
      (h0.const_mul 2) |>.sub (h1.const_mul 3)
  have hinner :
      ⟪remark31Grad (x + r • v), v⟫_ℝ =
        4 * (v 1 * (x 1 + r * v 1) + (x 1 + r * v 1) * v 1) +
          (v 0 * (x 0 + r * v 0) + (x 0 + r * v 0) * v 0) +
          (v 0 * (x 1 + r * v 1) + (x 0 + r * v 0) * v 1) - 2 * v 0 - 3 * v 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, remark31Grad_apply_zero,
      remark31Grad_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [hinner]
  simpa [remark31Quad_def] using hquad

/-- Second directional derivative of `remark31Quad` along `r ↦ x + r • v`. -/
private lemma hasDerivAt_remark31Grad_line (x v : EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    HasDerivAt (fun s : ℝ ↦ ⟪remark31Grad (x + s • v), v⟫_ℝ)
      (2 * (v 0) ^ 2 + 2 * v 0 * v 1 + 8 * (v 1) ^ 2) r := by
  have heq :
      (fun s : ℝ ↦ ⟪remark31Grad (x + s • v), v⟫_ℝ) =
        fun s : ℝ ↦
          ((2 * x 0 + x 1 - 2) * v 0 + (x 0 + 8 * x 1 - 3) * v 1) +
            (2 * (v 0) ^ 2 + 2 * v 0 * v 1 + 8 * (v 1) ^ 2) * s := by
    ext s
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, remark31Grad_apply_zero,
      remark31Grad_apply_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    ring
  rw [heq]
  exact ((hasDerivAt_const r
      ((2 * x 0 + x 1 - 2) * v 0 + (x 0 + 8 * x 1 - 3) * v 1)).add
    ((hasDerivAt_id r).const_mul (2 * (v 0) ^ 2 + 2 * v 0 * v 1 + 8 * (v 1) ^ 2))).congr_deriv
      (by ring)

/-- `remark31Quad` satisfies two-sided quadratic bounds with constants `m = 3 / 2` and `M = 9`
on `Set.univ`. -/
theorem hasTwoSidedQuadBoundOn_remark31Quad :
    HasTwoSidedQuadBoundOn remark31Quad remark31Grad (3 / 2) 9 Set.univ := by
  refine hasTwoSidedQuadBoundOn_of_deriv2
    (fun x _ y _ t _ ↦ hasDerivAt_remark31Quad_line x (y - x) t) ?_
  intro x _ y _
  refine ⟨fun _ ↦ 2 * ((y - x) 0) ^ 2 + 2 * (y - x) 0 * (y - x) 1 + 8 * ((y - x) 1) ^ 2,
    fun t _ ↦ hasDerivAt_remark31Grad_line x (y - x) t, ?_, ?_⟩
  · exact fun t _ ↦ (hasDerivAt_remark31Grad_line x (y - x) t).continuousAt.continuousWithinAt
  · intro t _
    rw [fin2_norm_sq]
    have h1 : 0 ≤ (1 / 2 : ℝ) * ((y - x) 0 + 2 * (y - x) 1) ^ 2 +
        (9 / 2 : ℝ) * ((y - x) 1) ^ 2 := by positivity
    have h2 : 0 ≤ 6 * ((y - x) 0) ^ 2 + ((y - x) 0 - (y - x) 1) ^ 2 := by positivity
    constructor <;> linarith

/-! ### Descent Direction and Standard / Scaled Armijo Conditions -/

section ScalingAndArmijo

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Negative fractional gradient search direction $d^k = -g_k$. -/
@[expose] def cfagdDirection (g : E) : E := -g

omit [InnerProductSpace ℝ E] in
/-- Definitional unfolding of `cfagdDirection`. -/
lemma cfagdDirection_def (g : E) : cfagdDirection g = -g := rfl

omit [InnerProductSpace ℝ E] in
/-- Evaluation of `cfagdDirection`. -/
@[simp]
theorem cfagdDirection_apply (g : E) : cfagdDirection g = -g := rfl

/-- A vector `d` is a descent direction with respect to gradient `g` when `⟪g, d⟫_ℝ < 0`. -/
@[expose] def IsDescentDirection (g d : E) : Prop :=
  ⟪g, d⟫_ℝ < 0

/-- Definitional unfolding of `IsDescentDirection`. -/
lemma isDescentDirection_def (g d : E) :
    IsDescentDirection g d = (⟪g, d⟫_ℝ < 0) := rfl

/-- Characterization of `IsDescentDirection`. -/
@[simp]
theorem isDescentDirection_iff (g d : E) :
    IsDescentDirection g d ↔ ⟪g, d⟫_ℝ < 0 := Iff.rfl

/-- For any nonzero gradient `g`, `cfagdDirection g = -g` is a descent direction. -/
theorem isDescentDirection_cfagdDirection {g : E} (hg : g ≠ 0) :
    IsDescentDirection g (cfagdDirection g) := by
  rw [isDescentDirection_iff, cfagdDirection_apply, inner_neg_right, Left.neg_neg_iff]
  exact real_inner_self_pos.mpr hg

/-- Standard Armijo sufficient-decrease condition
$f(x + \eta d) \le f(x) + c_1 \eta \langle g, d \rangle_{\mathbb{R}}$. -/
@[expose] def SatisfiesStandardArmijo (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (η : ℝ) : Prop :=
  f (x + η • d) ≤ f x + c₁ * η * ⟪g, d⟫_ℝ

/-- Definitional unfolding of `SatisfiesStandardArmijo`. -/
lemma satisfiesStandardArmijo_def (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (η : ℝ) :
    SatisfiesStandardArmijo f g c₁ x d η = (f (x + η • d) ≤ f x + c₁ * η * ⟪g, d⟫_ℝ) := rfl

/-- Characterization of `SatisfiesStandardArmijo`. -/
@[simp]
theorem satisfiesStandardArmijo_iff (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (η : ℝ) :
    SatisfiesStandardArmijo f g c₁ x d η ↔ f (x + η • d) ≤ f x + c₁ * η * ⟪g, d⟫_ℝ := Iff.rfl

/-- Scaled Armijo sufficient-decrease condition (`\eqref{eq6}`)
$f(x + \varsigma \eta d) \le f(x) + c_1 \varsigma \eta \langle g, d \rangle_{\mathbb{R}}$. -/
@[expose] def SatisfiesScaledArmijo (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (ς η : ℝ) : Prop :=
  f (x + (ς * η) • d) ≤ f x + c₁ * ς * η * ⟪g, d⟫_ℝ

/-- Definitional unfolding of `SatisfiesScaledArmijo`. -/
lemma satisfiesScaledArmijo_def (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (ς η : ℝ) :
    SatisfiesScaledArmijo f g c₁ x d ς η =
      (f (x + (ς * η) • d) ≤ f x + c₁ * ς * η * ⟪g, d⟫_ℝ) := rfl

/-- Characterization of `SatisfiesScaledArmijo`. -/
@[simp]
theorem satisfiesScaledArmijo_iff (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (ς η : ℝ) :
    SatisfiesScaledArmijo f g c₁ x d ς η ↔
      f (x + (ς * η) • d) ≤ f x + c₁ * ς * η * ⟪g, d⟫_ℝ := Iff.rfl

/-- `SatisfiesScaledArmijo` with scaling `ς` is equivalent to `SatisfiesStandardArmijo` with
step size `ς * η`. -/
theorem satisfiesScaledArmijo_iff_standard (f : E → ℝ) (g : E) (c₁ : ℝ) (x d : E) (ς η : ℝ) :
    SatisfiesScaledArmijo f g c₁ x d ς η ↔ SatisfiesStandardArmijo f g c₁ x d (ς * η) := by
  simp only [satisfiesScaledArmijo_iff, satisfiesStandardArmijo_iff]
  ring_nf

/-! ### Quadratic Scaling Model and Step-Reduction Bounds -/

/-- Quadratic step-scaling model
$\mathcal{A}_k(\varsigma) = (1 - \varsigma) a - \frac{1}{2}(1 - \varsigma^2) b$
comparing the scaled step $x + \varsigma \eta d$ with the unscaled step $x + \eta d$. -/
@[expose] noncomputable def accelModel (a b ς : ℝ) : ℝ :=
  (1 - ς) * a - (1 / 2) * (1 - ς ^ 2) * b

/-- Definitional unfolding of `accelModel`. -/
lemma accelModel_def (a b ς : ℝ) :
    accelModel a b ς = (1 - ς) * a - (1 / 2) * (1 - ς ^ 2) * b := rfl

/-- Evaluation of `accelModel`. -/
@[simp]
theorem accelModel_apply (a b ς : ℝ) :
    accelModel a b ς = (1 - ς) * a - (1 / 2) * (1 - ς ^ 2) * b := rfl

/-- At `ς = 1` (no scaling), `accelModel a b 1` vanishes. -/
theorem accelModel_one (a b : ℝ) : accelModel a b 1 = 0 := by
  rw [accelModel_def]
  ring

/-- At `ς = 0`, `accelModel a b 0` equals `a - b / 2`. -/
theorem accelModel_zero (a b : ℝ) : accelModel a b 0 = a - (1 / 2) * b := by
  rw [accelModel_def]
  ring

/-- Exact difference between the second-order Taylor expansions at `x + (ς * η) • d` and
`x + η • d` expressed via `accelModel` (`\eqref{equation3}`, `\eqref{equation4}`,
`\eqref{equation5}`). -/
theorem taylor_scaled_eq_unscaled_add_accelModel
    {f : E → ℝ} {g : E → E} {C η ς quadCurv : ℝ} {x d : E}
    (h1 : f (x + η • d) = f x + η * ⟪g x, d⟫_ℝ + (1 / 2) * C * η ^ 2 * quadCurv)
    (h2 : f (x + (ς * η) • d) =
      f x + ς * η * ⟪g x, d⟫_ℝ + (1 / 2) * C * ς ^ 2 * η ^ 2 * quadCurv) :
    f (x + (ς * η) • d) =
      f (x + η • d) + accelModel (-η * ⟪g x, d⟫_ℝ) (C * η ^ 2 * quadCurv) ς := by
  rw [h1, h2, accelModel_def]
  ring

/-- For `d = cfagdDirection g = -g`, the linear model coefficient `-η * ⟪g, d⟫_ℝ` equals
`η * ‖g‖ ^ 2`. -/
theorem accelA_eq_eta_norm_sq (g : E) (η : ℝ) :
    -η * ⟪g, cfagdDirection g⟫_ℝ = η * ‖g‖ ^ 2 := by
  rw [cfagdDirection_apply, inner_neg_right, real_inner_self_eq_norm_sq]
  ring

/-- Whenever `0 ≤ η` and `d` is a descent direction for `g`, the linear model coefficient
`-η * ⟪g, d⟫_ℝ` is nonnegative. -/
theorem accelA_nonneg_of_descent {g d : E} {η : ℝ} (hη : 0 ≤ η) (hd : IsDescentDirection g d) :
    0 ≤ -η * ⟪g, d⟫_ℝ := by
  rw [isDescentDirection_iff] at hd
  nlinarith

/-- For `0 < b`, `accelModel a b` is strictly convex on `ℝ`. -/
theorem strictConvexOn_accelModel {a b : ℝ} (hb : 0 < b) :
    StrictConvexOn ℝ Set.univ (accelModel a b) := by
  refine ⟨convex_univ, fun x _ y _ hxy u v hu hv huv ↦ ?_⟩
  simp only [smul_eq_mul, accelModel_def]
  have hu_eq : u = 1 - v := by linarith
  have hdiff :
      u * ((1 - x) * a - (1 / 2) * (1 - x ^ 2) * b) +
        v * ((1 - y) * a - (1 / 2) * (1 - y ^ 2) * b) -
        ((1 - (u * x + v * y)) * a - (1 / 2) * (1 - (u * x + v * y) ^ 2) * b) =
      (1 / 2) * b * u * v * (x - y) ^ 2 := by
    subst hu_eq
    ring
  have hne : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have hpos : 0 < (1 / 2) * b * u * v * (x - y) ^ 2 := by positivity
  linarith

/-- Optimal scaling factor $\varsigma_m = a / b$ minimizing `accelModel a b`. -/
@[expose] noncomputable def optimalScaling (a b : ℝ) : ℝ := a / b

/-- Definitional unfolding of `optimalScaling`. -/
lemma optimalScaling_def (a b : ℝ) : optimalScaling a b = a / b := rfl

/-- Evaluation of `optimalScaling`. -/
@[simp]
theorem optimalScaling_apply (a b : ℝ) : optimalScaling a b = a / b := rfl

/-- Completing-the-square identity for `accelModel a b` around `optimalScaling a b`. -/
theorem accelModel_eq_min_add_sq (a : ℝ) {b : ℝ} (hb : b ≠ 0) (ς : ℝ) :
    accelModel a b ς =
      -((a - b) ^ 2 / (2 * b)) + (b / 2) * (ς - optimalScaling a b) ^ 2 := by
  rw [accelModel_def, optimalScaling_def]
  field_simp
  ring

/-- Exact value of `accelModel a b` at `optimalScaling a b`:
$\mathcal{A}(a/b) = -\frac{(a - b)^2}{2b}$. -/
theorem accelModel_optimalScaling (a : ℝ) {b : ℝ} (hb : b ≠ 0) :
    accelModel a b (optimalScaling a b) = -((a - b) ^ 2 / (2 * b)) := by
  rw [accelModel_eq_min_add_sq a hb]
  ring

/-- For `0 < b`, the optimal scaling model value `accelModel a b (optimalScaling a b)` is
nonpositive. -/
theorem accelModel_optimalScaling_nonpos (a : ℝ) {b : ℝ} (hb : 0 < b) :
    accelModel a b (optimalScaling a b) ≤ 0 := by
  rw [accelModel_optimalScaling a hb.ne']
  have hnum : 0 ≤ (a - b) ^ 2 := sq_nonneg _
  have hden : 0 < 2 * b := by linarith
  have hdiv : 0 ≤ (a - b) ^ 2 / (2 * b) := div_nonneg hnum hden.le
  linarith

/-- When `0 < b` and `a ≠ b`, the optimal scaling model value `accelModel a b (optimalScaling a b)`
is strictly negative. -/
theorem accelModel_optimalScaling_neg {a b : ℝ} (hb : 0 < b) (hab : a ≠ b) :
    accelModel a b (optimalScaling a b) < 0 := by
  rw [accelModel_optimalScaling a hb.ne']
  have hnum : 0 < (a - b) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hab)
  have hden : 0 < 2 * b := by linarith
  have hdiv : 0 < (a - b) ^ 2 / (2 * b) := div_pos hnum hden
  linarith

/-- Global optimality of `optimalScaling a b` for `accelModel a b` when `0 < b`. -/
theorem accelModel_optimalScaling_le (a : ℝ) {b : ℝ} (hb : 0 < b) (ς : ℝ) :
    accelModel a b (optimalScaling a b) ≤ accelModel a b ς := by
  rw [accelModel_optimalScaling a hb.ne', accelModel_eq_min_add_sq a hb.ne' ς]
  have hsq : 0 ≤ (b / 2) * (ς - optimalScaling a b) ^ 2 := by positivity
  linarith

/-- Strict global optimality of `optimalScaling a b` among all `ς ≠ optimalScaling a b` when
`0 < b`. -/
theorem accelModel_optimalScaling_lt {a b : ℝ} (hb : 0 < b) {ς : ℝ}
    (hς : ς ≠ optimalScaling a b) :
    accelModel a b (optimalScaling a b) < accelModel a b ς := by
  rw [accelModel_optimalScaling a hb.ne', accelModel_eq_min_add_sq a hb.ne' ς]
  have hne : ς - optimalScaling a b ≠ 0 := sub_ne_zero.mpr hς
  have hsq : 0 < (b / 2) * (ς - optimalScaling a b) ^ 2 := by positivity
  linarith

/-- Combined step-reduction inequality (`\eqref{equation6}`): combining standard Armijo descent at
step `η` with optimal scaling `ς_m = a / b` yields
`f (x + (ς_m * η) • d) ≤ f x - (c₁ * a + (a - b) ^ 2 / (2 * b)) ≤ f x`. -/
theorem scaled_step_descent_bound
    {f : E → ℝ} {g : E} {c₁ a b η : ℝ} {x d : E}
    (hArmijo : SatisfiesStandardArmijo f g c₁ x d η)
    (hTaylor : f (x + (optimalScaling a b * η) • d) =
      f (x + η • d) + accelModel a b (optimalScaling a b))
    (ha : a = -η * ⟪g, d⟫_ℝ)
    (hb : 0 < b) (hc₁ : 0 ≤ c₁) (ha_nonneg : 0 ≤ a) :
    f (x + (optimalScaling a b * η) • d) ≤ f x - (c₁ * a + (a - b) ^ 2 / (2 * b)) ∧
      f x - (c₁ * a + (a - b) ^ 2 / (2 * b)) ≤ f x := by
  rw [satisfiesStandardArmijo_iff] at hArmijo
  have hmodel := accelModel_optimalScaling a hb.ne'
  have hca : c₁ * η * ⟪g, d⟫_ℝ = -(c₁ * a) := by
    rw [ha]
    ring
  have hnonneg1 : 0 ≤ c₁ * a := mul_nonneg hc₁ ha_nonneg
  have hnonneg2 : 0 ≤ (a - b) ^ 2 / (2 * b) := by positivity
  constructor <;> linarith

/-! ### Step-Size Admissibility Bounds -/

/-- Explicit step-size admissibility threshold: given a quadratic
Taylor upper estimate at `x + (ς * η) • d` with `0 < ς` and `0 < η`, the scaled Armijo
inequality holds whenever `0 < C * quadCurv` and
`ς * η ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (C * quadCurv)`. -/
theorem lemma32_stepsize_bound
    {f : E → ℝ} {g : E} {c₁ C ς η quadCurv : ℝ} {x d : E}
    (hTaylor : f (x + (ς * η) • d) ≤
      f x + ς * η * ⟪g, d⟫_ℝ + (1 / 2) * C * ς ^ 2 * η ^ 2 * quadCurv)
    (hς : 0 < ς) (hη : 0 < η)
    (hcurv : 0 < C * quadCurv)
    (hbnd : ς * η ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (C * quadCurv)) :
    SatisfiesScaledArmijo f g c₁ x d ς η := by
  rw [satisfiesScaledArmijo_iff]
  have h1 : C * quadCurv * (ς * η) ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) := by
    have hmul := (le_div_iff₀ hcurv).mp hbnd
    linarith
  have hstep : 0 < ς * η := mul_pos hς hη
  have h2 : (1 / 2) * C * ς ^ 2 * η ^ 2 * quadCurv ≤ (1 - c₁) * (-⟪g, d⟫_ℝ) * (ς * η) := by
    have hprod : C * quadCurv * (ς * η) * ((1 / 2) * (ς * η)) ≤
        2 * (1 - c₁) * (-⟪g, d⟫_ℝ) * ((1 / 2) * (ς * η)) :=
      mul_le_mul_of_nonneg_right h1 (by positivity)
    linarith
  have hlin : c₁ * ς * η * ⟪g, d⟫_ℝ =
      ς * η * ⟪g, d⟫_ℝ + (1 - c₁) * (-⟪g, d⟫_ℝ) * (ς * η) := by
    ring
  linarith

/-- Unconditional step-size admissibility when the curvature term `C * quadCurv ≤ 0`: for any
descent direction `d` and `c₁ < 1`, `SatisfiesScaledArmijo` holds for all `0 < ς` and `0 < η`. -/
theorem lemma32_stepsize_of_nonpos_curv
    {f : E → ℝ} {g : E} {c₁ C ς η quadCurv : ℝ} {x d : E}
    (hTaylor : f (x + (ς * η) • d) ≤
      f x + ς * η * ⟪g, d⟫_ℝ + (1 / 2) * C * ς ^ 2 * η ^ 2 * quadCurv)
    (hc₁ : c₁ < 1) (hς : 0 < ς) (hη : 0 < η)
    (hd : IsDescentDirection g d) (hcurv : C * quadCurv ≤ 0) :
    SatisfiesScaledArmijo f g c₁ x d ς η := by
  rw [satisfiesScaledArmijo_iff]
  rw [isDescentDirection_iff] at hd
  have hstep : 0 < ς * η := mul_pos hς hη
  have hquad_nonpos : (1 / 2) * C * ς ^ 2 * η ^ 2 * quadCurv ≤ 0 := by
    have hsq : 0 ≤ (1 / 2) * (ς * η) ^ 2 := by positivity
    have hmul : C * quadCurv * ((1 / 2) * (ς * η) ^ 2) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg hcurv hsq
    linarith
  have hlin_neg : (1 - c₁) * (ς * η) * ⟪g, d⟫_ℝ < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (sub_pos.mpr hc₁) hstep) hd
  linarith

/-- Existential step-size admissibility from a local quadratic upper bound along `x + (ς * η) • d`:
for any descent direction `d` and `c₁ < 1`, there exists `η₀ > 0` such that `SatisfiesScaledArmijo`
holds for all `η ∈ Set.Ioo 0 η₀`. -/
theorem lemma32_exists_stepsize_of_quadUpper
    {f : E → ℝ} {g : E} {c₁ ς δ M : ℝ} {x d : E}
    (hδ : 0 < δ)
    (hquad : ∀ η ∈ Set.Ioo 0 δ,
      f (x + (ς * η) • d) ≤ f x + ς * η * ⟪g, d⟫_ℝ + (1 / 2) * M * (ς * η) ^ 2)
    (hc₁ : c₁ < 1) (hς : 0 < ς) (hd : IsDescentDirection g d) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, SatisfiesScaledArmijo f g c₁ x d ς η := by
  by_cases hM : M ≤ 0
  · refine ⟨δ, hδ, fun η hη ↦ ?_⟩
    have ht : f (x + (ς * η) • d) ≤
        f x + ς * η * ⟪g, d⟫_ℝ + (1 / 2) * 1 * ς ^ 2 * η ^ 2 * M := by
      have hq := hquad η hη
      linarith
    exact lemma32_stepsize_of_nonpos_curv ht hc₁ hς hη.1 hd (by linarith)
  · push Not at hM
    rw [isDescentDirection_iff] at hd
    have hnum : 0 < 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) := by
      have : 0 < 1 - c₁ := sub_pos.mpr hc₁
      have : 0 < -⟪g, d⟫_ℝ := neg_pos.mpr hd
      positivity
    have hden : 0 < ς * M := mul_pos hς hM
    refine ⟨min δ (2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (ς * M)),
      lt_min hδ (div_pos hnum hden), fun η hη ↦ ?_⟩
    have hη_lt_δ : η < δ := lt_of_lt_of_le hη.2 (min_le_left _ _)
    have hη_le_thr : η ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (ς * M) :=
      le_of_lt (lt_of_lt_of_le hη.2 (min_le_right _ _))
    have ht : f (x + (ς * η) • d) ≤
        f x + ς * η * ⟪g, d⟫_ℝ + (1 / 2) * 1 * ς ^ 2 * η ^ 2 * M := by
      have hq := hquad η ⟨hη.1, hη_lt_δ⟩
      linarith
    have hbnd : ς * η ≤ 2 * (1 - c₁) * (-⟪g, d⟫_ℝ) / (1 * M) := by
      rw [one_mul, le_div_iff₀ hM]
      have hmul := (le_div_iff₀ hden).mp hη_le_thr
      linarith
    exact lemma32_stepsize_bound ht hς hη.1 (by linarith) hbnd

/-- Existential step-size admissibility directly from a second-order
Caputo Taylor expansion on a convex neighborhood `s` of `x` with bounded directional curvature:
there exists `η₀ > 0` such that `SatisfiesScaledArmijo` holds for all `η ∈ Set.Ioo 0 η₀`. -/
theorem lemma32_exists_stepsize
    {f : E → ℝ} {grad : E → E} {C c₁ ς : ℝ} {H : E → E →L[ℝ] E} {s : Set E} {x d : E}
    (hs_nhds : s ∈ 𝓝 x) (hs_conv : Convex ℝ s)
    (htaylor : HasCaputoTaylorExpansionOn f grad C H s)
    (hcurv : ∃ M : ℝ, ∀ z ∈ s, C * ⟪H z d, d⟫_ℝ ≤ M)
    (hc₁ : c₁ < 1) (hς : 0 < ς) (hd : IsDescentDirection (grad x) d) :
    ∃ η₀ > 0, ∀ η ∈ Set.Ioo 0 η₀, SatisfiesScaledArmijo f (grad x) c₁ x d ς η := by
  obtain ⟨M, hM⟩ := hcurv
  have hcont : ContinuousAt (fun η : ℝ ↦ x + (ς * η) • d) 0 := by
    fun_prop
  have hmem0 : x + (ς * (0 : ℝ)) • d ∈ s := by
    simpa using mem_of_mem_nhds hs_nhds
  obtain ⟨δ, hδ, hball⟩ := Metric.nhds_basis_ball.mem_iff.mp (hcont.preimage_mem_nhds
    (by simpa using hs_nhds))
  refine lemma32_exists_stepsize_of_quadUpper hδ (M := M) ?_ hc₁ hς hd
  intro η hη
  have hη_ball : η ∈ Metric.ball (0 : ℝ) δ := by
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_pos hη.1]
    exact hη.2
  have hy_mem : x + (ς * η) • d ∈ s := hball hη_ball
  obtain ⟨t, ht, hEq⟩ := htaylor x (mem_of_mem_nhds hs_nhds) (x + (ς * η) • d) hy_mem
  have hz_mem : x + t • ((ς * η) • d) ∈ s := by
    have hcomb : (1 - t) • x + t • (x + (ς * η) • d) ∈ s :=
      hs_conv (mem_of_mem_nhds hs_nhds) hy_mem (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel 1 t)
    convert hcomb using 1
    rw [smul_add, sub_smul, one_smul]
    abel
  rw [add_sub_cancel_left, real_inner_smul_right, map_smul, real_inner_smul_left,
    real_inner_smul_right] at hEq
  have hcurv_z := hM (x + t • ((ς * η) • d)) hz_mem
  have hsq : 0 ≤ (1 / 2) * (ς * η) ^ 2 := by positivity
  have hmul : C * ⟪H (x + t • ((ς * η) • d)) d, d⟫_ℝ * ((1 / 2) * (ς * η) ^ 2) ≤
      M * ((1 / 2) * (ς * η) ^ 2) :=
    mul_le_mul_of_nonneg_right hcurv_z hsq
  linarith

/-! ### Hessian-Free Secant Curvature Derivation -/

/-- Secant gradient difference identity along $x = z + \eta d$: if $g(x) = g(z) + C \eta H d$,
then $y = g(z) - g(x) = -(C \eta) H d$. -/
theorem secant_grad_diff_eq {g : E → E} {H : E →L[ℝ] E} {z d : E} {C η : ℝ}
    (hgrad : g (z + η • d) = g z + (C * η) • H d) :
    g z - g (z + η • d) = -(C * η) • H d := by
  rw [hgrad, neg_smul]
  abel

/-- Hessian-free secant curvature formula (`main.tex:356-399`): given $y = g(z) - g(x) =
-(C \eta) H d$, the directional curvature term $b = C \eta^2 \langle H d, d \rangle_{\mathbb{R}}$
equals $-\eta \langle y, d \rangle_{\mathbb{R}}$. -/
theorem secant_curvature_eq {H : E →L[ℝ] E} {y d : E} {C η : ℝ}
    (hy : y = -(C * η) • H d) :
    -(η * ⟪y, d⟫_ℝ) = C * η ^ 2 * ⟪H d, d⟫_ℝ := by
  rw [hy, real_inner_smul_left]
  ring

/-- Combined Hessian-free secant curvature derivation from the gradient-difference Taylor
expansion along $x = z + \eta d$. -/
theorem secant_curvature_of_grad_taylor {g : E → E} {H : E →L[ℝ] E} {x z d : E} {C η : ℝ}
    (hx : x = z + η • d) (hgrad : g x = g z + (C * η) • H d) :
    -(η * ⟪g z - g x, d⟫_ℝ) = C * η ^ 2 * ⟪H d, d⟫_ℝ := by
  subst hx
  exact secant_curvature_eq (secant_grad_diff_eq hgrad)

end ScalingAndArmijo

end Papers.arxiv_2608_24766
