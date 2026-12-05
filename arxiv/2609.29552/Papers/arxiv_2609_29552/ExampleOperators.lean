module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ba Khiet Le, Minh Thuan Tran, Thi Thanh
   Tien Pham, Kim Thuong Vo, "Reducing the Lipschitz Constant in Tseng Algorithm and the
   Convergence Analysis", arXiv:2609.29552, https://arxiv.org/abs/2609.29552v1. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MonotoneOperator.ResolventCalculus
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Concrete Splitting Operators and Parameter Bounds on $\mathbb{R}^3$

Concrete linear, diagonal, and nonlinear trigonometric operators on Euclidean $3$-space
`EuclideanSpace ℝ (Fin 3)` illustrating Tseng's forward-backward-forward splitting for monotone
sums with non-monotone summands (`arXiv:2609.29552v1`).

## Main declarations

* `exampleTrigOp`, `not_isMonotoneOperator_exampleTrigOp`,
  `lipschitzWith_exampleTrigOp`,
  `isLeast_lipschitzWith_exampleTrigOp`: shared non-monotone perturbation $B$
  and its sharp $\frac{1}{5}$-Lipschitz constant.
* `example1Matrix`, `example1LinearOp`,
  `example1SumOp`,
  `not_isStronglyMonotoneOperator_example1SumOp_433`,
  `not_lipschitzWith_example1SumOp_967`: Example 1 operators and counterexamples
  refuting $\mu = 4.33$ and $L = 9.67$.
* `isStronglyMonotoneOperator_example1SumOp`,
  `example1SharpStrongMono`,
  `isGreatest_isStronglyMonotoneOperator_example1SumOp`,
  `lipschitzWith_example1SumOp`, `example1SharpLipschitz`,
  `isLeast_lipschitzWith_example1SumOp`,
  `existsUnique_resolvent_example1LinearOp`,
  `existsUnique_example1SumOp_eq_zero`: repaired bounds, exact extremal
  constants, maximal monotonicity, resolvent well-posedness, and unique zero of Example 1.
* `exampleStiffDiagOp`, `exampleStiffSumOp`,
  `exampleStiffDiagResolvent`,
  `isMonotoneOperator_exampleStiffSumOp`,
  `lipschitzWith_exampleStiffSumOp`,
  `not_isStronglyMonotoneOperator_exampleStiffSumOp`,
  `not_lipschitzWith_exampleStiffSumOp_of_lt`,
  `existsUnique_zero_exampleStiffSumOp`,
  `existsUnique_resolvent_exampleStiffDiagOp`: stiff diagonal family
  $A_M = \mathrm{diag}(\frac{1}{5}, 5, M)$ for $M \ge 5$ (Examples 2–4), monotonicity without
  strong monotonicity, Lipschitz lower bound $\ge M$, unique zero in $(-1, 1)^3$, and closed-form
  resolvent.

## Source correspondence

Anchored to `LTTT_2026.tex` (`\label{sec5}`, lines 521–767):
* Shared trigonometric perturbation $B$ (lines 533–538, 585, 648, 713–718): Section 1 declarations.
* Example 1 (lines 523–579): Section 2 declarations.
* Examples 2, 3, and 4 (lines 582–767, covering $M = 100$ and $M = 10^{10}$): Section 3
  declarations.

## Formalization Notes

In `LTTT_2026.tex` (`arXiv:2609.29552v1`), Section 4, Example 1 (line 540), the
text states that for
$A = \begin{bsmallmatrix} 8 & 2 & 1 \\ 2 & 6 & 1 \\ 1 & 1 & 5 \end{bsmallmatrix}$
and $B(x) = (0.2 \sin x_1, 0.1 \cos x_3, 0.2 \cos x_2)$, the sum $A + B$ is $4.33$-strongly
monotone and $9.67$-Lipschitz continuous on $\mathbb{R}^3$. Here $A$ has exact eigenvalues
$7 - \sqrt{7} \approx 4.3542$, $5$, and $7 + \sqrt{7} \approx 9.6458$, whereas the perturbation $B$
has sharp Lipschitz constant $0.2$ (`isLeast_lipschitzWith_exampleTrigOp`) and shifts the extreme
singular values and symmetric-part eigenvalues of $D(A + B)$ by more than the $\approx 0.024$
margin separating $(7 \mp \sqrt{7})$ from $(4.33, 9.67)$. Consequently, on
`EuclideanSpace ℝ (Fin 3)`, $A + B$ is neither $4.33$-strongly monotone
(`not_isStronglyMonotoneOperator_example1SumOp_433`) nor $9.67$-Lipschitz continuous
(`not_lipschitzWith_example1SumOp_967`). Its sharp strong-monotonicity modulus
`example1SharpStrongMono` lies in $[4.20, 4.21)$ (`isStronglyMonotoneOperator_example1SumOp`,
`not_isStronglyMonotoneOperator_example1SumOp_421`), and its sharp Lipschitz constant
`example1SharpLipschitz` lies in $(9.82, 9.83]$ (`not_lipschitzWith_example1SumOp_982`,
`lipschitzWith_example1SumOp`), under which all splitting and convergence conclusions of Example 1
remain valid.
-/

@[expose] public section

open Set
open scoped InnerProductSpace NNReal

namespace Papers.arxiv_2609_29552

open MonotoneOperator

/-! ### Coordinate Helpers on `EuclideanSpace ℝ (Fin 3)` -/

private lemma euclidean3_norm_sq (x : EuclideanSpace ℝ (Fin 3)) :
    ‖x‖ ^ 2 = x.ofLp 0 ^ 2 + x.ofLp 1 ^ 2 + x.ofLp 2 ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_three]
  simp [Real.norm_eq_abs, sq_abs, add_assoc]

private lemma euclidean3_dist_sq (x y : EuclideanSpace ℝ (Fin 3)) :
    dist x y ^ 2 =
      (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 + (x.ofLp 2 - y.ofLp 2) ^ 2 := by
  rw [dist_eq_norm, euclidean3_norm_sq]
  rfl

private lemma euclidean3_inner (x y : EuclideanSpace ℝ (Fin 3)) :
    ⟪x, y⟫_ℝ = x.ofLp 0 * y.ofLp 0 + x.ofLp 1 * y.ofLp 1 + x.ofLp 2 * y.ofLp 2 := by
  rw [PiLp.inner_apply, Fin.sum_univ_three]
  simp [mul_comm, add_assoc]

private lemma vec3_zero (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 0 = a := rfl
private lemma vec3_one (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 1 = b := rfl
private lemma vec3_two (a b c : ℝ) : (![a, b, c] : Fin 3 → ℝ) 2 = c := rfl

/-! ### 1. Nonlinear Trigonometric Perturbation $B$ -/

/-- Nonlinear trigonometric operator
$B(x) = \bigl(\frac{1}{5}\sin x_0,\, \frac{1}{10}\cos x_2,\, \frac{1}{5}\cos x_1\bigr)$ on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleTrigOp (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 5 : ℝ) * Real.sin (x.ofLp 0),
    (1 / 10 : ℝ) * Real.cos (x.ofLp 2),
    (1 / 5 : ℝ) * Real.cos (x.ofLp 1)]
/-- Definitional formula for `exampleTrigOp`. -/
theorem exampleTrigOp_def (x : EuclideanSpace ℝ (Fin 3)) :
    exampleTrigOp x =
      WithLp.toLp 2 ![(1 / 5 : ℝ) * Real.sin (x.ofLp 0),
        (1 / 10 : ℝ) * Real.cos (x.ofLp 2),
        (1 / 5 : ℝ) * Real.cos (x.ofLp 1)] := rfl
/-- First coordinate of `exampleTrigOp x`. -/
@[simp, grind =] theorem exampleTrigOp_ofLp_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleTrigOp x).ofLp 0 = (1 / 5 : ℝ) * Real.sin (x.ofLp 0) := rfl
/-- Second coordinate of `exampleTrigOp x`. -/
@[simp, grind =] theorem exampleTrigOp_ofLp_one (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleTrigOp x).ofLp 1 = (1 / 10 : ℝ) * Real.cos (x.ofLp 2) := rfl
/-- Third coordinate of `exampleTrigOp x`. -/
@[simp, grind =] theorem exampleTrigOp_ofLp_two (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleTrigOp x).ofLp 2 = (1 / 5 : ℝ) * Real.cos (x.ofLp 1) := rfl

/-- The nonlinear trigonometric perturbation `exampleTrigOp` is not a monotone operator on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isMonotoneOperator_exampleTrigOp : ¬ IsMonotoneOperator exampleTrigOp := by
  intro hmono
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi / 2, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![3 * Real.pi / 2, 0, 0]
  have hxy : 0 ≤ ⟪exampleTrigOp x - exampleTrigOp y, x - y⟫_ℝ := hmono x y
  have hsin : Real.sin (3 * Real.pi / 2) = -1 := by
    rw [show 3 * Real.pi / 2 = Real.pi + Real.pi / 2 by ring, Real.sin_add, Real.sin_pi,
      Real.cos_pi, Real.sin_pi_div_two, Real.cos_pi_div_two]
    ring
  rw [euclidean3_inner] at hxy
  simp only [PiLp.sub_apply, exampleTrigOp_ofLp_zero, exampleTrigOp_ofLp_one,
    exampleTrigOp_ofLp_two, x, y, vec3_zero, vec3_one, vec3_two,
    Real.sin_pi_div_two, hsin, sub_self, mul_zero, add_zero] at hxy
  nlinarith [Real.pi_pos]

/-- The set-valued lift `ofFun exampleTrigOp` is not monotone on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isSetMonotone_ofFun_exampleTrigOp : ¬ IsSetMonotone (ofFun exampleTrigOp) := by
  rw [isSetMonotone_ofFun_iff]
  exact not_isMonotoneOperator_exampleTrigOp

/-- The nonlinear trigonometric perturbation `exampleTrigOp` is $\frac{1}{5}$-Lipschitz on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_exampleTrigOp : LipschitzWith (1 / 5 : NNReal) exampleTrigOp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have h0 : |Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)| ≤ |x.ofLp 0 - y.ofLp 0| :=
    Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0)
  have h1 : |Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)| ≤ |x.ofLp 1 - y.ofLp 1| :=
    Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1)
  have h2 : |Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)| ≤ |x.ofLp 2 - y.ofLp 2| :=
    Real.abs_cos_sub_cos_le (x.ofLp 2) (y.ofLp 2)
  have hsq0 : (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) ^ 2 ≤ (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h0 2
  have hsq1 : (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) ^ 2 ≤ (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h1 2
  have hsq2 : (Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)) ^ 2 ≤ (x.ofLp 2 - y.ofLp 2) ^ 2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) h2 2
  have hrhs_nn : 0 ≤ ((1 / 5 : NNReal) : ℝ) * dist x y := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs_nn, mul_pow, euclidean3_dist_sq, euclidean3_dist_sq]
  simp only [exampleTrigOp_ofLp_zero, exampleTrigOp_ofLp_one, exampleTrigOp_ofLp_two,
    NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
  nlinarith [sq_nonneg (x.ofLp 2 - y.ofLp 2)]

/-- The constant $\frac{1}{5}$ is the least Lipschitz constant of `exampleTrigOp` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isLeast_lipschitzWith_exampleTrigOp :
    IsLeast {L : NNReal | LipschitzWith L exampleTrigOp} (1 / 5 : NNReal) := by
  refine ⟨lipschitzWith_exampleTrigOp, fun L hL ↦ ?_⟩
  by_contra! hlt
  have hlt_real : (L : ℝ) < 1 / 5 := by exact_mod_cast hlt
  let δ : ℝ := 1 / 5 - (L : ℝ)
  have hδ_pos : 0 < δ := sub_pos.mpr hlt_real
  let t : ℝ := min 1 δ
  have ht_pos : 0 < t := lt_min zero_lt_one hδ_pos
  have ht_le_one : t ≤ 1 := min_le_left 1 δ
  have ht_le_δ : t ≤ δ := min_le_right 1 δ
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![t, 0, 0]
  have hdist := hL.dist_le_mul x 0
  have hsq : dist (exampleTrigOp x) (exampleTrigOp 0) ^ 2 ≤ ((L : ℝ) * dist x 0) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  rw [euclidean3_dist_sq, mul_pow, euclidean3_dist_sq] at hsq
  simp only [exampleTrigOp_ofLp_zero, exampleTrigOp_ofLp_one, exampleTrigOp_ofLp_two,
    PiLp.zero_apply, x, vec3_zero, vec3_one, vec3_two, Real.sin_zero, mul_zero,
    sub_zero, sub_self] at hsq
  have hsin_lb : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht_pos
  have ht_cube_le : t ^ 3 ≤ δ * t := by
    have ht_sq_le : t ^ 2 ≤ δ := by nlinarith
    nlinarith
  have hpos_lhs : (L : ℝ) * t < (1 / 5 : ℝ) * Real.sin t := by
    have hδ_def : δ = 1 / 5 - (L : ℝ) := rfl
    nlinarith
  have hnn_lhs : 0 ≤ (L : ℝ) * t := mul_nonneg L.coe_nonneg ht_pos.le
  have hlt_sq : ((L : ℝ) * t) ^ 2 < ((1 / 5 : ℝ) * Real.sin t) ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self hnn_lhs hpos_lhs
  linarith

/-! ### 2. Example 1 Operators, Parameter Counterexamples, and Repaired Bounds -/

/-- The symmetric positive-definite $3 \times 3$ matrix
$A = \begin{bsmallmatrix} 8 & 2 & 1 \\ 2 & 6 & 1 \\ 1 & 1 & 5 \end{bsmallmatrix}$ of Example 1. -/
def example1Matrix : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![8, 2, 1], ![2, 6, 1], ![1, 1, 5]]
/-- Definitional formula for `example1Matrix`. -/
theorem example1Matrix_def :
    example1Matrix = Matrix.of ![![8, 2, 1], ![2, 6, 1], ![1, 1, 5]] := rfl

/-- Linear operator $x \mapsto A x$ on `EuclideanSpace ℝ (Fin 3)` induced by `example1Matrix`. -/
noncomputable def example1LinearOp (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  Matrix.toEuclideanLin example1Matrix x
/-- Definitional formula for `example1LinearOp`. -/
theorem example1LinearOp_def (x : EuclideanSpace ℝ (Fin 3)) :
    example1LinearOp x = Matrix.toEuclideanLin example1Matrix x := rfl
/-- First coordinate of `example1LinearOp x`. -/
@[simp, grind =] theorem example1LinearOp_ofLp_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (example1LinearOp x).ofLp 0 = 8 * x.ofLp 0 + 2 * x.ofLp 1 + x.ofLp 2 := by
  simp [example1LinearOp_def, example1Matrix_def, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_three, add_assoc]
/-- Second coordinate of `example1LinearOp x`. -/
@[simp, grind =] theorem example1LinearOp_ofLp_one (x : EuclideanSpace ℝ (Fin 3)) :
    (example1LinearOp x).ofLp 1 = 2 * x.ofLp 0 + 6 * x.ofLp 1 + x.ofLp 2 := by
  simp [example1LinearOp_def, example1Matrix_def, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_three, add_assoc]
/-- Third coordinate of `example1LinearOp x`. -/
@[simp, grind =] theorem example1LinearOp_ofLp_two (x : EuclideanSpace ℝ (Fin 3)) :
    (example1LinearOp x).ofLp 2 = x.ofLp 0 + x.ofLp 1 + 5 * x.ofLp 2 := by
  simp [example1LinearOp_def, example1Matrix_def, Matrix.toLpLin_apply, dotProduct,
    Fin.sum_univ_three, add_assoc]

/-- Perturbed sum operator $(A + B)(x) = A x + B(x)$ of Example 1 on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def example1SumOp (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  example1LinearOp x + exampleTrigOp x
/-- Definitional formula for `example1SumOp`. -/
theorem example1SumOp_def (x : EuclideanSpace ℝ (Fin 3)) :
    example1SumOp x = example1LinearOp x + exampleTrigOp x := rfl
/-- First coordinate of `example1SumOp x`. -/
@[simp, grind =] theorem example1SumOp_ofLp_zero (x : EuclideanSpace ℝ (Fin 3)) :
    (example1SumOp x).ofLp 0 =
      8 * x.ofLp 0 + 2 * x.ofLp 1 + x.ofLp 2 + (1 / 5 : ℝ) * Real.sin (x.ofLp 0) := by
  simp [example1SumOp_def]
/-- Second coordinate of `example1SumOp x`. -/
@[simp, grind =] theorem example1SumOp_ofLp_one (x : EuclideanSpace ℝ (Fin 3)) :
    (example1SumOp x).ofLp 1 =
      2 * x.ofLp 0 + 6 * x.ofLp 1 + x.ofLp 2 + (1 / 10 : ℝ) * Real.cos (x.ofLp 2) := by
  simp [example1SumOp_def]
/-- Third coordinate of `example1SumOp x`. -/
@[simp, grind =] theorem example1SumOp_ofLp_two (x : EuclideanSpace ℝ (Fin 3)) :
    (example1SumOp x).ofLp 2 =
      x.ofLp 0 + x.ofLp 1 + 5 * x.ofLp 2 + (1 / 5 : ℝ) * Real.cos (x.ofLp 1) := by
  simp [example1SumOp_def]

private lemma sin_pi_add (t : ℝ) : Real.sin (Real.pi + t) = -Real.sin t := by
  rw [Real.sin_add, Real.sin_pi, Real.cos_pi]; ring

private lemma cos_neg_pi_div_two_add (t : ℝ) : Real.cos (-Real.pi / 2 + t) = Real.sin t := by
  rw [show -Real.pi / 2 + t = -(Real.pi / 2 - t) by ring, Real.cos_neg, Real.cos_sub,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

private lemma cos_neg_pi_div_two_sub (t : ℝ) : Real.cos (-Real.pi / 2 - t) = -Real.sin t := by
  rw [show -Real.pi / 2 - t = -(Real.pi / 2 + t) by ring, Real.cos_neg, Real.cos_add,
    Real.cos_pi_div_two, Real.sin_pi_div_two]
  ring

/-- The Example 1 sum operator `example1SumOp` is not $\frac{421}{100}$-strongly monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isStronglyMonotoneOperator_example1SumOp_421 :
    ¬ IsStronglyMonotoneOperator (421 / 100 : ℝ) example1SumOp := by
  intro hsm
  let x : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.pi + 1 / 10, -Real.pi / 2 - 2 / 5, -Real.pi / 2 + 9 / 20]
  let y : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![Real.pi - 1 / 10, -Real.pi / 2 + 2 / 5, -Real.pi / 2 - 9 / 20]
  have hineq := hsm x y
  rw [euclidean3_inner, euclidean3_norm_sq] at hineq
  simp only [PiLp.sub_apply, example1SumOp_ofLp_zero, example1SumOp_ofLp_one,
    example1SumOp_ofLp_two, x, y, vec3_zero, vec3_one, vec3_two,
    sin_pi_add, Real.sin_pi_sub, cos_neg_pi_div_two_add, cos_neg_pi_div_two_sub] at hineq
  have hlb0 : (1 / 10 : ℝ) - (1 / 10 : ℝ) ^ 3 / 6 < Real.sin (1 / 10) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hlb1 : (2 / 5 : ℝ) - (2 / 5 : ℝ) ^ 3 / 6 < Real.sin (2 / 5) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hlb2 : (9 / 20 : ℝ) - (9 / 20 : ℝ) ^ 3 / 6 < Real.sin (9 / 20) :=
    Real.sin_gt_sub_cube (by norm_num)
  linarith

/-- Disproof of $\frac{433}{100}$-strong monotonicity of `example1SumOp` on
`EuclideanSpace ℝ (Fin 3)`, witnessed explicitly at distinct points in $\mathbb{R}^3$. -/
theorem not_isStronglyMonotoneOperator_example1SumOp_433 :
    ¬ IsStronglyMonotoneOperator (433 / 100 : ℝ) example1SumOp := by
  intro hsm
  refine not_isStronglyMonotoneOperator_example1SumOp_421 fun x y ↦ ?_
  exact le_trans (mul_le_mul_of_nonneg_right (by norm_num) (sq_nonneg ‖x - y‖)) (hsm x y)

/-- Set-valued form of `not_isStronglyMonotoneOperator_example1SumOp_433`: `ofFun example1SumOp` is
not $\frac{433}{100}$-strongly monotone on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_isSetStronglyMonotone_example1SumOp_433 :
    ¬ IsSetStronglyMonotone (433 / 100 : ℝ) (ofFun example1SumOp) := by
  rw [isSetStronglyMonotone_ofFun_iff]
  exact not_isStronglyMonotoneOperator_example1SumOp_433

/-- The Example 1 sum operator `example1SumOp` is not $\frac{982}{100}$-Lipschitz on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_lipschitzWith_example1SumOp_982 :
    ¬ LipschitzWith (982 / 100 : NNReal) example1SumOp := by
  intro hlip
  let x : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![11 / 100, -Real.pi / 2 + 7 / 100, -Real.pi / 2 + 4 / 100]
  let y : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 ![-(11 / 100), -Real.pi / 2 - 7 / 100, -Real.pi / 2 - 4 / 100]
  have hdist := hlip.dist_le_mul x y
  have hsq : dist (example1SumOp x) (example1SumOp y) ^ 2 ≤
      (((982 / 100 : NNReal) : ℝ) * dist x y) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  rw [euclidean3_dist_sq, mul_pow, euclidean3_dist_sq] at hsq
  simp only [example1SumOp_ofLp_zero, example1SumOp_ofLp_one, example1SumOp_ofLp_two,
    NNReal.coe_div, NNReal.coe_ofNat, x, y, vec3_zero, vec3_one, vec3_two,
    Real.sin_neg, cos_neg_pi_div_two_add, cos_neg_pi_div_two_sub] at hsq
  have hlb0 : (11 / 100 : ℝ) - (11 / 100 : ℝ) ^ 3 / 6 < Real.sin (11 / 100) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hlb1 : (7 / 100 : ℝ) - (7 / 100 : ℝ) ^ 3 / 6 < Real.sin (7 / 100) :=
    Real.sin_gt_sub_cube (by norm_num)
  have hlb2 : (4 / 100 : ℝ) - (4 / 100 : ℝ) ^ 3 / 6 < Real.sin (4 / 100) :=
    Real.sin_gt_sub_cube (by norm_num)
  nlinarith

/-- Disproof of $\frac{967}{100}$-Lipschitz continuity of `example1SumOp` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem not_lipschitzWith_example1SumOp_967 :
    ¬ LipschitzWith (967 / 100 : NNReal) example1SumOp := fun hlip ↦
  not_lipschitzWith_example1SumOp_982
    (hlip.weaken (by exact_mod_cast (by norm_num : (967 / 100 : ℝ) ≤ 982 / 100)))

private lemma trig_coord_lower_bounds (x y : EuclideanSpace ℝ (Fin 3)) :
    -((x.ofLp 0 - y.ofLp 0) ^ 2) ≤
        (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) * (x.ofLp 0 - y.ofLp 0) ∧
      -(|x.ofLp 1 - y.ofLp 1| * |x.ofLp 2 - y.ofLp 2|) ≤
        (Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)) * (x.ofLp 1 - y.ofLp 1) ∧
      -(|x.ofLp 1 - y.ofLp 1| * |x.ofLp 2 - y.ofLp 2|) ≤
        (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) * (x.ofLp 2 - y.ofLp 2) := by
  refine ⟨?_, ?_, ?_⟩
  · have h := mul_le_mul_of_nonneg_right (Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0))
      (abs_nonneg (x.ofLp 0 - y.ofLp 0))
    rw [← abs_mul, ← pow_two, sq_abs] at h
    exact neg_le_of_abs_le h
  · have h := mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le (x.ofLp 2) (y.ofLp 2))
      (abs_nonneg (x.ofLp 1 - y.ofLp 1))
    rw [← abs_mul, mul_comm |x.ofLp 2 - y.ofLp 2|] at h
    exact neg_le_of_abs_le h
  · have h := mul_le_mul_of_nonneg_right (Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1))
      (abs_nonneg (x.ofLp 2 - y.ofLp 2))
    rw [← abs_mul] at h
    exact neg_le_of_abs_le h

/-- Repaired strong-monotonicity bound for Example 1: `example1SumOp` is $\frac{21}{5}$-strongly
monotone ($4.20$-strongly monotone) on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isStronglyMonotoneOperator_example1SumOp :
    IsStronglyMonotoneOperator (21 / 5 : ℝ) example1SumOp := by
  intro x y
  obtain ⟨hs0, hc2, hc1⟩ := trig_coord_lower_bounds x y
  set d0 : ℝ := x.ofLp 0 - y.ofLp 0 with hd0_def
  set d1 : ℝ := x.ofLp 1 - y.ofLp 1 with hd1_def
  set d2 : ℝ := x.ofLp 2 - y.ofLp 2 with hd2_def
  rw [← abs_mul] at hc1 hc2
  rw [euclidean3_inner, euclidean3_norm_sq]
  simp only [PiLp.sub_apply, example1SumOp_ofLp_zero, example1SumOp_ofLp_one,
    example1SumOp_ofLp_two]
  have hlin :
      (8 * x.ofLp 0 + 2 * x.ofLp 1 + x.ofLp 2 - (8 * y.ofLp 0 + 2 * y.ofLp 1 + y.ofLp 2)) * d0 +
      (2 * x.ofLp 0 + 6 * x.ofLp 1 + x.ofLp 2 - (2 * y.ofLp 0 + 6 * y.ofLp 1 + y.ofLp 2)) * d1 +
      (x.ofLp 0 + x.ofLp 1 + 5 * x.ofLp 2 - (y.ofLp 0 + y.ofLp 1 + 5 * y.ofLp 2)) * d2 =
      8 * d0 ^ 2 + 6 * d1 ^ 2 + 5 * d2 ^ 2 + 4 * d0 * d1 + 2 * d0 * d2 + 2 * d1 * d2 := by
    rw [hd0_def, hd1_def, hd2_def]; ring
  rcases le_total 0 (d1 * d2) with hsign | hsign
  · rw [abs_of_nonneg hsign] at hc1 hc2
    have hsos : 0 ≤ (18 / 5 : ℝ) * (d0 + (5 / 9 : ℝ) * d1 + (5 / 18 : ℝ) * d2) ^ 2 +
        (31 / 45 : ℝ) * (d1 + (53 / 124 : ℝ) * d2) ^ 2 + (983 / 2480 : ℝ) * d2 ^ 2 := by
      positivity
    have hid : (78 / 10 : ℝ) * d0 ^ 2 + 6 * d1 ^ 2 + 5 * d2 ^ 2 + 4 * d0 * d1 + 2 * d0 * d2 +
        (17 / 10 : ℝ) * d1 * d2 - (21 / 5 : ℝ) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) =
        (18 / 5 : ℝ) * (d0 + (5 / 9 : ℝ) * d1 + (5 / 18 : ℝ) * d2) ^ 2 +
          (31 / 45 : ℝ) * (d1 + (53 / 124 : ℝ) * d2) ^ 2 + (983 / 2480 : ℝ) * d2 ^ 2 := by ring
    linarith
  · rw [abs_of_nonpos hsign] at hc1 hc2
    have hsos : 0 ≤ (18 / 5 : ℝ) * (d0 + (5 / 9 : ℝ) * d1 + (5 / 18 : ℝ) * d2) ^ 2 +
        (31 / 45 : ℝ) * (d1 + (107 / 124 : ℝ) * d2) ^ 2 + (23 / 2480 : ℝ) * d2 ^ 2 := by
      positivity
    have hid : (78 / 10 : ℝ) * d0 ^ 2 + 6 * d1 ^ 2 + 5 * d2 ^ 2 + 4 * d0 * d1 + 2 * d0 * d2 +
        (23 / 10 : ℝ) * d1 * d2 - (21 / 5 : ℝ) * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) =
        (18 / 5 : ℝ) * (d0 + (5 / 9 : ℝ) * d1 + (5 / 18 : ℝ) * d2) ^ 2 +
          (31 / 45 : ℝ) * (d1 + (107 / 124 : ℝ) * d2) ^ 2 + (23 / 2480 : ℝ) * d2 ^ 2 := by ring
    linarith

/-- Set-valued $\frac{21}{5}$-strong monotonicity of `ofFun example1SumOp`. -/
theorem isSetStronglyMonotone_ofFun_example1SumOp :
    IsSetStronglyMonotone (21 / 5 : ℝ) (ofFun example1SumOp) :=
  isSetStronglyMonotone_ofFun_iff.mpr isStronglyMonotoneOperator_example1SumOp

/-- The sharp (greatest) strong-monotonicity modulus of `example1SumOp` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def example1SharpStrongMono : ℝ :=
  sSup {μ : ℝ | IsStronglyMonotoneOperator μ example1SumOp}
/-- Definitional formula for `example1SharpStrongMono`. -/
theorem example1SharpStrongMono_def :
    example1SharpStrongMono = sSup {μ : ℝ | IsStronglyMonotoneOperator μ example1SumOp} := rfl

/-- `example1SharpStrongMono` is the greatest strong-monotonicity constant of `example1SumOp` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isGreatest_isStronglyMonotoneOperator_example1SumOp :
    IsGreatest {μ : ℝ | IsStronglyMonotoneOperator μ example1SumOp} example1SharpStrongMono := by
  let S : Set ℝ := {μ : ℝ | IsStronglyMonotoneOperator μ example1SumOp}
  have hne : S.Nonempty := ⟨21 / 5, isStronglyMonotoneOperator_example1SumOp⟩
  have hbdd : BddAbove S := ⟨421 / 100, fun μ hμ ↦ by
    by_contra! hlt
    exact not_isStronglyMonotoneOperator_example1SumOp_421 fun x y ↦
      le_trans (mul_le_mul_of_nonneg_right hlt.le (sq_nonneg _)) (hμ x y)⟩
  refine ⟨fun x y ↦ ?_, fun μ hμ ↦ le_csSup hbdd hμ⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < ‖x - y‖ ^ 2 := sq_pos_of_pos (norm_sub_pos_iff.mpr hxy)
    rw [example1SharpStrongMono_def, ← le_div_iff₀ hpos]
    exact csSup_le hne fun μ hμ ↦ (le_div_iff₀ hpos).mpr (hμ x y)

/-- Lower bound $\frac{21}{5} \le \mu_{\max}$ on `example1SharpStrongMono`. -/
theorem le_example1SharpStrongMono : (21 / 5 : ℝ) ≤ example1SharpStrongMono :=
  isGreatest_isStronglyMonotoneOperator_example1SumOp.2 isStronglyMonotoneOperator_example1SumOp

/-- Strict upper bound $\mu_{\max} < \frac{421}{100}$ on `example1SharpStrongMono`. -/
theorem example1SharpStrongMono_lt : example1SharpStrongMono < 421 / 100 := by
  by_contra! hle
  exact not_isStronglyMonotoneOperator_example1SumOp_421 fun x y ↦
    le_trans (mul_le_mul_of_nonneg_right hle (sq_nonneg _))
      (isGreatest_isStronglyMonotoneOperator_example1SumOp.1 x y)

private lemma sq_lin4_le {c0 c1 c2 cs a b c s bs : ℝ}
    (hc0 : 0 ≤ c0) (hc1 : 0 ≤ c1) (hc2 : 0 ≤ c2) (hcs : 0 ≤ cs) (hs : |s| ≤ bs) :
    (c0 * a + c1 * b + c2 * c + cs * s) ^ 2 ≤ (c0 * |a| + c1 * |b| + c2 * |c| + cs * bs) ^ 2 := by
  have habs : |c0 * a + c1 * b + c2 * c + cs * s| ≤ c0 * |a| + c1 * |b| + c2 * |c| + cs * bs := by
    have ha := abs_le.mp (le_rfl : |a| ≤ |a|)
    have hb := abs_le.mp (le_rfl : |b| ≤ |b|)
    have hc := abs_le.mp (le_rfl : |c| ≤ |c|)
    have hsb := abs_le.mp hs
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) habs 2

/-- Repaired Lipschitz bound for Example 1: `example1SumOp` is $\frac{983}{100}$-Lipschitz on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_example1SumOp : LipschitzWith (983 / 100 : NNReal) example1SumOp := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  let u0 : ℝ := |x.ofLp 0 - y.ofLp 0|
  let u1 : ℝ := |x.ofLp 1 - y.ofLp 1|
  let u2 : ℝ := |x.ofLp 2 - y.ofLp 2|
  have h0_sq : ((example1SumOp x).ofLp 0 - (example1SumOp y).ofLp 0) ^ 2 ≤
      ((41 / 5 : ℝ) * u0 + 2 * u1 + u2) ^ 2 := by
    have h := sq_lin4_le (by norm_num : (0 : ℝ) ≤ 8) (by norm_num : (0 : ℝ) ≤ 2)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (a := x.ofLp 0 - y.ofLp 0) (b := x.ofLp 1 - y.ofLp 1) (c := x.ofLp 2 - y.ofLp 2)
      (Real.abs_sin_sub_sin_le (x.ofLp 0) (y.ofLp 0))
    have hlhs : 8 * (x.ofLp 0 - y.ofLp 0) + 2 * (x.ofLp 1 - y.ofLp 1) + 1 * (x.ofLp 2 - y.ofLp 2) +
        (1 / 5 : ℝ) * (Real.sin (x.ofLp 0) - Real.sin (y.ofLp 0)) =
        (example1SumOp x).ofLp 0 - (example1SumOp y).ofLp 0 := by
      simp only [example1SumOp_ofLp_zero]; ring
    have hrhs : 8 * u0 + 2 * u1 + 1 * u2 + (1 / 5 : ℝ) * u0 = (41 / 5 : ℝ) * u0 + 2 * u1 + u2 := by
      ring
    rwa [hlhs, hrhs] at h
  have h1_sq : ((example1SumOp x).ofLp 1 - (example1SumOp y).ofLp 1) ^ 2 ≤
      (2 * u0 + 6 * u1 + (11 / 10 : ℝ) * u2) ^ 2 := by
    have h := sq_lin4_le (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (0 : ℝ) ≤ 6)
      (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1 / 10)
      (a := x.ofLp 0 - y.ofLp 0) (b := x.ofLp 1 - y.ofLp 1) (c := x.ofLp 2 - y.ofLp 2)
      (Real.abs_cos_sub_cos_le (x.ofLp 2) (y.ofLp 2))
    have hlhs : 2 * (x.ofLp 0 - y.ofLp 0) + 6 * (x.ofLp 1 - y.ofLp 1) + 1 * (x.ofLp 2 - y.ofLp 2) +
        (1 / 10 : ℝ) * (Real.cos (x.ofLp 2) - Real.cos (y.ofLp 2)) =
        (example1SumOp x).ofLp 1 - (example1SumOp y).ofLp 1 := by
      simp only [example1SumOp_ofLp_one]; ring
    have hrhs : 2 * u0 + 6 * u1 + 1 * u2 + (1 / 10 : ℝ) * u2 =
        2 * u0 + 6 * u1 + (11 / 10 : ℝ) * u2 := by ring
    rwa [hlhs, hrhs] at h
  have h2_sq : ((example1SumOp x).ofLp 2 - (example1SumOp y).ofLp 2) ^ 2 ≤
      (u0 + (6 / 5 : ℝ) * u1 + 5 * u2) ^ 2 := by
    have h := sq_lin4_le (by norm_num : (0 : ℝ) ≤ 1) (by norm_num : (0 : ℝ) ≤ 1)
      (by norm_num : (0 : ℝ) ≤ 5) (by norm_num : (0 : ℝ) ≤ 1 / 5)
      (a := x.ofLp 0 - y.ofLp 0) (b := x.ofLp 1 - y.ofLp 1) (c := x.ofLp 2 - y.ofLp 2)
      (Real.abs_cos_sub_cos_le (x.ofLp 1) (y.ofLp 1))
    have hlhs : 1 * (x.ofLp 0 - y.ofLp 0) + 1 * (x.ofLp 1 - y.ofLp 1) + 5 * (x.ofLp 2 - y.ofLp 2) +
        (1 / 5 : ℝ) * (Real.cos (x.ofLp 1) - Real.cos (y.ofLp 1)) =
        (example1SumOp x).ofLp 2 - (example1SumOp y).ofLp 2 := by
      simp only [example1SumOp_ofLp_two]; ring
    have hrhs : 1 * u0 + 1 * u1 + 5 * u2 + (1 / 5 : ℝ) * u1 =
        u0 + (6 / 5 : ℝ) * u1 + 5 * u2 := by ring
    rwa [hlhs, hrhs] at h
  have hsos : 0 ≤
      (243889 / 10000 : ℝ) *
        (u0 - (296000 / 243889 : ℝ) * u1 - (154000 / 243889 : ℝ) * u2) ^ 2 +
      (46983656321 / 2438890000 : ℝ) * (u1 - (81191794000 / 46983656321 : ℝ) * u2) ^ 2 +
      (1017671949818669 / 469836563210000 : ℝ) * u2 ^ 2 := by
    positivity
  have hid : (983 / 100 : ℝ) ^ 2 * (u0 ^ 2 + u1 ^ 2 + u2 ^ 2) -
      (((41 / 5 : ℝ) * u0 + 2 * u1 + u2) ^ 2 +
        (2 * u0 + 6 * u1 + (11 / 10 : ℝ) * u2) ^ 2 +
        (u0 + (6 / 5 : ℝ) * u1 + 5 * u2) ^ 2) =
      (243889 / 10000 : ℝ) *
        (u0 - (296000 / 243889 : ℝ) * u1 - (154000 / 243889 : ℝ) * u2) ^ 2 +
      (46983656321 / 2438890000 : ℝ) * (u1 - (81191794000 / 46983656321 : ℝ) * u2) ^ 2 +
      (1017671949818669 / 469836563210000 : ℝ) * u2 ^ 2 := by
    ring
  have hrhs_nn : 0 ≤ ((983 / 100 : NNReal) : ℝ) * dist x y := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs_nn, mul_pow, euclidean3_dist_sq, euclidean3_dist_sq]
  have hnorm_u : (x.ofLp 0 - y.ofLp 0) ^ 2 + (x.ofLp 1 - y.ofLp 1) ^ 2 +
      (x.ofLp 2 - y.ofLp 2) ^ 2 = u0 ^ 2 + u1 ^ 2 + u2 ^ 2 := by
    simp only [u0, u1, u2, sq_abs]
  rw [hnorm_u]
  simp only [NNReal.coe_div, NNReal.coe_ofNat]
  linarith

/-- The sharp (least) Lipschitz constant of `example1SumOp` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def example1SharpLipschitz : NNReal :=
  sInf {L : NNReal | LipschitzWith L example1SumOp}
/-- Definitional formula for `example1SharpLipschitz`. -/
theorem example1SharpLipschitz_def :
    example1SharpLipschitz = sInf {L : NNReal | LipschitzWith L example1SumOp} := rfl

/-- `example1SharpLipschitz` is the least Lipschitz constant of `example1SumOp` on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isLeast_lipschitzWith_example1SumOp :
    IsLeast {L : NNReal | LipschitzWith L example1SumOp} example1SharpLipschitz := by
  let T : Set NNReal := {L : NNReal | LipschitzWith L example1SumOp}
  have hne : T.Nonempty := ⟨983 / 100, lipschitzWith_example1SumOp⟩
  have hbdd : BddBelow T := ⟨0, fun _ _ ↦ zero_le⟩
  refine ⟨LipschitzWith.of_dist_le_mul fun x y ↦ ?_, fun L hL ↦ csInf_le hbdd hL⟩
  by_cases hxy : x = y
  · subst hxy; simp
  · have hpos : 0 < dist x y := dist_pos.mpr hxy
    rw [example1SharpLipschitz_def, ← div_le_iff₀ hpos]
    exact Real.toNNReal_le_iff_le_coe.mp (le_csInf hne fun L hL ↦
      Real.toNNReal_le_iff_le_coe.mpr ((div_le_iff₀ hpos).mpr (hL.dist_le_mul x y)))

/-- Strict lower bound $\frac{982}{100} < L_{\min}$ on `example1SharpLipschitz`. -/
theorem lt_example1SharpLipschitz : (982 / 100 : NNReal) < example1SharpLipschitz := by
  by_contra! hle
  exact not_lipschitzWith_example1SumOp_982 (isLeast_lipschitzWith_example1SumOp.1.weaken hle)

/-- Upper bound $L_{\min} \le \frac{983}{100}$ on `example1SharpLipschitz`. -/
theorem example1SharpLipschitz_le : example1SharpLipschitz ≤ (983 / 100 : NNReal) :=
  isLeast_lipschitzWith_example1SumOp.2 lipschitzWith_example1SumOp

private lemma isStronglyMonotoneOperator_example1LinearOp :
    IsStronglyMonotoneOperator 3 example1LinearOp := by
  intro x y
  let d0 : ℝ := x.ofLp 0 - y.ofLp 0
  let d1 : ℝ := x.ofLp 1 - y.ofLp 1
  let d2 : ℝ := x.ofLp 2 - y.ofLp 2
  rw [euclidean3_inner, euclidean3_norm_sq]
  simp only [PiLp.sub_apply, example1LinearOp_ofLp_zero, example1LinearOp_ofLp_one,
    example1LinearOp_ofLp_two]
  have hsos : 0 ≤ (2 * d0 + d1) ^ 2 + (d0 + d2) ^ 2 + (d1 + d2) ^ 2 + d1 ^ 2 := by positivity
  have hid :
      (8 * x.ofLp 0 + 2 * x.ofLp 1 + x.ofLp 2 - (8 * y.ofLp 0 + 2 * y.ofLp 1 + y.ofLp 2)) * d0 +
      (2 * x.ofLp 0 + 6 * x.ofLp 1 + x.ofLp 2 - (2 * y.ofLp 0 + 6 * y.ofLp 1 + y.ofLp 2)) * d1 +
      (x.ofLp 0 + x.ofLp 1 + 5 * x.ofLp 2 - (y.ofLp 0 + y.ofLp 1 + 5 * y.ofLp 2)) * d2 -
      3 * (d0 ^ 2 + d1 ^ 2 + d2 ^ 2) =
      (2 * d0 + d1) ^ 2 + (d0 + d2) ^ 2 + (d1 + d2) ^ 2 + d1 ^ 2 := by simp only [d0, d1, d2]; ring
  linarith

private lemma continuous_example1LinearOp : Continuous example1LinearOp := by
  have hfun : example1LinearOp = fun x : EuclideanSpace ℝ (Fin 3) ↦
      WithLp.toLp 2 ![8 * x.ofLp 0 + 2 * x.ofLp 1 + x.ofLp 2,
        2 * x.ofLp 0 + 6 * x.ofLp 1 + x.ofLp 2, x.ofLp 0 + x.ofLp 1 + 5 * x.ofLp 2] := by
    funext x; ext i; fin_cases i <;> simp
  rw [hfun]
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- The linear operator `ofFun example1LinearOp` of Example 1 is maximally monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isMaximalMonotone_ofFun_example1LinearOp :
    IsMaximalMonotone (ofFun example1LinearOp) :=
  isMaximalMonotone_ofFun_of_continuous
    (isStronglyMonotoneOperator_example1LinearOp.isMonotoneOperator (by norm_num))
    continuous_example1LinearOp

/-- The perturbed sum operator `ofFun example1SumOp` of Example 1 is maximally monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isMaximalMonotone_ofFun_example1SumOp :
    IsMaximalMonotone (ofFun example1SumOp) :=
  isMaximalMonotone_ofFun_of_continuous
    (isStronglyMonotoneOperator_example1SumOp.isMonotoneOperator (by norm_num))
    lipschitzWith_example1SumOp.continuous

/-- For every step size $\gamma > 0$ and $z \in \mathbb{R}^3$, the resolvent
`setResolvent (ofFun example1LinearOp) γ z` contains a unique element. -/
theorem existsUnique_resolvent_example1LinearOp {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ∃! y : EuclideanSpace ℝ (Fin 3), y ∈ setResolvent (ofFun example1LinearOp) γ z := by
  rw [isMaximalMonotone_ofFun_example1LinearOp.setResolvent_eq_singleton_resolvent hγ z]
  exact ⟨resolvent (ofFun example1LinearOp) γ z, rfl, fun _ hy ↦ hy⟩

/-- The Example 1 sum operator `example1SumOp` possesses a unique zero on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem existsUnique_example1SumOp_eq_zero :
    ∃! xStar : EuclideanSpace ℝ (Fin 3), example1SumOp xStar = 0 := by
  have hcon :=
    isMaximalMonotone_ofFun_example1SumOp.contractingWith_resolvent_of_isSetStronglyMonotone
      zero_lt_one (by norm_num : (0 : ℝ) < 21 / 5) isSetStronglyMonotone_ofFun_example1SumOp
  let xStar := ContractingWith.fixedPoint (resolvent (ofFun example1SumOp) 1) hcon
  have hfix : Function.IsFixedPt (resolvent (ofFun example1SumOp) 1) xStar :=
    hcon.fixedPoint_isFixedPt
  have hiff : ∀ x : EuclideanSpace ℝ (Fin 3),
      Function.IsFixedPt (resolvent (ofFun example1SumOp) 1) x ↔ example1SumOp x = 0 := by
    intro x
    rw [Function.IsFixedPt, isMaximalMonotone_ofFun_example1SumOp.isFixedPt_resolvent_iff
      zero_lt_one, mem_zeroSet_iff, mem_ofFun_iff, eq_comm]
  exact ⟨xStar, (hiff xStar).mp hfix, fun y hy ↦ hcon.fixedPoint_unique ((hiff y).mpr hy)⟩

/-! ### 3. Examples 2, 3, and 4 Shared Stiff Diagonal Family $A_M$ -/

/-- Stiff diagonal linear operator
$A_M(x) = \bigl(\frac{1}{5} x_0,\, 5 x_1,\, M x_2\bigr)$ on `EuclideanSpace ℝ (Fin 3)`
instantiating $M = 100$ (Examples 2 and 4) and $M = 10^{10}$ (Example 3). -/
noncomputable def exampleStiffDiagOp (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![(1 / 5 : ℝ) * x.ofLp 0, 5 * x.ofLp 1, M * x.ofLp 2]
/-- Definitional formula for `exampleStiffDiagOp`. -/
theorem exampleStiffDiagOp_def (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    exampleStiffDiagOp M x =
      WithLp.toLp 2 ![(1 / 5 : ℝ) * x.ofLp 0, 5 * x.ofLp 1, M * x.ofLp 2] := rfl
/-- First coordinate of `exampleStiffDiagOp M x`. -/
@[simp, grind =] theorem exampleStiffDiagOp_ofLp_zero (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagOp M x).ofLp 0 = (1 / 5 : ℝ) * x.ofLp 0 := rfl
/-- Second coordinate of `exampleStiffDiagOp M x`. -/
@[simp, grind =] theorem exampleStiffDiagOp_ofLp_one (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagOp M x).ofLp 1 = 5 * x.ofLp 1 := rfl
/-- Third coordinate of `exampleStiffDiagOp M x`. -/
@[simp, grind =] theorem exampleStiffDiagOp_ofLp_two (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagOp M x).ofLp 2 = M * x.ofLp 2 := rfl

/-- Perturbed stiff sum operator $(A_M + B)(x) = A_M(x) + B(x)$ on `EuclideanSpace ℝ (Fin 3)`
shared across Examples 2, 3, and 4. -/
noncomputable def exampleStiffSumOp (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  exampleStiffDiagOp M x + exampleTrigOp x
/-- Definitional formula for `exampleStiffSumOp`. -/
theorem exampleStiffSumOp_def (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    exampleStiffSumOp M x = exampleStiffDiagOp M x + exampleTrigOp x := rfl
/-- First coordinate of `exampleStiffSumOp M x`. -/
@[simp, grind =] theorem exampleStiffSumOp_ofLp_zero (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffSumOp M x).ofLp 0 =
      (1 / 5 : ℝ) * x.ofLp 0 + (1 / 5 : ℝ) * Real.sin (x.ofLp 0) := rfl
/-- Second coordinate of `exampleStiffSumOp M x`. -/
@[simp, grind =] theorem exampleStiffSumOp_ofLp_one (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffSumOp M x).ofLp 1 =
      5 * x.ofLp 1 + (1 / 10 : ℝ) * Real.cos (x.ofLp 2) := rfl
/-- Third coordinate of `exampleStiffSumOp M x`. -/
@[simp, grind =] theorem exampleStiffSumOp_ofLp_two (M : ℝ) (x : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffSumOp M x).ofLp 2 =
      M * x.ofLp 2 + (1 / 5 : ℝ) * Real.cos (x.ofLp 1) := rfl

/-- Closed-form single-valued resolvent
$J_{\gamma A_M}(z) = \bigl(\frac{z_0}{1 + \gamma / 5},\, \frac{z_1}{1 + 5\gamma},\,
\frac{z_2}{1 + M\gamma}\bigr)$ of `exampleStiffDiagOp M` on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def exampleStiffDiagResolvent (M γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![z.ofLp 0 / (1 + γ * (1 / 5 : ℝ)),
    z.ofLp 1 / (1 + γ * 5),
    z.ofLp 2 / (1 + γ * M)]
/-- Definitional formula for `exampleStiffDiagResolvent`. -/
theorem exampleStiffDiagResolvent_def (M γ : ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    exampleStiffDiagResolvent M γ z =
      WithLp.toLp 2 ![z.ofLp 0 / (1 + γ * (1 / 5 : ℝ)),
        z.ofLp 1 / (1 + γ * 5),
        z.ofLp 2 / (1 + γ * M)] := rfl
/-- First coordinate of `exampleStiffDiagResolvent M γ z`. -/
@[simp, grind =] theorem exampleStiffDiagResolvent_ofLp_zero (M γ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagResolvent M γ z).ofLp 0 = z.ofLp 0 / (1 + γ * (1 / 5 : ℝ)) := rfl
/-- Second coordinate of `exampleStiffDiagResolvent M γ z`. -/
@[simp, grind =] theorem exampleStiffDiagResolvent_ofLp_one (M γ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagResolvent M γ z).ofLp 1 = z.ofLp 1 / (1 + γ * 5) := rfl
/-- Third coordinate of `exampleStiffDiagResolvent M γ z`. -/
@[simp, grind =] theorem exampleStiffDiagResolvent_ofLp_two (M γ : ℝ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    (exampleStiffDiagResolvent M γ z).ofLp 2 = z.ofLp 2 / (1 + γ * M) := rfl

/-- For $M \ge 0$, `exampleStiffDiagOp M` is a monotone operator on `EuclideanSpace ℝ (Fin 3)`. -/
theorem isMonotoneOperator_exampleStiffDiagOp {M : ℝ} (hM : 0 ≤ M) :
    IsMonotoneOperator (exampleStiffDiagOp M) := by
  intro x y
  rw [euclidean3_inner]
  simp only [PiLp.sub_apply, exampleStiffDiagOp_ofLp_zero, exampleStiffDiagOp_ofLp_one,
    exampleStiffDiagOp_ofLp_two]
  have h0 : 0 ≤ (1 / 5 : ℝ) * (x.ofLp 0 - y.ofLp 0) ^ 2 := by positivity
  have h1 : 0 ≤ 5 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by positivity
  have h2 : 0 ≤ M * (x.ofLp 2 - y.ofLp 2) ^ 2 := mul_nonneg hM (sq_nonneg _)
  linarith

private lemma continuous_exampleStiffDiagOp (M : ℝ) : Continuous (exampleStiffDiagOp M) := by
  refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i ↦ ?_)
  fin_cases i <;> dsimp <;> fun_prop

/-- For $M \ge 0$, `ofFun (exampleStiffDiagOp M)` is maximally monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isMaximalMonotone_ofFun_exampleStiffDiagOp {M : ℝ} (hM : 0 ≤ M) :
    IsMaximalMonotone (ofFun (exampleStiffDiagOp M)) :=
  isMaximalMonotone_ofFun_of_continuous (isMonotoneOperator_exampleStiffDiagOp hM)
    (continuous_exampleStiffDiagOp M)

/-- For $M \ge 0$ and $\gamma > 0$, membership in `setResolvent (ofFun (exampleStiffDiagOp M)) γ z`
is equivalent to equality with `exampleStiffDiagResolvent M γ z`. -/
theorem mem_setResolvent_exampleStiffDiagOp_iff {M : ℝ} (hM : 0 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    {y z : EuclideanSpace ℝ (Fin 3)} :
    y ∈ setResolvent (ofFun (exampleStiffDiagOp M)) γ z ↔ y = exampleStiffDiagResolvent M γ z := by
  have hd0 : (0 : ℝ) < 1 + γ * (1 / 5 : ℝ) := by positivity
  have hd1 : (0 : ℝ) < 1 + γ * 5 := by positivity
  have hd2 : (0 : ℝ) < 1 + γ * M := by nlinarith
  rw [mem_setResolvent_iff]
  simp only [mem_ofFun_iff, exists_eq_left]
  constructor
  · intro hyz; ext i; fin_cases i
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 0) hyz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exampleStiffDiagOp_ofLp_zero] at hc
      simp only [Fin.zero_eta, exampleStiffDiagResolvent_ofLp_zero, eq_div_iff hd0.ne']; linarith
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 1) hyz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exampleStiffDiagOp_ofLp_one] at hc
      simp only [Fin.mk_one, exampleStiffDiagResolvent_ofLp_one, eq_div_iff hd1.ne']; linarith
    · have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v.ofLp 2) hyz
      simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, exampleStiffDiagOp_ofLp_two] at hc
      simp only [Fin.reduceFinMk, exampleStiffDiagResolvent_ofLp_two, eq_div_iff hd2.ne']; linarith
  · rintro rfl; ext i; fin_cases i
    · simp only [Fin.zero_eta, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        exampleStiffDiagOp_ofLp_zero, exampleStiffDiagResolvent_ofLp_zero]
      have hne := hd0.ne'; field_simp
    · simp only [Fin.mk_one, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        exampleStiffDiagOp_ofLp_one, exampleStiffDiagResolvent_ofLp_one]
      have hne := hd1.ne'; field_simp
    · simp only [Fin.reduceFinMk, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul,
        exampleStiffDiagOp_ofLp_two, exampleStiffDiagResolvent_ofLp_two]
      have hne := hd2.ne'; field_simp

/-- For $M \ge 0$ and $\gamma > 0$, the single-valued resolvent
`resolvent (ofFun (exampleStiffDiagOp M)) γ z` equals `exampleStiffDiagResolvent M γ z`. -/
theorem resolvent_ofFun_exampleStiffDiagOp {M : ℝ} (hM : 0 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    resolvent (ofFun (exampleStiffDiagOp M)) γ z = exampleStiffDiagResolvent M γ z :=
  (mem_setResolvent_exampleStiffDiagOp_iff hM hγ).mp
    ((isMaximalMonotone_ofFun_exampleStiffDiagOp hM).resolvent_mem_setResolvent hγ z)

/-- For $M \ge 0$ and $\gamma > 0$, `setResolvent (ofFun (exampleStiffDiagOp M)) γ z` contains a
unique element, given explicitly by `exampleStiffDiagResolvent M γ z`. -/
theorem existsUnique_resolvent_exampleStiffDiagOp {M : ℝ} (hM : 0 ≤ M) {γ : ℝ} (hγ : 0 < γ)
    (z : EuclideanSpace ℝ (Fin 3)) :
    ∃! y : EuclideanSpace ℝ (Fin 3), y ∈ setResolvent (ofFun (exampleStiffDiagOp M)) γ z := by
  refine ⟨exampleStiffDiagResolvent M γ z,
    (mem_setResolvent_exampleStiffDiagOp_iff hM hγ).mpr rfl,
    fun y hy ↦ (mem_setResolvent_exampleStiffDiagOp_iff hM hγ).mp hy⟩

/-- For $M \ge 5$, the stiff sum operator `exampleStiffSumOp M` is monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isMonotoneOperator_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M) :
    IsMonotoneOperator (exampleStiffSumOp M) := by
  intro x y
  obtain ⟨hs0, hc2, hc1⟩ := trig_coord_lower_bounds x y
  set d0 : ℝ := x.ofLp 0 - y.ofLp 0 with hd0_def
  set d1 : ℝ := x.ofLp 1 - y.ofLp 1 with hd1_def
  set d2 : ℝ := x.ofLp 2 - y.ofLp 2 with hd2_def
  have hM_sq : 5 * |d2| ^ 2 ≤ M * d2 ^ 2 := by
    rw [sq_abs]
    exact mul_le_mul_of_nonneg_right hM (sq_nonneg d2)
  have hsos : 0 ≤ 5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 + (9991 / 2000 : ℝ) * |d2| ^ 2 := by
    positivity
  have hid : 5 * d1 ^ 2 + 5 * |d2| ^ 2 - (3 / 10 : ℝ) * (|d1| * |d2|) =
      5 * (|d1| - (3 / 100 : ℝ) * |d2|) ^ 2 + (9991 / 2000 : ℝ) * |d2| ^ 2 := by
    have hd1 : d1 ^ 2 = |d1| ^ 2 := (sq_abs d1).symm
    rw [hd1]; ring
  rw [euclidean3_inner]
  simp only [PiLp.sub_apply, exampleStiffSumOp_ofLp_zero, exampleStiffSumOp_ofLp_one,
    exampleStiffSumOp_ofLp_two]
  have hlin0 : ((1 / 5 : ℝ) * x.ofLp 0 - (1 / 5 : ℝ) * y.ofLp 0) * d0 = (1 / 5 : ℝ) * d0 ^ 2 := by
    rw [hd0_def]; ring
  have hlin1 : (5 * x.ofLp 1 - 5 * y.ofLp 1) * d1 = 5 * d1 ^ 2 := by
    rw [hd1_def]; ring
  have hlin2 : (M * x.ofLp 2 - M * y.ofLp 2) * d2 = M * d2 ^ 2 := by
    rw [hd2_def]; ring
  linarith

private lemma lipschitzWith_exampleStiffDiagOp {M : ℝ} (hM : 5 ≤ M) :
    LipschitzWith (Real.toNNReal M) (exampleStiffDiagOp M) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  have hM_nn : 0 ≤ M := by linarith
  have hM_sq : (25 : ℝ) ≤ M ^ 2 := by nlinarith
  have hrhs_nn : 0 ≤ (Real.toNNReal M : ℝ) * dist x y := by positivity
  rw [← sq_le_sq₀ dist_nonneg hrhs_nn, mul_pow, Real.coe_toNNReal M hM_nn,
    euclidean3_dist_sq, euclidean3_dist_sq]
  simp only [exampleStiffDiagOp_ofLp_zero, exampleStiffDiagOp_ofLp_one,
    exampleStiffDiagOp_ofLp_two]
  have h0 : ((1 / 5 : ℝ) * x.ofLp 0 - (1 / 5 : ℝ) * y.ofLp 0) ^ 2 ≤
      M ^ 2 * (x.ofLp 0 - y.ofLp 0) ^ 2 := by
    rw [show ((1 / 5 : ℝ) * x.ofLp 0 - (1 / 5 : ℝ) * y.ofLp 0) ^ 2 =
      (1 / 25 : ℝ) * (x.ofLp 0 - y.ofLp 0) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
  have h1 : (5 * x.ofLp 1 - 5 * y.ofLp 1) ^ 2 ≤ M ^ 2 * (x.ofLp 1 - y.ofLp 1) ^ 2 := by
    rw [show (5 * x.ofLp 1 - 5 * y.ofLp 1) ^ 2 = 25 * (x.ofLp 1 - y.ofLp 1) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_right hM_sq (sq_nonneg _)
  have h2 : (M * x.ofLp 2 - M * y.ofLp 2) ^ 2 = M ^ 2 * (x.ofLp 2 - y.ofLp 2) ^ 2 := by ring
  linarith

/-- For $M \ge 5$, the stiff sum operator `exampleStiffSumOp M` is $(M + \frac{1}{5})$-Lipschitz
on `EuclideanSpace ℝ (Fin 3)`. -/
theorem lipschitzWith_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M) :
    LipschitzWith ⟨M + 1 / 5, by linarith⟩ (exampleStiffSumOp M) := by
  have hadd := (lipschitzWith_exampleStiffDiagOp hM).add lipschitzWith_exampleTrigOp
  refine hadd.weaken ?_
  have hM_nn : 0 ≤ M := by linarith
  exact Subtype.mk_le_mk.mpr (by simp [Real.coe_toNNReal M hM_nn])

/-- For $M \ge 5$, the set-valued lift `ofFun (exampleStiffSumOp M)` is maximally monotone on
`EuclideanSpace ℝ (Fin 3)`. -/
theorem isMaximalMonotone_ofFun_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M) :
    IsMaximalMonotone (ofFun (exampleStiffSumOp M)) :=
  isMaximalMonotone_ofFun_of_continuous (isMonotoneOperator_exampleStiffSumOp hM)
    (lipschitzWith_exampleStiffSumOp hM).continuous

/-- For any $M \in \mathbb{R}$ and $\mu > 0$, `exampleStiffSumOp M` is not $\mu$-strongly monotone
on `EuclideanSpace ℝ (Fin 3)` (establishing that $A_M + B$ is monotone without strong monotonicity
along the first coordinate near $x_0 = \pi$). -/
theorem not_isStronglyMonotoneOperator_exampleStiffSumOp {M : ℝ} {μ : ℝ} (hμ : 0 < μ) :
    ¬ IsStronglyMonotoneOperator μ (exampleStiffSumOp M) := by
  intro hsm
  let t : ℝ := min 1 μ
  have ht_pos : 0 < t := lt_min zero_lt_one hμ
  have ht_le_one : t ≤ 1 := min_le_left 1 μ
  have ht_le_μ : t ≤ μ := min_le_right 1 μ
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi + t, 0, 0]
  let y : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![Real.pi, 0, 0]
  have hineq := hsm x y
  rw [euclidean3_inner, euclidean3_norm_sq] at hineq
  simp only [PiLp.sub_apply, exampleStiffSumOp_ofLp_zero, exampleStiffSumOp_ofLp_one,
    exampleStiffSumOp_ofLp_two, x, y, vec3_zero, vec3_one, vec3_two, Real.sin_pi,
    sin_pi_add, mul_zero, add_zero, sub_self] at hineq
  have hsin_lb : t - t ^ 3 / 6 < Real.sin t := Real.sin_gt_sub_cube ht_pos
  have ht_sq_pos : 0 < t ^ 2 := sq_pos_of_pos ht_pos
  have ht4_le : t ^ 4 ≤ μ * t ^ 2 := by
    have ht_sq_le : t ^ 2 ≤ μ := by nlinarith
    nlinarith
  nlinarith

/-- Any Lipschitz constant $L$ of `exampleStiffSumOp M` satisfies $L \ge M$: if $L < M$, then
`exampleStiffSumOp M` is not $L$-Lipschitz on `EuclideanSpace ℝ (Fin 3)`. -/
theorem not_lipschitzWith_exampleStiffSumOp_of_lt {M : ℝ} {L : NNReal} (hL : (L : ℝ) < M) :
    ¬ LipschitzWith L (exampleStiffSumOp M) := by
  intro hlip
  have hM_pos : 0 < M := lt_of_le_of_lt L.coe_nonneg hL
  let x : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, 0, 1]
  have hdist := hlip.dist_le_mul x 0
  have hsq : dist (exampleStiffSumOp M x) (exampleStiffSumOp M 0) ^ 2 ≤ ((L : ℝ) * dist x 0) ^ 2 :=
    pow_le_pow_left₀ dist_nonneg hdist 2
  rw [euclidean3_dist_sq, mul_pow, euclidean3_dist_sq] at hsq
  simp only [exampleStiffSumOp_ofLp_zero, exampleStiffSumOp_ofLp_one, exampleStiffSumOp_ofLp_two,
    PiLp.zero_apply, x, vec3_zero, vec3_one, vec3_two, Real.sin_zero, Real.cos_zero,
    mul_zero, mul_one, add_zero, zero_add, sub_self, sub_zero] at hsq
  have hlt_sq : (L : ℝ) ^ 2 < M ^ 2 := by
    simpa only [pow_two] using mul_self_lt_mul_self L.coe_nonneg hL
  nlinarith [sq_nonneg ((1 / 10 : ℝ) * Real.cos 1 - 1 / 10)]

private lemma add_sin_eq_zero_iff (u : ℝ) : u + Real.sin u = 0 ↔ u = 0 := by
  constructor
  · intro hu
    rcases lt_trichotomy u 0 with hlt | rfl | hgt
    · have hpos : 0 < -u := neg_pos.mpr hlt
      rcases le_or_gt (-u) 1 with hle1 | hgt1
      · have hsin := Real.sin_gt_sub_cube hpos
        have hsin_neg : Real.sin (-u) = -Real.sin u := Real.sin_neg u
        have hcube_le : (-u) ^ 3 ≤ -u := by nlinarith [sq_nonneg u]
        linarith
      · have hsin := Real.neg_one_le_sin (-u)
        have hsin_neg : Real.sin (-u) = -Real.sin u := Real.sin_neg u
        linarith
    · rfl
    · rcases le_or_gt u 1 with hle1 | hgt1
      · have hsin := Real.sin_gt_sub_cube hgt
        have hcube_le : u ^ 3 ≤ u := by nlinarith [sq_nonneg u]
        linarith
      · have hsin := Real.neg_one_le_sin u
        linarith
  · rintro rfl
    simp

private lemma exampleStiffSumOp_eq_zero_coords {M : ℝ} (hM_ne : M ≠ 0)
    {x : EuclideanSpace ℝ (Fin 3)} (hx : exampleStiffSumOp M x = 0) :
    x.ofLp 0 = 0 ∧ x.ofLp 1 = -(1 / 50 : ℝ) * Real.cos (x.ofLp 2) ∧
      x.ofLp 2 = -(1 / (5 * M)) * Real.cos (x.ofLp 1) := by
  have hc0 : (exampleStiffSumOp M x).ofLp 0 = 0 := by rw [hx]; rfl
  have hc1 : (exampleStiffSumOp M x).ofLp 1 = 0 := by rw [hx]; rfl
  have hc2 : (exampleStiffSumOp M x).ofLp 2 = 0 := by rw [hx]; rfl
  simp only [exampleStiffSumOp_ofLp_zero, exampleStiffSumOp_ofLp_one,
    exampleStiffSumOp_ofLp_two] at hc0 hc1 hc2
  exact ⟨(add_sin_eq_zero_iff (x.ofLp 0)).mp (by linarith), by linarith,
    by field_simp [hM_ne]; linarith⟩

/-- Every zero $x^\star$ of `exampleStiffSumOp M` with $M \ge 5$ lies strictly inside the open box
$(-1, 1)^3$. -/
theorem abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero {M : ℝ} (hM : 5 ≤ M)
    {xStar : EuclideanSpace ℝ (Fin 3)} (hx : exampleStiffSumOp M xStar = 0) (i : Fin 3) :
    |xStar.ofLp i| < 1 := by
  have hM_pos : 0 < M := by linarith
  obtain ⟨hx0, hx1, hx2⟩ := exampleStiffSumOp_eq_zero_coords hM_pos.ne' hx
  fin_cases i
  · simp [hx0]
  · simp only [Fin.mk_one, hx1, abs_mul, abs_neg, abs_div, abs_one, Nat.abs_ofNat]
    linarith [Real.abs_cos_le_one (xStar.ofLp 2)]
  · simp only [Fin.reduceFinMk, hx2, abs_mul, abs_neg, abs_div, abs_one, Nat.abs_ofNat,
      abs_of_pos hM_pos]
    have hinv : (1 / (5 * M) : ℝ) ≤ 1 / 25 :=
      one_div_le_one_div_of_le (by norm_num) (by linarith)
    nlinarith [Real.abs_cos_le_one (xStar.ofLp 1), abs_nonneg (Real.cos (xStar.ofLp 1))]

/-- For $M \ge 5$, `exampleStiffSumOp M` has a unique zero on `EuclideanSpace ℝ (Fin 3)`. -/
theorem existsUnique_exampleStiffSumOp_eq_zero {M : ℝ} (hM : 5 ≤ M) :
    ∃! xStar : EuclideanSpace ℝ (Fin 3), exampleStiffSumOp M xStar = 0 := by
  have hM_pos : 0 < M := by linarith
  have hM_ne : M ≠ 0 := hM_pos.ne'
  let g : ℝ → ℝ := fun t ↦ -(1 / (5 * M)) * Real.cos t
  let f : ℝ → ℝ := fun t ↦ -(1 / 50 : ℝ) * Real.cos (g t)
  have hcon : ContractingWith (1 / 1250 : NNReal) f := by
    refine ⟨by norm_num, LipschitzWith.of_dist_le_mul fun t s ↦ ?_⟩
    simp only [Real.dist_eq, f, g, NNReal.coe_div, NNReal.coe_one, NNReal.coe_ofNat]
    have hrew1 : -(1 / 50 : ℝ) * Real.cos (-(1 / (5 * M)) * Real.cos t) -
        -(1 / 50 : ℝ) * Real.cos (-(1 / (5 * M)) * Real.cos s) =
        -(1 / 50 : ℝ) * (Real.cos (-(1 / (5 * M)) * Real.cos t) -
          Real.cos (-(1 / (5 * M)) * Real.cos s)) := by ring
    have hrew2 : -(1 / (5 * M)) * Real.cos t - -(1 / (5 * M)) * Real.cos s =
        -(1 / (5 * M)) * (Real.cos t - Real.cos s) := by ring
    rw [hrew1, abs_mul]
    have hc_outer := Real.abs_cos_sub_cos_le (-(1 / (5 * M)) * Real.cos t)
      (-(1 / (5 * M)) * Real.cos s)
    rw [hrew2, abs_mul] at hc_outer
    have hc_inner := Real.abs_cos_sub_cos_le t s
    have habs_50 : |-(1 / 50 : ℝ)| = 1 / 50 := by norm_num
    have habs_5M : |-(1 / (5 * M))| ≤ 1 / 25 := by
      rw [abs_neg, abs_of_pos (by positivity)]
      exact one_div_le_one_div_of_le (by norm_num) (by linarith)
    rw [habs_50]
    nlinarith [abs_nonneg (Real.cos t - Real.cos s)]
  let tStar : ℝ := ContractingWith.fixedPoint f hcon
  have htStar : f tStar = tStar := hcon.fixedPoint_isFixedPt
  let xStar : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![0, tStar, g tStar]
  have hchar : ∀ x : EuclideanSpace ℝ (Fin 3),
      exampleStiffSumOp M x = 0 ↔
        x.ofLp 0 = 0 ∧ x.ofLp 1 = f (x.ofLp 1) ∧ x.ofLp 2 = g (x.ofLp 1) := by
    intro x
    refine ⟨fun hx ↦ ?_, fun ⟨hx0, hx1, hx2⟩ ↦ ?_⟩
    · obtain ⟨hx0, hx1, hx2⟩ := exampleStiffSumOp_eq_zero_coords hM_ne hx
      have hx2g : x.ofLp 2 = g (x.ofLp 1) := hx2
      exact ⟨hx0, by dsimp only [f]; rw [← hx2g]; exact hx1, hx2g⟩
    · ext i; fin_cases i
      · simp [hx0]
      · simp only [Fin.mk_one, exampleStiffSumOp_ofLp_one, PiLp.zero_apply]
        have hf_eq : x.ofLp 1 = -(1 / 50 : ℝ) * Real.cos (x.ofLp 2) := by
          rw [hx1]; dsimp only [f]; rw [← hx2]
        linarith
      · simp only [Fin.reduceFinMk, exampleStiffSumOp_ofLp_two, PiLp.zero_apply, hx2, g]
        field_simp [hM_ne]; ring
  refine ⟨xStar, (hchar xStar).mpr ⟨rfl, htStar.symm, rfl⟩, fun y hy ↦ ?_⟩
  obtain ⟨hy0, hy1, hy2⟩ := (hchar y).mp hy
  have hyt : y.ofLp 1 = tStar := hcon.fixedPoint_unique hy1.symm
  ext i; fin_cases i
  · exact hy0
  · exact hyt
  · simp [xStar, hy2, hyt]

/-- For $M \ge 5$, `exampleStiffSumOp M` has a unique zero in the open box $(-1, 1)^3$ (matching the
global unique zero on `EuclideanSpace ℝ (Fin 3)`). -/
theorem existsUnique_zero_exampleStiffSumOp {M : ℝ} (hM : 5 ≤ M) :
    ∃! xStar : EuclideanSpace ℝ (Fin 3),
      exampleStiffSumOp M xStar = 0 ∧ ∀ i : Fin 3, |xStar.ofLp i| < 1 := by
  obtain ⟨xStar, hx0, huniq⟩ := existsUnique_exampleStiffSumOp_eq_zero hM
  refine ⟨xStar, ⟨hx0, abs_ofLp_lt_one_of_exampleStiffSumOp_eq_zero hM hx0⟩,
    fun y hy ↦ huniq y hy.1⟩

end Papers.arxiv_2609_29552
