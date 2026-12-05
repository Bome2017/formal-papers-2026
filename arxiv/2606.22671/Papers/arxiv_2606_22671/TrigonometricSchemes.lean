module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Andronick Arutyunov, Nikolay Korgin,
   "Interpolations: a linear algebra approach", arXiv:2606.22671,
   https://arxiv.org/abs/2606.22671. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2606_22671.DualScheme

import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.OrzechProperty

/-!
# Trigonometric Hermite and Lagrange Interpolation Schemes

Trigonometric interpolation schemes of Arutyunov and Korgin (`arXiv:2606.22671`) in Lean with
standard axioms, covering Section 5.2 and Section 6.1 of `splines-eng.tex`.

## Main declarations

* `trigTwoHermiteScheme`, `trigHermiteMatrix`, `dualEvalMatrix_trigTwoHermiteScheme`,
  `det_trigHermiteMatrix_factored`, `two_mul_det_trigHermiteMatrix`,
  `det_trigHermiteMatrix_nonneg`, `det_trigHermiteMatrix_le_eight`,
  `det_trigHermiteMatrix_pos_iff`, `det_trigHermiteMatrix_eq_zero_and_not_linearIndependent`:
  the order-$1$ scheme $\{t_1, t_2 \mid t_1, t_2 \mid \mathbb{T}_2[t]\}$, evaluation matrix,
  determinant formulas, sharp bounds $0 \le \det \le 8$, and degeneracy
  $t_1 - t_2 \in 2\pi\mathbb{Z}$.
* `trigHermiteDenom`, `trigHermiteBasis₁`–`trigHermiteBasis₄`, `trigHermiteBasisFun`,
  `trigHermiteBasis₁_conditions`–`trigHermiteBasis₄_conditions`,
  `coe_primalBasisOfDetNeZero_trigTwoHermiteScheme`, `existsUnique_trigTwoHermite`,
  `one_ne_two_pi_mul_int`, `two_ne_two_pi_mul_int`, `example_sinFiveAddFive_grid`,
  `example_cubicPoly_grid`: explicit dual basis in $\mathbb{T}_2[t]$, unique trigonometric Hermite
  interpolation, and panelwise interpolants on $\{1,2,3,4,5\}$ and $\{0,2,4,6\}$.
* `trigLagrangeStarPaper`, `trigLagrangeBasisPaper`, `errataTrigGrid`,
  `trigLagrangeStarPaper_notMem_trigSpace`, `trigLagrangeBasisPaper_notMem_trigSpace`,
  `errata_trigLagrangePaper_counterexample`: grid counterexample for the printed full-angle sine
  product in Section 6.1.
* `trigLagrangeStar`, `trigLagrangeBasis`, `mul_mem_trigSpace`, `halfAnglePair_mem_trigSpace_one`,
  `trigLagrangeStar_mem_trigSpace`, `trigLagrangeBasis_mem_trigSpace`, `PairwiseModTwoPiDistinct`,
  `finrank_trigSpace`, `linearIndependent_trigGen`, `trigBasis`, `trigLagrangeScheme`,
  `trigLagrangePrimalBasis`, `trigLagrangeDualBasis`, `trigLagrangeMatrix`,
  `isUnit_trigLagrangeMatrix_iff`, `existsUnique_trigLagrange`: half-angle basis in $\mathbb{T}_n$,
  unconditional $\dim_{\mathbb{R}} \mathbb{T}_n = 2n + 1$, and odd-node trigonometric Lagrange
  interpolation for all $n \in \mathbb{N}$.

## Source correspondence

* Section 5.2 (`\label{sec-trigpoly}`, lines 1265–1371): `\label{eq-T2}` (`trigTwoHermiteScheme`),
  matrix $\mathbf{A}$ on lines 1294–1300 (`trigHermiteMatrix`,
  `dualEvalMatrix_trigTwoHermiteScheme`),
  determinant identity and bounds on lines 1305–1311 (`two_mul_det_trigHermiteMatrix`,
  `det_trigHermiteMatrix_nonneg`, `det_trigHermiteMatrix_le_eight`,
  `det_trigHermiteMatrix_pos_iff`),
  basis $f_1, \dots, f_4$ on lines 1317–1322 (`trigHermiteBasis₁`–`trigHermiteBasis₄`), theorem on
  lines 1336–1347 (`existsUnique_trigTwoHermite`), remark on line 1349
  (`det_trigHermiteMatrix_eq_zero_and_not_linearIndependent`), and Example 5.3 on lines 1355–1371
  (`example_sinFiveAddFive_grid`, `example_cubicPoly_grid`).
* Section 6.1 (`\label{sec-zou25}`, lines 1375–1431): `\label{eq-schemezou=odd}`
  (`trigLagrangeScheme`), matrix $\mathbf{A}_z$ on lines 1395–1402 (`trigLagrangeMatrix`), and
  Proposition 6.1 / `\label{eq-trigLagr}` on lines 1419–1428 (`existsUnique_trigLagrange`).

## Formalization Notes

* Section 6.1 (`splines-eng.tex`, line 1409) defines $z_i^*(t) := \prod_{j \neq i} \sin(t - t_j)$
  using full angles instead of $\sin((t - t_j)/2)$, claiming $z_i^* \in \mathbb{T}_n$. For $n = 2$
  on $(0, \pi/6, \pi/3, 2\pi/3, 5\pi/6) \subset [0, 2\pi]$, `trigLagrangeStarPaper_notMem_trigSpace`
  and `trigLagrangeBasisPaper_notMem_trigSpace` prove $z_1^*(0) = 3/16 \neq 0$ while
  $z_1^*, z_1 \notin \mathbb{T}_2$. Half-angles (`trigLagrangeStar`, `trigLagrangeBasis`) restore
  $z_i^*, z_i \in \mathbb{T}_n$ and Proposition 6.1 (`existsUnique_trigLagrange`) for all $n$.
-/

@[expose] public section

namespace Papers.arxiv_2606_22671

open scoped Matrix

section TrigHermite

/-- Order-one Hermite scheme $\{t_1, t_2 \mid t_1, t_2 \mid \mathbb{T}_2[t]\}$ matching values and
first derivatives at $t_1$ and $t_2$ in `trigTwoSpace`. -/
noncomputable abbrev trigTwoHermiteScheme (t₁ t₂ : ℝ) : PointwiseInterpScheme where
  order := 1
  numConstraints := 4
  nodes := ![t₁, t₂, t₁, t₂]
  cutoffs := ![2]
  cutoffs_mono := by intro a b _; rw [Subsingleton.elim a b]
  cutoffs_le := by intro r; fin_cases r; decide
  space := trigTwoSpace
  smooth := by intro _ hf; exact contDiff_of_mem_trigTwoSpace hf

private lemma trigTwoHermiteScheme_derivOrder_vals (t₁ t₂ : ℝ) :
    (trigTwoHermiteScheme t₁ t₂).derivOrder 0 = 0 ∧
      (trigTwoHermiteScheme t₁ t₂).derivOrder 1 = 0 ∧
      (trigTwoHermiteScheme t₁ t₂).derivOrder 2 = 1 ∧
      (trigTwoHermiteScheme t₁ t₂).derivOrder 3 = 1 := by
  simp only [PointwiseInterpScheme.derivOrder_def, trigTwoHermiteScheme, Finset.card_filter,
    Fin.sum_univ_one]
  simp

/-- Evaluating the four functionals of `trigTwoHermiteScheme t₁ t₂` yields
$(f(t_1), f(t_2), f'(t_1), f'(t_2))$. -/
theorem trigTwoHermiteScheme_evalFunctional_apply_four (t₁ t₂ : ℝ) (f : trigTwoSpace) :
    (trigTwoHermiteScheme t₁ t₂).evalFunctional 0 f = f.1 t₁ ∧
      (trigTwoHermiteScheme t₁ t₂).evalFunctional 1 f = f.1 t₂ ∧
      (trigTwoHermiteScheme t₁ t₂).evalFunctional 2 f = deriv f.1 t₁ ∧
      (trigTwoHermiteScheme t₁ t₂).evalFunctional 3 f = deriv f.1 t₂ := by
  obtain ⟨h0, h1, h2, h3⟩ := trigTwoHermiteScheme_derivOrder_vals t₁ t₂
  rw [PointwiseInterpScheme.evalFunctional_apply, PointwiseInterpScheme.evalFunctional_apply,
    PointwiseInterpScheme.evalFunctional_apply, PointwiseInterpScheme.evalFunctional_apply]
  simp [h0, h1, h2, h3]

/-- Characterization of `IsInterpolant` for `trigTwoHermiteScheme t₁ t₂` via values and first
derivatives at $t_1$ and $t_2$. -/
theorem trigTwoHermiteScheme_isInterpolant_iff (t₁ t₂ : ℝ) (α : Fin 4 → ℝ) (p : ℝ → ℝ) :
    (trigTwoHermiteScheme t₁ t₂).IsInterpolant α p ↔
      p ∈ trigTwoSpace ∧ p t₁ = α 0 ∧ p t₂ = α 1 ∧ deriv p t₁ = α 2 ∧ deriv p t₂ = α 3 := by
  obtain ⟨h0, h1, h2, h3⟩ := trigTwoHermiteScheme_derivOrder_vals t₁ t₂
  rw [PointwiseInterpScheme.isInterpolant_iff]
  refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, by simpa [h0] using h 0, by simpa [h1] using h 1,
    by simpa [h2] using h 2, by simpa [h3] using h 3⟩, fun ⟨hp, e0, e1, e2, e3⟩ ↦ ⟨hp, fun i ↦ ?_⟩⟩
  fin_cases i <;> simp_all

/-- The $4 \times 4$ evaluation matrix $\mathbf{A}(t_1, t_2)$ of $(\delta^0_{t_1}, \delta^0_{t_2},
\delta^1_{t_1}, \delta^1_{t_2})$ on $(\sin t, \sin 2t, \cos t, \cos 2t)$. -/
noncomputable def trigHermiteMatrix (t₁ t₂ : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.sin t₁ | 0, 1 => Real.sin (2 * t₁)
    | 0, 2 => Real.cos t₁ | 0, 3 => Real.cos (2 * t₁)
    | 1, 0 => Real.sin t₂ | 1, 1 => Real.sin (2 * t₂)
    | 1, 2 => Real.cos t₂ | 1, 3 => Real.cos (2 * t₂)
    | 2, 0 => Real.cos t₁ | 2, 1 => 2 * Real.cos (2 * t₁)
    | 2, 2 => -Real.sin t₁ | 2, 3 => -2 * Real.sin (2 * t₁)
    | 3, 0 => Real.cos t₂ | 3, 1 => 2 * Real.cos (2 * t₂)
    | 3, 2 => -Real.sin t₂ | 3, 3 => -2 * Real.sin (2 * t₂)

theorem trigHermiteMatrix_def (t₁ t₂ : ℝ) :
    trigHermiteMatrix t₁ t₂ = Matrix.of fun i j ↦
      match i, j with
      | 0, 0 => Real.sin t₁ | 0, 1 => Real.sin (2 * t₁)
      | 0, 2 => Real.cos t₁ | 0, 3 => Real.cos (2 * t₁)
      | 1, 0 => Real.sin t₂ | 1, 1 => Real.sin (2 * t₂)
      | 1, 2 => Real.cos t₂ | 1, 3 => Real.cos (2 * t₂)
      | 2, 0 => Real.cos t₁ | 2, 1 => 2 * Real.cos (2 * t₁)
      | 2, 2 => -Real.sin t₁ | 2, 3 => -2 * Real.sin (2 * t₁)
      | 3, 0 => Real.cos t₂ | 3, 1 => 2 * Real.cos (2 * t₂)
      | 3, 2 => -Real.sin t₂ | 3, 3 => -2 * Real.sin (2 * t₂) := rfl

private lemma deriv_sin_two_mul (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.sin (2 * t)) x = 2 * Real.cos (2 * x) := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.sin (2 * t)) (Real.cos (2 * x) * (2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).sin
  linarith [h.deriv]

private lemma deriv_cos_two_mul (x : ℝ) :
    deriv (fun t : ℝ ↦ Real.cos (2 * t)) x = -2 * Real.sin (2 * x) := by
  have h : HasDerivAt (fun t : ℝ ↦ Real.cos (2 * t)) (-Real.sin (2 * x) * (2 * 1)) x :=
    ((hasDerivAt_id x).const_mul (2 : ℝ)).cos
  linarith [h.deriv]

/-- The dual evaluation matrix of `trigTwoHermiteScheme t₁ t₂` in `trigTwoBasis` equals
`trigHermiteMatrix t₁ t₂`. -/
theorem dualEvalMatrix_trigTwoHermiteScheme (t₁ t₂ : ℝ) :
    dualEvalMatrix (trigTwoHermiteScheme t₁ t₂).evalFunctional trigTwoBasis =
      trigHermiteMatrix t₁ t₂ := by
  ext i j; rw [dualEvalMatrix_apply]
  obtain ⟨e0, e1, e2, e3⟩ := trigTwoHermiteScheme_evalFunctional_apply_four t₁ t₂ (trigTwoBasis j)
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at *
  · rw [e0, coe_trigTwoBasis]; fin_cases j <;> rfl
  · rw [e1, coe_trigTwoBasis]; fin_cases j <;> rfl
  · erw [e2]; rw [coe_trigTwoBasis]; fin_cases j
    · change deriv (fun t ↦ Real.sin t) t₁ = Real.cos t₁; simp
    · change deriv (fun t ↦ Real.sin (2 * t)) t₁ = 2 * Real.cos (2 * t₁)
      exact deriv_sin_two_mul t₁
    · change deriv (fun t ↦ Real.cos t) t₁ = -Real.sin t₁; simp
    · change deriv (fun t ↦ Real.cos (2 * t)) t₁ = -2 * Real.sin (2 * t₁)
      exact deriv_cos_two_mul t₁
  · erw [e3]; rw [coe_trigTwoBasis]; fin_cases j
    · change deriv (fun t ↦ Real.sin t) t₂ = Real.cos t₂; simp
    · change deriv (fun t ↦ Real.sin (2 * t)) t₂ = 2 * Real.cos (2 * t₂)
      exact deriv_sin_two_mul t₂
    · change deriv (fun t ↦ Real.cos t) t₂ = -Real.sin t₂; simp
    · change deriv (fun t ↦ Real.cos (2 * t)) t₂ = -2 * Real.sin (2 * t₂)
      exact deriv_cos_two_mul t₂

private noncomputable def trigRotMatrix (u : ℝ) : Matrix (Fin 4) (Fin 4) ℝ :=
  Matrix.of fun i j ↦
    match i, j with
    | 0, 0 => Real.cos u | 0, 2 => Real.sin u
    | 1, 1 => Real.cos (2 * u) | 1, 3 => Real.sin (2 * u)
    | 2, 0 => -Real.sin u | 2, 2 => Real.cos u
    | 3, 1 => -Real.sin (2 * u) | 3, 3 => Real.cos (2 * u)
    | _, _ => 0

private lemma det_trigRotMatrix (u : ℝ) : (trigRotMatrix u).det = 1 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, trigRotMatrix, Fin.succAbove, Fin.lt_def]
  linear_combination (Real.cos (2 * u) ^ 2 + Real.sin (2 * u) ^ 2) * Real.sin_sq_add_cos_sq u +
    Real.sin_sq_add_cos_sq (2 * u)

private lemma trigHermiteMatrix_mul_rot (t₁ t₂ : ℝ) :
    trigHermiteMatrix t₁ t₂ * trigRotMatrix t₂ = trigHermiteMatrix (t₁ - t₂) 0 := by
  ext i j; rw [Matrix.mul_apply, Fin.sum_univ_four]
  have hsub2 : 2 * (t₁ - t₂) = 2 * t₁ - 2 * t₂ := by ring
  fin_cases i <;> fin_cases j <;>
    simp only [trigHermiteMatrix, neg_mul, Fin.zero_eta, Fin.isValue, Matrix.of_apply,
      trigRotMatrix, Fin.mk_one, Fin.reduceFinMk, mul_zero, zero_add, add_zero, mul_neg, neg_neg,
      Real.sin_zero, Real.cos_zero, mul_one, neg_zero]
  · rw [Real.sin_sub]; ring
  · rw [hsub2, Real.sin_sub]; ring
  · rw [Real.cos_sub]; ring
  · rw [hsub2, Real.cos_sub]; ring
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq t₂
  · linear_combination Real.sin_sq_add_cos_sq (2 * t₂)
  · rw [Real.cos_sub]
  · rw [hsub2, Real.cos_sub]; ring
  · rw [Real.sin_sub]; ring
  · rw [hsub2, Real.sin_sub]; ring
  · linear_combination Real.sin_sq_add_cos_sq t₂
  · linear_combination 2 * Real.sin_sq_add_cos_sq (2 * t₂)
  · ring
  · ring

/-- The determinant of `trigHermiteMatrix t₁ t₂` depends only on the grid step $t_1 - t_2$. -/
theorem det_trigHermiteMatrix_sub_zero (t₁ t₂ : ℝ) :
    (trigHermiteMatrix t₁ t₂).det = (trigHermiteMatrix (t₁ - t₂) 0).det := by
  rw [← trigHermiteMatrix_mul_rot t₁ t₂, Matrix.det_mul, det_trigRotMatrix, mul_one]

/-- Factored determinant formula:
$\det \mathbf{A}(t_1, t_2) = 2(1 - \cos(t_1 - t_2))^2 (\cos(t_1 - t_2) + 2)$. -/
theorem det_trigHermiteMatrix_factored (t₁ t₂ : ℝ) :
    (trigHermiteMatrix t₁ t₂).det =
      2 * (1 - Real.cos (t₁ - t₂)) ^ 2 * (Real.cos (t₁ - t₂) + 2) := by
  rw [det_trigHermiteMatrix_sub_zero]
  set d := t₁ - t₂
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_four]
  simp [Matrix.det_fin_three, trigHermiteMatrix, Fin.succAbove, Fin.lt_def,
    Real.sin_two_mul, Real.cos_two_mul]
  linear_combination (8 * Real.cos d ^ 2 - 10 * Real.cos d + 2) * Real.sin_sq_add_cos_sq d

/-- Exact harmonic determinant identity:
$2 \det \mathbf{A}(t_1, t_2) = -9\cos(t_1 - t_2) + \cos(3(t_1 - t_2)) + 8$. -/
theorem two_mul_det_trigHermiteMatrix (t₁ t₂ : ℝ) :
    2 * (trigHermiteMatrix t₁ t₂).det =
      -9 * Real.cos (t₁ - t₂) + Real.cos (3 * (t₁ - t₂)) + 8 := by
  rw [det_trigHermiteMatrix_factored, Real.cos_three_mul]; ring

/-- Nonnegativity of the trigonometric Hermite determinant: $0 \le \det \mathbf{A}(t_1, t_2)$. -/
theorem det_trigHermiteMatrix_nonneg (t₁ t₂ : ℝ) : 0 ≤ (trigHermiteMatrix t₁ t₂).det := by
  rw [det_trigHermiteMatrix_factored]
  have h2 : 0 ≤ Real.cos (t₁ - t₂) + 2 := by linarith [Real.neg_one_le_cos (t₁ - t₂)]
  positivity

/-- Sharp upper bound on the Hermite determinant: $\det \mathbf{A}(t_1, t_2) \le 8$. -/
theorem det_trigHermiteMatrix_le_eight (t₁ t₂ : ℝ) : (trigHermiteMatrix t₁ t₂).det ≤ 8 := by
  rw [det_trigHermiteMatrix_factored]
  set c := Real.cos (t₁ - t₂)
  have hc2 : c ≤ 1 := Real.cos_le_one (t₁ - t₂)
  have hdiff : 8 - 2 * (1 - c) ^ 2 * (c + 2) = 2 * (c + 1) ^ 2 * (2 - c) := by ring
  linarith [show 0 ≤ 2 * (c + 1) ^ 2 * (2 - c) from
    mul_nonneg (mul_nonneg (by norm_num) (sq_nonneg (c + 1))) (by linarith)]

/-- The upper bound $\det \mathbf{A}(t_1, t_2) = 8$ is attained when $t_1 - t_2 = \pi$. -/
theorem det_trigHermiteMatrix_eq_eight_of_sub_eq_pi {t₁ t₂ : ℝ} (h : t₁ - t₂ = Real.pi) :
    (trigHermiteMatrix t₁ t₂).det = 8 := by
  rw [det_trigHermiteMatrix_factored, h, Real.cos_pi]; norm_num

/-- Positivity characterization: $\det \mathbf{A}(t_1, t_2) > 0$ iff
$t_1 - t_2 \neq 2\pi k$ for all $k \in \mathbb{Z}$. -/
theorem det_trigHermiteMatrix_pos_iff (t₁ t₂ : ℝ) :
    0 < (trigHermiteMatrix t₁ t₂).det ↔ ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k := by
  rw [det_trigHermiteMatrix_factored]
  have hc_pos : 0 < Real.cos (t₁ - t₂) + 2 := by linarith [Real.neg_one_le_cos (t₁ - t₂)]
  refine ⟨fun hpos k hk ↦ ?_, fun hne ↦ ?_⟩
  · rw [(Real.cos_eq_one_iff (t₁ - t₂)).mpr ⟨k, by linarith⟩] at hpos; norm_num at hpos
  · have hcos_ne : Real.cos (t₁ - t₂) ≠ 1 := fun hcos ↦ by
      rcases (Real.cos_eq_one_iff (t₁ - t₂)).mp hcos with ⟨k, hk⟩
      exact hne k (by linarith)
    have hsq : 0 < (1 - Real.cos (t₁ - t₂)) ^ 2 := sq_pos_of_ne_zero (sub_ne_zero.mpr hcos_ne.symm)
    positivity

/-- Non-vanishing characterization: $\det \mathbf{A}(t_1, t_2) \neq 0$ iff
$t_1 - t_2 \neq 2\pi k$ for all $k \in \mathbb{Z}$. -/
theorem det_trigHermiteMatrix_ne_zero_iff (t₁ t₂ : ℝ) :
    (trigHermiteMatrix t₁ t₂).det ≠ 0 ↔ ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k := by
  rw [← det_trigHermiteMatrix_pos_iff]
  exact ⟨fun hne ↦ lt_of_le_of_ne (det_trigHermiteMatrix_nonneg t₁ t₂) hne.symm, ne_of_gt⟩

/-- Invertibility characterization: $\mathbf{A}(t_1, t_2)$ is invertible iff
$t_1 - t_2 \neq 2\pi k$ for all $k \in \mathbb{Z}$. -/
theorem isUnit_trigHermiteMatrix_iff (t₁ t₂ : ℝ) :
    IsUnit (trigHermiteMatrix t₁ t₂) ↔ ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, det_trigHermiteMatrix_ne_zero_iff]

/-- Degeneracy when $t_1 - t_2 \in 2\pi\mathbb{Z}$: the determinant vanishes and the Hermite
evaluation functionals on $\mathbb{T}_2[t]$ are not linearly independent. -/
theorem det_trigHermiteMatrix_eq_zero_and_not_linearIndependent {t₁ t₂ : ℝ}
    (hdeg : ∃ k : ℤ, t₁ - t₂ = 2 * Real.pi * k) :
    (trigHermiteMatrix t₁ t₂).det = 0 ∧
      ¬ LinearIndependent ℝ (trigTwoHermiteScheme t₁ t₂).evalFunctional := by
  have hnot : ¬ ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k := by
    rcases hdeg with ⟨k, hk⟩; exact fun hall ↦ hall k hk
  have hdet0 : (trigHermiteMatrix t₁ t₂).det = 0 :=
    not_ne_iff.mp (mt (det_trigHermiteMatrix_ne_zero_iff t₁ t₂).mp hnot)
  refine ⟨hdet0, ?_⟩
  rw [← det_dualEvalMatrix_ne_zero_iff _ trigTwoBasis, dualEvalMatrix_trigTwoHermiteScheme]
  exact not_not.mpr hdet0

/-- Common denominator $-9\cos(t_1 - t_2) + \cos(3(t_1 - t_2)) + 8$ of the Hermite basis. -/
noncomputable def trigHermiteDenom (t₁ t₂ : ℝ) : ℝ :=
  -9 * Real.cos (t₁ - t₂) + Real.cos (3 * (t₁ - t₂)) + 8

theorem trigHermiteDenom_def (t₁ t₂ : ℝ) :
    trigHermiteDenom t₁ t₂ = -9 * Real.cos (t₁ - t₂) + Real.cos (3 * (t₁ - t₂)) + 8 := rfl

/-- `trigHermiteDenom t₁ t₂` equals $2 \det \mathbf{A}(t_1, t_2)$. -/
theorem trigHermiteDenom_eq_two_mul_det (t₁ t₂ : ℝ) :
    trigHermiteDenom t₁ t₂ = 2 * (trigHermiteMatrix t₁ t₂).det :=
  (two_mul_det_trigHermiteMatrix t₁ t₂).symm

/-- Symmetry of `trigHermiteDenom` under swapping $t_1$ and $t_2$. -/
theorem trigHermiteDenom_swap (t₁ t₂ : ℝ) : trigHermiteDenom t₂ t₁ = trigHermiteDenom t₁ t₂ := by
  simp only [trigHermiteDenom, show t₂ - t₁ = -(t₁ - t₂) by ring,
    show 3 * -(t₁ - t₂) = -(3 * (t₁ - t₂)) by ring, Real.cos_neg]

/-- Non-vanishing of `trigHermiteDenom t₁ t₂` when $t_1 - t_2 \notin 2\pi\mathbb{Z}$. -/
theorem trigHermiteDenom_ne_zero {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    trigHermiteDenom t₁ t₂ ≠ 0 := by
  rw [trigHermiteDenom_eq_two_mul_det]
  exact mul_ne_zero two_ne_zero ((det_trigHermiteMatrix_ne_zero_iff t₁ t₂).mpr ht)

/-- First trigonometric Hermite basis function $f_1(t)$ dual to $\delta^0_{t_1}$ in
$\mathbb{T}_2[t]$. -/
noncomputable def trigHermiteBasis₁ (t₁ t₂ t : ℝ) : ℝ :=
  (4 * Real.cos (t₁ - t) + 4 * Real.cos (2 * t₁ - 2 * t) -
    6 * Real.cos (-2 * t₁ + t₂ + t) - Real.cos (t₁ - 3 * t₂ + 2 * t) -
    3 * Real.cos (t₁ + t₂ - 2 * t) + 2 * Real.cos (2 * t₁ - 3 * t₂ + t)) /
    trigHermiteDenom t₁ t₂

theorem trigHermiteBasis₁_def (t₁ t₂ t : ℝ) :
    trigHermiteBasis₁ t₁ t₂ t =
      (4 * Real.cos (t₁ - t) + 4 * Real.cos (2 * t₁ - 2 * t) -
        6 * Real.cos (-2 * t₁ + t₂ + t) - Real.cos (t₁ - 3 * t₂ + 2 * t) -
        3 * Real.cos (t₁ + t₂ - 2 * t) + 2 * Real.cos (2 * t₁ - 3 * t₂ + t)) /
        trigHermiteDenom t₁ t₂ := rfl

/-- Second trigonometric Hermite basis function $f_2(t)$ dual to $\delta^0_{t_2}$ in
$\mathbb{T}_2[t]$. -/
noncomputable def trigHermiteBasis₂ (t₁ t₂ t : ℝ) : ℝ :=
  (4 * Real.cos (t₂ - t) + 4 * Real.cos (2 * t₂ - 2 * t) -
    Real.cos (-3 * t₁ + t₂ + 2 * t) + 2 * Real.cos (-3 * t₁ + 2 * t₂ + t) -
    6 * Real.cos (t₁ - 2 * t₂ + t) - 3 * Real.cos (t₁ + t₂ - 2 * t)) /
    trigHermiteDenom t₁ t₂

theorem trigHermiteBasis₂_def (t₁ t₂ t : ℝ) :
    trigHermiteBasis₂ t₁ t₂ t =
      (4 * Real.cos (t₂ - t) + 4 * Real.cos (2 * t₂ - 2 * t) -
        Real.cos (-3 * t₁ + t₂ + 2 * t) + 2 * Real.cos (-3 * t₁ + 2 * t₂ + t) -
        6 * Real.cos (t₁ - 2 * t₂ + t) - 3 * Real.cos (t₁ + t₂ - 2 * t)) /
        trigHermiteDenom t₁ t₂ := rfl

/-- Third trigonometric Hermite basis function $f_3(t)$ dual to $\delta^1_{t_1}$ in
$\mathbb{T}_2[t]$. -/
noncomputable def trigHermiteBasis₃ (t₁ t₂ t : ℝ) : ℝ :=
  (-4 * Real.sin (t₁ - t) - 2 * Real.sin (2 * t₁ - 2 * t) -
    3 * Real.sin (-2 * t₁ + t₂ + t) + Real.sin (t₁ - 3 * t₂ + 2 * t) +
    3 * Real.sin (t₁ + t₂ - 2 * t) - Real.sin (2 * t₁ - 3 * t₂ + t)) /
    trigHermiteDenom t₁ t₂

theorem trigHermiteBasis₃_def (t₁ t₂ t : ℝ) :
    trigHermiteBasis₃ t₁ t₂ t =
      (-4 * Real.sin (t₁ - t) - 2 * Real.sin (2 * t₁ - 2 * t) -
        3 * Real.sin (-2 * t₁ + t₂ + t) + Real.sin (t₁ - 3 * t₂ + 2 * t) +
        3 * Real.sin (t₁ + t₂ - 2 * t) - Real.sin (2 * t₁ - 3 * t₂ + t)) /
        trigHermiteDenom t₁ t₂ := rfl

/-- Fourth trigonometric Hermite basis function $f_4(t)$ dual to $\delta^1_{t_2}$ in
$\mathbb{T}_2[t]$. -/
noncomputable def trigHermiteBasis₄ (t₁ t₂ t : ℝ) : ℝ :=
  (-4 * Real.sin (t₂ - t) - 2 * Real.sin (2 * t₂ - 2 * t) +
    Real.sin (-3 * t₁ + t₂ + 2 * t) - Real.sin (-3 * t₁ + 2 * t₂ + t) -
    3 * Real.sin (t₁ - 2 * t₂ + t) + 3 * Real.sin (t₁ + t₂ - 2 * t)) /
    trigHermiteDenom t₁ t₂

theorem trigHermiteBasis₄_def (t₁ t₂ t : ℝ) :
    trigHermiteBasis₄ t₁ t₂ t =
      (-4 * Real.sin (t₂ - t) - 2 * Real.sin (2 * t₂ - 2 * t) +
        Real.sin (-3 * t₁ + t₂ + 2 * t) - Real.sin (-3 * t₁ + 2 * t₂ + t) -
        3 * Real.sin (t₁ - 2 * t₂ + t) + 3 * Real.sin (t₁ + t₂ - 2 * t)) /
        trigHermiteDenom t₁ t₂ := rfl

/-- Node-swap symmetry relating $f_2$ to $f_1$: $f_2(t_1, t_2, t) = f_1(t_2, t_1, t)$. -/
theorem trigHermiteBasis₂_eq_swap (t₁ t₂ t : ℝ) :
    trigHermiteBasis₂ t₁ t₂ t = trigHermiteBasis₁ t₂ t₁ t := by
  rw [trigHermiteBasis₂, trigHermiteBasis₁, trigHermiteDenom_swap]; congr 1
  rw [show t₁ - 2 * t₂ + t = -2 * t₂ + t₁ + t by ring,
    show -3 * t₁ + t₂ + 2 * t = t₂ - 3 * t₁ + 2 * t by ring,
    show t₁ + t₂ - 2 * t = t₂ + t₁ - 2 * t by ring,
    show -3 * t₁ + 2 * t₂ + t = 2 * t₂ - 3 * t₁ + t by ring]; ring

/-- Node-swap symmetry relating $f_4$ to $f_3$: $f_4(t_1, t_2, t) = f_3(t_2, t_1, t)$. -/
theorem trigHermiteBasis₄_eq_swap (t₁ t₂ t : ℝ) :
    trigHermiteBasis₄ t₁ t₂ t = trigHermiteBasis₃ t₂ t₁ t := by
  rw [trigHermiteBasis₄, trigHermiteBasis₃, trigHermiteDenom_swap]; congr 1
  rw [show t₁ - 2 * t₂ + t = -2 * t₂ + t₁ + t by ring,
    show -3 * t₁ + t₂ + 2 * t = t₂ - 3 * t₁ + 2 * t by ring,
    show t₁ + t₂ - 2 * t = t₂ + t₁ - 2 * t by ring,
    show -3 * t₁ + 2 * t₂ + t = 2 * t₂ - 3 * t₁ + t by ring]; ring

/-- Indexed family $(f_1, f_2, f_3, f_4)$ of the four trigonometric Hermite basis functions. -/
noncomputable def trigHermiteBasisFun (t₁ t₂ : ℝ) : Fin 4 → (ℝ → ℝ) :=
  ![trigHermiteBasis₁ t₁ t₂, trigHermiteBasis₂ t₁ t₂,
    trigHermiteBasis₃ t₁ t₂, trigHermiteBasis₄ t₁ t₂]

@[simp, grind =]
theorem trigHermiteBasisFun_zero (t₁ t₂ : ℝ) :
    trigHermiteBasisFun t₁ t₂ 0 = trigHermiteBasis₁ t₁ t₂ := rfl

@[simp, grind =]
theorem trigHermiteBasisFun_one (t₁ t₂ : ℝ) :
    trigHermiteBasisFun t₁ t₂ 1 = trigHermiteBasis₂ t₁ t₂ := rfl

@[simp, grind =]
theorem trigHermiteBasisFun_two (t₁ t₂ : ℝ) :
    trigHermiteBasisFun t₁ t₂ 2 = trigHermiteBasis₃ t₁ t₂ := rfl

@[simp, grind =]
theorem trigHermiteBasisFun_three (t₁ t₂ : ℝ) :
    trigHermiteBasisFun t₁ t₂ 3 = trigHermiteBasis₄ t₁ t₂ := rfl

private lemma sin_cos_mem_trigTwoSpace :
    (fun t ↦ Real.sin t) ∈ trigTwoSpace ∧ (fun t ↦ Real.sin (2 * t)) ∈ trigTwoSpace ∧
      (fun t ↦ Real.cos t) ∈ trigTwoSpace ∧ (fun t ↦ Real.cos (2 * t)) ∈ trigTwoSpace := by
  rw [trigTwoSpace_def]
  exact ⟨Submodule.subset_span ⟨0, by ext t; simp⟩, Submodule.subset_span ⟨1, by ext t; simp⟩,
    Submodule.subset_span ⟨2, by ext t; simp⟩, Submodule.subset_span ⟨3, by ext t; simp⟩⟩

private lemma cos_add_mem_trigTwoSpace (a : ℝ) {k : ℝ} (hk : k = 1 ∨ k = 2) :
    (fun t ↦ Real.cos (a + k * t)) ∈ trigTwoSpace ∧
      (fun t ↦ Real.cos (a - k * t)) ∈ trigTwoSpace := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := sin_cos_mem_trigTwoSpace
  rcases hk with rfl | rfl
  · refine ⟨?_, ?_⟩
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ (Real.cos a) hc1)
        (Submodule.smul_mem _ (Real.sin a) hs1) using 1; ext t; simp [Real.cos_add]
    · convert Submodule.add_mem _ (Submodule.smul_mem _ (Real.cos a) hc1)
        (Submodule.smul_mem _ (Real.sin a) hs1) using 1; ext t; simp [Real.cos_sub]
  · refine ⟨?_, ?_⟩
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ (Real.cos a) hc2)
        (Submodule.smul_mem _ (Real.sin a) hs2) using 1; ext t; simp [Real.cos_add]
    · convert Submodule.add_mem _ (Submodule.smul_mem _ (Real.cos a) hc2)
        (Submodule.smul_mem _ (Real.sin a) hs2) using 1; ext t; simp [Real.cos_sub]

private lemma sin_add_mem_trigTwoSpace (a : ℝ) {k : ℝ} (hk : k = 1 ∨ k = 2) :
    (fun t ↦ Real.sin (a + k * t)) ∈ trigTwoSpace ∧
      (fun t ↦ Real.sin (a - k * t)) ∈ trigTwoSpace := by
  obtain ⟨hs1, hs2, hc1, hc2⟩ := sin_cos_mem_trigTwoSpace
  rcases hk with rfl | rfl
  · refine ⟨?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.smul_mem _ (Real.sin a) hc1)
        (Submodule.smul_mem _ (Real.cos a) hs1) using 1; ext t; simp [Real.sin_add, mul_comm]
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ (Real.sin a) hc1)
        (Submodule.smul_mem _ (Real.cos a) hs1) using 1; ext t; simp [Real.sin_sub, mul_comm]
  · refine ⟨?_, ?_⟩
    · convert Submodule.add_mem _ (Submodule.smul_mem _ (Real.sin a) hc2)
        (Submodule.smul_mem _ (Real.cos a) hs2) using 1; ext t; simp [Real.sin_add, mul_comm]
    · convert Submodule.sub_mem _ (Submodule.smul_mem _ (Real.sin a) hc2)
        (Submodule.smul_mem _ (Real.cos a) hs2) using 1; ext t; simp [Real.sin_sub, mul_comm]

/-- Membership of $f_1(t_1, t_2, \cdot)$ in $\mathbb{T}_2[t]$. -/
theorem trigHermiteBasis₁_mem_trigTwoSpace (t₁ t₂ : ℝ) :
    trigHermiteBasis₁ t₁ t₂ ∈ trigTwoSpace := by
  convert Submodule.smul_mem _ (trigHermiteDenom t₁ t₂)⁻¹
    (Submodule.add_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _ (Submodule.sub_mem _
      (Submodule.add_mem _
        (Submodule.smul_mem _ (4 : ℝ) (cos_add_mem_trigTwoSpace t₁ (Or.inl rfl)).2)
        (Submodule.smul_mem _ (4 : ℝ) (cos_add_mem_trigTwoSpace (2 * t₁) (Or.inr rfl)).2))
      (Submodule.smul_mem _ (6 : ℝ) (cos_add_mem_trigTwoSpace (-2 * t₁ + t₂) (Or.inl rfl)).1))
      (cos_add_mem_trigTwoSpace (t₁ - 3 * t₂) (Or.inr rfl)).1)
      (Submodule.smul_mem _ (3 : ℝ) (cos_add_mem_trigTwoSpace (t₁ + t₂) (Or.inr rfl)).2))
      (Submodule.smul_mem _ (2 : ℝ) (cos_add_mem_trigTwoSpace (2 * t₁ - 3 * t₂) (Or.inl rfl)).1))
    using 1
  ext t; simp [trigHermiteBasis₁, div_eq_inv_mul]

/-- Membership of $f_2(t_1, t_2, \cdot)$ in $\mathbb{T}_2[t]$. -/
theorem trigHermiteBasis₂_mem_trigTwoSpace (t₁ t₂ : ℝ) :
    trigHermiteBasis₂ t₁ t₂ ∈ trigTwoSpace :=
  funext (trigHermiteBasis₂_eq_swap t₁ t₂) ▸ trigHermiteBasis₁_mem_trigTwoSpace t₂ t₁

/-- Membership of $f_3(t_1, t_2, \cdot)$ in $\mathbb{T}_2[t]$. -/
theorem trigHermiteBasis₃_mem_trigTwoSpace (t₁ t₂ : ℝ) :
    trigHermiteBasis₃ t₁ t₂ ∈ trigTwoSpace := by
  convert Submodule.smul_mem _ (trigHermiteDenom t₁ t₂)⁻¹
    (Submodule.sub_mem _ (Submodule.add_mem _ (Submodule.add_mem _ (Submodule.sub_mem _
      (Submodule.sub_mem _
        (Submodule.smul_mem _ (-4 : ℝ) (sin_add_mem_trigTwoSpace t₁ (Or.inl rfl)).2)
        (Submodule.smul_mem _ (2 : ℝ) (sin_add_mem_trigTwoSpace (2 * t₁) (Or.inr rfl)).2))
      (Submodule.smul_mem _ (3 : ℝ) (sin_add_mem_trigTwoSpace (-2 * t₁ + t₂) (Or.inl rfl)).1))
      (sin_add_mem_trigTwoSpace (t₁ - 3 * t₂) (Or.inr rfl)).1)
      (Submodule.smul_mem _ (3 : ℝ) (sin_add_mem_trigTwoSpace (t₁ + t₂) (Or.inr rfl)).2))
      (sin_add_mem_trigTwoSpace (2 * t₁ - 3 * t₂) (Or.inl rfl)).1)
    using 1
  ext t; simp [trigHermiteBasis₃, div_eq_inv_mul]

/-- Membership of $f_4(t_1, t_2, \cdot)$ in $\mathbb{T}_2[t]$. -/
theorem trigHermiteBasis₄_mem_trigTwoSpace (t₁ t₂ : ℝ) :
    trigHermiteBasis₄ t₁ t₂ ∈ trigTwoSpace :=
  funext (trigHermiteBasis₄_eq_swap t₁ t₂) ▸ trigHermiteBasis₃_mem_trigTwoSpace t₂ t₁

/-- Every function in `trigHermiteBasisFun t₁ t₂` belongs to `trigTwoSpace`. -/
theorem trigHermiteBasisFun_mem_trigTwoSpace (t₁ t₂ : ℝ) (i : Fin 4) :
    trigHermiteBasisFun t₁ t₂ i ∈ trigTwoSpace := by
  fin_cases i
  exacts [trigHermiteBasis₁_mem_trigTwoSpace t₁ t₂, trigHermiteBasis₂_mem_trigTwoSpace t₁ t₂,
    trigHermiteBasis₃_mem_trigTwoSpace t₁ t₂, trigHermiteBasis₄_mem_trigTwoSpace t₁ t₂]

private lemma deriv_trigHermiteBasis₁_formula (t₁ t₂ x : ℝ) :
    deriv (trigHermiteBasis₁ t₁ t₂) x =
      (4 * Real.sin (t₁ - x) + 8 * Real.sin (2 * t₁ - 2 * x) +
        6 * Real.sin (-2 * t₁ + t₂ + x) + 2 * Real.sin (t₁ - 3 * t₂ + 2 * x) -
        6 * Real.sin (t₁ + t₂ - 2 * x) - 2 * Real.sin (2 * t₁ - 3 * t₂ + x)) /
        trigHermiteDenom t₁ t₂ := by
  have hd : HasDerivAt (trigHermiteBasis₁ t₁ t₂)
      ((4 * (-Real.sin (t₁ - x) * (0 - 1)) + 4 * (-Real.sin (2 * t₁ - 2 * x) * (0 - 2 * 1)) -
        6 * (-Real.sin (-2 * t₁ + t₂ + x) * (0 + 1)) -
        (-Real.sin (t₁ - 3 * t₂ + 2 * x) * (0 + 2 * 1)) -
        3 * (-Real.sin (t₁ + t₂ - 2 * x) * (0 - 2 * 1)) +
        2 * (-Real.sin (2 * t₁ - 3 * t₂ + x) * (0 + 1))) / trigHermiteDenom t₁ t₂) x :=
    (((((((((hasDerivAt_const x t₁).sub (hasDerivAt_id x)).cos).const_mul 4).add
      ((((hasDerivAt_const x (2 * t₁)).sub ((hasDerivAt_id x).const_mul 2)).cos).const_mul 4)).sub
      ((((hasDerivAt_const x (-2 * t₁ + t₂)).add (hasDerivAt_id x)).cos).const_mul 6)).sub
      (((hasDerivAt_const x (t₁ - 3 * t₂)).add ((hasDerivAt_id x).const_mul 2)).cos)).sub
      ((((hasDerivAt_const x (t₁ + t₂)).sub ((hasDerivAt_id x).const_mul 2)).cos).const_mul 3)).add
      ((((hasDerivAt_const x (2 * t₁ - 3 * t₂)).add (hasDerivAt_id x)).cos).const_mul 2)).div_const
      (trigHermiteDenom t₁ t₂)
  rw [hd.deriv]; ring

private lemma deriv_trigHermiteBasis₃_formula (t₁ t₂ x : ℝ) :
    deriv (trigHermiteBasis₃ t₁ t₂) x =
      (4 * Real.cos (t₁ - x) + 4 * Real.cos (2 * t₁ - 2 * x) -
        3 * Real.cos (-2 * t₁ + t₂ + x) + 2 * Real.cos (t₁ - 3 * t₂ + 2 * x) -
        6 * Real.cos (t₁ + t₂ - 2 * x) - Real.cos (2 * t₁ - 3 * t₂ + x)) /
        trigHermiteDenom t₁ t₂ := by
  have hd : HasDerivAt (trigHermiteBasis₃ t₁ t₂)
      ((-4 * (Real.cos (t₁ - x) * (0 - 1)) - 2 * (Real.cos (2 * t₁ - 2 * x) * (0 - 2 * 1)) -
        3 * (Real.cos (-2 * t₁ + t₂ + x) * (0 + 1)) +
        Real.cos (t₁ - 3 * t₂ + 2 * x) * (0 + 2 * 1) +
        3 * (Real.cos (t₁ + t₂ - 2 * x) * (0 - 2 * 1)) -
        Real.cos (2 * t₁ - 3 * t₂ + x) * (0 + 1)) / trigHermiteDenom t₁ t₂) x :=
    (((((((((hasDerivAt_const x t₁).sub (hasDerivAt_id x)).sin).const_mul (-4)).sub
      ((((hasDerivAt_const x (2 * t₁)).sub ((hasDerivAt_id x).const_mul 2)).sin).const_mul 2)).sub
      ((((hasDerivAt_const x (-2 * t₁ + t₂)).add (hasDerivAt_id x)).sin).const_mul 3)).add
      (((hasDerivAt_const x (t₁ - 3 * t₂)).add ((hasDerivAt_id x).const_mul 2)).sin)).add
      ((((hasDerivAt_const x (t₁ + t₂)).sub ((hasDerivAt_id x).const_mul 2)).sin).const_mul 3)).sub
      (((hasDerivAt_const x (2 * t₁ - 3 * t₂)).add (hasDerivAt_id x)).sin)).div_const
      (trigHermiteDenom t₁ t₂)
  rw [hd.deriv]; ring

private lemma swap_step_ne_two_pi_mul_int {t₁ t₂ : ℝ}
    (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) : ∀ k : ℤ, t₂ - t₁ ≠ 2 * Real.pi * k :=
  fun k hk ↦ ht (-k) (by push_cast; linarith)

/-- Endpoint value and derivative conditions for $f_1$:
$f_1(t_1) = 1$, $f_1(t_2) = 0$, $f_1'(t_1) = 0$, $f_1'(t_2) = 0$. -/
theorem trigHermiteBasis₁_conditions {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    trigHermiteBasis₁ t₁ t₂ t₁ = 1 ∧ trigHermiteBasis₁ t₁ t₂ t₂ = 0 ∧
      deriv (trigHermiteBasis₁ t₁ t₂) t₁ = 0 ∧ deriv (trigHermiteBasis₁ t₁ t₂) t₂ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trigHermiteBasis₁, div_eq_one_iff_eq (trigHermiteDenom_ne_zero ht), trigHermiteDenom,
      show t₁ - t₁ = 0 by ring, show 2 * t₁ - 2 * t₁ = 0 by ring,
      show -2 * t₁ + t₂ + t₁ = -(t₁ - t₂) by ring,
      show t₁ - 3 * t₂ + 2 * t₁ = 3 * (t₁ - t₂) by ring,
      show t₁ + t₂ - 2 * t₁ = -(t₁ - t₂) by ring,
      show 2 * t₁ - 3 * t₂ + t₁ = 3 * (t₁ - t₂) by ring, Real.cos_zero, Real.cos_neg]; ring
  · rw [trigHermiteBasis₁, show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring,
      show -2 * t₁ + t₂ + t₂ = -(2 * (t₁ - t₂)) by ring,
      show t₁ - 3 * t₂ + 2 * t₂ = t₁ - t₂ by ring,
      show t₁ + t₂ - 2 * t₂ = t₁ - t₂ by ring,
      show 2 * t₁ - 3 * t₂ + t₂ = 2 * (t₁ - t₂) by ring, Real.cos_neg]; ring
  · rw [deriv_trigHermiteBasis₁_formula, show t₁ - t₁ = 0 by ring, show 2 * t₁ - 2 * t₁ = 0 by ring,
      show -2 * t₁ + t₂ + t₁ = -(t₁ - t₂) by ring,
      show t₁ - 3 * t₂ + 2 * t₁ = 3 * (t₁ - t₂) by ring,
      show t₁ + t₂ - 2 * t₁ = -(t₁ - t₂) by ring,
      show 2 * t₁ - 3 * t₂ + t₁ = 3 * (t₁ - t₂) by ring, Real.sin_zero, Real.sin_neg]; ring
  · rw [deriv_trigHermiteBasis₁_formula, show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring,
      show -2 * t₁ + t₂ + t₂ = -(2 * (t₁ - t₂)) by ring,
      show t₁ - 3 * t₂ + 2 * t₂ = t₁ - t₂ by ring,
      show t₁ + t₂ - 2 * t₂ = t₁ - t₂ by ring,
      show 2 * t₁ - 3 * t₂ + t₂ = 2 * (t₁ - t₂) by ring, Real.sin_neg]; ring

/-- Endpoint value and derivative conditions for $f_2$:
$f_2(t_1) = 0$, $f_2(t_2) = 1$, $f_2'(t_1) = 0$, $f_2'(t_2) = 0$. -/
theorem trigHermiteBasis₂_conditions {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    trigHermiteBasis₂ t₁ t₂ t₁ = 0 ∧ trigHermiteBasis₂ t₁ t₂ t₂ = 1 ∧
      deriv (trigHermiteBasis₂ t₁ t₂) t₁ = 0 ∧ deriv (trigHermiteBasis₂ t₁ t₂) t₂ = 0 := by
  obtain ⟨v1, v2, d1, d2⟩ := trigHermiteBasis₁_conditions (swap_step_ne_two_pi_mul_int ht)
  rw [funext (trigHermiteBasis₂_eq_swap t₁ t₂)]; exact ⟨v2, v1, d2, d1⟩

/-- Endpoint value and derivative conditions for $f_3$:
$f_3(t_1) = 0$, $f_3(t_2) = 0$, $f_3'(t_1) = 1$, $f_3'(t_2) = 0$. -/
theorem trigHermiteBasis₃_conditions {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    trigHermiteBasis₃ t₁ t₂ t₁ = 0 ∧ trigHermiteBasis₃ t₁ t₂ t₂ = 0 ∧
      deriv (trigHermiteBasis₃ t₁ t₂) t₁ = 1 ∧ deriv (trigHermiteBasis₃ t₁ t₂) t₂ = 0 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [trigHermiteBasis₃, show t₁ - t₁ = 0 by ring, show 2 * t₁ - 2 * t₁ = 0 by ring,
      show -2 * t₁ + t₂ + t₁ = -(t₁ - t₂) by ring,
      show t₁ - 3 * t₂ + 2 * t₁ = 3 * (t₁ - t₂) by ring,
      show t₁ + t₂ - 2 * t₁ = -(t₁ - t₂) by ring,
      show 2 * t₁ - 3 * t₂ + t₁ = 3 * (t₁ - t₂) by ring, Real.sin_zero, Real.sin_neg]; ring
  · rw [trigHermiteBasis₃, show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring,
      show -2 * t₁ + t₂ + t₂ = -(2 * (t₁ - t₂)) by ring,
      show t₁ - 3 * t₂ + 2 * t₂ = t₁ - t₂ by ring,
      show t₁ + t₂ - 2 * t₂ = t₁ - t₂ by ring,
      show 2 * t₁ - 3 * t₂ + t₂ = 2 * (t₁ - t₂) by ring, Real.sin_neg]; ring
  · rw [deriv_trigHermiteBasis₃_formula, div_eq_one_iff_eq (trigHermiteDenom_ne_zero ht),
      trigHermiteDenom, show t₁ - t₁ = 0 by ring, show 2 * t₁ - 2 * t₁ = 0 by ring,
      show -2 * t₁ + t₂ + t₁ = -(t₁ - t₂) by ring,
      show t₁ - 3 * t₂ + 2 * t₁ = 3 * (t₁ - t₂) by ring,
      show t₁ + t₂ - 2 * t₁ = -(t₁ - t₂) by ring,
      show 2 * t₁ - 3 * t₂ + t₁ = 3 * (t₁ - t₂) by ring, Real.cos_zero, Real.cos_neg]; ring
  · rw [deriv_trigHermiteBasis₃_formula, show 2 * t₁ - 2 * t₂ = 2 * (t₁ - t₂) by ring,
      show -2 * t₁ + t₂ + t₂ = -(2 * (t₁ - t₂)) by ring,
      show t₁ - 3 * t₂ + 2 * t₂ = t₁ - t₂ by ring,
      show t₁ + t₂ - 2 * t₂ = t₁ - t₂ by ring,
      show 2 * t₁ - 3 * t₂ + t₂ = 2 * (t₁ - t₂) by ring, Real.cos_neg]; ring

/-- Endpoint value and derivative conditions for $f_4$:
$f_4(t_1) = 0$, $f_4(t_2) = 0$, $f_4'(t_1) = 0$, $f_4'(t_2) = 1$. -/
theorem trigHermiteBasis₄_conditions {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    trigHermiteBasis₄ t₁ t₂ t₁ = 0 ∧ trigHermiteBasis₄ t₁ t₂ t₂ = 0 ∧
      deriv (trigHermiteBasis₄ t₁ t₂) t₁ = 0 ∧ deriv (trigHermiteBasis₄ t₁ t₂) t₂ = 1 := by
  obtain ⟨v1, v2, d1, d2⟩ := trigHermiteBasis₃_conditions (swap_step_ne_two_pi_mul_int ht)
  rw [funext (trigHermiteBasis₄_eq_swap t₁ t₂)]; exact ⟨v2, v1, d2, d1⟩

/-- Biorthogonality of `(trigTwoHermiteScheme t₁ t₂).evalFunctional` and `trigHermiteBasisFun` when
$t_1 - t_2 \notin 2\pi\mathbb{Z}$. -/
theorem evalFunctional_trigHermiteBasisFun {t₁ t₂ : ℝ}
    (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) (i j : Fin 4) :
    (trigTwoHermiteScheme t₁ t₂).evalFunctional i
      ⟨trigHermiteBasisFun t₁ t₂ j, trigHermiteBasisFun_mem_trigTwoSpace t₁ t₂ j⟩ =
      if i = j then 1 else 0 := by
  obtain ⟨e0, e1, e2, e3⟩ := trigTwoHermiteScheme_evalFunctional_apply_four t₁ t₂
    ⟨trigHermiteBasisFun t₁ t₂ j, trigHermiteBasisFun_mem_trigTwoSpace t₁ t₂ j⟩
  obtain ⟨f1a, f1b, f1c, f1d⟩ := trigHermiteBasis₁_conditions ht
  obtain ⟨f2a, f2b, f2c, f2d⟩ := trigHermiteBasis₂_conditions ht
  obtain ⟨f3a, f3b, f3c, f3d⟩ := trigHermiteBasis₃_conditions ht
  obtain ⟨f4a, f4b, f4c, f4d⟩ := trigHermiteBasis₄_conditions ht
  fin_cases i <;> simp only [Fin.zero_eta, Fin.mk_one] at *
  · rw [e0]; fin_cases j <;> simp [f1a, f2a, f3a, f4a]
  · rw [e1]; fin_cases j <;> simp [f1b, f2b, f3b, f4b]
  · erw [e2]; fin_cases j <;> simp [f1c, f2c, f3c, f4c]
  · erw [e3]; fin_cases j <;> simp [f1d, f2d, f3d, f4d]

/-- Non-vanishing of `(dualEvalMatrix (trigTwoHermiteScheme t₁ t₂).evalFunctional trigTwoBasis).det`
when $t_1 - t_2 \notin 2\pi\mathbb{Z}$. -/
theorem det_dualEvalMatrix_trigTwoHermiteScheme_ne_zero {t₁ t₂ : ℝ}
    (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) :
    (dualEvalMatrix (trigTwoHermiteScheme t₁ t₂).evalFunctional trigTwoBasis).det ≠ 0 := by
  rw [dualEvalMatrix_trigTwoHermiteScheme]
  exact (det_trigHermiteMatrix_ne_zero_iff t₁ t₂).mpr ht

/-- The inverse-column dual basis `primalBasisOfDetNeZero` of `trigTwoHermiteScheme` coincides with
the explicit closed-form basis `trigHermiteBasisFun t₁ t₂`. -/
theorem coe_primalBasisOfDetNeZero_trigTwoHermiteScheme {t₁ t₂ : ℝ}
    (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k) (j : Fin 4) :
    (primalBasisOfDetNeZero trigTwoBasis
      (det_dualEvalMatrix_trigTwoHermiteScheme_ne_zero ht) j : ℝ → ℝ) =
      trigHermiteBasisFun t₁ t₂ j := by
  have hdet := det_dualEvalMatrix_trigTwoHermiteScheme_ne_zero ht
  obtain ⟨_, _, huniq⟩ := basis_of_det_dualEvalMatrix_ne_zero trigTwoBasis hdet
  exact congr_arg Subtype.val ((huniq fun i ↦ if i = j then 1 else 0).unique
    (fun i ↦ eval_primalBasisOfDetNeZero trigTwoBasis hdet i j)
    (fun i ↦ evalFunctional_trigHermiteBasisFun ht i j))

/-- Existence, uniqueness, and closed-form basis expansion for trigonometric Hermite interpolation
in $\mathbb{T}_2[t]$ whenever $t_1 - t_2 \notin 2\pi\mathbb{Z}$. -/
theorem existsUnique_trigTwoHermite {t₁ t₂ : ℝ} (ht : ∀ k : ℤ, t₁ - t₂ ≠ 2 * Real.pi * k)
    (α₁₀ α₁₁ α₂₀ α₂₁ : ℝ) :
    (∃! p : ℝ → ℝ, p ∈ trigTwoSpace ∧
      p t₁ = α₁₀ ∧ deriv p t₁ = α₁₁ ∧ p t₂ = α₂₀ ∧ deriv p t₂ = α₂₁) ∧
      ∀ p : ℝ → ℝ,
        (p ∈ trigTwoSpace ∧ p t₁ = α₁₀ ∧ deriv p t₁ = α₁₁ ∧ p t₂ = α₂₀ ∧ deriv p t₂ = α₂₁) ↔
          p = fun t ↦ α₁₀ * trigHermiteBasis₁ t₁ t₂ t + α₂₀ * trigHermiteBasis₂ t₁ t₂ t +
            α₁₁ * trigHermiteBasis₃ t₁ t₂ t + α₂₁ * trigHermiteBasis₄ t₁ t₂ t := by
  let α : Fin 4 → ℝ := ![α₁₀, α₂₀, α₁₁, α₂₁]
  have hdet := det_dualEvalMatrix_trigTwoHermiteScheme_ne_zero ht
  obtain ⟨hEU, hSum⟩ :=
    (trigTwoHermiteScheme t₁ t₂).existsUnique_of_det_dualEvalMatrix_ne_zero trigTwoBasis hdet α
  let pStar : ℝ → ℝ := fun t ↦ α₁₀ * trigHermiteBasis₁ t₁ t₂ t +
    α₂₀ * trigHermiteBasis₂ t₁ t₂ t + α₁₁ * trigHermiteBasis₃ t₁ t₂ t +
    α₂₁ * trigHermiteBasis₄ t₁ t₂ t
  have hcoe : ((∑ i : Fin 4, α i •
      primalBasisOfDetNeZero trigTwoBasis hdet i : trigTwoSpace) : ℝ → ℝ) = pStar := by
    ext t; rw [Submodule.coe_sum, Fin.sum_univ_four]
    simp only [Fin.isValue, SetLike.val_smul,
      coe_primalBasisOfDetNeZero_trigTwoHermiteScheme ht, α, pStar, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_two, Matrix.cons_val_three, trigHermiteBasisFun_zero,
      trigHermiteBasisFun_one, trigHermiteBasisFun_two, trigHermiteBasisFun_three]; rfl
  rw [hcoe] at hSum
  have hiff_interp : ∀ p : ℝ → ℝ, (trigTwoHermiteScheme t₁ t₂).IsInterpolant α p ↔
      (p ∈ trigTwoSpace ∧ p t₁ = α₁₀ ∧ deriv p t₁ = α₁₁ ∧ p t₂ = α₂₀ ∧ deriv p t₂ = α₂₁) := by
    intro p; rw [trigTwoHermiteScheme_isInterpolant_iff]
    simp only [α, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.cons_val_three]; tauto
  refine ⟨?_, fun p ↦ ⟨fun hp ↦ hEU.unique ((hiff_interp p).mpr hp) hSum, ?_⟩⟩
  · obtain ⟨q, hq, hquniq⟩ := hEU
    exact ⟨q, (hiff_interp q).mp hq, fun r hr ↦ hquniq r ((hiff_interp r).mpr hr)⟩
  · rintro rfl; exact (hiff_interp pStar).mp hSum

/-- Unit grid step $1$ is never an integer multiple of $2\pi$. -/
theorem one_ne_two_pi_mul_int (k : ℤ) : (1 : ℝ) ≠ 2 * Real.pi * k := by
  intro hk; rcases le_or_gt k 0 with hk0 | hk1
  · nlinarith [Real.pi_gt_three, show (k : ℝ) ≤ 0 from Int.cast_nonpos.mpr hk0]
  · nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ k by exact_mod_cast Int.add_one_le_iff.mpr hk1]

/-- Grid step $2$ is never an integer multiple of $2\pi$. -/
theorem two_ne_two_pi_mul_int (k : ℤ) : (2 : ℝ) ≠ 2 * Real.pi * k := by
  intro hk; rcases le_or_gt k 0 with hk0 | hk1
  · nlinarith [Real.pi_gt_three, show (k : ℝ) ≤ 0 from Int.cast_nonpos.mpr hk0]
  · nlinarith [Real.pi_gt_three, show (1 : ℝ) ≤ k by exact_mod_cast Int.add_one_le_iff.mpr hk1]

/-- Panelwise trigonometric Hermite interpolation on $\{1, 2, 3, 4, 5\}$ for
$h(t) = \sin(5t) + 5$. -/
theorem example_sinFiveAddFive_grid :
    let g : Fin 5 → ℝ := ![1, 2, 3, 4, 5]
    let h : ℝ → ℝ := fun t ↦ Real.sin (5 * t) + 5
    IsGrid g ∧ ∀ j : Fin 4,
      (∃! p : ℝ → ℝ, p ∈ trigTwoSpace ∧ p (g j.castSucc) = h (g j.castSucc) ∧
        deriv p (g j.castSucc) = deriv h (g j.castSucc) ∧ p (g j.succ) = h (g j.succ) ∧
        deriv p (g j.succ) = deriv h (g j.succ)) ∧
      (trigTwoHermiteScheme (g j.castSucc) (g j.succ)).IsInterpolant
        ![h (g j.castSucc), h (g j.succ), deriv h (g j.castSucc), deriv h (g j.succ)]
        (fun t ↦ h (g j.castSucc) * trigHermiteBasis₁ (g j.castSucc) (g j.succ) t +
          h (g j.succ) * trigHermiteBasis₂ (g j.castSucc) (g j.succ) t +
          deriv h (g j.castSucc) * trigHermiteBasis₃ (g j.castSucc) (g j.succ) t +
          deriv h (g j.succ) * trigHermiteBasis₄ (g j.castSucc) (g j.succ) t) := by
  refine ⟨isGrid_iff _ |>.mpr fun a b hab ↦
    by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num, fun j ↦ ?_⟩
  have hne : ∀ k : ℤ, (![1, 2, 3, 4, 5] : Fin 5 → ℝ) j.castSucc -
      (![1, 2, 3, 4, 5] : Fin 5 → ℝ) j.succ ≠ 2 * Real.pi * k := fun k hk ↦ by
    have hs : (![1, 2, 3, 4, 5] : Fin 5 → ℝ) j.castSucc -
        (![1, 2, 3, 4, 5] : Fin 5 → ℝ) j.succ = -1 := by fin_cases j <;> norm_num
    exact one_ne_two_pi_mul_int (-k) (by push_cast; linarith)
  obtain ⟨hEU, hForm⟩ := existsUnique_trigTwoHermite hne _ _ _ _
  obtain ⟨hp, e1, d1, e2, d2⟩ := (hForm _).mpr rfl
  exact ⟨hEU, (trigTwoHermiteScheme_isInterpolant_iff _ _ _ _).mpr ⟨hp, e1, e2, d1, d2⟩⟩

/-- Panelwise trigonometric Hermite interpolation on $\{0, 2, 4, 6\}$ for
$h(t) = (t + 2)(t - 3)(t - 7)$. -/
theorem example_cubicPoly_grid :
    let g : Fin 4 → ℝ := ![0, 2, 4, 6]
    let h : ℝ → ℝ := fun t ↦ (t + 2) * (t - 3) * (t - 7)
    IsGrid g ∧ ∀ j : Fin 3,
      (∃! p : ℝ → ℝ, p ∈ trigTwoSpace ∧ p (g j.castSucc) = h (g j.castSucc) ∧
        deriv p (g j.castSucc) = deriv h (g j.castSucc) ∧ p (g j.succ) = h (g j.succ) ∧
        deriv p (g j.succ) = deriv h (g j.succ)) ∧
      (trigTwoHermiteScheme (g j.castSucc) (g j.succ)).IsInterpolant
        ![h (g j.castSucc), h (g j.succ), deriv h (g j.castSucc), deriv h (g j.succ)]
        (fun t ↦ h (g j.castSucc) * trigHermiteBasis₁ (g j.castSucc) (g j.succ) t +
          h (g j.succ) * trigHermiteBasis₂ (g j.castSucc) (g j.succ) t +
          deriv h (g j.castSucc) * trigHermiteBasis₃ (g j.castSucc) (g j.succ) t +
          deriv h (g j.succ) * trigHermiteBasis₄ (g j.castSucc) (g j.succ) t) := by
  refine ⟨isGrid_iff _ |>.mpr fun a b hab ↦
    by fin_cases a <;> fin_cases b <;> simp_all <;> norm_num, fun j ↦ ?_⟩
  have hne : ∀ k : ℤ, (![0, 2, 4, 6] : Fin 4 → ℝ) j.castSucc -
      (![0, 2, 4, 6] : Fin 4 → ℝ) j.succ ≠ 2 * Real.pi * k := fun k hk ↦ by
    have hs : (![0, 2, 4, 6] : Fin 4 → ℝ) j.castSucc -
        (![0, 2, 4, 6] : Fin 4 → ℝ) j.succ = -2 := by fin_cases j <;> norm_num
    exact two_ne_two_pi_mul_int (-k) (by push_cast; linarith)
  obtain ⟨hEU, hForm⟩ := existsUnique_trigTwoHermite hne _ _ _ _
  obtain ⟨hp, e1, d1, e2, d2⟩ := (hForm _).mpr rfl
  exact ⟨hEU, (trigTwoHermiteScheme_isInterpolant_iff _ _ _ _).mpr ⟨hp, e1, e2, d1, d2⟩⟩

end TrigHermite

section TrigLagrange

/-- Full-angle sine product $z_i^*(x) = \prod_{j \neq i} \sin(x - t_j)$ printed in the source
paper's odd-node trigonometric Lagrange construction. -/
noncomputable def trigLagrangeStarPaper {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, Real.sin (x - t j)

theorem trigLagrangeStarPaper_def {n : ℕ} (t : Fin (2 * n + 1) → ℝ) (i : Fin (2 * n + 1)) :
    trigLagrangeStarPaper t i = fun x ↦ ∏ j ∈ Finset.univ.erase i, Real.sin (x - t j) := rfl

@[simp, grind =]
theorem trigLagrangeStarPaper_apply {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) :
    trigLagrangeStarPaper t i x = ∏ j ∈ Finset.univ.erase i, Real.sin (x - t j) := rfl

/-- Normalized full-angle ratio $z_i(x) = z_i^*(x) / z_i^*(t_i)$ printed in the source paper. -/
noncomputable def trigLagrangeBasisPaper {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) : ℝ :=
  trigLagrangeStarPaper t i x / trigLagrangeStarPaper t i (t i)

theorem trigLagrangeBasisPaper_def {n : ℕ} (t : Fin (2 * n + 1) → ℝ) (i : Fin (2 * n + 1)) :
    trigLagrangeBasisPaper t i =
      fun x ↦ trigLagrangeStarPaper t i x / trigLagrangeStarPaper t i (t i) := rfl

@[simp, grind =]
theorem trigLagrangeBasisPaper_apply {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) :
    trigLagrangeBasisPaper t i x =
      trigLagrangeStarPaper t i x / trigLagrangeStarPaper t i (t i) := rfl

/-- Five-node grid $(0, \pi/6, \pi/3, 2\pi/3, 5\pi/6)$ in $[0, 2\pi]$ for $n = 2$ witnessing that
`trigLagrangeStarPaper` and `trigLagrangeBasisPaper` escape `trigSpace 2`. -/
noncomputable def errataTrigGrid : Fin 5 → ℝ :=
  ![0, Real.pi / 6, Real.pi / 3, 2 * Real.pi / 3, 5 * Real.pi / 6]

theorem errataTrigGrid_def :
    errataTrigGrid = ![0, Real.pi / 6, Real.pi / 3, 2 * Real.pi / 3, 5 * Real.pi / 6] := rfl

/-- `errataTrigGrid` is strictly increasing. -/
theorem isGrid_errataTrigGrid : IsGrid errataTrigGrid := by
  rw [isGrid_iff]
  have hpi : 0 < Real.pi := Real.pi_pos
  intro a b hab; fin_cases a <;> fin_cases b <;> simp_all [errataTrigGrid] <;> linarith

/-- Every node of `errataTrigGrid` lies in $[0, 2\pi)$. -/
theorem errataTrigGrid_mem_Ico (i : Fin 5) : errataTrigGrid i ∈ Set.Ico 0 (2 * Real.pi) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [Set.mem_Ico]
  fin_cases i
  · change 0 ≤ (0 : ℝ) ∧ (0 : ℝ) < 2 * Real.pi; constructor <;> linarith
  · change 0 ≤ Real.pi / 6 ∧ Real.pi / 6 < 2 * Real.pi; constructor <;> linarith
  · change 0 ≤ Real.pi / 3 ∧ Real.pi / 3 < 2 * Real.pi; constructor <;> linarith
  · change 0 ≤ 2 * Real.pi / 3 ∧ 2 * Real.pi / 3 < 2 * Real.pi; constructor <;> linarith
  · change 0 ≤ 5 * Real.pi / 6 ∧ 5 * Real.pi / 6 < 2 * Real.pi; constructor <;> linarith

/-- Every node of `errataTrigGrid` lies in $[0, 2\pi]$. -/
theorem errataTrigGrid_mem_Icc (i : Fin 5) : errataTrigGrid i ∈ Set.Icc 0 (2 * Real.pi) :=
  Set.Ico_subset_Icc_self (errataTrigGrid_mem_Ico i)

private noncomputable def altSum8 : (ℝ → ℝ) →ₗ[ℝ] ℝ where
  toFun f := ∑ m : Fin 8, (-1 : ℝ) ^ m.val * f ((m.val : ℝ) * Real.pi / 4)
  map_add' _ _ := by simp [mul_add, Finset.sum_add_distrib]
  map_smul' c f := by
    simp only [Pi.smul_apply, smul_eq_mul, RingHom.id_apply, Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring

private lemma trigGen_two_cases (j : Fin 5) :
    trigGen 2 j = (fun _ ↦ 1) ∨ trigGen 2 j = (fun t ↦ Real.sin t) ∨
      trigGen 2 j = (fun t ↦ Real.cos t) ∨ trigGen 2 j = (fun t ↦ Real.sin (2 * t)) ∨
      trigGen 2 j = (fun t ↦ Real.cos (2 * t)) := by
  fin_cases j
  · exact Or.inl (trigGen_zero 2)
  · exact Or.inr (Or.inl (by simpa using trigGen_sin (n := 2) ⟨0, by decide⟩))
  · exact Or.inr (Or.inr (Or.inl (by simpa using trigGen_cos (n := 2) ⟨0, by decide⟩)))
  · exact Or.inr (Or.inr (Or.inr (Or.inl (by
      have h := trigGen_sin (n := 2) ⟨1, by decide⟩; norm_num at h; exact h))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (by
      have h := trigGen_cos (n := 2) ⟨1, by decide⟩; norm_num at h; exact h))))

private lemma altSum8_eq_zero_of_mem_trigSpace_two {f : ℝ → ℝ} (hf : f ∈ trigSpace 2) :
    altSum8 f = 0 := by
  rw [trigSpace_def] at hf
  refine Submodule.span_induction ?_ (map_zero altSum8)
    (fun _ _ _ _ hx hy ↦ by rw [map_add, hx, hy, add_zero])
    (fun c _ _ hx ↦ by rw [map_smul, hx, smul_eq_mul, mul_zero]) hf
  rintro _ ⟨j, rfl⟩
  have a1 : (4 : ℝ) * Real.pi / 4 = 0 + Real.pi ∧ (5 : ℝ) * Real.pi / 4 = Real.pi / 4 + Real.pi ∧
      (6 : ℝ) * Real.pi / 4 = 2 * Real.pi / 4 + Real.pi ∧
      (7 : ℝ) * Real.pi / 4 = 3 * Real.pi / 4 + Real.pi := by refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  have a2 : 2 * ((2 : ℝ) * Real.pi / 4) = 0 + Real.pi ∧
      2 * ((3 : ℝ) * Real.pi / 4) = 2 * (Real.pi / 4) + Real.pi ∧
      2 * ((6 : ℝ) * Real.pi / 4) = 2 * ((4 : ℝ) * Real.pi / 4) + Real.pi ∧
      2 * ((7 : ℝ) * Real.pi / 4) = 2 * ((5 : ℝ) * Real.pi / 4) + Real.pi := by
    refine ⟨?_, ?_, ?_, ?_⟩ <;> ring
  rcases trigGen_two_cases j with h | h | h | h | h <;> rw [h] <;>
    simp only [altSum8, LinearMap.coe_mk, AddHom.coe_mk, Fin.sum_univ_eight, Fin.val_zero,
      Fin.val_one, Fin.val_two]
  · norm_num
  · norm_num [a1.1, a1.2.1, a1.2.2.1, a1.2.2.2, Real.sin_add_pi]; ring
  · norm_num [a1.1, a1.2.1, a1.2.2.1, a1.2.2.2, Real.cos_add_pi]; ring
  · norm_num [a2.1, a2.2.1, a2.2.2.1, a2.2.2.2, Real.sin_add_pi]
  · norm_num [a2.1, a2.2.1, a2.2.2.1, a2.2.2.2, Real.cos_add_pi]

private lemma trigLagrangeStarPaper_errataTrigGrid_eq (x : ℝ) :
    trigLagrangeStarPaper (n := 2) errataTrigGrid 0 x =
      (Real.cos x ^ 2 - 3 / 4) * (Real.cos x ^ 2 - 1 / 4) := by
  have herase : (Finset.univ.erase (0 : Fin 5)) = {1, 2, 3, 4} := by decide
  rw [trigLagrangeStarPaper_apply, herase]
  simp only [Finset.mem_insert, Finset.mem_singleton, Fin.reduceEq, or_self, not_false_eq_true,
    Finset.prod_insert, Finset.prod_singleton, errataTrigGrid, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.cons_val_three]
  change Real.sin (x - Real.pi / 6) * (Real.sin (x - Real.pi / 3) *
    (Real.sin (x - 2 * Real.pi / 3) * Real.sin (x - 5 * Real.pi / 6))) = _
  have h56 : 5 * Real.pi / 6 = Real.pi - Real.pi / 6 := by ring
  have h23 : 2 * Real.pi / 3 = Real.pi - Real.pi / 3 := by ring
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have p14 : Real.sin (x - Real.pi / 6) * Real.sin (x - 5 * Real.pi / 6) =
      Real.cos x ^ 2 - 3 / 4 := by
    rw [Real.sin_sub, Real.sin_sub, h56, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_six,
      Real.cos_pi_div_six]
    linear_combination -(3 / 4) * Real.sin_sq_add_cos_sq x - (1 / 4) * Real.sin x ^ 2 * hsq3
  have p23 : Real.sin (x - Real.pi / 3) * Real.sin (x - 2 * Real.pi / 3) =
      Real.cos x ^ 2 - 1 / 4 := by
    rw [Real.sin_sub, Real.sin_sub, h23, Real.sin_pi_sub, Real.cos_pi_sub, Real.sin_pi_div_three,
      Real.cos_pi_div_three]
    linear_combination -(1 / 4) * Real.sin_sq_add_cos_sq x + (1 / 4) * Real.cos x ^ 2 * hsq3
  rw [← p14, ← p23]; ring

/-- At $t_0 = 0$, `trigLagrangeStarPaper` on `errataTrigGrid` takes the nonzero value $3 / 16$. -/
theorem trigLagrangeStarPaper_errataTrigGrid_zero_eval_zero :
    trigLagrangeStarPaper (n := 2) errataTrigGrid 0 0 = 3 / 16 := by
  rw [trigLagrangeStarPaper_errataTrigGrid_eq, Real.cos_zero]; norm_num

private lemma altSum8_trigLagrangeStarPaper_errataTrigGrid :
    altSum8 (trigLagrangeStarPaper (n := 2) errataTrigGrid 0) = 1 := by
  simp only [altSum8, LinearMap.coe_mk, AddHom.coe_mk, trigLagrangeStarPaper_errataTrigGrid_eq,
    Fin.sum_univ_eight, Fin.val_zero, Fin.val_one, Fin.val_two]
  have c4 : Real.cos (Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [Real.cos_pi_div_four]; ring_nf; rw [Real.sq_sqrt (by norm_num)]; norm_num
  have c34 : Real.cos (3 * Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, neg_sq, c4]
  have c54 : Real.cos (5 * Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show 5 * Real.pi / 4 = Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, neg_sq, c4]
  have c74 : Real.cos (7 * Real.pi / 4) ^ 2 = 1 / 2 := by
    rw [show 7 * Real.pi / 4 = 3 * Real.pi / 4 + Real.pi by ring, Real.cos_add_pi, neg_sq, c34]
  have c64 : Real.cos (6 * Real.pi / 4) = 0 := by
    rw [show 6 * Real.pi / 4 = Real.pi / 2 + Real.pi by ring, Real.cos_add_pi,
      Real.cos_pi_div_two, neg_zero]
  norm_num [show (2 : ℝ) * Real.pi / 4 = Real.pi / 2 by ring,
    show (4 : ℝ) * Real.pi / 4 = Real.pi by ring, c4, c34, c54, c74, c64]
  ring_nf
  rw [show Real.sqrt 2 ^ 4 = (Real.sqrt 2 ^ 2) ^ 2 by ring, Real.sq_sqrt (by norm_num)]
  norm_num

/-- `trigLagrangeStarPaper` on `errataTrigGrid` at index `0` does not belong to `trigSpace 2`. -/
theorem trigLagrangeStarPaper_notMem_trigSpace :
    trigLagrangeStarPaper (n := 2) errataTrigGrid 0 ∉ trigSpace 2 := fun hmem ↦
  one_ne_zero (altSum8_trigLagrangeStarPaper_errataTrigGrid.symm.trans
    (altSum8_eq_zero_of_mem_trigSpace_two hmem))

/-- `trigLagrangeBasisPaper` on `errataTrigGrid` at index `0` does not belong to `trigSpace 2`. -/
theorem trigLagrangeBasisPaper_notMem_trigSpace :
    trigLagrangeBasisPaper (n := 2) errataTrigGrid 0 ∉ trigSpace 2 := by
  intro hmem
  have heq : trigLagrangeStarPaper (n := 2) errataTrigGrid 0 =
      (3 / 16 : ℝ) • trigLagrangeBasisPaper (n := 2) errataTrigGrid 0 := by
    ext x; have h0 : errataTrigGrid 0 = 0 := rfl
    rw [Pi.smul_apply, smul_eq_mul, trigLagrangeBasisPaper_apply, h0,
      trigLagrangeStarPaper_errataTrigGrid_zero_eval_zero]; ring
  exact trigLagrangeStarPaper_notMem_trigSpace (heq ▸ Submodule.smul_mem _ _ hmem)

/-- Complete counterexample package for the printed full-angle trigonometric Lagrange product at
$n = 2 > 1$: `errataTrigGrid` is a strict grid in $[0, 2\pi]$ with nonzero denominator $3/16$ at
$t_0 = 0$, yet neither $z_0^*$ nor $z_0$ lies in $\mathbb{T}_2$. -/
theorem errata_trigLagrangePaper_counterexample :
    1 < (2 : ℕ) ∧ IsGrid errataTrigGrid ∧
      (∀ i : Fin 5, errataTrigGrid i ∈ Set.Icc 0 (2 * Real.pi)) ∧
      trigLagrangeStarPaper (n := 2) errataTrigGrid 0 (errataTrigGrid 0) = 3 / 16 ∧
      trigLagrangeStarPaper (n := 2) errataTrigGrid 0 ∉ trigSpace 2 ∧
      trigLagrangeBasisPaper (n := 2) errataTrigGrid 0 ∉ trigSpace 2 :=
  ⟨by decide, isGrid_errataTrigGrid, errataTrigGrid_mem_Icc,
    trigLagrangeStarPaper_errataTrigGrid_zero_eval_zero,
    trigLagrangeStarPaper_notMem_trigSpace, trigLagrangeBasisPaper_notMem_trigSpace⟩

/-- Half-angle sine product $z_i^*(x) = \prod_{j \neq i} \sin((x - t_j)/2)$ for odd-node
trigonometric Lagrange interpolation in $\mathbb{T}_n$. -/
noncomputable def trigLagrangeStar {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, Real.sin ((x - t j) / 2)

theorem trigLagrangeStar_def {n : ℕ} (t : Fin (2 * n + 1) → ℝ) (i : Fin (2 * n + 1)) :
    trigLagrangeStar t i = fun x ↦ ∏ j ∈ Finset.univ.erase i, Real.sin ((x - t j) / 2) := rfl

@[simp, grind =]
theorem trigLagrangeStar_apply {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) :
    trigLagrangeStar t i x = ∏ j ∈ Finset.univ.erase i, Real.sin ((x - t j) / 2) := rfl

/-- Normalized half-angle trigonometric Lagrange basis function $z_i(x) = z_i^*(x) / z_i^*(t_i)$ in
$\mathbb{T}_n$. -/
noncomputable def trigLagrangeBasis {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) : ℝ :=
  trigLagrangeStar t i x / trigLagrangeStar t i (t i)

theorem trigLagrangeBasis_def {n : ℕ} (t : Fin (2 * n + 1) → ℝ) (i : Fin (2 * n + 1)) :
    trigLagrangeBasis t i = fun x ↦ trigLagrangeStar t i x / trigLagrangeStar t i (t i) := rfl

@[simp, grind =]
theorem trigLagrangeBasis_apply {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (x : ℝ) :
    trigLagrangeBasis t i x = trigLagrangeStar t i x / trigLagrangeStar t i (t i) := rfl

private lemma const_one_mem_trigSpace (n : ℕ) : (fun _ : ℝ ↦ (1 : ℝ)) ∈ trigSpace n := by
  rw [trigSpace_def]; exact Submodule.subset_span ⟨0, trigGen_zero n⟩

private lemma sin_nat_mul_mem_trigSpace {n k : ℕ} (hk : k ≤ n) :
    (fun x : ℝ ↦ Real.sin ((k : ℝ) * x)) ∈ trigSpace n := by
  rcases k with _ | m
  · convert Submodule.zero_mem (trigSpace n) using 1; ext x; simp
  · rw [trigSpace_def]; refine Submodule.subset_span ⟨⟨2 * m + 1, by omega⟩, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using trigGen_sin (n := n) ⟨m, by omega⟩

private lemma cos_nat_mul_mem_trigSpace {n k : ℕ} (hk : k ≤ n) :
    (fun x : ℝ ↦ Real.cos ((k : ℝ) * x)) ∈ trigSpace n := by
  rcases k with _ | m
  · convert const_one_mem_trigSpace n using 1; ext x; simp
  · rw [trigSpace_def]; refine Submodule.subset_span ⟨⟨2 * m + 2, by omega⟩, ?_⟩
    simpa [Nat.cast_add, Nat.cast_one] using trigGen_cos (n := n) ⟨m, by omega⟩

private lemma sin_int_mul_mem_trigSpace {n : ℕ} {z : ℤ} (hz : z.natAbs ≤ n) :
    (fun x : ℝ ↦ Real.sin ((z : ℝ) * x)) ∈ trigSpace n := by
  rcases Int.natAbs_eq z with h | h
  · have hz' : (z : ℝ) = (z.natAbs : ℝ) := congr_arg (Int.cast : ℤ → ℝ) h
    simp_rw [hz']
    exact sin_nat_mul_mem_trigSpace hz
  · have hz' : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congr_arg (Int.cast : ℤ → ℝ) h
    convert Submodule.neg_mem _ (sin_nat_mul_mem_trigSpace hz) using 1; ext x
    rw [hz', neg_mul, Real.sin_neg, Pi.neg_apply]

private lemma cos_int_mul_mem_trigSpace {n : ℕ} {z : ℤ} (hz : z.natAbs ≤ n) :
    (fun x : ℝ ↦ Real.cos ((z : ℝ) * x)) ∈ trigSpace n := by
  rcases Int.natAbs_eq z with h | h
  · have hz' : (z : ℝ) = (z.natAbs : ℝ) := congr_arg (Int.cast : ℤ → ℝ) h
    simp_rw [hz']
    exact cos_nat_mul_mem_trigSpace hz
  · have hz' : (z : ℝ) = -(z.natAbs : ℝ) := by simpa using congr_arg (Int.cast : ℤ → ℝ) h
    convert cos_nat_mul_mem_trigSpace hz using 1; ext x
    rw [hz', neg_mul, Real.cos_neg]

private lemma trigGen_sin_or_cos (n : ℕ) (j : Fin (2 * n + 1)) :
    (∃ p ≤ n, trigGen n j = fun x ↦ Real.sin ((p : ℝ) * x)) ∨
      (∃ p ≤ n, trigGen n j = fun x ↦ Real.cos ((p : ℝ) * x)) := by
  by_cases hj : j.val = 0
  · obtain rfl : j = 0 := Fin.ext hj
    exact Or.inr ⟨0, Nat.zero_le n, by rw [trigGen_zero]; ext x; simp⟩
  · let k : Fin n := ⟨(j.val - 1) / 2, by omega⟩
    by_cases hmod : (j.val - 1) % 2 = 0
    · rw [show j = ⟨2 * k.val + 1, by omega⟩ by ext; dsimp [k]; omega]
      exact Or.inl ⟨k.val + 1, by omega, by simp [Nat.cast_add]⟩
    · rw [show j = ⟨2 * k.val + 2, by omega⟩ by ext; dsimp [k]; omega]
      exact Or.inr ⟨k.val + 1, by omega, by simp [Nat.cast_add]⟩

/-- Product closure of the trigonometric polynomial hierarchy: if $f \in \mathbb{T}_a$ and
$g \in \mathbb{T}_b$, then $x \mapsto f(x)g(x)$ belongs to $\mathbb{T}_{a+b}$. -/
theorem mul_mem_trigSpace {a b : ℕ} {f g : ℝ → ℝ} (hf : f ∈ trigSpace a) (hg : g ∈ trigSpace b) :
    (fun x ↦ f x * g x) ∈ trigSpace (a + b) := by
  change f * g ∈ trigSpace (a + b); rw [trigSpace_def] at hf
  refine Submodule.span_induction ?_ (by rw [zero_mul]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ by rw [add_mul]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [smul_mul_assoc]; exact Submodule.smul_mem _ c hu) hf
  rintro _ ⟨i, rfl⟩; rw [trigSpace_def] at hg
  refine Submodule.span_induction ?_ (by rw [mul_zero]; exact Submodule.zero_mem _)
    (fun _ _ _ _ hu hv ↦ by rw [mul_add]; exact Submodule.add_mem _ hu hv)
    (fun c _ _ hu ↦ by rw [mul_smul_comm]; exact Submodule.smul_mem _ c hu) hg
  rintro _ ⟨j, rfl⟩
  rcases trigGen_sin_or_cos a i with ⟨p, hp, hi⟩ | ⟨p, hp, hi⟩ <;>
    rcases trigGen_sin_or_cos b j with ⟨q, hq, hj⟩ | ⟨q, hq, hj⟩ <;> rw [hi, hj]
  · convert Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.sub_mem _
      (cos_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) - q) (by omega))
      (cos_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) + q) (by omega))) using 1
    ext x; push_cast; simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      show ((p : ℝ) - q) * x = p * x - q * x by ring,
      show ((p : ℝ) + q) * x = p * x + q * x by ring, Real.cos_sub, Real.cos_add]; ring
  · convert Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _
      (sin_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) + q) (by omega))
      (sin_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) - q) (by omega))) using 1
    ext x; push_cast; simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      show ((p : ℝ) + q) * x = p * x + q * x by ring,
      show ((p : ℝ) - q) * x = p * x - q * x by ring, Real.sin_add, Real.sin_sub]; ring
  · convert Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.sub_mem _
      (sin_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) + q) (by omega))
      (sin_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) - q) (by omega))) using 1
    ext x; push_cast; simp only [Pi.mul_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul,
      show ((p : ℝ) + q) * x = p * x + q * x by ring,
      show ((p : ℝ) - q) * x = p * x - q * x by ring, Real.sin_add, Real.sin_sub]; ring
  · convert Submodule.smul_mem _ (1 / 2 : ℝ) (Submodule.add_mem _
      (cos_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) + q) (by omega))
      (cos_int_mul_mem_trigSpace (n := a + b) (z := (p : ℤ) - q) (by omega))) using 1
    ext x; push_cast; simp only [Pi.mul_apply, Pi.smul_apply, Pi.add_apply, smul_eq_mul,
      show ((p : ℝ) + q) * x = p * x + q * x by ring,
      show ((p : ℝ) - q) * x = p * x - q * x by ring, Real.cos_add, Real.cos_sub]; ring

/-- Every pair product of half-angle sines $\sin((x - u)/2)\sin((x - v)/2)$ belongs to
$\mathbb{T}_1$. -/
theorem halfAnglePair_mem_trigSpace_one (u v : ℝ) :
    (fun x ↦ Real.sin ((x - u) / 2) * Real.sin ((x - v) / 2)) ∈ trigSpace 1 := by
  convert Submodule.sub_mem _ (Submodule.sub_mem _
    (Submodule.smul_mem _ (1 / 2 * Real.cos ((v - u) / 2)) (const_one_mem_trigSpace 1))
    (Submodule.smul_mem _ (1 / 2 * Real.cos ((u + v) / 2)) (cos_nat_mul_mem_trigSpace (le_refl 1))))
    (Submodule.smul_mem _ (1 / 2 * Real.sin ((u + v) / 2))
      (sin_nat_mul_mem_trigSpace (le_refl 1))) using 1
  ext x; simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul, Nat.cast_one, one_mul]
  have h1 := Real.cos_sub ((x - u) / 2) ((x - v) / 2)
  have h2 := Real.cos_add ((x - u) / 2) ((x - v) / 2)
  rw [show (x - u) / 2 - (x - v) / 2 = (v - u) / 2 by ring] at h1
  rw [show (x - u) / 2 + (x - v) / 2 = x - (u + v) / 2 by ring, Real.cos_sub] at h2
  linarith

private lemma prod_halfAngle_mem_trigSpace {ι : Type*} (n : ℕ) (s : Finset ι)
    (hs : s.card = 2 * n) (u : ι → ℝ) :
    (fun x ↦ ∏ j ∈ s, Real.sin ((x - u j) / 2)) ∈ trigSpace n := by
  classical
  induction n generalizing s with
  | zero => rw [Finset.card_eq_zero.mp hs]; simpa using const_one_mem_trigSpace 0
  | succ k ih =>
    obtain ⟨a, ha⟩ := Finset.card_pos.mp (show 0 < s.card by omega)
    have hcard1 : (s.erase a).card = 2 * k + 1 := by rw [Finset.card_erase_of_mem ha]; omega
    obtain ⟨b, hb⟩ := Finset.card_pos.mp (show 0 < (s.erase a).card by omega)
    have hs' : ((s.erase a).erase b).card = 2 * k := by
      rw [Finset.card_erase_of_mem hb, hcard1]; omega
    have hprod : (fun x ↦ ∏ j ∈ s, Real.sin ((x - u j) / 2)) =
        fun x ↦ (Real.sin ((x - u a) / 2) * Real.sin ((x - u b) / 2)) *
          ∏ j ∈ (s.erase a).erase b, Real.sin ((x - u j) / 2) := by
      ext x; rw [← Finset.mul_prod_erase s _ ha, ← Finset.mul_prod_erase (s.erase a) _ hb,
        mul_assoc]
    rw [hprod, show k + 1 = 1 + k by omega]
    exact mul_mem_trigSpace (halfAnglePair_mem_trigSpace_one (u a) (u b)) (ih _ hs')

/-- For every $n \in \mathbb{N}$ and node tuple $t$, each half-angle product
`trigLagrangeStar t i` belongs to `trigSpace n`. -/
theorem trigLagrangeStar_mem_trigSpace {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) : trigLagrangeStar t i ∈ trigSpace n := by
  refine prod_halfAngle_mem_trigSpace n (Finset.univ.erase i) ?_ t
  rw [Finset.card_erase_of_mem (Finset.mem_univ i), Finset.card_univ, Fintype.card_fin]; omega

/-- For every $n \in \mathbb{N}$ and node tuple $t$, each normalized half-angle basis function
`trigLagrangeBasis t i` belongs to `trigSpace n`. -/
theorem trigLagrangeBasis_mem_trigSpace {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) : trigLagrangeBasis t i ∈ trigSpace n := by
  convert Submodule.smul_mem _ (trigLagrangeStar t i (t i))⁻¹
    (trigLagrangeStar_mem_trigSpace t i) using 1
  ext x; simp [trigLagrangeBasis_apply, div_eq_inv_mul]

/-- Pairwise distinctness of nodes modulo $2\pi$: for all $i \neq j$ and $k \in \mathbb{Z}$,
$t_i - t_j \neq 2\pi k$. -/
def PairwiseModTwoPiDistinct {m : ℕ} (t : Fin m → ℝ) : Prop :=
  ∀ i j : Fin m, i ≠ j → ∀ k : ℤ, t i - t j ≠ 2 * Real.pi * k

theorem pairwiseModTwoPiDistinct_def {m : ℕ} (t : Fin m → ℝ) :
    PairwiseModTwoPiDistinct t =
      (∀ i j : Fin m, i ≠ j → ∀ k : ℤ, t i - t j ≠ 2 * Real.pi * k) := rfl

@[simp, grind =]
theorem pairwiseModTwoPiDistinct_iff {m : ℕ} (t : Fin m → ℝ) :
    PairwiseModTwoPiDistinct t ↔
      ∀ i j : Fin m, i ≠ j → ∀ k : ℤ, t i - t j ≠ 2 * Real.pi * k := Iff.rfl

/-- Any strictly increasing grid $t$ contained in $[0, 2\pi)$ has nodes pairwise distinct modulo
$2\pi$. -/
theorem IsGrid.pairwiseModTwoPiDistinct_of_mem_Ico {m : ℕ} {t : Fin m → ℝ} (ht : IsGrid t)
    (hIco : ∀ i : Fin m, t i ∈ Set.Ico 0 (2 * Real.pi)) : PairwiseModTwoPiDistinct t := by
  intro i j hij k hk
  have hpi : 0 < Real.pi := Real.pi_pos
  rcases lt_trichotomy k 0 with hklt | rfl | hkgt
  · nlinarith [(hIco i).1, (hIco j).2,
      show (k : ℝ) ≤ -1 by exact_mod_cast Int.le_sub_one_of_lt hklt]
  · have hij_eq : t i = t j := by simp at hk; linarith
    exact hij (ht.injective hij_eq)
  · nlinarith [(hIco i).2, (hIco j).1,
      show (1 : ℝ) ≤ k by exact_mod_cast Int.add_one_le_iff.mpr hkgt]

/-- Non-vanishing of `trigLagrangeStar t i (t i)` for nodes pairwise distinct modulo $2\pi$. -/
theorem trigLagrangeStar_self_ne_zero {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (i : Fin (2 * n + 1)) :
    trigLagrangeStar t i (t i) ≠ 0 := by
  rw [trigLagrangeStar_apply]
  refine Finset.prod_ne_zero_iff.mpr fun j hj ↦ Real.sin_ne_zero_iff.mpr fun k hk ↦ ?_
  exact ht i j (Finset.mem_erase.mp hj).1.symm k (by linarith)

/-- Kronecker-delta node evaluation: $z_i(t_j) = \delta_{i,j}$ when $t$ is pairwise distinct modulo
$2\pi$. -/
theorem trigLagrangeBasis_eval_node {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (i j : Fin (2 * n + 1)) :
    trigLagrangeBasis t i (t j) = if i = j then 1 else 0 := by
  by_cases hij : i = j
  · subst hij; simp only [↓reduceIte, trigLagrangeBasis_apply]
    exact div_self (trigLagrangeStar_self_ne_zero ht i)
  · simp only [hij, ↓reduceIte, trigLagrangeBasis_apply, trigLagrangeStar_apply]
    rw [Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨Ne.symm hij, Finset.mem_univ j⟩) (by simp),
      zero_div]

/-- Linear independence of `trigLagrangeBasis t` in $\mathbb{R} \to \mathbb{R}$. -/
theorem linearIndependent_trigLagrangeBasis {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) : LinearIndependent ℝ (trigLagrangeBasis t) := by
  rw [Fintype.linearIndependent_iff]; intro c hc j
  have hj := congr_fun hc (t j)
  simp only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply,
    trigLagrangeBasis_eval_node ht, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
    Finset.mem_univ, ↓reduceIte] at hj
  exact hj

/-- Linear independence of `trigLagrangeBasis t` viewed inside `trigSpace n`. -/
theorem linearIndependent_trigLagrangeBasis_subtype {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) :
    LinearIndependent ℝ (fun i : Fin (2 * n + 1) ↦
      (⟨trigLagrangeBasis t i, trigLagrangeBasis_mem_trigSpace t i⟩ : trigSpace n)) :=
  (LinearMap.linearIndependent_iff_of_injOn (trigSpace n).subtype
    (Subtype.val_injective.injOn)).mp (linearIndependent_trigLagrangeBasis ht)

private noncomputable def canonicalTrigNodes (n : ℕ) : Fin (2 * n + 1) → ℝ :=
  fun j ↦ (j.val : ℝ) / (2 * n + 1 : ℝ)

private lemma pairwiseModTwoPiDistinct_canonicalTrigNodes (n : ℕ) :
    PairwiseModTwoPiDistinct (canonicalTrigNodes n) := by
  have hpos : (0 : ℝ) < (2 * n + 1 : ℝ) := by positivity
  refine IsGrid.pairwiseModTwoPiDistinct_of_mem_Ico
    (isGrid_iff _ |>.mpr fun a b hab ↦ div_lt_div_of_pos_right (Nat.cast_lt.mpr hab) hpos)
    fun i ↦ ⟨div_nonneg (Nat.cast_nonneg _) hpos.le, ?_⟩
  have hlt1 : canonicalTrigNodes n i < 1 := (div_lt_one hpos).mpr (by exact_mod_cast i.isLt)
  linarith [Real.pi_gt_three]

/-- For all $n \in \mathbb{N}$, the trigonometric polynomial space $\mathbb{T}_n$ has real
dimension $2n + 1$. -/
@[simp]
theorem finrank_trigSpace (n : ℕ) : Module.finrank ℝ (trigSpace n) = 2 * n + 1 := by
  apply le_antisymm
  · classical
    rw [trigSpace_def]
    refine (finrank_span_le_card (R := ℝ) (Set.range (trigGen n))).trans ?_
    rw [Set.toFinset_range]
    exact Finset.card_image_le.trans (by simp)
  · simpa using (linearIndependent_trigLagrangeBasis_subtype
      (pairwiseModTwoPiDistinct_canonicalTrigNodes n)).fintype_card_le_finrank

/-- For all $n \in \mathbb{N}$, the generating family `trigGen n`
$(1, \sin t, \cos t, \dots, \sin nt, \cos nt)$ is linearly independent over $\mathbb{R}$. -/
theorem linearIndependent_trigGen (n : ℕ) : LinearIndependent ℝ (trigGen n) := by
  rw [linearIndependent_iff_card_eq_finrank_span, Fintype.card_fin]
  change 2 * n + 1 = Module.finrank ℝ (Submodule.span ℝ (Set.range (trigGen n)))
  rw [← trigSpace_def, finrank_trigSpace]

/-- Canonical Fourier-trigonometric basis $(1, \sin t, \cos t, \dots, \sin nt, \cos nt)$ of
`trigSpace n`. -/
noncomputable def trigBasis (n : ℕ) : Module.Basis (Fin (2 * n + 1)) ℝ (trigSpace n) :=
  Module.Basis.span (linearIndependent_trigGen n)

@[simp]
theorem coe_trigBasis (n : ℕ) (j : Fin (2 * n + 1)) :
    (trigBasis n j : ℝ → ℝ) = trigGen n j := by
  rw [trigBasis]; exact congr_arg Subtype.val (Module.Basis.span_apply _ j)

/-- Order-zero pointwise interpolation scheme $\{t_1, \dots, t_{2n+1} \mid \mathbb{T}_n\}$ for
odd-node trigonometric Lagrange interpolation. -/
noncomputable abbrev trigLagrangeScheme (n : ℕ) (t : Fin (2 * n + 1) → ℝ) :
    PointwiseInterpScheme where
  order := 0
  numConstraints := 2 * n + 1
  nodes := t
  cutoffs := Fin.elim0
  cutoffs_mono := by intro r; exact Fin.elim0 r
  cutoffs_le := by intro r; exact Fin.elim0 r
  space := trigSpace n
  smooth := by intro _ hf; exact contDiff_of_mem_trigSpace hf

/-- Functional $i$ of `trigLagrangeScheme n t` evaluates $f \in \mathbb{T}_n$ at $t_i$. -/
theorem trigLagrangeScheme_evalFunctional_apply (n : ℕ) (t : Fin (2 * n + 1) → ℝ)
    (i : Fin (2 * n + 1)) (f : trigSpace n) :
    (trigLagrangeScheme n t).evalFunctional i f = f.1 (t i) := by
  rw [PointwiseInterpScheme.evalFunctional_apply,
    PointwiseInterpScheme.derivOrder_of_order_zero (trigLagrangeScheme n t) rfl i,
    iteratedDeriv_zero]

/-- Basis of `trigSpace n` formed by the half-angle trigonometric Lagrange functions
`trigLagrangeBasis t` when $t$ is pairwise distinct modulo $2\pi$. -/
noncomputable def trigLagrangePrimalBasis {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) : Module.Basis (Fin (2 * n + 1)) ℝ (trigSpace n) :=
  basisOfLinearIndependentOfCardEqFinrank'
    (fun i : Fin (2 * n + 1) ↦ ⟨trigLagrangeBasis t i, trigLagrangeBasis_mem_trigSpace t i⟩)
    (linearIndependent_trigLagrangeBasis_subtype ht)
    (by rw [Fintype.card_fin, finrank_trigSpace])

@[simp]
theorem coe_trigLagrangePrimalBasis {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (i : Fin (2 * n + 1)) :
    (trigLagrangePrimalBasis ht i : ℝ → ℝ) = trigLagrangeBasis t i := by
  rw [trigLagrangePrimalBasis]
  exact congr_arg Subtype.val (congr_fun (coe_basisOfLinearIndependentOfCardEqFinrank' _ _ _) i)

/-- Dual basis of `trigSpace n` formed by the point-evaluation functionals $\delta^0_{t_i}$ dual to
`trigLagrangePrimalBasis ht`. -/
noncomputable def trigLagrangeDualBasis {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) :
    Module.Basis (Fin (2 * n + 1)) ℝ (Module.Dual ℝ (trigSpace n)) :=
  (trigLagrangePrimalBasis ht).dualBasis

@[simp]
theorem trigLagrangeDualBasis_apply {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (i : Fin (2 * n + 1)) :
    trigLagrangeDualBasis ht i = (trigLagrangeScheme n t).evalFunctional i := by
  refine (trigLagrangePrimalBasis ht).ext fun j ↦ ?_
  rw [trigLagrangeDualBasis, Module.Basis.dualBasis_apply_self,
    trigLagrangeScheme_evalFunctional_apply, coe_trigLagrangePrimalBasis,
    trigLagrangeBasis_eval_node ht]

/-- The $(2n+1) \times (2n+1)$ trigonometric evaluation matrix $\mathbf{A}_z$ whose $(r, c)$ entry
evaluates generator `trigGen n r` at node $t_c$. -/
noncomputable def trigLagrangeMatrix {n : ℕ} (t : Fin (2 * n + 1) → ℝ) :
    Matrix (Fin (2 * n + 1)) (Fin (2 * n + 1)) ℝ :=
  Matrix.of fun r c ↦ trigGen n r (t c)

theorem trigLagrangeMatrix_def {n : ℕ} (t : Fin (2 * n + 1) → ℝ) :
    trigLagrangeMatrix t = Matrix.of fun r c ↦ trigGen n r (t c) := rfl

@[simp, grind =]
theorem trigLagrangeMatrix_apply {n : ℕ} (t : Fin (2 * n + 1) → ℝ)
    (r c : Fin (2 * n + 1)) : trigLagrangeMatrix t r c = trigGen n r (t c) := rfl

/-- `trigLagrangeMatrix t` is the transpose of `dualEvalMatrix` for `trigLagrangeScheme n t` in
`trigBasis n`. -/
theorem trigLagrangeMatrix_eq_transpose_dualEvalMatrix {n : ℕ} (t : Fin (2 * n + 1) → ℝ) :
    trigLagrangeMatrix t =
      (dualEvalMatrix (trigLagrangeScheme n t).evalFunctional (trigBasis n))ᵀ := by
  ext r c
  rw [trigLagrangeMatrix_apply, Matrix.transpose_apply, dualEvalMatrix_apply,
    trigLagrangeScheme_evalFunctional_apply, coe_trigBasis]

private lemma periodic_of_mem_trigSpace {n : ℕ} {f : ℝ → ℝ} (hf : f ∈ trigSpace n)
    (x : ℝ) (k : ℤ) : f (x + 2 * Real.pi * k) = f x := by
  rw [trigSpace_def] at hf
  refine Submodule.span_induction ?_ (fun _ ↦ rfl) (fun _ _ _ _ hu hv ↦ by simp [hu, hv])
    (fun _ _ _ hu ↦ by simp [hu]) hf x
  rintro _ ⟨j, rfl⟩ y
  rcases trigGen_sin_or_cos n j with ⟨p, _, hj⟩ | ⟨p, _, hj⟩ <;> rw [hj] <;> dsimp only
  · rw [show (p : ℝ) * (y + 2 * Real.pi * k) =
      (p : ℝ) * y + (((p : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.sin_add_int_mul_two_pi ((p : ℝ) * y) ((p : ℤ) * k)
  · rw [show (p : ℝ) * (y + 2 * Real.pi * k) =
      (p : ℝ) * y + (((p : ℤ) * k : ℤ) : ℝ) * (2 * Real.pi) by push_cast; ring]
    exact Real.cos_add_int_mul_two_pi ((p : ℝ) * y) ((p : ℤ) * k)

/-- For nodes pairwise distinct modulo $2\pi$, `dualEvalMatrix` of `trigLagrangeScheme n t` in
`trigBasis n` is invertible. -/
theorem isUnit_dualEvalMatrix_trigLagrangeScheme {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) :
    IsUnit (dualEvalMatrix (trigLagrangeScheme n t).evalFunctional (trigBasis n)) := by
  have heq : (trigLagrangeScheme n t).evalFunctional = ⇑(trigLagrangeDualBasis ht) :=
    funext fun i ↦ (trigLagrangeDualBasis_apply ht i).symm
  rw [heq]; exact isUnit_dualEvalMatrix (trigLagrangeDualBasis ht) (trigBasis n)

/-- For nodes pairwise distinct modulo $2\pi$, `trigLagrangeMatrix t` ($\mathbf{A}_z$) is
invertible. -/
theorem isUnit_trigLagrangeMatrix {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) : IsUnit (trigLagrangeMatrix t) := by
  rw [trigLagrangeMatrix_eq_transpose_dualEvalMatrix, Matrix.isUnit_transpose]
  exact isUnit_dualEvalMatrix_trigLagrangeScheme ht

/-- Sharp invertibility characterization: $\mathbf{A}_z$ is invertible if and only if the nodes
$t_1, \dots, t_{2n+1}$ are pairwise distinct modulo $2\pi$. -/
theorem isUnit_trigLagrangeMatrix_iff {n : ℕ} (t : Fin (2 * n + 1) → ℝ) :
    IsUnit (trigLagrangeMatrix t) ↔ PairwiseModTwoPiDistinct t := by
  refine ⟨fun hu i j hij k hk ↦ ?_, isUnit_trigLagrangeMatrix⟩
  rw [trigLagrangeMatrix_eq_transpose_dualEvalMatrix, Matrix.isUnit_transpose,
    isUnit_dualEvalMatrix_iff] at hu
  have heval_eq : (trigLagrangeScheme n t).evalFunctional i =
      (trigLagrangeScheme n t).evalFunctional j := by
    ext f
    rw [trigLagrangeScheme_evalFunctional_apply, trigLagrangeScheme_evalFunctional_apply,
      show t i = t j + 2 * Real.pi * k by linarith]
    exact periodic_of_mem_trigSpace f.2 (t j) k
  exact hij (hu.injective heval_eq)

/-- Existence, uniqueness, and explicit half-angle Lagrange formula for odd-node trigonometric
interpolation in $\mathbb{T}_n$ for all $n \in \mathbb{N}$ and nodes pairwise distinct modulo
$2\pi$. -/
theorem existsUnique_trigLagrange {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (α : Fin (2 * n + 1) → ℝ) :
    (∃! p : ℝ → ℝ, p ∈ trigSpace n ∧ ∀ i : Fin (2 * n + 1), p (t i) = α i) ∧
      ∀ p : ℝ → ℝ, (p ∈ trigSpace n ∧ ∀ i : Fin (2 * n + 1), p (t i) = α i) ↔
        p = fun x ↦ ∑ i : Fin (2 * n + 1), α i * trigLagrangeBasis t i x := by
  have hbio : ∀ i j : Fin (2 * n + 1),
      (trigLagrangeScheme n t).evalFunctional i (trigLagrangePrimalBasis ht j) =
        if i = j then 1 else 0 := fun i j ↦ by
    rw [trigLagrangeScheme_evalFunctional_apply, coe_trigLagrangePrimalBasis,
      trigLagrangeBasis_eval_node ht]
    by_cases hij : i = j <;> simp [hij, eq_comm]
  obtain ⟨hsum_eval, hsum_uniq⟩ :=
    interpolant_eq_sum_primalBasis (trigLagrangeScheme n t) (trigLagrangePrimalBasis ht) hbio α
  let pStarSub : trigSpace n := ∑ i : Fin (2 * n + 1), α i • trigLagrangePrimalBasis ht i
  have hpStar_coe : (pStarSub : ℝ → ℝ) =
      fun x ↦ ∑ i : Fin (2 * n + 1), α i * trigLagrangeBasis t i x := by
    ext x; simp [pStarSub, coe_trigLagrangePrimalBasis]
  have hpStar_valid : (pStarSub : ℝ → ℝ) ∈ trigSpace n ∧
      ∀ i : Fin (2 * n + 1), (pStarSub : ℝ → ℝ) (t i) = α i :=
    ⟨pStarSub.2, fun i ↦ by
      rw [← trigLagrangeScheme_evalFunctional_apply n t i pStarSub]; exact hsum_eval i⟩
  have hiff : ∀ p : ℝ → ℝ, (p ∈ trigSpace n ∧ ∀ i : Fin (2 * n + 1), p (t i) = α i) ↔
      p = fun x ↦ ∑ i : Fin (2 * n + 1), α i * trigLagrangeBasis t i x := fun p ↦ by
    refine ⟨fun ⟨hp, hval⟩ ↦ ?_, ?_⟩
    · have hsub_eq : (⟨p, hp⟩ : trigSpace n) = pStarSub :=
        hsum_uniq ⟨p, hp⟩ fun i ↦ by rw [trigLagrangeScheme_evalFunctional_apply]; exact hval i
      exact (congr_arg Subtype.val hsub_eq).trans hpStar_coe
    · rintro rfl; rwa [← hpStar_coe]
  exact ⟨⟨fun x ↦ ∑ i : Fin (2 * n + 1), α i * trigLagrangeBasis t i x, (hiff _).mpr rfl,
    fun p hp ↦ (hiff p).mp hp⟩, hiff⟩

/-- Scheme-level companion for `trigLagrangeScheme n t`: unique `IsInterpolant` given by the
half-angle trigonometric Lagrange sum. -/
theorem existsUnique_trigLagrangeScheme_interpolant {n : ℕ} {t : Fin (2 * n + 1) → ℝ}
    (ht : PairwiseModTwoPiDistinct t) (α : Fin (2 * n + 1) → ℝ) :
    (∃! p : ℝ → ℝ, (trigLagrangeScheme n t).IsInterpolant α p) ∧
      (trigLagrangeScheme n t).IsInterpolant α
        (fun x ↦ ∑ i : Fin (2 * n + 1), α i * trigLagrangeBasis t i x) := by
  have hiff : ∀ p : ℝ → ℝ, (trigLagrangeScheme n t).IsInterpolant α p ↔
      p ∈ trigSpace n ∧ ∀ i : Fin (2 * n + 1), p (t i) = α i := fun p ↦ by
    rw [PointwiseInterpScheme.isInterpolant_iff]
    refine ⟨fun ⟨hp, h⟩ ↦ ⟨hp, fun i ↦ ?_⟩, fun ⟨hp, h⟩ ↦ ⟨hp, fun i ↦ ?_⟩⟩
    · simpa [PointwiseInterpScheme.derivOrder_of_order_zero (trigLagrangeScheme n t) rfl i] using
        h i
    · simpa [PointwiseInterpScheme.derivOrder_of_order_zero (trigLagrangeScheme n t) rfl i] using
        h i
  obtain ⟨⟨pStar, hpStar, huniq⟩, hForm⟩ := existsUnique_trigLagrange ht α
  exact ⟨⟨pStar, (hiff pStar).mpr hpStar, fun p hp ↦ huniq p ((hiff p).mp hp)⟩,
    (hiff _).mpr ((hForm _).mpr rfl)⟩

end TrigLagrange
end Papers.arxiv_2606_22671
