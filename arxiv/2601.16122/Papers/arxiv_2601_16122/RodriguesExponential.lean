module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jörg Schröder, Maximilian Vorwerk,
   "Canonical structure of the LLG equation for exponential updates in micromagnetism",
   arXiv:2601.16122v1, https://arxiv.org/abs/2601.16122. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2601_16122.CayleyHamilton
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import TauCeti.Analysis.Normed.Algebra.MatrixExponential

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Topology.Algebra.InfiniteSum.NatInt

/-!
# $\mathrm{SO}(3)$ Matrix Exponential, Rodrigues Formula, and Taylor Regularization

This module formalizes the $\mathrm{SO}(3)$ structure-preservation theorems for the matrix
exponential of skew-symmetric generators, the exact Rodrigues expansion
$\exp(\bm{\Omega}_{[\bm{w}]}) = \bm{1} + \alpha_1(\|\bm{w}\|)\bm{\Omega}_{[\bm{w}]}
+ \alpha_2(\|\bm{w}\|)\bm{\Omega}_{[\bm{w}]}^2$, the canonical bridge to
`Matrix.rodriguesMatrix`, continuity of $\alpha_1, \alpha_2$,
and uniform error bounds for the Taylor-regularized exponential approximation
`regularizedExpAxial` (`arXiv:2601.16122v1`, §3, Eq. (36)–(44)), under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16122.transpose_exp_mul_exp_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.exp_mul_transpose_exp_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.det_exp_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.exp_mem_orthogonalGroup_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.exp_mem_specialOrthogonalGroup_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.norm_toEuclideanLin_of_mem_orthogonalGroup`,
  `Papers.arxiv_2601_16122.norm_toEuclideanLin_exp_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.exp_axialMatrix_mem_specialOrthogonalGroup`.
* `Papers.arxiv_2601_16122.rodriguesAlpha1`, `Papers.arxiv_2601_16122.rodriguesAlpha2`,
  `Papers.arxiv_2601_16122.hasSum_rodriguesAlpha1`,
  `Papers.arxiv_2601_16122.hasSum_rodriguesAlpha2`,
  `Papers.arxiv_2601_16122.hasSum_rodriguesAlpha2_pnat`,
  `Papers.arxiv_2601_16122.exp_axialMatrix`,
  `Papers.arxiv_2601_16122.exp_axialMatrix_eq_tsum`,
  `Papers.arxiv_2601_16122.toEuclideanLin_exp_axialMatrix`,
  `Papers.arxiv_2601_16122.exp_axialMatrix_vec3_zero_zero`.
* `Papers.arxiv_2601_16122.exp_axialMatrix_eq_rodriguesMatrix`.
* `Papers.arxiv_2601_16122.continuous_rodriguesAlpha1`,
  `Papers.arxiv_2601_16122.continuous_rodriguesAlpha2`,
  `Papers.arxiv_2601_16122.rodriguesAlpha1Reg`,
  `Papers.arxiv_2601_16122.rodriguesAlpha2Reg`,
  `Papers.arxiv_2601_16122.regularizedExpAxial`,
  `Papers.arxiv_2601_16122.abs_rodriguesAlpha1_sub_rodriguesAlpha1Reg_le`,
  `Papers.arxiv_2601_16122.abs_rodriguesAlpha2_sub_rodriguesAlpha2Reg_le`,
  `Papers.arxiv_2601_16122.norm_toEuclideanLin_exp_sub_regularizedExpAxial_le`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 140–326):
  - $\mathrm{SO}(3)$ structure preservation for skew-symmetric generators (lines 140–182):
    `transpose_exp_mul_exp_of_transpose_eq_neg`, `exp_mul_transpose_exp_of_transpose_eq_neg`,
    `det_exp_of_transpose_eq_neg`, `exp_mem_orthogonalGroup_of_transpose_eq_neg`,
    `exp_mem_specialOrthogonalGroup_of_transpose_eq_neg`,
    `norm_toEuclideanLin_of_mem_orthogonalGroup`, `norm_toEuclideanLin_exp_of_transpose_eq_neg`,
    `exp_axialMatrix_mem_specialOrthogonalGroup`.
  - Rodrigues exponential , ,
     (lines 236–295): `rodriguesAlpha1`, `rodriguesAlpha2`,
    `hasSum_rodriguesAlpha1`, `hasSum_rodriguesAlpha2`, `hasSum_rodriguesAlpha2_pnat`,
    `exp_axialMatrix`, `exp_axialMatrix_eq_tsum`, `toEuclideanLin_exp_axialMatrix`,
    `exp_axialMatrix_vec3_zero_zero`, `exp_axialMatrix_eq_rodriguesMatrix`.
  - Regularization  (lines 296–326): `rodriguesAlpha1Reg`,
    `rodriguesAlpha2Reg`, `regularizedExpAxial`, `abs_rodriguesAlpha1_sub_rodriguesAlpha1Reg_le`,
    `abs_rodriguesAlpha2_sub_rodriguesAlpha2Reg_le`,
    `norm_toEuclideanLin_exp_sub_regularizedExpAxial_le`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix Nat

namespace Papers.arxiv_2601_16122

/-! ### $\mathrm{SO}(3)$ Structure Preservation for Matrix Exponentials -/

private lemma transpose_exp_eq_exp_neg_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : (NormedSpace.exp A)ᵀ = NormedSpace.exp (-A) := by
  rw [← Matrix.exp_transpose, hA]

/-- Left orthogonality $(\exp \bm{A})^T \exp \bm{A} = \bm{1}$ when $\bm{A}^T = -\bm{A}$. -/
theorem transpose_exp_mul_exp_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : (NormedSpace.exp A)ᵀ * NormedSpace.exp A = 1 := by
  rw [transpose_exp_eq_exp_neg_of_transpose_eq_neg hA, Matrix.exp_neg_mul_exp]

/-- Right orthogonality $\exp \bm{A} \, (\exp \bm{A})^T = \bm{1}$ when $\bm{A}^T = -\bm{A}$. -/
theorem exp_mul_transpose_exp_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : NormedSpace.exp A * (NormedSpace.exp A)ᵀ = 1 := by
  rw [transpose_exp_eq_exp_neg_of_transpose_eq_neg hA, Matrix.exp_mul_exp_neg]

/-- Unit determinant $\det(\exp \bm{A}) = 1$ when $\bm{A}^T = -\bm{A}$. -/
theorem det_exp_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    (NormedSpace.exp A).det = 1 := by
  rw [Matrix.det_exp, trace_eq_zero_of_transpose_eq_neg hA, NormedSpace.exp_zero]

/-- For any $\bm{A}^T = -\bm{A}$, $\exp(\bm{A}) \in \mathrm{O}(3)$. -/
theorem exp_mem_orthogonalGroup_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : NormedSpace.exp A ∈ Matrix.orthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff']; exact transpose_exp_mul_exp_of_transpose_eq_neg hA

/-- For any $\bm{A}^T = -\bm{A}$, $\exp(\bm{A}) \in \mathrm{SO}(3)$. -/
theorem exp_mem_specialOrthogonalGroup_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) : NormedSpace.exp A ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ := by
  rw [Matrix.mem_specialOrthogonalGroup_iff]
  exact ⟨exp_mem_orthogonalGroup_of_transpose_eq_neg hA, det_exp_of_transpose_eq_neg hA⟩

private lemma inner_toEuclideanLin_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (u v : EuclideanSpace ℝ (Fin 3)) :
    ⟪Q.toEuclideanLin u, Q.toEuclideanLin v⟫_ℝ = ⟪u, v⟫_ℝ := by
  have hQtQ : Qᵀ * Q = 1 := by rwa [Matrix.mem_orthogonalGroup_iff'] at hQ
  rw [inner_toEuclideanLin_left, ← toEuclideanLin_mul_apply, hQtQ, toEuclideanLin_one_apply]

/-- Every orthogonal $3 \times 3$ real matrix preserves the Euclidean norm. -/
theorem norm_toEuclideanLin_of_mem_orthogonalGroup {Q : Matrix (Fin 3) (Fin 3) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 3) ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    ‖Q.toEuclideanLin v‖ = ‖v‖ := by
  have hsq : ‖Q.toEuclideanLin v‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_of_mem_orthogonalGroup hQ,
      real_inner_self_eq_norm_sq]
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- For any $\bm{A}^T = -\bm{A}$, $\exp(\bm{A})$ preserves the Euclidean norm of every vector. -/
theorem norm_toEuclideanLin_exp_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : Aᵀ = -A) (v : EuclideanSpace ℝ (Fin 3)) : ‖(NormedSpace.exp A).toEuclideanLin v‖ = ‖v‖ :=
  norm_toEuclideanLin_of_mem_orthogonalGroup (exp_mem_orthogonalGroup_of_transpose_eq_neg hA) v

/-- For every $\bm{w} \in \mathbb{R}^3$, $\exp(\bm{\Omega}_{[\bm{w}]}) \in \mathrm{SO}(3)$. -/
theorem exp_axialMatrix_mem_specialOrthogonalGroup (w : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (axialMatrix w) ∈ Matrix.specialOrthogonalGroup (Fin 3) ℝ :=
  exp_mem_specialOrthogonalGroup_of_transpose_eq_neg (transpose_axialMatrix w)

/-! ### Exact Rodrigues Matrix Exponential and Canonical Rotation Bridges -/

/-- First Rodrigues scalar coefficient $\alpha_1(w)$, equal to $\sin(w)/w$ for $w \ne 0$ and $1$ at
$w = 0$. -/
def rodriguesAlpha1 (w : ℝ) : ℝ := if w = 0 then 1 else Real.sin w / w
/-- Definitional unfolding of `rodriguesAlpha1`. -/
theorem rodriguesAlpha1_def (w : ℝ) :
    rodriguesAlpha1 w = if w = 0 then 1 else Real.sin w / w := by rfl

/-- Second Rodrigues scalar coefficient $\alpha_2(w)$, equal to $(1 - \cos(w))/w^2$ for $w \ne 0$
and $1/2$ at $w = 0$. -/
def rodriguesAlpha2 (w : ℝ) : ℝ := if w = 0 then 1 / 2 else (1 - Real.cos w) / w ^ 2
/-- Definitional unfolding of `rodriguesAlpha2`. -/
theorem rodriguesAlpha2_def (w : ℝ) :
    rodriguesAlpha2 w = if w = 0 then 1 / 2 else (1 - Real.cos w) / w ^ 2 := by rfl

/-- Value of `rodriguesAlpha1` at $0$. -/
@[simp, grind =] theorem rodriguesAlpha1_zero : rodriguesAlpha1 0 = 1 := by
  simp [rodriguesAlpha1_def]
/-- Value of `rodriguesAlpha2` at $0$. -/
@[simp, grind =] theorem rodriguesAlpha2_zero : rodriguesAlpha2 0 = 1 / 2 := by
  simp [rodriguesAlpha2_def]
/-- Formula for `rodriguesAlpha1 w` when $w \ne 0$. -/
theorem rodriguesAlpha1_of_ne_zero {w : ℝ} (hw : w ≠ 0) : rodriguesAlpha1 w = Real.sin w / w := by
  simp [rodriguesAlpha1_def, hw]
/-- Formula for `rodriguesAlpha2 w` when $w \ne 0$. -/
theorem rodriguesAlpha2_of_ne_zero {w : ℝ} (hw : w ≠ 0) :
    rodriguesAlpha2 w = (1 - Real.cos w) / w ^ 2 := by simp [rodriguesAlpha2_def, hw]

/-- `rodriguesAlpha1` is even: $\alpha_1(-w) = \alpha_1(w)$. -/
@[simp, grind =]
theorem rodriguesAlpha1_neg (w : ℝ) : rodriguesAlpha1 (-w) = rodriguesAlpha1 w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [rodriguesAlpha1_of_ne_zero (neg_ne_zero.mpr hw), rodriguesAlpha1_of_ne_zero hw,
      Real.sin_neg, neg_div_neg_eq]

/-- `rodriguesAlpha2` is even: $\alpha_2(-w) = \alpha_2(w)$. -/
@[simp, grind =]
theorem rodriguesAlpha2_neg (w : ℝ) : rodriguesAlpha2 (-w) = rodriguesAlpha2 w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [rodriguesAlpha2_of_ne_zero (neg_ne_zero.mpr hw), rodriguesAlpha2_of_ne_zero hw,
      Real.cos_neg, neg_sq]

/-- `rodriguesAlpha1 |w|` coincides with `rodriguesAlpha1 w`. -/
@[simp, grind =] theorem rodriguesAlpha1_abs (w : ℝ) : rodriguesAlpha1 |w| = rodriguesAlpha1 w := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_neg hw, rodriguesAlpha1_neg]
/-- `rodriguesAlpha2 |w|` coincides with `rodriguesAlpha2 w`. -/
@[simp, grind =] theorem rodriguesAlpha2_abs (w : ℝ) : rodriguesAlpha2 |w| = rodriguesAlpha2 w := by
  rcases le_or_gt 0 w with hw | hw
  · rw [abs_of_nonneg hw]
  · rw [abs_of_neg hw, rodriguesAlpha2_neg]

/-- Exact global identity $w \, \alpha_1(w) = \sin(w)$ for all $w \in \mathbb{R}$. -/
theorem mul_rodriguesAlpha1 (w : ℝ) : w * rodriguesAlpha1 w = Real.sin w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [rodriguesAlpha1_of_ne_zero hw, mul_div_cancel₀ _ hw]
/-- Exact global identity $w^2 \, \alpha_2(w) = 1 - \cos(w)$ for all $w \in \mathbb{R}$. -/
theorem sq_mul_rodriguesAlpha2 (w : ℝ) : w ^ 2 * rodriguesAlpha2 w = 1 - Real.cos w := by
  by_cases hw : w = 0
  · simp [hw]
  · rw [rodriguesAlpha2_of_ne_zero hw, mul_div_cancel₀ _ (pow_ne_zero 2 hw)]

/-- Power-series expansion $\alpha_1(w) = \sum_{n=0}^\infty \frac{(-w^2)^n}{(2n + 1)!}$ for all
$w \in \mathbb{R}$. -/
theorem hasSum_rodriguesAlpha1 (w : ℝ) :
    HasSum (fun n : ℕ ↦ (-(w ^ 2)) ^ n / (2 * n + 1)!) (rodriguesAlpha1 w) := by
  by_cases hw : w = 0
  · subst hw; rw [rodriguesAlpha1_zero]
    have h0 : (1 : ℝ) = (-(0 ^ 2 : ℝ)) ^ 0 / ((2 * 0 + 1)! : ℝ) := by norm_num
    rw [h0]; exact hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]
  · rw [rodriguesAlpha1_of_ne_zero hw]
    have hfun : (fun n : ℕ ↦ (-(w ^ 2)) ^ n / (2 * n + 1)!) =
        fun n : ℕ ↦ (-1 : ℝ) ^ n * w ^ (2 * n + 1) / (2 * n + 1)! / w := by
      ext n
      have hpow : (-1 : ℝ) ^ n * w ^ (2 * n + 1) = (-(w ^ 2)) ^ n * w := by
        rw [pow_succ, pow_mul, ← mul_assoc, ← mul_pow, neg_one_mul]
      rw [hpow, mul_div_right_comm, mul_div_cancel_right₀ _ hw]
    rw [hfun]; exact (Real.hasSum_sin w).div_const w

/-- Power-series expansion $\alpha_2(w) = \sum_{n=0}^\infty \frac{(-w^2)^n}{(2n + 2)!}$ for all
$w \in \mathbb{R}$. -/
theorem hasSum_rodriguesAlpha2 (w : ℝ) :
    HasSum (fun n : ℕ ↦ (-(w ^ 2)) ^ n / (2 * n + 2)!) (rodriguesAlpha2 w) := by
  by_cases hw : w = 0
  · subst hw; rw [rodriguesAlpha2_zero]
    have h0 : (1 / 2 : ℝ) = (-(0 ^ 2 : ℝ)) ^ 0 / ((2 * 0 + 2)! : ℝ) := by norm_num
    rw [h0]; exact hasSum_single 0 fun n hn ↦ by simp [zero_pow hn]
  · rw [rodriguesAlpha2_of_ne_zero hw]
    let gc : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * w ^ (2 * k) / (2 * k)!
    have hcos1 : HasSum (fun n : ℕ ↦ gc (n + 1)) (Real.cos w - 1) := by
      refine (hasSum_nat_add_iff (f := gc) 1).mpr ?_
      have hsum0 : Real.cos w - 1 + ∑ i ∈ Finset.range 1, gc i = Real.cos w := by simp [gc]
      rw [hsum0]; exact Real.hasSum_cos w
    have h1 : (1 - Real.cos w) / w ^ 2 = -(Real.cos w - 1) / w ^ 2 := by ring
    have hfun : (fun n : ℕ ↦ (-(w ^ 2)) ^ n / (2 * n + 2)!) = fun n : ℕ ↦ -gc (n + 1) / w ^ 2 := by
      ext n; simp only [gc]
      have hpow : -((-1 : ℝ) ^ (n + 1) * w ^ (2 * (n + 1))) = (-(w ^ 2)) ^ n * w ^ 2 := by
        rw [show 2 * (n + 1) = 2 * n + 2 by omega, pow_add w (2 * n) 2, pow_mul w 2 n,
          pow_succ (-1 : ℝ) n, neg_eq_neg_one_mul (w ^ 2), mul_pow]
        ring
      have hfact : ((2 * (n + 1))! : ℝ) = ((2 * n + 2)! : ℝ) := by rw [Nat.mul_add]
      rw [← neg_div, hpow, hfact, mul_div_right_comm, mul_div_cancel_right₀ _ (pow_ne_zero 2 hw)]
    rw [h1, hfun]; exact hcos1.neg.div_const (w ^ 2)

/-- Positive-integer shifted series $\alpha_2(w) = \sum_{n=1}^\infty \frac{(-w^2)^{n-1}}{(2n)!}$. -/
theorem hasSum_rodriguesAlpha2_pnat (w : ℝ) :
    HasSum (fun n : ℕ+ ↦ (-(w ^ 2)) ^ ((n : ℕ) - 1) / (2 * (n : ℕ))!) (rodriguesAlpha2 w) := by
  let g : ℕ → ℝ := fun k ↦ if k = 0 then 0 else (-(w ^ 2)) ^ (k - 1) / (2 * k)!
  have hg_succ : (fun x : ℕ ↦ g (x + 1)) = fun n : ℕ ↦ (-(w ^ 2)) ^ n / (2 * n + 2)! := by
    ext n; simp [g, Nat.mul_add]
  have hg_pnat :
      (fun n : ℕ+ ↦ (-(w ^ 2)) ^ ((n : ℕ) - 1) / (2 * (n : ℕ))!) = fun n : ℕ+ ↦ g n := by
    ext n; simp [g, n.ne_zero]
  rw [hg_pnat, hasSum_pnat_iff_hasSum_succ, hg_succ]; exact hasSum_rodriguesAlpha2 w

/-- Exact Rodrigues matrix exponential formula:
$\exp(\bm{\Omega}_{[\bm{w}]}) = \bm{1} + \alpha_1(\|\bm{w}\|) \bm{\Omega}_{[\bm{w}]} +
\alpha_2(\|\bm{w}\|) \bm{\Omega}_{[\bm{w}]}^2$. -/
theorem exp_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (axialMatrix w) =
      1 + rodriguesAlpha1 ‖w‖ • axialMatrix w + rodriguesAlpha2 ‖w‖ • (axialMatrix w) ^ 2 := by
  ext i j
  let f : ℕ → ℝ := fun k ↦ (k !⁻¹ : ℚ) • ((axialMatrix w) ^ k) i j
  have hf_exp : HasSum f (NormedSpace.exp (axialMatrix w) i j) :=
    Matrix.exp_series_hasSum_exp_apply (axialMatrix w) i j
  have ho_eq : (fun n : ℕ ↦ f (2 * n + 1)) =
      fun n : ℕ ↦ (-(‖w‖ ^ 2)) ^ n / (2 * n + 1)! * axialMatrix w i j := by
    ext n
    simp only [f, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, axialMatrix_pow_odd,
      Matrix.smul_apply, smul_eq_mul, div_eq_inv_mul]; ring
  have ho : HasSum (fun n : ℕ ↦ f (2 * n + 1)) (rodriguesAlpha1 ‖w‖ * axialMatrix w i j) := by
    rw [ho_eq]; exact (hasSum_rodriguesAlpha1 ‖w‖).mul_right (axialMatrix w i j)
  let ge : ℕ → ℝ := fun n ↦ f (2 * n)
  have hge_succ_eq : (fun n : ℕ ↦ ge (n + 1)) =
      fun n : ℕ ↦ (-(‖w‖ ^ 2)) ^ n / (2 * n + 2)! * ((axialMatrix w ^ 2) i j) := by
    ext n
    have hfact : ((2 * (n + 1))! : ℝ) = ((2 * n + 2)! : ℝ) := by rw [Nat.mul_add]
    simp only [ge, f, Rat.smul_def, Rat.cast_inv, Rat.cast_natCast, axialMatrix_pow_two_mul_succ,
      Matrix.smul_apply, smul_eq_mul, hfact, div_eq_inv_mul]; ring
  have he_succ :
      HasSum (fun n : ℕ ↦ ge (n + 1)) (rodriguesAlpha2 ‖w‖ * ((axialMatrix w ^ 2) i j)) := by
    rw [hge_succ_eq]; exact (hasSum_rodriguesAlpha2 ‖w‖).mul_right ((axialMatrix w ^ 2) i j)
  have he := (hasSum_nat_add_iff (f := ge) 1).mp he_succ
  rw [hf_exp.unique (he.even_add_odd ho)]
  simp only [ge, f, Finset.sum_range_one, mul_zero, pow_zero, Nat.factorial_zero, Nat.cast_one,
    inv_one, Rat.smul_def, Rat.cast_one, one_mul, Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
  ring

/-- Exact Rodrigues infinite-series expansion:
$\exp(\bm{\Omega}_{[\bm{w}]}) = \bm{1} +
\sum_{n=0}^\infty \frac{(-\|\bm{w}\|^2)^n}{(2n + 1)!} \bm{\Omega}_{[\bm{w}]} +
\sum_{n=1}^\infty \frac{(-\|\bm{w}\|^2)^{n-1}}{(2n)!} \bm{\Omega}_{[\bm{w}]}^2$. -/
theorem exp_axialMatrix_eq_tsum (w : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (axialMatrix w) =
      1 + (∑' n : ℕ, ((-(‖w‖ ^ 2)) ^ n / (2 * n + 1)!) • axialMatrix w) +
        (∑' n : ℕ+,
          ((-(‖w‖ ^ 2)) ^ ((n : ℕ) - 1) / (2 * (n : ℕ))!) • (axialMatrix w) ^ 2) := by
  have h1 := hasSum_rodriguesAlpha1 ‖w‖
  have h2 := hasSum_rodriguesAlpha2_pnat ‖w‖
  rw [h1.summable.tsum_smul_const, h1.tsum_eq, h2.summable.tsum_smul_const, h2.tsum_eq,
    exp_axialMatrix]

/-- Euclidean vector action of the Rodrigues matrix exponential:
$\exp(\bm{\Omega}_{[\bm{w}]}) \bm{m} = \bm{m} + \alpha_1(\|\bm{w}\|) (\bm{w} \times \bm{m}) +
\alpha_2(\|\bm{w}\|) \bigl(\bm{w} \times (\bm{w} \times \bm{m})\bigr)$. -/
theorem toEuclideanLin_exp_axialMatrix (w m : EuclideanSpace ℝ (Fin 3)) :
    (NormedSpace.exp (axialMatrix w)).toEuclideanLin m =
      m + rodriguesAlpha1 ‖w‖ • crossVec w m +
        rodriguesAlpha2 ‖w‖ • crossVec w (crossVec w m) := by
  rw [exp_axialMatrix, map_add, map_add, map_smul, map_smul, LinearMap.add_apply,
    LinearMap.add_apply, LinearMap.smul_apply, LinearMap.smul_apply, toEuclideanLin_one_apply,
    toEuclideanLin_axialMatrix, sq, toEuclideanLin_mul_apply, toEuclideanLin_axialMatrix,
    toEuclideanLin_axialMatrix]

/-- Explicit planar $x_3$-axis rotation matrix generated by $\exp(\bm{\Omega}_{[0, 0, \theta]})$. -/
theorem exp_axialMatrix_vec3_zero_zero (θ : ℝ) :
    NormedSpace.exp (axialMatrix (vec3 0 0 θ)) =
      Matrix.of ![![Real.cos θ, -Real.sin θ, 0], ![Real.sin θ, Real.cos θ, 0], ![0, 0, 1]] := by
  have hnorm : ‖vec3 0 0 θ‖ = |θ| := by rw [norm_vec3]; simp [Real.sqrt_sq_eq_abs]
  rw [exp_axialMatrix, hnorm, rodriguesAlpha1_abs, rodriguesAlpha2_abs,
    axialMatrix_sq_eq_outer_sub_norm_sq, norm_vec3_sq]
  have hs := mul_rodriguesAlpha1 θ; have hc := sq_mul_rodriguesAlpha2 θ
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      axialMatrix_zero_zero, axialMatrix_zero_one, axialMatrix_zero_two, axialMatrix_one_zero,
      axialMatrix_one_one, axialMatrix_one_two, axialMatrix_two_zero, axialMatrix_two_one,
      axialMatrix_two_two, outerMatrix_apply, vec3_zero_apply, vec3_one_apply, vec3_two_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons, Fin.isValue, Fin.reduceEq, smul_eq_mul, ↓reduceIte];
      linarith [hs, hc])

/-- Canonical bridge to `Matrix.rodriguesMatrix`: for all $\bm{w} \in \mathbb{R}^3$,
$\exp(\bm{\Omega}_{[\bm{w}]}) = \mathrm{rodriguesMatrix}(\bm{w})$. -/
theorem exp_axialMatrix_eq_rodriguesMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    NormedSpace.exp (axialMatrix w) = Matrix.rodriguesMatrix w.ofLp :=
  Matrix.exp_crossProductMatrix_eq_rodriguesMatrix w.ofLp

/-! ### Maclaurin Remainder Ladder, Continuity, and Taylor-Regularized Rodrigues Coefficients -/

private def cosMaclaurinPoly (m : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * w ^ (2 * k) / (2 * k)!

private lemma cosMaclaurinPoly_def (m : ℕ) (w : ℝ) :
    cosMaclaurinPoly m w = ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * w ^ (2 * k) / (2 * k)! := rfl

private def sinMaclaurinPoly (m : ℕ) (w : ℝ) : ℝ :=
  ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * w ^ (2 * k + 1) / (2 * k + 1)!

private lemma sinMaclaurinPoly_def (m : ℕ) (w : ℝ) :
    sinMaclaurinPoly m w = ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * w ^ (2 * k + 1) / (2 * k + 1)! :=
  rfl

private lemma hasDerivAt_sinMaclaurinPoly (m : ℕ) (w : ℝ) :
    HasDerivAt (sinMaclaurinPoly m) (cosMaclaurinPoly m w) w := by
  have hsin : sinMaclaurinPoly m =
      fun x : ℝ ↦ ∑ k ∈ Finset.range m, (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)! :=
    funext (sinMaclaurinPoly_def m)
  rw [hsin, cosMaclaurinPoly_def]
  have hterm : ∀ k ∈ Finset.range m,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ k * x ^ (2 * k + 1) / (2 * k + 1)!)
        ((-1 : ℝ) ^ k * (((2 * k + 1 : ℕ) : ℝ) * w ^ (2 * k)) / (2 * k + 1)!) w :=
    fun k _ ↦ (((hasDerivAt_pow (2 * k + 1) w).const_mul ((-1 : ℝ) ^ k)).div_const _)
  refine (HasDerivAt.fun_sum hterm).congr_deriv (Finset.sum_congr rfl fun k _ ↦ ?_)
  have hfact : (((2 * k + 1)! : ℕ) : ℝ) = ((2 * k + 1 : ℕ) : ℝ) * ((2 * k)! : ℝ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * k + 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfact]; field_simp [hne]

private lemma hasDerivAt_cosMaclaurinPoly_succ (m : ℕ) (w : ℝ) :
    HasDerivAt (cosMaclaurinPoly (m + 1)) (-sinMaclaurinPoly m w) w := by
  have hsplit : cosMaclaurinPoly (m + 1) = fun x ↦
      (∑ k ∈ Finset.range m, (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (2 * k + 2)!) + 1 := by
    ext x; rw [cosMaclaurinPoly_def, Finset.sum_range_succ']; simp [Nat.mul_add]
  rw [hsplit]
  have hterm : ∀ k ∈ Finset.range m,
      HasDerivAt (fun x : ℝ ↦ (-1 : ℝ) ^ (k + 1) * x ^ (2 * k + 2) / (2 * k + 2)!)
        ((-1 : ℝ) ^ (k + 1) * (((2 * k + 2 : ℕ) : ℝ) * w ^ (2 * k + 1)) / (2 * k + 2)!) w :=
    fun k _ ↦ (((hasDerivAt_pow (2 * k + 2) w).const_mul ((-1 : ℝ) ^ (k + 1))).div_const _)
  refine ((HasDerivAt.fun_sum hterm).add_const (1 : ℝ)).congr_deriv ?_
  rw [sinMaclaurinPoly_def, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  have hfact : (((2 * k + 2)! : ℕ) : ℝ) = ((2 * k + 2 : ℕ) : ℝ) * ((2 * k + 1)! : ℝ) := by
    rw [show 2 * k + 2 = (2 * k + 1) + 1 by omega, Nat.factorial_succ, Nat.cast_mul]
  have hne : ((2 * k + 2 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  rw [hfact, pow_succ (-1 : ℝ) k]; field_simp [hne]

private lemma nonneg_of_hasDerivAt_nonneg_Ici {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (hf0 : f 0 = 0) (hf' : ∀ x, 0 ≤ x → 0 ≤ f' x) {w : ℝ} (hw : 0 ≤ w) : 0 ≤ f w := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_hasDerivWithinAt_nonneg (convex_Ici 0)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt) (fun x _ ↦ (hf x).hasDerivWithinAt)
      (fun x hx ↦ hf' x (le_of_lt (by simpa [interior_Ici] using hx)))
  simpa only [hf0] using hmono (le_rfl : (0 : ℝ) ≤ 0) hw hw

private lemma maclaurin_sin_cos_alternating :
    ∀ k : ℕ,
      (∀ w : ℝ, 0 ≤ w → 0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.cos w - cosMaclaurinPoly (k + 1) w)) ∧
        (∀ w : ℝ, 0 ≤ w → 0 ≤ (-1 : ℝ) ^ (k + 1) * (Real.sin w - sinMaclaurinPoly (k + 1) w))
  | 0 => by
    have hcos : ∀ w : ℝ, 0 ≤ w →
        0 ≤ (-1 : ℝ) ^ 1 * (Real.cos w - cosMaclaurinPoly 1 w) := fun w _ ↦ by
      rw [cosMaclaurinPoly_def]
      simp only [Finset.sum_range_one, pow_zero, mul_zero, one_mul, Nat.factorial_zero,
        Nat.cast_one, div_one, pow_one, neg_one_mul, neg_sub, sub_nonneg]
      exact Real.cos_le_one w
    exact ⟨hcos, fun w hw ↦ nonneg_of_hasDerivAt_nonneg_Ici
      (fun x ↦ ((Real.hasDerivAt_sin x).sub (hasDerivAt_sinMaclaurinPoly 1 x)).const_mul _)
      (by simp [sinMaclaurinPoly_def]) hcos hw⟩
  | k + 1 => by
    obtain ⟨_, hsin_prev⟩ := maclaurin_sin_cos_alternating k
    have hcos_next : ∀ w : ℝ, 0 ≤ w →
        0 ≤ (-1 : ℝ) ^ (k + 2) * (Real.cos w - cosMaclaurinPoly (k + 2) w) := fun w hw ↦ by
      refine nonneg_of_hasDerivAt_nonneg_Ici
        (f := fun x ↦ (-1 : ℝ) ^ (k + 2) * (Real.cos x - cosMaclaurinPoly (k + 2) x))
        (f' := fun x ↦ (-1 : ℝ) ^ (k + 1) * (Real.sin x - sinMaclaurinPoly (k + 1) x))
        (fun x ↦ ?_) ?_ hsin_prev hw
      · refine (((Real.hasDerivAt_cos x).sub
          (hasDerivAt_cosMaclaurinPoly_succ (k + 1) x)).const_mul ((-1 : ℝ) ^ (k + 2))).congr_deriv
          (by rw [pow_succ (-1 : ℝ) (k + 1)]; ring)
      · rw [cosMaclaurinPoly_def, Finset.sum_range_succ']
        simp [zero_pow (by omega : 2 * (_ + 1) ≠ 0)]
    exact ⟨hcos_next, fun w hw ↦ nonneg_of_hasDerivAt_nonneg_Ici
      (fun x ↦ ((Real.hasDerivAt_sin x).sub (hasDerivAt_sinMaclaurinPoly (k + 2) x)).const_mul _)
      (by simp [sinMaclaurinPoly_def, zero_pow (by omega : 2 * _ + 1 ≠ 0)]) hcos_next hw⟩

private lemma rodriguesAlpha1_quadratic_bounds (w : ℝ) :
    1 - w ^ 2 / 6 ≤ rodriguesAlpha1 w ∧ rodriguesAlpha1 w ≤ 1 := by
  rw [← rodriguesAlpha1_abs w, ← sq_abs w]
  rcases eq_or_lt_of_le (abs_nonneg w) with h0 | hpos
  · simp [← h0]
  · rw [rodriguesAlpha1_of_ne_zero hpos.ne']
    have hs1 := (maclaurin_sin_cos_alternating 0).2 |w| hpos.le
    have hs2 := (maclaurin_sin_cos_alternating 1).2 |w| hpos.le
    rw [sinMaclaurinPoly_def] at hs1 hs2
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs1 hs2
    norm_num at hs1 hs2
    exact ⟨(le_div_iff₀ hpos).mpr (by nlinarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

private lemma rodriguesAlpha2_quadratic_bounds (w : ℝ) :
    1 / 2 - w ^ 2 / 24 ≤ rodriguesAlpha2 w ∧ rodriguesAlpha2 w ≤ 1 / 2 := by
  rw [← rodriguesAlpha2_abs w, ← sq_abs w]
  generalize hu_eq : |w| = u
  have hu : 0 ≤ u := hu_eq ▸ abs_nonneg w
  rcases eq_or_lt_of_le hu with rfl | hpos
  · simp
  · have hu2 : 0 < u ^ 2 := sq_pos_of_pos hpos
    rw [rodriguesAlpha2_of_ne_zero hpos.ne']
    have hc2 := (maclaurin_sin_cos_alternating 1).1 u hpos.le
    have hc3 := (maclaurin_sin_cos_alternating 2).1 u hpos.le
    rw [cosMaclaurinPoly_def] at hc2 hc3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc2 hc3
    norm_num at hc2 hc3
    exact ⟨(le_div_iff₀ hu2).mpr (by nlinarith), (div_le_iff₀ hu2).mpr (by nlinarith)⟩

/-- Continuity of the first Rodrigues coefficient $\alpha_1 : \mathbb{R} \to \mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_rodriguesAlpha1 : Continuous rodriguesAlpha1 := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, rodriguesAlpha1_zero]
    have hlow : Filter.Tendsto (fun w : ℝ ↦ (1 : ℝ) - w ^ 2 / 6) (nhds 0) (nhds (1 - 0 ^ 2 / 6)) :=
      ((continuous_const (y := (1 : ℝ))).sub ((continuous_pow 2).div_const (6 : ℝ))).tendsto 0
    norm_num at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun w ↦ (rodriguesAlpha1_quadratic_bounds w).1)
      (fun w ↦ (rodriguesAlpha1_quadratic_bounds w).2)
  · have hcongr : rodriguesAlpha1 =ᶠ[nhds x] fun w ↦ Real.sin w / w := by
      filter_upwards [isOpen_ne.mem_nhds hx] with w hw using rodriguesAlpha1_of_ne_zero hw
    exact (Real.continuous_sin.continuousAt.div continuousAt_id hx).congr hcongr.symm

/-- Continuity of the second Rodrigues coefficient $\alpha_2 : \mathbb{R} \to \mathbb{R}$. -/
@[continuity, fun_prop] theorem continuous_rodriguesAlpha2 : Continuous rodriguesAlpha2 := by
  rw [continuous_iff_continuousAt]; intro x
  by_cases hx : x = 0
  · subst hx; rw [ContinuousAt, rodriguesAlpha2_zero]
    have hlow : Filter.Tendsto (fun w : ℝ ↦ (1 / 2 : ℝ) - w ^ 2 / 24)
        (nhds 0) (nhds ((1 / 2 : ℝ) - 0 ^ 2 / 24)) :=
      ((continuous_const (y := (1 / 2 : ℝ))).sub ((continuous_pow 2).div_const (24 : ℝ))).tendsto 0
    norm_num at hlow
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le hlow tendsto_const_nhds
      (fun w ↦ (rodriguesAlpha2_quadratic_bounds w).1)
      (fun w ↦ (rodriguesAlpha2_quadratic_bounds w).2)
  · have hcongr : rodriguesAlpha2 =ᶠ[nhds x] fun w ↦ (1 - Real.cos w) / w ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hx] with w hw using rodriguesAlpha2_of_ne_zero hw
    exact ((continuousAt_const.sub Real.continuous_cos.continuousAt).div
      ((continuous_pow 2).continuousAt) (pow_ne_zero 2 hx)).congr hcongr.symm

/-- Taylor-regularized first Rodrigues coefficient $\alpha_1^\ast(w, \varepsilon)$. -/
def rodriguesAlpha1Reg (w ε : ℝ) : ℝ :=
  if ε ≤ w then Real.sin w / w else 1 - w ^ 2 / (3)! + w ^ 4 / (5)! - w ^ 6 / (7)!

/-- Definitional unfolding of `rodriguesAlpha1Reg`. -/
theorem rodriguesAlpha1Reg_def (w ε : ℝ) :
    rodriguesAlpha1Reg w ε =
      if ε ≤ w then Real.sin w / w else 1 - w ^ 2 / (3)! + w ^ 4 / (5)! - w ^ 6 / (7)! := by rfl

/-- Taylor-regularized second Rodrigues coefficient $\alpha_2^\ast(w, \varepsilon)$. -/
def rodriguesAlpha2Reg (w ε : ℝ) : ℝ :=
  if ε ≤ w ^ 2 then (1 - Real.cos w) / w ^ 2 else 1 / 2 - w ^ 2 / (4)! + w ^ 4 / (6)!

/-- Definitional unfolding of `rodriguesAlpha2Reg`. -/
theorem rodriguesAlpha2Reg_def (w ε : ℝ) :
    rodriguesAlpha2Reg w ε =
      if ε ≤ w ^ 2 then (1 - Real.cos w) / w ^ 2 else 1 / 2 - w ^ 2 / (4)! + w ^ 4 / (6)! := by
  rfl

/-- Regularized $3 \times 3$ matrix exponential approximation
$\bm{1} + \alpha_1^\ast(\|\bm{w}\|, \varepsilon) \bm{\Omega}_{[\bm{w}]}
+ \alpha_2^\ast(\|\bm{w}\|, \varepsilon) \bm{\Omega}_{[\bm{w}]}^2$. -/
def regularizedExpAxial (ε : ℝ) (w : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  1 + rodriguesAlpha1Reg ‖w‖ ε • axialMatrix w + rodriguesAlpha2Reg ‖w‖ ε • (axialMatrix w) ^ 2

/-- Definitional unfolding of `regularizedExpAxial`. -/
theorem regularizedExpAxial_def (ε : ℝ) (w : EuclideanSpace ℝ (Fin 3)) :
    regularizedExpAxial ε w =
      1 + rodriguesAlpha1Reg ‖w‖ ε • axialMatrix w +
        rodriguesAlpha2Reg ‖w‖ ε • (axialMatrix w) ^ 2 := by rfl

/-- Entrywise evaluation of `regularizedExpAxial`. -/
@[simp, grind =] theorem regularizedExpAxial_apply (ε : ℝ) (w : EuclideanSpace ℝ (Fin 3))
    (i j : Fin 3) : regularizedExpAxial ε w i j =
      (1 : Matrix (Fin 3) (Fin 3) ℝ) i j + rodriguesAlpha1Reg ‖w‖ ε * axialMatrix w i j +
        rodriguesAlpha2Reg ‖w‖ ε * ((axialMatrix w) ^ 2) i j := by rfl

/-- Above threshold $\varepsilon \le w$ with $\varepsilon > 0$, `rodriguesAlpha1Reg` coincides with
`rodriguesAlpha1`. -/
theorem rodriguesAlpha1Reg_eq_rodriguesAlpha1 {w ε : ℝ} (hε : 0 < ε) (hw : ε ≤ w) :
    rodriguesAlpha1Reg w ε = rodriguesAlpha1 w := by
  rw [rodriguesAlpha1Reg_def, rodriguesAlpha1_of_ne_zero (lt_of_lt_of_le hε hw).ne']
  split_ifs; rfl

/-- Below threshold $w < \varepsilon$, `rodriguesAlpha1Reg` evaluates to its Taylor polynomial. -/
theorem rodriguesAlpha1Reg_of_lt {w ε : ℝ} (hw : w < ε) :
    rodriguesAlpha1Reg w ε = 1 - w ^ 2 / (3)! + w ^ 4 / (5)! - w ^ 6 / (7)! := by
  rw [rodriguesAlpha1Reg_def]; split_ifs with h
  · linarith
  · rfl

/-- Above threshold $\varepsilon \le w^2$ with $\varepsilon > 0$, `rodriguesAlpha2Reg` coincides
with `rodriguesAlpha2`. -/
theorem rodriguesAlpha2Reg_eq_rodriguesAlpha2 {w ε : ℝ} (hε : 0 < ε) (hw : ε ≤ w ^ 2) :
    rodriguesAlpha2Reg w ε = rodriguesAlpha2 w := by
  have hne : w ≠ 0 := by rintro rfl; linarith [show (0 : ℝ) ^ 2 = 0 by ring]
  rw [rodriguesAlpha2Reg_def, rodriguesAlpha2_of_ne_zero hne]; split_ifs; rfl

/-- Below threshold $w^2 < \varepsilon$, `rodriguesAlpha2Reg` evaluates to its Taylor polynomial. -/
theorem rodriguesAlpha2Reg_of_lt {w ε : ℝ} (hw : w ^ 2 < ε) :
    rodriguesAlpha2Reg w ε = 1 / 2 - w ^ 2 / (4)! + w ^ 4 / (6)! := by
  rw [rodriguesAlpha2Reg_def]; split_ifs with h
  · linarith
  · rfl

/-- For $\varepsilon > 0$, `rodriguesAlpha1Reg 0 ε = 1`. -/
theorem rodriguesAlpha1Reg_zero {ε : ℝ} (hε : 0 < ε) : rodriguesAlpha1Reg 0 ε = 1 := by
  rw [rodriguesAlpha1Reg_of_lt hε]; norm_num

/-- For $\varepsilon > 0$, `rodriguesAlpha2Reg 0 ε = 1 / 2`. -/
theorem rodriguesAlpha2Reg_zero {ε : ℝ} (hε : 0 < ε) : rodriguesAlpha2Reg 0 ε = 1 / 2 := by
  rw [rodriguesAlpha2Reg_of_lt (by simpa using hε)]; norm_num

/-- At $\bm{w} = \bm{0}$, `regularizedExpAxial ε 0` equals the identity matrix. -/
theorem regularizedExpAxial_zero (ε : ℝ) : regularizedExpAxial ε 0 = 1 := by
  simp [regularizedExpAxial_def]

/-- Above both thresholds for $\varepsilon > 0$, `regularizedExpAxial` equals
`NormedSpace.exp (axialMatrix w)`. -/
theorem regularizedExpAxial_eq_exp_of_le {ε : ℝ} {w : EuclideanSpace ℝ (Fin 3)} (hε : 0 < ε)
    (hw1 : ε ≤ ‖w‖) (hw2 : ε ≤ ‖w‖ ^ 2) :
    regularizedExpAxial ε w = NormedSpace.exp (axialMatrix w) := by
  rw [regularizedExpAxial_def, exp_axialMatrix, rodriguesAlpha1Reg_eq_rodriguesAlpha1 hε hw1,
    rodriguesAlpha2Reg_eq_rodriguesAlpha2 hε hw2]

/-- Global uniform Taylor approximation bound for $\alpha_1^\ast$: for $\varepsilon > 0$ and
$w \ge 0$, $|\alpha_1(w) - \alpha_1^\ast(w, \varepsilon)| \le \varepsilon^8 / 9!$. -/
theorem abs_rodriguesAlpha1_sub_rodriguesAlpha1Reg_le {w ε : ℝ} (hε : 0 < ε) (hw : 0 ≤ w) :
    |rodriguesAlpha1 w - rodriguesAlpha1Reg w ε| ≤ ε ^ 8 / (9)! := by
  have hrhs : 0 ≤ ε ^ 8 / ((9)! : ℝ) := by positivity
  rcases le_or_gt ε w with hge | hlt
  · rw [rodriguesAlpha1Reg_eq_rodriguesAlpha1 hε hge, sub_self, abs_zero]; exact hrhs
  · rcases eq_or_lt_of_le hw with rfl | hw_pos
    · rw [rodriguesAlpha1_zero, rodriguesAlpha1Reg_zero hε, sub_self, abs_zero]; exact hrhs
    · rw [rodriguesAlpha1_of_ne_zero hw_pos.ne', rodriguesAlpha1Reg_of_lt hlt]
      have hs4 := (maclaurin_sin_cos_alternating 3).2 w hw
      have hs5 := (maclaurin_sin_cos_alternating 4).2 w hw
      rw [sinMaclaurinPoly_def] at hs4 hs5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hs4 hs5
      norm_num [Nat.factorial] at hs4 hs5 ⊢
      have hlow : 1 - w ^ 2 / 6 + w ^ 4 / 120 - w ^ 6 / 5040 ≤ Real.sin w / w :=
        (le_div_iff₀ hw_pos).mpr (by nlinarith)
      have hupp : Real.sin w / w ≤ 1 - w ^ 2 / 6 + w ^ 4 / 120 - w ^ 6 / 5040 + w ^ 8 / 362880 :=
        (div_le_iff₀ hw_pos).mpr (by nlinarith)
      have hw8 : w ^ 8 ≤ ε ^ 8 := pow_le_pow_left₀ hw hlt.le 8
      rw [abs_of_nonneg (by linarith)]; linarith

/-- Global uniform Taylor approximation bound for $\alpha_2^\ast$: for $\varepsilon > 0$ and all
$w \in \mathbb{R}$, $|\alpha_2(w) - \alpha_2^\ast(w, \varepsilon)| \le \varepsilon^3 / 8!$. -/
theorem abs_rodriguesAlpha2_sub_rodriguesAlpha2Reg_le {w ε : ℝ} (hε : 0 < ε) :
    |rodriguesAlpha2 w - rodriguesAlpha2Reg w ε| ≤ ε ^ 3 / (8)! := by
  have hrhs : 0 ≤ ε ^ 3 / ((8)! : ℝ) := by positivity
  rcases le_or_gt ε (w ^ 2) with hge | hlt
  · rw [rodriguesAlpha2Reg_eq_rodriguesAlpha2 hε hge, sub_self, abs_zero]; exact hrhs
  · by_cases hw0 : w = 0
    · subst hw0; rw [rodriguesAlpha2_zero, rodriguesAlpha2Reg_zero hε, sub_self, abs_zero]
      exact hrhs
    · have hu_pos : 0 < |w| := abs_pos.mpr hw0
      have hu2_pos : 0 < w ^ 2 := sq_pos_of_ne_zero hw0
      rw [rodriguesAlpha2_of_ne_zero hw0, rodriguesAlpha2Reg_of_lt hlt, abs_sub_comm]
      have hc4 := (maclaurin_sin_cos_alternating 3).1 |w| hu_pos.le
      have hc5 := (maclaurin_sin_cos_alternating 4).1 |w| hu_pos.le
      have hpow : ∀ k : ℕ, |w| ^ (2 * k) = w ^ (2 * k) := fun k ↦ by rw [pow_mul, pow_mul, sq_abs]
      rw [cosMaclaurinPoly_def] at hc4 hc5
      simp_rw [hpow, Real.cos_abs] at hc4 hc5
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add] at hc4 hc5
      norm_num [Nat.factorial] at hc4 hc5 ⊢
      have hlow : (1 - Real.cos w) / w ^ 2 ≤ 1 / 2 - w ^ 2 / 24 + w ^ 4 / 720 :=
        (div_le_iff₀ hu2_pos).mpr (by nlinarith)
      have hupp : 1 / 2 - w ^ 2 / 24 + w ^ 4 / 720 - (w ^ 2) ^ 3 / 40320 ≤
          (1 - Real.cos w) / w ^ 2 := (le_div_iff₀ hu2_pos).mpr (by nlinarith)
      have hw6 : (w ^ 2) ^ 3 ≤ ε ^ 3 := pow_le_pow_left₀ (sq_nonneg w) hlt.le 3
      rw [abs_of_nonneg (by linarith)]; linarith

/-- Submultiplicativity of the Euclidean cross product:
$\|\bm{u} \times \bm{v}\| \le \|\bm{u}\| \|\bm{v}\|$. -/
theorem norm_crossVec_le (u v : EuclideanSpace ℝ (Fin 3)) : ‖crossVec u v‖ ≤ ‖u‖ * ‖v‖ := by
  have hsq : ‖crossVec u v‖ ^ 2 ≤ (‖u‖ * ‖v‖) ^ 2 := by
    have hlag := norm_crossVec_sq_add_inner_sq u v
    nlinarith [sq_nonneg ⟪u, v⟫_ℝ]
  exact (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (norm_nonneg _) (norm_nonneg _))).mp hsq

/-- Operator-action norm bound for an axial matrix:
$\|\bm{\Omega}_{[\bm{w}]} \bm{m}\| \le \|\bm{w}\| \|\bm{m}\|$. -/
theorem norm_toEuclideanLin_axialMatrix_le (w m : EuclideanSpace ℝ (Fin 3)) :
    ‖(axialMatrix w).toEuclideanLin m‖ ≤ ‖w‖ * ‖m‖ := by
  rw [toEuclideanLin_axialMatrix]; exact norm_crossVec_le w m

/-- Operator-action norm bound for the square of an axial matrix:
$\|\bm{\Omega}_{[\bm{w}]}^2 \bm{m}\| \le \|\bm{w}\|^2 \|\bm{m}\|$. -/
theorem norm_toEuclideanLin_axialMatrix_sq_le (w m : EuclideanSpace ℝ (Fin 3)) :
    ‖((axialMatrix w) ^ 2).toEuclideanLin m‖ ≤ ‖w‖ ^ 2 * ‖m‖ := by
  rw [sq, toEuclideanLin_mul_apply]
  calc
    ‖(axialMatrix w).toEuclideanLin ((axialMatrix w).toEuclideanLin m)‖
        ≤ ‖w‖ * ‖(axialMatrix w).toEuclideanLin m‖ := norm_toEuclideanLin_axialMatrix_le w _
    _ ≤ ‖w‖ * (‖w‖ * ‖m‖) := mul_le_mul_of_nonneg_left (norm_toEuclideanLin_axialMatrix_le w m)
          (norm_nonneg w)
    _ = ‖w‖ ^ 2 * ‖m‖ := by ring

/-- Uniform matrix-action approximation error bound for the Taylor-regularized exponential: for
all $\varepsilon > 0$ and $\bm{w}, \bm{m} \in \mathbb{R}^3$,
$\|\bigl(\exp(\bm{\Omega}_{[\bm{w}]}) - \exp^\ast(\bm{\Omega}_{[\bm{w}]}, \varepsilon)\bigr)
\bm{m}\|
\le \bigl(\frac{\varepsilon^8}{9!} \|\bm{w}\| +
  \frac{\varepsilon^3}{8!} \|\bm{w}\|^2\bigr) \|\bm{m}\|$. -/
theorem norm_toEuclideanLin_exp_sub_regularizedExpAxial_le {ε : ℝ} (hε : 0 < ε)
    (w m : EuclideanSpace ℝ (Fin 3)) :
    ‖(NormedSpace.exp (axialMatrix w) - regularizedExpAxial ε w).toEuclideanLin m‖ ≤
      (ε ^ 8 / (9)! * ‖w‖ + ε ^ 3 / (8)! * ‖w‖ ^ 2) * ‖m‖ := by
  have hdiff : NormedSpace.exp (axialMatrix w) - regularizedExpAxial ε w =
      (rodriguesAlpha1 ‖w‖ - rodriguesAlpha1Reg ‖w‖ ε) • axialMatrix w +
        (rodriguesAlpha2 ‖w‖ - rodriguesAlpha2Reg ‖w‖ ε) • (axialMatrix w) ^ 2 := by
    rw [exp_axialMatrix, regularizedExpAxial_def]; simp only [sub_smul]; abel
  rw [hdiff, map_add, LinearMap.add_apply, map_smul, map_smul, LinearMap.smul_apply,
    LinearMap.smul_apply]
  have h1 : |rodriguesAlpha1 ‖w‖ - rodriguesAlpha1Reg ‖w‖ ε| * ‖(axialMatrix w).toEuclideanLin m‖ ≤
      ε ^ 8 / ((9)! : ℝ) * (‖w‖ * ‖m‖) :=
    mul_le_mul (abs_rodriguesAlpha1_sub_rodriguesAlpha1Reg_le hε (norm_nonneg w))
      (norm_toEuclideanLin_axialMatrix_le w m) (norm_nonneg _) (by positivity)
  have h2 :
      |rodriguesAlpha2 ‖w‖ - rodriguesAlpha2Reg ‖w‖ ε| *
          ‖((axialMatrix w) ^ 2).toEuclideanLin m‖ ≤
        ε ^ 3 / ((8)! : ℝ) * (‖w‖ ^ 2 * ‖m‖) :=
    mul_le_mul (abs_rodriguesAlpha2_sub_rodriguesAlpha2Reg_le hε)
      (norm_toEuclideanLin_axialMatrix_sq_le w m) (norm_nonneg _) (by positivity)
  calc
    ‖(rodriguesAlpha1 ‖w‖ - rodriguesAlpha1Reg ‖w‖ ε) • (axialMatrix w).toEuclideanLin m +
        (rodriguesAlpha2 ‖w‖ - rodriguesAlpha2Reg ‖w‖ ε) • ((axialMatrix w) ^ 2).toEuclideanLin m‖
        ≤ ‖(rodriguesAlpha1 ‖w‖ - rodriguesAlpha1Reg ‖w‖ ε) • (axialMatrix w).toEuclideanLin m‖ +
            ‖(rodriguesAlpha2 ‖w‖ - rodriguesAlpha2Reg ‖w‖ ε) •
              ((axialMatrix w) ^ 2).toEuclideanLin m‖ := norm_add_le _ _
    _ = |rodriguesAlpha1 ‖w‖ - rodriguesAlpha1Reg ‖w‖ ε| * ‖(axialMatrix w).toEuclideanLin m‖ +
          |rodriguesAlpha2 ‖w‖ - rodriguesAlpha2Reg ‖w‖ ε| *
            ‖((axialMatrix w) ^ 2).toEuclideanLin m‖ := by
          simp only [norm_smul, Real.norm_eq_abs]
    _ ≤ ε ^ 8 / ((9)! : ℝ) * (‖w‖ * ‖m‖) + ε ^ 3 / ((8)! : ℝ) * (‖w‖ ^ 2 * ‖m‖) :=
          add_le_add h1 h2
    _ = (ε ^ 8 / (9)! * ‖w‖ + ε ^ 3 / (8)! * ‖w‖ ^ 2) * ‖m‖ := by ring

end Papers.arxiv_2601_16122
