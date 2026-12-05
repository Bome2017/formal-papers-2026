module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xiao You Chen, Ali Reza Moghaddamfar,
   Kambiz Moghaddamfar, "Factorizations of Matrices With Recursive Entries and Related Topics",
   arXiv:2602.07175 (v1), https://arxiv.org/abs/2602.07175. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2602_07175.Basic
public import Papers.arxiv_2602_07175.Transforms

import Papers.arxiv_2602_07175.GroupActions
import Papers.arxiv_2602_07175.Toeplitz

/-!
# Unifying and Toeplitz Factorizations of Weighted Recurrence Matrices

This module formalizes Section 3 of Xiao You Chen, Ali Reza Moghaddamfar, and Kambiz Moghaddamfar,
*Factorizations of Matrices With Recursive Entries and Related Topics* (`arXiv:2602.07175v1`):
the unifying three-factor decomposition of weighted recurrence matrices
$P_{\alpha, \beta}^{[x, y, z]}$ via left and right multiplication by lower-triangular weighted
$7_{\lambda_s, \mu}$-matrices and their transposes, the recovery of classical Pascal, shifted
Delannoy, and Tan Mingshu weighted Toeplitz decompositions, the reduction to an unweighted
Toeplitz core when $y + x z \neq 0$, and the worked geometric examples together with their
explicit $3 \times 3$ matrix decompositions and determinant evaluation.

All declarations are formulated in `namespace Papers.arxiv_2602_07175` over an arbitrary field
`K` (with `[CharZero K]` where the factor $2 a b$ must remain nonzero whenever $a b \neq 0$), so
every result specializes directly to `ℂ` with zero extra typeclass assumptions.

## Main declarations

- **Unifying three-factor decomposition**:
  - `weightedRecMatrix_seven_mul_transformed`: intermediate left-multiplication step evaluating
    $P_{\lambda_s, \mu}^{[0, r, s]} \cdot
    P_{\rho, \sigma}^{[(x - w)/v, (y + x s + z w - s w)/(r v), (z - s)/r]}$.
  - `weightedRecMatrix_unifying_factorization`: general decomposition of
    $P_{\alpha, \beta}^{[x, y, z]}$ for $r v \neq 0$ and $\alpha_0 = \beta_0$.
- **Specializations to known decompositions**:
  - `weightedRecMatrix_one_y_one_factorization`: shifted-Delannoy $[1, y, 1]$ decomposition
    with alternating binomial transforms $\hat{\alpha}, \hat{\beta}$.
  - `weightedRecMatrix_pascal_gen_factorization`: Moghaddamfar–Pooya generalized Pascal
    $[1, 0, 1]$ decomposition.
  - `weightedRecMatrix_pascal_cholesky`: Edelman–Strong Cholesky decomposition of the classical
    Pascal matrix $P_{\lambda_1, \lambda_1}^{[1, 0, 1]}$.
  - `weightedRecMatrix_tan_factorization`: Tan Mingshu weighted Toeplitz decomposition when
    $x z \neq 0$.
- **Simple (unweighted) Toeplitz decomposition**:
  - `weightedRecMatrix_simple_toeplitz_factorization`: decomposition
    $P_{\alpha, \beta}^{[x, y, z]} = P_{\lambda_z, \mu}^{[0, 1, z]} \cdot
    P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]} \cdot
    (P_{\lambda_x, \mu}^{[0, y + x z, x]})^t$ when $y + x z \neq 0$ and $\alpha_0 = \beta_0$.
- **Worked geometric examples and $3 \times 3$ evaluations**:
  - `weightedRecMatrix_example1_factorization`, `weightedRecMatrix_example1_toeplitz_eq_one`,
    `det_weightedRecMatrix_example1`: simple-Toeplitz decomposition, identity core, and
    determinant $(2 a b)^{\binom{n}{2}}$ of $P_{\lambda_a, \lambda_b}^{[b, a b, a]}$ for
    $a b \neq 0$ in characteristic zero.
  - `weightedRecMatrix_seven_one_fin_three`, `weightedRecMatrix_example1_right_fin_three`,
    `weightedRecMatrix_example1_fin_three`, `weightedRecMatrix_example1_fin_three_factorization`:
    explicit $3 \times 3$ matrix evaluations and product identity for
    $P_{\lambda_a, \lambda_b}^{[b, a b, a]}(3)$.
  - `weightedRecMatrix_example2_factorization`, `weightedRecMatrix_example2_toeplitz_eq_ones`,
    `weightedRecMatrix_example2_apply`: simple-Toeplitz decomposition, all-ones core, and entry
    formula $(a + 1)^{i + j}$ for $P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}$.
  - `weightedRecMatrix_example2_fin_three`, `weightedRecMatrix_example2_toeplitz_fin_three`,
    `weightedRecMatrix_example2_fin_three_factorization`: explicit $3 \times 3$ matrix
    evaluations and product identity for
    $P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(3)$.

## Source correspondence

- Section 3 (`Factorizations_of_Matrices.tex`, lines 219–257):
  - Intermediate left-product identity (line 245): `weightedRecMatrix_seven_mul_transformed`.
  - Unifying factorization theorem (`\label{mainth}`, lines 219–229):
    `weightedRecMatrix_unifying_factorization`.
- Section 3 (`Factorizations_of_Matrices.tex`, lines 259–295):
  - Generalized Pascal decomposition (lines 260–269): `weightedRecMatrix_pascal_gen_factorization`.
  - Classical Pascal Cholesky decomposition (lines 270–275): `weightedRecMatrix_pascal_cholesky`.
  - Parameter $[1, y, 1]$ specialization (lines 276–285):
    `weightedRecMatrix_one_y_one_factorization`.
  - Tan Mingshu weighted Toeplitz decomposition (lines 286–294):
    `weightedRecMatrix_tan_factorization`.
- Section 3 (`Factorizations_of_Matrices.tex`, lines 298–311):
  - Unweighted Toeplitz factorization: `weightedRecMatrix_simple_toeplitz_factorization`.
- Section 3 (`Factorizations_of_Matrices.tex`, lines 313–344, first worked example):
  - General-order decomposition, identity Toeplitz factor, and determinant:
    `weightedRecMatrix_example1_factorization`, `weightedRecMatrix_example1_toeplitz_eq_one`,
    `det_weightedRecMatrix_example1`.
  - Explicit $n = 3$ evaluation and decomposition (lines 318–341):
    `weightedRecMatrix_seven_one_fin_three`, `weightedRecMatrix_example1_right_fin_three`,
    `weightedRecMatrix_example1_fin_three`, `weightedRecMatrix_example1_fin_three_factorization`.
- Section 3 (`Factorizations_of_Matrices.tex`, lines 346–374, second worked example):
  - General-order decomposition, all-ones Toeplitz factor, and closed-form entries:
    `weightedRecMatrix_example2_factorization`, `weightedRecMatrix_example2_toeplitz_eq_ones`,
    `weightedRecMatrix_example2_apply`.
  - Explicit $n = 3$ evaluation and decomposition (lines 350–373):
    `weightedRecMatrix_example2_fin_three`, `weightedRecMatrix_example2_toeplitz_fin_three`,
    `weightedRecMatrix_example2_fin_three_factorization`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2602_07175

open Matrix

/-! ### 1. Unifying factorization and literature specializations -/

section UnifyingFactorization

variable {K : Type*} [Field K]

/-- Left-multiplying the transformed weighted recurrence matrix by $P_{\lambda_s, \mu}^{[0, r, s]}$
when `r ≠ 0` and `v ≠ 0` restores the first column `α` and simplifies the recurrence weights to
`((x - w) / v, (y + z * w) / v, z)`. -/
theorem weightedRecMatrix_seven_mul_transformed (n : ℕ) {r v : K} (hr : r ≠ 0) (hv : v ≠ 0)
    (s w x y z : K) {α β : ℕ → K} (hαβ : α 0 = β 0) :
    weightedRecMatrix n 0 r s (geomSeq s) unitSeq *
        weightedRecMatrix n ((x - w) / v) ((y + x * s + z * w - s * w) / (r * v)) ((z - s) / r)
          (transformedSeq r s α) (transformedSeq v w β) =
      weightedRecMatrix n ((x - w) / v) ((y + z * w) / v) z α (transformedSeq v w β) := by
  have h0 : transformedSeq r s α 0 = transformedSeq v w β 0 := by simp [hαβ]
  rw [weightedRecMatrix_seven_geom_mul_weightedRecMatrix n r s ((x - w) / v)
    ((y + x * s + z * w - s * w) / (r * v)) ((z - s) / r) h0,
    binomTransform_transformedSeq hr s α]
  have hy_eq :
      r * ((y + x * s + z * w - s * w) / (r * v)) - s * ((x - w) / v) = (y + z * w) / v := by
    rw [eq_div_iff hv]
    calc
      (r * ((y + x * s + z * w - s * w) / (r * v)) - s * ((x - w) / v)) * v
        = (y + x * s + z * w - s * w) / (r * v) * (r * v) - s * ((x - w) / v * v) := by ring
      _ = (y + x * s + z * w - s * w) - s * (x - w) := by
        rw [div_mul_cancel₀ _ (mul_ne_zero hr hv), div_mul_cancel₀ _ hv]
      _ = y + z * w := by ring
  have hz_eq : r * ((z - s) / r) + s = z := by
    rw [mul_div_cancel₀ _ hr, sub_add_cancel]
  rw [hy_eq, hz_eq]

/-- Unifying three-factor decomposition of an $n \times n$ weighted recurrence matrix
$P_{\alpha, \beta}^{[x, y, z]}$ with `α 0 = β 0` whenever `r * v ≠ 0`. -/
theorem weightedRecMatrix_unifying_factorization (n : ℕ) {r s v w x y z : K} (hrv : r * v ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    weightedRecMatrix n x y z α β =
      weightedRecMatrix n 0 r s (geomSeq s) unitSeq *
        weightedRecMatrix n ((x - w) / v) ((y + x * s + z * w - s * w) / (r * v)) ((z - s) / r)
          (transformedSeq r s α) (transformedSeq v w β) *
        (weightedRecMatrix n 0 v w (geomSeq w) unitSeq)ᵀ := by
  have hr : r ≠ 0 := left_ne_zero_of_mul hrv
  have hv : v ≠ 0 := right_ne_zero_of_mul hrv
  have h0 : α 0 = transformedSeq v w β 0 := by simp [hαβ]
  rw [weightedRecMatrix_seven_mul_transformed n hr hv s w x y z hαβ,
    weightedRecMatrix_mul_seven_geom_transpose n v w ((x - w) / v) ((y + z * w) / v) z h0,
    binomTransform_transformedSeq hv w β]
  have hx_eq : v * ((x - w) / v) + w = x := by
    rw [mul_div_cancel₀ _ hv, sub_add_cancel]
  have hy_eq : v * ((y + z * w) / v) - w * z = y := by
    rw [mul_div_cancel₀ _ hv]
    ring
  rw [hx_eq, hy_eq]

/-- Three-factor decomposition of $P_{\alpha, \beta}^{[1, y, 1]}(n)$ into lower- and
upper-triangular Pascal factors around the weighted Toeplitz matrix
$P_{\hat{\alpha}, \hat{\beta}}^{[0, y + 1, 0]}(n)$ when `α 0 = β 0`. -/
theorem weightedRecMatrix_one_y_one_factorization (n : ℕ) (y : K) {α β : ℕ → K}
    (hαβ : α 0 = β 0) :
    weightedRecMatrix n 1 y 1 α β =
      weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq *
        weightedRecMatrix n 0 (y + 1) 0 (binomialHat α) (binomialHat β) *
        (weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq)ᵀ := by
  have h1 : (1 : K) * 1 ≠ 0 := mul_ne_zero one_ne_zero one_ne_zero
  have h := weightedRecMatrix_unifying_factorization n (r := 1) (s := 1) (v := 1) (w := 1)
    (x := 1) (y := y) (z := 1) h1 hαβ
  rw [transformedSeq_one_one, transformedSeq_one_one] at h
  have hmid : (y + 1 * 1 + 1 * 1 - 1 * 1) / ((1 : K) * 1) = y + 1 := by ring
  simpa [hmid] using h

/-- Three-factor decomposition of the generalized Pascal matrix $P_{\alpha, \beta}^{[1, 0, 1]}(n)$
around the unweighted Toeplitz matrix $P_{\hat{\alpha}, \hat{\beta}}^{[0, 1, 0]}(n)$ when
`α 0 = β 0`. -/
theorem weightedRecMatrix_pascal_gen_factorization (n : ℕ) {α β : ℕ → K} (hαβ : α 0 = β 0) :
    weightedRecMatrix n 1 0 1 α β =
      weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq *
        weightedRecMatrix n 0 1 0 (binomialHat α) (binomialHat β) *
        (weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq)ᵀ := by
  simpa using weightedRecMatrix_one_y_one_factorization n (0 : K) hαβ

/-- Cholesky-type factorization of the $n \times n$ classical Pascal matrix with constant-one
boundary sequences as $P_{\lambda_1, \mu}^{[0, 1, 1]}(n) (P_{\lambda_1, \mu}^{[0, 1, 1]}(n))^t$. -/
theorem weightedRecMatrix_pascal_cholesky (n : ℕ) :
    weightedRecMatrix n (1 : K) 0 1 (fun _ ↦ 1) (fun _ ↦ 1) =
      weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq *
        (weightedRecMatrix n 0 1 1 (geomSeq 1) unitSeq)ᵀ := by
  have hhat : binomialHat (fun _ : ℕ ↦ (1 : K)) = unitSeq := by
    ext i
    rw [binomialHat_const_one]
    cases i <;> simp
  rw [weightedRecMatrix_pascal_gen_factorization n rfl, hhat,
    weightedRecMatrix_zero_one_zero_unitSeq, mul_one]

/-- Weighted Toeplitz factorization of $P_{\alpha, \beta}^{[x, y, z]}(n)$ when `x * z ≠ 0` and
`α 0 = β 0`, obtained by specializing the unifying parameters to `r = s = z` and `v = w = x`. -/
theorem weightedRecMatrix_tan_factorization (n : ℕ) {x y z : K} (hxz : x * z ≠ 0)
    {α β : ℕ → K} (hαβ : α 0 = β 0) :
    weightedRecMatrix n x y z α β =
      weightedRecMatrix n 0 z z (geomSeq z) unitSeq *
        weightedRecMatrix n 0 (1 + y / (x * z)) 0 (transformedSeq z z α) (transformedSeq x x β) *
        (weightedRecMatrix n 0 x x (geomSeq x) unitSeq)ᵀ := by
  have hzx : z * x ≠ 0 := by rwa [mul_comm]
  have h := weightedRecMatrix_unifying_factorization n (r := z) (s := z) (v := x) (w := x)
    (x := x) (y := y) (z := z) hzx hαβ
  have hmid : (y + x * z + z * x - z * x) / (z * x) = 1 + y / (x * z) := by
    have hnum : y + x * z + z * x - z * x = x * z + y := by ring
    rw [hnum, mul_comm z x, add_div, div_self hxz]
  rw [sub_self, zero_div, sub_self, zero_div, hmid] at h
  exact h

/-! ### 2. Simple (unweighted) Toeplitz factorization -/

/-- Unweighted Toeplitz factorization of $P_{\alpha, \beta}^{[x, y, z]}(n)$ into
$P_{\lambda_z, \mu}^{[0, 1, z]}(n) \cdot P_{\widetilde{\alpha}, \widetilde{\beta}}^{[0, 1, 0]}(n)
\cdot (P_{\lambda_x, \mu}^{[0, y + x z, x]}(n))^t$ whenever `y + x * z ≠ 0` and `α 0 = β 0`. -/
theorem weightedRecMatrix_simple_toeplitz_factorization (n : ℕ) {x y z : K}
    (hy : y + x * z ≠ 0) {α β : ℕ → K} (hαβ : α 0 = β 0) :
    weightedRecMatrix n x y z α β =
      weightedRecMatrix n 0 1 z (geomSeq z) unitSeq *
        weightedRecMatrix n 0 1 0 (tildeAlpha z α) (tildeBeta x y z β) *
        (weightedRecMatrix n 0 (y + x * z) x (geomSeq x) unitSeq)ᵀ := by
  have hrv : (1 : K) * (y + x * z) ≠ 0 := by simpa using hy
  have h := weightedRecMatrix_unifying_factorization n (r := 1) (s := z) (v := y + x * z) (w := x)
    (x := x) (y := y) (z := z) hrv hαβ
  rw [← tildeAlpha_eq_transformedSeq, ← tildeBeta_eq_transformedSeq] at h
  have hmid : (y + x * z + z * x - z * x) / ((1 : K) * (y + x * z)) = 1 := by
    have hnum : y + x * z + z * x - z * x = y + x * z := by ring
    rw [hnum, one_mul, div_self hy]
  rw [sub_self, zero_div, sub_self, zero_div, hmid] at h
  exact h

end UnifyingFactorization

/-! ### 3. Worked geometric examples and $3 \times 3$ matrix evaluations -/

section Example1CharZero

variable {K : Type*} [Field K] [CharZero K]

/-- Unweighted Toeplitz factorization of $P_{\lambda_a, \lambda_b}^{[b, a b, a]}(n)$ over a
characteristic-zero field when `a * b ≠ 0`. -/
theorem weightedRecMatrix_example1_factorization (n : ℕ) {a b : K} (hab : a * b ≠ 0) :
    weightedRecMatrix n b (a * b) a (geomSeq a) (geomSeq b) =
      weightedRecMatrix n 0 1 a (geomSeq a) unitSeq *
        weightedRecMatrix n 0 1 0 (tildeAlpha a (geomSeq a)) (tildeBeta b (a * b) a (geomSeq b)) *
        (weightedRecMatrix n 0 (2 * a * b) b (geomSeq b) unitSeq)ᵀ := by
  have hsum : a * b + b * a = 2 * a * b := by ring
  have hy : a * b + b * a ≠ 0 := by
    rw [hsum, mul_assoc]
    exact mul_ne_zero two_ne_zero hab
  have h := weightedRecMatrix_simple_toeplitz_factorization n hy
    (by simp : geomSeq a 0 = geomSeq b 0)
  rwa [hsum] at h

/-- For $P_{\lambda_a, \lambda_b}^{[b, a b, a]}(n)$ with `a * b ≠ 0` in characteristic zero, the
central unweighted Toeplitz factor reduces to the $n \times n$ identity matrix. -/
theorem weightedRecMatrix_example1_toeplitz_eq_one (n : ℕ) {a b : K} (hab : a * b ≠ 0) :
    weightedRecMatrix n 0 1 0 (tildeAlpha a (geomSeq a)) (tildeBeta b (a * b) a (geomSeq b)) =
      1 := by
  have hy : a * b + b * a ≠ 0 := by
    have hsum : a * b + b * a = 2 * (a * b) := by ring
    rw [hsum]
    exact mul_ne_zero two_ne_zero hab
  have hα : tildeAlpha a (geomSeq a) = unitSeq := by
    have hg : geomSeq a = fun k ↦ (1 : K) * a ^ k := by ext k; simp
    ext i
    rw [hg, tildeAlpha_mul_pow]
    cases i <;> simp
  have hβ : tildeBeta b (a * b) a (geomSeq b) = unitSeq := by
    have hg : geomSeq b = fun k ↦ (1 : K) * b ^ k := by ext k; simp
    ext j
    rw [hg, tildeBeta_mul_pow hy]
    cases j <;> simp
  rw [hα, hβ, weightedRecMatrix_zero_one_zero_unitSeq]

/-- In characteristic zero with `a * b ≠ 0`, the determinant of
$P_{\lambda_a, \lambda_b}^{[b, a b, a]}(n)$ equals $(2 a b)^{\binom{n}{2}}$. -/
theorem det_weightedRecMatrix_example1 (n : ℕ) {a b : K} (hab : a * b ≠ 0) :
    (weightedRecMatrix n b (a * b) a (geomSeq a) (geomSeq b)).det = (2 * a * b) ^ n.choose 2 := by
  rw [weightedRecMatrix_example1_factorization n hab,
    weightedRecMatrix_example1_toeplitz_eq_one n hab, mul_one, det_mul, det_transpose,
    det_weightedRecMatrix_seven_geom, det_weightedRecMatrix_seven_geom, one_pow, one_mul]

end Example1CharZero

private lemma ext_fin_three {α : Type*} {M N : Matrix (Fin 3) (Fin 3) α}
    (h00 : M 0 0 = N 0 0) (h01 : M 0 1 = N 0 1) (h02 : M 0 2 = N 0 2)
    (h10 : M 1 0 = N 1 0) (h11 : M 1 1 = N 1 1) (h12 : M 1 2 = N 1 2)
    (h20 : M 2 0 = N 2 0) (h21 : M 2 1 = N 2 1) (h22 : M 2 2 = N 2 2) :
    M = N := by
  ext i j
  fin_cases i <;> fin_cases j
  · exact h00
  · exact h01
  · exact h02
  · exact h10
  · exact h11
  · exact h12
  · exact h20
  · exact h21
  · exact h22

section ExamplesGeneral

variable {K : Type*} [Field K]

private lemma weightedRecMatrix_example1_eq_mul_transpose (n : ℕ) (a b : K) :
    weightedRecMatrix n b (a * b) a (geomSeq a) (geomSeq b) =
      weightedRecMatrix n 0 1 a (geomSeq a) unitSeq * 1 *
        (weightedRecMatrix n 0 (2 * a * b) b (geomSeq b) unitSeq)ᵀ := by
  have hbin : binomTransform (2 * a * b) b unitSeq = geomSeq b := by
    ext i
    rw [binomTransform_apply, Finset.sum_eq_single 0]
    · simp
    · intro k _ hk0
      rw [unitSeq_ne_zero hk0, mul_zero]
    · simp
  rw [mul_one, weightedRecMatrix_mul_seven_geom_transpose n (2 * a * b) b 0 1 a (by simp), hbin]
  congr 1
  · ring
  · ring

private lemma weightedRecMatrix_seven_fin_three (y z : K) :
    weightedRecMatrix 3 0 y z (geomSeq z) unitSeq =
      Matrix.of ![![1, 0, 0], ![z, y, 0], ![z ^ 2, 2 * y * z, y ^ 2]] := by
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [weightedRecMatrix_seven_geom_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      Nat.choose, Nat.sub_zero, Nat.sub_self, Nat.reduceSub, Nat.cast_zero, Nat.cast_one,
      pow_zero, pow_one, of_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons,
      head_cons] <;>
    ring

/-- Explicit $3 \times 3$ matrix form of $P_{\lambda_a, \mu}^{[0, 1, a]}(3)$. -/
theorem weightedRecMatrix_seven_one_fin_three (a : K) :
    weightedRecMatrix 3 0 1 a (geomSeq a) unitSeq =
      Matrix.of ![![1, 0, 0], ![a, 1, 0], ![a ^ 2, 2 * a, 1]] := by
  rw [weightedRecMatrix_seven_fin_three]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Explicit $3 \times 3$ matrix form of $P_{\lambda_b, \mu}^{[0, 2 a b, b]}(3)$. -/
theorem weightedRecMatrix_example1_right_fin_three (a b : K) :
    weightedRecMatrix 3 0 (2 * a * b) b (geomSeq b) unitSeq =
      Matrix.of ![![1, 0, 0], ![b, 2 * a * b, 0],
        ![b ^ 2, 4 * a * b ^ 2, 4 * a ^ 2 * b ^ 2]] := by
  rw [weightedRecMatrix_seven_fin_three]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [of_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] <;>
    ring

/-- Explicit $3 \times 3$ matrix evaluation of $P_{\lambda_a, \lambda_b}^{[b, a b, a]}(3)$. -/
theorem weightedRecMatrix_example1_fin_three (a b : K) :
    weightedRecMatrix 3 b (a * b) a (geomSeq a) (geomSeq b) =
      Matrix.of ![![1, b, b ^ 2], ![a, 3 * a * b, 5 * a * b ^ 2],
        ![a ^ 2, 5 * a ^ 2 * b, 13 * a ^ 2 * b ^ 2]] := by
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [weightedRecMatrix_apply, Fin.val_zero, Fin.val_one, Fin.val_two,
      weightedRecInfinite_zero_col, weightedRecInfinite_zero_row_succ,
      weightedRecInfinite_succ_succ, geomSeq_apply, pow_zero, pow_one,
      of_apply, cons_val_zero, cons_val_one, cons_val_two, tail_cons, head_cons] <;>
    ring

/-- Explicit $3 \times 3$ matrix product decomposition of
$P_{\lambda_a, \lambda_b}^{[b, a b, a]}(3)$. -/
theorem weightedRecMatrix_example1_fin_three_factorization (a b : K) :
    Matrix.of ![![1, b, b ^ 2], ![a, 3 * a * b, 5 * a * b ^ 2],
        ![a ^ 2, 5 * a ^ 2 * b, 13 * a ^ 2 * b ^ 2]] =
      Matrix.of ![![1, 0, 0], ![a, 1, 0], ![a ^ 2, 2 * a, 1]] *
        (1 : Matrix (Fin 3) (Fin 3) K) *
        (Matrix.of ![![1, 0, 0], ![b, 2 * a * b, 0],
          ![b ^ 2, 4 * a * b ^ 2, 4 * a ^ 2 * b ^ 2]])ᵀ := by
  rw [← weightedRecMatrix_example1_fin_three, ← weightedRecMatrix_seven_one_fin_three,
    ← weightedRecMatrix_example1_right_fin_three]
  exact weightedRecMatrix_example1_eq_mul_transpose 3 a b

/-- Unweighted Toeplitz factorization of
$P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(n)$ as a symmetric congruence around its
transformed Toeplitz core. -/
theorem weightedRecMatrix_example2_factorization (n : ℕ) (a : K) :
    weightedRecMatrix n a (1 - a ^ 2) a (geomSeq (a + 1)) (geomSeq (a + 1)) =
      weightedRecMatrix n 0 1 a (geomSeq a) unitSeq *
        weightedRecMatrix n 0 1 0
          (tildeAlpha a (geomSeq (a + 1))) (tildeBeta a (1 - a ^ 2) a (geomSeq (a + 1))) *
        (weightedRecMatrix n 0 1 a (geomSeq a) unitSeq)ᵀ := by
  have hsum : 1 - a ^ 2 + a * a = 1 := by ring
  have hy : 1 - a ^ 2 + a * a ≠ 0 := by rw [hsum]; exact one_ne_zero
  have h := weightedRecMatrix_simple_toeplitz_factorization n hy
    (rfl : geomSeq (a + 1) 0 = geomSeq (a + 1) 0)
  rwa [hsum] at h

/-- For $P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(n)$, the central unweighted
Toeplitz factor is the $n \times n$ all-ones matrix. -/
theorem weightedRecMatrix_example2_toeplitz_eq_ones (n : ℕ) (a : K) :
    weightedRecMatrix n 0 1 0
        (tildeAlpha a (geomSeq (a + 1))) (tildeBeta a (1 - a ^ 2) a (geomSeq (a + 1))) =
      Matrix.of fun _ _ ↦ (1 : K) := by
  have hα : tildeAlpha a (geomSeq (a + 1)) = fun _ ↦ 1 := by
    rw [geomSeq_def]
    ext i
    exact tildeAlpha_add_one_pow a i
  have hβ : tildeBeta a (1 - a ^ 2) a (geomSeq (a + 1)) = fun _ ↦ 1 := by
    rw [geomSeq_def]
    ext j
    exact tildeBeta_add_one_pow a j
  rw [hα, hβ, weightedRecMatrix_toeplitz_const_one]

private lemma weightedRecInfinite_example2_apply (a : K) (i j : ℕ) :
    weightedRecInfinite a (1 - a ^ 2) a (geomSeq (a + 1)) (geomSeq (a + 1)) i j =
      (a + 1) ^ (i + j) := by
  induction i generalizing j with
  | zero =>
    cases j <;> simp
  | succ i ih_i =>
    induction j with
    | zero => simp
    | succ j ih_j =>
      rw [weightedRecInfinite_succ_succ, ih_j, ih_i j, ih_i (j + 1)]
      have h1 : i + 1 + j = i + j + 1 := by omega
      have h2 : i + (j + 1) = i + j + 1 := by omega
      have h3 : i + 1 + (j + 1) = i + j + 2 := by omega
      rw [h1, h2, h3, pow_add (a + 1) (i + j) 1, pow_add (a + 1) (i + j) 2]
      ring

/-- Every `(i, j)`-entry of $P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(n)$ equals
$(a + 1)^{i + j}$. -/
theorem weightedRecMatrix_example2_apply (n : ℕ) (a : K) (i j : Fin n) :
    weightedRecMatrix n a (1 - a ^ 2) a (geomSeq (a + 1)) (geomSeq (a + 1)) i j =
      (a + 1) ^ (i.1 + j.1) := by
  rw [weightedRecMatrix_apply]
  exact weightedRecInfinite_example2_apply a i.1 j.1

/-- Explicit $3 \times 3$ matrix evaluation of
$P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(3)$. -/
theorem weightedRecMatrix_example2_fin_three (a : K) :
    weightedRecMatrix 3 a (1 - a ^ 2) a (geomSeq (a + 1)) (geomSeq (a + 1)) =
      Matrix.of ![![1, a + 1, (a + 1) ^ 2],
        ![a + 1, (a + 1) ^ 2, (a + 1) ^ 3],
        ![(a + 1) ^ 2, (a + 1) ^ 3, (a + 1) ^ 4]] := by
  ext i j
  rw [weightedRecMatrix_example2_apply]
  fin_cases i <;> fin_cases j <;> simp

/-- Explicit $3 \times 3$ matrix evaluation of the central Toeplitz factor of
$P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(3)$. -/
theorem weightedRecMatrix_example2_toeplitz_fin_three (a : K) :
    weightedRecMatrix 3 0 1 0
        (tildeAlpha a (geomSeq (a + 1))) (tildeBeta a (1 - a ^ 2) a (geomSeq (a + 1))) =
      Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] := by
  rw [weightedRecMatrix_example2_toeplitz_eq_ones]
  refine ext_fin_three ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;> simp

/-- Explicit $3 \times 3$ matrix product decomposition of
$P_{\lambda_{a + 1}, \lambda_{a + 1}}^{[a, 1 - a^2, a]}(3)$. -/
theorem weightedRecMatrix_example2_fin_three_factorization (a : K) :
    Matrix.of ![![1, a + 1, (a + 1) ^ 2],
        ![a + 1, (a + 1) ^ 2, (a + 1) ^ 3],
        ![(a + 1) ^ 2, (a + 1) ^ 3, (a + 1) ^ 4]] =
      Matrix.of ![![1, 0, 0], ![a, 1, 0], ![a ^ 2, 2 * a, 1]] *
        Matrix.of ![![1, 1, 1], ![1, 1, 1], ![1, 1, 1]] *
        (Matrix.of ![![1, 0, 0], ![a, 1, 0], ![a ^ 2, 2 * a, 1]])ᵀ := by
  rw [← weightedRecMatrix_example2_fin_three, ← weightedRecMatrix_seven_one_fin_three,
    ← weightedRecMatrix_example2_toeplitz_fin_three a]
  exact weightedRecMatrix_example2_factorization 3 a

end ExamplesGeneral

end Papers.arxiv_2602_07175

end
