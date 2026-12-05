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

public import Papers.arxiv_2601_16122.CanonicalLLG
public import Mathlib.LinearAlgebra.Matrix.Adjugate
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic

/-!
# Principal Invariants, $3 \times 3$ Cayley-Hamilton Theorem, and Axial Matrix Powers

This module formalizes the $3 \times 3$ principal invariants $(I_1, I_2, I_3)$, cofactor matrix
$\mathrm{Cof}[\bm{A}] = \mathrm{adj}(\bm{A})^T$, characteristic polynomial
$\chi_{\bm{A}}(X) = X^3 - I_1(\bm{A}) X^2 + I_2(\bm{A}) X - I_3(\bm{A})$, Cayley-Hamilton
identity $\bm{A}^3 = I_3(\bm{A}) \bm{1} - I_2(\bm{A}) \bm{A} + I_1(\bm{A}) \bm{A}^2$, recursive
tensor-generator coefficients $\gamma_0^{(n)}, \gamma_1^{(n)}, \gamma_2^{(n)}$ for $\bm{A}^n$,
and their skew-symmetric and axial specializations (`arXiv:2601.16122v1`, §3, Eq. (27)–(35)),
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2601_16122.toEuclideanLin_one_apply`,
  `Papers.arxiv_2601_16122.toEuclideanLin_mul_apply`: helper identities for
  `Matrix.toEuclideanLin`.
* `Papers.arxiv_2601_16122.firstInvariant`, `Papers.arxiv_2601_16122.secondInvariant`,
  `Papers.arxiv_2601_16122.thirdInvariant`, `Papers.arxiv_2601_16122.cofactorMatrix_explicit`,
  `Papers.arxiv_2601_16122.secondInvariant_eq_trace_cofactorMatrix`.
* `Papers.arxiv_2601_16122.charpoly_fin_three`,
  `Papers.arxiv_2601_16122.pow_three_eq_invariants`,
  `Papers.arxiv_2601_16122.cayleyCoeffTriple`, `Papers.arxiv_2601_16122.cayleyCoeff0`,
  `Papers.arxiv_2601_16122.cayleyCoeff1`, `Papers.arxiv_2601_16122.cayleyCoeff2`,
  `Papers.arxiv_2601_16122.pow_eq_cayleyCoeff`.
* `Papers.arxiv_2601_16122.cofactorMatrix_of_transpose_eq_neg`,
  `Papers.arxiv_2601_16122.cofactorMatrix_axialMatrix`,
  `Papers.arxiv_2601_16122.axialMatrix_pow_three`,
  `Papers.arxiv_2601_16122.axialMatrix_pow_odd`,
  `Papers.arxiv_2601_16122.axialMatrix_pow_even`.

## Source correspondence

* `sec_magnetic_field_equations.tex` (lines 183–235):
  - Invariants, cofactors, Cayley-Hamilton, and tensor-generator powers :
    `firstInvariant`, `cofactorMatrix_explicit`, `secondInvariant`, `thirdInvariant`,
    `secondInvariant_eq_trace_cofactorMatrix`, `charpoly_fin_three`, `pow_three_eq_invariants`,
    `pow_eq_cayleyCoeff`, `cofactorMatrix_of_transpose_eq_neg`, `cofactorMatrix_axialMatrix`,
    `axialMatrix_pow_three`, `axialMatrix_pow_odd`, `axialMatrix_pow_two_mul_succ`,
    `axialMatrix_pow_even`.
-/

public section

noncomputable section

open scoped InnerProductSpace Matrix

namespace Papers.arxiv_2601_16122

/-! ### $3 \times 3$ Matrix Extensionality and Euclidean Linear Action Helpers -/

/-- Entrywise extensionality for $3 \times 3$ real matrices. -/
theorem matrix_fin_three_ext {A B : Matrix (Fin 3) (Fin 3) ℝ}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h02 : A 0 2 = B 0 2)
    (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) (h12 : A 1 2 = B 1 2)
    (h20 : A 2 0 = B 2 0) (h21 : A 2 1 = B 2 1) (h22 : A 2 2 = B 2 2) : A = B := by
  ext i j; fin_cases i <;> fin_cases j <;> assumption

/-- Action of the $3 \times 3$ identity matrix via `Matrix.toEuclideanLin`. -/
theorem toEuclideanLin_one_apply (v : EuclideanSpace ℝ (Fin 3)) :
    (1 : Matrix (Fin 3) (Fin 3) ℝ).toEuclideanLin v = v := by
  ext i; change ((1 : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ v.ofLp) i = v i; rw [Matrix.one_mulVec]

/-- Multiplicativity of `Matrix.toEuclideanLin` on $3 \times 3$ real matrices. -/
theorem toEuclideanLin_mul_apply (A B : Matrix (Fin 3) (Fin 3) ℝ)
    (v : EuclideanSpace ℝ (Fin 3)) :
    (A * B).toEuclideanLin v = A.toEuclideanLin (B.toEuclideanLin v) := by
  ext i; change ((A * B) *ᵥ v.ofLp) i = (A *ᵥ (B *ᵥ v.ofLp)) i; rw [Matrix.mulVec_mulVec]

/-! ### Principal Invariants, Cofactor Matrix, and $3 \times 3$ Cayley-Hamilton Representation -/

/-- First principal invariant $I_1(\bm{A}) = \mathrm{tr}(\bm{A})$ of a $3 \times 3$ real matrix. -/
def firstInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A.trace

/-- Definitional unfolding of `firstInvariant`. -/
theorem firstInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) : firstInvariant A = A.trace := by rfl

private lemma firstInvariant_eq_sum (A : Matrix (Fin 3) (Fin 3) ℝ) :
    firstInvariant A = A 0 0 + A 1 1 + A 2 2 := by
  rw [firstInvariant_def, Matrix.trace, Fin.sum_univ_three]; rfl

/-- Explicit $3 \times 3$ entrywise formula for `cofactorMatrix A`. -/
theorem cofactorMatrix_explicit (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cofactorMatrix A =
      Matrix.of
        ![![A 1 1 * A 2 2 - A 1 2 * A 2 1, A 1 2 * A 2 0 - A 1 0 * A 2 2,
            A 1 0 * A 2 1 - A 1 1 * A 2 0],
          ![A 0 2 * A 2 1 - A 0 1 * A 2 2, A 0 0 * A 2 2 - A 0 2 * A 2 0,
            A 0 1 * A 2 0 - A 0 0 * A 2 1],
          ![A 0 1 * A 1 2 - A 0 2 * A 1 1, A 0 2 * A 1 0 - A 0 0 * A 1 2,
            A 0 0 * A 1 1 - A 0 1 * A 1 0]] := by
  rw [cofactorMatrix_def, Matrix.adjugate_fin_three]
  exact matrix_fin_three_ext (by simp) (by simp; ring) (by simp) (by simp; ring) (by simp)
    (by simp; ring) (by simp) (by simp; ring) (by simp)

/-- Second principal invariant
$I_2(\bm{A}) = \frac{1}{2}\bigl((\mathrm{tr}\,\bm{A})^2 - \mathrm{tr}(\bm{A}^2)\bigr)$. -/
def secondInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace)

/-- Definitional unfolding of `secondInvariant`. -/
theorem secondInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariant A = (1 / 2 : ℝ) * (A.trace ^ 2 - (A ^ 2).trace) := by rfl

/-- Identity $I_2(\bm{A}) = \mathrm{tr}(\mathrm{Cof}[\bm{A}])$ for $3 \times 3$ real matrices. -/
theorem secondInvariant_eq_trace_cofactorMatrix (A : Matrix (Fin 3) (Fin 3) ℝ) :
    secondInvariant A = (cofactorMatrix A).trace := by
  rw [secondInvariant_def, sq (A : Matrix (Fin 3) (Fin 3) ℝ), cofactorMatrix_explicit]
  simp only [Matrix.trace, Fin.sum_univ_three, Matrix.diag_apply, Matrix.mul_apply, Matrix.of_apply,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
    Matrix.tail_cons]
  ring

/-- Third principal invariant $I_3(\bm{A}) = \det(\bm{A})$ of a $3 \times 3$ real matrix. -/
def thirdInvariant (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ := A.det

/-- Definitional unfolding of `thirdInvariant`. -/
theorem thirdInvariant_def (A : Matrix (Fin 3) (Fin 3) ℝ) : thirdInvariant A = A.det := by rfl

/-- Characteristic polynomial of a $3 \times 3$ real matrix in terms of its principal invariants:
$\chi_{\bm{A}}(X) = X^3 - I_1(\bm{A}) X^2 + I_2(\bm{A}) X - I_3(\bm{A})$. -/
theorem charpoly_fin_three (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A.charpoly =
      Polynomial.X ^ 3 - Polynomial.C (firstInvariant A) * Polynomial.X ^ 2 +
        Polynomial.C (secondInvariant A) * Polynomial.X - Polynomial.C (thirdInvariant A) := by
  rw [Matrix.charpoly, Matrix.det_fin_three, firstInvariant_eq_sum,
    secondInvariant_eq_trace_cofactorMatrix, cofactorMatrix_explicit, thirdInvariant_def,
    Matrix.det_fin_three]
  simp only [Matrix.charmatrix_apply, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_ne,
    Fin.isValue, ne_eq, Fin.reduceEq, not_false_eq_true, zero_sub, Matrix.trace,
    Fin.sum_univ_three, Matrix.diag_apply, Matrix.of_apply, Matrix.cons_val_zero,
    Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, map_add,
    map_sub, map_mul]
  ring

/-- The $3 \times 3$ Cayley-Hamilton identity:
$\bm{A}^3 = I_3(\bm{A}) \bm{1} - I_2(\bm{A}) \bm{A} + I_1(\bm{A}) \bm{A}^2$,
derived from `Matrix.aeval_self_charpoly` via `charpoly_fin_three`. -/
theorem pow_three_eq_invariants (A : Matrix (Fin 3) (Fin 3) ℝ) :
    A ^ 3 = thirdInvariant A • 1 - secondInvariant A • A + firstInvariant A • A ^ 2 := by
  have h := Matrix.aeval_self_charpoly A
  rw [charpoly_fin_three] at h
  simp only [map_sub, map_add, map_mul, map_pow, Polynomial.aeval_X, Polynomial.aeval_C,
    Algebra.smul_def, mul_one] at h ⊢
  rw [← sub_eq_zero, ← h]
  abel

/-- Recursive triple $(\gamma_0^{(n)}, \gamma_1^{(n)}, \gamma_2^{(n)})$ of scalar Cayley-Hamilton
tensor-generator coefficients expressing $\bm{A}^n$ in $\{\bm{1}, \bm{A}, \bm{A}^2\}$. -/
def cayleyCoeffTriple : ℕ → ℝ → ℝ → ℝ → ℝ × ℝ × ℝ
  | 0, _, _, _ => (1, 0, 0)
  | n + 1, I₁, I₂, I₃ =>
    let c := cayleyCoeffTriple n I₁ I₂ I₃
    (I₃ * c.2.2, c.1 - I₂ * c.2.2, c.2.1 + I₁ * c.2.2)

/-- Zeroth tensor-generator coefficient $\gamma_0^{(n)}(I_1, I_2, I_3)$ multiplying $\bm{1}$. -/
def cayleyCoeff0 (n : ℕ) (I₁ I₂ I₃ : ℝ) : ℝ := (cayleyCoeffTriple n I₁ I₂ I₃).1
/-- Definitional unfolding of `cayleyCoeff0`. -/
theorem cayleyCoeff0_def (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff0 n I₁ I₂ I₃ = (cayleyCoeffTriple n I₁ I₂ I₃).1 := by rfl

/-- First tensor-generator coefficient $\gamma_1^{(n)}(I_1, I_2, I_3)$ multiplying $\bm{A}$. -/
def cayleyCoeff1 (n : ℕ) (I₁ I₂ I₃ : ℝ) : ℝ := (cayleyCoeffTriple n I₁ I₂ I₃).2.1
/-- Definitional unfolding of `cayleyCoeff1`. -/
theorem cayleyCoeff1_def (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff1 n I₁ I₂ I₃ = (cayleyCoeffTriple n I₁ I₂ I₃).2.1 := by rfl

/-- Second tensor-generator coefficient $\gamma_2^{(n)}(I_1, I_2, I_3)$ multiplying $\bm{A}^2$. -/
def cayleyCoeff2 (n : ℕ) (I₁ I₂ I₃ : ℝ) : ℝ := (cayleyCoeffTriple n I₁ I₂ I₃).2.2
/-- Definitional unfolding of `cayleyCoeff2`. -/
theorem cayleyCoeff2_def (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff2 n I₁ I₂ I₃ = (cayleyCoeffTriple n I₁ I₂ I₃).2.2 := by rfl

/-- Base value $\gamma_0^{(0)} = 1$. -/
@[simp, grind =] theorem cayleyCoeff0_zero (I₁ I₂ I₃ : ℝ) : cayleyCoeff0 0 I₁ I₂ I₃ = 1 := by rfl

/-- Base value $\gamma_1^{(0)} = 0$. -/
@[simp, grind =] theorem cayleyCoeff1_zero (I₁ I₂ I₃ : ℝ) : cayleyCoeff1 0 I₁ I₂ I₃ = 0 := by rfl

/-- Base value $\gamma_2^{(0)} = 0$. -/
@[simp, grind =] theorem cayleyCoeff2_zero (I₁ I₂ I₃ : ℝ) : cayleyCoeff2 0 I₁ I₂ I₃ = 0 := by rfl

/-- Recurrence relation $\gamma_0^{(n+1)} = I_3 \, \gamma_2^{(n)}$. -/
@[simp, grind =] theorem cayleyCoeff0_succ (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff0 (n + 1) I₁ I₂ I₃ = I₃ * cayleyCoeff2 n I₁ I₂ I₃ := by rfl

/-- Recurrence relation $\gamma_1^{(n+1)} = \gamma_0^{(n)} - I_2 \, \gamma_2^{(n)}$. -/
@[simp, grind =] theorem cayleyCoeff1_succ (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff1 (n + 1) I₁ I₂ I₃ = cayleyCoeff0 n I₁ I₂ I₃ - I₂ * cayleyCoeff2 n I₁ I₂ I₃ := by
  rfl

/-- Recurrence relation $\gamma_2^{(n+1)} = \gamma_1^{(n)} + I_1 \, \gamma_2^{(n)}$. -/
@[simp, grind =] theorem cayleyCoeff2_succ (n : ℕ) (I₁ I₂ I₃ : ℝ) :
    cayleyCoeff2 (n + 1) I₁ I₂ I₃ = cayleyCoeff1 n I₁ I₂ I₃ + I₁ * cayleyCoeff2 n I₁ I₂ I₃ := by
  rfl

/-- General tensor-generator representation
$\bm{A}^n = \gamma_0^{(n)} \bm{1} + \gamma_1^{(n)} \bm{A} + \gamma_2^{(n)} \bm{A}^2$. -/
theorem pow_eq_cayleyCoeff (A : Matrix (Fin 3) (Fin 3) ℝ) (n : ℕ) :
    A ^ n =
      cayleyCoeff0 n (firstInvariant A) (secondInvariant A) (thirdInvariant A) • 1 +
        cayleyCoeff1 n (firstInvariant A) (secondInvariant A) (thirdInvariant A) • A +
        cayleyCoeff2 n (firstInvariant A) (secondInvariant A) (thirdInvariant A) • A ^ 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    set I₁ := firstInvariant A; set I₂ := secondInvariant A; set I₃ := thirdInvariant A
    calc
      A ^ (n + 1) = (cayleyCoeff0 n I₁ I₂ I₃ • 1 + cayleyCoeff1 n I₁ I₂ I₃ • A +
            cayleyCoeff2 n I₁ I₂ I₃ • A ^ 2) * A := by rw [pow_succ, ih]
      _ = cayleyCoeff0 n I₁ I₂ I₃ • A + cayleyCoeff1 n I₁ I₂ I₃ • A ^ 2 +
            cayleyCoeff2 n I₁ I₂ I₃ • A ^ 3 := by
            rw [Matrix.add_mul, Matrix.add_mul, Matrix.smul_mul, Matrix.smul_mul, Matrix.smul_mul,
              Matrix.one_mul, ← sq, ← pow_succ]
      _ = cayleyCoeff0 (n + 1) I₁ I₂ I₃ • 1 + cayleyCoeff1 (n + 1) I₁ I₂ I₃ • A +
            cayleyCoeff2 (n + 1) I₁ I₂ I₃ • A ^ 2 := by
            rw [pow_three_eq_invariants A, cayleyCoeff0_succ, cayleyCoeff1_succ, cayleyCoeff2_succ]
            module

/-! ### Specialization to Skew-Symmetric and Axial Matrices -/

/-- Every skew-symmetric $3 \times 3$ real matrix has zero trace. -/
theorem trace_eq_zero_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    A.trace = 0 := by
  have h := congrArg Matrix.trace hA; rw [Matrix.trace_transpose, Matrix.trace_neg] at h; linarith

/-- Every skew-symmetric $3 \times 3$ real matrix has zero determinant. -/
theorem det_eq_zero_of_transpose_eq_neg {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : Aᵀ = -A) :
    A.det = 0 := by
  have h := congrArg Matrix.det hA
  rw [Matrix.det_transpose, Matrix.det_neg, Fintype.card_fin] at h; linarith

private lemma eq_axialMatrix_of_transpose_eq_neg {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    W = axialMatrix (vec3 (W 2 1) (W 0 2) (W 1 0)) := by
  have hdiag : ∀ i : Fin 3, W i i = 0 := fun i ↦ by
    have hi := congrFun (congrFun hW i) i
    simp only [Matrix.transpose_apply, Matrix.neg_apply] at hi; linarith
  have hoff : ∀ i j : Fin 3, W i j = -W j i := fun i j ↦ by
    simpa only [Matrix.transpose_apply, Matrix.neg_apply] using congrFun (congrFun hW j) i
  exact matrix_fin_three_ext (by simp [hdiag 0]) (by simp [hoff 0 1]) (by simp) (by simp)
    (by simp [hdiag 1]) (by simp [hoff 1 2]) (by simp [hoff 2 0]) (by simp) (by simp [hdiag 2])

/-- Explicit cofactor matrix of any skew-symmetric $3 \times 3$ real matrix $\bm{W}^T = -\bm{W}$ in
terms of its off-diagonal entries $(W_{32}, W_{13}, W_{21})$, i.e. `(W 2 1, W 0 2, W 1 0)`. -/
theorem cofactorMatrix_of_transpose_eq_neg {W : Matrix (Fin 3) (Fin 3) ℝ} (hW : Wᵀ = -W) :
    cofactorMatrix W = Matrix.of
      ![![W 2 1 ^ 2, W 0 2 * W 2 1, W 1 0 * W 2 1], ![W 0 2 * W 2 1, W 0 2 ^ 2, W 0 2 * W 1 0],
        ![W 1 0 * W 2 1, W 0 2 * W 1 0, W 1 0 ^ 2]] := by
  conv_lhs => rw [eq_axialMatrix_of_transpose_eq_neg hW]
  rw [cofactorMatrix_explicit]
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [axialMatrix_zero_zero, axialMatrix_zero_one, axialMatrix_zero_two,
      axialMatrix_one_zero, axialMatrix_one_one, axialMatrix_one_two, axialMatrix_two_zero,
      axialMatrix_two_one, axialMatrix_two_two, vec3_zero_apply, vec3_one_apply, vec3_two_apply,
      Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      Matrix.head_cons, Matrix.tail_cons]; ring)

/-- The cofactor matrix of $\bm{\Omega}_{[\bm{w}]}$ equals $\bm{w} \otimes \bm{w}$. -/
theorem cofactorMatrix_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    cofactorMatrix (axialMatrix w) = outerMatrix w w := by
  rw [cofactorMatrix_explicit]
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    (simp only [axialMatrix_zero_zero, axialMatrix_zero_one, axialMatrix_zero_two,
      axialMatrix_one_zero, axialMatrix_one_one, axialMatrix_one_two, axialMatrix_two_zero,
      axialMatrix_two_one, axialMatrix_two_two, outerMatrix_apply, Matrix.of_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.head_cons,
      Matrix.tail_cons]; ring)

/-- Explicit $3 \times 3$ representation of $\mathrm{Cof}[\bm{\Omega}_{[\bm{w}]}]$ in terms of
$(w_1, w_2, w_3)$. -/
theorem cofactorMatrix_axialMatrix_explicit (w : EuclideanSpace ℝ (Fin 3)) :
    cofactorMatrix (axialMatrix w) = Matrix.of
      ![![w 0 ^ 2, w 0 * w 1, w 0 * w 2], ![w 1 * w 0, w 1 ^ 2, w 1 * w 2],
        ![w 2 * w 0, w 2 * w 1, w 2 ^ 2]] := by
  rw [cofactorMatrix_axialMatrix]
  refine matrix_fin_three_ext ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ <;>
    simp only [outerMatrix_apply, Matrix.of_apply, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, sq]

/-- Explicit $3 \times 3$ representation of $\mathrm{Cof}[\bm{W}]$ for
$\bm{W} = \bm{\Omega}_{[\bm{w}]}$ via off-diagonal entries $(W_{32}, W_{13}, W_{21})$. -/
theorem cofactorMatrix_axialMatrix_entries (w : EuclideanSpace ℝ (Fin 3)) :
    let W := axialMatrix w
    cofactorMatrix W = Matrix.of
      ![![W 2 1 ^ 2, W 0 2 * W 2 1, W 1 0 * W 2 1], ![W 0 2 * W 2 1, W 0 2 ^ 2, W 0 2 * W 1 0],
        ![W 1 0 * W 2 1, W 0 2 * W 1 0, W 1 0 ^ 2]] :=
  cofactorMatrix_of_transpose_eq_neg (transpose_axialMatrix w)

/-- First principal invariant of an axial matrix vanishes: $I_1(\bm{\Omega}_{[\bm{w}]}) = 0$. -/
@[simp, grind =] theorem firstInvariant_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    firstInvariant (axialMatrix w) = 0 := by rw [firstInvariant_def, trace_axialMatrix]

/-- Second principal invariant of an axial matrix equals $\langle \bm{w}, \bm{w} \rangle$. -/
theorem secondInvariant_axialMatrix_eq_inner (w : EuclideanSpace ℝ (Fin 3)) :
    secondInvariant (axialMatrix w) = ⟪w, w⟫_ℝ := by
  rw [secondInvariant_eq_trace_cofactorMatrix, cofactorMatrix_axialMatrix, trace_outerMatrix]

/-- Second principal invariant of an axial matrix equals $\|\bm{w}\|^2$. -/
@[simp, grind =] theorem secondInvariant_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    secondInvariant (axialMatrix w) = ‖w‖ ^ 2 := by
  rw [secondInvariant_axialMatrix_eq_inner, real_inner_self_eq_norm_sq]

/-- Determinant of any axial matrix vanishes: $\det(\bm{\Omega}_{[\bm{w}]}) = 0$. -/
@[simp, grind =] theorem det_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix w).det = 0 :=
  det_eq_zero_of_transpose_eq_neg (transpose_axialMatrix w)

/-- Third principal invariant of an axial matrix vanishes: $I_3(\bm{\Omega}_{[\bm{w}]}) = 0$. -/
@[simp, grind =] theorem thirdInvariant_axialMatrix (w : EuclideanSpace ℝ (Fin 3)) :
    thirdInvariant (axialMatrix w) = 0 := by rw [thirdInvariant_def, det_axialMatrix]

/-- Reduced Cayley-Hamilton relation
$\bm{\Omega}_{[\bm{w}]}^3 = -I_2(\bm{\Omega}_{[\bm{w}]}) \, \bm{\Omega}_{[\bm{w}]}$. -/
theorem axialMatrix_pow_three_eq_secondInvariant (w : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix w) ^ 3 = -secondInvariant (axialMatrix w) • axialMatrix w := by
  rw [pow_three_eq_invariants, firstInvariant_axialMatrix, thirdInvariant_axialMatrix,
    zero_smul, zero_smul, zero_sub, add_zero, neg_smul]

/-- Cube of an axial matrix:
$\bm{\Omega}_{[\bm{w}]}^3 = -\|\bm{w}\|^2 \, \bm{\Omega}_{[\bm{w}]}$. -/
theorem axialMatrix_pow_three (w : EuclideanSpace ℝ (Fin 3)) :
    (axialMatrix w) ^ 3 = -(‖w‖ ^ 2) • axialMatrix w := by
  rw [axialMatrix_pow_three_eq_secondInvariant, secondInvariant_axialMatrix, neg_smul]

/-- Odd powers of an axial matrix:
$\bm{\Omega}_{[\bm{w}]}^{2n+1} = (-\|\bm{w}\|^2)^n \, \bm{\Omega}_{[\bm{w}]}$ for all $n \ge 0$. -/
theorem axialMatrix_pow_odd (w : EuclideanSpace ℝ (Fin 3)) (n : ℕ) :
    (axialMatrix w) ^ (2 * n + 1) = (-(‖w‖ ^ 2)) ^ n • axialMatrix w := by
  induction n with
  | zero => simp
  | succ n ih =>
    calc
      (axialMatrix w) ^ (2 * (n + 1) + 1)
          = (axialMatrix w) ^ (2 * n + 1) * (axialMatrix w) ^ 2 := by
              rw [show 2 * (n + 1) + 1 = (2 * n + 1) + 2 by omega, pow_add]
      _ = (-(‖w‖ ^ 2)) ^ n • ((axialMatrix w) ^ 3) := by
            rw [ih, Matrix.smul_mul, ← pow_succ' (axialMatrix w) 2]
      _ = (-(‖w‖ ^ 2)) ^ (n + 1) • axialMatrix w := by
            rw [axialMatrix_pow_three, smul_smul, ← pow_succ]

/-- Positive even powers of an axial matrix indexed by $m + 1$:
$\bm{\Omega}_{[\bm{w}]}^{2(m+1)} = (-\|\bm{w}\|^2)^m \, \bm{\Omega}_{[\bm{w}]}^2$. -/
theorem axialMatrix_pow_two_mul_succ (w : EuclideanSpace ℝ (Fin 3)) (m : ℕ) :
    (axialMatrix w) ^ (2 * (m + 1)) = (-(‖w‖ ^ 2)) ^ m • (axialMatrix w) ^ 2 := by
  rw [show 2 * (m + 1) = (2 * m + 1) + 1 by omega, pow_succ, axialMatrix_pow_odd,
    Matrix.smul_mul, ← sq]

/-- Positive even powers of an axial matrix for $n \ge 1$:
$\bm{\Omega}_{[\bm{w}]}^{2n} = (-\|\bm{w}\|^2)^{n-1} \, \bm{\Omega}_{[\bm{w}]}^2$. -/
theorem axialMatrix_pow_even (w : EuclideanSpace ℝ (Fin 3)) {n : ℕ} (hn : 1 ≤ n) :
    (axialMatrix w) ^ (2 * n) = (-(‖w‖ ^ 2)) ^ (n - 1) • (axialMatrix w) ^ 2 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.pos_iff_ne_zero.mp hn)
  exact axialMatrix_pow_two_mul_succ w m

end Papers.arxiv_2601_16122
