module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Wannarut Rungrottheera,
   "Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications",
   arXiv:2601.17626 (v1), https://arxiv.org/abs/2601.17626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2601_17626.Defs

/-!
# Borderline Square Determinants of Homogeneous Polynomial Evaluation Matrices

This module formalizes Section 2.2 of Somphong Jitman and Wannarut Rungrottheera,
*Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications*
(`arXiv:2601.17626v1`), analyzing the borderline square regime $n = k + 1$ in which the
Vandermonde-diagonal factorization $A_{\mathbf{a}, \mathbf{b}}(p) = V_{\mathbf{a}}^{(k)} D_\alpha
(W_{\mathbf{b}}^{(k)})^T$ decomposes the evaluation matrix into a product of three $(k + 1) \times
(k + 1)$ matrices:

1. **General borderline determinant formula and non-vanishing characterization**:
   explicit closed-form determinant product in terms of $(-1)^{\binom{k + 1}{2}}$, the coefficient
   product $\prod_{i = 0}^k \alpha_i$, and the Vandermonde difference products of $\mathbf{a}$ and
   $\mathbf{b}$, together with the integral-domain characterization of non-vanishing via non-zero
   coefficients and injective node vectors.
2. **Homogeneity under scalar multiplication vs. non-linearity in the polynomial**:
   scaling a bivariate polynomial by $c$ scales its $n \times n$ evaluation determinant by $c^n$,
   whereas evaluation determinants are not additive with respect to polynomial addition.
3. **Classical homogeneous specializations**:
   powers of a sum $(x + y)^k$ with binomial-coefficient product, the all-ones geometric sum
   $\sum_{i = 0}^k x^{k - i} y^i$ and its difference-quotient identity $(x^{k + 1} - y^{k + 1}) /
   (x - y)$ for $x \ne y$, and the alternating sum $\sum_{i = 0}^k (-1)^i x^{k - i} y^i$ whose
   coefficient sign cancels $(-1)^{\binom{k + 1}{2}}$ and whose values satisfy the quotient
   identity $(x^{k + 1} - (-y)^{k + 1}) / (x + y)$ for $x \ne -y$.
4. **Concrete complex evaluation witness**:
   explicit non-zero determinant calculation for a degree-$2$ homogeneous bivariate polynomial on
   three complex evaluation nodes.

## Main declarations

* `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_of_eq`
* `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_ne_zero_iff_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ne_zero_iff_of_eq`
* `Papers.arxiv_2601_17626.diagonal_homogeneousCoeff_C_mul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_C_mul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_smul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_update`,
  `Papers.arxiv_2601_17626.exists_det_evalMatrix_add_ne_add`
* `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_ne_zero_iff_of_eq`
* `Papers.arxiv_2601_17626.allOnesHomogeneous`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_of_eq`,
  `Papers.arxiv_2601_17626.eval_allOnesHomogeneous_eq_div`,
  `Papers.arxiv_2601_17626.evalMatrix_allOnesHomogeneous_eq_div_matrix`,
  `Papers.arxiv_2601_17626.det_quotientMatrix_sub_succ`,
  `Papers.arxiv_2601_17626.allOnesHomogeneous_line375_counterexample`
* `Papers.arxiv_2601_17626.alternatingHomogeneous`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_of_eq`,
  `Papers.arxiv_2601_17626.eval_alternatingHomogeneous_eq_div`,
  `Papers.arxiv_2601_17626.eval_alternatingHomogeneous_eq_sub_div_of_odd`,
  `Papers.arxiv_2601_17626.evalMatrix_alternatingHomogeneous_eq_div_matrix`,
  `Papers.arxiv_2601_17626.det_quotientMatrix_add_succ`
* `Papers.arxiv_2601_17626.det_evalMatrix_borderline_complex_witness`

## Source correspondence

* Section 2.2, Theorem 2.2 (lines 284–296):
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_ne_zero_iff_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ne_zero_iff_of_eq`
* Section 2.2, Remark 2.1 (lines 317–321):
  `Papers.arxiv_2601_17626.diagonal_homogeneousCoeff_C_mul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_C_mul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_smul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_update`,
  `Papers.arxiv_2601_17626.exists_det_evalMatrix_add_ne_add`
* Section 2.2, Corollary 2.3 (lines 333–349):
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_succ_ne_zero_iff`,
  `Papers.arxiv_2601_17626.det_evalMatrix_add_X_pow_ne_zero_iff_of_eq`
* Section 2.2, Corollary 2.4 (lines 356–377):
  `Papers.arxiv_2601_17626.allOnesHomogeneous`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_allOnesHomogeneous_of_eq`,
  `Papers.arxiv_2601_17626.eval_allOnesHomogeneous_eq_div`,
  `Papers.arxiv_2601_17626.evalMatrix_allOnesHomogeneous_eq_div_matrix`,
  `Papers.arxiv_2601_17626.det_quotientMatrix_sub_succ`,
  `Papers.arxiv_2601_17626.allOnesHomogeneous_line375_counterexample`
* Section 2.2, Corollary 2.5 (lines 385–403):
  `Papers.arxiv_2601_17626.alternatingHomogeneous`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_alternatingHomogeneous_of_eq`,
  `Papers.arxiv_2601_17626.eval_alternatingHomogeneous_eq_div`,
  `Papers.arxiv_2601_17626.eval_alternatingHomogeneous_eq_sub_div_of_odd`,
  `Papers.arxiv_2601_17626.evalMatrix_alternatingHomogeneous_eq_div_matrix`,
  `Papers.arxiv_2601_17626.det_quotientMatrix_add_succ`

## Formalization notes

* Section 2.2, Corollary 2.4 (`arXiv:2601.17626v1`, line 375): after recording the geometric
  quotient identity $p(a_r, b_s) = (a_r^{k + 1} - b_s^{k + 1}) / (a_r - b_s)$ for $a_r \ne b_s$ on
  line 372, line 375 writes the matrix entry in the alternating form
  $(a_r^{k + 1} - (-b_s)^{k + 1}) / (a_r + b_s)$ (which belongs to Corollary 2.5 on line 402)
  instead of $(a_r^{k + 1} - b_s^{k + 1}) / (a_r - b_s)$. Both the intended quotient-matrix
  agreement (`Papers.arxiv_2601_17626.evalMatrix_allOnesHomogeneous_eq_div_matrix`), its
  determinant (`Papers.arxiv_2601_17626.det_quotientMatrix_sub_succ`), and a concrete complex
  counterexample to the literal line-375 expression
  (`Papers.arxiv_2601_17626.allOnesHomogeneous_line375_counterexample`) are formalized here.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2601_17626

open MvPolynomial

/-! ### 1. Borderline square determinant formula and non-vanishing characterization -/

section BorderlineDeterminant

variable {R : Type*} [CommRing R]

/-- Over any commutative ring `R`, the `(k + 1) × (k + 1)` evaluation matrix of
`ofHomogeneousCoeff α` at `a b : Fin (k + 1) → R` has determinant equal to `(-1) ^ (k + 1).choose 2`
times the product of coefficients `∏ i, α i` and the Vandermonde difference products of `a` and
`b`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_succ {k : ℕ} (α a b : Fin (k + 1) → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), α i) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [evalMatrix_ofHomogeneousCoeff, Matrix.det_mul, Matrix.det_mul,
    det_descVandermonde_succ, Matrix.det_diagonal, Matrix.det_transpose,
    det_ascVandermonde_succ]
  ring

/-- Over any commutative ring `R`, the `(k + 1) × (k + 1)` evaluation matrix of a degree-`k`
homogeneous bivariate polynomial `p` at `a b : Fin (k + 1) → R` factors into
`(-1) ^ (k + 1).choose 2`, the product of `homogeneousCoeff k p`, and the Vandermonde difference
products of `a` and `b`. -/
theorem det_evalMatrix_succ {k : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (a b : Fin (k + 1) → R) :
    (evalMatrix p a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), homogeneousCoeff k p i) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_succ (homogeneousCoeff k p) a b

/-- Flexible size-`n` borderline determinant formula for `ofHomogeneousCoeff α` when `n = k + 1`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_of_eq {k n : ℕ} (α : Fin (k + 1) → R) (hn : n = k + 1)
    (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), α i) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  subst hn
  exact det_evalMatrix_ofHomogeneousCoeff_succ α a b

/-- Flexible size-`n` borderline determinant formula for a degree-`k` homogeneous bivariate
polynomial `p` when `n = k + 1`. -/
theorem det_evalMatrix_of_eq {k n : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix p a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), homogeneousCoeff k p i) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  subst hn
  exact det_evalMatrix_succ hp a b

end BorderlineDeterminant

section BorderlineNonVanishing

variable {R : Type*} [CommRing R] [IsDomain R]

/-- Over an integral domain `R`, the `(k + 1) × (k + 1)` evaluation matrix of
`ofHomogeneousCoeff α` is nonsingular if and only if every coefficient `α i` is non-zero and both
evaluation vectors `a` and `b` are injective. -/
theorem det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff {k : ℕ} (α a b : Fin (k + 1) → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det ≠ 0 ↔
      (∀ i, α i ≠ 0) ∧ Function.Injective a ∧ Function.Injective b := by
  rw [det_evalMatrix_ofHomogeneousCoeff_succ, ← Matrix.det_vandermonde a,
    ← Matrix.det_vandermonde b]
  have hsign : (-1 : R) ^ (k + 1).choose 2 ≠ 0 := pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)
  simp only [mul_ne_zero_iff, Finset.prod_ne_zero_iff, Finset.mem_univ, forall_true_left,
    Matrix.det_vandermonde_ne_zero_iff, and_assoc]
  exact and_iff_right hsign

/-- Over an integral domain `R`, the `(k + 1) × (k + 1)` evaluation matrix of a degree-`k`
homogeneous bivariate polynomial `p` is nonsingular if and only if every degree-`k` homogeneous
coefficient of `p` is non-zero and both evaluation vectors `a` and `b` are injective. -/
theorem det_evalMatrix_succ_ne_zero_iff {k : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (a b : Fin (k + 1) → R) :
    (evalMatrix p a b).det ≠ 0 ↔
      (∀ i, homogeneousCoeff k p i ≠ 0) ∧ Function.Injective a ∧ Function.Injective b := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff (homogeneousCoeff k p) a b

/-- Flexible size-`n` non-vanishing criterion for `(evalMatrix (ofHomogeneousCoeff α) a b).det` over
an integral domain when `n = k + 1`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_ne_zero_iff_of_eq {k n : ℕ} (α : Fin (k + 1) → R)
    (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det ≠ 0 ↔
      (∀ i, α i ≠ 0) ∧ Function.Injective a ∧ Function.Injective b := by
  subst hn
  exact det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff α a b

/-- Flexible size-`n` non-vanishing criterion for `(evalMatrix p a b).det` of a degree-`k`
homogeneous bivariate polynomial `p` over an integral domain when `n = k + 1`. -/
theorem det_evalMatrix_ne_zero_iff_of_eq {k n : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix p a b).det ≠ 0 ↔
      (∀ i, homogeneousCoeff k p i ≠ 0) ∧ Function.Injective a ∧ Function.Injective b := by
  subst hn
  exact det_evalMatrix_succ_ne_zero_iff hp a b

end BorderlineNonVanishing

/-! ### 2. Scalar homogeneity vs. non-additivity in the polynomial -/

section ScalarAndNonLinearity

/-- Scaling a bivariate polynomial `q` by `C c` over a commutative semiring scales its degree-`k`
coefficient diagonal matrix `Matrix.diagonal (homogeneousCoeff k q)` by `c` (`D_α = c • D_β`). -/
theorem diagonal_homogeneousCoeff_C_mul {R : Type*} [CommSemiring R] (k : ℕ) (c : R)
    (q : MvPolynomial (Fin 2) R) :
    Matrix.diagonal (homogeneousCoeff k (C c * q)) =
      c • Matrix.diagonal (homogeneousCoeff k q) := by
  ext i j
  by_cases hij : i = j <;> simp [hij]

/-- Multiplying a bivariate polynomial `q` by a constant `C c` over a commutative ring scales the
determinant of its `n × n` evaluation matrix by `c ^ n`. -/
theorem det_evalMatrix_C_mul {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (q : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    (evalMatrix (C c * q) a b).det = c ^ n * (evalMatrix q a b).det := by
  rw [evalMatrix_C_mul, Matrix.det_smul, Fintype.card_fin]

/-- Scaling a bivariate polynomial `q` by `c : R` over a commutative ring scales the determinant of
its `n × n` evaluation matrix by `c ^ n`. -/
theorem det_evalMatrix_smul {R : Type*} [CommRing R] {n : ℕ} (c : R)
    (q : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    (evalMatrix (c • q) a b).det = c ^ n * (evalMatrix q a b).det := by
  rw [evalMatrix_smul, Matrix.det_smul, Fintype.card_fin]

/-- In the borderline case `n = k + 1`, scaling a single coordinate `i₀` of the coefficient vector
`α` by `c` scales `(evalMatrix (ofHomogeneousCoeff α) a b).det` by `c` (multilinearity in the
columns of `D_α`). -/
theorem det_evalMatrix_ofHomogeneousCoeff_update {R : Type*} [CommRing R] {k : ℕ}
    (α : Fin (k + 1) → R) (i₀ : Fin (k + 1)) (c : R) (a b : Fin (k + 1) → R) :
    (evalMatrix (ofHomogeneousCoeff (Function.update α i₀ (c * α i₀))) a b).det =
      c * (evalMatrix (ofHomogeneousCoeff α) a b).det := by
  rw [det_evalMatrix_ofHomogeneousCoeff_succ, det_evalMatrix_ofHomogeneousCoeff_succ,
    Finset.prod_update_of_mem (Finset.mem_univ i₀), Finset.sdiff_singleton_eq_erase,
    ← Finset.mul_prod_erase Finset.univ α (Finset.mem_univ i₀)]
  ring

/-- Evaluation determinants are not additive with respect to polynomial addition, even among linear
homogeneous polynomials over `ℂ` (`p = X 0`, `q = X 1`, `a = ![0, 1]`, `b = ![0, 1]`). -/
theorem exists_det_evalMatrix_add_ne_add :
    ∃ (p q : MvPolynomial (Fin 2) ℂ) (a b : Fin 2 → ℂ),
      p.IsHomogeneous 1 ∧ q.IsHomogeneous 1 ∧
        (evalMatrix (p + q) a b).det ≠ (evalMatrix p a b).det + (evalMatrix q a b).det := by
  refine ⟨X 0, X 1, ![0, 1], ![0, 1], isHomogeneous_X ℂ 0, isHomogeneous_X ℂ 1, ?_⟩
  simp only [Matrix.det_fin_two, evalMatrix_apply, eval_add, eval_X, Fin.isValue,
    Matrix.cons_val_zero, Matrix.cons_val_one]
  norm_num

end ScalarAndNonLinearity

/-! ### 3. Powers of a sum $(x + y)^k$ -/

section SumPowers

/-- Over any commutative ring `R`, when `k + 2 ≤ n`, the `n × n` evaluation matrix of
`(X 0 + X 1) ^ k` has determinant zero. -/
theorem det_evalMatrix_add_X_pow_eq_zero_of_ge {R : Type*} [CommRing R] {k n : ℕ}
    (hn : k + 2 ≤ n) (a b : Fin n → R) :
    (evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k) a b).det = 0 := by
  rw [add_X_zero_X_one_pow]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge _ hn a b

/-- Over any commutative ring `R`, the `(k + 1) × (k + 1)` evaluation matrix of `(X 0 + X 1) ^ k`
has determinant equal to `(-1) ^ (k + 1).choose 2` times the product of binomial coefficients
`∏ i : Fin (k + 1), k.choose i` and the Vandermonde difference products of `a` and `b`. -/
theorem det_evalMatrix_add_X_pow_succ {R : Type*} [CommRing R] {k : ℕ}
    (a b : Fin (k + 1) → R) :
    (evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k) a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [add_X_zero_X_one_pow]
  exact det_evalMatrix_ofHomogeneousCoeff_succ _ a b

/-- Flexible size-`n` borderline determinant formula for `(X 0 + X 1) ^ k` when `n = k + 1`. -/
theorem det_evalMatrix_add_X_pow_of_eq {R : Type*} [CommRing R] {k n : ℕ}
    (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k) a b).det =
      (-1) ^ (k + 1).choose 2 * (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  subst hn
  exact det_evalMatrix_add_X_pow_succ a b

/-- Over a characteristic-zero integral domain `R`, the `(k + 1) × (k + 1)` evaluation matrix of
`(X 0 + X 1) ^ k` is nonsingular if and only if both `a` and `b` are injective. -/
theorem det_evalMatrix_add_X_pow_succ_ne_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k : ℕ} (a b : Fin (k + 1) → R) :
    (evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k) a b).det ≠ 0 ↔
      Function.Injective a ∧ Function.Injective b := by
  rw [add_X_zero_X_one_pow, det_evalMatrix_ofHomogeneousCoeff_succ_ne_zero_iff]
  have hbinom : ∀ i : Fin (k + 1), ((k.choose (i : ℕ) : ℕ) : R) ≠ 0 := fun i ↦
    Nat.cast_ne_zero.mpr (Nat.choose_pos (Nat.le_of_lt_succ i.isLt)).ne'
  simp [hbinom]

/-- Flexible size-`n` non-vanishing criterion for `(evalMatrix ((X 0 + X 1) ^ k) a b).det` over a
characteristic-zero integral domain when `n = k + 1`. -/
theorem det_evalMatrix_add_X_pow_ne_zero_iff_of_eq {R : Type*} [CommRing R] [IsDomain R]
    [CharZero R] {k n : ℕ} (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k) a b).det ≠ 0 ↔
      Function.Injective a ∧ Function.Injective b := by
  subst hn
  exact det_evalMatrix_add_X_pow_succ_ne_zero_iff a b

end SumPowers

/-! ### 4. All-ones homogeneous polynomial $\sum_{i = 0}^k x^{k - i} y^i$ -/

section AllOnes

/-- The degree-`k` bivariate homogeneous polynomial $\sum_{i = 0}^k x^{k - i} y^i$ whose degree-`k`
homogeneous coefficients are all equal to `1`. -/
noncomputable def allOnesHomogeneous (R : Type*) [CommSemiring R] (k : ℕ) :
    MvPolynomial (Fin 2) R :=
  ofHomogeneousCoeff (fun _ : Fin (k + 1) ↦ (1 : R))

/-- Definitional unfolding of `allOnesHomogeneous`. -/
theorem allOnesHomogeneous_def (R : Type*) [CommSemiring R] (k : ℕ) :
    allOnesHomogeneous R k = ofHomogeneousCoeff (fun _ : Fin (k + 1) ↦ (1 : R)) := by
  rfl

/-- The polynomial `allOnesHomogeneous R k` is homogeneous of total degree `k`. -/
theorem isHomogeneous_allOnesHomogeneous (R : Type*) [CommSemiring R] (k : ℕ) :
    (allOnesHomogeneous R k).IsHomogeneous k :=
  isHomogeneous_ofHomogeneousCoeff _

@[simp, grind =]
theorem homogeneousCoeff_allOnesHomogeneous {R : Type*} [CommSemiring R] {k : ℕ}
    (i : Fin (k + 1)) :
    homogeneousCoeff k (allOnesHomogeneous R k) i = 1 := by
  simp [allOnesHomogeneous_def]

@[simp, grind =]
theorem eval_allOnesHomogeneous {R : Type*} [CommSemiring R] (k : ℕ) (x y : R) :
    eval ![x, y] (allOnesHomogeneous R k) =
      ∑ i : Fin (k + 1), x ^ (k - (i : ℕ)) * y ^ (i : ℕ) := by
  simp [allOnesHomogeneous_def]

@[simp, grind =]
theorem map_allOnesHomogeneous {R S : Type*} [CommSemiring R] [CommSemiring S] (φ : R →+* S)
    (k : ℕ) :
    map φ (allOnesHomogeneous R k) = allOnesHomogeneous S k := by
  simp [allOnesHomogeneous_def, Function.comp_def]

/-- Over any commutative ring `R`, when `k + 2 ≤ n`, the `n × n` evaluation matrix of
`allOnesHomogeneous R k` has determinant zero. -/
theorem det_evalMatrix_allOnesHomogeneous_eq_zero_of_ge {R : Type*} [CommRing R] {k n : ℕ}
    (hn : k + 2 ≤ n) (a b : Fin n → R) :
    (evalMatrix (allOnesHomogeneous R k) a b).det = 0 := by
  rw [allOnesHomogeneous_def]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge _ hn a b

/-- Over any commutative ring `R`, the `(k + 1) × (k + 1)` evaluation matrix of
`allOnesHomogeneous R k` has determinant `(-1) ^ (k + 1).choose 2` times the Vandermonde difference
products of `a` and `b`. -/
theorem det_evalMatrix_allOnesHomogeneous_succ {R : Type*} [CommRing R] {k : ℕ}
    (a b : Fin (k + 1) → R) :
    (evalMatrix (allOnesHomogeneous R k) a b).det =
      (-1) ^ (k + 1).choose 2 *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [allOnesHomogeneous_def, det_evalMatrix_ofHomogeneousCoeff_succ]
  simp

/-- Flexible size-`n` borderline determinant formula for `allOnesHomogeneous R k` when
`n = k + 1`. -/
theorem det_evalMatrix_allOnesHomogeneous_of_eq {R : Type*} [CommRing R] {k n : ℕ}
    (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix (allOnesHomogeneous R k) a b).det =
      (-1) ^ (k + 1).choose 2 *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  subst hn
  exact det_evalMatrix_allOnesHomogeneous_succ a b

private lemma eval_allOnesHomogeneous_mul_sub {R : Type*} [CommRing R] (k : ℕ) (x y : R) :
    eval ![x, y] (allOnesHomogeneous R k) * (x - y) = x ^ (k + 1) - y ^ (k + 1) := by
  rw [eval_allOnesHomogeneous]
  induction k with
  | zero =>
    simp
  | succ k ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast :
        (∑ i : Fin (k + 1), x ^ (k + 1 - (i.castSucc : ℕ)) * y ^ (i.castSucc : ℕ)) =
          x * ∑ i : Fin (k + 1), x ^ (k - (i : ℕ)) * y ^ (i : ℕ) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      have hsub : k + 1 - (i : ℕ) = k - (i : ℕ) + 1 := Nat.succ_sub (Nat.le_of_lt_succ i.isLt)
      rw [Fin.val_castSucc, hsub, pow_succ']
      ring
    rw [hcast, Fin.val_last, Nat.sub_self, pow_zero, one_mul, add_mul, mul_assoc, ih]
    ring

/-- Over any field `K`, for distinct elements `x ≠ y`, evaluating `allOnesHomogeneous K k` at
`![x, y]` yields the geometric difference quotient `(x ^ (k + 1) - y ^ (k + 1)) / (x - y)`. -/
theorem eval_allOnesHomogeneous_eq_div {K : Type*} [Field K] (k : ℕ) {x y : K} (hxy : x ≠ y) :
    eval ![x, y] (allOnesHomogeneous K k) = (x ^ (k + 1) - y ^ (k + 1)) / (x - y) := by
  rw [eq_div_iff (sub_ne_zero.mpr hxy), eval_allOnesHomogeneous_mul_sub]

/-- Over any field `K`, whenever `a r ≠ b s` for all `r, s`, the evaluation matrix of
`allOnesHomogeneous K k` agrees entrywise with the matrix of quotients
`(a r ^ (k + 1) - b s ^ (k + 1)) / (a r - b s)`. -/
theorem evalMatrix_allOnesHomogeneous_eq_div_matrix {K : Type*} [Field K] (k : ℕ) {n : ℕ}
    {a b : Fin n → K} (hab : ∀ r s, a r ≠ b s) :
    evalMatrix (allOnesHomogeneous K k) a b =
      Matrix.of fun r s ↦ (a r ^ (k + 1) - b s ^ (k + 1)) / (a r - b s) := by
  ext r s
  simp [eval_allOnesHomogeneous_eq_div k (hab r s)]

/-- Over any field `K`, whenever `a r ≠ b s` for all `r, s : Fin (k + 1)`, the `(k + 1) × (k + 1)`
difference-quotient matrix `[(a r ^ (k + 1) - b s ^ (k + 1)) / (a r - b s)]` has determinant
`(-1) ^ (k + 1).choose 2` times the Vandermonde difference products of `a` and `b`. -/
theorem det_quotientMatrix_sub_succ {K : Type*} [Field K] {k : ℕ} {a b : Fin (k + 1) → K}
    (hab : ∀ r s, a r ≠ b s) :
    (Matrix.of fun r s : Fin (k + 1) ↦
        (a r ^ (k + 1) - b s ^ (k + 1)) / (a r - b s)).det =
      (-1) ^ (k + 1).choose 2 *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [← evalMatrix_allOnesHomogeneous_eq_div_matrix k hab,
    det_evalMatrix_allOnesHomogeneous_succ]

/-- Concrete complex counterexample (`k = 1`, `n = 2`, `a = ![2, 3]`, `b = ![0, 1]`) with injective
node vectors satisfying `a r ≠ b s` and `a r + b s ≠ 0` everywhere, for which the evaluation matrix
of `allOnesHomogeneous ℂ 1` differs from the alternating quotient matrix
`Matrix.of fun r s ↦ (a r ^ 2 - (-b s) ^ 2) / (a r + b s)`. -/
theorem allOnesHomogeneous_line375_counterexample :
    let a : Fin 2 → ℂ := ![2, 3]
    let b : Fin 2 → ℂ := ![0, 1]
    Function.Injective a ∧ Function.Injective b ∧
      (∀ r s, a r ≠ b s) ∧ (∀ r s, a r + b s ≠ 0) ∧
      evalMatrix (allOnesHomogeneous ℂ 1) a b ≠
        Matrix.of fun r s ↦ (a r ^ 2 - (-b s) ^ 2) / (a r + b s) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · intro r s
    fin_cases r <;> fin_cases s <;> norm_num
  · intro r s
    fin_cases r <;> fin_cases s <;> norm_num
  · intro h
    have h01 := congr_arg (fun M ↦ M 0 1) h
    simp only [evalMatrix_apply, eval_allOnesHomogeneous, Matrix.of_apply, Fin.isValue,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h01
    rw [Fin.sum_univ_two] at h01
    norm_num at h01

end AllOnes

/-! ### 5. Alternating homogeneous polynomial $\sum_{i = 0}^k (-1)^i x^{k - i} y^i$ -/

section Alternating

/-- The degree-`k` bivariate homogeneous polynomial $\sum_{i = 0}^k (-1)^i x^{k - i} y^i$ with
alternating unit coefficients. -/
noncomputable def alternatingHomogeneous (R : Type*) [CommRing R] (k : ℕ) :
    MvPolynomial (Fin 2) R :=
  ofHomogeneousCoeff (fun i : Fin (k + 1) ↦ (-1 : R) ^ (i : ℕ))

/-- Definitional unfolding of `alternatingHomogeneous`. -/
theorem alternatingHomogeneous_def (R : Type*) [CommRing R] (k : ℕ) :
    alternatingHomogeneous R k =
      ofHomogeneousCoeff (fun i : Fin (k + 1) ↦ (-1 : R) ^ (i : ℕ)) := by
  rfl

/-- The polynomial `alternatingHomogeneous R k` is homogeneous of total degree `k`. -/
theorem isHomogeneous_alternatingHomogeneous (R : Type*) [CommRing R] (k : ℕ) :
    (alternatingHomogeneous R k).IsHomogeneous k :=
  isHomogeneous_ofHomogeneousCoeff _

@[simp, grind =]
theorem homogeneousCoeff_alternatingHomogeneous {R : Type*} [CommRing R] {k : ℕ}
    (i : Fin (k + 1)) :
    homogeneousCoeff k (alternatingHomogeneous R k) i = (-1 : R) ^ (i : ℕ) := by
  simp [alternatingHomogeneous_def]

@[simp, grind =]
theorem eval_alternatingHomogeneous {R : Type*} [CommRing R] (k : ℕ) (x y : R) :
    eval ![x, y] (alternatingHomogeneous R k) =
      ∑ i : Fin (k + 1), (-1 : R) ^ (i : ℕ) * x ^ (k - (i : ℕ)) * y ^ (i : ℕ) := by
  simp [alternatingHomogeneous_def]

@[simp, grind =]
theorem map_alternatingHomogeneous {R S : Type*} [CommRing R] [CommRing S] (φ : R →+* S)
    (k : ℕ) :
    map φ (alternatingHomogeneous R k) = alternatingHomogeneous S k := by
  simp [alternatingHomogeneous_def, Function.comp_def]

/-- Over any commutative ring `R`, when `k + 2 ≤ n`, the `n × n` evaluation matrix of
`alternatingHomogeneous R k` has determinant zero. -/
theorem det_evalMatrix_alternatingHomogeneous_eq_zero_of_ge {R : Type*} [CommRing R] {k n : ℕ}
    (hn : k + 2 ≤ n) (a b : Fin n → R) :
    (evalMatrix (alternatingHomogeneous R k) a b).det = 0 := by
  rw [alternatingHomogeneous_def]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge _ hn a b

private lemma prod_neg_one_pow_fin (R : Type*) [CommRing R] (m : ℕ) :
    (∏ i : Fin m, (-1 : R) ^ (i : ℕ)) = (-1 : R) ^ m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_castSucc, Fin.val_last]
    rw [ih, ← pow_add, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Over any commutative ring `R`, the `(k + 1) × (k + 1)` evaluation matrix of
`alternatingHomogeneous R k` has determinant equal to the unsigned product of the Vandermonde
difference products of `a` and `b`. -/
theorem det_evalMatrix_alternatingHomogeneous_succ {R : Type*} [CommRing R] {k : ℕ}
    (a b : Fin (k + 1) → R) :
    (evalMatrix (alternatingHomogeneous R k) a b).det =
      (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [alternatingHomogeneous_def, det_evalMatrix_ofHomogeneousCoeff_succ, prod_neg_one_pow_fin,
    ← mul_pow]
  norm_num

/-- Flexible size-`n` borderline determinant formula for `alternatingHomogeneous R k` when
`n = k + 1`. -/
theorem det_evalMatrix_alternatingHomogeneous_of_eq {R : Type*} [CommRing R] {k n : ℕ}
    (hn : n = k + 1) (a b : Fin n → R) :
    (evalMatrix (alternatingHomogeneous R k) a b).det =
      (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  subst hn
  exact det_evalMatrix_alternatingHomogeneous_succ a b

private lemma eval_alternatingHomogeneous_eq_eval_neg {R : Type*} [CommRing R] (k : ℕ) (x y : R) :
    eval ![x, y] (alternatingHomogeneous R k) = eval ![x, -y] (allOnesHomogeneous R k) := by
  rw [eval_alternatingHomogeneous, eval_allOnesHomogeneous]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [neg_eq_neg_one_mul y, mul_pow]
  ring

/-- Over any field `K`, for `x ≠ -y`, evaluating `alternatingHomogeneous K k` at `![x, y]` yields
`(x ^ (k + 1) - (-y) ^ (k + 1)) / (x + y)`. -/
theorem eval_alternatingHomogeneous_eq_div {K : Type*} [Field K] (k : ℕ) {x y : K}
    (hxy : x ≠ -y) :
    eval ![x, y] (alternatingHomogeneous K k) = (x ^ (k + 1) - (-y) ^ (k + 1)) / (x + y) := by
  rw [eval_alternatingHomogeneous_eq_eval_neg, eval_allOnesHomogeneous_eq_div k hxy,
    sub_neg_eq_add]

/-- Over any field `K`, when `k` is odd and `x ≠ -y`, evaluating `alternatingHomogeneous K k` at
`![x, y]` simplifies to `(x ^ (k + 1) - y ^ (k + 1)) / (x + y)`. -/
theorem eval_alternatingHomogeneous_eq_sub_div_of_odd {K : Type*} [Field K] {k : ℕ} (hk : Odd k)
    {x y : K} (hxy : x ≠ -y) :
    eval ![x, y] (alternatingHomogeneous K k) = (x ^ (k + 1) - y ^ (k + 1)) / (x + y) := by
  rw [eval_alternatingHomogeneous_eq_div k hxy, (hk.add_odd odd_one).neg_pow]

/-- Over any field `K`, whenever `a r ≠ -b s` for all `r, s`, the evaluation matrix of
`alternatingHomogeneous K k` agrees entrywise with the matrix of quotients
`(a r ^ (k + 1) - (-b s) ^ (k + 1)) / (a r + b s)`. -/
theorem evalMatrix_alternatingHomogeneous_eq_div_matrix {K : Type*} [Field K] (k : ℕ) {n : ℕ}
    {a b : Fin n → K} (hab : ∀ r s, a r ≠ -b s) :
    evalMatrix (alternatingHomogeneous K k) a b =
      Matrix.of fun r s ↦ (a r ^ (k + 1) - (-b s) ^ (k + 1)) / (a r + b s) := by
  ext r s
  simp [eval_alternatingHomogeneous_eq_div k (hab r s)]

/-- Over any field `K`, whenever `a r ≠ -b s` for all `r, s : Fin (k + 1)`, the
`(k + 1) × (k + 1)` alternating-quotient matrix
`[(a r ^ (k + 1) - (-b s) ^ (k + 1)) / (a r + b s)]` has determinant equal to the unsigned
product of the Vandermonde difference products of `a` and `b`. -/
theorem det_quotientMatrix_add_succ {K : Type*} [Field K] {k : ℕ} {a b : Fin (k + 1) → K}
    (hab : ∀ r s, a r ≠ -b s) :
    (Matrix.of fun r s : Fin (k + 1) ↦
        (a r ^ (k + 1) - (-b s) ^ (k + 1)) / (a r + b s)).det =
      (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i)) *
        (∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i)) := by
  rw [← evalMatrix_alternatingHomogeneous_eq_div_matrix k hab,
    det_evalMatrix_alternatingHomogeneous_succ]

end Alternating

/-! ### 6. Concrete non-degenerate complex witness -/

section ComplexWitness

/-- Explicit evaluation of the `3 × 3` complex borderline determinant for `k = 2`,
`α = ![2, 3, 5]`, `a = ![1, 2, 4]`, and `b = ![-1, 0, 3]`, yielding `-2160 ≠ 0`. -/
theorem det_evalMatrix_borderline_complex_witness :
    let α : Fin 3 → ℂ := ![2, 3, 5]
    let a : Fin 3 → ℂ := ![1, 2, 4]
    let b : Fin 3 → ℂ := ![-1, 0, 3]
    (evalMatrix (ofHomogeneousCoeff α) a b).det = -2160 ∧
      (evalMatrix (ofHomogeneousCoeff α) a b).det ≠ 0 := by
  intro α a b
  have hdet : (evalMatrix (ofHomogeneousCoeff α) a b).det = -2160 := by
    rw [det_evalMatrix_ofHomogeneousCoeff_succ, Fin.prod_univ_three, ← Matrix.det_vandermonde a,
      ← Matrix.det_vandermonde b]
    norm_num [Matrix.det_fin_three, Nat.choose, α, a, b]
  exact ⟨hdet, hdet ▸ by norm_num⟩

end ComplexWitness

end Papers.arxiv_2601_17626
