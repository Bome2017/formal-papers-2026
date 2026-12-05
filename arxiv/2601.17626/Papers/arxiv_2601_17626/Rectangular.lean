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
public import TauCeti.Data.Set.PowersetCard
public import TauCeti.RingTheory.MvPolynomial.Symmetric.Complete.Basic

import PaperLib.LinearAlgebra.Matrix.Adjugate
import PaperLib.RingTheory.MvPolynomial.CompleteSymmetric
import TauCeti.RingTheory.PowerSeries.Geometric

/-!
# Rectangular Vandermonde Minors and Cauchy–Binet Expansions of Homogeneous Evaluation Matrices

This module formalizes Section 2.3 (*The Case $n \le k$*, proved in general across $n$ and $k$,
including $1 \le n \le k + 1$) of Somphong Jitman and Wannarut Rungrottheera,
*Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications*
(`arXiv:2601.17626v1`):

1. **Cauchy–Binet minor expansions**: `Papers.arxiv_2601_17626.cauchyBinet_det_mul` recalls
   Theorem 2.6 ($\det(AB)$) from `Matrix.det_mul_eq_sum_fin_orderEmb`,
   `Papers.arxiv_2601_17626.det_mul_transpose_eq_sum_fin_orderEmb` expresses $\det(A B^T)$ for
   rectangular `Fin m × Fin n` matrices as the sum of products of matching column minors over
   `Fin m ↪o Fin n`, and
   `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb` /
   `Papers.arxiv_2601_17626.det_evalMatrix_eq_sum_orderEmb` establish the master Cauchy–Binet
   identity for homogeneous bivariate evaluation matrices.
2. **Evaluated complete homogeneous symmetric polynomials**:
   `Papers.arxiv_2601_17626.evalHsymmInt` evaluates the integer-indexed complete homogeneous
   symmetric polynomial $H_m(\mathbf{x})$ at `x : Fin n → R`, satisfying $H_0(\mathbf{x}) = 1$,
   $H_m(\mathbf{x}) = 0$ for $m < 0$, and the variable-adjoining recurrence
   `Papers.arxiv_2601_17626.evalHsymmInt_snoc`
   ($H_m(x_1, \dots, x_n) = H_m(x_1, \dots, x_{n - 1}) + x_n H_{m - 1}(x_1, \dots, x_n)$ for
   $m \ge 1$).
3. **Generalized Vandermonde determinants via complete homogeneous polynomials**:
   `Papers.arxiv_2601_17626.det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt` (sign-free
   ascending-row shift) and
   `Papers.arxiv_2601_17626.det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald`
   (Macdonald descending shift with the reversal sign $(-1)^{\binom{n}{2}}$) hold over any
   commutative ring and for arbitrary exponent tuples `e : Fin n → ℕ`, together with the strictly
   decreasing Jacobi–Trudi specialization
   `Papers.arxiv_2601_17626.det_genVandermonde_of_strictAnti`.
4. **Symmetric Cauchy–Binet determinant formula**: combining the two generalized Vandermonde
   expansions cancels the two $(-1)^{\binom{n}{2}}$ signs, yielding both the Macdonald-shifted
   formula
   `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald`
   (and `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_macdonald`) and the
   ascending-row formula
   `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt`
   (and `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_evalHsymmInt`).
5. **Coefficient-support rank bound and sparsity vanishing**:
   `Papers.arxiv_2601_17626.coeffSupport` records
   $S = \{i \in \{0, \dots, k\} \mid \alpha_i \ne 0\}$, giving the reduced factorization
   `Papers.arxiv_2601_17626.evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport`, the rank
   bound `Papers.arxiv_2601_17626.rank_evalMatrix_ofHomogeneousCoeff_le_min`
   ($\mathrm{rank}(A_{\mathbf{a}, \mathbf{b}}(p)) \le \min\{n, |S|\}$), and determinant vanishing
   `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_card_coeffSupport_lt`
   when $|S| < n$, alongside the non-degenerate rectangular witness
   `Papers.arxiv_2601_17626.det_evalMatrix_rectangular_complex_witness`.

## Main declarations

* `Papers.arxiv_2601_17626.cauchyBinet_det_mul`,
  `Papers.arxiv_2601_17626.det_mul_transpose_eq_sum_fin_orderEmb`
* `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_sum_orderEmb`
* `Papers.arxiv_2601_17626.evalHsymmInt`, `Papers.arxiv_2601_17626.evalHsymmInt_def`,
  `Papers.arxiv_2601_17626.evalHsymmInt_zero`, `Papers.arxiv_2601_17626.evalHsymmInt_of_neg`,
  `Papers.arxiv_2601_17626.evalHsymmInt_of_nonneg`,
  `Papers.arxiv_2601_17626.evalHsymmInt_natCast`,
  `Papers.arxiv_2601_17626.evalHsymmInt_fin_zero_of_pos`,
  `Papers.arxiv_2601_17626.evalHsymmInt_snoc`
* `Papers.arxiv_2601_17626.det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt`,
  `Papers.arxiv_2601_17626.det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald`,
  `Papers.arxiv_2601_17626.det_genVandermonde_of_strictAnti`,
  `Papers.arxiv_2601_17626.genVandermonde_unsigned_macdonald_counterexample_complex`,
  `Papers.arxiv_2601_17626.genVandermonde_single_index_counterexample_complex`
* `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_macdonald`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_evalHsymmInt`
* `Papers.arxiv_2601_17626.coeffSupport`, `Papers.arxiv_2601_17626.coeffSupport_def`,
  `Papers.arxiv_2601_17626.mem_coeffSupport`, `Papers.arxiv_2601_17626.card_coeffSupport_le`,
  `Papers.arxiv_2601_17626.evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_ofHomogeneousCoeff_le_min`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_le_min`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_card_coeffSupport_lt`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_zero_of_card_coeffSupport_lt`,
  `Papers.arxiv_2601_17626.det_evalMatrix_rectangular_complex_witness`

## Source correspondence

* Section 2.3, Theorem 2.6 (`\label{thm:CB-general}`, lines 427–432):
  `Papers.arxiv_2601_17626.cauchyBinet_det_mul`,
  `Papers.arxiv_2601_17626.det_mul_transpose_eq_sum_fin_orderEmb`
* Section 2.3, Equation (2) (`\label{eq:CB-master}`, lines 451–458):
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_sum_orderEmb`
* Section 2.3, Equation (3) (`\label{eq:H}`, lines 474–481):
  `Papers.arxiv_2601_17626.evalHsymmInt`, `Papers.arxiv_2601_17626.evalHsymmInt_zero`,
  `Papers.arxiv_2601_17626.evalHsymmInt_of_neg`, `Papers.arxiv_2601_17626.evalHsymmInt_snoc`
* Section 2.3, Proposition 2.7 (`\label{prop:genVand-H}`, lines 490–497):
  `Papers.arxiv_2601_17626.det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt`,
  `Papers.arxiv_2601_17626.det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald`,
  `Papers.arxiv_2601_17626.det_genVandermonde_of_strictAnti`
* Section 2.3, Theorem 2.8 (`\label{thm:SCB-RouteB}`, lines 501–514):
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_macdonald`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_vandermonde_mul_sum_evalHsymmInt`
* Section 2.3, Corollary 2.9 (`\label{cor:rank-vanish}`, lines 538–544):
  `Papers.arxiv_2601_17626.coeffSupport`,
  `Papers.arxiv_2601_17626.evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_ofHomogeneousCoeff_le_min`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_le_min`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_card_coeffSupport_lt`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_zero_of_card_coeffSupport_lt`

## Formalization Notes

* **Theorem 2.6 (`\label{thm:CB-general}`, line 430)**: For an $m \times n$ matrix $A$ and an
  $n \times m$ matrix $B$, the printed right-hand side writes $\det(B(:, I))$ (column selection)
  where row selection $\det(B(I, :))$ is needed for $\det(A B)$, or equivalently $\det(B(:, I))$
  applies to $\det(A B^T)$ for two $m \times n$ matrices $A, B$ (which is how Equation (2) uses
  the formula). Both `Papers.arxiv_2601_17626.cauchyBinet_det_mul` (for $A B$, wrapping
  `Matrix.det_mul_eq_sum_fin_orderEmb`) and
  `Papers.arxiv_2601_17626.det_mul_transpose_eq_sum_fin_orderEmb` (for $A B^T$) are provided.
* **Proposition 2.7 (`\label{prop:genVand-H}`, lines 490–497) and its invocation in Theorem 2.8
  (line 531)**:
  1. The printed right-hand side $\det[H_{e_j - (n - j)}(\mathbf{a})]_{j = 1}^n$ carries a single
     index $j$ rather than two matrix indices $(i, j)$ (a literal single-index matrix has identical
     rows and determinant $0$ for $n \ge 2$; see
     `Papers.arxiv_2601_17626.genVandermonde_single_index_counterexample_complex`).
  2. In Macdonald's formula (`[Macdonald1995, p. 41, (3.6)]`), the descending Vandermonde product
     is $\prod_{1 \le r < r' \le n} (a_r - a_{r'}) = (-1)^{\binom{n}{2}}
     \prod_{1 \le r < r' \le n} (a_{r'} - a_r)$. Rewriting in terms of
     $\prod_{1 \le r < r' \le n} (a_{r'} - a_r)$ while retaining the descending shift
     $e_i - (n - j)$ requires the factor $(-1)^{\binom{n}{2}}$ (for $n = 2$, $e = (1, 0)$,
     $\mathbf{a} = (0, 1)$, the left-hand determinant is $-1$ while the unsigned right-hand side
     evaluates to $+1$; see
     `Papers.arxiv_2601_17626.genVandermonde_unsigned_macdonald_counterexample_complex`), or else
     the ascending-row shift $H_{e_j - (i - 1)}(\mathbf{a})$ without sign.
  3. In the proof of Theorem 2.8 (line 531), Proposition 2.7 is also applied to the strictly
     increasing exponents $i_1 < \dots < i_n$ of $W_{\mathbf{b}}^{(k)}(:, I)$. Because the
     generalized Vandermonde identity holds unconditionally for arbitrary exponent tuples `e` and
     is applied twice in Theorem 2.8, both applications are valid and the two $(-1)^{\binom{n}{2}}$
     signs cancel to $+1$, so the formula of Theorem 2.8 holds as stated.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2601_17626

open MvPolynomial

/-! ### 1. Cauchy–Binet formula and master rectangular minor expansion -/

section CauchyBinetMaster

variable {R : Type*} [CommRing R]

/-- **Cauchy–Binet determinant formula for `A * B` (Theorem 2.6).** Over any commutative ring `R`,
for `A : Matrix (Fin m) (Fin n) R` and `B : Matrix (Fin n) (Fin m) R`, `(A * B).det` equals the sum
over all order embeddings `I : Fin m ↪o Fin n` of `(A.submatrix id I).det * (B.submatrix I id).det`.
When `n < m`, `Fin m ↪o Fin n` is empty and both sides vanish. -/
theorem cauchyBinet_det_mul {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (B : Matrix (Fin n) (Fin m) R) :
    (A * B).det =
      ∑ I : Fin m ↪o Fin n, (A.submatrix id I).det * (B.submatrix I id).det :=
  Matrix.det_mul_eq_sum_fin_orderEmb A B

/-- **Cauchy–Binet determinant formula for `A * Bᵀ`.** Over any commutative ring `R`, for
`A B : Matrix (Fin m) (Fin n) R`, the determinant of `A * Bᵀ` equals the sum over all order
embeddings `I : Fin m ↪o Fin n` of the products `(A.submatrix id I).det * (B.submatrix id I).det`
of matching `m × m` column minors. When `n < m`, `Fin m ↪o Fin n` is empty and both sides vanish. -/
theorem det_mul_transpose_eq_sum_fin_orderEmb {m n : ℕ}
    (A B : Matrix (Fin m) (Fin n) R) :
    (A * Bᵀ).det = ∑ I : Fin m ↪o Fin n, (A.submatrix id I).det * (B.submatrix id I).det := by
  rw [Matrix.det_mul_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [← Matrix.det_transpose (B.submatrix id I), Matrix.transpose_submatrix]

private lemma submatrix_mul_diagonal {m p : ℕ} (M : Matrix (Fin m) (Fin p) R) (α : Fin p → R)
    (I : Fin m → Fin p) :
    (M * Matrix.diagonal α).submatrix id I =
      M.submatrix id I * Matrix.diagonal (fun j ↦ α (I j)) := by
  ext r j
  simp [Matrix.mul_diagonal]

/-- **Cauchy–Binet expansion of homogeneous evaluation determinants.** Over any commutative ring
`R`, for any degree `k`, matrix size `n`, coefficient vector `α : Fin (k + 1) → R`, and node
vectors `a b : Fin n → R`, the determinant of `evalMatrix (ofHomogeneousCoeff α) a b` expands over
all strictly increasing index tuples `I : Fin n ↪o Fin (k + 1)` as the sum of
`((descVandermonde k a).submatrix id I).det * (∏ j, α (I j)) *
((ascVandermonde k b).submatrix id I).det`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb {k n : ℕ}
    (α : Fin (k + 1) → R) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det =
      ∑ I : Fin n ↪o Fin (k + 1),
        ((descVandermonde k a).submatrix id I).det * (∏ j : Fin n, α (I j)) *
          ((ascVandermonde k b).submatrix id I).det := by
  rw [evalMatrix_ofHomogeneousCoeff, det_mul_transpose_eq_sum_fin_orderEmb]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [submatrix_mul_diagonal, Matrix.det_mul, Matrix.det_diagonal]

/-- **Cauchy–Binet expansion for degree-`k` homogeneous bivariate polynomials.** Over any
commutative ring `R`, for `p : MvPolynomial (Fin 2) R` homogeneous of degree `k` and evaluation
vectors `a b : Fin n → R`, `(evalMatrix p a b).det` equals the sum over `I : Fin n ↪o Fin (k + 1)`
of the corresponding descending and ascending Vandermonde minors weighted by
`∏ j, homogeneousCoeff k p (I j)`. -/
theorem det_evalMatrix_eq_sum_orderEmb {k n : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (a b : Fin n → R) :
    (evalMatrix p a b).det =
      ∑ I : Fin n ↪o Fin (k + 1),
        ((descVandermonde k a).submatrix id I).det *
          (∏ j : Fin n, homogeneousCoeff k p (I j)) *
          ((ascVandermonde k b).submatrix id I).det := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb (homogeneousCoeff k p) a b

end CauchyBinetMaster

/-! ### 2. Integer-indexed complete homogeneous symmetric evaluations and recurrence -/

section EvalHsymmInt

private lemma map_univ_val_snoc {α : Type*} {n : ℕ} (x : Fin n → α) (xn : α) :
    (Finset.univ : Finset (Fin (n + 1))).val.map (Fin.snoc x xn) =
      xn ::ₘ (Finset.univ : Finset (Fin n)).val.map x := by
  have huniv :
      (Finset.univ : Finset (Fin (n + 1))) =
        insert (Fin.last n) (Finset.univ.map Fin.castSuccEmb) := by
    ext i
    refine Fin.lastCases ?_ (fun j ↦ ?_) i <;> simp
  have hnotMem : Fin.last n ∉ (Finset.univ : Finset (Fin n)).map Fin.castSuccEmb := by
    simp
  rw [huniv, Finset.insert_val_of_notMem hnotMem, Finset.map_val, Multiset.map_cons,
    Fin.snoc_last, Multiset.map_map]
  refine congr_arg (xn ::ₘ ·) (Multiset.map_congr rfl fun i _ ↦ ?_)
  simp

variable {R : Type*} [CommSemiring R]

/-- Evaluation $H_m(\mathbf{x})$ of the integer-indexed complete homogeneous symmetric polynomial
`TauCeti.hsymmInt (Fin n) R m` at a tuple `x : Fin n → R`. It equals `1` for `m = 0`, vanishes for
`m < 0`, and agrees with evaluating `MvPolynomial.hsymm (Fin n) R m.toNat` for `m ≥ 0`. -/
noncomputable def evalHsymmInt {n : ℕ} (x : Fin n → R) (m : ℤ) : R :=
  eval x (TauCeti.hsymmInt (Fin n) R m)

/-- Definitional unfolding of `evalHsymmInt`. -/
theorem evalHsymmInt_def {n : ℕ} (x : Fin n → R) (m : ℤ) :
    evalHsymmInt x m = eval x (TauCeti.hsymmInt (Fin n) R m) := by
  rfl

@[simp, grind =]
theorem evalHsymmInt_zero {n : ℕ} (x : Fin n → R) :
    evalHsymmInt x 0 = 1 := by
  rw [evalHsymmInt_def, TauCeti.hsymmInt_zero, map_one]

@[simp, grind =]
theorem evalHsymmInt_of_neg {n : ℕ} (x : Fin n → R) {m : ℤ} (hm : m < 0) :
    evalHsymmInt x m = 0 := by
  rw [evalHsymmInt_def, TauCeti.hsymmInt_of_neg hm, map_zero]

/-- For `0 ≤ m`, `evalHsymmInt x m` evaluates `MvPolynomial.hsymm (Fin n) R m.toNat` at `x`. -/
theorem evalHsymmInt_of_nonneg {n : ℕ} (x : Fin n → R) {m : ℤ} (hm : 0 ≤ m) :
    evalHsymmInt x m = eval x (hsymm (Fin n) R m.toNat) := by
  rw [evalHsymmInt_def, TauCeti.hsymmInt_of_nonneg hm]

@[simp]
theorem evalHsymmInt_natCast {n : ℕ} (x : Fin n → R) (d : ℕ) :
    evalHsymmInt x (d : ℤ) = eval x (hsymm (Fin n) R d) := by
  rw [evalHsymmInt_def, TauCeti.hsymmInt_natCast]

/-- On zero variables `x : Fin 0 → R`, `evalHsymmInt x m = 0` for every integer `m ≥ 1`. -/
theorem evalHsymmInt_fin_zero_of_pos (x : Fin 0 → R) {m : ℤ} (hm : 1 ≤ m) :
    evalHsymmInt x m = 0 := by
  have hm0 : 0 ≤ m := by omega
  have hne : m.toNat ≠ 0 := by omega
  rw [evalHsymmInt_of_nonneg x hm0, PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm]
  simp [hne, PaperLib.Multiset.zero_hsymm]

/-- **Variable-adjoining recurrence for $H_m(\mathbf{x})$.** Over any commutative semiring `R`, for
`x : Fin n → R`, `xn : R`, and any integer `m ≥ 1`, adjoining `xn` via `Fin.snoc x xn` satisfies
`evalHsymmInt (Fin.snoc x xn) m = evalHsymmInt x m + xn * evalHsymmInt (Fin.snoc x xn) (m - 1)`. -/
theorem evalHsymmInt_snoc {n : ℕ} (x : Fin n → R) (xn : R) {m : ℤ} (hm : 1 ≤ m) :
    evalHsymmInt (Fin.snoc x xn) m =
      evalHsymmInt x m + xn * evalHsymmInt (Fin.snoc x xn) (m - 1) := by
  let d : ℕ := (m - 1).toNat
  have hm_eq : m = ((d + 1 : ℕ) : ℤ) := by omega
  have hm_sub : m - 1 = (d : ℤ) := by omega
  rw [hm_sub, hm_eq, evalHsymmInt_natCast, evalHsymmInt_natCast, evalHsymmInt_natCast,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    PaperLib.MvPolynomial.eval_hsymm_eq_multiset_hsymm,
    map_univ_val_snoc, PaperLib.Multiset.hsymm_cons]

end EvalHsymmInt

/-! ### 3. Generalized Vandermonde determinants via complete homogeneous symmetric polynomials -/

section GenVandermondeHsymm

variable {R : Type*} [CommRing R]

/-- The degree-`(n - 1)` polynomial $\prod_{i \ne r} (1 - a_i X)$ obtained by omitting the `r`-th
linear factor from $\prod_{i = 0}^{n - 1} (1 - a_i X)$. -/
private noncomputable def dropFactor {n : ℕ} (a : Fin n → R) (r : Fin n) : R[X] :=
  ∏ i ∈ Finset.univ.erase r, (1 - Polynomial.C (a i) * Polynomial.X)

private lemma coeff_dropFactor_eq_zero {n : ℕ} (a : Fin n → R) (r : Fin n) {i : ℕ} (hi : n ≤ i) :
    (dropFactor a r).coeff i = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hn : 0 < n := r.pos
  have hdeg : (dropFactor a r).natDegree ≤ ∑ _j ∈ Finset.univ.erase r, 1 := by
    refine (Polynomial.natDegree_prod_le _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    refine (Polynomial.natDegree_sub_le _ _).trans ?_
    simpa using (Polynomial.natDegree_C_mul_le (a j) Polynomial.X).trans Polynomial.natDegree_X_le
  rw [Finset.sum_const, smul_eq_mul, mul_one, Finset.card_erase_of_mem (Finset.mem_univ r),
    Finset.card_fin] at hdeg
  omega

private lemma coe_dropFactor_mul_mk_eval_hsymm {n : ℕ} (a : Fin n → R) (r : Fin n) :
    (dropFactor a r : PowerSeries R) *
        PowerSeries.mk (fun d ↦ eval a (hsymm (Fin n) R d)) =
      PowerSeries.mk fun d ↦ a r ^ d := by
  have hgen :
      PowerSeries.mk (fun d ↦ eval a (hsymm (Fin n) R d)) =
        ∏ i : Fin n, PowerSeries.mk fun d ↦ a i ^ d := by
    simpa only [aeval_eq_eval] using TauCeti.mk_aeval_hsymm_eq_prod_mk_pow (R := R) a
  rw [hgen, ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ r), dropFactor,
    ← Polynomial.coeToPowerSeries.ringHom_apply, map_prod, mul_left_comm,
    ← Finset.prod_mul_distrib, Finset.prod_eq_one fun i _ ↦ ?_, mul_one]
  rw [Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_mul, Polynomial.coe_C, Polynomial.coe_X, mul_comm,
    TauCeti.powerSeries_mk_pow_mul_one_sub_C_mul_X_eq_one]

private lemma pow_eq_sum_coeff_dropFactor_mul_evalHsymmInt {n : ℕ} (a : Fin n → R) (r : Fin n)
    (m : ℕ) :
    a r ^ m =
      ∑ i : Fin n, (dropFactor a r).coeff i * evalHsymmInt a ((m : ℤ) - (i : ℕ)) := by
  have h := congrArg (PowerSeries.coeff m) (coe_dropFactor_mul_mk_eval_hsymm a r)
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
    PowerSeries.coeff_mk] at h
  simp only [Polynomial.coeff_coe, PowerSeries.coeff_mk] at h
  rw [← h]
  have h1 :
      ∑ i ∈ Finset.range (m + 1),
          (dropFactor a r).coeff i * eval a (hsymm (Fin n) R (m - i)) =
        ∑ i ∈ Finset.range (m + 1 + n),
          (dropFactor a r).coeff i * evalHsymmInt a ((m : ℤ) - (i : ℕ)) := by
    rw [← Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_right (m + 1) n))
      fun i _ hi ↦ ?_]
    · refine Finset.sum_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_range] at hi
      rw [← evalHsymmInt_natCast, Nat.cast_sub (by omega)]
    · rw [evalHsymmInt_of_neg a (by simp at hi; omega), mul_zero]
  rw [h1, Fin.sum_univ_eq_sum_range
    (fun j : ℕ ↦ (dropFactor a r).coeff j * evalHsymmInt a ((m : ℤ) - (j : ℤ))) n]
  refine (Finset.sum_subset (Finset.range_subset_range.mpr (Nat.le_add_left n (m + 1)))
    fun i _ hi ↦ ?_).symm
  rw [coeff_dropFactor_eq_zero a r (by simpa using hi), zero_mul]

private lemma genVandermonde_eq_dropFactor_mul_evalHsymmInt {n : ℕ} (a : Fin n → R)
    (e : Fin n → ℕ) :
    Matrix.genVandermonde a e =
      Matrix.of (fun r i : Fin n ↦ (dropFactor a r).coeff (i : ℕ)) *
        Matrix.of (fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))) := by
  ext r j
  rw [Matrix.genVandermonde_apply, Matrix.mul_apply,
    pow_eq_sum_coeff_dropFactor_mul_evalHsymmInt]
  rfl

private lemma det_evalHsymmInt_id {n : ℕ} (a : Fin n → R) :
    (Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((j : ℤ) - (i : ℕ))).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular]
  · refine Finset.prod_eq_one fun i _ ↦ ?_
    simp
  · intro i j hij
    change evalHsymmInt a ((j : ℤ) - (i : ℕ)) = 0
    refine evalHsymmInt_of_neg a ?_
    have hlt : (j : ℕ) < (i : ℕ) := hij
    omega

/-- **Generalized Vandermonde determinant via complete homogeneous symmetric polynomials
(ascending-row shift).** Over any commutative ring `R`, for any evaluation vector `a : Fin n → R`
and arbitrary exponent tuple `e : Fin n → ℕ`, `(Matrix.genVandermonde a e).det` factors as the
ascending Vandermonde product `∏ r, ∏ r' ∈ Finset.Ioi r, (a r' - a r)` times the determinant of
`[evalHsymmInt a (e j - i)]_{i, j : Fin n}`. -/
theorem det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt {n : ℕ} (a : Fin n → R)
    (e : Fin n → ℕ) :
    (Matrix.genVandermonde a e).det =
      (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))).det := by
  have hstd := congrArg Matrix.det (genVandermonde_eq_dropFactor_mul_evalHsymmInt a (fun j ↦ j.1))
  rw [Matrix.genVandermonde_eq_vandermonde, Matrix.det_vandermonde, Matrix.det_mul,
    det_evalHsymmInt_id, mul_one] at hstd
  rw [genVandermonde_eq_dropFactor_mul_evalHsymmInt, Matrix.det_mul, ← hstd]

private lemma det_evalHsymmInt_macdonald_eq_neg_one_pow_mul {n : ℕ} (a : Fin n → R)
    (e : Fin n → ℕ) :
    (Matrix.of fun i j : Fin n ↦
        evalHsymmInt a ((e i : ℤ) - ((n - 1 - (j : ℕ) : ℕ) : ℤ))).det =
      (-1) ^ n.choose 2 *
        (Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))).det := by
  let M : Matrix (Fin n) (Fin n) R :=
    Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))
  have hsub :
      (Matrix.of fun i j : Fin n ↦
          evalHsymmInt a ((e i : ℤ) - ((n - 1 - (j : ℕ) : ℕ) : ℤ))) =
        Mᵀ.submatrix id Fin.revPerm := by
    ext i j
    simp only [M, Matrix.of_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
      Matrix.transpose_apply, Fin.val_rev]
    congr 2
    omega
  rw [hsub, Matrix.det_permute', Matrix.det_transpose, sign_finRevPerm]
  push_cast
  rfl

/-- **Generalized Vandermonde determinant via complete homogeneous symmetric polynomials
(Macdonald descending shift).** Over any commutative ring `R`, for any evaluation vector
`a : Fin n → R` and arbitrary exponent tuple `e : Fin n → ℕ`, `(Matrix.genVandermonde a e).det`
equals `(-1) ^ n.choose 2 * (∏ r, ∏ r' ∈ Finset.Ioi r, (a r' - a r))` times the determinant of
`[evalHsymmInt a (e i - (n - 1 - j))]_{i, j : Fin n}`. -/
theorem det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald {n : ℕ}
    (a : Fin n → R) (e : Fin n → ℕ) :
    (Matrix.genVandermonde a e).det =
      (-1) ^ n.choose 2 * (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (Matrix.of fun i j : Fin n ↦
          evalHsymmInt a ((e i : ℤ) - ((n - 1 - (j : ℕ) : ℕ) : ℤ))).det := by
  rw [det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt,
    det_evalHsymmInt_macdonald_eq_neg_one_pow_mul]
  have hsign : ((-1 : R) ^ n.choose 2) * ((-1 : R) ^ n.choose 2) = 1 := by
    rw [← mul_pow]
    norm_num
  calc
    (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))).det =
      (((-1 : R) ^ n.choose 2) * ((-1 : R) ^ n.choose 2)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (Matrix.of fun i j : Fin n ↦ evalHsymmInt a ((e j : ℤ) - (i : ℕ))).det := by
          rw [hsign, one_mul]
    _ = _ := by ring

private lemma strictAnti_add_sub_le {n : ℕ} {e : Fin n → ℕ} (he : StrictAnti e) :
    ∀ {i j : Fin n}, i ≤ j → e j + ((j : ℕ) - (i : ℕ)) ≤ e i := by
  suffices h : ∀ d : ℕ, ∀ {i j : Fin n}, i ≤ j → (j : ℕ) - (i : ℕ) = d →
      e j + d ≤ e i by
    intro i j hij
    exact h ((j : ℕ) - (i : ℕ)) hij rfl
  intro d
  induction d with
  | zero =>
    intro i j hij hd
    have heq : i = j := Fin.ext (by omega)
    subst heq
    omega
  | succ d ih =>
    intro i j hij hd
    have hlt : (i : ℕ) + 1 < n := by omega
    let i' : Fin n := ⟨(i : ℕ) + 1, hlt⟩
    have hii' : i < i' := Nat.lt_succ_self (i : ℕ)
    have hi'j : i' ≤ j := Fin.le_def.mpr (by dsimp [i']; omega)
    have hd' : (j : ℕ) - (i' : ℕ) = d := by dsimp [i']; omega
    have hstep : e i' < e i := he hii'
    have hrec : e j + d ≤ e i' := ih hi'j hd'
    omega

/-- **Jacobi–Trudi partition specialization for strictly decreasing exponents.** When
`e : Fin n → ℕ` satisfies `StrictAnti e` ($e_0 > \dots > e_{n - 1} \ge 0$), subtracting the
staircase `n - 1 - i` in `ℕ` yields an antitone partition sequence
`λ i = e i - (n - 1 - i)`, and `(Matrix.genVandermonde a e).det` equals
`(-1) ^ n.choose 2 * (∏ r, ∏ r' ∈ Finset.Ioi r, (a r' - a r))` times the Jacobi–Trudi determinant
`det [evalHsymmInt a (λ i - i + j)]_{i, j : Fin n}`. -/
theorem det_genVandermonde_of_strictAnti {n : ℕ} (a : Fin n → R) {e : Fin n → ℕ}
    (he : StrictAnti e) :
    Antitone (fun i : Fin n ↦ e i - (n - 1 - (i : ℕ))) ∧
      (Matrix.genVandermonde a e).det =
        (-1) ^ n.choose 2 * (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
          (Matrix.of fun i j : Fin n ↦
            evalHsymmInt a
              (((e i - (n - 1 - (i : ℕ)) : ℕ) : ℤ) - (i : ℕ) + (j : ℕ))).det := by
  have hlow : ∀ i : Fin n, n - 1 - (i : ℕ) ≤ e i := by
    intro i
    let last : Fin n := ⟨n - 1, by have := i.pos; omega⟩
    have hil : i ≤ last := Fin.le_def.mpr (by dsimp [last]; omega)
    have hstep := strictAnti_add_sub_le he hil
    dsimp [last] at hstep
    omega
  refine ⟨fun i j hij ↦ ?_, ?_⟩
  · dsimp only
    have hstep := strictAnti_add_sub_le he hij
    have hij' : (i : ℕ) ≤ (j : ℕ) := hij
    have hil := i.isLt
    have hjl := j.isLt
    have hi := hlow i
    have hj := hlow j
    omega
  · rw [det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald]
    congr 2
    ext i j
    simp only [Matrix.of_apply]
    congr 1
    have hi := hlow i
    have hil := i.isLt
    have hjl := j.isLt
    omega

end GenVandermondeHsymm

section ErratumCounterexamples

/-- **Sign-discrepancy witness over `ℂ` (`n = 2`, `e = ![1, 0]`, `a = ![0, 1]`).** The exponent
tuple `e = ![1, 0]` is strictly decreasing and the complex node vector `a = ![0, 1]` has distinct
entries, yet `(Matrix.genVandermonde a e).det = -1` whereas the unsigned Macdonald product
`(∏ r, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) * det [H_{e_i - (n - 1 - j)}(a)]_{i, j}` evaluates to
`1`, demonstrating that the factor `(-1) ^ n.choose 2` is indispensable. -/
theorem genVandermonde_unsigned_macdonald_counterexample_complex :
    StrictAnti (![(1 : ℕ), 0] : Fin 2 → ℕ) ∧
      Function.Injective (![(0 : ℂ), 1] : Fin 2 → ℂ) ∧
      (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det = -1 ∧
      (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
          ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
        (Matrix.of fun i j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) i : ℤ) - ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 1 ∧
      (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det ≠
        (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
            ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
          (Matrix.of fun i j : Fin 2 ↦
            evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
              (((![(1 : ℕ), 0] : Fin 2 → ℕ) i : ℤ) - ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det := by
  have h1 : evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ) 1 = 1 := by
    rw [show (1 : ℤ) = ((1 : ℕ) : ℤ) from rfl, evalHsymmInt_natCast,
      TauCeti.eval_hsymm_fin_two]
    norm_num [Finset.sum_range_succ]
  have hdet : (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det = -1 := by
    rw [Matrix.det_genVandermonde_fin_two]
    norm_num
  have hrhs :
      (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
          ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
        (Matrix.of fun i j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) i : ℤ) - ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 1 := by
    rw [← Matrix.det_vandermonde]
    simp [Matrix.det_fin_two, h1]
  refine ⟨by decide, ?_, hdet, hrhs, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [hdet, hrhs]
    norm_num

/-- **Single-index matrix degeneracy witness over `ℂ` (`n = 2`, `e = ![1, 0]`, `a = ![0, 1]`).**
The exponent tuple `e = ![1, 0]` is strictly decreasing and the complex node vector `a = ![0, 1]`
has distinct entries, yet if the complete-homogeneous matrix `[H_{e_j - (n - 1 - j)}(a)]` is
indexed solely by the column index `j` (ignoring the row index), its rows are identical so its
determinant and the right-hand side vanish, whereas `(Matrix.genVandermonde a e).det = -1`. -/
theorem genVandermonde_single_index_counterexample_complex :
    StrictAnti (![(1 : ℕ), 0] : Fin 2 → ℕ) ∧
      Function.Injective (![(0 : ℂ), 1] : Fin 2 → ℂ) ∧
      (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det = -1 ∧
      (Matrix.of fun _ j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) j : ℤ) -
              ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 0 ∧
      (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
          ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
        (Matrix.of fun _ j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) j : ℤ) -
              ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 0 ∧
      (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det ≠
        (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
            ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
          (Matrix.of fun _ j : Fin 2 ↦
            evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
              (((![(1 : ℕ), 0] : Fin 2 → ℕ) j : ℤ) -
                ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det := by
  have hdet : (Matrix.genVandermonde (![(0 : ℂ), 1] : Fin 2 → ℂ) ![1, 0]).det = -1 := by
    rw [Matrix.det_genVandermonde_fin_two]
    norm_num
  have hsingle :
      (Matrix.of fun _ j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) j : ℤ) -
              ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 0 := by
    simp [Matrix.det_fin_two]
  have hrhs :
      (∏ r : Fin 2, ∏ r' ∈ Finset.Ioi r,
          ((![(0 : ℂ), 1] : Fin 2 → ℂ) r' - (![(0 : ℂ), 1] : Fin 2 → ℂ) r)) *
        (Matrix.of fun _ j : Fin 2 ↦
          evalHsymmInt (![(0 : ℂ), 1] : Fin 2 → ℂ)
            (((![(1 : ℕ), 0] : Fin 2 → ℕ) j : ℤ) -
              ((2 - 1 - (j : ℕ) : ℕ) : ℤ))).det = 0 := by
    rw [hsingle, mul_zero]
  refine ⟨by decide, ?_, hdet, hsingle, hrhs, ?_⟩
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all
  · rw [hdet, hrhs]
    norm_num

end ErratumCounterexamples

/-! ### 4. Symmetric Cauchy–Binet determinant expansions for evaluation matrices -/

section SymmetricCauchyBinet

variable {R : Type*} [CommRing R]

/-- **Symmetric Cauchy–Binet determinant expansion (Macdonald descending shift).** Over any
commutative ring `R`, for all `k n : ℕ`, coefficient vector `α : Fin (k + 1) → R`, and evaluation
vectors `a b : Fin n → R`, `(evalMatrix (ofHomogeneousCoeff α) a b).det` equals the product of the
two Vandermonde difference products `∏ r, ∏ r' ∈ Finset.Ioi r, (a r' - a r)` and
`∏ r, ∏ r' ∈ Finset.Ioi r, (b r' - b r)` multiplied by the sum over `I : Fin n ↪o Fin (k + 1)` of
`(∏ j, α (I j)) * det [H_{(k - I u) - (n - 1 - v)}(a)] * det [H_{I u - (n - 1 - v)}(b)]`. The two
reversal signs `(-1) ^ n.choose 2` from the descending and ascending generalized Vandermonde minors
cancel identically. -/
theorem det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald {k n : ℕ}
    (α : Fin (k + 1) → R) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det =
      (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
        ∑ I : Fin n ↪o Fin (k + 1),
          (∏ j : Fin n, α (I j)) *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt a (((k - (I u : ℕ) : ℕ) : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt b ((I u : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det := by
  have hsign : ((-1 : R) ^ n.choose 2) * ((-1 : R) ^ n.choose 2) = 1 := by
    rw [← mul_pow]
    norm_num
  rw [det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [descVandermonde_submatrix_eq_genVandermonde,
    ascVandermonde_submatrix_eq_genVandermonde,
    det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald,
    det_genVandermonde_eq_neg_one_pow_mul_vandermonde_mul_det_macdonald]
  calc
    ((-1 : R) ^ n.choose 2 * (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (Matrix.of fun u v : Fin n ↦
          evalHsymmInt a (((k - (I u : ℕ) : ℕ) : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det) *
      (∏ j : Fin n, α (I j)) *
      ((-1 : R) ^ n.choose 2 * (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
        (Matrix.of fun u v : Fin n ↦
          evalHsymmInt b ((I u : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det) =
      (((-1 : R) ^ n.choose 2) * ((-1 : R) ^ n.choose 2)) *
        ((∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
          (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
          ((∏ j : Fin n, α (I j)) *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt a (((k - (I u : ℕ) : ℕ) : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt b ((I u : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det)) := by ring
    _ = _ := by rw [hsign, one_mul]

/-- **Symmetric Cauchy–Binet determinant expansion for degree-`k` homogeneous bivariate polynomials
(Macdonald descending shift).** -/
theorem det_evalMatrix_eq_vandermonde_mul_sum_macdonald {k n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) (a b : Fin n → R) :
    (evalMatrix p a b).det =
      (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
        ∑ I : Fin n ↪o Fin (k + 1),
          (∏ j : Fin n, homogeneousCoeff k p (I j)) *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt a (((k - (I u : ℕ) : ℕ) : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt b ((I u : ℤ) - ((n - 1 - (v : ℕ) : ℕ) : ℤ))).det := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_macdonald
    (homogeneousCoeff k p) a b

/-- **Symmetric Cauchy–Binet determinant expansion (ascending-row shift).** Over any commutative
ring `R`, for all `k n : ℕ`, coefficient vector `α : Fin (k + 1) → R`, and evaluation vectors
`a b : Fin n → R`, `(evalMatrix (ofHomogeneousCoeff α) a b).det` expands in terms of the
ascending-row complete-homogeneous determinants `det [H_{(k - I v) - u}(a)]_{u, v}` and
`det [H_{I v - u}(b)]_{u, v}`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt {k n : ℕ}
    (α : Fin (k + 1) → R) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det =
      (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
        ∑ I : Fin n ↪o Fin (k + 1),
          (∏ j : Fin n, α (I j)) *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt a (((k - (I v : ℕ) : ℕ) : ℤ) - (u : ℕ))).det *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt b ((I v : ℤ) - (u : ℕ))).det := by
  rw [det_evalMatrix_ofHomogeneousCoeff_eq_sum_orderEmb, Finset.mul_sum]
  refine Finset.sum_congr rfl fun I _ ↦ ?_
  rw [descVandermonde_submatrix_eq_genVandermonde,
    ascVandermonde_submatrix_eq_genVandermonde,
    det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt,
    det_genVandermonde_eq_vandermonde_mul_det_evalHsymmInt]
  ring

/-- **Symmetric Cauchy–Binet determinant expansion for degree-`k` homogeneous bivariate polynomials
(ascending-row shift).** -/
theorem det_evalMatrix_eq_vandermonde_mul_sum_evalHsymmInt {k n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) (a b : Fin n → R) :
    (evalMatrix p a b).det =
      (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (b r' - b r)) *
        ∑ I : Fin n ↪o Fin (k + 1),
          (∏ j : Fin n, homogeneousCoeff k p (I j)) *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt a (((k - (I v : ℕ) : ℕ) : ℤ) - (u : ℕ))).det *
            (Matrix.of fun u v : Fin n ↦
              evalHsymmInt b ((I v : ℤ) - (u : ℕ))).det := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_vandermonde_mul_sum_evalHsymmInt
    (homogeneousCoeff k p) a b

end SymmetricCauchyBinet

/-! ### 5. Coefficient-support rank bound, sparsity vanishing, and rectangular witness -/

section CoeffSupport

/-- The finite support $S = \{i \in \{0, \dots, k\} \mid \alpha_i \ne 0\}$ of nonzero entries of a
homogeneous coefficient tuple `α : Fin (k + 1) → R`. -/
noncomputable def coeffSupport {R : Type*} [Zero R] {k : ℕ} (α : Fin (k + 1) → R) :
    Finset (Fin (k + 1)) := by
  classical
  exact Finset.univ.filter fun i ↦ α i ≠ 0

/-- Over a carrier with decidable equality, `coeffSupport α` coincides with
`Finset.univ.filter (fun i ↦ α i ≠ 0)`. -/
theorem coeffSupport_def {R : Type*} [Zero R] [DecidableEq R] {k : ℕ} (α : Fin (k + 1) → R) :
    coeffSupport α = Finset.univ.filter fun i ↦ α i ≠ 0 := by
  ext i
  simp [coeffSupport]

@[simp, grind =]
theorem mem_coeffSupport {R : Type*} [Zero R] {k : ℕ} {α : Fin (k + 1) → R} {i : Fin (k + 1)} :
    i ∈ coeffSupport α ↔ α i ≠ 0 := by
  simp [coeffSupport]

/-- The cardinality of `coeffSupport α` is at most `k + 1`. -/
theorem card_coeffSupport_le {R : Type*} [Zero R] {k : ℕ} (α : Fin (k + 1) → R) :
    (coeffSupport α).card ≤ k + 1 := by
  simpa using Finset.card_le_univ (coeffSupport α)

/-- **Reduced Vandermonde-diagonal factorization over the coefficient support.** Deleting zero
columns restricts the inner dimension from `Fin (k + 1)` to `↥(coeffSupport α)`. -/
theorem evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport {R : Type*} [CommSemiring R]
    {k n : ℕ} (α : Fin (k + 1) → R) (a b : Fin n → R) :
    evalMatrix (ofHomogeneousCoeff α) a b =
      (descVandermonde k a).submatrix id (Subtype.val : ↥(coeffSupport α) → Fin (k + 1)) *
        (Matrix.diagonal (fun i : ↥(coeffSupport α) ↦ α i.1) *
          ((ascVandermonde k b).submatrix id
            (Subtype.val : ↥(coeffSupport α) → Fin (k + 1)))ᵀ) := by
  ext r s
  rw [evalMatrix_apply, eval_ofHomogeneousCoeff, Matrix.mul_apply]
  have hsum :
      (∑ j : ↥(coeffSupport α),
          ((descVandermonde k a).submatrix id
            (Subtype.val : ↥(coeffSupport α) → Fin (k + 1))) r j *
            (Matrix.diagonal (fun i : ↥(coeffSupport α) ↦ α i.1) *
              ((ascVandermonde k b).submatrix id
                (Subtype.val : ↥(coeffSupport α) → Fin (k + 1)))ᵀ) j s) =
        ∑ i ∈ coeffSupport α, α i * a r ^ (k - (i : ℕ)) * b s ^ (i : ℕ) := by
    rw [Finset.univ_eq_attach, ← Finset.sum_attach (coeffSupport α)
      (fun i ↦ α i * a r ^ (k - (i : ℕ)) * b s ^ (i : ℕ))]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diagonal_mul, Matrix.submatrix_apply, descVandermonde_apply,
      Matrix.transpose_apply, ascVandermonde_apply, id_eq]
    ring
  rw [hsum]
  refine (Finset.sum_subset (Finset.subset_univ _) fun i _ hi ↦ ?_).symm
  have hzero : α i = 0 := by
    classical
    exact not_ne_iff.mp (mt mem_coeffSupport.mpr hi)
  rw [hzero, zero_mul, zero_mul]

/-- **Coefficient-support rank bound.** Over any field `K`, the rank of
`evalMatrix (ofHomogeneousCoeff α) a b` is at most `min n (coeffSupport α).card`. -/
theorem rank_evalMatrix_ofHomogeneousCoeff_le_min {K : Type*} [Field K] {k n : ℕ}
    (α : Fin (k + 1) → K) (a b : Fin n → K) :
    (evalMatrix (ofHomogeneousCoeff α) a b).rank ≤ min n (coeffSupport α).card := by
  refine le_min (Matrix.rank_le_height _) ?_
  rw [evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport]
  refine (Matrix.rank_mul_le_left _ _).trans ?_
  simpa using Matrix.rank_le_card_width
    ((descVandermonde k a).submatrix id (Subtype.val : ↥(coeffSupport α) → Fin (k + 1)))

/-- **Coefficient-support rank bound for degree-`k` homogeneous bivariate polynomials.** Over any
field `K`, for `p : MvPolynomial (Fin 2) K` homogeneous of degree `k`,
`(evalMatrix p a b).rank ≤ min n (coeffSupport (homogeneousCoeff k p)).card`. -/
theorem rank_evalMatrix_le_min {K : Type*} [Field K] {k n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hp : p.IsHomogeneous k) (a b : Fin n → K) :
    (evalMatrix p a b).rank ≤ min n (coeffSupport (homogeneousCoeff k p)).card := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact rank_evalMatrix_ofHomogeneousCoeff_le_min (homogeneousCoeff k p) a b

/-- **Sparsity determinant vanishing.** Over any commutative ring `R`, if the number of nonzero
coefficients `(coeffSupport α).card` is strictly less than the evaluation dimension `n`, then
`(evalMatrix (ofHomogeneousCoeff α) a b).det = 0`. -/
theorem det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_card_coeffSupport_lt {R : Type*} [CommRing R]
    {k n : ℕ} {α : Fin (k + 1) → R} (hS : (coeffSupport α).card < n) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det = 0 := by
  rw [evalMatrix_ofHomogeneousCoeff_eq_submatrix_coeffSupport]
  refine Matrix.det_mul_eq_zero_of_card_lt _ _ ?_
  simpa using hS

/-- **Sparsity determinant vanishing for degree-`k` homogeneous bivariate polynomials.** Over any
commutative ring `R`, if `p` is homogeneous of degree `k` and has strictly fewer than `n` nonzero
coefficients, then `(evalMatrix p a b).det = 0`. -/
theorem det_evalMatrix_eq_zero_of_card_coeffSupport_lt {R : Type*} [CommRing R]
    {k n : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k)
    (hS : (coeffSupport (homogeneousCoeff k p)).card < n) (a b : Fin n → R) :
    (evalMatrix p a b).det = 0 := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_card_coeffSupport_lt hS a b

/-- **Non-degenerate rectangular witness over `ℂ` (`k = 3`, `n = 2 < k + 1`).** For the cubic
homogeneous polynomial $2 x^3 + 3 x^2 y + 5 x y^2 + 7 y^3$ (`α = ![2, 3, 5, 7]`) evaluated at
`a = ![1, 2]` and `b = ![3, 5]`, the `2 × 2` evaluation matrix has entries `245, 1017, 331, 1201`
and nonzero determinant `-42382`. -/
theorem det_evalMatrix_rectangular_complex_witness :
    (evalMatrix (ofHomogeneousCoeff (![(2 : ℂ), 3, 5, 7] : Fin 4 → ℂ))
        ![(1 : ℂ), 2] ![(3 : ℂ), 5]).det = -42382 ∧
      (evalMatrix (ofHomogeneousCoeff (![(2 : ℂ), 3, 5, 7] : Fin 4 → ℂ))
        ![(1 : ℂ), 2] ![(3 : ℂ), 5]).det ≠ 0 := by
  have hdet :
      (evalMatrix (ofHomogeneousCoeff (![(2 : ℂ), 3, 5, 7] : Fin 4 → ℂ))
        ![(1 : ℂ), 2] ![(3 : ℂ), 5]).det = -42382 := by
    rw [Matrix.det_fin_two]
    simp only [evalMatrix_apply, eval_ofHomogeneousCoeff, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one]
    repeat rw [Fin.sum_univ_four]
    norm_num
  exact ⟨hdet, hdet ▸ by norm_num⟩

end CoeffSupport

end Papers.arxiv_2601_17626
