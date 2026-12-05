module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Wannarut Rungrottheera,
   "Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications",
   arXiv:2601.17626 (v1), https://arxiv.org/abs/2601.17626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Basic
public import Papers.arxiv_2601_17626.Defs

/-!
# Sum-Form Evaluation Determinants and Linear Equivariance

This module formalizes Sections 3.1 and 3.2 (and the accompanying complex $\mathrm{GL}_2$
evaluation witness) of Somphong Jitman and Wannarut Rungrottheera, *Explicit Determinants of
Homogeneous Polynomial Evaluation Matrices and Applications* (`arXiv:2601.17626v1`):

1. **Sum-form bivariate polynomials $p(x, y) = f(x + y)$ (Section 3.1)**:
   `Papers.arxiv_2601_17626.toSumForm`, `Papers.arxiv_2601_17626.totalDegree_toSumForm_le`,
   `Papers.arxiv_2601_17626.sumFormCoreMatrix`, Vandermonde factorizations
   `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_ascVandermonde_mul` and
   `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_descVandermonde_mul`, core determinant
   formulas (including initial/tail submatrix determinants for rectangular minors), closed-form
   evaluation determinants `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_of_eq`,
   leading-monomial invariance `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_eq_monomial`, and
   homogeneity characterizations `Papers.arxiv_2601_17626.isHomogeneous_toSumForm_iff` and
   `Papers.arxiv_2601_17626.exists_isHomogeneous_toSumForm_iff`.
2. **Equivariance under linear changes of variables (Section 3.2)**:
   `Papers.arxiv_2601_17626.linearChange`,
   `Papers.arxiv_2601_17626.isHomogeneous_linearChange`, node-scaling equivariance
   `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm` and
   `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm_eq_smul`, determinant scaling
   `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_of_eq`, and the combined
   explicit formula `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_explicit`.
3. **Concrete intended-domain witness**:
   `Papers.arxiv_2601_17626.complex_sumForm_gl2_witness`.

## Main declarations

* `Papers.arxiv_2601_17626.toSumForm`,
  `Papers.arxiv_2601_17626.sumFormCoreMatrix`,
  `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_ascVandermonde_mul`,
  `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_descVandermonde_mul`,
  `Papers.arxiv_2601_17626.initOrderEmb`,
  `Papers.arxiv_2601_17626.tailOrderEmb`,
  `Papers.arxiv_2601_17626.det_submatrix_revPerm_init_tail_sumFormCoreMatrix`,
  `Papers.arxiv_2601_17626.det_submatrix_init_tail_sumFormCoreMatrix`,
  `Papers.arxiv_2601_17626.det_submatrix_revPerm_sumFormCoreMatrix`,
  `Papers.arxiv_2601_17626.det_sumFormCoreMatrix`
* `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_succ_of_natDegree_le`,
  `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_eq_monomial_of_natDegree_le`,
  `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_eq_monomial`,
  `Papers.arxiv_2601_17626.isHomogeneous_toSumForm_iff`,
  `Papers.arxiv_2601_17626.exists_isHomogeneous_toSumForm_iff`
* `Papers.arxiv_2601_17626.linearChange`,
  `Papers.arxiv_2601_17626.isHomogeneous_linearChange`,
  `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm`,
  `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm_eq_smul`,
  `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_of_natDegree_le`,
  `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_succ`,
  `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_of_eq`,
  `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_explicit`
* `Papers.arxiv_2601_17626.complex_sumForm_gl2_witness`

## Source correspondence

* Section 3.1 (`\label{subsec:closed-form-sum}`, lines 580–689):
  - Equation (4) (`\label{eq:lin}`, lines 632–644):
    `Papers.arxiv_2601_17626.toSumForm`,
    `Papers.arxiv_2601_17626.sumFormCoreMatrix`,
    `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_ascVandermonde_mul`,
    `Papers.arxiv_2601_17626.evalMatrix_toSumForm_eq_descVandermonde_mul`,
    `Papers.arxiv_2601_17626.det_submatrix_revPerm_sumFormCoreMatrix`,
    `Papers.arxiv_2601_17626.det_sumFormCoreMatrix`
  - Proposition 3.1 (`\label{prop:resultant-form}`, lines 593–600):
    `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_succ_of_natDegree_le`,
    `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_succ`,
    `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_of_eq`
  - Corollary 3.2 (unlabelled, lines 680–684):
    `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_eq_monomial_of_natDegree_le`,
    `Papers.arxiv_2601_17626.det_evalMatrix_toSumForm_eq_monomial`
  - Remark 3.1 (unlabelled, lines 686–688):
    `Papers.arxiv_2601_17626.isHomogeneous_toSumForm_iff`,
    `Papers.arxiv_2601_17626.exists_isHomogeneous_toSumForm_iff`
* Section 3.2 (`\label{subsec:equivariance}`, lines 692–744):
  - Proposition 3.3 (`\label{prop:GL2-sum}`, lines 702–718) and line 742:
    `Papers.arxiv_2601_17626.linearChange`,
    `Papers.arxiv_2601_17626.isHomogeneous_linearChange`,
    `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm`,
    `Papers.arxiv_2601_17626.evalMatrix_linearChange_toSumForm_eq_smul`,
    `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_succ`,
    `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_of_eq`,
    `Papers.arxiv_2601_17626.det_evalMatrix_linearChange_toSumForm_explicit`
* Concrete intended-domain witness:
  `Papers.arxiv_2601_17626.complex_sumForm_gl2_witness`

## Formalization Notes

None.
-/

public section

open scoped Matrix Polynomial

namespace Papers.arxiv_2601_17626

/-! ### 1. Sum-form polynomials $p(x, y) = f(x + y)$ and Section 3.1 formulas -/

section SumFormDefs

variable {R : Type*} [CommSemiring R]

/-- The sum-form bivariate polynomial $p(x, y) = f(x + y)$ in `MvPolynomial (Fin 2) R` associated
with a univariate polynomial `f : R[X]`. -/
noncomputable def toSumForm (f : R[X]) : MvPolynomial (Fin 2) R :=
  Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) f

/-- Definitional unfolding of `toSumForm`. -/
theorem toSumForm_def (f : R[X]) :
    toSumForm f = Polynomial.aeval (MvPolynomial.X 0 + MvPolynomial.X 1) f := by
  rfl

/-- Evaluating `toSumForm f` at `![x, y]` equals `f.eval (x + y)`. -/
@[simp, grind =]
theorem eval_toSumForm (f : R[X]) (x y : R) :
    MvPolynomial.eval ![x, y] (toSumForm f) = f.eval (x + y) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [toSumForm_def, map_add, map_add, Polynomial.eval_add, ← toSumForm_def, ← toSumForm_def,
      hp, hq]
  | monomial m c =>
    simp [toSumForm_def, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- Entrywise evaluation of `evalMatrix (toSumForm f) a b` at `(r, s)` equals
`f.eval (a r + b s)`. -/
@[grind =]
theorem evalMatrix_toSumForm_apply {n : ℕ} (f : R[X]) (a b : Fin n → R) (r s : Fin n) :
    evalMatrix (toSumForm f) a b r s = f.eval (a r + b s) := by
  rw [evalMatrix_apply, eval_toSumForm]

/-- `toSumForm` maps `0` to `0`. -/
@[simp]
theorem toSumForm_zero : toSumForm (0 : R[X]) = 0 := by
  simp [toSumForm_def]

/-- `toSumForm` maps `1` to `1`. -/
@[simp]
theorem toSumForm_one : toSumForm (1 : R[X]) = 1 := by
  simp [toSumForm_def]

/-- `toSumForm` maps `Polynomial.C c` to `MvPolynomial.C c`. -/
@[simp]
theorem toSumForm_C (c : R) : toSumForm (Polynomial.C c) = MvPolynomial.C c := by
  simp [toSumForm_def]

/-- `toSumForm` maps `Polynomial.X` to `MvPolynomial.X 0 + MvPolynomial.X 1`. -/
@[simp]
theorem toSumForm_X : toSumForm (Polynomial.X : R[X]) = MvPolynomial.X 0 + MvPolynomial.X 1 := by
  simp [toSumForm_def]

/-- `toSumForm` commutes with polynomial addition. -/
theorem toSumForm_add (f g : R[X]) : toSumForm (f + g) = toSumForm f + toSumForm g := by
  rw [toSumForm_def, toSumForm_def, toSumForm_def, map_add]

/-- `toSumForm` commutes with polynomial multiplication. -/
theorem toSumForm_mul (f g : R[X]) : toSumForm (f * g) = toSumForm f * toSumForm g := by
  rw [toSumForm_def, toSumForm_def, toSumForm_def, map_mul]

/-- `toSumForm` commutes with natural-number powers. -/
theorem toSumForm_pow (f : R[X]) (m : ℕ) : toSumForm (f ^ m) = toSumForm f ^ m := by
  rw [toSumForm_def, toSumForm_def, map_pow]

/-- Ring-homomorphism naturality for `toSumForm`. -/
@[simp]
theorem map_toSumForm {S : Type*} [CommSemiring S] (φ : R →+* S) (f : R[X]) :
    MvPolynomial.map φ (toSumForm f) = toSumForm (f.map φ) := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [Polynomial.map_add, toSumForm_add, toSumForm_add, map_add, hp, hq]
  | monomial m c =>
    simp [toSumForm_def, ← Polynomial.C_mul_X_pow_eq_monomial]

private lemma aeval_X_zero_toSumForm (f : R[X]) :
    MvPolynomial.aeval ![Polynomial.X, (0 : R[X])] (toSumForm f) = f := by
  induction f using Polynomial.induction_on' with
  | add p q hp hq =>
    rw [toSumForm_add, map_add, hp, hq]
  | monomial m c =>
    simp [toSumForm_def, ← Polynomial.C_mul_X_pow_eq_monomial]

/-- The sum-form embedding `toSumForm` is injective over any commutative semiring. -/
theorem toSumForm_injective : Function.Injective (toSumForm (R := R)) := by
  intro f g h
  have := congr_arg (MvPolynomial.aeval ![Polynomial.X, (0 : R[X])]) h
  rwa [aeval_X_zero_toSumForm, aeval_X_zero_toSumForm] at this

private lemma totalDegree_X_le_one (j : Fin 2) :
    (MvPolynomial.X j : MvPolynomial (Fin 2) R).totalDegree ≤ 1 := by
  simpa [MvPolynomial.X] using MvPolynomial.totalDegree_monomial_le (Finsupp.single j 1) (1 : R)

/-- The total degree of `toSumForm f` is at most `f.natDegree`. -/
theorem totalDegree_toSumForm_le (f : R[X]) :
    (toSumForm f).totalDegree ≤ f.natDegree := by
  conv_lhs => rw [f.as_sum_support_C_mul_X_pow]
  rw [toSumForm_def, map_sum]
  refine MvPolynomial.totalDegree_finsetSum_le fun i hi ↦ ?_
  simp only [map_mul, Polynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow, Polynomial.aeval_X]
  have hlin : (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R).totalDegree ≤ 1 :=
    (MvPolynomial.totalDegree_add _ _).trans (max_le (totalDegree_X_le_one 0)
      (totalDegree_X_le_one 1))
  calc
    (MvPolynomial.C (f.coeff i) *
        (MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ i).totalDegree
      ≤ (MvPolynomial.C (f.coeff i) : MvPolynomial (Fin 2) R).totalDegree +
          ((MvPolynomial.X 0 + MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^ i).totalDegree :=
        MvPolynomial.totalDegree_mul _ _
    _ ≤ i * 1 := by
        rw [MvPolynomial.totalDegree_C, zero_add]
        exact (MvPolynomial.totalDegree_pow _ _).trans (Nat.mul_le_mul_left i hlin)
    _ ≤ f.natDegree := by
        rw [mul_one]
        exact Polynomial.le_natDegree_of_mem_supp i hi

/-- The `(k + 1) × (k + 1)` core coefficient-binomial matrix $C_f$ associated with `f : R[X]` at
truncation degree `k`, with `(i, j)`-entry `f.coeff (i + j) * (i + j).choose i`. -/
def sumFormCoreMatrix (k : ℕ) (f : R[X]) : Matrix (Fin (k + 1)) (Fin (k + 1)) R :=
  Matrix.of fun (i j : Fin (k + 1)) ↦
    f.coeff ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R)

/-- Definitional unfolding of `sumFormCoreMatrix`. -/
theorem sumFormCoreMatrix_def (k : ℕ) (f : R[X]) :
    sumFormCoreMatrix k f =
      Matrix.of fun (i j : Fin (k + 1)) ↦
        f.coeff ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R) := by
  rfl

/-- Entrywise formula for `sumFormCoreMatrix k f i j`. -/
@[simp, grind =]
theorem sumFormCoreMatrix_apply (k : ℕ) (f : R[X]) (i j : Fin (k + 1)) :
    sumFormCoreMatrix k f i j =
      f.coeff ((i : ℕ) + (j : ℕ)) * (((i : ℕ) + (j : ℕ)).choose (i : ℕ) : R) := by
  rfl

/-- Ring-homomorphism naturality for `sumFormCoreMatrix`. -/
theorem map_sumFormCoreMatrix {S : Type*} [CommSemiring S] (φ : R →+* S) (k : ℕ) (f : R[X]) :
    φ.mapMatrix (sumFormCoreMatrix k f) = sumFormCoreMatrix k (f.map φ) := by
  ext i j
  simp

/-- Ascending Vandermonde factorization of `evalMatrix (toSumForm f) a b` when `f.natDegree ≤ k`:
$A_{\mathbf{a}, \mathbf{b}}(f(x + y)) = W_{\mathbf{a}}^{(k)} C_f (W_{\mathbf{b}}^{(k)})^T$. -/
theorem evalMatrix_toSumForm_eq_ascVandermonde_mul {n k : ℕ} {f : R[X]} (hf : f.natDegree ≤ k)
    (a b : Fin n → R) :
    evalMatrix (toSumForm f) a b =
      ascVandermonde k a * sumFormCoreMatrix k f * (ascVandermonde k b)ᵀ := by
  ext r s
  rw [evalMatrix_toSumForm_apply, Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hf)]
  have hexp :
      ∑ m ∈ Finset.range (k + 1), f.coeff m * (a r + b s) ^ m =
        ∑ p ∈ (Finset.range (k + 1) ×ˢ Finset.range (k + 1)).filter
            (fun p : ℕ × ℕ ↦ p.2 ≤ p.1),
          f.coeff p.1 * (p.1.choose p.2 : R) * a r ^ p.2 * b s ^ (p.1 - p.2) := by
    rw [Finset.sum_filter, Finset.sum_product]
    refine Finset.sum_congr rfl fun m hm ↦ ?_
    have hm_lt : m < k + 1 := Finset.mem_range.mp hm
    rw [(Commute.all (a r) (b s)).add_pow, Finset.mul_sum, ← Finset.sum_filter]
    have hsub : (Finset.range (k + 1)).filter (fun i ↦ i ≤ m) = Finset.range (m + 1) := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_range]
      omega
    rw [hsub]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    ring
  let term (ij : Fin (k + 1) × Fin (k + 1)) : R :=
    f.coeff ((ij.1 : ℕ) + (ij.2 : ℕ)) * (((ij.1 : ℕ) + (ij.2 : ℕ)).choose (ij.1 : ℕ) : R) *
      a r ^ (ij.1 : ℕ) * b s ^ (ij.2 : ℕ)
  have hrhs :
      (ascVandermonde k a * sumFormCoreMatrix k f * (ascVandermonde k b)ᵀ) r s =
        ∑ ij ∈ (Finset.univ : Finset (Fin (k + 1))) ×ˢ (Finset.univ : Finset (Fin (k + 1))),
          term ij := by
    rw [Matrix.mul_apply]
    simp only [Matrix.mul_apply, ascVandermonde_apply, sumFormCoreMatrix_apply,
      Matrix.transpose_apply, Finset.sum_mul]
    rw [Finset.sum_comm, ← Finset.sum_product']
    refine Finset.sum_congr rfl fun ij _ ↦ ?_
    dsimp [term]
    ring
  have hfilt :
      (∑ ij ∈ (Finset.univ : Finset (Fin (k + 1))) ×ˢ (Finset.univ : Finset (Fin (k + 1))),
          term ij) =
        ∑ ij ∈ ((Finset.univ : Finset (Fin (k + 1))) ×ˢ
            (Finset.univ : Finset (Fin (k + 1)))).filter (fun ij ↦ (ij.1 : ℕ) + (ij.2 : ℕ) ≤ k),
          term ij := by
    refine (Finset.sum_filter_of_ne fun ij _ hne ↦ ?_).symm
    by_contra hgt
    have hlt : f.natDegree < (ij.1 : ℕ) + (ij.2 : ℕ) := by omega
    dsimp [term] at hne
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hlt, zero_mul, zero_mul, zero_mul] at hne
    exact hne rfl
  rw [hexp, hrhs, hfilt]
  refine Finset.sum_bij'
    (fun p hp ↦
      have hm : p.1 < k + 1 :=
        Finset.mem_range.mp (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1
      (⟨p.2, by have := (Finset.mem_filter.mp hp).2; omega⟩, ⟨p.1 - p.2, by omega⟩))
    (fun ij _ ↦ ((ij.1 : ℕ) + (ij.2 : ℕ), (ij.1 : ℕ)))
    (fun p hp ↦ ?_) (fun ij hij ↦ ?_) (fun p hp ↦ ?_) (fun ij _ ↦ ?_) (fun p hp ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range] at hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_univ, and_self, true_and]
    omega
  · simp only [Finset.mem_filter] at hij
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_range]
    omega
  · simp only [Finset.mem_filter] at hp
    ext <;> dsimp; omega
  · ext <;> dsimp; omega
  · simp only [Finset.mem_filter] at hp
    dsimp [term]
    rw [Nat.add_sub_of_le hp.2]

/-- Descending-and-ascending Vandermonde factorization of `evalMatrix (toSumForm f) a b` when
`f.natDegree ≤ k`:
$A_{\mathbf{a}, \mathbf{b}}(f(x + y)) = V_{\mathbf{a}}^{(k)} (R C_f) (W_{\mathbf{b}}^{(k)})^T$. -/
theorem evalMatrix_toSumForm_eq_descVandermonde_mul {n k : ℕ} {f : R[X]} (hf : f.natDegree ≤ k)
    (a b : Fin n → R) :
    evalMatrix (toSumForm f) a b =
      descVandermonde k a * (sumFormCoreMatrix k f).submatrix Fin.revPerm id *
        (ascVandermonde k b)ᵀ := by
  rw [evalMatrix_toSumForm_eq_ascVandermonde_mul hf a b]
  congr 1
  ext r j
  rw [Matrix.mul_apply, Matrix.mul_apply,
    ← Equiv.sum_comp (Fin.revPerm : Fin (k + 1) ≃ Fin (k + 1))]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ascVandermonde_apply, descVandermonde_apply, Matrix.submatrix_apply,
    Fin.revPerm_apply, id_eq, Fin.val_rev]
  congr 2
  omega

/-- Over any commutative semiring, `toSumForm f` is homogeneous of degree `k` if and only if
`f = Polynomial.C (f.coeff k) * Polynomial.X ^ k`. -/
theorem isHomogeneous_toSumForm_iff {k : ℕ} {f : R[X]} :
    (toSumForm f).IsHomogeneous k ↔ f = Polynomial.C (f.coeff k) * Polynomial.X ^ k := by
  refine ⟨fun hp ↦ ?_, fun hf ↦ ?_⟩
  · have hrec := (congr_arg (MvPolynomial.aeval ![Polynomial.X, (0 : R[X])])
      (ofHomogeneousCoeff_homogeneousCoeff hp)).symm
    rw [aeval_X_zero_toSumForm, ofHomogeneousCoeff_def, map_sum] at hrec
    have hsum :
        (∑ i : Fin (k + 1),
          (MvPolynomial.aeval ![Polynomial.X, (0 : R[X])])
            (MvPolynomial.C (homogeneousCoeff k (toSumForm f) i) *
              MvPolynomial.X 0 ^ (k - (i : ℕ)) * MvPolynomial.X 1 ^ (i : ℕ))) =
        Polynomial.C (homogeneousCoeff k (toSumForm f) 0) * Polynomial.X ^ k := by
      rw [Finset.sum_eq_single (0 : Fin (k + 1))]
      · simp
      · intro i _ hi
        simp [zero_pow (Fin.val_ne_of_ne hi)]
      · simp
    rw [hsum] at hrec
    have hck : f.coeff k = homogeneousCoeff k (toSumForm f) 0 := by
      conv_lhs => rw [hrec]
      simp
    rw [← hck] at hrec
    exact hrec
  · rw [hf, toSumForm_mul, toSumForm_C, toSumForm_pow, toSumForm_X,
      add_X_zero_X_one_pow, C_mul_ofHomogeneousCoeff]
    exact isHomogeneous_ofHomogeneousCoeff _

/-- Over any commutative semiring, `toSumForm f` is homogeneous (of some degree) if and only if
`f` is a scalar multiple `Polynomial.C c * Polynomial.X ^ k` of a single monomial. -/
theorem exists_isHomogeneous_toSumForm_iff {f : R[X]} :
    (∃ k, (toSumForm f).IsHomogeneous k) ↔ ∃ k c, f = Polynomial.C c * Polynomial.X ^ k := by
  refine ⟨fun ⟨k, hk⟩ ↦ ⟨k, f.coeff k, isHomogeneous_toSumForm_iff.mp hk⟩, ?_⟩
  rintro ⟨k, c, rfl⟩
  refine ⟨k, ?_⟩
  rw [toSumForm_mul, toSumForm_C, toSumForm_pow, toSumForm_X,
    add_X_zero_X_one_pow, C_mul_ofHomogeneousCoeff]
  exact isHomogeneous_ofHomogeneousCoeff _

end SumFormDefs

section SumFormDet

variable {R : Type*} [CommRing R]

/-- Order embedding selecting the initial `n` indices `0, ..., n - 1` of `Fin (k + 1)` when
`n ≤ k + 1`. -/
@[expose]
def initOrderEmb {n k : ℕ} (hn : n ≤ k + 1) : Fin n ↪o Fin (k + 1) where
  toFun u := ⟨(u : ℕ), by omega⟩
  inj' _ _ h := Fin.ext (Fin.mk.inj h)
  map_rel_iff' := Iff.rfl

/-- Order embedding selecting the trailing `n` indices `k + 1 - n, ..., k` of `Fin (k + 1)` when
`n ≤ k + 1`. -/
@[expose]
def tailOrderEmb {n k : ℕ} (hn : n ≤ k + 1) : Fin n ↪o Fin (k + 1) where
  toFun v := ⟨k + 1 - n + (v : ℕ), by omega⟩
  inj' _ _ h := Fin.ext (by have := Fin.mk.inj h; omega)
  map_rel_iff' {u v} := by
    change k + 1 - n + (u : ℕ) ≤ k + 1 - n + (v : ℕ) ↔ u ≤ v
    rw [← Fin.val_fin_le]
    omega

/-- Coercion of `initOrderEmb hn u` to `ℕ` equals `(u : ℕ)`. -/
@[simp]
theorem coe_initOrderEmb_val {n k : ℕ} (hn : n ≤ k + 1) (u : Fin n) :
    ((initOrderEmb hn u) : ℕ) = (u : ℕ) :=
  rfl

/-- Coercion of `tailOrderEmb hn v` to `ℕ` equals `k + 1 - n + (v : ℕ)`. -/
@[simp]
theorem coe_tailOrderEmb_val {n k : ℕ} (hn : n ≤ k + 1) (v : Fin n) :
    ((tailOrderEmb hn v) : ℕ) = k + 1 - n + (v : ℕ) :=
  rfl

/-- Determinant of the row-reversed `(initOrderEmb hn, tailOrderEmb hn)` submatrix of
`sumFormCoreMatrix k f` when `n ≤ k + 1` and `f.natDegree ≤ k`. -/
theorem det_submatrix_revPerm_init_tail_sumFormCoreMatrix {n k : ℕ} (hn : n ≤ k + 1)
    {f : R[X]} (hf : f.natDegree ≤ k) :
    (((sumFormCoreMatrix k f).submatrix (initOrderEmb hn) (tailOrderEmb hn)).submatrix
        Fin.revPerm id).det =
      f.coeff k ^ n * ∏ u : Fin n, (k.choose (u : ℕ) : R) := by
  set M : Matrix (Fin n) (Fin n) R :=
    ((sumFormCoreMatrix k f).submatrix (initOrderEmb hn) (tailOrderEmb hn)).submatrix
      Fin.revPerm id
  have hlow : M.IsLowerTriangular := by
    intro u v huv
    have hlt : (u : ℕ) < (v : ℕ) := huv
    simp only [M, Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, sumFormCoreMatrix_apply,
      coe_initOrderEmb_val, coe_tailOrderEmb_val, Fin.val_rev]
    have hdeg : f.natDegree < n - ((u : ℕ) + 1) + (k + 1 - n + (v : ℕ)) := by omega
    rw [Polynomial.coeff_eq_zero_of_natDegree_lt hdeg, zero_mul]
  rw [Matrix.det_of_isLowerTriangular M hlow]
  have hdiag : ∀ u : Fin n,
      M u u = f.coeff k * (k.choose (Fin.revPerm u : ℕ) : R) := by
    intro u
    simp only [M, Matrix.submatrix_apply, Fin.revPerm_apply, id_eq, sumFormCoreMatrix_apply,
      coe_initOrderEmb_val, coe_tailOrderEmb_val]
    have hsum : (u.rev : ℕ) + (k + 1 - n + (u : ℕ)) = k := by
      rw [Fin.val_rev]
      omega
    rw [hsum]
  simp_rw [hdiag, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin]
  congr 1
  exact Equiv.prod_comp (Fin.revPerm : Fin n ≃ Fin n) (fun w : Fin n ↦ (k.choose (w : ℕ) : R))

/-- Determinant of the `(initOrderEmb hn, tailOrderEmb hn)` submatrix of `sumFormCoreMatrix k f`
when `n ≤ k + 1` and `f.natDegree ≤ k`. -/
theorem det_submatrix_init_tail_sumFormCoreMatrix {n k : ℕ} (hn : n ≤ k + 1) {f : R[X]}
    (hf : f.natDegree ≤ k) :
    ((sumFormCoreMatrix k f).submatrix (initOrderEmb hn) (tailOrderEmb hn)).det =
      (-1) ^ n.choose 2 * (f.coeff k ^ n * ∏ u : Fin n, (k.choose (u : ℕ) : R)) := by
  have hrev := det_submatrix_revPerm_init_tail_sumFormCoreMatrix hn hf
  rw [Matrix.det_permute, sign_finRevPerm] at hrev
  have hmul := congr_arg (fun x : R ↦ (-1 : R) ^ n.choose 2 * x) hrev
  push_cast at hmul
  have hsign : (-1 : R) ^ n.choose 2 * ((-1 : R) ^ n.choose 2 *
      ((sumFormCoreMatrix k f).submatrix (initOrderEmb hn) (tailOrderEmb hn)).det) =
      ((sumFormCoreMatrix k f).submatrix (initOrderEmb hn) (tailOrderEmb hn)).det := by
    rw [← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]
  rwa [hsign] at hmul

private lemma submatrix_init_tail_self (k : ℕ) (f : R[X]) :
    (sumFormCoreMatrix k f).submatrix (initOrderEmb (le_refl (k + 1)))
      (tailOrderEmb (le_refl (k + 1))) = sumFormCoreMatrix k f := by
  ext i j
  rw [Matrix.submatrix_apply]
  congr 1; apply Fin.ext; simp

/-- Determinant of the row-reversed core coefficient-binomial matrix `sumFormCoreMatrix k f` when
`f.natDegree ≤ k`. -/
theorem det_submatrix_revPerm_sumFormCoreMatrix {k : ℕ} {f : R[X]} (hf : f.natDegree ≤ k) :
    ((sumFormCoreMatrix k f).submatrix Fin.revPerm id).det =
      f.coeff k ^ (k + 1) * ∏ i : Fin (k + 1), (k.choose (i : ℕ) : R) := by
  simpa [submatrix_init_tail_self k f] using
    det_submatrix_revPerm_init_tail_sumFormCoreMatrix (le_refl (k + 1)) hf

/-- Determinant of `sumFormCoreMatrix k f` when `f.natDegree ≤ k`:
$\det(C_f) = \alpha_k^{k + 1} (-1)^{\binom{k + 1}{2}} \prod_{i = 0}^k \binom{k}{i}$. -/
theorem det_sumFormCoreMatrix {k : ℕ} {f : R[X]} (hf : f.natDegree ≤ k) :
    (sumFormCoreMatrix k f).det =
      f.coeff k ^ (k + 1) * (-1) ^ (k + 1).choose 2 *
        ∏ i : Fin (k + 1), (k.choose (i : ℕ) : R) := by
  have h := det_submatrix_init_tail_sumFormCoreMatrix (le_refl (k + 1)) hf
  rw [submatrix_init_tail_self k f] at h
  rw [h]
  ring

/-- Closed-form determinant of the `(k + 1) × (k + 1)` evaluation matrix of `toSumForm f` for any
polynomial `f : R[X]` with `f.natDegree ≤ k`. -/
theorem det_evalMatrix_toSumForm_succ_of_natDegree_le {k : ℕ} {f : R[X]} (hf : f.natDegree ≤ k)
    (a b : Fin (k + 1) → R) :
    (evalMatrix (toSumForm f) a b).det =
      f.coeff k ^ (k + 1) * (-1) ^ (k + 1).choose 2 *
        (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
        (∏ r : Fin (k + 1), ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ s : Fin (k + 1), ∏ s' ∈ Finset.Ioi s, (b s' - b s)) := by
  rw [evalMatrix_toSumForm_eq_descVandermonde_mul hf a b, Matrix.det_mul, Matrix.det_mul,
    Matrix.det_transpose, det_descVandermonde_succ,
    det_submatrix_revPerm_sumFormCoreMatrix hf, det_ascVandermonde_succ]
  ring

/-- Closed-form determinant of the `(k + 1) × (k + 1)` evaluation matrix of `toSumForm f` for a
degree-`k` polynomial `f : R[X]` (`f.degree = k`). -/
theorem det_evalMatrix_toSumForm_succ {k : ℕ} {f : R[X]} (hf : f.degree = k)
    (a b : Fin (k + 1) → R) :
    (evalMatrix (toSumForm f) a b).det =
      f.leadingCoeff ^ (k + 1) * (-1) ^ (k + 1).choose 2 *
        (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
        (∏ r : Fin (k + 1), ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ s : Fin (k + 1), ∏ s' ∈ Finset.Ioi s, (b s' - b s)) := by
  have hk : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hf
  rw [det_evalMatrix_toSumForm_succ_of_natDegree_le hk.le a b, Polynomial.leadingCoeff, hk]

/-- Closed-form determinant of the `n × n` evaluation matrix of `toSumForm f` when `n = k + 1` and
`f.degree = k`:
$\det(A_{\mathbf{a}, \mathbf{b}}(f(x + y))) = \alpha_k^n (-1)^{\binom{n}{2}}
\prod_{i = 0}^k \binom{k}{i} \prod_{r < r'} (a_{r'} - a_r) \prod_{s < s'} (b_{s'} - b_s)$. -/
theorem det_evalMatrix_toSumForm_of_eq {n k : ℕ} (hn : n = k + 1) {f : R[X]} (hf : f.degree = k)
    (a b : Fin n → R) :
    (evalMatrix (toSumForm f) a b).det =
      f.leadingCoeff ^ n * (-1) ^ n.choose 2 *
        (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
        (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
        (∏ s : Fin n, ∏ s' ∈ Finset.Ioi s, (b s' - b s)) := by
  subst hn
  exact det_evalMatrix_toSumForm_succ hf a b

/-- When `f.natDegree ≤ k`, the `(k + 1) × (k + 1)` evaluation determinant of `toSumForm f` depends
only on the degree-`k` term `Polynomial.C (f.coeff k) * Polynomial.X ^ k` and is independent of
lower-degree coefficients. -/
theorem det_evalMatrix_toSumForm_eq_monomial_of_natDegree_le {k : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ k) (a b : Fin (k + 1) → R) :
    (evalMatrix (toSumForm f) a b).det =
      (evalMatrix (toSumForm (Polynomial.C (f.coeff k) * Polynomial.X ^ k)) a b).det := by
  rw [det_evalMatrix_toSumForm_succ_of_natDegree_le hf a b,
    det_evalMatrix_toSumForm_succ_of_natDegree_le
      (Polynomial.natDegree_C_mul_X_pow_le (f.coeff k) k) a b]
  simp

/-- When `n = k + 1` and `f.degree = k`, the `n × n` evaluation determinant of `toSumForm f`
coincides with that of its leading monomial
`toSumForm (Polynomial.C f.leadingCoeff * Polynomial.X ^ k)`. -/
theorem det_evalMatrix_toSumForm_eq_monomial {n k : ℕ} (hn : n = k + 1) {f : R[X]}
    (hf : f.degree = k) (a b : Fin n → R) :
    (evalMatrix (toSumForm f) a b).det =
      (evalMatrix (toSumForm (Polynomial.C f.leadingCoeff * Polynomial.X ^ k)) a b).det := by
  subst hn
  have hk : f.natDegree = k := Polynomial.natDegree_eq_of_degree_eq_some hf
  rw [Polynomial.leadingCoeff, hk]
  exact det_evalMatrix_toSumForm_eq_monomial_of_natDegree_le hk.le a b

end SumFormDet

/-! ### 2. Equivariance under linear changes of variables (Section 3.2) -/

section LinearChange

variable {R : Type*} [CommSemiring R]

/-- Linear change of variables $p_B(x, y) := p(\alpha x + \beta y, \gamma x + \delta y)$ of a
bivariate polynomial `p : MvPolynomial (Fin 2) R` by `B : Matrix (Fin 2) (Fin 2) R`. -/
noncomputable def linearChange (B : Matrix (Fin 2) (Fin 2) R) (p : MvPolynomial (Fin 2) R) :
    MvPolynomial (Fin 2) R :=
  MvPolynomial.aeval
    (fun i : Fin 2 ↦ MvPolynomial.C (B i 0) * MvPolynomial.X 0 +
      MvPolynomial.C (B i 1) * MvPolynomial.X 1) p

/-- Definitional unfolding of `linearChange`. -/
theorem linearChange_def (B : Matrix (Fin 2) (Fin 2) R) (p : MvPolynomial (Fin 2) R) :
    linearChange B p =
      MvPolynomial.aeval
        (fun i : Fin 2 ↦ MvPolynomial.C (B i 0) * MvPolynomial.X 0 +
          MvPolynomial.C (B i 1) * MvPolynomial.X 1) p := by
  rfl

/-- Evaluating `linearChange B p` at `![x, y]` equals evaluating `p` at
`![B 0 0 * x + B 0 1 * y, B 1 0 * x + B 1 1 * y]`. -/
@[simp, grind =]
theorem eval_linearChange (B : Matrix (Fin 2) (Fin 2) R) (p : MvPolynomial (Fin 2) R) (x y : R) :
    MvPolynomial.eval ![x, y] (linearChange B p) =
      MvPolynomial.eval ![B 0 0 * x + B 0 1 * y, B 1 0 * x + B 1 1 * y] p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp [linearChange_def]
  | add p q hp hq =>
    rw [linearChange_def, map_add, map_add, map_add, ← linearChange_def, ← linearChange_def,
      hp, hq]
  | mul_X p j hp =>
    rw [linearChange_def, map_mul, ← linearChange_def]
    fin_cases j <;> simp [hp]

/-- Entrywise evaluation of `evalMatrix (linearChange B p) a b` at `(r, s)`. -/
@[grind =]
theorem evalMatrix_linearChange_apply {n : ℕ} (B : Matrix (Fin 2) (Fin 2) R)
    (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) (r s : Fin n) :
    evalMatrix (linearChange B p) a b r s =
      MvPolynomial.eval ![B 0 0 * a r + B 0 1 * b s, B 1 0 * a r + B 1 1 * b s] p := by
  rw [evalMatrix_apply, eval_linearChange]

/-- Linear changes of variables preserve degree-`k` homogeneity of bivariate polynomials. -/
theorem isHomogeneous_linearChange {k : ℕ} {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k)
    (B : Matrix (Fin 2) (Fin 2) R) :
    (linearChange B p).IsHomogeneous k := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  rw [linearChange_def, ofHomogeneousCoeff_def, map_sum]
  refine MvPolynomial.IsHomogeneous.sum _ _ k fun i _ ↦ ?_
  simp only [map_mul, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, map_pow,
    MvPolynomial.aeval_X]
  have hlin (j : Fin 2) :
      (MvPolynomial.C (B j 0) * MvPolynomial.X 0 +
        MvPolynomial.C (B j 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) R).IsHomogeneous 1 :=
    ((MvPolynomial.isHomogeneous_X R 0).C_mul (B j 0)).add
      ((MvPolynomial.isHomogeneous_X R 1).C_mul (B j 1))
  have h0 : ((MvPolynomial.C (B 0 0) * MvPolynomial.X 0 +
      MvPolynomial.C (B 0 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^
      (k - (i : ℕ))).IsHomogeneous (k - (i : ℕ)) := by
    simpa using (hlin 0).pow (k - (i : ℕ))
  have h1 : ((MvPolynomial.C (B 1 0) * MvPolynomial.X 0 +
      MvPolynomial.C (B 1 1) * MvPolynomial.X 1 : MvPolynomial (Fin 2) R) ^
      (i : ℕ)).IsHomogeneous (i : ℕ) := by
    simpa using (hlin 1).pow (i : ℕ)
  have hmul := (h0.mul h1).C_mul (homogeneousCoeff k p i)
  rw [← mul_assoc, Nat.sub_add_cancel (Nat.le_of_lt_succ i.isLt)] at hmul
  exact hmul

end LinearChange

section EquivarianceSemiring

variable {R : Type*} [CommSemiring R]

/-- Evaluation matrix of `linearChange B (toSumForm f)` for an arbitrary $2 \times 2$ matrix `B`,
with `(r, s)`-entry `f.eval ((B 0 0 + B 1 0) * a r + (B 0 1 + B 1 1) * b s)`. -/
theorem evalMatrix_linearChange_toSumForm_matrix {n : ℕ} (f : R[X]) (B : Matrix (Fin 2) (Fin 2) R)
    (a b : Fin n → R) :
    evalMatrix (linearChange B (toSumForm f)) a b =
      Matrix.of fun r s ↦ f.eval ((B 0 0 + B 1 0) * a r + (B 0 1 + B 1 1) * b s) := by
  ext r s
  rw [evalMatrix_linearChange_apply, eval_toSumForm, Matrix.of_apply]
  congr 1
  ring

/-- Node-scaling equivariance of `evalMatrix` for `toSumForm f` under an arbitrary $2 \times 2$
matrix `B`: $A_{\mathbf{a}, \mathbf{b}}(p_B) = A_{c \mathbf{a}, d \mathbf{b}}(f(x + y))$ where
$c = B_{0, 0} + B_{1, 0}$ and $d = B_{0, 1} + B_{1, 1}$. -/
theorem evalMatrix_linearChange_toSumForm_matrix_eq_smul {n : ℕ} (f : R[X])
    (B : Matrix (Fin 2) (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (linearChange B (toSumForm f)) a b =
      evalMatrix (toSumForm f) ((B 0 0 + B 1 0) • a) ((B 0 1 + B 1 1) • b) := by
  ext r s
  rw [evalMatrix_linearChange_toSumForm_matrix, Matrix.of_apply, evalMatrix_toSumForm_apply,
    Pi.smul_apply, Pi.smul_apply, smul_eq_mul, smul_eq_mul]

/-- Evaluation matrix of `linearChange B.1 (toSumForm f)` for $B \in \mathrm{GL}_2(R)$, with
`(r, s)`-entry `f.eval ((B.1 0 0 + B.1 1 0) * a r + (B.1 0 1 + B.1 1 1) * b s)`. -/
theorem evalMatrix_linearChange_toSumForm {n : ℕ} (f : R[X])
    (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (linearChange B.1 (toSumForm f)) a b =
      Matrix.of fun r s ↦ f.eval ((B.1 0 0 + B.1 1 0) * a r + (B.1 0 1 + B.1 1 1) * b s) :=
  evalMatrix_linearChange_toSumForm_matrix f B.1 a b

/-- Node-scaling equivariance of `evalMatrix` for `toSumForm f` under $B \in \mathrm{GL}_2(R)$:
$A_{\mathbf{a}, \mathbf{b}}(p_B) = A_{c \mathbf{a}, d \mathbf{b}}(f(x + y))$ with
$c = B_{0, 0} + B_{1, 0}$ and $d = B_{0, 1} + B_{1, 1}$. -/
theorem evalMatrix_linearChange_toSumForm_eq_smul {n : ℕ} (f : R[X])
    (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (linearChange B.1 (toSumForm f)) a b =
      evalMatrix (toSumForm f) ((B.1 0 0 + B.1 1 0) • a) ((B.1 0 1 + B.1 1 1) • b) :=
  evalMatrix_linearChange_toSumForm_matrix_eq_smul f B.1 a b

end EquivarianceSemiring

section EquivarianceRing

variable {R : Type*} [CommRing R]

/-- Determinant scaling of `(k + 1) × (k + 1)` sum-form evaluation matrices under an arbitrary
$2 \times 2$ matrix `B` when `f.natDegree ≤ k`. -/
theorem det_evalMatrix_linearChange_toSumForm_matrix_of_natDegree_le {k : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ k) (B : Matrix (Fin 2) (Fin 2) R) (a b : Fin (k + 1) → R) :
    (evalMatrix (linearChange B (toSumForm f)) a b).det =
      (B 0 0 + B 1 0) ^ (k + 1).choose 2 * (B 0 1 + B 1 1) ^ (k + 1).choose 2 *
        (evalMatrix (toSumForm f) a b).det := by
  rw [evalMatrix_linearChange_toSumForm_matrix_eq_smul,
    evalMatrix_toSumForm_eq_descVandermonde_mul hf ((B 0 0 + B 1 0) • a) ((B 0 1 + B 1 1) • b),
    evalMatrix_toSumForm_eq_descVandermonde_mul hf a b,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose,
    det_descVandermonde_succ_smul, det_ascVandermonde_succ_smul]
  ring

/-- Determinant scaling of `(k + 1) × (k + 1)` sum-form evaluation matrices under
$B \in \mathrm{GL}_2(R)$ when `f.natDegree ≤ k`. -/
theorem det_evalMatrix_linearChange_toSumForm_of_natDegree_le {k : ℕ} {f : R[X]}
    (hf : f.natDegree ≤ k) (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin (k + 1) → R) :
    (evalMatrix (linearChange B.1 (toSumForm f)) a b).det =
      (B.1 0 0 + B.1 1 0) ^ (k + 1).choose 2 * (B.1 0 1 + B.1 1 1) ^ (k + 1).choose 2 *
        (evalMatrix (toSumForm f) a b).det :=
  det_evalMatrix_linearChange_toSumForm_matrix_of_natDegree_le hf B.1 a b

/-- Determinant scaling of `(k + 1) × (k + 1)` sum-form evaluation matrices under
$B \in \mathrm{GL}_2(R)$ when `f.degree = k`. -/
theorem det_evalMatrix_linearChange_toSumForm_succ {k : ℕ} {f : R[X]} (hf : f.degree = k)
    (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin (k + 1) → R) :
    (evalMatrix (linearChange B.1 (toSumForm f)) a b).det =
      (B.1 0 0 + B.1 1 0) ^ (k + 1).choose 2 * (B.1 0 1 + B.1 1 1) ^ (k + 1).choose 2 *
        (evalMatrix (toSumForm f) a b).det :=
  det_evalMatrix_linearChange_toSumForm_of_natDegree_le
    (Polynomial.natDegree_eq_of_degree_eq_some hf).le B a b

/-- Determinant scaling of `n × n` sum-form evaluation matrices under $B \in \mathrm{GL}_2(R)$ when
`n = k + 1` and `f.degree = k`:
$\det(A_{\mathbf{a}, \mathbf{b}}(p_B)) = c^{\binom{n}{2}} d^{\binom{n}{2}}
\det(A_{\mathbf{a}, \mathbf{b}}(p))$. -/
theorem det_evalMatrix_linearChange_toSumForm_of_eq {n k : ℕ} (hn : n = k + 1) {f : R[X]}
    (hf : f.degree = k) (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin n → R) :
    (evalMatrix (linearChange B.1 (toSumForm f)) a b).det =
      (B.1 0 0 + B.1 1 0) ^ n.choose 2 * (B.1 0 1 + B.1 1 1) ^ n.choose 2 *
        (evalMatrix (toSumForm f) a b).det := by
  subst hn
  exact det_evalMatrix_linearChange_toSumForm_succ hf B a b

/-- Explicit closed-form determinant of `linearChange B.1 (toSumForm f)` for
$B \in \mathrm{GL}_2(R)$ when `n = k + 1` and `f.degree = k`. -/
theorem det_evalMatrix_linearChange_toSumForm_explicit {n k : ℕ} (hn : n = k + 1) {f : R[X]}
    (hf : f.degree = k) (B : Matrix.GeneralLinearGroup (Fin 2) R) (a b : Fin n → R) :
    (evalMatrix (linearChange B.1 (toSumForm f)) a b).det =
      (B.1 0 0 + B.1 1 0) ^ n.choose 2 * (B.1 0 1 + B.1 1 1) ^ n.choose 2 *
        (f.leadingCoeff ^ n * (-1) ^ n.choose 2 *
          (∏ i : Fin (k + 1), (k.choose (i : ℕ) : R)) *
          (∏ r : Fin n, ∏ r' ∈ Finset.Ioi r, (a r' - a r)) *
          (∏ s : Fin n, ∏ s' ∈ Finset.Ioi s, (b s' - b s))) := by
  rw [det_evalMatrix_linearChange_toSumForm_of_eq hn hf B a b,
    det_evalMatrix_toSumForm_of_eq hn hf a b]

end EquivarianceRing

/-! ### 3. Concrete intended-domain non-vacuity witness -/

section Witness

/-- Explicit expansion of the Vandermonde difference product `∏ i < j, (v j - v i)` for
`v : Fin 3 → R`. -/
theorem prod_Ioi_fin_three {R : Type*} [CommRing R] (v : Fin 3 → R) :
    (∏ i : Fin 3, ∏ j ∈ Finset.Ioi i, (v j - v i)) =
      (v 1 - v 0) * (v 2 - v 0) * (v 2 - v 1) := by
  rw [Fin.prod_univ_three]
  have h0 : Finset.Ioi (0 : Fin 3) = {1, 2} := by ext x; fin_cases x <;> decide
  have h1 : Finset.Ioi (1 : Fin 3) = {2} := by ext x; fin_cases x <;> decide
  have h2 : Finset.Ioi (2 : Fin 3) = ∅ := by ext x; fin_cases x <;> decide
  rw [h0, h1, h2, Finset.prod_pair (by decide), Finset.prod_singleton, Finset.prod_empty]
  ring

/-- Concrete complex quadratic sum-form and $\mathrm{GL}_2(\mathbb{C})$ evaluation witness
($k = 2, n = 3$): for $f(t) = 1 + 5 t + 2 t^2 \in \mathbb{C}[t]$ and
$B = \begin{psmallmatrix} 2 & 1 \\ 1 & 2 \end{psmallmatrix} \in \mathrm{GL}_2(\mathbb{C})$,
`toSumForm f` is non-homogeneous of degree `2`, its $3 \times 3$ evaluation determinant on
`a = ![0, 1, 2]` and `b = ![0, 1, 3]` equals `-192`, and under `B` it scales by
$3^3 \cdot 3^3 = 729$ to `-139968`. -/
theorem complex_sumForm_gl2_witness :
    let f : ℂ[X] := 1 + 5 * Polynomial.X + 2 * Polynomial.X ^ 2
    let B : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
      ⟨Matrix.of ![![(2 : ℂ), 1], ![1, 2]],
        Matrix.of ![![(2 / 3 : ℂ), -1 / 3], ![-1 / 3, 2 / 3]],
        by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
        by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
    f.degree = (2 : ℕ) ∧
      (¬ ∃ m, (toSumForm f).IsHomogeneous m) ∧
      (evalMatrix (toSumForm f) ![(0 : ℂ), 1, 2] ![(0 : ℂ), 1, 3]).det = -192 ∧
      (evalMatrix (linearChange B.1 (toSumForm f))
        ![(0 : ℂ), 1, 2] ![(0 : ℂ), 1, 3]).det = -139968 := by
  dsimp only
  set f : ℂ[X] := 1 + 5 * Polynomial.X + 2 * Polynomial.X ^ 2
  have hdeg_le : f.natDegree ≤ 2 := by dsimp [f]; compute_degree!
  have hc0 : f.coeff 0 = 1 := by simp [f]
  have hc2 : f.coeff 2 = 2 := by simp [f, Polynomial.coeff_one, Polynomial.coeff_X]
  have hdeg : f.degree = (2 : ℕ) :=
    Polynomial.degree_eq_of_le_of_coeff_ne_zero
      (Polynomial.degree_le_of_natDegree_le hdeg_le) (by rw [hc2]; norm_num)
  have hnot_hom : ¬ ∃ m, (toSumForm f).IsHomogeneous m := by
    rintro ⟨m, hm⟩
    rw [isHomogeneous_toSumForm_iff] at hm
    rcases eq_or_ne m 0 with rfl | hm0
    · have h := congr_arg (fun p : ℂ[X] ↦ p.coeff 2) hm
      rw [hc2, pow_zero, mul_one, Polynomial.coeff_C_of_ne_zero (by decide)] at h
      norm_num at h
    · have h := congr_arg (fun p : ℂ[X] ↦ p.coeff 0) hm
      rw [hc0, Polynomial.coeff_C_mul_X_pow, ite_eq_right_iff.mpr (fun h0 ↦ (hm0 h0.symm).elim)]
        at h
      norm_num at h
  have hdet :
      (evalMatrix (toSumForm f) ![(0 : ℂ), 1, 2] ![(0 : ℂ), 1, 3]).det = -192 := by
    rw [det_evalMatrix_toSumForm_succ_of_natDegree_le hdeg_le, hc2, Fin.prod_univ_three,
      prod_Ioi_fin_three, prod_Ioi_fin_three]
    norm_num [Nat.choose]
  refine ⟨hdeg, hnot_hom, hdet, ?_⟩
  let B : Matrix.GeneralLinearGroup (Fin 2) ℂ :=
    ⟨Matrix.of ![![(2 : ℂ), 1], ![1, 2]],
      Matrix.of ![![(2 / 3 : ℂ), -1 / 3], ![-1 / 3, 2 / 3]],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two],
      by ext i j; fin_cases i <;> fin_cases j <;> norm_num [Matrix.mul_apply, Fin.sum_univ_two]⟩
  change (evalMatrix (linearChange B.1 (toSumForm f))
      ![(0 : ℂ), 1, 2] ![(0 : ℂ), 1, 3]).det = -139968
  rw [det_evalMatrix_linearChange_toSumForm_succ hdeg B, hdet]
  change ((2 : ℂ) + 1) ^ (2 + 1).choose 2 * ((1 : ℂ) + 2) ^ (2 + 1).choose 2 * (-192) = -139968
  norm_num [Nat.choose]

end Witness

end Papers.arxiv_2601_17626
