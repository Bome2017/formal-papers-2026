module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Somphong Jitman and Wannarut Rungrottheera,
   "Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications",
   arXiv:2601.17626 (v1), https://arxiv.org/abs/2601.17626. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md. -/

public import PaperLib.LinearAlgebra.Determinant.GeneralizedVandermonde
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.MvPolynomial.Homogeneous

import PaperLib.LinearAlgebra.Matrix.Adjugate

/-!
# Bivariate Homogeneous Polynomials, Evaluation Matrices, and Vandermonde Factorization

This module formalizes the foundational definitions, structural identities, examples, and rank and
singularity bounds from Section 1 and Section 2.1 of Somphong Jitman and Wannarut Rungrottheera,
*Explicit Determinants of Homogeneous Polynomial Evaluation Matrices and Applications*
(`arXiv:2601.17626v1`):

1. **Bivariate homogeneous polynomials**: monomial exponent tuples
   `Papers.arxiv_2601_17626.bivariateMonomial`, coefficient extraction
   `Papers.arxiv_2601_17626.homogeneousCoeff`, polynomial synthesis
   `Papers.arxiv_2601_17626.ofHomogeneousCoeff`, the `R`-linear equivalence
   `Papers.arxiv_2601_17626.homogeneousFinTwoEquiv` between
   `MvPolynomial.homogeneousSubmodule (Fin 2) R k` and `Fin (k + 1) → R`, and the binomial
   expansion `Papers.arxiv_2601_17626.add_X_zero_X_one_pow`.
2. **Polynomial evaluation matrices**: `Papers.arxiv_2601_17626.evalMatrix p a b` with
   `(r, s)`-entry `p(a r, b s)`, together with linearity and ring-homomorphism compatibility.
3. **Descending and ascending Vandermonde-type matrices and matrix factorization**:
   `Papers.arxiv_2601_17626.descVandermonde` ($V_{\mathbf{a}}^{(k)}$) and
   `Papers.arxiv_2601_17626.ascVandermonde` ($W_{\mathbf{b}}^{(k)}$), their square and
   rectangular generalized-Vandermonde bridges, the sign
   `Papers.arxiv_2601_17626.sign_finRevPerm` of the order-reversing permutation on `Fin m`,
   explicit square determinant and scalar-scaling formulas, and the factorization
   `Papers.arxiv_2601_17626.evalMatrix_eq_mul_diagonal_mul_transpose`
   ($A_{\mathbf{a}, \mathbf{b}}(p) = V_{\mathbf{a}}^{(k)} D_\alpha (W_{\mathbf{b}}^{(k)})^T$).
4. **Concrete complex cubic evaluation examples**: evaluation matrices on `Fin 4 → ℂ` for
   $(x + y)^3$ and $x^3 + x y^2 + y^3$, and the `Fin 3 → ℂ` factorization of $(x + y)^3$ through
   `Matrix.diagonal ![1, 3, 3, 1]`.
5. **Rank upper bound and high-dimension determinant vanishing**:
   `Papers.arxiv_2601_17626.rank_evalMatrix_le`
   ($\mathrm{rank}(A_{\mathbf{a}, \mathbf{b}}(p)) \le k + 1$ over any field) and
   `Papers.arxiv_2601_17626.det_evalMatrix_eq_zero_of_ge`
   ($\det(A_{\mathbf{a}, \mathbf{b}}(p)) = 0$ for $n \ge k + 2$ over any commutative ring).

## Main declarations

* `Papers.arxiv_2601_17626.bivariateMonomial`,
  `Papers.arxiv_2601_17626.homogeneousCoeff`,
  `Papers.arxiv_2601_17626.ofHomogeneousCoeff`,
  `Papers.arxiv_2601_17626.homogeneousFinTwoEquiv`,
  `Papers.arxiv_2601_17626.add_X_zero_X_one_pow`
* `Papers.arxiv_2601_17626.evalMatrix`,
  `Papers.arxiv_2601_17626.evalMatrix_ofHomogeneousCoeff`,
  `Papers.arxiv_2601_17626.evalMatrix_eq_mul_diagonal_mul_transpose`
* `Papers.arxiv_2601_17626.descVandermonde`,
  `Papers.arxiv_2601_17626.ascVandermonde`,
  `Papers.arxiv_2601_17626.ascVandermonde_self_eq_vandermonde`,
  `Papers.arxiv_2601_17626.descVandermonde_self_eq_submatrix_revPerm`,
  `Papers.arxiv_2601_17626.ascVandermonde_submatrix_eq_genVandermonde`,
  `Papers.arxiv_2601_17626.descVandermonde_submatrix_eq_genVandermonde`
* `Papers.arxiv_2601_17626.sign_finRevPerm`,
  `Papers.arxiv_2601_17626.det_ascVandermonde_succ`,
  `Papers.arxiv_2601_17626.det_descVandermonde_succ`,
  `Papers.arxiv_2601_17626.prod_Ioi_smul`,
  `Papers.arxiv_2601_17626.det_vandermonde_smul`,
  `Papers.arxiv_2601_17626.det_ascVandermonde_succ_smul`,
  `Papers.arxiv_2601_17626.det_descVandermonde_succ_smul`
* `Papers.arxiv_2601_17626.rank_evalMatrix_ofHomogeneousCoeff_le`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_le`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_zero_of_ge`

## Source correspondence

* Section 1 (lines 123–132, $\widehat{\mathbb{C}}_k[x, y]$):
  `Papers.arxiv_2601_17626.bivariateMonomial`,
  `Papers.arxiv_2601_17626.homogeneousCoeff`,
  `Papers.arxiv_2601_17626.ofHomogeneousCoeff`,
  `Papers.arxiv_2601_17626.homogeneousFinTwoEquiv`,
  `Papers.arxiv_2601_17626.add_X_zero_X_one_pow`
* Section 1 (lines 133–136, $A_{\mathbf{a}, \mathbf{b}}(p(x, y))$):
  `Papers.arxiv_2601_17626.evalMatrix`
* Section 1, Example 1.1 (lines 139–168):
  `Papers.arxiv_2601_17626.isHomogeneous_add_X_pow_three`,
  `Papers.arxiv_2601_17626.add_X_pow_three_eq`,
  `Papers.arxiv_2601_17626.evalMatrix_add_X_pow_three_fin_four`,
  `Papers.arxiv_2601_17626.isHomogeneous_trinomial_cube`,
  `Papers.arxiv_2601_17626.evalMatrix_trinomial_cube_fin_four`
* Section 2.1 (lines 212–229, $V_{\mathbf{a}}^{(k)}$ and $W_{\mathbf{b}}^{(k)}$):
  `Papers.arxiv_2601_17626.descVandermonde`,
  `Papers.arxiv_2601_17626.ascVandermonde`,
  `Papers.arxiv_2601_17626.ascVandermonde_self_eq_vandermonde`,
  `Papers.arxiv_2601_17626.descVandermonde_self_eq_submatrix_revPerm`,
  `Papers.arxiv_2601_17626.ascVandermonde_submatrix_eq_genVandermonde`,
  `Papers.arxiv_2601_17626.descVandermonde_submatrix_eq_genVandermonde`,
  `Papers.arxiv_2601_17626.sign_finRevPerm`,
  `Papers.arxiv_2601_17626.det_ascVandermonde_succ`,
  `Papers.arxiv_2601_17626.det_descVandermonde_succ`,
  `Papers.arxiv_2601_17626.prod_Ioi_smul`,
  `Papers.arxiv_2601_17626.det_vandermonde_smul`,
  `Papers.arxiv_2601_17626.det_ascVandermonde_succ_smul`,
  `Papers.arxiv_2601_17626.det_descVandermonde_succ_smul`
* Section 2.1, Equation (1) (`\label{eq:factor}`, lines 231–235):
  `Papers.arxiv_2601_17626.evalMatrix_ofHomogeneousCoeff`,
  `Papers.arxiv_2601_17626.evalMatrix_eq_mul_diagonal_mul_transpose`
* Section 2.1, Example 2.1 (lines 236–258):
  `Papers.arxiv_2601_17626.homogeneousCoeff_add_X_pow_three`,
  `Papers.arxiv_2601_17626.evalMatrix_add_X_pow_three_fin_three_eq_mul_diagonal`
* Section 2.1, Proposition 2.1 (`\label{prop:rank}`, lines 262–268):
  `Papers.arxiv_2601_17626.rank_evalMatrix_ofHomogeneousCoeff_le`,
  `Papers.arxiv_2601_17626.rank_evalMatrix_le`,
  `Papers.arxiv_2601_17626.det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge`,
  `Papers.arxiv_2601_17626.det_evalMatrix_eq_zero_of_ge`

## Formalization Notes

None.
-/

public section

open scoped Matrix

namespace Papers.arxiv_2601_17626

open MvPolynomial

/-! ### 1. Bivariate homogeneous polynomials and coefficient coordinates -/

section BivariateMonomial

/-- The bivariate exponent tuple `(k - i, i) : Fin 2 →₀ ℕ` corresponding to the monomial
$x^{k - i} y^i$. -/
noncomputable def bivariateMonomial (k i : ℕ) : Fin 2 →₀ ℕ :=
  Finsupp.equivFunOnFinite.symm ![k - i, i]

/-- Definitional unfolding of `bivariateMonomial`. -/
theorem bivariateMonomial_def (k i : ℕ) :
    bivariateMonomial k i = Finsupp.equivFunOnFinite.symm ![k - i, i] := by
  rfl

@[simp, grind =]
theorem bivariateMonomial_zero (k i : ℕ) : bivariateMonomial k i 0 = k - i := by
  rfl

@[simp, grind =]
theorem bivariateMonomial_one (k i : ℕ) : bivariateMonomial k i 1 = i := by
  rfl

/-- When `i ≤ k`, the exponent sum of `bivariateMonomial k i` equals `k`. -/
theorem bivariateMonomial_sum_of_le {k i : ℕ} (hi : i ≤ k) :
    (bivariateMonomial k i).sum (fun _ e ↦ e) = k := by
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Fin.sum_univ_two, bivariateMonomial_zero,
    bivariateMonomial_one, Nat.sub_add_cancel hi]

/-- When `i ≤ k`, the total degree of `bivariateMonomial k i` equals `k`. -/
theorem bivariateMonomial_degree_of_le {k i : ℕ} (hi : i ≤ k) :
    (bivariateMonomial k i).degree = k := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two, bivariateMonomial_zero, bivariateMonomial_one,
    Nat.sub_add_cancel hi]

/-- Two bivariate monomial exponent tuples at target degree `k` coincide if and only if their
second-variable exponents coincide. -/
@[simp, grind =]
theorem bivariateMonomial_eq_iff {k i j : ℕ} :
    bivariateMonomial k i = bivariateMonomial k j ↔ i = j := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  simpa using DFunLike.congr_fun h 1

private lemma finTwo_degree_eq_add (d : Fin 2 →₀ ℕ) : d.degree = d 0 + d 1 := by
  rw [Finsupp.degree_eq_sum, Fin.sum_univ_two]

private lemma bivariateMonomial_snd_of_degree_eq {k : ℕ} {d : Fin 2 →₀ ℕ} (hd : d.degree = k) :
    bivariateMonomial k (d 1) = d := by
  have hsum : d 0 + d 1 = k := finTwo_degree_eq_add d ▸ hd
  ext j
  fin_cases j
  · simp [Nat.eq_sub_of_add_eq hsum]
  · simp

end BivariateMonomial

section HomogeneousCoeff

variable {R : Type*} [CommSemiring R]

/-- The `i`-th homogeneous coefficient $\alpha_i$ (coefficient of $x^{k - i} y^i$) of a bivariate
polynomial `p : MvPolynomial (Fin 2) R` at degree `k`, for `i : Fin (k + 1)`. -/
noncomputable def homogeneousCoeff (k : ℕ) (p : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) : R :=
  p.coeff (bivariateMonomial k i)

/-- Definitional unfolding of `homogeneousCoeff`. -/
theorem homogeneousCoeff_def (k : ℕ) (p : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) :
    homogeneousCoeff k p i = p.coeff (bivariateMonomial k i) := by
  rfl

@[simp, grind =]
theorem homogeneousCoeff_zero (k : ℕ) (i : Fin (k + 1)) :
    homogeneousCoeff k (0 : MvPolynomial (Fin 2) R) i = 0 := by
  simp [homogeneousCoeff_def]

@[simp, grind =]
theorem homogeneousCoeff_add (k : ℕ) (p q : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) :
    homogeneousCoeff k (p + q) i = homogeneousCoeff k p i + homogeneousCoeff k q i := by
  simp [homogeneousCoeff_def]

@[simp, grind =]
theorem homogeneousCoeff_C_mul (k : ℕ) (c : R) (p : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) :
    homogeneousCoeff k (C c * p) i = c * homogeneousCoeff k p i := by
  simp [homogeneousCoeff_def]

@[simp, grind =]
theorem homogeneousCoeff_smul {S : Type*} [SMulZeroClass S R] (k : ℕ) (c : S)
    (p : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) :
    homogeneousCoeff k (c • p) i = c • homogeneousCoeff k p i := by
  simp [homogeneousCoeff_def]

@[simp, grind =]
theorem homogeneousCoeff_map {S : Type*} [CommSemiring S] (φ : R →+* S) (k : ℕ)
    (p : MvPolynomial (Fin 2) R) (i : Fin (k + 1)) :
    homogeneousCoeff k (map φ p) i = φ (homogeneousCoeff k p i) := by
  exact coeff_map φ p (bivariateMonomial k i)

/-- The degree-`k` homogeneous bivariate polynomial $\sum_{i = 0}^k \alpha_i x^{k - i} y^i$
synthesized from its coefficient vector `α : Fin (k + 1) → R`. -/
noncomputable def ofHomogeneousCoeff {k : ℕ} (α : Fin (k + 1) → R) : MvPolynomial (Fin 2) R :=
  ∑ i : Fin (k + 1), C (α i) * X 0 ^ (k - (i : ℕ)) * X 1 ^ (i : ℕ)

/-- Definitional unfolding of `ofHomogeneousCoeff`. -/
theorem ofHomogeneousCoeff_def {k : ℕ} (α : Fin (k + 1) → R) :
    ofHomogeneousCoeff α = ∑ i : Fin (k + 1), C (α i) * X 0 ^ (k - (i : ℕ)) * X 1 ^ (i : ℕ) := by
  rfl

private lemma C_mul_X_zero_pow_mul_X_one_pow (c : R) (a b : ℕ) :
    C c * (X 0 : MvPolynomial (Fin 2) R) ^ a * X 1 ^ b =
      monomial (Finsupp.equivFunOnFinite.symm ![a, b]) c := by
  rw [X_pow_eq_monomial, X_pow_eq_monomial, mul_assoc, monomial_mul_monomial, one_mul,
    C_mul_monomial, mul_one]
  refine congr_arg (fun d ↦ monomial d c) ?_
  ext j
  fin_cases j <;> simp

private lemma ofHomogeneousCoeff_eq_sum_monomial {k : ℕ} (α : Fin (k + 1) → R) :
    ofHomogeneousCoeff α = ∑ i : Fin (k + 1), monomial (bivariateMonomial k i) (α i) := by
  rw [ofHomogeneousCoeff_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact C_mul_X_zero_pow_mul_X_one_pow (α i) (k - (i : ℕ)) (i : ℕ)

/-- Every polynomial `ofHomogeneousCoeff α` with `α : Fin (k + 1) → R` is homogeneous of total
degree `k`. -/
theorem isHomogeneous_ofHomogeneousCoeff {k : ℕ} (α : Fin (k + 1) → R) :
    (ofHomogeneousCoeff α).IsHomogeneous k := by
  rw [ofHomogeneousCoeff_eq_sum_monomial]
  refine IsHomogeneous.sum _ _ k fun i _ ↦ ?_
  exact isHomogeneous_monomial (α i) (bivariateMonomial_degree_of_le (Nat.le_of_lt_succ i.isLt))

@[simp, grind =]
theorem homogeneousCoeff_ofHomogeneousCoeff {k : ℕ} (α : Fin (k + 1) → R) (i : Fin (k + 1)) :
    homogeneousCoeff k (ofHomogeneousCoeff α) i = α i := by
  classical
  rw [homogeneousCoeff_def, ofHomogeneousCoeff_eq_sum_monomial, coeff_sum]
  simp only [coeff_monomial, bivariateMonomial_eq_iff, Fin.val_inj]
  simp

/-- Any bivariate polynomial homogeneous of degree `k` is reconstructed from its `homogeneousCoeff`
vector via `ofHomogeneousCoeff`. -/
theorem ofHomogeneousCoeff_homogeneousCoeff {k : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) :
    ofHomogeneousCoeff (homogeneousCoeff k p) = p := by
  ext d
  by_cases hd : d.degree = k
  · have hd1 : d 1 < k + 1 := by
      have hsum := finTwo_degree_eq_add d ▸ hd
      omega
    let i : Fin (k + 1) := ⟨d 1, hd1⟩
    have hbm : bivariateMonomial k i = d := bivariateMonomial_snd_of_degree_eq hd
    rw [← hbm, ← homogeneousCoeff_def, homogeneousCoeff_ofHomogeneousCoeff, homogeneousCoeff_def]
  · rw [(isHomogeneous_ofHomogeneousCoeff _).coeff_eq_zero hd, hp.coeff_eq_zero hd]

@[simp, grind =]
theorem eval_ofHomogeneousCoeff {k : ℕ} (α : Fin (k + 1) → R) (x y : R) :
    eval ![x, y] (ofHomogeneousCoeff α) =
      ∑ i : Fin (k + 1), α i * x ^ (k - (i : ℕ)) * y ^ (i : ℕ) := by
  rw [ofHomogeneousCoeff_def, map_sum]
  simp

/-- Evaluating a degree-`k` homogeneous bivariate polynomial at `![x, y]` expands as
`∑ i : Fin (k + 1), homogeneousCoeff k p i * x ^ (k - i) * y ^ i`. -/
theorem eval_eq_sum_homogeneousCoeff {k : ℕ} {p : MvPolynomial (Fin 2) R}
    (hp : p.IsHomogeneous k) (x y : R) :
    eval ![x, y] p =
      ∑ i : Fin (k + 1), homogeneousCoeff k p i * x ^ (k - (i : ℕ)) * y ^ (i : ℕ) := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact eval_ofHomogeneousCoeff (homogeneousCoeff k p) x y

@[simp]
theorem map_ofHomogeneousCoeff {S : Type*} [CommSemiring S] (φ : R →+* S) {k : ℕ}
    (α : Fin (k + 1) → R) :
    map φ (ofHomogeneousCoeff α) = ofHomogeneousCoeff (φ ∘ α) := by
  simp [ofHomogeneousCoeff_def, Function.comp_def]

@[simp]
theorem ofHomogeneousCoeff_zero (k : ℕ) :
    ofHomogeneousCoeff (0 : Fin (k + 1) → R) = 0 := by
  simp [ofHomogeneousCoeff_def]

/-- Addition of coefficient vectors corresponds to addition of homogeneous bivariate polynomials. -/
theorem ofHomogeneousCoeff_add {k : ℕ} (α β : Fin (k + 1) → R) :
    ofHomogeneousCoeff (α + β) = ofHomogeneousCoeff α + ofHomogeneousCoeff β := by
  simp [ofHomogeneousCoeff_def, add_mul, Finset.sum_add_distrib]

@[simp]
theorem C_mul_ofHomogeneousCoeff {k : ℕ} (c : R) (α : Fin (k + 1) → R) :
    C c * ofHomogeneousCoeff α = ofHomogeneousCoeff (c • α) := by
  rw [ofHomogeneousCoeff_def, ofHomogeneousCoeff_def, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [Pi.smul_apply, smul_eq_mul, map_mul]
  ring

/-- Scalar multiplication commutes with `ofHomogeneousCoeff`. -/
theorem smul_ofHomogeneousCoeff {k : ℕ} (c : R) (α : Fin (k + 1) → R) :
    c • ofHomogeneousCoeff α = ofHomogeneousCoeff (c • α) := by
  rw [smul_eq_C_mul, C_mul_ofHomogeneousCoeff]

/-- Coefficient synthesis `ofHomogeneousCoeff` is injective. -/
theorem ofHomogeneousCoeff_injective (k : ℕ) :
    Function.Injective (ofHomogeneousCoeff (R := R) (k := k)) := by
  intro α β h
  ext i
  simpa using congr_arg (fun p ↦ homogeneousCoeff k p i) h

end HomogeneousCoeff

section HomogeneousEquiv

/-- The `R`-linear equivalence between the submodule `MvPolynomial.homogeneousSubmodule (Fin 2) R k`
of degree-`k` homogeneous bivariate polynomials and the coefficient space `Fin (k + 1) → R`. -/
noncomputable def homogeneousFinTwoEquiv (R : Type*) [CommSemiring R] (k : ℕ) :
    homogeneousSubmodule (Fin 2) R k ≃ₗ[R] (Fin (k + 1) → R) where
  toFun p := homogeneousCoeff k p.1
  map_add' p q := by ext i; simp
  map_smul' c p := by ext i; simp
  invFun α := ⟨ofHomogeneousCoeff α, isHomogeneous_ofHomogeneousCoeff α⟩
  left_inv p := Subtype.ext (ofHomogeneousCoeff_homogeneousCoeff p.2)
  right_inv α := by ext i; simp

@[simp, grind =]
theorem homogeneousFinTwoEquiv_apply {R : Type*} [CommSemiring R] (k : ℕ)
    (p : homogeneousSubmodule (Fin 2) R k) (i : Fin (k + 1)) :
    homogeneousFinTwoEquiv R k p i = homogeneousCoeff k (p : MvPolynomial (Fin 2) R) i := by
  rfl

@[simp, grind =]
theorem coe_homogeneousFinTwoEquiv_symm_apply {R : Type*} [CommSemiring R] {k : ℕ}
    (α : Fin (k + 1) → R) :
    ((homogeneousFinTwoEquiv R k).symm α : MvPolynomial (Fin 2) R) = ofHomogeneousCoeff α := by
  rfl

/-- Binomial expansion of `(X 0 + X 1) ^ k` in `MvPolynomial (Fin 2) R` as `ofHomogeneousCoeff` of
the binomial-coefficient vector `i ↦ k.choose i`. -/
theorem add_X_zero_X_one_pow (R : Type*) [CommSemiring R] (k : ℕ) :
    (X 0 + X 1 : MvPolynomial (Fin 2) R) ^ k =
      ofHomogeneousCoeff (fun i : Fin (k + 1) ↦ ((k.choose (i : ℕ) : ℕ) : R)) := by
  rw [add_comm (X 0 : MvPolynomial (Fin 2) R) (X 1),
    (Commute.all (X 1 : MvPolynomial (Fin 2) R) (X 0)).add_pow, ofHomogeneousCoeff_def,
    ← Fin.sum_univ_eq_sum_range (fun m ↦ (X 1 : MvPolynomial (Fin 2) R) ^ m *
      X 0 ^ (k - m) * (k.choose m : MvPolynomial (Fin 2) R)) (k + 1)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [C_eq_natCast]
  ring

end HomogeneousEquiv

/-! ### 2. Polynomial evaluation matrices -/

section EvalMatrix

variable {R : Type*} [CommSemiring R] {n : ℕ}

/-- The `n × n` polynomial evaluation matrix $A_{\mathbf{a}, \mathbf{b}}(p(x, y))$ associated with
a bivariate polynomial `p : MvPolynomial (Fin 2) R` and evaluation vectors `a b : Fin n → R`, with
`(r, s)`-entry `eval ![a r, b s] p`. -/
noncomputable def evalMatrix (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    Matrix (Fin n) (Fin n) R :=
  Matrix.of fun r s ↦ eval ![a r, b s] p

/-- Definitional unfolding of `evalMatrix`. -/
theorem evalMatrix_def (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    evalMatrix p a b = Matrix.of fun r s ↦ eval ![a r, b s] p := by
  rfl

@[simp, grind =]
theorem evalMatrix_apply (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) (r s : Fin n) :
    evalMatrix p a b r s = eval ![a r, b s] p := by
  rfl

@[simp]
theorem evalMatrix_zero (a b : Fin n → R) :
    evalMatrix (0 : MvPolynomial (Fin 2) R) a b = 0 := by
  ext r s
  simp

/-- Evaluation matrices respect polynomial addition. -/
theorem evalMatrix_add (p q : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (p + q) a b = evalMatrix p a b + evalMatrix q a b := by
  ext r s
  simp

@[simp]
theorem evalMatrix_C_mul (c : R) (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (C c * p) a b = c • evalMatrix p a b := by
  ext r s
  simp

/-- Evaluation matrices respect scalar multiplication of polynomials. -/
theorem evalMatrix_smul (c : R) (p : MvPolynomial (Fin 2) R) (a b : Fin n → R) :
    evalMatrix (c • p) a b = c • evalMatrix p a b := by
  rw [smul_eq_C_mul, evalMatrix_C_mul]

/-- Ring-homomorphism naturality for `evalMatrix`. -/
theorem map_evalMatrix {S : Type*} [CommSemiring S] (φ : R →+* S) (p : MvPolynomial (Fin 2) R)
    (a b : Fin n → R) :
    φ.mapMatrix (evalMatrix p a b) = evalMatrix (map φ p) (φ ∘ a) (φ ∘ b) := by
  ext r s
  simp only [RingHom.mapMatrix_apply, Matrix.map_apply, evalMatrix_apply, eval_map,
    Function.comp_apply]
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp [hp, hq]
  | mul_X p j hp => fin_cases j <;> simp [hp]

end EvalMatrix

/-! ### 3. Reversal sign, Vandermonde-type matrices, and matrix factorization -/

section VandermondeType

private lemma sum_card_Iio_fin (m : ℕ) :
    (∑ j : Fin m, (Finset.Iio j).card) = m.choose 2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    have hcast : ∀ j : Fin m, (Finset.Iio j.castSucc).card = (Finset.Iio j).card := by
      intro j
      simp [Fin.card_Iio]
    simp_rw [hcast]
    rw [ih, Fin.card_Iio, Fin.val_last, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- The sign of the order-reversing permutation `Fin.revPerm` on `Fin m` is `(-1) ^ m.choose 2`. -/
theorem sign_finRevPerm (m : ℕ) :
    (Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin m)) : ℤ) = (-1) ^ m.choose 2 := by
  have hunit : (Fin.revPerm : Equiv.Perm (Fin m)).sign = (-1 : ℤˣ) ^ m.choose 2 := by
    rw [Equiv.Perm.sign_eq_prod_prod_Iio]
    have hinner : ∀ j : Fin m,
        (∏ i ∈ Finset.Iio j,
          (if (Fin.revPerm : Equiv.Perm (Fin m)) i < Fin.revPerm j then (1 : ℤˣ) else -1)) =
        (-1 : ℤˣ) ^ (Finset.Iio j).card := by
      intro j
      rw [← Finset.prod_const]
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      rw [Finset.mem_Iio] at hi
      have hnot : ¬ (Fin.rev i < Fin.rev j) := by
        rw [Fin.rev_lt_rev]
        exact not_lt_of_gt hi
      simpa using hnot
    simp_rw [hinner]
    rw [Finset.prod_pow_eq_pow_sum, sum_card_Iio_fin]
  rw [hunit, Units.val_pow_eq_pow_val]
  rfl

/-- The `n × (k + 1)` descending-power Vandermonde-type matrix $V_{\mathbf{a}}^{(k)}$ with
`(r, j)`-entry `a r ^ (k - j)`. -/
def descVandermonde {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (a : Fin n → R) :
    Matrix (Fin n) (Fin (k + 1)) R :=
  Matrix.of fun (r : Fin n) (j : Fin (k + 1)) ↦ a r ^ (k - (j : ℕ))

/-- Definitional unfolding of `descVandermonde`. -/
theorem descVandermonde_def {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (a : Fin n → R) :
    descVandermonde k a = Matrix.of fun (r : Fin n) (j : Fin (k + 1)) ↦ a r ^ (k - (j : ℕ)) := by
  rfl

@[simp, grind =]
theorem descVandermonde_apply {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (a : Fin n → R)
    (r : Fin n) (j : Fin (k + 1)) :
    descVandermonde k a r j = a r ^ (k - (j : ℕ)) := by
  rfl

/-- The `n × (k + 1)` ascending-power Vandermonde-type matrix $W_{\mathbf{b}}^{(k)}$ with
`(s, j)`-entry `b s ^ j`. -/
def ascVandermonde {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (b : Fin n → R) :
    Matrix (Fin n) (Fin (k + 1)) R :=
  Matrix.of fun (s : Fin n) (j : Fin (k + 1)) ↦ b s ^ (j : ℕ)

/-- Definitional unfolding of `ascVandermonde`. -/
theorem ascVandermonde_def {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (b : Fin n → R) :
    ascVandermonde k b = Matrix.of fun (s : Fin n) (j : Fin (k + 1)) ↦ b s ^ (j : ℕ) := by
  rfl

@[simp, grind =]
theorem ascVandermonde_apply {R : Type*} [Monoid R] (k : ℕ) {n : ℕ} (b : Fin n → R)
    (s : Fin n) (j : Fin (k + 1)) :
    ascVandermonde k b s j = b s ^ (j : ℕ) := by
  rfl

/-- Entrywise monoid-homomorphism naturality for `descVandermonde`. -/
theorem map_descVandermonde {R S : Type*} [Monoid R] [Monoid S] {F : Type*} [FunLike F R S]
    [MonoidHomClass F R S] (φ : F) (k : ℕ) {n : ℕ} (a : Fin n → R) :
    (descVandermonde k a).map φ = descVandermonde k (φ ∘ a) := by
  ext r j
  simp [map_pow]

/-- Entrywise monoid-homomorphism naturality for `ascVandermonde`. -/
theorem map_ascVandermonde {R S : Type*} [Monoid R] [Monoid S] {F : Type*} [FunLike F R S]
    [MonoidHomClass F R S] (φ : F) (k : ℕ) {n : ℕ} (b : Fin n → R) :
    (ascVandermonde k b).map φ = ascVandermonde k (φ ∘ b) := by
  ext s j
  simp [map_pow]

/-- Restricting columns of `ascVandermonde k b` along `I : Fin n → Fin (k + 1)` yields the
generalized Vandermonde matrix with exponents `j ↦ I j`. -/
theorem ascVandermonde_submatrix_eq_genVandermonde {R : Type*} [Monoid R] (k : ℕ) {n : ℕ}
    (b : Fin n → R) (I : Fin n → Fin (k + 1)) :
    (ascVandermonde k b).submatrix id I = Matrix.genVandermonde b (fun j ↦ (I j : ℕ)) := by
  ext s j
  simp

/-- Restricting columns of `descVandermonde k a` along `I : Fin n → Fin (k + 1)` yields the
generalized Vandermonde matrix with exponents `j ↦ k - I j`. -/
theorem descVandermonde_submatrix_eq_genVandermonde {R : Type*} [Monoid R] (k : ℕ) {n : ℕ}
    (a : Fin n → R) (I : Fin n → Fin (k + 1)) :
    (descVandermonde k a).submatrix id I = Matrix.genVandermonde a (fun j ↦ k - (I j : ℕ)) := by
  ext r j
  simp

end VandermondeType

section SquareVandermonde

variable {R : Type*} [CommRing R]

/-- In the square case `n = k + 1`, `ascVandermonde k b` coincides with the standard Vandermonde
matrix `Matrix.vandermonde b`. -/
theorem ascVandermonde_self_eq_vandermonde (k : ℕ) (b : Fin (k + 1) → R) :
    ascVandermonde k b = Matrix.vandermonde b := by
  ext s j
  simp

/-- In the square case `n = k + 1`, `descVandermonde k a` is obtained from `Matrix.vandermonde a`
by reversing the column order via `Fin.revPerm`. -/
theorem descVandermonde_self_eq_submatrix_revPerm (k : ℕ) (a : Fin (k + 1) → R) :
    descVandermonde k a = (Matrix.vandermonde a).submatrix id Fin.revPerm := by
  ext r j
  simp only [descVandermonde_apply, Matrix.submatrix_apply, id_eq, Fin.revPerm_apply,
    Matrix.vandermonde_apply, Fin.val_rev]
  congr 1
  omega

/-- Determinant of the square ascending Vandermonde matrix `ascVandermonde k b` for
`b : Fin (k + 1) → R`. -/
theorem det_ascVandermonde_succ (k : ℕ) (b : Fin (k + 1) → R) :
    (ascVandermonde k b).det = ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (b j - b i) := by
  rw [ascVandermonde_self_eq_vandermonde, Matrix.det_vandermonde]

/-- Determinant of the square descending Vandermonde matrix `descVandermonde k a` for
`a : Fin (k + 1) → R`. -/
theorem det_descVandermonde_succ (k : ℕ) (a : Fin (k + 1) → R) :
    (descVandermonde k a).det =
      (-1) ^ (k + 1).choose 2 * ∏ i : Fin (k + 1), ∏ j ∈ Finset.Ioi i, (a j - a i) := by
  rw [descVandermonde_self_eq_submatrix_revPerm, Matrix.det_permute', Matrix.det_vandermonde,
    sign_finRevPerm]
  push_cast
  rfl

private lemma sum_card_Ioi_fin (n : ℕ) :
    (∑ i : Fin n, (Finset.Ioi i).card) = n.choose 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Fin.sum_univ_succ, Fin.card_Ioi, Fin.val_zero, Nat.sub_zero, Nat.add_sub_cancel]
    have hsucc : ∀ i : Fin n, (Finset.Ioi i.succ).card = (Finset.Ioi i).card := by
      intro i
      simp only [Fin.card_Ioi, Fin.val_succ]
      omega
    simp_rw [hsucc]
    rw [ih, Nat.choose_succ_succ, Nat.choose_one_right, Nat.add_comm]

/-- Scaling all evaluation nodes by `c` scales the Vandermonde difference product over `i < j` in
`Fin n` by `c ^ n.choose 2`. -/
theorem prod_Ioi_smul {n : ℕ} (c : R) (a : Fin n → R) :
    ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (c * a j - c * a i) =
      c ^ n.choose 2 * ∏ i : Fin n, ∏ j ∈ Finset.Ioi i, (a j - a i) := by
  have hsub : ∀ i j : Fin n, c * a j - c * a i = c * (a j - a i) := fun _ _ ↦ (mul_sub _ _ _).symm
  simp_rw [hsub, Finset.prod_mul_distrib, Finset.prod_const]
  rw [Finset.prod_pow_eq_pow_sum, sum_card_Ioi_fin]

/-- Scaling the node vector `a : Fin n → R` by `c` scales `(Matrix.vandermonde (c • a)).det` by
`c ^ n.choose 2`. -/
theorem det_vandermonde_smul {n : ℕ} (c : R) (a : Fin n → R) :
    (Matrix.vandermonde (c • a)).det = c ^ n.choose 2 * (Matrix.vandermonde a).det := by
  simp only [Matrix.det_vandermonde, Pi.smul_apply, smul_eq_mul, prod_Ioi_smul]

/-- Scaling `b : Fin (k + 1) → R` by `c` scales `(ascVandermonde k (c • b)).det` by
`c ^ (k + 1).choose 2`. -/
theorem det_ascVandermonde_succ_smul (k : ℕ) (c : R) (b : Fin (k + 1) → R) :
    (ascVandermonde k (c • b)).det = c ^ (k + 1).choose 2 * (ascVandermonde k b).det := by
  rw [ascVandermonde_self_eq_vandermonde, ascVandermonde_self_eq_vandermonde, det_vandermonde_smul]

/-- Scaling `a : Fin (k + 1) → R` by `c` scales `(descVandermonde k (c • a)).det` by
`c ^ (k + 1).choose 2`. -/
theorem det_descVandermonde_succ_smul (k : ℕ) (c : R) (a : Fin (k + 1) → R) :
    (descVandermonde k (c • a)).det = c ^ (k + 1).choose 2 * (descVandermonde k a).det := by
  rw [det_descVandermonde_succ, det_descVandermonde_succ]
  simp only [Pi.smul_apply, smul_eq_mul, prod_Ioi_smul]
  ring

end SquareVandermonde

section Factorization

variable {R : Type*} [CommSemiring R]

/-- Vandermonde-diagonal factorization of the evaluation matrix of `ofHomogeneousCoeff α` as
`descVandermonde k a * Matrix.diagonal α * (ascVandermonde k b)ᵀ`. -/
theorem evalMatrix_ofHomogeneousCoeff {k n : ℕ} (α : Fin (k + 1) → R) (a b : Fin n → R) :
    evalMatrix (ofHomogeneousCoeff α) a b =
      descVandermonde k a * Matrix.diagonal α * (ascVandermonde k b)ᵀ := by
  ext r s
  rw [evalMatrix_apply, eval_ofHomogeneousCoeff, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_diagonal, descVandermonde_apply, Matrix.transpose_apply,
    ascVandermonde_apply, mul_comm (α i)]

/-- Vandermonde-diagonal factorization of the evaluation matrix of any bivariate polynomial `p`
homogeneous of degree `k` as
`descVandermonde k a * Matrix.diagonal (homogeneousCoeff k p) * (ascVandermonde k b)ᵀ`. -/
theorem evalMatrix_eq_mul_diagonal_mul_transpose {k n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) (a b : Fin n → R) :
    evalMatrix p a b =
      descVandermonde k a * Matrix.diagonal (homogeneousCoeff k p) *
        (ascVandermonde k b)ᵀ := by
  conv_lhs => rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact evalMatrix_ofHomogeneousCoeff (homogeneousCoeff k p) a b

end Factorization

/-! ### 4. Concrete complex cubic examples -/

section Examples

/-- The bivariate polynomial `(X 0 + X 1) ^ 3` over `ℂ` is homogeneous of degree `3`. -/
theorem isHomogeneous_add_X_pow_three :
    ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3).IsHomogeneous 3 := by
  rw [add_X_zero_X_one_pow]
  exact isHomogeneous_ofHomogeneousCoeff _

/-- Expanded monomial form of `(X 0 + X 1) ^ 3` in `MvPolynomial (Fin 2) ℂ`. -/
theorem add_X_pow_three_eq :
    (X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3 =
      X 0 ^ 3 + 3 * X 0 ^ 2 * X 1 + 3 * X 0 * X 1 ^ 2 + X 1 ^ 3 := by
  ring

/-- Evaluation matrix of `(X 0 + X 1) ^ 3` on four complex nodes `a b : Fin 4 → ℂ`. -/
theorem evalMatrix_add_X_pow_three_fin_four (a b : Fin 4 → ℂ) :
    evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3) a b =
      Matrix.of fun r s ↦ (a r + b s) ^ 3 := by
  ext r s
  simp

/-- The trinomial `X 0 ^ 3 + X 0 * X 1 ^ 2 + X 1 ^ 3` over `ℂ` is homogeneous of degree `3`. -/
theorem isHomogeneous_trinomial_cube :
    (X 0 ^ 3 + X 0 * X 1 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 := by
  have hx : (X 0 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 0
  have hy : (X 1 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 1 := isHomogeneous_X ℂ 1
  have h1 : ((X 0 : MvPolynomial (Fin 2) ℂ) ^ 3).IsHomogeneous 3 := by simpa using hx.pow 3
  have h2 : (X 0 * X 1 ^ 2 : MvPolynomial (Fin 2) ℂ).IsHomogeneous 3 := by
    simpa using hx.mul (hy.pow 2)
  have h3 : ((X 1 : MvPolynomial (Fin 2) ℂ) ^ 3).IsHomogeneous 3 := by simpa using hy.pow 3
  exact (h1.add h2).add h3

/-- Evaluation matrix of `X 0 ^ 3 + X 0 * X 1 ^ 2 + X 1 ^ 3` on four complex nodes
`a b : Fin 4 → ℂ`. -/
theorem evalMatrix_trinomial_cube_fin_four (a b : Fin 4 → ℂ) :
    evalMatrix (X 0 ^ 3 + X 0 * X 1 ^ 2 + X 1 ^ 3 : MvPolynomial (Fin 2) ℂ) a b =
      Matrix.of fun r s ↦ a r ^ 3 + a r * b s ^ 2 + b s ^ 3 := by
  ext r s
  simp

/-- Degree-`3` homogeneous coefficient vector `![1, 3, 3, 1]` of `(X 0 + X 1) ^ 3` over `ℂ`. -/
theorem homogeneousCoeff_add_X_pow_three :
    homogeneousCoeff 3 ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3) = ![(1 : ℂ), 3, 3, 1] := by
  rw [add_X_zero_X_one_pow]
  ext i
  rw [homogeneousCoeff_ofHomogeneousCoeff]
  fin_cases i <;> norm_num [Nat.choose]

/-- Factorization of the `3 × 3` complex evaluation matrix of `(X 0 + X 1) ^ 3` through
`descVandermonde 3 a`, `Matrix.diagonal ![1, 3, 3, 1]`, and `(ascVandermonde 3 b)ᵀ`. -/
theorem evalMatrix_add_X_pow_three_fin_three_eq_mul_diagonal (a b : Fin 3 → ℂ) :
    evalMatrix ((X 0 + X 1 : MvPolynomial (Fin 2) ℂ) ^ 3) a b =
      descVandermonde 3 a * Matrix.diagonal ![(1 : ℂ), 3, 3, 1] *
        (ascVandermonde 3 b)ᵀ := by
  rw [evalMatrix_eq_mul_diagonal_mul_transpose isHomogeneous_add_X_pow_three,
    homogeneousCoeff_add_X_pow_three]

end Examples

/-! ### 5. Rank bound and determinant vanishing for large matrix sizes -/

section RankAndVanishing

/-- Over any field `K`, the evaluation matrix of `ofHomogeneousCoeff α` for `α : Fin (k + 1) → K`
has rank at most `k + 1`. -/
theorem rank_evalMatrix_ofHomogeneousCoeff_le {K : Type*} [Field K] {k n : ℕ}
    (α : Fin (k + 1) → K) (a b : Fin n → K) :
    (evalMatrix (ofHomogeneousCoeff α) a b).rank ≤ k + 1 := by
  rw [evalMatrix_ofHomogeneousCoeff]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_le_width _)

/-- Over any field `K`, the evaluation matrix of a degree-`k` homogeneous bivariate polynomial `p`
has rank at most `k + 1`. -/
theorem rank_evalMatrix_le {K : Type*} [Field K] {k n : ℕ}
    {p : MvPolynomial (Fin 2) K} (hp : p.IsHomogeneous k) (a b : Fin n → K) :
    (evalMatrix p a b).rank ≤ k + 1 := by
  rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact rank_evalMatrix_ofHomogeneousCoeff_le (homogeneousCoeff k p) a b

/-- Over any commutative ring `R`, when `k + 2 ≤ n`, the evaluation matrix of
`ofHomogeneousCoeff α` (`α : Fin (k + 1) → R`) has determinant zero. -/
theorem det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge {R : Type*} [CommRing R] {k n : ℕ}
    (α : Fin (k + 1) → R) (hn : k + 2 ≤ n) (a b : Fin n → R) :
    (evalMatrix (ofHomogeneousCoeff α) a b).det = 0 := by
  rw [evalMatrix_ofHomogeneousCoeff]
  refine Matrix.det_mul_eq_zero_of_card_lt _ _ ?_
  simp only [Fintype.card_fin]
  omega

/-- Over any commutative ring `R`, when `k + 2 ≤ n`, the evaluation matrix of any degree-`k`
homogeneous bivariate polynomial `p` has determinant zero. -/
theorem det_evalMatrix_eq_zero_of_ge {R : Type*} [CommRing R] {k n : ℕ}
    {p : MvPolynomial (Fin 2) R} (hp : p.IsHomogeneous k) (hn : k + 2 ≤ n) (a b : Fin n → R) :
    (evalMatrix p a b).det = 0 := by
  rw [← ofHomogeneousCoeff_homogeneousCoeff hp]
  exact det_evalMatrix_ofHomogeneousCoeff_eq_zero_of_ge (homogeneousCoeff k p) hn a b

end RankAndVanishing

end Papers.arxiv_2601_17626
