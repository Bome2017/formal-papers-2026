module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization)
from: Augusto Ferrante, "On the Positivity of a Class of Cauchy-Like Matrices",
arXiv:2606.11100 (v1), https://arxiv.org/abs/2606.11100. Original paper copyright (c) 2026
the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
endorsement by the original authors is implied. See README.md. -/

public import Papers.arxiv_2606_11100.CauchyIdentities
public import Papers.arxiv_2606_11100.ScalarPositivity

import PaperLib.Analysis.TotalPositivity.PosDefCriterion
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.PosDef
import TauCeti.LinearAlgebra.Matrix.Minor
import TauCeti.RingTheory.MvPolynomial.Symmetric.Elementary

/-!
# Augmented Matrix Singularity (Lemma 3.2) and Positive Semidefiniteness (Proposition 3.2)

This module formalizes Sections 3.3 and 3.4 of Augusto Ferrante's
*On the Positivity of a Class of Cauchy-Like Matrices* (`arXiv:2606.11100v1`):

1. **The Hadamard product vector `v_{p,q} = u_p ∘ u_q`**, the scalar
   `γ_{p,q} = ((-1)^{n+p+1} + (-1)^{n+q+1}) / 2`, and the augmented `(n + 1) × (n + 1)` matrix
   `mathcal H_n^{(p,q)}(x)` (`Papers.arxiv_2606_11100.cauchyLikeAugMatrix`), indexed by
   `Fin (n + 1)` with top-left entry `s_{p,q}(x)`, border `v_{p,q}`, and lower-right block
   `A_n^{(p,q)}(x)`.
2. **Lemma 3.2**:
   - `A_n^{(p,q)}(x) w = γ_{p,q} v_{p,q}` (`Papers.arxiv_2606_11100.cauchyLikeAuxA_mulVec_wVec`)
   - `v_{p,q}ᵀ w = γ_{p,q} s_{p,q}(x)`
     (`Papers.arxiv_2606_11100.cauchyLikeHadamardVec_dotProduct_wVec`)
   - `mathcal H_n^{(p,q)}(x) [-γ_{p,q}; w] = 0`
     (`Papers.arxiv_2606_11100.cauchyLikeAugMatrix_mulVec_kernelVec`) and
     `det (mathcal H_n^{(p,q)}(x)) = 0`
     (`Papers.arxiv_2606_11100.det_cauchyLikeAugMatrix_eq_zero`)
3. **Proposition 3.2**:
   `mathcal H_n^{(p,q)}(x)` is positive semidefinite for all positive pairwise distinct nodes `x`
   and all `p, q : ℕ` (in particular `0 ≤ p, q ≤ n - 1`), proved by strong induction on `n` via the
   principal-minor criterion, remainder positivity, and the corank-one adjugate factorization. As
   a consequence, `A_n^{(p,q)}(x)` is positive semidefinite
   (`Papers.arxiv_2606_11100.cauchyLikeAuxA_posSemidef`).

## Main declarations

* `Papers.arxiv_2606_11100.cauchyLikeHadamardVec`, `Papers.arxiv_2606_11100.cauchyLikeGamma`,
  `Papers.arxiv_2606_11100.cauchyLikeAugMatrix`
* `Papers.arxiv_2606_11100.cauchyLikeAugKernelVec`,
  `Papers.arxiv_2606_11100.cauchyLikeAugKernelVec_ne_zero`
* `Papers.arxiv_2606_11100.cauchyLikeAuxA_eq_mul_add_mul`,
  `Papers.arxiv_2606_11100.cauchyLikeAuxA_mulVec_wVec`
* `Papers.arxiv_2606_11100.cauchyLikeHadamardVec_dotProduct_wVec`,
  `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_mulVec_kernelVec`
* `Papers.arxiv_2606_11100.det_cauchyLikeAugMatrix_eq_zero`
* `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_posSemidef`,
  `Papers.arxiv_2606_11100.cauchyLikeAuxA_posSemidef`

## Source correspondence

* `Cauchy-like-matrices.tex` (`arXiv:2606.11100v1`),
  Sections 3.3 and 3.4:
  - Augmented matrix definition: `Papers.arxiv_2606_11100.cauchyLikeHadamardVec`,
    `Papers.arxiv_2606_11100.cauchyLikeAugMatrix`
  - Lemma 3.2: `Papers.arxiv_2606_11100.cauchyLikeAuxA_mulVec_wVec`,
    `Papers.arxiv_2606_11100.cauchyLikeHadamardVec_dotProduct_wVec`,
    `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_mulVec_kernelVec`,
    `Papers.arxiv_2606_11100.det_cauchyLikeAugMatrix_eq_zero`
  - Proposition 3.2: `Papers.arxiv_2606_11100.cauchyLikeAugMatrix_posSemidef`,
    `Papers.arxiv_2606_11100.cauchyLikeAuxA_posSemidef`
-/

@[expose] public section

namespace Papers.arxiv_2606_11100

open Matrix

/-! ### 1. Hadamard vector `v_{p,q}`, scalar `γ_{p,q}`, and augmented matrix -/

section Defs

variable {ι R : Type*}

/-- Entrywise Hadamard product `v_{p,q} = u_p ∘ u_q`, with `i`-th entry
`e_p^{(i)}(x) * e_q^{(i)}(x)`. -/
noncomputable def cauchyLikeHadamardVec [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (p q : ℕ) : ι → R :=
  fun i ↦ cauchyLikeVec x p i * cauchyLikeVec x q i

/-- Definitional equation for `cauchyLikeHadamardVec`. -/
theorem cauchyLikeHadamardVec_def [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (p q : ℕ) :
    cauchyLikeHadamardVec x p q = fun i ↦ cauchyLikeVec x p i * cauchyLikeVec x q i :=
  rfl

/-- Entrywise evaluation of `cauchyLikeHadamardVec`. -/
@[simp, grind =]
theorem cauchyLikeHadamardVec_apply [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (p q : ℕ) (i : ι) :
    cauchyLikeHadamardVec x p q i = esymmNodesExcept x i p * esymmNodesExcept x i q :=
  rfl

/-- Index symmetry of the Hadamard product vector: `v_{p,q} = v_{q,p}`. -/
theorem cauchyLikeHadamardVec_comm [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) (p q : ℕ) :
    cauchyLikeHadamardVec x p q = cauchyLikeHadamardVec x q p := by
  ext i
  simp only [cauchyLikeHadamardVec_apply]
  ring

/-- Vanishing of `v_{p,q}` when either `p` or `q` is at least `|ι|`. -/
theorem cauchyLikeHadamardVec_eq_zero_of_le [Fintype ι] [DecidableEq ι] [CommSemiring R]
    (x : ι → R) {p q : ℕ} (hpq : Fintype.card ι ≤ p ∨ Fintype.card ι ≤ q) :
    cauchyLikeHadamardVec x p q = 0 := by
  ext i
  simp only [cauchyLikeHadamardVec_apply, Pi.zero_apply]
  rcases hpq with hp | hq
  · simp [esymmNodesExcept_eq_zero_of_le x i hp]
  · simp [esymmNodesExcept_eq_zero_of_le x i hq]

/-- The scalar `γ_{p,q} = β_p + β_q = ((-1)^{n+p+1} + (-1)^{n+q+1}) / 2`. -/
noncomputable def cauchyLikeGamma (n p q : ℕ) : ℝ :=
  cauchyLikeBeta n p + cauchyLikeBeta n q

/-- Definitional equation for `cauchyLikeGamma`. -/
theorem cauchyLikeGamma_def (n p q : ℕ) :
    cauchyLikeGamma n p q = cauchyLikeBeta n p + cauchyLikeBeta n q :=
  rfl

/-- Symmetry of `γ_{p,q}` in `p` and `q`. -/
theorem cauchyLikeGamma_comm (n p q : ℕ) :
    cauchyLikeGamma n p q = cauchyLikeGamma n q p :=
  add_comm _ _

/-- Closed-form expression `γ_{p,q} = ((-1)^{n + p + 1} + (-1)^{n + q + 1}) / 2`. -/
theorem cauchyLikeGamma_eq_add_div (n p q : ℕ) :
    cauchyLikeGamma n p q = ((-1 : ℝ) ^ (n + p + 1) + (-1 : ℝ) ^ (n + q + 1)) / 2 :=
  cauchyLikeBeta_add_cauchyLikeBeta

/-- The `(n + 1) × (n + 1)` augmented symmetric matrix `mathcal H_n^{(p,q)}(x)`, indexed with
top-left index `0` and lower indices `i.succ` for `i : Fin n`. -/
noncomputable def cauchyLikeAugMatrix {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ :=
  Matrix.of fun a b ↦
    Fin.cases
      (Fin.cases (scalarSymm x p q) (fun j ↦ cauchyLikeHadamardVec x p q j) b)
      (fun i ↦ Fin.cases (cauchyLikeHadamardVec x p q i) (fun j ↦ cauchyLikeAuxA x p q i j) b)
      a

/-- Definitional equation for `cauchyLikeAugMatrix`. -/
theorem cauchyLikeAugMatrix_def {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAugMatrix x p q =
      Matrix.of fun a b ↦
        Fin.cases
          (Fin.cases (scalarSymm x p q) (fun j ↦ cauchyLikeHadamardVec x p q j) b)
          (fun i ↦ Fin.cases (cauchyLikeHadamardVec x p q i) (fun j ↦ cauchyLikeAuxA x p q i j) b)
          a :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugMatrix_zero_zero {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAugMatrix x p q 0 0 = scalarSymm x p q :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugMatrix_zero_succ {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) (j : Fin n) :
    cauchyLikeAugMatrix x p q 0 j.succ = cauchyLikeHadamardVec x p q j :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugMatrix_succ_zero {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) (i : Fin n) :
    cauchyLikeAugMatrix x p q i.succ 0 = cauchyLikeHadamardVec x p q i :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugMatrix_succ_succ {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) (i j : Fin n) :
    cauchyLikeAugMatrix x p q i.succ j.succ = cauchyLikeAuxA x p q i j :=
  rfl

/-- Parameter symmetry of the augmented matrix:
`mathcal H_n^{(p,q)}(x) = mathcal H_n^{(q,p)}(x)`. -/
theorem cauchyLikeAugMatrix_comm {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAugMatrix x p q = cauchyLikeAugMatrix x q p := by
  ext a b
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) b) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) b) a
  · rw [cauchyLikeAugMatrix_zero_zero, cauchyLikeAugMatrix_zero_zero, scalarSymm_comm]
  · rw [cauchyLikeAugMatrix_zero_succ, cauchyLikeAugMatrix_zero_succ, cauchyLikeHadamardVec_comm]
  · rw [cauchyLikeAugMatrix_succ_zero, cauchyLikeAugMatrix_succ_zero, cauchyLikeHadamardVec_comm]
  · rw [cauchyLikeAugMatrix_succ_succ, cauchyLikeAugMatrix_succ_succ, cauchyLikeAuxA_comm]

/-- Matrix symmetry of `mathcal H_n^{(p,q)}(x)`. -/
theorem cauchyLikeAugMatrix_isSymm {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    (cauchyLikeAugMatrix x p q).IsSymm := by
  ext a b
  refine Fin.cases (Fin.cases rfl (fun _ ↦ rfl) b) (fun i ↦ Fin.cases rfl (fun j ↦ ?_) b) a
  simp only [transpose_apply, cauchyLikeAugMatrix_succ_succ]
  exact congrFun (congrFun (cauchyLikeAuxA_isSymm x p q).eq i) j

/-- Hermitian symmetry of `mathcal H_n^{(p,q)}(x)` over `ℝ`. -/
theorem cauchyLikeAugMatrix_isHermitian {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    (cauchyLikeAugMatrix x p q).IsHermitian := by
  rw [isHermitian_iff_isSymm]
  exact cauchyLikeAugMatrix_isSymm x p q

/-- Lower-right `Fin n × Fin n` principal submatrix of `mathcal H_n^{(p,q)}(x)` equals
`A_n^{(p,q)}(x)`. -/
theorem cauchyLikeAugMatrix_submatrix_succ {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    (cauchyLikeAugMatrix x p q).submatrix Fin.succ Fin.succ = cauchyLikeAuxA x p q :=
  rfl

/-- Diagonal reduction of `mathcal H_n^{(p,q)}(x)` when `n ≤ p` or `n ≤ q`: only the `(0, 0)`
entry `s_{p,q}(x)` can be nonzero. -/
theorem cauchyLikeAugMatrix_eq_diagonal_of_le {n : ℕ} (x : Fin n → ℝ) {p q : ℕ}
    (hpq : n ≤ p ∨ n ≤ q) :
    cauchyLikeAugMatrix x p q = diagonal (Fin.cases (scalarSymm x p q) fun _ ↦ 0) := by
  have hcard : Fintype.card (Fin n) ≤ p ∨ Fintype.card (Fin n) ≤ q := by simpa using hpq
  have hv0 : cauchyLikeHadamardVec x p q = 0 := cauchyLikeHadamardVec_eq_zero_of_le x hcard
  have hA0 : cauchyLikeAuxA x p q = 0 := cauchyLikeAuxA_eq_zero_of_le x hcard
  ext a b
  refine Fin.cases (Fin.cases ?_ (fun j ↦ ?_) b) (fun i ↦ Fin.cases ?_ (fun j ↦ ?_) b) a
  · simp
  · have hvj := congrFun hv0 j
    simp only [cauchyLikeHadamardVec_apply, Pi.zero_apply] at hvj
    rw [cauchyLikeAugMatrix_zero_succ, cauchyLikeHadamardVec_apply, hvj,
      diagonal_apply_ne _ (Fin.succ_ne_zero j).symm]
  · have hvi := congrFun hv0 i
    simp only [cauchyLikeHadamardVec_apply, Pi.zero_apply] at hvi
    rw [cauchyLikeAugMatrix_succ_zero, cauchyLikeHadamardVec_apply, hvi,
      diagonal_apply_ne _ (Fin.succ_ne_zero i)]
  · have hAij := congrFun (congrFun hA0 i) j
    simp only [cauchyLikeAuxA_apply, Matrix.zero_apply] at hAij
    rw [cauchyLikeAugMatrix_succ_succ, cauchyLikeAuxA_apply, hAij]
    by_cases hij : i = j <;> simp [hij]

/-- The augmented kernel vector `[-γ_{p,q}; w] : Fin (n + 1) → ℝ`. -/
noncomputable def cauchyLikeAugKernelVec {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) : Fin (n + 1) → ℝ :=
  Fin.cases (-cauchyLikeGamma n p q) (cauchyLikeWVec x)

/-- Definitional equation for `cauchyLikeAugKernelVec`. -/
theorem cauchyLikeAugKernelVec_def {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAugKernelVec x p q = Fin.cases (-cauchyLikeGamma n p q) (cauchyLikeWVec x) :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugKernelVec_zero {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAugKernelVec x p q 0 = -cauchyLikeGamma n p q :=
  rfl

@[simp, grind =]
theorem cauchyLikeAugKernelVec_succ {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) (i : Fin n) :
    cauchyLikeAugKernelVec x p q i.succ = cauchyLikeWVec x i :=
  rfl

/-- For `0 < n` and positive distinct nodes `x`, `[-γ_{p,q}; w] ≠ 0`. -/
theorem cauchyLikeAugKernelVec_ne_zero {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    cauchyLikeAugKernelVec x p q ≠ 0 := by
  intro h0
  apply cauchyLikeWVec_ne_zero hn hx_pos hx_inj
  ext i
  simpa using congrFun h0 i.succ

end Defs

/-! ### 2. Kernel identity and singularity of `mathcal H_n^{(p,q)}(x)` (Lemma 3.2) -/

section Singularity

open Polynomial

/-- Factorization `A_n^{(p,q)}(x) = U_p K U_q + U_q K U_p`. -/
theorem cauchyLikeAuxA_eq_mul_add_mul {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    cauchyLikeAuxA x p q =
      cauchyLikeDiag x p * cauchy x x * cauchyLikeDiag x q +
        cauchyLikeDiag x q * cauchy x x * cauchyLikeDiag x p := by
  ext i j
  simp only [cauchyLikeAuxA_apply, Matrix.add_apply, cauchyLikeDiag_def, Matrix.diagonal_mul,
    Matrix.mul_diagonal, cauchy_apply, cauchyLikeVec_apply]
  rw [← one_div, div_eq_mul_inv]
  ring

/-- Matrix-vector identity `A_n^{(p,q)}(x) w = γ_{p,q} v_{p,q}` for positive pairwise distinct
nodes `x : Fin n → ℝ` and all `p, q : ℕ`. -/
theorem cauchyLikeAuxA_mulVec_wVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    cauchyLikeAuxA x p q *ᵥ cauchyLikeWVec x =
      cauchyLikeGamma n p q • cauchyLikeHadamardVec x p q := by
  rw [cauchyLikeAuxA_eq_mul_add_mul, add_mulVec, ← mulVec_mulVec, ← mulVec_mulVec,
    ← mulVec_mulVec, ← mulVec_mulVec,
    cauchy_mulVec_diag_mulVec_wVec hx_pos hx_inj q,
    cauchy_mulVec_diag_mulVec_wVec hx_pos hx_inj p]
  ext i
  simp only [Pi.add_apply, cauchyLikeDiag_def, mulVec_diagonal, mulVec_smul, Pi.smul_apply,
    smul_eq_mul, cauchyLikeVec_apply, cauchyLikeGamma_def, cauchyLikeHadamardVec_apply]
  ring

private theorem natDegree_cauchyLikeProdPoly_le {n : ℕ} (x : Fin n → ℝ) :
    (cauchyLikeProdPoly x Finset.univ).natDegree ≤ n := by
  have hdeg : ∀ k : Fin n, (1 + Polynomial.C (x k) * Polynomial.X).natDegree ≤ 1 := fun k ↦ by
    refine (Polynomial.natDegree_add_le (1 : ℝ[X]) (Polynomial.C (x k) * Polynomial.X)).trans ?_
    simp only [Polynomial.natDegree_one]
    exact max_le (Nat.zero_le 1)
      ((Polynomial.natDegree_C_mul_le (x k) Polynomial.X).trans Polynomial.natDegree_X_le)
  have hprod : (∏ k ∈ Finset.univ, (1 + Polynomial.C (x k) * Polynomial.X)).natDegree ≤
      ∑ k : Fin n, (1 + Polynomial.C (x k) * Polynomial.X).natDegree :=
    Polynomial.natDegree_prod_le Finset.univ fun k ↦ 1 + Polynomial.C (x k) * Polynomial.X
  rw [cauchyLikeProdPoly_def]
  exact hprod.trans ((Finset.sum_le_sum fun k _ ↦ hdeg k).trans_eq (by simp))

private theorem cauchyLikeProdPoly_eq_sum {n : ℕ} (x : Fin n → ℝ) {N : ℕ} (hN : n ≤ N) :
    cauchyLikeProdPoly x Finset.univ =
      ∑ a ∈ Finset.range (N + 1), Polynomial.C (esymmNodes x a) * Polynomial.X ^ a := by
  have hdeg : (cauchyLikeProdPoly x Finset.univ).natDegree < N + 1 :=
    lt_of_le_of_lt (natDegree_cauchyLikeProdPoly_le x) (Nat.lt_succ_of_le hN)
  rw [Polynomial.as_sum_range' _ (N + 1) hdeg]
  refine Finset.sum_congr rfl fun a _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, coeff_cauchyLikeProdPoly_univ]

private theorem cauchyLikeProdPoly_comp_neg_eq_sum {n : ℕ} (x : Fin n → ℝ) {N : ℕ} (hN : n ≤ N) :
    (cauchyLikeProdPoly x Finset.univ).comp (-Polynomial.X) =
      ∑ b ∈ Finset.range (N + 1),
        Polynomial.C ((-1 : ℝ) ^ b * esymmNodes x b) * Polynomial.X ^ b := by
  have hdeg : ((cauchyLikeProdPoly x Finset.univ).comp (-Polynomial.X)).natDegree < N + 1 := by
    have h1 : ((cauchyLikeProdPoly x Finset.univ).comp (-Polynomial.X)).natDegree ≤
        (cauchyLikeProdPoly x Finset.univ).natDegree :=
      Polynomial.natDegree_comp_le.trans (by simp)
    exact lt_of_le_of_lt (h1.trans (natDegree_cauchyLikeProdPoly_le x)) (Nat.lt_succ_of_le hN)
  rw [Polynomial.as_sum_range' _ (N + 1) hdeg]
  refine Finset.sum_congr rfl fun b _ ↦ ?_
  rw [← Polynomial.C_mul_X_pow_eq_monomial, coeff_cauchyLikeProdPoly_comp_neg,
    coeff_cauchyLikeProdPoly_univ]

private theorem bivariate_sub_pow_eq_mul_sum {R : Type*} [CommRing R] (τ η : R) {a b : ℕ}
    (hab : a < b) :
    τ ^ b * η ^ a - τ ^ a * η ^ b =
      (τ - η) * ∑ m ∈ Finset.range (b - a), τ ^ (b - 1 - m) * η ^ (a + m) := by
  have hgeom : ∀ k : ℕ, (τ - η) * ∑ m ∈ Finset.range k, τ ^ (k - 1 - m) * η ^ m =
      τ ^ k - η ^ k := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ]
      simp only [Nat.add_sub_cancel]
      rw [mul_add, Finset.mul_sum]
      have hsub : ∑ m ∈ Finset.range k, (τ - η) * (τ ^ (k - m) * η ^ m) =
          τ * ((τ - η) * ∑ m ∈ Finset.range k, τ ^ (k - 1 - m) * η ^ m) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < k := Finset.mem_range.mp hm
        rw [show k - m = (k - 1 - m) + 1 by omega, pow_succ]
        ring
      rw [hsub, ih, Nat.sub_self, pow_zero, one_mul]
      ring
  have hfac : τ ^ b * η ^ a - τ ^ a * η ^ b = τ ^ a * η ^ a * (τ ^ (b - a) - η ^ (b - a)) := by
    rw [mul_sub, mul_right_comm (τ ^ a) (η ^ a) (τ ^ (b - a)), ← pow_add,
      Nat.add_sub_of_le hab.le, mul_assoc, ← pow_add, Nat.add_sub_of_le hab.le]
  rw [hfac, ← hgeom (b - a)]
  calc τ ^ a * η ^ a * ((τ - η) * ∑ m ∈ Finset.range (b - a), τ ^ ((b - a) - 1 - m) * η ^ m)
    _ = ∑ m ∈ Finset.range (b - a),
          τ ^ a * η ^ a * ((τ - η) * (τ ^ (b - a - 1 - m) * η ^ m)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
    _ = (τ - η) * ∑ m ∈ Finset.range (b - a), τ ^ (b - 1 - m) * η ^ (a + m) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun m hm ↦ ?_
        have hm_lt : m < b - a := Finset.mem_range.mp hm
        have hexp : a + (b - a - 1 - m) = b - 1 - m := by omega
        calc τ ^ a * η ^ a * ((τ - η) * (τ ^ (b - a - 1 - m) * η ^ m))
          _ = (τ - η) * ((τ ^ a * τ ^ (b - a - 1 - m)) * (η ^ a * η ^ m)) := by ring
          _ = (τ - η) * (τ ^ (b - 1 - m) * η ^ (a + m)) := by rw [← pow_add, ← pow_add, hexp]

private theorem bivariate_poly_sub_eq_lin_mul {n : ℕ} (x : Fin n → ℝ) (N : ℕ) (hnN : n ≤ N) :
    let Eτ : ℝ[X] := cauchyLikeProdPoly x Finset.univ
    let EτNeg : ℝ[X] := Eτ.comp (-Polynomial.X)
    let Eη : (ℝ[X])[X] := Eτ.map Polynomial.C
    let EηNeg : (ℝ[X])[X] := EτNeg.map Polynomial.C
    let linXY : (ℝ[X])[X] := Polynomial.C Polynomial.X - Polynomial.X
    let S_pair : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    Eη * Polynomial.C EτNeg - Polynomial.C Eτ * EηNeg =
      linXY * ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
        Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
          ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1))) *
          ∑ m ∈ Finset.range (ab.2 - ab.1),
            Polynomial.C (Polynomial.X ^ (ab.2 - 1 - m)) * Polynomial.X ^ (ab.1 + m) := by
  intro Eτ EτNeg Eη EηNeg linXY S_pair
  have hEτ_sum : Eτ = ∑ a ∈ Finset.range (N + 1),
      Polynomial.C (esymmNodes x a) * Polynomial.X ^ a := cauchyLikeProdPoly_eq_sum x hnN
  have hEτNeg_sum : EτNeg = ∑ b ∈ Finset.range (N + 1),
      Polynomial.C ((-1 : ℝ) ^ b * esymmNodes x b) * Polynomial.X ^ b :=
    cauchyLikeProdPoly_comp_neg_eq_sum x hnN
  have hEη_sum : Eη = ∑ a ∈ Finset.range (N + 1),
      Polynomial.C (Polynomial.C (esymmNodes x a)) * Polynomial.X ^ a := by
    have h := congrArg (Polynomial.map (Polynomial.C : ℝ →+* ℝ[X])) hEτ_sum
    simpa [Eη, Polynomial.map_sum] using h
  have hEηNeg_sum : EηNeg = ∑ b ∈ Finset.range (N + 1),
      Polynomial.C (Polynomial.C ((-1 : ℝ) ^ b * esymmNodes x b)) * Polynomial.X ^ b := by
    have h := congrArg (Polynomial.map (Polynomial.C : ℝ →+* ℝ[X])) hEτNeg_sum
    simpa [EηNeg, Polynomial.map_sum] using h
  have hexpand :
      Eη * Polynomial.C EτNeg - Polynomial.C Eτ * EηNeg =
        ∑ ab ∈ S_pair,
          Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 * (-1 : ℝ) ^ ab.2)) *
            (Polynomial.C (Polynomial.X ^ ab.2) * Polynomial.X ^ ab.1 -
              Polynomial.C (Polynomial.X ^ ab.1) * Polynomial.X ^ ab.2) := by
    rw [hEη_sum, hEτNeg_sum, hEτ_sum, hEηNeg_sum, map_sum, map_sum]
    simp_rw [map_mul, map_pow, Finset.sum_mul, Finset.mul_sum]
    rw [← Finset.sum_sub_distrib]
    dsimp only [S_pair]
    rw [Finset.sum_product]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    simp only [map_neg, map_one]
    ring
  rw [hexpand]
  let f : ℕ × ℕ → (ℝ[X])[X] := fun ab ↦
    Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 * (-1 : ℝ) ^ ab.2)) *
      (Polynomial.C (Polynomial.X ^ ab.2) * Polynomial.X ^ ab.1 -
        Polynomial.C (Polynomial.X ^ ab.1) * Polynomial.X ^ ab.2)
  have hsplit1 := Finset.sum_filter_add_sum_filter_not S_pair (fun z : ℕ × ℕ ↦ z.1 < z.2) f
  have hsplit2 := Finset.sum_filter_add_sum_filter_not (S_pair.filter fun z : ℕ × ℕ ↦ ¬ z.1 < z.2)
    (fun z : ℕ × ℕ ↦ z.2 < z.1) f
  have hdiag_zero :
      ∑ ab ∈ (S_pair.filter fun z : ℕ × ℕ ↦ ¬ z.1 < z.2).filter (fun z : ℕ × ℕ ↦ ¬ z.2 < z.1),
        f ab = 0 := by
    refine Finset.sum_eq_zero fun ab hab ↦ ?_
    simp only [Finset.mem_filter] at hab
    have heq : ab.1 = ab.2 := by omega
    simp [f, heq]
  have hswap :
      ∑ ab ∈ (S_pair.filter fun z : ℕ × ℕ ↦ ¬ z.1 < z.2).filter (fun z : ℕ × ℕ ↦ z.2 < z.1),
        f ab =
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2), f (ab.2, ab.1) := by
    refine Finset.sum_bij (fun ab _ ↦ (ab.2, ab.1)) (fun ab hab ↦ ?_)
      (fun a₁ _ a₂ _ h ↦ Prod.ext (congrArg Prod.snd h) (congrArg Prod.fst h))
      (fun ab hab ↦ ?_) (fun _ _ ↦ rfl)
    · simp only [Finset.mem_filter, S_pair, Finset.mem_product] at hab ⊢
      exact ⟨⟨hab.1.1.2, hab.1.1.1⟩, hab.2⟩
    · simp only [Finset.mem_filter, S_pair, Finset.mem_product] at hab
      refine ⟨(ab.2, ab.1), ?_, rfl⟩
      simp only [Finset.mem_filter, S_pair, Finset.mem_product]
      exact ⟨⟨⟨hab.1.2, hab.1.1⟩, by omega⟩, hab.2⟩
  rw [← hsplit1, ← hsplit2, hdiag_zero, add_zero, hswap, ← Finset.sum_add_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun ab hab ↦ ?_
  have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
  have hpow_fac := bivariate_sub_pow_eq_mul_sum (Polynomial.C (Polynomial.X : ℝ[X]))
    (Polynomial.X : (ℝ[X])[X]) hlt
  simp only [← map_pow] at hpow_fac
  have hcomb : f ab + f (ab.2, ab.1) =
      Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
        ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1))) *
        (Polynomial.C (Polynomial.X ^ ab.2) * Polynomial.X ^ ab.1 -
          Polynomial.C (Polynomial.X ^ ab.1) * Polynomial.X ^ ab.2) := by
    simp only [f, map_sub, map_mul, map_pow, map_neg, map_one]
    ring
  rw [hcomb, hpow_fac]
  dsimp only [linXY]
  ring

private theorem cauchyLikeHadamardVec_bivariate_poly_id {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) (N : ℕ) (hnN : n ≤ N) :
    let Uτ : Fin n → ℝ[X] := fun i ↦ cauchyLikeProdPoly x (Finset.univ.erase i)
    let Uη : Fin n → (ℝ[X])[X] := fun i ↦ (Uτ i).map Polynomial.C
    let S_pair : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    ∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i =
      Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n / 2)) *
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
          Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
            ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1))) *
            ∑ m ∈ Finset.range (ab.2 - ab.1),
              Polynomial.C (Polynomial.X ^ (ab.2 - 1 - m)) * Polynomial.X ^ (ab.1 + m) := by
  let Uτ : Fin n → ℝ[X] := fun i ↦ cauchyLikeProdPoly x (Finset.univ.erase i)
  let Eτ : ℝ[X] := cauchyLikeProdPoly x Finset.univ
  let EτNeg : ℝ[X] := Eτ.comp (-Polynomial.X)
  let Uη : Fin n → (ℝ[X])[X] := fun i ↦ (Uτ i).map Polynomial.C
  let Eη : (ℝ[X])[X] := Eτ.map Polynomial.C
  let EηNeg : (ℝ[X])[X] := EτNeg.map Polynomial.C
  let linXY : (ℝ[X])[X] := Polynomial.C Polynomial.X - Polynomial.X
  have hlinXY_ne : linXY ≠ 0 := by
    intro h0
    have hc := congrArg (fun f : (ℝ[X])[X] ↦ f.coeff 1) h0
    simp [linXY] at hc
  have hτ_id : ∑ i : Fin n, Polynomial.C (cauchyLikeZVec x i) * Uτ i =
      Polynomial.C (1 / 2 : ℝ) * (Eτ - Polynomial.C ((-1 : ℝ) ^ n) * EτNeg) := by
    have h := congrArg (fun p : ℝ[X] ↦ (1 / 2 : ℝ) • p)
      (two_smul_sum_zVec_mul_cauchyLikeProdPoly hn hx_pos hx_inj)
    rw [smul_smul, show (1 / 2 : ℝ) * 2 = 1 by norm_num, one_smul] at h
    simpa [Uτ, Eτ, EτNeg, Algebra.smul_def, Polynomial.algebraMap_eq] using h
  have hη_id : ∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) * Uη i =
      Polynomial.C (Polynomial.C (1 / 2 : ℝ)) *
        (Eη - Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n)) * EηNeg) := by
    have h := congrArg (Polynomial.map (Polynomial.C : ℝ →+* ℝ[X])) hτ_id
    simpa [Uη, Eη, EηNeg, Polynomial.map_sum] using h
  have hlin_lhs :
      linXY * ∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i =
        Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n / 2)) *
          (Eη * Polynomial.C EτNeg - Polynomial.C Eτ * EηNeg) := by
    have hterm (i : Fin n) :
        linXY * (Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i) =
          Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) * (Polynomial.C Eτ * Uη i) -
            Polynomial.C (Polynomial.C (cauchyLikeZVec x i) * Uτ i) * Eη := by
      have hUτi : (1 + Polynomial.C (x i) * Polynomial.X) * Uτ i = Eτ :=
        cauchyLikeProdPoly_univ_eq_mul_erase x i
      have hUηi : (1 + Polynomial.C (Polynomial.C (x i)) * Polynomial.X) * Uη i = Eη := by
        have h := congrArg (Polynomial.map (Polynomial.C : ℝ →+* ℝ[X])) hUτi
        simpa [Uη, Eη] using h
      have hfactor : linXY * Polynomial.C (Polynomial.C (x i)) =
          Polynomial.C (1 + Polynomial.C (x i) * Polynomial.X) -
            (1 + Polynomial.C (Polynomial.C (x i)) * Polynomial.X) := by
        simp only [linXY, map_add, map_one, map_mul]
        ring
      calc linXY * (Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i)
        _ = Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) *
              ((linXY * Polynomial.C (Polynomial.C (x i))) * (Polynomial.C (Uτ i) * Uη i)) := by
            simp only [cauchyLikeWVec_apply, map_mul]
            ring
        _ = Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) *
              ((Polynomial.C (1 + Polynomial.C (x i) * Polynomial.X) -
                (1 + Polynomial.C (Polynomial.C (x i)) * Polynomial.X)) *
                (Polynomial.C (Uτ i) * Uη i)) := by rw [hfactor]
        _ = Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) *
              ((Polynomial.C ((1 + Polynomial.C (x i) * Polynomial.X) * Uτ i)) * Uη i) -
            Polynomial.C (Polynomial.C (cauchyLikeZVec x i) * Uτ i) *
              ((1 + Polynomial.C (Polynomial.C (x i)) * Polynomial.X) * Uη i) := by
            simp only [map_mul]
            ring
        _ = Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) * (Polynomial.C Eτ * Uη i) -
            Polynomial.C (Polynomial.C (cauchyLikeZVec x i) * Uτ i) * Eη := by
            rw [hUτi, hUηi]
    have hsum1 : (∑ i : Fin n,
        Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) * (Polynomial.C Eτ * Uη i)) =
        Polynomial.C Eτ *
          ∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeZVec x i)) * Uη i := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hsum2 : (∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeZVec x i) * Uτ i) * Eη) =
        Polynomial.C (∑ i : Fin n, Polynomial.C (cauchyLikeZVec x i) * Uτ i) * Eη := by
      rw [← Finset.sum_mul, map_sum]
    rw [Finset.mul_sum]
    simp_rw [hterm]
    rw [Finset.sum_sub_distrib, hsum1, hsum2, hτ_id, hη_id,
      show (-1 : ℝ) ^ n / 2 = (1 / 2 : ℝ) * (-1 : ℝ) ^ n by ring]
    simp only [map_mul, map_sub]
    ring
  have hE_diff := bivariate_poly_sub_eq_lin_mul x N hnN
  dsimp only at hE_diff
  rw [hE_diff, mul_left_comm (Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n / 2))) linXY] at hlin_lhs
  exact mul_left_cancel₀ hlinXY_ne hlin_lhs

private theorem cauchyLikeHadamardVec_coeff_lhs {n : ℕ} (x : Fin n → ℝ) (p q : ℕ) :
    let Uτ : Fin n → ℝ[X] := fun i ↦ cauchyLikeProdPoly x (Finset.univ.erase i)
    let Uη : Fin n → (ℝ[X])[X] := fun i ↦ (Uτ i).map Polynomial.C
    ((∑ i : Fin n, Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i).coeff q).coeff
        p =
      cauchyLikeHadamardVec x p q ⬝ᵥ cauchyLikeWVec x := by
  intro Uτ Uη
  have hq :
      (∑ i : Fin n,
        Polynomial.C (Polynomial.C (cauchyLikeWVec x i) * Uτ i) * Uη i).coeff q =
      ∑ i : Fin n, (Polynomial.C (cauchyLikeWVec x i) * Uτ i) *
        Polynomial.C (esymmNodesExcept x i q) := by
    simp only [Polynomial.finsetSum_coeff, Polynomial.coeff_C_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    congr 1
    simp [Uη, Uτ, coeff_cauchyLikeProdPoly_erase]
  rw [hq]
  have hp : (∑ i : Fin n, (Polynomial.C (cauchyLikeWVec x i) * Uτ i) *
      Polynomial.C (esymmNodesExcept x i q)).coeff p =
      ∑ i : Fin n, cauchyLikeWVec x i * esymmNodesExcept x i q * esymmNodesExcept x i p := by
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_assoc, mul_comm (Uτ i), ← mul_assoc, ← map_mul, Polynomial.coeff_C_mul,
      show (Uτ i).coeff p = esymmNodesExcept x i p by
        simp [Uτ, coeff_cauchyLikeProdPoly_erase]]
  rw [hp]
  simp only [dotProduct, cauchyLikeHadamardVec_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  ring

private theorem cauchyLikeHadamardVec_coeff_rhs {n : ℕ} (x : Fin n → ℝ) {p q N : ℕ} (hpq : p ≤ q)
    (hpqN : p + q + 1 ≤ N) :
    let S_pair : Finset (ℕ × ℕ) := Finset.range (N + 1) ×ˢ Finset.range (N + 1)
    ((Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n / 2)) *
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
          Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
            ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1))) *
            ∑ m ∈ Finset.range (ab.2 - ab.1),
              Polynomial.C (Polynomial.X ^ (ab.2 - 1 - m)) *
                Polynomial.X ^ (ab.1 + m)).coeff q).coeff p =
      ((-1 : ℝ) ^ n / 2) * ∑ a ∈ Finset.range (p + 1),
        esymmNodes x a * esymmNodes x (p + q + 1 - a) *
          ((-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a) := by
  intro S_pair
  have hcoeff_outer :
      (Polynomial.C (Polynomial.C ((-1 : ℝ) ^ n / 2)) *
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
          Polynomial.C (Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
            ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1))) *
            ∑ m ∈ Finset.range (ab.2 - ab.1),
              Polynomial.C (Polynomial.X ^ (ab.2 - 1 - m)) * Polynomial.X ^ (ab.1 + m)).coeff q =
        Polynomial.C ((-1 : ℝ) ^ n / 2) *
          ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
            Polynomial.C (esymmNodes x ab.1 * esymmNodes x ab.2 *
              ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1)) *
              ∑ m ∈ Finset.range (ab.2 - ab.1),
                if ab.1 + m = q then Polynomial.X ^ (ab.2 - 1 - m) else 0 := by
    rw [Polynomial.coeff_C_mul]
    congr 1
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun ab _ ↦ ?_
    rw [Polynomial.coeff_C_mul]
    congr 1
    rw [Polynomial.finsetSum_coeff]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    rw [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow]
    by_cases hmq : ab.1 + m = q
    · simp [hmq]
    · have hmq' : q ≠ ab.1 + m := Ne.symm hmq
      simp [hmq, hmq']
  rw [hcoeff_outer, Polynomial.coeff_C_mul, Polynomial.finsetSum_coeff]
  simp_rw [Polynomial.coeff_C_mul]
  rw [Finset.mul_sum]
  have hinner (ab : ℕ × ℕ) (hab : ab ∈ S_pair.filter (fun z ↦ z.1 < z.2)) :
      (∑ m ∈ Finset.range (ab.2 - ab.1),
          if ab.1 + m = q then (Polynomial.X ^ (ab.2 - 1 - m) : ℝ[X]) else 0).coeff p =
        if ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1 then (1 : ℝ) else 0 := by
    have hlt : ab.1 < ab.2 := (Finset.mem_filter.mp hab).2
    have hsub : ∀ m : ℕ,
        (if ab.1 + m = q then (Polynomial.X ^ (ab.2 - 1 - m) : ℝ[X]) else 0).coeff p =
          if ab.1 + m = q ∧ ab.2 - 1 - m = p then (1 : ℝ) else 0 := fun m ↦ by
      by_cases h1 : ab.1 + m = q <;> by_cases h2 : ab.2 - 1 - m = p
      · simp [h1, h2]
      · have h2' : p ≠ ab.2 - 1 - m := Ne.symm h2
        simp [h1, h2, h2']
      · simp [h1]
      · simp [h1]
    rw [Polynomial.finsetSum_coeff]
    simp_rw [hsub]
    by_cases hcond : ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1
    · have hite : (if ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1 then (1 : ℝ) else 0) = 1 := by
        simp [hcond]
      rw [hite]
      have hq_ge : ab.1 ≤ q := hcond.1.trans hpq
      have hm_in : q - ab.1 ∈ Finset.range (ab.2 - ab.1) := Finset.mem_range.mpr (by omega)
      rw [Finset.sum_eq_single (q - ab.1)]
      · have h1 : ab.1 + (q - ab.1) = q ∧ ab.2 - 1 - (q - ab.1) = p := by omega
        simp [h1]
      · intro m _ hm_ne
        have hne : ¬ (ab.1 + m = q ∧ ab.2 - 1 - m = p) := by omega
        simp [hne]
      · intro hm_nmem
        exact (hm_nmem hm_in).elim
    · have hite : (if ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1 then (1 : ℝ) else 0) = 0 := by
        simp [hcond]
      rw [hite]
      refine Finset.sum_eq_zero fun m hm ↦ ?_
      have hm_lt : m < ab.2 - ab.1 := Finset.mem_range.mp hm
      have hne : ¬ (ab.1 + m = q ∧ ab.2 - 1 - m = p) := by omega
      simp [hne]
  have hfilt_rhs :
      (∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2 ∧ z.1 ≤ p ∧ z.2 = p + q + 1 - z.1),
          esymmNodes x ab.1 * esymmNodes x ab.2 * ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1)) =
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
          if ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1 then
            esymmNodes x ab.1 * esymmNodes x ab.2 * ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1)
          else 0 := by
    rw [← Finset.filter_filter, Finset.sum_filter]
  have hfilt_sum :
      (∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2),
          esymmNodes x ab.1 * esymmNodes x ab.2 * ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1) *
            (∑ m ∈ Finset.range (ab.2 - ab.1),
              if ab.1 + m = q then (Polynomial.X ^ (ab.2 - 1 - m) : ℝ[X]) else 0).coeff p) =
        ∑ ab ∈ S_pair.filter (fun z ↦ z.1 < z.2 ∧ z.1 ≤ p ∧ z.2 = p + q + 1 - z.1),
          esymmNodes x ab.1 * esymmNodes x ab.2 * ((-1 : ℝ) ^ ab.2 - (-1 : ℝ) ^ ab.1) := by
    rw [hfilt_rhs]
    refine Finset.sum_congr rfl fun ab hab ↦ ?_
    rw [hinner ab hab]
    by_cases hcond : ab.1 ≤ p ∧ ab.2 = p + q + 1 - ab.1
    · simp [hcond]
    · simp [hcond]
  rw [← Finset.mul_sum, hfilt_sum]
  congr 1
  refine Finset.sum_bij (fun ab _ ↦ ab.1) (fun ab hab ↦ ?_)
    (fun a₁ ha₁ a₂ ha₂ heq ↦ ?_) (fun a ha ↦ ?_) (fun ab hab ↦ ?_)
  · simp only [Finset.mem_filter, Finset.mem_range] at hab ⊢
    omega
  · simp only [Finset.mem_filter] at ha₁ ha₂
    ext <;> [exact heq; rw [ha₁.2.2.2, ha₂.2.2.2, heq]]
  · have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    refine ⟨(a, p + q + 1 - a), ?_, rfl⟩
    simp only [Finset.mem_filter, S_pair, Finset.mem_product, Finset.mem_range]
    refine ⟨⟨by omega, by omega⟩, by omega, ha_le, trivial⟩
  · have heq := (Finset.mem_filter.mp hab).2.2.2
    rw [heq]

private theorem cauchyLikeHadamardVec_dotProduct_wVec_of_le {n : ℕ} (hn : 0 < n) {x : Fin n → ℝ}
    (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) {p q : ℕ} (hpq : p ≤ q) :
    cauchyLikeHadamardVec x p q ⬝ᵥ cauchyLikeWVec x = cauchyLikeGamma n p q * scalarSymm x p q := by
  let N : ℕ := max n (p + q + 1)
  have hpoly_id := cauchyLikeHadamardVec_bivariate_poly_id hn hx_pos hx_inj N
    (le_max_left n (p + q + 1))
  have hcoeff := congrArg (fun P : (ℝ[X])[X] ↦ (P.coeff q).coeff p) hpoly_id
  rw [cauchyLikeHadamardVec_coeff_lhs x p q,
    cauchyLikeHadamardVec_coeff_rhs x hpq (le_max_right n (p + q + 1))] at hcoeff
  rw [hcoeff]
  rcases Nat.even_or_odd (p + q) with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hp_par : (-1 : ℝ) ^ (n + q + 1) = (-1 : ℝ) ^ (n + p + 1) := by
      have hprod : (-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (p + q) = (-1 : ℝ) ^ (n + q + 1) := by
        calc (-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (p + q)
          _ = (-1 : ℝ) ^ (n + q + 1 + 2 * p) := by rw [← pow_add]; congr 1; omega
          _ = (-1 : ℝ) ^ (n + q + 1) * ((-1 : ℝ) ^ 2) ^ p := by rw [pow_add, pow_mul]
          _ = (-1 : ℝ) ^ (n + q + 1) := by norm_num
      have heven : (-1 : ℝ) ^ (p + q) = 1 := by
        rw [hk, show k + k = 2 * k by omega, pow_mul]; norm_num
      rw [← hprod, heven, mul_one]
    have hgamma : cauchyLikeGamma n p q = (-1 : ℝ) ^ (n + p + 1) := by
      rw [cauchyLikeGamma_eq_add_div, hp_par]
      ring
    have hsign_term (a : ℕ) (ha : a ≤ p + q + 1) :
        (-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a = -2 * (-1 : ℝ) ^ a := by
      have hmul : (-1 : ℝ) ^ (p + q + 1 - a) * (-1 : ℝ) ^ a = (-1 : ℝ) ^ (p + q + 1) := by
        rw [← pow_add, Nat.sub_add_cancel ha]
      have hodd : (-1 : ℝ) ^ (p + q + 1) = -1 := by
        rw [hk, show k + k + 1 = 2 * k + 1 by omega, pow_succ, pow_mul]
        norm_num
      have hsq : (-1 : ℝ) ^ a * (-1 : ℝ) ^ a = 1 := by
        rw [← pow_add, show a + a = 2 * a by omega, pow_mul]; norm_num
      calc (-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a
        _ = ((-1 : ℝ) ^ (p + q + 1 - a) * (-1 : ℝ) ^ a) * (-1 : ℝ) ^ a - (-1 : ℝ) ^ a := by
            rw [mul_assoc, hsq, mul_one]
        _ = -1 * (-1 : ℝ) ^ a - (-1 : ℝ) ^ a := by rw [hmul, hodd]
        _ = -2 * (-1 : ℝ) ^ a := by ring
    rw [hgamma, scalarSymm_def, min_eq_left hpq, max_eq_right hpq]
    rw [Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a ha ↦ ?_
    have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
    have hpow_id : (-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (p - a) =
        (-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ a := by
      rw [← pow_add, ← pow_add]
      have hexp : n + p + 1 + (p - a) = (n + 1 + a) + 2 * (p - a) := by omega
      rw [hexp, pow_add, pow_mul]
      norm_num
    calc ((-1 : ℝ) ^ n / 2) *
          (esymmNodes x a * esymmNodes x (p + q + 1 - a) *
            ((-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a))
      _ = ((-1 : ℝ) ^ n / 2) *
            (esymmNodes x a * esymmNodes x (p + q + 1 - a) * (-2 * (-1 : ℝ) ^ a)) := by
          rw [hsign_term a (by omega)]
      _ = ((-1 : ℝ) ^ (n + 1) * (-1 : ℝ) ^ a) *
            (esymmNodes x a * esymmNodes x (p + q + 1 - a)) := by
          rw [pow_succ]; ring
      _ = ((-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (p - a)) *
            (esymmNodes x a * esymmNodes x (p + q + 1 - a)) := by rw [hpow_id]
      _ = (-1 : ℝ) ^ (n + p + 1) *
            ((-1 : ℝ) ^ (p - a) * esymmNodes x a * esymmNodes x (p + q + 1 - a)) := by ring
  · have hzero_term : ∀ a ∈ Finset.range (p + 1),
        (-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a = 0 := fun a ha ↦ by
      have ha_le : a ≤ p := Nat.lt_succ_iff.mp (Finset.mem_range.mp ha)
      rw [show p + q + 1 - a = a + 2 * (k + 1 - a) by omega, pow_add, pow_mul]
      norm_num
    have hsum0 : (∑ a ∈ Finset.range (p + 1),
        esymmNodes x a * esymmNodes x (p + q + 1 - a) *
          ((-1 : ℝ) ^ (p + q + 1 - a) - (-1 : ℝ) ^ a)) = 0 :=
      Finset.sum_eq_zero fun a ha ↦ by rw [hzero_term a ha, mul_zero]
    have hgamma0 : cauchyLikeGamma n p q = 0 := by
      have hmul : (-1 : ℝ) ^ (n + q + 1) = -((-1 : ℝ) ^ (n + p + 1)) := by
        have h1 : (-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (n + q + 1) =
            (-1 : ℝ) ^ (2 * (n + 1) + (p + q)) := by
          rw [← pow_add]; congr 1; omega
        have h2 : (-1 : ℝ) ^ (2 * (n + 1) + (p + q)) = -1 := by
          rw [hk, show 2 * (n + 1) + (2 * k + 1) = 2 * (n + 1 + k) + 1 by omega, pow_succ, pow_mul]
          norm_num
        have hsq : (-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (n + p + 1) = 1 := by
          rw [← pow_add, ← two_mul, pow_mul]; norm_num
        calc (-1 : ℝ) ^ (n + q + 1)
          _ = (-1 : ℝ) ^ (n + p + 1) * ((-1 : ℝ) ^ (n + p + 1) * (-1 : ℝ) ^ (n + q + 1)) := by
              rw [← mul_assoc, hsq, one_mul]
          _ = -((-1 : ℝ) ^ (n + p + 1)) := by rw [h1, h2]; ring
      rw [cauchyLikeGamma_eq_add_div, hmul]
      ring
    rw [hsum0, mul_zero, hgamma0, zero_mul]

/-- Scalar identity `v_{p,q}ᵀ w = γ_{p,q} s_{p,q}(x)` for positive pairwise distinct nodes
`x : Fin n → ℝ` and all `p, q : ℕ`. -/
theorem cauchyLikeHadamardVec_dotProduct_wVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    cauchyLikeHadamardVec x p q ⬝ᵥ cauchyLikeWVec x =
      cauchyLikeGamma n p q * scalarSymm x p q := by
  cases n with
  | zero =>
    have hs : scalarSymm x p q = 0 :=
      scalarSymm_eq_zero_of_le x (Or.inl (by simp))
    simp [dotProduct, hs]
  | succ m =>
    by_cases hpq : p ≤ q
    · exact cauchyLikeHadamardVec_dotProduct_wVec_of_le (Nat.succ_pos m) hx_pos hx_inj hpq
    · have hqp : q ≤ p := (not_le.mp hpq).le
      rw [cauchyLikeHadamardVec_comm, cauchyLikeGamma_comm, scalarSymm_comm]
      exact cauchyLikeHadamardVec_dotProduct_wVec_of_le (Nat.succ_pos m) hx_pos hx_inj hqp

/-- Null-vector identity `mathcal H_n^{(p,q)}(x) *ᵥ [-γ_{p,q}; w] = 0` for positive pairwise
distinct nodes `x : Fin n → ℝ` and all `p, q : ℕ`. -/
theorem cauchyLikeAugMatrix_mulVec_kernelVec {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    cauchyLikeAugMatrix x p q *ᵥ cauchyLikeAugKernelVec x p q = 0 := by
  ext a
  refine Fin.cases ?_ (fun i ↦ ?_) a
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, cauchyLikeAugMatrix_zero_zero,
      cauchyLikeAugKernelVec_zero, cauchyLikeAugMatrix_zero_succ, cauchyLikeAugKernelVec_succ,
      Pi.zero_apply]
    have hdot := cauchyLikeHadamardVec_dotProduct_wVec hx_pos hx_inj p q
    simp only [dotProduct] at hdot
    rw [hdot]
    ring
  · simp only [mulVec, dotProduct, Fin.sum_univ_succ, cauchyLikeAugMatrix_succ_zero,
      cauchyLikeAugKernelVec_zero, cauchyLikeAugMatrix_succ_succ, cauchyLikeAugKernelVec_succ,
      Pi.zero_apply]
    have hAw := congrFun (cauchyLikeAuxA_mulVec_wVec hx_pos hx_inj p q) i
    simp only [mulVec, dotProduct, Pi.smul_apply, smul_eq_mul] at hAw
    rw [hAw]
    ring

/-- Singularity of the augmented matrix: `det (mathcal H_n^{(p,q)}(x)) = 0` for positive pairwise
distinct nodes `x : Fin n → ℝ` and all `p, q : ℕ`. -/
theorem det_cauchyLikeAugMatrix_eq_zero {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    (cauchyLikeAugMatrix x p q).det = 0 := by
  cases n with
  | zero =>
    rw [Matrix.det_fin_one]
    simp [scalarSymm_eq_zero_of_le x (Or.inl (by simp))]
  | succ m =>
    obtain ⟨i, hi⟩ := Function.ne_iff.mp
      (cauchyLikeAugKernelVec_ne_zero (Nat.succ_pos m) hx_pos hx_inj p q)
    exact Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors
      (cauchyLikeAugMatrix_mulVec_kernelVec hx_pos hx_inj p q)
      (mem_nonZeroDivisors_of_ne_zero hi)

end Singularity

/-! ### 3. Block decomposition and positive semidefiniteness (Proposition 3.2) -/

section Positivity

private theorem matrix_sum_apply {ι m n R : Type*} [AddCommMonoid R]
    (s : Finset ι) (M : ι → Matrix m n R) (i : m) (j : n) :
    (∑ k ∈ s, M k) i j = ∑ k ∈ s, M k i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert k s hk _ => simp [Finset.sum_insert hk]

private theorem cauchyLikeAuxA_submatrix_eq_sum {n : ℕ} (x : Fin n → ℝ) (I : Finset (Fin n))
    (e : Fin I.card ≃ I) (p q : ℕ) :
    (cauchyLikeAuxA x p q).submatrix (fun k : Fin I.card ↦ (e k).1)
        (fun k : Fin I.card ↦ (e k).1) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (esymmOn x Iᶜ a * esymmOn x Iᶜ b) •
          cauchyLikeAuxA (fun k : Fin I.card ↦ x (e k).1) (p - a) (q - b) := by
  ext k l
  simp only [submatrix_apply, cauchyLikeAuxA_apply, matrix_sum_apply, Matrix.smul_apply,
    smul_eq_mul]
  rw [esymmNodesExcept_eq_sum_compl x I (e k).2 p,
    esymmNodesExcept_eq_sum_compl x I (e k).2 q,
    esymmNodesExcept_eq_sum_compl x I (e l).2 p,
    esymmNodesExcept_eq_sum_compl x I (e l).2 q]
  simp_rw [esymmOnExcept_eq_esymmNodesExcept x I e]
  simp only [Equiv.symm_apply_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [add_div]
  simp_rw [Finset.sum_div]
  have heq_add :
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (esymmOn x Iᶜ a * esymmNodesExcept (fun k ↦ x (e k).1) k (p - a) *
              (esymmOn x Iᶜ b * esymmNodesExcept (fun k ↦ x (e k).1) l (q - b))) /
            (x (e k).1 + x (e l).1)) +
        (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (esymmOn x Iᶜ a * esymmNodesExcept (fun k ↦ x (e k).1) l (p - a) *
              (esymmOn x Iᶜ b * esymmNodesExcept (fun k ↦ x (e k).1) k (q - b))) /
            (x (e k).1 + x (e l).1)) =
      ∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
        (esymmOn x Iᶜ a * esymmOn x Iᶜ b) *
          ((esymmNodesExcept (fun k ↦ x (e k).1) k (p - a) *
              esymmNodesExcept (fun k ↦ x (e k).1) l (q - b) +
            esymmNodesExcept (fun k ↦ x (e k).1) l (p - a) *
              esymmNodesExcept (fun k ↦ x (e k).1) k (q - b)) /
            (x (e k).1 + x (e l).1)) := by
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [← heq_add]

private theorem cauchyLikeAugMatrix_submatrix_zero_eq_sum {n : ℕ} (x : Fin n → ℝ)
    (I : Finset (Fin n)) (e : Fin I.card ≃ I) (p q : ℕ) :
    let ι : Fin (I.card + 1) → Fin (n + 1) := Fin.cases 0 fun k ↦ (e k).1.succ
    (cauchyLikeAugMatrix x p q).submatrix ι ι =
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (esymmOn x Iᶜ a * esymmOn x Iᶜ b) •
            cauchyLikeAugMatrix (fun k : Fin I.card ↦ x (e k).1) (p - a) (q - b)) +
        diagonal (Fin.cases (remainderSymm x I p q) fun _ ↦ 0) := by
  intro ι
  have hAuxA := cauchyLikeAuxA_submatrix_eq_sum x I e p q
  ext a b
  refine Fin.cases (Fin.cases ?_ (fun l ↦ ?_) b) (fun k ↦ Fin.cases ?_ (fun l ↦ ?_) b) a
  · simp only [submatrix_apply, ι, Fin.cases_zero, cauchyLikeAugMatrix_zero_zero,
      Matrix.add_apply, matrix_sum_apply, Matrix.smul_apply, smul_eq_mul,
      diagonal_apply_eq, remainderSymm_def]
    simp_rw [← scalarSymmOn_eq_scalarSymm x I e]
    ring
  · rw [submatrix_apply]
    dsimp only [ι]
    rw [Fin.cases_zero, Fin.cases_succ, cauchyLikeAugMatrix_zero_succ, Matrix.add_apply]
    simp_rw [matrix_sum_apply]
    rw [diagonal_apply_ne _ (Fin.succ_ne_zero l).symm, add_zero]
    simp only [Matrix.smul_apply, smul_eq_mul, cauchyLikeAugMatrix_zero_succ,
      cauchyLikeHadamardVec_apply]
    rw [esymmNodesExcept_eq_sum_compl x I (e l).2 p,
      esymmNodesExcept_eq_sum_compl x I (e l).2 q]
    simp_rw [esymmOnExcept_eq_esymmNodesExcept x I e, Equiv.symm_apply_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · rw [submatrix_apply]
    dsimp only [ι]
    rw [Fin.cases_succ, Fin.cases_zero, cauchyLikeAugMatrix_succ_zero, Matrix.add_apply]
    simp_rw [matrix_sum_apply]
    rw [diagonal_apply_ne _ (Fin.succ_ne_zero k), add_zero]
    simp only [Matrix.smul_apply, smul_eq_mul, cauchyLikeAugMatrix_succ_zero,
      cauchyLikeHadamardVec_apply]
    rw [esymmNodesExcept_eq_sum_compl x I (e k).2 p,
      esymmNodesExcept_eq_sum_compl x I (e k).2 q]
    simp_rw [esymmOnExcept_eq_esymmNodesExcept x I e, Equiv.symm_apply_apply,
      Finset.sum_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ ↦ Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  · have hkl := congrFun (congrFun hAuxA k) l
    simp only [submatrix_apply, matrix_sum_apply, Matrix.smul_apply, smul_eq_mul] at hkl
    rw [submatrix_apply]
    dsimp only [ι]
    simp_rw [Fin.cases_succ]
    rw [cauchyLikeAugMatrix_succ_succ, Matrix.add_apply]
    simp_rw [matrix_sum_apply]
    simp only [Matrix.smul_apply, smul_eq_mul, cauchyLikeAugMatrix_succ_succ]
    by_cases hkl_eq : k = l
    · subst hkl_eq
      rw [diagonal_apply_eq, Fin.cases_succ, add_zero, hkl]
    · rw [diagonal_apply_ne _ ((Fin.succ_injective _).ne hkl_eq), add_zero, hkl]

private theorem principalMinor_eq_det_submatrix_emb {κ ι : Type*} [Fintype ι] [DecidableEq κ]
    [DecidableEq ι] (A : Matrix κ κ ℝ) (f : ι ↪ κ) :
    A.principalMinor (Finset.univ.map f) = (A.submatrix f f).det := by
  let eqv : ↥(Finset.univ : Finset ι) ≃ ι :=
    ⟨Subtype.val, fun i ↦ ⟨i, Finset.mem_univ i⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩
  rw [← Matrix.principalMinor_submatrix A f Finset.univ, Matrix.principalMinor_def]
  exact Matrix.det_submatrix_equiv_self eqv (A.submatrix f f)

private theorem adjugate_diag_eq_det_submatrix_succAbove {n : ℕ}
    (H : Matrix (Fin (n + 1)) (Fin (n + 1)) ℝ) (i : Fin (n + 1)) :
    H.adjugate i i = (H.submatrix (Fin.succAbove i) (Fin.succAbove i)).det := by
  rw [Matrix.adjugate_fin_succ_eq_det_submatrix]
  simp

private theorem exists_collinear_ker_of_finrank_eq_one {n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} (hker : Module.finrank ℝ (LinearMap.ker H.mulVecLin) = 1)
    {u v : Fin n → ℝ} (hu_ne : u ≠ 0) (hv_ne : v ≠ 0) (hu : H *ᵥ u = 0) (hv : H *ᵥ v = 0) :
    ∃ t : ℝ, t ≠ 0 ∧ v = t • u := by
  let k₁ : LinearMap.ker H.mulVecLin := ⟨u, hu⟩
  let k₂ : LinearMap.ker H.mulVecLin := ⟨v, hv⟩
  have hk₁_ne : k₁ ≠ 0 := fun h0 ↦ hu_ne (congrArg Subtype.val h0)
  have hk₂_ne : k₂ ≠ 0 := fun h0 ↦ hv_ne (congrArg Subtype.val h0)
  have hnot_li : ¬ LinearIndependent ℝ ![k₁, k₂] := by
    intro hli
    have hle := hli.fintype_card_le_finrank
    rw [Fintype.card_fin, hker] at hle
    omega
  rw [Fintype.linearIndependent_iff] at hnot_li
  push Not at hnot_li
  obtain ⟨g, hg0, i₀, hgi₀⟩ := hnot_li
  have hsum : g 0 • k₁ + g 1 • k₂ = 0 := by
    simpa [Fin.sum_univ_two] using hg0
  have hg1_ne : g 1 ≠ 0 := by
    intro hg1
    have hg0_ne : g 0 ≠ 0 := by
      fin_cases i₀
      · exact hgi₀
      · exact absurd hg1 hgi₀
    rw [hg1, zero_smul, add_zero] at hsum
    exact hk₁_ne ((smul_eq_zero.mp hsum).resolve_left hg0_ne)
  have hg0_ne : g 0 ≠ 0 := by
    intro hg00
    rw [hg00, zero_smul, zero_add] at hsum
    exact hk₂_ne ((smul_eq_zero.mp hsum).resolve_left hg1_ne)
  refine ⟨-(g 0 / g 1), neg_ne_zero.mpr (div_ne_zero hg0_ne hg1_ne), ?_⟩
  have hcomb : g 0 • u + g 1 • v = 0 := congrArg Subtype.val hsum
  ext j
  have hj := congrFun hcomb j
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] at hj ⊢
  field_simp [hg1_ne]
  linarith

private theorem cauchyLikeAugMatrix_principalMinor_insert_zero_nonneg {n : ℕ}
    (ih : ∀ m < n, ∀ (y : Fin m → ℝ), (∀ i, 0 < y i) → Function.Injective y →
      ∀ p' q' : ℕ, (cauchyLikeAugMatrix y p' q').PosSemidef)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) (p q : ℕ)
    (I : Finset (Fin n)) (hI_ne : I ≠ Finset.univ) :
    0 ≤ (cauchyLikeAugMatrix x p q).principalMinor (insert 0 (I.image Fin.succ)) := by
  let e : Fin I.card ≃ I := I.equivFin.symm
  let xI : Fin I.card → ℝ := fun k ↦ x (e k).1
  have hxI_pos : ∀ k, 0 < xI k := fun k ↦ hx_pos (e k).1
  have hxI_inj : Function.Injective xI := hx_inj.comp (Subtype.val_injective.comp e.injective)
  have hI_lt : I.card < n := by
    have hle : I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hne_card : I.card ≠ n := fun hc ↦ hI_ne (Finset.eq_univ_of_card I (by simpa using hc))
    omega
  let ι : Fin (I.card + 1) ↪ Fin (n + 1) :=
    { toFun := Fin.cases 0 fun k ↦ (e k).1.succ
      inj' := fun a₁ a₂ h ↦ by
        rcases Fin.eq_zero_or_eq_succ a₁ with rfl | ⟨k₁, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ a₂ with rfl | ⟨k₂, rfl⟩
        · rfl
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact absurd h (Fin.succ_ne_zero _).symm
        · simp only [Fin.cases_zero, Fin.cases_succ] at h
          exact absurd h (Fin.succ_ne_zero _)
        · simp only [Fin.cases_succ] at h
          exact congrArg Fin.succ (e.injective (Subtype.ext (Fin.succ_injective _ h))) }
  have himg : Finset.univ.map ι = insert 0 (I.image Fin.succ) := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    refine Fin.cases ?_ (fun j ↦ ?_) a
    · exact ⟨fun _ ↦ Or.inl rfl, fun _ ↦ ⟨0, rfl⟩⟩
    · constructor
      · rintro ⟨b, hb⟩
        right
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨k, rfl⟩
        · change (0 : Fin (n + 1)) = j.succ at hb
          exact absurd hb (Fin.succ_ne_zero j).symm
        · change (e k).1.succ = j.succ at hb
          exact ⟨(e k).1, (e k).2, hb⟩
      · rintro (h0 | ⟨i, hi, hij⟩)
        · exact absurd h0 (Fin.succ_ne_zero j)
        · refine ⟨(e.symm ⟨i, hi⟩).succ, ?_⟩
          change (e (e.symm ⟨i, hi⟩)).1.succ = j.succ
          rw [Equiv.apply_symm_apply]
          exact hij
  rw [← himg, principalMinor_eq_det_submatrix_emb]
  have hdecomp := cauchyLikeAugMatrix_submatrix_zero_eq_sum x I e p q
  dsimp only at hdecomp
  change 0 ≤ ((cauchyLikeAugMatrix x p q).submatrix
    (Fin.cases 0 fun k ↦ (e k).1.succ) (Fin.cases 0 fun k ↦ (e k).1.succ)).det
  rw [hdecomp]
  have hpsd_sum :
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (esymmOn x Iᶜ a * esymmOn x Iᶜ b) •
            cauchyLikeAugMatrix xI (p - a) (q - b)).PosSemidef := by
    refine posSemidef_sum _ fun a _ ↦ posSemidef_sum _ fun b _ ↦ ?_
    have hc_nonneg : 0 ≤ esymmOn x Iᶜ a * esymmOn x Iᶜ b :=
      mul_nonneg (esymmOn_nonneg (fun i ↦ (hx_pos i).le) Iᶜ a)
        (esymmOn_nonneg (fun i ↦ (hx_pos i).le) Iᶜ b)
    exact (ih I.card hI_lt xI hxI_pos hxI_inj (p - a) (q - b)).smul hc_nonneg
  have hpsd_rem :
      (diagonal (Fin.cases (remainderSymm x I p q) fun _ ↦ 0 : Fin (I.card + 1) → ℝ)).PosSemidef :=
    PosSemidef.diagonal fun a ↦
      Fin.cases (remainderSymm_nonneg (fun i ↦ (hx_pos i).le) I p q) (fun _ ↦ le_rfl) a
  exact (hpsd_sum.add hpsd_rem).det_nonneg

private theorem cauchyLikeAugMatrix_principalMinor_image_succ_nonneg {n : ℕ}
    (ih : ∀ m < n, ∀ (y : Fin m → ℝ), (∀ i, 0 < y i) → Function.Injective y →
      ∀ p' q' : ℕ, (cauchyLikeAugMatrix y p' q').PosSemidef)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) (p q : ℕ)
    (I : Finset (Fin n)) (hI_ne : I ≠ Finset.univ) :
    0 ≤ (cauchyLikeAugMatrix x p q).principalMinor (I.image Fin.succ) := by
  let e : Fin I.card ≃ I := I.equivFin.symm
  let xI : Fin I.card → ℝ := fun k ↦ x (e k).1
  have hxI_pos : ∀ k, 0 < xI k := fun k ↦ hx_pos (e k).1
  have hxI_inj : Function.Injective xI := hx_inj.comp (Subtype.val_injective.comp e.injective)
  have hI_lt : I.card < n := by
    have hle : I.card ≤ (Finset.univ : Finset (Fin n)).card := Finset.card_le_univ I
    rw [Finset.card_univ, Fintype.card_fin] at hle
    have hne_card : I.card ≠ n := fun hc ↦ hI_ne (Finset.eq_univ_of_card I (by simpa using hc))
    omega
  let ι : Fin I.card ↪ Fin (n + 1) :=
    { toFun := fun k ↦ (e k).1.succ
      inj' := fun k₁ k₂ h ↦ e.injective (Subtype.ext (Fin.succ_injective _ h)) }
  have himg : Finset.univ.map ι = I.image Fin.succ := by
    ext a
    simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨k, hk⟩; exact ⟨(e k).1, (e k).2, hk⟩
    · rintro ⟨i, hi, hij⟩
      refine ⟨e.symm ⟨i, hi⟩, ?_⟩
      change (e (e.symm ⟨i, hi⟩)).1.succ = a
      rw [Equiv.apply_symm_apply]
      exact hij
  rw [← himg, principalMinor_eq_det_submatrix_emb]
  have hsub : (cauchyLikeAugMatrix x p q).submatrix ι ι =
      (cauchyLikeAuxA x p q).submatrix (fun k : Fin I.card ↦ (e k).1)
        (fun k : Fin I.card ↦ (e k).1) := rfl
  rw [hsub, cauchyLikeAuxA_submatrix_eq_sum x I e p q]
  have hpsd_sum :
      (∑ a ∈ Finset.range (p + 1), ∑ b ∈ Finset.range (q + 1),
          (esymmOn x Iᶜ a * esymmOn x Iᶜ b) •
            cauchyLikeAuxA xI (p - a) (q - b)).PosSemidef := by
    refine posSemidef_sum _ fun a _ ↦ posSemidef_sum _ fun b _ ↦ ?_
    have hc_nonneg : 0 ≤ esymmOn x Iᶜ a * esymmOn x Iᶜ b :=
      mul_nonneg (esymmOn_nonneg (fun i ↦ (hx_pos i).le) Iᶜ a)
        (esymmOn_nonneg (fun i ↦ (hx_pos i).le) Iᶜ b)
    have hA_psd : (cauchyLikeAuxA xI (p - a) (q - b)).PosSemidef :=
      (ih I.card hI_lt xI hxI_pos hxI_inj (p - a) (q - b)).submatrix Fin.succ
    exact hA_psd.smul hc_nonneg
  exact hpsd_sum.det_nonneg

private theorem det_cauchyLikeAuxA_nonneg_of_principalMinor {n : ℕ} (hn_pos : 0 < n)
    {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i) (hx_inj : Function.Injective x) (p q : ℕ)
    (hminor : ∀ j : Fin n, 0 ≤ (cauchyLikeAugMatrix x p q).principalMinor
      (insert 0 ((Finset.univ.erase j).image Fin.succ))) :
    0 ≤ (cauchyLikeAuxA x p q).det := by
  have : NeZero n := ⟨hn_pos.ne'⟩
  by_cases hgamma : cauchyLikeGamma n p q = 0
  · have hAw : cauchyLikeAuxA x p q *ᵥ cauchyLikeWVec x = 0 := by
      rw [cauchyLikeAuxA_mulVec_wVec hx_pos hx_inj p q, hgamma, zero_smul]
    obtain ⟨i, hiw⟩ := Function.ne_iff.mp (cauchyLikeWVec_ne_zero hn_pos hx_pos hx_inj)
    rw [Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors hAw
      (mem_nonZeroDivisors_of_ne_zero hiw)]
  · have hH_det0 : (cauchyLikeAugMatrix x p q).det = 0 :=
      det_cauchyLikeAugMatrix_eq_zero hx_pos hx_inj p q
    have hH_lt : (cauchyLikeAugMatrix x p q).rank < Fintype.card (Fin (n + 1)) :=
      Matrix.det_eq_zero_iff_rank_lt_card.mp hH_det0
    by_cases hcorank2 : (cauchyLikeAugMatrix x p q).rank + 2 ≤ Fintype.card (Fin (n + 1))
    · have hadj0 : (cauchyLikeAugMatrix x p q).adjugate = 0 :=
        Matrix.adjugate_eq_zero_of_rank_add_two_le hcorank2
      have h00 := congrFun (congrFun hadj0 0) 0
      rw [adjugate_diag_eq_det_submatrix_succAbove] at h00
      have hsub0 : (cauchyLikeAugMatrix x p q).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
          cauchyLikeAuxA x p q := rfl
      rw [hsub0, Matrix.zero_apply] at h00
      linarith
    · have hcorank1 : (cauchyLikeAugMatrix x p q).rank + 1 = Fintype.card (Fin (n + 1)) := by omega
      obtain ⟨v, c, hv_ne, _, hv_ker, hadj_eq⟩ :=
        (cauchyLikeAugMatrix_isSymm x p q).exists_adjugate_eq_smul_vecMulVec_self hcorank1
      have hbal := (cauchyLikeAugMatrix x p q).mulVecLin.finrank_range_add_finrank_ker
      rw [← Matrix.rank, Module.finrank_fintype_fun_eq_card] at hbal
      have hker1 : Module.finrank ℝ (LinearMap.ker (cauchyLikeAugMatrix x p q).mulVecLin) = 1 := by
        omega
      obtain ⟨t, ht_ne, rfl⟩ := exists_collinear_ker_of_finrank_eq_one hker1
        (cauchyLikeAugKernelVec_ne_zero hn_pos hx_pos hx_inj p q) hv_ne
        (cauchyLikeAugMatrix_mulVec_kernelVec hx_pos hx_inj p q) hv_ker
      have hw_ne := cauchyLikeWVec_ne_zero hn_pos hx_pos hx_inj
      obtain ⟨j, hjw⟩ := Function.ne_iff.mp hw_ne
      have hadj_jj : (cauchyLikeAugMatrix x p q).adjugate j.succ j.succ =
          (cauchyLikeAugMatrix x p q).principalMinor
            (insert 0 ((Finset.univ.erase j).image Fin.succ)) := by
        rw [adjugate_diag_eq_det_submatrix_succAbove]
        let emb : Fin n ↪ Fin (n + 1) :=
          { toFun := Fin.succAbove j.succ
            inj' := Fin.succAbove_right_injective }
        have himg : Finset.univ.map emb = insert 0 ((Finset.univ.erase j).image Fin.succ) := by
          ext a
          simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_insert,
            Finset.mem_image, Finset.mem_erase, ne_eq, emb]
          refine Fin.cases ?_ (fun i ↦ ?_) a
          · exact ⟨fun _ ↦ Or.inl rfl,
              fun _ ↦ ⟨0, Fin.succAbove_ne_zero_zero (Fin.succ_ne_zero j)⟩⟩
          · constructor
            · rintro ⟨k, hk⟩
              right
              refine ⟨i, ⟨fun he ↦ Fin.succAbove_ne j.succ k
                (hk.trans (congrArg Fin.succ he)), trivial⟩, rfl⟩
            · rintro (h0 | ⟨i', ⟨hi'ne, _⟩, heq⟩)
              · exact absurd h0 (Fin.succ_ne_zero i)
              · refine ⟨j.predAbove i.succ, Fin.succ_succAbove_predAbove ?_⟩
                intro he
                exact hi'ne (Fin.succ_injective _ (heq.trans he))
        rw [← himg, principalMinor_eq_det_submatrix_emb]
        rfl
      have hc_nonneg : 0 ≤ c * t ^ 2 := by
        have hjj := congrFun (congrFun hadj_eq j.succ) j.succ
        rw [hadj_jj] at hjj
        simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.smul_apply,
          cauchyLikeAugKernelVec_succ] at hjj
        have hpos_sq : 0 < (cauchyLikeWVec x j) ^ 2 := sq_pos_of_ne_zero hjw
        have hprod_nonneg : 0 ≤ (c * t ^ 2) * (cauchyLikeWVec x j) ^ 2 := by
          have heq : (c * t ^ 2) * (cauchyLikeWVec x j) ^ 2 =
              c * (t * cauchyLikeWVec x j * (t * cauchyLikeWVec x j)) := by ring
          rw [heq, ← hjj]
          exact hminor j
        exact nonneg_of_mul_nonneg_left hprod_nonneg hpos_sq
      have h00 := congrFun (congrFun hadj_eq 0) 0
      rw [adjugate_diag_eq_det_submatrix_succAbove] at h00
      have hsub0 : (cauchyLikeAugMatrix x p q).submatrix (Fin.succAbove 0) (Fin.succAbove 0) =
          cauchyLikeAuxA x p q := rfl
      rw [hsub0] at h00
      simp only [Matrix.smul_apply, smul_eq_mul, vecMulVec_apply, Pi.smul_apply,
        cauchyLikeAugKernelVec_zero] at h00
      rw [h00]
      have heq : c * (t * -cauchyLikeGamma n p q * (t * -cauchyLikeGamma n p q)) =
          (c * t ^ 2) * (cauchyLikeGamma n p q) ^ 2 := by ring
      rw [heq]
      exact mul_nonneg hc_nonneg (sq_nonneg _)

/-- Positive semidefiniteness of the augmented matrix `mathcal H_n^{(p,q)}(x)` for every `n : ℕ`,
positive pairwise distinct nodes `x : Fin n → ℝ`, and all `p, q : ℕ`. -/
theorem cauchyLikeAugMatrix_posSemidef :
    ∀ (n : ℕ) (x : Fin n → ℝ), (∀ i, 0 < x i) → Function.Injective x →
      ∀ p q : ℕ, (cauchyLikeAugMatrix x p q).PosSemidef := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hx_pos hx_inj p q
    by_cases hpq : n ≤ p ∨ n ≤ q
    · rw [cauchyLikeAugMatrix_eq_diagonal_of_le x hpq]
      refine PosSemidef.diagonal fun a ↦ ?_
      refine Fin.cases (scalarSymm_nonneg (fun i ↦ (hx_pos i).le) p q) (fun _ ↦ le_rfl) a
    · have hpn : p < n := not_le.mp (fun h ↦ hpq (Or.inl h))
      have hn_pos : 0 < n := lt_of_le_of_lt (Nat.zero_le p) hpn
      have H_herm := cauchyLikeAugMatrix_isHermitian x p q
      have hdet_A_nonneg : 0 ≤ (cauchyLikeAuxA x p q).det := by
        refine det_cauchyLikeAuxA_nonneg_of_principalMinor hn_pos hx_pos hx_inj p q fun j ↦ ?_
        refine cauchyLikeAugMatrix_principalMinor_insert_zero_nonneg ih hx_pos hx_inj p q
          (Finset.univ.erase j) fun h0 ↦ ?_
        exact (Finset.mem_erase.mp (h0 ▸ Finset.mem_univ j)).1 rfl
      rw [H_herm.posSemidef_iff_principalMinor_nonneg]
      intro S
      by_cases hS_univ : S = Finset.univ
      · rw [hS_univ]
        have himg_id : Finset.univ.map (Function.Embedding.refl (Fin (n + 1))) = Finset.univ := by
          ext a; simp
        rw [← himg_id, principalMinor_eq_det_submatrix_emb]
        change 0 ≤ (cauchyLikeAugMatrix x p q).det
        rw [det_cauchyLikeAugMatrix_eq_zero hx_pos hx_inj p q]
      · let I : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.succ ∈ S
        by_cases h0 : (0 : Fin (n + 1)) ∈ S
        · have hI_ne : I ≠ Finset.univ := by
            intro hIu
            apply hS_univ
            ext a
            simp only [Finset.mem_univ, iff_true]
            refine Fin.cases h0 (fun i ↦ ?_) a
            have hi : i ∈ I := hIu ▸ Finset.mem_univ i
            exact (Finset.mem_filter.mp hi).2
          have hSeq : S = insert 0 (I.image Fin.succ) := by
            ext a
            refine Fin.cases ?_ (fun i ↦ ?_) a
            · simp [h0]
            · simp [I, Finset.mem_insert, Finset.mem_image, Fin.succ_ne_zero]
          rw [hSeq]
          exact cauchyLikeAugMatrix_principalMinor_insert_zero_nonneg ih hx_pos hx_inj p q I hI_ne
        · have hSeq : S = I.image Fin.succ := by
            ext a
            refine Fin.cases ?_ (fun i ↦ ?_) a
            · simp [h0, Finset.mem_image]
            · simp [I, Finset.mem_image]
          rw [hSeq]
          by_cases hI_ne : I = Finset.univ
          · rw [hI_ne]
            let emb : Fin n ↪ Fin (n + 1) := ⟨Fin.succ, Fin.succ_injective n⟩
            have himg : Finset.univ.map emb = (Finset.univ : Finset (Fin n)).image Fin.succ := by
              ext a; simp [emb]
            rw [← himg, principalMinor_eq_det_submatrix_emb]
            exact hdet_A_nonneg
          · exact cauchyLikeAugMatrix_principalMinor_image_succ_nonneg ih hx_pos hx_inj p q I hI_ne

/-- **Positive semidefiniteness of `A_n^{(p,q)}(x)`**: for positive pairwise distinct nodes
`x : Fin n → ℝ` and all `p, q : ℕ`, `A_n^{(p,q)}(x)` is positive semidefinite. -/
theorem cauchyLikeAuxA_posSemidef {n : ℕ} {x : Fin n → ℝ} (hx_pos : ∀ i, 0 < x i)
    (hx_inj : Function.Injective x) (p q : ℕ) :
    (cauchyLikeAuxA x p q).PosSemidef := by
  have hH := cauchyLikeAugMatrix_posSemidef n x hx_pos hx_inj p q
  rw [← cauchyLikeAugMatrix_submatrix_succ]
  exact hH.submatrix Fin.succ

end Positivity

end Papers.arxiv_2606_11100
