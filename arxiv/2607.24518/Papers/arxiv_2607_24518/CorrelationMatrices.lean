module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lavinia Ghita, Dhruv Desai, Jake Goldberg,
   Roman Yokunda Enzmann, "Low-Rank Dependence Decomposition via Accelerated Symmetric
   Non-negative Matrix Factorization", arXiv:2607.24518 (v1), https://arxiv.org/abs/2607.24518.
   Original paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import PaperLib.Analysis.Matrix.EffectiveRank
public import PaperLib.LinearAlgebra.Matrix.HMatrix
public import Papers.arxiv_2607_24518.SymNMF

/-!
# Linear Factor Model Correlation Matrices, Absolute Correlation, and Ledoit–Wolf Shrinkage

This module formalizes unit-diagonal normalization, linear factor model covariance and correlation
matrices, the loss of positive semidefiniteness under entrywise absolute values, and Ledoit–Wolf
linear shrinkage from Section 3.1 (`\label{corr_intro}`), Section 4.2, and Appendix B
(`\label{app:matrices}`) of Lavinia Ghita, Dhruv Desai, Jake Goldberg, and Roman Yokunda Enzmann,
*"Low-Rank Dependence Decomposition via Accelerated Symmetric Non-negative Matrix Factorization"*
(`arXiv:2607.24518v1`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2607.24518».unitDiagNormalize`: unit-diagonal normalization
  $D^{-1/2} M D^{-1/2}$ with symmetry, diagonal, trace, entrywise non-negativity, PSD/PD, rank
  preservation, and Frobenius norm bounds.
* `Papers.«arxiv-2607.24518».factorModelCov` and `Papers.«arxiv-2607.24518».factorModelCorr`:
  linear factor model covariance $\mathrm{Cov}(\bm{X}) = A A^\top + \sigma_\varepsilon^2 I_n$ and
  population correlation matrix $C$, proving symmetry, unit diagonal, $|C_{ij}| \le 1$, PSD/PD,
  and entrywise non-negativity when $A \ge 0$.
* `Papers.«arxiv-2607.24518».absFactorModelCorr` and
  `Papers.«arxiv-2607.24518».exists_not_posSemidef_absFactorModelCorr`: entrywise absolute
  correlation matrix $|C|$ together with an explicit $4 \times 2$ factor witness showing that $|C|$
  need not remain positive semidefinite even when $C$ is positive definite.
* `Papers.«arxiv-2607.24518».ledoitWolfShrinkage`: Ledoit–Wolf linear shrinkage estimator
  $(1 - \lambda_{\mathrm{LW}}) S + \lambda_{\mathrm{LW}} (\mathrm{tr}(S)/n) I_n$, preserving
  symmetry, trace, unit diagonal, entrywise non-negativity, and positive semidefiniteness, and
  restoring strict positive definiteness and full rank whenever $\lambda_{\mathrm{LW}} \in (0, 1]$
  and $\mathrm{tr}(S) > 0$.

## Source correspondence

* Section 3.1 (`\label{corr_intro}`, lines 328–337): `unitDiagNormalize`, `factorModelCov`,
  `factorModelCorr`, `absFactorModelCorr`, `exists_not_posSemidef_absFactorModelCorr`.
* Section 4.2 (lines 539–542): `exists_not_posSemidef_absFactorModelCorr`,
  `posDef_ledoitWolfShrinkage`, `rank_ledoitWolfShrinkage`.
* Appendix B (`\label{app:matrices}`, lines 1193–1204): `factorModelCorr_nonneg_of_nonneg`,
  `ledoitWolfShrinkage`, `ledoitWolfShrinkage_isSymm`, `ledoitWolfShrinkage_trace`,
  `ledoitWolfShrinkage_diag_eq_one`, `isEntrywiseNonneg_ledoitWolfShrinkage`,
  `posSemidef_ledoitWolfShrinkage`, `posDef_ledoitWolfShrinkage`.
-/

public section

namespace Papers.arxiv_2607_24518

open Matrix
open scoped ComplexOrder Matrix.Norms.Frobenius

/-! ## 1. Unit-Diagonal Normalization -/

/-- Unit-diagonal normalization $D^{-1/2} M D^{-1/2}$ of a square real matrix $M$, with entry
$(i, j)$ equal to $M_{ij} / (\sqrt{M_{ii}} \sqrt{M_{jj}})$. -/
noncomputable def unitDiagNormalize {n : Type*} (M : Matrix n n ℝ) : Matrix n n ℝ :=
  Matrix.of fun i j ↦ M i j / (Real.sqrt (M i i) * Real.sqrt (M j j))

/-- Definitional formula for `unitDiagNormalize`. -/
theorem unitDiagNormalize_def {n : Type*} (M : Matrix n n ℝ) :
    unitDiagNormalize M =
      Matrix.of fun i j ↦ M i j / (Real.sqrt (M i i) * Real.sqrt (M j j)) := by
  rfl

/-- Pointwise entry formula for `unitDiagNormalize`. -/
@[simp, grind =]
theorem unitDiagNormalize_apply {n : Type*} (M : Matrix n n ℝ) (i j : n) :
    unitDiagNormalize M i j = M i j / (Real.sqrt (M i i) * Real.sqrt (M j j)) := by
  rfl

/-- Congruence factorization $D^{-1/2} M D^{-1/2}$ of `unitDiagNormalize M`. -/
theorem unitDiagNormalize_eq_diagonal_mul {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) :
    unitDiagNormalize M =
      diagonal (fun i ↦ (Real.sqrt (M i i))⁻¹) * M *
        diagonal (fun i ↦ (Real.sqrt (M i i))⁻¹) := by
  ext i j
  rw [unitDiagNormalize_apply, Matrix.mul_diagonal, Matrix.diagonal_mul, div_eq_mul_inv, mul_inv]
  ring

/-- Unit-diagonal normalization preserves symmetry. -/
theorem unitDiagNormalize_isSymm {n : Type*} {M : Matrix n n ℝ} (hM : M.IsSymm) :
    (unitDiagNormalize M).IsSymm := by
  ext i j
  simp only [Matrix.transpose_apply, unitDiagNormalize_apply]
  rw [hM.apply i j, mul_comm (Real.sqrt (M j j))]

/-- When $M_{ii} > 0$, the $i$-th diagonal entry of `unitDiagNormalize M` equals $1$. -/
theorem unitDiagNormalize_diag {n : Type*} {M : Matrix n n ℝ} {i : n} (h : 0 < M i i) :
    unitDiagNormalize M i i = 1 := by
  simp only [unitDiagNormalize_apply, Real.mul_self_sqrt (le_of_lt h)]
  exact div_self (ne_of_gt h)

/-- When all diagonal entries of $M$ are strictly positive, the trace of `unitDiagNormalize M`
equals the dimension $|n|$. -/
theorem unitDiagNormalize_trace {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : ∀ i, 0 < M i i) :
    (unitDiagNormalize M).trace = (Fintype.card n : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, unitDiagNormalize_diag (h _), Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- Unit-diagonal normalization preserves entrywise non-negativity. -/
theorem isEntrywiseNonneg_unitDiagNormalize {n : Type*} {M : Matrix n n ℝ}
    (hM : M.IsEntrywiseNonneg) : (unitDiagNormalize M).IsEntrywiseNonneg := by
  rw [Matrix.isEntrywiseNonneg_iff] at hM ⊢
  intro i j
  rw [unitDiagNormalize_apply]
  exact div_nonneg (hM i j) (mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _))

/-- Unit-diagonal normalization preserves positive semidefiniteness. -/
theorem posSemidef_unitDiagNormalize {n : Type*} [Finite n] {M : Matrix n n ℝ}
    (hM : M.PosSemidef) : (unitDiagNormalize M).PosSemidef := by
  classical
  have := Fintype.ofFinite n
  let d : n → ℝ := fun i ↦ (Real.sqrt (M i i))⁻¹
  have hdiag : (diagonal d)ᴴ = diagonal d := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hpsd : (diagonal d * M * (diagonal d)ᴴ).PosSemidef :=
    hM.mul_mul_conjTranspose_same (diagonal d)
  rwa [hdiag, ← unitDiagNormalize_eq_diagonal_mul] at hpsd

/-- Unit-diagonal normalization preserves positive definiteness. -/
theorem posDef_unitDiagNormalize {n : Type*} [Finite n] {M : Matrix n n ℝ} (hM : M.PosDef) :
    (unitDiagNormalize M).PosDef := by
  classical
  have := Fintype.ofFinite n
  let d : n → ℝ := fun i ↦ (Real.sqrt (M i i))⁻¹
  have hd : ∀ i, d i ≠ 0 := fun i ↦ by
    have hsingle : (Pi.single i (1 : ℝ) : n → ℝ) ≠ 0 :=
      Function.ne_iff.mpr ⟨i, by simp⟩
    have hdiag : 0 < M i i := by
      simpa [dotProduct, mulVec, Pi.single_apply] using hM.dotProduct_mulVec_pos hsingle
    exact inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr hdiag))
  have hinj : Function.Injective (diagonal d).vecMul := by
    intro x y hxy
    ext i
    have hi := congrFun hxy i
    simp only [Matrix.vecMul_diagonal] at hi
    exact mul_right_cancel₀ (hd i) hi
  have hdiag : (diagonal d)ᴴ = diagonal d := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.diagonal_transpose]
  have hpd : (diagonal d * M * (diagonal d)ᴴ).PosDef :=
    hM.mul_mul_conjTranspose_same hinj
  rwa [hdiag, ← unitDiagNormalize_eq_diagonal_mul] at hpd

/-- Unit-diagonal normalization never increases matrix rank. -/
theorem rank_unitDiagNormalize_le {n : Type*} [Fintype n] (M : Matrix n n ℝ) :
    (unitDiagNormalize M).rank ≤ M.rank := by
  classical
  rw [unitDiagNormalize_eq_diagonal_mul]
  exact (Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)

/-- When all diagonal entries of $M$ are strictly positive, unit-diagonal normalization preserves
matrix rank exactly. -/
theorem rank_unitDiagNormalize_eq {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : ∀ i, 0 < M i i) :
    (unitDiagNormalize M).rank = M.rank := by
  classical
  have hd : ∀ i, (Real.sqrt (M i i))⁻¹ ≠ 0 :=
    fun i ↦ inv_ne_zero (ne_of_gt (Real.sqrt_pos.mpr (h i)))
  rw [unitDiagNormalize_eq_diagonal_mul, Matrix.rank_mul_diagonal_of_ne_zero hd,
    Matrix.rank_diagonal_mul_of_ne_zero hd]

/-- When all diagonal entries of $M$ are strictly positive, the dimension $|n|$ is bounded above
by the squared Frobenius norm $\|D^{-1/2} M D^{-1/2}\|_F^2$. -/
theorem card_le_frobeniusNormSq_unitDiagNormalize {n : Type*} [Fintype n] {M : Matrix n n ℝ}
    (h : ∀ i, 0 < M i i) :
    (Fintype.card n : ℝ) ≤ ‖unitDiagNormalize M‖ ^ 2 :=
  card_le_frobeniusNormSq_of_unit_diag (unitDiagNormalize M)
    (fun i ↦ unitDiagNormalize_diag (h i))

/-! ## 2. Factor Model Covariance and Correlation Matrices -/

/-- Population covariance matrix $\mathrm{Cov}(\bm{X}) = A A^\top + \sigma_\varepsilon^2 I_n$
of the linear factor model $\bm{X} = A \bm{Z} + \bm{\varepsilon}$. -/
def factorModelCov {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) : Matrix n n ℝ :=
  A * Aᵀ + (σ_ε ^ 2) • (1 : Matrix n n ℝ)

/-- Definitional formula for `factorModelCov`. -/
theorem factorModelCov_def {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    factorModelCov A σ_ε = A * Aᵀ + (σ_ε ^ 2) • (1 : Matrix n n ℝ) := by
  rfl

/-- Pointwise entry formula for `factorModelCov`. -/
@[simp, grind =]
theorem factorModelCov_apply {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i j : n) :
    factorModelCov A σ_ε i j = (A * Aᵀ) i j + σ_ε ^ 2 * (1 : Matrix n n ℝ) i j := by
  simp [factorModelCov_def]

/-- The factor model covariance matrix is symmetric. -/
theorem factorModelCov_isSymm {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (factorModelCov A σ_ε).IsSymm := by
  rw [Matrix.IsSymm, factorModelCov_def, Matrix.transpose_add, Matrix.transpose_mul,
    Matrix.transpose_transpose, Matrix.transpose_smul, Matrix.transpose_one]

private theorem mul_transpose_self_diag_eq {n r : Type*} [Fintype r]
    (A : Matrix n r ℝ) (i : n) :
    (A * Aᵀ) i i = ∑ k : r, (A i k) ^ 2 := by
  simp [Matrix.mul_apply, sq]

private theorem mul_transpose_self_diag_nonneg {n r : Type*} [Fintype r]
    (A : Matrix n r ℝ) (i : n) :
    0 ≤ (A * Aᵀ) i i := by
  rw [mul_transpose_self_diag_eq]
  exact Finset.sum_nonneg fun k _ ↦ sq_nonneg (A i k)

/-- Diagonal entries of `factorModelCov A σ_ε` equal $(A A^\top)_{ii} + \sigma_\varepsilon^2$. -/
theorem factorModelCov_diag {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i : n) :
    factorModelCov A σ_ε i i = (A * Aᵀ) i i + σ_ε ^ 2 := by
  simp

/-- Every diagonal entry of `factorModelCov A σ_ε` is non-negative. -/
theorem factorModelCov_diag_nonneg {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i : n) :
    0 ≤ factorModelCov A σ_ε i i := by
  rw [factorModelCov_diag]
  exact add_nonneg (mul_transpose_self_diag_nonneg A i) (sq_nonneg σ_ε)

/-- When $\sigma_\varepsilon \ne 0$, every diagonal entry of `factorModelCov A σ_ε` is strictly
positive. -/
theorem factorModelCov_diag_pos {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) (i : n) :
    0 < factorModelCov A σ_ε i i := by
  rw [factorModelCov_diag]
  exact add_pos_of_nonneg_of_pos (mul_transpose_self_diag_nonneg A i) (sq_pos_of_ne_zero hσ)

private theorem posSemidef_mul_transpose_self_aux {n r : Type*} [Fintype r]
    (A : Matrix n r ℝ) : (A * Aᵀ).PosSemidef := by
  refine ⟨?_, fun x ↦ ?_⟩
  · rw [Matrix.isHermitian_iff_isSymm, Matrix.IsSymm, Matrix.transpose_mul,
      Matrix.transpose_transpose]
  · have hsum :
        (x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * (A * Aᵀ) i j * xj) =
          ∑ k : r, (x.sum fun i xi ↦ xi * A i k) ^ 2 := by
      simp only [Finsupp.sum, star_trivial, Matrix.mul_apply, Matrix.transpose_apply]
      calc ∑ i ∈ x.support, ∑ j ∈ x.support,
              x i * (∑ k : r, A i k * A j k) * x j
          = ∑ i ∈ x.support, ∑ j ∈ x.support, ∑ k : r,
              (x i * A i k) * (x j * A j k) := by
            refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            ring
        _ = ∑ i ∈ x.support, ∑ k : r, ∑ j ∈ x.support,
              (x i * A i k) * (x j * A j k) :=
            Finset.sum_congr rfl fun i _ ↦ Finset.sum_comm
        _ = ∑ k : r, ∑ i ∈ x.support, ∑ j ∈ x.support,
              (x i * A i k) * (x j * A j k) := Finset.sum_comm
        _ = ∑ k : r, (∑ i ∈ x.support, x i * A i k) ^ 2 := by
            refine Finset.sum_congr rfl fun k _ ↦ ?_
            rw [sq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
    rw [hsum]
    exact Finset.sum_nonneg fun k _ ↦ sq_nonneg _

/-- The linear factor model covariance matrix $A A^\top + \sigma_\varepsilon^2 I_n$ is positive
semidefinite. -/
theorem posSemidef_factorModelCov {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (factorModelCov A σ_ε).PosSemidef := by
  rw [factorModelCov_def]
  exact (posSemidef_mul_transpose_self_aux A).add (Matrix.PosSemidef.one.smul (sq_nonneg σ_ε))

/-- When $\sigma_\varepsilon \ne 0$, the linear factor model covariance matrix
$A A^\top + \sigma_\varepsilon^2 I_n$ is strictly positive definite. -/
theorem posDef_factorModelCov {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) :
    (factorModelCov A σ_ε).PosDef := by
  rw [factorModelCov_def]
  exact Matrix.PosDef.posSemidef_add (posSemidef_mul_transpose_self_aux A)
    (Matrix.PosDef.one.smul (sq_pos_of_ne_zero hσ))

/-- Population correlation matrix $C$ of the linear factor model
$\bm{X} = A \bm{Z} + \bm{\varepsilon}$, defined as the unit-diagonal normalization of
$\mathrm{Cov}(\bm{X}) = A A^\top + \sigma_\varepsilon^2 I_n$. -/
noncomputable def factorModelCorr {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) : Matrix n n ℝ :=
  unitDiagNormalize (factorModelCov A σ_ε)

/-- Definitional formula for `factorModelCorr`. -/
theorem factorModelCorr_def {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    factorModelCorr A σ_ε = unitDiagNormalize (factorModelCov A σ_ε) := by
  rfl

/-- Pointwise entry formula for `factorModelCorr`. -/
@[simp, grind =]
theorem factorModelCorr_apply {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i j : n) :
    factorModelCorr A σ_ε i j =
      factorModelCov A σ_ε i j /
        (Real.sqrt (factorModelCov A σ_ε i i) * Real.sqrt (factorModelCov A σ_ε j j)) := by
  rfl

/-- The factor model correlation matrix is symmetric. -/
theorem factorModelCorr_isSymm {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (factorModelCorr A σ_ε).IsSymm :=
  unitDiagNormalize_isSymm (factorModelCov_isSymm A σ_ε)

/-- Explicit off-diagonal formula
$C_{ij} = (A A^\top)_{ij} / (\sqrt{(A A^\top)_{ii} + \sigma_\varepsilon^2}
\sqrt{(A A^\top)_{jj} + \sigma_\varepsilon^2})$ for $i \ne j$. -/
theorem factorModelCorr_apply_of_ne {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) {i j : n} (hij : i ≠ j) :
    factorModelCorr A σ_ε i j =
      (A * Aᵀ) i j /
        (Real.sqrt ((A * Aᵀ) i i + σ_ε ^ 2) * Real.sqrt ((A * Aᵀ) j j + σ_ε ^ 2)) := by
  simp [factorModelCorr_apply, factorModelCov_apply, Matrix.one_apply_ne hij]

/-- When $\sigma_\varepsilon \ne 0$, the factor model correlation matrix has unit diagonal. -/
theorem factorModelCorr_diag {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) (i : n) :
    factorModelCorr A σ_ε i i = 1 :=
  unitDiagNormalize_diag (factorModelCov_diag_pos A hσ i)

/-- When $\sigma_\varepsilon \ne 0$, the trace of `factorModelCorr A σ_ε` equals $|n|$. -/
theorem factorModelCorr_trace {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) :
    (factorModelCorr A σ_ε).trace = (Fintype.card n : ℝ) :=
  unitDiagNormalize_trace (factorModelCov_diag_pos A hσ)

private theorem abs_mul_transpose_self_le_sqrt {n r : Type*} [Fintype r]
    (A : Matrix n r ℝ) (i j : n) :
    |(A * Aᵀ) i j| ≤ Real.sqrt ((A * Aᵀ) i i) * Real.sqrt ((A * Aᵀ) j j) := by
  have hcs : ((A * Aᵀ) i j) ^ 2 ≤ (A * Aᵀ) i i * (A * Aᵀ) j j := by
    simp only [Matrix.mul_apply, Matrix.transpose_apply]
    have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun k ↦ A i k) (fun k ↦ A j k)
    simpa [sq] using h
  have h1 := Real.sqrt_le_sqrt hcs
  rw [Real.sqrt_sq_eq_abs, Real.sqrt_mul (mul_transpose_self_diag_nonneg A i)] at h1
  exact h1

/-- Every entry of the factor model correlation matrix satisfies $|C_{ij}| \le 1$. -/
theorem abs_factorModelCorr_le_one {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i j : n) :
    |factorModelCorr A σ_ε i j| ≤ 1 := by
  rw [factorModelCorr_apply, abs_div]
  have h_denom_nn :
      0 ≤ Real.sqrt (factorModelCov A σ_ε i i) * Real.sqrt (factorModelCov A σ_ε j j) :=
    mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  rw [abs_of_nonneg h_denom_nn]
  have h_num_le :
      |factorModelCov A σ_ε i j| ≤
        Real.sqrt (factorModelCov A σ_ε i i) * Real.sqrt (factorModelCov A σ_ε j j) := by
    by_cases hij : i = j
    · subst hij
      rw [abs_of_nonneg (factorModelCov_diag_nonneg A σ_ε i),
        Real.mul_self_sqrt (factorModelCov_diag_nonneg A σ_ε i)]
    · rw [factorModelCov_apply, Matrix.one_apply_ne hij, mul_zero, add_zero]
      calc |(A * Aᵀ) i j|
          ≤ Real.sqrt ((A * Aᵀ) i i) * Real.sqrt ((A * Aᵀ) j j) :=
            abs_mul_transpose_self_le_sqrt A i j
        _ ≤ Real.sqrt (factorModelCov A σ_ε i i) * Real.sqrt (factorModelCov A σ_ε j j) := by
            apply mul_le_mul
            · apply Real.sqrt_le_sqrt
              rw [factorModelCov_diag]
              linarith [sq_nonneg σ_ε]
            · apply Real.sqrt_le_sqrt
              rw [factorModelCov_diag]
              linarith [sq_nonneg σ_ε]
            · exact Real.sqrt_nonneg _
            · exact Real.sqrt_nonneg _
  exact div_le_one_of_le₀ h_num_le h_denom_nn

/-- The factor model correlation matrix is symmetric positive semidefinite. -/
theorem posSemidef_factorModelCorr {n r : Type*} [Finite n] [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (factorModelCorr A σ_ε).PosSemidef := by
  rw [factorModelCorr_def]
  exact posSemidef_unitDiagNormalize (posSemidef_factorModelCov A σ_ε)

/-- When $\sigma_\varepsilon \ne 0$, the factor model correlation matrix is positive definite. -/
theorem posDef_factorModelCorr {n r : Type*} [Finite n] [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) :
    (factorModelCorr A σ_ε).PosDef := by
  rw [factorModelCorr_def]
  exact posDef_unitDiagNormalize (posDef_factorModelCov A hσ)

/-- When the factor loading matrix $A$ is entrywise non-negative, the correlation matrix
`factorModelCorr A σ_ε` is entrywise non-negative. -/
theorem factorModelCorr_nonneg_of_nonneg {n r : Type*} [Fintype r] [DecidableEq n]
    {A : Matrix n r ℝ} (hA : A.IsEntrywiseNonneg) (σ_ε : ℝ) :
    (factorModelCorr A σ_ε).IsEntrywiseNonneg := by
  rw [factorModelCorr_def]
  refine isEntrywiseNonneg_unitDiagNormalize ?_
  rw [factorModelCov_def]
  exact (hA.mul hA.transpose).add (Matrix.isEntrywiseNonneg_one.smul (sq_nonneg σ_ε))

/-! ## 3. Absolute Correlation Matrix and Loss of Positive Semidefiniteness -/

/-- Entrywise absolute population correlation matrix $|C|$ used as a non-negative SymNMF input. -/
noncomputable def absFactorModelCorr {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) : Matrix n n ℝ :=
  (factorModelCorr A σ_ε).entrywiseAbs

/-- Definitional formula for `absFactorModelCorr`. -/
theorem absFactorModelCorr_def {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    absFactorModelCorr A σ_ε = (factorModelCorr A σ_ε).entrywiseAbs := by
  rfl

/-- Pointwise entry formula for `absFactorModelCorr`. -/
@[simp, grind =]
theorem absFactorModelCorr_apply {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i j : n) :
    absFactorModelCorr A σ_ε i j = |factorModelCorr A σ_ε i j| := by
  rw [absFactorModelCorr_def, Matrix.entrywiseAbs_apply, Real.norm_eq_abs]

/-- The entrywise absolute correlation matrix $|C|$ is symmetric. -/
theorem absFactorModelCorr_isSymm {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (absFactorModelCorr A σ_ε).IsSymm := by
  rw [Matrix.IsSymm, absFactorModelCorr_def, ← Matrix.entrywiseAbs_transpose,
    (factorModelCorr_isSymm A σ_ε).eq]

/-- The entrywise absolute correlation matrix $|C|$ is entrywise non-negative. -/
theorem isEntrywiseNonneg_absFactorModelCorr {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) :
    (absFactorModelCorr A σ_ε).IsEntrywiseNonneg := by
  rw [absFactorModelCorr_def]
  exact Matrix.entrywiseAbs_isEntrywiseNonneg _

/-- Every entry of $|C|$ lies in $[0, 1]$. -/
theorem absFactorModelCorr_le_one {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) (σ_ε : ℝ) (i j : n) :
    absFactorModelCorr A σ_ε i j ≤ 1 := by
  rw [absFactorModelCorr_apply]
  exact abs_factorModelCorr_le_one A σ_ε i j

/-- When $\sigma_\varepsilon \ne 0$, $|C|$ has unit diagonal. -/
theorem absFactorModelCorr_diag {n r : Type*} [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) (i : n) :
    absFactorModelCorr A σ_ε i i = 1 := by
  rw [absFactorModelCorr_apply, factorModelCorr_diag A hσ i, abs_one]

/-- When $\sigma_\varepsilon \ne 0$, the trace of $|C|$ equals $|n|$. -/
theorem absFactorModelCorr_trace {n r : Type*} [Fintype n] [Fintype r] [DecidableEq n]
    (A : Matrix n r ℝ) {σ_ε : ℝ} (hσ : σ_ε ≠ 0) :
    (absFactorModelCorr A σ_ε).trace = (Fintype.card n : ℝ) := by
  simp only [Matrix.trace, Matrix.diag_apply, absFactorModelCorr_diag A hσ, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul, mul_one]

/-- When $A$ is entrywise non-negative, $|C| = C$. -/
theorem absFactorModelCorr_eq_of_nonneg {n r : Type*} [Fintype r] [DecidableEq n]
    {A : Matrix n r ℝ} (hA : A.IsEntrywiseNonneg) (σ_ε : ℝ) :
    absFactorModelCorr A σ_ε = factorModelCorr A σ_ε := by
  rw [absFactorModelCorr_def]
  exact Matrix.entrywiseAbs_eq_self_of_isEntrywiseNonneg (factorModelCorr_nonneg_of_nonneg hA σ_ε)

/-- Entrywise absolute correlation need not remain positive semidefinite: for the explicit
$4 \times 2$ loading matrix with rows $(5, 0), (4, 3), (0, 5), (-4, 3)$ and noise
$\sigma_\varepsilon = 1$, the correlation matrix $C$ is positive definite (with unit diagonal and
entries in $[-1, 1]$), yet $|C|$ has negative quadratic form value $-11/13 < 0$ at
$x = (1, -1, 1, -1)^\top$ and hence is not positive semidefinite. -/
theorem exists_not_posSemidef_absFactorModelCorr :
    ∃ (A : Matrix (Fin 4) (Fin 2) ℝ) (σ_ε : ℝ),
      σ_ε ≠ 0 ∧
      (factorModelCorr A σ_ε).PosDef ∧
      (factorModelCorr A σ_ε).PosSemidef ∧
      (∀ i, factorModelCorr A σ_ε i i = 1) ∧
      (∀ i j, |factorModelCorr A σ_ε i j| ≤ 1) ∧
      ¬ (absFactorModelCorr A σ_ε).PosSemidef := by
  let A : Matrix (Fin 4) (Fin 2) ℝ := !![5, 0; 4, 3; 0, 5; -4, 3]
  have hσ : (1 : ℝ) ≠ 0 := one_ne_zero
  have hpd : (factorModelCorr A 1).PosDef := posDef_factorModelCorr A hσ
  refine ⟨A, 1, hσ, hpd, hpd.posSemidef, factorModelCorr_diag A hσ,
    abs_factorModelCorr_le_one A 1, ?_⟩
  intro hpsd
  let x : Fin 4 → ℝ := ![1, -1, 1, -1]
  have hx_nn : 0 ≤ star x ⬝ᵥ ((absFactorModelCorr A 1) *ᵥ x) := hpsd.dotProduct_mulVec_nonneg x
  have hcov_diag : ∀ i : Fin 4, factorModelCov A 1 i i = 26 := by
    intro i
    fin_cases i <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
  have hsqrt26 : ∀ i j : Fin 4,
      Real.sqrt (factorModelCov A 1 i i) * Real.sqrt (factorModelCov A 1 j j) = 26 := by
    intro i j
    rw [hcov_diag i, hcov_diag j, Real.mul_self_sqrt (by norm_num)]
  have hentry : ∀ i j : Fin 4,
      absFactorModelCorr A 1 i j = |factorModelCov A 1 i j| / 26 := by
    intro i j
    rw [absFactorModelCorr_apply, factorModelCorr_apply, abs_div, hsqrt26 i j,
      abs_of_pos (by norm_num : (0 : ℝ) < 26)]
  have hquad : star x ⬝ᵥ ((absFactorModelCorr A 1) *ᵥ x) = -11 / 13 := by
    simp only [star_trivial, dotProduct, mulVec, Fin.sum_univ_four, hentry, A, x,
      factorModelCov_apply, Matrix.mul_apply, Fin.sum_univ_two]
    norm_num
  linarith

/-! ## 4. Ledoit–Wolf Linear Shrinkage -/

/-- Ledoit–Wolf linear shrinkage estimator
$S_{\mathrm{shrunk}} = (1 - \lambda_{\mathrm{LW}}) S +
\lambda_{\mathrm{LW}} (\mathrm{tr}(S)/n) I_n$. -/
noncomputable def ledoitWolfShrinkage {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (lam : ℝ) : Matrix n n ℝ :=
  (1 - lam) • S + (lam * (S.trace / (Fintype.card n : ℝ))) • (1 : Matrix n n ℝ)

/-- Definitional formula for `ledoitWolfShrinkage`. -/
theorem ledoitWolfShrinkage_def {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (lam : ℝ) :
    ledoitWolfShrinkage S lam =
      (1 - lam) • S + (lam * (S.trace / (Fintype.card n : ℝ))) • (1 : Matrix n n ℝ) := by
  rfl

/-- Pointwise entry formula for `ledoitWolfShrinkage`. -/
@[simp, grind =]
theorem ledoitWolfShrinkage_apply {n : Type*} [Fintype n] [DecidableEq n]
    (S : Matrix n n ℝ) (lam : ℝ) (i j : n) :
    ledoitWolfShrinkage S lam i j =
      (1 - lam) * S i j +
        (lam * (S.trace / (Fintype.card n : ℝ))) * (1 : Matrix n n ℝ) i j := by
  simp [ledoitWolfShrinkage_def]

/-- Ledoit–Wolf shrinkage preserves matrix symmetry. -/
theorem ledoitWolfShrinkage_isSymm {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsSymm) (lam : ℝ) :
    (ledoitWolfShrinkage S lam).IsSymm := by
  rw [Matrix.IsSymm, ledoitWolfShrinkage_def, Matrix.transpose_add, Matrix.transpose_smul,
    hS.eq, Matrix.transpose_smul, Matrix.transpose_one]

/-- On a nonempty index type, Ledoit–Wolf shrinkage preserves the trace. -/
theorem ledoitWolfShrinkage_trace {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    (S : Matrix n n ℝ) (lam : ℝ) :
    (ledoitWolfShrinkage S lam).trace = S.trace := by
  rw [ledoitWolfShrinkage_def, Matrix.trace_add, Matrix.trace_smul, Matrix.trace_smul,
    Matrix.trace_one, smul_eq_mul, smul_eq_mul]
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  rw [mul_assoc, div_mul_cancel₀ _ hcard]
  ring

/-- On a nonempty index type, Ledoit–Wolf shrinkage preserves unit diagonal entries. -/
theorem ledoitWolfShrinkage_diag_eq_one {n : Type*} [Fintype n] [Nonempty n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : ∀ i, S i i = 1) (lam : ℝ) (i : n) :
    ledoitWolfShrinkage S lam i i = 1 := by
  have htr : S.trace = (Fintype.card n : ℝ) := by
    simp [Matrix.trace, Matrix.diag, hS]
  have hcard : (Fintype.card n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [ledoitWolfShrinkage_apply, hS i, htr, div_self hcard, Matrix.one_apply_eq]
  ring

/-- For $\lambda_{\mathrm{LW}} \in [0, 1]$, Ledoit–Wolf shrinkage preserves entrywise
non-negativity. -/
theorem isEntrywiseNonneg_ledoitWolfShrinkage {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.IsEntrywiseNonneg) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (ledoitWolfShrinkage S lam).IsEntrywiseNonneg := by
  have htr_nn : 0 ≤ S.trace := Finset.sum_nonneg fun i _ ↦ hS.apply i i
  have hmu_nn : 0 ≤ lam * (S.trace / (Fintype.card n : ℝ)) :=
    mul_nonneg h0 (div_nonneg htr_nn (Nat.cast_nonneg _))
  rw [ledoitWolfShrinkage_def]
  exact (hS.smul (sub_nonneg.mpr h1)).add (Matrix.isEntrywiseNonneg_one.smul hmu_nn)

/-- For a positive semidefinite matrix $S$ and $\lambda_{\mathrm{LW}} \in [0, 1]$, the shrunk
matrix is positive semidefinite. -/
theorem posSemidef_ledoitWolfShrinkage {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) {lam : ℝ} (h0 : 0 ≤ lam) (h1 : lam ≤ 1) :
    (ledoitWolfShrinkage S lam).PosSemidef := by
  have hmu_nn : 0 ≤ lam * (S.trace / (Fintype.card n : ℝ)) :=
    mul_nonneg h0 (div_nonneg hS.trace_nonneg (Nat.cast_nonneg _))
  rw [ledoitWolfShrinkage_def]
  exact (hS.smul (sub_nonneg.mpr h1)).add (Matrix.PosSemidef.one.smul hmu_nn)

/-- For a positive semidefinite matrix $S$ with $\mathrm{tr}(S) > 0$ and shrinkage intensity
$\lambda_{\mathrm{LW}} \in (0, 1]$, the Ledoit–Wolf shrunk matrix is strictly positive definite. -/
theorem posDef_ledoitWolfShrinkage {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (ledoitWolfShrinkage S lam).PosDef := by
  have hcard_pos : (0 : ℝ) < (Fintype.card n : ℝ) := by
    have hcard_ne : Fintype.card n ≠ 0 := by
      intro hcard0
      have : IsEmpty n := Fintype.card_eq_zero_iff.mp hcard0
      simp [Matrix.trace] at htr
    exact Nat.cast_pos.mpr (Nat.pos_of_ne_zero hcard_ne)
  have hmu_pos : 0 < lam * (S.trace / (Fintype.card n : ℝ)) :=
    mul_pos h0 (div_pos htr hcard_pos)
  rw [ledoitWolfShrinkage_def]
  exact Matrix.PosDef.posSemidef_add (hS.smul (sub_nonneg.mpr h1))
    (Matrix.PosDef.one.smul hmu_pos)

/-- Under the hypotheses of `posDef_ledoitWolfShrinkage`, the shrunk matrix has full rank $|n|$. -/
theorem rank_ledoitWolfShrinkage {n : Type*} [Fintype n] [DecidableEq n]
    {S : Matrix n n ℝ} (hS : S.PosSemidef) (htr : 0 < S.trace) {lam : ℝ}
    (h0 : 0 < lam) (h1 : lam ≤ 1) :
    (ledoitWolfShrinkage S lam).rank = Fintype.card n :=
  Matrix.rank_of_isUnit _ (posDef_ledoitWolfShrinkage hS htr h0 h1).isUnit

end Papers.arxiv_2607_24518
