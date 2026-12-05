module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alfo Borzi, Guofeng Zhang, "Symplectic H2
   Model Reduction for High-Dimensional Linear Quantum Systems", arXiv:2605.07152 (v1),
   https://arxiv.org/abs/2605.07152v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.SymplecticEigenvalues
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.LinearAlgebra.Matrix.Kronecker

import PaperLib.Analysis.Matrix.SkewHermitianSpectral
import TauCeti.LinearAlgebra.SymplecticGroup

/-!
# Canonical Symplectic Structure, Petrov–Galerkin Bases, and Symplectic Normalization

Formalization of the symplectic linear-algebraic foundations from Sections 2.1, 3.1, and 4
(Details 1–2) of Alfio Borzì and Guofeng Zhang, *Symplectic $\mathcal{H}_2$ Model Reduction for
High-Dimensional Linear Quantum Systems* (`arXiv:2605.07152v1`), under standard Lean axioms:

1. **Canonical symplectic matrices and coordinate equivalences**: the $2 \times 2$ symplectic matrix
   `jTwo`, the $2k \times 2k$ Kronecker symplectic matrix `sympJ k = I_k ⊗ J_2`, skew-symmetry,
   involution square `sympJ k * sympJ k = -1`, inverse, determinant, orthogonality, and explicit
   index equivalences `sympSumProdEquiv` (to `Matrix.symplecticJ k` on `Fin k ⊕ Fin k`) and
   `sympIndexEquiv` / `sympJFin` (on `Fin (2 * k)`).
2. **Symplectic trial and test bases**: `IsSymplecticBasis V` ($V^\top J_n V = J_r$),
   Petrov–Galerkin test basis `sympTestBasis V` ($U = J_r^{-1} V^\top J_n$), left-inverse property
   $U V = I_{2r}$, corrected transpose-conjugation identities
   $V J_r = J_n U^\top = -J_n^\top U^\top$ and $J_r V^\top = U J_n$, preservation of the dual
   symplectic identity $U J_n U^\top = J_r$, injectivity of `V.mulVec`, and surjectivity of
   `(sympTestBasis V).mulVec`.
3. **Skew-symmetric Schur block-diagonalization**: orthogonal congruence reducing any real
   skew-symmetric matrix $S$ ($S^\top = -S$) on `Fin r × Fin 2` to block-diagonal form
   $\mathrm{diag}(\alpha) \otimes J_2$ with nonnegative block parameters $\alpha_j \ge 0$
   (`exists_orthogonal_blockDiagonal_jTwo`).
4. **Symplectic normalization**: nonsingularity equivalence for $\mathrm{diag}(\alpha) \otimes J_2$,
   block-diagonal real-power scaling `sympNormScaling` ($\mathrm{diag}(\alpha^{-1/2}) \otimes I_2$)
   and `sympNormalize` ($T = Q D$), existence of a normalizing transformation $T^\top S T = J_r$
   for invertible skew-symmetric $S$, and construction of a symplectic basis $V = W T$ whenever
   $W^\top J_n W$ is invertible.
5. **Symplectic Gram–Schmidt step and conjugate pairing**: the $J_n$-orthogonal residual
   `sympGramSchmidtResidual`, its $J_n$-orthogonality and kernel characterization, the symplectic
   conjugate vector `sympConjugateVec` ($J_n^\top v$), and the $2n \times 2$ symplectic pair
   `sympConjugatePair` ($[v, J_n^\top v]$) for unit vectors $v$.

## Main declarations

- **Canonical symplectic matrices**: `Papers.arxiv_2605_07152.jTwo`,
  `Papers.arxiv_2605_07152.jTwo_def`, `Papers.arxiv_2605_07152.jTwo_apply`,
  `Papers.arxiv_2605_07152.jTwo_transpose`, `Papers.arxiv_2605_07152.jTwo_mul_jTwo`,
  `Papers.arxiv_2605_07152.jTwo_inv`, `Papers.arxiv_2605_07152.det_jTwo`,
  `Papers.arxiv_2605_07152.isUnit_jTwo`, `Papers.arxiv_2605_07152.sympJ`,
  `Papers.arxiv_2605_07152.sympJ_def`, `Papers.arxiv_2605_07152.sympJ_apply`,
  `Papers.arxiv_2605_07152.sympJ_transpose`, `Papers.arxiv_2605_07152.sympJ_mul_sympJ`,
  `Papers.arxiv_2605_07152.sympJ_inv`, `Papers.arxiv_2605_07152.isUnit_sympJ`,
  `Papers.arxiv_2605_07152.det_sympJ`, `Papers.arxiv_2605_07152.sympJ_mem_orthogonalGroup`,
  `Papers.arxiv_2605_07152.sympSumProdEquiv`,
  `Papers.arxiv_2605_07152.sympJ_reindex_eq_symplecticJ`,
  `Papers.arxiv_2605_07152.sympIndexEquiv`, `Papers.arxiv_2605_07152.sympJFin`,
  `Papers.arxiv_2605_07152.sympJFin_def`, `Papers.arxiv_2605_07152.sympJFin_transpose`,
  `Papers.arxiv_2605_07152.sympJFin_mul_sympJFin`, `Papers.arxiv_2605_07152.sympJFin_inv`,
  `Papers.arxiv_2605_07152.isUnit_sympJFin`, `Papers.arxiv_2605_07152.det_sympJFin`.
- **Symplectic bases and test bases**: `Papers.arxiv_2605_07152.IsSymplecticBasis`,
  `Papers.arxiv_2605_07152.isSymplecticBasis_def`,
  `Papers.arxiv_2605_07152.isSymplecticBasis_iff`,
  `Papers.arxiv_2605_07152.isSymplecticBasis_sympJ`,
  `Papers.arxiv_2605_07152.sympTestBasis`, `Papers.arxiv_2605_07152.sympTestBasis_def`,
  `Papers.arxiv_2605_07152.sympTestBasis_eq_neg_mul_transpose_mul`,
  `Papers.arxiv_2605_07152.IsSymplecticBasis.sympTestBasis_mul_self`,
  `Papers.arxiv_2605_07152.self_mul_sympJ_eq`,
  `Papers.arxiv_2605_07152.self_mul_sympJ_eq_neg_transpose`,
  `Papers.arxiv_2605_07152.sympJ_mul_transpose_eq`,
  `Papers.arxiv_2605_07152.IsSymplecticBasis.sympTestBasis_mul_sympJ_mul_transpose`,
  `Papers.arxiv_2605_07152.IsSymplecticBasis.mulVec_injective`,
  `Papers.arxiv_2605_07152.IsSymplecticBasis.sympTestBasis_mulVec_surjective`.
- **Skew-symmetric Schur reduction and symplectic normalization**:
  `Papers.arxiv_2605_07152.exists_orthogonal_blockDiagonal_jTwo`,
  `Papers.arxiv_2605_07152.sympNormScaling`, `Papers.arxiv_2605_07152.sympNormScaling_def`,
  `Papers.arxiv_2605_07152.sympNormScaling_transpose`,
  `Papers.arxiv_2605_07152.sympNormalize`, `Papers.arxiv_2605_07152.sympNormalize_def`,
  `Papers.arxiv_2605_07152.isUnit_diagonal_kronecker_jTwo_iff`,
  `Papers.arxiv_2605_07152.transpose_sympNormalize_mul_sympNormalize`,
  `Papers.arxiv_2605_07152.isUnit_of_transpose_mul_mul_eq_sympJ`,
  `Papers.arxiv_2605_07152.exists_sympNormalize_of_isUnit_skew`,
  `Papers.arxiv_2605_07152.isSymplecticBasis_mul_of_transpose_mul_mul_eq_sympJ`,
  `Papers.arxiv_2605_07152.exists_isSymplecticBasis_mul_of_isUnit`.
- **Symplectic Gram–Schmidt step and conjugate pairing**:
  `Papers.arxiv_2605_07152.sympGramSchmidtResidual`,
  `Papers.arxiv_2605_07152.sympGramSchmidtResidual_def`,
  `Papers.arxiv_2605_07152.sympGramSchmidtResidual_orth`,
  `Papers.arxiv_2605_07152.sympGramSchmidtResidual_eq_zero_iff`,
  `Papers.arxiv_2605_07152.sympConjugateVec`, `Papers.arxiv_2605_07152.sympConjugateVec_def`,
  `Papers.arxiv_2605_07152.sympConjugateVec_eq_neg_mulVec`,
  `Papers.arxiv_2605_07152.sympJ_mulVec_sympConjugateVec`,
  `Papers.arxiv_2605_07152.dotProduct_sympConjugateVec_self`,
  `Papers.arxiv_2605_07152.sympConjugatePair`,
  `Papers.arxiv_2605_07152.sympConjugatePair_def`,
  `Papers.arxiv_2605_07152.isSymplecticBasis_sympConjugatePair`.

## Source correspondence

- `QIRKAv11.tex` (`arXiv:2605.07152v1`):
  - Section 1 (lines 139–145) & Section 2.1 (lines 302–310): `jTwo`, `sympJ`, `sympJ_transpose`,
    `sympJ_mul_sympJ`, `sympJ_inv`, `isUnit_sympJ`, `det_sympJ`, `sympJ_mem_orthogonalGroup`,
    `sympSumProdEquiv`, `sympJ_reindex_eq_symplecticJ`, `sympIndexEquiv`, `sympJFin`.
  - Section 3.1, Eqs. (12)–(15) (`\label{eq:symp_trial}`, lines 485–520):
    `IsSymplecticBasis`, `sympTestBasis`, `IsSymplecticBasis.sympTestBasis_mul_self`,
    `self_mul_sympJ_eq`, `self_mul_sympJ_eq_neg_transpose`, `sympJ_mul_transpose_eq`,
    `IsSymplecticBasis.sympTestBasis_mul_sympJ_mul_transpose`,
    `IsSymplecticBasis.mulVec_injective`, `IsSymplecticBasis.sympTestBasis_mulVec_surjective`.
  - Section 3.1, Eqs. (20)–(21) (`\label{eq:S_def}`, lines 617–630) &
    Section 4 Detail (2), Eqs. (23)–(25) (`\label{eq:pairing_matrix}`, lines 930–970):
    `exists_orthogonal_blockDiagonal_jTwo`, `sympNormScaling`, `sympNormalize`,
    `isUnit_diagonal_kronecker_jTwo_iff`, `transpose_sympNormalize_mul_sympNormalize`,
    `exists_sympNormalize_of_isUnit_skew`, `isSymplecticBasis_mul_of_transpose_mul_mul_eq_sympJ`,
    `exists_isSymplecticBasis_mul_of_isUnit`.
  - Section 4 Detail (1) (lines 890–927): `sympGramSchmidtResidual`,
    `sympGramSchmidtResidual_orth`, `sympGramSchmidtResidual_eq_zero_iff`, `sympConjugateVec`,
    `sympConjugatePair`, `isSymplecticBasis_sympConjugatePair`.

## Formalization Notes

- Section 3.1, Eq. (15) (`\label{eq:useful_identity}`, line 518): the source states
  $V J_r = J_n^\top U^\top$ for $U = J_r^{-1} V^\top J_n$. Because $J_n^\top = -J_n$, the exact
  identity is $V J_r = J_n U^\top = -J_n^\top U^\top$ (proved in `self_mul_sympJ_eq` and
  `self_mul_sympJ_eq_neg_transpose`; note also that `self_mul_sympJ_eq`,
  `self_mul_sympJ_eq_neg_transpose`, and `sympJ_mul_transpose_eq` hold for arbitrary rectangular
  matrices $V$ without assuming $V^\top J_n V = J_r$).
-/

@[expose] public section

noncomputable section

open scoped Kronecker Matrix

namespace Papers.arxiv_2605_07152

/-! ### 1. Canonical Symplectic Matrices and Coordinate Equivalences -/

section CanonicalSymplectic

/-- The canonical $2 \times 2$ real symplectic matrix
$\begin{bmatrix} 0 & 1 \\ -1 & 0 \end{bmatrix}$. -/
def jTwo : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0

/-- Definitional expansion of `jTwo`. -/
theorem jTwo_def :
    jTwo = Matrix.of fun i j ↦ if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 :=
  rfl

/-- Entrywise evaluation of `jTwo`. -/
theorem jTwo_apply (i j : Fin 2) :
    jTwo i j = if i = 0 ∧ j = 1 then 1 else if i = 1 ∧ j = 0 then -1 else 0 :=
  rfl

/-- Skew-symmetry of `jTwo`: `jTwoᵀ = -jTwo`. -/
@[simp, grind =]
theorem jTwo_transpose : jTwoᵀ = -jTwo := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [jTwo_apply]

/-- Square of `jTwo`: `jTwo * jTwo = -1`. -/
@[simp, grind =]
theorem jTwo_mul_jTwo : jTwo * jTwo = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, jTwo_apply]

/-- Nonsingular inverse of `jTwo`: `jTwo⁻¹ = -jTwo`. -/
@[simp, grind =]
theorem jTwo_inv : jTwo⁻¹ = -jTwo :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, jTwo_mul_jTwo, neg_neg])

/-- Determinant of `jTwo`: `jTwo.det = 1`. -/
@[simp, grind =]
theorem det_jTwo : jTwo.det = 1 := by
  rw [Matrix.det_fin_two]
  simp [jTwo_apply]

/-- `jTwo` is an invertible matrix unit. -/
theorem isUnit_jTwo : IsUnit jTwo :=
  ⟨⟨jTwo, -jTwo,
    by rw [Matrix.mul_neg, jTwo_mul_jTwo, neg_neg],
    by rw [Matrix.neg_mul, jTwo_mul_jTwo, neg_neg]⟩, rfl⟩

/-- The canonical $2k \times 2k$ real symplectic matrix $J_k := I_k \otimes J_2$ indexed by
`Fin k × Fin 2`. -/
def sympJ (k : ℕ) : Matrix (Fin k × Fin 2) (Fin k × Fin 2) ℝ :=
  (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ jTwo

/-- Definitional Kronecker-product form of `sympJ`. -/
theorem sympJ_def (k : ℕ) :
    sympJ k = (1 : Matrix (Fin k) (Fin k) ℝ) ⊗ₖ jTwo :=
  rfl

/-- Entrywise evaluation of `sympJ k`. -/
@[simp, grind =]
theorem sympJ_apply (k : ℕ) (p q : Fin k × Fin 2) :
    sympJ k p q = if p.1 = q.1 then jTwo p.2 q.2 else 0 := by
  simp [sympJ_def, Matrix.one_apply]

/-- Skew-symmetry of `sympJ k`: `(sympJ k)ᵀ = -sympJ k`. -/
@[simp, grind =]
theorem sympJ_transpose (k : ℕ) : (sympJ k)ᵀ = -sympJ k := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.transpose_apply, sympJ_apply, Matrix.neg_apply]
  split_ifs with h₁ h₂ h₂
  · have ht := congrFun (congrFun jTwo_transpose a) b
    simpa [jTwo_apply] using ht
  · exact absurd h₁.symm h₂
  · exact absurd h₂.symm h₁
  · simp

/-- Square of `sympJ k`: `sympJ k * sympJ k = -1`. -/
@[simp, grind =]
theorem sympJ_mul_sympJ (k : ℕ) : sympJ k * sympJ k = -1 := by
  rw [sympJ_def, ← Matrix.mul_kronecker_mul, Matrix.mul_one, jTwo_mul_jTwo,
    ← neg_one_smul ℝ (1 : Matrix (Fin 2) (Fin 2) ℝ), Matrix.kronecker_smul,
    Matrix.one_kronecker_one, neg_one_smul]

/-- Nonsingular inverse of `sympJ k`: `(sympJ k)⁻¹ = -sympJ k`. -/
@[simp, grind =]
theorem sympJ_inv (k : ℕ) : (sympJ k)⁻¹ = -sympJ k :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, sympJ_mul_sympJ, neg_neg])

/-- `sympJ k` is an invertible matrix unit. -/
theorem isUnit_sympJ (k : ℕ) : IsUnit (sympJ k) :=
  ⟨⟨sympJ k, -sympJ k,
    by rw [Matrix.mul_neg, sympJ_mul_sympJ, neg_neg],
    by rw [Matrix.neg_mul, sympJ_mul_sympJ, neg_neg]⟩, rfl⟩

/-- Determinant of `sympJ k`: `(sympJ k).det = 1`. -/
@[simp, grind =]
theorem det_sympJ (k : ℕ) : (sympJ k).det = 1 := by
  rw [sympJ_def, Matrix.det_kronecker, Matrix.det_one, one_pow, one_mul, det_jTwo, one_pow]

/-- `sympJ k` belongs to the real orthogonal group on `Fin k × Fin 2`. -/
theorem sympJ_mem_orthogonalGroup (k : ℕ) :
    sympJ k ∈ Matrix.orthogonalGroup (Fin k × Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff, sympJ_transpose, Matrix.mul_neg, sympJ_mul_sympJ, neg_neg]

/-- Equivalence between interleaved mode-quadrature indices `Fin k × Fin 2` and block indices
`Fin k ⊕ Fin k`, sending `(i, 0) ↦ Sum.inl i` and `(i, 1) ↦ Sum.inr i`. -/
def sympSumProdEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin k ⊕ Fin k where
  toFun p := if p.2 = 0 then Sum.inl p.1 else Sum.inr p.1
  invFun := Sum.elim (fun i ↦ (i, 0)) (fun i ↦ (i, 1))
  left_inv := by
    rintro ⟨i, a⟩
    fin_cases a <;> simp
  right_inv := by
    rintro (i | i) <;> simp

@[simp]
theorem sympSumProdEquiv_apply_zero (k : ℕ) (i : Fin k) :
    sympSumProdEquiv k (i, 0) = Sum.inl i :=
  rfl

@[simp]
theorem sympSumProdEquiv_apply_one (k : ℕ) (i : Fin k) :
    sympSumProdEquiv k (i, 1) = Sum.inr i :=
  rfl

@[simp]
theorem sympSumProdEquiv_symm_inl (k : ℕ) (i : Fin k) :
    (sympSumProdEquiv k).symm (Sum.inl i) = (i, 0) :=
  rfl

@[simp]
theorem sympSumProdEquiv_symm_inr (k : ℕ) (i : Fin k) :
    (sympSumProdEquiv k).symm (Sum.inr i) = (i, 1) :=
  rfl

/-- Reindexing `sympJ k` along `sympSumProdEquiv k` recovers the block symplectic matrix
`Matrix.symplecticJ k`. -/
theorem sympJ_reindex_eq_symplecticJ (k : ℕ) :
    (sympJ k).reindex (sympSumProdEquiv k) (sympSumProdEquiv k) = Matrix.symplecticJ k := by
  ext (i | i) (j | j) <;>
    simp [Matrix.symplecticJ_def, Matrix.fromBlocks, jTwo_apply, Matrix.one_apply, apply_ite]

/-- Equivalence between `Fin k × Fin 2` and `Fin (2 * k)` sending `(i, a)` to `2 * i + a`. -/
def sympIndexEquiv (k : ℕ) : Fin k × Fin 2 ≃ Fin (2 * k) :=
  finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2))

/-- Definitional expansion of `sympIndexEquiv`. -/
theorem sympIndexEquiv_def (k : ℕ) :
    sympIndexEquiv k = finProdFinEquiv.trans (finCongr (Nat.mul_comm k 2)) :=
  rfl

@[simp]
theorem sympIndexEquiv_val (k : ℕ) (p : Fin k × Fin 2) :
    (sympIndexEquiv k p).1 = 2 * p.1.1 + p.2.1 := by
  simp only [sympIndexEquiv, Equiv.trans_apply, finProdFinEquiv, Equiv.coe_fn_mk, finCongr_apply,
    Fin.val_cast]
  omega

/-- The canonical $2k \times 2k$ symplectic matrix indexed by `Fin (2 * k)`. -/
def sympJFin (k : ℕ) : Matrix (Fin (2 * k)) (Fin (2 * k)) ℝ :=
  (sympJ k).reindex (sympIndexEquiv k) (sympIndexEquiv k)

/-- Definitional expansion of `sympJFin`. -/
theorem sympJFin_def (k : ℕ) :
    sympJFin k = (sympJ k).reindex (sympIndexEquiv k) (sympIndexEquiv k) :=
  rfl

/-- Skew-symmetry of `sympJFin k`. -/
@[simp, grind =]
theorem sympJFin_transpose (k : ℕ) : (sympJFin k)ᵀ = -sympJFin k := by
  ext i j
  have h := congrFun (congrFun (sympJ_transpose k) ((sympIndexEquiv k).symm i))
    ((sympIndexEquiv k).symm j)
  simpa [sympJFin_def, Matrix.reindex_apply] using h

/-- Square of `sympJFin k`: `sympJFin k * sympJFin k = -1`. -/
@[simp, grind =]
theorem sympJFin_mul_sympJFin (k : ℕ) : sympJFin k * sympJFin k = -1 := by
  simp only [sympJFin_def, Matrix.reindex_apply, Matrix.submatrix_mul_equiv,
    sympJ_mul_sympJ, Matrix.submatrix_neg]
  ext i j
  simp

/-- Nonsingular inverse of `sympJFin k`. -/
@[simp, grind =]
theorem sympJFin_inv (k : ℕ) : (sympJFin k)⁻¹ = -sympJFin k :=
  Matrix.inv_eq_right_inv (by rw [Matrix.mul_neg, sympJFin_mul_sympJFin, neg_neg])

/-- `sympJFin k` is an invertible matrix unit. -/
theorem isUnit_sympJFin (k : ℕ) : IsUnit (sympJFin k) :=
  ⟨⟨sympJFin k, -sympJFin k,
    by rw [Matrix.mul_neg, sympJFin_mul_sympJFin, neg_neg],
    by rw [Matrix.neg_mul, sympJFin_mul_sympJFin, neg_neg]⟩, rfl⟩

/-- Determinant of `sympJFin k`: `(sympJFin k).det = 1`. -/
@[simp, grind =]
theorem det_sympJFin (k : ℕ) : (sympJFin k).det = 1 := by
  rw [sympJFin_def, Matrix.det_reindex_self, det_sympJ]

end CanonicalSymplectic

/-! ### 2. Symplectic Trial Bases and Petrov–Galerkin Test Bases -/

section SymplecticBases

/-- A rectangular matrix $V \in \mathbb{R}^{2n \times 2r}$ is a symplectic trial basis when
$V^\top J_n V = J_r$. -/
def IsSymplecticBasis {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) : Prop :=
  Vᵀ * sympJ n * V = sympJ r

/-- Definitional expansion of `IsSymplecticBasis`. -/
theorem isSymplecticBasis_def {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    IsSymplecticBasis V = (Vᵀ * sympJ n * V = sympJ r) :=
  rfl

/-- Characterization of `IsSymplecticBasis V` as $V^\top J_n V = J_r$. -/
@[simp, grind =]
theorem isSymplecticBasis_iff {n r : ℕ} {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} :
    IsSymplecticBasis V ↔ Vᵀ * sympJ n * V = sympJ r :=
  Iff.rfl

/-- `sympJ n` is a symplectic basis of full dimension. -/
theorem isSymplecticBasis_sympJ (n : ℕ) : IsSymplecticBasis (sympJ n) := by
  rw [isSymplecticBasis_iff, sympJ_transpose, Matrix.neg_mul, sympJ_mul_sympJ, neg_neg,
    Matrix.one_mul]

/-- The symplectic Petrov–Galerkin test basis $U := J_r^{-1} V^\top J_n$ associated with a trial
matrix $V \in \mathbb{R}^{2n \times 2r}$. -/
def sympTestBasis {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    Matrix (Fin r × Fin 2) (Fin n × Fin 2) ℝ :=
  (sympJ r)⁻¹ * Vᵀ * sympJ n

/-- Definitional expansion of `sympTestBasis`. -/
theorem sympTestBasis_def {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    sympTestBasis V = (sympJ r)⁻¹ * Vᵀ * sympJ n :=
  rfl

/-- Expanded form `sympTestBasis V = -sympJ r * Vᵀ * sympJ n`. -/
theorem sympTestBasis_eq_neg_mul_transpose_mul {n r : ℕ}
    (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    sympTestBasis V = -sympJ r * Vᵀ * sympJ n := by
  rw [sympTestBasis_def, sympJ_inv, Matrix.neg_mul]

/-- Left-inverse property $U V = I_{2r}$ for a symplectic trial basis $V$. -/
theorem IsSymplecticBasis.sympTestBasis_mul_self {n r : ℕ}
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    sympTestBasis V * V = 1 := by
  calc sympTestBasis V * V
      = (sympJ r)⁻¹ * (Vᵀ * sympJ n * V) := by
          simp only [sympTestBasis_def, Matrix.mul_assoc]
    _ = (sympJ r)⁻¹ * sympJ r := by rw [hV]
    _ = 1 := by rw [sympJ_inv, Matrix.neg_mul, sympJ_mul_sympJ, neg_neg]

/-- Exact transpose-conjugation identity $V J_r = J_n U^\top$ for $U = J_r^{-1} V^\top J_n$. -/
theorem self_mul_sympJ_eq {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    V * sympJ r = sympJ n * (sympTestBasis V)ᵀ := by
  have hUT : (sympTestBasis V)ᵀ = -sympJ n * V * sympJ r := by
    rw [sympTestBasis_eq_neg_mul_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_neg, sympJ_transpose, sympJ_transpose, Matrix.transpose_transpose,
      neg_neg, ← Matrix.mul_assoc]
  rw [hUT, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.mul_neg, sympJ_mul_sympJ, neg_neg,
    Matrix.one_mul]

/-- Signed transpose variant $V J_r = -J_n^\top U^\top$. -/
theorem self_mul_sympJ_eq_neg_transpose {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    V * sympJ r = -(sympJ n)ᵀ * (sympTestBasis V)ᵀ := by
  rw [sympJ_transpose, neg_neg, self_mul_sympJ_eq]

/-- Intertwining identity $J_r V^\top = U J_n$ for $U = J_r^{-1} V^\top J_n$. -/
theorem sympJ_mul_transpose_eq {n r : ℕ} (V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ) :
    sympJ r * Vᵀ = sympTestBasis V * sympJ n := by
  rw [sympTestBasis_eq_neg_mul_transpose_mul, Matrix.mul_assoc, Matrix.mul_assoc,
    sympJ_mul_sympJ, Matrix.mul_neg, Matrix.mul_one, Matrix.neg_mul, Matrix.mul_neg, neg_neg]

/-- Dual symplectic identity $U J_n U^\top = J_r$ for the test basis of a symplectic basis. -/
theorem IsSymplecticBasis.sympTestBasis_mul_sympJ_mul_transpose {n r : ℕ}
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    sympTestBasis V * sympJ n * (sympTestBasis V)ᵀ = sympJ r := by
  have hUT : (sympTestBasis V)ᵀ = -sympJ n * V * sympJ r := by
    rw [sympTestBasis_eq_neg_mul_transpose_mul, Matrix.transpose_mul, Matrix.transpose_mul,
      Matrix.transpose_neg, sympJ_transpose, sympJ_transpose, Matrix.transpose_transpose,
      neg_neg, ← Matrix.mul_assoc]
  calc sympTestBasis V * sympJ n * (sympTestBasis V)ᵀ
      = (sympJ r * Vᵀ) * (-sympJ n * V * sympJ r) := by
          rw [← sympJ_mul_transpose_eq V, hUT]
    _ = -sympJ r * (Vᵀ * sympJ n * V) * sympJ r := by
          simp only [Matrix.mul_neg, Matrix.neg_mul, Matrix.mul_assoc]
    _ = -sympJ r * sympJ r * sympJ r := by rw [hV]
    _ = sympJ r := by
          rw [Matrix.neg_mul, sympJ_mul_sympJ, neg_neg, Matrix.one_mul]

/-- A symplectic trial basis has full column rank (`V.mulVec` is injective). -/
theorem IsSymplecticBasis.mulVec_injective {n r : ℕ}
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    Function.Injective V.mulVec := by
  intro x y hxy
  have h1 : (sympTestBasis V * V) *ᵥ x = (sympTestBasis V * V) *ᵥ y := by
    rw [← Matrix.mulVec_mulVec x, ← Matrix.mulVec_mulVec y, hxy]
  simpa only [hV.sympTestBasis_mul_self, Matrix.one_mulVec] using h1

/-- The Petrov–Galerkin test basis of a symplectic trial basis has surjective `mulVec`. -/
theorem IsSymplecticBasis.sympTestBasis_mulVec_surjective {n r : ℕ}
    {V : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ} (hV : IsSymplecticBasis V) :
    Function.Surjective (sympTestBasis V).mulVec := by
  intro y
  refine ⟨V *ᵥ y, ?_⟩
  rw [Matrix.mulVec_mulVec y, hV.sympTestBasis_mul_self, Matrix.one_mulVec]

end SymplecticBases

/-! ### 3. Real Skew-Symmetric Schur Block-Diagonalization -/

section SkewSchur

private lemma skew_mulVec_pair_of_isotropic_minEigenvector {m : Type*} [Fintype m]
    (hm : 2 ≤ Fintype.card m) {S : Matrix m m ℝ} (hS : Sᵀ = -S) :
    ∃ (a b : m → ℝ) (μ : ℝ), 0 ≤ μ ∧ a ⬝ᵥ a = 1 ∧ b ⬝ᵥ b = 1 ∧ a ⬝ᵥ b = 0 ∧
      S *ᵥ a = -μ • b ∧ S *ᵥ b = μ • a := by
  classical
  obtain ⟨a, b, ha, hb, hab, _, _, hv, _⟩ :=
    Matrix.exists_isotropic_minEigenvector_I_smul_ofReal_of_skew hm hS
  set μ : ℝ := ‖Matrix.toEuclideanCLM (𝕜 := ℝ) S‖
  set w : m → ℂ := fun j ↦ (a j : ℂ) + Complex.I * (b j : ℂ)
  have hsqrt2 : (Real.sqrt 2 : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_ne_zero'.mpr (by norm_num))
  have hw_eig : (Complex.I • S.map Complex.ofReal) *ᵥ w = (-(μ : ℂ)) • w := by
    have hv' : ((Real.sqrt 2)⁻¹ : ℂ) • ((Complex.I • S.map Complex.ofReal) *ᵥ w) =
        ((Real.sqrt 2)⁻¹ : ℂ) • ((-(μ : ℂ)) • w) := by
      simpa only [Matrix.mulVec_smul, smul_smul, mul_comm] using hv
    ext k
    have hk := congrFun hv' k
    simp only [Pi.smul_apply, smul_eq_mul] at hk
    exact mul_left_cancel₀ (inv_ne_zero hsqrt2) hk
  have hSa : S *ᵥ a = -μ • b := by
    ext k
    have hk := congrArg Complex.im (congrFun hw_eig k)
    have hlhs : (((Complex.I • S.map Complex.ofReal) *ᵥ w) k).im = (S *ᵥ a) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, w, Complex.im_sum]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_add, mul_left_comm, mul_comm]
    have hrhs : (((-(μ : ℂ)) • w) k).im = (-μ • b) k := by
      simp [w]
    linarith
  have hSb : S *ᵥ b = μ • a := by
    ext k
    have hk := congrArg Complex.re (congrFun hw_eig k)
    have hlhs : (((Complex.I • S.map Complex.ofReal) *ᵥ w) k).re = -(S *ᵥ b) k := by
      simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.map_apply,
        smul_eq_mul, w, Complex.re_sum, ← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      simp [mul_add, mul_left_comm, mul_comm]
    have hrhs : (((-(μ : ℂ)) • w) k).re = -(μ * a k) := by
      simp [w]
    simp only [Pi.smul_apply, smul_eq_mul]
    linarith
  exact ⟨a, b, μ, norm_nonneg _, ha, hb, hab, hSa, hSb⟩

private lemma exists_orthogonal_step_skew {r : ℕ}
    {S : Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ} (hS : Sᵀ = -S) :
    ∃ (Q₁ : Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ) (μ : ℝ),
      Q₁ ∈ Matrix.orthogonalGroup (Fin (r + 1) × Fin 2) ℝ ∧ 0 ≤ μ ∧
      (Q₁ᵀ * S * Q₁)ᵀ = -(Q₁ᵀ * S * Q₁) ∧
      (∀ a b : Fin 2, (Q₁ᵀ * S * Q₁) (0, a) (0, b) = μ * jTwo a b) ∧
      (∀ (j : Fin r) (a b : Fin 2),
        (Q₁ᵀ * S * Q₁) (j.succ, a) (0, b) = 0 ∧ (Q₁ᵀ * S * Q₁) (0, b) (j.succ, a) = 0) := by
  let m := Fin (r + 1) × Fin 2
  have hm : 2 ≤ Fintype.card m := by
    simp only [m, Fintype.card_prod, Fintype.card_fin]
    omega
  obtain ⟨a, b, μ, hμ, ha, hb, hab, hSa, hSb⟩ :=
    skew_mulVec_pair_of_isotropic_minEigenvector hm hS
  obtain ⟨O, hOtO, hOOt, hcol0, hcol1⟩ :=
    Matrix.exists_orthogonal_with_first_two_cols hm ha hb hab
  let e : m ≃ Fin (Fintype.card m) :=
    (sympIndexEquiv (r + 1)).trans (finCongr (by simp [m, Nat.mul_comm]))
  let Q₁ : Matrix m m ℝ := O.submatrix id e
  have hQ₁tQ₁ : Q₁ᵀ * Q₁ = 1 := by
    have hsub := Matrix.submatrix_mul_equiv Oᵀ O e (Equiv.refl m) e
    change Q₁ᵀ * Q₁ = (Oᵀ * O).submatrix e e at hsub
    rw [hsub, hOtO, Matrix.submatrix_one_equiv]
  have hQ₁Q₁t : Q₁ * Q₁ᵀ = 1 := by
    have hsub := Matrix.submatrix_mul_equiv O Oᵀ (Equiv.refl m) e (Equiv.refl m)
    change Q₁ * Q₁ᵀ = (O * Oᵀ).submatrix (Equiv.refl m) (Equiv.refl m) at hsub
    rw [hsub, hOOt, Matrix.submatrix_one_equiv]
  have hQ₁_orth : Q₁ ∈ Matrix.orthogonalGroup m ℝ := by
    rw [Unitary.mem_iff]
    exact ⟨hQ₁tQ₁, hQ₁Q₁t⟩
  have he0 : e (0, 0) = ⟨0, by omega⟩ := rfl
  have he1 : e (0, 1) = ⟨1, by omega⟩ := rfl
  have hQ₁_col0 : (fun i ↦ Q₁ i (0, 0)) = a := by
    ext i
    simp [Q₁, he0, ← hcol0]
  have hQ₁_col1 : (fun i ↦ Q₁ i (0, 1)) = b := by
    ext i
    simp [Q₁, he1, ← hcol1]
  have hquad : ∀ (A : Matrix m m ℝ) (p q : m),
      (Q₁ᵀ * A * Q₁) p q = (fun i ↦ Q₁ i p) ⬝ᵥ (A *ᵥ (fun k ↦ Q₁ k q)) := by
    intro A p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    ring
  have hS₁_skew : (Q₁ᵀ * S * Q₁)ᵀ = -(Q₁ᵀ * S * Q₁) := by
    simp [Matrix.transpose_mul, hS, Matrix.mul_assoc]
  have hcol0_val : ∀ p : m, (Q₁ᵀ * S * Q₁) p (0, 0) = if p = (0, 1) then -μ else 0 := by
    intro p
    rw [hquad S p (0, 0), hQ₁_col0, hSa, dotProduct_smul, smul_eq_mul,
      ← hQ₁_col1, ← Matrix.one_mulVec (fun k ↦ Q₁ k (0, 1)), ← hquad 1 p (0, 1),
      Matrix.mul_one, hQ₁tQ₁, Matrix.one_apply]
    split_ifs <;> ring
  have hcol1_val : ∀ p : m, (Q₁ᵀ * S * Q₁) p (0, 1) = if p = (0, 0) then μ else 0 := by
    intro p
    rw [hquad S p (0, 1), hQ₁_col1, hSb, dotProduct_smul, smul_eq_mul,
      ← hQ₁_col0, ← Matrix.one_mulVec (fun k ↦ Q₁ k (0, 0)), ← hquad 1 p (0, 0),
      Matrix.mul_one, hQ₁tQ₁, Matrix.one_apply]
    split_ifs <;> ring
  have hsymm_entry : ∀ p q : m, (Q₁ᵀ * S * Q₁) p q = -(Q₁ᵀ * S * Q₁) q p := by
    intro p q
    have h := congrFun (congrFun hS₁_skew q) p
    simpa [Matrix.transpose_apply] using h
  refine ⟨Q₁, μ, hQ₁_orth, hμ, hS₁_skew, ?_, ?_⟩
  · intro a₀ b₀
    fin_cases a₀ <;> fin_cases b₀
    · refine (hcol0_val (0, 0)).trans ?_
      split_ifs with h1
      · cases h1
      · simp [jTwo_apply]
    · exact (hcol1_val (0, 0)).trans (by simp [jTwo_apply])
    · exact (hcol0_val (0, 1)).trans (by simp [jTwo_apply])
    · refine (hcol1_val (0, 1)).trans ?_
      split_ifs with h1
      · cases h1
      · simp [jTwo_apply]
  · intro j a₀ b₀
    fin_cases b₀
    · have h1 : (Q₁ᵀ * S * Q₁) (j.succ, a₀) (0, 0) = 0 := by
        rw [hcol0_val]
        split_ifs with h
        · cases h
        · rfl
      refine ⟨h1, ?_⟩
      rw [hsymm_entry]
      simp [h1]
    · have h1 : (Q₁ᵀ * S * Q₁) (j.succ, a₀) (0, 1) = 0 := by
        rw [hcol1_val]
        split_ifs with h
        · cases h
        · rfl
      refine ⟨h1, ?_⟩
      rw [hsymm_entry]
      simp [h1]

private def liftOrthogonalStep {r : ℕ} (Q₂ : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ) :
    Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ :=
  Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
    Fin.cases
      (Fin.cases (if a = b then 1 else 0) (fun _ ↦ 0) j)
      (fun i' ↦ Fin.cases 0 (fun j' ↦ Q₂ (i', a) (j', b)) j)
      i

private lemma liftOrthogonalStep_mem_orthogonalGroup {r : ℕ}
    {Q₂ : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ}
    (hQ₂ : Q₂ ∈ Matrix.orthogonalGroup (Fin r × Fin 2) ℝ) :
    liftOrthogonalStep Q₂ ∈ Matrix.orthogonalGroup (Fin (r + 1) × Fin 2) ℝ := by
  have hQ₂t : Q₂ᵀ * Q₂ = 1 := by
    have h := (Unitary.mem_iff.mp hQ₂).1
    have hstar : star Q₂ = Q₂ᵀ := rfl
    rwa [hstar] at h
  have hQ₂t' : Q₂ * Q₂ᵀ = 1 := by
    have h := (Unitary.mem_iff.mp hQ₂).2
    have hstar : star Q₂ = Q₂ᵀ := rfl
    rwa [hstar] at h
  rw [Unitary.mem_iff]
  have hstar : star (liftOrthogonalStep Q₂) = (liftOrthogonalStep Q₂)ᵀ := rfl
  rw [hstar]
  constructor
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      liftOrthogonalStep, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
      Prod.mk.injEq]
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · fin_cases a <;> fin_cases b <;> simp
    · intro j'
      simp [Ne.symm (Fin.succ_ne_zero j')]
    · intro i'
      simp [Fin.succ_ne_zero i']
    · intro i' j'
      have h := congrFun (congrFun hQ₂t (j', a)) (i', b)
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
        Fin.succ_inj] using h
  · ext ⟨i, a⟩ ⟨j, b⟩
    simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
      liftOrthogonalStep, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ, Matrix.one_apply,
      Prod.mk.injEq]
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · fin_cases a <;> fin_cases b <;> simp
    · intro j'
      simp [Ne.symm (Fin.succ_ne_zero j')]
    · intro i'
      simp [Fin.succ_ne_zero i']
    · intro i' j'
      have h := congrFun (congrFun hQ₂t' (j', a)) (i', b)
      simpa [Matrix.mul_apply, Fintype.sum_prod_type, Matrix.one_apply, Prod.mk.injEq,
        Fin.succ_inj] using h

private lemma liftOrthogonalStep_conj {r : ℕ}
    (Q₂ : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ)
    (S₁ : Matrix (Fin (r + 1) × Fin 2) (Fin (r + 1) × Fin 2) ℝ) (μ : ℝ)
    (h00 : ∀ a b : Fin 2, S₁ (0, a) (0, b) = μ * jTwo a b)
    (hoff : ∀ (j : Fin r) (a b : Fin 2), S₁ (j.succ, a) (0, b) = 0 ∧ S₁ (0, b) (j.succ, a) = 0) :
    (liftOrthogonalStep Q₂)ᵀ * S₁ * liftOrthogonalStep Q₂ =
      Matrix.of fun ⟨i, a⟩ ⟨j, b⟩ ↦
        Fin.cases
          (Fin.cases (μ * jTwo a b) (fun _ ↦ 0) j)
          (fun i' ↦ Fin.cases 0
            (fun j' ↦ (Q₂ᵀ * S₁.submatrix (Prod.map Fin.succ id) (Prod.map Fin.succ id) * Q₂)
              (i', a) (j', b)) j)
          i := by
  ext ⟨i, a⟩ ⟨j, b⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, Fintype.sum_prod_type, Fin.sum_univ_succ,
    liftOrthogonalStep, Matrix.of_apply, Fin.cases_zero, Fin.cases_succ]
  refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
  · fin_cases a <;> fin_cases b <;> simp [h00]
  · intro j'
    simp only [Fin.cases_zero, Fin.cases_succ, hoff, zero_mul, mul_zero, add_zero,
      Finset.sum_const_zero]
  · intro i'
    simp only [Fin.cases_zero, Fin.cases_succ, hoff, zero_mul, mul_zero, add_zero,
      Finset.sum_const_zero]
  · intro i' j'
    simp only [Fin.cases_succ, mul_zero, add_zero, zero_add, Finset.sum_const_zero,
      Matrix.submatrix_apply, Prod.map_apply, id_eq]
    refine @Finset.sum_congr (Fin r) ℝ _ _ _ _ _ rfl fun x _ ↦ ?_
    congr 1
    · ring
    · ring

/-- **Real skew-symmetric Schur block-diagonalization**: every real skew-symmetric matrix
$S \in \mathbb{R}^{2r \times 2r}$ ($S^\top = -S$) is orthogonally congruent to a block-diagonal
matrix $\mathrm{diag}(\alpha_1, \dots, \alpha_r) \otimes J_2$ with $\alpha_j \ge 0$. -/
theorem exists_orthogonal_blockDiagonal_jTwo :
    ∀ {r : ℕ} {S : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ}, Sᵀ = -S →
      ∃ Q ∈ Matrix.orthogonalGroup (Fin r × Fin 2) ℝ, ∃ α : Fin r → ℝ,
        (∀ j, 0 ≤ α j) ∧ Qᵀ * S * Q = Matrix.diagonal α ⊗ₖ jTwo
  | 0, S, _ => by
    refine ⟨1, Submonoid.one_mem _, Fin.elim0, fun j ↦ Fin.elim0 j, ?_⟩
    ext ⟨i, _⟩
    exact Fin.elim0 i
  | r + 1, S, hS => by
    obtain ⟨Q₁, μ, hQ₁_orth, hμ, hS₁_skew, h00, hoff⟩ := exists_orthogonal_step_skew hS
    set S₁ := Q₁ᵀ * S * Q₁
    set S_sub : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ :=
      S₁.submatrix (Prod.map Fin.succ id) (Prod.map Fin.succ id)
    have hS_sub : S_subᵀ = -S_sub := by
      ext p q
      have h := congrFun (congrFun hS₁_skew (Prod.map Fin.succ id p)) (Prod.map Fin.succ id q)
      simpa [S_sub, Matrix.transpose_apply] using h
    obtain ⟨Q₂, hQ₂_orth, α₂, hα₂, hQ₂_diag⟩ := exists_orthogonal_blockDiagonal_jTwo hS_sub
    refine ⟨Q₁ * liftOrthogonalStep Q₂,
      Submonoid.mul_mem _ hQ₁_orth (liftOrthogonalStep_mem_orthogonalGroup hQ₂_orth),
      Fin.cons μ α₂, Fin.cases hμ hα₂, ?_⟩
    have hconj : (Q₁ * liftOrthogonalStep Q₂)ᵀ * S * (Q₁ * liftOrthogonalStep Q₂) =
        (liftOrthogonalStep Q₂)ᵀ * S₁ * liftOrthogonalStep Q₂ := by
      simp only [S₁, Matrix.transpose_mul, Matrix.mul_assoc]
    rw [hconj, liftOrthogonalStep_conj Q₂ S₁ μ h00 hoff, hQ₂_diag]
    ext ⟨i, a⟩ ⟨j, b⟩
    refine Fin.cases ?_ ?_ i <;> refine Fin.cases ?_ ?_ j
    · simp [Matrix.diagonal_apply]
    · intro j'
      simp [Matrix.diagonal_apply, Ne.symm (Fin.succ_ne_zero j')]
    · intro i'
      simp [Matrix.diagonal_apply, Fin.succ_ne_zero i']
    · intro i' j'
      simp [Matrix.diagonal_apply, Fin.succ_inj]

end SkewSchur

/-! ### 4. Symplectic Normalization -/

section SymplecticNormalization

/-- Block-diagonal real-power scaling matrix
$D := \mathrm{diag}(\alpha_1^{-1/2}, \dots, \alpha_r^{-1/2}) \otimes I_2$. -/
def sympNormScaling {r : ℕ} (α : Fin r → ℝ) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ :=
  Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ))) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Definitional Kronecker form of `sympNormScaling`. -/
theorem sympNormScaling_def {r : ℕ} (α : Fin r → ℝ) :
    sympNormScaling α =
      Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ))) ⊗ₖ (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  rfl

/-- Symmetry of `sympNormScaling α`: `(sympNormScaling α)ᵀ = sympNormScaling α`. -/
@[simp, grind =]
theorem sympNormScaling_transpose {r : ℕ} (α : Fin r → ℝ) :
    (sympNormScaling α)ᵀ = sympNormScaling α := by
  rw [sympNormScaling_def, ← Matrix.kroneckerMap_transpose, Matrix.diagonal_transpose,
    Matrix.transpose_one]

/-- Symplectic normalization matrix $T := Q D$ associated with an orthogonal factor $Q$ and
positive Schur block parameters $\alpha$. -/
def sympNormalize {r : ℕ} (Q : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ) (α : Fin r → ℝ) :
    Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ :=
  Q * sympNormScaling α

/-- Definitional expansion of `sympNormalize`. -/
theorem sympNormalize_def {r : ℕ} (Q : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ) (α : Fin r → ℝ) :
    sympNormalize Q α = Q * sympNormScaling α :=
  rfl

/-- A block-diagonal skew-symmetric matrix $\mathrm{diag}(\alpha) \otimes J_2$ is invertible if and
only if every $2 \times 2$ block parameter $\alpha_j$ is nonzero. -/
theorem isUnit_diagonal_kronecker_jTwo_iff {r : ℕ} (α : Fin r → ℝ) :
    IsUnit (Matrix.diagonal α ⊗ₖ jTwo) ↔ ∀ j, α j ≠ 0 := by
  rw [Matrix.isUnit_iff_isUnit_det, Matrix.det_kronecker, Matrix.det_diagonal, det_jTwo,
    one_pow, mul_one, Fintype.card_fin, isUnit_iff_ne_zero, ne_eq, sq_eq_zero_iff,
    Finset.prod_eq_zero_iff]
  simp

/-- If $Q^\top S Q = \mathrm{diag}(\alpha) \otimes J_2$ with $\alpha_j > 0$, then
$T = \mathrm{sympNormalize}\ Q\ \alpha$ satisfies $T^\top S T = J_r$. -/
theorem transpose_sympNormalize_mul_sympNormalize {r : ℕ}
    {S Q : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ} {α : Fin r → ℝ}
    (hQ : Qᵀ * S * Q = Matrix.diagonal α ⊗ₖ jTwo) (hα : ∀ j, 0 < α j) :
    (sympNormalize Q α)ᵀ * S * sympNormalize Q α = sympJ r := by
  have hdiag : Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ))) * Matrix.diagonal α *
      Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ))) = 1 := by
    rw [Matrix.diagonal_mul_diagonal, Matrix.diagonal_mul_diagonal]
    have hfun : (fun j ↦ α j ^ (-(1 / 2 : ℝ)) * α j * α j ^ (-(1 / 2 : ℝ))) =
        fun _ ↦ (1 : ℝ) := by
      ext j
      calc α j ^ (-(1 / 2 : ℝ)) * α j * α j ^ (-(1 / 2 : ℝ))
          = (α j ^ (-(1 / 2 : ℝ)) * α j ^ (-(1 / 2 : ℝ))) * α j := by ring
        _ = α j ^ (-(1 / 2 : ℝ) + -(1 / 2 : ℝ)) * α j := by rw [← Real.rpow_add (hα j)]
        _ = α j ^ (-1 : ℝ) * α j := by norm_num
        _ = (α j)⁻¹ * α j := by rw [Real.rpow_neg_one]
        _ = 1 := inv_mul_cancel₀ (hα j).ne'
    rw [hfun, Matrix.diagonal_one]
  calc (sympNormalize Q α)ᵀ * S * sympNormalize Q α
      = (sympNormScaling α)ᵀ * (Qᵀ * S * Q) * sympNormScaling α := by
          simp only [sympNormalize_def, Matrix.transpose_mul, Matrix.mul_assoc]
    _ = sympNormScaling α * (Matrix.diagonal α ⊗ₖ jTwo) * sympNormScaling α := by
          rw [sympNormScaling_transpose, hQ]
    _ = (Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ))) * Matrix.diagonal α *
          Matrix.diagonal (fun j ↦ α j ^ (-(1 / 2 : ℝ)))) ⊗ₖ (1 * jTwo * 1) := by
          simp only [sympNormScaling_def, ← Matrix.mul_kronecker_mul]
    _ = sympJ r := by
          rw [hdiag, Matrix.one_mul, Matrix.mul_one, sympJ_def]

/-- Any matrix $T$ satisfying $T^\top S T = J_r$ is invertible. -/
theorem isUnit_of_transpose_mul_mul_eq_sympJ {r : ℕ}
    {S T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ} (hT : Tᵀ * S * T = sympJ r) :
    IsUnit T := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro hdet
  have h := congrArg Matrix.det hT
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet, zero_mul, zero_mul,
    det_sympJ] at h
  exact zero_ne_one h

/-- **Existence of symplectic normalization**: every invertible real skew-symmetric matrix
$S \in \mathbb{R}^{2r \times 2r}$ ($S^\top = -S$) admits $T \in \mathbb{R}^{2r \times 2r}$
satisfying $T^\top S T = J_r$. -/
theorem exists_sympNormalize_of_isUnit_skew {r : ℕ}
    {S : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ} (hS : Sᵀ = -S) (hunit : IsUnit S) :
    ∃ T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ, Tᵀ * S * T = sympJ r := by
  obtain ⟨Q, hQ_orth, α, hα_nonneg, hQ⟩ := exists_orthogonal_blockDiagonal_jTwo hS
  have hQ₁ : Qᵀ * Q = 1 := by
    have h := (Unitary.mem_iff.mp hQ_orth).1
    have hstar : star Q = Qᵀ := rfl
    rwa [hstar] at h
  have hQ₂ : Q * Qᵀ = 1 := by
    have h := (Unitary.mem_iff.mp hQ_orth).2
    have hstar : star Q = Qᵀ := rfl
    rwa [hstar] at h
  have hQ_unit : IsUnit Q := ⟨⟨Q, Qᵀ, hQ₂, hQ₁⟩, rfl⟩
  have hQt_unit : IsUnit Qᵀ := ⟨⟨Qᵀ, Q, hQ₁, hQ₂⟩, rfl⟩
  have hdiag_unit : IsUnit (Matrix.diagonal α ⊗ₖ jTwo) := by
    rw [← hQ]
    exact (hQt_unit.mul hunit).mul hQ_unit
  have hα_ne : ∀ j, α j ≠ 0 := (isUnit_diagonal_kronecker_jTwo_iff α).mp hdiag_unit
  have hα_pos : ∀ j, 0 < α j := fun j ↦ lt_of_le_of_ne (hα_nonneg j) (hα_ne j).symm
  exact ⟨sympNormalize Q α, transpose_sympNormalize_mul_sympNormalize hQ hα_pos⟩

/-- If $T^\top (W^\top J_n W) T = J_r$, then $V = W T$ is a symplectic basis. -/
theorem isSymplecticBasis_mul_of_transpose_mul_mul_eq_sympJ {n r : ℕ}
    {W : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ}
    {T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ}
    (hT : Tᵀ * (Wᵀ * sympJ n * W) * T = sympJ r) :
    IsSymplecticBasis (W * T) := by
  rw [isSymplecticBasis_iff]
  calc (W * T)ᵀ * sympJ n * (W * T)
      = Tᵀ * (Wᵀ * sympJ n * W) * T := by
          simp only [Matrix.transpose_mul, Matrix.mul_assoc]
    _ = sympJ r := hT

/-- Whenever the pairing matrix $S = W^\top J_n W$ is invertible, there exists a coordinate
transformation $T$ such that $V = W T$ is a symplectic basis ($V^\top J_n V = J_r$). -/
theorem exists_isSymplecticBasis_mul_of_isUnit {n r : ℕ}
    {W : Matrix (Fin n × Fin 2) (Fin r × Fin 2) ℝ}
    (hW : IsUnit (Wᵀ * sympJ n * W)) :
    ∃ T : Matrix (Fin r × Fin 2) (Fin r × Fin 2) ℝ, IsSymplecticBasis (W * T) := by
  have hS_skew : (Wᵀ * sympJ n * W)ᵀ = -(Wᵀ * sympJ n * W) := by
    simp [Matrix.transpose_mul, sympJ_transpose, Matrix.mul_assoc]
  obtain ⟨T, hT⟩ := exists_sympNormalize_of_isUnit_skew hS_skew hW
  exact ⟨T, isSymplecticBasis_mul_of_transpose_mul_mul_eq_sympJ hT⟩

end SymplecticNormalization

/-! ### 5. Symplectic Gram–Schmidt Residual and Conjugate Pairing -/

section SymplecticGramSchmidt

/-- Symplectic Gram–Schmidt $J_n$-orthogonal residual
$\widehat{w} := w - W (W^\top J_n W)^{-1} W^\top J_n w$. -/
def sympGramSchmidtResidual {n k : ℕ}
    (W : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ) (w : Fin n × Fin 2 → ℝ) :
    Fin n × Fin 2 → ℝ :=
  w - W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w)))

/-- Definitional expansion of `sympGramSchmidtResidual`. -/
theorem sympGramSchmidtResidual_def {n k : ℕ}
    (W : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ) (w : Fin n × Fin 2 → ℝ) :
    sympGramSchmidtResidual W w =
      w - W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w))) :=
  rfl

/-- When $W^\top J_n W$ is invertible, `sympGramSchmidtResidual W w` is $J_n$-orthogonal to every
column of $W$, i.e., $W^\top J_n \widehat{w} = 0$. -/
theorem sympGramSchmidtResidual_orth {n k : ℕ}
    {W : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ}
    (hW : IsUnit (Wᵀ * sympJ n * W)) (w : Fin n × Fin 2 → ℝ) :
    Wᵀ *ᵥ (sympJ n *ᵥ sympGramSchmidtResidual W w) = 0 := by
  have hinv : (Wᵀ * sympJ n * W) * (Wᵀ * sympJ n * W)⁻¹ = 1 :=
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hW)
  have hterm :
      Wᵀ *ᵥ (sympJ n *ᵥ (W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w))))) =
        Wᵀ *ᵥ (sympJ n *ᵥ w) := by
    calc Wᵀ *ᵥ (sympJ n *ᵥ (W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w)))))
        = (Wᵀ * sympJ n * W) *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w))) := by
            simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = ((Wᵀ * sympJ n * W) * (Wᵀ * sympJ n * W)⁻¹) *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w)) := by
            rw [Matrix.mulVec_mulVec]
      _ = Wᵀ *ᵥ (sympJ n *ᵥ w) := by rw [hinv, Matrix.one_mulVec]
  rw [sympGramSchmidtResidual_def, Matrix.mulVec_sub, Matrix.mulVec_sub, hterm, sub_self]

/-- When $W^\top J_n W$ is invertible, `sympGramSchmidtResidual W w = 0` holds if and only if $w$
lies in the column space of $W$. -/
theorem sympGramSchmidtResidual_eq_zero_iff {n k : ℕ}
    {W : Matrix (Fin n × Fin 2) (Fin k × Fin 2) ℝ}
    (hW : IsUnit (Wᵀ * sympJ n * W)) (w : Fin n × Fin 2 → ℝ) :
    sympGramSchmidtResidual W w = 0 ↔ w ∈ LinearMap.range W.mulVecLin := by
  rw [LinearMap.mem_range]
  constructor
  · intro h0
    refine ⟨(Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ w)), ?_⟩
    exact (sub_eq_zero.mp h0).symm
  · rintro ⟨c, rfl⟩
    have hinv : (Wᵀ * sympJ n * W)⁻¹ * (Wᵀ * sympJ n * W) = 1 :=
      Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hW)
    have hterm :
        W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ (W *ᵥ c)))) = W *ᵥ c := by
      calc W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ (W *ᵥ c))))
          = W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ ((Wᵀ * sympJ n * W) *ᵥ c)) := by
              rw [Matrix.mulVec_mulVec c (sympJ n) W,
                Matrix.mulVec_mulVec c Wᵀ (sympJ n * W), Matrix.mul_assoc]
        _ = W *ᵥ (((Wᵀ * sympJ n * W)⁻¹ * (Wᵀ * sympJ n * W)) *ᵥ c) := by
              rw [Matrix.mulVec_mulVec c (Wᵀ * sympJ n * W)⁻¹ (Wᵀ * sympJ n * W)]
        _ = W *ᵥ c := by rw [hinv, Matrix.one_mulVec]
    change W *ᵥ c - W *ᵥ ((Wᵀ * sympJ n * W)⁻¹ *ᵥ (Wᵀ *ᵥ (sympJ n *ᵥ (W *ᵥ c)))) = 0
    rw [hterm, sub_self]

/-- Symplectic conjugate vector $u := J_n^\top v$ paired with $v \in \mathbb{R}^{2n}$. -/
def sympConjugateVec {n : ℕ} (v : Fin n × Fin 2 → ℝ) : Fin n × Fin 2 → ℝ :=
  (sympJ n)ᵀ *ᵥ v

/-- Definitional expansion of `sympConjugateVec`. -/
theorem sympConjugateVec_def {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    sympConjugateVec v = (sympJ n)ᵀ *ᵥ v :=
  rfl

/-- Expanded form `sympConjugateVec v = -(sympJ n *ᵥ v)`. -/
theorem sympConjugateVec_eq_neg_mulVec {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    sympConjugateVec v = -(sympJ n *ᵥ v) := by
  rw [sympConjugateVec_def, sympJ_transpose, Matrix.neg_mulVec]

/-- Applying $J_n$ to `sympConjugateVec v` recovers $v$: $J_n (J_n^\top v) = v$. -/
@[simp]
theorem sympJ_mulVec_sympConjugateVec {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    sympJ n *ᵥ sympConjugateVec v = v := by
  rw [sympConjugateVec_eq_neg_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec,
    sympJ_mul_sympJ, Matrix.neg_mulVec, Matrix.one_mulVec, neg_neg]

/-- Every vector $v \in \mathbb{R}^{2n}$ is Euclidean-orthogonal to its symplectic conjugate
$J_n^\top v$. -/
theorem dotProduct_sympConjugateVec_self {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    dotProduct v (sympConjugateVec v) = 0 := by
  have h1 : dotProduct v (sympJ n *ᵥ v) = -dotProduct v (sympJ n *ᵥ v) := by
    calc dotProduct v (sympJ n *ᵥ v)
        = dotProduct ((sympJ n)ᵀ *ᵥ v) v := by
          simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply,
            Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
          ring
      _ = dotProduct (-(sympJ n *ᵥ v)) v := by rw [sympJ_transpose, Matrix.neg_mulVec]
      _ = -dotProduct v (sympJ n *ᵥ v) := by rw [neg_dotProduct, dotProduct_comm]
  have h0 : dotProduct v (sympJ n *ᵥ v) = 0 := by linarith
  rw [sympConjugateVec_eq_neg_mulVec, dotProduct_neg, h0, neg_zero]

/-- Two-column matrix $[v,\, J_n^\top v] \in \mathbb{R}^{2n \times 2}$ formed by pairing $v$ with
its symplectic conjugate. -/
def sympConjugatePair {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    Matrix (Fin n × Fin 2) (Fin 1 × Fin 2) ℝ :=
  Matrix.of fun i j ↦ if j.2 = 0 then v i else sympConjugateVec v i

/-- Definitional expansion of `sympConjugatePair`. -/
theorem sympConjugatePair_def {n : ℕ} (v : Fin n × Fin 2 → ℝ) :
    sympConjugatePair v = Matrix.of fun i j ↦ if j.2 = 0 then v i else sympConjugateVec v i :=
  rfl

@[simp, grind =]
theorem sympConjugatePair_apply_zero {n : ℕ} (v : Fin n × Fin 2 → ℝ)
    (i : Fin n × Fin 2) (k : Fin 1) :
    sympConjugatePair v i (k, 0) = v i :=
  rfl

@[simp, grind =]
theorem sympConjugatePair_apply_one {n : ℕ} (v : Fin n × Fin 2 → ℝ)
    (i : Fin n × Fin 2) (k : Fin 1) :
    sympConjugatePair v i (k, 1) = sympConjugateVec v i :=
  rfl

/-- For any Euclidean unit vector $v \in \mathbb{R}^{2n}$ ($v^\top v = 1$), the conjugate pair
$[v,\, J_n^\top v]$ forms a $2n \times 2$ symplectic basis ($P^\top J_n P = J_1$). -/
theorem isSymplecticBasis_sympConjugatePair {n : ℕ} {v : Fin n × Fin 2 → ℝ}
    (hv : dotProduct v v = 1) :
    IsSymplecticBasis (sympConjugatePair v) := by
  rw [isSymplecticBasis_iff]
  ext ⟨i, a⟩ ⟨j, b⟩
  fin_cases i
  fin_cases j
  have hquad : ∀ p q : Fin 1 × Fin 2,
      ((sympConjugatePair v)ᵀ * sympJ n * sympConjugatePair v) p q =
        dotProduct (fun k ↦ sympConjugatePair v k p)
          (sympJ n *ᵥ (fun k ↦ sympConjugatePair v k q)) := by
    intro p q
    simp only [Matrix.mul_apply, Matrix.transpose_apply, dotProduct, Matrix.mulVec,
      Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun l _ ↦ ?_
    ring
  have hself : dotProduct v (sympJ n *ᵥ v) = 0 := by
    have h0 := dotProduct_sympConjugateVec_self v
    rw [sympConjugateVec_eq_neg_mulVec, dotProduct_neg, neg_eq_zero] at h0
    exact h0
  rw [hquad]
  fin_cases a <;> fin_cases b
  · simp [hself, jTwo_apply]
  · simp [hv, jTwo_apply]
  · have hcol1' : (fun k ↦ sympConjugatePair v k (0, (1 : Fin 2))) = -(sympJ n *ᵥ v) :=
      sympConjugateVec_eq_neg_mulVec v
    have hcol0' : (fun k ↦ sympConjugatePair v k (0, (0 : Fin 2))) = v := rfl
    have hj : sympJ 1 (0, (1 : Fin 2)) (0, (0 : Fin 2)) = -1 := by
      simp [jTwo_apply]
    have hnormJ : dotProduct (sympJ n *ᵥ v) (sympJ n *ᵥ v) = dotProduct v v := by
      calc dotProduct (sympJ n *ᵥ v) (sympJ n *ᵥ v)
          = dotProduct ((sympJ n)ᵀ *ᵥ (sympJ n *ᵥ v)) v := by
            rw [Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]
        _ = dotProduct (-(sympJ n *ᵥ (sympJ n *ᵥ v))) v := by
            rw [sympJ_transpose, Matrix.neg_mulVec]
        _ = dotProduct v v := by
            rw [Matrix.mulVec_mulVec, sympJ_mul_sympJ, Matrix.neg_mulVec,
              Matrix.one_mulVec, neg_neg]
    change ((fun k ↦ sympConjugatePair v k (0, (1 : Fin 2))) ⬝ᵥ
      (sympJ n *ᵥ (fun k ↦ sympConjugatePair v k (0, (0 : Fin 2))))) =
      sympJ 1 (0, (1 : Fin 2)) (0, (0 : Fin 2))
    rw [hcol1', hcol0', hj, neg_dotProduct, hnormJ, hv]
  · simp [dotProduct_comm, dotProduct_sympConjugateVec_self, jTwo_apply]

end SymplecticGramSchmidt

end Papers.arxiv_2605_07152
