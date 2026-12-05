module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiale Chen, Torsten Hoefler, Dan Alistarh,
   "GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding", arXiv:2607.27042,
   https://arxiv.org/abs/2607.27042. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Papers.arxiv_2607_27042.Defs

import Mathlib.Algebra.Order.Star.Real
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Two-Sided Objective, Kronecker LDL Factorization, and Rank-One Updates

This module formalizes Section 3.2 (`sec:problem`) and Section 4.1 (`sec:feedback`) of
*GPTQ-2D: Cubic-Time Two-Sided Adaptive Rounding* (`arXiv:2607.27042`).

## Main results

* `frobenius_norm_sq_eq_kron_quadForm`, `frobenius_norm_sq_eq_kron_l2_sq`,
  `frobenius_norm_sq_eq_colMajor_quadForm`: equivalence of the two-sided Frobenius objective
  `‖A (Z - X) B‖_F²` with the vectorized Kronecker quadratic form
  `vec(R)ᵀ (H ⊗ G) vec(R)` (`eq:objective`, `eq:kron-objective`).
* `ldl_unique`: uniqueness of the LDL factorization of a positive definite real matrix.
* `kronColMajor_isUnitLowerTriangular`, `kronColMajor_ldl_eq`: the inverse Kronecker Gram
  `(H ⊗ G)⁻¹ = H⁻¹ ⊗ G⁻¹` has exact LDL lower factor `F = Uᵀ ⊗ L` (`eq:vectorized-feedback`).
* `vec_feedback_eq`, `rankOneUpdate_eq`, `rankOneUpdate_support`: the implicit corrected matrix
  `Y = X + L E U` (`eq:Y-LEU`) and the lower-right rectangle support of each rank-one update
  (`eq:rank-one-update`).
* `antiDiag_independent`, `antiDiag_col_unique`, `antiDiag_row_unique`: mutual independence and
  row/column write-disjointness of entries on a common anti-diagonal (`eq:anti-diagonal`).
-/

public section

namespace Papers.arxiv_2607_27042

open Matrix
open scoped Kronecker

/-! ### Vectorization and Two-Sided Frobenius Objective (`sec:problem`) -/

section Objective

open scoped Matrix.Norms.Frobenius

variable {m n : ℕ}

/-- Column-major vectorization identity `vec(A R B) = (Bᵀ ⊗ A) vec(R)` (`sec:problem`). -/
private theorem vec_mul_mul (A : Matrix (Fin m) (Fin m) ℝ) (R : Matrix (Fin m) (Fin n) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (Bᵀ ⊗ₖ A) *ᵥ R.vec = (A * R * B).vec := by
  simpa using Matrix.kronecker_mulVec_vec A R Bᵀ

/-- Reindexed column-major vectorization identity on `Fin (n * m)`:
`(Bᵀ ⊗ A) vec(R) = vec(A R B)`. -/
theorem kronColMajor_mulVec_colMajorVec (A : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    kronColMajor Bᵀ A *ᵥ colMajorVec R = colMajorVec (A * R * B) := by
  funext k
  obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
  rw [Matrix.mulVec, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  simp only [kronColMajor_apply_finProdFinEquiv, colMajorVec_finProdFinEquiv, transpose_apply,
    Fintype.sum_prod_type, Matrix.mul_apply, Finset.sum_mul]
  refine Finset.sum_congr rfl fun p _ ↦ Finset.sum_congr rfl fun q _ ↦ ?_
  ring

/-- Helper: under the Frobenius norm, `‖M‖² = vec(M) ⬝ᵥ vec(M)`. -/
theorem frobenius_norm_sq_eq_vec_dotProduct (M : Matrix (Fin m) (Fin n) ℝ) :
    ‖M‖ ^ 2 = M.vec ⬝ᵥ M.vec := by
  have hnonneg : 0 ≤ ∑ i : Fin m, ∑ j : Fin n, ‖M i j‖ ^ (2 : ℝ) :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity
  rw [Matrix.frobenius_norm_def, ← Real.rpow_natCast, ← Real.rpow_mul hnonneg]
  norm_num
  simp only [dotProduct, Matrix.vec, Fintype.sum_prod_type]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  exact sq (M j i)

/-- Equation (1) (`main.tex:144`): `‖A R B‖_F² = ‖(Bᵀ ⊗ A) vec(R)‖₂²`. -/
theorem frobenius_norm_sq_eq_kron_l2_sq (A : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * R * B‖ ^ 2 = ‖WithLp.toLp 2 ((Bᵀ ⊗ₖ A) *ᵥ R.vec)‖ ^ 2 := by
  rw [frobenius_norm_sq_eq_vec_dotProduct, ← vec_mul_mul A R B, PiLp.norm_sq_eq_of_L2]
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs, sq]

/-- Equation `eq:kron-objective` (`main.tex:278–284`):
`‖A R B‖_F² = vec(R)ᵀ (H ⊗ G) vec(R)` with `G = Aᵀ A` and `H = B Bᵀ`. -/
theorem frobenius_norm_sq_eq_kron_quadForm (A : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * R * B‖ ^ 2 = R.vec ⬝ᵥ ((colGram B ⊗ₖ rowGram A) *ᵥ R.vec) := by
  have hprod : (Bᵀ ⊗ₖ A)ᵀ * (Bᵀ ⊗ₖ A) = colGram B ⊗ₖ rowGram A := by
    rw [← Matrix.kroneckerMap_transpose, ← Matrix.mul_kronecker_mul, transpose_transpose,
      rowGram_eq_transpose_mul, colGram_eq_mul_transpose]
  calc
    ‖A * R * B‖ ^ 2 = (A * R * B).vec ⬝ᵥ (A * R * B).vec :=
      frobenius_norm_sq_eq_vec_dotProduct (A * R * B)
    _ = ((Bᵀ ⊗ₖ A) *ᵥ R.vec) ⬝ᵥ ((Bᵀ ⊗ₖ A) *ᵥ R.vec) := by rw [vec_mul_mul]
    _ = R.vec ⬝ᵥ ((Bᵀ ⊗ₖ A)ᵀ *ᵥ ((Bᵀ ⊗ₖ A) *ᵥ R.vec)) := by
      rw [← Matrix.vecMul_transpose, Matrix.dotProduct_mulVec]
    _ = R.vec ⬝ᵥ ((Bᵀ ⊗ₖ A)ᵀ * (Bᵀ ⊗ₖ A)) *ᵥ R.vec := by rw [Matrix.mulVec_mulVec]
    _ = R.vec ⬝ᵥ ((colGram B ⊗ₖ rowGram A) *ᵥ R.vec) := by rw [hprod]

/-- Reindexed `Fin (n * m)` form of `eq:kron-objective`:
`‖A R B‖_F² = colMajorVec(R)ᵀ (kronColMajor H G) colMajorVec(R)`. -/
theorem frobenius_norm_sq_eq_colMajor_quadForm (A : Matrix (Fin m) (Fin m) ℝ)
    (R : Matrix (Fin m) (Fin n) ℝ) (B : Matrix (Fin n) (Fin n) ℝ) :
    ‖A * R * B‖ ^ 2 =
      colMajorVec R ⬝ᵥ (kronColMajor (colGram B) (rowGram A) *ᵥ colMajorVec R) := by
  rw [frobenius_norm_sq_eq_kron_quadForm]
  rw [dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun p _ ↦ ?_
  rcases p with ⟨j, i⟩
  rw [colMajorVec_finProdFinEquiv, Matrix.vec]
  congr 1
  rw [Matrix.mulVec, Matrix.mulVec, dotProduct, dotProduct, ← Equiv.sum_comp finProdFinEquiv]
  refine Finset.sum_congr rfl fun q _ ↦ ?_
  rcases q with ⟨j', i'⟩
  simp

end Objective

/-! ### Lexicographic Order on `Fin (n * m)` and Kronecker LDL Uniqueness (`sec:feedback`) -/

section KroneckerLDL

/-- `finProdFinEquiv` transports the lexicographic order on `Fin n × Fin m` to `Fin (n * m)`. -/
theorem finProdFinEquiv_lt_iff {n m : ℕ} (p q : Fin n × Fin m) :
    finProdFinEquiv p < finProdFinEquiv q ↔ p.1 < q.1 ∨ (p.1 = q.1 ∧ p.2 < q.2) := by
  rcases p with ⟨j₁, i₁⟩
  rcases q with ⟨j₂, i₂⟩
  change i₁.val + m * j₁.val < i₂.val + m * j₂.val ↔
    j₁.val < j₂.val ∨ (j₁ = j₂ ∧ i₁.val < i₂.val)
  have hi₁ : i₁.val < m := i₁.isLt
  have hi₂ : i₂.val < m := i₂.isLt
  constructor
  · intro h
    by_cases hj : j₁.val < j₂.val
    · exact Or.inl hj
    · by_cases hjeq : j₁.val = j₂.val
      · exact Or.inr ⟨Fin.ext hjeq, by rw [hjeq] at h; omega⟩
      · have hjgt : j₂.val + 1 ≤ j₁.val := by omega
        have : m * (j₂.val + 1) ≤ m * j₁.val := Nat.mul_le_mul_left m hjgt
        nlinarith
  · rintro (hj | ⟨rfl, hi⟩)
    · have hjle : j₁.val + 1 ≤ j₂.val := hj
      have : m * (j₁.val + 1) ≤ m * j₂.val := Nat.mul_le_mul_left m hjle
      nlinarith
    · omega

/-- If `L` is unit lower triangular and `U` is upper unitriangular, then `kronColMajor Uᵀ L` is
unit lower triangular on `Fin (n * m)` (`eq:vectorized-feedback`). -/
theorem kronColMajor_isUnitLowerTriangular {m n : ℕ}
    {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : IsUnitLowerTriangular L) (hU : U.IsUpperUnitriangular) :
    IsUnitLowerTriangular (kronColMajor Uᵀ L) := by
  rw [isUnitLowerTriangular_iff]
  constructor
  · intro k l hkl
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective l
    rw [kronColMajor_apply_finProdFinEquiv, transpose_apply]
    have hlt : finProdFinEquiv (j, i) < finProdFinEquiv (j', i') := hkl
    rcases (finProdFinEquiv_lt_iff (j, i) (j', i')).1 hlt with hj | ⟨rfl, hi⟩
    · rw [hU.isUpperTriangular hj, zero_mul]
    · rw [hL.apply_of_lt hi, mul_zero]
  · intro k
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    rw [kronColMajor_apply_finProdFinEquiv, transpose_apply, hU.apply_diag j, hL.apply_diag i,
      mul_one]

/-- The reindexed Kronecker product of two positive definite matrices is positive definite. -/
theorem kronColMajor_posDef {m n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hH : H.PosDef) (hG : G.PosDef) :
    (kronColMajor H G).PosDef := by
  rw [kronColMajor_eq_submatrix]
  exact (hH.kronecker hG).submatrix finProdFinEquiv.symm.injective

/-- Inverse of a reindexed Kronecker product of invertible matrices is the reindexed Kronecker
product of their inverses: `(H ⊗ G)⁻¹ = H⁻¹ ⊗ G⁻¹`. -/
theorem inv_kronColMajor {m n : ℕ}
    {H : Matrix (Fin n) (Fin n) ℝ} {G : Matrix (Fin m) (Fin m) ℝ}
    (hH : IsUnit H) (hG : IsUnit G) :
    (kronColMajor H G)⁻¹ = kronColMajor H⁻¹ G⁻¹ := by
  have hHmul : H * H⁻¹ = 1 :=
    Matrix.mul_nonsing_inv H ((Matrix.isUnit_iff_isUnit_det H).1 hH)
  have hGmul : G * G⁻¹ = 1 :=
    Matrix.mul_nonsing_inv G ((Matrix.isUnit_iff_isUnit_det G).1 hG)
  exact Matrix.inv_eq_right_inv (by rw [kronColMajor_mul, hHmul, hGmul, kronColMajor_one])

/-- Uniqueness of the LDL decomposition of a positive definite real matrix: if `L` is unit lower
triangular and `L * diagonal d * Lᵀ = S`, then `L = LDL.lower hS` and `diagonal d = LDL.diag hS`.
-/
theorem ldl_unique {ι : Type*} [LinearOrder ι] [LocallyFiniteOrderBot ι] [Fintype ι]
    {S : Matrix ι ι ℝ} (hS : S.PosDef) {L : Matrix ι ι ℝ} {d : ι → ℝ}
    (hL : IsUnitLowerTriangular L) (hfac : L * Matrix.diagonal d * Lᵀ = S) :
    L = LDL.lower hS ∧ Matrix.diagonal d = LDL.diag hS := by
  let L₀ : Matrix ι ι ℝ := LDL.lower hS
  let D₀ : Matrix ι ι ℝ := LDL.diag hS
  have hL₀ : IsUnitLowerTriangular L₀ :=
    (isUnitLowerTriangular_iff L₀).2
      ⟨LDL.isLowerTriangular_lower hS, fun i ↦ LDL.lower_apply_diag hS i⟩
  have hS₀ : L₀ * D₀ * L₀ᵀ = S := by simpa [L₀, D₀] using LDL.lower_conj_diag hS
  have hL_det : IsUnit L.det := by rw [hL.det_eq_one]; exact isUnit_one
  have hL₀_det : IsUnit L₀.det := by rw [hL₀.det_eq_one]; exact isUnit_one
  have hL₀T_det : IsUnit L₀ᵀ.det := by rw [det_transpose]; exact hL₀_det
  have hLT_det : IsUnit Lᵀ.det := by rw [det_transpose]; exact hL_det
  -- Step 1: `diagonal d` is positive definite, so every `d i ≠ 0`.
  have hdiag_pos : (Matrix.diagonal d).PosDef := by
    have hdiag_eq : Matrix.diagonal d = L⁻¹ * S * (L⁻¹)ᵀ := by
      rw [← hfac, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL_det,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.transpose_nonsing_inv,
        Matrix.mul_nonsing_inv _ hLT_det, Matrix.mul_one]
    rw [hdiag_eq]
    have hinj : Function.Injective L⁻¹.vecMul := by
      intro x y hxy
      have h := congrArg (fun v ↦ v ᵥ* L) hxy
      simpa [Matrix.vecMul_vecMul, Matrix.nonsing_inv_mul _ hL_det] using h
    simpa using hS.mul_mul_conjTranspose_same hinj
  have hd_ne : ∀ i : ι, d i ≠ 0 := fun i ↦
    (by simpa using hdiag_pos.diag_pos (i := i) : 0 < d i).ne'
  -- Step 2: `M = L₀⁻¹ * L` is unit lower triangular and `M * diagonal d = D₀ * (Mᵀ)⁻¹`.
  let M : Matrix ι ι ℝ := L₀⁻¹ * L
  have hM : IsUnitLowerTriangular M := hL₀.inv.mul hL
  have hMT_det : IsUnit Mᵀ.det := by rw [det_transpose, hM.det_eq_one]; exact isUnit_one
  have hMDM : M * Matrix.diagonal d * Mᵀ = D₀ := by
    have h1 : L₀⁻¹ * S * (L₀ᵀ)⁻¹ = D₀ := by
      rw [← hS₀, ← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul _ hL₀_det,
        Matrix.one_mul, Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL₀T_det, Matrix.mul_one]
    calc
      M * Matrix.diagonal d * Mᵀ
          = L₀⁻¹ * (L * Matrix.diagonal d * Lᵀ) * (L₀ᵀ)⁻¹ := by
            simp only [M, transpose_mul, Matrix.transpose_nonsing_inv, Matrix.mul_assoc]
      _ = L₀⁻¹ * S * (L₀ᵀ)⁻¹ := by rw [hfac]
      _ = D₀ := h1
  have hMD : M * Matrix.diagonal d = D₀ * (Mᵀ)⁻¹ := by
    calc
      M * Matrix.diagonal d
          = M * Matrix.diagonal d * (Mᵀ * (Mᵀ)⁻¹) := by
            rw [Matrix.mul_nonsing_inv _ hMT_det, Matrix.mul_one]
      _ = (M * Matrix.diagonal d * Mᵀ) * (Mᵀ)⁻¹ := by simp only [Matrix.mul_assoc]
      _ = D₀ * (Mᵀ)⁻¹ := by rw [hMDM]
  -- Step 3: `D₀ * (Mᵀ)⁻¹` is upper triangular, forcing `M = 1`.
  have hUpper : (D₀ * (Mᵀ)⁻¹).IsUpperTriangular :=
    (blockTriangular_diagonal _).mul hM.transpose.inv.isUpperTriangular
  have hM_eq_one : M = 1 := by
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hji
    · rw [hM.apply_of_lt hij, one_apply_ne hij.ne]
    · rw [hM.apply_diag i, one_apply_eq]
    · have hzero : (M * Matrix.diagonal d) i j = 0 := by
        rw [hMD]
        exact hUpper hji
      rw [Matrix.mul_diagonal] at hzero
      have hMij : M i j = 0 := (mul_eq_zero.mp hzero).resolve_right (hd_ne j)
      rw [hMij, one_apply_ne hji.ne']
  have hL_eq : L = L₀ := by
    calc
      L = L₀ * (L₀⁻¹ * L) := by
            rw [← Matrix.mul_assoc, Matrix.mul_nonsing_inv _ hL₀_det, Matrix.one_mul]
      _ = L₀ * M := rfl
      _ = L₀ := by rw [hM_eq_one, Matrix.mul_one]
  have hD_eq : Matrix.diagonal d = D₀ := by
    rw [← hMDM, hM_eq_one, transpose_one, Matrix.one_mul, Matrix.mul_one]
  exact ⟨hL_eq, hD_eq⟩

/-- For the identity basis `A = 1`, the row feedback factor `rowFeedback` is `1`. -/
theorem rowFeedback_one {m : ℕ} :
    rowFeedback (isUnit_one (M := Matrix (Fin m) (Fin m) ℝ)) = 1 := by
  have hfac :
      (1 : Matrix (Fin m) (Fin m) ℝ) * Matrix.diagonal (fun _ ↦ (1 : ℝ)) *
        (1 : Matrix (Fin m) (Fin m) ℝ)ᵀ =
      (rowGram (1 : Matrix (Fin m) (Fin m) ℝ))⁻¹ := by
    simp
  rw [rowFeedback_eq_ldl_lower]
  exact (ldl_unique (rowGram_posDef isUnit_one).inv isUnitLowerTriangular_one hfac).1.symm

/-- For the identity basis `B = 1`, the column feedback factor `colFeedback` is `1`. -/
theorem colFeedback_one {n : ℕ} :
    colFeedback (isUnit_one (M := Matrix (Fin n) (Fin n) ℝ)) = 1 := by
  have hfac :
      (1 : Matrix (Fin n) (Fin n) ℝ) * Matrix.diagonal (fun _ ↦ (1 : ℝ)) *
        (1 : Matrix (Fin n) (Fin n) ℝ)ᵀ =
      (colGram (1 : Matrix (Fin n) (Fin n) ℝ))⁻¹ := by
    simp
  have hldl :
      (1 : Matrix (Fin n) (Fin n) ℝ) =
        LDL.lower (colGram_posDef (isUnit_one (M := Matrix (Fin n) (Fin n) ℝ))).inv :=
    (ldl_unique (colGram_posDef isUnit_one).inv isUnitLowerTriangular_one hfac).1
  rw [colFeedback_eq_ldl_lower_transpose, ← hldl, transpose_one]

/-- Equation `eq:vectorized-feedback` (`main.tex:300–306`): the LDL lower factor of the inverse
Kronecker Gram `(H ⊗ G)⁻¹` equals `Uᵀ ⊗ L` (in column-major indexing), and its diagonal factor
equals `Λ_U ⊗ Λ_L`. -/
theorem kronColMajor_ldl_eq {m n : ℕ}
    {A : Matrix (Fin m) (Fin m) ℝ} {B : Matrix (Fin n) (Fin n) ℝ}
    (hA : IsUnit A) (hB : IsUnit B) :
    let hHGinv : (kronColMajor (colGram B) (rowGram A))⁻¹.PosDef :=
      (kronColMajor_posDef (colGram_posDef hB) (rowGram_posDef hA)).inv
    LDL.lower hHGinv = kronColMajor (colFeedback hB)ᵀ (rowFeedback hA) ∧
      LDL.diag hHGinv =
        kronColMajor (LDL.diag (colGram_posDef hB).inv) (LDL.diag (rowGram_posDef hA).inv) := by
  intro hHGinv
  let L := rowFeedback hA
  let U := colFeedback hB
  let dU := LDL.diagEntries (colGram_posDef hB).inv
  let dL := LDL.diagEntries (rowGram_posDef hA).inv
  let dK : Fin (n * m) → ℝ := fun k ↦
    dU (finProdFinEquiv.symm k).1 * dL (finProdFinEquiv.symm k).2
  have hD_eq :
      Matrix.diagonal dK =
        kronColMajor (LDL.diag (colGram_posDef hB).inv) (LDL.diag (rowGram_posDef hA).inv) := by
    ext k l
    obtain ⟨⟨j, i⟩, rfl⟩ := finProdFinEquiv.surjective k
    obtain ⟨⟨j', i'⟩, rfl⟩ := finProdFinEquiv.surjective l
    rw [kronColMajor_apply_finProdFinEquiv]
    by_cases h : (j, i) = (j', i')
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      simp only [dK, LDL.diag, Matrix.diagonal_apply_eq, Equiv.symm_apply_apply, dU, dL]
    · have hne : finProdFinEquiv (j, i) ≠ finProdFinEquiv (j', i') :=
        fun heq ↦ h (finProdFinEquiv.injective heq)
      rw [Matrix.diagonal_apply_ne _ hne]
      by_cases hj : j = j'
      · subst hj
        have hi : i ≠ i' := fun hi ↦ h (by rw [hi])
        simp [LDL.diag, Matrix.diagonal_apply_ne _ hi]
      · simp [LDL.diag, Matrix.diagonal_apply_ne _ hj]
  have hfac :
      kronColMajor Uᵀ L * Matrix.diagonal dK * (kronColMajor Uᵀ L)ᵀ =
        (kronColMajor (colGram B) (rowGram A))⁻¹ := by
    rw [hD_eq, kronColMajor_transpose, transpose_transpose, kronColMajor_mul, kronColMajor_mul,
      rowFeedback_ldl hA, colFeedback_ldl hB,
      inv_kronColMajor (colGram_posDef hB).isUnit (rowGram_posDef hA).isUnit]
  have htri : IsUnitLowerTriangular (kronColMajor Uᵀ L) :=
    kronColMajor_isUnitLowerTriangular (rowFeedback_isUnitLowerTriangular hA)
      (colFeedback_isUpperUnitriangular hB)
  have huniq := ldl_unique hHGinv htri hfac
  exact ⟨huniq.1.symm, hD_eq.symm.trans huniq.2 |>.symm⟩

end KroneckerLDL

/-! ### Implicit Feedback Representation, Rank-One Updates, and Anti-Diagonal Independence -/

section FeedbackAndAntiDiags

variable {m n : ℕ}

/-- Equation `eq:Y-LEU` (`main.tex:311`): `colMajorVec (X + L E U) = colMajorVec X + (Uᵀ ⊗ L)
colMajorVec E`. -/
theorem vec_feedback_eq (X E : Matrix (Fin m) (Fin n) ℝ)
    (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ) :
    colMajorVec (X + L * E * U) = colMajorVec X + kronColMajor Uᵀ L *ᵥ colMajorVec E := by
  rw [colMajorVec_add, kronColMajor_mulVec_colMajorVec]

/-- Equation `eq:rank-one-update` (`main.tex:318–326`): a single scalar error `E_{ij}` at `(i, j)`
contributes the rank-one update `L_{:, i} E_{ij} U_{j, :}`. -/
theorem rankOneUpdate_eq (L : Matrix (Fin m) (Fin m) ℝ) (U : Matrix (Fin n) (Fin n) ℝ)
    (i : Fin m) (j : Fin n) (e : ℝ) :
    L * (e • Matrix.single i j (1 : ℝ)) * U =
      e • Matrix.vecMulVec (fun p ↦ L p i) (fun q ↦ U j q) := by
  ext p q
  simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul]
  calc
    ∑ b : Fin n, (∑ a : Fin m, L p a * (e * Matrix.single i j (1 : ℝ) a b)) * U b q
        = ∑ b : Fin n, (L p i * (e * Matrix.single i j (1 : ℝ) i b)) * U b q := by
          refine Finset.sum_congr rfl fun b _ ↦ ?_
          congr 1
          rw [Finset.sum_eq_single i]
          · intro a _ hai
            simp [Matrix.single, hai.symm]
          · intro hi; exact absurd (Finset.mem_univ i) hi
    _ = (L p i * (e * 1)) * U j q := by
          rw [Finset.sum_eq_single j]
          · simp [Matrix.single]
          · intro b _ hbj
            simp [Matrix.single, hbj.symm]
          · intro hj; exact absurd (Finset.mem_univ j) hj
    _ = e * (L p i * U j q) := by ring

/-- Support of the rank-one update (`main.tex:329–330`): when `L` is lower triangular and `U` is
upper triangular, `L_{p, i} e U_{j, q} ≠ 0` implies `i ≤ p` and `j ≤ q`. -/
theorem rankOneUpdate_support {L : Matrix (Fin m) (Fin m) ℝ} {U : Matrix (Fin n) (Fin n) ℝ}
    (hL : L.IsLowerTriangular) (hU : U.IsUpperTriangular)
    {i p : Fin m} {j q : Fin n} {e : ℝ} (hne : L p i * e * U j q ≠ 0) :
    i ≤ p ∧ j ≤ q := by
  have hLne : L p i ≠ 0 := by
    intro h0; apply hne; simp [h0]
  have hUne : U j q ≠ 0 := by
    intro h0; apply hne; simp [h0]
  constructor
  · by_contra hlt
    exact hLne (hL (lt_of_not_ge hlt))
  · by_contra hlt
    exact hUne (hU (lt_of_not_ge hlt))

/-- Every entry `(i, j) : Fin m × Fin n` lies on an anti-diagonal `s < antiDiagDepth m n`. -/
theorem add_lt_antiDiagDepth (i : Fin m) (j : Fin n) :
    i.val + j.val < antiDiagDepth m n := by
  rw [antiDiagDepth_eq]
  have hi : i.val < m := i.isLt
  have hj : j.val < n := j.isLt
  omega

/-- Mutual independence on a common anti-diagonal (`main.tex:340–341`): an update from
`(i, j) ∈ I_s` cannot reach any distinct entry `(p, q) ∈ I_s`. -/
theorem antiDiag_independent {s : ℕ} {a b : Fin m × Fin n}
    (ha : a ∈ antiDiag m n s) (hb : b ∈ antiDiag m n s)
    (hrow : a.1 ≤ b.1) (hcol : a.2 ≤ b.2) :
    b = a := by
  rw [mem_antiDiag] at ha hb
  ext
  · exact le_antisymm (by omega) hrow
  · exact le_antisymm (by omega) hcol

/-- Column uniqueness on an anti-diagonal: distinct entries of `antiDiag m n s` lie in distinct
columns (proving write-conflict freedom of Phase 1 of `alg:parallel`, `alg:blocked`, and
`alg:implicit`). -/
theorem antiDiag_col_unique {s : ℕ} {a b : Fin m × Fin n}
    (ha : a ∈ antiDiag m n s) (hb : b ∈ antiDiag m n s) (hcol : a.2 = b.2) :
    a = b := by
  rw [mem_antiDiag] at ha hb
  ext
  · rw [hcol] at ha; omega
  · exact congrArg Fin.val hcol

/-- Row uniqueness on an anti-diagonal: distinct entries of `antiDiag m n s` lie in distinct rows
(proving write-conflict freedom of Phase 2 of `alg:parallel`, `alg:blocked`, and the right-buffer
mirror). -/
theorem antiDiag_row_unique {s : ℕ} {a b : Fin m × Fin n}
    (ha : a ∈ antiDiag m n s) (hb : b ∈ antiDiag m n s) (hrow : a.1 = b.1) :
    a = b := by
  rw [mem_antiDiag] at ha hb
  ext
  · exact congrArg Fin.val hrow
  · rw [hrow] at ha; omega

end FeedbackAndAntiDiags

end Papers.arxiv_2607_27042
