module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Davide Palitta, Catherine E. Powell,
   Valeria Simoncini, "A class of low-rank short recurrences for nonsymmetric linear matrix
   equations", arXiv:2605.01276, https://arxiv.org/abs/2605.01276. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/


public import PaperLib.NumericalAnalysis.LinearAlgebra.LeastSquares
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import Papers.arxiv_2605_01276.Defs

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Order.ConditionallyCompleteLattice.Finset

/-!
# Low-Rank Factored Solvers, Compression, and Inner Kronecker Matrix

QR and truncated SVD low-rank compression updates, factored multiterm residual representation,
bounded-iteration `runSubspaceGCR` and `runSubspaceMR` solvers (`‖R₀‖_F * tol` stopping check),
and the SPD inner Kronecker matrix `\mathfrak{T}` for computing `α_k` and `β_k` in
`arXiv:2605.01276v2` (Section 4 and Subsection 4.1, `main_rev.tex` lines 508–593), proved under
standard Lean axioms.

## Main declarations

* `factoredLowRankUpdate_eq`, `qrCoreCompression_eq`, `frobenius_norm_mul_orthonormalCols`,
  `rankSelection`, `rankSelection_le_min`, `rankSelection_eq_card_gt_of_antitone`,
  `rank_qr_truncatedSVD_le`, `frobenius_norm_qr_truncatedSVD_sq`, `residualLeftFactor`,
  `residualRightFactor`, `residualCoreMatrix`, `matrixResidual_factored_eq`,
  `rank_matrixResidual_factored_le`, `FactoredMatrix`, `factoredResidual`,
  `solveProjectedAlpha`, `solveProjectedBeta`, `SubspaceIterState`, `subspaceGCRStep`,
  `subspaceMRStep`, `SubspaceSolverOutput`, `runSubspaceGCR`, `runSubspaceMR`,
  `runSubspaceGCR_residual_le_of_halted`, `runSubspaceMR_residual_le_of_halted`,
  `runSubspaceGCR_residual_le_of_halted_zero`, `runSubspaceMR_residual_le_of_halted_zero`.
* `innerKroneckerMatrix`, `innerKroneckerMatrix_eq_gram`, `posSemidef_innerKroneckerMatrix`,
  `vec_projectedNormalOp_eq_innerKroneckerMatrix`, `projectedAlpha_iff_innerKroneckerMatrix`,
  `projectedBeta_iff_innerKroneckerMatrix`, `posDef_innerKroneckerMatrix`.

## Source correspondence

* `main_rev.tex`, Algorithm 1 `\label{alg:subspaceCR}` and Section 4
  `\label{sec:algos}` (lines 508–572), `\label{eq:rankselection}` (line 561): `FactoredMatrix`,
  `solveProjectedAlpha`, `solveProjectedBeta`, `subspaceGCRStep`, `subspaceMRStep`,
  `subspaceGCRStep_zero_beta_eq_mr`, `runSubspaceGCR`, `runSubspaceMR`,
  `runSubspaceGCR_residual_le_of_halted`, `runSubspaceMR_residual_le_of_halted`,
  `runSubspaceGCR_residual_le_of_halted_zero`, `runSubspaceMR_residual_le_of_halted_zero`,
  `factoredLowRankUpdate_eq`, `qrCoreCompression_eq`, `rankSelection`, `rankSelection_le_min`,
  `rankSelection_eq_card_gt_of_antitone`, `rank_qr_truncatedSVD_le`,
  `frobenius_norm_qr_truncatedSVD_sq`.
* `main_rev.tex`, Subsection 4.1 `\label{sec:alphabeta}`,
  `\label{eq:inner_matrix_alpha_beta}` (lines 574–593): `innerKroneckerMatrix`,
  `innerKroneckerMatrix_eq_gram`, `vec_projectedNormalOp_eq_innerKroneckerMatrix`,
  `projectedAlpha_iff_innerKroneckerMatrix`, `projectedBeta_iff_innerKroneckerMatrix`,
  `posSemidef_innerKroneckerMatrix`, `posDef_innerKroneckerMatrix`.

## Source notes

None in this module.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_01276

open Matrix
open scoped Kronecker Matrix.Norms.Frobenius InnerProductSpace

/-! ### 1. QR and truncated SVD low-rank compression -/

/-- Block-diagonal factored identity `[X_l, P_l] * blkdiag(τ, α) * [X_r, P_r]ᵀ =
X_l * τ * X_rᵀ + P_l * α * P_rᵀ`. -/
theorem factoredLowRankUpdate_eq {m n r_l r_r q_l q_r : Type*}
    [Fintype r_l] [Fintype r_r] [Fintype q_l] [Fintype q_r]
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ)
    (P_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ) :
    fromCols X_l P_l * fromBlocks τ 0 0 α * (fromCols X_r P_r)ᵀ =
      X_l * τ * X_rᵀ + P_l * α * P_rᵀ := by
  rw [fromCols_mul_fromBlocks, transpose_fromCols, fromCols_mul_fromRows]
  simp [Matrix.mul_assoc]

/-- QR core compression identity: if `[X_l, P_l] = Q_l * r_l` and `[X_r, P_r] = Q_r * r_r`, then
`Q_l * (r_l * blkdiag(τ, α) * r_rᵀ) * Q_rᵀ = X_l * τ * X_rᵀ + P_l * α * P_rᵀ`. -/
theorem qrCoreCompression_eq {m n a_l a_r q_l q_r k_l k_r : Type*}
    [Fintype a_l] [Fintype a_r] [Fintype q_l] [Fintype q_r] [Fintype k_l] [Fintype k_r]
    (X_l : Matrix m a_l ℝ) (τ : Matrix a_l a_r ℝ) (X_r : Matrix n a_r ℝ)
    (P_l : Matrix m q_l ℝ) (α : Matrix q_l q_r ℝ) (P_r : Matrix n q_r ℝ)
    (Q_l : Matrix m k_l ℝ) (r_l : Matrix k_l (a_l ⊕ q_l) ℝ)
    (Q_r : Matrix n k_r ℝ) (r_r : Matrix k_r (a_r ⊕ q_r) ℝ)
    (hQl : fromCols X_l P_l = Q_l * r_l) (hQr : fromCols X_r P_r = Q_r * r_r) :
    Q_l * (r_l * fromBlocks τ 0 0 α * r_rᵀ) * Q_rᵀ = X_l * τ * X_rᵀ + P_l * α * P_rᵀ := by
  calc Q_l * (r_l * fromBlocks τ 0 0 α * r_rᵀ) * Q_rᵀ
      = (Q_l * r_l) * fromBlocks τ 0 0 α * (Q_r * r_r)ᵀ := by
        simp only [transpose_mul, Matrix.mul_assoc]
    _ = X_l * τ * X_rᵀ + P_l * α * P_rᵀ := by rw [← hQl, ← hQr, factoredLowRankUpdate_eq]

/-- Two-sided orthonormal invariance of the Frobenius norm: when `Q_lᵀ * Q_l = 1` and
`Q_rᵀ * Q_r = 1`, `‖Q_l * M * Q_rᵀ‖ = ‖M‖`. -/
theorem frobenius_norm_mul_orthonormalCols {m n k_l k_r : Type*}
    [Fintype m] [Fintype n] [Fintype k_l] [Fintype k_r] [DecidableEq k_l] [DecidableEq k_r]
    {Q_l : Matrix m k_l ℝ} {Q_r : Matrix n k_r ℝ}
    (hQl : Q_lᵀ * Q_l = 1) (hQr : Q_rᵀ * Q_r = 1) (M : Matrix k_l k_r ℝ) :
    ‖Q_l * M * Q_rᵀ‖ = ‖M‖ := by
  have hsq : ‖Q_l * M * Q_rᵀ‖ ^ 2 = ‖M‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, frobenius_inner_twoSided_mul,
      show Q_lᵀ * (Q_l * M * Q_rᵀ) * Q_r = M by
        simp only [Matrix.mul_assoc]; rw [← Matrix.mul_assoc Q_lᵀ Q_l, hQl, Matrix.one_mul, hQr,
          Matrix.mul_one], real_inner_self_eq_norm_sq]
  nlinarith [norm_nonneg (Q_l * M * Q_rᵀ), norm_nonneg M]

/-- Rank-selection cutoff for a singular-value vector `σ : Fin d → ℝ` given maximum rank `maxrank`
and relative tolerance `toltrank`, choosing `min maxrank` and the smallest index maximizing `σ j`
among `{j | σ j / σ 0 ≤ toltrank}` when nonempty (and `min maxrank d` when empty). -/
def rankSelection {d : ℕ} (σ : Fin d → ℝ) (maxrank : ℕ) (toltrank : ℝ) : ℕ :=
  if hd : 0 < d then
    if 0 < σ ⟨0, hd⟩ then
      let T := Finset.univ.filter fun j : Fin d ↦ σ j / σ ⟨0, hd⟩ ≤ toltrank
      if hT : T.Nonempty then
        let T_max := T.filter fun j ↦ σ j = T.sup' hT σ
        have hTm : T_max.Nonempty := by
          obtain ⟨j, hjT, hjμ⟩ := Finset.exists_mem_eq_sup' hT σ
          exact ⟨j, Finset.mem_filter.mpr ⟨hjT, hjμ.symm⟩⟩
        min maxrank (T_max.min' hTm).val
      else min maxrank d
    else 0
  else 0

/-- The selected truncation rank is bounded above by `min maxrank d`. -/
theorem rankSelection_le_min {d : ℕ} (σ : Fin d → ℝ) (maxrank : ℕ) (toltrank : ℝ) :
    rankSelection σ maxrank toltrank ≤ min maxrank d := by
  dsimp only [rankSelection]; split_ifs
  · exact min_le_min_left maxrank (le_of_lt (Fin.is_lt _))
  · exact le_rfl
  all_goals exact Nat.zero_le _

/-- For an antitone singular-value vector `σ : Fin d → ℝ` with `0 < σ 0`, `rankSelection` equals
`min maxrank` of the count of indices `j` satisfying `toltrank < σ j / σ 0`. -/
theorem rankSelection_eq_card_gt_of_antitone {d : ℕ} {σ : Fin d → ℝ}
    (hd : 0 < d) (hσ₁ : 0 < σ ⟨0, hd⟩) (hAnti : Antitone σ) (maxrank : ℕ) (toltrank : ℝ) :
    rankSelection σ maxrank toltrank =
      min maxrank (Finset.univ.filter fun j : Fin d ↦ toltrank < σ j / σ ⟨0, hd⟩).card := by
  set σ₁ := σ ⟨0, hd⟩
  set T := Finset.univ.filter fun j : Fin d ↦ σ j / σ₁ ≤ toltrank
  set S_gt := Finset.univ.filter fun j : Fin d ↦ toltrank < σ j / σ₁
  have hσ₁' : 0 < σ ⟨0, hd⟩ := hσ₁
  simp only [rankSelection, hd, hσ₁', ↓reduceDIte, ↓reduceIte]
  split_ifs with hT
  · set j₀ := T.min' hT
    have hj₀T : j₀ ∈ T := Finset.min'_mem T hT
    have hj₀_le : ∀ j ∈ T, j₀ ≤ j := fun j hj ↦ Finset.min'_le T j hj
    have hsup : T.sup' hT σ = σ j₀ := le_antisymm
      (Finset.sup'_le hT σ fun j hj ↦ hAnti (hj₀_le j hj)) (Finset.le_sup' σ hj₀T)
    set T_max := T.filter fun j ↦ σ j = T.sup' hT σ
    have hTm : T_max.Nonempty := ⟨j₀, Finset.mem_filter.mpr ⟨hj₀T, hsup.symm⟩⟩
    have hmin_eq : T_max.min' hTm = j₀ := le_antisymm
      (Finset.min'_le T_max j₀ (Finset.mem_filter.mpr ⟨hj₀T, hsup.symm⟩))
      (hj₀_le _ (Finset.mem_filter.mp (Finset.min'_mem T_max hTm)).1)
    have hS_eq : S_gt = Finset.Iio j₀ := by
      ext i; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_Iio]
      exact ⟨fun hgt ↦ lt_of_not_ge fun hge ↦ not_le_of_gt hgt
        ((div_le_div_of_nonneg_right (hAnti hge) hσ₁.le).trans (Finset.mem_filter.mp hj₀T).2),
        fun hlt ↦ lt_of_not_ge fun hle ↦ not_le_of_gt hlt
          (hj₀_le i (Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩))⟩
    rw [hmin_eq, hS_eq, Fin.card_Iio]
  · rw [show S_gt = Finset.univ from by
      ext i; simp only [S_gt, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      exact lt_of_not_ge fun hle ↦ hT ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ i, hle⟩⟩,
      Finset.card_fin]

/-- Matrix rank of the QR and truncated SVD update `Q_l * (τ_next.truncatedSVD ι) * Q_rᵀ` is at
most `ι`. -/
theorem rank_qr_truncatedSVD_le {m n k_l k_r : Type*}
    [Fintype n] [Fintype k_l] [Fintype k_r] [DecidableEq k_r]
    (Q_l : Matrix m k_l ℝ) (τ_next : Matrix k_l k_r ℝ) (Q_r : Matrix n k_r ℝ) (ι : ℕ) :
    (Q_l * τ_next.truncatedSVD ι * Q_rᵀ).rank ≤ ι :=
  ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_right _ _)).trans
    (τ_next.rank_truncatedSVD_le ι)

/-- Under orthonormal QR factors `Q_lᵀ * Q_l = 1` and `Q_rᵀ * Q_r = 1`, truncating `τ_next` to
`τ_next.truncatedSVD ι` preserves the exact squared Frobenius error, equal to the tail sum of
squared singular values. -/
theorem frobenius_norm_qr_truncatedSVD_sq {m n k_l k_r : Type*}
    [Fintype m] [Fintype n] [Fintype k_l] [Fintype k_r] [DecidableEq k_l] [DecidableEq k_r]
    {Q_l : Matrix m k_l ℝ} {Q_r : Matrix n k_r ℝ}
    (hQl : Q_lᵀ * Q_l = 1) (hQr : Q_rᵀ * Q_r = 1) (τ_next : Matrix k_l k_r ℝ) (ι : ℕ) :
    ‖Q_l * τ_next * Q_rᵀ - Q_l * τ_next.truncatedSVD ι * Q_rᵀ‖ ^ 2 =
      ‖τ_next - τ_next.truncatedSVD ι‖ ^ 2 ∧
      ‖τ_next - τ_next.truncatedSVD ι‖ ^ 2 =
        ∑ j ∈ Finset.univ.filter
            (fun j : Fin (min (Fintype.card k_r) (Fintype.card k_l)) ↦ ι ≤ (j : ℕ)),
          ((toEuclideanLin τ_next).singularValues j) ^ 2 := by
  have hdiff : Q_l * τ_next * Q_rᵀ - Q_l * τ_next.truncatedSVD ι * Q_rᵀ =
      Q_l * (τ_next - τ_next.truncatedSVD ι) * Q_rᵀ := by rw [Matrix.mul_sub, Matrix.sub_mul]
  rw [hdiff, frobenius_norm_mul_orthonormalCols hQl hQr]
  exact ⟨rfl, τ_next.frobenius_norm_sub_truncatedSVD_sq ι⟩

/-! ### 2. Factored residual representation and bounded-iteration subspace solvers -/

/-- Left factor `[C, A_⋆ • X_l]` of the factored multiterm residual matrix. -/
def residualLeftFactor {ι m q r_l : Type*} [Fintype m]
    (A : ι → Matrix m m ℝ) (C : Matrix m q ℝ) (X_l : Matrix m r_l ℝ) :
    Matrix m (q ⊕ (ι × r_l)) ℝ :=
  fromCols C (blockRowAction A X_l)

theorem residualLeftFactor_def {ι m q r_l : Type*} [Fintype m]
    (A : ι → Matrix m m ℝ) (C : Matrix m q ℝ) (X_l : Matrix m r_l ℝ) :
    residualLeftFactor A C X_l = fromCols C (blockRowAction A X_l) := by rfl

/-- Right factor `[D, B_⋆ᵀ • X_r]` of the factored multiterm residual matrix. -/
def residualRightFactor {ι n q r_r : Type*} [Fintype n]
    (B : ι → Matrix n n ℝ) (D : Matrix n q ℝ) (X_r : Matrix n r_r ℝ) :
    Matrix n (q ⊕ (ι × r_r)) ℝ :=
  fromCols D (blockRowTransposeAction B X_r)

theorem residualRightFactor_def {ι n q r_r : Type*} [Fintype n]
    (B : ι → Matrix n n ℝ) (D : Matrix n q ℝ) (X_r : Matrix n r_r ℝ) :
    residualRightFactor B D X_r = fromCols D (blockRowTransposeAction B X_r) := by rfl

/-- Core block-diagonal matrix `blkdiag(I_q, -I_p ⊗ τ)` of the factored multiterm residual. -/
def residualCoreMatrix (q ι : Type*) {r_l r_r : Type*} [DecidableEq q] [DecidableEq ι]
    (τ : Matrix r_l r_r ℝ) : Matrix (q ⊕ (ι × r_l)) (q ⊕ (ι × r_r)) ℝ :=
  fromBlocks (1 : Matrix q q ℝ) 0 0 (-((1 : Matrix ι ι ℝ) ⊗ₖ τ))

theorem residualCoreMatrix_def (q ι : Type*) {r_l r_r : Type*} [DecidableEq q] [DecidableEq ι]
    (τ : Matrix r_l r_r ℝ) :
    residualCoreMatrix q ι τ = fromBlocks (1 : Matrix q q ℝ) 0 0 (-((1 : Matrix ι ι ℝ) ⊗ₖ τ)) := by
  rfl

private lemma blockRowAction_mul_one_kronecker {ι m r_l r_r : Type*}
    [Fintype ι] [Fintype m] [Fintype r_l] [DecidableEq ι]
    (A : ι → Matrix m m ℝ) (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) :
    blockRowAction A X_l * ((1 : Matrix ι ι ℝ) ⊗ₖ τ) =
      Matrix.of fun u (jb : ι × r_r) ↦ (A jb.1 * X_l * τ) u jb.2 := by
  ext u ⟨j, b⟩
  simp only [Matrix.mul_apply, blockRowAction_apply, kroneckerMap_apply, Matrix.one_apply,
    Matrix.of_apply, Fintype.sum_prod_type]
  rw [Finset.sum_eq_single j]
  · simp
  · intro i _ hij; simp [hij]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Exact factored representation of the multiterm residual matrix:
`R(X_l * τ * X_rᵀ) = [C, A_⋆ • X_l] * blkdiag(I_q, -I_p ⊗ τ) * [D, B_⋆ᵀ • X_r]ᵀ`. -/
theorem matrixResidual_factored_eq {ι m n q r_l r_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r_l] [Fintype r_r]
    [DecidableEq q] [DecidableEq ι]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r_l ℝ) (τ : Matrix r_l r_r ℝ) (X_r : Matrix n r_r ℝ) :
    matrixResidual A B C D (X_l * τ * X_rᵀ) =
      residualLeftFactor A C X_l * residualCoreMatrix q ι τ *
        (residualRightFactor B D X_r)ᵀ := by
  rw [residualLeftFactor, residualRightFactor, residualCoreMatrix, factoredLowRankUpdate_eq,
    Matrix.mul_one, Matrix.mul_neg, Matrix.neg_mul, ← sub_eq_add_neg,
    blockRowAction_mul_one_kronecker, matrixResidual_def]
  congr 1
  ext u v
  rw [multitermSylvesterMap_apply, Matrix.sum_apply, Matrix.mul_apply, Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hterm : (A i * (X_l * τ * X_rᵀ) * B i) u v = ((A i * X_l * τ) * ((B i)ᵀ * X_r)ᵀ) u v := by
    simp only [transpose_mul, transpose_transpose, Matrix.mul_assoc]
  rw [hterm, Matrix.mul_apply]
  exact Finset.sum_congr rfl fun b _ ↦ by simp [blockRowTransposeAction_apply]

/-- Column-space rank bound for the factored residual and its left and right factors: each rank is
at most `|q| + |ι| * |r|`. -/
theorem rank_matrixResidual_factored_le {ι m n q r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_l : Matrix m r ℝ) (τ : Matrix r r ℝ) (X_r : Matrix n r ℝ) :
    (residualLeftFactor A C X_l).rank ≤ Fintype.card q + Fintype.card ι * Fintype.card r ∧
      (residualRightFactor B D X_r).rank ≤ Fintype.card q + Fintype.card ι * Fintype.card r ∧
      (matrixResidual A B C D (X_l * τ * X_rᵀ)).rank ≤
        Fintype.card q + Fintype.card ι * Fintype.card r := by
  classical
  have hcard : Fintype.card (q ⊕ (ι × r)) = Fintype.card q + Fintype.card ι * Fintype.card r := by
    rw [Fintype.card_sum, Fintype.card_prod]
  have hL := hcard ▸ Matrix.rank_le_card_width (residualLeftFactor A C X_l)
  have hR := hcard ▸ Matrix.rank_le_card_width (residualRightFactor B D X_r)
  refine ⟨hL, hR, ?_⟩
  rw [matrixResidual_factored_eq]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans hL

/-- Three-factor low-rank representation `left * core * rightᵀ` of an `m × n` real matrix. -/
structure FactoredMatrix (m n : Type*) where
  /-- Column count of the left factor. -/
  r_l : ℕ
  /-- Column count of the right factor. -/
  r_r : ℕ
  /-- Left factor `V^{(l)} : Matrix m (Fin r_l) ℝ`. -/
  left : Matrix m (Fin r_l) ℝ
  /-- Core matrix `ν : Matrix (Fin r_l) (Fin r_r) ℝ`. -/
  core : Matrix (Fin r_l) (Fin r_r) ℝ
  /-- Right factor `V^{(r)} : Matrix n (Fin r_r) ℝ`. -/
  right : Matrix n (Fin r_r) ℝ

/-- Dense matrix `F.left * F.core * F.rightᵀ` represented by `F : FactoredMatrix m n`. -/
def FactoredMatrix.eval {m n : Type*} (F : FactoredMatrix m n) : Matrix m n ℝ :=
  F.left * F.core * F.rightᵀ

/-- Simplification rule for evaluating an explicit `FactoredMatrix`. -/
@[simp]
theorem FactoredMatrix.eval_mk {m n : Type*} (r_l r_r : ℕ)
    (L : Matrix m (Fin r_l) ℝ) (C : Matrix (Fin r_l) (Fin r_r) ℝ) (R : Matrix n (Fin r_r) ℝ) :
    (FactoredMatrix.mk r_l r_r L C R).eval = L * C * Rᵀ := by rfl

/-- Factored low-rank addition updating `F` by `V_l * α * V_rᵀ` without forming dense matrices. -/
def FactoredMatrix.addLowRank {m n : Type*} (F : FactoredMatrix m n) {q_l q_r : ℕ}
    (V_l : Matrix m (Fin q_l) ℝ) (α : Matrix (Fin q_l) (Fin q_r) ℝ)
    (V_r : Matrix n (Fin q_r) ℝ) : FactoredMatrix m n :=
  ⟨F.r_l + q_l, F.r_r + q_r,
    (fromCols F.left V_l).submatrix id finSumFinEquiv.symm,
    (fromBlocks F.core 0 0 α).submatrix finSumFinEquiv.symm finSumFinEquiv.symm,
    (fromCols F.right V_r).submatrix id finSumFinEquiv.symm⟩

/-- Evaluating `F.addLowRank V_l α V_r` yields `lowRankUpdate F.eval V_l α V_r`. -/
@[simp]
theorem FactoredMatrix.eval_addLowRank {m n : Type*} (F : FactoredMatrix m n) {q_l q_r : ℕ}
    (V_l : Matrix m (Fin q_l) ℝ) (α : Matrix (Fin q_l) (Fin q_r) ℝ)
    (V_r : Matrix n (Fin q_r) ℝ) :
    (F.addLowRank V_l α V_r).eval = lowRankUpdate F.eval V_l α V_r := by
  dsimp only [FactoredMatrix.addLowRank, FactoredMatrix.eval]
  rw [transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    submatrix_id_id, factoredLowRankUpdate_eq, lowRankUpdate_def]

/-- Factored residual `C * Dᵀ - L(F.eval)` built directly from the block-diagonal residual
factorization without forming dense `m × n` iterates. -/
def factoredResidual {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ) (F : FactoredMatrix m n) :
    FactoredMatrix m n :=
  let e_l : Fin q ⊕ (Fin p × Fin F.r_l) ≃ Fin (q + p * F.r_l) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  let e_r : Fin q ⊕ (Fin p × Fin F.r_r) ≃ Fin (q + p * F.r_r) :=
    (Equiv.sumCongr (Equiv.refl _) finProdFinEquiv).trans finSumFinEquiv
  ⟨q + p * F.r_l, q + p * F.r_r,
    (residualLeftFactor A C F.left).submatrix id e_l.symm,
    (residualCoreMatrix (Fin q) (Fin p) F.core).submatrix e_l.symm e_r.symm,
    (residualRightFactor B D F.right).submatrix id e_r.symm⟩

/-- Evaluating `factoredResidual A B C D F` produces `matrixResidual A B C D F.eval`. -/
@[simp]
theorem eval_factoredResidual {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ) (F : FactoredMatrix m n) :
    (factoredResidual A B C D F).eval = matrixResidual A B C D F.eval := by
  dsimp only [factoredResidual, FactoredMatrix.eval]
  rw [transpose_submatrix, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    submatrix_id_id, ← matrixResidual_factored_eq]

/-- Canonical minimum-norm solver for the projected `α_k` normal equation via the Moore-Penrose
pseudoinverse. -/
def solveProjectedAlpha {ι m n q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) : Matrix q_l q_r ℝ :=
  (vecLinearEquiv ℝ q_l q_r).symm
    ((multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l)).pinv *ᵥ R.vec)

/-- For all `A, B, R, V_l, V_r`, `solveProjectedAlpha` satisfies the projected normal equation for
`α_k`. -/
theorem projectedNormalOp_solveProjectedAlpha {ι m n q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    projectedNormalOp A B V_l V_r (solveProjectedAlpha A B R V_l V_r) =
      projectedAlphaRHS A B R V_l V_r := by
  classical
  let M := multitermSylvesterKronecker A B * (V_r ⊗ₖ V_l)
  let b : EuclideanSpace ℝ (n × m) := WithLp.toLp 2 R.vec
  have hls : M.IsLeastSquaresSol b (M.pinv.toEuclideanLin b) := M.isLeastSquaresSol_pinv b
  rw [Matrix.isLeastSquaresSol_iff_normal_mulVec, conjTranspose_eq_transpose_of_trivial] at hls
  rw [← vec_inj, vec_projectedNormalOp, vec_projectedAlphaRHS]
  have hvec : (solveProjectedAlpha A B R V_l V_r).vec = M.pinv *ᵥ R.vec := by
    simpa only [solveProjectedAlpha, coe_vecLinearEquiv] using
      (vecLinearEquiv ℝ q_l q_r).apply_symm_apply (M.pinv *ᵥ R.vec)
  have hlp : (M.pinv.toEuclideanLin b).ofLp = M.pinv *ᵥ R.vec := by
    simp [Matrix.toEuclideanLin, Matrix.toLpLin_apply, b]
  rw [hvec, ← hlp]
  exact hls

/-- Canonical minimum-norm solver for the projected `β_k` normal equation. -/
def solveProjectedBeta {ι m n q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) : Matrix q_l q_r ℝ :=
  -solveProjectedAlpha A B (multitermSylvesterMap A B R_next) V_l V_r

/-- For all `A, B, R_next, V_l, V_r`, `solveProjectedBeta` satisfies the projected normal equation
for `β_k`. -/
theorem projectedNormalOp_solveProjectedBeta {ι m n q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (V_l : Matrix m q_l ℝ) (V_r : Matrix n q_r ℝ) :
    projectedNormalOp A B V_l V_r (solveProjectedBeta A B R_next V_l V_r) =
      projectedBetaRHS A B R_next V_l V_r := by
  rw [solveProjectedBeta, map_neg, projectedNormalOp_solveProjectedAlpha, projectedBetaRHS_def,
    projectedAlphaRHS_def]

/-- Matrix iterate triple `(X_k, R_k, P_k)` for subspace short-recurrence solvers. -/
structure SubspaceIterState (m n : Type*) where
  /-- Approximate solution `X_k`. -/
  X : Matrix m n ℝ
  /-- Residual matrix `R_k`. -/
  R : Matrix m n ℝ
  /-- Search direction matrix `P_k`. -/
  P : Matrix m n ℝ

/-- One step of Subspace Generalized Conjugate Residual (`SS-GCR(1)`) updating `(X_k, R_k, P_k)`. -/
def subspaceGCRStep {ι m n q q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_k : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ)
    (α_k β_k : Matrix q_l q_r ℝ) : SubspaceIterState m n :=
  let X_next := lowRankUpdate X_k P_l α_k P_r
  let R_next := matrixResidual A B C D X_next
  ⟨X_next, R_next, lowRankUpdate R_next P_l β_k P_r⟩

/-- One step of Subspace Minimal Residual (`SS-MR`), setting `P_{k+1} = R_{k+1}`. -/
def subspaceMRStep {ι m n q q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_k : Matrix m n ℝ) (R_l : Matrix m q_l ℝ) (R_r : Matrix n q_r ℝ)
    (α_k : Matrix q_l q_r ℝ) : SubspaceIterState m n :=
  let X_next := lowRankUpdate X_k R_l α_k R_r
  let R_next := matrixResidual A B C D X_next
  ⟨X_next, R_next, R_next⟩

/-- Setting `β_k = 0` (`P_{k+1} = R_{k+1}`) reduces `subspaceGCRStep` identically to
`subspaceMRStep`. -/
@[simp]
theorem subspaceGCRStep_zero_beta_eq_mr {ι m n q q_l q_r : Type*}
    [Fintype ι] [Fintype m] [Fintype n] [Fintype q] [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ) (C : Matrix m q ℝ) (D : Matrix n q ℝ)
    (X_k : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ)
    (α_k : Matrix q_l q_r ℝ) :
    subspaceGCRStep A B C D X_k P_l P_r α_k 0 = subspaceMRStep A B C D X_k P_l P_r α_k := by
  simp [subspaceGCRStep, subspaceMRStep]

/-- Output of the bounded-iteration factored `SS-GCR(1)` or `SS-MR` solver loop. -/
structure SubspaceSolverOutput (m n : Type*) where
  /-- Returned factored approximate solution. -/
  sol : FactoredMatrix m n
  /-- Flag indicating whether the relative residual stopping criterion was met. -/
  halted : Bool
  /-- Number of loop iterations executed. -/
  iters : ℕ

private def runSubspaceLoop {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n] (useBeta : Bool)
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ) (r0Norm tol : ℝ) :
    ℕ → FactoredMatrix m n → FactoredMatrix m n → FactoredMatrix m n → ℕ →
      SubspaceSolverOutput m n
  | 0, X_k, _, _, done => ⟨X_k, false, done⟩
  | rem + 1, X_k, R_k, P_k, done =>
    let α_k := solveProjectedAlpha A B R_k.eval P_k.left P_k.right
    let X_next := X_k.addLowRank P_k.left α_k P_k.right
    let R_next := factoredResidual A B C D X_next
    if ‖R_next.eval‖ ≤ r0Norm * tol then ⟨X_next, true, done + 1⟩
    else
      let P_next :=
        if useBeta then
          R_next.addLowRank P_k.left (solveProjectedBeta A B R_next.eval P_k.left P_k.right)
            P_k.right
        else R_next
      runSubspaceLoop useBeta A B C D r0Norm tol rem X_next R_next P_next (done + 1)

private lemma runSubspaceLoop_halted_spec {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (useBeta : Bool) (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ) (r0Norm tol : ℝ) :
    ∀ (rem : ℕ) (X_k R_k P_k : FactoredMatrix m n) (done : ℕ),
      ((runSubspaceLoop useBeta A B C D r0Norm tol rem X_k R_k P_k done).halted = true →
        ‖matrixResidual A B C D
          (runSubspaceLoop useBeta A B C D r0Norm tol rem X_k R_k P_k done).sol.eval‖ ≤
          r0Norm * tol) ∧
      (runSubspaceLoop useBeta A B C D r0Norm tol rem X_k R_k P_k done).iters ≤ done + rem
  | 0, _, _, _, done => ⟨by simp [runSubspaceLoop], by simp [runSubspaceLoop]⟩
  | rem + 1, X_k, R_k, P_k, done => by
    unfold runSubspaceLoop; dsimp only; split_ifs with hstop
    · exact ⟨fun _ ↦ by simpa only [eval_factoredResidual] using hstop, by dsimp only; omega⟩
    all_goals
      obtain ⟨ih1, ih2⟩ :=
        runSubspaceLoop_halted_spec useBeta A B C D r0Norm tol rem _ _ _ (done + 1)
      exact ⟨ih1, by omega⟩

/-- Factored `SS-GCR(1)` solver running for `k = 0, …, maxit` (`maxit + 1` steps) from initial
factored iterate `X₀` with stopping threshold `‖R₀‖_F * tol`, where `R₀ = C * Dᵀ - L(X₀)`. -/
def runSubspaceGCR {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    (X₀ : FactoredMatrix m n) (maxit : ℕ) (tol : ℝ) : SubspaceSolverOutput m n :=
  let R₀ := factoredResidual A B C D X₀
  runSubspaceLoop true A B C D ‖R₀.eval‖ tol (maxit + 1) X₀ R₀ R₀ 0

/-- Factored `SS-MR` solver running for `k = 0, …, maxit` (`maxit + 1` steps) with `P_k = R_k`
and stopping threshold `‖R₀‖_F * tol`, where `R₀ = C * Dᵀ - L(X₀)`. -/
def runSubspaceMR {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    (X₀ : FactoredMatrix m n) (maxit : ℕ) (tol : ℝ) : SubspaceSolverOutput m n :=
  let R₀ := factoredResidual A B C D X₀
  runSubspaceLoop false A B C D ‖R₀.eval‖ tol (maxit + 1) X₀ R₀ R₀ 0

/-- Whenever `runSubspaceGCR` halts via the stopping test (`halted = true`), the returned factored
solution satisfies `‖C * Dᵀ - L(X_out)‖_F ≤ ‖R₀‖_F * tol`, with `iters ≤ maxit + 1`. -/
theorem runSubspaceGCR_residual_le_of_halted {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    (X₀ : FactoredMatrix m n) (maxit : ℕ) (tol : ℝ) :
    ((runSubspaceGCR A B C D X₀ maxit tol).halted = true →
      ‖matrixResidual A B C D (runSubspaceGCR A B C D X₀ maxit tol).sol.eval‖ ≤
        ‖matrixResidual A B C D X₀.eval‖ * tol) ∧
      (runSubspaceGCR A B C D X₀ maxit tol).iters ≤ maxit + 1 := by
  simpa [runSubspaceGCR] using runSubspaceLoop_halted_spec true A B C D
    ‖(factoredResidual A B C D X₀).eval‖ tol (maxit + 1) X₀
    (factoredResidual A B C D X₀) (factoredResidual A B C D X₀) 0

/-- Whenever `runSubspaceMR` halts via the stopping test (`halted = true`), the returned factored
solution satisfies `‖C * Dᵀ - L(X_out)‖_F ≤ ‖R₀‖_F * tol`, with `iters ≤ maxit + 1`. -/
theorem runSubspaceMR_residual_le_of_halted {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    (X₀ : FactoredMatrix m n) (maxit : ℕ) (tol : ℝ) :
    ((runSubspaceMR A B C D X₀ maxit tol).halted = true →
      ‖matrixResidual A B C D (runSubspaceMR A B C D X₀ maxit tol).sol.eval‖ ≤
        ‖matrixResidual A B C D X₀.eval‖ * tol) ∧
      (runSubspaceMR A B C D X₀ maxit tol).iters ≤ maxit + 1 := by
  simpa [runSubspaceMR] using runSubspaceLoop_halted_spec false A B C D
    ‖(factoredResidual A B C D X₀).eval‖ tol (maxit + 1) X₀
    (factoredResidual A B C D X₀) (factoredResidual A B C D X₀) 0

/-- For zero initial guess `X₀.eval = 0`, `‖R₀‖_F = ‖C * Dᵀ‖_F`, so a halted `runSubspaceGCR`
iterate satisfies `‖C * Dᵀ - L(X_out)‖_F ≤ ‖C * Dᵀ‖_F * tol`. -/
theorem runSubspaceGCR_residual_le_of_halted_zero {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    {X₀ : FactoredMatrix m n} (hX₀ : X₀.eval = 0) (maxit : ℕ) (tol : ℝ) :
    ((runSubspaceGCR A B C D X₀ maxit tol).halted = true →
      ‖matrixResidual A B C D (runSubspaceGCR A B C D X₀ maxit tol).sol.eval‖ ≤
        ‖C * Dᵀ‖ * tol) ∧
      (runSubspaceGCR A B C D X₀ maxit tol).iters ≤ maxit + 1 := by
  simpa [hX₀, matrixResidual_def] using runSubspaceGCR_residual_le_of_halted A B C D X₀ maxit tol

/-- For zero initial guess `X₀.eval = 0`, `‖R₀‖_F = ‖C * Dᵀ‖_F`, so a halted `runSubspaceMR`
iterate satisfies `‖C * Dᵀ - L(X_out)‖_F ≤ ‖C * Dᵀ‖_F * tol`. -/
theorem runSubspaceMR_residual_le_of_halted_zero {p q : ℕ} {m n : Type*} [Fintype m] [Fintype n]
    (A : Fin p → Matrix m m ℝ) (B : Fin p → Matrix n n ℝ)
    (C : Matrix m (Fin q) ℝ) (D : Matrix n (Fin q) ℝ)
    {X₀ : FactoredMatrix m n} (hX₀ : X₀.eval = 0) (maxit : ℕ) (tol : ℝ) :
    ((runSubspaceMR A B C D X₀ maxit tol).halted = true →
      ‖matrixResidual A B C D (runSubspaceMR A B C D X₀ maxit tol).sol.eval‖ ≤
        ‖C * Dᵀ‖ * tol) ∧
      (runSubspaceMR A B C D X₀ maxit tol).iters ≤ maxit + 1 := by
  simpa [hX₀, matrixResidual_def] using runSubspaceMR_residual_le_of_halted A B C D X₀ maxit tol

/-! ### 3. Inner Kronecker matrix `\mathfrak{T}` for computing `α_k` and `β_k` -/

section InnerKroneckerMatrix

variable {ι m n q_l q_r : Type*} [Fintype ι] [Fintype m] [Fintype n]

/-- The `p^2`-term inner Kronecker coefficient matrix
`\mathfrak{T} = ∑ i, ∑ j, (P_rᵀ * B i * (B j)ᵀ * P_r) ⊗ₖ (P_lᵀ * (A i)ᵀ * A j * P_l)`. -/
def innerKroneckerMatrix (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) : Matrix (q_r × q_l) (q_r × q_l) ℝ :=
  ∑ i, ∑ j, (P_rᵀ * B i * (B j)ᵀ * P_r) ⊗ₖ (P_lᵀ * (A i)ᵀ * A j * P_l)

/-- Definitional formula for `innerKroneckerMatrix`. -/
theorem innerKroneckerMatrix_def (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) :
    innerKroneckerMatrix A B P_l P_r =
      ∑ i, ∑ j, (P_rᵀ * B i * (B j)ᵀ * P_r) ⊗ₖ (P_lᵀ * (A i)ᵀ * A j * P_l) := by rfl

/-- Exact Gram factorization `\mathfrak{T} = (A_kron * (P_r ⊗ₖ P_l))ᵀ * (A_kron * (P_r ⊗ₖ P_l))`. -/
theorem innerKroneckerMatrix_eq_gram (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) :
    innerKroneckerMatrix A B P_l P_r =
      (multitermSylvesterKronecker A B * (P_r ⊗ₖ P_l))ᵀ *
        (multitermSylvesterKronecker A B * (P_r ⊗ₖ P_l)) := by
  have hmul : multitermSylvesterKronecker A B * (P_r ⊗ₖ P_l) =
      ∑ i, ((B i)ᵀ * P_r) ⊗ₖ (A i * P_l) := by
    rw [multitermSylvesterKronecker_def, Matrix.sum_mul]
    exact Finset.sum_congr rfl fun i _ ↦ (Matrix.mul_kronecker_mul (B i)ᵀ P_r (A i) P_l).symm
  rw [hmul, Matrix.transpose_sum, Matrix.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Matrix.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [transpose_kronecker, transpose_mul, transpose_transpose, transpose_mul,
    ← Matrix.mul_kronecker_mul]
  simp only [Matrix.mul_assoc]

/-- The inner Kronecker matrix `innerKroneckerMatrix A B P_l P_r` is unconditionally positive
semidefinite. -/
theorem posSemidef_innerKroneckerMatrix
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) :
    (innerKroneckerMatrix A B P_l P_r).PosSemidef := by
  rw [innerKroneckerMatrix_eq_gram, ← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_conjTranspose_mul_self _

/-- Vectorizing `projectedNormalOp A B P_l P_r α` applies `innerKroneckerMatrix A B P_l P_r` to
`α.vec`. -/
theorem vec_projectedNormalOp_eq_innerKroneckerMatrix [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    (projectedNormalOp A B P_l P_r α).vec = innerKroneckerMatrix A B P_l P_r *ᵥ α.vec := by
  rw [vec_projectedNormalOp, ← innerKroneckerMatrix_eq_gram]

/-- Equivalence between the reduced matrix equation for `α_k` and the vectorized linear system with
coefficient matrix `innerKroneckerMatrix A B P_l P_r`. -/
theorem projectedAlpha_iff_innerKroneckerMatrix [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (α : Matrix q_l q_r ℝ) :
    projectedNormalOp A B P_l P_r α = projectedAlphaRHS A B R P_l P_r ↔
      innerKroneckerMatrix A B P_l P_r *ᵥ α.vec = (projectedAlphaRHS A B R P_l P_r).vec := by
  rw [← vec_inj, vec_projectedNormalOp_eq_innerKroneckerMatrix]

/-- Equivalence between the reduced matrix equation for `β_k` and the vectorized linear system with
the same coefficient matrix `innerKroneckerMatrix A B P_l P_r`. -/
theorem projectedBeta_iff_innerKroneckerMatrix [Fintype q_l] [Fintype q_r]
    (A : ι → Matrix m m ℝ) (B : ι → Matrix n n ℝ)
    (R_next : Matrix m n ℝ) (P_l : Matrix m q_l ℝ) (P_r : Matrix n q_r ℝ) (β : Matrix q_l q_r ℝ) :
    projectedNormalOp A B P_l P_r β = projectedBetaRHS A B R_next P_l P_r ↔
      innerKroneckerMatrix A B P_l P_r *ᵥ β.vec = (projectedBetaRHS A B R_next P_l P_r).vec := by
  rw [← vec_inj, vec_projectedNormalOp_eq_innerKroneckerMatrix]

/-- When `multitermSylvesterMap A B` is injective and `P_l`, `P_r` have full column rank, the inner
Kronecker matrix `innerKroneckerMatrix A B P_l P_r` is symmetric positive definite. -/
theorem posDef_innerKroneckerMatrix [Fintype q_l] [Fintype q_r]
    {A : ι → Matrix m m ℝ} {B : ι → Matrix n n ℝ} {P_l : Matrix m q_l ℝ} {P_r : Matrix n q_r ℝ}
    (hL : Function.Injective (multitermSylvesterMap A B))
    (hPl : Function.Injective P_l.mulVec) (hPr : Function.Injective P_r.mulVec) :
    (innerKroneckerMatrix A B P_l P_r).PosDef := by
  rw [innerKroneckerMatrix_eq_gram, ← conjTranspose_eq_transpose_of_trivial]
  refine Matrix.PosDef.conjTranspose_mul_self _ fun v u hvu ↦ ?_
  let α : Matrix q_l q_r ℝ := (vecLinearEquiv ℝ q_l q_r).symm (v - u)
  have hα : α.vec = v - u := by
    simpa only [coe_vecLinearEquiv] using (vecLinearEquiv ℝ q_l q_r).apply_symm_apply (v - u)
  have hLα : multitermSylvesterMap A B (P_l * α * P_rᵀ) = 0 := vec_inj.mp <| by
    rw [vec_multitermSylvesterMap, vec_mul_transpose_eq_kronecker_mulVec,
      mulVec_mulVec α.vec (multitermSylvesterKronecker A B) (P_r ⊗ₖ P_l), hα, mulVec_sub, hvu,
      sub_self, vec_zero]
  have hα0 : α = 0 := twoSidedMul_injective hPl hPr <| by
    dsimp only; rw [Matrix.mul_zero, Matrix.zero_mul]; exact hL (hLα.trans (map_zero _).symm)
  exact sub_eq_zero.mp (by rw [← hα, hα0, vec_zero])

end InnerKroneckerMatrix

end Papers.arxiv_2605_01276
