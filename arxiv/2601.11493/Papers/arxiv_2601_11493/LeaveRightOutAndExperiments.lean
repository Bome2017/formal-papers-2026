module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Lorenzo Lazzarino, Katherine J. Pearce,
   Nathaniel Pritchard, "Efficient error estimators for Generalized Nyström", arXiv:2601.11493,
   https://arxiv.org/abs/2601.11493. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
public import Papers.arxiv_2601_11493.Preliminaries

import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues

/-!
# Leave-Right-Out Formulas and Numerical Experiments for Generalized Nyström

This module formalizes Section 3.2 (The LRO formula) and Section 4 (Numerical Experiments) of
Lazzarino, Pearce, and Pritchard, *Efficient error estimators for Generalized Nyström*
(`arXiv:2601.11493v1`), inside `namespace Papers.arxiv_2601_11493`:

1. **Leave-Right-Out (LRO) Frobenius formula and rank-one downdates**: Frobenius-norm fast LRO
   estimator (`fastLROFrob`), identification with `Matrix.fastLRO` (`fastLRO_eq_fastLROFrob`) and
   `Matrix.naiveLRO` (`naiveLRO_eq_fastLROFrob`), full-column-rank row-dimension bound
   (`le_card_rows_of_mulVec_injective`), rank-one Gram inverse and pseudoinverse downdates
   (`gram_inv_sub_rankOne_eq_dropCol_gram_inv`, `pinv_sub_rankOne_eq_dropCol_pinv`), rank-one
   leave-one-column-out generalized Nyström update (`genNystromLeaveCol_eq_sub_rankOne`), and
   single-column residual norm identity (`norm_sq_sub_genNystromLeaveCol_mulVec`).
2. **Numerical Experiment 1 — Exponentially decaying singular values**: `expDecaySingularValue`,
   `expDecayMatrix`, strict positivity, strict antitonicity, constant geometric ratio, exact
   singular-value identification (`singularValues_expDecayMatrix`), squared Frobenius norm
   (`frobenius_norm_sq_expDecayMatrix`), and a discrepant `4 × 4` orthogonal SVD witness
   (`exists_expDecay_discrepant_lro_witness_fin_four`).
3. **Numerical Experiment 2 — Chan matrix**: `chanMatrix`, `chanMatrixInv`, upper triangularity,
   unit determinant, explicit inverse (`inv_chanMatrix`), squared Frobenius norm
   (`frobenius_norm_sq_chanMatrix`), zero off-diagonal inverse entry on coordinate sketches
   (`chanMatrix_identity_sketch_inv_lower_zero`), and a discrepant `4 × 4` witness
   (`exists_chanMatrix_discrepant_lro_witness_fin_four`).
4. **Numerical Experiment 3 — 2D advection-diffusion discretization**: `advectionDiffusion1D`,
   `advectionDiffusion2D`, adjoint transpose relation (`transpose_advectionDiffusion1D`,
   `transpose_advectionDiffusion2D`), non-symmetry for nonzero velocity
   (`not_isSymm_advectionDiffusion1D`, `not_isSymm_advectionDiffusion2D`), strict quadratic-form
   positivity and invertibility (`dotProduct_advectionDiffusion1D_mulVec_pos`,
   `dotProduct_advectionDiffusion2D_mulVec_pos`, `isUnit_advectionDiffusion2D`), positive
   definiteness of the pure-diffusion symmetric part (`posDef_symmPart_advectionDiffusion2D`), and
   a concrete `2 × 2` grid LRO witness (`exists_advectionDiffusion2D_lro_witness_fin_two`).

## Main declarations

- `Papers.arxiv_2601_11493.fastLROFrob`, `Papers.arxiv_2601_11493.fastLROFrob_def`,
  `Papers.arxiv_2601_11493.fastLROFrob_zero_left`,
  `Papers.arxiv_2601_11493.fastLROFrob_nonneg`,
  `Papers.arxiv_2601_11493.fastLRO_eq_fastLROFrob`,
  `Papers.arxiv_2601_11493.naiveLRO_eq_fastLROFrob`,
  `Papers.arxiv_2601_11493.le_card_rows_of_mulVec_injective`,
  `Papers.arxiv_2601_11493.gram_inv_sub_rankOne_eq_dropCol_gram_inv`,
  `Papers.arxiv_2601_11493.pinv_sub_rankOne_eq_dropCol_pinv`,
  `Papers.arxiv_2601_11493.genNystromLeaveCol_eq_sub_rankOne`,
  `Papers.arxiv_2601_11493.norm_sq_sub_genNystromLeaveCol_mulVec`.
- `Papers.arxiv_2601_11493.expDecaySingularValue`,
  `Papers.arxiv_2601_11493.expDecaySingularValue_def`,
  `Papers.arxiv_2601_11493.expDecaySingularValue_pos`,
  `Papers.arxiv_2601_11493.expDecaySingularValue_strictAnti`,
  `Papers.arxiv_2601_11493.expDecaySingularValue_ratio`,
  `Papers.arxiv_2601_11493.expDecayMatrix`, `Papers.arxiv_2601_11493.expDecayMatrix_def`,
  `Papers.arxiv_2601_11493.singularValues_expDecayMatrix`,
  `Papers.arxiv_2601_11493.frobenius_norm_sq_expDecayMatrix`,
  `Papers.arxiv_2601_11493.exists_expDecay_discrepant_lro_witness_fin_four`.
- `Papers.arxiv_2601_11493.chanMatrix`, `Papers.arxiv_2601_11493.chanMatrix_def`,
  `Papers.arxiv_2601_11493.chanMatrixInv`, `Papers.arxiv_2601_11493.chanMatrixInv_def`,
  `Papers.arxiv_2601_11493.chanMatrix_apply_self`,
  `Papers.arxiv_2601_11493.chanMatrix_apply_of_lt`,
  `Papers.arxiv_2601_11493.chanMatrix_apply_of_gt`,
  `Papers.arxiv_2601_11493.chanMatrix_isUpperTriangular`,
  `Papers.arxiv_2601_11493.det_chanMatrix`, `Papers.arxiv_2601_11493.isUnit_chanMatrix`,
  `Papers.arxiv_2601_11493.inv_chanMatrix`,
  `Papers.arxiv_2601_11493.frobenius_norm_sq_chanMatrix`,
  `Papers.arxiv_2601_11493.chanMatrix_identity_sketch_inv_lower_zero`,
  `Papers.arxiv_2601_11493.exists_chanMatrix_discrepant_lro_witness_fin_four`.
- `Papers.arxiv_2601_11493.advectionDiffusion1D`,
  `Papers.arxiv_2601_11493.advectionDiffusion1D_def`,
  `Papers.arxiv_2601_11493.advectionDiffusion2D`,
  `Papers.arxiv_2601_11493.advectionDiffusion2D_def`,
  `Papers.arxiv_2601_11493.transpose_advectionDiffusion1D`,
  `Papers.arxiv_2601_11493.transpose_advectionDiffusion2D`,
  `Papers.arxiv_2601_11493.not_isSymm_advectionDiffusion1D`,
  `Papers.arxiv_2601_11493.not_isSymm_advectionDiffusion2D`,
  `Papers.arxiv_2601_11493.dotProduct_advectionDiffusion1D_mulVec_pos`,
  `Papers.arxiv_2601_11493.dotProduct_advectionDiffusion2D_mulVec_pos`,
  `Papers.arxiv_2601_11493.isUnit_advectionDiffusion2D`,
  `Papers.arxiv_2601_11493.posDef_symmPart_advectionDiffusion2D`,
  `Papers.arxiv_2601_11493.exists_advectionDiffusion2D_lro_witness_fin_two`.

## Source correspondence

Corresponds to `main_r.tex` (`arXiv:2601.11493v1`), Sections 3.2
and 4:
- Section 3.2 (The LRO formula):
  - Eqs. (3.14) `\label{eq:NaiveLRO}` and (3.15) `\label{eq:replicateLRO}`: `fastLROFrob`,
    `fastLROFrob_def`, `fastLROFrob_zero_left`, `fastLROFrob_nonneg`, `fastLRO_eq_fastLROFrob`,
    `naiveLRO_eq_fastLROFrob`, `le_card_rows_of_mulVec_injective`.
  - Rank-one Gram inverse and Moore–Penrose pseudoinverse downdates:
    `gram_inv_sub_rankOne_eq_dropCol_gram_inv`, `pinv_sub_rankOne_eq_dropCol_pinv`.
  - Leave-one-column-out generalized Nyström rank-one update and Eq. (3.22)
    `\label{eq:single-termLRO}`: `genNystromLeaveCol_eq_sub_rankOne`,
    `norm_sq_sub_genNystromLeaveCol_mulVec`.
- Section 4 `\label{sec:NumExp}` (Numerical Experiments):
  - Experiment 1 (Exponentially decaying singular values): `expDecaySingularValue`,
    `expDecaySingularValue_def`, `expDecaySingularValue_pos`, `expDecaySingularValue_strictAnti`,
    `expDecaySingularValue_ratio`, `expDecayMatrix`, `expDecayMatrix_def`,
    `singularValues_expDecayMatrix`, `frobenius_norm_sq_expDecayMatrix`,
    `exists_expDecay_discrepant_lro_witness_fin_four`.
  - Experiment 2 (Chan matrix): `chanMatrix`, `chanMatrix_def`, `chanMatrixInv`,
    `chanMatrixInv_def`, `chanMatrix_apply_self`, `chanMatrix_apply_of_lt`,
    `chanMatrix_apply_of_gt`, `chanMatrix_isUpperTriangular`, `det_chanMatrix`, `isUnit_chanMatrix`,
    `inv_chanMatrix`, `frobenius_norm_sq_chanMatrix`, `chanMatrix_identity_sketch_inv_lower_zero`,
    `exists_chanMatrix_discrepant_lro_witness_fin_four`.
  - Experiment 3 (Advection-diffusion discretization, Eqs. (4.1)–(4.2) / `\label{eq:advec}`):
    `advectionDiffusion1D`, `advectionDiffusion1D_def`, `advectionDiffusion2D`,
    `advectionDiffusion2D_def`, `transpose_advectionDiffusion1D`, `transpose_advectionDiffusion2D`,
    `not_isSymm_advectionDiffusion1D`, `not_isSymm_advectionDiffusion2D`,
    `dotProduct_advectionDiffusion1D_mulVec_pos`, `dotProduct_advectionDiffusion2D_mulVec_pos`,
    `isUnit_advectionDiffusion2D`, `posDef_symmPart_advectionDiffusion2D`,
    `exists_advectionDiffusion2D_lro_witness_fin_two`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexOrder Kronecker Matrix.Norms.Frobenius

namespace Papers.arxiv_2601_11493

/-! ### 1. Leave-Right-Out (LRO) Frobenius formula and rank-one downdates -/

section LeaveRightOutFormula

/-- The Frobenius-norm form of the fast Leave-Right-Out (LRO) error estimator,
`√(s⁻¹) * ‖R_Ω * (Hᴴ * H)⁻¹ * diag(((Hᴴ * H)⁻¹) j j⁻¹)‖_F`. -/
noncomputable def fastLROFrob {k : Type*} {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R_Ω : Matrix k (Fin s) 𝕜) (H : Matrix (Fin r) (Fin s) 𝕜) : ℝ :=
  Real.sqrt ((s : ℝ)⁻¹) *
    ‖R_Ω * (Hᴴ * H)⁻¹ * Matrix.diagonal (fun j : Fin s ↦ (((Hᴴ * H)⁻¹) j j)⁻¹)‖

/-- Definitional expansion of `fastLROFrob`. -/
theorem fastLROFrob_def {k : Type*} {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R_Ω : Matrix k (Fin s) 𝕜) (H : Matrix (Fin r) (Fin s) 𝕜) :
    fastLROFrob R_Ω H = Real.sqrt ((s : ℝ)⁻¹) *
      ‖R_Ω * (Hᴴ * H)⁻¹ * Matrix.diagonal (fun j : Fin s ↦ (((Hᴴ * H)⁻¹) j j)⁻¹)‖ := rfl

/-- `fastLROFrob` vanishes when `R_Ω = 0`. -/
@[simp, grind =] theorem fastLROFrob_zero_left {k : Type*} {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    [Fintype k] (H : Matrix (Fin r) (Fin s) 𝕜) :
    fastLROFrob (0 : Matrix k (Fin s) 𝕜) H = 0 := by
  simp [fastLROFrob_def]

/-- `fastLROFrob` is always nonnegative. -/
theorem fastLROFrob_nonneg {k : Type*} {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R_Ω : Matrix k (Fin s) 𝕜) (H : Matrix (Fin r) (Fin s) 𝕜) :
    0 ≤ fastLROFrob R_Ω H :=
  mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- Exact equality between `Matrix.fastLRO` and the Frobenius-norm formula `fastLROFrob`. -/
theorem fastLRO_eq_fastLROFrob {k : Type*} {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜] [Fintype k]
    (R_Ω : Matrix k (Fin s) 𝕜) (H : Matrix (Fin r) (Fin s) 𝕜) :
    Matrix.fastLRO R_Ω H = fastLROFrob R_Ω H := by
  have hcol : ∀ ℓ : Fin s,
      ‖WithLp.toLp 2 (R_Ω *ᵥ (fun j ↦ ((Hᴴ * H)⁻¹) j ℓ / ((Hᴴ * H)⁻¹) ℓ ℓ))‖ ^ 2 =
        ∑ a : k, ‖(R_Ω * (Hᴴ * H)⁻¹ *
          Matrix.diagonal (fun j : Fin s ↦ (((Hᴴ * H)⁻¹) j j)⁻¹)) a ℓ‖ ^ 2 := by
    intro ℓ
    rw [EuclideanSpace.norm_sq_eq]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    congr 1
    dsimp only [Matrix.mulVec, dotProduct]
    rw [Matrix.mul_diagonal, Matrix.mul_apply, Finset.sum_mul]
    simp_rw [div_eq_mul_inv, mul_assoc]
  have hsum : (∑ ℓ : Fin s,
      ‖WithLp.toLp 2 (R_Ω *ᵥ (fun j ↦ ((Hᴴ * H)⁻¹) j ℓ / ((Hᴴ * H)⁻¹) ℓ ℓ))‖ ^ 2) =
      ‖R_Ω * (Hᴴ * H)⁻¹ * Matrix.diagonal (fun j : Fin s ↦ (((Hᴴ * H)⁻¹) j j)⁻¹)‖ ^ 2 := by
    simp_rw [hcol]
    rw [Finset.sum_comm, Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp only [Real.rpow_two]
  rw [Matrix.fastLRO_def, fastLROFrob_def, hsum,
    Real.sqrt_mul (inv_nonneg.mpr (Nat.cast_nonneg s)), Real.sqrt_sq (norm_nonneg _)]

/-- Equivalence between `Matrix.naiveLRO` and `fastLROFrob` when `Φᴴ * A * Ω` has full column rank
and `A * Ω = Q_Ω * R_Ω` with `Q_Ω.IsUnitaryCols`. -/
theorem naiveLRO_eq_fastLROFrob {𝕜 m n k : Type*} {r s : ℕ} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n 𝕜} {Ω : Matrix n (Fin s) 𝕜} {Φ : Matrix m (Fin r) 𝕜}
    {Q_Ω : Matrix m k 𝕜} {R_Ω : Matrix k (Fin s) 𝕜}
    (hH : Function.Injective (Φᴴ * A * Ω).mulVec)
    (hAΩ : A * Ω = Q_Ω * R_Ω) (hQ : Q_Ω.IsUnitaryCols) :
    Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω) :=
  (Matrix.naiveLRO_eq_fastLRO hH hAΩ hQ).trans (fastLRO_eq_fastLROFrob R_Ω (Φᴴ * A * Ω))

/-- If `H : Matrix (Fin r) (Fin s) 𝕜` has injective column-vector multiplication, then `s ≤ r`
(covering both the non-discrepant `r = s` and discrepant `r > s` regimes). -/
theorem le_card_rows_of_mulVec_injective {r s : ℕ} {𝕜 : Type*} [Field 𝕜]
    {H : Matrix (Fin r) (Fin s) 𝕜} (hH : Function.Injective H.mulVec) : s ≤ r := by
  simpa using LinearMap.finrank_le_finrank_of_injective (f := H.mulVecLin) hH

private lemma inv_mul_single_mul_inv_apply {s : ℕ} {𝕜 : Type*} [CommRing 𝕜]
    (A : Matrix (Fin s) (Fin s) 𝕜) (j a b : Fin s) :
    (A * Matrix.single j j (1 : 𝕜) * A) a b = A a j * A j b := by
  rw [Matrix.mul_apply, Finset.sum_eq_single j]
  · rw [Matrix.mul_apply, Finset.sum_eq_single j]
    · simp
    · intro x _ hx; simp [hx.symm]
    · intro h; exact absurd (Finset.mem_univ j) h
  · intro y _ hy
    have h0 : (A * Matrix.single j j (1 : 𝕜)) a y = 0 := by
      rw [Matrix.mul_apply]
      exact Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm]
    rw [h0, zero_mul]
  · intro h; exact absurd (Finset.mem_univ j) h

/-- **Rank-one Gram inverse downdate**: if `H : Matrix (Fin r) (Fin s) 𝕜` has full column rank
(`Function.Injective H.mulVec`), then `M := Hᴴ * H` and `(dropCol H j)ᴴ * dropCol H j` are units,
`(M⁻¹) j j ≠ 0`, and subtracting `((M⁻¹) j j)⁻¹ • (M⁻¹ * single j j 1 * M⁻¹)` from `M⁻¹` yields
`colMask 𝕜 j * ((dropCol H j)ᴴ * dropCol H j)⁻¹ * (colMask 𝕜 j)ᴴ`. -/
theorem gram_inv_sub_rankOne_eq_dropCol_gram_inv {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin r) (Fin s) 𝕜} (hH : Function.Injective H.mulVec) (j : Fin s) :
    let M : Matrix (Fin s) (Fin s) 𝕜 := Hᴴ * H
    let H_j : Matrix (Fin r) {k : Fin s // k ≠ j} 𝕜 := dropCol H j
    IsUnit M ∧ IsUnit (H_jᴴ * H_j) ∧ ((M⁻¹) j j ≠ 0) ∧
      M⁻¹ - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j (1 : 𝕜) * M⁻¹) =
        colMask 𝕜 j * (H_jᴴ * H_j)⁻¹ * (colMask 𝕜 j)ᴴ := by
  intro M H_j
  have hM_unit : IsUnit M := (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective H).mpr hH
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hMM_inv : M * M⁻¹ = 1 := Matrix.mul_nonsing_inv M hdet
  have hj : (M⁻¹) j j ≠ 0 := (Matrix.pos_re_diag_inv_gram_of_mulVec_injective hH j).2
  let N : Matrix (Fin s) {k : Fin s // k ≠ j} 𝕜 := colMask 𝕜 j
  let P : Matrix (Fin s) (Fin s) 𝕜 :=
    M⁻¹ - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j (1 : 𝕜) * M⁻¹)
  let G : Matrix {k : Fin s // k ≠ j} {k : Fin s // k ≠ j} 𝕜 := Nᴴ * P * N
  have hP_row : ∀ b : Fin s, P j b = 0 := fun b ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, inv_mul_single_mul_inv_apply, smul_eq_mul]
    rw [inv_mul_cancel_left₀ hj, sub_self]
  have hP_col : ∀ a : Fin s, P a j = 0 := fun a ↦ by
    simp only [P, Matrix.sub_apply, Matrix.smul_apply, inv_mul_single_mul_inv_apply, smul_eq_mul]
    rw [mul_comm ((M⁻¹) a j), inv_mul_cancel_left₀ hj, sub_self]
  have hP_single : P * Matrix.single j j (1 : 𝕜) = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases hb : b = j
    · subst hb
      rw [Finset.sum_eq_single b]
      · simp [hP_col a]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ b) h
    · exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm hb]
  have hsingle_P : Matrix.single j j (1 : 𝕜) * P = 0 := by
    ext a b
    rw [Matrix.mul_apply, Matrix.zero_apply]
    by_cases ha : a = j
    · subst ha
      rw [Finset.sum_eq_single a]
      · simp [hP_row b]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ a) h
    · exact Finset.sum_eq_zero fun x _ ↦ by simp [Ne.symm ha]
  have hNGN : N * G * Nᴴ = P := by
    calc N * (Nᴴ * P * N) * Nᴴ
        = (N * Nᴴ) * P * (N * Nᴴ) := by simp only [Matrix.mul_assoc]
      _ = (1 - Matrix.single j j 1) * P * (1 - Matrix.single j j 1) := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = (P - Matrix.single j j 1 * P) * (1 - Matrix.single j j 1) := by
            rw [Matrix.sub_mul, Matrix.one_mul]
      _ = P - P * Matrix.single j j 1 := by
            rw [hsingle_P, sub_zero, Matrix.mul_sub, Matrix.mul_one]
      _ = P := by rw [hP_single, sub_zero]
  have hHj_eq : H_jᴴ * H_j = Nᴴ * M * N := by
    dsimp only [H_j]
    rw [← mul_colMask_eq_dropCol 𝕜 H j, Matrix.conjTranspose_mul]
    simp only [N, M, Matrix.mul_assoc]
  have hNMP : Nᴴ * (M * P) = Nᴴ := by
    ext a' b
    simp only [P, Matrix.mul_sub, Matrix.mul_smul, hMM_inv, Matrix.mul_one, Matrix.sub_apply,
      Matrix.smul_apply, smul_eq_mul]
    have hterm : (Nᴴ * (M * (M⁻¹ * Matrix.single j j (1 : 𝕜) * M⁻¹))) a' b = 0 := by
      have hassoc : M * (M⁻¹ * Matrix.single j j (1 : 𝕜) * M⁻¹) =
          Matrix.single j j (1 : 𝕜) * M⁻¹ := by
        rw [← Matrix.mul_assoc M (M⁻¹ * Matrix.single j j 1), ← Matrix.mul_assoc M M⁻¹,
          hMM_inv, Matrix.one_mul]
      rw [hassoc, ← Matrix.mul_assoc, Matrix.mul_apply]
      have hleft : (Nᴴ * Matrix.single j j (1 : 𝕜)) a' j = 0 := by
        rw [Matrix.mul_apply, Finset.sum_eq_single j]
        · simp [N, Ne.symm a'.2]
        · intro x _ hx; simp [hx.symm]
        · intro h; exact absurd (Finset.mem_univ j) h
      rw [Finset.sum_eq_single j]
      · rw [hleft, zero_mul]
      · intro x _ hx
        have hx0 : (Nᴴ * Matrix.single j j (1 : 𝕜)) a' x = 0 := by
          rw [Matrix.mul_apply]
          exact Finset.sum_eq_zero fun y _ ↦ by simp [hx.symm]
        rw [hx0, zero_mul]
      · intro h; exact absurd (Finset.mem_univ j) h
    rw [hterm, mul_zero, sub_zero]
  have hM1P : M * (1 - Matrix.single j j 1) * P = M * P := by
    calc M * (1 - Matrix.single j j 1) * P
        = M * ((1 - Matrix.single j j 1) * P) := Matrix.mul_assoc _ _ _
      _ = M * (P - Matrix.single j j 1 * P) := by rw [Matrix.sub_mul, Matrix.one_mul]
      _ = M * P := by rw [hsingle_P, sub_zero]
  have hHG : (H_jᴴ * H_j) * G = 1 := by
    calc (H_jᴴ * H_j) * G
        = Nᴴ * (M * (N * Nᴴ) * P) * N := by simp only [hHj_eq, G, Matrix.mul_assoc]
      _ = Nᴴ * (M * (1 - Matrix.single j j 1) * P) * N := by
            rw [colMask_mul_conjTranspose_colMask]
      _ = Nᴴ * (M * P) * N := by rw [hM1P]
      _ = Nᴴ * N := by rw [hNMP]
      _ = 1 := conjTranspose_colMask_mul_colMask 𝕜 j
  have hdet_prod : (H_jᴴ * H_j).det * G.det = 1 := by
    rw [← Matrix.det_mul, hHG, Matrix.det_one]
  have hHj_det : IsUnit (H_jᴴ * H_j).det :=
    IsUnit.of_mul_eq_one G.det (mul_comm (H_jᴴ * H_j).det G.det ▸ hdet_prod)
  have hHj_unit : IsUnit (H_jᴴ * H_j) := (Matrix.isUnit_iff_isUnit_det _).mpr hHj_det
  have hHj_inv : (H_jᴴ * H_j)⁻¹ = G := Matrix.inv_eq_right_inv hHG
  refine ⟨hM_unit, hHj_unit, hj, ?_⟩
  rw [hHj_inv]
  exact hNGN.symm

/-- **Rank-one Moore–Penrose pseudoinverse downdate**: under `Function.Injective H.mulVec`,
`H.pinv - ((M⁻¹) j j)⁻¹ • (M⁻¹ * single j j 1 * H.pinv) = colMask 𝕜 j * (dropCol H j).pinv`. -/
theorem pinv_sub_rankOne_eq_dropCol_pinv {r s : ℕ} {𝕜 : Type*} [RCLike 𝕜]
    {H : Matrix (Fin r) (Fin s) 𝕜} (hH : Function.Injective H.mulVec) (j : Fin s) :
    let M : Matrix (Fin s) (Fin s) 𝕜 := Hᴴ * H
    H.pinv - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j (1 : 𝕜) * H.pinv) =
      colMask 𝕜 j * (dropCol H j).pinv := by
  intro M
  obtain ⟨-, hHj_unit, -, hgram⟩ := gram_inv_sub_rankOne_eq_dropCol_gram_inv hH j
  have hHj_inj : Function.Injective (dropCol H j).mulVec :=
    (Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective (dropCol H j)).mp hHj_unit
  rw [Matrix.pinv_eq_of_mulVec_injective hH, Matrix.pinv_eq_of_mulVec_injective hHj_inj]
  calc M⁻¹ * Hᴴ - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j 1 * (M⁻¹ * Hᴴ))
      = (M⁻¹ - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j 1 * M⁻¹)) * Hᴴ := by
          simp only [Matrix.sub_mul, Matrix.smul_mul, Matrix.mul_assoc]
    _ = (colMask 𝕜 j * ((dropCol H j)ᴴ * dropCol H j)⁻¹ * (colMask 𝕜 j)ᴴ) * Hᴴ := by
          rw [hgram]
    _ = colMask 𝕜 j * (((dropCol H j)ᴴ * dropCol H j)⁻¹ * (H * colMask 𝕜 j)ᴴ) := by
          rw [Matrix.conjTranspose_mul]
          simp only [Matrix.mul_assoc]
    _ = colMask 𝕜 j * (((dropCol H j)ᴴ * dropCol H j)⁻¹ * (dropCol H j)ᴴ) := by
          rw [mul_colMask_eq_dropCol]

/-- **Rank-one update formula for leave-one-column-out generalized Nyström**: under
`Function.Injective (Φᴴ * A * Ω).mulVec`, `Matrix.genNystromLeaveCol A Ω Φ j` equals
`Matrix.genNystromApprox A Ω Φ - ((M⁻¹) j j)⁻¹ • vecMulVec (f j) (star (g j))`. -/
theorem genNystromLeaveCol_eq_sub_rankOne {𝕜 m n : Type*} {r s : ℕ} [RCLike 𝕜]
    [Fintype m] [Fintype n]
    (A : Matrix m n 𝕜) (Ω : Matrix n (Fin s) 𝕜) (Φ : Matrix m (Fin r) 𝕜) (j : Fin s)
    (hH : Function.Injective (Φᴴ * A * Ω).mulVec) :
    let H : Matrix (Fin r) (Fin s) 𝕜 := Φᴴ * A * Ω
    let M : Matrix (Fin s) (Fin s) 𝕜 := Hᴴ * H
    let f : Fin s → m → 𝕜 := fun j i ↦ (A * Ω * M⁻¹) i j
    let g : Fin s → n → 𝕜 := fun j k ↦ (Aᴴ * Φ * H.pinvᴴ) k j
    Matrix.genNystromLeaveCol A Ω Φ j =
      Matrix.genNystromApprox A Ω Φ - ((M⁻¹) j j)⁻¹ • Matrix.vecMulVec (f j) (star (g j)) := by
  intro H M f g
  have hΩj : Ω.submatrix id (Function.Embedding.subtype (· ≠ j)) = Ω * colMask 𝕜 j := by
    rw [← dropCol_def, mul_colMask_eq_dropCol]
  have hHj : Φᴴ * A * (Ω * colMask 𝕜 j) = dropCol H j := by
    rw [← Matrix.mul_assoc (Φᴴ * A), mul_colMask_eq_dropCol]
  have hvec : (A * Ω * M⁻¹) * Matrix.single j j (1 : 𝕜) * (H.pinv * (Φᴴ * A)) =
      Matrix.vecMulVec (f j) (star (g j)) := by
    ext i k
    have hright : (H.pinv * (Φᴴ * A)) j k = star (g j k) := by
      have hconj : (H.pinv * (Φᴴ * A))ᴴ = Aᴴ * Φ * H.pinvᴴ := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      have hent := congrArg star (congr_fun₂ hconj k j)
      simpa only [g, Matrix.conjTranspose_apply, star_star] using hent
    rw [Matrix.vecMulVec_apply, Pi.star_apply, ← hright, Matrix.mul_apply, Finset.sum_eq_single j]
    · rw [Matrix.mul_apply, Finset.sum_eq_single j]
      · simp [f]
      · intro x _ hx; simp [hx.symm]
      · intro h; exact absurd (Finset.mem_univ j) h
    · intro y _ hy
      have h0 : ((A * Ω * M⁻¹) * Matrix.single j j (1 : 𝕜)) i y = 0 := by
        rw [Matrix.mul_apply]
        exact Finset.sum_eq_zero fun x _ ↦ by simp [hy.symm]
      rw [h0, zero_mul]
    · intro h; exact absurd (Finset.mem_univ j) h
  calc Matrix.genNystromLeaveCol A Ω Φ j
      = (A * (Ω * colMask 𝕜 j)) * (Φᴴ * A * (Ω * colMask 𝕜 j)).pinv * (Φᴴ * A) := by
          rw [Matrix.genNystromLeaveCol_def, Matrix.genNystromApprox_def, hΩj]
    _ = (A * Ω) * (colMask 𝕜 j * (dropCol H j).pinv) * (Φᴴ * A) := by
          rw [hHj]
          simp only [Matrix.mul_assoc]
    _ = (A * Ω) * (H.pinv - ((M⁻¹) j j)⁻¹ • (M⁻¹ * Matrix.single j j 1 * H.pinv)) *
          (Φᴴ * A) := by
          rw [pinv_sub_rankOne_eq_dropCol_pinv hH j]
    _ = (A * Ω) * H.pinv * (Φᴴ * A) -
          ((M⁻¹) j j)⁻¹ • ((A * Ω * M⁻¹) * Matrix.single j j (1 : 𝕜) * (H.pinv * (Φᴴ * A))) := by
          simp only [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
            Matrix.mul_assoc]
    _ = Matrix.genNystromApprox A Ω Φ -
          ((M⁻¹) j j)⁻¹ • Matrix.vecMulVec (f j) (star (g j)) := by
          rw [Matrix.genNystromApprox_def, hvec]

private lemma norm_sq_toLp_eq_star_dotProduct {𝕜 ι : Type*} [RCLike 𝕜] [Fintype ι] (w : ι → 𝕜) :
    ((‖WithLp.toLp 2 w‖ ^ 2 : ℝ) : 𝕜) = star w ⬝ᵥ w := by
  rw [EuclideanSpace.norm_sq_eq]
  push_cast
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← RCLike.conj_mul]
  rfl

private lemma norm_sq_toLp_mulVec_of_isUnitaryCols {𝕜 m k : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype k] [DecidableEq k] {Q : Matrix m k 𝕜} (hQ : Q.IsUnitaryCols)
    (v : k → 𝕜) :
    ‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 = ‖WithLp.toLp 2 v‖ ^ 2 := by
  have hvm : star (Q *ᵥ v) ᵥ* Q = star (Qᴴ *ᵥ (Q *ᵥ v)) := by
    conv_lhs => rw [← Matrix.conjTranspose_conjTranspose Q, Matrix.vecMul_conjTranspose,
      Matrix.conjTranspose_conjTranspose, star_star]
  have hK : ((‖WithLp.toLp 2 (Q *ᵥ v)‖ ^ 2 : ℝ) : 𝕜) =
      ((‖WithLp.toLp 2 v‖ ^ 2 : ℝ) : 𝕜) := by
    rw [norm_sq_toLp_eq_star_dotProduct, norm_sq_toLp_eq_star_dotProduct, Matrix.dotProduct_mulVec,
      hvm, Matrix.mulVec_mulVec, Matrix.isUnitaryCols_iff.mp hQ, Matrix.one_mulVec]
  exact RCLike.ofReal_injective hK

/-- **Single-column residual norm identity for LRO**: under
`Function.Injective (Φᴴ * A * Ω).mulVec` and `A * Ω = Q_Ω * R_Ω` with `Q_Ω.IsUnitaryCols`, the
squared Euclidean norm of `(A - genNystromLeaveCol A Ω Φ j) *ᵥ ω_j` equals
`‖R_Ω *ᵥ ((M⁻¹) · j / (M⁻¹) j j)‖₂ ^ 2`. -/
theorem norm_sq_sub_genNystromLeaveCol_mulVec {𝕜 m n k : Type*} {r s : ℕ} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [DecidableEq k]
    {A : Matrix m n 𝕜} {Ω : Matrix n (Fin s) 𝕜} {Φ : Matrix m (Fin r) 𝕜}
    {Q_Ω : Matrix m k 𝕜} {R_Ω : Matrix k (Fin s) 𝕜} (j : Fin s)
    (hH : Function.Injective (Φᴴ * A * Ω).mulVec)
    (hAΩ : A * Ω = Q_Ω * R_Ω) (hQ : Q_Ω.IsUnitaryCols) :
    let H : Matrix (Fin r) (Fin s) 𝕜 := Φᴴ * A * Ω
    let M : Matrix (Fin s) (Fin s) 𝕜 := Hᴴ * H
    ‖WithLp.toLp 2 ((A - Matrix.genNystromLeaveCol A Ω Φ j) *ᵥ (fun x ↦ Ω x j))‖ ^ 2 =
      ‖WithLp.toLp 2 (R_Ω *ᵥ (fun a ↦ ((M⁻¹) a j) / ((M⁻¹) j j)))‖ ^ 2 := by
  intro H M
  obtain ⟨hM_unit, -, -, -⟩ := gram_inv_sub_rankOne_eq_dropCol_gram_inv hH j
  have hdet : IsUnit M.det := (Matrix.isUnit_iff_isUnit_det M).mp hM_unit
  have hpinvH : H.pinv * H = 1 := by
    rw [Matrix.pinv_eq_of_mulVec_injective hH, Matrix.mul_assoc,
      Matrix.nonsing_inv_mul M hdet]
  let ω : n → 𝕜 := fun x ↦ Ω x j
  have hω_eq : ω = Ω *ᵥ Pi.single j 1 := by
    ext x; simp [ω]
  let f : Fin s → m → 𝕜 := fun ℓ i ↦ (A * Ω * M⁻¹) i ℓ
  let g : Fin s → n → 𝕜 := fun ℓ x ↦ (Aᴴ * Φ * H.pinvᴴ) x ℓ
  have hgn_ω : Matrix.genNystromApprox A Ω Φ *ᵥ ω = A *ᵥ ω := by
    rw [Matrix.genNystromApprox_def, hω_eq]
    calc ((A * Ω) * (Φᴴ * A * Ω).pinv * (Φᴴ * A)) *ᵥ (Ω *ᵥ Pi.single j 1)
        = (A * Ω) *ᵥ ((H.pinv * H) *ᵥ Pi.single j 1) := by
            simp only [Matrix.mulVec_mulVec, H, Matrix.mul_assoc]
      _ = A *ᵥ (Ω *ᵥ Pi.single j 1) := by
            rw [hpinvH, Matrix.one_mulVec, Matrix.mulVec_mulVec]
  have hvec_ω : Matrix.vecMulVec (f j) (star (g j)) *ᵥ ω = f j := by
    ext i
    simp only [Matrix.mulVec, dotProduct, Matrix.vecMulVec_apply, Pi.star_apply, f, ω]
    have hdot : (∑ x : n, star ((Aᴴ * Φ * H.pinvᴴ) x j) * Ω x j) = 1 := by
      have hconj : (Aᴴ * Φ * H.pinvᴴ)ᴴ = H.pinv * (Φᴴ * A) := by
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.conjTranspose_conjTranspose]
      have hsum : (∑ x : n, star ((Aᴴ * Φ * H.pinvᴴ) x j) * Ω x j) =
          ((H.pinv * (Φᴴ * A)) * Ω) j j := by
        rw [Matrix.mul_apply]
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        simpa [Matrix.conjTranspose_apply] using congrArg (· * Ω x j) (congr_fun₂ hconj j x)
      rw [hsum, Matrix.mul_assoc H.pinv (Φᴴ * A) Ω]
      change (H.pinv * H) j j = 1
      rw [hpinvH, Matrix.one_apply_eq]
    calc ∑ x : n, (A * Ω * M⁻¹) i j * star ((Aᴴ * Φ * H.pinvᴴ) x j) * Ω x j
        = (A * Ω * M⁻¹) i j * ∑ x : n, star ((Aᴴ * Φ * H.pinvᴴ) x j) * Ω x j := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun x _ ↦ by ring
      _ = (A * Ω * M⁻¹) i j := by rw [hdot, mul_one]
  have hres : (A - Matrix.genNystromLeaveCol A Ω Φ j) *ᵥ ω =
      Q_Ω *ᵥ (R_Ω *ᵥ (fun a ↦ ((M⁻¹) a j) / ((M⁻¹) j j))) := by
    rw [Matrix.sub_mulVec, genNystromLeaveCol_eq_sub_rankOne A Ω Φ j hH, Matrix.sub_mulVec,
      Matrix.smul_mulVec, hgn_ω, hvec_ω, sub_sub_cancel]
    change ((M⁻¹) j j)⁻¹ • f j = Q_Ω *ᵥ (R_Ω *ᵥ (fun a ↦ ((M⁻¹) a j) / ((M⁻¹) j j)))
    ext i
    simp only [Pi.smul_apply, smul_eq_mul, f, Matrix.mulVec, dotProduct, hAΩ,
      Matrix.mul_apply, div_eq_mul_inv, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
    exact Finset.sum_comm
  rw [hres, norm_sq_toLp_mulVec_of_isUnitaryCols hQ]

end LeaveRightOutFormula

/-! ### 2. Numerical Experiment 1: Exponentially decaying singular values -/

section ExponentialDecayExperiment

/-- Exponentially decaying singular value sequence `σ_i = 2 ^ (-(i + 1) / 6)`. -/
noncomputable def expDecaySingularValue (i : ℕ) : ℝ :=
  (2 : ℝ) ^ (-((i : ℝ) + 1) / 6)

/-- Definitional expansion of `expDecaySingularValue`. -/
theorem expDecaySingularValue_def (i : ℕ) :
    expDecaySingularValue i = (2 : ℝ) ^ (-((i : ℝ) + 1) / 6) := rfl

/-- Every `expDecaySingularValue i` is strictly positive. -/
theorem expDecaySingularValue_pos (i : ℕ) : 0 < expDecaySingularValue i :=
  Real.rpow_pos_of_pos (by norm_num) _

/-- `expDecaySingularValue` is strictly decreasing. -/
theorem expDecaySingularValue_strictAnti : StrictAnti expDecaySingularValue := by
  intro i j hij
  rw [expDecaySingularValue_def, expDecaySingularValue_def]
  have hij' : (i : ℝ) < (j : ℝ) := Nat.cast_lt.mpr hij
  exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by linarith)

/-- Successive exponentially decaying singular values satisfy the constant ratio
`expDecaySingularValue (i + 1) = 2 ^ (-1 / 6) * expDecaySingularValue i`. -/
theorem expDecaySingularValue_ratio (i : ℕ) :
    expDecaySingularValue (i + 1) = (2 : ℝ) ^ (-1 / 6 : ℝ) * expDecaySingularValue i := by
  rw [expDecaySingularValue_def, expDecaySingularValue_def, ← Real.rpow_add (by norm_num)]
  congr 1
  push_cast
  ring

/-- Benchmark matrix `U * diag(expDecaySingularValue) * Vᴴ` with exponentially decaying spectrum. -/
noncomputable def expDecayMatrix {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    Matrix (Fin n) (Fin n) ℝ :=
  U * Matrix.diagonal (fun i : Fin n ↦ expDecaySingularValue i.1) * Vᴴ

/-- Definitional expansion of `expDecayMatrix`. -/
theorem expDecayMatrix_def {n : ℕ} (U V : Matrix (Fin n) (Fin n) ℝ) :
    expDecayMatrix U V =
      U * Matrix.diagonal (fun i : Fin n ↦ expDecaySingularValue i.1) * Vᴴ := rfl

/-- For orthogonal factors `U, V : Matrix.unitaryGroup (Fin n) ℝ`, the `i`-th singular value of
`expDecayMatrix U.1 V.1` equals `expDecaySingularValue i.1`. -/
theorem singularValues_expDecayMatrix {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℝ)
    (i : Fin n) :
    (Matrix.toEuclideanLin (expDecayMatrix U.1 V.1)).singularValues i =
      expDecaySingularValue i.1 :=
  Matrix.singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary
    (expDecayMatrix U.1 V.1) (fun j : Fin n ↦ expDecaySingularValue j.1)
    (fun j ↦ (expDecaySingularValue_pos j.1).le)
    (fun _a _b hab ↦ expDecaySingularValue_strictAnti.antitone hab)
    U (star V) rfl i

/-- The squared Frobenius norm of `expDecayMatrix U.1 V.1` equals
`∑ i : Fin n, expDecaySingularValue i.1 ^ 2`. -/
theorem frobenius_norm_sq_expDecayMatrix {n : ℕ} (U V : Matrix.unitaryGroup (Fin n) ℝ) :
    ‖expDecayMatrix U.1 V.1‖ ^ 2 = ∑ i : Fin n, expDecaySingularValue i.1 ^ 2 := by
  let D : Matrix (Fin n) (Fin n) ℝ :=
    Matrix.diagonal (fun i : Fin n ↦ expDecaySingularValue i.1)
  have hU : U.1ᴴ * U.1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp U.2
  have hV : V.1ᴴ * V.1 = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp V.2
  have htrace : ((expDecayMatrix U.1 V.1)ᴴ * expDecayMatrix U.1 V.1).trace = (Dᴴ * D).trace := by
    have hmul : (expDecayMatrix U.1 V.1)ᴴ * expDecayMatrix U.1 V.1 = V.1 * (Dᴴ * D) * V.1ᴴ := by
      rw [expDecayMatrix_def, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose]
      change V.1 * (Dᴴ * U.1ᴴ) * (U.1 * D * V.1ᴴ) = V.1 * (Dᴴ * D) * V.1ᴴ
      calc V.1 * (Dᴴ * U.1ᴴ) * (U.1 * D * V.1ᴴ)
          = V.1 * Dᴴ * (U.1ᴴ * U.1) * D * V.1ᴴ := by simp only [Matrix.mul_assoc]
        _ = V.1 * (Dᴴ * D) * V.1ᴴ := by rw [hU, Matrix.mul_one]; simp only [Matrix.mul_assoc]
    rw [hmul, Matrix.trace_mul_cycle, hV, Matrix.one_mul]
  rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul, htrace,
    Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [D, sq]

/-- **Concrete discrepant LRO witness on a non-diagonal `4 × 4` orthogonal SVD matrix**:
for `A = expDecayMatrix U.1 V.1` with non-diagonal `4 × 4` orthogonal factors `U, V`, discrepant
`4 × 2` right sketch `Ω` (`s = 2`) and `4 × 4` left sketch `Φ` (`r = 4 = s + 2`), and QR factor
`R_Ω` of `A * Ω`, `Φᴴ * A * Ω` has full column rank and `Matrix.naiveLRO A Ω Φ` equals
`fastLROFrob R_Ω (Φᴴ * A * Ω)`. -/
theorem exists_expDecay_discrepant_lro_witness_fin_four :
    ∃ (U V : Matrix.unitaryGroup (Fin 4) ℝ) (Ω : Matrix (Fin 4) (Fin 2) ℝ)
      (Φ : Matrix (Fin 4) (Fin 4) ℝ) (R_Ω : Matrix (Fin 2) (Fin 2) ℝ),
      let A : Matrix (Fin 4) (Fin 4) ℝ := expDecayMatrix U.1 V.1
      A 0 1 ≠ 0 ∧ Ω 1 0 ≠ 0 ∧ Φ 0 1 ≠ 0 ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω) := by
  let U₀ : Matrix (Fin 4) (Fin 4) ℝ := Matrix.of fun i j : Fin 4 ↦
    if (i : ℕ) / 2 = (j : ℕ) / 2 then
      if (i : ℕ) % 2 = (j : ℕ) % 2 then (3 / 5 : ℝ)
      else if (i : ℕ) % 2 = 0 then -4 / 5 else 4 / 5
    else 0
  have hU₀_mem : U₀ ∈ Matrix.unitaryGroup (Fin 4) ℝ := by
    rw [Matrix.mem_unitaryGroup_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U₀, Matrix.mul_apply, Fin.sum_univ_four] <;> norm_num
  have hU₀_orth : U₀ᴴ * U₀ = 1 := by
    simpa only [Matrix.star_eq_conjTranspose] using Matrix.mem_unitaryGroup_iff'.mp hU₀_mem
  let U : Matrix.unitaryGroup (Fin 4) ℝ := ⟨U₀, hU₀_mem⟩
  let A : Matrix (Fin 4) (Fin 4) ℝ := expDecayMatrix U.1 U.1
  let h24 : 2 ≤ 4 := by decide
  let Ω : Matrix (Fin 4) (Fin 2) ℝ := U₀.submatrix id (Fin.castLE h24)
  let Φ : Matrix (Fin 4) (Fin 4) ℝ := U₀
  obtain ⟨Q_Ω, R_Ω, hQ, -, hAΩ⟩ := exists_qr_decomposition (A * Ω)
  have hUΩ : U₀ᴴ * Ω = Matrix.of fun (a : Fin 4) (b : Fin 2) ↦
      if a = Fin.castLE h24 b then (1 : ℝ) else 0 := by
    ext a b
    have hent := congr_fun₂ hU₀_orth a (Fin.castLE h24 b)
    simpa [Ω, Matrix.mul_apply, Matrix.one_apply] using hent
  have hH_eq : Φᴴ * A * Ω = Matrix.of fun (a : Fin 4) (b : Fin 2) ↦
      if a = Fin.castLE h24 b then expDecaySingularValue a.1 else 0 := by
    let D : Matrix (Fin 4) (Fin 4) ℝ :=
      Matrix.diagonal (fun i : Fin 4 ↦ expDecaySingularValue i.1)
    have hmul : Φᴴ * A * Ω = D * (U₀ᴴ * Ω) := by
      change Φᴴ * (U₀ * D * U₀ᴴ) * Ω = D * (U₀ᴴ * Ω)
      calc Φᴴ * (U₀ * D * U₀ᴴ) * Ω
          = (U₀ᴴ * U₀) * D * (U₀ᴴ * Ω) := by simp only [Φ, Matrix.mul_assoc]
        _ = D * (U₀ᴴ * Ω) := by rw [hU₀_orth, Matrix.one_mul]
    rw [hmul, hUΩ]
    ext a b
    rw [Matrix.diagonal_mul]
    simp
  have hH_inj : Function.Injective (Φᴴ * A * Ω).mulVec := by
    rw [hH_eq]
    intro v₁ v₂ hv
    have h0 : expDecaySingularValue 0 * v₁ 0 = expDecaySingularValue 0 * v₂ 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 0
    have h1 : expDecaySingularValue 1 * v₁ 1 = expDecaySingularValue 1 * v₂ 1 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hv 1
    exact funext (Fin.forall_fin_two.mpr
      ⟨mul_left_cancel₀ (expDecaySingularValue_pos 0).ne' h0,
       mul_left_cancel₀ (expDecaySingularValue_pos 1).ne' h1⟩)
  have hA01 : A 0 1 ≠ 0 := by
    have hcalc : A 0 1 = (12 / 25 : ℝ) * (expDecaySingularValue 0 - expDecaySingularValue 1) := by
      simp only [A, expDecayMatrix_def, U, Matrix.mul_apply, Fin.sum_univ_four,
        Matrix.diagonal_apply, Matrix.conjTranspose_apply, star_trivial]
      simp [U₀]
      ring
    rw [hcalc]
    have hlt : expDecaySingularValue 1 < expDecaySingularValue 0 :=
      expDecaySingularValue_strictAnti (by decide : 0 < 1)
    exact mul_ne_zero (by norm_num) (sub_ne_zero.mpr hlt.ne')
  refine ⟨U, U, Ω, Φ, R_Ω, hA01, ?_, ?_, hH_inj, naiveLRO_eq_fastLROFrob hH_inj hAΩ hQ⟩
  · simp [Ω, U₀]
  · simp [Φ, U₀]

end ExponentialDecayExperiment

/-! ### 3. Numerical Experiment 2: Chan matrix -/

section ChanMatrixExperiment

/-- The `n × n` upper-unitriangular Chan matrix with `1` on the diagonal, `-1` strictly above
the diagonal, and `0` below the diagonal. -/
def chanMatrix (n : ℕ) (𝕜 : Type*) [Field 𝕜] : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j : Fin n ↦ if i = j then 1 else if i < j then -1 else 0

/-- Definitional expansion of `chanMatrix`. -/
theorem chanMatrix_def (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    chanMatrix n 𝕜 =
      Matrix.of fun i j : Fin n ↦ if i = j then 1 else if i < j then -1 else 0 := rfl

/-- Explicit inverse of the `n × n` Chan matrix, having `1` on the diagonal, `2 ^ (j - i - 1)`
strictly above the diagonal, and `0` below the diagonal. -/
def chanMatrixInv (n : ℕ) (𝕜 : Type*) [Field 𝕜] : Matrix (Fin n) (Fin n) 𝕜 :=
  Matrix.of fun i j : Fin n ↦
    if i = j then 1 else if i < j then (2 : 𝕜) ^ ((j : ℕ) - (i : ℕ) - 1) else 0

/-- Definitional expansion of `chanMatrixInv`. -/
theorem chanMatrixInv_def (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    chanMatrixInv n 𝕜 = Matrix.of fun i j : Fin n ↦
      if i = j then 1 else if i < j then (2 : 𝕜) ^ ((j : ℕ) - (i : ℕ) - 1) else 0 := rfl

/-- Diagonal entries of `chanMatrix n 𝕜` equal `1`. -/
@[simp, grind =] theorem chanMatrix_apply_self (n : ℕ) (𝕜 : Type*) [Field 𝕜] (i : Fin n) :
    chanMatrix n 𝕜 i i = 1 := by
  simp [chanMatrix_def]

/-- Strictly upper-triangular entries of `chanMatrix n 𝕜` equal `-1`. -/
theorem chanMatrix_apply_of_lt {n : ℕ} {𝕜 : Type*} [Field 𝕜] {i j : Fin n} (hij : i < j) :
    chanMatrix n 𝕜 i j = -1 := by
  simp [chanMatrix_def, hij.ne, hij]

/-- Strictly lower-triangular entries of `chanMatrix n 𝕜` equal `0`. -/
theorem chanMatrix_apply_of_gt {n : ℕ} {𝕜 : Type*} [Field 𝕜] {i j : Fin n} (hji : j < i) :
    chanMatrix n 𝕜 i j = 0 := by
  simp [chanMatrix_def, hji.ne', not_lt_of_gt hji]

/-- `chanMatrix n 𝕜` is upper triangular. -/
theorem chanMatrix_isUpperTriangular (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    (chanMatrix n 𝕜).IsUpperTriangular :=
  fun _ _ hij ↦ chanMatrix_apply_of_gt hij

/-- The determinant of `chanMatrix n 𝕜` is `1`. -/
@[simp] theorem det_chanMatrix (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    (chanMatrix n 𝕜).det = 1 := by
  rw [Matrix.det_of_isUpperTriangular (chanMatrix_isUpperTriangular n 𝕜)]
  simp

/-- `chanMatrix n 𝕜` is a unit in `Matrix (Fin n) (Fin n) 𝕜`. -/
theorem isUnit_chanMatrix (n : ℕ) (𝕜 : Type*) [Field 𝕜] : IsUnit (chanMatrix n 𝕜) := by
  rw [Matrix.isUnit_iff_isUnit_det, det_chanMatrix]
  exact isUnit_one

/-- Exact closed-form inverse of `chanMatrix n 𝕜`. -/
theorem inv_chanMatrix (n : ℕ) (𝕜 : Type*) [Field 𝕜] :
    (chanMatrix n 𝕜)⁻¹ = chanMatrixInv n 𝕜 := by
  refine Matrix.inv_eq_right_inv ?_
  ext i j
  rw [Matrix.mul_apply]
  rcases lt_trichotomy i j with hij | rfl | hji
  · rw [Matrix.one_apply_ne hij.ne]
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hij.ne', Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
      ← Finset.add_sum_erase _ _ hj_mem]
    have hi_term : chanMatrix n 𝕜 i i * chanMatrixInv n 𝕜 i j =
        (2 : 𝕜) ^ ((j : ℕ) - (i : ℕ) - 1) := by
      simp [chanMatrixInv_def, hij.ne, hij]
    have hj_term : chanMatrix n 𝕜 i j * chanMatrixInv n 𝕜 j j = -1 := by
      simp [chanMatrix_apply_of_lt hij, chanMatrixInv_def]
    let d : ℕ := (j : ℕ) - (i : ℕ) - 1
    have hrest : (∑ k ∈ (Finset.univ.erase i).erase j, chanMatrix n 𝕜 i k * chanMatrixInv n 𝕜 k j) =
        - ∑ m ∈ Finset.range d, (2 : 𝕜) ^ m := by
      have hfilt : (∑ k ∈ (Finset.univ.erase i).erase j,
            chanMatrix n 𝕜 i k * chanMatrixInv n 𝕜 k j) =
          ∑ k ∈ ((Finset.univ.erase i).erase j).filter (fun k ↦ i < k ∧ k < j),
            chanMatrix n 𝕜 i k * chanMatrixInv n 𝕜 k j := by
        rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun k hk ↦ ?_
        split_ifs with hcond
        · rfl
        · simp only [Finset.mem_erase, Finset.mem_univ, ne_eq, and_true] at hk
          by_cases hik : i < k
          · have hjk : j < k := lt_of_le_of_ne (not_lt.mp fun h ↦ hcond ⟨hik, h⟩) (Ne.symm hk.1)
            simp [chanMatrixInv_def, hjk.ne', not_lt_of_gt hjk]
          · have hki : k < i := lt_of_le_of_ne (not_lt.mp hik) hk.2
            rw [chanMatrix_apply_of_gt hki, zero_mul]
      have hbij : (∑ k ∈ ((Finset.univ.erase i).erase j).filter (fun k ↦ i < k ∧ k < j),
          chanMatrix n 𝕜 i k * chanMatrixInv n 𝕜 k j) =
          ∑ m ∈ Finset.range d, (-((2 : 𝕜) ^ m)) := by
        refine Finset.sum_bij'
          (fun k _ ↦ (j : ℕ) - (k : ℕ) - 1)
          (fun m hm ↦ ⟨(j : ℕ) - (m + 1), by omega⟩)
          (fun k hk ↦ ?_)
          (fun m hm ↦ ?_)
          (fun k hk ↦ ?_)
          (fun m hm ↦ ?_)
          (fun k hk ↦ ?_)
        · simp only [Finset.mem_filter] at hk
          rcases hk with ⟨-, hik, hkj⟩
          rw [Finset.mem_range]
          omega
        · rw [Finset.mem_range] at hm
          simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, ne_eq, Fin.ext_iff]
          refine ⟨⟨by omega, by omega, trivial⟩, ?_, ?_⟩
          · change (i : ℕ) < (j : ℕ) - (m + 1)
            omega
          · change (j : ℕ) - (m + 1) < (j : ℕ)
            omega
        · simp only [Finset.mem_filter] at hk
          rcases hk with ⟨-, -, hkj⟩
          ext
          dsimp
          omega
        · rw [Finset.mem_range] at hm
          dsimp
          omega
        · simp only [Finset.mem_filter] at hk
          rcases hk with ⟨-, hik, hkj⟩
          rw [chanMatrix_apply_of_lt hik]
          simp [chanMatrixInv_def, hkj.ne, hkj]
      rw [hfilt, hbij, Finset.sum_neg_distrib]
    have hgeom : (∑ m ∈ Finset.range d, (2 : 𝕜) ^ m) = (2 : 𝕜) ^ d - 1 := by
      have hg := geom_sum_mul (2 : 𝕜) d
      have h21 : (2 : 𝕜) - 1 = 1 := by ring
      rwa [h21, mul_one] at hg
    rw [hi_term, hj_term, hrest, hgeom]
    change (2 : 𝕜) ^ d + (-1 + -((2 : 𝕜) ^ d - 1)) = 0
    ring
  · rw [Matrix.one_apply_eq, Finset.sum_eq_single i]
    · simp [chanMatrixInv_def]
    · intro k _ hk
      rcases lt_trichotomy k i with hki | rfl | hik
      · rw [chanMatrix_apply_of_gt hki, zero_mul]
      · exact absurd rfl hk
      · simp [chanMatrixInv_def, hik.ne', not_lt_of_gt hik]
    · intro h; exact absurd (Finset.mem_univ i) h
  · rw [Matrix.one_apply_ne hji.ne']
    refine Finset.sum_eq_zero fun k _ ↦ ?_
    by_cases hki : k < i
    · rw [chanMatrix_apply_of_gt hki, zero_mul]
    · have hjk : j < k := lt_of_lt_of_le hji (not_lt.mp hki)
      simp [chanMatrixInv_def, hjk.ne', not_lt_of_gt hjk]

private lemma sum_ite_le_fin (n : ℕ) :
    (∑ i : Fin n, ∑ j : Fin n, if i ≤ j then (1 : ℝ) else 0) =
      ((n * (n + 1) : ℕ) : ℝ) / 2 := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [Fin.sum_univ_succ]
      have hfirst : (∑ j : Fin (n + 1), if (0 : Fin (n + 1)) ≤ j then (1 : ℝ) else 0) =
          ((n + 1 : ℕ) : ℝ) := by
        simp
      have hrest : (∑ i : Fin n, ∑ j : Fin (n + 1), if i.succ ≤ j then (1 : ℝ) else 0) =
          ((n * (n + 1) : ℕ) : ℝ) / 2 := by
        rw [← ih]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Fin.sum_univ_succ]
        simp [Fin.succ_le_succ_iff]
      rw [hfirst, hrest]
      push_cast
      ring

/-- The squared Frobenius norm of the `n × n` Chan matrix equals `n * (n + 1) / 2`. -/
theorem frobenius_norm_sq_chanMatrix (n : ℕ) :
    ‖chanMatrix n ℝ‖ ^ 2 = ((n * (n + 1) : ℕ) : ℝ) / 2 := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity),
    ← sum_ite_le_fin n]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  rcases lt_trichotomy i j with hij | rfl | hji
  · simp [chanMatrix_apply_of_lt hij, hij.le]
  · simp
  · simp [chanMatrix_apply_of_gt hji, not_le_of_gt hji]

/-- On coordinate sketches `Ω = 1` and `Φ = 1` for `chanMatrix n ℝ` (`2 ≤ n`), the core matrix
`H = Φᴴ * A * Ω = chanMatrix n ℝ` is invertible and has all diagonal inverse entries equal to `1`
(so LTO is well-defined), whereas `(H⁻¹) 1 0 = 0` (so the entrywise reciprocal in LPO divides by
zero). -/
theorem chanMatrix_identity_sketch_inv_lower_zero {n : ℕ} (hn : 2 ≤ n) :
    let A : Matrix (Fin n) (Fin n) ℝ := chanMatrix n ℝ
    let Ω : Matrix (Fin n) (Fin n) ℝ := 1
    let Φ : Matrix (Fin n) (Fin n) ℝ := 1
    let H : Matrix (Fin n) (Fin n) ℝ := Φᴴ * A * Ω
    IsUnit H ∧ (∀ j : Fin n, (H⁻¹) j j = 1) ∧
      (H⁻¹) ⟨1, by omega⟩ ⟨0, by omega⟩ = 0 := by
  intro A Ω Φ H
  have hH : H = chanMatrix n ℝ := by simp [H, A, Ω, Φ]
  rw [hH, inv_chanMatrix]
  refine ⟨isUnit_chanMatrix n ℝ, fun j ↦ by simp [chanMatrixInv_def], ?_⟩
  simp [chanMatrixInv_def]

/-- **Concrete discrepant LRO witness on `chanMatrix 4 ℝ`**: taking non-diagonal `4 × 2` right
sketch `Ω` (`s = 2`) and `4 × 4` left sketch `Φ` (`r = 4 = s + 2`) on `A = chanMatrix 4 ℝ`,
`Φᴴ * A * Ω` has full column rank and `Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω)`. -/
theorem exists_chanMatrix_discrepant_lro_witness_fin_four :
    ∃ (Ω : Matrix (Fin 4) (Fin 2) ℝ) (Φ : Matrix (Fin 4) (Fin 4) ℝ)
      (R_Ω : Matrix (Fin 2) (Fin 2) ℝ),
      let A : Matrix (Fin 4) (Fin 4) ℝ := chanMatrix 4 ℝ
      Ω 0 1 ≠ 0 ∧ Φ 0 2 ≠ 0 ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω) := by
  let A : Matrix (Fin 4) (Fin 4) ℝ := chanMatrix 4 ℝ
  let Ω : Matrix (Fin 4) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1], ![0, 0], ![0, 0]]
  let Φ : Matrix (Fin 4) (Fin 4) ℝ :=
    Matrix.of ![![1, 0, 1, 0], ![0, 1, 0, 1], ![0, 0, 1, 0], ![0, 0, 0, 1]]
  let Q_Ω : Matrix (Fin 4) (Fin 2) ℝ :=
    (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id (Fin.castLE (by decide : 2 ≤ 4))
  let R_Ω : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hAΩ : A * Ω = Q_Ω * R_Ω := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, chanMatrix_def, Ω, Q_Ω, Matrix.mul_apply, Matrix.one_apply, Fin.sum_univ_four]
  have hQ : Q_Ω.IsUnitaryCols := by
    rw [Matrix.isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_Ω, Matrix.mul_apply, Matrix.one_apply]
  have hH_inj : Function.Injective (Φᴴ * A * Ω).mulVec := by
    intro v₁ v₂ hv
    have h0 : v₁ 0 = v₂ 0 := by
      simpa [A, chanMatrix_def, Ω, Φ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_two] using congrFun hv 0
    have h1 : v₁ 1 = v₂ 1 := by
      simpa [A, chanMatrix_def, Ω, Φ, Matrix.mulVec, dotProduct, Matrix.mul_apply,
        Fin.sum_univ_four, Fin.sum_univ_two] using congrFun hv 1
    exact funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
  refine ⟨Ω, Φ, R_Ω, by simp [Ω], by simp [Φ], hH_inj, naiveLRO_eq_fastLROFrob hH_inj hAΩ hQ⟩

end ChanMatrixExperiment

/-! ### 4. Numerical Experiment 3: 2D advection-diffusion discretization -/

section AdvectionDiffusionExperiment

/-- Centered finite-difference discretization of the 1D advection-diffusion operator
`-α u'' + v u'` on `(0, 1)` with `N` interior grid points (`h = (N + 1)⁻¹`) and homogeneous
Dirichlet boundary conditions. -/
noncomputable def advectionDiffusion1D (N : ℕ) (α u : ℝ) : Matrix (Fin N) (Fin N) ℝ :=
  let h : ℝ := ((N : ℝ) + 1)⁻¹
  Matrix.of fun i j : Fin N ↦
    if i = j then 2 * α / h ^ 2
    else if (i : ℕ) + 1 = (j : ℕ) then -α / h ^ 2 + u / (2 * h)
    else if (j : ℕ) + 1 = (i : ℕ) then -α / h ^ 2 - u / (2 * h)
    else 0

/-- Definitional expansion of `advectionDiffusion1D`. -/
theorem advectionDiffusion1D_def (N : ℕ) (α u : ℝ) :
    advectionDiffusion1D N α u =
      let h : ℝ := ((N : ℝ) + 1)⁻¹
      Matrix.of fun i j : Fin N ↦
        if i = j then 2 * α / h ^ 2
        else if (i : ℕ) + 1 = (j : ℕ) then -α / h ^ 2 + u / (2 * h)
        else if (j : ℕ) + 1 = (i : ℕ) then -α / h ^ 2 - u / (2 * h)
        else 0 := rfl

/-- Centered finite-difference discretization of the 2D advection-diffusion operator on `(0, 1)²`
with `N × N` interior grid points, defined as the Kronecker sum
`advectionDiffusion1D N α u₁ ⊗ₖ 1 + 1 ⊗ₖ advectionDiffusion1D N α u₂`. -/
noncomputable def advectionDiffusion2D (N : ℕ) (α u₁ u₂ : ℝ) :
    Matrix (Fin N × Fin N) (Fin N × Fin N) ℝ :=
  Matrix.kroneckerMap (· * ·) (advectionDiffusion1D N α u₁) 1 +
    Matrix.kroneckerMap (· * ·) 1 (advectionDiffusion1D N α u₂)

/-- Definitional expansion of `advectionDiffusion2D`. -/
theorem advectionDiffusion2D_def (N : ℕ) (α u₁ u₂ : ℝ) :
    advectionDiffusion2D N α u₁ u₂ =
      Matrix.kroneckerMap (· * ·) (advectionDiffusion1D N α u₁) 1 +
        Matrix.kroneckerMap (· * ·) 1 (advectionDiffusion1D N α u₂) := rfl

/-- Transposing `advectionDiffusion1D N α u` negates the advection velocity `u` (corresponding to
the continuous formal adjoint `-α Δ - u · ∇`). -/
theorem transpose_advectionDiffusion1D (N : ℕ) (α u : ℝ) :
    (advectionDiffusion1D N α u)ᵀ = advectionDiffusion1D N α (-u) := by
  ext i j
  simp only [Matrix.transpose_apply, advectionDiffusion1D_def, Matrix.of_apply]
  rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
  · have hne : j ≠ i := Fin.ne_of_gt hij
    have hne' : i ≠ j := Fin.ne_of_lt hij
    by_cases hstep : (i : ℕ) + 1 = (j : ℕ)
    · have h1 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp [hne, hne', hstep, h1, neg_div, sub_eq_add_neg]
    · have h1 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
      simp [hne, hne', hstep, h1]
  · obtain rfl : i = j := Fin.ext hij
    simp
  · have hne : j ≠ i := Fin.ne_of_lt hji
    have hne' : i ≠ j := Fin.ne_of_gt hji
    by_cases hstep : (j : ℕ) + 1 = (i : ℕ)
    · have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
      simp [hne, hne', hstep, h1, neg_div, sub_eq_add_neg]
    · have h1 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
      simp [hne, hne', hstep, h1]

/-- Transposing `advectionDiffusion2D N α u₁ u₂` negates both velocity components `(u₁, u₂)`. -/
theorem transpose_advectionDiffusion2D (N : ℕ) (α u₁ u₂ : ℝ) :
    (advectionDiffusion2D N α u₁ u₂)ᵀ = advectionDiffusion2D N α (-u₁) (-u₂) := by
  rw [advectionDiffusion2D_def, advectionDiffusion2D_def, Matrix.transpose_add,
    ← Matrix.kroneckerMap_transpose, ← Matrix.kroneckerMap_transpose, Matrix.transpose_one,
    transpose_advectionDiffusion1D, transpose_advectionDiffusion1D]

/-- For `2 ≤ N` and `u ≠ 0`, `advectionDiffusion1D N α u` is non-symmetric. -/
theorem not_isSymm_advectionDiffusion1D {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {u : ℝ} (hu : u ≠ 0) :
    ¬ (advectionDiffusion1D N α u).IsSymm := by
  intro hsymm
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hent := congr_fun₂ hsymm i₁ i₀
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h10 : i₁ ≠ i₀ := h01.symm
  have hs01 : (i₀ : ℕ) + 1 = (i₁ : ℕ) := rfl
  have hs10 : ¬ ((i₁ : ℕ) + 1 = (i₀ : ℕ)) := by simp [i₀, i₁]
  have hent' : -(α / ((N : ℝ) + 1)⁻¹ ^ 2) + u / (2 * ((N : ℝ) + 1)⁻¹) =
      -(α / ((N : ℝ) + 1)⁻¹ ^ 2) - u / (2 * ((N : ℝ) + 1)⁻¹) := by
    simpa [Matrix.transpose_apply, advectionDiffusion1D_def, h01, h10, hs01, hs10] using hent
  have hdiv : u / (2 * ((N : ℝ) + 1)⁻¹) = 0 := by linarith
  have hden : (2 * ((N : ℝ) + 1)⁻¹ : ℝ) ≠ 0 := by positivity
  exact hu ((div_eq_zero_iff.mp hdiv).resolve_right hden)

/-- For `2 ≤ N` and `u₁ ≠ 0`, `advectionDiffusion2D N α u₁ u₂` is non-symmetric. -/
theorem not_isSymm_advectionDiffusion2D {N : ℕ} (hN : 2 ≤ N) (α : ℝ) {u₁ : ℝ} (hu₁ : u₁ ≠ 0)
    (u₂ : ℝ) : ¬ (advectionDiffusion2D N α u₁ u₂).IsSymm := by
  intro hsymm
  let i₀ : Fin N := ⟨0, by omega⟩
  let i₁ : Fin N := ⟨1, by omega⟩
  have hent := congr_fun₂ hsymm (i₁, i₀) (i₀, i₀)
  have h01 : i₀ ≠ i₁ := by simp [i₀, i₁, Fin.ext_iff]
  have h10 : i₁ ≠ i₀ := h01.symm
  have hs01 : (i₀ : ℕ) + 1 = (i₁ : ℕ) := rfl
  have hs10 : ¬ ((i₁ : ℕ) + 1 = (i₀ : ℕ)) := by simp [i₀, i₁]
  have hent' : -(α / ((N : ℝ) + 1)⁻¹ ^ 2) + u₁ / (2 * ((N : ℝ) + 1)⁻¹) +
      2 * α / ((N : ℝ) + 1)⁻¹ ^ 2 =
      -(α / ((N : ℝ) + 1)⁻¹ ^ 2) - u₁ / (2 * ((N : ℝ) + 1)⁻¹) +
      2 * α / ((N : ℝ) + 1)⁻¹ ^ 2 := by
    simpa [Matrix.transpose_apply, advectionDiffusion2D_def, Matrix.add_apply,
      Matrix.kroneckerMap_apply, advectionDiffusion1D_def, Matrix.one_apply,
      h01, h10, hs01, hs10] using hent
  have hdiv : u₁ / (2 * ((N : ℝ) + 1)⁻¹) = 0 := by linarith
  have hden : (2 * ((N : ℝ) + 1)⁻¹ : ℝ) ≠ 0 := by positivity
  exact hu₁ ((div_eq_zero_iff.mp hdiv).resolve_right hden)

private lemma dotProduct_advectionDiffusion1D_succ_eq (m : ℕ) (α u : ℝ) (x : Fin (m + 1) → ℝ) :
    x ⬝ᵥ (advectionDiffusion1D (m + 1) α u *ᵥ x) =
      (α / (((m + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2) *
        (x 0 ^ 2 + (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) + x (Fin.last m) ^ 2) := by
  let c : ℝ := α / (((m + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2
  let d : ℝ := u / (2 * (((m + 1 : ℕ) : ℝ) + 1)⁻¹)
  have hentry : ∀ i j : Fin (m + 1),
      advectionDiffusion1D (m + 1) α u i j =
        (if i = j then 2 * c else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then -c + d else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then -c - d else 0) := by
    intro i j
    dsimp only [advectionDiffusion1D_def, Matrix.of_apply, c, d]
    rcases lt_trichotomy (i : ℕ) (j : ℕ) with hij | hij | hji
    · have h1 : i ≠ j := Fin.ne_of_lt hij
      by_cases h2 : (i : ℕ) + 1 = (j : ℕ)
      · have h3 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring
      · have h3 : ¬ ((j : ℕ) + 1 = (i : ℕ)) := by omega
        simp only [h1, h2, h3, ↓reduceIte]; ring
    · obtain rfl : i = j := Fin.ext hij
      have h2 : ¬ ((i : ℕ) + 1 = (i : ℕ)) := by omega
      simp only [h2, ↓reduceIte]; ring
    · have h1 : i ≠ j := Fin.ne_of_gt hji
      have h2 : ¬ ((i : ℕ) + 1 = (j : ℕ)) := by omega
      by_cases h3 : (j : ℕ) + 1 = (i : ℕ)
      · simp only [h1, h2, h3, ↓reduceIte]; ring
      · simp only [h1, h2, h3, ↓reduceIte]; ring
  have hsuper : ∀ (y z : Fin (m + 1) → ℝ) (w : ℝ),
      (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
        if (i : ℕ) + 1 = (j : ℕ) then y i * w * z j else 0) =
        ∑ k : Fin m, w * (y k.castSucc * z k.succ) := by
    intro y z w
    rw [Fin.sum_univ_castSucc]
    have hlast : (∑ j : Fin (m + 1),
        if ((Fin.last m : Fin (m + 1)) : ℕ) + 1 = (j : ℕ) then
          y (Fin.last m) * w * z j else 0) = 0 := by
      refine Finset.sum_eq_zero fun j _ ↦ ?_
      have hne : m + 1 ≠ (j : ℕ) := by omega
      simp only [Fin.val_last, hne, ↓reduceIte]
    rw [hlast, add_zero]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.sum_eq_single k.succ]
    · simp only [Fin.val_castSucc, Fin.val_succ, ↓reduceIte]
      ring
    · intro j _ hj
      have hne : ¬ ((k.castSucc : ℕ) + 1 = (j : ℕ)) := by
        intro heq
        apply hj
        ext
        simpa [Fin.val_castSucc, Fin.val_succ] using heq.symm
      simp only [hne, ↓reduceIte]
    · intro hmem; exact absurd (Finset.mem_univ k.succ) hmem
  have hsub : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if (j : ℕ) + 1 = (i : ℕ) then x i * (-c - d) * x j else 0) =
      ∑ k : Fin m, (-c - d) * (x k.succ * x k.castSucc) := by
    rw [Finset.sum_comm]
    have hswap : (∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
        if (j : ℕ) + 1 = (i : ℕ) then x i * (-c - d) * x j else 0) =
        ∑ j : Fin (m + 1), ∑ i : Fin (m + 1),
          if (j : ℕ) + 1 = (i : ℕ) then x j * (-c - d) * x i else 0 := by
      refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun i _ ↦ ?_
      split_ifs <;> ring
    rw [hswap, hsuper x x (-c - d)]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiag : (∑ i : Fin (m + 1), ∑ j : Fin (m + 1),
      if i = j then x i * (2 * c) * x j else 0) =
      ∑ i : Fin (m + 1), (2 * c) * x i ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_eq_single i]
    · simp only [↓reduceIte]; ring
    · intro j _ hj; simp [hj.symm]
    · intro hmem; exact absurd (Finset.mem_univ i) hmem
  have hquad : x ⬝ᵥ (advectionDiffusion1D (m + 1) α u *ᵥ x) =
      (∑ i : Fin (m + 1), (2 * c) * x i ^ 2) +
        (∑ k : Fin m, (-c + d) * (x k.castSucc * x k.succ)) +
        (∑ k : Fin m, (-c - d) * (x k.succ * x k.castSucc)) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    have hsplit : ∀ i j : Fin (m + 1), x i * (advectionDiffusion1D (m + 1) α u i j * x j) =
        (if i = j then x i * (2 * c) * x j else 0) +
          (if (i : ℕ) + 1 = (j : ℕ) then x i * (-c + d) * x j else 0) +
          (if (j : ℕ) + 1 = (i : ℕ) then x i * (-c - d) * x j else 0) := by
      intro i j
      rw [hentry i j]
      split_ifs <;> ring
    simp_rw [hsplit, Finset.sum_add_distrib]
    rw [hdiag, hsuper x x (-c + d), hsub]
  have hsq1 : (∑ i : Fin (m + 1), x i ^ 2) = x 0 ^ 2 + ∑ k : Fin m, x k.succ ^ 2 :=
    Fin.sum_univ_succ (fun i ↦ x i ^ 2)
  have hsq2 : (∑ i : Fin (m + 1), x i ^ 2) = (∑ k : Fin m, x k.castSucc ^ 2) + x (Fin.last m) ^ 2 :=
    Fin.sum_univ_castSucc (fun i ↦ x i ^ 2)
  have hsq_sum : 2 * (∑ i : Fin (m + 1), x i ^ 2) =
      x 0 ^ 2 + (∑ k : Fin m, (x k.castSucc ^ 2 + x k.succ ^ 2)) + x (Fin.last m) ^ 2 := by
    rw [Finset.sum_add_distrib]
    linarith [hsq1, hsq2]
  have hdiag_c : (∑ i : Fin (m + 1), (2 * c) * x i ^ 2) =
      c * (2 * ∑ i : Fin (m + 1), x i ^ 2) := by
    simp_rw [← Finset.mul_sum]
    ring
  have hcross : (∑ k : Fin m, (-c + d) * (x k.castSucc * x k.succ)) +
      (∑ k : Fin m, (-c - d) * (x k.succ * x k.castSucc)) =
      c * (-2 * ∑ k : Fin m, x k.castSucc * x k.succ) := by
    rw [← Finset.sum_add_distrib, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hdiff : (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) =
      (∑ k : Fin m, (x k.castSucc ^ 2 + x k.succ ^ 2)) -
        2 * ∑ k : Fin m, x k.castSucc * x k.succ := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  rw [hquad, add_assoc (∑ i : Fin (m + 1), (2 * c) * x i ^ 2), hdiag_c, hcross, hsq_sum, hdiff]
  dsimp only [c]
  ring

private lemma dotProduct_advectionDiffusion1D_mulVec_nonneg (N : ℕ) {α : ℝ} (hα : 0 < α)
    (u : ℝ) (x : Fin N → ℝ) :
    0 ≤ x ⬝ᵥ (advectionDiffusion1D N α u *ᵥ x) := by
  cases N with
  | zero => simp
  | succ m =>
      rw [dotProduct_advectionDiffusion1D_succ_eq]
      refine mul_nonneg (by positivity) ?_
      exact add_nonneg (add_nonneg (sq_nonneg _) (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _))
        (sq_nonneg _)

/-- For `0 < α` and `x ≠ 0`, `0 < x ⬝ᵥ (advectionDiffusion1D N α u *ᵥ x)` (strict positivity of
the discrete 1D advection-diffusion quadratic form). -/
theorem dotProduct_advectionDiffusion1D_mulVec_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (u : ℝ)
    {x : Fin N → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (advectionDiffusion1D N α u *ᵥ x) := by
  cases N with
  | zero => exact absurd (Subsingleton.elim x 0) hx
  | succ m =>
      refine lt_of_le_of_ne (dotProduct_advectionDiffusion1D_mulVec_nonneg (m + 1) hα u x) ?_
      intro heq
      rw [dotProduct_advectionDiffusion1D_succ_eq] at heq
      have hc_pos : (0 : ℝ) < α / (((m + 1 : ℕ) : ℝ) + 1)⁻¹ ^ 2 := by positivity
      have hsum0 : x 0 ^ 2 + (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) +
          x (Fin.last m) ^ 2 = 0 :=
        (mul_eq_zero.mp heq.symm).resolve_left hc_pos.ne'
      have hx0_sq : x 0 ^ 2 = 0 := by
        have h1 : 0 ≤ ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]
      have hdiff_sum : (∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2) = 0 := by
        have h1 : 0 ≤ ∑ k : Fin m, (x k.castSucc - x k.succ) ^ 2 :=
          Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
        linarith [sq_nonneg (x 0), sq_nonneg (x (Fin.last m))]
      have hx0 : x 0 = 0 := sq_eq_zero_iff.mp hx0_sq
      have hstep : ∀ k : Fin m, x k.castSucc = x k.succ := fun k ↦ by
        have hsq : (x k.castSucc - x k.succ) ^ 2 = 0 :=
          (Finset.sum_eq_zero_iff_of_nonneg (fun j _ ↦ sq_nonneg (x j.castSucc - x j.succ))).mp
            hdiff_sum k (Finset.mem_univ k)
        exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq)
      have hall : ∀ i : Fin (m + 1), x i = 0 := by
        refine Fin.induction hx0 fun k ih ↦ ?_
        rw [← hstep k]
        exact ih
      exact hx (funext hall)

private lemma dotProduct_advectionDiffusion2D_eq (N : ℕ) (α u₁ u₂ : ℝ)
    (x : Fin N × Fin N → ℝ) :
    x ⬝ᵥ (advectionDiffusion2D N α u₁ u₂ *ᵥ x) =
      (∑ i₂ : Fin N,
        (fun i₁ ↦ x (i₁, i₂)) ⬝ᵥ (advectionDiffusion1D N α u₁ *ᵥ fun i₁ ↦ x (i₁, i₂))) +
      (∑ i₁ : Fin N,
        (fun i₂ ↦ x (i₁, i₂)) ⬝ᵥ (advectionDiffusion1D N α u₂ *ᵥ fun i₂ ↦ x (i₁, i₂))) := by
  simp only [dotProduct, Matrix.mulVec, advectionDiffusion2D_def, Matrix.add_apply,
    Matrix.kroneckerMap_apply, Matrix.one_apply, Fintype.sum_prod_type]
  have hsplit : ∀ i₁ i₂ : Fin N,
      x (i₁, i₂) * ∑ j₁ : Fin N, ∑ j₂ : Fin N,
        (advectionDiffusion1D N α u₁ i₁ j₁ * (if i₂ = j₂ then (1 : ℝ) else 0) +
          (if i₁ = j₁ then (1 : ℝ) else 0) * advectionDiffusion1D N α u₂ i₂ j₂) * x (j₁, j₂) =
      (∑ j₁ : Fin N, ∑ j₂ : Fin N,
        x (i₁, i₂) * (advectionDiffusion1D N α u₁ i₁ j₁ * (if i₂ = j₂ then (1 : ℝ) else 0)) *
          x (j₁, j₂)) +
      (∑ j₁ : Fin N, ∑ j₂ : Fin N,
        x (i₁, i₂) * ((if i₁ = j₁ then (1 : ℝ) else 0) * advectionDiffusion1D N α u₂ i₂ j₂) *
          x (j₁, j₂)) := by
    intro i₁ i₂
    rw [Finset.mul_sum]
    simp_rw [Finset.mul_sum, add_mul, mul_add, Finset.sum_add_distrib, mul_assoc]
  simp_rw [hsplit, Finset.sum_add_distrib]
  congr 1
  · rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun (i₂ : Fin N) _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (i₁ : Fin N) _ ↦ ?_
    refine Finset.sum_congr rfl fun (j₁ : Fin N) _ ↦ ?_
    rw [Finset.sum_eq_single i₂]
    · simp only [↓reduceIte, mul_one, mul_assoc]
    · intro j₂ _ hj₂
      simp [hj₂.symm]
    · intro hmem; exact absurd (Finset.mem_univ i₂) hmem
  · refine Finset.sum_congr rfl fun (i₁ : Fin N) _ ↦ ?_
    simp_rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun (i₂ : Fin N) _ ↦ ?_
    rw [Finset.sum_eq_single i₁]
    · simp only [↓reduceIte, one_mul, mul_assoc]
    · intro j₁ _ hj₁
      simp [hj₁.symm]
    · intro hmem; exact absurd (Finset.mem_univ i₁) hmem

/-- For `0 < α` and `x ≠ 0`, `0 < x ⬝ᵥ (advectionDiffusion2D N α u₁ u₂ *ᵥ x)` (strict positivity of
the discrete 2D advection-diffusion quadratic form). -/
theorem dotProduct_advectionDiffusion2D_mulVec_pos {N : ℕ} {α : ℝ} (hα : 0 < α) (u₁ u₂ : ℝ)
    {x : Fin N × Fin N → ℝ} (hx : x ≠ 0) :
    0 < x ⬝ᵥ (advectionDiffusion2D N α u₁ u₂ *ᵥ x) := by
  obtain ⟨⟨a₁, a₂⟩, ha⟩ := Function.ne_iff.mp hx
  have hrow : (fun i₁ ↦ x (i₁, a₂)) ≠ 0 := fun h0 ↦ ha (congrFun h0 a₁)
  have hpos_term : 0 < (fun i₁ ↦ x (i₁, a₂)) ⬝ᵥ
      (advectionDiffusion1D N α u₁ *ᵥ fun i₁ ↦ x (i₁, a₂)) :=
    dotProduct_advectionDiffusion1D_mulVec_pos hα u₁ hrow
  have hsum1 : 0 < ∑ i₂ : Fin N,
      (fun i₁ ↦ x (i₁, i₂)) ⬝ᵥ (advectionDiffusion1D N α u₁ *ᵥ fun i₁ ↦ x (i₁, i₂)) :=
    lt_of_lt_of_le hpos_term (Finset.single_le_sum
      (fun i₂ _ ↦ dotProduct_advectionDiffusion1D_mulVec_nonneg N hα u₁ (fun i₁ ↦ x (i₁, i₂)))
      (Finset.mem_univ a₂))
  have hsum2 : 0 ≤ ∑ i₁ : Fin N,
      (fun i₂ ↦ x (i₁, i₂)) ⬝ᵥ (advectionDiffusion1D N α u₂ *ᵥ fun i₂ ↦ x (i₁, i₂)) :=
    Finset.sum_nonneg fun i₁ _ ↦
      dotProduct_advectionDiffusion1D_mulVec_nonneg N hα u₂ (fun i₂ ↦ x (i₁, i₂))
  rw [dotProduct_advectionDiffusion2D_eq]
  linarith

/-- For every grid size `N : ℕ`, diffusivity `0 < α`, and velocities `u₁ u₂ : ℝ`,
`advectionDiffusion2D N α u₁ u₂` is invertible (`IsUnit`). -/
theorem isUnit_advectionDiffusion2D (N : ℕ) {α : ℝ} (hα : 0 < α) (u₁ u₂ : ℝ) :
    IsUnit (advectionDiffusion2D N α u₁ u₂) := by
  rw [← Matrix.mulVec_injective_iff_isUnit]
  intro x y hxy
  by_contra hne
  have hpos := dotProduct_advectionDiffusion2D_mulVec_pos hα u₁ u₂ (sub_ne_zero.mpr hne)
  have h0 : advectionDiffusion2D N α u₁ u₂ *ᵥ (x - y) = 0 := by
    rw [Matrix.mulVec_sub, hxy, sub_self]
  rw [h0, dotProduct_zero] at hpos
  exact lt_irrefl 0 hpos

/-- For `0 < α`, the pure-diffusion symmetric part `advectionDiffusion2D N α 0 0` is positive
definite (`Matrix.PosDef`). -/
theorem posDef_symmPart_advectionDiffusion2D (N : ℕ) {α : ℝ} (hα : 0 < α) :
    (advectionDiffusion2D N α 0 0).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_
    fun x hx ↦ dotProduct_advectionDiffusion2D_mulVec_pos hα 0 0 hx
  rw [Matrix.IsHermitian, Matrix.conjTranspose_eq_transpose_of_trivial,
    transpose_advectionDiffusion2D, neg_zero]

/-- **Concrete LRO witness on the 2D advection-diffusion matrix**: on `Fin 2 × Fin 2` with
`α = 1` and `u₁ = u₂ = 3 / 2` (matching the advection-dominated experiment parameters),
`A = advectionDiffusion2D 2 1 (3 / 2) (3 / 2)` is non-symmetric and invertible, and for
non-diagonal discrepant sketches `Ω` (`4 × 2`) and `Φ` (`4 × 3`), `Φᴴ * A * Ω` has full column
rank and `Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω)`. -/
theorem exists_advectionDiffusion2D_lro_witness_fin_two :
    ∃ (Ω : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ) (Φ : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ)
      (R_Ω : Matrix (Fin 2) (Fin 2) ℝ),
      let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
        advectionDiffusion2D 2 1 (3 / 2) (3 / 2)
      ¬ A.IsSymm ∧ IsUnit A ∧ Ω (0, 1) 0 ≠ 0 ∧ Φ (1, 1) 2 ≠ 0 ∧
      Function.Injective (Φᴴ * A * Ω).mulVec ∧
      Matrix.naiveLRO A Ω Φ = fastLROFrob R_Ω (Φᴴ * A * Ω) := by
  let A : Matrix (Fin 2 × Fin 2) (Fin 2 × Fin 2) ℝ :=
    advectionDiffusion2D 2 1 (3 / 2) (3 / 2)
  let Ω : Matrix (Fin 2 × Fin 2) (Fin 2) ℝ :=
    Matrix.of fun (p : Fin 2 × Fin 2) (j : Fin 2) ↦ if p.1 = j then 1 else 0
  let Φ : Matrix (Fin 2 × Fin 2) (Fin 3) ℝ :=
    Matrix.of fun (p : Fin 2 × Fin 2) (k : Fin 3) ↦
      if (k : ℕ) < 2 then (if (p.1 : ℕ) = (k : ℕ) then 1 else 0)
      else if p.1 = p.2 then 1 else 0
  obtain ⟨Q_Ω, R_Ω, hQ, -, hAΩ⟩ := exists_qr_decomposition (A * Ω)
  have hnotSymm : ¬ A.IsSymm :=
    not_isSymm_advectionDiffusion2D (by decide : 2 ≤ 2) 1 (by norm_num) (3 / 2)
  have hunit : IsUnit A :=
    isUnit_advectionDiffusion2D 2 (by norm_num : (0 : ℝ) < 1) (3 / 2) (3 / 2)
  have hH_inj : Function.Injective (Φᴴ * A * Ω).mulVec := by
    intro v₁ v₂ hv
    have h0 : (54 : ℝ) * v₁ 0 + (-27 / 2) * v₁ 1 = 54 * v₂ 0 + (-27 / 2) * v₂ 1 := by
      have hv0 := congrFun hv 0
      simp only [A, advectionDiffusion2D_def, advectionDiffusion1D_def, Ω, Φ, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, star_trivial,
        Fintype.sum_prod_type, Fin.sum_univ_two] at hv0
      norm_num at hv0
      linarith
    have h1 : (-45 / 2 : ℝ) * v₁ 0 + 54 * v₁ 1 = (-45 / 2) * v₂ 0 + 54 * v₂ 1 := by
      have hv1 := congrFun hv 1
      simp only [A, advectionDiffusion2D_def, advectionDiffusion1D_def, Ω, Φ, Matrix.mulVec,
        dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.add_apply,
        Matrix.kroneckerMap_apply, Matrix.of_apply, Matrix.one_apply, star_trivial,
        Fintype.sum_prod_type, Fin.sum_univ_two] at hv1
      norm_num at hv1
      linarith
    exact funext (Fin.forall_fin_two.mpr ⟨by linarith, by linarith⟩)
  refine ⟨Ω, Φ, R_Ω, hnotSymm, hunit, ?_, ?_, hH_inj, naiveLRO_eq_fastLROFrob hH_inj hAΩ hQ⟩
  · simp [Ω]
  · simp [Φ]

end AdvectionDiffusionExperiment

end Papers.arxiv_2601_11493
