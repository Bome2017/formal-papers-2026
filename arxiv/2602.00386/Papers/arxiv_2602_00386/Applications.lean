module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Michał P. Karpowicz and Gilbert Strang, "Generalized Inverses of Matrix Products: From Fundamental
Subspaces to Randomized Decompositions", arXiv:2602.00386 (preprint dated 2026-01-30),
https://arxiv.org/abs/2602.00386. Original paper copyright (c) 2026 the authors, licensed under
CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original authors is implied. See
Papers/arxiv_2602_00386/README.md. -/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.LinearAlgebra.Matrix.Permutation
public import Papers.arxiv_2602_00386.Randomized

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Randomized SVD, CUR, Sparse Sensor Placement, and Generalized Nyström

This module formalizes the Section 6 introduction, Section 6.1, and Section 7.2 of Karpowicz and
Strang, *Generalized Inverses of Matrix Products: From Fundamental Subspaces to Randomized
Decompositions* (`arXiv:2602.00386v1`, preprint dated 2026-01-30): column-space factorization
patterns and randomized SVD pseudoinverse/projector identities, selector-matrix representations and
Hamm–Huang exactness equivalences for CUR decompositions, pivoted QR and complete-pivoting LU
sparse sensor placement, and generalized Nyström low-rank and exact pseudoinverse approximations.

## Main declarations

- `Papers.arxiv_2602_00386.pinv_sketch_mul_eq_pinv_sketch_col`,
  `Papers.arxiv_2602_00386.randomized_svd_sketch`,
  `Papers.arxiv_2602_00386.randomized_svd_approx_orth_proj`,
  `Papers.arxiv_2602_00386.randomized_svd_orth_proj`,
  `Papers.arxiv_2602_00386.randomized_svd_oblique_not_orth_counterexample`: randomized SVD
  sketching identities, low-rank and exact orthogonal projectors, and full-matrix non-orthogonality
  counterexample.
- `Papers.arxiv_2602_00386.mul_submatrix_id_one_pinv_conjTranspose_mul`,
  `Papers.arxiv_2602_00386.pinvCurApprox_eq_self_iff_rank_eq`,
  `Papers.arxiv_2602_00386.pinv_eq_pinv_cur_iff_rank_eq`,
  `Papers.arxiv_2602_00386.cur_sketch_left_factor_counterexample`: selector-matrix CUR formulas,
  Hamm–Huang exactness equivalences, and left-factor counterexample.
- `Papers.arxiv_2602_00386.isOuterInverse_sensor_left`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_sensor_left`,
  `Papers.arxiv_2602_00386.sensor_mulVec_eq_self_of_rank_eq`,
  `Papers.arxiv_2602_00386.pinv_pivoted_qr_sensor`,
  `Papers.arxiv_2602_00386.pinv_lu_complete_pivoting`,
  `Papers.arxiv_2602_00386.pinv_lu_complete_pivoting_perm`,
  `Papers.arxiv_2602_00386.isOuterInverse_lu_sensor`,
  `Papers.arxiv_2602_00386.isReflexiveInverse_lu_sensor`,
  `Papers.arxiv_2602_00386.lu_sensor_mulVec_eq_self_of_rank_eq`: QR and LU sparse sensor
  placement and column-space vector recovery.
- `Papers.arxiv_2602_00386.isOuterInverse_gen_nystrom`,
  `Papers.arxiv_2602_00386.gen_nystrom_eq_self_of_rank_eq`,
  `Papers.arxiv_2602_00386.gen_nystrom_eq_self_iff_rank_eq`,
  `Papers.arxiv_2602_00386.nystrom_qr_formula`,
  `Papers.arxiv_2602_00386.gen_nystrom_rank_preserving_and_drop_witness`: generalized Nyström
  outer/reflexive inverses, rank characterization, thin-QR pseudoinverse formula, and rank-drop
  witness.

## Source correspondence

* Section 6 introduction (column-space factorization pattern and randomized SVD, lines 1262–1304)
  & Section 7.2.1 (line 1874): `pinv_sketch_mul_eq_pinv_sketch_col`,
  `pinv_sketch_mul_eq_pinv_sketch_col_transpose`, `randomized_svd_sketch`,
  `randomized_svd_sketch_transpose`, `randomized_svd_approx_orth_proj`,
  `randomized_svd_approx_orth_proj_transpose`, `randomized_svd_orth_proj`,
  `randomized_svd_orth_proj_transpose`, `randomized_svd_oblique_not_orth_counterexample`.
* Section 6 introduction & Section 7.2 (CUR & Hamm–Huang, lines 1306–1348, 1889):
  `submatrix_id_one_transpose_mul`, `submatrix_id_one_conjTranspose_mul`, `mul_submatrix_id_one`,
  `submatrix_id_one_conjTranspose_mul_mul`, `submatrix_id_one_transpose_mul_mul`,
  `mul_submatrix_id_one_pinv_conjTranspose_mul`, `pinvCurApprox_eq_self_iff_rank_eq`,
  `pinv_eq_pinv_cur_iff_rank_eq`, `cur_sketch_left_factor_counterexample`.
* Section 6.1 (Sparse sensor placement, QR and LU reconstruction displays, lines 1351–1455):
  `isOuterInverse_sensor_left`, `isOuterInverse_sensor_left_transpose`,
  `isReflexiveInverse_sensor_left`, `isReflexiveInverse_sensor_left_transpose`,
  `sensor_mulVec_eq_self_of_rank_eq`, `sensor_mulVec_eq_self_of_rank_eq_transpose`,
  `pinv_pivoted_qr_sensor`, `pinv_pivoted_qr_sensor_transpose`, `pinv_lu_complete_pivoting`,
  `pinv_lu_complete_pivoting_transpose`, `pinv_lu_complete_pivoting_perm`,
  `isOuterInverse_lu_sensor`, `isReflexiveInverse_lu_sensor`,
  `lu_sensor_mulVec_eq_self_of_rank_eq`.
* Section 6 introduction, Section 6.1 & Section 7.2 (Generalized Nyström approximation,
  lines 1255–1259, 1457–1482, 1882–1888): `isOuterInverse_gen_nystrom`,
  `isOuterInverse_gen_nystrom_transpose`, `gen_nystrom_eq_self_of_rank_eq`,
  `gen_nystrom_eq_self_of_rank_eq_transpose`, `gen_nystrom_eq_self_iff_rank_eq`,
  `nystrom_qr_formula`, `nystrom_qr_formula_transpose`,
  `gen_nystrom_rank_preserving_and_drop_witness`.

## Formalization notes

* Section 6 introduction (line 1293 of `mpk_gs_pseudoinverse_laa.tex`, `arXiv:2602.00386v1`): for
  `A * Q = Qbar * Rbar` with `Qbarᵀ * Qbar = 1`, the text writes that `A * (Qbarᵀ * A)⁺ * Qbarᵀ`
  is an orthogonal projector onto `C(Qbar)`. Without `C(A) ⊆ C(Qbar)`, `A * (Qbarᵀ * A)⁺ * Qbarᵀ`
  is idempotent with nullspace `N(Qbarᵀ)` (`randomized_svd_approx_orth_proj`) but need neither be
  symmetric nor have range `C(Qbar)` (`randomized_svd_oblique_not_orth_counterexample`); symmetry
  and range `C(Qbar)` hold unconditionally for the range-finder approximation `Qbar * Qbarᵀ * A`
  (`randomized_svd_approx_orth_proj`) and for `A` itself when `C(A) ⊆ C(Qbar)`
  (`randomized_svd_orth_proj`).
* Section 6 introduction (line 1325 of `mpk_gs_pseudoinverse_laa.tex`, `arXiv:2602.00386v1`): the
  CUR display prints `(A I_m(:, I))⁺ I_m(:, I) A I_n(:, J) (A I_n(:, J))⁺` rather than
  `(I_m(:, I)ᵀ A)⁺ I_m(:, I)ᵀ A I_n(:, J) (A I_n(:, J))⁺ = A(I, :)⁺ A(I, J) A(:, J)⁺`. Even for
  invertible `2 × 2` matrices with `P = Pᵀ`, using `A * P` fails
  (`cur_sketch_left_factor_counterexample`; repaired by `pinv_eq_pinv_cur_iff_rank_eq`).
-/

public section

namespace Papers.arxiv_2602_00386

open Matrix

private lemma eq_of_mulVec_eq {R k n : Type*} [Field R] [Fintype n] {M N : Matrix k n R}
    (h : ∀ x : n → R, M *ᵥ x = N *ᵥ x) : M = N := by
  classical
  ext i j; simpa only [mulVec_single_one, col_apply] using congrFun (h (Pi.single j 1)) i

private lemma rank_eq_card_of_conjTranspose_mul_eq_one {R m r : Type*} [Field R] [StarRing R]
    [Fintype m] [Fintype r] [DecidableEq r] {Qbar : Matrix m r R}
    (hQbar : Qbarᴴ * Qbar = 1) : Qbar.rank = Fintype.card r := by
  refine le_antisymm (by simpa using Qbar.rank_le_card_width) ?_
  calc Fintype.card r = (1 : Matrix r r R).rank := (rank_one).symm
    _ = (Qbarᴴ * Qbar).rank := by rw [hQbar]
    _ ≤ Qbar.rank := rank_mul_le_right Qbarᴴ Qbar

private lemma pinv_eq_conjTranspose_of_mul_eq_one {R m r : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype m] [Fintype r] [DecidableEq r]
    {Qbar : Matrix m r R} (hQbar : Qbarᴴ * Qbar = 1) : Qbar.pinv = Qbarᴴ := by
  rw [pinv_eq_of_col_rank_eq_card (rank_eq_card_of_conjTranspose_mul_eq_one hQbar), hQbar, inv_one,
    Matrix.one_mul]

private lemma mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one
    {R m : Type*} [CommRing R] [StarRing R] [Fintype m] [DecidableEq m]
    {P : Matrix m m R} (hP : Pᴴ * P = 1) : P * Pᴴ = 1 := by
  have hdet : IsUnit P.det := isUnit_iff_exists_inv'.mpr ⟨Pᴴ.det, by rw [← det_mul, hP, det_one]⟩
  calc P * Pᴴ = P * Pᴴ * (P * P⁻¹) := by rw [mul_nonsing_inv _ hdet, Matrix.mul_one]
    _ = P * (Pᴴ * P) * P⁻¹ := by simp only [Matrix.mul_assoc]
    _ = 1 := by rw [hP, Matrix.mul_one, mul_nonsing_inv _ hdet]

/-! ### Randomized SVD pseudoinverse and projector identities -/

section RandomizedSVD

variable {R m n p q r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n] [Fintype q] [Fintype r]

/-- **Column-space factorization pattern in randomized sketching.** When `A * Q = C * R₀` is a
full-rank factorization, `(Pᴴ * A).pinv * Pᴴ * (A * Q) * (A * Q).pinv =
(Pᴴ * A).pinv * Pᴴ * (C * C.pinv)`. -/
theorem pinv_sketch_mul_eq_pinv_sketch_col [Fintype p]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R)
    {C : Matrix m r R} {R₀ : Matrix r q R}
    (hAQ : A * Q = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    (Pᴴ * A).pinv * Pᴴ * (A * Q) * (A * Q).pinv = (Pᴴ * A).pinv * Pᴴ * (C * C.pinv) := by
  rw [hAQ, Matrix.mul_assoc ((Pᴴ * A).pinv * Pᴴ), pinv_mul_of_full_rank hC hR₀,
    mul_pinv_mul_of_full_rank hR₀]

/-- Transpose form of `pinv_sketch_mul_eq_pinv_sketch_col` over a trivial-star ordered field. -/
theorem pinv_sketch_mul_eq_pinv_sketch_col_transpose [TrivialStar R] [Fintype p]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R)
    {C : Matrix m r R} {R₀ : Matrix r q R}
    (hAQ : A * Q = C * R₀) (hC : C.rank = Fintype.card r) (hR₀ : R₀.rank = Fintype.card r) :
    (Pᵀ * A).pinv * Pᵀ * (A * Q) * (A * Q).pinv = (Pᵀ * A).pinv * Pᵀ * (C * C.pinv) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using
    pinv_sketch_mul_eq_pinv_sketch_col A P Q hAQ hC hR₀

/-- **Randomized SVD pseudoinverse sketch identity.** When `A * Q = Qbar * Rbar` with
`Qbarᴴ * Qbar = 1` and `Rbar.rank = Fintype.card r`, setting `P = Qbar` yields
`(Qbarᴴ * A).pinv * Qbarᴴ * (A * Q) * (A * Q).pinv = (Qbarᴴ * A).pinv * Qbarᴴ`. -/
theorem randomized_svd_sketch [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᴴ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    (Qbarᴴ * A).pinv * Qbarᴴ * (A * Q) * (A * Q).pinv = (Qbarᴴ * A).pinv * Qbarᴴ := by
  have hQr := rank_eq_card_of_conjTranspose_mul_eq_one hQbar
  rw [pinv_sketch_mul_eq_pinv_sketch_col A Qbar Q hAQ hQr hRbar,
    pinv_eq_conjTranspose_of_mul_eq_one hQbar, Matrix.mul_assoc, ← Matrix.mul_assoc Qbarᴴ Qbar,
    hQbar, Matrix.one_mul]

/-- Transpose form of `randomized_svd_sketch` over a trivial-star ordered field. -/
theorem randomized_svd_sketch_transpose [TrivialStar R] [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᵀ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    (Qbarᵀ * A).pinv * Qbarᵀ * (A * Q) * (A * Q).pinv = (Qbarᵀ * A).pinv * Qbarᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using randomized_svd_sketch A Q hAQ
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar

/-- **Unconditional low-rank randomized SVD projector and pseudoinverse identities.** Whenever
`A * Q = Qbar * Rbar` with `Qbarᴴ * Qbar = 1` and `Rbar.rank = Fintype.card r` (without assuming
`range A ≤ range Qbar`), `Qbarᴴ * A` has full row rank `Fintype.card r`, the range-finder
approximation `Qbar * Qbarᴴ * A` has exact Moore–Penrose pseudoinverse `(Qbarᴴ * A).pinv * Qbarᴴ`
and orthogonal range projector `(Qbar * Qbarᴴ * A) * ((Qbarᴴ * A).pinv * Qbarᴴ) = Qbar * Qbarᴴ`,
and `A * ((Qbarᴴ * A).pinv * Qbarᴴ)` is idempotent with nullspace `ker Qbarᴴ`. -/
theorem randomized_svd_approx_orth_proj [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᴴ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    (Qbarᴴ * A).rank = Fintype.card r ∧
      (Qbar * Qbarᴴ * A) * ((Qbarᴴ * A).pinv * Qbarᴴ) = Qbar * Qbarᴴ ∧
      (Qbar * Qbarᴴ * A).pinv = (Qbarᴴ * A).pinv * Qbarᴴ ∧
      IsIdempotentElem (A * ((Qbarᴴ * A).pinv * Qbarᴴ)) ∧
      LinearMap.ker (A * ((Qbarᴴ * A).pinv * Qbarᴴ)).mulVecLin = LinearMap.ker Qbarᴴ.mulVecLin := by
  have hQr := rank_eq_card_of_conjTranspose_mul_eq_one hQbar
  have hQAQ : (Qbarᴴ * A) * Q = Rbar := by
    rw [Matrix.mul_assoc, hAQ, ← Matrix.mul_assoc, hQbar, Matrix.one_mul]
  have hQArank : (Qbarᴴ * A).rank = Fintype.card r :=
    le_antisymm (Qbarᴴ * A).rank_le_card_height <| by
      calc Fintype.card r = Rbar.rank := hRbar.symm
        _ = ((Qbarᴴ * A) * Q).rank := by rw [hQAQ]
        _ ≤ (Qbarᴴ * A).rank := rank_mul_le_left (Qbarᴴ * A) Q
  have hQApinv : (Qbarᴴ * A) * (Qbarᴴ * A).pinv = 1 := mul_pinv_eq_one_of_rank_eq_card hQArank
  have hproj : (Qbar * Qbarᴴ * A) * ((Qbarᴴ * A).pinv * Qbarᴴ) = Qbar * Qbarᴴ := by
    calc (Qbar * Qbarᴴ * A) * ((Qbarᴴ * A).pinv * Qbarᴴ)
        = Qbar * ((Qbarᴴ * A) * (Qbarᴴ * A).pinv) * Qbarᴴ := by simp only [Matrix.mul_assoc]
      _ = Qbar * Qbarᴴ := by rw [hQApinv, Matrix.mul_one]
  have hpinv : (Qbar * Qbarᴴ * A).pinv = (Qbarᴴ * A).pinv * Qbarᴴ := by
    rw [Matrix.mul_assoc Qbar Qbarᴴ A, pinv_mul_of_full_rank hQr hQArank,
      pinv_eq_conjTranspose_of_mul_eq_one hQbar]
  have hOut : IsOuterInverse A ((Qbarᴴ * A).pinv * Qbarᴴ) := by
    rw [isOuterInverse_iff]
    calc ((Qbarᴴ * A).pinv * Qbarᴴ) * A * ((Qbarᴴ * A).pinv * Qbarᴴ)
        = ((Qbarᴴ * A).pinv * (Qbarᴴ * A) * (Qbarᴴ * A).pinv) * Qbarᴴ := by
            simp only [Matrix.mul_assoc]
      _ = (Qbarᴴ * A).pinv * Qbarᴴ := by rw [pinv_mul_self_mul_pinv]
  have hker :
      LinearMap.ker (A * ((Qbarᴴ * A).pinv * Qbarᴴ)).mulVecLin = LinearMap.ker Qbarᴴ.mulVecLin := by
    refine le_antisymm (fun x hx ↦ ?_) ?_
    · simp only [LinearMap.mem_ker, mulVecLin_apply] at hx ⊢
      calc Qbarᴴ *ᵥ x = ((Qbarᴴ * A) * (Qbarᴴ * A).pinv) *ᵥ (Qbarᴴ *ᵥ x) := by
            rw [hQApinv, one_mulVec]
        _ = Qbarᴴ *ᵥ ((A * ((Qbarᴴ * A).pinv * Qbarᴴ)) *ᵥ x) := by
            simp only [mulVec_mulVec, Matrix.mul_assoc]
        _ = 0 := by rw [hx, mulVec_zero]
    · rw [show A * ((Qbarᴴ * A).pinv * Qbarᴴ) = (A * (Qbarᴴ * A).pinv) * Qbarᴴ by
        simp only [Matrix.mul_assoc], mulVecLin_mul]
      exact LinearMap.ker_le_ker_comp _ _
  exact ⟨hQArank, hproj, hpinv, hOut.isIdempotentElem_mul_left, hker⟩

/-- Transpose form of `randomized_svd_approx_orth_proj` over a trivial-star ordered field. -/
theorem randomized_svd_approx_orth_proj_transpose [TrivialStar R] [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᵀ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    (Qbarᵀ * A).rank = Fintype.card r ∧
      (Qbar * Qbarᵀ * A) * ((Qbarᵀ * A).pinv * Qbarᵀ) = Qbar * Qbarᵀ ∧
      (Qbar * Qbarᵀ * A).pinv = (Qbarᵀ * A).pinv * Qbarᵀ ∧
      IsIdempotentElem (A * ((Qbarᵀ * A).pinv * Qbarᵀ)) ∧
      LinearMap.ker (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).mulVecLin = LinearMap.ker Qbarᵀ.mulVecLin := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using randomized_svd_approx_orth_proj A Q hAQ
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar

/-- **Exact randomized SVD pseudoinverse and orthogonal projector.** Under `A * Q = Qbar * Rbar`,
`Qbarᴴ * Qbar = 1`, and `Rbar.rank = Fintype.card r`, if additionally
`LinearMap.range A.mulVecLin ≤ LinearMap.range Qbar.mulVecLin`, then
`A.pinv = (Qbarᴴ * A).pinv * Qbarᴴ` and `A * ((Qbarᴴ * A).pinv * Qbarᴴ) = Qbar * Qbarᴴ`. -/
theorem randomized_svd_orth_proj [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᴴ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r)
    (hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range Qbar.mulVecLin) :
    A.pinv = (Qbarᴴ * A).pinv * Qbarᴴ ∧ A * ((Qbarᴴ * A).pinv * Qbarᴴ) = Qbar * Qbarᴴ := by
  have hQQA : Qbar * Qbarᴴ * A = A := eq_of_mulVec_eq fun x ↦ by
    obtain ⟨y, hy⟩ := hrange (LinearMap.mem_range_self A.mulVecLin x)
    have hy' : Qbar *ᵥ y = A *ᵥ x := hy
    calc (Qbar * Qbarᴴ * A) *ᵥ x = (Qbar * Qbarᴴ) *ᵥ (A *ᵥ x) := by rw [← mulVec_mulVec]
      _ = (Qbar * (Qbarᴴ * Qbar)) *ᵥ y := by rw [← hy', mulVec_mulVec, Matrix.mul_assoc]
      _ = A *ᵥ x := by rw [hQbar, Matrix.mul_one, hy']
  have happrox := randomized_svd_approx_orth_proj A Q hAQ hQbar hRbar
  exact ⟨(congrArg pinv hQQA).symm.trans happrox.2.2.1,
    (congrArg (· * ((Qbarᴴ * A).pinv * Qbarᴴ)) hQQA).symm.trans happrox.2.1⟩

/-- Transpose form of `randomized_svd_orth_proj` over a trivial-star ordered field. -/
theorem randomized_svd_orth_proj_transpose [TrivialStar R] [DecidableEq r]
    (A : Matrix m n R) (Q : Matrix n q R) {Qbar : Matrix m r R} {Rbar : Matrix r q R}
    (hAQ : A * Q = Qbar * Rbar) (hQbar : Qbarᵀ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r)
    (hrange : LinearMap.range A.mulVecLin ≤ LinearMap.range Qbar.mulVecLin) :
    A.pinv = (Qbarᵀ * A).pinv * Qbarᵀ ∧ A * ((Qbarᵀ * A).pinv * Qbarᵀ) = Qbar * Qbarᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using randomized_svd_orth_proj A Q hAQ
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar hrange

/-- Concrete `2 × 2` real counterexample showing that when `range A ≤ range Qbar` is omitted,
`A * Q = Qbar * Rbar`, `Qbarᵀ * Qbar = 1`, and `Rbar.rank = 1` do not make the full-matrix
projector `A * ((Qbarᵀ * A).pinv * Qbarᵀ)` symmetric or give it column space `range Qbar`. -/
theorem randomized_svd_oblique_not_orth_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 1], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Qbar : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Rbar : Matrix (Fin 1) (Fin 1) ℝ := Matrix.of ![![1]]
    A * Q = Qbar * Rbar ∧ Qbarᵀ * Qbar = 1 ∧ Rbar.rank = 1 ∧
      A * ((Qbarᵀ * A).pinv * Qbarᵀ) = Matrix.of ![![1, 0], ![1 / 2, 0]] ∧
      ¬ (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).IsSymm ∧
      LinearMap.range (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).mulVecLin ≠
        LinearMap.range Qbar.mulVecLin := by
  intro A Q Qbar Rbar
  have hAQ : A * Q = Qbar * Rbar := by
    ext i j; fin_cases i <;> fin_cases j <;>
      simp [A, Q, Qbar, Rbar, Matrix.mul_apply, Fin.sum_univ_two]
  have hQbarT : Qbarᵀ = Matrix.of ![![(1 : ℝ), 0]] := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i; fin_cases j <;> simp [Qbar]
  have hQbar : Qbarᵀ * Qbar = 1 := by
    ext i j; fin_cases i; fin_cases j
    rw [hQbarT, Matrix.mul_apply, Fin.sum_univ_two]; simp [Qbar]
  have hR1 : Rbar = 1 := by ext i j; fin_cases i; fin_cases j; simp [Rbar]
  have hRbar : Rbar.rank = 1 := by rw [hR1, rank_one, Fintype.card_fin]
  have hQtA : Qbarᵀ * A = Matrix.of ![![(1 : ℝ), 1]] := by
    ext i j; fin_cases i; fin_cases j <;>
      (rw [hQbarT, Matrix.mul_apply, Fin.sum_univ_two]; simp [A])
  let G : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![(1 / 2 : ℝ)], ![1 / 2]]
  have hQtA_pinv : (Qbarᵀ * A).pinv = G := by
    rw [hQtA]
    refine pinv_eq_iff_isMoorePenroseInverse.mpr ⟨?_, ?_, ?_, ?_⟩
    · ext i j; fin_cases i; fin_cases j <;> simp [G, Matrix.mul_apply] <;> norm_num
    · ext i j; fin_cases i <;> fin_cases j <;>
        simp [G, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    · exact IsHermitian.ext fun i j ↦ by fin_cases i; fin_cases j; simp [G]
    · exact IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [G, Matrix.mul_apply]
  have hE : A * ((Qbarᵀ * A).pinv * Qbarᵀ) = Matrix.of ![![(1 : ℝ), 0], ![1 / 2, 0]] := by
    rw [hQtA_pinv, hQbarT]; ext i j; fin_cases i <;> fin_cases j <;>
      (rw [Matrix.mul_apply, Fin.sum_univ_two]; simp [A, G, Matrix.mul_apply]); norm_num
  have hnsym : ¬ (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).IsSymm := by
    rw [hE]; intro hs
    have h01 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hs.eq
    simp at h01
  have hrg : LinearMap.range (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).mulVecLin ≠
      LinearMap.range Qbar.mulVecLin := fun h ↦ by
    have hmem : (![(1 : ℝ), 1 / 2] : Fin 2 → ℝ) ∈
        LinearMap.range (A * ((Qbarᵀ * A).pinv * Qbarᵀ)).mulVecLin :=
      ⟨![1, 0], by rw [hE]; ext i; fin_cases i <;> simp [mulVec, dotProduct]⟩
    obtain ⟨u, hu⟩ := h ▸ hmem
    have h1 := congrFun hu 1; simp [Qbar, mulVec, dotProduct] at h1
  exact ⟨hAQ, hQbar, hRbar, hE, hnsym, hrg⟩

end RandomizedSVD

/-! ### CUR selectors, Hamm–Huang exactness equivalences, and left-factor counterexample -/

section CURSketch

/-- Multiplying on the left by `((1 : Matrix m m R).submatrix id I)ᵀ` extracts `A.submatrix I id`.
-/
theorem submatrix_id_one_transpose_mul {R m n p : Type*} [Semiring R] [Fintype m] [DecidableEq m]
    (A : Matrix m n R) (I : p → m) :
    ((1 : Matrix m m R).submatrix id I)ᵀ * A = A.submatrix I id := by
  ext i j
  simp only [Matrix.mul_apply, transpose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  have hterm : ∀ a : m, (if a = I i then (1 : R) else 0) * A a j =
      if a = I i then A a j else 0 := fun a ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

/-- Multiplying on the left by `((1 : Matrix m m R).submatrix id I)ᴴ` extracts `A.submatrix I id`.
-/
theorem submatrix_id_one_conjTranspose_mul {R m n p : Type*} [Semiring R] [StarRing R]
    [Fintype m] [DecidableEq m] (A : Matrix m n R) (I : p → m) :
    ((1 : Matrix m m R).submatrix id I)ᴴ * A = A.submatrix I id := by
  ext i j
  simp only [Matrix.mul_apply, conjTranspose_apply, submatrix_apply, id_eq, Matrix.one_apply]
  have hterm : ∀ a : m, star (if a = I i then (1 : R) else 0) * A a j =
      if a = I i then A a j else 0 := fun a ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

/-- Multiplying on the right by `(1 : Matrix n n R).submatrix id J` extracts `A.submatrix id J`. -/
theorem mul_submatrix_id_one {R m n q : Type*} [Semiring R] [Fintype n] [DecidableEq n]
    (A : Matrix m n R) (J : q → n) :
    A * (1 : Matrix n n R).submatrix id J = A.submatrix id J := by
  ext i j
  simp only [Matrix.mul_apply, submatrix_apply, id_eq, Matrix.one_apply]
  have hterm : ∀ b : n, A i b * (if b = J j then (1 : R) else 0) =
      if b = J j then A i b else 0 := fun b ↦ by split_ifs <;> simp
  simp_rw [hterm]; rw [Finset.sum_ite_eq']; simp

/-- Two-sided selector extraction `Pᴴ * A * Q = A.submatrix I J`. -/
theorem submatrix_id_one_conjTranspose_mul_mul {R m n p q : Type*} [Semiring R] [StarRing R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    ((1 : Matrix m m R).submatrix id I)ᴴ * A * (1 : Matrix n n R).submatrix id J =
      A.submatrix I J := by
  rw [submatrix_id_one_conjTranspose_mul, mul_submatrix_id_one]; rfl

/-- Two-sided transpose selector extraction `Pᵀ * A * Q = A.submatrix I J`. -/
theorem submatrix_id_one_transpose_mul_mul {R m n p q : Type*} [Semiring R]
    [Fintype m] [Fintype n] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    ((1 : Matrix m m R).submatrix id I)ᵀ * A * (1 : Matrix n n R).submatrix id J =
      A.submatrix I J := by
  rw [submatrix_id_one_transpose_mul, mul_submatrix_id_one]; rfl

/-- Expresses `Matrix.pinvCurApprox A I J` via the selector sketch matrices
`P = (1 : Matrix m m R).submatrix id I` and `Q = (1 : Matrix n n R).submatrix id J`. -/
theorem mul_submatrix_id_one_pinv_conjTranspose_mul {R m n p q : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q] [DecidableEq m] [DecidableEq n]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    let P := (1 : Matrix m m R).submatrix id I
    let Q := (1 : Matrix n n R).submatrix id J
    A * Q * (Pᴴ * A * Q).pinv * Pᴴ * A = A.pinvCurApprox I J := by
  intro P Q
  rw [pinvCurApprox_def, Matrix.mul_assoc (A * Q * (Pᴴ * A * Q).pinv) Pᴴ A,
    submatrix_id_one_conjTranspose_mul_mul, submatrix_id_one_conjTranspose_mul,
    mul_submatrix_id_one]

/-- **Hamm–Huang CUR exact recovery equivalence.** Over a star-ordered field `R`,
`A.pinvCurApprox I J = A` (that is, `A.submatrix id J * (A.submatrix I J).pinv *
A.submatrix I id = A`) if and only if `(A.submatrix I J).rank = A.rank`. -/
theorem pinvCurApprox_eq_self_iff_rank_eq {R m n p q : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    A.pinvCurApprox I J = A ↔ (A.submatrix I J).rank = A.rank := by
  refine ⟨fun h ↦ le_antisymm (rank_submatrix_le A I J) ?_, pinvCurApprox_eq_self_of_rank_eq A I J⟩
  calc A.rank = (A.pinvCurApprox I J).rank := by rw [h]
    _ = (A.submatrix id J * (A.submatrix I J).pinv * A.submatrix I id).rank := by
          rw [pinvCurApprox_def]
    _ ≤ (A.submatrix id J * (A.submatrix I J).pinv).rank := rank_mul_le_left _ _
    _ ≤ (A.submatrix I J).pinv.rank := rank_mul_le_right _ _
    _ = (A.submatrix I J).rank := rank_pinv _

/-- **Hamm–Huang CUR pseudoinverse equivalence.** Over a star-ordered field `R`,
`(A.submatrix I id).pinv * A.submatrix I J * (A.submatrix id J).pinv = A.pinv` if and only if
`(A.submatrix I J).rank = A.rank`. -/
theorem pinv_eq_pinv_cur_iff_rank_eq {R m n p q : Type*}
    [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    (A.submatrix I id).pinv * A.submatrix I J * (A.submatrix id J).pinv = A.pinv ↔
      (A.submatrix I J).rank = A.rank := by
  classical
  let P : Matrix m p R := (1 : Matrix m m R).submatrix id I
  let Q : Matrix n q R := (1 : Matrix n n R).submatrix id J
  have hPA : Pᴴ * A = A.submatrix I id := submatrix_id_one_conjTranspose_mul A I
  have hAQ : A * Q = A.submatrix id J := mul_submatrix_id_one A J
  have hPAQ : Pᴴ * A * Q = A.submatrix I J := submatrix_id_one_conjTranspose_mul_mul A I J
  rw [← hPA, ← hAQ, ← hPAQ, pinv_eq_pinv_sketch_iff, ← rank_conjTranspose_mul_mul_eq_iff, hPAQ]

/-- Concrete `2 × 2` real selector-matrix counterexample showing that for `A = ![![1, 2], ![0, 1]]`,
`I = ![1, 0]`, and `J = ![0, 1]`, the rank-preserving CUR formula
`A.pinv = (Pᵀ * A).pinv * (Pᵀ * A * Q) * (A * Q).pinv` holds, whereas replacing `Pᵀ * A` by `A * P`
fails: `(A * P).pinv * (P * A * Q) * (A * Q).pinv ≠ A.pinv`. -/
theorem cur_sketch_left_factor_counterexample :
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, 2], ![0, 1]]
    let I : Fin 2 → Fin 2 := ![1, 0]
    let J : Fin 2 → Fin 2 := ![0, 1]
    let P : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id I
    let Q : Matrix (Fin 2) (Fin 2) ℝ := (1 : Matrix (Fin 2) (Fin 2) ℝ).submatrix id J
    (Pᵀ * A).rank = A.rank ∧ (A * Q).rank = A.rank ∧ (A.submatrix I J).rank = A.rank ∧
      A.pinv = (Pᵀ * A).pinv * (Pᵀ * A * Q) * (A * Q).pinv ∧
      (A * P).pinv * (P * A * Q) * (A * Q).pinv ≠ A.pinv := by
  intro A I J P Q
  have hPeq : P = Matrix.of ![![(0 : ℝ), 1], ![1, 0]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [P, I, Matrix.one_apply]
  have hQeq : Q = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [Q, J, Matrix.one_apply]
  have hAdet : A.det = 1 := by rw [det_fin_two]; simp [A]
  have hPdet : P.det = -1 := by rw [hPeq, det_fin_two]; simp
  have hPtA : (Pᵀ * A).rank = A.rank := by
    have hPtdet : Pᵀ.det ≠ 0 := by rw [det_transpose, hPdet]; norm_num
    rw [rank_mul_eq_right_of_isUnit_det Pᵀ A (isUnit_iff_ne_zero.mpr hPtdet)]
  have hAQ : (A * Q).rank = A.rank := by rw [hQeq, Matrix.mul_one]
  have hAIJ : (A.submatrix I J).rank = A.rank := by
    rw [← submatrix_id_one_transpose_mul_mul A I J,
      (rank_transpose_mul_mul_eq_iff A P Q).mpr ⟨hPtA, hAQ⟩]
  have hAinv : A.pinv = Matrix.of ![![(1 : ℝ), -2], ![0, 1]] := by
    rw [IsUnit.pinv_eq_inv ((isUnit_iff_isUnit_det A).mpr (by rw [hAdet]; exact isUnit_one))]
    exact inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_two])
  have hAPu : IsUnit (A * P) := by
    rw [isUnit_iff_isUnit_det, det_mul, hAdet, hPdet]; exact isUnit_iff_ne_zero.mpr (by norm_num)
  have hAPinv : (A * P).pinv = Matrix.of ![![(0 : ℝ), 1], ![1, -2]] := by
    rw [IsUnit.pinv_eq_inv hAPu]
    exact inv_eq_right_inv (by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, hPeq, Matrix.mul_apply, Fin.sum_univ_two])
  refine ⟨hPtA, hAQ, hAIJ,
    ((pinv_eq_pinv_sketch_transpose_iff A P Q).mpr ⟨hPtA, hAQ⟩).symm, fun hbad ↦ ?_⟩
  have hbad' := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 1) hbad
  rw [hQeq, Matrix.mul_one, Matrix.mul_one, hAPinv, hAinv] at hbad'
  simp [A, hPeq, Matrix.mul_apply, Fin.sum_univ_two] at hbad'

end CURSketch

/-! ### Sparse sensor placement (QR and LU pivoting) and generalized Nyström -/

section SensorAndNystrom

variable {R m n p q k r : Type*} [Field R] [PartialOrder R] [StarRing R] [StarOrderedRing R]
  [Fintype m] [Fintype n]

/-- **Unconditional `{2}`-inverse and idempotency for left sensor sketches.** For any `A` and
`P`, `(Pᴴ * A).pinv * Pᴴ` is an outer `{2}`-inverse of `A` and `A * ((Pᴴ * A).pinv * Pᴴ)` is
idempotent. -/
theorem isOuterInverse_sensor_left [Fintype p] (A : Matrix m n R) (P : Matrix m p R) :
    IsOuterInverse A ((Pᴴ * A).pinv * Pᴴ) ∧ IsIdempotentElem (A * ((Pᴴ * A).pinv * Pᴴ)) := by
  have hOut : IsOuterInverse A ((Pᴴ * A).pinv * Pᴴ) := by
    rw [isOuterInverse_iff]
    calc ((Pᴴ * A).pinv * Pᴴ) * A * ((Pᴴ * A).pinv * Pᴴ)
        = ((Pᴴ * A).pinv * (Pᴴ * A) * (Pᴴ * A).pinv) * Pᴴ := by simp only [Matrix.mul_assoc]
      _ = (Pᴴ * A).pinv * Pᴴ := by rw [pinv_mul_self_mul_pinv]
  exact ⟨hOut, hOut.isIdempotentElem_mul_left⟩

/-- Transpose form of `isOuterInverse_sensor_left` over a trivial-star ordered field. -/
theorem isOuterInverse_sensor_left_transpose [TrivialStar R] [Fintype p]
    (A : Matrix m n R) (P : Matrix m p R) :
    IsOuterInverse A ((Pᵀ * A).pinv * Pᵀ) ∧ IsIdempotentElem (A * ((Pᵀ * A).pinv * Pᵀ)) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isOuterInverse_sensor_left A P

/-- **Rank-preserving left sensor `{1,2}`-inverse.** When `(Pᴴ * A).rank = A.rank`,
`(Pᴴ * A).pinv * Pᴴ` is a reflexive `{1,2}`-inverse of `A` with
`((Pᴴ * A).pinv * Pᴴ) * A = A.pinv * A`. -/
theorem isReflexiveInverse_sensor_left [Fintype p] {A : Matrix m n R} {P : Matrix m p R}
    (hP : (Pᴴ * A).rank = A.rank) :
    IsReflexiveInverse A ((Pᴴ * A).pinv * Pᴴ) ∧ ((Pᴴ * A).pinv * Pᴴ) * A = A.pinv * A :=
  ⟨isReflexiveInverse_sketched_left hP,
    by rw [Matrix.mul_assoc, sketch_left_proj_eq_of_rank_eq hP]⟩

/-- Transpose form of `isReflexiveInverse_sensor_left` over a trivial-star ordered field. -/
theorem isReflexiveInverse_sensor_left_transpose [TrivialStar R] [Fintype p]
    {A : Matrix m n R} {P : Matrix m p R} (hP : (Pᵀ * A).rank = A.rank) :
    IsReflexiveInverse A ((Pᵀ * A).pinv * Pᵀ) ∧ ((Pᵀ * A).pinv * Pᵀ) * A = A.pinv * A :=
  ⟨isReflexiveInverse_sketched_left_transpose hP,
    by rw [Matrix.mul_assoc, sketch_left_proj_eq_of_rank_eq_transpose hP]⟩

/-- **Exact column-space observation recovery from rank-preserving sparse sensors.** When
`(Pᴴ * A).rank = A.rank`, every vector `y ∈ LinearMap.range A.mulVecLin` is reconstructed exactly
from its sketched samples `Pᴴ *ᵥ y` via `(A * (Pᴴ * A).pinv * Pᴴ) *ᵥ y = y`. -/
theorem sensor_mulVec_eq_self_of_rank_eq [Fintype p] {A : Matrix m n R} {P : Matrix m p R}
    {y : m → R} (hP : (Pᴴ * A).rank = A.rank) (hy : y ∈ LinearMap.range A.mulVecLin) :
    (A * (Pᴴ * A).pinv * Pᴴ) *ᵥ y = y := by
  obtain ⟨x, rfl⟩ := hy
  have hRefl := isReflexiveInverse_sketched_left hP
  calc (A * (Pᴴ * A).pinv * Pᴴ) *ᵥ (A *ᵥ x)
      = (A * ((Pᴴ * A).pinv * Pᴴ) * A) *ᵥ x := by simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = A *ᵥ x := by rw [hRefl.isInnerInverse.mul_mul_eq_self]

/-- Transpose form of `sensor_mulVec_eq_self_of_rank_eq` over a trivial-star ordered field. -/
theorem sensor_mulVec_eq_self_of_rank_eq_transpose [TrivialStar R] [Fintype p]
    {A : Matrix m n R} {P : Matrix m p R} {y : m → R}
    (hP : (Pᵀ * A).rank = A.rank) (hy : y ∈ LinearMap.range A.mulVecLin) :
    (A * (Pᵀ * A).pinv * Pᵀ) *ᵥ y = y := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using sensor_mulVec_eq_self_of_rank_eq
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP) hy

/-- **Pivoted QR sensor reconstruction.** For square `P : Matrix m m R` with `Pᴴ * P = 1`, if
`Aᴴ * P = Qbar * Rbar` with `Qbarᴴ * Qbar = 1` and `Rbar.rank = Fintype.card r`, then
`A.pinv = (Pᴴ * A).pinv * (Pᴴ * A * Qbar) * (A * Qbar).pinv = (Pᴴ * A).pinv * Pᴴ =
Qbar * Rbarᴴ.pinv * Pᴴ`. -/
theorem pinv_pivoted_qr_sensor [DecidableEq m] [Fintype r] [DecidableEq r]
    {A : Matrix m n R} {P : Matrix m m R} {Qbar : Matrix n r R} {Rbar : Matrix r m R}
    (hAP : Aᴴ * P = Qbar * Rbar) (hP : Pᴴ * P = 1)
    (hQbar : Qbarᴴ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    A.rank = Fintype.card r ∧ (Pᴴ * A).rank = A.rank ∧ (A * Qbar).rank = A.rank ∧
      A.pinv = (Pᴴ * A).pinv * (Pᴴ * A * Qbar) * (A * Qbar).pinv ∧
      A.pinv = (Pᴴ * A).pinv * Pᴴ ∧ A.pinv = Qbar * Rbarᴴ.pinv * Pᴴ := by
  have hPP := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hP
  have hPdet : IsUnit P.det := (isUnit_iff_isUnit_det P).mp ⟨⟨P, Pᴴ, hPP, hP⟩, rfl⟩
  have hPtdet : IsUnit Pᴴ.det := (isUnit_iff_isUnit_det Pᴴ).mp ⟨⟨Pᴴ, P, hP, hPP⟩, rfl⟩
  have hQr := rank_eq_card_of_conjTranspose_mul_eq_one hQbar
  have hQpinv := pinv_eq_conjTranspose_of_mul_eq_one hQbar
  have hQh_rank : Qbarᴴ.rank = Fintype.card r := by rwa [rank_conjTranspose]
  have hRh_rank : Rbarᴴ.rank = Fintype.card r := by rwa [rank_conjTranspose]
  have hPA : Pᴴ * A = Rbarᴴ * Qbarᴴ := by
    simpa only [conjTranspose_mul, conjTranspose_conjTranspose] using congrArg conjTranspose hAP
  have hA : A = P * Rbarᴴ * Qbarᴴ := by
    calc A = (P * Pᴴ) * A := by rw [hPP, Matrix.one_mul]
      _ = P * Rbarᴴ * Qbarᴴ := by rw [Matrix.mul_assoc, hPA, Matrix.mul_assoc]
  have hArank : A.rank = Fintype.card r := by
    have hPRh : (P * Rbarᴴ).rank = Fintype.card r := by
      rw [rank_mul_eq_right_of_isUnit_det P Rbarᴴ hPdet, hRh_rank]
    rw [hA, ← rank_conjTranspose, conjTranspose_mul, conjTranspose_conjTranspose,
      rank_mul_eq_right_of_rank_eq_card Qbar (P * Rbarᴴ)ᴴ hQr, rank_conjTranspose, hPRh]
  have hPArank : (Pᴴ * A).rank = A.rank := rank_mul_eq_right_of_isUnit_det Pᴴ A hPtdet
  have hAQ : A * Qbar = P * Rbarᴴ := by
    rw [hA, Matrix.mul_assoc (P * Rbarᴴ) Qbarᴴ Qbar, hQbar, Matrix.mul_one]
  have hAQrank : (A * Qbar).rank = A.rank := by
    rw [hAQ, rank_mul_eq_right_of_isUnit_det P Rbarᴴ hPdet, hRh_rank, hArank]
  have hPA_pinv : (Pᴴ * A).pinv = Qbar * Rbarᴴ.pinv := by
    rw [hPA, pinv_mul_of_full_rank hRh_rank hQh_rank, pinv_conjTranspose, hQpinv,
      conjTranspose_conjTranspose]
  have hAQ_pinv : (A * Qbar).pinv = Rbarᴴ.pinv * Pᴴ := by
    have h := (pinv_eq_mul_pinv_conjTranspose_mul_of_unitary (P * Rbarᴴ) hP
      (by simp : (1 : Matrix r r R)ᴴ * 1 = 1)).2
    simpa only [hAQ, conjTranspose_one, Matrix.mul_one, Matrix.one_mul, ← Matrix.mul_assoc Pᴴ P,
      hP] using h
  have hsketch := ((pinv_eq_pinv_sketch_iff A P Qbar).mpr ⟨hPArank, hAQrank⟩).symm
  have hApinv_QR : A.pinv = Qbar * Rbarᴴ.pinv * Pᴴ := by
    rw [hsketch, hPA_pinv, hAQ_pinv]
    calc (Qbar * Rbarᴴ.pinv) * (Pᴴ * A * Qbar) * (Rbarᴴ.pinv * Pᴴ)
        = Qbar * (Rbarᴴ.pinv * Rbarᴴ * Rbarᴴ.pinv) * Pᴴ := by
            rw [hPA]; simp only [Matrix.mul_assoc, hQbar, Matrix.mul_one]
      _ = Qbar * Rbarᴴ.pinv * Pᴴ := by rw [pinv_mul_self_mul_pinv]
  exact ⟨hArank, hPArank, hAQrank, hsketch, by rw [hApinv_QR, ← hPA_pinv], hApinv_QR⟩

/-- Transpose form of `pinv_pivoted_qr_sensor` over a trivial-star ordered field. -/
theorem pinv_pivoted_qr_sensor_transpose [TrivialStar R] [DecidableEq m] [Fintype r]
    [DecidableEq r] {A : Matrix m n R} {P : Matrix m m R} {Qbar : Matrix n r R}
    {Rbar : Matrix r m R} (hAP : Aᵀ * P = Qbar * Rbar) (hP : Pᵀ * P = 1)
    (hQbar : Qbarᵀ * Qbar = 1) (hRbar : Rbar.rank = Fintype.card r) :
    A.rank = Fintype.card r ∧ (Pᵀ * A).rank = A.rank ∧ (A * Qbar).rank = A.rank ∧
      A.pinv = (Pᵀ * A).pinv * (Pᵀ * A * Qbar) * (A * Qbar).pinv ∧
      A.pinv = (Pᵀ * A).pinv * Pᵀ ∧ A.pinv = Qbar * Rbarᵀ.pinv * Pᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_pivoted_qr_sensor
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hAP)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar

/-- **Complete-pivoting LU pseudoinverse formula.** When `B * A * D = L * U` with square unitary
`B, D` (`Bᴴ * B = 1`, `Dᴴ * D = 1`), `(L * U).rank = A.rank` and
`A.pinv = D * (L * U).pinv * B`. -/
theorem pinv_lu_complete_pivoting [DecidableEq m] [DecidableEq n] [Fintype k]
    {A : Matrix m n R} {B : Matrix m m R} {D : Matrix n n R}
    {L : Matrix m k R} {U : Matrix k n R}
    (hBAD : B * A * D = L * U) (hB : Bᴴ * B = 1) (hD : Dᴴ * D = 1) :
    (L * U).rank = A.rank ∧ A.pinv = D * (L * U).pinv * B := by
  have hBB := mul_conjTranspose_eq_one_of_conjTranspose_mul_eq_one hB
  simpa only [conjTranspose_conjTranspose, hBAD] using
    pinv_eq_mul_pinv_conjTranspose_mul_of_unitary A (P := Bᴴ) (Q := D)
      (by simpa only [conjTranspose_conjTranspose] using hBB) hD

/-- Transpose form of `pinv_lu_complete_pivoting` over a trivial-star ordered field. -/
theorem pinv_lu_complete_pivoting_transpose [TrivialStar R] [DecidableEq m] [DecidableEq n]
    [Fintype k] {A : Matrix m n R} {B : Matrix m m R} {D : Matrix n n R}
    {L : Matrix m k R} {U : Matrix k n R}
    (hBAD : B * A * D = L * U) (hB : Bᵀ * B = 1) (hD : Dᵀ * D = 1) :
    (L * U).rank = A.rank ∧ A.pinv = D * (L * U).pinv * B := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using pinv_lu_complete_pivoting hBAD
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hB)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hD)

/-- **Permutation-matrix specialization of complete-pivoting LU pseudoinverse.** When
`σ.permMatrix R * A * τ.permMatrix R = L * U`, `(L * U).rank = A.rank` and
`A.pinv = τ.permMatrix R * (L * U).pinv * σ.permMatrix R`. -/
theorem pinv_lu_complete_pivoting_perm [DecidableEq m] [DecidableEq n] [Fintype k]
    {A : Matrix m n R} (σ : Equiv.Perm m) (τ : Equiv.Perm n)
    {L : Matrix m k R} {U : Matrix k n R}
    (hBAD : σ.permMatrix R * A * τ.permMatrix R = L * U) :
    (L * U).rank = A.rank ∧ A.pinv = τ.permMatrix R * (L * U).pinv * σ.permMatrix R :=
  pinv_lu_complete_pivoting hBAD
    (by rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one])
    (by rw [conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one])

/-- **Unconditional `{2}`-inverse and idempotency for generalized Nyström sketches.** For any
`P : Matrix m p R` and `Q : Matrix n q R`, `Q * (Pᴴ * A * Q).pinv * Pᴴ` is an outer `{2}`-inverse
of `A`, and `A * G` and `G * A` are idempotent. -/
theorem isOuterInverse_gen_nystrom [Fintype p] [Fintype q]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    let G := Q * (Pᴴ * A * Q).pinv * Pᴴ
    IsOuterInverse A G ∧ IsIdempotentElem (A * G) ∧ IsIdempotentElem (G * A) := by
  intro G
  have hOut : IsOuterInverse A G := by
    rw [isOuterInverse_iff]
    calc (Q * (Pᴴ * A * Q).pinv * Pᴴ) * A * (Q * (Pᴴ * A * Q).pinv * Pᴴ)
        = Q * ((Pᴴ * A * Q).pinv * (Pᴴ * A * Q) * (Pᴴ * A * Q).pinv) * Pᴴ := by
            simp only [Matrix.mul_assoc]
      _ = G := by rw [pinv_mul_self_mul_pinv]
  exact ⟨hOut, hOut.isIdempotentElem_mul_left, hOut.isIdempotentElem_mul_right⟩

/-- Transpose form of `isOuterInverse_gen_nystrom` over a trivial-star ordered field. -/
theorem isOuterInverse_gen_nystrom_transpose [TrivialStar R] [Fintype p] [Fintype q]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    let G := Q * (Pᵀ * A * Q).pinv * Pᵀ
    IsOuterInverse A G ∧ IsIdempotentElem (A * G) ∧ IsIdempotentElem (G * A) := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using isOuterInverse_gen_nystrom A P Q

/-- **Unconditional `{2}`-inverse and idempotency for LU sensor placement.** For any row sketch
`Bp : Matrix p m R` and column sketch `Dq : Matrix n q R`, `Dq * (Bp * A * Dq).pinv * Bp` is an
outer `{2}`-inverse of `A` and `A * (Dq * (Bp * A * Dq).pinv * Bp)` is idempotent. -/
theorem isOuterInverse_lu_sensor [Fintype p] [Fintype q]
    (A : Matrix m n R) (Bp : Matrix p m R) (Dq : Matrix n q R) :
    let G := Dq * (Bp * A * Dq).pinv * Bp
    IsOuterInverse A G ∧ IsIdempotentElem (A * G) := by
  have h := isOuterInverse_gen_nystrom A Bpᴴ Dq
  rw [conjTranspose_conjTranspose] at h
  exact ⟨h.1, h.2.1⟩

/-- **Rank-preserving LU sensor `{1,2}`-inverse.** When `(Bp * A).rank = A.rank` and
`(A * Dq).rank = A.rank`, `Dq * (Bp * A * Dq).pinv * Bp` is a reflexive `{1,2}`-inverse of `A`
satisfying exact reconstruction `A * (Dq * (Bp * A * Dq).pinv * Bp) * A = A`. -/
theorem isReflexiveInverse_lu_sensor [Fintype p] [Fintype q]
    {A : Matrix m n R} {Bp : Matrix p m R} {Dq : Matrix n q R}
    (hB : (Bp * A).rank = A.rank) (hD : (A * Dq).rank = A.rank) :
    let G := Dq * (Bp * A * Dq).pinv * Bp
    IsReflexiveInverse A G ∧ A * G * A = A := by
  have hRefl : IsReflexiveInverse A (Dq * (Bp * A * Dq).pinv * Bp) := by
    simpa only [conjTranspose_conjTranspose] using
      isReflexiveInverse_nystrom_sketch (P := Bpᴴ) (Q := Dq)
        (by simpa only [conjTranspose_conjTranspose] using hB) hD
  exact ⟨hRefl, hRefl.isInnerInverse.mul_mul_eq_self⟩

/-- **Exact column-space observation recovery from rank-preserving LU sensors.** When
`(Bp * A).rank = A.rank` and `(A * Dq).rank = A.rank`, every vector
`y ∈ LinearMap.range A.mulVecLin` satisfies `(A * Dq * (Bp * A * Dq).pinv * Bp) *ᵥ y = y`. -/
theorem lu_sensor_mulVec_eq_self_of_rank_eq [Fintype p] [Fintype q]
    {A : Matrix m n R} {Bp : Matrix p m R} {Dq : Matrix n q R} {y : m → R}
    (hB : (Bp * A).rank = A.rank) (hD : (A * Dq).rank = A.rank)
    (hy : y ∈ LinearMap.range A.mulVecLin) :
    (A * Dq * (Bp * A * Dq).pinv * Bp) *ᵥ y = y := by
  obtain ⟨x, rfl⟩ := hy
  have hLU := (isReflexiveInverse_lu_sensor hB hD).2
  calc (A * Dq * (Bp * A * Dq).pinv * Bp) *ᵥ (A *ᵥ x)
      = (A * (Dq * (Bp * A * Dq).pinv * Bp) * A) *ᵥ x := by
          simp only [mulVec_mulVec, Matrix.mul_assoc]
    _ = A *ᵥ x := by rw [hLU]

/-- **Exact generalized Nyström recovery under rank preservation.** When `(Pᴴ * A).rank = A.rank`
and `(A * Q).rank = A.rank`, `(A * Q) * (Pᴴ * A * Q).pinv * (Pᴴ * A) = A`. -/
theorem gen_nystrom_eq_self_of_rank_eq [Fintype p] [Fintype q]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    (hP : (Pᴴ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank) :
    (A * Q) * (Pᴴ * A * Q).pinv * (Pᴴ * A) = A := by
  simpa only [Matrix.mul_assoc] using
    (isReflexiveInverse_nystrom_sketch hP hQ).isInnerInverse.mul_mul_eq_self

/-- Transpose form of `gen_nystrom_eq_self_of_rank_eq` over a trivial-star ordered field. -/
theorem gen_nystrom_eq_self_of_rank_eq_transpose [TrivialStar R] [Fintype p] [Fintype q]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    (hP : (Pᵀ * A).rank = A.rank) (hQ : (A * Q).rank = A.rank) :
    (A * Q) * (Pᵀ * A * Q).pinv * (Pᵀ * A) = A := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using gen_nystrom_eq_self_of_rank_eq
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hP) hQ

/-- **Rank characterization of exact generalized Nyström recovery.**
`(A * Q) * (Pᴴ * A * Q).pinv * (Pᴴ * A) = A` if and only if
`(Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank`. -/
theorem gen_nystrom_eq_self_iff_rank_eq [Fintype p] [Fintype q]
    (A : Matrix m n R) (P : Matrix m p R) (Q : Matrix n q R) :
    (A * Q) * (Pᴴ * A * Q).pinv * (Pᴴ * A) = A ↔
      (Pᴴ * A).rank = A.rank ∧ (A * Q).rank = A.rank := by
  refine ⟨fun h ↦ (rank_conjTranspose_mul_mul_eq_iff A P Q).mp (le_antisymm
    ((rank_mul_le_left _ _).trans (rank_mul_le_right _ _)) ?_),
    fun ⟨hP, hQ⟩ ↦ gen_nystrom_eq_self_of_rank_eq hP hQ⟩
  calc A.rank = ((A * Q) * (Pᴴ * A * Q).pinv * (Pᴴ * A)).rank := by rw [h]
    _ ≤ ((A * Q) * (Pᴴ * A * Q).pinv).rank := rank_mul_le_left _ _
    _ ≤ (Pᴴ * A * Q).pinv.rank := rank_mul_le_right _ _
    _ = (Pᴴ * A * Q).rank := rank_pinv _

/-- **Thin-QR generalized Nyström pseudoinverse identity.** If `Pᴴ * A * Q = Qbar * Rbar` with
`Qbarᴴ * Qbar = 1` and `Rbar.rank = Fintype.card r`, then
`Q * (Pᴴ * A * Q).pinv * Pᴴ = (Q * Rbar.pinv) * (P * Qbar)ᴴ`. -/
theorem nystrom_qr_formula [Fintype p] [Fintype q] [Fintype r] [DecidableEq r]
    {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    {Qbar : Matrix p r R} {Rbar : Matrix r q R}
    (hPAQ : Pᴴ * A * Q = Qbar * Rbar) (hQbar : Qbarᴴ * Qbar = 1)
    (hRbar : Rbar.rank = Fintype.card r) :
    Q * (Pᴴ * A * Q).pinv * Pᴴ = (Q * Rbar.pinv) * (P * Qbar)ᴴ := by
  have hQr := rank_eq_card_of_conjTranspose_mul_eq_one hQbar
  rw [hPAQ, pinv_mul_of_full_rank hQr hRbar, pinv_eq_conjTranspose_of_mul_eq_one hQbar,
    conjTranspose_mul]
  simp only [Matrix.mul_assoc]

/-- Transpose form of `nystrom_qr_formula` over a trivial-star ordered field. -/
theorem nystrom_qr_formula_transpose [TrivialStar R] [Fintype p] [Fintype q] [Fintype r]
    [DecidableEq r] {A : Matrix m n R} {P : Matrix m p R} {Q : Matrix n q R}
    {Qbar : Matrix p r R} {Rbar : Matrix r q R}
    (hPAQ : Pᵀ * A * Q = Qbar * Rbar) (hQbar : Qbarᵀ * Qbar = 1)
    (hRbar : Rbar.rank = Fintype.card r) :
    Q * (Pᵀ * A * Q).pinv * Pᵀ = (Q * Rbar.pinv) * (P * Qbar)ᵀ := by
  simpa only [conjTranspose_eq_transpose_of_trivial] using nystrom_qr_formula
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hPAQ)
    (by simpa only [conjTranspose_eq_transpose_of_trivial] using hQbar) hRbar

/-- Concrete `2 × 3` generalized Nyström witness comparing rank-preserving exact `{1,2}`-inverse
recovery (`G₁`) with rank-dropping strict `{2}`-inverse approximation (`G₀`). -/
theorem gen_nystrom_rank_preserving_and_drop_witness :
    let A : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, 0, 1], ![0, 2, 0]]
    let P₁ : Matrix (Fin 2) (Fin 2) ℝ := 1
    let Q₁ : Matrix (Fin 3) (Fin 2) ℝ := Matrix.of ![![1, 0], ![0, 1], ![0, 0]]
    let G₁ := Q₁ * (P₁ᵀ * A * Q₁).pinv * P₁ᵀ
    let P₀ : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of ![![1], ![0]]
    let Q₀ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of ![![1], ![0], ![0]]
    let G₀ := Q₀ * (P₀ᵀ * A * Q₀).pinv * P₀ᵀ
    (P₁ᵀ * A).rank = A.rank ∧ (A * Q₁).rank = A.rank ∧
      IsReflexiveInverse A G₁ ∧ (A * Q₁) * (P₁ᵀ * A * Q₁).pinv * (P₁ᵀ * A) = A ∧
      (P₀ᵀ * A).rank < A.rank ∧ (A * Q₀).rank < A.rank ∧
      IsOuterInverse A G₀ ∧ ¬ IsInnerInverse A G₀ ∧
      (A * Q₀) * (P₀ᵀ * A * Q₀).pinv * (P₀ᵀ * A) ≠ A ∧ G₀.rank < A.rank := by
  intro A P₁ Q₁ G₁ P₀ Q₀ G₀
  have hArank : A.rank = 2 := by
    refine le_antisymm (by simpa using A.rank_le_card_height) ?_
    have hmul : A * Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 0]] = 1 := by
      ext i j; fin_cases i <;> fin_cases j <;> simp [A, Matrix.mul_apply, Fin.sum_univ_three]
    calc 2 = (1 : Matrix (Fin 2) (Fin 2) ℝ).rank := by simp
      _ = (A * Matrix.of ![![(1 : ℝ), 0], ![0, 1 / 2], ![0, 0]]).rank := by rw [hmul]
      _ ≤ A.rank := rank_mul_le_left _ _
  have hP₁ : (P₁ᵀ * A).rank = A.rank := by simp [P₁]
  have hAQ₁_mat : A * Q₁ = Matrix.of ![![(1 : ℝ), 0], ![0, 2]] := by
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, Q₁, Matrix.mul_apply, Fin.sum_univ_three]
  have hAQ₁ : (A * Q₁).rank = A.rank := by
    have hdet : (A * Q₁).det ≠ 0 := by rw [hAQ₁_mat, det_fin_two]; simp
    rw [show (A * Q₁).rank = Fintype.card (Fin 2) from rank_of_det_ne_zero hdet,
      Fintype.card_fin, hArank]
  have hP₀rank : (P₀ᵀ * A).rank < A.rank :=
    lt_of_le_of_lt (by simpa using (P₀ᵀ * A).rank_le_card_height) (by omega)
  have hQ₀rank : (A * Q₀).rank < A.rank :=
    lt_of_le_of_lt (by simpa using (A * Q₀).rank_le_card_width) (by omega)
  have hP₀T : P₀ᵀ = Matrix.of ![![(1 : ℝ), 0]] := by
    ext i j; rw [Matrix.transpose_apply]; fin_cases i; fin_cases j <;> simp [P₀]
  have hP₀AQ₀ : P₀ᵀ * A * Q₀ = 1 := by
    rw [hP₀T]; ext i j; fin_cases i; fin_cases j
    rw [Matrix.mul_apply, Fin.sum_univ_three]
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    simp [A, Q₀]
  have hG₀eq : G₀ = Matrix.of ![![(1 : ℝ), 0], ![0, 0], ![0, 0]] := by
    dsimp only [G₀]; rw [hP₀AQ₀, pinv_one, Matrix.mul_one, hP₀T]
    ext i j; fin_cases i <;> fin_cases j <;> (rw [Matrix.mul_apply]; simp [Q₀])
  have hNotIn₀ : ¬ IsInnerInverse A G₀ := by
    rw [isInnerInverse_iff, hG₀eq]; intro h
    have h11 := congrArg (fun M : Matrix (Fin 2) (Fin 3) ℝ ↦ M 1 1) h
    simp [A, Matrix.mul_apply, Fin.sum_univ_two] at h11
  have hG₀rank : G₀.rank < A.rank := by
    have hle : G₀.rank ≤ Q₀.rank := (rank_mul_le_left _ _).trans (rank_mul_le_left _ _)
    have hQ : Q₀.rank ≤ 1 := by simpa using Q₀.rank_le_card_width
    omega
  exact ⟨hP₁, hAQ₁, isReflexiveInverse_nystrom_sketch_transpose hP₁ hAQ₁,
    gen_nystrom_eq_self_of_rank_eq_transpose hP₁ hAQ₁, hP₀rank, hQ₀rank,
    (isOuterInverse_gen_nystrom_transpose A P₀ Q₀).1, hNotIn₀,
    fun h ↦ hNotIn₀ (isInnerInverse_iff.mpr (by simpa only [G₀, Matrix.mul_assoc] using h)),
    hG₀rank⟩

end SensorAndNystrom

end Papers.arxiv_2602_00386

end
