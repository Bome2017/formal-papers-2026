module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Susana Lopez-Moreno, June-Ho Lee, Taehyeong
   Kim, "Tensor CUR Decomposition under the Linear-Map-Based Tensor-Tensor Multiplication",
   arXiv:2602.09539 (v1), https://arxiv.org/abs/2602.09539v1, DOI:
   https://doi.org/10.1109/LSP.2026.3711540. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import TauCeti.Analysis.InnerProductSpace.MoorePenrose
public import TauCeti.Analysis.Matrix.EuclideanLin

import TauCeti.Analysis.OperatorIdeal.ApproximationNumber.EckartYoung
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Matrix Pseudoinverse and CUR Perturbation Bounds

This module proves the matrix-level spectral-norm (`Matrix.Norms.L2Operator`) perturbation bounds
used slice-wise in the $*_M$-CUR tensor perturbation analysis
(`main.tex`):

1. **Submatrix spectral-norm monotonicity**: `‖A.submatrix I J‖ ≤ ‖A‖` for injective `I, J`.
2. **Orthogonal projector bounds and Wedin's pseudoinverse perturbation bound**:
   `‖1 - U * U.pinv‖ ≤ 1`, `‖1 - U.pinv * U‖ ≤ 1`, Wedin's exact identity for `B.pinv - A.pinv`,
   and `‖B.pinv - A.pinv‖ ≤ (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖`.
3. **Singular value formula for `‖U.pinv‖` and Weyl gap bound**:
   `‖U.pinv‖ = (U.toEuclideanLin.singularValues (U.rank - 1))⁻¹` (`1 ≤ U.rank`), implying
   `‖U_E.pinv‖ ≤ 2 * ‖U.pinv‖` under `2 * μ * ‖U_E - U‖ < σ_{r-1}(U)` (`μ ≥ 1`) and rank
   preservation (which is automatic in the square `r × r` full-rank case).
4. **Matrix CUR perturbation bound (Hamm and Huang)**: quadratic and `‖E‖ ≤ 1` linear bounds for
   `‖A - (A + E).pinvCurApprox I J‖` with constant `matrixCurPerturbConst ‖C‖ ‖U.pinv‖ ‖R‖`.

## Main declarations

- `Papers.arxiv_2602_09539.l2_opNorm_submatrix_le_of_injective`,
  `Papers.arxiv_2602_09539.l2_opNorm_submatrix_finset_le`.
- `Papers.arxiv_2602_09539.l2_opNorm_one_sub_mul_pinv_le_one`,
  `Papers.arxiv_2602_09539.l2_opNorm_one_sub_pinv_mul_le_one`,
  `Papers.arxiv_2602_09539.pinv_sub_pinv_eq`,
  `Papers.arxiv_2602_09539.l2_opNorm_pinv_sub_pinv_le`,
  `Papers.arxiv_2602_09539.l2_opNorm_pinv_sub_pinv_le_three_mul`.
- `Papers.arxiv_2602_09539.toEuclideanLin_pinv`,
  `Papers.arxiv_2602_09539.l2_opNorm_pinv_eq_inv_singularValues`,
  `Papers.arxiv_2602_09539.l2_opNorm_pinv_le_two_mul_of_rank_eq_of_lt`,
  `Papers.arxiv_2602_09539.rank_eq_of_card_eq_of_lt`.
- `Papers.arxiv_2602_09539.matrixCurPerturbConst`,
  `Papers.arxiv_2602_09539.l2_opNorm_sub_pinvCurApprox_le_submatrix`,
  `Papers.arxiv_2602_09539.l2_opNorm_sub_pinvCurApprox_le_quadratic`,
  `Papers.arxiv_2602_09539.l2_opNorm_sub_pinvCurApprox_le`,
  `Papers.arxiv_2602_09539.l2_opNorm_sub_pinvCurApprox_finset_le`.

## Source correspondence

- Section 3.1, `\label{thm:perturbation_CUR}` (`main.tex`, lines
  264–290): frontal-slice matrix CUR perturbation inequality invoking Hamm and Huang (2021).

## Formalization Notes

None in this matrix-level module; see `README.md#formalization-notes` for the missing
rank-preservation and small-perturbation hypotheses in the tensor-level statement.
-/

@[expose] public section

namespace Papers.arxiv_2602_09539

open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace ComplexOrder

variable {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n] [DecidableEq n]

/-! ### 1. Submatrix Spectral Norm Bounds -/

section Submatrix

/-- Extracting a submatrix along injective row and column index maps does not increase the
matrix spectral (`L²` operator) norm. -/
theorem l2_opNorm_submatrix_le_of_injective {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq κ] (A : Matrix m n 𝕜) {I : ι → m} {J : κ → n}
    (hI : Function.Injective I) (hJ : Function.Injective J) :
    ‖A.submatrix I J‖ ≤ ‖A‖ := by
  classical
  let Tsub := (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := ι) (n := κ)).trans
    LinearMap.toContinuousLinearMap (A.submatrix I J)
  let TA := (Matrix.toEuclideanLin (𝕜 := 𝕜) (m := m) (n := n)).trans
    LinearMap.toContinuousLinearMap A
  rw [Matrix.l2_opNorm_def, Matrix.l2_opNorm_def]
  change ‖Tsub‖ ≤ ‖TA‖
  refine ContinuousLinearMap.opNorm_le_bound Tsub (norm_nonneg TA) fun x ↦ ?_
  let eJ : κ ↪ n := ⟨J, hJ⟩
  let xExt : EuclideanSpace 𝕜 n := LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 eJ x
  have hcoord : ∀ i : ι, Tsub x i = TA xExt (I i) := fun i ↦ by
    change ((A.submatrix I J) *ᵥ x.ofLp) i = (A *ᵥ xExt.ofLp) (I i)
    simp only [Matrix.mulVec, dotProduct, Matrix.submatrix_apply]
    exact (LinearIsometry.sum_mul_piLpExtendByZero eJ x (A (I i))).symm
  have hnorm_le : ‖Tsub x‖ ≤ ‖TA xExt‖ := by
    refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
    rw [EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq]
    calc ∑ i : ι, ‖Tsub x i‖ ^ 2
        = ∑ i : ι, ‖TA xExt (I i)‖ ^ 2 := Finset.sum_congr rfl fun i _ ↦ by rw [hcoord i]
      _ = ∑ a ∈ Finset.univ.image I, ‖TA xExt a‖ ^ 2 :=
          (Finset.sum_image (f := fun a ↦ ‖TA xExt a‖ ^ 2) fun a _ b _ hab ↦ hI hab).symm
      _ ≤ ∑ a : m, ‖TA xExt a‖ ^ 2 :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun _ _ _ ↦ sq_nonneg _
  exact hnorm_le.trans ((TA.le_opNorm xExt).trans_eq
    (congrArg (‖TA‖ * ·) ((LinearIsometry.piLpExtendByZero 2 𝕜 𝕜 eJ).norm_map x)))

/-- Extracting a `Finset`-indexed submatrix does not increase the spectral norm. -/
theorem l2_opNorm_submatrix_finset_le (A : Matrix m n 𝕜) (I : Finset m) (J : Finset n) :
    ‖A.submatrix ((↑) : I → m) ((↑) : J → n)‖ ≤ ‖A‖ :=
  l2_opNorm_submatrix_le_of_injective A Subtype.val_injective Subtype.val_injective

end Submatrix

/-! ### 2. Orthogonal Projector Norms and Wedin's Pseudoinverse Bound -/

section Wedin

private lemma l2_opNorm_mul₃_le {p q r s : Type*} [Fintype p] [Fintype q] [Fintype r] [Fintype s]
    [DecidableEq q] [DecidableEq r] [DecidableEq s] {b : ℝ}
    (X : Matrix p q 𝕜) (Y : Matrix q r 𝕜) (Z : Matrix r s 𝕜) (hb : ‖Y‖ ≤ b) :
    ‖X * Y * Z‖ ≤ b * ‖X‖ * ‖Z‖ := by
  calc ‖X * Y * Z‖ ≤ ‖X * Y‖ * ‖Z‖ := Matrix.l2_opNorm_mul _ _
    _ ≤ (‖X‖ * ‖Y‖) * ‖Z‖ := mul_le_mul_of_nonneg_right (Matrix.l2_opNorm_mul _ _) (norm_nonneg _)
    _ ≤ (‖X‖ * b) * ‖Z‖ := by gcongr
    _ = b * ‖X‖ * ‖Z‖ := by ring

private lemma l2_opNorm_one_sub_le_one_of_proj {k : Type*} [Fintype k] [DecidableEq k]
    {P : Matrix k k 𝕜} (hHerm : P.IsHermitian) (hIdem : P * P = P) :
    ‖(1 : Matrix k k 𝕜) - P‖ ≤ 1 := by
  let Q := (1 : Matrix k k 𝕜) - P
  have hQHerm : Q.IsHermitian := Matrix.isHermitian_one.sub hHerm
  have hQIdem : Q * Q = Q := by
    simp only [Q, Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hIdem]; abel
  let T := Matrix.toEuclideanCLM (𝕜 := 𝕜) Q
  rw [Matrix.cstar_norm_def]
  change ‖T‖ ≤ 1
  refine ContinuousLinearMap.opNorm_le_bound T zero_le_one fun x ↦ ?_
  rw [one_mul]
  have hTT : T (T x) = T x := by rw [← mul_apply_eq_comp, ← map_mul, hQIdem]
  have hAdj : T.adjoint = T := by rw [Matrix.adjoint_toEuclideanCLM, hQHerm.eq]
  have hsq : ‖T x‖ ^ 2 ≤ ‖x‖ * ‖T x‖ := by
    calc ‖T x‖ ^ 2 = ‖⟪T x, T x⟫_𝕜‖ := by
          rw [inner_self_eq_norm_sq_to_K, norm_pow, RCLike.norm_ofReal,
            abs_of_nonneg (norm_nonneg _)]
      _ = ‖⟪x, T x⟫_𝕜‖ := by
          rw [← ContinuousLinearMap.adjoint_inner_right T x (T x), hAdj, hTT]
      _ ≤ ‖x‖ * ‖T x‖ := norm_inner_le_norm x (T x)
  rcases eq_or_lt_of_le (norm_nonneg (T x)) with h0 | hpos
  · rw [← h0]; exact norm_nonneg x
  · exact le_of_mul_le_mul_right (by linarith [sq (‖T x‖)]) hpos

omit [DecidableEq n] in
/-- The complementary orthogonal projector `1 - U * U.pinv` has spectral norm at most `1`. -/
theorem l2_opNorm_one_sub_mul_pinv_le_one [DecidableEq m] (U : Matrix m n 𝕜) :
    ‖(1 : Matrix m m 𝕜) - U * U.pinv‖ ≤ 1 :=
  l2_opNorm_one_sub_le_one_of_proj (Matrix.isHermitian_mul_pinv U)
    (by rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self])

/-- The complementary orthogonal projector `1 - U.pinv * U` has spectral norm at most `1`. -/
theorem l2_opNorm_one_sub_pinv_mul_le_one (U : Matrix m n 𝕜) :
    ‖(1 : Matrix n n 𝕜) - U.pinv * U‖ ≤ 1 :=
  l2_opNorm_one_sub_le_one_of_proj (Matrix.isHermitian_pinv_mul U)
    (by rw [← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv])

/-- **Wedin's exact pseudoinverse difference identity** for arbitrary rectangular matrices
`A, B : Matrix m n 𝕜`. -/
theorem pinv_sub_pinv_eq [DecidableEq m] (A B : Matrix m n 𝕜) :
    B.pinv - A.pinv =
      -(B.pinv * (B - A) * A.pinv) +
        B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) -
        (1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv := by
  have hB1 : B.pinv * B.pinvᴴ * Bᴴ = B.pinv := by
    rw [Matrix.mul_assoc, ← Matrix.conjTranspose_mul, (Matrix.isHermitian_mul_pinv B).eq,
      ← Matrix.mul_assoc, Matrix.pinv_mul_self_mul_pinv]
  have hB2 : B.pinv * B.pinvᴴ * Aᴴ * (1 - A * A.pinv) = 0 := by
    have hconj : (A * A.pinv * A)ᴴ = Aᴴ * (A * A.pinv)ᴴ := Matrix.conjTranspose_mul (A * A.pinv) A
    have hA_orth : Aᴴ * (1 - A * A.pinv) = 0 := by
      rw [Matrix.mul_sub, Matrix.mul_one, ← (Matrix.isHermitian_mul_pinv A).eq, ← hconj,
        Matrix.mul_pinv_mul_self, sub_self]
    rw [Matrix.mul_assoc, Matrix.mul_assoc, hA_orth, Matrix.mul_zero, Matrix.mul_zero]
  have hA1 : Aᴴ * A.pinvᴴ * A.pinv = A.pinv := by
    rw [← Matrix.conjTranspose_mul, (Matrix.isHermitian_pinv_mul A).eq,
      Matrix.pinv_mul_self_mul_pinv]
  have hA2 : (1 - B.pinv * B) * Bᴴ * A.pinvᴴ * A.pinv = 0 := by
    have hconj : (B * (B.pinv * B))ᴴ = (B.pinv * B)ᴴ * Bᴴ := Matrix.conjTranspose_mul B (B.pinv * B)
    have hB_orth : (1 - B.pinv * B) * Bᴴ = 0 := by
      rw [Matrix.sub_mul, Matrix.one_mul, ← (Matrix.isHermitian_pinv_mul B).eq, ← hconj,
        ← Matrix.mul_assoc, Matrix.mul_pinv_mul_self, sub_self]
    rw [hB_orth, Matrix.zero_mul, Matrix.zero_mul]
  have ht1 : -(B.pinv * (B - A) * A.pinv) = -(B.pinv * B * A.pinv) + B.pinv * A * A.pinv := by
    simp only [Matrix.mul_sub, Matrix.sub_mul]; abel
  have ht2 : B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) = B.pinv - B.pinv * A * A.pinv := by
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub (B.pinv * B.pinvᴴ) Bᴴ Aᴴ, Matrix.sub_mul, hB1,
      hB2, sub_zero, Matrix.mul_sub, Matrix.mul_one, Matrix.mul_assoc]
  have ht3 : (1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv = A.pinv - B.pinv * B * A.pinv := by
    rw [Matrix.conjTranspose_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.sub_mul, hA2, sub_zero,
      Matrix.mul_assoc (1 - B.pinv * B) Aᴴ, Matrix.mul_assoc (1 - B.pinv * B) (Aᴴ * A.pinvᴴ),
      hA1, Matrix.sub_mul, Matrix.one_mul]
  rw [ht1, ht2, ht3]; abel

/-- **Wedin's universal pseudoinverse perturbation bound**: for any two matrices `A, B` of the same
dimensions, `‖B.pinv - A.pinv‖ ≤ (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖`. -/
theorem l2_opNorm_pinv_sub_pinv_le [DecidableEq m] (A B : Matrix m n 𝕜) :
    ‖B.pinv - A.pinv‖ ≤ (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖ := by
  have h1 : ‖-(B.pinv * (B - A) * A.pinv)‖ ≤ ‖B.pinv‖ * ‖A.pinv‖ * ‖B - A‖ := by
    rw [norm_neg]; exact (l2_opNorm_mul₃_le B.pinv (B - A) A.pinv le_rfl).trans_eq (by ring)
  have hBBH : ‖B.pinv * B.pinvᴴ‖ = ‖B.pinv‖ ^ 2 := by
    have h := Matrix.l2_opNorm_conjTranspose_mul_self B.pinvᴴ
    rwa [Matrix.conjTranspose_conjTranspose, Matrix.l2_opNorm_conjTranspose, ← sq] at h
  have h2 : ‖B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖ ≤ ‖B.pinv‖ ^ 2 * ‖B - A‖ := by
    refine (l2_opNorm_mul₃_le (B.pinv * B.pinvᴴ) (B - A)ᴴ (1 - A * A.pinv)
      (Matrix.l2_opNorm_conjTranspose (B - A)).le).trans ?_
    rw [hBBH]
    exact (mul_le_mul_of_nonneg_left (l2_opNorm_one_sub_mul_pinv_le_one A)
      (by positivity)).trans_eq (by ring)
  have h3 : ‖(1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv‖ ≤ ‖A.pinv‖ ^ 2 * ‖B - A‖ := by
    have hassoc : (1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv =
        (1 - B.pinv * B) * (A - B)ᴴ * (A.pinvᴴ * A.pinv) := by simp only [Matrix.mul_assoc]
    rw [hassoc]
    refine (l2_opNorm_mul₃_le ((1 : Matrix n n 𝕜) - B.pinv * B) (A - B)ᴴ (A.pinvᴴ * A.pinv)
      (by rw [Matrix.l2_opNorm_conjTranspose, norm_sub_rev A B])).trans ?_
    rw [Matrix.l2_opNorm_conjTranspose_mul_self, ← sq]
    exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (l2_opNorm_one_sub_pinv_mul_le_one B) (norm_nonneg _)) (sq_nonneg _)).trans_eq (by ring)
  rw [pinv_sub_pinv_eq A B]
  have htri : ‖-(B.pinv * (B - A) * A.pinv) +
      B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv) -
      (1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv‖ ≤
      ‖-(B.pinv * (B - A) * A.pinv)‖ +
        ‖B.pinv * B.pinvᴴ * (B - A)ᴴ * (1 - A * A.pinv)‖ +
        ‖(1 - B.pinv * B) * (A - B)ᴴ * A.pinvᴴ * A.pinv‖ :=
    (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
  linarith

/-- Factor-of-3 form of Wedin's universal pseudoinverse perturbation bound:
`‖B.pinv - A.pinv‖ ≤ 3 * ‖B - A‖ * max (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2)`. -/
theorem l2_opNorm_pinv_sub_pinv_le_three_mul [DecidableEq m] (A B : Matrix m n 𝕜) :
    ‖B.pinv - A.pinv‖ ≤ 3 * ‖B - A‖ * max (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2) := by
  have hquad : ‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2 ≤
      3 * max (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2) := by
    nlinarith [sq_nonneg (‖B.pinv‖ - ‖A.pinv‖),
      le_max_left (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2), le_max_right (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2)]
  exact (l2_opNorm_pinv_sub_pinv_le A B).trans <| by
    calc (‖B.pinv‖ * ‖A.pinv‖ + ‖B.pinv‖ ^ 2 + ‖A.pinv‖ ^ 2) * ‖B - A‖
        ≤ (3 * max (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2)) * ‖B - A‖ := by gcongr
      _ = 3 * ‖B - A‖ * max (‖A.pinv‖ ^ 2) (‖B.pinv‖ ^ 2) := by ring

end Wedin

/-! ### 3. Singular Value Characterization of `‖U.pinv‖` and Perturbed Norm Bound -/

section SingularValues

/-- The Euclidean linear map of `U.pinv` equals the operator-theoretic Moore–Penrose inverse
`U.toEuclideanLin.moorePenroseInverse`. -/
theorem toEuclideanLin_pinv [DecidableEq m] (U : Matrix m n 𝕜) :
    U.pinv.toEuclideanLin = U.toEuclideanLin.moorePenroseInverse :=
  (LinearMap.isMoorePenroseInverse_iff_eq_moorePenroseInverse U.toEuclideanLin).mp <|
    Matrix.isMoorePenroseInverse_toEuclideanLin_of_penrose
      (Matrix.mul_pinv_mul_self U) (Matrix.pinv_mul_self_mul_pinv U)
      (Matrix.isHermitian_mul_pinv U) (Matrix.isHermitian_pinv_mul U)

private lemma moorePenroseInverse_apply_eq {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (y : F) :
    A.moorePenroseInverse y = ∑ i : Fin (Module.finrank 𝕜 E),
      ((A.singularValues i)⁻¹ : 𝕜) • ⟪A.leftSingularVector i, y⟫_𝕜 • A.rightSingularBasis i := by
  rw [LinearMap.moorePenroseInverse_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [A.apply_rightSingularBasis i, inner_smul_left, RCLike.conj_ofReal, ← mul_smul, ← mul_smul,
    ← mul_assoc]
  refine congrArg (fun c : 𝕜 ↦ (c * ⟪A.leftSingularVector i, y⟫_𝕜) • A.rightSingularBasis i) ?_
  rcases eq_or_ne (A.singularValues i) 0 with h0 | hne
  · simp [h0]
  · have hkne : ((A.singularValues i : ℝ) : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr hne
    rw [RCLike.ofReal_pow, sq, mul_inv, mul_assoc, inv_mul_cancel₀ hkne, mul_one]

private lemma norm_sum_smul_orthonormal {E ι : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [Fintype ι]
    {v : ι → E} (hv : Orthonormal 𝕜 v) (c : ι → 𝕜) :
    ‖∑ i, c i • v i‖ ^ 2 = ∑ i, ‖c i‖ ^ 2 := by
  classical
  have hinner : ⟪∑ i, c i • v i, ∑ j, c j • v j⟫_𝕜 = ∑ i, ((‖c i‖ : 𝕜) ^ 2) := by
    simp only [sum_inner, inner_sum, inner_smul_left, inner_smul_right,
      orthonormal_iff_ite.mp hv, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      Finset.mem_univ, ↓reduceIte, RCLike.mul_conj]
  rw [← RCLike.ofReal_inj (K := 𝕜), RCLike.ofReal_pow, ← inner_self_eq_norm_sq_to_K, hinner,
    RCLike.ofReal_sum]
  simp only [RCLike.ofReal_pow]

private lemma norm_toContinuousLinearMap_moorePenroseInverse {E F : Type*}
    [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [FiniteDimensional 𝕜 E]
    [NormedAddCommGroup F] [InnerProductSpace 𝕜 F] [FiniteDimensional 𝕜 F]
    (A : E →ₗ[𝕜] F) (hr : 1 ≤ Module.finrank 𝕜 (LinearMap.range A)) :
    ‖LinearMap.toContinuousLinearMap A.moorePenroseInverse‖ =
      (A.singularValues (Module.finrank 𝕜 (LinearMap.range A) - 1))⁻¹ := by
  set r := Module.finrank 𝕜 (LinearMap.range A)
  set σ₀ := A.singularValues (r - 1)
  have hr_lt : r - 1 < r := Nat.sub_lt (Nat.succ_le_iff.mp hr) zero_lt_one
  have hσ₀_pos : 0 < σ₀ := A.singularValues_pos_iff_lt_finrank_range.mpr hr_lt
  have hσ₀_inv_nonneg : 0 ≤ σ₀⁻¹ := inv_nonneg.mpr hσ₀_pos.le
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound _ hσ₀_inv_nonneg fun y ↦ ?_
    rw [LinearMap.coe_toContinuousLinearMap', moorePenroseInverse_apply_eq]
    refine (pow_le_pow_iff_left₀ (norm_nonneg _)
      (mul_nonneg hσ₀_inv_nonneg (norm_nonneg y)) two_ne_zero).mp ?_
    have horth := norm_sum_smul_orthonormal (𝕜 := 𝕜) A.rightSingularBasis.orthonormal
      (fun i ↦ ((A.singularValues i)⁻¹ : 𝕜) * ⟪A.leftSingularVector i, y⟫_𝕜)
    simp only [mul_smul] at horth
    rw [horth, mul_pow]
    refine (Finset.sum_le_sum fun i _ ↦ ?_).trans <| by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left (A.sum_norm_inner_leftSingularVector_sq_le y) (sq_nonneg _)
    have hinv_le : (A.singularValues i)⁻¹ ≤ σ₀⁻¹ := by
      rcases lt_or_ge (i : ℕ) r with hi | hi
      · exact inv_anti₀ hσ₀_pos (A.singularValues_antitone (by omega))
      · rw [A.singularValues_eq_zero_iff_le_finrank_range.mpr hi, inv_zero]
        exact hσ₀_inv_nonneg
    rw [norm_mul, ← RCLike.ofReal_inv, RCLike.norm_ofReal, abs_inv,
      abs_of_nonneg (A.singularValues_nonneg i), mul_pow]
    exact mul_le_mul_of_nonneg_right
      (pow_le_pow_left₀ (inv_nonneg.mpr (A.singularValues_nonneg i)) hinv_le 2) (sq_nonneg _)
  · let i₀ : Fin (Module.finrank 𝕜 E) := ⟨r - 1, hr_lt.trans_le A.finrank_range_le⟩
    have hi₀_ne : A.singularValues i₀ ≠ 0 := hσ₀_pos.ne'
    let u₀ : F := A.leftSingularVector i₀
    have hmap : A.moorePenroseInverse u₀ = ((σ₀⁻¹ : ℝ) : 𝕜) • A.rightSingularBasis i₀ := by
      rw [moorePenroseInverse_apply_eq, Finset.sum_eq_single i₀]
      · dsimp only [u₀]; rw [A.inner_leftSingularVector i₀ i₀]
        split_ifs with h
        · rw [one_smul, RCLike.ofReal_inv]
        · exact absurd ⟨rfl, hi₀_ne⟩ h
      · intro i _ hne
        dsimp only [u₀]; rw [A.inner_leftSingularVector i i₀]
        split_ifs with h
        · exact absurd h.1 hne
        · rw [zero_smul, smul_zero]
      · intro hmem; exact absurd (Finset.mem_univ i₀) hmem
    calc σ₀⁻¹ = ‖(LinearMap.toContinuousLinearMap A.moorePenroseInverse) u₀‖ := by
          rw [LinearMap.coe_toContinuousLinearMap', hmap, norm_smul, RCLike.norm_ofReal,
            abs_of_nonneg hσ₀_inv_nonneg, A.rightSingularBasis.norm_eq_one i₀, mul_one]
      _ ≤ ‖LinearMap.toContinuousLinearMap A.moorePenroseInverse‖ * ‖u₀‖ :=
          (LinearMap.toContinuousLinearMap A.moorePenroseInverse).le_opNorm u₀
      _ = ‖LinearMap.toContinuousLinearMap A.moorePenroseInverse‖ := by
          rw [A.orthonormal_leftSingularVector.norm_eq_one ⟨i₀, hi₀_ne⟩, mul_one]

/-- For a nonzero matrix `U` (`1 ≤ U.rank`), the spectral norm of `U.pinv` is the reciprocal of
the smallest positive singular value `σ_{rank(U) - 1}(U)`. -/
theorem l2_opNorm_pinv_eq_inv_singularValues [DecidableEq m] (U : Matrix m n 𝕜)
    (hrank : 1 ≤ U.rank) :
    ‖U.pinv‖ = (U.toEuclideanLin.singularValues (U.rank - 1))⁻¹ := by
  have hfin : 1 ≤ Module.finrank 𝕜 (LinearMap.range U.toEuclideanLin) := by
    rwa [← Matrix.rank_eq_finrank_range_toEuclideanLin U]
  rw [Matrix.l2_opNorm_def, LinearEquiv.trans_apply, toEuclideanLin_pinv U,
    norm_toContinuousLinearMap_moorePenroseInverse U.toEuclideanLin hfin]
  simp [Matrix.rank_eq_finrank_range_toEuclideanLin U]

private lemma l2_opNorm_toEuclideanLin_sub (A B : Matrix m n 𝕜) :
    ‖LinearMap.toContinuousLinearMap (A.toEuclideanLin - B.toEuclideanLin)‖ = ‖A - B‖ := by
  rw [← map_sub, Matrix.l2_opNorm_def (A - B)]; rfl

/-- Under rank preservation `U_E.rank = U.rank` and the singular-value gap condition
`2 * μ * ‖U_E - U‖ < σ_{r-1}(U)` (`μ ≥ 1`), the perturbed pseudoinverse satisfies
`‖U_E.pinv‖ ≤ 2 * ‖U.pinv‖`. -/
theorem l2_opNorm_pinv_le_two_mul_of_rank_eq_of_lt [DecidableEq m] {μ : ℝ} (U U_E : Matrix m n 𝕜)
    (hrank_eq : U_E.rank = U.rank) (hrank : 1 ≤ U.rank) (hμ : 1 ≤ μ)
    (hlt : 2 * μ * ‖U_E - U‖ < U.toEuclideanLin.singularValues (U.rank - 1)) :
    ‖U_E.pinv‖ ≤ 2 * ‖U.pinv‖ := by
  let σ := U.toEuclideanLin.singularValues (U.rank - 1)
  let σ_E := U_E.toEuclideanLin.singularValues (U.rank - 1)
  have hweyl : |σ - σ_E| ≤ ‖U_E - U‖ := by
    have h := LinearMap.abs_singularValues_sub_singularValues_le
      U.toEuclideanLin U_E.toEuclideanLin (U.rank - 1)
    rwa [l2_opNorm_toEuclideanLin_sub U U_E, norm_sub_rev] at h
  have hσ_pos : 0 < σ :=
    (mul_nonneg (mul_nonneg zero_le_two (zero_le_one.trans hμ)) (norm_nonneg _)).trans_lt hlt
  have h2norm_lt : 2 * ‖U_E - U‖ < σ := by nlinarith [norm_nonneg (U_E - U)]
  have hσE_ge : σ / 2 ≤ σ_E := by linarith [(le_abs_self (σ - σ_E)).trans hweyl]
  rw [l2_opNorm_pinv_eq_inv_singularValues U hrank,
    l2_opNorm_pinv_eq_inv_singularValues U_E (hrank_eq.symm ▸ hrank), hrank_eq]
  exact (inv_anti₀ (half_pos hσ_pos) hσE_ge).trans_eq (by rw [inv_div, div_eq_mul_inv])

/-- In the square `r × r` full-rank case (`Fintype.card m = r`, `Fintype.card n = r`, `U.rank = r`),
the singular-value gap condition `2 * μ * ‖U_E - U‖ < σ_{r-1}(U)` (`μ ≥ 1`) automatically implies
`U_E.rank = r`. -/
theorem rank_eq_of_card_eq_of_lt {r : ℕ} {μ : ℝ} (U U_E : Matrix m n 𝕜)
    (hm : Fintype.card m = r) (hn : Fintype.card n = r) (hr : 1 ≤ r)
    (hU : U.rank = r) (hμ : 1 ≤ μ)
    (hlt : 2 * μ * ‖U_E - U‖ < U.toEuclideanLin.singularValues (r - 1)) :
    U_E.rank = r := by
  have hle : U_E.rank ≤ r := by
    simpa [hm, hn] using le_min U_E.rank_le_card_height U_E.rank_le_card_width
  refine le_antisymm hle ?_
  by_contra hlt_rank
  have hσE_zero : U_E.toEuclideanLin.singularValues (r - 1) = 0 := by
    rw [LinearMap.singularValues_eq_zero_iff_le_finrank_range,
      ← Matrix.rank_eq_finrank_range_toEuclideanLin U_E]
    omega
  have hweyl : U.toEuclideanLin.singularValues (r - 1) ≤ ‖U_E - U‖ := by
    have h := LinearMap.abs_singularValues_sub_singularValues_le
      U.toEuclideanLin U_E.toEuclideanLin (r - 1)
    rwa [hσE_zero, sub_zero, abs_of_nonneg (U.toEuclideanLin.singularValues_nonneg _),
      l2_opNorm_toEuclideanLin_sub U U_E, norm_sub_rev] at h
  nlinarith [norm_nonneg (U_E - U)]

end SingularValues

/-! ### 4. Matrix CUR Perturbation Bound -/

section CURPerturbation

/-- Perturbation constant `2 ‖U⁺‖ ‖R‖ + 7 ‖C‖ ‖U⁺‖² ‖R‖ + 2 (‖C‖ + 1) ‖U⁺‖` in the matrix CUR
perturbation bound. -/
def matrixCurPerturbConst (c uPinv r : ℝ) : ℝ :=
  2 * uPinv * r + 7 * c * uPinv ^ 2 * r + 2 * (c + 1) * uPinv

/-- Definitional expansion of `matrixCurPerturbConst`. -/
theorem matrixCurPerturbConst_def (c uPinv r : ℝ) :
    matrixCurPerturbConst c uPinv r =
      2 * uPinv * r + 7 * c * uPinv ^ 2 * r + 2 * (c + 1) * uPinv := rfl

private lemma eq_zero_of_rank_eq_zero {p q : Type*} [Fintype q]
    {M : Matrix p q 𝕜} (hM : M.rank = 0) : M = 0 := by
  classical
  have h0 : M.mulVecLin = 0 := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hM)
  ext i j
  simpa using congr_fun (LinearMap.congr_fun h0 (Pi.single j 1)) i

private lemma l2_opNorm_pinv_le_two_mul_of_rank_eq {p q : Type*} [Fintype p] [Fintype q]
    [DecidableEq p] [DecidableEq q] {μ : ℝ} (U U_E : Matrix p q 𝕜)
    (hrank_eq : U_E.rank = U.rank) (hμ : 1 ≤ μ)
    (hgap : 1 ≤ U.rank → 2 * μ * ‖U_E - U‖ < U.toEuclideanLin.singularValues (U.rank - 1)) :
    ‖U_E.pinv‖ ≤ 2 * ‖U.pinv‖ := by
  rcases Nat.eq_zero_or_pos U.rank with h0 | hpos
  · rw [eq_zero_of_rank_eq_zero (hrank_eq.trans h0), Matrix.pinv_zero, norm_zero]; positivity
  · exact l2_opNorm_pinv_le_two_mul_of_rank_eq_of_lt U U_E hrank_eq hpos hμ (hgap hpos)

/-- **Matrix CUR perturbation bound in terms of submatrix perturbation norms**, valid without
injectivity assumptions on the row and column selectors `I` and `J`. -/
theorem l2_opNorm_sub_pinvCurApprox_le_submatrix {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : ℝ} (A E : Matrix m n 𝕜)
    (I : ι → m) (J : κ → n)
    (hrank : (A.submatrix I J).rank = A.rank)
    (hrankE : ((A + E).submatrix I J).rank = (A.submatrix I J).rank)
    (hμ : 1 ≤ μ)
    (hgap : 1 ≤ (A.submatrix I J).rank →
      2 * μ * ‖E.submatrix I J‖ <
        (A.submatrix I J).toEuclideanLin.singularValues ((A.submatrix I J).rank - 1)) :
    let C := A.submatrix id J
    let R := A.submatrix I id
    let U := A.submatrix I J
    let E_C := E.submatrix id J
    let E_R := E.submatrix I id
    let E_U := E.submatrix I J
    ‖A - (A + E).pinvCurApprox I J‖ ≤
      2 * ‖U.pinv‖ * ‖R‖ * ‖E_C‖ + 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ * ‖E_U‖ +
        2 * ‖C‖ * ‖U.pinv‖ * ‖E_R‖ + 2 * ‖U.pinv‖ * ‖E_C‖ * ‖E_R‖ := by
  intro C R U E_C E_R E_U
  let U_E := (A + E).submatrix I J
  have hUE_sub : U_E - U = E_U := by ext i j; simp [U_E, U, E_U]
  have hCE_eq : (A + E).submatrix id J = C + E_C := by ext i j; simp [C, E_C]
  have hRE_eq : (A + E).submatrix I id = R + E_R := by ext i j; simp [R, E_R]
  have hpinv_le : ‖U_E.pinv‖ ≤ 2 * ‖U.pinv‖ :=
    l2_opNorm_pinv_le_two_mul_of_rank_eq U U_E hrankE hμ (by rw [hUE_sub]; exact hgap)
  have hA_cur : A = C * U.pinv * R := (Matrix.pinvCurApprox_eq_self_of_rank_eq A I J hrank).symm
  have hAE_cur : (A + E).pinvCurApprox I J = (C + E_C) * U_E.pinv * (R + E_R) := by
    rw [Matrix.pinvCurApprox_def, hCE_eq, hRE_eq]
  have hdiff : (A + E).pinvCurApprox I J - A =
      E_C * U_E.pinv * R + C * (U_E.pinv - U.pinv) * R +
        C * U_E.pinv * E_R + E_C * U_E.pinv * E_R := by
    rw [hAE_cur, hA_cur]
    simp only [Matrix.add_mul, Matrix.mul_add, Matrix.sub_mul, Matrix.mul_sub]
    abel
  have ht1 : ‖E_C * U_E.pinv * R‖ ≤ 2 * ‖U.pinv‖ * ‖R‖ * ‖E_C‖ :=
    (l2_opNorm_mul₃_le E_C U_E.pinv R hpinv_le).trans_eq (by ring)
  have ht2 : ‖C * (U_E.pinv - U.pinv) * R‖ ≤ 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ * ‖E_U‖ := by
    have hpinv_diff : ‖U_E.pinv - U.pinv‖ ≤ 7 * ‖U.pinv‖ ^ 2 * ‖E_U‖ := by
      have hsq : ‖U_E.pinv‖ ^ 2 ≤ (2 * ‖U.pinv‖) ^ 2 :=
        pow_le_pow_left₀ (norm_nonneg _) hpinv_le 2
      calc ‖U_E.pinv - U.pinv‖
          ≤ (‖U_E.pinv‖ * ‖U.pinv‖ + ‖U_E.pinv‖ ^ 2 + ‖U.pinv‖ ^ 2) * ‖U_E - U‖ :=
            l2_opNorm_pinv_sub_pinv_le U U_E
        _ ≤ ((2 * ‖U.pinv‖) * ‖U.pinv‖ + (2 * ‖U.pinv‖) ^ 2 + ‖U.pinv‖ ^ 2) * ‖E_U‖ := by
            rw [hUE_sub]; gcongr
        _ = 7 * ‖U.pinv‖ ^ 2 * ‖E_U‖ := by ring
    exact (l2_opNorm_mul₃_le C (U_E.pinv - U.pinv) R hpinv_diff).trans_eq (by ring)
  have ht3 : ‖C * U_E.pinv * E_R‖ ≤ 2 * ‖C‖ * ‖U.pinv‖ * ‖E_R‖ :=
    (l2_opNorm_mul₃_le C U_E.pinv E_R hpinv_le).trans_eq (by ring)
  have ht4 : ‖E_C * U_E.pinv * E_R‖ ≤ 2 * ‖U.pinv‖ * ‖E_C‖ * ‖E_R‖ :=
    (l2_opNorm_mul₃_le E_C U_E.pinv E_R hpinv_le).trans_eq (by ring)
  rw [norm_sub_rev, hdiff]
  have htri : ‖E_C * U_E.pinv * R + C * (U_E.pinv - U.pinv) * R +
      C * U_E.pinv * E_R + E_C * U_E.pinv * E_R‖ ≤
      ‖E_C * U_E.pinv * R‖ + ‖C * (U_E.pinv - U.pinv) * R‖ +
        ‖C * U_E.pinv * E_R‖ + ‖E_C * U_E.pinv * E_R‖ :=
    (norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
      (add_le_add (norm_add_le _ _) le_rfl)) le_rfl)
  linarith

/-- **Quadratic matrix CUR perturbation bound** for injective row and column selectors `I` and
`J`. -/
theorem l2_opNorm_sub_pinvCurApprox_le_quadratic {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : ℝ} (A E : Matrix m n 𝕜)
    (I : ι → m) (J : κ → n) (hI : Function.Injective I) (hJ : Function.Injective J)
    (hrank : (A.submatrix I J).rank = A.rank)
    (hrankE : ((A + E).submatrix I J).rank = (A.submatrix I J).rank)
    (hμ : 1 ≤ μ)
    (hgap : 1 ≤ (A.submatrix I J).rank →
      2 * μ * ‖E.submatrix I J‖ <
        (A.submatrix I J).toEuclideanLin.singularValues ((A.submatrix I J).rank - 1)) :
    let C := A.submatrix id J
    let R := A.submatrix I id
    let U := A.submatrix I J
    ‖A - (A + E).pinvCurApprox I J‖ ≤
      (2 * ‖U.pinv‖ * ‖R‖ + 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ + 2 * ‖C‖ * ‖U.pinv‖) * ‖E‖ +
        2 * ‖U.pinv‖ * ‖E‖ ^ 2 := by
  intro C R U
  have hsub := l2_opNorm_sub_pinvCurApprox_le_submatrix A E I J hrank hrankE hμ hgap
  dsimp only at hsub
  have hEC : ‖E.submatrix id J‖ ≤ ‖E‖ :=
    l2_opNorm_submatrix_le_of_injective E Function.injective_id hJ
  have hER : ‖E.submatrix I id‖ ≤ ‖E‖ :=
    l2_opNorm_submatrix_le_of_injective E hI Function.injective_id
  have hEU : ‖E.submatrix I J‖ ≤ ‖E‖ := l2_opNorm_submatrix_le_of_injective E hI hJ
  refine hsub.trans ?_
  calc 2 * ‖U.pinv‖ * ‖R‖ * ‖E.submatrix id J‖ +
          7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ * ‖E.submatrix I J‖ +
          2 * ‖C‖ * ‖U.pinv‖ * ‖E.submatrix I id‖ +
          2 * ‖U.pinv‖ * ‖E.submatrix id J‖ * ‖E.submatrix I id‖
      ≤ 2 * ‖U.pinv‖ * ‖R‖ * ‖E‖ + 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ * ‖E‖ +
          2 * ‖C‖ * ‖U.pinv‖ * ‖E‖ + 2 * ‖U.pinv‖ * ‖E‖ * ‖E‖ := by gcongr
    _ = (2 * ‖U.pinv‖ * ‖R‖ + 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ + 2 * ‖C‖ * ‖U.pinv‖) * ‖E‖ +
          2 * ‖U.pinv‖ * ‖E‖ ^ 2 := by ring

/-- **Hamm–Huang matrix CUR perturbation bound**: when `‖E‖ ≤ 1`,
`‖A - (A + E).pinvCurApprox I J‖ ≤ matrixCurPerturbConst ‖C‖ ‖U.pinv‖ ‖R‖ * ‖E‖`. -/
theorem l2_opNorm_sub_pinvCurApprox_le {ι κ : Type*} [Fintype ι] [Fintype κ]
    [DecidableEq ι] [DecidableEq κ] {μ : ℝ} (A E : Matrix m n 𝕜)
    (I : ι → m) (J : κ → n) (hI : Function.Injective I) (hJ : Function.Injective J)
    (hrank : (A.submatrix I J).rank = A.rank)
    (hrankE : ((A + E).submatrix I J).rank = (A.submatrix I J).rank)
    (hμ : 1 ≤ μ) (hE : ‖E‖ ≤ 1)
    (hgap : 1 ≤ (A.submatrix I J).rank →
      2 * μ * ‖E.submatrix I J‖ <
        (A.submatrix I J).toEuclideanLin.singularValues ((A.submatrix I J).rank - 1)) :
    let C := A.submatrix id J
    let R := A.submatrix I id
    let U := A.submatrix I J
    ‖A - (A + E).pinvCurApprox I J‖ ≤ matrixCurPerturbConst ‖C‖ ‖U.pinv‖ ‖R‖ * ‖E‖ := by
  intro C R U
  have hquad := l2_opNorm_sub_pinvCurApprox_le_quadratic A E I J hI hJ hrank hrankE hμ hgap
  dsimp only at hquad
  have hsq : ‖E‖ ^ 2 ≤ ‖E‖ := by nlinarith [norm_nonneg E]
  have hlin : (2 * ‖U.pinv‖ * ‖R‖ + 7 * ‖C‖ * ‖U.pinv‖ ^ 2 * ‖R‖ + 2 * ‖C‖ * ‖U.pinv‖) * ‖E‖ +
      2 * ‖U.pinv‖ * ‖E‖ ^ 2 ≤ matrixCurPerturbConst ‖C‖ ‖U.pinv‖ ‖R‖ * ‖E‖ := by
    rw [matrixCurPerturbConst_def]
    nlinarith [norm_nonneg U.pinv]
  exact hquad.trans hlin

/-- `Finset`-indexed specialization of the Hamm–Huang matrix CUR perturbation bound, where
injectivity of the row and column index embeddings is automatic. -/
theorem l2_opNorm_sub_pinvCurApprox_finset_le [DecidableEq m] {μ : ℝ} (A E : Matrix m n 𝕜)
    (I : Finset m) (J : Finset n)
    (hrank : (A.submatrix ((↑) : I → m) ((↑) : J → n)).rank = A.rank)
    (hrankE : ((A + E).submatrix ((↑) : I → m) ((↑) : J → n)).rank =
      (A.submatrix ((↑) : I → m) ((↑) : J → n)).rank)
    (hμ : 1 ≤ μ) (hE : ‖E‖ ≤ 1)
    (hgap : 1 ≤ (A.submatrix ((↑) : I → m) ((↑) : J → n)).rank →
      2 * μ * ‖E.submatrix ((↑) : I → m) ((↑) : J → n)‖ <
        (A.submatrix ((↑) : I → m) ((↑) : J → n)).toEuclideanLin.singularValues
          ((A.submatrix ((↑) : I → m) ((↑) : J → n)).rank - 1)) :
    let C := A.submatrix id ((↑) : J → n)
    let R := A.submatrix ((↑) : I → m) id
    let U := A.submatrix ((↑) : I → m) ((↑) : J → n)
    ‖A - (A + E).pinvCurApprox ((↑) : I → m) ((↑) : J → n)‖ ≤
      matrixCurPerturbConst ‖C‖ ‖U.pinv‖ ‖R‖ * ‖E‖ :=
  l2_opNorm_sub_pinvCurApprox_le A E ((↑) : I → m) ((↑) : J → n)
    Subtype.val_injective Subtype.val_injective hrank hrankE hμ hE hgap

end CURPerturbation

end Papers.arxiv_2602_09539
