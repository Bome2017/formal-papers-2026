module

/- Source paper attribution (adapted work):
   Adapted from: Lorenzo Lazzarino, Katherine J. Pearce, and Nathaniel Pritchard,
   "Blind error estimation for CUR approximation", arXiv:2609.23810 (2026),
   https://arxiv.org/abs/2609.23810. Copyright (c) 2026 the authors,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/,
   https://creativecommons.org/licenses/by/4.0/legalcode), provided without
   warranties (Section 5). Modifications: AI-generated Lean 4 formalization;
   no endorsement by the original authors is implied.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom
public import PaperLib.Statistics.SurveySampling.HorvitzThompson

import PaperLib.NumericalAnalysis.LinearAlgebra.Sparsity.Frobenius
import TauCeti.Probability.Distributions.Uniform.Finite

/-!
# Blind Error Estimation for CUR Approximation

Formalization of the blind Frobenius error estimator for CUR matrix approximation:

1. Extra-column sketch `Matrix.BlindCUR.extraColSketchMatrix`, column squared norms `colNormSq`,
   Frobenius decomposition, Schur-complement residual, and `nonzeroResidualCols`.
2. Horvitz–Thompson identification, unbiasedness `blindErrorSq_unbiased`, bounded-range lemma
   `relError_subgaussian_of_mem_Icc`, and sub-Gaussian bound `blindErrorSq_rel_subgaussian`.
3. Uniform column sampling `uniformExtraColMeasure`, inclusion probability `q / N`, and exact
   variance (`blindErrorSq_uniform_variance`, `blindErrorSq_uniform_variance_of_rank_eq`).
4. Root-scale Jensen bound (`blindError_jensen_le`), Taylor bias (`blindError_taylor_bias`), and
   tail bounds for all `ε ≥ 0` (`blindError_abs_rel_tail`, `blindError_rel_upper_tail_sharp`,
   `blindError_rel_upper_tail`).
5. Joint `4 × 5` non-vacuity witness (`exists_blindEstimator_joint_witness`).

## Main declarations

- `Matrix.BlindCUR.extraColSketchMatrix`, `Matrix.BlindCUR.extraColSketchMatrix_def`,
  `Matrix.BlindCUR.extraColSketchMatrix_apply`, `Matrix.BlindCUR.extraColSketchMatrix_zero_weights`,
  `Matrix.BlindCUR.mul_extraColSketchMatrix_apply`, `Matrix.BlindCUR.colNormSq`,
  `Matrix.BlindCUR.colNormSq_def`, `Matrix.BlindCUR.colNormSq_zero`,
  `Matrix.BlindCUR.colNormSq_nonneg`, `Matrix.BlindCUR.colNormSq_eq_norm_sq_toLp`,
  `Matrix.BlindCUR.frobenius_norm_sq_eq_sum_colNormSq`,
  `Matrix.BlindCUR.frobenius_norm_sq_mul_extraColSketchMatrix`,
  `Matrix.BlindCUR.curResidual_mul_extraColSketchMatrix_eq_schur`,
  `Matrix.BlindCUR.nonzeroResidualCols`, `Matrix.BlindCUR.nonzeroResidualCols_def`,
  `Matrix.BlindCUR.mem_nonzeroResidualCols_iff`, `Matrix.BlindCUR.nonzeroResidualCols_nonempty_iff`,
  `Matrix.BlindCUR.sum_nonzeroResidualCols_eq_frobenius_norm_sq`,
  `Matrix.BlindCUR.nonzeroResidualCols_subset_eligible_of_rank`,
  `Matrix.BlindCUR.sum_eligible_colNormSq_eq_frobenius_norm_sq_of_rank`.
- `Matrix.BlindCUR.frobenius_norm_sq_blindError_eq_horvitzThompsonEst`,
  `Matrix.BlindCUR.integrable_blindErrorSq`, `Matrix.BlindCUR.blindErrorSq_unbiased`,
  `Matrix.BlindCUR.relError_subgaussian_of_mem_Icc`, `Matrix.BlindCUR.blindErrorSq_rel_subgaussian`.
- `Matrix.BlindCUR.eligibleCols`, `Matrix.BlindCUR.eligibleCols_def`,
  `Matrix.BlindCUR.mem_eligibleCols_iff`, `Matrix.BlindCUR.card_eligibleCols`,
  `Matrix.BlindCUR.uniformExtraColMeasure`, `Matrix.BlindCUR.uniformExtraColMeasure_def`,
  `Matrix.BlindCUR.isProbabilityMeasure_uniformExtraColMeasure`,
  `Matrix.BlindCUR.inclusionProb_uniformExtraColMeasure`,
  `Matrix.BlindCUR.inclusionProb_uniformExtraColMeasure_of_notMem`,
  `Matrix.BlindCUR.blindErrorSq_uniform_variance`,
  `Matrix.BlindCUR.blindErrorSq_uniform_variance_of_rank_eq`.
- `Matrix.BlindCUR.blindError_jensen_le`, `Matrix.BlindCUR.blindError_taylor_bias`,
  `Matrix.BlindCUR.blindError_abs_rel_tail`, `Matrix.BlindCUR.blindError_rel_upper_tail_sharp`,
  `Matrix.BlindCUR.blindError_rel_upper_tail`,
  `Matrix.BlindCUR.exists_blindEstimator_joint_witness`.

## Source correspondence

Source: `sections/blindcur_analysis_revision.tex` (Section 4,
`\label{sec:analysis}` and `\subsection{The bias of our estimator}`):

- `\label{eq:estimator}`: `Matrix.BlindCUR.extraColSketchMatrix`,
  `Matrix.BlindCUR.curResidual_mul_extraColSketchMatrix_eq_schur`.
- `\label{thm:unbiased}`: `Matrix.BlindCUR.blindErrorSq_unbiased`.
- `\label{lemma:boundedvar}`: `Matrix.BlindCUR.relError_subgaussian_of_mem_Icc`.
- `\label{thm:SG}`: `Matrix.BlindCUR.blindErrorSq_rel_subgaussian`.
- `\label{eq:uniform-var}`: `Matrix.BlindCUR.uniformExtraColMeasure`,
  `Matrix.BlindCUR.inclusionProb_uniformExtraColMeasure`,
  `Matrix.BlindCUR.blindErrorSq_uniform_variance`,
  `Matrix.BlindCUR.blindErrorSq_uniform_variance_of_rank_eq`.
- Section 4.2 (Jensen bias, Taylor bias, Corollary 1): `Matrix.BlindCUR.blindError_jensen_le`,
  `Matrix.BlindCUR.blindError_taylor_bias`, `Matrix.BlindCUR.blindError_abs_rel_tail`,
  `Matrix.BlindCUR.blindError_rel_upper_tail_sharp`, `Matrix.BlindCUR.blindError_rel_upper_tail`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Real Set
open scoped ComplexOrder Matrix.Norms.Frobenius ProbabilityTheory

namespace Matrix.BlindCUR

/-! ### 1. Extra-column sampling sketch, column norms, and residual support -/

section SketchAndSupport

/-- Weighted column-sampling sketch matrix `diag(w) * I(:, Jq)` selecting the `q` columns of
`Jq : Finset (Fin n)` in increasing index order and scaling column `ℓ` by `w ℓ`. -/
noncomputable def extraColSketchMatrix {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    Matrix (Fin n) (Fin q) 𝕜 :=
  Matrix.diagonal (fun ℓ ↦ (w ℓ : 𝕜)) *
    ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Jq.orderEmbOfFin hq))

/-- Definitional expansion of `Matrix.BlindCUR.extraColSketchMatrix`. -/
theorem extraColSketchMatrix_def {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    extraColSketchMatrix (𝕜 := 𝕜) w Jq hq =
      Matrix.diagonal (fun ℓ ↦ (w ℓ : 𝕜)) *
        ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id (Jq.orderEmbOfFin hq)) := rfl

/-- Entrywise formula for `Matrix.BlindCUR.extraColSketchMatrix`. -/
@[simp, grind =]
theorem extraColSketchMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) (i : Fin n) (j : Fin q) :
    (extraColSketchMatrix (𝕜 := 𝕜) w Jq hq) i j =
      if i = Jq.orderEmbOfFin hq j then (w i : 𝕜) else 0 := by
  rw [extraColSketchMatrix_def, Matrix.mul_apply]
  simp only [diagonal_apply, submatrix_apply, id_eq, Matrix.one_apply]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki; simp [hki.symm]
  · intro hi; exact absurd (Finset.mem_univ i) hi

/-- Zero weights annihilate `Matrix.BlindCUR.extraColSketchMatrix`. -/
@[simp, grind =]
theorem extraColSketchMatrix_zero_weights {𝕜 : Type*} [RCLike 𝕜] {n q : ℕ}
    (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    extraColSketchMatrix (𝕜 := 𝕜) 0 Jq hq = 0 := by ext i j; simp

/-- Right-multiplying a matrix `E` by `extraColSketchMatrix w Jq hq` selects the columns in `Jq`
scaled by the corresponding entries of `w`. -/
@[simp, grind =]
theorem mul_extraColSketchMatrix_apply {𝕜 : Type*} [RCLike 𝕜] {m n q : ℕ}
    (E : Matrix (Fin m) (Fin n) 𝕜) (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q)
    (i : Fin m) (j : Fin q) :
    (E * extraColSketchMatrix (𝕜 := 𝕜) w Jq hq) i j =
      E i (Jq.orderEmbOfFin hq j) * (w (Jq.orderEmbOfFin hq j) : 𝕜) := by
  rw [Matrix.mul_apply]; simp_rw [extraColSketchMatrix_apply]
  rw [Finset.sum_eq_single (Jq.orderEmbOfFin hq j)]
  · simp
  · intro k _ hne; simp [hne]
  · intro hmem; exact absurd (Finset.mem_univ _) hmem

/-- Squared Euclidean norm `∑ i, ‖M i ℓ‖ ^ 2` of column `ℓ` of `M`. -/
def colNormSq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (M : Matrix m n 𝕜) (ℓ : n) : ℝ :=
  ∑ i : m, ‖M i ℓ‖ ^ 2

/-- Definitional expansion of `Matrix.BlindCUR.colNormSq`. -/
theorem colNormSq_def {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (M : Matrix m n 𝕜) (ℓ : n) :
    colNormSq M ℓ = ∑ i : m, ‖M i ℓ‖ ^ 2 := rfl

/-- Squared column norm of the zero matrix vanishes. -/
@[simp, grind =]
theorem colNormSq_zero {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (ℓ : n) :
    colNormSq (0 : Matrix m n 𝕜) ℓ = 0 := by simp [colNormSq_def]

/-- Squared column norms are nonnegative. -/
theorem colNormSq_nonneg {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] (M : Matrix m n 𝕜) (ℓ : n) :
    0 ≤ colNormSq M ℓ := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _

/-- `Matrix.BlindCUR.colNormSq M ℓ` equals the squared `ℓ²` norm of column `ℓ` viewed in
`EuclideanSpace 𝕜 m`. -/
theorem colNormSq_eq_norm_sq_toLp {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (M : Matrix m n 𝕜) (ℓ : n) :
    colNormSq M ℓ = ‖WithLp.toLp 2 (fun i : m ↦ M i ℓ)‖ ^ 2 := by
  rw [colNormSq_def, EuclideanSpace.norm_sq_eq]

private theorem colNormSq_eq_zero_iff {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m]
    (M : Matrix m n 𝕜) (ℓ : n) : colNormSq M ℓ = 0 ↔ ∀ i : m, M i ℓ = 0 := by
  rw [colNormSq_def, Finset.sum_eq_zero_iff_of_nonneg (fun i _ ↦ sq_nonneg ‖M i ℓ‖)]; simp

/-- The squared Frobenius norm of `M` equals the sum of `Matrix.BlindCUR.colNormSq M ℓ` over
all columns `ℓ`. -/
theorem frobenius_norm_sq_eq_sum_colNormSq {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (M : Matrix m n 𝕜) : ‖M‖ ^ 2 = ∑ ℓ : n, colNormSq M ℓ := by
  rw [Matrix.frobenius_norm_sq_eq_sum_col_norm_sq]
  exact Finset.sum_congr rfl fun ℓ _ ↦ (colNormSq_eq_norm_sq_toLp M ℓ).symm

/-- **Sampled-column Frobenius norm identity**: `‖E * extraColSketchMatrix w Jq hq‖_F ^ 2` equals
`∑ ℓ ∈ Jq, (w ℓ) ^ 2 * colNormSq E ℓ`. -/
theorem frobenius_norm_sq_mul_extraColSketchMatrix {𝕜 : Type*} [RCLike 𝕜] {m n q : ℕ}
    (E : Matrix (Fin m) (Fin n) 𝕜) (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    ‖E * extraColSketchMatrix w Jq hq‖ ^ 2 = ∑ ℓ ∈ Jq, (w ℓ) ^ 2 * colNormSq E ℓ := by
  rw [frobenius_norm_sq_eq_sum_colNormSq]
  have hterm : ∀ j : Fin q,
      colNormSq (E * extraColSketchMatrix w Jq hq) j =
        (w (Jq.orderEmbOfFin hq j)) ^ 2 * colNormSq E (Jq.orderEmbOfFin hq j) := fun j ↦ by
    rw [colNormSq_def, colNormSq_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [mul_extraColSketchMatrix_apply, norm_mul, RCLike.norm_ofReal, mul_pow, sq_abs, mul_comm]
  simp_rw [hterm]
  conv_rhs =>
    rw [← Finset.image_orderEmbOfFin_univ Jq hq,
      Finset.sum_image (fun a _ b _ hab ↦ (Jq.orderEmbOfFin hq).injective hab)]

/-- **Schur-complement representation of the sketched CUR residual**:
`(A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq` equals the Schur complement
`A(:, Jq) - A(:, J) * A(I, J)⁺ * A(I, Jq)` scaled on the right by the sampled weights. -/
theorem curResidual_mul_extraColSketchMatrix_eq_schur {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n)
    (w : Fin n → ℝ) (Jq : Finset (Fin n)) (hq : Jq.card = q) :
    let emb := Jq.orderEmbOfFin hq
    (A - A.pinvCurApprox I J) * extraColSketchMatrix w Jq hq =
      (A.submatrix id emb - A.submatrix id J * (A.submatrix I J).pinv * A.submatrix I emb) *
        Matrix.diagonal (fun j ↦ (w (emb j) : 𝕜)) := by
  intro emb; rw [← Matrix.sub_pinvCurApprox_submatrix_cols A I J emb]; ext i j
  rw [mul_extraColSketchMatrix_apply, Matrix.mul_apply, Finset.sum_eq_single j]
  · simp [emb]
  · intro k _ hkj; simp [hkj]
  · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Support `S = {ℓ : Fin n | 0 < colNormSq (A - A.pinvCurApprox I J) ℓ}` of nonzero residual
columns. -/
noncomputable def nonzeroResidualCols {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) : Finset (Fin n) :=
  @Finset.filter (Fin n) (fun ℓ ↦ 0 < colNormSq (A - A.pinvCurApprox I J) ℓ)
    (Classical.decPred _) Finset.univ

/-- Definitional expansion of `Matrix.BlindCUR.nonzeroResidualCols`. -/
theorem nonzeroResidualCols_def {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) :
    nonzeroResidualCols A I J =
      @Finset.filter (Fin n) (fun ℓ ↦ 0 < colNormSq (A - A.pinvCurApprox I J) ℓ)
        (Classical.decPred _) Finset.univ := rfl

/-- Membership characterization for `Matrix.BlindCUR.nonzeroResidualCols`. -/
@[simp, grind =]
theorem mem_nonzeroResidualCols_iff {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) (ℓ : Fin n) :
    ℓ ∈ nonzeroResidualCols A I J ↔ 0 < colNormSq (A - A.pinvCurApprox I J) ℓ := by
  simp [nonzeroResidualCols_def]

/-- `nonzeroResidualCols A I J` is nonempty if and only if `A ≠ A.pinvCurApprox I J`. -/
theorem nonzeroResidualCols_nonempty_iff {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) :
    (nonzeroResidualCols A I J).Nonempty ↔ A ≠ A.pinvCurApprox I J := by
  constructor
  · rintro ⟨ℓ, hℓ⟩ heq
    rw [mem_nonzeroResidualCols_iff, ← heq, sub_self, colNormSq_zero] at hℓ
    exact lt_irrefl 0 hℓ
  · intro hne
    have hpos : 0 < ∑ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ := by
      rw [← frobenius_norm_sq_eq_sum_colNormSq]
      exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))
    obtain ⟨ℓ, hℓ⟩ := ProbabilityTheory.filter_pos_nonempty_of_sum_pos (colNormSq_nonneg _) hpos
    exact ⟨ℓ, (mem_nonzeroResidualCols_iff A I J ℓ).mpr (by simpa using hℓ)⟩

/-- The sum of squared column norms over `nonzeroResidualCols A I J` equals
`‖A - A.pinvCurApprox I J‖_F ^ 2`. -/
theorem sum_nonzeroResidualCols_eq_frobenius_norm_sq {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) :
    ∑ ℓ ∈ nonzeroResidualCols A I J, colNormSq (A - A.pinvCurApprox I J) ℓ =
      ‖A - A.pinvCurApprox I J‖ ^ 2 := by
  classical
  rw [frobenius_norm_sq_eq_sum_colNormSq, nonzeroResidualCols_def, Finset.sum_filter]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  by_cases hℓ : 0 < colNormSq (A - A.pinvCurApprox I J) ℓ
  · simp [hℓ]
  · simp [le_antisymm (not_lt.mp hℓ) (colNormSq_nonneg _ _)]

/-- When `A.submatrix I J` has full column rank `r`, every column in `J` has zero residual, so
`nonzeroResidualCols A I J ⊆ Finset.univ \ Finset.univ.image J`. -/
theorem nonzeroResidualCols_subset_eligible_of_rank {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hrank : (A.submatrix I J).rank = r) :
    nonzeroResidualCols A I J ⊆ Finset.univ \ Finset.univ.image J := by
  have hcols := Matrix.submatrix_pinvCurApprox_cols_eq_of_rank A I J (by simpa using hrank)
  intro ℓ hℓ
  rw [Finset.mem_sdiff, Finset.mem_image]
  refine ⟨Finset.mem_univ ℓ, ?_⟩
  rintro ⟨j, _, rfl⟩
  rw [mem_nonzeroResidualCols_iff] at hℓ
  have hzero : colNormSq (A - A.pinvCurApprox I J) (J j) = 0 := by
    rw [colNormSq_eq_zero_iff]; intro i
    have hij := congrArg (fun M : Matrix (Fin m) (Fin r) 𝕜 ↦ M i j) hcols
    simp only [submatrix_apply, id_eq] at hij; simp [hij]
  linarith

/-- When `A.submatrix I J` has full column rank `r`, the sum of squared residual column norms over
`Finset.univ \ Finset.univ.image J` equals `‖A - A.pinvCurApprox I J‖_F ^ 2`. -/
theorem sum_eligible_colNormSq_eq_frobenius_norm_sq_of_rank {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hrank : (A.submatrix I J).rank = r) :
    ∑ ℓ ∈ Finset.univ \ Finset.univ.image J, colNormSq (A - A.pinvCurApprox I J) ℓ =
      ‖A - A.pinvCurApprox I J‖ ^ 2 := by
  rw [← sum_nonzeroResidualCols_eq_frobenius_norm_sq A I J]
  refine (Finset.sum_subset (nonzeroResidualCols_subset_eligible_of_rank A I J hrank) ?_).symm
  intro ℓ _ hnot; rw [mem_nonzeroResidualCols_iff, not_lt] at hnot
  exact le_antisymm hnot (colNormSq_nonneg _ _)

end SketchAndSupport

/-! ### 2. Unbiasedness and relative-error sub-Gaussian concentration -/

section UnbiasedAndSubgaussian

/-- **Horvitz–Thompson identification**: for weights `w ℓ = (Real.sqrt (inclusionProb μ Jq ℓ))⁻¹`,
the squared blind CUR error equals `ProbabilityTheory.horvitzThompsonEst` applied to the column
squared-norm vector `colNormSq (A - A.pinvCurApprox I J)`. -/
theorem frobenius_norm_sq_blindError_eq_horvitzThompsonEst
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] (μ : Measure Ω)
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (Jq : Ω → Finset (Fin n)) (hq : ∀ ω, (Jq ω).card = q) (ω : Ω) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2 =
      ProbabilityTheory.horvitzThompsonEst μ Jq (colNormSq (A - A.pinvCurApprox I J)) ω := by
  intro w; rw [frobenius_norm_sq_mul_extraColSketchMatrix, ProbabilityTheory.horvitzThompsonEst_def]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_; dsimp only [w]
  rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ Jq ℓ)]

/-- Integrability of the squared blind CUR error estimator on any finite measure space when every
column-inclusion event `{ω | ℓ ∈ Jq ω}` is measurable. -/
theorem integrable_blindErrorSq
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    {Jq : Ω → Finset (Fin n)} (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω}) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    Integrable
      (fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2) μ := by
  intro w
  rw [show (fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2) =
      ProbabilityTheory.horvitzThompsonEst μ Jq (colNormSq (A - A.pinvCurApprox I J)) from
    funext fun ω ↦ frobenius_norm_sq_blindError_eq_horvitzThompsonEst μ A I J Jq hq ω]
  exact ProbabilityTheory.integrable_horvitzThompsonEst hJq_meas _

/-- **Unbiasedness of the squared blind CUR error estimator**: if every column with positive
residual norm has positive inclusion probability `p ℓ = μ.real {ω | ℓ ∈ Jq ω} > 0`, and
`w ℓ = (Real.sqrt (p ℓ))⁻¹`, then `∫ ω, ‖(A - A.pinvCurApprox I J) * S_q ω‖_F ^ 2 ∂μ =`
`‖A - A.pinvCurApprox I J‖_F ^ 2`. -/
theorem blindErrorSq_unbiased
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ) :
    let p := ProbabilityTheory.inclusionProb μ Jq
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (p ℓ))⁻¹
    ∫ ω, ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2 ∂μ =
      ‖A - A.pinvCurApprox I J‖ ^ 2 := by
  intro p w
  have hsupp_sub : nonzeroResidualCols A I J ⊆ Finset.univ \ Finset.univ.image J := fun ℓ hℓ ↦ by
    by_contra hnot
    have hemp : {ω | ℓ ∈ Jq ω} = ∅ := by
      ext ω; simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
      exact fun hmem ↦ hnot (hJq_sub ω hmem)
    have hzero : p ℓ = 0 := by
      dsimp only [p]; rw [ProbabilityTheory.inclusionProb_def, Measure.real, hemp, measure_empty,
        ENNReal.toReal_zero]
    linarith [hp ℓ hℓ]
  have helig_pos : 0 < (Finset.univ \ Finset.univ.image J).card := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, Fintype.card_fin,
      Finset.card_image_of_injective _ J.injective, Finset.card_univ, Fintype.card_fin]
    exact Nat.sub_pos_of_lt hr
  obtain ⟨ℓ₀, hℓ₀⟩ := Finset.card_pos.mp helig_pos
  have heq : (fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2) =
      ProbabilityTheory.horvitzThompsonEst μ Jq (colNormSq (A - A.pinvCurApprox I J)) :=
    funext fun ω ↦ frobenius_norm_sq_blindError_eq_horvitzThompsonEst μ A I J Jq hq ω
  have hp' : ∀ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ ≠ 0 → 0 < p ℓ := fun ℓ hne ↦
    hp ℓ ((mem_nonzeroResidualCols_iff A I J ℓ).mpr
      (lt_of_le_of_ne (colNormSq_nonneg _ _) (Ne.symm hne)))
  have hsum_elig :
      ∑ ℓ ∈ Finset.univ \ Finset.univ.image J, colNormSq (A - A.pinvCurApprox I J) ℓ =
        ‖A - A.pinvCurApprox I J‖ ^ 2 := by
    rw [← sum_nonzeroResidualCols_eq_frobenius_norm_sq A I J]
    refine (Finset.sum_subset hsupp_sub ?_).symm
    intro ℓ _ hnot; rw [mem_nonzeroResidualCols_iff, not_lt] at hnot
    exact le_antisymm hnot (colNormSq_nonneg _ _)
  have hsum_split : ∑ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ =
      colNormSq (A - A.pinvCurApprox I J) ℓ₀ +
        ∑ ℓ ∈ (Finset.univ \ Finset.univ.image J).erase ℓ₀,
          colNormSq (A - A.pinvCurApprox I J) ℓ := by
    rw [← frobenius_norm_sq_eq_sum_colNormSq, ← hsum_elig, Finset.add_sum_erase _ _ hℓ₀]
  rw [heq, ProbabilityTheory.integral_horvitzThompsonEst hJq_meas hp', hsum_split,
    Finset.add_sum_erase _ _ hℓ₀, hsum_elig]

/-- **Bounded-range sub-Gaussian lemma**: if a measurable random variable `Z` on a probability space
has nonzero expectation `m ≠ 0` and `(Z - m) / m` takes values almost surely in `[z₁, z₂]`, then
`(Z - m) / m` is `((z₂ - z₁) / 2)`-sub-Gaussian. -/
theorem relError_subgaussian_of_mem_Icc
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Z : Ω → ℝ} {m z₁ z₂ : ℝ} (hZ : AEMeasurable Z μ)
    (hint : ∫ ω, Z ω ∂μ = m) (hm : m ≠ 0)
    (hmem : ∀ᵐ ω ∂μ, (Z ω - m) / m ∈ Set.Icc z₁ z₂) :
    ProbabilityTheory.IsSubgaussian (fun ω ↦ (Z ω - m) / m) ((z₂ - z₁) / 2) μ :=
  ProbabilityTheory.isSubgaussian_of_mem_Icc hZ hint hm hmem

private lemma sum_colNormSq_sub_pos {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hne : A ≠ A.pinvCurApprox I J) :
    0 < ∑ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ := by
  rw [← frobenius_norm_sq_eq_sum_colNormSq]
  exact sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hne))

private lemma sup_inv_inclusionProb_eq {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} {m n s r : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m)
    (J : Fin r ↪ Fin n) (Jq : Ω → Finset (Fin n)) (hne : A ≠ A.pinvCurApprox I J) :
    let hf_nonneg : ∀ ℓ : Fin n, 0 ≤ colNormSq (A - A.pinvCurApprox I J) ℓ := colNormSq_nonneg _
    let hf_pos : 0 < ∑ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ :=
      sum_colNormSq_sub_pos A I J hne
    (@Finset.filter (Fin n) (fun ℓ ↦ 0 < colNormSq (A - A.pinvCurApprox I J) ℓ)
        (Classical.decPred _) Finset.univ).sup'
        (ProbabilityTheory.filter_pos_nonempty_of_sum_pos hf_nonneg hf_pos)
        (fun ℓ ↦ (ProbabilityTheory.inclusionProb μ Jq ℓ)⁻¹) =
      (nonzeroResidualCols A I J).sup' ((nonzeroResidualCols_nonempty_iff A I J).mpr hne)
        (fun ℓ ↦ ((Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹) ^ 2) := by
  intro hf_nonneg hf_pos
  have hsupp : @Finset.filter (Fin n) (fun ℓ ↦ 0 < colNormSq (A - A.pinvCurApprox I J) ℓ)
      (Classical.decPred _) Finset.univ = nonzeroResidualCols A I J := by
    ext ℓ; simp [nonzeroResidualCols_def]
  have hw : ∀ ℓ : Fin n, ((Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹) ^ 2 =
      (ProbabilityTheory.inclusionProb μ Jq ℓ)⁻¹ := fun ℓ ↦ by
    rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ Jq ℓ)]
  refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_) (Finset.sup'_le _ _ fun ℓ hℓ ↦ ?_)
  · rw [← hw ℓ, hsupp] at *
    exact Finset.le_sup' (fun j ↦ ((Real.sqrt (ProbabilityTheory.inclusionProb μ Jq j))⁻¹) ^ 2) hℓ
  · rw [hw ℓ]; rw [← hsupp] at hℓ
    exact Finset.le_sup' (fun j ↦ (ProbabilityTheory.inclusionProb μ Jq j)⁻¹) hℓ

/-- **Relative-error sub-Gaussian concentration for the squared blind CUR estimator**: under the
unbiasedness hypotheses together with `A ≠ A.pinvCurApprox I J`, the centered relative error
`(Z - E[Z]) / E[Z]` is `(M / 2)`-sub-Gaussian where
`M = sup'_{ℓ ∈ nonzeroResidualCols A I J} (w ℓ) ^ 2`. -/
theorem blindErrorSq_rel_subgaussian
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ)
    (hne : A ≠ A.pinvCurApprox I J) :
    let p := ProbabilityTheory.inclusionProb μ Jq
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (p ℓ))⁻¹
    let Z : Ω → ℝ := fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2
    let M := (nonzeroResidualCols A I J).sup' ((nonzeroResidualCols_nonempty_iff A I J).mpr hne)
      (fun ℓ ↦ (w ℓ) ^ 2)
    ProbabilityTheory.IsSubgaussian (fun ω ↦ (Z ω - ∫ y, Z y ∂μ) / ∫ y, Z y ∂μ) (M / 2) μ := by
  intro p w Z M
  have hZ_eq :
      Z = ProbabilityTheory.horvitzThompsonEst μ Jq (colNormSq (A - A.pinvCurApprox I J)) :=
    funext fun ω ↦ frobenius_norm_sq_blindError_eq_horvitzThompsonEst μ A I J Jq hq ω
  have hint : ∫ y, Z y ∂μ = ‖A - A.pinvCurApprox I J‖ ^ 2 :=
    blindErrorSq_unbiased A I J hr hJq_sub hq hJq_meas hp
  have hHT := ProbabilityTheory.isSubgaussian_horvitzThompsonEst_rel (colNormSq_nonneg _)
    (sum_colNormSq_sub_pos A I J hne) hJq_meas
    (fun ℓ hℓ ↦ hp ℓ ((mem_nonzeroResidualCols_iff A I J ℓ).mpr hℓ))
  dsimp only at hHT
  rw [sup_inv_inclusionProb_eq A I J Jq hne, ← frobenius_norm_sq_eq_sum_colNormSq] at hHT
  simpa only [← hZ_eq, hint] using hHT

end UnbiasedAndSubgaussian

/-! ### 3. Uniform without-replacement sampling and exact variance -/

section UniformVariance

/-- The finset of eligible extra columns `Finset.univ \ Finset.univ.image J` outside the selected
skeleton columns `J`. -/
def eligibleCols {n r : ℕ} (J : Fin r ↪ Fin n) : Finset (Fin n) :=
  Finset.univ \ Finset.univ.image J

/-- Definitional expansion of `Matrix.BlindCUR.eligibleCols`. -/
theorem eligibleCols_def {n r : ℕ} (J : Fin r ↪ Fin n) :
    eligibleCols J = Finset.univ \ Finset.univ.image J := rfl

/-- Membership characterization for `Matrix.BlindCUR.eligibleCols`. -/
@[simp, grind =]
theorem mem_eligibleCols_iff {n r : ℕ} (J : Fin r ↪ Fin n) (ℓ : Fin n) :
    ℓ ∈ eligibleCols J ↔ ℓ ∉ Set.range J := by simp [eligibleCols_def]

/-- Exact cardinality of `Matrix.BlindCUR.eligibleCols J`: `(eligibleCols J).card = n - r`. -/
theorem card_eligibleCols {n r : ℕ} (J : Fin r ↪ Fin n) : (eligibleCols J).card = n - r := by
  rw [eligibleCols_def, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
    Fintype.card_fin, Finset.card_image_of_injective _ J.injective, Finset.card_univ,
    Fintype.card_fin]

/-- Uniform probability distribution on `q`-element subsets of `eligibleCols J`. -/
noncomputable def uniformExtraColMeasure {n r : ℕ} (J : Fin r ↪ Fin n) (q : ℕ) :
    Measure (Finset (Fin n)) :=
  ProbabilityTheory.uniformOn ((eligibleCols J).powersetCard q : Set (Finset (Fin n)))

/-- Definitional expansion of `Matrix.BlindCUR.uniformExtraColMeasure`. -/
theorem uniformExtraColMeasure_def {n r : ℕ} (J : Fin r ↪ Fin n) (q : ℕ) :
    uniformExtraColMeasure J q =
      ProbabilityTheory.uniformOn ((eligibleCols J).powersetCard q : Set (Finset (Fin n))) := rfl

/-- For `q ≤ n - r`, `Matrix.BlindCUR.uniformExtraColMeasure J q` is a probability measure. -/
theorem isProbabilityMeasure_uniformExtraColMeasure {n r q : ℕ} (J : Fin r ↪ Fin n)
    (hqN : q ≤ n - r) : IsProbabilityMeasure (uniformExtraColMeasure J q) := by
  rw [uniformExtraColMeasure_def]
  exact ProbabilityTheory.isProbabilityMeasure_uniformOn (Finset.finite_toSet _)
    (Finset.powersetCard_nonempty.mpr (by simpa [card_eligibleCols] using hqN))

private def eligibleSubtypeEmb {n r : ℕ} (J : Fin r ↪ Fin n) :
    Finset {ℓ : Fin n // ℓ ∈ eligibleCols J} ↪ Finset (Fin n) :=
  (Finset.mapEmbedding (Function.Embedding.subtype (· ∈ eligibleCols J))).toEmbedding

private lemma map_eligibleSubtypeEmb_powersetCard {n r q : ℕ} (J : Fin r ↪ Fin n) :
    ((Finset.univ : Finset {ℓ : Fin n // ℓ ∈ eligibleCols J}).powersetCard q).map
        (eligibleSubtypeEmb J) =
      (eligibleCols J).powersetCard q := by
  ext S
  simp only [Finset.mem_map, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    eligibleSubtypeEmb]
  constructor
  · rintro ⟨T, hTcard, rfl⟩
    refine ⟨fun ℓ hℓ ↦ ?_, by simp [hTcard]⟩
    obtain ⟨u, _, rfl⟩ := Finset.mem_map.mp hℓ; exact u.2
  · rintro ⟨hSsub, hScard⟩
    refine ⟨S.subtype (· ∈ eligibleCols J), ?_, ?_⟩
    · rw [Finset.card_subtype, Finset.filter_true_of_mem (fun ℓ hℓ ↦ hSsub hℓ)]; exact hScard
    · ext ℓ
      simp only [RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
        Finset.mem_subtype, Function.Embedding.subtype_apply, Subtype.exists, exists_and_right,
        exists_eq_right]
      exact ⟨fun ⟨_, h⟩ ↦ h, fun h ↦ ⟨hSsub h, h⟩⟩

private lemma uniformExtraColMeasure_eq_map_uniformSubsetMeasure {n r q : ℕ} (J : Fin r ↪ Fin n) :
    uniformExtraColMeasure J q =
      (ProbabilityTheory.uniformSubsetMeasure {ℓ : Fin n // ℓ ∈ eligibleCols J} q).map
        (eligibleSubtypeEmb J) := by
  rw [uniformExtraColMeasure_def, ProbabilityTheory.uniformSubsetMeasure_def,
    Function.Embedding.map_uniformOn_finset, map_eligibleSubtypeEmb_powersetCard]

/-- Under uniform `q`-subset sampling on `eligibleCols J` (`1 ≤ q ≤ n - r`), every eligible column
`ℓ ∈ eligibleCols J` has inclusion probability `q / (n - r)`. -/
theorem inclusionProb_uniformExtraColMeasure {n r q : ℕ} (J : Fin r ↪ Fin n)
    (hq1 : 1 ≤ q) (hqN : q ≤ n - r) {ℓ : Fin n} (hℓ : ℓ ∈ eligibleCols J) :
    ProbabilityTheory.inclusionProb (uniformExtraColMeasure J q) id ℓ =
      (q : ℝ) / ((n - r : ℕ) : ℝ) := by
  let U := {x : Fin n // x ∈ eligibleCols J}
  have hcardU : Fintype.card U = n - r := by rw [Fintype.card_coe, card_eligibleCols]
  have hsub := ProbabilityTheory.inclusionProb_uniformSubsetMeasure hq1 (hcardU.symm ▸ hqN) ⟨ℓ, hℓ⟩
  rw [hcardU] at hsub
  rw [← hsub, ProbabilityTheory.inclusionProb_def, ProbabilityTheory.inclusionProb_def,
    uniformExtraColMeasure_eq_map_uniformSubsetMeasure]
  have hset : (eligibleSubtypeEmb J) ⁻¹' {S : Finset (Fin n) | ℓ ∈ id S} =
      {T : Finset U | ⟨ℓ, hℓ⟩ ∈ id T} := by
    ext T
    simp only [Set.mem_preimage, Set.mem_ofPred_eq, id_eq, eligibleSubtypeEmb,
      RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply, Finset.mem_map,
      Function.Embedding.subtype_apply, Subtype.exists]
    exact ⟨fun ⟨u, _, hu, heq⟩ ↦ by subst heq; exact hu, fun h ↦ ⟨ℓ, hℓ, h, rfl⟩⟩
  rw [Measure.real, Measure.real,
    Measure.map_apply Measurable.of_discrete (Set.toFinite _).measurableSet, hset]

/-- Under uniform `q`-subset sampling on `eligibleCols J`, any ineligible column
`ℓ ∉ eligibleCols J` has inclusion probability `0`. -/
theorem inclusionProb_uniformExtraColMeasure_of_notMem {n r q : ℕ} (J : Fin r ↪ Fin n)
    {ℓ : Fin n} (hℓ : ℓ ∉ eligibleCols J) :
    ProbabilityTheory.inclusionProb (uniformExtraColMeasure J q) id ℓ = 0 := by
  rw [ProbabilityTheory.inclusionProb_def, uniformExtraColMeasure_def, Measure.real]
  have hinter : ((eligibleCols J).powersetCard q : Set (Finset (Fin n))) ∩
      {S : Finset (Fin n) | ℓ ∈ id S} = ∅ := by
    ext S
    simp only [Set.mem_inter_iff, Finset.mem_coe, Finset.mem_powersetCard, Set.mem_ofPred_eq,
      id_eq, Set.mem_empty_iff_false, iff_false, not_and]
    exact fun ⟨hsub, _⟩ hmem ↦ hℓ (hsub hmem)
  rw [← ProbabilityTheory.uniformOn_inter_self (Finset.finite_toSet _), hinter, measure_empty,
    ENNReal.toReal_zero]

private lemma ae_mem_powersetCard_uniformOn {α : Type*}
    [MeasurableSpace (Finset α)] [MeasurableSingletonClass (Finset α)] (s : Finset α) (q : ℕ) :
    ∀ᵐ T ∂ProbabilityTheory.uniformOn (s.powersetCard q : Set (Finset α)),
      T ∈ s.powersetCard q := by
  classical
  rw [ae_iff]
  change ProbabilityTheory.uniformOn (s.powersetCard q : Set (Finset α))
    {T : Finset α | T ∉ s.powersetCard q} = 0
  rw [← ProbabilityTheory.uniformOn_inter_self (Finset.finite_toSet _)]
  have hinter : (s.powersetCard q : Set (Finset α)) ∩
      {T : Finset α | T ∉ s.powersetCard q} = ∅ := by ext T; simp
  rw [hinter, measure_empty]

/-- **Exact finite-population variance under uniform extra-column sampling without replacement**:
with `N = n - r ≥ 2`, `1 ≤ q ≤ N`, and `w ℓ = (Real.sqrt (inclusionProb μ_unif id ℓ))⁻¹`,
`Var[Z; μ_unif]` equals `((N - q) / (q * (N - 1))) * (N * ∑ colNormSq^2 - (∑ colNormSq)^2)`
over `eligibleCols J`. -/
theorem blindErrorSq_uniform_variance {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hN : 2 ≤ n - r) (hq1 : 1 ≤ q) (hqN : q ≤ n - r) :
    let eligible := eligibleCols J
    let N : ℝ := ((n - r : ℕ) : ℝ)
    let μ_unif := uniformExtraColMeasure J q
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ_unif id ℓ))⁻¹
    let Z : Finset (Fin n) → ℝ := fun S ↦
      if hS : S.card = q then ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2 else 0
    Var[Z; μ_unif] = ((N - q) / (q * (N - 1))) *
      (N * ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2 -
        (∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ) ^ 2) := by
  intro eligible N μ_unif w Z
  let U := {ℓ : Fin n // ℓ ∈ eligible}
  let fU : U → ℝ := fun u ↦ colNormSq (A - A.pinvCurApprox I J) u.1
  let μU := ProbabilityTheory.uniformSubsetMeasure U q
  have hcardU : Fintype.card U = n - r := by rw [Fintype.card_coe, card_eligibleCols]
  have hqU : q ≤ Fintype.card U := hcardU.symm ▸ hqN
  have hprobU : IsProbabilityMeasure μU :=
    ProbabilityTheory.isProbabilityMeasure_uniformSubsetMeasure hqU
  have hZ_meas : AEMeasurable Z μ_unif := by
    dsimp only [μ_unif]; rw [uniformExtraColMeasure_def]
    exact Finset.aemeasurable_uniformOn_finset _ Z
  have hvar_map : Var[Z; μ_unif] = Var[Z ∘ eligibleSubtypeEmb J; μU] := by
    dsimp only [μ_unif] at hZ_meas ⊢
    rw [uniformExtraColMeasure_eq_map_uniformSubsetMeasure J] at hZ_meas ⊢
    exact ProbabilityTheory.variance_map hZ_meas Measurable.of_discrete.aemeasurable
  have hae : Z ∘ eligibleSubtypeEmb J =ᵐ[μU] ProbabilityTheory.horvitzThompsonEst μU id fU := by
    have hae_mem : ∀ᵐ T ∂μU, T ∈ (Finset.univ : Finset U).powersetCard q := by
      simpa only [μU, ProbabilityTheory.uniformSubsetMeasure_def] using
        ae_mem_powersetCard_uniformOn (Finset.univ : Finset U) q
    filter_upwards [hae_mem] with T hT
    have hScard : (eligibleSubtypeEmb J T).card = q := by
      simp [eligibleSubtypeEmb, (Finset.mem_powersetCard.mp hT).2]
    dsimp only [Function.comp_apply, Z]
    rw [dite_eq_left_of_eq_true (eq_true hScard), frobenius_norm_sq_mul_extraColSketchMatrix,
      ProbabilityTheory.horvitzThompsonEst_def]
    simp only [eligibleSubtypeEmb, RelEmbedding.coe_toEmbedding, Finset.mapEmbedding_apply,
      Finset.sum_map, Function.Embedding.subtype_apply, id_eq]
    refine Finset.sum_congr rfl fun u _ ↦ ?_
    have hpi : ProbabilityTheory.inclusionProb μ_unif id u.1 =
        ProbabilityTheory.inclusionProb μU id u := by
      rw [inclusionProb_uniformExtraColMeasure J hq1 hqN u.2,
        ProbabilityTheory.inclusionProb_uniformSubsetMeasure hq1 hqU u, hcardU]
    dsimp only [w, fU]
    rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ_unif id u.1), hpi]
  rw [hvar_map, ProbabilityTheory.variance_congr hae,
    ProbabilityTheory.variance_horvitzThompsonEst_uniformSubsetMeasure
      (hcardU.symm ▸ hN) hq1 hqU fU, hcardU]
  have hsum1 : ∑ u : U, fU u = ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_coe_sort eligible (colNormSq (A - A.pinvCurApprox I J))
  have hsum2 : ∑ u : U, fU u ^ 2 = ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2 := by
    rw [Finset.univ_eq_attach]
    exact Finset.sum_coe_sort eligible (fun ℓ ↦ colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2)
  rw [hsum1, hsum2]

/-- **Uniform sampling variance when `A.submatrix I J` has full column rank `r`**: column
interpolation gives `∑ ℓ ∈ eligibleCols J, colNormSq (A - A.pinvCurApprox I J) ℓ =`
`‖A - A.pinvCurApprox I J‖_F ^ 2`. -/
theorem blindErrorSq_uniform_variance_of_rank_eq {𝕜 : Type*} [RCLike 𝕜] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hrank : (A.submatrix I J).rank = r) (hN : 2 ≤ n - r) (hq1 : 1 ≤ q) (hqN : q ≤ n - r) :
    let eligible := eligibleCols J
    let N : ℝ := ((n - r : ℕ) : ℝ)
    let μ_unif := uniformExtraColMeasure J q
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ_unif id ℓ))⁻¹
    let Z : Finset (Fin n) → ℝ := fun S ↦
      if hS : S.card = q then ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2 else 0
    Var[Z; μ_unif] = ((N - q) / (q * (N - 1))) *
      (N * ∑ ℓ ∈ eligible, colNormSq (A - A.pinvCurApprox I J) ℓ ^ 2 -
        (‖A - A.pinvCurApprox I J‖ ^ 2) ^ 2) := by
  intro eligible N μ_unif w Z
  rw [blindErrorSq_uniform_variance A I J hN hq1 hqN]; dsimp only [eligible]
  rw [eligibleCols_def, sum_eligible_colNormSq_eq_frobenius_norm_sq_of_rank A I J hrank]

end UniformVariance

/-! ### 4. Root-scale bias, second-order Taylor approximation, and tail bounds -/

section RootScaleBiasAndTails

/-- **Root-scale Jensen underestimate**: under the unbiasedness hypotheses, the expected blind CUR
Frobenius error estimate is at most the true CUR Frobenius error `‖A - A.pinvCurApprox I J‖_F`. -/
theorem blindError_jensen_le
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ) :
    let p := ProbabilityTheory.inclusionProb μ Jq
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (p ℓ))⁻¹
    ∫ ω, ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ∂μ ≤
      ‖A - A.pinvCurApprox I J‖ := by
  intro p w
  let Z : Ω → ℝ := fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ ^ 2
  have hj := ProbabilityTheory.integral_sqrt_le_sqrt_integral
    (ae_of_all _ fun ω ↦ sq_nonneg (‖(A - A.pinvCurApprox I J) *
      extraColSketchMatrix w (Jq ω) (hq ω)‖)) (integrable_blindErrorSq A I J hq hJq_meas)
  have hsqrtZ : (fun ω ↦ Real.sqrt (Z ω)) =
      fun ω ↦ ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ :=
    funext fun ω ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hsqrtZ, blindErrorSq_unbiased A I J hr hJq_sub hq hJq_meas hp,
    Real.sqrt_sq (norm_nonneg _)] at hj
  exact hj

/-- **Second-order Taylor bias approximation for the root-scale blind CUR estimator**: when
`A ≠ A.pinvCurApprox I J`, the delta-method second-order approximation of `Real.sqrt` at mean
`‖A - A.pinvCurApprox I J‖_F ^ 2` and variance `ξSq` equals
`‖A - A.pinvCurApprox I J‖_F - ξSq / (8 * ‖A - A.pinvCurApprox I J‖_F ^ 3)`. -/
theorem blindError_taylor_bias {𝕜 : Type*} [RCLike 𝕜] {m n s r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hne : A ≠ A.pinvCurApprox I J) (ξSq : ℝ) :
    ProbabilityTheory.taylorMeanApprox Real.sqrt (‖A - A.pinvCurApprox I J‖ ^ 2) ξSq =
      ‖A - A.pinvCurApprox I J‖ - ξSq / (8 * ‖A - A.pinvCurApprox I J‖ ^ 3) := by
  set E : Matrix (Fin m) (Fin n) 𝕜 := A - A.pinvCurApprox I J
  have hE_pos : 0 < ‖E‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  rw [ProbabilityTheory.taylorMeanApprox_sqrt (sq_pos_of_pos hE_pos) ξSq, Real.sqrt_sq hE_pos.le,
    show (‖E‖ ^ 2) ^ (3 / 2 : ℝ) = ‖E‖ ^ 3 by
      rw [← Real.rpow_natCast ‖E‖ 2, ← Real.rpow_mul hE_pos.le]; norm_num]

private lemma sqrt_ht_blindError_eq {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    (μ : Measure Ω) {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m)
    (J : Fin r ↪ Fin n) (Jq : Ω → Finset (Fin n)) (hq : ∀ ω, (Jq ω).card = q) (ω : Ω) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    Real.sqrt
        (ProbabilityTheory.horvitzThompsonEst μ Jq (colNormSq (A - A.pinvCurApprox I J)) ω) =
      ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ := by
  intro w; rw [← frobenius_norm_sq_blindError_eq_horvitzThompsonEst μ A I J Jq hq ω,
    Real.sqrt_sq (norm_nonneg _)]

private lemma sqrt_sum_colNormSq_eq_of_unbiased {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] {m n s r q : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q) (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ) :
    Real.sqrt (∑ ℓ : Fin n, colNormSq (A - A.pinvCurApprox I J) ℓ) =
      ‖A - A.pinvCurApprox I J‖ := by
  have hexp := blindErrorSq_unbiased A I J hr hJq_sub hq hJq_meas hp
  rw [← frobenius_norm_sq_eq_sum_colNormSq, ← hexp,
    blindErrorSq_unbiased A I J hr hJq_sub hq hJq_meas hp, Real.sqrt_sq (norm_nonneg _)]

/-- **Two-sided root-scale relative-error tail bound**: for every `ε ≥ 0`, under the relative-error
sub-Gaussian hypotheses (`A ≠ A.pinvCurApprox I J`),
`μ.real {ω | ε ≤ |‖E * S_q ω‖_F - ‖E‖_F| / ‖E‖_F}` (`E = A - A.pinvCurApprox I J`) is at most
`2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2)`. -/
theorem blindError_abs_rel_tail
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ)
    (hne : A ≠ A.pinvCurApprox I J) {ε : ℝ} (hε : 0 ≤ ε) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    let M := (nonzeroResidualCols A I J).sup' ((nonzeroResidualCols_nonempty_iff A I J).mpr hne)
      (fun ℓ ↦ (w ℓ) ^ 2)
    μ.real {ω | ε ≤
        |‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ -
          ‖A - A.pinvCurApprox I J‖| / ‖A - A.pinvCurApprox I J‖} ≤
      2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2) := by
  intro w M
  have hHT := ProbabilityTheory.measureReal_sqrt_abs_sub_div_ge_le (colNormSq_nonneg _)
    (sum_colNormSq_sub_pos A I J hne) hJq_meas
    (fun ℓ hℓ ↦ hp ℓ ((mem_nonzeroResidualCols_iff A I J ℓ).mpr hℓ)) hε
  dsimp only at hHT; rw [sup_inv_inclusionProb_eq A I J Jq hne] at hHT
  simpa only [sqrt_ht_blindError_eq μ A I J Jq hq,
    sqrt_sum_colNormSq_eq_of_unbiased A I J hr hJq_sub hq hJq_meas hp] using hHT

/-- **Sharp one-sided upper root-scale relative-error tail bound**: for every `ε ≥ 0`, under
the relative-error sub-Gaussian hypotheses (`A ≠ A.pinvCurApprox I J`),
`μ.real {ω | ε ≤ (‖E * S_q ω‖_F - ‖E‖_F) / ‖E‖_F}` (`E = A - A.pinvCurApprox I J`) is at most
`Real.exp (-2 * (ε ^ 2 + 2 * ε) ^ 2 / M ^ 2)`. -/
theorem blindError_rel_upper_tail_sharp
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ)
    (hne : A ≠ A.pinvCurApprox I J) {ε : ℝ} (hε : 0 ≤ ε) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    let M := (nonzeroResidualCols A I J).sup' ((nonzeroResidualCols_nonempty_iff A I J).mpr hne)
      (fun ℓ ↦ (w ℓ) ^ 2)
    μ.real {ω | ε ≤
        (‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ -
          ‖A - A.pinvCurApprox I J‖) / ‖A - A.pinvCurApprox I J‖} ≤
      Real.exp (-2 * (ε ^ 2 + 2 * ε) ^ 2 / M ^ 2) := by
  intro w M
  have hHT := ProbabilityTheory.measureReal_sqrt_sub_div_ge_le (colNormSq_nonneg _)
    (sum_colNormSq_sub_pos A I J hne) hJq_meas
    (fun ℓ hℓ ↦ hp ℓ ((mem_nonzeroResidualCols_iff A I J ℓ).mpr hℓ)) hε
  dsimp only at hHT; rw [sup_inv_inclusionProb_eq A I J Jq hne] at hHT
  simpa only [sqrt_ht_blindError_eq μ A I J Jq hq,
    sqrt_sum_colNormSq_eq_of_unbiased A I J hr hJq_sub hq hJq_meas hp] using hHT

/-- **One-sided upper root-scale relative-error tail bound**: for every `ε ≥ 0`, under the
relative-error sub-Gaussian hypotheses (`A ≠ A.pinvCurApprox I J`),
`μ.real {ω | ε ≤ (‖E * S_q ω‖_F - ‖E‖_F) / ‖E‖_F}` (`E = A - A.pinvCurApprox I J`) is at most
`2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2)`. -/
theorem blindError_rel_upper_tail
    {𝕜 Ω : Type*} [RCLike 𝕜] [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {m n s r q : ℕ} (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n)
    (hr : r < n) {Jq : Ω → Finset (Fin n)}
    (hJq_sub : ∀ ω, Jq ω ⊆ Finset.univ \ Finset.univ.image J)
    (hq : ∀ ω, (Jq ω).card = q)
    (hJq_meas : ∀ ℓ : Fin n, MeasurableSet {ω | ℓ ∈ Jq ω})
    (hp : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq ℓ)
    (hne : A ≠ A.pinvCurApprox I J) {ε : ℝ} (hε : 0 ≤ ε) :
    let w : Fin n → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq ℓ))⁻¹
    let M := (nonzeroResidualCols A I J).sup' ((nonzeroResidualCols_nonempty_iff A I J).mpr hne)
      (fun ℓ ↦ (w ℓ) ^ 2)
    μ.real {ω | ε ≤
        (‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w (Jq ω) (hq ω)‖ -
          ‖A - A.pinvCurApprox I J‖) / ‖A - A.pinvCurApprox I J‖} ≤
      2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2) := by
  intro w M
  refine (blindError_rel_upper_tail_sharp A I J hr hJq_sub hq hJq_meas hp hne hε).trans ?_
  have hsq : (ε ^ 2 - 2 * ε) ^ 2 ≤ (ε ^ 2 + 2 * ε) ^ 2 := by
    have hdiff : (ε ^ 2 + 2 * ε) ^ 2 - (ε ^ 2 - 2 * ε) ^ 2 = 8 * ε ^ 3 := by ring
    linarith [show 0 ≤ 8 * ε ^ 3 by positivity]
  have hexp_le : Real.exp (-2 * (ε ^ 2 + 2 * ε) ^ 2 / M ^ 2) ≤
      Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2) := by
    obtain ⟨ℓ₀, hℓ₀⟩ := (nonzeroResidualCols_nonempty_iff A I J).mpr hne
    have hw_ge : 1 ≤ (w ℓ₀) ^ 2 := by
      dsimp only [w]; rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ Jq ℓ₀)]
      exact (one_le_inv₀ (hp ℓ₀ hℓ₀)).mpr (ProbabilityTheory.inclusionProb_le_one μ Jq ℓ₀)
    have hM_ge : 1 ≤ M := hw_ge.trans (Finset.le_sup' (fun ℓ ↦ (w ℓ) ^ 2) hℓ₀)
    apply Real.exp_le_exp.mpr
    rw [div_le_div_iff_of_pos_right (sq_pos_of_pos (by linarith))]
    nlinarith
  linarith [Real.exp_pos (-2 * (ε ^ 2 - 2 * ε) ^ 2 / M ^ 2)]

end RootScaleBiasAndTails

/-! ### 5. Joint non-vacuity witness -/

section Witnesses

/-- **Joint non-vacuity witness for the blind CUR estimator**: a concrete `4 × 5` real matrix `A`
with `r = 2`, `q = 2`, invertible `2 × 2` intersection `A.submatrix I J`, nontrivial CUR
approximation `A.pinvCurApprox I J ≠ 0` and residual `A ≠ A.pinvCurApprox I J`, and `N = 3`
eligible columns under uniform `q = 2` sampling, simultaneously satisfying unbiasedness,
relative-error sub-Gaussianity, exact positive variance `49 / 2 > 0`, and root-scale tail
concentration. -/
theorem exists_blindEstimator_joint_witness :
    ∃ (A : Matrix (Fin 4) (Fin 5) ℝ) (I : Fin 2 ↪ Fin 4) (J : Fin 2 ↪ Fin 5),
      let μ := uniformExtraColMeasure J 2
      let w : Fin 5 → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ id ℓ))⁻¹
      let Z : Finset (Fin 5) → ℝ := fun S ↦
        if hS : S.card = 2 then
          ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2
        else 0
      IsUnit (A.submatrix I J) ∧
      (A.submatrix I J).rank = 2 ∧
      A.pinvCurApprox I J ≠ 0 ∧
      A ≠ A.pinvCurApprox I J ∧
      (eligibleCols J).card = 3 ∧
      IsProbabilityMeasure μ ∧
      (∫ S, Z S ∂μ = ‖A - A.pinvCurApprox I J‖ ^ 2) ∧
      ‖A - A.pinvCurApprox I J‖ ^ 2 = 14 ∧
      ProbabilityTheory.IsSubgaussian (fun S ↦ (Z S - ∫ y, Z y ∂μ) / ∫ y, Z y ∂μ) (3 / 4) μ ∧
      Var[Z; μ] = 49 / 2 ∧
      0 < Var[Z; μ] ∧
      (∀ ε : ℝ, 0 ≤ ε →
        μ.real {S | ε ≤
          |Real.sqrt (Z S) - ‖A - A.pinvCurApprox I J‖| / ‖A - A.pinvCurApprox I J‖} ≤
          2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / (3 / 2 : ℝ) ^ 2)) := by
  let A : Matrix (Fin 4) (Fin 5) ℝ := Matrix.of fun i j ↦
    if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else if i = 1 ∧ j = 1 then 1
    else if i = 2 ∧ j = 2 then 1 else if i = 2 ∧ j = 3 then 2
    else if i = 3 ∧ j = 4 then 3 else 0
  let I : Fin 2 ↪ Fin 4 := Fin.castLEEmb (by decide)
  let J : Fin 2 ↪ Fin 5 := Fin.castLEEmb (by decide)
  let μ := uniformExtraColMeasure J 2
  let w : Fin 5 → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ id ℓ))⁻¹
  let Z : Finset (Fin 5) → ℝ := fun S ↦
    if hS : S.card = 2 then ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w S hS‖ ^ 2 else 0
  have hAIJ : A.submatrix I J = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp [A, I, J]
  have hAIJ_unit : IsUnit (A.submatrix I J) := hAIJ ▸ isUnit_one
  have hAIJ_rank : (A.submatrix I J).rank = 2 := by rw [hAIJ, Matrix.rank_one, Fintype.card_fin]
  have hcur : A.pinvCurApprox I J = Matrix.of fun i j ↦
      if i = 0 ∧ (j = 0 ∨ j = 2) then 1 else if i = 1 ∧ j = 1 then 1 else 0 := by
    rw [Matrix.pinvCurApprox_def, hAIJ, Matrix.pinv_one, Matrix.mul_one]
    ext i j; fin_cases i <;> fin_cases j <;> simp [A, I, J, Matrix.mul_apply, Fin.sum_univ_two]
  have hcur_ne0 : A.pinvCurApprox I J ≠ 0 := fun h0 ↦ by
    have h00 := congrArg (fun M : Matrix (Fin 4) (Fin 5) ℝ ↦ M 0 0) h0; simp [hcur] at h00
  have hres : A - A.pinvCurApprox I J = Matrix.of fun i j ↦
      if i = 2 ∧ j = 2 then 1 else if i = 2 ∧ j = 3 then 2
      else if i = 3 ∧ j = 4 then 3 else 0 := by
    rw [hcur]; ext i j; fin_cases i <;> fin_cases j <;> simp [A]
  have hne : A ≠ A.pinvCurApprox I J := fun heq ↦ by
    have h22 := congrArg (fun M : Matrix (Fin 4) (Fin 5) ℝ ↦ M 2 2) (sub_eq_zero.mpr heq)
    rw [hres] at h22; simp at h22
  have hc : ∀ ℓ : Fin 5, colNormSq (A - A.pinvCurApprox I J) ℓ = ![0, 0, 1, 4, 9] ℓ := fun ℓ ↦ by
    fin_cases ℓ <;> simp [colNormSq_def, hres] <;> norm_num
  have hnorm_sq : ‖A - A.pinvCurApprox I J‖ ^ 2 = 14 := by
    rw [frobenius_norm_sq_eq_sum_colNormSq, Fin.sum_univ_five]
    simp only [hc, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    norm_num
  have helig_card : (eligibleCols J).card = 3 := by rw [card_eligibleCols]
  have helig_eq : eligibleCols J = {2, 3, 4} := by
    ext ℓ; fin_cases ℓ <;> simp [eligibleCols_def, J]
  have hprob : IsProbabilityMeasure μ := isProbabilityMeasure_uniformExtraColMeasure J (by norm_num)
  let S₀ : Finset (Fin 5) := {2, 3}
  have hS₀_mem : S₀ ∈ (eligibleCols J).powersetCard 2 := by
    rw [Finset.mem_powersetCard, helig_eq]; decide
  let Jq' : Finset (Fin 5) → Finset (Fin 5) := fun S ↦
    if S ∈ (eligibleCols J).powersetCard 2 then S else S₀
  have hJq'_sub : ∀ S, Jq' S ⊆ Finset.univ \ Finset.univ.image J := fun S ↦ by
    dsimp only [Jq']; rw [← eligibleCols_def]; split_ifs with hS
    · exact (Finset.mem_powersetCard.mp hS).1
    · exact (Finset.mem_powersetCard.mp hS₀_mem).1
  have hq' : ∀ S, (Jq' S).card = 2 := fun S ↦ by
    dsimp only [Jq']; split_ifs with hS
    · exact (Finset.mem_powersetCard.mp hS).2
    · exact (Finset.mem_powersetCard.mp hS₀_mem).2
  have hJq'_meas : ∀ ℓ : Fin 5, MeasurableSet {S | ℓ ∈ Jq' S} :=
    fun _ ↦ (Set.toFinite _).measurableSet
  have hae_mem : ∀ᵐ S ∂μ, S ∈ (eligibleCols J).powersetCard 2 := by
    simpa only [μ, uniformExtraColMeasure_def] using
      ae_mem_powersetCard_uniformOn (eligibleCols J) 2
  have hp_eq : ∀ ℓ : Fin 5,
      ProbabilityTheory.inclusionProb μ Jq' ℓ = ProbabilityTheory.inclusionProb μ id ℓ := fun ℓ ↦ by
    rw [ProbabilityTheory.inclusionProb_def, ProbabilityTheory.inclusionProb_def]
    refine measureReal_congr ?_
    filter_upwards [hae_mem] with S hS; dsimp only [Jq']; split_ifs; rfl
  let w' : Fin 5 → ℝ := fun ℓ ↦ (Real.sqrt (ProbabilityTheory.inclusionProb μ Jq' ℓ))⁻¹
  have hw'_eq : w' = w := funext fun ℓ ↦ by simp [w', w, hp_eq ℓ]
  have hp_unif : ∀ ℓ ∈ eligibleCols J, ProbabilityTheory.inclusionProb μ Jq' ℓ = 2 / 3 :=
    fun ℓ hℓ ↦ by
      rw [hp_eq ℓ, inclusionProb_uniformExtraColMeasure J (by norm_num) (by norm_num) hℓ]; norm_num
  have hp_pos : ∀ ℓ ∈ nonzeroResidualCols A I J, 0 < ProbabilityTheory.inclusionProb μ Jq' ℓ :=
    fun ℓ hℓ ↦ by
      have hℓ_elig : ℓ ∈ eligibleCols J := by
        simpa [eligibleCols_def] using
          nonzeroResidualCols_subset_eligible_of_rank A I J hAIJ_rank hℓ
      rw [hp_unif ℓ hℓ_elig]; norm_num
  let Z' : Finset (Fin 5) → ℝ := fun S ↦
    ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w' (Jq' S) (hq' S)‖ ^ 2
  have hae_Z : Z =ᵐ[μ] Z' := by
    filter_upwards [hae_mem] with S hS
    have hScard : S.card = 2 := (Finset.mem_powersetCard.mp hS).2
    dsimp only [Z, Z']
    rw [dite_eq_left_of_eq_true (eq_true hScard), frobenius_norm_sq_mul_extraColSketchMatrix,
      frobenius_norm_sq_mul_extraColSketchMatrix, hw'_eq]
    dsimp only [Jq']; split_ifs; rfl
  have hexp' := blindErrorSq_unbiased A I J (by norm_num) hJq'_sub hq' hJq'_meas hp_pos
  have hexp : ∫ S, Z S ∂μ = ‖A - A.pinvCurApprox I J‖ ^ 2 := by
    rw [integral_congr_ae hae_Z]; exact hexp'
  have hw_sq_unif : ∀ ℓ ∈ eligibleCols J, (w' ℓ) ^ 2 = 3 / 2 := fun ℓ hℓ ↦ by
    dsimp only [w']
    rw [inv_pow, Real.sq_sqrt (ProbabilityTheory.inclusionProb_nonneg μ Jq' ℓ), hp_unif ℓ hℓ]
    norm_num
  have hM_eq : (nonzeroResidualCols A I J).sup'
      ((nonzeroResidualCols_nonempty_iff A I J).mpr hne) (fun ℓ ↦ (w' ℓ) ^ 2) = 3 / 2 := by
    refine le_antisymm (Finset.sup'_le _ _ fun ℓ hℓ ↦ (hw_sq_unif ℓ ?_).le) ?_
    · simpa [eligibleCols_def] using nonzeroResidualCols_subset_eligible_of_rank A I J hAIJ_rank hℓ
    · exact (hw_sq_unif 2 (by simp [helig_eq])).symm.le.trans
        (Finset.le_sup' (fun ℓ ↦ (w' ℓ) ^ 2) (by rw [mem_nonzeroResidualCols_iff, hc 2]; norm_num))
  have hsubG' := blindErrorSq_rel_subgaussian A I J (by norm_num) hJq'_sub hq' hJq'_meas hp_pos hne
  dsimp only at hsubG'; rw [hM_eq, show (3 / 2 : ℝ) / 2 = 3 / 4 by norm_num] at hsubG'
  have hsubG : ProbabilityTheory.IsSubgaussian
      (fun S ↦ (Z S - ∫ y, Z y ∂μ) / ∫ y, Z y ∂μ) (3 / 4) μ := by
    rw [ProbabilityTheory.isSubgaussian_iff] at hsubG' ⊢
    have hint_eq : ∫ y, Z y ∂μ = ∫ y, Z' y ∂μ := integral_congr_ae hae_Z
    have hae_num : (fun S ↦ (Z' S - ∫ y, Z' y ∂μ) / ∫ y, Z' y ∂μ) =ᵐ[μ]
        (fun S ↦ (Z S - ∫ y, Z y ∂μ) / ∫ y, Z y ∂μ) := by
      filter_upwards [hae_Z] with S hS; rw [hS, hint_eq]
    have hint_rel := integral_congr_ae hae_num
    refine ⟨hsubG'.1, hsubG'.2.congr ?_⟩
    filter_upwards [hae_num] with S hS; rw [hS, hint_rel]
  have hvar : Var[Z; μ] = 49 / 2 := by
    have hvar_eq := blindErrorSq_uniform_variance_of_rank_eq (q := 2) A I J hAIJ_rank
      (by norm_num) (by norm_num) (by norm_num)
    dsimp only at hvar_eq
    rw [hvar_eq, helig_eq, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, hc 2, hc 3, hc 4, hnorm_sq]; norm_num
  have htail : ∀ ε : ℝ, 0 ≤ ε →
      μ.real {S | ε ≤
        |Real.sqrt (Z S) - ‖A - A.pinvCurApprox I J‖| / ‖A - A.pinvCurApprox I J‖} ≤
        2 * Real.exp (-2 * (ε ^ 2 - 2 * ε) ^ 2 / (3 / 2 : ℝ) ^ 2) := fun ε hε ↦ by
    have ht' := blindError_abs_rel_tail A I J (by norm_num) hJq'_sub hq' hJq'_meas hp_pos hne hε
    dsimp only at ht'; rw [hM_eq] at ht'
    refine (le_of_eq (measureReal_congr ?_)).trans ht'
    filter_upwards [hae_Z] with S hS
    have hsqrtZ : Real.sqrt (Z S) =
        ‖(A - A.pinvCurApprox I J) * extraColSketchMatrix w' (Jq' S) (hq' S)‖ := by
      rw [hS]; exact Real.sqrt_sq (norm_nonneg _)
    dsimp only [w'] at hsqrtZ; simp only [hsqrtZ]
  exact ⟨A, I, J, hAIJ_unit, hAIJ_rank, hcur_ne0, hne, helig_card, hprob, hexp, hnorm_sq,
    hsubG, hvar, by rw [hvar]; norm_num, htail⟩

end Witnesses

end Matrix.BlindCUR
