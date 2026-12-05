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

public import PaperLib.LinearAlgebra.Quaternion.EckartYoung
public import PaperLib.NumericalAnalysis.LinearAlgebra.GeneralizedNystrom

import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Preliminaries and Leave-Right-Out Error Estimators for CUR Approximation

This module formalizes Sections 2 and 3 of Lorenzo Lazzarino, Katherine J. Pearce, and
Nathaniel Pritchard, *"Blind error estimation for CUR approximation"* (`arXiv:2609.23810`), inside
`namespace Matrix.BlindCUR`:

1. **Singular Value Decomposition and Eckart–Young (Section 2.2)**:
   `Matrix.BlindCUR.exists_svd_eckartYoung_of_rank_le` establishes ordered SVD factorization over
   `𝕜 ∈ {ℝ, ℂ}` together with rank bound, exact tail-sum Frobenius error, and global rank-`k`
   Frobenius optimality for `Matrix.svdTrunc`.
2. **Generalized Nyström Approximation (Section 2.3)**:
   `Matrix.BlindCUR.genNystrom_exact_recovery` and
   `Matrix.BlindCUR.genNystrom_frobenius_norm_sub_eq_zero_of_rank_eq` establish exact recovery and
   zero Frobenius error when the core matrix `H = Yᴴ * A * X` preserves the rank of `A`.
3. **CUR Decomposition and Best-Approximation CUR (Section 2.4)**:
   `Matrix.BlindCUR.curBestApprox_minimizes_frobenius` and
   `Matrix.BlindCUR.curBestApprox_le_pinvCurApprox` formalize Frobenius optimality of
   `C⁺ * A * R₀⁺`, `Matrix.BlindCUR.curApprox_eq_genNystrom` identifies `A.pinvCurApprox I J`
   with generalized Nyström at identity submatrix skeletons, and
   `Matrix.BlindCUR.curApprox_interpolates_skeletons` collects intersection, full-column-rank
   column, and full-row-rank row interpolation.
4. **Leave-Right-Out (LRO) for Generalized Nyström (Section 3.1)**:
   `Matrix.BlindCUR.lro_pos_diag_inv_gram`, `Matrix.BlindCUR.lro_naive_eq_fast`, and
   `Matrix.BlindCUR.exists_fastLRO_eq_naiveLRO` verify strict positivity of inverse-Gram diagonal
   denominators, the algebraic equivalence between `Matrix.naiveLRO` and `Matrix.fastLRO`, and
   existence of the thin QR factors `(Q_X, R_X)` when `H = Yᴴ * A * X` has full column rank.
5. **Leave-Right-Out (LRO) for CUR and Adversarial Failure (Section 3.2)**:
   `Matrix.BlindCUR.curLRO` specializes `Matrix.naiveLRO` to identity submatrix skeletons,
   `Matrix.BlindCUR.curLRO_eq_sqrt_sum` and `Matrix.BlindCUR.curLRO_eq_fastLRO` express CUR LRO
   both via leave-one-column-out CUR approximations and via the fast QR formula, and
   `Matrix.BlindCUR.exists_curLRO_arbitrary_underestimate` constructs `4 × 4` block-diagonal
   matrices where CUR LRO equals `1` while the true Frobenius error exceeds any prescribed `B : ℝ`.

## Main declarations

- `Matrix.BlindCUR.exists_svd_eckartYoung_of_rank_le`.
- `Matrix.BlindCUR.genNystrom_exact_recovery`,
  `Matrix.BlindCUR.genNystrom_frobenius_norm_sub_eq_zero_of_rank_eq`.
- `Matrix.BlindCUR.curBestApprox_minimizes_frobenius`,
  `Matrix.BlindCUR.curBestApprox_le_pinvCurApprox`, `Matrix.BlindCUR.curApprox_eq_genNystrom`,
  `Matrix.BlindCUR.curApprox_interpolates_skeletons`.
- `Matrix.BlindCUR.lro_pos_diag_inv_gram`, `Matrix.BlindCUR.lro_naive_eq_fast`,
  `Matrix.BlindCUR.exists_fastLRO_eq_naiveLRO`.
- `Matrix.BlindCUR.curLRO`, `Matrix.BlindCUR.curLRO_def`, `Matrix.BlindCUR.curLRO_zero`,
  `Matrix.BlindCUR.curLRO_nonneg`, `Matrix.BlindCUR.curLRO_eq_sqrt_sum`,
  `Matrix.BlindCUR.curLRO_eq_fastLRO`, `Matrix.BlindCUR.exists_curLRO_arbitrary_underestimate`.

## Source correspondence

- `sections/preliminaries.tex`:
  - `\label{sec:svd}`: `Matrix.BlindCUR.exists_svd_eckartYoung_of_rank_le`.
  - `\label{sec:N-GN-approx}`, `\label{eq:genNys}`:
    `Matrix.BlindCUR.genNystrom_exact_recovery`,
    `Matrix.BlindCUR.genNystrom_frobenius_norm_sub_eq_zero_of_rank_eq`.
  - `\label{sec:CUR}`, `\label{eq:CUR}`: `Matrix.BlindCUR.curBestApprox_minimizes_frobenius`,
    `Matrix.BlindCUR.curBestApprox_le_pinvCurApprox`, `Matrix.BlindCUR.curApprox_eq_genNystrom`,
    `Matrix.BlindCUR.curApprox_interpolates_skeletons`.
- `sections/loo.tex`:
  - `\label{subsec:LRO_GN}`, `\label{eq:replicateLRO}`:
    `Matrix.BlindCUR.lro_pos_diag_inv_gram`, `Matrix.BlindCUR.lro_naive_eq_fast`,
    `Matrix.BlindCUR.exists_fastLRO_eq_naiveLRO`.
  - `\label{subsec:LRO-cur}`: `Matrix.BlindCUR.curLRO`, `Matrix.BlindCUR.curLRO_def`,
    `Matrix.BlindCUR.curLRO_zero`, `Matrix.BlindCUR.curLRO_nonneg`,
    `Matrix.BlindCUR.curLRO_eq_sqrt_sum`, `Matrix.BlindCUR.curLRO_eq_fastLRO`,
    `Matrix.BlindCUR.exists_curLRO_arbitrary_underestimate`.

## Formalization Notes

None.
-/

@[expose] public section

open scoped Matrix ComplexOrder

namespace Matrix.BlindCUR

/-! ### 1. Singular value decomposition and Eckart–Young theorem (Section 2.2) -/

section SVDEckartYoung

open scoped Matrix.Norms.Frobenius in
/-- **Ordered singular value decomposition and Frobenius-norm Eckart–Young theorem**: over
`𝕜 ∈ {ℝ, ℂ}`, every matrix `A : Matrix (Fin m) (Fin n) 𝕜` admits unitary matrices
`U : Matrix (Fin m) (Fin m) 𝕜` and `V : Matrix (Fin n) (Fin n) 𝕜` giving the ordered SVD
`A = U * rectDiagonal m n (fun i ↦ (σ i : 𝕜)) * Vᴴ` for `σ i = (toEuclideanLin A).singularValues i`,
such that for every `k : ℕ`, the rank-`k` truncation `A_k = svdTrunc U (fun i ↦ (σ i : 𝕜)) V k`
has rank at most `k`, squared Frobenius error `∑ i ∈ Finset.Ico k (min m n), σ_i ^ 2`, and
minimal Frobenius error among all matrices of rank at most `k`. -/
theorem exists_svd_eckartYoung_of_rank_le {𝕜 : Type*} [RCLike 𝕜] {m n : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) :
    ∃ (U : Matrix (Fin m) (Fin m) 𝕜) (V : Matrix (Fin n) (Fin n) 𝕜),
      U ∈ unitary (Matrix (Fin m) (Fin m) 𝕜) ∧
      V ∈ unitary (Matrix (Fin n) (Fin n) 𝕜) ∧
      let σ : Fin (min m n) → ℝ := fun i ↦ (toEuclideanLin A).singularValues i
      Antitone σ ∧ (∀ i, 0 ≤ σ i) ∧
      A = U * rectDiagonal m n (fun i ↦ (σ i : 𝕜)) * Vᴴ ∧
      ∀ k : ℕ,
        let A_k := svdTrunc U (fun i ↦ (σ i : 𝕜)) V k
        A_k.rank ≤ k ∧
        ‖A - A_k‖ ^ 2 = ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 ∧
        ∀ B : Matrix (Fin m) (Fin n) 𝕜, B.rank ≤ k → ‖A - A_k‖ ≤ ‖A - B‖ := by
  obtain ⟨U, V, hU, hV, hA⟩ := exists_ordered_svd_rclike A
  refine ⟨U, V, hU, hV, fun _ _ hij ↦ (toEuclideanLin A).singularValues_antitone hij,
    fun i ↦ (toEuclideanLin A).singularValues_nonneg i, hA, fun k ↦ ?_⟩
  have hsum :
      ∑ i ∈ Finset.univ.filter (fun i : Fin (min m n) ↦ k ≤ (i : ℕ)),
          ((toEuclideanLin A).singularValues i) ^ 2 =
        ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 :=
    Finset.sum_bij (fun i _ ↦ (i : ℕ))
      (fun i hi ↦ Finset.mem_Ico.mpr ⟨(Finset.mem_filter.mp hi).2, i.2⟩)
      (fun _ _ _ _ h ↦ Fin.ext h)
      (fun j hj ↦ ⟨⟨j, (Finset.mem_Ico.mp hj).2⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_Ico.mp hj).1⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  have herr :
      ‖A - svdTrunc U (fun i : Fin (min m n) ↦ ((toEuclideanLin A).singularValues i : 𝕜)) V k‖ ^ 2 =
        ∑ i ∈ Finset.Ico k (min m n), (toEuclideanLin A).singularValues i ^ 2 :=
    (frobenius_norm_sq_sub_svdTrunc_eq hU hV hA k).trans hsum
  refine ⟨rank_svdTrunc_le U _ V k, herr, fun B hB ↦ ?_⟩
  refine (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp ?_
  rw [herr]
  exact frobenius_norm_sq_sub_le_of_rank_le A B hB

end SVDEckartYoung

/-! ### 2. Generalized Nyström approximation (Section 2.3) -/

section GenNystrom

/-- **Exact generalized Nyström recovery**: over any star-ordered field `R`, if the core matrix
`Yᴴ * A * X` has the same rank as `A`, then `genNystromApprox A X Y = A`. -/
theorem genNystrom_exact_recovery {R m n r s : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    (A : Matrix m n R) (X : Matrix n r R) (Y : Matrix m s R)
    (hrank : (Yᴴ * A * X).rank = A.rank) :
    genNystromApprox A X Y = A :=
  genNystromApprox_eq_self_of_rank_eq A X Y hrank

open scoped Matrix.Norms.Frobenius in
/-- **Zero Frobenius error for rank-preserving generalized Nyström**: over `𝕜 ∈ {ℝ, ℂ}`, if the
core matrix `Yᴴ * A * X` has the same rank as `A`, then `‖A - genNystromApprox A X Y‖ = 0`. -/
theorem genNystrom_frobenius_norm_sub_eq_zero_of_rank_eq {𝕜 m n r s : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype r] [Fintype s]
    (A : Matrix m n 𝕜) (X : Matrix n r 𝕜) (Y : Matrix m s 𝕜)
    (hrank : (Yᴴ * A * X).rank = A.rank) :
    ‖A - genNystromApprox A X Y‖ = 0 := by
  rw [genNystrom_exact_recovery A X Y hrank, sub_self, norm_zero]

end GenNystrom

/-! ### 3. CUR decomposition and best-approximation CUR (Section 2.4) -/

section CUR

open scoped Matrix.Norms.Frobenius in
/-- **Global Frobenius optimality of best-approximation CUR**: over `𝕜 ∈ {ℝ, ℂ}`, for any column
factor `C : Matrix m p 𝕜` and row factor `R₀ : Matrix s n 𝕜`, `curBestApprox A C R₀` minimizes
the Frobenius error `‖A - C * U * R₀‖` over all core matrices `U : Matrix p s 𝕜`. -/
theorem curBestApprox_minimizes_frobenius {𝕜 m n p s : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] [Fintype s]
    (A : Matrix m n 𝕜) (C : Matrix m p 𝕜) (R₀ : Matrix s n 𝕜) (U : Matrix p s 𝕜) :
    ‖A - curBestApprox A C R₀‖ ≤ ‖A - C * U * R₀‖ :=
  frobenius_norm_sub_curBestApprox_le A C R₀ U

open scoped Matrix.Norms.Frobenius in
/-- **Best-approximation CUR improves on intersection-pseudoinverse CUR**: for any row and column
selectors `I : p → m` and `J : q → n`, `curBestApprox A (A.submatrix id J) (A.submatrix I id)`
achieves Frobenius error at most `‖A - A.pinvCurApprox I J‖`. -/
theorem curBestApprox_le_pinvCurApprox {𝕜 m n p q : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype p] [Fintype q]
    (A : Matrix m n 𝕜) (I : p → m) (J : q → n) :
    ‖A - curBestApprox A (A.submatrix id J) (A.submatrix I id)‖ ≤ ‖A - A.pinvCurApprox I J‖ :=
  curBestApprox_minimizes_frobenius A (A.submatrix id J) (A.submatrix I id)
    (A.submatrix I J).pinv

/-- **CUR as a generalized Nyström approximation**: for row skeleton embedding `I : Fin s ↪ Fin m`
and column skeleton embedding `J : Fin r ↪ Fin n`, `A.pinvCurApprox I J` equals
`genNystromApprox A ((1 : Matrix (Fin n) (Fin n) R).submatrix id J)`
`((1 : Matrix (Fin m) (Fin m) R).submatrix id I)`. -/
theorem curApprox_eq_genNystrom {R : Type*} [Field R] [PartialOrder R] [StarRing R]
    [StarOrderedRing R] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) R) (I : Fin s ↪ Fin m) (J : Fin r ↪ Fin n) :
    A.pinvCurApprox I J =
      genNystromApprox A ((1 : Matrix (Fin n) (Fin n) R).submatrix id J)
        ((1 : Matrix (Fin m) (Fin m) R).submatrix id I) :=
  (genNystromApprox_submatrix_one_eq_pinvCurApprox A I J).symm

/-- **Skeleton interpolation of `Matrix.pinvCurApprox`**: for any matrix `A : Matrix m n R` over
a star-ordered field `R` and selectors `I : p → m`, `J : q → n`, `A.pinvCurApprox I J` always
interpolates `A` on `I × J`, interpolates all columns `J` when `A.submatrix I J` has full column
rank `Fintype.card q`, and interpolates all rows `I` when `A.submatrix I J` has full row rank
`Fintype.card p`. -/
theorem curApprox_interpolates_skeletons {R m n p q : Type*} [Field R] [PartialOrder R]
    [StarRing R] [StarOrderedRing R] [Fintype p] [Fintype q]
    (A : Matrix m n R) (I : p → m) (J : q → n) :
    (A.pinvCurApprox I J).submatrix I J = A.submatrix I J ∧
    ((A.submatrix I J).rank = Fintype.card q →
      (A.pinvCurApprox I J).submatrix id J = A.submatrix id J) ∧
    ((A.submatrix I J).rank = Fintype.card p →
      (A.pinvCurApprox I J).submatrix I id = A.submatrix I id) :=
  ⟨submatrix_pinvCurApprox_self A I J,
    submatrix_pinvCurApprox_cols_eq_of_rank A I J,
    submatrix_pinvCurApprox_rows_eq_of_rank A I J⟩

end CUR

/-! ### 4. Leave-Right-Out (LRO) for Generalized Nyström (Section 3.1) -/

section LROGenNystrom

/-- **Strict positivity of inverse Gram diagonal entries**: over `𝕜 ∈ {ℝ, ℂ}`, if a matrix
`H : Matrix s ι 𝕜` has full column rank (`H.rank = Fintype.card ι`), then every diagonal entry
`((Hᴴ * H)⁻¹) ℓ ℓ` has strictly positive real part and is nonzero. -/
theorem lro_pos_diag_inv_gram {𝕜 s ι : Type*} [RCLike 𝕜]
    [Fintype s] [Fintype ι] [DecidableEq ι] {H : Matrix s ι 𝕜}
    (hH : H.rank = Fintype.card ι) (ℓ : ι) :
    0 < RCLike.re (((Hᴴ * H)⁻¹) ℓ ℓ) ∧ ((Hᴴ * H)⁻¹) ℓ ℓ ≠ 0 :=
  pos_re_diag_inv_gram_of_mulVec_injective ((rank_eq_card_iff_mulVec_injective H).mp hH) ℓ

/-- **Equivalence of naive and fast Leave-Right-Out (LRO) formulas**: over `𝕜 ∈ {ℝ, ℂ}`, when
the core matrix `Yᴴ * A * X : Matrix s (Fin r) 𝕜` has full column rank `r` and `A * X = Q_X * R_X`
with `Q_X.IsUnitaryCols`, `naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X)`. -/
theorem lro_naive_eq_fast {𝕜 m n k s : Type*} {r : ℕ} [RCLike 𝕜]
    [Fintype m] [Fintype n] [Fintype k] [Fintype s] [DecidableEq k]
    {A : Matrix m n 𝕜} {X : Matrix n (Fin r) 𝕜} {Y : Matrix m s 𝕜}
    {Q_X : Matrix m k 𝕜} {R_X : Matrix k (Fin r) 𝕜}
    (hH : (Yᴴ * A * X).rank = r)
    (hAX : A * X = Q_X * R_X) (hQ : Q_X.IsUnitaryCols) :
    naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X) :=
  naiveLRO_eq_fastLRO
    ((rank_eq_card_iff_mulVec_injective (Yᴴ * A * X)).mp (by simpa using hH)) hAX hQ

/-- **Existence of thin QR factors for the fast LRO formula**: whenever the core matrix
`Yᴴ * A * X : Matrix s (Fin r) 𝕜` has full column rank `r`, `A * X` admits a thin QR factorization
`A * X = Q_X * R_X` with unitary columns `Q_X`, upper-triangular `R_X` having positive diagonal
entries, and `naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X)`. -/
theorem exists_fastLRO_eq_naiveLRO {𝕜 n s : Type*} {m r : ℕ} [RCLike 𝕜]
    [Fintype n] [Fintype s]
    (A : Matrix (Fin m) n 𝕜) (X : Matrix n (Fin r) 𝕜) (Y : Matrix (Fin m) s 𝕜)
    (hH : (Yᴴ * A * X).rank = r) :
    ∃ (Q_X : Matrix (Fin m) (Fin r) 𝕜) (R_X : Matrix (Fin r) (Fin r) 𝕜),
      Q_X.IsUnitaryCols ∧ R_X.IsUpperTriangular ∧ (∀ j : Fin r, 0 < R_X j j) ∧
      A * X = Q_X * R_X ∧ naiveLRO A X Y = fastLRO R_X (Yᴴ * A * X) := by
  have hAX_ge : r ≤ (A * X).rank := by
    calc r = (Yᴴ * (A * X)).rank := by simpa only [Matrix.mul_assoc] using hH.symm
      _ ≤ (A * X).rank := rank_mul_le_right Yᴴ (A * X)
  have hrm : r ≤ m := hAX_ge.trans (by simpa using (A * X).rank_le_card_height)
  obtain ⟨Q_X, R_X, hQ, hR_tri, _, hAX, hR_pos⟩ := exists_thin_qr_factorization hrm (A * X)
  have hAX_rank : (A * X).rank = r :=
    le_antisymm (by simpa using (A * X).rank_le_card_width) hAX_ge
  exact ⟨Q_X, R_X, hQ, hR_tri, hR_pos hAX_rank, hAX, lro_naive_eq_fast hH hAX hQ⟩

end LROGenNystrom

/-! ### 5. Leave-Right-Out (LRO) for CUR and adversarial failure (Section 3.2) -/

section LROCUR

/-- The **Leave-Right-Out (LRO) error estimator for CUR**, obtained by specializing
`Matrix.naiveLRO` to the identity column-selection matrix
`X = (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J` and row-selection matrix
`Y = (1 : Matrix (Fin m) (Fin m) 𝕜).submatrix id I`. -/
noncomputable def curLRO {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n) : ℝ :=
  naiveLRO A ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J)
    ((1 : Matrix (Fin m) (Fin m) 𝕜).submatrix id I)

/-- Definitional expansion of `Matrix.BlindCUR.curLRO`. -/
theorem curLRO_def {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n) :
    curLRO A I J =
      naiveLRO A ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J)
        ((1 : Matrix (Fin m) (Fin m) 𝕜).submatrix id I) := rfl

/-- The CUR Leave-Right-Out estimator vanishes on the zero matrix. -/
@[simp, grind =]
theorem curLRO_zero {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (I : Fin s → Fin m) (J : Fin r → Fin n) :
    curLRO (0 : Matrix (Fin m) (Fin n) 𝕜) I J = 0 := by
  simp [curLRO_def]

/-- `Matrix.BlindCUR.curLRO` is always nonnegative. -/
theorem curLRO_nonneg {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n) :
    0 ≤ curLRO A I J :=
  naiveLRO_nonneg _ _ _

private lemma mul_submatrix_one_eq {𝕜 : Type*} [RCLike 𝕜] {m n r : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (J : Fin r → Fin n) :
    A * ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J) = A.submatrix id J := by
  ext i j
  simp [Matrix.mul_apply, Matrix.one_apply]

private lemma conjTranspose_submatrix_one_mul_submatrix_one {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n) :
    ((1 : Matrix (Fin m) (Fin m) 𝕜).submatrix id I)ᴴ * A *
        ((1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J) =
      A.submatrix I J := by
  rw [Matrix.mul_assoc, mul_submatrix_one_eq]
  ext a b
  simp [Matrix.mul_apply, Matrix.one_apply]

/-- **Explicit CUR leave-one-column-out representation of `curLRO`**: `curLRO A I J` equals
`√(r⁻¹ * ∑ ℓ, ‖(A - A.pinvCurApprox I J_{-ℓ})(:, J ℓ)‖₂ ^ 2)`. -/
theorem curLRO_eq_sqrt_sum {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ}
    (A : Matrix (Fin m) (Fin n) 𝕜) (I : Fin s → Fin m) (J : Fin r → Fin n) :
    curLRO A I J =
      Real.sqrt ((r : ℝ)⁻¹ * ∑ ℓ : Fin r,
        ‖WithLp.toLp 2 (fun i : Fin m ↦
          (A - A.pinvCurApprox I (fun j : {j : Fin r // j ≠ ℓ} ↦ J j.1)) i (J ℓ))‖ ^ 2) := by
  rw [curLRO_def, naiveLRO_def]
  congr 2
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  let X : Matrix (Fin n) (Fin r) 𝕜 := (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id J
  let Y : Matrix (Fin m) (Fin s) 𝕜 := (1 : Matrix (Fin m) (Fin m) 𝕜).submatrix id I
  have hleave :
      genNystromLeaveCol A X Y ℓ =
        A.pinvCurApprox I (fun j : {j : Fin r // j ≠ ℓ} ↦ J j.1) := by
    rw [genNystromLeaveCol_def]
    have hXsub :
        X.submatrix id (Function.Embedding.subtype (· ≠ ℓ)) =
          (1 : Matrix (Fin n) (Fin n) 𝕜).submatrix id (fun j : {j : Fin r // j ≠ ℓ} ↦ J j.1) := by
      ext i j; rfl
    rw [hXsub, genNystromApprox_submatrix_one_eq_pinvCurApprox]
  have hcol :
      (A - genNystromLeaveCol A X Y ℓ) *ᵥ (fun j ↦ X j ℓ) =
        fun i : Fin m ↦
          (A - A.pinvCurApprox I (fun j : {j : Fin r // j ≠ ℓ} ↦ J j.1)) i (J ℓ) := by
    rw [hleave]
    ext i
    simp [X, Matrix.mulVec, dotProduct, Matrix.one_apply]
  rw [hcol]

/-- **Fast LRO formula for CUR**: over `𝕜 ∈ {ℝ, ℂ}`, if the intersection matrix `A.submatrix I J`
has full column rank `r` and `A.submatrix id J = Q_C * R_C` with `Q_C.IsUnitaryCols`, then
`curLRO A I J = fastLRO R_C (A.submatrix I J)`. -/
theorem curLRO_eq_fastLRO {𝕜 : Type*} [RCLike 𝕜] {m n r s : ℕ} {k : Type*} [Fintype k]
    [DecidableEq k] {A : Matrix (Fin m) (Fin n) 𝕜} {I : Fin s → Fin m} {J : Fin r → Fin n}
    {Q_C : Matrix (Fin m) k 𝕜} {R_C : Matrix k (Fin r) 𝕜}
    (hIJ : (A.submatrix I J).rank = r)
    (hAC : A.submatrix id J = Q_C * R_C) (hQ : Q_C.IsUnitaryCols) :
    curLRO A I J = fastLRO R_C (A.submatrix I J) := by
  have hYAX := conjTranspose_submatrix_one_mul_submatrix_one A I J
  have hAX := (mul_submatrix_one_eq A J).trans hAC
  rw [curLRO_def, lro_naive_eq_fast (hYAX ▸ hIJ) hAX hQ, hYAX]

open scoped Matrix.Norms.Frobenius in
/-- **Arbitrary adversarial underestimation by CUR LRO**: for every `B : ℝ`, there exists a `4 × 4`
block-diagonal real matrix `A` with injective row and column skeleton selectors
`I, J : Fin 2 → Fin 4` such that `A.submatrix I J = 1` and both `naiveLRO A X Y` and
`curLRO A I J` equal `1`, while the true Frobenius approximation error satisfies
`B < ‖A - A.pinvCurApprox I J‖`. -/
theorem exists_curLRO_arbitrary_underestimate (B : ℝ) :
    ∃ (A : Matrix (Fin 4) (Fin 4) ℝ) (I J : Fin 2 → Fin 4),
      let X : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id J
      let Y : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id I
      Function.Injective I ∧ Function.Injective J ∧
        (∀ i j : Fin 4, ((i : ℕ) < 2 ↔ 2 ≤ (j : ℕ)) → A i j = 0) ∧
        A.submatrix I J = 1 ∧
        naiveLRO A X Y = 1 ∧
        curLRO A I J = 1 ∧
        B < ‖A - A.pinvCurApprox I J‖ := by
  let c : ℝ := max B 0 + 1
  let A : Matrix (Fin 4) (Fin 4) ℝ := Matrix.diagonal fun i : Fin 4 ↦
    if (i : ℕ) < 2 then 1 else c
  let I : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  let J : Fin 2 → Fin 4 := Fin.castLE (by decide : 2 ≤ 4)
  let X : Matrix (Fin 4) (Fin 2) ℝ := (1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id J
  let Q_C : Matrix (Fin 4) (Fin 2) ℝ := X
  let R_C : Matrix (Fin 2) (Fin 2) ℝ := 1
  have hI_inj : Function.Injective I := Fin.castLE_injective _
  have hJ_inj : Function.Injective J := Fin.castLE_injective _
  have hblk : ∀ i j : Fin 4, ((i : ℕ) < 2 ↔ 2 ≤ (j : ℕ)) → A i j = 0 := by
    intro i j hij
    have hne : i ≠ j := by intro heq; subst heq; omega
    simp [A, hne]
  have hAIJ : A.submatrix I J = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A, I, J]
  have hIJ_rank : (A.submatrix I J).rank = 2 := by
    rw [hAIJ, Matrix.rank_one, Fintype.card_fin]
  have hAC : A.submatrix id J = Q_C * R_C := by
    rw [Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, Q_C, X, J, Matrix.one_apply]
  have hQ : Q_C.IsUnitaryCols := by
    rw [isUnitaryCols_iff]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Q_C, X, J, Matrix.mul_apply, Matrix.one_apply]
  have hcurLRO : curLRO A I J = 1 := by
    rw [curLRO_eq_fastLRO hIJ_rank hAC hQ, fastLRO_def, hAIJ]
    simp only [conjTranspose_one, Matrix.mul_one, inv_one, one_apply_eq, Matrix.one_apply, R_C,
      one_mulVec, div_one]
    have hsum :
        (∑ ℓ : Fin 2, ‖WithLp.toLp 2 (fun j : Fin 2 ↦ if j = ℓ then (1 : ℝ) else 0)‖ ^ 2) =
          (2 : ℝ) := by
      rw [Fin.sum_univ_two, EuclideanSpace.norm_sq_eq, EuclideanSpace.norm_sq_eq,
        Fin.sum_univ_two, Fin.sum_univ_two]
      norm_num
    rw [hsum]
    norm_num
  have hnaiveLRO : naiveLRO A X ((1 : Matrix (Fin 4) (Fin 4) ℝ).submatrix id I) = 1 :=
    (curLRO_def A I J).symm.trans hcurLRO
  have hcur : A.pinvCurApprox I J =
      Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < 2 then (1 : ℝ) else 0 := by
    rw [pinvCurApprox_def, hAIJ, pinv_one, Matrix.mul_one]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [A, I, J, Matrix.mul_apply, diagonal_apply, Fin.sum_univ_two]
  have hsub : A - A.pinvCurApprox I J =
      Matrix.diagonal fun i : Fin 4 ↦ if (i : ℕ) < 2 then (0 : ℝ) else c := by
    rw [hcur]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [A]
  have hnorm_sq : ‖A - A.pinvCurApprox I J‖ ^ 2 = 2 * c ^ 2 := by
    rw [hsub, frobenius_norm_def, ← Real.sqrt_eq_rpow,
      Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ by positivity)]
    simp_rw [Real.rpow_two]
    rw [Fin.sum_univ_four]
    simp [diagonal_apply]
    ring
  have herr : B < ‖A - A.pinvCurApprox I J‖ := by
    have hm_nonneg : 0 ≤ max B 0 := le_max_right B 0
    have hm_lt : max B 0 < c := by dsimp [c]; linarith
    have hsq : (max B 0) ^ 2 < ‖A - A.pinvCurApprox I J‖ ^ 2 := by
      rw [hnorm_sq]
      nlinarith [sq_nonneg (c - max B 0)]
    exact (le_max_left B 0).trans_lt (lt_of_pow_lt_pow_left₀ 2 (norm_nonneg _) hsq)
  exact ⟨A, I, J, hI_inj, hJ_inj, hblk, hAIJ, hnaiveLRO, hcurLRO, herr⟩

end LROCUR

end Matrix.BlindCUR
