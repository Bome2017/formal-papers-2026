module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Atsu Kokuvi Angélo Passah, Rodrigo C. de
   Lamare, Arsenia Chorti, "Channel Chart Location Privacy Based on Geo-Indistinguishability",
   arXiv:2606.03571 (v1), https://arxiv.org/abs/2606.03571v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Statistics.Whitening.Procedures
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Papers.arxiv_2606_03571.NeighborhoodMetrics
public import TauCeti.Analysis.Matrix.EuclideanLin
public import TauCeti.Analysis.Matrix.SampleSecondMoment
public import TauCeti.Analysis.Matrix.Sqrt

import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.FiniteMean

/-!
# Local Chart Covariance, Sorted Eigenbasis Bounds, and MNPL Perturbation Geometry

Formalization of the local $K$-NN chart covariance and geometry-aware directional perturbation
covariance matrix from Section IV.B.3 of Passah, de Lamare, and Chorti (`arXiv:2606.03571v1`),
proved under standard Lean axioms:

1. **Local $K$-NN Chart Mean and Covariance**: `localNeighborMean` and `localNeighborCov` over
   the $K$-nearest CSI feature neighbors `kNearestNeighbors`, canonical bridges to
   `TauCeti.finiteMean` and `TauCeti.sampleSecondMoment` (`localNeighborMean_eq_finiteMean`,
   `localNeighborCov_eq_sampleSecondMoment`), symmetry (`localNeighborCov_isSymm`), positive
   semidefiniteness (`localNeighborCov_posSemidef`), and sorted orthogonal eigendecomposition
   existence (`localNeighborCov_exists_isSortedEigenDecomp`).
2. **Sorted Eigendecomposition Action and Rayleigh Bounds**: eigenvector action on orthogonal
   columns (`toEuclideanLin_col_of_isSortedEigenDecomp`), Rayleigh quotient expansion
   (`inner_isSortedEigenDecomp_eq_sum`), extremal eigenvalue Rayleigh bounds
   (`inner_isSortedEigenDecomp_bounds`), and 2D principal/orthogonal direction specializations
   (`principalEigenDir`, `orthogonalEigenDir`, `principal_orthogonal_orthonormal`,
   `isSortedEigenDecomp_mulVec_principal`, `isSortedEigenDecomp_mulVec_orthogonal`,
   `inner_isSortedEigenDecomp_orthogonal_le_principal`).
3. **Geometry-Aware Perturbation Covariance Matrix**: $D$-dimensional `mnplPerturbationCovDim`
   and 2D `mnplPerturbationCov`, symmetry, positive semidefiniteness, positive definiteness,
   spectral factorization, determinant formula (`det_mnplPerturbationCov`), planar Laplace
   reduction (`mnplPerturbationCov_one_one`), directional anisotropy
   (`inner_mnplPerturbationCov_lt_of_lt`, `norm_cfcSqrt_mulVec_lt_of_lt`), and exact operator
   norm of `CFC.sqrt` (`opNorm_cfcSqrt_mnplPerturbationCov`).

## Main declarations

- `localNeighborMean`, `localNeighborMean_eq_finiteMean`, `localNeighborCov`,
  `localNeighborCov_eq_sampleSecondMoment`, `localNeighborCov_isSymm`,
  `localNeighborCov_posSemidef`, `localNeighborCov_exists_isSortedEigenDecomp`
- `principalEigenDir`, `orthogonalEigenDir`, `principal_orthogonal_orthonormal`
- `toEuclideanLin_col_of_isSortedEigenDecomp`, `inner_isSortedEigenDecomp_eq_sum`,
  `inner_isSortedEigenDecomp_bounds`, `isSortedEigenDecomp_mulVec_principal`,
  `isSortedEigenDecomp_mulVec_orthogonal`, `inner_isSortedEigenDecomp_orthogonal_le_principal`
- `mnplPerturbationCovDim`, `mnplPerturbationCovDim_posDef`, `mnplPerturbationCov`,
  `mnplPerturbationCov_posSemidef`, `mnplPerturbationCov_posDef`, `det_mnplPerturbationCov`,
  `mnplPerturbationCov_one_one`, `inner_mnplPerturbationCov_lt_of_lt`,
  `norm_cfcSqrt_mulVec_lt_of_lt`, `opNorm_cfcSqrt_mnplPerturbationCov`,
  `opNorm_cfcSqrt_mnplPerturbationCov_le_one`

## Source correspondence

Anchored to `main.tex` (`arXiv:2606.03571v1`):

- Section IV.B.3 (Eq. (18), construction of the local $K$-NN covariance matrix and directional
  perturbation covariance $\mathbf{\Sigma} = \sigma_p^2 \mathbf{u}_p \mathbf{u}_p^\top +
  \sigma_o^2 \mathbf{u}_o \mathbf{u}_o^\top$ with $\sigma_o > \sigma_p$, $\sigma_p, \sigma_o \in
  (0, 1]$, and $\sigma_p = \sigma_o = 1$ reduction to $\mathbf{I}$).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2606_03571

open Matrix
open scoped MatrixOrder RealInnerProductSpace

/-! ### 1. Local $K$-NN Chart Mean, Covariance, and Canonical TauCeti Bridges -/

section LocalCovariance

/-- Empirical mean of chart embeddings over the $K$-nearest feature neighbors. -/
noncomputable def localNeighborMean {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) : EuclideanSpace ℝ (Fin D) :=
  (1 / ((kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card : ℝ)) •
    ∑ j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K, z j

/-- Definitional unfolding of `localNeighborMean`. -/
theorem localNeighborMean_def {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    localNeighborMean f z i K =
      (1 / ((kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card : ℝ)) •
        ∑ j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K, z j := by
  rfl

/-- Coordinate evaluation of `localNeighborMean`. -/
@[simp, grind =]
theorem localNeighborMean_apply {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) (d : Fin D) :
    localNeighborMean f z i K d =
      (1 / ((kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card : ℝ)) *
        ∑ j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K, z j d := by
  simp [localNeighborMean_def, PiLp.smul_apply, smul_eq_mul]

/-- The local $K$-NN chart mean equals the canonical `TauCeti.finiteMean` over the subtype of
$K$-nearest feature neighbors. -/
theorem localNeighborMean_eq_finiteMean {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    localNeighborMean f z i K =
      TauCeti.finiteMean ℝ
        (fun j : {j : Fin U // j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K} ↦
          z j.1) := by
  rw [localNeighborMean_def, TauCeti.finiteMean_eq_inv_smul_sum, Fintype.card_coe, one_div]
  congr 1
  exact (Finset.sum_coe_sort (kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K) z).symm

/-- Centered local empirical covariance matrix in $\mathbb{R}^{D \times D}$ computed from the
chart coordinates of the $K$-nearest feature neighbors of point $i$. -/
noncomputable def localNeighborCov {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) : Matrix (Fin D) (Fin D) ℝ :=
  let nbrs := kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K
  let μ := localNeighborMean f z i K
  (1 / (nbrs.card : ℝ)) •
    ∑ j ∈ nbrs, Matrix.vecMulVec (z j - μ).ofLp (z j - μ).ofLp

/-- Definitional unfolding of `localNeighborCov`. -/
theorem localNeighborCov_def {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    localNeighborCov f z i K =
      (1 / ((kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card : ℝ)) •
        ∑ j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K,
          Matrix.vecMulVec (z j - localNeighborMean f z i K).ofLp
            (z j - localNeighborMean f z i K).ofLp := by
  rfl

/-- Entrywise evaluation of `localNeighborCov`. -/
@[simp, grind =]
theorem localNeighborCov_apply {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) (a b : Fin D) :
    localNeighborCov f z i K a b =
      (1 / ((kNearestNeighbors (fun x y ↦ dist (f x) (f y)) i K).card : ℝ)) *
        ∑ j ∈ kNearestNeighbors (fun x y ↦ dist (f x) (f y)) i K,
          (z j a - localNeighborMean f z i K a) * (z j b - localNeighborMean f z i K b) := by
  simp [localNeighborCov_def, Matrix.smul_apply, Matrix.sum_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- The centered local $K$-NN chart covariance equals `TauCeti.sampleSecondMoment` of the
centered chart coordinates over the $K$-nearest feature neighbors. -/
theorem localNeighborCov_eq_sampleSecondMoment {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    localNeighborCov f z i K =
      TauCeti.sampleSecondMoment
        (fun j : {j : Fin U // j ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K} ↦
          (z j.1 - localNeighborMean f z i K).ofLp) := by
  rw [localNeighborCov_def, TauCeti.sampleSecondMoment_def, TauCeti.finiteMean_eq_inv_smul_sum,
    Fintype.card_coe, one_div]
  congr 1
  simp_rw [star_trivial]
  exact (Finset.sum_coe_sort (kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K)
    (fun j ↦ Matrix.vecMulVec (z j - localNeighborMean f z i K).ofLp
      (z j - localNeighborMean f z i K).ofLp)).symm

/-- The local $K$-NN chart covariance matrix `localNeighborCov` is real symmetric. -/
theorem localNeighborCov_isSymm {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    (localNeighborCov f z i K).IsSymm := by
  ext a b
  simp only [Matrix.transpose_apply, localNeighborCov_apply]
  congr 1
  refine Finset.sum_congr rfl fun j _ ↦ mul_comm _ _

/-- The local $K$-NN chart covariance matrix `localNeighborCov` is positive semidefinite. -/
theorem localNeighborCov_posSemidef {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    (localNeighborCov f z i K).PosSemidef := by
  rw [localNeighborCov_def]
  refine (Matrix.posSemidef_sum _ fun j _ ↦ ?_).smul (by positivity)
  simpa using Matrix.posSemidef_vecMulVec_self_star
    (z j - localNeighborMean f z i K).ofLp

/-- Every local $K$-NN chart covariance matrix on $\mathbb{R}^D$ admits a sorted orthogonal
eigendecomposition $S = Q \mathrm{diag}(\lambda) Q^\top$ with antitone eigenvalues. -/
theorem localNeighborCov_exists_isSortedEigenDecomp {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) :
    ∃ (lam : Fin D → ℝ) (Q : Matrix (Fin D) (Fin D) ℝ),
      Matrix.IsSortedEigenDecomp (localNeighborCov f z i K) lam Q :=
  (Matrix.isHermitian_iff_isSymm.mpr
    (localNeighborCov_isSymm f z i K)).exists_isSortedEigenDecomp

/-- If two indices in the $K$-nearest neighbor set of user $i$ have distinct chart coordinates,
then the local $K$-NN covariance matrix `localNeighborCov f z i K` is nonzero. -/
theorem localNeighborCov_ne_zero_of_ne {U N D : ℕ}
    (f : Fin U → EuclideanSpace ℝ (Fin N)) (z : Fin U → EuclideanSpace ℝ (Fin D))
    (i : Fin U) (K : ℕ) {j₁ j₂ : Fin U}
    (hj₁ : j₁ ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K)
    (hj₂ : j₂ ∈ kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K)
    (hne : z j₁ ≠ z j₂) :
    localNeighborCov f z i K ≠ 0 := by
  intro hzero
  have hd : ∃ d : Fin D, z j₁ d ≠ z j₂ d := by
    by_contra hall
    push Not at hall
    exact hne (by ext d; exact hall d)
  rcases hd with ⟨d, hd_ne⟩
  have hdd : localNeighborCov f z i K d d = 0 := by rw [hzero]; rfl
  rw [localNeighborCov_apply] at hdd
  have hcard_pos : 0 < (kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card :=
    Finset.card_pos.mpr ⟨j₁, hj₁⟩
  have hcard_ne : ((kNearestNeighbors (fun a b ↦ dist (f a) (f b)) i K).card : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr hcard_pos.ne'
  rw [mul_eq_zero, one_div, inv_eq_zero, or_iff_right hcard_ne] at hdd
  have hsum := (Finset.sum_eq_zero_iff_of_nonneg fun j _ ↦ mul_self_nonneg _).mp hdd
  have hz₁ := sub_eq_zero.mp (mul_self_eq_zero.mp (hsum j₁ hj₁))
  have hz₂ := sub_eq_zero.mp (mul_self_eq_zero.mp (hsum j₂ hj₂))
  exact hd_ne (hz₁.trans hz₂.symm)

end LocalCovariance

/-! ### 2. Sorted Eigenbasis Directions and Rayleigh Bounds -/

section EigenbasisAndRayleigh

/-- Principal eigenvector column extracted from a sorted 2D eigenbasis `Q`. -/
noncomputable def principalEigenDir (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Q.col 0)

/-- Definitional unfolding of `principalEigenDir`. -/
theorem principalEigenDir_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    principalEigenDir Q = WithLp.toLp 2 (Q.col 0) := by rfl

/-- Coordinate evaluation of `principalEigenDir`. -/
@[simp, grind =]
theorem principalEigenDir_apply (Q : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    principalEigenDir Q i = Q i 0 := by rfl

/-- Orthogonal secondary eigenvector column extracted from a sorted 2D eigenbasis `Q`. -/
noncomputable def orthogonalEigenDir (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 (Q.col 1)

/-- Definitional unfolding of `orthogonalEigenDir`. -/
theorem orthogonalEigenDir_def (Q : Matrix (Fin 2) (Fin 2) ℝ) :
    orthogonalEigenDir Q = WithLp.toLp 2 (Q.col 1) := by rfl

/-- Coordinate evaluation of `orthogonalEigenDir`. -/
@[simp, grind =]
theorem orthogonalEigenDir_apply (Q : Matrix (Fin 2) (Fin 2) ℝ) (i : Fin 2) :
    orthogonalEigenDir Q i = Q i 1 := by rfl

private lemma inner_col_orthogonalGroup {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) (a b : Fin D) :
    ⟪WithLp.toLp 2 (Q.col a), WithLp.toLp 2 (Q.col b)⟫ = if a = b then (1 : ℝ) else 0 := by
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin D) (R := ℝ)).mp hQ
  have h_entry := congrArg (fun M : Matrix (Fin D) (Fin D) ℝ ↦ M a b) hQtQ
  rw [PiLp.inner_apply]
  simpa [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply, Matrix.col_apply,
    mul_comm] using h_entry

/-- For any $2 \times 2$ orthogonal matrix $Q \in O(2)$, `(principalEigenDir Q,
orthogonalEigenDir Q)` forms an orthonormal pair in $\mathbb{R}^2$. -/
theorem principal_orthogonal_orthonormal {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin 2) ℝ) :
    ‖principalEigenDir Q‖ = 1 ∧ ‖orthogonalEigenDir Q‖ = 1 ∧
      ⟪principalEigenDir Q, orthogonalEigenDir Q⟫ = 0 := by
  have h00 : ⟪principalEigenDir Q, principalEigenDir Q⟫ = 1 := by
    simpa [principalEigenDir_def] using inner_col_orthogonalGroup hQ 0 0
  have h11 : ⟪orthogonalEigenDir Q, orthogonalEigenDir Q⟫ = 1 := by
    simpa [orthogonalEigenDir_def] using inner_col_orthogonalGroup hQ 1 1
  have h01 : ⟪principalEigenDir Q, orthogonalEigenDir Q⟫ = 0 := by
    simpa [principalEigenDir_def, orthogonalEigenDir_def] using
      inner_col_orthogonalGroup hQ 0 1
  rw [real_inner_self_eq_norm_sq] at h00 h11
  refine ⟨?_, ?_, h01⟩
  · nlinarith [norm_nonneg (principalEigenDir Q)]
  · nlinarith [norm_nonneg (orthogonalEigenDir Q)]

private lemma transpose_toEuclideanLin_apply {D : ℕ} (Q : Matrix (Fin D) (Fin D) ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (d : Fin D) :
    Qᵀ.toEuclideanLin v d = ⟪WithLp.toLp 2 (Q.col d), v⟫ := by
  rw [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec, dotProduct, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp [Matrix.transpose_apply, Matrix.col_apply, mul_comm]

private lemma sum_sq_inner_col_orthogonalGroup {D : ℕ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hQ : Q ∈ Matrix.orthogonalGroup (Fin D) ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    ∑ d : Fin D, ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 = ‖v‖ ^ 2 := by
  have hQQt : Q * Qᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (n := Fin D) (R := ℝ)).mp hQ
  let w : EuclideanSpace ℝ (Fin D) := Qᵀ.toEuclideanLin v
  have hsum_w : ∑ d : Fin D, ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 = ‖w‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [← transpose_toEuclideanLin_apply Q v d]
    simp [w, sq]
  have hnorm_w : ‖w‖ ^ 2 = ‖v‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
    have h1 : ⟪w, w⟫ = ⟪Qᵀ.toEuclideanLin v,
        (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin (Qᵀ.toEuclideanLin v)⟫ := by simp [w]
    rw [h1, Matrix.inner_toEuclideanLin_toEuclideanLin,
      show (Qᵀ)ᴴ * (1 : Matrix (Fin D) (Fin D) ℝ) * Qᵀ = 1 by
        rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose,
          Matrix.mul_one, hQQt]]
    simp
  exact hsum_w.trans hnorm_w

/-- Each column of `Q` in a sorted orthogonal eigendecomposition `Matrix.IsSortedEigenDecomp
S lam Q` is an eigenvector of `S.toEuclideanLin` with eigenvalue `lam d`. -/
theorem toEuclideanLin_col_of_isSortedEigenDecomp {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) (d : Fin D) :
    S.toEuclideanLin (WithLp.toLp 2 (Q.col d)) = (lam d) • WithLp.toLp 2 (Q.col d) := by
  rcases (Matrix.isSortedEigenDecomp_iff.mp hEig) with ⟨hQ, _, hDecomp⟩
  have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (n := Fin D) (R := ℝ)).mp hQ
  have hcol : Q.col d = Q *ᵥ Pi.single d 1 := by
    ext i; simp [Matrix.col_apply, Matrix.mulVec_single]
  have hdiag : Matrix.diagonal lam *ᵥ Pi.single d 1 = lam d • Pi.single d 1 := by
    ext i; by_cases hi : i = d <;> simp [hi]
  have hmul : S *ᵥ Q.col d = lam d • Q.col d := by
    calc S *ᵥ Q.col d
        = ((Q * Matrix.diagonal lam * Qᵀ) * Q) *ᵥ Pi.single d 1 := by
          rw [hDecomp, hcol, Matrix.mulVec_mulVec]
      _ = (Q * Matrix.diagonal lam * (Qᵀ * Q)) *ᵥ Pi.single d 1 := by simp only [Matrix.mul_assoc]
      _ = Q *ᵥ (Matrix.diagonal lam *ᵥ Pi.single d 1) := by
          rw [hQtQ, Matrix.mul_one, ← Matrix.mulVec_mulVec]
      _ = lam d • Q.col d := by rw [hdiag, Matrix.mulVec_smul, ← hcol]
  rw [Matrix.toLpLin_apply, hmul]; rfl

/-- Spectral Rayleigh-quotient expansion for a sorted eigendecomposition:
$\langle v, S v \rangle = \sum_{d} \lambda_d \langle q_d, v \rangle^2$. -/
theorem inner_isSortedEigenDecomp_eq_sum {D : ℕ}
    {S : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) (v : EuclideanSpace ℝ (Fin D)) :
    ⟪v, S.toEuclideanLin v⟫ = ∑ d : Fin D, lam d * ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 := by
  rcases (Matrix.isSortedEigenDecomp_iff.mp hEig) with ⟨_, _, hDecomp⟩
  have hmat : (Qᵀ)ᴴ * Matrix.diagonal lam * Qᵀ = S := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose, ← hDecomp]
  have hq : ∀ d : Fin D, (Qᵀ *ᵥ v.ofLp) d = ⟪WithLp.toLp 2 (Q.col d), v⟫ := fun d ↦ by
    simpa [Matrix.toLpLin_apply] using transpose_toEuclideanLin_apply Q v d
  rw [← hmat, ← Matrix.inner_toEuclideanLin_toEuclideanLin, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp only [Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec_diagonal,
    RCLike.inner_apply, conj_trivial]
  rw [hq d]; ring

/-- Extremal Rayleigh-quotient bounds for a sorted eigendecomposition in positive dimension:
$\lambda_{D-1} \|v\|^2 \le \langle v, S v \rangle \le \lambda_0 \|v\|^2$. -/
theorem inner_isSortedEigenDecomp_bounds {D : ℕ} [NeZero D]
    {S : Matrix (Fin D) (Fin D) ℝ} {lam : Fin D → ℝ} {Q : Matrix (Fin D) (Fin D) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) (v : EuclideanSpace ℝ (Fin D)) :
    lam ⟨D - 1, Nat.sub_lt (NeZero.pos D) one_pos⟩ * ‖v‖ ^ 2 ≤ ⟪v, S.toEuclideanLin v⟫ ∧
      ⟪v, S.toEuclideanLin v⟫ ≤ lam 0 * ‖v‖ ^ 2 := by
  have hQ := (Matrix.isSortedEigenDecomp_iff.mp hEig).1
  have hAnti := (Matrix.isSortedEigenDecomp_iff.mp hEig).2.1
  have hnorm := sum_sq_inner_col_orthogonalGroup hQ v
  rw [inner_isSortedEigenDecomp_eq_sum hEig v]
  constructor
  · have hle : ∑ d : Fin D,
        lam ⟨D - 1, Nat.sub_lt (NeZero.pos D) one_pos⟩ * ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 ≤
        ∑ d : Fin D, lam d * ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 :=
      Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right
        (hAnti (Fin.mk_le_mk.mpr (Nat.le_pred_of_lt d.isLt))) (sq_nonneg _)
    rwa [← Finset.mul_sum, hnorm] at hle
  · have hle : ∑ d : Fin D, lam d * ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 ≤
        ∑ d : Fin D, lam 0 * ⟪WithLp.toLp 2 (Q.col d), v⟫ ^ 2 :=
      Finset.sum_le_sum fun d _ ↦ mul_le_mul_of_nonneg_right (hAnti (Fin.zero_le d)) (sq_nonneg _)
    rwa [← Finset.mul_sum, hnorm] at hle

/-- In 2D, `principalEigenDir Q` is an eigenvector of `S` with the largest eigenvalue `lam 0`. -/
theorem isSortedEigenDecomp_mulVec_principal
    {S : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) :
    S.toEuclideanLin (principalEigenDir Q) = (lam 0) • principalEigenDir Q := by
  rw [principalEigenDir_def]; exact toEuclideanLin_col_of_isSortedEigenDecomp hEig 0

/-- In 2D, `orthogonalEigenDir Q` is an eigenvector of `S` with the second eigenvalue `lam 1`. -/
theorem isSortedEigenDecomp_mulVec_orthogonal
    {S : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) :
    S.toEuclideanLin (orthogonalEigenDir Q) = (lam 1) • orthogonalEigenDir Q := by
  rw [orthogonalEigenDir_def]; exact toEuclideanLin_col_of_isSortedEigenDecomp hEig 1

/-- In 2D, the local directional variance along `orthogonalEigenDir Q` is bounded above by the
directional variance along `principalEigenDir Q`. -/
theorem inner_isSortedEigenDecomp_orthogonal_le_principal
    {S : Matrix (Fin 2) (Fin 2) ℝ} {lam : Fin 2 → ℝ} {Q : Matrix (Fin 2) (Fin 2) ℝ}
    (hEig : Matrix.IsSortedEigenDecomp S lam Q) :
    ⟪orthogonalEigenDir Q, S.toEuclideanLin (orthogonalEigenDir Q)⟫ ≤
      ⟪principalEigenDir Q, S.toEuclideanLin (principalEigenDir Q)⟫ := by
  have hon := principal_orthogonal_orthonormal (Matrix.isSortedEigenDecomp_iff.mp hEig).1
  have hAnti := (Matrix.isSortedEigenDecomp_iff.mp hEig).2.1
  have ho : ⟪orthogonalEigenDir Q, S.toEuclideanLin (orthogonalEigenDir Q)⟫ = lam 1 := by
    rw [isSortedEigenDecomp_mulVec_orthogonal hEig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hon.2.1, one_pow, mul_one]
  have hp : ⟪principalEigenDir Q, S.toEuclideanLin (principalEigenDir Q)⟫ = lam 0 := by
    rw [isSortedEigenDecomp_mulVec_principal hEig, real_inner_smul_right,
      real_inner_self_eq_norm_sq, hon.1, one_pow, mul_one]
  rw [ho, hp]; exact hAnti (by decide : (0 : Fin 2) ≤ 1)

end EigenbasisAndRayleigh

/-! ### 3. Geometry-Aware Perturbation Matrix, Anisotropy, and `CFC.sqrt` Norm -/

section PerturbationCovariance

/-- General $D$-dimensional MNPL geometry-aware perturbation covariance matrix
$S = \sum_{d=1}^D \sigma_d^2 \mathbf{u}_d \mathbf{u}_d^\top$ constructed from direction
vectors $(\mathbf{u}_d)_{d=1}^D$ and directional scales $(\sigma_d)_{d=1}^D$. -/
noncomputable def mnplPerturbationCovDim {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  ∑ d : Fin D, (σ d ^ 2) • Matrix.vecMulVec (u d).ofLp (u d).ofLp

/-- Definitional unfolding of `mnplPerturbationCovDim`. -/
theorem mnplPerturbationCovDim_def {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) :
    mnplPerturbationCovDim σ u =
      ∑ d : Fin D, (σ d ^ 2) • Matrix.vecMulVec (u d).ofLp (u d).ofLp := by
  rfl

/-- Entrywise evaluation of `mnplPerturbationCovDim`. -/
@[simp, grind =]
theorem mnplPerturbationCovDim_apply {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    mnplPerturbationCovDim σ u i j = ∑ d : Fin D, σ d ^ 2 * (u d i * u d j) := by
  simp [mnplPerturbationCovDim_def, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Two-dimensional MNPL perturbation covariance matrix
$S = \sigma_p^2 \mathbf{u}_p \mathbf{u}_p^\top + \sigma_o^2 \mathbf{u}_o \mathbf{u}_o^\top$
constructed from principal direction $\mathbf{u}_p$, orthogonal direction $\mathbf{u}_o$, and
directional scales $\sigma_p, \sigma_o$. -/
noncomputable def mnplPerturbationCov (σp σo : ℝ)
    (up uo : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (σp ^ 2) • Matrix.vecMulVec up.ofLp up.ofLp + (σo ^ 2) • Matrix.vecMulVec uo.ofLp uo.ofLp

/-- Definitional unfolding of `mnplPerturbationCov`. -/
theorem mnplPerturbationCov_def (σp σo : ℝ) (up uo : EuclideanSpace ℝ (Fin 2)) :
    mnplPerturbationCov σp σo up uo =
      (σp ^ 2) • Matrix.vecMulVec up.ofLp up.ofLp +
        (σo ^ 2) • Matrix.vecMulVec uo.ofLp uo.ofLp := by
  rfl

/-- Entrywise evaluation of `mnplPerturbationCov`. -/
@[simp, grind =]
theorem mnplPerturbationCov_apply (σp σo : ℝ) (up uo : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    mnplPerturbationCov σp σo up uo i j =
      σp ^ 2 * (up i * up j) + σo ^ 2 * (uo i * uo j) := by
  simp [mnplPerturbationCov_def, Matrix.add_apply, Matrix.smul_apply, Matrix.vecMulVec_apply,
    smul_eq_mul]

/-- Equality between the two-dimensional `mnplPerturbationCov` and `mnplPerturbationCovDim`. -/
theorem mnplPerturbationCov_eq_dim (σp σo : ℝ) (up uo : EuclideanSpace ℝ (Fin 2)) :
    mnplPerturbationCov σp σo up uo =
      mnplPerturbationCovDim ![σp, σo] ![up, uo] := by
  simp [mnplPerturbationCovDim_def, mnplPerturbationCov_def, Fin.sum_univ_two]

/-- Symmetry of the $D$-dimensional MNPL perturbation covariance matrix. -/
theorem mnplPerturbationCovDim_isSymm {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) :
    (mnplPerturbationCovDim σ u).IsSymm := by
  ext i j
  simp only [mnplPerturbationCovDim_apply, Matrix.transpose_apply]
  refine Finset.sum_congr rfl fun d _ ↦ by ring

/-- Symmetry of the 2D MNPL perturbation covariance matrix `mnplPerturbationCov`. -/
theorem mnplPerturbationCov_isSymm (σp σo : ℝ) (up uo : EuclideanSpace ℝ (Fin 2)) :
    (mnplPerturbationCov σp σo up uo).IsSymm := by
  rw [mnplPerturbationCov_eq_dim]
  exact mnplPerturbationCovDim_isSymm _ _

/-- Positive semidefiniteness of `mnplPerturbationCov` for any weights and directions. -/
theorem mnplPerturbationCov_posSemidef (σp σo : ℝ) (up uo : EuclideanSpace ℝ (Fin 2)) :
    (mnplPerturbationCov σp σo up uo).PosSemidef := by
  rw [mnplPerturbationCov_def]
  have hp : (Matrix.vecMulVec up.ofLp up.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star up.ofLp
  have ho : (Matrix.vecMulVec uo.ofLp uo.ofLp).PosSemidef := by
    simpa using Matrix.posSemidef_vecMulVec_self_star uo.ofLp
  exact (hp.smul (sq_nonneg σp)).add (ho.smul (sq_nonneg σo))

/-- Action of `mnplPerturbationCovDim σ u` on Euclidean vectors:
$S x = \sum_d \sigma_d^2 \langle u_d, x \rangle u_d$. -/
theorem mnplPerturbationCovDim_toEuclideanLin {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    (mnplPerturbationCovDim σ u).toEuclideanLin x =
      ∑ d : Fin D, (σ d ^ 2 * ⟪u d, x⟫) • u d := by
  ext i
  simp only [mnplPerturbationCovDim_def, Matrix.toLpLin_apply, PiLp.toLp_apply, Matrix.mulVec,
    dotProduct, Matrix.sum_apply, Matrix.smul_apply, Matrix.vecMulVec_apply, smul_eq_mul,
    PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  have h_lhs : ∑ j : Fin D, (∑ d : Fin D, σ d ^ 2 * ((u d).ofLp i * (u d).ofLp j)) *
      x.ofLp j = ∑ d : Fin D, (σ d ^ 2 * ∑ j : Fin D, x.ofLp j * (u d).ofLp j) *
      (u d).ofLp i := by
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun d _ ↦ ?_
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  simpa [Finset.sum_apply] using h_lhs

/-- Quadratic form of `mnplPerturbationCovDim σ u`:
$\langle x, S x \rangle = \sum_d \sigma_d^2 \langle u_d, x \rangle^2$. -/
theorem inner_mnplPerturbationCovDim {D : ℕ} (σ : Fin D → ℝ)
    (u : Fin D → EuclideanSpace ℝ (Fin D)) (x : EuclideanSpace ℝ (Fin D)) :
    ⟪x, (mnplPerturbationCovDim σ u).toEuclideanLin x⟫ =
      ∑ d : Fin D, σ d ^ 2 * ⟪u d, x⟫ ^ 2 := by
  rw [mnplPerturbationCovDim_toEuclideanLin, inner_sum]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rw [real_inner_smul_right, real_inner_comm]
  ring

/-- Quadratic form of the 2D MNPL perturbation covariance matrix `mnplPerturbationCov`:
$\langle x, S x \rangle = \sigma_p^2 \langle u_p, x \rangle^2 +
\sigma_o^2 \langle u_o, x \rangle^2$. -/
theorem inner_mnplPerturbationCov (σp σo : ℝ) (up uo x : EuclideanSpace ℝ (Fin 2)) :
    ⟪x, (mnplPerturbationCov σp σo up uo).toEuclideanLin x⟫ =
      σp ^ 2 * ⟪up, x⟫ ^ 2 + σo ^ 2 * ⟪uo, x⟫ ^ 2 := by
  rw [mnplPerturbationCov_eq_dim, inner_mnplPerturbationCovDim, Fin.sum_univ_two]
  rfl

/-- Positive definiteness of `mnplPerturbationCovDim σ u` when every directional weight satisfies
$\sigma_d \ne 0$ and the direction vectors $(u_d)_{d=1}^D$ are orthonormal. -/
theorem mnplPerturbationCovDim_posDef {D : ℕ} {σ : Fin D → ℝ} (hσ : ∀ d, σ d ≠ 0)
    {u : Fin D → EuclideanSpace ℝ (Fin D)} (hu : Orthonormal ℝ u) :
    (mnplPerturbationCovDim σ u).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos
    (Matrix.isHermitian_iff_isSymm.mpr (mnplPerturbationCovDim_isSymm σ u)) fun x hx ↦ ?_
  rcases Nat.eq_zero_or_pos D with rfl | hD_pos
  · exact absurd (Subsingleton.elim x 0) hx
  have hD_ne : Nonempty (Fin D) := ⟨⟨0, hD_pos⟩⟩
  let v : EuclideanSpace ℝ (Fin D) := WithLp.toLp 2 x
  have hv_ne : v ≠ 0 := fun hv0 ↦ hx (by ext i; exact congrArg (fun w ↦ w i) hv0)
  have hinner_eq : star x ⬝ᵥ (mnplPerturbationCovDim σ u) *ᵥ x =
      ⟪v, (mnplPerturbationCovDim σ u).toEuclideanLin v⟫ := by
    rw [PiLp.inner_apply]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [v, mul_comm]
  rw [star_trivial] at hinner_eq ⊢
  rw [hinner_eq, inner_mnplPerturbationCovDim]
  have hcard : Fintype.card (Fin D) = Module.finrank ℝ (EuclideanSpace ℝ (Fin D)) := by
    rw [finrank_euclideanSpace_fin, Fintype.card_fin]
  let bas := basisOfOrthonormalOfCardEqFinrank hu hcard
  have hcoe : (bas : Fin D → EuclideanSpace ℝ (Fin D)) = u :=
    coe_basisOfOrthonormalOfCardEqFinrank hu hcard
  let b := bas.toOrthonormalBasis (by simpa [hcoe] using hu)
  have hnorm_sq : ∑ d : Fin D, ⟪u d, v⟫ ^ 2 = ‖v‖ ^ 2 := by
    have hb : ∀ d, b d = u d := fun d ↦ by
      rw [Module.Basis.coe_toOrthonormalBasis]; exact congrFun hcoe d
    simpa [hb, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right v
  have h_ex : ∃ d₀ : Fin D, ⟪u d₀, v⟫ ≠ 0 := by
    by_contra hnone
    push Not at hnone
    have hzero : ∑ d : Fin D, ⟪u d, v⟫ ^ 2 = 0 :=
      Finset.sum_eq_zero fun d _ ↦ by simp [hnone d]
    have hnorm_pos : 0 < ‖v‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv_ne)
    linarith
  rcases h_ex with ⟨d₀, hd₀⟩
  exact lt_of_lt_of_le (mul_pos (sq_pos_of_ne_zero (hσ d₀)) (sq_pos_of_ne_zero hd₀))
    (Finset.single_le_sum (fun d _ ↦ mul_nonneg (sq_nonneg (σ d)) (sq_nonneg ⟪u d, v⟫))
      (Finset.mem_univ d₀))

/-- Positive definiteness of the 2D MNPL perturbation matrix for nonzero directional scales and
orthonormal directions $(u_p, u_o)$ in $\mathbb{R}^2$. -/
theorem mnplPerturbationCov_posDef {σp σo : ℝ} (hσp : σp ≠ 0) (hσo : σo ≠ 0)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1)
    (hpo : ⟪up, uo⟫ = 0) :
    (mnplPerturbationCov σp σo up uo).PosDef := by
  rw [mnplPerturbationCov_eq_dim]
  refine mnplPerturbationCovDim_posDef (fun d ↦ by fin_cases d <;> assumption) ?_
  rw [orthonormal_iff_ite]
  intro i j
  fin_cases i <;> fin_cases j <;> simp [hp, ho, hpo, real_inner_comm]

/-- Spectral factorization of `mnplPerturbationCov`: $S = Q \mathrm{diag}(\sigma_p^2, \sigma_o^2)
Q^\top$ where $Q = [u_p \mid u_o]$ has columns $u_p, u_o$. -/
theorem mnplPerturbationCov_eq_mul_diagonal_mul_transpose (σp σo : ℝ)
    (up uo : EuclideanSpace ℝ (Fin 2)) :
    let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then up i else uo i
    mnplPerturbationCov σp σo up uo = Q * Matrix.diagonal ![σp ^ 2, σo ^ 2] * Qᵀ := by
  ext i j
  simp [Matrix.mul_apply, Fin.sum_univ_two]
  ring

/-- Eigenvalue equation along the principal direction $u_p$:
$S u_p = \sigma_p^2 u_p$ for orthonormal $(u_p, u_o)$. -/
theorem mnplPerturbationCov_mulVec_principal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    (mnplPerturbationCov σp σo up uo).toEuclideanLin up = (σp ^ 2) • up := by
  have hop : ⟪uo, up⟫ = 0 := by rwa [real_inner_comm]
  have hpp : ⟪up, up⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, hp, one_pow]
  rw [show (mnplPerturbationCov σp σo up uo).toEuclideanLin up =
      (mnplPerturbationCovDim ![σp, σo] ![up, uo]).toEuclideanLin up by
    rw [mnplPerturbationCov_eq_dim]]
  rw [mnplPerturbationCovDim_toEuclideanLin, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hpp, hop, mul_one, mul_zero, zero_smul, add_zero]

/-- Eigenvalue equation along the orthogonal direction $u_o$:
$S u_o = \sigma_o^2 u_o$ for orthonormal $(u_p, u_o)$. -/
theorem mnplPerturbationCov_mulVec_orthogonal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    (mnplPerturbationCov σp σo up uo).toEuclideanLin uo = (σo ^ 2) • uo := by
  have hoo : ⟪uo, uo⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, ho, one_pow]
  rw [show (mnplPerturbationCov σp σo up uo).toEuclideanLin uo =
      (mnplPerturbationCovDim ![σp, σo] ![up, uo]).toEuclideanLin uo by
    rw [mnplPerturbationCov_eq_dim]]
  rw [mnplPerturbationCovDim_toEuclideanLin, Fin.sum_univ_two]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  rw [hpo, hoo, mul_zero, zero_smul, zero_add, mul_one]

/-- Directional variance of `mnplPerturbationCov` along the principal direction $u_p$ equals
$\sigma_p^2$. -/
theorem inner_mnplPerturbationCov_principal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    ⟪up, (mnplPerturbationCov σp σo up uo).toEuclideanLin up⟫ = σp ^ 2 := by
  rw [mnplPerturbationCov_mulVec_principal σp σo hp hpo, real_inner_smul_right,
    real_inner_self_eq_norm_sq, hp, one_pow, mul_one]

/-- Directional variance of `mnplPerturbationCov` along the orthogonal direction $u_o$ equals
$\sigma_o^2$. -/
theorem inner_mnplPerturbationCov_orthogonal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    ⟪uo, (mnplPerturbationCov σp σo up uo).toEuclideanLin uo⟫ = σo ^ 2 := by
  rw [mnplPerturbationCov_mulVec_orthogonal σp σo ho hpo, real_inner_smul_right,
    real_inner_self_eq_norm_sq, ho, one_pow, mul_one]

/-- Directional anisotropy in quadratic form: when $0 \le \sigma_p < \sigma_o$, the MNPL
perturbation covariance strictly favors the orthogonal direction $u_o$ over the principal
direction $u_p$. -/
theorem inner_mnplPerturbationCov_lt_of_lt {σp σo : ℝ} (hσp : 0 ≤ σp) (hσ : σp < σo)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1)
    (hpo : ⟪up, uo⟫ = 0) :
    ⟪up, (mnplPerturbationCov σp σo up uo).toEuclideanLin up⟫ <
      ⟪uo, (mnplPerturbationCov σp σo up uo).toEuclideanLin uo⟫ := by
  rw [inner_mnplPerturbationCov_principal σp σo hp hpo,
    inner_mnplPerturbationCov_orthogonal σp σo ho hpo]
  nlinarith

private lemma basisCols_mem_orthogonalGroup {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    (Matrix.of fun i j : Fin 2 ↦ if j = 0 then up i else uo i) ∈
      Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [Matrix.mem_orthogonalGroup_iff' (n := Fin 2) (R := ℝ)]
  have h00 : up.ofLp 0 * up.ofLp 0 + up.ofLp 1 * up.ofLp 1 = 1 := by
    have h := real_inner_self_eq_norm_sq up
    rw [hp, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [RCLike.inner_apply, conj_trivial, sq] using h
  have h11 : uo.ofLp 0 * uo.ofLp 0 + uo.ofLp 1 * uo.ofLp 1 = 1 := by
    have h := real_inner_self_eq_norm_sq uo
    rw [ho, one_pow, PiLp.inner_apply, Fin.sum_univ_two] at h
    simpa [RCLike.inner_apply, conj_trivial, sq] using h
  have h01 : up.ofLp 0 * uo.ofLp 0 + up.ofLp 1 * uo.ofLp 1 = 0 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two] at hpo
    simpa [RCLike.inner_apply, conj_trivial, mul_comm] using hpo
  ext a b
  fin_cases a <;> fin_cases b
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h00
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h01
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two, mul_comm] using h01
  · simpa [Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two] using h11

/-- Exact determinant formula for the 2D MNPL perturbation matrix:
$\det(\sigma_p^2 u_p u_p^\top + \sigma_o^2 u_o u_o^\top) = \sigma_p^2 \sigma_o^2$ for orthonormal
$(u_p, u_o)$. -/
theorem det_mnplPerturbationCov (σp σo : ℝ) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    (mnplPerturbationCov σp σo up uo).det = σp ^ 2 * σo ^ 2 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then up i else uo i
  have hQ_ortho : Qᵀ * Q = 1 :=
    (Matrix.mem_orthogonalGroup_iff' (n := Fin 2) (R := ℝ)).mp
      (basisCols_mem_orthogonalGroup hp ho hpo)
  have hdetQ_sq : Q.det * Q.det = 1 := by
    simpa [Matrix.det_mul, Matrix.det_transpose] using congrArg Matrix.det hQ_ortho
  rw [mnplPerturbationCov_eq_mul_diagonal_mul_transpose σp σo up uo,
    Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, Matrix.det_diagonal, Fin.prod_univ_two]
  calc Q.det * (σp ^ 2 * σo ^ 2) * Q.det = (Q.det * Q.det) * (σp ^ 2 * σo ^ 2) := by ring
    _ = σp ^ 2 * σo ^ 2 := by rw [hdetQ_sq, one_mul]

/-- Isotropy / planar Laplace reduction ($\sigma_p = \sigma_o = 1$): when $u_p, u_o$ are
orthonormal in $\mathbb{R}^2$, `mnplPerturbationCov 1 1 up uo = 1`. -/
theorem mnplPerturbationCov_one_one {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    mnplPerturbationCov 1 1 up uo = 1 := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then up i else uo i
  have hQQt : Q * Qᵀ = 1 :=
    (Matrix.mem_orthogonalGroup_iff (n := Fin 2) (R := ℝ)).mp
      (basisCols_mem_orthogonalGroup hp ho hpo)
  rw [mnplPerturbationCov_eq_mul_diagonal_mul_transpose 1 1 up uo]
  have hdiag : Matrix.diagonal ![(1 : ℝ) ^ 2, (1 : ℝ) ^ 2] = 1 := by
    ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [hdiag, Matrix.mul_one, hQQt]

private lemma norm_sq_cfcSqrt_toEuclideanLin {D : ℕ} {S : Matrix (Fin D) (Fin D) ℝ}
    (hS : S.PosSemidef) (x : EuclideanSpace ℝ (Fin D)) :
    ‖(CFC.sqrt S).toEuclideanLin x‖ ^ 2 = ⟪x, S.toEuclideanLin x⟫ := by
  have hR_psd : (CFC.sqrt S).PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg S)
  have hR_herm : (CFC.sqrt S)ᴴ = CFC.sqrt S := hR_psd.isHermitian.eq
  have hR_symm : (CFC.sqrt S)ᵀ = CFC.sqrt S := by
    rw [← Matrix.conjTranspose_eq_transpose_of_trivial, hR_herm]
  have hR_mul : (CFC.sqrt S)ᴴ * (1 : Matrix (Fin D) (Fin D) ℝ) * CFC.sqrt S = S := by
    rw [Matrix.mul_one, hR_herm]
    conv_rhs => rw [← hS.sqrt_mul_transpose_sqrt]
    rw [hR_symm]
  have h1 : ⟪(CFC.sqrt S).toEuclideanLin x, (CFC.sqrt S).toEuclideanLin x⟫ =
      ⟪(CFC.sqrt S).toEuclideanLin x,
        (1 : Matrix (Fin D) (Fin D) ℝ).toEuclideanLin ((CFC.sqrt S).toEuclideanLin x)⟫ := by
    simp
  rw [← real_inner_self_eq_norm_sq, h1, Matrix.inner_toEuclideanLin_toEuclideanLin, hR_mul]

/-- Euclidean norm of `(CFC.sqrt S).toEuclideanLin up` equals `|σp|` along the principal
direction. -/
theorem norm_cfcSqrt_mnplPerturbationCov_principal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin up‖ = |σp| := by
  have hsq : ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin up‖ ^ 2 = σp ^ 2 := by
    rw [norm_sq_cfcSqrt_toEuclideanLin (mnplPerturbationCov_posSemidef σp σo up uo) up,
      inner_mnplPerturbationCov_principal σp σo hp hpo]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h

/-- Euclidean norm of `(CFC.sqrt S).toEuclideanLin uo` equals `|σo|` along the orthogonal
direction. -/
theorem norm_cfcSqrt_mnplPerturbationCov_orthogonal (σp σo : ℝ)
    {up uo : EuclideanSpace ℝ (Fin 2)} (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin uo‖ = |σo| := by
  have hsq : ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin uo‖ ^ 2 = σo ^ 2 := by
    rw [norm_sq_cfcSqrt_toEuclideanLin (mnplPerturbationCov_posSemidef σp σo up uo) uo,
      inner_mnplPerturbationCov_orthogonal σp σo ho hpo]
  have h := congrArg Real.sqrt hsq
  rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq_eq_abs] at h

/-- Directional perturbation-magnitude anisotropy under `CFC.sqrt`: for `0 ≤ σp < σo`, the
perturbation scale along $u_o$ strictly exceeds the scale along $u_p$. -/
theorem norm_cfcSqrt_mulVec_lt_of_lt {σp σo : ℝ} (hσp : 0 ≤ σp) (hσ : σp < σo)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1)
    (hpo : ⟪up, uo⟫ = 0) :
    ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin up‖ <
      ‖(CFC.sqrt (mnplPerturbationCov σp σo up uo)).toEuclideanLin uo‖ := by
  rw [norm_cfcSqrt_mnplPerturbationCov_principal σp σo hp hpo,
    norm_cfcSqrt_mnplPerturbationCov_orthogonal σp σo ho hpo,
    abs_of_nonneg hσp, abs_of_nonneg (le_trans hσp hσ.le)]
  exact hσ

/-- Exact Euclidean operator norm of the square root of the 2D MNPL perturbation covariance:
$\|S^{1/2}\|_{\mathrm{op}} = \max(\sigma_p, \sigma_o)$ for $\sigma_p, \sigma_o \ge 0$ and
orthonormal $(u_p, u_o)$. -/
theorem opNorm_cfcSqrt_mnplPerturbationCov {σp σo : ℝ} (hσp : 0 ≤ σp) (hσo : 0 ≤ σo)
    {up uo : EuclideanSpace ℝ (Fin 2)} (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1)
    (hpo : ⟪up, uo⟫ = 0) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (mnplPerturbationCov σp σo up uo))‖ =
      max σp σo := by
  let S := mnplPerturbationCov σp σo up uo
  let A := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ if j = 0 then up i else uo i
  have hQ_ortho := basisCols_mem_orthogonalGroup hp ho hpo
  have hcol0 : WithLp.toLp 2 (Q.col 0) = up := by ext i; simp [Q, Matrix.col_apply]
  have hcol1 : WithLp.toLp 2 (Q.col 1) = uo := by ext i; simp [Q, Matrix.col_apply]
  have hm_nonneg : 0 ≤ max σp σo := le_max_of_le_left hσp
  refine le_antisymm ?_ ?_
  · refine ContinuousLinearMap.opNorm_le_bound A hm_nonneg fun x ↦ ?_
    have hparseval : ⟪up, x⟫ ^ 2 + ⟪uo, x⟫ ^ 2 = ‖x‖ ^ 2 := by
      have hsum := sum_sq_inner_col_orthogonalGroup hQ_ortho x
      rwa [Fin.sum_univ_two, hcol0, hcol1] at hsum
    have hσp_sq : σp ^ 2 ≤ (max σp σo) ^ 2 := by nlinarith [le_max_left σp σo]
    have hσo_sq : σo ^ 2 ≤ (max σp σo) ^ 2 := by nlinarith [le_max_right σp σo]
    have hnorm_sq : ‖A x‖ ^ 2 ≤ (max σp σo * ‖x‖) ^ 2 := by
      rw [show A x = (CFC.sqrt S).toEuclideanLin x from Matrix.toEuclideanCLM_apply _ x,
        norm_sq_cfcSqrt_toEuclideanLin (mnplPerturbationCov_posSemidef σp σo up uo) x,
        inner_mnplPerturbationCov]
      calc σp ^ 2 * ⟪up, x⟫ ^ 2 + σo ^ 2 * ⟪uo, x⟫ ^ 2
          ≤ (max σp σo) ^ 2 * ⟪up, x⟫ ^ 2 + (max σp σo) ^ 2 * ⟪uo, x⟫ ^ 2 := by gcongr
        _ = (max σp σo) ^ 2 * (⟪up, x⟫ ^ 2 + ⟪uo, x⟫ ^ 2) := by ring
        _ = (max σp σo * ‖x‖) ^ 2 := by rw [hparseval]; ring
    exact (abs_le_of_sq_le_sq' hnorm_sq (mul_nonneg hm_nonneg (norm_nonneg x))).2
  · refine max_le ?_ ?_
    · have hp_le : ‖A up‖ ≤ ‖A‖ * ‖up‖ := A.le_opNorm up
      have hnorm_p : ‖A up‖ = σp := by
        rw [show A up = (CFC.sqrt S).toEuclideanLin up from Matrix.toEuclideanCLM_apply _ up,
          norm_cfcSqrt_mnplPerturbationCov_principal σp σo hp hpo, abs_of_nonneg hσp]
      rwa [hnorm_p, hp, mul_one] at hp_le
    · have ho_le : ‖A uo‖ ≤ ‖A‖ * ‖uo‖ := A.le_opNorm uo
      have hnorm_o : ‖A uo‖ = σo := by
        rw [show A uo = (CFC.sqrt S).toEuclideanLin uo from Matrix.toEuclideanCLM_apply _ uo,
          norm_cfcSqrt_mnplPerturbationCov_orthogonal σp σo ho hpo, abs_of_nonneg hσo]
      rwa [hnorm_o, ho, mul_one] at ho_le

/-- Normalized operator-norm bound: when $\sigma_p, \sigma_o \in [0, 1]$ and $(u_p, u_o)$ are
orthonormal, the perturbation covariance square root has operator norm at most $1$. -/
theorem opNorm_cfcSqrt_mnplPerturbationCov_le_one {σp σo : ℝ} (hσp : 0 ≤ σp) (hσo : 0 ≤ σo)
    (hσp1 : σp ≤ 1) (hσo1 : σo ≤ 1) {up uo : EuclideanSpace ℝ (Fin 2)}
    (hp : ‖up‖ = 1) (ho : ‖uo‖ = 1) (hpo : ⟪up, uo⟫ = 0) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt (mnplPerturbationCov σp σo up uo))‖ ≤ 1 := by
  rw [opNorm_cfcSqrt_mnplPerturbationCov hσp hσo hp ho hpo]
  exact max_le hσp1 hσo1

end PerturbationCovariance

end Papers.arxiv_2606_03571
