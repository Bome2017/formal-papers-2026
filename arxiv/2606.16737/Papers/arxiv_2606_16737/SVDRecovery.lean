module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mauro Valorani, "The Algebra of Units: From
   Buckingham's Pi-grec Theorem to Latent-Variable Learning", arXiv:2606.16737 (v1),
   https://arxiv.org/abs/2606.16737. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.CompactSVD
public import PaperLib.Analysis.Matrix.SingularSubspacePerturbation
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.LinearAlgebra.UnitaryGroup
public import Papers.arxiv_2606_16737.Basic
import Mathlib.LinearAlgebra.Dimension.RankNullity
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# SVD Recovery of the $\Pi$-Group Subspace

This module formalizes Section 4 (`sec:svd`) of `arXiv:2606.16737v1`
(`paper_archiv.tex`): full-SVD right-singular block partitions,
the repaired idealised PCA subspace-recovery theorem (`cor:pca`), and the gauge-variation
within-cluster SVD exact recovery theorem (`thm:recovery`, Eq. `eq:gauge`, Definition 4.4,
Algorithm `alg:wsvd`).

## Main declarations

- `fullSingularValue`: zero-padded singular values of a full SVD across all `Fin k` right modes.
- `rightSingularBlockFirst`, `rightSingularBlockLast`: partition of the orthogonal right singular
  matrix `D.V` into its leading `r` and trailing `k - r` orthonormal columns, inducing
  complementary orthogonal projectors.
- `centerRows`: column-wise row centering of an `m × k` log-data matrix.
- `pca_recovers_piSubspace`, `pca_recovers_piSubspace_threshold`,
  `pca_recovers_piSubspace_isotropic`: repaired PCA recovery of `piSubspace α` and
  `gaugeSubspace α` under orthogonal physical/gauge covariance and spectral dominance.
- `clusterSize`, `clusterMean`, `withinClusterDev`, `rowsMatrix`: cluster cardinalities, cluster
  means, within-cluster deviation matrix, and Euclidean row-vector matrix constructor.
- `withinClusterDev_sum_eq_zero`, `rank_le_card_sub_one_of_sum_rows_eq_zero`,
  `withinClusterDev_eq_mul_transpose`: zero-sum property, cluster-size rank bound $M \ge n + 1$,
  and factorisation $\Delta Y = \Delta G \alpha^T$.
- `HasGaugeVariation`, `withinClusterSVD_exact_recovery`, `hasGaugeVariation_exact_recovery`:
  exact rank, singular-value gap, right-singular subspace recovery, and projector recovery
  $V_{\ker} V_{\ker}^T = P_{\ker(\alpha^T)}$.

## Source correspondence

Formalizes Section 4 (`sec:svd`) of `arXiv:2606.16737v1`, including the repaired form of
Corollary 4.1 (`cor:pca`), Definition 4.4, Eq. (`eq:gauge`), Algorithm 4.5 (`alg:wsvd`),
and Theorem 4.6 (`thm:recovery`).

## Formalization notes

The compiled statement of `cor:pca` claims that isotropic sampling of gauge directions alone
places the $\Pi$-group modes in the first $k - n$ right singular vectors; this requires zero
cross-covariance between physical and gauge variations and spectral dominance of physical
variance over gauge variance (formalized in `pca_recovers_piSubspace`).
-/

public section

namespace Papers.arxiv_2606_16737

open scoped RealInnerProductSpace Matrix

section PrivateHelpers

private lemma mul_toEuclideanLin {a b c : ℕ} (A : Matrix (Fin a) (Fin b) ℝ)
    (B : Matrix (Fin b) (Fin c) ℝ) (x : EuclideanSpace ℝ (Fin c)) :
    (A * B).toEuclideanLin x = A.toEuclideanLin (B.toEuclideanLin x) := by
  ext i
  change ((A * B) *ᵥ x.ofLp) i = (A *ᵥ (B *ᵥ x.ofLp)) i
  rw [Matrix.mulVec_mulVec]

private lemma inner_toEuclideanLin_mul_self {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x y : EuclideanSpace ℝ (Fin k)) :
    ⟪x, (Aᵀ * A).toEuclideanLin y⟫ = ⟪A.toEuclideanLin x, A.toEuclideanLin y⟫ := by
  rw [mul_toEuclideanLin, inner_toEuclideanLin_eq_inner_transpose]

private lemma norm_sq_toEuclideanLin_eq_inner {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) :
    ‖A.toEuclideanLin x‖ ^ 2 = ⟪x, (Aᵀ * A).toEuclideanLin x⟫ := by
  rw [← real_inner_self_eq_norm_sq, inner_toEuclideanLin_mul_self]

private lemma toEuclideanLin_apply_eq_inner_rowVec {m k : ℕ} (A : Matrix (Fin m) (Fin k) ℝ)
    (x : EuclideanSpace ℝ (Fin k)) (i : Fin m) :
    A.toEuclideanLin x i = ⟪rowVec A i, x⟫ := by
  rw [toEuclideanLin_apply_coord, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, rowVec_apply, mul_comm]

private lemma euclideanSpace_sum_apply {ι : Type*} (s : Finset ι) {k : ℕ}
    (f : ι → EuclideanSpace ℝ (Fin k)) (j : Fin k) :
    (∑ i ∈ s, f i) j = ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => simp [Finset.sum_insert ha, ih]

private lemma range_eq_top_of_rank_eq_finrank_codomain {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank = m) :
    LinearMap.range A.toEuclideanLin = ⊤ := by
  refine Submodule.eq_top_of_finrank_eq ?_
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, finrank_euclideanSpace_fin]

private lemma injective_toEuclideanLin_of_rank_eq {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℝ)
    (hrank : A.rank = n) :
    Function.Injective A.toEuclideanLin := by
  rw [← LinearMap.ker_eq_bot]
  have h := LinearMap.finrank_range_add_finrank_ker A.toEuclideanLin
  rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hrank, finrank_euclideanSpace_fin] at h
  exact Submodule.finrank_eq_zero.mp (by omega)

private lemma starProjection_congr {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {S₁ S₂ : Submodule ℝ E} [S₁.HasOrthogonalProjection]
    [S₂.HasOrthogonalProjection] (h : S₁ = S₂) :
    S₁.starProjection = S₂.starProjection := by
  subst h
  rfl

end PrivateHelpers

section FullSVDSpectralAndBlocks

variable {m k : ℕ}

/-- Zero-padded singular values of a full SVD `D : Matrix.FullSVD m k`, returning `D.s j` for
`j < min m k` and `0` for `min m k ≤ j`. -/
def fullSingularValue (D : Matrix.FullSVD m k) (j : Fin k) : ℝ :=
  if h : j.1 < min m k then D.s ⟨j.1, h⟩ else 0

theorem fullSingularValue_def (D : Matrix.FullSVD m k) :
    fullSingularValue D = fun j ↦ if h : j.1 < min m k then D.s ⟨j.1, h⟩ else 0 := by rfl

@[simp]
theorem fullSingularValue_apply (D : Matrix.FullSVD m k) (j : Fin k) :
    fullSingularValue D j = if h : j.1 < min m k then D.s ⟨j.1, h⟩ else 0 := by rfl

/-- Every zero-padded singular value of a valid full SVD is nonnegative. -/
theorem fullSingularValue_nonneg {D : Matrix.FullSVD m k} {A : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsFullSVD A) (j : Fin k) : 0 ≤ fullSingularValue D j := by
  rw [fullSingularValue_apply]
  split_ifs with h
  · exact ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.1 ⟨j.1, h⟩
  · exact le_rfl

/-- Zero-padded singular values of a valid full SVD are nonincreasing across `Fin k`. -/
theorem fullSingularValue_antitone {D : Matrix.FullSVD m k} {A : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsFullSVD A) : Antitone (fullSingularValue D) := by
  intro i j hij
  rcases lt_or_ge j.1 (min m k) with hj | hj
  · have hi : i.1 < min m k := lt_of_le_of_lt hij hj
    rw [fullSingularValue_apply, fullSingularValue_apply, dite_eq_left hi, dite_eq_left hj]
    exact ((Matrix.FullSVD.isFullSVD_iff D A).mp hD).2.2.2.1 hij
  · rw [fullSingularValue_apply, dite_eq_right (not_lt.mpr hj)]
    exact fullSingularValue_nonneg hD i

/-- The zero-padded singular values of a valid full SVD coincide with `Matrix.singularValue`. -/
theorem fullSingularValue_eq_singularValue {D : Matrix.FullSVD m k}
    {A : Matrix (Fin m) (Fin k) ℝ} (hD : D.IsFullSVD A) (j : Fin k) :
    fullSingularValue D j = A.singularValue j.1 := by
  rw [fullSingularValue_apply]
  split_ifs with hj
  · rw [hD.singularValues_eq ⟨j.1, hj⟩, Matrix.singularValue_def]
  · have hrank : A.rank ≤ min m k :=
      le_min (by simpa only [Fintype.card_fin] using A.rank_le_card_height)
        (by simpa only [Fintype.card_fin] using A.rank_le_card_width)
    symm
    exact (Matrix.singularValue_eq_zero_iff A j.1).mpr (le_trans hrank (not_lt.mp hj))

/-- A zero-padded singular value vanishes iff the index is at least `A.rank`. -/
theorem fullSingularValue_eq_zero_iff {D : Matrix.FullSVD m k} {A : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsFullSVD A) (j : Fin k) :
    fullSingularValue D j = 0 ↔ A.rank ≤ j.1 := by
  rw [fullSingularValue_eq_singularValue hD j, Matrix.singularValue_eq_zero_iff]

/-- A zero-padded singular value is strictly positive iff the index is strictly below `A.rank`. -/
theorem fullSingularValue_pos_iff {D : Matrix.FullSVD m k} {A : Matrix (Fin m) (Fin k) ℝ}
    (hD : D.IsFullSVD A) (j : Fin k) :
    0 < fullSingularValue D j ↔ j.1 < A.rank := by
  rw [fullSingularValue_eq_singularValue hD j, Matrix.singularValue_pos_iff]

/-- Right singular vectors at indices `min m k ≤ j` lie in the kernel of `A`. -/
theorem mulVec_col_V_full_eq_zero_of_ge_min {D : Matrix.FullSVD m k}
    {A : Matrix (Fin m) (Fin k) ℝ} (hD : D.IsFullSVD A) {j : Fin k} (hj : min m k ≤ j.1) :
    A *ᵥ (fun i ↦ D.V i j) = 0 := by
  rcases (Matrix.FullSVD.isFullSVD_iff D A).mp hD with ⟨_, hV, _, _, hA⟩
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  have hVcol : D.Vᵀ *ᵥ (fun i ↦ D.V i j) = Pi.single j 1 := by
    ext l
    have hent := congrFun (congrFun hVtV l) j
    simpa only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.transpose_apply,
      Matrix.one_apply, Pi.single_apply, eq_comm] using hent
  have hm : m ≤ j.1 := by
    have hk := j.2
    omega
  have hsig : D.sigmaMatrix *ᵥ Pi.single j (1 : ℝ) = 0 := by
    ext a
    rw [Matrix.mulVec_single, MulOpposite.op_one, one_smul]
    change D.sigmaMatrix a j = 0
    have hne : a.1 ≠ j.1 := Nat.ne_of_lt (lt_of_lt_of_le a.2 hm)
    rw [Matrix.FullSVD.sigmaMatrix_apply, dite_eq_right hne]
  rw [hA, Matrix.FullSVD.eval_def, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hVcol, hsig,
    Matrix.mulVec_zero]

/-- Right Gram eigenvector relation `(Aᵀ * A) *ᵥ vⱼ = (σⱼ²) • vⱼ` across all `j : Fin k`. -/
theorem transpose_mul_self_mulVec_col_V_full {D : Matrix.FullSVD m k}
    {A : Matrix (Fin m) (Fin k) ℝ} (hD : D.IsFullSVD A) (j : Fin k) :
    (Aᵀ * A) *ᵥ (fun i ↦ D.V i j) = (fullSingularValue D j ^ 2) • (fun i ↦ D.V i j) := by
  by_cases hj : j.1 < min m k
  · rw [fullSingularValue_apply, dite_eq_left hj]
    have hthin := hD.toOrderedThinSVD.1.transpose_mul_self_mulVec_col_V ⟨j.1, hj⟩
    simpa only [Matrix.FullSVD.toThin_V, Matrix.FullSVD.toThin_s, Matrix.submatrix_apply, id_eq,
      Fin.castLE_mk, Fin.eta] using hthin
  · rw [fullSingularValue_apply, dite_eq_right hj, sq, mul_zero, zero_smul, ← Matrix.mulVec_mulVec,
      mulVec_col_V_full_eq_zero_of_ge_min hD (not_lt.mp hj), Matrix.mulVec_zero]

/-- Leading `r` columns of the right singular matrix `D.V` (`0 ≤ j < r`). -/
def rightSingularBlockFirst (D : Matrix.FullSVD m k) (r : ℕ) (hr : r ≤ k) :
    Matrix (Fin k) (Fin r) ℝ :=
  D.V.submatrix id (Fin.castLE hr)

theorem rightSingularBlockFirst_def (D : Matrix.FullSVD m k) (r : ℕ) (hr : r ≤ k) :
    rightSingularBlockFirst D r hr = D.V.submatrix id (Fin.castLE hr) := by rfl

@[simp]
theorem rightSingularBlockFirst_apply (D : Matrix.FullSVD m k) (r : ℕ) (hr : r ≤ k)
    (i : Fin k) (j : Fin r) :
    rightSingularBlockFirst D r hr i j = D.V i (Fin.castLE hr j) := by rfl

/-- Trailing `k - r` columns of the right singular matrix `D.V` (`r ≤ j < k`). -/
def rightSingularBlockLast (D : Matrix.FullSVD m k) (r : ℕ) (_hr : r ≤ k) :
    Matrix (Fin k) (Fin (k - r)) ℝ :=
  D.V.submatrix id (fun j ↦ ⟨r + j.1, lt_tsub_iff_left.mp j.2⟩)

theorem rightSingularBlockLast_def (D : Matrix.FullSVD m k) (r : ℕ) (hr : r ≤ k) :
    rightSingularBlockLast D r hr =
      D.V.submatrix id (fun j ↦ ⟨r + j.1, lt_tsub_iff_left.mp j.2⟩) := by rfl

@[simp]
theorem rightSingularBlockLast_apply (D : Matrix.FullSVD m k) (r : ℕ) (hr : r ≤ k)
    (i : Fin k) (j : Fin (k - r)) :
    rightSingularBlockLast D r hr i j = D.V i ⟨r + j.1, lt_tsub_iff_left.mp j.2⟩ := by rfl

/-- The leading `r` columns of `D.V` are orthonormal whenever `D.V` is orthogonal. -/
theorem rightSingularBlockFirst_isOrthonormalCols (D : Matrix.FullSVD m k)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    (rightSingularBlockFirst D r hr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  ext a b
  have hab := congrFun (congrFun hVtV (Fin.castLE hr a)) (Fin.castLE hr b)
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rightSingularBlockFirst_apply,
    Matrix.one_apply] at hab ⊢
  simpa only [(Fin.castLE_injective hr).eq_iff] using hab

/-- The trailing `k - r` columns of `D.V` are orthonormal whenever `D.V` is orthogonal. -/
theorem rightSingularBlockLast_isOrthonormalCols (D : Matrix.FullSVD m k)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    (rightSingularBlockLast D r hr).IsOrthonormalCols := by
  rw [Matrix.isOrthonormalCols_iff]
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  ext a b
  have hab := congrFun (congrFun hVtV ⟨r + a.1, lt_tsub_iff_left.mp a.2⟩)
    ⟨r + b.1, lt_tsub_iff_left.mp b.2⟩
  simp only [Matrix.mul_apply, Matrix.transpose_apply, rightSingularBlockLast_apply,
    Matrix.one_apply] at hab ⊢
  simpa only [Fin.ext_iff, add_right_inj] using hab

/-- The leading `r` and trailing `k - r` blocks of `D.V` are mutually orthogonal. -/
theorem rightSingularBlockFirst_transpose_mul_last (D : Matrix.FullSVD m k)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    (rightSingularBlockFirst D r hr)ᵀ * (rightSingularBlockLast D r hr) = 0 := by
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  ext a b
  have hab := congrFun (congrFun hVtV (Fin.castLE hr a)) ⟨r + b.1, lt_tsub_iff_left.mp b.2⟩
  have hne : Fin.castLE hr a ≠ ⟨r + b.1, lt_tsub_iff_left.mp b.2⟩ := by
    intro h
    have hv := congrArg Fin.val h
    simp only [Fin.val_castLE] at hv
    omega
  rw [Matrix.one_apply_ne hne] at hab
  simpa only [Matrix.mul_apply, Matrix.transpose_apply, rightSingularBlockFirst_apply,
    rightSingularBlockLast_apply, Matrix.zero_apply] using hab

/-- Resolution of the identity across the `r` / `(k - r)` block partition of `D.V`. -/
theorem rightSingularBlockFirst_mul_transpose_add_last (D : Matrix.FullSVD m k)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    rightSingularBlockFirst D r hr * (rightSingularBlockFirst D r hr)ᵀ +
      rightSingularBlockLast D r hr * (rightSingularBlockLast D r hr)ᵀ = 1 := by
  have hVVt : D.V * D.Vᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin k) ℝ).mp hV
  ext i j
  have hij := congrFun (congrFun hVVt i) j
  rw [Matrix.mul_apply] at hij
  have hsplit :
      (∑ c : Fin k, D.V i c * D.Vᵀ c j) =
        (∑ a : Fin r, D.V i (Fin.castLE hr a) * D.V j (Fin.castLE hr a)) +
          ∑ b : Fin (k - r),
            D.V i ⟨r + b.1, lt_tsub_iff_left.mp b.2⟩ *
              D.V j ⟨r + b.1, lt_tsub_iff_left.mp b.2⟩ := by
    rw [← Equiv.sum_comp (finCongr (Nat.add_sub_of_le hr)), Fin.sum_univ_add]
    congr 1
  rw [hsplit] at hij
  simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply,
    rightSingularBlockFirst_apply, rightSingularBlockLast_apply] using hij

/-- Orthogonal projector onto the span of the leading `r` right singular vectors. -/
theorem toEuclideanLin_rightSingularBlockFirst_mul_transpose_eq_starProjection
    (D : Matrix.FullSVD m k) (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    LinearMap.toContinuousLinearMap
        (rightSingularBlockFirst D r hr *
          (rightSingularBlockFirst D r hr)ᵀ).toEuclideanLin =
      (LinearMap.range (rightSingularBlockFirst D r hr).toEuclideanLin).starProjection :=
  (rightSingularBlockFirst_isOrthonormalCols D hV r hr)
    |>.toEuclideanLin_mul_transpose_eq_starProjection

/-- Orthogonal projector onto the span of the trailing `k - r` right singular vectors. -/
theorem toEuclideanLin_rightSingularBlockLast_mul_transpose_eq_starProjection
    (D : Matrix.FullSVD m k) (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) (r : ℕ) (hr : r ≤ k) :
    LinearMap.toContinuousLinearMap
        (rightSingularBlockLast D r hr *
          (rightSingularBlockLast D r hr)ᵀ).toEuclideanLin =
      (LinearMap.range (rightSingularBlockLast D r hr).toEuclideanLin).starProjection :=
  (rightSingularBlockLast_isOrthonormalCols D hV r hr)
    |>.toEuclideanLin_mul_transpose_eq_starProjection

end FullSVDSpectralAndBlocks

section IdealizedPCA

variable {m k n : ℕ}

/-- Column-centered log-data matrix `Y - \bar{Y}`, subtracting the empirical column average across
all `m` observations from each row. -/
noncomputable def centerRows (Y : Matrix (Fin m) (Fin k) ℝ) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Y i j - (m : ℝ)⁻¹ * ∑ r : Fin m, Y r j

theorem centerRows_def (Y : Matrix (Fin m) (Fin k) ℝ) :
    centerRows Y = Matrix.of fun i j ↦ Y i j - (m : ℝ)⁻¹ * ∑ r : Fin m, Y r j := by rfl

@[simp]
theorem centerRows_apply (Y : Matrix (Fin m) (Fin k) ℝ) (i : Fin m) (j : Fin k) :
    centerRows Y i j = Y i j - (m : ℝ)⁻¹ * ∑ r : Fin m, Y r j := by rfl

/-- The column sums of `centerRows Y` vanish identically. -/
theorem centerRows_sum_eq_zero (Y : Matrix (Fin m) (Fin k) ℝ) (j : Fin k) :
    ∑ i : Fin m, centerRows Y i j = 0 := by
  by_cases hm : m = 0
  · subst hm
    simp
  · simp only [centerRows_apply, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin,
      nsmul_eq_mul]
    have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
    rw [← mul_assoc, mul_inv_cancel₀ hm_ne, one_mul, sub_self]

/-- If every row of `Y` has constant gauge coordinate `αᵀ y_i = c`, then every row of
`centerRows Y` lies in `piSubspace α`. -/
theorem rowVec_centerRows_mem_piSubspace {α : Matrix (Fin k) (Fin n) ℝ}
    {Y : Matrix (Fin m) (Fin k) ℝ}
    (hconst : ∃ c : EuclideanSpace ℝ (Fin n), ∀ i : Fin m, αᵀ.toEuclideanLin (rowVec Y i) = c)
    (i : Fin m) :
    rowVec (centerRows Y) i ∈ piSubspace α := by
  have hm : m ≠ 0 := Nat.ne_of_gt (Fin.pos i)
  have hm_ne : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm
  obtain ⟨c, hc⟩ := hconst
  rw [mem_piSubspace_iff]
  have hrow : rowVec (centerRows Y) i = rowVec Y i - (m : ℝ)⁻¹ • ∑ r : Fin m, rowVec Y r := by
    ext j
    simp only [rowVec_apply, centerRows_apply, PiLp.sub_apply, PiLp.smul_apply, smul_eq_mul,
      euclideanSpace_sum_apply]
  rw [hrow, map_sub, map_smul, map_sum]
  simp_rw [hc]
  rw [Finset.sum_const, Finset.card_fin, ← Nat.cast_smul_eq_nsmul ℝ m c, smul_smul,
    inv_mul_cancel₀ hm_ne, one_smul, sub_self]

private lemma card_subtype_ge_fin {k : ℕ} (i : Fin k) :
    Fintype.card {l : Fin k // i.1 ≤ l.1} = k - i.1 := by
  have e : Fin (k - i.1) ≃ {l : Fin k // i.1 ≤ l.1} :=
    { toFun := fun a ↦ ⟨⟨i.1 + a.1, by omega⟩, by simp⟩
      invFun := fun l ↦ ⟨l.1.1 - i.1, by omega⟩
      left_inv := fun a ↦ Fin.ext (by simp)
      right_inv := fun l ↦ Subtype.ext (Fin.ext (by have := l.2; simp; omega)) }
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma card_subtype_le_fin {k : ℕ} (j : Fin k) :
    Fintype.card {l : Fin k // l.1 ≤ j.1} = j.1 + 1 := by
  have e : Fin (j.1 + 1) ≃ {l : Fin k // l.1 ≤ j.1} :=
    { toFun := fun a ↦ ⟨⟨a.1, by omega⟩, by simp; omega⟩
      invFun := fun l ↦ ⟨l.1.1, by have := l.2; omega⟩
      left_inv := fun a ↦ Fin.ext rfl
      right_inv := fun l ↦ Subtype.ext (Fin.ext rfl) }
  rw [← Fintype.card_congr e, Fintype.card_fin]

private lemma exists_mem_inter_ne_zero_of_add_lt {k : ℕ}
    {A B : Submodule ℝ (EuclideanSpace ℝ (Fin k))}
    (hlt : k < Module.finrank ℝ A + Module.finrank ℝ B) :
    ∃ x ∈ A ⊓ B, x ≠ 0 := by
  have h := Submodule.finrank_sup_add_finrank_inf_eq A B
  have hle : Module.finrank ℝ (A ⊔ B : Submodule ℝ (EuclideanSpace ℝ (Fin k))) ≤ k := by
    simpa only [finrank_euclideanSpace_fin] using Submodule.finrank_le (A ⊔ B)
  have hpos : 0 < Module.finrank ℝ (A ⊓ B : Submodule ℝ (EuclideanSpace ℝ (Fin k))) := by omega
  have hne : (A ⊓ B : Submodule ℝ (EuclideanSpace ℝ (Fin k))) ≠ ⊥ := by
    intro hbot
    rw [hbot, finrank_bot] at hpos
    exact Nat.lt_irrefl 0 hpos
  exact Submodule.exists_mem_ne_zero_of_ne_bot hne

private lemma colVec_orthonormal_of_mem_orthogonalGroup {m k : ℕ} (D : Matrix.FullSVD m k)
    (hV : D.V ∈ Matrix.orthogonalGroup (Fin k) ℝ) :
    Orthonormal ℝ (fun j : Fin k ↦ WithLp.toLp 2 (fun i ↦ D.V i j)) := by
  have hVtV : D.Vᵀ * D.V = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin k) ℝ).mp hV
  rw [orthonormal_iff_ite]
  intro j₁ j₂
  have hj := congrFun (congrFun hVtV j₁) j₂
  simpa only [PiLp.inner_apply, RCLike.inner_apply, conj_trivial, Matrix.mul_apply,
    Matrix.transpose_apply, Matrix.one_apply, mul_comm] using hj

private lemma decomp_pythagoras_of_orth {m k n : ℕ} {α : Matrix (Fin k) (Fin n) ℝ}
    {Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ}
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0)
    (p g : EuclideanSpace ℝ (Fin k))
    (hp : p ∈ piSubspace α) (hg : g ∈ gaugeSubspace α) :
    Y_ker.toEuclideanLin g = 0 ∧ Y_col.toEuclideanLin p = 0 ∧
      ⟪Y_ker.toEuclideanLin p, Y_col.toEuclideanLin g⟫ = 0 ∧
      ‖Ytilde.toEuclideanLin (p + g)‖ ^ 2 =
        ‖Y_ker.toEuclideanLin p‖ ^ 2 + ‖Y_col.toEuclideanLin g‖ ^ 2 := by
  have hker_g : Y_ker.toEuclideanLin g = 0 := by
    ext i
    rw [toEuclideanLin_apply_eq_inner_rowVec]
    have hg' : g ∈ (piSubspace α)ᗮ := by rwa [← gaugeSubspace_eq_orthogonal_piSubspace]
    exact (Submodule.mem_orthogonal (piSubspace α) g).mp hg' (rowVec Y_ker i) (hker_rows i)
  have hcol_p : Y_col.toEuclideanLin p = 0 := by
    ext i
    rw [toEuclideanLin_apply_eq_inner_rowVec]
    have hp' : p ∈ (gaugeSubspace α)ᗮ := by rwa [← piSubspace_eq_orthogonal_gaugeSubspace]
    exact (Submodule.mem_orthogonal (gaugeSubspace α) p).mp hp' (rowVec Y_col i) (hcol_rows i)
  have hcross : ⟪Y_ker.toEuclideanLin p, Y_col.toEuclideanLin g⟫ = 0 := by
    rw [inner_toEuclideanLin_eq_inner_transpose, ← mul_toEuclideanLin, horth,
      map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, inner_zero_right]
  have hnorm : ‖Ytilde.toEuclideanLin (p + g)‖ ^ 2 =
      ‖Y_ker.toEuclideanLin p‖ ^ 2 + ‖Y_col.toEuclideanLin g‖ ^ 2 := by
    have hlin :
        Ytilde.toEuclideanLin (p + g) = Y_ker.toEuclideanLin p + Y_col.toEuclideanLin g := by
      rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_add, map_add, hker_g,
        hcol_p, add_zero, zero_add]
    rw [hlin, norm_add_sq_real, hcross, mul_zero, add_zero]
  exact ⟨hker_g, hcol_p, hcross, hnorm⟩

private lemma inner_span_sub_eq_zero {k : ℕ} {v : Fin k → EuclideanSpace ℝ (Fin k)}
    (hv_orth : Orthonormal ℝ v) {p : Fin k → Prop} {l : Fin k} (hl : ¬ p l)
    {x : EuclideanSpace ℝ (Fin k)}
    (hx : x ∈ Submodule.span ℝ (Set.range (fun a : {a : Fin k // p a} ↦ v a.1))) :
    ⟪v l, x⟫ = 0 := by
  have horth : v l ∈ (Submodule.span ℝ (Set.range (fun a : {a : Fin k // p a} ↦ v a.1)))ᗮ := by
    rw [Submodule.mem_orthogonal]
    intro y hy
    refine Submodule.span_induction ?_ (by simp)
      (fun _ _ _ _ ha hb ↦ by rw [inner_add_left, ha, hb, add_zero])
      (fun r _ _ ha ↦ by rw [inner_smul_left, ha, mul_zero]) hy
    rintro _ ⟨⟨a, ha⟩, rfl⟩
    have hne : a ≠ l := fun h ↦ hl (h ▸ ha)
    exact (orthonormal_iff_ite.mp hv_orth a l).trans (ite_eq_right hne)
  rw [real_inner_comm]
  exact (Submodule.mem_orthogonal _ (v l)).mp horth x hx

private lemma pca_singval_lower_bound {m k n : ℕ} (α : Matrix (Fin k) (Fin n) ℝ)
    (hrank : α.rank = n) (Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ)
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0) (τ : ℝ) (hτ : 0 ≤ τ)
    (hphys : ∀ v ∈ piSubspace α, v ≠ 0 → τ * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2)
    (D : Matrix.FullSVD m k) (hD : D.IsFullSVD Ytilde)
    {v : Fin k → EuclideanSpace ℝ (Fin k)} (hv_orth : Orthonormal ℝ v)
    (hnorm_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ^ 2 = ∑ l : Fin k, ⟪v l, x⟫ ^ 2)
    (hY_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖Ytilde.toEuclideanLin x‖ ^ 2 = ∑ l : Fin k, ⟪v l, x⟫ ^ 2 * fullSingularValue D l ^ 2)
    (i : Fin k) (hi : i.1 < k - n) :
    Real.sqrt τ < fullSingularValue D i := by
  let u : {l : Fin k // i.1 ≤ l.1} → EuclideanSpace ℝ (Fin k) := fun l ↦ v l.1
  let S : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ (Set.range u)
  have hu_li : LinearIndependent ℝ u := hv_orth.linearIndependent.comp _ Subtype.val_injective
  have hdim_pi : Module.finrank ℝ (piSubspace α) = k - n := finrank_piSubspace_of_fullRank hrank
  have hdim_S : Module.finrank ℝ S = k - i.1 := by
    rw [finrank_span_eq_card hu_li, card_subtype_ge_fin]
  obtain ⟨x, hx_mem, hx_ne⟩ := exists_mem_inter_ne_zero_of_add_lt
    (A := piSubspace α) (B := S) (by rw [hdim_pi, hdim_S]; omega)
  rcases Submodule.mem_inf.mp hx_mem with ⟨hx_pi, hx_S⟩
  have hY_le : ‖Ytilde.toEuclideanLin x‖ ^ 2 ≤ fullSingularValue D i ^ 2 * ‖x‖ ^ 2 := by
    rw [hY_sq_expand, hnorm_sq_expand, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hl : i.1 ≤ l.1
    · have hanti : fullSingularValue D l ≤ fullSingularValue D i :=
        fullSingularValue_antitone hD hl
      have hsq_le : fullSingularValue D l ^ 2 ≤ fullSingularValue D i ^ 2 :=
        pow_le_pow_left₀ (fullSingularValue_nonneg hD l) hanti 2
      rw [mul_comm (fullSingularValue D i ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    · have h0 := inner_span_sub_eq_zero hv_orth hl hx_S
      simp [h0]
  have hY_eq : ‖Ytilde.toEuclideanLin x‖ ^ 2 = ‖Y_ker.toEuclideanLin x‖ ^ 2 := by
    have h0 := (decomp_pythagoras_of_orth hdecomp hker_rows hcol_rows horth x 0 hx_pi
      (Submodule.zero_mem _)).2.2.2
    simpa only [add_zero, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using h0
  have hstrict : τ * ‖x‖ ^ 2 < fullSingularValue D i ^ 2 * ‖x‖ ^ 2 := by
    have hp := hphys x hx_pi hx_ne
    rw [← hY_eq] at hp
    exact lt_of_lt_of_le hp hY_le
  have hnorm_pos : 0 < ‖x‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hx_ne)
  have hτ_lt : τ < fullSingularValue D i ^ 2 := lt_of_mul_lt_mul_right hstrict hnorm_pos.le
  have hi_pos : 0 < fullSingularValue D i := lt_of_le_of_ne (fullSingularValue_nonneg hD i)
    fun h0 ↦ by rw [← h0, zero_pow (by decide)] at hτ_lt; linarith
  exact (Real.sqrt_lt' hi_pos).mpr hτ_lt

private lemma pca_singval_upper_bound {m k n : ℕ} (α : Matrix (Fin k) (Fin n) ℝ)
    (hrank : α.rank = n) (Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ)
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0) (τ : ℝ)
    (hgauge : ∀ w ∈ gaugeSubspace α, ‖Y_col.toEuclideanLin w‖ ^ 2 ≤ τ * ‖w‖ ^ 2)
    (D : Matrix.FullSVD m k) (hD : D.IsFullSVD Ytilde)
    {v : Fin k → EuclideanSpace ℝ (Fin k)} (hv_orth : Orthonormal ℝ v)
    (hnorm_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k), ‖x‖ ^ 2 = ∑ l : Fin k, ⟪v l, x⟫ ^ 2)
    (hY_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k),
      ‖Ytilde.toEuclideanLin x‖ ^ 2 = ∑ l : Fin k, ⟪v l, x⟫ ^ 2 * fullSingularValue D l ^ 2)
    (j : Fin k) (hj : k - n ≤ j.1) :
    fullSingularValue D j ≤ Real.sqrt τ := by
  let u : {l : Fin k // l.1 ≤ j.1} → EuclideanSpace ℝ (Fin k) := fun l ↦ v l.1
  let T : Submodule ℝ (EuclideanSpace ℝ (Fin k)) := Submodule.span ℝ (Set.range u)
  have hu_li : LinearIndependent ℝ u := hv_orth.linearIndependent.comp _ Subtype.val_injective
  have hdim_ga : Module.finrank ℝ (gaugeSubspace α) = n := finrank_gaugeSubspace_of_fullRank hrank
  have hdim_T : Module.finrank ℝ T = j.1 + 1 := by
    rw [finrank_span_eq_card hu_li, card_subtype_le_fin]
  obtain ⟨y, hy_mem, hy_ne⟩ := exists_mem_inter_ne_zero_of_add_lt
    (A := T) (B := gaugeSubspace α) (by rw [hdim_T, hdim_ga]; omega)
  rcases Submodule.mem_inf.mp hy_mem with ⟨hy_T, hy_ga⟩
  have hY_ge : fullSingularValue D j ^ 2 * ‖y‖ ^ 2 ≤ ‖Ytilde.toEuclideanLin y‖ ^ 2 := by
    rw [hY_sq_expand, hnorm_sq_expand, Finset.mul_sum]
    refine Finset.sum_le_sum fun l _ ↦ ?_
    by_cases hl : l.1 ≤ j.1
    · have hanti : fullSingularValue D j ≤ fullSingularValue D l :=
        fullSingularValue_antitone hD hl
      have hsq_le : fullSingularValue D j ^ 2 ≤ fullSingularValue D l ^ 2 :=
        pow_le_pow_left₀ (fullSingularValue_nonneg hD j) hanti 2
      rw [mul_comm (fullSingularValue D j ^ 2)]
      exact mul_le_mul_of_nonneg_left hsq_le (sq_nonneg _)
    · have h0 := inner_span_sub_eq_zero hv_orth hl hy_T
      simp [h0]
  have hY_eq : ‖Ytilde.toEuclideanLin y‖ ^ 2 = ‖Y_col.toEuclideanLin y‖ ^ 2 := by
    have h0 := (decomp_pythagoras_of_orth hdecomp hker_rows hcol_rows horth 0 y
      (Submodule.zero_mem _) hy_ga).2.2.2
    simpa only [zero_add, map_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
      zero_pow] using h0
  have hle : fullSingularValue D j ^ 2 * ‖y‖ ^ 2 ≤ τ * ‖y‖ ^ 2 := by
    rw [hY_eq] at hY_ge
    exact hY_ge.trans (hgauge y hy_ga)
  have hnorm_pos : 0 < ‖y‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hy_ne)
  exact Real.le_sqrt_of_sq_le (le_of_mul_le_mul_right hle hnorm_pos)

private lemma pca_eigenvector_mem_piSubspace {m k n : ℕ} {α : Matrix (Fin k) (Fin n) ℝ}
    {Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ}
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hgauge : ∀ w ∈ gaugeSubspace α, ‖Y_col.toEuclideanLin w‖ ^ 2 ≤ τ * ‖w‖ ^ 2)
    {D : Matrix.FullSVD m k}
    {v : EuclideanSpace ℝ (Fin k)} {i : Fin k}
    (hgram : (Ytildeᵀ * Ytilde).toEuclideanLin v = (fullSingularValue D i ^ 2) • v)
    (hgt : Real.sqrt τ < fullSingularValue D i) :
    v ∈ piSubspace α := by
  let p : EuclideanSpace ℝ (Fin k) := (piSubspace α).starProjection v
  let g : EuclideanSpace ℝ (Fin k) := (piSubspace α)ᗮ.starProjection v
  have hp : p ∈ piSubspace α := Submodule.starProjection_apply_mem _ _
  have hg_orth : g ∈ (piSubspace α)ᗮ := Submodule.starProjection_apply_mem _ _
  have hg : g ∈ gaugeSubspace α := by rwa [gaugeSubspace_eq_orthogonal_piSubspace]
  have hpg : p + g = v := Submodule.starProjection_add_starProjection_orthogonal v
  have hperp : ⟪g, p⟫ = 0 :=
    real_inner_comm p g ▸ (Submodule.mem_orthogonal (piSubspace α) g).mp hg_orth p hp
  have hpy := decomp_pythagoras_of_orth hdecomp hker_rows hcol_rows horth p g hp hg
  have hlhs : ⟪g, (Ytildeᵀ * Ytilde).toEuclideanLin v⟫ = fullSingularValue D i ^ 2 * ‖g‖ ^ 2 := by
    rw [hgram, inner_smul_right, ← hpg, inner_add_right, hperp, zero_add,
      real_inner_self_eq_norm_sq]
  have hlin_g : Ytilde.toEuclideanLin g = Y_col.toEuclideanLin g := by
    rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, hpy.1, zero_add]
  have hlin_pg :
      Ytilde.toEuclideanLin (p + g) = Y_ker.toEuclideanLin p + Y_col.toEuclideanLin g := by
    rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_add, map_add, hpy.1,
      hpy.2.1, add_zero, zero_add]
  have hcross' : ⟪Y_col.toEuclideanLin g, Y_ker.toEuclideanLin p⟫ = 0 :=
    (real_inner_comm _ _).trans hpy.2.2.1
  have hrhs : ⟪g, (Ytildeᵀ * Ytilde).toEuclideanLin v⟫ = ‖Y_col.toEuclideanLin g‖ ^ 2 := by
    rw [inner_toEuclideanLin_mul_self, ← hpg, hlin_g, hlin_pg, inner_add_right, hcross', zero_add,
      real_inner_self_eq_norm_sq]
  have hbound : fullSingularValue D i ^ 2 * ‖g‖ ^ 2 ≤ τ * ‖g‖ ^ 2 := by
    rw [← hlhs, hrhs]
    exact hgauge g hg
  have hτ_lt : τ < fullSingularValue D i ^ 2 := by
    calc τ = Real.sqrt τ ^ 2 := (Real.sq_sqrt hτ).symm
      _ < fullSingularValue D i ^ 2 :=
        sq_lt_sq' (by linarith [Real.sqrt_nonneg τ]) hgt
  have hg0 : g = 0 := by
    by_contra hne
    have hpos : 0 < ‖g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
    exact absurd (lt_of_le_of_lt hbound (mul_lt_mul_of_pos_right hτ_lt hpos)) (lt_irrefl _)
  rw [← hpg, hg0, add_zero]
  exact hp

private lemma pca_eigenvector_mem_gaugeSubspace {m k n : ℕ} {α : Matrix (Fin k) (Fin n) ℝ}
    {Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ}
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0) {τ : ℝ} (hτ : 0 ≤ τ)
    (hphys : ∀ v ∈ piSubspace α, v ≠ 0 → τ * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2)
    {D : Matrix.FullSVD m k} (hD : D.IsFullSVD Ytilde)
    {v : EuclideanSpace ℝ (Fin k)} {j : Fin k}
    (hgram : (Ytildeᵀ * Ytilde).toEuclideanLin v = (fullSingularValue D j ^ 2) • v)
    (hle : fullSingularValue D j ≤ Real.sqrt τ) :
    v ∈ gaugeSubspace α := by
  let p : EuclideanSpace ℝ (Fin k) := (piSubspace α).starProjection v
  let g : EuclideanSpace ℝ (Fin k) := (piSubspace α)ᗮ.starProjection v
  have hp : p ∈ piSubspace α := Submodule.starProjection_apply_mem _ _
  have hg_orth : g ∈ (piSubspace α)ᗮ := Submodule.starProjection_apply_mem _ _
  have hg : g ∈ gaugeSubspace α := by rwa [gaugeSubspace_eq_orthogonal_piSubspace]
  have hpg : p + g = v := Submodule.starProjection_add_starProjection_orthogonal v
  have hperp : ⟪p, g⟫ = 0 := (Submodule.mem_orthogonal (piSubspace α) g).mp hg_orth p hp
  have hpy := decomp_pythagoras_of_orth hdecomp hker_rows hcol_rows horth p g hp hg
  have hlhs : ⟪p, (Ytildeᵀ * Ytilde).toEuclideanLin v⟫ = fullSingularValue D j ^ 2 * ‖p‖ ^ 2 := by
    rw [hgram, inner_smul_right, ← hpg, inner_add_right, hperp, add_zero,
      real_inner_self_eq_norm_sq]
  have hlin_p : Ytilde.toEuclideanLin p = Y_ker.toEuclideanLin p := by
    rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, hpy.2.1, add_zero]
  have hlin_pg :
      Ytilde.toEuclideanLin (p + g) = Y_ker.toEuclideanLin p + Y_col.toEuclideanLin g := by
    rw [hdecomp, map_add Matrix.toEuclideanLin, LinearMap.add_apply, map_add, map_add, hpy.1,
      hpy.2.1, add_zero, zero_add]
  have hrhs : ⟪p, (Ytildeᵀ * Ytilde).toEuclideanLin v⟫ = ‖Y_ker.toEuclideanLin p‖ ^ 2 := by
    rw [inner_toEuclideanLin_mul_self, ← hpg, hlin_p, hlin_pg, inner_add_right, hpy.2.2.1,
      add_zero, real_inner_self_eq_norm_sq]
  have hsq_le : fullSingularValue D j ^ 2 ≤ τ := by
    calc fullSingularValue D j ^ 2 ≤ Real.sqrt τ ^ 2 :=
          pow_le_pow_left₀ (fullSingularValue_nonneg hD j) hle 2
      _ = τ := Real.sq_sqrt hτ
  have hp0 : p = 0 := by
    by_contra hne
    have hlt := hphys p hp hne
    have hbound : ‖Y_ker.toEuclideanLin p‖ ^ 2 ≤ τ * ‖p‖ ^ 2 := by
      rw [← hrhs, hlhs]
      exact mul_le_mul_of_nonneg_right hsq_le (sq_nonneg _)
    exact absurd (lt_of_lt_of_le hlt hbound) (lt_irrefl _)
  rw [← hpg, hp0, zero_add]
  exact hg

/-- Threshold form of idealised PCA subspace recovery: given a physical/gauge orthogonal
decomposition `Ytilde = Y_ker + Y_col` with spectral threshold `τ ≥ 0`, every full SVD of
`Ytilde` separates the leading `k - n` physical singular values strictly above `√τ` from the
trailing `n` gauge singular values at most `√τ`, and recovers `piSubspace α` and `gaugeSubspace α`
as the respective right singular subspaces. -/
theorem pca_recovers_piSubspace_threshold (α : Matrix (Fin k) (Fin n) ℝ) (hrank : α.rank = n)
    (Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ)
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0)
    (τ : ℝ) (hτ : 0 ≤ τ)
    (hphys : ∀ v ∈ piSubspace α, v ≠ 0 → τ * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2)
    (hgauge : ∀ w ∈ gaugeSubspace α, ‖Y_col.toEuclideanLin w‖ ^ 2 ≤ τ * ‖w‖ ^ 2)
    (D : Matrix.FullSVD m k) (hD : D.IsFullSVD Ytilde) :
    (∀ i : Fin k, i.1 < k - n → Real.sqrt τ < fullSingularValue D i) ∧
      (∀ j : Fin k, k - n ≤ j.1 → fullSingularValue D j ≤ Real.sqrt τ) ∧
      (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        piSubspace α ∧
      (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        gaugeSubspace α := by
  rcases (Matrix.FullSVD.isFullSVD_iff D Ytilde).mp hD with ⟨_, hV, _, _, _⟩
  have hnk : n ≤ k := by simpa only [hrank, Fintype.card_fin] using α.rank_le_card_height
  have hdim_pi : Module.finrank ℝ (piSubspace α) = k - n := finrank_piSubspace_of_fullRank hrank
  have hdim_ga : Module.finrank ℝ (gaugeSubspace α) = n := finrank_gaugeSubspace_of_fullRank hrank
  let V1 := rightSingularBlockFirst D (k - n) (Nat.sub_le k n)
  let V2 := rightSingularBlockLast D (k - n) (Nat.sub_le k n)
  have hV1_orth : V1.IsOrthonormalCols :=
    rightSingularBlockFirst_isOrthonormalCols D hV (k - n) (Nat.sub_le k n)
  have hV2_orth : V2.IsOrthonormalCols :=
    rightSingularBlockLast_isOrthonormalCols D hV (k - n) (Nat.sub_le k n)
  by_cases hk : 0 < k
  · let _ : Nonempty (Fin k) := ⟨⟨0, hk⟩⟩
    let v : Fin k → EuclideanSpace ℝ (Fin k) := fun j ↦ WithLp.toLp 2 (fun i ↦ D.V i j)
    have hv_orth : Orthonormal ℝ v := colVec_orthonormal_of_mem_orthogonalGroup D hV
    let b0 := basisOfOrthonormalOfCardEqFinrank hv_orth (by simp)
    have hb0 : ∀ j, b0 j = v j := fun j ↦ by simp [b0]
    let b : OrthonormalBasis (Fin k) ℝ (EuclideanSpace ℝ (Fin k)) :=
      b0.toOrthonormalBasis (by rw [show (⇑b0) = v from funext hb0]; exact hv_orth)
    have hb_apply : ∀ j, b j = v j := fun j ↦ by simp [b, hb0]
    have hgram_v : ∀ l : Fin k,
        (Ytildeᵀ * Ytilde).toEuclideanLin (v l) = (fullSingularValue D l ^ 2) • v l := by
      intro l
      ext i
      have hmv := congrFun (transpose_mul_self_mulVec_col_V_full hD l) i
      simpa only [v, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
        WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul] using hmv
    have hnorm_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k),
        ‖x‖ ^ 2 = ∑ l : Fin k, ⟪v l, x⟫ ^ 2 := by
      intro x
      have hx := b.sum_sq_norm_inner_right x
      simpa only [hb_apply, Real.norm_eq_abs, sq_abs] using hx.symm
    have hY_sq_expand : ∀ x : EuclideanSpace ℝ (Fin k),
        ‖Ytilde.toEuclideanLin x‖ ^ 2 =
          ∑ l : Fin k, ⟪v l, x⟫ ^ 2 * fullSingularValue D l ^ 2 := by
      intro x
      rw [norm_sq_toEuclideanLin_eq_inner]
      have hx_sum : x = ∑ l : Fin k, ⟪v l, x⟫ • v l := by
        simpa only [hb_apply] using (b.sum_repr' x).symm
      conv_lhs => rhs; rw [hx_sum]
      rw [map_sum]
      simp_rw [map_smul, hgram_v, smul_smul, inner_sum, inner_smul_right,
        real_inner_comm x (v _)]
      refine Finset.sum_congr rfl fun l _ ↦ ?_
      ring
    have hlow : ∀ i : Fin k, i.1 < k - n → Real.sqrt τ < fullSingularValue D i := fun i hi ↦
      pca_singval_lower_bound α hrank Ytilde Y_ker Y_col hdecomp hker_rows hcol_rows horth τ hτ
        hphys D hD hv_orth hnorm_sq_expand hY_sq_expand i hi
    have hup : ∀ j : Fin k, k - n ≤ j.1 → fullSingularValue D j ≤ Real.sqrt τ := fun j hj ↦
      pca_singval_upper_bound α hrank Ytilde Y_ker Y_col hdecomp hker_rows hcol_rows horth τ
        hgauge D hD hv_orth hnorm_sq_expand hY_sq_expand j hj
    have hV_pi : ∀ i : Fin k, i.1 < k - n → v i ∈ piSubspace α := fun i hi ↦
      pca_eigenvector_mem_piSubspace hdecomp hker_rows hcol_rows horth hτ hgauge (hgram_v i)
        (hlow i hi)
    have hV_ga : ∀ j : Fin k, k - n ≤ j.1 → v j ∈ gaugeSubspace α := fun j hj ↦
      pca_eigenvector_mem_gaugeSubspace hdecomp hker_rows hcol_rows horth hτ hphys hD (hgram_v j)
        (hup j hj)
    have hV1_range : LinearMap.range V1.toEuclideanLin = piSubspace α := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨x, rfl⟩
        have hx : V1.toEuclideanLin x =
            ∑ a : Fin (k - n), x a • v (Fin.castLE (Nat.sub_le k n) a) := by
          ext i
          simp only [V1, v, toEuclideanLin_apply_coord, rightSingularBlockFirst_apply,
            euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun a _ ↦ mul_comm _ _
        rw [hx]
        exact Submodule.sum_mem _ fun a _ ↦ Submodule.smul_mem _ _ (hV_pi _ a.2)
      · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hV1_orth.rank_eq, hdim_pi]
    have hV2_range : LinearMap.range V2.toEuclideanLin = gaugeSubspace α := by
      refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
      · rintro _ ⟨x, rfl⟩
        have hx : V2.toEuclideanLin x =
            ∑ b : Fin (k - (k - n)), x b • v ⟨(k - n) + b.1, lt_tsub_iff_left.mp b.2⟩ := by
          ext i
          simp only [V2, v, toEuclideanLin_apply_coord, rightSingularBlockLast_apply,
            euclideanSpace_sum_apply, PiLp.smul_apply, smul_eq_mul]
          refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
        rw [hx]
        exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hV_ga _ (Nat.le_add_right _ _))
      · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hV2_orth.rank_eq, hdim_ga]
        omega
    exact ⟨hlow, hup, hV1_orth, hV1_range, hV2_orth, hV2_range⟩
  · have hk0 : k = 0 := Nat.eq_zero_of_not_pos hk
    subst hk0
    refine ⟨fun i ↦ Fin.elim0 i, fun j ↦ Fin.elim0 j, hV1_orth, ?_, hV2_orth, ?_⟩ <;>
      · ext x
        have hx0 : x = 0 := Subsingleton.elim x 0
        subst hx0
        simp

/-- Repaired idealised PCA subspace recovery: under orthogonal physical/gauge covariance
(`Y_kerᵀ * Y_col = 0`) and spectral dominance of `Y_ker` on `piSubspace α` over `Y_col` on
`gaugeSubspace α`, every full SVD of `Ytilde = Y_ker + Y_col` exhibits a strict singular-value
gap between index `k - n - 1` and `k - n`, with the first `k - n` right singular vectors
spanning `piSubspace α` and the last `n` spanning `gaugeSubspace α`. -/
theorem pca_recovers_piSubspace (α : Matrix (Fin k) (Fin n) ℝ) (hrank : α.rank = n)
    (Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ)
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0)
    (hsep : ∃ τ : ℝ, 0 ≤ τ ∧
      (∀ v ∈ piSubspace α, v ≠ 0 → τ * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2) ∧
      (∀ w ∈ gaugeSubspace α, ‖Y_col.toEuclideanLin w‖ ^ 2 ≤ τ * ‖w‖ ^ 2))
    (D : Matrix.FullSVD m k) (hD : D.IsFullSVD Ytilde) :
    (∀ i j : Fin k, i.1 < k - n → k - n ≤ j.1 →
        fullSingularValue D j < fullSingularValue D i) ∧
      (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        piSubspace α ∧
      (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        gaugeSubspace α := by
  obtain ⟨τ, hτ, hphys, hgauge⟩ := hsep
  obtain ⟨hlow, hup, hV1_orth, hV1_range, hV2_orth, hV2_range⟩ :=
    pca_recovers_piSubspace_threshold α hrank Ytilde Y_ker Y_col hdecomp hker_rows hcol_rows
      horth τ hτ hphys hgauge D hD
  exact ⟨fun i j hi hj ↦ lt_of_le_of_lt (hup j hj) (hlow i hi),
    hV1_orth, hV1_range, hV2_orth, hV2_range⟩

/-- Isotropic-gauge specialization of idealised PCA subspace recovery: when `Y_col` acts as an
exact scaling of magnitude `γ ≥ 0` on `gaugeSubspace α` and `Y_ker` strictly exceeds `γ` on
nonzero vectors of `piSubspace α`, every full SVD separates gauge singular values (`≤ γ`) below
physical singular values (`> γ`) and recovers `piSubspace α` and `gaugeSubspace α`. -/
theorem pca_recovers_piSubspace_isotropic (α : Matrix (Fin k) (Fin n) ℝ) (hrank : α.rank = n)
    (Ytilde Y_ker Y_col : Matrix (Fin m) (Fin k) ℝ)
    (hdecomp : Ytilde = Y_ker + Y_col)
    (hker_rows : ∀ i, rowVec Y_ker i ∈ piSubspace α)
    (hcol_rows : ∀ i, rowVec Y_col i ∈ gaugeSubspace α)
    (horth : Y_kerᵀ * Y_col = 0)
    (γ : ℝ) (hγ : 0 ≤ γ)
    (hphys : ∀ v ∈ piSubspace α, v ≠ 0 → γ ^ 2 * ‖v‖ ^ 2 < ‖Y_ker.toEuclideanLin v‖ ^ 2)
    (hiso : ∀ w ∈ gaugeSubspace α, ‖Y_col.toEuclideanLin w‖ ^ 2 = γ ^ 2 * ‖w‖ ^ 2)
    (D : Matrix.FullSVD m k) (hD : D.IsFullSVD Ytilde) :
    (∀ i : Fin k, i.1 < k - n → γ < fullSingularValue D i) ∧
      (∀ j : Fin k, k - n ≤ j.1 → fullSingularValue D j ≤ γ) ∧
      (∀ i j : Fin k, i.1 < k - n → k - n ≤ j.1 →
        fullSingularValue D j < fullSingularValue D i) ∧
      (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockFirst D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        piSubspace α ∧
      (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).IsOrthonormalCols ∧
      LinearMap.range (rightSingularBlockLast D (k - n) (Nat.sub_le k n)).toEuclideanLin =
        gaugeSubspace α := by
  obtain ⟨hlow, hup, hV1_orth, hV1_range, hV2_orth, hV2_range⟩ :=
    pca_recovers_piSubspace_threshold α hrank Ytilde Y_ker Y_col hdecomp hker_rows hcol_rows
      horth (γ ^ 2) (sq_nonneg γ) hphys (fun w hw ↦ (hiso w hw).le) D hD
  rw [Real.sqrt_sq hγ] at hlow hup
  exact ⟨hlow, hup, fun i j hi hj ↦ lt_of_le_of_lt (hup j hj) (hlow i hi),
    hV1_orth, hV1_range, hV2_orth, hV2_range⟩

end IdealizedPCA

section WithinClusterSVD

variable {m k n : ℕ}

/-- Assemble an `m × r` matrix whose `i`-th row is `g i : EuclideanSpace ℝ (Fin r)`. -/
def rowsMatrix {r : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin r)) : Matrix (Fin m) (Fin r) ℝ :=
  Matrix.of fun i j ↦ g i j

theorem rowsMatrix_def {r : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin r)) :
    rowsMatrix g = Matrix.of fun i j ↦ g i j := by rfl

@[simp]
theorem rowsMatrix_apply {r : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin r)) (i : Fin m) (j : Fin r) :
    rowsMatrix g i j = g i j := by rfl

/-- Extracting row `i` of `rowsMatrix g` recovers `g i`. -/
theorem rowVec_rowsMatrix {r : ℕ} (g : Fin m → EuclideanSpace ℝ (Fin r)) (i : Fin m) :
    rowVec (rowsMatrix g) i = g i := by
  ext j
  simp only [rowVec_apply, rowsMatrix_apply]

/-- Number of observations in cluster `c` under cluster assignment `label : Fin m → C`. -/
def clusterSize {C : Type*} [DecidableEq C] (label : Fin m → C) (c : C) : ℕ :=
  (Finset.univ.filter fun i ↦ label i = c).card

theorem clusterSize_def {C : Type*} [DecidableEq C] (label : Fin m → C) :
    clusterSize label = fun c ↦ (Finset.univ.filter fun i ↦ label i = c).card := by rfl

@[simp]
theorem clusterSize_apply {C : Type*} [DecidableEq C] (label : Fin m → C) (c : C) :
    clusterSize label c = (Finset.univ.filter fun i ↦ label i = c).card := by rfl

/-- Empirical mean log-state vector of cluster `c` (returning `0` when the cluster is empty). -/
noncomputable def clusterMean {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (c : C) : EuclideanSpace ℝ (Fin k) :=
  (clusterSize label c : ℝ)⁻¹ •
    ∑ i ∈ Finset.univ.filter (fun i ↦ label i = c), rowVec Y i

theorem clusterMean_def {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (c : C) :
    clusterMean Y label c = (clusterSize label c : ℝ)⁻¹ •
      ∑ i ∈ Finset.univ.filter (fun i ↦ label i = c), rowVec Y i := by rfl

@[simp]
theorem clusterMean_apply {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (c : C) (j : Fin k) :
    clusterMean Y label c j = (clusterSize label c : ℝ)⁻¹ *
      ∑ i ∈ Finset.univ.filter (fun i ↦ label i = c), Y i j := by
  simp only [clusterMean_def, PiLp.smul_apply, smul_eq_mul, euclideanSpace_sum_apply, rowVec_apply]

/-- Within-cluster deviation matrix `ΔY` whose `i`-th row is `rowVec Y i - clusterMean Y label
(label i)`. -/
noncomputable def withinClusterDev {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) : Matrix (Fin m) (Fin k) ℝ :=
  Matrix.of fun i j ↦ Y i j - clusterMean Y label (label i) j

theorem withinClusterDev_def {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) :
    withinClusterDev Y label = Matrix.of fun i j ↦ Y i j - clusterMean Y label (label i) j := by
  rfl

@[simp]
theorem withinClusterDev_apply {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (i : Fin m) (j : Fin k) :
    withinClusterDev Y label i j = Y i j - clusterMean Y label (label i) j := by rfl

/-- The rows of `withinClusterDev Y label` sum to `0` over every cluster. -/
theorem withinClusterDev_sum_eq_zero {C : Type*} [DecidableEq C] (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (c : C) :
    ∑ i ∈ Finset.univ.filter (fun i ↦ label i = c), withinClusterDev Y label i = 0 := by
  let s := Finset.univ.filter (fun i ↦ label i = c)
  ext j
  change (∑ i ∈ s, fun j' ↦ withinClusterDev Y label i j') j = 0
  rw [Finset.sum_apply]
  have hsub :
      ∑ i ∈ s, withinClusterDev Y label i j =
        ∑ i ∈ s, (Y i j - clusterMean Y label c j) := by
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hlab : label i = c := (Finset.mem_filter.mp hi).2
    rw [withinClusterDev_apply, hlab]
  rw [hsub, Finset.sum_sub_distrib, Finset.sum_const, nsmul_eq_mul]
  by_cases hs : s.card = 0
  · simp [Finset.card_eq_zero.mp hs]
  · have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hs
    rw [clusterMean_apply]
    change ∑ i ∈ s, Y i j - (s.card : ℝ) * ((s.card : ℝ)⁻¹ * ∑ i ∈ s, Y i j) = 0
    rw [← mul_assoc, mul_inv_cancel₀ hs_ne, one_mul, sub_self]

/-- Any `M × n` matrix (`0 < M`) whose rows sum to `0` has rank at most `M - 1`, explaining the
minimum cluster size `M ≥ n + 1` required to excite all `n` gauge directions. -/
theorem rank_le_card_sub_one_of_sum_rows_eq_zero {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin n) ℝ} (hsum : ∑ j : Fin M, G j = 0) :
    G.rank ≤ M - 1 := by
  let v₀ : Fin M → ℝ := fun _ ↦ 1
  have hv₀_ne : v₀ ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hM⟩
    simp [v₀] at h0
  have hv₀_ker : v₀ ∈ LinearMap.ker Gᵀ.mulVecLin := by
    rw [LinearMap.mem_ker]
    ext l
    simp only [Matrix.mulVecLin_apply, Matrix.mulVec, dotProduct, Matrix.transpose_apply, v₀,
      mul_one, Pi.zero_apply]
    have hl := congrFun hsum l
    change (∑ j : Fin M, fun l' ↦ G j l') l = 0 at hl
    rw [Finset.sum_apply] at hl
    exact hl
  have hker_ne : LinearMap.ker Gᵀ.mulVecLin ≠ ⊥ := by
    intro h
    rw [h, Submodule.mem_bot] at hv₀_ker
    exact hv₀_ne hv₀_ker
  have hker_pos : 0 < Module.finrank ℝ (LinearMap.ker Gᵀ.mulVecLin) :=
    Nat.pos_of_ne_zero fun h0 ↦ hker_ne (Submodule.finrank_eq_zero.mp h0)
  have hrn := LinearMap.finrank_range_add_finrank_ker Gᵀ.mulVecLin
  rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hrn
  have hGt_rank : Gᵀ.rank = Module.finrank ℝ (LinearMap.range Gᵀ.mulVecLin) := rfl
  rw [← Matrix.rank_transpose G, hGt_rank]
  omega

/-- Full column rank `n` for a zero-row-sum matrix `G : Matrix (Fin M) (Fin n) ℝ` (`0 < M`)
requires `n + 1 ≤ M` observations. -/
theorem succ_le_of_rank_eq_of_sum_rows_eq_zero {M : ℕ} (hM : 0 < M)
    {G : Matrix (Fin M) (Fin n) ℝ} (hsum : ∑ j : Fin M, G j = 0) (hrank : G.rank = n) :
    n + 1 ≤ M := by
  have h := rank_le_card_sub_one_of_sum_rows_eq_zero hM hsum
  omega

/-- Within-cluster factorization `ΔY = ΔG * αᵀ`: when rows within each cluster differ only by
gauge displacements `α (g i)` from a cluster baseline `y₀ (label i)`, the within-cluster deviations
of `Y` equal `(withinClusterDev (rowsMatrix g) label) * αᵀ`. -/
theorem withinClusterDev_eq_mul_transpose {C : Type*} [DecidableEq C]
    (α : Matrix (Fin k) (Fin n) ℝ) (Y : Matrix (Fin m) (Fin k) ℝ) (label : Fin m → C)
    (y₀ : C → EuclideanSpace ℝ (Fin k)) (g : Fin m → EuclideanSpace ℝ (Fin n))
    (hY : ∀ i : Fin m, rowVec Y i = y₀ (label i) + α.toEuclideanLin (g i)) :
    withinClusterDev Y label = withinClusterDev (rowsMatrix g) label * αᵀ := by
  ext i j
  let c := label i
  let s := Finset.univ.filter (fun r ↦ label r = c)
  have hi_mem : i ∈ s := Finset.mem_filter.mpr ⟨Finset.mem_univ i, rfl⟩
  have hs_ne : (s.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr ⟨i, hi_mem⟩).ne'
  have hmean :
      clusterMean Y label c = y₀ c + α.toEuclideanLin (clusterMean (rowsMatrix g) label c) := by
    rw [clusterMean_def]
    have hsum : ∑ r ∈ s, rowVec Y r =
        s.card • y₀ c + α.toEuclideanLin (∑ r ∈ s, rowVec (rowsMatrix g) r) := by
      have hr : ∑ r ∈ s, rowVec Y r = ∑ r ∈ s, (y₀ c + α.toEuclideanLin (g r)) := by
        refine Finset.sum_congr rfl fun r hr_mem ↦ ?_
        rw [hY r, (Finset.mem_filter.mp hr_mem).2]
      rw [hr, Finset.sum_add_distrib, Finset.sum_const, map_sum]
      congr 1
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [rowVec_rowsMatrix]
    change (s.card : ℝ)⁻¹ • ∑ r ∈ s, rowVec Y r = _
    rw [hsum, smul_add, ← Nat.cast_smul_eq_nsmul ℝ s.card (y₀ c), smul_smul,
      inv_mul_cancel₀ hs_ne, one_smul, ← map_smul, clusterMean_def]
    simp only [clusterSize_apply]
    rfl
  have hrow : rowVec (withinClusterDev Y label) i =
      α.toEuclideanLin (rowVec (withinClusterDev (rowsMatrix g) label) i) := by
    have hrowY : rowVec (withinClusterDev Y label) i = rowVec Y i - clusterMean Y label c := by
      ext l
      simp [rowVec_apply, withinClusterDev_apply, c]
    have hrowG : rowVec (withinClusterDev (rowsMatrix g) label) i =
        g i - clusterMean (rowsMatrix g) label c := by
      ext l
      simp [rowVec_apply, withinClusterDev_apply, rowsMatrix_apply, c]
    rw [hrowY, hY i, hmean, hrowG, map_sub]
    abel
  have hj_lhs := congrArg (fun v : EuclideanSpace ℝ (Fin k) ↦ v j) hrow
  simp only [rowVec_apply, toEuclideanLin_apply_coord] at hj_lhs
  rw [hj_lhs, Matrix.mul_apply]
  refine Finset.sum_congr rfl fun l _ ↦ ?_
  rw [Matrix.transpose_apply, mul_comm]

/-- Gauge variation predicate: a clustered log-data matrix `Y` has gauge variation under exponent
matrix `α` if every cluster has at least `n + 1` observations, rows within each cluster differ
solely by displacements in `gaugeSubspace α`, and the resulting within-cluster gauge increment
matrix `ΔG` has full column rank `n`. -/
def HasGaugeVariation {C : Type*} [DecidableEq C] (α : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) (label : Fin m → C) : Prop :=
  (∀ c : C, n + 1 ≤ clusterSize label c) ∧
    ∃ (y₀ : C → EuclideanSpace ℝ (Fin k)) (g : Fin m → EuclideanSpace ℝ (Fin n)),
      (∀ i : Fin m, rowVec Y i = y₀ (label i) + α.toEuclideanLin (g i)) ∧
        (withinClusterDev (rowsMatrix g) label).rank = n

theorem hasGaugeVariation_def {C : Type*} [DecidableEq C] (α : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) (label : Fin m → C) :
    HasGaugeVariation α Y label ↔
      (∀ c : C, n + 1 ≤ clusterSize label c) ∧
        ∃ (y₀ : C → EuclideanSpace ℝ (Fin k)) (g : Fin m → EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin m, rowVec Y i = y₀ (label i) + α.toEuclideanLin (g i)) ∧
            (withinClusterDev (rowsMatrix g) label).rank = n := by rfl

@[simp]
theorem hasGaugeVariation_iff {C : Type*} [DecidableEq C] (α : Matrix (Fin k) (Fin n) ℝ)
    (Y : Matrix (Fin m) (Fin k) ℝ) (label : Fin m → C) :
    HasGaugeVariation α Y label ↔
      (∀ c : C, n + 1 ≤ clusterSize label c) ∧
        ∃ (y₀ : C → EuclideanSpace ℝ (Fin k)) (g : Fin m → EuclideanSpace ℝ (Fin n)),
          (∀ i : Fin m, rowVec Y i = y₀ (label i) + α.toEuclideanLin (g i)) ∧
            (withinClusterDev (rowsMatrix g) label).rank = n := by rfl

/-- Exact recovery by within-cluster SVD: if `α` and `ΔG` both have full column rank `n` and
`ΔY = ΔG * αᵀ`, then `ΔY` has rank `n`, `ker ΔY = piSubspace α`, `range ΔYᵀ = gaugeSubspace α`,
and for every full SVD `D` of `ΔY`, the last `k - n` singular values vanish identically while the
first `n` and last `k - n` right singular vectors form orthonormal bases of `gaugeSubspace α` and
`piSubspace α`, recovering the orthogonal projector onto `piSubspace α`. -/
theorem withinClusterSVD_exact_recovery (α : Matrix (Fin k) (Fin n) ℝ) (hrankα : α.rank = n)
    (ΔG : Matrix (Fin m) (Fin n) ℝ) (hrankG : ΔG.rank = n)
    (ΔY : Matrix (Fin m) (Fin k) ℝ) (hΔY : ΔY = ΔG * αᵀ) :
    ΔY.rank = n ∧
      LinearMap.ker ΔY.toEuclideanLin = piSubspace α ∧
      LinearMap.range ΔYᵀ.toEuclideanLin = gaugeSubspace α ∧
      ∀ D : Matrix.FullSVD m k, D.IsFullSVD ΔY →
        (∀ j : Fin k, j.1 < n → 0 < fullSingularValue D j) ∧
        (∀ j : Fin k, n ≤ j.1 → fullSingularValue D j = 0) ∧
        (∀ i : Fin (min m k), n ≤ i.1 → D.s i = 0) ∧
        (∀ r : ℕ, n ≤ r → ΔY.singularValue r = 0) ∧
        (rightSingularBlockFirst D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).IsOrthonormalCols ∧
        LinearMap.range (rightSingularBlockFirst D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).toEuclideanLin = gaugeSubspace α ∧
        (rightSingularBlockLast D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).IsOrthonormalCols ∧
        LinearMap.range (rightSingularBlockLast D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).toEuclideanLin = piSubspace α ∧
        LinearMap.toContinuousLinearMap
            ((rightSingularBlockLast D n
              (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)) *
              (rightSingularBlockLast D n
                (by simpa only [hrankα, Fintype.card_fin] using
                  α.rank_le_card_height))ᵀ).toEuclideanLin =
          (piSubspace α).starProjection := by
  have hnk : n ≤ k := by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height
  have hΔG_inj : Function.Injective ΔG.toEuclideanLin :=
    injective_toEuclideanLin_of_rank_eq ΔG hrankG
  have hΔGt_surj : LinearMap.range ΔGᵀ.toEuclideanLin = ⊤ :=
    range_eq_top_of_rank_eq_finrank_codomain ΔGᵀ (by rwa [Matrix.rank_transpose])
  have hker : LinearMap.ker ΔY.toEuclideanLin = piSubspace α := by
    have hcomp : ΔY.toEuclideanLin = ΔG.toEuclideanLin.comp αᵀ.toEuclideanLin :=
      LinearMap.ext fun x ↦ by rw [hΔY, mul_toEuclideanLin, LinearMap.comp_apply]
    rw [hcomp, LinearMap.ker_comp, LinearMap.ker_eq_bot.mpr hΔG_inj, Submodule.comap_bot,
      piSubspace_def]
  have hrange : LinearMap.range ΔYᵀ.toEuclideanLin = gaugeSubspace α := by
    have hcomp : ΔYᵀ.toEuclideanLin = α.toEuclideanLin.comp ΔGᵀ.toEuclideanLin :=
      LinearMap.ext fun x ↦ by
        rw [hΔY, Matrix.transpose_mul, Matrix.transpose_transpose, mul_toEuclideanLin,
          LinearMap.comp_apply]
    rw [hcomp, LinearMap.range_comp, hΔGt_surj, Submodule.map_top, gaugeSubspace_def]
  have hrankΔY : ΔY.rank = n := by
    rw [← Matrix.rank_transpose ΔY, Matrix.rank_eq_finrank_range_toEuclideanLin, hrange,
      finrank_gaugeSubspace_of_fullRank hrankα]
  refine ⟨hrankΔY, hker, hrange, fun D hD ↦ ?_⟩
  rcases (Matrix.FullSVD.isFullSVD_iff D ΔY).mp hD with ⟨_, hV, _, _, _⟩
  have hpos : ∀ j : Fin k, j.1 < n → 0 < fullSingularValue D j := fun j hj ↦
    (fullSingularValue_pos_iff hD j).mpr (hrankΔY ▸ hj)
  have hzero : ∀ j : Fin k, n ≤ j.1 → fullSingularValue D j = 0 := fun j hj ↦
    (fullSingularValue_eq_zero_iff hD j).mpr (hrankΔY ▸ hj)
  have hs_zero : ∀ i : Fin (min m k), n ≤ i.1 → D.s i = 0 := by
    intro i hi
    have hi_k : i.1 < k := lt_of_lt_of_le i.2 (min_le_right m k)
    have h0 := hzero ⟨i.1, hi_k⟩ hi
    rwa [fullSingularValue_apply, dite_eq_left i.2] at h0
  have hsv_zero : ∀ r : ℕ, n ≤ r → ΔY.singularValue r = 0 := fun r hr ↦
    (Matrix.singularValue_eq_zero_iff ΔY r).mpr (hrankΔY ▸ hr)
  let V_col := rightSingularBlockFirst D n hnk
  let V_ker := rightSingularBlockLast D n hnk
  have hVcol_orth : V_col.IsOrthonormalCols := rightSingularBlockFirst_isOrthonormalCols D hV n hnk
  have hVker_orth : V_ker.IsOrthonormalCols := rightSingularBlockLast_isOrthonormalCols D hV n hnk
  have hVker_range : LinearMap.range V_ker.toEuclideanLin = piSubspace α := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have hcol_mem : ∀ b : Fin (k - n),
          WithLp.toLp 2 (fun i ↦ V_ker i b) ∈ piSubspace α := by
        intro b
        let j : Fin k := ⟨n + b.1, lt_tsub_iff_left.mp b.2⟩
        let v_j : EuclideanSpace ℝ (Fin k) := WithLp.toLp 2 (fun i ↦ D.V i j)
        have hgram0 : (ΔYᵀ * ΔY).toEuclideanLin v_j = 0 := by
          ext l
          have hmv := congrFun (transpose_mul_self_mulVec_col_V_full hD j) l
          rw [hzero j (Nat.le_add_right n b.1), zero_pow (by decide), zero_smul] at hmv
          simpa only [v_j, Matrix.toEuclideanLin, Matrix.toLpLin_apply, WithLp.ofLp_toLp,
            Pi.zero_apply, PiLp.zero_apply] using hmv
        have hnorm0 : ‖ΔY.toEuclideanLin v_j‖ ^ 2 = 0 := by
          rw [norm_sq_toEuclideanLin_eq_inner, hgram0, inner_zero_right]
        have hker_mem : ΔY.toEuclideanLin v_j = 0 :=
          norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0)
        rw [← hker, LinearMap.mem_ker]
        exact hker_mem
      have hx : V_ker.toEuclideanLin x =
          ∑ b : Fin (k - n), x b • WithLp.toLp 2 (fun i ↦ V_ker i b) := by
        ext i
        simp only [toEuclideanLin_apply_coord, euclideanSpace_sum_apply, PiLp.smul_apply,
          smul_eq_mul]
        refine Finset.sum_congr rfl fun b _ ↦ mul_comm _ _
      rw [hx]
      exact Submodule.sum_mem _ fun b _ ↦ Submodule.smul_mem _ _ (hcol_mem b)
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hVker_orth.rank_eq,
        finrank_piSubspace_of_fullRank hrankα]
  have hVcol_range : LinearMap.range V_col.toEuclideanLin = gaugeSubspace α := by
    refine Submodule.eq_of_le_of_finrank_eq ?_ ?_
    · rintro _ ⟨x, rfl⟩
      have horth := rightSingularBlockFirst_transpose_mul_last D hV n hnk
      rw [gaugeSubspace_eq_orthogonal_piSubspace, ← hVker_range, Submodule.mem_orthogonal]
      rintro _ ⟨y, rfl⟩
      rw [inner_toEuclideanLin_eq_inner_transpose, ← mul_toEuclideanLin,
        show V_kerᵀ * V_col = 0 by
          simpa only [Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.transpose_zero] using
            congrArg Matrix.transpose horth,
        map_zero Matrix.toEuclideanLin, LinearMap.zero_apply, inner_zero_right]
    · rw [← Matrix.rank_eq_finrank_range_toEuclideanLin, hVcol_orth.rank_eq,
        finrank_gaugeSubspace_of_fullRank hrankα]
  have hproj :
      LinearMap.toContinuousLinearMap (V_ker * V_kerᵀ).toEuclideanLin =
        (piSubspace α).starProjection := by
    rw [toEuclideanLin_rightSingularBlockLast_mul_transpose_eq_starProjection D hV n hnk]
    exact starProjection_congr hVker_range
  exact ⟨hpos, hzero, hs_zero, hsv_zero, hVcol_orth, hVcol_range, hVker_orth, hVker_range, hproj⟩

/-- End-to-end exact recovery from gauge variation: combining `HasGaugeVariation`,
`withinClusterDev_eq_mul_transpose`, and `withinClusterSVD_exact_recovery` shows that the
within-cluster deviation matrix `ΔY = withinClusterDev Y label` of any dataset with gauge
variation has rank `n`, satisfies `ker ΔY = piSubspace α` and `range ΔYᵀ = gaugeSubspace α`, and
recovers `piSubspace α` and its orthogonal projector from every full SVD of `ΔY`. -/
theorem hasGaugeVariation_exact_recovery {C : Type*} [DecidableEq C]
    (α : Matrix (Fin k) (Fin n) ℝ) (hrankα : α.rank = n) (Y : Matrix (Fin m) (Fin k) ℝ)
    (label : Fin m → C) (hgv : HasGaugeVariation α Y label) :
    let ΔY := withinClusterDev Y label
    ΔY.rank = n ∧
      LinearMap.ker ΔY.toEuclideanLin = piSubspace α ∧
      LinearMap.range ΔYᵀ.toEuclideanLin = gaugeSubspace α ∧
      ∀ D : Matrix.FullSVD m k, D.IsFullSVD ΔY →
        (∀ j : Fin k, j.1 < n → 0 < fullSingularValue D j) ∧
        (∀ j : Fin k, n ≤ j.1 → fullSingularValue D j = 0) ∧
        (∀ i : Fin (min m k), n ≤ i.1 → D.s i = 0) ∧
        (∀ r : ℕ, n ≤ r → ΔY.singularValue r = 0) ∧
        (rightSingularBlockFirst D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).IsOrthonormalCols ∧
        LinearMap.range (rightSingularBlockFirst D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).toEuclideanLin = gaugeSubspace α ∧
        (rightSingularBlockLast D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).IsOrthonormalCols ∧
        LinearMap.range (rightSingularBlockLast D n
          (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)
        ).toEuclideanLin = piSubspace α ∧
        LinearMap.toContinuousLinearMap
            ((rightSingularBlockLast D n
              (by simpa only [hrankα, Fintype.card_fin] using α.rank_le_card_height)) *
              (rightSingularBlockLast D n
                (by simpa only [hrankα, Fintype.card_fin] using
                  α.rank_le_card_height))ᵀ).toEuclideanLin =
          (piSubspace α).starProjection := by
  obtain ⟨_, y₀, g, hY, hrankG⟩ := (hasGaugeVariation_iff α Y label).mp hgv
  exact withinClusterSVD_exact_recovery α hrankα (withinClusterDev (rowsMatrix g) label) hrankG
    (withinClusterDev Y label) (withinClusterDev_eq_mul_transpose α Y label y₀ g hY)

end WithinClusterSVD

end Papers.arxiv_2606_16737

end
