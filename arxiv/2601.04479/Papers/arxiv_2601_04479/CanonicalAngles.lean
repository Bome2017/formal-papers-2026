module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, "Approximations of extremal
   eigenspace and orthonormal polar factor", arXiv:2601.04479, https://arxiv.org/abs/2601.04479,
   DOI: https://doi.org/10.1016/j.laa.2026.01.021. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.StiefelPrincipalAngles
public import PaperLib.Analysis.Matrix.UnitaryStiefel
public import PaperLib.Topology.Grassmannian.ChordalMetric

import TauCeti.Analysis.Matrix.SingularValues

/-!
# Complex Stiefel Manifolds, Canonical Angles, and Grassmannian Metrics

Formalization of Sections 1 and 2 (`lines 282–344`) of Ren-Cang Li,
*Approximations of Extremal Eigenspace and Orthonormal Polar Factor*, `arXiv:2601.04479`
(`extreme2arXiv.tex`), built directly on the canonical
carriers `Matrix.IsUnitaryCols`, `TauCeti.finiteGrassmannian`,
`TauCeti.finiteGrassmannian.WithGap`, and `TauCeti.finiteGrassmannian.WithChordal`.

## Main declarations

- **Section 1 Frobenius trace & Stiefel cross-Gram singular-value bounds**:
  `Papers.arxiv_2601_04479.matrixFrobNorm_eq_sqrt_re_trace`,
  `Papers.arxiv_2601_04479.trace_conjTranspose_mul_self_eq_ofReal_matrixFrobNorm_sq`,
  `Papers.arxiv_2601_04479.arccos_singularValues_conjTranspose_mul_mem_Icc`,
  `Papers.arxiv_2601_04479.antitone_arccos_singularValues_rev`.
- **Section 2 canonical-angle diagonal matrices**:
  `Papers.arxiv_2601_04479.principalAngleDiag_self`,
  `Papers.arxiv_2601_04479.principalAngleDiag_comm`,
  `Papers.arxiv_2601_04479.sinPrincipalAngleDiag_comm`,
  `Papers.arxiv_2601_04479.re_principalAngleDiag_diag_mem_Icc`,
  `Papers.arxiv_2601_04479.antitone_re_principalAngleDiag_diag`,
  `Papers.arxiv_2601_04479.complex_sinPrincipalAngleDiag_eq_diagonal_sin`.
- **Orthonormal-column Stiefel bridges & unitary angle invariance**:
  `Papers.arxiv_2601_04479.toEuclidean_ofOrthonormalCols_eq_range`,
  `Papers.arxiv_2601_04479.exists_ofOrthonormalCols_eq`,
  `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols`,
  `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols_mem_Icc`,
  `Papers.arxiv_2601_04479.antitone_principalAngles_ofOrthonormalCols`,
  `Papers.arxiv_2601_04479.principalAngles_mapLinearIsometryEquiv_unitary`,
  `Papers.arxiv_2601_04479.principalAngleDiag_mapLinearIsometryEquiv_unitary`,
  `Papers.arxiv_2601_04479.sinPrincipalAngleDiag_mapLinearIsometryEquiv_unitary`.
- **Spectral (`dist_2` / `WithGap`) and Frobenius (`dist_F` / `WithChordal`) Grassmannian bridges**:
  `Papers.arxiv_2601_04479.gapDist_eq_l2_opNorm_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.gapDist_eq_sin_principalAngles_zero`,
  `Papers.arxiv_2601_04479.dist_withGap_eq_l2_opNorm_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.dist_withGap_mapLinearIsometryEquiv_unitary`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_apply`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_symm_apply`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_one`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_mul`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_mul_apply`,
  `Papers.arxiv_2601_04479.chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.chordalDist_eq_sqrt_sum_sin_principalAngles_sq`,
  `Papers.arxiv_2601_04479.matrixFrobNorm_proj_sub_ofOrthonormalCols`,
  `Papers.arxiv_2601_04479.frobenius_starProjectionMap_sub`,
  `Papers.arxiv_2601_04479.dist_withChordal_eq_matrixFrobNorm_sinPrincipalAngleDiag`,
  `Papers.arxiv_2601_04479.dist_withChordal_mapLinearIsometryEquiv_unitary`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_apply`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_symm_apply`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_one`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_mul`,
  `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_mul_apply`,
  `Papers.arxiv_2601_04479.dist_withGap_le_dist_withChordal_le_sqrt_mul`.
- **Concrete complex Grassmannian witnesses & Section 2 index-reversal disproof**:
  `Papers.arxiv_2601_04479.exists_nontrivial_witness_three_two`,
  `Papers.arxiv_2601_04479.exists_strict_gapDist_lt_chordalDist_four_two`,
  `Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues`.

## Source correspondence

Coverage of `extreme2arXiv.tex`, Sections 1 and 2 (`lines 282–344`):
- Section 1 (`lines 282–316`, Eq. (1.1)):
  - Complex Stiefel manifold `St(k, n)` (Eq. (1.1), lines 297–302): canonical
    `Matrix.IsUnitaryCols` on `Matrix (Fin n) (Fin k) ℂ` (`Matrix.isUnitaryCols_def`,
    `Matrix.isUnitaryCols_iff`).
  - Matrix `2`-norm and Frobenius norm (lines 313–315): `Matrix.Norms.L2Operator`
    (`Matrix.l2_opNorm_eq_singularValues_zero`) and `Matrix.matrixFrobNorm`
    (`Papers.arxiv_2601_04479.matrixFrobNorm_eq_sqrt_re_trace`,
    `Papers.arxiv_2601_04479.trace_conjTranspose_mul_self_eq_ofReal_matrixFrobNorm_sq`).
- Section 2 (`lines 319–344`):
  - Canonical angles `θ_i` and `Θ(𝒳, 𝒴)`, `sin Θ(𝒳, 𝒴)` (`lines 323–334`):
    `TauCeti.finiteGrassmannian ℂ k n`, `TauCeti.finiteGrassmannian.ofOrthonormalCols`,
    `Papers.arxiv_2601_04479.toEuclidean_ofOrthonormalCols_eq_range`,
    `Papers.arxiv_2601_04479.exists_ofOrthonormalCols_eq`,
    `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols`,
    `Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols_mem_Icc`,
    `Papers.arxiv_2601_04479.antitone_principalAngles_ofOrthonormalCols`,
    `Papers.arxiv_2601_04479.arccos_singularValues_conjTranspose_mul_mem_Icc`,
    `Papers.arxiv_2601_04479.antitone_arccos_singularValues_rev`,
    `Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues`,
    `Papers.arxiv_2601_04479.principalAngleDiag_self`,
    `Papers.arxiv_2601_04479.principalAngleDiag_comm`,
    `Papers.arxiv_2601_04479.sinPrincipalAngleDiag_comm`,
    `Papers.arxiv_2601_04479.re_principalAngleDiag_diag_mem_Icc`,
    `Papers.arxiv_2601_04479.antitone_re_principalAngleDiag_diag`,
    `Papers.arxiv_2601_04479.complex_sinPrincipalAngleDiag_eq_diagonal_sin`.
  - Spectral metric `dist_2` on `𝒢_k(ℂ^n)` (Eq. (2.1), `line 337`):
    `TauCeti.finiteGrassmannian.WithGap ℂ k n`, `TauCeti.finiteGrassmannian.gapDist`,
    `Papers.arxiv_2601_04479.gapDist_eq_l2_opNorm_sinPrincipalAngleDiag`,
    `Papers.arxiv_2601_04479.gapDist_eq_sin_principalAngles_zero`,
    `Papers.arxiv_2601_04479.dist_withGap_eq_l2_opNorm_sinPrincipalAngleDiag`.
  - Frobenius metric `dist_F` on `𝒢_k(ℂ^n)` (Eq. (2.2), `line 338`):
    `TauCeti.finiteGrassmannian.WithChordal ℂ k n`, `TauCeti.finiteGrassmannian.chordalDist`,
    `Papers.arxiv_2601_04479.chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag`,
    `Papers.arxiv_2601_04479.chordalDist_eq_sqrt_sum_sin_principalAngles_sq`,
    `Papers.arxiv_2601_04479.matrixFrobNorm_proj_sub_ofOrthonormalCols`,
    `Papers.arxiv_2601_04479.frobenius_starProjectionMap_sub`,
    `Papers.arxiv_2601_04479.dist_withChordal_eq_matrixFrobNorm_sinPrincipalAngleDiag`,
    `Papers.arxiv_2601_04479.dist_withGap_le_dist_withChordal_le_sqrt_mul`.
  - Unitary invariance (`lines 340–344`):
    `Papers.arxiv_2601_04479.principalAngles_mapLinearIsometryEquiv_unitary`,
    `Papers.arxiv_2601_04479.principalAngleDiag_mapLinearIsometryEquiv_unitary`,
    `Papers.arxiv_2601_04479.sinPrincipalAngleDiag_mapLinearIsometryEquiv_unitary`,
    `Papers.arxiv_2601_04479.dist_withGap_mapLinearIsometryEquiv_unitary`,
    `Papers.arxiv_2601_04479.dist_withChordal_mapLinearIsometryEquiv_unitary`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_apply`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_symm_apply`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_one`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_mul`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithGap_mul_apply`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_apply`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_symm_apply`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_one`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_mul`,
    `Papers.arxiv_2601_04479.unitaryIsometryEquivWithChordal_mul_apply`.
  - Concrete non-degenerate complex Grassmannian witnesses (`𝒢_2(ℂ^3)`, `𝒢_2(ℂ^4)`):
    `Papers.arxiv_2601_04479.exists_nontrivial_witness_three_two`,
    `Papers.arxiv_2601_04479.exists_strict_gapDist_lt_chordalDist_four_two`.

## Formalization notes

See `README.md#formalization-notes`: all numbered theorems, lemmas, and corollaries hold as
stated. In the Section 2 prose display (`lines 326–329`), writing `θ_1(𝒳, 𝒴) ≥ ⋯ ≥ θ_k(𝒳, 𝒴)`
alongside `θ_i := arccos σ_i(Xᴴ Y)` reverses the singular-value index because `arccos` is strictly
antitone on `[0, 1]` while `σ_1 ≥ ⋯ ≥ σ_k` is descending
(`Papers.arxiv_2601_04479.exists_stiefel_not_antitone_arccos_singularValues` disproves `Antitone`
for unreversed `arccos σ_i(Xᴴ Y)` on `St(2, 3)`). The descending canonical angles satisfy
`θ_i = arccos σ_{k + 1 - i}(Xᴴ Y)` (`k - 1 - i` in `0`-based `Fin k`,
`Papers.arxiv_2601_04479.principalAngles_ofOrthonormalCols`), matching line 593.
-/

namespace Papers.arxiv_2601_04479

@[expose] public section

noncomputable section

open Matrix Submodule _root_.TauCeti _root_.TauCeti.finiteGrassmannian
open scoped InnerProductSpace Matrix Matrix.Norms.L2Operator

/-! ### 1. Frobenius Trace Formula and Stiefel Cross-Gram Singular-Value Bounds -/

/-- The Frobenius norm of a matrix `B : Matrix m n 𝕜` over `[RCLike 𝕜]` equals
`√(re tr(Bᴴ * B))`. -/
theorem matrixFrobNorm_eq_sqrt_re_trace {𝕜 m n : Type*} [RCLike 𝕜] [Fintype m] [Fintype n]
    (B : Matrix m n 𝕜) :
    B.matrixFrobNorm = Real.sqrt (RCLike.re (Bᴴ * B).trace) := by
  rw [← matrixFrobNorm_sq_eq_re_trace_conjTranspose_mul, Real.sqrt_sq (matrixFrobNorm_nonneg B)]

/-- For any matrix `B : Matrix m n 𝕜` over `[RCLike 𝕜]`, `(Bᴴ * B).trace` is the real nonnegative
scalar `(B.matrixFrobNorm ^ 2 : 𝕜)`. -/
theorem trace_conjTranspose_mul_self_eq_ofReal_matrixFrobNorm_sq {𝕜 m n : Type*} [RCLike 𝕜]
    [Fintype m] [Fintype n] (B : Matrix m n 𝕜) :
    (Bᴴ * B).trace = ((B.matrixFrobNorm ^ 2 : ℝ) : 𝕜) := by
  rw [matrixFrobNorm_sq, Matrix.trace]
  push_cast
  simp_rw [Matrix.diag_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, RCLike.star_def,
    RCLike.conj_mul]
  exact Finset.sum_comm

/-- For Stiefel matrices `X, Y : Matrix m (Fin k) 𝕜` with `X.IsUnitaryCols` and `Y.IsUnitaryCols`,
every inverse-cosine cross-Gram singular value `arccos (σᵢ(Xᴴ * Y))` lies in `[0, π / 2]`. -/
theorem arccos_singularValues_conjTranspose_mul_mem_Icc {𝕜 m : Type*} [RCLike 𝕜] [Fintype m]
    {k : ℕ} {X Y : Matrix m (Fin k) 𝕜} (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols)
    (i : Fin k) :
    Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i) ∈
      Set.Icc 0 (Real.pi / 2) := by
  let j : Fin k := ⟨k - 1 - i, by omega⟩
  have hj : k - 1 - (j : ℕ) = i := by simp only [j]; omega
  rw [← hj, ← principalAngles_range_eq_arccos_singularValues hX hY j]
  exact ⟨Submodule.principalAngles_nonneg _ _ j, Submodule.principalAngles_le_pi_div_two _ _ j⟩

/-- For Stiefel matrices `X, Y : Matrix m (Fin k) 𝕜` with `X.IsUnitaryCols` and `Y.IsUnitaryCols`,
the index-reversed sequence `i ↦ arccos (σ_{k - 1 - i}(Xᴴ * Y))` on `Fin k` is antitone. -/
theorem antitone_arccos_singularValues_rev {𝕜 m : Type*} [RCLike 𝕜] [Fintype m] {k : ℕ}
    {X Y : Matrix m (Fin k) 𝕜} (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    Antitone fun i : Fin k ↦
      Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues (k - 1 - i)) := by
  intro i j hij
  dsimp only
  rw [← principalAngles_range_eq_arccos_singularValues hX hY i,
    ← principalAngles_range_eq_arccos_singularValues hX hY j]
  exact Submodule.principalAngles_antitone _ _ hij

/-! ### 2. Diagonal Principal-Angle Matrix Symmetries and Ordering -/

section PrincipalAngleDiagSymm

variable {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E]
  [FiniteDimensional 𝕜 E]

/-- The `k × k` diagonal matrix of principal angles between a subspace and itself is zero. -/
theorem principalAngleDiag_self (k : ℕ) (U : Submodule 𝕜 E) : U.principalAngleDiag k U = 0 :=
  Submodule.principalAngleDiag_self k U

/-- For subspaces `U` and `V` of equal finite dimension, `principalAngleDiag k` is symmetric. -/
theorem principalAngleDiag_comm (k : ℕ) {U V : Submodule 𝕜 E}
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    U.principalAngleDiag k V = V.principalAngleDiag k U := by
  rw [principalAngleDiag_def, principalAngleDiag_def, U.principalAngles_comm V h]

/-- For subspaces `U` and `V` of equal finite dimension, `sinPrincipalAngleDiag k` is symmetric. -/
theorem sinPrincipalAngleDiag_comm (k : ℕ) {U V : Submodule 𝕜 E}
    (h : Module.finrank 𝕜 U = Module.finrank 𝕜 V) :
    U.sinPrincipalAngleDiag k V = V.sinPrincipalAngleDiag k U := by
  rw [sinPrincipalAngleDiag_def, sinPrincipalAngleDiag_def, U.principalAngles_comm V h]

/-- Every diagonal entry of `U.principalAngleDiag k V` has real part in `[0, π / 2]`. -/
theorem re_principalAngleDiag_diag_mem_Icc {k : ℕ} (U V : Submodule 𝕜 E) (i : Fin k) :
    RCLike.re (U.principalAngleDiag k V i i) ∈ Set.Icc 0 (Real.pi / 2) := by
  simp only [principalAngleDiag_apply, ↓reduceIte, RCLike.ofReal_re]
  exact ⟨U.principalAngles_nonneg V i, U.principalAngles_le_pi_div_two V i⟩

/-- The real parts of the diagonal entries of `U.principalAngleDiag k V` are antitone
(nonincreasing) in `i : Fin k`. -/
theorem antitone_re_principalAngleDiag_diag (k : ℕ) (U V : Submodule 𝕜 E) :
    Antitone fun i : Fin k ↦ RCLike.re (U.principalAngleDiag k V i i) := by
  intro i j hij
  simp only [principalAngleDiag_apply, ↓reduceIte, RCLike.ofReal_re]
  exact U.principalAngles_antitone V hij

end PrincipalAngleDiagSymm

/-- Over `ℂ`, `sinPrincipalAngleDiag k` applies `Complex.sin` to the diagonal of
`principalAngleDiag k`. -/
theorem complex_sinPrincipalAngleDiag_eq_diagonal_sin {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] (k : ℕ) (𝒳 𝒴 : Submodule ℂ E) :
    𝒳.sinPrincipalAngleDiag k 𝒴 =
      Matrix.diagonal fun i : Fin k ↦ Complex.sin (𝒳.principalAngleDiag k 𝒴 i i) := by
  rw [sinPrincipalAngleDiag_def]
  congr 1; ext i
  simp only [principalAngleDiag_apply, ↓reduceIte, RCLike.ofReal_eq_complex_ofReal,
    Complex.ofReal_sin]

/-! ### 3. Canonical Grassmannian Bridges (`ofOrthonormalCols`, `WithGap`, `WithChordal`) -/

section OrthonormalAndUnitary

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

private lemma toEuclideanLin_single_eq_col (X : Matrix (Fin n) (Fin k) 𝕜) (j : Fin k) :
    X.toEuclideanLin (EuclideanSpace.single j 1) =
      (WithLp.toLp 2 (X.col j) : EuclideanSpace 𝕜 (Fin n)) := by
  ext i
  change (X *ᵥ (EuclideanSpace.single j (1 : 𝕜)).ofLp) i = X i j
  simp [PiLp.ofLp_single, Matrix.mulVec_single]

/-- The Euclidean subspace of `ofOrthonormalCols X hX` is `LinearMap.range X.toEuclideanLin`. -/
theorem toEuclidean_ofOrthonormalCols_eq_range (X : Matrix (Fin n) (Fin k) 𝕜) (hX : Xᴴ * X = 1) :
    (ofOrthonormalCols X hX).toEuclidean = LinearMap.range X.toEuclideanLin := by
  rw [toEuclidean_ofOrthonormalCols, ← Matrix.span_cols_eq_range_toEuclideanLin X]
  congr 1
  simp only [toEuclideanLin_single_eq_col]

/-- Every `V : finiteGrassmannian 𝕜 k n` is represented as `ofOrthonormalCols X hX` for some
orthonormal-column matrix `X : Matrix (Fin n) (Fin k) 𝕜` (`Xᴴ * X = 1`). -/
theorem exists_ofOrthonormalCols_eq (V : finiteGrassmannian 𝕜 k n) :
    ∃ (X : Matrix (Fin n) (Fin k) 𝕜) (hX : Xᴴ * X = 1), ofOrthonormalCols X hX = V := by
  obtain ⟨f, hf⟩ := frameSpan_toFullRankFrame_surjective V
  let X : Matrix (Fin n) (Fin k) 𝕜 := Matrix.of fun i j ↦ f.1 j i
  have hcol (j : Fin k) : X.col j = f.1 j := funext fun _ ↦ rfl
  have hX : Xᴴ * X = 1 := by
    ext j₁ j₂
    rw [Matrix.mul_apply, Matrix.one_apply, ← orthonormal_iff_ite.mp f.2 j₁ j₂, PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only [X]
    rw [Matrix.conjTranspose_apply, Matrix.of_apply, Matrix.of_apply, RCLike.inner_apply,
      RCLike.star_def, mul_comm]
  refine ⟨X, hX, toEuclidean_injective ?_⟩
  rw [toEuclidean_ofOrthonormalCols, ← hf, toEuclidean_frameSpan,
    finiteOrthonormalFrame.coe_toFullRankFrame]
  simp only [hcol]

/-- **Stiefel cross-Gram canonical-angle formula on `TauCeti.finiteGrassmannian`**:
for orthonormal-column matrices `X, Y : Matrix (Fin n) (Fin k) 𝕜`, the `i`-th principal angle
between `ofOrthonormalCols X hX` and `ofOrthonormalCols Y hY` equals
`arccos (σ_{k - 1 - i}(Xᴴ * Y))`. -/
theorem principalAngles_ofOrthonormalCols {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (i : Fin k) :
    (ofOrthonormalCols X hX).toEuclidean.principalAngles (ofOrthonormalCols Y hY).toEuclidean i =
      Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues (k - 1 - i)) := by
  rw [toEuclidean_ofOrthonormalCols_eq_range, toEuclidean_ofOrthonormalCols_eq_range]
  exact Matrix.principalAngles_range_eq_arccos_singularValues
    (Matrix.isUnitaryCols_iff.mpr hX) (Matrix.isUnitaryCols_iff.mpr hY) i

/-- Every canonical angle between `ofOrthonormalCols X hX` and `ofOrthonormalCols Y hY` lies in
`[0, π / 2]`. -/
theorem principalAngles_ofOrthonormalCols_mem_Icc {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) (i : Fin k) :
    (ofOrthonormalCols X hX).toEuclidean.principalAngles (ofOrthonormalCols Y hY).toEuclidean i ∈
      Set.Icc 0 (Real.pi / 2) :=
  ⟨Submodule.principalAngles_nonneg _ _ i, Submodule.principalAngles_le_pi_div_two _ _ i⟩

/-- The canonical angles between `ofOrthonormalCols X hX` and `ofOrthonormalCols Y hY` are antitone
(nonincreasing) in `i : Fin k`. -/
theorem antitone_principalAngles_ofOrthonormalCols {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    Antitone fun i : Fin k ↦
      (ofOrthonormalCols X hX).toEuclidean.principalAngles
        (ofOrthonormalCols Y hY).toEuclidean i :=
  fun _ _ hij ↦ Submodule.principalAngles_antitone _ _ hij

private lemma unitaryMap_toEuclidean_eq_range_mul (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (X : Matrix (Fin n) (Fin k) 𝕜) (hX : Xᴴ * X = 1) :
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
        (ofOrthonormalCols X hX)).toEuclidean =
      LinearMap.range ((U : Matrix (Fin n) (Fin n) 𝕜) * X).toEuclideanLin := by
  have hlin :
      (Matrix.UnitaryGroup.toLinearIsometryEquiv U).toLinearIsometry.toLinearMap =
        (U : Matrix (Fin n) (Fin n) 𝕜).toEuclideanLin := by
    ext x i
    simp [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply, Matrix.toLpLin_apply]
  rw [mapLinearIsometryEquiv_apply, toEuclidean_mapLinearIsometry,
    toEuclidean_ofOrthonormalCols_eq_range, hlin,
    Matrix.toLpLin_mul (p := 2) (q := 2) (r := 2)]
  exact (LinearMap.range_comp _ _).symm

/-- Unitary transformations preserve all canonical angles between `k`-planes in `𝕜^n`. -/
theorem principalAngles_mapLinearIsometryEquiv_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V W : finiteGrassmannian 𝕜 k n) :
    (mapLinearIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V).toEuclidean.principalAngles
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) W).toEuclidean =
      V.toEuclidean.principalAngles W.toEuclidean := by
  obtain ⟨X, hX, rfl⟩ := exists_ofOrthonormalCols_eq V
  obtain ⟨Y, hY, rfl⟩ := exists_ofOrthonormalCols_eq W
  have hU_mem : (U : Matrix (Fin n) (Fin n) 𝕜).IsUnitaryCols :=
    Matrix.IsUnitaryCols.of_mem_unitaryGroup U.2
  have hUX : ((U : Matrix (Fin n) (Fin n) 𝕜) * X).IsUnitaryCols :=
    hU_mem.mul (Matrix.isUnitaryCols_iff.mpr hX)
  have hUY : ((U : Matrix (Fin n) (Fin n) 𝕜) * Y).IsUnitaryCols :=
    hU_mem.mul (Matrix.isUnitaryCols_iff.mpr hY)
  have hgram : ((U : Matrix (Fin n) (Fin n) 𝕜) * X)ᴴ * ((U : Matrix (Fin n) (Fin n) 𝕜) * Y) =
      Xᴴ * Y := by
    rw [Matrix.conjTranspose_mul, Matrix.mul_assoc,
      ← Matrix.mul_assoc (U : Matrix (Fin n) (Fin n) 𝕜)ᴴ,
      Matrix.isUnitaryCols_iff.mp hU_mem, Matrix.one_mul]
  ext i
  by_cases hi : i < k
  · let idx : Fin k := ⟨i, hi⟩
    change (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
          (ofOrthonormalCols X hX)).toEuclidean.principalAngles
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
          (ofOrthonormalCols Y hY)).toEuclidean idx =
      (ofOrthonormalCols X hX).toEuclidean.principalAngles
        (ofOrthonormalCols Y hY).toEuclidean idx
    rw [unitaryMap_toEuclidean_eq_range_mul, unitaryMap_toEuclidean_eq_range_mul,
      Matrix.principalAngles_range_eq_arccos_singularValues hUX hUY idx, hgram,
      principalAngles_ofOrthonormalCols hX hY idx]
  · have hk_le : k ≤ i := not_lt.mp hi
    let VX := ofOrthonormalCols X hX
    let U_VX := mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) VX
    have hdim₁ : Module.finrank 𝕜 U_VX.toEuclidean ≤ i := (finrank_toEuclidean U_VX).trans_le hk_le
    have hdim₂ : Module.finrank 𝕜 VX.toEuclidean ≤ i := (finrank_toEuclidean VX).trans_le hk_le
    rw [Submodule.principalAngles_of_finrank_le _ _ hdim₁,
      Submodule.principalAngles_of_finrank_le _ _ hdim₂]

/-- Unitary transformations preserve `Submodule.principalAngleDiag` on `finiteGrassmannian`. -/
theorem principalAngleDiag_mapLinearIsometryEquiv_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V W : finiteGrassmannian 𝕜 k n) :
    (mapLinearIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V).toEuclidean.principalAngleDiag k
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) W).toEuclidean =
      V.toEuclidean.principalAngleDiag k W.toEuclidean := by
  rw [Submodule.principalAngleDiag_def, Submodule.principalAngleDiag_def,
    principalAngles_mapLinearIsometryEquiv_unitary]

/-- Unitary transformations preserve `Submodule.sinPrincipalAngleDiag` on `finiteGrassmannian`. -/
theorem sinPrincipalAngleDiag_mapLinearIsometryEquiv_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V W : finiteGrassmannian 𝕜 k n) :
    (mapLinearIsometryEquiv
          (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V).toEuclidean.sinPrincipalAngleDiag k
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) W).toEuclidean =
      V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean := by
  rw [Submodule.sinPrincipalAngleDiag_def, Submodule.sinPrincipalAngleDiag_def,
    principalAngles_mapLinearIsometryEquiv_unitary]

end OrthonormalAndUnitary

section SpectralAndFrobeniusBridges

section ImplicitDims

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- Spectral metric formula: `gapDist V W = ‖sin Θ(V, W)‖_2` for all
`V, W : finiteGrassmannian 𝕜 k n` (including `k = 0`). -/
theorem gapDist_eq_l2_opNorm_sinPrincipalAngleDiag (V W : finiteGrassmannian 𝕜 k n) :
    gapDist V W = ‖V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean‖ := by
  rcases Nat.eq_zero_or_pos k with rfl | hk
  · have hV : V.toEuclidean = ⊥ := Submodule.finrank_eq_zero.mp (finrank_toEuclidean V)
    have hW : W.toEuclidean = ⊥ := Submodule.finrank_eq_zero.mp (finrank_toEuclidean W)
    rw [gapDist_eq_directedProjectionGap, hV, hW, Submodule.directedProjectionGap_self,
      Submodule.sinPrincipalAngleDiag_self, norm_zero]
  · rw [gapDist_eq_directedProjectionGap,
      Submodule.l2_opNorm_sinPrincipalAngleDiag_eq_directedProjectionGap hk]

/-- For `0 < k`, `gapDist V W` equals `sin θ₀(V, W)`, the sine of the largest canonical angle. -/
theorem gapDist_eq_sin_principalAngles_zero (hk : 0 < k) (V W : finiteGrassmannian 𝕜 k n) :
    gapDist V W = Real.sin (V.toEuclidean.principalAngles W.toEuclidean 0) := by
  rw [gapDist_eq_l2_opNorm_sinPrincipalAngleDiag, Submodule.l2_opNorm_sinPrincipalAngleDiag hk]

/-- Distance on `WithGap 𝕜 k n` agrees with `‖sin Θ(V, W)‖_2`. -/
theorem dist_withGap_eq_l2_opNorm_sinPrincipalAngleDiag (V W : finiteGrassmannian 𝕜 k n) :
    dist (toWithGap V) (toWithGap W) = ‖V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean‖ := by
  rw [dist_toWithGap, gapDist_eq_l2_opNorm_sinPrincipalAngleDiag]

/-- Ambient unitary transformations preserve the metric on `WithGap 𝕜 k n`. -/
theorem dist_withGap_mapLinearIsometryEquiv_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V W : finiteGrassmannian 𝕜 k n) :
    dist (toWithGap (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V))
        (toWithGap (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) W)) =
      dist (toWithGap V) (toWithGap W) := by
  rw [dist_toWithGap, dist_toWithGap, gapDist_mapLinearIsometryEquiv_unitary]

private lemma mapLinearIsometryEquiv_unitary_star_comp (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : finiteGrassmannian 𝕜 k n) :
    mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U))
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V) = V := by
  rw [mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_unitary, ← mul_smul,
    Unitary.star_mul_self, one_smul]

private lemma mapLinearIsometryEquiv_unitary_comp_star (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : finiteGrassmannian 𝕜 k n) :
    mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
        (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U)) V) = V := by
  rw [mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_unitary, ← mul_smul,
    Unitary.mul_star_self, one_smul]

end ImplicitDims

section WithGapUnitaryEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Ambient unitary matrix `U : Matrix.unitaryGroup (Fin n) 𝕜` acting as an isometric equivalence on
`WithGap 𝕜 k n`. -/
def unitaryIsometryEquivWithGap (n k : ℕ) (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    WithGap 𝕜 k n ≃ᵢ WithGap 𝕜 k n where
  toFun V := toWithGap
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (ofWithGap V))
  invFun V := toWithGap
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U)) (ofWithGap V))
  left_inv V := by
    dsimp only
    rw [ofWithGap_toWithGap, mapLinearIsometryEquiv_unitary_star_comp, toWithGap_ofWithGap]
  right_inv V := by
    dsimp only
    rw [ofWithGap_toWithGap, mapLinearIsometryEquiv_unitary_comp_star, toWithGap_ofWithGap]
  isometry_toFun := Isometry.of_dist_eq fun V W ↦ by
    rw [dist_withGap_mapLinearIsometryEquiv_unitary, toWithGap_ofWithGap, toWithGap_ofWithGap]

/-- Forward evaluation of `unitaryIsometryEquivWithGap` on `WithGap 𝕜 k n`. -/
@[simp, grind =]
theorem unitaryIsometryEquivWithGap_apply {n k : ℕ} (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : WithGap 𝕜 k n) :
    unitaryIsometryEquivWithGap n k U V =
      toWithGap (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
        (ofWithGap V)) :=
  rfl

/-- Inverse evaluation of `unitaryIsometryEquivWithGap` on `WithGap 𝕜 k n`. -/
@[simp, grind =]
theorem unitaryIsometryEquivWithGap_symm_apply {n k : ℕ} (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : WithGap 𝕜 k n) :
    (unitaryIsometryEquivWithGap n k U).symm V =
      toWithGap (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U))
        (ofWithGap V)) :=
  rfl

/-- The identity unitary matrix induces the identity isometric equivalence on `WithGap 𝕜 k n`. -/
@[simp]
theorem unitaryIsometryEquivWithGap_one (n k : ℕ) :
    unitaryIsometryEquivWithGap (𝕜 := 𝕜) n k 1 = IsometryEquiv.refl _ := by
  refine IsometryEquiv.ext fun V ↦ ?_
  rw [unitaryIsometryEquivWithGap_apply, mapLinearIsometryEquiv_unitary, one_smul,
    toWithGap_ofWithGap]
  rfl

/-- Multiplicative composition law for `unitaryIsometryEquivWithGap`. -/
theorem unitaryIsometryEquivWithGap_mul {n k : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryIsometryEquivWithGap n k (U₁ * U₂) =
      (unitaryIsometryEquivWithGap n k U₂).trans (unitaryIsometryEquivWithGap n k U₁) := by
  refine IsometryEquiv.ext fun V ↦ ?_
  rw [unitaryIsometryEquivWithGap_apply, IsometryEquiv.trans_apply,
    unitaryIsometryEquivWithGap_apply, unitaryIsometryEquivWithGap_apply, ofWithGap_toWithGap,
    mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_unitary,
    mul_smul]

/-- Pointwise multiplicative action law for `unitaryIsometryEquivWithGap`. -/
theorem unitaryIsometryEquivWithGap_mul_apply {n k : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : WithGap 𝕜 k n) :
    unitaryIsometryEquivWithGap n k (U₁ * U₂) V =
      unitaryIsometryEquivWithGap n k U₁ (unitaryIsometryEquivWithGap n k U₂ V) := by
  rw [unitaryIsometryEquivWithGap_mul, IsometryEquiv.trans_apply]

end WithGapUnitaryEquiv

section ChordalBridges

variable {𝕜 : Type*} [RCLike 𝕜] {n k : ℕ}

/-- Frobenius metric formula: `chordalDist V W` equals the matrix Frobenius norm of
`V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean`. -/
theorem chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag (V W : finiteGrassmannian 𝕜 k n) :
    chordalDist V W = (V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean).matrixFrobNorm := by
  rw [chordalDist_def,
    ← Submodule.matrixFrobNorm_sinPrincipalAngleDiag_eq_sinThetaFrobenius
      (finrank_toEuclidean V).le]

/-- Canonical-angle sum-of-squares formula for `chordalDist V W` over `Fin k`. -/
theorem chordalDist_eq_sqrt_sum_sin_principalAngles_sq (V W : finiteGrassmannian 𝕜 k n) :
    chordalDist V W =
      Real.sqrt (∑ i : Fin k, Real.sin (V.toEuclidean.principalAngles W.toEuclidean i) ^ 2) := by
  rw [chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag,
    Submodule.matrixFrobNorm_sinPrincipalAngleDiag]

/-- For orthonormal-column matrices `X, Y : Matrix (Fin n) (Fin k) 𝕜`, the Frobenius norm of the
projector difference `X * Xᴴ - Y * Yᴴ` equals
`√2 * chordalDist (ofOrthonormalCols X hX) (ofOrthonormalCols Y hY)`. -/
theorem matrixFrobNorm_proj_sub_ofOrthonormalCols {X Y : Matrix (Fin n) (Fin k) 𝕜}
    (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1) :
    (X * Xᴴ - Y * Yᴴ).matrixFrobNorm =
      Real.sqrt 2 * chordalDist (ofOrthonormalCols X hX) (ofOrthonormalCols Y hY) := by
  refine (sq_eq_sq₀ (Matrix.matrixFrobNorm_nonneg _)
    (mul_nonneg (Real.sqrt_nonneg _) (chordalDist_nonneg _ _))).mp ?_
  rw [Matrix.matrixFrobNorm_sq, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2),
    sq_chordalDist_ofOrthonormalCols_eq_half_sum_proj_sub hX hY]
  ring

/-- Operator Frobenius-norm identity: `‖P_V - P_W‖_F = √2 * chordalDist V W` for all
`V, W : finiteGrassmannian 𝕜 k n`. -/
theorem frobenius_starProjectionMap_sub (V W : finiteGrassmannian 𝕜 k n) :
    TauCeti.UnitarilyInvariantSeminorm.frobenius 𝕜
        (EuclideanSpace 𝕜 (Fin n)) (EuclideanSpace 𝕜 (Fin n))
        ((starProjectionMap V - starProjectionMap W :
          EuclideanSpace 𝕜 (Fin n) →L[𝕜] EuclideanSpace 𝕜 (Fin n)) :
          EuclideanSpace 𝕜 (Fin n) →ₗ[𝕜] EuclideanSpace 𝕜 (Fin n)) =
      Real.sqrt 2 * chordalDist V W := by
  rw [chordalDist_eq_inv_sqrt_two_mul_frobenius_starProjectionMap, ← mul_assoc,
    mul_one_div_cancel (Real.sqrt_ne_zero'.mpr (by norm_num : (0 : ℝ) < 2)), one_mul]

/-- Distance on `WithChordal 𝕜 k n` agrees with the matrix Frobenius norm of
`sinPrincipalAngleDiag k`. -/
theorem dist_withChordal_eq_matrixFrobNorm_sinPrincipalAngleDiag
    (V W : finiteGrassmannian 𝕜 k n) :
    dist (toWithChordal V) (toWithChordal W) =
      (V.toEuclidean.sinPrincipalAngleDiag k W.toEuclidean).matrixFrobNorm := by
  rw [dist_toWithChordal, chordalDist_eq_matrixFrobNorm_sinPrincipalAngleDiag]

/-- Ambient unitary transformations preserve the metric on `WithChordal 𝕜 k n`. -/
theorem dist_withChordal_mapLinearIsometryEquiv_unitary (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V W : finiteGrassmannian 𝕜 k n) :
    dist (toWithChordal (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) V))
        (toWithChordal (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) W)) =
      dist (toWithChordal V) (toWithChordal W) := by
  rw [dist_toWithChordal, dist_toWithChordal, chordalDist_mapLinearIsometryEquiv_unitary]

/-- Two-sided sharp comparison between the `WithGap` and `WithChordal` metrics on
`finiteGrassmannian 𝕜 k n`. -/
theorem dist_withGap_le_dist_withChordal_le_sqrt_mul (V W : finiteGrassmannian 𝕜 k n) :
    dist (toWithGap V) (toWithGap W) ≤ dist (toWithChordal V) (toWithChordal W) ∧
      dist (toWithChordal V) (toWithChordal W) ≤
        Real.sqrt k * dist (toWithGap V) (toWithGap W) := by
  rw [dist_toWithGap, dist_toWithChordal]
  exact ⟨gapDist_le_chordalDist V W, chordalDist_le_sqrt_rank_mul_gapDist V W⟩

end ChordalBridges

section WithChordalUnitaryEquiv

variable {𝕜 : Type*} [RCLike 𝕜]

/-- Ambient unitary matrix `U : Matrix.unitaryGroup (Fin n) 𝕜` acting as an isometric equivalence on
`WithChordal 𝕜 k n`. -/
def unitaryIsometryEquivWithChordal (n k : ℕ) (U : Matrix.unitaryGroup (Fin n) 𝕜) :
    WithChordal 𝕜 k n ≃ᵢ WithChordal 𝕜 k n where
  toFun V := toWithChordal
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U) (ofWithChordal V))
  invFun V := toWithChordal
    (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U)) (ofWithChordal V))
  left_inv V := by
    dsimp only
    rw [ofWithChordal_toWithChordal, mapLinearIsometryEquiv_unitary_star_comp,
      toWithChordal_ofWithChordal]
  right_inv V := by
    dsimp only
    rw [ofWithChordal_toWithChordal, mapLinearIsometryEquiv_unitary_comp_star,
      toWithChordal_ofWithChordal]
  isometry_toFun := Isometry.of_dist_eq fun V W ↦ by
    rw [dist_withChordal_mapLinearIsometryEquiv_unitary, toWithChordal_ofWithChordal,
      toWithChordal_ofWithChordal]

/-- Forward evaluation of `unitaryIsometryEquivWithChordal` on `WithChordal 𝕜 k n`. -/
@[simp, grind =]
theorem unitaryIsometryEquivWithChordal_apply {n k : ℕ} (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : WithChordal 𝕜 k n) :
    unitaryIsometryEquivWithChordal n k U V =
      toWithChordal (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv U)
        (ofWithChordal V)) :=
  rfl

/-- Inverse evaluation of `unitaryIsometryEquivWithChordal` on `WithChordal 𝕜 k n`. -/
@[simp, grind =]
theorem unitaryIsometryEquivWithChordal_symm_apply {n k : ℕ} (U : Matrix.unitaryGroup (Fin n) 𝕜)
    (V : WithChordal 𝕜 k n) :
    (unitaryIsometryEquivWithChordal n k U).symm V =
      toWithChordal (mapLinearIsometryEquiv (Matrix.UnitaryGroup.toLinearIsometryEquiv (star U))
        (ofWithChordal V)) :=
  rfl

/-- The identity unitary matrix induces the identity isometric equivalence on
`WithChordal 𝕜 k n`. -/
@[simp]
theorem unitaryIsometryEquivWithChordal_one (n k : ℕ) :
    unitaryIsometryEquivWithChordal (𝕜 := 𝕜) n k 1 = IsometryEquiv.refl _ := by
  refine IsometryEquiv.ext fun V ↦ ?_
  rw [unitaryIsometryEquivWithChordal_apply, mapLinearIsometryEquiv_unitary, one_smul,
    toWithChordal_ofWithChordal]
  rfl

/-- Multiplicative composition law for `unitaryIsometryEquivWithChordal`. -/
theorem unitaryIsometryEquivWithChordal_mul {n k : ℕ} (U₁ U₂ : Matrix.unitaryGroup (Fin n) 𝕜) :
    unitaryIsometryEquivWithChordal n k (U₁ * U₂) =
      (unitaryIsometryEquivWithChordal n k U₂).trans (unitaryIsometryEquivWithChordal n k U₁) := by
  refine IsometryEquiv.ext fun V ↦ ?_
  rw [unitaryIsometryEquivWithChordal_apply, IsometryEquiv.trans_apply,
    unitaryIsometryEquivWithChordal_apply, unitaryIsometryEquivWithChordal_apply,
    ofWithChordal_toWithChordal, mapLinearIsometryEquiv_unitary, mapLinearIsometryEquiv_unitary,
    mapLinearIsometryEquiv_unitary, mul_smul]

/-- Pointwise multiplicative action law for `unitaryIsometryEquivWithChordal`. -/
theorem unitaryIsometryEquivWithChordal_mul_apply {n k : ℕ}
    (U₁ U₂ : Matrix.unitaryGroup (Fin n) 𝕜) (V : WithChordal 𝕜 k n) :
    unitaryIsometryEquivWithChordal n k (U₁ * U₂) V =
      unitaryIsometryEquivWithChordal n k U₁ (unitaryIsometryEquivWithChordal n k U₂ V) := by
  rw [unitaryIsometryEquivWithChordal_mul, IsometryEquiv.trans_apply]

end WithChordalUnitaryEquiv

end SpectralAndFrobeniusBridges

/-! ### 4. Complex Grassmannian Witnesses and Index-Reversal Disproof -/

private def complexStiefelThreeTwoX : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Complex.I
    else if i = 1 ∧ j = 1 then 1
    else 0

private def complexStiefelThreeTwoY : Matrix (Fin 3) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Complex.I
    else if i = 2 ∧ j = 1 then Complex.I
    else 0

private lemma complexStiefelThreeTwo_props :
    complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoX = 1 ∧
      complexStiefelThreeTwoYᴴ * complexStiefelThreeTwoY = 1 ∧
      complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY =
        Matrix.diagonal (fun i : Fin 2 ↦ if i = 0 then (1 : ℂ) else 0) := by
  refine ⟨?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [complexStiefelThreeTwoX, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [complexStiefelThreeTwoY, Matrix.mul_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexStiefelThreeTwoX, complexStiefelThreeTwoY, Matrix.mul_apply]

private def complexStiefelFourTwoX : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 0 ∧ j = 0 then Complex.I
    else if i = 1 ∧ j = 1 then 1
    else 0

private def complexStiefelFourTwoY : Matrix (Fin 4) (Fin 2) ℂ :=
  Matrix.of fun i j ↦
    if i = 2 ∧ j = 0 then Complex.I
    else if i = 3 ∧ j = 1 then 1
    else 0

/-- Non-degenerate complex Grassmannian witness on `finiteGrassmannian ℂ 2 3`: explicit complex
`3 × 2` matrices `X, Y` with non-real entries and orthonormal columns whose spanned `2`-planes have
strictly positive `WithGap` distance bounded above by their `WithChordal` distance. -/
theorem exists_nontrivial_witness_three_two :
    ∃ (X Y : Matrix (Fin 3) (Fin 2) ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1),
      (∃ i j, (X i j).im ≠ 0) ∧
      (∃ i j, (Y i j).im ≠ 0) ∧
      let V := ofOrthonormalCols X hX
      let W := ofOrthonormalCols Y hY
      0 < dist (toWithGap V) (toWithGap W) ∧
      dist (toWithGap V) (toWithGap W) ≤ dist (toWithChordal V) (toWithChordal W) := by
  obtain ⟨hX, hY, hXY⟩ := complexStiefelThreeTwo_props
  let V := ofOrthonormalCols complexStiefelThreeTwoX hX
  let W := ofOrthonormalCols complexStiefelThreeTwoY hY
  have himX : ∃ i j, (complexStiefelThreeTwoX i j).im ≠ 0 :=
    ⟨0, 0, by simp [complexStiefelThreeTwoX]⟩
  have himY : ∃ i j, (complexStiefelThreeTwoY i j).im ≠ 0 :=
    ⟨0, 0, by simp [complexStiefelThreeTwoY]⟩
  have hchord_sq : chordalDist V W ^ 2 = 1 := by
    rw [sq_chordalDist_ofOrthonormalCols hX hY, hXY]
    norm_num [Fin.sum_univ_two, Matrix.diagonal_apply]
  have hne : V ≠ W := fun hEq ↦ by
    rw [hEq, chordalDist_self] at hchord_sq
    norm_num at hchord_sq
  have hgap_pos : 0 < dist (toWithGap V) (toWithGap W) := by
    rw [dist_toWithGap]
    exact gapDist_pos_iff.mpr hne
  exact ⟨complexStiefelThreeTwoX, complexStiefelThreeTwoY, hX, hY, himX, himY, hgap_pos,
    (dist_withGap_le_dist_withChordal_le_sqrt_mul V W).1⟩

/-- Strict metric-separation witness on `finiteGrassmannian ℂ 2 4`: explicit complex `4 × 2`
matrices `X, Y` with non-real entries and orthonormal columns whose spanned `2`-planes `V, W`
satisfy `0 < gapDist V W` and `gapDist V W < chordalDist V W`. -/
theorem exists_strict_gapDist_lt_chordalDist_four_two :
    ∃ (X Y : Matrix (Fin 4) (Fin 2) ℂ) (hX : Xᴴ * X = 1) (hY : Yᴴ * Y = 1),
      (∃ i j, (X i j).im ≠ 0) ∧
      (∃ i j, (Y i j).im ≠ 0) ∧
      let V := ofOrthonormalCols X hX
      let W := ofOrthonormalCols Y hY
      0 < gapDist V W ∧ gapDist V W < chordalDist V W := by
  have hX : complexStiefelFourTwoXᴴ * complexStiefelFourTwoX = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexStiefelFourTwoX, Matrix.mul_apply]
  have hY : complexStiefelFourTwoYᴴ * complexStiefelFourTwoY = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [complexStiefelFourTwoY, Matrix.mul_apply]
  have hXY : complexStiefelFourTwoXᴴ * complexStiefelFourTwoY = 0 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [complexStiefelFourTwoX, complexStiefelFourTwoY, Matrix.mul_apply]
  let V := ofOrthonormalCols complexStiefelFourTwoX hX
  let W := ofOrthonormalCols complexStiefelFourTwoY hY
  have himX : ∃ i j, (complexStiefelFourTwoX i j).im ≠ 0 :=
    ⟨0, 0, by simp [complexStiefelFourTwoX]⟩
  have himY : ∃ i j, (complexStiefelFourTwoY i j).im ≠ 0 :=
    ⟨2, 0, by simp [complexStiefelFourTwoY]⟩
  have hchord : chordalDist V W = Real.sqrt 2 := by
    rw [← Real.sqrt_sq (chordalDist_nonneg V W), sq_chordalDist_ofOrthonormalCols hX hY, hXY]
    simp
  have hsqrt2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hgap_pos : 0 < gapDist V W := by
    have hle := chordalDist_le_sqrt_rank_mul_gapDist V W
    rw [hchord] at hle
    norm_num at hle
    nlinarith
  have hgap_lt : gapDist V W < chordalDist V W := by
    rw [hchord]
    exact (gapDist_le_one V W).trans_lt ((Real.lt_sqrt zero_le_one).mpr (by norm_num))
  exact ⟨complexStiefelFourTwoX, complexStiefelFourTwoY, hX, hY, himX, himY, hgap_pos, hgap_lt⟩

/-- Explicit complex Stiefel matrices `X, Y : Matrix (Fin 3) (Fin 2) ℂ` with `X.IsUnitaryCols`,
`Y.IsUnitaryCols`, and non-real entries for which the unreversed sequence
`i ↦ arccos (σᵢ(Xᴴ * Y))` is not antitone on `Fin 2`, whereas the index-reversed sequence
`i ↦ arccos (σ_{2 - 1 - i}(Xᴴ * Y))` is antitone. -/
theorem exists_stiefel_not_antitone_arccos_singularValues :
    ∃ X Y : Matrix (Fin 3) (Fin 2) ℂ,
      X.IsUnitaryCols ∧
      Y.IsUnitaryCols ∧
      (∃ i j, (X i j).im ≠ 0) ∧
      (∃ i j, (Y i j).im ≠ 0) ∧
      ¬ Antitone (fun i : Fin 2 ↦
        Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues i)) ∧
      Antitone (fun i : Fin 2 ↦
        Real.arccos ((Matrix.toEuclideanLin (Xᴴ * Y)).singularValues (2 - 1 - i))) := by
  obtain ⟨hX_orth, hY_orth, hXY⟩ := complexStiefelThreeTwo_props
  have hX : complexStiefelThreeTwoX.IsUnitaryCols := isUnitaryCols_iff.mpr hX_orth
  have hY : complexStiefelThreeTwoY.IsUnitaryCols := isUnitaryCols_iff.mpr hY_orth
  have himX : ∃ i j, (complexStiefelThreeTwoX i j).im ≠ 0 :=
    ⟨0, 0, by simp [complexStiefelThreeTwoX]⟩
  have himY : ∃ i j, (complexStiefelThreeTwoY i j).im ≠ 0 :=
    ⟨0, 0, by simp [complexStiefelThreeTwoY]⟩
  let d : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else 0
  have hd_nn (i : Fin 2) : 0 ≤ d i := by fin_cases i <;> norm_num [d]
  have hd_anti : Antitone d := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all [d]
  have hXY_diag :
      complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY =
        ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) *
          Matrix.diagonal (fun i ↦ (d i : ℂ)) *
          ((1 : unitaryGroup (Fin 2) ℂ) : Matrix (Fin 2) (Fin 2) ℂ) := by
    rw [hXY]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [d]
  have hsv (i : Fin 2) :
      (toEuclideanLin (complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY)).singularValues i =
        d i :=
    singularValues_toEuclideanLin_of_unitary_mul_diagonal_mul_unitary _ d hd_nn hd_anti 1 1
      hXY_diag i
  have hnot_anti : ¬ Antitone (fun i : Fin 2 ↦
      Real.arccos ((toEuclideanLin
        (complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY)).singularValues i)) := by
    intro hanti
    have h01 := hanti (by decide : (0 : Fin 2) ≤ 1)
    dsimp only at h01
    have h0 : (toEuclideanLin
        (complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY)).singularValues (0 : Fin 2) = 1 := by
      simpa [d] using hsv 0
    have h1 : (toEuclideanLin
        (complexStiefelThreeTwoXᴴ * complexStiefelThreeTwoY)).singularValues (1 : Fin 2) = 0 := by
      simpa [d] using hsv 1
    rw [h0, h1, Real.arccos_one, Real.arccos_zero] at h01
    linarith [Real.pi_pos]
  exact ⟨complexStiefelThreeTwoX, complexStiefelThreeTwoY, hX, hY, himX, himY, hnot_anti,
    antitone_arccos_singularValues_rev hX hY⟩

end

end

end Papers.arxiv_2601_04479
