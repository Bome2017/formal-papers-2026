module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yucheng Liu, Tak Shing Au Yeung, Eric T.
   Chung, Simon See, "Graph-Based Meshfree Multi-scale Coarse Space Approximation for Two-Level
   Schwarz Methods", arXiv:2603.26149, https://arxiv.org/abs/2603.26149. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Matrix.GrassmannMultiplier
public import PaperLib.NumericalAnalysis.LinearAlgebra.LowRankPreconditioning
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
public import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
public import Mathlib.Analysis.Matrix.Spectrum
public import TauCeti.Analysis.Matrix.Sqrt

import PaperLib.NumericalAnalysis.LinearAlgebra.Conditioning
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.Eigenvalues.OperatorNorm

/-!
# Coefficient-Weighted Subspace Distance, Split Coarse Projectors, and Local Multiscale Spaces

This module formalizes the local operator-theoretic and subspace-geometric foundations of the
two-level algebraic multiscale Schwarz method in `arXiv:2603.26149v1` under standard Lean axioms:
Euclidean subspace projectors (`euclidOrthSubspace`, `euclidSubspaceProjMat`), coefficient-weighted
subspace distance (`IsWeightedOrthonormalBasis`, `subspaceBasisDist`, `weightedSubspaceDist`),
$(\ker \tilde{B}, \mathrm{Im}\,\tilde{B})$-split coarse projectors (`nullComplement`,
`splitCoarseProj`), the local generalized spectral problem (`localBilinA`, `localBilinTilde`,
`whitenedSpectralOp`, `localGenEigenvalue`, `localGenEigenbasis`, `exactLocalMultiscaleSpace`),
and finite-dimensional sharpness witnesses for the two source discrepancies.

## Main declarations

- `Papers.«arxiv-2603.26149».euclidOrthSubspace`, `Papers.«arxiv-2603.26149».euclidSubspaceProjMat`
- `Papers.«arxiv-2603.26149».IsWeightedOrthonormalBasis`,
  `Papers.«arxiv-2603.26149».subspaceBasisDist`, `Papers.«arxiv-2603.26149».weightedSubspaceDist`,
  `Papers.«arxiv-2603.26149».weightedSubspaceDist_eq_subspaceBasisDist`,
  `Papers.«arxiv-2603.26149».weightedSubspaceDist_eq_zero_iff`,
  `Papers.«arxiv-2603.26149».weightedSubspaceDist_eq_zero_iff_eq_of_le_range`,
  `Papers.«arxiv-2603.26149».qNormSq_qOrthProj_sub_le`
- `Papers.«arxiv-2603.26149».nullComplement`, `Papers.«arxiv-2603.26149».splitCoarseProj`,
  `Papers.«arxiv-2603.26149».qNormSq_sub_splitCoarseProj_le_iff`,
  `Papers.«arxiv-2603.26149».rangeProj_mul_isWeightedOrthonormalBasis_and_dist_eq`
- `Papers.«arxiv-2603.26149».localBilinA`, `Papers.«arxiv-2603.26149».localBilinTilde`,
  `Papers.«arxiv-2603.26149».whitenedSpectralOp`, `Papers.«arxiv-2603.26149».localGenEigenvalue`,
  `Papers.«arxiv-2603.26149».localGenEigenbasis`,
  `Papers.«arxiv-2603.26149».exactLocalMultiscaleSpace`,
  `Papers.«arxiv-2603.26149».localBilinA_localGenEigenbasis_col`,
  `Papers.«arxiv-2603.26149».qNormSq_sub_qOrthProj_localGenEigenbasis_le`,
  `Papers.«arxiv-2603.26149».exists_pos_qNormSq_le_on_range`
- `Papers.«arxiv-2603.26149».errata_weightedSubspaceDist_zero_ne_fin_three`,
  `Papers.«arxiv-2603.26149».errata_euclidProj_fails_conddep_fin_two`

## Source correspondence

- `main.tex`, lines 347–366: `localBilinA`, `localBilinTilde`,
  `whitenedSpectralOp`, `localGenEigenvalue`, `localGenEigenbasis`, `exactLocalMultiscaleSpace`.
- `main.tex`, lines 516–549: `IsWeightedOrthonormalBasis`,
  `subspaceBasisDist`, `weightedSubspaceDist`, and metric properties.
- `main.tex`, lines 570–619: `nullComplement`, `splitCoarseProj`,
  `qNormSq_sub_splitCoarseProj_le_iff`.
- `main.tex`, lines 633–695:
  `qNormSq_sub_qOrthProj_localGenEigenbasis_le`, `exists_pos_qNormSq_le_on_range`,
  `qNormSq_qOrthProj_sub_le`, `qNormSq_sub_qOrthProj_perturbed_le`.
-/

@[expose] public section

open Matrix
open scoped Matrix MatrixOrder Matrix.Norms.Frobenius InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2603_26149

/-! ### 1. Euclidean Orthogonal Subspaces and Canonical Subspace Projection Matrices -/

section EuclideanProjectors

private lemma real_inner_toLp_eq_dotProduct {n : Type*} [Fintype n] (x y : n → ℝ) :
    ⟪WithLp.toLp 2 x, WithLp.toLp 2 y⟫_ℝ = dotProduct x y := by
  simp [PiLp.inner_apply, dotProduct, mul_comm]

private lemma norm_toLp_sq_eq_dotProduct {n : Type*} [Fintype n] (x : n → ℝ) :
    ‖WithLp.toLp 2 x‖ ^ 2 = dotProduct x x := by
  rw [← real_inner_self_eq_norm_sq, real_inner_toLp_eq_dotProduct]

private lemma dotProduct_self_eq_zero_iff {n : Type*} [Fintype n] {x : n → ℝ} :
    dotProduct x x = 0 ↔ x = 0 := by
  rw [← norm_toLp_sq_eq_dotProduct, sq_eq_zero_iff, norm_eq_zero]
  exact ⟨fun h ↦ congrArg (WithLp.ofLp (p := 2)) h, fun h ↦ by simp [h]⟩

private lemma isSymm_sqrt_real {n : Type*} [Fintype n] (A : Matrix n n ℝ) :
    (by classical exact (CFC.sqrt A).IsSymm) := by
  classical
  exact (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg A)).isHermitian.isSymm

/-- Every positive-definite matrix `B` has trivial kernel `LinearMap.ker B.mulVecLin = ⊥`. -/
theorem ker_mulVecLin_of_posDef {m : Type*} [Fintype m] {B : Matrix m m ℝ} (hB : B.PosDef) :
    LinearMap.ker B.mulVecLin = ⊥ := by
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply, Submodule.mem_bot]
  refine ⟨fun hx ↦ (Matrix.qNormSq_eq_zero_iff hB).mp ?_, fun hx ↦ by simp [hx]⟩
  rw [Matrix.qNormSq_def, Matrix.qInner_def, hx, dotProduct_zero]

/-- Euclidean orthogonal complement $\{x \in \mathbb{R}^m \mid \forall w \in W,\; w^\top x = 0\}$
of `W : Submodule ℝ (m → ℝ)`. -/
def euclidOrthSubspace {m : Type*} [Fintype m] (W : Submodule ℝ (m → ℝ)) :
    Submodule ℝ (m → ℝ) where
  carrier := {x | ∀ w ∈ W, dotProduct w x = 0}
  add_mem' hx hy w hw := by rw [dotProduct_add, hx w hw, hy w hw, add_zero]
  zero_mem' w _ := dotProduct_zero w
  smul_mem' _ _ hx w hw := by rw [dotProduct_smul, hx w hw, smul_zero]

/-- Definitional carrier characterization of `euclidOrthSubspace`. -/
theorem euclidOrthSubspace_def {m : Type*} [Fintype m] (W : Submodule ℝ (m → ℝ)) :
    (euclidOrthSubspace W : Set (m → ℝ)) = {x | ∀ w ∈ W, dotProduct w x = 0} := rfl

/-- Membership characterization for `euclidOrthSubspace`. -/
@[simp, grind =]
theorem mem_euclidOrthSubspace_iff {m : Type*} [Fintype m] {W : Submodule ℝ (m → ℝ)}
    {x : m → ℝ} : x ∈ euclidOrthSubspace W ↔ ∀ w ∈ W, dotProduct w x = 0 := Iff.rfl

/-- The Euclidean orthogonal complement of `⊥` is `⊤`. -/
@[simp, grind =]
theorem euclidOrthSubspace_bot {m : Type*} [Fintype m] :
    euclidOrthSubspace (⊥ : Submodule ℝ (m → ℝ)) = ⊤ := by ext x; simp

/-- Every subspace `W : Submodule ℝ (m → ℝ)` is disjoint from `euclidOrthSubspace W`. -/
theorem disjoint_euclidOrthSubspace {m : Type*} [Fintype m] (W : Submodule ℝ (m → ℝ)) :
    Disjoint W (euclidOrthSubspace W) :=
  Submodule.disjoint_def.mpr fun _ hx hxo ↦ dotProduct_self_eq_zero_iff.mp (hxo _ hx)

/-- For symmetric `M`, `euclidOrthSubspace (range M.mulVecLin) = ker M.mulVecLin`. -/
theorem euclidOrthSubspace_range_eq_ker {m : Type*} [Fintype m] {M : Matrix m m ℝ}
    (hM : M.IsSymm) :
    euclidOrthSubspace (LinearMap.range M.mulVecLin) = LinearMap.ker M.mulVecLin := by
  ext x; simp only [mem_euclidOrthSubspace_iff, LinearMap.mem_range, mulVecLin_apply,
    forall_exists_index, forall_apply_eq_imp_iff, LinearMap.mem_ker]
  refine ⟨fun h ↦ ?_, fun hx z ↦ ?_⟩
  · have hMx := h (M *ᵥ x)
    rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq] at hMx
    exact dotProduct_self_eq_zero_iff.mp hMx
  · rw [dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose, hM.eq, hx, zero_dotProduct]

/-- For symmetric `M`, `range M.mulVecLin` and `ker M.mulVecLin` are disjoint. -/
theorem disjoint_range_ker_of_isSymm {m : Type*} [Fintype m] {M : Matrix m m ℝ} (hM : M.IsSymm) :
    Disjoint (LinearMap.range M.mulVecLin) (LinearMap.ker M.mulVecLin) :=
  euclidOrthSubspace_range_eq_ker hM ▸ disjoint_euclidOrthSubspace _

/-- Canonical Euclidean orthogonal projection matrix onto `W : Submodule ℝ (n → ℝ)`. -/
noncomputable def euclidSubspaceProjMat {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℝ (n → ℝ)) : Matrix n n ℝ :=
  Matrix.toEuclideanLin.symm
    ((W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap).starProjection.toLinearMap)

/-- Definitional expansion of `euclidSubspaceProjMat`. -/
theorem euclidSubspaceProjMat_def {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℝ (n → ℝ)) :
    euclidSubspaceProjMat W =
      Matrix.toEuclideanLin.symm
        ((W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap).starProjection.toLinearMap) :=
  rfl

private lemma toEuclideanLin_euclidSubspaceProjMat {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℝ (n → ℝ)) :
    (euclidSubspaceProjMat W).toEuclideanLin =
      (W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap).starProjection.toLinearMap :=
  Matrix.toEuclideanLin.apply_symm_apply _

private lemma toLp_euclidSubspaceProjMat_mulVec {n : Type*} [Fintype n] [DecidableEq n]
    (W : Submodule ℝ (n → ℝ)) (x : n → ℝ) :
    WithLp.toLp 2 (euclidSubspaceProjMat W *ᵥ x) =
      (W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap).starProjection
        (WithLp.toLp 2 x) := by
  change (euclidSubspaceProjMat W).toEuclideanLin (WithLp.toLp 2 x) = _
  rw [toEuclideanLin_euclidSubspaceProjMat]; rfl

private lemma mem_map_toLp_iff {n : Type*} (W : Submodule ℝ (n → ℝ)) (x : n → ℝ) :
    WithLp.toLp 2 x ∈ W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap ↔ x ∈ W :=
  ⟨fun ⟨y, hy, heq⟩ ↦ (by exact congrArg (WithLp.ofLp (p := 2)) heq : y = x) ▸ hy,
    fun hx ↦ ⟨x, hx, rfl⟩⟩

private lemma mem_orthogonal_map_toLp_iff {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ))
    (z : n → ℝ) :
    WithLp.toLp 2 z ∈ (W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap)ᗮ ↔
      z ∈ euclidOrthSubspace W := by
  rw [Submodule.mem_orthogonal, mem_euclidOrthSubspace_iff]
  refine ⟨fun h w hw ↦ ?_, fun h u hu ↦ ?_⟩
  · rw [← real_inner_toLp_eq_dotProduct]; exact h (WithLp.toLp 2 w) ⟨w, hw, rfl⟩
  · obtain ⟨w, hw, rfl⟩ := hu; change ⟪WithLp.toLp 2 w, WithLp.toLp 2 z⟫_ℝ = 0
    rw [real_inner_toLp_eq_dotProduct]; exact h w hw

section ProjMatAPI
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- `euclidSubspaceProjMat W` is symmetric (`Pᵀ = P`). -/
theorem isSymm_euclidSubspaceProjMat (W : Submodule ℝ (n → ℝ)) :
    (euclidSubspaceProjMat W).IsSymm := by
  refine Matrix.IsHermitian.isSymm ?_
  rw [← Matrix.isSymmetric_toEuclideanLin_iff, toEuclideanLin_euclidSubspaceProjMat]
  exact Submodule.starProjection_isSymmetric _

/-- Transpose simplification for `euclidSubspaceProjMat`. -/
@[simp, grind =]
theorem transpose_euclidSubspaceProjMat (W : Submodule ℝ (n → ℝ)) :
    (euclidSubspaceProjMat W)ᵀ = euclidSubspaceProjMat W := (isSymm_euclidSubspaceProjMat W).eq

/-- `euclidSubspaceProjMat W` is idempotent: `P * P = P`. -/
@[simp, grind =]
theorem euclidSubspaceProjMat_mul_self (W : Submodule ℝ (n → ℝ)) :
    euclidSubspaceProjMat W * euclidSubspaceProjMat W = euclidSubspaceProjMat W := by
  apply Matrix.toEuclideanLin.injective
  rw [Matrix.toLpLin_mul_same, toEuclideanLin_euclidSubspaceProjMat]
  refine LinearMap.ext fun x ↦ ?_
  exact DFunLike.congr_fun
    (Submodule.isIdempotentElem_starProjection
      (W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap)).eq x

/-- Every projected vector `euclidSubspaceProjMat W *ᵥ x` belongs to `W`. -/
theorem euclidSubspaceProjMat_mulVec_mem (W : Submodule ℝ (n → ℝ)) (x : n → ℝ) :
    euclidSubspaceProjMat W *ᵥ x ∈ W := by
  rw [← mem_map_toLp_iff, toLp_euclidSubspaceProjMat_mulVec]
  exact Submodule.starProjection_apply_mem _ _

/-- `euclidSubspaceProjMat W` fixes every vector in `W`. -/
theorem euclidSubspaceProjMat_mulVec_of_mem {W : Submodule ℝ (n → ℝ)} {w : n → ℝ} (hw : w ∈ W) :
    euclidSubspaceProjMat W *ᵥ w = w := by
  have h : WithLp.toLp 2 (euclidSubspaceProjMat W *ᵥ w) = WithLp.toLp 2 w := by
    rw [toLp_euclidSubspaceProjMat_mulVec]
    exact Submodule.starProjection_eq_self_iff.mpr ((mem_map_toLp_iff W w).mpr hw)
  exact congrArg (WithLp.ofLp (p := 2)) h

/-- The column space of `euclidSubspaceProjMat W` is `W`. -/
@[simp, grind =]
theorem range_euclidSubspaceProjMat (W : Submodule ℝ (n → ℝ)) :
    LinearMap.range (euclidSubspaceProjMat W).mulVecLin = W := by
  ext w; simp only [LinearMap.mem_range, mulVecLin_apply]
  exact ⟨fun ⟨x, hx⟩ ↦ hx ▸ euclidSubspaceProjMat_mulVec_mem W x,
    fun hw ↦ ⟨w, euclidSubspaceProjMat_mulVec_of_mem hw⟩⟩

/-- The residual `x - euclidSubspaceProjMat W *ᵥ x` lies in `euclidOrthSubspace W`. -/
theorem sub_euclidSubspaceProjMat_mulVec_mem_orth (W : Submodule ℝ (n → ℝ)) (x : n → ℝ) :
    x - euclidSubspaceProjMat W *ᵥ x ∈ euclidOrthSubspace W := by
  rw [← mem_orthogonal_map_toLp_iff]
  change WithLp.toLp 2 x - WithLp.toLp 2 (euclidSubspaceProjMat W *ᵥ x) ∈ _
  rw [toLp_euclidSubspaceProjMat_mulVec]; exact Submodule.sub_starProjection_mem_orthogonal _

/-- Kernel characterization: `(∀ w ∈ W, dotProduct w z = 0) ↔ euclidSubspaceProjMat W *ᵥ z = 0`. -/
theorem euclidOrth_iff_euclidSubspaceProjMat_mulVec_eq_zero (W : Submodule ℝ (n → ℝ)) (z : n → ℝ) :
    (∀ w ∈ W, dotProduct w z = 0) ↔ euclidSubspaceProjMat W *ᵥ z = 0 := by
  rw [← mem_euclidOrthSubspace_iff, ← mem_orthogonal_map_toLp_iff,
    ← Submodule.starProjection_apply_eq_zero_iff, ← toLp_euclidSubspaceProjMat_mulVec]
  exact ⟨fun h ↦ congrArg (WithLp.ofLp (p := 2)) h, fun h ↦ by simp [h]⟩

/-- Uniqueness of the Euclidean orthogonal projection matrix among symmetric idempotent matrices. -/
theorem eq_euclidSubspaceProjMat_of_isSymm_idempotent_range {P : Matrix n n ℝ}
    {W : Submodule ℝ (n → ℝ)} (hSymm : P.IsSymm) (hIdem : P * P = P)
    (hRange : LinearMap.range P.mulVecLin = W) : P = euclidSubspaceProjMat W := by
  apply Matrix.toEuclideanLin.injective
  have hHerm : P.IsHermitian := by rwa [Matrix.IsHermitian, conjTranspose_eq_transpose_of_trivial]
  have hSymProj : P.toEuclideanLin.IsSymmetricProjection := by
    refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hHerm⟩
    change P.toEuclideanLin ∘ₗ P.toEuclideanLin = P.toEuclideanLin
    rw [← Matrix.toLpLin_mul_same, hIdem]
  obtain ⟨_, hEq⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp hSymProj
  have hRangeE : LinearMap.range P.toEuclideanLin =
      W.map (WithLp.linearEquiv 2 ℝ (n → ℝ)).symm.toLinearMap := by
    ext y; simp only [LinearMap.mem_range, Submodule.mem_map]
    refine ⟨fun ⟨x, hx⟩ ↦ ⟨P *ᵥ x.ofLp, hRange ▸ ⟨x.ofLp, rfl⟩, hx⟩, fun ⟨w, hw, hy⟩ ↦ ?_⟩
    obtain ⟨x, rfl⟩ := hRange ▸ hw; exact ⟨WithLp.toLp 2 x, hy⟩
  have hstar {U₁ U₂ : Submodule ℝ (EuclideanSpace ℝ n)}
      [U₁.HasOrthogonalProjection] [U₂.HasOrthogonalProjection] (h : U₁ = U₂) :
      U₁.starProjection.toLinearMap = U₂.starProjection.toLinearMap := by subst h; rfl
  rw [toEuclideanLin_euclidSubspaceProjMat, hEq]; exact hstar hRangeE

/-- Injectivity of `euclidSubspaceProjMat`. -/
@[simp, grind =]
theorem euclidSubspaceProjMat_inj {W₁ W₂ : Submodule ℝ (n → ℝ)} :
    euclidSubspaceProjMat W₁ = euclidSubspaceProjMat W₂ ↔ W₁ = W₂ :=
  ⟨fun h ↦ by rw [← range_euclidSubspaceProjMat W₁, ← range_euclidSubspaceProjMat W₂, h],
    fun h ↦ h ▸ rfl⟩

/-- Agreement of `euclidSubspaceProjMat` with `Matrix.orthonormalProjMat` on Stiefel bases. -/
theorem euclidSubspaceProjMat_eq_orthonormalProjMat {p : Type*} [Fintype p] [DecidableEq p]
    {U : Matrix n p ℝ} {W : Submodule ℝ (n → ℝ)}
    (hU : U ∈ Matrix.stiefelMatrixSet n p) (hW : LinearMap.range U.mulVecLin = W) :
    euclidSubspaceProjMat W = Matrix.orthonormalProjMat U := by
  symm; refine eq_euclidSubspaceProjMat_of_isSymm_idempotent_range
    (Matrix.isSymm_orthonormalProjMat U) (Matrix.orthonormalProjMat_mul_self hU) ?_
  rw [← hW]; refine le_antisymm ?_ ?_
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.orthonormalProjMat_def, mulVecLin_apply, ← mulVec_mulVec]; exact ⟨Uᵀ *ᵥ x, rfl⟩
  · rintro _ ⟨c, rfl⟩
    exact ⟨U *ᵥ c, by rw [mulVecLin_apply, mulVec_mulVec, Matrix.orthonormalProjMat_mul_stiefel hU,
      mulVecLin_apply]⟩

/-- Agreement of `Matrix.rangeProjector` (`A * A.pinv`) with `euclidSubspaceProjMat`. -/
theorem rangeProjector_eq_euclidSubspaceProjMat {m : Type*} [Fintype m] (A : Matrix n m ℝ) :
    A.rangeProjector = euclidSubspaceProjMat (LinearMap.range A.mulVecLin) := by
  refine eq_euclidSubspaceProjMat_of_isSymm_idempotent_range
    (Matrix.isSymm_rangeProjector A) (Matrix.rangeProjector_mul_self A) (le_antisymm ?_ ?_)
  · rintro _ ⟨x, rfl⟩
    rw [Matrix.rangeProjector_def, mulVecLin_apply, ← mulVec_mulVec]; exact ⟨A.pinv *ᵥ x, rfl⟩
  · rintro _ ⟨c, rfl⟩; exact ⟨A *ᵥ c, by simp [mulVec_mulVec]⟩

end ProjMatAPI

/-- Double orthogonal complement involution `euclidOrthSubspace (euclidOrthSubspace W) = W`. -/
@[simp, grind =]
theorem euclidOrthSubspace_euclidOrthSubspace {n : Type*} [Fintype n] (W : Submodule ℝ (n → ℝ)) :
    euclidOrthSubspace (euclidOrthSubspace W) = W := by
  classical
  refine le_antisymm (fun x hx ↦ ?_) (fun w hw y hy ↦ by rw [dotProduct_comm]; exact hy w hw)
  have horth := sub_euclidSubspaceProjMat_mulVec_mem_orth W x
  have hself : dotProduct (x - euclidSubspaceProjMat W *ᵥ x)
      (x - euclidSubspaceProjMat W *ᵥ x) = 0 := by
    rw [dotProduct_sub, hx _ horth, dotProduct_comm,
      horth _ (euclidSubspaceProjMat_mulVec_mem W x), sub_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero_iff.mp hself) ▸ euclidSubspaceProjMat_mulVec_mem W x

end EuclideanProjectors

/-! ### 2. Coefficient-Weighted Subspace Distance and Metric/Perturbation Properties -/

section WeightedSubspaceDistance

/-- A column matrix `Y : Matrix n p ℝ` is an `Atilde`-orthonormal basis of `X` if
`Matrix.IsQOrthonormal Atilde Y` and `LinearMap.range Y.mulVecLin = X`. -/
def IsWeightedOrthonormalBasis {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (Atilde : Matrix n n ℝ) (X : Submodule ℝ (n → ℝ)) (Y : Matrix n p ℝ) : Prop :=
  Matrix.IsQOrthonormal Atilde Y ∧ LinearMap.range Y.mulVecLin = X

/-- Definitional expansion of `IsWeightedOrthonormalBasis`. -/
theorem isWeightedOrthonormalBasis_def {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    (Atilde : Matrix n n ℝ) (X : Submodule ℝ (n → ℝ)) (Y : Matrix n p ℝ) :
    IsWeightedOrthonormalBasis Atilde X Y ↔
      Matrix.IsQOrthonormal Atilde Y ∧ LinearMap.range Y.mulVecLin = X := Iff.rfl

/-- Characterization of `IsWeightedOrthonormalBasis`. -/
@[simp, grind =]
theorem isWeightedOrthonormalBasis_iff {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {Atilde : Matrix n n ℝ} {X : Submodule ℝ (n → ℝ)} {Y : Matrix n p ℝ} :
    IsWeightedOrthonormalBasis Atilde X Y ↔
      Matrix.IsQOrthonormal Atilde Y ∧ LinearMap.range Y.mulVecLin = X := Iff.rfl

/-- Basis-level coefficient-weighted subspace distance
$\bigl(|p| - \|Y_1^\top \tilde{A} Y_2\|_{\mathrm{F}}^2\bigr)^{1/2}$. -/
noncomputable def subspaceBasisDist {n p : Type*} [Fintype n] [Fintype p]
    (Atilde : Matrix n n ℝ) (Y₁ Y₂ : Matrix n p ℝ) : ℝ :=
  Real.sqrt ((Fintype.card p : ℝ) - ‖Y₁ᵀ * Atilde * Y₂‖ ^ 2)

/-- Definitional expansion of `subspaceBasisDist`. -/
theorem subspaceBasisDist_def {n p : Type*} [Fintype n] [Fintype p]
    (Atilde : Matrix n n ℝ) (Y₁ Y₂ : Matrix n p ℝ) :
    subspaceBasisDist Atilde Y₁ Y₂ = Real.sqrt ((Fintype.card p : ℝ) - ‖Y₁ᵀ * Atilde * Y₂‖ ^ 2) :=
  rfl

/-- Canonical basis-free coefficient-weighted chordal subspace distance
$\frac{1}{\sqrt{2}} \|P_{\tilde{A}^{1/2} X_1} - P_{\tilde{A}^{1/2} X_2}\|_{\mathrm{F}}$. -/
noncomputable def weightedSubspaceDist {n : Type*} [Fintype n] [DecidableEq n]
    (Atilde : Matrix n n ℝ) (X₁ X₂ : Submodule ℝ (n → ℝ)) : ℝ :=
  (1 / Real.sqrt 2) *
    ‖euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin) -
      euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin)‖

/-- Definitional expansion of `weightedSubspaceDist`. -/
theorem weightedSubspaceDist_def {n : Type*} [Fintype n] [DecidableEq n]
    (Atilde : Matrix n n ℝ) (X₁ X₂ : Submodule ℝ (n → ℝ)) :
    weightedSubspaceDist Atilde X₁ X₂ =
      (1 / Real.sqrt 2) *
        ‖euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin) -
          euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin)‖ := rfl

section SqrtHelpers
variable {n : Type*} [Fintype n]

private lemma qNormSq_eq_norm_sqrt_mulVec_sq {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef)
    (v : n → ℝ) :
    Matrix.qNormSq Atilde v = (by classical exact ‖WithLp.toLp 2 (CFC.sqrt Atilde *ᵥ v)‖ ^ 2) := by
  classical
  rw [norm_toLp_sq_eq_dotProduct]
  conv_lhs => rw [Matrix.qNormSq_def, Matrix.qInner_def, ← CFC.sqrt_mul_sqrt_self Atilde hA.nonneg]
  rw [← mulVec_mulVec, dotProduct_mulVec, ← mulVec_transpose, (isSymm_sqrt_real Atilde).eq]

private lemma ker_sqrt_eq_ker {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef) :
    (by classical exact LinearMap.ker (CFC.sqrt Atilde).mulVecLin) =
      LinearMap.ker Atilde.mulVecLin := by
  classical
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ by
    rw [← CFC.sqrt_mul_sqrt_self Atilde hA.nonneg, ← mulVec_mulVec, hx, mulVec_zero], fun hx ↦ ?_⟩
  have h0 : ‖WithLp.toLp 2 (CFC.sqrt Atilde *ᵥ x)‖ ^ 2 = 0 := by
    rw [← qNormSq_eq_norm_sqrt_mulVec_sq hA, Matrix.qNormSq_def, Matrix.qInner_def, hx,
      dotProduct_zero]
  exact congrArg (WithLp.ofLp (p := 2)) (norm_eq_zero.mp (sq_eq_zero_iff.mp h0))

private lemma range_sqrt_eq_range {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef) :
    (by classical exact LinearMap.range (CFC.sqrt Atilde).mulVecLin) =
      LinearMap.range Atilde.mulVecLin := by
  classical
  rw [← euclidOrthSubspace_euclidOrthSubspace (LinearMap.range (CFC.sqrt Atilde).mulVecLin),
    ← euclidOrthSubspace_euclidOrthSubspace (LinearMap.range Atilde.mulVecLin),
    euclidOrthSubspace_range_eq_ker (isSymm_sqrt_real Atilde),
    euclidOrthSubspace_range_eq_ker hA.isHermitian.isSymm, ker_sqrt_eq_ker hA]

private lemma transpose_sqrt_mul_mul_sqrt_mul {p q : Type*} {Atilde : Matrix n n ℝ}
    (hA : Atilde.PosSemidef) (Y₁ : Matrix n p ℝ) (Y₂ : Matrix n q ℝ) :
    (by classical exact (CFC.sqrt Atilde * Y₁)ᵀ * (CFC.sqrt Atilde * Y₂)) =
      Y₁ᵀ * Atilde * Y₂ := by
  classical
  rw [transpose_mul, (isSymm_sqrt_real Atilde).eq, ← Matrix.mul_assoc,
    Matrix.mul_assoc Y₁ᵀ, CFC.sqrt_mul_sqrt_self Atilde hA.nonneg]

/-- Whitening an `Atilde`-orthonormal matrix `Y` by `CFC.sqrt Atilde` yields a Stiefel matrix. -/
theorem sqrt_mul_mem_stiefelMatrixSet {p : Type*} [DecidableEq p]
    {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef) {Y : Matrix n p ℝ}
    (hY : Matrix.IsQOrthonormal Atilde Y) :
    (by classical exact CFC.sqrt Atilde * Y) ∈ Matrix.stiefelMatrixSet n p := by
  classical
  rw [Matrix.mem_stiefelMatrixSet_iff, Matrix.isOrthonormalCols_iff,
    transpose_sqrt_mul_mul_sqrt_mul hA Y Y, (Matrix.isQOrthonormal_def Atilde Y).mp hY]

/-- Intertwining of `Matrix.qOrthProj` with `Matrix.orthonormalProjMat` via `CFC.sqrt Atilde`. -/
theorem sqrt_mul_qOrthProj {p : Type*} [Fintype p] {Atilde : Matrix n n ℝ}
    (hA : Atilde.PosSemidef) (Y : Matrix n p ℝ) :
    (by classical exact CFC.sqrt Atilde * Matrix.qOrthProj Atilde Y =
      Matrix.orthonormalProjMat (CFC.sqrt Atilde * Y) * CFC.sqrt Atilde) := by
  classical
  rw [Matrix.qOrthProj_def, Matrix.orthonormalProjMat_def, transpose_mul,
    (isSymm_sqrt_real Atilde).eq]
  calc CFC.sqrt Atilde * (Y * Yᵀ * Atilde)
      = CFC.sqrt Atilde * (Y * Yᵀ * (CFC.sqrt Atilde * CFC.sqrt Atilde)) := by
          rw [CFC.sqrt_mul_sqrt_self Atilde hA.nonneg]
    _ = CFC.sqrt Atilde * Y * (Yᵀ * CFC.sqrt Atilde) * CFC.sqrt Atilde := by
          simp only [Matrix.mul_assoc]
end SqrtHelpers

section DecidableCarrier
variable {n : Type*} [Fintype n] [DecidableEq n]

/-- For an `Atilde`-orthonormal basis `Y` of `X`, the Euclidean projector onto
`X.map (CFC.sqrt Atilde).mulVecLin` equals `Matrix.orthonormalProjMat (CFC.sqrt Atilde * Y)`. -/
theorem euclidSubspaceProjMat_map_sqrt_eq_orthonormalProjMat {p : Type*} [Fintype p]
    [DecidableEq p] {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef)
    {X : Submodule ℝ (n → ℝ)} {Y : Matrix n p ℝ} (hY : IsWeightedOrthonormalBasis Atilde X Y) :
    euclidSubspaceProjMat (X.map (CFC.sqrt Atilde).mulVecLin) =
      Matrix.orthonormalProjMat (CFC.sqrt Atilde * Y) := by
  refine euclidSubspaceProjMat_eq_orthonormalProjMat (sqrt_mul_mem_stiefelMatrixSet hA hY.1) ?_
  rw [← hY.2, Matrix.mulVecLin_mul, LinearMap.range_comp]

/-- Exact identification `weightedSubspaceDist Atilde X₁ X₂ = subspaceBasisDist Atilde Y₁ Y₂`. -/
theorem weightedSubspaceDist_eq_subspaceBasisDist {p : Type*} [Fintype p] [DecidableEq p]
    {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef) {X₁ X₂ : Submodule ℝ (n → ℝ)}
    {Y₁ Y₂ : Matrix n p ℝ} (hY₁ : IsWeightedOrthonormalBasis Atilde X₁ Y₁)
    (hY₂ : IsWeightedOrthonormalBasis Atilde X₂ Y₂) :
    weightedSubspaceDist Atilde X₁ X₂ = subspaceBasisDist Atilde Y₁ Y₂ := by
  have hid := Matrix.grassmannChordalDistSq_eq_two_mul_card_sub
    (sqrt_mul_mem_stiefelMatrixSet hA hY₁.1) (sqrt_mul_mem_stiefelMatrixSet hA hY₂.1)
  rw [transpose_sqrt_mul_mul_sqrt_mul hA Y₁ Y₂] at hid
  have hnn : 0 ≤ (Fintype.card p : ℝ) - ‖Y₁ᵀ * Atilde * Y₂‖ ^ 2 := by
    linarith [Matrix.grassmannChordalDistSq_nonneg (CFC.sqrt Atilde * Y₁) (CFC.sqrt Atilde * Y₂)]
  rw [weightedSubspaceDist_def, subspaceBasisDist_def,
    euclidSubspaceProjMat_map_sqrt_eq_orthonormalProjMat hA hY₁,
    euclidSubspaceProjMat_map_sqrt_eq_orthonormalProjMat hA hY₂,
    ← Matrix.grassmannProjDiff_eq_sub]
  refine (sq_eq_sq₀ (mul_nonneg (by positivity) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp ?_
  rw [mul_pow, div_pow, one_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2), Real.sq_sqrt hnn,
    ← Matrix.grassmannChordalDistSq_def, hid]; ring

/-- **Non-negativity** of `weightedSubspaceDist`. -/
theorem weightedSubspaceDist_nonneg (Atilde : Matrix n n ℝ) (X₁ X₂ : Submodule ℝ (n → ℝ)) :
    0 ≤ weightedSubspaceDist Atilde X₁ X₂ := mul_nonneg (by positivity) (norm_nonneg _)

/-- Self-distance vanishes: `weightedSubspaceDist Atilde X X = 0`. -/
@[simp, grind =]
theorem weightedSubspaceDist_self (Atilde : Matrix n n ℝ) (X : Submodule ℝ (n → ℝ)) :
    weightedSubspaceDist Atilde X X = 0 := by
  rw [weightedSubspaceDist_def, sub_self, norm_zero, mul_zero]

/-- **General positive-semidefinite zero-distance characterization**: when `Atilde.PosSemidef`,
`weightedSubspaceDist Atilde X₁ X₂ = 0 ↔ X₁ ⊔ ker Atilde = X₂ ⊔ ker Atilde`. -/
theorem weightedSubspaceDist_eq_zero_iff {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef)
    (X₁ X₂ : Submodule ℝ (n → ℝ)) :
    weightedSubspaceDist Atilde X₁ X₂ = 0 ↔
      X₁ ⊔ LinearMap.ker Atilde.mulVecLin = X₂ ⊔ LinearMap.ker Atilde.mulVecLin := by
  have hc : (1 / Real.sqrt 2 : ℝ) ≠ 0 := by positivity
  have hmap_ker : (LinearMap.ker (CFC.sqrt Atilde).mulVecLin).map (CFC.sqrt Atilde).mulVecLin =
      ⊥ := by
    ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_bot]
    exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy.symm.trans hz,
      fun hy ↦ ⟨0, map_zero _, (map_zero _).trans hy.symm⟩⟩
  rw [weightedSubspaceDist_def, mul_eq_zero, or_iff_right hc, norm_eq_zero, sub_eq_zero,
    euclidSubspaceProjMat_inj, ← ker_sqrt_eq_ker hA]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Submodule.comap_map_eq (CFC.sqrt Atilde).mulVecLin X₁,
      ← Submodule.comap_map_eq (CFC.sqrt Atilde).mulVecLin X₂, h]
  · simpa only [Submodule.map_sup, hmap_ker, sup_bot_eq] using
      congrArg (Submodule.map (CFC.sqrt Atilde).mulVecLin) h

/-- **Sharp positive definiteness on `Im(Atilde)`**: if `X₁, X₂ ≤ range Atilde.mulVecLin`, then
`weightedSubspaceDist Atilde X₁ X₂ = 0 ↔ X₁ = X₂`. -/
theorem weightedSubspaceDist_eq_zero_iff_eq_of_le_range {Atilde : Matrix n n ℝ}
    (hA : Atilde.PosSemidef) {X₁ X₂ : Submodule ℝ (n → ℝ)}
    (hX₁ : X₁ ≤ LinearMap.range Atilde.mulVecLin) (hX₂ : X₂ ≤ LinearMap.range Atilde.mulVecLin) :
    weightedSubspaceDist Atilde X₁ X₂ = 0 ↔ X₁ = X₂ := by
  rw [weightedSubspaceDist_eq_zero_iff hA]
  have hdisj := disjoint_range_ker_of_isSymm hA.isHermitian.isSymm
  refine ⟨fun hsup ↦ le_antisymm (fun x hx ↦ ?_) (fun x hx ↦ ?_), fun h ↦ h ▸ rfl⟩
  · obtain ⟨x₂, hx₂, k, hk, rfl⟩ := Submodule.mem_sup.mp (hsup ▸ Submodule.mem_sup_left hx)
    have hkR : k ∈ LinearMap.range Atilde.mulVecLin := by
      simpa only [add_sub_cancel_left] using Submodule.sub_mem _ (hX₁ hx) (hX₂ hx₂)
    simpa [Submodule.disjoint_def.mp hdisj k hkR hk] using hx₂
  · obtain ⟨x₁, hx₁, k, hk, rfl⟩ := Submodule.mem_sup.mp (hsup.symm ▸ Submodule.mem_sup_left hx)
    have hkR : k ∈ LinearMap.range Atilde.mulVecLin := by
      simpa only [add_sub_cancel_left] using Submodule.sub_mem _ (hX₂ hx) (hX₁ hx₁)
    simpa [Submodule.disjoint_def.mp hdisj k hkR hk] using hx₁

/-- **Unconditional positive definiteness** when `Atilde.PosDef`. -/
theorem weightedSubspaceDist_eq_zero_iff_of_posDef {Atilde : Matrix n n ℝ} (hA : Atilde.PosDef)
    (X₁ X₂ : Submodule ℝ (n → ℝ)) : weightedSubspaceDist Atilde X₁ X₂ = 0 ↔ X₁ = X₂ := by
  rw [weightedSubspaceDist_eq_zero_iff hA.posSemidef, ker_mulVecLin_of_posDef hA, sup_bot_eq,
    sup_bot_eq]

/-- **Symmetry** of `weightedSubspaceDist`. -/
theorem weightedSubspaceDist_comm (Atilde : Matrix n n ℝ) (X₁ X₂ : Submodule ℝ (n → ℝ)) :
    weightedSubspaceDist Atilde X₁ X₂ = weightedSubspaceDist Atilde X₂ X₁ := by
  rw [weightedSubspaceDist_def, weightedSubspaceDist_def, norm_sub_rev]

/-- **Triangle inequality** for `weightedSubspaceDist`. -/
theorem weightedSubspaceDist_triangle (Atilde : Matrix n n ℝ) (X₁ X₂ X₃ : Submodule ℝ (n → ℝ)) :
    weightedSubspaceDist Atilde X₁ X₃ ≤
      weightedSubspaceDist Atilde X₁ X₂ + weightedSubspaceDist Atilde X₂ X₃ := by
  rw [weightedSubspaceDist_def, weightedSubspaceDist_def, weightedSubspaceDist_def, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  set P₁ := euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin)
  set P₂ := euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin)
  set P₃ := euclidSubspaceProjMat (X₃.map (CFC.sqrt Atilde).mulVecLin)
  rw [show P₁ - P₃ = (P₁ - P₂) + (P₂ - P₃) by abel]; exact norm_add_le _ _

/-- Spectral-below-Frobenius bound on the whitened Euclidean projector difference. -/
theorem opNorm_whitened_proj_sub_sq_le (Atilde : Matrix n n ℝ) (X₁ X₂ : Submodule ℝ (n → ℝ)) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ)
        (euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin) -
          euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin))‖ ^ 2 ≤
      2 * weightedSubspaceDist Atilde X₁ X₂ ^ 2 := by
  set D := euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin) -
    euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin)
  have hfrob : ‖D‖ ^ 2 = 2 * weightedSubspaceDist Atilde X₁ X₂ ^ 2 := by
    rw [weightedSubspaceDist_def, mul_pow, div_pow, one_pow,
      Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; ring
  have heq : Matrix.toEuclideanCLM (𝕜 := ℝ) D =
      (Matrix.toEuclideanLin (𝕜 := ℝ) (m := n) (n := n)).trans
        LinearMap.toContinuousLinearMap D := by ext x; simp
  rw [← hfrob, heq]
  exact pow_le_pow_left₀ (norm_nonneg _) (Matrix.opNorm_toEuclideanLin_le_frobenius_norm D) 2

/-- **Projector perturbation bound in the `Atilde`-seminorm**. -/
theorem qNormSq_qOrthProj_sub_le {p₁ p₂ : Type*} [Fintype p₁] [DecidableEq p₁]
    [Fintype p₂] [DecidableEq p₂] {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef)
    {X₁ X₂ : Submodule ℝ (n → ℝ)} {T₁ : Matrix n p₁ ℝ} {T₂ : Matrix n p₂ ℝ}
    (hT₁ : IsWeightedOrthonormalBasis Atilde X₁ T₁)
    (hT₂ : IsWeightedOrthonormalBasis Atilde X₂ T₂) (v : n → ℝ) :
    Matrix.qNormSq Atilde ((Matrix.qOrthProj Atilde T₁ - Matrix.qOrthProj Atilde T₂) *ᵥ v) ≤
      2 * weightedSubspaceDist Atilde X₁ X₂ ^ 2 * Matrix.qNormSq Atilde v := by
  set D := euclidSubspaceProjMat (X₁.map (CFC.sqrt Atilde).mulVecLin) -
    euclidSubspaceProjMat (X₂.map (CFC.sqrt Atilde).mulVecLin)
  have hact : CFC.sqrt Atilde *ᵥ ((Matrix.qOrthProj Atilde T₁ - Matrix.qOrthProj Atilde T₂) *ᵥ v) =
      D *ᵥ (CFC.sqrt Atilde *ᵥ v) := by
    rw [mulVec_mulVec, Matrix.mul_sub, sqrt_mul_qOrthProj hA T₁, sqrt_mul_qOrthProj hA T₂,
      ← euclidSubspaceProjMat_map_sqrt_eq_orthonormalProjMat hA hT₁,
      ← euclidSubspaceProjMat_map_sqrt_eq_orthonormalProjMat hA hT₂,
      ← Matrix.sub_mul, ← mulVec_mulVec]
  rw [qNormSq_eq_norm_sqrt_mulVec_sq hA, qNormSq_eq_norm_sqrt_mulVec_sq hA, hact]
  let v₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Atilde *ᵥ v)
  have hv₀ : WithLp.toLp 2 (D *ᵥ (CFC.sqrt Atilde *ᵥ v)) = Matrix.toEuclideanCLM (𝕜 := ℝ) D v₀ := by
    simp [v₀]
  rw [hv₀]
  have hsq : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D v₀‖ ^ 2 ≤
      ‖Matrix.toEuclideanCLM (𝕜 := ℝ) D‖ ^ 2 * ‖v₀‖ ^ 2 := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) ((Matrix.toEuclideanCLM (𝕜 := ℝ) D).le_opNorm v₀) 2
  exact hsq.trans (mul_le_mul_of_nonneg_right (opNorm_whitened_proj_sub_sq_le Atilde X₁ X₂)
    (sq_nonneg _))

/-- **Perturbed coarse-space error bound** combining exact coarse approximation with norm
equivalence on `Im(Atilde)`. -/
theorem qNormSq_sub_qOrthProj_perturbed_le {p₁ p₂ : Type*} [Fintype p₁] [DecidableEq p₁]
    [Fintype p₂] [DecidableEq p₂] {B Atilde : Matrix n n ℝ}
    (hB : B.PosSemidef) (hA : Atilde.PosSemidef) {X₁ X₂ : Submodule ℝ (n → ℝ)}
    {T₁ : Matrix n p₁ ℝ} {T₂ : Matrix n p₂ ℝ}
    (hT₁ : IsWeightedOrthonormalBasis Atilde X₁ T₁) (hT₂ : IsWeightedOrthonormalBasis Atilde X₂ T₂)
    (hX₁ : X₁ ≤ LinearMap.range Atilde.mulVecLin) (hX₂ : X₂ ≤ LinearMap.range Atilde.mulVecLin)
    {τ M : ℝ} (hM_nn : 0 ≤ M)
    (hM : ∀ w ∈ LinearMap.range Atilde.mulVecLin,
      Matrix.qNormSq B w ≤ M * Matrix.qNormSq Atilde w) {v : n → ℝ}
    (hv : Matrix.qNormSq B (v - Matrix.qOrthProj Atilde T₁ *ᵥ v) ≤ τ * Matrix.qNormSq Atilde v) :
    Matrix.qNormSq B (v - Matrix.qOrthProj Atilde T₂ *ᵥ v) ≤
      (2 * τ + 4 * M * weightedSubspaceDist Atilde X₁ X₂ ^ 2) * Matrix.qNormSq Atilde v := by
  have hsplit : v - Matrix.qOrthProj Atilde T₂ *ᵥ v =
      (v - Matrix.qOrthProj Atilde T₁ *ᵥ v) +
        (Matrix.qOrthProj Atilde T₁ - Matrix.qOrthProj Atilde T₂) *ᵥ v := by
    rw [sub_mulVec]; abel
  have hmem : (Matrix.qOrthProj Atilde T₁ - Matrix.qOrthProj Atilde T₂) *ᵥ v ∈
      LinearMap.range Atilde.mulVecLin := by
    rw [sub_mulVec]; refine Submodule.sub_mem _ (hX₁ ?_) (hX₂ ?_)
    · rw [← hT₁.2, Matrix.qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]
      exact ⟨(T₁ᵀ * Atilde) *ᵥ v, rfl⟩
    · rw [← hT₂.2, Matrix.qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]
      exact ⟨(T₂ᵀ * Atilde) *ᵥ v, rfl⟩
  have hdecomp := Matrix.qNormSq_add_le_two_mul hB (v - Matrix.qOrthProj Atilde T₁ *ᵥ v)
    ((Matrix.qOrthProj Atilde T₁ - Matrix.qOrthProj Atilde T₂) *ᵥ v)
  have hpert := (hM _ hmem).trans
    (mul_le_mul_of_nonneg_left (qNormSq_qOrthProj_sub_le hA hT₁ hT₂ v) hM_nn)
  rw [hsplit]; linarith

end DecidableCarrier

/-- **Radicand non-negativity**: `0 ≤ |p| - ‖Y₁ᵀ * Atilde * Y₂‖ ^ 2`. -/
theorem card_sub_frobenius_norm_sq_nonneg {n p : Type*} [Fintype n] [Fintype p] [DecidableEq p]
    {Atilde : Matrix n n ℝ} (hA : Atilde.PosSemidef) {Y₁ Y₂ : Matrix n p ℝ}
    (hY₁ : Matrix.IsQOrthonormal Atilde Y₁) (hY₂ : Matrix.IsQOrthonormal Atilde Y₂) :
    0 ≤ (Fintype.card p : ℝ) - ‖Y₁ᵀ * Atilde * Y₂‖ ^ 2 := by
  classical
  have hid := Matrix.grassmannChordalDistSq_eq_two_mul_card_sub
    (sqrt_mul_mem_stiefelMatrixSet hA hY₁) (sqrt_mul_mem_stiefelMatrixSet hA hY₂)
  rw [transpose_sqrt_mul_mul_sqrt_mul hA Y₁ Y₂] at hid
  linarith [Matrix.grassmannChordalDistSq_nonneg (CFC.sqrt Atilde * Y₁) (CFC.sqrt Atilde * Y₂)]

/-- **Basis invariance** of `subspaceBasisDist` across `Atilde`-orthonormal bases. -/
theorem subspaceBasisDist_eq_of_isWeightedOrthonormalBasis {n p q : Type*} [Fintype n]
    [Fintype p] [DecidableEq p] [Fintype q] [DecidableEq q] {Atilde : Matrix n n ℝ}
    (hA : Atilde.PosSemidef) {X₁ X₂ : Submodule ℝ (n → ℝ)}
    {Y₁ Y₂ : Matrix n p ℝ} {Y₁' Y₂' : Matrix n q ℝ}
    (hY₁ : IsWeightedOrthonormalBasis Atilde X₁ Y₁) (hY₂ : IsWeightedOrthonormalBasis Atilde X₂ Y₂)
    (hY₁' : IsWeightedOrthonormalBasis Atilde X₁ Y₁')
    (hY₂' : IsWeightedOrthonormalBasis Atilde X₂ Y₂') :
    subspaceBasisDist Atilde Y₁ Y₂ = subspaceBasisDist Atilde Y₁' Y₂' := by
  classical
  rw [← weightedSubspaceDist_eq_subspaceBasisDist hA hY₁ hY₂,
    ← weightedSubspaceDist_eq_subspaceBasisDist hA hY₁' hY₂']

/-- **Counterexample on `Fin 3` to positive definiteness without `Im(Atilde)` containment**:
for the positive-semidefinite 3-node Neumann path Laplacian `Atilde`, `X₁` and `X₂` admit
`Atilde`-orthonormal bases `Y₁` and `Y₂` with `subspaceBasisDist = 0` and
`weightedSubspaceDist = 0`, yet `X₁ ≠ X₂`. -/
theorem errata_weightedSubspaceDist_zero_ne_fin_three :
    let Atilde : Matrix (Fin 3) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![-1, 2, -1], ![0, -1, 1]]
    let Y₁ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![1, 0, -1] i)
    let Y₂ : Matrix (Fin 3) (Fin 1) ℝ := Matrix.of fun i _ ↦ (1 / Real.sqrt 2) * (![2, 1, 0] i)
    let X₁ : Submodule ℝ (Fin 3 → ℝ) := LinearMap.range Y₁.mulVecLin
    let X₂ : Submodule ℝ (Fin 3 → ℝ) := LinearMap.range Y₂.mulVecLin
    Atilde.PosSemidef ∧ IsWeightedOrthonormalBasis Atilde X₁ Y₁ ∧
      IsWeightedOrthonormalBasis Atilde X₂ Y₂ ∧ subspaceBasisDist Atilde Y₁ Y₂ = 0 ∧
      weightedSubspaceDist Atilde X₁ X₂ = 0 ∧ X₁ ≠ X₂ := by
  intro Atilde Y₁ Y₂ X₁ X₂
  let Binc : Matrix (Fin 2) (Fin 3) ℝ := Matrix.of ![![1, -1, 0], ![0, 1, -1]]
  have hfac : Atilde = Bincᴴ * Binc := by
    ext i j; fin_cases i <;> fin_cases j <;>
      norm_num [Atilde, Binc, Matrix.mul_apply, Fin.sum_univ_two]
  have hpsd : Atilde.PosSemidef := hfac ▸ posSemidef_conjTranspose_mul_self Binc
  have hY₁_orth : Matrix.IsQOrthonormal Atilde Y₁ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [Atilde, Y₁, Matrix.mul_apply, Fin.sum_univ_three]
    ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hY₂_orth : Matrix.IsQOrthonormal Atilde Y₂ := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [Atilde, Y₂, Matrix.mul_apply, Fin.sum_univ_three]
    ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have hcross : Y₁ᵀ * Atilde * Y₂ = 1 := by
    ext i j; fin_cases i; fin_cases j
    simp [Atilde, Y₁, Y₂, Matrix.mul_apply, Fin.sum_univ_three]
    ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]; norm_num
  have h1norm : ‖(1 : Matrix (Fin 1) (Fin 1) ℝ)‖ ^ 2 = 1 := by
    rw [← real_inner_self_eq_norm_sq, Matrix.frobenius_inner_eq_trace_conjTranspose_mul]; simp
  have hbdist : subspaceBasisDist Atilde Y₁ Y₂ = 0 := by
    rw [subspaceBasisDist_def, hcross, h1norm, Fintype.card_fin, Nat.cast_one, sub_self,
      Real.sqrt_zero]
  have hwdist : weightedSubspaceDist Atilde X₁ X₂ = 0 := by
    rw [weightedSubspaceDist_eq_subspaceBasisDist hpsd ⟨hY₁_orth, rfl⟩ ⟨hY₂_orth, rfl⟩, hbdist]
  refine ⟨hpsd, ⟨hY₁_orth, rfl⟩, ⟨hY₂_orth, rfl⟩, hbdist, hwdist, fun heq ↦ ?_⟩
  obtain ⟨c, hc⟩ : Y₂ *ᵥ ![1] ∈ X₁ := heq ▸ ⟨![1], rfl⟩
  have hcoord := congrFun hc 1
  simp only [mulVecLin_apply, Y₁, Y₂, mulVec, dotProduct, of_apply, Fin.sum_univ_one, Fin.isValue,
    cons_val_one, cons_val_zero, mul_zero, zero_mul, mul_one] at hcoord
  linarith [show (0 : ℝ) < 1 / Real.sqrt 2 by positivity]

end WeightedSubspaceDistance

/-! ### 3. Kernel Complement, Split Coarse Projector, and Range-Reduction Equivalence -/

section SplitCoarseProjector

/-- Kernel-complement subspace $(\ker B \cap \ker \tilde{B})^\perp \cap \ker \tilde{B}$. -/
def nullComplement {m : Type*} [Fintype m] (B Btilde : Matrix m m ℝ) : Submodule ℝ (m → ℝ) :=
  euclidOrthSubspace (LinearMap.ker B.mulVecLin ⊓ LinearMap.ker Btilde.mulVecLin) ⊓
    LinearMap.ker Btilde.mulVecLin

/-- Definitional expansion of `nullComplement`. -/
theorem nullComplement_def {m : Type*} [Fintype m] (B Btilde : Matrix m m ℝ) :
    nullComplement B Btilde =
      euclidOrthSubspace (LinearMap.ker B.mulVecLin ⊓ LinearMap.ker Btilde.mulVecLin) ⊓
        LinearMap.ker Btilde.mulVecLin := rfl

/-- Membership characterization for `nullComplement`. -/
@[simp, grind =]
theorem mem_nullComplement_iff {m : Type*} [Fintype m] {B Btilde : Matrix m m ℝ} {x : m → ℝ} :
    x ∈ nullComplement B Btilde ↔
      (∀ w ∈ LinearMap.ker B.mulVecLin ⊓ LinearMap.ker Btilde.mulVecLin, dotProduct w x = 0) ∧
        Btilde *ᵥ x = 0 := Iff.rfl

/-- When `B.PosDef`, `nullComplement B Btilde` equals `LinearMap.ker Btilde.mulVecLin`. -/
theorem nullComplement_eq_ker_of_posDef {m : Type*} [Fintype m] {B : Matrix m m ℝ}
    (hB : B.PosDef) (Btilde : Matrix m m ℝ) :
    nullComplement B Btilde = LinearMap.ker Btilde.mulVecLin := by
  rw [nullComplement_def, ker_mulVecLin_of_posDef hB, bot_inf_eq, euclidOrthSubspace_bot,
    top_inf_eq]

/-- Subspaces `K ≤ ker Btilde` and `I ≤ range Btilde` of PSD `Btilde` are disjoint. -/
theorem disjoint_of_le_ker_of_le_range {m : Type*} [Fintype m] {Btilde : Matrix m m ℝ}
    (hBt : Btilde.PosSemidef) {K I : Submodule ℝ (m → ℝ)}
    (hK : K ≤ LinearMap.ker Btilde.mulVecLin) (hI : I ≤ LinearMap.range Btilde.mulVecLin) :
    Disjoint K I :=
  (disjoint_range_ker_of_isSymm hBt.isHermitian.isSymm).symm.mono hK hI

section SplitProjAPI

variable {m p : Type*} [Fintype m] [DecidableEq m] [Fintype p]

/-- The $(\ker \tilde{B}, \mathrm{Im}\,\tilde{B})$-split projector onto $K \oplus I$. -/
noncomputable def splitCoarseProj (Btilde : Matrix m m ℝ) (K : Submodule ℝ (m → ℝ))
    (T : Matrix m p ℝ) : Matrix m m ℝ :=
  euclidSubspaceProjMat K + Matrix.qOrthProj Btilde T

/-- Definitional expansion of `splitCoarseProj`. -/
theorem splitCoarseProj_def (Btilde : Matrix m m ℝ) (K : Submodule ℝ (m → ℝ)) (T : Matrix m p ℝ) :
    splitCoarseProj Btilde K T = euclidSubspaceProjMat K + Matrix.qOrthProj Btilde T := rfl

omit [DecidableEq m] in
private lemma qOrthProj_mulVec_eq_zero_of_mem_ker {Btilde : Matrix m m ℝ} (T : Matrix m p ℝ)
    {w : m → ℝ} (hw : w ∈ LinearMap.ker Btilde.mulVecLin) :
    Matrix.qOrthProj Btilde T *ᵥ w = 0 := by
  have hw0 : Btilde *ᵥ w = 0 := hw
  rw [Matrix.qOrthProj_def, ← mulVec_mulVec, hw0, mulVec_zero]

private lemma euclidSubspaceProjMat_mulVec_eq_zero_of_le_ker {Btilde : Matrix m m ℝ}
    (hBt : Btilde.IsSymm) {K : Submodule ℝ (m → ℝ)} (hK : K ≤ LinearMap.ker Btilde.mulVecLin)
    {v : m → ℝ} (hv : v ∈ LinearMap.range Btilde.mulVecLin) :
    euclidSubspaceProjMat K *ᵥ v = 0 := by
  rw [← euclidOrth_iff_euclidSubspaceProjMat_mulVec_eq_zero]; intro k hk
  have hk_orth : k ∈ euclidOrthSubspace (LinearMap.range Btilde.mulVecLin) := by
    rw [euclidOrthSubspace_range_eq_ker hBt]; exact hK hk
  rw [dotProduct_comm]; exact hk_orth v hv

/-- On `range Btilde`, `splitCoarseProj Btilde K T` acts as `Matrix.qOrthProj Btilde T`. -/
theorem splitCoarseProj_mulVec_of_mem_range {Btilde : Matrix m m ℝ} (hBt : Btilde.PosSemidef)
    {K : Submodule ℝ (m → ℝ)} (hK : K ≤ LinearMap.ker Btilde.mulVecLin) (T : Matrix m p ℝ)
    {v : m → ℝ} (hv : v ∈ LinearMap.range Btilde.mulVecLin) :
    splitCoarseProj Btilde K T *ᵥ v = Matrix.qOrthProj Btilde T *ᵥ v := by
  rw [splitCoarseProj_def, add_mulVec,
    euclidSubspaceProjMat_mulVec_eq_zero_of_le_ker hBt.isHermitian.isSymm hK hv, zero_add]

/-- On `ker Btilde.mulVecLin`, `splitCoarseProj Btilde K T` acts as `euclidSubspaceProjMat K`. -/
theorem splitCoarseProj_mulVec_of_mem_ker {Btilde : Matrix m m ℝ} (K : Submodule ℝ (m → ℝ))
    (T : Matrix m p ℝ) {w : m → ℝ} (hw : w ∈ LinearMap.ker Btilde.mulVecLin) :
    splitCoarseProj Btilde K T *ᵥ w = euclidSubspaceProjMat K *ᵥ w := by
  rw [splitCoarseProj_def, add_mulVec, qOrthProj_mulVec_eq_zero_of_mem_ker T hw, add_zero]

/-- Idempotence of `splitCoarseProj Btilde K T`. -/
theorem splitCoarseProj_mul_self [DecidableEq p] {Btilde : Matrix m m ℝ} (hBt : Btilde.PosSemidef)
    {K : Submodule ℝ (m → ℝ)} (hK : K ≤ LinearMap.ker Btilde.mulVecLin) {T : Matrix m p ℝ}
    (hI : LinearMap.range T.mulVecLin ≤ LinearMap.range Btilde.mulVecLin)
    (hT : Matrix.IsQOrthonormal Btilde T) :
    splitCoarseProj Btilde K T * splitCoarseProj Btilde K T = splitCoarseProj Btilde K T := by
  have hPK_PI : euclidSubspaceProjMat K * Matrix.qOrthProj Btilde T = 0 := by
    apply Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, zero_mulVec]
    refine euclidSubspaceProjMat_mulVec_eq_zero_of_le_ker hBt.isHermitian.isSymm hK (hI ?_)
    rw [Matrix.qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]; exact ⟨(Tᵀ * Btilde) *ᵥ x, rfl⟩
  have hPI_PK : Matrix.qOrthProj Btilde T * euclidSubspaceProjMat K = 0 := by
    apply Matrix.toLin'.injective (LinearMap.ext fun x ↦ ?_)
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec, zero_mulVec]
    exact qOrthProj_mulVec_eq_zero_of_mem_ker T (hK (euclidSubspaceProjMat_mulVec_mem K x))
  rw [splitCoarseProj_def, Matrix.add_mul, Matrix.mul_add, Matrix.mul_add,
    euclidSubspaceProjMat_mul_self, hT.qOrthProj_mul_self, hPK_PI, hPI_PK, add_zero, zero_add]

/-- The column space of `splitCoarseProj Btilde K T` equals `K ⊔ range T.mulVecLin`. -/
theorem range_splitCoarseProj [DecidableEq p] {Btilde : Matrix m m ℝ} (hBt : Btilde.PosSemidef)
    {K : Submodule ℝ (m → ℝ)} (hK : K ≤ LinearMap.ker Btilde.mulVecLin) {T : Matrix m p ℝ}
    (hI : LinearMap.range T.mulVecLin ≤ LinearMap.range Btilde.mulVecLin)
    (hT : Matrix.IsQOrthonormal Btilde T) :
    LinearMap.range (splitCoarseProj Btilde K T).mulVecLin = K ⊔ LinearMap.range T.mulVecLin := by
  refine le_antisymm ?_ (sup_le ?_ ?_)
  · rintro _ ⟨x, rfl⟩; rw [splitCoarseProj_def, mulVecLin_apply, add_mulVec]
    refine Submodule.add_mem_sup (euclidSubspaceProjMat_mulVec_mem K x) ?_
    rw [Matrix.qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]; exact ⟨(Tᵀ * Btilde) *ᵥ x, rfl⟩
  · intro k hk
    exact ⟨k, by rw [mulVecLin_apply, splitCoarseProj_mulVec_of_mem_ker K T (hK hk),
      euclidSubspaceProjMat_mulVec_of_mem hk]⟩
  · rintro _ ⟨c, rfl⟩; refine ⟨T *ᵥ c, ?_⟩
    have hc : T *ᵥ c ∈ LinearMap.range Btilde.mulVecLin := hI ⟨c, rfl⟩
    rw [mulVecLin_apply, mulVecLin_apply, splitCoarseProj_mulVec_of_mem_range hBt hK T hc,
      Matrix.qOrthProj_def, mulVec_mulVec, Matrix.mul_assoc, Matrix.mul_assoc,
      ← Matrix.mul_assoc Tᵀ Btilde T, (Matrix.isQOrthonormal_def Btilde T).mp hT, Matrix.mul_one]

/-- **Kernel residual absorption** into `ker B ⊓ ker Btilde` when
`nullComplement B Btilde ≤ K ≤ ker Btilde`. -/
theorem sub_splitCoarseProj_mulVec_mem_ker_inf {B Btilde : Matrix m m ℝ}
    {K : Submodule ℝ (m → ℝ)} (hK_low : nullComplement B Btilde ≤ K)
    (hK_high : K ≤ LinearMap.ker Btilde.mulVecLin) (T : Matrix m p ℝ)
    {w : m → ℝ} (hw : w ∈ LinearMap.ker Btilde.mulVecLin) :
    w - splitCoarseProj Btilde K T *ᵥ w ∈
      LinearMap.ker B.mulVecLin ⊓ LinearMap.ker Btilde.mulVecLin := by
  rw [splitCoarseProj_mulVec_of_mem_ker K T hw]
  set r := w - euclidSubspaceProjMat K *ᵥ w
  have hr_kerBt : r ∈ LinearMap.ker Btilde.mulVecLin :=
    Submodule.sub_mem _ hw (hK_high (euclidSubspaceProjMat_mulVec_mem K w))
  set N := LinearMap.ker B.mulVecLin ⊓ LinearMap.ker Btilde.mulVecLin
  set rN := euclidSubspaceProjMat N *ᵥ r
  set rPerp := r - rN
  have hrN_mem : rN ∈ N := euclidSubspaceProjMat_mulVec_mem N r
  have hrPerp_orthN : rPerp ∈ euclidOrthSubspace N := sub_euclidSubspaceProjMat_mulVec_mem_orth N r
  have hrPerp_K : rPerp ∈ K := hK_low ⟨hrPerp_orthN, Submodule.sub_mem _ hr_kerBt hrN_mem.2⟩
  have hdot_r : dotProduct rPerp r = 0 :=
    sub_euclidSubspaceProjMat_mulVec_mem_orth K w rPerp hrPerp_K
  have hdot_rN : dotProduct rPerp rN = 0 := by
    rw [dotProduct_comm]; exact hrPerp_orthN rN hrN_mem
  have hdot_self : dotProduct rPerp rPerp = 0 := by
    change dotProduct rPerp (r - rN) = 0; rw [dotProduct_sub, hdot_r, hdot_rN, sub_zero]
  exact sub_eq_zero.mp (dotProduct_self_eq_zero_iff.mp hdot_self) ▸ hrN_mem

/-- **Range-reduction equivalence for `splitCoarseProj`**. -/
theorem qNormSq_sub_splitCoarseProj_le_iff {B Btilde : Matrix m m ℝ}
    (hB : B.PosSemidef) (hBt : Btilde.PosSemidef) {K : Submodule ℝ (m → ℝ)}
    (hK_low : nullComplement B Btilde ≤ K) (hK_high : K ≤ LinearMap.ker Btilde.mulVecLin)
    (T : Matrix m p ℝ) (τ : ℝ) :
    (∀ u : m → ℝ,
        Matrix.qNormSq B (u - splitCoarseProj Btilde K T *ᵥ u) ≤ τ * Matrix.qNormSq Btilde u) ↔
      (∀ v ∈ LinearMap.range Btilde.mulVecLin,
        Matrix.qNormSq B (v - Matrix.qOrthProj Btilde T *ᵥ v) ≤ τ * Matrix.qNormSq Btilde v) := by
  refine ⟨fun hall v hv ↦ ?_, fun hrange u ↦ ?_⟩
  · rw [← splitCoarseProj_mulVec_of_mem_range hBt hK_high T hv]; exact hall v
  · set v := euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) *ᵥ u
    set w := u - v
    have hv_mem : v ∈ LinearMap.range Btilde.mulVecLin :=
      euclidSubspaceProjMat_mulVec_mem (LinearMap.range Btilde.mulVecLin) u
    have hw_ker : w ∈ LinearMap.ker Btilde.mulVecLin := by
      rw [← euclidOrthSubspace_range_eq_ker hBt.isHermitian.isSymm]
      exact sub_euclidSubspaceProjMat_mulVec_mem_orth (LinearMap.range Btilde.mulVecLin) u
    have hu_split : u = v + w := (add_sub_cancel v u).symm
    have herr_split : u - splitCoarseProj Btilde K T *ᵥ u =
        (v - Matrix.qOrthProj Btilde T *ᵥ v) + (w - splitCoarseProj Btilde K T *ᵥ w) := by
      conv_lhs => rw [hu_split]
      rw [mulVec_add, splitCoarseProj_mulVec_of_mem_range hBt hK_high T hv_mem]; abel
    have hrB : B *ᵥ (w - splitCoarseProj Btilde K T *ᵥ w) = 0 :=
      (sub_splitCoarseProj_mulVec_mem_ker_inf hK_low hK_high T hw_ker).1
    have hBtw : Btilde *ᵥ w = 0 := hw_ker
    have hLHS : Matrix.qNormSq B (u - splitCoarseProj Btilde K T *ᵥ u) =
        Matrix.qNormSq B (v - Matrix.qOrthProj Btilde T *ᵥ v) := by
      rw [herr_split, Matrix.qNormSq_add hB.isHermitian.isSymm]
      simp [Matrix.qNormSq_def, Matrix.qInner_def, hrB]
    have hRHS : Matrix.qNormSq Btilde u = Matrix.qNormSq Btilde v := by
      conv_lhs => rw [hu_split]
      rw [Matrix.qNormSq_add hBt.isHermitian.isSymm]
      simp [Matrix.qNormSq_def, Matrix.qInner_def, hBtw]
    rw [hLHS, hRHS]; exact hrange v hv_mem

/-- **Kernel-absorption projection into `Im(Btilde)`**. -/
theorem rangeProj_mul_isWeightedOrthonormalBasis_and_dist_eq [DecidableEq p]
    {Btilde : Matrix m m ℝ} (hBt : Btilde.PosSemidef) {Xhat : Submodule ℝ (m → ℝ)}
    {That : Matrix m p ℝ} (hThat : IsWeightedOrthonormalBasis Btilde Xhat That)
    (X : Submodule ℝ (m → ℝ)) :
    let PR := euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin)
    let That' := PR * That
    let Xhat' := LinearMap.range That'.mulVecLin
    Xhat' ≤ LinearMap.range Btilde.mulVecLin ∧ IsWeightedOrthonormalBasis Btilde Xhat' That' ∧
      LinearMap.ker Btilde.mulVecLin ⊔ Xhat = LinearMap.ker Btilde.mulVecLin ⊔ Xhat' ∧
      weightedSubspaceDist Btilde Xhat X = weightedSubspaceDist Btilde Xhat' X := by
  intro PR That' Xhat'
  have hPR_tr : PRᵀ = PR := transpose_euclidSubspaceProjMat _
  have hPR_Bt : PR * Btilde = Btilde := Matrix.toLin'.injective (LinearMap.ext fun x ↦ by
    simp only [Matrix.toLin'_apply, ← mulVec_mulVec]
    exact euclidSubspaceProjMat_mulVec_of_mem ⟨x, rfl⟩)
  have hBt_PR : Btilde * PR = Btilde := by
    simpa only [transpose_mul, hPR_tr, hBt.isHermitian.isSymm.eq] using congrArg transpose hPR_Bt
  have hle : Xhat' ≤ LinearMap.range Btilde.mulVecLin := by
    rintro _ ⟨c, rfl⟩; rw [mulVecLin_apply, ← mulVec_mulVec]
    exact euclidSubspaceProjMat_mulVec_mem (LinearMap.range Btilde.mulVecLin) (That *ᵥ c)
  have horth' : Matrix.IsQOrthonormal Btilde That' := by
    rw [Matrix.isQOrthonormal_def]
    calc (PR * That)ᵀ * Btilde * (PR * That)
        = Thatᵀ * (PR * Btilde * PR) * That := by
            rw [transpose_mul, hPR_tr]; simp [Matrix.mul_assoc]
      _ = 1 := by rw [hPR_Bt, hBt_PR, (Matrix.isQOrthonormal_def Btilde That).mp hThat.1]
  have hdiff_ker (c : p → ℝ) : That *ᵥ c - That' *ᵥ c ∈ LinearMap.ker Btilde.mulVecLin := by
    rw [← euclidOrthSubspace_range_eq_ker hBt.isHermitian.isSymm]
    simpa only [That', ← mulVec_mulVec] using
      sub_euclidSubspaceProjMat_mulVec_mem_orth (LinearMap.range Btilde.mulVecLin) (That *ᵥ c)
  have hsup : LinearMap.ker Btilde.mulVecLin ⊔ Xhat = LinearMap.ker Btilde.mulVecLin ⊔ Xhat' := by
    refine le_antisymm (sup_le le_sup_left ?_) (sup_le le_sup_left ?_)
    · rw [← hThat.2]; rintro _ ⟨c, rfl⟩
      rw [mulVecLin_apply, show That *ᵥ c = (That *ᵥ c - That' *ᵥ c) + That' *ᵥ c by abel]
      exact Submodule.add_mem_sup (hdiff_ker c) ⟨c, rfl⟩
    · rintro _ ⟨c, rfl⟩
      rw [mulVecLin_apply, show That' *ᵥ c = -(That *ᵥ c - That' *ᵥ c) + That *ᵥ c by abel]
      exact Submodule.add_mem_sup (Submodule.neg_mem _ (hdiff_ker c)) (hThat.2 ▸ ⟨c, rfl⟩)
  have hmap_eq : Xhat.map (CFC.sqrt Btilde).mulVecLin = Xhat'.map (CFC.sqrt Btilde).mulVecLin := by
    have hmap_ker : (LinearMap.ker (CFC.sqrt Btilde).mulVecLin).map (CFC.sqrt Btilde).mulVecLin =
        ⊥ := by
      ext y; simp only [Submodule.mem_map, LinearMap.mem_ker, Submodule.mem_bot]
      exact ⟨fun ⟨z, hz, hzy⟩ ↦ hzy.symm.trans hz,
        fun hy ↦ ⟨0, map_zero _, (map_zero _).trans hy.symm⟩⟩
    have hsup' : Xhat ⊔ LinearMap.ker (CFC.sqrt Btilde).mulVecLin =
        Xhat' ⊔ LinearMap.ker (CFC.sqrt Btilde).mulVecLin := by
      rw [ker_sqrt_eq_ker hBt, sup_comm Xhat, sup_comm Xhat', hsup]
    simpa only [Submodule.map_sup, hmap_ker, sup_bot_eq] using
      congrArg (Submodule.map (CFC.sqrt Btilde).mulVecLin) hsup'
  refine ⟨hle, ⟨horth', rfl⟩, hsup, ?_⟩
  rw [weightedSubspaceDist_def, weightedSubspaceDist_def, hmap_eq]

end SplitProjAPI

private lemma posDef_of_sq_fin2 {M : Matrix (Fin 2) (Fin 2) ℝ} (hH : M.IsHermitian) {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b)
    (hq : ∀ x : Fin 2 → ℝ, dotProduct x (M *ᵥ x) = a * (x 0 - x 1) ^ 2 + b * x 1 ^ 2) :
    M.PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hH fun x hx ↦ ?_
  rw [star_trivial, hq x]
  by_cases hx1 : x 1 = 0
  · have hx0 : x 0 ≠ 0 := fun h0 ↦ hx (by ext i; fin_cases i <;> assumption)
    have hpos : 0 < (x 0 - x 1) ^ 2 := by rw [hx1, sub_zero]; positivity
    nlinarith [mul_pos ha hpos, sq_nonneg (x 1)]
  · have hpos1 : 0 < x 1 ^ 2 := by positivity
    nlinarith [mul_pos hb hpos1, mul_nonneg ha.le (sq_nonneg (x 0 - x 1))]

/-- **Counterexample on `Fin 2` showing the Euclidean projector fails the range-reduction
equivalence**: `B` and `Btilde` are positive definite (`nullComplement B Btilde = ⊥ = K`), `T` is
`Btilde`-orthonormal spanning `I = span {![1, 1]}`, and `Matrix.qOrthProj Btilde T` satisfies the
bound with `τ = 1/4` on `range Btilde`, yet `P_euclid := euclidSubspaceProjMat (K ⊔ I)` at
`u = ![1, -1]` gives `2 > 7/4`. -/
theorem errata_euclidProj_fails_conddep_fin_two :
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1 / 4, -1 / 4], ![-1 / 4, 5 / 4]]
    let Btilde : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![1, -1], ![-1, 4]]
    let K : Submodule ℝ (Fin 2 → ℝ) := ⊥
    let T : Matrix (Fin 2) (Fin 1) ℝ := Matrix.of fun _ _ ↦ 1 / Real.sqrt 3
    let I : Submodule ℝ (Fin 2 → ℝ) := LinearMap.range T.mulVecLin
    let P_euclid := euclidSubspaceProjMat (K ⊔ I)
    let u : Fin 2 → ℝ := ![1, -1]
    B.PosDef ∧ Btilde.PosDef ∧ nullComplement B Btilde = ⊥ ∧
      I = Submodule.span ℝ {![1, 1]} ∧ IsWeightedOrthonormalBasis Btilde I T ∧
      (∀ v ∈ LinearMap.range Btilde.mulVecLin,
        Matrix.qNormSq B (v - Matrix.qOrthProj Btilde T *ᵥ v) ≤
          (1 / 4 : ℝ) * Matrix.qNormSq Btilde v) ∧
      Matrix.qNormSq B (u - P_euclid *ᵥ u) = 2 ∧
      (1 / 4 : ℝ) * Matrix.qNormSq Btilde u = 7 / 4 ∧
      (1 / 4 : ℝ) * Matrix.qNormSq Btilde u < Matrix.qNormSq B (u - P_euclid *ᵥ u) := by
  intro B Btilde K T I P_euclid u
  have hB_pd : B.PosDef := posDef_of_sq_fin2
    (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [B])
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (0 : ℝ) < 1)
    (fun x ↦ by simp [B, mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hBt_pd : Btilde.PosDef := posDef_of_sq_fin2
    (Matrix.IsHermitian.ext fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Btilde])
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 3)
    (fun x ↦ by simp [Btilde, mulVec, dotProduct, Fin.sum_univ_two]; ring)
  have hnull : nullComplement B Btilde = ⊥ := by
    rw [nullComplement_eq_ker_of_posDef hB_pd, ker_mulVecLin_of_posDef hBt_pd]
  have hT_orth : Matrix.IsQOrthonormal Btilde T := by
    rw [Matrix.isQOrthonormal_def]; ext i j; fin_cases i; fin_cases j
    simp [Btilde, T, Matrix.mul_apply, Fin.sum_univ_two]
    ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num
  have hI_span : I = Submodule.span ℝ {![1, 1]} := by
    ext x; simp only [I, LinearMap.mem_range, mulVecLin_apply, Submodule.mem_span_singleton]
    refine ⟨fun ⟨c, hc⟩ ↦ ⟨(1 / Real.sqrt 3) * c 0, ?_⟩, fun ⟨a, ha⟩ ↦ ⟨![Real.sqrt 3 * a], ?_⟩⟩
    · rw [← hc]; ext i; fin_cases i <;> simp [T, mulVec, dotProduct]
    · rw [← ha]; ext i; fin_cases i <;> simp [T, mulVec, dotProduct]
  have hPI_mat : Matrix.qOrthProj Btilde T = Matrix.of ![![0, 1], ![0, 1]] := by
    rw [Matrix.qOrthProj_def]; ext i j; fin_cases j
    · fin_cases i <;> simp [Btilde, T, Matrix.mul_apply, Fin.sum_univ_two]
    · fin_cases i <;>
        (simp only [Btilde, T, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_one, of_apply,
          transpose_apply, Fin.zero_eta, Fin.mk_one, Fin.isValue, cons_val_zero, cons_val_one]
         ring_nf; rw [inv_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]; norm_num)
  have hrange_bound : ∀ v ∈ LinearMap.range Btilde.mulVecLin,
      Matrix.qNormSq B (v - Matrix.qOrthProj Btilde T *ᵥ v) ≤
        (1 / 4 : ℝ) * Matrix.qNormSq Btilde v := by
    intro v _; rw [hPI_mat]
    simp only [Matrix.qNormSq_def, Matrix.qInner_def, B, Btilde, mulVec, dotProduct,
      Fin.sum_univ_two, of_apply, Pi.sub_apply, cons_val_zero, cons_val_one]
    nlinarith [sq_nonneg (v 1)]
  have hPu : P_euclid *ᵥ u = 0 := by
    dsimp only [P_euclid, K]
    rw [bot_sup_eq, hI_span, ← euclidOrth_iff_euclidSubspaceProjMat_mulVec_eq_zero]
    intro w hw; obtain ⟨a, rfl⟩ := Submodule.mem_span_singleton.mp hw
    simp [u, dotProduct, Fin.sum_univ_two]
  have hBu : Matrix.qNormSq B (u - P_euclid *ᵥ u) = 2 := by
    rw [hPu, sub_zero]
    simp [Matrix.qNormSq_def, Matrix.qInner_def, B, u, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  have hBtu : (1 / 4 : ℝ) * Matrix.qNormSq Btilde u = 7 / 4 := by
    simp [Matrix.qNormSq_def, Matrix.qInner_def, Btilde, u, mulVec, dotProduct, Fin.sum_univ_two]
    norm_num
  exact ⟨hB_pd, hBt_pd, hnull, hI_span, ⟨hT_orth, rfl⟩, hrange_bound, hBu, hBtu,
    by rw [hBu, hBtu]; norm_num⟩

end SplitCoarseProjector

/-! ### 4. Local Generalized Spectral Problem and Exact Multiscale Coarse Space -/

section LocalGeneralizedSpectralProblem

/-- Local right-hand-side bilinear form $\tilde{a}_i(u, v) = v^\top \tilde{B} u$. -/
def localBilinTilde {m : Type*} [Fintype m] (Btilde : Matrix m m ℝ) (u v : m → ℝ) : ℝ :=
  dotProduct v (Btilde *ᵥ u)

/-- Definitional expansion of `localBilinTilde`. -/
theorem localBilinTilde_def {m : Type*} [Fintype m] (Btilde : Matrix m m ℝ) (u v : m → ℝ) :
    localBilinTilde Btilde u v = dotProduct v (Btilde *ᵥ u) := rfl

private lemma isHermitian_pinv_sqrt {n : Type*} [Fintype n] (Btilde : Matrix n n ℝ) :
    (by classical exact (CFC.sqrt Btilde).pinv.IsHermitian) := by
  classical
  change ((CFC.sqrt Btilde).pinv)ᴴ = (CFC.sqrt Btilde).pinv
  rw [← Matrix.pinv_conjTranspose,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Btilde)).isHermitian.eq]

section SpectralDefsProj

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- Projected local stiffness bilinear form $a_i(u, v) = (\Pi v)^\top B (\Pi u)$. -/
noncomputable def localBilinA (B Btilde : Matrix n n ℝ) (u v : n → ℝ) : ℝ :=
  let P := euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin)
  dotProduct (P *ᵥ v) (B *ᵥ (P *ᵥ u))

/-- Definitional expansion of `localBilinA`. -/
theorem localBilinA_def (B Btilde : Matrix n n ℝ) (u v : n → ℝ) :
  localBilinA B Btilde u v =
    dotProduct (euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) *ᵥ v)
      (B *ᵥ (euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) *ᵥ u)) := rfl

/-- Moore–Penrose whitened symmetric spectral operator
$W(B, \tilde{B}) = (\tilde{B}^{1/2})^+ B (\tilde{B}^{1/2})^+$. -/
noncomputable def whitenedSpectralOp (B Btilde : Matrix n n ℝ) : Matrix n n ℝ :=
  (CFC.sqrt Btilde).pinv * B * (CFC.sqrt Btilde).pinv

/-- Definitional expansion of `whitenedSpectralOp`. -/
theorem whitenedSpectralOp_def (B Btilde : Matrix n n ℝ) :
    whitenedSpectralOp B Btilde = (CFC.sqrt Btilde).pinv * B * (CFC.sqrt Btilde).pinv := rfl

/-- `CFC.sqrt Btilde * (CFC.sqrt Btilde).pinv` equals `euclidSubspaceProjMat (range Btilde)`. -/
theorem sqrt_mul_pinv_eq_euclidSubspaceProjMat {Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) :
    CFC.sqrt Btilde * (CFC.sqrt Btilde).pinv =
      euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) := by
  rw [← Matrix.rangeProjector_def, rangeProjector_eq_euclidSubspaceProjMat,
    range_sqrt_eq_range hBtilde]

/-- `(CFC.sqrt Btilde).pinv * CFC.sqrt Btilde` equals `euclidSubspaceProjMat (range Btilde)`. -/
theorem pinv_sqrt_mul_eq_euclidSubspaceProjMat {Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) :
    (CFC.sqrt Btilde).pinv * CFC.sqrt Btilde =
      euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) := by
  rw [← (Matrix.isHermitian_pinv_mul (CFC.sqrt Btilde)).eq, Matrix.conjTranspose_mul,
    (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg Btilde)).isHermitian.eq,
    (isHermitian_pinv_sqrt Btilde).eq, sqrt_mul_pinv_eq_euclidSubspaceProjMat hBtilde]

/-- `whitenedSpectralOp B Btilde` is positive semidefinite whenever `B.PosSemidef`. -/
theorem posSemidef_whitenedSpectralOp {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) : (whitenedSpectralOp B Btilde).PosSemidef := by
  rw [whitenedSpectralOp_def]
  simpa only [(isHermitian_pinv_sqrt Btilde).eq] using
    hB.mul_mul_conjTranspose_same (CFC.sqrt Btilde).pinv

/-- `whitenedSpectralOp B Btilde` is Hermitian whenever `B.PosSemidef`. -/
theorem isHermitian_whitenedSpectralOp {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) : (whitenedSpectralOp B Btilde).IsHermitian :=
  (posSemidef_whitenedSpectralOp hB Btilde).isHermitian

end SpectralDefsProj

private lemma ker_pinv_sqrt_eq_ker {n : Type*} [Fintype n] {Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) :
    (by classical exact LinearMap.ker (CFC.sqrt Btilde).pinv.mulVecLin) =
      LinearMap.ker Btilde.mulVecLin := by
  classical
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply]
  refine ⟨fun hx ↦ ?_, fun hx ↦ ?_⟩
  · have hproj : euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) *ᵥ x = 0 := by
      rw [← sqrt_mul_pinv_eq_euclidSubspaceProjMat hBtilde, ← mulVec_mulVec, hx, mulVec_zero]
    have hx_orth : x ∈ euclidOrthSubspace (LinearMap.range Btilde.mulVecLin) := by
      rwa [mem_euclidOrthSubspace_iff, euclidOrth_iff_euclidSubspaceProjMat_mulVec_eq_zero]
    rwa [euclidOrthSubspace_range_eq_ker hBtilde.isHermitian.isSymm] at hx_orth
  · have hSx : CFC.sqrt Btilde *ᵥ x = 0 := by
      have hm : x ∈ LinearMap.ker (CFC.sqrt Btilde).mulVecLin := by rwa [ker_sqrt_eq_ker hBtilde]
      exact hm
    rw [← Matrix.pinv_mul_self_mul_pinv (CFC.sqrt Btilde), Matrix.mul_assoc,
      sqrt_mul_pinv_eq_euclidSubspaceProjMat hBtilde,
      ← pinv_sqrt_mul_eq_euclidSubspaceProjMat hBtilde, ← mulVec_mulVec, ← mulVec_mulVec, hSx,
      mulVec_zero, mulVec_zero]

private lemma range_pinv_sqrt_eq_range {n : Type*} [Fintype n] {Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) :
    (by classical exact LinearMap.range (CFC.sqrt Btilde).pinv.mulVecLin) =
      LinearMap.range Btilde.mulVecLin := by
  classical
  rw [← euclidOrthSubspace_euclidOrthSubspace (LinearMap.range (CFC.sqrt Btilde).pinv.mulVecLin),
    ← euclidOrthSubspace_euclidOrthSubspace (LinearMap.range Btilde.mulVecLin),
    euclidOrthSubspace_range_eq_ker (isHermitian_pinv_sqrt Btilde).isSymm,
    euclidOrthSubspace_range_eq_ker hBtilde.isHermitian.isSymm, ker_pinv_sqrt_eq_ker hBtilde]

section SpectralDefs

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- When `B.PosDef` and `Btilde.PosSemidef`, `ker (whitenedSpectralOp B Btilde) = ker Btilde`. -/
theorem ker_whitenedSpectralOp {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) :
    LinearMap.ker (whitenedSpectralOp B Btilde).mulVecLin = LinearMap.ker Btilde.mulVecLin := by
  rw [← ker_pinv_sqrt_eq_ker hBtilde]
  ext x; simp only [LinearMap.mem_ker, mulVecLin_apply, whitenedSpectralOp_def]
  refine ⟨fun hx ↦ (Matrix.qNormSq_eq_zero_iff hB).mp ?_,
    fun hx ↦ by rw [← mulVec_mulVec, hx, mulVec_zero]⟩
  rw [Matrix.qNormSq_def, Matrix.qInner_def, dotProduct_comm, dotProduct_mulVec,
    ← mulVec_transpose, (isHermitian_pinv_sqrt Btilde).isSymm.eq, dotProduct_comm, mulVec_mulVec,
    mulVec_mulVec, hx, dotProduct_zero]

/-- For `B.PosDef` and `Btilde.PosSemidef`, `range (whitenedSpectralOp B Btilde) = range Btilde`. -/
theorem range_whitenedSpectralOp {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) :
    LinearMap.range (whitenedSpectralOp B Btilde).mulVecLin =
      LinearMap.range Btilde.mulVecLin := by
  rw [← euclidOrthSubspace_euclidOrthSubspace
      (LinearMap.range (whitenedSpectralOp B Btilde).mulVecLin),
    ← euclidOrthSubspace_euclidOrthSubspace (LinearMap.range Btilde.mulVecLin),
    euclidOrthSubspace_range_eq_ker (isHermitian_whitenedSpectralOp hB.posSemidef Btilde).isSymm,
    euclidOrthSubspace_range_eq_ker hBtilde.isHermitian.isSymm, ker_whitenedSpectralOp hB hBtilde]

/-- When `B.PosDef` and `Btilde.PosSemidef`, `(whitenedSpectralOp B Btilde).rank = Btilde.rank`. -/
theorem rank_whitenedSpectralOp {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) : (whitenedSpectralOp B Btilde).rank = Btilde.rank := by
  change Module.finrank ℝ (LinearMap.range (whitenedSpectralOp B Btilde).mulVecLin) =
    Module.finrank ℝ (LinearMap.range Btilde.mulVecLin)
  rw [range_whitenedSpectralOp hB hBtilde]

/-- The `k`-th generalized eigenvalue (sorted non-increasingly) of `(B, Btilde)`. -/
noncomputable def localGenEigenvalue {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) (k : Fin (Fintype.card n)) : ℝ :=
  (isHermitian_whitenedSpectralOp hB Btilde).eigenvalues₀ k

/-- Definitional expansion of `localGenEigenvalue`. -/
theorem localGenEigenvalue_def {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) (k : Fin (Fintype.card n)) :
    localGenEigenvalue hB Btilde k = (isHermitian_whitenedSpectralOp hB Btilde).eigenvalues₀ k :=
  rfl

/-- Non-negativity of `localGenEigenvalue`. -/
theorem localGenEigenvalue_nonneg {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) (k : Fin (Fintype.card n)) : 0 ≤ localGenEigenvalue hB Btilde k :=
  (posSemidef_whitenedSpectralOp hB Btilde).eigenvalues₀_nonneg k

/-- Non-increasing order (`Antitone`) of `localGenEigenvalue`. -/
theorem localGenEigenvalue_antitone {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) : Antitone (localGenEigenvalue hB Btilde) :=
  (isHermitian_whitenedSpectralOp hB Btilde).eigenvalues₀_antitone

/-- Strict positivity of the top `Btilde.rank` generalized eigenvalues when `B.PosDef`. -/
theorem localGenEigenvalue_pos_of_lt_rank {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) {k : Fin (Fintype.card n)} (hk : k.1 < Btilde.rank) :
    0 < localGenEigenvalue hB.posSemidef Btilde k := by
  have hW_psd := posSemidef_whitenedSpectralOp hB.posSemidef Btilde
  refine lt_of_le_of_ne (localGenEigenvalue_nonneg hB.posSemidef Btilde k) fun h0 ↦ ?_
  have hle := (hW_psd.rank_le_iff_eigenvalues₀_eq_zero k.1).mpr fun i hi ↦
    le_antisymm ((hW_psd.isHermitian.eigenvalues₀_antitone hi).trans h0.symm.le)
      (hW_psd.eigenvalues₀_nonneg i)
  rw [rank_whitenedSpectralOp hB hBtilde] at hle; omega

/-- Sorted orthonormal eigenvector basis of `whitenedSpectralOp B Btilde`. -/
noncomputable def whitenedEigenvectorBasis {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) : OrthonormalBasis (Fin (Fintype.card n)) ℝ (EuclideanSpace ℝ n) :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_whitenedSpectralOp hB Btilde)).eigenvectorBasis finrank_euclideanSpace

private lemma whitenedSpectralOp_toEuclideanLin_eigenvector {B : Matrix n n ℝ}
    (hB : B.PosSemidef) (Btilde : Matrix n n ℝ) (j : Fin (Fintype.card n)) :
    (whitenedSpectralOp B Btilde).toEuclideanLin (whitenedEigenvectorBasis hB Btilde j) =
      localGenEigenvalue hB Btilde j • whitenedEigenvectorBasis hB Btilde j :=
  (Matrix.isSymmetric_toEuclideanLin_iff.mpr
    (isHermitian_whitenedSpectralOp hB Btilde)).apply_eigenvectorBasis finrank_euclideanSpace j

private lemma whitenedSpectralOp_mulVec_eigenvector {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) (j : Fin (Fintype.card n)) :
    whitenedSpectralOp B Btilde *ᵥ (whitenedEigenvectorBasis hB Btilde j).ofLp =
      localGenEigenvalue hB Btilde j • (whitenedEigenvectorBasis hB Btilde j).ofLp :=
  congrArg (WithLp.ofLp (p := 2)) (whitenedSpectralOp_toEuclideanLin_eigenvector hB Btilde j)

private lemma whitenedEigenvector_mem_range_of_lt_rank {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) {j : Fin (Fintype.card n)} (hj : j.1 < Btilde.rank) :
    (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp ∈ LinearMap.range Btilde.mulVecLin := by
  have hpos := localGenEigenvalue_pos_of_lt_rank hB hBtilde hj
  rw [← range_whitenedSpectralOp hB hBtilde]
  refine ⟨(localGenEigenvalue hB.posSemidef Btilde j)⁻¹ •
    (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp, ?_⟩
  rw [mulVecLin_apply, mulVec_smul, whitenedSpectralOp_mulVec_eigenvector hB.posSemidef Btilde j,
    smul_smul, inv_mul_cancel₀ hpos.ne', one_smul]

/-- Matrix of `nc` `Btilde`-orthonormal generalized eigenvectors for the top `nc` eigenvalues. -/
noncomputable def localGenEigenbasis {B Btilde : Matrix n n ℝ} (hB : B.PosDef) (nc : ℕ)
    (hnc : nc ≤ Btilde.rank) : Matrix n (Fin nc) ℝ :=
  Matrix.of fun i k ↦ ((CFC.sqrt Btilde).pinv *ᵥ
    (whitenedEigenvectorBasis hB.posSemidef Btilde
      (Fin.castLE (hnc.trans Btilde.rank_le_card_width) k)).ofLp) i

/-- Definitional expansion of `localGenEigenbasis`. -/
theorem localGenEigenbasis_def {B Btilde : Matrix n n ℝ} (hB : B.PosDef) (nc : ℕ)
    (hnc : nc ≤ Btilde.rank) :
    localGenEigenbasis hB nc hnc = Matrix.of fun i k ↦ ((CFC.sqrt Btilde).pinv *ᵥ
      (whitenedEigenvectorBasis hB.posSemidef Btilde
        (Fin.castLE (hnc.trans Btilde.rank_le_card_width) k)).ofLp) i := rfl

/-- Entrywise expansion of `localGenEigenbasis`. -/
@[simp, grind =]
theorem localGenEigenbasis_apply {B Btilde : Matrix n n ℝ} (hB : B.PosDef) (nc : ℕ)
    (hnc : nc ≤ Btilde.rank) (i : n) (k : Fin nc) :
    localGenEigenbasis hB nc hnc i k = ((CFC.sqrt Btilde).pinv *ᵥ
      (whitenedEigenvectorBasis hB.posSemidef Btilde
        (Fin.castLE (hnc.trans Btilde.rank_le_card_width) k)).ofLp) i := rfl

/-- Exact local generalized multiscale coarse space spanned by `localGenEigenbasis`. -/
noncomputable def exactLocalMultiscaleSpace {B Btilde : Matrix n n ℝ} (hB : B.PosDef) (nc : ℕ)
    (hnc : nc ≤ Btilde.rank) : Submodule ℝ (n → ℝ) :=
  LinearMap.range (localGenEigenbasis hB nc hnc).mulVecLin

/-- Definitional expansion of `exactLocalMultiscaleSpace`. -/
theorem exactLocalMultiscaleSpace_def {B Btilde : Matrix n n ℝ} (hB : B.PosDef) (nc : ℕ)
    (hnc : nc ≤ Btilde.rank) :
    exactLocalMultiscaleSpace hB nc hnc =
      LinearMap.range (localGenEigenbasis hB nc hnc).mulVecLin := rfl

private lemma sqrt_mul_localGenEigenbasis_col {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) (nc : ℕ) (hnc : nc ≤ Btilde.rank) (k : Fin nc) :
    (fun i ↦ (CFC.sqrt Btilde * localGenEigenbasis hB nc hnc) i k) =
      (whitenedEigenvectorBasis hB.posSemidef Btilde
        (Fin.castLE (hnc.trans Btilde.rank_le_card_width) k)).ofLp := by
  let j := Fin.castLE (hnc.trans Btilde.rank_le_card_width) k
  have hcol : (fun i ↦ (CFC.sqrt Btilde * localGenEigenbasis hB nc hnc) i k) =
      CFC.sqrt Btilde *ᵥ ((CFC.sqrt Btilde).pinv *ᵥ
        (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp) := by
    ext i; simp [j, Matrix.mul_apply, mulVec, dotProduct]
  rw [hcol, mulVec_mulVec, sqrt_mul_pinv_eq_euclidSubspaceProjMat hBtilde]
  exact euclidSubspaceProjMat_mulVec_of_mem
    (whitenedEigenvector_mem_range_of_lt_rank hB hBtilde (k.2.trans_le hnc))

/-- `exactLocalMultiscaleSpace` is contained in `LinearMap.range Btilde.mulVecLin`. -/
theorem exactLocalMultiscaleSpace_le_range {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) (nc : ℕ) (hnc : nc ≤ Btilde.rank) :
    exactLocalMultiscaleSpace hB nc hnc ≤ LinearMap.range Btilde.mulVecLin := by
  rintro _ ⟨c, rfl⟩
  have hfac : localGenEigenbasis hB nc hnc = (CFC.sqrt Btilde).pinv * Matrix.of fun i k ↦
      (whitenedEigenvectorBasis hB.posSemidef Btilde
        (Fin.castLE (hnc.trans Btilde.rank_le_card_width) k)).ofLp i := by
    ext i k; simp [Matrix.mul_apply, mulVec, dotProduct]
  rw [hfac, mulVecLin_apply, ← mulVec_mulVec, ← range_pinv_sqrt_eq_range hBtilde]; exact ⟨_, rfl⟩

/-- `localGenEigenbasis` is a `Btilde`-orthonormal basis of `exactLocalMultiscaleSpace`. -/
theorem isWeightedOrthonormalBasis_localGenEigenbasis {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) (nc : ℕ) (hnc : nc ≤ Btilde.rank) :
    IsWeightedOrthonormalBasis Btilde (exactLocalMultiscaleSpace hB nc hnc)
      (localGenEigenbasis hB nc hnc) := by
  let emb := Fin.castLE (hnc.trans Btilde.rank_le_card_width)
  refine ⟨?_, rfl⟩
  rw [Matrix.isQOrthonormal_def,
    ← transpose_sqrt_mul_mul_sqrt_mul hBtilde (localGenEigenbasis hB nc hnc)
      (localGenEigenbasis hB nc hnc)]
  ext k₁ k₂
  have hentry : ((CFC.sqrt Btilde * localGenEigenbasis hB nc hnc)ᵀ *
      (CFC.sqrt Btilde * localGenEigenbasis hB nc hnc)) k₁ k₂ =
      dotProduct (fun i ↦ (CFC.sqrt Btilde * localGenEigenbasis hB nc hnc) i k₁)
        (fun i ↦ (CFC.sqrt Btilde * localGenEigenbasis hB nc hnc) i k₂) := by
    simp only [Matrix.mul_apply, transpose_apply, dotProduct]
  rw [hentry, sqrt_mul_localGenEigenbasis_col hB hBtilde nc hnc k₁,
    sqrt_mul_localGenEigenbasis_col hB hBtilde nc hnc k₂, ← real_inner_toLp_eq_dotProduct]
  change ⟪whitenedEigenvectorBasis hB.posSemidef Btilde (emb k₁),
    whitenedEigenvectorBasis hB.posSemidef Btilde (emb k₂)⟫_ℝ = _
  rw [orthonormal_iff_ite.mp (whitenedEigenvectorBasis hB.posSemidef Btilde).orthonormal]
  have hinj : emb k₁ = emb k₂ ↔ k₁ = k₂ :=
    ⟨fun h ↦ Fin.ext (congrArg (fun x : Fin (Fintype.card n) ↦ x.1) h), fun h ↦ h ▸ rfl⟩
  simp [hinj, Matrix.one_apply]

/-- **Variational generalized eigenvalue equation** for columns of `localGenEigenbasis`. -/
theorem localBilinA_localGenEigenbasis_col {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) (nc : ℕ) (hnc : nc ≤ Btilde.rank) (k : Fin nc) (v : n → ℝ) :
    let psi_k := fun i ↦ localGenEigenbasis hB nc hnc i k
    let j := Fin.castLE (hnc.trans Btilde.rank_le_card_width) k
    localBilinA B Btilde psi_k v =
      localGenEigenvalue hB.posSemidef Btilde j * localBilinTilde Btilde psi_k v := by
  intro psi_k j
  have hpsi_eq : psi_k = (CFC.sqrt Btilde).pinv *ᵥ
      (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp := rfl
  have hPpsi : euclidSubspaceProjMat (LinearMap.range Btilde.mulVecLin) *ᵥ psi_k = psi_k := by
    refine euclidSubspaceProjMat_mulVec_of_mem ?_
    rw [hpsi_eq, ← range_pinv_sqrt_eq_range hBtilde]; exact ⟨_, rfl⟩
  have hSpsi : CFC.sqrt Btilde *ᵥ psi_k =
      (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp := by
    rw [hpsi_eq, mulVec_mulVec, sqrt_mul_pinv_eq_euclidSubspaceProjMat hBtilde]
    exact euclidSubspaceProjMat_mulVec_of_mem
      (whitenedEigenvector_mem_range_of_lt_rank hB hBtilde (k.2.trans_le hnc))
  have hLHS : localBilinA B Btilde psi_k v = localGenEigenvalue hB.posSemidef Btilde j *
      dotProduct (CFC.sqrt Btilde *ᵥ v) (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp := by
    rw [localBilinA_def, hPpsi, ← pinv_sqrt_mul_eq_euclidSubspaceProjMat hBtilde, ← mulVec_mulVec,
      hpsi_eq, dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
      (isHermitian_pinv_sqrt Btilde).isSymm.eq, dotProduct_comm, mulVec_mulVec, mulVec_mulVec,
      ← whitenedSpectralOp_def, whitenedSpectralOp_mulVec_eigenvector hB.posSemidef Btilde j,
      dotProduct_smul, smul_eq_mul]
  have hRHS : localBilinTilde Btilde psi_k v =
      dotProduct (CFC.sqrt Btilde *ᵥ v) (whitenedEigenvectorBasis hB.posSemidef Btilde j).ofLp := by
    conv_lhs =>
      rw [localBilinTilde_def, ← CFC.sqrt_mul_sqrt_self Btilde hBtilde.nonneg, ← mulVec_mulVec,
        hSpsi, dotProduct_mulVec, ← mulVec_transpose, (isSymm_sqrt_real Btilde).eq]
  rw [hLHS, hRHS]

private lemma qNormSq_eq_whitened_inner_of_mem_range {B Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) {w : n → ℝ} (hw : w ∈ LinearMap.range Btilde.mulVecLin) :
    Matrix.qNormSq B w = ⟪WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ w),
      (whitenedSpectralOp B Btilde).toEuclideanLin (WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ w))⟫_ℝ := by
  have hw_eq : w = (CFC.sqrt Btilde).pinv *ᵥ (CFC.sqrt Btilde *ᵥ w) := by
    rw [mulVec_mulVec, pinv_sqrt_mul_eq_euclidSubspaceProjMat hBtilde,
      euclidSubspaceProjMat_mulVec_of_mem hw]
  conv_lhs => rw [hw_eq]
  rw [Matrix.qNormSq_def, Matrix.qInner_def, real_inner_toLp_eq_dotProduct]
  change dotProduct ((CFC.sqrt Btilde).pinv *ᵥ (CFC.sqrt Btilde *ᵥ w))
      (B *ᵥ ((CFC.sqrt Btilde).pinv *ᵥ (CFC.sqrt Btilde *ᵥ w))) =
    dotProduct (CFC.sqrt Btilde *ᵥ w) (whitenedSpectralOp B Btilde *ᵥ (CFC.sqrt Btilde *ᵥ w))
  rw [whitenedSpectralOp_def, Matrix.mul_assoc, ← mulVec_mulVec, ← mulVec_mulVec,
    dotProduct_comm, dotProduct_mulVec, ← mulVec_transpose,
    (isHermitian_pinv_sqrt Btilde).isSymm.eq, dotProduct_comm]

private lemma inner_whitenedSpectralOp_eq_sum {B : Matrix n n ℝ} (hB : B.PosSemidef)
    (Btilde : Matrix n n ℝ) (u : EuclideanSpace ℝ n) :
    ⟪u, (whitenedSpectralOp B Btilde).toEuclideanLin u⟫_ℝ =
      ∑ j : Fin (Fintype.card n),
        localGenEigenvalue hB Btilde j * ⟪whitenedEigenvectorBasis hB Btilde j, u⟫_ℝ ^ 2 := by
  let b := whitenedEigenvectorBasis hB Btilde
  have hlin : (whitenedSpectralOp B Btilde).toEuclideanLin u =
      ∑ j : Fin (Fintype.card n), (⟪b j, u⟫_ℝ * localGenEigenvalue hB Btilde j) • b j := by
    conv_lhs => rw [← b.sum_repr' u]
    rw [map_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, whitenedSpectralOp_toEuclideanLin_eigenvector hB Btilde j, smul_smul]
  rw [hlin, inner_sum]; refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [inner_smul_right, real_inner_comm (b j) u]; ring

/-- **Exact coarse-space approximation bound** on `LinearMap.range Btilde.mulVecLin`. -/
theorem qNormSq_sub_qOrthProj_localGenEigenbasis_le {B Btilde : Matrix n n ℝ} (hB : B.PosDef)
    (hBtilde : Btilde.PosSemidef) {nc : ℕ} (hnc1 : 1 ≤ nc) (hnc : nc ≤ Btilde.rank) :
    let hidx : nc - 1 < Fintype.card n := by have := Btilde.rank_le_card_width; omega
    let τ := localGenEigenvalue hB.posSemidef Btilde ⟨nc - 1, hidx⟩
    0 < τ ∧ ∀ v ∈ LinearMap.range Btilde.mulVecLin,
      Matrix.qNormSq B (v - Matrix.qOrthProj Btilde (localGenEigenbasis hB nc hnc) *ᵥ v) ≤
        τ * Matrix.qNormSq Btilde v := by
  intro hidx τ
  let emb := Fin.castLE (hnc.trans Btilde.rank_le_card_width)
  have hlt_rk : (⟨nc - 1, hidx⟩ : Fin (Fintype.card n)).1 < Btilde.rank := by
    change nc - 1 < Btilde.rank; omega
  have hτ_pos : 0 < τ := localGenEigenvalue_pos_of_lt_rank hB hBtilde hlt_rk
  refine ⟨hτ_pos, fun v hv ↦ ?_⟩
  let Phi := localGenEigenbasis hB nc hnc
  let b := whitenedEigenvectorBasis hB.posSemidef Btilde
  let v₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ v)
  let e : n → ℝ := v - Matrix.qOrthProj Btilde Phi *ᵥ v
  let e₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ e)
  have he_mem : e ∈ LinearMap.range Btilde.mulVecLin := by
    refine Submodule.sub_mem _ hv (exactLocalMultiscaleSpace_le_range hB hBtilde nc hnc ?_)
    rw [exactLocalMultiscaleSpace_def, Matrix.qOrthProj_def, Matrix.mul_assoc, ← mulVec_mulVec]
    exact ⟨(Phiᵀ * Btilde) *ᵥ v, rfl⟩
  have hSe : CFC.sqrt Btilde *ᵥ e = CFC.sqrt Btilde *ᵥ v -
      (CFC.sqrt Btilde * Phi) *ᵥ ((CFC.sqrt Btilde * Phi)ᵀ *ᵥ (CFC.sqrt Btilde *ᵥ v)) := by
    calc CFC.sqrt Btilde *ᵥ e
        = CFC.sqrt Btilde *ᵥ v - (CFC.sqrt Btilde * Matrix.qOrthProj Btilde Phi) *ᵥ v := by
            dsimp [e]; rw [mulVec_sub, mulVec_mulVec]
      _ = CFC.sqrt Btilde *ᵥ v -
            (CFC.sqrt Btilde * Phi) *ᵥ ((CFC.sqrt Btilde * Phi)ᵀ *ᵥ (CFC.sqrt Btilde *ᵥ v)) := by
            rw [sqrt_mul_qOrthProj hBtilde Phi, Matrix.orthonormalProjMat_def, mulVec_mulVec,
              mulVec_mulVec]
  have hproj_sum : WithLp.toLp 2
      ((CFC.sqrt Btilde * Phi) *ᵥ ((CFC.sqrt Btilde * Phi)ᵀ *ᵥ (CFC.sqrt Btilde *ᵥ v))) =
      ∑ k : Fin nc, ⟪b (emb k), v₀⟫_ℝ • b (emb k) := by
    ext i; simp only [WithLp.ofLp_sum, Finset.sum_apply, WithLp.ofLp_smul, Pi.smul_apply,
      smul_eq_mul, mulVec]
    change ∑ k : Fin nc, (CFC.sqrt Btilde * Phi) i k *
      ((CFC.sqrt Btilde * Phi)ᵀ *ᵥ (CFC.sqrt Btilde *ᵥ v)) k = _
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    have hcol := sqrt_mul_localGenEigenbasis_col hB hBtilde nc hnc k
    have hinner_k : ((CFC.sqrt Btilde * Phi)ᵀ *ᵥ (CFC.sqrt Btilde *ᵥ v)) k = ⟪b (emb k), v₀⟫_ℝ := by
      change dotProduct (fun m ↦ (CFC.sqrt Btilde * Phi) m k) (CFC.sqrt Btilde *ᵥ v) = _
      rw [hcol, ← real_inner_toLp_eq_dotProduct]
    rw [congrFun hcol i, hinner_k, mul_comm]
  have he₀_eq : e₀ = v₀ - ∑ k : Fin nc, ⟪b (emb k), v₀⟫_ℝ • b (emb k) := by
    rw [← hproj_sum]; ext i; exact congrFun hSe i
  have hcoord (j : Fin (Fintype.card n)) :
      ⟪b j, e₀⟫_ℝ = if j.1 < nc then 0 else ⟪b j, v₀⟫_ℝ := by
    rw [he₀_eq, inner_sub_right, inner_sum]; split_ifs with hj
    · let k₀ : Fin nc := ⟨j.1, hj⟩
      have hsum_eq : (∑ k : Fin nc, ⟪b j, ⟪b (emb k), v₀⟫_ℝ • b (emb k)⟫_ℝ) = ⟪b j, v₀⟫_ℝ := by
        rw [Finset.sum_eq_single k₀]
        · have hk₀ : emb k₀ = j := Fin.ext rfl
          rw [inner_smul_right, hk₀, real_inner_self_eq_norm_sq, b.orthonormal.1 j, one_pow,
            mul_one]
        · intro k _ hk; rw [inner_smul_right, b.orthonormal.2, mul_zero]
          exact fun heq ↦ hk (Fin.ext (congrArg Fin.val heq).symm)
        · exact fun hmem ↦ False.elim (hmem (Finset.mem_univ k₀))
      rw [hsum_eq, sub_self]
    · have hsum_zero : (∑ k : Fin nc, ⟪b j, ⟪b (emb k), v₀⟫_ℝ • b (emb k)⟫_ℝ) = 0 := by
        refine Finset.sum_eq_zero fun k _ ↦ ?_
        rw [inner_smul_right, b.orthonormal.2, mul_zero]; intro heq
        have hlt : (emb k).1 < nc := k.2; rw [← heq] at hlt; exact hj hlt
      rw [hsum_zero, sub_zero]
  have hv₀_norm : ‖v₀‖ ^ 2 = ∑ j : Fin (Fintype.card n), ⟪b j, v₀⟫_ℝ ^ 2 := by
    simpa only [Real.norm_eq_abs, sq_abs, real_inner_comm] using (b.sum_sq_norm_inner_right v₀).symm
  rw [qNormSq_eq_whitened_inner_of_mem_range hBtilde he_mem,
    inner_whitenedSpectralOp_eq_sum hB.posSemidef Btilde e₀,
    qNormSq_eq_norm_sqrt_mulVec_sq hBtilde v,
    show WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ v) = v₀ from rfl, hv₀_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun j _ ↦ ?_
  change localGenEigenvalue hB.posSemidef Btilde j * ⟪b j, e₀⟫_ℝ ^ 2 ≤ _
  rw [hcoord j]; split_ifs with hj
  · rw [zero_pow (by norm_num), mul_zero]; exact mul_nonneg hτ_pos.le (sq_nonneg _)
  · have hj_ge : (⟨nc - 1, hidx⟩ : Fin (Fintype.card n)) ≤ j := by change nc - 1 ≤ j.1; omega
    exact mul_le_mul_of_nonneg_right
      (localGenEigenvalue_antitone hB.posSemidef Btilde hj_ge) (sq_nonneg _)

private lemma qNormSq_le_opNorm_whitenedSpectralOp_mul {B Btilde : Matrix n n ℝ}
    (hBtilde : Btilde.PosSemidef) {w : n → ℝ} (hw : w ∈ LinearMap.range Btilde.mulVecLin) :
    Matrix.qNormSq B w ≤ ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (whitenedSpectralOp B Btilde)‖ *
      Matrix.qNormSq Btilde w := by
  let w₀ : EuclideanSpace ℝ n := WithLp.toLp 2 (CFC.sqrt Btilde *ᵥ w)
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (whitenedSpectralOp B Btilde)
  rw [qNormSq_eq_whitened_inner_of_mem_range hBtilde hw, qNormSq_eq_norm_sqrt_mulVec_sq hBtilde w]
  calc ⟪w₀, T w₀⟫_ℝ ≤ ‖w₀‖ * ‖T w₀‖ := real_inner_le_norm w₀ (T w₀)
    _ ≤ ‖w₀‖ * (‖T‖ * ‖w₀‖) := mul_le_mul_of_nonneg_left (T.le_opNorm w₀) (norm_nonneg w₀)
    _ = ‖T‖ * ‖w₀‖ ^ 2 := by ring

/-- On `[Nonempty n]`, `localGenEigenvalue hB Btilde ⟨0, _⟩` bounds `qNormSq B` on
`range Btilde`. -/
theorem qNormSq_le_localGenEigenvalue_zero_mul [Nonempty n] {B Btilde : Matrix n n ℝ}
    (hB : B.PosSemidef) (hBtilde : Btilde.PosSemidef)
    {w : n → ℝ} (hw : w ∈ LinearMap.range Btilde.mulVecLin) :
    Matrix.qNormSq B w ≤
      localGenEigenvalue hB Btilde ⟨0, Fintype.card_pos⟩ * Matrix.qNormSq Btilde w := by
  have hop : ‖Matrix.toEuclideanCLM (𝕜 := ℝ) (whitenedSpectralOp B Btilde)‖ =
      localGenEigenvalue hB Btilde ⟨0, Fintype.card_pos⟩ := by
    open scoped Matrix.Norms.L2Operator in
    rw [Matrix.l2_opNorm_toEuclideanCLM]
    exact (posSemidef_whitenedSpectralOp hB Btilde).l2_opNorm_eq_eigenvalues₀_zero
  rw [← hop]; exact qNormSq_le_opNorm_whitenedSpectralOp_mul hBtilde hw

end SpectralDefs

/-- **Upper norm-equivalence bound on `Im(Btilde)`** for positive-semidefinite `B` and `Btilde`. -/
theorem exists_pos_qNormSq_le_on_range {n : Type*} [Fintype n] {B Btilde : Matrix n n ℝ}
    (hB : B.PosSemidef) (hBtilde : Btilde.PosSemidef) :
    ∃ M : ℝ, 0 < M ∧ ∀ w ∈ LinearMap.range Btilde.mulVecLin,
      Matrix.qNormSq B w ≤ M * Matrix.qNormSq Btilde w := by
  classical
  rcases isEmpty_or_nonempty n with hEmpty | hNe
  · exact ⟨1, zero_lt_one, fun w _ ↦ by simp [Subsingleton.elim w 0]⟩
  · refine ⟨1 + localGenEigenvalue hB Btilde ⟨0, Fintype.card_pos⟩,
      by linarith [localGenEigenvalue_nonneg hB Btilde ⟨0, Fintype.card_pos⟩], fun w hw ↦ ?_⟩
    exact (qNormSq_le_localGenEigenvalue_zero_mul hB hBtilde hw).trans
      (mul_le_mul_of_nonneg_right (by linarith) (Matrix.qNormSq_nonneg hBtilde w))

end LocalGeneralizedSpectralProblem
end Papers.arxiv_2603_26149
