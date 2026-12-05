module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Aada Hakula, Pauliina Hirvi, Nuutti Hyvönen,
   Altti Jääskeläinen, Ville Kolehmainen, "Projections for handling uncertainties and enabling
   domain truncation in diffuse optical tomography", arXiv:2604.26548 (v1),
   https://arxiv.org/abs/2604.26548. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.GeneralizedInverse
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Data.Matrix.ColumnRowPartitioned
public import TauCeti.Analysis.InnerProductSpace.SingularValues

import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Projection Operators for Uncertainty Mitigation and Domain Truncation in DOT

This module formalizes the projection constructions of Section 3 of A. Hakula, P. Hirvi,
N. Hyvönen, A. Jääskeläinen, and V. Kolehmainen, *Projections for handling uncertainties and
enabling domain truncation in diffuse optical tomography* (`arXiv:2604.26548v1`):

1. **Low-dimensional nuisance projections**: real symmetric idempotent matrices
   `IsOrthogonalProjectionMatrix`, the full-column-rank Gram orthogonal-complement projector
   `gramComplProj`, the rank-general Moore–Penrose orthogonal-complement projector
   `pinvComplProj`, their equivalence under column injectivity, nuisance annihilation, and the
   orthonormal-columns simplification `1 - V * Vᵀ`.
2. **High-dimensional nuisance subspaces and prior-weighted covariance operators**: the weighted
   nuisance Gram matrix `weightedNuisanceGram`, equivalence between squared singular values of
   `JTilde.toEuclideanLin` and sorted eigenvalues of `JTilde * JTildeᵀ`, top-`r` eigenvector
   matrix `principalEigenvectorMatrix`, principal orthogonal-complement projector
   `principalSubspaceProj`, exact nullspace dimension and rank, and the Courant–Fischer residual
   variance bound.
3. **Inaccurate forward operators and multi-parameter baseline uncertainty**: the Jacobian
   perturbation `jacobianDiff`, exact and surrogate model-discrepancy identities, and the summed
   prior-weighted difference operator `multiParamDiffGram` with simultaneous nullity for positive
   definite `A`.
4. **Combining multiple uncertainty projections**: the concatenated matrix
   `combinedUncertaintyMatrix`, unconditional annihilation of all uncertainty blocks via
   `pinvComplProj`, equivalence with `gramComplProj` under column linear independence, and a
   concrete non-degenerate `Fin 4` witness.

## Main declarations

- `Papers.arxiv_2604_26548.IsOrthogonalProjectionMatrix`,
  `Papers.arxiv_2604_26548.gramComplProj`,
  `Papers.arxiv_2604_26548.pinvComplProj`.
- `Papers.arxiv_2604_26548.weightedNuisanceGram`,
  `Papers.arxiv_2604_26548.principalEigenvectorMatrix`,
  `Papers.arxiv_2604_26548.principalSubspaceProj`.
- `Papers.arxiv_2604_26548.jacobianDiff`,
  `Papers.arxiv_2604_26548.multiParamDiffGram`.
- `Papers.arxiv_2604_26548.combinedUncertaintyMatrix`,
  `Papers.arxiv_2604_26548.combinedUncertainty_fin_four_witness`.

## Source correspondence

- `\label{sec:projections}`, `\label{eq:proj}`
  (`projection_manuscript_AH_NH_AJ.tex`, lines 234–249): `IsOrthogonalProjectionMatrix`,
  `gramComplProj`, `pinvComplProj`, `gramComplProj_eq_pinvComplProj`,
  `gramComplProj_mulVec_add_nuisance`, `gramComplProj_eq_of_transpose_mul_self`,
  `isOrthogonalProjectionMatrix_one_sub_mul_transpose`, `one_sub_mul_transpose_mul_self`.
- `\label{sec:high}` (`projection_manuscript_AH_NH_AJ.tex`, lines 250–258):
  `weightedNuisanceGram`, `sq_singularValues_toEuclideanLin_eq_eigenvalues₀`,
  `sq_singularValues_ne_zero_iff_eigenvalues₀_ne_zero`,
  `exists_sq_singularValues_eq_iff_exists_eigenvalues₀_eq`,
  `sq_singularValues_toEuclideanLin_eq_eigenvalues₀_weightedNuisanceGram_one`,
  `mul_transpose_toEuclideanLin_leftSingularVector`,
  `principalEigenvectorMatrix`, `principalSubspaceProj`,
  `finrank_ker_mulVecLin_principalSubspaceProj`,
  `residual_variance_bound_weightedNuisanceGram`.
- `\label{sec:uncertain}`, `\label{eq:sum_matrix}` (`projection_manuscript_AH_NH_AJ.tex`,
  lines 260–289): `jacobianDiff`, `mulVec_eq_jacobianDiff_add`,
  `mul_mulVec_eq_of_mul_jacobianDiff_eq_zero`, `surrogate_perturbation_error_mulVec`,
  `multiParamDiffGram`, `multiParamDiffGram_unique`,
  `mulVec_multiParamDiffGram_eq_zero_iff`.
- `\label{sec:combo}`, `\label{eq:manyP}` (`projection_manuscript_AH_NH_AJ.tex`, lines 291–300):
  `combinedUncertaintyMatrix`, `isOrthogonalProjectionMatrix_pinvComplProj_combined`,
  `pinvComplProj_combined_mul_left`, `pinvComplProj_combined_mul_middle`,
  `pinvComplProj_combined_mul_right`, `gramComplProj_combined_eq_pinvComplProj`,
  `combinedUncertainty_fin_four_witness`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2604_26548

open scoped InnerProductSpace Matrix

/-! ### Section 1: Orthogonal-complement projection matrices -/

section OrthogonalProjectionMatrix

variable {m : Type*} [Fintype m]

/-- A real square matrix `P` is an orthogonal projection matrix if it is symmetric (`Pᵀ = P`) and
idempotent (`P * P = P`). -/
def IsOrthogonalProjectionMatrix (P : Matrix m m ℝ) : Prop :=
  P.IsSymm ∧ P * P = P

/-- Definitional unfolding of `IsOrthogonalProjectionMatrix`. -/
theorem isOrthogonalProjectionMatrix_def (P : Matrix m m ℝ) :
    IsOrthogonalProjectionMatrix P ↔ P.IsSymm ∧ P * P = P := Iff.rfl

/-- Characterization of `IsOrthogonalProjectionMatrix P` as `P.IsSymm ∧ P * P = P`. -/
@[simp, grind =]
theorem isOrthogonalProjectionMatrix_iff {P : Matrix m m ℝ} :
    IsOrthogonalProjectionMatrix P ↔ P.IsSymm ∧ P * P = P := Iff.rfl

/-- Symmetry component of `IsOrthogonalProjectionMatrix`. -/
theorem IsOrthogonalProjectionMatrix.isSymm {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) : P.IsSymm := hP.1

/-- Idempotency component of `IsOrthogonalProjectionMatrix`. -/
theorem IsOrthogonalProjectionMatrix.mul_self {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) : P * P = P := hP.2

/-- The identity matrix is an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_one [DecidableEq m] :
    IsOrthogonalProjectionMatrix (1 : Matrix m m ℝ) :=
  ⟨Matrix.isSymm_one, Matrix.one_mul 1⟩

/-- The zero matrix is an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_zero :
    IsOrthogonalProjectionMatrix (0 : Matrix m m ℝ) :=
  ⟨Matrix.isSymm_zero, Matrix.zero_mul 0⟩

/-- If `P` is an orthogonal projection matrix, then so is its complement `1 - P`. -/
theorem IsOrthogonalProjectionMatrix.one_sub [DecidableEq m] {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) :
    IsOrthogonalProjectionMatrix (1 - P) := by
  refine ⟨Matrix.isSymm_one.sub hP.1, ?_⟩
  simp only [Matrix.sub_mul, Matrix.mul_sub, Matrix.one_mul, Matrix.mul_one, hP.2]
  abel

/-- A real orthogonal projection matrix is Hermitian. -/
theorem IsOrthogonalProjectionMatrix.isHermitian {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) : P.IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr hP.1

/-- Every orthogonal projection matrix is positive semidefinite. -/
theorem IsOrthogonalProjectionMatrix.posSemidef {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) : P.PosSemidef := by
  have h : Pᴴ * P = P := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, hP.1.eq, hP.2]
  simpa only [h] using Matrix.posSemidef_conjTranspose_mul_self P

/-- The Euclidean linear map of an orthogonal projection matrix is a symmetric projection. -/
theorem IsOrthogonalProjectionMatrix.toEuclideanLin_isSymmetricProjection [DecidableEq m]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjectionMatrix P) :
    P.toEuclideanLin.IsSymmetricProjection := by
  refine ⟨?_, Matrix.isSymmetric_toEuclideanLin_iff.mpr hP.isHermitian⟩
  rw [IsIdempotentElem, Module.End.mul_eq_comp, ← Matrix.toLpLin_mul_same, hP.2]

/-- The Euclidean linear map of an orthogonal projection matrix is the orthogonal projection onto
its range. -/
theorem IsOrthogonalProjectionMatrix.toEuclideanLin_eq_starProjection_range [DecidableEq m]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjectionMatrix P) :
    P.toEuclideanLin = (LinearMap.range P.toEuclideanLin).starProjection :=
  (LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    hP.toEuclideanLin_isSymmetricProjection).choose_spec

/-- Orthogonal projection matrices act as contractions on `EuclideanSpace ℝ m`. -/
theorem IsOrthogonalProjectionMatrix.norm_toEuclideanLin_le [DecidableEq m]
    {P : Matrix m m ℝ} (hP : IsOrthogonalProjectionMatrix P) (y : EuclideanSpace ℝ m) :
    ‖P.toEuclideanLin y‖ ≤ ‖y‖ := by
  obtain ⟨_, hproj⟩ := LinearMap.isSymmetricProjection_iff_eq_coe_starProjection_range.mp
    hP.toEuclideanLin_isSymmetricProjection
  rw [hproj]
  exact (LinearMap.range P.toEuclideanLin).norm_starProjection_apply_le y

/-- An orthogonal projection matrix equals its own Moore–Penrose pseudoinverse. -/
theorem IsOrthogonalProjectionMatrix.pinv_eq_self {P : Matrix m m ℝ}
    (hP : IsOrthogonalProjectionMatrix P) :
    Matrix.pinv P = P := by
  refine Matrix.pinv_eq_iff_isMoorePenroseInverse.mpr ?_
  rw [Matrix.isMoorePenroseInverse_iff, hP.2, hP.2]
  exact ⟨rfl, rfl, hP.isHermitian, hP.isHermitian⟩

end OrthogonalProjectionMatrix

section GramAndPinvProjections

variable {m K : Type*} [Fintype m] [DecidableEq m] [Fintype K]

/-- Gram orthogonal-complement projection matrix `1 - Jc * (Jcᵀ * Jc)⁻¹ * Jcᵀ` onto the
orthogonal complement of the column space of `Jc` when `Jc` has full column rank. -/
noncomputable def gramComplProj [DecidableEq K] (Jc : Matrix m K ℝ) : Matrix m m ℝ :=
  1 - Jc * (Jcᵀ * Jc)⁻¹ * Jcᵀ

/-- Definitional unfolding of `gramComplProj`. -/
theorem gramComplProj_def [DecidableEq K] (Jc : Matrix m K ℝ) :
    gramComplProj Jc = 1 - Jc * (Jcᵀ * Jc)⁻¹ * Jcᵀ := rfl

/-- Entrywise evaluation of `gramComplProj`. -/
@[simp, grind =]
theorem gramComplProj_apply [DecidableEq K] (Jc : Matrix m K ℝ) (i j : m) :
    gramComplProj Jc i j = ((1 : Matrix m m ℝ) - Jc * (Jcᵀ * Jc)⁻¹ * Jcᵀ) i j := rfl

/-- Action of `gramComplProj Jc` on coordinate vectors via `Matrix.mulVec`. -/
theorem gramComplProj_mulVec [DecidableEq K] (Jc : Matrix m K ℝ) (y : m → ℝ) :
    gramComplProj Jc *ᵥ y = y - Jc *ᵥ ((Jcᵀ * Jc)⁻¹ *ᵥ (Jcᵀ *ᵥ y)) := by
  rw [gramComplProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.mul_assoc,
    ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec]

/-- Rank-general Moore–Penrose orthogonal-complement projection matrix `1 - Jc * Matrix.pinv Jc`
onto the orthogonal complement of the column space of `Jc`. -/
noncomputable def pinvComplProj (Jc : Matrix m K ℝ) : Matrix m m ℝ :=
  1 - Jc * Matrix.pinv Jc

/-- Definitional unfolding of `pinvComplProj`. -/
theorem pinvComplProj_def (Jc : Matrix m K ℝ) :
    pinvComplProj Jc = 1 - Jc * Matrix.pinv Jc := rfl

/-- Entrywise evaluation of `pinvComplProj`. -/
@[simp, grind =]
theorem pinvComplProj_apply (Jc : Matrix m K ℝ) (i j : m) :
    pinvComplProj Jc i j = ((1 : Matrix m m ℝ) - Jc * Matrix.pinv Jc) i j := rfl

/-- For every matrix `Jc`, `pinvComplProj Jc` is an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_pinvComplProj (Jc : Matrix m K ℝ) :
    IsOrthogonalProjectionMatrix (pinvComplProj Jc) := by
  have hQ : IsOrthogonalProjectionMatrix (Jc * Matrix.pinv Jc) := by
    refine ⟨(Matrix.isHermitian_mul_pinv Jc).isSymm, ?_⟩
    rw [← Matrix.mul_assoc, Matrix.mul_pinv_mul_self]
  simpa only [pinvComplProj_def] using hQ.one_sub

/-- `pinvComplProj Jc` unconditionally annihilates `Jc` on the right. -/
@[simp]
theorem pinvComplProj_mul_self (Jc : Matrix m K ℝ) :
    pinvComplProj Jc * Jc = 0 := by
  rw [pinvComplProj_def, Matrix.sub_mul, Matrix.one_mul, Matrix.mul_pinv_mul_self, sub_self]

/-- `Jcᵀ` vanishes when multiplied on the right by `pinvComplProj Jc`. -/
@[simp]
theorem transpose_mul_pinvComplProj (Jc : Matrix m K ℝ) :
    Jcᵀ * pinvComplProj Jc = 0 := by
  have h := congrArg Matrix.transpose (pinvComplProj_mul_self Jc)
  rw [Matrix.transpose_mul, (isOrthogonalProjectionMatrix_pinvComplProj Jc).isSymm.eq,
    Matrix.transpose_zero] at h
  exact h

/-- The kernel of `(pinvComplProj Jc).mulVecLin` is exactly the column space of `Jc`. -/
theorem ker_mulVecLin_pinvComplProj (Jc : Matrix m K ℝ) :
    LinearMap.ker (pinvComplProj Jc).mulVecLin = LinearMap.range Jc.mulVecLin := by
  ext y
  rw [LinearMap.mem_ker, Matrix.mulVecLin_apply, LinearMap.mem_range]
  constructor
  · intro hy
    refine ⟨Matrix.pinv Jc *ᵥ y, ?_⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec]
    rw [pinvComplProj_def, Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_zero] at hy
    exact hy.symm
  · rintro ⟨c, rfl⟩
    rw [Matrix.mulVecLin_apply, Matrix.mulVec_mulVec, pinvComplProj_mul_self, Matrix.zero_mulVec]

/-- On `EuclideanSpace ℝ m`, `(pinvComplProj Jc).toEuclideanLin` equals the orthogonal projection
onto the orthogonal complement of the range of `Jc.toEuclideanLin`. -/
theorem toEuclideanLin_pinvComplProj [DecidableEq K] (Jc : Matrix m K ℝ) :
    (pinvComplProj Jc).toEuclideanLin = (LinearMap.range Jc.toEuclideanLin)ᗮ.starProjection := by
  refine LinearMap.ext fun y ↦ ?_
  refine (Submodule.eq_starProjection_of_mem_orthogonal
    (K := (LinearMap.range Jc.toEuclideanLin)ᗮ) ?_ ?_).symm
  · rw [Submodule.mem_orthogonal']
    intro w hw
    obtain ⟨c, rfl⟩ := hw
    have hadj : ⟪(pinvComplProj Jc).toEuclideanLin y, Jc.toEuclideanLin c⟫_ℝ =
        ⟪(Jcᵀ * pinvComplProj Jc).toEuclideanLin y, c⟫_ℝ := by
      rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply,
        ← Matrix.conjTranspose_eq_transpose_of_trivial Jc,
        Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.adjoint_inner_left]
    rw [hadj, transpose_mul_pinvComplProj, map_zero, LinearMap.zero_apply, inner_zero_left]
  · have hsub : y - (pinvComplProj Jc).toEuclideanLin y =
        Jc.toEuclideanLin ((Matrix.pinv Jc).toEuclideanLin y) := by
      rw [← LinearMap.comp_apply, ← Matrix.toLpLin_mul_same, pinvComplProj_def, map_sub,
        Matrix.toLpLin_one, LinearMap.sub_apply, LinearMap.id_apply, sub_sub_cancel]
    rw [hsub]
    exact Submodule.le_orthogonal_orthogonal _ (LinearMap.mem_range_self _ _)

/-- Unconditional nuisance cancellation for `pinvComplProj`. -/
theorem pinvComplProj_mulVec_add_nuisance {n : Type*} [Fintype n]
    (Jc : Matrix m K ℝ) (J : Matrix m n ℝ) (x : n → ℝ) (c : K → ℝ) (e : m → ℝ) :
    (pinvComplProj Jc).mulVec (J.mulVec x + Jc.mulVec c + e) =
      (pinvComplProj Jc * J).mulVec x + (pinvComplProj Jc).mulVec e := by
  simp_rw [Matrix.mulVec_add, Matrix.mulVec_mulVec, pinvComplProj_mul_self, Matrix.zero_mulVec,
    add_zero]

omit [DecidableEq m] in
/-- Over `ℝ`, `Jcᵀ * Jc` is a unit if and only if `Jc.mulVec` is injective. -/
theorem isUnit_transpose_mul_self_iff_mulVec_injective [DecidableEq K] (Jc : Matrix m K ℝ) :
    IsUnit (Jcᵀ * Jc) ↔ Function.Injective Jc.mulVec := by
  simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
    Matrix.isUnit_conjTranspose_mul_self_iff_mulVec_injective Jc

omit [DecidableEq m] in
/-- Over `ℝ`, `Jcᵀ * Jc` is positive definite if and only if `Jc.mulVec` is injective. -/
theorem posDef_transpose_mul_self_iff_mulVec_injective (Jc : Matrix m K ℝ) :
    (Jcᵀ * Jc).PosDef ↔ Function.Injective Jc.mulVec := by
  classical
  have hpsd : (Jcᵀ * Jc).PosSemidef := by
    simpa only [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_conjTranspose_mul_self Jc
  rw [hpsd.posDef_iff_isUnit, isUnit_transpose_mul_self_iff_mulVec_injective]

/-- When `Jc` has injective `mulVec` (full column rank), `gramComplProj Jc` coincides with
`pinvComplProj Jc`. -/
theorem gramComplProj_eq_pinvComplProj [DecidableEq K] {Jc : Matrix m K ℝ}
    (hJc : Function.Injective Jc.mulVec) :
    gramComplProj Jc = pinvComplProj Jc := by
  rw [gramComplProj_def, pinvComplProj_def, Matrix.pinv_eq_of_mulVec_injective hJc,
    Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.mul_assoc]

/-- When `Jcᵀ * Jc` is a unit, `gramComplProj Jc` coincides with `pinvComplProj Jc`. -/
theorem gramComplProj_eq_pinvComplProj_of_isUnit [DecidableEq K] {Jc : Matrix m K ℝ}
    (hJc : IsUnit (Jcᵀ * Jc)) :
    gramComplProj Jc = pinvComplProj Jc :=
  gramComplProj_eq_pinvComplProj ((isUnit_transpose_mul_self_iff_mulVec_injective Jc).mp hJc)

/-- When `Jcᵀ * Jc` is positive definite, `gramComplProj Jc` coincides with `pinvComplProj Jc`. -/
theorem gramComplProj_eq_pinvComplProj_of_posDef [DecidableEq K] {Jc : Matrix m K ℝ}
    (hJc : (Jcᵀ * Jc).PosDef) :
    gramComplProj Jc = pinvComplProj Jc :=
  gramComplProj_eq_pinvComplProj ((posDef_transpose_mul_self_iff_mulVec_injective Jc).mp hJc)

/-- Under full column rank, `gramComplProj Jc` is an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_gramComplProj [DecidableEq K] {Jc : Matrix m K ℝ}
    (hJc : Function.Injective Jc.mulVec) :
    IsOrthogonalProjectionMatrix (gramComplProj Jc) := by
  rw [gramComplProj_eq_pinvComplProj hJc]
  exact isOrthogonalProjectionMatrix_pinvComplProj Jc

/-- Under full column rank, `gramComplProj Jc * Jc = 0`. -/
theorem gramComplProj_mul_self [DecidableEq K] {Jc : Matrix m K ℝ}
    (hJc : Function.Injective Jc.mulVec) :
    gramComplProj Jc * Jc = 0 := by
  rw [gramComplProj_eq_pinvComplProj hJc]
  exact pinvComplProj_mul_self Jc

/-- Under full column rank, applying `gramComplProj Jc` to `J *ᵥ x + Jc *ᵥ c + e` eliminates the
nuisance component `Jc *ᵥ c`. -/
theorem gramComplProj_mulVec_add_nuisance [DecidableEq K] {n : Type*} [Fintype n]
    {Jc : Matrix m K ℝ} (hJc : Function.Injective Jc.mulVec)
    (J : Matrix m n ℝ) (x : n → ℝ) (c : K → ℝ) (e : m → ℝ) :
    (gramComplProj Jc).mulVec (J.mulVec x + Jc.mulVec c + e) =
      (gramComplProj Jc * J).mulVec x + (gramComplProj Jc).mulVec e := by
  rw [gramComplProj_eq_pinvComplProj hJc]
  exact pinvComplProj_mulVec_add_nuisance Jc J x c e

omit [DecidableEq m] in
/-- A matrix `V` with orthonormal columns (`Vᵀ * V = 1`) has injective `mulVec`. -/
theorem mulVec_injective_of_transpose_mul_self_eq_one [DecidableEq K] {V : Matrix m K ℝ}
    (hV : Vᵀ * V = 1) : Function.Injective V.mulVec := by
  intro x y hxy
  have h := congrArg Vᵀ.mulVec hxy
  simpa only [Matrix.mulVec_mulVec, hV, Matrix.one_mulVec] using h

/-- For `V` with orthonormal columns (`Vᵀ * V = 1`), `gramComplProj V` simplifies to
`1 - V * Vᵀ`. -/
theorem gramComplProj_eq_of_transpose_mul_self [DecidableEq K] {V : Matrix m K ℝ}
    (hV : Vᵀ * V = 1) :
    gramComplProj V = 1 - V * Vᵀ := by
  rw [gramComplProj_def, hV, inv_one, Matrix.mul_one]

/-- For `V` with orthonormal columns (`Vᵀ * V = 1`), `pinvComplProj V` simplifies to
`1 - V * Vᵀ`. -/
theorem pinvComplProj_eq_of_transpose_mul_self [DecidableEq K] {V : Matrix m K ℝ}
    (hV : Vᵀ * V = 1) :
    pinvComplProj V = 1 - V * Vᵀ := by
  rw [← gramComplProj_eq_pinvComplProj (mulVec_injective_of_transpose_mul_self_eq_one hV),
    gramComplProj_eq_of_transpose_mul_self hV]

/-- For `V` with orthonormal columns (`Vᵀ * V = 1`), `1 - V * Vᵀ` is an orthogonal projection
matrix. -/
theorem isOrthogonalProjectionMatrix_one_sub_mul_transpose [DecidableEq K] {V : Matrix m K ℝ}
    (hV : Vᵀ * V = 1) :
    IsOrthogonalProjectionMatrix (1 - V * Vᵀ) := by
  have hP : IsOrthogonalProjectionMatrix (V * Vᵀ) := by
    refine ⟨?_, ?_⟩
    · rw [Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]
    · calc
        (V * Vᵀ) * (V * Vᵀ) = V * (Vᵀ * V) * Vᵀ := by simp only [Matrix.mul_assoc]
        _ = V * Vᵀ := by rw [hV, Matrix.mul_one]
  exact hP.one_sub

/-- For `V` with orthonormal columns (`Vᵀ * V = 1`), `(1 - V * Vᵀ) * V = 0`. -/
theorem one_sub_mul_transpose_mul_self [DecidableEq K] {V : Matrix m K ℝ} (hV : Vᵀ * V = 1) :
    (1 - V * Vᵀ) * V = 0 := by
  rw [Matrix.sub_mul, Matrix.one_mul, Matrix.mul_assoc, hV, Matrix.mul_one, sub_self]

end GramAndPinvProjections

/-! ### Section 2: High-dimensional nuisance subspaces and weighted covariance operators -/

section WeightedNuisanceGram

variable {m nTilde : Type*} [Fintype nTilde]

/-- Prior-weighted nuisance Gram matrix `JTilde * ATilde * JTildeᵀ`. -/
def weightedNuisanceGram (JTilde : Matrix m nTilde ℝ)
    (ATilde : Matrix nTilde nTilde ℝ) : Matrix m m ℝ :=
  JTilde * ATilde * JTildeᵀ

/-- Definitional unfolding of `weightedNuisanceGram`. -/
theorem weightedNuisanceGram_def (JTilde : Matrix m nTilde ℝ)
    (ATilde : Matrix nTilde nTilde ℝ) :
    weightedNuisanceGram JTilde ATilde = JTilde * ATilde * JTildeᵀ := rfl

/-- Entrywise evaluation of `weightedNuisanceGram`. -/
@[simp, grind =]
theorem weightedNuisanceGram_apply (JTilde : Matrix m nTilde ℝ)
    (ATilde : Matrix nTilde nTilde ℝ) (i j : m) :
    weightedNuisanceGram JTilde ATilde i j = (JTilde * ATilde * JTildeᵀ) i j := rfl

/-- With identity prior weight `1`, `weightedNuisanceGram JTilde 1` reduces to
`JTilde * JTildeᵀ`. -/
@[simp]
theorem weightedNuisanceGram_one [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ) :
    weightedNuisanceGram JTilde 1 = JTilde * JTildeᵀ := by
  rw [weightedNuisanceGram_def, Matrix.mul_one]

/-- Zero left factor gives a zero weighted nuisance Gram matrix. -/
@[simp]
theorem weightedNuisanceGram_zero_left (ATilde : Matrix nTilde nTilde ℝ) :
    weightedNuisanceGram (0 : Matrix m nTilde ℝ) ATilde = 0 := by
  rw [weightedNuisanceGram_def, Matrix.zero_mul, Matrix.zero_mul]

/-- Zero weight gives a zero weighted nuisance Gram matrix. -/
@[simp]
theorem weightedNuisanceGram_zero_right (JTilde : Matrix m nTilde ℝ) :
    weightedNuisanceGram JTilde 0 = 0 := by
  rw [weightedNuisanceGram_def, Matrix.mul_zero, Matrix.zero_mul]

/-- Symmetry of `ATilde` is inherited by `weightedNuisanceGram JTilde ATilde`. -/
theorem isSymm_weightedNuisanceGram (JTilde : Matrix m nTilde ℝ)
    {ATilde : Matrix nTilde nTilde ℝ} (hA : ATilde.IsSymm) :
    (weightedNuisanceGram JTilde ATilde).IsSymm := by
  rw [weightedNuisanceGram_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, hA.eq, Matrix.mul_assoc]

/-- Hermitianness of `ATilde` is inherited by `weightedNuisanceGram JTilde ATilde`. -/
theorem isHermitian_weightedNuisanceGram (JTilde : Matrix m nTilde ℝ)
    {ATilde : Matrix nTilde nTilde ℝ} (hA : ATilde.IsHermitian) :
    (weightedNuisanceGram JTilde ATilde).IsHermitian :=
  Matrix.isHermitian_iff_isSymm.mpr
    (isSymm_weightedNuisanceGram JTilde (Matrix.isHermitian_iff_isSymm.mp hA))

/-- Positive semidefiniteness of `ATilde` is inherited by `weightedNuisanceGram JTilde ATilde`. -/
theorem posSemidef_weightedNuisanceGram [Finite m] (JTilde : Matrix m nTilde ℝ)
    {ATilde : Matrix nTilde nTilde ℝ} (hA : ATilde.PosSemidef) :
    (weightedNuisanceGram JTilde ATilde).PosSemidef := by
  simpa only [weightedNuisanceGram_def, Matrix.conjTranspose_eq_transpose_of_trivial] using
    hA.mul_mul_conjTranspose_same JTilde

/-- Directional variance identity for `weightedNuisanceGram`. -/
theorem dotProduct_mulVec_weightedNuisanceGram [Fintype m] (JTilde : Matrix m nTilde ℝ)
    (ATilde : Matrix nTilde nTilde ℝ) (u : m → ℝ) :
    u ⬝ᵥ (weightedNuisanceGram JTilde ATilde).mulVec u =
      (JTildeᵀ.mulVec u) ⬝ᵥ (ATilde.mulVec (JTildeᵀ.mulVec u)) := by
  rw [weightedNuisanceGram_def, Matrix.mul_assoc, ← Matrix.mulVec_mulVec,
    ← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, ← Matrix.mulVec_transpose]

/-- Euclidean inner-product form of the directional variance identity for `weightedNuisanceGram`. -/
theorem inner_toEuclideanLin_weightedNuisanceGram [Fintype m] [DecidableEq m] [DecidableEq nTilde]
    (JTilde : Matrix m nTilde ℝ) (ATilde : Matrix nTilde nTilde ℝ)
    (u : EuclideanSpace ℝ m) :
    ⟪u, (weightedNuisanceGram JTilde ATilde).toEuclideanLin u⟫_ℝ =
      ⟪JTildeᵀ.toEuclideanLin u, ATilde.toEuclideanLin (JTildeᵀ.toEuclideanLin u)⟫_ℝ := by
  simpa only [weightedNuisanceGram_def, Matrix.conjTranspose_eq_transpose_of_trivial,
    Matrix.transpose_transpose, Matrix.mul_assoc] using
    (Matrix.inner_toEuclideanLin_toEuclideanLin JTildeᵀ ATilde u).symm

/-- For every index `i < Fintype.card m`, the `i`-th squared singular value of
`JTilde.toEuclideanLin` equals the `i`-th decreasingly sorted eigenvalue of `JTilde * JTildeᵀ`. -/
theorem sq_singularValues_toEuclideanLin_eq_eigenvalues₀ [Fintype m] [DecidableEq m]
    [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ) (i : Fin (Fintype.card m)) :
    JTilde.toEuclideanLin.singularValues i ^ 2 =
      (Matrix.isHermitian_mul_conjTranspose_self JTilde).eigenvalues₀ i := by
  have hsq := JTilde.toEuclideanLin.sq_singularValues_eq_eigenvalues_self_comp_adjoint
    (n := Fintype.card m) finrank_euclideanSpace i.isLt
  have hop : JTilde.toEuclideanLin ∘ₗ JTilde.toEuclideanLin.adjoint =
      (JTilde * JTildeᴴ).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, ← Matrix.toLpLin_mul_same]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr hop
    JTilde.toEuclideanLin.isSymmetric_self_comp_adjoint
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self JTilde))
    finrank_euclideanSpace
  rw [hsq, congrFun hcongr i]
  rfl

/-- At every index `i < Fintype.card m`, the `i`-th squared singular value of
`JTilde.toEuclideanLin` is nonzero if and only if the `i`-th sorted eigenvalue of
`JTilde * JTildeᵀ` is nonzero. -/
theorem sq_singularValues_ne_zero_iff_eigenvalues₀_ne_zero [Fintype m] [DecidableEq m]
    [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ) (i : Fin (Fintype.card m)) :
    JTilde.toEuclideanLin.singularValues i ^ 2 ≠ 0 ↔
      (Matrix.isHermitian_mul_conjTranspose_self JTilde).eigenvalues₀ i ≠ 0 := by
  rw [sq_singularValues_toEuclideanLin_eq_eigenvalues₀]

/-- Equivalence between nonzero squared singular values of `JTilde.toEuclideanLin` and nonzero
sorted eigenvalues of `JTilde * JTildeᵀ`. -/
theorem exists_sq_singularValues_eq_iff_exists_eigenvalues₀_eq [Fintype m] [DecidableEq m]
    [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ) {s : ℝ} (hs : s ≠ 0) :
    (∃ i : ℕ, JTilde.toEuclideanLin.singularValues i ^ 2 = s) ↔
      ∃ k : Fin (Fintype.card m),
        (Matrix.isHermitian_mul_conjTranspose_self JTilde).eigenvalues₀ k = s := by
  constructor
  · rintro ⟨i, hi⟩
    have hlt : i < Fintype.card m := by
      by_contra hge
      have h0 : JTilde.toEuclideanLin.singularValues i = 0 :=
        JTilde.toEuclideanLin.singularValues_of_finrank_le_right
          (by simpa only [finrank_euclideanSpace] using not_lt.mp hge)
      rw [h0, sq_eq_zero_iff.mpr rfl] at hi
      exact hs hi.symm
    exact ⟨⟨i, hlt⟩, (sq_singularValues_toEuclideanLin_eq_eigenvalues₀ JTilde ⟨i, hlt⟩).symm.trans
      hi⟩
  · rintro ⟨k, hk⟩
    exact ⟨k, (sq_singularValues_toEuclideanLin_eq_eigenvalues₀ JTilde k).trans hk⟩

/-- At every index `i < Fintype.card m`, the `i`-th squared singular value of
`JTilde.toEuclideanLin` equals the `i`-th sorted eigenvalue of `weightedNuisanceGram JTilde 1`. -/
theorem sq_singularValues_toEuclideanLin_eq_eigenvalues₀_weightedNuisanceGram_one
    [Fintype m] [DecidableEq m] [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ)
    (i : Fin (Fintype.card m)) :
    JTilde.toEuclideanLin.singularValues i ^ 2 =
      (isHermitian_weightedNuisanceGram JTilde Matrix.isHermitian_one).eigenvalues₀ i := by
  have heq : (weightedNuisanceGram JTilde 1).toEuclideanLin =
      (JTilde * JTildeᴴ).toEuclideanLin := by
    rw [weightedNuisanceGram_one, Matrix.conjTranspose_eq_transpose_of_trivial]
  have hcongr := LinearMap.IsSymmetric.eigenvalues_congr heq
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr
      (isHermitian_weightedNuisanceGram JTilde Matrix.isHermitian_one))
    (Matrix.isSymmetric_toEuclideanLin_iff.mpr (Matrix.isHermitian_mul_conjTranspose_self JTilde))
    finrank_euclideanSpace
  rw [sq_singularValues_toEuclideanLin_eq_eigenvalues₀]
  exact (congrFun hcongr i).symm

/-- Every left singular vector `uᵢ` of `JTilde.toEuclideanLin` satisfies the eigenvalue equation
`(JTilde * JTildeᵀ).toEuclideanLin uᵢ = σᵢ² • uᵢ`. -/
theorem mul_transpose_toEuclideanLin_leftSingularVector [Fintype m] [DecidableEq m]
    [DecidableEq nTilde] (JTilde : Matrix m nTilde ℝ)
    (i : Fin (Module.finrank ℝ (EuclideanSpace ℝ nTilde))) :
    (JTilde * JTildeᵀ).toEuclideanLin (JTilde.toEuclideanLin.leftSingularVector i) =
      (JTilde.toEuclideanLin.singularValues i ^ 2) •
        JTilde.toEuclideanLin.leftSingularVector i := by
  rw [← Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.toLpLin_mul_same,
    Matrix.toEuclideanLin_conjTranspose_eq_adjoint, LinearMap.self_comp_adjoint_leftSingularVector]
  rfl

end WeightedNuisanceGram

section PrincipalSubspace

variable {m : Type*} [Fintype m] [DecidableEq m]

private lemma eigenvectorBasis_equiv_eq {M : Matrix m m ℝ} (hM : M.IsHermitian)
    (k : Fin (Fintype.card m)) :
    hM.eigenvectorBasis (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m)) k) =
      (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        finrank_euclideanSpace k := by
  rw [Matrix.IsHermitian.eigenvectorBasis, OrthonormalBasis.reindex_apply, Equiv.symm_apply_apply]

/-- Matrix whose columns are the top `min r (Fintype.card m)` eigenvectors of a real symmetric
matrix `M`, ordered by nonincreasing `hM.eigenvalues₀`. -/
noncomputable def principalEigenvectorMatrix {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    Matrix m (Fin (min r (Fintype.card m))) ℝ :=
  Matrix.of fun i j ↦
    hM.eigenvectorBasis
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
        (Fin.castLE (min_le_right r (Fintype.card m)) j)) i

/-- Definitional unfolding of `principalEigenvectorMatrix`. -/
theorem principalEigenvectorMatrix_def {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    principalEigenvectorMatrix hM r =
      Matrix.of fun i j ↦
        hM.eigenvectorBasis
          (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
            (Fin.castLE (min_le_right r (Fintype.card m)) j)) i := rfl

/-- Entrywise evaluation of `principalEigenvectorMatrix`. -/
@[simp, grind =]
theorem principalEigenvectorMatrix_apply {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ)
    (i : m) (j : Fin (min r (Fintype.card m))) :
    principalEigenvectorMatrix hM r i j =
      hM.eigenvectorBasis
        (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card m))
          (Fin.castLE (min_le_right r (Fintype.card m)) j)) i := rfl

/-- The columns of `principalEigenvectorMatrix hM r` are orthonormal: `Vᵀ * V = 1`. -/
theorem principalEigenvectorMatrix_transpose_mul_self {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    (principalEigenvectorMatrix hM r)ᵀ * principalEigenvectorMatrix hM r = 1 := by
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  ext j k
  rw [Matrix.mul_apply]
  have hinner :
      (∑ i : m, (principalEigenvectorMatrix hM r)ᵀ j i *
          principalEigenvectorMatrix hM r i k) =
        ⟪b (Fin.castLE (min_le_right r (Fintype.card m)) j),
          b (Fin.castLE (min_le_right r (Fintype.card m)) k)⟫_ℝ := by
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp only [Matrix.transpose_apply, principalEigenvectorMatrix_apply,
      eigenvectorBasis_equiv_eq, RCLike.inner_apply, conj_trivial]
    ring
  rw [hinner, orthonormal_iff_ite.mp b.orthonormal]
  by_cases hjk : j = k
  · subst hjk; simp [Matrix.one_apply_eq]
  · have hcast : Fin.castLE (min_le_right r (Fintype.card m)) j ≠
        Fin.castLE (min_le_right r (Fintype.card m)) k := (Fin.castLE_injective _).ne hjk
    simp [hjk, hcast, Matrix.one_apply_ne]

/-- The range of `(principalEigenvectorMatrix hM r).toEuclideanLin` equals the span of the first
`r` decreasingly ordered eigenvectors of `M`. -/
theorem range_toEuclideanLin_principalEigenvectorMatrix {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    LinearMap.range (principalEigenvectorMatrix hM r).toEuclideanLin =
      ((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        finrank_euclideanSpace).spanIndices {k : Fin (Fintype.card m) | (k : ℕ) < r} := by
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  have hcol (j : Fin (min r (Fintype.card m))) :
      (principalEigenvectorMatrix hM r).toEuclideanLin (EuclideanSpace.single j 1) =
        b (Fin.castLE (min_le_right r (Fintype.card m)) j) := by
    apply PiLp.ext fun i ↦ ?_
    simp only [Matrix.toLpLin_apply, EuclideanSpace.single, PiLp.ofLp_single,
      Matrix.mulVec_single_one, Matrix.col_apply, principalEigenvectorMatrix_apply,
      eigenvectorBasis_equiv_eq]
    rfl
  refine le_antisymm ?_ ?_
  · rintro _ ⟨c, rfl⟩
    have hc : c = ∑ j : Fin (min r (Fintype.card m)), c j • EuclideanSpace.single j 1 := by
      apply PiLp.ext fun i ↦ ?_
      simp [EuclideanSpace.single, Pi.single_apply]
    rw [hc, map_sum]
    refine Submodule.sum_mem _ fun j _ ↦ ?_
    rw [map_smul, hcol j]
    refine Submodule.smul_mem _ _ (b.mem_spanIndices_of_mem ?_)
    exact lt_of_lt_of_le j.isLt (min_le_left r (Fintype.card m))
  · rw [b.spanIndices_eq_span, Submodule.span_le]
    rintro _ ⟨k, hk, rfl⟩
    have hk' : (k : ℕ) < min r (Fintype.card m) := lt_min hk k.isLt
    exact ⟨EuclideanSpace.single ⟨k, hk'⟩ 1, hcol ⟨k, hk'⟩⟩

/-- Orthogonal-complement projection matrix `1 - V * Vᵀ` onto the orthogonal complement of the
span of the top `min r (Fintype.card m)` eigenvectors of `M`. -/
noncomputable def principalSubspaceProj {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    Matrix m m ℝ :=
  1 - principalEigenvectorMatrix hM r * (principalEigenvectorMatrix hM r)ᵀ

/-- Definitional unfolding of `principalSubspaceProj`. -/
theorem principalSubspaceProj_def {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    principalSubspaceProj hM r =
      1 - principalEigenvectorMatrix hM r * (principalEigenvectorMatrix hM r)ᵀ := rfl

/-- Entrywise evaluation of `principalSubspaceProj`. -/
@[simp, grind =]
theorem principalSubspaceProj_apply {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) (i j : m) :
    principalSubspaceProj hM r i j =
      ((1 : Matrix m m ℝ) -
        principalEigenvectorMatrix hM r * (principalEigenvectorMatrix hM r)ᵀ) i j := rfl

/-- `principalSubspaceProj hM r` coincides with `gramComplProj (principalEigenvectorMatrix hM r)`.
-/
theorem principalSubspaceProj_eq_gramComplProj {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    principalSubspaceProj hM r = gramComplProj (principalEigenvectorMatrix hM r) :=
  (gramComplProj_eq_of_transpose_mul_self (principalEigenvectorMatrix_transpose_mul_self hM r)).symm

/-- `principalSubspaceProj hM r` coincides with `pinvComplProj (principalEigenvectorMatrix hM r)`.
-/
theorem principalSubspaceProj_eq_pinvComplProj {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    principalSubspaceProj hM r = pinvComplProj (principalEigenvectorMatrix hM r) :=
  (pinvComplProj_eq_of_transpose_mul_self (principalEigenvectorMatrix_transpose_mul_self hM r)).symm

/-- `principalSubspaceProj hM r` is an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_principalSubspaceProj {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    IsOrthogonalProjectionMatrix (principalSubspaceProj hM r) := by
  rw [principalSubspaceProj_eq_pinvComplProj]
  exact isOrthogonalProjectionMatrix_pinvComplProj _

/-- `principalSubspaceProj hM r` annihilates `principalEigenvectorMatrix hM r`. -/
@[simp]
theorem principalSubspaceProj_mul_eigenvectorMatrix {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    principalSubspaceProj hM r * principalEigenvectorMatrix hM r = 0 := by
  rw [principalSubspaceProj_eq_pinvComplProj]
  exact pinvComplProj_mul_self _

/-- On `EuclideanSpace ℝ m`, `(principalSubspaceProj hM r).toEuclideanLin` is the orthogonal
projection onto the tail eigen-subspace spanned by eigenvectors with index at least `r`. -/
theorem toEuclideanLin_principalSubspaceProj {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    (principalSubspaceProj hM r).toEuclideanLin =
      (((Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis
        finrank_euclideanSpace).spanIndices
          {k : Fin (Fintype.card m) | r ≤ (k : ℕ)}).starProjection := by
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM).eigenvectorBasis finrank_euclideanSpace
  have hsub : (LinearMap.range (principalEigenvectorMatrix hM r).toEuclideanLin)ᗮ =
      b.spanIndices {k : Fin (Fintype.card m) | r ≤ (k : ℕ)} := by
    rw [range_toEuclideanLin_principalEigenvectorMatrix, b.orthogonal_spanIndices]
    congr 1
    ext k
    simp
  rw [principalSubspaceProj_eq_pinvComplProj, toEuclideanLin_pinvComplProj]
  refine LinearMap.ext fun y ↦ ?_
  refine (Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hsub ▸ Submodule.starProjection_apply_mem _ y) fun w hw ↦ ?_).symm
  exact Submodule.starProjection_inner_eq_zero y w (hsub ▸ hw)

/-- Exact nullspace dimension of `principalSubspaceProj hM r`: it equals `min r (Fintype.card m)`.
-/
theorem finrank_ker_mulVecLin_principalSubspaceProj {M : Matrix m m ℝ}
    (hM : M.IsHermitian) (r : ℕ) :
    Module.finrank ℝ (LinearMap.ker (principalSubspaceProj hM r).mulVecLin) =
      min r (Fintype.card m) := by
  rw [principalSubspaceProj_eq_pinvComplProj, ker_mulVecLin_pinvComplProj, ← Matrix.rank]
  have hinj := mulVec_injective_of_transpose_mul_self_eq_one
    (principalEigenvectorMatrix_transpose_mul_self hM r)
  rw [(Matrix.rank_eq_card_iff_mulVec_injective (principalEigenvectorMatrix hM r)).mpr hinj,
    Fintype.card_fin]

/-- Exact rank of `principalSubspaceProj hM r`: it equals `Fintype.card m - min r (Fintype.card m)`.
-/
theorem rank_principalSubspaceProj {M : Matrix m m ℝ} (hM : M.IsHermitian) (r : ℕ) :
    (principalSubspaceProj hM r).rank = Fintype.card m - min r (Fintype.card m) := by
  have h := (principalSubspaceProj hM r).mulVecLin.finrank_range_add_finrank_ker
  rw [← Matrix.rank, finrank_ker_mulVecLin_principalSubspaceProj,
    Module.finrank_fintype_fun_eq_card] at h
  omega

/-- When `r = 0`, `principalSubspaceProj hM 0` is the identity matrix. -/
@[simp]
theorem principalSubspaceProj_zero {M : Matrix m m ℝ} (hM : M.IsHermitian) :
    principalSubspaceProj hM 0 = 1 := by
  have hzero :
      (principalEigenvectorMatrix hM 0 : Matrix m (Fin (min 0 (Fintype.card m))) ℝ) = 0 := by
    ext i j
    exact Fin.elim0 (Fin.cast (Nat.zero_min (Fintype.card m)) j)
  rw [principalSubspaceProj_def, hzero, Matrix.zero_mul, sub_zero]

/-- When `Fintype.card m ≤ r`, `principalSubspaceProj hM r = 0`. -/
theorem principalSubspaceProj_eq_zero_of_le {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {r : ℕ} (hr : Fintype.card m ≤ r) :
    principalSubspaceProj hM r = 0 := by
  apply Matrix.toEuclideanLin.injective
  rw [toEuclideanLin_principalSubspaceProj]
  have hempty : {k : Fin (Fintype.card m) | r ≤ (k : ℕ)} = ∅ := by
    ext k
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_le]
    exact lt_of_lt_of_le k.isLt hr
  rw [hempty, OrthonormalBasis.spanIndices_eq_span, Set.image_empty, Submodule.span_empty,
    Submodule.starProjection_bot, ContinuousLinearMap.toLinearMap_zero, map_zero]

/-- When `Fintype.card m ≤ r`, the projected covariance `P * M * Pᵀ` vanishes. -/
theorem principalSubspaceProj_mul_eq_zero_of_card_le {M : Matrix m m ℝ} (hM : M.IsHermitian)
    {r : ℕ} (hr : Fintype.card m ≤ r) :
    principalSubspaceProj hM r * M * (principalSubspaceProj hM r)ᵀ = 0 := by
  rw [principalSubspaceProj_eq_zero_of_le hM hr, Matrix.zero_mul, Matrix.zero_mul]

/-- For any positive semidefinite matrix `M` with `M.rank ≤ r`, the projected residual matrix
`P * M * Pᵀ` vanishes. -/
theorem principalSubspaceProj_mul_eq_zero_of_rank_le {M : Matrix m m ℝ} (hM : M.PosSemidef)
    {r : ℕ} (hr : M.rank ≤ r) :
    principalSubspaceProj hM.isHermitian r * M * (principalSubspaceProj hM.isHermitian r)ᵀ = 0 := by
  set P := principalSubspaceProj hM.isHermitian r
  set b := (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).eigenvectorBasis
    finrank_euclideanSpace
  have hMker : M.toEuclideanLin ∘ₗ P.toEuclideanLin = 0 := by
    refine LinearMap.ext fun u ↦ ?_
    rw [LinearMap.comp_apply, LinearMap.zero_apply]
    have hu : P.toEuclideanLin u ∈ b.spanIndices {k : Fin (Fintype.card m) | r ≤ (k : ℕ)} := by
      rw [toEuclideanLin_principalSubspaceProj]
      exact Submodule.starProjection_apply_mem _ _
    rw [b.spanIndices_eq_span] at hu
    refine Submodule.span_induction ?_ ?_ ?_ ?_ hu
    · rintro _ ⟨k, hk, rfl⟩
      have heig : M.toEuclideanLin (b k) = (hM.isHermitian.eigenvalues₀ k) • b k :=
        (Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian).apply_eigenvectorBasis
          finrank_euclideanSpace k
      have hzero : hM.isHermitian.eigenvalues₀ k = 0 :=
        hM.eigenvalues₀_eq_zero_of_rank_le hr k hk
      rw [heig, hzero, zero_smul]
    · rw [map_zero]
    · intro x y _ _ hx hy
      rw [map_add, hx, hy, add_zero]
    · intro c x _ hx
      rw [map_smul, hx, smul_zero]
  have hMP : M * P = 0 := by
    apply Matrix.toEuclideanLin.injective
    rw [Matrix.toLpLin_mul_same, hMker, map_zero]
  rw [Matrix.mul_assoc,
    (isOrthogonalProjectionMatrix_principalSubspaceProj hM.isHermitian r).isSymm.eq,
    hMP, Matrix.mul_zero]

/-- **Courant–Fischer residual variance bound** for any positive semidefinite matrix `M`: projecting
onto the orthogonal complement of the top `r` eigenvectors bounds the Rayleigh quotient of
`P * M * Pᵀ` by the `(r + 1)`-th largest eigenvalue `hM.eigenvalues₀ ⟨r, _⟩` (or `0` when
`Fintype.card m ≤ r`). -/
theorem residual_variance_bound_of_posSemidef {M : Matrix m m ℝ} (hM : M.PosSemidef)
    (r : ℕ) (u : EuclideanSpace ℝ m) :
    let P := principalSubspaceProj hM.isHermitian r
    ⟪u, (P * M * Pᵀ).toEuclideanLin u⟫_ℝ ≤
      (if h : r < Fintype.card m then hM.isHermitian.eigenvalues₀ ⟨r, h⟩ else 0) * ‖u‖ ^ 2 := by
  intro P
  by_cases h : r < Fintype.card m
  · simp only [h, ↓reduceDIte]
    have hPsymm : Pᵀ = P :=
      (isOrthogonalProjectionMatrix_principalSubspaceProj hM.isHermitian r).isSymm.eq
    have hquad : ⟪u, (P * M * Pᵀ).toEuclideanLin u⟫_ℝ =
        ⟪M.toEuclideanLin (P.toEuclideanLin u), P.toEuclideanLin u⟫_ℝ := by
      have h1 : ⟪u, (P * M * Pᵀ).toEuclideanLin u⟫_ℝ =
          ⟪Pᵀ.toEuclideanLin u, M.toEuclideanLin (Pᵀ.toEuclideanLin u)⟫_ℝ := by
        simpa only [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_transpose] using
          (Matrix.inner_toEuclideanLin_toEuclideanLin Pᵀ M u).symm
      rw [h1, hPsymm, real_inner_comm]
    set T := M.toEuclideanLin
    have hT : T.IsSymmetric := Matrix.isSymmetric_toEuclideanLin_iff.mpr hM.isHermitian
    have hw : P.toEuclideanLin u ∈
        (hT.eigenvectorBasis finrank_euclideanSpace).spanIndices
          {k : Fin (Fintype.card m) | r ≤ (k : ℕ)} := by
      rw [toEuclideanLin_principalSubspaceProj]
      exact Submodule.starProjection_apply_mem _ _
    have hcf := hT.re_inner_apply_self_le_of_mem_spanIndices finrank_euclideanSpace
      (s := {k : Fin (Fintype.card m) | r ≤ (k : ℕ)})
      (c := hM.isHermitian.eigenvalues₀ ⟨r, h⟩)
      (fun k hk ↦ hM.isHermitian.eigenvalues₀_antitone (Fin.mk_le_mk.mpr hk)) hw
    rw [RCLike.re_to_real] at hcf
    have hle :=
      (isOrthogonalProjectionMatrix_principalSubspaceProj hM.isHermitian r).norm_toEuclideanLin_le
    have hnorm : ‖P.toEuclideanLin u‖ ^ 2 ≤ ‖u‖ ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hle u) 2
    have hnonneg : 0 ≤ hM.isHermitian.eigenvalues₀ ⟨r, h⟩ := hM.eigenvalues₀_nonneg ⟨r, h⟩
    rw [hquad]
    exact hcf.trans (mul_le_mul_of_nonneg_left hnorm hnonneg)
  · simp only [h, ↓reduceDIte, zero_mul]
    dsimp only [P]
    rw [principalSubspaceProj_mul_eq_zero_of_card_le hM.isHermitian (not_lt.mp h), map_zero,
      LinearMap.zero_apply, inner_zero_right]

/-- **Courant–Fischer / Eckart–Young residual variance bound** for the prior-weighted nuisance
Gram matrix `M = weightedNuisanceGram JTilde ATilde` (`ATilde.PosSemidef`). -/
theorem residual_variance_bound_weightedNuisanceGram {nTilde : Type*} [Fintype nTilde]
    (JTilde : Matrix m nTilde ℝ) {ATilde : Matrix nTilde nTilde ℝ} (hA : ATilde.PosSemidef)
    (r : ℕ) (u : EuclideanSpace ℝ m) :
    let M := weightedNuisanceGram JTilde ATilde
    let hM : M.IsHermitian := (posSemidef_weightedNuisanceGram JTilde hA).isHermitian
    let P := principalSubspaceProj hM r
    ⟪u, (P * M * Pᵀ).toEuclideanLin u⟫_ℝ ≤
      (if h : r < Fintype.card m then hM.eigenvalues₀ ⟨r, h⟩ else 0) * ‖u‖ ^ 2 :=
  residual_variance_bound_of_posSemidef (posSemidef_weightedNuisanceGram JTilde hA) r u

/-- When `Fintype.card m ≤ r`, the projected weighted nuisance Gram matrix vanishes. -/
theorem principalSubspaceProj_weightedNuisanceGram_eq_zero_of_card_le {nTilde : Type*}
    [Fintype nTilde] (JTilde : Matrix m nTilde ℝ) {ATilde : Matrix nTilde nTilde ℝ}
    (hM : (weightedNuisanceGram JTilde ATilde).IsHermitian) {r : ℕ} (hr : Fintype.card m ≤ r) :
    principalSubspaceProj hM r * weightedNuisanceGram JTilde ATilde *
      (principalSubspaceProj hM r)ᵀ = 0 :=
  principalSubspaceProj_mul_eq_zero_of_card_le hM hr

/-- When `(weightedNuisanceGram JTilde ATilde).rank ≤ r` and `ATilde.PosSemidef`, the projected
weighted nuisance Gram matrix vanishes. -/
theorem principalSubspaceProj_weightedNuisanceGram_eq_zero_of_rank_le {nTilde : Type*}
    [Fintype nTilde] (JTilde : Matrix m nTilde ℝ) {ATilde : Matrix nTilde nTilde ℝ}
    (hA : ATilde.PosSemidef) {r : ℕ} (hr : (weightedNuisanceGram JTilde ATilde).rank ≤ r) :
    principalSubspaceProj (posSemidef_weightedNuisanceGram JTilde hA).isHermitian r *
        weightedNuisanceGram JTilde ATilde *
        (principalSubspaceProj (posSemidef_weightedNuisanceGram JTilde hA).isHermitian r)ᵀ = 0 :=
  principalSubspaceProj_mul_eq_zero_of_rank_le (posSemidef_weightedNuisanceGram JTilde hA) hr

end PrincipalSubspace

/-! ### Section 3: Inaccurate forward operator & multi-parameter baseline uncertainty -/

section InaccurateForwardOperator

variable {m n : Type*}

/-- Jacobian discrepancy matrix `JDelta - J0` between an accurate linearized operator `JDelta`
and a baseline model operator `J0`. -/
def jacobianDiff (JDelta J0 : Matrix m n ℝ) : Matrix m n ℝ :=
  JDelta - J0

/-- Definitional unfolding of `jacobianDiff`. -/
theorem jacobianDiff_def (JDelta J0 : Matrix m n ℝ) :
    jacobianDiff JDelta J0 = JDelta - J0 := rfl

/-- Entrywise evaluation of `jacobianDiff`. -/
@[simp, grind =]
theorem jacobianDiff_apply (JDelta J0 : Matrix m n ℝ) (i : m) (j : n) :
    jacobianDiff JDelta J0 i j = JDelta i j - J0 i j := rfl

/-- The Jacobian difference with itself vanishes. -/
@[simp]
theorem jacobianDiff_self (J0 : Matrix m n ℝ) :
    jacobianDiff J0 J0 = 0 :=
  sub_self J0

/-- Difference of two Jacobian discrepancies from the same baseline equals the discrepancy between
their operators. -/
theorem jacobianDiff_sub_jacobianDiff (JDelta Jdelta J0 : Matrix m n ℝ) :
    jacobianDiff JDelta J0 - jacobianDiff Jdelta J0 = jacobianDiff JDelta Jdelta := by
  rw [jacobianDiff_def, jacobianDiff_def, jacobianDiff_def]
  abel

variable [Fintype n]

/-- Additive decomposition `JDelta *ᵥ x = (jacobianDiff JDelta J0) *ᵥ x + J0 *ᵥ x`. -/
theorem mulVec_eq_jacobianDiff_add (JDelta J0 : Matrix m n ℝ) (x : n → ℝ) :
    JDelta.mulVec x = (jacobianDiff JDelta J0).mulVec x + J0.mulVec x := by
  rw [jacobianDiff_def, Matrix.sub_mulVec, sub_add_cancel]

variable [Fintype m]

/-- Exact projection cancellation identity: whenever `PDelta * jacobianDiff JDelta J0 = 0`, one has
`(PDelta * J0) *ᵥ x = (PDelta * JDelta) *ᵥ x - (PDelta * jacobianDiff JDelta J0) *ᵥ x =
(PDelta * JDelta) *ᵥ x`. -/
theorem mul_mulVec_eq_of_mul_jacobianDiff_eq_zero {PDelta : Matrix m m ℝ}
    {JDelta J0 : Matrix m n ℝ} (hP : PDelta * jacobianDiff JDelta J0 = 0) (x : n → ℝ) :
    (PDelta * J0).mulVec x =
        (PDelta * JDelta).mulVec x - (PDelta * jacobianDiff JDelta J0).mulVec x ∧
      (PDelta * J0).mulVec x = (PDelta * JDelta).mulVec x := by
  have h1 : (PDelta * J0).mulVec x =
      (PDelta * JDelta).mulVec x - (PDelta * jacobianDiff JDelta J0).mulVec x := by
    rw [jacobianDiff_def, Matrix.mul_sub, Matrix.sub_mulVec, sub_sub_cancel]
  refine ⟨h1, ?_⟩
  rw [h1, hP, Matrix.zero_mulVec, sub_zero]

/-- Instantiation of the exact baseline discrepancy cancellation with `pinvComplProj`. -/
theorem pinvComplProj_jacobianDiff_mulVec [DecidableEq m] (JDelta J0 : Matrix m n ℝ)
    (x : n → ℝ) :
    let PDelta := pinvComplProj (jacobianDiff JDelta J0)
    (PDelta * J0).mulVec x = (PDelta * JDelta).mulVec x :=
  (mul_mulVec_eq_of_mul_jacobianDiff_eq_zero
    (pinvComplProj_mul_self (jacobianDiff JDelta J0)) x).2

/-- Instantiation of the exact baseline discrepancy cancellation with `gramComplProj` under full
column rank of `jacobianDiff JDelta J0`. -/
theorem gramComplProj_jacobianDiff_mulVec [DecidableEq m] [DecidableEq n]
    {JDelta J0 : Matrix m n ℝ} (hJ : Function.Injective (jacobianDiff JDelta J0).mulVec)
    (x : n → ℝ) :
    let PDelta := gramComplProj (jacobianDiff JDelta J0)
    (PDelta * J0).mulVec x = (PDelta * JDelta).mulVec x :=
  (mul_mulVec_eq_of_mul_jacobianDiff_eq_zero (gramComplProj_mul_self hJ) x).2

/-- General perturbation discrepancy for an arbitrary matrix `Pdelta`:
`(Pdelta * JDelta) *ᵥ x - (Pdelta * J0) *ᵥ x = (Pdelta * jacobianDiff JDelta J0) *ᵥ x`. -/
theorem mul_sub_mul_mulVec_eq_mul_jacobianDiff (Pdelta : Matrix m m ℝ)
    (JDelta J0 : Matrix m n ℝ) (x : n → ℝ) :
    (Pdelta * JDelta).mulVec x - (Pdelta * J0).mulVec x =
      (Pdelta * jacobianDiff JDelta J0).mulVec x := by
  rw [jacobianDiff_def, Matrix.mul_sub, Matrix.sub_mulVec]

/-- Surrogate perturbation error identity for `Pdelta`: whenever `Pdelta` annihilates the
surrogate discrepancy `jacobianDiff Jdelta J0`, the model mismatch between `Pdelta * JDelta` and
`Pdelta * J0` reduces to `Pdelta * jacobianDiff JDelta Jdelta`. -/
theorem surrogate_perturbation_error_mulVec {Pdelta : Matrix m m ℝ}
    {JDelta Jdelta J0 : Matrix m n ℝ} (hP : Pdelta * jacobianDiff Jdelta J0 = 0) (x : n → ℝ) :
    (Pdelta * J0).mulVec x = (Pdelta * Jdelta).mulVec x ∧
      (Pdelta * JDelta).mulVec x - (Pdelta * J0).mulVec x =
        (Pdelta * jacobianDiff JDelta Jdelta).mulVec x := by
  have h1 : (Pdelta * J0).mulVec x = (Pdelta * Jdelta).mulVec x :=
    (mul_mulVec_eq_of_mul_jacobianDiff_eq_zero hP x).2
  refine ⟨h1, ?_⟩
  rw [h1, mul_sub_mul_mulVec_eq_mul_jacobianDiff]

/-- Noisy measurement surrogate error identity: for `y = JDelta *ᵥ x + e` and a surrogate
projection `Pdelta` with `Pdelta * jacobianDiff Jdelta J0 = 0`, one has
`Pdelta *ᵥ y = (Pdelta * J0) *ᵥ x + (Pdelta * jacobianDiff JDelta Jdelta) *ᵥ x + Pdelta *ᵥ e`. -/
theorem surrogate_perturbation_data_mulVec {Pdelta : Matrix m m ℝ}
    {JDelta Jdelta J0 : Matrix m n ℝ} (hP : Pdelta * jacobianDiff Jdelta J0 = 0)
    (x : n → ℝ) (e : m → ℝ) :
    Pdelta.mulVec (JDelta.mulVec x + e) =
      (Pdelta * J0).mulVec x + (Pdelta * jacobianDiff JDelta Jdelta).mulVec x +
        Pdelta.mulVec e := by
  have hdiff := (surrogate_perturbation_error_mulVec (JDelta := JDelta) hP x).2
  rw [Matrix.mulVec_add, Matrix.mulVec_mulVec]
  ext i
  have hi := congrFun hdiff i
  simp only [Pi.sub_apply] at hi
  simp only [Pi.add_apply]
  linarith

/-- Instantiation of the surrogate perturbation error identity for
`Pdelta = pinvComplProj (jacobianDiff Jdelta J0)`. -/
theorem pinvComplProj_surrogate_perturbation_error [DecidableEq m]
    (JDelta Jdelta J0 : Matrix m n ℝ) (x : n → ℝ) :
    let Pdelta := pinvComplProj (jacobianDiff Jdelta J0)
    (Pdelta * JDelta).mulVec x - (Pdelta * J0).mulVec x =
      (Pdelta * jacobianDiff JDelta Jdelta).mulVec x :=
  (surrogate_perturbation_error_mulVec (pinvComplProj_mul_self (jacobianDiff Jdelta J0)) x).2

/-- Instantiation of the surrogate perturbation error identity for
`Pdelta = gramComplProj (jacobianDiff Jdelta J0)` under column injectivity of `Jdelta - J0`. -/
theorem gramComplProj_surrogate_perturbation_error [DecidableEq m] [DecidableEq n]
    {JDelta Jdelta J0 : Matrix m n ℝ} (hJ : Function.Injective (jacobianDiff Jdelta J0).mulVec)
    (x : n → ℝ) :
    let Pdelta := gramComplProj (jacobianDiff Jdelta J0)
    (Pdelta * JDelta).mulVec x - (Pdelta * J0).mulVec x =
      (Pdelta * jacobianDiff JDelta Jdelta).mulVec x :=
  (surrogate_perturbation_error_mulVec (gramComplProj_mul_self hJ) x).2

end InaccurateForwardOperator

section MultiParamDiffGram

variable {m n q : Type*} [Fintype q] [Fintype n]

/-- Summed prior-weighted difference covariance operator `∑ i, JHat i * A * (JHat i)ᵀ` for
multiple uncertain baseline parameters. -/
def multiParamDiffGram (JHat : q → Matrix m n ℝ) (A : Matrix n n ℝ) : Matrix m m ℝ :=
  ∑ i : q, JHat i * A * (JHat i)ᵀ

/-- Definitional unfolding of `multiParamDiffGram`. -/
theorem multiParamDiffGram_def (JHat : q → Matrix m n ℝ) (A : Matrix n n ℝ) :
    multiParamDiffGram JHat A = ∑ i : q, JHat i * A * (JHat i)ᵀ := rfl

/-- Entrywise evaluation of `multiParamDiffGram`. -/
@[simp, grind =]
theorem multiParamDiffGram_apply (JHat : q → Matrix m n ℝ) (A : Matrix n n ℝ) (r c : m) :
    multiParamDiffGram JHat A r c = ∑ i : q, (JHat i * A * (JHat i)ᵀ) r c := by
  rw [multiParamDiffGram_def, Matrix.sum_apply]

/-- `multiParamDiffGram` is the sum of the single-parameter `weightedNuisanceGram` matrices. -/
theorem multiParamDiffGram_eq_sum_weightedNuisanceGram (JHat : q → Matrix m n ℝ)
    (A : Matrix n n ℝ) :
    multiParamDiffGram JHat A = ∑ i : q, weightedNuisanceGram (JHat i) A := rfl

/-- For a single uncertain baseline parameter (`Unique q`), `multiParamDiffGram` reduces to the
single-term product `JHat default * A * (JHat default)ᵀ`. -/
theorem multiParamDiffGram_unique [Unique q] (JHat : q → Matrix m n ℝ) (A : Matrix n n ℝ) :
    multiParamDiffGram JHat A = JHat default * A * (JHat default)ᵀ := by
  rw [multiParamDiffGram_def, Fintype.sum_unique]

/-- Hermitianness of `A` is inherited by `multiParamDiffGram JHat A`. -/
theorem isHermitian_multiParamDiffGram (JHat : q → Matrix m n ℝ) {A : Matrix n n ℝ}
    (hA : A.IsHermitian) :
    (multiParamDiffGram JHat A).IsHermitian := by
  rw [multiParamDiffGram_eq_sum_weightedNuisanceGram]
  exact isSelfAdjoint_sum _ fun i _ ↦ isHermitian_weightedNuisanceGram (JHat i) hA

/-- Positive semidefiniteness of `A` is inherited by `multiParamDiffGram JHat A`. -/
theorem posSemidef_multiParamDiffGram [Finite m] (JHat : q → Matrix m n ℝ)
    {A : Matrix n n ℝ} (hA : A.PosSemidef) :
    (multiParamDiffGram JHat A).PosSemidef := by
  rw [multiParamDiffGram_eq_sum_weightedNuisanceGram]
  exact Matrix.posSemidef_sum _ fun i _ ↦ posSemidef_weightedNuisanceGram (JHat i) hA

/-- Quadratic form sum identity for `multiParamDiffGram`. -/
theorem dotProduct_mulVec_multiParamDiffGram [Fintype m] (JHat : q → Matrix m n ℝ)
    (A : Matrix n n ℝ) (u : m → ℝ) :
    u ⬝ᵥ (multiParamDiffGram JHat A).mulVec u =
      ∑ i : q, ((JHat i)ᵀ.mulVec u) ⬝ᵥ (A.mulVec ((JHat i)ᵀ.mulVec u)) := by
  rw [multiParamDiffGram_eq_sum_weightedNuisanceGram, Matrix.sum_mulVec, dotProduct_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact dotProduct_mulVec_weightedNuisanceGram (JHat i) A u

/-- Euclidean inner-product sum identity for `multiParamDiffGram`. -/
theorem inner_toEuclideanLin_multiParamDiffGram [Fintype m] [DecidableEq m] [DecidableEq n]
    (JHat : q → Matrix m n ℝ) (A : Matrix n n ℝ) (u : EuclideanSpace ℝ m) :
    ⟪u, (multiParamDiffGram JHat A).toEuclideanLin u⟫_ℝ =
      ∑ i : q, ⟪(JHat i)ᵀ.toEuclideanLin u, A.toEuclideanLin ((JHat i)ᵀ.toEuclideanLin u)⟫_ℝ := by
  rw [multiParamDiffGram_eq_sum_weightedNuisanceGram, map_sum, LinearMap.sum_apply, inner_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  exact inner_toEuclideanLin_weightedNuisanceGram (JHat i) A u

/-- When `A` is positive definite, vanishing of the quadratic form of `multiParamDiffGram JHat A`
is equivalent to simultaneous nullity `∀ i, (JHat i)ᵀ *ᵥ u = 0`. -/
theorem dotProduct_mulVec_multiParamDiffGram_eq_zero_iff [Fintype m]
    (JHat : q → Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) (u : m → ℝ) :
    u ⬝ᵥ (multiParamDiffGram JHat A).mulVec u = 0 ↔ ∀ i : q, (JHat i)ᵀ.mulVec u = 0 := by
  rw [dotProduct_mulVec_multiParamDiffGram]
  constructor
  · intro h i
    have hnonneg : ∀ j ∈ (Finset.univ : Finset q),
        0 ≤ ((JHat j)ᵀ.mulVec u) ⬝ᵥ (A.mulVec ((JHat j)ᵀ.mulVec u)) := fun j _ ↦ by
      simpa only [star_trivial] using hA.posSemidef.dotProduct_mulVec_nonneg ((JHat j)ᵀ.mulVec u)
    have hi := (Finset.sum_eq_zero_iff_of_nonneg hnonneg).mp h i (Finset.mem_univ i)
    by_contra hne
    have hpos : 0 < ((JHat i)ᵀ.mulVec u) ⬝ᵥ (A.mulVec ((JHat i)ᵀ.mulVec u)) := by
      simpa only [star_trivial] using hA.dotProduct_mulVec_pos hne
    linarith
  · intro h
    refine Finset.sum_eq_zero fun i _ ↦ ?_
    rw [h i, Matrix.mulVec_zero, dotProduct_zero]

/-- When `A` is positive definite, `u` lies in the kernel of `multiParamDiffGram JHat A` if and
only if `(JHat i)ᵀ *ᵥ u = 0` for all `i : q`. -/
theorem mulVec_multiParamDiffGram_eq_zero_iff [Fintype m]
    (JHat : q → Matrix m n ℝ) {A : Matrix n n ℝ} (hA : A.PosDef) (u : m → ℝ) :
    (multiParamDiffGram JHat A).mulVec u = 0 ↔ ∀ i : q, (JHat i)ᵀ.mulVec u = 0 := by
  rw [← dotProduct_mulVec_multiParamDiffGram_eq_zero_iff JHat hA u]
  simpa only [star_trivial] using
    (posSemidef_multiParamDiffGram JHat hA.posSemidef).dotProduct_mulVec_zero_iff.symm

/-- Kernel intersection characterization for `multiParamDiffGram JHat A` when `A` is positive
definite. -/
theorem ker_mulVecLin_multiParamDiffGram [Fintype m] (JHat : q → Matrix m n ℝ)
    {A : Matrix n n ℝ} (hA : A.PosDef) :
    LinearMap.ker (multiParamDiffGram JHat A).mulVecLin =
      ⨅ i : q, LinearMap.ker (JHat i)ᵀ.mulVecLin := by
  ext u
  simp only [LinearMap.mem_ker, Matrix.mulVecLin_apply, Submodule.mem_iInf]
  exact mulVec_multiParamDiffGram_eq_zero_iff JHat hA u

end MultiParamDiffGram

/-! ### Section 4: Combining multiple projections and non-degenerate witness -/

section CombinedProjection

variable {m K rTilde r : Type*}

/-- Column-concatenated uncertainty matrix `[Jc, VTilde, V]` combining low-dimensional nuisance
columns `Jc`, principal high-dimensional nuisance eigenvectors `VTilde`, and baseline-discrepancy
eigenvectors `V`. -/
def combinedUncertaintyMatrix (Jc : Matrix m K ℝ) (VTilde : Matrix m rTilde ℝ)
    (V : Matrix m r ℝ) : Matrix m ((K ⊕ rTilde) ⊕ r) ℝ :=
  Matrix.fromCols (Matrix.fromCols Jc VTilde) V

/-- Definitional unfolding of `combinedUncertaintyMatrix`. -/
theorem combinedUncertaintyMatrix_def (Jc : Matrix m K ℝ) (VTilde : Matrix m rTilde ℝ)
    (V : Matrix m r ℝ) :
    combinedUncertaintyMatrix Jc VTilde V = Matrix.fromCols (Matrix.fromCols Jc VTilde) V := rfl

/-- Evaluation of `combinedUncertaintyMatrix` on the `Jc` block. -/
@[simp, grind =]
theorem combinedUncertaintyMatrix_apply_inl_inl (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) (i : m) (k : K) :
    combinedUncertaintyMatrix Jc VTilde V i (Sum.inl (Sum.inl k)) = Jc i k := rfl

/-- Evaluation of `combinedUncertaintyMatrix` on the `VTilde` block. -/
@[simp, grind =]
theorem combinedUncertaintyMatrix_apply_inl_inr (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) (i : m) (j : rTilde) :
    combinedUncertaintyMatrix Jc VTilde V i (Sum.inl (Sum.inr j)) = VTilde i j := rfl

/-- Evaluation of `combinedUncertaintyMatrix` on the `V` block. -/
@[simp, grind =]
theorem combinedUncertaintyMatrix_apply_inr (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) (i : m) (j : r) :
    combinedUncertaintyMatrix Jc VTilde V i (Sum.inr j) = V i j := rfl

/-- Action of `combinedUncertaintyMatrix` on partitioned vectors via `Matrix.mulVec`. -/
theorem combinedUncertaintyMatrix_mulVec [Fintype K] [Fintype rTilde] [Fintype r]
    (Jc : Matrix m K ℝ) (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ)
    (z : (K ⊕ rTilde) ⊕ r → ℝ) :
    combinedUncertaintyMatrix Jc VTilde V *ᵥ z =
      Jc *ᵥ (fun k ↦ z (Sum.inl (Sum.inl k))) +
        VTilde *ᵥ (fun j ↦ z (Sum.inl (Sum.inr j))) +
        V *ᵥ (fun j ↦ z (Sum.inr j)) := by
  rw [combinedUncertaintyMatrix_def, Matrix.fromCols_mulVec, Matrix.fromCols_mulVec]
  rfl

private lemma mul_combined_eq_zero_of_mul_eq_zero [Fintype m] {P : Matrix m m ℝ}
    {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (h : P * combinedUncertaintyMatrix Jc VTilde V = 0) :
    P * Jc = 0 ∧ P * VTilde = 0 ∧ P * V = 0 := by
  rw [combinedUncertaintyMatrix_def, Matrix.mul_fromCols, Matrix.mul_fromCols] at h
  have h12 := congrArg Matrix.toCols₁ h
  have h3 := congrArg Matrix.toCols₂ h
  simp only [Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols] at h12 h3
  have h1 := congrArg Matrix.toCols₁ h12
  have h2 := congrArg Matrix.toCols₂ h12
  simp only [Matrix.toCols₁_fromCols, Matrix.toCols₂_fromCols] at h1 h2
  exact ⟨h1, h2, h3⟩

variable [Fintype m] [DecidableEq m] [Fintype K] [Fintype rTilde] [Fintype r]

/-- Unconditionally, `pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)` is an orthogonal
projection matrix. -/
theorem isOrthogonalProjectionMatrix_pinvComplProj_combined (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) :
    IsOrthogonalProjectionMatrix (pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)) :=
  isOrthogonalProjectionMatrix_pinvComplProj _

/-- Unconditionally, `pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)` annihilates `Jc`. -/
@[simp]
theorem pinvComplProj_combined_mul_left (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) :
    pinvComplProj (combinedUncertaintyMatrix Jc VTilde V) * Jc = 0 :=
  (mul_combined_eq_zero_of_mul_eq_zero (pinvComplProj_mul_self _)).1

/-- Unconditionally, `pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)` annihilates `VTilde`.
-/
@[simp]
theorem pinvComplProj_combined_mul_middle (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) :
    pinvComplProj (combinedUncertaintyMatrix Jc VTilde V) * VTilde = 0 :=
  (mul_combined_eq_zero_of_mul_eq_zero (pinvComplProj_mul_self _)).2.1

/-- Unconditionally, `pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)` annihilates `V`. -/
@[simp]
theorem pinvComplProj_combined_mul_right (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) :
    pinvComplProj (combinedUncertaintyMatrix Jc VTilde V) * V = 0 :=
  (mul_combined_eq_zero_of_mul_eq_zero (pinvComplProj_mul_self _)).2.2

/-- The nullspace of `pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)` equals the sum of
the column spaces of `Jc`, `VTilde`, and `V`. -/
theorem ker_mulVecLin_pinvComplProj_combined (Jc : Matrix m K ℝ)
    (VTilde : Matrix m rTilde ℝ) (V : Matrix m r ℝ) :
    LinearMap.ker (pinvComplProj (combinedUncertaintyMatrix Jc VTilde V)).mulVecLin =
      LinearMap.range Jc.mulVecLin ⊔ LinearMap.range VTilde.mulVecLin ⊔
        LinearMap.range V.mulVecLin := by
  rw [ker_mulVecLin_pinvComplProj]
  ext y
  simp only [LinearMap.mem_range, Matrix.mulVecLin_apply, Submodule.mem_sup]
  constructor
  · rintro ⟨z, rfl⟩
    rw [combinedUncertaintyMatrix_mulVec]
    exact ⟨_, ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, rfl⟩, _, ⟨_, rfl⟩, rfl⟩
  · rintro ⟨_, ⟨_, ⟨c, rfl⟩, _, ⟨a, rfl⟩, rfl⟩, _, ⟨b, rfl⟩, rfl⟩
    refine ⟨Sum.elim (Sum.elim c a) b, ?_⟩
    rw [combinedUncertaintyMatrix_mulVec]
    rfl

/-- Under linear independence of the combined columns (`Function.Injective (...).mulVec`),
`gramComplProj` and `pinvComplProj` of `combinedUncertaintyMatrix Jc VTilde V` coincide. -/
theorem gramComplProj_combined_eq_pinvComplProj [DecidableEq K] [DecidableEq rTilde]
    [DecidableEq r] {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (hJ : Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec) :
    gramComplProj (combinedUncertaintyMatrix Jc VTilde V) =
      pinvComplProj (combinedUncertaintyMatrix Jc VTilde V) :=
  gramComplProj_eq_pinvComplProj hJ

/-- Under column linear independence, `gramComplProj (combinedUncertaintyMatrix Jc VTilde V)` is
an orthogonal projection matrix. -/
theorem isOrthogonalProjectionMatrix_gramComplProj_combined [DecidableEq K] [DecidableEq rTilde]
    [DecidableEq r] {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (hJ : Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec) :
    IsOrthogonalProjectionMatrix (gramComplProj (combinedUncertaintyMatrix Jc VTilde V)) := by
  rw [gramComplProj_combined_eq_pinvComplProj hJ]
  exact isOrthogonalProjectionMatrix_pinvComplProj_combined Jc VTilde V

/-- Under column linear independence, `gramComplProj (combinedUncertaintyMatrix Jc VTilde V)`
annihilates `Jc`. -/
theorem gramComplProj_combined_mul_left [DecidableEq K] [DecidableEq rTilde] [DecidableEq r]
    {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (hJ : Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec) :
    gramComplProj (combinedUncertaintyMatrix Jc VTilde V) * Jc = 0 := by
  rw [gramComplProj_combined_eq_pinvComplProj hJ]
  exact pinvComplProj_combined_mul_left Jc VTilde V

/-- Under column linear independence, `gramComplProj (combinedUncertaintyMatrix Jc VTilde V)`
annihilates `VTilde`. -/
theorem gramComplProj_combined_mul_middle [DecidableEq K] [DecidableEq rTilde] [DecidableEq r]
    {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (hJ : Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec) :
    gramComplProj (combinedUncertaintyMatrix Jc VTilde V) * VTilde = 0 := by
  rw [gramComplProj_combined_eq_pinvComplProj hJ]
  exact pinvComplProj_combined_mul_middle Jc VTilde V

/-- Under column linear independence, `gramComplProj (combinedUncertaintyMatrix Jc VTilde V)`
annihilates `V`. -/
theorem gramComplProj_combined_mul_right [DecidableEq K] [DecidableEq rTilde] [DecidableEq r]
    {Jc : Matrix m K ℝ} {VTilde : Matrix m rTilde ℝ} {V : Matrix m r ℝ}
    (hJ : Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec) :
    gramComplProj (combinedUncertaintyMatrix Jc VTilde V) * V = 0 := by
  rw [gramComplProj_combined_eq_pinvComplProj hJ]
  exact pinvComplProj_combined_mul_right Jc VTilde V

end CombinedProjection

section Witness

private lemma rank_col_one_of_ne_zero {m : Type*} {A : Matrix m (Fin 1) ℝ} (hA : A ≠ 0) :
    A.rank = 1 := by
  refine le_antisymm (by simpa using A.rank_le_card_width) ?_
  rw [Nat.succ_le_iff, pos_iff_ne_zero]
  intro hr
  have hbot : LinearMap.range A.mulVecLin = ⊥ := Submodule.finrank_eq_zero.mp hr
  apply hA
  ext i j
  have hj : j = 0 := Fin.eq_zero j
  subst hj
  have hmem : A.mulVec (fun _ ↦ 1) ∈ (⊥ : Submodule ℝ (m → ℝ)) :=
    hbot ▸ LinearMap.mem_range_self A.mulVecLin (fun _ ↦ 1)
  rw [Submodule.mem_bot] at hmem
  have hi := congrFun hmem i
  simpa [Matrix.mulVec, dotProduct] using hi

/-- Concrete non-degenerate `Fin 4` witness exhibiting rank-1 matrices `Jc`, `VTilde`, and `V`
whose combined matrix `combinedUncertaintyMatrix Jc VTilde V` has linearly independent columns and
projects onto a nontrivial 1-dimensional subspace spanned by `![1, -1, 1, -1]`. -/
theorem combinedUncertainty_fin_four_witness :
    ∃ (Jc VTilde V : Matrix (Fin 4) (Fin 1) ℝ),
      Jc.rank = 1 ∧ VTilde.rank = 1 ∧ V.rank = 1 ∧
      Function.Injective (combinedUncertaintyMatrix Jc VTilde V).mulVec ∧
      let P := gramComplProj (combinedUncertaintyMatrix Jc VTilde V)
      P = pinvComplProj (combinedUncertaintyMatrix Jc VTilde V) ∧
      IsOrthogonalProjectionMatrix P ∧
      P * Jc = 0 ∧ P * VTilde = 0 ∧ P * V = 0 ∧
      P.rank = 1 ∧
      ∃ u : Fin 4 → ℝ, u ≠ 0 ∧ P *ᵥ u = u := by
  let Jc : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 0 ∨ i = 1 then 1 else 0
  let VTilde : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 1 ∨ i = 2 then 1 else 0
  let V : Matrix (Fin 4) (Fin 1) ℝ := Matrix.of fun i _ ↦ if i = 2 ∨ i = 3 then 1 else 0
  have hJc_ne : Jc ≠ 0 := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 4) (Fin 1) ℝ ↦ M 0 0) h
    simp [Jc] at h0
  have hVT_ne : VTilde ≠ 0 := fun h ↦ by
    have h1 := congrArg (fun M : Matrix (Fin 4) (Fin 1) ℝ ↦ M 1 0) h
    simp [VTilde] at h1
  have hV_ne : V ≠ 0 := fun h ↦ by
    have h2 := congrArg (fun M : Matrix (Fin 4) (Fin 1) ℝ ↦ M 2 0) h
    simp [V] at h2
  have hJc_rank : Jc.rank = 1 := rank_col_one_of_ne_zero hJc_ne
  have hVT_rank : VTilde.rank = 1 := rank_col_one_of_ne_zero hVT_ne
  have hV_rank : V.rank = 1 := rank_col_one_of_ne_zero hV_ne
  let Jcomb := combinedUncertaintyMatrix Jc VTilde V
  have hcomb_inj : Function.Injective Jcomb.mulVec := by
    change Function.Injective Jcomb.mulVecLin
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro z hz
    have h0 : (Jcomb *ᵥ z) 0 = 0 := congrFun hz 0
    have h1 : (Jcomb *ᵥ z) 1 = 0 := congrFun hz 1
    have h3 : (Jcomb *ᵥ z) 3 = 0 := congrFun hz 3
    dsimp only [Jcomb] at h0 h1 h3
    rw [combinedUncertaintyMatrix_mulVec] at h0 h1 h3
    simp only [Pi.add_apply, Matrix.mulVec_apply, dotProduct, Fin.sum_univ_one, Jc, VTilde, V]
      at h0 h1 h3
    norm_num at h0 h1 h3
    funext idx
    simp only [Pi.zero_apply]
    rcases idx with (k | j) | j
    · obtain rfl : k = 0 := Fin.eq_zero k
      exact h0
    · obtain rfl : j = 0 := Fin.eq_zero j
      linarith
    · obtain rfl : j = 0 := Fin.eq_zero j
      exact h3
  refine ⟨Jc, VTilde, V, hJc_rank, hVT_rank, hV_rank, hcomb_inj, ?_⟩
  let P := gramComplProj Jcomb
  have hP_eq : P = pinvComplProj Jcomb := gramComplProj_combined_eq_pinvComplProj hcomb_inj
  have hP_proj : IsOrthogonalProjectionMatrix P :=
    isOrthogonalProjectionMatrix_gramComplProj_combined hcomb_inj
  have hP_Jc : P * Jc = 0 := gramComplProj_combined_mul_left hcomb_inj
  have hP_VT : P * VTilde = 0 := gramComplProj_combined_mul_middle hcomb_inj
  have hP_V : P * V = 0 := gramComplProj_combined_mul_right hcomb_inj
  have hP_rank : P.rank = 1 := by
    have hsum := P.mulVecLin.finrank_range_add_finrank_ker
    have hker : Module.finrank ℝ (LinearMap.ker P.mulVecLin) = 3 := by
      rw [hP_eq, ker_mulVecLin_pinvComplProj, ← Matrix.rank,
        (Matrix.rank_eq_card_iff_mulVec_injective Jcomb).mpr hcomb_inj]
      decide
    rw [← Matrix.rank, hker, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at hsum
    omega
  refine ⟨hP_eq, hP_proj, hP_Jc, hP_VT, hP_V, hP_rank, ![1, -1, 1, -1], ?_, ?_⟩
  · intro h
    have h0 := congrFun h 0
    simp at h0
  · let u : EuclideanSpace ℝ (Fin 4) := WithLp.toLp 2 ![1, -1, 1, -1]
    have hu_orth : u ∈ (LinearMap.range Jcomb.toEuclideanLin)ᗮ := by
      rw [Submodule.mem_orthogonal']
      rintro _ ⟨z, rfl⟩
      rw [PiLp.inner_apply, Fin.sum_univ_four]
      simp only [u, Jcomb, Matrix.toLpLin_apply, combinedUncertaintyMatrix_mulVec,
        Pi.add_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_one, Matrix.of_apply,
        WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
        Jc, VTilde, V, RCLike.inner_apply, conj_trivial]
      norm_num
    have hPu : (pinvComplProj Jcomb).toEuclideanLin u = u := by
      rw [toEuclideanLin_pinvComplProj]
      exact Submodule.starProjection_eq_self_iff.mpr hu_orth
    rw [show gramComplProj (combinedUncertaintyMatrix Jc VTilde V) = P from rfl, hP_eq]
    simpa [u, Matrix.toLpLin_apply] using congrArg WithLp.ofLp hPu

end Witness

end Papers.arxiv_2604_26548
