module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Quang Hung Tran, "A Projection Identity for
   Simplices: Sharp Inequalities, Converse Results, and Affine Projections", arXiv:2609.01226
   (v1), https://arxiv.org/abs/2609.01226. Original paper copyright (c) 2026 Quang Hung Tran,
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original author is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.GramMatrix
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.LinearAlgebra.AffineSpace.Simplex.Basic

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.InnerProductSpace.Trace
import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.UnitaryGroup
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Family
import TauCeti.Analysis.InnerProductSpace.OrthogonalFamily
import TauCeti.LinearAlgebra.Trace.Idempotent

/-!
# Standing Geometric Notation, Frame Operator, and Gram Matrix

This module formalizes Section 1 and Section 2.1 of Quang Hung Tran, *A Projection Identity for
Simplices: Sharp Inequalities, Converse Results, and Affine Projections* (`arXiv:2609.01226v1`):
standing geometric and operator carriers for edge systems in `EuclideanSpace ℝ (Fin n)`, the
frame matrix `M = E Eᵀ`, the frame endomorphism, the unit Gram matrix `G = Eᵀ E`, and the
subspace projection trace `tr(Q M)` and normalized squared distance sum.

## Main declarations

* `Papers.«arxiv-2609.01226».IsRightEdgeSystem`: predicate for a nonzero mutually orthogonal
  family of vectors `u : Fin n → EuclideanSpace ℝ (Fin n)`.
* `Papers.«arxiv-2609.01226».originSimplex`: the `n`-simplex with vertices `0, u 0, ..., u (n - 1)`
  when `u` is linearly independent.
* `Papers.«arxiv-2609.01226».unitEdge`: the normalized edge direction `‖u i‖⁻¹ • u i`.
* `Papers.«arxiv-2609.01226».orthotopeOpposite`: the opposite orthotope vertex `∑ i, u i`.
* `Papers.«arxiv-2609.01226».edgeRmsRadius`: the root-mean-square edge radius `√(∑ i, ‖u i‖ ^ 2)`.
* `Papers.«arxiv-2609.01226».scaledEdgePt`: the scaled edge point `lam • u i`.
* `Papers.«arxiv-2609.01226».unitEdgeMatrix`, `Papers.«arxiv-2609.01226».frameMatrix`,
  `Papers.«arxiv-2609.01226».frameEnd`, `Papers.«arxiv-2609.01226».unitGramMatrix`: the unit-edge
  column matrix, frame matrix, frame endomorphism, and unit Gram matrix, together with their trace,
  positivity, spectral, and orthogonality properties.
* `Papers.«arxiv-2609.01226».subspaceProjTrace`,
  `Papers.«arxiv-2609.01226».normalizedProjDistSqSum`: the subspace projection trace
  `tr(Q ∘ₗ frameEnd u)` and normalized squared distance sum.

## Source correspondence

`projection_identity_simplices.tex` (Sections 1 and 2.1,
`arXiv:2609.01226v1`, `\eqref{eq:trM}`, lines 56–143) →
`IsRightEdgeSystem`, `originSimplex`, `unitEdge`, `orthotopeOpposite`, `edgeRmsRadius`,
`scaledEdgePt`, `unitEdgeMatrix`, `frameMatrix`, `frameEnd`, `unitGramMatrix`,
`trace_frameMatrix`, `trace_unitGramMatrix`, `trace_frameEnd`,
`posDef_unitGramMatrix_of_linearIndependent`, `posDef_frameMatrix_of_linearIndependent`,
`frameMatrix_eq_one_iff`, `frameEnd_eq_id_iff`, `subspaceProjTrace`,
`subspaceProjTrace_of_isRightEdgeSystem`, `normalizedProjDistSqSum`.
-/

@[expose] public section

namespace Papers.arxiv_2609_01226

open Module Finset
open scoped InnerProductSpace Matrix

/-! ### Standing Geometric Carriers and Edge Systems -/

section EdgeSystem

/-- A family of `n` vectors in `ℝ^n` is a *right edge system* if every vector is nonzero and
distinct vectors are mutually orthogonal. -/
def IsRightEdgeSystem {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) : Prop :=
  (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0

@[simp, grind =]
theorem isRightEdgeSystem_iff {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} :
    IsRightEdgeSystem u ↔ (∀ i, u i ≠ 0) ∧ Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0 :=
  Iff.rfl

theorem IsRightEdgeSystem.ne_zero {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) (i : Fin n) : u i ≠ 0 :=
  hu.1 i

theorem IsRightEdgeSystem.pairwise_inner_eq_zero {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0 :=
  hu.2

/-- A right edge system is linearly independent. -/
theorem IsRightEdgeSystem.linearIndependent {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : LinearIndependent ℝ u :=
  linearIndependent_of_ne_zero_of_inner_eq_zero hu.1 hu.2

/-- A right edge system in `ℝ^n` forms a basis of `ℝ^n`. -/
noncomputable def IsRightEdgeSystem.basis {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : Module.Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent (by simp)

@[simp]
theorem IsRightEdgeSystem.coe_basis {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : ⇑hu.basis = u :=
  coe_basisOfLinearIndependentOfCardEqFinrank' u hu.linearIndependent (by simp)

/-- The simplex in `ℝ^n` with vertex `0` and edge vectors `u 0, ..., u (n - 1)`, constructed from
a linearly independent family `u`. -/
noncomputable def originSimplex {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) : Affine.Simplex ℝ (EuclideanSpace ℝ (Fin n)) n where
  points := Fin.cons 0 u
  independent := by
    rw [affineIndependent_iff_linearIndependent_vsub ℝ _ (0 : Fin (n + 1))]
    refine (linearIndependent_equiv' (finSuccAboveEquiv (0 : Fin (n + 1))).symm ?_).mpr hu
    funext ⟨x, hx⟩
    cases x using Fin.cases with
    | zero => exact (hx rfl).elim
    | succ k =>
      have hk : (finSuccAboveEquiv (0 : Fin (n + 1))).symm ⟨k.succ, hx⟩ = k := by
        rw [Equiv.symm_apply_eq, finSuccAboveEquiv_apply]
        simp
      simp [hk]

@[simp]
theorem originSimplex_points_zero {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) : (originSimplex u hu).points 0 = 0 :=
  rfl

@[simp]
theorem originSimplex_points_succ {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (hu : LinearIndependent ℝ u) (i : Fin n) : (originSimplex u hu).points i.succ = u i :=
  rfl

/-- The normalized edge vector `‖u i‖⁻¹ • u i`. -/
noncomputable def unitEdge {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    EuclideanSpace ℝ (Fin n) :=
  ‖u i‖⁻¹ • u i

theorem unitEdge_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    unitEdge u i = ‖u i‖⁻¹ • u i :=
  rfl

@[simp]
theorem norm_unitEdge {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : u i ≠ 0) : ‖unitEdge u i‖ = 1 := by
  rw [unitEdge_def]
  exact norm_smul_inv_norm hi

theorem smul_unitEdge {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} {i : Fin n}
    (hi : u i ≠ 0) : ‖u i‖ • unitEdge u i = u i := by
  rw [unitEdge_def, smul_inv_smul₀ (norm_ne_zero_iff.mpr hi)]

/-- The unit edges of a right edge system form an orthonormal family. -/
theorem orthonormal_unitEdge {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : Orthonormal ℝ (unitEdge u) := by
  refine ⟨fun i ↦ norm_unitEdge (hu.ne_zero i), fun i j hij ↦ ?_⟩
  change ⟪unitEdge u i, unitEdge u j⟫_ℝ = 0
  rw [unitEdge_def, unitEdge_def, real_inner_smul_left, real_inner_smul_right,
    hu.pairwise_inner_eq_zero hij, mul_zero, mul_zero]

/-- The orthonormal basis formed by the unit edges of a right edge system in `ℝ^n`. -/
noncomputable def unitEdgeOrthonormalBasis {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : OrthonormalBasis (Fin n) ℝ (EuclideanSpace ℝ (Fin n)) :=
  (basisOfLinearIndependentOfCardEqFinrank' (unitEdge u)
    (orthonormal_unitEdge hu).linearIndependent (by simp)).toOrthonormalBasis
    (by
      rw [coe_basisOfLinearIndependentOfCardEqFinrank']
      exact orthonormal_unitEdge hu)

@[simp]
theorem coe_unitEdgeOrthonormalBasis {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) : ⇑(unitEdgeOrthonormalBasis hu) = unitEdge u := by
  rw [unitEdgeOrthonormalBasis, Module.Basis.coe_toOrthonormalBasis,
    coe_basisOfLinearIndependentOfCardEqFinrank']

/-- The vertex `P = ∑ i, u i` of the orthotope opposite to the origin `S = 0`. -/
noncomputable def orthotopeOpposite {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) :=
  ∑ i, u i

theorem orthotopeOpposite_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    orthotopeOpposite u = ∑ i, u i :=
  rfl

/-- The root-mean-square edge radius `ρ = √(∑ i, ‖u i‖ ^ 2)`. -/
noncomputable def edgeRmsRadius {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) : ℝ :=
  √(∑ i, ‖u i‖ ^ 2)

theorem edgeRmsRadius_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    edgeRmsRadius u = √(∑ i, ‖u i‖ ^ 2) :=
  rfl

theorem edgeRmsRadius_nonneg {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    0 ≤ edgeRmsRadius u :=
  Real.sqrt_nonneg _

@[simp]
theorem edgeRmsRadius_sq {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    edgeRmsRadius u ^ 2 = ∑ i, ‖u i‖ ^ 2 := by
  rw [edgeRmsRadius_def, Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]

/-- Higher-dimensional Pythagorean theorem for mutually orthogonal edge vectors:
`dist 0 P ^ 2 = ∑ i, dist 0 (u i) ^ 2`. -/
theorem dist_orthotopeOpposite_sq_eq_sum_sq {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) :
    dist 0 (orthotopeOpposite u) ^ 2 = ∑ i, dist 0 (u i) ^ 2 := by
  simp only [dist_zero_left, orthotopeOpposite_def]
  rw [← real_inner_self_eq_norm_sq, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_sum, Finset.sum_eq_single i]
  · exact real_inner_self_eq_norm_sq (u i)
  · intro j _ hji
    exact hu hji.symm
  · intro hi
    exact absurd (Finset.mem_univ i) hi

/-- For mutually orthogonal edge vectors, the diagonal distance `dist 0 P` equals
`edgeRmsRadius u`. -/
theorem dist_orthotopeOpposite_eq_edgeRmsRadius {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : Pairwise fun i j ↦ ⟪u i, u j⟫_ℝ = 0) :
    dist 0 (orthotopeOpposite u) = edgeRmsRadius u := by
  rw [edgeRmsRadius_def]
  have h := dist_orthotopeOpposite_sq_eq_sum_sq hu
  simp only [dist_zero_left] at h
  rw [← h, Real.sqrt_sq (norm_nonneg _), dist_zero_left]

/-- The scaled edge point `B_i = λ u_i`. -/
noncomputable def scaledEdgePt {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (lam : ℝ)
    (i : Fin n) : EuclideanSpace ℝ (Fin n) :=
  lam • u i

theorem scaledEdgePt_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (lam : ℝ) (i : Fin n) :
    scaledEdgePt u lam i = lam • u i :=
  rfl

@[simp]
theorem scaledEdgePt_zero {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    scaledEdgePt u 0 i = 0 := by
  rw [scaledEdgePt_def, zero_smul]

@[simp]
theorem scaledEdgePt_one {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    scaledEdgePt u 1 i = u i := by
  rw [scaledEdgePt_def, one_smul]

end EdgeSystem

/-! ### Frame Matrix, Frame Endomorphism, and Unit Gram Matrix -/

section FrameAndGram

/-- The `n × n` matrix `E = [e_0 ⋯ e_{n-1}]` whose columns are the unit edge vectors. -/
noncomputable def unitEdgeMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun j i ↦ unitEdge u i j

@[simp]
theorem unitEdgeMatrix_apply {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) (j i : Fin n) :
    unitEdgeMatrix u j i = unitEdge u i j :=
  rfl

/-- The frame matrix `M = E Eᵀ` of the unit edge vectors. -/
noncomputable def frameMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  unitEdgeMatrix u * (unitEdgeMatrix u)ᵀ

theorem frameMatrix_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    frameMatrix u = unitEdgeMatrix u * (unitEdgeMatrix u)ᵀ :=
  rfl

/-- The frame endomorphism `x ↦ M x` on `ℝ^n`. -/
noncomputable def frameEnd {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →ₗ[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanLin (frameMatrix u)

theorem frameEnd_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    frameEnd u = Matrix.toEuclideanLin (frameMatrix u) :=
  rfl

@[simp]
theorem frameEnd_apply {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    frameEnd u x = ∑ i, ⟪unitEdge u i, x⟫_ℝ • unitEdge u i := by
  ext j
  rw [frameEnd_def, Matrix.toLpLin_apply]
  simp only [frameMatrix_def, Matrix.mul_apply, Matrix.transpose_apply, unitEdgeMatrix_apply,
    Matrix.mulVec, dotProduct, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simp only [WithLp.ofLp_sum, WithLp.ofLp_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  ring

theorem isSymmetric_frameEnd {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    (frameEnd u).IsSymmetric := by
  intro x y
  simp only [frameEnd_apply, sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [real_inner_comm x (unitEdge u i), mul_comm]

theorem isHermitian_frameMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    (frameMatrix u).IsHermitian := by
  rw [frameMatrix_def]
  exact Matrix.isHermitian_mul_conjTranspose_self (unitEdgeMatrix u)

theorem posSemidef_frameMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    (frameMatrix u).PosSemidef := by
  rw [frameMatrix_def]
  exact Matrix.posSemidef_self_mul_conjTranspose (unitEdgeMatrix u)

/-- The Gram matrix `G = (⟪e_i, e_j⟫)_{i,j}` of the unit edge vectors. -/
noncomputable def unitGramMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    Matrix (Fin n) (Fin n) ℝ :=
  Matrix.gram ℝ (unitEdge u)

theorem unitGramMatrix_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    unitGramMatrix u = Matrix.gram ℝ (unitEdge u) :=
  rfl

theorem unitGramMatrix_eq_transpose_mul {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    unitGramMatrix u = (unitEdgeMatrix u)ᵀ * unitEdgeMatrix u := by
  ext i j
  rw [unitGramMatrix_def, Matrix.gram_apply, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  simp [RCLike.inner_apply, mul_comm]

theorem posSemidef_unitGramMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    (unitGramMatrix u).PosSemidef :=
  Matrix.posSemidef_gram ℝ (unitEdge u)

theorem charpoly_frameMatrix_eq_unitGramMatrix {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n)) :
    (frameMatrix u).charpoly = (unitGramMatrix u).charpoly := by
  rw [frameMatrix_def, unitGramMatrix_eq_transpose_mul, Matrix.charpoly_mul_comm]

private theorem trace_mul_transpose_unitEdgeMatrix {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    ((unitEdgeMatrix u)ᵀ * unitEdgeMatrix u).trace = (n : ℝ) := by
  rw [← unitGramMatrix_eq_transpose_mul, unitGramMatrix_def, Matrix.trace]
  calc
    ∑ i : Fin n, Matrix.gram ℝ (unitEdge u) i i
        = ∑ i : Fin n, ⟪unitEdge u i, unitEdge u i⟫_ℝ := rfl
    _ = ∑ i : Fin n, (1 : ℝ) := by
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [real_inner_self_eq_norm_sq, norm_unitEdge (hu i), one_pow]
    _ = (n : ℝ) := by simp

theorem trace_unitGramMatrix {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    (unitGramMatrix u).trace = (n : ℝ) := by
  rw [unitGramMatrix_eq_transpose_mul]
  exact trace_mul_transpose_unitEdgeMatrix hu

theorem trace_frameMatrix {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    (frameMatrix u).trace = (n : ℝ) := by
  rw [frameMatrix_def, Matrix.trace_mul_comm]
  exact trace_mul_transpose_unitEdgeMatrix hu

theorem trace_frameEnd {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : ∀ i, u i ≠ 0) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (frameEnd u) = (n : ℝ) := by
  rw [frameEnd_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
    Matrix.trace_toLin_eq (frameMatrix u)]
  exact trace_frameMatrix hu

theorem posDef_unitGramMatrix_of_linearIndependent {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) :
    (unitGramMatrix u).PosDef := by
  rw [unitGramMatrix_def, Matrix.posDef_gram_iff_linearIndependent]
  have hne : ∀ i, u i ≠ 0 := hu.ne_zero
  have hu_eq : unitEdge u = fun i ↦
      (Units.mk0 (‖u i‖⁻¹) (inv_ne_zero (norm_ne_zero_iff.mpr (hne i))) : ℝ) • u i := rfl
  rw [hu_eq]
  exact hu.units_smul _

theorem posDef_frameMatrix_of_linearIndependent {n : ℕ}
    {u : Fin n → EuclideanSpace ℝ (Fin n)} (hu : LinearIndependent ℝ u) :
    (frameMatrix u).PosDef := by
  rw [frameMatrix_def]
  have hdet : ((unitEdgeMatrix u)ᵀ * unitEdgeMatrix u).det ≠ 0 := by
    rw [← unitGramMatrix_eq_transpose_mul]
    exact (posDef_unitGramMatrix_of_linearIndependent hu).det_pos.ne'
  rw [Matrix.det_mul, Matrix.det_transpose, mul_self_ne_zero] at hdet
  exact Matrix.PosDef.mul_conjTranspose_self (unitEdgeMatrix u)
    (Matrix.vecMul_injective_iff_isUnit.mpr (Matrix.isUnit_iff_isUnit_det _ |>.mpr
      (Ne.isUnit hdet)))

theorem unitEdgeMatrix_mem_orthogonalGroup_iff {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) :
    unitEdgeMatrix u ∈ Matrix.orthogonalGroup (Fin n) ℝ ↔ IsRightEdgeSystem u := by
  rw [Matrix.mem_orthogonalGroup_iff', ← unitGramMatrix_eq_transpose_mul, unitGramMatrix_def,
    Matrix.gram_eq_one_iff_orthonormal]
  refine ⟨fun hon ↦ ⟨hu, fun i j hij ↦ ?_⟩, fun hr ↦ orthonormal_unitEdge hr⟩
  have h0 : ⟪unitEdge u i, unitEdge u j⟫_ℝ = 0 := hon.inner_eq_zero hij
  rw [unitEdge_def, unitEdge_def, real_inner_smul_left, real_inner_smul_right] at h0
  have hi : ‖u i‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hu i))
  have hj : ‖u j‖⁻¹ ≠ 0 := inv_ne_zero (norm_ne_zero_iff.mpr (hu j))
  exact (mul_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hi)).resolve_left hj

theorem frameMatrix_eq_one_iff {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) : frameMatrix u = 1 ↔ IsRightEdgeSystem u := by
  rw [← unitEdgeMatrix_mem_orthogonalGroup_iff hu, Matrix.mem_orthogonalGroup_iff, frameMatrix_def]

theorem frameEnd_eq_id_iff {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : ∀ i, u i ≠ 0) : frameEnd u = LinearMap.id ↔ IsRightEdgeSystem u := by
  rw [← frameMatrix_eq_one_iff hu, frameEnd_def, ← Matrix.toLpLin_one 2 (R := ℝ) (n := Fin n)]
  exact Matrix.toEuclideanLin.injective.eq_iff

end FrameAndGram

/-! ### Subspace Projection Trace and Normalized Distance Sum -/

section SubspaceProjection

/-- The subspace projection trace `tr(Q M)` for the orthogonal projection `Q` onto `L` and the
frame operator `M` of `u`. -/
noncomputable def subspaceProjTrace {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) : ℝ :=
  LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) (L.starProjection.toLinearMap ∘ₗ frameEnd u)

theorem subspaceProjTrace_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjTrace u L =
      LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n))
        (L.starProjection.toLinearMap ∘ₗ frameEnd u) :=
  rfl

private theorem trace_starProjection_eq_finrank {n : ℕ}
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    LinearMap.trace ℝ (EuclideanSpace ℝ (Fin n)) L.starProjection.toLinearMap =
      (Module.finrank ℝ L : ℝ) := by
  have htr := TauCeti.LinearMap.trace_eq_mul_finrank_range
    (f := (L.starProjection.toLinearMap : Module.End ℝ (EuclideanSpace ℝ (Fin n)))) (a := (1 : ℝ))
    (by
      ext1 x
      change L.starProjection (L.starProjection x) = (1 : ℝ) • L.starProjection x
      rw [one_smul]
      exact Submodule.starProjection_eq_self_iff.mpr (L.starProjection_apply_mem x))
  have hr : LinearMap.range L.starProjection.toLinearMap = L := L.range_starProjection
  rw [one_mul, hr] at htr
  exact htr

/-- For a right edge system in `ℝ^n`, the projection trace onto `L` equals `finrank ℝ L`. -/
theorem subspaceProjTrace_of_isRightEdgeSystem {n : ℕ} {u : Fin n → EuclideanSpace ℝ (Fin n)}
    (hu : IsRightEdgeSystem u) (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) :
    subspaceProjTrace u L = (Module.finrank ℝ L : ℝ) := by
  rw [subspaceProjTrace_def, (frameEnd_eq_id_iff hu.ne_zero).mpr hu, LinearMap.comp_id,
    trace_starProjection_eq_finrank]

/-- The normalized squared distance sum `∑ i, dist (λ u_i) (Q u_i) ^ 2 / dist 0 (u_i) ^ 2`. -/
noncomputable def normalizedProjDistSqSum {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) : ℝ :=
  ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2

theorem normalizedProjDistSqSum_def {n : ℕ} (u : Fin n → EuclideanSpace ℝ (Fin n))
    (L : Submodule ℝ (EuclideanSpace ℝ (Fin n))) (lam : ℝ) :
    normalizedProjDistSqSum u L lam =
      ∑ i, dist (scaledEdgePt u lam i) (L.starProjection (u i)) ^ 2 / dist 0 (u i) ^ 2 :=
  rfl

end SubspaceProjection

end Papers.arxiv_2609_01226

end
