module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ren-Cang Li, Li Wang, Mei Yang,
   "Convergence Analysis of Two Alternating Iterative Schemes for Tucker Decomposition",
   arXiv:2605.17793, https://arxiv.org/abs/2605.17793. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.NumericalAnalysis.LinearAlgebra.Householder
public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.InnerProductSpace.l2Space
public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import TauCeti.Analysis.InnerProductSpace.Projection.FrobeniusSine
public import TauCeti.Analysis.InnerProductSpace.Projection.Gap
public import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.KyFan

import TauCeti.Analysis.InnerProductSpace.FanDominance
import TauCeti.Analysis.InnerProductSpace.Orthonormal.Overlap
import TauCeti.Analysis.InnerProductSpace.Polar.Isometry
import TauCeti.Analysis.InnerProductSpace.RangeProjection
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Frobenius
import TauCeti.Analysis.InnerProductSpace.UnitarilyInvariantSeminorm.Schatten
import TauCeti.Analysis.Matrix.Eigenvalues.Basic
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.Analysis.Matrix.SingularValues
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Complex Stiefel Geometry, Canonical Angles, Polar Factors, and Basis Alignment

Matrix-analytic preliminaries over `ℂ` on the canonical Stiefel carrier `Matrix.IsUnitaryCols`
and Grassmannian sine distances (`Submodule.sinThetaFrobenius`, `Submodule.projectionGap`):
column spaces, canonical angles, unitarily invariant and Frobenius `sin Θ` distances, rectangular
orthonormal polar factors (existence, full-rank uniqueness, and closed-form inverse-square-root
formula), and unitary basis alignment.

## Main declarations

* `Papers.arxiv_2605_17793.isClosed_isUnitaryCols`,
  `Papers.arxiv_2605_17793.isCompact_isUnitaryCols`,
  `Papers.arxiv_2605_17793.colSpace`, `Papers.arxiv_2605_17793.starProjection_colSpace_eq`:
  compactness of `{P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols}` and projection formula.
* `Papers.arxiv_2605_17793.canonicalAngle`, `Papers.arxiv_2605_17793.sinThetaDiag`,
  `Papers.arxiv_2605_17793.sinHalfThetaDiag`, `Papers.arxiv_2605_17793.sinThetaFrob`,
  `Papers.arxiv_2605_17793.sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub`,
  `Papers.arxiv_2605_17793.dist2_eq_opNorm_proj_sub`: canonical angles and Grassmannian
  distances.
* `Papers.arxiv_2605_17793.IsPolarFactor`, `Papers.arxiv_2605_17793.exists_isPolarFactor`,
  `Papers.arxiv_2605_17793.isPolarFactor_unique_of_rank_eq`,
  `Papers.arxiv_2605_17793.isPolarFactor_of_fullRank_formula`: existence, uniqueness, and
  closed-form characterization of orthonormal polar factors.
* `Papers.arxiv_2605_17793.padRows`, `Papers.arxiv_2605_17793.basis_align_eq_ui`,
  `Papers.arxiv_2605_17793.basis_align_bounds_ui`,
  `Papers.arxiv_2605_17793.basis_align_frob_eq`,
  `Papers.arxiv_2605_17793.basis_align_frob_bounds`: basis alignment via the polar factor
  of `Xᴴ * Y`.

## Source correspondence

- Section `sec:angle-space` (`TDm.tex`, `arXiv:2605.17793`): `\label{eq:sinTheta:UI}`,
  `\label{eq:basis-align:equiv}`.
- Section `sec:ASI`: polar factor formula `\label{eq:krdl1980}`
  (`isPolarFactor_of_fullRank_formula`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_17793

open Matrix Module
open scoped Matrix Matrix.Norms.Frobenius ComplexOrder InnerProductSpace MatrixOrder

/-! ### 1. Complex Stiefel manifold (`Matrix.IsUnitaryCols`) and column spaces -/

/-- The set of complex `n × k` matrices with unitary columns is closed. -/
theorem isClosed_isUnitaryCols (k n : ℕ) :
    IsClosed {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} := by
  have heq : {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} =
      (fun P : Matrix (Fin n) (Fin k) ℂ ↦ Pᴴ * P) ⁻¹' {1} := by
    ext P; simp [Matrix.isUnitaryCols_iff]
  rw [heq]
  exact isClosed_singleton.preimage (by fun_prop)

/-- The set of complex `n × k` matrices with unitary columns is compact. -/
theorem isCompact_isUnitaryCols (k n : ℕ) :
    IsCompact {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} := by
  refine (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦
    isCompact_closedBall (0 : ℂ) 1).of_isClosed_subset (isClosed_isUnitaryCols k n) ?_
  intro (P : Matrix (Fin n) (Fin k) ℂ) hP i _ j _
  have hP' : Pᴴ * P = 1 := Matrix.isUnitaryCols_iff.mp hP
  have hcol : ∑ r : Fin n, ‖P r j‖ ^ 2 = 1 := by
    have hdiag := congrArg (fun M : Matrix (Fin k) (Fin k) ℂ ↦ M j j) hP'
    rw [Matrix.one_apply_eq] at hdiag
    have hsum : ((∑ r : Fin n, ‖P r j‖ ^ 2 : ℝ) : ℂ) = 1 := by
      rw [← hdiag, Matrix.mul_apply, Complex.ofReal_sum]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [conjTranspose_apply, RCLike.star_def, mul_comm, Complex.mul_conj,
        Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
    exact_mod_cast hsum
  have hle : ‖P i j‖ ^ 2 ≤ 1 :=
    hcol ▸ Finset.single_le_sum (fun r _ ↦ sq_nonneg ‖P r j‖) (Finset.mem_univ i)
  simpa [dist_zero_right] using (sq_le_one_iff₀ (norm_nonneg (P i j))).mp hle

/-- A square matrix has unitary columns if and only if it belongs to `Matrix.unitaryGroup`. -/
theorem isUnitaryCols_iff_mem_unitaryGroup {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ} :
    Q.IsUnitaryCols ↔ Q ∈ Matrix.unitaryGroup (Fin k) ℂ := by
  rw [Matrix.isUnitaryCols_iff, Matrix.mem_unitaryGroup_iff']
  rfl

/-- A square matrix with unitary columns also satisfies `Q * Qᴴ = 1`. -/
theorem mul_conjTranspose_eq_one_of_isUnitaryCols {k : ℕ} {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : Q.IsUnitaryCols) : Q * Qᴴ = 1 := by
  simpa [star_eq_conjTranspose] using
    Matrix.mem_unitaryGroup_iff.mp (isUnitaryCols_iff_mem_unitaryGroup.mp hQ)

/-- Inner product identity `(P * x, Q * y) = (x, (Pᴴ * Q) * y)` on Euclidean space. -/
theorem inner_toEuclideanLin_conjTranspose_mul {k n : ℕ}
    (P Q : Matrix (Fin n) (Fin k) ℂ) (x y : EuclideanSpace ℂ (Fin k)) :
    ⟪P.toEuclideanLin x, Q.toEuclideanLin y⟫_ℂ = ⟪x, (Pᴴ * Q).toEuclideanLin y⟫_ℂ := by
  rw [← LinearMap.adjoint_inner_right, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
  simp [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same]

/-- If `P` has unitary columns, `P.toEuclideanLin` is an isometry. -/
theorem isometry_toEuclideanLin_of_isUnitaryCols {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) : Isometry P.toEuclideanLin := by
  refine AddMonoidHomClass.isometry_of_norm P.toEuclideanLin fun x ↦ ?_
  have hinner : ⟪P.toEuclideanLin x, P.toEuclideanLin x⟫_ℂ = ⟪x, x⟫_ℂ := by
    rw [inner_toEuclideanLin_conjTranspose_mul, Matrix.isUnitaryCols_iff.mp hP,
      toEuclideanLin, toLpLin_one, LinearMap.id_apply]
  have hsq : ‖P.toEuclideanLin x‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at hinner
    exact_mod_cast hinner
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq

/-- A matrix `P` with unitary columns bundled as a linear isometry `ℂᵏ →ₗᵢ[ℂ] ℂⁿ`. -/
noncomputable def unitaryColsLinearIsometry {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    EuclideanSpace ℂ (Fin k) →ₗᵢ[ℂ] EuclideanSpace ℂ (Fin n) where
  toLinearMap := P.toEuclideanLin
  norm_map' :=
    (AddMonoidHomClass.isometry_iff_norm _).mp (isometry_toEuclideanLin_of_isUnitaryCols hP)

/-- Underlying linear map of `unitaryColsLinearIsometry`. -/
@[simp, grind =]
theorem unitaryColsLinearIsometry_toLinearMap {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    (unitaryColsLinearIsometry hP).toLinearMap = P.toEuclideanLin := by rfl

/-- Evaluation of `unitaryColsLinearIsometry`. -/
@[simp, grind =]
theorem unitaryColsLinearIsometry_apply {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) (x : EuclideanSpace ℂ (Fin k)) :
    unitaryColsLinearIsometry hP x = P.toEuclideanLin x := by rfl

/-- The column space of `P : Matrix (Fin n) (Fin k) ℂ` inside `EuclideanSpace ℂ (Fin n)`. -/
noncomputable def colSpace {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℂ) :
    Submodule ℂ (EuclideanSpace ℂ (Fin n)) :=
  LinearMap.range P.toEuclideanLin

/-- Definitional expansion of `colSpace`. -/
theorem colSpace_def {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℂ) :
    colSpace P = LinearMap.range P.toEuclideanLin := by rfl

/-- Every matrix with unitary columns has column space of dimension `k`. -/
theorem finrank_colSpace_of_isUnitaryCols {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) : Module.finrank ℂ (colSpace P) = k := by
  rw [colSpace_def, ← Matrix.rank_eq_finrank_range_toEuclideanLin,
    hP.rank_eq_card, Fintype.card_fin]

/-- Any `n × k` matrix with unitary columns satisfies `k ≤ n`. -/
theorem le_dim_of_isUnitaryCols {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) : k ≤ n := by
  simpa only [Fintype.card_fin] using hP.card_le

private lemma stdEmbed_isUnitaryCols {k n : ℕ} (hk : k ≤ n) :
    (Matrix.of fun (i : Fin n) (j : Fin k) ↦ if i.val = j.val then (1 : ℂ) else 0).IsUnitaryCols :=
  by
  rw [Matrix.isUnitaryCols_iff]
  ext a b
  simp only [Matrix.mul_apply, conjTranspose_apply, Matrix.of_apply, apply_ite star, star_one,
    star_zero, Matrix.one_apply]
  rcases eq_or_ne a b with rfl | hab
  · simp only [↓reduceIte]
    rw [Finset.sum_eq_single ⟨a.val, lt_of_lt_of_le a.isLt hk⟩]
    · simp
    · intro r _ hr
      simp [show r.val ≠ a.val from fun h ↦ hr (Fin.ext h)]
    · simp
  · simp only [hab, ↓reduceIte]
    refine Finset.sum_eq_zero fun r _ ↦ ?_
    by_cases h : r.val = a.val
    · have hb : a.val ≠ b.val := fun hb ↦ hab (Fin.ext hb)
      simp [h, hb]
    · simp [h]

/-- There exists an `n × k` matrix with unitary columns if and only if `k ≤ n`. -/
theorem exists_isUnitaryCols_iff (k n : ℕ) :
    (∃ P : Matrix (Fin n) (Fin k) ℂ, P.IsUnitaryCols) ↔ k ≤ n :=
  ⟨fun ⟨_, hP⟩ ↦ le_dim_of_isUnitaryCols hP, fun hk ↦ ⟨_, stdEmbed_isUnitaryCols hk⟩⟩

/-- For `P` with unitary columns, the orthogonal projection onto `colSpace P` is
`Matrix.toEuclideanCLM (P * Pᴴ)`. -/
theorem starProjection_colSpace_eq {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    (colSpace P).starProjection = Matrix.toEuclideanCLM (𝕜 := ℂ) (P * Pᴴ) := by
  let B : EuclideanSpace ℂ (Fin k) →L[ℂ] EuclideanSpace ℂ (Fin n) :=
    P.toEuclideanLin.toContinuousLinearMap
  have hB : Isometry B := isometry_toEuclideanLin_of_isUnitaryCols hP
  have hrange : B.range = colSpace P := (colSpace_def P).symm
  have hadj : (ContinuousLinearMap.adjoint B :
      EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin k)) = Pᴴ.toEuclideanLin := by
    refine LinearMap.ext fun x ↦ ext_inner_right ℂ fun z ↦ ?_
    change ⟪ContinuousLinearMap.adjoint B x, z⟫_ℂ = ⟪Pᴴ.toEuclideanLin x, z⟫_ℂ
    rw [ContinuousLinearMap.adjoint_inner_left, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      LinearMap.adjoint_inner_left]
    rfl
  have hcomp : B ∘L ContinuousLinearMap.adjoint B = Matrix.toEuclideanCLM (𝕜 := ℂ) (P * Pᴴ) := by
    refine ContinuousLinearMap.ext fun x ↦ ?_
    rw [ContinuousLinearMap.comp_apply, Matrix.toEuclideanCLM_apply]
    have hadjx : ContinuousLinearMap.adjoint B x = Pᴴ.toEuclideanLin x :=
      LinearMap.congr_fun hadj x
    change P.toEuclideanLin (ContinuousLinearMap.adjoint B x) = _
    rw [hadjx]
    change (P.toEuclideanLin ∘ₗ Pᴴ.toEuclideanLin) x = (P * Pᴴ).toEuclideanLin x
    rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same]
  rw [← hrange, ← hcomp]
  exact (ContinuousLinearMap.comp_adjoint_eq_starProjection_range hB).symm

/-- Right multiplication by a square unitary matrix leaves the column space unchanged. -/
theorem colSpace_mul_unitary {k n : ℕ} (P : Matrix (Fin n) (Fin k) ℂ)
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.IsUnitaryCols) :
    colSpace (P * Q) = colSpace P := by
  have hQ' : Q * Qᴴ = 1 := mul_conjTranspose_eq_one_of_isUnitaryCols hQ
  have hsurj : Function.Surjective Q.toEuclideanLin := by
    intro y
    refine ⟨Qᴴ.toEuclideanLin y, ?_⟩
    rw [← LinearMap.comp_apply, Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, hQ',
      Matrix.toLpLin_one, LinearMap.id_apply]
  rw [colSpace_def, colSpace_def, Matrix.toEuclideanLin, Matrix.toLpLin_mul_same,
    LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr hsurj)]

/-- The matrix Frobenius norm agrees with the unitarily invariant Frobenius seminorm of
`A.toEuclideanLin`. -/
theorem frobenius_norm_eq_uiFrobenius {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ‖A‖ = TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
      (EuclideanSpace ℂ (Fin n)) (EuclideanSpace ℂ (Fin m)) A.toEuclideanLin := by
  let eN := EuclideanSpace.basisFun (Fin n) ℂ
  let eM := EuclideanSpace.basisFun (Fin m) ℂ
  have h := LinearMap.frobenius_norm_toMatrix (Matrix.toLin eN.toBasis eM.toBasis A) eN eM
  rw [LinearMap.toMatrix_toLin, ← Matrix.toEuclideanLin_eq_toLin_orthonormal] at h
  exact h

/-- Squared Frobenius norm as the trace of `Aᴴ * A`. -/
theorem frobenius_norm_sq_eq_trace {m n : ℕ} (A : Matrix (Fin m) (Fin n) ℂ) :
    ((‖A‖ ^ 2 : ℝ) : ℂ) = (Aᴴ * A).trace := by
  rw [← Matrix.frobenius_inner_eq_trace_conjTranspose_mul, inner_self_eq_norm_sq_to_K]
  push_cast
  rfl

/-- Matrix trace agrees with `LinearMap.trace` of `A.toEuclideanLin`. -/
theorem trace_eq_trace_toEuclideanLin {k : ℕ} (A : Matrix (Fin k) (Fin k) ℂ) :
    A.trace = LinearMap.trace ℂ _ A.toEuclideanLin := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact (Matrix.trace_toLin_eq A (EuclideanSpace.basisFun (Fin k) ℂ).toBasis).symm

/-- Columns of a matrix with unitary columns form an orthonormal family spanning `colSpace P`. -/
theorem isUnitaryCols_col_orthonormal_span {k n : ℕ} {P : Matrix (Fin n) (Fin k) ℂ}
    (hP : P.IsUnitaryCols) :
    Orthonormal ℂ (fun j : Fin k ↦ P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) ∧
      Submodule.span ℂ (Set.range fun j : Fin k ↦
        P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) = colSpace P := by
  refine ⟨(EuclideanSpace.basisFun (Fin k) ℂ).orthonormal.comp_linearIsometry
    (unitaryColsLinearIsometry hP), ?_⟩
  have hset : Set.range (fun j : Fin k ↦
      P.toEuclideanLin (EuclideanSpace.basisFun (Fin k) ℂ j)) =
      P.toEuclideanLin '' Set.range (EuclideanSpace.basisFun (Fin k) ℂ) :=
    Set.range_comp P.toEuclideanLin _
  have hspan : Submodule.span ℂ (Set.range (EuclideanSpace.basisFun (Fin k) ℂ)) = ⊤ :=
    (EuclideanSpace.basisFun (Fin k) ℂ).toBasis.span_eq
  rw [colSpace_def, hset, ← Submodule.map_span, hspan, Submodule.map_top]

/-- Singular values of a positive semidefinite matrix equal its decreasing eigenvalues. -/
theorem posSemidef_singularValues_eq_eigenvalues₀ {k : ℕ} {Λ : Matrix (Fin k) (Fin k) ℂ}
    (hΛ : Λ.PosSemidef) (i : Fin k) :
    Λ.toEuclideanLin.singularValues i =
      hΛ.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) := by
  have hsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΛ.isHermitian
  let b := (hsymm.eigenvectorBasis finrank_euclideanSpace).reindex
    (finCongr (Fintype.card_fin k))
  have hsq : Λ.toEuclideanLin.singularValues i ^ 2 =
      hΛ.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm i) ^ 2 := by
    refine Λ.toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis b
      (fun a b' hab ↦ pow_le_pow_left₀ (hΛ.eigenvalues₀_nonneg _)
        (hΛ.isHermitian.eigenvalues₀_antitone hab) 2) (fun m ↦ ?_) i
    have hm := hsymm.apply_eigenvectorBasis finrank_euclideanSpace
      (Fin.cast (Fintype.card_fin k).symm m)
    have hadj : Λ.toEuclideanLin.adjoint = Λ.toEuclideanLin := by
      rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hΛ.isHermitian.eq]
    have hbm : b m = hsymm.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin k).symm m) := by
      simp [b, OrthonormalBasis.reindex_apply, finCongr]
    rw [LinearMap.comp_apply, hadj, hbm, hm, map_smul, hm, smul_smul, ← RCLike.ofReal_mul, ← sq]
    rfl
  exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hΛ.eigenvalues₀_nonneg _)).mp hsq

/-! ### 2. Canonical angles and unitarily invariant distances -/

/-- The `i`-th canonical angle `θ_i = arccos σ_{k - 1 - i}(Xᴴ * Y)` between `X` and `Y`,
ordered nonincreasingly `θ_0 ≥ θ_1 ≥ ⋯ ≥ θ_{k-1}`. -/
noncomputable def canonicalAngle {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) : ℝ :=
  Real.arccos ((Xᴴ * Y).toEuclideanLin.singularValues (k - 1 - i.val))

/-- Definitional expansion of `canonicalAngle`. -/
theorem canonicalAngle_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) :
    canonicalAngle X Y i =
      Real.arccos ((Xᴴ * Y).toEuclideanLin.singularValues (k - 1 - i.val)) := by rfl

/-- Canonical angles are nonnegative. -/
theorem canonicalAngle_nonneg {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) :
    0 ≤ canonicalAngle X Y i :=
  Real.arccos_nonneg _

/-- Canonical angles are bounded above by `π / 2`. -/
theorem canonicalAngle_le_pi_div_two {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i : Fin k) :
    canonicalAngle X Y i ≤ Real.pi / 2 :=
  Real.arccos_le_pi_div_two.mpr (LinearMap.singularValues_nonneg _ _)

/-- Canonical angles are ordered nonincreasingly. -/
theorem canonicalAngle_antitone {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    Antitone (canonicalAngle X Y) := fun _ _ hij ↦
  Real.arccos_le_arccos
    (LinearMap.singularValues_antitone _ (Nat.sub_le_sub_left (Fin.val_le_of_le hij) (k - 1)))

private lemma singularValues_conjTranspose_mul_le_one {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (m : ℕ) :
    (Xᴴ * Y).toEuclideanLin.singularValues m ≤ 1 := by
  refine LinearMap.singularValues_le_of_norm_apply_le zero_le_one (fun x ↦ ?_) m
  have hYnorm : ‖Y.toEuclideanLin x‖ = ‖x‖ :=
    (AddMonoidHomClass.isometry_iff_norm _).mp (isometry_toEuclideanLin_of_isUnitaryCols hY) x
  have hXadj : ‖Xᴴ.toEuclideanLin (Y.toEuclideanLin x)‖ ≤ 1 * ‖Y.toEuclideanLin x‖ := by
    rw [Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
    exact LinearMap.norm_adjoint_apply_le zero_le_one (fun z ↦ by
      rw [one_mul]
      exact ((AddMonoidHomClass.isometry_iff_norm _).mp
        (isometry_toEuclideanLin_of_isUnitaryCols hX) z).le) _
  simpa [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, hYnorm] using hXadj

/-- For `X, Y` with unitary columns, `cos (canonicalAngle X Y i)` equals
`σ_{k - 1 - i}(Xᴴ * Y)`. -/
theorem cos_canonicalAngle {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (i : Fin k) :
    Real.cos (canonicalAngle X Y i) =
      (Xᴴ * Y).toEuclideanLin.singularValues (k - 1 - i.val) := by
  rw [canonicalAngle_def]
  have hnn := LinearMap.singularValues_nonneg (Xᴴ * Y).toEuclideanLin (k - 1 - i.val)
  exact Real.cos_arccos (by linarith) (singularValues_conjTranspose_mul_le_one hX hY _)

/-- The diagonal matrix `sin Θ(X, Y)` of sines of canonical angles. -/
noncomputable def sinThetaDiag {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sin (canonicalAngle X Y i) : ℂ)

/-- Definitional expansion of `sinThetaDiag`. -/
theorem sinThetaDiag_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    sinThetaDiag X Y = Matrix.diagonal fun i ↦ (Real.sin (canonicalAngle X Y i) : ℂ) := by rfl

/-- Entrywise evaluation of `sinThetaDiag`. -/
@[simp, grind =]
theorem sinThetaDiag_apply {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i j : Fin k) :
    sinThetaDiag X Y i j = if i = j then (Real.sin (canonicalAngle X Y i) : ℂ) else 0 := by
  simp [sinThetaDiag, Matrix.diagonal_apply]

/-- The diagonal matrix `sin(Θ(X, Y) / 2)` of sines of half the canonical angles. -/
noncomputable def sinHalfThetaDiag {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    Matrix (Fin k) (Fin k) ℂ :=
  Matrix.diagonal fun i ↦ (Real.sin (canonicalAngle X Y i / 2) : ℂ)

/-- Definitional expansion of `sinHalfThetaDiag`. -/
theorem sinHalfThetaDiag_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    sinHalfThetaDiag X Y =
      Matrix.diagonal fun i ↦ (Real.sin (canonicalAngle X Y i / 2) : ℂ) := by rfl

/-- Entrywise evaluation of `sinHalfThetaDiag`. -/
@[simp, grind =]
theorem sinHalfThetaDiag_apply {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) (i j : Fin k) :
    sinHalfThetaDiag X Y i j =
      if i = j then (Real.sin (canonicalAngle X Y i / 2) : ℂ) else 0 := by
  simp [sinHalfThetaDiag, Matrix.diagonal_apply]

/-- The Frobenius `sin Θ` distance between `colSpace X` and `colSpace Y`. -/
noncomputable def sinThetaFrob {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) : ℝ :=
  (colSpace X).sinThetaFrobenius (colSpace Y)

/-- Definitional expansion of `sinThetaFrob`. -/
theorem sinThetaFrob_def {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) :
    sinThetaFrob X Y = (colSpace X).sinThetaFrobenius (colSpace Y) := by rfl

/-- Nonnegativity of `sinThetaFrob`. -/
theorem sinThetaFrob_nonneg {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ) : 0 ≤ sinThetaFrob X Y :=
  Submodule.sinThetaFrobenius_nonneg _ _

private lemma principalSines_colSpace_eq_sin_canonicalAngle {n k : ℕ}
    {X Y : Matrix (Fin n) (Fin k) ℂ} (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (i : Fin k) :
    (colSpace X).principalSines (colSpace Y) i = Real.sin (canonicalAngle X Y i) := by
  let A := (Xᴴ * Y).toEuclideanLin
  let T := (colSpace Y)ᗮ.starProjection.toLinearMap ∘ₗ X.toEuclideanLin
  have hP : (colSpace X).principalSines (colSpace Y) = T.singularValues := by
    have h := (colSpace Y).principalSines_range_eq_singularValues
      (X := X.toEuclideanLin.toContinuousLinearMap) (isometry_toEuclideanLin_of_isUnitaryCols hX)
    simpa [T, colSpace_def] using h
  have hgram : LinearMap.adjoint T ∘ₗ T = LinearMap.id - A ∘ₗ LinearMap.adjoint A := by
    have hproj : (colSpace Y)ᗮ.starProjection.toLinearMap =
        LinearMap.id - (Y * Yᴴ).toEuclideanLin := by
      ext v
      simp [Submodule.starProjection_orthogonal_val, starProjection_colSpace_eq hY]
    have hadjP : LinearMap.adjoint (colSpace Y)ᗮ.starProjection.toLinearMap =
        (colSpace Y)ᗮ.starProjection.toLinearMap :=
      (colSpace Y)ᗮ.starProjection_isSymmetric.adjoint_eq
    have hidemP : (colSpace Y)ᗮ.starProjection.toLinearMap ∘ₗ
        (colSpace Y)ᗮ.starProjection.toLinearMap = (colSpace Y)ᗮ.starProjection.toLinearMap := by
      refine LinearMap.ext fun v ↦ ?_
      rw [LinearMap.comp_apply, ContinuousLinearMap.coe_coe,
        Submodule.starProjection_eq_self_iff.mpr ((colSpace Y)ᗮ.starProjection_apply_mem v)]
    calc LinearMap.adjoint T ∘ₗ T
        = LinearMap.adjoint X.toEuclideanLin ∘ₗ
            ((colSpace Y)ᗮ.starProjection.toLinearMap ∘ₗ
              (colSpace Y)ᗮ.starProjection.toLinearMap) ∘ₗ X.toEuclideanLin := by
          simp only [T, LinearMap.adjoint_comp, hadjP, LinearMap.comp_assoc]
      _ = Xᴴ.toEuclideanLin ∘ₗ (LinearMap.id - (Y * Yᴴ).toEuclideanLin) ∘ₗ X.toEuclideanLin := by
          rw [hidemP, hproj, Matrix.toEuclideanLin_conjTranspose_eq_adjoint]
      _ = LinearMap.id - A ∘ₗ LinearMap.adjoint A := by
          rw [LinearMap.sub_comp, LinearMap.comp_sub, LinearMap.id_comp]
          have h1 : Xᴴ.toEuclideanLin ∘ₗ X.toEuclideanLin = LinearMap.id := by
            rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, Matrix.isUnitaryCols_iff.mp hX,
              Matrix.toLpLin_one]
          have h2 : Xᴴ.toEuclideanLin ∘ₗ (Y * Yᴴ).toEuclideanLin ∘ₗ X.toEuclideanLin =
              A ∘ₗ LinearMap.adjoint A := by
            simp only [A, ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
              Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.toEuclideanLin,
              ← Matrix.toLpLin_mul_same, Matrix.mul_assoc]
          rw [h1, h2]
  let e : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)) :=
    (LinearMap.adjoint A).rightSingularBasis.reindex
      ((finCongr finrank_euclideanSpace_fin).trans Fin.revPerm)
  let μ : Fin k → ℝ := fun j ↦ 1 - A.singularValues (k - 1 - j.val) ^ 2
  have hμ_anti : Antitone μ := fun a b hab ↦
    sub_le_sub_left (pow_le_pow_left₀ (LinearMap.singularValues_nonneg _ _)
      (LinearMap.singularValues_antitone _
        (Nat.sub_le_sub_left (Fin.val_le_of_le hab) (k - 1))) 2) 1
  have he : ∀ j : Fin k, (LinearMap.adjoint T ∘ₗ T) (e j) = (μ j : ℂ) • e j := by
    intro j
    let idx : Fin (finrank ℂ (EuclideanSpace ℂ (Fin k))) :=
      ⟨k - 1 - j.val, by rw [finrank_euclideanSpace_fin]; omega⟩
    have heig := (LinearMap.adjoint A).adjoint_comp_self_rightSingularBasis idx
    rw [LinearMap.adjoint_adjoint, LinearMap.singularValues_adjoint] at heig
    have hej : e j = (LinearMap.adjoint A).rightSingularBasis idx := by
      simp only [e, OrthonormalBasis.reindex_apply, Equiv.symm_trans_apply,
        Fin.revPerm_symm, Fin.revPerm_apply]
      congr 1; ext
      simp only [idx, finCongr, Equiv.coe_fn_symm_mk, Fin.val_cast, Fin.val_rev]
      omega
    have hidx : (idx : ℕ) = k - 1 - j.val := rfl
    rw [hej, hgram, LinearMap.sub_apply, LinearMap.id_apply, heig, hidx]
    conv_lhs => arg 1; rw [← one_smul ℂ ((LinearMap.adjoint A).rightSingularBasis idx)]
    rw [← sub_smul]
    dsimp [μ]
    ext m
    simp [Complex.real_smul]
  have hsq : T.singularValues i ^ 2 = μ i :=
    T.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e hμ_anti he i
  have hsin : Real.sin (canonicalAngle X Y i) = √(μ i) := by
    rw [canonicalAngle_def, Real.sin_arccos]
  rw [hP, hsin, ← Real.sqrt_sq (LinearMap.singularValues_nonneg T i), hsq]

/-- The Frobenius `sin Θ` distance equals `√(∑ i, sin^2 θ_i)`. -/
theorem sinThetaFrob_eq_sqrt_sum_sq_sin {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    sinThetaFrob X Y = √(∑ i : Fin k, Real.sin (canonicalAngle X Y i) ^ 2) := by
  rw [sinThetaFrob_def, Submodule.sinThetaFrobenius_eq_sqrt_sum_sq_principalSines]
  congr 1
  rw [Finsupp.sum_of_support_subset _ (s := Finset.range k) _ _ fun _ _ ↦ by simp]
  · rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [principalSines_colSpace_eq_sin_canonicalAngle hX hY i]
  · intro m hm
    rw [Finset.mem_range]
    by_contra hle
    exact Finsupp.mem_support_iff.mp hm <| Submodule.principalSines_of_finrank_le _ _
      ((finrank_colSpace_of_isUnitaryCols hX).trans_le (not_lt.mp hle))

/-- Squared Frobenius `sin Θ` formula `sinThetaFrob X Y ^ 2 = k - ‖Xᴴ * Y‖_F ^ 2`. -/
theorem sinThetaFrob_sq_eq {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    sinThetaFrob X Y ^ 2 = (k : ℝ) - ‖Xᴴ * Y‖ ^ 2 := by
  rw [sinThetaFrob_eq_sqrt_sum_sq_sin hX hY,
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)]
  have hcos (i : Fin k) : Real.sin (canonicalAngle X Y i) ^ 2 =
      1 - ((Xᴴ * Y).toEuclideanLin.singularValues (k - 1 - i.val)) ^ 2 := by
    rw [← cos_canonicalAngle hX hY i, Real.sin_sq]
  simp_rw [hcos, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
    mul_one]
  congr 1
  rw [frobenius_norm_eq_uiFrobenius, LinearMap.sq_frobenius_apply_eq_sum_sq_singularValues,
    finrank_euclideanSpace_fin]
  symm
  refine Fintype.sum_equiv Fin.revPerm _ _ fun i ↦ ?_
  have hi := i.isLt
  have hval : (Fin.revPerm i).val = k - 1 - i.val := by simp [Fin.val_rev]; omega
  rw [hval, show k - 1 - (k - 1 - i.val) = i.val from by omega]

/-- Identity `sinThetaFrob X Y = (1 / √2) * ‖X * Xᴴ - Y * Yᴴ‖_F`. -/
theorem sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    sinThetaFrob X Y = (1 / √2) * ‖X * Xᴴ - Y * Yᴴ‖ := by
  have hsq : ‖X * Xᴴ - Y * Yᴴ‖ ^ 2 = 2 * ((k : ℝ) - ‖Xᴴ * Y‖ ^ 2) := by
    have hc : ((‖X * Xᴴ - Y * Yᴴ‖ ^ 2 : ℝ) : ℂ) =
        ((2 * ((k : ℝ) - ‖Xᴴ * Y‖ ^ 2) : ℝ) : ℂ) := by
      have hHerm : (X * Xᴴ - Y * Yᴴ)ᴴ = X * Xᴴ - Y * Yᴴ := by
        simp [conjTranspose_sub, conjTranspose_mul]
      rw [frobenius_norm_sq_eq_trace, hHerm, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
        trace_sub, trace_sub, trace_sub]
      have hXX : (X * Xᴴ * (X * Xᴴ)).trace = k := by
        rw [Matrix.mul_assoc X Xᴴ, ← Matrix.mul_assoc Xᴴ X, Matrix.isUnitaryCols_iff.mp hX,
          Matrix.one_mul, Matrix.trace_mul_comm, Matrix.isUnitaryCols_iff.mp hX, Matrix.trace_one,
          Fintype.card_fin]
      have hYY : (Y * Yᴴ * (Y * Yᴴ)).trace = k := by
        rw [Matrix.mul_assoc Y Yᴴ, ← Matrix.mul_assoc Yᴴ Y, Matrix.isUnitaryCols_iff.mp hY,
          Matrix.one_mul, Matrix.trace_mul_comm, Matrix.isUnitaryCols_iff.mp hY, Matrix.trace_one,
          Fintype.card_fin]
      have hXY : (X * Xᴴ * (Y * Yᴴ)).trace = ((‖Xᴴ * Y‖ ^ 2 : ℝ) : ℂ) := by
        rw [frobenius_norm_sq_eq_trace (Xᴴ * Y), conjTranspose_mul, conjTranspose_conjTranspose]
        calc (X * Xᴴ * (Y * Yᴴ)).trace = (Yᴴ * (X * Xᴴ * Y)).trace := by
              rw [← Matrix.mul_assoc (X * Xᴴ) Y Yᴴ, Matrix.trace_mul_comm]
          _ = (Yᴴ * X * (Xᴴ * Y)).trace := by simp only [Matrix.mul_assoc]
      have hYX : (Y * Yᴴ * (X * Xᴴ)).trace = ((‖Xᴴ * Y‖ ^ 2 : ℝ) : ℂ) := by
        rw [Matrix.trace_mul_comm, hXY]
      rw [hXX, hYY, hXY, hYX]
      push_cast; ring
    exact_mod_cast hc
  have hrhs : ((1 / √2) * ‖X * Xᴴ - Y * Yᴴ‖) ^ 2 = sinThetaFrob X Y ^ 2 := by
    rw [mul_pow, div_pow, one_pow, Real.sq_sqrt zero_le_two, hsq, sinThetaFrob_sq_eq hX hY]
    ring
  exact (sq_eq_sq₀ (sinThetaFrob_nonneg X Y) (by positivity)).mp hrhs.symm

/-- Triangle inequality for `sinThetaFrob` on matrices with unitary columns. -/
theorem sinThetaFrob_triangle {n k : ℕ} {X Y Z : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (hZ : Z.IsUnitaryCols) :
    sinThetaFrob X Z ≤ sinThetaFrob X Y + sinThetaFrob Y Z := by
  rw [sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub hX hZ,
    sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub hX hY,
    sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub hY hZ, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  have hadd : X * Xᴴ - Z * Zᴴ = (X * Xᴴ - Y * Yᴴ) + (Y * Yᴴ - Z * Zᴴ) := by simp
  rw [hadd]
  exact norm_add_le _ _

/-- Spectral Grassmannian distance `projectionGap (colSpace X) (colSpace Y)` equals
`‖Matrix.toEuclideanCLM (X * Xᴴ - Y * Yᴴ)‖`. -/
theorem dist2_eq_opNorm_proj_sub {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    (colSpace X).projectionGap (colSpace Y) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X * Xᴴ - Y * Yᴴ)‖ := by
  rw [Submodule.projectionGap_def, starProjection_colSpace_eq hX, starProjection_colSpace_eq hY,
    ← map_sub]

/-- When `0 < k`, `sin (canonicalAngle X Y 0) = ‖Matrix.toEuclideanCLM (X * Xᴴ - Y * Yᴴ)‖`. -/
theorem sin_canonicalAngle_zero_eq_opNorm_proj_sub {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) (hk : 0 < k) :
    Real.sin (canonicalAngle X Y ⟨0, hk⟩) =
      ‖Matrix.toEuclideanCLM (𝕜 := ℂ) (X * Xᴴ - Y * Yᴴ)‖ := by
  rw [← dist2_eq_opNorm_proj_sub hX hY,
    Submodule.projectionGap_eq_directedProjectionGap_of_finrank_eq _ _
      ((finrank_colSpace_of_isUnitaryCols hX).trans (finrank_colSpace_of_isUnitaryCols hY).symm),
    ← Submodule.principalSines_zero, ← principalSines_colSpace_eq_sin_canonicalAngle hX hY ⟨0, hk⟩]

/-- Right unitary multiplication invariance of `sinThetaFrob` on the left argument. -/
theorem sinThetaFrob_mul_unitary_left {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ)
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.IsUnitaryCols) :
    sinThetaFrob (X * Q) Y = sinThetaFrob X Y := by
  rw [sinThetaFrob_def, colSpace_mul_unitary X hQ, ← sinThetaFrob_def]

/-- Right unitary multiplication invariance of `sinThetaFrob` on the right argument. -/
theorem sinThetaFrob_mul_unitary_right {n k : ℕ} (X Y : Matrix (Fin n) (Fin k) ℂ)
    {Q : Matrix (Fin k) (Fin k) ℂ} (hQ : Q.IsUnitaryCols) :
    sinThetaFrob X (Y * Q) = sinThetaFrob X Y := by
  rw [sinThetaFrob_def, colSpace_mul_unitary Y hQ, ← sinThetaFrob_def]

/-- Symmetry of `sinThetaFrob` on matrices with unitary columns. -/
theorem sinThetaFrob_comm {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    sinThetaFrob X Y = sinThetaFrob Y X :=
  Submodule.sinThetaFrobenius_comm _ _
    ((finrank_colSpace_of_isUnitaryCols hX).trans (finrank_colSpace_of_isUnitaryCols hY).symm)

/-- Self-distance `sinThetaFrob X X = 0`. -/
@[simp]
theorem sinThetaFrob_self {n k : ℕ} (X : Matrix (Fin n) (Fin k) ℂ) :
    sinThetaFrob X X = 0 :=
  Submodule.sinThetaFrobenius_self _

/-- `sinThetaFrob X Y = 0` holds if and only if `colSpace X = colSpace Y`. -/
theorem sinThetaFrob_eq_zero_iff {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) :
    sinThetaFrob X Y = 0 ↔ colSpace X = colSpace Y := by
  rw [sinThetaFrob_def, Submodule.sinThetaFrobenius_eq_zero_iff]
  exact ⟨fun h ↦ Submodule.eq_of_le_of_finrank_eq h
    ((finrank_colSpace_of_isUnitaryCols hX).trans (finrank_colSpace_of_isUnitaryCols hY).symm),
    le_of_eq⟩

/-- Continuity of `sinThetaFrob` on pairs of matrices with unitary columns. -/
theorem continuous_sinThetaFrob (k n : ℕ) :
    Continuous (fun p : {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} ×
        {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} ↦
      sinThetaFrob (p.1 : Matrix (Fin n) (Fin k) ℂ) (p.2 : Matrix (Fin n) (Fin k) ℂ)) := by
  have heq : (fun p : {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} ×
        {P : Matrix (Fin n) (Fin k) ℂ | P.IsUnitaryCols} ↦
      sinThetaFrob (p.1 : Matrix (Fin n) (Fin k) ℂ) (p.2 : Matrix (Fin n) (Fin k) ℂ)) =
      fun p ↦ (1 / √2) * √(∑ i : Fin n, ∑ j : Fin n,
        ‖((p.1 : Matrix (Fin n) (Fin k) ℂ) * (p.1 : Matrix (Fin n) (Fin k) ℂ)ᴴ -
          (p.2 : Matrix (Fin n) (Fin k) ℂ) * (p.2 : Matrix (Fin n) (Fin k) ℂ)ᴴ) i j‖ ^ 2) := by
    ext ⟨X, Y⟩
    rw [sinThetaFrob_eq_inv_sqrt_two_mul_proj_sub X.2 Y.2, Matrix.frobenius_norm_def,
      ← Real.sqrt_eq_rpow]
    simp
  rw [heq]
  fun_prop

/-! ### 3. Orthonormal polar factors of rectangular matrices -/

/-- `IsPolarFactor B P` says `P` has unitary columns (`P.IsUnitaryCols`) and `B = P * Λ` for
some positive semidefinite matrix `Λ`. -/
def IsPolarFactor {n k : ℕ} (B P : Matrix (Fin n) (Fin k) ℂ) : Prop :=
  P.IsUnitaryCols ∧ ∃ Λ : Matrix (Fin k) (Fin k) ℂ, Λ.PosSemidef ∧ B = P * Λ

/-- Characterization of `IsPolarFactor`. -/
@[simp, grind =]
theorem isPolarFactor_iff {n k : ℕ} (B P : Matrix (Fin n) (Fin k) ℂ) :
    IsPolarFactor B P ↔
      P.IsUnitaryCols ∧ ∃ Λ : Matrix (Fin k) (Fin k) ℂ, Λ.PosSemidef ∧ B = P * Λ := by rfl

/-- Any orthonormal polar factor has unitary columns. -/
theorem IsPolarFactor.isUnitaryCols {n k : ℕ} {B P : Matrix (Fin n) (Fin k) ℂ}
    (hP : IsPolarFactor B P) : P.IsUnitaryCols :=
  hP.1

/-- If `P` is a polar factor of `B`, then `Pᴴ * B` is positive semidefinite and
`B = P * (Pᴴ * B)`. -/
theorem IsPolarFactor.posSemidef_conjTranspose_mul {n k : ℕ} {B P : Matrix (Fin n) (Fin k) ℂ}
    (hP : IsPolarFactor B P) : (Pᴴ * B).PosSemidef ∧ B = P * (Pᴴ * B) := by
  obtain ⟨hPst, Λ, hΛ, rfl⟩ := isPolarFactor_iff B P |>.mp hP
  have hmul : Pᴴ * (P * Λ) = Λ := by
    rw [← Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hPst, Matrix.one_mul]
  rw [hmul]
  exact ⟨hΛ, rfl⟩

/-- Every `n × k` matrix with `k ≤ n` admits an orthonormal polar factor with unitary columns. -/
theorem exists_isPolarFactor {n k : ℕ} (hk : k ≤ n) (B : Matrix (Fin n) (Fin k) ℂ) :
    ∃ P : Matrix (Fin n) (Fin k) ℂ, IsPolarFactor B P := by
  let eK := EuclideanSpace.basisFun (Fin k) ℂ
  let eN := EuclideanSpace.basisFun (Fin n) ℂ
  obtain ⟨U, V, hSVD⟩ := B.toEuclideanLin.exists_linearIsometryEquiv_eq_comp_toLin_comp eK eN
  let U_mat : Matrix (Fin n) (Fin n) ℂ :=
    LinearMap.toMatrix eN.toBasis eN.toBasis (U : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _)
  let V_mat : Matrix (Fin k) (Fin k) ℂ :=
    LinearMap.toMatrix eK.toBasis eK.toBasis (V : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] _)
  have hU_mem : U_mat.IsUnitaryCols :=
    isUnitaryCols_iff_mem_unitaryGroup.mpr (U.toMatrix_mem_unitaryGroup eN eN)
  have hV_mem : V_mat.IsUnitaryCols :=
    isUnitaryCols_iff_mem_unitaryGroup.mpr (V.toMatrix_mem_unitaryGroup eK eK)
  let J : Matrix (Fin n) (Fin k) ℂ :=
    Matrix.of fun i j ↦ if i.val = j.val then 1 else 0
  have hJ : J.IsUnitaryCols := stdEmbed_isUnitaryCols hk
  let S : Matrix (Fin k) (Fin k) ℂ :=
    Matrix.diagonal fun i ↦ (B.toEuclideanLin.singularValues i : ℂ)
  have hS : S.PosSemidef :=
    Matrix.PosSemidef.diagonal (Pi.le_def.mpr fun i ↦ by
      change (0 : ℂ) ≤ _
      exact_mod_cast LinearMap.singularValues_nonneg B.toEuclideanLin i)
  let D : Matrix (Fin n) (Fin k) ℂ :=
    Matrix.of fun i j ↦ if i.val = j.val then (B.toEuclideanLin.singularValues j : ℂ) else 0
  have hD : D = J * S := by
    ext i j
    simp [D, J, S, Matrix.mul_diagonal]
  have hB : B = U_mat * D * V_mat := by
    apply Matrix.toEuclideanLin.injective
    rw [hSVD]
    have hUlin : U_mat.toEuclideanLin = (U : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] _) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix eN.toBasis eN.toBasis _
    have hVlin : V_mat.toEuclideanLin = (V : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] _) := by
      rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
      exact Matrix.toLin_toMatrix eK.toBasis eK.toBasis _
    rw [Matrix.toEuclideanLin, Matrix.toLpLin_mul_same, Matrix.toLpLin_mul_same,
      ← Matrix.toEuclideanLin, hUlin, hVlin, LinearMap.comp_assoc]
    refine congrArg (fun M : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin n) ↦
      (U : EuclideanSpace ℂ (Fin n) →ₗ[ℂ] EuclideanSpace ℂ (Fin n)) ∘ₗ M ∘ₗ
        (V : EuclideanSpace ℂ (Fin k) →ₗ[ℂ] EuclideanSpace ℂ (Fin k))) ?_
    rw [← Matrix.toEuclideanLin_eq_toLin_orthonormal (𝕜 := ℂ)]
    rfl
  refine ⟨U_mat * J * V_mat, (isPolarFactor_iff B (U_mat * J * V_mat)).mpr ?_⟩
  refine ⟨(hU_mem.mul hJ).mul hV_mem, V_matᴴ * S * V_mat,
    hS.conjTranspose_mul_mul_same V_mat, ?_⟩
  calc B = U_mat * (J * S) * V_mat := by rw [hB, hD]
    _ = (U_mat * J * V_mat) * (V_matᴴ * S * V_mat) := by
        simp only [Matrix.mul_assoc]
        rw [← Matrix.mul_assoc V_mat V_matᴴ,
          mul_conjTranspose_eq_one_of_isUnitaryCols hV_mem, Matrix.one_mul]

/-- If `B.rank = k` and `IsPolarFactor B P`, then `Pᴴ * B` is positive definite. -/
theorem IsPolarFactor.posDef_conjTranspose_mul_of_rank_eq {n k : ℕ}
    {B P : Matrix (Fin n) (Fin k) ℂ} (hrank : B.rank = k) (hP : IsPolarFactor B P) :
    (Pᴴ * B).PosDef := by
  obtain ⟨hpsd, hB⟩ := hP.posSemidef_conjTranspose_mul
  rw [hpsd.posDef_iff_mulVec_injective]
  have hBinj : Function.Injective B.mulVec :=
    B.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrank)
  intro x y hxy
  apply hBinj
  calc B *ᵥ x = (P * (Pᴴ * B)) *ᵥ x := by rw [← hB]
    _ = P *ᵥ ((Pᴴ * B) *ᵥ x) := (Matrix.mulVec_mulVec _ _ _).symm
    _ = P *ᵥ ((Pᴴ * B) *ᵥ y) := by rw [hxy]
    _ = B *ᵥ y := by rw [Matrix.mulVec_mulVec, ← hB]

/-- If `B` has full column rank `k`, its orthonormal polar factor is unique. -/
theorem isPolarFactor_unique_of_rank_eq {n k : ℕ} {B P₁ P₂ : Matrix (Fin n) (Fin k) ℂ}
    (hrank : B.rank = k) (hP₁ : IsPolarFactor B P₁) (hP₂ : IsPolarFactor B P₂) :
    P₁ = P₂ := by
  have hBinj : Function.Injective B.toEuclideanLin := by
    have hmul : Function.Injective B.mulVec :=
      B.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrank)
    intro x y hxy
    apply WithLp.ofLp_injective 2
    exact hmul (congrArg WithLp.ofLp hxy)
  have h1 : unitaryColsLinearIsometry hP₁.1 = B.toEuclideanLin.polarIsometry hBinj := by
    obtain ⟨hpsd, hB⟩ := hP₁.posSemidef_conjTranspose_mul
    refine LinearMap.eq_polarIsometry_of_comp_eq hBinj
      (Matrix.isPositive_toEuclideanLin_iff.mpr hpsd) (unitaryColsLinearIsometry hP₁.1) ?_
    change P₁.toEuclideanLin ∘ₗ (P₁ᴴ * B).toEuclideanLin = B.toEuclideanLin
    rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, ← hB]
  have h2 : unitaryColsLinearIsometry hP₂.1 = B.toEuclideanLin.polarIsometry hBinj := by
    obtain ⟨hpsd, hB⟩ := hP₂.posSemidef_conjTranspose_mul
    refine LinearMap.eq_polarIsometry_of_comp_eq hBinj
      (Matrix.isPositive_toEuclideanLin_iff.mpr hpsd) (unitaryColsLinearIsometry hP₂.1) ?_
    change P₂.toEuclideanLin ∘ₗ (P₂ᴴ * B).toEuclideanLin = B.toEuclideanLin
    rw [Matrix.toEuclideanLin, ← Matrix.toLpLin_mul_same, ← hB]
  apply Matrix.toEuclideanLin.injective
  exact congrArg LinearIsometry.toLinearMap (h1.trans h2.symm)

/-- When `B.rank = k`, `B * (CFC.sqrt (Bᴴ * B))⁻¹` is an orthonormal polar factor of `B`. -/
theorem isPolarFactor_of_fullRank_formula {n k : ℕ} {B : Matrix (Fin n) (Fin k) ℂ}
    (hrank : B.rank = k) :
    IsPolarFactor B (B * (CFC.sqrt (Bᴴ * B))⁻¹) := by
  have hBinj : Function.Injective B.mulVec :=
    B.rank_eq_card_iff_mulVec_injective.mp (by simpa using hrank)
  have hBB : (Bᴴ * B).PosDef := Matrix.PosDef.conjTranspose_mul_self B hBinj
  let Λ := CFC.sqrt (Bᴴ * B)
  have hΛpsd : Λ.PosSemidef := Matrix.LE.le.posSemidef (CFC.sqrt_nonneg _)
  have hΛsq : Λ * Λ = Bᴴ * B := CFC.sqrt_mul_sqrt_self _ hBB.posSemidef.nonneg
  have hΛunit : IsUnit Λ := by
    rw [← hΛpsd.posDef_iff_isUnit, hΛpsd.posDef_iff_det_ne_zero]
    intro h0
    have hmul : Λ.det * Λ.det = (Bᴴ * B).det := by rw [← Matrix.det_mul, hΛsq]
    rw [h0, mul_zero] at hmul
    exact hBB.det_pos.ne' hmul.symm
  have hΛinvH : Λ⁻¹ᴴ = Λ⁻¹ := hΛpsd.isHermitian.inv.eq
  have hΛdet : IsUnit Λ.det := (Matrix.isUnit_iff_isUnit_det _).mp hΛunit
  refine (isPolarFactor_iff B (B * Λ⁻¹)).mpr ⟨?_, Λ, hΛpsd, ?_⟩
  · rw [Matrix.isUnitaryCols_iff, conjTranspose_mul, hΛinvH, Matrix.mul_assoc,
      ← Matrix.mul_assoc Bᴴ B, ← hΛsq, Matrix.mul_assoc Λ Λ Λ⁻¹,
      Matrix.mul_nonsing_inv Λ hΛdet, Matrix.mul_one, Matrix.nonsing_inv_mul Λ hΛdet]
  · rw [Matrix.mul_assoc, Matrix.nonsing_inv_mul Λ hΛdet, Matrix.mul_one]

/-! ### 4. Basis alignment via polar factors -/

/-- Pad a `k × k` matrix with `n - k` zero rows to obtain an `n × k` matrix. -/
def padRows {k n : ℕ} (_hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ) : Matrix (Fin n) (Fin k) ℂ :=
  Matrix.of fun i j ↦ if h : i.val < k then D ⟨i.val, h⟩ j else 0

/-- Definitional expansion of `padRows`. -/
theorem padRows_def {k n : ℕ} (hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ) :
    padRows hk D = Matrix.of fun i j ↦ if h : i.val < k then D ⟨i.val, h⟩ j else 0 := by rfl

/-- Entrywise evaluation of `padRows`. -/
@[simp, grind =]
theorem padRows_apply {k n : ℕ} (hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ)
    (i : Fin n) (j : Fin k) :
    padRows hk D i j = if h : i.val < k then D ⟨i.val, h⟩ j else 0 := by rfl

private lemma toEuclideanLin_padRows {k n : ℕ} (hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ) :
    (padRows hk D).toEuclideanLin =
      (LinearIsometry.piLpExtendByZero 2 ℂ ℂ (Fin.castLEEmb hk)).toLinearMap ∘ₗ
        D.toEuclideanLin := by
  ext x i
  simp only [Matrix.toEuclideanLin, Matrix.toLpLin_apply, LinearMap.coe_comp,
    Function.comp_apply, LinearIsometry.coe_toLinearMap,
    LinearIsometry.piLpExtendByZero_castLEEmb_apply, padRows_apply, Matrix.mulVec, dotProduct]
  split_ifs with hi
  · rfl
  · simp

private lemma singularValues_padRows {k n : ℕ} (hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ) :
    (padRows hk D).toEuclideanLin.singularValues = D.toEuclideanLin.singularValues := by
  rw [toEuclideanLin_padRows hk D, LinearMap.singularValues_linearIsometry_comp]

private lemma frobenius_norm_padRows {k n : ℕ} (hk : k ≤ n) (D : Matrix (Fin k) (Fin k) ℂ) :
    ‖padRows hk D‖ = ‖D‖ := by
  rw [frobenius_norm_eq_uiFrobenius, frobenius_norm_eq_uiFrobenius]
  simp only [TauCeti.UnitarilyInvariantSeminorm.frobenius_apply_eq_sqrt_sum_sq_singularValues,
    singularValues_padRows hk D]

/-- Singular values of `X * Q - Y` match `2 * sin(θ_i / 2)` for a polar factor `Q` of
`Xᴴ * Y`. -/
private lemma singularValues_align_eq {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : IsPolarFactor (Xᴴ * Y) Q) :
    (X * Q - Y).toEuclideanLin.singularValues =
      ((2 : ℂ) • padRows (le_dim_of_isUnitaryCols hX)
        (sinHalfThetaDiag X Y)).toEuclideanLin.singularValues := by
  obtain ⟨hΓpsd, hXY⟩ := hQ.posSemidef_conjTranspose_mul
  let Γ := Qᴴ * (Xᴴ * Y)
  have hgram : (X * Q - Y).toEuclideanLin.adjoint ∘ₗ (X * Q - Y).toEuclideanLin =
      ((2 : ℂ) • (1 - Γ)).toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, Matrix.toEuclideanLin,
      ← Matrix.toLpLin_mul_same]
    congr 1
    rw [conjTranspose_sub, conjTranspose_mul, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub]
    have h1 : Qᴴ * Xᴴ * (X * Q) = 1 := by
      rw [Matrix.mul_assoc Qᴴ Xᴴ, ← Matrix.mul_assoc Xᴴ X, Matrix.isUnitaryCols_iff.mp hX,
        Matrix.one_mul, Matrix.isUnitaryCols_iff.mp hQ.1]
    have h2 : Qᴴ * Xᴴ * Y = Γ := by simp [Γ, Matrix.mul_assoc]
    have h3 : Yᴴ * (X * Q) = Γ := by
      have hYHQ : Yᴴ * X * Q = (Xᴴ * Y)ᴴ * Q := by simp [conjTranspose_mul]
      rw [← Matrix.mul_assoc, hYHQ, hXY, conjTranspose_mul, hΓpsd.isHermitian.eq,
        Matrix.mul_assoc, Matrix.isUnitaryCols_iff.mp hQ.1, Matrix.mul_one]
    have h4 : Yᴴ * Y = 1 := Matrix.isUnitaryCols_iff.mp hY
    rw [h1, h2, h3, h4]
    ext i j
    simp [two_mul]
    ring
  have hQunit : Q ∈ Matrix.unitaryGroup (Fin k) ℂ := isUnitaryCols_iff_mem_unitaryGroup.mp hQ.1
  have hΓsv : ∀ j : Fin k, hΓpsd.isHermitian.eigenvalues₀
      (Fin.cast (Fintype.card_fin k).symm j) = (Xᴴ * Y).toEuclideanLin.singularValues j := by
    intro j
    have heig : Γ.toEuclideanLin.singularValues j =
        hΓpsd.isHermitian.eigenvalues₀ (Fin.cast (Fintype.card_fin k).symm j) :=
      posSemidef_singularValues_eq_eigenvalues₀ hΓpsd j
    rw [← heig, hXY, Matrix.singularValues_toEuclideanLin_unitary_mul Γ ⟨Q, hQunit⟩]
  have hΓsymm := Matrix.isSymmetric_toEuclideanLin_iff.mpr hΓpsd.isHermitian
  let e : OrthonormalBasis (Fin k) ℂ (EuclideanSpace ℂ (Fin k)) :=
    (hΓsymm.eigenvectorBasis finrank_euclideanSpace).reindex
      ((finCongr (Fintype.card_fin k)).trans Fin.revPerm)
  let μ : Fin k → ℝ := fun i ↦ 2 * Real.sin (canonicalAngle X Y i / 2)
  have hμ_nonneg : ∀ i, 0 ≤ μ i := fun i ↦ mul_nonneg zero_le_two <|
    Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [canonicalAngle_nonneg X Y i])
      (by linarith [canonicalAngle_le_pi_div_two X Y i, Real.pi_pos])
  have hμ_anti : Antitone μ := fun a b hab ↦ mul_le_mul_of_nonneg_left
    (Real.sin_le_sin_of_le_of_le_pi_div_two
      (by linarith [canonicalAngle_nonneg X Y b, Real.pi_pos])
      (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos])
      (div_le_div_of_nonneg_right (canonicalAngle_antitone X Y hab) zero_le_two)) zero_le_two
  have halign_sv (i : Fin k) : (X * Q - Y).toEuclideanLin.singularValues i = μ i := by
    have hsq : (X * Q - Y).toEuclideanLin.singularValues i ^ 2 = μ i ^ 2 := by
      refine (X * Q - Y).toEuclideanLin.sq_singularValues_eq_of_adjoint_comp_self_eigenbasis e
        (fun a b hab ↦ pow_le_pow_left₀ (hμ_nonneg _) (hμ_anti hab) 2) (fun j ↦ ?_) i
      have hej : e j = hΓsymm.eigenvectorBasis finrank_euclideanSpace
          (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)) := by
        simp [e, OrthonormalBasis.reindex_apply, finCongr]
      have hj := hΓsymm.apply_eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin k).symm (Fin.rev j))
      have hval : (Fin.rev j).val = k - 1 - j.val := by simp [Fin.val_rev]; omega
      have hcos : hΓpsd.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)) =
          Real.cos (canonicalAngle X Y j) := by
        have := hΓsv (Fin.rev j)
        rwa [hval, ← cos_canonicalAngle hX hY j] at this
      have htrig : 2 * (1 - Real.cos (canonicalAngle X Y j)) = μ j ^ 2 := by
        have hc := Real.cos_two_mul (canonicalAngle X Y j / 2)
        have h2 : 2 * (canonicalAngle X Y j / 2) = canonicalAngle X Y j := by ring
        rw [h2] at hc
        have hsqtrig : Real.sin (canonicalAngle X Y j / 2) ^ 2 +
            Real.cos (canonicalAngle X Y j / 2) ^ 2 = 1 :=
          Real.sin_sq_add_cos_sq _
        dsimp [μ]
        linarith [hc, hsqtrig]
      rw [hgram, hej]
      change ((2 : ℂ) • (1 - Γ)).toEuclideanLin _ = _
      rw [map_smul, LinearMap.smul_apply, map_sub, LinearMap.sub_apply]
      have hΓej : Γ.toEuclideanLin (hΓsymm.eigenvectorBasis finrank_euclideanSpace
          (Fin.cast (Fintype.card_fin k).symm (Fin.rev j))) =
          (Real.cos (canonicalAngle X Y j) : ℂ) •
            hΓsymm.eigenvectorBasis finrank_euclideanSpace
              (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)) := by
        change Γ.toEuclideanLin _ = (hΓpsd.isHermitian.eigenvalues₀
          (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)) : ℂ) • _ at hj
        rwa [hcos] at hj
      have h1_id : (1 : Matrix (Fin k) (Fin k) ℂ).toEuclideanLin = LinearMap.id := by
        ext x l; simp [Matrix.toEuclideanLin]
      have h1ej : (1 : Matrix (Fin k) (Fin k) ℂ).toEuclideanLin
          (hΓsymm.eigenvectorBasis finrank_euclideanSpace
            (Fin.cast (Fintype.card_fin k).symm (Fin.rev j))) =
          hΓsymm.eigenvectorBasis finrank_euclideanSpace
            (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)) := by
        rw [h1_id, LinearMap.id_apply]
      rw [h1ej, hΓej]
      conv_lhs => arg 2; arg 1; rw [← one_smul ℂ (hΓsymm.eigenvectorBasis finrank_euclideanSpace
        (Fin.cast (Fintype.card_fin k).symm (Fin.rev j)))]
      rw [← sub_smul, smul_smul, ← Complex.ofReal_one, ← Complex.ofReal_sub,
        ← Complex.ofReal_ofNat, ← Complex.ofReal_mul, htrig]
      simp
    exact (sq_eq_sq₀ (LinearMap.singularValues_nonneg _ _) (hμ_nonneg _)).mp hsq
  have hdiag_sv (i : Fin k) :
      ((2 : ℂ) • padRows (le_dim_of_isUnitaryCols hX)
        (sinHalfThetaDiag X Y)).toEuclideanLin.singularValues i = μ i := by
    rw [Matrix.toEuclideanLin.map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
      smul_eq_mul, Complex.norm_ofNat, singularValues_padRows, sinHalfThetaDiag_def,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℂ) _ (Equiv.refl _)]
    · simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs, μ]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [canonicalAngle_nonneg X Y i])
        (by linarith [canonicalAngle_le_pi_div_two X Y i, Real.pi_pos]))]
    · intro a b hab
      simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [canonicalAngle_nonneg X Y b])
          (by linarith [canonicalAngle_le_pi_div_two X Y b, Real.pi_pos])),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [canonicalAngle_nonneg X Y a])
          (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [canonicalAngle_nonneg X Y b, Real.pi_pos])
        (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos])
        (div_le_div_of_nonneg_right (canonicalAngle_antitone X Y hab) zero_le_two)
  ext m
  by_cases hm : m < k
  · exact (halign_sv ⟨m, hm⟩).trans (hdiag_sv ⟨m, hm⟩).symm
  · have hge : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) ≤ m := by
      simpa [finrank_euclideanSpace_fin] using not_lt.mp hm
    rw [LinearMap.singularValues_of_finrank_le _ hge,
      LinearMap.singularValues_of_finrank_le _ hge]

/-- Unitarily invariant basis alignment identity: for `X, Y` with unitary columns and an
orthonormal polar factor `Q` of `Xᴴ * Y`,
`N (X * Q - Y) = 2 * N (padRows _ (sinHalfThetaDiag X Y))`. -/
theorem basis_align_eq_ui {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : IsPolarFactor (Xᴴ * Y) Q)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin n))) :
    N (X * Q - Y).toEuclideanLin =
      2 * N (padRows (le_dim_of_isUnitaryCols hX) (sinHalfThetaDiag X Y)).toEuclideanLin := by
  have h := N.map_eq_of_singularValues_eq (singularValues_align_eq hX hY hQ)
  rw [Matrix.toEuclideanLin.map_smul, map_smul_eq_mul, Complex.norm_ofNat] at h
  exact h

/-- Unitarily invariant basis alignment equivalence:
`N (sin Θ) ≤ N (X * Q - Y) ≤ √2 * N (sin Θ)`. -/
theorem basis_align_bounds_ui {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : IsPolarFactor (Xᴴ * Y) Q)
    (N : TauCeti.UnitarilyInvariantSeminorm ℂ (EuclideanSpace ℂ (Fin k))
      (EuclideanSpace ℂ (Fin n))) :
    N (padRows (le_dim_of_isUnitaryCols hX) (sinThetaDiag X Y)).toEuclideanLin ≤
        N (X * Q - Y).toEuclideanLin ∧
      N (X * Q - Y).toEuclideanLin ≤
        √2 * N (padRows (le_dim_of_isUnitaryCols hX) (sinThetaDiag X Y)).toEuclideanLin := by
  let hk := le_dim_of_isUnitaryCols hX
  have hsin_sv (i : Fin k) :
      (padRows hk (sinThetaDiag X Y)).toEuclideanLin.singularValues i =
        Real.sin (canonicalAngle X Y i) := by
    rw [singularValues_padRows, sinThetaDiag_def, Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℂ) _ (Equiv.refl _)]
    · simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg
        (Real.sin_nonneg_of_nonneg_of_le_pi (canonicalAngle_nonneg X Y i)
          (by linarith [canonicalAngle_le_pi_div_two X Y i, Real.pi_pos]))]
    · intro a b hab
      simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (canonicalAngle_nonneg X Y b)
          (by linarith [canonicalAngle_le_pi_div_two X Y b, Real.pi_pos])),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi (canonicalAngle_nonneg X Y a)
          (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [canonicalAngle_nonneg X Y b, Real.pi_pos])
        (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos])
        (canonicalAngle_antitone X Y hab)
  have htwo_sv (i : Fin k) :
      ((2 : ℂ) • padRows hk (sinHalfThetaDiag X Y)).toEuclideanLin.singularValues i =
        2 * Real.sin (canonicalAngle X Y i / 2) := by
    rw [Matrix.toEuclideanLin.map_smul, LinearMap.singularValues_smul, Finsupp.smul_apply,
      smul_eq_mul, Complex.norm_ofNat, singularValues_padRows, sinHalfThetaDiag_def,
      Matrix.toEuclideanLin_eq_toLin_orthonormal,
      Matrix.singularValues_toLin_diagonal (EuclideanSpace.basisFun (Fin k) ℂ) _ (Equiv.refl _)]
    · simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
        (by linarith [canonicalAngle_nonneg X Y i])
        (by linarith [canonicalAngle_le_pi_div_two X Y i, Real.pi_pos]))]
    · intro a b hab
      simp only [Equiv.refl_apply, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [canonicalAngle_nonneg X Y b])
          (by linarith [canonicalAngle_le_pi_div_two X Y b, Real.pi_pos])),
        abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi
          (by linarith [canonicalAngle_nonneg X Y a])
          (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos]))]
      exact Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [canonicalAngle_nonneg X Y b, Real.pi_pos])
        (by linarith [canonicalAngle_le_pi_div_two X Y a, Real.pi_pos])
        (div_le_div_of_nonneg_right (canonicalAngle_antitone X Y hab) zero_le_two)
  have hpt (i : Fin k) : Real.sin (canonicalAngle X Y i) ≤
      2 * Real.sin (canonicalAngle X Y i / 2) ∧
      2 * Real.sin (canonicalAngle X Y i / 2) ≤ √2 * Real.sin (canonicalAngle X Y i) := by
    let θ := canonicalAngle X Y i
    have h0 : 0 ≤ θ := canonicalAngle_nonneg X Y i
    have hpi : θ ≤ Real.pi / 2 := canonicalAngle_le_pi_div_two X Y i
    have hsin2 : 0 ≤ Real.sin (θ / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith)
      (by linarith [Real.pi_pos])
    have hcos_le : Real.cos (θ / 2) ≤ 1 := Real.cos_le_one _
    have hcos_ge : √2 / 2 ≤ Real.cos (θ / 2) := by
      rw [← Real.cos_pi_div_four]
      exact Real.cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [Real.pi_pos])
        (by linarith)
    have hdouble : Real.sin θ = 2 * Real.sin (θ / 2) * Real.cos (θ / 2) := by
      have := Real.sin_two_mul (θ / 2)
      rwa [show 2 * (θ / 2) = θ from by ring] at this
    constructor
    · rw [hdouble]
      exact mul_le_of_le_one_right (by positivity) hcos_le
    · have h1 : √2 * Real.sin (θ / 2) ≤ Real.sin θ := by
        rw [hdouble]
        nlinarith [hcos_ge, hsin2]
      have h2 : √2 * √2 = 2 := Real.mul_self_sqrt zero_le_two
      nlinarith [h1, Real.sqrt_nonneg 2]
  have halign := singularValues_align_eq hX hY hQ
  constructor
  · refine N.map_le_of_kyFanSum_le fun m ↦ ?_
    simp only [LinearMap.kyFanSum_def]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    by_cases hj : j < k
    · rw [halign, hsin_sv ⟨j, hj⟩, htwo_sv ⟨j, hj⟩]
      exact (hpt ⟨j, hj⟩).1
    · have hge : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) ≤ j := by
        simpa [finrank_euclideanSpace_fin] using not_lt.mp hj
      rw [LinearMap.singularValues_of_finrank_le _ hge,
        LinearMap.singularValues_of_finrank_le _ hge]
  · calc N (X * Q - Y).toEuclideanLin
        ≤ N ((√2 : ℂ) • padRows hk (sinThetaDiag X Y)).toEuclideanLin := by
          refine N.map_le_of_kyFanSum_le fun m ↦ ?_
          simp only [LinearMap.kyFanSum_def, Matrix.toEuclideanLin.map_smul,
            LinearMap.singularValues_smul, Finsupp.smul_apply, smul_eq_mul, Complex.norm_real,
            Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg 2)]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          by_cases hj : j < k
          · rw [halign, htwo_sv ⟨j, hj⟩, hsin_sv ⟨j, hj⟩]
            exact (hpt ⟨j, hj⟩).2
          · have hge : Module.finrank ℂ (EuclideanSpace ℂ (Fin k)) ≤ j := by
              simpa [finrank_euclideanSpace_fin] using not_lt.mp hj
            rw [LinearMap.singularValues_of_finrank_le _ hge,
              LinearMap.singularValues_of_finrank_le _ hge, mul_zero]
      _ = √2 * N (padRows hk (sinThetaDiag X Y)).toEuclideanLin := by
          rw [Matrix.toEuclideanLin.map_smul, map_smul_eq_mul, Complex.norm_real, Real.norm_eq_abs,
            abs_of_nonneg (Real.sqrt_nonneg 2)]

/-- Frobenius norm version of basis alignment:
`‖X * Q - Y‖_F = 2 * ‖sinHalfThetaDiag X Y‖_F`. -/
theorem basis_align_frob_eq {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : IsPolarFactor (Xᴴ * Y) Q) :
    ‖X * Q - Y‖ = 2 * ‖sinHalfThetaDiag X Y‖ := by
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
    (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n))
  rw [frobenius_norm_eq_uiFrobenius, basis_align_eq_ui hX hY hQ N,
    ← frobenius_norm_eq_uiFrobenius, frobenius_norm_padRows]

/-- Frobenius norm version of basis alignment bounds:
`sinThetaFrob X Y ≤ ‖X * Q - Y‖_F ≤ √2 * sinThetaFrob X Y`. -/
theorem basis_align_frob_bounds {n k : ℕ} {X Y : Matrix (Fin n) (Fin k) ℂ}
    (hX : X.IsUnitaryCols) (hY : Y.IsUnitaryCols) {Q : Matrix (Fin k) (Fin k) ℂ}
    (hQ : IsPolarFactor (Xᴴ * Y) Q) :
    sinThetaFrob X Y ≤ ‖X * Q - Y‖ ∧ ‖X * Q - Y‖ ≤ √2 * sinThetaFrob X Y := by
  let N := TauCeti.UnitarilyInvariantSeminorm.frobenius ℂ
    (EuclideanSpace ℂ (Fin k)) (EuclideanSpace ℂ (Fin n))
  have hF : N (padRows (le_dim_of_isUnitaryCols hX) (sinThetaDiag X Y)).toEuclideanLin =
      sinThetaFrob X Y := by
    rw [← frobenius_norm_eq_uiFrobenius, frobenius_norm_padRows,
      sinThetaFrob_eq_sqrt_sum_sq_sin hX hY, sinThetaDiag_def, Matrix.frobenius_norm_diagonal,
      PiLp.norm_eq_of_L2]
    simp_rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  have hb := basis_align_bounds_ui hX hY hQ N
  rw [hF, ← frobenius_norm_eq_uiFrobenius] at hb
  exact hb

end Papers.arxiv_2605_17793
