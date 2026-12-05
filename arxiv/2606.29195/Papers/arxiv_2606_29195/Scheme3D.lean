module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zhiqing Pan, Jiwei Jia, Lian Zhang,
   "Second-Order Area/Volume-Preserving PFEMs for Surface Diffusion via Simpson--Boole Geometric
   Identities", arXiv:2606.29195, https://arxiv.org/abs/2606.29195. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2606_29195.Surface3D
public import Papers.arxiv_2606_29195.FiniteDifferenceCoeffs

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Second-Order Volume-Preserving PFEM and Newton Linearization in Three Dimensions

This module formalizes the three-dimensional prediction-correction volume-preserving parametric
finite element method (BGN/VC), its exact discrete enclosed-volume conservation property, and its
Newton-type linearization from Pan, Jia, and Zhang (`arXiv:2606.29195`).

## Main declarations

* `Papers.arxiv_2606_29195.massLumpedNormalPairing3D`,
  `Papers.arxiv_2606_29195.massLumpedScalarNormalPairing3D`,
  `Papers.arxiv_2606_29195.massLumpedNormalPairing3D_const`: mass-lumped discrete pairings with
  piecewise-constant element normals and their reduction to volume-flux pairings on constant test
  fields.
* `Papers.arxiv_2606_29195.IsBgn1Predictor3D`: first-order Barrett–Garcke–Nürnberg (BGN1) full-
  and half-step surface predictors.
* `Papers.arxiv_2606_29195.spNormal3D`, `Papers.arxiv_2606_29195.halfStepVelMinus3D`,
  `Papers.arxiv_2606_29195.halfStepVelPlus3D`, `Papers.arxiv_2606_29195.IsBgnVcStep3D`:
  weighted structure-preserving normals, half-step velocities, and the second-order five-point
  Boole BGN/VC time-stepping scheme.
* `Papers.arxiv_2606_29195.two_step_volume_conservation_3d`,
  `Papers.arxiv_2606_29195.exact_volume_conservation_3d`: exact two-step and all-time discrete
  volume conservation on closed triangulated surfaces.
* `Papers.arxiv_2606_29195.orientedAreaVecDeriv3D`,
  `Papers.arxiv_2606_29195.orientedAreaVec3D_add`,
  `Papers.arxiv_2606_29195.hasDerivAt_orientedAreaVec3D`,
  `Papers.arxiv_2606_29195.residual3D₁`, `Papers.arxiv_2606_29195.residual3D₂`,
  `Papers.arxiv_2606_29195.newtonJacobian3D₁`, `Papers.arxiv_2606_29195.newtonJacobian3D₂`,
  `Papers.arxiv_2606_29195.IsNewtonStep3D`, `Papers.arxiv_2606_29195.residual3D₁_const_two_tau`:
  first variation of the oriented area vector and the 3D Newton-type solver system.
* `Papers.arxiv_2606_29195.residual3D₁_octahedron_zero`,
  `Papers.arxiv_2606_29195.tetrahedronMesh`, `Papers.arxiv_2606_29195.tetrahedronMap`,
  `Papers.arxiv_2606_29195.tetrahedronMeanCurvature`,
  `Papers.arxiv_2606_29195.isBgn1Predictor3D_tetrahedron`,
  `Papers.arxiv_2606_29195.isBgnVcStep3D_tetrahedron`,
  `Papers.arxiv_2606_29195.isNewtonStep3D_tetrahedron_zero`: non-vacuity witnesses on the regular
  octahedron and regular tetrahedron.
-/

public section

namespace Papers.arxiv_2606_29195

/-! ### Mass-lumped pairings with piecewise-constant triangle normals -/

private lemma inner_vec3_eq (u v : Vec3) :
    inner ℝ u v = u 0 * v 0 + u 1 * v 1 + u 2 * v 2 := by
  simp [PiLp.inner_apply, Fin.sum_univ_three]
  ring

/-- Mass-lumped discrete pairing `(U, φ n)^h_{S_Z}` between a nodal vector field `U` and a
piecewise-linear scalar test function `φ` multiplied by an elementwise normal field `n`. -/
@[expose]
noncomputable def massLumpedNormalPairing3D {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U : NodalMap3D K) (φ : ScalarField3D K) (n : Fin J → Vec3) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin J,
    triangleArea3D M Z j * ∑ k : Fin 3, φ (M.triVert j k) * inner ℝ (U (M.triVert j k)) (n j)

/-- Definitional unfolding of `massLumpedNormalPairing3D`. -/
theorem massLumpedNormalPairing3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    massLumpedNormalPairing3D M Z = fun U φ n ↦
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, φ (M.triVert j k) * inner ℝ (U (M.triVert j k)) (n j) :=
  rfl

/-- Pointwise evaluation of `massLumpedNormalPairing3D`. -/
@[simp]
theorem massLumpedNormalPairing3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (U : NodalMap3D K) (φ : ScalarField3D K) (n : Fin J → Vec3) :
    massLumpedNormalPairing3D M Z U φ n =
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, φ (M.triVert j k) * inner ℝ (U (M.triVert j k)) (n j) :=
  rfl

/-- Mass-lumped discrete pairing `(H, n · ω)^h_{S_Z}` between a scalar field `H` and the inner
product of an elementwise normal field `n` with a nodal vector test function `ω`. -/
@[expose]
noncomputable def massLumpedScalarNormalPairing3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z : NodalMap3D K) (H : ScalarField3D K) (n : Fin J → Vec3) (ω : NodalMap3D K) : ℝ :=
  (1 / 3 : ℝ) * ∑ j : Fin J,
    triangleArea3D M Z j * ∑ k : Fin 3, H (M.triVert j k) * inner ℝ (n j) (ω (M.triVert j k))

/-- Definitional unfolding of `massLumpedScalarNormalPairing3D`. -/
theorem massLumpedScalarNormalPairing3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    massLumpedScalarNormalPairing3D M Z = fun H n ω ↦
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, H (M.triVert j k) * inner ℝ (n j) (ω (M.triVert j k)) :=
  rfl

/-- Pointwise evaluation of `massLumpedScalarNormalPairing3D`. -/
@[simp]
theorem massLumpedScalarNormalPairing3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (H : ScalarField3D K) (n : Fin J → Vec3) (ω : NodalMap3D K) :
    massLumpedScalarNormalPairing3D M Z H n ω =
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Z j * ∑ k : Fin 3, H (M.triVert j k) * inner ℝ (n j) (ω (M.triVert j k)) :=
  rfl

/-- `massLumpedNormalPairing3D` vanishes when the nodal vector field `U` is zero. -/
theorem massLumpedNormalPairing3D_zero_left {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (φ : ScalarField3D K) (n : Fin J → Vec3) :
    massLumpedNormalPairing3D M Z 0 φ n = 0 := by
  simp [massLumpedNormalPairing3D_apply]

/-- `massLumpedScalarNormalPairing3D` vanishes when the scalar field `H` is zero. -/
theorem massLumpedScalarNormalPairing3D_zero_left {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z : NodalMap3D K) (n : Fin J → Vec3) (ω : NodalMap3D K) :
    massLumpedScalarNormalPairing3D M Z 0 n ω = 0 := by
  simp [massLumpedScalarNormalPairing3D_apply]

/-- Testing `massLumpedNormalPairing3D` against a constant scalar field `φ ≡ c` with a weighted
structure-preserving normal `‖𝒥_j(Z)‖⁻¹ • 𝒥_j(Y)` on a nondegenerate surface `Z` converts the
area weights of `Z` into the oriented area vectors of `Y`, yielding
`c * volumeFluxPairing3D M U Y`. -/
theorem massLumpedNormalPairing3D_const {K J : ℕ} {M : SurfaceMesh3D K J} {Z : NodalMap3D K}
    (hZ : IsNondegenerateSurface3D M Z) (U Y : NodalMap3D K) (c : ℝ) :
    massLumpedNormalPairing3D M Z U (fun _ ↦ c)
        (fun j ↦ ‖orientedAreaVec3D M Z j‖⁻¹ • orientedAreaVec3D M Y j) =
      c * volumeFluxPairing3D M U Y := by
  simp only [massLumpedNormalPairing3D_apply, triangleArea3D_apply, inner_smul_right,
    volumeFluxPairing3D_apply]
  have hterm : ∀ j : Fin J,
      (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ *
        ∑ k : Fin 3, c * (‖orientedAreaVec3D M Z j‖⁻¹ *
          inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) =
      c * ((1 / 2 : ℝ) * ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) := by
    intro j
    have hnorm : ‖orientedAreaVec3D M Z j‖ ≠ 0 := norm_ne_zero_iff.mpr (hZ j)
    have hfactor : ∀ k : Fin 3,
        c * (‖orientedAreaVec3D M Z j‖⁻¹ * inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) =
          (c * ‖orientedAreaVec3D M Z j‖⁻¹) *
            inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j) := fun k ↦ by ring
    simp_rw [hfactor, ← Finset.mul_sum]
    calc (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ *
          (c * ‖orientedAreaVec3D M Z j‖⁻¹ *
            ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j))
        = c * ((1 / 2 : ℝ) * (‖orientedAreaVec3D M Z j‖ * ‖orientedAreaVec3D M Z j‖⁻¹) *
            ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) := by ring
      _ = c * ((1 / 2 : ℝ) * 1 *
            ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) := by
          rw [mul_inv_cancel₀ hnorm]
      _ = c * ((1 / 2 : ℝ) *
            ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Y j)) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- Testing `massLumpedNormalPairing3D` against a constant scalar field `φ ≡ c` with the outward
unit normal `unitNormal3D M Z` equals `c * volumeFluxPairing3D M U Z` unconditionally. -/
theorem massLumpedNormalPairing3D_const_unitNormal {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z U : NodalMap3D K) (c : ℝ) :
    massLumpedNormalPairing3D M Z U (fun _ ↦ c) (unitNormal3D M Z) =
      c * volumeFluxPairing3D M U Z := by
  simp only [massLumpedNormalPairing3D_apply, triangleArea3D_apply, unitNormal3D_apply,
    inner_smul_right, volumeFluxPairing3D_apply]
  have hterm : ∀ j : Fin J,
      (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ *
        ∑ k : Fin 3, c * (‖orientedAreaVec3D M Z j‖⁻¹ *
          inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) =
      c * ((1 / 2 : ℝ) * ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) := by
    intro j
    by_cases hj : orientedAreaVec3D M Z j = 0
    · rw [hj]
      simp
    · have hnorm : ‖orientedAreaVec3D M Z j‖ ≠ 0 := norm_ne_zero_iff.mpr hj
      have hfactor : ∀ k : Fin 3,
          c * (‖orientedAreaVec3D M Z j‖⁻¹ *
            inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) =
          (c * ‖orientedAreaVec3D M Z j‖⁻¹) *
            inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j) := fun k ↦ by ring
      simp_rw [hfactor, ← Finset.mul_sum]
      calc (1 / 2 : ℝ) * ‖orientedAreaVec3D M Z j‖ *
            (c * ‖orientedAreaVec3D M Z j‖⁻¹ *
              ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j))
          = c * ((1 / 2 : ℝ) * (‖orientedAreaVec3D M Z j‖ * ‖orientedAreaVec3D M Z j‖⁻¹) *
              ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) := by ring
        _ = c * ((1 / 2 : ℝ) * 1 *
              ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) := by
            rw [mul_inv_cancel₀ hnorm]
        _ = c * ((1 / 2 : ℝ) *
              ∑ k : Fin 3, inner ℝ (U (M.triVert j k)) (orientedAreaVec3D M Z j)) := by ring
  simp_rw [hterm, ← Finset.mul_sum]
  ring

/-- The discrete surface gradient of any constant scalar field vanishes identically. -/
theorem surfaceGrad3D_const {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (c : ℝ) (j : Fin J) :
    surfaceGrad3D M Z (fun _ ↦ c) j = 0 := by
  have hvec :
      c • (Z (M.triVert j 2) - Z (M.triVert j 1)) +
        c • (Z (M.triVert j 0) - Z (M.triVert j 2)) +
        c • (Z (M.triVert j 1) - Z (M.triVert j 0)) = 0 := by
    ext i; fin_cases i <;> simp <;> ring
  simp [surfaceGrad3D_apply, hvec, cross3D_def]

/-- The discrete surface Dirichlet inner product vanishes when the right argument is constant. -/
theorem dirichletInner3D_const_right {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (H : ScalarField3D K) (c : ℝ) :
    dirichletInner3D M Z H (fun _ ↦ c) = 0 := by
  simp only [dirichletInner3D_apply, surfaceGrad3D_const, inner_zero_right, mul_zero,
    Finset.sum_const_zero]

/-- The discrete surface Dirichlet inner product vanishes when the left argument is constant. -/
theorem dirichletInner3D_const_left {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K)
    (c : ℝ) (φ : ScalarField3D K) :
    dirichletInner3D M Z (fun _ ↦ c) φ = 0 := by
  simp only [dirichletInner3D_apply, surfaceGrad3D_const, inner_zero_left, mul_zero,
    Finset.sum_const_zero]

/-- Left scalar linearity of `volumeFluxPairing3D`. -/
theorem volumeFluxPairing3D_smul_left {K J : ℕ} (M : SurfaceMesh3D K J) (c : ℝ)
    (U Z : NodalMap3D K) :
    volumeFluxPairing3D M (fun v ↦ c • U v) Z = c * volumeFluxPairing3D M U Z := by
  simp only [volumeFluxPairing3D_apply, inner_smul_left, RCLike.conj_to_real, ← Finset.mul_sum]
  ring

/-! ### BGN1 predictors, weighted normals, and the second-order BGN/VC scheme -/

/-- First-order Barrett–Garcke–Nürnberg (BGN1) predictor step on `S_X` with time step `dt`,
computing a predicted surface `X̃` and predicted discrete mean curvature `H̃`. -/
@[expose]
def IsBgn1Predictor3D {K J : ℕ} (M : SurfaceMesh3D K J) (dt : ℝ)
    (Xm Xtilde : NodalMap3D K) (Htilde : ScalarField3D K) : Prop :=
  (∀ φ : ScalarField3D K,
    massLumpedNormalPairing3D M Xm (fun v ↦ dt⁻¹ • (Xtilde v - Xm v)) φ (unitNormal3D M Xm) +
      dirichletInner3D M Xm Htilde φ = 0) ∧
  (∀ ω : NodalMap3D K,
    massLumpedScalarNormalPairing3D M Xm Htilde (unitNormal3D M Xm) ω -
      dirichletInner3DVec M Xm Xtilde ω = 0)

/-- Definitional unfolding of `IsBgn1Predictor3D`. -/
theorem isBgn1Predictor3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (dt : ℝ)
    (Xm Xtilde : NodalMap3D K) (Htilde : ScalarField3D K) :
    IsBgn1Predictor3D M dt Xm Xtilde Htilde =
      ((∀ φ : ScalarField3D K,
        massLumpedNormalPairing3D M Xm (fun v ↦ dt⁻¹ • (Xtilde v - Xm v)) φ (unitNormal3D M Xm) +
          dirichletInner3D M Xm Htilde φ = 0) ∧
       (∀ ω : NodalMap3D K,
        massLumpedScalarNormalPairing3D M Xm Htilde (unitNormal3D M Xm) ω -
          dirichletInner3DVec M Xm Xtilde ω = 0)) :=
  rfl

/-- Characterization of `IsBgn1Predictor3D`. -/
@[simp]
theorem isBgn1Predictor3D_iff {K J : ℕ} (M : SurfaceMesh3D K J) (dt : ℝ)
    (Xm Xtilde : NodalMap3D K) (Htilde : ScalarField3D K) :
    IsBgn1Predictor3D M dt Xm Xtilde Htilde ↔
      (∀ φ : ScalarField3D K,
        massLumpedNormalPairing3D M Xm (fun v ↦ dt⁻¹ • (Xtilde v - Xm v)) φ (unitNormal3D M Xm) +
          dirichletInner3D M Xm Htilde φ = 0) ∧
      (∀ ω : NodalMap3D K,
        massLumpedScalarNormalPairing3D M Xm Htilde (unitNormal3D M Xm) ω -
          dirichletInner3DVec M Xm Xtilde ω = 0) :=
  Iff.rfl

/-- Weighted structure-preserving discrete normal `‖𝒥_j(X̃)‖⁻¹ • 𝒥_j(Y)` formed from the
oriented area vector of `Y` normalized by the area density of a predicted surface `X̃`. -/
@[expose]
noncomputable def spNormal3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde Y : NodalMap3D K) (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Xtilde j‖⁻¹ • orientedAreaVec3D M Y j

/-- Definitional unfolding of `spNormal3D`. -/
theorem spNormal3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Xtilde Y : NodalMap3D K) :
    spNormal3D M Xtilde Y = fun j ↦ ‖orientedAreaVec3D M Xtilde j‖⁻¹ • orientedAreaVec3D M Y j :=
  rfl

/-- Pointwise evaluation of `spNormal3D`. -/
@[simp]
theorem spNormal3D_apply {K J : ℕ} (M : SurfaceMesh3D K J) (Xtilde Y : NodalMap3D K) (j : Fin J) :
    spNormal3D M Xtilde Y j = ‖orientedAreaVec3D M Xtilde j‖⁻¹ • orientedAreaVec3D M Y j :=
  rfl

/-- When the target surface `Y` coincides with the predictor `X̃`, `spNormal3D` reduces to the
standard outward unit normal `unitNormal3D`. -/
theorem spNormal3D_self {K J : ℕ} (M : SurfaceMesh3D K J) (Z : NodalMap3D K) :
    spNormal3D M Z Z = unitNormal3D M Z :=
  rfl

/-- Backward half-step discrete velocity `∂_t X^{m - 1/2} = (X^m - X^{m-1}) / τ`. -/
@[expose]
noncomputable def halfStepVelMinus3D {K : ℕ} (τ : ℝ) (Xm1 Xm : NodalMap3D K) : NodalMap3D K :=
  fun v ↦ τ⁻¹ • (Xm v - Xm1 v)

/-- Definitional unfolding of `halfStepVelMinus3D`. -/
theorem halfStepVelMinus3D_def {K : ℕ} (τ : ℝ) (Xm1 Xm : NodalMap3D K) :
    halfStepVelMinus3D τ Xm1 Xm = fun v ↦ τ⁻¹ • (Xm v - Xm1 v) :=
  rfl

/-- Pointwise evaluation of `halfStepVelMinus3D`. -/
@[simp]
theorem halfStepVelMinus3D_apply {K : ℕ} (τ : ℝ) (Xm1 Xm : NodalMap3D K) (v : Fin K) :
    halfStepVelMinus3D τ Xm1 Xm v = τ⁻¹ • (Xm v - Xm1 v) :=
  rfl

/-- Forward half-step discrete velocity `∂_t X^{m + 1/2} = (X^{m+1} - X^m) / τ`. -/
@[expose]
noncomputable def halfStepVelPlus3D {K : ℕ} (τ : ℝ) (Xm Xp1 : NodalMap3D K) : NodalMap3D K :=
  fun v ↦ τ⁻¹ • (Xp1 v - Xm v)

/-- Definitional unfolding of `halfStepVelPlus3D`. -/
theorem halfStepVelPlus3D_def {K : ℕ} (τ : ℝ) (Xm Xp1 : NodalMap3D K) :
    halfStepVelPlus3D τ Xm Xp1 = fun v ↦ τ⁻¹ • (Xp1 v - Xm v) :=
  rfl

/-- Pointwise evaluation of `halfStepVelPlus3D`. -/
@[simp]
theorem halfStepVelPlus3D_apply {K : ℕ} (τ : ℝ) (Xm Xp1 : NodalMap3D K) (v : Fin K) :
    halfStepVelPlus3D τ Xm Xp1 v = τ⁻¹ • (Xp1 v - Xm v) :=
  rfl

/-- Second-order volume-preserving Barrett–Garcke–Nürnberg (BGN/VC) two-step update advancing
`(X^{m-1}, H^{m-1})` and `(X^m, H^m)` to `(X^{m+1}, H^{m+1})` using the predicted geometries
`X̃^{m+1}`, `X̃^{m+1/2}`, and `X̃^{m-1/2}`. -/
@[expose]
def IsBgnVcStep3D {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hp1 : ScalarField3D K) : Prop :=
  (∀ φ : ScalarField3D K,
    (7 / 90 : ℝ) *
        (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xp1) φ
          (spNormal3D M Xtilde_p1 Xp1) +
         dirichletInner3D M Xtilde_p1 Hp1 φ) +
      (32 / 90 : ℝ) *
        (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xp1) φ
          (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xp1)) +
         dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hp1 v + Hm v)) φ) +
      (12 / 90 : ℝ) *
        (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ (unitNormal3D M Xm) +
         dirichletInner3D M Xm Hm φ) +
      (32 / 90 : ℝ) *
        (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
          (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xp1)) +
         dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
      (7 / 90 : ℝ) *
        (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ (unitNormal3D M Xm1) +
         dirichletInner3D M Xm1 Hm1 φ) = 0) ∧
  (∀ ω : NodalMap3D K,
    massLumpedScalarNormalPairing3D M Xtilde_p1 Hp1 (unitNormal3D M Xtilde_p1) ω -
      dirichletInner3DVec M Xtilde_p1 Xp1 ω = 0)

/-- Definitional unfolding of `IsBgnVcStep3D`. -/
theorem isBgnVcStep3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hp1 : ScalarField3D K) :
    IsBgnVcStep3D M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1 =
      ((∀ φ : ScalarField3D K,
        (7 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xp1) φ
              (spNormal3D M Xtilde_p1 Xp1) +
             dirichletInner3D M Xtilde_p1 Hp1 φ) +
          (32 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xp1) φ
              (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xp1)) +
             dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hp1 v + Hm v)) φ) +
          (12 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ
              (unitNormal3D M Xm) +
             dirichletInner3D M Xm Hm φ) +
          (32 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
              (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xp1)) +
             dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
          (7 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ
              (unitNormal3D M Xm1) +
             dirichletInner3D M Xm1 Hm1 φ) = 0) ∧
       (∀ ω : NodalMap3D K,
        massLumpedScalarNormalPairing3D M Xtilde_p1 Hp1 (unitNormal3D M Xtilde_p1) ω -
          dirichletInner3DVec M Xtilde_p1 Xp1 ω = 0)) :=
  rfl

/-- Characterization of `IsBgnVcStep3D`. -/
@[simp]
theorem isBgnVcStep3D_iff {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hp1 : ScalarField3D K) :
    IsBgnVcStep3D M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1 ↔
      (∀ φ : ScalarField3D K,
        (7 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xp1) φ
              (spNormal3D M Xtilde_p1 Xp1) +
             dirichletInner3D M Xtilde_p1 Hp1 φ) +
          (32 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xp1) φ
              (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xp1)) +
             dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hp1 v + Hm v)) φ) +
          (12 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xp1) φ
              (unitNormal3D M Xm) +
             dirichletInner3D M Xm Hm φ) +
          (32 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
              (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xp1)) +
             dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
          (7 / 90 : ℝ) *
            (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xp1) φ
              (unitNormal3D M Xm1) +
             dirichletInner3D M Xm1 Hm1 φ) = 0) ∧
      (∀ ω : NodalMap3D K,
        massLumpedScalarNormalPairing3D M Xtilde_p1 Hp1 (unitNormal3D M Xtilde_p1) ω -
          dirichletInner3DVec M Xtilde_p1 Xp1 ω = 0) :=
  Iff.rfl

/-! ### First variation of the oriented area vector and 3D Newton linearization -/

/-- First variation `D𝒥_j(Z)[η] = (η_{j1} - η_{j0}) × (z_{j2} - z_{j0}) +
(z_{j1} - z_{j0}) × (η_{j2} - η_{j0})` of the oriented area vector on triangle `j`. -/
@[expose]
noncomputable def orientedAreaVecDeriv3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z η : NodalMap3D K) (j : Fin J) : Vec3 :=
  cross3D (η (M.triVert j 1) - η (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0)) +
    cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (η (M.triVert j 2) - η (M.triVert j 0))

/-- Definitional unfolding of `orientedAreaVecDeriv3D`. -/
theorem orientedAreaVecDeriv3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (Z η : NodalMap3D K) :
    orientedAreaVecDeriv3D M Z η = fun j ↦
      cross3D (η (M.triVert j 1) - η (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0)) +
        cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (η (M.triVert j 2) - η (M.triVert j 0)) :=
  rfl

/-- Pointwise evaluation of `orientedAreaVecDeriv3D`. -/
@[simp]
theorem orientedAreaVecDeriv3D_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z η : NodalMap3D K) (j : Fin J) :
    orientedAreaVecDeriv3D M Z η j =
      cross3D (η (M.triVert j 1) - η (M.triVert j 0)) (Z (M.triVert j 2) - Z (M.triVert j 0)) +
        cross3D (Z (M.triVert j 1) - Z (M.triVert j 0)) (η (M.triVert j 2) - η (M.triVert j 0)) :=
  rfl

/-- `orientedAreaVecDeriv3D` vanishes when the perturbation is zero. -/
theorem orientedAreaVecDeriv3D_zero_right {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z : NodalMap3D K) (j : Fin J) :
    orientedAreaVecDeriv3D M Z 0 j = 0 := by
  ext i; fin_cases i <;> simp

/-- Scalar homogeneity of `orientedAreaVecDeriv3D` in the perturbation argument. -/
theorem orientedAreaVecDeriv3D_smul_right {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z η : NodalMap3D K) (c : ℝ) (j : Fin J) :
    orientedAreaVecDeriv3D M Z (fun v ↦ c • η v) j = c • orientedAreaVecDeriv3D M Z η j := by
  ext i; fin_cases i <;> simp <;> ring

/-- Quadratic scaling of `orientedAreaVec3D` under uniform rescaling of the nodal map. -/
theorem orientedAreaVec3D_smul {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z : NodalMap3D K) (c : ℝ) (j : Fin J) :
    orientedAreaVec3D M (fun v ↦ c • Z v) j = (c ^ 2) • orientedAreaVec3D M Z j := by
  ext i; fin_cases i <;> simp <;> ring

/-- **Exact quadratic Taylor expansion of the oriented area vector**:
`𝒥_j(Z + δZ) = 𝒥_j(Z) + D𝒥_j(Z)[δZ] + 𝒥_j(δZ)`. -/
theorem orientedAreaVec3D_add {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z δZ : NodalMap3D K) (j : Fin J) :
    orientedAreaVec3D M (fun v ↦ Z v + δZ v) j =
      orientedAreaVec3D M Z j + orientedAreaVecDeriv3D M Z δZ j + orientedAreaVec3D M δZ j := by
  ext i; fin_cases i <;> simp <;> ring

/-- Directional derivative `d/dε|_{ε=0} 𝒥_j(Z + ε η) = D𝒥_j(Z)[η]` of the oriented area vector. -/
theorem hasDerivAt_orientedAreaVec3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Z η : NodalMap3D K) (j : Fin J) :
    HasDerivAt (fun ε : ℝ ↦ orientedAreaVec3D M (fun v ↦ Z v + ε • η v) j)
      (orientedAreaVecDeriv3D M Z η j) 0 := by
  have hexp : (fun ε : ℝ ↦ orientedAreaVec3D M (fun v ↦ Z v + ε • η v) j) =
      fun ε : ℝ ↦ orientedAreaVec3D M Z j + ε • orientedAreaVecDeriv3D M Z η j +
        (ε ^ 2) • orientedAreaVec3D M η j := by
    ext ε
    rw [orientedAreaVec3D_add, orientedAreaVecDeriv3D_smul_right, orientedAreaVec3D_smul]
  rw [hexp]
  have h0 : HasDerivAt (fun _ : ℝ ↦ orientedAreaVec3D M Z j) 0 0 :=
    hasDerivAt_const 0 (orientedAreaVec3D M Z j)
  have h1 : HasDerivAt (fun ε : ℝ ↦ ε • orientedAreaVecDeriv3D M Z η j)
      ((1 : ℝ) • orientedAreaVecDeriv3D M Z η j) 0 :=
    (hasDerivAt_id (0 : ℝ)).smul_const (orientedAreaVecDeriv3D M Z η j)
  have h2 : HasDerivAt (fun ε : ℝ ↦ (ε ^ 2) • orientedAreaVec3D M η j)
      ((2 * (0 : ℝ) ^ 1) • orientedAreaVec3D M η j) 0 := by
    simpa using (hasDerivAt_pow 2 (0 : ℝ)).smul_const (orientedAreaVec3D M η j)
  convert (h0.add h1).add h2 using 1
  simp

/-- Variation identity `δ X^{m+1/2,l} = (3/8) δX` for the forward half-step geometry. -/
theorem halfStepGeomPlus3D_add_right {K : ℕ} (Xm1 Xm Xl δX : NodalMap3D K) :
    halfStepGeomPlus3D Xm1 Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ halfStepGeomPlus3D Xm1 Xm Xl v + (3 / 8 : ℝ) • δX v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- Variation identity `δ X^{m-1/2,l} = -(1/8) δX` for the backward half-step geometry. -/
theorem halfStepGeomMinus3D_add_right {K : ℕ} (Xm1 Xm Xl δX : NodalMap3D K) :
    halfStepGeomMinus3D Xm1 Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ halfStepGeomMinus3D Xm1 Xm Xl v + (-(1 / 8 : ℝ)) • δX v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- First variation `δn^{m+1,l} = ‖𝒥_j(X̃^{m+1})‖⁻¹ • D𝒥_j(X^{m+1,l})[δX]` of the weighted normal
at the full-step Newton iterate. -/
@[expose]
noncomputable def spNormalDerivPlus3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 Xl δX : NodalMap3D K) (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ • orientedAreaVecDeriv3D M Xl δX j

/-- Definitional unfolding of `spNormalDerivPlus3D`. -/
theorem spNormalDerivPlus3D_def {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 Xl δX : NodalMap3D K) :
    spNormalDerivPlus3D M Xtilde_p1 Xl δX = fun j ↦
      ‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ • orientedAreaVecDeriv3D M Xl δX j :=
  rfl

/-- Pointwise evaluation of `spNormalDerivPlus3D`. -/
@[simp]
theorem spNormalDerivPlus3D_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 Xl δX : NodalMap3D K) (j : Fin J) :
    spNormalDerivPlus3D M Xtilde_p1 Xl δX j =
      ‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ • orientedAreaVecDeriv3D M Xl δX j :=
  rfl

/-- First variation `δn^{m+1/2,l} = ‖𝒥_j(X̃^{m+1/2})‖⁻¹ • D𝒥_j(X^{m+1/2,l})[(3/8) δX]` of the
weighted normal at the forward half-step Newton iterate. -/
@[expose]
noncomputable def spNormalDerivPHalf3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_phalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Xtilde_phalf j‖⁻¹ •
    orientedAreaVecDeriv3D M (halfStepGeomPlus3D Xm1 Xm Xl) (fun v ↦ (3 / 8 : ℝ) • δX v) j

/-- Definitional unfolding of `spNormalDerivPHalf3D`. -/
theorem spNormalDerivPHalf3D_def {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_phalf Xm1 Xm Xl δX : NodalMap3D K) :
    spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX = fun j ↦
      ‖orientedAreaVec3D M Xtilde_phalf j‖⁻¹ •
        orientedAreaVecDeriv3D M (halfStepGeomPlus3D Xm1 Xm Xl) (fun v ↦ (3 / 8 : ℝ) • δX v) j :=
  rfl

/-- Pointwise evaluation of `spNormalDerivPHalf3D`. -/
@[simp]
theorem spNormalDerivPHalf3D_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_phalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) :
    spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX j =
      ‖orientedAreaVec3D M Xtilde_phalf j‖⁻¹ •
        orientedAreaVecDeriv3D M (halfStepGeomPlus3D Xm1 Xm Xl) (fun v ↦ (3 / 8 : ℝ) • δX v) j :=
  rfl

/-- First variation `δn^{m-1/2,l} = ‖𝒥_j(X̃^{m-1/2})‖⁻¹ • D𝒥_j(X^{m-1/2,l})[-(1/8) δX]` of the
weighted normal at the backward half-step Newton iterate. -/
@[expose]
noncomputable def spNormalDerivMHalf3D {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_mhalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) : Vec3 :=
  ‖orientedAreaVec3D M Xtilde_mhalf j‖⁻¹ •
    orientedAreaVecDeriv3D M (halfStepGeomMinus3D Xm1 Xm Xl) (fun v ↦ -(1 / 8 : ℝ) • δX v) j

/-- Definitional unfolding of `spNormalDerivMHalf3D`. -/
theorem spNormalDerivMHalf3D_def {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_mhalf Xm1 Xm Xl δX : NodalMap3D K) :
    spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX = fun j ↦
      ‖orientedAreaVec3D M Xtilde_mhalf j‖⁻¹ •
        orientedAreaVecDeriv3D M (halfStepGeomMinus3D Xm1 Xm Xl) (fun v ↦ -(1 / 8 : ℝ) • δX v) j :=
  rfl

/-- Pointwise evaluation of `spNormalDerivMHalf3D`. -/
@[simp]
theorem spNormalDerivMHalf3D_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_mhalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) :
    spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX j =
      ‖orientedAreaVec3D M Xtilde_mhalf j‖⁻¹ •
        orientedAreaVecDeriv3D M (halfStepGeomMinus3D Xm1 Xm Xl) (fun v ↦ -(1 / 8 : ℝ) • δX v) j :=
  rfl

/-- Directional derivative of the full-step weighted normal `spNormal3D M Xtilde_p1`. -/
theorem hasDerivAt_spNormal3D_plus {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 Xl δX : NodalMap3D K) (j : Fin J) :
    HasDerivAt (fun ε : ℝ ↦ spNormal3D M Xtilde_p1 (fun v ↦ Xl v + ε • δX v) j)
      (spNormalDerivPlus3D M Xtilde_p1 Xl δX j) 0 :=
  (hasDerivAt_orientedAreaVec3D M Xl δX j).const_smul ‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹

/-- Directional derivative of the forward half-step weighted normal. -/
theorem hasDerivAt_spNormal3D_phalf {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_phalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) :
    HasDerivAt
      (fun ε : ℝ ↦ spNormal3D M Xtilde_phalf
        (halfStepGeomPlus3D Xm1 Xm (fun v ↦ Xl v + ε • δX v)) j)
      (spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX j) 0 := by
  have hpath :
      (fun ε : ℝ ↦ spNormal3D M Xtilde_phalf
        (halfStepGeomPlus3D Xm1 Xm (fun v ↦ Xl v + ε • δX v)) j) =
      fun ε : ℝ ↦ ‖orientedAreaVec3D M Xtilde_phalf j‖⁻¹ •
        orientedAreaVec3D M
          (fun v ↦ halfStepGeomPlus3D Xm1 Xm Xl v + ε • ((3 / 8 : ℝ) • δX v)) j := by
    ext ε
    rw [halfStepGeomPlus3D_add_right]
    simp [spNormal3D_apply, smul_smul, mul_comm]
  rw [hpath]
  exact (hasDerivAt_orientedAreaVec3D M (halfStepGeomPlus3D Xm1 Xm Xl)
    (fun v ↦ (3 / 8 : ℝ) • δX v) j).const_smul ‖orientedAreaVec3D M Xtilde_phalf j‖⁻¹

/-- Directional derivative of the backward half-step weighted normal. -/
theorem hasDerivAt_spNormal3D_mhalf {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_mhalf Xm1 Xm Xl δX : NodalMap3D K) (j : Fin J) :
    HasDerivAt
      (fun ε : ℝ ↦ spNormal3D M Xtilde_mhalf
        (halfStepGeomMinus3D Xm1 Xm (fun v ↦ Xl v + ε • δX v)) j)
      (spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX j) 0 := by
  have hpath :
      (fun ε : ℝ ↦ spNormal3D M Xtilde_mhalf
        (halfStepGeomMinus3D Xm1 Xm (fun v ↦ Xl v + ε • δX v)) j) =
      fun ε : ℝ ↦ ‖orientedAreaVec3D M Xtilde_mhalf j‖⁻¹ •
        orientedAreaVec3D M
          (fun v ↦ halfStepGeomMinus3D Xm1 Xm Xl v + ε • (-(1 / 8 : ℝ) • δX v)) j := by
    ext ε
    rw [halfStepGeomMinus3D_add_right]
    simp [spNormal3D_apply, smul_smul, mul_comm]
  rw [hpath]
  exact (hasDerivAt_orientedAreaVec3D M (halfStepGeomMinus3D Xm1 Xm Xl)
    (fun v ↦ -(1 / 8 : ℝ) • δX v) j).const_smul ‖orientedAreaVec3D M Xtilde_mhalf j‖⁻¹

/-- First variation of the BDF2 endpoint velocity `quadTimeDerivRight` in `X^{m+1}`. -/
theorem quadTimeDerivRight_add_right {K : ℕ} (τ : ℝ) (Xm1 Xm Xl δX : NodalMap3D K) :
    quadTimeDerivRight τ Xm1 Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ quadTimeDerivRight τ Xm1 Xm Xl v + (3 / (2 * τ)) • δX v := by
  funext v; ext i; fin_cases i <;> simp [quadTimeDerivRight_def] <;> ring

/-- First variation of the forward half-step velocity `halfStepVelPlus3D` in `X^{m+1}`. -/
theorem halfStepVelPlus3D_add_right {K : ℕ} (τ : ℝ) (Xm Xl δX : NodalMap3D K) :
    halfStepVelPlus3D τ Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ halfStepVelPlus3D τ Xm Xl v + τ⁻¹ • δX v := by
  funext v; ext i; fin_cases i <;> simp <;> ring

/-- First variation of the centered midpoint velocity `quadTimeDerivMid` in `X^{m+1}`. -/
theorem quadTimeDerivMid_add_right {K : ℕ} (τ : ℝ) (Xm1 Xm Xl δX : NodalMap3D K) :
    quadTimeDerivMid τ Xm1 Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ quadTimeDerivMid τ Xm1 Xm Xl v + (2 * τ)⁻¹ • δX v := by
  funext v; ext i; fin_cases i <;> simp [quadTimeDerivMid_def] <;> ring

/-- First variation of the backward endpoint velocity `quadTimeDerivLeft` in `X^{m+1}`. -/
theorem quadTimeDerivLeft_add_right {K : ℕ} (τ : ℝ) (Xm1 Xm Xl δX : NodalMap3D K) :
    quadTimeDerivLeft τ Xm1 Xm (fun v ↦ Xl v + δX v) =
      fun v ↦ quadTimeDerivLeft τ Xm1 Xm Xl v + (-(2 * τ)⁻¹) • δX v := by
  funext v; ext i; fin_cases i <;> simp [quadTimeDerivLeft_def] <;> ring

/-- First component `ℛ₁^l(φ)` of the 3D BGN/VC nonlinear residual evaluated at Newton iterate
`(X^{m+1,l}, H^{m+1,l})`. -/
@[expose]
noncomputable def residual3D₁ {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) (φ : ScalarField3D K) : ℝ :=
  (7 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
        (spNormal3D M Xtilde_p1 Xl) +
       dirichletInner3D M Xtilde_p1 Hl φ) +
    (32 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
        (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
       dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hl v + Hm v)) φ) +
    (12 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal3D M Xm) +
       dirichletInner3D M Xm Hm φ) +
    (32 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
        (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xl)) +
       dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
    (7 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal3D M Xm1) +
       dirichletInner3D M Xm1 Hm1 φ)

/-- Definitional unfolding of `residual3D₁`. -/
theorem residual3D₁_def {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) :
    residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl = fun φ ↦
      (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormal3D M Xtilde_p1 Xl) +
           dirichletInner3D M Xtilde_p1 Hl φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
            (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
           dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hl v + Hm v)) φ) +
        (12 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal3D M Xm) +
           dirichletInner3D M Xm Hm φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
            (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xl)) +
           dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
        (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal3D M Xm1) +
           dirichletInner3D M Xm1 Hm1 φ) :=
  rfl

/-- Pointwise evaluation of `residual3D₁`. -/
@[simp]
theorem residual3D₁_apply {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) (φ : ScalarField3D K) :
    residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl φ =
      (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormal3D M Xtilde_p1 Xl) +
           dirichletInner3D M Xtilde_p1 Hl φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
            (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
           dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * (Hl v + Hm v)) φ) +
        (12 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xm (quadTimeDerivMid τ Xm1 Xm Xl) φ (unitNormal3D M Xm) +
           dirichletInner3D M Xm Hm φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
            (spNormal3D M Xtilde_mhalf (halfStepGeomMinus3D Xm1 Xm Xl)) +
           dirichletInner3D M Xtilde_mhalf (fun v ↦ (1 / 2 : ℝ) * (Hm v + Hm1 v)) φ) +
        (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) φ (unitNormal3D M Xm1) +
           dirichletInner3D M Xm1 Hm1 φ) :=
  rfl

/-- Second component `ℛ₂^l(ω)` of the 3D BGN/VC nonlinear residual evaluated at Newton iterate
`(X^{m+1,l}, H^{m+1,l})`. -/
@[expose]
noncomputable def residual3D₂ {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xl Xtilde_p1 : NodalMap3D K) (Hl : ScalarField3D K) (ω : NodalMap3D K) : ℝ :=
  massLumpedScalarNormalPairing3D M Xtilde_p1 Hl (unitNormal3D M Xtilde_p1) ω -
    dirichletInner3DVec M Xtilde_p1 Xl ω

/-- Definitional unfolding of `residual3D₂`. -/
theorem residual3D₂_def {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xl Xtilde_p1 : NodalMap3D K) (Hl : ScalarField3D K) :
    residual3D₂ M Xl Xtilde_p1 Hl = fun ω ↦
      massLumpedScalarNormalPairing3D M Xtilde_p1 Hl (unitNormal3D M Xtilde_p1) ω -
        dirichletInner3DVec M Xtilde_p1 Xl ω :=
  rfl

/-- Pointwise evaluation of `residual3D₂`. -/
@[simp]
theorem residual3D₂_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xl Xtilde_p1 : NodalMap3D K) (Hl : ScalarField3D K) (ω : NodalMap3D K) :
    residual3D₂ M Xl Xtilde_p1 Hl ω =
      massLumpedScalarNormalPairing3D M Xtilde_p1 Hl (unitNormal3D M Xtilde_p1) ω -
        dirichletInner3DVec M Xtilde_p1 Xl ω :=
  rfl

/-- A discrete state `(X^{m+1}, H^{m+1})` solves the BGN/VC scheme `IsBgnVcStep3D` if and only if
both nonlinear residual components `residual3D₁` and `residual3D₂` vanish identically. -/
theorem isBgnVcStep3D_iff_residual {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hp1 : ScalarField3D K) :
    IsBgnVcStep3D M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1 ↔
      (∀ φ : ScalarField3D K,
        residual3D₁ M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1 φ = 0) ∧
      (∀ ω : NodalMap3D K,
        residual3D₂ M Xp1 Xtilde_p1 Hp1 ω = 0) :=
  Iff.rfl

/-- Linearized Jacobian action in the first equation of the 3D Newton system applied to
increment `(δX, δH)` and tested against `φ`. -/
@[expose]
noncomputable def newtonJacobian3D₁ {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (δX : NodalMap3D K) (δH : ScalarField3D K) (φ : ScalarField3D K) : ℝ :=
  (7 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xtilde_p1 (fun v ↦ (3 / (2 * τ)) • δX v) φ
        (spNormal3D M Xtilde_p1 Xl) +
       massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
        (spNormalDerivPlus3D M Xtilde_p1 Xl δX) +
       dirichletInner3D M Xtilde_p1 δH φ) +
    (32 / 90 : ℝ) *
      (massLumpedNormalPairing3D M Xtilde_phalf (fun v ↦ τ⁻¹ • δX v) φ
        (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
       massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
        (spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX) +
       dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * δH v) φ) +
    (12 / 90 : ℝ) *
      massLumpedNormalPairing3D M Xm (fun v ↦ (2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm) +
    (32 / 90 : ℝ) *
      massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
        (spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX) +
    (7 / 90 : ℝ) *
      massLumpedNormalPairing3D M Xm1 (fun v ↦ -(2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm1)

/-- Definitional unfolding of `newtonJacobian3D₁`. -/
theorem newtonJacobian3D₁_def {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (δX : NodalMap3D K) (δH : ScalarField3D K) :
    newtonJacobian3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf δX δH = fun φ ↦
      (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_p1 (fun v ↦ (3 / (2 * τ)) • δX v) φ
            (spNormal3D M Xtilde_p1 Xl) +
           massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormalDerivPlus3D M Xtilde_p1 Xl δX) +
           dirichletInner3D M Xtilde_p1 δH φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_phalf (fun v ↦ τ⁻¹ • δX v) φ
            (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
           massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
            (spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX) +
           dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * δH v) φ) +
        (12 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xm (fun v ↦ (2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm) +
        (32 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
            (spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX) +
        (7 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xm1 (fun v ↦ -(2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm1) :=
  rfl

/-- Pointwise evaluation of `newtonJacobian3D₁`. -/
@[simp]
theorem newtonJacobian3D₁_apply {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (δX : NodalMap3D K) (δH : ScalarField3D K) (φ : ScalarField3D K) :
    newtonJacobian3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf δX δH φ =
      (7 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_p1 (fun v ↦ (3 / (2 * τ)) • δX v) φ
            (spNormal3D M Xtilde_p1 Xl) +
           massLumpedNormalPairing3D M Xtilde_p1 (quadTimeDerivRight τ Xm1 Xm Xl) φ
            (spNormalDerivPlus3D M Xtilde_p1 Xl δX) +
           dirichletInner3D M Xtilde_p1 δH φ) +
        (32 / 90 : ℝ) *
          (massLumpedNormalPairing3D M Xtilde_phalf (fun v ↦ τ⁻¹ • δX v) φ
            (spNormal3D M Xtilde_phalf (halfStepGeomPlus3D Xm1 Xm Xl)) +
           massLumpedNormalPairing3D M Xtilde_phalf (halfStepVelPlus3D τ Xm Xl) φ
            (spNormalDerivPHalf3D M Xtilde_phalf Xm1 Xm Xl δX) +
           dirichletInner3D M Xtilde_phalf (fun v ↦ (1 / 2 : ℝ) * δH v) φ) +
        (12 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xm (fun v ↦ (2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm) +
        (32 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xtilde_mhalf (halfStepVelMinus3D τ Xm1 Xm) φ
            (spNormalDerivMHalf3D M Xtilde_mhalf Xm1 Xm Xl δX) +
        (7 / 90 : ℝ) *
          massLumpedNormalPairing3D M Xm1 (fun v ↦ -(2 * τ)⁻¹ • δX v) φ (unitNormal3D M Xm1) :=
  rfl

/-- Linearized Jacobian action in the second equation of the 3D Newton system applied to
increment `(δX, δH)` and tested against `ω`. -/
@[expose]
noncomputable def newtonJacobian3D₂ {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 : NodalMap3D K) (δX : NodalMap3D K) (δH : ScalarField3D K)
    (ω : NodalMap3D K) : ℝ :=
  massLumpedScalarNormalPairing3D M Xtilde_p1 δH (unitNormal3D M Xtilde_p1) ω -
    dirichletInner3DVec M Xtilde_p1 δX ω

/-- Definitional unfolding of `newtonJacobian3D₂`. -/
theorem newtonJacobian3D₂_def {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 : NodalMap3D K) (δX : NodalMap3D K) (δH : ScalarField3D K) :
    newtonJacobian3D₂ M Xtilde_p1 δX δH = fun ω ↦
      massLumpedScalarNormalPairing3D M Xtilde_p1 δH (unitNormal3D M Xtilde_p1) ω -
        dirichletInner3DVec M Xtilde_p1 δX ω :=
  rfl

/-- Pointwise evaluation of `newtonJacobian3D₂`. -/
@[simp]
theorem newtonJacobian3D₂_apply {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xtilde_p1 : NodalMap3D K) (δX : NodalMap3D K) (δH : ScalarField3D K)
    (ω : NodalMap3D K) :
    newtonJacobian3D₂ M Xtilde_p1 δX δH ω =
      massLumpedScalarNormalPairing3D M Xtilde_p1 δH (unitNormal3D M Xtilde_p1) ω -
        dirichletInner3DVec M Xtilde_p1 δX ω :=
  rfl

/-- One Newton-type linearization step computing the increment `(δX, δH)` at iterate
`(X^{m+1,l}, H^{m+1,l})`. -/
@[expose]
def IsNewtonStep3D {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) (δX : NodalMap3D K) (δH : ScalarField3D K) : Prop :=
  (∀ φ : ScalarField3D K,
    newtonJacobian3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf δX δH φ =
      -residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl φ) ∧
  (∀ ω : NodalMap3D K,
    newtonJacobian3D₂ M Xtilde_p1 δX δH ω =
      -residual3D₂ M Xl Xtilde_p1 Hl ω)

/-- Definitional unfolding of `IsNewtonStep3D`. -/
theorem isNewtonStep3D_def {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) (δX : NodalMap3D K) (δH : ScalarField3D K) :
    IsNewtonStep3D M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl δX δH =
      ((∀ φ : ScalarField3D K,
        newtonJacobian3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf δX δH φ =
          -residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl φ) ∧
       (∀ ω : NodalMap3D K,
        newtonJacobian3D₂ M Xtilde_p1 δX δH ω =
          -residual3D₂ M Xl Xtilde_p1 Hl ω)) :=
  rfl

/-- Characterization of `IsNewtonStep3D`. -/
@[simp]
theorem isNewtonStep3D_iff {K J : ℕ} (M : SurfaceMesh3D K J) (τ : ℝ)
    (Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K)
    (Hm1 Hm Hl : ScalarField3D K) (δX : NodalMap3D K) (δH : ScalarField3D K) :
    IsNewtonStep3D M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl δX δH ↔
      (∀ φ : ScalarField3D K,
        newtonJacobian3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf δX δH φ =
          -residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl φ) ∧
      (∀ ω : NodalMap3D K,
        newtonJacobian3D₂ M Xtilde_p1 δX δH ω =
          -residual3D₂ M Xl Xtilde_p1 Hl ω) :=
  Iff.rfl

/-- Exact affine expansion of the second residual component `residual3D₂`: since `residual3D₂` is
affine in `(X^{m+1,l}, H^{m+1,l})`, its increment equals `newtonJacobian3D₂`. -/
theorem residual3D₂_add {K J : ℕ} (M : SurfaceMesh3D K J)
    (Xl Xtilde_p1 δX : NodalMap3D K) (Hl δH : ScalarField3D K) (ω : NodalMap3D K) :
    residual3D₂ M (fun v ↦ Xl v + δX v) Xtilde_p1 (fun v ↦ Hl v + δH v) ω =
      residual3D₂ M Xl Xtilde_p1 Hl ω + newtonJacobian3D₂ M Xtilde_p1 δX δH ω := by
  simp only [residual3D₂_apply, newtonJacobian3D₂_apply, massLumpedScalarNormalPairing3D_apply,
    dirichletInner3DVec_apply, surfaceGrad3D_apply, PiLp.add_apply]
  have hmass :
      (1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Xtilde_p1 j *
          ∑ k : Fin 3, (Hl (M.triVert j k) + δH (M.triVert j k)) *
            inner ℝ (unitNormal3D M Xtilde_p1 j) (ω (M.triVert j k)) =
      ((1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Xtilde_p1 j *
          ∑ k : Fin 3, Hl (M.triVert j k) *
            inner ℝ (unitNormal3D M Xtilde_p1 j) (ω (M.triVert j k))) +
      ((1 / 3 : ℝ) * ∑ j : Fin J,
        triangleArea3D M Xtilde_p1 j *
          ∑ k : Fin 3, δH (M.triVert j k) *
            inner ℝ (unitNormal3D M Xtilde_p1 j) (ω (M.triVert j k))) := by
    simp only [add_mul, Finset.sum_add_distrib, mul_add]
  have hgrad : ∀ (j : Fin J) (l : Fin 3),
      ‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
        cross3D
          ((Xl (M.triVert j 0) l + δX (M.triVert j 0) l) •
              (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
           (Xl (M.triVert j 1) l + δX (M.triVert j 1) l) •
              (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
           (Xl (M.triVert j 2) l + δX (M.triVert j 2) l) •
              (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
          (unitNormal3D M Xtilde_p1 j) =
      (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
        cross3D
          (Xl (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
           Xl (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
           Xl (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
          (unitNormal3D M Xtilde_p1 j)) +
      (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
        cross3D
          (δX (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
           δX (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
           δX (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
          (unitNormal3D M Xtilde_p1 j)) := by
    intro j l
    ext i; fin_cases i <;> simp <;> ring
  have hdir :
      ∑ j : Fin J, triangleArea3D M Xtilde_p1 j *
        ∑ l : Fin 3,
          inner ℝ
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                ((Xl (M.triVert j 0) l + δX (M.triVert j 0) l) •
                    (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 (Xl (M.triVert j 1) l + δX (M.triVert j 1) l) •
                    (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 (Xl (M.triVert j 2) l + δX (M.triVert j 2) l) •
                    (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j))
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                (ω (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 ω (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 ω (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j)) =
      (∑ j : Fin J, triangleArea3D M Xtilde_p1 j *
        ∑ l : Fin 3,
          inner ℝ
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                (Xl (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 Xl (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 Xl (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j))
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                (ω (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 ω (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 ω (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j))) +
      (∑ j : Fin J, triangleArea3D M Xtilde_p1 j *
        ∑ l : Fin 3,
          inner ℝ
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                (δX (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 δX (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 δX (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j))
            (‖orientedAreaVec3D M Xtilde_p1 j‖⁻¹ •
              cross3D
                (ω (M.triVert j 0) l • (Xtilde_p1 (M.triVert j 2) - Xtilde_p1 (M.triVert j 1)) +
                 ω (M.triVert j 1) l • (Xtilde_p1 (M.triVert j 0) - Xtilde_p1 (M.triVert j 2)) +
                 ω (M.triVert j 2) l • (Xtilde_p1 (M.triVert j 1) - Xtilde_p1 (M.triVert j 0)))
                (unitNormal3D M Xtilde_p1 j))) := by
    simp_rw [hgrad, inner_add_left, Finset.sum_add_distrib, mul_add]
    rw [Finset.sum_add_distrib]
  rw [hmass, hdir]
  exact add_sub_add_comm _ _ _ _

/-- **Volume discrepancy identity for the first Newton residual**: on a closed surface mesh `M`,
testing `residual3D₁` against the constant field `φ ≡ 2 τ` eliminates all Dirichlet terms and
reproduces the exact enclosed-volume discrepancy `V(X^{m+1,l}) - V(X^{m-1})`. -/
theorem residual3D₁_const_two_tau {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) {τ : ℝ} (hτ : τ ≠ 0)
    {Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K}
    (hnd_p1 : IsNondegenerateSurface3D M Xtilde_p1)
    (hnd_phalf : IsNondegenerateSurface3D M Xtilde_phalf)
    (hnd_mhalf : IsNondegenerateSurface3D M Xtilde_mhalf)
    (Xm1 Xm Xl : NodalMap3D K) (Hm1 Hm Hl : ScalarField3D K) :
    residual3D₁ M τ Xm1 Xm Xl Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hl (fun _ ↦ 2 * τ) =
      enclosedVolume3D M Xl - enclosedVolume3D M Xm1 := by
  have h2τ : 2 * τ ≠ 0 := mul_ne_zero two_ne_zero hτ
  simp only [residual3D₁_apply, dirichletInner3D_const_right, add_zero]
  rw [spNormal3D_def,
    massLumpedNormalPairing3D_const hnd_p1 (quadTimeDerivRight τ Xm1 Xm Xl) Xl (2 * τ),
    spNormal3D_def,
    massLumpedNormalPairing3D_const hnd_phalf (halfStepVelPlus3D τ Xm Xl)
      (halfStepGeomPlus3D Xm1 Xm Xl) (2 * τ),
    massLumpedNormalPairing3D_const_unitNormal M Xm (quadTimeDerivMid τ Xm1 Xm Xl) (2 * τ),
    spNormal3D_def,
    massLumpedNormalPairing3D_const hnd_mhalf (halfStepVelMinus3D τ Xm1 Xm)
      (halfStepGeomMinus3D Xm1 Xm Xl) (2 * τ),
    massLumpedNormalPairing3D_const_unitNormal M Xm1 (quadTimeDerivLeft τ Xm1 Xm Xl) (2 * τ)]
  have hmul :
      (7 / 90 : ℝ) * (2 * τ * volumeFluxPairing3D M (quadTimeDerivRight τ Xm1 Xm Xl) Xl) +
        (32 / 90 : ℝ) *
          (2 * τ * volumeFluxPairing3D M (halfStepVelPlus3D τ Xm Xl)
            (halfStepGeomPlus3D Xm1 Xm Xl)) +
        (12 / 90 : ℝ) * (2 * τ * volumeFluxPairing3D M (quadTimeDerivMid τ Xm1 Xm Xl) Xm) +
        (32 / 90 : ℝ) *
          (2 * τ * volumeFluxPairing3D M (halfStepVelMinus3D τ Xm1 Xm)
            (halfStepGeomMinus3D Xm1 Xm Xl)) +
        (7 / 90 : ℝ) * (2 * τ * volumeFluxPairing3D M (quadTimeDerivLeft τ Xm1 Xm Xl) Xm1) =
      (7 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 * τ) • quadTimeDerivRight τ Xm1 Xm Xl v) Xl +
        (32 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 * τ) • halfStepVelPlus3D τ Xm Xl v)
            (halfStepGeomPlus3D Xm1 Xm Xl) +
        (12 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 * τ) • quadTimeDerivMid τ Xm1 Xm Xl v) Xm +
        (32 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 * τ) • halfStepVelMinus3D τ Xm1 Xm v)
            (halfStepGeomMinus3D Xm1 Xm Xl) +
        (7 / 90 : ℝ) *
          volumeFluxPairing3D M (fun v ↦ (2 * τ) • quadTimeDerivLeft τ Xm1 Xm Xl v) Xm1 := by
    simp only [volumeFluxPairing3D_smul_left]
  rw [hmul]
  have hv_p1 :
      (fun v ↦ (2 * τ) • quadTimeDerivRight τ Xm1 Xm Xl v) =
        fun v ↦ (3 : ℝ) • Xl v - (4 : ℝ) • Xm v + Xm1 v := by
    funext v
    rw [quadTimeDerivRight_def, Pi.smul_apply, smul_inv_smul₀ h2τ]
    rfl
  have hv_phalf :
      (fun v ↦ (2 * τ) • halfStepVelPlus3D τ Xm Xl v) =
        fun v ↦ (2 : ℝ) • Xl v - (2 : ℝ) • Xm v := by
    funext v; ext i; fin_cases i <;> simp [halfStepVelPlus3D_apply] <;> field_simp [hτ]
  have hv_mid :
      (fun v ↦ (2 * τ) • quadTimeDerivMid τ Xm1 Xm Xl v) =
        fun v ↦ Xl v - Xm1 v := by
    funext v
    rw [quadTimeDerivMid_def, Pi.smul_apply, smul_inv_smul₀ h2τ]
    rfl
  have hv_mhalf :
      (fun v ↦ (2 * τ) • halfStepVelMinus3D τ Xm1 Xm v) =
        fun v ↦ (2 : ℝ) • Xm v - (2 : ℝ) • Xm1 v := by
    funext v; ext i; fin_cases i <;> simp [halfStepVelMinus3D_apply] <;> field_simp [hτ]
  have hv_m1 :
      (fun v ↦ (2 * τ) • quadTimeDerivLeft τ Xm1 Xm Xl v) =
        fun v ↦ -Xl v + (4 : ℝ) • Xm v - (3 : ℝ) • Xm1 v := by
    funext v
    rw [quadTimeDerivLeft_def, Pi.smul_apply, smul_inv_smul₀ h2τ]
    rfl
  rw [hv_p1, hv_phalf, hv_mid, hv_mhalf, hv_m1, enclosedVolume3D_sub_eq_boole hM Xm1 Xm Xl]
  ring

/-! ### Exact discrete volume conservation -/

/-- **Two-step discrete volume conservation**: any solution `(X^{m+1}, H^{m+1})` of the 3D BGN/VC
scheme on a closed surface mesh `M` with nondegenerate predicted geometries preserves the discrete
enclosed volume over two steps: `V(X^{m+1}) = V(X^{m-1})`. -/
theorem two_step_volume_conservation_3d {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) {τ : ℝ} (hτ : τ ≠ 0)
    {Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf : NodalMap3D K}
    (hnd_p1 : IsNondegenerateSurface3D M Xtilde_p1)
    (hnd_phalf : IsNondegenerateSurface3D M Xtilde_phalf)
    (hnd_mhalf : IsNondegenerateSurface3D M Xtilde_mhalf)
    {Hm1 Hm Hp1 : ScalarField3D K}
    (hstep : IsBgnVcStep3D M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1) :
    enclosedVolume3D M Xp1 = enclosedVolume3D M Xm1 := by
  have hres :
      residual3D₁ M τ Xm1 Xm Xp1 Xtilde_p1 Xtilde_phalf Xtilde_mhalf Hm1 Hm Hp1
        (fun _ ↦ 2 * τ) = 0 :=
    hstep.1 (fun _ ↦ 2 * τ)
  rw [residual3D₁_const_two_tau hM hτ hnd_p1 hnd_phalf hnd_mhalf Xm1 Xm Xp1 Hm1 Hm Hp1] at hres
  exact sub_eq_zero.mp hres

/-- **All-time exact discrete volume conservation**: if the first step satisfies `V(X^1) = V(X^0)`
and every subsequent step solves the 3D BGN/VC scheme with nondegenerate predictors, then
`V(X^m) = V(X^0)` for every `m : ℕ`. -/
theorem exact_volume_conservation_3d {K J : ℕ} {M : SurfaceMesh3D K J}
    (hM : IsClosedSurfaceMesh M) {τ : ℝ} (hτ : τ ≠ 0)
    (X : ℕ → NodalMap3D K) (H : ℕ → ScalarField3D K)
    (XtildeFull XtildeHalf : ℕ → NodalMap3D K)
    (h1 : enclosedVolume3D M (X 1) = enclosedVolume3D M (X 0))
    (hnd_full : ∀ m : ℕ, 1 ≤ m → IsNondegenerateSurface3D M (XtildeFull (m + 1)))
    (hnd_phalf : ∀ m : ℕ, 1 ≤ m → IsNondegenerateSurface3D M (XtildeHalf (m + 1)))
    (hnd_mhalf : ∀ m : ℕ, 1 ≤ m → IsNondegenerateSurface3D M (XtildeHalf m))
    (hsteps : ∀ m : ℕ, 1 ≤ m →
      IsBgnVcStep3D M τ (X (m - 1)) (X m) (X (m + 1))
        (XtildeFull (m + 1)) (XtildeHalf (m + 1)) (XtildeHalf m)
        (H (m - 1)) (H m) (H (m + 1))) :
    ∀ m : ℕ, enclosedVolume3D M (X m) = enclosedVolume3D M (X 0) := by
  intro m
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    rcases m with _ | _ | k
    · rfl
    · exact h1
    · have hk1 : 1 ≤ k + 1 := Nat.le_add_left 1 k
      have htwo := two_step_volume_conservation_3d hM hτ
        (hnd_full (k + 1) hk1) (hnd_phalf (k + 1) hk1) (hnd_mhalf (k + 1) hk1)
        (hsteps (k + 1) hk1)
      have hsub : k + 1 - 1 = k := Nat.add_sub_cancel k 1
      have hadd : k + 1 + 1 = k + 2 := rfl
      rw [hsub, hadd] at htwo
      exact htwo.trans (ih k (by omega))

/-! ### Non-vacuity witnesses -/

private lemma quadTimeDerivLeft_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Z : E) :
    quadTimeDerivLeft τ Z Z Z = 0 := by
  rw [quadTimeDerivLeft_def]
  have h : -Z + (4 : ℝ) • Z - (3 : ℝ) • Z = 0 := by module
  rw [h, smul_zero]

private lemma quadTimeDerivMid_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Z : E) :
    quadTimeDerivMid τ Z Z Z = 0 := by
  rw [quadTimeDerivMid_def, sub_self, smul_zero]

private lemma quadTimeDerivRight_self {E : Type*} [AddCommGroup E] [Module ℝ E]
    (τ : ℝ) (Z : E) :
    quadTimeDerivRight τ Z Z Z = 0 := by
  rw [quadTimeDerivRight_def]
  have h : (3 : ℝ) • Z - (4 : ℝ) • Z + Z = 0 := by module
  rw [h, smul_zero]

/-- On the closed nondegenerate regular octahedron `(octahedronMesh, octahedronMap)` with zero
mean curvature, the first BGN/VC residual `residual3D₁` vanishes identically for every stationary
step and every test function `φ`. -/
theorem residual3D₁_octahedron_zero (τ : ℝ) (φ : ScalarField3D 6) :
    residual3D₁ octahedronMesh τ
      octahedronMap octahedronMap octahedronMap
      octahedronMap octahedronMap octahedronMap
      0 0 0 φ = 0 := by
  simp only [residual3D₁_apply]
  have h2 : halfStepVelPlus3D τ octahedronMap octahedronMap = 0 := by
    funext v; simp
  have h4 : halfStepVelMinus3D τ octahedronMap octahedronMap = 0 := by
    funext v; simp
  have h0 : dirichletInner3D octahedronMesh octahedronMap (0 : ScalarField3D 6) φ = 0 :=
    dirichletInner3D_const_left octahedronMesh octahedronMap 0 φ
  have havg : (fun v : Fin 6 ↦ (1 / 2 : ℝ) * ((0 : ScalarField3D 6) v + (0 : ScalarField3D 6) v)) =
      fun _ ↦ 0 := by
    funext v; simp
  simp only [quadTimeDerivRight_self, h2, quadTimeDerivMid_self, h4, quadTimeDerivLeft_self, havg,
    massLumpedNormalPairing3D_zero_left, dirichletInner3D_const_left, h0]
  ring

/-- Combinatorial mesh of a regular tetrahedron with 4 vertices and 4 outward-oriented faces. -/
@[expose]
def tetrahedronMesh : SurfaceMesh3D 4 4 where
  triVert := ![![0, 1, 2], ![0, 3, 1], ![0, 2, 3], ![1, 3, 2]]

/-- Standard embedding of the 4 vertices `(1, 1, 1)`, `(1, -1, -1)`, `(-1, 1, -1)`, `(-1, -1, 1)`
of the regular tetrahedron into `ℝ³`. -/
@[expose]
noncomputable def tetrahedronMap : NodalMap3D 4 := fun v ↦
  (EuclideanSpace.equiv (Fin 3) ℝ).symm
    (![![1, 1, 1], ![1, -1, -1], ![-1, 1, -1], ![-1, -1, 1]] v)

/-- Constant discrete mean curvature `H_tet ≡ 2 √3` of `(tetrahedronMesh, tetrahedronMap)`. -/
@[expose]
noncomputable def tetrahedronMeanCurvature : ScalarField3D 4 :=
  fun _ ↦ 2 * Real.sqrt 3

/-- Definitional unfolding of `tetrahedronMeanCurvature`. -/
theorem tetrahedronMeanCurvature_def :
    tetrahedronMeanCurvature = fun _ ↦ 2 * Real.sqrt 3 :=
  rfl

/-- Pointwise evaluation of `tetrahedronMeanCurvature`. -/
@[simp]
theorem tetrahedronMeanCurvature_apply (v : Fin 4) :
    tetrahedronMeanCurvature v = 2 * Real.sqrt 3 :=
  rfl

/-- The regular tetrahedron triangulation `tetrahedronMesh` is a closed surface mesh. -/
theorem isClosedSurfaceMesh_tetrahedron : IsClosedSurfaceMesh tetrahedronMesh := by
  intro ⟨a, b⟩
  fin_cases a <;> fin_cases b <;> decide

/-- All 4 triangular faces of `(tetrahedronMesh, tetrahedronMap)` are nondegenerate. -/
theorem isNondegenerateSurface3D_tetrahedron :
    IsNondegenerateSurface3D tetrahedronMesh tetrahedronMap := by
  intro j h
  have h0 := congrArg (fun x : Vec3 ↦ x 0) h
  fin_cases j <;>
    simp [orientedAreaVec3D_apply, tetrahedronMesh, tetrahedronMap,
      Matrix.cons_val_zero, Matrix.cons_val_one] at h0 <;>
    norm_num at h0

private lemma norm_orientedAreaVec3D_tetrahedron (j : Fin 4) :
    ‖orientedAreaVec3D tetrahedronMesh tetrahedronMap j‖ = 4 * Real.sqrt 3 := by
  rw [EuclideanSpace.norm_eq]
  have hsum : ∑ i : Fin 3, ‖orientedAreaVec3D tetrahedronMesh tetrahedronMap j i‖ ^ 2 = 48 := by
    fin_cases j <;>
      simp [Fin.sum_univ_three, orientedAreaVec3D_apply, tetrahedronMesh, tetrahedronMap,
        Matrix.cons_val_zero, Matrix.cons_val_one] <;>
      norm_num
  rw [hsum]
  have h48 : (48 : ℝ) = 4 ^ 2 * 3 := by norm_num
  rw [h48, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]

private lemma tetrahedron_verts :
    tetrahedronMap 0 0 = 1 ∧ tetrahedronMap 0 1 = 1 ∧ tetrahedronMap 0 2 = 1 ∧
    tetrahedronMap 1 0 = 1 ∧ tetrahedronMap 1 1 = -1 ∧ tetrahedronMap 1 2 = -1 ∧
    tetrahedronMap 2 0 = -1 ∧ tetrahedronMap 2 1 = 1 ∧ tetrahedronMap 2 2 = -1 ∧
    tetrahedronMap 3 0 = -1 ∧ tetrahedronMap 3 1 = -1 ∧ tetrahedronMap 3 2 = 1 := by
  refine ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

private lemma tetrahedron_faces :
    (tetrahedronMesh.triVert 0 0 = 0 ∧ tetrahedronMesh.triVert 0 1 = 1 ∧
      tetrahedronMesh.triVert 0 2 = 2) ∧
    (tetrahedronMesh.triVert 1 0 = 0 ∧ tetrahedronMesh.triVert 1 1 = 3 ∧
      tetrahedronMesh.triVert 1 2 = 1) ∧
    (tetrahedronMesh.triVert 2 0 = 0 ∧ tetrahedronMesh.triVert 2 1 = 2 ∧
      tetrahedronMesh.triVert 2 2 = 3) ∧
    (tetrahedronMesh.triVert 3 0 = 1 ∧ tetrahedronMesh.triVert 3 1 = 3 ∧
      tetrahedronMesh.triVert 3 2 = 2) := by
  decide

private lemma tetrahedron_meanCurvature_balance (ω : NodalMap3D 4) :
    massLumpedScalarNormalPairing3D tetrahedronMesh tetrahedronMap tetrahedronMeanCurvature
        (unitNormal3D tetrahedronMesh tetrahedronMap) ω -
      dirichletInner3DVec tetrahedronMesh tetrahedronMap tetrahedronMap ω = 0 := by
  have hsq : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)
  have hne : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hsq4 : Real.sqrt 3 ^ 4 = 9 := by
    linear_combination (Real.sqrt 3 ^ 2 + 3) * hsq
  obtain ⟨hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22, hv30, hv31, hv32⟩ :=
    tetrahedron_verts
  obtain ⟨⟨hf00, hf01, hf02⟩, ⟨hf10, hf11, hf12⟩, ⟨hf20, hf21, hf22⟩, ⟨hf30, hf31, hf32⟩⟩ :=
    tetrahedron_faces
  let faceTerm : Fin 4 → ℝ := fun j ↦
    (1 / 3 : ℝ) * triangleArea3D tetrahedronMesh tetrahedronMap j *
        ∑ k : Fin 3, tetrahedronMeanCurvature (tetrahedronMesh.triVert j k) *
          inner ℝ (unitNormal3D tetrahedronMesh tetrahedronMap j)
            (ω (tetrahedronMesh.triVert j k)) -
      triangleArea3D tetrahedronMesh tetrahedronMap j *
        ∑ l : Fin 3,
          inner ℝ
            (surfaceGrad3D tetrahedronMesh tetrahedronMap (fun v ↦ tetrahedronMap v l) j)
            (surfaceGrad3D tetrahedronMesh tetrahedronMap (fun v ↦ ω v l) j)
  have hf0 : faceTerm 0 =
      Real.sqrt 3 * (ω 0 0 + ω 0 1 - 2 * ω 0 2 +
        ω 1 0 + 2 * ω 1 1 - ω 1 2 + 2 * ω 2 0 + ω 2 1 - ω 2 2) := by
    dsimp only [faceTerm]
    simp only [triangleArea3D_apply, unitNormal3D_apply, surfaceGrad3D_apply,
      tetrahedronMeanCurvature_apply, norm_orientedAreaVec3D_tetrahedron]
    simp only [Fin.sum_univ_three, inner_vec3_eq, orientedAreaVec3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      cross3D_smul_right, smul_smul, inner_smul_left, RCLike.conj_to_real, mul_inv,
      hf00, hf01, hf02]
    simp only [hv00, hv01, hv02, hv10, hv11, hv12, hv20, hv21, hv22]
    field_simp [hne]
    rw [hsq4]
    ring
  have hf1 : faceTerm 1 =
      Real.sqrt 3 * (ω 0 0 - 2 * ω 0 1 + ω 0 2 +
        2 * ω 3 0 - ω 3 1 + ω 3 2 + ω 1 0 - ω 1 1 + 2 * ω 1 2) := by
    dsimp only [faceTerm]
    simp only [triangleArea3D_apply, unitNormal3D_apply, surfaceGrad3D_apply,
      tetrahedronMeanCurvature_apply, norm_orientedAreaVec3D_tetrahedron]
    simp only [Fin.sum_univ_three, inner_vec3_eq, orientedAreaVec3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      cross3D_smul_right, smul_smul, inner_smul_left, RCLike.conj_to_real, mul_inv,
      hf10, hf11, hf12]
    simp only [hv00, hv01, hv02, hv30, hv31, hv32, hv10, hv11, hv12]
    field_simp [hne]
    rw [hsq4]
    ring
  have hf2 : faceTerm 2 =
      Real.sqrt 3 * (-2 * ω 0 0 + ω 0 1 + ω 0 2 -
        ω 2 0 + ω 2 1 + 2 * ω 2 2 - ω 3 0 + 2 * ω 3 1 + ω 3 2) := by
    dsimp only [faceTerm]
    simp only [triangleArea3D_apply, unitNormal3D_apply, surfaceGrad3D_apply,
      tetrahedronMeanCurvature_apply, norm_orientedAreaVec3D_tetrahedron]
    simp only [Fin.sum_univ_three, inner_vec3_eq, orientedAreaVec3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      cross3D_smul_right, smul_smul, inner_smul_left, RCLike.conj_to_real, mul_inv,
      hf20, hf21, hf22]
    simp only [hv00, hv01, hv02, hv20, hv21, hv22, hv30, hv31, hv32]
    field_simp [hne]
    rw [hsq4]
    ring
  have hf3 : faceTerm 3 =
      Real.sqrt 3 * (-2 * ω 1 0 - ω 1 1 - ω 1 2 -
        ω 3 0 - ω 3 1 - 2 * ω 3 2 - ω 2 0 - 2 * ω 2 1 - ω 2 2) := by
    dsimp only [faceTerm]
    simp only [triangleArea3D_apply, unitNormal3D_apply, surfaceGrad3D_apply,
      tetrahedronMeanCurvature_apply, norm_orientedAreaVec3D_tetrahedron]
    simp only [Fin.sum_univ_three, inner_vec3_eq, orientedAreaVec3D_apply,
      cross3D_apply_zero, cross3D_apply_one, cross3D_apply_two,
      PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
      cross3D_smul_right, smul_smul, inner_smul_left, RCLike.conj_to_real, mul_inv,
      hf30, hf31, hf32]
    simp only [hv10, hv11, hv12, hv30, hv31, hv32, hv20, hv21, hv22]
    field_simp [hne]
    rw [hsq4]
    ring
  have hsum_eq :
      massLumpedScalarNormalPairing3D tetrahedronMesh tetrahedronMap tetrahedronMeanCurvature
          (unitNormal3D tetrahedronMesh tetrahedronMap) ω -
        dirichletInner3DVec tetrahedronMesh tetrahedronMap tetrahedronMap ω =
      ∑ j : Fin 4, faceTerm j := by
    simp only [massLumpedScalarNormalPairing3D_apply, dirichletInner3DVec_apply, faceTerm]
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun j _ ↦ by ring
  rw [hsum_eq, Fin.sum_univ_four, hf0, hf1, hf2, hf3]
  ring

/-- The stationary regular tetrahedron `(tetrahedronMesh, tetrahedronMap)` with constant discrete
mean curvature `tetrahedronMeanCurvature` satisfies the BGN1 predictor equations
`IsBgn1Predictor3D` for every time step `dt`. -/
theorem isBgn1Predictor3D_tetrahedron (dt : ℝ) :
    IsBgn1Predictor3D tetrahedronMesh dt tetrahedronMap tetrahedronMap
      tetrahedronMeanCurvature := by
  refine ⟨fun φ ↦ ?_, fun ω ↦ tetrahedron_meanCurvature_balance ω⟩
  have hvel : (fun v ↦ dt⁻¹ • (tetrahedronMap v - tetrahedronMap v)) = (0 : NodalMap3D 4) := by
    funext v; simp
  rw [hvel, massLumpedNormalPairing3D_zero_left, tetrahedronMeanCurvature_def,
    dirichletInner3D_const_left, add_zero]

/-- **Non-vacuity witness for the 3D BGN/VC scheme**: on the closed nondegenerate regular
tetrahedron `(tetrahedronMesh, tetrahedronMap)` with constant discrete mean curvature
`tetrahedronMeanCurvature`, `IsBgnVcStep3D` holds for every time step `τ : ℝ`. -/
theorem isBgnVcStep3D_tetrahedron (τ : ℝ) :
    IsBgnVcStep3D tetrahedronMesh τ
      tetrahedronMap tetrahedronMap tetrahedronMap
      tetrahedronMap tetrahedronMap tetrahedronMap
      tetrahedronMeanCurvature tetrahedronMeanCurvature tetrahedronMeanCurvature := by
  refine ⟨fun φ ↦ ?_, fun ω ↦ tetrahedron_meanCurvature_balance ω⟩
  have h2 : halfStepVelPlus3D τ tetrahedronMap tetrahedronMap = 0 := by
    funext v; simp
  have h4 : halfStepVelMinus3D τ tetrahedronMap tetrahedronMap = 0 := by
    funext v; simp
  simp only [quadTimeDerivRight_self, h2, quadTimeDerivMid_self, h4, quadTimeDerivLeft_self,
    massLumpedNormalPairing3D_zero_left, tetrahedronMeanCurvature_def, dirichletInner3D_const_left]
  ring

/-- At the stationary tetrahedron equilibrium, the zero increment `(0, 0)` solves the 3D Newton
linearization `IsNewtonStep3D` for every time step `τ : ℝ`. -/
theorem isNewtonStep3D_tetrahedron_zero (τ : ℝ) :
    IsNewtonStep3D tetrahedronMesh τ
      tetrahedronMap tetrahedronMap tetrahedronMap
      tetrahedronMap tetrahedronMap tetrahedronMap
      tetrahedronMeanCurvature tetrahedronMeanCurvature tetrahedronMeanCurvature
      0 0 := by
  have hstep := isBgnVcStep3D_tetrahedron τ
  rw [isBgnVcStep3D_iff_residual] at hstep
  refine ⟨fun φ ↦ ?_, fun ω ↦ ?_⟩
  · rw [hstep.1 φ, neg_zero]
    simp [newtonJacobian3D₁_apply, dirichletInner3D_apply, surfaceGrad3D_apply, cross3D_def,
      massLumpedNormalPairing3D_apply, spNormalDerivPlus3D_apply, spNormalDerivPHalf3D_apply,
      spNormalDerivMHalf3D_apply]
  · rw [hstep.2 ω, neg_zero]
    simp [newtonJacobian3D₂_apply, dirichletInner3DVec_apply, surfaceGrad3D_apply, cross3D_def]

end Papers.arxiv_2606_29195
