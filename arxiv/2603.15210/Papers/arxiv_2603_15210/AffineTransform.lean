module

public import PaperLib.Geometry.SmoothBoundary.Basic
public import PaperLib.Analysis.CalculusOfVariations.ShapeDerivative
public import PaperLib.Analysis.Electromagnetism.Basic

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Affine Meta-Atom Transformations, Boundary Geometric Weights, and Rounded-Rectangle Geometry

This module formalizes the planar affine meta-atom transformations, boundary unit tangents and
geometric shape-gradient weights, and the rounded-rectangle benchmark geometry for metasurface
inverse design (`Main_ArXiv.tex`).

## Main declarations

* **5-parameter affine meta-atom family**: `Papers.arxiv_2603_15210.AffineAtomParams`,
  `Papers.arxiv_2603_15210.AffineAtomParams.identity`,
  `Papers.arxiv_2603_15210.affineAtomParamsEquiv`,
  `Papers.arxiv_2603_15210.AffineAtomParams.updateParam`,
  `Papers.arxiv_2603_15210.rotClockMatrix`,
  `Papers.arxiv_2603_15210.det_rotClockMatrix`, `Papers.arxiv_2603_15210.scaleDiagMatrix`,
  `Papers.arxiv_2603_15210.det_scaleDiagMatrix`,
  `Papers.arxiv_2603_15210.affineAtomLinearMatrix`,
  `Papers.arxiv_2603_15210.det_affineAtomLinearMatrix`, `Papers.arxiv_2603_15210.affineAtomMap`,
  `Papers.arxiv_2603_15210.affineAtomLinearEquiv`, `Papers.arxiv_2603_15210.affineAtomEquiv`.
* **Rotation, directional expansion, and rigid translation specializations**:
  `Papers.arxiv_2603_15210.rotAtomMap`, `Papers.arxiv_2603_15210.rotVelocityVec`,
  `Papers.arxiv_2603_15210.hasDerivAt_rotAtomMap`,
  `Papers.arxiv_2603_15210.contDiff_uncurry_rotAtomMap`,
  `Papers.arxiv_2603_15210.dirExpansionMatrix`, `Papers.arxiv_2603_15210.dirExpansionMap`,
  `Papers.arxiv_2603_15210.det_dirExpansionMatrix`,
  `Papers.arxiv_2603_15210.det_dirExpansionMatrix_of_norm_eq_one`,
  `Papers.arxiv_2603_15210.dirExpansionVelocityVec`,
  `Papers.arxiv_2603_15210.hasDerivAt_dirExpansionMap`,
  `Papers.arxiv_2603_15210.contDiff_uncurry_dirExpansionMap`,
  `Papers.arxiv_2603_15210.dirTranslationMap`,
  `Papers.arxiv_2603_15210.dirTranslationVelocityVec`,
  `Papers.arxiv_2603_15210.hasDerivAt_dirTranslationMap`,
  `Papers.arxiv_2603_15210.contDiff_uncurry_dirTranslationMap`.
* **Boundary unit tangent, geometric weights, and Eulerian 5-parameter deformations**:
  `Papers.arxiv_2603_15210.boundaryCCWUnitTangent`, `Papers.arxiv_2603_15210.embedPlanarVec3R`,
  `Papers.arxiv_2603_15210.crossProduct_stdBasisR_two_boundaryOutwardUnitNormal`,
  `Papers.arxiv_2603_15210.crossProduct_embedPlanarVec3R_stdBasisR_two`,
  `Papers.arxiv_2603_15210.embedPlanarVec3R_add_smul_rotVelocityVec_ne_sub_crossProduct`,
  `Papers.arxiv_2603_15210.rotBoundaryWeight`,
  `Papers.arxiv_2603_15210.expansionBoundaryWeight`,
  `Papers.arxiv_2603_15210.translationBoundaryWeight`,
  `Papers.arxiv_2603_15210.inner_rotVelocityVec_boundaryOutwardUnitNormal`,
  `Papers.arxiv_2603_15210.inner_dirExpansionVelocityVec_boundaryOutwardUnitNormal`,
  `Papers.arxiv_2603_15210.inner_dirTranslationVelocityVec_boundaryOutwardUnitNormal`,
  `Papers.arxiv_2603_15210.affineParamDeformation`,
  `Papers.arxiv_2603_15210.affineParamVelocity`,
  `Papers.arxiv_2603_15210.hasDerivAt_affineParamDeformation`,
  `Papers.arxiv_2603_15210.contDiff_affineParamVelocity`,
  `Papers.arxiv_2603_15210.contDiff_uncurry_affineParamDeformation`.
* **Rounded-rectangle meta-atom geometry and corner fillet tangency**:
  `Papers.arxiv_2603_15210.roundedRectCore`, `Papers.arxiv_2603_15210.roundedRectDomain`,
  `Papers.arxiv_2603_15210.isCompact_roundedRectDomain`,
  `Papers.arxiv_2603_15210.convex_roundedRectDomain`,
  `Papers.arxiv_2603_15210.nonempty_interior_roundedRectDomain`,
  `Papers.arxiv_2603_15210.roundedRectDomain_subset_box`,
  `Papers.arxiv_2603_15210.IsTangentToHorizontalLine`,
  `Papers.arxiv_2603_15210.IsTangentToVerticalLine`,
  `Papers.arxiv_2603_15210.topRightFilletCenter`,
  `Papers.arxiv_2603_15210.paperStatedFilletCenter`,
  `Papers.arxiv_2603_15210.topRightFilletCenter_tangent_top_and_right`,
  `Papers.arxiv_2603_15210.not_isTangentToHorizontalLine_paperStatedFilletCenter_benchmark`,
  `Papers.arxiv_2603_15210.exists_two_intersections_paperStatedFilletCenter_benchmark`.

## Source correspondence

* `Main_ArXiv.tex`:
  - Section 2 (lines 168–184): 5-parameter affine mapping (`AffineAtomParams`,
    `affineAtomLinearMatrix`, `affineAtomMap`, `affineAtomEquiv`).
  - Section 3.2.1: clockwise rotation mapping,
    infinitesimal velocity `rotVelocityVec`, and boundary weight `rotBoundaryWeight`.
  - Section 3.2.2:
    anisotropic directional expansion `dirExpansionMap`, matrix `dirExpansionMatrix`, Jacobian
    determinant `det_dirExpansionMatrix_of_norm_eq_one`, and boundary weight
    `expansionBoundaryWeight`.
  - Section 3.2.3: rigid directional translation
    `dirTranslationMap` and boundary weight `translationBoundaryWeight`.
  - Section 4.1 (`\label{sec_geo_sim}`, line 555): rounded-rectangle scatterer geometry
    (`roundedRectCore`, `roundedRectDomain`, `topRightFilletCenter`).
  - Section 4.2 (`\label{eqn_en}`, line 574): counterclockwise boundary unit tangent
    `boundaryCCWUnitTangent` satisfying $\hat{\mathbf{i}}_z \times \hat{\mathbf{i}}_n =
    \hat{\mathbf{i}}_t$.

## Formalization Notes

* **Sign discrepancy in `\label{eqn_rot_1}`**: for $\mathbf{r} = [x, y]^{\mathsf{T}}$
  and $\hat{\mathbf{i}}_z = [0, 0, 1]^{\mathsf{T}}$, the three-dimensional cross product equals
  $\mathbf{r} \times \hat{\mathbf{i}}_z = [y, -x, 0]^{\mathsf{T}}$, so the first-order expansion
  $\mathbf{x} + \phi [y, -x]^{\mathsf{T}}$ equals $\mathbf{x} + \phi (\mathbf{r} \times
  \hat{\mathbf{i}}_z)$ rather than $\mathbf{x} - \phi (\mathbf{r} \times \hat{\mathbf{i}}_z)$
  (`embedPlanarVec3R_add_smul_rotVelocityVec_eq_add_crossProduct`,
  `embedPlanarVec3R_add_smul_rotVelocityVec_ne_sub_crossProduct`).
* **Top-right corner fillet center statement discrepancy (`\label{sec_geo_sim}`, line 555)**: for a
  rectangle $[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$ of width $L_x$ and height $L_y$ centered at
  the origin, the circle of radius $R > 0$ tangent to both $x = L_x/2$ and $y = L_y/2$ inside the
  rectangle has center $(L_x/2 - R, L_y/2 - R)$ (`topRightFilletCenter_tangent_top_and_right`).
  At the benchmark dimensions $L_x = 660$, $L_y = 200$, $R = L_x/8 = 82.5$, the stated center
  $(L_x/2 - R, L_y - R) = (247.5, 117.5)$ has vertical distance $|117.5 - 100| = 17.5 < 82.5$ to
  $y = L_y/2$, so its circle of radius $R$ is not tangent to $y = L_y/2$ and intersects that line
  in two distinct points (`not_isTangentToHorizontalLine_paperStatedFilletCenter_benchmark`,
  `exists_two_intersections_paperStatedFilletCenter_benchmark`).
-/

@[expose] public section

noncomputable section

open Filter Metric MeasureTheory Set Topology
open scoped ContDiff InnerProductSpace Matrix Pointwise

namespace Papers.arxiv_2603_15210

open Electromagnetism

/-! ### 1. Five-Parameter Affine Meta-Atom Transformations -/

section AffineAtomParams

/-- Five real geometric parameters $\mathbf{p} = [\theta, \lambda_x, \lambda_y, c_0, c_1]$
describing the orientation, principal-axis scaling factors, and center coordinates of a planar
meta-atom. -/
@[ext]
structure AffineAtomParams where
  /-- Clockwise rotation angle $\theta \in \mathbb{R}$. -/
  theta : ℝ
  /-- Scaling factor $\lambda_x \in \mathbb{R}$ along the first reference axis. -/
  scaleX : ℝ
  /-- Scaling factor $\lambda_y \in \mathbb{R}$ along the second reference axis. -/
  scaleY : ℝ
  /-- Translation vector (centroid coordinates) $\mathbf{c} = (x_c, y_c) \in \mathbb{R}^2$. -/
  center : EuclideanSpace ℝ (Fin 2)

/-- Identity parameter configuration $\theta = 0$, $\lambda_x = 1$, $\lambda_y = 1$,
$\mathbf{c} = 0$, inducing the identity map on $\mathbb{R}^2$. -/
def AffineAtomParams.identity : AffineAtomParams := ⟨0, 1, 1, 0⟩

lemma AffineAtomParams.identity_def : AffineAtomParams.identity = ⟨0, 1, 1, 0⟩ := rfl
@[simp, grind =] lemma AffineAtomParams.identity_theta : AffineAtomParams.identity.theta = 0 := rfl
@[simp, grind =] lemma AffineAtomParams.identity_scaleX :
    AffineAtomParams.identity.scaleX = 1 := rfl
@[simp, grind =] lemma AffineAtomParams.identity_scaleY :
    AffineAtomParams.identity.scaleY = 1 := rfl
@[simp, grind =] lemma AffineAtomParams.identity_center :
    AffineAtomParams.identity.center = 0 := rfl

/-- Default `AffineAtomParams` instance given by `AffineAtomParams.identity`. -/
instance instInhabitedAffineAtomParams : Inhabited AffineAtomParams :=
  ⟨AffineAtomParams.identity⟩

/-- Coordinate bijection identifying `AffineAtomParams` with parameter vectors
$\mathbf{p} = [\theta, \lambda_x, \lambda_y, c_0, c_1] \in \mathbb{R}^5$. -/
def affineAtomParamsEquiv : AffineAtomParams ≃ (Fin 5 → ℝ) where
  toFun p := ![p.theta, p.scaleX, p.scaleY, p.center 0, p.center 1]
  invFun v := ⟨v 0, v 1, v 2, WithLp.toLp 2 ![v 3, v 4]⟩
  left_inv p := by
    refine AffineAtomParams.ext rfl rfl rfl ?_
    ext i; fin_cases i <;> rfl
  right_inv v := by ext i; fin_cases i <;> rfl

lemma affineAtomParamsEquiv_apply (p : AffineAtomParams) :
    affineAtomParamsEquiv p = ![p.theta, p.scaleX, p.scaleY, p.center 0, p.center 1] := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_apply_zero (p : AffineAtomParams) :
    affineAtomParamsEquiv p 0 = p.theta := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_apply_one (p : AffineAtomParams) :
    affineAtomParamsEquiv p 1 = p.scaleX := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_apply_two (p : AffineAtomParams) :
    affineAtomParamsEquiv p 2 = p.scaleY := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_apply_three (p : AffineAtomParams) :
    affineAtomParamsEquiv p 3 = p.center 0 := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_apply_four (p : AffineAtomParams) :
    affineAtomParamsEquiv p 4 = p.center 1 := rfl

@[simp, grind =] lemma affineAtomParamsEquiv_symm_theta (v : Fin 5 → ℝ) :
    (affineAtomParamsEquiv.symm v).theta = v 0 := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_symm_scaleX (v : Fin 5 → ℝ) :
    (affineAtomParamsEquiv.symm v).scaleX = v 1 := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_symm_scaleY (v : Fin 5 → ℝ) :
    (affineAtomParamsEquiv.symm v).scaleY = v 2 := rfl
@[simp, grind =] lemma affineAtomParamsEquiv_symm_center (v : Fin 5 → ℝ) :
    (affineAtomParamsEquiv.symm v).center = WithLp.toLp 2 ![v 3, v 4] := rfl

/-- Perturbation of the $j$-th scalar design parameter of `p` by $\delta \in \mathbb{R}$,
corresponding to $\mathbf{p} + \delta \mathbf{e}_j$. -/
def AffineAtomParams.updateParam (p : AffineAtomParams) (j : Fin 5) (δ : ℝ) :
    AffineAtomParams :=
  affineAtomParamsEquiv.symm (affineAtomParamsEquiv p + Pi.single j δ)

lemma AffineAtomParams.updateParam_def (p : AffineAtomParams) (j : Fin 5) (δ : ℝ) :
    p.updateParam j δ = affineAtomParamsEquiv.symm (affineAtomParamsEquiv p + Pi.single j δ) := rfl

@[simp, grind =] theorem affineAtomParamsEquiv_updateParam (p : AffineAtomParams) (j : Fin 5)
    (δ : ℝ) :
    affineAtomParamsEquiv (p.updateParam j δ) = affineAtomParamsEquiv p + Pi.single j δ :=
  affineAtomParamsEquiv.apply_symm_apply _

@[simp, grind =] theorem AffineAtomParams.updateParam_zero (p : AffineAtomParams) (j : Fin 5) :
    p.updateParam j 0 = p := by
  rw [updateParam_def, Pi.single_zero, add_zero, Equiv.symm_apply_apply]

/-- Additivity of parameter updates along the same coordinate index `j`. -/
theorem AffineAtomParams.updateParam_add (p : AffineAtomParams) (j : Fin 5) (δ₁ δ₂ : ℝ) :
    (p.updateParam j δ₁).updateParam j δ₂ = p.updateParam j (δ₁ + δ₂) := by
  apply affineAtomParamsEquiv.injective
  simp [Pi.single_add, add_assoc]

@[simp, grind =] lemma AffineAtomParams.updateParam_zero_idx (p : AffineAtomParams) (δ : ℝ) :
    p.updateParam 0 δ = ⟨p.theta + δ, p.scaleX, p.scaleY, p.center⟩ :=
  AffineAtomParams.ext (by simp [updateParam_def]) (by simp [updateParam_def])
    (by simp [updateParam_def]) (by ext i; fin_cases i <;> simp [updateParam_def])
@[simp, grind =] lemma AffineAtomParams.updateParam_one_idx (p : AffineAtomParams) (δ : ℝ) :
    p.updateParam 1 δ = ⟨p.theta, p.scaleX + δ, p.scaleY, p.center⟩ :=
  AffineAtomParams.ext (by simp [updateParam_def]) (by simp [updateParam_def])
    (by simp [updateParam_def]) (by ext i; fin_cases i <;> simp [updateParam_def])
@[simp, grind =] lemma AffineAtomParams.updateParam_two_idx (p : AffineAtomParams) (δ : ℝ) :
    p.updateParam 2 δ = ⟨p.theta, p.scaleX, p.scaleY + δ, p.center⟩ :=
  AffineAtomParams.ext (by simp [updateParam_def]) (by simp [updateParam_def])
    (by simp [updateParam_def]) (by ext i; fin_cases i <;> simp [updateParam_def])
@[simp, grind =] lemma AffineAtomParams.updateParam_three_idx (p : AffineAtomParams) (δ : ℝ) :
    p.updateParam 3 δ =
      ⟨p.theta, p.scaleX, p.scaleY, p.center + δ • EuclideanSpace.single (0 : Fin 2) 1⟩ :=
  AffineAtomParams.ext (by simp [updateParam_def]) (by simp [updateParam_def])
    (by simp [updateParam_def]) (by ext i; fin_cases i <;> simp [updateParam_def])
@[simp, grind =] lemma AffineAtomParams.updateParam_four_idx (p : AffineAtomParams) (δ : ℝ) :
    p.updateParam 4 δ =
      ⟨p.theta, p.scaleX, p.scaleY, p.center + δ • EuclideanSpace.single (1 : Fin 2) 1⟩ :=
  AffineAtomParams.ext (by simp [updateParam_def]) (by simp [updateParam_def])
    (by simp [updateParam_def]) (by ext i; fin_cases i <;> simp [updateParam_def])

end AffineAtomParams

/-! ### 2. Clockwise Rotation, Diagonal Scaling, and Full Affine Mapping -/

section AffineMatricesAndMaps

/-- Clockwise planar rotation matrix
$\begin{bmatrix} \cos\theta & \sin\theta \\ -\sin\theta & \cos\theta \end{bmatrix}$. -/
def rotClockMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => Real.cos θ
    | 0, 1 => Real.sin θ
    | 1, 0 => -Real.sin θ
    | 1, 1 => Real.cos θ

lemma rotClockMatrix_def (θ : ℝ) :
    rotClockMatrix θ = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => Real.cos θ
      | 0, 1 => Real.sin θ
      | 1, 0 => -Real.sin θ
      | 1, 1 => Real.cos θ := rfl

@[simp, grind =] lemma rotClockMatrix_zero_zero (θ : ℝ) : rotClockMatrix θ 0 0 = Real.cos θ := rfl
@[simp, grind =] lemma rotClockMatrix_zero_one (θ : ℝ) : rotClockMatrix θ 0 1 = Real.sin θ := rfl
@[simp, grind =] lemma rotClockMatrix_one_zero (θ : ℝ) : rotClockMatrix θ 1 0 = -Real.sin θ := rfl
@[simp, grind =] lemma rotClockMatrix_one_one (θ : ℝ) : rotClockMatrix θ 1 1 = Real.cos θ := rfl

/-- The determinant of `rotClockMatrix θ` equals $1$ for every $\theta \in \mathbb{R}$. -/
@[simp, grind =] theorem det_rotClockMatrix (θ : ℝ) : (rotClockMatrix θ).det = 1 := by
  rw [Matrix.det_fin_two]
  simp only [rotClockMatrix_zero_zero, rotClockMatrix_one_one, rotClockMatrix_zero_one,
    rotClockMatrix_one_zero, mul_neg, sub_neg_eq_add]
  simpa [sq] using Real.cos_sq_add_sin_sq θ

/-- At $\theta = 0$, `rotClockMatrix 0` is the $2 \times 2$ identity matrix. -/
@[simp, grind =] theorem rotClockMatrix_zero : rotClockMatrix 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Angle-addition law for clockwise planar rotations:
`rotClockMatrix (θ₁ + θ₂) = rotClockMatrix θ₁ * rotClockMatrix θ₂`. -/
theorem rotClockMatrix_add (θ₁ θ₂ : ℝ) :
    rotClockMatrix (θ₁ + θ₂) = rotClockMatrix θ₁ * rotClockMatrix θ₂ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp only [Fin.zero_eta, Fin.mk_one, rotClockMatrix_zero_zero, rotClockMatrix_zero_one,
      rotClockMatrix_one_zero, rotClockMatrix_one_one, Matrix.mul_apply, Fin.sum_univ_two,
      Real.cos_add, Real.sin_add] <;> ring

/-- The transpose of `rotClockMatrix θ` is `rotClockMatrix (-θ)`. -/
@[simp, grind =] theorem rotClockMatrix_transpose_eq_neg (θ : ℝ) :
    (rotClockMatrix θ)ᵀ = rotClockMatrix (-θ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Orthogonality identity `rotClockMatrix θ * rotClockMatrix (-θ) = 1`. -/
@[simp, grind =] theorem rotClockMatrix_mul_neg (θ : ℝ) :
    rotClockMatrix θ * rotClockMatrix (-θ) = 1 := by
  rw [← rotClockMatrix_add, add_neg_cancel, rotClockMatrix_zero]

/-- Orthogonality identity `rotClockMatrix (-θ) * rotClockMatrix θ = 1`. -/
@[simp, grind =] theorem rotClockMatrix_neg_mul (θ : ℝ) :
    rotClockMatrix (-θ) * rotClockMatrix θ = 1 := by
  rw [← rotClockMatrix_add, neg_add_cancel, rotClockMatrix_zero]

/-- Anisotropic principal-axis diagonal scaling matrix
$\begin{bmatrix} \lambda_x & 0 \\ 0 & \lambda_y \end{bmatrix}$. -/
def scaleDiagMatrix (sx sy : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => sx
    | 0, 1 => 0
    | 1, 0 => 0
    | 1, 1 => sy

lemma scaleDiagMatrix_def (sx sy : ℝ) :
    scaleDiagMatrix sx sy = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => sx
      | 0, 1 => 0
      | 1, 0 => 0
      | 1, 1 => sy := rfl

@[simp, grind =] lemma scaleDiagMatrix_zero_zero (sx sy : ℝ) : scaleDiagMatrix sx sy 0 0 = sx := rfl
@[simp, grind =] lemma scaleDiagMatrix_zero_one (sx sy : ℝ) : scaleDiagMatrix sx sy 0 1 = 0 := rfl
@[simp, grind =] lemma scaleDiagMatrix_one_zero (sx sy : ℝ) : scaleDiagMatrix sx sy 1 0 = 0 := rfl
@[simp, grind =] lemma scaleDiagMatrix_one_one (sx sy : ℝ) : scaleDiagMatrix sx sy 1 1 = sy := rfl

/-- The determinant of `scaleDiagMatrix sx sy` is `sx * sy`. -/
@[simp, grind =] theorem det_scaleDiagMatrix (sx sy : ℝ) :
    (scaleDiagMatrix sx sy).det = sx * sy := by
  simp [Matrix.det_fin_two]

@[simp, grind =] theorem scaleDiagMatrix_one_one_eq_one : scaleDiagMatrix 1 1 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

@[simp, grind =] theorem scaleDiagMatrix_mul (a₁ b₁ a₂ b₂ : ℝ) :
    scaleDiagMatrix a₁ b₁ * scaleDiagMatrix a₂ b₂ = scaleDiagMatrix (a₁ * a₂) (b₁ * b₂) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

/-- Right inverse identity for nonzero diagonal scaling factors. -/
theorem scaleDiagMatrix_mul_inv {sx sy : ℝ} (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    scaleDiagMatrix sx sy * scaleDiagMatrix sx⁻¹ sy⁻¹ = 1 := by
  rw [scaleDiagMatrix_mul, mul_inv_cancel₀ hsx, mul_inv_cancel₀ hsy,
    scaleDiagMatrix_one_one_eq_one]

/-- Left inverse identity for nonzero diagonal scaling factors. -/
theorem scaleDiagMatrix_inv_mul {sx sy : ℝ} (hsx : sx ≠ 0) (hsy : sy ≠ 0) :
    scaleDiagMatrix sx⁻¹ sy⁻¹ * scaleDiagMatrix sx sy = 1 := by
  rw [scaleDiagMatrix_mul, inv_mul_cancel₀ hsx, inv_mul_cancel₀ hsy,
    scaleDiagMatrix_one_one_eq_one]

/-- Linear part $R(\theta)\,\mathrm{diag}(\lambda_x, \lambda_y)$ of the 5-parameter meta-atom
affine transformation. -/
def affineAtomLinearMatrix (p : AffineAtomParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  rotClockMatrix p.theta * scaleDiagMatrix p.scaleX p.scaleY

lemma affineAtomLinearMatrix_def (p : AffineAtomParams) :
    affineAtomLinearMatrix p = rotClockMatrix p.theta * scaleDiagMatrix p.scaleX p.scaleY := rfl

@[simp, grind =] lemma affineAtomLinearMatrix_zero_zero (p : AffineAtomParams) :
    affineAtomLinearMatrix p 0 0 = Real.cos p.theta * p.scaleX := by
  simp [affineAtomLinearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma affineAtomLinearMatrix_zero_one (p : AffineAtomParams) :
    affineAtomLinearMatrix p 0 1 = Real.sin p.theta * p.scaleY := by
  simp [affineAtomLinearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma affineAtomLinearMatrix_one_zero (p : AffineAtomParams) :
    affineAtomLinearMatrix p 1 0 = -Real.sin p.theta * p.scaleX := by
  simp [affineAtomLinearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

@[simp, grind =] lemma affineAtomLinearMatrix_one_one (p : AffineAtomParams) :
    affineAtomLinearMatrix p 1 1 = Real.cos p.theta * p.scaleY := by
  simp [affineAtomLinearMatrix_def, Matrix.mul_apply, Fin.sum_univ_two]

/-- The Jacobian determinant of `affineAtomLinearMatrix p` equals $\lambda_x \lambda_y$. -/
@[simp, grind =] theorem det_affineAtomLinearMatrix (p : AffineAtomParams) :
    (affineAtomLinearMatrix p).det = p.scaleX * p.scaleY := by
  rw [affineAtomLinearMatrix_def, Matrix.det_mul, det_rotClockMatrix, det_scaleDiagMatrix, one_mul]

@[simp, grind =] theorem affineAtomLinearMatrix_identity :
    affineAtomLinearMatrix AffineAtomParams.identity = 1 := by
  simp [affineAtomLinearMatrix_def]

/-- Explicit inverse matrix $\mathrm{diag}(\lambda_x^{-1}, \lambda_y^{-1}) R(-\theta)$ of
`affineAtomLinearMatrix p` when $\lambda_x \ne 0$ and $\lambda_y \ne 0$. -/
def affineAtomInvLinearMatrix (p : AffineAtomParams) : Matrix (Fin 2) (Fin 2) ℝ :=
  scaleDiagMatrix p.scaleX⁻¹ p.scaleY⁻¹ * rotClockMatrix (-p.theta)

lemma affineAtomInvLinearMatrix_def (p : AffineAtomParams) :
    affineAtomInvLinearMatrix p =
      scaleDiagMatrix p.scaleX⁻¹ p.scaleY⁻¹ * rotClockMatrix (-p.theta) := rfl

/-- Right-inverse law for `affineAtomLinearMatrix` and `affineAtomInvLinearMatrix`. -/
theorem affineAtomLinearMatrix_mul_inv (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) :
    affineAtomLinearMatrix p * affineAtomInvLinearMatrix p = 1 := by
  rw [affineAtomLinearMatrix_def, affineAtomInvLinearMatrix_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (scaleDiagMatrix _ _), scaleDiagMatrix_mul_inv hsx hsy, Matrix.one_mul,
    rotClockMatrix_mul_neg]

/-- Left-inverse law for `affineAtomInvLinearMatrix` and `affineAtomLinearMatrix`. -/
theorem affineAtomInvLinearMatrix_mul (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) :
    affineAtomInvLinearMatrix p * affineAtomLinearMatrix p = 1 := by
  rw [affineAtomInvLinearMatrix_def, affineAtomLinearMatrix_def, Matrix.mul_assoc,
    ← Matrix.mul_assoc (rotClockMatrix _), rotClockMatrix_neg_mul, Matrix.one_mul,
    scaleDiagMatrix_inv_mul hsx hsy]

/-- Full 5-parameter planar affine meta-atom mapping
$\mathbf{x}' = R(\theta)\,\mathrm{diag}(\lambda_x, \lambda_y)\,\mathbf{x} + \mathbf{c}$. -/
def affineAtomMap (p : AffineAtomParams) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  (affineAtomLinearMatrix p).toEuclideanLin x + p.center

lemma affineAtomMap_def (p : AffineAtomParams) (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomMap p x = (affineAtomLinearMatrix p).toEuclideanLin x + p.center := rfl

@[simp, grind =] lemma affineAtomMap_zero_coord (p : AffineAtomParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomMap p x 0 =
      Real.cos p.theta * p.scaleX * x 0 + Real.sin p.theta * p.scaleY * x 1 + p.center 0 := by
  simp only [affineAtomMap_def, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, affineAtomLinearMatrix_zero_zero, affineAtomLinearMatrix_zero_one]

@[simp, grind =] lemma affineAtomMap_one_coord (p : AffineAtomParams)
    (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomMap p x 1 =
      -Real.sin p.theta * p.scaleX * x 0 + Real.cos p.theta * p.scaleY * x 1 + p.center 1 := by
  simp only [affineAtomMap_def, PiLp.add_apply, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
    Fin.sum_univ_two, affineAtomLinearMatrix_one_zero, affineAtomLinearMatrix_one_one]

/-- At `AffineAtomParams.identity`, `affineAtomMap` is the identity map on $\mathbb{R}^2$. -/
@[simp, grind =] theorem affineAtomMap_identity (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomMap AffineAtomParams.identity x = x := by
  simp [affineAtomMap_def]

private lemma euclidean_eq_sum_coords (x : EuclideanSpace ℝ (Fin 2)) :
    x = x 0 • EuclideanSpace.single (0 : Fin 2) 1 +
      x 1 • EuclideanSpace.single (1 : Fin 2) 1 := by
  ext i; fin_cases i <;> simp

private lemma contDiff_of_coords_fin2 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {n : WithTop ℕ∞} {f : E → EuclideanSpace ℝ (Fin 2)}
    (h0 : ContDiff ℝ n (fun z ↦ f z 0)) (h1 : ContDiff ℝ n (fun z ↦ f z 1)) :
    ContDiff ℝ n f := by
  have hfun : f = fun z ↦
      (f z 0) • EuclideanSpace.single (0 : Fin 2) 1 +
      (f z 1) • EuclideanSpace.single (1 : Fin 2) 1 :=
    funext fun z ↦ euclidean_eq_sum_coords (f z)
  rw [hfun]
  exact (h0.smul contDiff_const).add (h1.smul contDiff_const)

private lemma hasDerivAt_of_coords_fin2 {f : ℝ → EuclideanSpace ℝ (Fin 2)}
    {v : EuclideanSpace ℝ (Fin 2)} {t₀ : ℝ}
    (h0 : HasDerivAt (fun t ↦ f t 0) (v 0) t₀)
    (h1 : HasDerivAt (fun t ↦ f t 1) (v 1) t₀) :
    HasDerivAt f v t₀ := by
  have hsum : HasDerivAt
      (fun t ↦ (f t 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (f t 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ))
      ((v 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (v 1) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) t₀ :=
    (h0.smul_const (EuclideanSpace.single (0 : Fin 2) (1 : ℝ))).add
      (h1.smul_const (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)))
  rw [← euclidean_eq_sum_coords v] at hsum
  exact hsum.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ euclidean_eq_sum_coords _)

/-- Smoothness (`C^∞`) of `affineAtomMap p` for every parameter configuration `p`. -/
theorem contDiff_affineAtomMap (p : AffineAtomParams) :
    ContDiff ℝ ∞ (affineAtomMap p) :=
  (affineAtomLinearMatrix p).toEuclideanLin.toContinuousLinearMap.contDiff.add contDiff_const

/-- Continuous linear equivalence on $\mathbb{R}^2$ induced by `affineAtomLinearMatrix p` when
$\lambda_x \ne 0$ and $\lambda_y \ne 0$. -/
def affineAtomLinearEquiv (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  LinearEquiv.toContinuousLinearEquiv <|
    LinearEquiv.ofLinearMap
      (affineAtomLinearMatrix p).toEuclideanLin
      (affineAtomInvLinearMatrix p).toEuclideanLin
      (by rw [← Matrix.toLpLin_mul_same, affineAtomLinearMatrix_mul_inv p hsx hsy,
        Matrix.toLpLin_one])
      (by rw [← Matrix.toLpLin_mul_same, affineAtomInvLinearMatrix_mul p hsx hsy,
        Matrix.toLpLin_one])

@[simp, grind =] theorem affineAtomLinearEquiv_apply (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomLinearEquiv p hsx hsy x = (affineAtomLinearMatrix p).toEuclideanLin x := rfl

@[simp, grind =] theorem affineAtomLinearEquiv_symm_apply (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    (affineAtomLinearEquiv p hsx hsy).symm y =
      (scaleDiagMatrix p.scaleX⁻¹ p.scaleY⁻¹ * rotClockMatrix (-p.theta)).toEuclideanLin y := rfl

/-- Homeomorphism on $\mathbb{R}^2$ induced by `affineAtomMap p` when $\lambda_x \ne 0$ and
$\lambda_y \ne 0$, with explicit inverse
$\mathbf{y} \mapsto \mathrm{diag}(\lambda_x^{-1}, \lambda_y^{-1}) R(-\theta)(\mathbf{y} -
\mathbf{c})$. -/
def affineAtomEquiv (p : AffineAtomParams) (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) :
    EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2) where
  toFun := affineAtomMap p
  invFun y :=
    (scaleDiagMatrix p.scaleX⁻¹ p.scaleY⁻¹ * rotClockMatrix (-p.theta)).toEuclideanLin
      (y - p.center)
  left_inv x := by
    dsimp only [affineAtomMap]
    rw [add_sub_cancel_right]
    exact (affineAtomLinearEquiv p hsx hsy).left_inv x
  right_inv y := by
    dsimp only [affineAtomMap]
    exact (congrArg (· + p.center)
      ((affineAtomLinearEquiv p hsx hsy).right_inv (y - p.center))).trans
      (sub_add_cancel y p.center)
  continuous_toFun := (contDiff_affineAtomMap p).continuous
  continuous_invFun :=
    (affineAtomInvLinearMatrix p).toEuclideanLin.toContinuousLinearMap.continuous.comp
      (continuous_id.sub continuous_const)

@[simp, grind =] theorem affineAtomEquiv_apply (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) (x : EuclideanSpace ℝ (Fin 2)) :
    affineAtomEquiv p hsx hsy x = affineAtomMap p x := rfl

@[simp, grind =] theorem affineAtomEquiv_symm_apply (p : AffineAtomParams)
    (hsx : p.scaleX ≠ 0) (hsy : p.scaleY ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    (affineAtomEquiv p hsx hsy).symm y =
      (scaleDiagMatrix p.scaleX⁻¹ p.scaleY⁻¹ * rotClockMatrix (-p.theta)).toEuclideanLin
        (y - p.center) := rfl

end AffineMatricesAndMaps

/-! ### 3. Rotation, Anisotropic Directional Expansion, and Rigid Translation -/

section ElementaryTransformations

/-- Pure clockwise planar rotation mapping $\mathbf{x} \mapsto R(\phi)\mathbf{x}$. -/
def rotAtomMap (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (rotClockMatrix φ).toEuclideanLin x

lemma rotAtomMap_def (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotAtomMap φ x = (rotClockMatrix φ).toEuclideanLin x := rfl

@[simp, grind =] lemma rotAtomMap_zero_coord (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotAtomMap φ x 0 = Real.cos φ * x 0 + Real.sin φ * x 1 := by
  simp [rotAtomMap_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] lemma rotAtomMap_one_coord (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotAtomMap φ x 1 = -Real.sin φ * x 0 + Real.cos φ * x 1 := by
  simp [rotAtomMap_def, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp, grind =] theorem rotAtomMap_zero (x : EuclideanSpace ℝ (Fin 2)) :
    rotAtomMap 0 x = x := by
  simp [rotAtomMap_def]

/-- Specialization of `affineAtomMap` at unit scaling and zero translation recovers `rotAtomMap`. -/
theorem rotAtomMap_eq_affineAtomMap (φ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotAtomMap φ x = affineAtomMap ⟨φ, 1, 1, 0⟩ x := by
  simp [rotAtomMap_def, affineAtomMap_def, affineAtomLinearMatrix_def]

/-- Infinitesimal clockwise rotation velocity field $\mathbf{v}_{\mathrm{rot}}(x, y) = (y, -x)$
at $\phi = 0$. -/
def rotVelocityVec (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![x 1, -x 0]

lemma rotVelocityVec_def (x : EuclideanSpace ℝ (Fin 2)) :
    rotVelocityVec x = WithLp.toLp 2 ![x 1, -x 0] := rfl
@[simp, grind =] lemma rotVelocityVec_zero_coord (x : EuclideanSpace ℝ (Fin 2)) :
    rotVelocityVec x 0 = x 1 := rfl
@[simp, grind =] lemma rotVelocityVec_one_coord (x : EuclideanSpace ℝ (Fin 2)) :
    rotVelocityVec x 1 = -x 0 := rfl

/-- Bridge identifying `rotVelocityVec` with `EuclideanSpace.curl2Dₗᵢ`. -/
theorem rotVelocityVec_eq_curl2Dₗᵢ (x : EuclideanSpace ℝ (Fin 2)) :
    rotVelocityVec x = EuclideanSpace.curl2Dₗᵢ x := rfl

/-- First-order derivative of `rotAtomMap φ x` at $\phi = 0$:
$\left.\frac{\mathrm{d}}{\mathrm{d}\phi}\right|_{\phi=0} R(\phi)\mathbf{x} = (x_1, -x_0)$. -/
theorem hasDerivAt_rotAtomMap (x : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun φ : ℝ ↦ rotAtomMap φ x) (rotVelocityVec x) 0 := by
  refine hasDerivAt_of_coords_fin2 ?_ ?_
  · simp_rw [rotAtomMap_zero_coord, rotVelocityVec_zero_coord]
    have h : HasDerivAt (fun φ : ℝ ↦ Real.cos φ * x 0 + Real.sin φ * x 1)
        (-Real.sin 0 * x 0 + Real.cos 0 * x 1) 0 :=
      ((Real.hasDerivAt_cos 0).mul_const (x 0)).add ((Real.hasDerivAt_sin 0).mul_const (x 1))
    exact h.congr_deriv (by simp)
  · simp_rw [rotAtomMap_one_coord, rotVelocityVec_one_coord]
    have h : HasDerivAt (fun φ : ℝ ↦ -Real.sin φ * x 0 + Real.cos φ * x 1)
        (-(Real.cos 0) * x 0 + -Real.sin 0 * x 1) 0 :=
      ((Real.hasDerivAt_sin 0).neg.mul_const (x 0)).add ((Real.hasDerivAt_cos 0).mul_const (x 1))
    exact h.congr_deriv (by simp)

/-- Joint `C^∞` smoothness of `(φ, x) ↦ rotAtomMap φ x`. -/
theorem contDiff_uncurry_rotAtomMap :
    ContDiff ℝ ∞ (Function.uncurry rotAtomMap) := by
  have hx0 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  have hx1 : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp contDiff_snd
  refine contDiff_of_coords_fin2 ?_ ?_
  · simp_rw [Function.uncurry, rotAtomMap_zero_coord]
    exact ((Real.contDiff_cos.comp contDiff_fst).mul hx0).add
      ((Real.contDiff_sin.comp contDiff_fst).mul hx1)
  · simp_rw [Function.uncurry, rotAtomMap_one_coord]
    exact ((Real.contDiff_sin.comp contDiff_fst).neg.mul hx0).add
      ((Real.contDiff_cos.comp contDiff_fst).mul hx1)

/-- Transformation matrix $I_2 + \alpha \mathbf{d}\mathbf{d}^{\mathsf{T}} =
\begin{bmatrix} 1 + \alpha d_0^2 & \alpha d_0 d_1 \\ \alpha d_0 d_1 & 1 + \alpha d_1^2
\end{bmatrix}$ of an expansion of modulus $\alpha$ along $\mathbf{d}$. -/
def dirExpansionMatrix (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ match i, j with
    | 0, 0 => 1 + α * d 0 ^ 2
    | 0, 1 => α * d 0 * d 1
    | 1, 0 => α * d 0 * d 1
    | 1, 1 => 1 + α * d 1 ^ 2

lemma dirExpansionMatrix_def (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    dirExpansionMatrix d α = Matrix.of fun i j ↦ match i, j with
      | 0, 0 => 1 + α * d 0 ^ 2
      | 0, 1 => α * d 0 * d 1
      | 1, 0 => α * d 0 * d 1
      | 1, 1 => 1 + α * d 1 ^ 2 := rfl

@[simp, grind =] lemma dirExpansionMatrix_zero_zero (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    dirExpansionMatrix d α 0 0 = 1 + α * d 0 ^ 2 := rfl
@[simp, grind =] lemma dirExpansionMatrix_zero_one (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    dirExpansionMatrix d α 0 1 = α * d 0 * d 1 := rfl
@[simp, grind =] lemma dirExpansionMatrix_one_zero (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    dirExpansionMatrix d α 1 0 = α * d 0 * d 1 := rfl
@[simp, grind =] lemma dirExpansionMatrix_one_one (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    dirExpansionMatrix d α 1 1 = 1 + α * d 1 ^ 2 := rfl

@[simp, grind =] theorem dirExpansionMatrix_zero (d : EuclideanSpace ℝ (Fin 2)) :
    dirExpansionMatrix d 0 = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp

/-- Anisotropic directional expansion map
$\mathbf{x}' = \mathbf{x} + \alpha \langle \mathbf{x}, \mathbf{d} \rangle \mathbf{d}$. -/
def dirExpansionMap (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + (α * ⟪x, d⟫_ℝ) • d

lemma dirExpansionMap_def (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirExpansionMap d α x = x + (α * ⟪x, d⟫_ℝ) • d := rfl

@[simp, grind =] theorem dirExpansionMap_zero (d x : EuclideanSpace ℝ (Fin 2)) :
    dirExpansionMap d 0 x = x := by
  simp [dirExpansionMap_def]

/-- Matrix-vector equivalence $\mathbf{x} + \alpha \langle \mathbf{x}, \mathbf{d} \rangle
\mathbf{d} = (I_2 + \alpha \mathbf{d}\mathbf{d}^{\mathsf{T}})\mathbf{x}$. -/
theorem dirExpansionMap_eq_toEuclideanLin (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    dirExpansionMap d α x = (dirExpansionMatrix d α).toEuclideanLin x := by
  ext i
  fin_cases i <;>
    simp only [Fin.zero_eta, Fin.mk_one, dirExpansionMap_def, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, PiLp.inner_apply, Fin.sum_univ_two, RCLike.inner_apply, conj_trivial,
      Matrix.toLpLin_apply, Matrix.mulVec, dotProduct, dirExpansionMatrix_zero_zero,
      dirExpansionMatrix_zero_one, dirExpansionMatrix_one_zero, dirExpansionMatrix_one_one] <;> ring

/-- Exact determinant identity $\det(I_2 + \alpha \mathbf{d}\mathbf{d}^{\mathsf{T}}) =
1 + \alpha \|\mathbf{d}\|^2$. -/
theorem det_dirExpansionMatrix (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) :
    (dirExpansionMatrix d α).det = 1 + α * ‖d‖ ^ 2 := by
  rw [Matrix.det_fin_two, EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp only [dirExpansionMatrix_zero_zero, dirExpansionMatrix_one_one,
    dirExpansionMatrix_zero_one, dirExpansionMatrix_one_zero]
  ring

/-- For a unit direction vector $\|\hat{\mathbf{d}}\| = 1$, the Jacobian determinant of
`dirExpansionMatrix d α` equals $1 + \alpha$. -/
theorem det_dirExpansionMatrix_of_norm_eq_one {d : EuclideanSpace ℝ (Fin 2)} (hd : ‖d‖ = 1)
    (α : ℝ) :
    (dirExpansionMatrix d α).det = 1 + α := by
  rw [det_dirExpansionMatrix, hd, one_pow, mul_one]

/-- Infinitesimal directional expansion velocity field
$\mathbf{v}_{\mathrm{exp}}(\mathbf{d}, \mathbf{x}) = \langle \mathbf{x}, \mathbf{d} \rangle
\mathbf{d}$. -/
def dirExpansionVelocityVec (d x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  ⟪x, d⟫_ℝ • d

lemma dirExpansionVelocityVec_def (d x : EuclideanSpace ℝ (Fin 2)) :
    dirExpansionVelocityVec d x = ⟪x, d⟫_ℝ • d := rfl

@[simp, grind =] lemma dirExpansionVelocityVec_apply (d x : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    dirExpansionVelocityVec d x i = ⟪x, d⟫_ℝ * d i := rfl

/-- First-order derivative of `dirExpansionMap d α x` with respect to $\alpha$:
$\frac{\mathrm{d}}{\mathrm{d}\alpha} (\mathbf{x} + \alpha \langle \mathbf{x}, \mathbf{d} \rangle
\mathbf{d}) = \langle \mathbf{x}, \mathbf{d} \rangle \mathbf{d}$. -/
theorem hasDerivAt_dirExpansionMap (d x : EuclideanSpace ℝ (Fin 2)) (α₀ : ℝ) :
    HasDerivAt (fun α : ℝ ↦ dirExpansionMap d α x) (dirExpansionVelocityVec d x) α₀ := by
  have h1 : HasDerivAt (fun α : ℝ ↦ x + α • (⟪x, d⟫_ℝ • d)) (0 + (1 : ℝ) • (⟪x, d⟫_ℝ • d)) α₀ :=
    (hasDerivAt_const α₀ x).add ((hasDerivAt_id α₀).smul_const (⟪x, d⟫_ℝ • d))
  simp only [zero_add, one_smul] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun α ↦ ?_)
  simp [dirExpansionMap_def, smul_smul]

/-- Joint `C^∞` smoothness of `(α, x) ↦ dirExpansionMap d α x`. -/
theorem contDiff_uncurry_dirExpansionMap (d : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (Function.uncurry (dirExpansionMap d)) := by
  have hinner : ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ⟪p.2, d⟫_ℝ) :=
    contDiff_snd.inner ℝ contDiff_const
  change ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 + (p.1 * ⟪p.2, d⟫_ℝ) • d)
  exact contDiff_snd.add ((contDiff_fst.mul hinner).smul contDiff_const)

/-- Rigid directional translation map $\mathbf{x}' = \mathbf{x} + \alpha \hat{\mathbf{i}}_d$. -/
def dirTranslationMap (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  x + α • d

lemma dirTranslationMap_def (d : EuclideanSpace ℝ (Fin 2)) (α : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    dirTranslationMap d α x = x + α • d := rfl

@[simp, grind =] theorem dirTranslationMap_zero (d x : EuclideanSpace ℝ (Fin 2)) :
    dirTranslationMap d 0 x = x := by
  simp [dirTranslationMap_def]

/-- Constant velocity vector field $\mathbf{v}_{\mathrm{tr}}(\mathbf{d}, \mathbf{x}) = \mathbf{d}$
associated with rigid translation along $\mathbf{d}$. -/
def dirTranslationVelocityVec (d _x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) := d

lemma dirTranslationVelocityVec_def (d x : EuclideanSpace ℝ (Fin 2)) :
    dirTranslationVelocityVec d x = d := rfl

@[simp, grind =] lemma dirTranslationVelocityVec_apply (d x : EuclideanSpace ℝ (Fin 2)) :
    dirTranslationVelocityVec d x = d := rfl

/-- First-order derivative of `dirTranslationMap d α x` with respect to $\alpha$. -/
theorem hasDerivAt_dirTranslationMap (d x : EuclideanSpace ℝ (Fin 2)) (α₀ : ℝ) :
    HasDerivAt (fun α : ℝ ↦ dirTranslationMap d α x) (dirTranslationVelocityVec d x) α₀ := by
  have h : HasDerivAt (fun α : ℝ ↦ x + α • d) (0 + (1 : ℝ) • d) α₀ :=
    (hasDerivAt_const α₀ x).add ((hasDerivAt_id α₀).smul_const d)
  exact h.congr_deriv (by simp)

/-- Joint `C^∞` smoothness of `(α, x) ↦ dirTranslationMap d α x`. -/
theorem contDiff_uncurry_dirTranslationMap (d : EuclideanSpace ℝ (Fin 2)) :
    ContDiff ℝ ∞ (Function.uncurry (dirTranslationMap d)) := by
  change ContDiff ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.2 + p.1 • d)
  exact contDiff_snd.add (contDiff_fst.smul contDiff_const)

end ElementaryTransformations

/-! ### 4. Boundary Unit Tangent, Cross-Product Sign Analysis, and Geometric Weights -/

section BoundaryWeightsAndCrossProduct

/-- Counterclockwise unit tangent $\hat{\mathbf{i}}_t = J_{\mathbb{R}^2} \hat{\mathbf{i}}_n$ on the
boundary of a planar domain $\Omega \subseteq \mathbb{R}^2$, obtained by applying the
counterclockwise quarter-turn isometry `EuclideanSpace.rotQuarterFinTwoₗᵢ` to the outward unit
normal `TauCeti.PDE.boundaryOutwardUnitNormal Ω x`. -/
def boundaryCCWUnitTangent (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.rotQuarterFinTwoₗᵢ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x)

lemma boundaryCCWUnitTangent_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryCCWUnitTangent Ω x =
      EuclideanSpace.rotQuarterFinTwoₗᵢ (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) := rfl
@[simp, grind =] lemma boundaryCCWUnitTangent_zero_coord (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryCCWUnitTangent Ω x 0 = -TauCeti.PDE.boundaryOutwardUnitNormal Ω x 1 := rfl
@[simp, grind =] lemma boundaryCCWUnitTangent_one_coord (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    boundaryCCWUnitTangent Ω x 1 = TauCeti.PDE.boundaryOutwardUnitNormal Ω x 0 := rfl

@[simp] theorem norm_boundaryCCWUnitTangent {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hU : TauCeti.PDE.IsSmoothBoundedDomain (interior Ω)) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ∈ frontier (interior Ω)) :
    ‖boundaryCCWUnitTangent Ω x‖ = 1 := by
  rw [boundaryCCWUnitTangent_def, LinearIsometryEquiv.norm_map,
    TauCeti.PDE.norm_boundaryOutwardUnitNormal (by decide) hU hx]

@[simp, grind =] theorem inner_boundaryOutwardUnitNormal_boundaryCCWUnitTangent
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪TauCeti.PDE.boundaryOutwardUnitNormal Ω x, boundaryCCWUnitTangent Ω x⟫_ℝ = 0 :=
  EuclideanSpace.inner_self_rotQuarterFinTwoₗᵢ _

/-- Canonical horizontal-plane embedding $\mathbb{R}^2 \hookrightarrow \mathbb{R}^3$ sending
$(v_0, v_1)$ to $[v_0, v_1, 0]^{\mathsf{T}}$. -/
def embedPlanarVec3R (v : EuclideanSpace ℝ (Fin 2)) : Vec3R := ![v 0, v 1, 0]

lemma embedPlanarVec3R_def (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R v = ![v 0, v 1, 0] := rfl

@[simp, grind =] lemma embedPlanarVec3R_zero_coord (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R v 0 = v 0 := rfl
@[simp, grind =] lemma embedPlanarVec3R_one_coord (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R v 1 = v 1 := rfl
@[simp, grind =] lemma embedPlanarVec3R_two_coord (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R v 2 = 0 := rfl

@[simp] theorem embedPlanarVec3R_zero : embedPlanarVec3R 0 = 0 := by
  ext i; fin_cases i <;> simp

/-- Additivity of `embedPlanarVec3R`. -/
theorem embedPlanarVec3R_add (u v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R (u + v) = embedPlanarVec3R u + embedPlanarVec3R v := by
  ext i; fin_cases i <;> simp

/-- Real-scalar homogeneity of `embedPlanarVec3R`. -/
theorem embedPlanarVec3R_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R (c • v) = c • embedPlanarVec3R v := by
  ext i; fin_cases i <;> simp

/-- Injectivity of `embedPlanarVec3R`. -/
theorem embedPlanarVec3R_injective : Function.Injective embedPlanarVec3R := by
  intro u v h
  ext i; fin_cases i
  · exact congr_fun h 0
  · exact congr_fun h 1

/-- Three-dimensional cross-product identity $\hat{\mathbf{i}}_z \times \hat{\mathbf{i}}_n =
\hat{\mathbf{i}}_t$ relating the out-of-plane unit vector `stdBasisR 2`, the outward boundary unit
normal, and the counterclockwise boundary unit tangent. -/
theorem crossProduct_stdBasisR_two_boundaryOutwardUnitNormal
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    stdBasisR 2 ⨯₃ embedPlanarVec3R (TauCeti.PDE.boundaryOutwardUnitNormal Ω x) =
      embedPlanarVec3R (boundaryCCWUnitTangent Ω x) := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Three-dimensional cross-product identity
$\mathbf{r} \times \hat{\mathbf{i}}_z = [r_1, -r_0, 0]^{\mathsf{T}}$ identifying
`embedPlanarVec3R r ⨯₃ stdBasisR 2` with the clockwise rotation velocity `rotVelocityVec r`. -/
theorem crossProduct_embedPlanarVec3R_stdBasisR_two (r : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R r ⨯₃ stdBasisR 2 = embedPlanarVec3R (rotVelocityVec r) := by
  ext i; fin_cases i <;> simp [cross_apply]

/-- Exact first-order clockwise rotation cross-product sign identity:
$\mathbf{r} + \phi\,\mathbf{v}_{\mathrm{rot}}(\mathbf{r}) =
\mathbf{r} + \phi\,(\mathbf{r} \times \hat{\mathbf{i}}_z)$ with a **plus** sign. -/
theorem embedPlanarVec3R_add_smul_rotVelocityVec_eq_add_crossProduct (φ : ℝ)
    (r : EuclideanSpace ℝ (Fin 2)) :
    embedPlanarVec3R (r + φ • rotVelocityVec r) =
      embedPlanarVec3R r + φ • (embedPlanarVec3R r ⨯₃ stdBasisR 2) := by
  rw [embedPlanarVec3R_add, embedPlanarVec3R_smul, crossProduct_embedPlanarVec3R_stdBasisR_two]

/-- **Sign Discrepancy in `\label{eqn_rot_1}`**: for every nonzero angle $\phi \ne 0$ and every
nonzero position vector $\mathbf{r} \ne 0$, the first-order clockwise rotation displacement
$\mathbf{r} + \phi [y, -x]^{\mathsf{T}}$ strictly differs from
$\mathbf{r} - \phi (\mathbf{r} \times \hat{\mathbf{i}}_z)$. -/
theorem embedPlanarVec3R_add_smul_rotVelocityVec_ne_sub_crossProduct {φ : ℝ}
    {r : EuclideanSpace ℝ (Fin 2)} (hφ : φ ≠ 0) (hr : r ≠ 0) :
    embedPlanarVec3R (r + φ • rotVelocityVec r) ≠
      embedPlanarVec3R r - φ • (embedPlanarVec3R r ⨯₃ stdBasisR 2) := by
  rw [embedPlanarVec3R_add_smul_rotVelocityVec_eq_add_crossProduct,
    crossProduct_embedPlanarVec3R_stdBasisR_two]
  intro heq
  have h0 := congr_fun heq 0
  have h1 := congr_fun heq 1
  simp only [Pi.add_apply, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, embedPlanarVec3R_zero_coord,
    embedPlanarVec3R_one_coord, rotVelocityVec_zero_coord, rotVelocityVec_one_coord,
    mul_neg] at h0 h1
  have hr1 : r 1 = 0 := (mul_eq_zero.mp (by linarith : φ * r 1 = 0)).resolve_left hφ
  have hr0 : r 0 = 0 := (mul_eq_zero.mp (by linarith : φ * r 0 = 0)).resolve_left hφ
  apply hr
  ext i; fin_cases i
  · exact hr0
  · exact hr1

/-- Geometric boundary weighting function $w_{\mathrm{rot}}(\mathbf{x}) = \mathbf{x} \cdot
\hat{\mathbf{i}}_t(\mathbf{x})$ for meta-atom rotation. -/
def rotBoundaryWeight (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, boundaryCCWUnitTangent Ω x⟫_ℝ

lemma rotBoundaryWeight_def (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    rotBoundaryWeight Ω x = ⟪x, boundaryCCWUnitTangent Ω x⟫_ℝ := rfl
@[simp, grind =] lemma rotBoundaryWeight_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (x : EuclideanSpace ℝ (Fin 2)) :
    rotBoundaryWeight Ω x = ⟪x, boundaryCCWUnitTangent Ω x⟫_ℝ := rfl

/-- Geometric boundary weighting function
$w_{\mathrm{exp}}(\mathbf{x}) = (\mathbf{x} \cdot \mathbf{d})(\mathbf{d} \cdot
\hat{\mathbf{i}}_n(\mathbf{x}))$ for anisotropic directional expansion. -/
def expansionBoundaryWeight (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪x, d⟫_ℝ * ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ

lemma expansionBoundaryWeight_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) :
    expansionBoundaryWeight Ω d x =
      ⟪x, d⟫_ℝ * ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ := rfl
@[simp, grind =] lemma expansionBoundaryWeight_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) :
    expansionBoundaryWeight Ω d x =
      ⟪x, d⟫_ℝ * ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ := rfl

/-- Geometric boundary weighting function
$w_{\mathrm{tr}}(\mathbf{x}) = \mathbf{d} \cdot \hat{\mathbf{i}}_n(\mathbf{x})$ for rigid
directional translation. -/
def translationBoundaryWeight (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ

lemma translationBoundaryWeight_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) :
    translationBoundaryWeight Ω d x = ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ := rfl
@[simp, grind =] lemma translationBoundaryWeight_apply (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (d x : EuclideanSpace ℝ (Fin 2)) :
    translationBoundaryWeight Ω d x = ⟪d, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ := rfl

/-- Outward normal flux of the clockwise rotation velocity equals the tangential rotation boundary
weight: $\langle \mathbf{v}_{\mathrm{rot}}(\mathbf{x}), \hat{\mathbf{i}}_n(\mathbf{x}) \rangle =
\langle \mathbf{x}, \hat{\mathbf{i}}_t(\mathbf{x}) \rangle$. -/
theorem inner_rotVelocityVec_boundaryOutwardUnitNormal
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪rotVelocityVec x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
      rotBoundaryWeight Ω x := by
  rw [rotVelocityVec_eq_curl2Dₗᵢ, EuclideanSpace.inner_curl2Dₗᵢ_eq_inner_rotQuarterFinTwoₗᵢ,
    ← boundaryCCWUnitTangent_def, ← rotBoundaryWeight_def]

/-- Outward normal flux of the directional expansion velocity equals `expansionBoundaryWeight`. -/
theorem inner_dirExpansionVelocityVec_boundaryOutwardUnitNormal
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (d x : EuclideanSpace ℝ (Fin 2)) :
    ⟪dirExpansionVelocityVec d x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
      expansionBoundaryWeight Ω d x := by
  rw [dirExpansionVelocityVec_def, real_inner_smul_left, expansionBoundaryWeight_def]

/-- Outward normal flux of the rigid translation velocity equals `translationBoundaryWeight`. -/
theorem inner_dirTranslationVelocityVec_boundaryOutwardUnitNormal
    (Ω : Set (EuclideanSpace ℝ (Fin 2))) (d x : EuclideanSpace ℝ (Fin 2)) :
    ⟪dirTranslationVelocityVec d x, TauCeti.PDE.boundaryOutwardUnitNormal Ω x⟫_ℝ =
      translationBoundaryWeight Ω d x := by
  rw [dirTranslationVelocityVec_def, translationBoundaryWeight_def]

end BoundaryWeightsAndCrossProduct

/-! ### 5. Five-Parameter Eulerian Deformation Family and Smooth Velocity Fields -/

section FiveParameterEulerianDeformation

/-- Eulerian ambient deformation family $\Phi_{p_0, j}(t, \mathbf{y}) =
A(\mathbf{p}_0 + t \mathbf{e}_j)(A(\mathbf{p}_0)^{-1} \mathbf{y})$ induced by varying the $j$-th
geometric parameter of `p₀` (`p₀.scaleX ≠ 0`, `p₀.scaleY ≠ 0`). Satisfies
$\Phi_{p_0, j}(0, \mathbf{y}) = \mathbf{y}$ globally and maps the current meta-atom
$A(\mathbf{p}_0)(\Omega_{\mathrm{ref}})$ onto
$A(\mathbf{p}_0 + t \mathbf{e}_j)(\Omega_{\mathrm{ref}})$. -/
def affineParamDeformation (p₀ : AffineAtomParams) (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0)
    (j : Fin 5) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  affineAtomMap (p₀.updateParam j t) ((affineAtomEquiv p₀ hsx hsy).symm y)

lemma affineParamDeformation_def (p₀ : AffineAtomParams) (hsx : p₀.scaleX ≠ 0)
    (hsy : p₀.scaleY ≠ 0) (j : Fin 5) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamDeformation p₀ hsx hsy j t y =
      affineAtomMap (p₀.updateParam j t) ((affineAtomEquiv p₀ hsx hsy).symm y) := rfl

/-- At $t = 0$, the Eulerian deformation `affineParamDeformation` is the global identity map. -/
@[simp, grind =] theorem affineParamDeformation_zero (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamDeformation p₀ hsx hsy j 0 y = y := by
  rw [affineParamDeformation_def, AffineAtomParams.updateParam_zero]
  exact (affineAtomEquiv p₀ hsx hsy).apply_symm_apply y

/-- Pushing forward an already-transformed reference domain `affineAtomMap p₀ '' Ω₀` under
`affineParamDeformation p₀ hsx hsy j t` yields `affineAtomMap (p₀.updateParam j t) '' Ω₀`. -/
theorem image_affineParamDeformation_image (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5) (t : ℝ)
    (Ω₀ : Set (EuclideanSpace ℝ (Fin 2))) :
    affineParamDeformation p₀ hsx hsy j t '' (affineAtomMap p₀ '' Ω₀) =
      affineAtomMap (p₀.updateParam j t) '' Ω₀ := by
  rw [← Set.image_comp]
  refine Set.image_congr fun x _ ↦ ?_
  simp only [Function.comp_apply, affineParamDeformation_def]
  rw [← affineAtomEquiv_apply p₀ hsx hsy x, (affineAtomEquiv p₀ hsx hsy).symm_apply_apply]

/-- For $j = 3$ ($x$-centroid), `affineParamDeformation` is rigid horizontal translation. -/
@[simp, grind =] theorem affineParamDeformation_three_eq (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamDeformation p₀ hsx hsy 3 t y =
      dirTranslationMap (EuclideanSpace.single (0 : Fin 2) 1) t y := by
  have hbase : affineAtomMap p₀ ((affineAtomEquiv p₀ hsx hsy).symm y) = y :=
    (affineAtomEquiv p₀ hsx hsy).apply_symm_apply y
  have hlin : affineAtomLinearMatrix (p₀.updateParam 3 t) = affineAtomLinearMatrix p₀ := by
    simp [affineAtomLinearMatrix_def]
  rw [affineParamDeformation_def, affineAtomMap_def, hlin,
    AffineAtomParams.updateParam_three_idx, ← add_assoc, ← affineAtomMap_def, hbase,
    dirTranslationMap_def]

/-- For $j = 4$ ($y$-centroid), `affineParamDeformation` is rigid vertical translation. -/
@[simp, grind =] theorem affineParamDeformation_four_eq (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (t : ℝ) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamDeformation p₀ hsx hsy 4 t y =
      dirTranslationMap (EuclideanSpace.single (1 : Fin 2) 1) t y := by
  have hbase : affineAtomMap p₀ ((affineAtomEquiv p₀ hsx hsy).symm y) = y :=
    (affineAtomEquiv p₀ hsx hsy).apply_symm_apply y
  have hlin : affineAtomLinearMatrix (p₀.updateParam 4 t) = affineAtomLinearMatrix p₀ := by
    simp [affineAtomLinearMatrix_def]
  rw [affineParamDeformation_def, affineAtomMap_def, hlin,
    AffineAtomParams.updateParam_four_idx, ← add_assoc, ← affineAtomMap_def, hbase,
    dirTranslationMap_def]

/-- Parameter-derivative matrix $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
A_{\mathrm{lin}}(\mathbf{p}_0 + t \mathbf{e}_j)$ of the linear part of `affineAtomMap`. -/
def affineAtomDerivMatrix (p₀ : AffineAtomParams) (j : Fin 5) : Matrix (Fin 2) (Fin 2) ℝ :=
  match j with
  | 0 => Matrix.of fun r c ↦ match r, c with
      | 0, 0 => -Real.sin p₀.theta * p₀.scaleX
      | 0, 1 => Real.cos p₀.theta * p₀.scaleY
      | 1, 0 => -Real.cos p₀.theta * p₀.scaleX
      | 1, 1 => -Real.sin p₀.theta * p₀.scaleY
  | 1 => rotClockMatrix p₀.theta * scaleDiagMatrix 1 0
  | 2 => rotClockMatrix p₀.theta * scaleDiagMatrix 0 1
  | 3 => 0
  | 4 => 0

/-- Parameter-derivative vector $\left.\frac{\mathrm{d}}{\mathrm{d}t}\right|_{t=0}
\mathbf{c}(\mathbf{p}_0 + t \mathbf{e}_j)$ of the translation center. -/
def affineAtomCenterDeriv (j : Fin 5) : EuclideanSpace ℝ (Fin 2) :=
  match j with
  | 0 => 0
  | 1 => 0
  | 2 => 0
  | 3 => EuclideanSpace.single (0 : Fin 2) 1
  | 4 => EuclideanSpace.single (1 : Fin 2) 1

/-- Smooth Eulerian deformation velocity field
$\mathbf{V}_{p_0, j}(\mathbf{y}) = \left.\frac{\partial}{\partial t}\right|_{t=0}
\Phi_{p_0, j}(t, \mathbf{y})$ for each of the five affine design parameters
$j \in \{0, 1, 2, 3, 4\}$. -/
def affineParamVelocity (p₀ : AffineAtomParams) (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0)
    (j : Fin 5) (y : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (affineAtomDerivMatrix p₀ j).toEuclideanLin ((affineAtomEquiv p₀ hsx hsy).symm y) +
    affineAtomCenterDeriv j

lemma affineParamVelocity_def (p₀ : AffineAtomParams) (hsx : p₀.scaleX ≠ 0)
    (hsy : p₀.scaleY ≠ 0) (j : Fin 5) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamVelocity p₀ hsx hsy j y =
      (affineAtomDerivMatrix p₀ j).toEuclideanLin ((affineAtomEquiv p₀ hsx hsy).symm y) +
        affineAtomCenterDeriv j := rfl

private lemma affineAtomDerivMatrix_zero_eq (p₀ : AffineAtomParams) :
    affineAtomDerivMatrix p₀ 0 = Matrix.rotQuarterFinTwoᵀ * affineAtomLinearMatrix p₀ := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [affineAtomDerivMatrix, Matrix.mul_apply, Fin.sum_univ_two]

/-- Explicit simplification of `affineParamVelocity` for rotation ($j = 0$) around centroid
`p₀.center`: $\mathbf{V}_{p_0, 0}(\mathbf{y}) = \mathbf{v}_{\mathrm{rot}}(\mathbf{y} -
\mathbf{c}_0)$. -/
theorem affineParamVelocity_zero_eq_rotVelocityVec (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamVelocity p₀ hsx hsy 0 y = rotVelocityVec (y - p₀.center) := by
  have hmat : affineAtomDerivMatrix p₀ 0 * affineAtomInvLinearMatrix p₀ =
      Matrix.rotQuarterFinTwoᵀ := by
    rw [affineAtomDerivMatrix_zero_eq, Matrix.mul_assoc, affineAtomLinearMatrix_mul_inv p₀ hsx hsy,
      Matrix.mul_one]
  rw [affineParamVelocity_def, affineAtomCenterDeriv, add_zero, affineAtomEquiv_symm_apply,
    ← affineAtomInvLinearMatrix_def]
  change ((affineAtomDerivMatrix p₀ 0).toEuclideanLin ∘ₗ
    (affineAtomInvLinearMatrix p₀).toEuclideanLin) (y - p₀.center) = _
  rw [← Matrix.toLpLin_mul_same, hmat, ← EuclideanSpace.curl2Dₗᵢ_eq_toEuclideanLin,
    rotVelocityVec_eq_curl2Dₗᵢ]

@[simp, grind =] theorem affineParamVelocity_three_eq (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamVelocity p₀ hsx hsy 3 y = EuclideanSpace.single (0 : Fin 2) 1 := by
  simp [affineParamVelocity_def, affineAtomDerivMatrix, affineAtomCenterDeriv]

@[simp, grind =] theorem affineParamVelocity_four_eq (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (y : EuclideanSpace ℝ (Fin 2)) :
    affineParamVelocity p₀ hsx hsy 4 y = EuclideanSpace.single (1 : Fin 2) 1 := by
  simp [affineParamVelocity_def, affineAtomDerivMatrix, affineAtomCenterDeriv]

private lemma hasDerivAt_cos_sin_lin (θ a b c : ℝ) :
    HasDerivAt (fun t : ℝ ↦ Real.cos (θ + t) * a + Real.sin (θ + t) * b + c)
      (-Real.sin θ * a + Real.cos θ * b) 0 := by
  have hc : HasDerivAt (fun t : ℝ ↦ Real.cos θ * Real.cos t - Real.sin θ * Real.sin t)
      (Real.cos θ * -Real.sin 0 - Real.sin θ * Real.cos 0) 0 :=
    ((Real.hasDerivAt_cos 0).const_mul (Real.cos θ)).sub
      ((Real.hasDerivAt_sin 0).const_mul (Real.sin θ))
  have hc' : HasDerivAt (fun t : ℝ ↦ Real.cos (θ + t)) (-Real.sin θ) 0 :=
    (hc.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ Real.cos_add θ t))
      |>.congr_deriv (by simp)
  have hs : HasDerivAt (fun t : ℝ ↦ Real.sin θ * Real.cos t + Real.cos θ * Real.sin t)
      (Real.sin θ * -Real.sin 0 + Real.cos θ * Real.cos 0) 0 :=
    ((Real.hasDerivAt_cos 0).const_mul (Real.sin θ)).add
      ((Real.hasDerivAt_sin 0).const_mul (Real.cos θ))
  have hs' : HasDerivAt (fun t : ℝ ↦ Real.sin (θ + t)) (Real.cos θ) 0 :=
    (hs.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ Real.sin_add θ t))
      |>.congr_deriv (by simp)
  have htot : HasDerivAt (fun t : ℝ ↦ Real.cos (θ + t) * a + Real.sin (θ + t) * b + c)
      ((-Real.sin θ * a + Real.cos θ * b) + 0) 0 :=
    ((hc'.mul_const a).add (hs'.mul_const b)).add (hasDerivAt_const 0 c)
  exact htot.congr_deriv (by ring)

private lemma hasDerivAt_affine_lin_left (c s₀ x₀ b c₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ c * (s₀ + t) * x₀ + b + c₀) (c * x₀) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ s₀ + t) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) s₀).add (hasDerivAt_id 0)
  exact ((((h1.const_mul c).mul_const x₀).add (hasDerivAt_const 0 b)).add
    (hasDerivAt_const 0 c₀)).congr_deriv (by ring)

private lemma hasDerivAt_affine_lin_right (a c s₀ x₁ c₀ : ℝ) :
    HasDerivAt (fun t : ℝ ↦ a + c * (s₀ + t) * x₁ + c₀) (c * x₁) 0 := by
  have h1 : HasDerivAt (fun t : ℝ ↦ s₀ + t) (0 + 1) 0 :=
    (hasDerivAt_const (0 : ℝ) s₀).add (hasDerivAt_id 0)
  exact (((hasDerivAt_const 0 a).add ((h1.const_mul c).mul_const x₁)).add
    (hasDerivAt_const 0 c₀)).congr_deriv (by ring)

/-- First-order time derivative of `affineParamDeformation p₀ hsx hsy j t y` at $t = 0$ equals
`affineParamVelocity p₀ hsx hsy j y` for every $j \in \mathrm{Fin}\,5$ and $\mathbf{y} \in
\mathbb{R}^2$. -/
theorem hasDerivAt_affineParamDeformation (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5) (y : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun t : ℝ ↦ affineParamDeformation p₀ hsx hsy j t y)
      (affineParamVelocity p₀ hsx hsy j y) 0 := by
  set x := (affineAtomEquiv p₀ hsx hsy).symm y
  fin_cases j
  · refine hasDerivAt_of_coords_fin2 ?_ ?_
    · simp only [Fin.zero_eta, affineParamDeformation_def, AffineAtomParams.updateParam_zero_idx,
        affineAtomMap_zero_coord, affineParamVelocity_def, affineAtomDerivMatrix,
        affineAtomCenterDeriv, add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply]
      simpa only [mul_assoc] using
        hasDerivAt_cos_sin_lin p₀.theta (p₀.scaleX * x 0) (p₀.scaleY * x 1) (p₀.center 0)
    · simp only [Fin.zero_eta, affineParamDeformation_def, AffineAtomParams.updateParam_zero_idx,
        affineAtomMap_one_coord, affineParamVelocity_def, affineAtomDerivMatrix,
        affineAtomCenterDeriv, add_zero, Matrix.toLpLin_apply, Matrix.mulVec, dotProduct,
        Fin.sum_univ_two, Matrix.of_apply]
      have h :=
        hasDerivAt_cos_sin_lin p₀.theta (p₀.scaleY * x 1) (-(p₀.scaleX * x 0)) (p₀.center 1)
      exact (h.congr_of_eventuallyEq (Filter.Eventually.of_forall fun _ ↦ by dsimp only; ring))
        |>.congr_deriv (by ring)
  · refine hasDerivAt_of_coords_fin2 ?_ ?_ <;>
      simp only [Fin.mk_one, affineParamDeformation_def, AffineAtomParams.updateParam_one_idx,
        affineAtomMap_zero_coord, affineAtomMap_one_coord, affineParamVelocity_def,
        affineAtomDerivMatrix, affineAtomCenterDeriv, add_zero, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, rotClockMatrix_zero_zero,
        rotClockMatrix_zero_one, rotClockMatrix_one_zero, rotClockMatrix_one_one,
        scaleDiagMatrix_zero_zero, scaleDiagMatrix_zero_one, scaleDiagMatrix_one_zero,
        scaleDiagMatrix_one_one]
    · exact (hasDerivAt_affine_lin_left (Real.cos p₀.theta) p₀.scaleX (x 0)
        (Real.sin p₀.theta * p₀.scaleY * x 1) (p₀.center 0)).congr_deriv (by ring)
    · exact (hasDerivAt_affine_lin_left (-Real.sin p₀.theta) p₀.scaleX (x 0)
        (Real.cos p₀.theta * p₀.scaleY * x 1) (p₀.center 1)).congr_deriv (by ring)
  · refine hasDerivAt_of_coords_fin2 ?_ ?_ <;>
      simp only [Fin.reduceFinMk, affineParamDeformation_def, AffineAtomParams.updateParam_two_idx,
        affineAtomMap_zero_coord, affineAtomMap_one_coord, affineParamVelocity_def,
        affineAtomDerivMatrix, affineAtomCenterDeriv, add_zero, Matrix.toLpLin_apply,
        Matrix.mulVec, dotProduct, Fin.sum_univ_two, Matrix.mul_apply, rotClockMatrix_zero_zero,
        rotClockMatrix_zero_one, rotClockMatrix_one_zero, rotClockMatrix_one_one,
        scaleDiagMatrix_zero_zero, scaleDiagMatrix_zero_one, scaleDiagMatrix_one_zero,
        scaleDiagMatrix_one_one]
    · exact (hasDerivAt_affine_lin_right (Real.cos p₀.theta * p₀.scaleX * x 0)
        (Real.sin p₀.theta) p₀.scaleY (x 1) (p₀.center 0)).congr_deriv (by ring)
    · exact (hasDerivAt_affine_lin_right (-Real.sin p₀.theta * p₀.scaleX * x 0)
        (Real.cos p₀.theta) p₀.scaleY (x 1) (p₀.center 1)).congr_deriv (by ring)
  · simp only [Fin.reduceFinMk, affineParamDeformation_three_eq, affineParamVelocity_three_eq]
    exact hasDerivAt_dirTranslationMap (EuclideanSpace.single (0 : Fin 2) 1) y 0
  · simp only [Fin.reduceFinMk, affineParamDeformation_four_eq, affineParamVelocity_four_eq]
    exact hasDerivAt_dirTranslationMap (EuclideanSpace.single (1 : Fin 2) 1) y 0

/-- Global `C^∞` smoothness of `affineParamVelocity p₀ hsx hsy j`. -/
theorem contDiff_affineParamVelocity (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5) :
    ContDiff ℝ ∞ (affineParamVelocity p₀ hsx hsy j) := by
  have hsymm : ContDiff ℝ ∞ ((affineAtomEquiv p₀ hsx hsy).symm :
      EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) := by
    change ContDiff ℝ ∞ (fun y ↦
      (affineAtomInvLinearMatrix p₀).toEuclideanLin.toContinuousLinearMap (y - p₀.center))
    exact (affineAtomInvLinearMatrix p₀).toEuclideanLin.toContinuousLinearMap.contDiff.comp
      (contDiff_id.sub contDiff_const)
  change ContDiff ℝ ∞ (fun y ↦
    (affineAtomDerivMatrix p₀ j).toEuclideanLin.toContinuousLinearMap
      ((affineAtomEquiv p₀ hsx hsy).symm y) + affineAtomCenterDeriv j)
  exact ((affineAtomDerivMatrix p₀ j).toEuclideanLin.toContinuousLinearMap.contDiff.comp
    hsymm).add contDiff_const

private lemma contDiff_paramCoord (k : Fin 5) (p₀ : AffineAtomParams) (j : Fin 5) :
    ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      affineAtomParamsEquiv (p₀.updateParam j q.1) k) := by
  simp_rw [affineAtomParamsEquiv_updateParam, Pi.add_apply]
  by_cases hkj : k = j
  · subst hkj; simpa using contDiff_const.add contDiff_fst
  · simpa [Pi.single_eq_of_ne hkj] using contDiff_const

/-- Joint `C^∞` smoothness of `(t, y) ↦ affineParamDeformation p₀ hsx hsy j t y`. -/
theorem contDiff_uncurry_affineParamDeformation (p₀ : AffineAtomParams)
    (hsx : p₀.scaleX ≠ 0) (hsy : p₀.scaleY ≠ 0) (j : Fin 5) :
    ContDiff ℝ ∞ (Function.uncurry (affineParamDeformation p₀ hsx hsy j)) := by
  have hsymm : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (affineAtomEquiv p₀ hsx hsy).symm q.2) := by
    change ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (affineAtomInvLinearMatrix p₀).toEuclideanLin.toContinuousLinearMap (q.2 - p₀.center))
    exact (affineAtomInvLinearMatrix p₀).toEuclideanLin.toContinuousLinearMap.contDiff.comp
      (contDiff_snd.sub contDiff_const)
  have hx0 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (affineAtomEquiv p₀ hsx hsy).symm q.2 0) :=
    (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hsymm
  have hx1 : ContDiff ℝ ∞ (fun q : ℝ × EuclideanSpace ℝ (Fin 2) ↦
      (affineAtomEquiv p₀ hsx hsy).symm q.2 1) :=
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.comp hsymm
  refine contDiff_of_coords_fin2 ?_ ?_
  · simp_rw [Function.uncurry, affineParamDeformation_def, affineAtomMap_zero_coord]
    exact ((((Real.contDiff_cos.comp (contDiff_paramCoord 0 p₀ j)).mul
      (contDiff_paramCoord 1 p₀ j)).mul hx0).add
      (((Real.contDiff_sin.comp (contDiff_paramCoord 0 p₀ j)).mul
      (contDiff_paramCoord 2 p₀ j)).mul hx1)).add (contDiff_paramCoord 3 p₀ j)
  · simp_rw [Function.uncurry, affineParamDeformation_def, affineAtomMap_one_coord]
    exact ((((Real.contDiff_sin.comp (contDiff_paramCoord 0 p₀ j)).neg.mul
      (contDiff_paramCoord 1 p₀ j)).mul hx0).add
      (((Real.contDiff_cos.comp (contDiff_paramCoord 0 p₀ j)).mul
      (contDiff_paramCoord 2 p₀ j)).mul hx1)).add (contDiff_paramCoord 4 p₀ j)

end FiveParameterEulerianDeformation

/-! ### 6. Rounded-Rectangle Meta-Atom Geometry and Corner Fillet Tangency -/

section RoundedRectangleGeometry

/-- Inner rectangular core $[-(L_x/2 - R), L_x/2 - R] \times [-(L_y/2 - R), L_y/2 - R]$ of fillet
centers for a rounded-rectangle scatterer of width $L_x$, height $L_y$, and corner fillet radius
$R$. -/
def roundedRectCore (Lx Ly R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | |x 0| ≤ Lx / 2 - R ∧ |x 1| ≤ Ly / 2 - R}

lemma roundedRectCore_def (Lx Ly R : ℝ) :
    roundedRectCore Lx Ly R = {x | |x 0| ≤ Lx / 2 - R ∧ |x 1| ≤ Ly / 2 - R} := rfl
@[simp, grind =] lemma mem_roundedRectCore_iff (Lx Ly R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ roundedRectCore Lx Ly R ↔ |x 0| ≤ Lx / 2 - R ∧ |x 1| ≤ Ly / 2 - R := Iff.rfl

/-- Rounded-rectangle scatterer cross-section $\Omega_{\mathrm{rr}}(L_x, L_y, R)$, defined as the
Minkowski sum of `roundedRectCore Lx Ly R` with the closed Euclidean disk of radius $R$. -/
def roundedRectDomain (Lx Ly R : ℝ) : Set (EuclideanSpace ℝ (Fin 2)) :=
  {x | ∃ y ∈ roundedRectCore Lx Ly R, ‖x - y‖ ≤ R}

lemma roundedRectDomain_def (Lx Ly R : ℝ) :
    roundedRectDomain Lx Ly R = {x | ∃ y ∈ roundedRectCore Lx Ly R, ‖x - y‖ ≤ R} := rfl
@[simp, grind =] lemma mem_roundedRectDomain_iff (Lx Ly R : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    x ∈ roundedRectDomain Lx Ly R ↔ ∃ y ∈ roundedRectCore Lx Ly R, ‖x - y‖ ≤ R := Iff.rfl

/-- `roundedRectDomain Lx Ly R` coincides with the Minkowski sum
`roundedRectCore Lx Ly R + Metric.closedBall 0 R`. -/
theorem roundedRectDomain_eq_add_closedBall (Lx Ly R : ℝ) :
    roundedRectDomain Lx Ly R =
      roundedRectCore Lx Ly R + closedBall (0 : EuclideanSpace ℝ (Fin 2)) R := by
  ext x; simp only [mem_roundedRectDomain_iff, Set.mem_add, mem_closedBall_zero_iff]
  exact ⟨fun ⟨y, hy, hxy⟩ ↦ ⟨y, hy, x - y, hxy, add_sub_cancel y x⟩,
    fun ⟨y, hy, _, hz, hxz⟩ ↦ hxz ▸ ⟨y, hy, by simpa using hz⟩⟩

/-- Closedness of `roundedRectCore Lx Ly R`. -/
theorem isClosed_roundedRectCore (Lx Ly R : ℝ) : IsClosed (roundedRectCore Lx Ly R) := by
  have hc0 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 0|) :=
    ((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).abs
  have hc1 : Continuous (fun x : EuclideanSpace ℝ (Fin 2) ↦ |x 1|) :=
    ((EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).continuous).abs
  exact (isClosed_le hc0 continuous_const).inter (isClosed_le hc1 continuous_const)

/-- Boundedness of `roundedRectCore Lx Ly R`. -/
theorem isBounded_roundedRectCore (Lx Ly R : ℝ) :
    Bornology.IsBounded (roundedRectCore Lx Ly R) := by
  rw [Metric.isBounded_iff_subset_closedBall 0]
  set B := max 0 (Lx / 2 - R) + max 0 (Ly / 2 - R)
  refine ⟨B, fun x hx ↦ ?_⟩
  rw [mem_closedBall_zero_iff]
  rcases hx with ⟨hx0, hx1⟩
  have hle0 : |x 0| ≤ max 0 (Lx / 2 - R) := hx0.trans (le_max_right _ _)
  have hle1 : |x 1| ≤ max 0 (Ly / 2 - R) := hx1.trans (le_max_right _ _)
  have hB0 : 0 ≤ max 0 (Lx / 2 - R) := le_max_left _ _
  have hB1 : 0 ≤ max 0 (Ly / 2 - R) := le_max_left _ _
  have hsq0 : x 0 ^ 2 ≤ (max 0 (Lx / 2 - R)) ^ 2 := by
    rw [← sq_abs (x 0)]; exact pow_le_pow_left₀ (abs_nonneg _) hle0 2
  have hsq1 : x 1 ^ 2 ≤ (max 0 (Ly / 2 - R)) ^ 2 := by
    rw [← sq_abs (x 1)]; exact pow_le_pow_left₀ (abs_nonneg _) hle1 2
  have hsq : ‖x‖ ^ 2 ≤ B ^ 2 := by
    rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]; dsimp only [B]; nlinarith
  nlinarith [norm_nonneg x]

/-- Compactness of `roundedRectCore Lx Ly R`. -/
theorem isCompact_roundedRectCore (Lx Ly R : ℝ) : IsCompact (roundedRectCore Lx Ly R) :=
  Metric.isCompact_of_isClosed_isBounded (isClosed_roundedRectCore Lx Ly R)
    (isBounded_roundedRectCore Lx Ly R)

/-- Convexity of `roundedRectCore Lx Ly R`. -/
theorem convex_roundedRectCore (Lx Ly R : ℝ) : Convex ℝ (roundedRectCore Lx Ly R) := by
  intro x hx y hy a b ha hb hab
  have hcoord : ∀ (i : Fin 2) (M : ℝ), |x i| ≤ M → |y i| ≤ M → |(a • x + b • y) i| ≤ M := by
    intro i M hxi hyi
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
    calc |a * x i + b * y i|
        ≤ |a * x i| + |b * y i| := abs_add_le _ _
      _ = a * |x i| + b * |y i| := by rw [abs_mul, abs_mul, abs_of_nonneg ha, abs_of_nonneg hb]
      _ ≤ a * M + b * M :=
          add_le_add (mul_le_mul_of_nonneg_left hxi ha) (mul_le_mul_of_nonneg_left hyi hb)
      _ = M := by linear_combination M * hab
  exact ⟨hcoord 0 _ hx.1 hy.1, hcoord 1 _ hx.2 hy.2⟩

/-- Compactness of `roundedRectDomain Lx Ly R`. -/
theorem isCompact_roundedRectDomain (Lx Ly R : ℝ) : IsCompact (roundedRectDomain Lx Ly R) := by
  rw [roundedRectDomain_eq_add_closedBall]
  have hprod : IsCompact (roundedRectCore Lx Ly R ×ˢ closedBall (0 : EuclideanSpace ℝ (Fin 2)) R) :=
    (isCompact_roundedRectCore Lx Ly R).prod (isCompact_closedBall 0 R)
  simpa [Set.image2_add] using hprod.image continuous_add

/-- Convexity of `roundedRectDomain Lx Ly R`. -/
theorem convex_roundedRectDomain (Lx Ly R : ℝ) : Convex ℝ (roundedRectDomain Lx Ly R) := by
  rw [roundedRectDomain_eq_add_closedBall]
  exact (convex_roundedRectCore Lx Ly R).add (convex_closedBall 0 R)

/-- Every point of `roundedRectDomain Lx Ly R` (for $R \ge 0$) lies inside the bounding rectangle
$[-L_x/2, L_x/2] \times [-L_y/2, L_y/2]$. -/
theorem roundedRectDomain_subset_box {Lx Ly R : ℝ} (hR : 0 ≤ R) :
    roundedRectDomain Lx Ly R ⊆ {x | |x 0| ≤ Lx / 2 ∧ |x 1| ≤ Ly / 2} := by
  rintro x ⟨y, ⟨hy0, hy1⟩, hxy⟩
  have hcoord : ∀ i : Fin 2, |x i - y i| ≤ max 0 R := fun i ↦
    ((by simpa [Real.norm_eq_abs] using PiLp.norm_apply_le (x - y) i : |x i - y i| ≤ ‖x - y‖).trans
      hxy).trans (le_max_right 0 R)
  have hd0 : |x 0 - y 0| ≤ R := (hcoord 0).trans_eq (max_eq_right hR)
  have hd1 : |x 1 - y 1| ≤ R := (hcoord 1).trans_eq (max_eq_right hR)
  exact ⟨(by ring_nf : |x 0| = |(x 0 - y 0) + y 0|).trans_le ((abs_add_le _ _).trans (by linarith)),
    (by ring_nf : |x 1| = |(x 1 - y 1) + y 1|).trans_le ((abs_add_le _ _).trans (by linarith))⟩

/-- When $0 < R$, $2 R \le L_x$, and $2 R \le L_y$, `roundedRectDomain Lx Ly R` has nonempty
interior (containing the open disk `ball 0 R`). -/
theorem nonempty_interior_roundedRectDomain {Lx Ly R : ℝ}
    (hR : 0 < R) (hLx : 2 * R ≤ Lx) (hLy : 2 * R ≤ Ly) :
    (interior (roundedRectDomain Lx Ly R)).Nonempty := by
  have h0core : (0 : EuclideanSpace ℝ (Fin 2)) ∈ roundedRectCore Lx Ly R := by
    simp only [mem_roundedRectCore_iff, PiLp.zero_apply, abs_zero]
    exact ⟨by linarith, by linarith⟩
  have hsub : ball (0 : EuclideanSpace ℝ (Fin 2)) R ⊆ roundedRectDomain Lx Ly R := fun x hx ↦
    ⟨0, h0core, by simpa using (mem_ball_zero_iff.mp hx).le⟩
  exact ⟨0, interior_maximal hsub isOpen_ball (mem_ball_self hR)⟩

/-- Geometric tangency of the circle `sphere c R` to the horizontal line $y = y_0$, defined by the
existence of a unique intersection point. -/
def IsTangentToHorizontalLine (c : EuclideanSpace ℝ (Fin 2)) (R y₀ : ℝ) : Prop :=
  ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ sphere c R ∧ p 1 = y₀

lemma isTangentToHorizontalLine_def (c : EuclideanSpace ℝ (Fin 2)) (R y₀ : ℝ) :
    IsTangentToHorizontalLine c R y₀ ↔
      ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ sphere c R ∧ p 1 = y₀ := Iff.rfl

/-- Geometric tangency of the circle `sphere c R` to the vertical line $x = x_0$, defined by the
existence of a unique intersection point. -/
def IsTangentToVerticalLine (c : EuclideanSpace ℝ (Fin 2)) (R x₀ : ℝ) : Prop :=
  ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ sphere c R ∧ p 0 = x₀

lemma isTangentToVerticalLine_def (c : EuclideanSpace ℝ (Fin 2)) (R x₀ : ℝ) :
    IsTangentToVerticalLine c R x₀ ↔
      ∃! p : EuclideanSpace ℝ (Fin 2), p ∈ sphere c R ∧ p 0 = x₀ := Iff.rfl

private lemma mem_sphere_fin2_iff_sq {c p : EuclideanSpace ℝ (Fin 2)} {R : ℝ} (hR : 0 ≤ R) :
    p ∈ sphere c R ↔ (p 0 - c 0) ^ 2 + (p 1 - c 1) ^ 2 = R ^ 2 := by
  rw [mem_sphere, dist_eq_norm, ← sq_eq_sq₀ (norm_nonneg _) hR,
    EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two]
  simp

private lemma unique_quad_root_iff {a b R : ℝ} (hR : 0 < R) :
    (∃! t : ℝ, (t - a) ^ 2 + b ^ 2 = R ^ 2) ↔ |b| = R := by
  constructor
  · rintro ⟨t, ht, huniq⟩
    have hle : b ^ 2 ≤ R ^ 2 := by nlinarith [sq_nonneg (t - a)]
    by_contra hne
    have hlt : b ^ 2 < R ^ 2 := lt_of_le_of_ne hle fun heq ↦ hne <| by
      have := congrArg Real.sqrt heq
      rwa [Real.sqrt_sq_eq_abs, Real.sqrt_sq hR.le] at this
    set δ := Real.sqrt (R ^ 2 - b ^ 2)
    have hδ_pos : 0 < δ := Real.sqrt_pos.mpr (sub_pos.mpr hlt)
    have hδ_sq : δ ^ 2 = R ^ 2 - b ^ 2 := Real.sq_sqrt (sub_nonneg.mpr hle)
    have h1 : (a + δ - a) ^ 2 + b ^ 2 = R ^ 2 := by linarith
    have h2 : (a - δ - a) ^ 2 + b ^ 2 = R ^ 2 := by linarith
    have heq : a + δ = a - δ := (huniq (a + δ) h1).trans (huniq (a - δ) h2).symm
    linarith
  · intro habs
    have hsq : b ^ 2 = R ^ 2 := by rw [← sq_abs, habs]
    refine ⟨a, by linarith, fun t ht ↦ ?_⟩
    nlinarith [sq_nonneg (t - a)]

/-- For $R > 0$, the circle `sphere c R` is tangent to the horizontal line $y = y_0$ if and only if
$|c_1 - y_0| = R$. -/
@[simp, grind =] theorem isTangentToHorizontalLine_iff {c : EuclideanSpace ℝ (Fin 2)} {R y₀ : ℝ}
    (hR : 0 < R) :
    IsTangentToHorizontalLine c R y₀ ↔ |c 1 - y₀| = R := by
  rw [← abs_sub_comm y₀ (c 1), ← unique_quad_root_iff (a := c 0) hR]
  constructor
  · rintro ⟨p, ⟨hp_sph, hp1⟩, hp_uniq⟩
    rw [mem_sphere_fin2_iff_sq hR.le, hp1] at hp_sph
    refine ⟨p 0, hp_sph, fun t ht ↦ ?_⟩
    have hp' : WithLp.toLp 2 ![t, y₀] = p := hp_uniq (WithLp.toLp 2 ![t, y₀])
      ⟨(mem_sphere_fin2_iff_sq hR.le).mpr (by simpa using ht), rfl⟩
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) hp'
  · rintro ⟨t, ht, ht_uniq⟩
    refine ⟨WithLp.toLp 2 ![t, y₀],
      ⟨(mem_sphere_fin2_iff_sq hR.le).mpr (by simpa using ht), rfl⟩, ?_⟩
    rintro p ⟨hp_sph, hp1⟩
    rw [mem_sphere_fin2_iff_sq hR.le, hp1] at hp_sph
    have hp0 : p 0 = t := ht_uniq (p 0) hp_sph
    ext i; fin_cases i
    · exact hp0
    · exact hp1

/-- For $R > 0$, the circle `sphere c R` is tangent to the vertical line $x = x_0$ if and only if
$|c_0 - x_0| = R$. -/
@[simp, grind =] theorem isTangentToVerticalLine_iff {c : EuclideanSpace ℝ (Fin 2)} {R x₀ : ℝ}
    (hR : 0 < R) :
    IsTangentToVerticalLine c R x₀ ↔ |c 0 - x₀| = R := by
  rw [← abs_sub_comm x₀ (c 0), ← unique_quad_root_iff (a := c 1) hR]
  constructor
  · rintro ⟨p, ⟨hp_sph, hp0⟩, hp_uniq⟩
    rw [mem_sphere_fin2_iff_sq hR.le, hp0, add_comm] at hp_sph
    refine ⟨p 1, hp_sph, fun t ht ↦ ?_⟩
    have hmem : (WithLp.toLp 2 ![x₀, t] : EuclideanSpace ℝ (Fin 2)) ∈ sphere c R := by
      rw [mem_sphere_fin2_iff_sq hR.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    have hp' : WithLp.toLp 2 ![x₀, t] = p := hp_uniq (WithLp.toLp 2 ![x₀, t]) ⟨hmem, rfl⟩
    exact congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 1) hp'
  · rintro ⟨t, ht, ht_uniq⟩
    have hmem : (WithLp.toLp 2 ![x₀, t] : EuclideanSpace ℝ (Fin 2)) ∈ sphere c R := by
      rw [mem_sphere_fin2_iff_sq hR.le]
      simp only [Matrix.cons_val_zero, Matrix.cons_val_one]; linarith
    refine ⟨WithLp.toLp 2 ![x₀, t], ⟨hmem, rfl⟩, ?_⟩
    rintro p ⟨hp_sph, hp0⟩
    rw [mem_sphere_fin2_iff_sq hR.le, hp0, add_comm] at hp_sph
    have hp1 : p 1 = t := ht_uniq (p 1) hp_sph
    ext i; fin_cases i
    · exact hp0
    · exact hp1

/-- Geometrically consistent top-right corner fillet center $(L_x/2 - R, L_y/2 - R)$ for a
rectangle centered at the origin with width $L_x$ and height $L_y$. -/
def topRightFilletCenter (Lx Ly R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Lx / 2 - R, Ly / 2 - R]

lemma topRightFilletCenter_def (Lx Ly R : ℝ) :
    topRightFilletCenter Lx Ly R = WithLp.toLp 2 ![Lx / 2 - R, Ly / 2 - R] := rfl
@[simp, grind =] lemma topRightFilletCenter_zero_coord (Lx Ly R : ℝ) :
    topRightFilletCenter Lx Ly R 0 = Lx / 2 - R := rfl
@[simp, grind =] lemma topRightFilletCenter_one_coord (Lx Ly R : ℝ) :
    topRightFilletCenter Lx Ly R 1 = Ly / 2 - R := rfl

/-- Top-right fillet center coordinates $(L_x/2 - R, L_y - R)$ as stated in the rounded-rectangle
case-study specification. -/
def paperStatedFilletCenter (Lx Ly R : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Lx / 2 - R, Ly - R]

lemma paperStatedFilletCenter_def (Lx Ly R : ℝ) :
    paperStatedFilletCenter Lx Ly R = WithLp.toLp 2 ![Lx / 2 - R, Ly - R] := rfl
@[simp, grind =] lemma paperStatedFilletCenter_zero_coord (Lx Ly R : ℝ) :
    paperStatedFilletCenter Lx Ly R 0 = Lx / 2 - R := rfl
@[simp, grind =] lemma paperStatedFilletCenter_one_coord (Lx Ly R : ℝ) :
    paperStatedFilletCenter Lx Ly R 1 = Ly - R := rfl

/-- For every $R > 0$, the circle centered at `topRightFilletCenter Lx Ly R` of radius $R$ is
simultaneously tangent to both the right edge $x = L_x/2$ and the top edge $y = L_y/2$. -/
theorem topRightFilletCenter_tangent_top_and_right (Lx Ly : ℝ) {R : ℝ} (hR : 0 < R) :
    IsTangentToVerticalLine (topRightFilletCenter Lx Ly R) R (Lx / 2) ∧
      IsTangentToHorizontalLine (topRightFilletCenter Lx Ly R) R (Ly / 2) := by
  rw [isTangentToVerticalLine_iff hR, isTangentToHorizontalLine_iff hR]
  simp [abs_of_pos hR]

/-- **Corner Fillet Tangency Statement Discrepancy**: at the benchmark dimensions $L_x = 660$,
$L_y = 200$, $R = L_x / 8$, the circle of radius $R$ centered at `paperStatedFilletCenter Lx Ly R`
is **not** tangent to the horizontal top edge $y = L_y / 2$. -/
theorem not_isTangentToHorizontalLine_paperStatedFilletCenter_benchmark :
    let Lx : ℝ := 660
    let Ly : ℝ := 200
    let R : ℝ := Lx / 8
    ¬ IsTangentToHorizontalLine (paperStatedFilletCenter Lx Ly R) R (Ly / 2) := by
  dsimp only
  rw [isTangentToHorizontalLine_iff (by norm_num)]
  norm_num

/-- At the benchmark dimensions $L_x = 660$, $L_y = 200$, $R = L_x / 8$, the circle of radius $R$
centered at `paperStatedFilletCenter Lx Ly R` intersects the top edge $y = L_y / 2$ in two
distinct points rather than tangentially. -/
theorem exists_two_intersections_paperStatedFilletCenter_benchmark :
    let Lx : ℝ := 660
    let Ly : ℝ := 200
    let R : ℝ := Lx / 8
    ∃ p₁ p₂ : EuclideanSpace ℝ (Fin 2),
      p₁ ≠ p₂ ∧
      p₁ ∈ sphere (paperStatedFilletCenter Lx Ly R) R ∧ p₁ 1 = Ly / 2 ∧
      p₂ ∈ sphere (paperStatedFilletCenter Lx Ly R) R ∧ p₂ 1 = Ly / 2 := by
  dsimp only
  set Lx : ℝ := 660
  set Ly : ℝ := 200
  set R : ℝ := Lx / 8
  set c := paperStatedFilletCenter Lx Ly R
  set δ := Real.sqrt (R ^ 2 - (Ly / 2 - c 1) ^ 2)
  have hrad : 0 < R ^ 2 - (Ly / 2 - c 1) ^ 2 := by
    simp only [c, paperStatedFilletCenter_one_coord, Lx, Ly, R]; norm_num
  have hδ_pos : 0 < δ := Real.sqrt_pos.mpr hrad
  have hδ_sq : δ ^ 2 = R ^ 2 - (Ly / 2 - c 1) ^ 2 := Real.sq_sqrt hrad.le
  refine ⟨WithLp.toLp 2 ![c 0 + δ, Ly / 2], WithLp.toLp 2 ![c 0 - δ, Ly / 2], ?_, ?_, rfl, ?_, rfl⟩
  · intro heq
    have h0 := congrArg (fun z : EuclideanSpace ℝ (Fin 2) ↦ z 0) heq
    change c 0 + δ = c 0 - δ at h0
    linarith
  · rw [mem_sphere_fin2_iff_sq (by positivity)]
    change (c 0 + δ - c 0) ^ 2 + (Ly / 2 - c 1) ^ 2 = R ^ 2
    linarith
  · rw [mem_sphere_fin2_iff_sq (by positivity)]
    change (c 0 - δ - c 0) ^ 2 + (Ly / 2 - c 1) ^ 2 = R ^ 2
    linarith

end RoundedRectangleGeometry

end Papers.arxiv_2603_15210

end

end
