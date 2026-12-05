module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zuwei Huang, Pingchuan Ma, Peng Yu, Takao
   Koyama, Luolei Zhang, Chongjin Zhao, Mingxin Chu, "efficient matrix-free gauss-newton
   traveltime tomography on full-metric deformed grids", arXiv:2609.14982,
   https://arxiv.org/abs/2609.14982v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Full-Metric Eikonal State, Frozen Tangent Transport, and Analytical Deformed-Grid Solutions

Formalization of the continuous full-metric Eikonal formulation, frozen sensitivity linearization,
characteristic causality versus componentwise ordering, and analytical terrain-conforming
manufactured solutions from `arXiv:2609.14982v1`.

## Main declarations

* `Papers.arxiv_2609_14982.eikonalResidualPhys`,
  `Papers.arxiv_2609_14982.pointSourceBaseTraveltime`,
  `Papers.arxiv_2609_14982.pointSourceFactorization`,
  `Papers.arxiv_2609_14982.gradient_pointSourceFactorization`,
  `Papers.arxiv_2609_14982.homogeneous_pointSource_solves_eikonal`: physical isotropic Eikonal
  residual, multiplicative point-source factorization $T_\alpha = T_{0,\alpha}\tau_\alpha$, product
  gradient formula away from the source, and verification for homogeneous slowness $s_0 \ge 0$.
* `Papers.arxiv_2609_14982.jacobianMatrix`, `Papers.arxiv_2609_14982.metricFromJacobian`,
  `Papers.arxiv_2609_14982.metricFromJacobian_symm`,
  `Papers.arxiv_2609_14982.metricFromJacobian_posDef`,
  `Papers.arxiv_2609_14982.metric_eikonal_quadForm_eq_phys_norm_sq`,
  `Papers.arxiv_2609_14982.covariantBasis`, `Papers.arxiv_2609_14982.reciprocalBasis`,
  `Papers.arxiv_2609_14982.inner_reciprocal_covariant`,
  `Papers.arxiv_2609_14982.metricFromJacobian_eq_inner_reciprocal`: boundary-conforming Jacobian
  $J$, symmetric positive-definite full metric $G = J^{-1} J^{-T}$, chain-rule equivalence with the
  physical Eikonal quadratic form, biorthogonality $\mathbf{g}^i \cdot \mathbf{g}_j = \delta_j^i$,
  and metric entries $G_{ij} = \mathbf{g}^i \cdot \mathbf{g}^j$.
* `Papers.arxiv_2609_14982.metricEikonalResidual`,
  `Papers.arxiv_2609_14982.characteristicVec`,
  `Papers.arxiv_2609_14982.hasDerivAt_metricEikonalResidual`,
  `Papers.arxiv_2609_14982.satisfiesFrozenTangent`,
  `Papers.arxiv_2609_14982.slownessPerturb_eq_neg_sq_mul`: full-metric Eikonal residual
  $\mathcal{E}(T, s)$, metric-weighted characteristic vector
  $\mathbf{a} = G\nabla_{\boldsymbol{\xi}} T$, first variation at fixed geometry, frozen tangent
  transport equation $\mathbf{a}\cdot\nabla_{\boldsymbol{\xi}}\delta T = s\,\delta s$, and
  velocity-to-slowness perturbation identities.
* `Papers.arxiv_2609_14982.hasDerivAt_traveltime_along_characteristic`,
  `Papers.arxiv_2609_14982.strictMono_traveltime_along_characteristic`,
  `Papers.arxiv_2609_14982.characteristic_injective_of_strictMono`,
  `Papers.arxiv_2609_14982.orthogonal_characteristic_component_sign`,
  `Papers.arxiv_2609_14982.coordinate_reversal_iff`: strict monotonicity of traveltime along
  characteristics $d\boldsymbol{\xi}/d\tau = \mathbf{a}$ (excluding closed physical loops)
  contrasted with componentwise reversal $T_\xi a^\xi < 0$ on nonorthogonal grids.
* `Papers.arxiv_2609_14982.topographyHeight`,
  `Papers.arxiv_2609_14982.terrainConformingMap`,
  `Papers.arxiv_2609_14982.jacobianMatrix_terrainConformingMap`,
  `Papers.arxiv_2609_14982.det_terrainJacobianMatrix`,
  `Papers.arxiv_2609_14982.det_terrainJacobianMatrix_pos`,
  `Papers.arxiv_2609_14982.pointwiseCrossMetricCoupling`,
  `Papers.arxiv_2609_14982.linearSlownessPerturb`,
  `Papers.arxiv_2609_14982.exactManufacturedTangent`,
  `Papers.arxiv_2609_14982.exactManufacturedTangent_satisfiesFrozenTangent`: analytical
  terrain-conforming map, Jacobian determinant positivity for $|A| < H$, cross-metric coupling
  $\mu_G$, and verification that $\delta T_{\mathrm{ex}}$ solves the frozen tangent PDE.

## Source correspondence

* Section 2.1 (`\label{first-arrival-state-equation-and-point-source-factorization}`, Eq. 1–2):
  `eikonalResidualPhys`, `pointSourceBaseTraveltime`, `pointSourceFactorization`,
  `gradient_pointSourceFactorization`, `homogeneous_pointSource_solves_eikonal`.
* Section 2.2 (`\label{boundary-conforming-coordinates-and-the-full-metric}`, Eq. 3–5):
  `jacobianMatrix`, `metricFromJacobian`, `metricFromJacobian_symm`, `metricFromJacobian_posDef`,
  `metric_eikonal_quadForm_eq_phys_norm_sq`, `covariantBasis`, `reciprocalBasis`,
  `inner_reciprocal_covariant`, `metricFromJacobian_eq_inner_reciprocal`.
* Section 2.3 (`\label{continuous-linearization-at-fixed-geometry}`, Eq. 6–8):
  `metricEikonalResidual`, `characteristicVec`, `hasDerivAt_metricEikonalResidual`,
  `satisfiesFrozenTangent`, `slownessPerturb_eq_neg_sq_mul`.
* Section 2.4 (`\label{physical-characteristic-causality-versus-componentwise-monotonicity}`,
  Eq. 9–12): `hasDerivAt_traveltime_along_characteristic`,
  `strictMono_traveltime_along_characteristic`, `characteristic_injective_of_strictMono`,
  `orthogonal_characteristic_component_sign`, `sum_grad_mul_characteristic_eq_sq`,
  `coordinate_reversal_iff`.
* Section 5.1 (`\label{accuracy-and-discrete-consistency-on-a-deformed-grid}`, Eq. 34–39):
  `topographyHeight`, `terrainConformingMap`, `jacobianMatrix_terrainConformingMap`,
  `det_terrainJacobianMatrix`, `det_terrainJacobianMatrix_pos`, `pointwiseCrossMetricCoupling`,
  `linearSlownessPerturb`, `exactManufacturedTangent`,
  `exactManufacturedTangent_satisfiesFrozenTangent`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2609_14982

open Matrix

/-! ### Section 2.1: First-Arrival State Equation and Point-Source Factorization -/

/-- Physical isotropic Eikonal residual
$\|\nabla_{\mathbf{x}} T(\mathbf{x})\|_2^2 - s(\mathbf{x})^2$. -/
noncomputable def eikonalResidualPhys
    (T : EuclideanSpace ℝ (Fin 3) → ℝ) (s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ‖gradient T x‖ ^ 2 - (s x) ^ 2

/-- Definitional unfolding of `eikonalResidualPhys`. -/
theorem eikonalResidualPhys_def
    (T : EuclideanSpace ℝ (Fin 3) → ℝ) (s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    eikonalResidualPhys T s x = ‖gradient T x‖ ^ 2 - (s x) ^ 2 :=
  rfl

/-- Evaluation of `eikonalResidualPhys` at a point `x`. -/
@[simp]
theorem eikonalResidualPhys_apply
    (T : EuclideanSpace ℝ (Fin 3) → ℝ) (s : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    eikonalResidualPhys T s x = ‖gradient T x‖ ^ 2 - (s x) ^ 2 :=
  rfl

/-- The physical Eikonal residual vanishes at `x` iff `‖gradient T x‖ ^ 2 = (s x) ^ 2`. -/
theorem eikonalResidualPhys_eq_zero_iff
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    {x : EuclideanSpace ℝ (Fin 3)} :
    eikonalResidualPhys T s x = 0 ↔ ‖gradient T x‖ ^ 2 = (s x) ^ 2 :=
  sub_eq_zero

/-- Homogeneous reference point-source traveltime
$T_0(\mathbf{x}) = s_0 \|\mathbf{x} - \mathbf{x}_s\|_2$. -/
noncomputable def pointSourceBaseTraveltime
    (s₀ : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s₀ * ‖x - xₛ‖

/-- Definitional unfolding of `pointSourceBaseTraveltime`. -/
theorem pointSourceBaseTraveltime_def (s₀ : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) :
    pointSourceBaseTraveltime s₀ xₛ x = s₀ * ‖x - xₛ‖ :=
  rfl

/-- Evaluation of `pointSourceBaseTraveltime`. -/
@[simp]
theorem pointSourceBaseTraveltime_apply (s₀ : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) :
    pointSourceBaseTraveltime s₀ xₛ x = s₀ * ‖x - xₛ‖ :=
  rfl

/-- The homogeneous reference traveltime vanishes at the source `xₛ`. -/
theorem pointSourceBaseTraveltime_self (s₀ : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) :
    pointSourceBaseTraveltime s₀ xₛ xₛ = 0 := by
  simp [pointSourceBaseTraveltime]

/-- Multiplicative point-source factorization
$T(\mathbf{x}) = T_0(\mathbf{x})\,\tau(\mathbf{x})$. -/
noncomputable def pointSourceFactorization
    (s₀ : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) (τ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  pointSourceBaseTraveltime s₀ xₛ x * τ x

/-- Definitional unfolding of `pointSourceFactorization`. -/
theorem pointSourceFactorization_def
    (s₀ : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) (τ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    pointSourceFactorization s₀ xₛ τ x = pointSourceBaseTraveltime s₀ xₛ x * τ x :=
  rfl

/-- Evaluation of `pointSourceFactorization`. -/
@[simp]
theorem pointSourceFactorization_apply
    (s₀ : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) (τ : EuclideanSpace ℝ (Fin 3) → ℝ)
    (x : EuclideanSpace ℝ (Fin 3)) :
    pointSourceFactorization s₀ xₛ τ x = pointSourceBaseTraveltime s₀ xₛ x * τ x :=
  rfl

/-- The factored traveltime vanishes at the source `xₛ`. -/
theorem pointSourceFactorization_self
    (s₀ : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) (τ : EuclideanSpace ℝ (Fin 3) → ℝ) :
    pointSourceFactorization s₀ xₛ τ xₛ = 0 := by
  simp [pointSourceFactorization]

private theorem hasGradientAt_norm_sub
    {xₛ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ xₛ) :
    HasGradientAt (fun y ↦ ‖y - xₛ‖) ((‖x - xₛ‖)⁻¹ • (x - xₛ)) x := by
  have hsub : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y - xₛ)
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 3))) x :=
    (hasFDerivAt_id x).sub_const xₛ
  have hsq : HasFDerivAt (fun y ↦ ‖y - xₛ‖ ^ 2) (2 • innerSL ℝ (x - xₛ)) x := by
    simpa using hsub.norm_sq
  have hpos : 0 < ‖x - xₛ‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hx))
  have hsqrt := hsq.sqrt hpos.ne'
  have hfun : (fun y ↦ √(‖y - xₛ‖ ^ 2)) = (fun y ↦ ‖y - xₛ‖) :=
    funext fun y ↦ Real.sqrt_sq (norm_nonneg _)
  rw [hfun] at hsqrt
  rw [hasGradientAt_iff_hasFDerivAt]
  convert hsqrt using 1
  ext v
  have hne : ‖x - xₛ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  simp
  field_simp [hne]

private theorem hasGradientAt_pointSourceBaseTraveltime
    (s₀ : ℝ) {xₛ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ xₛ) :
    HasGradientAt (pointSourceBaseTraveltime s₀ xₛ)
      (s₀ • ((‖x - xₛ‖)⁻¹ • (x - xₛ))) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have h : HasFDerivAt (pointSourceBaseTraveltime s₀ xₛ)
      (s₀ • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
        ((‖x - xₛ‖)⁻¹ • (x - xₛ))) x :=
    (hasGradientAt_norm_sub hx).hasFDerivAt.const_smul s₀
  convert h using 1
  rw [map_smul]

/-- Away from `xₛ`, the Euclidean distance `y ↦ ‖y - xₛ‖` has gradient `‖x - xₛ‖⁻¹ • (x - xₛ)`. -/
theorem gradient_norm_sub {xₛ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ xₛ) :
    gradient (fun y ↦ ‖y - xₛ‖) x = (‖x - xₛ‖)⁻¹ • (x - xₛ) :=
  (hasGradientAt_norm_sub hx).gradient

/-- Product-rule gradient of $T = T_0 \tau$ away from `xₛ` where `τ` is differentiable. -/
theorem gradient_pointSourceFactorization
    {s₀ : ℝ} {xₛ x : EuclideanSpace ℝ (Fin 3)} {τ : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hx : x ≠ xₛ) (hτ : DifferentiableAt ℝ τ x) :
    gradient (pointSourceFactorization s₀ xₛ τ) x =
      τ x • (s₀ • ((‖x - xₛ‖)⁻¹ • (x - xₛ))) +
        pointSourceBaseTraveltime s₀ xₛ x • gradient τ x := by
  have hT0 := hasGradientAt_pointSourceBaseTraveltime s₀ hx
  have hprod : HasFDerivAt (pointSourceFactorization s₀ xₛ τ)
      (pointSourceBaseTraveltime s₀ xₛ x • fderiv ℝ τ x +
        τ x • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
          (s₀ • ((‖x - xₛ‖)⁻¹ • (x - xₛ)))) x :=
    hT0.hasFDerivAt.mul hτ.hasFDerivAt
  rw [hasFDerivAt_iff_hasGradientAt] at hprod
  rw [hprod.gradient, map_add, map_smul, map_smul, LinearIsometryEquiv.symm_apply_apply, add_comm]
  rfl

/-- For homogeneous slowness `s₀ ≥ 0`, $T_0(\mathbf{x}) = s_0 \|\mathbf{x} - \mathbf{x}_s\|_2$
solves the physical Eikonal equation everywhere away from `xₛ`. -/
theorem homogeneous_pointSource_solves_eikonal
    {s₀ : ℝ} (hs₀ : 0 ≤ s₀) {xₛ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ xₛ) :
    eikonalResidualPhys (pointSourceBaseTraveltime s₀ xₛ) (fun _ ↦ s₀) x = 0 := by
  have hne : ‖x - xₛ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [eikonalResidualPhys_apply, (hasGradientAt_pointSourceBaseTraveltime s₀ hx).gradient,
    norm_smul, norm_smul, Real.norm_eq_abs, abs_of_nonneg hs₀, Real.norm_eq_abs,
    abs_inv, abs_norm, inv_mul_cancel₀ hne, mul_one, sub_self]

/-! ### Section 2.2: Boundary-Conforming Coordinates and the Full Metric -/

/-- Jacobian matrix
$J_{ij}(\boldsymbol{\xi}) = \partial \varphi_i / \partial \xi_j(\boldsymbol{\xi})$. -/
noncomputable def jacobianMatrix
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ φ ξ (EuclideanSpace.single j 1) i

/-- Definitional unfolding of `jacobianMatrix`. -/
theorem jacobianMatrix_def
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix φ ξ = Matrix.of fun i j ↦ fderiv ℝ φ ξ (EuclideanSpace.single j 1) i :=
  rfl

/-- Entrywise evaluation of `jacobianMatrix`. -/
@[simp]
theorem jacobianMatrix_apply
    (φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3))
    (ξ : EuclideanSpace ℝ (Fin 3)) (i j : Fin 3) :
    jacobianMatrix φ ξ i j = fderiv ℝ φ ξ (EuclideanSpace.single j 1) i :=
  rfl

/-- Full contravariant metric tensor $G = J^{-1} J^{-T}$. -/
noncomputable def metricFromJacobian (J : Matrix (Fin 3) (Fin 3) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  J⁻¹ * J⁻¹ᵀ

/-- Definitional unfolding of `metricFromJacobian`. -/
theorem metricFromJacobian_def (J : Matrix (Fin 3) (Fin 3) ℝ) :
    metricFromJacobian J = J⁻¹ * J⁻¹ᵀ :=
  rfl

/-- Entrywise formula for `metricFromJacobian`. -/
@[simp]
theorem metricFromJacobian_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    metricFromJacobian J i j = ∑ k : Fin 3, J⁻¹ i k * J⁻¹ j k := by
  simp [metricFromJacobian, Matrix.mul_apply]

/-- Symmetry of $G = J^{-1} J^{-T}$. -/
theorem metricFromJacobian_symm (J : Matrix (Fin 3) (Fin 3) ℝ) :
    (metricFromJacobian J).IsSymm := by
  ext i j; simp [mul_comm]

/-- Quadratic-form identity $\mathbf{z}^T G \mathbf{z} = \|J^{-T} \mathbf{z}\|_2^2$. -/
theorem metricFromJacobian_quadForm
    (J : Matrix (Fin 3) (Fin 3) ℝ) (z : EuclideanSpace ℝ (Fin 3)) :
    (z.ofLp ⬝ᵥ (metricFromJacobian J *ᵥ z.ofLp)) =
      ‖(WithLp.toLp 2 (J⁻¹ᵀ *ᵥ z.ofLp) : EuclideanSpace ℝ (Fin 3))‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp only [Real.norm_eq_abs, sq_abs]
  simp only [metricFromJacobian, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, sq, Finset.mul_sum, mul_assoc, mul_left_comm, mul_comm]
  conv_lhs =>
    arg 2
    ext y
    rw [Finset.sum_comm]
  rw [Finset.sum_comm]

/-- Positive definiteness of $G = J^{-1} J^{-T}$ when `IsUnit J`. -/
theorem metricFromJacobian_posDef
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsUnit J) :
    (metricFromJacobian J).PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos (metricFromJacobian_symm J) fun z hz ↦ ?_
  have hq := metricFromJacobian_quadForm J (WithLp.toLp 2 z)
  simp only [star_trivial]
  rw [hq]
  refine sq_pos_of_pos (norm_pos_iff.mpr fun hzero ↦ hz ?_)
  have hvec : J⁻¹ᵀ *ᵥ z = 0 := congrArg WithLp.ofLp hzero
  have hJdet : IsUnit J.det := (Matrix.isUnit_iff_isUnit_det J).mp hJ
  have hJTdet : IsUnit Jᵀ.det := Matrix.isUnit_det_transpose J hJdet
  have hmul : Jᵀ *ᵥ (J⁻¹ᵀ *ᵥ z) = 0 := by simp [hvec]
  rwa [Matrix.mulVec_mulVec, Matrix.transpose_nonsing_inv,
    Matrix.mul_nonsing_inv _ hJTdet, Matrix.one_mulVec] at hmul

/-- Chain rule
$\nabla_{\boldsymbol{\xi}}(T \circ \boldsymbol{\varphi}) = J^T \nabla_{\mathbf{x}} T$. -/
theorem gradient_comp_eq_transpose_mulVec
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ ξ) (hT : DifferentiableAt ℝ T (φ ξ)) :
    (gradient (T ∘ φ) ξ).ofLp = (jacobianMatrix φ ξ)ᵀ *ᵥ (gradient T (φ ξ)).ofLp := by
  ext j
  have hcomp := fderiv_comp ξ hT hφ
  have h1 : (gradient (T ∘ φ) ξ).ofLp j =
      inner ℝ (gradient (T ∘ φ) ξ) (EuclideanSpace.single j 1) := by
    rw [PiLp.inner_apply, Finset.sum_eq_single j]
    · simp [EuclideanSpace.single]
    · intro k _ hk; simp [EuclideanSpace.single, hk]
    · intro hmem; exact absurd (Finset.mem_univ j) hmem
  have h2 : inner ℝ (gradient (T ∘ φ) ξ) (EuclideanSpace.single j 1) =
      fderiv ℝ T (φ ξ) (fderiv ℝ φ ξ (EuclideanSpace.single j 1)) := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient, hcomp]
    rfl
  have h3 : fderiv ℝ T (φ ξ) (fderiv ℝ φ ξ (EuclideanSpace.single j 1)) =
      inner ℝ (gradient T (φ ξ)) (fderiv ℝ φ ξ (EuclideanSpace.single j 1)) := by
    rw [← InnerProductSpace.toDual_apply_apply (𝕜 := ℝ), toDual_gradient]
  rw [h1, h2, h3, PiLp.inner_apply]
  simp [Matrix.mulVec, dotProduct, mul_comm]

/-- Physical gradient recovery
$\nabla_{\mathbf{x}} T = J^{-T} \nabla_{\boldsymbol{\xi}}(T \circ \boldsymbol{\varphi})$. -/
theorem gradient_phys_eq_invTranspose_mulVec
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ ξ) (hT : DifferentiableAt ℝ T (φ ξ))
    (hJ : IsUnit (jacobianMatrix φ ξ)) :
    (gradient T (φ ξ)).ofLp = (jacobianMatrix φ ξ)⁻¹ᵀ *ᵥ (gradient (T ∘ φ) ξ).ofLp := by
  have hJdet : IsUnit (jacobianMatrix φ ξ).det :=
    (Matrix.isUnit_iff_isUnit_det (jacobianMatrix φ ξ)).mp hJ
  have hJTdet : IsUnit (jacobianMatrix φ ξ)ᵀ.det :=
    Matrix.isUnit_det_transpose (jacobianMatrix φ ξ) hJdet
  rw [gradient_comp_eq_transpose_mulVec hφ hT, Matrix.mulVec_mulVec,
    Matrix.transpose_nonsing_inv, Matrix.nonsing_inv_mul _ hJTdet, Matrix.one_mulVec]

/-- Full-metric quadratic-form equivalence
$(\nabla_{\boldsymbol{\xi}} \tilde{T})^T G \nabla_{\boldsymbol{\xi}} \tilde{T} =
\|\nabla_{\mathbf{x}} T\|_2^2$. -/
theorem metric_eikonal_quadForm_eq_phys_norm_sq
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ ξ) (hT : DifferentiableAt ℝ T (φ ξ))
    (hJ : IsUnit (jacobianMatrix φ ξ)) :
    ((gradient (T ∘ φ) ξ).ofLp ⬝ᵥ
      (metricFromJacobian (jacobianMatrix φ ξ) *ᵥ (gradient (T ∘ φ) ξ).ofLp)) =
      ‖gradient T (φ ξ)‖ ^ 2 := by
  rw [metricFromJacobian_quadForm, ← gradient_phys_eq_invTranspose_mulVec hφ hT hJ]

/-- Covariant coordinate basis vector $\mathbf{g}_j = \partial \mathbf{x} / \partial \xi_j$. -/
def covariantBasis (J : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (J.col j)

/-- Definitional unfolding of `covariantBasis`. -/
theorem covariantBasis_def (J : Matrix (Fin 3) (Fin 3) ℝ) (j : Fin 3) :
    covariantBasis J j = WithLp.toLp 2 (J.col j) :=
  rfl

/-- Componentwise evaluation of `covariantBasis`. -/
@[simp]
theorem covariantBasis_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (j i : Fin 3) :
    covariantBasis J j i = J i j :=
  rfl

/-- Reciprocal coordinate basis vector $\mathbf{g}^i = \nabla_{\mathbf{x}} \xi_i$. -/
noncomputable def reciprocalBasis
    (J : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (J⁻¹ᵀ.col i)

/-- Definitional unfolding of `reciprocalBasis`. -/
theorem reciprocalBasis_def (J : Matrix (Fin 3) (Fin 3) ℝ) (i : Fin 3) :
    reciprocalBasis J i = WithLp.toLp 2 (J⁻¹ᵀ.col i) :=
  rfl

/-- Componentwise evaluation of `reciprocalBasis`. -/
@[simp]
theorem reciprocalBasis_apply (J : Matrix (Fin 3) (Fin 3) ℝ) (i k : Fin 3) :
    reciprocalBasis J i k = J⁻¹ i k :=
  rfl

/-- Biorthogonality $\mathbf{g}^i \cdot \mathbf{g}_j = \delta_j^i$ for nonsingular $J$. -/
theorem inner_reciprocal_covariant
    {J : Matrix (Fin 3) (Fin 3) ℝ} (hJ : IsUnit J) (i j : Fin 3) :
    inner ℝ (reciprocalBasis J i) (covariantBasis J j) = if i = j then 1 else 0 := by
  rw [PiLp.inner_apply]
  have hmul : (J⁻¹ * J) i j = (1 : Matrix (Fin 3) (Fin 3) ℝ) i j := by
    rw [Matrix.nonsing_inv_mul J ((Matrix.isUnit_iff_isUnit_det J).mp hJ)]
  simpa [Matrix.mul_apply, Matrix.one_apply, mul_comm] using hmul

/-- Metric entry identity $G_{ij} = \mathbf{g}^i \cdot \mathbf{g}^j$. -/
theorem metricFromJacobian_eq_inner_reciprocal
    (J : Matrix (Fin 3) (Fin 3) ℝ) (i j : Fin 3) :
    metricFromJacobian J i j = inner ℝ (reciprocalBasis J i) (reciprocalBasis J j) := by
  rw [PiLp.inner_apply]; simp [mul_comm]

/-! ### Section 2.3: Continuous Linearization at Fixed Geometry -/

/-- Full-metric Eikonal residual
$\mathcal{E}(T, s) = \frac{1}{2}[(\nabla_{\boldsymbol{\xi}} T)^T G \nabla_{\boldsymbol{\xi}} T -
s^2]$. -/
noncomputable def metricEikonalResidual
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) (s : ℝ) : ℝ :=
  (1 / 2) * ((gradT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp)) - s ^ 2)

/-- Definitional unfolding of `metricEikonalResidual`. -/
theorem metricEikonalResidual_def
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    metricEikonalResidual G gradT s = (1 / 2) * ((gradT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp)) - s ^ 2) :=
  rfl

/-- Evaluation of `metricEikonalResidual`. -/
@[simp]
theorem metricEikonalResidual_apply
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) (s : ℝ) :
    metricEikonalResidual G gradT s = (1 / 2) * ((gradT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp)) - s ^ 2) :=
  rfl

/-- Vanishing of `metricEikonalResidual` iff
$(\nabla_{\boldsymbol{\xi}} T)^T G \nabla_{\boldsymbol{\xi}} T = s^2$. -/
theorem metricEikonalResidual_eq_zero_iff
    {G : Matrix (Fin 3) (Fin 3) ℝ} {gradT : EuclideanSpace ℝ (Fin 3)} {s : ℝ} :
    metricEikonalResidual G gradT s = 0 ↔ (gradT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp)) = s ^ 2 := by
  simp [metricEikonalResidual, sub_eq_zero]

/-- Metric-weighted characteristic vector $\mathbf{a} = G \nabla_{\boldsymbol{\xi}} T$. -/
def characteristicVec
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (G *ᵥ gradT.ofLp)

/-- Definitional unfolding of `characteristicVec`. -/
theorem characteristicVec_def
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    characteristicVec G gradT = WithLp.toLp 2 (G *ᵥ gradT.ofLp) :=
  rfl

/-- Componentwise evaluation of `characteristicVec`. -/
@[simp]
theorem characteristicVec_apply
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    characteristicVec G gradT i = (G *ᵥ gradT.ofLp) i :=
  rfl

private theorem metricEikonalResidual_perturb
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm)
    (gradT gradδT : EuclideanSpace ℝ (Fin 3)) (s δs ε : ℝ) :
    metricEikonalResidual G (gradT + ε • gradδT) (s + ε * δs) =
      metricEikonalResidual G gradT s +
        ε * (inner ℝ (characteristicVec G gradT) gradδT - s * δs) +
        ε ^ 2 * metricEikonalResidual G gradδT δs := by
  have h1 : (gradT + ε • gradδT).ofLp = gradT.ofLp + ε • gradδT.ofLp := rfl
  have hsym : gradδT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp) = gradT.ofLp ⬝ᵥ (G *ᵥ gradδT.ofLp) := by
    calc
      gradδT.ofLp ⬝ᵥ (G *ᵥ gradT.ofLp) = (gradδT.ofLp ᵥ* G) ⬝ᵥ gradT.ofLp :=
        dotProduct_mulVec _ _ _
      _ = (Gᵀ *ᵥ gradδT.ofLp) ⬝ᵥ gradT.ofLp := by rw [Matrix.mulVec_transpose]
      _ = (G *ᵥ gradδT.ofLp) ⬝ᵥ gradT.ofLp := by rw [hG]
      _ = gradT.ofLp ⬝ᵥ (G *ᵥ gradδT.ofLp) := dotProduct_comm _ _
  have hinner : inner ℝ (characteristicVec G gradT) gradδT =
      gradT.ofLp ⬝ᵥ (G *ᵥ gradδT.ofLp) := by
    rw [← hsym, PiLp.inner_apply, dotProduct]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  simp only [metricEikonalResidual, h1, Matrix.mulVec_add, Matrix.mulVec_smul,
    dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, hsym, hinner]
  ring

/-- First variation of `metricEikonalResidual` at fixed $G$:
$\delta \mathcal{E} = (G\nabla_{\boldsymbol{\xi}} T) \cdot \nabla_{\boldsymbol{\xi}} \delta T -
s\,\delta s$. -/
theorem hasDerivAt_metricEikonalResidual
    {G : Matrix (Fin 3) (Fin 3) ℝ} (hG : G.IsSymm)
    (gradT gradδT : EuclideanSpace ℝ (Fin 3)) (s δs : ℝ) :
    HasDerivAt (fun ε : ℝ ↦ metricEikonalResidual G (gradT + ε • gradδT) (s + ε * δs))
      (inner ℝ (characteristicVec G gradT) gradδT - s * δs) 0 := by
  have hd1 : HasDerivAt (fun ε : ℝ ↦
      metricEikonalResidual G gradT s +
        ε * (inner ℝ (characteristicVec G gradT) gradδT - s * δs))
      (0 + 1 * (inner ℝ (characteristicVec G gradT) gradδT - s * δs)) 0 :=
    (hasDerivAt_const (0 : ℝ) _).add ((hasDerivAt_id (0 : ℝ)).mul_const _)
  have hd2 : HasDerivAt (fun ε : ℝ ↦ ε ^ 2 * metricEikonalResidual G gradδT δs)
      ((2 * (0 : ℝ) ^ 1) * metricEikonalResidual G gradδT δs) 0 :=
    ((hasDerivAt_pow 2 (0 : ℝ)).mul_const _)
  convert hd1.add hd2 using 1
  · ext ε; exact metricEikonalResidual_perturb hG gradT gradδT s δs ε
  · ring

/-- Frozen tangent transport equation
$\mathbf{a} \cdot \nabla_{\boldsymbol{\xi}} \delta T = s\,\delta s$. -/
def satisfiesFrozenTangent
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT gradδT : EuclideanSpace ℝ (Fin 3))
    (s δs : ℝ) : Prop :=
  inner ℝ (characteristicVec G gradT) gradδT = s * δs

/-- Unfolding lemma for `satisfiesFrozenTangent`. -/
@[simp]
theorem satisfiesFrozenTangent_iff
    {G : Matrix (Fin 3) (Fin 3) ℝ} {gradT gradδT : EuclideanSpace ℝ (Fin 3)} {s δs : ℝ} :
    satisfiesFrozenTangent G gradT gradδT s δs ↔
      inner ℝ (characteristicVec G gradT) gradδT = s * δs :=
  Iff.rfl

/-- Relative velocity perturbation relation
$-s^2\,\delta v = -s(\delta v / v)$ for $s = v^{-1}$. -/
theorem slownessPerturb_eq_neg_sq_mul {v δv : ℝ} (hv : v ≠ 0) :
    -(v⁻¹) ^ 2 * δv = -(v⁻¹) * (δv / v) := by
  field_simp [hv]

/-- Linearization of slowness $s(v) = v^{-1}$: derivative of $(v + \varepsilon\,\delta v)^{-1}$
at $0$ is $-(v^{-1})^2\,\delta v$. -/
theorem hasDerivAt_inv_velocity {v δv : ℝ} (hv : v ≠ 0) :
    HasDerivAt (fun ε : ℝ ↦ (v + ε * δv)⁻¹) (-(v⁻¹) ^ 2 * δv) 0 := by
  have hlin : HasDerivAt (fun ε : ℝ ↦ v + ε * δv) (0 + 1 * δv) 0 :=
    (hasDerivAt_const (0 : ℝ) v).add ((hasDerivAt_id (0 : ℝ)).mul_const δv)
  convert hlin.inv (by simpa using hv) using 1
  ring

/-! ### Section 2.4: Physical Causality and Scalar Ordering -/

/-- Along a characteristic $d\boldsymbol{\xi}/d\tau = \mathbf{a}(\boldsymbol{\xi}(\tau))$,
traveltime satisfies $d(T \circ \boldsymbol{\xi})/d\tau = s(\boldsymbol{\xi}(\tau))^2$. -/
theorem hasDerivAt_traveltime_along_characteristic
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {s : EuclideanSpace ℝ (Fin 3) → ℝ} {τ : ℝ}
    (hT : DifferentiableAt ℝ T (ξ τ))
    (hξ : HasDerivAt ξ (characteristicVec (G (ξ τ)) (gradient T (ξ τ))) τ)
    (heik : metricEikonalResidual (G (ξ τ)) (gradient T (ξ τ)) (s (ξ τ)) = 0) :
    HasDerivAt (T ∘ ξ) ((s (ξ τ)) ^ 2) τ := by
  have hcomp := hT.hasFDerivAt.comp_hasDerivAt τ hξ
  have hval : fderiv ℝ T (ξ τ) (characteristicVec (G (ξ τ)) (gradient T (ξ τ))) =
      (s (ξ τ)) ^ 2 := by
    rw [← toDual_gradient, InnerProductSpace.toDual_apply_apply, PiLp.inner_apply]
    have hdot : ∑ i : Fin 3, (gradient T (ξ τ)) i * (G (ξ τ) *ᵥ (gradient T (ξ τ)).ofLp) i =
        (s (ξ τ)) ^ 2 := by
      simpa [dotProduct] using metricEikonalResidual_eq_zero_iff.mp heik
    simpa [characteristicVec, mul_comm] using hdot
  rwa [hval] at hcomp

/-- Strict monotonicity (`StrictMono`) of $T \circ \boldsymbol{\xi}$ along characteristics with
nonzero slowness. -/
theorem strictMono_traveltime_along_characteristic
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ∀ τ, DifferentiableAt ℝ T (ξ τ))
    (hξ : ∀ τ, HasDerivAt ξ (characteristicVec (G (ξ τ)) (gradient T (ξ τ))) τ)
    (heik : ∀ τ, metricEikonalResidual (G (ξ τ)) (gradient T (ξ τ)) (s (ξ τ)) = 0)
    (hs : ∀ τ, s (ξ τ) ≠ 0) :
    StrictMono (T ∘ ξ) := by
  refine strictMono_of_deriv_pos fun τ ↦ ?_
  rw [(hasDerivAt_traveltime_along_characteristic (hT τ) (hξ τ) (heik τ)).deriv]
  exact sq_pos_of_ne_zero (hs τ)

/-- Absence of closed physical characteristic loops:
$\boldsymbol{\xi}(\tau_1) = \boldsymbol{\xi}(\tau_2)$ forces $\tau_1 = \tau_2$. -/
theorem characteristic_injective_of_strictMono
    {T : EuclideanSpace ℝ (Fin 3) → ℝ} {ξ : ℝ → EuclideanSpace ℝ (Fin 3)}
    {G : EuclideanSpace ℝ (Fin 3) → Matrix (Fin 3) (Fin 3) ℝ}
    {s : EuclideanSpace ℝ (Fin 3) → ℝ}
    (hT : ∀ τ, DifferentiableAt ℝ T (ξ τ))
    (hξ : ∀ τ, HasDerivAt ξ (characteristicVec (G (ξ τ)) (gradient T (ξ τ))) τ)
    (heik : ∀ τ, metricEikonalResidual (G (ξ τ)) (gradient T (ξ τ)) (s (ξ τ)) = 0)
    (hs : ∀ τ, s (ξ τ) ≠ 0) {τ₁ τ₂ : ℝ} (h : ξ τ₁ = ξ τ₂) :
    τ₁ = τ₂ :=
  (strictMono_traveltime_along_characteristic hT hξ heik hs).injective (congrArg T h)

/-- Orthogonal metric sign consistency:
$T_i a^i = g_i T_i^2 \ge 0$ for diagonal $G = \mathrm{diag}(g)$. -/
theorem orthogonal_characteristic_component_sign
    {g : Fin 3 → ℝ} (hg : ∀ i, 0 < g i) (gradT : EuclideanSpace ℝ (Fin 3)) (i : Fin 3) :
    0 ≤ gradT i * characteristicVec (Matrix.diagonal g) gradT i := by
  have heq : gradT i * characteristicVec (Matrix.diagonal g) gradT i = g i * (gradT i) ^ 2 := by
    simp [characteristicVec, Matrix.mulVec_diagonal]; ring
  rw [heq]
  exact mul_nonneg (hg i).le (sq_nonneg _)

/-- Full-metric component sum identity $\sum_{i=0}^2 T_i a^i = s^2$. -/
theorem sum_grad_mul_characteristic_eq_sq
    {G : Matrix (Fin 3) (Fin 3) ℝ} {gradT : EuclideanSpace ℝ (Fin 3)} {s : ℝ}
    (heik : metricEikonalResidual G gradT s = 0) :
    ∑ i : Fin 3, gradT i * characteristicVec G gradT i = s ^ 2 := by
  simpa [characteristicVec, dotProduct] using metricEikonalResidual_eq_zero_iff.mp heik

/-- Expanded $\xi$-component
$a^\xi = G_{\xi\xi} T_\xi + G_{\xi\eta} T_\eta + G_{\xi\zeta} T_\zeta$. -/
theorem characteristicVec_zero_apply
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    characteristicVec G gradT 0 =
      G 0 0 * gradT 0 + G 0 1 * gradT 1 + G 0 2 * gradT 2 := by
  simp [characteristicVec, Matrix.mulVec, dotProduct, Fin.sum_univ_three, add_assoc]

/-- Coordinate-wise reversal characterization
$T_\xi a^\xi < 0 \iff T_\xi (G_{\xi\eta} T_\eta + G_{\xi\zeta} T_\zeta) < -G_{\xi\xi} T_\xi^2$. -/
theorem coordinate_reversal_iff
    (G : Matrix (Fin 3) (Fin 3) ℝ) (gradT : EuclideanSpace ℝ (Fin 3)) :
    gradT 0 * characteristicVec G gradT 0 < 0 ↔
      gradT 0 * (G 0 1 * gradT 1 + G 0 2 * gradT 2) < -(G 0 0 * (gradT 0) ^ 2) := by
  rw [characteristicVec_zero_apply]
  have hid : gradT 0 * (G 0 0 * gradT 0 + G 0 1 * gradT 1 + G 0 2 * gradT 2) =
      G 0 0 * (gradT 0) ^ 2 + gradT 0 * (G 0 1 * gradT 1 + G 0 2 * gradT 2) := by ring
  constructor <;> intro h <;> linarith

/-! ### Section 5.1: Analytical Terrain-Conforming Geometry and Manufactured Solution -/

/-- Sinusoidal topography surface
$h(\xi, \eta) = A \sin(2\pi \xi / L) \sin(2\pi \eta / L)$. -/
noncomputable def topographyHeight (A L ξ η : ℝ) : ℝ :=
  A * Real.sin (2 * Real.pi * ξ / L) * Real.sin (2 * Real.pi * η / L)

/-- Definitional unfolding of `topographyHeight`. -/
theorem topographyHeight_def (A L ξ η : ℝ) :
    topographyHeight A L ξ η =
      A * Real.sin (2 * Real.pi * ξ / L) * Real.sin (2 * Real.pi * η / L) :=
  rfl

/-- Terrain-conforming coordinate map
$(x, y, z) = (\xi, \eta, \zeta + (1 - \zeta / H) h(\xi, \eta))$. -/
noncomputable def terrainConformingMap
    (A L H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![ξ 0, ξ 1, ξ 2 + (1 - ξ 2 / H) * topographyHeight A L (ξ 0) (ξ 1)]

/-- Definitional unfolding of `terrainConformingMap`. -/
theorem terrainConformingMap_def (A L H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    terrainConformingMap A L H ξ =
      WithLp.toLp 2 ![ξ 0, ξ 1, ξ 2 + (1 - ξ 2 / H) * topographyHeight A L (ξ 0) (ξ 1)] :=
  rfl

/-- Exact analytical Jacobian matrix of `terrainConformingMap`. -/
noncomputable def terrainJacobianMatrix
    (A L H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) : Matrix (Fin 3) (Fin 3) ℝ :=
  let hξ := A * (2 * Real.pi / L) * Real.cos (2 * Real.pi * ξ 0 / L) *
    Real.sin (2 * Real.pi * ξ 1 / L)
  let hη := A * Real.sin (2 * Real.pi * ξ 0 / L) * (2 * Real.pi / L) *
    Real.cos (2 * Real.pi * ξ 1 / L)
  Matrix.of fun i j : Fin 3 ↦
    match i, j with
    | 0, 0 => 1 | 0, 1 => 0 | 0, 2 => 0
    | 1, 0 => 0 | 1, 1 => 1 | 1, 2 => 0
    | 2, 0 => (1 - ξ 2 / H) * hξ
    | 2, 1 => (1 - ξ 2 / H) * hη
    | 2, 2 => 1 - topographyHeight A L (ξ 0) (ξ 1) / H

/-- Exact Jacobian of `terrainConformingMap` at any logical point $\boldsymbol{\xi}$. -/
theorem jacobianMatrix_terrainConformingMap
    (A L H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    jacobianMatrix (terrainConformingMap A L H) ξ = terrainJacobianMatrix A L H ξ := by
  have hd0 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / L) (2 * Real.pi / L) (ξ 0) := by
    simpa [mul_div_assoc] using ((hasDerivAt_id (ξ 0)).const_mul (2 * Real.pi)).div_const L
  have hd1 : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * t / L) (2 * Real.pi / L) (ξ 1) := by
    simpa [mul_div_assoc] using ((hasDerivAt_id (ξ 1)).const_mul (2 * Real.pi)).div_const L
  have hf0 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt (x := ξ)
  have hf1 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt (x := ξ)
  have hf2 := (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt (x := ξ)
  have hsin0 := (hd0.sin.hasFDerivAt).comp ξ hf0
  have hsin1 := (hd1.sin.hasFDerivAt).comp ξ hf1
  have hh := (hsin0.const_mul A).mul hsin1
  have hdiv : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ y 2 / H)
      ((H⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) ξ := by
    simpa [div_eq_mul_inv, mul_comm] using hf2.mul_const H⁻¹
  have hscale : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ 1 - y 2 / H)
      (-((H⁻¹) • EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2)) ξ := by
    convert (hasFDerivAt_const (1 : ℝ) ξ).sub hdiv using 1
    exact (zero_sub _).symm
  have hz := hf2.add (hscale.mul hh)
  have hdiff : DifferentiableAt ℝ (terrainConformingMap A L H) ξ := by
    rw [differentiableAt_euclidean]
    intro i; fin_cases i
    · exact hf0.differentiableAt
    · exact hf1.differentiableAt
    · exact hz.differentiableAt
  ext i j
  rw [jacobianMatrix_apply]
  fin_cases i
  · have hproj := congrArg (fun L' ↦ L' (EuclideanSpace.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0).hasFDerivAt.comp ξ
        hdiff.hasFDerivAt).fderiv)
    have hf0' : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0) ∘
        terrainConformingMap A L H) ξ = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 :=
      hf0.fderiv
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 0 ∘SL
      fderiv ℝ (terrainConformingMap A L H) ξ) (EuclideanSpace.single j 1) = _
    rw [← hproj, hf0']
    fin_cases j <;> simp [terrainJacobianMatrix, EuclideanSpace.single]
  · have hproj := congrArg (fun L' ↦ L' (EuclideanSpace.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1).hasFDerivAt.comp ξ
        hdiff.hasFDerivAt).fderiv)
    have hf1' : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1) ∘
        terrainConformingMap A L H) ξ = EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 :=
      hf1.fderiv
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 1 ∘SL
      fderiv ℝ (terrainConformingMap A L H) ξ) (EuclideanSpace.single j 1) = _
    rw [← hproj, hf1']
    fin_cases j <;> simp [terrainJacobianMatrix, EuclideanSpace.single]
  · have hproj := congrArg (fun L' ↦ L' (EuclideanSpace.single j 1))
      (((EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2).hasFDerivAt.comp ξ
        hdiff.hasFDerivAt).fderiv)
    have hz' : fderiv ℝ (⇑(EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2) ∘
        terrainConformingMap A L H) ξ = _ :=
      hz.fderiv
    change (EuclideanSpace.proj (𝕜 := ℝ) (ι := Fin 3) 2 ∘SL
      fderiv ℝ (terrainConformingMap A L H) ξ) (EuclideanSpace.single j 1) = _
    rw [← hproj, hz']
    fin_cases j <;>
      simp only [terrainJacobianMatrix, topographyHeight, add_apply, smul_apply, neg_apply,
        ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
        PiLp.proj_apply, EuclideanSpace.single, PiLp.single_apply,
        Fin.zero_eta, Fin.mk_one, Fin.reduceFinMk, Fin.isValue, Fin.reduceEq, ↓reduceIte,
        smul_eq_mul, Function.comp_apply, Pi.mul_apply, Matrix.of_apply, div_eq_mul_inv] <;>
      ring

/-- Determinant of `terrainJacobianMatrix` equals $1 - h(\xi, \eta) / H$. -/
theorem det_terrainJacobianMatrix
    (A L H : ℝ) (ξ : EuclideanSpace ℝ (Fin 3)) :
    (terrainJacobianMatrix A L H ξ).det = 1 - topographyHeight A L (ξ 0) (ξ 1) / H := by
  rw [Matrix.det_fin_three]; simp [terrainJacobianMatrix]

/-- Strict positivity of $\det J$ whenever $0 < H$ and $|A| < H$. -/
theorem det_terrainJacobianMatrix_pos
    {A L H : ℝ} (hH : 0 < H) (hA : |A| < H) (ξ : EuclideanSpace ℝ (Fin 3)) :
    0 < (terrainJacobianMatrix A L H ξ).det := by
  rw [det_terrainJacobianMatrix, sub_pos, div_lt_one hH]
  have habs : |topographyHeight A L (ξ 0) (ξ 1)| ≤ |A| := by
    rw [topographyHeight, abs_mul, abs_mul]
    calc
      |A| * |Real.sin (2 * Real.pi * ξ 0 / L)| * |Real.sin (2 * Real.pi * ξ 1 / L)|
          ≤ |A| * 1 * 1 :=
            mul_le_mul
              (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _) (abs_nonneg _))
              (Real.abs_sin_le_one _) (abs_nonneg _) (mul_nonneg (abs_nonneg _) zero_le_one)
      _ = |A| := by ring
  exact lt_of_le_of_lt (le_abs_self _) (lt_of_le_of_lt habs hA)

/-- Pointwise cross-metric coupling ratio
$\max\{|G_{01}|/\sqrt{G_{00}G_{11}}, |G_{02}|/\sqrt{G_{00}G_{22}},
|G_{12}|/\sqrt{G_{11}G_{22}}\}$. -/
noncomputable def pointwiseCrossMetricCoupling (G : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  max (|G 0 1| / Real.sqrt (G 0 0 * G 1 1))
    (max (|G 0 2| / Real.sqrt (G 0 0 * G 2 2)) (|G 1 2| / Real.sqrt (G 1 1 * G 2 2)))

/-- Definitional unfolding of `pointwiseCrossMetricCoupling`. -/
theorem pointwiseCrossMetricCoupling_def (G : Matrix (Fin 3) (Fin 3) ℝ) :
    pointwiseCrossMetricCoupling G =
      max (|G 0 1| / Real.sqrt (G 0 0 * G 1 1))
        (max (|G 0 2| / Real.sqrt (G 0 0 * G 2 2)) (|G 1 2| / Real.sqrt (G 1 1 * G 2 2))) :=
  rfl

/-- Nonnegativity of `pointwiseCrossMetricCoupling`. -/
theorem pointwiseCrossMetricCoupling_nonneg (G : Matrix (Fin 3) (Fin 3) ℝ) :
    0 ≤ pointwiseCrossMetricCoupling G :=
  le_max_of_le_left (div_nonneg (abs_nonneg _) (Real.sqrt_nonneg _))

/-- Manufactured affine slowness perturbation
$\delta s(\mathbf{x}) = s_0[c_0 + c_x (x - x_s)/L + c_y (y - y_s)/L + c_z (z - z_s)/H]$. -/
noncomputable def linearSlownessPerturb
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  s₀ * (c₀ + cx * ((x 0 - xₛ 0) / L) + cy * ((x 1 - xₛ 1) / L) + cz * ((x 2 - xₛ 2) / H))

/-- Definitional unfolding of `linearSlownessPerturb`. -/
theorem linearSlownessPerturb_def
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) :
    linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ x =
      s₀ * (c₀ + cx * ((x 0 - xₛ 0) / L) + cy * ((x 1 - xₛ 1) / L) + cz * ((x 2 - xₛ 2) / H)) :=
  rfl

/-- Exact manufactured line-integral tangent traveltime perturbation
$\delta T_{\mathrm{ex}}(\mathbf{x}) =
\frac{1}{2}\|\mathbf{x} - \mathbf{x}_s\|_2 [\delta s(\mathbf{x}_s) + \delta s(\mathbf{x})]$. -/
noncomputable def exactManufacturedTangent
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) : ℝ :=
  (‖x - xₛ‖ / 2) *
    (linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ xₛ +
      linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ x)

/-- Definitional unfolding of `exactManufacturedTangent`. -/
theorem exactManufacturedTangent_def
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ x : EuclideanSpace ℝ (Fin 3)) :
    exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ x =
      (‖x - xₛ‖ / 2) *
        (linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ xₛ +
          linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ x) :=
  rfl

private theorem linearSlownessPerturb_eq_inner
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ y : EuclideanSpace ℝ (Fin 3)) :
    linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ y =
      s₀ * c₀ +
        inner ℝ (WithLp.toLp 2 ![s₀ * (cx / L), s₀ * (cy / L), s₀ * (cz / H)]) (y - xₛ) := by
  have hsub : ∀ i : Fin 3, (y - xₛ).ofLp i = y.ofLp i - xₛ.ofLp i := fun _ ↦ rfl
  simp only [linearSlownessPerturb, PiLp.inner_apply, Fin.sum_univ_three, hsub,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.vecHead,
    Matrix.vecTail, Function.comp_apply, Fin.succ_zero_eq_one,
    RCLike.inner_apply, conj_trivial]
  ring

private theorem exactManufacturedTangent_eq_inner
    (s₀ c₀ cx cy cz L H : ℝ) (xₛ : EuclideanSpace ℝ (Fin 3)) :
    exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ =
      fun y ↦ (‖y - xₛ‖ / 2) *
        (2 * (s₀ * c₀) +
          inner ℝ (WithLp.toLp 2 ![s₀ * (cx / L), s₀ * (cy / L), s₀ * (cz / H)]) (y - xₛ)) := by
  ext y
  rw [exactManufacturedTangent, linearSlownessPerturb_eq_inner, linearSlownessPerturb_eq_inner]
  simp only [sub_self, inner_zero_right, add_zero]
  ring

/-- Physical tangent PDE verification
$\nabla_{\mathbf{x}} T \cdot \nabla_{\mathbf{x}} \delta T_{\mathrm{ex}} = s_0\,\delta s$
for $T(\mathbf{x}) = s_0 \|\mathbf{x} - \mathbf{x}_s\|_2$ away from $\mathbf{x}_s$. -/
theorem inner_gradient_exactManufacturedTangent
    {s₀ c₀ cx cy cz L H : ℝ} {xₛ x : EuclideanSpace ℝ (Fin 3)} (hx : x ≠ xₛ) :
    inner ℝ (gradient (pointSourceBaseTraveltime s₀ xₛ) x)
      (gradient (exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ) x) =
      s₀ * linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ x := by
  let b : EuclideanSpace ℝ (Fin 3) :=
    WithLp.toLp 2 (![s₀ * (cx / L), s₀ * (cy / L), s₀ * (cz / H)] : Fin 3 → ℝ)
  have hb_deriv : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦
      2 * (s₀ * c₀) + inner ℝ b (y - xₛ)) b x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have hconst : HasFDerivAt (fun _ : EuclideanSpace ℝ (Fin 3) ↦ 2 * (s₀ * c₀)) 0 x :=
      hasFDerivAt_const (𝕜 := ℝ) (2 * (s₀ * c₀)) x
    have hinner : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ b y)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) b) x :=
      ContinuousLinearMap.hasFDerivAt (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) b)
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ inner ℝ b y - inner ℝ b xₛ)
        (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) b) x :=
      hinner.sub_const (inner ℝ b xₛ)
    convert hconst.add hlin using 1
    · ext y; rw [Pi.add_apply, inner_sub_right]
    · simp only [zero_add]
  have hr_deriv : HasGradientAt (fun y : EuclideanSpace ℝ (Fin 3) ↦ ‖y - xₛ‖ / 2)
      ((1 / 2 : ℝ) • ((‖x - xₛ‖)⁻¹ • (x - xₛ))) x := by
    rw [hasGradientAt_iff_hasFDerivAt]
    have h := (hasGradientAt_norm_sub hx).hasFDerivAt.mul_const ((2 : ℝ)⁻¹)
    convert h using 1
    · ext y; exact div_eq_mul_inv _ _
    · rw [map_smul, one_div]
  have hprod : HasFDerivAt (exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ)
      ((‖x - xₛ‖ / 2) • InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3)) b +
        (2 * (s₀ * c₀) + inner ℝ b (x - xₛ)) •
          InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin 3))
            ((1 / 2 : ℝ) • ((‖x - xₛ‖)⁻¹ • (x - xₛ)))) x := by
    rw [exactManufacturedTangent_eq_inner]
    exact hr_deriv.hasFDerivAt.mul hb_deriv.hasFDerivAt
  rw [hasFDerivAt_iff_hasGradientAt] at hprod
  rw [(hasGradientAt_pointSourceBaseTraveltime s₀ hx).gradient, hprod.gradient, map_add, map_smul,
    map_smul, LinearIsometryEquiv.symm_apply_apply, LinearIsometryEquiv.symm_apply_apply]
  have hne : ‖x - xₛ‖ ≠ 0 := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  have hunit : inner ℝ ((‖x - xₛ‖)⁻¹ • (x - xₛ)) ((‖x - xₛ‖)⁻¹ • (x - xₛ)) = 1 := by
    rw [inner_smul_left, inner_smul_right, real_inner_self_eq_norm_sq]
    simp only [starRingEnd_apply, star_trivial]
    field_simp [hne]
  have hray : inner ℝ ((‖x - xₛ‖)⁻¹ • (x - xₛ)) b = (‖x - xₛ‖)⁻¹ * inner ℝ b (x - xₛ) := by
    rw [inner_smul_left, real_inner_comm]; simp
  rw [inner_smul_left, inner_add_right, inner_smul_right, inner_smul_right, inner_smul_right,
    hunit, hray]
  simp only [starRingEnd_apply, star_trivial]
  rw [linearSlownessPerturb_eq_inner]
  dsimp only [b]
  field_simp [hne]
  ring

/-- Pulled back along any nonsingular coordinate map $\boldsymbol{\varphi}$,
$\widetilde{\delta T}_{\mathrm{ex}} = \delta T_{\mathrm{ex}} \circ \boldsymbol{\varphi}$
satisfies the full-metric frozen tangent equation
$\mathbf{a} \cdot \nabla_{\boldsymbol{\xi}} \widetilde{\delta T}_{\mathrm{ex}} =
s_0\,\delta s(\boldsymbol{\varphi}(\boldsymbol{\xi}))$. -/
theorem exactManufacturedTangent_satisfiesFrozenTangent
    {φ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3)}
    {s₀ c₀ cx cy cz L H : ℝ} {xₛ ξ : EuclideanSpace ℝ (Fin 3)}
    (hφ : DifferentiableAt ℝ φ ξ) (hJ : IsUnit (jacobianMatrix φ ξ))
    (hx : φ ξ ≠ xₛ) :
    satisfiesFrozenTangent (metricFromJacobian (jacobianMatrix φ ξ))
      (gradient (pointSourceBaseTraveltime s₀ xₛ ∘ φ) ξ)
      (gradient (exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ ∘ φ) ξ)
      s₀ (linearSlownessPerturb s₀ c₀ cx cy cz L H xₛ (φ ξ)) := by
  have hdiffT : DifferentiableAt ℝ (pointSourceBaseTraveltime s₀ xₛ) (φ ξ) :=
    (hasGradientAt_pointSourceBaseTraveltime s₀ hx).differentiableAt
  have hdiffδT : DifferentiableAt ℝ (exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ) (φ ξ) := by
    let b : EuclideanSpace ℝ (Fin 3) :=
      WithLp.toLp 2 (![s₀ * (cx / L), s₀ * (cy / L), s₀ * (cz / H)] : Fin 3 → ℝ)
    rw [exactManufacturedTangent_eq_inner]
    refine DifferentiableAt.mul ?_ ?_
    · have hd := (hasGradientAt_norm_sub hx).differentiableAt.mul_const ((2 : ℝ)⁻¹)
      convert hd using 1
      ext y; exact div_eq_mul_inv _ _
    · exact (differentiableAt_const _).add
        ((innerSL ℝ b).differentiableAt.comp (φ ξ) ((differentiableAt_id).sub_const xₛ))
  rw [satisfiesFrozenTangent_iff, ← inner_gradient_exactManufacturedTangent hx]
  have hg1 := gradient_comp_eq_transpose_mulVec hφ hdiffT
  have hg2 := gradient_comp_eq_transpose_mulVec hφ hdiffδT
  have hJdet : IsUnit (jacobianMatrix φ ξ).det :=
    (Matrix.isUnit_iff_isUnit_det (jacobianMatrix φ ξ)).mp hJ
  have hJTdet : IsUnit (jacobianMatrix φ ξ)ᵀ.det :=
    Matrix.isUnit_det_transpose (jacobianMatrix φ ξ) hJdet
  have hquad : ∀ u w : Fin 3 → ℝ,
      (metricFromJacobian (jacobianMatrix φ ξ) *ᵥ ((jacobianMatrix φ ξ)ᵀ *ᵥ u)) ⬝ᵥ
        ((jacobianMatrix φ ξ)ᵀ *ᵥ w) = u ⬝ᵥ w := by
    intro u w
    calc
      (metricFromJacobian (jacobianMatrix φ ξ) *ᵥ ((jacobianMatrix φ ξ)ᵀ *ᵥ u)) ⬝ᵥ
          ((jacobianMatrix φ ξ)ᵀ *ᵥ w)
          = ((metricFromJacobian (jacobianMatrix φ ξ) *ᵥ ((jacobianMatrix φ ξ)ᵀ *ᵥ u)) ᵥ*
              (jacobianMatrix φ ξ)ᵀ) ⬝ᵥ w := by
            rw [← dotProduct_mulVec]
      _ = ((jacobianMatrix φ ξ) *ᵥ
            (metricFromJacobian (jacobianMatrix φ ξ) *ᵥ ((jacobianMatrix φ ξ)ᵀ *ᵥ u))) ⬝ᵥ w := by
            rw [← Matrix.mulVec_transpose, Matrix.transpose_transpose]
      _ = (((jacobianMatrix φ ξ * (jacobianMatrix φ ξ)⁻¹) *
            ((jacobianMatrix φ ξ)⁻¹ᵀ * (jacobianMatrix φ ξ)ᵀ)) *ᵥ u) ⬝ᵥ w := by
            simp only [metricFromJacobian, Matrix.mulVec_mulVec, Matrix.mul_assoc]
      _ = u ⬝ᵥ w := by
            rw [Matrix.mul_nonsing_inv _ hJdet, Matrix.one_mul, Matrix.transpose_nonsing_inv,
              Matrix.nonsing_inv_mul _ hJTdet, Matrix.one_mulVec]
  have hdot := hquad (gradient (pointSourceBaseTraveltime s₀ xₛ) (φ ξ)).ofLp
    (gradient (exactManufacturedTangent s₀ c₀ cx cy cz L H xₛ) (φ ξ)).ofLp
  rw [← hg1, ← hg2] at hdot
  simp only [characteristicVec, PiLp.inner_apply, RCLike.inner_apply, conj_trivial]
  simpa only [dotProduct, mul_comm] using hdot

end Papers.arxiv_2609_14982

end
