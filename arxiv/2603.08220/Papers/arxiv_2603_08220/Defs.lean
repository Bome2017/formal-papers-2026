module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuliano Pretti, Robert E. Bird, William M.
   Coombs, Charles E. Augarde, "Caveats on formulating finite elasto-plasticity in curvilinear
   coordinates", arXiv:2603.08220 (v1), https://arxiv.org/abs/2603.08220. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.Calculus.CurvilinearCoordinate.Jacobian
public import PaperLib.Analysis.Elasticity.WalpoleProjector
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import TauCeti.Analysis.Matrix.Exponential.Log

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Curvilinear Kinematics, Elastoplasticity, and Stress Carriers (`arXiv:2603.08220v1`)

Core definitions and algebraic APIs for finite-strain kinematics, elasto-plastic multiplicative
decompositions, stress measures, and Modified Cam-Clay yield surfaces in curvilinear and
cylindrical coordinate systems on Euclidean space.

## Main declarations

* `Papers.arxiv_2603_08220.covariantBasis`, `Papers.arxiv_2603_08220.metricMatrix`,
  `Papers.arxiv_2603_08220.contravariantMetric`, `Papers.arxiv_2603_08220.contravariantBasis`,
  `Papers.arxiv_2603_08220.lowerVec`, `Papers.arxiv_2603_08220.raiseCovec`:
  curvilinear covariant and contravariant bases and metric tensors induced by a coordinate chart
  `Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)`.
* `Papers.arxiv_2603_08220.cylindricalToCartesian`,
  `Papers.arxiv_2603_08220.cartesianToCylindrical`: standard forward and inverse cylindrical
  coordinate transformations on `EuclideanSpace ℝ (Fin 3)`.
* `Papers.arxiv_2603_08220.curvilinearDefGrad`, `Papers.arxiv_2603_08220.physicalDefGrad`,
  `Papers.arxiv_2603_08220.shifterMatrix`, `Papers.arxiv_2603_08220.metricAdjoint`,
  `Papers.arxiv_2603_08220.curvilinearRightCG`, `Papers.arxiv_2603_08220.curvilinearLeftCG`,
  `Papers.arxiv_2603_08220.logarithmicStrain`, `Papers.arxiv_2603_08220.curvilinearJacobian`:
  two-point curvilinear deformation gradient, physical components, shifter tensor, metric-adjoint
  transpose, mixed right and left Cauchy-Green deformation tensors, logarithmic strain, and
  coordinate-invariant volume Jacobian.
* `Papers.arxiv_2603_08220.christoffelSymbol`, `Papers.arxiv_2603_08220.covariantDerivVec`,
  `Papers.arxiv_2603_08220.covariantDivVec`,
  `Papers.arxiv_2603_08220.covariantDivContravariant2`,
  `Papers.arxiv_2603_08220.twoPointDivPK1`,
  `Papers.arxiv_2603_08220.twoPointCovariantGrad`: Christoffel symbols of the second kind and
  material/spatial covariant differential operators.
* `Papers.arxiv_2603_08220.goodbrakeMetric`, `Papers.arxiv_2603_08220.elasticJacobian`,
  `Papers.arxiv_2603_08220.plasticJacobian`, `Papers.arxiv_2603_08220.firstPiolaKirchhoff`,
  `Papers.arxiv_2603_08220.semiKirchhoffStress`, `Papers.arxiv_2603_08220.kirchhoffStress`,
  `Papers.arxiv_2603_08220.eshelbyZetaStress`, `Papers.arxiv_2603_08220.meanStress`,
  `Papers.arxiv_2603_08220.deviatoricNorm`, `Papers.arxiv_2603_08220.vonMisesStress`,
  `Papers.arxiv_2603_08220.modifiedCamClayYield`: Goodbrake intermediate metric, elastic and
  plastic Jacobians, first Piola-Kirchhoff, semi-Kirchhoff, Kirchhoff, and Eshelby-zeta stresses,
  and Modified Cam-Clay yield function.

## Source correspondence

* `MainArxiv.tex` (`arXiv:2603.08220v1`):
  - `\label{eq:Cartesian_components_function_cylindrical}` and
    `\label{table:basis in configurations}` (lines 241–378): cylindrical coordinate
    transformations, covariant/contravariant bases, and metric tensors (`cylindricalToCartesian`,
    `cartesianToCylindrical`, `covariantBasis`, `metricMatrix`, `contravariantMetric`,
    `contravariantBasis`).
  - `\label{eq:deformation_gradient}`,
    `\label{eq:Jacobian_components}` (lines 405–824): curvilinear deformation gradient, physical
    components, shifter, metric-adjoint transpose, Cauchy-Green tensors, logarithmic strain, and
    Jacobian (`curvilinearDefGrad`, `physicalDefGrad`, `shifterMatrix`, `metricAdjoint`,
    `curvilinearRightCG`, `curvilinearLeftCG`, `logarithmicStrain`, `curvilinearJacobian`).
  - `\label{eq:Christoffel_symbol_original}` and `\label{eq:gradient_transformation}`
    (lines 825–884, 1212–1238): Christoffel symbols and covariant derivatives/divergences
    (`christoffelSymbol`, `covariantDerivVec`, `covariantDivVec`, `covariantDivContravariant2`,
    `twoPointDivPK1`, `twoPointCovariantGrad`).
  - `\label{eq:goodbrake_metric}`, `\label{eq:CD_2}` (lines 1016–1187, 2416–2450, 2765–2774):
    intermediate metric, elastic/plastic Jacobians, stress measures, and Modified Cam-Clay yield
    function (`goodbrakeMetric`, `elasticJacobian`, `plasticJacobian`, `firstPiolaKirchhoff`,
    `semiKirchhoffStress`, `kirchhoffStress`, `eshelbyZetaStress`, `modifiedCamClayYield`).

## Formalization Notes

None in this module (shared definitions; see `README.md#formalization-notes` for compiled
statement discrepancies analyzed in downstream modules).
-/

public section

namespace Papers.arxiv_2603_08220

open Matrix PaperLib
open scoped Matrix.Norms.Frobenius InnerProductSpace

/-! ### Curvilinear Bases and Metric Tensors -/

section CurvilinearBases

variable {D : ℕ}

/-- The `A`-th covariant basis vector `g_A(x) = ∂Φ/∂x^A(x)` in `EuclideanSpace ℝ (Fin D)` induced
by a coordinate chart `Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D)`. -/
noncomputable def covariantBasis
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A : Fin D) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun J : Fin D ↦ Curvilinear.jacobianMatrix Φ x J A

theorem covariantBasis_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A : Fin D) :
    covariantBasis Φ x A =
      WithLp.toLp 2 fun J : Fin D ↦ Curvilinear.jacobianMatrix Φ x J A := by rfl

@[simp, grind =]
theorem covariantBasis_apply
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A J : Fin D) :
    covariantBasis Φ x A J = Curvilinear.jacobianMatrix Φ x J A := by rfl

/-- The covariant metric matrix `g_{AB}(x) = (J_Φ(x)ᵀ * J_Φ(x))_{AB}` of a coordinate chart `Φ`
at `x`, equal entrywise to the Euclidean inner product `⟪g_A(x), g_B(x)⟫_ℝ`. -/
noncomputable def metricMatrix
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (Curvilinear.jacobianMatrix Φ x)ᵀ * Curvilinear.jacobianMatrix Φ x

theorem metricMatrix_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    metricMatrix Φ x = (Curvilinear.jacobianMatrix Φ x)ᵀ * Curvilinear.jacobianMatrix Φ x := by rfl

/-- Each entry of `metricMatrix Φ x` equals the Euclidean inner product of the covariant basis
vectors `covariantBasis Φ x A` and `covariantBasis Φ x B`. -/
theorem metricMatrix_apply_eq_inner
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A B : Fin D) :
    metricMatrix Φ x A B = ⟪covariantBasis Φ x A, covariantBasis Φ x B⟫_ℝ := by
  rw [metricMatrix_def, Matrix.mul_apply, PiLp.inner_apply]
  refine Finset.sum_congr rfl fun J _ ↦ ?_
  simp [covariantBasis_apply, RCLike.inner_apply, mul_comm]

/-- The metric matrix of any coordinate chart is symmetric. -/
theorem isSymm_metricMatrix
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    (metricMatrix Φ x).IsSymm := by
  rw [metricMatrix_def, Matrix.IsSymm, Matrix.transpose_mul, Matrix.transpose_transpose]

/-- The contravariant metric matrix `g^{AB}(x) = (g_{AB}(x))⁻¹` of a coordinate chart `Φ` at `x`. -/
noncomputable def contravariantMetric
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (metricMatrix Φ x)⁻¹

theorem contravariantMetric_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) :
    contravariantMetric Φ x = (metricMatrix Φ x)⁻¹ := by rfl

/-- The `A`-th contravariant (dual) basis vector `g^A(x) = ∑_B g^{AB}(x) • g_B(x)`. -/
noncomputable def contravariantBasis
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A : Fin D) : EuclideanSpace ℝ (Fin D) :=
  ∑ B : Fin D, contravariantMetric Φ x A B • covariantBasis Φ x B

theorem contravariantBasis_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A : Fin D) :
    contravariantBasis Φ x A =
      ∑ B : Fin D, contravariantMetric Φ x A B • covariantBasis Φ x B := by rfl

@[simp, grind =]
theorem contravariantBasis_apply
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (A J : Fin D) :
    contravariantBasis Φ x A J =
      ∑ B : Fin D, contravariantMetric Φ x A B * covariantBasis Φ x B J := by
  simp [contravariantBasis_def]

end CurvilinearBases

section IndexLoweringRaising

variable {ι : Type*} [Fintype ι]

/-- Index lowering `v_A = ∑_B g_{AB} v^B` of contravariant vector components by a metric `G`. -/
def lowerVec (G : Matrix ι ι ℝ) (v : ι → ℝ) : ι → ℝ :=
  G.mulVec v

theorem lowerVec_def (G : Matrix ι ι ℝ) (v : ι → ℝ) :
    lowerVec G v = G.mulVec v := by rfl

@[simp, grind =]
theorem lowerVec_apply (G : Matrix ι ι ℝ) (v : ι → ℝ) (A : ι) :
    lowerVec G v A = ∑ B : ι, G A B * v B := by
  simp [lowerVec_def, Matrix.mulVec, dotProduct]

/-- Index raising `v^A = ∑_B g^{AB} v_B` of covector components by the inverse metric `G⁻¹`. -/
noncomputable def raiseCovec [DecidableEq ι] (G : Matrix ι ι ℝ) (ω : ι → ℝ) : ι → ℝ :=
  G⁻¹.mulVec ω

theorem raiseCovec_def [DecidableEq ι] (G : Matrix ι ι ℝ) (ω : ι → ℝ) :
    raiseCovec G ω = G⁻¹.mulVec ω := by rfl

@[simp, grind =]
theorem raiseCovec_apply [DecidableEq ι] (G : Matrix ι ι ℝ) (ω : ι → ℝ) (A : ι) :
    raiseCovec G ω A = ∑ B : ι, G⁻¹ A B * ω B := by
  simp [raiseCovec_def, Matrix.mulVec, dotProduct]

end IndexLoweringRaising

/-! ### Cylindrical Coordinate Charts on Three-Dimensional Euclidean Space -/

section CylindricalCharts

/-- Forward cylindrical-to-Cartesian coordinate map `(R, Θ, Z) ↦ (R cos Θ, R sin Θ, Z)` on
`EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cylindricalToCartesian
    (x : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1), x 2]

theorem cylindricalToCartesian_def (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToCartesian x =
      WithLp.toLp 2 ![x 0 * Real.cos (x 1), x 0 * Real.sin (x 1), x 2] := by rfl

@[simp, grind =]
theorem cylindricalToCartesian_zero (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToCartesian x 0 = x 0 * Real.cos (x 1) := by rfl

@[simp, grind =]
theorem cylindricalToCartesian_one (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToCartesian x 1 = x 0 * Real.sin (x 1) := by rfl

@[simp, grind =]
theorem cylindricalToCartesian_two (x : EuclideanSpace ℝ (Fin 3)) :
    cylindricalToCartesian x 2 = x 2 := by rfl

/-- Inverse Cartesian-to-cylindrical coordinate map `(X, Y, Z) ↦ (√(X² + Y²), arctan(Y / X), Z)`
on `EuclideanSpace ℝ (Fin 3)`. -/
noncomputable def cartesianToCylindrical
    (z : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![Real.sqrt (z 0 ^ 2 + z 1 ^ 2), Real.arctan (z 1 / z 0), z 2]

theorem cartesianToCylindrical_def (z : EuclideanSpace ℝ (Fin 3)) :
    cartesianToCylindrical z =
      WithLp.toLp 2 ![Real.sqrt (z 0 ^ 2 + z 1 ^ 2), Real.arctan (z 1 / z 0), z 2] := by rfl

@[simp, grind =]
theorem cartesianToCylindrical_zero (z : EuclideanSpace ℝ (Fin 3)) :
    cartesianToCylindrical z 0 = Real.sqrt (z 0 ^ 2 + z 1 ^ 2) := by rfl

@[simp, grind =]
theorem cartesianToCylindrical_one (z : EuclideanSpace ℝ (Fin 3)) :
    cartesianToCylindrical z 1 = Real.arctan (z 1 / z 0) := by rfl

@[simp, grind =]
theorem cartesianToCylindrical_two (z : EuclideanSpace ℝ (Fin 3)) :
    cartesianToCylindrical z 2 = z 2 := by rfl

end CylindricalCharts

/-! ### Two-Point Curvilinear Kinematics, Shifter, Strain, and Jacobian -/

section TwoPointKinematics

/-- Curvilinear deformation gradient `X^a_A(x₀) = ∂(Ψₜ ∘ φ ∘ Φ₀)^a / ∂x₀^A` of a Euclidean point
motion `φ` expressed via reference chart `Φ₀` and current inverse chart `Ψₜ`. -/
noncomputable def curvilinearDefGrad {D : ℕ}
    (Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x₀ : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Curvilinear.jacobianMatrix (Ψₜ ∘ φ ∘ Φ₀) x₀

theorem curvilinearDefGrad_def {D : ℕ}
    (Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    curvilinearDefGrad Ψₜ Φ₀ φ x₀ = Curvilinear.jacobianMatrix (Ψₜ ∘ φ ∘ Φ₀) x₀ := by rfl

@[simp, grind =]
theorem curvilinearDefGrad_apply {D : ℕ}
    (Ψₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x₀ : EuclideanSpace ℝ (Fin D)) (a A : Fin D) :
    curvilinearDefGrad Ψₜ Φ₀ φ x₀ a A =
      Curvilinear.partialDeriv A (fun y ↦ Ψₜ (φ (Φ₀ y)) a) x₀ := by
  rw [curvilinearDefGrad_def, Curvilinear.jacobianMatrix_apply]
  rfl

/-- Physical components `X^{<aA>} = X^a_A * √(g_{t,aa}) / √(g_{0,AA})` (no sum) of a two-point
curvilinear tensor with respect to orthogonal curvilinear bases. -/
noncomputable def physicalDefGrad {ι : Type*} (G₀ Gₜ X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Matrix.of fun a A ↦ X a A * Real.sqrt (Gₜ a a) / Real.sqrt (G₀ A A)

theorem physicalDefGrad_def {ι : Type*} (G₀ Gₜ X : Matrix ι ι ℝ) :
    physicalDefGrad G₀ Gₜ X =
      Matrix.of fun a A ↦ X a A * Real.sqrt (Gₜ a a) / Real.sqrt (G₀ A A) := by rfl

@[simp, grind =]
theorem physicalDefGrad_apply {ι : Type*} (G₀ Gₜ X : Matrix ι ι ℝ) (a A : ι) :
    physicalDefGrad G₀ Gₜ X a A = X a A * Real.sqrt (Gₜ a a) / Real.sqrt (G₀ A A) := by rfl

/-- Two-point shifter matrix `S^a_A = ((J_{Φₜ}(xₜ))⁻¹ * J_{Φ₀}(x₀))^a_A` transporting reference
curvilinear contravariant components at `x₀` to current curvilinear contravariant components at
`xₜ`. -/
noncomputable def shifterMatrix {D : ℕ}
    (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  (Curvilinear.jacobianMatrix Φₜ xₜ)⁻¹ * Curvilinear.jacobianMatrix Φ₀ x₀

theorem shifterMatrix_def {D : ℕ}
    (Φₜ Φ₀ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜ x₀ : EuclideanSpace ℝ (Fin D)) :
    shifterMatrix Φₜ Φ₀ xₜ x₀ =
      (Curvilinear.jacobianMatrix Φₜ xₜ)⁻¹ * Curvilinear.jacobianMatrix Φ₀ x₀ := by rfl

/-- Metric-adjoint transpose `(Xᵀ)^A_a = (G₀⁻¹ * Xᵀ * Gₜ)^A_a` of a two-point curvilinear matrix
`X` with respect to reference metric `G₀` and current metric `Gₜ`. -/
noncomputable def metricAdjoint {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  G₀⁻¹ * Xᵀ * Gₜ

theorem metricAdjoint_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) :
    metricAdjoint G₀ Gₜ X = G₀⁻¹ * Xᵀ * Gₜ := by rfl

@[simp, grind =]
theorem metricAdjoint_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) (A a : ι) :
    metricAdjoint G₀ Gₜ X A a = ∑ B : ι, ∑ b : ι, G₀⁻¹ A B * X b B * Gₜ b a := by
  rw [metricAdjoint_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]

/-- Mixed-component right Cauchy-Green deformation tensor `C^A_B = ((Xᵀ)_{metric} * X)^A_B`. -/
noncomputable def curvilinearRightCG {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  metricAdjoint G₀ Gₜ X * X

theorem curvilinearRightCG_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) :
    curvilinearRightCG G₀ Gₜ X = metricAdjoint G₀ Gₜ X * X := by rfl

/-- Mixed-component left Cauchy-Green deformation tensor `b^a_b = (X * (Xᵀ)_{metric})^a_b`. -/
noncomputable def curvilinearLeftCG {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  X * metricAdjoint G₀ Gₜ X

theorem curvilinearLeftCG_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) :
    curvilinearLeftCG G₀ Gₜ X = X * metricAdjoint G₀ Gₜ X := by rfl

/-- Spatial logarithmic (Hencky) strain `ε = (1 / 2) • log(b)` via continuous functional calculus
on `Matrix ι ι ℝ`. -/
noncomputable def logarithmicStrain {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  (1 / 2 : ℝ) • cfc Real.log b

theorem logarithmicStrain_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (b : Matrix ι ι ℝ) :
    logarithmicStrain b = (1 / 2 : ℝ) • cfc Real.log b := by rfl

/-- Coordinate-invariant volume Jacobian `J = det(X) * (√(det Gₜ) / √(det G₀))` in curvilinear
coordinates. -/
noncomputable def curvilinearJacobian {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) : ℝ :=
  X.det * (Real.sqrt Gₜ.det / Real.sqrt G₀.det)

theorem curvilinearJacobian_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (G₀ Gₜ X : Matrix ι ι ℝ) :
    curvilinearJacobian G₀ Gₜ X = X.det * (Real.sqrt Gₜ.det / Real.sqrt G₀.det) := by rfl

end TwoPointKinematics

/-! ### Christoffel Symbols and Covariant Differential Operators -/

section CovariantCalculus

variable {D : ℕ}

/-- Christoffel symbol of the second kind `Γ^C_{AB}(x) = ∑_J (J_Φ(x)⁻¹)^C_J ∂_B (J_Φ)^J_A(x)` for
a curvilinear coordinate chart `Φ` on `EuclideanSpace ℝ (Fin D)`. -/
noncomputable def christoffelSymbol
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (C A B : Fin D) : ℝ :=
  ∑ J : Fin D,
    (Curvilinear.jacobianMatrix Φ x)⁻¹ C J *
      Curvilinear.partialDeriv B (fun y ↦ Curvilinear.jacobianMatrix Φ y J A) x

theorem christoffelSymbol_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (x : EuclideanSpace ℝ (Fin D)) (C A B : Fin D) :
    christoffelSymbol Φ x C A B =
      ∑ J : Fin D,
        (Curvilinear.jacobianMatrix Φ x)⁻¹ C J *
          Curvilinear.partialDeriv B (fun y ↦ Curvilinear.jacobianMatrix Φ y J A) x := by rfl

/-- Covariant derivative matrix `(W^A|_B)_{A, B} = ∂_B W^A + ∑_C Γ^A_{BC} W^C` of contravariant
vector field components `W` in a curvilinear coordinate chart `Φ`. -/
noncomputable def covariantDerivVec
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun A B ↦
    Curvilinear.partialDeriv B (W A) x +
      ∑ C : Fin D, christoffelSymbol Φ x A B C * W C x

theorem covariantDerivVec_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    covariantDerivVec Φ W x =
      Matrix.of fun A B ↦
        Curvilinear.partialDeriv B (W A) x +
          ∑ C : Fin D, christoffelSymbol Φ x A B C * W C x := by rfl

@[simp, grind =]
theorem covariantDerivVec_apply
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (A B : Fin D) :
    covariantDerivVec Φ W x A B =
      Curvilinear.partialDeriv B (W A) x +
        ∑ C : Fin D, christoffelSymbol Φ x A B C * W C x := by rfl

/-- Curvilinear divergence `Div(W) = ∑_A W^A|_A` of a contravariant vector field `W`. -/
noncomputable def covariantDivVec
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  (covariantDerivVec Φ W x).trace

theorem covariantDivVec_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) :
    covariantDivVec Φ W x = (covariantDerivVec Φ W x).trace := by rfl

/-- Covariant divergence `(div σ)^a = ∑_b ∂_b σ^{ab} + ∑_{b,c} σ^{ac} γ^b_{bc} + ∑_{b,c} σ^{bc}
γ^a_{bc}` of a contravariant second-order stress tensor `σ^{ab}`. -/
noncomputable def covariantDivContravariant2
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (a : Fin D) : ℝ :=
  (∑ b : Fin D, Curvilinear.partialDeriv b (fun y ↦ σ y a b) x) +
    (∑ b : Fin D, ∑ c : Fin D, σ x a c * christoffelSymbol Φ x b b c) +
    (∑ b : Fin D, ∑ c : Fin D, σ x b c * christoffelSymbol Φ x a b c)

theorem covariantDivContravariant2_def
    (Φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (σ : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (a : Fin D) :
    covariantDivContravariant2 Φ σ x a =
      (∑ b : Fin D, Curvilinear.partialDeriv b (fun y ↦ σ y a b) x) +
        (∑ b : Fin D, ∑ c : Fin D, σ x a c * christoffelSymbol Φ x b b c) +
        (∑ b : Fin D, ∑ c : Fin D, σ x b c * christoffelSymbol Φ x a b c) := by rfl

/-- Material two-point covariant divergence `(Div P)^a = ∑_A ∂_A P^{aA} + ∑_{A,B} P^{aA} Γ^B_{AB}
+ ∑_{A,b,c} P^{bA} γ^a_{bc} X^c_A` of the first Piola-Kirchhoff stress `P^{aA}`. -/
noncomputable def twoPointDivPK1
    (Φₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (X P : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (a : Fin D) : ℝ :=
  (∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ P y a A) x₀) +
    (∑ A : Fin D, ∑ B : Fin D, P x₀ a A * christoffelSymbol Φ₀ x₀ B A B) +
    (∑ A : Fin D, ∑ b : Fin D, ∑ c : Fin D,
      P x₀ b A * christoffelSymbol Φₜ (φ x₀) a b c * X x₀ c A)

theorem twoPointDivPK1_def
    (Φₜ Φ₀ φ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (X P : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (a : Fin D) :
    twoPointDivPK1 Φₜ Φ₀ φ X P x₀ a =
      (∑ A : Fin D, Curvilinear.partialDeriv A (fun y ↦ P y a A) x₀) +
        (∑ A : Fin D, ∑ B : Fin D, P x₀ a A * christoffelSymbol Φ₀ x₀ B A B) +
        (∑ A : Fin D, ∑ b : Fin D, ∑ c : Fin D,
          P x₀ b A * christoffelSymbol Φₜ (φ x₀) a b c * X x₀ c A) := by rfl

/-- Two-point material covariant gradient `(W^a|_B)_{a, B} = ∂_B W^a + ∑_{b,c} γ^a_{bc}(xₜ) X^c_B
W^b` of a spatial vector field `W` parametrized by reference coordinates `x₀`. -/
noncomputable def twoPointCovariantGrad
    (Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜOf : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun a B ↦
    Curvilinear.partialDeriv B (W a) x₀ +
      ∑ b : Fin D, ∑ c : Fin D,
        christoffelSymbol Φₜ (xₜOf x₀) a b c * X x₀ c B * W b x₀

theorem twoPointCovariantGrad_def
    (Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜOf : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) :
    twoPointCovariantGrad Φₜ xₜOf X W x₀ =
      Matrix.of fun a B ↦
        Curvilinear.partialDeriv B (W a) x₀ +
          ∑ b : Fin D, ∑ c : Fin D,
            christoffelSymbol Φₜ (xₜOf x₀) a b c * X x₀ c B * W b x₀ := by rfl

@[simp, grind =]
theorem twoPointCovariantGrad_apply
    (Φₜ : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (xₜOf : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D))
    (X : EuclideanSpace ℝ (Fin D) → Matrix (Fin D) (Fin D) ℝ)
    (W : Fin D → EuclideanSpace ℝ (Fin D) → ℝ)
    (x₀ : EuclideanSpace ℝ (Fin D)) (a B : Fin D) :
    twoPointCovariantGrad Φₜ xₜOf X W x₀ a B =
      Curvilinear.partialDeriv B (W a) x₀ +
        ∑ b : Fin D, ∑ c : Fin D,
          christoffelSymbol Φₜ (xₜOf x₀) a b c * X x₀ c B * W b x₀ := by rfl

end CovariantCalculus

/-! ### Elasto-Plastic Intermediate Metric, Jacobians, Stress Measures, and Cam-Clay Yield -/

section GoodbrakeMetric

variable {ι : Type*} [Fintype ι]

/-- Goodbrake pulled-back intermediate metric `g̊_{AB} = (Xpᵀ * G₀ * Xp)_{AB}` representing the
stress-free intermediate configuration metric on the reference coordinate tangent space. -/
def goodbrakeMetric (G₀ Xp : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Xpᵀ * G₀ * Xp

theorem goodbrakeMetric_def (G₀ Xp : Matrix ι ι ℝ) :
    goodbrakeMetric G₀ Xp = Xpᵀ * G₀ * Xp := by rfl

@[simp, grind =]
theorem goodbrakeMetric_apply (G₀ Xp : Matrix ι ι ℝ) (A B : ι) :
    goodbrakeMetric G₀ Xp A B = ∑ C : ι, ∑ D : ι, G₀ C D * Xp C A * Xp D B := by
  rw [goodbrakeMetric_def, Matrix.mul_apply]
  simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun C _ ↦ Finset.sum_congr rfl fun D _ ↦ ?_
  ring

end GoodbrakeMetric

section JacobiansAndPK1

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Elastic volume ratio `J^e = √(det b^e)` computed from the mixed elastic left Cauchy-Green
deformation matrix `b^e`. -/
noncomputable def elasticJacobian (be : Matrix ι ι ℝ) : ℝ :=
  Real.sqrt be.det

theorem elasticJacobian_def (be : Matrix ι ι ℝ) :
    elasticJacobian be = Real.sqrt be.det := by rfl

/-- Plastic volume ratio `J^p = det(X^p)` of the plastic deformation gradient `X^p`. -/
noncomputable def plasticJacobian (Xp : Matrix ι ι ℝ) : ℝ :=
  Xp.det

theorem plasticJacobian_def (Xp : Matrix ι ι ℝ) :
    plasticJacobian Xp = Xp.det := by rfl

/-- Contravariant first Piola-Kirchhoff stress `P^{aA} = J * ∑_b (X⁻¹)^A_b σ^{ab} =
(J • (σ * X⁻ᵀ))^{aA}`. -/
noncomputable def firstPiolaKirchhoff (J : ℝ) (X σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  J • (σ * X⁻¹ᵀ)

theorem firstPiolaKirchhoff_def (J : ℝ) (X σ : Matrix ι ι ℝ) :
    firstPiolaKirchhoff J X σ = J • (σ * X⁻¹ᵀ) := by rfl

@[simp, grind =]
theorem firstPiolaKirchhoff_apply (J : ℝ) (X σ : Matrix ι ι ℝ) (a A : ι) :
    firstPiolaKirchhoff J X σ a A = J * ∑ b : ι, X⁻¹ A b * σ a b := by
  rw [firstPiolaKirchhoff_def, Matrix.smul_apply, smul_eq_mul, Matrix.mul_apply]
  refine congrArg (J * ·) (Finset.sum_congr rfl fun b _ ↦ ?_)
  rw [Matrix.transpose_apply, mul_comm]

end JacobiansAndPK1

section ScaledStressMeasures

variable {ι : Type*}

/-- Semi-Kirchhoff stress tensor `ζ = J^e • σ` scaled by the elastic Jacobian `J^e`. -/
def semiKirchhoffStress (Je : ℝ) (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  Je • σ

theorem semiKirchhoffStress_def (Je : ℝ) (σ : Matrix ι ι ℝ) :
    semiKirchhoffStress Je σ = Je • σ := by rfl

@[simp, grind =]
theorem semiKirchhoffStress_apply (Je : ℝ) (σ : Matrix ι ι ℝ) (a b : ι) :
    semiKirchhoffStress Je σ a b = Je * σ a b := by rfl

/-- Kirchhoff stress tensor `τ = J • σ` scaled by the total Jacobian `J`. -/
def kirchhoffStress (J : ℝ) (σ : Matrix ι ι ℝ) : Matrix ι ι ℝ :=
  J • σ

theorem kirchhoffStress_def (J : ℝ) (σ : Matrix ι ι ℝ) :
    kirchhoffStress J σ = J • σ := by rfl

@[simp, grind =]
theorem kirchhoffStress_apply (J : ℝ) (σ : Matrix ι ι ℝ) (a b : ι) :
    kirchhoffStress J σ a b = J * σ a b := by rfl

/-- Eshelby-zeta stress tensor `ξ^ζ = ζ - ψ̄ • 1`, power-conjugate to the spatial plastic velocity
gradient `l^p` per unit intermediate volume. -/
def eshelbyZetaStress [DecidableEq ι] (ζ : Matrix ι ι ℝ) (ψBar : ℝ) : Matrix ι ι ℝ :=
  ζ - ψBar • (1 : Matrix ι ι ℝ)

theorem eshelbyZetaStress_def [DecidableEq ι] (ζ : Matrix ι ι ℝ) (ψBar : ℝ) :
    eshelbyZetaStress ζ ψBar = ζ - ψBar • (1 : Matrix ι ι ℝ) := by rfl

@[simp, grind =]
theorem eshelbyZetaStress_apply [DecidableEq ι] (ζ : Matrix ι ι ℝ) (ψBar : ℝ) (a b : ι) :
    eshelbyZetaStress ζ ψBar a b = ζ a b - ψBar * (1 : Matrix ι ι ℝ) a b := by
  simp [eshelbyZetaStress_def]

end ScaledStressMeasures

section CamClayInvariants

/-- Hydrostatic mean stress `p = (1 / 3) * tr(τ)` (tensile-positive solid-mechanics sign
convention) on `3 × 3` stress tensors. -/
noncomputable def meanStress (τ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (1 / 3 : ℝ) * τ.trace

theorem meanStress_def (τ : Matrix (Fin 3) (Fin 3) ℝ) :
    meanStress τ = (1 / 3 : ℝ) * τ.trace := by rfl

/-- Deviatoric Frobenius norm `ρ = ‖dev(τ)‖` of a `3 × 3` stress tensor. -/
noncomputable def deviatoricNorm (τ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ‖Elasticity.deviatoric τ‖

theorem deviatoricNorm_def (τ : Matrix (Fin 3) (Fin 3) ℝ) :
    deviatoricNorm τ = ‖Elasticity.deviatoric τ‖ := by rfl

/-- Equivalent von Mises deviatoric stress `q = √(3 / 2) * ρ` of a `3 × 3` stress tensor. -/
noncomputable def vonMisesStress (τ : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  Real.sqrt (3 / 2) * deviatoricNorm τ

theorem vonMisesStress_def (τ : Matrix (Fin 3) (Fin 3) ℝ) :
    vonMisesStress τ = Real.sqrt (3 / 2) * deviatoricNorm τ := by rfl

/-- Modified Cam-Clay yield function
`Φ(ξ^ζ, β^ζ) = (q^{ξ^ζ} / m)² + p^{ξ^ζ} (p^{ξ^ζ} - (p₀c + β^ζ))`
formulated in Eshelby-zeta stress space with critical-state slope `m` and initial consolidation
pressure `p₀c`. -/
noncomputable def modifiedCamClayYield
    (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) : ℝ :=
  (vonMisesStress ξ / m) ^ 2 + meanStress ξ * (meanStress ξ - (p₀c + β))

theorem modifiedCamClayYield_def
    (m p₀c : ℝ) (ξ : Matrix (Fin 3) (Fin 3) ℝ) (β : ℝ) :
    modifiedCamClayYield m p₀c ξ β =
      (vonMisesStress ξ / m) ^ 2 + meanStress ξ * (meanStress ξ - (p₀c + β)) := by rfl

end CamClayInvariants

end Papers.arxiv_2603_08220
