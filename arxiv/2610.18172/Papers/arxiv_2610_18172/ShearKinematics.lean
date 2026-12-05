module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Daniele A. Di Pietro, Simon Mendez,
Aurelio E. Spadotto, "Numerical simulation of biological capsules based on interface-fitted
polygonal meshes", arXiv:2610.18172 (v1), https://arxiv.org/abs/2610.18172.
Original paper copyright (c) 2026 Daniele A. Di Pietro, Simon Mendez, Aurelio E. Spadotto,
licensed under Creative Commons Attribution 4.0 International (CC BY 4.0)
(https://creativecommons.org/licenses/by/4.0/), provided without warranties
(see Section 5 of https://creativecommons.org/licenses/by/4.0/legalcode).
Modifications: mathematical statements and proofs translated and formalized in Lean 4;
no endorsement by the original authors is implied. See README.md. -/

public import PaperLib.Analysis.Matrix.ContinuumStrain

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

/-!
# Planar Linear Shear Flow Kinematics, Dimensionless Regimes, and Equivalent Inertia Ellipse

Formalization of the kinematic, dimensionless, and geometric deformation quantities in Section
4.2 of Di Pietro, Mendez, and Spadotto, *Numerical simulation of
biological capsules based on interface-fitted polygonal meshes* (`arXiv:2610.18172v1`):
planar linear shear flow and principal strain axis at `π / 4`, capillary number and benchmark
time-horizon scaling, Taylor deformation parameter, and equivalent inertia ellipse.

## Main declarations

- **Shear kinematics & principal strain axis**: `shearVelocity`, `shearGradMatrix`, `shearSymmGrad`,
  `shearSkewGrad`, `spatialGradMatrix`, `spatialSymmGrad`, `spatialDiv`, `newtonianStressField`,
  `matrixSpatialDiv`, `unitDir2D`, `inner_unitDir2D_spatialSymmGrad_shear`,
  `inner_unitDir2D_pi_div_four_spatialSymmGrad_shear`, `inner_spatialSymmGrad_shear_le_half`,
  `inner_unitDir2D_spatialSymmGrad_shear_eq_half_iff`,
  `spatialSymmGrad_shear_eigenvector_pi_div_four`,
  `spatialSymmGrad_shear_eigenvector_three_pi_div_four`.
- **Dimensionless regimes**: `capillaryNumber`, `elasticRelaxationTime`,
  `shearBenchmarkTimeStep`, `shearBenchmarkFinalTime`, `capillaryNumber_eq_relaxation_mul_shear`,
  `capillaryNumber_strictMono_shearRate`, `shearBenchmarkSteps_eq_six_hundred_div_ca`,
  `capillaryNumber_figure_seven_benchmark`.
- **Equivalent inertia ellipse & Taylor deformation**: `taylorDeformation`,
  `taylorDeformation_nonneg`, `taylorDeformation_lt_one`, `taylorDeformation_eq_zero_iff`,
  `taylorDeformation_scale_invariant`, `taylorDeformation_strictMono_aspectRatio`,
  `planarRotationMatrix`, `secondMomentEigenvalueMax`, `secondMomentEigenvalueMin`,
  `ellipseInertiaMatrix`, `tiltedEllipseInertiaMatrix`, `isSymm_tiltedEllipseInertiaMatrix`,
  `posDef_tiltedEllipseInertiaMatrix`, `aspectRatio_eq_sqrt_secondMomentEigenvalues`,
  `taylorDeformation_eq_from_secondMomentEigenvalues`,
  `tiltedEllipseInertiaMatrix_double_angle_tilt`.

## Source correspondence

- `capsHHO.tex`, Subsection `\label{subsec:test.shear}`
  (lines 722–763), Equations `\label{eq:stress}` and `\label{eq:stokes-pb}`, and Figures
  `\label{fig:shear.overview}` and `\label{fig:shear.results}`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2610_18172

open scoped InnerProductSpace Matrix Matrix.Norms.Frobenius

/-! ### 1. Pure Linear Shear Flow Kinematics and Principal Strain Axis -/

section ShearKinematics

/-- Far-field planar linear shear velocity `v(x, y) = (ω y, 0)` (`v = ω y \hat{x}`). -/
noncomputable def shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![ω * x 1, 0]
theorem shearVelocity_def (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity ω x = WithLp.toLp 2 ![ω * x 1, 0] := by rfl
@[simp, grind =] theorem shearVelocity_apply_zero (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity ω x 0 = ω * x 1 := by rfl
@[simp, grind =] theorem shearVelocity_apply_one (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity ω x 1 = 0 := by rfl
@[simp, grind =] theorem shearVelocity_zero_left (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity 0 x = 0 := by ext i; fin_cases i <;> simp
@[simp, grind =] theorem shearVelocity_zero_right (ω : ℝ) :
    shearVelocity ω 0 = 0 := by ext i; fin_cases i <;> simp

/-- Constant spatial velocity-gradient matrix `[[0, ω], [0, 0]]` of planar linear shear flow. -/
def shearGradMatrix (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![0, ω], ![0, 0]]
theorem shearGradMatrix_def (ω : ℝ) : shearGradMatrix ω = Matrix.of ![![0, ω], ![0, 0]] := by rfl
@[simp, grind =] theorem shearGradMatrix_apply (ω : ℝ) (i j : Fin 2) :
    shearGradMatrix ω i j = Matrix.of ![![0, ω], ![0, 0]] i j := by rfl

/-- Constant symmetric strain-rate matrix `[[0, ω / 2], [ω / 2, 0]]` of planar linear shear. -/
noncomputable def shearSymmGrad (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, ω / 2], ![ω / 2, 0]]
theorem shearSymmGrad_def (ω : ℝ) :
    shearSymmGrad ω = Matrix.of ![![0, ω / 2], ![ω / 2, 0]] := by rfl
@[simp, grind =] theorem shearSymmGrad_apply (ω : ℝ) (i j : Fin 2) :
    shearSymmGrad ω i j = Matrix.of ![![0, ω / 2], ![ω / 2, 0]] i j := by rfl

/-- Constant skew-symmetric spin matrix `[[0, ω / 2], [-ω / 2, 0]]` of planar linear shear. -/
noncomputable def shearSkewGrad (ω : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, ω / 2], ![-ω / 2, 0]]
theorem shearSkewGrad_def (ω : ℝ) :
    shearSkewGrad ω = Matrix.of ![![0, ω / 2], ![-ω / 2, 0]] := by rfl
@[simp, grind =] theorem shearSkewGrad_apply (ω : ℝ) (i j : Fin 2) :
    shearSkewGrad ω i j = Matrix.of ![![0, ω / 2], ![-ω / 2, 0]] i j := by rfl

/-- `shearVelocity ω` agrees with the continuous linear map induced by `shearGradMatrix ω`. -/
theorem shearVelocity_eq_toEuclideanCLM (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    shearVelocity ω x = Matrix.toEuclideanCLM (𝕜 := ℝ) (shearGradMatrix ω) x := by
  apply WithLp.ofLp_injective 2; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct]

/-- Exact Fréchet derivative of `shearVelocity ω` at any point `x : EuclideanSpace ℝ (Fin 2)`. -/
theorem hasFDerivAt_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (shearVelocity ω) (Matrix.toEuclideanCLM (𝕜 := ℝ) (shearGradMatrix ω)) x := by
  have hfun : shearVelocity ω = ⇑(Matrix.toEuclideanCLM (𝕜 := ℝ) (shearGradMatrix ω)) := by
    ext y i; exact congrArg (· i) (shearVelocity_eq_toEuclideanCLM ω y)
  rw [hfun]; exact (Matrix.toEuclideanCLM (𝕜 := ℝ) (shearGradMatrix ω)).hasFDerivAt

/-- `shearVelocity ω` is Fréchet differentiable everywhere on `EuclideanSpace ℝ (Fin 2)`. -/
theorem differentiable_shearVelocity (ω : ℝ) : Differentiable ℝ (shearVelocity ω) :=
  fun x ↦ (hasFDerivAt_shearVelocity ω x).differentiableAt
@[simp, grind =] theorem fderiv_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (shearVelocity ω) x = Matrix.toEuclideanCLM (𝕜 := ℝ) (shearGradMatrix ω) :=
  (hasFDerivAt_shearVelocity ω x).fderiv
@[simp, grind =] theorem deformationMatrix_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.deformationMatrix (shearVelocity ω) x = shearGradMatrix ω :=
  Matrix.deformationMatrix_eq_of_hasFDerivAt (hasFDerivAt_shearVelocity ω x)

/-- Spatial velocity Jacobian `(∇v(x))_{i,j} = ∂_{x_j} v_i(x)` of an Eulerian planar velocity. -/
noncomputable def spatialGradMatrix (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1)
theorem spatialGradMatrix_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : spatialGradMatrix v x =
      Matrix.of fun i j ↦ fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem spatialGradMatrix_apply
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) :
    spatialGradMatrix v x i j = fderiv ℝ (fun y ↦ v y i) x (EuclideanSpace.single j 1) := by rfl

/-- When `v` is differentiable at `x`, `spatialGradMatrix v x = Matrix.deformationMatrix v x`. -/
theorem spatialGradMatrix_eq_deformationMatrix
    {v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v x) : spatialGradMatrix v x = Matrix.deformationMatrix v x := by
  ext i j
  have hcomp := (EuclideanSpace.proj (𝕜 := ℝ) i).hasFDerivAt.comp x hv.hasFDerivAt
  rw [spatialGradMatrix_apply, show (fun y ↦ v y i) = (EuclideanSpace.proj (𝕜 := ℝ) i) ∘ v from rfl,
    hcomp.fderiv, ContinuousLinearMap.comp_apply, ← Matrix.deformationMatrix_mulVec]
  change (Matrix.toLpLin 2 2 (Matrix.deformationMatrix v x) (EuclideanSpace.single j 1)).ofLp i = _
  rw [Matrix.ofLp_toLpLin, Matrix.toLin'_apply]
  change (Matrix.deformationMatrix v x *ᵥ Pi.single j 1) i = _
  rw [Matrix.mulVec_single_one, Matrix.col_apply]

/-- Addition rule for `spatialGradMatrix` of differentiable planar velocity fields. -/
theorem spatialGradMatrix_add
    {v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x) :
    spatialGradMatrix (v + u) x = spatialGradMatrix v x + spatialGradMatrix u x := by
  ext i j
  have hvi : DifferentiableAt ℝ (fun y ↦ v y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hv
  have hui : DifferentiableAt ℝ (fun y ↦ u y i) x :=
    (EuclideanSpace.proj (𝕜 := ℝ) i).differentiableAt.comp x hu
  simp only [spatialGradMatrix_apply, Matrix.add_apply]
  change fderiv ℝ ((fun y ↦ v y i) + (fun y ↦ u y i)) x (EuclideanSpace.single j 1) = _
  rw [fderiv_add hvi hui]; rfl

/-- Symmetric spatial velocity gradient `∇_s v(x) = (spatialGradMatrix v x).infinitesimalStrain`. -/
noncomputable def spatialSymmGrad (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.infinitesimalStrain (spatialGradMatrix v x)
theorem spatialSymmGrad_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) :
    spatialSymmGrad v x = Matrix.infinitesimalStrain (spatialGradMatrix v x) := by rfl
@[simp, grind =] theorem spatialSymmGrad_apply
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) : spatialSymmGrad v x i j =
      (1 / 2 : ℝ) * (spatialGradMatrix v x i j + spatialGradMatrix v x j i) :=
  Matrix.infinitesimalStrain_apply (spatialGradMatrix v x) i j

/-- Addition rule for `spatialSymmGrad` of differentiable planar velocity fields. -/
theorem spatialSymmGrad_add
    {v u : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)} {x : EuclideanSpace ℝ (Fin 2)}
    (hv : DifferentiableAt ℝ v x) (hu : DifferentiableAt ℝ u x) :
    spatialSymmGrad (v + u) x = spatialSymmGrad v x + spatialSymmGrad u x := by
  rw [spatialSymmGrad_def, spatialGradMatrix_add hv hu, Matrix.infinitesimalStrain_add,
    ← spatialSymmGrad_def, ← spatialSymmGrad_def]

/-- Spatial divergence `∇ · v(x) = tr(∇v(x))` of a planar velocity field `v` at `x`. -/
noncomputable def spatialDiv (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ := (spatialGradMatrix v x).trace
theorem spatialDiv_def (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : spatialDiv v x = (spatialGradMatrix v x).trace := by rfl
@[simp, grind =] theorem trace_spatialSymmGrad
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    (spatialSymmGrad v x).trace = spatialDiv v x :=
  Matrix.trace_infinitesimalStrain (spatialGradMatrix v x)

/-- Exact spatial velocity-gradient matrix of `shearVelocity ω`. -/
@[simp, grind =] theorem spatialGradMatrix_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialGradMatrix (shearVelocity ω) x = shearGradMatrix ω := by
  rw [spatialGradMatrix_eq_deformationMatrix (differentiable_shearVelocity ω x),
    deformationMatrix_shearVelocity]

/-- Pure planar linear shear flow is divergence-free (incompressible) everywhere. -/
theorem trace_spatialGradMatrix_shearVelocity
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    (spatialGradMatrix (shearVelocity ω) x).trace = 0 := by simp [Matrix.trace_fin_two]
@[simp, grind =] theorem spatialDiv_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialDiv (shearVelocity ω) x = 0 := trace_spatialGradMatrix_shearVelocity ω x

/-- Symmetric strain-rate tensor `∇_s v` of `shearVelocity ω` equals `[[0, ω / 2], [ω / 2, 0]]`. -/
@[simp, grind =] theorem spatialSymmGrad_shearVelocity (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    spatialSymmGrad (shearVelocity ω) x = shearSymmGrad ω := by
  rw [spatialSymmGrad_def, spatialGradMatrix_shearVelocity]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Skew-symmetric spin tensor of `shearVelocity ω` equals `[[0, ω / 2], [-ω / 2, 0]]`. -/
theorem infinitesimalRotation_spatialGradMatrix_shearVelocity
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    Matrix.infinitesimalRotation (spatialGradMatrix (shearVelocity ω) x) = shearSkewGrad ω := by
  rw [spatialGradMatrix_shearVelocity]; ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Eulerian Newtonian Cauchy stress tensor field `σ(x) = 2 μ(x) ∇_s v(x) - p(x) I`. -/
noncomputable def newtonianStressField (μ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
    (x : EuclideanSpace ℝ (Fin 2)) : Matrix (Fin 2) (Fin 2) ℝ :=
  (2 * μ x) • spatialSymmGrad v x - p x • (1 : Matrix (Fin 2) (Fin 2) ℝ)
theorem newtonianStressField_def (μ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2)) :
    newtonianStressField μ p v x =
      (2 * μ x) • spatialSymmGrad v x - p x • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by rfl
@[simp, grind =] theorem newtonianStressField_apply (μ p : EuclideanSpace ℝ (Fin 2) → ℝ)
    (v : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (x : EuclideanSpace ℝ (Fin 2))
    (i j : Fin 2) : newtonianStressField μ p v x i j =
      2 * μ x * spatialSymmGrad v x i j - p x * (1 : Matrix (Fin 2) (Fin 2) ℝ) i j := by
  simp [newtonianStressField_def]

/-- Row-wise spatial divergence `(∇ · σ(x))_i = ∑_j ∂_{x_j} σ_{i,j}(x)` of a planar tensor field. -/
noncomputable def matrixSpatialDiv (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i ↦ ∑ j : Fin 2, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1)
theorem matrixSpatialDiv_def (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : matrixSpatialDiv σ x =
      WithLp.toLp 2 fun i ↦
        ∑ j : Fin 2, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1) := by rfl
@[simp, grind =] theorem matrixSpatialDiv_apply
    (σ : EuclideanSpace ℝ (Fin 2) → Matrix (Fin 2) (Fin 2) ℝ) (x : EuclideanSpace ℝ (Fin 2))
    (i : Fin 2) : matrixSpatialDiv σ x i =
      ∑ j : Fin 2, fderiv ℝ (fun y ↦ σ y i j) x (EuclideanSpace.single j 1) := by rfl
@[simp] theorem matrixSpatialDiv_const (S : Matrix (Fin 2) (Fin 2) ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : matrixSpatialDiv (fun _ ↦ S) x = 0 := by ext i; simp

/-- Newtonian stress field of `shearVelocity ω` for uniform viscosity `μ` and zero pressure. -/
theorem newtonianStressField_shearVelocity (μ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    newtonianStressField (fun _ ↦ μ) (fun _ ↦ 0) (shearVelocity ω) x =
      Matrix.of ![![0, μ * ω], ![μ * ω, 0]] := by
  rw [newtonianStressField_def, spatialSymmGrad_shearVelocity]
  ext i j; fin_cases i <;> fin_cases j <;> simp <;> ring

/-- Stationary homogeneous Stokes momentum balance: zero stress divergence for `shearVelocity ω`. -/
@[simp] theorem matrixSpatialDiv_newtonianStressField_shearVelocity
    (μ p₀ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    matrixSpatialDiv (newtonianStressField (fun _ ↦ μ) (fun _ ↦ p₀) (shearVelocity ω)) x = 0 := by
  have hconst : newtonianStressField (fun _ ↦ μ) (fun _ ↦ p₀) (shearVelocity ω) =
      fun _ ↦ (2 * μ) • shearSymmGrad ω - p₀ • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    ext y i j; rw [newtonianStressField_def, spatialSymmGrad_shearVelocity]
  rw [hconst, matrixSpatialDiv_const]

/-- Planar unit direction vector `(cos θ, sin θ)` in `EuclideanSpace ℝ (Fin 2)` at angle `θ`. -/
noncomputable def unitDir2D (θ : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![Real.cos θ, Real.sin θ]
theorem unitDir2D_def (θ : ℝ) : unitDir2D θ = WithLp.toLp 2 ![Real.cos θ, Real.sin θ] := by rfl
@[simp, grind =] theorem unitDir2D_apply_zero (θ : ℝ) : unitDir2D θ 0 = Real.cos θ := by rfl
@[simp, grind =] theorem unitDir2D_apply_one (θ : ℝ) : unitDir2D θ 1 = Real.sin θ := by rfl
@[simp, grind =] theorem norm_unitDir2D (θ : ℝ) : ‖unitDir2D θ‖ = 1 := by
  refine (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp ?_
  rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
  simpa only [unitDir2D_apply_zero, unitDir2D_apply_one, Real.norm_eq_abs, sq_abs, one_pow] using
    Real.cos_sq_add_sin_sq θ

/-- Every unit vector in `EuclideanSpace ℝ (Fin 2)` is of the form `unitDir2D θ` for some `θ`. -/
theorem exists_unitDir2D_of_norm_eq_one {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1) :
    ∃ θ : ℝ, unitDir2D θ = u := by
  have hsq : u 0 ^ 2 + u 1 ^ 2 = 1 := by
    have hnorm := EuclideanSpace.norm_sq_eq u; rw [hu, one_pow, Fin.sum_univ_two] at hnorm
    simpa only [Real.norm_eq_abs, sq_abs] using hnorm.symm
  have habs : |u 0| ≤ 1 := by rw [← sq_le_one_iff_abs_le_one]; nlinarith [sq_nonneg (u 1)]
  obtain ⟨hneg1, hle1⟩ := abs_le.mp habs
  let φ := Real.arccos (u 0); have hcos : Real.cos φ = u 0 := Real.cos_arccos hneg1 hle1
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp
      (by nlinarith [Real.cos_sq_add_sin_sq φ, hcos, hsq] : Real.sin φ ^ 2 = u 1 ^ 2) with hs | hs
  · exact ⟨φ, by ext i; fin_cases i <;> simp [hcos, hs]⟩
  · exact ⟨-φ, by ext i; fin_cases i <;> simp [hcos, Real.sin_neg, hs]⟩

/-- Quadratic strain-rate form of `shearVelocity ω` along `unitDir2D θ` is `(ω / 2) sin(2 θ)`. -/
theorem inner_unitDir2D_spatialSymmGrad_shear (ω θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D θ,
      WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D θ).ofLp)⟫_ℝ =
      (ω / 2) * Real.sin (2 * θ) := by
  rw [spatialSymmGrad_shearVelocity, PiLp.inner_apply, Fin.sum_univ_two, Real.sin_two_mul]
  simp [Matrix.mulVec, dotProduct]; ring

/-- At `θ = π / 4`, the quadratic strain-rate form of `shearVelocity ω` attains `ω / 2`. -/
theorem inner_unitDir2D_pi_div_four_spatialSymmGrad_shear
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D (Real.pi / 4),
      WithLp.toLp 2
        (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D (Real.pi / 4)).ofLp)⟫_ℝ = ω / 2 := by
  rw [inner_unitDir2D_spatialSymmGrad_shear, show 2 * (Real.pi / 4) = Real.pi / 2 by ring,
    Real.sin_pi_div_two, mul_one]

/-- Principal extensional eigenvector: `unitDir2D (π / 4)` has eigenvalue `+ω / 2`. -/
theorem spatialSymmGrad_shear_eigenvector_pi_div_four (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D (Real.pi / 4)).ofLp) =
      (ω / 2) • unitDir2D (Real.pi / 4) := by
  rw [spatialSymmGrad_shearVelocity]
  ext i; fin_cases i <;>
    simp [Matrix.mulVec, dotProduct, Real.cos_pi_div_four, Real.sin_pi_div_four]

/-- Principal compressional eigenvector: `unitDir2D (3 π / 4)` has eigenvalue `-ω / 2`. -/
theorem spatialSymmGrad_shear_eigenvector_three_pi_div_four
    (ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D (3 * Real.pi / 4)).ofLp) =
      (-(ω / 2)) • unitDir2D (3 * Real.pi / 4) := by
  have hcos : Real.cos (3 * Real.pi / 4) = -Real.sin (3 * Real.pi / 4) := by
    rw [show 3 * Real.pi / 4 = Real.pi - Real.pi / 4 by ring, Real.cos_pi_sub, Real.sin_pi_sub,
      Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [spatialSymmGrad_shearVelocity]; ext i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, hcos]

/-- For `0 ≤ ω`, the quadratic strain-rate form over any angle `θ` is bounded above by `ω / 2`. -/
theorem inner_unitDir2D_spatialSymmGrad_shear_le_half
    {ω : ℝ} (hω : 0 ≤ ω) (θ : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D θ,
      WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D θ).ofLp)⟫_ℝ ≤ ω / 2 := by
  rw [inner_unitDir2D_spatialSymmGrad_shear]; nlinarith [Real.sin_le_one (2 * θ), hω]

/-- Over all unit vectors `u` in `ℝ²`, when `0 ≤ ω`, the quadratic strain-rate form is `≤ ω / 2`. -/
theorem inner_spatialSymmGrad_shear_le_half
    {ω : ℝ} (hω : 0 ≤ ω) {u : EuclideanSpace ℝ (Fin 2)} (hu : ‖u‖ = 1)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪u, WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ u.ofLp)⟫_ℝ ≤ ω / 2 := by
  obtain ⟨θ, rfl⟩ := exists_unitDir2D_of_norm_eq_one hu
  exact inner_unitDir2D_spatialSymmGrad_shear_le_half hω θ x

/-- Uniqueness of the principal extensional axis in `[0, π)` at `θ = π / 4` (line 726). -/
theorem inner_unitDir2D_spatialSymmGrad_shear_eq_half_iff
    {ω θ : ℝ} (hω : 0 < ω) (hθ₀ : 0 ≤ θ) (hθπ : θ < Real.pi) (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪unitDir2D θ,
      WithLp.toLp 2 (spatialSymmGrad (shearVelocity ω) x *ᵥ (unitDir2D θ).ofLp)⟫_ℝ =
      ω / 2 ↔ θ = Real.pi / 4 := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ inner_unitDir2D_pi_div_four_spatialSymmGrad_shear ω x⟩
  rw [inner_unitDir2D_spatialSymmGrad_shear] at h
  have hsin : Real.sin (2 * θ) = 1 := mul_left_cancel₀ (by positivity : ω / 2 ≠ 0) (by linarith)
  obtain ⟨k, hk⟩ := Real.sin_eq_one_iff.mp hsin
  have hpi := Real.pi_pos
  have hk_lt : k < 1 := by
    by_contra hge; push Not at hge; nlinarith [show (1 : ℝ) ≤ k by exact_mod_cast hge]
  have hk_gt : -1 < k := by
    by_contra hle; push Not at hle; nlinarith [show (k : ℝ) ≤ -1 by exact_mod_cast hle]
  have hk0 : k = 0 := by omega
  subst hk0; linarith

end ShearKinematics

/-! ### 2. Dimensionless Capillary Number, Relaxation Time, and Benchmark Regimes -/

section DimensionlessNumbers

/-- Non-dimensional capillary number `Ca := R μ ω / λ_str` (Section 4.2, line 743). -/
noncomputable def capillaryNumber (R μ ω lamStr : ℝ) : ℝ := R * μ * ω / lamStr
theorem capillaryNumber_def (R μ ω lamStr : ℝ) :
    capillaryNumber R μ ω lamStr = R * μ * ω / lamStr := by rfl
@[simp, grind =] theorem capillaryNumber_zero_shear (R μ lamStr : ℝ) :
    capillaryNumber R μ 0 lamStr = 0 := by simp [capillaryNumber_def]

/-- Characteristic elastic relaxation time `τ_str := R μ / λ_str` (Section 4.2, line 749). -/
noncomputable def elasticRelaxationTime (R μ lamStr : ℝ) : ℝ := R * μ / lamStr
theorem elasticRelaxationTime_def (R μ lamStr : ℝ) :
    elasticRelaxationTime R μ lamStr = R * μ / lamStr := by rfl

/-- Benchmark discrete time step `τ = 10⁻² τ_str` (Section 4.2, line 749). -/
noncomputable def shearBenchmarkTimeStep (R μ lamStr : ℝ) : ℝ :=
  (1 / 100 : ℝ) * elasticRelaxationTime R μ lamStr
theorem shearBenchmarkTimeStep_def (R μ lamStr : ℝ) :
    shearBenchmarkTimeStep R μ lamStr = (1 / 100 : ℝ) * elasticRelaxationTime R μ lamStr := by rfl

/-- Benchmark simulation horizon `t_final = 6 / ω` (Section 4.2, line 750). -/
noncomputable def shearBenchmarkFinalTime (ω : ℝ) : ℝ := 6 / ω
theorem shearBenchmarkFinalTime_def (ω : ℝ) : shearBenchmarkFinalTime ω = 6 / ω := by rfl

/-- `Ca = τ_str * ω`. -/
theorem capillaryNumber_eq_relaxation_mul_shear (R μ ω lamStr : ℝ) :
    capillaryNumber R μ ω lamStr = elasticRelaxationTime R μ lamStr * ω := by
  simp only [capillaryNumber_def, elasticRelaxationTime_def]; ring

/-- Positivity of `elasticRelaxationTime` for positive radius, viscosity, and stretching modulus. -/
theorem elasticRelaxationTime_pos {R μ lamStr : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hLam : 0 < lamStr) : 0 < elasticRelaxationTime R μ lamStr := by
  rw [elasticRelaxationTime_def]; positivity

/-- Positivity of `capillaryNumber` in physical shear regimes (`0 < R, μ, ω, lamStr`). -/
theorem capillaryNumber_pos {R μ ω lamStr : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hω : 0 < ω) (hLam : 0 < lamStr) :
    0 < capillaryNumber R μ ω lamStr := by rw [capillaryNumber_def]; positivity

/-- Calibrating `Ca` via `ω` (line 748): `ω ↦ capillaryNumber R μ ω lamStr` is strictly monotone. -/
theorem capillaryNumber_strictMono_shearRate {R μ lamStr : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hLam : 0 < lamStr) :
    StrictMono (fun ω ↦ capillaryNumber R μ ω lamStr) := fun _ _ hlt ↦ by
  simpa only [capillaryNumber_eq_relaxation_mul_shear] using
    mul_lt_mul_of_pos_left hlt (elasticRelaxationTime_pos hR hμ hLam)

/-- Step-count scaling `t_final / τ = 600 / Ca` when `τ = 10⁻² τ_str` and `t_final = 6 / ω`. -/
theorem shearBenchmarkSteps_eq_six_hundred_div_ca {R μ ω lamStr : ℝ}
    (hR : 0 < R) (hμ : 0 < μ) (hω : 0 < ω) (hLam : 0 < lamStr) :
    shearBenchmarkFinalTime ω / shearBenchmarkTimeStep R μ lamStr =
      600 / capillaryNumber R μ ω lamStr := by
  have hR0 := hR.ne'; have hμ0 := hμ.ne'; have hω0 := hω.ne'; have hLam0 := hLam.ne'
  rw [shearBenchmarkFinalTime_def, shearBenchmarkTimeStep_def, elasticRelaxationTime_def,
    capillaryNumber_def]
  field_simp; ring

/-- Concrete Figure 7 regime: `R = 0.25, μ = 1, ω = 1 / 2,
lamStr = 1` gives `Ca = 0.125 = 1 / 8`. -/
theorem capillaryNumber_figure_seven_benchmark :
    capillaryNumber (1 / 4) 1 (1 / 2) 1 = (1 / 8 : ℝ) := by rw [capillaryNumber_def]; norm_num

end DimensionlessNumbers

/-! ### 3. Equivalent Inertia Ellipse, Tilting Angle, and Taylor Deformation Parameter -/

section InertiaEllipseAndTaylorDeformation

/-- Taylor deformation parameter `δ_def := (D - d) / (D + d)` (Section 4.2, line 754). -/
noncomputable def taylorDeformation (D d : ℝ) : ℝ := (D - d) / (D + d)
theorem taylorDeformation_def (D d : ℝ) : taylorDeformation D d = (D - d) / (D + d) := by rfl
@[simp, grind =] theorem taylorDeformation_self (D : ℝ) : taylorDeformation D D = 0 := by
  simp [taylorDeformation_def]

/-- Nonnegativity of `taylorDeformation D d` whenever `0 < d` and `d ≤ D`. -/
theorem taylorDeformation_nonneg {D d : ℝ} (hd : 0 < d) (hdD : d ≤ D) :
    0 ≤ taylorDeformation D d := by
  rw [taylorDeformation_def]; exact div_nonneg (sub_nonneg.mpr hdD) (by linarith)

/-- Strict upper bound `taylorDeformation D d < 1` whenever `0 < d` and `0 ≤ D`. -/
theorem taylorDeformation_lt_one {D d : ℝ} (hd : 0 < d) (hD : 0 ≤ D) :
    taylorDeformation D d < 1 := by rw [taylorDeformation_def, div_lt_one (by linarith)]; linarith

/-- Circular undeformed characterization: for `0 < d, D`, `taylorDeformation D d = 0 ↔ D = d`. -/
theorem taylorDeformation_eq_zero_iff {D d : ℝ} (hd : 0 < d) (hD : 0 < D) :
    taylorDeformation D d = 0 ↔ D = d := by
  rw [taylorDeformation_def, div_eq_zero_iff]
  have hsum : D + d ≠ 0 := by linarith
  simp [hsum, sub_eq_zero]

/-- Scale invariance under simultaneous dilation `c > 0`. -/
theorem taylorDeformation_scale_invariant {c D d : ℝ} (hc : 0 < c) :
    taylorDeformation (c * D) (c * d) = taylorDeformation D d := by
  rw [taylorDeformation_def, taylorDeformation_def, ← mul_sub, ← mul_add,
    mul_div_mul_left _ _ hc.ne']

/-- Aspect-ratio formula `taylorDeformation D d = (D / d - 1) / (D / d + 1)` when `0 < d`. -/
theorem taylorDeformation_eq_aspectRatio {D d : ℝ} (hd : 0 < d) :
    taylorDeformation D d = (D / d - 1) / (D / d + 1) := by
  have hd0 := hd.ne'; rw [taylorDeformation_def]; field_simp

/-- Strict monotonicity of `taylorDeformation` in the aspect ratio `D / d` on `(0, ∞)`. -/
theorem taylorDeformation_strictMono_aspectRatio {D₁ d₁ D₂ d₂ : ℝ}
    (hd₁ : 0 < d₁) (hD₁ : 0 < D₁) (hd₂ : 0 < d₂) (hD₂ : 0 < D₂) (hr : D₁ / d₁ < D₂ / d₂) :
    taylorDeformation D₁ d₁ < taylorDeformation D₂ d₂ := by
  rw [taylorDeformation_eq_aspectRatio hd₁, taylorDeformation_eq_aspectRatio hd₂,
    div_lt_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Counter-clockwise 2D rotation matrix `R(θ) = [[cos θ, -sin θ], [sin θ, cos θ]]`. -/
noncomputable def planarRotationMatrix (θ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]]
theorem planarRotationMatrix_def (θ : ℝ) : planarRotationMatrix θ =
    Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] := by rfl
@[simp, grind =] theorem planarRotationMatrix_apply (θ : ℝ) (i j : Fin 2) :
    planarRotationMatrix θ i j =
      Matrix.of ![![Real.cos θ, -Real.sin θ], ![Real.sin θ, Real.cos θ]] i j := by rfl

@[simp, grind =] theorem transpose_mul_planarRotationMatrix (θ : ℝ) :
    (planarRotationMatrix θ)ᵀ * planarRotationMatrix θ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

@[simp, grind =] theorem planarRotationMatrix_mul_transpose (θ : ℝ) :
    planarRotationMatrix θ * (planarRotationMatrix θ)ᵀ = 1 := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
  · linear_combination Real.cos_sq_add_sin_sq θ
  · ring
  · ring
  · linear_combination Real.sin_sq_add_cos_sq θ

/-- `planarRotationMatrix θ` belongs to `Matrix.orthogonalGroup (Fin 2) ℝ`. -/
theorem planarRotationMatrix_mem_orthogonalGroup (θ : ℝ) :
    planarRotationMatrix θ ∈ Matrix.orthogonalGroup (Fin 2) ℝ := by
  rw [← Matrix.rightCauchyGreen_eq_one_iff_mem_orthogonalGroup, Matrix.rightCauchyGreen_def]
  exact transpose_mul_planarRotationMatrix θ

/-- Major principal second moment `λ_max = π D³ d / 64` of a uniform filled ellipse. -/
noncomputable def secondMomentEigenvalueMax (D d : ℝ) : ℝ := Real.pi * D ^ 3 * d / 64
theorem secondMomentEigenvalueMax_def (D d : ℝ) :
    secondMomentEigenvalueMax D d = Real.pi * D ^ 3 * d / 64 := by rfl

/-- Minor principal second moment `λ_min = π D d³ / 64` of a uniform filled ellipse. -/
noncomputable def secondMomentEigenvalueMin (D d : ℝ) : ℝ := Real.pi * D * d ^ 3 / 64
theorem secondMomentEigenvalueMin_def (D d : ℝ) :
    secondMomentEigenvalueMin D d = Real.pi * D * d ^ 3 / 64 := by rfl

/-- Principal-frame area second-moment covariance matrix of an axis-aligned ellipse. -/
noncomputable def ellipseInertiaMatrix (D d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.diagonal ![secondMomentEigenvalueMax D d, secondMomentEigenvalueMin D d]
theorem ellipseInertiaMatrix_def (D d : ℝ) : ellipseInertiaMatrix D d =
    Matrix.diagonal ![secondMomentEigenvalueMax D d, secondMomentEigenvalueMin D d] := by rfl

/-- Second-moment / inertia covariance matrix `R(θ_tilt) * ellipseInertiaMatrix D d * R(θ_tilt)ᵀ`
of an ellipse with axes `D, d` tilted by `θ_tilt` from `\hat{x}` (Section 4.2, lines 756–757). -/
noncomputable def tiltedEllipseInertiaMatrix (D d θ_tilt : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  planarRotationMatrix θ_tilt * ellipseInertiaMatrix D d * (planarRotationMatrix θ_tilt)ᵀ
theorem tiltedEllipseInertiaMatrix_def (D d θ_tilt : ℝ) :
    tiltedEllipseInertiaMatrix D d θ_tilt =
      planarRotationMatrix θ_tilt * ellipseInertiaMatrix D d *
        (planarRotationMatrix θ_tilt)ᵀ := by rfl

@[simp, grind =] theorem tiltedEllipseInertiaMatrix_zero_tilt (D d : ℝ) :
    tiltedEllipseInertiaMatrix D d 0 = ellipseInertiaMatrix D d := by
  have hR0 : planarRotationMatrix 0 = 1 := by ext i j; fin_cases i <;> fin_cases j <;> simp
  rw [tiltedEllipseInertiaMatrix_def, hR0, Matrix.transpose_one, Matrix.one_mul, Matrix.mul_one]

/-- Symmetry of `tiltedEllipseInertiaMatrix`. -/
theorem isSymm_tiltedEllipseInertiaMatrix (D d θ_tilt : ℝ) :
    (tiltedEllipseInertiaMatrix D d θ_tilt).IsSymm := by
  rw [Matrix.IsSymm, tiltedEllipseInertiaMatrix_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_transpose, ellipseInertiaMatrix_def, Matrix.diagonal_transpose,
    Matrix.mul_assoc]

/-- Positive definiteness of `tiltedEllipseInertiaMatrix D d θ_tilt` for `0 < d` and `0 < D`. -/
theorem posDef_tiltedEllipseInertiaMatrix {D d : ℝ} (hD : 0 < D) (hd : 0 < d) (θ_tilt : ℝ) :
    (tiltedEllipseInertiaMatrix D d θ_tilt).PosDef := by
  let S : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.diagonal ![√(secondMomentEigenvalueMax D d), √(secondMomentEigenvalueMin D d)] *
      (planarRotationMatrix θ_tilt)ᵀ
  have hmax : 0 < secondMomentEigenvalueMax D d := by rw [secondMomentEigenvalueMax_def]; positivity
  have hmin : 0 < secondMomentEigenvalueMin D d := by rw [secondMomentEigenvalueMin_def]; positivity
  have hdiag : (fun i : Fin 2 ↦
      ![√(secondMomentEigenvalueMax D d), √(secondMomentEigenvalueMin D d)] i *
        ![√(secondMomentEigenvalueMax D d), √(secondMomentEigenvalueMin D d)] i) =
      ![secondMomentEigenvalueMax D d, secondMomentEigenvalueMin D d] := by
    ext i; fin_cases i
    · exact Real.mul_self_sqrt hmax.le
    · exact Real.mul_self_sqrt hmin.le
  have hgram : tiltedEllipseInertiaMatrix D d θ_tilt = Matrix.rightCauchyGreen S := by
    rw [Matrix.rightCauchyGreen_def, tiltedEllipseInertiaMatrix_def]
    simp only [S, Matrix.transpose_mul, Matrix.transpose_transpose, Matrix.diagonal_transpose,
      Matrix.mul_assoc]
    congr 1
    rw [← Matrix.mul_assoc, Matrix.diagonal_mul_diagonal, hdiag, ← ellipseInertiaMatrix_def]
  rw [hgram, Matrix.posDef_rightCauchyGreen_iff_det_ne_zero]
  simp only [S, Matrix.det_mul, Matrix.det_diagonal, Fin.prod_univ_two, Matrix.det_transpose,
    Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one]
  have hdetR : (planarRotationMatrix θ_tilt).det = 1 := by
    rw [planarRotationMatrix_def, Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ_tilt
  rw [hdetR]; have hsq1 := Real.sqrt_pos.mpr hmax; have hsq2 := Real.sqrt_pos.mpr hmin; positivity

/-- Eigenvector equation along the major axis `unitDir2D θ_tilt` with eigenvalue `λ_max`. -/
theorem tiltedEllipseInertiaMatrix_mulVec_major (D d θ_tilt : ℝ) :
    tiltedEllipseInertiaMatrix D d θ_tilt *ᵥ (unitDir2D θ_tilt).ofLp =
      secondMomentEigenvalueMax D d • (unitDir2D θ_tilt).ofLp := by
  ext i; fin_cases i <;>
    simp [tiltedEllipseInertiaMatrix_def, ellipseInertiaMatrix_def, secondMomentEigenvalueMax_def,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · linear_combination (Real.pi * D ^ 3 * d / 64 * Real.cos θ_tilt) * Real.cos_sq_add_sin_sq θ_tilt
  · linear_combination (Real.pi * D ^ 3 * d / 64 * Real.sin θ_tilt) * Real.cos_sq_add_sin_sq θ_tilt

/-- Eigenvector equation along the minor axis `unitDir2D (θ_tilt + π / 2)` with `λ_min`. -/
theorem tiltedEllipseInertiaMatrix_mulVec_minor (D d θ_tilt : ℝ) :
    tiltedEllipseInertiaMatrix D d θ_tilt *ᵥ (unitDir2D (θ_tilt + Real.pi / 2)).ofLp =
      secondMomentEigenvalueMin D d • (unitDir2D (θ_tilt + Real.pi / 2)).ofLp := by
  ext i; fin_cases i <;>
    simp [tiltedEllipseInertiaMatrix_def, ellipseInertiaMatrix_def, secondMomentEigenvalueMin_def,
      Matrix.mul_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      Real.cos_add_pi_div_two, Real.sin_add_pi_div_two]
  · linear_combination -(Real.pi * D * d ^ 3 / 64 * Real.sin θ_tilt) * Real.cos_sq_add_sin_sq θ_tilt
  · linear_combination (Real.pi * D * d ^ 3 / 64 * Real.cos θ_tilt) * Real.cos_sq_add_sin_sq θ_tilt

/-- Trace invariance `tr(I) = λ_max + λ_min`. -/
theorem trace_tiltedEllipseInertiaMatrix (D d θ_tilt : ℝ) :
    (tiltedEllipseInertiaMatrix D d θ_tilt).trace =
      secondMomentEigenvalueMax D d + secondMomentEigenvalueMin D d := by
  rw [tiltedEllipseInertiaMatrix_def, Matrix.trace_mul_cycle,
    transpose_mul_planarRotationMatrix, Matrix.one_mul, ellipseInertiaMatrix_def,
    Matrix.trace_fin_two]
  simp

/-- Determinant invariance `det(I) = λ_max * λ_min`. -/
theorem det_tiltedEllipseInertiaMatrix (D d θ_tilt : ℝ) :
    (tiltedEllipseInertiaMatrix D d θ_tilt).det =
      secondMomentEigenvalueMax D d * secondMomentEigenvalueMin D d := by
  have hdetR : (planarRotationMatrix θ_tilt).det = 1 := by
    rw [planarRotationMatrix_def, Matrix.det_fin_two_of]
    linear_combination Real.cos_sq_add_sin_sq θ_tilt
  rw [tiltedEllipseInertiaMatrix_def, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetR,
    ellipseInertiaMatrix_def, Matrix.det_diagonal, Fin.prod_univ_two]
  simp

/-- Recovery of the aspect ratio `D / d = √(λ_max / λ_min)` from `(λ_max, λ_min)`. -/
theorem aspectRatio_eq_sqrt_secondMomentEigenvalues {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    D / d = √(secondMomentEigenvalueMax D d / secondMomentEigenvalueMin D d) := by
  have hratio : secondMomentEigenvalueMax D d / secondMomentEigenvalueMin D d = (D / d) ^ 2 := by
    have hpi := Real.pi_ne_zero; have hD0 := hD.ne'; have hd0 := hd.ne'
    rw [secondMomentEigenvalueMax_def, secondMomentEigenvalueMin_def]; field_simp
  rw [hratio, Real.sqrt_sq (by positivity)]

/-- Recovery of `taylorDeformation D d = (√λ_max - √λ_min) / (√λ_max + √λ_min)` from eigenvalues. -/
theorem taylorDeformation_eq_from_secondMomentEigenvalues {D d : ℝ} (hD : 0 < D) (hd : 0 < d) :
    taylorDeformation D d =
      (√(secondMomentEigenvalueMax D d) - √(secondMomentEigenvalueMin D d)) /
        (√(secondMomentEigenvalueMax D d) + √(secondMomentEigenvalueMin D d)) := by
  have hc : 0 < Real.pi * D * d / 64 := by positivity
  have hmax : secondMomentEigenvalueMax D d = (Real.pi * D * d / 64) * D ^ 2 := by
    rw [secondMomentEigenvalueMax_def]; ring
  have hmin : secondMomentEigenvalueMin D d = (Real.pi * D * d / 64) * d ^ 2 := by
    rw [secondMomentEigenvalueMin_def]; ring
  rw [hmax, hmin, Real.sqrt_mul hc.le, Real.sqrt_mul hc.le, Real.sqrt_sq hD.le, Real.sqrt_sq hd.le,
    ← taylorDeformation_scale_invariant (Real.sqrt_pos.mpr hc)]
  rfl

/-- Double-angle principal-axis characterization of the tilting angle `θ_tilt`:
`(I_xx - I_yy) sin(2 θ_tilt) = 2 I_xy cos(2 θ_tilt)` with positive spectral gap when `d < D`. -/
theorem tiltedEllipseInertiaMatrix_double_angle_tilt {D d : ℝ}
    (hd : 0 < d) (hdD : d < D) (θ_tilt : ℝ) :
    let I := tiltedEllipseInertiaMatrix D d θ_tilt
    0 < secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d ∧
      I 0 0 - I 1 1 =
        (secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d) * Real.cos (2 * θ_tilt) ∧
      2 * I 0 1 =
        (secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d) * Real.sin (2 * θ_tilt) ∧
      (I 0 0 - I 1 1) * Real.sin (2 * θ_tilt) = 2 * I 0 1 * Real.cos (2 * θ_tilt) := by
  dsimp only
  have hD : 0 < D := hd.trans hdD
  have hgap : 0 < secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d := by
    have hsq : d ^ 2 < D ^ 2 := pow_lt_pow_left₀ hdD hd.le two_ne_zero
    have hdiff : secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d =
        (Real.pi * D * d / 64) * (D ^ 2 - d ^ 2) := by
      rw [secondMomentEigenvalueMax_def, secondMomentEigenvalueMin_def]; ring
    rw [hdiff]; exact mul_pos (by positivity) (sub_pos.mpr hsq)
  have hdiag : tiltedEllipseInertiaMatrix D d θ_tilt 0 0 -
      tiltedEllipseInertiaMatrix D d θ_tilt 1 1 =
        (secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d) *
          Real.cos (2 * θ_tilt) := by
    rw [Real.cos_two_mul']
    simp only [tiltedEllipseInertiaMatrix_def, ellipseInertiaMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_two, planarRotationMatrix_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
      one_ne_zero]
    ring
  have hoff : 2 * tiltedEllipseInertiaMatrix D d θ_tilt 0 1 =
      (secondMomentEigenvalueMax D d - secondMomentEigenvalueMin D d) * Real.sin (2 * θ_tilt) := by
    rw [Real.sin_two_mul]
    simp only [tiltedEllipseInertiaMatrix_def, ellipseInertiaMatrix_def, Matrix.mul_apply,
      Fin.sum_univ_two, planarRotationMatrix_apply, Matrix.of_apply, Matrix.transpose_apply,
      Matrix.diagonal_apply_eq, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_fin_one, ne_eq, zero_ne_one, not_false_eq_true, Matrix.diagonal_apply_ne,
      one_ne_zero]
    ring
  refine ⟨hgap, hdiag, hoff, ?_⟩
  rw [hdiag, hoff]; ring

end InertiaEllipseAndTaylorDeformation

end Papers.arxiv_2610_18172
