module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shijun Liao, "Spatial symmetry invariance
   of three-dimensional Navier-Stokes turbulence", arXiv:2610.33115 (v1),
   https://arxiv.org/abs/2610.33115, DOI: https://doi.org/10.1017/jfm.2026.12128. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Data.Fin.VecNotation

/-!
# Core Definitions for Spatial Symmetry Invariance of 3D Navier-Stokes Turbulence

Defines three-dimensional spatial and spatiotemporal velocity and pressure fields, coordinate-wise
spatial differential operators ($\nabla$, $\nabla \cdot$, $\Delta$,
$(\mathbf{u}\cdot\nabla)\mathbf{u}$), normalized temporal Taylor coefficients
$\mathbf{u}^{(m)}, p^{(m)}$, coordinate-axis affine isometries ($x'_i = \alpha_i + x_i$ and
$x'_i = \beta_i - x_i$), spatial periodicity, and smooth solutions of the incompressible 3D
Navier-Stokes equations.

## Main declarations

- `Vec3`, `ScalarField3`, `VectorField3`, `TimeScalarField3`, `TimeVectorField3`: field carriers.
- `partialDeriv`, `partialDeriv2`, `spatialGrad`, `spatialDiv`, `scalarLaplacian`,
  `vectorLaplacian`, `convectiveDeriv`: spatial differential operators.
- `velTaylorCoeff`, `pressTaylorCoeff`: normalized temporal Taylor coefficients.
- `AxisIsometry3`: axis-wise translation and reflection transformations with `transformScalar` and
  `transformVector`.
- `IsScalarInvariant`, `IsVectorInvariant`, `IsPeriodicScalar`, `IsPeriodicVector`: spatial
  symmetry and periodicity predicates.
- `IsIncompressibleNS3D`: smooth periodic solutions of the 3D incompressible Navier-Stokes system.

## Source correspondence

- `3D-SSIT.tex`, Section 2 (`eq:continuation`, `eq:u`,
  `def:u[m]:p[m]`, lines 112–170).
-/

public section

namespace Papers.arxiv_2610_33115

/-- Three-dimensional Cartesian coordinate space $\mathbb{R}^3$. -/
abbrev Vec3 : Type := Fin 3 → ℝ

/-- Time-independent scalar field on $\mathbb{R}^3$. -/
abbrev ScalarField3 : Type := Vec3 → ℝ

/-- Time-independent three-component vector field on $\mathbb{R}^3$. -/
abbrev VectorField3 : Type := Vec3 → Vec3

/-- Time-dependent scalar field on $\mathbb{R}^3 \times \mathbb{R}$. -/
abbrev TimeScalarField3 : Type := Vec3 → ℝ → ℝ

/-- Time-dependent three-component vector field on $\mathbb{R}^3 \times \mathbb{R}$. -/
abbrev TimeVectorField3 : Type := Vec3 → ℝ → Vec3

/-- First partial derivative $\partial_{x_i} \phi(\mathbf{x})$ along coordinate $i$. -/
noncomputable def partialDeriv (i : Fin 3) (φ : ScalarField3) (x : Vec3) : ℝ :=
  deriv (fun s ↦ φ (Function.update x i s)) (x i)

theorem partialDeriv_def (i : Fin 3) (φ : ScalarField3) (x : Vec3) :
    partialDeriv i φ x = deriv (fun s ↦ φ (Function.update x i s)) (x i) := by rfl

/-- Second partial derivative $\partial^2_{x_i} \phi(\mathbf{x})$ along coordinate $i$. -/
noncomputable def partialDeriv2 (i : Fin 3) (φ : ScalarField3) (x : Vec3) : ℝ :=
  partialDeriv i (partialDeriv i φ) x

theorem partialDeriv2_def (i : Fin 3) (φ : ScalarField3) (x : Vec3) :
    partialDeriv2 i φ x = partialDeriv i (partialDeriv i φ) x := by rfl

/-- Spatial gradient $\nabla \phi(\mathbf{x}) = (\partial_{x_0}\phi, \partial_{x_1}\phi,
\partial_{x_2}\phi)$. -/
noncomputable def spatialGrad (φ : ScalarField3) (x : Vec3) : Vec3 :=
  fun i ↦ partialDeriv i φ x

theorem spatialGrad_def (φ : ScalarField3) :
    spatialGrad φ = fun x i ↦ partialDeriv i φ x := by rfl

@[simp]
theorem spatialGrad_apply (φ : ScalarField3) (x : Vec3) (i : Fin 3) :
    spatialGrad φ x i = partialDeriv i φ x := by rfl

/-- Spatial divergence $\nabla \cdot \mathbf{v}(\mathbf{x}) =
\sum_{i=0}^2 \partial_{x_i} v_i$. -/
noncomputable def spatialDiv (v : VectorField3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, partialDeriv i (fun y ↦ v y i) x

theorem spatialDiv_def (v : VectorField3) (x : Vec3) :
    spatialDiv v x = ∑ i : Fin 3, partialDeriv i (fun y ↦ v y i) x := by rfl

/-- Scalar Laplacian $\Delta \phi(\mathbf{x}) = \sum_{i=0}^2 \partial^2_{x_i} \phi(\mathbf{x})$. -/
noncomputable def scalarLaplacian (φ : ScalarField3) (x : Vec3) : ℝ :=
  ∑ i : Fin 3, partialDeriv2 i φ x

theorem scalarLaplacian_def (φ : ScalarField3) (x : Vec3) :
    scalarLaplacian φ x = ∑ i : Fin 3, partialDeriv2 i φ x := by rfl

/-- Componentwise vector Laplacian
$(\Delta \mathbf{v}(\mathbf{x}))_j = \Delta (v_j)(\mathbf{x})$. -/
noncomputable def vectorLaplacian (v : VectorField3) (x : Vec3) : Vec3 :=
  fun j ↦ scalarLaplacian (fun y ↦ v y j) x

theorem vectorLaplacian_def (v : VectorField3) :
    vectorLaplacian v = fun x j ↦ scalarLaplacian (fun y ↦ v y j) x := by rfl

@[simp]
theorem vectorLaplacian_apply (v : VectorField3) (x : Vec3) (j : Fin 3) :
    vectorLaplacian v x j = scalarLaplacian (fun y ↦ v y j) x := by rfl

/-- Nonlinear convective derivative $((\mathbf{v} \cdot \nabla)\mathbf{w})(\mathbf{x})_j =
\sum_{i=0}^2 v_i(\mathbf{x}) \partial_{x_i} w_j(\mathbf{x})$. -/
noncomputable def convectiveDeriv (v w : VectorField3) (x : Vec3) : Vec3 :=
  fun j ↦ ∑ i : Fin 3, v x i * partialDeriv i (fun y ↦ w y j) x

theorem convectiveDeriv_def (v w : VectorField3) :
    convectiveDeriv v w =
      fun x j ↦ ∑ i : Fin 3, v x i * partialDeriv i (fun y ↦ w y j) x := by rfl

@[simp]
theorem convectiveDeriv_apply (v w : VectorField3) (x : Vec3) (j : Fin 3) :
    convectiveDeriv v w x j = ∑ i : Fin 3, v x i * partialDeriv i (fun y ↦ w y j) x := by rfl

/-- Normalized $m$-th temporal Taylor coefficient $\mathbf{u}^{(m)}(\mathbf{x}, t) =
\frac{1}{m!} \frac{\partial^m \mathbf{u}}{\partial t^m}(\mathbf{x}, t)$. -/
noncomputable def velTaylorCoeff (m : ℕ) (u : TimeVectorField3) (x : Vec3) (t : ℝ) : Vec3 :=
  fun j ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ u x s j) t

theorem velTaylorCoeff_def (m : ℕ) (u : TimeVectorField3) :
    velTaylorCoeff m u =
      fun x t j ↦ ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ u x s j) t := by rfl

@[simp]
theorem velTaylorCoeff_apply (m : ℕ) (u : TimeVectorField3) (x : Vec3) (t : ℝ) (j : Fin 3) :
    velTaylorCoeff m u x t j = ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ u x s j) t := by
  rfl

@[simp]
theorem velTaylorCoeff_zero (u : TimeVectorField3) (x : Vec3) (t : ℝ) :
    velTaylorCoeff 0 u x t = u x t := by
  ext j
  simp [velTaylorCoeff]

/-- Normalized $m$-th temporal Taylor coefficient $p^{(m)}(\mathbf{x}, t) =
\frac{1}{m!} \frac{\partial^m p}{\partial t^m}(\mathbf{x}, t)$. -/
noncomputable def pressTaylorCoeff (m : ℕ) (p : TimeScalarField3) (x : Vec3) (t : ℝ) : ℝ :=
  ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ p x s) t

theorem pressTaylorCoeff_def (m : ℕ) (p : TimeScalarField3) (x : Vec3) (t : ℝ) :
    pressTaylorCoeff m p x t =
      ((m.factorial : ℝ)⁻¹) * iteratedDeriv m (fun s ↦ p x s) t := by rfl

@[simp]
theorem pressTaylorCoeff_zero (p : TimeScalarField3) (x : Vec3) (t : ℝ) :
    pressTaylorCoeff 0 p x t = p x t := by
  simp [pressTaylorCoeff]

/-- Coordinate-axis affine isometry $x'_i = \sigma_i x_i + c_i$ with $\sigma_i \in \{+1, -1\}$,
unifying translations $x'_i = x_i + \alpha_i$ ($\sigma_i = 1$) and axis reflections/rotations
$x'_i = \beta_i - x_i$ ($\sigma_i = -1$). -/
@[ext]
structure AxisIsometry3 where
  /-- Axis orientation signs $\sigma_i \in \{+1, -1\}$. -/
  sign : Fin 3 → ℤ
  /-- Each axis orientation sign satisfies $\sigma_i^2 = 1$. -/
  sign_sq : ∀ i : Fin 3, (sign i : ℝ) ^ 2 = 1
  /-- Axis offsets $\alpha_i$ or $\beta_i$. -/
  shift : Fin 3 → ℝ

namespace AxisIsometry3

/-- Forward coordinate map $\mathbf{x}' = \tau(\mathbf{x})$ with $x'_i = \sigma_i x_i + c_i$. -/
def apply (τ : AxisIsometry3) (x : Vec3) : Vec3 :=
  fun i ↦ (τ.sign i : ℝ) * x i + τ.shift i

theorem apply_def (τ : AxisIsometry3) :
    τ.apply = fun x i ↦ (τ.sign i : ℝ) * x i + τ.shift i := by rfl

@[simp]
theorem apply_coord (τ : AxisIsometry3) (x : Vec3) (i : Fin 3) :
    τ.apply x i = (τ.sign i : ℝ) * x i + τ.shift i := by rfl

/-- Inverse coordinate map $\mathbf{x} = \tau^{-1}(\mathbf{y})$ with
$x_i = \sigma_i (y_i - c_i)$. -/
def invApply (τ : AxisIsometry3) (y : Vec3) : Vec3 :=
  fun i ↦ (τ.sign i : ℝ) * (y i - τ.shift i)

theorem invApply_def (τ : AxisIsometry3) :
    τ.invApply = fun y i ↦ (τ.sign i : ℝ) * (y i - τ.shift i) := by rfl

@[simp]
theorem invApply_coord (τ : AxisIsometry3) (y : Vec3) (i : Fin 3) :
    τ.invApply y i = (τ.sign i : ℝ) * (y i - τ.shift i) := by rfl

@[simp]
theorem invApply_apply (τ : AxisIsometry3) (x : Vec3) :
    τ.invApply (τ.apply x) = x := by
  ext i
  simp only [invApply_coord, apply_coord, add_sub_cancel_right]
  calc
    (τ.sign i : ℝ) * ((τ.sign i : ℝ) * x i) = ((τ.sign i : ℝ) ^ 2) * x i := by ring
    _ = 1 * x i := by rw [τ.sign_sq i]
    _ = x i := one_mul _

@[simp]
theorem apply_invApply (τ : AxisIsometry3) (y : Vec3) :
    τ.apply (τ.invApply y) = y := by
  ext i
  simp only [apply_coord, invApply_coord]
  calc
    (τ.sign i : ℝ) * ((τ.sign i : ℝ) * (y i - τ.shift i)) + τ.shift i
      = ((τ.sign i : ℝ) ^ 2) * (y i - τ.shift i) + τ.shift i := by ring
    _ = 1 * (y i - τ.shift i) + τ.shift i := by rw [τ.sign_sq i]
    _ = y i := by ring

/-- Transformed scalar field $\phi'(\mathbf{x}') = \phi(\tau^{-1}(\mathbf{x}'))$. -/
def transformScalar (τ : AxisIsometry3) (φ : ScalarField3) (y : Vec3) : ℝ :=
  φ (τ.invApply y)

theorem transformScalar_def (τ : AxisIsometry3) (φ : ScalarField3) :
    τ.transformScalar φ = fun y ↦ φ (τ.invApply y) := by rfl

@[simp]
theorem transformScalar_apply (τ : AxisIsometry3) (φ : ScalarField3) (y : Vec3) :
    τ.transformScalar φ y = φ (τ.invApply y) := by rfl

theorem transformScalar_apply_forward (τ : AxisIsometry3) (φ : ScalarField3) (x : Vec3) :
    τ.transformScalar φ (τ.apply x) = φ x := by
  simp [transformScalar]

/-- Transformed vector field $\mathbf{v}'(\mathbf{x}')$ expressed in the $O'$ basis
$\mathbf{e}'_j = \sigma_j \mathbf{e}_j$, so
$v'_j(\mathbf{x}') = \sigma_j v_j(\tau^{-1}(\mathbf{x}'))$. -/
def transformVector (τ : AxisIsometry3) (v : VectorField3) (y : Vec3) : Vec3 :=
  fun j ↦ (τ.sign j : ℝ) * v (τ.invApply y) j

theorem transformVector_def (τ : AxisIsometry3) (v : VectorField3) :
    τ.transformVector v = fun y j ↦ (τ.sign j : ℝ) * v (τ.invApply y) j := by rfl

@[simp]
theorem transformVector_apply (τ : AxisIsometry3) (v : VectorField3) (y : Vec3) (j : Fin 3) :
    τ.transformVector v y j = (τ.sign j : ℝ) * v (τ.invApply y) j := by rfl

theorem transformVector_apply_forward (τ : AxisIsometry3) (v : VectorField3) (x : Vec3)
    (j : Fin 3) :
    τ.transformVector v (τ.apply x) j = (τ.sign j : ℝ) * v x j := by
  simp [transformVector]

/-- Pure spatial translation $x'_i = x_i + \alpha_i$. -/
def translation (α : Fin 3 → ℝ) : AxisIsometry3 where
  sign := fun _ ↦ 1
  sign_sq := fun _ ↦ by norm_num
  shift := α

theorem translation_apply (α : Fin 3 → ℝ) (x : Vec3) (i : Fin 3) :
    (translation α).apply x i = x i + α i := by
  simp [translation]

/-- Pure spatial reflection / $\pi$-rotation $x'_i = \beta_i - x_i$. -/
def reflection (β : Fin 3 → ℝ) : AxisIsometry3 where
  sign := fun _ ↦ -1
  sign_sq := fun _ ↦ by norm_num
  shift := β

theorem reflection_apply (β : Fin 3 → ℝ) (x : Vec3) (i : Fin 3) :
    (reflection β).apply x i = β i - x i := by
  simp [reflection, sub_eq_add_neg, add_comm]

end AxisIsometry3

/-- Spatial symmetry $\phi'(\mathbf{x}') = \phi(\mathbf{x})$ for a scalar field under $\tau$. -/
def IsScalarInvariant (τ : AxisIsometry3) (φ : ScalarField3) : Prop :=
  ∀ x : Vec3, τ.transformScalar φ x = φ x

theorem isScalarInvariant_def (τ : AxisIsometry3) (φ : ScalarField3) :
    IsScalarInvariant τ φ = ∀ x : Vec3, τ.transformScalar φ x = φ x := by rfl

theorem isScalarInvariant_iff_forward (τ : AxisIsometry3) (φ : ScalarField3) :
    IsScalarInvariant τ φ ↔ ∀ x : Vec3, φ (τ.apply x) = φ x := by
  constructor
  · intro h x
    have h1 : τ.transformScalar φ (τ.apply x) = φ (τ.apply x) := h (τ.apply x)
    rw [AxisIsometry3.transformScalar_apply_forward] at h1
    exact h1.symm
  · intro h y
    rw [AxisIsometry3.transformScalar_apply]
    have h1 := h (τ.invApply y)
    rw [AxisIsometry3.apply_invApply] at h1
    exact h1.symm

/-- Spatial symmetry $\mathbf{v}'(\mathbf{x}') = \mathbf{v}(\mathbf{x})$ (componentwise
$v'_j(\mathbf{y}) = v_j(\mathbf{y})$) for a vector field under $\tau$. -/
def IsVectorInvariant (τ : AxisIsometry3) (v : VectorField3) : Prop :=
  ∀ x : Vec3, τ.transformVector v x = v x

theorem isVectorInvariant_def (τ : AxisIsometry3) (v : VectorField3) :
    IsVectorInvariant τ v = ∀ x : Vec3, τ.transformVector v x = v x := by rfl

theorem isVectorInvariant_iff_forward (τ : AxisIsometry3) (v : VectorField3) :
    IsVectorInvariant τ v ↔
      ∀ (x : Vec3) (j : Fin 3), v (τ.apply x) j = (τ.sign j : ℝ) * v x j := by
  constructor
  · intro h x j
    have h1 : τ.transformVector v (τ.apply x) j = v (τ.apply x) j :=
      congr_fun (h (τ.apply x)) j
    rw [AxisIsometry3.transformVector_apply_forward] at h1
    exact h1.symm
  · intro h y
    ext j
    have h1 := h (τ.invApply y) j
    rw [AxisIsometry3.apply_invApply] at h1
    rw [AxisIsometry3.transformVector_apply, h1]

/-- Spatial $L$-periodicity of a scalar field along each Cartesian axis. -/
def IsPeriodicScalar (L : ℝ) (φ : ScalarField3) : Prop :=
  ∀ (x : Vec3) (i : Fin 3), φ (Function.update x i (x i + L)) = φ x

theorem isPeriodicScalar_def (L : ℝ) (φ : ScalarField3) :
    IsPeriodicScalar L φ =
      ∀ (x : Vec3) (i : Fin 3), φ (Function.update x i (x i + L)) = φ x := by rfl

/-- Spatial $L$-periodicity of a vector field along each Cartesian axis. -/
def IsPeriodicVector (L : ℝ) (v : VectorField3) : Prop :=
  ∀ (x : Vec3) (i : Fin 3), v (Function.update x i (x i + L)) = v x

theorem isPeriodicVector_def (L : ℝ) (v : VectorField3) :
    IsPeriodicVector L v =
      ∀ (x : Vec3) (i : Fin 3), v (Function.update x i (x i + L)) = v x := by rfl

/-- Smooth $L$-periodic solution $(\mathbf{u}, p)$ of the 3D incompressible Navier-Stokes
equations with Reynolds number $Re$ and steady external force $\mathbf{f}$ on $t \ge 0$. -/
structure IsIncompressibleNS3D (L Re : ℝ) (f : VectorField3)
    (u : TimeVectorField3) (p : TimeScalarField3) : Prop where
  /-- Positive spatial period $L > 0$ (e.g., $L = 2\pi$ or $L = 1$). -/
  period_pos : 0 < L
  /-- Non-zero Reynolds number $Re \ne 0$. -/
  re_ne_zero : Re ≠ 0
  /-- Joint smoothness of velocity $\mathbf{u}(\mathbf{x}, t)$. -/
  u_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry u)
  /-- Joint smoothness of pressure $p(\mathbf{x}, t)$. -/
  p_smooth : ContDiff ℝ (⊤ : ℕ∞) (Function.uncurry p)
  /-- Smoothness of steady external force $\mathbf{f}(\mathbf{x})$. -/
  f_smooth : ContDiff ℝ (⊤ : ℕ∞) f
  /-- Spatial $L$-periodicity of velocity at all $t \ge 0$. -/
  u_periodic : ∀ t : ℝ, 0 ≤ t → IsPeriodicVector L (fun x ↦ u x t)
  /-- Spatial $L$-periodicity of pressure at all $t \ge 0$. -/
  p_periodic : ∀ t : ℝ, 0 ≤ t → IsPeriodicScalar L (fun x ↦ p x t)
  /-- Spatial $L$-periodicity of steady external force. -/
  f_periodic : IsPeriodicVector L f
  /-- Continuity equation $\nabla \cdot \mathbf{u}(\mathbf{x}, t) = 0$ for all $t \ge 0$. -/
  incompressible : ∀ (x : Vec3) (t : ℝ), 0 ≤ t → spatialDiv (fun y ↦ u y t) x = 0
  /-- Momentum equation $\partial_t \mathbf{u} + (\mathbf{u}\cdot\nabla)\mathbf{u} =
  -\nabla p + \frac{1}{Re}\Delta\mathbf{u} + \mathbf{f}$ for all $t \ge 0$. -/
  momentum : ∀ (x : Vec3) (t : ℝ) (j : Fin 3), 0 ≤ t →
    deriv (fun s ↦ u x s j) t +
        convectiveDeriv (fun y ↦ u y t) (fun y ↦ u y t) x j =
      -partialDeriv j (fun y ↦ p y t) x +
        Re⁻¹ * vectorLaplacian (fun y ↦ u y t) x j + f x j

end Papers.arxiv_2610_33115
