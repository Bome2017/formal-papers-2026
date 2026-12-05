module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kwang Hak Kim, Mamadou Diagne, Miroslav
   Krstic, "Inverse Optimal Feedback Stabilization of 3D Nonholonomic Vehicles in Spherical
   Coordinates", arXiv:2609.36212, https://arxiv.org/abs/2609.36212. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.Analysis.SpecialFunctions.Complex.Arg
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv

import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# 3D Nonholonomic Vehicle Model in Spherical Coordinates and Strict CLF

Formalization of the 3D North-East-Down (NED) Cartesian/Euler vehicle kinematics, the spherical
coordinate transformation, the natural domain $\mathcal{D}$ and singularity gauge
$|\Theta|_{\mathcal{D}}$, definitions of global asymptotic stability on $\mathcal{D}$ and strict
control Lyapunov functions (CLFs) on $\Sigma$, and the explicit strict CLF construction for the
3D nonholonomic vehicle.

## Main declarations

- `sphState` and coordinate/zero projection API on `EuclideanSpace ℝ (Fin 5)`.
- `cartKinematics`, `regularizedYawRate`, `cartKinematicsReg`, and vertical-pitch equivalence.
- `atan2` (via `Complex.arg`), trigonometric identities, and slit-plane curve differentiation.
- `toSpherical`, `toSphericalTarget`, `gBar1`, `g2Vec`, `gBar3`, `sphericalDriftlessField`,
  `sphericalKinematics`, and the chain-rule kinematic equivalence theorem.
- `domainD`, `domainSigma`, `openCylinderOmega`, `metricGaugeD`, `metricDistD`, and topological
  equivalence with the Euclidean subspace topology.
- `IsClosedLoopTrajectoryFrom`, `IsGASOnD`, `lieDerivV`, `IsStrictCLF`, and Artstein driftless
  characterization.
- `IsClosedLoopTrajectoryFrom`, `IsGASOnD`, `lieDerivV`, `IsStrictCLF`, and
  `exists_ctrlVec_fderiv_lt_zero_iff`.

## Source correspondence

- `3D_IOC_ACC_V2.tex`, Section II:
  - `\label{eq:cart_3d_sys}`, `\label{eq:yawrate_actual}`: `cartKinematics`,
    `regularizedYawRate`, `cartKinematicsReg`.
  - `\label{tab:spherical_coords}`, `\label{eq:ioc_sys_3d}`:
    `toSpherical`, `toSphericalTarget`, `sphericalKinematics`, `sphericalDriftlessField`.
  - `\label{eq:domainD}`, `\label{eq:metricD}`: `domainD`, `domainSigma`, `metricGaugeD`,
    `metricDistD`.
  - `\label{def-our-GAS}`, `\label{def-CLF}`: `IsGASOnD`, `IsStrictCLF`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Metric Set Topology Real

namespace Papers.arxiv_2609_36212

/-! ## 1. State-Space Constructors and Coordinate API -/

section StateAPI

/-- Construct a 5D spherical state `Θ = (ρ, δ, γ, ζ, θ)ᵀ` in `EuclideanSpace ℝ (Fin 5)`. -/
def sphState (ρ δ γ ζ θ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![ρ, δ, γ, ζ, θ]

/-- Construct a 5D Cartesian/Euler state `X = (x, y, z, θ, ψ)ᵀ` in `EuclideanSpace ℝ (Fin 5)`. -/
def cartState (x y z θ ψ : ℝ) : EuclideanSpace ℝ (Fin 5) :=
  WithLp.toLp 2 ![x, y, z, θ, ψ]

/-- Construct a 3D control vector `(u₁, u₂, u₃)` in `EuclideanSpace ℝ (Fin 3)`. -/
def ctrlVec (u₁ u₂ u₃ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![u₁, u₂, u₃]

theorem sphState_def (ρ δ γ ζ θ : ℝ) :
    sphState ρ δ γ ζ θ = WithLp.toLp 2 ![ρ, δ, γ, ζ, θ] := rfl

@[simp, grind =] theorem sphState_apply_0 (ρ δ γ ζ θ : ℝ) : sphState ρ δ γ ζ θ 0 = ρ := rfl
@[simp, grind =] theorem sphState_apply_1 (ρ δ γ ζ θ : ℝ) : sphState ρ δ γ ζ θ 1 = δ := rfl
@[simp, grind =] theorem sphState_apply_2 (ρ δ γ ζ θ : ℝ) : sphState ρ δ γ ζ θ 2 = γ := rfl
@[simp, grind =] theorem sphState_apply_3 (ρ δ γ ζ θ : ℝ) : sphState ρ δ γ ζ θ 3 = ζ := rfl
@[simp, grind =] theorem sphState_apply_4 (ρ δ γ ζ θ : ℝ) : sphState ρ δ γ ζ θ 4 = θ := rfl

@[simp] theorem sphState_zero : sphState 0 0 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

theorem sphState_eta (Θ : EuclideanSpace ℝ (Fin 5)) :
    sphState (Θ 0) (Θ 1) (Θ 2) (Θ 3) (Θ 4) = Θ := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem cartState_apply_0 (x y z θ ψ : ℝ) : cartState x y z θ ψ 0 = x := rfl
@[simp, grind =] theorem cartState_apply_1 (x y z θ ψ : ℝ) : cartState x y z θ ψ 1 = y := rfl
@[simp, grind =] theorem cartState_apply_2 (x y z θ ψ : ℝ) : cartState x y z θ ψ 2 = z := rfl
@[simp, grind =] theorem cartState_apply_3 (x y z θ ψ : ℝ) : cartState x y z θ ψ 3 = θ := rfl
@[simp, grind =] theorem cartState_apply_4 (x y z θ ψ : ℝ) : cartState x y z θ ψ 4 = ψ := rfl

@[simp] theorem cartState_zero : cartState 0 0 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem ctrlVec_apply_0 (u₁ u₂ u₃ : ℝ) : ctrlVec u₁ u₂ u₃ 0 = u₁ := rfl
@[simp, grind =] theorem ctrlVec_apply_1 (u₁ u₂ u₃ : ℝ) : ctrlVec u₁ u₂ u₃ 1 = u₂ := rfl
@[simp, grind =] theorem ctrlVec_apply_2 (u₁ u₂ u₃ : ℝ) : ctrlVec u₁ u₂ u₃ 2 = u₃ := rfl

@[simp] theorem ctrlVec_zero : ctrlVec 0 0 0 = 0 := by
  ext i; fin_cases i <;> rfl

end StateAPI

/-! ## 2. NED 3D Cartesian/Euler Kinematic Model and Regularized Yaw Rate -/

section CartesianKinematics

/-- NED 3D nonholonomic vehicle kinematics `Ẋ` for `X = (x, y, z, θ, ψ)ᵀ` with surge `v`,
pitch rate `q`, and yaw rate `r`. -/
noncomputable def cartKinematics (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  cartState
    (v * Real.cos (X 4) * Real.cos (X 3))
    (v * Real.sin (X 4) * Real.cos (X 3))
    (-v * Real.sin (X 3))
    q
    (r / Real.cos (X 3))

/-- Regularized yaw rate input `r = r̃ cos θ`. -/
noncomputable def regularizedYawRate (rTilde θ : ℝ) : ℝ := rTilde * Real.cos θ

/-- Regularized NED 3D kinematics parameterized directly by `(v, q, r̃)`. -/
noncomputable def cartKinematicsReg (X : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  cartState
    (v * Real.cos (X 4) * Real.cos (X 3))
    (v * Real.sin (X 4) * Real.cos (X 3))
    (-v * Real.sin (X 3))
    q
    rTilde

theorem cartKinematics_def (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r = cartState
      (v * Real.cos (X 4) * Real.cos (X 3))
      (v * Real.sin (X 4) * Real.cos (X 3))
      (-v * Real.sin (X 3))
      q
      (r / Real.cos (X 3)) := rfl

theorem regularizedYawRate_def (rTilde θ : ℝ) :
    regularizedYawRate rTilde θ = rTilde * Real.cos θ := rfl

theorem cartKinematicsReg_def (X : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde = cartState
      (v * Real.cos (X 4) * Real.cos (X 3))
      (v * Real.sin (X 4) * Real.cos (X 3))
      (-v * Real.sin (X 3))
      q
      rTilde := rfl

@[simp, grind =] theorem cartKinematics_apply_0 (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r 0 = v * Real.cos (X 4) * Real.cos (X 3) := rfl
@[simp, grind =] theorem cartKinematics_apply_1 (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r 1 = v * Real.sin (X 4) * Real.cos (X 3) := rfl
@[simp, grind =] theorem cartKinematics_apply_2 (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r 2 = -v * Real.sin (X 3) := rfl
@[simp, grind =] theorem cartKinematics_apply_3 (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r 3 = q := rfl
@[simp, grind =] theorem cartKinematics_apply_4 (X : EuclideanSpace ℝ (Fin 5)) (v q r : ℝ) :
    cartKinematics X v q r 4 = r / Real.cos (X 3) := rfl

@[simp, grind =] theorem cartKinematicsReg_apply_0 (X : EuclideanSpace ℝ (Fin 5))
    (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 0 = v * Real.cos (X 4) * Real.cos (X 3) := rfl
@[simp, grind =] theorem cartKinematicsReg_apply_1 (X : EuclideanSpace ℝ (Fin 5))
    (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 1 = v * Real.sin (X 4) * Real.cos (X 3) := rfl
@[simp, grind =] theorem cartKinematicsReg_apply_2 (X : EuclideanSpace ℝ (Fin 5))
    (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 2 = -v * Real.sin (X 3) := rfl
@[simp, grind =] theorem cartKinematicsReg_apply_3 (X : EuclideanSpace ℝ (Fin 5))
    (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 3 = q := rfl
@[simp, grind =] theorem cartKinematicsReg_apply_4 (X : EuclideanSpace ℝ (Fin 5))
    (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 4 = rTilde := rfl

/-- Wherever `cos θ ≠ 0`, the original kinematics with `r = regularizedYawRate r̃ θ` equals the
regularized kinematics `cartKinematicsReg`. -/
theorem cartKinematics_regularizedYawRate_eq {X : EuclideanSpace ℝ (Fin 5)}
    (hcos : Real.cos (X 3) ≠ 0) (v q rTilde : ℝ) :
    cartKinematics X v q (regularizedYawRate rTilde (X 3)) =
      cartKinematicsReg X v q rTilde := by
  ext i
  fin_cases i <;> simp [regularizedYawRate, mul_div_cancel_right₀ _ hcos]

/-- Physical justification of yaw-rate regularization: at vertical pitch (`cos θ = 0`), both
horizontal velocity components `ẋ` and `ẏ` vanish regardless of the yaw angle `ψ`. -/
theorem cartKinematics_horizontal_eq_zero_of_cos_eq_zero {X : EuclideanSpace ℝ (Fin 5)}
    (hcos : Real.cos (X 3) = 0) (v q r : ℝ) :
    cartKinematics X v q r 0 = 0 ∧ cartKinematics X v q r 1 = 0 := by
  simp [hcos]

theorem cartKinematicsReg_horizontal_eq_zero_of_cos_eq_zero {X : EuclideanSpace ℝ (Fin 5)}
    (hcos : Real.cos (X 3) = 0) (v q rTilde : ℝ) :
    cartKinematicsReg X v q rTilde 0 = 0 ∧ cartKinematicsReg X v q rTilde 1 = 0 := by
  simp [hcos]

end CartesianKinematics

/-! ## 3. Two-Argument Arctangent and Spherical Coordinate Transformation -/

section Atan2AndSphericalCoords

/-- Two-argument arctangent `atan2 y x` defined via `Complex.arg ⟨x, y⟩ ∈ (-π, π]`. -/
noncomputable def atan2 (y x : ℝ) : ℝ := Complex.arg (⟨x, y⟩ : ℂ)

theorem atan2_def (y x : ℝ) : atan2 y x = Complex.arg (⟨x, y⟩ : ℂ) := rfl

private lemma complex_norm_mk (x y : ℝ) : ‖(⟨x, y⟩ : ℂ)‖ = √(x ^ 2 + y ^ 2) := by
  rw [Complex.norm_def, Complex.normSq_mk, ← sq, ← sq]

/-- Polar-to-Cartesian cosine identity for `atan2`. -/
theorem sqrt_mul_cos_atan2 (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    √(x ^ 2 + y ^ 2) * Real.cos (atan2 y x) = x := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h
    rcases hxy with hx | hy
    · exact hx (congrArg Complex.re h)
    · exact hy (congrArg Complex.im h)
  calc
    √(x ^ 2 + y ^ 2) * Real.cos (atan2 y x)
        = ‖(⟨x, y⟩ : ℂ)‖ * Real.cos (Complex.arg (⟨x, y⟩ : ℂ)) := by
          rw [complex_norm_mk, atan2]
    _ = (⟨x, y⟩ : ℂ).re := Complex.norm_mul_cos_arg _
    _ = x := rfl

/-- Polar-to-Cartesian sine identity for `atan2`. -/
theorem sqrt_mul_sin_atan2 (x y : ℝ) :
    √(x ^ 2 + y ^ 2) * Real.sin (atan2 y x) = y := by
  calc
    √(x ^ 2 + y ^ 2) * Real.sin (atan2 y x)
        = ‖(⟨x, y⟩ : ℂ)‖ * Real.sin (Complex.arg (⟨x, y⟩ : ℂ)) := by
          rw [complex_norm_mk, atan2]
    _ = (⟨x, y⟩ : ℂ).im := Complex.norm_mul_sin_arg _
    _ = y := rfl

/-- Cosine of `atan2 y x` when `(x, y) ≠ (0, 0)`. -/
theorem cos_atan2 (x y : ℝ) (hxy : x ≠ 0 ∨ y ≠ 0) :
    Real.cos (atan2 y x) = x / √(x ^ 2 + y ^ 2) := by
  have hz : (⟨x, y⟩ : ℂ) ≠ 0 := by
    intro h
    rcases hxy with hx | hy
    · exact hx (congrArg Complex.re h)
    · exact hy (congrArg Complex.im h)
  rw [atan2, Complex.cos_arg hz, complex_norm_mk]

/-- Sine of `atan2 y x`. -/
theorem sin_atan2 (x y : ℝ) :
    Real.sin (atan2 y x) = y / √(x ^ 2 + y ^ 2) := by
  rw [atan2, Complex.sin_arg, complex_norm_mk]

/-- Curve derivative of `atan2 (y t) (x t)` whenever `⟨x t, y t⟩` lies in `Complex.slitPlane`,
i.e., `0 < x t ∨ y t ≠ 0`. -/
theorem hasDerivAt_atan2 {x y : ℝ → ℝ} {x' y' t : ℝ}
    (hx : HasDerivAt x x' t) (hy : HasDerivAt y y' t)
    (hslit : (⟨x t, y t⟩ : ℂ) ∈ Complex.slitPlane) :
    HasDerivAt (fun s ↦ atan2 (y s) (x s)) ((x t * y' - y t * x') / (x t ^ 2 + y t ^ 2)) t := by
  let z : ℝ → ℂ := fun s ↦ Complex.ofRealCLM (x s) + Complex.I * Complex.ofRealCLM (y s)
  have hz_eq : ∀ s, z s = (⟨x s, y s⟩ : ℂ) := fun s ↦ by
    apply Complex.ext <;> simp [z]
  have hz' : HasDerivAt z (↑x' + ↑y' * Complex.I) t := by
    have h1 : HasDerivAt (fun s ↦ Complex.ofRealCLM (x s)) (Complex.ofRealCLM x') t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hx
    have h2 : HasDerivAt (fun s ↦ Complex.ofRealCLM (y s)) (Complex.ofRealCLM y') t :=
      Complex.ofRealCLM.hasFDerivAt.comp_hasDerivAt t hy
    convert h1.add (h2.const_mul Complex.I) using 1
    simp [Complex.ofRealCLM_apply, mul_comm]
  have hlog : HasDerivAt (fun s ↦ Complex.log (z s)) ((↑x' + ↑y' * Complex.I) / z t) t :=
    hz'.clog_real (by rwa [hz_eq t])
  have him : HasDerivAt (fun s ↦ Complex.imCLM (Complex.log (z s)))
      (Complex.imCLM (((↑x' + ↑y' * Complex.I) / z t))) t :=
    Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hlog
  have hfn : (fun s ↦ Complex.imCLM (Complex.log (z s))) = fun s ↦ atan2 (y s) (x s) := by
    funext s; rw [Complex.imCLM_apply, Complex.log_im, hz_eq s, atan2]
  have hval : Complex.imCLM ((↑x' + ↑y' * Complex.I) / z t) =
      (x t * y' - y t * x') / (x t ^ 2 + y t ^ 2) := by
    rw [Complex.imCLM_apply, hz_eq t, Complex.div_im, Complex.normSq_mk]
    simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, mul_zero, mul_one,
      sub_zero, zero_add, add_zero]
    rw [← sq, ← sq]
    ring
  rw [hfn, hval] at him
  exact him

/-- Origin-target spherical coordinate map `Θ = Φ(X)` from NED Cartesian/Euler state
`X = (x, y, z, θ, ψ)ᵀ`. -/
noncomputable def toSpherical (X : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let ρ := √(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)
  let δ := atan2 (-X 1) (-X 0)
  sphState ρ δ (δ - X 4) (Real.arcsin (-X 2 / ρ)) (X 3)

/-- General target-pose spherical coordinate transformation for target `(x*, y*, z*, ψ*)`. -/
noncomputable def toSphericalTarget (xStar yStar zStar ψStar : ℝ)
    (X : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  let dx := X 0 - xStar
  let dy := X 1 - yStar
  let dz := X 2 - zStar
  let ρ := √(dx ^ 2 + dy ^ 2 + dz ^ 2)
  let δ := atan2 (-dy) (-dx) - ψStar
  sphState ρ δ (δ - X 4 + ψStar) (Real.arcsin (-dz / ρ)) (X 3)

theorem toSpherical_def (X : EuclideanSpace ℝ (Fin 5)) :
    toSpherical X = sphState
      (√(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2))
      (atan2 (-X 1) (-X 0))
      (atan2 (-X 1) (-X 0) - X 4)
      (Real.arcsin (-X 2 / √(X 0 ^ 2 + X 1 ^ 2 + X 2 ^ 2)))
      (X 3) := rfl

theorem toSphericalTarget_def (xStar yStar zStar ψStar : ℝ) (X : EuclideanSpace ℝ (Fin 5)) :
    toSphericalTarget xStar yStar zStar ψStar X = sphState
      (√((X 0 - xStar) ^ 2 + (X 1 - yStar) ^ 2 + (X 2 - zStar) ^ 2))
      (atan2 (-(X 1 - yStar)) (-(X 0 - xStar)) - ψStar)
      (atan2 (-(X 1 - yStar)) (-(X 0 - xStar)) - ψStar - X 4 + ψStar)
      (Real.arcsin (-(X 2 - zStar) /
        √((X 0 - xStar) ^ 2 + (X 1 - yStar) ^ 2 + (X 2 - zStar) ^ 2)))
      (X 3) := rfl

@[simp] theorem toSphericalTarget_zero :
    toSphericalTarget 0 0 0 0 = toSpherical := by
  funext X
  simp [toSphericalTarget_def, toSpherical_def]

/-- First normalized control vector field `ḡ₁(Θ)` of the driftless spherical model. -/
noncomputable def gBar1 (Θ : EuclideanSpace ℝ (Fin 5)) : EuclideanSpace ℝ (Fin 5) :=
  sphState
    (Θ 0 * (Real.sin (Θ 4) * Real.sin (Θ 3) -
      Real.cos (Θ 4) * Real.cos (Θ 3) * Real.cos (Θ 2)))
    ((Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2))
    ((Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2))
    (Real.cos (Θ 4) * Real.sin (Θ 3) * Real.cos (Θ 2) + Real.sin (Θ 4) * Real.cos (Θ 3))
    0

/-- Second control vector field `g₂ = [0, 0, 0, 0, 1]ᵀ`. -/
noncomputable def g2Vec : EuclideanSpace ℝ (Fin 5) := sphState 0 0 0 0 1

/-- Third normalized control vector field `ḡ₃ = [0, 0, -1, 0, 0]ᵀ`. -/
noncomputable def gBar3 : EuclideanSpace ℝ (Fin 5) := sphState 0 0 (-1) 0 0

/-- Driftless control-affine vector field `ḡ₁(Θ) u₁ + g₂ u₂ + ḡ₃ u₃`. -/
noncomputable def sphericalDriftlessField (Θ : EuclideanSpace ℝ (Fin 5)) (u₁ u₂ u₃ : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  u₁ • gBar1 Θ + u₂ • g2Vec + u₃ • gBar3

/-- Raw-input spherical kinematics `Θ̇` driven by `(v, q, r̃)`. -/
noncomputable def sphericalKinematics (Θ : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) :
    EuclideanSpace ℝ (Fin 5) :=
  sphState
    (v * (Real.sin (Θ 4) * Real.sin (Θ 3) -
      Real.cos (Θ 4) * Real.cos (Θ 3) * Real.cos (Θ 2)))
    ((v * Real.cos (Θ 4) / (Θ 0 * Real.cos (Θ 3))) * Real.sin (Θ 2))
    ((v * Real.cos (Θ 4) / (Θ 0 * Real.cos (Θ 3))) * Real.sin (Θ 2) - rTilde)
    ((v / Θ 0) *
      (Real.cos (Θ 4) * Real.sin (Θ 3) * Real.cos (Θ 2) + Real.sin (Θ 4) * Real.cos (Θ 3)))
    q

theorem gBar1_def (Θ : EuclideanSpace ℝ (Fin 5)) :
    gBar1 Θ = sphState
      (Θ 0 * (Real.sin (Θ 4) * Real.sin (Θ 3) -
        Real.cos (Θ 4) * Real.cos (Θ 3) * Real.cos (Θ 2)))
      ((Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2))
      ((Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2))
      (Real.cos (Θ 4) * Real.sin (Θ 3) * Real.cos (Θ 2) + Real.sin (Θ 4) * Real.cos (Θ 3))
      0 := rfl

theorem g2Vec_def : g2Vec = sphState 0 0 0 0 1 := rfl
theorem gBar3_def : gBar3 = sphState 0 0 (-1) 0 0 := rfl

theorem sphericalDriftlessField_def (Θ : EuclideanSpace ℝ (Fin 5)) (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ = u₁ • gBar1 Θ + u₂ • g2Vec + u₃ • gBar3 := rfl

theorem sphericalKinematics_def (Θ : EuclideanSpace ℝ (Fin 5)) (v q rTilde : ℝ) :
    sphericalKinematics Θ v q rTilde = sphState
      (v * (Real.sin (Θ 4) * Real.sin (Θ 3) -
        Real.cos (Θ 4) * Real.cos (Θ 3) * Real.cos (Θ 2)))
      ((v * Real.cos (Θ 4) / (Θ 0 * Real.cos (Θ 3))) * Real.sin (Θ 2))
      ((v * Real.cos (Θ 4) / (Θ 0 * Real.cos (Θ 3))) * Real.sin (Θ 2) - rTilde)
      ((v / Θ 0) *
        (Real.cos (Θ 4) * Real.sin (Θ 3) * Real.cos (Θ 2) + Real.sin (Θ 4) * Real.cos (Θ 3)))
      q := rfl

@[simp, grind =] theorem gBar1_apply_0 (Θ : EuclideanSpace ℝ (Fin 5)) :
    gBar1 Θ 0 = Θ 0 * (Real.sin (Θ 4) * Real.sin (Θ 3) -
      Real.cos (Θ 4) * Real.cos (Θ 3) * Real.cos (Θ 2)) := rfl
@[simp, grind =] theorem gBar1_apply_1 (Θ : EuclideanSpace ℝ (Fin 5)) :
    gBar1 Θ 1 = (Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2) := rfl
@[simp, grind =] theorem gBar1_apply_2 (Θ : EuclideanSpace ℝ (Fin 5)) :
    gBar1 Θ 2 = (Real.cos (Θ 4) / Real.cos (Θ 3)) * Real.sin (Θ 2) := rfl
@[simp, grind =] theorem gBar1_apply_3 (Θ : EuclideanSpace ℝ (Fin 5)) :
    gBar1 Θ 3 =
      Real.cos (Θ 4) * Real.sin (Θ 3) * Real.cos (Θ 2) + Real.sin (Θ 4) * Real.cos (Θ 3) := rfl
@[simp, grind =] theorem gBar1_apply_4 (Θ : EuclideanSpace ℝ (Fin 5)) : gBar1 Θ 4 = 0 := rfl

@[simp, grind =] theorem g2Vec_apply_0 : g2Vec 0 = 0 := rfl
@[simp, grind =] theorem g2Vec_apply_1 : g2Vec 1 = 0 := rfl
@[simp, grind =] theorem g2Vec_apply_2 : g2Vec 2 = 0 := rfl
@[simp, grind =] theorem g2Vec_apply_3 : g2Vec 3 = 0 := rfl
@[simp, grind =] theorem g2Vec_apply_4 : g2Vec 4 = 1 := rfl

@[simp, grind =] theorem gBar3_apply_0 : gBar3 0 = 0 := rfl
@[simp, grind =] theorem gBar3_apply_1 : gBar3 1 = 0 := rfl
@[simp, grind =] theorem gBar3_apply_2 : gBar3 2 = -1 := rfl
@[simp, grind =] theorem gBar3_apply_3 : gBar3 3 = 0 := rfl
@[simp, grind =] theorem gBar3_apply_4 : gBar3 4 = 0 := rfl

@[simp, grind =] theorem sphericalDriftlessField_apply_0 (Θ : EuclideanSpace ℝ (Fin 5))
    (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ 0 = u₁ * gBar1 Θ 0 := by
  simp [sphericalDriftlessField]

@[simp, grind =] theorem sphericalDriftlessField_apply_1 (Θ : EuclideanSpace ℝ (Fin 5))
    (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ 1 = u₁ * gBar1 Θ 1 := by
  simp [sphericalDriftlessField]

@[simp, grind =] theorem sphericalDriftlessField_apply_2 (Θ : EuclideanSpace ℝ (Fin 5))
    (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ 2 = u₁ * gBar1 Θ 2 - u₃ := by
  simp [sphericalDriftlessField, sub_eq_add_neg]

@[simp, grind =] theorem sphericalDriftlessField_apply_3 (Θ : EuclideanSpace ℝ (Fin 5))
    (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ 3 = u₁ * gBar1 Θ 3 := by
  simp [sphericalDriftlessField]

@[simp, grind =] theorem sphericalDriftlessField_apply_4 (Θ : EuclideanSpace ℝ (Fin 5))
    (u₁ u₂ u₃ : ℝ) :
    sphericalDriftlessField Θ u₁ u₂ u₃ 4 = u₂ := by
  simp [sphericalDriftlessField]

theorem sphericalKinematics_eq_driftlessField_reg {Θ : EuclideanSpace ℝ (Fin 5)}
    (hρ : Θ 0 ≠ 0) (v q rTilde : ℝ) :
    sphericalKinematics Θ v q rTilde = sphericalDriftlessField Θ (v / Θ 0) q rTilde := by
  ext i
  fin_cases i
  · simp only [Fin.zero_eta, Fin.isValue, sphericalKinematics, sphState_apply_0,
      sphericalDriftlessField_apply_0, gBar1_apply_0]
    field_simp [hρ]
  · simp only [Fin.mk_one, Fin.isValue, sphericalKinematics, sphState_apply_1,
      sphericalDriftlessField_apply_1, gBar1_apply_1]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sphericalKinematics, sphState_apply_2,
      sphericalDriftlessField_apply_2, gBar1_apply_2]
    ring
  · simp only [Fin.reduceFinMk, Fin.isValue, sphericalKinematics, sphState_apply_3,
      sphericalDriftlessField_apply_3, gBar1_apply_3]
  · simp [sphericalKinematics, sphericalDriftlessField]

/-- When `ρ ≠ 0` and `cos θ ≠ 0`, `sphericalKinematics Θ v q (r / cos θ)` agrees with
`sphericalDriftlessField Θ (v / ρ) q (r / cos θ)`. -/
theorem sphericalKinematics_eq_driftlessField {Θ : EuclideanSpace ℝ (Fin 5)}
    (hρ : Θ 0 ≠ 0) (_hcos : Real.cos (Θ 4) ≠ 0) (v q r : ℝ) :
    sphericalKinematics Θ v q (r / Real.cos (Θ 4)) =
      sphericalDriftlessField Θ (v / Θ 0) q (r / Real.cos (Θ 4)) :=
  sphericalKinematics_eq_driftlessField_reg hρ v q (r / Real.cos (Θ 4))

end Atan2AndSphericalCoords

/-! ## 4. Natural Domain $\mathcal{D}$, Extended Domain $\Sigma$, and Singularity Gauge -/

section DomainAndMetric

/-- Natural open domain `𝒟 = {Θ | 0 < ρ ∧ |ζ| < π / 2}`. -/
def domainD : Set (EuclideanSpace ℝ (Fin 5)) :=
  {Θ | 0 < Θ 0 ∧ |Θ 3| < Real.pi / 2}

/-- Extended domain `Σ = {Θ | 0 ≤ ρ ∧ |ζ| < π / 2}` containing the target origin `0`. -/
def domainSigma : Set (EuclideanSpace ℝ (Fin 5)) :=
  {Θ | 0 ≤ Θ 0 ∧ |Θ 3| < Real.pi / 2}

/-- Open ambient cylinder `Ω = {Θ | |ζ| < π / 2}` where `ḡ₁`, `V`, and `νᵢ` are smooth. -/
def openCylinderOmega : Set (EuclideanSpace ℝ (Fin 5)) :=
  {Θ | |Θ 3| < Real.pi / 2}

/-- Singularity gauge `|Θ|_𝒟 = |ρ| + |δ| + |γ| + |tan ζ| + |θ|`, agreeing with
`ρ + |δ| + |γ| + |tan ζ| + |θ|` on `Σ` (and `𝒟`). -/
noncomputable def metricGaugeD (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  |Θ 0| + |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4|

/-- Singularity metric `d_𝒟(Θ₁, Θ₂)` pulled back via `(ρ, δ, γ, tan ζ, θ)`. -/
noncomputable def metricDistD (Θ₁ Θ₂ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  |Θ₁ 0 - Θ₂ 0| + |Θ₁ 1 - Θ₂ 1| + |Θ₁ 2 - Θ₂ 2| +
    |Real.tan (Θ₁ 3) - Real.tan (Θ₂ 3)| + |Θ₁ 4 - Θ₂ 4|

theorem domainD_def :
    domainD = {Θ : EuclideanSpace ℝ (Fin 5) | 0 < Θ 0 ∧ |Θ 3| < Real.pi / 2} := rfl
theorem domainSigma_def :
    domainSigma = {Θ : EuclideanSpace ℝ (Fin 5) | 0 ≤ Θ 0 ∧ |Θ 3| < Real.pi / 2} := rfl
theorem openCylinderOmega_def :
    openCylinderOmega = {Θ : EuclideanSpace ℝ (Fin 5) | |Θ 3| < Real.pi / 2} := rfl
theorem metricGaugeD_def (Θ : EuclideanSpace ℝ (Fin 5)) :
    metricGaugeD Θ = |Θ 0| + |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4| := rfl
theorem metricDistD_def (Θ₁ Θ₂ : EuclideanSpace ℝ (Fin 5)) :
    metricDistD Θ₁ Θ₂ = |Θ₁ 0 - Θ₂ 0| + |Θ₁ 1 - Θ₂ 1| + |Θ₁ 2 - Θ₂ 2| +
      |Real.tan (Θ₁ 3) - Real.tan (Θ₂ 3)| + |Θ₁ 4 - Θ₂ 4| := rfl

@[simp, grind =] theorem mem_domainD_iff {Θ : EuclideanSpace ℝ (Fin 5)} :
    Θ ∈ domainD ↔ 0 < Θ 0 ∧ |Θ 3| < Real.pi / 2 := Iff.rfl

@[simp, grind =] theorem mem_domainSigma_iff {Θ : EuclideanSpace ℝ (Fin 5)} :
    Θ ∈ domainSigma ↔ 0 ≤ Θ 0 ∧ |Θ 3| < Real.pi / 2 := Iff.rfl

@[simp, grind =] theorem mem_openCylinderOmega_iff {Θ : EuclideanSpace ℝ (Fin 5)} :
    Θ ∈ openCylinderOmega ↔ |Θ 3| < Real.pi / 2 := Iff.rfl

theorem isOpen_domainD : IsOpen domainD :=
  (isOpen_lt continuous_const (PiLp.continuous_apply 2 _ (0 : Fin 5))).inter
    (isOpen_lt ((PiLp.continuous_apply 2 _ (3 : Fin 5)).abs) continuous_const)

theorem isOpen_openCylinderOmega : IsOpen openCylinderOmega :=
  isOpen_lt ((PiLp.continuous_apply 2 _ (3 : Fin 5)).abs) continuous_const

theorem domainD_subset_domainSigma : domainD ⊆ domainSigma :=
  fun _ h ↦ ⟨h.1.le, h.2⟩

theorem domainSigma_subset_openCylinderOmega : domainSigma ⊆ openCylinderOmega :=
  fun _ h ↦ h.2

theorem zero_mem_domainSigma : (0 : EuclideanSpace ℝ (Fin 5)) ∈ domainSigma := by
  simp [domainSigma, Real.pi_pos]

theorem zero_mem_openCylinderOmega :
    (0 : EuclideanSpace ℝ (Fin 5)) ∈ openCylinderOmega := by
  simp [openCylinderOmega, Real.pi_pos]

theorem zero_notMem_domainD : (0 : EuclideanSpace ℝ (Fin 5)) ∉ domainD := by
  simp [domainD]

theorem zero_mem_closure_domainD : (0 : EuclideanSpace ℝ (Fin 5)) ∈ closure domainD := by
  rw [Metric.mem_closure_iff]
  intro ε hε
  refine ⟨sphState (ε / 2) 0 0 0 0, ?_, ?_⟩
  · refine ⟨?_, ?_⟩
    · rw [sphState_apply_0]; positivity
    · simp [Real.pi_pos]
  · rw [dist_zero_left, EuclideanSpace.norm_eq, Fin.sum_univ_five]
    have hsum : (‖sphState (ε / 2) 0 0 0 0 0‖ ^ 2 + ‖sphState (ε / 2) 0 0 0 0 1‖ ^ 2 +
        ‖sphState (ε / 2) 0 0 0 0 2‖ ^ 2 + ‖sphState (ε / 2) 0 0 0 0 3‖ ^ 2 +
        ‖sphState (ε / 2) 0 0 0 0 4‖ ^ 2) = (ε / 2) ^ 2 := by
      simp [Real.norm_of_nonneg (half_pos hε).le]
    rw [hsum, Real.sqrt_sq (half_pos hε).le]
    exact half_lt_self hε

theorem cos_pos_of_mem_openCylinderOmega {Θ : EuclideanSpace ℝ (Fin 5)}
    (hΘ : Θ ∈ openCylinderOmega) : 0 < Real.cos (Θ 3) :=
  Real.cos_pos_of_mem_Ioo (abs_lt.mp (mem_openCylinderOmega_iff.mp hΘ))

theorem metricGaugeD_eq_on_domainSigma {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ domainSigma) :
    metricGaugeD Θ = Θ 0 + |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4| := by
  rw [metricGaugeD, abs_of_nonneg hΘ.1]

@[simp] theorem metricDistD_zero (Θ : EuclideanSpace ℝ (Fin 5)) :
    metricDistD Θ 0 = metricGaugeD Θ := by
  simp [metricDistD, metricGaugeD]

theorem metricGaugeD_nonneg (Θ : EuclideanSpace ℝ (Fin 5)) : 0 ≤ metricGaugeD Θ := by
  unfold metricGaugeD
  positivity

@[simp] theorem metricGaugeD_zero : metricGaugeD 0 = 0 := by
  simp [metricGaugeD]

theorem metricGaugeD_eq_zero_iff {Θ : EuclideanSpace ℝ (Fin 5)} (hΘ : Θ ∈ openCylinderOmega) :
    metricGaugeD Θ = 0 ↔ Θ = 0 := by
  constructor
  · intro h
    have hsum : |Θ 0| + |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4| = 0 := h
    have h0 : |Θ 0| = 0 := by
      have hp : 0 ≤ |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4| := by positivity
      linarith [abs_nonneg (Θ 0)]
    have h1 : |Θ 1| = 0 := by
      have hp : 0 ≤ |Θ 0| + |Θ 2| + |Real.tan (Θ 3)| + |Θ 4| := by positivity
      linarith [abs_nonneg (Θ 1)]
    have h2 : |Θ 2| = 0 := by
      have hp : 0 ≤ |Θ 0| + |Θ 1| + |Real.tan (Θ 3)| + |Θ 4| := by positivity
      linarith [abs_nonneg (Θ 2)]
    have h3 : |Real.tan (Θ 3)| = 0 := by
      have hp : 0 ≤ |Θ 0| + |Θ 1| + |Θ 2| + |Θ 4| := by positivity
      linarith [abs_nonneg (Real.tan (Θ 3))]
    have h4 : |Θ 4| = 0 := by
      have hp : 0 ≤ |Θ 0| + |Θ 1| + |Θ 2| + |Real.tan (Θ 3)| := by positivity
      linarith [abs_nonneg (Θ 4)]
    have htan : Real.tan (Θ 3) = 0 := abs_eq_zero.mp h3
    have hζ : Θ 3 = 0 := by
      have hmem := abs_lt.mp (mem_openCylinderOmega_iff.mp hΘ)
      rw [← Real.arctan_tan hmem.1 hmem.2, htan, Real.arctan_zero]
    ext i
    fin_cases i
    · exact abs_eq_zero.mp h0
    · exact abs_eq_zero.mp h1
    · exact abs_eq_zero.mp h2
    · exact hζ
    · exact abs_eq_zero.mp h4
  · rintro rfl; simp

theorem continuousOn_tan_coord :
    ContinuousOn (fun Θ : EuclideanSpace ℝ (Fin 5) ↦ Real.tan (Θ 3)) openCylinderOmega :=
  Real.continuousOn_tan.comp (PiLp.continuous_apply 2 _ (3 : Fin 5)).continuousOn
    fun _ hΘ ↦ (cos_pos_of_mem_openCylinderOmega hΘ).ne'

theorem continuousOn_metricGaugeD : ContinuousOn metricGaugeD openCylinderOmega := by
  unfold metricGaugeD
  refine ((((PiLp.continuous_apply 2 _ (0 : Fin 5)).abs.continuousOn.add
    (PiLp.continuous_apply 2 _ (1 : Fin 5)).abs.continuousOn).add
    (PiLp.continuous_apply 2 _ (2 : Fin 5)).abs.continuousOn).add
    continuousOn_tan_coord.abs).add
    (PiLp.continuous_apply 2 _ (4 : Fin 5)).abs.continuousOn

theorem continuousOn_metricDistD (Θ₀ : EuclideanSpace ℝ (Fin 5)) :
    ContinuousOn (fun Θ ↦ metricDistD Θ Θ₀) openCylinderOmega := by
  unfold metricDistD
  refine (((((PiLp.continuous_apply 2 _ (0 : Fin 5)).sub continuous_const).abs.continuousOn.add
    ((PiLp.continuous_apply 2 _ (1 : Fin 5)).sub continuous_const).abs.continuousOn).add
    ((PiLp.continuous_apply 2 _ (2 : Fin 5)).sub continuous_const).abs.continuousOn).add
    (continuousOn_tan_coord.sub continuousOn_const).abs).add
    ((PiLp.continuous_apply 2 _ (4 : Fin 5)).sub continuous_const).abs.continuousOn

/-- Homeomorphism between `openCylinderOmega` and `ℝ⁵` induced by `ζ ↦ tan ζ`. -/
noncomputable def tanChartHomeomorph : openCylinderOmega ≃ₜ EuclideanSpace ℝ (Fin 5) where
  toFun Θ := sphState (Θ.1 0) (Θ.1 1) (Θ.1 2) (Real.tan (Θ.1 3)) (Θ.1 4)
  invFun Ξ := ⟨sphState (Ξ 0) (Ξ 1) (Ξ 2) (Real.arctan (Ξ 3)) (Ξ 4), by
    simp [openCylinderOmega, abs_lt, Real.neg_pi_div_two_lt_arctan, Real.arctan_lt_pi_div_two]⟩
  left_inv Θ := by
    ext i
    fin_cases i
    · rfl
    · rfl
    · rfl
    · simp only [sphState_apply_3]
      have hmem := abs_lt.mp (mem_openCylinderOmega_iff.mp Θ.2)
      exact Real.arctan_tan hmem.1 hmem.2
    · rfl
  right_inv Ξ := by
    ext i
    fin_cases i <;> simp
  continuous_toFun := by
    have htan : Continuous (fun Θ : openCylinderOmega ↦ Real.tan (Θ.1 3)) :=
      continuousOn_iff_continuous_domRestrict.mp continuousOn_tan_coord
    have hpi : Continuous (fun Θ : openCylinderOmega ↦
        ![Θ.1 0, Θ.1 1, Θ.1 2, Real.tan (Θ.1 3), Θ.1 4]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact (PiLp.continuous_apply 2 _ (0 : Fin 5)).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ (1 : Fin 5)).comp continuous_subtype_val
      · exact (PiLp.continuous_apply 2 _ (2 : Fin 5)).comp continuous_subtype_val
      · exact htan
      · exact (PiLp.continuous_apply 2 _ (4 : Fin 5)).comp continuous_subtype_val
    exact (PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 5 ↦ ℝ)).comp hpi
  continuous_invFun := by
    have hpi : Continuous (fun Ξ : EuclideanSpace ℝ (Fin 5) ↦
        ![Ξ 0, Ξ 1, Ξ 2, Real.arctan (Ξ 3), Ξ 4]) := by
      refine continuous_pi fun i ↦ ?_
      fin_cases i
      · exact PiLp.continuous_apply 2 _ (0 : Fin 5)
      · exact PiLp.continuous_apply 2 _ (1 : Fin 5)
      · exact PiLp.continuous_apply 2 _ (2 : Fin 5)
      · exact Real.continuous_arctan.comp (PiLp.continuous_apply 2 _ (3 : Fin 5))
      · exact PiLp.continuous_apply 2 _ (4 : Fin 5)
    exact Continuous.subtype_mk
      ((PiLp.continuous_toLp (p := 2) (β := fun _ : Fin 5 ↦ ℝ)).comp hpi) _

/-- `metricDistD` induces the exact Euclidean subspace topology on `openCylinderOmega` (and hence
on `domainSigma` and `domainD`): neighborhood filters on `openCylinderOmega` are generated by
`metricDistD · Θ₀ < ε`. -/
theorem metricDistD_nhds_eq {Θ₀ : EuclideanSpace ℝ (Fin 5)} (h₀ : Θ₀ ∈ openCylinderOmega) :
    (𝓝[openCylinderOmega] Θ₀) =
      Filter.comap (fun Θ ↦ metricDistD Θ Θ₀) (𝓝[Ici (0 : ℝ)] 0) ⊓
        Filter.principal openCylinderOmega := by
  refine le_antisymm (le_inf ?_ (le_principal_iff.mpr self_mem_nhdsWithin)) ?_
  · rw [← Filter.map_le_iff_le_comap]
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hcont : ContinuousWithinAt (fun Θ ↦ metricDistD Θ Θ₀) openCylinderOmega Θ₀ :=
        (continuousOn_metricDistD Θ₀).continuousWithinAt h₀
      have hzero : metricDistD Θ₀ Θ₀ = 0 := by simp [metricDistD]
      simpa [hzero] using hcont.tendsto
    · filter_upwards [self_mem_nhdsWithin] with Θ _
      unfold metricDistD
      exact Set.mem_Ici.mpr (by positivity)
  · intro s hs
    rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hs
    obtain ⟨t, ht, hsub⟩ := hs
    obtain ⟨u, hut, huopen, hΘ₀u⟩ := _root_.mem_nhds_iff.mp ht
    let q₀ : openCylinderOmega := ⟨Θ₀, h₀⟩
    let w : Set (EuclideanSpace ℝ (Fin 5)) :=
      (Subtype.val ∘ tanChartHomeomorph.symm) ⁻¹' u
    have hwopen : IsOpen w :=
      huopen.preimage (continuous_subtype_val.comp tanChartHomeomorph.symm.continuous)
    have hq₀w : tanChartHomeomorph q₀ ∈ w := by
      simpa [w, q₀] using hΘ₀u
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hwopen _ hq₀w
    have hmem_nhds : Iio ε ∈ 𝓝[Ici (0 : ℝ)] (0 : ℝ) :=
      mem_nhdsWithin_of_mem_nhds (Iio_mem_nhds hε)
    refine Filter.mem_inf_principal.mpr ?_
    refine Filter.mem_comap.mpr ⟨Iio ε, hmem_nhds, fun Θ hΘ hΘ_mem ↦ ?_⟩
    have hmem_pre : metricDistD Θ Θ₀ < ε := hΘ
    refine hsub ⟨hut ?_, hΘ_mem⟩
    have hnorm : ‖tanChartHomeomorph ⟨Θ, hΘ_mem⟩ - tanChartHomeomorph q₀‖ < ε := by
      have hle : ‖tanChartHomeomorph ⟨Θ, hΘ_mem⟩ - tanChartHomeomorph q₀‖ ≤
          metricDistD Θ Θ₀ := by
        let d := tanChartHomeomorph ⟨Θ, hΘ_mem⟩ - tanChartHomeomorph q₀
        change ‖d‖ ≤ _
        rw [← sq_le_sq₀ (norm_nonneg d) (by unfold metricDistD; positivity)]
        rw [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_five]
        have hd0 : d 0 = Θ 0 - Θ₀ 0 := rfl
        have hd1 : d 1 = Θ 1 - Θ₀ 1 := rfl
        have hd2 : d 2 = Θ 2 - Θ₀ 2 := rfl
        have hd3 : d 3 = Real.tan (Θ 3) - Real.tan (Θ₀ 3) := rfl
        have hd4 : d 4 = Θ 4 - Θ₀ 4 := rfl
        rw [hd0, hd1, hd2, hd3, hd4]
        unfold metricDistD
        nlinarith [abs_nonneg (Θ 0 - Θ₀ 0), abs_nonneg (Θ 1 - Θ₀ 1),
          abs_nonneg (Θ 2 - Θ₀ 2), abs_nonneg (Real.tan (Θ 3) - Real.tan (Θ₀ 3)),
          abs_nonneg (Θ 4 - Θ₀ 4), sq_abs (Θ 0 - Θ₀ 0), sq_abs (Θ 1 - Θ₀ 1),
          sq_abs (Θ 2 - Θ₀ 2), sq_abs (Real.tan (Θ 3) - Real.tan (Θ₀ 3)),
          sq_abs (Θ 4 - Θ₀ 4)]
      exact hle.trans_lt hmem_pre
    have hsub_u : tanChartHomeomorph ⟨Θ, hΘ_mem⟩ ∈ w := by
      apply hball
      simpa [Metric.mem_ball, dist_eq_norm] using hnorm
    simpa [w] using hsub_u

/-- A function `f` is continuous on `domainD` in the Euclidean subspace topology iff it is
continuous on `domainD` with respect to `metricDistD`. -/
theorem continuousOn_domainD_iff_metricDistD {α : Type*} [TopologicalSpace α]
    (f : EuclideanSpace ℝ (Fin 5) → α) :
    ContinuousOn f domainD ↔
      ∀ Θ₀ ∈ domainD, Tendsto f
        (Filter.comap (fun Θ ↦ metricDistD Θ Θ₀) (𝓝[Ici (0 : ℝ)] 0) ⊓
          Filter.principal domainD)
        (𝓝 (f Θ₀)) := by
  have hnhds : ∀ Θ₀ ∈ domainD, 𝓝[domainD] Θ₀ =
      Filter.comap (fun Θ ↦ metricDistD Θ Θ₀) (𝓝[Ici (0 : ℝ)] 0) ⊓
        Filter.principal domainD := fun Θ₀ h₀ ↦ by
    have hsub : domainD ⊆ openCylinderOmega :=
      domainD_subset_domainSigma.trans domainSigma_subset_openCylinderOmega
    have heq := congrArg (· ⊓ Filter.principal domainD) (metricDistD_nhds_eq (hsub h₀))
    simpa only [nhdsWithin, inf_assoc, Filter.principal_eq_iff_eq, inf_idem,
      Filter.inf_principal, Set.inter_eq_self_of_subset_right hsub] using heq
  refine ⟨fun hf Θ₀ h₀ ↦ ?_, fun hf Θ₀ h₀ ↦ ?_⟩
  · have h := hf Θ₀ h₀
    rw [ContinuousWithinAt, hnhds Θ₀ h₀] at h
    exact h
  · have h := hf Θ₀ h₀
    rw [ContinuousWithinAt, hnhds Θ₀ h₀]
    exact h

/-- As `|ζ| → (π / 2)⁻`, `metricGaugeD Θ → +∞`. -/
theorem tendsto_metricGaugeD_at_boundary :
    Tendsto (fun ζ : ℝ ↦ |Real.tan ζ|) (𝓝[<] (Real.pi / 2)) atTop := by
  have hlim : Tendsto Real.tan (𝓝[<] (Real.pi / 2)) atTop := Real.tendsto_tan_pi_div_two
  exact tendsto_abs_atTop_atTop.comp hlim

end DomainAndMetric

/-! ## 5. Chain-Rule Kinematic Equivalence Between Cartesian and Spherical Models -/

section KinematicEquivalence

private lemma horiz_pos_of_slitPlane {dx dy : ℝ}
    (hslit : (⟨-dx, -dy⟩ : ℂ) ∈ Complex.slitPlane) : 0 < dx ^ 2 + dy ^ 2 := by
  have hne := Complex.slitPlane_ne_zero hslit
  by_contra hle
  push Not at hle
  have hdx : dx = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
  have hdy : dy = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy]
  apply hne
  apply Complex.ext <;> simp [hdx, hdy]

/-- Whenever the horizontal displacement `(x - x*, y - y*)` is nonzero, the target-centered
spherical state `toSphericalTarget x* y* z* ψ* X` lies in `𝒟`. -/
theorem toSphericalTarget_mem_domainD {xStar yStar zStar ψStar : ℝ}
    {X : EuclideanSpace ℝ (Fin 5)}
    (hHoriz : (X 0 - xStar) ^ 2 + (X 1 - yStar) ^ 2 ≠ 0) :
    toSphericalTarget xStar yStar zStar ψStar X ∈ domainD := by
  set dx := X 0 - xStar
  set dy := X 1 - yStar
  set dz := X 2 - zStar
  have hxy_pos : 0 < dx ^ 2 + dy ^ 2 :=
    lt_of_le_of_ne (by positivity) hHoriz.symm
  have hρ_pos : 0 < √(dx ^ 2 + dy ^ 2 + dz ^ 2) :=
    Real.sqrt_pos.mpr (by positivity)
  have hdz_sq_lt : dz ^ 2 < dx ^ 2 + dy ^ 2 + dz ^ 2 := by linarith
  have harg_lt : |(-dz) / √(dx ^ 2 + dy ^ 2 + dz ^ 2)| < 1 := by
    rw [abs_div, abs_neg, abs_of_pos hρ_pos, div_lt_one hρ_pos, Real.lt_sqrt (abs_nonneg dz),
      sq_abs]
    exact hdz_sq_lt
  have hlt := abs_lt.mp harg_lt
  refine ⟨by simpa [toSphericalTarget] using hρ_pos, ?_⟩
  rw [toSphericalTarget, sphState_apply_3, abs_lt]
  exact ⟨Real.neg_pi_div_two_lt_arcsin.mpr hlt.1, Real.arcsin_lt_pi_div_two.mpr hlt.2⟩

/-- Horizontal range identity `√((x - x*)² + (y - y*)²) = ρ cos ζ`. -/
theorem sqrt_sq_add_sq_eq_rho_mul_cos_zeta (xStar yStar zStar ψStar : ℝ)
    (X : EuclideanSpace ℝ (Fin 5)) :
    √((X 0 - xStar) ^ 2 + (X 1 - yStar) ^ 2) =
      (toSphericalTarget xStar yStar zStar ψStar X) 0 *
        Real.cos ((toSphericalTarget xStar yStar zStar ψStar X) 3) := by
  set dx := X 0 - xStar
  set dy := X 1 - yStar
  set dz := X 2 - zStar
  set ρ := √(dx ^ 2 + dy ^ 2 + dz ^ 2)
  change √(dx ^ 2 + dy ^ 2) = ρ * Real.cos (Real.arcsin (-dz / ρ))
  by_cases hρ0 : ρ = 0
  · have hsum : dx ^ 2 + dy ^ 2 + dz ^ 2 = 0 := by
      have hsq : ρ ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2 := Real.sq_sqrt (by positivity)
      rw [hρ0, zero_pow two_ne_zero] at hsq
      exact hsq.symm
    have hxy : dx ^ 2 + dy ^ 2 = 0 := by nlinarith [sq_nonneg dx, sq_nonneg dy, sq_nonneg dz]
    rw [hxy, hρ0, Real.sqrt_zero, zero_mul]
  · have hρ_pos : 0 < ρ := lt_of_le_of_ne (Real.sqrt_nonneg _) (Ne.symm hρ0)
    rw [Real.cos_arcsin]
    have hρ_sq : ρ ^ 2 = dx ^ 2 + dy ^ 2 + dz ^ 2 := Real.sq_sqrt (by positivity)
    have hfrac : 1 - (-dz / ρ) ^ 2 = (dx ^ 2 + dy ^ 2) / ρ ^ 2 := by
      field_simp [hρ0]
      linarith [hρ_sq]
    rw [hfrac, Real.sqrt_div (by positivity), Real.sqrt_sq hρ_pos.le]
    field_simp [hρ0]

private lemma hasDerivAt_euclidean_of_coord {f : ℝ → EuclideanSpace ℝ (Fin 5)}
    {f' : EuclideanSpace ℝ (Fin 5)} {t : ℝ}
    (h : ∀ i : Fin 5, HasDerivAt (fun s ↦ f s i) (f' i) t) :
    HasDerivAt f f' t := by
  let e := (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin 5 ↦ ℝ)).symm
  have hpi : HasDerivAt (fun s i ↦ f s i) (fun i ↦ f' i) t := hasDerivAt_pi.mpr h
  have hcomp := e.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt t hpi
  have heq1 : (⇑(e : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5)) ∘ fun s i ↦ f s i) = f := by
    funext s; ext i; rfl
  have heq2 : (e : (Fin 5 → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 5)) (fun i ↦ f' i) = f' := by
    ext i; rfl
  rwa [heq1, heq2] at hcomp

/-- Chain-rule kinematic equivalence: along any differentiable trajectory `X(t)` of
`cartKinematicsReg` off the `atan2` branch cut `⟨-(x - x*), -(y - y*)⟩ ∈ Complex.slitPlane`,
the transformed trajectory `Θ(t) = toSphericalTarget x* y* z* ψ* (X t)` lies in `𝒟` and satisfies
`HasDerivAt Θ (sphericalKinematics (Θ t) (v t) (q t) (r̃ t)) t`. -/
theorem hasDerivAt_toSphericalTarget_of_cartKinematicsReg
    {X : ℝ → EuclideanSpace ℝ (Fin 5)} {v q rTilde : ℝ → ℝ} {t : ℝ}
    (xStar yStar zStar ψStar : ℝ)
    (hX : HasDerivAt X (cartKinematicsReg (X t) (v t) (q t) (rTilde t)) t)
    (hslit : (⟨-(X t 0 - xStar), -(X t 1 - yStar)⟩ : ℂ) ∈ Complex.slitPlane) :
    toSphericalTarget xStar yStar zStar ψStar (X t) ∈ domainD ∧
      HasDerivAt (fun s ↦ toSphericalTarget xStar yStar zStar ψStar (X s))
        (sphericalKinematics (toSphericalTarget xStar yStar zStar ψStar (X t))
          (v t) (q t) (rTilde t)) t := by
  have hx_pos : 0 < (X t 0 - xStar) ^ 2 + (X t 1 - yStar) ^ 2 :=
    horiz_pos_of_slitPlane hslit
  have hmemD : toSphericalTarget xStar yStar zStar ψStar (X t) ∈ domainD :=
    toSphericalTarget_mem_domainD hx_pos.ne'
  refine ⟨hmemD, ?_⟩
  let dx : ℝ → ℝ := fun s ↦ X s 0 - xStar
  let dy : ℝ → ℝ := fun s ↦ X s 1 - yStar
  let dz : ℝ → ℝ := fun s ↦ X s 2 - zStar
  let θ : ℝ → ℝ := fun s ↦ X s 3
  let ψ : ℝ → ℝ := fun s ↦ X s 4
  have hdx : HasDerivAt dx (v t * Real.cos (ψ t) * Real.cos (θ t)) t := by
    simpa [dx, θ, ψ] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hX).sub_const xStar
  have hdy : HasDerivAt dy (v t * Real.sin (ψ t) * Real.cos (θ t)) t := by
    simpa [dy, θ, ψ] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hX).sub_const yStar
  have hdz : HasDerivAt dz (-v t * Real.sin (θ t)) t := by
    simpa [dz, θ] using
      ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hX).sub_const zStar
  have hθ : HasDerivAt θ (q t) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hX
    have hfn : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5)) ∘ X) = θ := rfl
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) (3 : Fin 5))
        (cartKinematicsReg (X t) (v t) (q t) (rTilde t)) = q t := rfl
    rwa [hfn, hval] at h
  have hψ : HasDerivAt ψ (rTilde t) t := by
    have h := (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)).hasFDerivAt.comp_hasDerivAt t hX
    have hfn : (⇑(EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5)) ∘ X) = ψ := rfl
    have hval : (EuclideanSpace.proj (𝕜 := ℝ) (4 : Fin 5))
        (cartKinematicsReg (X t) (v t) (q t) (rTilde t)) = rTilde t := rfl
    rwa [hfn, hval] at h
  set rH : ℝ := √(dx t ^ 2 + dy t ^ 2)
  have hrH_pos : 0 < rH := Real.sqrt_pos.mpr hx_pos
  have hrH_ne : rH ≠ 0 := hrH_pos.ne'
  set ρ : ℝ → ℝ := fun s ↦ √(dx s ^ 2 + dy s ^ 2 + dz s ^ 2)
  have hρ_pos : 0 < ρ t := by
    dsimp [ρ]; exact Real.sqrt_pos.mpr (by positivity)
  have hρ_ne : ρ t ≠ 0 := hρ_pos.ne'
  set Θt := toSphericalTarget xStar yStar zStar ψStar (X t)
  have hΘt0 : Θt 0 = ρ t := rfl
  have hΘt3 : Θt 3 = Real.arcsin (-dz t / ρ t) := rfl
  have hΘt4 : Θt 4 = θ t := rfl
  have hcosζ_pos : 0 < Real.cos (Θt 3) :=
    cos_pos_of_mem_openCylinderOmega (domainSigma_subset_openCylinderOmega
      (domainD_subset_domainSigma hmemD))
  have hrH_eq : rH = ρ t * Real.cos (Θt 3) := by
    change √(dx t ^ 2 + dy t ^ 2) =
      (toSphericalTarget xStar yStar zStar ψStar (X t)) 0 *
        Real.cos ((toSphericalTarget xStar yStar zStar ψStar (X t)) 3)
    exact sqrt_sq_add_sq_eq_rho_mul_cos_zeta xStar yStar zStar ψStar (X t)
  have hsinζ : Real.sin (Θt 3) = -dz t / ρ t := by
    have hle : |dz t| ≤ ρ t := by
      dsimp [ρ]
      rw [← Real.sqrt_sq_eq_abs]
      exact Real.sqrt_le_sqrt (by linarith [sq_nonneg (dx t), sq_nonneg (dy t)])
    have hdiv_le : |dz t / ρ t| ≤ 1 := by
      rw [abs_div, abs_of_pos hρ_pos, div_le_one hρ_pos]; exact hle
    have hb := abs_le.mp hdiv_le
    rw [hΘt3, Real.sin_arcsin]
    · rw [neg_div]; linarith [hb.2]
    · rw [neg_div]; linarith [hb.1]
  have hdz_eq : -dz t = ρ t * Real.sin (Θt 3) := by
    rw [hsinζ]; field_simp [hρ_ne]
  have hxy_ne : -dx t ≠ 0 ∨ -dy t ≠ 0 := by
    by_contra hnot
    push Not at hnot
    have h0 : dx t = 0 := by linarith
    have h1 : dy t = 0 := by linarith
    change 0 < dx t ^ 2 + dy t ^ 2 at hx_pos
    rw [h0, h1] at hx_pos
    norm_num at hx_pos
  have hcos_atan : Real.cos (atan2 (-dy t) (-dx t)) = -dx t / rH := by
    have hsq : √((-dx t) ^ 2 + (-dy t) ^ 2) = rH := by simp [rH]
    simpa [hsq] using cos_atan2 (-dx t) (-dy t) hxy_ne
  have hsin_atan : Real.sin (atan2 (-dy t) (-dx t)) = -dy t / rH := by
    have hsq : √((-dx t) ^ 2 + (-dy t) ^ 2) = rH := by simp [rH]
    simpa [hsq] using sin_atan2 (-dx t) (-dy t)
  have hγ_eq : Θt 2 = atan2 (-dy t) (-dx t) - ψ t := by
    change atan2 (-dy t) (-dx t) - ψStar - ψ t + ψStar = _
    ring
  have hcosγ : Real.cos (Θt 2) = (-dx t * Real.cos (ψ t) - dy t * Real.sin (ψ t)) / rH := by
    rw [hγ_eq, Real.cos_sub, hcos_atan, hsin_atan]
    ring
  have hsinγ : Real.sin (Θt 2) = (-dy t * Real.cos (ψ t) + dx t * Real.sin (ψ t)) / rH := by
    rw [hγ_eq, Real.sin_sub, hsin_atan, hcos_atan]
    ring
  have hproj_cos : dx t * Real.cos (ψ t) + dy t * Real.sin (ψ t) =
      -(ρ t * Real.cos (Θt 3)) * Real.cos (Θt 2) := by
    rw [← hrH_eq, hcosγ]
    field_simp [hrH_ne]
    ring
  have hproj_sin : dx t * Real.sin (ψ t) - dy t * Real.cos (ψ t) = rH * Real.sin (Θt 2) := by
    rw [hsinγ]
    field_simp [hrH_ne]
    ring
  have hρ2_deriv : HasDerivAt (fun s ↦ dx s ^ 2 + dy s ^ 2 + dz s ^ 2)
      (2 * dx t * (v t * Real.cos (ψ t) * Real.cos (θ t)) +
        2 * dy t * (v t * Real.sin (ψ t) * Real.cos (θ t)) +
        2 * dz t * (-v t * Real.sin (θ t))) t := by
    have h := ((hdx.pow 2).add (hdy.pow 2)).add (hdz.pow 2)
    convert h using 1
    ring
  have hρ_deriv_val : (2 * dx t * (v t * Real.cos (ψ t) * Real.cos (θ t)) +
        2 * dy t * (v t * Real.sin (ψ t) * Real.cos (θ t)) +
        2 * dz t * (-v t * Real.sin (θ t))) / (2 * ρ t) =
      v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
        Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)) := by
    have hnum : dx t * (v t * Real.cos (ψ t) * Real.cos (θ t)) +
        dy t * (v t * Real.sin (ψ t) * Real.cos (θ t)) +
        dz t * (-v t * Real.sin (θ t)) =
        ρ t * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
          Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2))) := by
      calc dx t * (v t * Real.cos (ψ t) * Real.cos (θ t)) +
            dy t * (v t * Real.sin (ψ t) * Real.cos (θ t)) +
            dz t * (-v t * Real.sin (θ t))
          = v t * Real.cos (θ t) * (dx t * Real.cos (ψ t) + dy t * Real.sin (ψ t)) +
              (-dz t) * (v t * Real.sin (θ t)) := by ring
        _ = v t * Real.cos (Θt 4) * (-(ρ t * Real.cos (Θt 3)) * Real.cos (Θt 2)) +
              (ρ t * Real.sin (Θt 3)) * (v t * Real.sin (Θt 4)) := by
              rw [hproj_cos, hdz_eq, hΘt4]
        _ = ρ t * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
              Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2))) := by ring
    field_simp [hρ_ne]
    linarith [hnum]
  have hρ_deriv : HasDerivAt ρ
      (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
        Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2))) t := by
    have h := hρ2_deriv.sqrt (by positivity)
    simpa only [ρ, hρ_deriv_val] using h
  have hatan_deriv : HasDerivAt (fun s ↦ atan2 (-dy s) (-dx s))
      ((v t * Real.cos (Θt 4) / (Θt 0 * Real.cos (Θt 3))) * Real.sin (Θt 2)) t := by
    have h := hasDerivAt_atan2 hdx.neg hdy.neg hslit
    have hsq : (-dx t) ^ 2 + (-dy t) ^ 2 = rH ^ 2 := by
      rw [neg_sq, neg_sq]
      exact (Real.sq_sqrt (by positivity)).symm
    have hval : ((-dx t) * -(v t * Real.sin (ψ t) * Real.cos (θ t)) -
        (-dy t) * -(v t * Real.cos (ψ t) * Real.cos (θ t))) /
        ((-dx t) ^ 2 + (-dy t) ^ 2) =
        (v t * Real.cos (Θt 4) / (Θt 0 * Real.cos (Θt 3))) * Real.sin (Θt 2) := by
      rw [hsq]
      have hnum : (-dx t) * -(v t * Real.sin (ψ t) * Real.cos (θ t)) -
          (-dy t) * -(v t * Real.cos (ψ t) * Real.cos (θ t)) =
          v t * Real.cos (Θt 4) * (rH * Real.sin (Θt 2)) := by
        rw [← hproj_sin, hΘt4]
        ring
      rw [hnum, hΘt0, ← hrH_eq]
      field_simp [hrH_ne]
    convert h using 1
    exact hval.symm
  have hζ_deriv : HasDerivAt (fun s ↦ Real.arcsin (-dz s / ρ s))
      ((v t / Θt 0) * (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
        Real.sin (Θt 4) * Real.cos (Θt 3))) t := by
    have hu : HasDerivAt (fun s ↦ -dz s / ρ s)
        ((v t * Real.sin (θ t) * ρ t -
          (-dz t) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
            Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)))) / ρ t ^ 2) t := by
      have hdiv := hdz.neg.div hρ_deriv hρ_ne
      convert hdiv using 1
      rw [show (-dz) t = -dz t from rfl]
      field_simp [hρ_ne]
    have hdz_lt : |(-dz t / ρ t)| < 1 := by
      rw [abs_div, abs_neg, abs_of_pos hρ_pos, div_lt_one hρ_pos, Real.lt_sqrt (abs_nonneg _),
        sq_abs]
      linarith [hx_pos]
    have hlt := abs_lt.mp hdz_lt
    have harc := (Real.hasDerivAt_arcsin (by linarith) (by linarith)).comp t hu
    have hcos_sq : √(1 - (-dz t / ρ t) ^ 2) = Real.cos (Θt 3) := by
      rw [← Real.cos_arcsin]
      rfl
    have hval : 1 / √(1 - (-dz t / ρ t) ^ 2) *
        ((v t * Real.sin (θ t) * ρ t -
          (-dz t) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
            Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)))) / ρ t ^ 2) =
        (v t / Θt 0) * (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
          Real.sin (Θt 4) * Real.cos (Θt 3)) := by
      rw [hcos_sq, hdz_eq, ← hΘt4, hΘt0]
      have hsc : Real.sin (Θt 3) ^ 2 + Real.cos (Θt 3) ^ 2 = 1 :=
        Real.sin_sq_add_cos_sq (Θt 3)
      have hnum_eq : v t * Real.sin (Θt 4) * ρ t -
          ρ t * Real.sin (Θt 3) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
            Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2))) =
          ρ t * Real.cos (Θt 3) * v t *
            (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
              Real.sin (Θt 4) * Real.cos (Θt 3)) := by
        calc v t * Real.sin (Θt 4) * ρ t -
              ρ t * Real.sin (Θt 3) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
                Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)))
            = ρ t * v t * (Real.sin (Θt 4) * (1 - Real.sin (Θt 3) ^ 2) +
                Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 3) * Real.cos (Θt 2)) := by ring
          _ = ρ t * v t * (Real.sin (Θt 4) * Real.cos (Θt 3) ^ 2 +
                Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 3) * Real.cos (Θt 2)) := by
                rw [show 1 - Real.sin (Θt 3) ^ 2 = Real.cos (Θt 3) ^ 2 by linarith]
          _ = ρ t * Real.cos (Θt 3) * v t *
                (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
                  Real.sin (Θt 4) * Real.cos (Θt 3)) := by ring
      calc 1 / Real.cos (Θt 3) *
            ((v t * Real.sin (Θt 4) * ρ t -
              ρ t * Real.sin (Θt 3) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
                Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)))) / ρ t ^ 2)
          = (v t * Real.sin (Θt 4) * ρ t -
              ρ t * Real.sin (Θt 3) * (v t * (Real.sin (Θt 4) * Real.sin (Θt 3) -
                Real.cos (Θt 4) * Real.cos (Θt 3) * Real.cos (Θt 2)))) /
              (Real.cos (Θt 3) * ρ t ^ 2) := by ring
        _ = (ρ t * Real.cos (Θt 3) * v t *
              (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
                Real.sin (Θt 4) * Real.cos (Θt 3))) /
              (Real.cos (Θt 3) * ρ t ^ 2) := by rw [hnum_eq]
        _ = (v t / ρ t) * (Real.cos (Θt 4) * Real.sin (Θt 3) * Real.cos (Θt 2) +
              Real.sin (Θt 4) * Real.cos (Θt 3)) := by
              field_simp [hρ_ne, hcosζ_pos.ne']
    rwa [hval] at harc
  refine hasDerivAt_euclidean_of_coord fun i ↦ ?_
  fin_cases i
  · exact hρ_deriv
  · change HasDerivAt (fun s ↦ atan2 (-dy s) (-dx s) - ψStar) _ t
    simpa [sphericalKinematics, toSphericalTarget] using hatan_deriv.sub_const ψStar
  · have hγ_fn : (fun s ↦ toSphericalTarget xStar yStar zStar ψStar (X s) 2) =
        fun s ↦ atan2 (-dy s) (-dx s) - ψ s := by
      funext s; change atan2 (-dy s) (-dx s) - ψStar - ψ s + ψStar = _; ring
    change HasDerivAt (fun s ↦ toSphericalTarget xStar yStar zStar ψStar (X s) 2) _ t
    rw [hγ_fn]
    have hsub := hatan_deriv.sub hψ
    convert hsub using 1
    simp [sphericalKinematics]
  · exact hζ_deriv
  · exact hθ

end KinematicEquivalence

/-! ## 6. Global Asymptotic Stability on $\mathcal{D}$ and Strict Control Lyapunov Functions -/

section GASAndStrictCLF

/-- Physical yaw rate `r(Θ) = r̃(Θ) cos θ` induced by a regularized yaw-rate feedback `r̃`. -/
noncomputable def inducedYawRateLaw (rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  rTildeLaw Θ * Real.cos (Θ 4)

theorem inducedYawRateLaw_def (rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) :
    inducedYawRateLaw rTildeLaw Θ = rTildeLaw Θ * Real.cos (Θ 4) := rfl

/-- Closed-loop trajectory on `[t₀, ∞)` inside `𝒟` for the feedback triple `(v, q, r̃)`. -/
def IsClosedLoopTrajectoryFrom
    (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (t₀ : ℝ) (Θ : ℝ → EuclideanSpace ℝ (Fin 5)) : Prop :=
  (∀ t ≥ t₀, Θ t ∈ domainD) ∧
    ∀ t ≥ t₀, HasDerivWithinAt Θ
      (sphericalDriftlessField (Θ t) (vLaw (Θ t) / Θ t 0) (qLaw (Θ t)) (rTildeLaw (Θ t)))
      (Ici t₀) t

theorem isClosedLoopTrajectoryFrom_def
    (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ)
    (t₀ : ℝ) (Θ : ℝ → EuclideanSpace ℝ (Fin 5)) :
    IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ =
      ((∀ t ≥ t₀, Θ t ∈ domainD) ∧
        ∀ t ≥ t₀, HasDerivWithinAt Θ
          (sphericalDriftlessField (Θ t) (vLaw (Θ t) / Θ t 0) (qLaw (Θ t)) (rTildeLaw (Θ t)))
          (Ici t₀) t) := rfl

@[simp, grind =] theorem isClosedLoopTrajectoryFrom_iff
    {vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ}
    {t₀ : ℝ} {Θ : ℝ → EuclideanSpace ℝ (Fin 5)} :
    IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ ↔
      (∀ t ≥ t₀, Θ t ∈ domainD) ∧
        ∀ t ≥ t₀, HasDerivWithinAt Θ
          (sphericalDriftlessField (Θ t) (vLaw (Θ t) / Θ t 0) (qLaw (Θ t)) (rTildeLaw (Θ t)))
          (Ici t₀) t := Iff.rfl

/-- Global asymptotic stability of `Θ = 0` on `𝒟` (with non-vacuous forward completeness on `𝒟`
and continuity wrt `d_𝒟` / subspace topology on `𝒟`). -/
def IsGASOnD (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ) : Prop :=
  ContinuousOn vLaw domainD ∧ ContinuousOn qLaw domainD ∧ ContinuousOn rTildeLaw domainD ∧
    (∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
      Θ t₀ = Θ₀ ∧ IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ) ∧
    (∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
      ∀ t₀ : ℝ, ∀ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
        IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ →
          ∀ t ≥ t₀, metricGaugeD (Θ t) ≤ β (metricGaugeD (Θ t₀)) (t - t₀))

theorem isGASOnD_def (vLaw qLaw rTildeLaw : EuclideanSpace ℝ (Fin 5) → ℝ) :
    IsGASOnD vLaw qLaw rTildeLaw =
      (ContinuousOn vLaw domainD ∧ ContinuousOn qLaw domainD ∧ ContinuousOn rTildeLaw domainD ∧
        (∀ t₀ : ℝ, ∀ Θ₀ ∈ domainD, ∃ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
          Θ t₀ = Θ₀ ∧ IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ) ∧
        (∃ β : ℝ → ℝ → ℝ, ODE.IsClassKL β ∧
          ∀ t₀ : ℝ, ∀ Θ : ℝ → EuclideanSpace ℝ (Fin 5),
            IsClosedLoopTrajectoryFrom vLaw qLaw rTildeLaw t₀ Θ →
              ∀ t ≥ t₀, metricGaugeD (Θ t) ≤ β (metricGaugeD (Θ t₀)) (t - t₀))) := rfl

/-- Lie derivative `L_X V(Θ) = D V(Θ)(X(Θ))`. -/
noncomputable def lieDerivV (V : EuclideanSpace ℝ (Fin 5) → ℝ)
    (X : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (Θ : EuclideanSpace ℝ (Fin 5)) : ℝ :=
  fderiv ℝ V Θ (X Θ)

theorem lieDerivV_def (V : EuclideanSpace ℝ (Fin 5) → ℝ)
    (X : EuclideanSpace ℝ (Fin 5) → EuclideanSpace ℝ (Fin 5))
    (Θ : EuclideanSpace ℝ (Fin 5)) :
    lieDerivV V X Θ = fderiv ℝ V Θ (X Θ) := rfl

/-- Strict control Lyapunov function (CLF) on `Σ` with respect to the driftless spherical
system. -/
def IsStrictCLF (V : EuclideanSpace ℝ (Fin 5) → ℝ) : Prop :=
  ContDiffOn ℝ 1 V openCylinderOmega ∧
    (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
      ∀ Θ ∈ domainSigma, α₁ (metricGaugeD Θ) ≤ V Θ ∧ V Θ ≤ α₂ (metricGaugeD Θ)) ∧
    ∀ Θ ∈ domainSigma, Θ ≠ 0 →
      ∃ u : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ V Θ (sphericalDriftlessField Θ (u 0) (u 1) (u 2)) < 0

theorem isStrictCLF_def (V : EuclideanSpace ℝ (Fin 5) → ℝ) :
    IsStrictCLF V = (ContDiffOn ℝ 1 V openCylinderOmega ∧
      (∃ α₁ α₂ : ℝ → ℝ, ODE.IsClassK α₁ ∧ ODE.IsClassK α₂ ∧
        ∀ Θ ∈ domainSigma, α₁ (metricGaugeD Θ) ≤ V Θ ∧ V Θ ≤ α₂ (metricGaugeD Θ)) ∧
      ∀ Θ ∈ domainSigma, Θ ≠ 0 →
        ∃ u : EuclideanSpace ℝ (Fin 3),
          fderiv ℝ V Θ (sphericalDriftlessField Θ (u 0) (u 1) (u 2)) < 0) := rfl

/-- Artstein's driftless decrease equivalence: at any point `Θ`, there exists
`u = (u₁, u₂, u₃)` making `D V(Θ)(ḡ₁(Θ) u₁ + g₂ u₂ + ḡ₃ u₃) < 0` iff at least one Lie
derivative `(L_{ḡ₁} V, L_{g₂} V, L_{ḡ₃} V)` is nonzero. -/
theorem exists_ctrlVec_fderiv_lt_zero_iff (V : EuclideanSpace ℝ (Fin 5) → ℝ)
    (Θ : EuclideanSpace ℝ (Fin 5)) :
    (∃ u : EuclideanSpace ℝ (Fin 3),
        fderiv ℝ V Θ (sphericalDriftlessField Θ (u 0) (u 1) (u 2)) < 0) ↔
      (lieDerivV V gBar1 Θ ≠ 0 ∨ lieDerivV V (fun _ ↦ g2Vec) Θ ≠ 0 ∨
        lieDerivV V (fun _ ↦ gBar3) Θ ≠ 0) := by
  have hlin : ∀ u₁ u₂ u₃ : ℝ,
      fderiv ℝ V Θ (sphericalDriftlessField Θ u₁ u₂ u₃) =
        u₁ * lieDerivV V gBar1 Θ + u₂ * lieDerivV V (fun _ ↦ g2Vec) Θ +
          u₃ * lieDerivV V (fun _ ↦ gBar3) Θ := fun u₁ u₂ u₃ ↦ by
    simp only [sphericalDriftlessField, lieDerivV, map_add, map_smul, smul_eq_mul]
  constructor
  · rintro ⟨u, hu⟩
    rw [hlin] at hu
    by_contra hzero
    push Not at hzero
    rw [hzero.1, hzero.2.1, hzero.2.2] at hu
    linarith
  · intro hne
    rcases hne with h1 | h2 | h3
    · refine ⟨ctrlVec (-lieDerivV V gBar1 Θ) 0 0, ?_⟩
      rw [hlin, ctrlVec_apply_0, ctrlVec_apply_1, ctrlVec_apply_2]
      nlinarith [sq_pos_iff.mpr h1]
    · refine ⟨ctrlVec 0 (-lieDerivV V (fun _ ↦ g2Vec) Θ) 0, ?_⟩
      rw [hlin, ctrlVec_apply_0, ctrlVec_apply_1, ctrlVec_apply_2]
      nlinarith [sq_pos_iff.mpr h2]
    · refine ⟨ctrlVec 0 0 (-lieDerivV V (fun _ ↦ gBar3) Θ), ?_⟩
      rw [hlin, ctrlVec_apply_0, ctrlVec_apply_1, ctrlVec_apply_2]
      nlinarith [sq_pos_iff.mpr h3]

end GASAndStrictCLF

end Papers.arxiv_2609_36212
