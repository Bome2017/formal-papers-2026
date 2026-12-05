module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Helge Kristian Jenssen, "Cumulative Euler
   flows", arXiv:2604.22073v1, https://arxiv.org/abs/2604.22073v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Analysis.CompressibleEuler.RadialEquations
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# The Compressible Euler System and Its Radial Reduction

Formalization of Section 2 and Subsection 2.1 of
Helge Kristian Jenssen, *Cumulative Euler flows* (`arXiv:2604.22073v1`).

We express the multi-dimensional non-isentropic compressible Euler equations on
`EuclideanSpace ℝ (Fin n)` using real Fréchet derivatives, Mathlib's `gradient`, and the canonical
polytropic thermodynamics and radial-field calculus from
`PaperLib.Analysis.CompressibleEuler.RadialEquations`. We establish the equivalence of the
conservative and non-conservative forms on smooth positive-density regions, derive the entropy
transport equation from the Gibbs relation, obtain the general and ideal-gas pressure equations,
and verify the exact radial reduction to the radial Euler system and to
`CompressibleEuler.IsRadialEulerSolution`.

## Main declarations

- `spatialDiv`, `convectiveDerivScalar`, `convectiveDerivVec`: Euclidean divergence and convective
  derivatives for scalar and vector fields on `EuclideanSpace ℝ (Fin n)`.
- `IsMultiDEulerNonCons`, `soundSpeed`: non-conservative multi-D Euler equations and local sound
  speed for an ideal polytropic gas.
- `isMultiDEulerNonCons_iff_conservative`: equivalence of the non-conservative form
  (`\label{mass}`–`\label{int_energy}`) with the conservation laws
  (`\label{mass_cons}`–`\label{energy_cons}`) from `CompressibleEuler`.
- `convectiveDerivScalar_entropy_eq_zero`: entropy conservation from the Gibbs
  relation.
- `convectiveDerivScalar_pressure_eq`, `idealGas_intEnergy_eq`, `idealGas_pressure_eq`: general
  pressure equation and ideal-gas specializations.
- `radialMassEq`, `radialMomEq`, `radialEntropyEq`, `radialIntEnergyIdealEq`,
  `radialPressureIdealEq`, `IsRadialEulerFlow`: radial Euler equations (`\label{mass_rad}`–
  `\label{p_eqn_ideal_rad}` and Definition at Subsection `\label{rad_flows}`).
- `isRadialEulerFlow_iff_multiD`, `isRadialEulerFlow_iff_isRadialEulerSolution`: exact equivalence
  of radial Euler flows with multi-D radial solutions and with
  `CompressibleEuler.IsRadialEulerSolution`.

## Source correspondence

Corresponds to `Cumulative_Euler_flows.tex` (`arXiv:2604.22073v1`),
Section 2 (`\label{compr_euler}`, lines 293–392):
- `\label{mass_cons}`–`\label{energy_cons}` and `\label{mass}`–`\label{int_energy}`:
  `IsMultiDEulerNonCons`, `isMultiDEulerNonCons_iff_conservative`.
- `\label{eos}` and `\label{S_cons}`: `convectiveDerivScalar_entropy_eq_zero`.
- `\label{p_eqn}`, `\label{sound_speed}`: `convectiveDerivScalar_pressure_eq`,
  `idealGas_intEnergy_eq`, `idealGas_pressure_eq`, `soundSpeed_polytropic`,
  `soundSpeed_polytropic_temp`.
- `\label{rad_flows}`, `\label{mass_rad}`–`\label{p_eqn_ideal_rad}`, Definition (lines 388–391):
  `radialMassEq`, `radialMomEq`, `radialEntropyEq`, `radialIntEnergyIdealEq`,
  `radialPressureIdealEq`, `IsRadialEulerFlow`, `isRadialEulerFlow_iff_multiD`,
  `isRadialEulerFlow_iff_intEnergy`, `isRadialEulerFlow_iff_isRadialEulerSolution`.

## Formalization Notes

None.
-/

public section

noncomputable section

namespace Papers.arxiv_2604_22073

open CompressibleEuler

/-! ### Spatial differential operators and convective derivatives -/

section Operators

/-- Spatial divergence $\mathrm{div}_{\mathbf{x}} \mathbf{v}(\mathbf{x}) =
\sum_{i=1}^n \partial_{x_i} v_i(\mathbf{x})$ of a vector field on `EuclideanSpace ℝ (Fin n)`. -/
def spatialDiv {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  ∑ i : Fin n, (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i

theorem spatialDiv_def {n : ℕ} (v : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (x : EuclideanSpace ℝ (Fin n)) :
    spatialDiv v x = ∑ i : Fin n, (fderiv ℝ v x (EuclideanSpace.single i 1)).ofLp i := by rfl

/-- Convective derivative $\frac{D\varphi}{Dt}(t, \mathbf{x}) =
\partial_t \varphi(t, \mathbf{x}) + (D_{\mathbf{x}} \varphi)(t, \mathbf{x})[\mathbf{u}(t,
\mathbf{x})]$ of an Eulerian scalar field along a velocity field $\mathbf{u}$. -/
def convectiveDerivScalar {n : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  deriv (fun τ ↦ φ τ x) t + fderiv ℝ (φ t) x (u t x)

theorem convectiveDerivScalar_def {n : ℕ}
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (φ : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convectiveDerivScalar u φ t x = deriv (fun τ ↦ φ τ x) t + fderiv ℝ (φ t) x (u t x) := by rfl

/-- Convective derivative $\frac{D\mathbf{v}}{Dt}(t, \mathbf{x}) =
\partial_t \mathbf{v}(t, \mathbf{x}) + (D_{\mathbf{x}} \mathbf{v})(t, \mathbf{x})[\mathbf{u}(t,
\mathbf{x})]$ of an Eulerian vector field along a velocity field $\mathbf{u}$. -/
def convectiveDerivVec {n : ℕ}
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : EuclideanSpace ℝ (Fin n) :=
  deriv (fun τ ↦ v τ x) t + fderiv ℝ (v t) x (u t x)

theorem convectiveDerivVec_def {n : ℕ}
    (u v : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    convectiveDerivVec u v t x = deriv (fun τ ↦ v τ x) t + fderiv ℝ (v t) x (u t x) := by rfl

private theorem euclideanSpace_eq_sum_single {n : ℕ} (v : EuclideanSpace ℝ (Fin n)) :
    v = ∑ i : Fin n, v.ofLp i • EuclideanSpace.single i (1 : ℝ) := by
  ext j
  simp [Finset.sum_apply, Pi.single_apply]

/-- Coordinate expansion of the Fréchet derivative of a scalar field on `EuclideanSpace ℝ (Fin n)`.
-/
theorem fderiv_scalar_eq_sum_partials {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = ∑ i : Fin n, v.ofLp i * fderiv ℝ f x (EuclideanSpace.single i 1) := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [map_smul, smul_eq_mul]

/-- Coordinate expansion of the Fréchet derivative of a vector field on `EuclideanSpace ℝ (Fin n)`.
-/
theorem fderiv_vec_apply_coord {n : ℕ}
    {F : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {x : EuclideanSpace ℝ (Fin n)} (v : EuclideanSpace ℝ (Fin n)) (i : Fin n) :
    (fderiv ℝ F x v).ofLp i =
      ∑ j : Fin n, (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i * v.ofLp j := by
  conv_lhs => rw [euclideanSpace_eq_sum_single v]
  rw [map_sum]
  have hsum : (∑ j : Fin n, fderiv ℝ F x (v.ofLp j • EuclideanSpace.single j (1 : ℝ))).ofLp i =
      ∑ j : Fin n, (fderiv ℝ F x (v.ofLp j • EuclideanSpace.single j (1 : ℝ))).ofLp i := by
    simp [Finset.sum_apply]
  rw [hsum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [map_smul]
  change v.ofLp j * (fderiv ℝ F x (EuclideanSpace.single j 1)).ofLp i = _
  ring

/-- The directional derivative `(fderiv ℝ f x) v` equals the inner product with `gradient f x`. -/
theorem fderiv_eq_inner_gradient {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ f x v = inner ℝ (gradient f x) v := by
  have h := hf.hasFDerivAt.hasGradientAt
  rw [h.gradient]
  simp

/-- The $i$-th coordinate of `gradient f x` equals the $i$-th partial derivative
`fderiv ℝ f x (EuclideanSpace.single i 1)`. -/
theorem gradient_coord_eq_partial {n : ℕ} {f : EuclideanSpace ℝ (Fin n) → ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hf : DifferentiableAt ℝ f x) (i : Fin n) :
    (gradient f x).ofLp i = fderiv ℝ f x (EuclideanSpace.single i 1) := by
  have h := fderiv_eq_inner_gradient hf (EuclideanSpace.single i (1 : ℝ))
  rw [EuclideanSpace.inner_single_right] at h
  simpa using h.symm

/-- Coordinate formula for the `i`-th component of the time derivative of a vector field on
`EuclideanSpace ℝ (Fin n)`. -/
theorem deriv_vec_coord {n : ℕ} {F : ℝ → EuclideanSpace ℝ (Fin n)} {t : ℝ}
    (hF : DifferentiableAt ℝ F t) (i : Fin n) :
    (deriv F t).ofLp i = deriv (fun τ ↦ (F τ).ofLp i) t := by
  let proj : EuclideanSpace ℝ (Fin n) →L[ℝ] ℝ := EuclideanSpace.proj i
  have hcomp : HasDerivAt (fun τ ↦ proj (F τ)) (proj (deriv F t)) t :=
    proj.hasFDerivAt.comp_hasDerivAt t hF.hasDerivAt
  exact hcomp.deriv.symm

/-- Convective derivative of a radial scalar field along a radial vector field at
$\mathbf{x} \ne 0$. -/
theorem convectiveDerivScalar_radial {n : ℕ}
    {u φ : ℝ → ℝ → ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hφr : DifferentiableAt ℝ (φ t) ‖x‖) :
    convectiveDerivScalar (fun τ y ↦ radialVectorField (u τ) y)
      (fun τ y ↦ radialScalarField (φ τ) y) t x =
      deriv (fun τ ↦ φ τ ‖x‖) t + u t ‖x‖ * deriv (φ t) ‖x‖ := by
  rw [convectiveDerivScalar_def]
  change deriv (fun τ ↦ φ τ ‖x‖) t +
    fderiv ℝ (radialScalarField (φ t)) x (radialVectorField (u t) x) = _
  rw [fderiv_radialScalarField_apply hx hφr.hasDerivAt, radialVectorField_def,
    real_inner_smul_right, inner_self_radialUnitDir hx, mul_one]
  ring

/-- Spatial divergence of a radial vector field at $\mathbf{x} \ne 0$. -/
theorem spatialDiv_radial {n : ℕ} {u : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hu : DifferentiableAt ℝ u ‖x‖) :
    spatialDiv (radialVectorField u) x = deriv u ‖x‖ + ((n : ℝ) - 1) * u ‖x‖ / ‖x‖ := by
  rw [spatialDiv_def, radialVectorField_div hx hu.hasDerivAt]
  ring

/-- Gradient of a radial scalar field at $\mathbf{x} \ne 0$. -/
theorem gradient_radialScalarField {n : ℕ} {f : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hx : x ≠ 0) (hf : DifferentiableAt ℝ f ‖x‖) :
    gradient (radialScalarField f) x = deriv f ‖x‖ • radialUnitDir x := by
  have hgrad : HasGradientAt (radialScalarField f) (deriv f ‖x‖ • radialUnitDir x) x := by
    change HasFDerivAt (radialScalarField f)
      (InnerProductSpace.toDual ℝ (EuclideanSpace ℝ (Fin n)) (deriv f ‖x‖ • radialUnitDir x)) x
    convert hasFDerivAt_radialScalarField hx hf.hasDerivAt using 1
    ext v
    simp [InnerProductSpace.toDual_apply_apply, innerSL_apply_apply, smul_eq_mul]
  exact hgrad.gradient

/-- Convective derivative of a radial velocity field along itself at $\mathbf{x} \ne 0$. -/
theorem convectiveDerivVec_radial_self {n : ℕ} {u : ℝ → ℝ → ℝ} {t : ℝ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ ‖x‖) t)
    (hur : DifferentiableAt ℝ (u t) ‖x‖) :
    convectiveDerivVec (fun τ y ↦ radialVectorField (u τ) y)
      (fun τ y ↦ radialVectorField (u τ) y) t x =
      (deriv (fun τ ↦ u τ ‖x‖) t + u t ‖x‖ * deriv (u t) ‖x‖) • radialUnitDir x := by
  rw [convectiveDerivVec_def]
  have hderiv_t : HasDerivAt (fun τ ↦ radialVectorField (u τ) x)
      (deriv (fun τ ↦ u τ ‖x‖) t • radialUnitDir x) t := by
    simpa [radialVectorField_def] using hut.hasDerivAt.smul_const (radialUnitDir x)
  rw [hderiv_t.deriv, fderiv_radialVectorField_apply hx hur.hasDerivAt]
  simp only [radialVectorField_def, real_inner_smul_right, inner_self_radialUnitDir hx, mul_one,
    smul_smul, ← add_smul]
  congr 1
  ring

end Operators

/-! ### Multi-dimensional non-conservative Euler system and thermodynamics -/

section MultiDEuler

/-- Non-conservative multi-dimensional compressible Euler system at $(t, \mathbf{x})$ for
density $\rho$, velocity $\mathbf{u}$, pressure $p$,
and specific internal energy $\varepsilon$. -/
def IsMultiDEulerNonCons {n : ℕ}
    (ρ p ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) : Prop :=
  convectiveDerivScalar u ρ t x + ρ t x * spatialDiv (u t) x = 0 ∧
    convectiveDerivVec u u t x + (ρ t x)⁻¹ • gradient (p t) x = 0 ∧
    convectiveDerivScalar u ε t x + (p t x / ρ t x) * spatialDiv (u t) x = 0

@[simp]
theorem isMultiDEulerNonCons_iff {n : ℕ}
    (ρ p ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ)
    (u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n))
    (t : ℝ) (x : EuclideanSpace ℝ (Fin n)) :
    IsMultiDEulerNonCons ρ p ε u t x ↔
      convectiveDerivScalar u ρ t x + ρ t x * spatialDiv (u t) x = 0 ∧
        convectiveDerivVec u u t x + (ρ t x)⁻¹ • gradient (p t) x = 0 ∧
        convectiveDerivScalar u ε t x + (p t x / ρ t x) * spatialDiv (u t) x = 0 :=
  Iff.rfl

/-- Local sound speed $c = \sqrt{\gamma p / \rho}$ of a polytropic ideal gas. -/
def soundSpeed (γ ρ p : ℝ) : ℝ :=
  Real.sqrt (polytropicSoundSpeedSq γ ρ p)

theorem soundSpeed_def (γ ρ p : ℝ) :
    soundSpeed γ ρ p = Real.sqrt (polytropicSoundSpeedSq γ ρ p) := by rfl

/-- For an ideal gas $p = (\gamma - 1)\rho \varepsilon$ with $\rho \ne 0$, the local sound speed
satisfies $c = \sqrt{\gamma(\gamma - 1)\varepsilon}$. -/
theorem soundSpeed_polytropic {γ ρ ε : ℝ} (hρ : ρ ≠ 0) :
    soundSpeed γ ρ (polytropicPressure γ ρ ε) = Real.sqrt (γ * (γ - 1) * ε) := by
  rw [soundSpeed_def, sqrt_polytropicSoundSpeedSq_polytropicPressure hρ]

/-- For an ideal polytropic gas with $\varepsilon = c_v \theta$ and $\rho \ne 0$,
the local sound speed satisfies $c = \sqrt{\gamma(\gamma - 1) c_v \theta}$. -/
theorem soundSpeed_polytropic_temp {γ ρ c_v θ : ℝ} (hρ : ρ ≠ 0) :
    soundSpeed γ ρ (polytropicPressure γ ρ (c_v * θ)) =
      Real.sqrt (γ * (γ - 1) * (c_v * θ)) :=
  soundSpeed_polytropic hρ

/-- Equivalence of the non-conservative Euler system (`\label{mass}`–`\label{int_energy}`) with the
multi-dimensional conservative residuals (`\label{mass_cons}`–`\label{energy_cons}`) on smooth
positive-density regions. -/
theorem isMultiDEulerNonCons_iff_conservative {n : ℕ}
    {ρ p ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ_ne : ρ t x ≠ 0)
    (hpx : DifferentiableAt ℝ (p t) x) :
    IsMultiDEulerNonCons ρ p ε u t x ↔
      multiDMassResidual (ρ t x) (deriv (fun τ ↦ ρ τ x) t)
        (fun i ↦ (u t x).ofLp i)
        (fun i ↦ fderiv ℝ (ρ t) x (EuclideanSpace.single i 1))
        (fun i j ↦ (fderiv ℝ (u t) x (EuclideanSpace.single j 1)).ofLp i) = 0 ∧
      (∀ i : Fin n,
        multiDMomentumResidual (ρ t x) (deriv (fun τ ↦ ρ τ x) t)
          (fun j ↦ (u t x).ofLp j)
          (fun j ↦ (deriv (fun τ ↦ u τ x) t).ofLp j)
          (fun j ↦ fderiv ℝ (ρ t) x (EuclideanSpace.single j 1))
          (fun j ↦ fderiv ℝ (p t) x (EuclideanSpace.single j 1))
          (fun k j ↦ (fderiv ℝ (u t) x (EuclideanSpace.single j 1)).ofLp k) i = 0) ∧
      multiDEnergyResidual (ρ t x)
        (multiDSpecificTotalEnergy (ε t x) (fun i ↦ (u t x).ofLp i))
        (p t x) (deriv (fun τ ↦ ρ τ x) t)
        (deriv (fun τ ↦ ε τ x) t +
          ∑ i : Fin n, (u t x).ofLp i * (deriv (fun τ ↦ u τ x) t).ofLp i)
        (fun i ↦ (u t x).ofLp i)
        (fun i ↦ fderiv ℝ (ρ t) x (EuclideanSpace.single i 1))
        (fun i ↦ fderiv ℝ (ε t) x (EuclideanSpace.single i 1) +
          ∑ j : Fin n,
            (u t x).ofLp j * (fderiv ℝ (u t) x (EuclideanSpace.single i 1)).ofLp j)
        (fun i ↦ fderiv ℝ (p t) x (EuclideanSpace.single i 1))
        (fun i j ↦ (fderiv ℝ (u t) x (EuclideanSpace.single j 1)).ofLp i) = 0 := by
  set ρ0 := ρ t x
  set ρt := deriv (fun τ ↦ ρ τ x) t
  set p0 := p t x
  set ε0 := ε t x
  set εt := deriv (fun τ ↦ ε τ x) t
  set u0 : Fin n → ℝ := fun i ↦ (u t x).ofLp i
  set ut : Fin n → ℝ := fun i ↦ (deriv (fun τ ↦ u τ x) t).ofLp i
  set gρ : Fin n → ℝ := fun i ↦ fderiv ℝ (ρ t) x (EuclideanSpace.single i 1)
  set gp : Fin n → ℝ := fun i ↦ fderiv ℝ (p t) x (EuclideanSpace.single i 1)
  set gε : Fin n → ℝ := fun i ↦ fderiv ℝ (ε t) x (EuclideanSpace.single i 1)
  set du : Fin n → Fin n → ℝ := fun i j ↦ (fderiv ℝ (u t) x (EuclideanSpace.single j 1)).ofLp i
  set divU : ℝ := ∑ i : Fin n, du i i
  have hmass_eq :
      convectiveDerivScalar u ρ t x + ρ0 * spatialDiv (u t) x =
        multiDMassResidual ρ0 ρt u0 gρ du := by
    rw [convectiveDerivScalar_def, spatialDiv_def, multiDMassResidual_def,
      fderiv_scalar_eq_sum_partials, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
  have hmom_coord : ∀ i : Fin n,
      (convectiveDerivVec u u t x + ρ0⁻¹ • gradient (p t) x).ofLp i =
        ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i := by
    intro i
    rw [convectiveDerivVec_def]
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, gradient_coord_eq_partial hpx]
    rw [fderiv_vec_apply_coord]
  have hmom_rel : ∀ i : Fin n,
      multiDMomentumResidual ρ0 ρt u0 ut gρ gp du i =
        u0 i * multiDMassResidual ρ0 ρt u0 gρ du +
          ρ0 * (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i) := by
    intro i
    rw [multiDMomentumResidual_def, multiDMassResidual_def]
    have h1 : ρ0 * (ρ0⁻¹ * gp i) = gp i := by field_simp [hρ_ne]
    have hsum : (∑ j : Fin n,
        (gρ j * u0 i * u0 j + ρ0 * du i j * u0 j + ρ0 * u0 i * du j j)) =
        (∑ j : Fin n, u0 i * (u0 j * gρ j + ρ0 * du j j)) +
          ∑ j : Fin n, ρ0 * (du i j * u0 j) := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ ↦ by ring
    rw [hsum, ← Finset.mul_sum, ← Finset.mul_sum]
    calc (ρt * u0 i + ρ0 * ut i) +
          (u0 i * ∑ j : Fin n, (u0 j * gρ j + ρ0 * du j j) +
            ρ0 * ∑ j : Fin n, du i j * u0 j) + gp i
        = u0 i * (ρt + ∑ j : Fin n, (u0 j * gρ j + ρ0 * du j j)) +
            ρ0 * (ut i + ∑ j : Fin n, du i j * u0 j) + ρ0 * (ρ0⁻¹ * gp i) := by
          rw [h1]; ring
      _ = u0 i * (ρt + ∑ j : Fin n, (u0 j * gρ j + ρ0 * du j j)) +
            ρ0 * (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i) := by ring
  have hene_eq :
      convectiveDerivScalar u ε t x + (p0 / ρ0) * spatialDiv (u t) x =
        εt + (∑ i : Fin n, u0 i * gε i) + (p0 / ρ0) * divU := by
    rw [convectiveDerivScalar_def, spatialDiv_def, fderiv_scalar_eq_sum_partials]
  have hene_rel :
      multiDEnergyResidual ρ0 (multiDSpecificTotalEnergy ε0 u0) p0 ρt
        (εt + ∑ i : Fin n, u0 i * ut i) u0 gρ
        (fun i ↦ gε i + ∑ j : Fin n, u0 j * du j i) gp du =
        multiDSpecificTotalEnergy ε0 u0 * multiDMassResidual ρ0 ρt u0 gρ du +
        (∑ i : Fin n, ρ0 * u0 i * (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i)) +
        ρ0 * (εt + (∑ i : Fin n, u0 i * gε i) + (p0 / ρ0) * divU) := by
    rw [multiDEnergyResidual_def, multiDMassResidual_def, multiDSpecificTotalEnergy_def]
    set E0 := ε0 + (∑ i : Fin n, (u0 i) ^ 2) / 2
    have hgp : ∀ i : Fin n, ρ0 * u0 i * (ρ0⁻¹ * gp i) = gp i * u0 i := by
      intro i; field_simp [hρ_ne]
    have hpdiv : ρ0 * ((p0 / ρ0) * divU) = ∑ i : Fin n, p0 * du i i := by
      have : ρ0 * ((p0 / ρ0) * divU) = p0 * divU := by field_simp [hρ_ne]
      rw [this, Finset.mul_sum]
    have hswap : (∑ i : Fin n, ρ0 * (∑ j : Fin n, u0 j * du j i) * u0 i) =
        ∑ i : Fin n, ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j) := by
      calc (∑ i : Fin n, ρ0 * (∑ j : Fin n, u0 j * du j i) * u0 i)
          = ∑ i : Fin n, ∑ j : Fin n, ρ0 * u0 j * du j i * u0 i := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum, Finset.sum_mul]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
        _ = ∑ j : Fin n, ∑ i : Fin n, ρ0 * u0 j * du j i * u0 i := Finset.sum_comm
        _ = ∑ i : Fin n, ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j) := by
            refine Finset.sum_congr rfl fun i _ ↦ ?_
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun j _ ↦ by ring
    have hmain : (∑ i : Fin n, ((gρ i * E0 + ρ0 * (gε i + ∑ j : Fin n, u0 j * du j i) + gp i) *
          u0 i + (ρ0 * E0 + p0) * du i i)) =
        (∑ i : Fin n, E0 * (u0 i * gρ i + ρ0 * du i i)) +
        (∑ i : Fin n, ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j)) +
        (∑ i : Fin n, gp i * u0 i) +
        (∑ i : Fin n, ρ0 * (u0 i * gε i)) +
        (∑ i : Fin n, p0 * du i i) := by
      rw [← hswap]
      simp only [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ by ring
    have hmomsum : (∑ i : Fin n, ρ0 * u0 i * (ut i + (∑ j : Fin n, du i j * u0 j) +
          ρ0⁻¹ * gp i)) =
        (∑ i : Fin n, ρ0 * (u0 i * ut i)) +
        (∑ i : Fin n, ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j)) +
        (∑ i : Fin n, gp i * u0 i) := by
      calc (∑ i : Fin n, ρ0 * u0 i * (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i))
          = ∑ i : Fin n, (ρ0 * (u0 i * ut i) +
              ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j) + ρ0 * u0 i * (ρ0⁻¹ * gp i)) := by
            refine Finset.sum_congr rfl fun i _ ↦ by ring
        _ = ∑ i : Fin n, (ρ0 * (u0 i * ut i) +
              ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j) + gp i * u0 i) := by
            refine Finset.sum_congr rfl fun i _ ↦ by rw [hgp i]
        _ = (∑ i : Fin n, ρ0 * (u0 i * ut i)) +
              (∑ i : Fin n, ρ0 * u0 i * (∑ j : Fin n, du i j * u0 j)) +
              (∑ i : Fin n, gp i * u0 i) := by
            simp only [Finset.sum_add_distrib]
    rw [hmain, hmomsum, ← hpdiv]
    rw [← Finset.mul_sum (a := E0), ← Finset.mul_sum (a := ρ0), ← Finset.mul_sum (a := ρ0)]
    ring
  rw [isMultiDEulerNonCons_iff, hmass_eq, hene_eq]
  constructor
  · rintro ⟨hmass, hmom, hene⟩
    have hmom_i : ∀ i : Fin n, ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i = 0 := by
      intro i
      rw [← hmom_coord i, hmom]
      rfl
    refine ⟨hmass, fun i ↦ ?_, ?_⟩
    · rw [hmom_rel i, hmass, hmom_i i]; ring
    · rw [hene_rel, hmass, hene]
      have hzero : (∑ i : Fin n, ρ0 * u0 i *
          (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hmom_i i]; ring
      rw [hzero]; ring
  · rintro ⟨hmass, hmom, hene⟩
    have hmom_i : ∀ i : Fin n, ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i = 0 := by
      intro i
      have hi := hmom i
      rw [hmom_rel i, hmass, mul_zero, zero_add] at hi
      exact (mul_eq_zero.mp hi).resolve_left hρ_ne
    refine ⟨hmass, ?_, ?_⟩
    · ext i
      rw [hmom_coord i, hmom_i i]
      rfl
    · rw [hene_rel, hmass, mul_zero, zero_add] at hene
      have hzero : (∑ i : Fin n, ρ0 * u0 i *
          (ut i + (∑ j : Fin n, du i j * u0 j) + ρ0⁻¹ * gp i)) = 0 := by
        refine Finset.sum_eq_zero fun i _ ↦ ?_
        rw [hmom_i i]; ring
      rw [hzero, zero_add] at hene
      exact (mul_eq_zero.mp hene).resolve_left hρ_ne

/-- Chain rule for the convective derivative of a composite thermodynamic state function
$f(t, \mathbf{x}) = F(\alpha(t, \mathbf{x}), \beta(t, \mathbf{x}))$. -/
theorem convectiveDerivScalar_comp₂ {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {α β : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {F : ℝ × ℝ → ℝ} {F₁ F₂ : ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hF : HasFDerivAt F
      (F₁ • ContinuousLinearMap.fst ℝ ℝ ℝ + F₂ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (α t x, β t x))
    (hαt : DifferentiableAt ℝ (fun τ ↦ α τ x) t)
    (hβt : DifferentiableAt ℝ (fun τ ↦ β τ x) t)
    (hαx : DifferentiableAt ℝ (α t) x)
    (hβx : DifferentiableAt ℝ (β t) x) :
    convectiveDerivScalar u (fun τ y ↦ F (α τ y, β τ y)) t x =
      F₁ * convectiveDerivScalar u α t x + F₂ * convectiveDerivScalar u β t x := by
  rw [convectiveDerivScalar_def, convectiveDerivScalar_def, convectiveDerivScalar_def]
  have hpair_t : HasDerivAt (fun τ ↦ (α τ x, β τ x))
      (deriv (fun τ ↦ α τ x) t, deriv (fun τ ↦ β τ x) t) t :=
    hαt.hasDerivAt.prodMk hβt.hasDerivAt
  have hdt := hF.comp_hasDerivAt t hpair_t
  have hpair_x := hαx.hasFDerivAt.prodMk hβx.hasFDerivAt
  have hdx := hF.comp x hpair_x
  change deriv (F ∘ fun τ ↦ (α τ x, β τ x)) t +
    fderiv ℝ (F ∘ fun y ↦ (α t y, β t y)) x (u t x) = _
  rw [hdt.deriv, hdx.fderiv]
  simp only [ContinuousLinearMap.comp_apply, add_apply, smul_apply,
    ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', ContinuousLinearMap.prod_apply,
    smul_eq_mul]
  ring

/-- Entropy transport equation $\frac{DS}{Dt} = 0$ derived from the Gibbs
relation $\varepsilon_\rho = p/\rho^2$, $\varepsilon_S = \theta > 0$ together with
mass conservation and internal energy conservation. -/
theorem convectiveDerivScalar_entropy_eq_zero {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ p S : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {εHat : ℝ × ℝ → ℝ} {θ : ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ_ne : ρ t x ≠ 0) (hθ_ne : θ ≠ 0)
    (hGibbs : HasFDerivAt εHat
      ((p t x / (ρ t x) ^ 2) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        θ • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t x, S t x))
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t)
    (hSt : DifferentiableAt ℝ (fun τ ↦ S τ x) t)
    (hρx : DifferentiableAt ℝ (ρ t) x)
    (hSx : DifferentiableAt ℝ (S t) x)
    (hmass : convectiveDerivScalar u ρ t x + ρ t x * spatialDiv (u t) x = 0)
    (hint : convectiveDerivScalar u (fun τ y ↦ εHat (ρ τ y, S τ y)) t x +
      (p t x / ρ t x) * spatialDiv (u t) x = 0) :
    convectiveDerivScalar u S t x = 0 := by
  rw [convectiveDerivScalar_comp₂ hGibbs hρt hSt hρx hSx] at hint
  have hDρ : convectiveDerivScalar u ρ t x = -(ρ t x * spatialDiv (u t) x) :=
    eq_neg_of_add_eq_zero_left hmass
  rw [hDρ] at hint
  have hcancel : p t x / (ρ t x) ^ 2 * -(ρ t x * spatialDiv (u t) x) +
      p t x / ρ t x * spatialDiv (u t) x = 0 := by
    field_simp [hρ_ne]; ring
  have hθS : θ * convectiveDerivScalar u S t x = 0 := by
    linarith [hcancel, hint]
  exact (mul_eq_zero.mp hθS).resolve_left hθ_ne

/-- General pressure transport equation: when $p = \hat{p}(\rho, \varepsilon)$,
mass and internal-energy conservation imply
$\frac{Dp}{Dt} + (\rho p_\rho + \frac{p}{\rho} p_\varepsilon)\,\mathrm{div}_{\mathbf{x}} \mathbf{u}
= 0$. -/
theorem convectiveDerivScalar_pressure_eq {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ}
    {pHat : ℝ × ℝ → ℝ} {pρ pε : ℝ} {t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hp : HasFDerivAt pHat
      (pρ • ContinuousLinearMap.fst ℝ ℝ ℝ + pε • ContinuousLinearMap.snd ℝ ℝ ℝ)
      (ρ t x, ε t x))
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t)
    (hεt : DifferentiableAt ℝ (fun τ ↦ ε τ x) t)
    (hρx : DifferentiableAt ℝ (ρ t) x)
    (hεx : DifferentiableAt ℝ (ε t) x)
    (hmass : convectiveDerivScalar u ρ t x + ρ t x * spatialDiv (u t) x = 0)
    (hint : convectiveDerivScalar u ε t x +
      (pHat (ρ t x, ε t x) / ρ t x) * spatialDiv (u t) x = 0) :
    convectiveDerivScalar u (fun τ y ↦ pHat (ρ τ y, ε τ y)) t x +
      (ρ t x * pρ + (pHat (ρ t x, ε t x) / ρ t x) * pε) * spatialDiv (u t) x = 0 := by
  rw [convectiveDerivScalar_comp₂ hp hρt hεt hρx hεx]
  have hDρ : convectiveDerivScalar u ρ t x = -(ρ t x * spatialDiv (u t) x) :=
    eq_neg_of_add_eq_zero_left hmass
  have hDε : convectiveDerivScalar u ε t x =
      -((pHat (ρ t x, ε t x) / ρ t x) * spatialDiv (u t) x) :=
    eq_neg_of_add_eq_zero_left hint
  rw [hDρ, hDε]
  ring

/-- Ideal-gas internal energy equation obtained by substituting
$p = (\gamma - 1)\rho \varepsilon$ into `\label{int_energy}`. -/
theorem idealGas_intEnergy_eq {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ_ne : ρ t x ≠ 0) :
    convectiveDerivScalar u ε t x +
        (polytropicPressure γ (ρ t x) (ε t x) / ρ t x) * spatialDiv (u t) x = 0 ↔
      convectiveDerivScalar u ε t x + (γ - 1) * ε t x * spatialDiv (u t) x = 0 := by
  rw [polytropicPressure_def]
  have h : (γ - 1) * ρ t x * ε t x / ρ t x = (γ - 1) * ε t x := by field_simp [hρ_ne]
  rw [h]

/-- Ideal-gas pressure equation: for $p = (\gamma - 1)\rho \varepsilon$,
mass and internal-energy conservation imply $\frac{Dp}{Dt} + \gamma p\,\mathrm{div}\,\mathbf{u}
= 0$. -/
theorem idealGas_pressure_eq {n : ℕ}
    {u : ℝ → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n)}
    {ρ ε : ℝ → EuclideanSpace ℝ (Fin n) → ℝ} {γ t : ℝ} {x : EuclideanSpace ℝ (Fin n)}
    (hρ_ne : ρ t x ≠ 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ x) t)
    (hεt : DifferentiableAt ℝ (fun τ ↦ ε τ x) t)
    (hρx : DifferentiableAt ℝ (ρ t) x)
    (hεx : DifferentiableAt ℝ (ε t) x)
    (hmass : convectiveDerivScalar u ρ t x + ρ t x * spatialDiv (u t) x = 0)
    (hint : convectiveDerivScalar u ε t x + (γ - 1) * ε t x * spatialDiv (u t) x = 0) :
    convectiveDerivScalar u (fun τ y ↦ polytropicPressure γ (ρ τ y) (ε τ y)) t x +
      γ * polytropicPressure γ (ρ t x) (ε t x) * spatialDiv (u t) x = 0 := by
  let pHat : ℝ × ℝ → ℝ := fun q ↦ polytropicPressure γ q.1 q.2
  have hp : HasFDerivAt pHat
      (((γ - 1) * ε t x) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        ((γ - 1) * ρ t x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (ρ t x, ε t x) := by
    have hmul : HasFDerivAt (fun q : ℝ × ℝ ↦ q.1 * q.2)
        (ε t x • ContinuousLinearMap.fst ℝ ℝ ℝ + ρ t x • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ρ t x, ε t x) := by
      have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := (ρ t x, ε t x))).mul
        (hasFDerivAt_snd (𝕜 := ℝ) (p := (ρ t x, ε t x)))
      convert h using 1
      ext <;> simp [smul_eq_mul]
    have hscaled := hmul.const_mul (γ - 1)
    have hfun : (fun q : ℝ × ℝ ↦ (γ - 1) * (q.1 * q.2)) = pHat := by
      ext q; simp [pHat, polytropicPressure_def, mul_assoc]
    rw [hfun] at hscaled
    convert hscaled using 1
    ext <;> simp [smul_eq_mul]
  have hint' : convectiveDerivScalar u ε t x +
      (pHat (ρ t x, ε t x) / ρ t x) * spatialDiv (u t) x = 0 :=
    (idealGas_intEnergy_eq hρ_ne).mpr hint
  have hpeq := convectiveDerivScalar_pressure_eq hp hρt hεt hρx hεx hmass hint'
  have hcoeff : ρ t x * ((γ - 1) * ε t x) + pHat (ρ t x, ε t x) / ρ t x * ((γ - 1) * ρ t x) =
      γ * polytropicPressure γ (ρ t x) (ε t x) := by
    simp only [pHat, polytropicPressure_def]
    field_simp [hρ_ne]
    ring
  simpa [pHat, hcoeff] using hpeq

end MultiDEuler

/-! ### Radial Euler flows in Eulerian frame (Subsection 2.1) -/

section RadialEuler

/-- Radial mass conservation equation:
$\rho_t + u \rho_r + \rho (u_r + \frac{(n - 1) u}{r}) = 0$. -/
def radialMassEq (n : ℕ) (ρ u : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
    ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0

@[simp]
theorem radialMassEq_iff (n : ℕ) (ρ u : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialMassEq n ρ u t r ↔
      deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
        ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0 :=
  Iff.rfl

/-- Radial momentum equation:
$u_t + u u_r + \frac{1}{\rho} p_r = 0$. -/
def radialMomEq (ρ u p : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (fun τ ↦ u τ r) t + u t r * deriv (u t) r + (ρ t r)⁻¹ * deriv (p t) r = 0

@[simp]
theorem radialMomEq_iff (ρ u p : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialMomEq ρ u p t r ↔
      deriv (fun τ ↦ u τ r) t + u t r * deriv (u t) r + (ρ t r)⁻¹ * deriv (p t) r = 0 :=
  Iff.rfl

/-- Radial entropy transport equation: $S_t + u S_r = 0$. -/
def radialEntropyEq (u S : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (fun τ ↦ S τ r) t + u t r * deriv (S t) r = 0

@[simp]
theorem radialEntropyEq_iff (u S : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialEntropyEq u S t r ↔ deriv (fun τ ↦ S τ r) t + u t r * deriv (S t) r = 0 :=
  Iff.rfl

/-- Radial ideal-gas internal energy equation:
$\varepsilon_t + u \varepsilon_r + (\gamma - 1)\varepsilon (u_r + \frac{(n - 1)u}{r}) = 0$. -/
def radialIntEnergyIdealEq (n : ℕ) (γ : ℝ) (u ε : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (fun τ ↦ ε τ r) t + u t r * deriv (ε t) r +
    (γ - 1) * ε t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0

@[simp]
theorem radialIntEnergyIdealEq_iff (n : ℕ) (γ : ℝ) (u ε : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialIntEnergyIdealEq n γ u ε t r ↔
      deriv (fun τ ↦ ε τ r) t + u t r * deriv (ε t) r +
        (γ - 1) * ε t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0 :=
  Iff.rfl

/-- Radial ideal-gas pressure equation:
$p_t + u p_r + \gamma p (u_r + \frac{(n - 1)u}{r}) = 0$. -/
def radialPressureIdealEq (n : ℕ) (γ : ℝ) (u p : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  deriv (fun τ ↦ p τ r) t + u t r * deriv (p t) r +
    γ * p t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0

@[simp]
theorem radialPressureIdealEq_iff (n : ℕ) (γ : ℝ) (u p : ℝ → ℝ → ℝ) (t r : ℝ) :
    radialPressureIdealEq n γ u p t r ↔
      deriv (fun τ ↦ p τ r) t + u t r * deriv (p t) r +
        γ * p t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) = 0 :=
  Iff.rfl

/-- Radial Euler flow for an ideal polytropic gas in Eulerian coordinates (Definition in Subsection
`\label{rad_flows}`): a solution $(\rho, u, p)$ to `\label{mass_rad}`, and
`\label{p_eqn_ideal_rad}` at $(t, r)$. -/
def IsRadialEulerFlow (n : ℕ) (γ : ℝ) (ρ u p : ℝ → ℝ → ℝ) (t r : ℝ) : Prop :=
  radialMassEq n ρ u t r ∧ radialMomEq ρ u p t r ∧ radialPressureIdealEq n γ u p t r

@[simp]
theorem isRadialEulerFlow_iff (n : ℕ) (γ : ℝ) (ρ u p : ℝ → ℝ → ℝ) (t r : ℝ) :
    IsRadialEulerFlow n γ ρ u p t r ↔
      radialMassEq n ρ u t r ∧ radialMomEq ρ u p t r ∧ radialPressureIdealEq n γ u p t r :=
  Iff.rfl

/-- Under the ideal-gas law $p = (\gamma - 1)\rho \varepsilon$ with $\gamma \ne 1$ and $\rho \ne 0$,
the radial pressure equation is equivalent to the radial internal energy
equation given mass conservation. -/
theorem radialPressureIdealEq_iff_intEnergy {n : ℕ} {γ t r : ℝ}
    {ρ u ε : ℝ → ℝ → ℝ} (hγ : γ ≠ 1) (hρ_ne : ρ t r ≠ 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ r) t)
    (hεt : DifferentiableAt ℝ (fun τ ↦ ε τ r) t)
    (hρr : DifferentiableAt ℝ (ρ t) r)
    (hεr : DifferentiableAt ℝ (ε t) r)
    (hmass : radialMassEq n ρ u t r) :
    radialPressureIdealEq n γ u (fun τ s ↦ polytropicPressure γ (ρ τ s) (ε τ s)) t r ↔
      radialIntEnergyIdealEq n γ u ε t r := by
  have hγ1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hpt : deriv (fun τ ↦ polytropicPressure γ (ρ τ r) (ε τ r)) t =
      (γ - 1) * (deriv (fun τ ↦ ρ τ r) t * ε t r + ρ t r * deriv (fun τ ↦ ε τ r) t) := by
    have h : HasDerivAt (fun τ ↦ polytropicPressure γ (ρ τ r) (ε τ r))
        ((γ - 1) * (deriv (fun τ ↦ ρ τ r) t * ε t r + ρ t r * deriv (fun τ ↦ ε τ r) t)) t := by
      have h0 := (hρt.hasDerivAt.mul hεt.hasDerivAt).const_mul (γ - 1)
      have hfun : (fun y ↦ (γ - 1) * ((fun τ ↦ ρ τ r) * fun τ ↦ ε τ r) y) =
          (fun τ ↦ polytropicPressure γ (ρ τ r) (ε τ r)) := by
        ext τ; simp [polytropicPressure_def, mul_assoc]
      rwa [hfun] at h0
    exact h.deriv
  have hpr : deriv (fun s ↦ polytropicPressure γ (ρ t s) (ε t s)) r =
      (γ - 1) * (deriv (ρ t) r * ε t r + ρ t r * deriv (ε t) r) := by
    have h : HasDerivAt (fun s ↦ polytropicPressure γ (ρ t s) (ε t s))
        ((γ - 1) * (deriv (ρ t) r * ε t r + ρ t r * deriv (ε t) r)) r := by
      have h0 := (hρr.hasDerivAt.mul hεr.hasDerivAt).const_mul (γ - 1)
      have hfun : (fun y ↦ (γ - 1) * (ρ t * ε t) y) =
          (fun s ↦ polytropicPressure γ (ρ t s) (ε t s)) := by
        ext s; simp [polytropicPressure_def, mul_assoc]
      rwa [hfun] at h0
    exact h.deriv
  rw [radialMassEq_iff] at hmass
  rw [radialPressureIdealEq_iff, radialIntEnergyIdealEq_iff, hpt, hpr, polytropicPressure_def]
  have hid : (γ - 1) * (deriv (fun τ ↦ ρ τ r) t * ε t r + ρ t r * deriv (fun τ ↦ ε τ r) t) +
      u t r * ((γ - 1) * (deriv (ρ t) r * ε t r + ρ t r * deriv (ε t) r)) +
      γ * ((γ - 1) * ρ t r * ε t r) * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) =
      (γ - 1) * ε t r * (deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
        ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) +
      (γ - 1) * ρ t r * (deriv (fun τ ↦ ε τ r) t + u t r * deriv (ε t) r +
        (γ - 1) * ε t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) := by
    ring
  rw [hid, hmass, mul_zero, zero_add]
  have hfac : (γ - 1) * ρ t r ≠ 0 := mul_ne_zero hγ1 hρ_ne
  exact ⟨fun h ↦ (mul_eq_zero.mp h).resolve_left hfac, fun h ↦ by rw [h, mul_zero]⟩

/-- Under positive density and pressure, the radial pressure equation
together with mass conservation is equivalent to the radial entropy transport
equation for the polytropic specific entropy $S = \log(p \rho^{-\gamma})$. -/
theorem radialPressureIdealEq_iff_entropy {n : ℕ} {γ t r : ℝ}
    {ρ u p : ℝ → ℝ → ℝ} (hρ_pos : 0 < ρ t r) (hp_pos : 0 < p t r)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ r) t)
    (hpt : DifferentiableAt ℝ (fun τ ↦ p τ r) t)
    (hρr : DifferentiableAt ℝ (ρ t) r)
    (hpr : DifferentiableAt ℝ (p t) r)
    (hmass : radialMassEq n ρ u t r) :
    radialPressureIdealEq n γ u p t r ↔
      radialEntropyEq u (fun τ s ↦ Real.log (p τ s) - γ * Real.log (ρ τ s)) t r := by
  have hρ_ne : ρ t r ≠ 0 := hρ_pos.ne'
  have hp_ne : p t r ≠ 0 := hp_pos.ne'
  have hSt : deriv (fun τ ↦ Real.log (p τ r) - γ * Real.log (ρ τ r)) t =
      deriv (fun τ ↦ p τ r) t / p t r - γ * (deriv (fun τ ↦ ρ τ r) t / ρ t r) := by
    exact ((hpt.hasDerivAt.log hp_ne).sub ((hρt.hasDerivAt.log hρ_ne).const_mul γ)).deriv
  have hSr : deriv (fun s ↦ Real.log (p t s) - γ * Real.log (ρ t s)) r =
      deriv (p t) r / p t r - γ * (deriv (ρ t) r / ρ t r) := by
    exact ((hpr.hasDerivAt.log hp_ne).sub ((hρr.hasDerivAt.log hρ_ne).const_mul γ)).deriv
  rw [radialMassEq_iff] at hmass
  rw [radialPressureIdealEq_iff, radialEntropyEq_iff, hSt, hSr]
  have hid : (deriv (fun τ ↦ p τ r) t / p t r - γ * (deriv (fun τ ↦ ρ τ r) t / ρ t r)) +
      u t r * (deriv (p t) r / p t r - γ * (deriv (ρ t) r / ρ t r)) =
      (deriv (fun τ ↦ p τ r) t + u t r * deriv (p t) r +
        γ * p t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) / p t r -
      γ * (deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
        ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) / ρ t r := by
    field_simp [hρ_ne, hp_ne]
    ring
  rw [hid, hmass, mul_zero, zero_div, sub_zero, div_eq_zero_iff]
  exact ⟨fun h ↦ Or.inl h, fun h ↦ h.resolve_right hp_ne⟩

/-- Exact equivalence between the multi-dimensional non-conservative Euler equations on
`EuclideanSpace ℝ (Fin n)` for radial fields and the radial Euler flow equations at
$r = \|\mathbf{x}\| > 0$ (Subsection `\label{rad_flows}`). -/
theorem isRadialEulerFlow_iff_multiD {n : ℕ} {γ t : ℝ}
    {ρ u ε : ℝ → ℝ → ℝ} {x : EuclideanSpace ℝ (Fin n)} (hx : x ≠ 0)
    (hγ : γ ≠ 1) (hρ_ne : ρ t ‖x‖ ≠ 0)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ ‖x‖) t)
    (hρr : DifferentiableAt ℝ (ρ t) ‖x‖)
    (hut : DifferentiableAt ℝ (fun τ ↦ u τ ‖x‖) t)
    (hur : DifferentiableAt ℝ (u t) ‖x‖)
    (hεt : DifferentiableAt ℝ (fun τ ↦ ε τ ‖x‖) t)
    (hεr : DifferentiableAt ℝ (ε t) ‖x‖) :
    IsRadialEulerFlow n γ ρ u (fun τ s ↦ polytropicPressure γ (ρ τ s) (ε τ s)) t ‖x‖ ↔
      IsMultiDEulerNonCons
        (fun τ y ↦ radialScalarField (ρ τ) y)
        (fun τ y ↦ radialScalarField (fun s ↦ polytropicPressure γ (ρ τ s) (ε τ s)) y)
        (fun τ y ↦ radialScalarField (ε τ) y)
        (fun τ y ↦ radialVectorField (u τ) y) t x := by
  have hpr : DifferentiableAt ℝ (fun s ↦ polytropicPressure γ (ρ t s) (ε t s)) ‖x‖ := by
    have h := (hρr.mul hεr).const_mul (γ - 1)
    have hfun : (fun y ↦ (γ - 1) * (ρ t * ε t) y) =
        (fun s ↦ polytropicPressure γ (ρ t s) (ε t s)) := by
      ext s; simp [polytropicPressure_def, mul_assoc]
    rwa [hfun] at h
  have hω_ne : radialUnitDir x ≠ 0 := by
    intro h0
    have h1 := norm_radialUnitDir hx
    rw [h0, norm_zero] at h1
    norm_num at h1
  rw [isRadialEulerFlow_iff, isMultiDEulerNonCons_iff,
    convectiveDerivScalar_radial hx hρr, convectiveDerivScalar_radial hx hεr,
    spatialDiv_radial hx hur, convectiveDerivVec_radial_self hx hut hur,
    gradient_radialScalarField hx hpr]
  simp only [radialScalarField_def, smul_smul, ← add_smul, smul_eq_zero]
  have hmass_iff : radialMassEq n ρ u t ‖x‖ ↔
      deriv (fun τ ↦ ρ τ ‖x‖) t + u t ‖x‖ * deriv (ρ t) ‖x‖ +
        ρ t ‖x‖ * (deriv (u t) ‖x‖ + ((n : ℝ) - 1) * u t ‖x‖ / ‖x‖) = 0 := Iff.rfl
  have hmom_iff : radialMomEq ρ u (fun τ s ↦ polytropicPressure γ (ρ τ s) (ε τ s)) t ‖x‖ ↔
      deriv (fun τ ↦ u τ ‖x‖) t + u t ‖x‖ * deriv (u t) ‖x‖ +
        (ρ t ‖x‖)⁻¹ * deriv (fun s ↦ polytropicPressure γ (ρ t s) (ε t s)) ‖x‖ = 0 ∨
      radialUnitDir x = 0 := by
    rw [radialMomEq_iff]
    exact ⟨Or.inl, fun h ↦ h.resolve_right hω_ne⟩
  have hint_iff : radialIntEnergyIdealEq n γ u ε t ‖x‖ ↔
      deriv (fun τ ↦ ε τ ‖x‖) t + u t ‖x‖ * deriv (ε t) ‖x‖ +
        polytropicPressure γ (ρ t ‖x‖) (ε t ‖x‖) / ρ t ‖x‖ *
          (deriv (u t) ‖x‖ + ((n : ℝ) - 1) * u t ‖x‖ / ‖x‖) = 0 := by
    rw [radialIntEnergyIdealEq_iff, polytropicPressure_def]
    have h : (γ - 1) * ρ t ‖x‖ * ε t ‖x‖ / ρ t ‖x‖ = (γ - 1) * ε t ‖x‖ := by field_simp [hρ_ne]
    rw [h]
  constructor
  · rintro ⟨hmass, hmom, hpres⟩
    have hint := (radialPressureIdealEq_iff_intEnergy hγ hρ_ne hρt hεt hρr hεr hmass).mp hpres
    exact ⟨hmass_iff.mp hmass, hmom_iff.mp hmom, hint_iff.mp hint⟩
  · rintro ⟨hmass, hmom, hint⟩
    have hmass' := hmass_iff.mpr hmass
    have hpres := (radialPressureIdealEq_iff_intEnergy hγ hρ_ne hρt hεt hρr hεr hmass').mpr
      (hint_iff.mpr hint)
    exact ⟨hmass', hmom_iff.mpr hmom, hpres⟩

/-- Exact equivalence between `IsRadialEulerFlow` (in $(\rho, u, p)$ variables) and the canonical
`CompressibleEuler.IsRadialEulerSolution` (in $(\rho, u, c)$ variables with $m = n - 1$) when
$c(t, r) = \sqrt{\gamma p(t, r) / \rho(t, r)} > 0$. -/
theorem isRadialEulerFlow_iff_isRadialEulerSolution {n : ℕ} {γ t r : ℝ}
    {ρ u p : ℝ → ℝ → ℝ} (hγ_pos : 0 < γ) (hρ_pos : 0 < ρ t r) (hp_pos : 0 < p t r)
    (hρt : DifferentiableAt ℝ (fun τ ↦ ρ τ r) t)
    (hρr : DifferentiableAt ℝ (ρ t) r)
    (hpt : DifferentiableAt ℝ (fun τ ↦ p τ r) t)
    (hpr : DifferentiableAt ℝ (p t) r) :
    IsRadialEulerFlow n γ ρ u p t r ↔
      IsRadialEulerSolution ((n : ℝ) - 1) γ r (ρ t r) (u t r) (soundSpeed γ (ρ t r) (p t r))
        (deriv (fun τ ↦ ρ τ r) t) (deriv (ρ t) r)
        (deriv (fun τ ↦ u τ r) t) (deriv (u t) r)
        (deriv (fun τ ↦ soundSpeed γ (ρ τ r) (p τ r)) t)
        (deriv (fun s ↦ soundSpeed γ (ρ t s) (p t s)) r) := by
  have hγ_ne : γ ≠ 0 := hγ_pos.ne'
  have hρ_ne : ρ t r ≠ 0 := hρ_pos.ne'
  have hc2_pos : 0 < polytropicSoundSpeedSq γ (ρ t r) (p t r) := by
    rw [polytropicSoundSpeedSq_def]; positivity
  set c0 := soundSpeed γ (ρ t r) (p t r)
  have hc0_pos : 0 < c0 := Real.sqrt_pos.mpr hc2_pos
  have hc0_ne : c0 ≠ 0 := hc0_pos.ne'
  have hc0_sq : c0 ^ 2 = γ * p t r / ρ t r := by
    simp only [c0, soundSpeed_def, polytropicSoundSpeedSq_def]
    exact Real.sq_sqrt (by positivity)
  have hc2_ne : γ * p t r / ρ t r ≠ 0 := by
    simpa [polytropicSoundSpeedSq_def] using hc2_pos.ne'
  have hct : deriv (fun τ ↦ soundSpeed γ (ρ τ r) (p τ r)) t =
      (γ * deriv (fun τ ↦ p τ r) t * ρ t r - γ * p t r * deriv (fun τ ↦ ρ τ r) t) /
        (2 * c0 * (ρ t r) ^ 2) := by
    have hq : HasDerivAt (fun τ ↦ γ * p τ r / ρ τ r)
        ((γ * deriv (fun τ ↦ p τ r) t * ρ t r - γ * p t r * deriv (fun τ ↦ ρ τ r) t) /
          (ρ t r) ^ 2) t :=
      (hpt.hasDerivAt.const_mul γ).div hρt.hasDerivAt hρ_ne
    have hsqrt := (Real.hasDerivAt_sqrt hc2_ne).comp t hq
    have hfun : (Real.sqrt ∘ fun τ ↦ γ * p τ r / ρ τ r) =
        (fun τ ↦ soundSpeed γ (ρ τ r) (p τ r)) := by
      ext τ; simp [soundSpeed_def, polytropicSoundSpeedSq_def]
    rw [hfun] at hsqrt
    rw [hsqrt.deriv]
    have hc0_eq : Real.sqrt (γ * p t r / ρ t r) = c0 := by
      simp [c0, soundSpeed_def, polytropicSoundSpeedSq_def]
    rw [hc0_eq]
    field_simp [hρ_ne, hc0_ne]
  have hcr : deriv (fun s ↦ soundSpeed γ (ρ t s) (p t s)) r =
      (γ * deriv (p t) r * ρ t r - γ * p t r * deriv (ρ t) r) / (2 * c0 * (ρ t r) ^ 2) := by
    have hq : HasDerivAt (fun s ↦ γ * p t s / ρ t s)
        ((γ * deriv (p t) r * ρ t r - γ * p t r * deriv (ρ t) r) / (ρ t r) ^ 2) r :=
      (hpr.hasDerivAt.const_mul γ).div hρr.hasDerivAt hρ_ne
    have hsqrt := (Real.hasDerivAt_sqrt hc2_ne).comp r hq
    have hfun : (Real.sqrt ∘ fun s ↦ γ * p t s / ρ t s) =
        (fun s ↦ soundSpeed γ (ρ t s) (p t s)) := by
      ext s; simp [soundSpeed_def, polytropicSoundSpeedSq_def]
    rw [hfun] at hsqrt
    rw [hsqrt.deriv]
    have hc0_eq : Real.sqrt (γ * p t r / ρ t r) = c0 := by
      simp [c0, soundSpeed_def, polytropicSoundSpeedSq_def]
    rw [hc0_eq]
    field_simp [hρ_ne, hc0_ne]
  rw [isRadialEulerFlow_iff, isRadialEulerSolution_iff, radialMassEq_iff, radialMomEq_iff,
    radialPressureIdealEq_iff, radialMassResidual_def, radialMomentumResidual_def,
    radialSoundSpeedResidual_def, hct, hcr]
  have hmass_eq : deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
        ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r) =
      deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
        ρ t r * (deriv (u t) r + ((n : ℝ) - 1) / r * u t r) := by ring
  have hmom_eq : (deriv (ρ t) r * c0 ^ 2 +
      2 * ρ t r * c0 * ((γ * deriv (p t) r * ρ t r - γ * p t r * deriv (ρ t) r) /
        (2 * c0 * (ρ t r) ^ 2))) / (γ * ρ t r) = (ρ t r)⁻¹ * deriv (p t) r := by
    rw [hc0_sq]
    field_simp [hγ_ne, hρ_ne, hc0_ne]
    ring
  have hsnd_eq :
      (γ * deriv (fun τ ↦ p τ r) t * ρ t r - γ * p t r * deriv (fun τ ↦ ρ τ r) t) /
          (2 * c0 * (ρ t r) ^ 2) +
        u t r * ((γ * deriv (p t) r * ρ t r - γ * p t r * deriv (ρ t) r) /
          (2 * c0 * (ρ t r) ^ 2)) +
        (γ - 1) / 2 * c0 * (deriv (u t) r + ((n : ℝ) - 1) / r * u t r) =
      γ / (2 * c0 * ρ t r) *
        (deriv (fun τ ↦ p τ r) t + u t r * deriv (p t) r +
          γ * p t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) -
      γ * p t r / (2 * c0 * (ρ t r) ^ 2) *
        (deriv (fun τ ↦ ρ τ r) t + u t r * deriv (ρ t) r +
          ρ t r * (deriv (u t) r + ((n : ℝ) - 1) * u t r / r)) := by
    have hmul : (γ - 1) / 2 * c0 = (γ - 1) * c0 ^ 2 / (2 * c0) := by
      field_simp [hc0_ne]
    rw [hmul, hc0_sq]
    field_simp [hγ_ne, hρ_ne, hc0_ne]
    ring
  rw [hmass_eq, hmom_eq, hsnd_eq]
  have hfac : γ / (2 * c0 * ρ t r) ≠ 0 := by positivity
  constructor
  · rintro ⟨hmass, hmom, hpres⟩
    refine ⟨hmass, hmom, ?_⟩
    rw [← hmass_eq] at hmass
    rw [hmass, hpres]; ring
  · rintro ⟨hmass, hmom, hsnd⟩
    refine ⟨hmass, hmom, ?_⟩
    rw [← hmass_eq] at hmass
    rw [hmass, mul_zero, sub_zero] at hsnd
    exact (mul_eq_zero.mp hsnd).resolve_left hfac

/-- Non-vacuity witness: the quiescent uniform ideal gas state $(\rho, u, p) = (1, 0, 1)$ is a
radial Euler flow for every dimension $n$, adiabatic index $\gamma$, time $t$, and radius $r$. -/
theorem exists_isRadialEulerFlow_quiescent (n : ℕ) (γ t r : ℝ) :
    IsRadialEulerFlow n γ (fun _ _ ↦ 1) (fun _ _ ↦ 0) (fun _ _ ↦ 1) t r := by
  rw [isRadialEulerFlow_iff, radialMassEq_iff, radialMomEq_iff, radialPressureIdealEq_iff]
  simp

end RadialEuler

end Papers.arxiv_2604_22073
