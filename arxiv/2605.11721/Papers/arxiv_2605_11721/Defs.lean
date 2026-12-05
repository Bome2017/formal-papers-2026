module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Koya Sakakibara, "A stabilized dual-SAV
   parametric finite element framework for constrained planar geometric flows with mesh
   regularization", arXiv:2605.11721, https://arxiv.org/abs/2605.11721v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Geometry.Euclidean.PlanarCurve
public import Mathlib.LinearAlgebra.BilinearForm.Properties
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.Instances.AddCircle.Defs

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Planar Dual-Energy Curve Kinematics, Energies, Form Positivity, and SAV Functionals

Core geometric kinematics, energy functionals, subspace-relative bilinear-form positivity
predicates, and scalar auxiliary variable (SAV) definitions for constrained planar geometric flows
(`arXiv:2605.11721v1`, Sections 2.1, 2.2, and 3.1):

* `1`-periodic closed regular planar curves lifted from $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$
  (`AddCircle (1 : ℝ)`), arc-length speed $|\partial_\rho \bm{\gamma}|$, arc-length derivative
  $\partial_s$, Frenet--Serret relations $\partial_s \bm{\tau} = \kappa \bm{\nu}$ and
  $\partial_s \bm{\nu} = -\kappa \bm{\tau}$, and unique normal-tangential velocity decomposition
  $\partial_t \bm{\gamma} = V_\nu \bm{\nu} + V_\tau \bm{\tau}$.
* Curve integrals $\int_{\bm{\gamma}} u\,\mathrm{d}s$, the $L^2(\bm{\gamma})$ inner product, the
  zero-mean velocity condition $\mathbb{V}_0(\bm{\gamma})$, perimeter energy $L(\bm{\gamma})$,
  weighted Dirichlet mesh regularization energy $E_{\mathrm{mesh}}(\bm{\gamma})$, Helfrich-type
  bending energy, and Helfrich normal driving force.
* Subspace-relative symmetry, positive semi-definiteness, and positive definiteness predicates for
  metric and stabilization bilinear forms (`IsSymmOn`, `IsPosSemidefOn`, `IsPosDefOn`).
* Independent scalar auxiliary functionals $S_{\mathrm{g}}(\bm{\gamma})$ and
  $S_{\mathrm{m}}(\bm{\gamma})$ (`savScalar`) and their positivity and chain-rule identities.

## Main declarations

* `Papers.arxiv_2605_11721.periodicLift`,
  `Papers.arxiv_2605_11721.IsClosedRegularCurve`,
  `Papers.arxiv_2605_11721.curveSpeed`,
  `Papers.arxiv_2605_11721.arcLengthDeriv`,
  `Papers.arxiv_2605_11721.arcLengthDeriv_planarUnitTangent`,
  `Papers.arxiv_2605_11721.arcLengthDeriv_planarUnitNormal`.
* `Papers.arxiv_2605_11721.normalVelocityComp`,
  `Papers.arxiv_2605_11721.tangentVelocityComp`,
  `Papers.arxiv_2605_11721.velocity_eq_normal_add_tangent`,
  `Papers.arxiv_2605_11721.velocity_decomp_unique`.
* `Papers.arxiv_2605_11721.curveIntegralDs`,
  `Papers.arxiv_2605_11721.curveL2Inner`,
  `Papers.arxiv_2605_11721.IsCurveZeroMean`,
  `Papers.arxiv_2605_11721.curveZeroMeanSubspace`,
  `Papers.arxiv_2605_11721.curveLength`,
  `Papers.arxiv_2605_11721.meshDirichletEnergy`,
  `Papers.arxiv_2605_11721.helfrichEnergy`,
  `Papers.arxiv_2605_11721.helfrichNormalForce`.
* `Papers.arxiv_2605_11721.IsSymmOn`,
  `Papers.arxiv_2605_11721.IsPosSemidefOn`,
  `Papers.arxiv_2605_11721.IsPosDefOn`,
  `Papers.arxiv_2605_11721.savScalar`,
  `Papers.arxiv_2605_11721.hasDerivAt_savScalar`.

## Source correspondence

* `2026_S_arXiv.tex` (`arXiv:2605.11721v1`):
  - Section 2.1 (`\label{sec:abstract_framework}`, lines 410--493): `periodicLift`,
    `IsClosedRegularCurve`, `curveSpeed`, `arcLengthDeriv`, `arcLengthDeriv_planarUnitTangent`,
    `arcLengthDeriv_planarUnitNormal`, `normalVelocityComp`, `tangentVelocityComp`,
    `velocity_eq_normal_add_tangent`, `IsCurveZeroMean`, `curveZeroMeanSubspace`.
  - Section 2.2 (`\label{subsec:abstract_components}`, lines 495--587): `curveLength`,
    `meshDirichletEnergy`, `IsSymmOn`, `IsPosSemidefOn`, `IsPosDefOn`.
  - Section 3.1 (`\label{subsec:independent_sav_variables}`, lines 766--838): `savScalar`,
    `savScalar_pos`, `sq_savScalar`, `hasDerivAt_savScalar`.
  - Section 7.5 (`\label{subsec:helfrich_test}`, lines 3403--3422): `helfrichEnergy`,
    `helfrichNormalForce`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2605_11721

open Filter Topology MeasureTheory
open scoped Real InnerProductSpace

/-! ### 1. Periodic Planar Curves, Frenet--Serret Relations, and Velocity Decomposition -/

section Kinematics

/-- Pullback of a map on the periodic reference circle $\mathbb{S}^1 = \mathbb{R}/\mathbb{Z}$
(`AddCircle (1 : ℝ)`) to a `1`-periodic map on `ℝ`. -/
def periodicLift {α : Type*} (f : AddCircle (1 : ℝ) → α) (ρ : ℝ) : α :=
  f ρ

theorem periodicLift_def {α : Type*} (f : AddCircle (1 : ℝ) → α) (ρ : ℝ) :
    periodicLift f ρ = f ρ := by rfl

@[simp]
theorem periodicLift_apply {α : Type*} (f : AddCircle (1 : ℝ) → α) (ρ : ℝ) :
    periodicLift f ρ = f ρ := by rfl

/-- Any function pulled back from `AddCircle (1 : ℝ)` is `1`-periodic on `ℝ`. -/
theorem periodic_periodicLift {α : Type*} (f : AddCircle (1 : ℝ) → α) :
    Function.Periodic (periodicLift f) 1 := by
  intro ρ
  simp

/-- Regularity predicate for a closed $C^1$ planar curve $\bm{\gamma} : \mathbb{R} \to \mathbb{R}^2$
of period `1` with nowhere-vanishing tangent vector $\partial_\rho \bm{\gamma}(\rho) \neq 0$. -/
def IsClosedRegularCurve (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  Function.Periodic γ 1 ∧ ContDiff ℝ 1 γ ∧ ∀ ρ : ℝ, deriv γ ρ ≠ 0

@[simp]
theorem isClosedRegularCurve_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} :
    IsClosedRegularCurve γ ↔
      Function.Periodic γ 1 ∧ ContDiff ℝ 1 γ ∧ ∀ ρ : ℝ, deriv γ ρ ≠ 0 := by rfl

theorem IsClosedRegularCurve.periodic {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) : Function.Periodic γ 1 := hγ.1

theorem IsClosedRegularCurve.contDiff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) : ContDiff ℝ 1 γ := hγ.2.1

theorem IsClosedRegularCurve.deriv_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (ρ : ℝ) : deriv γ ρ ≠ 0 := hγ.2.2 ρ

/-- Parametric speed $|\partial_\rho \bm{\gamma}(\rho)|$ of a planar curve $\bm{\gamma}$ at
reference parameter $\rho$. -/
noncomputable def curveSpeed (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  ‖deriv γ ρ‖

theorem curveSpeed_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    curveSpeed γ ρ = ‖deriv γ ρ‖ := by rfl

@[simp]
theorem curveSpeed_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    0 ≤ curveSpeed γ ρ :=
  norm_nonneg _

/-- Positive speed $|\partial_\rho \bm{\gamma}(\rho)| > 0$ along a closed regular planar curve. -/
theorem IsClosedRegularCurve.curveSpeed_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (ρ : ℝ) :
    0 < curveSpeed γ ρ :=
  norm_pos_iff.mpr (hγ.2.2 ρ)

theorem IsClosedRegularCurve.curveSpeed_ne_zero {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (ρ : ℝ) :
    curveSpeed γ ρ ≠ 0 :=
  (hγ.curveSpeed_pos ρ).ne'

/-- Continuity of $|\partial_\rho \bm{\gamma}|$ for a closed regular $C^1$ planar curve. -/
theorem IsClosedRegularCurve.continuous_curveSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) :
    Continuous (curveSpeed γ) :=
  continuous_norm.comp (hγ.2.1.continuous_deriv le_rfl)

/-- Periodicity of $\partial_\rho \bm{\gamma}$ for a `1`-periodic curve. -/
theorem periodic_deriv_of_periodic {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → E} (hper : Function.Periodic γ 1) :
    Function.Periodic (deriv γ) 1 := by
  intro ρ
  have hshift : (fun s : ℝ ↦ γ (s + 1)) = γ := funext fun s ↦ hper s
  have hd : deriv (fun s : ℝ ↦ γ (s + 1)) ρ = deriv γ (ρ + 1) := by
    simpa using deriv_comp_add_const γ 1 ρ
  rw [← hd, hshift]

/-- Periodicity of $|\partial_\rho \bm{\gamma}|$ for a `1`-periodic planar curve. -/
theorem periodic_curveSpeed {γ : ℝ → EuclideanSpace ℝ (Fin 2)} (hper : Function.Periodic γ 1) :
    Function.Periodic (curveSpeed γ) 1 := by
  intro ρ
  simp [curveSpeed_def, periodic_deriv_of_periodic hper ρ]

/-- Arc-length derivative $\partial_s u(\rho) = |\partial_\rho \bm{\gamma}(\rho)|^{-1}
\partial_\rho u(\rho)$ of a vector- or scalar-valued field $u$ along a planar curve
$\bm{\gamma}$. -/
noncomputable def arcLengthDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → E) (ρ : ℝ) : E :=
  (curveSpeed γ ρ)⁻¹ • deriv u ρ

theorem arcLengthDeriv_def {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → E) (ρ : ℝ) :
    arcLengthDeriv γ u ρ = (curveSpeed γ ρ)⁻¹ • deriv u ρ := by rfl

/-- Scalar arc-length derivative $\partial_s u(\rho) = \partial_\rho u(\rho) /
|\partial_\rho \bm{\gamma}(\rho)|$. -/
theorem arcLengthDeriv_real_eq (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ) (ρ : ℝ) :
    arcLengthDeriv γ u ρ = deriv u ρ / curveSpeed γ ρ := by
  rw [arcLengthDeriv_def, smul_eq_mul, div_eq_inv_mul]

/-- Periodicity of $\partial_s u$ when both $\bm{\gamma}$ and $u$ are `1`-periodic. -/
theorem periodic_arcLengthDeriv {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {u : ℝ → E}
    (hγ : Function.Periodic γ 1) (hu : Function.Periodic u 1) :
    Function.Periodic (arcLengthDeriv γ u) 1 := by
  intro ρ
  simp only [arcLengthDeriv_def, periodic_curveSpeed hγ ρ, periodic_deriv_of_periodic hu ρ]

/-- The arc-length derivative of $\bm{\gamma}$ itself is the unit tangent vector
$\bm{\tau} = \partial_s \bm{\gamma}$. -/
theorem arcLengthDeriv_self_eq_planarUnitTangent (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    arcLengthDeriv γ γ ρ = EuclideanGeometry.planarUnitTangent γ ρ := by
  rw [arcLengthDeriv_def, curveSpeed_def, EuclideanGeometry.planarUnitTangent_def]

/-- First planar Frenet--Serret equation in arc-length form:
$\partial_s \bm{\tau} = \kappa \bm{\nu}$. -/
theorem arcLengthDeriv_planarUnitTangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ ρ) (hreg : deriv γ ρ ≠ 0) :
    arcLengthDeriv γ (EuclideanGeometry.planarUnitTangent γ) ρ =
      EuclideanGeometry.planarSignedCurvature γ ρ • EuclideanGeometry.planarUnitNormal γ ρ := by
  have hs : ‖deriv γ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [arcLengthDeriv_def, curveSpeed_def,
    (EuclideanGeometry.hasDerivAt_planarUnitTangent hγ hreg).deriv, smul_smul]
  congr 1
  field_simp [hs]

/-- Second planar Frenet--Serret equation in arc-length form:
$\partial_s \bm{\nu} = -\kappa \bm{\tau}$. -/
theorem arcLengthDeriv_planarUnitNormal {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hγ : ContDiffAt ℝ 2 γ ρ) (hreg : deriv γ ρ ≠ 0) :
    arcLengthDeriv γ (EuclideanGeometry.planarUnitNormal γ) ρ =
      -(EuclideanGeometry.planarSignedCurvature γ ρ) • EuclideanGeometry.planarUnitTangent γ ρ := by
  have hs : ‖deriv γ ρ‖ ≠ 0 := norm_ne_zero_iff.mpr hreg
  rw [arcLengthDeriv_def, curveSpeed_def,
    (EuclideanGeometry.hasDerivAt_planarUnitNormal hγ hreg).deriv, smul_smul]
  congr 1
  field_simp [hs]

/-- Normal scalar component $V_\nu = \langle \mathbf{v}, \bm{\nu} \rangle$ of a planar velocity
field $\mathbf{v}$ along $\bm{\gamma}$. -/
noncomputable def normalVelocityComp (γ vel : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  ⟪vel ρ, EuclideanGeometry.planarUnitNormal γ ρ⟫_ℝ

theorem normalVelocityComp_def (γ vel : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    normalVelocityComp γ vel ρ = ⟪vel ρ, EuclideanGeometry.planarUnitNormal γ ρ⟫_ℝ := by rfl

/-- Tangential scalar component $V_\tau = \langle \mathbf{v}, \bm{\tau} \rangle$ of a planar
velocity field $\mathbf{v}$ along $\bm{\gamma}$. -/
noncomputable def tangentVelocityComp (γ vel : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  ⟪vel ρ, EuclideanGeometry.planarUnitTangent γ ρ⟫_ℝ

theorem tangentVelocityComp_def (γ vel : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    tangentVelocityComp γ vel ρ = ⟪vel ρ, EuclideanGeometry.planarUnitTangent γ ρ⟫_ℝ := by rfl

/-- Every velocity vector $\mathbf{v}(\rho)$ at a regular point $\partial_\rho \bm{\gamma}(\rho)
\neq 0$ decomposes into normal and tangential parts
$\mathbf{v}(\rho) = V_\nu(\rho)\bm{\nu}(\rho) + V_\tau(\rho)\bm{\tau}(\rho)$. -/
theorem velocity_eq_normal_add_tangent {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (vel : ℝ → EuclideanSpace ℝ (Fin 2)) {ρ : ℝ} (hreg : deriv γ ρ ≠ 0) :
    vel ρ =
      normalVelocityComp γ vel ρ • EuclideanGeometry.planarUnitNormal γ ρ +
        tangentVelocityComp γ vel ρ • EuclideanGeometry.planarUnitTangent γ ρ := by
  have h := EuclideanGeometry.eq_inner_smul_add_rot90_of_norm_eq_one
    (EuclideanGeometry.norm_planarUnitTangent hreg) (vel ρ)
  rw [normalVelocityComp_def, tangentVelocityComp_def, EuclideanGeometry.planarUnitNormal_def,
    add_comm]
  exact h

/-- Uniqueness of the normal-tangential decomposition
$\mathbf{v} = a\bm{\nu}(\rho) + b\bm{\tau}(\rho)$ at a regular point of $\bm{\gamma}$. -/
theorem velocity_decomp_unique {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {ρ : ℝ}
    (hreg : deriv γ ρ ≠ 0) {v : EuclideanSpace ℝ (Fin 2)} {a b : ℝ}
    (hv : v = a • EuclideanGeometry.planarUnitNormal γ ρ +
      b • EuclideanGeometry.planarUnitTangent γ ρ) :
    a = ⟪v, EuclideanGeometry.planarUnitNormal γ ρ⟫_ℝ ∧
      b = ⟪v, EuclideanGeometry.planarUnitTangent γ ρ⟫_ℝ := by
  have hν : ‖EuclideanGeometry.planarUnitNormal γ ρ‖ = 1 :=
    EuclideanGeometry.norm_planarUnitNormal hreg
  have hτ : ‖EuclideanGeometry.planarUnitTangent γ ρ‖ = 1 :=
    EuclideanGeometry.norm_planarUnitTangent hreg
  subst hv
  constructor
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hν,
      EuclideanGeometry.inner_planarUnitTangent_planarUnitNormal]
    ring
  · rw [inner_add_left, real_inner_smul_left, real_inner_smul_left,
      real_inner_self_eq_norm_sq, hτ,
      EuclideanGeometry.inner_planarUnitNormal_planarUnitTangent]
    ring

end Kinematics

/-! ### 2. Curve Integrals, $L^2(\bm{\gamma})$ Pairing, Zero-Mean Subspace, and Energies -/

section CurveIntegralsAndEnergies

/-- Arc-length integral $\int_{\bm{\gamma}} u\,\mathrm{d}s =
\int_0^1 u(\rho)\,|\partial_\rho \bm{\gamma}(\rho)|\,\mathrm{d}\rho$ over one period. -/
noncomputable def curveIntegralDs (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, u ρ * curveSpeed γ ρ

theorem curveIntegralDs_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ) :
    curveIntegralDs γ u = ∫ ρ in (0 : ℝ)..1, u ρ * curveSpeed γ ρ := by rfl

@[simp]
theorem curveIntegralDs_zero (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveIntegralDs γ (fun _ ↦ 0) = 0 := by
  simp [curveIntegralDs_def]

/-- Scalar $L^2(\bm{\gamma})$ inner product $(u, v)_{L^2(\bm{\gamma})} =
\int_0^1 u(\rho)v(\rho)|\partial_\rho \bm{\gamma}(\rho)|\,\mathrm{d}\rho$. -/
noncomputable def curveL2Inner (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u v : ℝ → ℝ) : ℝ :=
  ∫ ρ in (0 : ℝ)..1, u ρ * v ρ * curveSpeed γ ρ

theorem curveL2Inner_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u v : ℝ → ℝ) :
    curveL2Inner γ u v = ∫ ρ in (0 : ℝ)..1, u ρ * v ρ * curveSpeed γ ρ := by rfl

theorem curveL2Inner_comm (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u v : ℝ → ℝ) :
    curveL2Inner γ u v = curveL2Inner γ v u := by
  simp only [curveL2Inner_def, mul_comm]

@[simp]
theorem curveL2Inner_zero_left (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v : ℝ → ℝ) :
    curveL2Inner γ (fun _ ↦ 0) v = 0 := by
  simp [curveL2Inner_def]

@[simp]
theorem curveL2Inner_zero_right (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ) :
    curveL2Inner γ u (fun _ ↦ 0) = 0 := by
  simp [curveL2Inner_def]

theorem curveL2Inner_self_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (u : ℝ → ℝ) :
    0 ≤ curveL2Inner γ u u := by
  rw [curveL2Inner_def]
  apply intervalIntegral.integral_nonneg (by norm_num)
  intro ρ _
  exact mul_nonneg (mul_self_nonneg (u ρ)) (curveSpeed_nonneg γ ρ)

/-- Zero-mean scalar field predicate $\int_{\bm{\gamma}} v\,\mathrm{d}s = 0$ defining
$\mathbb{V}_0(\bm{\gamma})$. -/
def IsCurveZeroMean (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (v : ℝ → ℝ) : Prop :=
  curveIntegralDs γ v = 0

@[simp]
theorem isCurveZeroMean_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)} {v : ℝ → ℝ} :
    IsCurveZeroMean γ v ↔ curveIntegralDs γ v = 0 := by rfl

/-- Continuous zero-mean scalar function subspace
$\mathbb{V}_0(\bm{\gamma}) \cap C(\mathbb{R}, \mathbb{R})$ on a closed regular curve. -/
noncomputable def curveZeroMeanSubspace {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) : Submodule ℝ C(ℝ, ℝ) where
  carrier := {v : C(ℝ, ℝ) | IsCurveZeroMean γ v}
  zero_mem' := by
    change curveIntegralDs γ (fun _ ↦ 0) = 0
    exact curveIntegralDs_zero γ
  add_mem' {u v} hu hv := by
    simp only [Set.mem_ofPred_eq, IsCurveZeroMean, curveIntegralDs_def, ContinuousMap.coe_add,
      Pi.add_apply, add_mul] at hu hv ⊢
    have hiu : IntervalIntegrable (fun ρ ↦ u ρ * curveSpeed γ ρ) volume 0 1 :=
      (u.continuous.mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
    have hiv : IntervalIntegrable (fun ρ ↦ v ρ * curveSpeed γ ρ) volume 0 1 :=
      (v.continuous.mul hγ.continuous_curveSpeed).intervalIntegrable 0 1
    rw [intervalIntegral.integral_add hiu hiv, hu, hv, add_zero]
  smul_mem' c {u} hu := by
    simp only [Set.mem_ofPred_eq, IsCurveZeroMean, curveIntegralDs_def, ContinuousMap.coe_smul,
      Pi.smul_apply, smul_eq_mul, mul_assoc] at hu ⊢
    rw [intervalIntegral.integral_const_mul, hu, mul_zero]

@[simp]
theorem mem_curveZeroMeanSubspace_iff {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) (v : C(ℝ, ℝ)) :
    v ∈ curveZeroMeanSubspace hγ ↔ IsCurveZeroMean γ v := by rfl

/-- Perimeter (length) functional $L(\bm{\gamma}) = \int_{\bm{\gamma}} 1\,\mathrm{d}s$ of a closed
planar curve. -/
noncomputable def curveLength (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  curveIntegralDs γ (fun _ ↦ 1)

theorem curveLength_def (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    curveLength γ = ∫ ρ in (0 : ℝ)..1, curveSpeed γ ρ := by
  simp [curveLength, curveIntegralDs_def]

theorem curveLength_nonneg (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ curveLength γ := by
  rw [curveLength_def]
  exact intervalIntegral.integral_nonneg (by norm_num) fun ρ _ ↦ curveSpeed_nonneg γ ρ

/-- The perimeter $L(\bm{\gamma})$ of any closed regular $C^1$ planar curve is strictly positive. -/
theorem IsClosedRegularCurve.curveLength_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) :
    0 < curveLength γ := by
  rw [curveLength_def]
  exact intervalIntegral.integral_pos (by norm_num) hγ.continuous_curveSpeed.continuousOn
    (fun ρ _ ↦ curveSpeed_nonneg γ ρ) ⟨0, by norm_num, hγ.curveSpeed_pos 0⟩

/-- Weighted Dirichlet-type mesh regularization energy
$E_{\mathrm{mesh}}(\bm{\gamma}) = \frac{1}{2}\int_0^1 w(\rho)\,|\partial_\rho\bm{\gamma}(\rho)|^2
\,\mathrm{d}\rho$. -/
noncomputable def meshDirichletEnergy (w : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..1, w ρ * curveSpeed γ ρ ^ 2

theorem meshDirichletEnergy_def (w : ℝ → ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    meshDirichletEnergy w γ =
      (1 / 2 : ℝ) * ∫ ρ in (0 : ℝ)..1, w ρ * curveSpeed γ ρ ^ 2 := by rfl

theorem meshDirichletEnergy_nonneg {w : ℝ → ℝ} (hw : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 ≤ w ρ)
    (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ meshDirichletEnergy w γ := by
  rw [meshDirichletEnergy_def]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun ρ hρ ↦ ?_)
  exact mul_nonneg (hw ρ hρ) (sq_nonneg _)

/-- Strict positivity of $E_{\mathrm{mesh}}(\bm{\gamma})$ for positive continuous weight $w > 0$
on a closed regular planar curve. -/
theorem IsClosedRegularCurve.meshDirichletEnergy_pos {γ : ℝ → EuclideanSpace ℝ (Fin 2)}
    (hγ : IsClosedRegularCurve γ) {w : ℝ → ℝ}
    (hw_cont : ContinuousOn w (Set.Icc 0 1)) (hw_pos : ∀ ρ ∈ Set.Icc (0 : ℝ) 1, 0 < w ρ) :
    0 < meshDirichletEnergy w γ := by
  rw [meshDirichletEnergy_def]
  refine mul_pos (by norm_num) ?_
  exact intervalIntegral.integral_pos (by norm_num)
    (hw_cont.mul ((hγ.continuous_curveSpeed.pow 2).continuousOn))
    (fun ρ hρ ↦ mul_nonneg (hw_pos ρ (Set.Ioc_subset_Icc_self hρ)).le (sq_nonneg _))
    ⟨0, by norm_num, mul_pos (hw_pos 0 (by norm_num)) (pow_pos (hγ.curveSpeed_pos 0) 2)⟩

/-- Helfrich-type bending energy
$E_{\mathrm{geom}}(\bm{\gamma}) = \frac{1}{2}\int_{\bm{\gamma}} (\kappa - c_0)^2\,\mathrm{d}s$
with spontaneous curvature parameter $c_0 \in \mathbb{R}$. -/
noncomputable def helfrichEnergy (c₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) *
    ∫ ρ in (0 : ℝ)..1, (EuclideanGeometry.planarSignedCurvature γ ρ - c₀) ^ 2 * curveSpeed γ ρ

theorem helfrichEnergy_def (c₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    helfrichEnergy c₀ γ =
      (1 / 2 : ℝ) *
        ∫ ρ in (0 : ℝ)..1,
          (EuclideanGeometry.planarSignedCurvature γ ρ - c₀) ^ 2 * curveSpeed γ ρ := by rfl

theorem helfrichEnergy_nonneg (c₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) :
    0 ≤ helfrichEnergy c₀ γ := by
  rw [helfrichEnergy_def]
  refine mul_nonneg (by norm_num) (intervalIntegral.integral_nonneg (by norm_num) fun ρ _ ↦ ?_)
  exact mul_nonneg (sq_nonneg _) (curveSpeed_nonneg γ ρ)

/-- Helfrich scalar normal driving force
$w_{\mathrm{g}} = \partial_s^2 \kappa + \frac{1}{2}\kappa(\kappa^2 - c_0^2)$ for a closed planar
curve with fixed turning number. -/
noncomputable def helfrichNormalForce (c₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) : ℝ :=
  arcLengthDeriv γ (arcLengthDeriv γ (EuclideanGeometry.planarSignedCurvature γ)) ρ +
    (1 / 2 : ℝ) * EuclideanGeometry.planarSignedCurvature γ ρ *
      (EuclideanGeometry.planarSignedCurvature γ ρ ^ 2 - c₀ ^ 2)

theorem helfrichNormalForce_def (c₀ : ℝ) (γ : ℝ → EuclideanSpace ℝ (Fin 2)) (ρ : ℝ) :
    helfrichNormalForce c₀ γ ρ =
      arcLengthDeriv γ (arcLengthDeriv γ (EuclideanGeometry.planarSignedCurvature γ)) ρ +
        (1 / 2 : ℝ) * EuclideanGeometry.planarSignedCurvature γ ρ *
          (EuclideanGeometry.planarSignedCurvature γ ρ ^ 2 - c₀ ^ 2) := by rfl

end CurveIntegralsAndEnergies

/-! ### 3. Subspace Positivity Predicates and Scalar Auxiliary Variable (SAV) Functionals -/

section PositivityAndSAV

/-- Symmetry of a real bilinear form `B` restricted to a submodule `W`. -/
def IsSymmOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  ∀ u ∈ W, ∀ v ∈ W, B u v = B v u

@[simp]
theorem isSymmOn_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} :
    IsSymmOn B W ↔ ∀ u ∈ W, ∀ v ∈ W, B u v = B v u := by rfl

/-- Symmetry and nonnegativity of a real bilinear form `B` on a submodule `W` (stabilization-form
hypothesis). -/
def IsPosSemidefOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  IsSymmOn B W ∧ ∀ u ∈ W, 0 ≤ B u u

@[simp]
theorem isPosSemidefOn_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} :
    IsPosSemidefOn B W ↔ IsSymmOn B W ∧ ∀ u ∈ W, 0 ≤ B u u := by rfl

theorem IsPosSemidefOn.isSymmOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosSemidefOn B W) :
    IsSymmOn B W := hB.1

theorem IsPosSemidefOn.nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosSemidefOn B W)
    {u : V} (hu : u ∈ W) : 0 ≤ B u u := hB.2 u hu

/-- Symmetry and strict positivity of a real bilinear form `B` on nonzero vectors of a submodule `W`
(metric-form hypothesis). -/
def IsPosDefOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    (B : LinearMap.BilinForm ℝ V) (W : Submodule ℝ V) : Prop :=
  IsSymmOn B W ∧ ∀ u ∈ W, u ≠ 0 → 0 < B u u

@[simp]
theorem isPosDefOn_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} :
    IsPosDefOn B W ↔ IsSymmOn B W ∧ ∀ u ∈ W, u ≠ 0 → 0 < B u u := by rfl

theorem IsPosDefOn.isSymmOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosDefOn B W) :
    IsSymmOn B W := hB.1

theorem IsPosDefOn.pos {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosDefOn B W)
    {u : V} (hu : u ∈ W) (hne : u ≠ 0) : 0 < B u u := hB.2 u hu hne

/-- Every positive-definite form on `W` is positive semi-definite on `W`. -/
theorem IsPosDefOn.isPosSemidefOn {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosDefOn B W) :
    IsPosSemidefOn B W := by
  refine ⟨hB.1, fun u hu ↦ ?_⟩
  by_cases hu0 : u = 0
  · subst hu0; simp
  · exact (hB.2 u hu hu0).le

theorem IsPosDefOn.nonneg {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosDefOn B W)
    {u : V} (hu : u ∈ W) :
    0 ≤ B u u :=
  hB.isPosSemidefOn.2 u hu

theorem IsPosDefOn.eq_zero_iff {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosDefOn B W)
    {u : V} (hu : u ∈ W) :
    B u u = 0 ↔ u = 0 := by
  constructor
  · intro h0
    by_contra hne
    exact (hB.2 u hu hne).ne' h0
  · rintro rfl; simp

/-- Nonnegative linear combinations of symmetric positive semi-definite forms remain symmetric
positive semi-definite. -/
theorem IsPosSemidefOn.add {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B₁ B₂ : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    (h₁ : IsPosSemidefOn B₁ W) (h₂ : IsPosSemidefOn B₂ W) :
    IsPosSemidefOn (B₁ + B₂) W :=
  ⟨fun u hu v hv ↦ by simp [h₁.1 u hu v hv, h₂.1 u hu v hv],
   fun u hu ↦ add_nonneg (h₁.2 u hu) (h₂.2 u hu)⟩

theorem IsPosSemidefOn.smul {V : Type*} [AddCommGroup V] [Module ℝ V]
    {B : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V} (hB : IsPosSemidefOn B W)
    {c : ℝ} (hc : 0 ≤ c) :
    IsPosSemidefOn (c • B) W :=
  ⟨fun u hu v hv ↦ by simp [hB.1 u hu v hv],
   fun u hu ↦ mul_nonneg hc (hB.2 u hu)⟩

/-- Adding a nonnegative multiple $\Delta t\,\mathcal{D}$ of a symmetric positive semi-definite
stabilization form to a symmetric positive-definite metric form $\mathcal{G}$ preserves positive
definiteness. -/
theorem IsPosDefOn.add_smul_posSemidef {V : Type*} [AddCommGroup V] [Module ℝ V]
    {G D : LinearMap.BilinForm ℝ V} {W : Submodule ℝ V}
    (hG : IsPosDefOn G W) (hD : IsPosSemidefOn D W) {dt : ℝ} (hdt : 0 ≤ dt) :
    IsPosDefOn (G + dt • D) W := by
  refine ⟨fun u hu v hv ↦ by simp [hG.1 u hu v hv, hD.1 u hu v hv], fun u hu hne ↦ ?_⟩
  exact add_pos_of_pos_of_nonneg (hG.2 u hu hne) (mul_nonneg hdt (hD.2 u hu))

/-- Shifted square-root SAV functional $S(\bm{\gamma}) = \sqrt{E(\bm{\gamma}) + C}$ associated with
an energy functional `E` and scalar shift `C`. -/
noncomputable def savScalar {α : Type*} (E : α → ℝ) (C : ℝ) (x : α) : ℝ :=
  Real.sqrt (E x + C)

theorem savScalar_def {α : Type*} (E : α → ℝ) (C : ℝ) (x : α) :
    savScalar E C x = Real.sqrt (E x + C) := by rfl

@[simp]
theorem savScalar_nonneg {α : Type*} (E : α → ℝ) (C : ℝ) (x : α) :
    0 ≤ savScalar E C x :=
  Real.sqrt_nonneg _

/-- Positivity $S(\bm{\gamma}) > 0$ whenever the shifted radicand $E(\bm{\gamma}) + C$ is strictly
positive. -/
theorem savScalar_pos {α : Type*} {E : α → ℝ} {C : ℝ} {x : α} (hpos : 0 < E x + C) :
    0 < savScalar E C x :=
  Real.sqrt_pos_of_pos hpos

theorem savScalar_ne_zero {α : Type*} {E : α → ℝ} {C : ℝ} {x : α} (hpos : 0 < E x + C) :
    savScalar E C x ≠ 0 :=
  (savScalar_pos hpos).ne'

theorem sq_savScalar {α : Type*} {E : α → ℝ} {C : ℝ} {x : α} (hnonneg : 0 ≤ E x + C) :
    savScalar E C x ^ 2 = E x + C :=
  Real.sq_sqrt hnonneg

/-- Chain rule for $S(\bm{\gamma}(t)) = \sqrt{E(\bm{\gamma}(t)) + C}$:
$\frac{\mathrm{d}}{\mathrm{d}t} S(\bm{\gamma}(t)) =
\frac{1}{2 S(\bm{\gamma}(t))} \frac{\mathrm{d}}{\mathrm{d}t} E(\bm{\gamma}(t))$. -/
theorem hasDerivAt_savScalar {α : Type*} {E : α → ℝ} {C : ℝ} {γ : ℝ → α} {dE t : ℝ}
    (hE : HasDerivAt (fun s ↦ E (γ s)) dE t) (hpos : 0 < E (γ t) + C) :
    HasDerivAt (fun s ↦ savScalar E C (γ s)) (dE / (2 * savScalar E C (γ t))) t := by
  have hshift : HasDerivAt (fun s ↦ E (γ s) + C) dE t := hE.add_const C
  have hsqrt := (Real.hasDerivAt_sqrt hpos.ne').comp t hshift
  have hfun : ((fun x ↦ Real.sqrt x) ∘ fun s ↦ E (γ s) + C) = fun s ↦ savScalar E C (γ s) := by rfl
  rw [hfun, ← savScalar_def E C (γ t)] at hsqrt
  convert hsqrt using 1
  ring

end PositivityAndSAV

end Papers.arxiv_2605_11721
