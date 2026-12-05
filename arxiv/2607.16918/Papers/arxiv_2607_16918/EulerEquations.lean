module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shaoshuai Chu, Pingyao Feng, Vadim A.
   Kolotilov, Alexander Kurganov, Vladimir V. Ostapenko, "Novel Adaptive Methods for Hyperbolic
   Conservation Laws Based on New Quasi-Linear Seventh- and Ninth-Order Schemes",
   arXiv:2607.16918, https://arxiv.org/abs/2607.16918v1. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Basic
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Topology.Order.Basic

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Compressible Euler Equations, Runge Three-Grid Estimators, and Exact Isentropic Vortex

This module formalizes under standard Lean axioms the physical hyperbolic conservation and
balance laws, experimental accuracy estimators, exact smooth solutions, and one- and
two-dimensional gas-dynamics benchmark configurations studied in Chu, Feng, Kolotilov, Kurganov,
and Ostapenko (`arXiv:2607.16918v1`).

## Main declarations

* **One-dimensional compressible Euler equations**:
  `euler1DDensity`, `euler1DMomentum`, `euler1DEnergy`, `euler1DVelocity`, `euler1DPressure`,
  `euler1DSoundSpeed`, `IsAdmissibleEuler1D`, `euler1DOfPrim`, `euler1DFlux`, round-trip primitive
  and conservative identities, Rankine–Hugoniot contact-wave jump `euler1DFlux_contact_sub`,
  stationary contact flux constancy `euler1DFlux_stationary_contact`, and the smooth periodic
  isentropic initial condition `accuracy1DInitial` with spatial period `10`, smoothness
  `contDiff_accuracy1DInitial`, admissibility `isAdmissibleEuler1D_accuracy1DInitial`, and
  constant left Riemann invariant `accuracy1DInitial_left_riemann_invariant`.
* **Runge three-grid error and convergence-rate estimators**:
  `rungeDiff12`, `rungeDiff24`, `rungeErrorEst`, `rungeRateEst`, exact power-law recovery
  (`rungeRateEst_of_power_law`, `rungeErrorEst_of_power_law`), and asymptotic consistency as the
  mesh size tends to zero from above (`tendsto_rungeRateEst_of_isLittleO`,
  `tendsto_rungeErrorEst_div_norm_of_isLittleO`).
* **Two-dimensional conservation/balance laws, 2-D Euler equations, and exact isentropic vortex**:
  `IsClassicalConservationLaw2D`, `IsClassicalBalanceLaw2D`, `euler2DDensity`, `euler2DMomX`,
  `euler2DMomY`, `euler2DEnergy`, `euler2DVelX`, `euler2DVelY`, `euler2DPressure`,
  `euler2DSoundSpeed`, `IsAdmissibleEuler2D`, `euler2DOfPrim`, `euler2DFluxX`, `euler2DFluxY`,
  diagonal involution `euler2DSwapXY`, 1-D embedding `euler2DOf1D`, universal bound
  `twenty_five_mul_exp_one_lt_eight_mul_pi_sq`, and Shu's smooth translating isentropic vortex
  `vortexExact` together with strict core positivity, global admissibility
  `isAdmissibleEuler2D_vortexExact`, and the exact classical conservation-law theorem
  `isClassicalConservationLaw2D_vortexExact`.
* **Numerical benchmark configurations**:
  `titarevToroInitial`, `blastWaveInitial`, `riemann2DConfig3Initial`, `riemann2DConfig6Initial`,
  `implosion2DInitial`, and the gravitational Rayleigh–Taylor instability model
  `rayleighTaylorSource`, `rayleighTaylorHydrostatic`, and `rayleighTaylorInitial`, including
  global physical admissibility, pressure ratios, diagonal symmetry, continuous interfacial
  pressure across the density jump, exact piecewise hydrostatic balance, solid-wall zero normal
  momentum, and top/bottom Dirichlet boundary matching.

## Source correspondence

* Section 1, eq. `(1.2)` (lines 217–230): two-dimensional hyperbolic conservation laws
  `IsClassicalConservationLaw2D` and inhomogeneous balance laws `IsClassicalBalanceLaw2D`.
* Section 2.4 (lines 473–518): one-dimensional compressible Euler equations with ideal-gas equation
  of state (`euler1DPressure`, `euler1DFlux`), smooth periodic accuracy test (`accuracy1DInitial`),
  and Runge three-grid error and convergence-rate formulae (`rungeErrorEst`, `rungeRateEst`).
* Section 3.2, eqs. `(3.3)`–`(3.4)` (lines 572–615): two-dimensional compressible Euler equations
  (`euler2DPressure`, `euler2DFluxX`, `euler2DFluxY`) and exact translating smooth isentropic
  vortex (`vortexInitial`, `vortexExact`, `isClassicalConservationLaw2D_vortexExact`).
* Section 4, Examples 1–6 (lines 649–827): Titarev–Toro shock-entropy problem
  (`titarevToroInitial`), Woodward–Colella blast wave (`blastWaveInitial`), 2-D Riemann
  Configurations 3 and 6 (`riemann2DConfig3Initial`, `riemann2DConfig6Initial`), Liska–Wendroff
  2-D implosion (`implosion2DInitial`), and gravitational Rayleigh–Taylor instability
  (`rayleighTaylorSource`, `rayleighTaylorHydrostatic`, `rayleighTaylorInitial`).

## Formalization Notes

None.
-/

@[expose] public section

open scoped Topology
open Asymptotics Filter

namespace Papers.arxiv_2607_16918

/-! ### One-dimensional compressible Euler equations -/

/-- Mass density $\rho = U_0$ of a 1-D conserved Euler state $U = (\rho, \rho u, E)^\top$. -/
def euler1DDensity (U : Fin 3 → ℝ) : ℝ := U 0
/-- Momentum $\rho u = U_1$ of a 1-D conserved Euler state $U = (\rho, \rho u, E)^\top$. -/
def euler1DMomentum (U : Fin 3 → ℝ) : ℝ := U 1
/-- Total energy $E = U_2$ of a 1-D conserved Euler state $U = (\rho, \rho u, E)^\top$. -/
def euler1DEnergy (U : Fin 3 → ℝ) : ℝ := U 2
/-- Velocity $u = (\rho u) / \rho = U_1 / U_0$ of a 1-D conserved Euler state. -/
noncomputable def euler1DVelocity (U : Fin 3 → ℝ) : ℝ := U 1 / U 0
/-- Ideal-gas pressure $p = (\gamma - 1) (E - \tfrac{1}{2} \rho u^2)$ for a 1-D Euler state. -/
noncomputable def euler1DPressure (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  (γ - 1) * (U 2 - (1 / 2 : ℝ) * U 0 * euler1DVelocity U ^ 2)
/-- Acoustic sound speed $c = \sqrt{\gamma p / \rho}$ of a 1-D conserved Euler state. -/
noncomputable def euler1DSoundSpeed (γ : ℝ) (U : Fin 3 → ℝ) : ℝ :=
  Real.sqrt (γ * euler1DPressure γ U / euler1DDensity U)
/-- Physical admissibility for a 1-D Euler state: $\gamma > 1$, $\rho > 0$, and $p > 0$. -/
def IsAdmissibleEuler1D (γ : ℝ) (U : Fin 3 → ℝ) : Prop :=
  1 < γ ∧ 0 < euler1DDensity U ∧ 0 < euler1DPressure γ U
/-- Conserved 1-D Euler state assembled from primitive variables $(\rho, u, p)$. -/
noncomputable def euler1DOfPrim (γ ρ u p : ℝ) : Fin 3 → ℝ :=
  ![ρ, ρ * u, p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2]
/-- Physical flux $F(U) = (\rho u, \rho u^2 + p, u (E + p))^\top$ for the 1-D Euler system. -/
noncomputable def euler1DFlux (γ : ℝ) (U : Fin 3 → ℝ) : Fin 3 → ℝ :=
  ![U 1, U 0 * euler1DVelocity U ^ 2 + euler1DPressure γ U,
    euler1DVelocity U * (U 2 + euler1DPressure γ U)]

theorem euler1DDensity_def (U : Fin 3 → ℝ) : euler1DDensity U = U 0 := rfl
theorem euler1DMomentum_def (U : Fin 3 → ℝ) : euler1DMomentum U = U 1 := rfl
theorem euler1DEnergy_def (U : Fin 3 → ℝ) : euler1DEnergy U = U 2 := rfl
theorem euler1DVelocity_def (U : Fin 3 → ℝ) : euler1DVelocity U = U 1 / U 0 := rfl
theorem euler1DPressure_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DPressure γ U = (γ - 1) * (U 2 - (1 / 2 : ℝ) * U 0 * euler1DVelocity U ^ 2) := rfl
theorem euler1DSoundSpeed_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DSoundSpeed γ U = Real.sqrt (γ * euler1DPressure γ U / euler1DDensity U) := rfl
theorem isAdmissibleEuler1D_iff (γ : ℝ) (U : Fin 3 → ℝ) :
    IsAdmissibleEuler1D γ U ↔ 1 < γ ∧ 0 < euler1DDensity U ∧ 0 < euler1DPressure γ U := Iff.rfl
theorem euler1DOfPrim_def (γ ρ u p : ℝ) :
    euler1DOfPrim γ ρ u p = ![ρ, ρ * u, p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2] := rfl
theorem euler1DFlux_def (γ : ℝ) (U : Fin 3 → ℝ) :
    euler1DFlux γ U = ![U 1, U 0 * euler1DVelocity U ^ 2 + euler1DPressure γ U,
      euler1DVelocity U * (U 2 + euler1DPressure γ U)] := rfl

@[simp, grind =] theorem euler1DDensity_ofPrim (γ ρ u p : ℝ) :
    euler1DDensity (euler1DOfPrim γ ρ u p) = ρ := rfl
@[simp, grind =] theorem euler1DMomentum_ofPrim (γ ρ u p : ℝ) :
    euler1DMomentum (euler1DOfPrim γ ρ u p) = ρ * u := rfl
@[simp, grind =] theorem euler1DEnergy_ofPrim (γ ρ u p : ℝ) :
    euler1DEnergy (euler1DOfPrim γ ρ u p) = p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2 := rfl
@[simp] theorem euler1DVelocity_ofPrim (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u p : ℝ) :
    euler1DVelocity (euler1DOfPrim γ ρ u p) = u := by simp [euler1DVelocity, euler1DOfPrim, hρ]

@[simp] theorem euler1DPressure_ofPrim {γ : ℝ} (hγ : γ ≠ 1) (ρ u p : ℝ) :
    euler1DPressure γ (euler1DOfPrim γ ρ u p) = p := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  by_cases hρ : ρ = 0
  · subst hρ; simp [euler1DPressure, euler1DOfPrim, mul_div_cancel₀ _ hgm1]
  · rw [euler1DPressure, euler1DVelocity_ofPrim γ hρ]
    simp only [euler1DOfPrim, Matrix.cons_val_zero, Matrix.cons_val]; field_simp [hgm1]; ring

/-- Sound speed recovered from `euler1DOfPrim` whenever $\gamma \neq 1$. -/
theorem euler1DSoundSpeed_ofPrim {γ : ℝ} (hγ : γ ≠ 1) (ρ u p : ℝ) :
    euler1DSoundSpeed γ (euler1DOfPrim γ ρ u p) = Real.sqrt (γ * p / ρ) := by
  simp [euler1DSoundSpeed, euler1DPressure_ofPrim hγ]

/-- Reconstructing a 1-D Euler state from its primitive variables recovers the state whenever
$\gamma \neq 1$ and $\rho \neq 0$. -/
theorem euler1DOfPrim_eta {γ : ℝ} {U : Fin 3 → ℝ} (hγ : γ ≠ 1) (hρ : euler1DDensity U ≠ 0) :
    euler1DOfPrim γ (euler1DDensity U) (euler1DVelocity U) (euler1DPressure γ U) = U := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hU0 : U 0 ≠ 0 := hρ
  ext i; fin_cases i
  · rfl
  · simp [euler1DOfPrim, euler1DDensity, euler1DVelocity, mul_div_cancel₀ _ hU0]
  · change euler1DOfPrim γ (euler1DDensity U) (euler1DVelocity U) (euler1DPressure γ U) 2 = U 2
    simp only [euler1DOfPrim, euler1DDensity, euler1DVelocity, euler1DPressure, Matrix.cons_val]
    rw [mul_div_cancel_left₀ _ hgm1]; ring

@[simp, grind =] theorem isAdmissibleEuler1D_ofPrim_iff (γ ρ u p : ℝ) :
    IsAdmissibleEuler1D γ (euler1DOfPrim γ ρ u p) ↔ 1 < γ ∧ 0 < ρ ∧ 0 < p := by
  refine ⟨fun ⟨hγ, hρ, hp⟩ ↦ ?_, fun ⟨hγ, hρ, hp⟩ ↦ ?_⟩
  · rw [euler1DDensity_ofPrim] at hρ; rw [euler1DPressure_ofPrim hγ.ne'] at hp
    exact ⟨hγ, hρ, hp⟩
  · exact ⟨hγ, hρ, by rwa [euler1DPressure_ofPrim hγ.ne']⟩

/-- Every physically admissible 1-D Euler state has strictly positive acoustic sound speed. -/
theorem euler1DSoundSpeed_pos {γ : ℝ} {U : Fin 3 → ℝ} (hU : IsAdmissibleEuler1D γ U) :
    0 < euler1DSoundSpeed γ U :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith [hU.1]) hU.2.2) hU.2.1)

/-- Explicit formula for the 1-D Euler physical flux in primitive variables. -/
theorem euler1DFlux_ofPrim {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (u p : ℝ) :
    euler1DFlux γ (euler1DOfPrim γ ρ u p) =
      ![ρ * u, ρ * u ^ 2 + p, u * (p / (γ - 1) + (1 / 2 : ℝ) * ρ * u ^ 2 + p)] := by
  rw [euler1DFlux, euler1DVelocity_ofPrim γ hρ, euler1DPressure_ofPrim hγ]
  ext i; fin_cases i <;> rfl

/-- Rankine–Hugoniot jump relation across a 1-D contact discontinuity with uniform velocity $u_0$
and uniform pressure $p_0$: $F(U_R) - F(U_L) = u_0 (U_R - U_L)$. -/
theorem euler1DFlux_contact_sub {γ ρL ρR : ℝ} (hγ : γ ≠ 1) (hρL : ρL ≠ 0) (hρR : ρR ≠ 0)
    (u₀ p₀ : ℝ) :
    euler1DFlux γ (euler1DOfPrim γ ρR u₀ p₀) - euler1DFlux γ (euler1DOfPrim γ ρL u₀ p₀) =
      u₀ • (euler1DOfPrim γ ρR u₀ p₀ - euler1DOfPrim γ ρL u₀ p₀) := by
  rw [euler1DFlux_ofPrim hγ hρR, euler1DFlux_ofPrim hγ hρL]
  ext i; fin_cases i <;> dsimp [euler1DOfPrim] <;> ring

/-- Across a stationary 1-D contact wave ($u = 0$, constant pressure $p_0$), the physical Euler
flux is the density-independent vector $(0, p_0, 0)^\top$. -/
theorem euler1DFlux_stationary_contact {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (p₀ : ℝ) :
    euler1DFlux γ (euler1DOfPrim γ ρ 0 p₀) = ![0, p₀, 0] := by
  rw [euler1DFlux_ofPrim hγ hρ]; ext i; fin_cases i <;> simp

/-! ### Smooth periodic 1-D accuracy-test initial condition -/

/-- Initial velocity $u(x, 0) = \sin(\pi x / 5 + \pi / 4)$ for the smooth 1-D Euler test. -/
noncomputable def accuracy1DVel0 (x : ℝ) : ℝ := Real.sin (Real.pi * x / 5 + Real.pi / 4)
/-- Initial density $\rho(x, 0)$ for the smooth periodic 1-D Euler accuracy test. -/
noncomputable def accuracy1DDensity0 (γ x : ℝ) : ℝ :=
  ((γ - 1) / (2 * Real.sqrt γ) * (accuracy1DVel0 x + 10)) ^ (2 / (γ - 1))
/-- Isentropic initial pressure $p(x, 0) = \rho(x, 0)^\gamma$ for the smooth 1-D Euler test. -/
noncomputable def accuracy1DPressure0 (γ x : ℝ) : ℝ := accuracy1DDensity0 γ x ^ γ
/-- Conserved initial state for the smooth periodic 1-D Euler accuracy test. -/
noncomputable def accuracy1DInitial (γ x : ℝ) : Fin 3 → ℝ :=
  euler1DOfPrim γ (accuracy1DDensity0 γ x) (accuracy1DVel0 x) (accuracy1DPressure0 γ x)

theorem accuracy1DVel0_def (x : ℝ) :
    accuracy1DVel0 x = Real.sin (Real.pi * x / 5 + Real.pi / 4) := rfl
theorem accuracy1DDensity0_def (γ x : ℝ) :
    accuracy1DDensity0 γ x =
      ((γ - 1) / (2 * Real.sqrt γ) * (accuracy1DVel0 x + 10)) ^ (2 / (γ - 1)) := rfl
theorem accuracy1DPressure0_def (γ x : ℝ) :
    accuracy1DPressure0 γ x = accuracy1DDensity0 γ x ^ γ := rfl
theorem accuracy1DInitial_def (γ x : ℝ) :
    accuracy1DInitial γ x =
      euler1DOfPrim γ (accuracy1DDensity0 γ x) (accuracy1DVel0 x) (accuracy1DPressure0 γ x) := rfl

private theorem accuracy1DBase_pos {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    0 < (γ - 1) / (2 * Real.sqrt γ) * (accuracy1DVel0 x + 10) := by
  have hgm1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := by linarith
  have hsin : -1 ≤ accuracy1DVel0 x := Real.neg_one_le_sin _
  have hu : 0 < accuracy1DVel0 x + 10 := by linarith
  positivity

/-- Strict positivity of `accuracy1DDensity0` for every $\gamma > 1$ and $x \in \mathbb{R}$. -/
theorem accuracy1DDensity0_pos {γ : ℝ} (hγ : 1 < γ) (x : ℝ) : 0 < accuracy1DDensity0 γ x :=
  Real.rpow_pos_of_pos (accuracy1DBase_pos hγ x) _
/-- Strict positivity of `accuracy1DPressure0` for every $\gamma > 1$ and $x \in \mathbb{R}$. -/
theorem accuracy1DPressure0_pos {γ : ℝ} (hγ : 1 < γ) (x : ℝ) : 0 < accuracy1DPressure0 γ x :=
  Real.rpow_pos_of_pos (accuracy1DDensity0_pos hγ x) _

/-- The initial velocity `accuracy1DVel0` is periodic with spatial period $10$. -/
theorem periodic_accuracy1DVel0 : Function.Periodic accuracy1DVel0 10 := fun x ↦ by
  unfold accuracy1DVel0
  rw [show Real.pi * (x + 10) / 5 + Real.pi / 4 =
    (Real.pi * x / 5 + Real.pi / 4) + 2 * Real.pi by ring, Real.sin_add_two_pi]

/-- The smooth 1-D Euler initial state `accuracy1DInitial` is periodic with spatial period $10$. -/
theorem periodic_accuracy1DInitial (γ : ℝ) : Function.Periodic (accuracy1DInitial γ) 10 :=
  fun x ↦ by
    simp only [accuracy1DInitial, accuracy1DPressure0, accuracy1DDensity0,
      periodic_accuracy1DVel0 x]

/-- The smooth 1-D Euler initial state is physically admissible everywhere for $\gamma > 1$. -/
theorem isAdmissibleEuler1D_accuracy1DInitial {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    IsAdmissibleEuler1D γ (accuracy1DInitial γ x) :=
  (isAdmissibleEuler1D_ofPrim_iff _ _ _ _).mpr
    ⟨hγ, accuracy1DDensity0_pos hγ x, accuracy1DPressure0_pos hγ x⟩

/-- The smooth 1-D Euler initial state is $C^\infty$-smooth on $\mathbb{R}$ for $\gamma > 1$. -/
theorem contDiff_accuracy1DInitial {γ : ℝ} (hγ : 1 < γ) :
    ContDiff ℝ ⊤ (accuracy1DInitial γ) := by
  have hvel : ContDiff ℝ ⊤ accuracy1DVel0 :=
    Real.contDiff_sin.comp (((contDiff_const.mul contDiff_id).div_const 5).add contDiff_const)
  have hbase : ContDiff ℝ ⊤ (fun x ↦ (γ - 1) / (2 * Real.sqrt γ) * (accuracy1DVel0 x + 10)) :=
    contDiff_const.mul (hvel.add contDiff_const)
  have hdens : ContDiff ℝ ⊤ (accuracy1DDensity0 γ) :=
    hbase.rpow_const_of_ne fun x ↦ (accuracy1DBase_pos hγ x).ne'
  have hpres : ContDiff ℝ ⊤ (accuracy1DPressure0 γ) :=
    hdens.rpow_const_of_ne fun x ↦ (accuracy1DDensity0_pos hγ x).ne'
  rw [contDiff_pi]; intro i; fin_cases i
  · exact hdens
  · exact hdens.mul hvel
  · exact (hpres.div_const (γ - 1)).add ((contDiff_const.mul hdens).mul (hvel.pow 2))

/-- Along the smooth 1-D Euler initial state, the left Riemann invariant
$u(x, 0) - \frac{2 c(x, 0)}{\gamma - 1}$ is identically equal to $-10$. -/
theorem accuracy1DInitial_left_riemann_invariant {γ : ℝ} (hγ : 1 < γ) (x : ℝ) :
    accuracy1DVel0 x - 2 * euler1DSoundSpeed γ (accuracy1DInitial γ x) / (γ - 1) = -10 := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hγ0 : 0 < γ := by linarith
  have hsqrt_ne : Real.sqrt γ ≠ 0 := (Real.sqrt_pos.mpr hγ0).ne'
  set B := (γ - 1) / (2 * Real.sqrt γ) * (accuracy1DVel0 x + 10) with hB_def
  have hB : 0 < B := accuracy1DBase_pos hγ x
  have hρ : 0 < accuracy1DDensity0 γ x := accuracy1DDensity0_pos hγ x
  rw [accuracy1DInitial, euler1DSoundSpeed_ofPrim hγ.ne']
  have hdiv : accuracy1DPressure0 γ x / accuracy1DDensity0 γ x = B ^ 2 := by
    rw [accuracy1DPressure0, ← Real.rpow_sub_one hρ.ne' γ, accuracy1DDensity0, ← hB_def,
      ← Real.rpow_mul hB.le, div_mul_cancel₀ 2 hgm1, Real.rpow_two]
  have hrad : γ * accuracy1DPressure0 γ x / accuracy1DDensity0 γ x = (Real.sqrt γ * B) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt hγ0.le, mul_div_assoc, hdiv]
  rw [hrad, Real.sqrt_sq (by positivity)]
  have hprod : Real.sqrt γ * B = (γ - 1) / 2 * (accuracy1DVel0 x + 10) := by
    rw [hB_def]; field_simp [hsqrt_ne]
  rw [hprod]; field_simp [hgm1]; ring

/-! ### Runge three-grid error and convergence-rate estimators -/

/-- Fine-to-medium difference $\delta_{12}(\Delta x) = \|u(\Delta x) - u(2 \Delta x)\|$. -/
noncomputable def rungeDiff12 {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (dx : ℝ) : ℝ :=
  ‖u dx - u (2 * dx)‖
/-- Medium-to-coarse difference $\delta_{24}(\Delta x) = \|u(2 \Delta x) - u(4 \Delta x)\|$. -/
noncomputable def rungeDiff24 {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (dx : ℝ) : ℝ :=
  ‖u (2 * dx) - u (4 * dx)‖
/-- Runge three-grid error estimator $\delta_{12}^2 / |\delta_{12} - \delta_{24}|$. -/
noncomputable def rungeErrorEst (δ₁₂ δ₂₄ : ℝ) : ℝ := δ₁₂ ^ 2 / |δ₁₂ - δ₂₄|
/-- Runge three-grid experimental convergence-rate estimator $\log_2(\delta_{24} / \delta_{12})$. -/
noncomputable def rungeRateEst (δ₁₂ δ₂₄ : ℝ) : ℝ := Real.logb 2 (δ₂₄ / δ₁₂)

theorem rungeDiff12_def {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (dx : ℝ) :
    rungeDiff12 u dx = ‖u dx - u (2 * dx)‖ := rfl
theorem rungeDiff24_def {E : Type*} [NormedAddCommGroup E] (u : ℝ → E) (dx : ℝ) :
    rungeDiff24 u dx = ‖u (2 * dx) - u (4 * dx)‖ := rfl
theorem rungeErrorEst_def (δ₁₂ δ₂₄ : ℝ) : rungeErrorEst δ₁₂ δ₂₄ = δ₁₂ ^ 2 / |δ₁₂ - δ₂₄| := rfl
theorem rungeRateEst_def (δ₁₂ δ₂₄ : ℝ) : rungeRateEst δ₁₂ δ₂₄ = Real.logb 2 (δ₂₄ / δ₁₂) := rfl

@[grind =]
theorem rungeDiff24_eq_rungeDiff12_two_mul {E : Type*} [NormedAddCommGroup E] (u : ℝ → E)
    (dx : ℝ) : rungeDiff24 u dx = rungeDiff12 u (2 * dx) := by
  simp only [rungeDiff24, rungeDiff12]; ring_nf

/-- Nonnegativity of the Runge error estimator. -/
theorem rungeErrorEst_nonneg (δ₁₂ δ₂₄ : ℝ) : 0 ≤ rungeErrorEst δ₁₂ δ₂₄ :=
  div_nonneg (sq_nonneg δ₁₂) (abs_nonneg _)
/-- Strict positivity of the Runge error estimator for distinct positive grid differences. -/
theorem rungeErrorEst_pos {δ₁₂ δ₂₄ : ℝ} (h12 : 0 < δ₁₂) (hne : δ₁₂ ≠ δ₂₄) :
    0 < rungeErrorEst δ₁₂ δ₂₄ :=
  div_pos (sq_pos_of_pos h12) (abs_pos.mpr (sub_ne_zero.mpr hne))
/-- Strict positivity of the Runge rate estimator when $0 < \delta_{12} < \delta_{24}$. -/
theorem rungeRateEst_pos {δ₁₂ δ₂₄ : ℝ} (h12 : 0 < δ₁₂) (hlt : δ₁₂ < δ₂₄) :
    0 < rungeRateEst δ₁₂ δ₂₄ :=
  Real.logb_pos (by norm_num) ((one_lt_div h12).mpr hlt)

private theorem two_rpow_gt_one {p : ℝ} (hp : 0 < p) : 1 < (2 : ℝ) ^ p :=
  Real.one_lt_rpow (by norm_num) hp

private theorem rungeDiff12_of_power_law_aux {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p dx : ℝ}
    (hu : ∀ h, 0 < h → u h = uStar + (h ^ p) • e) (hdx : 0 < dx) (hp : 0 < p) :
    rungeDiff12 u dx = ((2 : ℝ) ^ p - 1) * dx ^ p * ‖e‖ := by
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have h2p : 1 < (2 : ℝ) ^ p := two_rpow_gt_one hp
  rw [rungeDiff12, hu dx hdx, hu (2 * dx) (by positivity)]
  have hsub : (uStar + (dx ^ p) • e) - (uStar + ((2 * dx) ^ p) • e) =
      ((1 - (2 : ℝ) ^ p) * dx ^ p) • e := by
    rw [Real.mul_rpow (by positivity) hdx.le, add_sub_add_left_eq_sub, ← sub_smul]
    congr 1; ring
  rw [hsub, norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hdxp,
    abs_of_neg (by linarith), neg_sub]

/-- Exact recovery of the convergence order $p$ by `rungeRateEst` on any pure power-law grid
family $u(h) = u_* + h^p e$ with $e \neq 0$, $\Delta x > 0$, and $p > 0$. -/
theorem rungeRateEst_of_power_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p dx : ℝ}
    (hu : ∀ h, 0 < h → u h = uStar + (h ^ p) • e) (he : e ≠ 0) (hdx : 0 < dx) (hp : 0 < p) :
    rungeRateEst (rungeDiff12 u dx) (rungeDiff24 u dx) = p := by
  have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (two_rpow_gt_one hp)
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have h12 := rungeDiff12_of_power_law_aux hu hdx hp
  have h24 : rungeDiff24 u dx = (2 : ℝ) ^ p * rungeDiff12 u dx := by
    rw [rungeDiff24_eq_rungeDiff12_two_mul,
      rungeDiff12_of_power_law_aux hu (by positivity) hp, h12,
      Real.mul_rpow (by positivity) hdx.le]; ring
  have h12_ne : rungeDiff12 u dx ≠ 0 := by rw [h12]; positivity
  rw [rungeRateEst, h24, mul_div_cancel_right₀ _ h12_ne,
    Real.logb_rpow (by norm_num) (by norm_num)]

/-- Exact recovery of the true error norm $\|u(\Delta x) - u_*\|$ by `rungeErrorEst` on any pure
power-law grid family $u(h) = u_* + h^p e$ with $e \neq 0$, $\Delta x > 0$, and $p > 0$. -/
theorem rungeErrorEst_of_power_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p dx : ℝ}
    (hu : ∀ h, 0 < h → u h = uStar + (h ^ p) • e) (he : e ≠ 0) (hdx : 0 < dx) (hp : 0 < p) :
    rungeErrorEst (rungeDiff12 u dx) (rungeDiff24 u dx) = ‖u dx - uStar‖ := by
  have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (two_rpow_gt_one hp)
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have he_pos : 0 < ‖e‖ := norm_pos_iff.mpr he
  have h12 := rungeDiff12_of_power_law_aux hu hdx hp
  have h24 : rungeDiff24 u dx = (2 : ℝ) ^ p * rungeDiff12 u dx := by
    rw [rungeDiff24_eq_rungeDiff12_two_mul,
      rungeDiff12_of_power_law_aux hu (by positivity) hp, h12,
      Real.mul_rpow (by positivity) hdx.le]; ring
  have h12_pos : 0 < rungeDiff12 u dx := by rw [h12]; positivity
  have habs : |rungeDiff12 u dx - rungeDiff24 u dx| = ((2 : ℝ) ^ p - 1) * rungeDiff12 u dx := by
    rw [h24, show rungeDiff12 u dx - (2 : ℝ) ^ p * rungeDiff12 u dx =
      -((2 : ℝ) ^ p - 1) * rungeDiff12 u dx by ring,
      abs_mul, abs_neg, abs_of_pos h2p, abs_of_pos h12_pos]
  rw [rungeErrorEst, habs, hu dx hdx, add_sub_cancel_left, norm_smul, Real.norm_eq_abs,
    abs_of_pos hdxp]
  have h12_ne : rungeDiff12 u dx ≠ 0 := h12_pos.ne'
  have h2p_ne : (2 : ℝ) ^ p - 1 ≠ 0 := h2p.ne'
  calc
    rungeDiff12 u dx ^ 2 / (((2 : ℝ) ^ p - 1) * rungeDiff12 u dx)
        = rungeDiff12 u dx / ((2 : ℝ) ^ p - 1) := by field_simp [h12_ne, h2p_ne]
    _ = dx ^ p * ‖e‖ := by rw [h12]; field_simp [h2p_ne]

@[simp]
theorem rungeRateEst_power_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (uStar : E) {e : E} {p dx : ℝ} (he : e ≠ 0) (hdx : 0 < dx) (hp : 0 < p) :
    rungeRateEst (rungeDiff12 (fun h ↦ uStar + (h ^ p) • e) dx)
      (rungeDiff24 (fun h ↦ uStar + (h ^ p) • e) dx) = p :=
  rungeRateEst_of_power_law (fun _ _ ↦ rfl) he hdx hp

@[simp]
theorem rungeErrorEst_power_law {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (uStar : E) {e : E} {p dx : ℝ} (he : e ≠ 0) (hdx : 0 < dx) (hp : 0 < p) :
    rungeErrorEst (rungeDiff12 (fun h ↦ uStar + (h ^ p) • e) dx)
      (rungeDiff24 (fun h ↦ uStar + (h ^ p) • e) dx) = ‖(uStar + (dx ^ p) • e) - uStar‖ :=
  rungeErrorEst_of_power_law (fun _ _ ↦ rfl) he hdx hp

private theorem tendsto_const_mul_nhdsWithin_Ioi {c : ℝ} (hc : 0 < c) :
    Tendsto (fun dx ↦ c * dx) (𝓝[>] 0) (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
  · have hcont : Continuous (fun dx : ℝ ↦ c * dx) := continuous_const.mul continuous_id
    simpa using hcont.tendsto 0 |>.mono_left nhdsWithin_le_nhds
  · filter_upwards [self_mem_nhdsWithin] with dx hdx; exact mul_pos hc hdx

private theorem tendsto_rem_scale_nhdsWithin_Ioi {E : Type*} [NormedAddCommGroup E]
    {r : ℝ → E} {p c : ℝ} (hr : r =o[𝓝[>] 0] fun dx ↦ dx ^ p) (hc : 0 < c) :
    Tendsto (fun dx ↦ ‖r (c * dx)‖ / dx ^ p) (𝓝[>] 0) (𝓝 0) := by
  have hbase : Tendsto (fun h ↦ ‖r h‖ / h ^ p) (𝓝[>] 0) (𝓝 0) := by
    refine (isLittleO_iff_tendsto' ?_).mp hr.norm_left
    filter_upwards [self_mem_nhdsWithin] with h hh hzero
    exact absurd hzero (Real.rpow_pos_of_pos hh p).ne'
  have hcomp : Tendsto (fun dx ↦ ‖r (c * dx)‖ / (c * dx) ^ p) (𝓝[>] 0) (𝓝 0) :=
    hbase.comp (tendsto_const_mul_nhdsWithin_Ioi hc)
  have hmul : Tendsto (fun dx ↦ c ^ p * (‖r (c * dx)‖ / (c * dx) ^ p)) (𝓝[>] 0) (𝓝 (c ^ p * 0)) :=
    tendsto_const_nhds.mul hcomp
  rw [mul_zero] at hmul
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hcp : c ^ p ≠ 0 := (Real.rpow_pos_of_pos hc p).ne'
  have hdxp : dx ^ p ≠ 0 := (Real.rpow_pos_of_pos hdx p).ne'
  change c ^ p * (‖r (c * dx)‖ / (c * dx) ^ p) = ‖r (c * dx)‖ / dx ^ p
  rw [Real.mul_rpow hc.le hdx.le]; field_simp [hcp, hdxp]

private theorem tendsto_of_abs_sub_le_zero {f b : ℝ → ℝ} {L : ℝ}
    (hb : Tendsto b (𝓝[>] 0) (𝓝 0)) (hle : ∀ᶠ dx in 𝓝[>] 0, |f dx - L| ≤ b dx) :
    Tendsto f (𝓝[>] 0) (𝓝 L) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (by simpa using tendsto_const_nhds.sub hb) (by simpa using tendsto_const_nhds.add hb) ?_ ?_
  · filter_upwards [hle] with dx hdx; linarith [(abs_le.mp hdx).1]
  · filter_upwards [hle] with dx hdx; linarith [(abs_le.mp hdx).2]

private theorem tendsto_rungeDiff12_div_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p : ℝ}
    (hu : (fun dx ↦ u dx - uStar - (dx ^ p) • e) =o[𝓝[>] 0] fun dx ↦ dx ^ p) (hp : 0 < p) :
    Tendsto (fun dx ↦ rungeDiff12 u dx / dx ^ p) (𝓝[>] 0) (𝓝 (((2 : ℝ) ^ p - 1) * ‖e‖)) := by
  let r : ℝ → E := fun dx ↦ u dx - uStar - (dx ^ p) • e
  have hr1 : Tendsto (fun dx ↦ ‖r dx‖ / dx ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_rem_scale_nhdsWithin_Ioi (r := r) hu zero_lt_one
  have hr2 := tendsto_rem_scale_nhdsWithin_Ioi (r := r) hu zero_lt_two
  refine tendsto_of_abs_sub_le_zero (by simpa using hr1.add hr2) ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have h2p : 1 < (2 : ℝ) ^ p := two_rpow_gt_one hp
  have hscal : (dx ^ p) • e - ((2 : ℝ) ^ p * dx ^ p) • e = ((1 - (2 : ℝ) ^ p) * dx ^ p) • e := by
    rw [← sub_smul]; congr 1; ring
  have hdecomp : u dx - u (2 * dx) = ((1 - (2 : ℝ) ^ p) * dx ^ p) • e + (r dx - r (2 * dx)) := by
    dsimp [r]; rw [Real.mul_rpow zero_le_two hdx.le, ← hscal]; abel
  have hmain : ‖((1 - (2 : ℝ) ^ p) * dx ^ p) • e‖ = (((2 : ℝ) ^ p - 1) * ‖e‖) * dx ^ p := by
    rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_of_pos hdxp, abs_of_neg (by linarith), neg_sub]
    ring
  have htri : |‖u dx - u (2 * dx)‖ - (((2 : ℝ) ^ p - 1) * ‖e‖) * dx ^ p| ≤
      ‖r dx‖ + ‖r (2 * dx)‖ := by
    rw [hdecomp, ← hmain]
    have hle := abs_norm_sub_norm_le (((1 - (2 : ℝ) ^ p) * dx ^ p) • e + (r dx - r (2 * dx)))
      (((1 - (2 : ℝ) ^ p) * dx ^ p) • e)
    rw [add_sub_cancel_left] at hle
    exact hle.trans (norm_sub_le _ _)
  have hdiv_id : rungeDiff12 u dx / dx ^ p - ((2 : ℝ) ^ p - 1) * ‖e‖ =
      (‖u dx - u (2 * dx)‖ - (((2 : ℝ) ^ p - 1) * ‖e‖) * dx ^ p) / dx ^ p := by
    rw [rungeDiff12]; field_simp [hdxp.ne']
  rw [hdiv_id, abs_div, abs_of_pos hdxp, ← add_div]
  exact div_le_div_of_nonneg_right htri hdxp.le

private theorem tendsto_rungeDiff24_div_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p : ℝ}
    (hu : (fun dx ↦ u dx - uStar - (dx ^ p) • e) =o[𝓝[>] 0] fun dx ↦ dx ^ p) (hp : 0 < p) :
    Tendsto (fun dx ↦ rungeDiff24 u dx / dx ^ p) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ p * (((2 : ℝ) ^ p - 1) * ‖e‖))) := by
  have hcomp : Tendsto (fun dx ↦ rungeDiff12 u (2 * dx) / (2 * dx) ^ p) (𝓝[>] 0)
      (𝓝 (((2 : ℝ) ^ p - 1) * ‖e‖)) :=
    (tendsto_rungeDiff12_div_rpow hu hp).comp (tendsto_const_mul_nhdsWithin_Ioi zero_lt_two)
  have hmul : Tendsto (fun dx ↦ (2 : ℝ) ^ p * (rungeDiff12 u (2 * dx) / (2 * dx) ^ p)) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ p * (((2 : ℝ) ^ p - 1) * ‖e‖))) :=
    tendsto_const_nhds.mul hcomp
  refine hmul.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have h2p : (2 : ℝ) ^ p ≠ 0 := (Real.rpow_pos_of_pos zero_lt_two p).ne'
  have hdxp : dx ^ p ≠ 0 := (Real.rpow_pos_of_pos hdx p).ne'
  change (2 : ℝ) ^ p * (rungeDiff12 u (2 * dx) / (2 * dx) ^ p) = rungeDiff24 u dx / dx ^ p
  rw [rungeDiff24_eq_rungeDiff12_two_mul, Real.mul_rpow zero_le_two hdx.le]; field_simp [h2p, hdxp]

private theorem tendsto_err_norm_div_rpow {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p : ℝ}
    (hu : (fun dx ↦ u dx - uStar - (dx ^ p) • e) =o[𝓝[>] 0] fun dx ↦ dx ^ p) :
    Tendsto (fun dx ↦ ‖u dx - uStar‖ / dx ^ p) (𝓝[>] 0) (𝓝 ‖e‖) := by
  let r : ℝ → E := fun dx ↦ u dx - uStar - (dx ^ p) • e
  have hr1 : Tendsto (fun dx ↦ ‖r dx‖ / dx ^ p) (𝓝[>] 0) (𝓝 0) := by
    simpa using tendsto_rem_scale_nhdsWithin_Ioi (r := r) hu zero_lt_one
  refine tendsto_of_abs_sub_le_zero hr1 ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have hdecomp : u dx - uStar = (dx ^ p) • e + r dx := by dsimp [r]; abel
  have hmain : ‖(dx ^ p) • e‖ = ‖e‖ * dx ^ p := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos hdxp, mul_comm]
  have htri : |‖u dx - uStar‖ - ‖e‖ * dx ^ p| ≤ ‖r dx‖ := by
    rw [hdecomp, ← hmain]; simpa using abs_norm_sub_norm_le ((dx ^ p) • e + r dx) ((dx ^ p) • e)
  have hdiv_id : ‖u dx - uStar‖ / dx ^ p - ‖e‖ = (‖u dx - uStar‖ - ‖e‖ * dx ^ p) / dx ^ p := by
    field_simp [hdxp.ne']
  rw [hdiv_id, abs_div, abs_of_pos hdxp]
  exact div_le_div_of_nonneg_right htri hdxp.le

/-- Asymptotic consistency of the Runge convergence-rate estimator: if
$u(\Delta x) - u_* - (\Delta x)^p e = o((\Delta x)^p)$ as $\Delta x \to 0^+$ with $e \neq 0$ and
$p > 0$, then `rungeRateEst` converges to $p$. -/
theorem tendsto_rungeRateEst_of_isLittleO {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {u : ℝ → E} {uStar e : E} {p : ℝ}
    (hu : (fun dx ↦ u dx - uStar - (dx ^ p) • e) =o[𝓝[>] 0] fun dx ↦ dx ^ p)
    (he : e ≠ 0) (hp : 0 < p) :
    Tendsto (fun dx ↦ rungeRateEst (rungeDiff12 u dx) (rungeDiff24 u dx)) (𝓝[>] 0) (𝓝 p) := by
  set α := ((2 : ℝ) ^ p - 1) * ‖e‖
  have hα_pos : 0 < α := mul_pos (sub_pos.mpr (two_rpow_gt_one hp)) (norm_pos_iff.mpr he)
  have hdiv := (tendsto_rungeDiff24_div_rpow hu hp).div (tendsto_rungeDiff12_div_rpow hu hp)
    hα_pos.ne'
  rw [mul_div_cancel_right₀ _ hα_pos.ne'] at hdiv
  have hquot : Tendsto (fun dx ↦ rungeDiff24 u dx / rungeDiff12 u dx) (𝓝[>] 0)
      (𝓝 ((2 : ℝ) ^ p)) := by
    refine hdiv.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
    exact div_div_div_cancel_right₀ (Real.rpow_pos_of_pos hdx p).ne' _ _
  have hlog := hquot.logb (b := 2) (Real.rpow_pos_of_pos zero_lt_two p).ne'
  rwa [Real.logb_rpow (by norm_num) (by norm_num)] at hlog

/-- Asymptotic consistency of the Runge error estimator: if
$u(\Delta x) - u_* - (\Delta x)^p e = o((\Delta x)^p)$ as $\Delta x \to 0^+$ with $e \neq 0$ and
$p > 0$, then the ratio of `rungeErrorEst` to the true error norm $\|u(\Delta x) - u_*\|$ tends
to $1$. -/
theorem tendsto_rungeErrorEst_div_norm_of_isLittleO {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℝ → E} {uStar e : E} {p : ℝ}
    (hu : (fun dx ↦ u dx - uStar - (dx ^ p) • e) =o[𝓝[>] 0] fun dx ↦ dx ^ p)
    (he : e ≠ 0) (hp : 0 < p) :
    Tendsto (fun dx ↦ rungeErrorEst (rungeDiff12 u dx) (rungeDiff24 u dx) / ‖u dx - uStar‖)
      (𝓝[>] 0) (𝓝 1) := by
  set α := ((2 : ℝ) ^ p - 1) * ‖e‖
  have h2p : 0 < (2 : ℝ) ^ p - 1 := sub_pos.mpr (two_rpow_gt_one hp)
  have hα_pos : 0 < α := mul_pos h2p (norm_pos_iff.mpr he)
  have h12 := tendsto_rungeDiff12_div_rpow hu hp
  have h24 := tendsto_rungeDiff24_div_rpow hu hp
  have herr := tendsto_err_norm_div_rpow hu
  have hden_val : |α - (2 : ℝ) ^ p * α| * ‖e‖ = α ^ 2 := by
    rw [show α - (2 : ℝ) ^ p * α = -((2 : ℝ) ^ p - 1) * α by ring, abs_mul, abs_neg,
      abs_of_pos h2p, abs_of_pos hα_pos]; dsimp [α]; ring
  have hden : Tendsto (fun dx ↦
      |rungeDiff12 u dx / dx ^ p - rungeDiff24 u dx / dx ^ p| * (‖u dx - uStar‖ / dx ^ p))
      (𝓝[>] 0) (𝓝 (α ^ 2)) := by
    rw [← hden_val]; exact (h12.sub h24).abs.mul herr
  have hquot := (h12.pow 2).div hden (sq_pos_of_pos hα_pos).ne'
  rw [div_self (sq_pos_of_pos hα_pos).ne'] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with dx (hdx : 0 < dx)
  have hdxp : 0 < dx ^ p := Real.rpow_pos_of_pos hdx p
  have habs_div : |rungeDiff12 u dx / dx ^ p - rungeDiff24 u dx / dx ^ p| =
      |rungeDiff12 u dx - rungeDiff24 u dx| / dx ^ p := by
    rw [← sub_div, abs_div, abs_of_pos hdxp]
  change (rungeDiff12 u dx / dx ^ p) ^ 2 /
      (|rungeDiff12 u dx / dx ^ p - rungeDiff24 u dx / dx ^ p| * (‖u dx - uStar‖ / dx ^ p)) =
      rungeErrorEst (rungeDiff12 u dx) (rungeDiff24 u dx) / ‖u dx - uStar‖
  rw [habs_div, rungeErrorEst, div_pow, div_mul_div_comm, ← sq (dx ^ p),
    div_div_div_cancel_right₀ (pow_ne_zero 2 hdxp.ne'), ← div_div]

/-! ### Two-dimensional conservation laws, balance laws, and 2-D Euler equations -/

/-- Classical strong solution predicate for a two-dimensional system of conservation laws
$U_t + F(U)_x + G(U)_y = 0$ on $\mathbb{R}^2 \times \mathbb{R}$ with state dimension $d$. -/
def IsClassicalConservationLaw2D {d : ℕ} (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin d → ℝ)) : Prop :=
  (∀ x y, Differentiable ℝ fun t ↦ U x y t) ∧
    (∀ y t, Differentiable ℝ fun x ↦ F (U x y t)) ∧
    (∀ x t, Differentiable ℝ fun y ↦ G (U x y t)) ∧
    ∀ x y t (m : Fin d),
      deriv (fun s ↦ U x y s m) t + deriv (fun ξ ↦ F (U ξ y t) m) x +
        deriv (fun η ↦ G (U x η t) m) y = 0

/-- Classical strong solution predicate for a two-dimensional system of balance laws
$U_t + F(U)_x + G(U)_y = S(x, y, t, U)$ on a spatial domain $s \subseteq \mathbb{R}^2$. -/
def IsClassicalBalanceLaw2D {d : ℕ} (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (S : ℝ → ℝ → ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (s : Set (ℝ × ℝ))
    (U : ℝ → ℝ → ℝ → (Fin d → ℝ)) : Prop :=
  (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun τ ↦ U x y τ) t) ∧
    (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun ξ ↦ F (U ξ y t)) x) ∧
    (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun η ↦ G (U x η t)) y) ∧
    ∀ x y t (m : Fin d), (x, y) ∈ s →
      deriv (fun τ ↦ U x y τ m) t + deriv (fun ξ ↦ F (U ξ y t) m) x +
        deriv (fun η ↦ G (U x η t) m) y = S x y t (U x y t) m

theorem isClassicalConservationLaw2D_iff {d : ℕ} (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin d → ℝ)) :
    IsClassicalConservationLaw2D F G U ↔
      (∀ x y, Differentiable ℝ fun t ↦ U x y t) ∧ (∀ y t, Differentiable ℝ fun x ↦ F (U x y t)) ∧
        (∀ x t, Differentiable ℝ fun y ↦ G (U x y t)) ∧
        ∀ x y t (m : Fin d),
          deriv (fun s ↦ U x y s m) t + deriv (fun ξ ↦ F (U ξ y t) m) x +
            deriv (fun η ↦ G (U x η t) m) y = 0 := Iff.rfl

theorem isClassicalBalanceLaw2D_iff {d : ℕ} (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (S : ℝ → ℝ → ℝ → (Fin d → ℝ) → (Fin d → ℝ)) (s : Set (ℝ × ℝ))
    (U : ℝ → ℝ → ℝ → (Fin d → ℝ)) :
    IsClassicalBalanceLaw2D F G S s U ↔
      (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun τ ↦ U x y τ) t) ∧
        (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun ξ ↦ F (U ξ y t)) x) ∧
        (∀ x y t, (x, y) ∈ s → DifferentiableAt ℝ (fun η ↦ G (U x η t)) y) ∧
        ∀ x y t (m : Fin d), (x, y) ∈ s →
          deriv (fun τ ↦ U x y τ m) t + deriv (fun ξ ↦ F (U ξ y t) m) x +
            deriv (fun η ↦ G (U x η t) m) y = S x y t (U x y t) m := Iff.rfl

@[simp]
theorem isClassicalBalanceLaw2D_zero_univ_iff {d : ℕ} (F G : (Fin d → ℝ) → (Fin d → ℝ))
    (U : ℝ → ℝ → ℝ → (Fin d → ℝ)) :
    IsClassicalBalanceLaw2D F G 0 Set.univ U ↔ IsClassicalConservationLaw2D F G U := by
  simp only [IsClassicalBalanceLaw2D, IsClassicalConservationLaw2D, Set.mem_univ,
    forall_true_left, Pi.zero_apply, Differentiable]
  exact ⟨fun ⟨ht, hx, hy, hpde⟩ ↦ ⟨ht, fun y t x ↦ hx x y t, fun x t y ↦ hy x y t, hpde⟩,
    fun ⟨ht, hx, hy, hpde⟩ ↦ ⟨ht, fun x y t ↦ hx y t x, fun x y t ↦ hy x t y, hpde⟩⟩

/-- Mass density component $\rho = U_0$ of a 2-D conserved Euler state. -/
def euler2DDensity (U : Fin 4 → ℝ) : ℝ := U 0
/-- $x$-momentum component $\rho u = U_1$ of a 2-D conserved Euler state. -/
def euler2DMomX (U : Fin 4 → ℝ) : ℝ := U 1
/-- $y$-momentum component $\rho v = U_2$ of a 2-D conserved Euler state. -/
def euler2DMomY (U : Fin 4 → ℝ) : ℝ := U 2
/-- Total energy component $E = U_3$ of a 2-D conserved Euler state. -/
def euler2DEnergy (U : Fin 4 → ℝ) : ℝ := U 3
/-- $x$-velocity $u = (\rho u) / \rho = U_1 / U_0$ of a 2-D conserved Euler state. -/
noncomputable def euler2DVelX (U : Fin 4 → ℝ) : ℝ := U 1 / U 0
/-- $y$-velocity $v = (\rho v) / \rho = U_2 / U_0$ of a 2-D conserved Euler state. -/
noncomputable def euler2DVelY (U : Fin 4 → ℝ) : ℝ := U 2 / U 0
/-- Ideal-gas pressure $p = (\gamma - 1) (E - \tfrac{\rho}{2} (u^2 + v^2))$ for 2-D Euler. -/
noncomputable def euler2DPressure (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  (γ - 1) * (U 3 - (1 / 2 : ℝ) * U 0 * (euler2DVelX U ^ 2 + euler2DVelY U ^ 2))
/-- Acoustic sound speed $c = \sqrt{\gamma p / \rho}$ of a 2-D conserved Euler state. -/
noncomputable def euler2DSoundSpeed (γ : ℝ) (U : Fin 4 → ℝ) : ℝ :=
  Real.sqrt (γ * euler2DPressure γ U / euler2DDensity U)
/-- Physical admissibility for a 2-D Euler state: $\gamma > 1$, $\rho > 0$, and $p > 0$. -/
def IsAdmissibleEuler2D (γ : ℝ) (U : Fin 4 → ℝ) : Prop :=
  1 < γ ∧ 0 < euler2DDensity U ∧ 0 < euler2DPressure γ U
/-- Conserved 2-D Euler state assembled from primitive variables $(\rho, u, v, p)$. -/
noncomputable def euler2DOfPrim (γ ρ u v p : ℝ) : Fin 4 → ℝ :=
  ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)]
/-- $x$-directional physical flux $F(U) = (\rho u, \rho u^2 + p, \rho u v, u (E + p))^\top$. -/
noncomputable def euler2DFluxX (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 1, U 0 * euler2DVelX U ^ 2 + euler2DPressure γ U,
    U 0 * euler2DVelX U * euler2DVelY U, euler2DVelX U * (U 3 + euler2DPressure γ U)]
/-- $y$-directional physical flux $G(U) = (\rho v, \rho u v, \rho v^2 + p, v (E + p))^\top$. -/
noncomputable def euler2DFluxY (γ : ℝ) (U : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![U 2, U 0 * euler2DVelX U * euler2DVelY U,
    U 0 * euler2DVelY U ^ 2 + euler2DPressure γ U, euler2DVelY U * (U 3 + euler2DPressure γ U)]
/-- Diagonal coordinate-swap involution exchanging $x$- and $y$-momenta of a 2-D Euler state. -/
def euler2DSwapXY (U : Fin 4 → ℝ) : Fin 4 → ℝ := ![U 0, U 2, U 1, U 3]
/-- Canonical embedding of a 1-D Euler state as a planar $x$-aligned 2-D state with $v = 0$. -/
def euler2DOf1D (U : Fin 3 → ℝ) : Fin 4 → ℝ := ![U 0, U 1, 0, U 2]

theorem euler2DDensity_def (U : Fin 4 → ℝ) : euler2DDensity U = U 0 := rfl
theorem euler2DMomX_def (U : Fin 4 → ℝ) : euler2DMomX U = U 1 := rfl
theorem euler2DMomY_def (U : Fin 4 → ℝ) : euler2DMomY U = U 2 := rfl
theorem euler2DEnergy_def (U : Fin 4 → ℝ) : euler2DEnergy U = U 3 := rfl
theorem euler2DVelX_def (U : Fin 4 → ℝ) : euler2DVelX U = U 1 / U 0 := rfl
theorem euler2DVelY_def (U : Fin 4 → ℝ) : euler2DVelY U = U 2 / U 0 := rfl
theorem euler2DPressure_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ U =
      (γ - 1) * (U 3 - (1 / 2 : ℝ) * U 0 * (euler2DVelX U ^ 2 + euler2DVelY U ^ 2)) := rfl
theorem euler2DSoundSpeed_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DSoundSpeed γ U = Real.sqrt (γ * euler2DPressure γ U / euler2DDensity U) := rfl
theorem isAdmissibleEuler2D_iff (γ : ℝ) (U : Fin 4 → ℝ) :
    IsAdmissibleEuler2D γ U ↔ 1 < γ ∧ 0 < euler2DDensity U ∧ 0 < euler2DPressure γ U := Iff.rfl
theorem euler2DOfPrim_def (γ ρ u v p : ℝ) :
    euler2DOfPrim γ ρ u v p =
      ![ρ, ρ * u, ρ * v, p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2)] := rfl
theorem euler2DFluxX_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ U = ![U 1, U 0 * euler2DVelX U ^ 2 + euler2DPressure γ U,
      U 0 * euler2DVelX U * euler2DVelY U, euler2DVelX U * (U 3 + euler2DPressure γ U)] := rfl
theorem euler2DFluxY_def (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ U = ![U 2, U 0 * euler2DVelX U * euler2DVelY U,
      U 0 * euler2DVelY U ^ 2 + euler2DPressure γ U, euler2DVelY U * (U 3 + euler2DPressure γ U)] :=
  rfl
theorem euler2DSwapXY_def (U : Fin 4 → ℝ) : euler2DSwapXY U = ![U 0, U 2, U 1, U 3] := rfl
theorem euler2DOf1D_def (U : Fin 3 → ℝ) : euler2DOf1D U = ![U 0, U 1, 0, U 2] := rfl

@[simp, grind =] theorem euler2DDensity_ofPrim (γ ρ u v p : ℝ) :
    euler2DDensity (euler2DOfPrim γ ρ u v p) = ρ := rfl
@[simp, grind =] theorem euler2DMomX_ofPrim (γ ρ u v p : ℝ) :
    euler2DMomX (euler2DOfPrim γ ρ u v p) = ρ * u := rfl
@[simp, grind =] theorem euler2DMomY_ofPrim (γ ρ u v p : ℝ) :
    euler2DMomY (euler2DOfPrim γ ρ u v p) = ρ * v := rfl
@[simp, grind =] theorem euler2DEnergy_ofPrim (γ ρ u v p : ℝ) :
    euler2DEnergy (euler2DOfPrim γ ρ u v p) = p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) := rfl
@[simp] theorem euler2DVelX_ofPrim (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u v p : ℝ) :
    euler2DVelX (euler2DOfPrim γ ρ u v p) = u := by simp [euler2DVelX, euler2DOfPrim, hρ]
@[simp] theorem euler2DVelY_ofPrim (γ : ℝ) {ρ : ℝ} (hρ : ρ ≠ 0) (u v p : ℝ) :
    euler2DVelY (euler2DOfPrim γ ρ u v p) = v := by simp [euler2DVelY, euler2DOfPrim, hρ]

@[simp] theorem euler2DPressure_ofPrim {γ : ℝ} (hγ : γ ≠ 1) (ρ u v p : ℝ) :
    euler2DPressure γ (euler2DOfPrim γ ρ u v p) = p := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  by_cases hρ : ρ = 0
  · subst hρ; simp [euler2DPressure, euler2DOfPrim, mul_div_cancel₀ _ hgm1]
  · rw [euler2DPressure, euler2DVelX_ofPrim γ hρ, euler2DVelY_ofPrim γ hρ]
    simp only [euler2DOfPrim, Matrix.cons_val_zero, Matrix.cons_val]; field_simp [hgm1]; ring

/-- Sound speed recovered from `euler2DOfPrim` whenever $\gamma \neq 1$. -/
theorem euler2DSoundSpeed_ofPrim {γ : ℝ} (hγ : γ ≠ 1) (ρ u v p : ℝ) :
    euler2DSoundSpeed γ (euler2DOfPrim γ ρ u v p) = Real.sqrt (γ * p / ρ) := by
  simp [euler2DSoundSpeed, euler2DPressure_ofPrim hγ]

/-- Reconstructing a 2-D Euler state from its primitive variables recovers the state whenever
$\gamma \neq 1$ and $\rho \neq 0$. -/
theorem euler2DOfPrim_eta {γ : ℝ} {U : Fin 4 → ℝ} (hγ : γ ≠ 1) (hρ : euler2DDensity U ≠ 0) :
    euler2DOfPrim γ (euler2DDensity U) (euler2DVelX U) (euler2DVelY U) (euler2DPressure γ U) =
      U := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ
  have hU0 : U 0 ≠ 0 := hρ
  ext i; fin_cases i
  · rfl
  · simp [euler2DOfPrim, euler2DDensity, euler2DVelX, mul_div_cancel₀ _ hU0]
  · simp [euler2DOfPrim, euler2DDensity, euler2DVelY, mul_div_cancel₀ _ hU0]
  · change euler2DOfPrim γ (euler2DDensity U) (euler2DVelX U) (euler2DVelY U)
        (euler2DPressure γ U) 3 = U 3
    simp only [euler2DOfPrim, euler2DDensity, euler2DVelX, euler2DVelY, euler2DPressure,
      Matrix.cons_val]; rw [mul_div_cancel_left₀ _ hgm1]; ring

@[simp, grind =] theorem isAdmissibleEuler2D_ofPrim_iff (γ ρ u v p : ℝ) :
    IsAdmissibleEuler2D γ (euler2DOfPrim γ ρ u v p) ↔ 1 < γ ∧ 0 < ρ ∧ 0 < p := by
  refine ⟨fun ⟨hγ, hρ, hp⟩ ↦ ?_, fun ⟨hγ, hρ, hp⟩ ↦ ?_⟩
  · rw [euler2DDensity_ofPrim] at hρ; rw [euler2DPressure_ofPrim hγ.ne'] at hp
    exact ⟨hγ, hρ, hp⟩
  · exact ⟨hγ, hρ, by rwa [euler2DPressure_ofPrim hγ.ne']⟩

/-- Every physically admissible 2-D Euler state has strictly positive acoustic sound speed. -/
theorem euler2DSoundSpeed_pos {γ : ℝ} {U : Fin 4 → ℝ} (hU : IsAdmissibleEuler2D γ U) :
    0 < euler2DSoundSpeed γ U :=
  Real.sqrt_pos.mpr (div_pos (mul_pos (by linarith [hU.1]) hU.2.2) hU.2.1)

/-- Explicit formula for the 2-D Euler $x$-flux in primitive variables. -/
theorem euler2DFluxX_ofPrim {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (u v p : ℝ) :
    euler2DFluxX γ (euler2DOfPrim γ ρ u v p) =
      ![ρ * u, ρ * u ^ 2 + p, ρ * u * v,
        u * (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p)] := by
  rw [euler2DFluxX, euler2DVelX_ofPrim γ hρ, euler2DVelY_ofPrim γ hρ, euler2DPressure_ofPrim hγ]
  ext i; fin_cases i <;> rfl

/-- Explicit formula for the 2-D Euler $y$-flux in primitive variables. -/
theorem euler2DFluxY_ofPrim {γ ρ : ℝ} (hγ : γ ≠ 1) (hρ : ρ ≠ 0) (u v p : ℝ) :
    euler2DFluxY γ (euler2DOfPrim γ ρ u v p) =
      ![ρ * v, ρ * u * v, ρ * v ^ 2 + p,
        v * (p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2) + p)] := by
  rw [euler2DFluxY, euler2DVelX_ofPrim γ hρ, euler2DVelY_ofPrim γ hρ, euler2DPressure_ofPrim hγ]
  ext i; fin_cases i <;> rfl

@[simp, grind =] theorem euler2DSwapXY_swapXY (U : Fin 4 → ℝ) :
    euler2DSwapXY (euler2DSwapXY U) = U := by ext i; fin_cases i <;> rfl
@[simp, grind =] theorem euler2DDensity_swapXY (U : Fin 4 → ℝ) :
    euler2DDensity (euler2DSwapXY U) = euler2DDensity U := rfl
@[simp, grind =] theorem euler2DVelX_swapXY (U : Fin 4 → ℝ) :
    euler2DVelX (euler2DSwapXY U) = euler2DVelY U := rfl
@[simp, grind =] theorem euler2DVelY_swapXY (U : Fin 4 → ℝ) :
    euler2DVelY (euler2DSwapXY U) = euler2DVelX U := rfl
@[simp, grind =] theorem euler2DPressure_swapXY (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DPressure γ (euler2DSwapXY U) = euler2DPressure γ U := by
  rw [euler2DPressure, euler2DPressure, euler2DVelX_swapXY, euler2DVelY_swapXY]
  simp only [euler2DSwapXY, Matrix.cons_val_zero, Matrix.cons_val]; ring
@[simp, grind =] theorem isAdmissibleEuler2D_swapXY_iff (γ : ℝ) (U : Fin 4 → ℝ) :
    IsAdmissibleEuler2D γ (euler2DSwapXY U) ↔ IsAdmissibleEuler2D γ U := by
  simp [IsAdmissibleEuler2D]
@[simp] theorem euler2DSwapXY_ofPrim (γ ρ u v p : ℝ) :
    euler2DSwapXY (euler2DOfPrim γ ρ u v p) = euler2DOfPrim γ ρ v u p := by
  ext i; fin_cases i <;> simp [euler2DSwapXY, euler2DOfPrim, add_comm]

/-- Rotational/reflectional covariance of the 2-D Euler fluxes: evaluating $F$ on a swapped state
equals swapping $G(U)$. -/
theorem euler2DFluxX_swapXY (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxX γ (euler2DSwapXY U) = euler2DSwapXY (euler2DFluxY γ U) := by
  rw [euler2DFluxX, euler2DFluxY, euler2DVelX_swapXY, euler2DVelY_swapXY, euler2DPressure_swapXY]
  ext i; fin_cases i <;> dsimp [euler2DSwapXY]
  ring

/-- Rotational/reflectional covariance of the 2-D Euler fluxes: evaluating $G$ on a swapped state
equals swapping $F(U)$. -/
theorem euler2DFluxY_swapXY (γ : ℝ) (U : Fin 4 → ℝ) :
    euler2DFluxY γ (euler2DSwapXY U) = euler2DSwapXY (euler2DFluxX γ U) := by
  rw [← euler2DSwapXY_swapXY (euler2DFluxY γ (euler2DSwapXY U)), ← euler2DFluxX_swapXY,
    euler2DSwapXY_swapXY]

@[simp, grind =] theorem euler2DDensity_of1D (U : Fin 3 → ℝ) :
    euler2DDensity (euler2DOf1D U) = euler1DDensity U := rfl
@[simp, grind =] theorem euler2DVelX_of1D (U : Fin 3 → ℝ) :
    euler2DVelX (euler2DOf1D U) = euler1DVelocity U := rfl
@[simp, grind =] theorem euler2DVelY_of1D (U : Fin 3 → ℝ) : euler2DVelY (euler2DOf1D U) = 0 := by
  simp [euler2DVelY, euler2DOf1D]
@[simp, grind =] theorem euler2DPressure_of1D (γ : ℝ) (U : Fin 3 → ℝ) :
    euler2DPressure γ (euler2DOf1D U) = euler1DPressure γ U := by
  rw [euler2DPressure, euler1DPressure, euler2DVelX_of1D, euler2DVelY_of1D]
  simp only [euler2DOf1D, Matrix.cons_val_zero, Matrix.cons_val]; ring
@[simp, grind =] theorem isAdmissibleEuler2D_of1D_iff (γ : ℝ) (U : Fin 3 → ℝ) :
    IsAdmissibleEuler2D γ (euler2DOf1D U) ↔ IsAdmissibleEuler1D γ U := by
  simp [IsAdmissibleEuler2D, IsAdmissibleEuler1D]
@[simp] theorem euler2DOf1D_ofPrim (γ ρ u p : ℝ) :
    euler2DOf1D (euler1DOfPrim γ ρ u p) = euler2DOfPrim γ ρ u 0 p := by
  ext i; fin_cases i <;> simp [euler2DOf1D, euler1DOfPrim, euler2DOfPrim]

/-- Compatibility of the 2-D $x$-flux with the 1-D Euler flux under `euler2DOf1D`. -/
theorem euler2DFluxX_of1D (γ : ℝ) (U : Fin 3 → ℝ) :
    euler2DFluxX γ (euler2DOf1D U) = euler2DOf1D (euler1DFlux γ U) := by
  rw [euler2DFluxX, euler1DFlux, euler2DVelX_of1D, euler2DVelY_of1D, euler2DPressure_of1D]
  ext i; fin_cases i <;> dsimp [euler2DOf1D]
  ring

/-! ### Shu's exact 2-D smooth translating isentropic vortex -/

/-- Radial Gaussian vortex strength $\kappa(x, y) = \tfrac{5}{2 \pi} e^{(1 - x^2 - y^2) / 2}$. -/
noncomputable def vortexKappa (x y : ℝ) : ℝ :=
  (5 / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2)
/-- Initial density $\rho_0(x, y)$ of Shu's 2-D smooth isentropic vortex. -/
noncomputable def vortexDensity0 (γ x y : ℝ) : ℝ :=
  (1 - (γ - 1) * vortexKappa x y ^ 2 / (2 * γ)) ^ (1 / (γ - 1))
/-- Isentropic initial pressure $p_0(x, y) = \rho_0(x, y)^\gamma$ of Shu's 2-D vortex. -/
noncomputable def vortexPressure0 (γ x y : ℝ) : ℝ := vortexDensity0 γ x y ^ γ
/-- Initial $x$-velocity $u_0(x, y) = 1 - \kappa(x, y) y$ of Shu's 2-D vortex. -/
noncomputable def vortexVelX0 (x y : ℝ) : ℝ := 1 - vortexKappa x y * y
/-- Initial $y$-velocity $v_0(x, y) = 1 + \kappa(x, y) x$ of Shu's 2-D vortex. -/
noncomputable def vortexVelY0 (x y : ℝ) : ℝ := 1 + vortexKappa x y * x
/-- Conserved initial state $U_0(x, y)$ of Shu's 2-D smooth isentropic vortex. -/
noncomputable def vortexInitial (γ x y : ℝ) : Fin 4 → ℝ :=
  euler2DOfPrim γ (vortexDensity0 γ x y) (vortexVelX0 x y) (vortexVelY0 x y)
    (vortexPressure0 γ x y)
/-- Exact translating conserved state $U(x, y, t) = U_0(x - t, y - t)$ of Shu's 2-D vortex. -/
noncomputable def vortexExact (γ x y t : ℝ) : Fin 4 → ℝ := vortexInitial γ (x - t) (y - t)

theorem vortexKappa_def (x y : ℝ) :
    vortexKappa x y = (5 / (2 * Real.pi)) * Real.exp ((1 - x ^ 2 - y ^ 2) / 2) := rfl
theorem vortexDensity0_def (γ x y : ℝ) :
    vortexDensity0 γ x y = (1 - (γ - 1) * vortexKappa x y ^ 2 / (2 * γ)) ^ (1 / (γ - 1)) := rfl
theorem vortexPressure0_def (γ x y : ℝ) :
    vortexPressure0 γ x y = vortexDensity0 γ x y ^ γ := rfl
theorem vortexVelX0_def (x y : ℝ) : vortexVelX0 x y = 1 - vortexKappa x y * y := rfl
theorem vortexVelY0_def (x y : ℝ) : vortexVelY0 x y = 1 + vortexKappa x y * x := rfl
theorem vortexInitial_def (γ x y : ℝ) :
    vortexInitial γ x y =
      euler2DOfPrim γ (vortexDensity0 γ x y) (vortexVelX0 x y) (vortexVelY0 x y)
        (vortexPressure0 γ x y) := rfl
theorem vortexExact_def (γ x y t : ℝ) : vortexExact γ x y t = vortexInitial γ (x - t) (y - t) :=
  rfl
@[simp, grind =]
theorem vortexExact_zero (γ x y : ℝ) : vortexExact γ x y 0 = vortexInitial γ x y := by
  simp [vortexExact]

/-- Universal numerical bound $25 e < 8 \pi^2$ ensuring the vortex core never reaches vacuum. -/
theorem twenty_five_mul_exp_one_lt_eight_mul_pi_sq : 25 * Real.exp 1 < 8 * Real.pi ^ 2 := by
  have hexp : 25 * Real.exp 1 < 68 := by linarith [Real.exp_one_lt_d9]
  have hpi2 : 72 < 8 * Real.pi ^ 2 := by nlinarith [Real.pi_gt_three]
  linarith

/-- For every $\gamma > 1$, the non-cavitation inequality $(\gamma - 1) (25 e) < 8 \pi^2 \gamma$
holds unconditionally. -/
theorem vortex_core_bound {γ : ℝ} (hγ : 1 < γ) :
    (γ - 1) * (25 * Real.exp 1) < 8 * Real.pi ^ 2 * γ := by
  have hgm1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hpi2 : 0 < 8 * Real.pi ^ 2 := by positivity
  calc
    (γ - 1) * (25 * Real.exp 1)
        < (γ - 1) * (8 * Real.pi ^ 2) :=
          mul_lt_mul_of_pos_left twenty_five_mul_exp_one_lt_eight_mul_pi_sq hgm1
    _ < γ * (8 * Real.pi ^ 2) := mul_lt_mul_of_pos_right (by linarith) hpi2
    _ = 8 * Real.pi ^ 2 * γ := mul_comm _ _

/-- Specialization of `vortex_core_bound` to diatomic ideal gas ($\gamma = 7 / 5$). -/
theorem vortex_core_bound_seven_fifths :
    ((7 / 5 : ℝ) - 1) * (25 * Real.exp 1) < 8 * Real.pi ^ 2 * (7 / 5) :=
  vortex_core_bound (by norm_num)
/-- Specialization of `vortex_core_bound` to monatomic ideal gas ($\gamma = 5 / 3$). -/
theorem vortex_core_bound_five_thirds :
    ((5 / 3 : ℝ) - 1) * (25 * Real.exp 1) < 8 * Real.pi ^ 2 * (5 / 3) :=
  vortex_core_bound (by norm_num)

private noncomputable def vortexPhi (γ x y : ℝ) : ℝ :=
  1 - (γ - 1) * vortexKappa x y ^ 2 / (2 * γ)

private theorem vortexKappa_sq_le (x y : ℝ) :
    vortexKappa x y ^ 2 ≤ 25 * Real.exp 1 / (4 * Real.pi ^ 2) := by
  have hexp_sq : Real.exp ((1 - x ^ 2 - y ^ 2) / 2) ^ 2 = Real.exp (1 - x ^ 2 - y ^ 2) := by
    rw [sq, ← Real.exp_add]; ring_nf
  have hexp_le : Real.exp (1 - x ^ 2 - y ^ 2) ≤ Real.exp 1 :=
    Real.exp_le_exp.mpr (by nlinarith [sq_nonneg x, sq_nonneg y])
  calc
    vortexKappa x y ^ 2
        = 25 / (4 * Real.pi ^ 2) * Real.exp (1 - x ^ 2 - y ^ 2) := by
          rw [← hexp_sq]; unfold vortexKappa; ring
    _ ≤ 25 / (4 * Real.pi ^ 2) * Real.exp 1 := mul_le_mul_of_nonneg_left hexp_le (by positivity)
    _ = 25 * Real.exp 1 / (4 * Real.pi ^ 2) := by ring

/-- Strict positivity of $1 - \frac{(\gamma - 1) \kappa(x, y)^2}{2 \gamma}$ under the explicit
core bound $(\gamma - 1) (25 e) < 8 \pi^2 \gamma$. -/
theorem vortex_core_factor_pos_of_bound {γ : ℝ} (hγ : 1 < γ)
    (hbound : (γ - 1) * (25 * Real.exp 1) < 8 * Real.pi ^ 2 * γ) (x y : ℝ) :
    0 < 1 - (γ - 1) * vortexKappa x y ^ 2 / (2 * γ) := by
  have hgm1 : 0 < γ - 1 := sub_pos.mpr hγ
  have hγ0 : 0 < γ := by linarith
  have hden : 0 < 8 * Real.pi ^ 2 * γ := by positivity
  have hle : (γ - 1) * vortexKappa x y ^ 2 / (2 * γ) ≤
      (γ - 1) * (25 * Real.exp 1) / (8 * Real.pi ^ 2 * γ) :=
    calc
      (γ - 1) * vortexKappa x y ^ 2 / (2 * γ) = (γ - 1) / (2 * γ) * vortexKappa x y ^ 2 := by ring
      _ ≤ (γ - 1) / (2 * γ) * (25 * Real.exp 1 / (4 * Real.pi ^ 2)) :=
            mul_le_mul_of_nonneg_left (vortexKappa_sq_le x y) (by positivity)
      _ = (γ - 1) * (25 * Real.exp 1) / (8 * Real.pi ^ 2 * γ) := by ring
  linarith [(div_lt_one hden).mpr hbound]

/-- Strict positivity of $1 - \frac{(\gamma - 1) \kappa(x, y)^2}{2 \gamma}$ for all $\gamma > 1$
and $(x, y) \in \mathbb{R}^2$. -/
theorem vortex_core_factor_pos {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    0 < 1 - (γ - 1) * vortexKappa x y ^ 2 / (2 * γ) :=
  vortex_core_factor_pos_of_bound hγ (vortex_core_bound hγ) x y
/-- Strict positivity of `vortexDensity0` for all $\gamma > 1$ and $(x, y) \in \mathbb{R}^2$. -/
theorem vortexDensity0_pos {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) : 0 < vortexDensity0 γ x y :=
  Real.rpow_pos_of_pos (vortex_core_factor_pos hγ x y) _
/-- Strict positivity of `vortexPressure0` for all $\gamma > 1$ and $(x, y) \in \mathbb{R}^2$. -/
theorem vortexPressure0_pos {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) : 0 < vortexPressure0 γ x y :=
  Real.rpow_pos_of_pos (vortexDensity0_pos hγ x y) _

/-- Physical admissibility of `vortexInitial` everywhere on $\mathbb{R}^2$ for $\gamma > 1$. -/
theorem isAdmissibleEuler2D_vortexInitial {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    IsAdmissibleEuler2D γ (vortexInitial γ x y) :=
  (isAdmissibleEuler2D_ofPrim_iff _ _ _ _ _).mpr
    ⟨hγ, vortexDensity0_pos hγ x y, vortexPressure0_pos hγ x y⟩
/-- Physical admissibility of `vortexExact` everywhere on $\mathbb{R}^2 \times \mathbb{R}$ for
$\gamma > 1$. -/
theorem isAdmissibleEuler2D_vortexExact {γ : ℝ} (hγ : 1 < γ) (x y t : ℝ) :
    IsAdmissibleEuler2D γ (vortexExact γ x y t) :=
  isAdmissibleEuler2D_vortexInitial hγ (x - t) (y - t)

private theorem vortexPressure0_eq_phi_mul_density0 {γ : ℝ} (hγ : 1 < γ) (x y : ℝ) :
    vortexPressure0 γ x y = vortexPhi γ x y * vortexDensity0 γ x y := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hΦ : 0 < vortexPhi γ x y := vortex_core_factor_pos hγ x y
  unfold vortexPressure0 vortexDensity0 vortexPhi at *
  rw [← Real.rpow_mul hΦ.le, show 1 / (γ - 1) * γ = 1 + 1 / (γ - 1) by field_simp [hgm1]; ring,
    Real.rpow_add hΦ, Real.rpow_one]

private theorem hasDerivAt_fun_sq {f : ℝ → ℝ} {f' s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun τ ↦ f τ ^ 2) (2 * f s * f') s :=
  ((hf.fun_mul hf).congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ sq (f τ))).congr_deriv
    (by ring)

private theorem hasDerivAt_vortexKappa_comp {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexKappa (a τ) (b τ))
      (-(a s * a' + b s * b') * vortexKappa (a s) (b s)) s := by
  have hquad : HasDerivAt (fun τ ↦ (1 - a τ ^ 2 - b τ ^ 2) / 2) (-(a s * a' + b s * b')) s :=
    ((((hasDerivAt_const s (1 : ℝ)).fun_sub (hasDerivAt_fun_sq ha)).fun_sub
      (hasDerivAt_fun_sq hb)).div_const 2).congr_deriv (by ring)
  exact (hquad.exp.const_mul (5 / (2 * Real.pi))).congr_deriv (by unfold vortexKappa; ring)

private theorem hasDerivAt_vortexPhi_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexPhi γ (a τ) (b τ))
      (((γ - 1) / γ) * (a s * a' + b s * b') * vortexKappa (a s) (b s) ^ 2) s := by
  have hγ0 : γ ≠ 0 := by linarith
  have hκ2 := hasDerivAt_fun_sq (hasDerivAt_vortexKappa_comp ha hb)
  have hterm := (hκ2.const_mul (γ - 1)).div_const (2 * γ)
  exact ((hasDerivAt_const s (1 : ℝ)).fun_sub hterm).congr_deriv (by field_simp [hγ0]; ring)

private theorem hasDerivAt_vortexDensity0_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexDensity0 γ (a τ) (b τ))
      ((a s * a' + b s * b') *
        (vortexKappa (a s) (b s) ^ 2 * vortexDensity0 γ (a s) (b s) /
          (γ * vortexPhi γ (a s) (b s)))) s := by
  have hgm1 : γ - 1 ≠ 0 := sub_ne_zero.mpr hγ.ne'
  have hγ0 : γ ≠ 0 := by linarith
  have hΦ_pos : 0 < vortexPhi γ (a s) (b s) := vortex_core_factor_pos hγ (a s) (b s)
  have hrpow := HasDerivAt.rpow_const (p := 1 / (γ - 1)) (hasDerivAt_vortexPhi_comp hγ ha hb)
    (Or.inl hΦ_pos.ne')
  refine hrpow.congr_deriv ?_
  rw [Real.rpow_sub_one hΦ_pos.ne' (1 / (γ - 1))]
  change _ = (a s * a' + b s * b') *
    (vortexKappa (a s) (b s) ^ 2 * (vortexPhi γ (a s) (b s) ^ (1 / (γ - 1))) /
      (γ * vortexPhi γ (a s) (b s)))
  field_simp [hgm1, hγ0, hΦ_pos.ne']

private theorem hasDerivAt_vortexPressure0_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexPressure0 γ (a τ) (b τ))
      ((a s * a' + b s * b') * vortexKappa (a s) (b s) ^ 2 * vortexDensity0 γ (a s) (b s)) s := by
  have hγ0 : γ ≠ 0 := by linarith
  have hΦ_pos : 0 < vortexPhi γ (a s) (b s) := vortex_core_factor_pos hγ (a s) (b s)
  have hΦ := hasDerivAt_vortexPhi_comp hγ ha hb
  have hprod := hΦ.fun_mul (hasDerivAt_vortexDensity0_comp hγ ha hb)
  refine (hprod.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦
    vortexPressure0_eq_phi_mul_density0 hγ (a τ) (b τ))).congr_deriv ?_
  field_simp [hγ0, hΦ_pos.ne']; ring

private theorem hasDerivAt_vortexVelX0_comp {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexVelX0 (a τ) (b τ))
      ((a s * a' + b s * b') * vortexKappa (a s) (b s) * b s - vortexKappa (a s) (b s) * b') s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_sub
    ((hasDerivAt_vortexKappa_comp ha hb).fun_mul hb)).congr_deriv (by ring)

private theorem hasDerivAt_vortexVelY0_comp {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexVelY0 (a τ) (b τ))
      (-(a s * a' + b s * b') * vortexKappa (a s) (b s) * a s + vortexKappa (a s) (b s) * a') s :=
  ((hasDerivAt_const s (1 : ℝ)).fun_add
    ((hasDerivAt_vortexKappa_comp ha hb).fun_mul ha)).congr_deriv (by ring)

private noncomputable def vortexStateDeriv (γ X Y a' b' : ℝ) : Fin 4 → ℝ :=
  let κ := vortexKappa X Y; let Φ := vortexPhi γ X Y; let ρ := vortexDensity0 γ X Y
  let u := vortexVelX0 X Y; let v := vortexVelY0 X Y; let q' := X * a' + Y * b'
  let ρ' := q' * (κ ^ 2 * ρ / (γ * Φ)); let p' := q' * κ ^ 2 * ρ
  let u' := q' * κ * Y - κ * b'; let v' := -q' * κ * X + κ * a'
  ![ρ', ρ' * u + ρ * u', ρ' * v + ρ * v',
    p' / (γ - 1) + (1 / 2 : ℝ) * ρ' * (u ^ 2 + v ^ 2) + ρ * (u * u' + v * v')]

private noncomputable def vortexFluxXDeriv (γ X Y a' b' : ℝ) : Fin 4 → ℝ :=
  let κ := vortexKappa X Y; let Φ := vortexPhi γ X Y; let ρ := vortexDensity0 γ X Y
  let p := vortexPressure0 γ X Y; let u := vortexVelX0 X Y; let v := vortexVelY0 X Y
  let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2); let q' := X * a' + Y * b'
  let ρ' := q' * (κ ^ 2 * ρ / (γ * Φ)); let p' := q' * κ ^ 2 * ρ
  let u' := q' * κ * Y - κ * b'; let v' := -q' * κ * X + κ * a'
  let E' := p' / (γ - 1) + (1 / 2 : ℝ) * ρ' * (u ^ 2 + v ^ 2) + ρ * (u * u' + v * v')
  ![ρ' * u + ρ * u', ρ' * u ^ 2 + ρ * (2 * u * u') + p',
    (ρ' * u + ρ * u') * v + ρ * u * v', u' * (E + p) + u * (E' + p')]

private noncomputable def vortexFluxYDeriv (γ X Y a' b' : ℝ) : Fin 4 → ℝ :=
  let κ := vortexKappa X Y; let Φ := vortexPhi γ X Y; let ρ := vortexDensity0 γ X Y
  let p := vortexPressure0 γ X Y; let u := vortexVelX0 X Y; let v := vortexVelY0 X Y
  let E := p / (γ - 1) + (1 / 2 : ℝ) * ρ * (u ^ 2 + v ^ 2); let q' := X * a' + Y * b'
  let ρ' := q' * (κ ^ 2 * ρ / (γ * Φ)); let p' := q' * κ ^ 2 * ρ
  let u' := q' * κ * Y - κ * b'; let v' := -q' * κ * X + κ * a'
  let E' := p' / (γ - 1) + (1 / 2 : ℝ) * ρ' * (u ^ 2 + v ^ 2) + ρ * (u * u' + v * v')
  ![ρ' * v + ρ * v', (ρ' * u + ρ * u') * v + ρ * u * v',
    ρ' * v ^ 2 + ρ * (2 * v * v') + p', v' * (E + p) + v * (E' + p')]

private theorem hasDerivAt_vortexEnergy0_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexInitial γ (a τ) (b τ) 3)
      (vortexStateDeriv γ (a s) (b s) a' b' 3) s :=
  (((hasDerivAt_vortexPressure0_comp hγ ha hb).div_const (γ - 1)).fun_add
    (((hasDerivAt_vortexDensity0_comp hγ ha hb).const_mul (1 / 2 : ℝ)).fun_mul
      ((hasDerivAt_fun_sq (hasDerivAt_vortexVelX0_comp ha hb)).fun_add
        (hasDerivAt_fun_sq (hasDerivAt_vortexVelY0_comp ha hb))))).congr_deriv
    (by dsimp [vortexStateDeriv]; ring)

private theorem hasDerivAt_vortexInitial_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ vortexInitial γ (a τ) (b τ))
      (vortexStateDeriv γ (a s) (b s) a' b') s := by
  rw [hasDerivAt_pi]; intro m
  have hρ := hasDerivAt_vortexDensity0_comp hγ ha hb
  fin_cases m
  · exact hρ
  · exact (hρ.fun_mul (hasDerivAt_vortexVelX0_comp ha hb)).congr_deriv (by dsimp [vortexStateDeriv])
  · exact (hρ.fun_mul (hasDerivAt_vortexVelY0_comp ha hb)).congr_deriv (by dsimp [vortexStateDeriv])
  · exact hasDerivAt_vortexEnergy0_comp hγ ha hb

private theorem hasDerivAt_euler2DFluxX_of_prim {γ : ℝ} (hγ : 1 < γ)
    {ρ u v p : ℝ → ℝ} {ρ' u' v' p' s : ℝ} (hρ_pos : ∀ τ, 0 < ρ τ)
    (hρ : HasDerivAt ρ ρ' s) (hu : HasDerivAt u u' s)
    (hv : HasDerivAt v v' s) (hp : HasDerivAt p p' s) :
    HasDerivAt (fun τ ↦ euler2DFluxX γ (euler2DOfPrim γ (ρ τ) (u τ) (v τ) (p τ)))
      ![ρ' * u s + ρ s * u', ρ' * u s ^ 2 + ρ s * (2 * u s * u') + p',
        (ρ' * u s + ρ s * u') * v s + ρ s * u s * v',
        u' * (p s / (γ - 1) + (1 / 2 : ℝ) * ρ s * (u s ^ 2 + v s ^ 2) + p s) +
          u s * (p' / (γ - 1) + (1 / 2 : ℝ) * ρ' * (u s ^ 2 + v s ^ 2) +
            ρ s * (u s * u' + v s * v') + p')] s := by
  have heq : (fun τ ↦ euler2DFluxX γ (euler2DOfPrim γ (ρ τ) (u τ) (v τ) (p τ))) = fun τ ↦
      ![ρ τ * u τ, ρ τ * u τ ^ 2 + p τ, ρ τ * u τ * v τ,
        u τ * (p τ / (γ - 1) + (1 / 2 : ℝ) * ρ τ * (u τ ^ 2 + v τ ^ 2) + p τ)] :=
    funext fun τ ↦ euler2DFluxX_ofPrim hγ.ne' (hρ_pos τ).ne' _ _ _
  rw [heq, hasDerivAt_pi]; intro m
  have hE := (hp.div_const (γ - 1)).fun_add
    ((hρ.const_mul (1 / 2 : ℝ)).fun_mul ((hasDerivAt_fun_sq hu).fun_add (hasDerivAt_fun_sq hv)))
  fin_cases m
  · exact (hρ.fun_mul hu).congr_deriv (by dsimp)
  · exact ((hρ.fun_mul (hasDerivAt_fun_sq hu)).fun_add hp).congr_deriv (by dsimp)
  · exact ((hρ.fun_mul hu).fun_mul hv).congr_deriv (by dsimp)
  · exact (hu.fun_mul (hE.fun_add hp)).congr_deriv (by dsimp; ring)

private theorem hasDerivAt_vortexFluxX_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ euler2DFluxX γ (vortexInitial γ (a τ) (b τ)))
      (vortexFluxXDeriv γ (a s) (b s) a' b') s :=
  (hasDerivAt_euler2DFluxX_of_prim hγ (fun τ ↦ vortexDensity0_pos hγ (a τ) (b τ))
    (hasDerivAt_vortexDensity0_comp hγ ha hb) (hasDerivAt_vortexVelX0_comp ha hb)
    (hasDerivAt_vortexVelY0_comp ha hb) (hasDerivAt_vortexPressure0_comp hγ ha hb)).congr_deriv
    (by ext m; fin_cases m <;> dsimp [vortexFluxXDeriv])

private theorem hasDerivAt_vortexFluxY_comp {γ : ℝ} (hγ : 1 < γ) {a b : ℝ → ℝ} {a' b' s : ℝ}
    (ha : HasDerivAt a a' s) (hb : HasDerivAt b b' s) :
    HasDerivAt (fun τ ↦ euler2DFluxY γ (vortexInitial γ (a τ) (b τ)))
      (vortexFluxYDeriv γ (a s) (b s) a' b') s := by
  have hswap := hasDerivAt_euler2DFluxX_of_prim hγ (fun τ ↦ vortexDensity0_pos hγ (a τ) (b τ))
    (hasDerivAt_vortexDensity0_comp hγ ha hb) (hasDerivAt_vortexVelY0_comp ha hb)
    (hasDerivAt_vortexVelX0_comp ha hb) (hasDerivAt_vortexPressure0_comp hγ ha hb)
  rw [hasDerivAt_pi] at hswap ⊢; intro m
  have heq : ∀ τ, euler2DFluxY γ (vortexInitial γ (a τ) (b τ)) =
      euler2DSwapXY (euler2DFluxX γ
        (euler2DOfPrim γ (vortexDensity0 γ (a τ) (b τ)) (vortexVelY0 (a τ) (b τ))
          (vortexVelX0 (a τ) (b τ)) (vortexPressure0 γ (a τ) (b τ)))) := fun τ ↦ by
    rw [← euler2DSwapXY_ofPrim, euler2DFluxX_swapXY, euler2DSwapXY_swapXY, vortexInitial]
  simp_rw [heq]
  fin_cases m
  · exact (hswap 0).congr_deriv (by dsimp [vortexFluxYDeriv])
  · exact (hswap 2).congr_deriv (by dsimp [vortexFluxYDeriv]; ring)
  · exact (hswap 1).congr_deriv (by dsimp [vortexFluxYDeriv])
  · exact (hswap 3).congr_deriv (by dsimp [vortexFluxYDeriv]; ring)

/-- Shu's smooth translating isentropic vortex $U(x, y, t) = U_0(x - t, y - t)$ is an exact
classical solution of the 2-D compressible Euler conservation laws on all of
$\mathbb{R}^2 \times \mathbb{R}$ for every $\gamma > 1$. -/
theorem isClassicalConservationLaw2D_vortexExact {γ : ℝ} (hγ : 1 < γ) :
    IsClassicalConservationLaw2D (euler2DFluxX γ) (euler2DFluxY γ) (vortexExact γ) := by
  have hat : ∀ x t : ℝ, HasDerivAt (fun τ : ℝ ↦ x - τ) (-1) t := fun x t ↦
    ((hasDerivAt_const t x).fun_sub (hasDerivAt_id t)).congr_deriv (by ring)
  have hax : ∀ x t : ℝ, HasDerivAt (fun ξ : ℝ ↦ ξ - t) 1 x := fun x t ↦
    ((hasDerivAt_id x).fun_sub (hasDerivAt_const x t)).congr_deriv (by ring)
  have hconst : ∀ c s : ℝ, HasDerivAt (fun _ : ℝ ↦ c) 0 s := fun c s ↦ hasDerivAt_const s c
  refine ⟨fun x y t ↦ (hasDerivAt_vortexInitial_comp hγ (hat x t) (hat y t)).differentiableAt,
    fun y t x ↦ (hasDerivAt_vortexFluxX_comp hγ (hax x t) (hconst (y - t) x)).differentiableAt,
    fun x t y ↦ (hasDerivAt_vortexFluxY_comp hγ (hconst (x - t) y) (hax y t)).differentiableAt,
    fun x y t m ↦ ?_⟩
  have hdt := (hasDerivAt_pi.mp (hasDerivAt_vortexInitial_comp hγ (hat x t) (hat y t)) m).deriv
  have hdx :=
    (hasDerivAt_pi.mp (hasDerivAt_vortexFluxX_comp hγ (hax x t) (hconst (y - t) x)) m).deriv
  have hdy :=
    (hasDerivAt_pi.mp (hasDerivAt_vortexFluxY_comp hγ (hconst (x - t) y) (hax y t)) m).deriv
  dsimp [vortexExact]; rw [hdt, hdx, hdy]
  have halg : ∀ i : Fin 4, vortexStateDeriv γ (x - t) (y - t) (-1) (-1) i +
      vortexFluxXDeriv γ (x - t) (y - t) 1 0 i +
      vortexFluxYDeriv γ (x - t) (y - t) 0 1 i = 0 := by
    intro i; fin_cases i
    · change vortexStateDeriv γ (x - t) (y - t) (-1) (-1) 0 +
        vortexFluxXDeriv γ (x - t) (y - t) 1 0 0 + vortexFluxYDeriv γ (x - t) (y - t) 0 1 0 = 0
      dsimp [vortexStateDeriv, vortexFluxXDeriv, vortexFluxYDeriv, vortexVelX0, vortexVelY0]; ring
    · change vortexStateDeriv γ (x - t) (y - t) (-1) (-1) 1 +
        vortexFluxXDeriv γ (x - t) (y - t) 1 0 1 + vortexFluxYDeriv γ (x - t) (y - t) 0 1 1 = 0
      dsimp [vortexStateDeriv, vortexFluxXDeriv, vortexFluxYDeriv, vortexVelX0, vortexVelY0]; ring
    · change vortexStateDeriv γ (x - t) (y - t) (-1) (-1) 2 +
        vortexFluxXDeriv γ (x - t) (y - t) 1 0 2 + vortexFluxYDeriv γ (x - t) (y - t) 0 1 2 = 0
      dsimp [vortexStateDeriv, vortexFluxXDeriv, vortexFluxYDeriv, vortexVelX0, vortexVelY0]; ring
    · change vortexStateDeriv γ (x - t) (y - t) (-1) (-1) 3 +
        vortexFluxXDeriv γ (x - t) (y - t) 1 0 3 + vortexFluxYDeriv γ (x - t) (y - t) 0 1 3 = 0
      dsimp [vortexStateDeriv, vortexFluxXDeriv, vortexFluxYDeriv, vortexVelX0, vortexVelY0]; ring
  exact halg m

/-! ### Benchmark configurations and gravitational Rayleigh–Taylor balance law -/

/-- Initial conserved state for the 1-D Titarev–Toro shock-entropy benchmark ($\gamma = 7 / 5$). -/
noncomputable def titarevToroInitial (x : ℝ) : Fin 3 → ℝ :=
  if x < -4.5 then euler1DOfPrim (7 / 5) 1.51695 0.523346 1.805
  else euler1DOfPrim (7 / 5) (1 + 0.1 * Real.sin (20 * x)) 0 1
theorem titarevToroInitial_def (x : ℝ) : titarevToroInitial x =
    if x < -4.5 then euler1DOfPrim (7 / 5) 1.51695 0.523346 1.805
    else euler1DOfPrim (7 / 5) (1 + 0.1 * Real.sin (20 * x)) 0 1 := rfl
/-- Left-state formula for `titarevToroInitial` on $x < -4.5$. -/
theorem titarevToroInitial_of_lt {x : ℝ} (hx : x < -4.5) :
    titarevToroInitial x = euler1DOfPrim (7 / 5) 1.51695 0.523346 1.805 := by
  unfold titarevToroInitial; split_ifs; rfl
/-- Right-state formula for `titarevToroInitial` on $x \ge -4.5$. -/
theorem titarevToroInitial_of_ge {x : ℝ} (hx : -4.5 ≤ x) :
    titarevToroInitial x = euler1DOfPrim (7 / 5) (1 + 0.1 * Real.sin (20 * x)) 0 1 := by
  unfold titarevToroInitial; split_ifs with hlt <;> [linarith; rfl]
/-- Physical admissibility of `titarevToroInitial` everywhere on $\mathbb{R}$. -/
theorem isAdmissibleEuler1D_titarevToroInitial (x : ℝ) :
    IsAdmissibleEuler1D (7 / 5) (titarevToroInitial x) := by
  unfold titarevToroInitial; split_ifs <;> rw [isAdmissibleEuler1D_ofPrim_iff]
  · norm_num
  · exact ⟨by norm_num, by linarith [Real.neg_one_le_sin (20 * x)], by norm_num⟩

/-- Initial conserved state for the 1-D Woodward–Colella blast-wave benchmark ($\gamma = 7 / 5$). -/
noncomputable def blastWaveInitial (x : ℝ) : Fin 3 → ℝ :=
  if x < 0.1 then euler1DOfPrim (7 / 5) 1 0 1000
  else if x ≤ 0.9 then euler1DOfPrim (7 / 5) 1 0 0.01 else euler1DOfPrim (7 / 5) 1 0 100
theorem blastWaveInitial_def (x : ℝ) : blastWaveInitial x =
    if x < 0.1 then euler1DOfPrim (7 / 5) 1 0 1000
    else if x ≤ 0.9 then euler1DOfPrim (7 / 5) 1 0 0.01 else euler1DOfPrim (7 / 5) 1 0 100 := rfl
/-- Physical admissibility of `blastWaveInitial` everywhere on $\mathbb{R}$. -/
theorem isAdmissibleEuler1D_blastWaveInitial (x : ℝ) :
    IsAdmissibleEuler1D (7 / 5) (blastWaveInitial x) := by
  unfold blastWaveInitial; split_ifs <;> rw [isAdmissibleEuler1D_ofPrim_iff] <;> norm_num
@[simp] theorem euler1DDensity_blastWaveInitial (x : ℝ) :
    euler1DDensity (blastWaveInitial x) = 1 := by unfold blastWaveInitial; split_ifs <;> simp
@[simp] theorem euler1DVelocity_blastWaveInitial (x : ℝ) :
    euler1DVelocity (blastWaveInitial x) = 0 := by unfold blastWaveInitial; split_ifs <;> simp
/-- Left-to-middle pressure ratio $1000 / 0.01 = 10^5$ in `blastWaveInitial`. -/
theorem blastWaveInitial_left_pressure_ratio {x₁ x₂ : ℝ} (hx₁ : x₁ < 0.1) (hx₂_lo : 0.1 ≤ x₂)
    (hx₂_hi : x₂ ≤ 0.9) : euler1DPressure (7 / 5) (blastWaveInitial x₁) /
      euler1DPressure (7 / 5) (blastWaveInitial x₂) = 10 ^ 5 := by
  have h1 : blastWaveInitial x₁ = euler1DOfPrim (7 / 5) 1 0 1000 := by
    unfold blastWaveInitial; split_ifs; rfl
  have h2 : blastWaveInitial x₂ = euler1DOfPrim (7 / 5) 1 0 0.01 := by
    unfold blastWaveInitial; split_ifs <;> first | rfl | linarith
  rw [h1, h2, euler1DPressure_ofPrim (by norm_num), euler1DPressure_ofPrim (by norm_num)]; norm_num
/-- Right-to-middle pressure ratio $100 / 0.01 = 10^4$ in `blastWaveInitial`. -/
theorem blastWaveInitial_right_pressure_ratio {x₂ x₃ : ℝ} (hx₂_lo : 0.1 ≤ x₂) (hx₂_hi : x₂ ≤ 0.9)
    (hx₃ : 0.9 < x₃) : euler1DPressure (7 / 5) (blastWaveInitial x₃) /
      euler1DPressure (7 / 5) (blastWaveInitial x₂) = 10 ^ 4 := by
  have h3 : blastWaveInitial x₃ = euler1DOfPrim (7 / 5) 1 0 100 := by
    unfold blastWaveInitial; split_ifs <;> first | rfl | linarith
  have h2 : blastWaveInitial x₂ = euler1DOfPrim (7 / 5) 1 0 0.01 := by
    unfold blastWaveInitial; split_ifs <;> first | rfl | linarith
  rw [h3, h2, euler1DPressure_ofPrim (by norm_num), euler1DPressure_ofPrim (by norm_num)]; norm_num

/-- Initial conserved state for the 2-D four-shock Riemann benchmark ($\gamma = 7 / 5$). -/
noncomputable def riemann2DConfig3Initial (x y : ℝ) : Fin 4 → ℝ :=
  if 1 < x then
    if 1 < y then euler2DOfPrim (7 / 5) 1.5 0 0 1.5 else euler2DOfPrim (7 / 5) 0.5323 0 1.206 0.3
  else if 1 < y then euler2DOfPrim (7 / 5) 0.5323 1.206 0 0.3
    else euler2DOfPrim (7 / 5) 0.138 1.206 1.206 0.029
theorem riemann2DConfig3Initial_def (x y : ℝ) : riemann2DConfig3Initial x y =
    if 1 < x then
      if 1 < y then euler2DOfPrim (7 / 5) 1.5 0 0 1.5 else euler2DOfPrim (7 / 5) 0.5323 0 1.206 0.3
    else if 1 < y then euler2DOfPrim (7 / 5) 0.5323 1.206 0 0.3
      else euler2DOfPrim (7 / 5) 0.138 1.206 1.206 0.029 := rfl
/-- Physical admissibility of `riemann2DConfig3Initial` everywhere on $\mathbb{R}^2$. -/
theorem isAdmissibleEuler2D_riemann2DConfig3Initial (x y : ℝ) :
    IsAdmissibleEuler2D (7 / 5) (riemann2DConfig3Initial x y) := by
  unfold riemann2DConfig3Initial; split_ifs <;> rw [isAdmissibleEuler2D_ofPrim_iff] <;> norm_num
/-- Diagonal reflection symmetry of `riemann2DConfig3Initial` across $y = x$. -/
theorem riemann2DConfig3Initial_swap (x y : ℝ) :
    riemann2DConfig3Initial y x = euler2DSwapXY (riemann2DConfig3Initial x y) := by
  unfold riemann2DConfig3Initial; split_ifs <;> simp

/-- Initial conserved state for the 2-D four-contact Riemann benchmark ($\gamma = 7 / 5$). -/
noncomputable def riemann2DConfig6Initial (x y : ℝ) : Fin 4 → ℝ :=
  if 0.5 < x then
    if 0.5 < y then euler2DOfPrim (7 / 5) 1 0.75 (-0.5) 1
    else euler2DOfPrim (7 / 5) 3 (-0.75) (-0.5) 1
  else if 0.5 < y then euler2DOfPrim (7 / 5) 2 0.75 0.5 1
    else euler2DOfPrim (7 / 5) 1 (-0.75) 0.5 1
theorem riemann2DConfig6Initial_def (x y : ℝ) : riemann2DConfig6Initial x y =
    if 0.5 < x then
      if 0.5 < y then euler2DOfPrim (7 / 5) 1 0.75 (-0.5) 1
      else euler2DOfPrim (7 / 5) 3 (-0.75) (-0.5) 1
    else if 0.5 < y then euler2DOfPrim (7 / 5) 2 0.75 0.5 1
      else euler2DOfPrim (7 / 5) 1 (-0.75) 0.5 1 := rfl
/-- Physical admissibility of `riemann2DConfig6Initial` everywhere on $\mathbb{R}^2$. -/
theorem isAdmissibleEuler2D_riemann2DConfig6Initial (x y : ℝ) :
    IsAdmissibleEuler2D (7 / 5) (riemann2DConfig6Initial x y) := by
  unfold riemann2DConfig6Initial; split_ifs <;> rw [isAdmissibleEuler2D_ofPrim_iff] <;> norm_num
@[simp] theorem euler2DPressure_riemann2DConfig6Initial (x y : ℝ) :
    euler2DPressure (7 / 5) (riemann2DConfig6Initial x y) = 1 := by
  unfold riemann2DConfig6Initial; split_ifs <;> exact euler2DPressure_ofPrim (by norm_num) _ _ _ _

/-- Initial conserved state for the 2-D Liska–Wendroff implosion benchmark ($\gamma = 7 / 5$). -/
noncomputable def implosion2DInitial (x y : ℝ) : Fin 4 → ℝ :=
  if |x| + |y| < 0.15 then euler2DOfPrim (7 / 5) 0.125 0 0 0.14 else euler2DOfPrim (7 / 5) 1 0 0 1
theorem implosion2DInitial_def (x y : ℝ) : implosion2DInitial x y =
    if |x| + |y| < 0.15 then euler2DOfPrim (7 / 5) 0.125 0 0 0.14
    else euler2DOfPrim (7 / 5) 1 0 0 1 := rfl
/-- Physical admissibility of `implosion2DInitial` everywhere on $\mathbb{R}^2$. -/
theorem isAdmissibleEuler2D_implosion2DInitial (x y : ℝ) :
    IsAdmissibleEuler2D (7 / 5) (implosion2DInitial x y) := by
  unfold implosion2DInitial; split_ifs <;> rw [isAdmissibleEuler2D_ofPrim_iff] <;> norm_num
/-- Diagonal reflection symmetry $U_0(y, x) = \mathrm{swap}_{xy}(U_0(x, y))$ of
`implosion2DInitial`. -/
theorem implosion2DInitial_swap (x y : ℝ) :
    implosion2DInitial y x = euler2DSwapXY (implosion2DInitial x y) := by
  unfold implosion2DInitial; rw [add_comm |y| |x|]; split_ifs <;> simp

/-- Gravitational source vector $S(U) = (0, 0, \rho, \rho v)^\top$ acting in the positive
$y$-direction for the 2-D Rayleigh–Taylor instability balance law. -/
def rayleighTaylorSource (U : Fin 4 → ℝ) : Fin 4 → ℝ := ![0, 0, U 0, U 2]
theorem rayleighTaylorSource_def (U : Fin 4 → ℝ) : rayleighTaylorSource U = ![0, 0, U 0, U 2] := rfl
/-- Piecewise initial density $\rho_0(y)$ ($2$ for $y < 1 / 2$ and $1$ for $y \ge 1 / 2$) in the
Rayleigh–Taylor instability benchmark. -/
noncomputable def rayleighTaylorDensity0 (y : ℝ) : ℝ := if y < 0.5 then 2 else 1
/-- Piecewise hydrostatic pressure $p_0(y)$ ($2 y + 1$ for $y < 1 / 2$ and $y + 1.5$ for
$y \ge 1 / 2$) in the Rayleigh–Taylor instability benchmark. -/
noncomputable def rayleighTaylorPressure0 (y : ℝ) : ℝ := if y < 0.5 then 2 * y + 1 else y + 1.5
/-- Unperturbed hydrostatic background state $(\rho_0(y), 0, 0, p_0(y))$ ($\gamma = 5 / 3$) for
the Rayleigh–Taylor instability balance law. -/
noncomputable def rayleighTaylorHydrostatic (_x y : ℝ) : Fin 4 → ℝ :=
  euler2DOfPrim (5 / 3) (rayleighTaylorDensity0 y) 0 0 (rayleighTaylorPressure0 y)
/-- Perturbed initial conserved state for the 2-D Rayleigh–Taylor instability benchmark
($\gamma = 5 / 3$), with vertical velocity perturbation $-0.025 c(y) \cos(8 \pi x)$. -/
noncomputable def rayleighTaylorInitial (x y : ℝ) : Fin 4 → ℝ :=
  let ρ := rayleighTaylorDensity0 y; let p := rayleighTaylorPressure0 y
  euler2DOfPrim (5 / 3) ρ 0 (-0.025 * Real.sqrt ((5 / 3) * p / ρ) * Real.cos (8 * Real.pi * x)) p

theorem rayleighTaylorDensity0_def (y : ℝ) :
    rayleighTaylorDensity0 y = if y < 0.5 then 2 else 1 := rfl
theorem rayleighTaylorPressure0_def (y : ℝ) :
    rayleighTaylorPressure0 y = if y < 0.5 then 2 * y + 1 else y + 1.5 := rfl
theorem rayleighTaylorHydrostatic_def (x y : ℝ) : rayleighTaylorHydrostatic x y =
    euler2DOfPrim (5 / 3) (rayleighTaylorDensity0 y) 0 0 (rayleighTaylorPressure0 y) := rfl
theorem rayleighTaylorInitial_def (x y : ℝ) : rayleighTaylorInitial x y =
    euler2DOfPrim (5 / 3) (rayleighTaylorDensity0 y) 0
      (-0.025 * Real.sqrt ((5 / 3) * rayleighTaylorPressure0 y / rayleighTaylorDensity0 y) *
        Real.cos (8 * Real.pi * x)) (rayleighTaylorPressure0 y) := rfl

/-- Strict positivity of `rayleighTaylorDensity0` everywhere on $\mathbb{R}$. -/
theorem rayleighTaylorDensity0_pos (y : ℝ) : 0 < rayleighTaylorDensity0 y := by
  unfold rayleighTaylorDensity0; split_ifs <;> norm_num
/-- Strict positivity of `rayleighTaylorPressure0` for all $y \ge 0$. -/
theorem rayleighTaylorPressure0_pos {y : ℝ} (hy : 0 ≤ y) : 0 < rayleighTaylorPressure0 y := by
  unfold rayleighTaylorPressure0; split_ifs <;> linarith
/-- Admissibility of `rayleighTaylorHydrostatic` for all $x \in \mathbb{R}$ and $y \ge 0$. -/
theorem isAdmissibleEuler2D_rayleighTaylorHydrostatic (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IsAdmissibleEuler2D (5 / 3) (rayleighTaylorHydrostatic x y) :=
  (isAdmissibleEuler2D_ofPrim_iff _ _ _ _ _).mpr
    ⟨by norm_num, rayleighTaylorDensity0_pos y, rayleighTaylorPressure0_pos hy⟩
/-- Admissibility of `rayleighTaylorInitial` for all $x \in \mathbb{R}$ and $y \ge 0$. -/
theorem isAdmissibleEuler2D_rayleighTaylorInitial (x : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    IsAdmissibleEuler2D (5 / 3) (rayleighTaylorInitial x y) :=
  (isAdmissibleEuler2D_ofPrim_iff _ _ _ _ _).mpr
    ⟨by norm_num, rayleighTaylorDensity0_pos y, rayleighTaylorPressure0_pos hy⟩

/-- Lower-layer limit $\lim_{y \to (1/2)^-} \rho_0(y) = 2$ across the Rayleigh–Taylor interface. -/
theorem tendsto_rayleighTaylorDensity0_left :
    Tendsto rayleighTaylorDensity0 (𝓝[<] (1 / 2)) (𝓝 2) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with y (hy : y < 1 / 2)
  unfold rayleighTaylorDensity0; split_ifs with hlt <;> [rfl; linarith]
/-- Upper-layer limit $\lim_{y \to (1/2)^+} \rho_0(y) = 1$ across the Rayleigh–Taylor interface. -/
theorem tendsto_rayleighTaylorDensity0_right :
    Tendsto rayleighTaylorDensity0 (𝓝[≥] (1 / 2)) (𝓝 1) := by
  refine tendsto_const_nhds.congr' ?_; filter_upwards [self_mem_nhdsWithin] with y (hy : 1 / 2 ≤ y)
  unfold rayleighTaylorDensity0; split_ifs with hlt <;> [linarith; rfl]
@[simp] theorem rayleighTaylorPressure0_half : rayleighTaylorPressure0 2⁻¹ = 2 := by
  unfold rayleighTaylorPressure0; split_ifs <;> norm_num

/-- Global continuity of the piecewise hydrostatic pressure `rayleighTaylorPressure0` across the
interface $y = 1 / 2$. -/
theorem continuous_rayleighTaylorPressure0 : Continuous rayleighTaylorPressure0 := by
  have heq : rayleighTaylorPressure0 = fun y ↦ min (2 * y + 1) (y + 1.5) := by
    funext y; unfold rayleighTaylorPressure0; split_ifs with hlt
    · exact (min_eq_left (by linarith)).symm
    · exact (min_eq_right (by linarith)).symm
  rw [heq]; exact ((continuous_const.mul continuous_id).add continuous_const).min
    (continuous_id.add continuous_const)

/-- Continuity of the pressure of `rayleighTaylorInitial` as $y \to 1 / 2$, matching the
interfacial value $2$. -/
theorem tendsto_euler2DPressure_rayleighTaylorInitial_half (x : ℝ) :
    Tendsto (fun y ↦ euler2DPressure (5 / 3) (rayleighTaylorInitial x y)) (𝓝 (1 / 2)) (𝓝 2) := by
  have heq : (fun y ↦ euler2DPressure (5 / 3) (rayleighTaylorInitial x y)) =
      rayleighTaylorPressure0 := funext fun y ↦ euler2DPressure_ofPrim (by norm_num) _ _ _ _
  have hcont : Tendsto rayleighTaylorPressure0 (𝓝 (1 / 2)) (𝓝 (rayleighTaylorPressure0 (1 / 2))) :=
    continuous_rayleighTaylorPressure0.tendsto (1 / 2)
  rw [heq]; simpa only [one_div, rayleighTaylorPressure0_half] using hcont

private theorem isClassicalBalanceLaw2D_hydrostatic_piecewise {ρ₀ c₀ : ℝ} (hρ₀ : ρ₀ ≠ 0)
    {s : Set (ℝ × ℝ)} (hmem : ∀ x y, (x, y) ∈ s → ∀ᶠ η in 𝓝 y,
      rayleighTaylorDensity0 η = ρ₀ ∧ rayleighTaylorPressure0 η = ρ₀ * η + c₀) :
    IsClassicalBalanceLaw2D (euler2DFluxX (5 / 3)) (euler2DFluxY (5 / 3))
      (fun _ _ _ U ↦ rayleighTaylorSource U) s (fun x y _t ↦ rayleighTaylorHydrostatic x y) := by
  have hhasY : ∀ x y, (x, y) ∈ s →
      HasDerivAt (fun η ↦ euler2DFluxY (5 / 3) (rayleighTaylorHydrostatic x η))
        ![0, 0, ρ₀, 0] y := fun x y hxy ↦ by
    have hlin : HasDerivAt (fun η : ℝ ↦ (![0, 0, ρ₀ * η + c₀, 0] : Fin 4 → ℝ))
        ![0, 0, ρ₀, 0] y := by
      rw [hasDerivAt_pi]; intro m; fin_cases m
      · exact hasDerivAt_const y 0
      · exact hasDerivAt_const y 0
      · change HasDerivAt (fun η : ℝ ↦ ρ₀ * η + c₀) ρ₀ y
        exact (((hasDerivAt_id y).const_mul ρ₀).add_const c₀).congr_deriv (by ring)
      · exact hasDerivAt_const y 0
    refine hlin.congr_of_eventuallyEq ?_; filter_upwards [hmem x y hxy] with η ⟨hρ, hp⟩
    rw [rayleighTaylorHydrostatic, hρ, hp, euler2DFluxY_ofPrim (by norm_num) hρ₀]
    ext m; fin_cases m <;> simp
  refine ⟨fun _ _ _ _ ↦ differentiableAt_const _,
    fun _ y _ _ ↦ differentiableAt_const (euler2DFluxX (5 / 3) (rayleighTaylorHydrostatic 0 y)),
    fun x y _ hy ↦ (hhasY x y hy).differentiableAt, fun x y t m hy ↦ ?_⟩
  have hdt : deriv (fun _ : ℝ ↦ rayleighTaylorHydrostatic x y m) t = 0 := deriv_const t _
  have hdx : deriv (fun _ : ℝ ↦ euler2DFluxX (5 / 3) (rayleighTaylorHydrostatic 0 y) m) x = 0 :=
    deriv_const x _
  have hdy := (hasDerivAt_pi.mp (hhasY x y hy) m).deriv
  have hρ : rayleighTaylorDensity0 y = ρ₀ := (hmem x y hy).self_of_nhds.1
  change deriv (fun _ : ℝ ↦ rayleighTaylorHydrostatic x y m) t +
      deriv (fun _ : ℝ ↦ euler2DFluxX (5 / 3) (rayleighTaylorHydrostatic 0 y) m) x +
      deriv (fun η ↦ euler2DFluxY (5 / 3) (rayleighTaylorHydrostatic x η) m) y =
      rayleighTaylorSource (rayleighTaylorHydrostatic x y) m
  rw [hdt, hdx, hdy]; fin_cases m <;> simp [rayleighTaylorSource, rayleighTaylorHydrostatic,
    euler2DOfPrim, hρ]

/-- Exact stationary hydrostatic balance law for `rayleighTaylorHydrostatic` on the open lower
layer $\{ (x, y) \mid y < 1 / 2 \}$. -/
theorem isClassicalBalanceLaw2D_rayleighTaylorHydrostatic_lower :
    IsClassicalBalanceLaw2D (euler2DFluxX (5 / 3)) (euler2DFluxY (5 / 3))
      (fun _ _ _ U ↦ rayleighTaylorSource U) {p : ℝ × ℝ | p.2 < 1 / 2}
      (fun x y _t ↦ rayleighTaylorHydrostatic x y) := by
  refine isClassicalBalanceLaw2D_hydrostatic_piecewise (ρ₀ := 2) (c₀ := 1) (by norm_num) ?_
  intro _ y hy; filter_upwards [Iio_mem_nhds hy] with η (hη : η < 1 / 2)
  unfold rayleighTaylorDensity0 rayleighTaylorPressure0
  split_ifs with hlt <;> [exact ⟨rfl, rfl⟩; linarith]

/-- Exact stationary hydrostatic balance law for `rayleighTaylorHydrostatic` on the open upper
layer $\{ (x, y) \mid 1 / 2 < y \}$. -/
theorem isClassicalBalanceLaw2D_rayleighTaylorHydrostatic_upper :
    IsClassicalBalanceLaw2D (euler2DFluxX (5 / 3)) (euler2DFluxY (5 / 3))
      (fun _ _ _ U ↦ rayleighTaylorSource U) {p : ℝ × ℝ | 1 / 2 < p.2}
      (fun x y _t ↦ rayleighTaylorHydrostatic x y) := by
  refine isClassicalBalanceLaw2D_hydrostatic_piecewise (ρ₀ := 1) (c₀ := 1.5) (by norm_num) ?_
  intro _ y hy; filter_upwards [Ioi_mem_nhds hy] with η (hη : 1 / 2 < η)
  unfold rayleighTaylorDensity0 rayleighTaylorPressure0
  split_ifs with hlt <;> [linarith; simp]

@[simp] theorem rayleighTaylorInitial_wall_left (y : ℝ) : rayleighTaylorInitial 0 y 1 = 0 := by
  simp [rayleighTaylorInitial_def, euler2DOfPrim]
@[simp] theorem rayleighTaylorInitial_wall_right (y : ℝ) :
    rayleighTaylorInitial 4⁻¹ y 1 = 0 := by
  simpa [one_div] using
    (by simp [rayleighTaylorInitial_def, euler2DOfPrim] : rayleighTaylorInitial (1 / 4) y 1 = 0)
@[simp] theorem rayleighTaylorHydrostatic_top (x : ℝ) :
    rayleighTaylorHydrostatic x 1 = euler2DOfPrim (5 / 3) 1 0 0 2.5 := by
  unfold rayleighTaylorHydrostatic rayleighTaylorDensity0 rayleighTaylorPressure0
  split_ifs <;> first | linarith | norm_num
@[simp] theorem rayleighTaylorHydrostatic_bottom (x : ℝ) :
    rayleighTaylorHydrostatic x 0 = euler2DOfPrim (5 / 3) 2 0 0 1 := by
  unfold rayleighTaylorHydrostatic rayleighTaylorDensity0 rayleighTaylorPressure0
  split_ifs <;> first | linarith | norm_num

/-- Exact characterization of top Dirichlet boundary matching $(\rho, u, v, p) = (1, 0, 0, 2.5)$
for `rayleighTaylorInitial` at $y = 1$: equality holds if and only if $\cos(8 \pi x) = 0$. -/
theorem rayleighTaylorInitial_top_iff (x : ℝ) :
    rayleighTaylorInitial x 1 = euler2DOfPrim (5 / 3) 1 0 0 2.5 ↔
      Real.cos (8 * Real.pi * x) = 0 := by
  have hρ : rayleighTaylorDensity0 1 = 1 := by
    unfold rayleighTaylorDensity0; split_ifs <;> first | rfl | linarith
  have hp : rayleighTaylorPressure0 1 = 2.5 := by
    unfold rayleighTaylorPressure0; split_ifs <;> linarith
  have hc : 0 < Real.sqrt ((5 / 3 : ℝ) * 2.5 / 1) := Real.sqrt_pos.mpr (by norm_num)
  rw [rayleighTaylorInitial_def, hρ, hp]; refine ⟨fun h ↦ ?_, fun hcos ↦ by simp [hcos]⟩
  have h2 := congr_fun h 2; simp only [euler2DOfPrim, Matrix.cons_val, one_mul, mul_zero] at h2
  exact (mul_eq_zero.mp h2).resolve_left (mul_ne_zero (by norm_num) hc.ne')

/-- Exact characterization of bottom Dirichlet boundary matching $(\rho, u, v, p) = (2, 0, 0, 1)$
for `rayleighTaylorInitial` at $y = 0$: equality holds if and only if $\cos(8 \pi x) = 0$. -/
theorem rayleighTaylorInitial_bottom_iff (x : ℝ) :
    rayleighTaylorInitial x 0 = euler2DOfPrim (5 / 3) 2 0 0 1 ↔ Real.cos (8 * Real.pi * x) = 0 := by
  have hρ : rayleighTaylorDensity0 0 = 2 := by
    unfold rayleighTaylorDensity0; split_ifs <;> first | rfl | linarith
  have hp : rayleighTaylorPressure0 0 = 1 := by
    unfold rayleighTaylorPressure0; split_ifs <;> linarith
  have hc : 0 < Real.sqrt ((5 / 3 : ℝ) * 1 / 2) := Real.sqrt_pos.mpr (by norm_num)
  rw [rayleighTaylorInitial_def, hρ, hp]; refine ⟨fun h ↦ ?_, fun hcos ↦ by simp [hcos]⟩
  have h2 := congr_fun h 2; simp only [euler2DOfPrim, Matrix.cons_val, mul_zero] at h2
  rw [← mul_assoc] at h2
  exact (mul_eq_zero.mp h2).resolve_left
    (mul_ne_zero (by norm_num) (mul_ne_zero (by norm_num) hc.ne'))

end Papers.arxiv_2607_16918
