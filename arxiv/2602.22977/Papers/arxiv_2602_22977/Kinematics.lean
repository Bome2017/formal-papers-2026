module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hanchun Wang, Ronojoy Adhikari, Michael E.
   Cates, "Coupling between Phase Separation and Geometry on a Closed Elastic Curve: Free Energy
   Minimization and Dynamics", arXiv:2602.22977 (v2), https://arxiv.org/abs/2602.22977, DOI:
   https://doi.org/10.1063/5.0331589. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2602_22977.Frenet

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Evolving Planar Curve Kinematics and Scalar Concentration Transport

This module formalizes the kinematic evolution of stretch, metric, tangent angle, Frenet frame
vectors, arclength derivative operators, and scalar curvature on a $C^2$ evolving planar curve via
Schwarz's mixed-partial symmetry, together with the Lagrangian-Eulerian conservation and
advective-diffusive transport laws for an adsorbed scalar concentration field from H. Wang,
R. Adhikari, and M. E. Cates, *Coupling between Phase Separation and Geometry on a Closed Elastic
Curve: Free Energy Minimization and Dynamics* (`arXiv:2602.22977v2`), under standard Lean axioms.

## Main declarations

* `Papers.«arxiv-2602.22977».curveVelocity`, `Papers.«arxiv-2602.22977».stretchEvolutionRate`,
  `Papers.«arxiv-2602.22977».metricEvolutionRate`, `Papers.«arxiv-2602.22977».angleEvolutionRate`,
  `Papers.«arxiv-2602.22977».curvatureEvolutionRate`: Frenet velocity decomposition, kinematic
  evolution rates of $h$, $g = h^2$, $\theta$, and $\kappa$, periodicity/smoothness API, and
  metric variation identities.
* `Papers.«arxiv-2602.22977».EvolvingPlanarCurve`,
  `Papers.«arxiv-2602.22977».expandingCircleCurve`: $C^2$ evolving planar curve over an open time
  domain, Schwarz derivations of $\partial_t h$, $\partial_t g$, $\partial_t \theta$,
  $\partial_t \mathbf{T}$, $\partial_t \mathbf{N}$, $\partial_t(\partial_s f)$, and
  $\partial_t \kappa$, and instantiation on an expanding and rotating circular loop.
* `Papers.«arxiv-2602.22977».lagrangianDensity`, `Papers.«arxiv-2602.22977».eulerianDensity`,
  `Papers.«arxiv-2602.22977».maxSigmaDensity`,
  `Papers.«arxiv-2602.22977».concentrationFromLagrangian`,
  `Papers.«arxiv-2602.22977».particleTangentialVelocity`,
  `Papers.«arxiv-2602.22977».normalizedFlux`, `Papers.«arxiv-2602.22977».convectiveRelFlux`,
  `Papers.«arxiv-2602.22977».deriv_lagrangian_eq_zero_of_subinterval_conservation`,
  `Papers.«arxiv-2602.22977».deriv_concentrationFromLagrangian_of_continuity`: Lagrangian and
  Eulerian densities, concentration $c = \rho_L / (h\rho_0)$, Leibniz subinterval conservation,
  pure-stretch advection, and kinematic-diffusive continuity.

## Source correspondence

* Section II.B (`sec: kinematics`, lines 161–185; Eqs. (1)–(3), `eq: gtkt`, `eq: ht`) and
  Appendix A.1 (`secapp: variation`, lines 784–847; Eqs. (A1)–(A10), `eq: delta_k_prepare`):
  Frenet velocity decomposition and evolution of $g$, $h$, $\partial_s$, $\mathbf{T}$,
  $\mathbf{N}$, and $\kappa$.
* Section II.C (`sec: fieldcurve`, lines 233–309; Eqs. (8)–(18), `eq: rho_L`, `eq:def_c`,
  `eq:vn_particle`, `eq: shapech`, `eq: exp`, `eq:lagrangian_conservation`, `eq: c_t`) and
  Appendix A.2 (lines 867–882, 953–976; `eq:lagrangian_continuity_app`,
  `eq:c_kinematic_flux_app`): Lagrangian/Eulerian densities, subinterval conservation,
  pure-stretch advection, and continuity law.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2602_22977

open Real MeasureTheory intervalIntegral Filter Topology
open scoped RealInnerProductSpace ContDiff

/-! ### Section 1: Velocity Decomposition, Kinematic Rates, and Variational Identities -/

/-- Decomposition of the curve velocity or virtual displacement
$\delta\mathbf{x} = v_t\mathbf{T}(\theta) + v_n\mathbf{N}(\theta)$ in the local Frenet frame. -/
noncomputable def curveVelocity (θ v_t v_n : ℝ) : EuclideanSpace ℝ (Fin 2) :=
  v_t • unitTangentVec θ + v_n • unitNormalVec θ

/-- Periodicity of `curveVelocity` under integer $2\pi$-shifts of the tangent angle $\theta$. -/
@[simp]
theorem curveVelocity_add_two_pi_zsmul (θ v_t v_n : ℝ) (m : ℤ) :
    curveVelocity (θ + 2 * Real.pi * (m : ℝ)) v_t v_n = curveVelocity θ v_t v_n := by
  unfold curveVelocity
  rw [unitTangentVec_add_two_pi_zsmul, unitNormalVec_add_two_pi_zsmul]

/-- Loop-endpoint periodicity of `curveVelocity` when $\theta$ winds by $2\pi m$ over $[0, 2\pi]$
and $(v_t, v_n)$ are $2\pi$-periodic. -/
theorem curveVelocity_periodic {θ v_t v_n : ℝ → ℝ} {m : ℤ}
    (hθ : θ (2 * Real.pi) = θ 0 + 2 * Real.pi * (m : ℝ))
    (hvt : v_t.Periodic (2 * Real.pi)) (hvn : v_n.Periodic (2 * Real.pi)) :
    curveVelocity (θ (2 * Real.pi)) (v_t (2 * Real.pi)) (v_n (2 * Real.pi)) =
      curveVelocity (θ 0) (v_t 0) (v_n 0) := by
  have hvt0 : v_t (2 * Real.pi) = v_t 0 := by rw [← zero_add (2 * Real.pi)]; exact hvt 0
  have hvn0 : v_n (2 * Real.pi) = v_n 0 := by rw [← zero_add (2 * Real.pi)]; exact hvn 0
  rw [hθ, hvt0, hvn0, curveVelocity_add_two_pi_zsmul]

/-- Specialization of `curveVelocity` to purely normal velocity ($v_t = 0$). -/
@[simp]
theorem curveVelocity_zero_left (θ v_n : ℝ) :
    curveVelocity θ 0 v_n = v_n • unitNormalVec θ := by
  unfold curveVelocity
  rw [zero_smul, zero_add]

/-- Specialization of `curveVelocity` to purely tangential velocity ($v_n = 0$). -/
@[simp]
theorem curveVelocity_zero_right (θ v_t : ℝ) :
    curveVelocity θ v_t 0 = v_t • unitTangentVec θ := by
  unfold curveVelocity
  rw [zero_smul, add_zero]

/-- Vanishing of `curveVelocity` when both Frenet velocity components vanish. -/
theorem curveVelocity_zero (θ : ℝ) : curveVelocity θ 0 0 = 0 := by
  rw [curveVelocity_zero_left, zero_smul]

/-- Tangential projection of `curveVelocity` onto `unitTangentVec θ`. -/
@[simp]
theorem inner_unitTangentVec_curveVelocity (θ v_t v_n : ℝ) :
    ⟪unitTangentVec θ, curveVelocity θ v_t v_n⟫ = v_t := by
  unfold curveVelocity
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_unitTangentVec_self, inner_unitTangentVec_unitNormalVec, mul_one, mul_zero, add_zero]

/-- Normal projection of `curveVelocity` onto `unitNormalVec θ`. -/
@[simp]
theorem inner_unitNormalVec_curveVelocity (θ v_t v_n : ℝ) :
    ⟪unitNormalVec θ, curveVelocity θ v_t v_n⟫ = v_n := by
  unfold curveVelocity
  rw [inner_add_right, real_inner_smul_right, real_inner_smul_right,
    inner_unitNormalVec_unitTangentVec, inner_unitNormalVec_self, mul_zero, mul_one, zero_add]

/-- Continuity of a composite Frenet velocity field
$s \mapsto v_t(s)\mathbf{T}(\theta(s)) + v_n(s)\mathbf{N}(\theta(s))$. -/
@[fun_prop]
theorem continuous_curveVelocity {θ v_t v_n : ℝ → ℝ} (hθ : Continuous θ)
    (hvt : Continuous v_t) (hvn : Continuous v_n) :
    Continuous (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) :=
  show Continuous fun s ↦ v_t s • unitTangentVec (θ s) + v_n s • unitNormalVec (θ s) from
    (hvt.smul (continuous_unitTangentVec.comp hθ)).add
      (hvn.smul (continuous_unitNormalVec.comp hθ))

/-- Smoothness ($C^n$) of a composite Frenet velocity field
$s \mapsto v_t(s)\mathbf{T}(\theta(s)) + v_n(s)\mathbf{N}(\theta(s))$. -/
@[fun_prop]
theorem contDiff_curveVelocity {n : WithTop ℕ∞} {θ v_t v_n : ℝ → ℝ} (hθ : ContDiff ℝ n θ)
    (hvt : ContDiff ℝ n v_t) (hvn : ContDiff ℝ n v_n) :
    ContDiff ℝ n (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) :=
  show ContDiff ℝ n fun s ↦ v_t s • unitTangentVec (θ s) + v_n s • unitNormalVec (θ s) from
    (hvt.smul (contDiff_unitTangentVec.comp hθ)).add
      (hvn.smul (contDiff_unitNormalVec.comp hθ))

/-- Kinematic evolution rate $\partial_t h = h(\partial_s v_t - \kappa v_n)$ of the local stretch
factor $h$. -/
noncomputable def stretchEvolutionRate (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) : ℝ :=
  h σ * (arcDeriv h v_t σ - κ σ * v_n σ)

/-- Commuted product form $(\partial_s v_t - \kappa v_n) h = \partial_t h$. -/
theorem sub_mul_eq_stretchEvolutionRate (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) :
    (arcDeriv h v_t σ - κ σ * v_n σ) * h σ = stretchEvolutionRate h κ v_t v_n σ := by
  unfold stretchEvolutionRate
  rw [mul_comm]

/-- Material-derivative expansion $\partial_t h = \partial_\sigma v_t - h \kappa v_n$ when
$h(\sigma) \neq 0$. -/
theorem stretchEvolutionRate_eq_deriv_sub {h κ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0) :
    stretchEvolutionRate h κ v_t v_n σ = deriv v_t σ - h σ * (κ σ * v_n σ) := by
  unfold stretchEvolutionRate
  rw [mul_sub, mul_arcDeriv_eq_deriv h v_t hh]

/-- Relative stretch rate $h^{-1}\partial_t h = \partial_s v_t - \kappa v_n$ when
$h(\sigma) \neq 0$. -/
theorem stretchEvolutionRate_div_stretch {h κ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0) :
    stretchEvolutionRate h κ v_t v_n σ / h σ = arcDeriv h v_t σ - κ σ * v_n σ := by
  unfold stretchEvolutionRate
  rw [mul_div_cancel_left₀ _ hh]

/-- Periodicity of `stretchEvolutionRate h κ v_t v_n` for $P$-periodic inputs. -/
theorem stretchEvolutionRate_periodic {h κ v_t v_n : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hκ : κ.Periodic P) (hvt : v_t.Periodic P) (hvn : v_n.Periodic P) :
    (stretchEvolutionRate h κ v_t v_n).Periodic P := fun σ ↦ by
  unfold stretchEvolutionRate
  rw [hh σ, periodic_arcDeriv hh hvt σ, hκ σ, hvn σ]

/-- Kinematic evolution rate $\partial_t g = 2g(\partial_s v_t - \kappa v_n)$ of the metric factor
$g = h^2$. -/
noncomputable def metricEvolutionRate (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) : ℝ :=
  2 * metricFactor h σ * (arcDeriv h v_t σ - κ σ * v_n σ)

/-- Relation $\partial_t g = 2 h\,\partial_t h$ between the metric and stretch evolution rates. -/
theorem metricEvolutionRate_eq_two_mul_stretch (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) :
    metricEvolutionRate h κ v_t v_n σ = 2 * h σ * stretchEvolutionRate h κ v_t v_n σ := by
  unfold metricEvolutionRate stretchEvolutionRate
  ring

/-- Kinematic evolution rate $\partial_t \theta = \partial_s v_n + \kappa v_t$ of the tangent
angle $\theta$. -/
noncomputable def angleEvolutionRate (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) : ℝ :=
  arcDeriv h v_n σ + κ σ * v_t σ

/-- Periodicity of `angleEvolutionRate h κ v_t v_n` for $P$-periodic inputs. -/
theorem angleEvolutionRate_periodic {h κ v_t v_n : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hκ : κ.Periodic P) (hvt : v_t.Periodic P) (hvn : v_n.Periodic P) :
    (angleEvolutionRate h κ v_t v_n).Periodic P := fun σ ↦ by
  unfold angleEvolutionRate
  rw [periodic_arcDeriv hh hvn σ, hκ σ, hvt σ]

/-- Continuity of `angleEvolutionRate h κ v_t v_n`. -/
@[fun_prop]
theorem continuous_angleEvolutionRate {h κ v_t v_n : ℝ → ℝ} (hh : Continuous h)
    (hh_ne : ∀ σ, h σ ≠ 0) (hκ : Continuous κ) (hvt : Continuous v_t)
    (hdvn : Continuous (deriv v_n)) :
    Continuous (angleEvolutionRate h κ v_t v_n) :=
  show Continuous fun s ↦ arcDeriv h v_n s + κ s * v_t s from
    (continuous_arcDeriv hh hh_ne hdvn).add (hκ.mul hvt)

/-- Smoothness ($C^n$) of `angleEvolutionRate h κ v_t v_n`. -/
@[fun_prop]
theorem contDiff_angleEvolutionRate {n : WithTop ℕ∞} {h κ v_t v_n : ℝ → ℝ}
    (hdvn : ContDiff ℝ n (arcDeriv h v_n)) (hκ : ContDiff ℝ n κ) (hvt : ContDiff ℝ n v_t) :
    ContDiff ℝ n (angleEvolutionRate h κ v_t v_n) :=
  show ContDiff ℝ n fun s ↦ arcDeriv h v_n s + κ s * v_t s from hdvn.add (hκ.mul hvt)

/-- Spatial derivative (`HasDerivAt`) of `angleEvolutionRate h κ v_t v_n` at $\sigma$. -/
theorem hasDerivAt_angleEvolutionRate {h κ v_t v_n : ℝ → ℝ} {σ : ℝ}
    (hdvn : DifferentiableAt ℝ (arcDeriv h v_n) σ) (hκ : DifferentiableAt ℝ κ σ)
    (hvt : DifferentiableAt ℝ v_t σ) :
    HasDerivAt (angleEvolutionRate h κ v_t v_n)
      (deriv (arcDeriv h v_n) σ + (deriv κ σ * v_t σ + κ σ * deriv v_t σ)) σ :=
  show HasDerivAt (fun s ↦ arcDeriv h v_n s + κ s * v_t s) _ σ from
    hdvn.hasDerivAt.add (hκ.hasDerivAt.mul hvt.hasDerivAt)

/-- Spatial differentiability of `angleEvolutionRate h κ v_t v_n` at $\sigma$. -/
@[fun_prop]
theorem differentiableAt_angleEvolutionRate {h κ v_t v_n : ℝ → ℝ} {σ : ℝ}
    (hdvn : DifferentiableAt ℝ (arcDeriv h v_n) σ) (hκ : DifferentiableAt ℝ κ σ)
    (hvt : DifferentiableAt ℝ v_t σ) :
    DifferentiableAt ℝ (angleEvolutionRate h κ v_t v_n) σ :=
  (hasDerivAt_angleEvolutionRate hdvn hκ hvt).differentiableAt

/-- Arclength derivative $\partial_s(\partial_t\theta) = \partial_s^2 v_n +
(\partial_s \kappa) v_t + \kappa \partial_s v_t$. -/
theorem arcDeriv_angleEvolutionRate {h κ v_t v_n : ℝ → ℝ} {σ : ℝ}
    (hdvn : DifferentiableAt ℝ (arcDeriv h v_n) σ) (hκ : DifferentiableAt ℝ κ σ)
    (hvt : DifferentiableAt ℝ v_t σ) :
    arcDeriv h (angleEvolutionRate h κ v_t v_n) σ =
      arcDeriv2 h v_n σ + (arcDeriv h κ σ * v_t σ + κ σ * arcDeriv h v_t σ) := by
  unfold angleEvolutionRate
  rw [arcDeriv_add_arcDeriv_left (g := fun s ↦ κ s * v_t s) hdvn (hκ.mul hvt),
    arcDeriv_mul hκ hvt]

/-- Kinematic evolution rate $\partial_t \kappa = (\partial_s^2 + \kappa^2)v_n +
(\partial_s \kappa)v_t$ of the scalar curvature $\kappa$. -/
noncomputable def curvatureEvolutionRate (h κ v_t v_n : ℝ → ℝ) (σ : ℝ) : ℝ :=
  (arcDeriv2 h v_n σ + (κ σ) ^ 2 * v_n σ) + arcDeriv h κ σ * v_t σ

/-- Scaled curvature evolution identity
$(\partial_t \kappa) h = \partial_\sigma(\partial_s v_n) + \kappa^2 v_n h +
(\partial_\sigma \kappa) v_t$ when $h(\sigma) \neq 0$. -/
theorem curvatureEvolutionRate_mul_stretch {h κ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0) :
    curvatureEvolutionRate h κ v_t v_n σ * h σ =
      deriv (arcDeriv h v_n) σ + (κ σ) ^ 2 * v_n σ * h σ + deriv κ σ * v_t σ := by
  have h1 : arcDeriv2 h v_n σ * h σ = deriv (arcDeriv h v_n) σ := by
    rw [mul_comm, mul_arcDeriv2_eq_deriv h v_n hh]
  have h2 : arcDeriv h κ σ * h σ = deriv κ σ := by
    rw [mul_comm, mul_arcDeriv_eq_deriv h κ hh]
  unfold curvatureEvolutionRate
  rw [add_mul, add_mul, h1, mul_right_comm (arcDeriv h κ σ) (v_t σ) (h σ), h2]

/-- Periodicity of `curvatureEvolutionRate h κ v_t v_n` for $P$-periodic inputs. -/
theorem curvatureEvolutionRate_periodic {h κ v_t v_n : ℝ → ℝ} {P : ℝ}
    (hh : h.Periodic P) (hκ : κ.Periodic P) (hvt : v_t.Periodic P) (hvn : v_n.Periodic P) :
    (curvatureEvolutionRate h κ v_t v_n).Periodic P := fun σ ↦ by
  unfold curvatureEvolutionRate
  rw [periodic_arcDeriv2 hh hvn σ, hκ σ, hvn σ, periodic_arcDeriv hh hκ σ, hvt σ]

/-- Spatial material derivative of a velocity or virtual displacement field
$v_t\mathbf{T} + v_n\mathbf{N}$ decomposed in the Frenet frame. -/
theorem hasDerivAt_curveVelocity {h κ θ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hκ : κ σ = arcDeriv h θ σ) (hθ : DifferentiableAt ℝ θ σ)
    (hvt : DifferentiableAt ℝ v_t σ) (hvn : DifferentiableAt ℝ v_n σ) :
    HasDerivAt (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s))
      (stretchEvolutionRate h κ v_t v_n σ • unitTangentVec (θ σ) +
        (h σ * angleEvolutionRate h κ v_t v_n σ) • unitNormalVec (θ σ)) σ := by
  have hsum : HasDerivAt (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s))
      ((v_t σ • (deriv θ σ • unitNormalVec (θ σ)) + deriv v_t σ • unitTangentVec (θ σ)) +
        (v_n σ • (-deriv θ σ • unitTangentVec (θ σ)) + deriv v_n σ • unitNormalVec (θ σ))) σ :=
    show HasDerivAt (fun s ↦ v_t s • unitTangentVec (θ s) + v_n s • unitNormalVec (θ s))
      _ σ from (hvt.hasDerivAt.smul (hasDerivAt_comp_unitTangentVec hθ)).add
        (hvn.hasDerivAt.smul (hasDerivAt_comp_unitNormalVec hθ))
  convert hsum using 1
  rw [show deriv θ σ = h σ * κ σ by rw [hκ, mul_arcDeriv_eq_deriv h θ hh],
    ← mul_arcDeriv_eq_deriv h v_t hh, ← mul_arcDeriv_eq_deriv h v_n hh]
  unfold stretchEvolutionRate angleEvolutionRate
  ext i; fin_cases i <;>
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul] <;> ring

/-- Material derivative $\partial_\sigma(v_t\mathbf{T} + v_n\mathbf{N}) =
h(\partial_s v_t - \kappa v_n)\mathbf{T} + h(\partial_s v_n + \kappa v_t)\mathbf{N}$. -/
theorem deriv_curveVelocity_eq {h κ θ v_t v_n : ℝ → ℝ} {σ : ℝ} (hh : h σ ≠ 0)
    (hκ : κ σ = arcDeriv h θ σ) (hθ : DifferentiableAt ℝ θ σ)
    (hvt : DifferentiableAt ℝ v_t σ) (hvn : DifferentiableAt ℝ v_n σ) :
    deriv (fun s ↦ curveVelocity (θ s) (v_t s) (v_n s)) σ =
      stretchEvolutionRate h κ v_t v_n σ • unitTangentVec (θ σ) +
        (h σ * angleEvolutionRate h κ v_t v_n σ) • unitNormalVec (θ σ) :=
  (hasDerivAt_curveVelocity hh hκ hθ hvt hvn).deriv

/-- Inner-product metric variation formula
$2\langle h\mathbf{T}, \partial_\sigma(\xi\mathbf{T} + \eta\mathbf{N})\rangle =
2g(\partial_s \xi - \kappa \eta)$ from the Frenet expansion of the virtual displacement. -/
theorem two_mul_inner_deriv_curveVelocity_eq_metricEvolutionRate {h κ θ ξ η : ℝ → ℝ} {σ : ℝ}
    (hh : h σ ≠ 0) (hκ : κ σ = arcDeriv h θ σ) (hθ : DifferentiableAt ℝ θ σ)
    (hξ : DifferentiableAt ℝ ξ σ) (hη : DifferentiableAt ℝ η σ) :
    2 * ⟪h σ • unitTangentVec (θ σ), deriv (fun s ↦ curveVelocity (θ s) (ξ s) (η s)) σ⟫ =
      metricEvolutionRate h κ ξ η σ := by
  rw [deriv_curveVelocity_eq hh hκ hθ hξ hη, inner_add_right, inner_smul_left, inner_smul_left,
    inner_smul_right, inner_smul_right]
  simp only [RCLike.conj_to_real, inner_unitTangentVec_self, inner_unitTangentVec_unitNormalVec]
  unfold stretchEvolutionRate metricEvolutionRate
  ring

/-- Time or variational derivative of the stretched tangent vector
$h(t, \sigma)\mathbf{T}(\theta(t, \sigma))$ at fixed material label $\sigma$. -/
theorem hasDerivAt_stretch_smul_unitTangentVec {h θ : ℝ → ℝ → ℝ} {t₀ σ : ℝ}
    (hh : DifferentiableAt ℝ (fun t ↦ h t σ) t₀)
    (hθ : DifferentiableAt ℝ (fun t ↦ θ t σ) t₀) :
    HasDerivAt (fun t ↦ h t σ • unitTangentVec (θ t σ))
      (deriv (fun t ↦ h t σ) t₀ • unitTangentVec (θ t₀ σ) +
        (h t₀ σ * deriv (fun t ↦ θ t σ) t₀) • unitNormalVec (θ t₀ σ)) t₀ := by
  have hprod : HasDerivAt (fun t ↦ h t σ • unitTangentVec (θ t σ))
      (h t₀ σ • (deriv (fun t ↦ θ t σ) t₀ • unitNormalVec (θ t₀ σ)) +
        deriv (fun t ↦ h t σ) t₀ • unitTangentVec (θ t₀ σ)) t₀ :=
    hh.hasDerivAt.smul (hasDerivAt_comp_unitTangentVec hθ)
  rwa [smul_smul, add_comm] at hprod

/-- Variational commutator $\delta(\partial_s f) = -(\partial_s v_t - \kappa v_n)\partial_s f$
for the arclength derivative operator acting on a fixed material-frame function $f$. -/
theorem deriv_arcDeriv_fixed_eq {h : ℝ → ℝ → ℝ} {κ v_t v_n : ℝ → ℝ} (f : ℝ → ℝ) {t₀ σ : ℝ}
    (hh_ne : h t₀ σ ≠ 0) (hh_t : DifferentiableAt ℝ (fun t ↦ h t σ) t₀)
    (hht : deriv (fun t ↦ h t σ) t₀ = stretchEvolutionRate (h t₀) κ v_t v_n σ) :
    deriv (fun t ↦ arcDeriv (h t) f σ) t₀ =
      -(arcDeriv (h t₀) v_t σ - κ σ * v_n σ) * arcDeriv (h t₀) f σ := by
  have hd := hasDerivAt_arcDeriv_left f hh_ne hh_t.hasDerivAt
  rw [hd.deriv, hht]
  unfold stretchEvolutionRate
  rw [show -(h t₀ σ)⁻¹ * (h t₀ σ * (arcDeriv (h t₀) v_t σ - κ σ * v_n σ)) *
      arcDeriv (h t₀) f σ =
    -((h t₀ σ)⁻¹ * h t₀ σ) * (arcDeriv (h t₀) v_t σ - κ σ * v_n σ) *
      arcDeriv (h t₀) f σ by ring]
  rw [inv_mul_cancel₀ hh_ne]
  ring

/-- Arclength derivative of the normal tangent-variation vector
$\partial_s[(\partial_s v_n + \kappa v_t)\mathbf{N}] =
(\partial_s^2 v_n + \partial_s(\kappa v_t))\mathbf{N} -
(\partial_s v_n + \kappa v_t)\kappa\mathbf{T}$. -/
theorem arcDerivVec_angleEvolutionRate_smul_unitNormalVec {h κ θ v_t v_n : ℝ → ℝ} {σ : ℝ}
    (hκ : κ σ = arcDeriv h θ σ) (hθ : DifferentiableAt ℝ θ σ)
    (hdvn : DifferentiableAt ℝ (arcDeriv h v_n) σ)
    (hκvt : DifferentiableAt ℝ (fun s ↦ κ s * v_t s) σ) :
    arcDerivVec h (fun s ↦ angleEvolutionRate h κ v_t v_n s • unitNormalVec (θ s)) σ =
      (arcDeriv2 h v_n σ + arcDeriv h (fun s ↦ κ s * v_t s) σ) • unitNormalVec (θ σ) -
        (angleEvolutionRate h κ v_t v_n σ * κ σ) • unitTangentVec (θ σ) := by
  have hang : DifferentiableAt ℝ (angleEvolutionRate h κ v_t v_n) σ :=
    show DifferentiableAt ℝ (fun s ↦ arcDeriv h v_n s + κ s * v_t s) σ from hdvn.add hκvt
  have hN : DifferentiableAt ℝ (fun s ↦ unitNormalVec (θ s)) σ :=
    (hasDerivAt_comp_unitNormalVec hθ).differentiableAt
  have harc : arcDeriv h (angleEvolutionRate h κ v_t v_n) σ =
      arcDeriv2 h v_n σ + arcDeriv h (fun s ↦ κ s * v_t s) σ := by
    unfold angleEvolutionRate
    exact arcDeriv_add_arcDeriv_left hdvn hκvt
  rw [arcDerivVec_smul hang hN, arcDerivVec_unitNormalVec hθ, harc, ← hκ, neg_smul, smul_neg,
    smul_smul, ← sub_eq_add_neg]

/-! ### Section 2: Schwarz Symmetry and $C^2$ Evolving Planar Curve Kinematics -/

private theorem hasDerivAt_partial_fst {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {t s : ℝ} (hG : DifferentiableAt ℝ (Function.uncurry F) (t, s)) :
    HasDerivAt (fun t' ↦ F t' s) (fderiv ℝ (Function.uncurry F) (t, s) (1, 0)) t := by
  simpa [Function.comp_def] using
    hG.hasFDerivAt.comp_hasDerivAt t ((hasDerivAt_id' t).prodMk (hasDerivAt_const t s))

private theorem hasDerivAt_partial_snd {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {F : ℝ → ℝ → E} {t s : ℝ} (hG : DifferentiableAt ℝ (Function.uncurry F) (t, s)) :
    HasDerivAt (F t) (fderiv ℝ (Function.uncurry F) (t, s) (0, 1)) s := by
  simpa [Function.comp_def] using
    hG.hasFDerivAt.comp_hasDerivAt s ((hasDerivAt_const s t).prodMk (hasDerivAt_id' s))

private theorem hasDerivAt_mixed_partials_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {t₀ σ : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t₀, σ)) :
    HasDerivAt (fun t ↦ deriv (F t) σ)
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t₀, σ) (1, 0) (0, 1)) t₀ ∧
      HasDerivAt (fun s ↦ deriv (fun t ↦ F t s) t₀)
        (fderiv ℝ (fderiv ℝ (Function.uncurry F)) (t₀, σ) (0, 1) (1, 0)) σ := by
  let G : ℝ × ℝ → E := Function.uncurry F
  obtain ⟨W, hW, hGW⟩ := hF.contDiffOn (m := 2) le_rfl (by simp)
  rcases mem_nhds_iff.1 hW with ⟨V, hVW, hV_open, hxV⟩
  have hG_diff : ∀ p ∈ V, DifferentiableAt ℝ G p := fun p hp ↦
    ((hGW.mono hVW p hp).contDiffAt (hV_open.mem_nhds hp)).differentiableAt (by simp)
  have hev_t : (fun t ↦ deriv (F t) σ) =ᶠ[𝓝 t₀] fun t ↦ fderiv ℝ G (t, σ) (0, 1) := by
    filter_upwards [(continuousAt_id.prodMk continuousAt_const).eventually
      (hV_open.mem_nhds hxV)] with t ht
    exact (hasDerivAt_partial_snd (hG_diff (t, σ) ht)).deriv
  have hev_s : (fun s ↦ deriv (fun t ↦ F t s) t₀) =ᶠ[𝓝 σ] fun s ↦ fderiv ℝ G (t₀, s) (1, 0) := by
    filter_upwards [(continuousAt_const.prodMk continuousAt_id).eventually
      (hV_open.mem_nhds hxV)] with s hs
    exact (hasDerivAt_partial_fst (hG_diff (t₀, s) hs)).deriv
  have df := ((hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by simp)).hasFDerivAt
  have hd_t : HasDerivAt (fun t ↦ fderiv ℝ G (t, σ) (0, 1))
      (fderiv ℝ (fderiv ℝ G) (t₀, σ) (1, 0) (0, 1)) t₀ := by
    simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ E (0, 1)).hasFDerivAt.comp
      (t₀, σ) df).comp_hasDerivAt t₀ ((hasDerivAt_id' t₀).prodMk (hasDerivAt_const t₀ σ))
  have hd_s : HasDerivAt (fun s ↦ fderiv ℝ G (t₀, s) (1, 0))
      (fderiv ℝ (fderiv ℝ G) (t₀, σ) (0, 1) (1, 0)) σ := by
    simpa [Function.comp_def] using ((ContinuousLinearMap.apply ℝ E (1, 0)).hasFDerivAt.comp
      (t₀, σ) df).comp_hasDerivAt σ ((hasDerivAt_const σ t₀).prodMk (hasDerivAt_id' σ))
  exact ⟨hd_t.congr_of_eventuallyEq hev_t, hd_s.congr_of_eventuallyEq hev_s⟩

private theorem deriv_deriv_comm_of_contDiffAt_two {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {F : ℝ → ℝ → E} {t₀ σ : ℝ}
    (hF : ContDiffAt ℝ 2 (Function.uncurry F) (t₀, σ)) :
    deriv (fun t ↦ deriv (F t) σ) t₀ = deriv (fun s ↦ deriv (fun t ↦ F t s) t₀) σ := by
  obtain ⟨hd_t, hd_s⟩ := hasDerivAt_mixed_partials_of_contDiffAt_two hF
  rw [hd_t.deriv, hd_s.deriv]
  exact (hF.isSymmSndFDerivAt (by simp)).eq (1, 0) (0, 1)

/-- A planar curve $\mathbf{x}(t, \sigma)$ evolving smoothly over an open time domain
$U \subseteq \mathbb{R}$ with nonvanishing local stretch $h(t, \sigma)$, tangent angle
$\theta(t, \sigma)$, scalar curvature $\kappa(t, \sigma) = \partial_s \theta(t, \sigma)$, and
Frenet velocity components $(v_t(t, \sigma), v_n(t, \sigma))$. -/
@[ext]
structure EvolvingPlanarCurve (U : Set ℝ) where
  /-- Spatial embedding $(t, \sigma) \mapsto \mathbf{x}(t, \sigma)$ in $\mathbb{R}^2$. -/
  pos : ℝ → ℝ → EuclideanSpace ℝ (Fin 2)
  /-- Local stretching factor $h(t, \sigma)$. -/
  stretch : ℝ → ℝ → ℝ
  /-- Tangent angle $\theta(t, \sigma)$. -/
  angle : ℝ → ℝ → ℝ
  /-- Scalar curvature $\kappa(t, \sigma)$. -/
  curvature : ℝ → ℝ → ℝ
  /-- Tangential velocity component $v_t(t, \sigma)$. -/
  velT : ℝ → ℝ → ℝ
  /-- Inward normal velocity component $v_n(t, \sigma)$. -/
  velN : ℝ → ℝ → ℝ
  /-- Openness of the time domain $U$. -/
  isOpen_domain : IsOpen U
  /-- Joint $C^2$ regularity of $\mathbf{x}$ on $U \times \mathbb{R}$. -/
  contDiffOn_pos : ContDiffOn ℝ 2 (Function.uncurry pos) (U ×ˢ Set.univ)
  /-- Joint $C^2$ regularity of $h$ on $U \times \mathbb{R}$. -/
  contDiffOn_stretch : ContDiffOn ℝ 2 (Function.uncurry stretch) (U ×ˢ Set.univ)
  /-- Joint $C^2$ regularity of $\theta$ on $U \times \mathbb{R}$. -/
  contDiffOn_angle : ContDiffOn ℝ 2 (Function.uncurry angle) (U ×ˢ Set.univ)
  /-- Joint $C^1$ regularity of $v_t$ on $U \times \mathbb{R}$. -/
  contDiffOn_velT : ContDiffOn ℝ 1 (Function.uncurry velT) (U ×ˢ Set.univ)
  /-- Joint $C^2$ regularity of $v_n$ on $U \times \mathbb{R}$. -/
  contDiffOn_velN : ContDiffOn ℝ 2 (Function.uncurry velN) (U ×ˢ Set.univ)
  /-- Spatial tangent relation $\partial_\sigma \mathbf{x} = h\mathbf{T}(\theta)$ on
  $U \times \mathbb{R}$. -/
  deriv_pos_σ : ∀ t ∈ U, ∀ σ, deriv (pos t) σ = stretch t σ • unitTangentVec (angle t σ)
  /-- Kinematic velocity relation $\partial_t \mathbf{x} = v_t\mathbf{T}(\theta) +
  v_n\mathbf{N}(\theta)$ on $U \times \mathbb{R}$. -/
  deriv_pos_t : ∀ t ∈ U, ∀ σ,
    deriv (fun t' ↦ pos t' σ) t = curveVelocity (angle t σ) (velT t σ) (velN t σ)
  /-- Arclength curvature definition $\kappa = \partial_s \theta$ on $U \times \mathbb{R}$. -/
  curvature_eq : ∀ t ∈ U, ∀ σ, curvature t σ = arcDeriv (stretch t) (angle t) σ
  /-- Nonvanishing stretch $h(t, \sigma) \neq 0$ on $U \times \mathbb{R}$. -/
  stretch_ne_zero : ∀ t ∈ U, ∀ σ, stretch t σ ≠ 0

namespace EvolvingPlanarCurve

private theorem mem_nhds_prod {U : Set ℝ} (hU : IsOpen U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    U ×ˢ (Set.univ : Set ℝ) ∈ 𝓝 (t₀, σ) :=
  prod_mem_nhds (hU.mem_nhds ht₀) univ_mem

private theorem contDiff_space {U : Set ℝ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {k : ℕ∞ω} {F : ℝ → ℝ → E} (hF : ContDiffOn ℝ k (Function.uncurry F) (U ×ˢ Set.univ))
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) : ContDiff ℝ k (F t₀) :=
  hF.comp_contDiff (contDiff_const.prodMk contDiff_id) (fun _ ↦ ⟨ht₀, trivial⟩)

private theorem diffAt_time {U : Set ℝ} (hU : IsOpen U) {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {k : ℕ∞ω} (hk : k ≠ 0) {F : ℝ → ℝ → E}
    (hF : ContDiffOn ℝ k (Function.uncurry F) (U ×ˢ Set.univ)) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    DifferentiableAt ℝ (fun t ↦ F t σ) t₀ :=
  ((hF.contDiffAt (mem_nhds_prod hU ht₀ σ)).comp t₀
    (contDiffAt_id.prodMk contDiffAt_const)).differentiableAt hk

private theorem contDiffOn_snd_deriv {U : Set ℝ} (hU : IsOpen U) {F : ℝ → ℝ → ℝ}
    (hF : ContDiffOn ℝ 2 (Function.uncurry F) (U ×ˢ Set.univ)) :
    ContDiffOn ℝ 1 (fun p : ℝ × ℝ ↦ deriv (F p.1) p.2) (U ×ˢ Set.univ) := by
  have hopen := hU.prod (isOpen_univ : IsOpen (Set.univ : Set ℝ))
  refine ((ContinuousLinearMap.apply ℝ ℝ (0, 1)).contDiff.comp_contDiffOn
    (hF.fderiv_of_isOpen hopen (m := 1) (by norm_num))).congr fun p hp ↦ ?_
  exact (hasDerivAt_partial_snd ((hF.contDiffAt (hopen.mem_nhds hp)).differentiableAt
    (by simp))).deriv

/-- Spatial $C^2$ regularity of the stretch factor $\sigma \mapsto h(t_0, \sigma)$ for $t_0 \in U$.
-/
@[fun_prop]
theorem contDiff_stretch_space {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContDiff ℝ 2 (C.stretch t₀) :=
  contDiff_space C.contDiffOn_stretch ht₀

/-- Spatial $C^2$ regularity of the tangent angle $\sigma \mapsto \theta(t_0, \sigma)$ for
$t_0 \in U$. -/
@[fun_prop]
theorem contDiff_angle_space {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContDiff ℝ 2 (C.angle t₀) :=
  contDiff_space C.contDiffOn_angle ht₀

/-- Spatial $C^1$ regularity of the tangential velocity $\sigma \mapsto v_t(t_0, \sigma)$ for
$t_0 \in U$. -/
@[fun_prop]
theorem contDiff_velT_space {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContDiff ℝ 1 (C.velT t₀) :=
  contDiff_space C.contDiffOn_velT ht₀

/-- Spatial $C^2$ regularity of the normal velocity $\sigma \mapsto v_n(t_0, \sigma)$ for
$t_0 \in U$. -/
@[fun_prop]
theorem contDiff_velN_space {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) :
    ContDiff ℝ 2 (C.velN t₀) :=
  contDiff_space C.contDiffOn_velN ht₀

/-- Joint $C^1$ regularity of scalar curvature on an `EvolvingPlanarCurve`. -/
@[fun_prop]
theorem contDiffOn_curvature_one {U : Set ℝ} (C : EvolvingPlanarCurve U) :
    ContDiffOn ℝ 1 (Function.uncurry C.curvature) (U ×ˢ Set.univ) := by
  refine (contDiffOn_arcDeriv_uncurry (C.contDiffOn_stretch.of_le (by norm_num))
    (fun p hp ↦ C.stretch_ne_zero p.1 hp.1 p.2)
    (contDiffOn_snd_deriv C.isOpen_domain C.contDiffOn_angle)).congr fun p hp ↦ ?_
  exact C.curvature_eq p.1 hp.1 p.2

/-- Spatial continuity of the scalar curvature $\sigma \mapsto \kappa(t_0, \sigma)$ for
$t_0 \in U$. -/
@[fun_prop]
theorem continuous_curvature_space {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) : Continuous (C.curvature t₀) :=
  (contDiff_space C.contDiffOn_curvature_one ht₀).continuous

/-- Time differentiability of $t \mapsto h(t, \sigma)$ at $t_0 \in U$. -/
theorem diffAt_stretch_time {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) : DifferentiableAt ℝ (fun t ↦ C.stretch t σ) t₀ :=
  diffAt_time C.isOpen_domain (by simp) C.contDiffOn_stretch ht₀ σ

/-- Time differentiability of $t \mapsto \theta(t, \sigma)$ at $t_0 \in U$. -/
theorem diffAt_angle_time {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) : DifferentiableAt ℝ (fun t ↦ C.angle t σ) t₀ :=
  diffAt_time C.isOpen_domain (by simp) C.contDiffOn_angle ht₀ σ

/-- Time differentiability of $t \mapsto \kappa(t, \sigma)$ at $t_0 \in U$. -/
theorem diffAt_curvature_time {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) : DifferentiableAt ℝ (fun t ↦ C.curvature t σ) t₀ :=
  diffAt_time C.isOpen_domain (by simp) C.contDiffOn_curvature_one ht₀ σ

private theorem frenet_eq_at {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ C.stretch t σ) t₀ • unitTangentVec (C.angle t₀ σ) +
        (C.stretch t₀ σ * deriv (fun t ↦ C.angle t σ) t₀) • unitNormalVec (C.angle t₀ σ) =
      stretchEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ •
        unitTangentVec (C.angle t₀ σ) +
        (C.stretch t₀ σ *
          angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ) •
          unitNormalVec (C.angle t₀ σ) := by
  have hcomm := deriv_deriv_comm_of_contDiffAt_two
    (C.contDiffOn_pos.contDiffAt (mem_nhds_prod C.isOpen_domain ht₀ σ))
  have hev_t : (fun t ↦ deriv (C.pos t) σ) =ᶠ[𝓝 t₀]
      fun t ↦ C.stretch t σ • unitTangentVec (C.angle t σ) := by
    filter_upwards [C.isOpen_domain.mem_nhds ht₀] with t ht; exact C.deriv_pos_σ t ht σ
  rw [hev_t.deriv_eq, funext fun s ↦ C.deriv_pos_t t₀ ht₀ s,
    (hasDerivAt_stretch_smul_unitTangentVec
      (C.diffAt_stretch_time ht₀ σ) (C.diffAt_angle_time ht₀ σ)).deriv,
    deriv_curveVelocity_eq (C.stretch_ne_zero t₀ ht₀ σ) (C.curvature_eq t₀ ht₀ σ)
      ((C.contDiff_angle_space ht₀).differentiable (by simp) σ)
      ((C.contDiff_velT_space ht₀).differentiable (by simp) σ)
      ((C.contDiff_velN_space ht₀).differentiable (by simp) σ)] at hcomm
  exact hcomm

/-- Stretch evolution equation $\partial_t h = h(\partial_s v_t - \kappa v_n)$ on a $C^2$
evolving planar curve, proved via Schwarz's mixed-partial symmetry on $\mathbf{x}(t, \sigma)$. -/
theorem deriv_stretch_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ C.stretch t σ) t₀ =
      stretchEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ :=
  eq_of_frenet_eq_left (C.frenet_eq_at ht₀ σ)

/-- Metric-factor evolution equation $\partial_t g = 2g(\partial_s v_t - \kappa v_n)$ for
$g = h^2$ on a $C^2$ evolving planar curve. -/
theorem deriv_metricFactor_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ metricFactor (C.stretch t) σ) t₀ =
      metricEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ := by
  have hh_t := C.diffAt_stretch_time ht₀ σ
  rw [(hasDerivAt_metricFactor hh_t.hasDerivAt).deriv, C.deriv_stretch_eq ht₀ σ,
    ← metricEvolutionRate_eq_two_mul_stretch]

/-- Embedding-metric evolution equation $\partial_t(|\partial_\sigma \mathbf{x}|^2) =
2g(\partial_s v_t - \kappa v_n)$ on a $C^2$ evolving planar curve. -/
theorem deriv_curveMetric_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ curveMetric (C.pos t) σ) t₀ =
      metricEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ := by
  have hev : (fun t ↦ curveMetric (C.pos t) σ) =ᶠ[𝓝 t₀]
      fun t ↦ metricFactor (C.stretch t) σ := by
    filter_upwards [C.isOpen_domain.mem_nhds ht₀] with t ht
    exact curveMetric_of_deriv_eq_smul (C.deriv_pos_σ t ht σ)
  rw [hev.deriv_eq, C.deriv_metricFactor_eq ht₀ σ]

/-- Tangent-angle evolution equation $\partial_t \theta = \partial_s v_n + \kappa v_t$ on a $C^2$
evolving planar curve. -/
theorem deriv_angle_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    deriv (fun t ↦ C.angle t σ) t₀ =
      angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ :=
  mul_left_cancel₀ (C.stretch_ne_zero t₀ ht₀ σ) (eq_of_frenet_eq_right (C.frenet_eq_at ht₀ σ))

/-- Time derivative (`HasDerivAt`) of $h(t, \sigma)\mathbf{T}(\theta(t, \sigma))$ along an
`EvolvingPlanarCurve` at $t_0 \in U$. -/
theorem hasDerivAt_stretch_smul_unitTangentVec {U : Set ℝ} (C : EvolvingPlanarCurve U)
    {t₀ : ℝ} (ht₀ : t₀ ∈ U) (σ : ℝ) :
    HasDerivAt (fun t ↦ C.stretch t σ • unitTangentVec (C.angle t σ))
      (stretchEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ •
          unitTangentVec (C.angle t₀ σ) +
        (C.stretch t₀ σ *
          angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ) •
          unitNormalVec (C.angle t₀ σ))
      t₀ := by
  have hd := Papers.arxiv_2602_22977.hasDerivAt_stretch_smul_unitTangentVec
    (C.diffAt_stretch_time ht₀ σ) (C.diffAt_angle_time ht₀ σ)
  rwa [C.deriv_stretch_eq ht₀ σ, C.deriv_angle_eq ht₀ σ] at hd

/-- Time derivative of $h(t, \sigma)\mathbf{T}(\theta(t, \sigma))$ along an
`EvolvingPlanarCurve` at $t_0 \in U$. -/
theorem deriv_stretch_smul_unitTangentVec {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) (σ : ℝ) :
    deriv (fun t ↦ C.stretch t σ • unitTangentVec (C.angle t σ)) t₀ =
      stretchEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ •
          unitTangentVec (C.angle t₀ σ) +
        (C.stretch t₀ σ *
          angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ) •
          unitNormalVec (C.angle t₀ σ) :=
  (C.hasDerivAt_stretch_smul_unitTangentVec ht₀ σ).deriv

/-- Time derivative $\partial_t \mathbf{T} = (\partial_s v_n + \kappa v_t)\mathbf{N}$ of the unit
tangent vector on a $C^2$ evolving planar curve. -/
theorem deriv_unitTangentVec_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ unitTangentVec (C.angle t σ)) t₀ =
      angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ •
        unitNormalVec (C.angle t₀ σ) := by
  rw [(hasDerivAt_comp_unitTangentVec (C.diffAt_angle_time ht₀ σ)).deriv, C.deriv_angle_eq ht₀ σ]

/-- Time derivative $\partial_t \mathbf{N} = -(\partial_s v_n + \kappa v_t)\mathbf{T}$ of the unit
normal vector on a $C^2$ evolving planar curve. -/
theorem deriv_unitNormalVec_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ unitNormalVec (C.angle t σ)) t₀ =
      -angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ •
        unitTangentVec (C.angle t₀ σ) := by
  rw [(hasDerivAt_comp_unitNormalVec (C.diffAt_angle_time ht₀ σ)).deriv, C.deriv_angle_eq ht₀ σ]

/-- Time derivative $\partial_t(\partial_s f) = -(\partial_s v_t - \kappa v_n)\partial_s f$ of the
arclength derivative operator acting on a fixed material-frame profile $f$. -/
theorem deriv_arcDeriv_fixed_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) (f : ℝ → ℝ) {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) (σ : ℝ) :
    deriv (fun t ↦ arcDeriv (C.stretch t) f σ) t₀ =
      -(arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) *
        arcDeriv (C.stretch t₀) f σ :=
  Papers.arxiv_2602_22977.deriv_arcDeriv_fixed_eq f (C.stretch_ne_zero t₀ ht₀ σ)
    (C.diffAt_stretch_time ht₀ σ) (C.deriv_stretch_eq ht₀ σ)

/-- Scalar curvature evolution equation
$\partial_t \kappa = (\partial_s^2 + \kappa^2)v_n + (\partial_s \kappa)v_t$ on a $C^2$ evolving
planar curve, proved unconditionally via Schwarz's mixed-partial symmetry on both
$\mathbf{x}(t, \sigma)$ and $\theta(t, \sigma)$. -/
theorem deriv_curvature_eq {U : Set ℝ} (C : EvolvingPlanarCurve U) {t₀ : ℝ} (ht₀ : t₀ ∈ U)
    (σ : ℝ) :
    deriv (fun t ↦ C.curvature t σ) t₀ =
      curvatureEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀) σ := by
  have hh_ne := C.stretch_ne_zero t₀ ht₀ σ
  have hh_t := C.diffAt_stretch_time ht₀ σ
  have hθ_at := C.contDiffOn_angle.contDiffAt (mem_nhds_prod C.isOpen_domain ht₀ σ)
  have hdθ_t := (hasDerivAt_mixed_partials_of_contDiffAt_two hθ_at).1.differentiableAt
  have hcomm_θ : deriv (fun t ↦ deriv (C.angle t) σ) t₀ =
      deriv (angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀)) σ := by
    rw [deriv_deriv_comm_of_contDiffAt_two hθ_at]; congr 1; ext s; exact C.deriv_angle_eq ht₀ s
  have hh_s := (C.contDiff_stretch_space ht₀).differentiable (by simp) σ
  have hvt_s := (C.contDiff_velT_space ht₀).differentiable (by simp) σ
  have hdθ_s := (C.contDiff_angle_space ht₀).differentiable_deriv_two σ
  have hκ_s : DifferentiableAt ℝ (C.curvature t₀) σ := by
    rw [funext (C.curvature_eq t₀ ht₀)]
    exact differentiableAt_arcDeriv hh_s hh_ne hdθ_s
  have hdvn : DifferentiableAt ℝ (arcDeriv (C.stretch t₀) (C.velN t₀)) σ :=
    differentiableAt_arcDeriv hh_s hh_ne ((C.contDiff_velN_space ht₀).differentiable_deriv_two σ)
  have hev_κ : (fun t ↦ C.curvature t σ) =ᶠ[𝓝 t₀]
      fun t ↦ arcDeriv (C.stretch t) (C.angle t) σ := by
    filter_upwards [C.isOpen_domain.mem_nhds ht₀] with t ht
    exact C.curvature_eq t ht σ
  have hprod := hasDerivAt_arcDeriv_both hh_ne hh_t.hasDerivAt hdθ_t.hasDerivAt
  have hang_deriv : (C.stretch t₀ σ)⁻¹ *
      deriv (angleEvolutionRate (C.stretch t₀) (C.curvature t₀) (C.velT t₀) (C.velN t₀)) σ =
      arcDeriv2 (C.stretch t₀) (C.velN t₀) σ +
        (arcDeriv (C.stretch t₀) (C.curvature t₀) σ * C.velT t₀ σ +
          C.curvature t₀ σ * arcDeriv (C.stretch t₀) (C.velT t₀) σ) := by
    refine (inv_mul_eq_iff_eq_mul₀ hh_ne).mpr ?_
    rw [← arcDeriv_angleEvolutionRate hdvn hκ_s hvt_s,
      mul_arcDeriv_eq_deriv (C.stretch t₀) _ hh_ne]
  rw [hev_κ.deriv_eq, hprod.deriv, hcomm_θ, hang_deriv, C.deriv_stretch_eq ht₀ σ,
    ← C.curvature_eq t₀ ht₀ σ]
  unfold stretchEvolutionRate curvatureEvolutionRate
  field_simp
  ring

end EvolvingPlanarCurve

/-! ### Section 3: Non-Degenerate Benchmark — Time-Varying Expanding and Rotating Circle -/

/-- Concrete non-degenerate evolving circular loop of radius $R(t) = R_0 + v_0 t > 0$ and angular
rotation rate $\Omega$, embedded by $\mathbf{x}(t, \sigma) = -R(t)\mathbf{N}(\sigma + \Omega t)$
over the open time domain $\{t \in \mathbb{R} \mid 0 < R_0 + v_0 t\}$. -/
noncomputable def expandingCircleCurve (R₀ v₀ Ω : ℝ) :
    EvolvingPlanarCurve {t : ℝ | 0 < R₀ + v₀ * t} where
  pos t σ := -(R₀ + v₀ * t) • unitNormalVec (σ + Ω * t)
  stretch t _ := R₀ + v₀ * t
  angle t σ := σ + Ω * t
  curvature t _ := (R₀ + v₀ * t)⁻¹
  velT t _ := Ω * (R₀ + v₀ * t)
  velN _ _ := -v₀
  isOpen_domain :=
    isOpen_lt continuous_const (continuous_const.add (continuous_const.mul continuous_id'))
  contDiffOn_pos := by
    have hφ : ContDiff ℝ 2 (fun p : ℝ × ℝ ↦ p.2 + Ω * p.1) :=
      contDiff_snd.add (contDiff_const.mul contDiff_fst)
    exact ((contDiff_const.add (contDiff_const.mul contDiff_fst)).neg.smul
      (contDiff_unitNormalVec.comp hφ)).contDiffOn
  contDiffOn_stretch := (contDiff_const.add (contDiff_const.mul contDiff_fst)).contDiffOn
  contDiffOn_angle := (contDiff_snd.add (contDiff_const.mul contDiff_fst)).contDiffOn
  contDiffOn_velT :=
    (contDiff_const.mul (contDiff_const.add (contDiff_const.mul contDiff_fst))).contDiffOn
  contDiffOn_velN := contDiffOn_const
  deriv_pos_σ t _ σ := by
    have hθ : HasDerivAt (fun s ↦ s + Ω * t) 1 σ := (hasDerivAt_id σ).add_const (Ω * t)
    have hN := hasDerivAt_comp_unitNormalVec hθ.differentiableAt
    rw [hθ.deriv] at hN
    have hsmul : HasDerivAt (fun s ↦ -(R₀ + v₀ * t) • unitNormalVec (s + Ω * t))
        (-(R₀ + v₀ * t) • (-(1 : ℝ) • unitTangentVec (σ + Ω * t))) σ :=
      hN.const_smul (-(R₀ + v₀ * t))
    rw [hsmul.deriv]; ext i; fin_cases i <;> simp <;> ring
  deriv_pos_t t _ σ := by
    have hR : HasDerivAt (fun t' ↦ -(R₀ + v₀ * t')) (-v₀) t := by
      convert ((hasDerivAt_const t R₀).add ((hasDerivAt_id' t).const_mul v₀)).neg using 1; ring
    have hθ : HasDerivAt (fun t' ↦ σ + Ω * t') Ω t := by
      convert (hasDerivAt_const t σ).add ((hasDerivAt_id' t).const_mul Ω) using 1; ring
    have hN := hasDerivAt_comp_unitNormalVec hθ.differentiableAt
    rw [hθ.deriv] at hN
    have hprod : HasDerivAt (fun t' ↦ -(R₀ + v₀ * t') • unitNormalVec (σ + Ω * t'))
        (-(R₀ + v₀ * t) • (-Ω • unitTangentVec (σ + Ω * t)) +
          (-v₀) • unitNormalVec (σ + Ω * t)) t := hR.smul hN
    rw [hprod.deriv]; unfold curveVelocity; ext i; fin_cases i <;> simp <;> ring
  curvature_eq t _ σ := (arcDeriv_id_add_const (fun _ ↦ R₀ + v₀ * t) (Ω * t) σ).symm
  stretch_ne_zero _ ht _ := ne_of_gt ht

/-- Position evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_pos (R₀ v₀ Ω t σ : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).pos t σ =
      -(R₀ + v₀ * t) • unitNormalVec (σ + Ω * t) := by rfl

/-- Stretch evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_stretch (R₀ v₀ Ω t : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).stretch t = fun _ ↦ R₀ + v₀ * t := by rfl

/-- Tangent-angle evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_angle (R₀ v₀ Ω t : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).angle t = fun σ ↦ σ + Ω * t := by rfl

/-- Curvature evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_curvature (R₀ v₀ Ω t : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).curvature t = fun _ ↦ (R₀ + v₀ * t)⁻¹ := by rfl

/-- Tangential velocity evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_velT (R₀ v₀ Ω t : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).velT t = fun _ ↦ Ω * (R₀ + v₀ * t) := by rfl

/-- Normal velocity evaluation of `expandingCircleCurve`. -/
@[simp, grind =]
theorem expandingCircleCurve_velN (R₀ v₀ Ω t : ℝ) :
    (expandingCircleCurve R₀ v₀ Ω).velN t = fun _ ↦ -v₀ := by rfl

private theorem integral_cos_add_const_eq_zero (c : ℝ) :
    (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.cos (σ + c)) = 0 := by
  have hd : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun y ↦ Real.sin (y + c)) (Real.cos (x + c)) x := fun x _ ↦ by
    simpa using ((hasDerivAt_id' x).add_const c).sin
  rw [integral_eq_sub_of_hasDerivAt hd
    ((Real.continuous_cos.comp (continuous_id'.add continuous_const)).intervalIntegrable _ _),
    show 2 * Real.pi + c = c + 2 * Real.pi by ring, Real.sin_add_two_pi, zero_add, sub_self]

/-- At every admissible time $R_0 + v_0 t > 0$, the expanding and rotating circular loop satisfies
the global closure constraint `IsClosedLoop` and has turning number $m = 1$. -/
theorem expandingCircleCurve_closed_and_turning (R₀ v₀ Ω : ℝ) {t : ℝ} (ht : 0 < R₀ + v₀ * t) :
    IsClosedLoop ((expandingCircleCurve R₀ v₀ Ω).stretch t)
        ((expandingCircleCurve R₀ v₀ Ω).angle t) ∧
      HasTurningNumber ((expandingCircleCurve R₀ v₀ Ω).stretch t)
        ((expandingCircleCurve R₀ v₀ Ω).curvature t) 1 := by
  simp only [expandingCircleCurve_stretch, expandingCircleCurve_angle,
    expandingCircleCurve_curvature]
  refine ⟨?_, hasTurningNumber_circle (ne_of_gt ht)⟩
  refine (isClosedLoop_iff_cos_sin_integral_eq_zero continuous_const
    (continuous_id'.add continuous_const)).mpr ?_
  have hsin : (∫ σ in (0 : ℝ)..(2 * Real.pi), Real.sin (σ + Ω * t)) = 0 := by
    rw [show (fun σ ↦ Real.sin (σ + Ω * t)) = fun σ ↦ Real.cos (σ + (Ω * t - Real.pi / 2)) by
      ext σ; rw [← add_sub_assoc, Real.cos_sub_pi_div_two], integral_cos_add_const_eq_zero]
  simp only [Pi.add_apply, intervalIntegral.integral_mul_const, integral_cos_add_const_eq_zero,
    hsin, zero_mul, and_self]

/-- Explicit kinematic verification on `expandingCircleCurve`: the general Schwarz-derived
stretch and curvature evolution theorems evaluate to $\partial_t h = v_0$ and
$\partial_t \kappa = -v_0 / (R_0 + v_0 t_0)^2$. -/
theorem expandingCircleCurve_deriv_stretch_and_curvature (R₀ v₀ Ω : ℝ) {t₀ : ℝ}
    (ht₀ : 0 < R₀ + v₀ * t₀) (σ : ℝ) :
    deriv (fun t ↦ (expandingCircleCurve R₀ v₀ Ω).stretch t σ) t₀ = v₀ ∧
      deriv (fun t ↦ (expandingCircleCurve R₀ v₀ Ω).curvature t σ) t₀ =
        -v₀ / (R₀ + v₀ * t₀) ^ 2 := by
  have hR : R₀ + v₀ * t₀ ≠ 0 := ne_of_gt ht₀
  rw [(expandingCircleCurve R₀ v₀ Ω).deriv_stretch_eq ht₀ σ,
    (expandingCircleCurve R₀ v₀ Ω).deriv_curvature_eq ht₀ σ]
  unfold stretchEvolutionRate curvatureEvolutionRate
  simp only [expandingCircleCurve_stretch, expandingCircleCurve_curvature,
    expandingCircleCurve_velT, expandingCircleCurve_velN, arcDeriv2_const, arcDeriv_const]
  exact ⟨by field_simp; ring, by field_simp; ring⟩

/-! ### Section 4: Scalar Concentration Field Kinematics and Conservation Laws -/

/-- Lagrangian particle number density $\rho_L(\sigma) = dN / d\sigma$ per unit material
coordinate. -/
noncomputable def lagrangianDensity (N : ℝ → ℝ) (σ : ℝ) : ℝ := deriv N σ

/-- Physical (Eulerian) particle number density $\rho_E(\sigma) = \rho_L(\sigma) / h(\sigma)$ per
unit physical arclength. -/
noncomputable def eulerianDensity (h ρ_L : ℝ → ℝ) (σ : ℝ) : ℝ := ρ_L σ / h σ

/-- The Eulerian particle density of a cumulative particle distribution $N$ equals the physical
arclength derivative $\partial_s N$. -/
theorem eulerianDensity_lagrangianDensity (h N : ℝ → ℝ) (σ : ℝ) :
    eulerianDensity h (lagrangianDensity N) σ = arcDeriv h N σ := by
  unfold eulerianDensity lagrangianDensity
  by_cases hh : h σ = 0
  · rw [hh, div_zero, arcDeriv_of_stretch_eq_zero hh]
  · rw [← mul_arcDeriv_eq_deriv h N hh, mul_div_cancel_left₀ _ hh]

/-- Maximal particle density $\rho_{\max}(\sigma) = h(\sigma)\rho_0$ per unit material coordinate
$\sigma$ corresponding to close-packed physical density $\rho_0$. -/
def maxSigmaDensity (ρ₀ : ℝ) (h : ℝ → ℝ) (σ : ℝ) : ℝ := h σ * ρ₀

/-- Normalized particle occupation concentration
$c(\sigma) = \rho_L(\sigma) / (h(\sigma)\rho_0)$. -/
noncomputable def concentrationFromLagrangian (ρ₀ : ℝ) (h ρ_L : ℝ → ℝ) (σ : ℝ) : ℝ :=
  ρ_L σ / (h σ * ρ₀)

/-- The occupation concentration equals the ratio $\rho_E / \rho_0$ of the Eulerian density to the
close-packed physical reference density. -/
theorem eulerianDensity_div_eq_concentrationFromLagrangian (ρ₀ : ℝ) (h ρ_L : ℝ → ℝ) (σ : ℝ) :
    eulerianDensity h ρ_L σ / ρ₀ = concentrationFromLagrangian ρ₀ h ρ_L σ := by
  unfold eulerianDensity concentrationFromLagrangian
  rw [div_div]

/-- The occupation concentration equals the ratio $\rho_L / \rho_{\max}$ of the Lagrangian density
to the maximal material-coordinate density. -/
theorem div_maxSigmaDensity_eq_concentrationFromLagrangian (ρ₀ : ℝ) (h ρ_L : ℝ → ℝ) (σ : ℝ) :
    ρ_L σ / maxSigmaDensity ρ₀ h σ = concentrationFromLagrangian ρ₀ h ρ_L σ := by rfl

/-- Total tangential velocity $v_t^p = v_t + v_{\mathrm{rel}}$ of an adsorbed particle moving with
relative diffusive slip $v_{\mathrm{rel}}$ along the filament. -/
def particleTangentialVelocity (v_t v_rel : ℝ) : ℝ := v_t + v_rel

/-- Normalized physical coverage flux $J(\sigma) = \rho_0^{-1} J_L(\sigma)$. -/
noncomputable def normalizedFlux (ρ₀ : ℝ) (J_L : ℝ → ℝ) (σ : ℝ) : ℝ := J_L σ / ρ₀

/-- The normalized flux vanishes when the Lagrangian particle flux $J_L$ vanishes identically. -/
@[simp]
theorem normalizedFlux_zero (ρ₀ : ℝ) :
    normalizedFlux ρ₀ (fun _ ↦ 0) = fun _ ↦ 0 := by
  ext σ
  unfold normalizedFlux
  exact zero_div ρ₀

/-- Convective relative coverage flux $J = c v_{\mathrm{rel}}$ generated by relative slip velocity
$v_{\mathrm{rel}}$ along the filament. -/
def convectiveRelFlux (c v_rel : ℝ) : ℝ := c * v_rel

/-- Change-of-variables identity $\int_{\sigma_1}^{\sigma_2} \rho_E(\sigma)h(\sigma)\,d\sigma =
\rho_0 \int_{\sigma_1}^{\sigma_2} c(\sigma)h(\sigma)\,d\sigma =
\int_{\sigma_1}^{\sigma_2} \rho_L(\sigma)\,d\sigma$ on any material subinterval with nonvanishing
stretch. -/
theorem integral_eulerianDensity_and_concentration_eq {ρ₀ : ℝ} {h ρ_L : ℝ → ℝ} {σ₁ σ₂ : ℝ}
    (hρ₀ : ρ₀ ≠ 0) (hh : ∀ s ∈ Set.uIcc σ₁ σ₂, h s ≠ 0) :
    (∫ s in σ₁..σ₂, eulerianDensity h ρ_L s * h s) = (∫ s in σ₁..σ₂, ρ_L s) ∧
      ρ₀ * (∫ s in σ₁..σ₂, concentrationFromLagrangian ρ₀ h ρ_L s * h s) =
        ∫ s in σ₁..σ₂, ρ_L s := by
  refine ⟨intervalIntegral.integral_congr fun s hs ↦ ?_, ?_⟩
  · unfold eulerianDensity
    exact div_mul_cancel₀ _ (hh s hs)
  · rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun s hs ↦ ?_
    have hden : h s ≠ 0 := hh s hs
    unfold concentrationFromLagrangian
    field_simp

/-- If a continuous Lagrangian density variation vanishes over every material subinterval
$[\sigma_1, \sigma_2]$, then it vanishes pointwise at every material point $\sigma$. -/
theorem eq_zero_of_intervalIntegral_eq_zero {δρ_L : ℝ → ℝ} (hcont : Continuous δρ_L)
    (hint : ∀ σ₁ σ₂ : ℝ, (∫ s in σ₁..σ₂, δρ_L s) = 0) (σ : ℝ) :
    δρ_L σ = 0 := by
  have hderiv : HasDerivAt (fun s ↦ ∫ u in (0 : ℝ)..s, δρ_L u) (δρ_L σ) σ :=
    integral_hasDerivAt_right (hcont.intervalIntegrable 0 σ)
      (hcont.stronglyMeasurableAtFilter volume (nhds σ)) hcont.continuousAt
  exact hderiv.unique (by simpa [hint 0] using hasDerivAt_const σ (0 : ℝ))

/-- Leibniz differentiation under the interval integral sign for a $C^1$ bivariate integrand
$(t, s) \mapsto F(t, s)$ on any compact material subinterval $[\sigma_1, \sigma_2]$. -/
theorem hasDerivAt_intervalIntegral_of_contDiff_one {F : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ 1 (Function.uncurry F)) (t₀ σ₁ σ₂ : ℝ) :
    HasDerivAt (fun t ↦ ∫ s in σ₁..σ₂, F t s)
      (∫ s in σ₁..σ₂, deriv (fun t ↦ F t s) t₀) t₀ := by
  have hfderiv_raw : HasFDerivAt (fun t ↦ ∫ s in σ₁..σ₂, F t s)
      (∫ s in σ₁..σ₂, fderiv ℝ (fun t ↦ F t s) t₀) t₀ :=
    intervalIntegral.hasFDerivAt_integral_of_contDiffOn (Filter.univ_mem : Set.univ ∈ 𝓝 t₀)
      hF.contDiffOn
  have hG_diff : Differentiable ℝ (Function.uncurry F) := hF.differentiable (by simp)
  have hφ_eq : (fun s ↦ fderiv ℝ (fun t ↦ F t s) t₀) =
      fun s ↦ ContinuousLinearMap.smulRight (1 : ℝ →L[ℝ] ℝ)
        (fderiv ℝ (Function.uncurry F) (t₀, s) (1, 0)) := by
    ext s; rw [(hasDerivAt_partial_fst (hG_diff (t₀, s))).hasFDerivAt.fderiv]; rfl
  have hcont_ev : Continuous (fun s ↦ fderiv ℝ (Function.uncurry F) (t₀, s) (1, 0)) :=
    ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hF.continuous_fderiv (by simp))).comp (continuous_const.prodMk continuous_id')
  have hcont_φ : Continuous (fun s ↦ fderiv ℝ (fun t ↦ F t s) t₀) := by
    rw [hφ_eq]; exact (ContinuousLinearMap.smulRightL ℝ ℝ ℝ 1).continuous.comp hcont_ev
  have happly := ContinuousLinearMap.intervalIntegral_apply
    (hcont_φ.intervalIntegrable (μ := volume) σ₁ σ₂) (1 : ℝ)
  exact (show (∫ s in σ₁..σ₂, fderiv ℝ (fun t ↦ F t s) t₀) 1 =
    ∫ s in σ₁..σ₂, deriv (fun t ↦ F t s) t₀ by rw [happly]; rfl) ▸ hfderiv_raw.hasDerivAt

/-- Material-subinterval conservation
$\frac{d}{dt}\int_{\sigma_1}^{\sigma_2} \rho_L(t, \sigma)\,d\sigma = 0$ for all
$\sigma_1, \sigma_2$ implies pointwise conservation $\partial_t \rho_L(t_0, \sigma) = 0$ for any
$C^1$ field $\rho_L$. -/
theorem deriv_lagrangian_eq_zero_of_subinterval_conservation {ρ_L : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (hρ : ContDiff ℝ 1 (Function.uncurry ρ_L))
    (hcons : ∀ σ₁ σ₂ : ℝ, deriv (fun t ↦ ∫ s in σ₁..σ₂, ρ_L t s) t₀ = 0) (σ : ℝ) :
    deriv (fun t ↦ ρ_L t σ) t₀ = 0 := by
  have hG_diff : Differentiable ℝ (Function.uncurry ρ_L) := hρ.differentiable (by simp)
  have hcont : Continuous (fun s ↦ deriv (fun t ↦ ρ_L t s) t₀) := by
    rw [show (fun s ↦ deriv (fun t ↦ ρ_L t s) t₀) =
      fun s ↦ fderiv ℝ (Function.uncurry ρ_L) (t₀, s) (1, 0) from
      funext fun s ↦ (hasDerivAt_partial_fst (hG_diff (t₀, s))).deriv]
    exact ((ContinuousLinearMap.apply ℝ ℝ (1, 0)).continuous.comp
      (hρ.continuous_fderiv (by simp))).comp (continuous_const.prodMk continuous_id')
  refine eq_zero_of_intervalIntegral_eq_zero hcont (fun σ₁ σ₂ ↦ ?_) σ
  rw [← (hasDerivAt_intervalIntegral_of_contDiff_one hρ t₀ σ₁ σ₂).deriv, hcons σ₁ σ₂]

/-- Kinematic-diffusive evolution equation $\partial_t c = -c(\partial_s v_t - \kappa v_n) -
\partial_s J$ derived from the Lagrangian continuity law $\partial_t \rho_L + \partial_\sigma J_L
= 0$ and the stretch evolution rate $\partial_t h = h(\partial_s v_t - \kappa v_n)$. -/
theorem deriv_concentrationFromLagrangian_of_continuity {ρ₀ : ℝ} {h ρ_L : ℝ → ℝ → ℝ}
    {κ v_t v_n J_L : ℝ → ℝ} {t₀ σ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hh_ne : h t₀ σ ≠ 0)
    (hh_t : DifferentiableAt ℝ (fun t ↦ h t σ) t₀)
    (hρ_t : DifferentiableAt ℝ (fun t ↦ ρ_L t σ) t₀)
    (hcont : deriv (fun t ↦ ρ_L t σ) t₀ + deriv J_L σ = 0)
    (hht : deriv (fun t ↦ h t σ) t₀ = stretchEvolutionRate (h t₀) κ v_t v_n σ) :
    deriv (fun t ↦ concentrationFromLagrangian ρ₀ (h t) (ρ_L t) σ) t₀ =
      -concentrationFromLagrangian ρ₀ (h t₀) (ρ_L t₀) σ *
        (arcDeriv (h t₀) v_t σ - κ σ * v_n σ) -
        arcDeriv (h t₀) (normalizedFlux ρ₀ J_L) σ := by
  have hdiv : HasDerivAt (fun t ↦ ρ_L t σ / (h t σ * ρ₀))
      ((deriv (fun t ↦ ρ_L t σ) t₀ * (h t₀ σ * ρ₀) -
        ρ_L t₀ σ * (deriv (fun t ↦ h t σ) t₀ * ρ₀)) / (h t₀ σ * ρ₀) ^ 2) t₀ :=
    hρ_t.hasDerivAt.div (hh_t.hasDerivAt.mul_const ρ₀) (mul_ne_zero hh_ne hρ₀)
  have hJ : arcDeriv (h t₀) (normalizedFlux ρ₀ J_L) σ = (h t₀ σ)⁻¹ * (deriv J_L σ / ρ₀) := by
    refine (eq_inv_mul_iff_mul_eq₀ hh_ne).mpr ?_
    unfold normalizedFlux
    rw [arcDeriv_div_const, ← mul_div_assoc, mul_arcDeriv_eq_deriv (h t₀) J_L hh_ne]
  unfold concentrationFromLagrangian
  rw [hdiv.deriv, eq_neg_of_add_eq_zero_left hcont, hht, hJ]
  unfold stretchEvolutionRate
  field_simp
  ring

/-- Pure-advection variation $\partial_t c = -c(\partial_s v_t - \kappa v_n)$ of the concentration
field when the Lagrangian particle density is locally conserved ($\partial_t \rho_L = 0$). -/
theorem deriv_concentrationFromLagrangian_advection {ρ₀ : ℝ} {h ρ_L : ℝ → ℝ → ℝ}
    {κ v_t v_n : ℝ → ℝ} {t₀ σ : ℝ} (hρ₀ : ρ₀ ≠ 0) (hh_ne : h t₀ σ ≠ 0)
    (hh_t : DifferentiableAt ℝ (fun t ↦ h t σ) t₀)
    (hρ_t : DifferentiableAt ℝ (fun t ↦ ρ_L t σ) t₀)
    (hρ_zero : deriv (fun t ↦ ρ_L t σ) t₀ = 0)
    (hht : deriv (fun t ↦ h t σ) t₀ = stretchEvolutionRate (h t₀) κ v_t v_n σ) :
    deriv (fun t ↦ concentrationFromLagrangian ρ₀ (h t) (ρ_L t) σ) t₀ =
      -concentrationFromLagrangian ρ₀ (h t₀) (ρ_L t₀) σ *
        (arcDeriv (h t₀) v_t σ - κ σ * v_n σ) := by
  have h0 := deriv_concentrationFromLagrangian_of_continuity (J_L := fun _ ↦ 0) hρ₀ hh_ne hh_t
    hρ_t (by simp [hρ_zero]) hht
  rw [normalizedFlux_zero, arcDeriv_const, sub_zero] at h0
  exact h0

/-- End-to-end pure-stretch advection theorem on a $C^2$ evolving planar curve: subinterval
invariance of integrated Lagrangian density implies
$\partial_t c = -c(\partial_s v_t - \kappa v_n)$. -/
theorem EvolvingPlanarCurve.deriv_concentrationFromLagrangian_of_subinterval_conservation
    {U : Set ℝ} (C : EvolvingPlanarCurve U) {ρ₀ : ℝ} {ρ_L : ℝ → ℝ → ℝ} {t₀ : ℝ}
    (ht₀ : t₀ ∈ U) (hρ₀ : ρ₀ ≠ 0) (hρ : ContDiff ℝ 1 (Function.uncurry ρ_L))
    (hcons : ∀ σ₁ σ₂ : ℝ, deriv (fun t ↦ ∫ s in σ₁..σ₂, ρ_L t s) t₀ = 0) (σ : ℝ) :
    deriv (fun t ↦ concentrationFromLagrangian ρ₀ (C.stretch t) (ρ_L t) σ) t₀ =
      -concentrationFromLagrangian ρ₀ (C.stretch t₀) (ρ_L t₀) σ *
        (arcDeriv (C.stretch t₀) (C.velT t₀) σ - C.curvature t₀ σ * C.velN t₀ σ) := by
  have hh_t := C.diffAt_stretch_time ht₀ σ
  have hρ_t : DifferentiableAt ℝ (fun t ↦ ρ_L t σ) t₀ :=
    (hρ.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) t₀
  exact deriv_concentrationFromLagrangian_advection hρ₀ (C.stretch_ne_zero t₀ ht₀ σ) hh_t hρ_t
    (deriv_lagrangian_eq_zero_of_subinterval_conservation hρ hcons σ) (C.deriv_stretch_eq ht₀ σ)

end Papers.arxiv_2602_22977
