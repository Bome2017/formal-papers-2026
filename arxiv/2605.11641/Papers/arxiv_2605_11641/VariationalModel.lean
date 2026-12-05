module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rafael López, "The Newton's problem
   assuming non-constant density of the fluid", arXiv:2605.11641,
   https://arxiv.org/abs/2605.11641. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Gradient.Basic
public import Mathlib.Analysis.InnerProductSpace.Laplacian
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Analysis.Calculus.LineDeriv.IntegrationByParts
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.MeasureTheory.Measure.OpenPos
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff
import TauCeti.Analysis.Calculus.Gradient
import TauCeti.Analysis.Calculus.SecondDerivative
import TauCeti.Analysis.InnerProductSpace.Laplacian.Basic
import TauCeti.Analysis.InnerProductSpace.NormPow

/-!
# Variational Model and Planar Euler–Lagrange Equation for Stratified-Fluid Resistance

This module formalizes the physical and variational setup of Newton's minimal resistance problem
in a vertically stratified atmosphere with exponentially decaying density. A body moving upward
along the vertical coordinate encounters fluid particles moving downward with unit velocity
`particleVelocity = (0, 0, -1)` whose effective mass density decays exponentially with altitude as
`ρ(z) = ρ₀ exp(-c z)`, normalized after rescaling to `exp(-z)`. Under elastic frictionless impact
governed by the sine-squared pressure law, a graphical surface `z = u(x)` over a planar domain
`Ω ⊆ ℝ²` experiences total resistance

`E[u] = ∫_{x ∈ Ω} exp(-u(x)) / (1 + ‖∇u(x)‖²)`.

Although the integrand `p ↦ exp(-z) / (1 + ‖p‖²)` is neither convex nor concave in the gradient
variable `p`, smooth critical points of `E` satisfy the second-order quasilinear PDE

`2 (1 + ‖∇u‖²) Δu - 8 D²u(∇u, ∇u) = (1 + ‖∇u‖²) (1 + 3 ‖∇u‖²)`.

Finally, on any open disk `B_R(0) ⊆ ℝ²` (`R > 0`), the unconstrained infimum of `E` over
nonnegative `C¹` profiles on the closed disk `closedBall 0 R` vanishes (witnessed both by the
conical family `u_λ(x) = λ R - λ ‖x‖` and by smooth paraboloid approximations), whereas `E[u] > 0`
for every `u` in that class, so no minimizer exists.

## Main declarations

* `Papers.«arxiv-2605.11641».stratifiedDensity`: exponential atmospheric density law
  `ρ₀ * exp(-c * z)`, together with positivity, strict anti-monotonicity, and rescaled form.
* `Papers.«arxiv-2605.11641».particleVelocity`, `Papers.«arxiv-2605.11641».graphUnitNormal`,
  `Papers.«arxiv-2605.11641».reflectedParticleVelocity`: incident particle velocity, upward unit
  normal to a graph `z = u(x)`, elastic reflection velocity, and sine-squared momentum transfer.
* `Papers.«arxiv-2605.11641».resistanceIntegrand`,
  `Papers.«arxiv-2605.11641».not_convexOn_resistanceIntegrand`,
  `Papers.«arxiv-2605.11641».not_concaveOn_resistanceIntegrand`,
  `Papers.«arxiv-2605.11641».resistanceFunctional`: the resistance integrand, its non-convexity
  and non-concavity in the gradient argument, and the resistance functional `E[u]`.
* `Papers.«arxiv-2605.11641».eulerLagrangeLHS`, `Papers.«arxiv-2605.11641».eulerLagrangeRHS`,
  `Papers.«arxiv-2605.11641».eulerLagrangeResidual`,
  `Papers.«arxiv-2605.11641».IsPlanarEulerLagrangeSol`: the planar Euler–Lagrange operator and
  classical `C²` solution predicate on `Ω`.
* `Papers.«arxiv-2605.11641».hasDerivAt_resistanceFunctional`,
  `Papers.«arxiv-2605.11641».isPlanarEulerLagrangeSol_iff_forall_deriv_zero`: first-variation
  formula and equivalence between `IsPlanarEulerLagrangeSol` and vanishing first variation against
  compactly supported smooth test functions.
* `Papers.«arxiv-2605.11641».admissibleConeClass`, `Papers.«arxiv-2605.11641».radialCone`,
  `Papers.«arxiv-2605.11641».tendsto_resistanceFunctional_radialCone`,
  `Papers.«arxiv-2605.11641».smoothConeApprox`,
  `Papers.«arxiv-2605.11641».sInf_resistanceFunctional_admissibleConeClass`,
  `Papers.«arxiv-2605.11641».not_exists_isMinOn_admissibleConeClass`: vanishing infimum and
  non-existence of a minimizer on `admissibleConeClass R`.

## Source correspondence

* Section 1 ("A variant of Newton's problem") of Rafael López, *The Newton's problem assuming
  non-constant density of the fluid*, `arXiv:2605.11641v1`: atmospheric density law and elastic
  particle collision kinematics, resistance functional `\eqref{eq1}`, planar Euler–Lagrange
  equation `\eqref{q0}`, and unconstrained infimum / conical degeneration on `B_R(0)`.
-/

public section

noncomputable section

namespace Papers.arxiv_2605_11641

open Filter Function InnerProductSpace Laplacian MeasureTheory Metric Set
open scoped ContDiff Gradient RealInnerProductSpace Topology

/-! ### 1. Stratified Fluid Density and Particle Collision Kinematics -/

/-- Exponentially decaying fluid density `ρ(z) = ρ₀ exp(-c z)` at altitude `z` with reference
density `ρ₀` at `z = 0` and inverse scale height `c`. -/
def stratifiedDensity (ρ₀ c z : ℝ) : ℝ :=
  ρ₀ * Real.exp (-c * z)

theorem stratifiedDensity_def (ρ₀ c z : ℝ) :
    stratifiedDensity ρ₀ c z = ρ₀ * Real.exp (-c * z) := by
  rfl

@[simp, grind =]
theorem stratifiedDensity_apply (ρ₀ c z : ℝ) :
    stratifiedDensity ρ₀ c z = ρ₀ * Real.exp (-c * z) := by
  rfl

@[grind =]
theorem stratifiedDensity_zero (ρ₀ c : ℝ) :
    stratifiedDensity ρ₀ c 0 = ρ₀ := by
  simp [stratifiedDensity]

@[grind =]
theorem stratifiedDensity_one_one (z : ℝ) :
    stratifiedDensity 1 1 z = Real.exp (-z) := by
  simp [stratifiedDensity]

/-- For positive sea-level density `ρ₀ > 0`, the stratified fluid density is strictly positive at
every altitude. -/
theorem stratifiedDensity_pos {ρ₀ : ℝ} (hρ₀ : 0 < ρ₀) (c z : ℝ) :
    0 < stratifiedDensity ρ₀ c z :=
  mul_pos hρ₀ (Real.exp_pos _)

/-- For `ρ₀ > 0` and `c > 0`, the stratified fluid density strictly decreases with altitude `z`. -/
theorem strictAnti_stratifiedDensity {ρ₀ c : ℝ} (hρ₀ : 0 < ρ₀) (hc : 0 < c) :
    StrictAnti (stratifiedDensity ρ₀ c) := by
  intro z₁ z₂ hz
  simp only [stratifiedDensity]
  refine mul_lt_mul_of_pos_left (Real.exp_lt_exp.mpr ?_) hρ₀
  nlinarith

/-- Incident downward unit velocity `(0, 0, -1)` of fluid particles in the body frame. -/
def particleVelocity : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 ![0, 0, -1]

theorem particleVelocity_def :
    particleVelocity = WithLp.toLp 2 ![0, 0, -1] := by
  rfl

@[simp, grind =]
theorem particleVelocity_apply_zero : particleVelocity 0 = 0 := by rfl

@[simp, grind =]
theorem particleVelocity_apply_one : particleVelocity 1 = 0 := by rfl

@[simp, grind =]
theorem particleVelocity_apply_two : particleVelocity 2 = -1 := by rfl

/-- The incident particle velocity has unit Euclidean norm. -/
@[simp, grind =]
theorem norm_particleVelocity : ‖particleVelocity‖ = 1 := by
  rw [EuclideanSpace.norm_eq]
  simp [Fin.sum_univ_three, particleVelocity]

/-- Upward unit normal vector `N = (-∇u(x), 1) / √(1 + ‖∇u(x)‖²)` to the graph `z = u(x)` in
`ℝ³`. -/
def graphUnitNormal (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  (1 / Real.sqrt (1 + ‖∇ u x‖ ^ 2)) • WithLp.toLp 2 ![-(∇ u x 0), -(∇ u x 1), 1]

theorem graphUnitNormal_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    graphUnitNormal u x =
      (1 / Real.sqrt (1 + ‖∇ u x‖ ^ 2)) • WithLp.toLp 2 ![-(∇ u x 0), -(∇ u x 1), 1] := by
  rfl

private theorem norm_grad_sq_eq (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖∇ u x‖ ^ 2 = (∇ u x 0) ^ 2 + (∇ u x 1) ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  simp [Fin.sum_univ_two]

/-- The upward graph normal vector `graphUnitNormal u x` has unit Euclidean norm at every point. -/
@[simp, grind =]
theorem norm_graphUnitNormal (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖graphUnitNormal u x‖ = 1 := by
  have hpos : 0 < 1 + ‖∇ u x‖ ^ 2 := by positivity
  have hsqrt : 0 < Real.sqrt (1 + ‖∇ u x‖ ^ 2) := Real.sqrt_pos.mpr hpos
  let w : EuclideanSpace ℝ (Fin 3) := WithLp.toLp 2 ![-(∇ u x 0), -(∇ u x 1), 1]
  have hw : ‖w‖ = Real.sqrt (1 + ‖∇ u x‖ ^ 2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    rw [Fin.sum_univ_three, norm_grad_sq_eq]
    simp [w, Real.norm_eq_abs, sq_abs]
    ring
  change ‖(1 / Real.sqrt (1 + ‖∇ u x‖ ^ 2)) • w‖ = 1
  rw [norm_smul, Real.norm_of_nonneg (by positivity), hw, one_div, inv_mul_cancel₀ hsqrt.ne']

/-- Inner product between the downward particle velocity and the upward graph unit normal:
`⟪particleVelocity, graphUnitNormal u x⟫ = -1 / √(1 + ‖∇u(x)‖²)`. -/
theorem inner_particleVelocity_graphUnitNormal (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪particleVelocity, graphUnitNormal u x⟫ = -1 / Real.sqrt (1 + ‖∇ u x‖ ^ 2) := by
  rw [graphUnitNormal, inner_smul_right, EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_three, particleVelocity, div_eq_mul_inv]

/-- Sine-squared incidence identity: the squared inner product of the incident particle velocity
with the graph unit normal equals `1 / (1 + ‖∇u(x)‖²)`. -/
@[simp, grind =]
theorem inner_particleVelocity_graphUnitNormal_sq (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ⟪particleVelocity, graphUnitNormal u x⟫ ^ 2 = 1 / (1 + ‖∇ u x‖ ^ 2) := by
  have hpos : 0 ≤ 1 + ‖∇ u x‖ ^ 2 := by positivity
  rw [inner_particleVelocity_graphUnitNormal, div_pow, Real.sq_sqrt hpos]
  ring

/-- Reflected particle velocity `v_f = v_i - 2 ⟪v_i, N⟫ N` after an elastic, frictionless collision
with the graph `z = u(x)`. -/
def reflectedParticleVelocity (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  particleVelocity - (2 * ⟪particleVelocity, graphUnitNormal u x⟫) • graphUnitNormal u x

theorem reflectedParticleVelocity_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    reflectedParticleVelocity u x =
      particleVelocity - (2 * ⟪particleVelocity, graphUnitNormal u x⟫) • graphUnitNormal u x := by
  rfl

/-- Elastic collision preserves unit particle speed: `‖reflectedParticleVelocity u x‖ = 1`. -/
@[simp, grind =]
theorem norm_reflectedParticleVelocity (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    ‖reflectedParticleVelocity u x‖ = 1 := by
  have hsq : ‖reflectedParticleVelocity u x‖ ^ 2 = 1 := by
    rw [reflectedParticleVelocity, norm_sub_sq_real, norm_particleVelocity, norm_smul,
      norm_graphUnitNormal, mul_one, Real.norm_eq_abs, sq_abs, real_inner_smul_right]
    ring
  nlinarith [norm_nonneg (reflectedParticleVelocity u x)]

/-- Squared velocity jump in elastic collision with the graph `z = u(x)`. -/
theorem half_exp_mul_norm_reflected_sub_sq (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-u x) * ‖reflectedParticleVelocity u x - particleVelocity‖ ^ 2 / 2 =
      2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) := by
  have hdiff : reflectedParticleVelocity u x - particleVelocity =
      -(2 * ⟪particleVelocity, graphUnitNormal u x⟫) • graphUnitNormal u x := by
    simp [reflectedParticleVelocity]
  have hsq : (-(2 * ⟪particleVelocity, graphUnitNormal u x⟫)) ^ 2 =
      4 * ⟪particleVelocity, graphUnitNormal u x⟫ ^ 2 := by ring
  rw [hdiff, norm_smul, norm_graphUnitNormal, mul_one, Real.norm_eq_abs, sq_abs, hsq,
    inner_particleVelocity_graphUnitNormal_sq]
  ring

/-- Vertical momentum transfer per unit horizontal area under the sine-squared impact law:
`exp(-u(x)) ⟪v_i - v_f, v_i⟫ = 2 exp(-u(x)) / (1 + ‖∇u(x)‖²)`. -/
theorem exp_mul_inner_sub_reflectedParticleVelocity (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    Real.exp (-u x) * ⟪particleVelocity - reflectedParticleVelocity u x, particleVelocity⟫ =
      2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) := by
  have hdiff : particleVelocity - reflectedParticleVelocity u x =
      (2 * ⟪particleVelocity, graphUnitNormal u x⟫) • graphUnitNormal u x := by
    simp [reflectedParticleVelocity]
  rw [hdiff, real_inner_smul_left, real_inner_comm particleVelocity]
  calc Real.exp (-u x) * (2 * ⟪particleVelocity, graphUnitNormal u x⟫ *
        ⟪particleVelocity, graphUnitNormal u x⟫)
      = 2 * Real.exp (-u x) * ⟪particleVelocity, graphUnitNormal u x⟫ ^ 2 := by ring
    _ = 2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) := by
        rw [inner_particleVelocity_graphUnitNormal_sq]
        ring

/-! ### 2. Resistance Functional and Gradient Non-Convexity -/

/-- Pointwise Lagrangian density `(z, p) ↦ exp(-z) / (1 + ‖p‖²)` of the resistance functional in a
stratified fluid. -/
def resistanceIntegrand (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Real.exp (-z) / (1 + ‖p‖ ^ 2)

theorem resistanceIntegrand_def (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    resistanceIntegrand z p = Real.exp (-z) / (1 + ‖p‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem resistanceIntegrand_apply (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    resistanceIntegrand z p = Real.exp (-z) / (1 + ‖p‖ ^ 2) := by
  rfl

/-- The resistance integrand is strictly positive everywhere. -/
theorem resistanceIntegrand_pos (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 < resistanceIntegrand z p := by
  rw [resistanceIntegrand]
  positivity

theorem resistanceIntegrand_nonneg (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ resistanceIntegrand z p :=
  (resistanceIntegrand_pos z p).le

/-- At every altitude `z`, the resistance integrand `p ↦ exp(-z) / (1 + ‖p‖²)` is bounded above by
`exp(-z)`. -/
theorem resistanceIntegrand_le_exp_neg (z : ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    resistanceIntegrand z p ≤ Real.exp (-z) := by
  rw [resistanceIntegrand, div_le_iff₀ (by positivity)]
  nlinarith [Real.exp_pos (-z), sq_nonneg ‖p‖]

/-- For any fixed altitude `z`, the resistance integrand `p ↦ exp(-z) / (1 + ‖p‖²)` is not convex
on `ℝ²` (witnessed along the first coordinate axis between `p = 0` and `p = (1, 0)`). -/
theorem not_convexOn_resistanceIntegrand (z : ℝ) :
    ¬ ConvexOn ℝ univ (resistanceIntegrand z) := by
  intro hconv
  let p₀ : EuclideanSpace ℝ (Fin 2) := 0
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  have hp₁ : ‖p₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, p₁]
  have hmid : ‖(1 / 2 : ℝ) • p₀ + (1 / 2 : ℝ) • p₁‖ ^ 2 = 1 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [p₀, p₁, smul_zero, zero_add, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hineq := hconv.2 (mem_univ p₀) (mem_univ p₁) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
  simp only [resistanceIntegrand, p₀, norm_zero, hmid, hp₁, smul_eq_mul] at hineq
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  norm_num at hineq
  linarith

/-- For any fixed altitude `z`, the resistance integrand `p ↦ exp(-z) / (1 + ‖p‖²)` is not concave
on `ℝ²` (witnessed along the first coordinate axis between `p = (1, 0)` and `p = (2, 0)`). -/
theorem not_concaveOn_resistanceIntegrand (z : ℝ) :
    ¬ ConcaveOn ℝ univ (resistanceIntegrand z) := by
  intro hconc
  let p₁ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let p₂ : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![2, 0]
  have hp₁ : ‖p₁‖ ^ 2 = 1 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_two, p₁]
  have hp₂ : ‖p₂‖ ^ 2 = 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp [p₂]
    norm_num
  have hmid : ‖(1 / 2 : ℝ) • p₁ + (1 / 2 : ℝ) • p₂‖ ^ 2 = 9 / 4 := by
    rw [EuclideanSpace.norm_sq_eq, Fin.sum_univ_two]
    simp only [p₁, p₂, PiLp.add_apply, PiLp.smul_apply, Matrix.cons_val_zero,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, smul_eq_mul, Real.norm_eq_abs, sq_abs]
    ring
  have hineq := hconc.2 (mem_univ p₁) (mem_univ p₂) (by positivity : (0 : ℝ) ≤ 1 / 2)
    (by positivity : (0 : ℝ) ≤ 1 / 2) (by ring)
  simp only [resistanceIntegrand, hp₁, hp₂, hmid, smul_eq_mul] at hineq
  have hexp : 0 < Real.exp (-z) := Real.exp_pos (-z)
  norm_num at hineq
  linarith

/-- Rescaled resistance functional `E[u] = ∫_{x ∈ Ω} exp(-u(x)) / (1 + ‖∇u(x)‖²)` over a planar
domain `Ω ⊆ ℝ²`. -/
def resistanceFunctional (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : ℝ :=
  ∫ x in Ω, resistanceIntegrand (u x) (∇ u x)

theorem resistanceFunctional_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    resistanceFunctional Ω u = ∫ x in Ω, resistanceIntegrand (u x) (∇ u x) := by
  rfl

theorem resistanceFunctional_eq_integral (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    resistanceFunctional Ω u = ∫ x in Ω, Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) := by
  rfl

/-- The resistance functional is nonnegative on every domain `Ω` and profile `u`. -/
theorem resistanceFunctional_nonneg (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    0 ≤ resistanceFunctional Ω u :=
  integral_nonneg fun x ↦ resistanceIntegrand_nonneg (u x) (∇ u x)

/-- On any bounded open domain `Ω` where `u` is continuous and bounded below, the resistance
integrand `(u x, ∇ u x)` is integrable on `Ω`. -/
theorem integrableOn_resistanceIntegrand_of_bddBelow {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ_open : IsOpen Ω)
    (hΩ_bdd : Bornology.IsBounded Ω) (hu : ContinuousOn u Ω) (hbdd : BddBelow (u '' Ω)) :
    IntegrableOn (fun x ↦ resistanceIntegrand (u x) (∇ u x)) Ω volume := by
  obtain ⟨m, hm⟩ := hbdd
  have hμ : volume Ω < ⊤ := hΩ_bdd.measure_lt_top
  have hmeas_u : AEStronglyMeasurable u (volume.restrict Ω) :=
    hu.aestronglyMeasurable hΩ_open.measurableSet
  have hmeas_g : AEStronglyMeasurable (∇ u) (volume.restrict Ω) :=
    (TauCeti.measurable_gradient u).aestronglyMeasurable
  have hmeas : AEStronglyMeasurable (fun x ↦ resistanceIntegrand (u x) (∇ u x))
      (volume.restrict Ω) := by
    have hnum : AEMeasurable (fun x ↦ Real.exp (-u x)) (volume.restrict Ω) :=
      (Real.continuous_exp.comp_aestronglyMeasurable hmeas_u.neg).aemeasurable
    have hden : AEMeasurable (fun x ↦ 1 + ‖∇ u x‖ ^ 2) (volume.restrict Ω) :=
      (aestronglyMeasurable_const.add (hmeas_g.norm.pow 2)).aemeasurable
    exact (hnum.div hden).aestronglyMeasurable
  refine Integrable.mono' (integrableOn_const (C := Real.exp (-m)) hμ.ne) hmeas ?_
  rw [ae_restrict_iff' hΩ_open.measurableSet]
  refine ae_of_all _ fun x hx ↦ ?_
  rw [Real.norm_of_nonneg (resistanceIntegrand_nonneg _ _)]
  calc resistanceIntegrand (u x) (∇ u x)
      ≤ Real.exp (-u x) := resistanceIntegrand_le_exp_neg _ _
    _ ≤ Real.exp (-m) := Real.exp_le_exp.mpr (neg_le_neg (hm ⟨x, hx, rfl⟩))

/-! ### 3. Planar Euler–Lagrange Equation and First-Variation Equivalence -/

/-- Left-hand side `2 (1 + ‖∇u(x)‖²) Δu(x) - 8 D²u(x)(∇u(x), ∇u(x))` of the planar Euler–Lagrange
equation for stratified-fluid minimal resistance. -/
def eulerLagrangeLHS (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  2 * (1 + ‖∇ u x‖ ^ 2) * Δ u x - 8 * bilinearIteratedFDerivTwo ℝ u x (∇ u x) (∇ u x)

theorem eulerLagrangeLHS_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerLagrangeLHS u x =
      2 * (1 + ‖∇ u x‖ ^ 2) * Δ u x - 8 * bilinearIteratedFDerivTwo ℝ u x (∇ u x) (∇ u x) := by
  rfl

/-- Right-hand side `(1 + ‖∇u(x)‖²) (1 + 3 ‖∇u(x)‖²)` of the planar Euler–Lagrange equation for
stratified-fluid minimal resistance. -/
def eulerLagrangeRHS (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 + ‖∇ u x‖ ^ 2) * (1 + 3 * ‖∇ u x‖ ^ 2)

theorem eulerLagrangeRHS_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerLagrangeRHS u x = (1 + ‖∇ u x‖ ^ 2) * (1 + 3 * ‖∇ u x‖ ^ 2) := by
  rfl

/-- Pointwise residual `eulerLagrangeLHS u x - eulerLagrangeRHS u x` of the planar Euler–Lagrange
equation. -/
def eulerLagrangeResidual (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  eulerLagrangeLHS u x - eulerLagrangeRHS u x

theorem eulerLagrangeResidual_def (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    eulerLagrangeResidual u x = eulerLagrangeLHS u x - eulerLagrangeRHS u x := by
  rfl

/-- A profile `u : ℝ² → ℝ` is a classical planar Euler–Lagrange solution on `Ω` if it is `C²` on
`Ω` and satisfies `eulerLagrangeLHS u x = eulerLagrangeRHS u x` at every `x ∈ Ω`. -/
def IsPlanarEulerLagrangeSol (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) : Prop :=
  ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, eulerLagrangeLHS u x = eulerLagrangeRHS u x

theorem isPlanarEulerLagrangeSol_def (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPlanarEulerLagrangeSol Ω u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, eulerLagrangeLHS u x = eulerLagrangeRHS u x := by
  rfl

@[simp, grind =]
theorem isPlanarEulerLagrangeSol_iff (Ω : Set (EuclideanSpace ℝ (Fin 2)))
    (u : EuclideanSpace ℝ (Fin 2) → ℝ) :
    IsPlanarEulerLagrangeSol Ω u ↔
      ContDiffOn ℝ 2 u Ω ∧ ∀ x ∈ Ω, eulerLagrangeLHS u x = eulerLagrangeRHS u x := by
  rfl

/-- Adding an arbitrary vertical translation constant `c` preserves classical solutions of the
planar Euler–Lagrange equation. -/
theorem IsPlanarEulerLagrangeSol.add_const {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : IsOpen Ω)
    (hu : IsPlanarEulerLagrangeSol Ω u) (c : ℝ) :
    IsPlanarEulerLagrangeSol Ω (fun x ↦ u x + c) := by
  refine ⟨hu.1.add contDiffOn_const, fun x hx ↦ ?_⟩
  have hu_at : ContDiffAt ℝ 2 u x := hu.1.contDiffAt (hΩ.mem_nhds hx)
  have hu_diff : DifferentiableAt ℝ u x := hu_at.differentiableAt (by norm_num)
  have hgrad : ∇ (fun y ↦ u y + c) x = ∇ u x := by
    change ∇ (u + fun _ ↦ c) x = ∇ u x
    rw [TauCeti.gradient_add hu_diff (differentiableAt_const c), gradient_fun_const, add_zero]
  have hlap : Δ (fun y ↦ u y + c) x = Δ u x := by
    have hfun : (fun y ↦ u y + c) = u + fun _ ↦ c := rfl
    rw [hfun, hu_at.laplacian_add contDiffAt_const, InnerProductSpace.laplacian_const,
      Pi.zero_apply, add_zero]
  have hbilin : ∀ v w, bilinearIteratedFDerivTwo ℝ (fun y ↦ u y + c) x v w =
      bilinearIteratedFDerivTwo ℝ u x v w := by
    intro v w
    change bilinearIteratedFDerivTwo ℝ (u + fun _ ↦ c) x v w = _
    rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv, bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_add_apply hu_at contDiffAt_const,
      iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
    simp
  simp only [eulerLagrangeLHS, eulerLagrangeRHS, hgrad, hlap, hbilin]
  exact hu.2 x hx

/-- No constant function solves the stratified-fluid Euler–Lagrange equation on a nonempty open
domain `Ω` (contrasting with the homogeneous Newton problem). -/
theorem not_isPlanarEulerLagrangeSol_const {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    (hΩ_ne : Ω.Nonempty) (c : ℝ) :
    ¬ IsPlanarEulerLagrangeSol Ω (fun _ ↦ c) := by
  intro hsol
  obtain ⟨x₀, hx₀⟩ := hΩ_ne
  have h := hsol.2 x₀ hx₀
  have hbilin : bilinearIteratedFDerivTwo ℝ (fun _ : EuclideanSpace ℝ (Fin 2) ↦ c) x₀ 0 0 = 0 := by
    rw [bilinearIteratedFDerivTwo_eq_iteratedFDeriv,
      iteratedFDeriv_const_of_ne (by decide : (2 : ℕ) ≠ 0)]
    simp
  simp only [eulerLagrangeLHS, eulerLagrangeRHS, gradient_fun_const, norm_zero,
    InnerProductSpace.laplacian_const, Pi.zero_apply, hbilin] at h
  norm_num at h

private def fluxWeight (u : EuclideanSpace ℝ (Fin 2) → ℝ)
    (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  -2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 2

private theorem hasFDerivAt_fluxWeight {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    HasFDerivAt (fluxWeight u)
      ((2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 2) • fderiv ℝ u x +
        (8 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3) •
          ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x))) x := by
  have hu1 : DifferentiableAt ℝ u x := hu.differentiableAt (by norm_num)
  have hg1 : DifferentiableAt ℝ (∇ u) x :=
    (hu.gradient_right (m := 1) le_rfl).differentiableAt one_ne_zero
  have hnum : HasFDerivAt (fun y ↦ -2 * Real.exp (-u y))
      ((2 * Real.exp (-u x)) • fderiv ℝ u x) x := by
    have hexp : HasFDerivAt (fun y ↦ Real.exp (-u y))
        ((-Real.exp (-u x)) • fderiv ℝ u x) x := by
      refine (Real.hasDerivAt_exp (-u x)).comp_hasFDerivAt x hu1.hasFDerivAt.neg |>.congr_fderiv ?_
      ext v
      simp
    refine (hexp.const_mul (-2)).congr_fderiv ?_
    ext v
    simp only [smul_apply, smul_eq_mul]
    ring
  have hden1 : HasFDerivAt (fun y ↦ 1 + ‖∇ u y‖ ^ 2)
      (2 • (innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x)) x := by
    simpa using (hg1.hasFDerivAt.norm_sq).const_add 1
  have hpos1 : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  have hinv2 : HasDerivAt (fun s : ℝ ↦ (s ^ 2)⁻¹) (-2 * (1 + ‖∇ u x‖ ^ 2) / (1 + ‖∇ u x‖ ^ 2) ^ 4)
      (1 + ‖∇ u x‖ ^ 2) := by
    have hp : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * (1 + ‖∇ u x‖ ^ 2)) (1 + ‖∇ u x‖ ^ 2) := by
      simpa using hasDerivAt_pow 2 (1 + ‖∇ u x‖ ^ 2)
    refine (hp.inv (pow_ne_zero 2 hpos1)).congr_deriv ?_
    ring
  have hrec : HasFDerivAt (fun y ↦ ((1 + ‖∇ u y‖ ^ 2) ^ 2)⁻¹)
      ((-4 / (1 + ‖∇ u x‖ ^ 2) ^ 3) • ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x))) x := by
    refine (hinv2.comp_hasFDerivAt x hden1).congr_fderiv ?_
    ext v
    simp [smul_eq_mul]
    field_simp [hpos1]
    ring
  have hmul : HasFDerivAt (fun y ↦ (-2 * Real.exp (-u y)) * ((1 + ‖∇ u y‖ ^ 2) ^ 2)⁻¹)
      ((2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 2) • fderiv ℝ u x +
        (8 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3) •
          ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x))) x := by
    refine (hnum.mul hrec).congr_fderiv ?_
    ext v
    simp only [add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
      smul_eq_mul]
    field_simp [hpos1]
    ring
  exact hmul.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ div_eq_mul_inv _ _)

/-- Pointwise divergence identity relating the flux field
`-2 exp(-u) / (1 + ‖∇u‖²)² • ∇u` to `eulerLagrangeResidual u x`. -/
private theorem divergence_flux_identity {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    {x : EuclideanSpace ℝ (Fin 2)} (hu : ContDiffAt ℝ 2 u x) :
    (∑ i : Fin 2, fderiv ℝ (fun y ↦ fluxWeight u y *
        fderiv ℝ u y (EuclideanSpace.basisFun (Fin 2) ℝ i)) x
          (EuclideanSpace.basisFun (Fin 2) ℝ i))
      + Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) =
    -(Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x) := by
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  have hw := hasFDerivAt_fluxWeight hu
  have hterm : ∀ i : Fin 2,
      fderiv ℝ (fun y ↦ fluxWeight u y * fderiv ℝ u y (b i)) x (b i) =
        fderiv ℝ (fluxWeight u) x (b i) * fderiv ℝ u x (b i) +
          fluxWeight u x * fderiv ℝ (fderiv ℝ u) x (b i) (b i) := by
    intro i
    have hi : HasFDerivAt (fun y ↦ fderiv ℝ u y (b i))
        ((fderiv ℝ (fderiv ℝ u) x).flip (b i)) x :=
      hu.hasFDerivAt_fderiv_apply le_rfl (b i)
    have hprod : fderiv ℝ (fun y ↦ fluxWeight u y * fderiv ℝ u y (b i)) x =
        fluxWeight u x • (fderiv ℝ (fderiv ℝ u) x).flip (b i) +
          fderiv ℝ u x (b i) • fderiv ℝ (fluxWeight u) x := by
      have hm := (hw.mul hi).fderiv
      rw [← hw.fderiv] at hm
      exact hm
    have happ := congrArg (fun L : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ ↦ L (b i)) hprod
    simp only [add_apply, smul_apply, ContinuousLinearMap.flip_apply, smul_eq_mul] at happ
    linarith
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← Finset.mul_sum]
  have hlap : ∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) x (b i) (b i) = Δ u x := by
    rw [congrFun (InnerProductSpace.laplacian_eq_iteratedFDeriv_orthonormalBasis u b) x]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [iteratedFDeriv_two_apply]
  have hgrad_sum : ∑ i : Fin 2, fderiv ℝ u x (b i) * fderiv ℝ u x (b i) = ‖∇ u x‖ ^ 2 := by
    have h1 : ∀ i : Fin 2, fderiv ℝ u x (b i) = ⟪∇ u x, b i⟫ := fun i ↦
      (inner_gradient_left (𝕜 := ℝ) (f := u) (x := x) (y := b i)).symm
    simp_rw [h1, ← sq]
    exact b.sum_sq_inner_left (∇ u x)
  have hhess_sum : ∑ i : Fin 2,
      ⟪∇ u x, fderiv ℝ (∇ u) x (b i)⟫ * fderiv ℝ u x (b i) =
        bilinearIteratedFDerivTwo ℝ u x (∇ u x) (∇ u x) := by
    have h1 : ∀ i : Fin 2,
        ⟪∇ u x, fderiv ℝ (∇ u) x (b i)⟫ = fderiv ℝ (fderiv ℝ u) x (b i) (∇ u x) := by
      intro i
      rw [real_inner_comm]
      have hdual : (toDual ℝ (EuclideanSpace ℝ (Fin 2))) (fderiv ℝ (∇ u) x (b i)) =
          fderiv ℝ (fderiv ℝ u) x (b i) := by
        let e := (toDual ℝ (EuclideanSpace ℝ (Fin 2))).toContinuousLinearEquiv
        have hcomp : fderiv ℝ u = e ∘ (∇ u) := toDual_comp_gradient.symm
        rw [hcomp, e.comp_fderiv]
        rfl
      have happ := congrArg (fun L : StrongDual ℝ (EuclideanSpace ℝ (Fin 2)) ↦ L (∇ u x)) hdual
      simpa only [toDual_apply_apply] using happ
    have h2 : ∀ i : Fin 2, fderiv ℝ u x (b i) = b.repr (∇ u x) i := by
      intro i
      rw [← inner_gradient_left (𝕜 := ℝ), real_inner_comm, OrthonormalBasis.repr_apply_apply]
    simp_rw [h1, h2]
    have hsymm_u : ∀ v w, fderiv ℝ (fderiv ℝ u) x v w = fderiv ℝ (fderiv ℝ u) x w v :=
      fun v w ↦ (hu.isSymmSndFDerivAt (by simp)).eq v w
    simp_rw [hsymm_u _ (∇ u x)]
    have hlin : ∑ i : Fin 2, fderiv ℝ (fderiv ℝ u) x (∇ u x) (b i) * b.repr (∇ u x) i =
        fderiv ℝ (fderiv ℝ u) x (∇ u x) (∑ i : Fin 2, b.repr (∇ u x) i • b i) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [map_smul, smul_eq_mul, mul_comm]
    rw [hlin, b.sum_repr]
    rfl
  have hwf : fderiv ℝ (fluxWeight u) x =
      (2 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 2) • fderiv ℝ u x +
        (8 * Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3) •
          ((innerSL ℝ (∇ u x)).comp (fderiv ℝ (∇ u) x)) := hw.fderiv
  simp_rw [hwf, add_apply, smul_apply, ContinuousLinearMap.comp_apply, innerSL_apply_apply,
    smul_eq_mul, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum,
    hgrad_sum, hhess_sum, hlap]
  simp only [fluxWeight, eulerLagrangeResidual, eulerLagrangeLHS, eulerLagrangeRHS]
  have hpos1 : 1 + ‖∇ u x‖ ^ 2 ≠ 0 := by positivity
  field_simp [hpos1]
  ring

/-- Continuity of `eulerLagrangeResidual u` on an open set where `u` is `C²`. -/
theorem continuousOn_eulerLagrangeResidual {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω) :
    ContinuousOn (eulerLagrangeResidual u) Ω := by
  have hu1 : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hgrad : ContinuousOn (∇ u) Ω :=
    (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn hu1.continuousOn
  have hnorm_sq : ContinuousOn (fun x ↦ ‖∇ u x‖ ^ 2) Ω :=
    (continuous_norm.pow 2).comp_continuousOn hgrad
  have hlap : ContinuousOn (Δ u) Ω := hu.continuousOn_laplacian hΩ
  have hhess : ContinuousOn (fderiv ℝ (fderiv ℝ u)) Ω :=
    hu1.continuousOn_fderiv_of_isOpen hΩ le_rfl
  have hbilin : ContinuousOn (fun x ↦ bilinearIteratedFDerivTwo ℝ u x (∇ u x) (∇ u x)) Ω := by
    have h1 : ContinuousOn (fun x ↦ fderiv ℝ (fderiv ℝ u) x (∇ u x)) Ω :=
      ContinuousOn.clm_apply hhess hgrad
    exact ContinuousOn.clm_apply h1 hgrad
  have hlhs : ContinuousOn (eulerLagrangeLHS u) Ω :=
    ((continuousOn_const.mul (continuousOn_const.add hnorm_sq)).mul hlap).sub
      (continuousOn_const.mul hbilin)
  have hrhs : ContinuousOn (eulerLagrangeRHS u) Ω :=
    (continuousOn_const.add hnorm_sq).mul
      (continuousOn_const.add (continuousOn_const.mul hnorm_sq))
  exact hlhs.sub hrhs

/-- Pointwise `t`-derivative of `t ↦ resistanceIntegrand (z + t * w) (p + t • q)`. -/
private theorem hasDerivAt_resistanceIntegrand_line (z w : ℝ)
    (p q : EuclideanSpace ℝ (Fin 2)) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ resistanceIntegrand (z + s * w) (p + s • q))
      (-Real.exp (-(z + t * w)) * w / (1 + ‖p + t • q‖ ^ 2) -
        2 * Real.exp (-(z + t * w)) * ⟪p + t • q, q⟫ / (1 + ‖p + t • q‖ ^ 2) ^ 2) t := by
  have hnum : HasDerivAt (fun s : ℝ ↦ Real.exp (-(z + s * w)))
      (-Real.exp (-(z + t * w)) * w) t := by
    have hlin : HasDerivAt (fun s : ℝ ↦ -(z + s * w)) (-w) t := by
      have h1 : HasDerivAt (fun s : ℝ ↦ z + s * w) w t := by
        simpa using ((hasDerivAt_id t).mul_const w).const_add z
      exact h1.neg
    refine ((Real.hasDerivAt_exp (-(z + t * w))).comp t hlin).congr_deriv ?_
    ring
  have hvec : HasDerivAt (fun s : ℝ ↦ p + s • q) q t := by
    simpa using ((hasDerivAt_id t).smul_const q).const_add p
  have hden : HasDerivAt (fun s : ℝ ↦ 1 + ‖p + s • q‖ ^ 2) (2 * ⟪p + t • q, q⟫) t := by
    simpa using (hvec.norm_sq).const_add 1
  have hpos : 1 + ‖p + t • q‖ ^ 2 ≠ 0 := by positivity
  refine (hnum.div hden hpos).congr_deriv ?_
  field_simp [hpos]

/-- **First Variation Formula** for the resistance functional `E[u]` on an open planar domain `Ω`:
for `u ∈ C²(Ω)` with `resistanceIntegrand (u x) (∇ u x)` integrable on `Ω` and any compactly
supported `C¹` variation `φ` with `tsupport φ ⊆ Ω`, the directional derivative of
`t ↦ E[u + t • φ]` at `t = 0` exists and equals
`∫_{x ∈ Ω} exp(-u(x)) / (1 + ‖∇u(x)‖²)³ * eulerLagrangeResidual u x * φ(x)`. -/
theorem hasDerivAt_resistanceFunctional {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u φ : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hint : IntegrableOn (fun x ↦ resistanceIntegrand (u x) (∇ u x)) Ω volume)
    (hφ : ContDiff ℝ 1 φ) (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    HasDerivAt (fun t : ℝ ↦ resistanceFunctional Ω (u + t • φ))
      (∫ x in Ω, Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
        eulerLagrangeResidual u x * φ x) 0 := by
  set K := tsupport φ
  have hK_meas : MeasurableSet K := (isClosed_tsupport φ).measurableSet
  have hK_vol : volume K ≠ ⊤ := hsupp.measure_lt_top.ne
  have hu1_Ω : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
  have hu_c : ContinuousOn u K := hu.continuousOn.mono hsub
  have hgu_c : ContinuousOn (∇ u) K :=
    ((toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn
      hu1_Ω.continuousOn).mono hsub
  have hφ_c : ContinuousOn φ K := hφ.continuous.continuousOn
  have hgφ_c : ContinuousOn (∇ φ) K := (hφ.continuous_gradient one_ne_zero).continuousOn
  -- Step 1: Split `Ω` into `K = tsupport φ` and `Ω \ K`.
  have hsplit : ∀ t : ℝ, resistanceFunctional Ω (u + t • φ) =
      (∫ x in K, resistanceIntegrand (u x + t * φ x) (∇ u x + t • ∇ φ x)) +
        ∫ x in Ω \ K, resistanceIntegrand (u x) (∇ u x) := by
    intro t
    have hgrad_t : ∀ x ∈ Ω, ∇ (u + t • φ) x = ∇ u x + t • ∇ φ x := by
      intro x hx
      have hu_diff : DifferentiableAt ℝ u x :=
        (hu.differentiableOn (by norm_num) x hx).differentiableAt (hΩ.mem_nhds hx)
      have hφ_diff : DifferentiableAt ℝ φ x := hφ.differentiable one_ne_zero x
      rw [TauCeti.gradient_add hu_diff (hφ_diff.const_smul t), TauCeti.gradient_const_smul]
      simp
    have hcont_K : ContinuousOn (fun x ↦ resistanceIntegrand (u x + t * φ x)
        (∇ u x + t • ∇ φ x)) K := by
      have hnum : ContinuousOn (fun x ↦ Real.exp (-(u x + t * φ x))) K :=
        Real.continuous_exp.comp_continuousOn (hu_c.add (continuousOn_const.mul hφ_c)).neg
      have hden : ContinuousOn (fun x ↦ 1 + ‖∇ u x + t • ∇ φ x‖ ^ 2) K :=
        continuousOn_const.add
          ((continuous_norm.pow 2).comp_continuousOn (hgu_c.add (hgφ_c.const_smul t)))
      exact hnum.div hden fun _ _ ↦ by positivity
    have hint_K : IntegrableOn (fun x ↦ resistanceIntegrand ((u + t • φ) x) (∇ (u + t • φ) x))
        K volume :=
      (hcont_K.integrableOn_compact hsupp).congr_fun
        (fun x hx ↦ by simp [hgrad_t x (hsub hx)]) hK_meas
    have heq_diff : EqOn (fun x ↦ resistanceIntegrand ((u + t • φ) x) (∇ (u + t • φ) x))
        (fun x ↦ resistanceIntegrand (u x) (∇ u x)) (Ω \ K) := by
      intro x ⟨hxΩ, hxK⟩
      simp [hgrad_t x hxΩ, image_eq_zero_of_notMem_tsupport hxK,
        TauCeti.gradient_of_notMem_tsupport hxK]
    have hint_diff : IntegrableOn (fun x ↦ resistanceIntegrand ((u + t • φ) x) (∇ (u + t • φ) x))
        (Ω \ K) volume :=
      (hint.mono_set sdiff_subset).congr_fun heq_diff.symm (hΩ.measurableSet.diff hK_meas)
    have hunion : Ω = K ∪ (Ω \ K) := (union_sdiff_cancel hsub).symm
    have hIntUnion := setIntegral_union (μ := volume) disjoint_sdiff_self_right
      (hΩ.measurableSet.diff hK_meas) hint_K hint_diff
    rw [← hunion] at hIntUnion
    rw [resistanceFunctional_def, hIntUnion]
    congr 1
    · exact setIntegral_congr_fun hK_meas fun x hx ↦ by simp [hgrad_t x (hsub hx)]
    · exact setIntegral_congr_fun (hΩ.measurableSet.diff hK_meas) heq_diff
  -- Step 2: Differentiate under the integral sign on the compact set `K`.
  let F : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ resistanceIntegrand (u x + t * φ x) (∇ u x + t • ∇ φ x)
  let F' : ℝ → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun t x ↦ -Real.exp (-(u x + t * φ x)) * φ x / (1 + ‖∇ u x + t • ∇ φ x‖ ^ 2) -
      2 * Real.exp (-(u x + t * φ x)) * ⟪∇ u x + t • ∇ φ x, ∇ φ x⟫ /
        (1 + ‖∇ u x + t • ∇ φ x‖ ^ 2) ^ 2
  have hF_cont : ∀ t : ℝ, ContinuousOn (F t) K := fun t ↦ by
    have hnum : ContinuousOn (fun x ↦ Real.exp (-(u x + t * φ x))) K :=
      Real.continuous_exp.comp_continuousOn (hu_c.add (continuousOn_const.mul hφ_c)).neg
    have hden : ContinuousOn (fun x ↦ 1 + ‖∇ u x + t • ∇ φ x‖ ^ 2) K :=
      continuousOn_const.add
        ((continuous_norm.pow 2).comp_continuousOn (hgu_c.add (hgφ_c.const_smul t)))
    exact hnum.div hden fun _ _ ↦ by positivity
  have hF'0_cont : ContinuousOn (F' 0) K := by
    have hnum1 : ContinuousOn (fun x ↦ -Real.exp (-(u x + 0 * φ x)) * φ x) K :=
      (Real.continuous_exp.comp_continuousOn (hu_c.add (continuousOn_const.mul hφ_c)).neg).neg.mul
        hφ_c
    have hden1 : ContinuousOn (fun x ↦ 1 + ‖∇ u x + (0 : ℝ) • ∇ φ x‖ ^ 2) K :=
      continuousOn_const.add
        ((continuous_norm.pow 2).comp_continuousOn (hgu_c.add (hgφ_c.const_smul (0 : ℝ))))
    have hnum2 : ContinuousOn
        (fun x ↦ 2 * Real.exp (-(u x + 0 * φ x)) * ⟪∇ u x + (0 : ℝ) • ∇ φ x, ∇ φ x⟫) K :=
      (continuousOn_const.mul
        (Real.continuous_exp.comp_continuousOn (hu_c.add (continuousOn_const.mul hφ_c)).neg)).mul
        ((hgu_c.add (hgφ_c.const_smul (0 : ℝ))).inner hgφ_c)
    exact (hnum1.div hden1 fun _ _ ↦ by positivity).sub
      (hnum2.div (hden1.pow 2) fun _ _ ↦ by positivity)
  -- Uniform derivative bound on `[-1, 1] × K`.
  have hbound_cpt : ∃ B : ℝ, ∀ t ∈ ball (0 : ℝ) 1, ∀ x ∈ K, ‖F' t x‖ ≤ B := by
    have hcompact_prod : IsCompact (closedBall (0 : ℝ) 1 ×ˢ K) :=
      (isCompact_closedBall (0 : ℝ) 1).prod hsupp
    have hcont_prod : ContinuousOn (Function.uncurry F') (closedBall (0 : ℝ) 1 ×ˢ K) := by
      have ht_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ p.1)
          (closedBall 0 1 ×ˢ K) := continuous_fst.continuousOn
      have hu_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ u p.2)
          (closedBall 0 1 ×ˢ K) := hu_c.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
      have hφ_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ φ p.2)
          (closedBall 0 1 ×ˢ K) := hφ_c.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
      have hgu_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∇ u p.2)
          (closedBall 0 1 ×ˢ K) := hgu_c.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
      have hgφ_p : ContinuousOn (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∇ φ p.2)
          (closedBall 0 1 ×ˢ K) := hgφ_c.comp continuous_snd.continuousOn fun _ hp ↦ hp.2
      have hexp_p : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(u p.2 + p.1 * φ p.2)))
          (closedBall 0 1 ×ˢ K) :=
        Real.continuous_exp.comp_continuousOn (hu_p.add (ht_p.mul hφ_p)).neg
      have hvec_p : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ ∇ u p.2 + p.1 • ∇ φ p.2)
          (closedBall 0 1 ×ˢ K) := hgu_p.add (ht_p.smul hgφ_p)
      have hden_p : ContinuousOn
          (fun p : ℝ × EuclideanSpace ℝ (Fin 2) ↦ 1 + ‖∇ u p.2 + p.1 • ∇ φ p.2‖ ^ 2)
          (closedBall 0 1 ×ˢ K) :=
        continuousOn_const.add ((continuous_norm.pow 2).comp_continuousOn hvec_p)
      exact ((hexp_p.neg.mul hφ_p).div hden_p fun _ _ ↦ by positivity).sub
        (((continuousOn_const.mul hexp_p).mul (hvec_p.inner hgφ_p)).div
          (hden_p.pow 2) fun _ _ ↦ by positivity)
    obtain ⟨B, hB⟩ := hcompact_prod.bddAbove_image (continuous_norm.comp_continuousOn hcont_prod)
    exact ⟨B, fun t ht x hx ↦ hB ⟨(t, x), ⟨ball_subset_closedBall ht, hx⟩, rfl⟩⟩
  obtain ⟨B, hB⟩ := hbound_cpt
  have hderiv_K : HasDerivAt (fun t : ℝ ↦ ∫ x in K, F t x) (∫ x in K, F' 0 x) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (s := ball 0 1)
      (bound := fun _ ↦ B) (ball_mem_nhds 0 zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_).2
    · exact Eventually.of_forall fun t ↦ (hF_cont t).aestronglyMeasurable hK_meas
    · exact (hF_cont 0).integrableOn_compact hsupp
    · exact hF'0_cont.aestronglyMeasurable hK_meas
    · rw [ae_restrict_iff' hK_meas]
      exact ae_of_all _ fun x hx t ht ↦ hB t ht x hx
    · exact integrableOn_const hK_vol
    · rw [ae_restrict_iff' hK_meas]
      exact ae_of_all _ fun x _ t _ ↦ hasDerivAt_resistanceIntegrand_line (u x) (φ x) (∇ u x)
        (∇ φ x) t
  -- Step 3: Integrate by parts on `ℝ²` using a smooth cutoff equal to `1` near `K`.
  obtain ⟨χ, hχ, -, hχ1, hχc, hχs⟩ := hsupp.exists_contDiff_cutoff_eventuallyEq_one hΩ hsub
  set b := EuclideanSpace.basisFun (Fin 2) ℝ
  let V : Fin 2 → EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun i x ↦ χ x * (fluxWeight u x * fderiv ℝ u x (b i))
  have hV_c1 : ∀ i : Fin 2, ContDiff ℝ 1 (V i) := by
    intro i
    have hfw : ContDiffOn ℝ 1 (fluxWeight u) Ω := by
      have hnum : ContDiffOn ℝ 1 (fun x ↦ -2 * Real.exp (-u x)) Ω :=
        contDiffOn_const.mul (Real.contDiff_exp.comp_contDiffOn (hu.of_le (by norm_num)).neg)
      have hgu : ContDiffOn ℝ 1 (∇ u) Ω :=
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.contDiff.comp_contDiffOn hu1_Ω
      have hden : ContDiffOn ℝ 1 (fun x ↦ (1 + ‖∇ u x‖ ^ 2) ^ 2) Ω :=
        (contDiffOn_const.add (hgu.norm_sq ℝ)).pow 2
      exact hnum.div hden fun _ _ ↦ by positivity
    have hdu : ContDiffOn ℝ 1 (fun x ↦ fderiv ℝ u x (b i)) Ω :=
      hu1_Ω.clm_apply contDiffOn_const
    simpa only [V, smul_eq_mul] using
      (hfw.mul hdu).contDiff_smul_of_tsupport_subset hΩ (hχ.of_le (by simp)).contDiffOn hχs
  have hV_supp : ∀ i : Fin 2, HasCompactSupport (V i) :=
    fun _ ↦ hχc.mul_right
  have hibp_i : ∀ i : Fin 2,
      ∫ x, V i x * fderiv ℝ φ x (b i) = -∫ x, fderiv ℝ (V i) x (b i) * φ x := by
    intro i
    have h1 : Integrable (fun x ↦ fderiv ℝ (V i) x (b i) * φ x) volume :=
      (((hV_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
        hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    have h2 : Integrable (fun x ↦ V i x * fderiv ℝ φ x (b i)) volume :=
      ((hV_c1 i).continuous.mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const))
        |>.integrable_of_hasCompactSupport (hV_supp i).mul_right
    have h3 : Integrable (fun x ↦ V i x * φ x) volume :=
      ((hV_c1 i).continuous.mul hφ.continuous).integrable_of_hasCompactSupport hsupp.mul_left
    exact integral_mul_fderiv_eq_neg_fderiv_mul_of_integrable h1 h2 h3
      (fun x _ ↦ (hV_c1 i).differentiable one_ne_zero x)
      (fun x _ ↦ hφ.differentiable one_ne_zero x)
  have hV_eq_K : ∀ i : Fin 2, ∀ x ∈ K,
      V i x = fluxWeight u x * fderiv ℝ u x (b i) ∧
        fderiv ℝ (V i) x (b i) =
          fderiv ℝ (fun y ↦ fluxWeight u y * fderiv ℝ u y (b i)) x (b i) := by
    intro i x hx
    have hev : V i =ᶠ[𝓝 x] fun y ↦ fluxWeight u y * fderiv ℝ u y (b i) := by
      filter_upwards [hχ1 x hx] with y hy
      simp [V, hy]
    exact ⟨hev.eq_of_nhds, by rw [hev.fderiv_eq]⟩
  have hF'0_eq : ∫ x in K, F' 0 x =
      ∫ x in Ω, Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x * φ x := by
    have hF'0_simp : ∀ x ∈ K, F' 0 x =
        -(Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2)) * φ x +
          ∑ i : Fin 2, V i x * fderiv ℝ φ x (b i) := by
      intro x hx
      have hinner_b : ⟪∇ u x, ∇ φ x⟫ = ∑ i : Fin 2, fderiv ℝ u x (b i) * fderiv ℝ φ x (b i) := by
        have h1 : ∀ i : Fin 2, fderiv ℝ u x (b i) = ⟪∇ u x, b i⟫ := fun i ↦
          (inner_gradient_left (𝕜 := ℝ) (f := u) (x := x) (y := b i)).symm
        have h2 : ∀ i : Fin 2, fderiv ℝ φ x (b i) = ⟪b i, ∇ φ x⟫ := fun i ↦ by
          rw [real_inner_comm, inner_gradient_left]
        simp_rw [h1, h2]
        exact (b.sum_inner_mul_inner (∇ u x) (∇ φ x)).symm
      simp only [F', zero_mul, add_zero, zero_smul, hinner_b, Finset.mul_sum]
      have hV0 : ∀ i : Fin 2, V i x = fluxWeight u x * fderiv ℝ u x (b i) :=
        fun i ↦ (hV_eq_K i x hx).1
      simp_rw [hV0, fluxWeight]
      simp only [Fin.sum_univ_two]
      ring
    rw [setIntegral_congr_fun hK_meas hF'0_simp]
    have hint1 : IntegrableOn (fun x ↦ -(Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2)) * φ x) K volume := by
      have hden_pos : ∀ x ∈ K, 1 + ‖∇ u x‖ ^ 2 ≠ 0 := fun x _ ↦ by positivity
      exact (((Real.continuous_exp.comp_continuousOn hu_c.neg).div
        (continuousOn_const.add ((continuous_norm.pow 2).comp_continuousOn hgu_c))
        hden_pos).neg.mul hφ_c).integrableOn_compact hsupp
    have hint2 : ∀ i : Fin 2, IntegrableOn (fun x ↦ V i x * fderiv ℝ φ x (b i)) K volume :=
      fun i ↦ (((hV_c1 i).continuous.mul
        ((hφ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).continuousOn)
        |>.integrableOn_compact hsupp
    rw [integral_add hint1 (integrable_finsetSum _ fun i _ ↦ hint2 i),
      integral_finsetSum _ fun i _ ↦ hint2 i]
    have hglob_i : ∀ i : Fin 2,
        (∫ x in K, V i x * fderiv ℝ φ x (b i)) = -∫ x in K, fderiv ℝ (V i) x (b i) * φ x := by
      intro i
      have hL : (∫ x in K, V i x * fderiv ℝ φ x (b i)) = ∫ x, V i x * fderiv ℝ φ x (b i) := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ ?_
        simp [fderiv_of_notMem_tsupport ℝ hxK]
      have hR : (∫ x in K, fderiv ℝ (V i) x (b i) * φ x) = ∫ x, fderiv ℝ (V i) x (b i) * φ x := by
        refine setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxK ↦ ?_
        simp [image_eq_zero_of_notMem_tsupport hxK]
      rw [hL, hR, hibp_i i]
    simp_rw [hglob_i]
    rw [Finset.sum_neg_distrib, ← sub_eq_add_neg]
    have hint3 : ∀ i : Fin 2, IntegrableOn (fun x ↦ fderiv ℝ (V i) x (b i) * φ x) K volume :=
      fun i ↦ ((((hV_c1 i).continuous_fderiv one_ne_zero).clm_apply continuous_const |>.mul
        hφ.continuous).continuousOn).integrableOn_compact hsupp
    rw [← integral_finsetSum _ fun i _ ↦ hint3 i, ← integral_sub hint1
      (integrable_finsetSum _ fun i _ ↦ hint3 i)]
    have hpoint : EqOn
        (fun x ↦ -(Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2)) * φ x -
          ∑ i : Fin 2, fderiv ℝ (V i) x (b i) * φ x)
        (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x * φ x)
        K := by
      intro x hx
      have hdiv := divergence_flux_identity (hu.contDiffAt (hΩ.mem_nhds (hsub hx)))
      have hdV : ∀ i : Fin 2, fderiv ℝ (V i) x (b i) =
          fderiv ℝ (fun y ↦ fluxWeight u y * fderiv ℝ u y (b i)) x (b i) :=
        fun i ↦ (hV_eq_K i x hx).2
      simp_rw [hdV]
      rw [← Finset.sum_mul]
      have hmul_div := congrArg (· * φ x) hdiv
      change (∑ i : Fin 2, fderiv ℝ (fun y ↦ fluxWeight u y * fderiv ℝ u y (b i)) x (b i) +
          Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2)) * φ x =
        -(Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x) * φ x at hmul_div
      linarith
    rw [setIntegral_congr_fun hK_meas hpoint]
    have heq_Ω : ∫ x in Ω, Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
          eulerLagrangeResidual u x * φ x =
        ∫ x in K, Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
          eulerLagrangeResidual u x * φ x := by
      have hunion : Ω = K ∪ (Ω \ K) := (union_sdiff_cancel hsub).symm
      have hint_res_K : IntegrableOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
          eulerLagrangeResidual u x * φ x) K volume := by
        have hc_res : ContinuousOn (eulerLagrangeResidual u) K :=
          (continuousOn_eulerLagrangeResidual hΩ hu).mono hsub
        have hden3 : ∀ x ∈ K, (1 + ‖∇ u x‖ ^ 2) ^ 3 ≠ 0 := fun x _ ↦ by positivity
        have hc_w : ContinuousOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3) K :=
          (Real.continuous_exp.comp_continuousOn hu_c.neg).div
            ((continuousOn_const.add ((continuous_norm.pow 2).comp_continuousOn hgu_c)).pow 3)
            hden3
        exact ((hc_w.mul hc_res).mul hφ_c).integrableOn_compact hsupp
      have hzero_diff : EqOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
          eulerLagrangeResidual u x * φ x) 0 (Ω \ K) := by
        intro x ⟨_, hxK⟩
        simp [image_eq_zero_of_notMem_tsupport hxK]
      have hint_res_diff : IntegrableOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
          eulerLagrangeResidual u x * φ x) (Ω \ K) volume :=
        (integrableOn_zero (μ := volume) (s := Ω \ K)).congr_fun hzero_diff.symm
          (hΩ.measurableSet.diff hK_meas)
      have hIntUnion := setIntegral_union (μ := volume) disjoint_sdiff_self_right
        (hΩ.measurableSet.diff hK_meas) hint_res_K hint_res_diff
      rw [← hunion] at hIntUnion
      rw [hIntUnion, setIntegral_congr_fun (hΩ.measurableSet.diff hK_meas) hzero_diff]
      simp
    exact heq_Ω.symm
  have hfun : (fun t : ℝ ↦ resistanceFunctional Ω (u + t • φ)) =
      fun t : ℝ ↦ (∫ x in K, F t x) + ∫ x in Ω \ K, resistanceIntegrand (u x) (∇ u x) :=
    funext hsplit
  rw [hfun, ← hF'0_eq]
  simpa using hderiv_K.add_const (∫ x in Ω \ K, resistanceIntegrand (u x) (∇ u x))

/-- **Euler–Lagrange Equivalence Theorem**: for an open planar domain `Ω` and a `C²` profile `u`
with integrable resistance integrand on `Ω`, `u` solves the classical planar Euler–Lagrange PDE
on `Ω` if and only if the first variation of `resistanceFunctional Ω` vanishes along every
compactly supported smooth test function `φ` supported in `Ω`. -/
theorem isPlanarEulerLagrangeSol_iff_forall_deriv_zero {Ω : Set (EuclideanSpace ℝ (Fin 2))}
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hΩ : IsOpen Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hint : IntegrableOn (fun x ↦ resistanceIntegrand (u x) (∇ u x)) Ω volume) :
    IsPlanarEulerLagrangeSol Ω u ↔
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          deriv (fun t : ℝ ↦ resistanceFunctional Ω (u + t • φ)) 0 = 0 := by
  constructor
  · intro hsol φ hφ hsupp hsub
    have hd := hasDerivAt_resistanceFunctional hΩ hu hint (hφ.of_le (by simp)) hsupp hsub
    rw [hd.deriv]
    have hzero : EqOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 *
        eulerLagrangeResidual u x * φ x) 0 Ω := by
      intro x hx
      simp [eulerLagrangeResidual, hsol.2 x hx]
    rw [setIntegral_congr_fun hΩ.measurableSet hzero]
    simp
  · intro hvar
    refine ⟨hu, ?_⟩
    set w : EuclideanSpace ℝ (Fin 2) → ℝ :=
      fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x
    have hu1_Ω : ContDiffOn ℝ 1 (fderiv ℝ u) Ω := hu.fderiv_of_isOpen hΩ (by norm_num)
    have hw_cont : ContinuousOn w Ω := by
      have hgu : ContinuousOn (∇ u) Ω :=
        (toDual ℝ (EuclideanSpace ℝ (Fin 2))).symm.continuous.comp_continuousOn hu1_Ω.continuousOn
      have hfactor : ContinuousOn (fun x ↦ Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3) Ω :=
        (Real.continuous_exp.comp_continuousOn hu.continuousOn.neg).div
          ((continuousOn_const.add ((continuous_norm.pow 2).comp_continuousOn hgu)).pow 3)
          fun _ _ ↦ by positivity
      exact hfactor.mul (continuousOn_eulerLagrangeResidual hΩ hu)
    have hw_loc : LocallyIntegrableOn w Ω volume :=
      hw_cont.locallyIntegrableOn hΩ.measurableSet
    have hint_zero : ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          ∫ x, φ x • w x = 0 := by
      intro φ hφ hsupp hsub
      have hd := hasDerivAt_resistanceFunctional hΩ hu hint (hφ.of_le (by simp)) hsupp hsub
      have h0 : ∫ x in Ω, w x * φ x = 0 := by
        simpa only [w, hd.deriv] using hvar φ hφ hsupp hsub
      have h1 : ∫ x in Ω, φ x • w x = 0 := by
        have hcomm : ∀ x, φ x • w x = w x * φ x := fun x ↦ mul_comm (φ x) (w x)
        simp_rw [hcomm]
        exact h0
      rw [← h1]
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hxΩ ↦ ?_).symm
      have hxK : x ∉ tsupport φ := fun h ↦ hxΩ (hsub h)
      simp [image_eq_zero_of_notMem_tsupport hxK]
    have hae : w =ᵐ[volume.restrict Ω] 0 := by
      rw [Filter.EventuallyEq, ae_restrict_iff' hΩ.measurableSet]
      exact hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hw_loc hint_zero
    have heq0 : EqOn w 0 Ω :=
      Measure.eqOn_open_of_ae_eq hae hΩ hw_cont continuousOn_const
    intro x hx
    have hwx : Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 * eulerLagrangeResidual u x = 0 :=
      heq0 hx
    have hpos : Real.exp (-u x) / (1 + ‖∇ u x‖ ^ 2) ^ 3 ≠ 0 := by positivity
    have hres : eulerLagrangeResidual u x = 0 := (mul_eq_zero.mp hwx).resolve_left hpos
    exact sub_eq_zero.mp hres

/-- Bounded-domain corollary of `isPlanarEulerLagrangeSol_iff_forall_deriv_zero`: when `Ω` is
bounded and `u` is bounded below on `Ω`, integrability of `resistanceIntegrand` holds
automatically. -/
theorem isPlanarEulerLagrangeSol_iff_forall_deriv_zero_of_bddBelow
    {Ω : Set (EuclideanSpace ℝ (Fin 2))} {u : EuclideanSpace ℝ (Fin 2) → ℝ}
    (hΩ : IsOpen Ω) (hΩ_bdd : Bornology.IsBounded Ω) (hu : ContDiffOn ℝ 2 u Ω)
    (hbdd : BddBelow (u '' Ω)) :
    IsPlanarEulerLagrangeSol Ω u ↔
      ∀ φ : EuclideanSpace ℝ (Fin 2) → ℝ,
        ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
          deriv (fun t : ℝ ↦ resistanceFunctional Ω (u + t • φ)) 0 = 0 :=
  isPlanarEulerLagrangeSol_iff_forall_deriv_zero hΩ hu
    (integrableOn_resistanceIntegrand_of_bddBelow hΩ hΩ_bdd hu.continuousOn hbdd)

/-! ### 4. Conical Degeneration and Non-Existence of Minimizers on `B_R(0)` -/

/-- Class of nonnegative profiles on the closed disk `closedBall 0 R ⊆ ℝ²` that are continuously
differentiable on `closedBall 0 R`. -/
def admissibleConeClass (R : ℝ) : Set (EuclideanSpace ℝ (Fin 2) → ℝ) :=
  {u | ContDiffOn ℝ 1 u (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, 0 ≤ u x}

theorem admissibleConeClass_def (R : ℝ) :
    admissibleConeClass R =
      {u | ContDiffOn ℝ 1 u (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, 0 ≤ u x} := by
  rfl

@[simp, grind =]
theorem mem_admissibleConeClass_iff {R : ℝ} {u : EuclideanSpace ℝ (Fin 2) → ℝ} :
    u ∈ admissibleConeClass R ↔
      ContDiffOn ℝ 1 u (closedBall 0 R) ∧ ∀ x ∈ closedBall 0 R, 0 ≤ u x := by
  rfl

/-- The zero profile belongs to `admissibleConeClass R`, so `admissibleConeClass R` is always
nonempty. -/
theorem zero_mem_admissibleConeClass (R : ℝ) :
    (fun _ : EuclideanSpace ℝ (Fin 2) ↦ (0 : ℝ)) ∈ admissibleConeClass R :=
  ⟨contDiffOn_const, fun _ _ ↦ le_rfl⟩

theorem admissibleConeClass_nonempty (R : ℝ) : (admissibleConeClass R).Nonempty :=
  ⟨0, zero_mem_admissibleConeClass R⟩

/-- Conical profile family `u_λ(x) = λ R - λ ‖x‖` on `ℝ²`, vanishing on the boundary circle
`‖x‖ = R` and rising to height `λ R` at the origin. -/
def radialCone (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * R - lam * ‖x‖

theorem radialCone_def (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCone R lam x = lam * R - lam * ‖x‖ := by
  rfl

@[simp, grind =]
theorem radialCone_apply (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    radialCone R lam x = lam * R - lam * ‖x‖ := by
  rfl

@[grind =]
theorem radialCone_zero (R lam : ℝ) :
    radialCone R lam 0 = lam * R := by
  simp [radialCone]

theorem radialCone_eq_zero_of_norm_eq {R lam : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = R) :
    radialCone R lam x = 0 := by
  simp [radialCone, hx]

theorem radialCone_nonneg_of_mem_closedBall {R lam : ℝ} (hlam : 0 ≤ lam)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ closedBall 0 R) :
    0 ≤ radialCone R lam x := by
  have hnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
  simp only [radialCone]
  nlinarith

/-- On `ℝ² \ {0}`, `radialCone R lam` is smooth and has gradient norm `|lam|`. -/
theorem norm_gradient_radialCone_sq_of_ne_zero (R lam : ℝ) {x : EuclideanSpace ℝ (Fin 2)}
    (hx : x ≠ 0) :
    ‖∇ (radialCone R lam) x‖ ^ 2 = lam ^ 2 := by
  have hf : HasFDerivAt (radialCone R lam) ((-lam * ‖x‖⁻¹) • innerSL ℝ x) x := by
    have hn := (TauCeti.hasFDerivAt_norm_of_ne hx).const_mul lam
    refine ((hasFDerivAt_const (lam * R) x).sub hn).congr_fderiv ?_
    ext v
    simp only [sub_apply, zero_apply, smul_apply, innerSL_apply_apply, smul_eq_mul]
    ring
  have hx_pos : 0 < ‖x‖ := norm_pos_iff.mpr hx
  rw [TauCeti.norm_gradient_eq_norm_fderiv, hf.fderiv, norm_smul, innerSL_apply_norm,
    Real.norm_eq_abs, mul_pow, sq_abs]
  field_simp [hx_pos.ne']

/-- Pointwise bound on `resistanceFunctional (ball 0 R) (radialCone R lam)` for `R > 0` and
`lam ≥ 0`: `E[u_λ] ≤ π R² / (1 + λ²)`. -/
theorem resistanceFunctional_radialCone_le {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) :
    resistanceFunctional (ball 0 R) (radialCone R lam) ≤ Real.pi * R ^ 2 / (1 + lam ^ 2) := by
  have hae : (fun x ↦ resistanceIntegrand (radialCone R lam x) (∇ (radialCone R lam) x))
      =ᵐ[volume.restrict (ball 0 R)]
      fun x ↦ Real.exp (-radialCone R lam x) / (1 + lam ^ 2) := by
    have h0 : ∀ᵐ x : EuclideanSpace ℝ (Fin 2) ∂volume.restrict (ball 0 R), x ≠ 0 := by
      rw [ae_iff, Measure.restrict_apply' isOpen_ball.measurableSet]
      have hsub : {x : EuclideanSpace ℝ (Fin 2) | ¬ x ≠ 0} ∩ ball 0 R ⊆ {0} := by
        intro x hx
        simp only [mem_inter_iff, mem_ofPred_eq, not_not] at hx
        exact mem_singleton_iff.mpr hx.1
      exact measure_mono_null hsub (measure_singleton 0)
    filter_upwards [h0] with x hx
    simp only [resistanceIntegrand, norm_gradient_radialCone_sq_of_ne_zero R lam hx]
  have hcont_cone : Continuous (radialCone R lam) :=
    continuous_const.sub (continuous_const.mul continuous_norm)
  have hint_ball : IntegrableOn (fun x ↦ resistanceIntegrand (radialCone R lam x)
      (∇ (radialCone R lam) x)) (ball 0 R) volume := by
    refine integrableOn_resistanceIntegrand_of_bddBelow isOpen_ball isBounded_ball
      hcont_cone.continuousOn ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact radialCone_nonneg_of_mem_closedBall hlam (ball_subset_closedBall hx)
  have hconst_int : IntegrableOn (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1 / (1 + lam ^ 2))
      (ball 0 R) volume :=
    integrableOn_const isBounded_ball.measure_lt_top.ne
  have hle : ∀ᵐ x ∂volume.restrict (ball 0 R),
      resistanceIntegrand (radialCone R lam x) (∇ (radialCone R lam) x) ≤ 1 / (1 + lam ^ 2) := by
    have hmem : ∀ᵐ x ∂volume.restrict (ball 0 R), x ∈ ball (0 : EuclideanSpace ℝ (Fin 2)) R :=
      ae_restrict_mem isOpen_ball.measurableSet
    filter_upwards [hae, hmem] with x hx_eq hx_in
    rw [hx_eq]
    have hnonneg : 0 ≤ radialCone R lam x :=
      radialCone_nonneg_of_mem_closedBall hlam (ball_subset_closedBall hx_in)
    have hexp_le : Real.exp (-radialCone R lam x) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by linarith)
    exact div_le_div_of_nonneg_right hexp_le (by positivity)
  calc resistanceFunctional (ball 0 R) (radialCone R lam)
      ≤ ∫ _ in ball (0 : EuclideanSpace ℝ (Fin 2)) R, (1 / (1 + lam ^ 2)) :=
        integral_mono_ae hint_ball hconst_int hle
    _ = volume.real (ball (0 : EuclideanSpace ℝ (Fin 2)) R) * (1 / (1 + lam ^ 2)) := by
        rw [setIntegral_const, smul_eq_mul]
    _ = Real.pi * R ^ 2 / (1 + lam ^ 2) := by
        rw [measureReal_def, EuclideanSpace.volume_ball_fin_two,
          ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le,
          ENNReal.toReal_ofReal Real.pi_pos.le]
        ring

/-- **Conical Degeneration Limit**: as the cone slope `λ → +∞`, the resistance `E[u_λ]` of the
conical family `u_λ(x) = λ R - λ ‖x‖` over `B_R(0)` converges to `0`. -/
theorem tendsto_resistanceFunctional_radialCone {R : ℝ} (hR : 0 < R) :
    Tendsto (fun lam : ℝ ↦ resistanceFunctional (ball 0 R) (radialCone R lam))
      atTop (𝓝 0) := by
  have hupper : Tendsto (fun lam : ℝ ↦ Real.pi * R ^ 2 / (1 + lam ^ 2)) atTop (𝓝 0) := by
    have hden : Tendsto (fun lam : ℝ ↦ 1 + lam ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 (tendsto_pow_atTop (by decide : 2 ≠ 0))
    have hinv : Tendsto (fun lam : ℝ ↦ (1 + lam ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := Real.pi * R ^ 2)).mul hinv
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ resistanceFunctional_nonneg _ _)
    (Filter.eventually_atTop.mpr ⟨0, fun _ hlam ↦ resistanceFunctional_radialCone_le hR hlam⟩)

/-- Smooth paraboloid approximation `v_λ(x) = λ (R² - ‖x‖²)` on `ℝ²`, belonging to
`admissibleConeClass R` for every `λ ≥ 0` and vanishing on `‖x‖ = R`. -/
def smoothConeApprox (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lam * (R ^ 2 - ‖x‖ ^ 2)

theorem smoothConeApprox_def (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothConeApprox R lam x = lam * (R ^ 2 - ‖x‖ ^ 2) := by
  rfl

@[simp, grind =]
theorem smoothConeApprox_apply (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    smoothConeApprox R lam x = lam * (R ^ 2 - ‖x‖ ^ 2) := by
  rfl

/-- `smoothConeApprox R lam` is `C^∞` on all of `ℝ²`. -/
theorem contDiff_smoothConeApprox (R lam : ℝ) :
    ContDiff ℝ (⊤ : ℕ∞) (smoothConeApprox R lam) :=
  contDiff_const.mul (contDiff_const.sub (contDiff_norm_sq ℝ))

/-- For `lam ≥ 0`, `smoothConeApprox R lam` belongs to `admissibleConeClass R`. -/
theorem smoothConeApprox_mem_admissibleConeClass {R lam : ℝ} (hlam : 0 ≤ lam) :
    smoothConeApprox R lam ∈ admissibleConeClass R := by
  refine ⟨(contDiff_smoothConeApprox R lam).contDiffOn.of_le (by simp), fun x hx ↦ ?_⟩
  have hnorm : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hx
  have hsq : ‖x‖ ^ 2 ≤ R ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hnorm 2
  simp only [smoothConeApprox]
  exact mul_nonneg hlam (sub_nonneg.mpr hsq)

/-- Gradient of `smoothConeApprox R lam` at `x`: `∇ (smoothConeApprox R lam) x = (-2 * lam) • x`. -/
@[simp, grind =]
theorem gradient_smoothConeApprox (R lam : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    ∇ (smoothConeApprox R lam) x = (-2 * lam) • x := by
  have hg : HasGradientAt (smoothConeApprox R lam) ((-2 * lam) • x) x := by
    have hquad := TauCeti.hasGradientAt_mul_norm_sq_add (E := EuclideanSpace ℝ (Fin 2))
      (-2 * lam) (lam * R ^ 2) x
    refine hquad.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ ?_)
    simp only [smoothConeApprox]
    ring
  exact hg.gradient

/-- Upper bound on `resistanceFunctional (ball 0 R) (smoothConeApprox R lam)` by splitting `B_R(0)`
into an inner disk `B_{R/2}(0)` (where `v_λ ≥ 3 λ R² / 4`, making `exp(-v_λ)` exponentially small)
and the outer annulus `B_R(0) \ B_{R/2}(0)` (where `‖∇v_λ‖ ≥ λ R`, making `1 / (1 + ‖∇v_λ‖²)`
quadratically small). -/
theorem resistanceFunctional_smoothConeApprox_le {R lam : ℝ} (hR : 0 < R) (hlam : 0 ≤ lam) :
    resistanceFunctional (ball 0 R) (smoothConeApprox R lam) ≤
      Real.pi * R ^ 2 * (Real.exp (-(3 * lam * R ^ 2 / 4)) + 1 / (1 + lam ^ 2 * R ^ 2)) := by
  set B_in := ball (0 : EuclideanSpace ℝ (Fin 2)) (R / 2)
  set B_out := ball (0 : EuclideanSpace ℝ (Fin 2)) R
  have hvol_out : volume B_out ≠ ⊤ :=
    (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R)).measure_lt_top.ne
  have hvol_in : volume B_in ≠ ⊤ :=
    (isBounded_ball (x := (0 : EuclideanSpace ℝ (Fin 2))) (r := R / 2)).measure_lt_top.ne
  have hsub : B_in ⊆ B_out := ball_subset_ball (by linarith)
  have hint_all : IntegrableOn (fun x ↦ resistanceIntegrand (smoothConeApprox R lam x)
      (∇ (smoothConeApprox R lam) x)) B_out volume := by
    refine integrableOn_resistanceIntegrand_of_bddBelow isOpen_ball isBounded_ball
      (contDiff_smoothConeApprox R lam).continuous.continuousOn ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact (smoothConeApprox_mem_admissibleConeClass hlam).2 x (ball_subset_closedBall hx)
  have hunion : B_out = B_in ∪ (B_out \ B_in) := (union_sdiff_cancel hsub).symm
  have hsplit : resistanceFunctional B_out (smoothConeApprox R lam) =
      (∫ x in B_in, resistanceIntegrand (smoothConeApprox R lam x)
          (∇ (smoothConeApprox R lam) x)) +
        ∫ x in B_out \ B_in, resistanceIntegrand (smoothConeApprox R lam x)
          (∇ (smoothConeApprox R lam) x) := by
    have hU := setIntegral_union (μ := volume) disjoint_sdiff_self_right
      (isOpen_ball.measurableSet.diff isOpen_ball.measurableSet)
      (hint_all.mono_set hsub) (hint_all.mono_set sdiff_subset)
    rw [← hunion] at hU
    exact hU
  -- Bound on `B_in`: `‖x‖ < R / 2` implies `v_λ(x) ≥ 3 λ R² / 4`, hence integrand `≤ exp(-3λR²/4)`.
  have hbound_in : (∫ x in B_in, resistanceIntegrand (smoothConeApprox R lam x)
      (∇ (smoothConeApprox R lam) x)) ≤
      Real.pi * R ^ 2 * Real.exp (-(3 * lam * R ^ 2 / 4)) := by
    have hc_in : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ Real.exp (-(3 * lam * R ^ 2 / 4))) B_in volume :=
      integrableOn_const hvol_in
    have hle_in : ∀ᵐ x ∂volume.restrict B_in,
        resistanceIntegrand (smoothConeApprox R lam x) (∇ (smoothConeApprox R lam) x) ≤
          Real.exp (-(3 * lam * R ^ 2 / 4)) := by
      filter_upwards [ae_restrict_mem isOpen_ball.measurableSet] with x hx
      have hnorm : ‖x‖ < R / 2 := by simpa [B_in, mem_ball_zero_iff] using hx
      have hsq : ‖x‖ ^ 2 ≤ (R / 2) ^ 2 := pow_le_pow_left₀ (norm_nonneg x) hnorm.le 2
      have hv : 3 * lam * R ^ 2 / 4 ≤ smoothConeApprox R lam x := by
        simp only [smoothConeApprox]
        nlinarith
      calc resistanceIntegrand (smoothConeApprox R lam x) (∇ (smoothConeApprox R lam) x)
          ≤ Real.exp (-smoothConeApprox R lam x) := resistanceIntegrand_le_exp_neg _ _
        _ ≤ Real.exp (-(3 * lam * R ^ 2 / 4)) := Real.exp_le_exp.mpr (by linarith)
    have hm_in : volume.real B_in ≤ volume.real B_out := measureReal_mono hsub hvol_out
    calc (∫ x in B_in, resistanceIntegrand (smoothConeApprox R lam x)
            (∇ (smoothConeApprox R lam) x))
        ≤ ∫ _ in B_in, Real.exp (-(3 * lam * R ^ 2 / 4)) :=
          integral_mono_ae (hint_all.mono_set hsub) hc_in hle_in
      _ = volume.real B_in * Real.exp (-(3 * lam * R ^ 2 / 4)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real B_out * Real.exp (-(3 * lam * R ^ 2 / 4)) :=
          mul_le_mul_of_nonneg_right hm_in (Real.exp_nonneg _)
      _ = Real.pi * R ^ 2 * Real.exp (-(3 * lam * R ^ 2 / 4)) := by
          rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal Real.pi_pos.le]
          ring
  -- Bound on `B_out \ B_in`: `R / 2 ≤ ‖x‖ < R` implies `‖∇v_λ(x)‖ = 2 λ ‖x‖ ≥ λ R` and `v_λ ≥ 0`.
  have hbound_out : (∫ x in B_out \ B_in, resistanceIntegrand (smoothConeApprox R lam x)
      (∇ (smoothConeApprox R lam) x)) ≤
      Real.pi * R ^ 2 * (1 / (1 + lam ^ 2 * R ^ 2)) := by
    have hmeas_ann : MeasurableSet (B_out \ B_in) :=
      isOpen_ball.measurableSet.diff isOpen_ball.measurableSet
    have hvol_ann : volume (B_out \ B_in) ≠ ⊤ :=
      ((measure_mono sdiff_subset).trans_lt hvol_out.lt_top).ne
    have hc_out : IntegrableOn
        (fun _ : EuclideanSpace ℝ (Fin 2) ↦ 1 / (1 + lam ^ 2 * R ^ 2)) (B_out \ B_in) volume :=
      integrableOn_const hvol_ann
    have hle_out : ∀ᵐ x ∂volume.restrict (B_out \ B_in),
        resistanceIntegrand (smoothConeApprox R lam x) (∇ (smoothConeApprox R lam) x) ≤
          1 / (1 + lam ^ 2 * R ^ 2) := by
      filter_upwards [ae_restrict_mem hmeas_ann] with x ⟨hx_out, hx_in⟩
      have hnorm_lt : ‖x‖ < R := by simpa [B_out, mem_ball_zero_iff] using hx_out
      have hnorm_ge : R / 2 ≤ ‖x‖ := by
        simpa [B_in, mem_ball_zero_iff, not_lt] using hx_in
      have hv_nonneg : 0 ≤ smoothConeApprox R lam x :=
        (smoothConeApprox_mem_admissibleConeClass hlam).2 x (ball_subset_closedBall hx_out)
      have hexp_le : Real.exp (-smoothConeApprox R lam x) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by linarith)
      have hgrad_norm : lam ^ 2 * R ^ 2 ≤ ‖∇ (smoothConeApprox R lam) x‖ ^ 2 := by
        rw [gradient_smoothConeApprox, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
        have h1 : lam * R ≤ 2 * lam * ‖x‖ := by nlinarith
        have h2 : (lam * R) ^ 2 ≤ (2 * lam * ‖x‖) ^ 2 :=
          pow_le_pow_left₀ (by positivity) h1 2
        linarith
      calc resistanceIntegrand (smoothConeApprox R lam x) (∇ (smoothConeApprox R lam) x)
          = Real.exp (-smoothConeApprox R lam x) / (1 + ‖∇ (smoothConeApprox R lam) x‖ ^ 2) := rfl
        _ ≤ 1 / (1 + ‖∇ (smoothConeApprox R lam) x‖ ^ 2) :=
            div_le_div_of_nonneg_right hexp_le (by positivity)
        _ ≤ 1 / (1 + lam ^ 2 * R ^ 2) :=
            one_div_le_one_div_of_le (by positivity) (by linarith)
    have hm_out : volume.real (B_out \ B_in) ≤ volume.real B_out :=
      measureReal_mono sdiff_subset hvol_out
    calc (∫ x in B_out \ B_in, resistanceIntegrand (smoothConeApprox R lam x)
            (∇ (smoothConeApprox R lam) x))
        ≤ ∫ _ in B_out \ B_in, (1 / (1 + lam ^ 2 * R ^ 2)) :=
          integral_mono_ae (hint_all.mono_set sdiff_subset) hc_out hle_out
      _ = volume.real (B_out \ B_in) * (1 / (1 + lam ^ 2 * R ^ 2)) := by
          rw [setIntegral_const, smul_eq_mul]
      _ ≤ volume.real B_out * (1 / (1 + lam ^ 2 * R ^ 2)) :=
          mul_le_mul_of_nonneg_right hm_out (by positivity)
      _ = Real.pi * R ^ 2 * (1 / (1 + lam ^ 2 * R ^ 2)) := by
          rw [measureReal_def, EuclideanSpace.volume_ball_fin_two, ENNReal.toReal_mul,
            ENNReal.toReal_pow, ENNReal.toReal_ofReal hR.le, ENNReal.toReal_ofReal Real.pi_pos.le]
          ring
  rw [hsplit]
  linarith

/-- Smooth paraboloid approximation limit: `E[smoothConeApprox R lam] → 0` as `lam → +∞`. -/
theorem tendsto_resistanceFunctional_smoothConeApprox {R : ℝ} (hR : 0 < R) :
    Tendsto (fun lam : ℝ ↦ resistanceFunctional (ball 0 R) (smoothConeApprox R lam))
      atTop (𝓝 0) := by
  have h1 : Tendsto (fun lam : ℝ ↦ Real.exp (-(3 * lam * R ^ 2 / 4))) atTop (𝓝 0) := by
    have hlin : Tendsto (fun lam : ℝ ↦ -(3 * lam * R ^ 2 / 4)) atTop atBot := by
      have hc : 0 < 3 * R ^ 2 / 4 := by positivity
      have heq : (fun lam : ℝ ↦ -(3 * lam * R ^ 2 / 4)) = fun lam : ℝ ↦ -(3 * R ^ 2 / 4) * lam := by
        ext lam
        ring
      rw [heq]
      exact Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    exact Real.tendsto_exp_atBot.comp hlin
  have h2 : Tendsto (fun lam : ℝ ↦ 1 / (1 + lam ^ 2 * R ^ 2)) atTop (𝓝 0) := by
    have hsq : Tendsto (fun lam : ℝ ↦ lam ^ 2 * R ^ 2) atTop atTop :=
      (tendsto_pow_atTop (by decide : 2 ≠ 0)).atTop_mul_const (by positivity)
    have hden : Tendsto (fun lam : ℝ ↦ 1 + lam ^ 2 * R ^ 2) atTop atTop :=
      tendsto_atTop_add_const_left _ 1 hsq
    have hinv : Tendsto (fun lam : ℝ ↦ (1 + lam ^ 2 * R ^ 2)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp hden
    simpa only [one_div] using hinv
  have hupper : Tendsto (fun lam : ℝ ↦
      Real.pi * R ^ 2 * (Real.exp (-(3 * lam * R ^ 2 / 4)) + 1 / (1 + lam ^ 2 * R ^ 2)))
      atTop (𝓝 0) := by
    simpa using (tendsto_const_nhds (x := Real.pi * R ^ 2)).mul (h1.add h2)
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper
    (Eventually.of_forall fun _ ↦ resistanceFunctional_nonneg _ _)
    (Filter.eventually_atTop.mpr ⟨0, fun _ hlam ↦
      resistanceFunctional_smoothConeApprox_le hR hlam⟩)

/-- Every profile `u` in `admissibleConeClass R` (`R > 0`) has strictly positive resistance
`E[u] > 0` on `B_R(0)`. -/
theorem resistanceFunctional_pos_of_mem_admissibleConeClass {R : ℝ} (hR : 0 < R)
    {u : EuclideanSpace ℝ (Fin 2) → ℝ} (hu : u ∈ admissibleConeClass R) :
    0 < resistanceFunctional (ball 0 R) u := by
  have hu_cont : ContinuousOn u (ball 0 R) :=
    hu.1.continuousOn.mono ball_subset_closedBall
  have hint : IntegrableOn (fun x ↦ resistanceIntegrand (u x) (∇ u x)) (ball 0 R) volume := by
    refine integrableOn_resistanceIntegrand_of_bddBelow isOpen_ball isBounded_ball hu_cont ⟨0, ?_⟩
    rintro _ ⟨x, hx, rfl⟩
    exact hu.2 x (ball_subset_closedBall hx)
  rw [resistanceFunctional_def, setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x ↦ resistanceIntegrand_nonneg (u x) (∇ u x)) hint]
  have hsupp_eq : Function.support (fun x ↦ resistanceIntegrand (u x) (∇ u x)) ∩ ball 0 R =
      ball 0 R :=
    inter_eq_self_of_subset_right fun x _ ↦
      Function.mem_support.mpr (resistanceIntegrand_pos (u x) (∇ u x)).ne'
  rw [hsupp_eq]
  exact Metric.measure_ball_pos volume 0 hR

/-- **Unconstrained Zero Infimum Theorem**: on any open disk `B_R(0) ⊆ ℝ²` (`R > 0`), the infimum
of `resistanceFunctional (ball 0 R)` over `admissibleConeClass R` equals `0`. -/
theorem sInf_resistanceFunctional_admissibleConeClass {R : ℝ} (hR : 0 < R) :
    sInf (resistanceFunctional (ball 0 R) '' admissibleConeClass R) = 0 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlim := tendsto_resistanceFunctional_smoothConeApprox hR
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨lam₀, hlam₀⟩ := hlim ε hε
    let lam := max lam₀ 0
    have hmem : smoothConeApprox R lam ∈ admissibleConeClass R :=
      smoothConeApprox_mem_admissibleConeClass (le_max_right _ _)
    have hlt : resistanceFunctional (ball 0 R) (smoothConeApprox R lam) < ε := by
      have hd := hlam₀ lam (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (resistanceFunctional_nonneg _ _)] at hd
      exact hd
    have hcsInf : sInf (resistanceFunctional (ball 0 R) '' admissibleConeClass R) ≤
        resistanceFunctional (ball 0 R) (smoothConeApprox R lam) := by
      refine csInf_le ⟨0, ?_⟩ ⟨smoothConeApprox R lam, hmem, rfl⟩
      rintro _ ⟨v, _, rfl⟩
      exact resistanceFunctional_nonneg _ _
    linarith
  · refine le_csInf ((admissibleConeClass_nonempty R).image _) ?_
    rintro _ ⟨v, _, rfl⟩
    exact resistanceFunctional_nonneg _ _

/-- **Non-Existence of Minimizer Theorem**: on any open disk `B_R(0) ⊆ ℝ²` (`R > 0`), no profile
`u ∈ admissibleConeClass R` minimizes `resistanceFunctional (ball 0 R)` over
`admissibleConeClass R`. -/
theorem not_exists_isMinOn_admissibleConeClass {R : ℝ} (hR : 0 < R) :
    ¬ ∃ u ∈ admissibleConeClass R,
      IsMinOn (resistanceFunctional (ball 0 R)) (admissibleConeClass R) u := by
  rintro ⟨u, hu_mem, hu_min⟩
  have hpos : 0 < resistanceFunctional (ball 0 R) u :=
    resistanceFunctional_pos_of_mem_admissibleConeClass hR hu_mem
  have hglb : IsGLB (resistanceFunctional (ball 0 R) '' admissibleConeClass R)
      (resistanceFunctional (ball 0 R) u) :=
    hu_min.isGLB hu_mem
  have heq : resistanceFunctional (ball 0 R) u =
      sInf (resistanceFunctional (ball 0 R) '' admissibleConeClass R) :=
    (hglb.csInf_eq ((admissibleConeClass_nonempty R).image _)).symm
  rw [sInf_resistanceFunctional_admissibleConeClass hR] at heq
  linarith

/-- `smoothConeApprox R lam` vanishes identically on the boundary circle `‖x‖ = R`. -/
theorem smoothConeApprox_eq_zero_of_norm_eq {R lam : ℝ} {x : EuclideanSpace ℝ (Fin 2)}
    (hx : ‖x‖ = R) :
    smoothConeApprox R lam x = 0 := by
  simp [smoothConeApprox, hx]

/-- **Boundary-Vanishing Zero Infimum Theorem**: on any open disk `B_R(0) ⊆ ℝ²` (`R > 0`), the
infimum of `resistanceFunctional (ball 0 R)` over nonnegative `C¹` profiles on `closedBall 0 R`
vanishing on the boundary circle `sphere 0 R` equals `0`. -/
theorem sInf_resistanceFunctional_admissibleConeClass_boundaryZero {R : ℝ} (hR : 0 < R) :
    sInf (resistanceFunctional (ball 0 R) ''
      {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0}) = 0 := by
  refine le_antisymm ?_ ?_
  · refine le_of_forall_pos_lt_add fun ε hε ↦ ?_
    have hlim := tendsto_resistanceFunctional_smoothConeApprox hR
    rw [Metric.tendsto_atTop] at hlim
    obtain ⟨lam₀, hlam₀⟩ := hlim ε hε
    let lam := max lam₀ 0
    have hmem : smoothConeApprox R lam ∈
        {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0} := by
      refine ⟨smoothConeApprox_mem_admissibleConeClass (le_max_right _ _), fun x hx ↦ ?_⟩
      exact smoothConeApprox_eq_zero_of_norm_eq (mem_sphere_zero_iff_norm.mp hx)
    have hlt : resistanceFunctional (ball 0 R) (smoothConeApprox R lam) < ε := by
      have hd := hlam₀ lam (le_max_left _ _)
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (resistanceFunctional_nonneg _ _)] at hd
      exact hd
    have hcsInf : sInf (resistanceFunctional (ball 0 R) ''
        {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0}) ≤
        resistanceFunctional (ball 0 R) (smoothConeApprox R lam) := by
      refine csInf_le ⟨0, ?_⟩ ⟨smoothConeApprox R lam, hmem, rfl⟩
      rintro _ ⟨v, _, rfl⟩
      exact resistanceFunctional_nonneg _ _
    linarith
  · have hne : ({u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0}).Nonempty :=
      ⟨0, zero_mem_admissibleConeClass R, fun _ _ ↦ rfl⟩
    refine le_csInf (hne.image _) ?_
    rintro _ ⟨v, _, rfl⟩
    exact resistanceFunctional_nonneg _ _

/-- **Boundary-Vanishing Non-Existence of Minimizer Theorem**: on any open disk `B_R(0) ⊆ ℝ²`
(`R > 0`), no nonnegative `C¹` profile on `closedBall 0 R` vanishing on `sphere 0 R` minimizes
`resistanceFunctional (ball 0 R)`. -/
theorem not_exists_isMinOn_admissibleConeClass_boundaryZero {R : ℝ} (hR : 0 < R) :
    ¬ ∃ u ∈ {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0},
      IsMinOn (resistanceFunctional (ball 0 R))
        {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0} u := by
  rintro ⟨u, hu_mem, hu_min⟩
  have hpos : 0 < resistanceFunctional (ball 0 R) u :=
    resistanceFunctional_pos_of_mem_admissibleConeClass hR hu_mem.1
  have hglb : IsGLB (resistanceFunctional (ball 0 R) ''
      {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0})
      (resistanceFunctional (ball 0 R) u) :=
    hu_min.isGLB hu_mem
  have heq : resistanceFunctional (ball 0 R) u =
      sInf (resistanceFunctional (ball 0 R) ''
        {u ∈ admissibleConeClass R | ∀ x ∈ sphere 0 R, u x = 0}) :=
    (hglb.csInf_eq ⟨_, u, hu_mem, rfl⟩).symm
  rw [sInf_resistanceFunctional_admissibleConeClass_boundaryZero hR] at heq
  linarith

end Papers.arxiv_2605_11641
