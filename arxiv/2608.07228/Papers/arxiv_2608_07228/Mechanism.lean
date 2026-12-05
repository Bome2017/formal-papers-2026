module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Papers.arxiv_2608_07228.Model
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# The Aliased Critic and Its Consequence for the Actor

This module formalizes Sections 3.2–3.3 (`\label{sec:mechanism}`) and Appendices A.2–A.3
(`\label{app:proofs}`) of Idil Gözel, *"Learning Suffers More Than the Policy Class Under Partial
Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`), using genuine measure-theoretic
Isserlis moment computations on centered jointly Gaussian random triples under standard Lean axioms.

## Mathematical overview

1. **Observable quadratic features, one-step sampled cost, and TD(0) error**:
   The TD(0)/LSTD(0) critic approximates the value function over the observable quadratic feature
   basis `ϕ(v) = (1, v, v²)` (`quadraticFeatures`, `quadraticValue`). Under the linear Gaussian
   exploration policy `u = -k v + η`, the one-step sampled quadratic cost is
   `c(v, η) = h (q v² + r (-k v + η)²) = h (q̃ v² - 2 r k v η + r η²)` with effective cost weight
   `q̃ = q + r k²` (`oneStepCost`, `oneStepCost_eq_expanded`), and the one-step TD(0) error is
   `δ = c(v, η) + β V_θ(v') - V_θ(v)` (`tdError`).
2. **Proposition 1 — Aliased critic fixed point (`\label{prop:critic}`, `\eqref{eq:theta2}`)**:
   For a centered jointly Gaussian triple `X : Fin 3 → Ω → ℝ` (`X 0 = v`, `X 1 = v'`, `X 2 = η`)
   with positive semidefinite covariance matrix `S` (`S 1 1 = S 0 0` and `S 0 2 = 0`), Isserlis'
   theorem directly evaluates all three LSTD(0) normal equations as Bochner integrals:
   - the `1`-row (`lstd_zeroOrder_integral_eq`, `lstd_zeroOrder_integral_eq_zero_iff`),
   - the `v`-row (`lstd_firstOrder_integral_eq`, `lstd_firstOrder_integral_eq_zero_iff`), which
     decouples by odd-moment parity with unique root `θ₁ = 0` whenever `S 0 0 - β S 0 1 ≠ 0`, and
   - the centered `v²`-row (`lstd_centered_secondOrder_integral_eq`,
     `lstd_centered_secondOrder_integral_eq_zero_iff`), whose unique root is the aliased critic
     curvature `θ₂ = h q̃ m₂² / (m₂² - β x²)` (`criticCurvature`).
   Substituting the stationary mean-reversion law `m₂ - x = (ν h / 2) (1 - κ / 2)⁻¹` from Lemma 2
   and passing to `h → 0⁺` gives `θ₂ → q̃ m₂ / (ν + ρ m₂)` (`limitCriticCurvature`,
   `tendsto_criticCurvature_of_tendsto_delta`, `tendsto_criticCurvature_zero`), which strictly
   exceeds the true conditional curvature `q̃ / (2 k + ρ)` (`trueConditionalCurvature`) whenever
   `ν < 2 k m₂` (`trueConditionalCurvature_lt_limitCriticCurvature`).
3. **Proposition 2 — Expected actor policy-gradient update (`\label{prop:update}`,
   `\eqref{eq:ghat}`)**:
   For the Gaussian behaviour policy `u ~ N(-k v, s_e)` with score function
   `∂_k log π_k(u | v) = -(u + k v) v / s_e = -η v / s_e` (`policyScore`,
   `policyScore_linearPolicy`), Isserlis' theorem directly computes the Bochner integral
   `∫ policyScore * tdError ∂P = 2 h r k S 0 0 - 2 β θ₂ S 0 1 (S 1 2 / S 2 2)`
   (`expectedActorUpdate_integral_eq`, `expectedActorUpdate`). In the continuous-time limit
   `h → 0⁺` at fixed `k`, `ĝ(k) / (2 h m₂) → r k - θ₂`
   (`tendsto_expectedActorUpdate_div_two_h_m2`). Whenever `(ρ + ν / m₂)² < 4 q / r`,
   `r k - θ₂ < 0` for every `k ∈ ℝ` and the continuous-time expected update has no stationary point
   (`continuousTime_update_neg_of_discount_lt`,
   `continuousTime_stationarity_no_solution_of_discount_lt`,
   `defaultModel_continuousTime_no_solution`). In the high-gain scaling limit, vanishing of
   `coupledExpectedActorUpdate` reduces to `M² - X² = κ X M`
   (`coupledExpectedActorUpdate_scalingLimit_eq_zero_iff`).
4. **Non-vacuity**:
   `nonvacuity_stationaryGaussianLoop` constructs an explicit non-degenerate `3 × 3` positive
   semidefinite covariance matrix `S` and centered Gaussian probability law jointly witnessing all
   hypotheses of Propositions 1 and 2.

## Main declarations

- `Papers.«arxiv-2608.07228».quadraticFeatures`, `quadraticValue`, `oneStepCost`,
  `oneStepCost_eq_expanded`, `tdError`, `tdError_eq_expanded`.
- `Papers.«arxiv-2608.07228».criticCurvature`, `limitCriticCurvature`,
  `trueConditionalCurvature`, `lstd_zeroOrder_integral_eq`,
  `lstd_zeroOrder_integral_eq_zero_iff`, `lstd_firstOrder_integral_eq`,
  `lstd_firstOrder_integral_eq_zero_iff`, `lstd_centered_secondOrder_integral_eq`,
  `lstd_centered_secondOrder_integral_eq_zero_iff`, `lstd_centered_secondOrder_eq_iff`,
  `criticCurvature_denom_pos_of_abs_lt`, `criticCurvature_denom_pos_of_beta_lt_one`,
  `criticCurvature_pos`, `tendsto_one_sub_discountFactor_div_zero`,
  `tendsto_criticCurvature_of_tendsto_delta`, `tendsto_criticCurvature_zero`,
  `tendsto_criticCurvature_fixedExploration_zero`,
  `trueConditionalCurvature_lt_limitCriticCurvature`,
  `defaultModel_trueConditionalCurvature_bounds`.
- `Papers.«arxiv-2608.07228».policyScore`, `policyScore_linearPolicy`, `expectedActorUpdate`,
  `coupledExpectedActorUpdate`, `expectedActorUpdate_integral_eq`, `controlResponse_sub_id_bound`,
  `exists_controlResponse_sub_id_bound`, `tendsto_controlResponse_div_zero`,
  `tendsto_expectedActorUpdate_div_two_h_m2`, `continuousTime_update_neg_of_discount_lt`,
  `continuousTime_stationarity_no_solution_of_discount_lt`,
  `defaultModel_continuousTime_no_solution`, `coupledExpectedActorUpdate_scalingLimit_eq_zero_iff`.
- `Papers.«arxiv-2608.07228».nonvacuity_stationaryGaussianLoop`.

## Source correspondence

- `\label{sec:algo}`: `quadraticFeatures`, `quadraticValue`, `oneStepCost`,
  `oneStepCost_eq_expanded`, `tdError`.
- `\label{sec:mechanism}`, `\label{prop:critic}`, `\eqref{eq:theta2}`, `\label{app:proofs}`:
  `lstd_zeroOrder_integral_eq`, `lstd_zeroOrder_integral_eq_zero_iff`,
  `lstd_firstOrder_integral_eq`, `lstd_firstOrder_integral_eq_zero_iff`,
  `lstd_centered_secondOrder_integral_eq`, `lstd_centered_secondOrder_integral_eq_zero_iff`,
  `criticCurvature`, `limitCriticCurvature`, `trueConditionalCurvature`,
  `criticCurvature_denom_pos_of_abs_lt`, `criticCurvature_denom_pos_of_beta_lt_one`,
  `criticCurvature_pos`, `lstd_centered_secondOrder_eq_iff`,
  `tendsto_criticCurvature_of_tendsto_delta`, `tendsto_criticCurvature_zero`,
  `tendsto_criticCurvature_fixedExploration_zero`,
  `trueConditionalCurvature_lt_limitCriticCurvature`,
  `defaultModel_trueConditionalCurvature_bounds`.
- `\label{prop:update}`, `\eqref{eq:ghat}`, `\label{app:proofs}`: `policyScore`,
  `policyScore_linearPolicy`, `expectedActorUpdate`, `coupledExpectedActorUpdate`,
  `expectedActorUpdate_integral_eq`, `controlResponse_sub_id_bound`,
  `exists_controlResponse_sub_id_bound`, `tendsto_controlResponse_div_zero`,
  `tendsto_expectedActorUpdate_div_two_h_m2`, `continuousTime_update_neg_of_discount_lt`,
  `continuousTime_stationarity_no_solution_of_discount_lt`,
  `defaultModel_continuousTime_no_solution`, `coupledExpectedActorUpdate_scalingLimit_eq_zero_iff`.

## Formalization notes

- **Proposition 2 (`\label{prop:update}`) continuous-time root condition**: The absence of
  positive continuous-time roots `r k = θ₂_lim(k)` holds if and only if
  `ρ + ν / m₂ < 2 √(q / r)` (equivalently `(ρ + ν / m₂)² < 4 q / r`), as proved here in
  `continuousTime_update_neg_of_discount_lt` and
  `continuousTime_stationarity_no_solution_of_discount_lt`. See Formalization Note #2 in
  `Papers/arxiv-2608.07228/README.md` and the concrete counterexample and exact equivalence
  `continuousTime_stationarity_no_pos_solution_iff` in `Papers/arxiv-2608.07228/Errata.lean`.
-/

public section

namespace Papers.arxiv_2608_07228

open Filter Topology MeasureTheory ProbabilityTheory WithLp

/-! ### 1. Observable Quadratic Features, One-Step Sampled Cost, and TD(0) Error -/

/-- The observable quadratic feature vector `ϕ(v) = (1, v, v²)` used by the TD(0)/LSTD(0) critic.
-/
def quadraticFeatures (v : ℝ) : Fin 3 → ℝ := ![1, v, v ^ 2]

/-- Definitional expansion of `quadraticFeatures`. -/
theorem quadraticFeatures_def (v : ℝ) : quadraticFeatures v = ![1, v, v ^ 2] := by rfl

/-- The constant feature `ϕ₀(v) = 1`. -/
@[simp]
theorem quadraticFeatures_zero (v : ℝ) : quadraticFeatures v 0 = 1 := by rfl

/-- The linear feature `ϕ₁(v) = v`. -/
@[simp]
theorem quadraticFeatures_one (v : ℝ) : quadraticFeatures v 1 = v := by rfl

/-- The quadratic feature `ϕ₂(v) = v²`. -/
@[simp]
theorem quadraticFeatures_two (v : ℝ) : quadraticFeatures v 2 = v ^ 2 := by rfl

/-- The critic's quadratic value function approximation `V_θ(v) = θ₀ + θ₁ v + θ₂ v²` over the
observable feature basis `(1, v, v²)`. -/
def quadraticValue (θ₀ θ₁ θ₂ v : ℝ) : ℝ := θ₀ + θ₁ * v + θ₂ * v ^ 2

/-- Definitional expansion of `quadraticValue`. -/
theorem quadraticValue_def (θ₀ θ₁ θ₂ v : ℝ) :
    quadraticValue θ₀ θ₁ θ₂ v = θ₀ + θ₁ * v + θ₂ * v ^ 2 := by rfl

/-- Representation of `quadraticValue` as a linear combination of `quadraticFeatures`. -/
theorem quadraticValue_eq_linear_combination (θ₀ θ₁ θ₂ v : ℝ) :
    quadraticValue θ₀ θ₁ θ₂ v =
      θ₀ * quadraticFeatures v 0 + θ₁ * quadraticFeatures v 1 + θ₂ * quadraticFeatures v 2 := by
  simp only [quadraticValue_def, quadraticFeatures_zero, quadraticFeatures_one,
    quadraticFeatures_two]
  ring

/-- When the first-order coefficient vanishes (`θ₁ = 0`), the critic's value approximation reduces
to the even quadratic `θ₀ + θ₂ v²`. -/
@[simp]
theorem quadraticValue_zero_firstOrder (θ₀ θ₂ v : ℝ) :
    quadraticValue θ₀ 0 θ₂ v = θ₀ + θ₂ * v ^ 2 := by
  rw [quadraticValue_def]
  ring

/-- The one-step sampled quadratic cost `c(v, η) = h (q v² + r u²)` under the linear exploration
policy `u = -k v + η`. -/
def oneStepCost (h q r k v η : ℝ) : ℝ :=
  h * (q * v ^ 2 + r * (linearPolicy k v η) ^ 2)

/-- Definitional expansion of `oneStepCost`. -/
theorem oneStepCost_def (h q r k v η : ℝ) :
    oneStepCost h q r k v η = h * (q * v ^ 2 + r * (linearPolicy k v η) ^ 2) := by rfl

/-- Expanded polynomial form of the one-step sampled cost:
`c(v, η) = h (q̃ v² - 2 r k v η + r η²)` where `q̃ = q + r k²` is `effectiveCostWeight q r k`. -/
theorem oneStepCost_eq_expanded (h q r k v η : ℝ) :
    oneStepCost h q r k v η =
      h * (effectiveCostWeight q r k * v ^ 2 - 2 * r * k * v * η + r * η ^ 2) := by
  rw [oneStepCost_def, linearPolicy_def, effectiveCostWeight_def]
  ring

/-- With zero exploration noise (`η = 0`), the one-step sampled cost equals `h q̃ v²`. -/
@[simp]
theorem oneStepCost_zero_noise (h q r k v : ℝ) :
    oneStepCost h q r k v 0 = h * (effectiveCostWeight q r k * v ^ 2) := by
  rw [oneStepCost_eq_expanded]
  ring

/-- For `h ≥ 0`, `q ≥ 0`, and `r ≥ 0`, the one-step sampled cost is nonnegative for every state `v`
and exploration draw `η`. -/
theorem oneStepCost_nonneg {h q r : ℝ} (hh : 0 ≤ h) (hq : 0 ≤ q) (hr : 0 ≤ r) (k v η : ℝ) :
    0 ≤ oneStepCost h q r k v η := by
  rw [oneStepCost_def]
  positivity

/-- The one-step TD(0) temporal-difference error
`δ(v, v', η) = c(v, η) + β V_θ(v') - V_θ(v)` along the linear exploration policy. -/
def tdError (h q r k β θ₀ θ₁ θ₂ v v' η : ℝ) : ℝ :=
  oneStepCost h q r k v η + β * quadraticValue θ₀ θ₁ θ₂ v' - quadraticValue θ₀ θ₁ θ₂ v

/-- Definitional expansion of `tdError`. -/
theorem tdError_def (h q r k β θ₀ θ₁ θ₂ v v' η : ℝ) :
    tdError h q r k β θ₀ θ₁ θ₂ v v' η =
      oneStepCost h q r k v η + β * quadraticValue θ₀ θ₁ θ₂ v' - quadraticValue θ₀ θ₁ θ₂ v := by
  rfl

/-- Expanded polynomial form of `tdError` in terms of `effectiveCostWeight q r k` and monomials in
`(v, v', η)`. -/
theorem tdError_eq_expanded (h q r k β θ₀ θ₁ θ₂ v v' η : ℝ) :
    tdError h q r k β θ₀ θ₁ θ₂ v v' η =
      (h * effectiveCostWeight q r k - θ₂) * v ^ 2 +
        (-2 * h * r * k) * (v * η) +
        (h * r) * η ^ 2 +
        (β * θ₂) * v' ^ 2 +
        (β * θ₁) * v' +
        (-θ₁) * v +
        (β - 1) * θ₀ := by
  rw [tdError_def, oneStepCost_eq_expanded, quadraticValue_def, quadraticValue_def]
  ring

/-! ### 2. Proposition 1: Aliased Critic TD(0)/LSTD(0) Fixed Point -/

/-- The TD(0)/LSTD(0) critic fixed-point curvature coefficient
`θ₂ = h q̃ m₂² / (m₂² - β x²)`. -/
noncomputable def criticCurvature (h qTilde m2 β x : ℝ) : ℝ :=
  h * qTilde * m2 ^ 2 / (m2 ^ 2 - β * x ^ 2)

/-- Definitional expansion of `criticCurvature`. -/
theorem criticCurvature_def (h qTilde m2 β x : ℝ) :
    criticCurvature h qTilde m2 β x = h * qTilde * m2 ^ 2 / (m2 ^ 2 - β * x ^ 2) := by rfl

/-- The continuous-time limit `q̃ m₂ / (ν + ρ m₂)` of the critic curvature coefficient `θ₂` as
`h → 0⁺` at fixed exploration intensity `ν`. -/
noncomputable def limitCriticCurvature (qTilde m2 ν ρ : ℝ) : ℝ :=
  qTilde * m2 / (ν + ρ * m2)

/-- Definitional expansion of `limitCriticCurvature`. -/
theorem limitCriticCurvature_def (qTilde m2 ν ρ : ℝ) :
    limitCriticCurvature qTilde m2 ν ρ = qTilde * m2 / (ν + ρ * m2) := by rfl

/-- At zero exploration intensity (`ν = 0`) with `m₂ ≠ 0`, `limitCriticCurvature qTilde m2 0 ρ`
simplifies to `q̃ / ρ`. -/
theorem limitCriticCurvature_zero_nu {qTilde m2 ρ : ℝ} (hm2 : m2 ≠ 0) :
    limitCriticCurvature qTilde m2 0 ρ = qTilde / ρ := by
  rw [limitCriticCurvature_def, zero_add, mul_div_mul_right qTilde ρ hm2]

/-- The curvature approximation `θ₂^cond ≈ q̃ / (2 k + ρ)` of the true conditional value function
`E[V | v]`. -/
noncomputable def trueConditionalCurvature (qTilde k ρ : ℝ) : ℝ :=
  qTilde / (2 * k + ρ)

/-- Definitional expansion of `trueConditionalCurvature`. -/
theorem trueConditionalCurvature_def (qTilde k ρ : ℝ) :
    trueConditionalCurvature qTilde k ρ = qTilde / (2 * k + ρ) := by rfl

/-- Critic denominator positivity under strict Cauchy–Schwarz inequality `|x| < m₂`:
whenever `|x| < m₂` and `β ≤ 1`, the denominator `m₂² - β x²` of `criticCurvature` is strictly
positive. -/
theorem criticCurvature_denom_pos_of_abs_lt {m2 β x : ℝ}
    (hx : |x| < m2) (hβ1 : β ≤ 1) :
    0 < m2 ^ 2 - β * x ^ 2 := by
  have hm2 : 0 < m2 := lt_of_le_of_lt (abs_nonneg x) hx
  have hx2 : x ^ 2 < m2 ^ 2 := by
    rw [← sq_abs]
    exact sq_lt_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg x), abs_of_pos hm2])
  have hβx2 : β * x ^ 2 ≤ x ^ 2 := mul_le_of_le_one_left (sq_nonneg x) hβ1
  linarith

/-- Critic denominator positivity under strict discounting `β < 1`:
whenever `|x| ≤ m₂`, `0 < m₂`, and `0 ≤ β < 1`, the denominator `m₂² - β x²` of `criticCurvature`
is strictly positive. -/
theorem criticCurvature_denom_pos_of_beta_lt_one {m2 β x : ℝ}
    (hx : |x| ≤ m2) (hm2 : 0 < m2) (hβ0 : 0 ≤ β) (hβ1 : β < 1) :
    0 < m2 ^ 2 - β * x ^ 2 := by
  have hx2 : x ^ 2 ≤ m2 ^ 2 := by
    rw [← sq_abs]
    exact sq_le_sq.mpr (by rwa [abs_of_nonneg (abs_nonneg x), abs_of_pos hm2])
  have hβx2 : β * x ^ 2 ≤ β * m2 ^ 2 := mul_le_mul_of_nonneg_left hx2 hβ0
  have hβm2 : β * m2 ^ 2 < m2 ^ 2 := by
    nlinarith [sq_pos_of_pos hm2]
  linarith

/-- For `h > 0`, `q̃ > 0`, `m₂ > 0`, and positive denominator `m₂² - β x² > 0`, the critic
curvature `criticCurvature h qTilde m2 β x` is strictly positive. -/
theorem criticCurvature_pos {h qTilde m2 β x : ℝ}
    (hh : 0 < h) (hq : 0 < qTilde) (hm2 : 0 < m2) (hden : 0 < m2 ^ 2 - β * x ^ 2) :
    0 < criticCurvature h qTilde m2 β x := by
  rw [criticCurvature_def]
  exact div_pos (mul_pos (mul_pos hh hq) (sq_pos_of_pos hm2)) hden

/-- Algebraic equivalence for the centered `v²`-row LSTD(0) normal equation:
whenever `m₂² - β x² ≠ 0`, `2 h q̃ m₂² + 2 β θ₂ x² - 2 θ₂ m₂² = 0` holds if and only if
`θ₂ = criticCurvature h qTilde m2 β x`. -/
theorem lstd_centered_secondOrder_eq_iff {h qTilde m2 β x θ₂ : ℝ}
    (hden : m2 ^ 2 - β * x ^ 2 ≠ 0) :
    2 * h * qTilde * m2 ^ 2 + 2 * β * θ₂ * x ^ 2 - 2 * θ₂ * m2 ^ 2 = 0 ↔
      θ₂ = criticCurvature h qTilde m2 β x := by
  rw [criticCurvature_def]
  have hfac :
      2 * h * qTilde * m2 ^ 2 + 2 * β * θ₂ * x ^ 2 - 2 * θ₂ * m2 ^ 2 =
        2 * (h * qTilde * m2 ^ 2 - θ₂ * (m2 ^ 2 - β * x ^ 2)) := by
    ring
  rw [hfac, mul_eq_zero, or_iff_right two_ne_zero, sub_eq_zero, eq_comm, eq_div_iff hden]

section GaussianLSTD

private lemma integral_add_five {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) :
    (∫ ω, ((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) ∂P) =
      ((((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P) + ∫ ω, f₅ ω ∂P := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω) P := h12.add h₃
  have h1234 : Integrable (fun ω ↦ ((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) P := h123.add h₄
  rw [integral_add h1234 h₅, integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma integral_add_seven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f₁ f₂ f₃ f₄ f₅ f₆ f₇ : Ω → ℝ}
    (h₁ : Integrable f₁ P) (h₂ : Integrable f₂ P) (h₃ : Integrable f₃ P)
    (h₄ : Integrable f₄ P) (h₅ : Integrable f₅ P) (h₆ : Integrable f₆ P)
    (h₇ : Integrable f₇ P) :
    (∫ ω, ((((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) + f₆ ω) + f₇ ω) ∂P) =
      ((((((∫ ω, f₁ ω ∂P) + ∫ ω, f₂ ω ∂P) + ∫ ω, f₃ ω ∂P) + ∫ ω, f₄ ω ∂P) +
        ∫ ω, f₅ ω ∂P) + ∫ ω, f₆ ω ∂P) + ∫ ω, f₇ ω ∂P := by
  have h12 : Integrable (fun ω ↦ f₁ ω + f₂ ω) P := h₁.add h₂
  have h123 : Integrable (fun ω ↦ (f₁ ω + f₂ ω) + f₃ ω) P := h12.add h₃
  have h1234 : Integrable (fun ω ↦ ((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) P := h123.add h₄
  have h12345 : Integrable (fun ω ↦ (((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) P := h1234.add h₅
  have h123456 : Integrable (fun ω ↦ ((((f₁ ω + f₂ ω) + f₃ ω) + f₄ ω) + f₅ ω) + f₆ ω) P :=
    h12345.add h₆
  rw [integral_add h123456 h₇, integral_add h12345 h₆, integral_add h1234 h₅,
    integral_add h123 h₄, integral_add h12 h₃, integral_add h₁ h₂]

private lemma gaussian_integrable_centered_sq {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i : ι) :
    Integrable (fun ω ↦ (X i ω) ^ 2 - S i i) P :=
  (gaussian_integrable_sq hX i).sub (integrable_const (S i i))

private lemma gaussian_integral_centered_sq_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) ∂P) = 0 := by
  rw [integral_sub (gaussian_integrable_sq hX i) (integrable_const (S i i)),
    gaussian_integral_sq_eq hX hS i, integral_const, smul_eq_mul]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul, sub_self]

private lemma gaussian_integrable_centered_sq_mul_centered_sq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ}
    {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j)) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * ((X j ω) ^ 2 - S j j)) =
      fun ω ↦ (((X i ω * X i ω * X j ω * X j ω - S j j * (X i ω) ^ 2) -
        S i i * (X j ω) ^ 2) + S i i * S j j) := by
    ext ω; ring
  rw [hfun]
  exact (((gaussian_integrable_mul_four hX i i j j).sub
    ((gaussian_integrable_sq hX i).const_mul (S j j))).sub
    ((gaussian_integrable_sq hX j).const_mul (S i i))).add (integrable_const _)

private lemma gaussian_integrable_centered_sq_mul_coord {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) =
      fun ω ↦ X i ω * X i ω * X j ω - S i i * X j ω := by
    ext ω; ring
  rw [hfun]
  exact (gaussian_integrable_mul_three hX i i j).sub
    ((gaussian_integrable_coord hX j).const_mul (S i i))

private lemma gaussian_integral_centered_sq_mul_coord_eq_zero {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) * X j ω ∂P) = 0 := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * X j ω) =
      fun ω ↦ X i ω * X i ω * X j ω - S i i * X j ω := by
    ext ω; ring
  rw [hfun, integral_sub (gaussian_integrable_mul_three hX i i j)
      ((gaussian_integrable_coord hX j).const_mul (S i i)),
    integral_const_mul, gaussian_integral_mul_three_eq_zero hX hS i i j,
    gaussian_integral_eq_zero hX hS j]
  ring

private lemma gaussian_integrable_centered_sq_mul_pair {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P) (i j k : ι) :
    Integrable (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) P := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) =
      fun ω ↦ X i ω * X i ω * X j ω * X k ω - S i i * (X j ω * X k ω) := by
    ext ω; ring
  rw [hfun]
  exact (gaussian_integrable_mul_four hX i i j k).sub
    ((gaussian_integrable_mul hX j k).const_mul (S i i))

private lemma gaussian_integral_centered_sq_mul_pair_eq {Ω ι : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [Fintype ι] [DecidableEq ι] {X : ι → Ω → ℝ} {S : Matrix ι ι ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (i j k : ι) :
    (∫ ω, ((X i ω) ^ 2 - S i i) * (X j ω * X k ω) ∂P) = 2 * S i j * S i k := by
  have hfun : (fun ω ↦ ((X i ω) ^ 2 - S i i) * (X j ω * X k ω)) =
      fun ω ↦ X i ω * X i ω * X j ω * X k ω - S i i * (X j ω * X k ω) := by
    ext ω; ring
  rw [hfun, integral_sub (gaussian_integrable_mul_four hX i i j k)
      ((gaussian_integrable_mul hX j k).const_mul (S i i)),
    integral_const_mul, gaussian_integral_mul_four_eq hX hS i i j k,
    gaussian_integral_mul_eq hX hS j k]
  ring

/-- **Proposition 1 (`1`-row of the LSTD(0) normal equation)**:
For a centered jointly Gaussian triple `X = (v, v', η)` with covariance matrix `S` satisfying
stationarity `S 1 1 = S 0 0` and exploration orthogonality `S 0 2 = 0`, the expected TD(0) error
evaluates directly to `h (q̃ S 0 0 + r S 2 2) + (β - 1) (θ₀ + θ₂ S 0 0)`. -/
theorem lstd_zeroOrder_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (hstat : S 1 1 = S 0 0) (horth : S 0 2 = 0)
    (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) =
      h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) + (β - 1) * (θ₀ + θ₂ * S 0 0) := by
  have hfun : (fun ω ↦ tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω)) =
      fun ω ↦
        ((((((h * effectiveCostWeight q r k - θ₂) * (X 0 ω) ^ 2 +
          (-2 * h * r * k) * (X 0 ω * X 2 ω)) +
          (h * r) * (X 2 ω) ^ 2) +
          (β * θ₂) * (X 1 ω) ^ 2) +
          (β * θ₁) * X 1 ω) +
          (-θ₁) * X 0 ω) +
          (β - 1) * θ₀ := by
    ext ω
    rw [tdError_eq_expanded]
  have hi1 := (gaussian_integrable_sq hX 0).const_mul (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_mul hX 0 2).const_mul (-2 * h * r * k)
  have hi3 := (gaussian_integrable_sq hX 2).const_mul (h * r)
  have hi4 := (gaussian_integrable_sq hX 1).const_mul (β * θ₂)
  have hi5 := (gaussian_integrable_coord hX 1).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_coord hX 0).const_mul (-θ₁)
  have hi7 : Integrable (fun _ : Ω ↦ (β - 1) * θ₀) P := integrable_const _
  rw [hfun, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const, smul_eq_mul,
    gaussian_integral_sq_eq hX hS 0, gaussian_integral_mul_eq hX hS 0 2,
    gaussian_integral_sq_eq hX hS 2, gaussian_integral_sq_eq hX hS 1,
    gaussian_integral_eq_zero hX hS 1, gaussian_integral_eq_zero hX hS 0,
    hstat, horth]
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_mul]
  ring

/-- **Proposition 1 (`1`-row intercept characterization)**:
Whenever `β ≠ 1`, the `1`-row LSTD(0) normal equation `∫ δ ∂P = 0` holds if and only if
`θ₀ = h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) / (1 - β) - θ₂ * S 0 0`. -/
theorem lstd_zeroOrder_integral_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (hstat : S 1 1 = S 0 0) (horth : S 0 2 = 0)
    {h q r k β θ₀ θ₁ θ₂ : ℝ} (hβ : β ≠ 1) :
    (∫ ω, tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) = 0 ↔
      θ₀ = h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) / (1 - β) - θ₂ * S 0 0 := by
  rw [lstd_zeroOrder_integral_eq hX hS hstat horth h q r k β θ₀ θ₁ θ₂]
  have h1β : 1 - β ≠ 0 := sub_ne_zero.mpr hβ.symm
  constructor
  · intro heq
    apply mul_left_cancel₀ h1β
    calc (1 - β) * θ₀
        = h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) - (1 - β) * (θ₂ * S 0 0) := by
          linarith
      _ = (1 - β) * (h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) / (1 - β) -
            θ₂ * S 0 0) := by
          field_simp [h1β]
  · intro hθ₀
    subst hθ₀
    have hmul : (1 - β) * (h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) / (1 - β)) =
        h * (effectiveCostWeight q r k * S 0 0 + r * S 2 2) :=
      mul_div_cancel₀ _ h1β
    linarith

/-- **Proposition 1 (`v`-row of the LSTD(0) normal equation)**:
By centered Gaussian odd-moment parity, all odd monomials vanish in `∫ v δ ∂P`, leaving
`-(S 0 0 - β S 0 1) θ₁` (independently of `S 1 1` and `S 0 2`). -/
theorem lstd_firstOrder_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, X 0 ω * tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) =
      -(S 0 0 - β * S 0 1) * θ₁ := by
  have hfun : (fun ω ↦ X 0 ω * tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω)) =
      fun ω ↦
        ((((((h * effectiveCostWeight q r k - θ₂) * (X 0 ω * X 0 ω * X 0 ω) +
          (-2 * h * r * k) * (X 0 ω * X 0 ω * X 2 ω)) +
          (h * r) * (X 0 ω * X 2 ω * X 2 ω)) +
          (β * θ₂) * (X 0 ω * X 1 ω * X 1 ω)) +
          (β * θ₁) * (X 0 ω * X 1 ω)) +
          (-θ₁) * (X 0 ω) ^ 2) +
          ((β - 1) * θ₀) * X 0 ω := by
    ext ω
    rw [tdError_eq_expanded]
    ring
  have hi1 :=
    (gaussian_integrable_mul_three hX 0 0 0).const_mul (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_mul_three hX 0 0 2).const_mul (-2 * h * r * k)
  have hi3 := (gaussian_integrable_mul_three hX 0 2 2).const_mul (h * r)
  have hi4 := (gaussian_integrable_mul_three hX 0 1 1).const_mul (β * θ₂)
  have hi5 := (gaussian_integrable_mul hX 0 1).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_sq hX 0).const_mul (-θ₁)
  have hi7 := (gaussian_integrable_coord hX 0).const_mul ((β - 1) * θ₀)
  rw [hfun, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_integral_mul_three_eq_zero hX hS 0 0 0,
    gaussian_integral_mul_three_eq_zero hX hS 0 0 2,
    gaussian_integral_mul_three_eq_zero hX hS 0 2 2,
    gaussian_integral_mul_three_eq_zero hX hS 0 1 1,
    gaussian_integral_mul_eq hX hS 0 1,
    gaussian_integral_sq_eq hX hS 0,
    gaussian_integral_eq_zero hX hS 0]
  ring

/-- **Proposition 1 (decoupling of the `v`-row)**:
Whenever `S 0 0 - β S 0 1 ≠ 0`, the `v`-row LSTD(0) normal equation `∫ v δ ∂P = 0` holds if and
only if `θ₁ = 0`. -/
theorem lstd_firstOrder_integral_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) {h q r k β θ₀ θ₁ θ₂ : ℝ} (hden : S 0 0 - β * S 0 1 ≠ 0) :
    (∫ ω, X 0 ω * tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) = 0 ↔ θ₁ = 0 := by
  rw [lstd_firstOrder_integral_eq hX hS h q r k β θ₀ θ₁ θ₂, mul_eq_zero,
    or_iff_right (neg_ne_zero.mpr hden)]

/-- **Proposition 1 (centered `v²`-row of the LSTD(0) normal equation)**:
For a centered jointly Gaussian triple `X = (v, v', η)` with `S.PosSemidef` and exploration
orthogonality `S 0 2 = 0`, Isserlis' fourth-moment covariance identity gives
`∫ (v² - S 0 0) δ ∂P = 2 h q̃ (S 0 0)² + 2 β θ₂ (S 0 1)² - 2 θ₂ (S 0 0)²`.
Both `θ₀` and `θ₁` drop out automatically by centering and odd-moment parity. -/
theorem lstd_centered_secondOrder_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (horth : S 0 2 = 0) (h q r k β θ₀ θ₁ θ₂ : ℝ) :
    (∫ ω, ((X 0 ω) ^ 2 - S 0 0) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) =
      2 * h * effectiveCostWeight q r k * (S 0 0) ^ 2 +
        2 * β * θ₂ * (S 0 1) ^ 2 - 2 * θ₂ * (S 0 0) ^ 2 := by
  set C₀ : ℝ :=
    (h * effectiveCostWeight q r k - θ₂) * S 0 0 +
      h * r * S 2 2 + β * θ₂ * S 1 1 + (β - 1) * θ₀
  have hfun : (fun ω ↦ ((X 0 ω) ^ 2 - S 0 0) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω)) =
      fun ω ↦
        ((((((h * effectiveCostWeight q r k - θ₂) *
            (((X 0 ω) ^ 2 - S 0 0) * ((X 0 ω) ^ 2 - S 0 0)) +
          (h * r) * (((X 0 ω) ^ 2 - S 0 0) * ((X 2 ω) ^ 2 - S 2 2))) +
          (β * θ₂) * (((X 0 ω) ^ 2 - S 0 0) * ((X 1 ω) ^ 2 - S 1 1))) +
          (-2 * h * r * k) * (((X 0 ω) ^ 2 - S 0 0) * (X 0 ω * X 2 ω))) +
          (β * θ₁) * (((X 0 ω) ^ 2 - S 0 0) * X 1 ω)) +
          (-θ₁) * (((X 0 ω) ^ 2 - S 0 0) * X 0 ω)) +
          C₀ * ((X 0 ω) ^ 2 - S 0 0) := by
    ext ω
    rw [tdError_eq_expanded]
    dsimp only [C₀]
    ring
  have hi1 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 0).const_mul
    (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 2).const_mul (h * r)
  have hi3 := (gaussian_integrable_centered_sq_mul_centered_sq hX 0 1).const_mul (β * θ₂)
  have hi4 := (gaussian_integrable_centered_sq_mul_pair hX 0 0 2).const_mul (-2 * h * r * k)
  have hi5 := (gaussian_integrable_centered_sq_mul_coord hX 0 1).const_mul (β * θ₁)
  have hi6 := (gaussian_integrable_centered_sq_mul_coord hX 0 0).const_mul (-θ₁)
  have hi7 := (gaussian_integrable_centered_sq hX 0).const_mul C₀
  rw [hfun, integral_add_seven hi1 hi2 hi3 hi4 hi5 hi6 hi7,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, integral_const_mul, integral_const_mul,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 0,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 2,
    gaussian_cov_sq_eq_two_mul_sq hX hS 0 1,
    gaussian_integral_centered_sq_mul_pair_eq hX hS 0 0 2,
    gaussian_integral_centered_sq_mul_coord_eq_zero hX hS 0 1,
    gaussian_integral_centered_sq_mul_coord_eq_zero hX hS 0 0,
    gaussian_integral_centered_sq_eq_zero hX hS 0,
    horth]
  ring

/-- **Proposition 1 (unique LSTD(0) critic curvature fixed point)**:
Whenever `(S 0 0)² - β (S 0 1)² ≠ 0`, the centered `v²`-row LSTD(0) normal equation
`∫ (v² - S 0 0) δ ∂P = 0` holds if and only if
`θ₂ = criticCurvature h (effectiveCostWeight q r k) (S 0 0) β (S 0 1)`. -/
theorem lstd_centered_secondOrder_integral_eq_zero_iff {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (horth : S 0 2 = 0) {h q r k β θ₀ θ₁ θ₂ : ℝ}
    (hden : (S 0 0) ^ 2 - β * (S 0 1) ^ 2 ≠ 0) :
    (∫ ω, ((X 0 ω) ^ 2 - S 0 0) *
        tdError h q r k β θ₀ θ₁ θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) = 0 ↔
      θ₂ = criticCurvature h (effectiveCostWeight q r k) (S 0 0) β (S 0 1) := by
  rw [lstd_centered_secondOrder_integral_eq hX hS horth h q r k β θ₀ θ₁ θ₂,
    lstd_centered_secondOrder_eq_iff hden]

end GaussianLSTD

/-- As `h → 0⁺`, the per-step discount rate quotient `(1 - discountFactor ρ h) / h` converges to
the continuous-time discount rate `ρ`. -/
theorem tendsto_one_sub_discountFactor_div_zero (ρ : ℝ) :
    Tendsto (fun h ↦ (1 - discountFactor ρ h) / h)
      (nhdsWithin 0 (Set.Ioi 0)) (nhds ρ) := by
  have hlin : HasDerivAt (fun h : ℝ ↦ -ρ * h) (-ρ) 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_mul (-ρ)
  have hexp : HasDerivAt (fun h : ℝ ↦ Real.exp (-ρ * h)) (-ρ) 0 := by
    simpa using hlin.exp
  have hsub : HasDerivAt (fun h : ℝ ↦ 1 - Real.exp (-ρ * h)) ρ 0 := by
    simpa using hexp.const_sub (1 : ℝ)
  have hslope :=
    (hasDerivWithinAt_iff_tendsto_slope' (Set.notMem_Ioi.mpr le_rfl)).mp hsub.hasDerivWithinAt
  refine hslope.congr fun h ↦ ?_
  simp [slope_def_field, discountFactor_def]

/-- **Proposition 1 (general `h → 0⁺` limit for any first-order stationary remainder)**:
For `m₂ > 0`, `ν + ρ m₂ ≠ 0`, and any stationary second-moment remainder `δ(h) = m₂ - x(h)`
satisfying `δ(h) → 0` and `δ(h) / h → ν / 2` as `h → 0⁺` (covering both the exact discrete-time
remainder and the `O(h³)` finite-`h` kernel-averaging remainder), the critic curvature converges to
`limitCriticCurvature qTilde m2 ν ρ`. -/
theorem tendsto_criticCurvature_of_tendsto_delta {qTilde m2 ν ρ : ℝ} {δ : ℝ → ℝ}
    (hm2 : 0 < m2) (hden : ν + ρ * m2 ≠ 0)
    (hδ_lim : Tendsto δ (nhdsWithin 0 (Set.Ioi 0)) (nhds 0))
    (hδ_div_lim : Tendsto (fun h ↦ δ h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν / 2))) :
    Tendsto
      (fun h ↦ criticCurvature h qTilde m2 (discountFactor ρ h) (m2 - δ h))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (limitCriticCurvature qTilde m2 ν ρ)) := by
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
  have hβ_lim : Tendsto (discountFactor ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun h : ℝ ↦ Real.exp (-ρ * h)) := by fun_prop
    have ht : Tendsto (fun h : ℝ ↦ Real.exp (-ρ * h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.congr fun h ↦ (discountFactor_def ρ h).symm
  have hden_lim :
      Tendsto
        (fun h ↦ ((1 - discountFactor ρ h) / h) * m2 ^ 2 +
          discountFactor ρ h * (2 * m2 - δ h) * (δ h / h))
        (nhdsWithin 0 (Set.Ioi 0))
        (nhds (m2 * (ν + ρ * m2))) := by
    have h1 := (tendsto_one_sub_discountFactor_div_zero ρ).mul_const (m2 ^ 2)
    have h2 :=
      (hβ_lim.mul ((tendsto_const_nhds (x := 2 * m2)).sub hδ_lim)).mul hδ_div_lim
    have hsum := h1.add h2
    have hval : ρ * m2 ^ 2 + 1 * (2 * m2 - 0) * (ν / 2) = m2 * (ν + ρ * m2) := by ring
    rwa [hval] at hsum
  have hquot :=
    (tendsto_const_nhds (x := qTilde * m2 ^ 2)).div hden_lim (mul_ne_zero hm2_ne hden)
  have hlim_eq :
      (qTilde * m2 ^ 2) / (m2 * (ν + ρ * m2)) = limitCriticCurvature qTilde m2 ν ρ := by
    rw [limitCriticCurvature_def]
    calc
      (qTilde * m2 ^ 2) / (m2 * (ν + ρ * m2))
        = (m2 * (qTilde * m2)) / (m2 * (ν + ρ * m2)) := by ring
      _ = qTilde * m2 / (ν + ρ * m2) := mul_div_mul_left _ _ hm2_ne
  rw [hlim_eq] at hquot
  refine hquot.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_ne : h ≠ 0 := ne_of_gt hh
  dsimp only [Pi.div_apply]
  rw [criticCurvature_def]
  have hrew :
      ((1 - discountFactor ρ h) / h) * m2 ^ 2 +
          discountFactor ρ h * (2 * m2 - δ h) * (δ h / h) =
        (m2 ^ 2 - discountFactor ρ h * (m2 - δ h) ^ 2) / h := by
    field_simp [hh_ne]
    ring
  rw [hrew, div_div_eq_mul_div]
  ring

/-- **Proposition 1 (continuous-time limit at fixed exploration intensity `ν`)**:
Substituting `β(h) = discountFactor ρ h = e^{-ρ h}` and the stationary mean-reversion identity
`x(h) = m₂ - meanReversionRHS ν h (loopGain k h)` from Lemma 2, for `m₂ > 0` and `ν + ρ m₂ ≠ 0`,
the critic curvature converges as `h → 0⁺` to `limitCriticCurvature qTilde m2 ν ρ`. -/
theorem tendsto_criticCurvature_zero {qTilde m2 ν ρ k : ℝ}
    (hm2 : 0 < m2) (hden : ν + ρ * m2 ≠ 0) :
    Tendsto
      (fun h ↦ criticCurvature h qTilde m2 (discountFactor ρ h)
        (m2 - meanReversionRHS ν h (loopGain k h)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (limitCriticCurvature qTilde m2 ν ρ)) := by
  refine tendsto_criticCurvature_of_tendsto_delta hm2 hden ?_ ?_
  · have hcont : ContinuousAt (fun h : ℝ ↦ ν * h / (2 - k * h)) 0 := by
      refine ContinuousAt.div (continuousAt_const.mul continuousAt_id)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      norm_num
    have h0 : ν * (0 : ℝ) / (2 - k * 0) = 0 := by ring
    have ht : Tendsto (fun h : ℝ ↦ ν * h / (2 - k * h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr fun h ↦ ?_
    simp only [meanReversionRHS_eq_div, loopGain_def]
  · have hcont : ContinuousAt (fun h : ℝ ↦ ν / (2 - k * h)) 0 := by
      refine ContinuousAt.div continuousAt_const
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      norm_num
    have h0 : ν / (2 - k * (0 : ℝ)) = ν / 2 := by ring
    have ht : Tendsto (fun h : ℝ ↦ ν / (2 - k * h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (ν / 2)) := by
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_ne : h ≠ 0 := ne_of_gt hh
    simp only [meanReversionRHS_eq_div, loopGain_def]
    field_simp [hh_ne]

/-- **Continuous-time limit of `criticCurvature` at fixed exploration variance `s_e`**:
When the exploration variance `s_e` is held fixed as `h → 0⁺` so that
`ν(h) = explorationIntensity h se = h s_e → 0`, for `m₂ > 0` and `ρ > 0`, the critic curvature
converges to `q̃ / ρ = limitCriticCurvature qTilde m2 0 ρ`. -/
theorem tendsto_criticCurvature_fixedExploration_zero {qTilde m2 se ρ k : ℝ}
    (hm2 : 0 < m2) (hρ : 0 < ρ) :
    Tendsto
      (fun h ↦ criticCurvature h qTilde m2 (discountFactor ρ h)
        (m2 - meanReversionRHS (explorationIntensity h se) h (loopGain k h)))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (qTilde / ρ)) := by
  rw [← limitCriticCurvature_zero_nu (ne_of_gt hm2)]
  refine tendsto_criticCurvature_of_tendsto_delta hm2
    (by simp [ne_of_gt hρ, ne_of_gt hm2]) ?_ ?_
  · have hcont : ContinuousAt (fun h : ℝ ↦ h ^ 2 * se / (2 - k * h)) 0 := by
      refine ContinuousAt.div ((continuousAt_id.pow 2).mul continuousAt_const)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      norm_num
    have h0 : (0 : ℝ) ^ 2 * se / (2 - k * 0) = 0 := by ring
    have ht : Tendsto (fun h : ℝ ↦ h ^ 2 * se / (2 - k * h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr fun h ↦ ?_
    simp only [meanReversionRHS_explorationIntensity, loopGain_def]
  · have hcont : ContinuousAt (fun h : ℝ ↦ h * se / (2 - k * h)) 0 := by
      refine ContinuousAt.div (continuousAt_id.mul continuousAt_const)
        (continuousAt_const.sub (continuousAt_const.mul continuousAt_id)) ?_
      norm_num
    have h0 : (0 : ℝ) * se / (2 - k * 0) = 0 / 2 := by ring
    have ht : Tendsto (fun h : ℝ ↦ h * se / (2 - k * h))
        (nhdsWithin 0 (Set.Ioi 0)) (nhds (0 / 2)) := by
      simpa [h0] using hcont.tendsto.mono_left nhdsWithin_le_nhds
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with h hh
    have hh_ne : h ≠ 0 := ne_of_gt hh
    simp only [meanReversionRHS_explorationIntensity, loopGain_def]
    field_simp [hh_ne]

/-- **Critic curvature inflation inequality**:
Whenever `q̃ > 0`, `m₂ > 0`, `ν + ρ m₂ > 0`, and `ν < 2 k m₂`, the limiting aliased critic curvature
`q̃ m₂ / (ν + ρ m₂)` is strictly larger than the true conditional value curvature `q̃ / (2 k + ρ)`.
-/
theorem trueConditionalCurvature_lt_limitCriticCurvature {qTilde m2 ν ρ k : ℝ}
    (hq : 0 < qTilde) (hm2 : 0 < m2) (hden : 0 < ν + ρ * m2) (hν : ν < 2 * k * m2) :
    trueConditionalCurvature qTilde k ρ < limitCriticCurvature qTilde m2 ν ρ := by
  rw [trueConditionalCurvature_def, limitCriticCurvature_def]
  have h2kρ_m2 : ν + ρ * m2 < (2 * k + ρ) * m2 := by linarith
  have heq : qTilde / (2 * k + ρ) = (qTilde * m2) / ((2 * k + ρ) * m2) :=
    (mul_div_mul_right qTilde (2 * k + ρ) (ne_of_gt hm2)).symm
  rw [heq]
  exact div_lt_div_of_pos_left (mul_pos hq hm2) hden h2kρ_m2

/-- Numerical verification on `defaultModel` at the memoryless optimum gain `k* = 1649 / 1000`:
the true conditional curvature approximation `q̃ / (2 k* + ρ)` lies in `(1, 6 / 5)`. -/
theorem defaultModel_trueConditionalCurvature_bounds :
    1 < trueConditionalCurvature
        (effectiveCostWeight defaultModel.q defaultModel.r (1649 / 1000))
        (1649 / 1000) defaultModel.ρ ∧
      trueConditionalCurvature
        (effectiveCostWeight defaultModel.q defaultModel.r (1649 / 1000))
        (1649 / 1000) defaultModel.ρ < 6 / 5 := by
  rw [trueConditionalCurvature_def, effectiveCostWeight_def, defaultModel_q,
    defaultModel_r, defaultModel_ρ]
  constructor <;> norm_num

/-! ### 3. Proposition 2: Actor Expected Policy-Gradient Update -/

/-- Score function `∂_k log π_k(u | v) = -(u + k v) v / s_e` of the Gaussian exploration policy
`u ~ N(-k v, s_e)`. -/
noncomputable def policyScore (k v u se : ℝ) : ℝ := -(u + k * v) * v / se

/-- Definitional expansion of `policyScore`. -/
theorem policyScore_def (k v u se : ℝ) :
    policyScore k v u se = -(u + k * v) * v / se := by rfl

/-- Evaluated along the behaviour policy `u = -k v + η`, the score function simplifies to
`∂_k log π_k(u | v) = -η v / s_e`. -/
theorem policyScore_linearPolicy (k v η se : ℝ) :
    policyScore k v (linearPolicy k v η) se = -η * v / se := by
  rw [policyScore_def, linearPolicy_def]
  ring

/-- The expected TD(0) actor update `ĝ(k) = 2 h r k m₂ - 2 β θ₂ x g` in the stationary closed
loop. -/
def expectedActorUpdate (h r k m2 β θ₂ x g : ℝ) : ℝ :=
  2 * h * r * k * m2 - 2 * β * θ₂ * x * g

/-- Definitional expansion of `expectedActorUpdate`. -/
theorem expectedActorUpdate_def (h r k m2 β θ₂ x g : ℝ) :
    expectedActorUpdate h r k m2 β θ₂ x g = 2 * h * r * k * m2 - 2 * β * θ₂ * x * g := by rfl

/-- The coupled expected actor update obtained by substituting the critic's TD(0)/LSTD(0) fixed
point `θ₂ = criticCurvature h (effectiveCostWeight q r k) m2 β x` into `expectedActorUpdate`. -/
noncomputable def coupledExpectedActorUpdate (h q r k m2 β x g : ℝ) : ℝ :=
  expectedActorUpdate h r k m2 β (criticCurvature h (effectiveCostWeight q r k) m2 β x) x g

/-- Definitional expansion of `coupledExpectedActorUpdate`. -/
theorem coupledExpectedActorUpdate_def (h q r k m2 β x g : ℝ) :
    coupledExpectedActorUpdate h q r k m2 β x g =
      expectedActorUpdate h r k m2 β
        (criticCurvature h (effectiveCostWeight q r k) m2 β x) x g := by rfl

/-- **Proposition 2 (measure-theoretic derivation of the expected TD(0) actor update via
Isserlis)**:
For a centered jointly Gaussian triple `X = (v, v', η)` with `S.PosSemidef`, exploration
orthogonality `S 0 2 = 0`, positive exploration variance `S 2 2 ≠ 0`, and even critic (`θ₁ = 0`),
the Bochner integral of the score-weighted TD(0) error evaluates directly to
`expectedActorUpdate h r k (S 0 0) β θ₂ (S 0 1) (S 1 2 / S 2 2)`. -/
theorem expectedActorUpdate_integral_eq {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {X : Fin 3 → Ω → ℝ} {S : Matrix (Fin 3) (Fin 3) ℝ}
    (hX : HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P)
    (hS : S.PosSemidef) (horth : S 0 2 = 0) (hse : S 2 2 ≠ 0) (h q r k β θ₀ θ₂ : ℝ) :
    (∫ ω, policyScore k (X 0 ω) (linearPolicy k (X 0 ω) (X 2 ω)) (S 2 2) *
        tdError h q r k β θ₀ 0 θ₂ (X 0 ω) (X 1 ω) (X 2 ω) ∂P) =
      expectedActorUpdate h r k (S 0 0) β θ₂ (S 0 1) (S 1 2 / S 2 2) := by
  have hsym21 : S 2 1 = S 1 2 :=
    (Matrix.isHermitian_iff_isSymm.mp hS.isHermitian).apply 1 2
  have hfun : (fun ω ↦ policyScore k (X 0 ω) (linearPolicy k (X 0 ω) (X 2 ω)) (S 2 2) *
        tdError h q r k β θ₀ 0 θ₂ (X 0 ω) (X 1 ω) (X 2 ω)) =
      fun ω ↦ -(S 2 2)⁻¹ *
        (((((h * effectiveCostWeight q r k - θ₂) * (X 0 ω * X 0 ω * X 0 ω * X 2 ω) +
          (-2 * h * r * k) * (X 0 ω * X 0 ω * X 2 ω * X 2 ω)) +
          (h * r) * (X 0 ω * X 2 ω * X 2 ω * X 2 ω)) +
          (β * θ₂) * (X 0 ω * X 2 ω * X 1 ω * X 1 ω)) +
          ((β - 1) * θ₀) * (X 0 ω * X 2 ω)) := by
    ext ω
    rw [policyScore_linearPolicy, tdError_eq_expanded]
    ring
  have hi1 :=
    (gaussian_integrable_mul_four hX 0 0 0 2).const_mul (h * effectiveCostWeight q r k - θ₂)
  have hi2 := (gaussian_integrable_mul_four hX 0 0 2 2).const_mul (-2 * h * r * k)
  have hi3 := (gaussian_integrable_mul_four hX 0 2 2 2).const_mul (h * r)
  have hi4 := (gaussian_integrable_mul_four hX 0 2 1 1).const_mul (β * θ₂)
  have hi5 := (gaussian_integrable_mul hX 0 2).const_mul ((β - 1) * θ₀)
  rw [hfun, integral_const_mul, integral_add_five hi1 hi2 hi3 hi4 hi5,
    integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul,
    gaussian_integral_mul_four_eq hX hS 0 0 0 2,
    gaussian_integral_mul_four_eq hX hS 0 0 2 2,
    gaussian_integral_mul_four_eq hX hS 0 2 2 2,
    gaussian_integral_mul_four_eq hX hS 0 2 1 1,
    gaussian_integral_mul_eq hX hS 0 2,
    hsym21, horth, expectedActorUpdate_def]
  field_simp [hse]
  ring

/-- **Proposition 2 (`g(h) = h + O(h³)` control-response bound)**:
For the unit-control sensitivity `(w(t), ζ(t)) = (∂v_t/∂u, ∂z_t/∂u)` solving the coupled linear
system `w'(t) = ζ(t) + 1`, `ζ'(t) = -γ ζ(t) - c w(t)` on `[0, 1]` with `w(0) = 0` and `ζ(0) = 0`,
any uniform bound `|w(t)| ≤ M_w`, `|ζ(t)| ≤ M_z` on `[0, 1]` implies `|w(h) - h| ≤ C h³` for all
`h ∈ [0, 1]`. -/
theorem controlResponse_sub_id_bound {γ c M_w M_z : ℝ} {w ζ : ℝ → ℝ}
    (hw0 : w 0 = 0) (hζ0 : ζ 0 = 0)
    (hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (ζ t + 1) t)
    (hζ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ζ (-γ * ζ t - c * w t) t)
    (hw_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ M_w)
    (hζ_bound : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ζ t| ≤ M_z) :
    let K₀ : ℝ := |γ| * max M_z 0 + |c| * max M_w 0
    let C : ℝ := (|γ| * K₀ + |c| * (1 + K₀ / 2)) / 2
    0 ≤ C ∧ ∀ h ∈ Set.Icc (0 : ℝ) 1, |w h - h| ≤ C * h ^ 3 := by
  intro K₀ C
  have hK₀ : 0 ≤ K₀ := by dsimp [K₀]; positivity
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hζ_cont : ContinuousOn ζ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hζ_deriv t ht).continuousAt.continuousWithinAt
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hIcc_sub : ∀ {t : ℝ}, t ∈ Set.Icc (0 : ℝ) 1 → Set.uIcc (0 : ℝ) t ⊆ Set.Icc (0 : ℝ) 1 := by
    intro t ht
    rw [Set.uIcc_of_le ht.1]
    exact Set.Icc_subset_Icc_right ht.2
  have hζ_lin : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ζ t| ≤ K₀ * t := by
    intro t ht
    by_cases ht0 : t = 0
    · subst ht0; simp [hζ0]
    · have ht_pos : 0 < t := lt_of_le_of_ne ht.1 (Ne.symm ht0)
      obtain ⟨ξ, hξ, hslope⟩ :=
        exists_hasDerivAt_eq_slope ζ (fun s ↦ -γ * ζ s - c * w s) ht_pos
          (hζ_cont.mono (Set.Icc_subset_Icc_right ht.2))
          (fun s hs ↦ hζ_deriv s ⟨hs.1.le, hs.2.le.trans ht.2⟩)
      rw [hζ0, sub_zero, sub_zero, eq_div_iff ht_pos.ne'] at hslope
      have hξ_mem : ξ ∈ Set.Icc (0 : ℝ) 1 := ⟨hξ.1.le, hξ.2.le.trans ht.2⟩
      have hderiv_le : |-γ * ζ ξ - c * w ξ| ≤ K₀ := by
        calc
          |-γ * ζ ξ - c * w ξ| ≤ |-γ * ζ ξ| + |c * w ξ| := abs_sub _ _
          _ = |γ| * |ζ ξ| + |c| * |w ξ| := by rw [abs_mul, abs_neg, abs_mul]
          _ ≤ |γ| * max M_z 0 + |c| * max M_w 0 :=
              add_le_add
                (mul_le_mul_of_nonneg_left ((hζ_bound ξ hξ_mem).trans (le_max_left _ _))
                  (abs_nonneg _))
                (mul_le_mul_of_nonneg_left ((hw_bound ξ hξ_mem).trans (le_max_left _ _))
                  (abs_nonneg _))
          _ = K₀ := rfl
      rw [← hslope, abs_mul, abs_of_pos ht_pos]
      exact mul_le_mul_of_nonneg_right hderiv_le ht.1
  have hw_quad : ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t - t| ≤ (K₀ / 2) * t ^ 2 := by
    intro t ht
    have hint_ζ : IntervalIntegrable ζ volume 0 t :=
      (hζ_cont.mono (hIcc_sub ht)).intervalIntegrable
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun s hs ↦ hw_deriv s (hIcc_sub ht hs)) (hint_ζ.add intervalIntegrable_const)
    rw [intervalIntegral.integral_add hint_ζ intervalIntegrable_const,
      intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hw0, sub_zero] at hftc
    have hdiff : w t - t = ∫ s in (0 : ℝ)..t, ζ s := by linarith
    rw [hdiff, ← Real.norm_eq_abs]
    have hmono :
        ‖∫ s in (0 : ℝ)..t, ζ s‖ ≤ ∫ s in (0 : ℝ)..t, K₀ * s := by
      refine intervalIntegral.norm_integral_le_of_norm_le ht.1
        (Filter.Eventually.of_forall fun s hs ↦ ?_)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 t)
      rw [Real.norm_eq_abs]
      exact hζ_lin s ⟨hs.1.le, hs.2.trans ht.2⟩
    have hint_lin : (∫ s in (0 : ℝ)..t, K₀ * s) = (K₀ / 2) * t ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    linarith
  refine ⟨hC, fun h hh ↦ ?_⟩
  have hint_ζ : IntervalIntegrable ζ volume 0 h :=
    (hζ_cont.mono (hIcc_sub hh)).intervalIntegrable
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s hs ↦ hw_deriv s (hIcc_sub hh hs)) (hint_ζ.add intervalIntegrable_const)
  rw [intervalIntegral.integral_add hint_ζ intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul, mul_one, hw0, sub_zero] at hftc
  have hdiff : w h - h = ∫ s in (0 : ℝ)..h, ζ s := by linarith
  have hζ_quad : ∀ s ∈ Set.Icc (0 : ℝ) 1, |ζ s| ≤ (|γ| * K₀ + |c| * (1 + K₀ / 2)) * s ^ 2 := by
    intro s hs
    have hint_rhs : IntervalIntegrable (fun u : ℝ ↦ -γ * ζ u - c * w u) volume 0 s :=
      ((continuousOn_const.mul (hζ_cont.mono (hIcc_sub hs))).sub
        (continuousOn_const.mul (hw_cont.mono (hIcc_sub hs)))).intervalIntegrable
    have hftc_ζ := intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun u hu ↦ hζ_deriv u (hIcc_sub hs hu)) hint_rhs
    rw [hζ0, sub_zero] at hftc_ζ
    rw [← hftc_ζ, ← Real.norm_eq_abs]
    have hmono_ζ :
        ‖∫ u in (0 : ℝ)..s, (-γ * ζ u - c * w u)‖ ≤
          ∫ u in (0 : ℝ)..s, (|γ| * K₀ + |c| * (1 + K₀ / 2)) * u := by
      refine intervalIntegral.norm_integral_le_of_norm_le hs.1
        (Filter.Eventually.of_forall fun u hu ↦ ?_)
        ((continuous_const.mul continuous_id).intervalIntegrable 0 s)
      have hu_mem : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2.trans hs.2⟩
      have hu_le1 : u ≤ 1 := hu_mem.2
      have hw_le : |w u| ≤ (1 + K₀ / 2) * u := by
        have htri : |w u| ≤ |w u - u| + |u| := by
          simpa only [sub_add_cancel] using abs_add_le (w u - u) u
        rw [abs_of_nonneg hu.1.le] at htri
        have hq := hw_quad u hu_mem
        have hsq : u ^ 2 ≤ u := by nlinarith [hu.1, hu_le1]
        nlinarith [hK₀]
      rw [Real.norm_eq_abs]
      calc
        |-γ * ζ u - c * w u| ≤ |-γ * ζ u| + |c * w u| := abs_sub _ _
        _ = |γ| * |ζ u| + |c| * |w u| := by rw [abs_mul, abs_neg, abs_mul]
        _ ≤ |γ| * (K₀ * u) + |c| * ((1 + K₀ / 2) * u) :=
            add_le_add
              (mul_le_mul_of_nonneg_left (hζ_lin u hu_mem) (abs_nonneg _))
              (mul_le_mul_of_nonneg_left hw_le (abs_nonneg _))
        _ = (|γ| * K₀ + |c| * (1 + K₀ / 2)) * u := by ring
    have hint_lin :
        (∫ u in (0 : ℝ)..s, (|γ| * K₀ + |c| * (1 + K₀ / 2)) * u) =
          ((|γ| * K₀ + |c| * (1 + K₀ / 2)) / 2) * s ^ 2 := by
      rw [intervalIntegral.integral_const_mul, integral_id]
      ring
    have hs_sq_le : ((|γ| * K₀ + |c| * (1 + K₀ / 2)) / 2) * s ^ 2 ≤
        (|γ| * K₀ + |c| * (1 + K₀ / 2)) * s ^ 2 := by
      have hnonneg : 0 ≤ (|γ| * K₀ + |c| * (1 + K₀ / 2)) * s ^ 2 := by positivity
      linarith
    linarith
  rw [hdiff, ← Real.norm_eq_abs]
  have hmono_w :
      ‖∫ s in (0 : ℝ)..h, ζ s‖ ≤
        ∫ s in (0 : ℝ)..h, (|γ| * K₀ + |c| * (1 + K₀ / 2)) * s ^ 2 := by
    refine intervalIntegral.norm_integral_le_of_norm_le hh.1
      (Filter.Eventually.of_forall fun s hs ↦ ?_)
      ((continuous_const.mul (continuous_id.pow 2)).intervalIntegrable 0 h)
    rw [Real.norm_eq_abs]
    exact hζ_quad s ⟨hs.1.le, hs.2.trans hh.2⟩
  have hint_sq :
      (∫ s in (0 : ℝ)..h, (|γ| * K₀ + |c| * (1 + K₀ / 2)) * s ^ 2) =
        ((|γ| * K₀ + |c| * (1 + K₀ / 2)) / 3) * h ^ 3 := by
    rw [intervalIntegral.integral_const_mul, integral_pow]
    norm_num
    ring
  have hthird_le :
      ((|γ| * K₀ + |c| * (1 + K₀ / 2)) / 3) * h ^ 3 ≤ C * h ^ 3 := by
    dsimp [C]
    have hnonneg : 0 ≤ (|γ| * K₀ + |c| * (1 + K₀ / 2)) * h ^ 3 :=
      mul_nonneg (by positivity) (pow_nonneg hh.1 3)
    linarith
  linarith

/-- **Proposition 2 (compactness-based `g(h) = h + O(h³)` control-response bound)**:
For any solution `(w, ζ)` of `w'(t) = ζ(t) + 1`, `ζ'(t) = -γ ζ(t) - c w(t)` on `[0, 1]` with
`w(0) = 0` and `ζ(0) = 0`, compactness of `[0, 1]` supplies uniform bounds on `w` and `ζ`, giving
`∃ C ≥ 0, ∀ h ∈ [0, 1], |w(h) - h| ≤ C h³` without a priori bound hypotheses. -/
theorem exists_controlResponse_sub_id_bound {γ c : ℝ} {w ζ : ℝ → ℝ}
    (hw0 : w 0 = 0) (hζ0 : ζ 0 = 0)
    (hw_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt w (ζ t + 1) t)
    (hζ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1, HasDerivAt ζ (-γ * ζ t - c * w t) t) :
    ∃ C ≥ 0, ∀ h ∈ Set.Icc (0 : ℝ) 1, |w h - h| ≤ C * h ^ 3 := by
  have hw_cont : ContinuousOn w (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hw_deriv t ht).continuousAt.continuousWithinAt
  have hζ_cont : ContinuousOn ζ (Set.Icc (0 : ℝ) 1) :=
    fun t ht ↦ (hζ_deriv t ht).continuousAt.continuousWithinAt
  obtain ⟨M_w, hw_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hw_cont
  obtain ⟨M_z, hζ_bound⟩ := isCompact_Icc.exists_bound_of_continuousOn hζ_cont
  have hw_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |w t| ≤ M_w := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hw_bound t ht
  have hζ_abs : ∀ t ∈ Set.Icc (0 : ℝ) 1, |ζ t| ≤ M_z := fun t ht ↦ by
    simpa only [Real.norm_eq_abs] using hζ_bound t ht
  obtain ⟨hC, hbound⟩ :=
    controlResponse_sub_id_bound hw0 hζ0 hw_deriv hζ_deriv hw_abs hζ_abs
  exact ⟨_, hC, hbound⟩

/-- **Proposition 2 (`g(h) / h → 1` as `h → 0⁺`)**:
For any control-response pair `(w, ζ)` with `w(0) = 0`, `ζ(0) = 0`, and `w'(0) = ζ(0) + 1`, the
rescaled one-step control response `w(h) / h` converges to `1` as `h → 0⁺`. -/
theorem tendsto_controlResponse_div_zero {w ζ : ℝ → ℝ}
    (hw0 : w 0 = 0) (hζ0 : ζ 0 = 0)
    (hw_deriv : HasDerivAt w (ζ 0 + 1) 0) :
    Tendsto (fun h ↦ w h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
  rw [hζ0, zero_add] at hw_deriv
  have hslope := (hasDerivAt_iff_tendsto_slope.mp hw_deriv).mono_left
    (nhdsWithin_mono (0 : ℝ) (s := Set.Ioi 0) fun _ hx ↦ ne_of_gt hx)
  refine hslope.congr fun h ↦ ?_
  rw [slope_def_field, hw0, sub_zero, sub_zero]

/-- **Proposition 2 (continuous-time limit of the rescaled expected actor update)**:
As `h → 0⁺` at fixed `k` with `m₂ ≠ 0`, when `x(h) → m₂`, `g(h) / h → 1`, and `θ₂(h) → θ₂_lim`,
the rescaled expected update `ĝ(k) / (2 h m₂)` converges to `r k - θ₂_lim`. -/
theorem tendsto_expectedActorUpdate_div_two_h_m2 {r k m2 ρ θ₂_lim : ℝ}
    {θ₂ x g : ℝ → ℝ} (hm2 : m2 ≠ 0)
    (hθ₂ : Tendsto θ₂ (nhdsWithin 0 (Set.Ioi 0)) (nhds θ₂_lim))
    (hx : Tendsto x (nhdsWithin 0 (Set.Ioi 0)) (nhds m2))
    (hg : Tendsto (fun h ↦ g h / h) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1)) :
    Tendsto
      (fun h ↦
        expectedActorUpdate h r k m2 (discountFactor ρ h) (θ₂ h) (x h) (g h) / (2 * h * m2))
      (nhdsWithin 0 (Set.Ioi 0))
      (nhds (r * k - θ₂_lim)) := by
  have hβ : Tendsto (discountFactor ρ) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    have hcont : Continuous (fun h : ℝ ↦ Real.exp (-ρ * h)) := by fun_prop
    have ht : Tendsto (fun h : ℝ ↦ Real.exp (-ρ * h)) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
      simpa using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    exact ht.congr fun h ↦ (discountFactor_def ρ h).symm
  have hxm2 : Tendsto (fun h ↦ x h / m2) (nhdsWithin 0 (Set.Ioi 0)) (nhds 1) := by
    simpa [div_self hm2] using hx.div_const m2
  have hprod := ((hβ.mul hθ₂).mul hxm2).mul hg
  have hsub := (tendsto_const_nhds (x := r * k)).sub hprod
  have hval : r * k - 1 * θ₂_lim * 1 * 1 = r * k - θ₂_lim := by ring
  rw [hval] at hsub
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with h hh
  have hh_ne : h ≠ 0 := ne_of_gt hh
  rw [expectedActorUpdate_def]
  field_simp [hh_ne, hm2]

/-- **Proposition 2 (sign-definiteness of the continuous-time expected update)**:
For `r > 0`, `m₂ > 0`, `ν ≥ 0`, and `ρ > 0`, whenever the effective discount-plus-noise rate
satisfies `(ρ + ν / m₂)² < 4 q / r` (which in particular forces `q > 0`), the continuous-time
update factor `r k - limitCriticCurvature (effectiveCostWeight q r k) m2 ν ρ` is strictly negative
for every gain `k ∈ ℝ`. -/
theorem continuousTime_update_neg_of_discount_lt {q r m2 ν ρ : ℝ}
    (hr : 0 < r) (hm2 : 0 < m2) (hν : 0 ≤ ν) (hρ : 0 < ρ)
    (hdisc : (ρ + ν / m2) ^ 2 < 4 * q / r) (k : ℝ) :
    r * k - limitCriticCurvature (effectiveCostWeight q r k) m2 ν ρ < 0 := by
  rw [limitCriticCurvature_def, effectiveCostWeight_def]
  have hden : 0 < ν + ρ * m2 := by positivity
  have hm2_ne : m2 ≠ 0 := ne_of_gt hm2
  set α : ℝ := ρ + ν / m2
  have hα_eq : ν + ρ * m2 = m2 * α := by
    dsimp [α]
    field_simp [hm2_ne]
    ring
  have hq_sub : 0 < q - r * α ^ 2 / 4 := by
    have hmul : α ^ 2 * r < 4 * q := (lt_div_iff₀ hr).mp hdisc
    linarith
  have hquad_pos : 0 < r * (k - α / 2) ^ 2 + (q - r * α ^ 2 / 4) := by
    have hsq : 0 ≤ r * (k - α / 2) ^ 2 := mul_nonneg (le_of_lt hr) (sq_nonneg _)
    linarith
  have hnum_neg : r * k * (ν + ρ * m2) - (q + r * k ^ 2) * m2 < 0 := by
    have hid :
        r * k * (ν + ρ * m2) - (q + r * k ^ 2) * m2 =
          -m2 * (r * (k - α / 2) ^ 2 + (q - r * α ^ 2 / 4)) := by
      rw [hα_eq]
      ring
    rw [hid]
    nlinarith
  rw [sub_lt_zero, lt_div_iff₀ hden]
  linarith

/-- **Proposition 2 (absence of a continuous-time stationary point)**:
Under the hypotheses of `continuousTime_update_neg_of_discount_lt`, the continuous-time
stationarity equation `r k = limitCriticCurvature (effectiveCostWeight q r k) m2 ν ρ` has no
solution for any `k ∈ ℝ`. -/
theorem continuousTime_stationarity_no_solution_of_discount_lt {q r m2 ν ρ : ℝ}
    (hr : 0 < r) (hm2 : 0 < m2) (hν : 0 ≤ ν) (hρ : 0 < ρ)
    (hdisc : (ρ + ν / m2) ^ 2 < 4 * q / r) (k : ℝ) :
    r * k ≠ limitCriticCurvature (effectiveCostWeight q r k) m2 ν ρ :=
  sub_ne_zero.mp (ne_of_lt (continuousTime_update_neg_of_discount_lt hr hm2 hν hρ hdisc k))

/-- On the benchmark parameter instance `defaultModel` (`q = 1`, `r = 1`, `ρ = 1 / 20`), at fixed
exploration variance (`ν = 0` in the `h → 0⁺` limit), the continuous-time stationarity equation
`r k = limitCriticCurvature (effectiveCostWeight q r k) m2 0 ρ` has no solution for any `m₂ > 0`
and any `k ∈ ℝ`. -/
theorem defaultModel_continuousTime_no_solution {m2 : ℝ} (hm2 : 0 < m2) (k : ℝ) :
    defaultModel.r * k ≠
      limitCriticCurvature
        (effectiveCostWeight defaultModel.q defaultModel.r k)
        m2 0 defaultModel.ρ := by
  have hp := isPositiveModel_defaultModel
  apply continuousTime_stationarity_no_solution_of_discount_lt
    hp.r_pos hm2 le_rfl hp.ρ_pos
  rw [defaultModel_ρ, defaultModel_q, defaultModel_r, zero_div, add_zero]
  norm_num

/-- **High-gain scaling-limit reduction of the coupled expected actor update**:
Under the scaling `k = κ / h`, `m₂ = h² M`, `x = h² X`, `g = h`, `β = 1`, and `q = 0`, for
`h ≠ 0`, `r ≠ 0`, `κ ≠ 0`, `M > 0`, and `M² - X² ≠ 0`, the coupled expected actor update vanishes
if and only if `M² - X² = κ X M`. -/
theorem coupledExpectedActorUpdate_scalingLimit_eq_zero_iff {h r κ M X : ℝ}
    (hh : h ≠ 0) (hr : r ≠ 0) (hκ : κ ≠ 0) (hM : 0 < M) (hden : M ^ 2 - X ^ 2 ≠ 0) :
    coupledExpectedActorUpdate h 0 r (κ / h) (h ^ 2 * M) 1 (h ^ 2 * X) h = 0 ↔
      M ^ 2 - X ^ 2 = κ * X * M := by
  have hM_ne : M ≠ 0 := ne_of_gt hM
  have hh4 : h ^ 4 ≠ 0 := pow_ne_zero 4 hh
  have hden_h : (h ^ 2 * M) ^ 2 - 1 * (h ^ 2 * X) ^ 2 ≠ 0 := by
    have hfac : (h ^ 2 * M) ^ 2 - 1 * (h ^ 2 * X) ^ 2 = h ^ 4 * (M ^ 2 - X ^ 2) := by ring
    rw [hfac]
    exact mul_ne_zero hh4 hden
  rw [coupledExpectedActorUpdate_def, expectedActorUpdate_def, criticCurvature_def,
    effectiveCostWeight_def]
  have hrew :
      2 * h * r * (κ / h) * (h ^ 2 * M) -
          2 * 1 *
            (h * (0 + r * (κ / h) ^ 2) * (h ^ 2 * M) ^ 2 /
              ((h ^ 2 * M) ^ 2 - 1 * (h ^ 2 * X) ^ 2)) *
            (h ^ 2 * X) * h =
        (2 * h ^ 2 * r * κ * M * (M ^ 2 - X ^ 2 - κ * X * M)) / (M ^ 2 - X ^ 2) := by
    field_simp [hh, hden, hden_h]
    ring
  rw [hrew, div_eq_zero_iff, or_iff_left hden]
  have hcoeff : 2 * h ^ 2 * r * κ * M ≠ 0 :=
    mul_ne_zero
      (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero (pow_ne_zero 2 hh)) hr) hκ) hM_ne
  rw [mul_eq_zero, or_iff_right hcoeff, sub_eq_zero]

/-! ### 4. Non-Vacuity Witness for the Stationary Gaussian Closed Loop -/

private noncomputable def witnessStationaryCov : Matrix (Fin 3) (Fin 3) ℝ :=
  !![1, 1 / 2, 0;
     1 / 2, 1, 1 / 8;
     0, 1 / 8, 1 / 4]

private lemma witnessStationaryCov_posSemidef : witnessStationaryCov.PosSemidef := by
  rw [Matrix.posSemidef_iff_dotProduct_mulVec]
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [witnessStationaryCov]
  · intro u
    have hquad :
        star u ⬝ᵥ witnessStationaryCov.mulVec u =
          (u 0 + (1 / 2 : ℝ) * u 1) ^ 2 +
            (1 / 4 : ℝ) * (u 2 + (1 / 2 : ℝ) * u 1) ^ 2 +
            (11 / 16 : ℝ) * (u 1) ^ 2 := by
      simp [dotProduct, Matrix.mulVec, Fin.sum_univ_three, witnessStationaryCov]
      ring
    rw [hquad]
    positivity

/-- **Non-vacuity of the stationary Gaussian closed-loop hypotheses (Propositions 1 and 2)**:
The explicit `3 × 3` covariance matrix with `m₂ = 1`, `x = 1 / 2`, `s_e = 1 / 4`, and control
response `g = 1 / 2` (`S 1 2 = 1 / 8`), equipped with `P = multivariateGaussian 0 S` and
coordinate projections `X i ω = ω i`, jointly satisfies `IsProbabilityMeasure P`, `HasLaw`,
`S.PosSemidef`, stationarity `S 1 1 = S 0 0`, exploration orthogonality `S 0 2 = 0`, positive
variances `S 0 0 > 0` and `S 2 2 > 0`, nonzero control response `S 1 2 ≠ 0`, and nonvanishing
LSTD(0) denominators `S 0 0 - β S 0 1 ≠ 0` and `(S 0 0)² - β (S 0 1)² > 0` for every `β ≤ 1`. -/
theorem nonvacuity_stationaryGaussianLoop {β : ℝ} (hβ : β ≤ 1) :
    ∃ (S : Matrix (Fin 3) (Fin 3) ℝ) (P : Measure (EuclideanSpace ℝ (Fin 3)))
      (X : Fin 3 → EuclideanSpace ℝ (Fin 3) → ℝ),
      IsProbabilityMeasure P ∧
      HasLaw (fun ω ↦ toLp 2 (fun i ↦ X i ω)) (multivariateGaussian 0 S) P ∧
      S.PosSemidef ∧
      S 1 1 = S 0 0 ∧
      S 0 2 = 0 ∧
      0 < S 0 0 ∧
      0 < S 2 2 ∧
      S 1 2 ≠ 0 ∧
      S 0 0 - β * S 0 1 ≠ 0 ∧
      0 < (S 0 0) ^ 2 - β * (S 0 1) ^ 2 := by
  refine ⟨witnessStationaryCov, multivariateGaussian 0 witnessStationaryCov, fun i ω ↦ ω i, ?_, ?_,
    witnessStationaryCov_posSemidef, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · infer_instance
  · have hid : (fun ω : EuclideanSpace ℝ (Fin 3) ↦ toLp 2 (fun i ↦ ω i)) = id := by
      ext ω i
      rfl
    rw [hid]
    exact ⟨aemeasurable_id, Measure.map_id⟩
  · norm_num [witnessStationaryCov]
  · norm_num [witnessStationaryCov]
  · norm_num [witnessStationaryCov]
  · norm_num [witnessStationaryCov]
  · norm_num [witnessStationaryCov]
  · have h00 : witnessStationaryCov 0 0 = 1 := by norm_num [witnessStationaryCov]
    have h01 : witnessStationaryCov 0 1 = 1 / 2 := by norm_num [witnessStationaryCov]
    rw [h00, h01]
    linarith
  · have h00 : witnessStationaryCov 0 0 = 1 := by norm_num [witnessStationaryCov]
    have h01 : witnessStationaryCov 0 1 = 1 / 2 := by norm_num [witnessStationaryCov]
    rw [h00, h01]
    linarith

end Papers.arxiv_2608_07228

end
