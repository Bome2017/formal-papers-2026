module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jhojan A. Rodriguez-Gil and César A. Uribe,
   "Training Dynamics and Induced Preconditioning of ReLU Policy Gradient for Scalar LQR",
   arXiv:2604.22138 (v2), https://arxiv.org/abs/2604.22138. Original paper copyright (c) 2026
   Jhojan A. Rodriguez-Gil and César A. Uribe, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import «Papers».arxiv_2604_22138.PolicyLandscapePL
public import «Papers».arxiv_2604_22138.NeuralDynamics
public import «Papers».arxiv_2604_22138.Initialization

import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import TauCeti.Probability.Distributions.Gaussian.Cdf
import TauCeti.Probability.Distributions.Gaussian.Moments

/-!
# Benign Scale Regime, Admissible Step Sizes, and Asymptotic Parameter Selection

This module formalizes the deterministic initial excess-cost bound, Section 5 constants,
Definition 1 (`\label{definition_admissible_step_sizes}`), and Proposition 2
(`\label{proposition_benign_width_choice}`) from Section 5 (`\label{section_proof_main_result}`) of
Jhojan A. Rodriguez-Gil and César A. Uribe, *Training Dynamics and Induced Preconditioning of ReLU
Policy Gradient for Scalar LQR* (`arXiv:2604.22138v2`, `main.tex`,
up to `\end{document}`), proved entirely under standard Lean axioms:

- Deterministic safe-set initial excess-cost bound `maxInitCostGap`
  ($\Delta_{\max} = \sigma_{\mathcal{D}}^2 P_{\max} - \mathcal{J}_\rho(\mu^\star)$),
  `expectedCost_sub_optimal_le_maxInitCostGap`, and positivity `maxInitCostGap_pos`.
- Section 5 derived constants (Eq. `\label{eq_constants}`, Eq. `\label{eq_boundary_constants}`):
  `benignTau`, `benignUpperW`, `benignBackboneFrac`, `benignMassLower`, `benignRate`,
  `benignGradSumBound`, `benignBackboneRadius`, `benignInitRadiusSq`, `benignTotalMassBound`,
  `benignMw`, `benignMv`, `benignDriftLip`, `benignSecondOrderConst`, `optimalStabilityMargin`,
  and `maxInwardRate`.
- Definition 1 (`\label{definition_admissible_step_sizes}`, Eq. `\label{eq_boundary_regime}`,
  Eq. `\label{eq_admissible_step}`): `IsBenignScale`, `admissibleStepCap`,
  `IsAdmissibleStepSize`, `admissibleStepCap_pos`, step-cap projection lemmas, and the contraction
  interval `7 / 9 ≤ benignRate < 1` (`benignRate_ge_seven_ninths_and_lt_one`).
- Asymptotic vanishing of `expectedBadMassW` and `expectedBadMassV` as `\beta \to \infty` with
  `\alpha = \beta^{-2}` (`tendsto_expectedBadMassW_zero`, `tendsto_expectedBadMassV_zero`), strict
  doubling inequalities (`expectedBadMassW_lt_benignMw`, `expectedBadMassV_lt_benignMv`), and
  Proposition 2 (`exists_benign_scale_admissible`).

## Main declarations

- `Papers.«arxiv-2604.22138».maxInitCostGap`, `Papers.«arxiv-2604.22138».maxInitCostGap_def`,
  `Papers.«arxiv-2604.22138».expectedCost_sub_optimal_le_maxInitCostGap`,
  `Papers.«arxiv-2604.22138».maxInitCostGap_pos`.
- `Papers.«arxiv-2604.22138».benignTau`, `Papers.«arxiv-2604.22138».benignUpperW`,
  `Papers.«arxiv-2604.22138».benignBackboneFrac`, `Papers.«arxiv-2604.22138».benignMassLower`,
  `Papers.«arxiv-2604.22138».benignRate`, `Papers.«arxiv-2604.22138».benignGradSumBound`,
  `Papers.«arxiv-2604.22138».benignBackboneRadius`, `Papers.«arxiv-2604.22138».benignInitRadiusSq`,
  `Papers.«arxiv-2604.22138».benignTotalMassBound`, `Papers.«arxiv-2604.22138».benignMw`,
  `Papers.«arxiv-2604.22138».benignMv`, `Papers.«arxiv-2604.22138».benignDriftLip`,
  `Papers.«arxiv-2604.22138».benignSecondOrderConst`,
  `Papers.«arxiv-2604.22138».optimalStabilityMargin`,
  `Papers.«arxiv-2604.22138».optimalStabilityMargin_pos`,
  `Papers.«arxiv-2604.22138».maxInwardRate`, `Papers.«arxiv-2604.22138».maxInwardRate_pos`.
- `Papers.«arxiv-2604.22138».IsBenignScale`, `Papers.«arxiv-2604.22138».admissibleStepCap`,
  `Papers.«arxiv-2604.22138».IsAdmissibleStepSize`,
  `Papers.«arxiv-2604.22138».admissibleStepCap_pos`,
  `Papers.«arxiv-2604.22138».benignRate_ge_seven_ninths_and_lt_one`.
- `Papers.«arxiv-2604.22138».tendsto_expectedBadMassW_zero`,
  `Papers.«arxiv-2604.22138».tendsto_expectedBadMassV_zero`,
  `Papers.«arxiv-2604.22138».expectedBadMassW_lt_benignMw`,
  `Papers.«arxiv-2604.22138».expectedBadMassV_lt_benignMv`,
  `Papers.«arxiv-2604.22138».exists_benign_scale_admissible`.

## Source correspondence

- `main.tex` (Section 5 `\label{section_proof_main_result}`):
  - Deterministic initial excess-cost bound `\Delta_{\max}`: `maxInitCostGap`,
    `expectedCost_sub_optimal_le_maxInitCostGap`, `maxInitCostGap_pos`.
  - Eq. `\label{eq_constants}` and Eq. `\label{eq_boundary_constants}`: `benignTau` through
    `maxInwardRate`.
  - Definition 1 `\label{definition_admissible_step_sizes}`: `IsBenignScale`,
    `admissibleStepCap`, `IsAdmissibleStepSize`, `benignRate_ge_seven_ninths_and_lt_one`.
  - Proposition 2 `\label{proposition_benign_width_choice}`: `tendsto_expectedBadMassW_zero`,
    `tendsto_expectedBadMassV_zero`, `expectedBadMassW_lt_benignMw`,
    `expectedBadMassV_lt_benignMv`, `exists_benign_scale_admissible`.

## Formalization Notes

None.
-/

public section

noncomputable section

open MeasureTheory Filter Set Real Topology ProbabilityTheory
open scoped Matrix BigOperators InnerProductSpace

namespace Papers.arxiv_2604_22138

/-! ### Deterministic initial excess-cost bound and Section 5 constants -/

/-- Upper bound `Δ_max = σ_𝒟² P_max - 𝓙_ρ(μ⋆)` on the excess cost over `safeSet a b δ`. -/
@[expose] def maxInitCostGap (a b q r γ σ₁Sq σ₂Sq δ : ℝ) (ρ : Measure ℝ) : ℝ :=
  totalSecondMoment σ₁Sq σ₂Sq * maxValueBound a b q r γ δ -
    expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ))

/-- Defining formula for `maxInitCostGap`. -/
theorem maxInitCostGap_def (a b q r γ σ₁Sq σ₂Sq δ : ℝ) (ρ : Measure ℝ) :
    maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ =
      totalSecondMoment σ₁Sq σ₂Sq * maxValueBound a b q r γ δ -
        expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) := rfl

/-- For every `μ ∈ safeSet a b δ`,
`𝓙_ρ(μ) - 𝓙_ρ(μ⋆) ≤ maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ`. -/
theorem expectedCost_sub_optimal_le_maxInitCostGap {a b q r γ σ₁Sq σ₂Sq δ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 ≤ q) (hr : 0 ≤ r)
    (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    {μ : EuclideanSpace ℝ (Fin 2)} (hμ : μ ∈ safeSet a b δ) :
    expectedCost a b q r γ ρ (twoGainPolicy μ) -
        expectedCost a b q r γ ρ (twoGainPolicy (optimalTwoGain a b q r γ)) ≤
      maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ := by
  have ha := safeSet_contraction_lt_one hγ0 hγ1 hδ0 hδ2 hμ
  have hP := valueCoeff_bounds hb hq hr hγ0 hγ1 hδ0 hδ2 hμ
  rw [expectedCost_twoGainPolicy hρ hγ0 ha.1 ha.2, maxInitCostGap_def, totalSecondMoment_def]
  have h1 : σ₁Sq * valueCoeff1 a b q r γ μ ≤ σ₁Sq * maxValueBound a b q r γ δ :=
    mul_le_mul_of_nonneg_left hP.2.2.1 hρ.1.le
  have h2 : σ₂Sq * valueCoeff2 a b q r γ μ ≤ σ₂Sq * maxValueBound a b q r γ δ :=
    mul_le_mul_of_nonneg_left hP.2.2.2 hρ.2.1.le
  linarith

/-- Strict positivity `0 < maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ` when `0 < δ < δ₀` and
`|a + b * K⋆| ≤ 1 - δ₀`. -/
theorem maxInitCostGap_pos {a b q r γ σ₁Sq σ₂Sq δ δ₀ : ℝ} {ρ : Measure ℝ}
    (hρ : HasInitialMoments ρ σ₁Sq σ₂Sq) (hb : b ≠ 0) (hq : 0 < q) (hr : 0 < r)
    (hγ0 : 0 < γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ_lt : δ < δ₀)
    (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    0 < maxInitCostGap a b q r γ σ₁Sq σ₂Sq δ ρ := by
  have hδ₀_pos : 0 < δ₀ := hδ0.trans hδ_lt
  rw [maxInitCostGap_def, expectedCost_optimalTwoGain_of_margin hρ hb hq hr hγ0 hγ1 hδ₀_pos hopt]
  have hlt := riccatiCoeff_lt_maxValueBound hb hq hr hγ0 hγ1 hδ0 hδ_lt hopt
  have htot := hρ.totalSecondMoment_pos
  nlinarith

/-- Lower backbone threshold `τ = s √β` (Eq. `eq_constants`). -/
@[expose] def benignTau (s β : ℝ) : ℝ := s * Real.sqrt β

/-- Defining formula for `benignTau`. -/
theorem benignTau_def (s β : ℝ) : benignTau s β = s * Real.sqrt β := rfl

/-- Upper backbone threshold `W = S √β` (Eq. `eq_constants`). -/
@[expose] def benignUpperW (S β : ℝ) : ℝ := S * Real.sqrt β

/-- Defining formula for `benignUpperW`. -/
theorem benignUpperW_def (S β : ℝ) : benignUpperW S β = S * Real.sqrt β := rfl

/-- Backbone fraction `c = (1 - ε)(Φ(S) - Φ(s))(2 Φ(V β) - 1)` (Eq. `eq_constants`). -/
@[expose] def benignBackboneFrac (s S V β ε : ℝ) : ℝ :=
  (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1)

/-- Defining formula for `benignBackboneFrac`. -/
theorem benignBackboneFrac_def (s S V β ε : ℝ) :
    benignBackboneFrac s S V β ε =
      (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1) := rfl

/-- Controller-side mass lower bound `λ_* = c τ^2 / 4` (Eq. `eq_constants`). -/
@[expose] def benignMassLower (s S V β ε : ℝ) : ℝ :=
  benignBackboneFrac s S V β ε * benignTau s β ^ 2 / 4

/-- Defining formula for `benignMassLower`. -/
theorem benignMassLower_def (s S V β ε : ℝ) :
    benignMassLower s S V β ε = benignBackboneFrac s S V β ε * benignTau s β ^ 2 / 4 := rfl

/-- Width-free geometric contraction factor `ϱ = 1 - η λ_* α_K` (Eq. `eq_constants`). -/
@[expose] def benignRate (α_K s S V β η ε : ℝ) : ℝ :=
  1 - η * benignMassLower s S V β ε * α_K

/-- Defining formula for `benignRate`. -/
theorem benignRate_def (α_K s S V β η ε : ℝ) :
    benignRate α_K s S V β η ε = 1 - η * benignMassLower s S V β ε * α_K := rfl

/-- Cumulative scaled gradient-norm bound `B = 2 √(C_grad Δ_max) / (λ_* α_K)` (Eq. `eq_constants`).
-/
@[expose] def benignGradSumBound (α_K Δ_max C_grad s S V β ε : ℝ) : ℝ :=
  2 * Real.sqrt (C_grad * Δ_max) / (benignMassLower s S V β ε * α_K)

/-- Defining formula for `benignGradSumBound`. -/
theorem benignGradSumBound_def (α_K Δ_max C_grad s S V β ε : ℝ) :
    benignGradSumBound α_K Δ_max C_grad s S V β ε =
      2 * Real.sqrt (C_grad * Δ_max) / (benignMassLower s S V β ε * α_K) := rfl

/-- Backbone initial neuron radius bound `R_c = √(W^2 + V^2)` (Eq. `eq_constants`). -/
@[expose] def benignBackboneRadius (S V β : ℝ) : ℝ :=
  Real.sqrt (benignUpperW S β ^ 2 + V ^ 2)

/-- Defining formula for `benignBackboneRadius`. -/
theorem benignBackboneRadius_def (S V β : ℝ) :
    benignBackboneRadius S V β = Real.sqrt (benignUpperW S β ^ 2 + V ^ 2) := rfl

/-- Initial total squared weight-norm bound `R_*^2 = (1 + ε)(β^{-2} + β)` (Eq. `eq_constants`). -/
@[expose] def benignInitRadiusSq (β ε : ℝ) : ℝ :=
  (1 + ε) * ((β ^ 2)⁻¹ + β)

/-- Defining formula for `benignInitRadiusSq`. -/
theorem benignInitRadiusSq_def (β ε : ℝ) :
    benignInitRadiusSq β ε = (1 + ε) * ((β ^ 2)⁻¹ + β) := rfl

/-- Trajectory total squared weight-norm bound `G_* = e^{2B} R_*^2` (Eq. `eq_constants`). -/
@[expose] def benignTotalMassBound (α_K Δ_max C_grad s S V β ε : ℝ) : ℝ :=
  Real.exp (2 * benignGradSumBound α_K Δ_max C_grad s S V β ε) * benignInitRadiusSq β ε

/-- Defining formula for `benignTotalMassBound`. -/
theorem benignTotalMassBound_def (α_K Δ_max C_grad s S V β ε : ℝ) :
    benignTotalMassBound α_K Δ_max C_grad s S V β ε =
      Real.exp (2 * benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignInitRadiusSq β ε := rfl

/-- Deterministic small-`w` bad-set mass threshold `M_w = 2 𝔼[𝓜_w]`. -/
@[expose] def benignMw (α_K Δ_max C_grad s S V β ε : ℝ) : ℝ :=
  2 * expectedBadMassW ((β ^ 2)⁻¹) β
    (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V)

/-- Defining formula for `benignMw`. -/
theorem benignMw_def (α_K Δ_max C_grad s S V β ε : ℝ) :
    benignMw α_K Δ_max C_grad s S V β ε =
      2 * expectedBadMassW ((β ^ 2)⁻¹) β
        (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V) := rfl

/-- Deterministic large-`v` bad-set mass threshold `M_v = 2 𝔼[𝓜_v]`. -/
@[expose] def benignMv (β V : ℝ) : ℝ :=
  2 * expectedBadMassV ((β ^ 2)⁻¹) β V

/-- Defining formula for `benignMv`. -/
theorem benignMv_def (β V : ℝ) :
    benignMv β V = 2 * expectedBadMassV ((β ^ 2)⁻¹) β V := rfl

/-- Trajectory controller-drift Lipschitz constant `L_* = (3/2) G_* + 2 √2 Ξ_*`
(Eq. `eq_constants`). -/
@[expose] def benignDriftLip (α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) : ℝ :=
  (3 / 2 : ℝ) * benignTotalMassBound α_K Δ_max C_grad s S V β ε +
    2 * Real.sqrt 2 *
      crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε) M_w M_v

/-- Defining formula for `benignDriftLip`. -/
theorem benignDriftLip_def (α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) :
    benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v =
      (3 / 2 : ℝ) * benignTotalMassBound α_K Δ_max C_grad s S V β ε +
        2 * Real.sqrt 2 *
          crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε) M_w M_v := rfl

/-- Second-order descent constant `C_* = (1/2) G_* G_max + (L_K / 2) L_*^2`
(Eq. `eq_constants`). -/
@[expose] def benignSecondOrderConst (G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) : ℝ :=
  (1 / 2 : ℝ) * benignTotalMassBound α_K Δ_max C_grad s S V β ε * G_max +
    (L_K / 2) * benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v ^ 2

/-- Defining formula for `benignSecondOrderConst`. -/
theorem benignSecondOrderConst_def (G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) :
    benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v =
      (1 / 2 : ℝ) * benignTotalMassBound α_K Δ_max C_grad s S V β ε * G_max +
        (L_K / 2) * benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v ^ 2 := rfl

/-- Safe-set margin `ζ = (1 - δ / 2) - |a + b K⋆|` around the optimal closed-loop gain
(Eq. `eq_boundary_constants`). -/
@[expose] def optimalStabilityMargin (a b q r γ δ : ℝ) : ℝ :=
  (1 - δ / 2) - |a + b * optimalGain a b q r γ|

/-- Defining formula for `optimalStabilityMargin`. -/
theorem optimalStabilityMargin_def (a b q r γ δ : ℝ) :
    optimalStabilityMargin a b q r γ δ =
      (1 - δ / 2) - |a + b * optimalGain a b q r γ| := rfl

/-- Positivity of `optimalStabilityMargin a b q r γ δ` when `0 < δ < δ₀` and
`|a + b * K⋆| ≤ 1 - δ₀`. -/
theorem optimalStabilityMargin_pos {a b q r γ δ δ₀ : ℝ}
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀) :
    0 < optimalStabilityMargin a b q r γ δ := by
  rw [optimalStabilityMargin_def]
  linarith

/-- Uniform inward curvature bound `R_max = r + γ b^2 P_max` on `safeSet a b δ`
(Eq. `eq_boundary_constants`). -/
@[expose] def maxInwardRate (a b q r γ δ : ℝ) : ℝ :=
  r + γ * b ^ 2 * maxValueBound a b q r γ δ

/-- Defining formula for `maxInwardRate`. -/
theorem maxInwardRate_def (a b q r γ δ : ℝ) :
    maxInwardRate a b q r γ δ = r + γ * b ^ 2 * maxValueBound a b q r γ δ := rfl

/-- Nonnegativity of `maxInwardRate a b q r γ δ`. -/
theorem maxInwardRate_nonneg {a b q r γ δ : ℝ}
    (hq : 0 ≤ q) (hr : 0 ≤ r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    0 ≤ maxInwardRate a b q r γ δ := by
  rw [maxInwardRate_def, maxValueBound_def, maxStageCost_def]
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
  have hd0 : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by nlinarith
  positivity

/-- Strict positivity of `maxInwardRate a b q r γ δ` when `0 < r`. -/
theorem maxInwardRate_pos {a b q r γ δ : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2) :
    0 < maxInwardRate a b q r γ δ := by
  rw [maxInwardRate_def, maxValueBound_def, maxStageCost_def]
  have hM0 : 0 < 1 - δ / 2 := by linarith
  have hM1 : 1 - δ / 2 < 1 := by linarith
  have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
  have hd0 : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by nlinarith
  positivity

/-- Positivity of `benignBackboneFrac s S V β ε` when `0 < V`, `0 < β`, `s < S`, and `ε < 1`. -/
theorem benignBackboneFrac_pos {s S V β ε : ℝ}
    (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε1 : ε < 1) :
    0 < benignBackboneFrac s S V β ε := by
  rw [benignBackboneFrac_def]
  have hcdf_sS : 0 < stdGaussianCDF S - stdGaussianCDF s :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hsS)
  have h0_cdf : stdGaussianCDF 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_Vβ : 0 < 2 * stdGaussianCDF (V * β) - 1 := by
    have : 1 / 2 < stdGaussianCDF (V * β) := by
      rw [← h0_cdf]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero (mul_pos hV hβ)
    linarith
  have h1ε : 0 < 1 - ε := sub_pos.mpr hε1
  positivity

/-- Positivity of `benignMassLower s S V β ε`. -/
theorem benignMassLower_pos {s S V β ε : ℝ}
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε1 : ε < 1) :
    0 < benignMassLower s S V β ε := by
  rw [benignMassLower_def, benignTau_def]
  have hfrac := benignBackboneFrac_pos hsS hV hβ hε1
  have hτ : 0 < s * Real.sqrt β := mul_pos hs0 (Real.sqrt_pos.mpr hβ)
  positivity

/-- Positivity of `benignGradSumBound α_K Δ_max C_grad s S V β ε`. -/
theorem benignGradSumBound_pos {α_K Δ_max C_grad s S V β ε : ℝ}
    (hα_K : 0 < α_K) (hΔ : 0 < Δ_max) (hC : 0 < C_grad)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε1 : ε < 1) :
    0 < benignGradSumBound α_K Δ_max C_grad s S V β ε := by
  rw [benignGradSumBound_def]
  have hlam := benignMassLower_pos hs0 hsS hV hβ hε1
  have hsqrt : 0 < Real.sqrt (C_grad * Δ_max) := Real.sqrt_pos.mpr (mul_pos hC hΔ)
  positivity

/-- Positivity of `benignTotalMassBound α_K Δ_max C_grad s S V β ε`. -/
theorem benignTotalMassBound_pos {α_K Δ_max C_grad s S V β ε : ℝ}
    (hβ : 0 < β) (hε0 : 0 ≤ ε) :
    0 < benignTotalMassBound α_K Δ_max C_grad s S V β ε := by
  rw [benignTotalMassBound_def, benignInitRadiusSq_def]
  positivity

/-! ### Definition 1: Benign initialization scale and admissible step sizes -/

/-- **Definition 1 (`definition_admissible_step_sizes`)**: scale and boundary conditions on
`(β, M_w, M_v)` ensuring sign stability, bounded activation-crossing mass, and safe-set invariance:
`e^B B < 1`, `e^B B R_c ≤ τ / 2`, `2 √2 Ξ_* ≤ λ_* / 4`, and
`2 √2 |b| G_max Ξ_* ≤ minSecondMoment σ₁Sq σ₂Sq * r * λ_* * ζ`. -/
@[expose] def IsBenignScale
    (a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) : Prop :=
  let τ := benignTau s β
  let lamStar := benignMassLower s S V β ε
  let B := benignGradSumBound α_K Δ_max C_grad s S V β ε
  let R_c := benignBackboneRadius S V β
  let Xi_star := crossingMassBound B M_w M_v
  let ζ := optimalStabilityMargin a b q r γ δ
  0 < β ∧
    Real.exp B * B < 1 ∧
    Real.exp B * B * R_c ≤ τ / 2 ∧
    2 * Real.sqrt 2 * Xi_star ≤ lamStar / 4 ∧
    2 * Real.sqrt 2 * |b| * G_max * Xi_star ≤ minSecondMoment σ₁Sq σ₂Sq * r * lamStar * ζ

/-- Defining formula for `IsBenignScale`. -/
theorem isBenignScale_def
    (a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) :
    IsBenignScale a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v =
      (let τ := benignTau s β
      let lamStar := benignMassLower s S V β ε
      let B := benignGradSumBound α_K Δ_max C_grad s S V β ε
      let R_c := benignBackboneRadius S V β
      let Xi_star := crossingMassBound B M_w M_v
      let ζ := optimalStabilityMargin a b q r γ δ
      0 < β ∧
        Real.exp B * B < 1 ∧
        Real.exp B * B * R_c ≤ τ / 2 ∧
        2 * Real.sqrt 2 * Xi_star ≤ lamStar / 4 ∧
        2 * Real.sqrt 2 * |b| * G_max * Xi_star ≤
          minSecondMoment σ₁Sq σ₂Sq * r * lamStar * ζ) := rfl

/-- Characterization of `IsBenignScale`. -/
@[simp, grind =]
theorem isBenignScale_iff
    (a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) :
    IsBenignScale a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε M_w M_v ↔
      (let τ := benignTau s β
      let lamStar := benignMassLower s S V β ε
      let B := benignGradSumBound α_K Δ_max C_grad s S V β ε
      let R_c := benignBackboneRadius S V β
      let Xi_star := crossingMassBound B M_w M_v
      let ζ := optimalStabilityMargin a b q r γ δ
      0 < β ∧
        Real.exp B * B < 1 ∧
        Real.exp B * B * R_c ≤ τ / 2 ∧
        2 * Real.sqrt 2 * Xi_star ≤ lamStar / 4 ∧
        2 * Real.sqrt 2 * |b| * G_max * Xi_star ≤
          minSecondMoment σ₁Sq σ₂Sq * r * lamStar * ζ) := Iff.rfl

/-- Width-free admissible step-size cap `η₀(β)` from Eq. (`eq_admissible_step`). -/
@[expose] def admissibleStepCap
    (a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) : ℝ :=
  let lamStar := benignMassLower s S V β ε
  let G_star := benignTotalMassBound α_K Δ_max C_grad s S V β ε
  let C_star := benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v
  let d₀ := 1 - γ * (1 - δ / 2) ^ 2
  let R_max := maxInwardRate a b q r γ δ
  min (1 / G_max)
    (min (1 / (lamStar * α_K))
      (min (lamStar / (4 * C_star))
        (d₀ / (3 * totalSecondMoment σ₁Sq σ₂Sq * R_max * G_star))))

/-- Defining formula for `admissibleStepCap`. -/
theorem admissibleStepCap_def
    (a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v : ℝ) :
    admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v =
      let lamStar := benignMassLower s S V β ε
      let G_star := benignTotalMassBound α_K Δ_max C_grad s S V β ε
      let C_star := benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v
      let d₀ := 1 - γ * (1 - δ / 2) ^ 2
      let R_max := maxInwardRate a b q r γ δ
      min (1 / G_max)
        (min (1 / (lamStar * α_K))
          (min (lamStar / (4 * C_star))
            (d₀ / (3 * totalSecondMoment σ₁Sq σ₂Sq * R_max * G_star)))) := rfl

/-- **Definition 1 (`definition_admissible_step_sizes`)**: step size `η` is admissible if `0 < η`
and `η ≤ admissibleStepCap ...`. -/
@[expose] def IsAdmissibleStepSize
    (a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ) : Prop :=
  0 < η ∧
    η ≤ admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v

/-- Defining formula for `IsAdmissibleStepSize`. -/
theorem isAdmissibleStepSize_def
    (a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ) :
    IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η =
      (0 < η ∧
        η ≤
          admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
            M_v) := rfl

/-- Characterization of `IsAdmissibleStepSize`. -/
@[simp, grind =]
theorem isAdmissibleStepSize_iff
    (a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ) :
    IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η ↔
      0 < η ∧
        η ≤
          admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w
            M_v := Iff.rfl

/-- Strict positivity of `admissibleStepCap`, showing the set of admissible step sizes `(0, η₀]`
is nonempty. -/
theorem admissibleStepCap_pos
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v : ℝ}
    (hq : 0 ≤ q) (hr : 0 < r) (hγ0 : 0 ≤ γ) (hγ1 : γ < 1) (hδ0 : 0 < δ) (hδ2 : δ < 2)
    (hσD : 0 < σ₁Sq + σ₂Sq) (hG_max : 0 < G_max) (hL_K : 0 ≤ L_K) (hα_K : 0 < α_K)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 ≤ ε) (hε1 : ε < 1) :
    0 < admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v := by
  rw [admissibleStepCap_def]
  have hlam : 0 < benignMassLower s S V β ε := benignMassLower_pos hs0 hsS hV hβ hε1
  have hG_star : 0 < benignTotalMassBound α_K Δ_max C_grad s S V β ε :=
    benignTotalMassBound_pos hβ hε0
  have hC_star :
      0 < benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v := by
    rw [benignSecondOrderConst_def]
    have hterm1 : 0 < (1 / 2 : ℝ) * benignTotalMassBound α_K Δ_max C_grad s S V β ε * G_max := by
      positivity
    have hterm2 : 0 ≤ (L_K / 2) * benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v ^ 2 := by
      positivity
    linarith
  have hd₀ : 0 < 1 - γ * (1 - δ / 2) ^ 2 := by
    have hM0 : 0 < 1 - δ / 2 := by linarith
    have hM1 : 1 - δ / 2 < 1 := by linarith
    have hM2 : (1 - δ / 2) ^ 2 ≤ 1 := by nlinarith
    nlinarith
  have hR_max : 0 < maxInwardRate a b q r γ δ := maxInwardRate_pos hq hr hγ0 hγ1 hδ0 hδ2
  have htot : 0 < totalSecondMoment σ₁Sq σ₂Sq := by rw [totalSecondMoment_def]; exact hσD
  exact lt_min (by positivity) (lt_min (by positivity) (lt_min (by positivity) (by positivity)))

/-- Positivity of an admissible step size. -/
theorem IsAdmissibleStepSize.pos
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    0 < η :=
  hη.1

/-- First cap from `IsAdmissibleStepSize`: `η * G_max ≤ 1`. -/
theorem IsAdmissibleStepSize.mul_maxGrad_le_one
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hG_max : 0 < G_max)
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    η * G_max ≤ 1 := by
  have hle : η ≤ 1 / G_max := hη.2.trans (min_le_left _ _)
  exact (le_div_iff₀ hG_max).mp hle

/-- Second cap from `IsAdmissibleStepSize`: `η * benignMassLower s S V β ε * α_K ≤ 1`. -/
theorem IsAdmissibleStepSize.mul_massLower_mul_pl_le_one
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hlam : 0 < benignMassLower s S V β ε) (hα_K : 0 < α_K)
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    η * benignMassLower s S V β ε * α_K ≤ 1 := by
  have hle : η ≤ 1 / (benignMassLower s S V β ε * α_K) :=
    hη.2.trans ((min_le_right _ _).trans (min_le_left _ _))
  rw [mul_assoc]
  exact (le_div_iff₀ (mul_pos hlam hα_K)).mp hle

/-- Third cap from `IsAdmissibleStepSize`:
`η * benignSecondOrderConst ... ≤ benignMassLower s S V β ε / 4`. -/
theorem IsAdmissibleStepSize.mul_secondOrderConst_le
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hC_star : 0 < benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v)
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    η * benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v ≤
      benignMassLower s S V β ε / 4 := by
  have hle :
      η ≤ benignMassLower s S V β ε /
        (4 * benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v) :=
    hη.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_left _ _)))
  have hmul := (le_div_iff₀ (by positivity :
    0 < 4 * benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v)).mp hle
  linarith

/-- Fourth cap from `IsAdmissibleStepSize`:
`3 * η * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ * benignTotalMassBound ... /
  (1 - γ * (1 - δ / 2) ^ 2) ≤ 1`. -/
theorem IsAdmissibleStepSize.three_mul_totalSecondMoment_le
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hd₀ : 0 < 1 - γ * (1 - δ / 2) ^ 2) (hσD : 0 < totalSecondMoment σ₁Sq σ₂Sq)
    (hR : 0 < maxInwardRate a b q r γ δ)
    (hG_star : 0 < benignTotalMassBound α_K Δ_max C_grad s S V β ε)
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    3 * η * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ *
        benignTotalMassBound α_K Δ_max C_grad s S V β ε / (1 - γ * (1 - δ / 2) ^ 2) ≤ 1 := by
  have hle :
      η ≤ (1 - γ * (1 - δ / 2) ^ 2) /
        (3 * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ *
          benignTotalMassBound α_K Δ_max C_grad s S V β ε) :=
    hη.2.trans ((min_le_right _ _).trans ((min_le_right _ _).trans (min_le_right _ _)))
  have hden : 0 < 3 * totalSecondMoment σ₁Sq σ₂Sq * maxInwardRate a b q r γ δ *
      benignTotalMassBound α_K Δ_max C_grad s S V β ε := by positivity
  have hmul := (le_div_iff₀ hden).mp hle
  rw [div_le_one hd₀]
  linarith

private lemma integral_sq_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 2 ∂gaussianReal 0 1 = 1 := by
  simpa using (TauCeti.Probability.integral_sq_gaussianReal 0 1)

private lemma sq_mul_stdGaussianCDF_sub_le_half {s S : ℝ} (hs0 : 0 < s) :
    s ^ 2 * (stdGaussianCDF S - stdGaussianCDF s) ≤ 1 / 2 := by
  let γ : Measure ℝ := gaussianReal 0 1
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  let A : Set ℝ := Iic (-s) ∪ Ioi s
  have hA_meas : MeasurableSet A := measurableSet_Iic.union measurableSet_Ioi
  have hdisj : Disjoint (Iic (-s)) (Ioi s) := by
    rw [Set.disjoint_iff]
    intro x ⟨hx1, hx2⟩
    rw [mem_Iic] at hx1
    rw [mem_Ioi] at hx2
    linarith
  let ind : ℝ → ℝ := A.indicator fun _ ↦ s ^ 2
  have hind_int : Integrable ind γ := (integrable_const (s ^ 2)).indicator hA_meas
  have hpt : ∀ x : ℝ, ind x ≤ x ^ 2 := by
    intro x
    dsimp [ind, A]
    by_cases hx : x ∈ Iic (-s) ∪ Ioi s
    · rw [Set.indicator_of_mem hx]
      rcases hx with hx1 | hx2
      · rw [mem_Iic] at hx1
        have hle : s ≤ -x := by linarith
        nlinarith
      · rw [mem_Ioi] at hx2
        nlinarith
    · rw [Set.indicator_of_notMem hx]
      exact sq_nonneg x
  have hint_le : (∫ x : ℝ, ind x ∂γ) ≤ ∫ x : ℝ, x ^ 2 ∂γ :=
    integral_mono hind_int hsq_int hpt
  rw [integral_sq_gaussianReal_zero_one] at hint_le
  have hind_val : (∫ x : ℝ, ind x ∂γ) = s ^ 2 * (γ.real (Iic (-s)) + γ.real (Ioi s)) := by
    dsimp [ind]
    rw [integral_indicator hA_meas, setIntegral_const, smul_eq_mul, mul_comm,
      measureReal_union hdisj measurableSet_Ioi]
  have hIic_neg : γ.real (Iic (-s)) = 1 - stdGaussianCDF s := by
    rw [← stdGaussianCDF_eq_real (-s), stdGaussianCDF_neg]
  have hIoi_pos : γ.real (Ioi s) = 1 - stdGaussianCDF s := by
    have huniv : γ.real (Iic s) + γ.real (Ioi s) = 1 := by
      rw [← measureReal_union (Set.Iic_disjoint_Ioi le_rfl) measurableSet_Ioi,
        Iic_union_Ioi, probReal_univ]
    rw [← stdGaussianCDF_eq_real s] at huniv
    linarith
  have h2 : 2 * s ^ 2 * (1 - stdGaussianCDF s) ≤ 1 := by
    rw [hind_val, hIic_neg, hIoi_pos] at hint_le
    linarith
  have hS_le : stdGaussianCDF S - stdGaussianCDF s ≤ 1 - stdGaussianCDF s := by
    linarith [stdGaussianCDF_le_one S]
  nlinarith [sq_nonneg s]

/-- **Automatic contraction interval (`main.tex`, line 701)**: under any admissible step size `η`
(and `α_K ≤ L_K`), the third step-size cap forces `η λ_* α_K ≤ 2 / 9`, so
`7 / 9 ≤ benignRate α_K s S V β η ε < 1`. -/
theorem benignRate_ge_seven_ninths_and_lt_one
    {a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η : ℝ}
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hα_K : 0 < α_K) (hα_le : α_K ≤ L_K)
    (hG_max : 0 < G_max) (hMw : 0 ≤ M_w) (hMv : 0 ≤ M_v)
    (hη :
      IsAdmissibleStepSize a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v η) :
    7 / 9 ≤ benignRate α_K s S V β η ε ∧ benignRate α_K s S V β η ε < 1 := by
  set lamStar := benignMassLower s S V β ε
  set G_star := benignTotalMassBound α_K Δ_max C_grad s S V β ε
  set B := benignGradSumBound α_K Δ_max C_grad s S V β ε
  set L_star := benignDriftLip α_K Δ_max C_grad s S V β ε M_w M_v
  set C_star := benignSecondOrderConst G_max L_K α_K Δ_max C_grad s S V β ε M_w M_v
  have hlam_pos : 0 < lamStar := benignMassLower_pos hs0 hsS hV hβ hε1
  have hG_pos : 0 < G_star := benignTotalMassBound_pos hβ hε0.le
  have hlam_lt_G : lamStar < G_star := by
    have hsq_cdf := sq_mul_stdGaussianCDF_sub_le_half (S := S) hs0
    have hcdf_Vβ_le1 : 2 * stdGaussianCDF (V * β) - 1 ≤ 1 := by
      linarith [stdGaussianCDF_le_one (V * β)]
    have hcdf_sS_nn : 0 ≤ stdGaussianCDF S - stdGaussianCDF s :=
      sub_nonneg.mpr (monotone_stdGaussianCDF hsS.le)
    have hcdf_Vβ_pos : 0 ≤ 2 * stdGaussianCDF (V * β) - 1 := by
      have h0 : stdGaussianCDF 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
      have h1 : 1 / 2 ≤ stdGaussianCDF (V * β) := by
        rw [← h0]
        exact monotone_stdGaussianCDF (mul_pos hV hβ).le
      linarith
    have h1ε_pos : 0 < 1 - ε := sub_pos.mpr hε1
    have hlam_le : lamStar ≤ (1 - ε) * β / 8 := by
      dsimp [lamStar]
      rw [benignMassLower_def, benignBackboneFrac_def, benignTau_def, mul_pow,
        Real.sq_sqrt hβ.le]
      have h1 : (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF (V * β) - 1) *
          (s ^ 2 * β) ≤ (stdGaussianCDF S - stdGaussianCDF s) * 1 * (s ^ 2 * β) := by
        gcongr
      have h2 : (1 - ε) * ((stdGaussianCDF S - stdGaussianCDF s) * 1 * (s ^ 2 * β)) / 4 =
          (1 - ε) * β * (s ^ 2 * (stdGaussianCDF S - stdGaussianCDF s)) / 4 := by ring
      have h3 : (1 - ε) * β * (s ^ 2 * (stdGaussianCDF S - stdGaussianCDF s)) ≤
          (1 - ε) * β * (1 / 2 : ℝ) :=
        mul_le_mul_of_nonneg_left hsq_cdf (by positivity)
      linarith [mul_le_mul_of_nonneg_left h1 h1ε_pos.le]
    have hlam_lt_half : lamStar < β / 2 := by
      have hle_beta : (1 - ε) * β ≤ β := mul_le_of_le_one_left hβ.le (by linarith)
      linarith
    have hR_gt : β < benignInitRadiusSq β ε := by
      rw [benignInitRadiusSq_def]
      have hinv : 0 < (1 + ε) * (β ^ 2)⁻¹ := by positivity
      have hεβ : 0 < ε * β := mul_pos hε0 hβ
      linarith
    have hB_nn : 0 ≤ B := by
      dsimp [B]
      rw [benignGradSumBound_def]
      exact div_nonneg (mul_nonneg zero_le_two (Real.sqrt_nonneg _)) (mul_pos hlam_pos hα_K).le
    have hexp_ge1 : 1 ≤ Real.exp (2 * B) := Real.one_le_exp (by positivity)
    have hG_gt : β < G_star := by
      dsimp [G_star]
      rw [benignTotalMassBound_def]
      exact hR_gt.trans_le (le_mul_of_one_le_left (by rw [benignInitRadiusSq_def]; positivity)
        hexp_ge1)
    linarith
  have hL_ge : (3 / 2 : ℝ) * G_star ≤ L_star := by
    dsimp [L_star]
    rw [benignDriftLip_def]
    have hXi_nn : 0 ≤ crossingMassBound B M_w M_v := by
      rw [crossingMassBound_def]
      exact mul_nonneg (Real.exp_pos _).le (add_nonneg hMw hMv)
    linarith [mul_nonneg (by positivity : 0 ≤ 2 * Real.sqrt 2) hXi_nn]
  have hC_gt : (9 / 8 : ℝ) * α_K * lamStar ^ 2 < C_star := by
    have hL_sq : (9 / 4 : ℝ) * G_star ^ 2 ≤ L_star ^ 2 := by
      have h1 : ((3 / 2 : ℝ) * G_star) ^ 2 ≤ L_star ^ 2 :=
        sq_le_sq' (by linarith) hL_ge
      linarith
    have hG_sq : lamStar ^ 2 ≤ G_star ^ 2 := sq_le_sq' (by linarith) hlam_lt_G.le
    have hterm2 : (9 / 8 : ℝ) * α_K * lamStar ^ 2 ≤ (L_K / 2) * L_star ^ 2 := by
      calc
        (9 / 8 : ℝ) * α_K * lamStar ^ 2 ≤ (9 / 8 : ℝ) * α_K * G_star ^ 2 := by gcongr
        _ ≤ (9 / 8 : ℝ) * L_K * G_star ^ 2 := by gcongr
        _ = (L_K / 2) * ((9 / 4 : ℝ) * G_star ^ 2) := by ring
        _ ≤ (L_K / 2) * L_star ^ 2 := mul_le_mul_of_nonneg_left hL_sq (by linarith)
    have hterm1 : 0 < (1 / 2 : ℝ) * G_star * G_max := by positivity
    dsimp [C_star]
    rw [benignSecondOrderConst_def]
    linarith
  have hC_pos : 0 < C_star := (by positivity : 0 < (9 / 8 : ℝ) * α_K * lamStar ^ 2).trans hC_gt
  have hη_cap := hη.mul_secondOrderConst_le hC_pos
  have hη_pos : 0 < η := hη.pos
  have hη_mul : η * ((9 / 8 : ℝ) * α_K * lamStar ^ 2) ≤ lamStar / 4 := by
    have h1 : η * ((9 / 8 : ℝ) * α_K * lamStar ^ 2) ≤ η * C_star :=
      mul_le_mul_of_nonneg_left hC_gt.le hη_pos.le
    exact h1.trans hη_cap
  have hrate_prod : η * lamStar * α_K ≤ 2 / 9 := by
    have hmul : (9 / 2 : ℝ) * lamStar * (η * lamStar * α_K) ≤ lamStar := by
      linarith [show (9 / 2 : ℝ) * lamStar * (η * lamStar * α_K) =
        4 * (η * ((9 / 8 : ℝ) * α_K * lamStar ^ 2)) by ring]
    have hdiv := (mul_le_mul_of_nonneg_right hmul (inv_nonneg.mpr hlam_pos.le))
    have hlam_ne : lamStar ≠ 0 := hlam_pos.ne'
    have hlhs : (9 / 2 : ℝ) * lamStar * (η * lamStar * α_K) * lamStar⁻¹ =
        (9 / 2 : ℝ) * (η * lamStar * α_K) := by
      field_simp [hlam_ne]
    have hrhs : lamStar * lamStar⁻¹ = 1 := mul_inv_cancel₀ hlam_ne
    rw [hlhs, hrhs] at hdiv
    linarith
  rw [benignRate_def]
  have hpos_prod : 0 < η * lamStar * α_K := by positivity
  exact ⟨by linarith, by linarith⟩

/-! ### Asymptotics and Proposition 2 (`proposition_benign_width_choice`) -/

private lemma integral_pow_four_gaussianReal_zero_one :
    ∫ x : ℝ, x ^ 4 ∂gaussianReal 0 1 = 3 := by
  have h := TauCeti.Probability.centralMoment_id_two_mul_gaussianReal 0 1 2
  simp only [centralMoment, NNReal.coe_one] at h
  norm_num [Nat.doubleFactorial] at h
  exact h

private lemma integrable_pow_four_gaussianReal_zero_one :
    Integrable (fun x : ℝ ↦ x ^ 4) (gaussianReal 0 1) := by
  have h := (memLp_id_gaussianReal (μ := 0) (v := 1) 4).integrable_norm_rpow
    (by norm_num) (by norm_num)
  refine h.congr (Eventually.of_forall fun x ↦ ?_)
  dsimp only [id_def]
  have h1 : ‖x‖ ^ ((4 : ℕ) : ℝ) = |x| ^ (4 : ℕ) := by
    rw [Real.norm_eq_abs, Real.rpow_natCast]
  have h2 : |x| ^ (4 : ℕ) = x ^ 4 := by
    calc
      |x| ^ (4 : ℕ) = (|x| ^ 2) ^ 2 := by ring
      _ = (x ^ 2) ^ 2 := by rw [sq_abs]
      _ = x ^ 4 := by ring
  exact h1.trans h2

private lemma integral_snd_gaussianReal_zero_one {f : ℝ → ℝ}
    (hf : Integrable f (gaussianReal 0 1)) :
    (∫ p : ℝ × ℝ, f p.2 ∂((gaussianReal 0 1).prod (gaussianReal 0 1))) =
      ∫ y : ℝ, f y ∂gaussianReal 0 1 := by
  rw [MeasureTheory.integral_prod _ (hf.comp_snd (μ := gaussianReal 0 1))]
  simp

private lemma expectedBadMassW_le_of_nonneg {β τ_w : ℝ} (hβ : 0 < β) :
    expectedBadMassW ((β ^ 2)⁻¹) β τ_w ≤ τ_w ^ 2 + (β ^ 2)⁻¹ := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ₂ : Measure (ℝ × ℝ) := γ.prod γ
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have hw_int : Integrable (fun p : ℝ × ℝ ↦ β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2) γ₂ :=
    ((hsq_int.const_mul β).comp_fst (ν := γ)).add
      ((hsq_int.const_mul ((β ^ 2)⁻¹)).comp_snd (μ := γ))
  have hdom_int : Integrable (fun p : ℝ × ℝ ↦ τ_w ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2) γ₂ :=
    (integrable_const (τ_w ^ 2)).add ((hsq_int.const_mul ((β ^ 2)⁻¹)).comp_snd (μ := γ))
  have hint_lhs : Integrable
      (fun p : ℝ × ℝ ↦ if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0)
      γ₂ := by
    refine hw_int.mono'
      (Measurable.ite (measurableSet_le (by fun_prop) measurable_const)
        (by fun_prop) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_zero]
      positivity
  have hpt : ∀ p : ℝ × ℝ,
      (if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0) ≤
        τ_w ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 := by
    intro p
    split_ifs with hp
    · have hp_sq : p.1 ^ 2 ≤ (τ_w / Real.sqrt β) ^ 2 := by
        rw [← sq_abs p.1]
        exact sq_le_sq' (by linarith [abs_nonneg p.1]) hp
      have hβp : β * p.1 ^ 2 ≤ τ_w ^ 2 := by
        calc
          β * p.1 ^ 2 ≤ β * (τ_w / Real.sqrt β) ^ 2 := mul_le_mul_of_nonneg_left hp_sq hβ.le
          _ = β * (τ_w ^ 2 / β) := by rw [div_pow, Real.sq_sqrt hβ.le]
          _ = τ_w ^ 2 := mul_div_cancel₀ _ hβ.ne'
      linarith
    · positivity
  rw [expectedBadMassW_def]
  calc
    ∫ p : ℝ × ℝ, (if |p.1| ≤ τ_w / Real.sqrt β then β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0)
        ∂γ₂ ≤ ∫ p : ℝ × ℝ, (τ_w ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2) ∂γ₂ :=
      integral_mono hint_lhs hdom_int hpt
    _ = τ_w ^ 2 + (β ^ 2)⁻¹ := by
      have hsnd : (∫ p : ℝ × ℝ, p.2 ^ 2 ∂γ₂) = 1 :=
        (integral_snd_gaussianReal_zero_one hsq_int).trans integral_sq_gaussianReal_zero_one
      rw [integral_add (integrable_const _) ((hsq_int.const_mul ((β ^ 2)⁻¹)).comp_snd (μ := γ)),
        integral_const, probReal_univ, one_smul, integral_const_mul, hsnd]
      ring

private lemma expectedBadMassV_le_of_pos {β V : ℝ} (hβ : 0 < β) (hV : 0 < V) :
    expectedBadMassV ((β ^ 2)⁻¹) β V ≤ (1 + 3 * (β ^ 2)⁻¹ * β⁻¹) / (V ^ 2 * β) := by
  let γ : Measure ℝ := gaussianReal 0 1
  let γ₂ : Measure (ℝ × ℝ) := γ.prod γ
  have hsq_int : Integrable (fun x : ℝ ↦ x ^ 2) γ :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  have h4_int : Integrable (fun x : ℝ ↦ x ^ 4) γ := integrable_pow_four_gaussianReal_zero_one
  have hw_int : Integrable (fun p : ℝ × ℝ ↦ β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2) γ₂ :=
    ((hsq_int.const_mul β).comp_fst (ν := γ)).add
      ((hsq_int.const_mul ((β ^ 2)⁻¹)).comp_snd (μ := γ))
  let dom : ℝ × ℝ → ℝ := fun p ↦
    (1 / (V ^ 2 * β)) * (p.1 ^ 2 * p.2 ^ 2) + ((β ^ 2)⁻¹ ^ 2 / V ^ 2) * p.2 ^ 4
  have hdom_int : Integrable dom γ₂ :=
    ((hsq_int.mul_prod hsq_int).const_mul _).add
      ((h4_int.comp_snd (μ := γ)).const_mul ((β ^ 2)⁻¹ ^ 2 / V ^ 2))
  have hint_lhs : Integrable
      (fun p : ℝ × ℝ ↦ if V / Real.sqrt ((β ^ 2)⁻¹) < |p.2| then
        β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0) γ₂ := by
    refine hw_int.mono'
      (Measurable.ite (measurableSet_lt measurable_const (by fun_prop))
        (by fun_prop) measurable_const).aestronglyMeasurable
      (Eventually.of_forall fun p ↦ ?_)
    split_ifs
    · rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    · rw [norm_zero]
      positivity
  have hpt : ∀ p : ℝ × ℝ,
      (if V / Real.sqrt ((β ^ 2)⁻¹) < |p.2| then
        β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0) ≤ dom p := by
    intro p
    split_ifs with hp
    · have hsβ : Real.sqrt ((β ^ 2)⁻¹) = β⁻¹ := by
        rw [Real.sqrt_inv, Real.sqrt_sq hβ.le]
      rw [hsβ, div_inv_eq_mul] at hp
      have h1_le : 1 ≤ p.2 ^ 2 / (V * β) ^ 2 := by
        rw [one_le_div (by positivity), ← sq_abs p.2]
        exact sq_le_sq' (by linarith [abs_nonneg p.2, mul_pos hV hβ]) hp.le
      calc
        β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2
            ≤ (β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2) * (p.2 ^ 2 / (V * β) ^ 2) :=
              le_mul_of_one_le_right (by positivity) h1_le
        _ = dom p := by
              dsimp [dom]
              field_simp [hV.ne', hβ.ne']
    · dsimp [dom]; positivity
  rw [expectedBadMassV_def]
  calc
    ∫ p : ℝ × ℝ, (if V / Real.sqrt ((β ^ 2)⁻¹) < |p.2| then
        β * p.1 ^ 2 + (β ^ 2)⁻¹ * p.2 ^ 2 else 0) ∂γ₂
      ≤ ∫ p : ℝ × ℝ, dom p ∂γ₂ := integral_mono hint_lhs hdom_int hpt
    _ = (1 + 3 * (β ^ 2)⁻¹ * β⁻¹) / (V ^ 2 * β) := by
      have hprod_int : (∫ p : ℝ × ℝ, p.1 ^ 2 * p.2 ^ 2 ∂γ₂) = 1 := by
        rw [integral_prod_mul (f := fun x : ℝ ↦ x ^ 2) (g := fun y : ℝ ↦ y ^ 2),
          integral_sq_gaussianReal_zero_one, mul_one]
      have h4_snd : (∫ p : ℝ × ℝ, p.2 ^ 4 ∂γ₂) = 3 :=
        (integral_snd_gaussianReal_zero_one h4_int).trans integral_pow_four_gaussianReal_zero_one
      dsimp [dom]
      rw [integral_add ((hsq_int.mul_prod hsq_int).const_mul _)
          ((h4_int.comp_snd (μ := γ)).const_mul _),
        integral_const_mul, integral_const_mul, hprod_int, h4_snd]
      field_simp [hV.ne', hβ.ne']

/-- **Proposition 2 (`proposition_benign_width_choice`), asymptotic vanishing of `𝔼[𝓜_w]`**:
under `α = β^{-2}` and `τ_w = badWThreshold (B(β)) V`, `expectedBadMassW (β^{-2}) β τ_w → 0`
as `β → ∞`. -/
theorem tendsto_expectedBadMassW_zero {α_K Δ_max C_grad s S V ε : ℝ}
    (hα_K : 0 < α_K) (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hε1 : ε < 1) :
    Tendsto (fun β : ℝ ↦
      expectedBadMassW ((β ^ 2)⁻¹) β
        (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V))
      atTop (nhds 0) := by
  have hcdf_sS : 0 < stdGaussianCDF S - stdGaussianCDF s :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hsS)
  have h0_cdf : stdGaussianCDF 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_V1 : 0 < 2 * stdGaussianCDF V - 1 := by
    have : 1 / 2 < stdGaussianCDF V := by
      rw [← h0_cdf]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hV
    linarith
  let c₀ : ℝ := (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF V - 1)
  have hc₀ : 0 < c₀ := by
    have : 0 < 1 - ε := sub_pos.mpr hε1
    positivity
  let K_B : ℝ := 2 * Real.sqrt (C_grad * Δ_max) / ((c₀ * s ^ 2 / 4) * α_K)
  have hB_le : ∀ᶠ β : ℝ in atTop,
      0 ≤ benignGradSumBound α_K Δ_max C_grad s S V β ε ∧
        benignGradSumBound α_K Δ_max C_grad s S V β ε ≤ K_B * β⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : 0 < β := by linarith
    have hc_ge : c₀ ≤ benignBackboneFrac s S V β ε := by
      dsimp [c₀, benignBackboneFrac]
      have hmono : stdGaussianCDF V ≤ stdGaussianCDF (V * β) :=
        monotone_stdGaussianCDF (le_mul_of_one_le_right hV.le hβ1)
      have h1 : 0 < (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) :=
        mul_pos (sub_pos.mpr hε1) hcdf_sS
      gcongr
    have hlam_ge : (c₀ * s ^ 2 / 4) * β ≤ benignMassLower s S V β ε := by
      rw [benignMassLower, benignTau, mul_pow, Real.sq_sqrt hβ.le]
      have : c₀ * (s ^ 2 * β) ≤ benignBackboneFrac s S V β ε * (s ^ 2 * β) :=
        mul_le_mul_of_nonneg_right hc_ge (by positivity)
      linarith
    have hlam_pos : 0 < (c₀ * s ^ 2 / 4) * β := by positivity
    have hlam_b : 0 < benignMassLower s S V β ε := lt_of_lt_of_le hlam_pos hlam_ge
    refine ⟨by rw [benignGradSumBound]; positivity, ?_⟩
    rw [benignGradSumBound]
    calc
      2 * Real.sqrt (C_grad * Δ_max) / (benignMassLower s S V β ε * α_K)
          ≤ 2 * Real.sqrt (C_grad * Δ_max) / (((c₀ * s ^ 2 / 4) * β) * α_K) := by gcongr
      _ = K_B * β⁻¹ := by
            dsimp [K_B]
            field_simp [hβ.ne', hα_K.ne', hc₀.ne', hs0.ne']
  have hB_lim : Tendsto (fun β : ℝ ↦ benignGradSumBound α_K Δ_max C_grad s S V β ε)
      atTop (nhds 0) := by
    have hlim : Tendsto (fun β : ℝ ↦ K_B * β⁻¹) atTop (nhds 0) := by
      simpa using tendsto_inv_atTop_zero.const_mul K_B
    exact squeeze_zero' (hB_le.mono fun _ h ↦ h.1) (hB_le.mono fun _ h ↦ h.2) hlim
  have hτ_lim : Tendsto
      (fun β : ℝ ↦ badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V)
      atTop (nhds 0) := by
    have hnum : Tendsto (fun β : ℝ ↦
        Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
          benignGradSumBound α_K Δ_max C_grad s S V β ε) atTop (nhds 0) := by
      have := (Real.tendsto_exp_nhds_zero_nhds_one.comp hB_lim).mul hB_lim
      simpa using this
    have hden : Tendsto (fun β : ℝ ↦
        Real.sqrt (1 - Real.exp (2 * benignGradSumBound α_K Δ_max C_grad s S V β ε) *
          benignGradSumBound α_K Δ_max C_grad s S V β ε ^ 2)) atTop (nhds 1) := by
      have h1 : Tendsto (fun β : ℝ ↦
          1 - Real.exp (2 * benignGradSumBound α_K Δ_max C_grad s S V β ε) *
            benignGradSumBound α_K Δ_max C_grad s S V β ε ^ 2) atTop (nhds 1) := by
        have h2B : Tendsto (fun β : ℝ ↦ 2 * benignGradSumBound α_K Δ_max C_grad s S V β ε)
            atTop (nhds 0) := by
          simpa using hB_lim.const_mul 2
        have hsq : Tendsto (fun β : ℝ ↦ benignGradSumBound α_K Δ_max C_grad s S V β ε ^ 2)
            atTop (nhds 0) := by
          simpa using hB_lim.pow 2
        have := (tendsto_const_nhds (x := (1 : ℝ))).sub
          ((Real.tendsto_exp_nhds_zero_nhds_one.comp h2B).mul hsq)
        simpa using this
      simpa using h1.sqrt
    have hdiv := (hnum.div hden one_ne_zero).mul_const V
    simp only [Pi.div_apply, zero_div, zero_mul] at hdiv
    refine hdiv.congr fun β ↦ ?_
    rw [badWThreshold_def]
  have hupper : Tendsto (fun β : ℝ ↦
      badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V ^ 2 + (β ^ 2)⁻¹)
      atTop (nhds 0) := by
    have hβ2 : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹) atTop (nhds 0) :=
      (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
    simpa using (hτ_lim.pow 2).add hβ2
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact expectedBadMassW_nonneg (by positivity) hβ.le _
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact expectedBadMassW_le_of_nonneg hβ

/-- **Proposition 2 (`proposition_benign_width_choice`), asymptotic vanishing of `𝔼[𝓜_v]`**:
under `α = β^{-2}`, `expectedBadMassV (β^{-2}) β V → 0` as `β → ∞`. -/
theorem tendsto_expectedBadMassV_zero {V : ℝ} (hV : 0 < V) :
    Tendsto (fun β : ℝ ↦ expectedBadMassV ((β ^ 2)⁻¹) β V) atTop (nhds 0) := by
  have hupper : Tendsto (fun β : ℝ ↦ (1 + 3 * (β ^ 2)⁻¹ * β⁻¹) / (V ^ 2 * β))
      atTop (nhds 0) := by
    have hnum : Tendsto (fun β : ℝ ↦ 1 + 3 * (β ^ 2)⁻¹ * β⁻¹) atTop (nhds 1) := by
      have h1 : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹ * β⁻¹) atTop (nhds 0) := by
        have hb2 : Tendsto (fun β : ℝ ↦ (β ^ 2)⁻¹) atTop (nhds 0) :=
          (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).inv_tendsto_atTop
        have hmul := hb2.mul tendsto_inv_atTop_zero
        rwa [mul_zero] at hmul
      have h3 := (tendsto_const_nhds (x := (1 : ℝ))).add (h1.const_mul 3)
      rw [mul_zero, add_zero] at h3
      refine h3.congr fun β ↦ by ring
    have hden : Tendsto (fun β : ℝ ↦ V ^ 2 * β) atTop atTop :=
      tendsto_id.const_mul_atTop (by positivity)
    exact hnum.div_atTop hden
  refine squeeze_zero' ?_ ?_ hupper
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact expectedBadMassV_nonneg (by positivity) hβ.le V
  · filter_upwards [eventually_gt_atTop (0 : ℝ)] with β hβ
    exact expectedBadMassV_le_of_pos hβ hV

/-- Strict inequality `𝔼[𝓜_w] < benignMw` (`2 𝔼[𝓜_w]`) whenever `0 < β`, `0 < V`, `0 < B`, and
`e^B B < 1`. -/
theorem expectedBadMassW_lt_benignMw {α_K Δ_max C_grad s S V β ε : ℝ}
    (hβ : 0 < β) (hV : 0 < V)
    (hB_pos : 0 < benignGradSumBound α_K Δ_max C_grad s S V β ε)
    (hBe : Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
      benignGradSumBound α_K Δ_max C_grad s S V β ε < 1) :
    expectedBadMassW ((β ^ 2)⁻¹) β
        (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V) <
      benignMw α_K Δ_max C_grad s S V β ε := by
  set B := benignGradSumBound α_K Δ_max C_grad s S V β ε
  have heB_pos : 0 < Real.exp B * B := mul_pos (Real.exp_pos B) hB_pos
  have heB_sq : Real.exp (2 * B) * B ^ 2 < 1 := by
    have h1 : Real.exp (2 * B) * B ^ 2 = (Real.exp B * B) ^ 2 := by
      rw [mul_pow, show (2 : ℝ) * B = B + B by ring, Real.exp_add]
      ring
    rw [h1]
    nlinarith
  have hden_pos : 0 < Real.sqrt (1 - Real.exp (2 * B) * B ^ 2) :=
    Real.sqrt_pos.mpr (sub_pos.mpr heB_sq)
  have hτ_pos : 0 < badWThreshold B V := by
    rw [badWThreshold_def]
    exact mul_pos (div_pos heB_pos hden_pos) hV
  have hpos := expectedBadMassW_pos (by positivity : 0 < (β ^ 2)⁻¹) hβ hτ_pos
  rw [benignMw_def]
  linarith

/-- Convenience form of `expectedBadMassW_lt_benignMw` deriving `0 < B` from positive problem
parameters. -/
theorem expectedBadMassW_lt_benignMw_of_pos {α_K Δ_max C_grad s S V β ε : ℝ}
    (hα_K : 0 < α_K) (hΔ : 0 < Δ_max) (hC : 0 < C_grad)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hβ : 0 < β) (hε1 : ε < 1)
    (hBe : Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
      benignGradSumBound α_K Δ_max C_grad s S V β ε < 1) :
    expectedBadMassW ((β ^ 2)⁻¹) β
        (badWThreshold (benignGradSumBound α_K Δ_max C_grad s S V β ε) V) <
      benignMw α_K Δ_max C_grad s S V β ε :=
  expectedBadMassW_lt_benignMw hβ hV
    (benignGradSumBound_pos hα_K hΔ hC hs0 hsS hV hβ hε1) hBe

/-- Strict inequality `𝔼[𝓜_v] < benignMv` (`2 𝔼[𝓜_v]`) whenever `0 < β` and `0 ≤ V`. -/
theorem expectedBadMassV_lt_benignMv {β V : ℝ} (hβ : 0 < β) (hV : 0 ≤ V) :
    expectedBadMassV ((β ^ 2)⁻¹) β V < benignMv β V := by
  rw [benignMv_def]
  have hpos := expectedBadMassV_pos (by positivity : 0 < (β ^ 2)⁻¹) hβ hV
  linarith

/-- **Proposition 2 (`proposition_benign_width_choice`)**: for any fixed scalar LQR and schedule
parameters satisfying the assumptions of Theorem 1, there exists `β₀ > 0` such that every
`β ≥ β₀` satisfies `IsBenignScale` with `M_w = benignMw ...` and `M_v = benignMv ...`, and
`0 < admissibleStepCap ...` (so the set of admissible step sizes `(0, η₀(β)]` is nonempty). -/
theorem exists_benign_scale_admissible
    {a b q r γ σ₁Sq σ₂Sq δ δ₀ G_max L_K α_K Δ_max C_grad s S V ε : ℝ}
    (hq : 0 < q) (hr : 0 < r) (hγ0 : 0 < γ) (hγ1 : γ < 1)
    (hδ0 : 0 < δ) (hδ_lt : δ < δ₀) (hopt : |a + b * optimalGain a b q r γ| ≤ 1 - δ₀)
    (hσ₁ : 0 < σ₁Sq) (hσ₂ : 0 < σ₂Sq) (hL_K : 0 < L_K) (hα_K : 0 < α_K)
    (hG_max : 0 < G_max)
    (hs0 : 0 < s) (hsS : s < S) (hV : 0 < V) (hε0 : 0 < ε) (hε1 : ε < 1) :
    ∃ β₀ > 0, ∀ β ≥ β₀,
      IsBenignScale a b q r γ σ₁Sq σ₂Sq δ G_max α_K Δ_max C_grad s S V β ε
        (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) ∧
      0 < admissibleStepCap a b q r γ σ₁Sq σ₂Sq δ G_max L_K α_K Δ_max C_grad s S V β ε
        (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) := by
  have hδ2 : δ < 2 := by
    have hδ₀_le : δ₀ ≤ 1 := by linarith [abs_nonneg (a + b * optimalGain a b q r γ)]
    linarith
  have hζ_pos : 0 < optimalStabilityMargin a b q r γ δ :=
    optimalStabilityMargin_pos hδ0 hδ_lt hopt
  have hmin_pos : 0 < minSecondMoment σ₁Sq σ₂Sq := minSecondMoment_pos hσ₁ hσ₂
  have hσD : 0 < σ₁Sq + σ₂Sq := add_pos hσ₁ hσ₂
  have hcdf_sS : 0 < stdGaussianCDF S - stdGaussianCDF s :=
    sub_pos.mpr (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hsS)
  have h0_cdf : stdGaussianCDF 0 = 1 / 2 := TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero
  have hcdf_V1 : 0 < 2 * stdGaussianCDF V - 1 := by
    have : 1 / 2 < stdGaussianCDF V := by
      rw [← h0_cdf]
      exact TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hV
    linarith
  let c₀ : ℝ := (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) * (2 * stdGaussianCDF V - 1)
  have hc₀ : 0 < c₀ := mul_pos (mul_pos (sub_pos.mpr hε1) hcdf_sS) hcdf_V1
  let K_B : ℝ := 2 * Real.sqrt (C_grad * Δ_max) / ((c₀ * s ^ 2 / 4) * α_K)
  have hKB_nn : 0 ≤ K_B := by positivity
  have hB_bound : ∀ᶠ β : ℝ in atTop,
      0 ≤ benignGradSumBound α_K Δ_max C_grad s S V β ε ∧
        benignGradSumBound α_K Δ_max C_grad s S V β ε ≤ K_B * β⁻¹ := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : 0 < β := by linarith
    have hc_ge : c₀ ≤ benignBackboneFrac s S V β ε := by
      dsimp [c₀, benignBackboneFrac]
      have hmono : stdGaussianCDF V ≤ stdGaussianCDF (V * β) :=
        monotone_stdGaussianCDF (le_mul_of_one_le_right hV.le hβ1)
      have h1 : 0 < (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) :=
        mul_pos (sub_pos.mpr hε1) hcdf_sS
      gcongr
    have hlam_ge : (c₀ * s ^ 2 / 4) * β ≤ benignMassLower s S V β ε := by
      rw [benignMassLower, benignTau, mul_pow, Real.sq_sqrt hβ.le]
      have : c₀ * (s ^ 2 * β) ≤ benignBackboneFrac s S V β ε * (s ^ 2 * β) :=
        mul_le_mul_of_nonneg_right hc_ge (by positivity)
      linarith
    have hlam_pos : 0 < (c₀ * s ^ 2 / 4) * β := by positivity
    have hlam_b : 0 < benignMassLower s S V β ε := lt_of_lt_of_le hlam_pos hlam_ge
    refine ⟨by rw [benignGradSumBound]; positivity, ?_⟩
    rw [benignGradSumBound]
    calc
      2 * Real.sqrt (C_grad * Δ_max) / (benignMassLower s S V β ε * α_K)
          ≤ 2 * Real.sqrt (C_grad * Δ_max) / (((c₀ * s ^ 2 / 4) * β) * α_K) := by gcongr
      _ = K_B * β⁻¹ := by
            dsimp [K_B]
            field_simp [hβ.ne', hα_K.ne', hc₀.ne', hs0.ne']
  have hB_lim : Tendsto (fun β : ℝ ↦ benignGradSumBound α_K Δ_max C_grad s S V β ε)
      atTop (nhds 0) :=
    squeeze_zero' (hB_bound.mono fun _ h ↦ h.1) (hB_bound.mono fun _ h ↦ h.2)
      (by simpa using tendsto_inv_atTop_zero.const_mul K_B)
  have h_eBB_lt1 : ∀ᶠ β : ℝ in atTop,
      Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignGradSumBound α_K Δ_max C_grad s S V β ε < 1 := by
    have h_eBB_lim : Tendsto (fun β : ℝ ↦
        Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
          benignGradSumBound α_K Δ_max C_grad s S V β ε) atTop (nhds 0) := by
      simpa using (Real.tendsto_exp_nhds_zero_nhds_one.comp hB_lim).mul hB_lim
    exact h_eBB_lim.eventually (eventually_lt_nhds zero_lt_one)
  have h_eBB_Rc_le : ∀ᶠ β : ℝ in atTop,
      Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignGradSumBound α_K Δ_max C_grad s S V β ε *
        benignBackboneRadius S V β ≤ benignTau s β / 2 := by
    have hC_Rc : Tendsto (fun β : ℝ ↦
        (Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) * K_B) *
          Real.sqrt (S ^ 2 + V ^ 2)) atTop (nhds (K_B * Real.sqrt (S ^ 2 + V ^ 2))) := by
      simpa using ((Real.tendsto_exp_nhds_zero_nhds_one.comp hB_lim).mul_const K_B).mul_const _
    have h_ev := hC_Rc.eventually
      (eventually_lt_nhds (lt_add_one (K_B * Real.sqrt (S ^ 2 + V ^ 2))))
    let M_const := K_B * Real.sqrt (S ^ 2 + V ^ 2) + 1
    have hM_pos : 0 < M_const := by dsimp [M_const]; positivity
    have h_sqrt_atTop : Tendsto (fun β : ℝ ↦ Real.sqrt β) atTop atTop :=
      tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1 / 2) |>.congr fun x ↦ (Real.sqrt_eq_rpow x).symm
    have h_big_β : ∀ᶠ β : ℝ in atTop, M_const / (s / 2) ≤ Real.sqrt β :=
      h_sqrt_atTop.eventually_ge_atTop _
    filter_upwards [eventually_ge_atTop (1 : ℝ), hB_bound, h_ev, h_big_β]
      with β hβ1 hB hC hβ_large
    have hβ : 0 < β := by linarith
    have hsβ : 0 < Real.sqrt β := Real.sqrt_pos.mpr hβ
    have hRc_le : benignBackboneRadius S V β ≤ Real.sqrt (S ^ 2 + V ^ 2) * Real.sqrt β := by
      rw [benignBackboneRadius, benignUpperW, mul_pow, Real.sq_sqrt hβ.le,
        ← Real.sqrt_mul (by positivity)]
      refine Real.sqrt_le_sqrt ?_
      have : V ^ 2 ≤ V ^ 2 * β := le_mul_of_one_le_right (sq_nonneg V) hβ1
      linarith
    have hB_r := hB.2
    have hRc_nn : 0 ≤ benignBackboneRadius S V β := Real.sqrt_nonneg _
    calc
      Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
          benignGradSumBound α_K Δ_max C_grad s S V β ε *
          benignBackboneRadius S V β
        ≤ Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) * (K_B * β⁻¹) *
            (Real.sqrt (S ^ 2 + V ^ 2) * Real.sqrt β) := by
          gcongr
      _ = ((Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) * K_B) *
            Real.sqrt (S ^ 2 + V ^ 2)) * (β⁻¹ * Real.sqrt β) := by ring
      _ ≤ M_const * 1 := by
          have hinv_sqrt : β⁻¹ * Real.sqrt β ≤ 1 := by
            have : Real.sqrt β ≤ β := by
              calc
                Real.sqrt β ≤ Real.sqrt β * Real.sqrt β := le_mul_of_one_le_right hsβ.le
                  (by rw [← Real.sqrt_one]; exact Real.sqrt_le_sqrt hβ1)
                _ = β := Real.mul_self_sqrt hβ.le
            calc
              β⁻¹ * Real.sqrt β ≤ β⁻¹ * β := mul_le_mul_of_nonneg_left this (by positivity)
              _ = 1 := inv_mul_cancel₀ hβ.ne'
          exact mul_le_mul hC.le hinv_sqrt (by positivity) hM_pos.le
      _ ≤ (s / 2) * Real.sqrt β := by
          rw [mul_one, ← div_le_iff₀' (half_pos hs0)]
          exact hβ_large
      _ = benignTau s β / 2 := by rw [benignTau]; ring
  have hM_tendsto :
      Tendsto (fun β : ℝ ↦ benignMw α_K Δ_max C_grad s S V β ε + benignMv β V)
        atTop (nhds 0) := by
    have hMw_lim :=
      (tendsto_expectedBadMassW_zero (Δ_max := Δ_max) (C_grad := C_grad) hα_K hs0 hsS hV
        hε1).const_mul 2
    have hMv_lim := (tendsto_expectedBadMassV_zero hV).const_mul 2
    simpa [benignMw, benignMv] using hMw_lim.add hMv_lim
  have hXi_lim : Tendsto (fun β : ℝ ↦
      crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
        (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V))
      atTop (nhds 0) := by
    have h2B : Tendsto (fun β : ℝ ↦ 2 * benignGradSumBound α_K Δ_max C_grad s S V β ε)
        atTop (nhds 0) := by
      simpa using hB_lim.const_mul 2
    have hexp := (Real.tendsto_exp_nhds_zero_nhds_one.comp h2B).mul hM_tendsto
    simpa [crossingMassBound] using hexp
  have hlam_ge_ev : ∀ᶠ β : ℝ in atTop,
      (c₀ * s ^ 2 / 4) * β ≤ benignMassLower s S V β ε := by
    filter_upwards [eventually_ge_atTop (1 : ℝ)] with β hβ1
    have hβ : 0 < β := by linarith
    have hc_ge : c₀ ≤ benignBackboneFrac s S V β ε := by
      dsimp [c₀, benignBackboneFrac]
      have hmono : stdGaussianCDF V ≤ stdGaussianCDF (V * β) :=
        monotone_stdGaussianCDF (le_mul_of_one_le_right hV.le hβ1)
      have h1 : 0 < (1 - ε) * (stdGaussianCDF S - stdGaussianCDF s) :=
        mul_pos (sub_pos.mpr hε1) hcdf_sS
      gcongr
    rw [benignMassLower, benignTau, mul_pow, Real.sq_sqrt hβ.le]
    have : c₀ * (s ^ 2 * β) ≤ benignBackboneFrac s S V β ε * (s ^ 2 * β) :=
      mul_le_mul_of_nonneg_right hc_ge (by positivity)
    linarith
  have hlam_big1 : ∀ᶠ β : ℝ in atTop, 4 ≤ benignMassLower s S V β ε := by
    have h1 := (tendsto_id.const_mul_atTop
      (show 0 < c₀ * s ^ 2 / 4 by positivity)).eventually (eventually_ge_atTop (4 : ℝ))
    filter_upwards [h1, hlam_ge_ev] with β h4 hge
    exact h4.trans hge
  have hXi_le_lam : ∀ᶠ β : ℝ in atTop,
      2 * Real.sqrt 2 *
        crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
          (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) ≤
        benignMassLower s S V β ε / 4 := by
    have hXi_lt1 := (hXi_lim.const_mul (2 * Real.sqrt 2)).eventually
      (eventually_lt_nhds (by norm_num : 2 * Real.sqrt 2 * 0 < 1))
    filter_upwards [hXi_lt1, hlam_big1] with β hXi hlam
    linarith
  have hbdry_le : ∀ᶠ β : ℝ in atTop,
      2 * Real.sqrt 2 * |b| * G_max *
        crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
          (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) ≤
        minSecondMoment σ₁Sq σ₂Sq * r * benignMassLower s S V β ε *
          optimalStabilityMargin a b q r γ δ := by
    let R_const := minSecondMoment σ₁Sq σ₂Sq * r * optimalStabilityMargin a b q r γ δ
    have hR_pos : 0 < R_const := mul_pos (mul_pos hmin_pos hr) hζ_pos
    have hLHS_lim : Tendsto (fun β : ℝ ↦
        (2 * Real.sqrt 2 * |b| * G_max) *
          crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
            (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V))
        atTop (nhds 0) := by
      simpa using hXi_lim.const_mul (2 * Real.sqrt 2 * |b| * G_max)
    have hLHS_lt := hLHS_lim.eventually (eventually_lt_nhds hR_pos)
    filter_upwards [hLHS_lt, hlam_big1] with β hLHS hlam
    have hR_le : R_const ≤ R_const * benignMassLower s S V β ε :=
      le_mul_of_one_le_right hR_pos.le (by linarith)
    have hrhs_eq :
        minSecondMoment σ₁Sq σ₂Sq * r * benignMassLower s S V β ε *
          optimalStabilityMargin a b q r γ δ = R_const * benignMassLower s S V β ε := by
      dsimp [R_const]
      ring
    rw [hrhs_eq]
    linarith [show 2 * Real.sqrt 2 * |b| * G_max *
        crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
          (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) =
        (2 * Real.sqrt 2 * |b| * G_max) *
          crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
            (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) by ring]
  have h_all : ∀ᶠ β : ℝ in atTop,
      0 < β ∧
      Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignGradSumBound α_K Δ_max C_grad s S V β ε < 1 ∧
      Real.exp (benignGradSumBound α_K Δ_max C_grad s S V β ε) *
        benignGradSumBound α_K Δ_max C_grad s S V β ε *
        benignBackboneRadius S V β ≤ benignTau s β / 2 ∧
      2 * Real.sqrt 2 *
        crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
          (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) ≤
        benignMassLower s S V β ε / 4 ∧
      2 * Real.sqrt 2 * |b| * G_max *
        crossingMassBound (benignGradSumBound α_K Δ_max C_grad s S V β ε)
          (benignMw α_K Δ_max C_grad s S V β ε) (benignMv β V) ≤
        minSecondMoment σ₁Sq σ₂Sq * r * benignMassLower s S V β ε *
          optimalStabilityMargin a b q r γ δ := by
    filter_upwards [eventually_gt_atTop (0 : ℝ), h_eBB_lt1, h_eBB_Rc_le, hXi_le_lam, hbdry_le]
      with β hβ h1 h2 h3 h4
    exact ⟨hβ, h1, h2, h3, h4⟩
  obtain ⟨β₁, hβ₁⟩ := Filter.eventually_atTop.mp h_all
  refine ⟨max 1 β₁, by positivity, fun β hβ ↦ ?_⟩
  rcases hβ₁ β ((le_max_right 1 β₁).trans hβ) with ⟨hβ_pos, h1, h2, h3, h4⟩
  refine ⟨?_, ?_⟩
  · rw [isBenignScale_iff]
    exact ⟨hβ_pos, h1, h2, h3, h4⟩
  · exact admissibleStepCap_pos hq.le hr hγ0.le hγ1 hδ0 hδ2 hσD hG_max hL_K.le hα_K
      hs0 hsS hV hβ_pos hε0.le hε1

end Papers.arxiv_2604_22138
