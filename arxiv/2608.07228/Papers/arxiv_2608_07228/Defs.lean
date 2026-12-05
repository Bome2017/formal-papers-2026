module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
Idil Gözel, "Learning Suffers More Than the Policy Class Under Partial Observability: A
Closed-Form Analysis", arXiv:2608.07228 (v1), https://arxiv.org/abs/2608.07228. Original paper
copyright (c) 2026 Idil Gözel, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md. -/

public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic

/-!
# Core Definitions and Carrier Structures (`arXiv:2608.07228v1`)

This module holds the shared carrier structures, benchmark parameter instances, and fundamental
symbol definitions used across the formalization of Idil Gözel, *"Learning Suffers More Than the
Policy Class Under Partial Observability: A Closed-Form Analysis"* (`arXiv:2608.07228v1`).

## Main declarations

- `Papers.«arxiv-2608.07228».LinearQuadraticModel`, `IsPositiveModel`, `defaultModel`,
  `deployedDefaultModel`: environment and sampling specification.
- `Papers.«arxiv-2608.07228».IsMSContinuousAutocov`, `expAutocov`: stationary mean-square
  continuous disturbance autocovariance carrier and exponential autocovariance function.
- `matchedNoiseVar`, `singleModeStationaryVar`, `memoryKernel`, `zeroLagIntensity`,
  `weightedMeanDecay`, `discountFactor`, `loopGain`, `effectiveCostWeight`,
  `explorationIntensity`, `explorationRatio`, `linearPolicy`, `deployedPolicy`: core model and
  algorithm parameters.
-/

public section

namespace Papers.arxiv_2608_07228

/-! ### 1. Environment, Cost, Sampling, and Exploration Specification -/

/-- Specification of the continuous-time partially observed linear-quadratic control system:
- `c` : coupling strength between the observed state `v` and unobserved state `z`;
- `γ` : decay rate of the unobserved state `z`;
- `Θ` : temperature / stationary noise scale;
- `q` : state cost weight on `v²`;
- `r` : control cost weight on `u²`;
- `h` : discrete-time sampling period under zero-order hold;
- `ρ` : continuous-time discount rate;
- `se` : variance of the Gaussian exploration noise `η_n`. -/
@[ext]
structure LinearQuadraticModel where
  /-- Coupling strength `c` between the observed and unobserved coordinates. -/
  c : ℝ
  /-- Decay rate `γ` of the unobserved state. -/
  γ : ℝ
  /-- Temperature / stationary noise scale `Θ`. -/
  Θ : ℝ
  /-- State cost weight `q`. -/
  q : ℝ
  /-- Control cost weight `r`. -/
  r : ℝ
  /-- Discrete-time sampling period `h`. -/
  h : ℝ
  /-- Continuous-time discount rate `ρ`. -/
  ρ : ℝ
  /-- Exploration variance `se` of `η_n ~ N(0, s_e)`. -/
  se : ℝ

/-- Positivity conditions on the physical and cost constants of `LinearQuadraticModel`, together
with nonnegativity of the exploration variance `se` (`se = 0` at deployment, `se > 0` during
learning). -/
structure IsPositiveModel (p : LinearQuadraticModel) : Prop where
  /-- Strictly positive coupling `c > 0`. -/
  c_pos : 0 < p.c
  /-- Strictly positive unobserved decay rate `γ > 0`. -/
  γ_pos : 0 < p.γ
  /-- Strictly positive noise scale `Θ > 0`. -/
  Θ_pos : 0 < p.Θ
  /-- Strictly positive state cost weight `q > 0`. -/
  q_pos : 0 < p.q
  /-- Strictly positive control cost weight `r > 0`. -/
  r_pos : 0 < p.r
  /-- Strictly positive sampling period `h > 0`. -/
  h_pos : 0 < p.h
  /-- Strictly positive continuous-time discount rate `ρ > 0`. -/
  ρ_pos : 0 < p.ρ
  /-- Nonnegative exploration noise variance `se ≥ 0`. -/
  se_nonneg : 0 ≤ p.se

/-- Under `IsPositiveModel`, the control cost weight `r` is nonnegative. -/
theorem IsPositiveModel.r_nonneg {p : LinearQuadraticModel} (hp : IsPositiveModel p) : 0 ≤ p.r :=
  le_of_lt hp.r_pos

/-- Under `IsPositiveModel`, the sampling period `h` is nonzero. -/
theorem IsPositiveModel.h_ne_zero {p : LinearQuadraticModel} (hp : IsPositiveModel p) : p.h ≠ 0 :=
  ne_of_gt hp.h_pos

/-- The default numerical benchmark instance used throughout the paper:
`c = 0.3`, `γ = 1`, `Θ = 1`, `q = 1`, `r = 1`, `h = 0.05`, `ρ = 0.05`, and `se = 0.09`. -/
noncomputable def defaultModel : LinearQuadraticModel where
  c := 3 / 10
  γ := 1
  Θ := 1
  q := 1
  r := 1
  h := 1 / 20
  ρ := 1 / 20
  se := 9 / 100

@[simp]
theorem defaultModel_c : defaultModel.c = 3 / 10 := by rfl

@[simp]
theorem defaultModel_γ : defaultModel.γ = 1 := by rfl

@[simp]
theorem defaultModel_Θ : defaultModel.Θ = 1 := by rfl

@[simp]
theorem defaultModel_q : defaultModel.q = 1 := by rfl

@[simp]
theorem defaultModel_r : defaultModel.r = 1 := by rfl

@[simp]
theorem defaultModel_h : defaultModel.h = 1 / 20 := by rfl

@[simp]
theorem defaultModel_ρ : defaultModel.ρ = 1 / 20 := by rfl

@[simp]
theorem defaultModel_se : defaultModel.se = 9 / 100 := by rfl

/-- The default benchmark instance `defaultModel` satisfies all positivity hypotheses. -/
theorem isPositiveModel_defaultModel : IsPositiveModel defaultModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> norm_num [defaultModel]

/-- In `defaultModel`, the exploration variance `se` is strictly positive. -/
theorem defaultModel_se_pos : 0 < defaultModel.se := by
  norm_num [defaultModel]

/-- The default numerical model at deployment (`se = 0`), representing the deterministic stationary
regime `u_n = -k v_n` with `c = 3 / 10`, `γ = 1`, `Θ = 1`, `q = 1`, `r = 1`, `h = 1 / 20`, and
`ρ = 1 / 20`. -/
noncomputable def deployedDefaultModel : LinearQuadraticModel :=
  { defaultModel with se := 0 }

/-- The deployment model `deployedDefaultModel` satisfies all physical and cost positivity
conditions of `IsPositiveModel`. -/
theorem isPositiveModel_deployedDefaultModel : IsPositiveModel deployedDefaultModel := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩ <;> simp [deployedDefaultModel]

/-! ### 2. Stationary Mean-Square-Continuous Disturbance Autocovariance Carrier -/

/-- A function `C : ℝ → ℝ` is the autocovariance of a stationary, mean-square-continuous
disturbance with finite zero-lag variance if `0 ≤ C 0`, `C` is even, `|C τ| ≤ C 0` for all lags
`τ` (Cauchy–Schwarz), and `C` is continuous on `ℝ`. -/
structure IsMSContinuousAutocov (C : ℝ → ℝ) : Prop where
  /-- The zero-lag variance `C 0 = E[ζ_0^2]` is nonnegative. -/
  nonneg_zero : 0 ≤ C 0
  /-- Stationary autocovariance is an even function of the lag `τ`. -/
  even : ∀ τ : ℝ, C (-τ) = C τ
  /-- By Cauchy–Schwarz, the magnitude at any lag is bounded by the zero-lag variance `C 0`. -/
  abs_le_zero : ∀ τ : ℝ, |C τ| ≤ C 0
  /-- Mean-square continuity of the process makes the autocovariance continuous everywhere. -/
  continuous_autocov : Continuous C

/-- Exponential autocovariance function `C(τ) = C₀ e^{-γ |τ|}` with zero-lag variance `C₀` and
correlation decay rate `γ`. -/
noncomputable def expAutocov (C₀ γ τ : ℝ) : ℝ := C₀ * Real.exp (-γ * |τ|)

theorem expAutocov_def (C₀ γ τ : ℝ) : expAutocov C₀ γ τ = C₀ * Real.exp (-γ * |τ|) := by rfl

@[simp]
theorem expAutocov_zero (C₀ γ : ℝ) : expAutocov C₀ γ 0 = C₀ := by simp [expAutocov_def]

@[simp]
theorem expAutocov_neg (C₀ γ τ : ℝ) : expAutocov C₀ γ (-τ) = expAutocov C₀ γ τ := by
  simp [expAutocov_def]

/-! ### 3. Core Model and Algorithm Parameter Definitions -/

/-- The matched diffusion variance `σ² = 2 Θ γ c` of the unobserved coordinate in
`dz = (-γ z - c v) dt + σ dW`. -/
def matchedNoiseVar (Θ γ c : ℝ) : ℝ := 2 * Θ * γ * c

theorem matchedNoiseVar_def (Θ γ c : ℝ) : matchedNoiseVar Θ γ c = 2 * Θ * γ * c := by rfl

/-- The stationary variance `Θ c` of a single-mode unobserved Ornstein–Uhlenbeck component driven
by matched diffusion variance `2 Θ γ c`. -/
def singleModeStationaryVar (Θ c : ℝ) : ℝ := Θ * c

theorem singleModeStationaryVar_def (Θ c : ℝ) : singleModeStationaryVar Θ c = Θ * c := by rfl

/-- The `N`-component exponential memory kernel `K(τ) = ∑_{i ∈ s} c_i e^{-γ_i τ}` obtained by
marginalizing `N` unobserved modes with coupling weights `c_i` and decay rates `γ_i`. -/
noncomputable def memoryKernel {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (τ : ℝ) : ℝ :=
  ∑ i ∈ s, c i * Real.exp (-γ i * τ)

theorem memoryKernel_def {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) (τ : ℝ) :
    memoryKernel s c γ τ = ∑ i ∈ s, c i * Real.exp (-γ i * τ) := by rfl

/-- The zero-lag intensity `K(0) = ∑_{i ∈ s} c_i` of the multi-component memory kernel. -/
def zeroLagIntensity {ι : Type*} (s : Finset ι) (c : ι → ℝ) : ℝ :=
  ∑ i ∈ s, c i

theorem zeroLagIntensity_def {ι : Type*} (s : Finset ι) (c : ι → ℝ) :
    zeroLagIntensity s c = ∑ i ∈ s, c i := by rfl

/-- The weighted mean decay rate `γ̄ = (∑_{i ∈ s} c_i γ_i) / K(0)` of the multi-component memory
kernel. -/
noncomputable def weightedMeanDecay {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) : ℝ :=
  (∑ i ∈ s, c i * γ i) / zeroLagIntensity s c

theorem weightedMeanDecay_def {ι : Type*} (s : Finset ι) (c γ : ι → ℝ) :
    weightedMeanDecay s c γ = (∑ i ∈ s, c i * γ i) / zeroLagIntensity s c := by rfl

/-- The per-step discount factor `β := e^{-ρ h}`. -/
noncomputable def discountFactor (ρ h : ℝ) : ℝ := Real.exp (-ρ * h)

theorem discountFactor_def (ρ h : ℝ) : discountFactor ρ h = Real.exp (-ρ * h) := by rfl

/-- The dimensionless per-step loop gain `κ := k h`. -/
def loopGain (k h : ℝ) : ℝ := k * h

theorem loopGain_def (k h : ℝ) : loopGain k h = k * h := by rfl

/-- The effective quadratic state-plus-control cost weight `q̃ := q + r k²`. -/
def effectiveCostWeight (q r k : ℝ) : ℝ := q + r * k ^ 2

theorem effectiveCostWeight_def (q r k : ℝ) : effectiveCostWeight q r k = q + r * k ^ 2 := by rfl

/-- The per-step exploration intensity `ν := h s_e`. -/
def explorationIntensity (h s_e : ℝ) : ℝ := h * s_e

theorem explorationIntensity_def (h s_e : ℝ) : explorationIntensity h s_e = h * s_e := by rfl

/-- The dimensionless exploration-to-disturbance variance ratio `σ := s_e / (Θ K₀)`. -/
noncomputable def explorationRatio (s_e Θ K₀ : ℝ) : ℝ := s_e / (Θ * K₀)

theorem explorationRatio_def (s_e Θ K₀ : ℝ) : explorationRatio s_e Θ K₀ = s_e / (Θ * K₀) := by rfl

/-- The linear behaviour policy during learning with additive exploration draw `η`:
`u_n = -k v_n + η_n`. -/
def linearPolicy (k v η : ℝ) : ℝ := -k * v + η

theorem linearPolicy_def (k v η : ℝ) : linearPolicy k v η = -k * v + η := by rfl

/-- The deterministic memoryless deployment policy `u_n = -k v_n`. -/
def deployedPolicy (k v : ℝ) : ℝ := -k * v

theorem deployedPolicy_def (k v : ℝ) : deployedPolicy k v = -k * v := by rfl

end Papers.arxiv_2608_07228

end
