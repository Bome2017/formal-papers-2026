module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ayush Jha, Ali Jaffri, Frank Fabozzi,
   "Credit Capacity and the Propagation of Funding Shocks: Evidence from U.S. and Brazilian
   Financial Intermediaries", arXiv:2606.11566 (v1), https://arxiv.org/abs/2606.11566v1. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Lending Capacity Law of Motion, Stationary Gaussian Distribution, and Crisis IRF

This module formalizes Section 3.5–3.6 and Appendix A.6–A.7 of Jha, Jaffri, and Fabozzi
(`arXiv:2606.11566v1`):

- `aggCapacityTarget`, `capacityNext`: aggregate capacity target `\bar{λ}_t` and AR(1) law
  of motion for intermediary lending capacity (`eq:lom`, Appendix A.6).
- `steadyStateMean`, `steadyStateVar`, `steadyStateStd`, `stationary_gaussianReal_invariant`:
  steady-state mean, variance, standard deviation, and invariance of the stationary Gaussian
  law `\mathcal{N}(\bar{λ} + γ_Ξ Ξ₀ + ψ k^{SS}, σ_λ^2 / (1 - ρ^2))` (`eq:ss`, Appendix A.6).
- `steadyStateVar_strictMono_rho`, `steadyStateStd_strictMono_rho`,
  `steadyStateVar_strictMono_sigma`, `steadyStateStd_strictMono_sigma`,
  `steadyStateMean_strictMono_k`, `steadyStateMean_policy_shift`,
  `hasDerivAt_steadyStateMean_policy`: comparative statics of steady-state capacity and
  dispersion (Proposition 2, `prop:dispersion`).
- `crisisCapacityPath`, `crisisCapacityPath_eq`, `crisisCapacityPath_expected`,
  `crisisCapacityPath_noPolicy`, `analyticalIRF`, `halfLife`, `rpow_halfLife`,
  `halfLife_strictMono`, `cor_halflife_bounds`: post-crisis transition dynamics (`eq:crisis_path`),
  analytical impulse response (`eq:irf`), and half-life calibration for U.S. (`ρ = 0.93`) and
  Brazil (`ρ = 0.90`) (Corollary 1, `cor:halflife`).

## Source correspondence

- `eq:lom`, `eq:ss` (Section 3.5 and Appendix A.6)
- `prop:dispersion` (Appendix A.6)
- `eq:crisis_path`, `eq:irf`, `cor:halflife` (Section 3.6 and Appendix A.7)

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2606_11566

open MeasureTheory ProbabilityTheory

/-! ### 1. Aggregate Capacity Target and Law of Motion (`eq:lom`) -/

/-- Aggregate capacity target `\bar{λ}_t = \bar{λ} + α_λ C_t + γ_Ξ Ξ_t` (Section 3.5). -/
def aggCapacityTarget (lamBar α_lam C γ_Ξ Ξ : ℝ) : ℝ :=
  lamBar + α_lam * C + γ_Ξ * Ξ

/-- Law of motion for intermediary lending capacity
`\lambda_{i,t+1} = \rho \lambda_{it} + (1 - \rho) (\bar{λ}_t + \psi k_{it}) +`
`\sigma_\lambda \xi_{it}` (`eq:lom`, Appendix A.6). -/
def capacityNext (ρ lam lamBar α_lam C γ_Ξ Ξ ψ k σ_lam xi : ℝ) : ℝ :=
  ρ * lam + (1 - ρ) * (aggCapacityTarget lamBar α_lam C γ_Ξ Ξ + ψ * k) + σ_lam * xi

theorem aggCapacityTarget_def :
    aggCapacityTarget = fun lamBar α_lam C γ_Ξ Ξ ↦ lamBar + α_lam * C + γ_Ξ * Ξ := rfl

@[simp]
theorem aggCapacityTarget_apply (lamBar α_lam C γ_Ξ Ξ : ℝ) :
    aggCapacityTarget lamBar α_lam C γ_Ξ Ξ = lamBar + α_lam * C + γ_Ξ * Ξ := rfl

theorem capacityNext_def :
    capacityNext = fun ρ lam lamBar α_lam C γ_Ξ Ξ ψ k σ_lam xi ↦
      ρ * lam + (1 - ρ) * (aggCapacityTarget lamBar α_lam C γ_Ξ Ξ + ψ * k) + σ_lam * xi := rfl

@[simp]
theorem capacityNext_apply (ρ lam lamBar α_lam C γ_Ξ Ξ ψ k σ_lam xi : ℝ) :
    capacityNext ρ lam lamBar α_lam C γ_Ξ Ξ ψ k σ_lam xi =
      ρ * lam + (1 - ρ) * (aggCapacityTarget lamBar α_lam C γ_Ξ Ξ + ψ * k) + σ_lam * xi := rfl

/-! ### 2. Steady-State Distribution and Gaussian Invariance (`eq:ss`, Appendix A.6) -/

/-- Steady-state mean lending capacity `\mu^{SS} = \bar{λ} + γ_Ξ Ξ₀ + \psi k^{SS}` (`eq:ss`). -/
def steadyStateMean (lamBar γ_Ξ Ξ₀ ψ k_SS : ℝ) : ℝ :=
  lamBar + γ_Ξ * Ξ₀ + ψ * k_SS

/-- Steady-state cross-sectional variance `v^{SS} = \sigma_\lambda^2 / (1 - \rho^2)` (`eq:ss`). -/
noncomputable def steadyStateVar (ρ σ_lam : ℝ) : ℝ :=
  σ_lam ^ 2 / (1 - ρ ^ 2)

/-- Steady-state cross-sectional standard deviation `\sqrt{v^{SS}}` (`eq:ss`). -/
noncomputable def steadyStateStd (ρ σ_lam : ℝ) : ℝ :=
  Real.sqrt (steadyStateVar ρ σ_lam)

theorem steadyStateMean_def :
    steadyStateMean = fun lamBar γ_Ξ Ξ₀ ψ k_SS ↦ lamBar + γ_Ξ * Ξ₀ + ψ * k_SS := rfl

@[simp]
theorem steadyStateMean_apply (lamBar γ_Ξ Ξ₀ ψ k_SS : ℝ) :
    steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS = lamBar + γ_Ξ * Ξ₀ + ψ * k_SS := rfl

theorem steadyStateVar_def :
    steadyStateVar = fun ρ σ_lam ↦ σ_lam ^ 2 / (1 - ρ ^ 2) := rfl

@[simp]
theorem steadyStateVar_apply (ρ σ_lam : ℝ) :
    steadyStateVar ρ σ_lam = σ_lam ^ 2 / (1 - ρ ^ 2) := rfl

theorem steadyStateStd_def :
    steadyStateStd = fun ρ σ_lam ↦ Real.sqrt (steadyStateVar ρ σ_lam) := rfl

@[simp]
theorem steadyStateStd_apply (ρ σ_lam : ℝ) :
    steadyStateStd ρ σ_lam = Real.sqrt (steadyStateVar ρ σ_lam) := rfl

/-- In the no-crisis steady state (`C_t = 0`, `Ξ_t = Ξ₀`, `k_{it} = k^{SS}`), the capacity law of
motion simplifies to `\rho \lambda + (1 - \rho) \mu^{SS} + \sigma_\lambda \xi`. -/
theorem capacityNext_noCrisis_eq (ρ lam lamBar α_lam γ_Ξ Ξ₀ ψ k_SS σ_lam xi : ℝ) :
    capacityNext ρ lam lamBar α_lam 0 γ_Ξ Ξ₀ ψ k_SS σ_lam xi =
      ρ * lam + (1 - ρ) * steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + σ_lam * xi := by
  simp only [capacityNext_apply, aggCapacityTarget_apply, steadyStateMean_apply]
  ring

private lemma one_sub_sq_pos_of_abs_lt_one {ρ : ℝ} (hρ : |ρ| < 1) : 0 < 1 - ρ ^ 2 := by
  have hsq : ρ ^ 2 < 1 := by
    rw [← sq_abs]
    nlinarith [abs_nonneg ρ]
  linarith

/-- Steady-state variance is nonnegative whenever `|ρ| < 1`. -/
theorem steadyStateVar_nonneg {ρ σ_lam : ℝ} (hρ : |ρ| < 1) :
    0 ≤ steadyStateVar ρ σ_lam :=
  div_nonneg (sq_nonneg σ_lam) (one_sub_sq_pos_of_abs_lt_one hρ).le

/-- Steady-state variance is strictly positive whenever `|ρ| < 1` and `σ_lam ≠ 0`. -/
theorem steadyStateVar_pos {ρ σ_lam : ℝ} (hρ : |ρ| < 1) (hσ : σ_lam ≠ 0) :
    0 < steadyStateVar ρ σ_lam :=
  div_pos (sq_pos_of_ne_zero hσ) (one_sub_sq_pos_of_abs_lt_one hρ)

/-- Stationary Gaussian distribution
`N(\bar{λ} + γ_Ξ Ξ₀ + \psi k^{SS}, \sigma_\lambda^2 / (1 - \rho^2))` (`eq:ss`). -/
noncomputable def stationaryCapacityLaw (lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (hρ : |ρ| < 1) : Measure ℝ :=
  gaussianReal (steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS)
    ⟨steadyStateVar ρ σ_lam, steadyStateVar_nonneg hρ⟩

/-- Stationary Gaussian invariance (`eq:ss`, Appendix A.6): if `|ρ| < 1`, `\lambda` has Gaussian
law `\mathcal{N}(\mu^{SS}, v^{SS})` with `v^{SS} = \sigma_\lambda^2 / (1 - \rho^2)`, `\xi` is
standard normal `\mathcal{N}(0, 1)`, and `\lambda` and `\xi` are independent, then
`\rho \lambda + (1 - \rho) \mu^{SS} + \sigma_\lambda \xi` has the same Gaussian law
`\mathcal{N}(\mu^{SS}, v^{SS})`. -/
theorem stationary_gaussianReal_invariant {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam xi : Ω → ℝ} {μ_SS ρ σ_lam v_SS : ℝ} (hρ : |ρ| < 1)
    (hv_eq : v_SS = steadyStateVar ρ σ_lam) (hv : 0 ≤ v_SS)
    (hIndep : IndepFun lam xi P)
    (hLam : HasLaw lam (gaussianReal μ_SS ⟨v_SS, hv⟩) P)
    (hXi : HasLaw xi (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ ρ * lam ω + (1 - ρ) * μ_SS + σ_lam * xi ω)
      (gaussianReal μ_SS ⟨v_SS, hv⟩) P := by
  have h1 : HasLaw (fun ω ↦ ρ * lam ω)
      (gaussianReal (ρ * μ_SS) (⟨ρ ^ 2, sq_nonneg ρ⟩ * ⟨v_SS, hv⟩)) P :=
    gaussianReal_const_mul hLam ρ
  have h2 : HasLaw (fun ω ↦ σ_lam * xi ω)
      (gaussianReal (σ_lam * 0) (⟨σ_lam ^ 2, sq_nonneg σ_lam⟩ * 1)) P :=
    gaussianReal_const_mul hXi σ_lam
  have hIndepScaled : IndepFun (fun ω ↦ ρ * lam ω) (fun ω ↦ σ_lam * xi ω) P :=
    hIndep.comp (measurable_const_mul ρ) (measurable_const_mul σ_lam)
  have hSumMap : P.map ((fun ω ↦ ρ * lam ω) + (fun ω ↦ σ_lam * xi ω)) =
      gaussianReal (ρ * μ_SS + σ_lam * 0)
        (⟨ρ ^ 2, sq_nonneg ρ⟩ * ⟨v_SS, hv⟩ + ⟨σ_lam ^ 2, sq_nonneg σ_lam⟩ * 1) :=
    gaussianReal_add_gaussianReal_of_indepFun hIndepScaled h1 h2
  have hSum : HasLaw (fun ω ↦ ρ * lam ω + σ_lam * xi ω)
      (gaussianReal (ρ * μ_SS + σ_lam * 0)
        (⟨ρ ^ 2, sq_nonneg ρ⟩ * ⟨v_SS, hv⟩ + ⟨σ_lam ^ 2, sq_nonneg σ_lam⟩ * 1)) P :=
    { aemeasurable := h1.aemeasurable.add h2.aemeasurable
      map_eq := hSumMap }
  have hShift := gaussianReal_const_add hSum ((1 - ρ) * μ_SS)
  have hMean : (ρ * μ_SS + σ_lam * 0) + (1 - ρ) * μ_SS = μ_SS := by ring
  have hVar : (⟨ρ ^ 2, sq_nonneg ρ⟩ * ⟨v_SS, hv⟩ +
      ⟨σ_lam ^ 2, sq_nonneg σ_lam⟩ * (1 : NNReal) : NNReal) = ⟨v_SS, hv⟩ := by
    apply NNReal.eq
    have hden : 1 - ρ ^ 2 ≠ 0 := (one_sub_sq_pos_of_abs_lt_one hρ).ne'
    change ρ ^ 2 * v_SS + σ_lam ^ 2 * 1 = v_SS
    rw [hv_eq, steadyStateVar_apply]
    field_simp [hden]
    ring
  rw [hMean, hVar] at hShift
  exact hShift.congr (Filter.Eventually.of_forall fun ω ↦ by ring)

/-- Stationary invariance of the full no-crisis capacity law of motion `capacityNext` under
`stationaryCapacityLaw` (`eq:ss`). -/
theorem stationary_capacityNext_hasLaw {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {lam xi : Ω → ℝ} {lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ} (hρ : |ρ| < 1)
    (hIndep : IndepFun lam xi P)
    (hLam : HasLaw lam (stationaryCapacityLaw lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam hρ) P)
    (hXi : HasLaw xi (gaussianReal 0 1) P) :
    HasLaw (fun ω ↦ capacityNext ρ (lam ω) lamBar α_lam 0 γ_Ξ Ξ₀ ψ k_SS σ_lam (xi ω))
      (stationaryCapacityLaw lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam hρ) P := by
  have hinv := stationary_gaussianReal_invariant hρ rfl (steadyStateVar_nonneg hρ) hIndep hLam hXi
  exact hinv.congr (Filter.Eventually.of_forall fun ω ↦
    capacityNext_noCrisis_eq ρ (lam ω) lamBar α_lam γ_Ξ Ξ₀ ψ k_SS σ_lam (xi ω))

/-- Mean of the stationary Gaussian capacity distribution equals `steadyStateMean` (`eq:ss`). -/
theorem integral_id_stationaryCapacityLaw (lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ) (hρ : |ρ| < 1) :
    ∫ x, x ∂stationaryCapacityLaw lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam hρ =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS :=
  integral_id_gaussianReal

/-- Variance of the stationary Gaussian capacity distribution equals `steadyStateVar` (`eq:ss`). -/
theorem variance_id_stationaryCapacityLaw (lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ) (hρ : |ρ| < 1) :
    Var[id; stationaryCapacityLaw lamBar γ_Ξ Ξ₀ ψ k_SS ρ σ_lam hρ] =
      steadyStateVar ρ σ_lam :=
  variance_id_gaussianReal

/-! ### 3. Proposition 2: Steady-State Capacity Dispersion (`prop:dispersion`) -/

/-- Proposition 2 (`prop:dispersion`, part 1a): for `σ_λ > 0`, steady-state cross-sectional
variance is strictly increasing in persistence `ρ ∈ [0, 1)`. -/
theorem steadyStateVar_strictMono_rho {ρ₁ ρ₂ σ_lam : ℝ} (hσ : 0 < σ_lam)
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) :
    steadyStateVar ρ₁ σ_lam < steadyStateVar ρ₂ σ_lam := by
  simp only [steadyStateVar_apply]
  have hden₁ : 0 < 1 - ρ₁ ^ 2 := by nlinarith
  have hden₂ : 0 < 1 - ρ₂ ^ 2 := by nlinarith
  have hden_lt : 1 - ρ₂ ^ 2 < 1 - ρ₁ ^ 2 := by nlinarith
  exact div_lt_div_of_pos_left (sq_pos_of_pos hσ) hden₂ hden_lt

/-- Proposition 2 (`prop:dispersion`, part 1b): for `σ_λ > 0`, steady-state cross-sectional
standard deviation is strictly increasing in persistence `ρ ∈ [0, 1)`. -/
theorem steadyStateStd_strictMono_rho {ρ₁ ρ₂ σ_lam : ℝ} (hσ : 0 < σ_lam)
    (hρ₁ : 0 ≤ ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) :
    steadyStateStd ρ₁ σ_lam < steadyStateStd ρ₂ σ_lam :=
  Real.sqrt_lt_sqrt
    (steadyStateVar_nonneg (abs_lt.mpr ⟨by linarith, by linarith⟩))
    (steadyStateVar_strictMono_rho hσ hρ₁ hρ₁₂ hρ₂)

/-- Proposition 2 (`prop:dispersion`, part 1c): for `|ρ| < 1`, steady-state cross-sectional
variance is strictly increasing in shock volatility `σ_λ ≥ 0`. -/
theorem steadyStateVar_strictMono_sigma {ρ σ₁ σ₂ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : 0 ≤ σ₁) (hσ₁₂ : σ₁ < σ₂) :
    steadyStateVar ρ σ₁ < steadyStateVar ρ σ₂ := by
  simp only [steadyStateVar_apply]
  exact div_lt_div_of_pos_right (by nlinarith) (one_sub_sq_pos_of_abs_lt_one hρ)

/-- Proposition 2 (`prop:dispersion`, part 1d): for `|ρ| < 1`, steady-state cross-sectional
standard deviation is strictly increasing in shock volatility `σ_λ ≥ 0`. -/
theorem steadyStateStd_strictMono_sigma {ρ σ₁ σ₂ : ℝ} (hρ : |ρ| < 1)
    (hσ₁ : 0 ≤ σ₁) (hσ₁₂ : σ₁ < σ₂) :
    steadyStateStd ρ σ₁ < steadyStateStd ρ σ₂ :=
  Real.sqrt_lt_sqrt (steadyStateVar_nonneg hρ) (steadyStateVar_strictMono_sigma hρ hσ₁ hσ₁₂)

/-- Proposition 2 (`prop:dispersion`, part 2): when `ψ > 0`, institutions with higher
steady-state capital ratio `k^{SS}` operate at strictly higher steady-state capacity. -/
theorem steadyStateMean_strictMono_k {lamBar γ_Ξ Ξ₀ ψ k₁ k₂ : ℝ} (hψ : 0 < ψ) (hk : k₁ < k₂) :
    steadyStateMean lamBar γ_Ξ Ξ₀ ψ k₁ < steadyStateMean lamBar γ_Ξ Ξ₀ ψ k₂ := by
  simp only [steadyStateMean_apply]
  nlinarith

/-- Proposition 2 (`prop:dispersion`, part 3a): a change `ΔΞ` in the policy backstop `Ξ₀`
shifts steady-state lending capacity linearly by `γ_Ξ * ΔΞ`. -/
theorem steadyStateMean_policy_shift (lamBar γ_Ξ Ξ₀ ΔΞ ψ k_SS : ℝ) :
    steadyStateMean lamBar γ_Ξ (Ξ₀ + ΔΞ) ψ k_SS - steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS =
      γ_Ξ * ΔΞ := by
  simp only [steadyStateMean_apply]
  ring

/-- Proposition 2 (`prop:dispersion`, part 3b): marginal effect of the steady-state policy
backstop `Ξ₀` on aggregate steady-state lending capacity equals `γ_Ξ`. -/
theorem hasDerivAt_steadyStateMean_policy (lamBar γ_Ξ Ξ₀ ψ k_SS : ℝ) :
    HasDerivAt (fun x ↦ steadyStateMean lamBar γ_Ξ x ψ k_SS) γ_Ξ Ξ₀ := by
  have h1 : HasDerivAt (fun x ↦ lamBar + γ_Ξ * x + ψ * k_SS) (0 + γ_Ξ * 1 + 0) Ξ₀ :=
    ((hasDerivAt_const Ξ₀ lamBar).fun_add
      (HasDerivAt.const_mul γ_Ξ (hasDerivAt_id Ξ₀))).fun_add
      (hasDerivAt_const Ξ₀ (ψ * k_SS))
  have hfn : (fun x ↦ steadyStateMean lamBar γ_Ξ x ψ k_SS) =
      fun x ↦ lamBar + γ_Ξ * x + ψ * k_SS := rfl
  rw [hfn]
  exact h1.congr_deriv (by ring)

/-! ### 4. Crisis Dynamics (`eq:crisis_path`), Analytical IRF (`eq:irf`),
and Half-Life (`cor:halflife`) -/

/-- Post-crisis lending capacity trajectory `λ_h` (`h ≥ 0`) starting from the immediate crisis
impact `λ_0 = λ^{SS} + α_λ` with `C_t = 0` for `t ≥ 0`, capital ratio held at `k^{SS}`, policy
path `Ξ : ℕ → ℝ`, and shock sequence `xi : ℕ → ℝ` (`eq:lom`, `eq:crisis_path`). -/
def crisisCapacityPath (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ xi : ℕ → ℝ) : ℕ → ℝ
  | 0 => steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + α_lam
  | h + 1 => capacityNext ρ (crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ xi h)
      lamBar α_lam 0 γ_Ξ (Ξ (h + 1)) ψ k_SS σ_lam (xi (h + 1))

@[simp]
theorem crisisCapacityPath_zero (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ) (Ξ xi : ℕ → ℝ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ xi 0 =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + α_lam := rfl

@[simp]
theorem crisisCapacityPath_succ (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ xi : ℕ → ℝ) (h : ℕ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ xi (h + 1) =
      capacityNext ρ (crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ xi h)
        lamBar α_lam 0 γ_Ξ (Ξ (h + 1)) ψ k_SS σ_lam (xi (h + 1)) := rfl

/-- Exact unrolled AR(1) post-crisis capacity path (`eq:crisis_path`, Appendix A.7). -/
theorem crisisCapacityPath_eq (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ xi : ℕ → ℝ) (h : ℕ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ xi h =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam +
        (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) - Ξ₀) +
        ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1)) := by
  induction h with
  | zero =>
    simp
  | succ h ih =>
    rw [crisisCapacityPath_succ, ih, capacityNext_apply, aggCapacityTarget_apply]
    have hpol : ∑ j ∈ Finset.range (h + 1), ρ ^ (h + 1 - 1 - j) * (Ξ (j + 1) - Ξ₀) =
        ρ * (∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) - Ξ₀)) + (Ξ (h + 1) - Ξ₀) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hterm : ρ ^ (h + 1 - 1 - h) * (Ξ (h + 1) - Ξ₀) = Ξ (h + 1) - Ξ₀ := by
        have hexp : h + 1 - 1 - h = 0 := by omega
        rw [hexp]
        simp
      rw [hterm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < h := Finset.mem_range.mp hj
      have hexp : h + 1 - 1 - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    have hshk : ∑ j ∈ Finset.range (h + 1), ρ ^ (h + 1 - 1 - j) * (σ_lam * xi (j + 1)) =
        ρ * (∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1))) +
          σ_lam * xi (h + 1) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hterm : ρ ^ (h + 1 - 1 - h) * (σ_lam * xi (h + 1)) = σ_lam * xi (h + 1) := by
        have hexp : h + 1 - 1 - h = 0 := by omega
        rw [hexp]
        simp
      rw [hterm]
      congr 1
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < h := Finset.mem_range.mp hj
      have hexp : h + 1 - 1 - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
      ring
    rw [hpol, hshk, steadyStateMean_apply, pow_succ']
    ring

/-- Unrolled deterministic post-crisis capacity path when idiosyncratic innovations vanish
(`xi = 0`). -/
theorem crisisCapacityPath_zero_shock (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ : ℕ → ℝ) (h : ℕ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam Ξ (fun _ ↦ 0) h =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam +
        (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) - Ξ₀) := by
  rw [crisisCapacityPath_eq]
  simp

private lemma integrable_finset_sum_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    Integrable (fun ω ↦ ∑ j ∈ s, f j ω) P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ j ∈ insert a s, f j ω) =
        fun ω ↦ f a ω + ∑ j ∈ s, f j ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj))

private lemma integral_finset_sum_fun {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {s : Finset ℕ} {f : ℕ → Ω → ℝ} (hf : ∀ j ∈ s, Integrable (f j) P) :
    ∫ ω, ∑ j ∈ s, f j ω ∂P = ∑ j ∈ s, ∫ ω, f j ω ∂P := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp
  | @insert a s ha ih =>
    have hfun : (fun ω ↦ ∑ j ∈ insert a s, f j ω) =
        fun ω ↦ f a ω + ∑ j ∈ s, f j ω := by
      ext ω
      exact Finset.sum_insert ha
    rw [hfun, Finset.sum_insert ha,
      integral_add (hf a (Finset.mem_insert_self a s))
        (integrable_finset_sum_fun fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)),
      ih fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)]

/-- Conditional expectation `E_0[λ_{i,h}]` of the post-crisis capacity path under zero-mean
innovations (`eq:crisis_path`, Appendix A.7). -/
theorem crisisCapacityPath_expected {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ)
    (Ξ xi : ℕ → Ω → ℝ) (hΞ : ∀ j, Integrable (Ξ j) P)
    (hxi_int : ∀ j, Integrable (xi j) P) (hxi_mean : ∀ j, ∫ ω, xi j ω ∂P = 0) (h : ℕ) :
    ∫ ω, crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam
        (fun t ↦ Ξ t ω) (fun t ↦ xi t ω) h ∂P =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam +
        (1 - ρ) * γ_Ξ *
          ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * ∫ ω, (Ξ (j + 1) ω - Ξ₀) ∂P := by
  have hfun : (fun ω ↦ crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam
      (fun t ↦ Ξ t ω) (fun t ↦ xi t ω) h) =
      fun ω ↦ (steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam) +
        (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) ω - Ξ₀) +
        ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1) ω) := by
    ext ω
    exact crisisCapacityPath_eq lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam
      (fun t ↦ Ξ t ω) (fun t ↦ xi t ω) h
  rw [hfun]
  have hint_pol_term : ∀ j ∈ Finset.range h,
      Integrable (fun ω ↦ ρ ^ (h - 1 - j) * (Ξ (j + 1) ω - Ξ₀)) P := fun j _ ↦
    ((hΞ (j + 1)).sub (integrable_const Ξ₀)).const_mul _
  have hint_pol : Integrable
      (fun ω ↦ (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) ω - Ξ₀)) P :=
    (integrable_finset_sum_fun hint_pol_term).const_mul _
  have hint_shk_term : ∀ j ∈ Finset.range h,
      Integrable (fun ω ↦ ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1) ω)) P := fun j _ ↦
    ((hxi_int (j + 1)).const_mul σ_lam).const_mul _
  have hint_shk : Integrable
      (fun ω ↦ ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1) ω)) P :=
    integrable_finset_sum_fun hint_shk_term
  have hint_const :
      Integrable (fun _ : Ω ↦ steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam) P :=
    integrable_const _
  have hadd₁ := integral_add
    (f := fun ω ↦ (steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + ρ ^ h * α_lam) +
      (1 - ρ) * γ_Ξ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * (Ξ (j + 1) ω - Ξ₀))
    (hint_const.add hint_pol) hint_shk
  have hadd₂ := integral_add hint_const hint_pol
  rw [hadd₁, hadd₂, integral_const]
  simp only [probReal_univ, one_smul]
  rw [integral_const_mul, integral_finset_sum_fun hint_pol_term,
    integral_finset_sum_fun hint_shk_term]
  have hpol_sum : ∑ j ∈ Finset.range h, ∫ ω, ρ ^ (h - 1 - j) * (Ξ (j + 1) ω - Ξ₀) ∂P =
      ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) * ∫ ω, (Ξ (j + 1) ω - Ξ₀) ∂P :=
    Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hshk_sum : ∑ j ∈ Finset.range h, ∫ ω, ρ ^ (h - 1 - j) * (σ_lam * xi (j + 1) ω) ∂P = 0 := by
    refine Finset.sum_eq_zero fun j _ ↦ ?_
    rw [integral_const_mul, integral_const_mul, hxi_mean (j + 1), mul_zero, mul_zero]
  rw [hpol_sum, hshk_sum, add_zero]

/-- Geometric sum identity `(1 - ρ) ∑_{j=0}^{h-1} ρ^{h-1-j} = 1 - ρ^h` linking the one-period
weight `(1 - ρ)` to the cumulative factor `(1 - ρ^h)` under a constant policy shift. -/
theorem one_sub_mul_geom_sum_rev (ρ : ℝ) (h : ℕ) :
    (1 - ρ) * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) = 1 - ρ ^ h := by
  induction h with
  | zero => simp
  | succ h ih =>
    rw [Finset.sum_range_succ]
    have hlast : ρ ^ (h + 1 - 1 - h) = 1 := by
      have hexp : h + 1 - 1 - h = 0 := by omega
      rw [hexp, pow_zero]
    have hshift : ∑ j ∈ Finset.range h, ρ ^ (h + 1 - 1 - j) =
        ρ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j hj ↦ ?_
      have hjlt : j < h := Finset.mem_range.mp hj
      have hexp : h + 1 - 1 - j = (h - 1 - j) + 1 := by omega
      rw [hexp, pow_succ']
    rw [hlast, hshift]
    calc
      (1 - ρ) * (ρ * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j) + 1)
        = ρ * ((1 - ρ) * ∑ j ∈ Finset.range h, ρ ^ (h - 1 - j)) + (1 - ρ) := by ring
      _ = ρ * (1 - ρ ^ h) + (1 - ρ) := by rw [ih]
      _ = 1 - ρ ^ (h + 1) := by rw [pow_succ']; ring

/-- Analytical impulse response function `\mathrm{IRF}_\lambda(h) = \rho^h \alpha_\lambda`
(`eq:irf`, Section 3.6). -/
def analyticalIRF (ρ α_lam : ℝ) (h : ℕ) : ℝ :=
  ρ ^ h * α_lam

theorem analyticalIRF_def :
    analyticalIRF = fun ρ α_lam h ↦ ρ ^ h * α_lam := rfl

@[simp]
theorem analyticalIRF_apply (ρ α_lam : ℝ) (h : ℕ) :
    analyticalIRF ρ α_lam h = ρ ^ h * α_lam := rfl

/-- In the absence of policy intervention (`Ξ_t = Ξ₀`) and idiosyncratic shocks, the capacity
trajectory simplifies to `\lambda^{SS} + \rho^h \alpha_\lambda` (`eq:irf`). -/
theorem crisisCapacityPath_noPolicy (lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam : ℝ) (h : ℕ) :
    crisisCapacityPath lamBar α_lam γ_Ξ Ξ₀ ψ k_SS ρ σ_lam (fun _ ↦ Ξ₀) (fun _ ↦ 0) h =
      steadyStateMean lamBar γ_Ξ Ξ₀ ψ k_SS + analyticalIRF ρ α_lam h := by
  rw [crisisCapacityPath_zero_shock]
  simp [analyticalIRF_apply]

/-- Half-life of a capacity shock `h_{1/2} = \log 2 / \log(1 / \rho)` (Section 3.6,
Appendix A.7). -/
noncomputable def halfLife (ρ : ℝ) : ℝ :=
  Real.log 2 / Real.log (1 / ρ)

theorem halfLife_def :
    halfLife = fun ρ ↦ Real.log 2 / Real.log (1 / ρ) := rfl

@[simp]
theorem halfLife_apply (ρ : ℝ) :
    halfLife ρ = Real.log 2 / Real.log (1 / ρ) := rfl

private lemma log_one_div_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    0 < Real.log (1 / ρ) :=
  Real.log_pos (one_lt_one_div hρ₀ hρ₁)

/-- For `0 < ρ < 1`, the shock half-life `h_{1/2}` is strictly positive. -/
theorem halfLife_pos {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    0 < halfLife ρ :=
  div_pos (Real.log_pos (by norm_num)) (log_one_div_pos hρ₀ hρ₁)

/-- Exact half-life property: for `0 < ρ < 1`, `\rho^{h_{1/2}} = 1 / 2` (Appendix A.7). -/
theorem rpow_halfLife {ρ : ℝ} (hρ₀ : 0 < ρ) (hρ₁ : ρ < 1) :
    ρ ^ halfLife ρ = 1 / 2 := by
  have hlog_inv : Real.log (1 / ρ) = -Real.log ρ := by
    rw [one_div, Real.log_inv]
  have hlog_ne : Real.log ρ ≠ 0 := neg_ne_zero.mp (hlog_inv ▸ (log_one_div_pos hρ₀ hρ₁).ne')
  rw [Real.rpow_def_of_pos hρ₀, halfLife_apply]
  have hexp : Real.log ρ * (Real.log 2 / Real.log (1 / ρ)) = Real.log (1 / 2) := by
    rw [hlog_inv, one_div, Real.log_inv]
    field_simp [hlog_ne]
  rw [hexp, Real.exp_log (by norm_num)]

/-- Shock half-life `h_{1/2}` is strictly increasing in persistence `ρ` on `(0, 1)`. -/
theorem halfLife_strictMono {ρ₁ ρ₂ : ℝ} (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hρ₂ : ρ₂ < 1) :
    halfLife ρ₁ < halfLife ρ₂ := by
  have hρ₂₀ : 0 < ρ₂ := hρ₁.trans hρ₁₂
  simp only [halfLife_apply]
  refine div_lt_div_of_pos_left (Real.log_pos (by norm_num)) (log_one_div_pos hρ₂₀ hρ₂) ?_
  exact Real.log_lt_log (one_div_pos.mpr hρ₂₀) (one_div_lt_one_div_of_lt hρ₁ hρ₁₂)

/-- Corollary 1 (`cor:halflife`): verified numerical bounds for U.S. persistence (`ρ = 0.93`,
`h_{1/2} ∈ (9.5, 9.56)`, reported as `≈ 9.5` quarters) and Brazilian persistence (`ρ = 0.90`,
`h_{1/2} ∈ (6.57, 6.60)`, reported as `≈ 6.6` quarters). -/
theorem cor_halflife_bounds :
    (9.5 < halfLife 0.93 ∧ halfLife 0.93 < 9.56) ∧
      (6.57 < halfLife 0.90 ∧ halfLife 0.90 < 6.60) := by
  have hlog2_lt : Real.log 2 < 0.6931471808 := Real.log_two_lt_d9
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩⟩
  · -- 9.5 < halfLife 0.93
    have hlog93 : 0 < Real.log (1 / (0.93 : ℝ)) := log_one_div_pos (by norm_num) (by norm_num)
    rw [halfLife_apply, lt_div_iff₀ hlog93]
    have hpow : ((1 / (0.93 : ℝ)) ^ (19 : ℕ)) < (2 : ℝ) ^ (2 : ℕ) := by norm_num
    have hlt := Real.lt_log_of_pow_lt (by norm_num) hpow
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  · -- halfLife 0.93 < 9.56
    have hlog93 : 0 < Real.log (1 / (0.93 : ℝ)) := log_one_div_pos (by norm_num) (by norm_num)
    rw [halfLife_apply, div_lt_iff₀ hlog93]
    have hlow : 2 * (7 / 93 : ℝ) / ((7 / 93 : ℝ) + 2) < Real.log (1 + (7 / 93 : ℝ)) :=
      Real.lt_log_one_add_of_pos (by norm_num)
    have h1 : (1 : ℝ) + 7 / 93 = 1 / 0.93 := by norm_num
    rw [h1] at hlow
    linarith
  · -- 6.57 < halfLife 0.90
    have hlog90 : 0 < Real.log (1 / (0.90 : ℝ)) := log_one_div_pos (by norm_num) (by norm_num)
    rw [halfLife_apply, lt_div_iff₀ hlog90]
    have hpow : ((1 / (0.90 : ℝ)) ^ (46 : ℕ)) < (2 : ℝ) ^ (7 : ℕ) := by norm_num
    have hlt := Real.lt_log_of_pow_lt (by norm_num) hpow
    rw [Real.log_pow] at hlt
    push_cast at hlt
    linarith
  · -- halfLife 0.90 < 6.60
    have hlog90 : 0 < Real.log (1 / (0.90 : ℝ)) := log_one_div_pos (by norm_num) (by norm_num)
    rw [halfLife_apply, div_lt_iff₀ hlog90]
    have hlow : 2 * (1 / 9 : ℝ) / ((1 / 9 : ℝ) + 2) < Real.log (1 + (1 / 9 : ℝ)) :=
      Real.lt_log_one_add_of_pos (by norm_num)
    have h1 : (1 : ℝ) + 1 / 9 = 1 / 0.90 := by norm_num
    rw [h1] at hlow
    linarith

end Papers.arxiv_2606_11566
