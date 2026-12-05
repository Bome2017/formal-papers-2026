module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Valerii Kremnev, "Critical volatility
   threshold for log-normal to power-law transition", arXiv:2601.01269 (v1),
   https://arxiv.org/abs/2601.01269. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.Probability.Distributions.Gaussian.Cdf
public import TauCeti.Probability.Finance.BlackScholes.Basic
public import TauCeti.Probability.Finance.BlackScholes.Extension

import PaperLib.Probability.Distributions.RectifiedGaussian.Univariate
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Gaussian.Basic

/-!
# Black-Scholes ATM Reduction and Rectified Gaussian Expectation (Section 2)

Formalization of Section 2 of Valerii Kremnev's *Critical Volatility Threshold for Log-Normal to
Power-Law Transition* (`arXiv:2601.01269v1`):

1. **Standard Black-Scholes framework (Section 2.1)**: reuses `TauCeti.BlackScholes.callPrice`,
   `dPlus`, `dMinus`, and `riskNeutralPrice_call` to relate the risk-neutral European call
   expectation `exp (-r * τ) * ∫ max (S_τ - K) 0` to `callPrice s r σ K τ`.
2. **ATM special case and `r → 0` high-volatility limit (Section 2.2)**: evaluates `dPlus` and
   `dMinus` at `s = K`, shows exact reduction `callPrice K 0 σ K τ = K * (2 * Φ(σ√τ / 2) - 1)`
   when `r = 0`, and proves the continuous limit `callPrice K r σ K τ → K * (2 * Φ(σ√τ / 2) - 1)`
   as `r → 0`.
3. **Rectified Gaussian expectation and `rectifiedGain` `g(z)` (Sections 2.3-2.5)**: defines
   `rectifiedGain z = z * ∫_{-∞}^{z} exp(-t²/2) dt + exp(-z²/2)` and connects it to the
   canonical `ProbabilityTheory.integral_max_zero_gaussianReal` formula:
   `∫ max x 0 ∂N(μ, σ²) = (σ / √(2π)) * g(μ / σ)` for `σ > 0`, together with the `σ = 0`
   boundary value `max μ 0`.

## Main declarations

* `Papers.arxiv_2601_01269.bsCallRiskNeutralFormula`: Black-Scholes risk-neutral call formula.
* `Papers.arxiv_2601_01269.dPlus_atm`, `Papers.arxiv_2601_01269.dMinus_atm`: ATM `d₊`, `d₋`.
* `Papers.arxiv_2601_01269.callPrice_atm_zero_rate`: `C = K * (2 * Φ(σ√τ / 2) - 1)` at `r = 0`.
* `Papers.arxiv_2601_01269.tendsto_callPrice_atm_rate_zero`: `r → 0` ATM limit.
* `Papers.arxiv_2601_01269.rectifiedGain`: unnormalized rectified Gaussian factor `g(z)`.
* `Papers.arxiv_2601_01269.rectifiedGain_eq_stdNormal`:
  `g(z) = √(2π) * (z * Φ(z) + φ(z))`.
* `Papers.arxiv_2601_01269.integral_max_zero_eq_rectifiedGain`:
  `𝔼[max(X, 0)] = (σ / √(2π)) * g(μ / σ)` for `X ~ N(μ, σ²)` (`σ > 0`).

## Source correspondence

* `main.tex`:
  - Section 2.1 (`#standard-framework`): `bsCallRiskNeutralFormula`.
  - Section 2.2 (`#atm-special-case`): `dPlus_atm`, `dMinus_atm`, `dMinus_atm_zero_rate`,
    `callPrice_atm_zero_rate`, `tendsto_callPrice_atm_rate_zero`.
  - Section 2.4 (`#rectified-gaussian-expectations`): `rectifiedGaussianExpectation`,
    `rectifiedGaussianExpectation_eq_stdNormal`, `rectifiedGaussianExpectation_div_sigma`.
  - Section 2.5 (`#the-function-gz`): `rectifiedGain`, `rectifiedGain_def`,
    `rectifiedGain_eq_stdNormal`, `rectifiedGain_zero`, `integral_max_zero_eq_rectifiedGain`.

## Formalization Notes

None for Section 2 (`main.tex` lines 287-399).
-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Real Set TauCeti.BlackScholes TauCeti.Probability
open scoped NNReal Topology

namespace Papers.arxiv_2601_01269

/-! ### Section 2.1–2.2: Black–Scholes Framework and ATM Limit -/

section BlackScholesATM

/-- **Section 2.1 (Standard Framework)**: for `s, K, σ, τ > 0`, the discounted risk-neutral
expectation `exp (-r * τ) * E[(S_τ - K)⁺]` of geometric Brownian terminal spot `S_τ` agrees with
the Black–Scholes call formula `callPrice s r σ K τ = s Φ(d₊) - K e^{-rτ} Φ(d₋)`. -/
theorem bsCallRiskNeutralFormula {s K σ τ : ℝ} (r : ℝ)
    (hs : 0 < s) (hσ : 0 < σ) (hK : 0 < K) (hτ : 0 < τ) :
    riskNeutralPrice (fun x ↦ max (x - K) 0) s r σ τ = callPrice s r σ K τ := by
  have hpay : (fun x : ℝ ↦ max (x - K) 0) = fun x : ℝ ↦ (x - K)⁺ := rfl
  rw [hpay]
  exact riskNeutralPrice_call hs hσ hK hτ

/-- **Section 2.2 (ATM `d₊`)**: for an at-the-money option (`s = K > 0`) with `σ > 0` and
`τ > 0`, `d₊ = (r + σ² / 2) / σ * √τ`. -/
theorem dPlus_atm {K σ τ : ℝ} (r : ℝ) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    dPlus K r σ K τ = (r + σ ^ 2 / 2) / σ * √τ := by
  rw [dPlus_def, div_self hK.ne', log_one, zero_add]
  have hrt : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsq : τ = √τ * √τ := (Real.mul_self_sqrt hτ.le).symm
  calc
    (r + σ ^ 2 / 2) * τ / (σ * √τ)
        = (r + σ ^ 2 / 2) * (√τ * √τ) / (σ * √τ) := by rw [← hsq]
    _ = (r + σ ^ 2 / 2) / σ * √τ := by field_simp [hσ.ne', hrt]

/-- **Section 2.2 (ATM `d₋`)**: for an at-the-money option (`s = K > 0`) with `σ > 0` and
`τ > 0`, `d₋ = (r - σ² / 2) / σ * √τ`. -/
theorem dMinus_atm {K σ τ : ℝ} (r : ℝ) (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    dMinus K r σ K τ = (r - σ ^ 2 / 2) / σ * √τ := by
  rw [dMinus_eq, div_self hK.ne', log_one, zero_add]
  have hrt : √τ ≠ 0 := (Real.sqrt_pos.mpr hτ).ne'
  have hsq : τ = √τ * √τ := (Real.mul_self_sqrt hτ.le).symm
  calc
    (r - σ ^ 2 / 2) * τ / (σ * √τ)
        = (r - σ ^ 2 / 2) * (√τ * √τ) / (σ * √τ) := by rw [← hsq]
    _ = (r - σ ^ 2 / 2) / σ * √τ := by field_simp [hσ.ne', hrt]

/-- When `r = 0` at-the-money (`s = K > 0`), `d₋ = -d₊ = -(σ * √τ / 2)`. -/
theorem dMinus_atm_zero_rate {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    dMinus K 0 σ K τ = -dPlus K 0 σ K τ := by
  rw [dMinus_atm 0 hK hσ hτ, dPlus_atm 0 hK hσ hτ]
  ring

/-- At `r = 0`, the ATM Black–Scholes call price reduces exactly to
`K * (2 * Φ(σ √τ / 2) - 1)`. -/
theorem callPrice_atm_zero_rate {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    callPrice K 0 σ K τ = K * (2 * cdf (gaussianReal 0 1) (σ * √τ / 2) - 1) := by
  rw [callPrice_def, neg_zero, zero_mul, Real.exp_zero, mul_one,
    dMinus_atm_zero_rate hK hσ hτ, cdf_gaussianReal_zero_one_neg,
    dPlus_atm 0 hK hσ hτ]
  have hd : (0 + σ ^ 2 / 2) / σ * √τ = σ * √τ / 2 := by
    field_simp [hσ.ne']
    ring
  rw [hd]
  ring

/-- **Section 2.2 (`r → 0` regime)**: as the risk-free rate `r → 0` (the high-volatility regime
`r ≪ σ`), the ATM Black–Scholes call price converges to `K * (2 * Φ(σ √τ / 2) - 1)`. -/
theorem tendsto_callPrice_atm_rate_zero {K σ τ : ℝ} (hK : 0 < K) (hσ : 0 < σ) (hτ : 0 < τ) :
    Tendsto (fun r : ℝ ↦ callPrice K r σ K τ) (𝓝 0)
      (𝓝 (K * (2 * cdf (gaussianReal 0 1) (σ * √τ / 2) - 1))) := by
  rw [← callPrice_atm_zero_rate hK hσ hτ]
  have hcdf_cont : Continuous (cdf (gaussianReal 0 1)) :=
    continuous_iff_continuousAt.mpr fun x ↦
      (hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).continuousAt
  have hd_plus_cont : Continuous (fun r : ℝ ↦ dPlus K r σ K τ) := by
    have hfun : (fun r : ℝ ↦ dPlus K r σ K τ) = fun r : ℝ ↦ (r + σ ^ 2 / 2) / σ * √τ :=
      funext fun r ↦ dPlus_atm r hK hσ hτ
    rw [hfun]
    fun_prop
  have hd_minus_cont : Continuous (fun r : ℝ ↦ dMinus K r σ K τ) := by
    have hfun : (fun r : ℝ ↦ dMinus K r σ K τ) = fun r : ℝ ↦ (r - σ ^ 2 / 2) / σ * √τ :=
      funext fun r ↦ dMinus_atm r hK hσ hτ
    rw [hfun]
    fun_prop
  have hcall_cont : Continuous (fun r : ℝ ↦ callPrice K r σ K τ) := by
    simp_rw [callPrice_def]
    have hexp : Continuous (fun r : ℝ ↦ Real.exp (-r * τ)) := by fun_prop
    exact (continuous_const.mul (hcdf_cont.comp hd_plus_cont)).sub
      ((continuous_const.mul hexp).mul (hcdf_cont.comp hd_minus_cont))
  exact hcall_cont.continuousAt

end BlackScholesATM

/-! ### Section 2.4–2.5: Rectified Gaussian Expectation and `g(z)` -/

section RectifiedGaussian

/-- **Section 2.4**: expected value `E[max(X, 0)]` for `X ~ N(μ, σ²)` (`σ ≥ 0`), defined on the
canonical `ProbabilityTheory.gaussianReal` measure. -/
def rectifiedGaussianExpectation (μ σ : ℝ) : ℝ :=
  ∫ x : ℝ, max x 0 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩)

/-- Definitional unfolding of `rectifiedGaussianExpectation`. -/
theorem rectifiedGaussianExpectation_def (μ σ : ℝ) :
    rectifiedGaussianExpectation μ σ =
      ∫ x : ℝ, max x 0 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) := by
  unfold rectifiedGaussianExpectation
  rfl

/-- **Section 2.4 closed form**: for `σ > 0`, `E[max(X, 0)] = μ * Φ(μ / σ) + σ * φ(μ / σ)`. -/
theorem rectifiedGaussianExpectation_eq_stdNormal (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    rectifiedGaussianExpectation μ σ =
      μ * cdf (gaussianReal 0 1) (μ / σ) + σ * gaussianPDFReal 0 1 (μ / σ) := by
  rw [rectifiedGaussianExpectation_def, integral_max_zero_gaussianReal μ hσ]
  ring

/-- **Section 2.5 normalized form**: `E[max(X, 0)] / σ = z * Φ(z) + φ(z)` where `z = μ / σ`. -/
theorem rectifiedGaussianExpectation_div_sigma (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    rectifiedGaussianExpectation μ σ / σ =
      (μ / σ) * cdf (gaussianReal 0 1) (μ / σ) + gaussianPDFReal 0 1 (μ / σ) := by
  rw [rectifiedGaussianExpectation_eq_stdNormal μ hσ]
  field_simp [hσ.ne']

/-- **Section 2.5**: the unnormalized rectified Gaussian function
`g(z) = z * ∫ t in Iic z, exp (-(t ^ 2 / 2)) + exp (-(z ^ 2 / 2))`. -/
def rectifiedGain (z : ℝ) : ℝ :=
  z * (∫ t in Set.Iic z, Real.exp (-(t ^ 2 / 2))) + Real.exp (-(z ^ 2 / 2))

/-- Definitional unfolding of `rectifiedGain`. -/
theorem rectifiedGain_def (z : ℝ) :
    rectifiedGain z =
      z * (∫ t in Set.Iic z, Real.exp (-(t ^ 2 / 2))) + Real.exp (-(z ^ 2 / 2)) := by
  unfold rectifiedGain
  rfl

/-- `rectifiedGain` satisfies `g(z) = √(2π) * (z * Φ(z) + φ(z))`. -/
theorem rectifiedGain_eq_stdNormal (z : ℝ) :
    rectifiedGain z =
      √(2 * π) * (z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z) := by
  have hcdf : cdf (gaussianReal 0 1) z =
      (√(2 * π))⁻¹ * ∫ t in Set.Iic z, Real.exp (-(t ^ 2 / 2)) := by
    rw [cdf_gaussianReal_eq 0 one_ne_zero z, ← integral_Iic_gaussianPDFReal 0 one_ne_zero z]
    have hpdf : ∀ t : ℝ, gaussianPDFReal 0 1 t = (√(2 * π))⁻¹ * Real.exp (-(t ^ 2 / 2)) :=
      gaussianPDFReal_zero_one
    simp_rw [hpdf, integral_const_mul]
  rw [rectifiedGain_def, hcdf, gaussianPDFReal_zero_one]
  have hsqrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt]

/-- Evaluation at zero: `g(0) = 1`. -/
@[simp]
theorem rectifiedGain_zero : rectifiedGain 0 = 1 := by
  rw [rectifiedGain_def, zero_mul, zero_add]
  norm_num

/-- **Section 2.5 strict positivity**: `0 < g(z)` for every `z : ℝ`. -/
theorem rectifiedGain_pos (z : ℝ) : 0 < rectifiedGain z := by
  rw [rectifiedGain_eq_stdNormal]
  have hnorm : 0 < z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z := by
    have hcdf_pos : 0 < cdf (gaussianReal 0 1) z := cdf_gaussianReal_pos 0 one_ne_zero z
    have hpdf_pos : 0 < gaussianPDFReal 0 1 z := gaussianPDFReal_pos 0 1 z one_ne_zero
    rcases le_or_gt 0 z with hz | hz
    · exact add_pos_of_nonneg_of_pos (mul_nonneg hz hcdf_pos.le) hpdf_pos
    · have h1_eq : (⟨(1 : ℝ) ^ 2, sq_nonneg 1⟩ : ℝ≥0) = 1 := by ext; norm_num
      have hpos_int : 0 < ∫ x : ℝ, max x 0 ∂(gaussianReal z 1) := by
        have hmin : (1 : ℝ) * (gaussianReal z 1).real (Set.Ioi 1) ≤
            ∫ x in Set.Ioi 1, max x 0 ∂(gaussianReal z 1) := by
          have hint_const : ∫ _ in Set.Ioi (1 : ℝ), (1 : ℝ) ∂(gaussianReal z 1) =
              (1 : ℝ) * (gaussianReal z 1).real (Set.Ioi 1) := by
            rw [setIntegral_const, smul_eq_mul, mul_comm]
          rw [← hint_const]
          refine setIntegral_mono_on (integrable_const 1).integrableOn
            (integrable_max_zero_gaussianReal z 1).integrableOn measurableSet_Ioi fun x hx ↦ ?_
          have hx1 : (1 : ℝ) ≤ x := hx.out.le
          exact hx1.trans (le_max_left x 0)
        have htail : 0 < (gaussianReal z 1).real (Set.Ioi 1) := by
          rw [measureReal_Ioi_gaussianReal_eq_cdf z one_ne_zero 1]
          exact cdf_gaussianReal_pos 0 one_ne_zero _
        have hmono : ∫ x in Set.Ioi 1, max x 0 ∂(gaussianReal z 1) ≤
            ∫ x : ℝ, max x 0 ∂(gaussianReal z 1) :=
          setIntegral_le_integral (integrable_max_zero_gaussianReal z 1)
            (ae_of_all _ fun x ↦ le_max_right x 0)
        linarith [mul_pos one_pos htail]
      have hform := integral_max_zero_gaussianReal z one_pos
      rw [h1_eq, div_one, one_mul] at hform
      calc
        (0 : ℝ) < ∫ x : ℝ, max x 0 ∂(gaussianReal z 1) := hpos_int
        _ = gaussianPDFReal 0 1 z + z * cdf (gaussianReal 0 1) z := hform
        _ = z * cdf (gaussianReal 0 1) z + gaussianPDFReal 0 1 z := add_comm _ _
  exact mul_pos (Real.sqrt_pos.mpr (by positivity)) hnorm

/-- **Section 2.5**: exact formula `𝔼[max(X, 0)] = (σ / √(2π)) * g(μ / σ)` for `σ > 0`. -/
theorem integral_max_zero_eq_rectifiedGain (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    ∫ x : ℝ, max x 0 ∂(gaussianReal μ ⟨σ ^ 2, sq_nonneg σ⟩) =
      σ / √(2 * π) * rectifiedGain (μ / σ) := by
  rw [integral_max_zero_gaussianReal μ hσ, rectifiedGain_eq_stdNormal]
  have hsqrt : √(2 * π) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  field_simp [hsqrt]
  ring

/-- `rectifiedGaussianExpectation` expressed via `rectifiedGain` for `σ > 0`. -/
theorem rectifiedGaussianExpectation_eq_rectifiedGain (μ : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    rectifiedGaussianExpectation μ σ = σ / √(2 * π) * rectifiedGain (μ / σ) := by
  rw [rectifiedGaussianExpectation_def]
  exact integral_max_zero_eq_rectifiedGain μ hσ

/-- At the zero-volatility boundary `σ = 0`, `rectifiedGaussianExpectation μ 0 = max μ 0`. -/
@[simp]
theorem rectifiedGaussianExpectation_zero_sigma (μ : ℝ) :
    rectifiedGaussianExpectation μ 0 = max μ 0 := by
  have h0 : (⟨(0 : ℝ) ^ 2, sq_nonneg 0⟩ : ℝ≥0) = 0 := by ext; simp
  rw [rectifiedGaussianExpectation_def, h0]
  exact integral_max_zero_gaussianReal_zero_var μ

end RectifiedGaussian

end Papers.arxiv_2601_01269
