module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Selma Benouadah, Mojtaba Vaezi, Ruizhan
   Shen, Hamid Jafarkhani, "End-to-End NOMA with Perfect and Quantized CSI Over Rayleigh Fading
   Channels", arXiv:2602.13446 (v1), https://arxiv.org/abs/2602.13446. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Probability.GaussianTail.CraigIntegral
public import Papers.arxiv_2602_13446.SystemModel

import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Probability.Distributions.Exponential.Basic

/-!
# QPSK–QPSK NOMA Symbol and Bit Error Rates Over Rayleigh Fading Channels

This module formalizes Appendix A of `arXiv:2602.13446v1` under standard
Lean axioms:

1. **Instantaneous AWGN QPSK–QPSK NOMA SER** (`\eqref{eq:ps_all}`, `\eqref{eq:gamma_a}`–
   `\eqref{eq:gamma_d}`): effective SNR variables $\xi_{k,j}$ with $E_b = P / 2$, in-phase SERs
   $P_{s,1}^I = \frac{1}{2}[Q(\sqrt{\xi_{1,1}}) + Q(\sqrt{\xi_{1,2}})]$ and
   $P_{s,2}^I = Q(\sqrt{\xi_{2,1}}) + \frac{1}{2} Q(\sqrt{\xi_{2,2}})$, and two-dimensional
   QPSK SER $P_{s,k} = 1 - (1 - P_{s,k}^I)^2$.
2. **In-phase Rayleigh-faded average SER (`Lemma 1`, `\eqref{eq:ps_avg_a}`–`\eqref{eq:ps_avg_b}`)**:
   averaging over $|h_k|^2 \sim \mathrm{Exp}((2\sigma_{h_k}^2)^{-1})$ via Craig's integral
   representation yields the exact closed-form expressions for $\bar{P}_{s,1}^I$ and
   $\bar{P}_{s,2}^I$ in terms of the mean SNRs $\bar{\xi}_{k,j}$.
3. **Exact total average SER under flat Rayleigh fading (sharp repair of `\eqref{eq:ps_avg_c}`)**:
   under flat complex Rayleigh fading $y_k = h_k x + n_k$, the I and Q branches share the common
   fading power $|h_k|^2$, so $\mathbb{E}[P_{s,k}(|h_k|^2)] = 2\bar{P}_{s,k}^I -
   \mathbb{E}[(P_{s,k}^I(|h_k|^2))^2]$, evaluated explicitly via Craig's double integral; the
   product formula $1 - (1 - \bar{P}_{s,k}^I)^2$ holds instead when the I and Q fading powers are
   independent.
4. **Gray-coded BER**: $P_{b,k} = \frac{1}{2} P_{s,k}$.

## Source correspondence

* `arXiv:2602.13446v1`, Appendix A (`main.tex:322–366`):
  - `\eqref{eq:ps_all}` (`\eqref{eq:ps_composite_a}`–`\eqref{eq:ps_ue2_awgn_c}`):
    `qpskCompositeSer`, `awgnInPhaseSer1`, `awgnInPhaseSer2`, `awgnSer1`, `awgnSer2`.
  - `\eqref{eq:gamma_a}`–`\eqref{eq:gamma_d}`: `bitEnergy`, `snrScale11`, `snrScale12`,
    `snrScale21`, `snrScale22`, `instXi11`, `instXi12`, `instXi21`, `instXi22`, `avgXi11`,
    `avgXi12`, `avgXi21`, `avgXi22`.
  - `Lemma 1` (`\label{lemma}`, `\eqref{eq:ps_avg_a}`–`\eqref{eq:ps_avg_c}`):
    `avgInPhaseSer1Formula`, `avgInPhaseSer2Formula`, `integral_awgnInPhaseSer1_rayleigh`,
    `integral_awgnInPhaseSer2_rayleigh`, `integral_awgnSer1_rayleigh`,
    `integral_awgnSer2_rayleigh`, `integral_indepIQ_awgnSer1_expMeasure`,
    `integral_indepIQ_awgnSer2_expMeasure`.
  - Gray-coded BER (`main.tex:366`): `grayQpskBer`, `integral_grayQpskBer_awgnSer1_rayleigh`,
    `integral_grayQpskBer_awgnSer2_rayleigh`.

## Flat-fading variance gap

For the universal strict inequality and concrete Rayleigh fading counterexamples showing that
the flat-fading average SER is strictly smaller than `1 - (1 - \bar{P}_{s,k}^I)²` in Lemma 1,
Eq. (8), see `Papers/arxiv_2602_13446/Errata.lean` and `README.md#formalization-notes`.
-/

public section

noncomputable section

namespace Papers.arxiv_2602_13446

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Bit Energy and Effective SNR Scale Factors -/

/-- Energy per bit `E_b = P / 2` for QPSK signaling at transmit power `P`. -/
def bitEnergy (P : ℝ) : ℝ := P / 2

theorem bitEnergy_def : bitEnergy = fun P ↦ P / 2 := by rfl

@[simp] theorem bitEnergy_apply (P : ℝ) : bitEnergy P = P / 2 := by rfl

/-- Non-random SNR scale factor `(E_b / σ₁²) (√(1 - α) + √α)²` for UE1's first Q-term. -/
def snrScale11 (α P σ₁ : ℝ) : ℝ :=
  (bitEnergy P / σ₁ ^ 2) * (Real.sqrt (1 - α) + Real.sqrt α) ^ 2

@[simp] theorem snrScale11_apply (α P σ₁ : ℝ) :
    snrScale11 α P σ₁ = (bitEnergy P / σ₁ ^ 2) * (Real.sqrt (1 - α) + Real.sqrt α) ^ 2 := by rfl

/-- Non-random SNR scale factor `(E_b / σ₁²) (√(1 - α) - √α)²` for UE1's second Q-term. -/
def snrScale12 (α P σ₁ : ℝ) : ℝ :=
  (bitEnergy P / σ₁ ^ 2) * (Real.sqrt (1 - α) - Real.sqrt α) ^ 2

@[simp] theorem snrScale12_apply (α P σ₁ : ℝ) :
    snrScale12 α P σ₁ = (bitEnergy P / σ₁ ^ 2) * (Real.sqrt (1 - α) - Real.sqrt α) ^ 2 := by rfl

/-- Non-random SNR scale factor `α E_b / σ₂²` for UE2's first Q-term. -/
def snrScale21 (α P σ₂ : ℝ) : ℝ :=
  α * bitEnergy P / σ₂ ^ 2

@[simp] theorem snrScale21_apply (α P σ₂ : ℝ) :
    snrScale21 α P σ₂ = α * bitEnergy P / σ₂ ^ 2 := by rfl

/-- Non-random SNR scale factor `(E_b / σ₂²) (√(1 - α) - √α)²` for UE2's second Q-term. -/
def snrScale22 (α P σ₂ : ℝ) : ℝ :=
  (bitEnergy P / σ₂ ^ 2) * (Real.sqrt (1 - α) - Real.sqrt α) ^ 2

@[simp] theorem snrScale22_apply (α P σ₂ : ℝ) :
    snrScale22 α P σ₂ = (bitEnergy P / σ₂ ^ 2) * (Real.sqrt (1 - α) - Real.sqrt α) ^ 2 := by rfl

theorem snrScale11_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₁ : ℝ) : 0 ≤ snrScale11 α P σ₁ := by
  rw [snrScale11_apply, bitEnergy_apply]; positivity

theorem snrScale12_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₁ : ℝ) : 0 ≤ snrScale12 α P σ₁ := by
  rw [snrScale12_apply, bitEnergy_apply]; positivity

theorem snrScale21_nonneg {α P : ℝ} (hα : 0 ≤ α) (hP : 0 ≤ P) (σ₂ : ℝ) :
    0 ≤ snrScale21 α P σ₂ := by
  rw [snrScale21_apply, bitEnergy_apply]; positivity

theorem snrScale22_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₂ : ℝ) : 0 ≤ snrScale22 α P σ₂ := by
  rw [snrScale22_apply, bitEnergy_apply]; positivity

theorem snrScale11_pos {α P σ₁ : ℝ} (hα : 0 < α) (hP : 0 < P) (hσ₁ : σ₁ ≠ 0) :
    0 < snrScale11 α P σ₁ := by
  have hsum_pos : 0 < Real.sqrt (1 - α) + Real.sqrt α :=
    add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) (Real.sqrt_pos.mpr hα)
  rw [snrScale11_apply, bitEnergy_apply]
  positivity

theorem snrScale21_pos {α P σ₂ : ℝ} (hα : 0 < α) (hP : 0 < P) (hσ₂ : σ₂ ≠ 0) :
    0 < snrScale21 α P σ₂ := by
  rw [snrScale21_apply, bitEnergy_apply]
  positivity

/-! ### Instantaneous and Mean Effective SNRs (`\eqref{eq:gamma_a}`–`\eqref{eq:gamma_d}`) -/

/-- Instantaneous effective SNR `ξ_{1,1}` as a function of channel power `y = |h₁|²`. -/
def instXi11 (α P σ₁ y : ℝ) : ℝ := snrScale11 α P σ₁ * y

@[simp] theorem instXi11_apply (α P σ₁ y : ℝ) :
    instXi11 α P σ₁ y = snrScale11 α P σ₁ * y := by rfl

/-- Instantaneous effective SNR `ξ_{1,2}` as a function of channel power `y = |h₁|²`. -/
def instXi12 (α P σ₁ y : ℝ) : ℝ := snrScale12 α P σ₁ * y

@[simp] theorem instXi12_apply (α P σ₁ y : ℝ) :
    instXi12 α P σ₁ y = snrScale12 α P σ₁ * y := by rfl

/-- Instantaneous effective SNR `ξ_{2,1}` as a function of channel power `y = |h₂|²`. -/
def instXi21 (α P σ₂ y : ℝ) : ℝ := snrScale21 α P σ₂ * y

@[simp] theorem instXi21_apply (α P σ₂ y : ℝ) :
    instXi21 α P σ₂ y = snrScale21 α P σ₂ * y := by rfl

/-- Instantaneous effective SNR `ξ_{2,2}` as a function of channel power `y = |h₂|²`. -/
def instXi22 (α P σ₂ y : ℝ) : ℝ := snrScale22 α P σ₂ * y

@[simp] theorem instXi22_apply (α P σ₂ y : ℝ) :
    instXi22 α P σ₂ y = snrScale22 α P σ₂ * y := by rfl

/-- Mean effective SNR `\bar{ξ}_{1,1}`, replacing `|h₁|²` by `2 σ_{h₁}²`. -/
def avgXi11 (α P σ₁ σ_h₁ : ℝ) : ℝ := instXi11 α P σ₁ (2 * σ_h₁ ^ 2)

@[simp] theorem avgXi11_apply (α P σ₁ σ_h₁ : ℝ) :
    avgXi11 α P σ₁ σ_h₁ = snrScale11 α P σ₁ * (2 * σ_h₁ ^ 2) := by rfl

/-- Mean effective SNR `\bar{ξ}_{1,2}`, replacing `|h₁|²` by `2 σ_{h₁}²`. -/
def avgXi12 (α P σ₁ σ_h₁ : ℝ) : ℝ := instXi12 α P σ₁ (2 * σ_h₁ ^ 2)

@[simp] theorem avgXi12_apply (α P σ₁ σ_h₁ : ℝ) :
    avgXi12 α P σ₁ σ_h₁ = snrScale12 α P σ₁ * (2 * σ_h₁ ^ 2) := by rfl

/-- Mean effective SNR `\bar{ξ}_{2,1}`, replacing `|h₂|²` by `2 σ_{h₂}²`. -/
def avgXi21 (α P σ₂ σ_h₂ : ℝ) : ℝ := instXi21 α P σ₂ (2 * σ_h₂ ^ 2)

@[simp] theorem avgXi21_apply (α P σ₂ σ_h₂ : ℝ) :
    avgXi21 α P σ₂ σ_h₂ = snrScale21 α P σ₂ * (2 * σ_h₂ ^ 2) := by rfl

/-- Mean effective SNR `\bar{ξ}_{2,2}`, replacing `|h₂|²` by `2 σ_{h₂}²`. -/
def avgXi22 (α P σ₂ σ_h₂ : ℝ) : ℝ := instXi22 α P σ₂ (2 * σ_h₂ ^ 2)

@[simp] theorem avgXi22_apply (α P σ₂ σ_h₂ : ℝ) :
    avgXi22 α P σ₂ σ_h₂ = snrScale22 α P σ₂ * (2 * σ_h₂ ^ 2) := by rfl

theorem avgXi11_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₁ σ_h₁ : ℝ) : 0 ≤ avgXi11 α P σ₁ σ_h₁ :=
  mul_nonneg (snrScale11_nonneg hP α σ₁) (by positivity)

theorem avgXi12_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₁ σ_h₁ : ℝ) : 0 ≤ avgXi12 α P σ₁ σ_h₁ :=
  mul_nonneg (snrScale12_nonneg hP α σ₁) (by positivity)

theorem avgXi21_nonneg {α P : ℝ} (hα : 0 ≤ α) (hP : 0 ≤ P) (σ₂ σ_h₂ : ℝ) :
    0 ≤ avgXi21 α P σ₂ σ_h₂ :=
  mul_nonneg (snrScale21_nonneg hα hP σ₂) (by positivity)

theorem avgXi22_nonneg {P : ℝ} (hP : 0 ≤ P) (α σ₂ σ_h₂ : ℝ) : 0 ≤ avgXi22 α P σ₂ σ_h₂ :=
  mul_nonneg (snrScale22_nonneg hP α σ₂) (by positivity)

/-- Under Rayleigh fading `h₁`, the instantaneous effective SNR `ξ_{1,1}(|h₁|²)` is exponentially
distributed with rate `(avgXi11 α P σ₁ σ_h₁)⁻¹` whenever `snrScale11 α P σ₁ > 0`. -/
theorem hasLaw_instXi11_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₁ : Ω → ℂ} {α P σ₁ σ_h₁ : ℝ} (hσh : 0 < σ_h₁) (hα : 0 < α) (hP : 0 < P) (hσ₁ : σ₁ ≠ 0)
    (hindep : IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas) :
    HasLaw (fun ω ↦ instXi11 α P σ₁ (channelPower (h₁ ω)))
      (expMeasure (avgXi11 α P σ₁ σ_h₁)⁻¹) P_meas := by
  have hsc := hasLaw_scaled_channelPower_expMeasure hσh (snrScale11_pos hα hP hσ₁) hindep hre him
  have hr : (2 * snrScale11 α P σ₁ * σ_h₁ ^ 2)⁻¹ = (avgXi11 α P σ₁ σ_h₁)⁻¹ := by
    rw [avgXi11_apply]; ring
  rwa [hr] at hsc

/-- Under Rayleigh fading `h₂`, the instantaneous effective SNR `ξ_{2,1}(|h₂|²)` is exponentially
distributed with rate `(avgXi21 α P σ₂ σ_h₂)⁻¹` whenever `snrScale21 α P σ₂ > 0`. -/
theorem hasLaw_instXi21_expMeasure {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₂ : Ω → ℂ} {α P σ₂ σ_h₂ : ℝ} (hσh : 0 < σ_h₂) (hα : 0 < α) (hP : 0 < P) (hσ₂ : σ₂ ≠ 0)
    (hindep : IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas) :
    HasLaw (fun ω ↦ instXi21 α P σ₂ (channelPower (h₂ ω)))
      (expMeasure (avgXi21 α P σ₂ σ_h₂)⁻¹) P_meas := by
  have hsc := hasLaw_scaled_channelPower_expMeasure hσh (snrScale21_pos hα hP hσ₂) hindep hre him
  have hr : (2 * snrScale21 α P σ₂ * σ_h₂ ^ 2)⁻¹ = (avgXi21 α P σ₂ σ_h₂)⁻¹ := by
    rw [avgXi21_apply]; ring
  rwa [hr] at hsc

/-! ### Instantaneous AWGN QPSK–QPSK NOMA SER (`\eqref{eq:ps_all}`) -/

/-- Two-dimensional QPSK symbol error probability `1 - (1 - p)²` built from identical orthogonal
in-phase and quadrature error probabilities `p`. -/
def qpskCompositeSer (p : ℝ) : ℝ := 1 - (1 - p) ^ 2

@[simp] theorem qpskCompositeSer_apply (p : ℝ) : qpskCompositeSer p = 1 - (1 - p) ^ 2 := by rfl

theorem qpskCompositeSer_eq_two_mul_sub_sq (p : ℝ) : qpskCompositeSer p = 2 * p - p ^ 2 := by
  rw [qpskCompositeSer_apply]; ring

/-- Instantaneous in-phase AWGN SER `P_{s,1}^I` for UE1 as a function of channel power `y`. -/
def awgnInPhaseSer1 (α P σ₁ y : ℝ) : ℝ :=
  (gaussianQ (Real.sqrt (instXi11 α P σ₁ y)) + gaussianQ (Real.sqrt (instXi12 α P σ₁ y))) / 2

@[simp] theorem awgnInPhaseSer1_apply (α P σ₁ y : ℝ) :
    awgnInPhaseSer1 α P σ₁ y =
      (gaussianQ (Real.sqrt (instXi11 α P σ₁ y)) +
        gaussianQ (Real.sqrt (instXi12 α P σ₁ y))) / 2 := by rfl

/-- Instantaneous in-phase AWGN SER `P_{s,2}^I` for UE2 as a function of channel power `y`. -/
def awgnInPhaseSer2 (α P σ₂ y : ℝ) : ℝ :=
  gaussianQ (Real.sqrt (instXi21 α P σ₂ y)) + gaussianQ (Real.sqrt (instXi22 α P σ₂ y)) / 2

@[simp] theorem awgnInPhaseSer2_apply (α P σ₂ y : ℝ) :
    awgnInPhaseSer2 α P σ₂ y =
      gaussianQ (Real.sqrt (instXi21 α P σ₂ y)) +
        gaussianQ (Real.sqrt (instXi22 α P σ₂ y)) / 2 := by rfl

/-- Instantaneous two-dimensional AWGN SER `P_{s,1}` for UE1 as a function of channel power `y`. -/
def awgnSer1 (α P σ₁ y : ℝ) : ℝ := qpskCompositeSer (awgnInPhaseSer1 α P σ₁ y)

@[simp] theorem awgnSer1_apply (α P σ₁ y : ℝ) :
    awgnSer1 α P σ₁ y = qpskCompositeSer (awgnInPhaseSer1 α P σ₁ y) := by rfl

/-- Instantaneous two-dimensional AWGN SER `P_{s,2}` for UE2 as a function of channel power `y`. -/
def awgnSer2 (α P σ₂ y : ℝ) : ℝ := qpskCompositeSer (awgnInPhaseSer2 α P σ₂ y)

@[simp] theorem awgnSer2_apply (α P σ₂ y : ℝ) :
    awgnSer2 α P σ₂ y = qpskCompositeSer (awgnInPhaseSer2 α P σ₂ y) := by rfl

theorem awgnInPhaseSer1_nonneg (α P σ₁ y : ℝ) : 0 ≤ awgnInPhaseSer1 α P σ₁ y := by
  rw [awgnInPhaseSer1_apply]
  linarith [gaussianQ_nonneg (Real.sqrt (instXi11 α P σ₁ y)),
    gaussianQ_nonneg (Real.sqrt (instXi12 α P σ₁ y))]

theorem awgnInPhaseSer1_le_one (α P σ₁ y : ℝ) : awgnInPhaseSer1 α P σ₁ y ≤ 1 := by
  rw [awgnInPhaseSer1_apply]
  linarith [gaussianQ_lt_one (Real.sqrt (instXi11 α P σ₁ y)),
    gaussianQ_lt_one (Real.sqrt (instXi12 α P σ₁ y))]

theorem awgnInPhaseSer2_nonneg (α P σ₂ y : ℝ) : 0 ≤ awgnInPhaseSer2 α P σ₂ y := by
  rw [awgnInPhaseSer2_apply]
  linarith [gaussianQ_nonneg (Real.sqrt (instXi21 α P σ₂ y)),
    gaussianQ_nonneg (Real.sqrt (instXi22 α P σ₂ y))]

theorem awgnInPhaseSer2_le_two (α P σ₂ y : ℝ) : awgnInPhaseSer2 α P σ₂ y ≤ 2 := by
  rw [awgnInPhaseSer2_apply]
  linarith [gaussianQ_lt_one (Real.sqrt (instXi21 α P σ₂ y)),
    gaussianQ_lt_one (Real.sqrt (instXi22 α P σ₂ y))]

theorem measurable_awgnInPhaseSer1 (α P σ₁ : ℝ) : Measurable (awgnInPhaseSer1 α P σ₁) := by
  unfold awgnInPhaseSer1 instXi11 instXi12
  fun_prop

theorem measurable_awgnInPhaseSer2 (α P σ₂ : ℝ) : Measurable (awgnInPhaseSer2 α P σ₂) := by
  unfold awgnInPhaseSer2 instXi21 instXi22
  fun_prop

theorem integrable_awgnInPhaseSer1_expMeasure {r : ℝ} (hr : 0 < r) (α P σ₁ : ℝ) :
    Integrable (awgnInPhaseSer1 α P σ₁) (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (1 : ℝ)).mono' (measurable_awgnInPhaseSer1 α P σ₁).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (awgnInPhaseSer1_nonneg α P σ₁ y)]
      exact awgnInPhaseSer1_le_one α P σ₁ y)

theorem integrable_awgnInPhaseSer1_sq_expMeasure {r : ℝ} (hr : 0 < r) (α P σ₁ : ℝ) :
    Integrable (fun y ↦ awgnInPhaseSer1 α P σ₁ y ^ 2) (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (1 : ℝ)).mono'
    ((measurable_awgnInPhaseSer1 α P σ₁).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [awgnInPhaseSer1_nonneg α P σ₁ y, awgnInPhaseSer1_le_one α P σ₁ y])

theorem integrable_awgnInPhaseSer2_expMeasure {r : ℝ} (hr : 0 < r) (α P σ₂ : ℝ) :
    Integrable (awgnInPhaseSer2 α P σ₂) (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (2 : ℝ)).mono' (measurable_awgnInPhaseSer2 α P σ₂).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (awgnInPhaseSer2_nonneg α P σ₂ y)]
      exact awgnInPhaseSer2_le_two α P σ₂ y)

theorem integrable_awgnInPhaseSer2_sq_expMeasure {r : ℝ} (hr : 0 < r) (α P σ₂ : ℝ) :
    Integrable (fun y ↦ awgnInPhaseSer2 α P σ₂ y ^ 2) (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (4 : ℝ)).mono'
    ((measurable_awgnInPhaseSer2 α P σ₂).pow_const 2).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      nlinarith [awgnInPhaseSer2_nonneg α P σ₂ y, awgnInPhaseSer2_le_two α P σ₂ y])

/-! ### Closed-Form Rayleigh Average In-Phase SER (`Lemma 1`, `\eqref{eq:ps_avg_a}`–`-b`) -/

/-- Closed-form Rayleigh-faded in-phase average SER `\bar{P}_{s,1}^I` (`\eqref{eq:ps_avg_a}`). -/
def avgInPhaseSer1Formula (ξ₁₁ ξ₁₂ : ℝ) : ℝ :=
  (2 - Real.sqrt (ξ₁₁ / (2 + ξ₁₁)) - Real.sqrt (ξ₁₂ / (2 + ξ₁₂))) / 4

@[simp] theorem avgInPhaseSer1Formula_apply (ξ₁₁ ξ₁₂ : ℝ) :
    avgInPhaseSer1Formula ξ₁₁ ξ₁₂ =
      (2 - Real.sqrt (ξ₁₁ / (2 + ξ₁₁)) - Real.sqrt (ξ₁₂ / (2 + ξ₁₂))) / 4 := by rfl

/-- Closed-form Rayleigh-faded in-phase average SER `\bar{P}_{s,2}^I` (`\eqref{eq:ps_avg_b}`). -/
def avgInPhaseSer2Formula (ξ₂₁ ξ₂₂ : ℝ) : ℝ :=
  (1 - Real.sqrt (ξ₂₁ / (2 + ξ₂₁))) / 2 + (1 - Real.sqrt (ξ₂₂ / (2 + ξ₂₂))) / 4

@[simp] theorem avgInPhaseSer2Formula_apply (ξ₂₁ ξ₂₂ : ℝ) :
    avgInPhaseSer2Formula ξ₂₁ ξ₂₂ =
      (1 - Real.sqrt (ξ₂₁ / (2 + ξ₂₁))) / 2 + (1 - Real.sqrt (ξ₂₂ / (2 + ξ₂₂))) / 4 := by rfl

private lemma integrable_gaussianQ_sqrt_mul_expMeasure {r : ℝ} (hr : 0 < r) (a : ℝ) :
    Integrable (fun y ↦ gaussianQ (Real.sqrt (a * y))) (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (1 : ℝ)).mono'
    (continuous_gaussianQ.measurable.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const_mul a))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (gaussianQ_nonneg _)]
      exact (gaussianQ_lt_one _).le)

private lemma integrable_gaussianQ_sqrt_prod_expMeasure {r : ℝ} (hr : 0 < r) (a b : ℝ) :
    Integrable (fun y ↦ gaussianQ (Real.sqrt (a * y)) * gaussianQ (Real.sqrt (b * y)))
      (expMeasure r) := by
  have _ : IsProbabilityMeasure (expMeasure r) := isProbabilityMeasure_expMeasure hr
  exact (integrable_const (1 : ℝ)).mono'
    ((continuous_gaussianQ.measurable.comp (Real.continuous_sqrt.measurable.comp
      (measurable_const_mul a))).mul
      (continuous_gaussianQ.measurable.comp (Real.continuous_sqrt.measurable.comp
        (measurable_const_mul b)))).aestronglyMeasurable
    (Filter.Eventually.of_forall fun y ↦ by
      rw [Real.norm_of_nonneg (mul_nonneg (gaussianQ_nonneg _) (gaussianQ_nonneg _))]
      nlinarith [gaussianQ_nonneg (Real.sqrt (a * y)), gaussianQ_lt_one (Real.sqrt (a * y)),
        gaussianQ_nonneg (Real.sqrt (b * y)), gaussianQ_lt_one (Real.sqrt (b * y))])

private lemma scale_div_eq_avg_div {σ_h a : ℝ} (hσh : σ_h ≠ 0) :
    a / (2 * (2 * σ_h ^ 2)⁻¹ + a) = (a * (2 * σ_h ^ 2)) / (2 + a * (2 * σ_h ^ 2)) := by
  have h2σ : 2 * σ_h ^ 2 ≠ 0 := mul_ne_zero two_ne_zero (pow_ne_zero 2 hσh)
  field_simp [h2σ]

/-- Exact evaluation of UE1's average in-phase SER `\bar{P}_{s,1}^I` (`\eqref{eq:ps_avg_a}`) under
`expMeasure ((2 * σ_{h₁}²)⁻¹)`. -/
theorem integral_awgnInPhaseSer1_expMeasure {σ_h₁ α P σ₁ : ℝ} (hσh : 0 < σ_h₁) (hP : 0 ≤ P) :
    ∫ y, awgnInPhaseSer1 α P σ₁ y ∂expMeasure ((2 * σ_h₁ ^ 2)⁻¹) =
      avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁) := by
  have hr : 0 < (2 * σ_h₁ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have ha₁ : 0 ≤ snrScale11 α P σ₁ := snrScale11_nonneg hP α σ₁
  have ha₂ : 0 ≤ snrScale12 α P σ₁ := snrScale12_nonneg hP α σ₁
  simp only [awgnInPhaseSer1_apply, instXi11_apply, instXi12_apply, div_eq_mul_inv]
  rw [integral_mul_const, integral_add (integrable_gaussianQ_sqrt_mul_expMeasure hr _)
    (integrable_gaussianQ_sqrt_mul_expMeasure hr _),
    integral_gaussianQ_sqrt_expMeasure hr ha₁, integral_gaussianQ_sqrt_expMeasure hr ha₂,
    avgInPhaseSer1Formula_apply, avgXi11_apply, avgXi12_apply,
    scale_div_eq_avg_div hσh.ne', scale_div_eq_avg_div hσh.ne']
  ring

/-- Exact evaluation of UE2's average in-phase SER `\bar{P}_{s,2}^I` (`\eqref{eq:ps_avg_b}`) under
`expMeasure ((2 * σ_{h₂}²)⁻¹)`. -/
theorem integral_awgnInPhaseSer2_expMeasure {σ_h₂ α P σ₂ : ℝ} (hσh : 0 < σ_h₂)
    (hα : 0 ≤ α) (hP : 0 ≤ P) :
    ∫ y, awgnInPhaseSer2 α P σ₂ y ∂expMeasure ((2 * σ_h₂ ^ 2)⁻¹) =
      avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂) := by
  have hr : 0 < (2 * σ_h₂ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have ha₁ : 0 ≤ snrScale21 α P σ₂ := snrScale21_nonneg hα hP σ₂
  have ha₂ : 0 ≤ snrScale22 α P σ₂ := snrScale22_nonneg hP α σ₂
  simp only [awgnInPhaseSer2_apply, instXi21_apply, instXi22_apply, div_eq_mul_inv]
  rw [integral_add (integrable_gaussianQ_sqrt_mul_expMeasure hr _)
    ((integrable_gaussianQ_sqrt_mul_expMeasure hr _).mul_const _), integral_mul_const,
    integral_gaussianQ_sqrt_expMeasure hr ha₁, integral_gaussianQ_sqrt_expMeasure hr ha₂,
    avgInPhaseSer2Formula_apply, avgXi21_apply, avgXi22_apply,
    scale_div_eq_avg_div hσh.ne', scale_div_eq_avg_div hσh.ne']
  ring

/-- Lemma 1 (`\eqref{eq:ps_avg_a}`) directly for a complex Rayleigh fading channel `h₁ : Ω → ℂ`. -/
theorem integral_awgnInPhaseSer1_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₁ : Ω → ℂ} {σ_h₁ α P σ₁ : ℝ} (hσh : 0 < σ_h₁) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas) :
    ∫ ω, awgnInPhaseSer1 α P σ₁ (channelPower (h₁ ω)) ∂P_meas =
      avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁) := by
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  rw [← integral_map hlaw.aemeasurable (measurable_awgnInPhaseSer1 α P σ₁).aestronglyMeasurable,
    hlaw.map_eq, integral_awgnInPhaseSer1_expMeasure hσh hP]

/-- Lemma 1 (`\eqref{eq:ps_avg_b}`) directly for a complex Rayleigh fading channel `h₂ : Ω → ℂ`. -/
theorem integral_awgnInPhaseSer2_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₂ : Ω → ℂ} {σ_h₂ α P σ₂ : ℝ} (hσh : 0 < σ_h₂) (hα : 0 ≤ α) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas) :
    ∫ ω, awgnInPhaseSer2 α P σ₂ (channelPower (h₂ ω)) ∂P_meas =
      avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂) := by
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  rw [← integral_map hlaw.aemeasurable (measurable_awgnInPhaseSer2 α P σ₂).aestronglyMeasurable,
    hlaw.map_eq, integral_awgnInPhaseSer2_expMeasure hσh hα hP]

/-! ### Exact Total Average SER Under Flat Rayleigh Fading (Repair of `\eqref{eq:ps_avg_c}`) -/

/-- Exact Craig double-integral formula for `𝔼[Q(√(a Y)) Q(√(b Y))]` under `expMeasure r`. -/
def craigExpProductFormula (r a b : ℝ) : ℝ :=
  (Real.pi ^ 2)⁻¹ * ∫ θ₁ in (0 : ℝ)..(Real.pi / 2), ∫ θ₂ in (0 : ℝ)..(Real.pi / 2),
    (1 + (a / Real.sin θ₁ ^ 2 + b / Real.sin θ₂ ^ 2) / (2 * r))⁻¹

/-- Exact total Rayleigh-faded QPSK–QPSK NOMA SER formula for UE1 under flat fading, where the I
and Q branches share the common channel power `|h₁|²`. -/
def exactAvgSer1Formula (α P σ₁ σ_h₁ : ℝ) : ℝ :=
  let r := (2 * σ_h₁ ^ 2)⁻¹
  let a₁₁ := snrScale11 α P σ₁
  let a₁₂ := snrScale12 α P σ₁
  2 * avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁) -
    (craigExpProductFormula r a₁₁ a₁₁ + 2 * craigExpProductFormula r a₁₁ a₁₂ +
      craigExpProductFormula r a₁₂ a₁₂) / 4

/-- Exact total Rayleigh-faded QPSK–QPSK NOMA SER formula for UE2 under flat fading, where the I
and Q branches share the common channel power `|h₂|²`. -/
def exactAvgSer2Formula (α P σ₂ σ_h₂ : ℝ) : ℝ :=
  let r := (2 * σ_h₂ ^ 2)⁻¹
  let a₂₁ := snrScale21 α P σ₂
  let a₂₂ := snrScale22 α P σ₂
  2 * avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂) -
    (craigExpProductFormula r a₂₁ a₂₁ + craigExpProductFormula r a₂₁ a₂₂ +
      craigExpProductFormula r a₂₂ a₂₂ / 4)

/-- Variance-decomposition identity for UE1's total average SER under
`expMeasure ((2 * σ_{h₁}²)⁻¹)`. -/
theorem integral_awgnSer1_expMeasure_eq_two_mul_sub_sq {σ_h₁ α P σ₁ : ℝ}
    (hσh : 0 < σ_h₁) (hP : 0 ≤ P) :
    ∫ y, awgnSer1 α P σ₁ y ∂expMeasure ((2 * σ_h₁ ^ 2)⁻¹) =
      2 * avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁) -
        ∫ y, awgnInPhaseSer1 α P σ₁ y ^ 2 ∂expMeasure ((2 * σ_h₁ ^ 2)⁻¹) := by
  have hr : 0 < (2 * σ_h₁ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hfun : awgnSer1 α P σ₁ =
      fun y ↦ 2 * awgnInPhaseSer1 α P σ₁ y - awgnInPhaseSer1 α P σ₁ y ^ 2 := by
    ext y; rw [awgnSer1_apply, qpskCompositeSer_eq_two_mul_sub_sq]
  rw [hfun, integral_sub ((integrable_awgnInPhaseSer1_expMeasure hr _ _ _).const_mul 2)
    (integrable_awgnInPhaseSer1_sq_expMeasure hr _ _ _), integral_const_mul,
    integral_awgnInPhaseSer1_expMeasure hσh hP]

/-- Variance-decomposition identity for UE2's total average SER under
`expMeasure ((2 * σ_{h₂}²)⁻¹)`. -/
theorem integral_awgnSer2_expMeasure_eq_two_mul_sub_sq {σ_h₂ α P σ₂ : ℝ}
    (hσh : 0 < σ_h₂) (hα : 0 ≤ α) (hP : 0 ≤ P) :
    ∫ y, awgnSer2 α P σ₂ y ∂expMeasure ((2 * σ_h₂ ^ 2)⁻¹) =
      2 * avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂) -
        ∫ y, awgnInPhaseSer2 α P σ₂ y ^ 2 ∂expMeasure ((2 * σ_h₂ ^ 2)⁻¹) := by
  have hr : 0 < (2 * σ_h₂ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have hfun : awgnSer2 α P σ₂ =
      fun y ↦ 2 * awgnInPhaseSer2 α P σ₂ y - awgnInPhaseSer2 α P σ₂ y ^ 2 := by
    ext y; rw [awgnSer2_apply, qpskCompositeSer_eq_two_mul_sub_sq]
  rw [hfun, integral_sub ((integrable_awgnInPhaseSer2_expMeasure hr _ _ _).const_mul 2)
    (integrable_awgnInPhaseSer2_sq_expMeasure hr _ _ _), integral_const_mul,
    integral_awgnInPhaseSer2_expMeasure hσh hα hP]

/-- Sharp repair of Lemma 1 (`\eqref{eq:ps_avg_c}`) for UE1: exact total average SER over flat
Rayleigh fading in closed Craig double-integral form. -/
theorem integral_awgnSer1_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₁ : Ω → ℂ} {σ_h₁ α P σ₁ : ℝ} (hσh : 0 < σ_h₁) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas) :
    ∫ ω, awgnSer1 α P σ₁ (channelPower (h₁ ω)) ∂P_meas = exactAvgSer1Formula α P σ₁ σ_h₁ := by
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  have hmeas : Measurable (awgnSer1 α P σ₁) := by
    unfold awgnSer1 qpskCompositeSer
    exact measurable_const.sub
      ((measurable_const.sub (measurable_awgnInPhaseSer1 α P σ₁)).pow_const 2)
  rw [← integral_map hlaw.aemeasurable hmeas.aestronglyMeasurable, hlaw.map_eq,
    integral_awgnSer1_expMeasure_eq_two_mul_sub_sq hσh hP]
  set r : ℝ := (2 * σ_h₁ ^ 2)⁻¹
  set a₁₁ : ℝ := snrScale11 α P σ₁
  set a₁₂ : ℝ := snrScale12 α P σ₁
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have ha₁ : 0 ≤ a₁₁ := snrScale11_nonneg hP α σ₁
  have ha₂ : 0 ≤ a₁₂ := snrScale12_nonneg hP α σ₁
  have hsq : (fun y ↦ awgnInPhaseSer1 α P σ₁ y ^ 2) = fun y ↦
      (gaussianQ (Real.sqrt (a₁₁ * y)) * gaussianQ (Real.sqrt (a₁₁ * y)) +
        2 * (gaussianQ (Real.sqrt (a₁₁ * y)) * gaussianQ (Real.sqrt (a₁₂ * y))) +
        gaussianQ (Real.sqrt (a₁₂ * y)) * gaussianQ (Real.sqrt (a₁₂ * y))) / 4 := by
    ext y; simp only [awgnInPhaseSer1_apply, instXi11_apply, instXi12_apply, a₁₁, a₁₂]; ring
  have hint11 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₁₁ a₁₁
  have hint12 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₁₁ a₁₂
  have hint22 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₁₂ a₁₂
  have hadd := integral_add (hint11.add (hint12.const_mul 2)) hint22
  simp only [Pi.add_apply] at hadd
  rw [hsq]
  simp only [div_eq_mul_inv]
  rw [integral_mul_const, hadd, integral_add hint11 (hint12.const_mul 2), integral_const_mul,
    integral_gaussianQ_sqrt_mul_expMeasure hr ha₁ ha₁,
    integral_gaussianQ_sqrt_mul_expMeasure hr ha₁ ha₂,
    integral_gaussianQ_sqrt_mul_expMeasure hr ha₂ ha₂]
  rfl

/-- Sharp repair of Lemma 1 (`\eqref{eq:ps_avg_c}`) for UE2: exact total average SER over flat
Rayleigh fading in closed Craig double-integral form. -/
theorem integral_awgnSer2_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₂ : Ω → ℂ} {σ_h₂ α P σ₂ : ℝ} (hσh : 0 < σ_h₂) (hα : 0 ≤ α) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas) :
    ∫ ω, awgnSer2 α P σ₂ (channelPower (h₂ ω)) ∂P_meas = exactAvgSer2Formula α P σ₂ σ_h₂ := by
  have hlaw := hasLaw_channelPower_expMeasure hσh hindep hre him
  have hmeas : Measurable (awgnSer2 α P σ₂) := by
    unfold awgnSer2 qpskCompositeSer
    exact measurable_const.sub
      ((measurable_const.sub (measurable_awgnInPhaseSer2 α P σ₂)).pow_const 2)
  rw [← integral_map hlaw.aemeasurable hmeas.aestronglyMeasurable, hlaw.map_eq,
    integral_awgnSer2_expMeasure_eq_two_mul_sub_sq hσh hα hP]
  set r : ℝ := (2 * σ_h₂ ^ 2)⁻¹
  set a₂₁ : ℝ := snrScale21 α P σ₂
  set a₂₂ : ℝ := snrScale22 α P σ₂
  have hr : 0 < r := inv_pos.mpr (by positivity)
  have ha₁ : 0 ≤ a₂₁ := snrScale21_nonneg hα hP σ₂
  have ha₂ : 0 ≤ a₂₂ := snrScale22_nonneg hP α σ₂
  have hsq : (fun y ↦ awgnInPhaseSer2 α P σ₂ y ^ 2) = fun y ↦
      gaussianQ (Real.sqrt (a₂₁ * y)) * gaussianQ (Real.sqrt (a₂₁ * y)) +
        gaussianQ (Real.sqrt (a₂₁ * y)) * gaussianQ (Real.sqrt (a₂₂ * y)) +
        gaussianQ (Real.sqrt (a₂₂ * y)) * gaussianQ (Real.sqrt (a₂₂ * y)) / 4 := by
    ext y; simp only [awgnInPhaseSer2_apply, instXi21_apply, instXi22_apply, a₂₁, a₂₂]; ring
  have hint11 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₂₁ a₂₁
  have hint12 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₂₁ a₂₂
  have hint22 := integrable_gaussianQ_sqrt_prod_expMeasure hr a₂₂ a₂₂
  have hadd := integral_add (hint11.add hint12) (hint22.div_const 4)
  simp only [Pi.add_apply] at hadd
  rw [hsq, hadd, integral_add hint11 hint12,
    integral_div, integral_gaussianQ_sqrt_mul_expMeasure hr ha₁ ha₁,
    integral_gaussianQ_sqrt_mul_expMeasure hr ha₁ ha₂,
    integral_gaussianQ_sqrt_mul_expMeasure hr ha₂ ha₂]
  rfl

/-- Exact model characterization of `\eqref{eq:ps_avg_c}`: when the I and Q branches experience
independent Rayleigh fading powers `(y₁, y₂)` distributed under the product measure
`(expMeasure r).prod (expMeasure r)`, the expected two-dimensional SER equals
`qpskCompositeSer (\bar{P}_{s,1}^I)`. -/
theorem integral_indepIQ_awgnSer1_expMeasure {σ_h₁ α P σ₁ : ℝ} (hσh : 0 < σ_h₁) (hP : 0 ≤ P) :
    let μ := expMeasure ((2 * σ_h₁ ^ 2)⁻¹)
    ∫ p : ℝ × ℝ, (1 - (1 - awgnInPhaseSer1 α P σ₁ p.1) * (1 - awgnInPhaseSer1 α P σ₁ p.2))
      ∂(μ.prod μ) =
      qpskCompositeSer (avgInPhaseSer1Formula (avgXi11 α P σ₁ σ_h₁) (avgXi12 α P σ₁ σ_h₁)) := by
  intro μ
  have hr : 0 < (2 * σ_h₁ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  have hint1 := integrable_awgnInPhaseSer1_expMeasure hr α P σ₁
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ awgnInPhaseSer1 α P σ₁ p.1 * awgnInPhaseSer1 α P σ₁ p.2) (μ.prod μ) :=
    hint1.mul_prod hint1
  have hfun : (fun p : ℝ × ℝ ↦
      1 - (1 - awgnInPhaseSer1 α P σ₁ p.1) * (1 - awgnInPhaseSer1 α P σ₁ p.2)) =
      fun p : ℝ × ℝ ↦ (awgnInPhaseSer1 α P σ₁ p.1 + awgnInPhaseSer1 α P σ₁ p.2) -
        awgnInPhaseSer1 α P σ₁ p.1 * awgnInPhaseSer1 α P σ₁ p.2 := by
    ext p; ring
  have hint_fst : Integrable (fun p : ℝ × ℝ ↦ awgnInPhaseSer1 α P σ₁ p.1) (μ.prod μ) :=
    hint1.comp_fst μ
  have hint_snd : Integrable (fun p : ℝ × ℝ ↦ awgnInPhaseSer1 α P σ₁ p.2) (μ.prod μ) :=
    hint1.comp_snd μ
  have hfst_eq : (∫ p : ℝ × ℝ, awgnInPhaseSer1 α P σ₁ p.1 ∂(μ.prod μ)) =
      ∫ x, awgnInPhaseSer1 α P σ₁ x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (awgnInPhaseSer1 α P σ₁) (fun _ : ℝ ↦ (1 : ℝ))
  have hsnd_eq : (∫ p : ℝ × ℝ, awgnInPhaseSer1 α P σ₁ p.2 ∂(μ.prod μ)) =
      ∫ x, awgnInPhaseSer1 α P σ₁ x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ ↦ (1 : ℝ)) (awgnInPhaseSer1 α P σ₁)
  rw [hfun]
  have hsub := integral_sub (hint_fst.add hint_snd) hprod_int
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hint_fst hint_snd, integral_prod_mul, hfst_eq, hsnd_eq,
    integral_awgnInPhaseSer1_expMeasure hσh hP, qpskCompositeSer_eq_two_mul_sub_sq]
  ring

/-- Exact model characterization of `\eqref{eq:ps_avg_c}` for UE2 under independent I/Q Rayleigh
fading powers. -/
theorem integral_indepIQ_awgnSer2_expMeasure {σ_h₂ α P σ₂ : ℝ} (hσh : 0 < σ_h₂)
    (hα : 0 ≤ α) (hP : 0 ≤ P) :
    let μ := expMeasure ((2 * σ_h₂ ^ 2)⁻¹)
    ∫ p : ℝ × ℝ, (1 - (1 - awgnInPhaseSer2 α P σ₂ p.1) * (1 - awgnInPhaseSer2 α P σ₂ p.2))
      ∂(μ.prod μ) =
      qpskCompositeSer (avgInPhaseSer2Formula (avgXi21 α P σ₂ σ_h₂) (avgXi22 α P σ₂ σ_h₂)) := by
  intro μ
  have hr : 0 < (2 * σ_h₂ ^ 2)⁻¹ := inv_pos.mpr (by positivity)
  have _ : IsProbabilityMeasure μ := isProbabilityMeasure_expMeasure hr
  have hint2 := integrable_awgnInPhaseSer2_expMeasure hr α P σ₂
  have hprod_int : Integrable
      (fun p : ℝ × ℝ ↦ awgnInPhaseSer2 α P σ₂ p.1 * awgnInPhaseSer2 α P σ₂ p.2) (μ.prod μ) :=
    hint2.mul_prod hint2
  have hfun : (fun p : ℝ × ℝ ↦
      1 - (1 - awgnInPhaseSer2 α P σ₂ p.1) * (1 - awgnInPhaseSer2 α P σ₂ p.2)) =
      fun p : ℝ × ℝ ↦ (awgnInPhaseSer2 α P σ₂ p.1 + awgnInPhaseSer2 α P σ₂ p.2) -
        awgnInPhaseSer2 α P σ₂ p.1 * awgnInPhaseSer2 α P σ₂ p.2 := by
    ext p; ring
  have hint_fst : Integrable (fun p : ℝ × ℝ ↦ awgnInPhaseSer2 α P σ₂ p.1) (μ.prod μ) :=
    hint2.comp_fst μ
  have hint_snd : Integrable (fun p : ℝ × ℝ ↦ awgnInPhaseSer2 α P σ₂ p.2) (μ.prod μ) :=
    hint2.comp_snd μ
  have hfst_eq : (∫ p : ℝ × ℝ, awgnInPhaseSer2 α P σ₂ p.1 ∂(μ.prod μ)) =
      ∫ x, awgnInPhaseSer2 α P σ₂ x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (awgnInPhaseSer2 α P σ₂) (fun _ : ℝ ↦ (1 : ℝ))
  have hsnd_eq : (∫ p : ℝ × ℝ, awgnInPhaseSer2 α P σ₂ p.2 ∂(μ.prod μ)) =
      ∫ x, awgnInPhaseSer2 α P σ₂ x ∂μ := by
    simpa using integral_prod_mul (μ := μ) (ν := μ) (fun _ : ℝ ↦ (1 : ℝ)) (awgnInPhaseSer2 α P σ₂)
  rw [hfun]
  have hsub := integral_sub (hint_fst.add hint_snd) hprod_int
  simp only [Pi.add_apply] at hsub
  rw [hsub, integral_add hint_fst hint_snd, integral_prod_mul, hfst_eq, hsnd_eq,
    integral_awgnInPhaseSer2_expMeasure hσh hα hP, qpskCompositeSer_eq_two_mul_sub_sq]
  ring

/-! ### Gray-Coded QPSK Bit Error Probability (`main.tex:366`) -/

/-- Gray-coded QPSK bit error probability `P_{b,k} = \frac{1}{2} P_{s,k}` (`main.tex:366`). -/
def grayQpskBer (ps : ℝ) : ℝ := ps / 2

@[simp] theorem grayQpskBer_apply (ps : ℝ) : grayQpskBer ps = ps / 2 := by rfl

/-- Average Gray-coded QPSK BER for UE1 over flat Rayleigh fading equals half of
`exactAvgSer1Formula α P σ₁ σ_h₁`. -/
theorem integral_grayQpskBer_awgnSer1_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₁ : Ω → ℂ} {σ_h₁ α P σ₁ : ℝ} (hσh : 0 < σ_h₁) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₁ ω).re) (fun ω ↦ (h₁ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₁ ω).re) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₁ ω).im) (gaussianReal 0 ⟨σ_h₁ ^ 2, sq_nonneg σ_h₁⟩) P_meas) :
    ∫ ω, grayQpskBer (awgnSer1 α P σ₁ (channelPower (h₁ ω))) ∂P_meas =
      exactAvgSer1Formula α P σ₁ σ_h₁ / 2 := by
  simp only [grayQpskBer_apply, integral_div,
    integral_awgnSer1_rayleigh hσh hP hindep hre him]

/-- Average Gray-coded QPSK BER for UE2 over flat Rayleigh fading equals half of
`exactAvgSer2Formula α P σ₂ σ_h₂`. -/
theorem integral_grayQpskBer_awgnSer2_rayleigh {Ω : Type*} [MeasurableSpace Ω] {P_meas : Measure Ω}
    {h₂ : Ω → ℂ} {σ_h₂ α P σ₂ : ℝ} (hσh : 0 < σ_h₂) (hα : 0 ≤ α) (hP : 0 ≤ P)
    (hindep : IndepFun (fun ω ↦ (h₂ ω).re) (fun ω ↦ (h₂ ω).im) P_meas)
    (hre : HasLaw (fun ω ↦ (h₂ ω).re) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas)
    (him : HasLaw (fun ω ↦ (h₂ ω).im) (gaussianReal 0 ⟨σ_h₂ ^ 2, sq_nonneg σ_h₂⟩) P_meas) :
    ∫ ω, grayQpskBer (awgnSer2 α P σ₂ (channelPower (h₂ ω))) ∂P_meas =
      exactAvgSer2Formula α P σ₂ σ_h₂ / 2 := by
  simp only [grayQpskBer_apply, integral_div,
    integral_awgnSer2_rayleigh hσh hα hP hindep hre him]

end Papers.arxiv_2602_13446

end
