module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Xinya Shen, Zheng Chu, David Chieng, Chiew
   Foong Kwong, Qihao Peng, Pei Xiao, Theodoros Tsiftsis, Jianyue Zhu, "Rydberg Atomic Quantum
   Receiver Empowered Hybrid Non-orthogonal Multiple Access", arXiv:2610.38451 (v1),
   https://arxiv.org/abs/2610.38451. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Data.Matrix.Basic

/-!
# Uplink Hybrid NOMA System Model with Rydberg Atomic Quantum Receiver

Formalizes the uplink two-user Hybrid Non-Orthogonal Multiple Access (NOMA) baseband model with
an $M$-element Rydberg Atomic Quantum Receiver (RAQR), amplitude-only Autler--Townes readout,
small-signal linearization, effective real-valued channel gains, achievable rates across time
slots $T_1$ and $T_2$, and the joint phase-alignment and power-minimization formulation.

## Main declarations

- `Papers.«arxiv-2610.38451».txSignal`: phase-modulated PAM transmit symbol $s_k e^{j\psi_k}$.
- `Papers.«arxiv-2610.38451».rxComplexSignal`: $M$-element RAQR complex baseband readout.
- `Papers.«arxiv-2610.38451».raqrAmplitudeObservation`: element-wise amplitude $|\mathbf{y}|$.
- `Papers.«arxiv-2610.38451».equivRealChannel`: phase-compensated real equivalent channel vector.
- `Papers.«arxiv-2610.38451».effectiveChannelGain`: squared Euclidean norm $G_{k,t}(\psi)$.
- `Papers.«arxiv-2610.38451».rateU1Slot1`, `rateU1Slot2`, `rateU2Slot2`: achievable Shannon rates.
- `Papers.«arxiv-2610.38451».IsJointFeasible`, `IsPowerFeasible`: feasibility predicates.
- `Papers.«arxiv-2610.38451».small_signal_amplitude_linearization`: Taylor bound for $|b + \delta|$.
- `Papers.«arxiv-2610.38451».coherent_array_gain_eq`: linear array gain $M\alpha^2$ under alignment.
- `Papers.«arxiv-2610.38451».tdma_specialization_of_hybrid_noma`: backward compatibility with OMA.

## Source correspondence

- `Paper_draft.tex`, Section II-A (`\label{eq:rx-signal}`,
  `\label{eq:Observation model}`, `\label{eq:simplified form of the signal}`) and Section II-B
  (`\label{eq:R in T1}`, `\label{eq:R in T2}`, `\label{eq:Oriproblem}`), `arXiv:2610.38451v1`.
-/

public section

namespace Papers.arxiv_2610_38451

/-- Complex baseband transmit signal $s_{k,t} = s_k e^{j\psi_k}$ formed from a real PAM symbol
$s_k$ and phase parameter $\psi_k$. -/
noncomputable def txSignal (s ψ : ℝ) : ℂ :=
  (s : ℂ) * Complex.exp (Complex.I * ψ)

theorem txSignal_def (s ψ : ℝ) :
    txSignal s ψ = (s : ℂ) * Complex.exp (Complex.I * ψ) := by
  unfold txSignal; rfl

@[simp]
theorem norm_txSignal (s ψ : ℝ) : ‖txSignal s ψ‖ = |s| := by
  rw [txSignal_def, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    mul_comm Complex.I (ψ : ℂ), Complex.norm_exp_ofReal_mul_I, mul_one]

/-- Complex baseband signal vector $\mathbf{y}_t = \mathbf{h}_{1,t} s_{1,t} +
\mathbf{h}_{2,t} s_{2,t} + \mathbf{b} + \mathbf{n}_t$ at the output of an $M$-element Rydberg
atomic quantum receiver (RAQR). -/
def rxComplexSignal {M : ℕ} (h₁ h₂ b n : Fin M → ℂ) (s₁ s₂ : ℂ) : Fin M → ℂ :=
  fun m => h₁ m * s₁ + h₂ m * s₂ + b m + n m

@[simp]
theorem rxComplexSignal_apply {M : ℕ} (h₁ h₂ b n : Fin M → ℂ) (s₁ s₂ : ℂ) (m : Fin M) :
    rxComplexSignal h₁ h₂ b n s₁ s₂ m = h₁ m * s₁ + h₂ m * s₂ + b m + n m := by
  unfold rxComplexSignal; rfl

/-- Amplitude-only RAQR observation $\mathbf{z}_t = |\mathbf{y}_t| \in \mathbb{R}^M$ obtained
from Autler--Townes splitting readouts across the $M$ atomic vapor cells. -/
noncomputable def raqrAmplitudeObservation {M : ℕ} (y : Fin M → ℂ) : Fin M → ℝ :=
  fun m => ‖y m‖

@[simp]
theorem raqrAmplitudeObservation_apply {M : ℕ} (y : Fin M → ℂ) (m : Fin M) :
    raqrAmplitudeObservation y m = ‖y m‖ := by
  unfold raqrAmplitudeObservation; rfl

theorem raqrAmplitudeObservation_nonneg {M : ℕ} (y : Fin M → ℂ) (m : Fin M) :
    0 ≤ raqrAmplitudeObservation y m :=
  norm_nonneg (y m)

/-- Phase-compensated complex channel vector $\mathbf{h}_{k,t} \circ e^{j\psi_k}$ obtained by
rotating each element of $\mathbf{h}_{k,t}$ by $e^{j\psi_k}$. -/
noncomputable def phaseCompensatedChannel {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) : Fin M → ℂ :=
  fun m => h m * Complex.exp (Complex.I * ψ)

@[simp]
theorem phaseCompensatedChannel_apply {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    phaseCompensatedChannel h ψ m = h m * Complex.exp (Complex.I * ψ) := by
  unfold phaseCompensatedChannel; rfl

/-- Equivalent real-valued optical channel vector
$\mathbf{h}_{k,t}^{\mathrm{opt}} = \mathfrak{R}\{\mathbf{h}_{k,t} \circ e^{j\psi_k}\}
\in \mathbb{R}^M$. -/
noncomputable def equivRealChannel {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) : Fin M → ℝ :=
  fun m => (phaseCompensatedChannel h ψ m).re

@[simp]
theorem equivRealChannel_apply {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    equivRealChannel h ψ m = (h m * Complex.exp (Complex.I * ψ)).re := by
  unfold equivRealChannel; simp

/-- Residual imaginary channel vector $\mathfrak{I}\{\mathbf{h}_{k,t} \circ e^{j\psi_k}\}
\in \mathbb{R}^M$. -/
noncomputable def equivImagChannel {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) : Fin M → ℝ :=
  fun m => (phaseCompensatedChannel h ψ m).im

@[simp]
theorem equivImagChannel_apply {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) (m : Fin M) :
    equivImagChannel h ψ m = (h m * Complex.exp (Complex.I * ψ)).im := by
  unfold equivImagChannel; simp

/-- Composite effective two-user complex channel matrix
$\mathbf{H}_t^{\mathrm{eq}}(\boldsymbol{\psi}) = [\mathbf{h}_{1,t} e^{j\psi_1},
\mathbf{h}_{2,t} e^{j\psi_2}] \in \mathbb{C}^{M \times 2}$. -/
noncomputable def compositeEquivChannel {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    Matrix (Fin M) (Fin 2) ℂ :=
  Matrix.of fun m k => if k = 0 then phaseCompensatedChannel h₁ (ψ 0) m
    else phaseCompensatedChannel h₂ (ψ 1) m

@[simp]
theorem compositeEquivChannel_apply_zero {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ)
    (m : Fin M) :
    compositeEquivChannel h₁ h₂ ψ m 0 = h₁ m * Complex.exp (Complex.I * ψ 0) := by
  unfold compositeEquivChannel; simp

@[simp]
theorem compositeEquivChannel_apply_one {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ)
    (m : Fin M) :
    compositeEquivChannel h₁ h₂ ψ m 1 = h₂ m * Complex.exp (Complex.I * ψ 1) := by
  unfold compositeEquivChannel; simp

/-- Squared Frobenius norm of the imaginary component of the composite effective channel matrix,
$\|\mathfrak{I}\{\mathbf{H}_t^{\mathrm{eq}}(\boldsymbol{\psi})\}\|_F^2$. -/
noncomputable def residualImagEnergy {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) : ℝ :=
  ∑ m : Fin M, ∑ k : Fin 2, ((compositeEquivChannel h₁ h₂ ψ m k).im) ^ 2

theorem residualImagEnergy_def {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    residualImagEnergy h₁ h₂ ψ =
      ∑ m : Fin M, (((h₁ m * Complex.exp (Complex.I * ψ 0)).im) ^ 2 +
        ((h₂ m * Complex.exp (Complex.I * ψ 1)).im) ^ 2) := by
  unfold residualImagEnergy
  refine Finset.sum_congr rfl fun m _ => ?_
  simp [Fin.sum_univ_two]

theorem residualImagEnergy_nonneg {M : ℕ} (h₁ h₂ : Fin M → ℂ) (ψ : Fin 2 → ℝ) :
    0 ≤ residualImagEnergy h₁ h₂ ψ := by
  unfold residualImagEnergy
  exact Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Effective real-valued channel gain $G_{k,t}(\psi) = \|\mathbf{h}_{k,t}^{\mathrm{opt}}\|^2 =
\sum_{m=1}^M (\mathfrak{R}\{h_{m,k,t} e^{j\psi}\})^2$. -/
noncomputable def effectiveChannelGain {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) : ℝ :=
  ∑ m : Fin M, (equivRealChannel h ψ m) ^ 2

theorem effectiveChannelGain_def {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) :
    effectiveChannelGain h ψ =
      ∑ m : Fin M, ((h m * Complex.exp (Complex.I * ψ)).re) ^ 2 := by
  unfold effectiveChannelGain; simp

theorem effectiveChannelGain_nonneg {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) :
    0 ≤ effectiveChannelGain h ψ :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

/-- Conservation identity decomposing total channel energy into real and imaginary components:
$G_{k,t}(\psi) + \sum_{m=1}^M (\mathfrak{I}\{h_{m,k,t} e^{j\psi}\})^2 = \sum_{m=1}^M |h_{m,k,t}|^2$.
-/
theorem effectiveChannelGain_add_imag_eq_normSq {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) :
    effectiveChannelGain h ψ + ∑ m : Fin M, (equivImagChannel h ψ m) ^ 2 =
      ∑ m : Fin M, Complex.normSq (h m) := by
  rw [effectiveChannelGain_def, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun m _ => ?_
  have hnorm : Complex.normSq (h m * Complex.exp (Complex.I * ψ)) = Complex.normSq (h m) := by
    rw [Complex.normSq_mul, Complex.normSq_eq_norm_sq (Complex.exp _),
      mul_comm Complex.I (ψ : ℂ), Complex.norm_exp_ofReal_mul_I, one_pow, mul_one]
  rw [equivImagChannel_apply, ← hnorm, Complex.normSq_apply, sq, sq]

/-- Upper bound $G_{k,t}(\psi) \le \sum_{m=1}^M |h_{m,k,t}|^2$ for any phase vector $\psi$. -/
theorem effectiveChannelGain_le_normSq {M : ℕ} (h : Fin M → ℂ) (ψ : ℝ) :
    effectiveChannelGain h ψ ≤ ∑ m : Fin M, Complex.normSq (h m) := by
  have hsum := effectiveChannelGain_add_imag_eq_normSq h ψ
  have him : 0 ≤ ∑ m : Fin M, (equivImagChannel h ψ m) ^ 2 :=
    Finset.sum_nonneg fun _ _ => sq_nonneg _
  linarith

/-- Coherent combining across an $M$-element array: when every element satisfies
$h_m e^{j\psi} = \alpha \in \mathbb{R}$, the effective channel gain scales linearly as
$G_{k,t}(\psi) = M \alpha^2$. -/
theorem coherent_array_gain_eq {M : ℕ} (h : Fin M → ℂ) (ψ α : ℝ)
    (halign : ∀ m : Fin M, h m * Complex.exp (Complex.I * ψ) = (α : ℂ)) :
    effectiveChannelGain h ψ = (M : ℝ) * α ^ 2 := by
  rw [effectiveChannelGain_def]
  simp [halign]

/-- Exact second-order small-signal amplitude linearization bound for the RAQR envelope readout:
for a nonzero local-oscillator amplitude $b \in \mathbb{C}$ with unit direction
$u = b / |b|$ and any complex perturbation $\delta \in \mathbb{C}$,
$\bigl| |b + \delta| - |b| - \mathfrak{R}\{\delta \overline{u}\} \bigr| \le
\frac{|\delta|^2}{|b|}$. -/
theorem small_signal_amplitude_linearization (b δ : ℂ) (hb : b ≠ 0) :
    |‖b + δ‖ - ‖b‖ - (δ * star (b / (‖b‖ : ℂ))).re| ≤ ‖δ‖ ^ 2 / ‖b‖ := by
  have hbnorm : 0 < ‖b‖ := norm_pos_iff.mpr hb
  have hbnorm_ne : ‖b‖ ≠ 0 := ne_of_gt hbnorm
  set r : ℝ := (δ * star (b / (‖b‖ : ℂ))).re
  have hu_norm : ‖b / (‖b‖ : ℂ)‖ = 1 := by
    rw [norm_div, Complex.norm_real, Real.norm_of_nonneg (le_of_lt hbnorm), div_self hbnorm_ne]
  have hdecomp : ‖b + δ‖ ^ 2 = ‖b‖ ^ 2 + 2 * ‖b‖ * r + ‖δ‖ ^ 2 := by
    have hrot : ‖b + δ‖ = ‖(b + δ) * star (b / (‖b‖ : ℂ))‖ := by
      rw [norm_mul, norm_star, hu_norm, mul_one]
    have hmul : (b + δ) * star (b / (‖b‖ : ℂ)) =
        (‖b‖ : ℂ) + δ * star (b / (‖b‖ : ℂ)) := by
      rw [add_mul]
      congr 1
      have hstar : star (b / (‖b‖ : ℂ)) = starRingEnd ℂ b / (‖b‖ : ℂ) := by
        rw [star_div₀, Complex.star_def, Complex.conj_ofReal]
      rw [hstar, ← mul_div_assoc, Complex.mul_conj, Complex.normSq_eq_norm_sq, sq,
        Complex.ofReal_mul, mul_div_cancel_right₀ _ (Complex.ofReal_ne_zero.mpr hbnorm_ne)]
    have hδnorm : ‖δ * star (b / (‖b‖ : ℂ))‖ ^ 2 = ‖δ‖ ^ 2 := by
      rw [norm_mul, norm_star, hu_norm, mul_one]
    rw [hrot, hmul, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply, sq, sq]
    have hδsq : (δ * star (b / (‖b‖ : ℂ))).re ^ 2 + (δ * star (b / (‖b‖ : ℂ))).im ^ 2 =
        ‖δ‖ ^ 2 := by
      rw [sq, sq, ← Complex.normSq_apply, Complex.normSq_eq_norm_sq, hδnorm]
    simp only [Complex.add_re, Complex.ofReal_re, Complex.add_im, Complex.ofReal_im, zero_add]
    dsimp [r] at hδsq ⊢
    linarith
  have hdiff_nonneg : 0 ≤ ‖b + δ‖ - ‖b‖ - r := by
    have hsq_ge : (‖b‖ + r) ^ 2 ≤ ‖b + δ‖ ^ 2 := by
      have hr_le : r ^ 2 ≤ ‖δ‖ ^ 2 := by
        have h1 : |r| ≤ ‖δ * star (b / (‖b‖ : ℂ))‖ := Complex.abs_re_le_norm _
        rw [norm_mul, norm_star, hu_norm, mul_one] at h1
        rw [← sq_abs r]
        nlinarith [abs_nonneg r, norm_nonneg δ]
      linarith
    have h1 : ‖b‖ + r ≤ ‖b + δ‖ := by
      nlinarith [norm_nonneg (b + δ), sq_nonneg (‖b + δ‖ - (‖b‖ + r))]
    linarith
  have hmul_le : (‖b + δ‖ - ‖b‖ - r) * ‖b‖ ≤ ‖δ‖ ^ 2 := by
    nlinarith [sq_nonneg (‖b + δ‖ - ‖b‖), sq_nonneg ‖δ‖]
  rw [abs_of_nonneg hdiff_nonneg]
  exact (le_div_iff₀ hbnorm).mpr hmul_le

/-- Achievable data rate $R_{1,1} = \log_2(1 + P_{1,1} G_{1,1} / \sigma^2)$ of strong user
$U_1$ in time slot $T_1$. -/
noncomputable def rateU1Slot1 (P₁₁ G₁₁ σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + P₁₁ * G₁₁ / σSq)

theorem rateU1Slot1_def (P₁₁ G₁₁ σSq : ℝ) :
    rateU1Slot1 P₁₁ G₁₁ σSq = Real.logb 2 (1 + P₁₁ * G₁₁ / σSq) := by
  unfold rateU1Slot1; rfl

/-- Achievable data rate $R_{2,1} = 0$ of weak user $U_2$ in time slot $T_1$ (silent in $T_1$).
-/
def rateU2Slot1 : ℝ := 0

@[simp]
theorem rateU2Slot1_eq : rateU2Slot1 = 0 := by
  unfold rateU2Slot1; rfl

/-- Achievable data rate $R_{1,2} = \log_2(1 + P_{1,2} G_{1,2} / (P_{2,2} G_{2,2} + \sigma^2))$
of user $U_1$ in NOMA time slot $T_2$ when decoded first under SIC. -/
noncomputable def rateU1Slot2 (P₁₂ P₂₂ G₁₂ G₂₂ σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq))

theorem rateU1Slot2_def (P₁₂ P₂₂ G₁₂ G₂₂ σSq : ℝ) :
    rateU1Slot2 P₁₂ P₂₂ G₁₂ G₂₂ σSq =
      Real.logb 2 (1 + P₁₂ * G₁₂ / (P₂₂ * G₂₂ + σSq)) := by
  unfold rateU1Slot2; rfl

/-- Achievable data rate $R_{2,2} = \log_2(1 + P_{2,2} G_{2,2} / \sigma^2)$ of user $U_2$ in
time slot $T_2$ after cancellation of $U_1$. -/
noncomputable def rateU2Slot2 (P₂₂ G₂₂ σSq : ℝ) : ℝ :=
  Real.logb 2 (1 + P₂₂ * G₂₂ / σSq)

theorem rateU2Slot2_def (P₂₂ G₂₂ σSq : ℝ) :
    rateU2Slot2 P₂₂ G₂₂ σSq = Real.logb 2 (1 + P₂₂ * G₂₂ / σSq) := by
  unfold rateU2Slot2; rfl

/-- Total achievable data rate $R_1 = R_{1,1} + R_{1,2}$ for user $U_1$ across both slots. -/
noncomputable def totalRateU1 (P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq : ℝ) : ℝ :=
  rateU1Slot1 P₁₁ G₁₁ σSq + rateU1Slot2 P₁₂ P₂₂ G₁₂ G₂₂ σSq

theorem totalRateU1_def (P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq : ℝ) :
    totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq =
      rateU1Slot1 P₁₁ G₁₁ σSq + rateU1Slot2 P₁₂ P₂₂ G₁₂ G₂₂ σSq := by
  unfold totalRateU1; rfl

/-- Total achievable data rate $R_2 = R_{2,2}$ for user $U_2$ (active only in slot $T_2$). -/
noncomputable def totalRateU2 (P₂₂ G₂₂ σSq : ℝ) : ℝ :=
  rateU2Slot2 P₂₂ G₂₂ σSq

theorem totalRateU2_def (P₂₂ G₂₂ σSq : ℝ) :
    totalRateU2 P₂₂ G₂₂ σSq = rateU2Slot2 P₂₂ G₂₂ σSq := by
  unfold totalRateU2; rfl

/-- Total transmit power $\sum_{k=1}^2 \sum_{t=1}^2 P_{k,t}$ across both users and time slots. -/
def totalTransmitPower (P₁₁ P₁₂ P₂₁ P₂₂ : ℝ) : ℝ :=
  P₁₁ + P₁₂ + P₂₁ + P₂₂

theorem totalTransmitPower_def (P₁₁ P₁₂ P₂₁ P₂₂ : ℝ) :
    totalTransmitPower P₁₁ P₁₂ P₂₁ P₂₂ = P₁₁ + P₁₂ + P₂₁ + P₂₂ := by
  unfold totalTransmitPower; rfl

/-- Reduced three-variable transmit power $P_{\mathrm{total}} = P_{1,1} + P_{1,2} + P_{2,2}$
in the middle-layer formulation (where $P_{2,1} = 0$). -/
def hybridTotalPower (P₁₁ P₁₂ P₂₂ : ℝ) : ℝ :=
  P₁₁ + P₁₂ + P₂₂

theorem hybridTotalPower_def (P₁₁ P₁₂ P₂₂ : ℝ) :
    hybridTotalPower P₁₁ P₁₂ P₂₂ = P₁₁ + P₁₂ + P₂₂ := by
  unfold hybridTotalPower; rfl

/-- Feasibility predicate for the joint phase-alignment and power-allocation problem:
non-negative powers, per-user target rate constraints $R_1 \ge R$ and $R_2 \ge R$, and residual
imaginary channel energy constraints
$\|\mathfrak{I}\{\mathbf{H}_t^{\mathrm{eq}}(\boldsymbol{\psi})\}\|_F^2 \le \epsilon$
for $t \in \{1, 2\}$. -/
def IsJointFeasible {M : ℕ} (h₁₁ h₂₁ h₁₂ h₂₂ : Fin M → ℂ) (σSq R ε : ℝ)
    (P₁₁ P₁₂ P₂₁ P₂₂ : ℝ) (ψ₁ ψ₂ : Fin 2 → ℝ) : Prop :=
  0 ≤ P₁₁ ∧ 0 ≤ P₁₂ ∧ 0 ≤ P₂₁ ∧ 0 ≤ P₂₂ ∧
  R ≤ totalRateU1 P₁₁ P₁₂ P₂₂
    (effectiveChannelGain h₁₁ (ψ₁ 0))
    (effectiveChannelGain h₁₂ (ψ₂ 0))
    (effectiveChannelGain h₂₂ (ψ₂ 1)) σSq ∧
  R ≤ totalRateU2 P₂₂ (effectiveChannelGain h₂₂ (ψ₂ 1)) σSq ∧
  residualImagEnergy h₁₁ h₂₁ ψ₁ ≤ ε ∧
  residualImagEnergy h₁₂ h₂₂ ψ₂ ≤ ε

theorem isJointFeasible_iff {M : ℕ} (h₁₁ h₂₁ h₁₂ h₂₂ : Fin M → ℂ) (σSq R ε : ℝ)
    (P₁₁ P₁₂ P₂₁ P₂₂ : ℝ) (ψ₁ ψ₂ : Fin 2 → ℝ) :
    IsJointFeasible h₁₁ h₂₁ h₁₂ h₂₂ σSq R ε P₁₁ P₁₂ P₂₁ P₂₂ ψ₁ ψ₂ ↔
      0 ≤ P₁₁ ∧ 0 ≤ P₁₂ ∧ 0 ≤ P₂₁ ∧ 0 ≤ P₂₂ ∧
      R ≤ totalRateU1 P₁₁ P₁₂ P₂₂
        (effectiveChannelGain h₁₁ (ψ₁ 0))
        (effectiveChannelGain h₁₂ (ψ₂ 0))
        (effectiveChannelGain h₂₂ (ψ₂ 1)) σSq ∧
      R ≤ totalRateU2 P₂₂ (effectiveChannelGain h₂₂ (ψ₂ 1)) σSq ∧
      residualImagEnergy h₁₁ h₂₁ ψ₁ ≤ ε ∧
      residualImagEnergy h₁₂ h₂₂ ψ₂ ≤ ε := by
  unfold IsJointFeasible; rfl

/-- Feasibility predicate for the middle-layer power-allocation problem given phase-calibrated
gains $G_{1,1}, G_{1,2}, G_{2,2}$ and maximum per-slot power budgets $P_{1,\max}, P_{2,\max}$. -/
def IsPowerFeasible (Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ) : Prop :=
  0 ≤ P₁₁ ∧ P₁₁ ≤ P₁max ∧
  0 ≤ P₁₂ ∧ P₁₂ ≤ P₁max ∧
  0 ≤ P₂₂ ∧ P₂₂ ≤ P₂max ∧
  Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq ∧
  Rtarget ≤ totalRateU2 P₂₂ G₂₂ σSq

theorem isPowerFeasible_iff (Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ : ℝ) :
    IsPowerFeasible Rtarget G₁₁ G₁₂ G₂₂ σSq P₁max P₂max P₁₁ P₁₂ P₂₂ ↔
      0 ≤ P₁₁ ∧ P₁₁ ≤ P₁max ∧
      0 ≤ P₁₂ ∧ P₁₂ ≤ P₁max ∧
      0 ≤ P₂₂ ∧ P₂₂ ≤ P₂max ∧
      Rtarget ≤ totalRateU1 P₁₁ P₁₂ P₂₂ G₁₁ G₁₂ G₂₂ σSq ∧
      Rtarget ≤ totalRateU2 P₂₂ G₂₂ σSq := by
  unfold IsPowerFeasible; rfl

/-- Baseline orthogonal multiple access (TDMA) transmit power for user $U_1$ in slot $T_1$. -/
noncomputable def omaPowerU1 (Rtarget G₁₁ σSq : ℝ) : ℝ :=
  σSq * (2 ^ Rtarget - 1) / G₁₁

theorem omaPowerU1_def (Rtarget G₁₁ σSq : ℝ) :
    omaPowerU1 Rtarget G₁₁ σSq = σSq * (2 ^ Rtarget - 1) / G₁₁ := by
  unfold omaPowerU1; rfl

/-- Baseline orthogonal multiple access (TDMA) transmit power for user $U_2$ in slot $T_2$. -/
noncomputable def omaPowerU2 (Rtarget G₂₂ σSq : ℝ) : ℝ :=
  σSq * (2 ^ Rtarget - 1) / G₂₂

theorem omaPowerU2_def (Rtarget G₂₂ σSq : ℝ) :
    omaPowerU2 Rtarget G₂₂ σSq = σSq * (2 ^ Rtarget - 1) / G₂₂ := by
  unfold omaPowerU2; rfl

/-- Total transmit power of the orthogonal multiple access (TDMA) baseline. -/
noncomputable def omaTotalPower (Rtarget G₁₁ G₂₂ σSq : ℝ) : ℝ :=
  omaPowerU1 Rtarget G₁₁ σSq + omaPowerU2 Rtarget G₂₂ σSq

theorem omaTotalPower_def (Rtarget G₁₁ G₂₂ σSq : ℝ) :
    omaTotalPower Rtarget G₁₁ G₂₂ σSq =
      omaPowerU1 Rtarget G₁₁ σSq + omaPowerU2 Rtarget G₂₂ σSq := by
  unfold omaTotalPower; rfl

/-- Backward compatibility with orthogonal multiple access (TDMA): setting $P_{1,2} = 0$ in
Hybrid NOMA yields the exact TDMA rate expressions $R_1 = R_{1,1}$ and $R_2 = R_{2,2}$,
and the TDMA power allocation $(P_1^{\mathrm{OMA}}, 0, P_2^{\mathrm{OMA}})$ achieves exact
target rate $R_{\mathrm{target}}$ for both users when $G_{1,1}, G_{2,2}, \sigma^2 > 0$. -/
theorem tdma_specialization_of_hybrid_noma {Rtarget G₁₁ G₁₂ G₂₂ σSq : ℝ}
    (hG₁₁ : 0 < G₁₁) (hG₂₂ : 0 < G₂₂) (hσ : 0 < σSq) :
    totalRateU1 (omaPowerU1 Rtarget G₁₁ σSq) 0 (omaPowerU2 Rtarget G₂₂ σSq)
      G₁₁ G₁₂ G₂₂ σSq = Rtarget ∧
    totalRateU2 (omaPowerU2 Rtarget G₂₂ σSq) G₂₂ σSq = Rtarget := by
  have hG₁₁_ne : G₁₁ ≠ 0 := ne_of_gt hG₁₁
  have hG₂₂_ne : G₂₂ ≠ 0 := ne_of_gt hG₂₂
  have hσ_ne : σSq ≠ 0 := ne_of_gt hσ
  have hr1 : rateU1Slot1 (omaPowerU1 Rtarget G₁₁ σSq) G₁₁ σSq = Rtarget := by
    rw [rateU1Slot1_def, omaPowerU1_def]
    have harg : 1 + σSq * (2 ^ Rtarget - 1) / G₁₁ * G₁₁ / σSq = (2 : ℝ) ^ Rtarget := by
      field_simp [hG₁₁_ne, hσ_ne]
      ring
    rw [harg, Real.logb_rpow zero_lt_two (by norm_num)]
  have hr12 : rateU1Slot2 0 (omaPowerU2 Rtarget G₂₂ σSq) G₁₂ G₂₂ σSq = 0 := by
    rw [rateU1Slot2_def]
    simp [Real.logb_one]
  have hr2 : totalRateU2 (omaPowerU2 Rtarget G₂₂ σSq) G₂₂ σSq = Rtarget := by
    rw [totalRateU2_def, rateU2Slot2_def, omaPowerU2_def]
    have harg : 1 + σSq * (2 ^ Rtarget - 1) / G₂₂ * G₂₂ / σSq = (2 : ℝ) ^ Rtarget := by
      field_simp [hG₂₂_ne, hσ_ne]
      ring
    rw [harg, Real.logb_rpow zero_lt_two (by norm_num)]
  exact ⟨by rw [totalRateU1_def, hr1, hr12, add_zero], hr2⟩

/-- Joint non-vacuity witness for `IsJointFeasible` and `IsPowerFeasible` on a nontrivial
2-element complex atomic array ($M = 2$). -/
theorem exists_nontrivial_joint_and_power_feasible :
    ∃ (h₁₁ h₂₁ h₁₂ h₂₂ : Fin 2 → ℂ) (P₁₁ P₁₂ P₂₂ : ℝ) (ψ₁ ψ₂ : Fin 2 → ℝ),
      0 < P₁₁ ∧ 0 < P₂₂ ∧
      IsJointFeasible h₁₁ h₂₁ h₁₂ h₂₂ 1 1 (1 / 10) P₁₁ P₁₂ 0 P₂₂ ψ₁ ψ₂ ∧
      IsPowerFeasible 1 (effectiveChannelGain h₁₁ (ψ₁ 0))
        (effectiveChannelGain h₁₂ (ψ₂ 0)) (effectiveChannelGain h₂₂ (ψ₂ 1))
        1 10 10 P₁₁ P₁₂ P₂₂ := by
  refine ⟨fun _ => 1, fun _ => 1, fun _ => 2, fun _ => 1, 1 / 2, 0, 1 / 2,
    fun _ => 0, fun _ => 0, by norm_num, by norm_num, ?_⟩
  have hg1 : effectiveChannelGain (fun _ : Fin 2 => (1 : ℂ)) 0 = 2 := by
    rw [effectiveChannelGain_def]
    simp
  have hg2 : effectiveChannelGain (fun _ : Fin 2 => (2 : ℂ)) 0 = 8 := by
    rw [effectiveChannelGain_def]
    simp
    norm_num
  have hr1 : totalRateU1 (1 / 2) 0 (1 / 2) 2 8 2 1 = 1 := by
    rw [totalRateU1_def, rateU1Slot1_def, rateU1Slot2_def]
    norm_num [Real.logb_one]
  have hr2 : totalRateU2 (1 / 2) 2 1 = 1 := by
    rw [totalRateU2_def, rateU2Slot2_def]
    norm_num
  have him : residualImagEnergy (fun _ : Fin 2 => (1 : ℂ)) (fun _ : Fin 2 => (1 : ℂ))
      (fun _ => 0) = 0 := by
    rw [residualImagEnergy_def]
    simp
  have him2 : residualImagEnergy (fun _ : Fin 2 => (2 : ℂ)) (fun _ : Fin 2 => (1 : ℂ))
      (fun _ => 0) = 0 := by
    rw [residualImagEnergy_def]
    simp
  refine ⟨?_, ?_⟩
  · rw [isJointFeasible_iff, hg1, hg2, hr1, hr2, him, him2]
    norm_num
  · rw [isPowerFeasible_iff, hg1, hg2, hr1, hr2]
    norm_num

end Papers.arxiv_2610_38451
