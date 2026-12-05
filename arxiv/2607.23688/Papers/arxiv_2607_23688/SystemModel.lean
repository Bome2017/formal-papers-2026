module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Miguel Rodrigo Castellanos,
"Optimality of Bang-Bang Switching for Breaking the Chu Limit via Time-Modulated Matching",
arXiv:2607.23688 (v1), https://arxiv.org/abs/2607.23688v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# System Model for Time-Modulated Chu Antenna Circuits

This file formalizes the equivalent RLC circuit model of a spherical $\mathrm{TM}_{01}$-mode
Chu electrically small antenna (ESA) connected to a time-varying matching inductor, together with
the stored reactive energy, radiated and modulation power decomposition, effective modulation
resistance, instantaneous and average quality factor carriers, and the quality-factor excess
functional from Sections II and IV of Akrout and Castellanos (arXiv:2607.23688v1).

## Main declarations

- `Papers.arxiv_2607_23688.chuCapacitance`, `Papers.arxiv_2607_23688.chuInductance`,
  `Papers.arxiv_2607_23688.chuInductance_div_chuCapacitance`,
  `Papers.arxiv_2607_23688.chuResonance_sq_mul`: the static Chu RLC circuit capacitance
  $C = \rho / (c R)$, inductance $L = \rho R / c$, impedance ratio $L / C = R^2$, and resonance
  identity $(c / \rho)^2 (C L) = 1$.
- `Papers.arxiv_2607_23688.modulatedInductance`: general time-varying inductance
  $L(t) = L_0 (1 + h(t))$ and its derivative `Papers.arxiv_2607_23688.deriv_modulatedInductance`.
- `Papers.arxiv_2607_23688.instantaneousQ`, `Papers.arxiv_2607_23688.instantaneousQExcess`,
  `Papers.arxiv_2607_23688.SatisfiesChuExcessCondition`: instantaneous quality factor
  $Q(t) = \omega W_{\mathrm{stored}}(t) / P_{\mathrm{total}}(t)$, excess $\Delta Q(t)$, and
  integral Chu-limit violation criterion.
- `Papers.arxiv_2607_23688.storedEnergyAntenna`,
  `Papers.arxiv_2607_23688.storedEnergyInductor`,
  `Papers.arxiv_2607_23688.storedEnergyTotal`,
  `Papers.arxiv_2607_23688.storedEnergyTotal_eq`: reactive energy decomposition
  $W_{\mathrm{stored}}(t) = \frac{1}{2} I(t)^2 (L_a + L_0(1 + h(t)))$.
- `Papers.arxiv_2607_23688.magneticFlux`, `Papers.arxiv_2607_23688.inductorVoltage`,
  `Papers.arxiv_2607_23688.instantaneousModulationPower`,
  `Papers.arxiv_2607_23688.realModulationPower`,
  `Papers.arxiv_2607_23688.deriv_storedEnergyInductor_add_realModulationPower`: magnetic flux
  rate of change, voltage across the time-varying inductor, and reactive/real modulation power
  split.
- `Papers.arxiv_2607_23688.modulationResistance`,
  `Papers.arxiv_2607_23688.effectiveResistance`, `Papers.arxiv_2607_23688.totalPower`,
  `Papers.arxiv_2607_23688.totalPower_eq`: modulation resistance
  $R_{\mathrm{mod}}(t) = L_0 h'(t)$, effective resistance $R_{\mathrm{eff}}(t)$, and total power
  leaving the system.
- `Papers.arxiv_2607_23688.modulationNumerator`,
  `Papers.arxiv_2607_23688.modulationDenominator`, `Papers.arxiv_2607_23688.modulatedQFactor`,
  `Papers.arxiv_2607_23688.instantaneousQ_eq_modulatedQFactor`: explicit dependence
  $Q(t, h) = N(h(t)) / D(h'(t))$ of the instantaneous quality factor on the modulation waveform
  and its velocity.
- `Papers.arxiv_2607_23688.averageModulation`, `Papers.arxiv_2607_23688.averageQFactor`,
  `Papers.arxiv_2607_23688.modulationLagrangian`,
  `Papers.arxiv_2607_23688.excessFunctional`,
  `Papers.arxiv_2607_23688.excessFunctional_eq_integral_instantaneousQExcess`,
  `Papers.arxiv_2607_23688.excessFunctional_le_iff_satisfiesChuExcessCondition`,
  `Papers.arxiv_2607_23688.excessFunctional_eq_mul_averageQFactor_sub`: interval averages and
  variational objective functional $\mathcal{J}[h]$ linked to Section II and Section IV.A.

## Source correspondence

- Section II and Fig. 1, lines 41–79:
  `Papers.arxiv_2607_23688.chuCapacitance`, `Papers.arxiv_2607_23688.chuInductance`,
  `Papers.arxiv_2607_23688.chuInductance_div_chuCapacitance`,
  `Papers.arxiv_2607_23688.chuResonance_sq_mul`,
  `Papers.arxiv_2607_23688.modulatedInductance`,
  `Papers.arxiv_2607_23688.instantaneousQ`,
  `Papers.arxiv_2607_23688.instantaneousQExcess`,
  `Papers.arxiv_2607_23688.SatisfiesChuExcessCondition`.
- Section IV, lines 110–152 and 223–228: `Papers.arxiv_2607_23688.chuReferenceQ`,
  `Papers.arxiv_2607_23688.storedEnergyTotal`,
  `Papers.arxiv_2607_23688.storedEnergyTotal_eq`,
  `Papers.arxiv_2607_23688.totalPower`,
  `Papers.arxiv_2607_23688.inductorVoltage_eq`,
  `Papers.arxiv_2607_23688.instantaneousModulationPower_eq`,
  `Papers.arxiv_2607_23688.totalPower_eq`,
  `Papers.arxiv_2607_23688.modulatedQFactor` and
  `Papers.arxiv_2607_23688.instantaneousQ_eq_modulatedQFactor`,
  `Papers.arxiv_2607_23688.effectiveResistance`.
- Section IV.A–B, lines 162–176: `Papers.arxiv_2607_23688.averageModulation`,
  `Papers.arxiv_2607_23688.averageQFactor`, `Papers.arxiv_2607_23688.modulationLagrangian`,
  `Papers.arxiv_2607_23688.excessFunctional`,
  `Papers.arxiv_2607_23688.excessFunctional_eq_integral_instantaneousQExcess`,
  `Papers.arxiv_2607_23688.excessFunctional_le_iff_satisfiesChuExcessCondition`,
  `Papers.arxiv_2607_23688.excessFunctional_eq_mul_averageQFactor_sub`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2607_23688

/-! ### Section II: Chu Antenna RLC Circuit and Time-Varying Inductance -/

/-- Equivalent capacitance $C = \rho / (c R)$ of a spherical $\mathrm{TM}_{01}$-mode Chu
electrically small antenna of enclosing sphere radius $\rho$, vacuum speed of light $c$, and
radiation resistance $R$. -/
noncomputable def chuCapacitance (ρ c R : ℝ) : ℝ :=
  ρ / (c * R)

/-- Unfolding equation for `chuCapacitance`. -/
theorem chuCapacitance_def (ρ c R : ℝ) : chuCapacitance ρ c R = ρ / (c * R) := by
  rfl

@[simp, grind =]
theorem chuCapacitance_zero_radius (c R : ℝ) : chuCapacitance 0 c R = 0 := by
  simp [chuCapacitance]

/-- Equivalent inductance $L = (\rho R) / c$ of a spherical $\mathrm{TM}_{01}$-mode Chu
electrically small antenna of enclosing sphere radius $\rho$, vacuum speed of light $c$, and
radiation resistance $R$. -/
noncomputable def chuInductance (ρ c R : ℝ) : ℝ :=
  (ρ * R) / c

/-- Unfolding equation for `chuInductance`. -/
theorem chuInductance_def (ρ c R : ℝ) : chuInductance ρ c R = (ρ * R) / c := by
  rfl

@[simp, grind =]
theorem chuInductance_zero_radius (c R : ℝ) : chuInductance 0 c R = 0 := by
  simp [chuInductance]

/-- Dividing the Chu inductance $L = (\rho R) / c$ by a nonzero resistance $R$ recovers the
characteristic time scale $\rho / c$. -/
theorem chuInductance_div_resistance {ρ c R : ℝ} (hR : R ≠ 0) :
    chuInductance ρ c R / R = ρ / c := by
  rw [chuInductance_def, div_right_comm, mul_div_cancel_right₀ ρ hR]

/-- Multiplying the Chu capacitance $C = \rho / (c R)$ by a nonzero resistance $R$ recovers the
characteristic time scale $\rho / c$. -/
theorem chuCapacitance_mul_resistance {ρ c R : ℝ} (hR : R ≠ 0) :
    chuCapacitance ρ c R * R = ρ / c := by
  rw [chuCapacitance_def, ← div_div, div_mul_cancel₀ _ hR]

/-- For nonzero resistance $R$, the product $C L$ of the Chu capacitance and Chu inductance equals
$(\rho / c)^2$. -/
theorem chuCapacitance_mul_chuInductance {ρ c R : ℝ} (hR : R ≠ 0) :
    chuCapacitance ρ c R * chuInductance ρ c R = (ρ / c) ^ 2 := by
  rw [chuCapacitance_def, chuInductance_def]
  have h : (ρ / (c * R)) * ((ρ * R) / c) = (ρ / c) * ((ρ * R) / (c * R)) := by ring
  rw [h, mul_div_mul_right ρ c hR, sq]

/-- For nonzero enclosing sphere radius $\rho \ne 0$ and vacuum speed of light $c \ne 0$, the
characteristic impedance ratio $L / C$ of the Chu RLC circuit equals $R^2$. -/
theorem chuInductance_div_chuCapacitance {ρ c R : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0) :
    chuInductance ρ c R / chuCapacitance ρ c R = R ^ 2 := by
  rw [chuInductance_def, chuCapacitance_def]
  by_cases hR : R = 0
  · subst hR
    simp
  · field_simp

/-- At the Chu resonant angular frequency $\omega_0 = c / \rho$ (with $\rho \ne 0$, $c \ne 0$,
and $R \ne 0$), the LC resonance condition $(c / \rho)^2 (C L) = 1$ holds. -/
theorem chuResonance_sq_mul {ρ c R : ℝ} (hρ : ρ ≠ 0) (hc : c ≠ 0) (hR : R ≠ 0) :
    (c / ρ) ^ 2 * (chuCapacitance ρ c R * chuInductance ρ c R) = 1 := by
  rw [chuCapacitance_mul_chuInductance hR]
  field_simp

/-- General time-varying matching inductance $L(t) = L_0 (1 + h(t))$ parameterized by a static
inductance $L_0$ and a dimensionless modulation waveform $h : \mathbb{R} \to \mathbb{R}$. -/
def modulatedInductance (L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  L₀ * (1 + h t)

/-- Unfolding equation for `modulatedInductance`. -/
theorem modulatedInductance_def (L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulatedInductance L₀ h t = L₀ * (1 + h t) := by
  rfl

@[simp, grind =]
theorem modulatedInductance_zero (h : ℝ → ℝ) (t : ℝ) :
    modulatedInductance 0 h t = 0 := by
  simp [modulatedInductance]

@[simp, grind =]
theorem modulatedInductance_const_zero (L₀ t : ℝ) :
    modulatedInductance L₀ (fun _ ↦ 0) t = L₀ := by
  simp [modulatedInductance]

/-- If the modulation function $h$ has derivative $h'$ at time $t$, then the modulated inductance
$L(t) = L_0 (1 + h(t))$ has derivative $L_0 h'$ at $t$. -/
theorem hasDerivAt_modulatedInductance (L₀ : ℝ) {h : ℝ → ℝ} {t h' : ℝ}
    (hh : HasDerivAt h h' t) :
    HasDerivAt (modulatedInductance L₀ h) (L₀ * h') t := by
  unfold modulatedInductance
  exact (hh.const_add 1).const_mul L₀

/-- The time derivative of the modulated inductance $L(t) = L_0 (1 + h(t))$ is $L_0 h'(t)$. -/
theorem deriv_modulatedInductance (L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    deriv (modulatedInductance L₀ h) t = L₀ * deriv h t := by
  unfold modulatedInductance
  rw [deriv_const_mul_field, deriv_const_add]

/-- Instantaneous quality factor $Q(t) = (\omega W_{\mathrm{stored}}(t)) / P_{\mathrm{total}}(t)$
of a time-varying resonant antenna circuit at angular frequency $\omega$. -/
noncomputable def instantaneousQ (ω : ℝ) (W_stored P_total : ℝ → ℝ) (t : ℝ) : ℝ :=
  (ω * W_stored t) / P_total t

/-- Unfolding equation for `instantaneousQ`. -/
theorem instantaneousQ_def (ω : ℝ) (W_stored P_total : ℝ → ℝ) (t : ℝ) :
    instantaneousQ ω W_stored P_total t = (ω * W_stored t) / P_total t := by
  rfl

@[simp, grind =]
theorem instantaneousQ_zero_freq (W_stored P_total : ℝ → ℝ) (t : ℝ) :
    instantaneousQ 0 W_stored P_total t = 0 := by
  simp [instantaneousQ]

/-- Instantaneous quality-factor excess $\Delta Q(t) = Q(t) - Q_{\mathrm{Chu}}$ relative to the
static Chu quality-factor reference $Q_{\mathrm{Chu}}$. -/
def instantaneousQExcess (Q : ℝ → ℝ) (Q_Chu : ℝ) (t : ℝ) : ℝ :=
  Q t - Q_Chu

/-- Unfolding equation for `instantaneousQExcess`. -/
theorem instantaneousQExcess_def (Q : ℝ → ℝ) (Q_Chu t : ℝ) :
    instantaneousQExcess Q Q_Chu t = Q t - Q_Chu := by
  rfl

@[simp, grind =]
theorem instantaneousQExcess_self (Q_Chu t : ℝ) :
    instantaneousQExcess (fun _ ↦ Q_Chu) Q_Chu t = 0 := by
  simp [instantaneousQExcess]

/-- Additive decomposition $Q(t) = Q_{\mathrm{Chu}} + \Delta Q(t)$ of the instantaneous quality
factor into the static Chu bound and the time-dependent excess. -/
theorem instantaneousQ_eq_add_excess (Q : ℝ → ℝ) (Q_Chu t : ℝ) :
    Q t = Q_Chu + instantaneousQExcess Q Q_Chu t := by
  rw [instantaneousQExcess_def, add_sub_cancel]

/-- Integral condition $\int_0^{T_0} \Delta Q(t)\, \mathrm{d}t \le -\alpha Q_{\mathrm{Chu}}$
expressing that the time-integrated quality-factor excess over $[0, T_0]$ violates the static Chu
reference $Q_{\mathrm{Chu}}$ by a fractional margin $\alpha$. -/
def SatisfiesChuExcessCondition (ΔQ : ℝ → ℝ) (T₀ α Q_Chu : ℝ) : Prop :=
  (∫ t in (0 : ℝ)..T₀, ΔQ t) ≤ -α * Q_Chu

/-- Unfolding equation for `SatisfiesChuExcessCondition`. -/
theorem satisfiesChuExcessCondition_def (ΔQ : ℝ → ℝ) (T₀ α Q_Chu : ℝ) :
    SatisfiesChuExcessCondition ΔQ T₀ α Q_Chu =
      ((∫ t in (0 : ℝ)..T₀, ΔQ t) ≤ -α * Q_Chu) := by
  rfl

@[simp, grind =]
theorem satisfiesChuExcessCondition_iff (ΔQ : ℝ → ℝ) (T₀ α Q_Chu : ℝ) :
    SatisfiesChuExcessCondition ΔQ T₀ α Q_Chu ↔
      (∫ t in (0 : ℝ)..T₀, ΔQ t) ≤ -α * Q_Chu := by
  rfl

/-! ### Section IV: Energy, Power, Modulation Resistance, and Modulated Quality Factor -/

/-- Static Chu quality factor reference $Q_{\mathrm{Chu}} = (\omega L_a) / R_a$ of an antenna with
equivalent inductance $L_a$ and radiation resistance $R_a$ at angular frequency $\omega$. -/
noncomputable def chuReferenceQ (ω L_a R_a : ℝ) : ℝ :=
  (ω * L_a) / R_a

/-- Unfolding equation for `chuReferenceQ`. -/
theorem chuReferenceQ_def (ω L_a R_a : ℝ) :
    chuReferenceQ ω L_a R_a = (ω * L_a) / R_a := by
  rfl

@[simp, grind =]
theorem chuReferenceQ_zero_freq (L_a R_a : ℝ) :
    chuReferenceQ 0 L_a R_a = 0 := by
  simp [chuReferenceQ]

/-- Instantaneous reactive energy $W_a(t) = \frac{1}{2} L_a I(t)^2$ stored in the antenna
near-field inductance $L_a$ for current $I(t)$. -/
noncomputable def storedEnergyAntenna (L_a : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * L_a * (I t) ^ 2

/-- Unfolding equation for `storedEnergyAntenna`. -/
theorem storedEnergyAntenna_def (L_a : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    storedEnergyAntenna L_a I t = (1 / 2 : ℝ) * L_a * (I t) ^ 2 := by
  rfl

/-- Instantaneous magnetic energy $W_L(t) = \frac{1}{2} L(t) I(t)^2$ stored in a time-varying
inductor $L(t)$ carrying current $I(t)$. -/
noncomputable def storedEnergyInductor (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * L t * (I t) ^ 2

/-- Unfolding equation for `storedEnergyInductor`. -/
theorem storedEnergyInductor_def (L I : ℝ → ℝ) (t : ℝ) :
    storedEnergyInductor L I t = (1 / 2 : ℝ) * L t * (I t) ^ 2 := by
  rfl

/-- Total instantaneous reactive energy $W_{\mathrm{stored}}(t) = W_a(t) + W_L(t)$ of an antenna
of inductance $L_a$ coupled to a modulated inductor $L(t) = L_0 (1 + h(t))$. -/
noncomputable def storedEnergyTotal (L_a L₀ : ℝ) (I h : ℝ → ℝ) (t : ℝ) : ℝ :=
  storedEnergyAntenna L_a I t + storedEnergyInductor (modulatedInductance L₀ h) I t

/-- Unfolding equation for `storedEnergyTotal`. -/
theorem storedEnergyTotal_def (L_a L₀ : ℝ) (I h : ℝ → ℝ) (t : ℝ) :
    storedEnergyTotal L_a L₀ I h t =
      storedEnergyAntenna L_a I t + storedEnergyInductor (modulatedInductance L₀ h) I t := by
  rfl

/-- Explicit factored form $W_{\mathrm{stored}}(t) = \frac{1}{2} I(t)^2 (L_a + L_0 (1 + h(t)))$
of the total reactive stored energy. -/
theorem storedEnergyTotal_eq (L_a L₀ : ℝ) (I h : ℝ → ℝ) (t : ℝ) :
    storedEnergyTotal L_a L₀ I h t =
      (1 / 2 : ℝ) * (I t) ^ 2 * (L_a + L₀ * (1 + h t)) := by
  rw [storedEnergyTotal_def, storedEnergyAntenna_def, storedEnergyInductor_def,
    modulatedInductance_def]
  ring

/-- Instantaneous radiated power $P_{\mathrm{rad}}(t) = \frac{1}{2} R_a I(t)^2$ dissipated across
the antenna radiation resistance $R_a$. -/
noncomputable def radiatedPower (R_a : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R_a * (I t) ^ 2

/-- Unfolding equation for `radiatedPower`. -/
theorem radiatedPower_def (R_a : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    radiatedPower R_a I t = (1 / 2 : ℝ) * R_a * (I t) ^ 2 := by
  rfl

/-- Instantaneous internal ohmic loss power $P_{\mathrm{loss}}(t) = \frac{1}{2} R_m I(t)^2$
dissipated in the modulator loss resistance $R_m$. -/
noncomputable def modulatorLossPower (R_m : ℝ) (I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * R_m * (I t) ^ 2

/-- Unfolding equation for `modulatorLossPower`. -/
theorem modulatorLossPower_def (R_m : ℝ) (I : ℝ → ℝ) (t : ℝ) :
    modulatorLossPower R_m I t = (1 / 2 : ℝ) * R_m * (I t) ^ 2 := by
  rfl

/-- Instantaneous magnetic flux $\Phi(t) = L(t) I(t)$ through a time-varying inductor $L(t)$
carrying current $I(t)$. -/
def magneticFlux (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  L t * I t

/-- Unfolding equation for `magneticFlux`. -/
theorem magneticFlux_def (L I : ℝ → ℝ) (t : ℝ) :
    magneticFlux L I t = L t * I t := by
  rfl

/-- Instantaneous voltage $V_L(t) = \frac{\mathrm{d}}{\mathrm{d}t}(L(t) I(t))$ across a
time-varying inductor $L(t)$ carrying current $I(t)$. -/
noncomputable def inductorVoltage (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  deriv (magneticFlux L I) t

/-- Unfolding equation for `inductorVoltage`. -/
theorem inductorVoltage_def (L I : ℝ → ℝ) (t : ℝ) :
    inductorVoltage L I t = deriv (magneticFlux L I) t := by
  rfl

/-- Instantaneous terminal power $V_L(t) I(t)$ across the time-varying inductor. -/
noncomputable def instantaneousModulationPower (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  inductorVoltage L I t * I t

/-- Unfolding equation for `instantaneousModulationPower`. -/
theorem instantaneousModulationPower_def (L I : ℝ → ℝ) (t : ℝ) :
    instantaneousModulationPower L I t = inductorVoltage L I t * I t := by
  rfl

/-- Cycle-averaged real modulation power contribution $\frac{1}{2} L'(t) I(t)^2$ entering the
effective total power denominator of the modulated antenna circuit. -/
noncomputable def realModulationPower (L I : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2 : ℝ) * deriv L t * (I t) ^ 2

/-- Unfolding equation for `realModulationPower`. -/
theorem realModulationPower_def (L I : ℝ → ℝ) (t : ℝ) :
    realModulationPower L I t = (1 / 2 : ℝ) * deriv L t * (I t) ^ 2 := by
  rfl

/-- Product rule for the magnetic flux $\Phi(t) = L(t) I(t)$: if $L$ has derivative $L'$ and $I$
has derivative $I'$ at $t$, then $\Phi$ has derivative $L(t) I' + I(t) L'$ at $t$. -/
theorem hasDerivAt_magneticFlux {L I : ℝ → ℝ} {t L' I' : ℝ}
    (hL : HasDerivAt L L' t) (hI : HasDerivAt I I' t) :
    HasDerivAt (magneticFlux L I) (L t * I' + I t * L') t := by
  unfold magneticFlux
  convert hL.mul hI using 1
  ring

/-- The voltage across a differentiable time-varying inductor $L$ carrying a differentiable
current $I$ decomposes as $V_L(t) = L(t) I'(t) + I(t) L'(t)$. -/
theorem inductorVoltage_eq {L I : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ L t) (hI : DifferentiableAt ℝ I t) :
    inductorVoltage L I t = L t * deriv I t + I t * deriv L t := by
  rw [inductorVoltage_def]
  exact (hasDerivAt_magneticFlux hL.hasDerivAt hI.hasDerivAt).deriv

/-- The instantaneous terminal power $V_L(t) I(t)$ across a differentiable time-varying inductor
$L$ carrying a differentiable current $I$ decomposes as
$L(t) I(t) I'(t) + I(t)^2 L'(t)$. -/
theorem instantaneousModulationPower_eq {L I : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ L t) (hI : DifferentiableAt ℝ I t) :
    instantaneousModulationPower L I t =
      L t * I t * deriv I t + (I t) ^ 2 * deriv L t := by
  rw [instantaneousModulationPower_def, inductorVoltage_eq hL hI]
  ring

/-- Energy-power balance for a time-varying inductor: the rate of change of stored magnetic energy
$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{1}{2} L(t) I(t)^2\right)$ plus the real modulation
power $\frac{1}{2} L'(t) I(t)^2$ equals the total instantaneous terminal power
$V_L(t) I(t) = L(t) I(t) I'(t) + I(t)^2 L'(t)$. -/
theorem deriv_storedEnergyInductor_add_realModulationPower {L I : ℝ → ℝ} {t : ℝ}
    (hL : DifferentiableAt ℝ L t) (hI : DifferentiableAt ℝ I t) :
    deriv (storedEnergyInductor L I) t + realModulationPower L I t =
      instantaneousModulationPower L I t := by
  rw [instantaneousModulationPower_eq hL hI, realModulationPower_def]
  have hW : HasDerivAt (storedEnergyInductor L I)
      ((1 / 2 : ℝ) * deriv L t * (I t) ^ 2 +
        (1 / 2 : ℝ) * L t * (2 * I t * deriv I t)) t := by
    unfold storedEnergyInductor
    have h1 : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * L s) ((1 / 2 : ℝ) * deriv L t) t :=
      hL.hasDerivAt.const_mul (1 / 2 : ℝ)
    have h2 : HasDerivAt (fun s ↦ (I s) ^ 2) (2 * I t * deriv I t) t := by
      convert (hI.hasDerivAt.pow 2) using 1
      ring
    exact h1.mul h2
  rw [hW.deriv]
  ring

/-- Modulation resistance $R_{\mathrm{mod}}(t) = L_0 h'(t)$ induced by the time derivative of the
modulation function $h$. -/
noncomputable def modulationResistance (L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  L₀ * deriv h t

/-- Unfolding equation for `modulationResistance`. -/
theorem modulationResistance_def (L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulationResistance L₀ h t = L₀ * deriv h t := by
  rfl

/-- Total effective resistance $R_{\mathrm{eff}}(t) = R_a + R_m + R_{\mathrm{mod}}(t)$ of the
time-modulated antenna circuit. -/
noncomputable def effectiveResistance (R_a R_m L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  R_a + R_m + modulationResistance L₀ h t

/-- Unfolding equation for `effectiveResistance`. -/
theorem effectiveResistance_def (R_a R_m L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    effectiveResistance R_a R_m L₀ h t = R_a + R_m + modulationResistance L₀ h t := by
  rfl

/-- Explicit expansion $R_{\mathrm{eff}}(t) = R_a + R_m + L_0 h'(t)$ of the effective resistance
in terms of the modulation derivative. -/
theorem effectiveResistance_eq (R_a R_m L₀ : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    effectiveResistance R_a R_m L₀ h t = R_a + R_m + L₀ * deriv h t := by
  rw [effectiveResistance_def, modulationResistance_def]

/-- Total instantaneous power $P_{\mathrm{total}}(t) = P_{\mathrm{rad}}(t) + P_{\mathrm{loss}}(t)
+ P_{\mathrm{mod,real}}(t)$ leaving the time-modulated antenna system. -/
noncomputable def totalPower (R_a R_m L₀ : ℝ) (I h : ℝ → ℝ) (t : ℝ) : ℝ :=
  radiatedPower R_a I t + modulatorLossPower R_m I t +
    realModulationPower (modulatedInductance L₀ h) I t

/-- Unfolding equation for `totalPower`. -/
theorem totalPower_def (R_a R_m L₀ : ℝ) (I h : ℝ → ℝ) (t : ℝ) :
    totalPower R_a R_m L₀ I h t =
      radiatedPower R_a I t + modulatorLossPower R_m I t +
        realModulationPower (modulatedInductance L₀ h) I t := by
  rfl

/-- Factored form $P_{\mathrm{total}}(t) = \frac{1}{2} I(t)^2 (R_a + R_m + L_0 h'(t))$ of the
total power for a modulation function $h$ differentiable at $t$. -/
theorem totalPower_eq (R_a R_m L₀ : ℝ) (I : ℝ → ℝ) {h : ℝ → ℝ} {t : ℝ}
    (hh : DifferentiableAt ℝ h t) :
    totalPower R_a R_m L₀ I h t =
      (1 / 2 : ℝ) * (I t) ^ 2 * (R_a + R_m + L₀ * deriv h t) := by
  rw [totalPower_def, radiatedPower_def, modulatorLossPower_def, realModulationPower_def,
    (hasDerivAt_modulatedInductance L₀ hh.hasDerivAt).deriv]
  ring

/-- Energy-storage numerator $N(h) = \omega (L_a + L_0 (1 + h))$ of the modulated quality factor
at modulation value $h$. -/
def modulationNumerator (ω L_a L₀ : ℝ) (h_val : ℝ) : ℝ :=
  ω * (L_a + L₀ * (1 + h_val))

/-- Unfolding equation for `modulationNumerator`. -/
theorem modulationNumerator_def (ω L_a L₀ : ℝ) (h_val : ℝ) :
    modulationNumerator ω L_a L₀ h_val = ω * (L_a + L₀ * (1 + h_val)) := by
  rfl

/-- Power-dissipation denominator $D(h') = R_a + R_m + L_0 h'$ of the modulated quality factor
at modulation derivative $h'$. -/
def modulationDenominator (R_a R_m L₀ : ℝ) (h_deriv : ℝ) : ℝ :=
  R_a + R_m + L₀ * h_deriv

/-- Unfolding equation for `modulationDenominator`. -/
theorem modulationDenominator_def (R_a R_m L₀ : ℝ) (h_deriv : ℝ) :
    modulationDenominator R_a R_m L₀ h_deriv = R_a + R_m + L₀ * h_deriv := by
  rfl

/-- Instantaneous quality factor $Q(t, h) = N(h(t)) / D(h'(t))$ of the time-modulated antenna
circuit expressed as a function of the modulation trajectory $h$. -/
noncomputable def modulatedQFactor (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (t : ℝ) : ℝ :=
  modulationNumerator ω L_a L₀ (h t) / modulationDenominator R_a R_m L₀ (deriv h t)

/-- Unfolding equation for `modulatedQFactor`. -/
theorem modulatedQFactor_def (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulatedQFactor ω L_a L₀ R_a R_m h t =
      modulationNumerator ω L_a L₀ (h t) / modulationDenominator R_a R_m L₀ (deriv h t) := by
  rfl

/-- Explicit rational formula
$Q(t, h) = \omega (L_a + L_0 (1 + h(t))) / (R_a + R_m + L_0 h'(t))$ for the modulated quality
factor. -/
theorem modulatedQFactor_eq (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (t : ℝ) :
    modulatedQFactor ω L_a L₀ R_a R_m h t =
      (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m + L₀ * deriv h t) := by
  rw [modulatedQFactor_def, modulationNumerator_def, modulationDenominator_def]

/-- When the instantaneous current $I(t)$ is nonzero and the modulation waveform $h$ is
differentiable at $t$, the ratio $\omega W_{\mathrm{stored}}(t) / P_{\mathrm{total}}(t)$ cancels
the common factor $\frac{1}{2} I(t)^2$ and equals $Q(t, h) = N(h(t)) / D(h'(t))$. -/
theorem instantaneousQ_eq_modulatedQFactor (ω L_a L₀ R_a R_m : ℝ) {I h : ℝ → ℝ} {t : ℝ}
    (hI : I t ≠ 0) (hh : DifferentiableAt ℝ h t) :
    instantaneousQ ω (storedEnergyTotal L_a L₀ I h) (totalPower R_a R_m L₀ I h) t =
      modulatedQFactor ω L_a L₀ R_a R_m h t := by
  rw [instantaneousQ_def, storedEnergyTotal_eq, totalPower_eq R_a R_m L₀ I hh,
    modulatedQFactor_eq]
  have hI2 : (1 / 2 : ℝ) * (I t) ^ 2 ≠ 0 := by
    positivity [sq_pos_of_ne_zero hI]
  have hnum : ω * ((1 / 2 : ℝ) * (I t) ^ 2 * (L_a + L₀ * (1 + h t))) =
      ((1 / 2 : ℝ) * (I t) ^ 2) * (ω * (L_a + L₀ * (1 + h t))) := by ring
  rw [hnum, mul_div_mul_left _ _ hI2]

/-! ### Section IV.A–B: Time-Averaged Carriers and Variational Excess Functional -/

/-- Time average $h_0 = \frac{1}{T_0} \int_0^{T_0} h(t)\, \mathrm{d}t$ of the modulation waveform
over the modulation period $[0, T_0]$. -/
noncomputable def averageModulation (h : ℝ → ℝ) (T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in (0 : ℝ)..T₀, h t

/-- Unfolding equation for `averageModulation`. -/
theorem averageModulation_def (h : ℝ → ℝ) (T₀ : ℝ) :
    averageModulation h T₀ = (1 / T₀) * ∫ t in (0 : ℝ)..T₀, h t := by
  rfl

/-- Time-averaged quality factor $Q = \frac{1}{T_0} \int_0^{T_0} Q(t, h)\, \mathrm{d}t$ over the
modulation period $[0, T_0]$. -/
noncomputable def averageQFactor (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) : ℝ :=
  (1 / T₀) * ∫ t in (0 : ℝ)..T₀, modulatedQFactor ω L_a L₀ R_a R_m h t

/-- Unfolding equation for `averageQFactor`. -/
theorem averageQFactor_def (ω L_a L₀ R_a R_m : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) :
    averageQFactor ω L_a L₀ R_a R_m h T₀ =
      (1 / T₀) * ∫ t in (0 : ℝ)..T₀, modulatedQFactor ω L_a L₀ R_a R_m h t := by
  rfl

/-- Pointwise Lagrangian integrand $\mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ of the
quality-factor excess functional. -/
noncomputable def modulationLagrangian (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h_val h_deriv : ℝ) : ℝ :=
  modulationNumerator ω L_a L₀ h_val / modulationDenominator R_a R_m L₀ h_deriv - Q_Chu

/-- Unfolding equation for `modulationLagrangian`. -/
theorem modulationLagrangian_def (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h_val h_deriv : ℝ) :
    modulationLagrangian ω L_a L₀ R_a R_m Q_Chu h_val h_deriv =
      modulationNumerator ω L_a L₀ h_val / modulationDenominator R_a R_m L₀ h_deriv - Q_Chu := by
  rfl

/-- Variational quality-factor excess functional
$\mathcal{J}[h] = \int_0^{T_0} (Q(t, h) - Q_{\mathrm{Chu}})\, \mathrm{d}t$ over the modulation
period $[0, T_0]$. -/
noncomputable def excessFunctional (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T₀, (modulatedQFactor ω L_a L₀ R_a R_m h t - Q_Chu)

/-- Unfolding equation for `excessFunctional`. -/
theorem excessFunctional_def (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ =
      ∫ t in (0 : ℝ)..T₀, (modulatedQFactor ω L_a L₀ R_a R_m h t - Q_Chu) := by
  rfl

/-- The quality-factor excess functional $\mathcal{J}[h]$ equals the interval integral of the
pointwise Lagrangian $\mathcal{L}(h(t), h'(t))$ over $[0, T_0]$. -/
theorem excessFunctional_eq_integral_lagrangian
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ =
      ∫ t in (0 : ℝ)..T₀, modulationLagrangian ω L_a L₀ R_a R_m Q_Chu (h t) (deriv h t) := by
  rfl

/-- The quality-factor excess functional $\mathcal{J}[h]$ equals the interval integral of the
Section II instantaneous quality-factor excess
$\Delta Q(t) = Q(t, h) - Q_{\mathrm{Chu}}$ over $[0, T_0]$. -/
theorem excessFunctional_eq_integral_instantaneousQExcess
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h : ℝ → ℝ) (T₀ : ℝ) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ =
      ∫ t in (0 : ℝ)..T₀,
        instantaneousQExcess (modulatedQFactor ω L_a L₀ R_a R_m h) Q_Chu t := by
  rfl

/-- The variational inequality $\mathcal{J}[h] \le -\alpha Q_{\mathrm{Chu}}$ coincides with the
Section II Chu-excess integral criterion `SatisfiesChuExcessCondition` for the modulated
quality factor $Q(t, h)$. -/
theorem excessFunctional_le_iff_satisfiesChuExcessCondition
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) (h : ℝ → ℝ) (T₀ α : ℝ) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ ≤ -α * Q_Chu ↔
      SatisfiesChuExcessCondition
        (instantaneousQExcess (modulatedQFactor ω L_a L₀ R_a R_m h) Q_Chu) T₀ α Q_Chu := by
  rfl

/-- Whenever $Q(t, h)$ is interval-integrable on $[0, T_0]$, the excess functional
$\mathcal{J}[h]$ factors as $T_0 (Q - Q_{\mathrm{Chu}})$ in terms of the time-averaged quality
factor $Q = \frac{1}{T_0} \int_0^{T_0} Q(t, h)\, \mathrm{d}t$. -/
theorem excessFunctional_eq_mul_averageQFactor_sub
    {ω L_a L₀ R_a R_m : ℝ} (Q_Chu : ℝ) {h : ℝ → ℝ} {T₀ : ℝ}
    (hint : IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h)
      MeasureTheory.volume 0 T₀) :
    excessFunctional ω L_a L₀ R_a R_m Q_Chu h T₀ =
      T₀ * (averageQFactor ω L_a L₀ R_a R_m h T₀ - Q_Chu) := by
  rw [excessFunctional_def, averageQFactor_def,
    intervalIntegral.integral_sub hint intervalIntegrable_const,
    intervalIntegral.integral_const, sub_zero, smul_eq_mul]
  by_cases hT : T₀ = 0
  · subst hT
    simp
  · field_simp

end Papers.arxiv_2607_23688
