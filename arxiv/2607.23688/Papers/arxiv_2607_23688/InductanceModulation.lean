module

/- Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Mohamed Akrout, Miguel Rodrigo Castellanos,
"Optimality of Bang-Bang Switching for Breaking the Chu Limit via Time-Modulated Matching",
arXiv:2607.23688 (v1), https://arxiv.org/abs/2607.23688v1. Original paper copyright (c) 2026 the
author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
original authors is implied. See README.md. -/

public import PaperLib.Analysis.Variational.NullLagrangian
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Topology.EMetricSpace.Lipschitz
public import Papers.arxiv_2607_23688.SystemModel
import PaperLib.Analysis.Variational.EulerLagrange
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-!
# Sinusoidal Modulation, Performance Bounds, and Variational Governing ODE

This file formalizes Section III ("Limitations of Sinusoidal Modulation") and Section IV.A–B
("Performance bounds" and "Variational optimization") of Akrout and Castellanos
(arXiv:2607.23688v1).

## Main declarations

- `Papers.arxiv_2607_23688.sinusoidalModulation`,
  `Papers.arxiv_2607_23688.sinusoidalInductance`,
  `Papers.arxiv_2607_23688.sinusoidalQExcess`,
  `Papers.arxiv_2607_23688.sinusoidalInstantaneousQ`: sinusoidal modulation waveform
  $h(t) = \cos(\omega_M t)$, inductance $L(t) = L_0 (1 + \cos(\omega_M t))$, instantaneous
  quality-factor excess $\Delta Q(t) = \omega L(t) / R$, and instantaneous quality factor
  $Q(t) = Q_{\mathrm{Chu}} + \Delta Q(t)$.
- `Papers.arxiv_2607_23688.integral_one_add_cos`,
  `Papers.arxiv_2607_23688.integral_sinusoidalQExcess`,
  `Papers.arxiv_2607_23688.satisfiesChuExcessCondition_sinusoidal_iff`,
  `Papers.arxiv_2607_23688.satisfiesChuExcessCondition_sinusoidal_unit_iff`: exact interval
  integrals of sinusoidal modulation over $[0, T_0]$ and the algebraic Chu-excess condition.
- `Papers.arxiv_2607_23688.nonneg_add_sin`,
  `Papers.arxiv_2607_23688.not_satisfiesChuExcessCondition_sinusoidal_of_pos`,
  `Papers.arxiv_2607_23688.sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.scaledSinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.hasDerivAt_sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.monotone_sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.fig2_benchmark_excessFraction_approx`: sign analysis of the printed
  sinusoidal Chu-excess inequality, monotonicity of the positive excess trade-off curve
  $\alpha(T_0) = (\omega_M T_0 + \sin(\omega_M T_0)) / (\omega_M Q_{\mathrm{Chu}})$, and the
  Fig. 2 $1\,\mathrm{GHz}$ numerical benchmark at $T_0 = 1\,\mathrm{s}$.
- `Papers.arxiv_2607_23688.lemma1_printed_bounds_counterexample`,
  `Papers.arxiv_2607_23688.averageQFactor_bounds_of_modulationResistance_bounds`,
  `Papers.arxiv_2607_23688.averageQFactor_bounds_of_neg_lower_bound`: concrete physical
  counterexample to the printed direction of the average quality-factor bounds and the sharp
  repaired upper and lower bounds for Lipschitz modulation under bounded modulation resistance
  $R_{\mathrm{lwr}} \le L_0 h'(t) \le R_{\mathrm{upp}}$.
- `Papers.arxiv_2607_23688.lagrangianPartialH`,
  `Papers.arxiv_2607_23688.lagrangianPartialHDeriv`,
  `Papers.arxiv_2607_23688.lagrangianPartialHDerivTimeDeriv`,
  `Papers.arxiv_2607_23688.hasDerivAt_modulationLagrangian_h`,
  `Papers.arxiv_2607_23688.hasDerivAt_modulationLagrangian_hDeriv`,
  `Papers.arxiv_2607_23688.hasDerivAt_lagrangianPartialHDeriv_comp`: partial derivatives of the
  Lagrangian $\mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ and the total time derivative
  $\frac{\mathrm{d}}{\mathrm{d}t}(\partial \mathcal{L} / \partial h')$.
- `Papers.arxiv_2607_23688.integral_mul_deriv_eq_neg_integral_deriv_mul`,
  `Papers.arxiv_2607_23688.firstVariation_eq_eulerLagrange_integral`,
  `Papers.arxiv_2607_23688.hasDerivAt_excessFunctional_variation`,
  `Papers.arxiv_2607_23688.hasDerivAt_excessFunctional_variation_deriv`,
  `Papers.arxiv_2607_23688.forall_eulerLagrangeCondition_of_firstVariation_eq_zero`: first
  variation of the excess functional $\mathcal{J}[h]$, integration by parts for perturbations
  $\eta(0) = \eta(T_0) = 0$, and derivation of the pointwise Euler–Lagrange equation via the
  fundamental lemma of the calculus of variations.
- `Papers.arxiv_2607_23688.EulerLagrangeCondition`,
  `Papers.arxiv_2607_23688.GoverningODE1`,
  `Papers.arxiv_2607_23688.InductiveModulationCondition`,
  `Papers.arxiv_2607_23688.eulerLagrangeCondition_iff_governingODE1`,
  `Papers.arxiv_2607_23688.governingODE1_iff_inductiveModulationCondition`,
  `Papers.arxiv_2607_23688.eulerLagrangeCondition_iff_inductiveModulationCondition`,
  `Papers.arxiv_2607_23688.eulerLagrange1D_modulationLagrangian_eq`,
  `Papers.arxiv_2607_23688.isActionStationary_iff_forall_eulerLagrangeCondition`,
  `Papers.arxiv_2607_23688.forall_eulerLagrangeCondition_of_isActionStationary`,
  `Papers.arxiv_2607_23688.isActionStationary_iff_forall_inductiveModulationCondition`,
  `Papers.arxiv_2607_23688.forall_inductiveModulationCondition_of_firstVariation_eq_zero`,
  `Papers.arxiv_2607_23688.not_inductiveModulationCondition_static`,
  `Papers.arxiv_2607_23688.exists_inductiveModulationCondition_solution`: equivalence between
  the Euler–Lagrange equation, `TauCeti.IsActionStationary`, and the governing second-order
  nonlinear inductive modulation ODE, together with non-stationarity of static trajectories and
  existence of interior solutions.

## Source correspondence

- Section III, lines 81–104: `Papers.arxiv_2607_23688.sinusoidalInductance`,
  `Papers.arxiv_2607_23688.sinusoidalInstantaneousQ`,
  `Papers.arxiv_2607_23688.satisfiesChuExcessCondition_sinusoidal_iff` and
  `satisfiesChuExcessCondition_sinusoidal_unit_iff`, `sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.monotone_sinusoidalExcessFraction`, and
  `Papers.arxiv_2607_23688.fig2_benchmark_excessFraction_approx`.
- Section IV.A, lines 154–170: `Papers.arxiv_2607_23688.lemma1_printed_bounds_counterexample`,
  `Papers.arxiv_2607_23688.averageQFactor_bounds_of_modulationResistance_bounds`,
  `Papers.arxiv_2607_23688.averageQFactor_bounds_of_neg_lower_bound`.
- Section IV.B, lines 171–219:
  `Papers.arxiv_2607_23688.hasDerivAt_excessFunctional_variation`,
  `Papers.arxiv_2607_23688.hasDerivAt_excessFunctional_variation_deriv`,
  `Papers.arxiv_2607_23688.integral_mul_deriv_eq_neg_integral_deriv_mul`,
  `Papers.arxiv_2607_23688.firstVariation_eq_eulerLagrange_integral`,
  `Papers.arxiv_2607_23688.forall_eulerLagrangeCondition_of_firstVariation_eq_zero`,
  `Papers.arxiv_2607_23688.EulerLagrangeCondition`,
  `Papers.arxiv_2607_23688.eulerLagrange1D_modulationLagrangian_eq`,
  `Papers.arxiv_2607_23688.isActionStationary_iff_forall_eulerLagrangeCondition`,
  `Papers.arxiv_2607_23688.forall_eulerLagrangeCondition_of_isActionStationary`,
  `Papers.arxiv_2607_23688.lagrangianPartialH`,
  `Papers.arxiv_2607_23688.lagrangianPartialHDeriv`,
  `Papers.arxiv_2607_23688.lagrangianPartialHDerivTimeDeriv`,
  `Papers.arxiv_2607_23688.GoverningODE1`,
  `Papers.arxiv_2607_23688.InductiveModulationCondition`,
  `Papers.arxiv_2607_23688.eulerLagrangeCondition_iff_inductiveModulationCondition`,
  `Papers.arxiv_2607_23688.isActionStationary_iff_forall_inductiveModulationCondition`, and
  `Papers.arxiv_2607_23688.forall_inductiveModulationCondition_of_firstVariation_eq_zero`.

## Formalization Notes

- In Section III, Eq. (7) (`\label{eq:condition2}`, line 91 of arXiv:2607.23688v1), the integral
  of $\Delta Q(t) = \omega L_0 (1 + \cos(\omega_M t)) / R \ge 0$ over $[0, T_0]$ is substituted
  into the negative-excess threshold $\int_0^{T_0} \Delta Q(t)\, \mathrm{d}t \le
  -\alpha Q_{\mathrm{Chu}}$ while omitting the prefactor $\omega L_0 / R$, yielding
  $\omega_M T_0 + \sin(\omega_M T_0) \le -\omega_M \alpha Q_{\mathrm{Chu}}$. For positive physical
  parameters $\omega_M, \alpha, Q_{\mathrm{Chu}} > 0$ and $T_0 \ge 0$, the left-hand side is
  nonnegative whereas the right-hand side is strictly negative
  (`Papers.arxiv_2607_23688.not_satisfiesChuExcessCondition_sinusoidal_of_pos`). The positive
  excess relationship plotted in Fig. 2 corresponds to the positive
  right-hand side $\omega_M \alpha Q_{\mathrm{Chu}}$
  (`Papers.arxiv_2607_23688.sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.monotone_sinusoidalExcessFraction`,
  `Papers.arxiv_2607_23688.fig2_benchmark_excessFraction_approx`).
- In Section IV.A, Lemma 1 (`\label{lemma:Q-bound}`, lines 158–163 of arXiv:2607.23688v1),
  substituting the modulation resistance bounds $R_{\mathrm{lwr}} \le L_0 h'(t) \le
  R_{\mathrm{upp}}$ into the positive denominator $R_a + R_m + L_0 h'(t)$ of $Q(t, h)$ reverses
  the inequality direction upon taking reciprocals. The printed inequality places
  $R_a + R_m - R_{\mathrm{lwr}}$ in the lower bound and $R_a + R_m + R_{\mathrm{upp}}$ in the
  upper bound, both of which fail simultaneously on the single compatible parameter tuple
  $(R_{\mathrm{lwr}}, R_{\mathrm{upp}}) = (0, 2)$ where $1 / 2 < 5 / 8 = Q < 5 / 6$
  (`Papers.arxiv_2607_23688.lemma1_printed_bounds_counterexample`). The repaired bound places
  $R_a + R_m + R_{\mathrm{upp}}$ in the lower bound denominator and $R_a + R_m + R_{\mathrm{lwr}}$
  in the upper bound denominator
  (`Papers.arxiv_2607_23688.averageQFactor_bounds_of_modulationResistance_bounds`).
-/

public section

namespace Papers.arxiv_2607_23688

/-! ### Section III: Limitations of Sinusoidal Modulation -/

/-- Sinusoidal modulation waveform $h(t) = \cos(\omega_M t)$ at modulation angular frequency
$\omega_M$. -/
noncomputable def sinusoidalModulation (ω_M t : ℝ) : ℝ :=
  Real.cos (ω_M * t)

/-- Unfolding equation for `sinusoidalModulation`. -/
theorem sinusoidalModulation_def (ω_M t : ℝ) :
    sinusoidalModulation ω_M t = Real.cos (ω_M * t) := by
  rfl

@[simp, grind =]
theorem sinusoidalModulation_zero_time (ω_M : ℝ) :
    sinusoidalModulation ω_M 0 = 1 := by
  simp [sinusoidalModulation]

@[simp, grind =]
theorem sinusoidalModulation_zero_freq (t : ℝ) :
    sinusoidalModulation 0 t = 1 := by
  simp [sinusoidalModulation]

/-- Sinusoidally modulated inductance $L(t) = L_0 (1 + \cos(\omega_M t))$ with base inductance
$L_0$ and modulation angular frequency $\omega_M$. -/
noncomputable def sinusoidalInductance (L₀ ω_M t : ℝ) : ℝ :=
  L₀ * (1 + Real.cos (ω_M * t))

/-- Unfolding equation for `sinusoidalInductance`. -/
theorem sinusoidalInductance_def (L₀ ω_M t : ℝ) :
    sinusoidalInductance L₀ ω_M t = L₀ * (1 + Real.cos (ω_M * t)) := by
  rfl

@[simp, grind =]
theorem sinusoidalInductance_zero_base (ω_M t : ℝ) :
    sinusoidalInductance 0 ω_M t = 0 := by
  simp [sinusoidalInductance]

@[simp, grind =]
theorem sinusoidalInductance_zero_time (L₀ ω_M : ℝ) :
    sinusoidalInductance L₀ ω_M 0 = 2 * L₀ := by
  rw [sinusoidalInductance_def, mul_zero, Real.cos_zero]
  ring

@[simp, grind =]
theorem sinusoidalInductance_zero_freq (L₀ t : ℝ) :
    sinusoidalInductance L₀ 0 t = 2 * L₀ := by
  rw [sinusoidalInductance_def, zero_mul, Real.cos_zero]
  ring

/-- The sinusoidally modulated inductance $L_0 (1 + \cos(\omega_M t))$ is an instance of the
general modulated inductance $L_0 (1 + h(t))$ with $h(t) = \cos(\omega_M t)$. -/
theorem sinusoidalInductance_eq_modulatedInductance (L₀ ω_M t : ℝ) :
    sinusoidalInductance L₀ ω_M t = modulatedInductance L₀ (sinusoidalModulation ω_M) t := by
  rw [sinusoidalInductance_def, modulatedInductance_def, sinusoidalModulation_def]

/-- Instantaneous quality-factor contribution $\Delta Q(t) = (\omega L(t)) / R$ of a sinusoidally
modulated inductor $L(t) = L_0 (1 + \cos(\omega_M t))$ in series with resistance $R$. -/
noncomputable def sinusoidalQExcess (ω L₀ R ω_M t : ℝ) : ℝ :=
  (ω * sinusoidalInductance L₀ ω_M t) / R

/-- Unfolding equation for `sinusoidalQExcess`. -/
theorem sinusoidalQExcess_def (ω L₀ R ω_M t : ℝ) :
    sinusoidalQExcess ω L₀ R ω_M t = (ω * sinusoidalInductance L₀ ω_M t) / R := by
  rfl

/-- Instantaneous quality factor $Q(t) = Q_{\mathrm{Chu}} + (\omega L(t)) / R$ of a Chu antenna
circuit coupled to a sinusoidally modulated inductor. -/
noncomputable def sinusoidalInstantaneousQ (Q_Chu ω L₀ R ω_M t : ℝ) : ℝ :=
  Q_Chu + sinusoidalQExcess ω L₀ R ω_M t

/-- Unfolding equation for `sinusoidalInstantaneousQ`. -/
theorem sinusoidalInstantaneousQ_def (Q_Chu ω L₀ R ω_M t : ℝ) :
    sinusoidalInstantaneousQ Q_Chu ω L₀ R ω_M t = Q_Chu + sinusoidalQExcess ω L₀ R ω_M t := by
  rfl

/-- The quality-factor excess $Q(t) - Q_{\mathrm{Chu}}$ of `sinusoidalInstantaneousQ` equals
`sinusoidalQExcess`. -/
@[simp, grind =]
theorem instantaneousQExcess_sinusoidalInstantaneousQ (Q_Chu ω L₀ R ω_M t : ℝ) :
    instantaneousQExcess (sinusoidalInstantaneousQ Q_Chu ω L₀ R ω_M) Q_Chu t =
      sinusoidalQExcess ω L₀ R ω_M t := by
  rw [instantaneousQExcess_def, sinusoidalInstantaneousQ_def, add_sub_cancel_left]

/-- Antiderivative step: the function $t \mapsto (\omega_M t + \sin(\omega_M t)) / \omega_M$ has
derivative $1 + \cos(\omega_M t)$ at every $t$ when $\omega_M \ne 0$. -/
private theorem hasDerivAt_one_add_cos_primitive {ω_M : ℝ} (hω : ω_M ≠ 0) (t : ℝ) :
    HasDerivAt (fun s ↦ (ω_M * s + Real.sin (ω_M * s)) / ω_M)
      (1 + Real.cos (ω_M * t)) t := by
  have h1 : HasDerivAt (fun s ↦ ω_M * s) ω_M t := by
    simpa using (hasDerivAt_id t).const_mul ω_M
  have h2 : HasDerivAt (fun s ↦ Real.sin (ω_M * s)) (Real.cos (ω_M * t) * ω_M) t :=
    Real.hasDerivAt_sin (ω_M * t) |>.comp t h1
  convert (h1.add h2).div_const ω_M using 1
  rw [add_div, div_self hω, mul_div_cancel_right₀ _ hω]

/-- For nonzero modulation frequency $\omega_M \ne 0$, the interval integral of
$1 + \cos(\omega_M t)$ over $[0, T_0]$ equals $(\omega_M T_0 + \sin(\omega_M T_0)) / \omega_M$. -/
theorem integral_one_add_cos {ω_M T₀ : ℝ} (hω : ω_M ≠ 0) :
    (∫ t in (0 : ℝ)..T₀, (1 + Real.cos (ω_M * t))) =
      (ω_M * T₀ + Real.sin (ω_M * T₀)) / ω_M := by
  have hint : IntervalIntegrable (fun t ↦ 1 + Real.cos (ω_M * t))
      MeasureTheory.volume 0 T₀ := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun s ↦ (ω_M * s + Real.sin (ω_M * s)) / ω_M)
    (f' := fun t ↦ 1 + Real.cos (ω_M * t))
    (fun t _ ↦ hasDerivAt_one_add_cos_primitive hω t) hint
  rw [hFTC, mul_zero, Real.sin_zero, add_zero, zero_div, sub_zero]

/-- For nonzero modulation frequency $\omega_M \ne 0$, the time integral of the sinusoidal
quality-factor contribution $\Delta Q(t) = \omega L_0 (1 + \cos(\omega_M t)) / R$ over $[0, T_0]$
equals $\omega L_0 (\omega_M T_0 + \sin(\omega_M T_0)) / (R \omega_M)$. -/
theorem integral_sinusoidalQExcess (ω L₀ R : ℝ) {ω_M T₀ : ℝ} (hω : ω_M ≠ 0) :
    (∫ t in (0 : ℝ)..T₀, sinusoidalQExcess ω L₀ R ω_M t) =
      (ω * L₀ * (ω_M * T₀ + Real.sin (ω_M * T₀))) / (R * ω_M) := by
  have hfun : (fun t ↦ sinusoidalQExcess ω L₀ R ω_M t) =
      fun t ↦ ((ω * L₀) / R) * (1 + Real.cos (ω_M * t)) := by
    ext t
    rw [sinusoidalQExcess_def, sinusoidalInductance_def]
    ring
  rw [hfun, intervalIntegral.integral_const_mul, integral_one_add_cos hω]
  ring

/-- For positive modulation frequency $\omega_M > 0$, the sinusoidal quality-factor excess
$\Delta Q(t) = \omega L_0 (1 + \cos(\omega_M t)) / R$ satisfies the Chu-excess integral condition
$\int_0^{T_0} \Delta Q(t)\, \mathrm{d}t \le -\alpha Q_{\mathrm{Chu}}$ if and only if
$(\omega L_0 / R) (\omega_M T_0 + \sin(\omega_M T_0)) \le -\omega_M \alpha Q_{\mathrm{Chu}}$. -/
theorem satisfiesChuExcessCondition_sinusoidal_iff (ω L₀ R T₀ α Q_Chu : ℝ)
    {ω_M : ℝ} (hω : 0 < ω_M) :
    SatisfiesChuExcessCondition (sinusoidalQExcess ω L₀ R ω_M) T₀ α Q_Chu ↔
      ((ω * L₀) / R) * (ω_M * T₀ + Real.sin (ω_M * T₀)) ≤ -ω_M * α * Q_Chu := by
  rw [satisfiesChuExcessCondition_iff, integral_sinusoidalQExcess ω L₀ R hω.ne']
  have hrewrite : (ω * L₀ * (ω_M * T₀ + Real.sin (ω_M * T₀))) / (R * ω_M) =
      (((ω * L₀) / R) * (ω_M * T₀ + Real.sin (ω_M * T₀))) / ω_M := by
    ring
  rw [hrewrite, div_le_iff₀ hω]
  constructor <;> intro h <;> linarith

/-- Under unit normalized inductance ratio $(\omega L_0) / R = 1$ and $\omega_M > 0$, the
sinusoidal Chu-excess condition reduces to the printed inequality
$\omega_M T_0 + \sin(\omega_M T_0) \le -\omega_M \alpha Q_{\mathrm{Chu}}$. -/
theorem satisfiesChuExcessCondition_sinusoidal_unit_iff {ω L₀ R ω_M : ℝ}
    (T₀ α Q_Chu : ℝ) (hunit : (ω * L₀) / R = 1) (hω : 0 < ω_M) :
    SatisfiesChuExcessCondition (sinusoidalQExcess ω L₀ R ω_M) T₀ α Q_Chu ↔
      ω_M * T₀ + Real.sin (ω_M * T₀) ≤ -ω_M * α * Q_Chu := by
  rw [satisfiesChuExcessCondition_sinusoidal_iff ω L₀ R T₀ α Q_Chu hω, hunit, one_mul]

/-- The function $x \mapsto x + \sin x$ is monotone nondecreasing on $\mathbb{R}$ because its
derivative $1 + \cos x$ is everywhere nonnegative. -/
private theorem monotone_add_sin : Monotone (fun x : ℝ ↦ x + Real.sin x) := by
  apply monotone_of_deriv_nonneg
  · fun_prop
  · intro x
    have hderiv : HasDerivAt (fun s : ℝ ↦ s + Real.sin s) (1 + Real.cos x) x :=
      (hasDerivAt_id x).add (Real.hasDerivAt_sin x)
    rw [hderiv.deriv]
    linarith [Real.neg_one_le_cos x]

/-- For every nonnegative real number $x \ge 0$, the sum $x + \sin x$ is nonnegative. -/
theorem nonneg_add_sin {x : ℝ} (hx : 0 ≤ x) : 0 ≤ x + Real.sin x := by
  have h0 : (0 : ℝ) + Real.sin 0 ≤ x + Real.sin x := monotone_add_sin hx
  simpa using h0

/-- For positive physical parameters $\omega, L_0, R, \omega_M, \alpha, Q_{\mathrm{Chu}} > 0$ and
nonnegative modulation period $T_0 \ge 0$, the sinusoidal quality-factor contribution
$\Delta Q(t) = \omega L_0 (1 + \cos(\omega_M t)) / R$ is nonnegative, so neither the negative-sign
Chu-excess inequality $\int_0^{T_0} \Delta Q(t)\, \mathrm{d}t \le -\alpha Q_{\mathrm{Chu}}$ nor
the printed inequality $\omega_M T_0 + \sin(\omega_M T_0) \le -\omega_M \alpha Q_{\mathrm{Chu}}$
holds. -/
theorem not_satisfiesChuExcessCondition_sinusoidal_of_pos
    {ω L₀ R ω_M T₀ α Q_Chu : ℝ}
    (hω : 0 < ω) (hL₀ : 0 < L₀) (hR : 0 < R) (hω_M : 0 < ω_M)
    (hT₀ : 0 ≤ T₀) (hα : 0 < α) (hQ : 0 < Q_Chu) :
    ¬ SatisfiesChuExcessCondition (sinusoidalQExcess ω L₀ R ω_M) T₀ α Q_Chu ∧
      ¬ (ω_M * T₀ + Real.sin (ω_M * T₀) ≤ -ω_M * α * Q_Chu) := by
  have harg : 0 ≤ ω_M * T₀ := mul_nonneg hω_M.le hT₀
  have hlhs : 0 ≤ ω_M * T₀ + Real.sin (ω_M * T₀) := nonneg_add_sin harg
  have hrhs : -ω_M * α * Q_Chu < 0 := by
    have hpos : 0 < ω_M * α * Q_Chu := mul_pos (mul_pos hω_M hα) hQ
    linarith
  have hscale : 0 < (ω * L₀) / R := div_pos (mul_pos hω hL₀) hR
  constructor
  · rw [satisfiesChuExcessCondition_sinusoidal_iff ω L₀ R T₀ α Q_Chu hω_M]
    have hmul : 0 ≤ ((ω * L₀) / R) * (ω_M * T₀ + Real.sin (ω_M * T₀)) :=
      mul_nonneg hscale.le hlhs
    linarith
  · linarith

/-- Normalized positive quality-factor excess fraction
$\alpha(T_0) = (\omega_M T_0 + \sin(\omega_M T_0)) / (\omega_M Q_{\mathrm{Chu}})$ achieved by
sinusoidal inductance modulation over $[0, T_0]$. -/
noncomputable def sinusoidalExcessFraction (ω_M Q_Chu T₀ : ℝ) : ℝ :=
  (ω_M * T₀ + Real.sin (ω_M * T₀)) / (ω_M * Q_Chu)

/-- Unfolding equation for `sinusoidalExcessFraction`. -/
theorem sinusoidalExcessFraction_def (ω_M Q_Chu T₀ : ℝ) :
    sinusoidalExcessFraction ω_M Q_Chu T₀ =
      (ω_M * T₀ + Real.sin (ω_M * T₀)) / (ω_M * Q_Chu) := by
  rfl

/-- General scaled positive quality-factor excess fraction
$((\omega L_0) / R) (\omega_M T_0 + \sin(\omega_M T_0)) / (\omega_M Q_{\mathrm{Chu}})$ equal to
$\frac{1}{Q_{\mathrm{Chu}}} \int_0^{T_0} \Delta Q(t)\, \mathrm{d}t$ for sinusoidal modulation. -/
noncomputable def scaledSinusoidalExcessFraction (ω L₀ R ω_M Q_Chu T₀ : ℝ) : ℝ :=
  ((ω * L₀) / R) * sinusoidalExcessFraction ω_M Q_Chu T₀

/-- Unfolding equation for `scaledSinusoidalExcessFraction`. -/
theorem scaledSinusoidalExcessFraction_def (ω L₀ R ω_M Q_Chu T₀ : ℝ) :
    scaledSinusoidalExcessFraction ω L₀ R ω_M Q_Chu T₀ =
      ((ω * L₀) / R) * sinusoidalExcessFraction ω_M Q_Chu T₀ := by
  rfl

/-- For $\omega_M \ne 0$, the scaled sinusoidal excess fraction equals the integrated
quality-factor contribution $\int_0^{T_0} \Delta Q(t)\, \mathrm{d}t$ divided by
$Q_{\mathrm{Chu}}$. -/
theorem scaledSinusoidalExcessFraction_eq_integral_div (ω L₀ R Q_Chu T₀ : ℝ)
    {ω_M : ℝ} (hω : ω_M ≠ 0) :
    scaledSinusoidalExcessFraction ω L₀ R ω_M Q_Chu T₀ =
      (∫ t in (0 : ℝ)..T₀, sinusoidalQExcess ω L₀ R ω_M t) / Q_Chu := by
  rw [scaledSinusoidalExcessFraction_def, sinusoidalExcessFraction_def,
    integral_sinusoidalQExcess ω L₀ R hω]
  ring

/-- For positive modulation frequency $\omega_M > 0$ and Chu reference $Q_{\mathrm{Chu}} > 0$, an
excess fraction $\alpha$ is bounded by `sinusoidalExcessFraction ω_M Q_Chu T₀` if and only if
$\omega_M \alpha Q_{\mathrm{Chu}} \le \omega_M T_0 + \sin(\omega_M T_0)$. -/
theorem le_sinusoidalExcessFraction_iff {ω_M Q_Chu : ℝ} (T₀ α : ℝ)
    (hω_M : 0 < ω_M) (hQ : 0 < Q_Chu) :
    α ≤ sinusoidalExcessFraction ω_M Q_Chu T₀ ↔
      ω_M * α * Q_Chu ≤ ω_M * T₀ + Real.sin (ω_M * T₀) := by
  rw [sinusoidalExcessFraction_def, le_div_iff₀ (mul_pos hω_M hQ)]
  constructor <;> intro h <;> linarith

/-- For $\omega_M \ne 0$, the derivative of `sinusoidalExcessFraction ω_M Q_Chu` with respect to
the modulation period $T_0$ is $(1 + \cos(\omega_M T_0)) / Q_{\mathrm{Chu}}$. -/
theorem hasDerivAt_sinusoidalExcessFraction {ω_M : ℝ} (Q_Chu T₀ : ℝ) (hω : ω_M ≠ 0) :
    HasDerivAt (sinusoidalExcessFraction ω_M Q_Chu)
      ((1 + Real.cos (ω_M * T₀)) / Q_Chu) T₀ := by
  have hfun : sinusoidalExcessFraction ω_M Q_Chu =
      fun s ↦ ((ω_M * s + Real.sin (ω_M * s)) / ω_M) / Q_Chu := by
    ext s
    rw [sinusoidalExcessFraction_def, div_div]
  rw [hfun]
  exact (hasDerivAt_one_add_cos_primitive hω T₀).div_const Q_Chu

/-- For positive modulation frequency $\omega_M > 0$ and positive Chu quality factor
$Q_{\mathrm{Chu}} > 0$, the achievable sinusoidal excess fraction
`sinusoidalExcessFraction ω_M Q_Chu` is monotone nondecreasing in the modulation duration $T_0$.
-/
theorem monotone_sinusoidalExcessFraction {ω_M Q_Chu : ℝ}
    (hω : 0 < ω_M) (hQ : 0 < Q_Chu) :
    Monotone (sinusoidalExcessFraction ω_M Q_Chu) := by
  apply monotone_of_deriv_nonneg
  · intro T₀
    exact (hasDerivAt_sinusoidalExcessFraction Q_Chu T₀ hω.ne').differentiableAt
  · intro T₀
    rw [(hasDerivAt_sinusoidalExcessFraction Q_Chu T₀ hω.ne').deriv]
    have hcos : 0 ≤ 1 + Real.cos (ω_M * T₀) := by
      linarith [Real.neg_one_le_cos (ω_M * T₀)]
    exact div_nonneg hcos hQ.le

/-- Quantitative benchmark for Fig. 2: at frequency
$f = 1\,\mathrm{GHz}$ ($\omega_M = 2\pi \cdot 10^9$), sphere electrical size $k\rho = \pi / 5$
($\rho = \lambda / 10$), Chu quality factor $Q_{\mathrm{Chu}} = (k\rho)^{-3} + (k\rho)^{-1}$, and
modulation period $T_0 = 1\,\mathrm{s}$, the sinusoidal excess fraction $\alpha(1)$ lies in
$(0.177, 0.179)$. -/
theorem fig2_benchmark_excessFraction_approx :
    let ω_M : ℝ := 2 * Real.pi * 10 ^ 9
    let kρ : ℝ := Real.pi / 5
    let Q_Chu : ℝ := (kρ ^ 3)⁻¹ + kρ⁻¹
    0.177 < sinusoidalExcessFraction ω_M Q_Chu 1 ∧
      sinusoidalExcessFraction ω_M Q_Chu 1 < 0.179 := by
  intro ω_M kρ Q_Chu
  have hω_pos : 0 < ω_M := by positivity [Real.pi_pos]
  have hsin : Real.sin (ω_M * 1) = 0 := by
    have harg : ω_M * 1 = (((2 * 10 ^ 9 : ℕ) : ℝ) * Real.pi) := by
      simp only [ω_M]; push_cast; ring
    rw [harg]; exact Real.sin_nat_mul_pi (2 * 10 ^ 9)
  have hval : sinusoidalExcessFraction ω_M Q_Chu 1 = 1 / Q_Chu := by
    rw [sinusoidalExcessFraction_def, hsin, add_zero, mul_one, ← div_div, div_self hω_pos.ne']
  have hkρ_lwr : (3.1415 : ℝ) / 5 < kρ := by dsimp only [kρ]; linarith [Real.pi_gt_d4]
  have hkρ_upp : kρ < (3.1416 : ℝ) / 5 := by dsimp only [kρ]; linarith [Real.pi_lt_d4]
  have hkρ_pos : 0 < kρ := by linarith
  have hQ_pos : 0 < Q_Chu := by positivity
  have hpow_lwr : ((3.1415 : ℝ) / 5) ^ 3 < kρ ^ 3 :=
    pow_lt_pow_left₀ hkρ_lwr (by norm_num) (by norm_num)
  have hpow_upp : kρ ^ 3 < ((3.1416 : ℝ) / 5) ^ 3 :=
    pow_lt_pow_left₀ hkρ_upp hkρ_pos.le (by norm_num)
  have hQ_upp : Q_Chu < (((3.1415 : ℝ) / 5) ^ 3)⁻¹ + ((3.1415 : ℝ) / 5)⁻¹ :=
    add_lt_add (inv_strictAnti₀ (by norm_num) hpow_lwr) (inv_strictAnti₀ (by norm_num) hkρ_lwr)
  have hQ_lwr : (((3.1416 : ℝ) / 5) ^ 3)⁻¹ + ((3.1416 : ℝ) / 5)⁻¹ < Q_Chu :=
    add_lt_add (inv_strictAnti₀ (pow_pos hkρ_pos 3) hpow_upp) (inv_strictAnti₀ hkρ_pos hkρ_upp)
  rw [hval, one_div]
  exact ⟨lt_trans (by norm_num) (inv_strictAnti₀ hQ_pos hQ_upp),
    lt_trans (inv_strictAnti₀ (by norm_num) hQ_lwr) (by norm_num)⟩

/-! ### Section IV.A: Performance Bounds for Lipschitz Modulation -/

/-- Concrete physical counterexample to the printed inequality direction for the average quality
factor: on the single compatible parameter tuple $\omega = 1$, $L_a = 1$, $L_0 = 1$, $R_a = 2$,
$R_m = 1$, $T_0 = 1$, $R_{\mathrm{lwr}} = 0$, $R_{\mathrm{upp}} = 2$, and linear Lipschitz
modulation $h(t) = t$ (`LipschitzWith 1 h`, $L(t) \ge 0$ on $[0, 1]$,
$P_{\mathrm{total}}(t) \ge 0$, and $0 \le L_0 h'(t) = 1 \le 2$), we have $h_0 = 1 / 2$ and true
average quality factor $Q = 5 / 8$. Thus $1 / 2 < 5 / 8 = Q < 5 / 6$, refuting simultaneously both
the printed upper bound $\omega (L_a + L_0 (1 + h_0)) / (R_a + R_m + R_{\mathrm{upp}}) = 1 / 2$
and the printed lower bound
$\omega (L_a + L_0 (1 + h_0)) / (R_a + R_m - R_{\mathrm{lwr}}) = 5 / 6$. -/
theorem lemma1_printed_bounds_counterexample :
    let h : ℝ → ℝ := fun t ↦ t
    LipschitzWith 1 h ∧
      (∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ modulatedInductance 1 h t) ∧
      (∀ (I : ℝ → ℝ) (t : ℝ), 0 ≤ totalPower 2 1 1 I h t) ∧
      (∀ t : ℝ, (0 : ℝ) ≤ 1 * deriv h t ∧ 1 * deriv h t ≤ 2) ∧
      averageModulation h 1 = 1 / 2 ∧
      averageQFactor 1 1 1 2 1 h 1 = 5 / 8 ∧
      (1 * (1 + 1 * (1 + averageModulation h 1))) / (2 + 1 + (2 : ℝ)) <
        averageQFactor 1 1 1 2 1 h 1 ∧
      averageQFactor 1 1 1 2 1 h 1 <
        (1 * (1 + 1 * (1 + averageModulation h 1))) / (2 + 1 - (0 : ℝ)) := by
  intro h
  have hLip : LipschitzWith 1 h := LipschitzWith.id
  have hL_nonneg : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ modulatedInductance 1 h t := fun t ht ↦ by
    rw [modulatedInductance_def]; linarith [ht.1]
  have hderiv : ∀ t : ℝ, deriv h t = 1 := fun t ↦ deriv_id t
  have hP_nonneg : ∀ (I : ℝ → ℝ) (t : ℝ), 0 ≤ totalPower 2 1 1 I h t := fun I t ↦ by
    have hdiff : DifferentiableAt ℝ h t := differentiableAt_id
    rw [totalPower_eq 2 1 1 I hdiff, hderiv t]; positivity
  have hbounds : ∀ t : ℝ, (0 : ℝ) ≤ 1 * deriv h t ∧ 1 * deriv h t ≤ 2 := fun t ↦ by
    rw [hderiv t]; norm_num
  have hint_id : (∫ t in (0 : ℝ)..1, h t) = 1 / 2 := by
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (f := fun t : ℝ ↦ t ^ 2 / 2)
      (f' := h) (fun t _ ↦ by convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring)
      (Continuous.intervalIntegrable continuous_id 0 1)
    rw [hFTC]; norm_num
  have havg_h : averageModulation h 1 = 1 / 2 := by
    rw [averageModulation_def, hint_id]; norm_num
  have hQ_eq : (fun t ↦ modulatedQFactor 1 1 1 2 1 h t) = fun t ↦ (2 + t) / 4 := by
    ext t; rw [modulatedQFactor_eq, hderiv t]; ring
  have hint_Q : (∫ t in (0 : ℝ)..1, modulatedQFactor 1 1 1 2 1 h t) = 5 / 8 := by
    rw [hQ_eq]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := (0 : ℝ)) (b := (1 : ℝ))
      (f := fun t : ℝ ↦ (2 * t + t ^ 2 / 2) / 4) (f' := fun t : ℝ ↦ (2 + t) / 4)
      (fun t _ ↦ by
        have h1 : HasDerivAt (fun s : ℝ ↦ 2 * s) 2 t := by
          simpa using (hasDerivAt_id t).const_mul (2 : ℝ)
        have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) t t := by
          convert (hasDerivAt_pow 2 t).div_const (2 : ℝ) using 1; ring
        exact (h1.add h2).div_const 4)
      (Continuous.intervalIntegrable (by fun_prop) 0 1)
    rw [hFTC]; norm_num
  have havg_Q : averageQFactor 1 1 1 2 1 h 1 = 5 / 8 := by
    rw [averageQFactor_def, hint_Q]; norm_num
  exact ⟨hLip, hL_nonneg, hP_nonneg, hbounds, havg_h, havg_Q,
    by rw [havg_h, havg_Q]; norm_num, by rw [havg_h, havg_Q]; norm_num⟩

/-- Helper lemma: the time average of the affine function
$t \mapsto \omega (L_a + L_0 (1 + h(t))) / D$ over $[0, T_0]$ equals
$\omega (L_a + L_0 (1 + h_0)) / D$ for $h_0 = \frac{1}{T_0} \int_0^{T_0} h(t)\, \mathrm{d}t$. -/
private theorem average_modulationNumerator_div (ω L_a L₀ D : ℝ) {h : ℝ → ℝ} {T₀ : ℝ}
    (hT₀ : T₀ ≠ 0) (hh : IntervalIntegrable h MeasureTheory.volume 0 T₀) :
    (1 / T₀) * (∫ t in (0 : ℝ)..T₀, (ω * (L_a + L₀ * (1 + h t))) / D) =
      (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / D := by
  have hdecomp : (fun t ↦ (ω * (L_a + L₀ * (1 + h t))) / D) =
      fun t ↦ (ω * (L_a + L₀) / D) + ((ω * L₀) / D) * h t := by
    ext t; ring
  have hint1 : IntervalIntegrable (fun _ : ℝ ↦ ω * (L_a + L₀) / D)
      MeasureTheory.volume 0 T₀ := intervalIntegrable_const
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ ((ω * L₀) / D) * h t)
      MeasureTheory.volume 0 T₀ := hh.const_mul ((ω * L₀) / D)
  rw [hdecomp, intervalIntegral.integral_add hint1 hint2,
    intervalIntegral.integral_const, intervalIntegral.integral_const_mul,
    averageModulation_def, sub_zero, smul_eq_mul]
  have hT : T₀ * (1 / T₀) = 1 := mul_one_div_cancel hT₀
  calc
    (1 / T₀) * (T₀ * (ω * (L_a + L₀) / D) + (ω * L₀ / D) * ∫ t in (0 : ℝ)..T₀, h t)
      = (T₀ * (1 / T₀)) * (ω * (L_a + L₀) / D) +
          (ω * L₀ / D) * ((1 / T₀) * ∫ t in (0 : ℝ)..T₀, h t) := by ring
    _ = 1 * (ω * (L_a + L₀) / D) +
          (ω * L₀ / D) * ((1 / T₀) * ∫ t in (0 : ℝ)..T₀, h t) := by rw [hT]
    _ = (ω * (L_a + L₀ * (1 + (1 / T₀) * ∫ t in (0 : ℝ)..T₀, h t))) / D := by ring

/-- Helper lemma: if $h$ is interval-integrable on $[0, T_0]$, then the affine expression
$t \mapsto \omega (L_a + L_0 (1 + h(t))) / D$ is interval-integrable on $[0, T_0]$. -/
private theorem intervalIntegrable_modulationNumerator_div (ω L_a L₀ D : ℝ)
    {h : ℝ → ℝ} {T₀ : ℝ} (hh : IntervalIntegrable h MeasureTheory.volume 0 T₀) :
    IntervalIntegrable (fun t ↦ (ω * (L_a + L₀ * (1 + h t))) / D)
      MeasureTheory.volume 0 T₀ := by
  have hdecomp : (fun t ↦ (ω * (L_a + L₀ * (1 + h t))) / D) =
      fun t ↦ (ω * (L_a + L₀) / D) + ((ω * L₀) / D) * h t := by
    ext t; ring
  rw [hdecomp]
  exact intervalIntegrable_const.add (hh.const_mul ((ω * L₀) / D))

/-- Repaired bounds on the time-averaged quality factor $Q$ for a Lipschitz modulation waveform
$h$ under bounded modulation resistance $R_{\mathrm{lwr}} \le L_0 h'(t) \le R_{\mathrm{upp}}$ at
points of differentiability and positive instantaneous power denominator
$R_a + R_m + R_{\mathrm{lwr}} > 0$ on $[0, T_0]$:
$$0 \le \frac{\omega (L_a + L_0 (1 + h_0))}{R_a + R_m + R_{\mathrm{upp}}} \le Q \le
  \frac{\omega (L_a + L_0 (1 + h_0))}{R_a + R_m + R_{\mathrm{lwr}}},$$
where $h_0 = \frac{1}{T_0} \int_0^{T_0} h(t)\, \mathrm{d}t$. -/
theorem averageQFactor_bounds_of_modulationResistance_bounds
    {ω L_a L₀ R_a R_m R_lwr R_upp T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hω : 0 ≤ ω)
    {K : NNReal} (hLip : LipschitzWith K h)
    (hD_pos : 0 < R_a + R_m + R_lwr)
    (hnum_nonneg : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ L_a + L₀ * (1 + h t))
    (hlwr : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t → R_lwr ≤ L₀ * deriv h t)
    (hupp : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t → L₀ * deriv h t ≤ R_upp) :
    0 ≤ (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_upp) ∧
      (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_upp) ≤
        averageQFactor ω L_a L₀ R_a R_m h T₀ ∧
      averageQFactor ω L_a L₀ R_a R_m h T₀ ≤
        (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_lwr) := by
  have hh_int : IntervalIntegrable h MeasureTheory.volume 0 T₀ :=
    hLip.continuous.intervalIntegrable 0 T₀
  have hdiff_ae : ∀ᵐ t ∂MeasureTheory.volume, DifferentiableAt ℝ h t :=
    hLip.ae_differentiableAt
  have hμ_ne : MeasureTheory.Measure.restrict MeasureTheory.volume (Set.Ioo (0 : ℝ) T₀) ≠ 0 := by
    rw [ne_eq, MeasureTheory.Measure.restrict_eq_zero, Real.volume_Ioo, sub_zero,
      ENNReal.ofReal_eq_zero, not_le]
    exact hT₀
  have : (MeasureTheory.ae (MeasureTheory.volume.restrict (Set.Ioo (0 : ℝ) T₀))).NeBot :=
    MeasureTheory.ae_neBot.2 hμ_ne
  obtain ⟨t₀, ht₀_mem, ht₀_diff⟩ : ∃ t₀ ∈ Set.Ioo 0 T₀, DifferentiableAt ℝ h t₀ :=
    ((MeasureTheory.ae_restrict_mem measurableSet_Ioo).and
      (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hdiff_ae)).exists
  have hD_upp_pos : 0 < R_a + R_m + R_upp := by
    have := hlwr t₀ (Set.Ioo_subset_Icc_self ht₀_mem) ht₀_diff
    have := hupp t₀ (Set.Ioo_subset_Icc_self ht₀_mem) ht₀_diff
    linarith
  have hint_upp := intervalIntegrable_modulationNumerator_div ω L_a L₀
    (R_a + R_m + R_upp) hh_int
  have hint_lwr := intervalIntegrable_modulationNumerator_div ω L_a L₀
    (R_a + R_m + R_lwr) hh_int
  have hQ_meas : Measurable (modulatedQFactor ω L_a L₀ R_a R_m h) := by
    have hfun : modulatedQFactor ω L_a L₀ R_a R_m h =
        fun t ↦ (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m + L₀ * deriv h t) := by
      ext t; exact modulatedQFactor_eq ω L_a L₀ R_a R_m h t
    rw [hfun]
    exact (measurable_const.mul (measurable_const.add (measurable_const.mul
      (measurable_const.add hLip.continuous.measurable)))).div
      (measurable_const.add (measurable_const.mul (measurable_deriv h)))
  have hQ_int : IntervalIntegrable (modulatedQFactor ω L_a L₀ R_a R_m h)
      MeasureTheory.volume 0 T₀ := by
    refine hint_lwr.mono_fun' hQ_meas.aestronglyMeasurable ?_
    have hae : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.uIoc 0 T₀)),
        t ∈ Set.uIoc 0 T₀ ∧ DifferentiableAt ℝ h t :=
      (MeasureTheory.ae_restrict_mem measurableSet_uIoc).and
        (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hdiff_ae)
    filter_upwards [hae] with t ⟨ht_ioc, ht_diff⟩
    rw [Set.uIoc_of_le hT₀.le] at ht_ioc
    have ht_icc : t ∈ Set.Icc 0 T₀ := Set.Ioc_subset_Icc_self ht_ioc
    rw [modulatedQFactor_eq]
    have hN : 0 ≤ ω * (L_a + L₀ * (1 + h t)) := mul_nonneg hω (hnum_nonneg t ht_icc)
    have hDt_ge : R_a + R_m + R_lwr ≤ R_a + R_m + L₀ * deriv h t := by
      have := hlwr t ht_icc ht_diff
      linarith
    have hDt_pos : 0 < R_a + R_m + L₀ * deriv h t := lt_of_lt_of_le hD_pos hDt_ge
    have hQ_nonneg : 0 ≤ (ω * (L_a + L₀ * (1 + h t))) / (R_a + R_m + L₀ * deriv h t) :=
      div_nonneg hN hDt_pos.le
    rw [Real.norm_eq_abs, abs_of_nonneg hQ_nonneg]
    exact div_le_div_of_nonneg_left hN hD_pos hDt_ge
  have havg_upp := average_modulationNumerator_div ω L_a L₀ (R_a + R_m + R_upp) hT₀.ne' hh_int
  have havg_lwr := average_modulationNumerator_div ω L_a L₀ (R_a + R_m + R_lwr) hT₀.ne' hh_int
  have h_nonneg : 0 ≤ (ω * (L_a + L₀ * (1 + averageModulation h T₀))) /
      (R_a + R_m + R_upp) := by
    rw [← havg_upp]
    exact mul_nonneg (one_div_nonneg.mpr hT₀.le) (intervalIntegral.integral_nonneg hT₀.le
      fun t ht ↦ div_nonneg (mul_nonneg hω (hnum_nonneg t ht)) hD_upp_pos.le)
  have hae_icc : ∀ᵐ t ∂(MeasureTheory.volume.restrict (Set.Icc 0 T₀)),
      t ∈ Set.Icc 0 T₀ ∧ DifferentiableAt ℝ h t :=
    (MeasureTheory.ae_restrict_mem measurableSet_Icc).and
      (MeasureTheory.ae_mono MeasureTheory.Measure.restrict_le_self hdiff_ae)
  have h_le_Q : (ω * (L_a + L₀ * (1 + averageModulation h T₀))) /
      (R_a + R_m + R_upp) ≤ averageQFactor ω L_a L₀ R_a R_m h T₀ := by
    rw [← havg_upp, averageQFactor_def]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict hT₀.le
      hint_upp hQ_int ?_) (one_div_nonneg.mpr hT₀.le)
    filter_upwards [hae_icc] with t ⟨ht, ht_diff⟩
    rw [modulatedQFactor_eq]
    have hDt_pos : 0 < R_a + R_m + L₀ * deriv h t := by have := hlwr t ht ht_diff; linarith
    have hDt_le : R_a + R_m + L₀ * deriv h t ≤ R_a + R_m + R_upp := by
      have := hupp t ht ht_diff; linarith
    exact div_le_div_of_nonneg_left (mul_nonneg hω (hnum_nonneg t ht)) hDt_pos hDt_le
  have h_Q_le : averageQFactor ω L_a L₀ R_a R_m h T₀ ≤
      (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_lwr) := by
    rw [← havg_lwr, averageQFactor_def]
    refine mul_le_mul_of_nonneg_left (intervalIntegral.integral_mono_ae_restrict hT₀.le
      hQ_int hint_lwr ?_) (one_div_nonneg.mpr hT₀.le)
    filter_upwards [hae_icc] with t ⟨ht, ht_diff⟩
    rw [modulatedQFactor_eq]
    have hDt_ge : R_a + R_m + R_lwr ≤ R_a + R_m + L₀ * deriv h t := by
      have := hlwr t ht ht_diff; linarith
    exact div_le_div_of_nonneg_left (mul_nonneg hω (hnum_nonneg t ht)) hD_pos hDt_ge
  exact ⟨h_nonneg, h_le_Q, h_Q_le⟩

/-- Symmetric-sign variant of the average quality-factor bounds for a Lipschitz modulation
waveform $h$ when $-R_{\mathrm{lwr}} \le L_0 h'(t) \le R_{\mathrm{upp}}$ at points of
differentiability with $R_a + R_m - R_{\mathrm{lwr}} > 0$:
$$0 \le \frac{\omega (L_a + L_0 (1 + h_0))}{R_a + R_m + R_{\mathrm{upp}}} \le Q \le
  \frac{\omega (L_a + L_0 (1 + h_0))}{R_a + R_m - R_{\mathrm{lwr}}}.$$ -/
theorem averageQFactor_bounds_of_neg_lower_bound
    {ω L_a L₀ R_a R_m R_lwr R_upp T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hω : 0 ≤ ω)
    {K : NNReal} (hLip : LipschitzWith K h)
    (hD_pos : 0 < R_a + R_m - R_lwr)
    (hnum_nonneg : ∀ t ∈ Set.Icc 0 T₀, 0 ≤ L_a + L₀ * (1 + h t))
    (hlwr : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t → -R_lwr ≤ L₀ * deriv h t)
    (hupp : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t → L₀ * deriv h t ≤ R_upp) :
    0 ≤ (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_upp) ∧
      (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m + R_upp) ≤
        averageQFactor ω L_a L₀ R_a R_m h T₀ ∧
      averageQFactor ω L_a L₀ R_a R_m h T₀ ≤
        (ω * (L_a + L₀ * (1 + averageModulation h T₀))) / (R_a + R_m - R_lwr) := by
  have hD' : 0 < R_a + R_m + -R_lwr := by linarith
  simpa [sub_eq_add_neg] using
    averageQFactor_bounds_of_modulationResistance_bounds hT₀ hω hLip
      hD' hnum_nonneg hlwr hupp

/-! ### Section IV.B: Variational Optimization and Governing Nonlinear ODE -/

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial h} = \frac{\omega L_0}{D(h')}$ of
the modulation Lagrangian $\mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ with respect to
$h$. -/
noncomputable def lagrangianPartialH (ω L₀ R_a R_m h_deriv : ℝ) : ℝ :=
  (ω * L₀) / modulationDenominator R_a R_m L₀ h_deriv

/-- Unfolding equation for `lagrangianPartialH`. -/
theorem lagrangianPartialH_def (ω L₀ R_a R_m h_deriv : ℝ) :
    lagrangianPartialH ω L₀ R_a R_m h_deriv =
      (ω * L₀) / modulationDenominator R_a R_m L₀ h_deriv := by
  rfl

/-- Holding the modulation derivative $h'$ fixed, the Lagrangian
$h \mapsto \mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ has derivative
$\frac{\partial \mathcal{L}}{\partial h} = (\omega L_0) / D(h')$ at every $h$. -/
theorem hasDerivAt_modulationLagrangian_h (ω L_a L₀ R_a R_m Q_Chu h_val h_deriv : ℝ) :
    HasDerivAt (fun h_v ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu h_v h_deriv)
      (lagrangianPartialH ω L₀ R_a R_m h_deriv) h_val := by
  have hN : HasDerivAt (fun h_v ↦ modulationNumerator ω L_a L₀ h_v) (ω * L₀) h_val := by
    have hfun : (fun h_v ↦ modulationNumerator ω L_a L₀ h_v) =
        fun h_v ↦ ω * (L_a + L₀ * (1 + h_v)) := by
      ext h_v
      rw [modulationNumerator_def]
    rw [hfun]
    have h1 : HasDerivAt (fun h_v : ℝ ↦ 1 + h_v) 1 h_val :=
      (hasDerivAt_id h_val).const_add 1
    have h2 : HasDerivAt (fun h_v : ℝ ↦ L_a + L₀ * (1 + h_v)) (L₀ * 1) h_val :=
      (h1.const_mul L₀).const_add L_a
    convert h2.const_mul ω using 1
    ring
  have hL : (fun h_v ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu h_v h_deriv) =
      fun h_v ↦ modulationNumerator ω L_a L₀ h_v /
        modulationDenominator R_a R_m L₀ h_deriv - Q_Chu := by
    ext h_v
    rw [modulationLagrangian_def]
  rw [hL, lagrangianPartialH_def]
  exact (hN.div_const (modulationDenominator R_a R_m L₀ h_deriv)).sub_const Q_Chu

/-- Partial derivative $\frac{\partial \mathcal{L}}{\partial h'} = -\frac{N(h) L_0}{D(h')^2}$ of
the modulation Lagrangian $\mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ with respect to
$h'$. -/
noncomputable def lagrangianPartialHDeriv (ω L_a L₀ R_a R_m h_val h_deriv : ℝ) : ℝ :=
  -(modulationNumerator ω L_a L₀ h_val * L₀) /
    (modulationDenominator R_a R_m L₀ h_deriv) ^ 2

/-- Unfolding equation for `lagrangianPartialHDeriv`. -/
theorem lagrangianPartialHDeriv_def (ω L_a L₀ R_a R_m h_val h_deriv : ℝ) :
    lagrangianPartialHDeriv ω L_a L₀ R_a R_m h_val h_deriv =
      -(modulationNumerator ω L_a L₀ h_val * L₀) /
        (modulationDenominator R_a R_m L₀ h_deriv) ^ 2 := by
  rfl

/-- Helper derivative for the power denominator $D(h') = R_a + R_m + L_0 h'$ with respect to $h'$.
-/
private theorem hasDerivAt_modulationDenominator (R_a R_m L₀ h_deriv : ℝ) :
    HasDerivAt (modulationDenominator R_a R_m L₀) L₀ h_deriv := by
  have hfun : modulationDenominator R_a R_m L₀ = fun h_d ↦ R_a + R_m + L₀ * h_d := by
    ext h_d
    rw [modulationDenominator_def]
  rw [hfun]
  have h1 : HasDerivAt (fun h_d : ℝ ↦ L₀ * h_d) L₀ h_deriv := by
    simpa using (hasDerivAt_id h_deriv).const_mul L₀
  exact h1.const_add (R_a + R_m)

/-- Holding $h$ fixed, at any $h'$ with $D(h') \ne 0$, the Lagrangian
$h' \mapsto \mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ has derivative
$\frac{\partial \mathcal{L}}{\partial h'} = -(N(h) L_0) / D(h')^2$. -/
theorem hasDerivAt_modulationLagrangian_hDeriv (ω L_a L₀ R_a R_m Q_Chu h_val : ℝ)
    {h_deriv : ℝ} (hD : modulationDenominator R_a R_m L₀ h_deriv ≠ 0) :
    HasDerivAt (fun h_d ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu h_val h_d)
      (lagrangianPartialHDeriv ω L_a L₀ R_a R_m h_val h_deriv) h_deriv := by
  have hL : (fun h_d ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu h_val h_d) =
      fun h_d ↦ modulationNumerator ω L_a L₀ h_val *
        (modulationDenominator R_a R_m L₀ h_d)⁻¹ - Q_Chu := by
    ext h_d
    rw [modulationLagrangian_def, div_eq_mul_inv]
  rw [hL, lagrangianPartialHDeriv_def]
  have hinv := (hasDerivAt_modulationDenominator R_a R_m L₀ h_deriv).inv hD
  convert (hinv.const_mul (modulationNumerator ω L_a L₀ h_val)).sub_const Q_Chu using 1
  ring

/-- Integration by parts for a perturbation $\eta$ vanishing at the endpoints
$\eta(0) = \eta(T_0) = 0$:
$$\int_0^{T_0} F(t) \eta'(t)\, \mathrm{d}t = -\int_0^{T_0} \eta(t) F'(t)\, \mathrm{d}t.$$ -/
theorem integral_mul_deriv_eq_neg_integral_deriv_mul
    {F F' η η' : ℝ → ℝ} {T₀ : ℝ}
    (hF : ∀ t ∈ Set.uIcc 0 T₀, HasDerivAt F (F' t) t)
    (hη : ∀ t ∈ Set.uIcc 0 T₀, HasDerivAt η (η' t) t)
    (hF' : IntervalIntegrable F' MeasureTheory.volume 0 T₀)
    (hη' : IntervalIntegrable η' MeasureTheory.volume 0 T₀)
    (hη0 : η 0 = 0) (hηT : η T₀ = 0) :
    (∫ t in (0 : ℝ)..T₀, F t * η' t) = -∫ t in (0 : ℝ)..T₀, η t * F' t := by
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul hF hη hF' hη', hη0, hηT,
    mul_zero, mul_zero, sub_self, zero_sub]
  congr 1
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- First-variation Euler–Lagrange reduction: for any perturbation $\eta$ satisfying
$\eta(0) = \eta(T_0) = 0$, integrating the second term by parts rewrites
$\int_0^{T_0} (G(t) \eta(t) + F(t) \eta'(t))\, \mathrm{d}t$ as
$\int_0^{T_0} \eta(t) (G(t) - F'(t))\, \mathrm{d}t$. -/
theorem firstVariation_eq_eulerLagrange_integral
    {G F F' η η' : ℝ → ℝ} {T₀ : ℝ}
    (hF : ∀ t ∈ Set.uIcc 0 T₀, HasDerivAt F (F' t) t)
    (hη : ∀ t ∈ Set.uIcc 0 T₀, HasDerivAt η (η' t) t)
    (hF' : IntervalIntegrable F' MeasureTheory.volume 0 T₀)
    (hη' : IntervalIntegrable η' MeasureTheory.volume 0 T₀)
    (hGη : IntervalIntegrable (fun t ↦ G t * η t) MeasureTheory.volume 0 T₀)
    (hFη' : IntervalIntegrable (fun t ↦ F t * η' t) MeasureTheory.volume 0 T₀)
    (hηF' : IntervalIntegrable (fun t ↦ η t * F' t) MeasureTheory.volume 0 T₀)
    (hη0 : η 0 = 0) (hηT : η T₀ = 0) :
    (∫ t in (0 : ℝ)..T₀, (G t * η t + F t * η' t)) =
      ∫ t in (0 : ℝ)..T₀, η t * (G t - F' t) := by
  rw [intervalIntegral.integral_add hGη hFη',
    integral_mul_deriv_eq_neg_integral_deriv_mul hF hη hF' hη' hη0 hηT,
    ← sub_eq_add_neg, ← intervalIntegral.integral_sub hGη hηF']
  refine intervalIntegral.integral_congr fun t _ ↦ ?_
  ring

/-- Total time derivative
$$\frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial \mathcal{L}}{\partial h'}\right) =
  -L_0 \frac{D(h') \omega L_0 h' - 2 N(h) L_0 h''}{D(h')^3}$$
of $\partial \mathcal{L} / \partial h'$ along a twice-differentiable trajectory $(h, h', h'')$. -/
noncomputable def lagrangianPartialHDerivTimeDeriv
    (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) : ℝ :=
  -L₀ * ((modulationDenominator R_a R_m L₀ h_deriv * ω * L₀ * h_deriv -
      2 * modulationNumerator ω L_a L₀ h_val * L₀ * h_deriv2) /
    (modulationDenominator R_a R_m L₀ h_deriv) ^ 3)

/-- Unfolding equation for `lagrangianPartialHDerivTimeDeriv`. -/
theorem lagrangianPartialHDerivTimeDeriv_def
    (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 =
      -L₀ * ((modulationDenominator R_a R_m L₀ h_deriv * ω * L₀ * h_deriv -
          2 * modulationNumerator ω L_a L₀ h_val * L₀ * h_deriv2) /
        (modulationDenominator R_a R_m L₀ h_deriv) ^ 3) := by
  rfl

/-- Chain-rule evaluation of $\frac{\mathrm{d}}{\mathrm{d}t}(\partial \mathcal{L} / \partial h')$
along a modulation trajectory $h$ with velocity $h'$ and acceleration $h''$ at time $t$ whenever
$D(h'(t)) \ne 0$. -/
theorem hasDerivAt_lagrangianPartialHDeriv_comp
    (ω L_a L₀ R_a R_m : ℝ) {h h' : ℝ → ℝ} {t h'' : ℝ}
    (hh : HasDerivAt h (h' t) t) (hh' : HasDerivAt h' h'' t)
    (hD : modulationDenominator R_a R_m L₀ (h' t) ≠ 0) :
    HasDerivAt (fun s ↦ lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h s) (h' s))
      (lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t) (h' t) h'') t := by
  have hnum : HasDerivAt (fun s ↦ -(modulationNumerator ω L_a L₀ (h s) * L₀))
      (-(ω * L₀ * h' t * L₀)) t := by
    have hfun : (fun s ↦ -(modulationNumerator ω L_a L₀ (h s) * L₀)) =
        fun s ↦ -(ω * (L_a + L₀ * (1 + h s)) * L₀) := by
      ext s
      rw [modulationNumerator_def]
    rw [hfun]
    have h1 : HasDerivAt (fun s ↦ 1 + h s) (h' t) t := hh.const_add 1
    have h2 : HasDerivAt (fun s ↦ L_a + L₀ * (1 + h s)) (L₀ * h' t) t :=
      (h1.const_mul L₀).const_add L_a
    have h3 : HasDerivAt (fun s ↦ ω * (L_a + L₀ * (1 + h s)) * L₀)
        (ω * (L₀ * h' t) * L₀) t :=
      (h2.const_mul ω).mul_const L₀
    convert h3.neg using 1
    ring
  have hden1 : HasDerivAt (fun s ↦ modulationDenominator R_a R_m L₀ (h' s))
      (L₀ * h'') t :=
    (hasDerivAt_modulationDenominator R_a R_m L₀ (h' t)).comp t hh'
  have hden2 : HasDerivAt (fun s ↦ (modulationDenominator R_a R_m L₀ (h' s)) ^ 2)
      (2 * modulationDenominator R_a R_m L₀ (h' t) * (L₀ * h'')) t := by
    convert hden1.pow 2 using 1
    ring
  have hD2 : (modulationDenominator R_a R_m L₀ (h' t)) ^ 2 ≠ 0 := pow_ne_zero 2 hD
  have hfun : (fun s ↦ lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h s) (h' s)) =
      fun s ↦ -(modulationNumerator ω L_a L₀ (h s) * L₀) *
        ((modulationDenominator R_a R_m L₀ (h' s)) ^ 2)⁻¹ := by
    ext s
    rw [lagrangianPartialHDeriv_def, div_eq_mul_inv]
  rw [hfun]
  refine (hnum.mul (hden2.inv hD2)).congr_deriv ?_
  simp only [Pi.inv_apply, lagrangianPartialHDerivTimeDeriv_def]
  field_simp [hD]
  ring

/-- Pointwise Euler–Lagrange stationarity condition
$$\frac{\partial \mathcal{L}}{\partial h} -
  \frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial \mathcal{L}}{\partial h'}\right) = 0$$
at state $(h, h', h'')$. -/
def EulerLagrangeCondition (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) : Prop :=
  lagrangianPartialH ω L₀ R_a R_m h_deriv -
    lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 = 0

/-- Unfolding equation for `EulerLagrangeCondition`. -/
theorem eulerLagrangeCondition_def (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    EulerLagrangeCondition ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 =
      (lagrangianPartialH ω L₀ R_a R_m h_deriv -
        lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 = 0) := by
  rfl

@[simp, grind =]
theorem eulerLagrangeCondition_iff (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    EulerLagrangeCondition ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      lagrangianPartialH ω L₀ R_a R_m h_deriv -
        lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 = 0 := by
  rfl

/-- Unexpanded governing second-order differential equation
$$\omega L_0 D(h')^2 + \omega L_0^2 D(h') h' - 2 N(h) L_0^2 h'' = 0$$
obtained by clearing the denominator $D(h')^3$ in the Euler–Lagrange equation. -/
def GoverningODE1 (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) : Prop :=
  ω * L₀ * (modulationDenominator R_a R_m L₀ h_deriv) ^ 2 +
    ω * L₀ ^ 2 * modulationDenominator R_a R_m L₀ h_deriv * h_deriv -
    2 * modulationNumerator ω L_a L₀ h_val * L₀ ^ 2 * h_deriv2 = 0

/-- Unfolding equation for `GoverningODE1`. -/
theorem governingODE1_def (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    GoverningODE1 ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 =
      (ω * L₀ * (modulationDenominator R_a R_m L₀ h_deriv) ^ 2 +
        ω * L₀ ^ 2 * modulationDenominator R_a R_m L₀ h_deriv * h_deriv -
        2 * modulationNumerator ω L_a L₀ h_val * L₀ ^ 2 * h_deriv2 = 0) := by
  rfl

@[simp, grind =]
theorem governingODE1_iff (ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    GoverningODE1 ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      ω * L₀ * (modulationDenominator R_a R_m L₀ h_deriv) ^ 2 +
        ω * L₀ ^ 2 * modulationDenominator R_a R_m L₀ h_deriv * h_deriv -
        2 * modulationNumerator ω L_a L₀ h_val * L₀ ^ 2 * h_deriv2 = 0 := by
  rfl

/-- Normalized governing second-order nonlinear differential equation (the inductive modulation
condition):
$$2 (h')^2 + \frac{3 (R_a + R_m)}{L_0} h' + \left(\frac{R_a + R_m}{L_0}\right)^2 =
  2 \left(\frac{L_a}{L_0} + 1 + h\right) h''.$$ -/
def InductiveModulationCondition (L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) : Prop :=
  2 * h_deriv ^ 2 + (3 * (R_a + R_m) / L₀) * h_deriv + ((R_a + R_m) / L₀) ^ 2 =
    2 * (L_a / L₀ + 1 + h_val) * h_deriv2

/-- Unfolding equation for `InductiveModulationCondition`. -/
theorem inductiveModulationCondition_def (L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    InductiveModulationCondition L_a L₀ R_a R_m h_val h_deriv h_deriv2 =
      (2 * h_deriv ^ 2 + (3 * (R_a + R_m) / L₀) * h_deriv + ((R_a + R_m) / L₀) ^ 2 =
        2 * (L_a / L₀ + 1 + h_val) * h_deriv2) := by
  rfl

@[simp, grind =]
theorem inductiveModulationCondition_iff (L_a L₀ R_a R_m h_val h_deriv h_deriv2 : ℝ) :
    InductiveModulationCondition L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      2 * h_deriv ^ 2 + (3 * (R_a + R_m) / L₀) * h_deriv + ((R_a + R_m) / L₀) ^ 2 =
        2 * (L_a / L₀ + 1 + h_val) * h_deriv2 := by
  rfl

/-- Whenever the denominator $D(h') = R_a + R_m + L_0 h'$ is nonzero, the Euler–Lagrange equation
is equivalent to `GoverningODE1`. -/
theorem eulerLagrangeCondition_iff_governingODE1
    (ω L_a L₀ R_a R_m h_val : ℝ) {h_deriv : ℝ} (h_deriv2 : ℝ)
    (hD : modulationDenominator R_a R_m L₀ h_deriv ≠ 0) :
    EulerLagrangeCondition ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      GoverningODE1 ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 := by
  rw [eulerLagrangeCondition_iff, governingODE1_iff, lagrangianPartialH_def,
    lagrangianPartialHDerivTimeDeriv_def]
  set D := modulationDenominator R_a R_m L₀ h_deriv
  set N := modulationNumerator ω L_a L₀ h_val
  have hD3 : D ^ 3 ≠ 0 := pow_ne_zero 3 hD
  have hcomb : (ω * L₀) / D - -L₀ * ((D * ω * L₀ * h_deriv - 2 * N * L₀ * h_deriv2) / D ^ 3) =
      (ω * L₀ * D ^ 2 + ω * L₀ ^ 2 * D * h_deriv - 2 * N * L₀ ^ 2 * h_deriv2) / D ^ 3 := by
    have h1 : (ω * L₀) / D = (ω * L₀ * D ^ 2) / D ^ 3 := by
      have hD3_eq : D ^ 3 = D * D ^ 2 := by ring
      rw [hD3_eq, mul_div_mul_right (ω * L₀) D (pow_ne_zero 2 hD)]
    rw [h1]
    ring
  rw [hcomb, div_eq_zero_iff]
  simp [hD3]

/-- For nonzero operating frequency $\omega \ne 0$ and nonzero base inductance $L_0 \ne 0$, the
unexpanded governing differential equation `GoverningODE1` is equivalent to the normalized
second-order equation `InductiveModulationCondition`. -/
theorem governingODE1_iff_inductiveModulationCondition
    {ω L₀ : ℝ} (L_a R_a R_m h_val h_deriv h_deriv2 : ℝ)
    (hω : ω ≠ 0) (hL₀ : L₀ ≠ 0) :
    GoverningODE1 ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      InductiveModulationCondition L_a L₀ R_a R_m h_val h_deriv h_deriv2 := by
  rw [governingODE1_iff, inductiveModulationCondition_iff,
    modulationDenominator_def, modulationNumerator_def]
  have hfactor : ω * L₀ * (R_a + R_m + L₀ * h_deriv) ^ 2 +
      ω * L₀ ^ 2 * (R_a + R_m + L₀ * h_deriv) * h_deriv -
      2 * (ω * (L_a + L₀ * (1 + h_val))) * L₀ ^ 2 * h_deriv2 =
      (ω * L₀ ^ 3) * ((2 * h_deriv ^ 2 + (3 * (R_a + R_m) / L₀) * h_deriv +
        ((R_a + R_m) / L₀) ^ 2) - 2 * (L_a / L₀ + 1 + h_val) * h_deriv2) := by
    field_simp [hL₀]
    ring
  have hωL : ω * L₀ ^ 3 ≠ 0 := mul_ne_zero hω (pow_ne_zero 3 hL₀)
  rw [hfactor, mul_eq_zero, or_iff_right hωL, sub_eq_zero]

/-- For nonzero frequency $\omega \ne 0$, nonzero base inductance $L_0 \ne 0$, and nonzero
effective resistance $D(h') = R_a + R_m + L_0 h' \ne 0$, the Euler–Lagrange equation is equivalent
to the normalized inductive modulation condition. -/
theorem eulerLagrangeCondition_iff_inductiveModulationCondition
    {ω L₀ h_deriv : ℝ} (L_a R_a R_m h_val h_deriv2 : ℝ)
    (hω : ω ≠ 0) (hL₀ : L₀ ≠ 0)
    (hD : modulationDenominator R_a R_m L₀ h_deriv ≠ 0) :
    EulerLagrangeCondition ω L_a L₀ R_a R_m h_val h_deriv h_deriv2 ↔
      InductiveModulationCondition L_a L₀ R_a R_m h_val h_deriv h_deriv2 :=
  (eulerLagrangeCondition_iff_governingODE1 ω L_a L₀ R_a R_m h_val h_deriv2 hD).trans
    (governingODE1_iff_inductiveModulationCondition L_a R_a R_m h_val h_deriv h_deriv2 hω hL₀)

/-- No static trajectory ($h' = 0$, $h'' = 0$) satisfies the governing inductive modulation ODE
when $R_a + R_m \ne 0$ and $L_0 \ne 0$, because the left-hand side reduces to
$((R_a + R_m) / L_0)^2 > 0$ while the right-hand side vanishes. -/
theorem not_inductiveModulationCondition_static
    (L_a : ℝ) {L₀ R_a R_m : ℝ} (h_val : ℝ)
    (hR : R_a + R_m ≠ 0) (hL₀ : L₀ ≠ 0) :
    ¬ InductiveModulationCondition L_a L₀ R_a R_m h_val 0 0 := by
  rw [inductiveModulationCondition_iff]
  have hpos : 0 < ((R_a + R_m) / L₀) ^ 2 := sq_pos_of_ne_zero (div_ne_zero hR hL₀)
  intro h
  linarith

/-- For any modulation state $(h, h')$ with nonzero normalized total inductance
$L_a / L_0 + 1 + h \ne 0$, there exists a unique modulation acceleration $h''$ satisfying the
governing inductive modulation condition. -/
theorem exists_inductiveModulationCondition_solution
    {L_a L₀ h_val : ℝ} (R_a R_m h_deriv : ℝ)
    (hL : L_a / L₀ + 1 + h_val ≠ 0) :
    ∃! h_deriv2 : ℝ, InductiveModulationCondition L_a L₀ R_a R_m h_val h_deriv h_deriv2 := by
  refine ⟨(2 * h_deriv ^ 2 + (3 * (R_a + R_m) / L₀) * h_deriv + ((R_a + R_m) / L₀) ^ 2) /
      (2 * (L_a / L₀ + 1 + h_val)), ?_, ?_⟩
  · dsimp only
    rw [inductiveModulationCondition_iff, mul_div_cancel₀ _ (mul_ne_zero two_ne_zero hL)]
  · intro y hy
    rw [inductiveModulationCondition_iff] at hy
    rw [hy, mul_div_cancel_left₀ y (mul_ne_zero two_ne_zero hL)]

/-- First variation of the quality-factor excess functional $\mathcal{J}[h + \varepsilon \eta]$
at $\varepsilon = 0$: for $T_0 > 0$, $C^1$ modulation waveform $h$ and perturbation $\eta$ on
$[0, T_0]$ with $D(h'(t)) \ne 0$ along $[0, T_0]$,
$$\left.\frac{\mathrm{d}}{\mathrm{d}\varepsilon}\right|_{\varepsilon=0}
  \mathcal{J}[h + \varepsilon \eta] =
  \int_0^{T_0} \left( \frac{\partial \mathcal{L}}{\partial h}(h'(t)) \eta(t) +
    \frac{\partial \mathcal{L}}{\partial h'}(h(t), h'(t)) \eta'(t) \right)\, \mathrm{d}t.$$ -/
theorem hasDerivAt_excessFunctional_variation
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h η : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hh : ContDiffOn ℝ 1 h (Set.Icc 0 T₀))
    (hη : ContDiffOn ℝ 1 η (Set.Icc 0 T₀))
    (hD : ∀ t ∈ Set.Icc 0 T₀,
      modulationDenominator R_a R_m L₀ (derivWithin h (Set.Icc 0 T₀) t) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun t ↦ h t + ε * η t) T₀)
      (∫ t in (0 : ℝ)..T₀,
        lagrangianPartialH ω L₀ R_a R_m (derivWithin h (Set.Icc 0 T₀) t) * η t +
          lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t)
            (derivWithin h (Set.Icc 0 T₀) t) * derivWithin η (Set.Icc 0 T₀) t) 0 := by
  have hu := uniqueDiffOn_Icc hT₀
  let h' := derivWithin h (Set.Icc 0 T₀)
  let η' := derivWithin η (Set.Icc 0 T₀)
  have hh'_cont : ContinuousOn h' (Set.Icc 0 T₀) := hh.continuousOn_derivWithin hu le_rfl
  have hη'_cont : ContinuousOn η' (Set.Icc 0 T₀) := hη.continuousOn_derivWithin hu le_rfl
  have hD_abs : ContinuousOn (fun t ↦ |modulationDenominator R_a R_m L₀ (h' t)|)
      (Set.Icc 0 T₀) := by
    simp_rw [modulationDenominator_def]
    exact (continuousOn_const.add (continuousOn_const.mul hh'_cont)).abs
  obtain ⟨t_m, ht_m, hm_min⟩ :=
    isCompact_Icc.exists_isMinOn ⟨0, Set.left_mem_Icc.2 hT₀.le⟩ hD_abs
  set m : ℝ := |modulationDenominator R_a R_m L₀ (h' t_m)|
  have hm_pos : 0 < m := abs_pos.2 (hD t_m ht_m)
  obtain ⟨K₀, hK₀⟩ := isCompact_Icc.bddAbove_image hη'_cont.norm
  set K : ℝ := max K₀ 1
  have hK_pos : 0 < K := lt_of_lt_of_le zero_lt_one (le_max_right K₀ 1)
  have hη'_bound : ∀ t ∈ Set.Icc 0 T₀, |η' t| ≤ K := fun t ht ↦ by
    rw [← Real.norm_eq_abs]; exact (hK₀ ⟨t, ht, rfl⟩).trans (le_max_left K₀ 1)
  set δ : ℝ := m / (2 * (|L₀| + 1) * K)
  have hδ_pos : 0 < δ := by positivity
  have hD_ne : ∀ ε ∈ Set.Icc (-δ) δ, ∀ t ∈ Set.Icc 0 T₀,
      modulationDenominator R_a R_m L₀ (h' t + ε * η' t) ≠ 0 := by
    intro ε hε t ht
    have hε_abs : |ε| ≤ δ := abs_le.2 hε
    have hshift : |ε * L₀ * η' t| ≤ m / 2 := by
      rw [abs_mul, abs_mul]
      calc |ε| * |L₀| * |η' t|
          ≤ δ * (|L₀| + 1) * K := by
            have := hη'_bound t ht; gcongr; linarith [abs_nonneg L₀]
        _ = m / 2 := by
            have hLK : |L₀| + 1 ≠ 0 := by positivity
            have hK' : K ≠ 0 := hK_pos.ne'
            dsimp only [δ]; field_simp
    have hDeq : modulationDenominator R_a R_m L₀ (h' t + ε * η' t) =
        modulationDenominator R_a R_m L₀ (h' t) + ε * L₀ * η' t := by
      rw [modulationDenominator_def, modulationDenominator_def]; ring
    have htri := abs_add_le
      (modulationDenominator R_a R_m L₀ (h' t) + ε * L₀ * η' t) (-(ε * L₀ * η' t))
    rw [add_neg_cancel_right, abs_neg, ← hDeq] at htri
    have hm_t : m ≤ |modulationDenominator R_a R_m L₀ (h' t)| := hm_min ht
    exact abs_pos.1 (by linarith)
  let F : ℝ → ℝ → ℝ := fun ε t ↦
    modulationLagrangian ω L_a L₀ R_a R_m Q_Chu (h t + ε * η t) (h' t + ε * η' t)
  let F' : ℝ → ℝ → ℝ := fun ε t ↦
    lagrangianPartialH ω L₀ R_a R_m (h' t + ε * η' t) * η t +
      lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t + ε * η t) (h' t + ε * η' t) * η' t
  let S : Set (ℝ × ℝ) := Set.Icc (-δ) δ ×ˢ Set.Icc 0 T₀
  have hsnd : Set.MapsTo Prod.snd S (Set.Icc 0 T₀) := fun _ hp ↦ hp.2
  have hη_p : ContinuousOn (fun p : ℝ × ℝ ↦ η p.2) S := hη.continuousOn.comp continuousOn_snd hsnd
  have hη'_p : ContinuousOn (fun p : ℝ × ℝ ↦ η' p.2) S := hη'_cont.comp continuousOn_snd hsnd
  have hD_p : ContinuousOn
      (fun p : ℝ × ℝ ↦ modulationDenominator R_a R_m L₀ (h' p.2 + p.1 * η' p.2)) S := by
    simp_rw [modulationDenominator_def]
    exact continuousOn_const.add (continuousOn_const.mul
      ((hh'_cont.comp continuousOn_snd hsnd).add (continuousOn_fst.mul hη'_p)))
  have hN_p : ContinuousOn
      (fun p : ℝ × ℝ ↦ modulationNumerator ω L_a L₀ (h p.2 + p.1 * η p.2)) S := by
    simp_rw [modulationNumerator_def]
    exact continuousOn_const.mul (continuousOn_const.add (continuousOn_const.mul
      (continuousOn_const.add
        ((hh.continuousOn.comp continuousOn_snd hsnd).add (continuousOn_fst.mul hη_p)))))
  have hF_cont : ContinuousOn F.uncurry S := by
    simp only [Function.uncurry_def, F, modulationLagrangian_def]
    exact (hN_p.div hD_p fun p hp ↦ hD_ne p.1 hp.1 p.2 hp.2).sub continuousOn_const
  have hF'_cont : ContinuousOn F'.uncurry S := by
    simp only [Function.uncurry_def, F', lagrangianPartialH_def, lagrangianPartialHDeriv_def]
    exact ((continuousOn_const.div hD_p fun p hp ↦ hD_ne p.1 hp.1 p.2 hp.2).mul hη_p).add
      ((((hN_p.mul continuousOn_const).neg).div (hD_p.pow 2)
        fun p hp ↦ pow_ne_zero 2 (hD_ne p.1 hp.1 p.2 hp.2)).mul hη'_p)
  obtain ⟨M, hM⟩ := (isCompact_Icc.prod isCompact_Icc).bddAbove_image hF'_cont.norm
  have hIcc_nhds : Set.Icc (-δ) δ ∈ nhds (0 : ℝ) := Icc_mem_nhds (neg_lt_zero.2 hδ_pos) hδ_pos
  have h0_mem : (0 : ℝ) ∈ Set.Icc (-δ) δ := ⟨(neg_lt_zero.2 hδ_pos).le, hδ_pos.le⟩
  have hF_c (ε : ℝ) (hε : ε ∈ Set.Icc (-δ) δ) : ContinuousOn (F ε) (Set.Icc 0 T₀) :=
    hF_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨hε, ht⟩
  have hF'_c : ContinuousOn (F' 0) (Set.Icc 0 T₀) :=
    hF'_cont.comp (continuousOn_const.prodMk continuousOn_id) fun _ ht ↦ ⟨h0_mem, ht⟩
  have hF_meas : ∀ᶠ ε in nhds (0 : ℝ),
      MeasureTheory.AEStronglyMeasurable (F ε)
        (MeasureTheory.volume.restrict (Set.uIoc 0 T₀)) :=
    Filter.eventually_of_mem hIcc_nhds fun ε hε ↦
      ((hF_c ε hε).mono (Set.uIoc_of_le hT₀.le ▸ Set.Ioc_subset_Icc_self)).aestronglyMeasurable
        measurableSet_uIoc
  have hF0_int : IntervalIntegrable (F 0) MeasureTheory.volume 0 T₀ :=
    (hF_c 0 h0_mem).intervalIntegrable_of_Icc hT₀.le
  have hF'0_meas : MeasureTheory.AEStronglyMeasurable (F' 0)
      (MeasureTheory.volume.restrict (Set.uIoc 0 T₀)) :=
    (hF'_c.mono (Set.uIoc_of_le hT₀.le ▸ Set.Ioc_subset_Icc_self)).aestronglyMeasurable
      measurableSet_uIoc
  have h_bound : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 T₀ → ∀ ε ∈ Set.Icc (-δ) δ, ‖F' ε t‖ ≤ M :=
    Filter.Eventually.of_forall fun t ht ε hε ↦
      hM ⟨(ε, t), ⟨hε, Set.Ioc_subset_Icc_self (Set.uIoc_of_le hT₀.le ▸ ht)⟩, rfl⟩
  have h_diff : ∀ᵐ t ∂MeasureTheory.volume,
      t ∈ Set.uIoc 0 T₀ → ∀ ε ∈ Set.Icc (-δ) δ, HasDerivAt (fun s ↦ F s t) (F' ε t) ε := by
    refine Filter.Eventually.of_forall fun t ht ε hε ↦ ?_
    rw [Set.uIoc_of_le hT₀.le] at ht
    have hDt := hD_ne ε hε t (Set.Ioc_subset_Icc_self ht)
    have hval_d : HasDerivAt (fun s ↦ h t + s * η t) (η t) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η t)).const_add (h t)
    have hvel_d : HasDerivAt (fun s ↦ h' t + s * η' t) (η' t) ε := by
      simpa using ((hasDerivAt_id ε).mul_const (η' t)).const_add (h' t)
    have hnum_d : HasDerivAt (fun s ↦ modulationNumerator ω L_a L₀ (h t + s * η t))
        (ω * L₀ * η t) ε := by
      simp_rw [modulationNumerator_def]
      convert (((hval_d.const_add 1).const_mul L₀).const_add L_a).const_mul ω using 1; ring
    have hden_d : HasDerivAt (fun s ↦ modulationDenominator R_a R_m L₀ (h' t + s * η' t))
        (L₀ * η' t) ε := by
      simp_rw [modulationDenominator_def]; exact (hvel_d.const_mul L₀).const_add (R_a + R_m)
    dsimp only [F]; simp_rw [modulationLagrangian_def]
    refine ((hnum_d.div hden_d hDt).sub_const Q_Chu).congr_deriv ?_
    simp only [F', lagrangianPartialH_def, lagrangianPartialHDeriv_def]
    field_simp [hDt]; ring
  have hmain := (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    hIcc_nhds hF_meas hF0_int hF'0_meas h_bound intervalIntegrable_const h_diff).2
  have hJ_eq : (fun ε : ℝ ↦ ∫ t in (0 : ℝ)..T₀, F ε t) =
      fun ε : ℝ ↦ excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun t ↦ h t + ε * η t) T₀ := by
    ext ε; rw [excessFunctional_eq_integral_lagrangian]
    refine intervalIntegral.integral_congr_ae ?_
    filter_upwards [(MeasureTheory.Ioo_ae_eq_Ioc :
      (Set.Ioo (0 : ℝ) T₀) =ᵐ[MeasureTheory.volume] Set.Ioc 0 T₀).mem_iff] with t ht htIoc
    have htIoo : t ∈ Set.Ioo 0 T₀ := ht.2 (Set.uIoc_of_le hT₀.le ▸ htIoc)
    have hnhds : Set.Icc 0 T₀ ∈ nhds t := Icc_mem_nhds htIoo.1 htIoo.2
    have hht := (hh.differentiableOn one_ne_zero t
      (Set.Ioo_subset_Icc_self htIoo)).hasDerivWithinAt.hasDerivAt hnhds
    have hηt := (hη.differentiableOn one_ne_zero t
      (Set.Ioo_subset_Icc_self htIoo)).hasDerivWithinAt.hasDerivAt hnhds
    have hd : deriv (fun s ↦ h s + ε * η s) t = h' t + ε * η' t :=
      (hht.add (hηt.const_mul ε)).deriv
    simp only [F]; rw [hd]
  have hderiv_eq : (∫ t in (0 : ℝ)..T₀, F' 0 t) =
      ∫ t in (0 : ℝ)..T₀, lagrangianPartialH ω L₀ R_a R_m (h' t) * η t +
        lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t) (h' t) * η' t :=
    intervalIntegral.integral_congr fun t _ ↦ by simp [F']
  rwa [hJ_eq, hderiv_eq] at hmain

/-- Derivative-form corollary of `hasDerivAt_excessFunctional_variation` when both the modulation
waveform $h$ and perturbation $\eta$ are everywhere differentiable on $[0, T_0]$. -/
theorem hasDerivAt_excessFunctional_variation_deriv
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h η : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hh : ContDiffOn ℝ 1 h (Set.Icc 0 T₀))
    (hη : ContDiffOn ℝ 1 η (Set.Icc 0 T₀))
    (hh_diff : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t)
    (hη_diff : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ η t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0) :
    HasDerivAt
      (fun ε : ℝ ↦ excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun t ↦ h t + ε * η t) T₀)
      (∫ t in (0 : ℝ)..T₀,
        lagrangianPartialH ω L₀ R_a R_m (deriv h t) * η t +
          lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t) (deriv h t) * deriv η t) 0 := by
  have hu := uniqueDiffOn_Icc hT₀
  have hh_dw : ∀ t ∈ Set.Icc 0 T₀, derivWithin h (Set.Icc 0 T₀) t = deriv h t := fun t ht ↦
    (hh_diff t ht).hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht)
  have hη_dw : ∀ t ∈ Set.Icc 0 T₀, derivWithin η (Set.Icc 0 T₀) t = deriv η t := fun t ht ↦
    (hη_diff t ht).hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht)
  have hvar := hasDerivAt_excessFunctional_variation ω L_a L₀ R_a R_m Q_Chu hT₀ hh hη
    fun t ht ↦ by rw [hh_dw t ht]; exact hD t ht
  have hint_eq : (∫ t in (0 : ℝ)..T₀,
      lagrangianPartialH ω L₀ R_a R_m (derivWithin h (Set.Icc 0 T₀) t) * η t +
        lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t)
          (derivWithin h (Set.Icc 0 T₀) t) * derivWithin η (Set.Icc 0 T₀) t) =
      ∫ t in (0 : ℝ)..T₀,
        lagrangianPartialH ω L₀ R_a R_m (deriv h t) * η t +
          lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t) (deriv h t) * deriv η t :=
    intervalIntegral.integral_congr fun t ht ↦ by
      rw [Set.uIcc_of_le hT₀.le] at ht; rw [hh_dw t ht, hη_dw t ht]
  rwa [hint_eq] at hvar

/-- Continuity on $[0, T_0]$ of $\partial \mathcal{L} / \partial h$ and
$\frac{\mathrm{d}}{\mathrm{d}t}(\partial \mathcal{L} / \partial h')$ along a $C^2$ trajectory $h$
where $D(h') \ne 0$. -/
private theorem continuousOn_eulerLagrange_parts
    (ω L_a L₀ R_a R_m : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0) :
    ContinuousOn (fun t ↦ lagrangianPartialH ω L₀ R_a R_m (deriv h t)) (Set.Icc 0 T₀) ∧
      ContinuousOn (fun t ↦ lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t)
        (deriv h t) (deriv (deriv h) t)) (Set.Icc 0 T₀) := by
  have hh_cont : ContinuousOn h (Set.Icc 0 T₀) :=
    fun t ht ↦ (hh t ht).continuousAt.continuousWithinAt
  have hh'_cont : ContinuousOn (deriv h) (Set.Icc 0 T₀) :=
    fun t ht ↦ ((hh t ht).derivWithin (m := 1) le_rfl).continuousAt.continuousWithinAt
  have hh''_cont : ContinuousOn (deriv (deriv h)) (Set.Icc 0 T₀) := fun t ht ↦
    (((hh t ht).derivWithin (m := 1) le_rfl).derivWithin (m := 0)
      le_rfl).continuousAt.continuousWithinAt
  have hD_cont : ContinuousOn (fun t ↦ R_a + R_m + L₀ * deriv h t) (Set.Icc 0 T₀) :=
    continuousOn_const.add (continuousOn_const.mul hh'_cont)
  have hN_cont : ContinuousOn (fun t ↦ ω * (L_a + L₀ * (1 + h t))) (Set.Icc 0 T₀) :=
    continuousOn_const.mul
      (continuousOn_const.add (continuousOn_const.mul (continuousOn_const.add hh_cont)))
  have hD' : ∀ t ∈ Set.Icc 0 T₀, R_a + R_m + L₀ * deriv h t ≠ 0 := fun t ht ↦ by
    rw [← modulationDenominator_def]; exact hD t ht
  refine ⟨?_, ?_⟩
  · simp_rw [lagrangianPartialH_def, modulationDenominator_def]
    exact continuousOn_const.div hD_cont hD'
  · simp_rw [lagrangianPartialHDerivTimeDeriv_def, modulationDenominator_def,
      modulationNumerator_def]
    exact continuousOn_const.mul
      (((((hD_cont.mul continuousOn_const).mul continuousOn_const).mul hh'_cont).sub
        (((continuousOn_const.mul hN_cont).mul continuousOn_const).mul hh''_cont)).div
        (hD_cont.pow 3) fun t ht ↦ pow_ne_zero 3 (hD' t ht))

/-- Pointwise Euler–Lagrange equation from vanishing first variation: if a $C^2$ modulation
waveform $h$ on $[0, T_0]$ ($T_0 > 0$) with $D(h'(t)) \ne 0$ has vanishing first variation of
$\mathcal{J}$ along every $C^1$ perturbation $\eta$ satisfying $\eta(0) = \eta(T_0) = 0$, then
`EulerLagrangeCondition` holds at every $t \in [0, T_0]$. -/
theorem forall_eulerLagrangeCondition_of_firstVariation_eq_zero
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0)
    (hstat : ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Set.Icc 0 T₀) → η 0 = 0 → η T₀ = 0 →
      HasDerivAt (fun ε : ℝ ↦
        excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun t ↦ h t + ε * η t) T₀) 0 0) :
    ∀ t ∈ Set.Icc 0 T₀,
      EulerLagrangeCondition ω L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t) := by
  have hu := uniqueDiffOn_Icc hT₀
  let G : ℝ → ℝ := fun t ↦ lagrangianPartialH ω L₀ R_a R_m (deriv h t)
  let F : ℝ → ℝ := fun t ↦ lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h t) (deriv h t)
  let F' : ℝ → ℝ := fun t ↦
    lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t)
  let f : ℝ → ℝ := fun t ↦ G t - F' t
  obtain ⟨hG_cont, hF'_cont⟩ := continuousOn_eulerLagrange_parts ω L_a L₀ R_a R_m hh hD
  have hh_diff : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ h t :=
    fun t ht ↦ (hh t ht).differentiableAt two_ne_zero
  have hh'_diff : ∀ t ∈ Set.Icc 0 T₀, DifferentiableAt ℝ (deriv h) t :=
    fun t ht ↦ ((hh t ht).derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero
  have hh_c1 : ContDiffOn ℝ 1 h (Set.Icc 0 T₀) :=
    fun t ht ↦ ((hh t ht).of_le one_le_two).contDiffWithinAt
  have hh_dw : ∀ t ∈ Set.Icc 0 T₀, derivWithin h (Set.Icc 0 T₀) t = deriv h t := fun t ht ↦
    (hh_diff t ht).hasDerivAt.hasDerivWithinAt.derivWithin (hu t ht)
  have hF_deriv : ∀ t ∈ Set.Icc 0 T₀, HasDerivAt F (F' t) t := fun t ht ↦
    hasDerivAt_lagrangianPartialHDeriv_comp ω L_a L₀ R_a R_m
      (hh_diff t ht).hasDerivAt (hh'_diff t ht).hasDerivAt (hD t ht)
  have hF_cont : ContinuousOn F (Set.Icc 0 T₀) :=
    fun t ht ↦ (hF_deriv t ht).continuousAt.continuousWithinAt
  have hfl : ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Set.Icc 0 T₀) → η 0 = 0 → η T₀ = 0 →
      ∫ t in (0 : ℝ)..T₀, inner ℝ (f t) (η t) = 0 := by
    intro η hη hη0 hηT
    have hvar := hasDerivAt_excessFunctional_variation ω L_a L₀ R_a R_m Q_Chu hT₀ hh_c1 hη
      fun t ht ↦ by rw [hh_dw t ht]; exact hD t ht
    have h0' : (∫ t in (0 : ℝ)..T₀,
        (G t * η t + F t * derivWithin η (Set.Icc 0 T₀) t)) = 0 := by
      refine Eq.trans (intervalIntegral.integral_congr fun t ht ↦ ?_)
        (hvar.unique (hstat η hη hη0 hηT))
      rw [Set.uIcc_of_le hT₀.le] at ht; simp only [G, F, hh_dw t ht]
    have hη'_cont := hη.continuousOn_derivWithin hu le_rfl
    have hF_w : ∀ t ∈ Set.uIcc 0 T₀, HasDerivWithinAt F (F' t) (Set.uIcc 0 T₀) t := by
      rw [Set.uIcc_of_le hT₀.le]; exact fun t ht ↦ (hF_deriv t ht).hasDerivWithinAt
    have hη_w : ∀ t ∈ Set.uIcc 0 T₀,
        HasDerivWithinAt η (derivWithin η (Set.Icc 0 T₀) t) (Set.uIcc 0 T₀) t := by
      rw [Set.uIcc_of_le hT₀.le]
      exact fun t ht ↦ (hη.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivWithinAt hF_w hη_w
      (hF'_cont.intervalIntegrable_of_Icc hT₀.le) (hη'_cont.intervalIntegrable_of_Icc hT₀.le)
    rw [hη0, hηT, mul_zero, mul_zero, sub_self, zero_sub] at hibp
    have hGη : IntervalIntegrable (fun t ↦ G t * η t) MeasureTheory.volume 0 T₀ :=
      (hG_cont.mul hη.continuousOn).intervalIntegrable_of_Icc hT₀.le
    have hFη' : IntervalIntegrable (fun t ↦ F t * derivWithin η (Set.Icc 0 T₀) t)
        MeasureTheory.volume 0 T₀ :=
      (hF_cont.mul hη'_cont).intervalIntegrable_of_Icc hT₀.le
    have hF'η : IntervalIntegrable (fun t ↦ F' t * η t) MeasureTheory.volume 0 T₀ :=
      (hF'_cont.mul hη.continuousOn).intervalIntegrable_of_Icc hT₀.le
    rw [intervalIntegral.integral_add hGη hFη', hibp, ← sub_eq_add_neg,
      ← intervalIntegral.integral_sub hGη hF'η] at h0'
    refine Eq.trans (intervalIntegral.integral_congr fun t _ ↦ ?_) h0'
    simp only [RCLike.inner_apply, conj_trivial, f]; ring
  intro t ht
  rw [eulerLagrangeCondition_iff]
  exact (TauCeti.fundamental_lemma_calculus_of_variations_iff hT₀
    (hG_cont.sub hF'_cont)).1 hfl t ht

/-- Pointwise evaluation of `TauCeti.eulerLagrange1D` on the modulation Lagrangian
$\mathcal{L}(h, h') = N(h) / D(h') - Q_{\mathrm{Chu}}$ along a $C^2$ trajectory $h$ at time $t$
with $D(h'(t)) \ne 0$:
$$\mathrm{EL}[\mathcal{L}](h)(t) = -\left( \frac{\partial \mathcal{L}}{\partial h}(h'(t)) -
  \frac{\mathrm{d}}{\mathrm{d}t}\left(\frac{\partial \mathcal{L}}{\partial h'}\right)(h(t),
    h'(t), h''(t)) \right).$$ -/
theorem eulerLagrange1D_modulationLagrangian_eq
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {h : ℝ → ℝ} {t : ℝ}
    (hh : ContDiffAt ℝ 2 h t)
    (hD : modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0) :
    TauCeti.eulerLagrange1D
        (fun (v, x, _) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu x v) h t =
      -(lagrangianPartialH ω L₀ R_a R_m (deriv h t) -
        lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t) (deriv h t)
          (deriv (deriv h) t)) := by
  have hh_deriv : HasDerivAt h (deriv h t) t := (hh.differentiableAt two_ne_zero).hasDerivAt
  have hh'_cont : ContinuousAt (deriv h) t := (hh.derivWithin (m := 1) le_rfl).continuousAt
  have hh'_deriv : HasDerivAt (deriv h) (deriv (deriv h) t) t :=
    ((hh.derivWithin (m := 1) le_rfl).differentiableAt one_ne_zero).hasDerivAt
  have hD_cont : ContinuousAt (fun s ↦ modulationDenominator R_a R_m L₀ (deriv h s)) t := by
    simp_rw [modulationDenominator_def]
    exact continuousAt_const.add (continuousAt_const.mul hh'_cont)
  have hm_ev : TauCeti.lagrangianMomentum
      (fun (v, x, _) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu x v) h =ᶠ[nhds t]
      fun s ↦ lagrangianPartialHDeriv ω L_a L₀ R_a R_m (h s) (deriv h s) := by
    filter_upwards [hD_cont.eventually_ne hD] with s hs
    rw [TauCeti.lagrangianMomentum_def, TauCeti.lagrangianVelDeriv_def]
    exact (hasDerivAt_modulationLagrangian_hDeriv ω L_a L₀ R_a R_m Q_Chu (h s) hs).deriv
  have hm_d : deriv (TauCeti.lagrangianMomentum
      (fun (v, x, _) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu x v) h) t =
      lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t) (deriv h t)
        (deriv (deriv h) t) := by
    rw [hm_ev.deriv_eq]
    exact (hasDerivAt_lagrangianPartialHDeriv_comp ω L_a L₀ R_a R_m hh_deriv hh'_deriv hD).deriv
  have hpos : TauCeti.lagrangianPosDeriv
      (fun (v, x, _) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu x v) (deriv h t) (h t) t =
      lagrangianPartialH ω L₀ R_a R_m (deriv h t) := by
    rw [TauCeti.lagrangianPosDeriv_def]
    exact (hasDerivAt_modulationLagrangian_h ω L_a L₀ R_a R_m Q_Chu (h t) (deriv h t)).deriv
  rw [TauCeti.eulerLagrange1D_def, hm_d, hpos]; ring

/-- Equivalence between `TauCeti.IsActionStationary` for the modulation Lagrangian on $[0, T_0]$
and pointwise vanishing of `EulerLagrangeCondition` on $(0, T_0)$. -/
theorem isActionStationary_iff_forall_eulerLagrangeCondition
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0) :
    TauCeti.IsActionStationary 2
        (fun _ (qv : ℝ × ℝ) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu qv.1 qv.2)
        h 0 T₀ ↔
      ∀ t ∈ Set.Ioo 0 T₀,
        EulerLagrangeCondition ω L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t) := by
  have hL_cd : ∀ t ∈ Set.uIcc (0 : ℝ) T₀,
      ContDiffAt ℝ 2
        (fun z : ℝ × ℝ × ℝ ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu z.2.1 z.2.2)
        (t, h t, deriv h t) := by
    intro t ht
    rw [Set.uIcc_of_le hT₀.le] at ht
    simp_rw [modulationLagrangian_def, modulationNumerator_def, modulationDenominator_def]
    have hz1 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.1) (t, h t, deriv h t) :=
      contDiffAt_snd.fst
    have hz2 : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ z.2.2) (t, h t, deriv h t) :=
      contDiffAt_snd.snd
    have hnum : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ ω * (L_a + L₀ * (1 + z.2.1)))
        (t, h t, deriv h t) :=
      contDiffAt_const.mul
        (contDiffAt_const.add (contDiffAt_const.mul (contDiffAt_const.add hz1)))
    have hden : ContDiffAt ℝ 2 (fun z : ℝ × ℝ × ℝ ↦ R_a + R_m + L₀ * z.2.2)
        (t, h t, deriv h t) :=
      contDiffAt_const.add (contDiffAt_const.mul hz2)
    have hden_ne : R_a + R_m + L₀ * deriv h t ≠ 0 := by
      rw [← modulationDenominator_def]; exact hD t ht
    exact (hnum.div hden hden_ne).sub contDiffAt_const
  have hh_u : ∀ t ∈ Set.uIcc (0 : ℝ) T₀, ContDiffAt ℝ 2 h t := fun t ht ↦
    hh t (Set.uIcc_of_le hT₀.le ▸ ht)
  have heq := TauCeti.isActionStationary_iff_eulerLagrange1D
    (L := fun (v, x, _) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu x v)
    (n := (2 : WithTop ℕ∞)) le_rfl (by norm_num) hh_u hL_cd
  rw [heq, Set.uIoo_of_le hT₀.le]
  refine ⟨fun hEL t ht ↦ ?_, fun hEL t ht ↦ ?_⟩
  · have hELt := hEL t ht
    rw [eulerLagrange1D_modulationLagrangian_eq ω L_a L₀ R_a R_m Q_Chu
      (hh t (Set.Ioo_subset_Icc_self ht)) (hD t (Set.Ioo_subset_Icc_self ht)),
      neg_eq_zero] at hELt
    exact (eulerLagrangeCondition_iff _ _ _ _ _ _ _ _).mpr hELt
  · rw [eulerLagrange1D_modulationLagrangian_eq ω L_a L₀ R_a R_m Q_Chu
      (hh t (Set.Ioo_subset_Icc_self ht)) (hD t (Set.Ioo_subset_Icc_self ht)), neg_eq_zero]
    exact (eulerLagrangeCondition_iff _ _ _ _ _ _ _ _).mp (hEL t ht)

/-- Extending interior stationarity to the closed interval $[0, T_0]$: any trajectory satisfying
`TauCeti.IsActionStationary` for the modulation Lagrangian with $D(h') \ne 0$ satisfies
`EulerLagrangeCondition` at every $t \in [0, T_0]$. -/
theorem forall_eulerLagrangeCondition_of_isActionStationary
    (ω L_a L₀ R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0)
    (hstat : TauCeti.IsActionStationary 2
      (fun _ (qv : ℝ × ℝ) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu qv.1 qv.2)
      h 0 T₀) :
    ∀ t ∈ Set.Icc 0 T₀,
      EulerLagrangeCondition ω L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t) := by
  have hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t := fun t ht ↦
    hstat.contDiffAt t (Set.uIcc_of_le hT₀.le ▸ ht)
  have hIoo := (isActionStationary_iff_forall_eulerLagrangeCondition
    ω L_a L₀ R_a R_m Q_Chu hT₀ hh hD).mp hstat
  let g : ℝ → ℝ := fun t ↦ lagrangianPartialH ω L₀ R_a R_m (deriv h t) -
    lagrangianPartialHDerivTimeDeriv ω L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t)
  obtain ⟨hG_cont, hF'_cont⟩ := continuousOn_eulerLagrange_parts ω L_a L₀ R_a R_m hh hD
  have hS_closed : IsClosed (Set.Icc 0 T₀ ∩ g ⁻¹' {(0 : ℝ)}) :=
    (hG_cont.sub hF'_cont).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  have hIoo_sub : Set.Ioo 0 T₀ ⊆ Set.Icc 0 T₀ ∩ g ⁻¹' {(0 : ℝ)} := fun t ht ↦
    ⟨Set.Ioo_subset_Icc_self ht, (eulerLagrangeCondition_iff _ _ _ _ _ _ _ _).mp (hIoo t ht)⟩
  intro t ht
  have hmem : t ∈ Set.Icc 0 T₀ ∩ g ⁻¹' {(0 : ℝ)} :=
    ((IsClosed.closure_subset_iff hS_closed).mpr hIoo_sub) (closure_Ioo hT₀.ne ▸ ht)
  exact (eulerLagrangeCondition_iff _ _ _ _ _ _ _ _).mpr hmem.2

/-- For $\omega \ne 0$, $L_0 \ne 0$, and $D(h') \ne 0$, `TauCeti.IsActionStationary` for the
modulation Lagrangian on $[0, T_0]$ is equivalent to pointwise satisfaction of the normalized
second-order ODE `InductiveModulationCondition` on $(0, T_0)$. -/
theorem isActionStationary_iff_forall_inductiveModulationCondition
    {ω L₀ : ℝ} (L_a R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hω : ω ≠ 0) (hL₀ : L₀ ≠ 0)
    (hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0) :
    TauCeti.IsActionStationary 2
        (fun _ (qv : ℝ × ℝ) ↦ modulationLagrangian ω L_a L₀ R_a R_m Q_Chu qv.1 qv.2)
        h 0 T₀ ↔
      ∀ t ∈ Set.Ioo 0 T₀,
        InductiveModulationCondition L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t) := by
  refine (isActionStationary_iff_forall_eulerLagrangeCondition
    ω L_a L₀ R_a R_m Q_Chu hT₀ hh hD).trans ?_
  refine ⟨fun hEL t ht ↦ ?_, fun hIMC t ht ↦ ?_⟩
  · exact (eulerLagrangeCondition_iff_inductiveModulationCondition L_a R_a R_m (h t)
      (deriv (deriv h) t) hω hL₀ (hD t (Set.Ioo_subset_Icc_self ht))).mp (hEL t ht)
  · exact (eulerLagrangeCondition_iff_inductiveModulationCondition L_a R_a R_m (h t)
      (deriv (deriv h) t) hω hL₀ (hD t (Set.Ioo_subset_Icc_self ht))).mpr (hIMC t ht)

/-- Direct derivation of `InductiveModulationCondition` on $[0, T_0]$ from vanishing first
variation of the excess functional $\mathcal{J}$ when $\omega \ne 0$, $L_0 \ne 0$, and
$D(h') \ne 0$. -/
theorem forall_inductiveModulationCondition_of_firstVariation_eq_zero
    {ω L₀ : ℝ} (L_a R_a R_m Q_Chu : ℝ) {T₀ : ℝ} {h : ℝ → ℝ}
    (hT₀ : 0 < T₀) (hω : ω ≠ 0) (hL₀ : L₀ ≠ 0)
    (hh : ∀ t ∈ Set.Icc 0 T₀, ContDiffAt ℝ 2 h t)
    (hD : ∀ t ∈ Set.Icc 0 T₀, modulationDenominator R_a R_m L₀ (deriv h t) ≠ 0)
    (hstat : ∀ η : ℝ → ℝ, ContDiffOn ℝ 1 η (Set.Icc 0 T₀) → η 0 = 0 → η T₀ = 0 →
      HasDerivAt (fun ε : ℝ ↦
        excessFunctional ω L_a L₀ R_a R_m Q_Chu (fun t ↦ h t + ε * η t) T₀) 0 0) :
    ∀ t ∈ Set.Icc 0 T₀,
      InductiveModulationCondition L_a L₀ R_a R_m (h t) (deriv h t) (deriv (deriv h) t) := by
  have hEL := forall_eulerLagrangeCondition_of_firstVariation_eq_zero
    ω L_a L₀ R_a R_m Q_Chu hT₀ hh hD hstat
  intro t ht
  exact (eulerLagrangeCondition_iff_inductiveModulationCondition L_a R_a R_m (h t)
    (deriv (deriv h) t) hω hL₀ (hD t ht)).mp (hEL t ht)

end Papers.arxiv_2607_23688
