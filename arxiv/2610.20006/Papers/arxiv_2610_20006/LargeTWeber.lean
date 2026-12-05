module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alireza Behtash, Syo Kamata,
   "Multi-Instantons and Exact-WKB Stokes Jumps in Multi-Well Quantum Mechanics",
   arXiv:2610.20006 (v1), https://arxiv.org/abs/2610.20006v1. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Algebra.Polynomial.Taylor
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2610_20006.DDPAction
public import Papers.arxiv_2610_20006.Quantization

import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Large-$T$ Spectral Limit, Weber Rescaling, and Airy--Weber DDP Matching

This module formalizes Section 4 of Behtash and Kamata (`arXiv:2610.20006v1`):

1. **Finite-period Euclidean motion, Legendre pair, and vacuum winding shift** (Sec. 4.1):
   on-shell Euclidean Lagrangian $L_E = \dot{x}^2 + E$, Legendre pair $(T_\Gamma, S_{E,\Gamma})$,
   Bromwich stationarity, reciprocal derivative $\mathrm{d}S_{E,\Gamma}/\mathrm{d}T = E^*$, and
   vacuum-cycle winding shift $\Delta T_v = -2\pi i \ell_v / \omega_v$.
2. **Large-$T$ logarithmic period inversion, crossover, and Weber rescaling** (Sec. 4.2):
   exact inversion and exponential decay of the logarithmic period model, Airy--Weber crossover
   $T_{\mathrm{AW},\Gamma}$ at $\delta E = \hbar \omega$, exact Weber rescaling for polynomial
   potentials with explicit uniform $O(\sqrt{\hbar})$ remainder, and local turning points.
3. **Airy--Weber reduction, DDP covariance, and fixed-grade time window** (Sec. 4.3--4.4):
   barrier rescaling automorphism $\mathcal{D}_{\mathrm{AW}}$ on `MvPowerSeries (Fin (N - 1)) R`,
   bion-grade preservation (`MvPowerSeries.order`), Airy--Weber DDP covariance
   $\mathcal{D}_{\mathrm{AW}} \circ \mathfrak{S}_0^{\mathrm{DDP,Ai}}
   = \mathfrak{S}_0^{\mathrm{DDP,W}} \circ \mathcal{D}_{\mathrm{AW}}$, and exponential dominance
   of $\exp(S_{I,\min}/\hbar)$ over logarithmic lower scales as $\hbar \to 0^+$.

## Main declarations

* `Papers.arxiv_2610_20006.euclideanLagrangian`, `Papers.arxiv_2610_20006.legendrePeriod`,
  `Papers.arxiv_2610_20006.legendreAction`,
  `Papers.arxiv_2610_20006.integral_euclideanLagrangian_onShell`,
  `Papers.arxiv_2610_20006.integral_euclideanLagrangian_eq_legendreAction`,
  `Papers.arxiv_2610_20006.bromwichPhase`, `Papers.arxiv_2610_20006.vacuumCyclePeriod`,
  `Papers.arxiv_2610_20006.hasDerivAt_legendreAction_along_saddle`,
  `Papers.arxiv_2610_20006.vacuumWinding_periodShift`.
* `Papers.arxiv_2610_20006.logPeriodModel`, `Papers.arxiv_2610_20006.saddleEnergyOffset`,
  `Papers.arxiv_2610_20006.airyWeberCrossover`, `Papers.arxiv_2610_20006.weberRescale`,
  `Papers.arxiv_2610_20006.weberAnhRemainder`,
  `Papers.arxiv_2610_20006.weberRescaled_schrodinger_eq`,
  `Papers.arxiv_2610_20006.weberTurningPoints_iff`.
* `Papers.arxiv_2610_20006.airyToWeberHom`, `Papers.arxiv_2610_20006.order_airyToWeberHom`,
  `Papers.arxiv_2610_20006.ddpActionA_weighted`,
  `Papers.arxiv_2610_20006.airyToWeberHom_ddpActionA`,
  `Papers.arxiv_2610_20006.airyToWeberHom_ddp_QPlus_eq_QMinus_weighted`,
  `Papers.arxiv_2610_20006.tendsto_logScale_div_exp_atZeroRight`,
  `Papers.arxiv_2610_20006.eventually_fixedGrade_window_nonempty`.

## Source correspondence

Corresponds to `arXiv:2610.20006v1`, `ddp_qmi_matching_final_v1.tex`:
- Section 4.1 (`subsec:finiteT_WKB_period`), Eqs. `eq:EuclideanFirstIntegralPhysics`--
  `eq:vacuumWindingShiftPhysics`;
- Section 4.2 (`subsec:largeTWeber`), Eqs. `eq:generalLogPeriodPhysics`--
  `eq:generalAiryWeberCrossoverPhysics`;
- Section 4.3 (`subsec:airyWeberDDP`), Eqs. `eq:generalAWBarrierPhysics`--
  `eq:generalAWDDPCovariancePhysics`;
- Section 4.4 (`sec:fixedGradeLargeT`), Eqs. `eq:splittingScalePhysics`--
  `eq:fixedGradeBreakdownPhysics`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2610_20006

/-! ### Part 1: Finite-period Euclidean motion, Legendre pair, and vacuum winding shift -/

section LegendreMotion

/-- Euclidean Lagrangian $L_E = \frac{1}{2}\dot{x}^2 + V(x)$ along a trajectory $x$. -/
noncomputable def euclideanLagrangian (V x : ℝ → ℝ) (t : ℝ) : ℝ :=
  (1 / 2) * (deriv x t) ^ 2 + V (x t)

theorem euclideanLagrangian_def (V x : ℝ → ℝ) (t : ℝ) :
    euclideanLagrangian V x t = (1 / 2) * (deriv x t) ^ 2 + V (x t) := rfl

/-- On-shell Euclidean Lagrangian from $\frac{1}{2}\dot{x}^2 = V(x) - E$
(`eq:EuclideanFirstIntegralPhysics`, `eq:LegendreActionPhysics`). -/
theorem euclideanLagrangian_onShell {V x : ℝ → ℝ} {E t : ℝ}
    (hfi : (1 / 2) * (deriv x t) ^ 2 = V (x t) - E) :
    euclideanLagrangian V x t = (deriv x t) ^ 2 + E := by
  rw [euclideanLagrangian_def]; linarith

/-- Classical orbit period $T_\Gamma(E) = -\partial_E \Pi_\Gamma(E)$ (`eq:LegendrePeriodPhysics`).
-/
noncomputable def legendrePeriod (P : ℂ → ℂ) (E : ℂ) : ℂ := -deriv P E

theorem legendrePeriod_def (P : ℂ → ℂ) (E : ℂ) : legendrePeriod P E = -deriv P E := rfl

/-- On-shell Euclidean action $S_{E,\Gamma}(T) = \Pi_\Gamma(E) + E T$ (`eq:LegendreActionPhysics`).
-/
def legendreAction (P : ℂ → ℂ) (E T : ℂ) : ℂ := P E + E * T

theorem legendreAction_def (P : ℂ → ℂ) (E T : ℂ) : legendreAction P E T = P E + E * T := rfl

/-- Integral form of the on-shell Euclidean action (`eq:LegendreActionPhysics`):
$\int_0^T L_E(t)\,\mathrm{d}t = \int_0^T \dot{x}(t)^2\,\mathrm{d}t + E T$. -/
theorem integral_euclideanLagrangian_onShell {V x : ℝ → ℝ} {E T : ℝ}
    (hint : IntervalIntegrable (fun t ↦ (deriv x t) ^ 2) MeasureTheory.volume 0 T)
    (hfi : ∀ t ∈ Set.uIcc 0 T, (1 / 2) * (deriv x t) ^ 2 = V (x t) - E) :
    ∫ t in (0 : ℝ)..T, euclideanLagrangian V x t =
      (∫ t in (0 : ℝ)..T, (deriv x t) ^ 2) + E * T := by
  have hcongr :
      ∫ t in (0 : ℝ)..T, euclideanLagrangian V x t =
        ∫ t in (0 : ℝ)..T, ((deriv x t) ^ 2 + E) :=
    intervalIntegral.integral_congr fun t ht ↦ euclideanLagrangian_onShell (hfi t ht)
  rw [hcongr, intervalIntegral.integral_add hint intervalIntegrable_const,
    intervalIntegral.integral_const, smul_eq_mul]
  ring

/-- Identification of the on-shell Euclidean action integral with `legendreAction`
(`eq:LegendreActionPhysics`) when $\int_0^T \dot{x}^2\,\mathrm{d}t = \Pi_\Gamma(E)$. -/
theorem integral_euclideanLagrangian_eq_legendreAction {V x : ℝ → ℝ} {P : ℂ → ℂ} {E T : ℝ}
    (hint : IntervalIntegrable (fun t ↦ (deriv x t) ^ 2) MeasureTheory.volume 0 T)
    (hfi : ∀ t ∈ Set.uIcc 0 T, (1 / 2) * (deriv x t) ^ 2 = V (x t) - E)
    (hP : ((∫ t in (0 : ℝ)..T, (deriv x t) ^ 2 : ℝ) : ℂ) = P (E : ℂ)) :
    ((∫ t in (0 : ℝ)..T, euclideanLagrangian V x t : ℝ) : ℂ) =
      legendreAction P (E : ℂ) (T : ℂ) := by
  rw [integral_euclideanLagrangian_onShell hint hfi, Complex.ofReal_add, Complex.ofReal_mul, hP,
    legendreAction_def]

/-- Bromwich inverse-Laplace phase $T(E - V_{\min}) + \Pi_\Gamma(E)$ (`eq:BromwichOnShell`). -/
def bromwichPhase (P : ℂ → ℂ) (Vmin T E : ℂ) : ℂ := T * (E - Vmin) + P E

theorem bromwichPhase_def (P : ℂ → ℂ) (Vmin T E : ℂ) :
    bromwichPhase P Vmin T E = T * (E - Vmin) + P E := rfl

/-- Algebraic identification of the Bromwich phase with the shifted Legendre action
(`eq:BromwichOnShell`). -/
theorem bromwichPhase_eq_legendreAction_sub (P : ℂ → ℂ) (Vmin T E : ℂ) :
    bromwichPhase P Vmin T E = legendreAction P E T - T * Vmin := by
  rw [bromwichPhase_def, legendreAction_def]; ring

/-- Exponential Bromwich weight factorization (`eq:BromwichOnShell`). -/
theorem exp_neg_bromwichPhase_div (P : ℂ → ℂ) (Vmin T E ℏ : ℂ) :
    Complex.exp (-(bromwichPhase P Vmin T E) / ℏ) =
      Complex.exp (T * Vmin / ℏ) * Complex.exp (-(legendreAction P E T) / ℏ) := by
  rw [bromwichPhase_eq_legendreAction_sub, ← Complex.exp_add]; congr 1; ring

/-- Derivative of the Bromwich phase with respect to energy (`eq:BromwichOnShell`). -/
theorem hasDerivAt_bromwichPhase {P : ℂ → ℂ} {P' Vmin T E : ℂ} (hP : HasDerivAt P P' E) :
    HasDerivAt (fun z ↦ bromwichPhase P Vmin T z) (T + P') E := by
  have hlin : HasDerivAt (fun z ↦ T * (z - Vmin)) T E := by
    simpa [mul_one] using ((hasDerivAt_id E).sub_const Vmin).const_mul T
  change HasDerivAt (fun z ↦ T * (z - Vmin) + P z) (T + P') E
  exact hlin.fun_add hP

/-- Stationarity of the Bromwich phase is equivalent to $T = -\Pi'_\Gamma(E)$
(`eq:LegendrePeriodPhysics`, `eq:BromwichOnShell`). -/
theorem bromwich_stationarity_iff {P : ℂ → ℂ} {P' Vmin T E : ℂ} (hP : HasDerivAt P P' E) :
    deriv (fun z ↦ bromwichPhase P Vmin T z) E = 0 ↔ T = -P' := by
  rw [(hasDerivAt_bromwichPhase (Vmin := Vmin) (T := T) hP).deriv]
  exact add_eq_zero_iff_eq_neg

/-- Stationarity of the Bromwich phase expressed directly in terms of `legendrePeriod`. -/
theorem bromwich_stationarity_iff_legendrePeriod {P : ℂ → ℂ} {Vmin T E : ℂ}
    (hP : DifferentiableAt ℂ P E) :
    deriv (fun z ↦ bromwichPhase P Vmin T z) E = 0 ↔ T = legendrePeriod P E := by
  rw [bromwich_stationarity_iff hP.hasDerivAt, legendrePeriod_def]

/-- Reciprocal Legendre derivative along the saddle $E^*(T)$ with $\Pi'_\Gamma(E^*(T)) = -T$:
$\mathrm{d}S_{E,\Gamma}(T)/\mathrm{d}T = E^*(T)$. -/
theorem hasDerivAt_legendreAction_along_saddle {P E_star : ℂ → ℂ} {E' T : ℂ}
    (hE : HasDerivAt E_star E' T) (hP : HasDerivAt P (-T) (E_star T)) :
    HasDerivAt (fun t ↦ legendreAction P (E_star t) t) (E_star T) T := by
  have hsum : (-T * E') + (E' * T + E_star T * 1) = E_star T := by ring
  change HasDerivAt (fun t ↦ P (E_star t) + E_star t * t) (E_star T) T
  rw [← hsum]
  exact (hP.comp T hE).fun_add (hE.fun_mul (hasDerivAt_id T))

/-- Leading period of a vacuum cycle $\gamma_v$ near a nondegenerate minimum
(`eq:vacuumCycleNearMinimumPhysics`): $\Pi_{\gamma_v}(E) = (2\pi i / \omega_v)(E - V_{\min})$. -/
noncomputable def vacuumCyclePeriod (ω Vmin E : ℂ) : ℂ :=
  (2 * Real.pi * Complex.I / ω) * (E - Vmin)

theorem vacuumCyclePeriod_def (ω Vmin E : ℂ) :
    vacuumCyclePeriod ω Vmin E = (2 * Real.pi * Complex.I / ω) * (E - Vmin) := rfl

/-- Derivative of a WKB period shifted by $\ell \in \mathbb{Z}$ windings around $\gamma_v$
(`eq:vacuumWindingShiftPhysics`). -/
theorem hasDerivAt_add_winding {P : ℂ → ℂ} {P' ω Vmin E : ℂ} (hP : HasDerivAt P P' E)
    (hω : ω ≠ 0) (ℓ : ℤ) :
    HasDerivAt (fun z ↦ P z + ℓ • vacuumCyclePeriod ω Vmin z)
      (P' + (2 * Real.pi * Complex.I * (ℓ : ℂ)) / ω) E := by
  have hv : HasDerivAt (fun z ↦ vacuumCyclePeriod ω Vmin z) (2 * Real.pi * Complex.I / ω) E := by
    simpa [vacuumCyclePeriod_def, mul_one] using
      ((hasDerivAt_id E).sub_const Vmin).const_mul (2 * Real.pi * Complex.I / ω)
  have hfun : (fun z ↦ P z + ℓ • vacuumCyclePeriod ω Vmin z) =
      fun z ↦ P z + (ℓ : ℂ) * vacuumCyclePeriod ω Vmin z := by ext z; simp [zsmul_eq_mul]
  have hmul : (ℓ : ℂ) * (2 * Real.pi * Complex.I / ω) =
      (2 * Real.pi * Complex.I * (ℓ : ℂ)) / ω := by field_simp [hω]
  rw [hfun, ← hmul]
  exact hP.fun_add (hv.const_mul (ℓ : ℂ))

/-- Vacuum cycle winding shift (`eq:vacuumWindingShiftPhysics`): adding $\ell$ windings around
$\gamma_v$ shifts `legendrePeriod` by $-2\pi i \ell / \omega$. -/
theorem vacuumWinding_periodShift {P : ℂ → ℂ} {ω Vmin E : ℂ}
    (hP : DifferentiableAt ℂ P E) (hω : ω ≠ 0) (ℓ : ℤ) :
    legendrePeriod (fun z ↦ P z + ℓ • vacuumCyclePeriod ω Vmin z) E =
      legendrePeriod P E + -((2 * Real.pi * Complex.I * (ℓ : ℂ)) / ω) := by
  rw [legendrePeriod_def, legendrePeriod_def,
    (hasDerivAt_add_winding (ω := ω) (Vmin := Vmin) hP.hasDerivAt hω ℓ).deriv]
  ring

end LegendreMotion

/-! ### Part 2: Large-$T$ logarithmic period inversion, crossover, and Weber rescaling -/

section LargeTWeberScaling

/-- Leading large-period logarithmic model $T_\Gamma(\delta E) = \kappa \log(E_\Gamma / \delta E)
+ c$ (`eq:generalLogPeriodPhysics`). -/
noncomputable def logPeriodModel (κ E_Γ c δE : ℝ) : ℝ := κ * Real.log (E_Γ / δE) + c

theorem logPeriodModel_def (κ E_Γ c δE : ℝ) :
    logPeriodModel κ E_Γ c δE = κ * Real.log (E_Γ / δE) + c := rfl

/-- Inverted saddle energy offset $(E_\Gamma e^{c / \kappa}) e^{-T / \kappa}$
(`eq:generalSaddleApproachPhysics`). -/
noncomputable def saddleEnergyOffset (κ E_Γ c T : ℝ) : ℝ :=
  (E_Γ * Real.exp (c / κ)) * Real.exp (-T / κ)

theorem saddleEnergyOffset_def (κ E_Γ c T : ℝ) :
    saddleEnergyOffset κ E_Γ c T = (E_Γ * Real.exp (c / κ)) * Real.exp (-T / κ) := rfl

/-- Exact inversion of the logarithmic period model (`eq:generalLogPeriodPhysics`,
`eq:generalSaddleApproachPhysics`). -/
theorem logPeriodModel_saddleEnergyOffset {κ E_Γ : ℝ} (hκ : 0 < κ) (hE : 0 < E_Γ) (c T : ℝ) :
    0 < saddleEnergyOffset κ E_Γ c T ∧
      logPeriodModel κ E_Γ c (saddleEnergyOffset κ E_Γ c T) = T := by
  refine ⟨by rw [saddleEnergyOffset_def]; positivity, ?_⟩
  rw [logPeriodModel_def, saddleEnergyOffset_def]
  have hrat : E_Γ / ((E_Γ * Real.exp (c / κ)) * Real.exp (-T / κ)) =
      Real.exp ((T - c) / κ) := by
    have hexp : Real.exp (c / κ) * Real.exp (-T / κ) = Real.exp ((c - T) / κ) := by
      rw [← Real.exp_add]; congr 1; ring
    rw [mul_assoc, hexp, div_mul_eq_div_div, div_self hE.ne', one_div, ← Real.exp_neg]
    congr 1; ring
  rw [hrat, Real.log_exp]; field_simp [hκ.ne']; ring

/-- Uniqueness of the positive solution $\delta E > 0$ to `logPeriodModel κ E_Γ c δE = T`. -/
theorem eq_saddleEnergyOffset_of_logPeriodModel_eq {κ E_Γ c δE T : ℝ}
    (hδE : 0 < δE) (hκ : κ ≠ 0) (hE : 0 < E_Γ) (hT : logPeriodModel κ E_Γ c δE = T) :
    δE = saddleEnergyOffset κ E_Γ c T := by
  rw [logPeriodModel_def] at hT
  have hlog : Real.log (E_Γ / δE) = (T - c) / κ := by field_simp [hκ]; linarith
  have hrat : E_Γ / δE = Real.exp ((T - c) / κ) := by
    rw [← Real.exp_log (div_pos hE hδE), hlog]
  rw [saddleEnergyOffset_def, mul_assoc, ← Real.exp_add]
  have hδE_eq : δE = E_Γ * Real.exp (-((T - c) / κ)) := by
    rw [Real.exp_neg, ← div_eq_mul_inv, ← hrat, div_div_cancel₀ hE.ne']
  rw [hδE_eq]; congr 2; ring

/-- Exponential approach of the saddle offset to $0$ as $T \to \infty$
(`eq:generalSaddleApproachPhysics`). -/
theorem tendsto_saddleEnergyOffset_atTop {κ : ℝ} (hκ : 0 < κ) (E_Γ c : ℝ) :
    Filter.Tendsto (saddleEnergyOffset κ E_Γ c) Filter.atTop (nhds 0) := by
  have hneg : Filter.Tendsto (fun T : ℝ ↦ -T / κ) Filter.atTop Filter.atBot :=
    (Filter.tendsto_neg_atTop_atBot.comp
      (Filter.Tendsto.atTop_div_const hκ Filter.tendsto_id)).congr fun T ↦ (neg_div κ T).symm
  have hmul := (Real.tendsto_exp_atBot.comp hneg).const_mul (E_Γ * Real.exp (c / κ))
  rw [mul_zero] at hmul
  exact hmul.congr fun T ↦ (saddleEnergyOffset_def κ E_Γ c T).symm

/-- Airy--Weber crossover time $T_{\mathrm{AW},\Gamma} = \kappa \log(E_\Gamma / (\hbar \omega))
+ c$ (`eq:generalAiryWeberCrossoverPhysics`). -/
noncomputable def airyWeberCrossover (κ E_Γ c ω ℏ : ℝ) : ℝ :=
  κ * Real.log (E_Γ / (ℏ * ω)) + c

theorem airyWeberCrossover_def (κ E_Γ c ω ℏ : ℝ) :
    airyWeberCrossover κ E_Γ c ω ℏ = κ * Real.log (E_Γ / (ℏ * ω)) + c := rfl

/-- At the Airy--Weber crossover time, the saddle offset equals $\hbar \omega$
(`eq:generalAiryWeberCrossoverPhysics`). -/
theorem saddleEnergyOffset_at_crossover {κ E_Γ ω ℏ : ℝ}
    (hκ : 0 < κ) (hE : 0 < E_Γ) (hω : 0 < ω) (hℏ : 0 < ℏ) (c : ℝ) :
    saddleEnergyOffset κ E_Γ c (airyWeberCrossover κ E_Γ c ω ℏ) = ℏ * ω :=
  (eq_saddleEnergyOffset_of_logPeriodModel_eq (mul_pos hℏ hω) hκ.ne' hE rfl).symm

/-- Local Weber-rescaled wavefunction $\psi(x) = \varphi((x - x_v) / \sqrt{\hbar})$
(`eq:WeberScalingPhysics`). -/
noncomputable def weberRescale (x_v ℏ : ℝ) (φ : ℝ → ℝ) (x : ℝ) : ℝ :=
  φ ((x - x_v) / Real.sqrt ℏ)

theorem weberRescale_def (x_v ℏ : ℝ) (φ : ℝ → ℝ) (x : ℝ) :
    weberRescale x_v ℏ φ x = φ ((x - x_v) / Real.sqrt ℏ) := rfl

/-- Evaluation of `weberRescale` at $x = x_v + \sqrt{\hbar}\,y$ recovers $\varphi(y)$. -/
theorem weberRescale_eval (x_v y : ℝ) {ℏ : ℝ} (hℏ : 0 < ℏ) (φ : ℝ → ℝ) :
    weberRescale x_v ℏ φ (x_v + Real.sqrt ℏ * y) = φ y := by
  have hs : Real.sqrt ℏ ≠ 0 := (Real.sqrt_pos.mpr hℏ).ne'
  rw [weberRescale_def]; congr 1; field_simp [hs]; ring

private theorem deriv_comp_sub_div (f : ℝ → ℝ) (a : ℝ) {s : ℝ} (hs : s ≠ 0) (x : ℝ) :
    deriv (fun t ↦ f ((t - a) / s)) x = (1 / s) * deriv f ((x - a) / s) := by
  by_cases hf : DifferentiableAt ℝ f ((x - a) / s)
  · have hcomp : HasDerivAt (fun t ↦ f ((t - a) / s)) (deriv f ((x - a) / s) * (1 / s)) x :=
      hf.hasDerivAt.comp x (((hasDerivAt_id x).sub_const a).div_const s)
    rw [hcomp.deriv, mul_comm]
  · have hnot : ¬ DifferentiableAt ℝ (fun t ↦ f ((t - a) / s)) x := by
      intro hcomp
      have hx : a + s * ((x - a) / s) = x := by field_simp [hs]; ring
      have hinv : DifferentiableAt ℝ (fun u ↦ a + s * u) ((x - a) / s) :=
        (differentiableAt_id.const_mul s).const_add a
      have hback : DifferentiableAt ℝ ((fun t ↦ f ((t - a) / s)) ∘ fun u ↦ a + s * u)
          ((x - a) / s) := (hx ▸ hcomp).comp ((x - a) / s) hinv
      have heq : ((fun t ↦ f ((t - a) / s)) ∘ fun u ↦ a + s * u) = f := by
        ext u; simp only [Function.comp_apply]; congr 1; field_simp [hs]; ring
      exact hf (heq ▸ hback)
    rw [deriv_zero_of_not_differentiableAt hnot, deriv_zero_of_not_differentiableAt hf, mul_zero]

/-- Pointwise first derivative of `weberRescale` from `HasDerivAt φ φ' y`. -/
theorem hasDerivAt_weberRescale {φ : ℝ → ℝ} {φ' x_v y ℏ : ℝ}
    (hℏ : 0 < ℏ) (hφ : HasDerivAt φ φ' y) :
    HasDerivAt (weberRescale x_v ℏ φ) (φ' / Real.sqrt ℏ) (x_v + Real.sqrt ℏ * y) := by
  have hs : Real.sqrt ℏ ≠ 0 := (Real.sqrt_pos.mpr hℏ).ne'
  have hy : ((x_v + Real.sqrt ℏ * y) - x_v) / Real.sqrt ℏ = y := by field_simp [hs]; ring
  have hcomp : HasDerivAt (weberRescale x_v ℏ φ) (φ' * (1 / Real.sqrt ℏ))
      (x_v + Real.sqrt ℏ * y) :=
    (hy.symm ▸ hφ).comp (x_v + Real.sqrt ℏ * y)
      (((hasDerivAt_id _).sub_const x_v).div_const (Real.sqrt ℏ))
  simpa only [mul_one_div] using hcomp

/-- Pointwise second derivative of `weberRescale` from `HasDerivAt (deriv φ) φ'' y`. -/
theorem hasDerivAt_deriv_weberRescale {φ : ℝ → ℝ} {φ'' x_v y ℏ : ℝ}
    (hℏ : 0 < ℏ) (hφ'' : HasDerivAt (deriv φ) φ'' y) :
    HasDerivAt (deriv (weberRescale x_v ℏ φ)) (φ'' / ℏ) (x_v + Real.sqrt ℏ * y) := by
  have hs : Real.sqrt ℏ ≠ 0 := (Real.sqrt_pos.mpr hℏ).ne'
  have hy : ((x_v + Real.sqrt ℏ * y) - x_v) / Real.sqrt ℏ = y := by field_simp [hs]; ring
  have hfun : deriv (weberRescale x_v ℏ φ) =
      fun x ↦ (1 / Real.sqrt ℏ) * deriv φ ((x - x_v) / Real.sqrt ℏ) := by
    ext x; exact deriv_comp_sub_div φ x_v hs x
  rw [hfun]
  have hcomp := ((hy.symm ▸ hφ'').comp (x_v + Real.sqrt ℏ * y)
    (((hasDerivAt_id _).sub_const x_v).div_const (Real.sqrt ℏ))).const_mul (1 / Real.sqrt ℏ)
  have hval : (1 / Real.sqrt ℏ) * (φ'' * (1 / Real.sqrt ℏ)) = φ'' / ℏ := by
    rw [show (1 / Real.sqrt ℏ) * (φ'' * (1 / Real.sqrt ℏ)) =
      φ'' / (Real.sqrt ℏ * Real.sqrt ℏ) by ring, Real.mul_self_sqrt hℏ.le]
  rwa [hval] at hcomp

/-- Exact kinetic-operator rescaling under $x = x_v + \sqrt{\hbar}\,y$
(`eq:WeberScalingPhysics`, `eq:LocalWeberEquationPhysics`). -/
theorem weberRescaled_kinetic (φ : ℝ → ℝ) (x_v y : ℝ) {ℏ : ℝ} (hℏ : 0 < ℏ)
    (hφ : ContDiffAt ℝ 2 φ y) :
    -(ℏ ^ 2 / 2) * deriv (deriv (weberRescale x_v ℏ φ)) (x_v + Real.sqrt ℏ * y) =
      ℏ * (-(1 / 2) * deriv (deriv φ) y) := by
  have hφ2 : DifferentiableAt ℝ (deriv φ) y :=
    (hφ.derivWithin (m := 1) (by norm_num)).differentiableAt one_ne_zero
  rw [(hasDerivAt_deriv_weberRescale hℏ hφ2.hasDerivAt).deriv]
  field_simp [hℏ.ne']

/-- Explicit anharmonic remainder $\sum_{k \ge 3} c_k s^{k-3} y^k$ built from the degree-$\ge 3$
coefficients of `Polynomial.taylor x_v V` (`eq:LocalWeberEquationPhysics`). -/
noncomputable def weberAnhRemainder (V : Polynomial ℝ) (x_v s y : ℝ) : ℝ :=
  ∑ k ∈ (Polynomial.taylor x_v V).support.filter (3 ≤ ·),
    (Polynomial.taylor x_v V).coeff k * s ^ (k - 3) * y ^ k

theorem weberAnhRemainder_def (V : Polynomial ℝ) (x_v s y : ℝ) :
    weberAnhRemainder V x_v s y =
      ∑ k ∈ (Polynomial.taylor x_v V).support.filter (3 ≤ ·),
        (Polynomial.taylor x_v V).coeff k * s ^ (k - 3) * y ^ k := rfl

private theorem polynomial_eval_shift_eq (V : Polynomial ℝ) (x_v s y : ℝ) :
    V.eval (x_v + s * y) =
      V.eval x_v + (Polynomial.derivative V).eval x_v * (s * y) +
        (1 / 2) * (Polynomial.derivative (Polynomial.derivative V)).eval x_v * (s * y) ^ 2 +
        s ^ 3 * weberAnhRemainder V x_v s y := by
  set P := Polynomial.taylor x_v V
  have hc2 : P.coeff 2 = (1 / 2) * (Polynomial.derivative (Polynomial.derivative V)).eval x_v := by
    have h2 : (2 : ℕ).factorial • Polynomial.hasseDeriv 2 V =
        Polynomial.derivative (Polynomial.derivative V) := by
      simpa [Function.iterate_succ, Function.iterate_zero] using
        congrFun (Polynomial.factorial_smul_hasseDeriv (R := ℝ) 2) V
    have hev := congrArg (Polynomial.eval x_v) h2
    simp only [nsmul_eq_mul, Nat.factorial_two, Nat.cast_ofNat, Polynomial.eval_mul,
      Polynomial.eval_ofNat] at hev
    rw [show P.coeff 2 = (Polynomial.hasseDeriv 2 V).eval x_v from Polynomial.taylor_coeff x_v V 2]
    linarith
  have heval : V.eval (x_v + s * y) = P.eval (s * y) := by rw [Polynomial.taylor_eval, add_comm]
  rw [heval, Polynomial.eval_eq_sum, Polynomial.sum_def,
    ← Finset.sum_filter_add_sum_filter_not P.support (fun k ↦ 3 ≤ k)]
  have hhi : ∑ k ∈ P.support.filter (3 ≤ ·), P.coeff k * (s * y) ^ k =
      s ^ 3 * weberAnhRemainder V x_v s y := by
    rw [weberAnhRemainder_def, Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk ↦ ?_
    have hk3 : 3 ≤ k := (Finset.mem_filter.mp hk).2
    rw [mul_pow, ← mul_assoc, ← mul_assoc, mul_left_comm (s ^ 3), ← pow_add,
      Nat.add_sub_of_le hk3]
  have hlo : ∑ k ∈ P.support.filter (fun k ↦ ¬ 3 ≤ k), P.coeff k * (s * y) ^ k =
      P.coeff 0 * (s * y) ^ 0 + P.coeff 1 * (s * y) ^ 1 + P.coeff 2 * (s * y) ^ 2 := by
    have hsub : P.support.filter (fun k ↦ ¬ 3 ≤ k) ⊆ Finset.range 3 := fun k hk ↦
      Finset.mem_range.mpr (Nat.lt_of_not_ge (Finset.mem_filter.mp hk).2)
    rw [Finset.sum_subset hsub]
    · simp [Finset.sum_range_succ, add_assoc]
    · intro k hk hnot
      have hnotSupp : k ∉ P.support := fun hs ↦
        hnot (Finset.mem_filter.mpr ⟨hs, Nat.not_le.mpr (Finset.mem_range.mp hk)⟩)
      rw [Polynomial.notMem_support_iff.mp hnotSupp, zero_mul]
  rw [hhi, hlo, show P.coeff 0 = V.eval x_v from Polynomial.taylor_coeff_zero x_v V,
    show P.coeff 1 = (Polynomial.derivative V).eval x_v from Polynomial.taylor_coeff_one x_v V, hc2]
  ring

/-- Exact potential Taylor expansion around a nondegenerate minimum $x_v$
(`eq:LocalWeberEquationPhysics`). -/
theorem weberPotential_taylor_eq (V : Polynomial ℝ) {x_v Vmin ω ε y ℏ : ℝ}
    (hℏ : 0 < ℏ) (hV0 : V.eval x_v = Vmin)
    (hV1 : (Polynomial.derivative V).eval x_v = 0)
    (hV2 : (Polynomial.derivative (Polynomial.derivative V)).eval x_v = ω ^ 2) :
    (V.eval (x_v + Real.sqrt ℏ * y) - (Vmin + ℏ * ε)) / ℏ =
      (1 / 2) * ω ^ 2 * y ^ 2 - ε +
        Real.sqrt ℏ * weberAnhRemainder V x_v (Real.sqrt ℏ) y := by
  rw [polynomial_eval_shift_eq V x_v (Real.sqrt ℏ) y, hV0, hV1, hV2]
  have hsq : (Real.sqrt ℏ) ^ 2 = ℏ := Real.sq_sqrt hℏ.le
  have hcube : (Real.sqrt ℏ) ^ 3 = ℏ * Real.sqrt ℏ := by rw [pow_succ, hsq]
  rw [mul_pow, hsq, hcube]; field_simp [hℏ.ne']; ring

/-- Uniform $O(\sqrt{\hbar})$ bound for the anharmonic remainder on every compact interval
$[-M, M]$ for $0 \le \hbar \le 1$ (`eq:LocalWeberEquationPhysics`). -/
theorem weberAnhRemainder_bound_on_compact (V : Polynomial ℝ) (x_v : ℝ) {M : ℝ} (hM : 0 ≤ M) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ℏ y : ℝ, 0 ≤ ℏ → ℏ ≤ 1 → |y| ≤ M →
      |Real.sqrt ℏ * weberAnhRemainder V x_v (Real.sqrt ℏ) y| ≤ C * Real.sqrt ℏ := by
  refine ⟨∑ k ∈ (Polynomial.taylor x_v V).support.filter (3 ≤ ·),
      |(Polynomial.taylor x_v V).coeff k| * M ^ k,
    Finset.sum_nonneg fun k _ ↦ mul_nonneg (abs_nonneg _) (pow_nonneg hM k), ?_⟩
  intro ℏ y _ hℏ1 hy
  have hs0 : 0 ≤ Real.sqrt ℏ := Real.sqrt_nonneg ℏ
  have hs1 : Real.sqrt ℏ ≤ 1 := by simpa using Real.sqrt_le_sqrt hℏ1
  rw [abs_mul, abs_of_nonneg hs0, mul_comm (Real.sqrt ℏ)]
  refine mul_le_mul_of_nonneg_right ?_ hs0
  rw [weberAnhRemainder_def]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun k _ ↦ ?_)
  rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_of_nonneg hs0]
  have hspow : (Real.sqrt ℏ) ^ (k - 3) ≤ 1 := pow_le_one₀ hs0 hs1
  have hypow : |y| ^ k ≤ M ^ k := pow_le_pow_left₀ (abs_nonneg y) hy k
  calc
    |(Polynomial.taylor x_v V).coeff k| * (Real.sqrt ℏ) ^ (k - 3) * |y| ^ k
      ≤ |(Polynomial.taylor x_v V).coeff k| * 1 * M ^ k := by gcongr
    _ = |(Polynomial.taylor x_v V).coeff k| * M ^ k := by rw [mul_one]

/-- Exact Weber-rescaled Schrödinger equation for any polynomial potential $V$ around a
nondegenerate minimum $x_v$ (`eq:WeberScalingPhysics`, `eq:LocalWeberEquationPhysics`). -/
theorem weberRescaled_schrodinger_eq (V : Polynomial ℝ) (φ : ℝ → ℝ)
    {x_v Vmin ω ε y ℏ : ℝ} (hℏ : 0 < ℏ) (hφ : ContDiffAt ℝ 2 φ y)
    (hV0 : V.eval x_v = Vmin)
    (hV1 : (Polynomial.derivative V).eval x_v = 0)
    (hV2 : (Polynomial.derivative (Polynomial.derivative V)).eval x_v = ω ^ 2) :
    (-(ℏ ^ 2 / 2) * deriv (deriv (weberRescale x_v ℏ φ)) (x_v + Real.sqrt ℏ * y) +
        (V.eval (x_v + Real.sqrt ℏ * y) - (Vmin + ℏ * ε)) * φ y) / ℏ =
      (-(1 / 2) * deriv (deriv φ) y + ((1 / 2) * ω ^ 2 * y ^ 2 - ε) * φ y) +
        Real.sqrt ℏ * weberAnhRemainder V x_v (Real.sqrt ℏ) y * φ y := by
  rw [add_div, weberRescaled_kinetic φ x_v y hℏ hφ, mul_div_cancel_left₀ _ hℏ.ne',
    mul_div_right_comm, weberPotential_taylor_eq V hℏ hV0 hV1 hV2]
  ring

/-- Local turning-point locus:
$\frac{1}{2}\omega^2 y^2 = \epsilon \iff y = \pm\sqrt{2\epsilon}/\omega$. -/
theorem weberTurningPoints_iff {ω ε y : ℝ} (hω : 0 < ω) (hε : 0 ≤ ε) :
    (1 / 2) * ω ^ 2 * y ^ 2 = ε ↔
      y = Real.sqrt (2 * ε) / ω ∨ y = -(Real.sqrt (2 * ε) / ω) := by
  have hsq : (1 / 2) * ω ^ 2 * y ^ 2 = ε ↔ (ω * y) ^ 2 = (Real.sqrt (2 * ε)) ^ 2 := by
    rw [Real.sq_sqrt (by linarith : 0 ≤ 2 * ε)]; constructor <;> intro h <;> linarith
  rw [hsq, sq_eq_sq_iff_eq_or_eq_neg]
  have hne : ω ≠ 0 := hω.ne'
  constructor
  · rintro (h | h)
    · left; field_simp [hne]; linarith
    · right; field_simp [hne]; linarith
  · rintro (rfl | rfl)
    · left; field_simp [hne]
    · right; field_simp [hne]

end LargeTWeberScaling

/-! ### Part 3: Airy--Weber barrier reduction, DDP covariance, and fixed-grade time window -/

section AiryWeberDDP

variable {R : Type*} [CommRing R]

/-- Coefficientwise action of the Airy-to-Weber barrier rescaling $\mathcal{D}_{\mathrm{AW}}$
sending $B_e \mapsto U_e B_e$ (`eq:generalAWBarrierPhysics`). -/
def airyToWeberFun {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (f : MvPowerSeries (Fin (N - 1)) R) : MvPowerSeries (Fin (N - 1)) R :=
  fun d ↦ (∏ e : Fin (N - 1), (U e : R) ^ d e) * MvPowerSeries.coeff d f

theorem airyToWeberFun_def {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (f : MvPowerSeries (Fin (N - 1)) R) (d : Fin (N - 1) →₀ ℕ) :
    MvPowerSeries.coeff d (airyToWeberFun U f) =
      (∏ e : Fin (N - 1), (U e : R) ^ d e) * MvPowerSeries.coeff d f := rfl

/-- Airy-to-Weber barrier rescaling ring automorphism $\mathcal{D}_{\mathrm{AW}}$ on
`MvPowerSeries (Fin (N - 1)) R` sending $B_e \mapsto U_e B_e$ (`eq:generalAWBarrierPhysics`). -/
def airyToWeberHom {N : ℕ} (U : Fin (N - 1) → Rˣ) :
    MvPowerSeries (Fin (N - 1)) R →+* MvPowerSeries (Fin (N - 1)) R where
  toFun := airyToWeberFun U
  map_one' := by
    apply MvPowerSeries.ext; intro d
    rw [airyToWeberFun_def, MvPowerSeries.coeff_one]; split_ifs with hd
    · subst hd; simp
    · simp
  map_zero' := by
    apply MvPowerSeries.ext; intro d; rw [airyToWeberFun_def, map_zero, mul_zero]
  map_add' f g := by
    apply MvPowerSeries.ext; intro d
    simp only [airyToWeberFun_def, map_add, mul_add]
  map_mul' f g := by
    apply MvPowerSeries.ext; intro d
    rw [airyToWeberFun_def, MvPowerSeries.coeff_mul, MvPowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun p hp ↦ ?_
    rw [Finset.mem_antidiagonal] at hp
    have hprod : (∏ e : Fin (N - 1), (U e : R) ^ d e) =
        (∏ e : Fin (N - 1), (U e : R) ^ p.1 e) * (∏ e : Fin (N - 1), (U e : R) ^ p.2 e) := by
      simp only [← hp, Finsupp.coe_add, Pi.add_apply, pow_add, Finset.prod_mul_distrib]
    rw [hprod, airyToWeberFun_def, airyToWeberFun_def]; ring

theorem coeff_airyToWeberHom {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (f : MvPowerSeries (Fin (N - 1)) R) (d : Fin (N - 1) →₀ ℕ) :
    MvPowerSeries.coeff d (airyToWeberHom U f) =
      (∏ e : Fin (N - 1), (U e : R) ^ d e) * MvPowerSeries.coeff d f := rfl

@[simp]
theorem airyToWeberHom_C {N : ℕ} (U : Fin (N - 1) → Rˣ) (r : R) :
    airyToWeberHom U (MvPowerSeries.C r) = MvPowerSeries.C r := by
  ext d; rw [coeff_airyToWeberHom, MvPowerSeries.coeff_C]
  split_ifs with hd
  · subst hd; simp
  · simp

@[simp]
theorem airyToWeberHom_X {N : ℕ} (U : Fin (N - 1) → Rˣ) (e : Fin (N - 1)) :
    airyToWeberHom U (MvPowerSeries.X e) = MvPowerSeries.C (U e : R) * MvPowerSeries.X e := by
  ext d; rw [coeff_airyToWeberHom, MvPowerSeries.coeff_C_mul, MvPowerSeries.coeff_X]
  split_ifs with hd
  · subst hd
    rw [Finset.prod_eq_single e (fun i _ hne ↦ by simp [Finsupp.single_eq_of_ne hne])
      (fun h ↦ absurd (Finset.mem_univ e) h)]
    simp
  · simp

/-- `airyToWeberHom U` composed with `airyToWeberHom (fun e ↦ (U e)⁻¹)` is the identity. -/
theorem airyToWeberHom_comp_inv {N : ℕ} (U : Fin (N - 1) → Rˣ) :
    (airyToWeberHom U).comp (airyToWeberHom (fun e ↦ (U e)⁻¹)) =
      RingHom.id (MvPowerSeries (Fin (N - 1)) R) := by
  ext f d
  simp only [RingHom.comp_apply, RingHom.id_apply, coeff_airyToWeberHom, ← mul_assoc,
    ← Finset.prod_mul_distrib, ← mul_pow, Units.mul_inv, one_pow, Finset.prod_const_one, one_mul]

/-- The Airy-to-Weber barrier rescaling packaged as a ring automorphism `≃+*`. -/
def airyToWeberEquiv {N : ℕ} (U : Fin (N - 1) → Rˣ) :
    MvPowerSeries (Fin (N - 1)) R ≃+* MvPowerSeries (Fin (N - 1)) R where
  toFun := airyToWeberHom U
  invFun := airyToWeberHom (fun e ↦ (U e)⁻¹)
  left_inv f := by
    simpa [inv_inv] using RingHom.congr_fun (airyToWeberHom_comp_inv (fun e ↦ (U e)⁻¹)) f
  right_inv f := RingHom.congr_fun (airyToWeberHom_comp_inv U) f
  map_mul' := map_mul (airyToWeberHom U)
  map_add' := map_add (airyToWeberHom U)

theorem airyToWeberEquiv_def {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (f : MvPowerSeries (Fin (N - 1)) R) :
    airyToWeberEquiv U f = airyToWeberHom U f := rfl

/-- Action of $\mathcal{D}_{\mathrm{AW}}$ on any barrier monomial $\prod_e B_e^{k_e}$
(`eq:generalAWGradePhysics`). -/
theorem airyToWeberHom_monomial {N : ℕ} (U : Fin (N - 1) → Rˣ) (k : Fin (N - 1) → ℕ) :
    airyToWeberHom U
        (∏ e : Fin (N - 1), (MvPowerSeries.X e : MvPowerSeries (Fin (N - 1)) R) ^ k e) =
      (∏ e : Fin (N - 1), (U e : R) ^ k e) •
        ∏ e : Fin (N - 1), (MvPowerSeries.X e : MvPowerSeries (Fin (N - 1)) R) ^ k e := by
  rw [map_prod]
  simp_rw [map_pow, airyToWeberHom_X, mul_pow, ← map_pow]
  rw [Finset.prod_mul_distrib, ← map_prod, MvPowerSeries.smul_eq_C_mul]

/-- **Exact bion-grade preservation (`eq:generalAWGradePhysics`)**: `airyToWeberHom U` preserves
`MvPowerSeries.order` identically. -/
theorem order_airyToWeberHom {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (f : MvPowerSeries (Fin (N - 1)) R) :
    f.order = (airyToWeberHom U f).order := by
  refine le_antisymm ?_ ?_
  · refine MvPowerSeries.le_order fun d hd ↦ ?_
    rw [coeff_airyToWeberHom, MvPowerSeries.coeff_of_lt_order hd, mul_zero]
  · refine MvPowerSeries.le_order fun d hd ↦ ?_
    have h0 := MvPowerSeries.coeff_of_lt_order hd
    rw [coeff_airyToWeberHom] at h0
    have hu : IsUnit (∏ e : Fin (N - 1), (U e : R) ^ d e) :=
      Finset.prod_induction _ IsUnit (fun _ _ ha hb ↦ ha.mul hb) isUnit_one
        fun e _ ↦ (U e).isUnit.pow (d e)
    exact hu.mul_right_eq_zero.mp h0

/-- The formal unit $1 + U_e B_e$ in `MvPowerSeries (Fin (N - 1)) R`. -/
noncomputable def oneAddWeberBarrierUnit {N : ℕ} (U : Fin (N - 1) → Rˣ) (e : Fin (N - 1)) :
    (MvPowerSeries (Fin (N - 1)) R)ˣ :=
  (MvPowerSeries.isUnit_iff_constantCoeff.mpr (by
    simp : IsUnit (MvPowerSeries.constantCoeff
      (1 + MvPowerSeries.C (U e : R) * MvPowerSeries.X e)))).unit

@[simp]
theorem oneAddWeberBarrierUnit_val {N : ℕ} (U : Fin (N - 1) → Rˣ) (e : Fin (N - 1)) :
    (oneAddWeberBarrierUnit U e).val = 1 + MvPowerSeries.C (U e : R) * MvPowerSeries.X e :=
  IsUnit.unit_spec _

/-- Weber-dressed DDP action $\mathfrak{S}_0^{\mathrm{DDP,W}}[A_v]
= A_v [(1 + U_{v-1} B_{v-1})(1 + U_v B_v)]^{(-1)^v}$ (`eq:generalAWDDPCovariancePhysics`). -/
noncomputable def ddpActionA_weighted {N : ℕ} (U : Fin (N - 1) → Rˣ) (A : Fin N → R) (v : Fin N) :
    MvPowerSeries (Fin (N - 1)) R :=
  let uL := if h : 0 < v.val then oneAddWeberBarrierUnit U ⟨v.val - 1, by omega⟩ else 1
  let uR := if h : v.val < N - 1 then oneAddWeberBarrierUnit U ⟨v.val, h⟩ else 1
  MvPowerSeries.C (A v) * ((uL * uR) ^ (wellParitySign v)).val

theorem ddpActionA_weighted_def {N : ℕ} (U : Fin (N - 1) → Rˣ) (A : Fin N → R) (v : Fin N) :
    ddpActionA_weighted U A v =
      MvPowerSeries.C (A v) *
        (((if h : 0 < v.val then oneAddWeberBarrierUnit U ⟨v.val - 1, by omega⟩ else 1) *
          (if h : v.val < N - 1 then oneAddWeberBarrierUnit U ⟨v.val, h⟩ else 1)) ^
          (wellParitySign v)).val := rfl

private theorem unitsMap_airyToWeberHom_oneAddBarrierUnit {N : ℕ} (U : Fin (N - 1) → Rˣ)
    (e : Fin (N - 1)) :
    Units.map (airyToWeberHom U).toMonoidHom (oneAddBarrierUnit e) =
      oneAddWeberBarrierUnit U e := by
  apply Units.ext
  change airyToWeberHom U (oneAddBarrierUnit e).val = (oneAddWeberBarrierUnit U e).val
  rw [oneAddBarrierUnit_val, map_add, map_one, airyToWeberHom_X, oneAddWeberBarrierUnit_val]

/-- **Airy--Weber DDP covariance on perturbative symbols (`eq:generalAWDDPCovariancePhysics`)**:
$\mathcal{D}_{\mathrm{AW}}(\mathfrak{S}_0^{\mathrm{DDP,Ai}}[A_v])
= \mathfrak{S}_0^{\mathrm{DDP,W}}[A_v]$. -/
theorem airyToWeberHom_ddpActionA {N : ℕ} (U : Fin (N - 1) → Rˣ) (A : Fin N → R) (v : Fin N) :
    airyToWeberHom U (ddpActionA A v) = ddpActionA_weighted U A v := by
  have hL : Units.map (airyToWeberHom U).toMonoidHom (leftBarrierUnit v) =
      if h : 0 < v.val then oneAddWeberBarrierUnit U ⟨v.val - 1, by omega⟩ else 1 := by
    rw [leftBarrierUnit_def]; split_ifs with h
    · exact unitsMap_airyToWeberHom_oneAddBarrierUnit U ⟨v.val - 1, by omega⟩
    · simp
  have hR : Units.map (airyToWeberHom U).toMonoidHom (rightBarrierUnit v) =
      if h : v.val < N - 1 then oneAddWeberBarrierUnit U ⟨v.val, h⟩ else 1 := by
    rw [rightBarrierUnit_def]; split_ifs with h
    · exact unitsMap_airyToWeberHom_oneAddBarrierUnit U ⟨v.val, h⟩
    · simp
  have hU : Units.map (airyToWeberHom U).toMonoidHom (ddpUnitFactor v) =
      ((if h : 0 < v.val then oneAddWeberBarrierUnit U ⟨v.val - 1, by omega⟩ else 1) *
        (if h : v.val < N - 1 then oneAddWeberBarrierUnit U ⟨v.val, h⟩ else 1)) ^
        (wellParitySign v) := by
    rw [ddpUnitFactor_def, map_zpow, map_mul, hL, hR]
  rw [ddpActionA_def, ddpActionA_weighted_def, map_mul, airyToWeberHom_C]
  exact congrArg (MvPowerSeries.C (A v) * ·) (congrArg Units.val hU)

/-- Ring-homomorphism naturality of the lateral quantization function $Q_N^\pm$. -/
theorem map_lateralQuantFunc {R₁ R₂ : Type*} [CommSemiring R₁] [CommSemiring R₂]
    (φ : R₁ →+* R₂) {N : ℕ} (σ : Lateral) (A : Fin N → R₁) (B : Fin (N - 1) → R₁) :
    φ (lateralQuantFunc σ A B) = lateralQuantFunc σ (φ ∘ A) (φ ∘ B) := by
  rw [lateralQuantFunc_def, lateralQuantFunc_def, map_sum]
  refine Finset.sum_congr rfl fun S _ ↦ ?_
  simp only [map_mul, map_prod, map_add, map_one, Function.comp_apply]
  congr 2
  refine Finset.prod_congr rfl fun v _ ↦ ?_
  simp only [lateralWellFactor_def, apply_ite φ, map_one, Function.comp_apply]

/-- Commutation $\mathcal{D}_{\mathrm{AW}}(\mathfrak{S}_0^{\mathrm{DDP,Ai}}[Q_N^+])
= \mathfrak{S}_0^{\mathrm{DDP,W}}[\mathcal{D}_{\mathrm{AW}}[Q_N^+]]$
(`eq:generalAWDDPCovariancePhysics`). -/
theorem airyToWeberHom_ddp_comm_QPlus {N : ℕ} (U : Fin (N - 1) → Rˣ) (A : Fin N → R) :
    airyToWeberHom U (lateralQuantFunc .plus (ddpActionA A) MvPowerSeries.X) =
      lateralQuantFunc .plus (ddpActionA_weighted U A)
        (fun e ↦ MvPowerSeries.C (U e : R) * MvPowerSeries.X e) := by
  rw [map_lateralQuantFunc]
  congr 1
  · funext v; exact airyToWeberHom_ddpActionA U A v
  · funext e; exact airyToWeberHom_X U e

/-- **Airy--Weber DDP quantization covariance (`eq:generalAWDDPCovariancePhysics`)**:
$\mathcal{D}_{\mathrm{AW}}(\mathfrak{S}_0^{\mathrm{DDP,Ai}}[Q_N^+]) = Q_N^{-,\mathrm{W}}$
for all $N \ge 1$. -/
theorem airyToWeberHom_ddp_QPlus_eq_QMinus_weighted {N : ℕ} (hN : 0 < N)
    (U : Fin (N - 1) → Rˣ) (A : Fin N → R) :
    airyToWeberHom U (lateralQuantFunc .plus (ddpActionA A) MvPowerSeries.X) =
      lateralQuantFunc .minus (fun v ↦ MvPowerSeries.C (A v))
        (fun e ↦ MvPowerSeries.C (U e : R) * MvPowerSeries.X e) := by
  rw [ddp_QPlus_eq_QMinus hN A, map_lateralQuantFunc]
  congr 1
  · funext v; exact airyToWeberHom_C U (A v)
  · funext e; exact airyToWeberHom_X U e

/-- Direct Weber-dressed DDP quantization identity:
$\mathfrak{S}_0^{\mathrm{DDP,W}}[Q_N^{+,\mathrm{W}}] = Q_N^{-,\mathrm{W}}$ for all $N \ge 1$. -/
theorem ddp_weighted_QPlus_eq_QMinus {N : ℕ} (hN : 0 < N)
    (U : Fin (N - 1) → Rˣ) (A : Fin N → R) :
    lateralQuantFunc .plus (ddpActionA_weighted U A)
        (fun e ↦ MvPowerSeries.C (U e : R) * MvPowerSeries.X e) =
      lateralQuantFunc .minus (fun v ↦ MvPowerSeries.C (A v))
        (fun e ↦ MvPowerSeries.C (U e : R) * MvPowerSeries.X e) := by
  rw [← airyToWeberHom_ddp_comm_QPlus U A, airyToWeberHom_ddp_QPlus_eq_QMinus_weighted hN U A]

end AiryWeberDDP

/-! ### Asymptotic width of the fixed-grade semiclassical time window (Sec. 4.4) -/

section FixedGradeWindow

private theorem tendsto_log_div_exp_mul_atTop {S_min : ℝ} (hS : 0 < S_min) :
    Filter.Tendsto (fun t : ℝ ↦ Real.log t / Real.exp (S_min * t)) Filter.atTop (nhds 0) := by
  have hupper : Filter.Tendsto (fun t : ℝ ↦ 2 / (S_min ^ 2 * t)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Filter.Tendsto.const_mul_atTop (sq_pos_of_pos hS) Filter.tendsto_id)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hupper ?_ ?_
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    exact div_nonneg (Real.log_nonneg ht) (Real.exp_nonneg _)
  · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with t ht
    have ht0 : 0 < t := lt_of_lt_of_le zero_lt_one ht
    have hu : 0 ≤ S_min * t := mul_nonneg hS.le ht0.le
    have hlog : Real.log t ≤ t := by linarith [Real.log_le_sub_one_of_pos ht0]
    have hexp_ge : (S_min * t) ^ 2 / 2 ≤ Real.exp (S_min * t) := by
      have hsum := Real.sum_le_exp_of_nonneg hu 3
      simp [Finset.sum_range_succ, Nat.factorial] at hsum; linarith
    calc
      Real.log t / Real.exp (S_min * t)
        ≤ t / ((S_min * t) ^ 2 / 2) := div_le_div₀ ht0.le hlog (by positivity) hexp_ge
      _ = 2 / (S_min ^ 2 * t) := by field_simp [hS.ne', ht0.ne']

/-- **Exponential dominance over any logarithmic lower scale (`eq:splittingScalePhysics`,
`eq:fixedGradeBreakdownPhysics`)**: $(C_1 \log(1/\hbar) + C_2) / \exp(S_{\min} / \hbar) \to 0$
as $\hbar \to 0^+$. -/
theorem tendsto_logScale_div_exp_atZeroRight {S_min : ℝ} (hS : 0 < S_min) (C₁ C₂ : ℝ) :
    Filter.Tendsto (fun ℏ : ℝ ↦ (C₁ * Real.log (1 / ℏ) + C₂) / Real.exp (S_min / ℏ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have h1 : Filter.Tendsto
      (fun t : ℝ ↦ C₁ * (Real.log t / Real.exp (S_min * t))) Filter.atTop (nhds 0) := by
    simpa [mul_zero] using (tendsto_log_div_exp_mul_atTop hS).const_mul C₁
  have h2 : Filter.Tendsto (fun t : ℝ ↦ C₂ / Real.exp (S_min * t)) Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_exp_atTop.comp (Filter.Tendsto.const_mul_atTop hS Filter.tendsto_id))
  have hsum : Filter.Tendsto
      (fun t : ℝ ↦ (C₁ * Real.log t + C₂) / Real.exp (S_min * t)) Filter.atTop (nhds 0) := by
    simpa [add_div, mul_div_assoc, add_zero] using h1.add h2
  refine (hsum.comp tendsto_inv_nhdsGT_zero).congr fun ℏ ↦ ?_
  simp only [Function.comp_apply, div_eq_mul_inv, one_mul]

/-- The ratio of $\max(T_{\mathrm{QZI}}, T_{\mathrm{AW},\Gamma})$ to $\exp(S_{\min}/\hbar)$
vanishes as $\hbar \to 0^+$ (`eq:fixedGradeBreakdownPhysics`). -/
theorem tendsto_max_lowerScale_div_exp_atZeroRight {S_min E_Γ ω : ℝ}
    (hS : 0 < S_min) (hE : 0 < E_Γ) (hω : 0 < ω) (C_qzi c_qzi κ c : ℝ) :
    Filter.Tendsto
      (fun ℏ : ℝ ↦
        max (C_qzi * Real.log (1 / ℏ) + c_qzi) (airyWeberCrossover κ E_Γ c ω ℏ) /
          Real.exp (S_min / ℏ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
  have hqzi := tendsto_logScale_div_exp_atZeroRight hS C_qzi c_qzi
  have haw : Filter.Tendsto
      (fun ℏ : ℝ ↦ airyWeberCrossover κ E_Γ c ω ℏ / Real.exp (S_min / ℏ))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    refine (tendsto_logScale_div_exp_atZeroRight hS κ (κ * Real.log (E_Γ / ω) + c)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with ℏ hℏ
    have hrat : E_Γ / (ℏ * ω) = (E_Γ / ω) * (1 / ℏ) := by field_simp [hω.ne', hℏ.ne']
    rw [airyWeberCrossover_def, hrat, Real.log_mul (div_pos hE hω).ne' (one_div_pos.mpr hℏ).ne']
    ring
  have hmax : Filter.Tendsto
      (fun ℏ : ℝ ↦
        max ((C_qzi * Real.log (1 / ℏ) + c_qzi) / Real.exp (S_min / ℏ))
            (airyWeberCrossover κ E_Γ c ω ℏ / Real.exp (S_min / ℏ)))
      (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
    simpa [max_self] using hqzi.max haw
  refine hmax.congr fun ℏ ↦ ?_
  simp only [div_eq_mul_inv]
  exact (max_mul_of_nonneg _ _ (inv_nonneg.mpr (Real.exp_nonneg _))).symm

/-- **Nonemptiness and exponential width of the fixed-grade time window
(`eq:fixedGradeBreakdownPhysics`)**: as $\hbar \to 0^+$, $\exp(S_{\min}/\hbar)$ strictly exceeds
$\max(T_{\mathrm{QZI}}, T_{\mathrm{AW},\Gamma})$. -/
theorem eventually_fixedGrade_window_nonempty {S_min E_Γ ω : ℝ}
    (hS : 0 < S_min) (hE : 0 < E_Γ) (hω : 0 < ω) (C_qzi c_qzi κ c : ℝ) :
    ∀ᶠ ℏ in nhdsWithin 0 (Set.Ioi 0),
      max (C_qzi * Real.log (1 / ℏ) + c_qzi) (airyWeberCrossover κ E_Γ c ω ℏ) <
        Real.exp (S_min / ℏ) := by
  have ht := tendsto_max_lowerScale_div_exp_atZeroRight hS hE hω C_qzi c_qzi κ c
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with ℏ hlt
  exact (div_lt_one (Real.exp_pos _)).mp hlt

end FixedGradeWindow

end Papers.arxiv_2610_20006
