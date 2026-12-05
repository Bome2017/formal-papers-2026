module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hadi Hajieghrary, Paul Schmitt, "Passive
   Fault Tolerance through Tension-to-Thrust Feed-Forward: Hybrid Input-to-State Stability for
   Decentralized Multi-UAV Slung-Load Transport under Abrupt Cable Severance", arXiv:2605.05339
   (v1), https://arxiv.org/abs/2605.05339. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.ControlBarrier
public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
public import Papers.arxiv_2605_05339.PlantAndReduction
public import TauCeti.LinearAlgebra.Matrix.SpecialOrthogonalGroup.CoordinateRotation

import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Topology.Piecewise

/-!
# Stability Lemmas for Passive Fault-Tolerant Multi-UAV Slung-Load Transport

Formalization of the analytical setup (hypotheses H1--H3) and core stability lemmas for
decentralized multi-UAV slung-load transport under unannounced cable-severance faults from
`arXiv:2605.05339v1` (Hajieghrary and Schmitt, 2026), proved under standard Lean axioms.

## Main declarations

* `pendulumNatFreq`, `pendulumPeriod`, `SlackExcursionBudget`, `SpacedFaultDwell`,
  `ActiveRegimeQP`, `ActiveRegimeQP.constant_on_interFault_window`: payload-pendulum timescale
  and analytical hypotheses H1--H3.
* `tension_cancellation_identity`, `tension_cancellation_so3_identity`,
  `tension_cancellation_residual_bound`, `canonical_cable_tilt_residual_approx`: exact algebraic
  cancellation of measured rope tension by `Tff = T` in scalar-attitude and full $\mathrm{SO}(3)$
  vertical dynamics, uniform residual bound on $|\theta| \le \theta_{c,\max}$, and evaluation at
  $\theta_{c,\max} = 0.75$.
* `companionMatrix2`, `lyapunovMatrix2`, `lyapunovMatrix2_symm`,
  `lyapunovEquation_companionMatrix2`, `lyapunovMatrix2_posDef`, `lyapunovMatrix2_unique`,
  `altitudeLyapunovP`, `horizontalLyapunovP`, `counterexample_altitudeLyapunov_spectral_rate`,
  `counterexample_horizontalLyapunov_spectral_rate`, `iss_decay_companion_lyapunov`,
  `modalLyapunovP`, `modalDecayRate`, `iss_decay_modal_lyapunov`: Hurwitz companion matrices,
  unique symmetric positive-definite Lyapunov solutions, counterexamples to the spectral-rate
  claim for $P_v$ and $P_{xy}$, and both sharp repaired ISS decay theorems.
* `antiSwingDamping`, `pendulumDampingRatio`, `steady_state_total_tension_invariant`,
  `pendulum_damping_ratio_invariant`, `canonical_pendulum_overdamped`: survivor-count and
  payload-mass invariance of the anti-swing damping ratio $\zeta \approx 1.12$.
* `restrictSurvivors`, `sum_sq_restrictSurvivors_le`, `tensionLyapunov`, `compositeLyapunov`,
  `droneChannelLyapunov`, `trackingLyapunov`, `bounded_fault_jump_with_explicit_chi`,
  `bounded_fault_jump_kinematic_concrete`, `bounded_fault_jump_symmetric_hover`: post-severance
  restriction, non-expansiveness, and explicit class-$\mathcal{K}$ jump bound
  $\chi(\Delta_f) = \bar c_f(\Delta_f + \Delta_f^2)$.
* `dwellContraction`, `dwellContraction_mem_Ioo`, `dwell_cycle_contraction`,
  `dwell_cycle_empirical_ratio_le`, `canonical_dwellContraction_approx`: dwell-cycle contraction
  $\rho = \exp(-\alpha_{\min}\tau_{\mathrm{pend}}) \in (0, 1)$ and empirical proxy decomposition.

## Source correspondence

* Specification file: `Section_IV_Stability_Analysis.tex`
  (Subsections 4.1--4.2, lines 1--249).
* `\label{sec:stability-setup}`, `\eqref{eq:dwell-condition}`: `pendulumNatFreq`, `pendulumPeriod`,
  `SlackExcursionBudget`, `SpacedFaultDwell`, `ActiveRegimeQP`,
  `ActiveRegimeQP.constant_on_interFault_window`.
* `\label{sec:five-lemmas}`, `\eqref{eq:alt-dynamics-residual}`:
  `tension_cancellation_identity`, `tension_cancellation_so3_identity`,
  `tension_cancellation_residual_bound`, `canonical_cable_tilt_residual_approx`.
* `\label{lem:altitude-iss}`,
  `\eqref{eq:Pv-numeric}`--`\eqref{eq:lyapunov-decay-xy}`, `\eqref{eq:alt-error-ode}`:
  `companionMatrix2`, `lyapunovMatrix2`, `lyapunovMatrix2_symm`,
  `lyapunovEquation_companionMatrix2`, `lyapunovMatrix2_posDef`, `lyapunovMatrix2_unique`,
  `altitudeLyapunovP`, `horizontalLyapunovP`, `counterexample_altitudeLyapunov_spectral_rate`,
  `counterexample_horizontalLyapunov_spectral_rate`, `iss_decay_companion_lyapunov`,
  `modalLyapunovP`, `modalDecayRate`, `iss_decay_modal_lyapunov`.
* `\label{lem:antiswing-invariant}`: `antiSwingDamping`, `pendulumDampingRatio`,
  `steady_state_total_tension_invariant`, `pendulum_damping_ratio_invariant`,
  `canonical_pendulum_overdamped`.
* `\label{lem:jump-continuity}`, `\eqref{eq:jump-bound}`--`\eqref{eq:chi-explicit}`:
  `restrictSurvivors`, `sum_sq_restrictSurvivors_le`, `bounded_fault_jump_with_explicit_chi`,
  `bounded_fault_jump_kinematic_concrete`, `bounded_fault_jump_symmetric_hover`.
* `\label{lem:dwell-decay}`, `\eqref{eq:c-def}`,
  `\eqref{eq:rho-hat-decomp}`: `dwellContraction`, `dwellContraction_mem_Ioo`,
  `dwell_cycle_contraction`, `dwell_cycle_empirical_ratio_le`, `canonical_dwellContraction_approx`.

## Formalization Notes

* **Companion Lyapunov matrix vs. closed-loop spectral decay rate** (`arXiv:2605.05339v1`,
  `Section_IV_Stability_Analysis.tex`, lines 82--113): The text defines $P_v \succ 0$ and
  $P_{xy} \succ 0$ as the unique solutions of $A_m^\top P_v + P_v A_m = -I$ and
  $A_{m,xy}^\top P_{xy} + P_{xy} A_{m,xy} = -I$, sets
  $V_z = \tfrac{1}{2}\zeta^\top P_v \zeta$ and $V_{xy} = \tfrac{1}{2}\zeta^\top P_{xy} \zeta$,
  and states that
  $\dot V_z \le -\lambda_z V_z + \gamma_w(\|w\|_\infty) + \gamma_q(\|q-q^\star\|_\infty)$ and
  $\dot V_{xy} \le -\lambda_{xy} V_{xy} + \gamma_w^{xy}(\|w\|_\infty) +
    \gamma_q^{xy}(\|q-q^\star\|_\infty)$
  with $\lambda_z = \alpha_z = 12 - \sqrt{44} \approx 5.37\,\mathrm{s}^{-1}$ and
  $\lambda_{xy} = \alpha_{xy} = (15 - \sqrt{105})/2 \approx 2.38\,\mathrm{s}^{-1}$.
  Along the disturbance-free ODE $\dot\zeta = A_m \zeta$ ($w = 0, q = q^\star$), however,
  $\dot V_z(\zeta) = -\tfrac{1}{2}\|\zeta\|_2^2$, which at $\zeta = [1, 0]^\top$ equals $-1/2$,
  whereas $-\alpha_z V_z([1, 0]^\top) = -(12 - \sqrt{44}) \cdot \frac{2669}{2400} < -5.96 < -1/2$
  (and similarly $-\alpha_{xy} V_{xy}([1, 0]^\top) = -\frac{15-\sqrt{105}}{2} \cdot \frac{77}{120}
  < -1.52 < -1/2$), proved in `counterexample_altitudeLyapunov_spectral_rate` and
  `counterexample_horizontalLyapunov_spectral_rate`. Both sharp repairs hold:
  1. Keeping $P_v$ and $P_{xy}$ gives ISS decay at rates
     $(1 - \varepsilon)/\lambda_{\max}(P_v) > 4800(1-\varepsilon)/10777$ and
     $(1 - \varepsilon)/\lambda_{\max}(P_{xy}) > 450(1-\varepsilon)/593$
     (`iss_decay_companion_lyapunov`).
  2. Using the modal quadratic Lyapunov matrix $P_{\mathrm{modal}}(k_p, k_d) \succ 0$
     (`modalLyapunovP`) achieves the exact closed-loop spectral rates
     $\alpha_z = 12 - \sqrt{44}$ and $\alpha_{xy} = (15 - \sqrt{105})/2$
     (`iss_decay_modal_lyapunov`).
-/

@[expose] public section

open Filter Matrix Set Topology

namespace Papers.arxiv_2605_05339

private lemma lt_sqrt_of_sq_lt {a x : ℝ} (ha : 0 ≤ a) (h : a ^ 2 < x) : a < Real.sqrt x :=
  (Real.lt_sqrt ha).mpr h

private lemma sqrt_lt_of_lt_sq {x b : ℝ} (hb : 0 < b) (h : x < b ^ 2) : Real.sqrt x < b :=
  (Real.sqrt_lt' hb).mpr h

/-! ### 1. Analytical Hypotheses H1--H3 and Payload-Pendulum Timescale -/

section AnalyticalHypotheses

/-- Payload-pendulum natural frequency $\omega_p = \sqrt{g / L}$. -/
noncomputable def pendulumNatFreq (g L : ℝ) : ℝ := Real.sqrt (g / L)

@[simp] theorem pendulumNatFreq_def (g L : ℝ) :
    pendulumNatFreq g L = Real.sqrt (g / L) := rfl

/-- For positive cable length `L` and gravity `g`, the pendulum natural frequency is positive. -/
theorem pendulumNatFreq_pos {g L : ℝ} (hg : 0 < g) (hL : 0 < L) : 0 < pendulumNatFreq g L :=
  Real.sqrt_pos.mpr (div_pos hg hL)

/-- Analytical hypothesis H1 (slack-excursion budget): maximum continuous slack run is at most
`0.04` s (`40` ms) and aggregate slack duty cycle is at most `0.025` (`2.5%`). -/
def SlackExcursionBudget (tauSlackMax etaMax : ℝ) : Prop :=
  0 ≤ tauSlackMax ∧ tauSlackMax ≤ 0.04 ∧ 0 ≤ etaMax ∧ etaMax ≤ 0.025

theorem slackExcursionBudget_def (tauSlackMax etaMax : ℝ) :
    SlackExcursionBudget tauSlackMax etaMax =
      (0 ≤ tauSlackMax ∧ tauSlackMax ≤ 0.04 ∧ 0 ≤ etaMax ∧ etaMax ≤ 0.025) := rfl

@[simp, grind =] theorem slackExcursionBudget_iff {tauSlackMax etaMax : ℝ} :
    SlackExcursionBudget tauSlackMax etaMax ↔
      0 ≤ tauSlackMax ∧ tauSlackMax ≤ 0.04 ∧ 0 ≤ etaMax ∧ etaMax ≤ 0.025 := Iff.rfl

/-- Analytical hypothesis H2 (spaced-fault dwell): the inter-fault dwell time `tauD` is at least
one payload-pendulum period `tauPend`. -/
def SpacedFaultDwell (tauD tauPend : ℝ) : Prop := tauPend ≤ tauD

theorem spacedFaultDwell_def (tauD tauPend : ℝ) :
    SpacedFaultDwell tauD tauPend = (tauPend ≤ tauD) := rfl

@[simp, grind =] theorem spacedFaultDwell_iff {tauD tauPend : ℝ} :
    SpacedFaultDwell tauD tauPend ↔ tauPend ≤ tauD := Iff.rfl

/-- Analytical hypothesis H3 (Doctrine D1): the single-active-regime QP active set
`activeSet : ℝ → α` is locally constant on every open inter-fault window
`(tFault k, tFault (k + 1))` for `k + 1 < F`. -/
def ActiveRegimeQP {α : Type*} (activeSet : ℝ → α) (tFault : ℕ → ℝ) (F : ℕ) : Prop :=
  ∀ k, k + 1 < F → ∀ t ∈ Set.Ioo (tFault k) (tFault (k + 1)),
    ∀ᶠ s in nhds t, activeSet s = activeSet t

theorem activeRegimeQP_def {α : Type*} (activeSet : ℝ → α) (tFault : ℕ → ℝ) (F : ℕ) :
    ActiveRegimeQP activeSet tFault F =
      (∀ k, k + 1 < F → ∀ t ∈ Set.Ioo (tFault k) (tFault (k + 1)),
        ∀ᶠ s in nhds t, activeSet s = activeSet t) := rfl

@[simp, grind =] theorem activeRegimeQP_iff {α : Type*} {activeSet : ℝ → α}
    {tFault : ℕ → ℝ} {F : ℕ} :
    ActiveRegimeQP activeSet tFault F ↔
      ∀ k, k + 1 < F → ∀ t ∈ Set.Ioo (tFault k) (tFault (k + 1)),
        ∀ᶠ s in nhds t, activeSet s = activeSet t := Iff.rfl

/-- Under `ActiveRegimeQP`, because each open interval `(tFault k, tFault (k + 1))` is connected,
a locally constant active set is globally constant across the entire inter-fault window. -/
theorem ActiveRegimeQP.constant_on_interFault_window {α : Type*} {activeSet : ℝ → α}
    {tFault : ℕ → ℝ} {F : ℕ} (hH3 : ActiveRegimeQP activeSet tFault F)
    {k : ℕ} (hk : k + 1 < F) {t₁ t₂ : ℝ}
    (ht₁ : t₁ ∈ Set.Ioo (tFault k) (tFault (k + 1)))
    (ht₂ : t₂ ∈ Set.Ioo (tFault k) (tFault (k + 1))) :
    activeSet t₁ = activeSet t₂ := by
  let W : Set ℝ := Set.Ioo (tFault k) (tFault (k + 1))
  have hU : IsOpen {t ∈ W | activeSet t = activeSet t₁} :=
    isOpen_iff_mem_nhds.mpr fun t ⟨htW, htEq⟩ ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds htW, hH3 k hk t htW] with s hsW hsEq
      exact ⟨hsW, hsEq.trans htEq⟩
  have hV : IsOpen {t ∈ W | activeSet t ≠ activeSet t₁} :=
    isOpen_iff_mem_nhds.mpr fun t ⟨htW, htNe⟩ ↦ by
      filter_upwards [isOpen_Ioo.mem_nhds htW, hH3 k hk t htW] with s hsW hsEq
      exact ⟨hsW, fun h ↦ htNe (hsEq.symm.trans h)⟩
  have hcov : W ⊆ {t ∈ W | activeSet t = activeSet t₁} ∪ {t ∈ W | activeSet t ≠ activeSet t₁} :=
    fun t htW ↦ (eq_or_ne (activeSet t) (activeSet t₁)).elim
      (fun h ↦ Or.inl ⟨htW, h⟩) (fun h ↦ Or.inr ⟨htW, h⟩)
  exact ((convex_Ioo (tFault k) (tFault (k + 1))).isPreconnected.subset_left_of_subset_union
    hU hV (Set.disjoint_left.mpr fun _ h1 h2 ↦ h2.2 h1.2)
    hcov ⟨t₁, ht₁, ⟨ht₁, rfl⟩⟩ ht₂).2.symm

/-- Canonical numerical bounds on $\omega_p$ and $\tau_{\mathrm{pend}}$ at $L = 1.25\,\mathrm{m}$
and $g = 9.81\,\mathrm{m/s^2}$. -/
theorem canonical_pendulum_timescale_approx :
    |pendulumNatFreq 9.81 1.25 - 2.80| < 0.002 ∧
      2.2427 < pendulumPeriod 1.25 9.81 ∧
      pendulumPeriod 1.25 9.81 < 2.243 ∧
      |pendulumPeriod 1.25 9.81 - 2.24| < 0.003 := by
  have hFreqLow := lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 2.80)
    (by norm_num : (2.80 : ℝ) ^ 2 < 9.81 / 1.25)
  have hFreqUp := sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 2.802)
    (by norm_num : (9.81 : ℝ) / 1.25 < 2.802 ^ 2)
  have hPerLow := lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 0.35696)
    (by norm_num : (0.35696 : ℝ) ^ 2 < 1.25 / 9.81)
  have hPerUp := sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 0.35697)
    (by norm_num : (1.25 : ℝ) / 9.81 < 0.35697 ^ 2)
  have hProdLow : 2 * (3.1415 : ℝ) * 0.35696 < pendulumPeriod 1.25 9.81 :=
    mul_lt_mul'' (mul_lt_mul_of_pos_left Real.pi_gt_d4 two_pos)
      hPerLow (by norm_num) (by positivity)
  have hProdUp : pendulumPeriod 1.25 9.81 < 2 * (3.1416 : ℝ) * 0.35697 :=
    mul_lt_mul'' (mul_lt_mul_of_pos_left Real.pi_lt_d4 two_pos)
      hPerUp (by positivity) (by positivity)
  refine ⟨?_, by linarith, by linarith, ?_⟩
  · rw [abs_sub_lt_iff, pendulumNatFreq_def]; constructor <;> linarith
  · rw [abs_sub_lt_iff]; constructor <;> linarith

/-- Active witness demonstrating joint satisfiability of H1--H3 on the V4 dual-fault schedule
(`tauSlackMax = 0.0358`, `etaMax = 0.0166`, fault times `12` s and `17` s). -/
theorem analytical_hypotheses_active_witness :
    SlackExcursionBudget 0.0358 0.0166 ∧
      SpacedFaultDwell (17 - 12) (pendulumPeriod 1.25 9.81) ∧
      ActiveRegimeQP (fun _ : ℝ ↦ (∅ : Finset (Fin 6))) (fun k ↦ if k = 0 then 12 else 17) 2 :=
  ⟨by norm_num, by rw [spacedFaultDwell_iff]; linarith [canonical_pendulum_timescale_approx.2.2.1],
    fun _ _ _ _ ↦ Eventually.of_forall fun _ ↦ rfl⟩

end AnalyticalHypotheses

/-! ### 2. Tension Cancellation on the Altitude Channel -/

section TensionCancellation

private lemma nonneg_of_hasDerivAt_nonneg {f f' : ℝ → ℝ} (hf0 : f 0 = 0)
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hpos : ∀ x, 0 ≤ x → 0 ≤ f' x)
    {t : ℝ} (ht : 0 ≤ t) : 0 ≤ f t := by
  have hCont : Continuous f := continuous_iff_continuousAt.mpr fun x ↦ (hderiv x).continuousAt
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hCont.continuousOn
      (fun x _ ↦ (hderiv x).differentiableAt.differentiableWithinAt)
      fun x hx ↦ by rw [interior_Ici] at hx; rw [(hderiv x).deriv]; exact hpos x hx.le
  simpa [hf0] using hmono (by simp) ht ht

private lemma cos_le_taylor4 {t : ℝ} (ht : 0 ≤ t) :
    Real.cos t ≤ 1 - t ^ 2 / 2 + t ^ 4 / 24 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x)
    (f' := fun x ↦ Real.sin x - (x - x ^ 3 / 6)) (by simp)
    (fun x ↦ by
      convert (((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
        ((hasDerivAt_pow 4 x).div_const 24)).sub (Real.hasDerivAt_cos x) using 1
      norm_num; ring)
    (fun x hx ↦ by linarith [Real.sin_ge_sub_cube hx]) ht
  linarith

private lemma sin_le_taylor5 {t : ℝ} (ht : 0 ≤ t) :
    Real.sin t ≤ t - t ^ 3 / 6 + t ^ 5 / 120 := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ x - x ^ 3 / 6 + x ^ 5 / 120 - Real.sin x)
    (f' := fun x ↦ 1 - x ^ 2 / 2 + x ^ 4 / 24 - Real.cos x) (by simp)
    (fun x ↦ by
      have hId : HasDerivAt (fun y : ℝ ↦ y) 1 x := hasDerivAt_id x
      convert (((hId.sub ((hasDerivAt_pow 3 x).div_const 6)).add
        ((hasDerivAt_pow 5 x).div_const 120)).sub (Real.hasDerivAt_sin x)) using 1
      norm_num; ring)
    (fun x hx ↦ by linarith [cos_le_taylor4 hx]) ht
  linarith

private lemma taylor6_le_cos {t : ℝ} (ht : 0 ≤ t) :
    1 - t ^ 2 / 2 + t ^ 4 / 24 - t ^ 6 / 720 ≤ Real.cos t := by
  have h := nonneg_of_hasDerivAt_nonneg
    (f := fun x ↦ Real.cos x - (1 - x ^ 2 / 2 + x ^ 4 / 24 - x ^ 6 / 720))
    (f' := fun x ↦ (x - x ^ 3 / 6 + x ^ 5 / 120) - Real.sin x) (by simp)
    (fun x ↦ by
      convert (Real.hasDerivAt_cos x).sub
        ((((hasDerivAt_const x (1 : ℝ)).sub ((hasDerivAt_pow 2 x).div_const 2)).add
          ((hasDerivAt_pow 4 x).div_const 24)).sub
          ((hasDerivAt_pow 6 x).div_const 720)) using 1
      norm_num; ring)
    (fun x hx ↦ by linarith [sin_le_taylor5 hx]) ht
  linarith

/-- Exact algebraic tension cancellation on the altitude channel: setting the altitude thrust
feed-forward equal to measured rope tension (`Tff = T`) in the thrust law
`f = m * (g + adz) + Tff` cancels `T` against `-T * Real.cos theta`, leaving only the geometric
tilt residual `T * (1 - Real.cos theta)`. -/
theorem tension_cancellation_identity {m g adz f Tff T theta accZ fwz : ℝ}
    (hTff : Tff = T) (hf : f = m * (g + adz) + Tff)
    (hDyn : m * accZ = f - m * g - T * Real.cos theta + fwz) :
    m * accZ = m * adz + T * (1 - Real.cos theta) + fwz := by
  subst hTff hf; rw [hDyn]; ring

/-- Full $\mathrm{SO}(3)$ 3D attitude form of vertical tension cancellation: with body thrust axis
`(R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]`, substituting `Tff = T` and
`f = m * (g + adz) + Tff` into the vertical force balance yields
`m * accZ = m * adz + T * (1 - Real.cos theta) - f * (1 - R 2 2) + fwz`, together with the
orthogonality bound `0 ≤ 1 - R 2 2`. -/
theorem tension_cancellation_so3_identity (R : Matrix.specialOrthogonalGroup (Fin 3) ℝ)
    {m g adz f Tff T theta accZ fwz : ℝ}
    (hTff : Tff = T) (hf : f = m * (g + adz) + Tff)
    (hDyn : m * accZ = f * ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) 2 - m * g -
      T * Real.cos theta + fwz) :
    m * accZ = m * adz + T * (1 - Real.cos theta) -
      f * (1 - (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2) + fwz ∧
      0 ≤ 1 - (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := by
  have hAxis : ((R : Matrix (Fin 3) (Fin 3) ℝ) *ᵥ ![0, 0, 1]) 2 =
      (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 := by
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three]
  have hOrth : (R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ) = 1 := by
    simpa [Matrix.star_eq_conjTranspose, Matrix.conjTranspose_eq_transpose_of_trivial] using R.2.1.1
  have hEntry : ((R : Matrix (Fin 3) (Fin 3) ℝ)ᵀ * (R : Matrix (Fin 3) (Fin 3) ℝ)) 2 2 = 1 := by
    rw [hOrth]; rfl
  rw [Matrix.mul_apply, Fin.sum_univ_three] at hEntry
  simp only [Matrix.transpose_apply] at hEntry
  have hR22Sq : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ^ 2 ≤ 1 := by
    nlinarith [sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 0 2),
      sq_nonneg ((R : Matrix (Fin 3) (Fin 3) ℝ) 1 2)]
  have hR22 : (R : Matrix (Fin 3) (Fin 3) ℝ) 2 2 ≤ 1 := by nlinarith
  refine ⟨?_, sub_nonneg.mpr hR22⟩
  subst hTff hf; rw [hAxis] at hDyn; rw [hDyn]; ring

/-- Uniform cable-tilt residual bound: for `0 ≤ T`, `|theta| ≤ thetaCMax`, and
`thetaCMax ∈ Set.Ioo 0 (Real.pi / 2)`, the residual `T * (1 - Real.cos theta)` satisfies
`0 ≤ T * (1 - Real.cos theta) ≤ T * (1 - Real.cos thetaCMax)` independently of survivor count. -/
theorem tension_cancellation_residual_bound {T theta thetaCMax : ℝ}
    (hT : 0 ≤ T) (htheta : |theta| ≤ thetaCMax) (hmax : thetaCMax ∈ Set.Ioo 0 (Real.pi / 2)) :
    0 ≤ T * (1 - Real.cos theta) ∧
      T * (1 - Real.cos theta) ≤ T * (1 - Real.cos thetaCMax) := by
  have hCosLe : Real.cos thetaCMax ≤ Real.cos theta := by
    rw [← Real.cos_abs theta]
    exact Real.cos_le_cos_of_nonneg_of_le_pi (abs_nonneg theta)
      (hmax.2.le.trans (half_le_self Real.pi_pos.le)) htheta
  exact ⟨mul_nonneg hT (sub_nonneg.mpr (Real.cos_le_one theta)),
    mul_le_mul_of_nonneg_left (sub_le_sub_left hCosLe 1) hT⟩

/-- Canonical cable-tilt residual evaluation: at `thetaCMax = 0.75` rad,
`1 - Real.cos 0.75` approximates `0.27` within `0.002`. -/
theorem canonical_cable_tilt_residual_approx : |1 - Real.cos 0.75 - 0.27| < 0.002 := by
  have hLow := taylor6_le_cos (by norm_num : (0 : ℝ) ≤ 0.75)
  have hUp := cos_le_taylor4 (by norm_num : (0 : ℝ) ≤ 0.75)
  rw [abs_sub_lt_iff]; constructor <;> linarith

end TensionCancellation

/-! ### 3. Closed-Loop Companion Matrices, Lyapunov Equations, Counterexamples, and ISS Decay -/

section LyapunovISS

/-- Symmetric $2 \times 2$ real matrix constructor `[[a, b], [b, d]]`. -/
def symmMatrix2 (a b d : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => a
    | 0, 1 => b
    | 1, 0 => b
    | 1, 1 => d

@[simp] theorem symmMatrix2_apply_00 (a b d : ℝ) : symmMatrix2 a b d 0 0 = a := rfl
@[simp] theorem symmMatrix2_apply_01 (a b d : ℝ) : symmMatrix2 a b d 0 1 = b := rfl
@[simp] theorem symmMatrix2_apply_10 (a b d : ℝ) : symmMatrix2 a b d 1 0 = b := rfl
@[simp] theorem symmMatrix2_apply_11 (a b d : ℝ) : symmMatrix2 a b d 1 1 = d := rfl

@[simp]
theorem symmMatrix2_isSymm (a b d : ℝ) : (symmMatrix2 a b d).IsSymm := by
  ext i j; fin_cases i <;> fin_cases j <;> rfl

private lemma dotProduct_symmMatrix2_mulVec (a b d : ℝ) (x : Fin 2 → ℝ) :
    dotProduct x (symmMatrix2 a b d *ᵥ x) =
      a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2 := by
  simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

private lemma symmMatrix2_posDef {a b d : ℝ} (ha : 0 < a) (hdet : 0 < a * d - b ^ 2) :
    (symmMatrix2 a b d).PosDef := by
  refine Matrix.PosDef.of_dotProduct_mulVec_pos (symmMatrix2_isSymm a b d) fun x hx ↦ ?_
  rw [star_trivial, dotProduct_symmMatrix2_mulVec]
  have hId : a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) =
      (a * x 0 + b * x 1) ^ 2 + (a * d - b ^ 2) * x 1 ^ 2 := by ring
  have hPos : 0 < a * (a * x 0 ^ 2 + 2 * b * x 0 * x 1 + d * x 1 ^ 2) := by
    rw [hId]
    by_cases hx1 : x 1 = 0
    · have hx0 : x 0 ≠ 0 := fun h ↦ hx (by ext i; fin_cases i <;> simp [h, hx1])
      have hTerm : (a * x 0 + b * 0) ^ 2 + (a * d - b ^ 2) * (0 : ℝ) ^ 2 = (a * x 0) ^ 2 := by ring
      rw [hx1, hTerm]
      positivity
    · positivity
  exact pos_of_mul_pos_right hPos ha.le

private lemma hasDerivAt_quadratic2 {a b d : ℝ} {ζ : ℝ → Fin 2 → ℝ} {ζ' : Fin 2 → ℝ} {t : ℝ}
    (hζ : HasDerivAt ζ ζ' t) :
    HasDerivAt (fun s ↦ (1 / 2 : ℝ) * dotProduct (ζ s) (symmMatrix2 a b d *ᵥ ζ s))
      (dotProduct ζ' (symmMatrix2 a b d *ᵥ ζ t)) t := by
  have h0 : HasDerivAt (fun s ↦ ζ s 0) (ζ' 0) t := hasDerivAt_pi.mp hζ 0
  have h1 : HasDerivAt (fun s ↦ ζ s 1) (ζ' 1) t := hasDerivAt_pi.mp hζ 1
  have hRaw := (((h0.pow 2).const_mul a).add
    (((h0.mul h1).const_mul (2 * b)))).add ((h1.pow 2).const_mul d) |>.const_mul (1 / 2 : ℝ)
  refine (hRaw.congr_deriv ?_).congr_of_eventuallyEq (Eventually.of_forall fun s ↦ ?_)
  · norm_num; simp [dotProduct, mulVec, Fin.sum_univ_two]; ring
  · simp [dotProduct, mulVec, Fin.sum_univ_two]; ring

/-- Second-order closed-loop PD companion matrix `[[0, 1], [-kp, -kd]]`. -/
def companionMatrix2 (kp kd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j : Fin 2 ↦
    match i, j with
    | 0, 0 => 0
    | 0, 1 => 1
    | 1, 0 => -kp
    | 1, 1 => -kd

theorem companionMatrix2_def (kp kd : ℝ) :
    companionMatrix2 kp kd = Matrix.of fun i j : Fin 2 ↦
      match i, j with
      | 0, 0 => 0
      | 0, 1 => 1
      | 1, 0 => -kp
      | 1, 1 => -kd := rfl

@[simp] theorem companionMatrix2_apply_00 (kp kd : ℝ) : companionMatrix2 kp kd 0 0 = 0 := rfl
@[simp] theorem companionMatrix2_apply_01 (kp kd : ℝ) : companionMatrix2 kp kd 0 1 = 1 := rfl
@[simp] theorem companionMatrix2_apply_10 (kp kd : ℝ) : companionMatrix2 kp kd 1 0 = -kp := rfl
@[simp] theorem companionMatrix2_apply_11 (kp kd : ℝ) : companionMatrix2 kp kd 1 1 = -kd := rfl

/-- Exact algebraic solution `P` of the continuous Lyapunov equation
`(companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd = -1`. -/
noncomputable def lyapunovMatrix2 (kp kd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmMatrix2
    ((kd ^ 2 + kp * (kp + 1)) / (2 * kp * kd))
    (1 / (2 * kp))
    ((kp + 1) / (2 * kp * kd))

theorem lyapunovMatrix2_def (kp kd : ℝ) :
    lyapunovMatrix2 kp kd = symmMatrix2
      ((kd ^ 2 + kp * (kp + 1)) / (2 * kp * kd))
      (1 / (2 * kp))
      ((kp + 1) / (2 * kp * kd)) := rfl

@[simp] theorem lyapunovMatrix2_apply_00 (kp kd : ℝ) :
    lyapunovMatrix2 kp kd 0 0 = (kd ^ 2 + kp * (kp + 1)) / (2 * kp * kd) := rfl
@[simp] theorem lyapunovMatrix2_apply_01 (kp kd : ℝ) :
    lyapunovMatrix2 kp kd 0 1 = 1 / (2 * kp) := rfl
@[simp] theorem lyapunovMatrix2_apply_10 (kp kd : ℝ) :
    lyapunovMatrix2 kp kd 1 0 = 1 / (2 * kp) := rfl
@[simp] theorem lyapunovMatrix2_apply_11 (kp kd : ℝ) :
    lyapunovMatrix2 kp kd 1 1 = (kp + 1) / (2 * kp * kd) := rfl

/-- `lyapunovMatrix2 kp kd` is symmetric for all gains `kp, kd`. -/
theorem lyapunovMatrix2_symm (kp kd : ℝ) : (lyapunovMatrix2 kp kd).IsSymm :=
  symmMatrix2_isSymm _ _ _

/-- `lyapunovMatrix2 kp kd` solves the continuous-time Lyapunov equation
`(companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd = -1` for nonzero `kp, kd`. -/
theorem lyapunovEquation_companionMatrix2 {kp kd : ℝ} (hkp : kp ≠ 0) (hkd : kd ≠ 0) :
    (companionMatrix2 kp kd)ᵀ * lyapunovMatrix2 kp kd +
      lyapunovMatrix2 kp kd * companionMatrix2 kp kd = -1 := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.mul_apply, Fin.sum_univ_two] <;>
    field_simp <;> ring

/-- For positive gains `0 < kp` and `0 < kd`, `lyapunovMatrix2 kp kd` is positive definite. -/
theorem lyapunovMatrix2_posDef {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd) :
    (lyapunovMatrix2 kp kd).PosDef := by
  refine symmMatrix2_posDef (by positivity) ?_
  have hDet : ((kd ^ 2 + kp * (kp + 1)) / (2 * kp * kd)) * ((kp + 1) / (2 * kp * kd)) -
      (1 / (2 * kp)) ^ 2 = (kd ^ 2 + (kp + 1) ^ 2) / (4 * kp * kd ^ 2) := by
    field_simp; ring
  rw [hDet]; positivity

/-- Uniqueness of the symmetric solution to the continuous-time Lyapunov equation
`(companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd = -1` for `0 < kp` and `0 < kd`. -/
theorem lyapunovMatrix2_unique {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    {P : Matrix (Fin 2) (Fin 2) ℝ} (hSymm : P.IsSymm)
    (hEq : (companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd = -1) :
    P = lyapunovMatrix2 kp kd := by
  have h10 : P 1 0 = P 0 1 := by simpa using congr_fun (congr_fun hSymm 0) 1
  have h00 : ((companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd) 0 0 = -1 := by
    rw [hEq]; simp
  have h01 : ((companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd) 0 1 = 0 := by
    rw [hEq]; simp
  have h11 : ((companionMatrix2 kp kd)ᵀ * P + P * companionMatrix2 kp kd) 1 1 = -1 := by
    rw [hEq]; simp
  simp only [Matrix.add_apply, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_two,
    companionMatrix2_apply_00, companionMatrix2_apply_01, companionMatrix2_apply_10,
    companionMatrix2_apply_11, h10] at h00 h01 h11
  have hP01 : P 0 1 = 1 / (2 * kp) := by field_simp [hkp.ne']; linarith
  have hP11 : P 1 1 = (kp + 1) / (2 * kp * kd) := by
    rw [hP01] at h11; field_simp [hkp.ne', hkd.ne'] at h11 ⊢; linarith
  have hP00 : P 0 0 = (kd ^ 2 + kp * (kp + 1)) / (2 * kp * kd) := by
    rw [hP01, hP11] at h01; field_simp [hkp.ne', hkd.ne'] at h01 ⊢; linarith
  ext i j
  fin_cases i <;> fin_cases j <;> simp [hP00, hP01, h10, hP11]

/-- Canonical altitude Lyapunov matrix $P_v$ for gains $(K_p^z, K_d^z) = (100, 24)$. -/
noncomputable def altitudeLyapunovP : Matrix (Fin 2) (Fin 2) ℝ :=
  lyapunovMatrix2 100 24

theorem altitudeLyapunovP_def : altitudeLyapunovP = lyapunovMatrix2 100 24 := rfl

/-- Canonical horizontal Lyapunov matrix $P_{xy}$ for gains $(K_p^{xy}, K_d^{xy}) = (30, 15)$. -/
noncomputable def horizontalLyapunovP : Matrix (Fin 2) (Fin 2) ℝ :=
  lyapunovMatrix2 30 15

theorem horizontalLyapunovP_def : horizontalLyapunovP = lyapunovMatrix2 30 15 := rfl

/-- Exact rational entries of `altitudeLyapunovP` and numerical agreement with the rounded
entries reported in the source. -/
theorem altitudeLyapunovP_entries :
    altitudeLyapunovP 0 0 = 2669 / 1200 ∧
      altitudeLyapunovP 0 1 = 1 / 200 ∧
      altitudeLyapunovP 1 0 = 1 / 200 ∧
      altitudeLyapunovP 1 1 = 101 / 4800 ∧
      |altitudeLyapunovP 0 0 - 2.224| < 0.0002 ∧
      |altitudeLyapunovP 1 1 - 0.021| < 0.00005 := by
  have h00 : altitudeLyapunovP 0 0 = 2669 / 1200 := by norm_num [altitudeLyapunovP]
  have h01 : altitudeLyapunovP 0 1 = 1 / 200 := by norm_num [altitudeLyapunovP]
  have h10 : altitudeLyapunovP 1 0 = 1 / 200 := by norm_num [altitudeLyapunovP]
  have h11 : altitudeLyapunovP 1 1 = 101 / 4800 := by norm_num [altitudeLyapunovP]
  exact ⟨h00, h01, h10, h11, by rw [h00]; norm_num, by rw [h11]; norm_num⟩

/-- Exact rational entries of `horizontalLyapunovP` and numerical agreement with the rounded
entries reported in the source. -/
theorem horizontalLyapunovP_entries :
    horizontalLyapunovP 0 0 = 77 / 60 ∧
      horizontalLyapunovP 0 1 = 1 / 60 ∧
      horizontalLyapunovP 1 0 = 1 / 60 ∧
      horizontalLyapunovP 1 1 = 31 / 900 ∧
      |horizontalLyapunovP 0 0 - 1.283| < 0.0004 ∧
      |horizontalLyapunovP 0 1 - 0.017| < 0.0004 ∧
      |horizontalLyapunovP 1 1 - 0.034| < 0.0005 := by
  have h00 : horizontalLyapunovP 0 0 = 77 / 60 := by norm_num [horizontalLyapunovP]
  have h01 : horizontalLyapunovP 0 1 = 1 / 60 := by norm_num [horizontalLyapunovP]
  have h10 : horizontalLyapunovP 1 0 = 1 / 60 := by norm_num [horizontalLyapunovP]
  have h11 : horizontalLyapunovP 1 1 = 31 / 900 := by norm_num [horizontalLyapunovP]
  exact ⟨h00, h01, h10, h11, by rw [h00]; norm_num, by rw [h01]; norm_num, by rw [h11]; norm_num⟩

private lemma companion_lyapunov_deriv_identity {kp kd : ℝ} {d : ℝ → ℝ}
    (hkp : kp ≠ 0) (hkd : kd ≠ 0) {ζ : ℝ → Fin 2 → ℝ} {t v' : ℝ}
    (hζ : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, d t]) t)
    (hV : HasDerivAt
      (fun s ↦ (1 / 2 : ℝ) * dotProduct (ζ s) (lyapunovMatrix2 kp kd *ᵥ ζ s)) v' t) :
    v' = -(1 / 2 : ℝ) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) +
      (lyapunovMatrix2 kp kd 0 1 * ζ t 0 + lyapunovMatrix2 kp kd 1 1 * ζ t 1) * d t := by
  rw [HasDerivAt.unique hV (hasDerivAt_quadratic2 hζ)]
  simp [dotProduct, mulVec, Fin.sum_univ_two]
  field_simp; ring

private lemma companion_counterexample_at_unit {kp kd lam : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hover : 4 * kp < kd ^ 2)
    (hRate : 1 / 2 < lam * ((1 / 2 : ℝ) * lyapunovMatrix2 kp kd 0 0)) :
    let V : (Fin 2 → ℝ) → ℝ := fun ζ ↦ (1 / 2 : ℝ) * dotProduct ζ (lyapunovMatrix2 kp kd *ᵥ ζ)
    (∃ (ζ : ℝ → Fin 2 → ℝ) (v' : ℝ),
      ζ 0 = ![1, 0] ∧ (∀ s : ℝ, HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ s) s) ∧
      HasDerivAt (fun s ↦ V (ζ s)) v' 0 ∧ ¬ (v' ≤ -lam * V (ζ 0))) ∧
    (∀ {ζ : ℝ → Fin 2 → ℝ} {t v' : ℝ},
      ζ t = ![1, 0] → HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t) t →
      HasDerivAt (fun s ↦ V (ζ s)) v' t → ¬ (v' ≤ -lam * V (ζ t))) := by
  intro V
  have hForall : ∀ {ζ : ℝ → Fin 2 → ℝ} {t v' : ℝ},
      ζ t = ![1, 0] → HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t) t →
      HasDerivAt (fun s ↦ V (ζ s)) v' t → ¬ (v' ≤ -lam * V (ζ t)) := by
    intro ζ t v' hζt hζd hVd hLe
    have hζd' : HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, (0 : ℝ)]) t := by
      convert hζd using 1
      ext i; fin_cases i <;> simp
    have hv' := companion_lyapunov_deriv_identity (d := fun _ ↦ 0) hkp.ne' hkd.ne' hζd' hVd
    have hVal : V (ζ t) = (1 / 2 : ℝ) * lyapunovMatrix2 kp kd 0 0 := by
      simp [V, hζt, dotProduct, mulVec, Fin.sum_univ_two]
    have hv'Val : v' = -1 / 2 := by rw [hv', hζt]; norm_num
    rw [hv'Val, hVal] at hLe
    linarith
  refine ⟨?_, hForall⟩
  set σ : ℝ := Real.sqrt (kd ^ 2 - 4 * kp)
  have hσPos : 0 < σ := Real.sqrt_pos.mpr (sub_pos.mpr hover)
  have hσSq : σ ^ 2 = kd ^ 2 - 4 * kp := Real.sq_sqrt (sub_nonneg.mpr hover.le)
  set r1 : ℝ := (-kd + σ) / 2
  set r2 : ℝ := (-kd - σ) / 2
  have hDiff : r1 - r2 = σ := by dsimp [r1, r2]; ring
  have hProd : r1 * r2 = kp := by
    dsimp [r1, r2]
    linear_combination -hσSq / 4
  have hr1Sq : r1 ^ 2 = -kp - kd * r1 := by
    dsimp [r1]
    linear_combination hσSq / 4
  have hr2Sq : r2 ^ 2 = -kp - kd * r2 := by
    dsimp [r2]
    linear_combination hσSq / 4
  let ζ : ℝ → Fin 2 → ℝ := fun s ↦
    ![(-r2 * Real.exp (r1 * s) + r1 * Real.exp (r2 * s)) / σ,
      (r1 * r2 / σ) * (-Real.exp (r1 * s) + Real.exp (r2 * s))]
  have hζ0 : ζ 0 = ![1, 0] := by
    ext i; fin_cases i
    · change ((-r2 * Real.exp (r1 * 0) + r1 * Real.exp (r2 * 0)) / σ) = 1
      simp only [mul_zero, Real.exp_zero, mul_one]
      have : -r2 + r1 = σ := by linarith [hDiff]
      rw [this, div_self hσPos.ne']
    · simp [ζ]
  have hζd : ∀ s : ℝ, HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ s) s := by
    intro s
    have hExp1 : HasDerivAt (fun u : ℝ ↦ Real.exp (r1 * u)) (r1 * Real.exp (r1 * s)) s := by
      have h := ((hasDerivAt_id s).const_mul r1).exp
      simpa only [id_eq, mul_one, one_mul, mul_comm] using h
    have hExp2 : HasDerivAt (fun u : ℝ ↦ Real.exp (r2 * u)) (r2 * Real.exp (r2 * s)) s := by
      have h := ((hasDerivAt_id s).const_mul r2).exp
      simpa only [id_eq, mul_one, one_mul, mul_comm] using h
    rw [hasDerivAt_pi]
    intro i; fin_cases i
    · have h0 := ((hExp1.const_mul (-r2)).add (hExp2.const_mul r1)).div_const σ
      refine (h0.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [ζ])).congr_deriv ?_
      simp only [ζ, companionMatrix2_def, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      field_simp [hσPos.ne']
      ring
    · have h1 := (hExp1.neg.add hExp2).const_mul (r1 * r2 / σ)
      refine (h1.congr_of_eventuallyEq (Eventually.of_forall fun u ↦ by simp [ζ])).congr_deriv ?_
      simp only [ζ, companionMatrix2_def, mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.of_apply]
      have hAlg : (r1 * r2 / σ) * (-(r1 * Real.exp (r1 * s)) + r2 * Real.exp (r2 * s)) =
          -kp * ((-r2 * Real.exp (r1 * s) + r1 * Real.exp (r2 * s)) / σ) +
            -kd * (r1 * r2 / σ * (-Real.exp (r1 * s) + Real.exp (r2 * s))) := by
        have hLHS : r1 * r2 / σ * (-(r1 * Real.exp (r1 * s)) + r2 * Real.exp (r2 * s)) =
            (r2 * (-r1 ^ 2) * Real.exp (r1 * s) + r1 * r2 ^ 2 * Real.exp (r2 * s)) / σ := by ring
        have hRHS : -kp * ((-r2 * Real.exp (r1 * s) + r1 * Real.exp (r2 * s)) / σ) +
            -kd * (r1 * r2 / σ * (-Real.exp (r1 * s) + Real.exp (r2 * s))) =
            (r2 * (kp + kd * r1) * Real.exp (r1 * s) +
              (-kp * r1 - kd * r1 * r2) * Real.exp (r2 * s)) / σ := by ring
        rw [hLHS, hRHS]
        congr 1
        have he1 : -r1 ^ 2 = kp + kd * r1 := by linarith [hr1Sq]
        have he2 : r1 * r2 ^ 2 = -kp * r1 - kd * r1 * r2 := by
          calc r1 * r2 ^ 2 = r1 * (-kp - kd * r2) := by rw [hr2Sq]
            _ = -kp * r1 - kd * r1 * r2 := by ring
        rw [he1, he2]
      simpa using hAlg
  exact ⟨ζ, _, hζ0, hζd, hasDerivAt_quadratic2 (hζd 0),
    hForall hζ0 (hζd 0) (hasDerivAt_quadratic2 (hζd 0))⟩

/-- Counterexample to the claimed spectral decay rate $\lambda_z = 12 - \sqrt{44}$ for the
altitude companion-Lyapunov function $V_z(\zeta) = \tfrac{1}{2}\zeta^\top P_v \zeta$: there exists
a global disturbance-free ODE trajectory $\dot\zeta = A_m \zeta$ with $\zeta(0) = [1, 0]^\top$
(and along every disturbance-free trajectory passing through $[1, 0]^\top$), $\dot V_z(t) = -1/2$,
which strictly exceeds $-(12 - \sqrt{44}) V_z([1, 0]^\top) = -(12 - \sqrt{44})(2669/2400)$. -/
theorem counterexample_altitudeLyapunov_spectral_rate
    {γw γq : ℝ → ℝ} (hγw : ODE.IsClassK γw) (hγq : ODE.IsClassK γq) :
    let Vz : (Fin 2 → ℝ) → ℝ := fun ζ ↦ (1 / 2 : ℝ) * dotProduct ζ (altitudeLyapunovP *ᵥ ζ)
    (∃ (ζ : ℝ → Fin 2 → ℝ) (v' : ℝ),
      ζ 0 = ![1, 0] ∧
      (∀ s : ℝ, HasDerivAt ζ (companionMatrix2 100 24 *ᵥ ζ s) s) ∧
      HasDerivAt (fun s ↦ Vz (ζ s)) v' 0 ∧
      ¬ (v' ≤ -(12 - Real.sqrt 44) * Vz (ζ 0) + γw 0 + γq 0)) ∧
    (∀ {ζ : ℝ → Fin 2 → ℝ} {t v' : ℝ},
      ζ t = ![1, 0] →
      HasDerivAt ζ (companionMatrix2 100 24 *ᵥ ζ t) t →
      HasDerivAt (fun s ↦ Vz (ζ s)) v' t →
      ¬ (v' ≤ -(12 - Real.sqrt 44) * Vz (ζ t) + γw 0 + γq 0)) := by
  have hSqrt : Real.sqrt 44 < 30828 / 2669 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hRate : 1 / 2 < (12 - Real.sqrt 44) * ((1 / 2 : ℝ) * lyapunovMatrix2 100 24 0 0) := by
    change 1 / 2 < (12 - Real.sqrt 44) * ((1 / 2 : ℝ) * altitudeLyapunovP 0 0)
    rw [altitudeLyapunovP_entries.1]; linarith
  simpa only [altitudeLyapunovP, hγw.map_zero, hγq.map_zero, add_zero] using
    companion_counterexample_at_unit (kp := 100) (kd := 24)
      (by norm_num) (by norm_num) (by norm_num) hRate

/-- Counterexample to the claimed spectral decay rate $\lambda_{xy} = (15 - \sqrt{105})/2$ for the
horizontal companion-Lyapunov function $V_{xy}(\zeta) = \tfrac{1}{2}\zeta^\top P_{xy} \zeta$:
there exists a global disturbance-free ODE trajectory $\dot\zeta = A_{m,xy} \zeta$ with
$\zeta(0) = [1, 0]^\top$ (and along every disturbance-free trajectory passing through
$[1, 0]^\top$), $\dot V_{xy}(t) = -1/2$, which strictly exceeds
$-((15 - \sqrt{105})/2) V_{xy}([1, 0]^\top) = -((15 - \sqrt{105})/2)(77/120)$. -/
theorem counterexample_horizontalLyapunov_spectral_rate
    {γw γq : ℝ → ℝ} (hγw : ODE.IsClassK γw) (hγq : ODE.IsClassK γq) :
    let Vxy : (Fin 2 → ℝ) → ℝ := fun ζ ↦ (1 / 2 : ℝ) * dotProduct ζ (horizontalLyapunovP *ᵥ ζ)
    (∃ (ζ : ℝ → Fin 2 → ℝ) (v' : ℝ),
      ζ 0 = ![1, 0] ∧
      (∀ s : ℝ, HasDerivAt ζ (companionMatrix2 30 15 *ᵥ ζ s) s) ∧
      HasDerivAt (fun s ↦ Vxy (ζ s)) v' 0 ∧
      ¬ (v' ≤ -((15 - Real.sqrt 105) / 2) * Vxy (ζ 0) + γw 0 + γq 0)) ∧
    (∀ {ζ : ℝ → Fin 2 → ℝ} {t v' : ℝ},
      ζ t = ![1, 0] →
      HasDerivAt ζ (companionMatrix2 30 15 *ᵥ ζ t) t →
      HasDerivAt (fun s ↦ Vxy (ζ s)) v' t →
      ¬ (v' ≤ -((15 - Real.sqrt 105) / 2) * Vxy (ζ t) + γw 0 + γq 0)) := by
  have hSqrt : Real.sqrt 105 < 1035 / 77 := sqrt_lt_of_lt_sq (by norm_num) (by norm_num)
  have hRate :
      1 / 2 < ((15 - Real.sqrt 105) / 2) * ((1 / 2 : ℝ) * lyapunovMatrix2 30 15 0 0) := by
    change 1 / 2 < ((15 - Real.sqrt 105) / 2) * ((1 / 2 : ℝ) * horizontalLyapunovP 0 0)
    rw [horizontalLyapunovP_entries.1]; linarith
  simpa only [horizontalLyapunovP, hγw.map_zero, hγq.map_zero, add_zero] using
    companion_counterexample_at_unit (kp := 30) (kd := 15)
      (by norm_num) (by norm_num) (by norm_num) hRate

/-- Largest eigenvalue $\lambda_{\max}(P)$ of the $2 \times 2$ symmetric Lyapunov matrix
`lyapunovMatrix2 kp kd`. -/
noncomputable def lyapunovMaxEig2 (kp kd : ℝ) : ℝ :=
  let P := lyapunovMatrix2 kp kd
  ((P 0 0 + P 1 1) + Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)) / 2

theorem lyapunovMaxEig2_def (kp kd : ℝ) :
    lyapunovMaxEig2 kp kd =
      let P := lyapunovMatrix2 kp kd
      ((P 0 0 + P 1 1) + Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)) / 2 := rfl

private lemma symmMatrix2_quadratic_le_maxEig {a b d : ℝ} (x : Fin 2 → ℝ) :
    dotProduct x (symmMatrix2 a b d *ᵥ x) ≤
      (((a + d) + Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)) / 2) * (x 0 ^ 2 + x 1 ^ 2) := by
  rw [dotProduct_symmMatrix2_mulVec]
  set s := Real.sqrt ((a - d) ^ 2 + 4 * b ^ 2)
  have hsSq : s ^ 2 = (a - d) ^ 2 + 4 * b ^ 2 := Real.sq_sqrt (by positivity)
  have habs : |a - d| ≤ s := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg b])
  have hu : 0 ≤ s - (a - d) := sub_nonneg.mpr ((le_abs_self (a - d)).trans habs)
  have hv : 0 ≤ s + (a - d) := by linarith [neg_le_abs (a - d), habs]
  have huv : (s - (a - d)) * (s + (a - d)) = 4 * b ^ 2 := by linarith [hsSq]
  have hForm : 0 ≤ (s - (a - d)) * x 0 ^ 2 - 4 * b * x 0 * x 1 + (s + (a - d)) * x 1 ^ 2 := by
    by_cases hu0 : s - (a - d) = 0
    · have hb0 : b = 0 := by nlinarith [huv]
      have hZero : (0 : ℝ) * x 0 ^ 2 - 4 * 0 * x 0 * x 1 + (s + (a - d)) * x 1 ^ 2 =
          (s + (a - d)) * x 1 ^ 2 := by ring
      rw [hu0, hb0, hZero]
      exact mul_nonneg hv (sq_nonneg (x 1))
    · have huPos : 0 < s - (a - d) := lt_of_le_of_ne hu (Ne.symm hu0)
      have hMul : 0 ≤ (s - (a - d)) *
          ((s - (a - d)) * x 0 ^ 2 - 4 * b * x 0 * x 1 + (s + (a - d)) * x 1 ^ 2) := by
        have hEq : (s - (a - d)) *
            ((s - (a - d)) * x 0 ^ 2 - 4 * b * x 0 * x 1 + (s + (a - d)) * x 1 ^ 2) =
            ((s - (a - d)) * x 0 - 2 * b * x 1) ^ 2 +
              ((s - (a - d)) * (s + (a - d)) - 4 * b ^ 2) * x 1 ^ 2 := by ring
        rw [hEq, huv, sub_self, zero_mul, add_zero]; exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hMul huPos
  linarith

/-- For positive gains `0 < kp` and `0 < kd`, the largest eigenvalue `lyapunovMaxEig2 kp kd` is
strictly positive and strictly smaller than the trace `(lyapunovMatrix2 kp kd).trace`. -/
theorem lyapunovMaxEig2_pos_and_lt_trace {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd) :
    0 < lyapunovMaxEig2 kp kd ∧ lyapunovMaxEig2 kp kd < (lyapunovMatrix2 kp kd).trace := by
  let P := lyapunovMatrix2 kp kd
  have hP00 : 0 < P 0 0 := by dsimp only [P]; rw [lyapunovMatrix2_apply_00]; positivity
  have hP11 : 0 < P 1 1 := by dsimp only [P]; rw [lyapunovMatrix2_apply_11]; positivity
  have hDet : 0 < P 0 0 * P 1 1 - P 0 1 ^ 2 := by
    have hid : P 0 0 * P 1 1 - P 0 1 ^ 2 = (kd ^ 2 + (kp + 1) ^ 2) / (4 * kp * kd ^ 2) := by
      dsimp only [P]
      rw [lyapunovMatrix2_apply_00, lyapunovMatrix2_apply_11, lyapunovMatrix2_apply_01]
      field_simp; ring
    rw [hid]; positivity
  have hSqrtLt : Real.sqrt ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2) < P 0 0 + P 1 1 :=
    sqrt_lt_of_lt_sq (by linarith) (by linarith)
  have hTrace : P.trace = P 0 0 + P 1 1 := by simp [Matrix.trace, Fin.sum_univ_two]
  refine ⟨?_, ?_⟩
  · simp only [lyapunovMaxEig2]
    linarith [Real.sqrt_nonneg ((P 0 0 - P 1 1) ^ 2 + 4 * P 0 1 ^ 2)]
  · rw [hTrace]; simp only [lyapunovMaxEig2]; linarith

/-- Repaired companion-Lyapunov ISS decay theorem: keeping `V(ζ) = (1/2) * ζ ⬝ᵥ (P *ᵥ ζ)` with
`P = lyapunovMatrix2 kp kd` (`0 < kp`, `0 < kd`), for any `ε ∈ Set.Ioo 0 1`, along any closed-loop
trajectory `ζ'(t) = companionMatrix2 kp kd *ᵥ ζ(t) + ![0, d(t)]`, the derivative of `V ∘ ζ`
satisfies `v' ≤ -((1 - ε) / lyapunovMaxEig2 kp kd) * V (ζ t) + γ |d t|` for an explicit
class-$\mathcal{K}$ gain `γ`. -/
theorem iss_decay_companion_lyapunov {kp kd ε : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    let P := lyapunovMatrix2 kp kd
    let lambdaMax := lyapunovMaxEig2 kp kd
    let V : (Fin 2 → ℝ) → ℝ := fun ζ ↦ (1 / 2 : ℝ) * dotProduct ζ (P *ᵥ ζ)
    0 < lambdaMax ∧ lambdaMax < P.trace ∧
      ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
        ∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
          HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, d t]) t →
          HasDerivAt (fun s ↦ V (ζ s)) v' t →
          v' ≤ -((1 - ε) / lambdaMax) * V (ζ t) + γ |d t| := by
  intro P lambdaMax V
  obtain ⟨hLamPos, hLamTrace⟩ := lyapunovMaxEig2_pos_and_lt_trace hkp hkd
  have hP11 : 0 < P 1 1 := by dsimp only [P]; rw [lyapunovMatrix2_apply_11]; positivity
  have hcGain : 0 < (P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε) := by
    have hEps : 0 < ε := hε.1; positivity
  refine ⟨hLamPos, hLamTrace, fun r ↦ ((P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε)) * r ^ 2,
    (ODE.isClassK_pow (by norm_num)).const_mul hcGain, ?_⟩
  intro ζ d t v' hζd hVd
  have hv' := companion_lyapunov_deriv_identity hkp.ne' hkd.ne' hζd hVd
  have hQuad : 2 * V (ζ t) ≤ lambdaMax * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hRaw := symmMatrix2_quadratic_le_maxEig (a := P 0 0) (b := P 0 1) (d := P 1 1) (ζ t)
    have hEqP : symmMatrix2 (P 0 0) (P 0 1) (P 1 1) = P := rfl
    rw [hEqP] at hRaw
    dsimp only [V, lambdaMax, lyapunovMaxEig2]
    linarith
  have hDecayPart : ((1 - ε) / lambdaMax) * V (ζ t) ≤
      ((1 - ε) / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) := by
    have hOneSub : 0 < 1 - ε := sub_pos.mpr hε.2
    rw [div_mul_eq_mul_div, div_le_iff₀ hLamPos]; nlinarith
  have hDistPart : (P 0 1 * ζ t 0 + P 1 1 * ζ t 1) * d t -
      (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2) ≤
      ((P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε)) * |d t| ^ 2 := by
    rw [sq_abs]
    have hDiff : ((P 0 1 ^ 2 + P 1 1 ^ 2) / (2 * ε)) * d t ^ 2 -
        ((P 0 1 * ζ t 0 + P 1 1 * ζ t 1) * d t - (ε / 2) * (ζ t 0 ^ 2 + ζ t 1 ^ 2)) =
        (1 / (2 * ε)) * ((ε * ζ t 0 - P 0 1 * d t) ^ 2 +
          (ε * ζ t 1 - P 1 1 * d t) ^ 2) := by field_simp [hε.1.ne']; ring
    have hEps : 0 < ε := hε.1
    have hNonneg : 0 ≤ (1 / (2 * ε)) * ((ε * ζ t 0 - P 0 1 * d t) ^ 2 +
        (ε * ζ t 1 - P 1 1 * d t) ^ 2) := by positivity
    linarith
  linarith

/-- Sharp companion-Lyapunov ISS decay rates for the canonical altitude matrix $P_v$ and
horizontal matrix $P_{xy}$, strictly exceeding `4800 * (1 - ε) / 10777` and
`450 * (1 - ε) / 593` respectively for every `ε ∈ Set.Ioo 0 1`. -/
theorem canonical_companion_lyapunov_rates {ε : ℝ} (hε : ε ∈ Set.Ioo (0 : ℝ) 1) :
    4800 * (1 - ε) / 10777 < (1 - ε) / lyapunovMaxEig2 100 24 ∧
      450 * (1 - ε) / 593 < (1 - ε) / lyapunovMaxEig2 30 15 := by
  obtain ⟨hPosZ, hTrZ⟩ :=
    lyapunovMaxEig2_pos_and_lt_trace (kp := 100) (kd := 24) (by norm_num) (by norm_num)
  obtain ⟨hPosXY, hTrXY⟩ :=
    lyapunovMaxEig2_pos_and_lt_trace (kp := 30) (kd := 15) (by norm_num) (by norm_num)
  have hTrZVal : (lyapunovMatrix2 100 24).trace = 10777 / 4800 := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hTrXYVal : (lyapunovMatrix2 30 15).trace = 593 / 450 := by
    norm_num [Matrix.trace, Fin.sum_univ_two]
  have hOneSub : 0 < 1 - ε := sub_pos.mpr hε.2
  rw [hTrZVal] at hTrZ; rw [hTrXYVal] at hTrXY
  refine ⟨?_, ?_⟩
  · calc 4800 * (1 - ε) / 10777 = (1 - ε) / (10777 / 4800) := by ring
      _ < (1 - ε) / lyapunovMaxEig2 100 24 := div_lt_div_of_pos_left hOneSub hPosZ hTrZ
  · calc 450 * (1 - ε) / 593 = (1 - ε) / (593 / 450) := by ring
      _ < (1 - ε) / lyapunovMaxEig2 30 15 := div_lt_div_of_pos_left hOneSub hPosXY hTrXY

/-- Modal quadratic Lyapunov matrix $P_{\mathrm{modal}} = w_1 w_1^\top + w_2 w_2^\top$ built from
the left eigenvectors $w_1^\top = [-s_2, 1]$ and $w_2^\top = [-s_1, 1]$ of `companionMatrix2 kp kd`
in the overdamped regime $k_d^2 > 4 k_p$. -/
def modalLyapunovP (kp kd : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  symmMatrix2 (kd ^ 2 - 2 * kp) kd 2

theorem modalLyapunovP_def (kp kd : ℝ) :
    modalLyapunovP kp kd = symmMatrix2 (kd ^ 2 - 2 * kp) kd 2 := rfl

@[simp] theorem modalLyapunovP_apply_00 (kp kd : ℝ) :
    modalLyapunovP kp kd 0 0 = kd ^ 2 - 2 * kp := rfl
@[simp] theorem modalLyapunovP_apply_01 (kp kd : ℝ) : modalLyapunovP kp kd 0 1 = kd := rfl
@[simp] theorem modalLyapunovP_apply_10 (kp kd : ℝ) : modalLyapunovP kp kd 1 0 = kd := rfl
@[simp] theorem modalLyapunovP_apply_11 (kp kd : ℝ) : modalLyapunovP kp kd 1 1 = 2 := rfl

/-- Dominant closed-loop spectral decay rate $\alpha = |s_1| = (k_d - \sqrt{k_d^2 - 4 k_p})/2$
for overdamped gains $k_d^2 > 4 k_p$. -/
noncomputable def modalDecayRate (kp kd : ℝ) : ℝ :=
  (kd - Real.sqrt (kd ^ 2 - 4 * kp)) / 2

@[simp]
theorem modalDecayRate_def (kp kd : ℝ) :
    modalDecayRate kp kd = (kd - Real.sqrt (kd ^ 2 - 4 * kp)) / 2 := rfl

/-- For positive overdamped gains (`0 < kp`, `0 < kd`, `4 * kp < kd ^ 2`), `modalLyapunovP kp kd`
is symmetric and positive definite, and `modalDecayRate kp kd` is strictly positive. -/
theorem modalLyapunovP_posDef_and_rate_pos {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hover : 4 * kp < kd ^ 2) :
    (modalLyapunovP kp kd).IsSymm ∧ (modalLyapunovP kp kd).PosDef ∧
      0 < modalDecayRate kp kd := by
  refine ⟨symmMatrix2_isSymm _ _ _, symmMatrix2_posDef (by linarith) (by linarith), ?_⟩
  rw [modalDecayRate_def]
  linarith [sqrt_lt_of_lt_sq hkd (by linarith : kd ^ 2 - 4 * kp < kd ^ 2)]

/-- Repaired modal-Lyapunov ISS decay theorem: for overdamped gains (`0 < kp`, `0 < kd`,
`4 * kp < kd ^ 2`), the modal quadratic Lyapunov function
`V_modal(ζ) = (1/2) * ζ ⬝ᵥ (modalLyapunovP kp kd *ᵥ ζ)` achieves the exact closed-loop spectral
decay rate `α = modalDecayRate kp kd` along any disturbed trajectory
`ζ'(t) = companionMatrix2 kp kd *ᵥ ζ(t) + ![0, d(t)]`. -/
theorem iss_decay_modal_lyapunov {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (hover : 4 * kp < kd ^ 2) :
    let α := modalDecayRate kp kd
    let Vmodal : (Fin 2 → ℝ) → ℝ := fun ζ ↦ (1 / 2 : ℝ) * dotProduct ζ (modalLyapunovP kp kd *ᵥ ζ)
    0 < α ∧
      ∃ γ : ℝ → ℝ, ODE.IsClassK γ ∧
        ∀ {ζ : ℝ → Fin 2 → ℝ} {d : ℝ → ℝ} {t v' : ℝ},
          HasDerivAt ζ (companionMatrix2 kp kd *ᵥ ζ t + ![0, d t]) t →
          HasDerivAt (fun s ↦ Vmodal (ζ s)) v' t →
          v' ≤ -α * Vmodal (ζ t) + γ |d t| := by
  intro α Vmodal
  obtain ⟨_, _, hαPos⟩ := modalLyapunovP_posDef_and_rate_pos hkp hkd hover
  refine ⟨hαPos, fun r ↦ (1 / α) * r ^ 2,
    (ODE.isClassK_pow (by norm_num)).const_mul (one_div_pos.mpr hαPos), ?_⟩
  intro ζ d t v' hζd hVd
  set σ := Real.sqrt (kd ^ 2 - 4 * kp)
  have hσNonneg : 0 ≤ σ := Real.sqrt_nonneg _
  have hσSq : σ ^ 2 = kd ^ 2 - 4 * kp := Real.sq_sqrt (by linarith)
  set z1 : ℝ := ((kd + σ) / 2) * ζ t 0 + ζ t 1
  set z2 : ℝ := ((kd - σ) / 2) * ζ t 0 + ζ t 1
  have hVeq : Vmodal (ζ t) = (1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2) := by
    simp only [Vmodal, modalLyapunovP, dotProduct_symmMatrix2_mulVec, z1, z2]
    linear_combination -(ζ t 0 ^ 2 / 4) * hσSq
  have hMv : companionMatrix2 kp kd *ᵥ ζ t + ![0, d t] =
      ![ζ t 1, -kp * ζ t 0 - kd * ζ t 1 + d t] := by
    ext i; fin_cases i <;> simp [mulVec, dotProduct, Fin.sum_univ_two]; ring
  have hv'eq : v' = -α * z1 ^ 2 - ((kd + σ) / 2) * z2 ^ 2 + (z1 + z2) * d t := by
    rw [HasDerivAt.unique hVd (hasDerivAt_quadratic2 hζd), hMv]
    simp only [dotProduct, mulVec, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      symmMatrix2_apply_00, symmMatrix2_apply_01, symmMatrix2_apply_10, symmMatrix2_apply_11,
      α, modalDecayRate_def, z1, z2, σ]
    linear_combination (-(kd * ζ t 0 ^ 2 / 4) - ζ t 0 * ζ t 1) * hσSq
  rw [hVeq, hv'eq]
  dsimp only
  rw [sq_abs]
  have hRateSum : (kd + σ) / 2 = α + σ := by simp only [α, modalDecayRate_def, σ]; ring
  rw [hRateSum]
  refine le_of_mul_le_mul_left ?_ (by positivity : 0 < 2 * α)
  have hInv : α * (1 / α) = 1 := mul_one_div_cancel hαPos.ne'
  have hDiff : (2 * α) * (-α * ((1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2)) + (1 / α) * d t ^ 2) -
      (2 * α) * (-α * z1 ^ 2 - (α + σ) * z2 ^ 2 + (z1 + z2) * d t) =
      (α * z1 - d t) ^ 2 + (α * z2 - d t) ^ 2 + 2 * α * σ * z2 ^ 2 := by
    calc (2 * α) * (-α * ((1 / 2 : ℝ) * (z1 ^ 2 + z2 ^ 2)) + (1 / α) * d t ^ 2) -
          (2 * α) * (-α * z1 ^ 2 - (α + σ) * z2 ^ 2 + (z1 + z2) * d t)
        = α ^ 2 * z1 ^ 2 + (α ^ 2 + 2 * α * σ) * z2 ^ 2 - 2 * α * (z1 + z2) * d t +
            2 * (α * (1 / α)) * d t ^ 2 := by ring
      _ = (α * z1 - d t) ^ 2 + (α * z2 - d t) ^ 2 + 2 * α * σ * z2 ^ 2 := by
          rw [hInv]; ring
  have hNonneg : 0 ≤ (α * z1 - d t) ^ 2 + (α * z2 - d t) ^ 2 + 2 * α * σ * z2 ^ 2 := by
    positivity
  linarith

/-- Ordering and canonical numerical values of the dominant spectral rates
$\alpha_{xy} = (15 - \sqrt{105})/2 < \alpha_z = 12 - \sqrt{44}$. -/
theorem canonical_spectral_rates_ordering_and_approx :
    modalDecayRate 30 15 < modalDecayRate 100 24 ∧
      |modalDecayRate 100 24 - 5.37| < 0.005 ∧
      |modalDecayRate 30 15 - 2.38| < 0.005 := by
  have hZ : (24 : ℝ) ^ 2 - 4 * 100 = 176 := by norm_num
  have hXY : (15 : ℝ) ^ 2 - 4 * 30 = 105 := by norm_num
  have hZLow := lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 13.266)
    (by norm_num : (13.266 : ℝ) ^ 2 < 176)
  have hZUp := sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 13.267)
    (by norm_num : (176 : ℝ) < 13.267 ^ 2)
  have hXYLow := lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 10.246)
    (by norm_num : (10.246 : ℝ) ^ 2 < 105)
  have hXYUp := sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 10.247)
    (by norm_num : (105 : ℝ) < 10.247 ^ 2)
  rw [modalDecayRate_def, modalDecayRate_def, hZ, hXY]
  refine ⟨by linarith, ?_, ?_⟩
  · rw [abs_sub_lt_iff]; constructor <;> linarith
  · rw [abs_sub_lt_iff]; constructor <;> linarith

end LyapunovISS

/-! ### 4. Pendulum Damping Invariance -/

section PendulumDampingInvariance

/-- Effective anti-swing damping coefficient $B_{\mathrm{swing}} = m_L g k_{\mathrm{swing}} / L$
summed across all $N_s$ surviving cables. -/
noncomputable def antiSwingDamping (mL g kSwing L : ℝ) : ℝ := mL * g * kSwing / L

@[simp] theorem antiSwingDamping_def (mL g kSwing L : ℝ) :
    antiSwingDamping mL g kSwing L = mL * g * kSwing / L := rfl

/-- Closed-loop payload pendulum damping ratio $\zeta = B_{\mathrm{swing}} / (2 m_L \omega_p)$. -/
noncomputable def pendulumDampingRatio (Bswing mL omegaP : ℝ) : ℝ := Bswing / (2 * mL * omegaP)

@[simp] theorem pendulumDampingRatio_def (Bswing mL omegaP : ℝ) :
    pendulumDampingRatio Bswing mL omegaP = Bswing / (2 * mL * omegaP) := rfl

/-- Invariance of the aggregate steady-state vertical cable tension
$N_s T_i^{\mathrm{ss}} = m_L g$ across all nonzero survivor counts $N_s$. -/
theorem steady_state_total_tension_invariant {Ns : ℕ} (hNs : Ns ≠ 0) (mL g : ℝ) :
    (Ns : ℝ) * (mL * g / (Ns : ℝ)) = mL * g :=
  mul_div_cancel₀ (mL * g) (Nat.cast_ne_zero.mpr hNs)

/-- Invariance of the payload pendulum damping ratio:
$\zeta = \frac{k_{\mathrm{swing}}}{2}\sqrt{g/L}$, independent of both survivor count $N_s$ and
payload mass $m_L$. -/
theorem pendulum_damping_ratio_invariant {mL g L : ℝ} (hmL : 0 < mL) (hg : 0 < g) (hL : 0 < L)
    (kSwing : ℝ) :
    pendulumDampingRatio (antiSwingDamping mL g kSwing L) mL (pendulumNatFreq g L) =
      (kSwing / 2) * Real.sqrt (g / L) := by
  rw [pendulumDampingRatio_def, antiSwingDamping_def, pendulumNatFreq_def]
  have hSqrtSq : Real.sqrt (g / L) * Real.sqrt (g / L) = g / L :=
    Real.mul_self_sqrt (div_pos hg hL).le
  have hSqrtNe : Real.sqrt (g / L) ≠ 0 := (Real.sqrt_pos.mpr (div_pos hg hL)).ne'
  calc (mL * g * kSwing / L) / (2 * mL * Real.sqrt (g / L))
      = (mL * (g / L) * kSwing) / (2 * mL * Real.sqrt (g / L)) := by ring
    _ = (mL * (Real.sqrt (g / L) * Real.sqrt (g / L)) * kSwing) /
          (2 * mL * Real.sqrt (g / L)) := by rw [hSqrtSq]
    _ = (kSwing / 2) * Real.sqrt (g / L) := by field_simp [hmL.ne', hSqrtNe]

/-- At the canonical baseline parameters ($m_L = 10\,\mathrm{kg}$, $g = 9.81\,\mathrm{m/s^2}$,
$k_{\mathrm{swing}} = 0.8$, $L = 1.25\,\mathrm{m}$), $B_{\mathrm{swing}} = 62.784$
and the pendulum damping ratio satisfies $\zeta > 1.12 > 1$ (overdamped) for every
$N_s \ge 2$. -/
theorem canonical_pendulum_overdamped {Ns : ℕ} (hNs : 2 ≤ Ns) :
    (Ns : ℝ) * (10 * 9.81 / (Ns : ℝ)) = 98.1 ∧
      |antiSwingDamping 10 9.81 0.8 1.25 - 62.8| < 0.02 ∧
      1 < (1.12 : ℝ) ∧
      (1.12 : ℝ) <
        pendulumDampingRatio (antiSwingDamping 10 9.81 0.8 1.25) 10 (pendulumNatFreq 9.81 1.25) ∧
      pendulumDampingRatio (antiSwingDamping 10 9.81 0.8 1.25) 10 (pendulumNatFreq 9.81 1.25) <
        1.121 := by
  have hTot : (Ns : ℝ) * (10 * 9.81 / (Ns : ℝ)) = 98.1 := by
    rw [steady_state_total_tension_invariant (by omega : Ns ≠ 0) 10 9.81]; norm_num
  have hB : |antiSwingDamping 10 9.81 0.8 1.25 - 62.8| < 0.02 := by
    rw [antiSwingDamping_def]; norm_num
  rw [pendulum_damping_ratio_invariant (by norm_num) (by norm_num) (by norm_num) 0.8]
  have hLow := lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 2.80)
    (by norm_num : (2.80 : ℝ) ^ 2 < 9.81 / 1.25)
  have hUp := sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 2.8025)
    (by norm_num : (9.81 : ℝ) / 1.25 < 2.8025 ^ 2)
  exact ⟨hTot, hB, by norm_num, by linarith, by linarith⟩

end PendulumDampingInvariance

/-! ### 5. Bounded Fault Jump with Explicit Class-$\mathcal{K}$ Gain $\chi$ -/

section FaultJumpBound

/-- Coordinate restriction map $\Pi_{\mathcal{S}^+ \leftarrow \mathcal{S}^-}$ restricting a
pre-fault vector indexed by `Sminus` to the post-fault survivor subset `Splus ⊆ Sminus`. -/
def restrictSurvivors {N : ℕ} {Splus Sminus : Finset (Fin N)} (hS : Splus ⊆ Sminus)
    (v : Sminus → ℝ) : Splus → ℝ :=
  fun i ↦ v ⟨i.1, hS i.2⟩

theorem restrictSurvivors_def {N : ℕ} {Splus Sminus : Finset (Fin N)} (hS : Splus ⊆ Sminus)
    (v : Sminus → ℝ) :
    restrictSurvivors hS v = fun i ↦ v ⟨i.1, hS i.2⟩ := rfl

@[simp] theorem restrictSurvivors_apply {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) (v : Sminus → ℝ) (i : Splus) :
    restrictSurvivors hS v i = v ⟨i.1, hS i.2⟩ := rfl

@[simp] theorem restrictSurvivors_zero {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) :
    restrictSurvivors hS (0 : Sminus → ℝ) = 0 := rfl

/-- Restricting a pre-fault vector to a surviving subset `Splus ⊆ Sminus` does not increase the
sum of squared coordinates. -/
theorem sum_sq_restrictSurvivors_le {N : ℕ} {Splus Sminus : Finset (Fin N)} (hS : Splus ⊆ Sminus)
    (v : Sminus → ℝ) :
    ∑ i : Splus, (restrictSurvivors hS v i) ^ 2 ≤ ∑ j : Sminus, (v j) ^ 2 := by
  let emb : Splus ↪ Sminus := ⟨fun i ↦ ⟨i.1, hS i.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hMap : ∑ i : Splus, (restrictSurvivors hS v i) ^ 2 =
      ∑ j ∈ Finset.univ.map emb, (v j) ^ 2 := by rw [Finset.sum_map]; rfl
  rw [hMap]
  exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ sq_nonneg (v j)

/-- Tension-channel quadratic Lyapunov contribution
$\kappa_V V_{\mathrm{tension}}(\varepsilon_T) = \tfrac{\kappa_V}{2}\sum_{i \in \mathcal{S}}
\varepsilon_{T,i}^2$. -/
noncomputable def tensionLyapunov {S : Type*} [Fintype S] (kappaV : ℝ) (epsT : S → ℝ) : ℝ :=
  (kappaV / 2) * ∑ i : S, (epsT i) ^ 2

@[simp] theorem tensionLyapunov_def {S : Type*} [Fintype S] (kappaV : ℝ) (epsT : S → ℝ) :
    tensionLyapunov kappaV epsT = (kappaV / 2) * ∑ i : S, (epsT i) ^ 2 := rfl

/-- Composite tracking-and-tension Lyapunov value
$V = V_{\mathrm{track}} + \kappa_V V_{\mathrm{tension}}$. -/
noncomputable def compositeLyapunov {S : Type*} [Fintype S]
    (Vtrack kappaV : ℝ) (epsT : S → ℝ) : ℝ :=
  Vtrack + tensionLyapunov kappaV epsT

@[simp] theorem compositeLyapunov_def {S : Type*} [Fintype S] (Vtrack kappaV : ℝ) (epsT : S → ℝ) :
    compositeLyapunov Vtrack kappaV epsT = Vtrack + tensionLyapunov kappaV epsT := rfl

/-- Single-axis quadratic tracking Lyapunov contribution $\tfrac{1}{2}\zeta^\top P \zeta$. -/
noncomputable def droneChannelLyapunov (P : Matrix (Fin 2) (Fin 2) ℝ) (ep ev : ℝ) : ℝ :=
  (1 / 2 : ℝ) * dotProduct ![ep, ev] (P *ᵥ ![ep, ev])

@[simp] theorem droneChannelLyapunov_def (P : Matrix (Fin 2) (Fin 2) ℝ) (ep ev : ℝ) :
    droneChannelLyapunov P ep ev = (1 / 2 : ℝ) * dotProduct ![ep, ev] (P *ᵥ ![ep, ev]) := rfl

/-- Full 3D multi-UAV tracking Lyapunov function
$V_{\mathrm{track}}(\vect e_p, \vect e_v) = \sum_{i \in \mathcal{S}} \bigl(w_z V_{z,i} +
w_{xy}(V_{x,i} + V_{y,i})\bigr)$ built from `altitudeLyapunovP` and `horizontalLyapunovP`. -/
noncomputable def trackingLyapunov {S : Type*} [Fintype S]
    (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) : ℝ :=
  ∑ i : S, (wZ * droneChannelLyapunov altitudeLyapunovP (ep i 2) (ev i 2) +
    wXY * (droneChannelLyapunov horizontalLyapunovP (ep i 0) (ev i 0) +
      droneChannelLyapunov horizontalLyapunovP (ep i 1) (ev i 1)))

@[simp] theorem trackingLyapunov_def {S : Type*} [Fintype S]
    (wZ wXY : ℝ) (ep ev : S → Fin 3 → ℝ) :
    trackingLyapunov wZ wXY ep ev =
      ∑ i : S, (wZ * droneChannelLyapunov altitudeLyapunovP (ep i 2) (ev i 2) +
        wXY * (droneChannelLyapunov horizontalLyapunovP (ep i 0) (ev i 0) +
          droneChannelLyapunov horizontalLyapunovP (ep i 1) (ev i 1))) := rfl

private lemma droneChannelLyapunov_nonneg {kp kd : ℝ} (hkp : 0 < kp) (hkd : 0 < kd)
    (ep ev : ℝ) : 0 ≤ droneChannelLyapunov (lyapunovMatrix2 kp kd) ep ev := by
  rw [droneChannelLyapunov_def]
  have hPd := (lyapunovMatrix2_posDef hkp hkd).posSemidef.dotProduct_mulVec_nonneg ![ep, ev]
  rw [star_trivial] at hPd
  linarith

/-- Under kinematic continuity across a cable severance (`epPlus i = epMinus ⟨i.1, hS i.2⟩` and
`evPlus i = evMinus ⟨i.1, hS i.2⟩`), the concrete 3D multi-UAV tracking Lyapunov function is
non-increasing across the fault transition. -/
theorem trackingLyapunov_restrict_le {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) {wZ wXY : ℝ} (hwZ : 0 ≤ wZ) (hwXY : 0 ≤ wXY)
    {epPlus : Splus → Fin 3 → ℝ} {epMinus : Sminus → Fin 3 → ℝ}
    {evPlus : Splus → Fin 3 → ℝ} {evMinus : Sminus → Fin 3 → ℝ}
    (hKin : ∀ i : Splus, epPlus i = epMinus ⟨i.1, hS i.2⟩ ∧ evPlus i = evMinus ⟨i.1, hS i.2⟩) :
    trackingLyapunov wZ wXY epPlus evPlus ≤ trackingLyapunov wZ wXY epMinus evMinus := by
  let f : Sminus → ℝ := fun j ↦
    wZ * droneChannelLyapunov altitudeLyapunovP (epMinus j 2) (evMinus j 2) +
      wXY * (droneChannelLyapunov horizontalLyapunovP (epMinus j 0) (evMinus j 0) +
        droneChannelLyapunov horizontalLyapunovP (epMinus j 1) (evMinus j 1))
  let emb : Splus ↪ Sminus := ⟨fun i ↦ ⟨i.1, hS i.2⟩, fun _ _ h ↦ Subtype.ext (Subtype.mk.inj h)⟩
  have hLHS : trackingLyapunov wZ wXY epPlus evPlus = ∑ j ∈ Finset.univ.map emb, f j := by
    rw [Finset.sum_map, trackingLyapunov_def]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    obtain ⟨hpi, hvi⟩ := hKin i
    rw [hpi, hvi]
    rfl
  rw [hLHS, trackingLyapunov_def]
  refine Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun j _ _ ↦ ?_
  exact add_nonneg
    (mul_nonneg hwZ (droneChannelLyapunov_nonneg (by norm_num) (by norm_num) _ _))
    (mul_nonneg hwXY (add_nonneg
      (droneChannelLyapunov_nonneg (by norm_num) (by norm_num) _ _)
      (droneChannelLyapunov_nonneg (by norm_num) (by norm_num) _ _)))

/-- Bounded fault jump with explicit class-$\mathcal{K}$ gain
$\chi(\Delta_f) = \bar c_f (\Delta_f + \Delta_f^2)$, where
$\bar c_f = \kappa_V \max(M_\varepsilon, 1/2) > 0$. -/
theorem bounded_fault_jump_with_explicit_chi {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) {VtrackPlus VtrackMinus : ℝ} (hTrack : VtrackPlus ≤ VtrackMinus)
    {kappaV M_eps : ℝ} (hKappa : 0 < kappaV)
    (epsT_minus : EuclideanSpace ℝ Sminus) (hM : ‖epsT_minus‖ ≤ M_eps)
    (bf : Splus → ℝ) :
    let cBarF := kappaV * max M_eps (1 / 2 : ℝ)
    let χ : ℝ → ℝ := fun Δ ↦ cBarF * (Δ + Δ ^ 2)
    let Δf := Real.sqrt (∑ i : Splus, (bf i) ^ 2)
    let epsT_plus := restrictSurvivors hS epsT_minus - bf
    0 < cBarF ∧ ODE.IsClassK χ ∧
      compositeLyapunov VtrackPlus kappaV epsT_plus ≤
        compositeLyapunov VtrackMinus kappaV epsT_minus + χ Δf := by
  intro cBarF χ Δf epsT_plus
  have hcBarF : 0 < cBarF := mul_pos hKappa (lt_of_lt_of_le (by norm_num) (le_max_right _ _))
  refine ⟨hcBarF, (ODE.isClassK_id.add (ODE.isClassK_pow (by norm_num))).const_mul hcBarF, ?_⟩
  have hU_sq := sum_sq_restrictSurvivors_le hS epsT_minus
  have hNormSq : ∑ j : Sminus, (epsT_minus j) ^ 2 = ‖epsT_minus‖ ^ 2 :=
    (EuclideanSpace.real_norm_sq_eq epsT_minus).symm
  have hMNonneg : 0 ≤ M_eps := (norm_nonneg epsT_minus).trans hM
  have hUBd : ∑ i : Splus, (restrictSurvivors hS epsT_minus i) ^ 2 ≤ M_eps ^ 2 := by
    calc ∑ i : Splus, (restrictSurvivors hS epsT_minus i) ^ 2
        ≤ ∑ j : Sminus, (epsT_minus j) ^ 2 := hU_sq
      _ = ‖epsT_minus‖ ^ 2 := hNormSq
      _ ≤ M_eps ^ 2 := sq_le_sq' (by linarith [norm_nonneg epsT_minus]) hM
  have hCS := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (restrictSurvivors hS epsT_minus) bf
  have hΔfSq : Δf ^ 2 = ∑ i : Splus, (bf i) ^ 2 :=
    Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  have hΔfNonneg : 0 ≤ Δf := Real.sqrt_nonneg _
  have hCrossSq : (∑ i : Splus, restrictSurvivors hS epsT_minus i * bf i) ^ 2 ≤
      (M_eps * Δf) ^ 2 := by
    calc (∑ i : Splus, restrictSurvivors hS epsT_minus i * bf i) ^ 2
        ≤ (∑ i : Splus, (restrictSurvivors hS epsT_minus i) ^ 2) * ∑ i : Splus, (bf i) ^ 2 := hCS
      _ ≤ M_eps ^ 2 * Δf ^ 2 := by
          rw [← hΔfSq]
          exact mul_le_mul_of_nonneg_right hUBd (sq_nonneg Δf)
      _ = (M_eps * Δf) ^ 2 := by ring
  have hCrossNeg : -(∑ i : Splus, restrictSurvivors hS epsT_minus i * bf i) ≤ M_eps * Δf :=
    neg_le.mp (abs_le_of_sq_le_sq' hCrossSq (mul_nonneg hMNonneg hΔfNonneg)).1
  have hExpand : ∑ i : Splus, (epsT_plus i) ^ 2 =
      ∑ i : Splus, (restrictSurvivors hS epsT_minus i) ^ 2 -
        2 * (∑ i : Splus, restrictSurvivors hS epsT_minus i * bf i) +
        ∑ i : Splus, (bf i) ^ 2 := by
    have hTerm : ∀ i : Splus, (epsT_plus i) ^ 2 =
        (restrictSurvivors hS epsT_minus i) ^ 2 -
          2 * (restrictSurvivors hS epsT_minus i * bf i) + (bf i) ^ 2 := fun i ↦ by
      simp only [epsT_plus, Pi.sub_apply]; ring
    simp_rw [hTerm, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum]
  have hDiffLe : tensionLyapunov kappaV epsT_plus - tensionLyapunov kappaV epsT_minus ≤
      kappaV * (M_eps * Δf + (1 / 2 : ℝ) * Δf ^ 2) := by
    rw [tensionLyapunov_def, tensionLyapunov_def, hExpand, ← hΔfSq]
    nlinarith
  have hMaxBound : M_eps * Δf + (1 / 2 : ℝ) * Δf ^ 2 ≤
      max M_eps (1 / 2 : ℝ) * (Δf + Δf ^ 2) := by
    have h1 := mul_le_mul_of_nonneg_right (le_max_left M_eps (1 / 2 : ℝ)) hΔfNonneg
    have h2 := mul_le_mul_of_nonneg_right (le_max_right M_eps (1 / 2 : ℝ)) (sq_nonneg Δf)
    linarith
  have hChiBound : kappaV * (M_eps * Δf + (1 / 2 : ℝ) * Δf ^ 2) ≤ χ Δf := by
    calc kappaV * (M_eps * Δf + (1 / 2 : ℝ) * Δf ^ 2)
        ≤ kappaV * (max M_eps (1 / 2 : ℝ) * (Δf + Δf ^ 2)) :=
          mul_le_mul_of_nonneg_left hMaxBound hKappa.le
      _ = χ Δf := by simp [χ, cBarF, mul_assoc]
  simp only [compositeLyapunov_def]
  linarith

/-- Concrete kinematic-and-tension fault jump theorem combining `trackingLyapunov_restrict_le` and
`bounded_fault_jump_with_explicit_chi` on the full multi-UAV state `(ep, ev, epsT)`. -/
theorem bounded_fault_jump_kinematic_concrete {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) {wZ wXY kappaV M_eps : ℝ}
    (hwZ : 0 ≤ wZ) (hwXY : 0 ≤ wXY) (hKappa : 0 < kappaV)
    {epPlus : Splus → Fin 3 → ℝ} {epMinus : Sminus → Fin 3 → ℝ}
    {evPlus : Splus → Fin 3 → ℝ} {evMinus : Sminus → Fin 3 → ℝ}
    (hKin : ∀ i : Splus, epPlus i = epMinus ⟨i.1, hS i.2⟩ ∧ evPlus i = evMinus ⟨i.1, hS i.2⟩)
    (epsT_minus : EuclideanSpace ℝ Sminus) (hM : ‖epsT_minus‖ ≤ M_eps) (bf : Splus → ℝ) :
    let cBarF := kappaV * max M_eps (1 / 2 : ℝ)
    let χ : ℝ → ℝ := fun Δ ↦ cBarF * (Δ + Δ ^ 2)
    let Δf := Real.sqrt (∑ i : Splus, (bf i) ^ 2)
    let epsT_plus := restrictSurvivors hS epsT_minus - bf
    compositeLyapunov (trackingLyapunov wZ wXY epPlus evPlus) kappaV epsT_plus ≤
      compositeLyapunov (trackingLyapunov wZ wXY epMinus evMinus) kappaV epsT_minus + χ Δf :=
  (bounded_fault_jump_with_explicit_chi hS
    (trackingLyapunov_restrict_le hS hwZ hwXY hKin) hKappa epsT_minus hM bf).2.2

/-- Symmetric equal-sharing hover reduction: when `epsT_minus = 0` prior to severance, the linear
term in $\chi(\Delta_f)$ vanishes, giving `V_plus ≤ V_minus + (kappaV / 2) * Δf ^ 2` for the
unnormalized tension Lyapunov function and
`V_avg_plus ≤ V_avg_minus + (kappaV / (2 * Ns)) * Δf ^ 2` for the $N_s$-averaged Lyapunov
function. -/
theorem bounded_fault_jump_symmetric_hover {N : ℕ} {Splus Sminus : Finset (Fin N)}
    (hS : Splus ⊆ Sminus) {VtrackPlus VtrackMinus kappaV : ℝ}
    (hTrack : VtrackPlus ≤ VtrackMinus) (bf : Splus → ℝ) :
    let Δf := Real.sqrt (∑ i : Splus, (bf i) ^ 2)
    let epsT_plus := restrictSurvivors hS (0 : EuclideanSpace ℝ Sminus) - bf
    compositeLyapunov VtrackPlus kappaV epsT_plus ≤
      compositeLyapunov VtrackMinus kappaV (0 : EuclideanSpace ℝ Sminus) +
        (kappaV / 2) * Δf ^ 2 ∧
    (0 < Splus.card →
      VtrackPlus + (kappaV / (2 * (Splus.card : ℝ))) * ∑ i : Splus, (epsT_plus i) ^ 2 ≤
        VtrackMinus + (kappaV / (2 * (Splus.card : ℝ))) * ∑ j : Sminus,
          ((0 : EuclideanSpace ℝ Sminus) j) ^ 2 +
          (kappaV / (2 * (Splus.card : ℝ))) * Δf ^ 2) := by
  intro Δf epsT_plus
  have hSumEq : ∑ i : Splus, (epsT_plus i) ^ 2 = Δf ^ 2 := by
    have hZero : ∀ i : Splus, epsT_plus i = -bf i := fun i ↦ by simp [epsT_plus]
    simp_rw [hZero, neg_sq]
    exact (Real.sq_sqrt (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)).symm
  refine ⟨?_, fun _ ↦ ?_⟩ <;>
    simp only [compositeLyapunov_def, tensionLyapunov_def, PiLp.zero_apply, ne_eq,
      OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, Finset.sum_const_zero, mul_zero,
      add_zero, hSumEq] <;>
    linarith

end FaultJumpBound

/-! ### 6. Dwell-Cycle Contraction and Empirical Proxy Ratio Decomposition -/

section DwellCycleContraction

/-- Per-fault-cycle contraction factor $\rho = \exp(-\alpha_{\min}\tau_{\mathrm{pend}})$. -/
noncomputable def dwellContraction (alphaMin tauPend : ℝ) : ℝ :=
  Real.exp (-alphaMin * tauPend)

@[simp] theorem dwellContraction_def (alphaMin tauPend : ℝ) :
    dwellContraction alphaMin tauPend = Real.exp (-alphaMin * tauPend) := rfl

/-- For positive decay rate `0 < alphaMin` and positive pendulum period `0 < tauPend`, the
dwell-cycle contraction factor satisfies `0 < ρ < 1`. -/
theorem dwellContraction_mem_Ioo {alphaMin tauPend : ℝ} (hAlpha : 0 < alphaMin)
    (hTau : 0 < tauPend) :
    0 < dwellContraction alphaMin tauPend ∧ dwellContraction alphaMin tauPend < 1 := by
  rw [dwellContraction_def]
  exact ⟨Real.exp_pos _, Real.exp_lt_one_iff.mpr (by nlinarith)⟩

private lemma affine_decay_on_Icc_of_Ioo {Vflow v' : ℝ → ℝ} {tCurr tNext alphaMin c0 : ℝ}
    (htk : tCurr < tNext) (hAlpha : 0 < alphaMin)
    (hCont : ContinuousOn Vflow (Set.Icc tCurr tNext))
    (hDeriv : ∀ t ∈ Set.Ioo tCurr tNext, HasDerivAt Vflow (v' t) t)
    (hle : ∀ t ∈ Set.Ioo tCurr tNext, v' t ≤ -alphaMin * Vflow t + c0) :
    Vflow tNext ≤ Vflow tCurr * Real.exp (-alphaMin * (tNext - tCurr)) +
      (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - tCurr))) := by
  have hSub : ∀ a b : ℝ, tCurr < a → a ≤ b → b < tNext →
      Vflow b ≤ Vflow a * Real.exp (-alphaMin * (b - a)) +
        (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (b - a))) := by
    intro a b hta hab hbt
    set T := b - a
    have hTDef : T = b - a := rfl
    have hTNonneg : 0 ≤ T := sub_nonneg.mpr hab
    have hInIoo : ∀ u : ℝ, 0 ≤ u → u < T → a + u ∈ Set.Ioo tCurr tNext :=
      fun u hu0 huT ↦ ⟨by linarith, by linarith⟩
    let G : ℝ → ℝ := fun r ↦
      (Vflow b - c0 / alphaMin) * Real.exp (-alphaMin * (r - T)) + c0 / alphaMin
    let W : ℝ → ℝ := fun u ↦ if u ≤ T then Vflow (a + u) else G u
    let W' : ℝ → ℝ := fun u ↦ if u < T then v' (a + u) else -alphaMin * W u + c0
    have hLeftCont : ContinuousOn (fun u ↦ Vflow (a + u)) (Set.Ici 0 ∩ {u | u ≤ T}) := by
      refine hCont.comp (continuousOn_const.add continuousOn_id) fun u hu ↦ ?_
      have hu0 : 0 ≤ u := hu.1
      have huT : u ≤ T := hu.2
      exact ⟨by linarith, by linarith⟩
    have hGCont : Continuous G := by fun_prop
    have hWCont : ContinuousOn W (Set.Ici 0) := by
      refine ContinuousOn.if' ?_ ?_ hLeftCont hGCont.continuousOn
      · intro u hu
        have huT : u = T := frontier_Iic_subset T hu.2
        subst huT
        have hVal : (if T ≤ T then Vflow (a + T) else G T) = Vflow (a + T) := ite_eq_left le_rfl
        rw [hVal]
        exact (hLeftCont T ⟨hu.1, (le_rfl : T ≤ T)⟩).tendsto
      · intro u hu
        have huT : u = T := frontier_Iic_subset T hu.2
        subst huT
        have hEq : G T = (if T ≤ T then Vflow (a + T) else G T) := by
          have haT : a + T = b := by dsimp [T]; ring
          simp [G, haT]
        rw [← hEq]
        exact hGCont.continuousWithinAt.tendsto
    have hWDeriv : ∀ u ∈ Set.Ici 0, HasDerivWithinAt W (W' u) (Set.Ici u) u := by
      intro u hu
      have hu0 : 0 ≤ u := hu.out
      by_cases huT : u < T
      · have hShift : HasDerivAt (fun r ↦ Vflow (a + r)) (v' (a + u)) u := by
          simpa only [Function.comp_def, mul_one] using
            (hDeriv (a + u) (hInIoo u hu0 huT)).comp u ((hasDerivAt_id u).const_add a)
        have hEv : W =ᶠ[nhds u] fun r ↦ Vflow (a + r) := by
          filter_upwards [Iio_mem_nhds huT] with r hr; simp [W, hr.le]
        simpa [W', huT] using (hShift.congr_of_eventuallyEq hEv).hasDerivWithinAt
      · have huGe : T ≤ u := not_lt.mp huT
        have hWG : ∀ r, u ≤ r → W r = G r := fun r hr ↦ by
          by_cases hrLe : r ≤ T
          · have hrEq : r = T := le_antisymm hrLe (huGe.trans hr)
            have haT : a + T = b := by dsimp [T]; ring
            simp [W, G, hrEq, haT]
          · simp [W, G, hrLe]
        have hGDeriv : HasDerivAt G (-alphaMin * W u + c0) u := by
          have hId : HasDerivAt (fun r : ℝ ↦ r) 1 u := hasDerivAt_id u
          have hRaw := (((((hId.sub_const T).const_mul (-alphaMin)).exp).const_mul
            (Vflow b - c0 / alphaMin)).add_const (c0 / alphaMin))
          rw [hWG u le_rfl]
          refine hRaw.congr_deriv ?_
          have hCancel : alphaMin * (c0 / alphaMin) = c0 := mul_div_cancel₀ c0 hAlpha.ne'
          calc (Vflow b - c0 / alphaMin) * (Real.exp (-alphaMin * (u - T)) * (-alphaMin * 1))
              = -alphaMin * ((Vflow b - c0 / alphaMin) * Real.exp (-alphaMin * (u - T)) +
                  c0 / alphaMin) + alphaMin * (c0 / alphaMin) := by ring
            _ = -alphaMin * G u + c0 := by rw [hCancel]
        simpa [W', huT] using hGDeriv.hasDerivWithinAt.congr (fun r hr ↦ hWG r hr) (hWG u le_rfl)
    have hWLe : ∀ u ∈ Set.Ici 0, W' u ≤ -alphaMin * W u + c0 := by
      intro u hu
      have hu0 : 0 ≤ u := hu.out
      by_cases huT : u < T
      · simp only [W', huT, ↓reduceIte, W, huT.le]
        exact hle (a + u) (hInIoo u hu0 huT)
      · simp [W', huT]
    have hBound := ODE.le_affine_exp_of_hasDerivWithinAt_le_nonneg
      hAlpha hWCont hWDeriv hWLe hTNonneg
    have hW0 : W 0 = Vflow a := by simp [W, hTNonneg]
    have hWT : W T = Vflow b := by
      have haT : a + T = b := by dsimp [T]; ring
      simp [W, haT]
    simpa [hW0, hWT, T] using hBound
  set mid := (tCurr + tNext) / 2
  have hMidLow : tCurr < mid := by dsimp [mid]; linarith
  have hMidUp : mid < tNext := by dsimp [mid]; linarith
  have hLim1 : Vflow mid ≤ Vflow tCurr * Real.exp (-alphaMin * (mid - tCurr)) +
      (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (mid - tCurr))) := by
    have hNe : (𝓝[Set.Ioo tCurr mid] tCurr).NeBot :=
      (nhdsGT_neBot tCurr).mono (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsGT hMidLow))
    have hContAt : ContinuousWithinAt Vflow (Set.Ioo tCurr mid) tCurr :=
      (hCont tCurr ⟨le_rfl, htk.le⟩).mono fun x hx ↦ ⟨hx.1.le, hx.2.le.trans hMidUp.le⟩
    have hRHS : ContinuousWithinAt
        (fun a ↦ Vflow a * Real.exp (-alphaMin * (mid - a)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (mid - a))))
        (Set.Ioo tCurr mid) tCurr := by fun_prop
    exact le_of_tendsto_of_tendsto tendsto_const_nhds hRHS.tendsto
      (eventually_nhdsWithin_of_forall fun a ha ↦ hSub a mid ha.1 ha.2.le hMidUp)
  have hLim2 : Vflow tNext ≤ Vflow mid * Real.exp (-alphaMin * (tNext - mid)) +
      (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - mid))) := by
    have hNe : (𝓝[Set.Ioo mid tNext] tNext).NeBot :=
      (nhdsLT_neBot tNext).mono (nhdsWithin_le_iff.mpr (Ioo_mem_nhdsLT hMidUp))
    have hContAt : ContinuousWithinAt Vflow (Set.Ioo mid tNext) tNext :=
      (hCont tNext ⟨htk.le, le_rfl⟩).mono fun x hx ↦ ⟨hMidLow.le.trans hx.1.le, hx.2.le⟩
    have hRHS : ContinuousWithinAt
        (fun b ↦ Vflow mid * Real.exp (-alphaMin * (b - mid)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (b - mid))))
        (Set.Ioo mid tNext) tNext := by fun_prop
    exact le_of_tendsto_of_tendsto hContAt.tendsto hRHS.tendsto
      (eventually_nhdsWithin_of_forall fun b hb ↦ hSub mid b hMidLow hb.1.le hb.2)
  have hExpPos : 0 ≤ Real.exp (-alphaMin * (tNext - mid)) := (Real.exp_pos _).le
  have hExpProd : Real.exp (-alphaMin * (mid - tCurr)) * Real.exp (-alphaMin * (tNext - mid)) =
      Real.exp (-alphaMin * (tNext - tCurr)) := by
    rw [← Real.exp_add]; congr 1; ring
  calc Vflow tNext
      ≤ Vflow mid * Real.exp (-alphaMin * (tNext - mid)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - mid))) := hLim2
    _ ≤ (Vflow tCurr * Real.exp (-alphaMin * (mid - tCurr)) +
            (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (mid - tCurr)))) *
          Real.exp (-alphaMin * (tNext - mid)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - mid))) := by gcongr
    _ = Vflow tCurr * Real.exp (-alphaMin * (tNext - tCurr)) +
          (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - tCurr))) := by
        rw [← hExpProd]; ring

/-- Dwell-cycle contraction theorem: composing the post-fault Lyapunov jump bound
`Vflow tCurr ≤ VpreCurr + chiDelta` with inter-fault affine exponential decay
`v' ≤ -alphaMin * Vflow t + c0` over an inter-fault window `[tCurr, tNext]` obeying H2
(`SpacedFaultDwell (tNext - tCurr) tauPend`) yields
`Vflow tNext ≤ ρ * VpreCurr + c`, with `ρ = dwellContraction alphaMin tauPend ∈ (0, 1)` and
`c = ρ * chiDelta + c0 / alphaMin`. -/
theorem dwell_cycle_contraction {Vflow v' : ℝ → ℝ}
    {tCurr tNext tauPend VpreCurr chiDelta alphaMin c0 : ℝ}
    (htk : tCurr < tNext) (hTauPos : 0 < tauPend)
    (hH2 : SpacedFaultDwell (tNext - tCurr) tauPend)
    (hJump : Vflow tCurr ≤ VpreCurr + chiDelta)
    (hVNonneg : 0 ≤ VpreCurr) (hChiNonneg : 0 ≤ chiDelta)
    (hAlpha : 0 < alphaMin) (hc0 : 0 ≤ c0)
    (hCont : ContinuousOn Vflow (Set.Icc tCurr tNext))
    (hDeriv : ∀ t ∈ Set.Ioo tCurr tNext, HasDerivAt Vflow (v' t) t)
    (hle : ∀ t ∈ Set.Ioo tCurr tNext, v' t ≤ -alphaMin * Vflow t + c0) :
    let ρ := dwellContraction alphaMin tauPend
    let c := ρ * chiDelta + c0 / alphaMin
    (0 < ρ ∧ ρ < 1) ∧ Vflow tNext ≤ ρ * VpreCurr + c := by
  intro ρ c
  refine ⟨dwellContraction_mem_Ioo hAlpha hTauPos, ?_⟩
  have hFlow := affine_decay_on_Icc_of_Ioo htk hAlpha hCont hDeriv hle
  rw [spacedFaultDwell_iff] at hH2
  have hExpLe : Real.exp (-alphaMin * (tNext - tCurr)) ≤ ρ := by
    dsimp only [ρ]
    rw [dwellContraction_def]
    exact Real.exp_le_exp.mpr (by nlinarith)
  have hOneSubLe : 1 - Real.exp (-alphaMin * (tNext - tCurr)) ≤ 1 := by
    linarith [Real.exp_pos (-alphaMin * (tNext - tCurr))]
  have hTerm1 : Vflow tCurr * Real.exp (-alphaMin * (tNext - tCurr)) ≤
      (VpreCurr + chiDelta) * ρ :=
    mul_le_mul hJump hExpLe (Real.exp_pos _).le (add_nonneg hVNonneg hChiNonneg)
  have hTerm2 : (c0 / alphaMin) * (1 - Real.exp (-alphaMin * (tNext - tCurr))) ≤ c0 / alphaMin :=
    mul_le_of_le_one_right (div_nonneg hc0 hAlpha.le) hOneSubLe
  linarith

/-- Empirical Lyapunov proxy ratio decomposition: whenever `0 < VpreCurr`, the per-cycle ratio
$\hat\rho_k = V_{\mathrm{next}} / V_{\mathrm{pre},k}$ is bounded by
$\rho_{\mathrm{ana}} + c / V_{\mathrm{pre},k}$. -/
theorem dwell_cycle_empirical_ratio_le {VpreNext VpreCurr ρ c : ℝ}
    (hVPos : 0 < VpreCurr) (hCycle : VpreNext ≤ ρ * VpreCurr + c) :
    VpreNext / VpreCurr ≤ ρ + c / VpreCurr := by
  rw [div_le_iff₀ hVPos]
  calc VpreNext ≤ ρ * VpreCurr + c := hCycle
    _ = (ρ + c / VpreCurr) * VpreCurr := by field_simp [hVPos.ne']

/-- Canonical dwell-cycle contraction factor at $\alpha_{\min} = \alpha_{xy} = (15 - \sqrt{105})/2$
and $\tau_{\mathrm{pend}} = 2\pi\sqrt{1.25/9.81}$, verifying $\rho \in (0, 0.006)$ and
$|\rho - 0.005| < 0.001$. -/
theorem canonical_dwellContraction_approx :
    let ρ := dwellContraction (modalDecayRate 30 15) (pendulumPeriod 1.25 9.81)
    0 < ρ ∧ ρ < 0.006 ∧ |ρ - 0.005| < 0.001 := by
  intro ρ
  have hAlphaLow : (2.37652 : ℝ) < modalDecayRate 30 15 := by
    rw [modalDecayRate_def]
    linarith [sqrt_lt_of_lt_sq (by norm_num : (0 : ℝ) < 10.24696)
      (by norm_num : (15 : ℝ) ^ 2 - 4 * 30 < 10.24696 ^ 2)]
  have hAlphaUp : modalDecayRate 30 15 < 2.376525 := by
    rw [modalDecayRate_def]
    linarith [lt_sqrt_of_sq_lt (by norm_num : (0 : ℝ) ≤ 10.24695)
      (by norm_num : (10.24695 : ℝ) ^ 2 < 15 ^ 2 - 4 * 30)]
  obtain ⟨_, hPerLow, hPerUp, _⟩ := canonical_pendulum_timescale_approx
  have hProdLow : (5.329 : ℝ) < modalDecayRate 30 15 * pendulumPeriod 1.25 9.81 := by nlinarith
  have hProdUp : modalDecayRate 30 15 * pendulumPeriod 1.25 9.81 < 5.331 := by nlinarith
  have hExp5Low : (0.36787944116 : ℝ) ^ 5 < Real.exp (-5) := by
    rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_neg_one_gt_d9 (by norm_num) (by norm_num)
  have hExp5Up : Real.exp (-5) < (0.3678794412 : ℝ) ^ 5 := by
    rw [show (-5 : ℝ) = ((5 : ℕ) : ℝ) * (-1) by norm_num, Real.exp_nat_mul]
    exact pow_lt_pow_left₀ Real.exp_neg_one_lt_d9 (Real.exp_pos _).le (by norm_num)
  have hRemLow : (0.668 : ℝ) < Real.exp (-0.331) := by
    linarith [Real.add_one_le_exp (-0.331 : ℝ)]
  have hRemUp : Real.exp (-0.329) < 1 / (1.329 : ℝ) := by
    rw [Real.exp_neg, one_div]
    have hPos : (1.329 : ℝ) < Real.exp 0.329 := by
      linarith [Real.add_one_lt_exp (by norm_num : (0.329 : ℝ) ≠ 0)]
    exact inv_strictAnti₀ (by norm_num) hPos
  have hRhoLow : (0.0045 : ℝ) < ρ := by
    have hExpLe : Real.exp (-5.331) ≤ ρ := Real.exp_le_exp.mpr (by linarith)
    have hSplit : Real.exp (-5.331) = Real.exp (-5) * Real.exp (-0.331) := by
      rw [← Real.exp_add]; congr 1; ring
    have hMul : (0.36787944116 : ℝ) ^ 5 * 0.668 < Real.exp (-5) * Real.exp (-0.331) :=
      mul_lt_mul'' hExp5Low hRemLow (by norm_num) (by norm_num)
    linarith
  have hRhoUp : ρ < 0.0055 := by
    have hLeExp : ρ ≤ Real.exp (-5.329) := Real.exp_le_exp.mpr (by linarith)
    have hSplit : Real.exp (-5.329) = Real.exp (-5) * Real.exp (-0.329) := by
      rw [← Real.exp_add]; congr 1; ring
    have hMul : Real.exp (-5) * Real.exp (-0.329) < (0.3678794412 : ℝ) ^ 5 * (1 / 1.329) :=
      mul_lt_mul'' hExp5Up hRemUp (Real.exp_pos _).le (Real.exp_pos _).le
    linarith
  refine ⟨Real.exp_pos _, by linarith, ?_⟩
  rw [abs_sub_lt_iff]
  constructor <;> linarith

end DwellCycleContraction

end Papers.arxiv_2605_05339
