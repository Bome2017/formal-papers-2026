module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Zigelman, Gilad Israel, Yizhar Or,
   Yuli Starosvetsky, "Passive Vibration-Driven Locomotion", arXiv:2602.16277 (v1),
   https://arxiv.org/abs/2602.16277v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.CStarAlgebra.Matrix
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.LinearAlgebra.Eigenspace.Basic
public import Mathlib.LinearAlgebra.Matrix.Charpoly.Basic
public import Papers.arxiv_2602_16277.AsymmetricDampingFourier
public import Papers.arxiv_2602_16277.Model

import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Rotatory (1:1) Resonance Averaged-Flow Analysis and Phase-Locking Bifurcation

Formalizes Section 5 ("Analysis of rotatory response, nonlinear (1:1) resonance") of
Anna Zigelman, Gilad Israel, Yizhar Or, and Yuli Starosvetsky,
*Passive Vibration-Driven Locomotion* (`arXiv:2602.16277v1`, `2026-02-18`,
`manuscript.tex`, lines 525–790) under standard Lean axioms.

## Main declarations

All declarations live in `namespace Papers.arxiv_2602_16277`:
* **Direct averaging & potential**: `periodAverage_sin_phase`, `periodAverage_cos_mul_sin_phase`,
  `periodAverage_rotatoryPendulumRHS`, `rotatoryScaledEq35_leading_order_iff`,
  `rotatoryAnsatz_init`, `rotatoryPotential`, `rotatoryEta`, `hasDerivAt_rotatoryPotential`,
  `hasDerivAt_rotatoryPotential_deriv`, `rotatoryPotential_div_eq`,
  `rotatoryPhaseODE_iff_potentialForm`.
* **Potential landscape & stationary phases**: `rotatoryPotential_deriv_pos_of_eta_lt_one`,
  `strictMono_rotatoryPotential_of_eta_le_one`, `not_isLocalMin_rotatoryPotential_of_eta_le_one`,
  `not_isLocalMax_rotatoryPotential_of_eta_le_one`,
  `rotatoryPotential_saddleNode_deriv_eq_zero_iff`, `rotatoryEvenPhase`, `rotatoryOddPhase`,
  `rotatoryStationary_iff`, `isLocalMin_rotatoryPotential_oddPhase`,
  `isLocalMax_rotatoryPotential_evenPhase`, `rotatoryPotential_eta_threshold_counterexample`.
* **Planar stability, Lyapunov dissipation, & unlocked drift**: `rotatoryPhaseField`,
  `rotatoryPhaseJacobian`, `hasFDerivAt_rotatoryPhaseField`, `trace_rotatoryPhaseJacobian`,
  `det_rotatoryPhaseJacobian`, `charpoly_rotatoryPhaseJacobian`,
  `hasEigenvalue_rotatoryPhaseJacobian_complex_iff`, `rotatoryOddPhase_eigenvalue_re_neg`,
  `rotatoryOddPhase_focus_vs_node`, `rotatoryEvenPhase_saddle`,
  `rotatoryMechanicalEnergy`, `hasDerivAt_rotatoryMechanicalEnergy`,
  `antitoneOn_rotatoryMechanicalEnergy`, `hasDerivAt_rotatoryIntegratingFactor_nonpos`,
  `deriv_rotatoryPhase_le_of_eta_lt_one`, `eventually_deriv_rotatoryPhase_neg_of_eta_lt_one`,
  `tendsto_rotatoryPhase_atBot_of_eta_lt_one`.
* **Two-component capsule velocity & steady drift**: `rotatoryOscVelocity`, `rotatoryAmpB`,
  `rotatoryPhasePhi`, `hasDerivAt_rotatoryOscVelocity`, `rotatoryOscVelocity_deriv_eq_eq43`,
  `rotatoryScaledEq34_split_osc_deriv`, `eq45_printed_sign_mismatch`,
  `periodAverage_rotatoryOscVelocity_eq_zero`, `rotatoryOscVelocity_eq_neg_mul_amp_cos`,
  `rotatoryInitDrift_iff`, `rotatoryAmpB_stationary`, `rotatoryPhasePhi_stationary`,
  `periodAverage_asymDampSignal_neg_amp`, `rotatorySteadyVelocity`,
  `rotatoryDriftRHS_rotatorySteadyVelocity_eq_zero`,
  `existsUnique_rotatoryDriftRHS_eq_zero_stationary`, `rotatorySteadyVelocity_pos_iff`,
  `rotatorySteadyVelocity_strictMono_omega`, `rotatorySteadyVelocity_strictMono_eps`,
  `rotatorySteadyVelocity_strictAnti_eta`, `abs_sub_rotatorySteadyVelocity_le_exp`,
  `tendsto_rotatorySteadyVelocity_of_averagedODE`.
* **Benchmark & directional-symmetry witnesses**: `rotatoryBenchmark_pendulum_bridge`,
  `rotatoryAmpB_stationary_ne_neg_witness`, `rotatoryClockwise_periodAverage_eq_and_eq62a_mismatch`,
  `rotatoryBenchmark_witness`.

## Source correspondence

Anchored to `manuscript.tex` (`arXiv:2602.16277v1`, Section 5):
* Subsec. 5.1 (`\label{S:421}`, lines 541–733): `\eqref{E:34}`–`\eqref{E:49}`,
  `\eqref{E:51}`–`\eqref{E:60}`, Fig. 11, Fig. 12.
* Subsec. 5.2 (lines 735–784): `\eqref{E:61}`–`\eqref{E:64}`, Fig. 13.
* Subsec. 5.3 (lines 785–789) & Sec. 3 Fig. 6:
  `rotatoryBenchmark_pendulum_bridge`, `rotatoryBenchmark_witness`.

## Formalization Notes

Statement discrepancies in `manuscript.tex` (`arXiv:2602.16277v1`):
* **Line 597 (`\eta` bifurcation threshold)**: prints "for $\eta>1$ the potential $U(\vartheta_a)$
  is monotonic, and for $\eta<1$, $U(\vartheta_a)$ has two minimum points", reversing the
  inequality relative to $U'(\vartheta_a) = \zeta\omega(1 - \eta\sin\vartheta_a)$ and the rest
  of Section 5 (Fig. 11, lines 611–618, 782, 796). Refuted by
  `rotatoryPotential_eta_threshold_counterexample` (`\eta = 2 > 1` is non-monotone with a strict
  local minimum at `5 * Real.pi / 6`; `\eta = 1 / 2 < 1` is strictly increasing with no local
  minima), alongside `strictMono_rotatoryPotential_of_eta_le_one` and
  `isLocalMin_rotatoryPotential_oddPhase`.
* **Line 640 (`\eqref{E:45}` oscillatory ODE sign)**: prints a minus sign before the
  $\cos(\omega t + \vartheta_a)$ term instead of plus when substituting `\eqref{E:37}` into
  `\eqref{E:43}` (`eq45_printed_sign_mismatch`), whereas `\eqref{E:46}` (line 647) integrates
  the corrected equation (`hasDerivAt_rotatoryOscVelocity`).
* **Lines 579 and 658 (`\eqref{E:38}` and `\eqref{E:48}`)**: print `\xi` in place of the
  rotatory internal hinge damping coefficient `\zeta`.
* **Lines 772 and 782–783 (`\eqref{E:64}` and clockwise vs counterclockwise speed)**:
  `\eqref{E:64}` prints `B(\vartheta_{ss}) = \pm\omega`, whereas the square-root formula
  `\eqref{E:48}` evaluates to `+\omega` for `\omega > 0` (`rotatoryAmpB_stationary`,
  `rotatoryAmpB_stationary_ne_neg_witness`); moreover, the period-averaged damping integral
  `\eqref{E:51}` is invariant under `B \mapsto -B` (`periodAverage_asymDampSignal_neg_amp`), so
  clockwise and counterclockwise steady rotations yield the identical steady capsule speed, whereas
  substituting `B = -\omega < 0` into the `B > 0` closed-form formula `\eqref{E:62A}` breaks the
  sign of `arcsin(D / (\varepsilon B))` relative to `\sqrt{(\varepsilon B)^2 - D^2}`
  (`rotatoryClockwise_periodAverage_eq_and_eq62a_mismatch`).
-/

public section

open Filter MeasureTheory
open scoped Topology

namespace Papers.arxiv_2602_16277

open Dynamics

/-! ### 1. Direct Averaging Derivation of the Rotatory Phase ODE (Sec. 5.1) -/

section DirectAveraging

private lemma phaseAverage_sin_mul_cos :
    phaseAverage (fun θ ↦ Real.sin θ * Real.cos θ) = 0 := by
  rw [phaseAverage_def]
  have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (Real.sin s * Real.sin s))
        (Real.sin θ * Real.cos θ) θ := fun θ _ ↦
    (((Real.hasDerivAt_sin θ).mul (Real.hasDerivAt_sin θ)).const_mul (1 / 2 : ℝ)).congr_deriv
      (by ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.mul Real.continuous_cos).intervalIntegrable _ _)]
  simp only [Real.sin_two_pi, Real.sin_zero, mul_zero, sub_self]

/-- Exact zero period average of $\sin(\omega t + \vartheta_a)$ over $T = 2\pi / \omega$
($\omega > 0$). -/
theorem periodAverage_sin_phase {ω : ℝ} (hω : 0 < ω) (ϑₐ : ℝ) :
    periodAverage (2 * Real.pi / ω) (fun t ↦ Real.sin (ω * t + ϑₐ)) = 0 := by
  rw [Real.sin_periodic.periodAverage_comp_mul_add_eq_phaseAverage hω rfl ϑₐ, phaseAverage_sin]

/-- Exact period average of $\cos(\omega t)\sin(\omega t + \vartheta_a)$ over $T = 2\pi / \omega$
($\omega > 0$), yielding $\frac{1}{2}\sin\vartheta_a$. -/
theorem periodAverage_cos_mul_sin_phase {ω : ℝ} (hω : 0 < ω) (ϑₐ : ℝ) :
    periodAverage (2 * Real.pi / ω) (fun t ↦ Real.cos (ω * t) * Real.sin (ω * t + ϑₐ)) =
      (1 / 2) * Real.sin ϑₐ := by
  have hper : Function.Periodic (fun θ ↦ Real.cos θ * Real.sin (θ + ϑₐ)) (2 * Real.pi) :=
    fun θ ↦ by simp [Real.cos_add_two_pi, add_right_comm θ (2 * Real.pi) ϑₐ, Real.sin_add_two_pi]
  have hsplit : (fun θ ↦ Real.cos θ * Real.sin (θ + ϑₐ)) =
      fun θ ↦ Real.cos ϑₐ * (Real.sin θ * Real.cos θ) + Real.sin ϑₐ * Real.cos θ ^ 2 := by
    funext θ; rw [Real.sin_add]; ring
  have h1 : IntervalIntegrable (fun θ ↦ Real.cos ϑₐ * (Real.sin θ * Real.cos θ)) volume 0
      (2 * Real.pi) := (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun θ ↦ Real.sin ϑₐ * Real.cos θ ^ 2) volume 0 (2 * Real.pi) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [show (fun t ↦ Real.cos (ω * t) * Real.sin (ω * t + ϑₐ)) =
      fun t ↦ (fun θ ↦ Real.cos θ * Real.sin (θ + ϑₐ)) (ω * t + 0) from
      funext fun t ↦ by simp,
    hper.periodAverage_comp_mul_add_eq_phaseAverage hω rfl 0, hsplit,
    phaseAverage_add h1 h2, phaseAverage_smul, phaseAverage_smul,
    phaseAverage_sin_mul_cos, phaseAverage_sq_cos]
  ring

/-- Direct period averaging of the leading-order pendulum equation over $T = 2\pi / \omega$
($\omega > 0$) under $\theta = \omega t + \vartheta_a$ with frozen $(\vartheta_a, \vartheta_a')$. -/
theorem periodAverage_rotatoryPendulumRHS {ω : ℝ} (hω : 0 < ω) (A ζ ϑₐ ϑₐ' : ℝ) :
    periodAverage (2 * Real.pi / ω)
        (fun t ↦ -ζ * (ω + ϑₐ') - (1 - A * Real.cos (ω * t)) * Real.sin (ω * t + ϑₐ)) =
      -ζ * (ω + ϑₐ') + (A / 2) * Real.sin ϑₐ := by
  have hT : 2 * Real.pi / ω ≠ 0 := (div_pos Real.two_pi_pos hω).ne'
  have hfun : (fun t ↦ -ζ * (ω + ϑₐ') - (1 - A * Real.cos (ω * t)) * Real.sin (ω * t + ϑₐ)) =
      fun t ↦ (-ζ * (ω + ϑₐ') - Real.sin (ω * t + ϑₐ)) +
        A * (Real.cos (ω * t) * Real.sin (ω * t + ϑₐ)) := funext fun t ↦ by ring
  have hc : IntervalIntegrable (fun _ : ℝ ↦ -ζ * (ω + ϑₐ')) volume 0 (2 * Real.pi / ω) :=
    intervalIntegrable_const
  have hs : IntervalIntegrable (fun t ↦ Real.sin (ω * t + ϑₐ)) volume 0 (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have hcs : IntervalIntegrable (fun t ↦ A * (Real.cos (ω * t) * Real.sin (ω * t + ϑₐ))) volume 0
      (2 * Real.pi / ω) := (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfun, periodAverage_add (hc.sub hs) hcs, periodAverage_sub hc hs, periodAverage_const hT,
    periodAverage_sin_phase hω, periodAverage_smul, periodAverage_cos_mul_sin_phase hω]
  ring

/-- Leading-order ($\varepsilon = 0$) specialization of `rotatoryScaledEq35` under $\theta =
\omega t + \vartheta_a$ and $\theta' = \omega + \vartheta_a'$. -/
theorem rotatoryScaledEq35_leading_order_iff (ω A ζ μ₁ μ₂ t v vp ϑₐ ϑₐ' thpp : ℝ) :
    rotatoryScaledEq35 0 ω A ζ μ₁ μ₂ t v vp (ω * t + ϑₐ) (ω + ϑₐ') thpp ↔
      vp = 0 ∧ thpp = -ζ * (ω + ϑₐ') - (1 - A * Real.cos (ω * t)) * Real.sin (ω * t + ϑₐ) := by
  rw [rotatoryScaledEq35_def]
  simp only [zero_mul, sub_zero]
  exact and_congr_right fun _ ↦ ⟨fun h ↦ by linarith, fun h ↦ by linarith⟩

/-- Initial-condition compatibility between $\theta(t) = \omega t + \vartheta(t)$ and $\vartheta(t)$
at $t = 0$. -/
theorem rotatoryAnsatz_init (ω : ℝ) {ϑ : ℝ → ℝ} {ϑ₀' : ℝ} (hϑ : HasDerivAt ϑ ϑ₀' 0) :
    (fun t ↦ ω * t + ϑ t) 0 = ϑ 0 ∧ HasDerivAt (fun t ↦ ω * t + ϑ t) (ω + ϑ₀') 0 :=
  ⟨by simp,
    (by simpa using (hasDerivAt_id (0 : ℝ)).const_mul ω :
      HasDerivAt (fun t : ℝ ↦ ω * t) ω 0).add hϑ⟩

/-- Averaged rotatory phase potential
$U(\vartheta) = \zeta\omega\vartheta + \frac{A}{2}\cos\vartheta$. -/
noncomputable def rotatoryPotential (A ζ ω ϑ : ℝ) : ℝ :=
  ζ * ω * ϑ + (A / 2) * Real.cos ϑ

theorem rotatoryPotential_def (A ζ ω ϑ : ℝ) :
    rotatoryPotential A ζ ω ϑ = ζ * ω * ϑ + (A / 2) * Real.cos ϑ := by rfl

/-- Dimensionless bifurcation ratio $\eta = A / (2\zeta\omega)$ governing phase locking. -/
noncomputable def rotatoryEta (A ζ ω : ℝ) : ℝ :=
  A / (2 * ζ * ω)

theorem rotatoryEta_def (A ζ ω : ℝ) :
    rotatoryEta A ζ ω = A / (2 * ζ * ω) := by rfl

/-- Positivity of `rotatoryEta` for positive forcing amplitude, damping, and frequency. -/
theorem rotatoryEta_pos {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω) :
    0 < rotatoryEta A ζ ω := by
  rw [rotatoryEta_def]; positivity

/-- Exact first derivative of `rotatoryPotential`:
$U'(\vartheta) = \zeta\omega - \frac{A}{2}\sin\vartheta$. -/
theorem hasDerivAt_rotatoryPotential (A ζ ω ϑ : ℝ) :
    HasDerivAt (rotatoryPotential A ζ ω) (ζ * ω - (A / 2) * Real.sin ϑ) ϑ := by
  rw [show rotatoryPotential A ζ ω = fun x ↦ ζ * ω * x + (A / 2) * Real.cos x from
    funext (rotatoryPotential_def A ζ ω)]
  exact ((by simpa using (hasDerivAt_id ϑ).const_mul (ζ * ω) :
      HasDerivAt (fun x : ℝ ↦ ζ * ω * x) (ζ * ω) ϑ).add
    ((Real.hasDerivAt_cos ϑ).const_mul (A / 2))).congr_deriv (by ring)

/-- Pointwise `deriv` of `rotatoryPotential`. -/
@[simp, grind =]
theorem deriv_rotatoryPotential (A ζ ω ϑ : ℝ) :
    deriv (rotatoryPotential A ζ ω) ϑ = ζ * ω - (A / 2) * Real.sin ϑ :=
  (hasDerivAt_rotatoryPotential A ζ ω ϑ).deriv

/-- Exact second derivative of `rotatoryPotential`:
$U''(\vartheta) = -\frac{A}{2}\cos\vartheta$. -/
theorem hasDerivAt_rotatoryPotential_deriv (A ζ ω ϑ : ℝ) :
    HasDerivAt (fun x ↦ ζ * ω - (A / 2) * Real.sin x) (-(A / 2) * Real.cos ϑ) ϑ :=
  ((hasDerivAt_const ϑ (ζ * ω)).sub ((Real.hasDerivAt_sin ϑ).const_mul (A / 2))).congr_deriv
    (by ring)

/-- Normalized potential identity $U(\vartheta) / (\zeta\omega) = \vartheta + \eta\cos\vartheta$
for $\zeta\omega \neq 0$. -/
theorem rotatoryPotential_div_eq (A : ℝ) {ζ ω : ℝ} (hζω : ζ * ω ≠ 0) (ϑ : ℝ) :
    rotatoryPotential A ζ ω ϑ / (ζ * ω) = ϑ + rotatoryEta A ζ ω * Real.cos ϑ := by
  obtain ⟨hζ, hω⟩ := mul_ne_zero_iff.mp hζω
  rw [rotatoryPotential_def, rotatoryEta_def]; field_simp [hζ, hω]

/-- Equivalence between the averaged rotatory phase ODE and its damped-potential gradient form
$\vartheta_a'' + \zeta\vartheta_a' = -U'(\vartheta_a)$. -/
theorem rotatoryPhaseODE_iff_potentialForm (A ζ ω : ℝ) (ϑ : ℝ → ℝ) (t : ℝ) :
    deriv (deriv ϑ) t = -ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t) ↔
      deriv (deriv ϑ) t + ζ * deriv ϑ t = -deriv (rotatoryPotential A ζ ω) (ϑ t) := by
  rw [deriv_rotatoryPotential]; constructor <;> intro h <;> linarith

end DirectAveraging

/-! ### 2. Potential Landscape, Saddle-Node Bifurcation at `η = 1`, & Stationary Phases -/

section PotentialLandscape

/-- When $\eta < 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$), $U'(\vartheta) > 0$ everywhere. -/
theorem rotatoryPotential_deriv_pos_of_eta_lt_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω < 1) (ϑ : ℝ) :
    0 < ζ * ω - (A / 2) * Real.sin ϑ := by
  rw [rotatoryEta_def, div_lt_one (by positivity)] at hη
  linarith [mul_le_of_le_one_right (by linarith : 0 ≤ A / 2) (Real.sin_le_one ϑ)]

/-- Whenever $\eta \le 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$), `rotatoryPotential A ζ ω`
is strictly increasing across all of $\mathbb{R}$. -/
theorem strictMono_rotatoryPotential_of_eta_le_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω ≤ 1) :
    StrictMono (rotatoryPotential A ζ ω) := by
  rw [rotatoryEta_def, div_le_one (by positivity)] at hη
  have hnonneg : ∀ ϑ : ℝ, 0 ≤ ζ * ω - (A / 2) * Real.sin ϑ := fun ϑ ↦ by
    linarith [mul_le_of_le_one_right (by linarith : 0 ≤ A / 2) (Real.sin_le_one ϑ)]
  have hmono := monotone_of_hasDerivAt_nonneg (hasDerivAt_rotatoryPotential A ζ ω) hnonneg
  intro ϑ₁ ϑ₂ hlt
  refine lt_of_le_of_ne (hmono hlt.le) fun heq ↦ ?_
  have hd_zero : ∀ ϑ ∈ Set.Ioo ϑ₁ ϑ₂, ζ * ω - (A / 2) * Real.sin ϑ = 0 := fun ϑ hϑ ↦ by
    have hloc : (fun _ ↦ rotatoryPotential A ζ ω ϑ₁) =ᶠ[𝓝 ϑ] rotatoryPotential A ζ ω :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hϑ) fun x hx ↦
        (le_antisymm (heq ▸ hmono hx.2.le) (hmono hx.1.le)).symm
    exact ((hasDerivAt_rotatoryPotential A ζ ω ϑ).congr_of_eventuallyEq hloc).unique
      (hasDerivAt_const ϑ _)
  have hmid : (ϑ₁ + ϑ₂) / 2 ∈ Set.Ioo ϑ₁ ϑ₂ := ⟨by linarith, by linarith⟩
  have hA_pos : 0 < A := by
    by_contra hA0
    have hAe : A = 0 := le_antisymm (not_lt.mp hA0) hA
    have hz := hd_zero _ hmid
    rw [hAe, zero_div, zero_mul, sub_zero] at hz
    exact (mul_pos hζ hω).ne' hz
  have hsin1 : ∀ ϑ ∈ Set.Ioo ϑ₁ ϑ₂, Real.sin ϑ = 1 := fun ϑ hϑ ↦ by
    have hz := hd_zero ϑ hϑ; have h1 := Real.sin_le_one ϑ; nlinarith
  have hcos0 : ∀ ϑ ∈ Set.Ioo ϑ₁ ϑ₂, Real.cos ϑ = 0 := fun ϑ hϑ ↦ by
    have hloc : (fun _ : ℝ ↦ (1 : ℝ)) =ᶠ[𝓝 ϑ] Real.sin :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hϑ) fun x hx ↦ (hsin1 x hx).symm
    exact ((Real.hasDerivAt_sin ϑ).congr_of_eventuallyEq hloc).unique (hasDerivAt_const ϑ 1)
  have hsin0 : Real.sin ((ϑ₁ + ϑ₂) / 2) = 0 := by
    have hloc : (fun _ : ℝ ↦ (0 : ℝ)) =ᶠ[𝓝 ((ϑ₁ + ϑ₂) / 2)] Real.cos :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hmid) fun x hx ↦ (hcos0 x hx).symm
    linarith [((Real.hasDerivAt_cos ((ϑ₁ + ϑ₂) / 2)).congr_of_eventuallyEq hloc).unique
      (hasDerivAt_const ((ϑ₁ + ϑ₂) / 2) 0)]
  linarith [hsin1 _ hmid]

private lemma not_isLocalMin_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : ℝ) :
    ¬ IsLocalMin f x := fun hmin ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmin
  have hle : f x ≤ f (x - δ / 2) :=
    hball (by rw [Real.dist_eq, abs_of_neg (by linarith)]; linarith)
  linarith [hf (by linarith : x - δ / 2 < x)]

private lemma not_isLocalMax_of_strictMono {f : ℝ → ℝ} (hf : StrictMono f) (x : ℝ) :
    ¬ IsLocalMax f x := fun hmax ↦ by
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp hmax
  have hle : f (x + δ / 2) ≤ f x :=
    hball (by rw [Real.dist_eq, abs_of_pos (by linarith)]; linarith)
  linarith [hf (by linarith : x < x + δ / 2)]

/-- For $\eta \le 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$), `rotatoryPotential` has no local
minima anywhere. -/
theorem not_isLocalMin_rotatoryPotential_of_eta_le_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω ≤ 1) (ϑ : ℝ) :
    ¬ IsLocalMin (rotatoryPotential A ζ ω) ϑ :=
  not_isLocalMin_of_strictMono (strictMono_rotatoryPotential_of_eta_le_one hA hζ hω hη) ϑ

/-- For $\eta \le 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$), `rotatoryPotential` has no local
maxima anywhere. -/
theorem not_isLocalMax_rotatoryPotential_of_eta_le_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω ≤ 1) (ϑ : ℝ) :
    ¬ IsLocalMax (rotatoryPotential A ζ ω) ϑ :=
  not_isLocalMax_of_strictMono (strictMono_rotatoryPotential_of_eta_le_one hA hζ hω hη) ϑ

/-- At $\eta = 1$ ($\zeta > 0$, $\omega > 0$), critical points of `rotatoryPotential` occur
precisely at $\pi/2 + 2k\pi$ ($k \in \mathbb{Z}$). -/
theorem rotatoryPotential_saddleNode_deriv_eq_zero_iff {A ζ ω : ℝ} (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : rotatoryEta A ζ ω = 1) (ϑ : ℝ) :
    ζ * ω - (A / 2) * Real.sin ϑ = 0 ↔ ∃ k : ℤ, ϑ = Real.pi / 2 + 2 * (k : ℝ) * Real.pi := by
  rw [rotatoryEta_def, div_eq_one_iff_eq (by positivity)] at hη
  have hhalf : A / 2 = ζ * ω := by linarith
  have hsin : ζ * ω - (A / 2) * Real.sin ϑ = 0 ↔ Real.sin ϑ = 1 := by
    rw [hhalf]; constructor <;> intro h <;> nlinarith [mul_pos hζ hω]
  rw [hsin, Real.sin_eq_one_iff]
  exact ⟨fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩, fun ⟨k, hk⟩ ↦ ⟨k, by linarith⟩⟩

/-- Second derivative vanishes at every saddle-node critical point $\pi/2 + 2k\pi$. -/
theorem rotatoryPotential_saddleNode_secondDeriv_eq_zero (A : ℝ) (k : ℤ) :
    -(A / 2) * Real.cos (Real.pi / 2 + 2 * (k : ℝ) * Real.pi) = 0 := by
  rw [show Real.pi / 2 + 2 * (k : ℝ) * Real.pi = Real.pi / 2 + k * (2 * Real.pi) by ring,
    Real.cos_add_int_mul_two_pi, Real.cos_pi_div_two, mul_zero]

/-- Even-indexed stationary phase branch $\vartheta_{\mathrm{ss}, 2k} = \arcsin(2\zeta\omega / A)
+ 2k\pi$ (unstable saddle points for $\eta > 1$). -/
noncomputable def rotatoryEvenPhase (A ζ ω : ℝ) (k : ℤ) : ℝ :=
  Real.arcsin (2 * ζ * ω / A) + ((2 * k : ℤ) : ℝ) * Real.pi

theorem rotatoryEvenPhase_def (A ζ ω : ℝ) (k : ℤ) :
    rotatoryEvenPhase A ζ ω k = Real.arcsin (2 * ζ * ω / A) + ((2 * k : ℤ) : ℝ) * Real.pi := by rfl

/-- Odd-indexed stationary phase branch $\vartheta_{\mathrm{ss}, 2k+1} = (2k+1)\pi -
\arcsin(2\zeta\omega / A)$ (asymptotically stable phase-locked states for $\eta > 1$). -/
noncomputable def rotatoryOddPhase (A ζ ω : ℝ) (k : ℤ) : ℝ :=
  ((2 * k + 1 : ℤ) : ℝ) * Real.pi - Real.arcsin (2 * ζ * ω / A)

theorem rotatoryOddPhase_def (A ζ ω : ℝ) (k : ℤ) :
    rotatoryOddPhase A ζ ω k = ((2 * k + 1 : ℤ) : ℝ) * Real.pi - Real.arcsin (2 * ζ * ω / A) :=
  by rfl

private lemma inv_eta_bounds {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 ≤ rotatoryEta A ζ ω) :
    2 * ζ * ω / A = (rotatoryEta A ζ ω)⁻¹ ∧ -1 ≤ 2 * ζ * ω / A ∧ 2 * ζ * ω / A ≤ 1 := by
  have hinv : 2 * ζ * ω / A = (rotatoryEta A ζ ω)⁻¹ := by rw [rotatoryEta_def, inv_div]
  have hle : 2 * ζ * ω / A ≤ 1 := by rw [hinv]; exact inv_le_one_of_one_le₀ hη
  exact ⟨hinv, by linarith [show 0 < 2 * ζ * ω / A by positivity], hle⟩

private lemma trig_rotatoryEvenOdd {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 ≤ rotatoryEta A ζ ω) (k : ℤ) :
    Real.sin (rotatoryEvenPhase A ζ ω k) = 2 * ζ * ω / A ∧
      Real.sin (rotatoryOddPhase A ζ ω k) = 2 * ζ * ω / A ∧
      Real.cos (rotatoryEvenPhase A ζ ω k) = Real.sqrt (1 - (rotatoryEta A ζ ω)⁻¹ ^ 2) ∧
      Real.cos (rotatoryOddPhase A ζ ω k) = -Real.sqrt (1 - (rotatoryEta A ζ ω)⁻¹ ^ 2) := by
  obtain ⟨hinv, hlo, hhi⟩ := inv_eta_bounds hA hζ hω hη
  have hev : rotatoryEvenPhase A ζ ω k = Real.arcsin (2 * ζ * ω / A) + k * (2 * Real.pi) := by
    rw [rotatoryEvenPhase_def, Int.cast_mul, Int.cast_ofNat]; ring
  have hod : rotatoryOddPhase A ζ ω k =
      (Real.pi - Real.arcsin (2 * ζ * ω / A)) + k * (2 * Real.pi) := by
    rw [rotatoryOddPhase_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]; ring
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hev, Real.sin_add_int_mul_two_pi, Real.sin_arcsin hlo hhi]
  · rw [hod, Real.sin_add_int_mul_two_pi, Real.sin_pi_sub, Real.sin_arcsin hlo hhi]
  · rw [hev, Real.cos_add_int_mul_two_pi, Real.cos_arcsin, hinv]
  · rw [hod, Real.cos_add_int_mul_two_pi, Real.cos_pi_sub, Real.cos_arcsin, hinv]

/-- Complete iff characterization of all stationary rotatory phases solving
$\zeta\omega - \frac{A}{2}\sin\vartheta = 0$ for $\eta \ge 1$ ($A, \zeta, \omega > 0$). -/
theorem rotatoryStationary_iff {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 ≤ rotatoryEta A ζ ω) (ϑ : ℝ) :
    ζ * ω - (A / 2) * Real.sin ϑ = 0 ↔
      (∃ k : ℤ, ϑ = rotatoryEvenPhase A ζ ω k) ∨ (∃ k : ℤ, ϑ = rotatoryOddPhase A ζ ω k) := by
  obtain ⟨_, hlo, hhi⟩ := inv_eta_bounds hA hζ hω hη
  have heq : ζ * ω - (A / 2) * Real.sin ϑ = 0 ↔
      Real.sin (Real.arcsin (2 * ζ * ω / A)) = Real.sin ϑ := by
    rw [Real.sin_arcsin hlo hhi]
    constructor <;> intro h
    · field_simp [hA.ne']; linarith
    · have hm := congrArg ((A / 2) * ·) h
      field_simp [hA.ne'] at hm; linarith
  rw [heq, Real.sin_eq_sin_iff]
  constructor
  · rintro ⟨k, hk | hk⟩
    · exact Or.inl ⟨k, by rw [rotatoryEvenPhase_def, Int.cast_mul, Int.cast_ofNat]; linarith⟩
    · exact Or.inr ⟨k, by
        rw [rotatoryOddPhase_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
        linarith⟩
  · rintro (⟨k, rfl⟩ | ⟨k, rfl⟩)
    · exact ⟨k, Or.inl (by rw [rotatoryEvenPhase_def, Int.cast_mul, Int.cast_ofNat]; ring)⟩
    · exact ⟨k, Or.inr (by
        rw [rotatoryOddPhase_def, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one])⟩

private lemma isLocalMin_of_hasDerivAt_secondDeriv_pos {f f' : ℝ → ℝ} {x₀ c : ℝ} (hc : 0 < c)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f' x₀ = 0) (hf' : HasDerivAt f' c x₀) :
    IsLocalMin f x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, f x₀ < f x := by
  have hslope : ∀ᶠ x in 𝓝[≠] x₀, 0 < f' x / (x - x₀) := by
    filter_upwards [(hasDerivAt_iff_tendsto_slope.mp hf') (IsOpen.mem_nhds isOpen_Ioi hc)]
      with x hx
    simpa [slope, hf0, div_eq_inv_mul] using hx
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.mp (eventually_nhdsWithin_iff.mp hslope)
  have hright : StrictMonoOn f (Set.Icc x₀ (x₀ + δ)) := by
    refine strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc x₀ (x₀ + δ))
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hdiv := hball (by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]; linarith [hx.2]) (ne_of_gt hx.1)
    exact (div_pos_iff_of_pos_right (sub_pos.mpr hx.1)).mp hdiv
  have hleft : StrictAntiOn f (Set.Icc (x₀ - δ) x₀) := by
    refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Icc (x₀ - δ) x₀)
      (fun x _ ↦ (hf x).continuousAt.continuousWithinAt)
      (fun x _ ↦ (hf x).hasDerivWithinAt) fun x hx ↦ ?_
    rw [interior_Icc] at hx
    have hdiv := hball (by
      rw [Real.dist_eq, abs_of_neg (sub_neg.mpr hx.2)]; linarith [hx.1]) (ne_of_lt hx.2)
    have hsub : x - x₀ < 0 := sub_neg.mpr hx.2
    have hmul : f' x = f' x / (x - x₀) * (x - x₀) := (div_mul_cancel₀ _ hsub.ne).symm
    rw [hmul]
    exact mul_neg_of_pos_of_neg hdiv hsub
  have hstrict : ∀ ⦃x : ℝ⦄, dist x x₀ < δ → x ≠ x₀ → f x₀ < f x := fun x hx hne ↦ by
    rw [Real.dist_eq, abs_lt] at hx
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hleft ⟨by linarith [hx.1], hlt.le⟩ ⟨by linarith, le_rfl⟩ hlt
    · exact hright ⟨le_rfl, by linarith⟩ ⟨hgt.le, by linarith [hx.2]⟩ hgt
  refine ⟨Metric.eventually_nhds_iff.mpr ⟨δ, hδ, fun x hx ↦ ?_⟩,
    eventually_nhdsWithin_iff.mpr (Metric.eventually_nhds_iff.mpr ⟨δ, hδ, hstrict⟩)⟩
  by_cases hne : x = x₀
  · subst hne; exact le_rfl
  · exact (hstrict hx hne).le

private lemma isLocalMax_of_hasDerivAt_secondDeriv_neg {f f' : ℝ → ℝ} {x₀ c : ℝ} (hc : c < 0)
    (hf : ∀ x, HasDerivAt f (f' x) x) (hf0 : f' x₀ = 0) (hf' : HasDerivAt f' c x₀) :
    IsLocalMax f x₀ ∧ ∀ᶠ x in 𝓝[≠] x₀, f x < f x₀ := by
  obtain ⟨hmin, hst⟩ := isLocalMin_of_hasDerivAt_secondDeriv_pos (f := fun x ↦ -f x)
    (f' := fun x ↦ -f' x) (neg_pos.mpr hc) (fun x ↦ (hf x).neg) (by simp [hf0]) hf'.neg
  exact ⟨by filter_upwards [hmin] with x hx; linarith,
    by filter_upwards [hst] with x hx; linarith⟩

/-- Explicit second derivative of `rotatoryPotential` at `rotatoryOddPhase A ζ ω k`
($\eta \ge 1$). -/
theorem rotatoryOddPhase_secondDeriv_eq {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 ≤ rotatoryEta A ζ ω) (k : ℤ) :
    -(A / 2) * Real.cos (rotatoryOddPhase A ζ ω k) =
      (A / 2) * Real.sqrt (1 - (rotatoryEta A ζ ω)⁻¹ ^ 2) := by
  rw [(trig_rotatoryEvenOdd hA hζ hω hη k).2.2.2]; ring

/-- Explicit second derivative of `rotatoryPotential` at `rotatoryEvenPhase A ζ ω k`
($\eta \ge 1$). -/
theorem rotatoryEvenPhase_secondDeriv_eq {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 ≤ rotatoryEta A ζ ω) (k : ℤ) :
    -(A / 2) * Real.cos (rotatoryEvenPhase A ζ ω k) =
      -(A / 2) * Real.sqrt (1 - (rotatoryEta A ζ ω)⁻¹ ^ 2) := by
  rw [(trig_rotatoryEvenOdd hA hζ hω hη k).2.2.1]

private lemma sqrt_one_sub_inv_eta_sq_pos {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) :
    0 < Real.sqrt (1 - (rotatoryEta A ζ ω)⁻¹ ^ 2) := by
  have hinv_lt : (rotatoryEta A ζ ω)⁻¹ < 1 := inv_lt_one_of_one_lt₀ hη
  have hinv_pos : 0 < (rotatoryEta A ζ ω)⁻¹ := inv_pos.mpr (rotatoryEta_pos hA hζ hω)
  exact Real.sqrt_pos.mpr (by nlinarith)

/-- For $\eta > 1$ ($A, \zeta, \omega > 0$), every odd stationary phase `rotatoryOddPhase A ζ ω k`
has $U'' > 0$ and is a strict local minimum of `rotatoryPotential A ζ ω`. -/
theorem isLocalMin_rotatoryPotential_oddPhase {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) (k : ℤ) :
    0 < -(A / 2) * Real.cos (rotatoryOddPhase A ζ ω k) ∧
      IsLocalMin (rotatoryPotential A ζ ω) (rotatoryOddPhase A ζ ω k) ∧
      ∀ᶠ ϑ in 𝓝[≠] rotatoryOddPhase A ζ ω k,
        rotatoryPotential A ζ ω (rotatoryOddPhase A ζ ω k) < rotatoryPotential A ζ ω ϑ := by
  have hc_pos : 0 < -(A / 2) * Real.cos (rotatoryOddPhase A ζ ω k) := by
    rw [rotatoryOddPhase_secondDeriv_eq hA hζ hω hη.le k]
    exact mul_pos (by linarith) (sqrt_one_sub_inv_eta_sq_pos hA hζ hω hη)
  have hf0 : ζ * ω - (A / 2) * Real.sin (rotatoryOddPhase A ζ ω k) = 0 := by
    rw [(trig_rotatoryEvenOdd hA hζ hω hη.le k).2.1]; field_simp [hA.ne']; ring
  obtain ⟨hmin, hstrict⟩ := isLocalMin_of_hasDerivAt_secondDeriv_pos hc_pos
    (hasDerivAt_rotatoryPotential A ζ ω) hf0
    (hasDerivAt_rotatoryPotential_deriv A ζ ω (rotatoryOddPhase A ζ ω k))
  exact ⟨hc_pos, hmin, hstrict⟩

/-- For $\eta > 1$ ($A, \zeta, \omega > 0$), every even stationary phase `rotatoryEvenPhase A ζ ω k`
has $U'' < 0$ and is a strict local maximum of `rotatoryPotential A ζ ω`. -/
theorem isLocalMax_rotatoryPotential_evenPhase {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) (k : ℤ) :
    -(A / 2) * Real.cos (rotatoryEvenPhase A ζ ω k) < 0 ∧
      IsLocalMax (rotatoryPotential A ζ ω) (rotatoryEvenPhase A ζ ω k) ∧
      ∀ᶠ ϑ in 𝓝[≠] rotatoryEvenPhase A ζ ω k,
        rotatoryPotential A ζ ω ϑ < rotatoryPotential A ζ ω (rotatoryEvenPhase A ζ ω k) := by
  have hc_neg : -(A / 2) * Real.cos (rotatoryEvenPhase A ζ ω k) < 0 := by
    rw [rotatoryEvenPhase_secondDeriv_eq hA hζ hω hη.le k]
    have hpos := mul_pos (by linarith : 0 < A / 2) (sqrt_one_sub_inv_eta_sq_pos hA hζ hω hη)
    linarith
  have hf0 : ζ * ω - (A / 2) * Real.sin (rotatoryEvenPhase A ζ ω k) = 0 := by
    rw [(trig_rotatoryEvenOdd hA hζ hω hη.le k).1]; field_simp [hA.ne']; ring
  obtain ⟨hmax, hstrict⟩ := isLocalMax_of_hasDerivAt_secondDeriv_neg hc_neg
    (hasDerivAt_rotatoryPotential A ζ ω) hf0
    (hasDerivAt_rotatoryPotential_deriv A ζ ω (rotatoryEvenPhase A ζ ω k))
  exact ⟨hc_neg, hmax, hstrict⟩

/-- Concrete benchmark witness showing the direction of the $\eta = 1$ monotonicity threshold:
at $A = 8, \zeta = 1, \omega = 2$ ($\eta = 2 > 1$), `rotatoryPotential` is neither `Monotone`
nor `Antitone` and has a strict local minimum at $5\pi/6$; at $A = 2, \zeta = 1, \omega = 2$
($\eta = 1/2 < 1$), it is `StrictMono` with no local minima. -/
theorem rotatoryPotential_eta_threshold_counterexample :
    (rotatoryEta 8 1 2 = 2 ∧ 1 < rotatoryEta 8 1 2 ∧
      rotatoryPotential 8 1 2 Real.pi < rotatoryPotential 8 1 2 (Real.pi / 2) ∧
      ¬ Monotone (rotatoryPotential 8 1 2) ∧ ¬ Antitone (rotatoryPotential 8 1 2) ∧
      rotatoryOddPhase 8 1 2 0 = 5 * Real.pi / 6 ∧
      IsLocalMin (rotatoryPotential 8 1 2) (5 * Real.pi / 6) ∧
      ∀ᶠ ϑ in 𝓝[≠] (5 * Real.pi / 6),
        rotatoryPotential 8 1 2 (5 * Real.pi / 6) < rotatoryPotential 8 1 2 ϑ) ∧
    (rotatoryEta 2 1 2 = 1 / 2 ∧ rotatoryEta 2 1 2 < 1 ∧
      StrictMono (rotatoryPotential 2 1 2) ∧
      ∀ ϑ : ℝ, ¬ IsLocalMin (rotatoryPotential 2 1 2) ϑ) := by
  have heta2 : rotatoryEta 8 1 2 = 2 := by rw [rotatoryEta_def]; norm_num
  have heta_half : rotatoryEta 2 1 2 = 1 / 2 := by rw [rotatoryEta_def]; norm_num
  have hU_dec : rotatoryPotential 8 1 2 Real.pi < rotatoryPotential 8 1 2 (Real.pi / 2) := by
    rw [rotatoryPotential_def, rotatoryPotential_def, Real.cos_pi, Real.cos_pi_div_two]
    linarith [Real.pi_lt_four]
  have hnot_anti : ¬ Antitone (rotatoryPotential 8 1 2) := fun ha ↦ by
    have hle := ha (by linarith [Real.pi_pos] : (0 : ℝ) ≤ 2 * Real.pi)
    rw [rotatoryPotential_def, rotatoryPotential_def, Real.cos_zero, Real.cos_two_pi] at hle
    linarith [Real.pi_pos]
  have hodd0 : rotatoryOddPhase 8 1 2 0 = 5 * Real.pi / 6 := by
    have harcsin : Real.arcsin ((2 * 1 * 2 : ℝ) / 8) = Real.pi / 6 := by
      rw [show (2 * 1 * 2 : ℝ) / 8 = 1 / 2 by norm_num, ← Real.sin_pi_div_six]
      exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
    rw [rotatoryOddPhase_def, harcsin]; norm_num; ring
  have hmin := isLocalMin_rotatoryPotential_oddPhase (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) (by rw [heta2]; norm_num) 0
  rw [hodd0] at hmin
  refine ⟨⟨heta2, by rw [heta2]; norm_num, hU_dec, fun hm ↦ hU_dec.not_ge (hm (by
      linarith [Real.pi_pos] : Real.pi / 2 ≤ Real.pi)), hnot_anti, hodd0, hmin.2.1, hmin.2.2⟩,
    ⟨heta_half, by rw [heta_half]; norm_num,
      strictMono_rotatoryPotential_of_eta_le_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [heta_half]; norm_num),
      not_isLocalMin_rotatoryPotential_of_eta_le_one (by norm_num) (by norm_num) (by norm_num)
        (by rw [heta_half]; norm_num)⟩⟩

end PotentialLandscape

/-! ### 3. Linear Stability, Lyapunov Dissipation, & Absence of Phase Locking for `η < 1` -/

section PlanarStabilityAndLyapunov

/-- Planar vector field
$(\vartheta, w) \mapsto (w, -\zeta w - (\zeta\omega - \frac{A}{2}\sin\vartheta))$ for the
first-order reformulation of the averaged rotatory phase ODE on $\mathbb{R}^2$. -/
noncomputable def rotatoryPhaseField (A ζ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 fun i : Fin 2 ↦
    if i = 0 then x 1 else -ζ * x 1 - (ζ * ω - (A / 2) * Real.sin (x 0))

theorem rotatoryPhaseField_def (A ζ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotatoryPhaseField A ζ ω x = WithLp.toLp 2 fun i : Fin 2 ↦
      if i = 0 then x 1 else -ζ * x 1 - (ζ * ω - (A / 2) * Real.sin (x 0)) := by rfl

@[simp, grind =] theorem rotatoryPhaseField_zero (A ζ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotatoryPhaseField A ζ ω x 0 = x 1 := by rfl
@[simp, grind =] theorem rotatoryPhaseField_one (A ζ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    rotatoryPhaseField A ζ ω x 1 = -ζ * x 1 - (ζ * ω - (A / 2) * Real.sin (x 0)) := by rfl

/-- Explicit $2 \times 2$ Jacobian matrix of `rotatoryPhaseField` at angle $\vartheta$. -/
noncomputable def rotatoryPhaseJacobian (A ζ ϑ : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of fun i j ↦
    match i.1, j.1 with
    | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => (A / 2) * Real.cos ϑ | 1, 1 => -ζ | _, _ => 0

theorem rotatoryPhaseJacobian_def (A ζ ϑ : ℝ) :
    rotatoryPhaseJacobian A ζ ϑ = Matrix.of fun i j ↦
      match i.1, j.1 with
      | 0, 0 => 0 | 0, 1 => 1 | 1, 0 => (A / 2) * Real.cos ϑ | 1, 1 => -ζ | _, _ => 0 := by rfl

@[simp, grind =] theorem rotatoryPhaseJacobian_zero_zero (A ζ ϑ : ℝ) :
    rotatoryPhaseJacobian A ζ ϑ 0 0 = 0 := by rfl
@[simp, grind =] theorem rotatoryPhaseJacobian_zero_one (A ζ ϑ : ℝ) :
    rotatoryPhaseJacobian A ζ ϑ 0 1 = 1 := by rfl
@[simp, grind =] theorem rotatoryPhaseJacobian_one_zero (A ζ ϑ : ℝ) :
    rotatoryPhaseJacobian A ζ ϑ 1 0 = (A / 2) * Real.cos ϑ := by rfl
@[simp, grind =] theorem rotatoryPhaseJacobian_one_one (A ζ ϑ : ℝ) :
    rotatoryPhaseJacobian A ζ ϑ 1 1 = -ζ := by rfl

/-- Trace of `rotatoryPhaseJacobian A ζ ϑ` equals $-\zeta$. -/
@[simp, grind =]
theorem trace_rotatoryPhaseJacobian (A ζ ϑ : ℝ) :
    Matrix.trace (rotatoryPhaseJacobian A ζ ϑ) = -ζ := by
  simp [Matrix.trace, Fin.sum_univ_two]

/-- Determinant of `rotatoryPhaseJacobian A ζ ϑ` equals
$-\frac{A}{2}\cos\vartheta = U''(\vartheta)$. -/
@[simp, grind =]
theorem det_rotatoryPhaseJacobian (A ζ ϑ : ℝ) :
    Matrix.det (rotatoryPhaseJacobian A ζ ϑ) = -(A / 2) * Real.cos ϑ := by
  simp [Matrix.det_fin_two]

/-- Exact Fréchet derivative of `rotatoryPhaseField A ζ ω` at any $x \in \mathbb{R}^2$. -/
theorem hasFDerivAt_rotatoryPhaseField (A ζ ω : ℝ) (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (rotatoryPhaseField A ζ ω)
      ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)) (rotatoryPhaseJacobian A ζ (x 0))) x := by
  let L0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ := EuclideanSpace.proj 1
  let L1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ :=
    ((A / 2) * Real.cos (x 0)) • (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ) -
      ζ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ y 1) L0 x :=
    (EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt
  have hsin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ (A / 2) * Real.sin (y 0))
      (((A / 2) * Real.cos (x 0)) •
        (EuclideanSpace.proj 0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ)) x := by
    have hc := (Real.hasDerivAt_sin (x 0)).comp_hasFDerivAt x
      (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 2)).hasFDerivAt
    simpa [smul_smul, mul_comm] using hc.const_mul (A / 2)
  have h1 : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(ζ * y 1) - (ζ * ω - (A / 2) * Real.sin (y 0)))
      L1 x := by
    have hlin : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) ↦ -(ζ * y 1))
        (-(ζ • (EuclideanSpace.proj 1 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ))) x :=
      ((EuclideanSpace.proj (𝕜 := ℝ) (1 : Fin 2)).hasFDerivAt.const_mul ζ).neg
    refine (hlin.sub ((hasFDerivAt_const (ζ * ω) x).sub hsin)).congr_fderiv ?_
    dsimp only [L1]; abel
  have hpi : HasFDerivAt
      (fun y : EuclideanSpace ℝ (Fin 2) ↦
        fun i : Fin 2 ↦ if i = 0 then y 1 else -ζ * y 1 - (ζ * ω - (A / 2) * Real.sin (y 0)))
      (ContinuousLinearMap.pi fun i : Fin 2 ↦ if i = 0 then L0 else L1) x :=
    hasFDerivAt_pi.mpr fun i ↦ by fin_cases i <;> simpa using ‹_›
  have hsymm := (EuclideanSpace.equiv (Fin 2) ℝ).symm.hasFDerivAt.comp x hpi
  refine hsymm.congr_fderiv ?_
  ext v i; fin_cases i
  · simp [L0, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [L1, Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
      sub_eq_add_neg]

/-- Characteristic polynomial of `rotatoryPhaseJacobian A ζ ϑ`: $X^2 + \zeta X + \det J$. -/
theorem charpoly_rotatoryPhaseJacobian (A ζ ϑ : ℝ) :
    Matrix.charpoly (rotatoryPhaseJacobian A ζ ϑ) =
      Polynomial.X ^ 2 + Polynomial.C ζ * Polynomial.X +
        Polynomial.C (Matrix.det (rotatoryPhaseJacobian A ζ ϑ)) := by
  rw [Matrix.charpoly_fin_two, trace_rotatoryPhaseJacobian, map_neg, neg_mul, sub_neg_eq_add]

private lemma hasEigenvalue_toEuclideanCLM_iff {𝕜 : Type*} [RCLike 𝕜] (ζ d : 𝕜)
    (M : Matrix (Fin 2) (Fin 2) 𝕜) (h00 : M 0 0 = 0) (h01 : M 0 1 = 1) (h10 : M 1 0 = -d)
    (h11 : M 1 1 = -ζ) (μ : 𝕜) :
    Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := 𝕜) M).toLinearMap) μ ↔
      μ ^ 2 + ζ * μ + d = 0 := by
  rw [Module.End.hasEigenvalue_iff, Submodule.ne_bot_iff]
  constructor
  · rintro ⟨v, hv_mem, hv_ne⟩
    rw [Module.End.mem_eigenspace_iff] at hv_mem
    have hcomp := fun i ↦ congrArg (fun u : EuclideanSpace 𝕜 (Fin 2) ↦ u i) hv_mem
    have h0 : v 1 = μ * v 0 := by
      simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
        using hcomp 0
    have h1 : -d * v 0 - ζ * v 1 = μ * v 1 := by
      simpa [Matrix.ofLp_toEuclideanCLM, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h10, h11,
        sub_eq_add_neg] using hcomp 1
    have hv0 : v 0 ≠ 0 := fun hv0z ↦ hv_ne (by ext i; fin_cases i <;> simp [h0, hv0z])
    have hmul : (μ ^ 2 + ζ * μ + d) * v 0 = 0 := by
      calc (μ ^ 2 + ζ * μ + d) * v 0 = μ * (μ * v 0) + ζ * (μ * v 0) + d * v 0 := by ring
        _ = μ * v 1 + ζ * v 1 + d * v 0 := by rw [h0]
        _ = 0 := by linear_combination -h1
    exact (mul_eq_zero.mp hmul).resolve_right hv0
  · intro hquad
    let v : EuclideanSpace 𝕜 (Fin 2) := WithLp.toLp 2 fun i : Fin 2 ↦ if i = 0 then (1 : 𝕜) else μ
    refine ⟨v, Module.End.mem_eigenspace_iff.mpr ?_, fun hvz ↦ ?_⟩
    · ext i; fin_cases i
      · simp [v, Matrix.toEuclideanCLM_toLp, Matrix.mulVec, dotProduct, Fin.sum_univ_two, h00, h01]
      · rw [show (⟨1, by omega⟩ : Fin 2) = 1 from rfl]
        simp only [v, ContinuousLinearMap.coe_coe, Matrix.toEuclideanCLM_toLp, PiLp.toLp_apply,
          Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, PiLp.smul_apply, smul_eq_mul,
          ↓reduceIte, mul_one, one_ne_zero, h10, h11]
        linear_combination -hquad
    · have h0 := congrArg (fun u : EuclideanSpace 𝕜 (Fin 2) ↦ u 0) hvz
      simp [v] at h0

/-- Exact eigenvalue characterization for the complexified Jacobian
`(rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom`. -/
theorem hasEigenvalue_rotatoryPhaseJacobian_complex_iff (A ζ ϑ : ℝ) (μ : ℂ) :
    Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      ((rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom)).toLinearMap) μ ↔
      μ ^ 2 + (ζ : ℂ) * μ + ((Matrix.det (rotatoryPhaseJacobian A ζ ϑ) : ℝ) : ℂ) = 0 :=
  hasEigenvalue_toEuclideanCLM_iff (ζ : ℂ)
    ((Matrix.det (rotatoryPhaseJacobian A ζ ϑ) : ℝ) : ℂ)
    ((rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom)
    (by simp) (by simp) (by simp [det_rotatoryPhaseJacobian]) (by simp) μ

private lemma hasEigenvalue_rotatoryPhaseJacobian_real_iff (A ζ ϑ μ : ℝ) :
    Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
      (rotatoryPhaseJacobian A ζ ϑ)).toLinearMap) μ ↔
      μ ^ 2 + ζ * μ + Matrix.det (rotatoryPhaseJacobian A ζ ϑ) = 0 :=
  hasEigenvalue_toEuclideanCLM_iff ζ (Matrix.det (rotatoryPhaseJacobian A ζ ϑ))
    (rotatoryPhaseJacobian A ζ ϑ) rfl rfl (by simp [det_rotatoryPhaseJacobian]) rfl μ

private lemma complex_quad_re_im {ζ d : ℝ} {μ : ℂ} (h : μ ^ 2 + (ζ : ℂ) * μ + (d : ℂ) = 0) :
    μ.re ^ 2 - μ.im ^ 2 + ζ * μ.re + d = 0 ∧ (2 * μ.re + ζ) * μ.im = 0 := by
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp only [sq, Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
    zero_mul, sub_zero, Complex.zero_re, Complex.add_im, Complex.mul_im, add_zero,
    Complex.zero_im] at hre him
  exact ⟨by rw [sq, sq]; exact hre, by linarith⟩

private lemma complex_quad_real_roots {ζ d Δ : ℝ} (hΔ : Δ = ζ ^ 2 - 4 * d) (hΔ0 : 0 ≤ Δ)
    {μ : ℂ} (h : μ ^ 2 + (ζ : ℂ) * μ + (d : ℂ) = 0) :
    μ.im = 0 ∧ (μ.re = (-ζ - Real.sqrt Δ) / 2 ∨ μ.re = (-ζ + Real.sqrt Δ) / 2) := by
  obtain ⟨hre, him⟩ := complex_quad_re_im h
  have him0 : μ.im = 0 := by
    rcases mul_eq_zero.mp him with hre2 | h0
    · have : μ.im ^ 2 = -Δ / 4 := by
        have hre_eq : μ.re = -ζ / 2 := by linarith
        rw [hre_eq] at hre; linarith [hΔ]
      exact sq_eq_zero_iff.mp (le_antisymm (by linarith) (sq_nonneg _))
    · exact h0
  rw [him0, zero_pow two_ne_zero, sub_zero] at hre
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hprod : (μ.re - (-ζ - Real.sqrt Δ) / 2) * (μ.re - (-ζ + Real.sqrt Δ) / 2) = 0 := by
    linear_combination hre - (1 / 4 : ℝ) * hsq - (1 / 4 : ℝ) * hΔ
  exact ⟨him0, (mul_eq_zero.mp hprod).imp sub_eq_zero.mp sub_eq_zero.mp⟩

/-- For $\eta > 1$ ($A, \zeta, \omega > 0$), at every odd stationary phase every complex eigenvalue
of the Jacobian has strictly negative real part (asymptotic stability). -/
theorem rotatoryOddPhase_eigenvalue_re_neg {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) (k : ℤ) {μ : ℂ}
    (hμ : Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
      ((rotatoryPhaseJacobian A ζ (rotatoryOddPhase A ζ ω k)).map Complex.ofRealHom)).toLinearMap)
      μ) :
    μ.re < 0 := by
  have hd : 0 < Matrix.det (rotatoryPhaseJacobian A ζ (rotatoryOddPhase A ζ ω k)) := by
    rw [det_rotatoryPhaseJacobian]; exact (isLocalMin_rotatoryPotential_oddPhase hA hζ hω hη k).1
  obtain ⟨hre, him⟩ := complex_quad_re_im
    ((hasEigenvalue_rotatoryPhaseJacobian_complex_iff _ _ _ _).mp hμ)
  rcases mul_eq_zero.mp him with hre2 | him0
  · linarith
  · rw [him0, zero_pow two_ne_zero, sub_zero] at hre
    by_contra hge
    have hnonneg : 0 ≤ μ.re := not_lt.mp hge
    nlinarith

/-- Stable focus versus stable node classification at `rotatoryOddPhase A ζ ω k` for $\eta > 1$:
- if $\zeta^2 < 4 \det J$, complex conjugate eigenvalues $-\zeta/2 \pm i\sqrt{\det J - \zeta^2/4}$;
- if $4 \det J \le \zeta^2$, two real negative eigenvalues
  $(-\zeta \pm \sqrt{\zeta^2 - 4\det J})/2$. -/
theorem rotatoryOddPhase_focus_vs_node {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) (k : ℤ) :
    let ϑ := rotatoryOddPhase A ζ ω k
    let d := Matrix.det (rotatoryPhaseJacobian A ζ ϑ)
    0 < d ∧
    (ζ ^ 2 < 4 * d →
      ∀ μ : ℂ, Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom)).toLinearMap) μ →
        μ.re = -ζ / 2 ∧ μ.im ^ 2 = d - ζ ^ 2 / 4 ∧ μ.im ≠ 0) ∧
    (4 * d ≤ ζ ^ 2 →
      ∃ μ₁ μ₂ : ℝ, μ₁ ≤ μ₂ ∧ μ₂ < 0 ∧
        Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          (rotatoryPhaseJacobian A ζ ϑ)).toLinearMap) μ₁ ∧
        Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
          (rotatoryPhaseJacobian A ζ ϑ)).toLinearMap) μ₂ ∧
        ∀ μ : ℂ, Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
          ((rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom)).toLinearMap) μ →
          μ.im = 0 ∧ (μ.re = μ₁ ∨ μ.re = μ₂)) := by
  intro ϑ d
  have hd : 0 < d := by
    dsimp [d, ϑ]; rw [det_rotatoryPhaseJacobian]
    exact (isLocalMin_rotatoryPotential_oddPhase hA hζ hω hη k).1
  refine ⟨hd, fun hfocus μ hμ ↦ ?_, fun hnode ↦ ?_⟩
  · obtain ⟨hre, him⟩ := complex_quad_re_im
      ((hasEigenvalue_rotatoryPhaseJacobian_complex_iff _ _ _ _).mp hμ)
    have him_ne : μ.im ≠ 0 := fun him0 ↦ by
      rw [him0, zero_pow two_ne_zero, sub_zero] at hre
      nlinarith [sq_nonneg (2 * μ.re + ζ)]
    have hre_eq : μ.re = -ζ / 2 := by linarith [(mul_eq_zero.mp him).resolve_right him_ne]
    exact ⟨hre_eq, by rw [hre_eq] at hre; linarith, him_ne⟩
  · let Δ : ℝ := ζ ^ 2 - 4 * d
    have hΔ0 : 0 ≤ Δ := sub_nonneg.mpr hnode
    have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ0
    have hrt_lt : Real.sqrt Δ < ζ := by
      rw [← Real.sqrt_sq hζ.le]; exact Real.sqrt_lt_sqrt hΔ0 (by dsimp [Δ]; linarith)
    let μ₁ : ℝ := (-ζ - Real.sqrt Δ) / 2
    let μ₂ : ℝ := (-ζ + Real.sqrt Δ) / 2
    refine ⟨μ₁, μ₂, by dsimp [μ₁, μ₂]; linarith [Real.sqrt_nonneg Δ], by dsimp [μ₂]; linarith,
      (hasEigenvalue_rotatoryPhaseJacobian_real_iff _ _ _ _).mpr
        (by dsimp [μ₁]; linear_combination (1 / 4 : ℝ) * hsq),
      (hasEigenvalue_rotatoryPhaseJacobian_real_iff _ _ _ _).mpr
        (by dsimp [μ₂]; linear_combination (1 / 4 : ℝ) * hsq), fun μ hμ ↦ ?_⟩
    exact complex_quad_real_roots (rfl : Δ = ζ ^ 2 - 4 * d) hΔ0
      ((hasEigenvalue_rotatoryPhaseJacobian_complex_iff _ _ _ _).mp hμ)

/-- For $\eta > 1$ ($A, \zeta, \omega > 0$), every even stationary phase `rotatoryEvenPhase A ζ ω k`
has $\det J < 0$ and is an unstable saddle with eigenvalues $\mu_1 < 0 < \mu_2$. -/
theorem rotatoryEvenPhase_saddle {A ζ ω : ℝ} (hA : 0 < A) (hζ : 0 < ζ) (hω : 0 < ω)
    (hη : 1 < rotatoryEta A ζ ω) (k : ℤ) :
    let ϑ := rotatoryEvenPhase A ζ ω k
    let d := Matrix.det (rotatoryPhaseJacobian A ζ ϑ)
    d < 0 ∧
    ∃ μ₁ μ₂ : ℝ, μ₁ < 0 ∧ 0 < μ₂ ∧
      Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (rotatoryPhaseJacobian A ζ ϑ)).toLinearMap) μ₁ ∧
      Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℝ)
        (rotatoryPhaseJacobian A ζ ϑ)).toLinearMap) μ₂ ∧
      ∀ μ : ℂ, Module.End.HasEigenvalue ((Matrix.toEuclideanCLM (n := Fin 2) (𝕜 := ℂ)
        ((rotatoryPhaseJacobian A ζ ϑ).map Complex.ofRealHom)).toLinearMap) μ →
        μ.im = 0 ∧ (μ.re = μ₁ ∨ μ.re = μ₂) := by
  intro ϑ d
  have hd : d < 0 := by
    dsimp [d, ϑ]; rw [det_rotatoryPhaseJacobian]
    exact (isLocalMax_rotatoryPotential_evenPhase hA hζ hω hη k).1
  let Δ : ℝ := ζ ^ 2 - 4 * d
  have hΔ0 : 0 ≤ Δ := by dsimp [Δ]; nlinarith
  have hsq : Real.sqrt Δ ^ 2 = Δ := Real.sq_sqrt hΔ0
  have hrt_gt : ζ < Real.sqrt Δ := by
    rw [← Real.sqrt_sq hζ.le]; exact Real.sqrt_lt_sqrt (sq_nonneg ζ) (by dsimp [Δ]; linarith)
  let μ₁ : ℝ := (-ζ - Real.sqrt Δ) / 2
  let μ₂ : ℝ := (-ζ + Real.sqrt Δ) / 2
  refine ⟨hd, μ₁, μ₂, by dsimp [μ₁]; linarith, by dsimp [μ₂]; linarith,
    (hasEigenvalue_rotatoryPhaseJacobian_real_iff _ _ _ _).mpr
      (by dsimp [μ₁]; linear_combination (1 / 4 : ℝ) * hsq),
    (hasEigenvalue_rotatoryPhaseJacobian_real_iff _ _ _ _).mpr
      (by dsimp [μ₂]; linear_combination (1 / 4 : ℝ) * hsq), fun μ hμ ↦ ?_⟩
  exact complex_quad_real_roots (rfl : Δ = ζ ^ 2 - 4 * d) hΔ0
    ((hasEigenvalue_rotatoryPhaseJacobian_complex_iff _ _ _ _).mp hμ)

/-- Mechanical energy Lyapunov function $E(\vartheta, w) = \frac{1}{2}w^2 + U(\vartheta)$ for
the averaged rotatory phase ODE. -/
noncomputable def rotatoryMechanicalEnergy (A ζ ω ϑ w : ℝ) : ℝ :=
  (1 / 2) * w ^ 2 + rotatoryPotential A ζ ω ϑ

theorem rotatoryMechanicalEnergy_def (A ζ ω ϑ w : ℝ) :
    rotatoryMechanicalEnergy A ζ ω ϑ w = (1 / 2) * w ^ 2 + rotatoryPotential A ζ ω ϑ := by rfl

/-- Exact energy dissipation rate $\frac{d}{dt} E(\vartheta(t), \vartheta'(t)) =
-\zeta (\vartheta'(t))^2$ along any solution of the averaged rotatory phase ODE. -/
theorem hasDerivAt_rotatoryMechanicalEnergy {A ζ ω : ℝ} {ϑ : ℝ → ℝ} {t : ℝ}
    (hϑ : HasDerivAt ϑ (deriv ϑ t) t)
    (hϑ' : HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    HasDerivAt (fun s ↦ rotatoryMechanicalEnergy A ζ ω (ϑ s) (deriv ϑ s))
      (-ζ * (deriv ϑ t) ^ 2) t := by
  have hkin : HasDerivAt (fun s ↦ (1 / 2 : ℝ) * (deriv ϑ s) ^ 2)
      (deriv ϑ t * (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t))) t := by
    simpa [pow_one] using ((hϑ'.pow 2).const_mul (1 / 2 : ℝ)).congr_deriv
      (by simp only [Nat.cast_ofNat]; ring)
  have hpot := (hasDerivAt_rotatoryPotential A ζ ω (ϑ t)).comp t hϑ
  rw [show (fun s ↦ rotatoryMechanicalEnergy A ζ ω (ϑ s) (deriv ϑ s)) =
      fun s ↦ (1 / 2 : ℝ) * (deriv ϑ s) ^ 2 + rotatoryPotential A ζ ω (ϑ s) from
    funext fun s ↦ rotatoryMechanicalEnergy_def A ζ ω (ϑ s) (deriv ϑ s)]
  exact (hkin.add hpot).congr_deriv (by ring)

/-- For $\zeta \ge 0$, `rotatoryMechanicalEnergy` decreases monotonically (`AntitoneOn`) along
every solution of the averaged rotatory phase ODE on a convex time domain. -/
theorem antitoneOn_rotatoryMechanicalEnergy {A ζ ω : ℝ} (hζ : 0 ≤ ζ) {s : Set ℝ}
    (hs : Convex ℝ s) {ϑ : ℝ → ℝ}
    (hϑ : ∀ t ∈ s, HasDerivAt ϑ (deriv ϑ t) t)
    (hϑ' : ∀ t ∈ s, HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    AntitoneOn (fun t ↦ rotatoryMechanicalEnergy A ζ ω (ϑ t) (deriv ϑ t)) s := by
  have hE : ∀ t ∈ s, HasDerivAt (fun u ↦ rotatoryMechanicalEnergy A ζ ω (ϑ u) (deriv ϑ u))
      (-ζ * (deriv ϑ t) ^ 2) t := fun t ht ↦
    hasDerivAt_rotatoryMechanicalEnergy (hϑ t ht) (hϑ' t ht)
  exact antitoneOn_of_hasDerivWithinAt_nonpos hs
    (fun t ht ↦ (hE t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ (hE t (interior_subset ht)).hasDerivWithinAt)
    (fun t _ ↦ by nlinarith [sq_nonneg (deriv ϑ t)])

private lemma hasDerivAt_rotatoryIntegratingFactor {A ζ ω : ℝ} (hζ : 0 < ζ) (hω : 0 < ω)
    {ϑ : ℝ → ℝ} {t : ℝ}
    (hϑ' : HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    HasDerivAt (fun s ↦ Real.exp (ζ * s) * (deriv ϑ s + ω * (1 - rotatoryEta A ζ ω)))
      (Real.exp (ζ * t) * ((A / 2) * (Real.sin (ϑ t) - 1))) t := by
  have hexp : HasDerivAt (fun s ↦ Real.exp (ζ * s)) (ζ * Real.exp (ζ * t)) t := by
    simpa [mul_comm] using ((by simpa using (hasDerivAt_id t).const_mul ζ :
      HasDerivAt (fun s : ℝ ↦ ζ * s) ζ t)).exp
  have heta : ζ * (ω * (1 - rotatoryEta A ζ ω)) = ζ * ω - A / 2 := by
    rw [rotatoryEta_def]; field_simp [hζ.ne', hω.ne']
  refine (hexp.mul (hϑ'.add_const (ω * (1 - rotatoryEta A ζ ω)))).congr_deriv ?_
  calc ζ * Real.exp (ζ * t) * (deriv ϑ t + ω * (1 - rotatoryEta A ζ ω)) +
        Real.exp (ζ * t) * (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t))
      = Real.exp (ζ * t) * (ζ * (ω * (1 - rotatoryEta A ζ ω)) - ζ * ω +
          (A / 2) * Real.sin (ϑ t)) := by ring
    _ = Real.exp (ζ * t) * ((A / 2) * (Real.sin (ϑ t) - 1)) := by rw [heta]; ring

/-- Integrating-factor differential inequality along the averaged rotatory phase ODE
($A \ge 0$, $\zeta > 0$, $\omega > 0$):
$\frac{d}{dt}\bigl(e^{\zeta t}(\vartheta'(t) + \omega(1 - \eta))\bigr) \le 0$. -/
theorem hasDerivAt_rotatoryIntegratingFactor_nonpos {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) {ϑ : ℝ → ℝ} {t : ℝ}
    (hϑ' : HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    ∃ d ≤ 0, HasDerivAt
      (fun s ↦ Real.exp (ζ * s) * (deriv ϑ s + ω * (1 - rotatoryEta A ζ ω))) d t :=
  ⟨Real.exp (ζ * t) * ((A / 2) * (Real.sin (ϑ t) - 1)),
    mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
      (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (Real.sin_le_one _))),
    hasDerivAt_rotatoryIntegratingFactor hζ hω hϑ'⟩

/-- Explicit exponential upper bound on $\vartheta'(t)$ for any solution of the averaged rotatory
phase ODE on $[0, \infty)$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$). -/
theorem deriv_rotatoryPhase_le_of_eta_lt_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ) (hω : 0 < ω)
    {ϑ : ℝ → ℝ}
    (hϑ' : ∀ t ≥ 0, HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t)
    {t : ℝ} (ht : 0 ≤ t) :
    deriv ϑ t ≤ -ω * (1 - rotatoryEta A ζ ω) +
      (deriv ϑ 0 + ω * (1 - rotatoryEta A ζ ω)) * Real.exp (-ζ * t) := by
  let g : ℝ → ℝ := fun s ↦ Real.exp (ζ * s) * (deriv ϑ s + ω * (1 - rotatoryEta A ζ ω))
  have hg_anti : AntitoneOn g (Set.Ici 0) :=
    antitoneOn_of_hasDerivWithinAt_nonpos (convex_Ici 0)
      (f' := fun s ↦ Real.exp (ζ * s) * ((A / 2) * (Real.sin (ϑ s) - 1)))
      (fun s hs ↦ (hasDerivAt_rotatoryIntegratingFactor hζ hω
        (hϑ' s hs)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hasDerivAt_rotatoryIntegratingFactor hζ hω
        (hϑ' s (interior_subset hs))).hasDerivWithinAt)
      (fun s _ ↦ mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le
        (mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr (Real.sin_le_one _))))
  have hle : g t ≤ g 0 := hg_anti (Set.mem_Ici.mpr le_rfl) (Set.mem_Ici.mpr ht) ht
  have hdiv := mul_le_mul_of_nonneg_left hle (Real.exp_pos (-ζ * t)).le
  dsimp [g] at hdiv
  rw [mul_zero, Real.exp_zero, one_mul, ← mul_assoc, ← Real.exp_add,
    show -ζ * t + ζ * t = 0 by ring, Real.exp_zero, one_mul] at hdiv
  linarith

/-- When $\eta < 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$), $\vartheta'(t)$ eventually becomes
strictly negative along any solution of the averaged rotatory phase ODE on $[0, \infty)$. -/
theorem eventually_deriv_rotatoryPhase_neg_of_eta_lt_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω < 1) {ϑ : ℝ → ℝ}
    (hϑ' : ∀ t ≥ 0, HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    ∀ᶠ t in atTop, deriv ϑ t ≤ -(ω * (1 - rotatoryEta A ζ ω)) / 2 := by
  let δ : ℝ := ω * (1 - rotatoryEta A ζ ω)
  have hδ : 0 < δ := mul_pos hω (sub_pos.mpr hη)
  have hexp : Tendsto (fun t ↦ (deriv ϑ 0 + δ) * Real.exp (-ζ * t)) atTop (nhds 0) := by
    simpa using (Real.tendsto_exp_atBot.comp
      (tendsto_id.const_mul_atTop_of_neg (neg_lt_zero.mpr hζ))).const_mul (deriv ϑ 0 + δ)
  filter_upwards [eventually_ge_atTop (0 : ℝ),
    hexp (Iic_mem_nhds (show (0 : ℝ) < δ / 2 by linarith))] with t ht hsm
  have hsm' : (deriv ϑ 0 + ω * (1 - rotatoryEta A ζ ω)) * Real.exp (-ζ * t) ≤ δ / 2 := hsm
  have hbd := deriv_rotatoryPhase_le_of_eta_lt_one hA hζ hω hϑ' ht
  dsimp [δ] at hsm' ⊢; linarith

/-- Absence of phase locking for $\eta < 1$ ($A \ge 0$, $\zeta > 0$, $\omega > 0$): every solution
$\vartheta$ of the averaged rotatory phase ODE on $[0, \infty)$ drifts to $-\infty$
(`Tendsto ϑ atTop atBot`). -/
theorem tendsto_rotatoryPhase_atBot_of_eta_lt_one {A ζ ω : ℝ} (hA : 0 ≤ A) (hζ : 0 < ζ)
    (hω : 0 < ω) (hη : rotatoryEta A ζ ω < 1) {ϑ : ℝ → ℝ}
    (hϑ : ∀ t ≥ 0, HasDerivAt ϑ (deriv ϑ t) t)
    (hϑ' : ∀ t ≥ 0, HasDerivAt (deriv ϑ) (-ζ * (ω + deriv ϑ t) + (A / 2) * Real.sin (ϑ t)) t) :
    Tendsto ϑ atTop atBot := by
  let c : ℝ := -(ω * (1 - rotatoryEta A ζ ω)) / 2
  have hc : c < 0 := by
    have : 0 < ω * (1 - rotatoryEta A ζ ω) := mul_pos hω (sub_pos.mpr hη)
    dsimp [c]; linarith
  obtain ⟨T₀, hT₀⟩ := eventually_atTop.mp
    ((eventually_deriv_rotatoryPhase_neg_of_eta_lt_one hA hζ hω hη hϑ').and
      (eventually_ge_atTop (0 : ℝ)))
  have hlin : ∀ t ≥ T₀, ϑ t ≤ (ϑ T₀ - c * T₀) + c * t := fun t ht ↦ by
    have hmvt := convex_Icc T₀ t |>.image_sub_le_mul_sub_of_deriv_le
      (fun s hs ↦ (hϑ s ((hT₀ T₀ le_rfl).2.trans hs.1)).continuousAt.continuousWithinAt)
      (fun s hs ↦ (hϑ s ((hT₀ T₀ le_rfl).2.trans
        (interior_subset hs).1)).differentiableAt.differentiableWithinAt)
      (fun s hs ↦ (hT₀ s (interior_subset hs).1).1)
      T₀ (Set.left_mem_Icc.mpr ht) t (Set.right_mem_Icc.mpr ht) ht
    dsimp [c]; linarith
  have hbot : Tendsto (fun t ↦ (ϑ T₀ - c * T₀) + c * t) atTop atBot :=
    tendsto_const_nhds.add_atBot (tendsto_id.const_mul_atTop_of_neg hc)
  exact tendsto_atBot_mono' atTop (eventually_ge_atTop T₀ |>.mono hlin) hbot

end PlanarStabilityAndLyapunov

/-! ### 4. Two-Component Velocity Decomposition & Steady Capsule Drift (Sec. 5.1–5.2) -/

section VelocityDecompositionAndDrift

/-- Zero-mean oscillatory capsule velocity component $\tilde{u}(t)$ with frozen slow phase
$\vartheta_a$ and phase velocity $\vartheta_a'$. -/
noncomputable def rotatoryOscVelocity (ε A ζ ω ϑₐ ϑₐ' t : ℝ) : ℝ :=
  -(ε / ω) * ((ω + ϑₐ') ^ 2 * Real.cos (ω * t + ϑₐ) -
    (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) * Real.sin (ω * t + ϑₐ))

theorem rotatoryOscVelocity_def (ε A ζ ω ϑₐ ϑₐ' t : ℝ) :
    rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ' t =
      -(ε / ω) * ((ω + ϑₐ') ^ 2 * Real.cos (ω * t + ϑₐ) -
        (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) * Real.sin (ω * t + ϑₐ)) := by rfl

/-- Compact harmonic amplitude $B(\vartheta_a, \vartheta_a')$ of the oscillatory capsule velocity
component. -/
noncomputable def rotatoryAmpB (A ζ ω ϑₐ ϑₐ' : ℝ) : ℝ :=
  (1 / ω) * Real.sqrt ((ω + ϑₐ') ^ 4 + (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) ^ 2)

theorem rotatoryAmpB_def (A ζ ω ϑₐ ϑₐ' : ℝ) :
    rotatoryAmpB A ζ ω ϑₐ ϑₐ' =
      (1 / ω) * Real.sqrt ((ω + ϑₐ') ^ 4 + (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) ^ 2) := by rfl

/-- Compact harmonic phase $\phi_a(\vartheta_a, \vartheta_a')$ of the oscillatory capsule velocity
component. -/
noncomputable def rotatoryPhasePhi (A ζ ω ϑₐ ϑₐ' : ℝ) : ℝ :=
  ϑₐ + Real.arctan ((ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) / (ω + ϑₐ') ^ 2)

theorem rotatoryPhasePhi_def (A ζ ω ϑₐ ϑₐ' : ℝ) :
    rotatoryPhasePhi A ζ ω ϑₐ ϑₐ' =
      ϑₐ + Real.arctan ((ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) / (ω + ϑₐ') ^ 2) := by rfl

/-- Strict positivity of `rotatoryAmpB` when $\omega > 0$ and $\omega + \vartheta_a' \neq 0$. -/
theorem rotatoryAmpB_pos {A ζ ω ϑₐ ϑₐ' : ℝ} (hω : 0 < ω) (hvel : ω + ϑₐ' ≠ 0) :
    0 < rotatoryAmpB A ζ ω ϑₐ ϑₐ' := by
  rw [rotatoryAmpB_def]
  have hsq : 0 < (ω + ϑₐ') ^ 2 := sq_pos_of_ne_zero hvel
  have h4 : 0 < (ω + ϑₐ') ^ 4 := by nlinarith
  exact mul_pos (one_div_pos.mpr hω) (Real.sqrt_pos.mpr (by positivity))

/-- Exact time derivative of `rotatoryOscVelocity` for $\omega \neq 0$ with frozen
$(\vartheta_a, \vartheta_a')$. -/
theorem hasDerivAt_rotatoryOscVelocity (ε A ζ : ℝ) {ω : ℝ} (hω : ω ≠ 0) (ϑₐ ϑₐ' t : ℝ) :
    HasDerivAt (rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ')
      (ε * ((ω + ϑₐ') ^ 2 * Real.sin (ω * t + ϑₐ) +
        (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) * Real.cos (ω * t + ϑₐ))) t := by
  rw [show rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ' = fun s ↦ -(ε / ω) *
      ((ω + ϑₐ') ^ 2 * Real.cos (ω * s + ϑₐ) -
        (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) * Real.sin (ω * s + ϑₐ)) from
    funext (rotatoryOscVelocity_def ε A ζ ω ϑₐ ϑₐ')]
  have harg : HasDerivAt (fun s ↦ ω * s + ϑₐ) ω t := by
    simpa using ((hasDerivAt_id t).const_mul ω).add_const ϑₐ
  have hcos := ((Real.hasDerivAt_cos (ω * t + ϑₐ)).comp t harg).const_mul ((ω + ϑₐ') ^ 2)
  have hsin := ((Real.hasDerivAt_sin (ω * t + ϑₐ)).comp t harg).const_mul
    (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ)
  refine ((hcos.sub hsin).const_mul (-(ε / ω))).congr_deriv ?_
  field_simp [hω]; ring

/-- Algebraic consistency of the oscillatory velocity derivative when substituting the averaged
rotatory phase acceleration $\vartheta_a'' = -\zeta(\omega + \vartheta_a') +
\frac{A}{2}\sin\vartheta_a$. -/
theorem rotatoryOscVelocity_deriv_eq_eq43 (ε A ζ ω ϑₐ ϑₐ' ϑₐ'' t : ℝ)
    (h37 : ϑₐ'' = -ζ * (ω + ϑₐ') + (A / 2) * Real.sin ϑₐ) :
    ε * (ω + ϑₐ') ^ 2 * Real.sin (ω * t + ϑₐ) - ε * Real.cos (ω * t + ϑₐ) * ϑₐ'' =
      ε * ((ω + ϑₐ') ^ 2 * Real.sin (ω * t + ϑₐ) +
        (ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ) * Real.cos (ω * t + ϑₐ)) := by
  rw [h37]; ring

/-- Direct split of the capsule acceleration equation in `rotatoryScaledEq34` into the asymmetric
damping drift term and `deriv (rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ') t`. -/
theorem rotatoryScaledEq34_split_osc_deriv {ε ω A ζ μ₁ μ₂ t D Dp u up ϑₐ ϑₐ' ϑₐ'' : ℝ}
    (hω : ω ≠ 0)
    (h34 : rotatoryScaledEq34 ε ω A ζ μ₁ μ₂ t (D + u) (Dp + up) (ω * t + ϑₐ) (ω + ϑₐ') ϑₐ'')
    (h44 : Dp = -ε * asymmetricDampingForce μ₁ μ₂ (D + u))
    (h37 : ϑₐ'' = -ζ * (ω + ϑₐ') + (A / 2) * Real.sin ϑₐ) :
    up = deriv (rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ') t := by
  rw [rotatoryScaledEq34_def] at h34
  rw [(hasDerivAt_rotatoryOscVelocity ε A ζ hω ϑₐ ϑₐ' t).deriv]
  linarith [h34.1, rotatoryOscVelocity_deriv_eq_eq43 ε A ζ ω ϑₐ ϑₐ' ϑₐ'' t h37]

/-- Intended-domain witness at the rotatory benchmark parameters
($\varepsilon = 0.01, A = 8, \zeta = 1, \omega = 2, \vartheta_a = 0, \vartheta_a' = 0, t = 0$,
where $0 < \varepsilon < 1$ and $\eta = 2 > 1$) showing that the exact time derivative of
`rotatoryOscVelocity` equals $0.02$, whereas negating the $\cos(\omega t + \vartheta_a)$ term
yields $-0.02 \neq 0.02$. -/
theorem eq45_printed_sign_mismatch :
    (0 : ℝ) < 0.01 ∧ (0.01 : ℝ) < 1 ∧ 1 < rotatoryEta 8 1 2 ∧
      deriv (rotatoryOscVelocity 0.01 8 1 2 0 0) 0 = 0.02 ∧
      (0.01 : ℝ) * ((2 + 0) ^ 2 * Real.sin (2 * 0 + 0) -
        (1 * (2 + 0) - (8 / 2) * Real.sin 0) * Real.cos (2 * 0 + 0)) = -0.02 ∧
      deriv (rotatoryOscVelocity 0.01 8 1 2 0 0) 0 ≠
        (0.01 : ℝ) * ((2 + 0) ^ 2 * Real.sin (2 * 0 + 0) -
          (1 * (2 + 0) - (8 / 2) * Real.sin 0) * Real.cos (2 * 0 + 0)) := by
  have hη : 1 < rotatoryEta 8 1 2 := by rw [rotatoryEta_def]; norm_num
  have hd : deriv (rotatoryOscVelocity 0.01 8 1 2 0 0) 0 = 0.02 := by
    rw [(hasDerivAt_rotatoryOscVelocity 0.01 8 1 (by norm_num : (2 : ℝ) ≠ 0) 0 0 0).deriv]
    simp only [mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
    norm_num
  have hp : (0.01 : ℝ) * ((2 + 0) ^ 2 * Real.sin (2 * 0 + 0) -
      (1 * (2 + 0) - (8 / 2) * Real.sin 0) * Real.cos (2 * 0 + 0)) = -0.02 := by
    simp only [mul_zero, add_zero, Real.sin_zero, Real.cos_zero]
    norm_num
  exact ⟨by norm_num, by norm_num, hη, hd, hp, by rw [hd, hp]; norm_num⟩

/-- Exact zero-mean property of `rotatoryOscVelocity` over $T = 2\pi / \omega$ ($\omega > 0$). -/
theorem periodAverage_rotatoryOscVelocity_eq_zero (ε A ζ : ℝ) {ω : ℝ} (hω : 0 < ω) (ϑₐ ϑₐ' : ℝ) :
    periodAverage (2 * Real.pi / ω) (rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ') = 0 := by
  let c₁ : ℝ := (ω + ϑₐ') ^ 2
  let c₂ : ℝ := ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ
  have hfun : rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ' =
      fun t ↦ -(ε / ω) * (c₁ * Real.cos (ω * t + ϑₐ) - c₂ * Real.sin (ω * t + ϑₐ)) :=
    funext (rotatoryOscVelocity_def ε A ζ ω ϑₐ ϑₐ')
  have h1 : IntervalIntegrable (fun t ↦ c₁ * Real.cos (ω * t + ϑₐ)) volume 0 (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun t ↦ c₂ * Real.sin (ω * t + ϑₐ)) volume 0 (2 * Real.pi / ω) :=
    (by fun_prop : Continuous _).intervalIntegrable _ _
  rw [hfun, periodAverage_smul, periodAverage_sub h1 h2, periodAverage_smul, periodAverage_smul,
    Real.cos_periodic.periodAverage_comp_mul_add_eq_phaseAverage hω rfl ϑₐ, phaseAverage_cos,
    periodAverage_sin_phase hω]
  ring

/-- Exact compact trigonometric form of `rotatoryOscVelocity` in terms of `rotatoryAmpB` and
`rotatoryPhasePhi` whenever $\omega \neq 0$ and $\omega + \vartheta_a' \neq 0$. -/
theorem rotatoryOscVelocity_eq_neg_mul_amp_cos (ε A ζ : ℝ) {ω ϑₐ ϑₐ' : ℝ} (hω : ω ≠ 0)
    (hvel : ω + ϑₐ' ≠ 0) (t : ℝ) :
    rotatoryOscVelocity ε A ζ ω ϑₐ ϑₐ' t =
      -ε * rotatoryAmpB A ζ ω ϑₐ ϑₐ' * Real.cos (ω * t + rotatoryPhasePhi A ζ ω ϑₐ ϑₐ') := by
  let c : ℝ := (ω + ϑₐ') ^ 2
  let s : ℝ := ζ * (ω + ϑₐ') - (A / 2) * Real.sin ϑₐ
  have hc : 0 < c := sq_pos_of_ne_zero hvel
  have hsqrt : Real.sqrt (c ^ 2 + s ^ 2) = c * Real.sqrt (1 + (s / c) ^ 2) := by
    rw [show c ^ 2 + s ^ 2 = c ^ 2 * (1 + (s / c) ^ 2) by field_simp [hc.ne'],
      Real.sqrt_mul (sq_nonneg c), Real.sqrt_sq hc.le]
  have hden : Real.sqrt (1 + (s / c) ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hRcos : Real.sqrt (c ^ 2 + s ^ 2) * Real.cos (Real.arctan (s / c)) = c := by
    rw [hsqrt, Real.cos_arctan]; field_simp [hden]
  have hRsin : Real.sqrt (c ^ 2 + s ^ 2) * Real.sin (Real.arctan (s / c)) = s := by
    rw [hsqrt, Real.sin_arctan]; field_simp [hc.ne', hden]
  have hcos : Real.cos (ω * t + (ϑₐ + Real.arctan (s / c))) =
      Real.cos (ω * t + ϑₐ) * Real.cos (Real.arctan (s / c)) -
        Real.sin (ω * t + ϑₐ) * Real.sin (Real.arctan (s / c)) := by
    rw [← add_assoc, Real.cos_add]
  rw [rotatoryOscVelocity_def, rotatoryAmpB_def, rotatoryPhasePhi_def]
  change -(ε / ω) * (c * Real.cos (ω * t + ϑₐ) - s * Real.sin (ω * t + ϑₐ)) =
    -ε * ((1 / ω) * Real.sqrt ((ω + ϑₐ') ^ 4 + s ^ 2)) *
      Real.cos (ω * t + (ϑₐ + Real.arctan (s / c)))
  rw [hcos, show (ω + ϑₐ') ^ 4 = c ^ 2 by dsimp [c]; ring]
  calc -(ε / ω) * (c * Real.cos (ω * t + ϑₐ) - s * Real.sin (ω * t + ϑₐ))
      = -(ε / ω) * ((Real.sqrt (c ^ 2 + s ^ 2) * Real.cos (Real.arctan (s / c))) *
            Real.cos (ω * t + ϑₐ) -
          (Real.sqrt (c ^ 2 + s ^ 2) * Real.sin (Real.arctan (s / c))) *
            Real.sin (ω * t + ϑₐ)) := by rw [hRcos, hRsin]
    _ = -ε * ((1 / ω) * Real.sqrt (c ^ 2 + s ^ 2)) *
          (Real.cos (ω * t + ϑₐ) * Real.cos (Real.arctan (s / c)) -
            Real.sin (ω * t + ϑₐ) * Real.sin (Real.arctan (s / c))) := by
        field_simp [hω]

/-- Initial-condition compatibility: $D_0 + \tilde{u}(0) = 0$ holds iff
$D_0 = \varepsilon B(\vartheta_0, \vartheta_0')\cos\phi_a(\vartheta_0, \vartheta_0')$. -/
theorem rotatoryInitDrift_iff (ε A ζ : ℝ) {ω ϑ₀ ϑ₀' : ℝ} (hω : ω ≠ 0) (hvel : ω + ϑ₀' ≠ 0)
    (D₀ : ℝ) :
    D₀ + rotatoryOscVelocity ε A ζ ω ϑ₀ ϑ₀' 0 = 0 ↔
      D₀ = ε * rotatoryAmpB A ζ ω ϑ₀ ϑ₀' * Real.cos (rotatoryPhasePhi A ζ ω ϑ₀ ϑ₀') := by
  rw [rotatoryOscVelocity_eq_neg_mul_amp_cos ε A ζ hω hvel 0, mul_zero, zero_add]
  constructor <;> intro h <;> linarith

/-- Stationary oscillation amplitude: at any equilibrium $\vartheta_{ss}$ with
$\zeta\omega - \frac{A}{2}\sin\vartheta_{ss} = 0$, $\vartheta_a' = 0$, and $\omega > 0$,
$B(\vartheta_{ss}, 0) = \omega$. -/
theorem rotatoryAmpB_stationary {A ζ ω ϑss : ℝ} (hω : 0 < ω)
    (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0) :
    rotatoryAmpB A ζ ω ϑss 0 = ω := by
  rw [rotatoryAmpB_def, add_zero, hss, zero_pow two_ne_zero, add_zero,
    show ω ^ 4 = (ω ^ 2) ^ 2 by ring, Real.sqrt_sq (sq_nonneg ω)]
  field_simp [hω.ne']

/-- Stationary phase angle at any equilibrium $\vartheta_{ss}$ with
$\zeta\omega - \frac{A}{2}\sin\vartheta_{ss} = 0$ and $\vartheta_a' = 0$:
$\phi_a(\vartheta_{ss}, 0) = \vartheta_{ss}$. -/
theorem rotatoryPhasePhi_stationary {A ζ ω ϑss : ℝ}
    (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0) :
    rotatoryPhasePhi A ζ ω ϑss 0 = ϑss := by
  rw [rotatoryPhasePhi_def, add_zero, hss, zero_div, Real.arctan_zero, add_zero]

/-- Sign-flip symmetry of the period-averaged asymmetric damping integral under $B \mapsto -B$
for $\omega > 0$. -/
theorem periodAverage_asymDampSignal_neg_amp (μ₁ μ₂ ε B D : ℝ) {ω : ℝ} (hω : 0 < ω) (φₐ : ℝ) :
    periodAverage (2 * Real.pi / ω)
        (fun t ↦ asymDampSignal μ₁ μ₂ (ε * (-B)) D (ω * t + φₐ)) =
      periodAverage (2 * Real.pi / ω)
        (fun t ↦ asymDampSignal μ₁ μ₂ (ε * B) D (ω * t + φₐ)) := by
  rw [(periodic_asymDampSignal μ₁ μ₂ (ε * (-B)) D).periodAverage_comp_mul_add_eq_phaseAverage
      hω rfl φₐ,
    (periodic_asymDampSignal μ₁ μ₂ (ε * B) D).periodAverage_comp_mul_add_eq_phaseAverage
      hω rfl φₐ]
  have hshift : asymDampSignal μ₁ μ₂ (ε * (-B)) D =
      fun ψ ↦ asymDampSignal μ₁ μ₂ (ε * B) D (ψ + Real.pi) := funext fun ψ ↦ by
    simp only [asymDampSignal_def, Real.cos_add_pi]; ring_nf
  rw [hshift, (periodic_asymDampSignal μ₁ μ₂ (ε * B) D).phaseAverage_add_right Real.pi]

/-- Exact period-average identity for the averaged asymmetric damping force across all
$D \in \mathbb{R}$, matching $-\varepsilon d_{0,\mathrm{ext}}(\mu_1, \mu_2, \varepsilon B, D)$. -/
theorem periodAverage_rotatoryDamping_eq_neg_mul_driftFourierD0Ext (μ₁ μ₂ : ℝ)
    {ω ε B : ℝ} (hω : 0 < ω) (hε : 0 < ε) (hB : 0 < B) (D φₐ : ℝ) :
    -ε * periodAverage (2 * Real.pi / ω)
        (fun t ↦ asymDampSignal μ₁ μ₂ (ε * B) D (ω * t + φₐ)) =
      -ε * driftFourierD0Ext μ₁ μ₂ (ε * B) D := by
  rw [(periodic_asymDampSignal μ₁ μ₂ (ε * B) D).periodAverage_comp_mul_add_eq_phaseAverage
      hω rfl φₐ,
    phaseAverage_asymDampSignal_eq_driftFourierD0Ext μ₁ μ₂ (mul_pos hε hB) D]

/-- Steady-state capsule drift velocity $D_{ss}(\mu_1, \mu_2, \varepsilon, \omega) =
D^*(\varepsilon\omega)$ in the sustained (1:1) rotatory resonance regime. -/
noncomputable def rotatorySteadyVelocity (μ₁ μ₂ ε ω : ℝ) : ℝ :=
  steadyDriftVelocity μ₁ μ₂ (ε * ω)

theorem rotatorySteadyVelocity_def (μ₁ μ₂ ε ω : ℝ) :
    rotatorySteadyVelocity μ₁ μ₂ ε ω = steadyDriftVelocity μ₁ μ₂ (ε * ω) := by rfl

/-- For $\mu_1, \mu_2, \varepsilon, \omega > 0$, `rotatorySteadyVelocity` lies strictly inside
$(-\varepsilon\omega, \varepsilon\omega)$. -/
theorem rotatorySteadyVelocity_mem_Ioo {μ₁ μ₂ ε ω : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hε : 0 < ε) (hω : 0 < ω) :
    rotatorySteadyVelocity μ₁ μ₂ ε ω ∈ Set.Ioo (-(ε * ω)) (ε * ω) := by
  rw [rotatorySteadyVelocity_def]
  exact steadyDriftVelocity_mem_Ioo hμ₁ hμ₂ (mul_pos hε hω)

/-- At any stationary phase $\vartheta_{ss}$ with
$\zeta\omega - \frac{A}{2}\sin\vartheta_{ss} = 0$, `rotatorySteadyVelocity` is a zero of
`rotatoryDriftRHS` with amplitude $B(\vartheta_{ss}, 0) = \omega$. -/
theorem rotatoryDriftRHS_rotatorySteadyVelocity_eq_zero {μ₁ μ₂ ε A ζ ω ϑss : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hω : 0 < ω)
    (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0) :
    rotatoryDriftRHS ε μ₁ μ₂ (rotatoryAmpB A ζ ω ϑss 0) (rotatorySteadyVelocity μ₁ μ₂ ε ω) = 0 := by
  rw [rotatoryAmpB_stationary hω hss, rotatorySteadyVelocity_def]
  exact rotatoryDriftRHS_steadyDriftVelocity_eq_zero hμ₁ hμ₂ hε hω

/-- Existence and uniqueness on $[-\varepsilon\omega, \varepsilon\omega]$ of the steady capsule
drift velocity solving `rotatoryDriftRHS = 0` at a stationary phase $\vartheta_{ss}$. -/
theorem existsUnique_rotatoryDriftRHS_eq_zero_stationary {μ₁ μ₂ ε A ζ ω ϑss : ℝ}
    (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hω : 0 < ω)
    (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0) :
    ∃! D ∈ Set.Icc (-(ε * ω)) (ε * ω),
      rotatoryDriftRHS ε μ₁ μ₂ (rotatoryAmpB A ζ ω ϑss 0) D = 0 ∧
        D = rotatorySteadyVelocity μ₁ μ₂ ε ω := by
  have hmem := rotatorySteadyVelocity_mem_Ioo hμ₁ hμ₂ hε hω
  refine ⟨rotatorySteadyVelocity μ₁ μ₂ ε ω, ⟨⟨hmem.1.le, hmem.2.le⟩,
    rotatoryDriftRHS_rotatorySteadyVelocity_eq_zero hμ₁ hμ₂ hε hω hss, rfl⟩,
    fun D ⟨hD_mem, hD_eq, _⟩ ↦ ?_⟩
  rw [rotatoryAmpB_stationary hω hss, rotatoryDriftRHS_eq_neg_mul_driftFourierD0] at hD_eq
  rw [rotatorySteadyVelocity_def]
  exact steadyDriftVelocity_eq_of_driftFourierD0_eq_zero hμ₁ hμ₂ (mul_pos hε hω) hD_mem
    ((mul_eq_zero.mp hD_eq).resolve_left (neg_ne_zero.mpr hε.ne'))

/-- Forward steady capsule locomotion ($D_{ss} > 0$) occurs iff $\mu_1 < \mu_2$. -/
theorem rotatorySteadyVelocity_pos_iff {μ₁ μ₂ ε ω : ℝ} (hμ₁ : 0 < μ₁) (hμ₂ : 0 < μ₂)
    (hε : 0 < ε) (hω : 0 < ω) :
    0 < rotatorySteadyVelocity μ₁ μ₂ ε ω ↔ μ₁ < μ₂ := by
  rw [rotatorySteadyVelocity_def]; exact steadyDriftVelocity_pos_iff hμ₁ hμ₂ (mul_pos hε hω)

/-- For $0 < \mu_1 < \mu_2$ and $\varepsilon > 0$, `rotatorySteadyVelocity` is strictly increasing
in $\omega \ge 0$. -/
theorem rotatorySteadyVelocity_strictMono_omega {μ₁ μ₂ ε : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hε : 0 < ε) :
    StrictMonoOn (fun ω ↦ rotatorySteadyVelocity μ₁ μ₂ ε ω) (Set.Ici 0) := fun ω₁ hω₁ ω₂ _ hlt ↦ by
  dsimp only; rw [rotatorySteadyVelocity_def, rotatorySteadyVelocity_def]
  exact steadyDriftVelocity_strictMono_amplitude hμ₁ hμ
    (mul_nonneg hε.le hω₁) (mul_nonneg hε.le (hω₁.trans hlt.le)) (mul_lt_mul_of_pos_left hlt hε)

/-- For $0 < \mu_1 < \mu_2$ and $\omega > 0$, `rotatorySteadyVelocity` is strictly increasing in
$\varepsilon \ge 0$. -/
theorem rotatorySteadyVelocity_strictMono_eps {μ₁ μ₂ ω : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hω : 0 < ω) :
    StrictMonoOn (fun ε ↦ rotatorySteadyVelocity μ₁ μ₂ ε ω) (Set.Ici 0) := fun ε₁ hε₁ ε₂ _ hlt ↦ by
  dsimp only; rw [rotatorySteadyVelocity_def, rotatorySteadyVelocity_def]
  exact steadyDriftVelocity_strictMono_amplitude hμ₁ hμ
    (mul_nonneg hε₁ hω.le) (mul_nonneg (hε₁.trans hlt.le) hω.le) (mul_lt_mul_of_pos_right hlt hω)

/-- Along the bifurcation curve $\omega = A / (2\zeta\eta)$ ($A, \zeta > 0$) with
$0 < \mu_1 < \mu_2$ and $\varepsilon > 0$, the steady drift velocity is strictly decreasing in
$\eta \in (1, \infty)$. -/
theorem rotatorySteadyVelocity_strictAnti_eta {μ₁ μ₂ ε A ζ : ℝ} (hμ₁ : 0 < μ₁) (hμ : μ₁ < μ₂)
    (hε : 0 < ε) (hA : 0 < A) (hζ : 0 < ζ) :
    StrictAntiOn (fun η ↦ rotatorySteadyVelocity μ₁ μ₂ ε (A / (2 * ζ * η))) (Set.Ioi 1) := by
  intro η₁ hη₁ η₂ hη₂ hlt
  have h1 : (0 : ℝ) < η₁ := zero_lt_one.trans hη₁
  have h2 : (0 : ℝ) < η₂ := zero_lt_one.trans hη₂
  have hω_lt : A / (2 * ζ * η₂) < A / (2 * ζ * η₁) :=
    div_lt_div_of_pos_left hA (by positivity) (mul_lt_mul_of_pos_left hlt (by positivity))
  exact rotatorySteadyVelocity_strictMono_omega hμ₁ hμ hε
    (div_nonneg hA.le (by positivity)) (div_nonneg hA.le (by positivity)) hω_lt

private lemma averagedODE_to_driftFourierD0Ext {μ₁ μ₂ ε A ζ ω ϑss : ℝ}
    (hε : 0 < ε) (hω : 0 < ω) (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0) (φₐ : ℝ)
    {D : ℝ → ℝ} (hD : ∀ t ≥ 0, HasDerivAt D (-ε * periodAverage (2 * Real.pi / ω)
      (fun s ↦ asymDampSignal μ₁ μ₂ (ε * rotatoryAmpB A ζ ω ϑss 0) (D t) (ω * s + φₐ))) t) :
    ∀ t ≥ 0, HasDerivAt D (-ε * driftFourierD0Ext μ₁ μ₂ (ε * ω) (D t)) t := fun t ht ↦ by
  have hd := hD t ht
  rwa [rotatoryAmpB_stationary hω hss,
    periodAverage_rotatoryDamping_eq_neg_mul_driftFourierD0Ext μ₁ μ₂ hω hε hω (D t) φₐ] at hd

/-- Global exponential bound for the averaged capsule drift ODE evaluated at a stationary phase
$\vartheta_{ss}$ with $B(\vartheta_{ss}, 0) = \omega$. -/
theorem abs_sub_rotatorySteadyVelocity_le_exp {μ₁ μ₂ ε A ζ ω ϑss : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hω : 0 < ω) (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0)
    (φₐ : ℝ) {D : ℝ → ℝ}
    (hD : ∀ t ≥ 0, HasDerivAt D (-ε * periodAverage (2 * Real.pi / ω)
      (fun s ↦ asymDampSignal μ₁ μ₂ (ε * rotatoryAmpB A ζ ω ϑss 0) (D t) (ω * s + φₐ))) t)
    {t : ℝ} (ht : 0 ≤ t) :
    |D t - rotatorySteadyVelocity μ₁ μ₂ ε ω| ≤
      |D 0 - rotatorySteadyVelocity μ₁ μ₂ ε ω| * Real.exp (-(ε * min μ₁ μ₂) * t) := by
  rw [rotatorySteadyVelocity_def]
  exact abs_sub_steadyDriftVelocity_le_exp_of_rotatoryDriftODE hμ₁ hμ₂ hε hω
    (averagedODE_to_driftFourierD0Ext hε hω hss φₐ hD) ht

/-- Global convergence $D_a(t) \to D_{ss}(\mu_1, \mu_2, \varepsilon, \omega)$ for every solution
of the averaged capsule drift ODE at a stationary phase $\vartheta_{ss}$. -/
theorem tendsto_rotatorySteadyVelocity_of_averagedODE {μ₁ μ₂ ε A ζ ω ϑss : ℝ} (hμ₁ : 0 < μ₁)
    (hμ₂ : 0 < μ₂) (hε : 0 < ε) (hω : 0 < ω) (hss : ζ * ω - (A / 2) * Real.sin ϑss = 0)
    (φₐ : ℝ) {D : ℝ → ℝ}
    (hD : ∀ t ≥ 0, HasDerivAt D (-ε * periodAverage (2 * Real.pi / ω)
      (fun s ↦ asymDampSignal μ₁ μ₂ (ε * rotatoryAmpB A ζ ω ϑss 0) (D t) (ω * s + φₐ))) t) :
    Tendsto D atTop (nhds (rotatorySteadyVelocity μ₁ μ₂ ε ω)) := by
  rw [rotatorySteadyVelocity_def]
  exact tendsto_steadyDriftVelocity_of_rotatoryDriftODE hμ₁ hμ₂ hε hω
    (averagedODE_to_driftFourierD0Ext hε hω hss φₐ hD)

end VelocityDecompositionAndDrift

/-! ### 5. Concrete Intended-Domain Benchmark Witness -/

section BenchmarkWitness

/-- Identification between `rotatoryPendulum.toNondim` and the rotatory benchmark configuration
`rotatoryNondimPendulum 0.01 2 8 1 1 2`. -/
theorem rotatoryBenchmark_pendulum_bridge :
    rotatoryPendulum.toNondim = rotatoryNondimPendulum 0.01 2 8 1 1 2 := by
  rw [rotatory_toNondim, rotatoryNondimPendulum_def]; ext <;> norm_num

/-- Intended-domain witness at the rotatory benchmark parameters
($A = 8, \zeta = 1, \omega = 2, \vartheta_{ss} = 5\pi/6$, where $\eta = 2 > 1$): the positive
square-root amplitude formula evaluates to $B(5\pi/6, 0) = 2 = +\omega$ and not $-2 = -\omega$. -/
theorem rotatoryAmpB_stationary_ne_neg_witness :
    1 < rotatoryEta 8 1 2 ∧
      (1 * 2 - (8 / 2 : ℝ) * Real.sin (5 * Real.pi / 6) = 0) ∧
      rotatoryAmpB 8 1 2 (5 * Real.pi / 6) 0 = 2 ∧
      rotatoryAmpB 8 1 2 (5 * Real.pi / 6) 0 ≠ -2 := by
  have hη : 1 < rotatoryEta 8 1 2 := by rw [rotatoryEta_def]; norm_num
  have hsin : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hss : (1 * 2 - (8 / 2 : ℝ) * Real.sin (5 * Real.pi / 6)) = 0 := by rw [hsin]; norm_num
  have hB : rotatoryAmpB 8 1 2 (5 * Real.pi / 6) 0 = 2 :=
    rotatoryAmpB_stationary (by norm_num) hss
  exact ⟨hη, hss, hB, by rw [hB]; norm_num⟩

/-- At the rotatory benchmark parameters ($\varepsilon = 0.01, \mu_1 = 1, \mu_2 = 2, \omega = 2$),
the exact period-averaged damping force vanishes at `rotatorySteadyVelocity 1 2 0.01 2` for both
$B = +2$ and $B = -2$ (clockwise vs counterclockwise rotation symmetry), whereas formally
substituting $B = -2 < 0$ into `rotatoryDriftRHS` gives a nonzero negative value. -/
theorem rotatoryClockwise_periodAverage_eq_and_eq62a_mismatch (φₐ : ℝ) :
    let Dss := rotatorySteadyVelocity 1 2 0.01 2;
    -0.01 * periodAverage (2 * Real.pi / 2)
        (fun t ↦ asymDampSignal 1 2 (0.01 * 2) Dss (2 * t + φₐ)) = 0 ∧
      -0.01 * periodAverage (2 * Real.pi / 2)
        (fun t ↦ asymDampSignal 1 2 (0.01 * (-2)) Dss (2 * t + φₐ)) = 0 ∧
      rotatoryDriftRHS 0.01 1 2 2 Dss = 0 ∧
      rotatoryDriftRHS 0.01 1 2 (-2) Dss ≠ 0 := by
  intro Dss
  have hmem := rotatorySteadyVelocity_mem_Ioo (μ₁ := 1) (μ₂ := 2) (ε := 0.01) (ω := 2)
    (by norm_num) (by norm_num) (by norm_num) (by norm_num)
  have hpos : 0 < Dss :=
    (rotatorySteadyVelocity_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num)
  have hrhs_pos : rotatoryDriftRHS 0.01 1 2 2 Dss = 0 := by
    dsimp only [Dss]; rw [rotatorySteadyVelocity_def]
    exact rotatoryDriftRHS_steadyDriftVelocity_eq_zero (by norm_num) (by norm_num)
      (by norm_num) (by norm_num)
  have hp_pos : -0.01 * periodAverage (2 * Real.pi / 2)
      (fun t ↦ asymDampSignal 1 2 (0.01 * 2) Dss (2 * t + φₐ)) = 0 := by
    rw [periodAverage_rotatoryDamping_eq_rotatoryDriftRHS 1 2 (by norm_num) (by norm_num)
      (by norm_num) (abs_le.mpr ⟨hmem.1.le, hmem.2.le⟩) φₐ, hrhs_pos]
  have hp_neg : -0.01 * periodAverage (2 * Real.pi / 2)
      (fun t ↦ asymDampSignal 1 2 (0.01 * (-2)) Dss (2 * t + φₐ)) = 0 := by
    rw [periodAverage_asymDampSignal_neg_amp 1 2 0.01 2 Dss (by norm_num) φₐ, hp_pos]
  have hdiff : rotatoryDriftRHS 0.01 1 2 (-2) Dss - rotatoryDriftRHS 0.01 1 2 2 Dss =
      -(0.02 / Real.pi) * Dss * Real.arcsin (Dss / 0.02) := by
    rw [rotatoryDriftRHS_def, rotatoryDriftRHS_def,
      show Dss / (0.01 * (-2 : ℝ)) = -(Dss / 0.02) by ring, Real.arcsin_neg,
      show (0.01 * (-2 : ℝ)) ^ 2 = (0.01 * (2 : ℝ)) ^ 2 by ring,
      show Dss / (0.01 * (2 : ℝ)) = Dss / 0.02 by ring]
    ring
  have harcsin_pos : 0 < Real.arcsin (Dss / 0.02) :=
    Real.arcsin_pos.mpr (div_pos hpos (by norm_num))
  have hneg_rhs : rotatoryDriftRHS 0.01 1 2 (-2) Dss < 0 := by
    rw [hrhs_pos, sub_zero] at hdiff
    rw [hdiff]
    have hfac : 0 < (0.02 / Real.pi) * Dss * Real.arcsin (Dss / 0.02) :=
      mul_pos (mul_pos (div_pos (by norm_num) Real.pi_pos) hpos) harcsin_pos
    linarith
  exact ⟨hp_pos, hp_neg, hrhs_pos, hneg_rhs.ne⟩

/-- Benchmark verification at $A = 8, \zeta = 1, \omega = 2, \varepsilon = 0.01, \mu_1 = 1,
\mu_2 = 2$: $\eta = 2 > 1$, the odd equilibrium $5\pi/6$ is a local minimum and stable focus,
the even equilibrium $\pi/6$ is a local maximum and unstable saddle, $B(5\pi/6, 0) = 2$, and the
steady forward capsule velocity exceeds $0.002$. -/
theorem rotatoryBenchmark_witness :
    rotatoryEta 8 1 2 = 2 ∧ 1 < rotatoryEta 8 1 2 ∧
    rotatoryOddPhase 8 1 2 0 = 5 * Real.pi / 6 ∧
    (1 * 2 - (8 / 2 : ℝ) * Real.sin (5 * Real.pi / 6) = 0) ∧
    IsLocalMin (rotatoryPotential 8 1 2) (5 * Real.pi / 6) ∧
    Matrix.det (rotatoryPhaseJacobian 8 1 (5 * Real.pi / 6)) = 2 * Real.sqrt 3 ∧
    Matrix.trace (rotatoryPhaseJacobian 8 1 (5 * Real.pi / 6)) = -1 ∧
    (1 : ℝ) ^ 2 < 4 * (2 * Real.sqrt 3) ∧
    rotatoryEvenPhase 8 1 2 0 = Real.pi / 6 ∧
    (1 * 2 - (8 / 2 : ℝ) * Real.sin (Real.pi / 6) = 0) ∧
    IsLocalMax (rotatoryPotential 8 1 2) (Real.pi / 6) ∧
    Matrix.det (rotatoryPhaseJacobian 8 1 (Real.pi / 6)) = -(2 * Real.sqrt 3) ∧
    Matrix.det (rotatoryPhaseJacobian 8 1 (Real.pi / 6)) < 0 ∧
    rotatoryAmpB 8 1 2 (5 * Real.pi / 6) 0 = 2 ∧
    rotatoryPhasePhi 8 1 2 (5 * Real.pi / 6) 0 = 5 * Real.pi / 6 ∧
    0 < rotatorySteadyVelocity 1 2 0.01 2 ∧
    (0.002 : ℝ) < rotatorySteadyVelocity 1 2 0.01 2 := by
  have heta : rotatoryEta 8 1 2 = 2 := by rw [rotatoryEta_def]; norm_num
  have hη : 1 < rotatoryEta 8 1 2 := by rw [heta]; norm_num
  have harcsin : Real.arcsin ((2 * 1 * 2 : ℝ) / 8) = Real.pi / 6 := by
    rw [show (2 * 1 * 2 : ℝ) / 8 = 1 / 2 by norm_num, ← Real.sin_pi_div_six]
    exact Real.arcsin_sin (by linarith [Real.pi_pos]) (by linarith [Real.pi_pos])
  have hodd0 : rotatoryOddPhase 8 1 2 0 = 5 * Real.pi / 6 := by
    rw [rotatoryOddPhase_def, harcsin]; norm_num; ring
  have heven0 : rotatoryEvenPhase 8 1 2 0 = Real.pi / 6 := by
    rw [rotatoryEvenPhase_def, harcsin]; norm_num
  have hsin_odd : Real.sin (5 * Real.pi / 6) = 1 / 2 := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos_odd : Real.cos (5 * Real.pi / 6) = -(Real.sqrt 3 / 2) := by
    rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring, Real.cos_pi_sub, Real.cos_pi_div_six]
  have hss_odd : (1 * 2 - (8 / 2 : ℝ) * Real.sin (5 * Real.pi / 6)) = 0 := by
    rw [hsin_odd]; norm_num
  have hss_even : (1 * 2 - (8 / 2 : ℝ) * Real.sin (Real.pi / 6)) = 0 := by
    rw [Real.sin_pi_div_six]; norm_num
  have hmin := (isLocalMin_rotatoryPotential_oddPhase (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) hη 0).2.1
  rw [hodd0] at hmin
  have hmax := (isLocalMax_rotatoryPotential_evenPhase (by norm_num : (0 : ℝ) < 8)
    (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2) hη 0).2.1
  rw [heven0] at hmax
  have hdet_odd : Matrix.det (rotatoryPhaseJacobian 8 1 (5 * Real.pi / 6)) = 2 * Real.sqrt 3 := by
    rw [det_rotatoryPhaseJacobian, hcos_odd]; ring
  have hdet_even : Matrix.det (rotatoryPhaseJacobian 8 1 (Real.pi / 6)) = -(2 * Real.sqrt 3) := by
    rw [det_rotatoryPhaseJacobian, Real.cos_pi_div_six]; ring
  have hsqrt_gt : (1 : ℝ) < Real.sqrt 3 := by
    rw [← Real.sqrt_one]; exact Real.sqrt_lt_sqrt zero_le_one (by norm_num)
  refine ⟨heta, hη, hodd0, hss_odd, hmin, hdet_odd, trace_rotatoryPhaseJacobian 8 1 _,
    by linarith, heven0, hss_even, hmax, hdet_even, by rw [hdet_even]; linarith,
    rotatoryAmpB_stationary (by norm_num) hss_odd, rotatoryPhasePhi_stationary hss_odd,
    (rotatorySteadyVelocity_pos_iff (by norm_num) (by norm_num) (by norm_num) (by norm_num)).mpr
      (by norm_num), ?_⟩
  rw [rotatorySteadyVelocity_def, steadyDriftVelocity_def]
  linarith [unitDriftRatio_one_two_mem_Ioo.2.2]

end BenchmarkWitness

end Papers.arxiv_2602_16277

end
