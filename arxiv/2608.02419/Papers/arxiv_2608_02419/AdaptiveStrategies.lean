module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Tanay Kumar Karmakar, Durga Charan Dalal,
   "Generalised projective integration scheme in equation-free multiscale modelling",
   arXiv:2608.02419, https://arxiv.org/abs/2608.02419. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2608_02419.Scheme

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Adaptive Relaxation-Time and Non-Uniform Micro-Step Strategies

Formalization of Sections 4 and 5 of `GPI_Scheme.tex`:
- Section 4: exact damping ODE solution, relaxation-stability
  inequality, and Case I (time-independent) / Case II (time-dependent and monotone)
  relaxation-time lower bounds.
- Section 5: Forward Euler step stability equivalence and the
  adaptive non-uniform micro time-stepping recurrence.

## Main declarations

  - `dampingExactSol`, `hasDerivAt_dampingExactSol`, `eq_dampingExactSol_of_deriv_eq`,
    `dampingExactSol_shift`, `relaxAmpFactor`, `relaxStability`, `const_relaxStability_iff`,
    `const_relaxStability_of_le`, `exp_neg_integral_le_of_min`, `relax_necessary_of_min`,
    `relax_necessary_of_min_eval`, `relaxStability_of_min_le`, `relaxStability_of_monotoneOn`,
    `relax_increasing_bound_insufficient`: relaxation-time estimates, counterexample, and repair.
  - `forwardEuler_step_stability_iff`, `adaptiveMicroTimes`, `adaptiveMicroSteps`,
    `adaptiveMicroSteps_bounds`, `adaptiveMicroSteps_euler_stable`,
    `strictMono_adaptiveMicroTimes`, `antitone_adaptiveMicroSteps`: adaptive non-uniform micro
    time-stepping recurrence and stability properties.

## Source correspondence

- `GPI_Scheme.tex`:
  - `\label{eqn:Test_Eqn_Max_Eigen}`--`\label{eqn:Relaxation_Bound_Macro_Increasing_Stiffness}`,
  - `\label{eqn:Variable_Inner_Steps_Formula}`.

## Formalization Notes

- In `\label{sec:Relaxation_Time}`, `\eqref{eqn:Relaxation_Bound_Stiffness_General}` and
  `\eqref{eqn:Relaxation_Bound_Increasing_Stiffness}` state
  `τ ≥ log(dT * lam_min) / lam_min` (with `lam_min = lam T` when `lam` increases), which is a
  necessary consequence of `lam (T + τ) * dT_bar * exp(-lam_min * τ) ≤ 1` but is not sufficient
  for `\eqref{eqn:Relax_stability_Inequality}` evaluated at `t̄ = T + τ`:
  `relax_increasing_bound_insufficient` constructs an explicit increasing continuous rate
  `lam t = 1/100 + t` saturating `\eqref{eqn:Relaxation_Bound_Increasing_Stiffness}` for which
  `relaxStability (dT - τ) lam 0 τ` fails, while `relaxStability_of_min_le` and
  `relaxStability_of_monotoneOn` prove the repaired sufficient bound using `lam (T + τ)` in the
  logarithmic threshold.
-/

@[expose] public section

namespace Papers.arxiv_2608_02419

/-! ### Adaptive Micro-Burst Relaxation-Time Bounds -/

section RelaxationTime

/-- Exact solution `u₀ * exp (-∫_{t₀}^t λ(s) ds)` of `u'(t) = -λ(t) u(t)` from `u(t₀) = u₀`. -/
noncomputable def dampingExactSol (lam : ℝ → ℝ) (t₀ u₀ t : ℝ) : ℝ :=
  u₀ * Real.exp (-∫ s in t₀..t, lam s)

lemma dampingExactSol_def (lam : ℝ → ℝ) (t₀ u₀ t : ℝ) :
    dampingExactSol lam t₀ u₀ t = u₀ * Real.exp (-∫ s in t₀..t, lam s) := rfl

@[simp, grind =] lemma dampingExactSol_apply (lam : ℝ → ℝ) (t₀ u₀ t : ℝ) :
    dampingExactSol lam t₀ u₀ t = u₀ * Real.exp (-∫ s in t₀..t, lam s) := rfl

@[grind =] lemma dampingExactSol_self (lam : ℝ → ℝ) (t₀ u₀ : ℝ) :
    dampingExactSol lam t₀ u₀ t₀ = u₀ := by
  simp [dampingExactSol_apply]

/-- For continuous `lam : ℝ → ℝ`, `dampingExactSol lam t₀ u₀` satisfies `u'(t) = -lam(t) u(t)`. -/
theorem hasDerivAt_dampingExactSol {lam : ℝ → ℝ} (hlam : Continuous lam) (t₀ u₀ t : ℝ) :
    HasDerivAt (dampingExactSol lam t₀ u₀) (-(lam t) * dampingExactSol lam t₀ u₀ t) t := by
  have hint : HasDerivAt (fun τ ↦ ∫ s in t₀..τ, lam s) (lam t) t :=
    intervalIntegral.integral_hasDerivAt_right
      (hlam.intervalIntegrable t₀ t) (hlam.stronglyMeasurableAtFilter _ _) hlam.continuousAt
  refine (hint.neg.exp.const_mul u₀).congr_deriv ?_
  rw [dampingExactSol_apply]
  dsimp only [Pi.neg_apply]
  ring

/-- Any differentiable solution of `u'(t) = -lam(t) u(t)` with continuous `lam` equals
`dampingExactSol lam t₀ (u t₀)`. -/
theorem eq_dampingExactSol_of_deriv_eq {lam u : ℝ → ℝ} (hlam : Continuous lam)
    (hu : Differentiable ℝ u) (hode : ∀ t : ℝ, deriv u t = -(lam t) * u t) (t₀ t : ℝ) :
    u t = dampingExactSol lam t₀ (u t₀) t := by
  let w : ℝ → ℝ := fun τ ↦ u τ * Real.exp (∫ s in t₀..τ, lam s)
  have hw : ∀ τ : ℝ, HasDerivAt w 0 τ := by
    intro τ
    have hint : HasDerivAt (fun r ↦ ∫ s in t₀..r, lam s) (lam τ) τ :=
      intervalIntegral.integral_hasDerivAt_right
        (hlam.intervalIntegrable t₀ τ) (hlam.stronglyMeasurableAtFilter _ _) hlam.continuousAt
    have hmul := (hu τ).hasDerivAt.mul hint.exp
    refine hmul.congr_deriv ?_
    rw [hode τ]
    ring
  have hconst : w t = w t₀ :=
    is_const_of_deriv_eq_zero (fun τ ↦ (hw τ).differentiableAt) (fun τ ↦ (hw τ).deriv) t t₀
  simp only [w, intervalIntegral.integral_same, Real.exp_zero, mul_one] at hconst
  calc
    u t = (u t * Real.exp (∫ s in t₀..t, lam s)) * Real.exp (-∫ s in t₀..t, lam s) := by
      rw [mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
    _ = dampingExactSol lam t₀ (u t₀) t := by rw [hconst, dampingExactSol_apply]

/-- Transition identity for a solution of `u'(t) = -lam(t) u(t)` over `[t, t + τ]`. -/
theorem dampingExactSol_shift {lam u : ℝ → ℝ} (hlam : Continuous lam)
    (hu : Differentiable ℝ u) (hode : ∀ s : ℝ, deriv u s = -(lam s) * u s) (t τ : ℝ) :
    u (t + τ) = Real.exp (-∫ s in t..t + τ, lam s) * u t := by
  rw [eq_dampingExactSol_of_deriv_eq hlam hu hode t (t + τ), dampingExactSol_apply, mul_comm]

/-- Mesoscopic fast-mode amplification factor `(1 - lam(t₀ + τ) * dT_bar) * exp(-∫ lam)`. -/
noncomputable def relaxAmpFactor (lam : ℝ → ℝ) (t₀ τ dT_bar : ℝ) : ℝ :=
  (1 - lam (t₀ + τ) * dT_bar) * Real.exp (-∫ s in t₀..t₀ + τ, lam s)

lemma relaxAmpFactor_def (lam : ℝ → ℝ) (t₀ τ dT_bar : ℝ) :
    relaxAmpFactor lam t₀ τ dT_bar =
      (1 - lam (t₀ + τ) * dT_bar) * Real.exp (-∫ s in t₀..t₀ + τ, lam s) := rfl

@[simp, grind =] lemma relaxAmpFactor_apply (lam : ℝ → ℝ) (t₀ τ dT_bar : ℝ) :
    relaxAmpFactor lam t₀ τ dT_bar =
      (1 - lam (t₀ + τ) * dT_bar) * Real.exp (-∫ s in t₀..t₀ + τ, lam s) := rfl

/-- Approximated fast-mode relaxation stability inequality
`lam(t₀ + τ) * dT_bar * exp (-∫_{t₀}^{t₀ + τ} lam(s) ds) ≤ 1` evaluated at `t̄ = t₀ + τ`. -/
def relaxStability (dT_bar : ℝ) (lam : ℝ → ℝ) (t₀ τ : ℝ) : Prop :=
  lam (t₀ + τ) * dT_bar * Real.exp (-∫ s in t₀..t₀ + τ, lam s) ≤ 1

lemma relaxStability_def (dT_bar : ℝ) (lam : ℝ → ℝ) (t₀ τ : ℝ) :
    relaxStability dT_bar lam t₀ τ =
      (lam (t₀ + τ) * dT_bar * Real.exp (-∫ s in t₀..t₀ + τ, lam s) ≤ 1) := rfl

@[simp, grind =] lemma relaxStability_iff (dT_bar : ℝ) (lam : ℝ → ℝ) (t₀ τ : ℝ) :
    relaxStability dT_bar lam t₀ τ ↔
      lam (t₀ + τ) * dT_bar * Real.exp (-∫ s in t₀..t₀ + τ, lam s) ≤ 1 := Iff.rfl

/-- Algebraic equivalence for constant damping: `lam * dT_bar * exp (-lam * τ) ≤ 1` iff
`log (lam * dT_bar) / lam ≤ τ`. -/
theorem const_mul_exp_neg_le_one_iff {lam dT_bar τ : ℝ} (hlam : 0 < lam) (hdT : 0 < dT_bar) :
    lam * dT_bar * Real.exp (-lam * τ) ≤ 1 ↔ Real.log (lam * dT_bar) / lam ≤ τ := by
  have hpos : 0 < lam * dT_bar := mul_pos hlam hdT
  calc
    lam * dT_bar * Real.exp (-lam * τ) ≤ 1
      ↔ Real.exp (-lam * τ) ≤ (lam * dT_bar)⁻¹ := by
        rw [← le_div_iff₀' hpos, one_div]
    _ ↔ Real.exp (-lam * τ) ≤ Real.exp (-Real.log (lam * dT_bar)) := by
        rw [Real.exp_neg, Real.exp_log hpos]
    _ ↔ -lam * τ ≤ -Real.log (lam * dT_bar) := Real.exp_le_exp
    _ ↔ Real.log (lam * dT_bar) ≤ lam * τ := by
        rw [neg_mul, neg_le_neg_iff]
    _ ↔ Real.log (lam * dT_bar) / lam ≤ τ := (div_le_iff₀' hlam).symm

/-- Constant-spectrum stability equivalence for `relaxStability`. -/
theorem const_relaxStability_iff {lam dT_bar : ℝ} (hlam : 0 < lam) (hdT : 0 < dT_bar)
    (t₀ τ : ℝ) :
    relaxStability dT_bar (fun _ ↦ lam) t₀ τ ↔ Real.log (lam * dT_bar) / lam ≤ τ := by
  rw [relaxStability_iff, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    mul_comm τ lam, ← neg_mul, const_mul_exp_neg_le_one_iff hlam hdT]

/-- Monotonicity of the logarithmic relaxation lower bound with respect to `dT_bar ≤ dT`. -/
theorem relax_lower_bound_mono {lam dT_bar dT : ℝ} (hlam : 0 < lam) (hdT_bar : 0 < dT_bar)
    (hle : dT_bar ≤ dT) :
    Real.log (lam * dT_bar) / lam ≤ Real.log (lam * dT) / lam := by
  refine div_le_div_of_nonneg_right ?_ hlam.le
  exact Real.log_le_log (mul_pos hlam hdT_bar) (mul_le_mul_of_nonneg_left hle hlam.le)

/-- Constant-spectrum practical relaxation-time bound: for `0 < lam` and `0 < dT`, prescribing
`τ ≥ log (lam * dT) / lam` ensures `relaxStability` for any `dT_bar ≤ dT`. -/
theorem const_relaxStability_of_le {lam dT_bar dT : ℝ} (hlam : 0 < lam) (hdT : 0 < dT)
    (hle : dT_bar ≤ dT) {t₀ τ : ℝ} (hτ : Real.log (lam * dT) / lam ≤ τ) :
    relaxStability dT_bar (fun _ ↦ lam) t₀ τ := by
  rw [relaxStability_iff, intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left,
    mul_comm τ lam, ← neg_mul]
  have hprod_pos : 0 < lam * dT := mul_pos hlam hdT
  have hlog : Real.log (lam * dT) ≤ lam * τ := (div_le_iff₀' hlam).mp hτ
  have hexp : Real.exp (-lam * τ) ≤ (lam * dT)⁻¹ := by
    rw [← Real.exp_log hprod_pos, ← Real.exp_neg]
    exact Real.exp_le_exp.mpr (by linarith)
  calc
    lam * dT_bar * Real.exp (-lam * τ)
      ≤ lam * dT * Real.exp (-lam * τ) := by
        refine mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hle hlam.le) ?_
        exact (Real.exp_pos _).le
    _ ≤ lam * dT * (lam * dT)⁻¹ := mul_le_mul_of_nonneg_left hexp hprod_pos.le
    _ = 1 := mul_inv_cancel₀ hprod_pos.ne'

/-- Specialization of `const_relaxStability_of_le` to the projective remainder `dT_bar = dT - τ`
for `0 < dT` and `0 ≤ τ`. -/
theorem const_relaxStability_rem {lam dT : ℝ} (hlam : 0 < lam) (hdT : 0 < dT)
    {t₀ τ : ℝ} (hτ₀ : 0 ≤ τ) (hτ : Real.log (lam * dT) / lam ≤ τ) :
    relaxStability (dT - τ) (fun _ ↦ lam) t₀ τ :=
  const_relaxStability_of_le hlam hdT (sub_le_self dT hτ₀) hτ

/-- Time-dependent damping-factor bound: on `[T, T + τ]` (`0 ≤ τ`) where `lam` is continuous and
bounded below by `lam_min`, `exp (-∫_{T}^{T + τ} lam(s) ds) ≤ exp (-lam_min * τ)`. -/
theorem exp_neg_integral_le_of_min {lam : ℝ → ℝ} {T τ lam_min : ℝ}
    (hcont : ContinuousOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ)
    (hmin : ∀ s ∈ Set.Icc T (T + τ), lam_min ≤ lam s) :
    Real.exp (-∫ s in T..T + τ, lam s) ≤ Real.exp (-lam_min * τ) := by
  have hle : T ≤ T + τ := le_add_of_nonneg_right hτ
  have hint_const : IntervalIntegrable (fun _ ↦ lam_min) MeasureTheory.volume T (T + τ) :=
    intervalIntegrable_const
  have hint_lam : IntervalIntegrable lam MeasureTheory.volume T (T + τ) :=
    hcont.intervalIntegrable_of_Icc hle
  have hmono : ∫ s in T..T + τ, lam_min ≤ ∫ s in T..T + τ, lam s :=
    intervalIntegral.integral_mono_on hle hint_const hint_lam hmin
  rw [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left, mul_comm τ lam_min]
    at hmono
  exact Real.exp_le_exp.mpr (by linarith)

/-- Amplification-factor bound for time-dependent spectral bounds bounded below by `lam_min`. -/
theorem relaxAmpFactor_abs_le {lam : ℝ → ℝ} {T τ dT_bar lam_min : ℝ}
    (hcont : ContinuousOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ)
    (hmin : ∀ s ∈ Set.Icc T (T + τ), lam_min ≤ lam s) :
    |relaxAmpFactor lam T τ dT_bar| ≤ |1 - lam (T + τ) * dT_bar| * Real.exp (-lam_min * τ) := by
  rw [relaxAmpFactor_apply, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (exp_neg_integral_le_of_min hcont hτ hmin) (abs_nonneg _)

/-- Necessary relaxation-time bound: if `lam_bar * dT_bar * exp (-lam_min * τ) ≤ 1` with
`0 < lam_min ≤ lam_bar` and `0 < dT_bar`, then `log (dT_bar * lam_min) / lam_min ≤ τ`. -/
theorem relax_necessary_of_min (lam_bar : ℝ) {lam_min dT_bar τ : ℝ} (hmin : 0 < lam_min)
    (hle : lam_min ≤ lam_bar) (hdT : 0 < dT_bar)
    (hstab : lam_bar * dT_bar * Real.exp (-lam_min * τ) ≤ 1) :
    Real.log (dT_bar * lam_min) / lam_min ≤ τ := by
  have hmin_stab : lam_min * dT_bar * Real.exp (-lam_min * τ) ≤ 1 := by
    calc
      lam_min * dT_bar * Real.exp (-lam_min * τ)
        ≤ lam_bar * dT_bar * Real.exp (-lam_min * τ) := by
          refine mul_le_mul_of_nonneg_right ?_ (Real.exp_pos _).le
          exact mul_le_mul_of_nonneg_right hle hdT.le
      _ ≤ 1 := hstab
  rw [mul_comm dT_bar lam_min]
  exact (const_mul_exp_neg_le_one_iff hmin hdT).mp hmin_stab

/-- Necessary relaxation-time bound evaluated at `t̄ = T + τ`. -/
theorem relax_necessary_of_min_eval {lam : ℝ → ℝ} {T τ lam_min dT_bar : ℝ}
    (hτ : 0 ≤ τ) (hmin_pos : 0 < lam_min)
    (hmin : ∀ s ∈ Set.Icc T (T + τ), lam_min ≤ lam s) (hdT : 0 < dT_bar)
    (hstab : lam (T + τ) * dT_bar * Real.exp (-lam_min * τ) ≤ 1) :
    Real.log (dT_bar * lam_min) / lam_min ≤ τ :=
  relax_necessary_of_min (lam (T + τ)) hmin_pos
    (hmin (T + τ) ⟨le_add_of_nonneg_right hτ, le_rfl⟩) hdT hstab

/-- Repaired sufficient relaxation-time bound for time-dependent spectra: if `0 < lam_min ≤ lam(s)`
on `[T, T + τ]`, `0 < lam (T + τ)`, `dT_bar ≤ dT` with `0 < dT`, and
`τ ≥ log (lam (T + τ) * dT) / lam_min`, then `relaxStability dT_bar lam T τ`. -/
theorem relaxStability_of_min_le {lam : ℝ → ℝ} {T τ lam_min dT_bar dT : ℝ}
    (hcont : ContinuousOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ)
    (hmin_pos : 0 < lam_min) (hmin : ∀ s ∈ Set.Icc T (T + τ), lam_min ≤ lam s)
    (hend : 0 < lam (T + τ)) (hdT : 0 < dT) (hle : dT_bar ≤ dT)
    (hbound : Real.log (lam (T + τ) * dT) / lam_min ≤ τ) :
    relaxStability dT_bar lam T τ := by
  rw [relaxStability_iff]
  by_cases hdT_bar : 0 < dT_bar
  · have hexp : Real.exp (-∫ s in T..T + τ, lam s) ≤ Real.exp (-lam_min * τ) :=
      exp_neg_integral_le_of_min hcont hτ hmin
    have hlog : Real.log (lam (T + τ) * dT) ≤ lam_min * τ := (div_le_iff₀' hmin_pos).mp hbound
    have hprod_pos : 0 < lam (T + τ) * dT := mul_pos hend hdT
    have hexp_bound : Real.exp (-lam_min * τ) ≤ (lam (T + τ) * dT)⁻¹ := by
      rw [← Real.exp_log hprod_pos, ← Real.exp_neg]
      exact Real.exp_le_exp.mpr (by linarith)
    calc
      lam (T + τ) * dT_bar * Real.exp (-∫ s in T..T + τ, lam s)
        ≤ lam (T + τ) * dT * Real.exp (-lam_min * τ) := by
          refine mul_le_mul (mul_le_mul_of_nonneg_left hle hend.le) hexp (Real.exp_pos _).le ?_
          exact mul_nonneg hend.le hdT.le
      _ ≤ lam (T + τ) * dT * (lam (T + τ) * dT)⁻¹ :=
          mul_le_mul_of_nonneg_left hexp_bound (mul_nonneg hend.le hdT.le)
      _ = 1 := mul_inv_cancel₀ hprod_pos.ne'
  · have hle0 : dT_bar ≤ 0 := not_lt.mp hdT_bar
    have hnonpos : lam (T + τ) * dT_bar * Real.exp (-∫ s in T..T + τ, lam s) ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hend.le hle0)
        (Real.exp_pos _).le
    linarith

/-- Monotone-increasing specialization of the damping bound (`lam_min = lam T`). -/
theorem exp_neg_integral_le_of_monotoneOn {lam : ℝ → ℝ} {T τ : ℝ}
    (hcont : ContinuousOn lam (Set.Icc T (T + τ)))
    (hmono : MonotoneOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ) :
    Real.exp (-∫ s in T..T + τ, lam s) ≤ Real.exp (-lam T * τ) :=
  exp_neg_integral_le_of_min hcont hτ fun _ hs ↦ hmono ⟨le_rfl, le_add_of_nonneg_right hτ⟩ hs hs.1

/-- Necessary relaxation-time lower bound when the spectral bound is monotone increasing. -/
theorem relax_necessary_of_monotoneOn {lam : ℝ → ℝ} {T τ dT_bar : ℝ}
    (hmono : MonotoneOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ)
    (hlamT : 0 < lam T) (hdT : 0 < dT_bar)
    (hstab : lam (T + τ) * dT_bar * Real.exp (-lam T * τ) ≤ 1) :
    Real.log (dT_bar * lam T) / lam T ≤ τ := by
  have hle : lam T ≤ lam (T + τ) :=
    hmono ⟨le_rfl, le_add_of_nonneg_right hτ⟩ ⟨le_add_of_nonneg_right hτ, le_rfl⟩
      (le_add_of_nonneg_right hτ)
  exact relax_necessary_of_min (lam (T + τ)) hlamT hle hdT hstab

/-- Repaired monotone-increasing sufficient relaxation bound: requires
`log (lam (T + τ) * dT) / lam T ≤ τ` so the endpoint amplification factor `lam (T + τ)` is
compensated. -/
theorem relaxStability_of_monotoneOn {lam : ℝ → ℝ} {T τ dT_bar dT : ℝ}
    (hcont : ContinuousOn lam (Set.Icc T (T + τ)))
    (hmono : MonotoneOn lam (Set.Icc T (T + τ))) (hτ : 0 ≤ τ)
    (hlamT : 0 < lam T) (hdT : 0 < dT) (hle : dT_bar ≤ dT)
    (hbound : Real.log (lam (T + τ) * dT) / lam T ≤ τ) :
    relaxStability dT_bar lam T τ := by
  have hend : 0 < lam (T + τ) := lt_of_lt_of_le hlamT
    (hmono ⟨le_rfl, le_add_of_nonneg_right hτ⟩ ⟨le_add_of_nonneg_right hτ, le_rfl⟩
      (le_add_of_nonneg_right hτ))
  exact relaxStability_of_min_le hcont hτ hlamT
    (fun _ hs ↦ hmono ⟨le_rfl, le_add_of_nonneg_right hτ⟩ hs hs.1)
    hend hdT hle hbound

/-- Counterexample showing that the Section 4 time-dependent lower bound
`τ ≥ log (dT * lam T) / lam T` (`\eqref{eqn:Relaxation_Bound_Increasing_Stiffness}`) is NOT
sufficient in general for `relaxStability (dT - τ) lam T τ`
(`\eqref{eqn:Relax_stability_Inequality}`): with the strictly increasing continuous rate
`lam(t) = 1 / 100 + t` on `[0, τ]`, `dT = 101`, and `τ = log (lam 0 * dT) / lam 0`, every
monotonicity/positivity assumption holds (`0 < τ < 1`, `0 < dT - τ`), yet
`lam(τ) * (dT - τ) * exp (-∫₀^τ lam(s) ds) > 1`. -/
theorem relax_increasing_bound_insufficient :
    let lam : ℝ → ℝ := fun t ↦ 1 / 100 + t
    let dT : ℝ := 101
    let τ : ℝ := Real.log (lam 0 * dT) / lam 0
    Continuous lam ∧ StrictMono lam ∧ 0 < τ ∧ 0 < dT - τ ∧
      Real.log (lam 0 * dT) / lam 0 ≤ τ ∧ ¬ relaxStability (dT - τ) lam 0 τ := by
  intro lam dT τ
  have hcont : Continuous lam := continuous_const.add continuous_id
  have hmono : StrictMono lam := fun a b hab ↦ by dsimp [lam]; linarith
  have hτ_eq : τ = 100 * Real.log (101 / 100 : ℝ) := by
    have harg : lam 0 * dT = (101 / 100 : ℝ) := by dsimp [lam, dT]; norm_num
    have hlam0 : lam 0 = (1 / 100 : ℝ) := by dsimp [lam]; norm_num
    dsimp [τ]; rw [harg, hlam0]; ring
  have hlog_pos : 0 < Real.log (101 / 100 : ℝ) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (101 / 100 : ℝ) < 1 / 100 := by
    have := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 101 / 100) (by norm_num)
    linarith
  have hlog_gt : (1 / 101 : ℝ) < Real.log (101 / 100 : ℝ) := by
    have hlt := Real.log_lt_sub_one_of_pos (by norm_num : (0 : ℝ) < 100 / 101) (by norm_num)
    have hinv : Real.log (100 / 101 : ℝ) = -Real.log (101 / 100 : ℝ) := by
      rw [← Real.log_inv]; norm_num
    linarith
  have hτ_gt : (99 / 100 : ℝ) < τ := by rw [hτ_eq]; linarith
  have hτ_lt : τ < 1 := by rw [hτ_eq]; linarith
  have hτ_pos : 0 < τ := by linarith
  have hdTbar_pos : 0 < dT - τ := by dsimp [dT]; linarith
  refine ⟨hcont, hmono, hτ_pos, hdTbar_pos, le_rfl, ?_⟩
  rw [relaxStability_iff, zero_add]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) τ,
      HasDerivAt ((fun s : ℝ ↦ (1 / 100 : ℝ) * s) + fun s : ℝ ↦ s ^ 2 / 2) (lam x) x := by
    intro x _
    have h1 : HasDerivAt (fun s : ℝ ↦ (1 / 100 : ℝ) * s) (1 / 100 : ℝ) x := by
      simpa using ((hasDerivAt_id x).const_mul (1 / 100 : ℝ))
    have h2 : HasDerivAt (fun s : ℝ ↦ s ^ 2 / 2) x x := by
      simpa using ((hasDerivAt_pow 2 x).div_const 2)
    exact h1.add h2
  have hint : ∫ s in (0 : ℝ)..τ, lam s = τ / 100 + τ ^ 2 / 2 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 τ)]
    simp only [Pi.add_apply]; ring
  rw [hint]
  have hexp_split : Real.exp (-(τ / 100 + τ ^ 2 / 2)) =
      (100 / 101 : ℝ) * Real.exp (-(τ ^ 2 / 2)) := by
    have h100 : τ / 100 = Real.log (101 / 100 : ℝ) := by rw [hτ_eq]; ring
    rw [show -(τ / 100 + τ ^ 2 / 2) = -Real.log (101 / 100 : ℝ) + -(τ ^ 2 / 2) by linarith,
      Real.exp_add, Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 101 / 100)]
    norm_num
  have hexp_half : (1 / 2 : ℝ) ≤ Real.exp (-(τ ^ 2 / 2)) := by
    have hsq : τ ^ 2 ≤ 1 := by nlinarith
    have hle : -(1 / 2 : ℝ) ≤ -(τ ^ 2 / 2) := by linarith
    exact le_trans (by linarith [Real.add_one_le_exp (-(1 / 2 : ℝ))]) (Real.exp_le_exp.mpr hle)
  have hlamτ : (1 : ℝ) < lam τ := by dsimp [lam]; linarith
  have hdTτ : (100 : ℝ) < dT - τ := by dsimp [dT]; linarith
  have hprod : (5000 / 101 : ℝ) < lam τ * (dT - τ) * Real.exp (-(τ / 100 + τ ^ 2 / 2)) := by
    rw [hexp_split]
    have h1 : (100 : ℝ) < lam τ * (dT - τ) := by nlinarith
    have h2 : (50 / 101 : ℝ) ≤ (100 / 101 : ℝ) * Real.exp (-(τ ^ 2 / 2)) := by linarith
    nlinarith
  linarith

end RelaxationTime

/-! ### Adaptive Non-Uniform Micro Time Steps -/

section AdaptiveMicroSteps

/-- Forward Euler linear stability equivalence: for `lam > 0`, `0 < δT ≤ 2 / lam` holds iff
`0 < δT` and `|1 - lam * δT| ≤ 1`. -/
theorem forwardEuler_step_stability_iff {lam δT : ℝ} (hlam : 0 < lam) :
    (0 < δT ∧ δT ≤ 2 / lam) ↔ (0 < δT ∧ |1 - lam * δT| ≤ 1) := by
  constructor
  · rintro ⟨hpos, hle⟩
    refine ⟨hpos, abs_le.mpr ⟨?_, ?_⟩⟩
    · have : lam * δT ≤ 2 := (le_div_iff₀' hlam).mp hle
      linarith
    · have : 0 ≤ lam * δT := mul_nonneg hlam.le hpos.le
      linarith
  · rintro ⟨hpos, habs⟩
    refine ⟨hpos, (le_div_iff₀' hlam).mpr ?_⟩
    linarith [(abs_le.mp habs).1]

/-- Adaptive micro time grid `T_j` generated by `h₀ = 1 / lam(T₀)`,
`δT_j = 1 / lam(T_j + h₀)`, `T_{j+1} = T_j + δT_j`. -/
noncomputable def adaptiveMicroTimes (lam : ℝ → ℝ) (T₀ : ℝ) : ℕ → ℝ
  | 0 => T₀
  | j + 1 =>
    let Tj := adaptiveMicroTimes lam T₀ j
    Tj + 1 / lam (Tj + 1 / lam T₀)

/-- Adaptive micro step size `δT_j = 1 / lam (T_j + 1 / lam T₀)` at step `j`. -/
noncomputable def adaptiveMicroSteps (lam : ℝ → ℝ) (T₀ : ℝ) (j : ℕ) : ℝ :=
  1 / lam (adaptiveMicroTimes lam T₀ j + 1 / lam T₀)

@[simp, grind =] lemma adaptiveMicroTimes_zero (lam : ℝ → ℝ) (T₀ : ℝ) :
    adaptiveMicroTimes lam T₀ 0 = T₀ := rfl

lemma adaptiveMicroSteps_def (lam : ℝ → ℝ) (T₀ : ℝ) (j : ℕ) :
    adaptiveMicroSteps lam T₀ j = 1 / lam (adaptiveMicroTimes lam T₀ j + 1 / lam T₀) := rfl

@[simp, grind =] lemma adaptiveMicroSteps_apply (lam : ℝ → ℝ) (T₀ : ℝ) (j : ℕ) :
    adaptiveMicroSteps lam T₀ j = 1 / lam (adaptiveMicroTimes lam T₀ j + 1 / lam T₀) := rfl

@[simp, grind =] lemma adaptiveMicroTimes_succ (lam : ℝ → ℝ) (T₀ : ℝ) (j : ℕ) :
    adaptiveMicroTimes lam T₀ (j + 1) =
      adaptiveMicroTimes lam T₀ j + adaptiveMicroSteps lam T₀ j := rfl

/-- Agreement between `adaptiveMicroTimes` and `gpiMicroTimes`. -/
theorem adaptiveMicroTimes_eq_gpiMicroTimes (lam : ℝ → ℝ) (T₀ : ℝ) (j : ℕ) :
    adaptiveMicroTimes lam T₀ j = gpiMicroTimes T₀ (adaptiveMicroSteps lam T₀) j := by
  induction j with
  | zero => simp
  | succ k ih => rw [adaptiveMicroTimes_succ, gpiMicroTimes_succ, ih]

/-- For positive `lam` on `[T₀, ∞)`, every adaptive micro time `T_j` stays in `[T₀, ∞)`. -/
theorem adaptiveMicroTimes_ge {lam : ℝ → ℝ} {T₀ : ℝ} (hpos : ∀ t ≥ T₀, 0 < lam t) (j : ℕ) :
    T₀ ≤ adaptiveMicroTimes lam T₀ j := by
  have hh₀ : 0 < 1 / lam T₀ := one_div_pos.mpr (hpos T₀ le_rfl)
  induction j with
  | zero => simp
  | succ k ih =>
    rw [adaptiveMicroTimes_succ, adaptiveMicroSteps_apply]
    have hstep : 0 < 1 / lam (adaptiveMicroTimes lam T₀ k + 1 / lam T₀) :=
      one_div_pos.mpr (hpos _ (by linarith))
    linarith

/-- Positivity of adaptive micro steps when `lam` is positive on `[T₀, ∞)`. -/
theorem adaptiveMicroSteps_pos {lam : ℝ → ℝ} {T₀ : ℝ} (hpos : ∀ t ≥ T₀, 0 < lam t) (j : ℕ) :
    0 < adaptiveMicroSteps lam T₀ j := by
  have hh₀ : 0 < 1 / lam T₀ := one_div_pos.mpr (hpos T₀ le_rfl)
  rw [adaptiveMicroSteps_apply]
  exact one_div_pos.mpr (hpos _ (by linarith [adaptiveMicroTimes_ge hpos j]))

/-- When `lam` is positive and monotone on `[T₀, ∞)`, every adaptive micro step satisfies
`0 < δT_j ≤ 1 / lam(T_j) ≤ 2 / lam(T_j)`. -/
theorem adaptiveMicroSteps_bounds {lam : ℝ → ℝ} {T₀ : ℝ}
    (hpos : ∀ t ≥ T₀, 0 < lam t) (hmono : MonotoneOn lam (Set.Ici T₀)) (j : ℕ) :
    0 < adaptiveMicroSteps lam T₀ j ∧
      adaptiveMicroSteps lam T₀ j ≤ 1 / lam (adaptiveMicroTimes lam T₀ j) ∧
      1 / lam (adaptiveMicroTimes lam T₀ j) ≤ 2 / lam (adaptiveMicroTimes lam T₀ j) := by
  have hT_ge : T₀ ≤ adaptiveMicroTimes lam T₀ j := adaptiveMicroTimes_ge hpos j
  have hlamT : 0 < lam (adaptiveMicroTimes lam T₀ j) := hpos _ hT_ge
  have hh₀ : 0 < 1 / lam T₀ := one_div_pos.mpr (hpos T₀ le_rfl)
  have hlam_le :
      lam (adaptiveMicroTimes lam T₀ j) ≤ lam (adaptiveMicroTimes lam T₀ j + 1 / lam T₀) :=
    hmono hT_ge (by change T₀ ≤ _; linarith) (by linarith)
  refine ⟨adaptiveMicroSteps_pos hpos j, ?_, ?_⟩
  · rw [adaptiveMicroSteps_apply]
    exact one_div_le_one_div_of_le hlamT hlam_le
  · exact div_le_div_of_nonneg_right (by norm_num) hlamT.le

/-- Every adaptive micro step satisfies the Forward Euler stability condition
`|1 - lam(T_j) * δT_j| ≤ 1`. -/
theorem adaptiveMicroSteps_euler_stable {lam : ℝ → ℝ} {T₀ : ℝ}
    (hpos : ∀ t ≥ T₀, 0 < lam t) (hmono : MonotoneOn lam (Set.Ici T₀)) (j : ℕ) :
    |1 - lam (adaptiveMicroTimes lam T₀ j) * adaptiveMicroSteps lam T₀ j| ≤ 1 := by
  obtain ⟨hδ_pos, hδ_le1, h1_le2⟩ := adaptiveMicroSteps_bounds hpos hmono j
  have hlamT : 0 < lam (adaptiveMicroTimes lam T₀ j) := hpos _ (adaptiveMicroTimes_ge hpos j)
  exact ((forwardEuler_step_stability_iff hlamT).mp ⟨hδ_pos, hδ_le1.trans h1_le2⟩).2

/-- The adaptive micro time sequence `T_j` is strictly increasing for positive `lam`. -/
theorem strictMono_adaptiveMicroTimes {lam : ℝ → ℝ} {T₀ : ℝ}
    (hpos : ∀ t ≥ T₀, 0 < lam t) : StrictMono (adaptiveMicroTimes lam T₀) := by
  refine strictMono_nat_of_lt_succ fun j ↦ ?_
  rw [adaptiveMicroTimes_succ]
  exact lt_add_of_pos_right _ (adaptiveMicroSteps_pos hpos j)

/-- For positive, monotone-increasing `lam` on `[T₀, ∞)`, adaptive micro steps `δT_j` are
monotone non-increasing. -/
theorem antitone_adaptiveMicroSteps {lam : ℝ → ℝ} {T₀ : ℝ}
    (hpos : ∀ t ≥ T₀, 0 < lam t) (hmono : MonotoneOn lam (Set.Ici T₀)) :
    Antitone (adaptiveMicroSteps lam T₀) := by
  refine antitone_nat_of_succ_le fun j ↦ ?_
  have hh₀ : 0 < 1 / lam T₀ := one_div_pos.mpr (hpos T₀ le_rfl)
  have hTj : T₀ ≤ adaptiveMicroTimes lam T₀ j + 1 / lam T₀ := by
    linarith [adaptiveMicroTimes_ge hpos j]
  have hTj1 : T₀ ≤ adaptiveMicroTimes lam T₀ (j + 1) + 1 / lam T₀ := by
    linarith [adaptiveMicroTimes_ge hpos (j + 1)]
  have hlt : adaptiveMicroTimes lam T₀ j + 1 / lam T₀ ≤
      adaptiveMicroTimes lam T₀ (j + 1) + 1 / lam T₀ := by
    linarith [(strictMono_adaptiveMicroTimes hpos (Nat.lt_succ_self j)).le]
  rw [adaptiveMicroSteps_apply, adaptiveMicroSteps_apply]
  exact one_div_le_one_div_of_le (hpos _ hTj) (hmono hTj hTj1 hlt)

end AdaptiveMicroSteps

end Papers.arxiv_2608_02419
