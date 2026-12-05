module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stone Yao, Vipin Kumar, Roberto Guglielmi,
   "Physics Informed Neural Networks for Nonlinear Delay Differential Equations", arXiv:2607.00380,
   https://arxiv.org/abs/2607.00380. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2607_00380.Segmentation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Example 1: Harmonic Delay Differential Equation Benchmark

This module formalizes the harmonic DDE benchmark from Yao, Kumar, and Guglielmi
(`arXiv:2607.00380`, Section 3),
including the statement-discrepancy disproof for the literal equation as printed, its exact
step-1 solution, both minimal coefficient-swap repairs, and the segmented Trial-PINN and
error-metric instantiations.

## Main declarations

- **Literal harmonic DDE & well-posedness**: `harmonicDelay`, `harmonicDelay_def`,
  `harmonicDelay_eq`, `harmonicDelay_pos`, `harmonicHorizon`, `harmonicHorizon_def`,
  `harmonicHorizon_eq`, `harmonicHorizon_pos`, `harmonicHistory`, `harmonicHistory_def`,
  `harmonicHistory_apply`, `continuous_harmonicHistory`, `hasDerivAt_harmonicHistory`,
  `harmonicLiteralField`, `harmonicLiteralField_def`, `harmonicLiteralField_apply`,
  `isStepLipschitzOn_harmonicLiteralField`, `existsUnique_harmonicLiteralSol`,
  `existsUnique_harmonicLiteralGlobalSol`.
- **Erratum disproof & exact step-1 solution**: `harmonicLiteral_claimed_residual_eq`,
  `harmonicLiteral_claimed_residual_at_half_pi`, `harmonicLiteral_claimed_initial_slope_mismatch`,
  `not_isConstantDelaySolOn_harmonicLiteral_claimed`, `harmonicLiteralStep1Sol`,
  `harmonicLiteralStep1Sol_def`, `harmonicLiteralStep1Sol_of_nonpos`,
  `harmonicLiteralStep1Sol_of_nonneg`, `isConstantDelaySolOn_harmonicLiteralStep1Sol`,
  `eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn`,
  `eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn_horizon`,
  `harmonicLiteralStep1Sol_half_pi_ne_claimed`,
  `literalSol_half_pi_eq_neg_three`.
- **Repaired coefficient-swap formulations**: `harmonicRepairedField`,
  `harmonicRepairedField_def`, `harmonicRepairedField_apply`,
  `isStepLipschitzOn_harmonicRepairedField`, `isGlobalConstantDelaySol_harmonicRepaired`,
  `isConstantDelaySolOn_harmonicRepaired`, `eqOn_harmonicHistory_of_isConstantDelaySolOn_repaired`,
  `eqOn_harmonicHistory_of_isGlobalConstantDelaySol_repaired`, `harmonicAltSolution`,
  `harmonicAltSolution_def`, `harmonicAltSolution_apply`, `continuous_harmonicAltSolution`,
  `hasDerivAt_harmonicAltSolution`, `isGlobalConstantDelaySol_harmonicLiteral_alt`,
  `isConstantDelaySolOn_harmonicLiteral_alt`, `eqOn_harmonicAlt_of_isConstantDelaySolOn`,
  `eqOn_harmonicAlt_of_isGlobalConstantDelaySol`.
- **Segmented Trial-PINN & evaluation metrics**: `harmonicPartition`, `harmonicPartition_def`,
  `segWidth_harmonicPartition`, `knots_harmonicPartition`, `harmonicNonSegPartition`,
  `harmonicNonSegPartition_def`, `segWidth_harmonicNonSegPartition`, `harmonicBaselineMLP`,
  `harmonicBaselineMLP_def`, `isMLPArchitecture_harmonicBaselineMLP`,
  `paramCount_harmonicBaselineMLP`, `evalNormalizedMLP_harmonicBaselineMLP`,
  `mlpTrialSolution_harmonicBaselineMLP`, `totalDDEPINNLoss_harmonicRepaired_eq_zero`,
  `isMinOn_totalDDEPINNLoss_harmonicRepaired`, `totalDDEPINNLoss_harmonicLiteral_alt_eq_zero`,
  `isMinOn_totalDDEPINNLoss_harmonicLiteral_alt`,
  `totalDDEPINNLoss_harmonicRepaired_nonSegmented_eq_zero`,
  `totalDDEPINNLoss_harmonicLiteral_claimed_pos_of_mem`,
  `exists_pts_totalDDEPINNLoss_harmonicLiteral_claimed_pos`, `ddeMAE_le_ddeRMSE_harmonic`,
  `ddeMetrics_harmonicRepaired_eq_zero`, `ddeMetrics_harmonicLiteral_pos_of_mem`.

## Source correspondence

From `IFAC-WC2026_v2.tex` (`arXiv:2607.00380`):

- `\label{ex:harmonic}` & `\label{DDE-1}` (Section 3, Example 1): literal harmonic DDE
  parameters (`\tau = \pi`, `T = 20`), well-posedness, discrepancy disproof, exact step-1
  solution `3 \cos t - 3 \sin t` on `[-\pi, \pi]`, coefficient-swap repairs (`harmonicRepairedField`
  and `harmonicAltSolution`), `4`-segment partition `harmonicPartition` on `[0, 20]`,
  baseline `[1, 10, 10, 10, 10, 1]` MLP `harmonicBaselineMLP`, and weighted loss
  `L_hist + 2.5 L_DDE + 2 L_bc` (`totalDDEPINNLoss_harmonicRepaired_eq_zero`,
  `isMinOn_totalDDEPINNLoss_harmonicRepaired`).
- `\label{tab:training_results_1}` (Section 3, Table 1): non-segmented `K = 1` vs segmented
  `K = 4` comparison and `ddeMAE`/`ddeRMSE` evaluation relations (`ddeMAE_le_ddeRMSE_harmonic`,
  `ddeMetrics_harmonicRepaired_eq_zero`, `ddeMetrics_harmonicLiteral_pos_of_mem`).

## Formalization Notes

- `\label{ex:harmonic}` / `\label{DDE-1}` states `y'(t) = y(t) + y(t - \tau) - 3\cos(t) - 5\sin(t)`
  with `y(t) = 3\cos(t) - 5\sin(t)` on `[-\pi, 0]`, `\tau = \pi`, `T = 20`, and asserts the
  exact solution `y(t) = 3\cos t - 5\sin t` on `[0, 20]`. Because
  `(3\cos t - 5\sin t)' = -3\sin t - 5\cos t` while `y(t) + y(t - \pi) = 0`, the literal equation
  leaves residual `2\sin t - 2\cos t` (which equals `2 \ne 0` at `t = \pi / 2`, and has initial
  slope mismatch `-5 \ne -3` at `t = 0`), refuted in
  `not_isConstantDelaySolOn_harmonicLiteral_claimed`. The actual step-1 solution of the literal
  equation on `[-\pi, \pi]` is `3\cos t - 3\sin t` (`-3 \ne -5` at `t = \pi / 2`). Two minimal
  coefficient-swap repairs resolve the discrepancy: replacing the forcing by `-5\cos t - 3\sin t`
  (`harmonicRepairedField`) preserves `3\cos t - 5\sin t`, while changing the history and solution
  to `5\cos t - 3\sin t` (`harmonicAltSolution`) satisfies the literal forcing.
-/

@[expose] public section

namespace SegmentedTrialPINN

open NeuralNetwork

/-! ### 1. Literal Harmonic DDE and Well-Posedness -/

section LiteralSetup

/-- Delay parameter `τ = π` of the harmonic DDE benchmark. -/
noncomputable def harmonicDelay : ℝ := Real.pi

/-- Definitional expansion of `harmonicDelay`. -/
lemma harmonicDelay_def : harmonicDelay = Real.pi := rfl

@[simp, grind =] lemma harmonicDelay_eq : harmonicDelay = Real.pi := rfl

/-- The harmonic delay `τ = π` is strictly positive. -/
theorem harmonicDelay_pos : 0 < harmonicDelay := by
  rw [harmonicDelay_eq]; exact Real.pi_pos

/-- Final time horizon `T = 20` of the harmonic DDE benchmark. -/
def harmonicHorizon : ℝ := 20

/-- Definitional expansion of `harmonicHorizon`. -/
lemma harmonicHorizon_def : harmonicHorizon = 20 := rfl

@[simp, grind =] lemma harmonicHorizon_eq : harmonicHorizon = 20 := rfl

/-- The harmonic time horizon `T = 20` is strictly positive. -/
theorem harmonicHorizon_pos : 0 < harmonicHorizon := by
  rw [harmonicHorizon_eq]; norm_num

/-- Prescribed history function `h(t) = 3 cos t - 5 sin t` on `[-π, 0]` (and claimed solution in
the literal text). -/
noncomputable def harmonicHistory (t : ℝ) : ℝ := 3 * Real.cos t - 5 * Real.sin t

/-- Definitional expansion of `harmonicHistory`. -/
lemma harmonicHistory_def (t : ℝ) :
    harmonicHistory t = 3 * Real.cos t - 5 * Real.sin t := rfl

@[simp, grind =] lemma harmonicHistory_apply (t : ℝ) :
    harmonicHistory t = 3 * Real.cos t - 5 * Real.sin t := rfl

private noncomputable def trigCombo (a b t : ℝ) : ℝ := a * Real.cos t - b * Real.sin t

private lemma hasDerivAt_trigCombo (a b t : ℝ) :
    HasDerivAt (trigCombo a b) (-a * Real.sin t - b * Real.cos t) t := by
  have hcos : HasDerivAt (fun s : ℝ ↦ a * Real.cos s) (a * (-Real.sin t)) t :=
    (Real.hasDerivAt_cos t).const_mul a
  have hsin : HasDerivAt (fun s : ℝ ↦ b * Real.sin s) (b * Real.cos t) t :=
    (Real.hasDerivAt_sin t).const_mul b
  refine (hcos.sub hsin).congr_deriv ?_
  ring

private lemma trigCombo_sub_pi (a b t : ℝ) :
    trigCombo a b (t - Real.pi) = -trigCombo a b t := by
  simp only [trigCombo, Real.cos_sub_pi, Real.sin_sub_pi]
  ring

private lemma isStepLipschitzOn_harmonicField (a b : ℝ) :
    ODE.IsStepLipschitzOn (fun t u v ↦ u + v - a * Real.cos t - b * Real.sin t) (Set.Ici 0) := by
  refine ODE.isStepLipschitzOn_of_lipschitz (K := 1)
    (Continuous.continuousOn (by fun_prop)) ?_
  intro t _ v x y
  have hsub : (x + v - a * Real.cos t - b * Real.sin t) -
      (y + v - a * Real.cos t - b * Real.sin t) = x - y := by ring
  rw [hsub, one_mul]

private lemma isGlobalConstantDelaySol_trigCombo (a b : ℝ) :
    ODE.IsGlobalConstantDelaySol Real.pi
      (fun t u v ↦ u + v - b * Real.cos t - a * Real.sin t)
      (trigCombo a b) (trigCombo a b) := by
  refine ⟨Set.eqOn_refl _ _, Continuous.continuousOn ?_, fun t _ ↦ ?_⟩
  · change Continuous fun s : ℝ ↦ a * Real.cos s - b * Real.sin s
    fun_prop
  · refine (hasDerivAt_trigCombo a b t).congr_deriv ?_
    rw [trigCombo_sub_pi]
    ring

/-- Global continuity of `harmonicHistory`. -/
theorem continuous_harmonicHistory : Continuous harmonicHistory := by
  change Continuous fun t : ℝ ↦ 3 * Real.cos t - 5 * Real.sin t
  fun_prop

/-- Exact derivative of `harmonicHistory` at every `t : ℝ`: `-3 sin t - 5 cos t`. -/
theorem hasDerivAt_harmonicHistory (t : ℝ) :
    HasDerivAt harmonicHistory (-3 * Real.sin t - 5 * Real.cos t) t :=
  hasDerivAt_trigCombo 3 5 t

/-- Literal vector field `f(t, u, v) = u + v - 3 cos t - 5 sin t` of the harmonic DDE benchmark. -/
noncomputable def harmonicLiteralField (t u v : ℝ) : ℝ :=
  u + v - 3 * Real.cos t - 5 * Real.sin t

/-- Definitional expansion of `harmonicLiteralField`. -/
lemma harmonicLiteralField_def (t u v : ℝ) :
    harmonicLiteralField t u v = u + v - 3 * Real.cos t - 5 * Real.sin t := rfl

@[simp, grind =] lemma harmonicLiteralField_apply (t u v : ℝ) :
    harmonicLiteralField t u v = u + v - 3 * Real.cos t - 5 * Real.sin t := rfl

/-- `harmonicLiteralField` is globally step-Lipschitz on `[0, ∞)`. -/
theorem isStepLipschitzOn_harmonicLiteralField :
    ODE.IsStepLipschitzOn harmonicLiteralField (Set.Ici 0) :=
  isStepLipschitzOn_harmonicField 3 5

/-- Well-posedness on `[-π, 20]`: the literal harmonic DDE with history `harmonicHistory` admits
a unique constant-delay solution on `[-π, 20]`. -/
theorem existsUnique_harmonicLiteralSol :
    ∃ u : ℝ → ℝ,
      ODE.IsConstantDelaySolOn harmonicDelay harmonicHorizon
        harmonicLiteralField harmonicHistory u ∧
      ∀ v : ℝ → ℝ,
        ODE.IsConstantDelaySolOn harmonicDelay harmonicHorizon
          harmonicLiteralField harmonicHistory v →
        Set.EqOn v u (Set.Icc (-harmonicDelay) harmonicHorizon) :=
  ODE.existsUnique_isConstantDelaySolOn harmonicDelay_pos harmonicHorizon_pos.le
    continuous_harmonicHistory.continuousOn
    (isStepLipschitzOn_harmonicLiteralField.mono Set.Icc_subset_Ici_self)

/-- Global well-posedness on `[-π, ∞)`: the literal harmonic DDE with history `harmonicHistory`
admits a unique global constant-delay solution on `[-π, ∞)`. -/
theorem existsUnique_harmonicLiteralGlobalSol :
    ∃ u : ℝ → ℝ,
      ODE.IsGlobalConstantDelaySol harmonicDelay
        harmonicLiteralField harmonicHistory u ∧
      ∀ v : ℝ → ℝ,
        ODE.IsGlobalConstantDelaySol harmonicDelay
          harmonicLiteralField harmonicHistory v →
        Set.EqOn v u (Set.Ici (-harmonicDelay)) :=
  ODE.existsUnique_isGlobalConstantDelaySol harmonicDelay_pos
    continuous_harmonicHistory.continuousOn isStepLipschitzOn_harmonicLiteralField

end LiteralSetup

/-! ### 2. Statement-Discrepancy Disproof and Exact Step-1 Solution -/

section ErratumDisproof

/-- Pointwise residual of `harmonicHistory` against the literal DDE field `harmonicLiteralField`:
`deriv harmonicHistory t - harmonicLiteralField t (harmonicHistory t) (harmonicHistory (t - π))`
equals `2 sin t - 2 cos t`. -/
theorem harmonicLiteral_claimed_residual_eq (t : ℝ) :
    deriv harmonicHistory t -
      harmonicLiteralField t (harmonicHistory t) (harmonicHistory (t - Real.pi)) =
        2 * Real.sin t - 2 * Real.cos t := by
  rw [(hasDerivAt_harmonicHistory t).deriv, harmonicLiteralField_apply]
  change (-3 * Real.sin t - 5 * Real.cos t) -
      (trigCombo 3 5 t + trigCombo 3 5 (t - Real.pi) - 3 * Real.cos t - 5 * Real.sin t) =
    2 * Real.sin t - 2 * Real.cos t
  rw [trigCombo_sub_pi]
  ring

/-- At `t = π / 2 ∈ (0, 20]`, the claimed curve `harmonicHistory` has DDE residual `2 ≠ 0`
for `harmonicLiteralField`. -/
theorem harmonicLiteral_claimed_residual_at_half_pi :
    Real.pi / 2 ∈ Set.Ioc (0 : ℝ) harmonicHorizon ∧
      deriv harmonicHistory (Real.pi / 2) -
        harmonicLiteralField (Real.pi / 2)
          (harmonicHistory (Real.pi / 2)) (harmonicHistory (Real.pi / 2 - Real.pi)) = 2 := by
  refine ⟨⟨by positivity, ?_⟩, ?_⟩
  · rw [harmonicHorizon_eq]
    linarith [Real.pi_le_four]
  · rw [harmonicLiteral_claimed_residual_eq, Real.sin_pi_div_two, Real.cos_pi_div_two]
    norm_num

/-- At `t = 0`, `harmonicHistory` has two-sided derivative `-5`, whereas the literal RHS
`harmonicLiteralField 0 (harmonicHistory 0) (harmonicHistory (-π))` equals `-3` (`-5 ≠ -3`). -/
theorem harmonicLiteral_claimed_initial_slope_mismatch :
    HasDerivAt harmonicHistory (-5) 0 ∧
      HasDerivWithinAt harmonicHistory (-5) (Set.Ici 0) 0 ∧
      harmonicLiteralField 0 (harmonicHistory 0) (harmonicHistory (0 - Real.pi)) = -3 ∧
      (-5 : ℝ) ≠ -3 := by
  have hd : HasDerivAt harmonicHistory (-5) 0 := by simpa using hasDerivAt_harmonicHistory 0
  refine ⟨hd, hd.hasDerivWithinAt, ?_, by norm_num⟩
  simp [harmonicLiteralField_apply, harmonicHistory_apply]

/-- **Erratum disproof**: `harmonicHistory` (`3 cos t - 5 sin t`) is NOT a constant-delay
solution on `[-π, 20]` of the literal DDE `y'(t) = y(t) + y(t - π) - 3 cos t - 5 sin t`. -/
theorem not_isConstantDelaySolOn_harmonicLiteral_claimed :
    ¬ ODE.IsConstantDelaySolOn Real.pi 20
      harmonicLiteralField harmonicHistory harmonicHistory := by
  intro hu
  have hmem : Real.pi / 2 ∈ Set.Ioo (0 : ℝ) 20 :=
    ⟨by positivity, by linarith [Real.pi_le_four]⟩
  have hderiv : HasDerivAt harmonicHistory
      (harmonicLiteralField (Real.pi / 2)
        (harmonicHistory (Real.pi / 2)) (harmonicHistory (Real.pi / 2 - Real.pi)))
      (Real.pi / 2) := hu.hasDerivAt hmem
  have hres := harmonicLiteral_claimed_residual_at_half_pi.2
  rw [hderiv.deriv, sub_self] at hres
  norm_num at hres

/-- Exact step-1 solution of the literal DDE on `[-π, π]`: equals `3 cos t - 5 sin t` for
`t ≤ 0` and `3 cos t - 3 sin t` for `t > 0`. -/
noncomputable def harmonicLiteralStep1Sol (t : ℝ) : ℝ :=
  if t ≤ 0 then harmonicHistory t else 3 * Real.cos t - 3 * Real.sin t

/-- Definitional expansion of `harmonicLiteralStep1Sol`. -/
lemma harmonicLiteralStep1Sol_def (t : ℝ) :
    harmonicLiteralStep1Sol t =
      if t ≤ 0 then harmonicHistory t else 3 * Real.cos t - 3 * Real.sin t := rfl

/-- On `t ≤ 0`, `harmonicLiteralStep1Sol` agrees with `harmonicHistory`. -/
theorem harmonicLiteralStep1Sol_of_nonpos {t : ℝ} (ht : t ≤ 0) :
    harmonicLiteralStep1Sol t = harmonicHistory t := by
  rw [harmonicLiteralStep1Sol_def, ite_eq_left ht]

/-- On `0 ≤ t`, `harmonicLiteralStep1Sol t` equals `3 cos t - 3 sin t` (including at `t = 0`). -/
theorem harmonicLiteralStep1Sol_of_nonneg {t : ℝ} (ht : 0 ≤ t) :
    harmonicLiteralStep1Sol t = 3 * Real.cos t - 3 * Real.sin t := by
  rcases eq_or_lt_of_le ht with rfl | hpos
  · simp [harmonicLiteralStep1Sol_def, harmonicHistory_apply]
  · rw [harmonicLiteralStep1Sol_def, ite_eq_right (not_le.mpr hpos)]

/-- `harmonicLiteralStep1Sol` is an exact constant-delay solution of the literal DDE
`harmonicLiteralField` with history `harmonicHistory` on `[-π, π]`. -/
theorem isConstantDelaySolOn_harmonicLiteralStep1Sol :
    ODE.IsConstantDelaySolOn Real.pi Real.pi
      harmonicLiteralField harmonicHistory harmonicLiteralStep1Sol := by
  refine ⟨fun _ ht ↦ harmonicLiteralStep1Sol_of_nonpos ht.2, ?_, fun t ht ↦ ?_⟩
  · have hleft : ContinuousOn harmonicLiteralStep1Sol (Set.Icc (-Real.pi) 0) :=
      continuous_harmonicHistory.continuousOn.congr fun _ hs ↦
        harmonicLiteralStep1Sol_of_nonpos hs.2
    have hright : ContinuousOn harmonicLiteralStep1Sol (Set.Icc 0 Real.pi) :=
      (Continuous.continuousOn (f := fun s : ℝ ↦ 3 * Real.cos s - 3 * Real.sin s)
        (by fun_prop)).congr fun _ hs ↦ harmonicLiteralStep1Sol_of_nonneg hs.1
    rw [← Set.Icc_union_Icc_eq_Icc (neg_nonpos.mpr Real.pi_pos.le) Real.pi_pos.le]
    exact hleft.union_of_isClosed hright isClosed_Icc isClosed_Icc
  · have hdel : harmonicLiteralStep1Sol (t - Real.pi) =
        -3 * Real.cos t + 5 * Real.sin t := by
      rw [harmonicLiteralStep1Sol_of_nonpos (sub_nonpos.mpr ht.2), harmonicHistory_apply,
        Real.cos_sub_pi, Real.sin_sub_pi]
      ring
    have hcur : harmonicLiteralStep1Sol t = 3 * Real.cos t - 3 * Real.sin t :=
      harmonicLiteralStep1Sol_of_nonneg ht.1.le
    have hrhs : harmonicLiteralField t (harmonicLiteralStep1Sol t)
        (harmonicLiteralStep1Sol (t - Real.pi)) = -3 * Real.sin t - 3 * Real.cos t := by
      rw [harmonicLiteralField_apply, hcur, hdel]
      ring
    have hderiv : HasDerivAt (trigCombo 3 3) (-3 * Real.sin t - 3 * Real.cos t) t :=
      hasDerivAt_trigCombo 3 3 t
    rw [hrhs]
    exact hderiv.hasDerivWithinAt.congr
      (fun _ hs ↦ harmonicLiteralStep1Sol_of_nonneg hs.1)
      (harmonicLiteralStep1Sol_of_nonneg ht.1.le)

/-- Step-1 uniqueness: any solution on `[-π, π]` of the literal DDE with history `harmonicHistory`
coincides with `harmonicLiteralStep1Sol` on `[-π, π]`. -/
theorem eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi Real.pi
      harmonicLiteralField harmonicHistory u) :
    Set.EqOn u harmonicLiteralStep1Sol (Set.Icc (-Real.pi) Real.pi) :=
  ODE.eqOn_of_isConstantDelaySolOn Real.pi_pos Real.pi_pos.le
    (isStepLipschitzOn_harmonicLiteralField.mono Set.Icc_subset_Ici_self)
    hu isConstantDelaySolOn_harmonicLiteralStep1Sol

/-- Horizon-restriction uniqueness: any solution on `[-π, 20]` of the literal DDE with history
`harmonicHistory` agrees with `harmonicLiteralStep1Sol` on `[-π, π]`. -/
theorem eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn_horizon {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20
      harmonicLiteralField harmonicHistory u) :
    Set.EqOn u harmonicLiteralStep1Sol (Set.Icc (-Real.pi) Real.pi) :=
  eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn
    (hu.mono (by linarith [Real.pi_le_four]))

/-- At `t = π / 2`, the true step-1 solution of the literal equation takes value `-3`, whereas
the claimed curve `harmonicHistory` takes value `-5`. -/
theorem harmonicLiteralStep1Sol_half_pi_ne_claimed :
    harmonicLiteralStep1Sol (Real.pi / 2) = -3 ∧
      harmonicHistory (Real.pi / 2) = -5 ∧
      harmonicLiteralStep1Sol (Real.pi / 2) ≠ harmonicHistory (Real.pi / 2) := by
  have h1 : harmonicLiteralStep1Sol (Real.pi / 2) = -3 := by
    rw [harmonicLiteralStep1Sol_of_nonneg (by positivity), Real.cos_pi_div_two,
      Real.sin_pi_div_two]
    norm_num
  have h2 : harmonicHistory (Real.pi / 2) = -5 := by
    rw [harmonicHistory_apply, Real.cos_pi_div_two, Real.sin_pi_div_two]
    norm_num
  exact ⟨h1, h2, by linarith⟩

/-- Every solution `u` on `[-π, 20]` of the literal harmonic DDE satisfies
`u (π / 2) = -3 ≠ harmonicHistory (π / 2)`. -/
theorem literalSol_half_pi_eq_neg_three {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20
      harmonicLiteralField harmonicHistory u) :
    u (Real.pi / 2) = -3 ∧ u (Real.pi / 2) ≠ harmonicHistory (Real.pi / 2) := by
  have hmem : Real.pi / 2 ∈ Set.Icc (-Real.pi) Real.pi :=
    ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩
  have heq : u (Real.pi / 2) = harmonicLiteralStep1Sol (Real.pi / 2) :=
    eqOn_harmonicLiteralStep1_of_isConstantDelaySolOn_horizon hu hmem
  rcases harmonicLiteralStep1Sol_half_pi_ne_claimed with ⟨h1, _, hne⟩
  exact ⟨heq.trans h1, fun hc ↦ hne (heq.symm.trans hc)⟩

end ErratumDisproof

/-! ### 3. Sharp Repaired Formulations (Both Coefficient-Swap Repairs) -/

section RepairedFormulations

/-- Repair A vector field `f_rep(t, u, v) = u + v - 5 cos t - 3 sin t` matching the claimed
solution `3 cos t - 5 sin t`. -/
noncomputable def harmonicRepairedField (t u v : ℝ) : ℝ :=
  u + v - 5 * Real.cos t - 3 * Real.sin t

/-- Definitional expansion of `harmonicRepairedField`. -/
lemma harmonicRepairedField_def (t u v : ℝ) :
    harmonicRepairedField t u v = u + v - 5 * Real.cos t - 3 * Real.sin t := rfl

@[simp, grind =] lemma harmonicRepairedField_apply (t u v : ℝ) :
    harmonicRepairedField t u v = u + v - 5 * Real.cos t - 3 * Real.sin t := rfl

/-- `harmonicRepairedField` is globally step-Lipschitz on `[0, ∞)`. -/
theorem isStepLipschitzOn_harmonicRepairedField :
    ODE.IsStepLipschitzOn harmonicRepairedField (Set.Ici 0) :=
  isStepLipschitzOn_harmonicField 5 3

/-- Repair A (global): `harmonicHistory` (`3 cos t - 5 sin t`) is a global constant-delay
solution on `[-π, ∞)` of `harmonicRepairedField` with initial history `harmonicHistory`. -/
theorem isGlobalConstantDelaySol_harmonicRepaired :
    ODE.IsGlobalConstantDelaySol Real.pi
      harmonicRepairedField harmonicHistory harmonicHistory :=
  isGlobalConstantDelaySol_trigCombo 3 5

/-- Repair A (finite horizon): `harmonicHistory` (`3 cos t - 5 sin t`) solves
`harmonicRepairedField` on `[-π, 20]`. -/
theorem isConstantDelaySolOn_harmonicRepaired :
    ODE.IsConstantDelaySolOn Real.pi 20
      harmonicRepairedField harmonicHistory harmonicHistory :=
  isGlobalConstantDelaySol_harmonicRepaired.isConstantDelaySolOn 20

/-- Repair A uniqueness on `[-π, 20]`: every solution on `[-π, 20]` of `harmonicRepairedField`
from history `harmonicHistory` coincides identically with `3 cos t - 5 sin t`. -/
theorem eqOn_harmonicHistory_of_isConstantDelaySolOn_repaired {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20
      harmonicRepairedField harmonicHistory u) :
    Set.EqOn u harmonicHistory (Set.Icc (-Real.pi) 20) :=
  ODE.eqOn_of_isConstantDelaySolOn Real.pi_pos (by norm_num)
    (isStepLipschitzOn_harmonicRepairedField.mono Set.Icc_subset_Ici_self)
    hu isConstantDelaySolOn_harmonicRepaired

/-- Repair A global uniqueness on `[-π, ∞)`: every global solution of `harmonicRepairedField`
from history `harmonicHistory` coincides identically with `3 cos t - 5 sin t`. -/
theorem eqOn_harmonicHistory_of_isGlobalConstantDelaySol_repaired {u : ℝ → ℝ}
    (hu : ODE.IsGlobalConstantDelaySol Real.pi
      harmonicRepairedField harmonicHistory u) :
    Set.EqOn u harmonicHistory (Set.Ici (-Real.pi)) :=
  ODE.eqOn_of_isGlobalConstantDelaySol Real.pi_pos
    isStepLipschitzOn_harmonicRepairedField hu isGlobalConstantDelaySol_harmonicRepaired

/-- Repair B curve `5 cos t - 3 sin t` solving the literal forcing `-3 cos t - 5 sin t`. -/
noncomputable def harmonicAltSolution (t : ℝ) : ℝ := 5 * Real.cos t - 3 * Real.sin t

/-- Definitional expansion of `harmonicAltSolution`. -/
lemma harmonicAltSolution_def (t : ℝ) :
    harmonicAltSolution t = 5 * Real.cos t - 3 * Real.sin t := rfl

@[simp, grind =] lemma harmonicAltSolution_apply (t : ℝ) :
    harmonicAltSolution t = 5 * Real.cos t - 3 * Real.sin t := rfl

/-- Global continuity of `harmonicAltSolution`. -/
theorem continuous_harmonicAltSolution : Continuous harmonicAltSolution := by
  change Continuous fun t : ℝ ↦ 5 * Real.cos t - 3 * Real.sin t
  fun_prop

/-- Exact derivative of `harmonicAltSolution`: `-5 sin t - 3 cos t`. -/
theorem hasDerivAt_harmonicAltSolution (t : ℝ) :
    HasDerivAt harmonicAltSolution (-5 * Real.sin t - 3 * Real.cos t) t :=
  hasDerivAt_trigCombo 5 3 t

/-- Repair B (global): `harmonicAltSolution` (`5 cos t - 3 sin t`) is a global constant-delay
solution on `[-π, ∞)` of the literal field `harmonicLiteralField` with history
`harmonicAltSolution`. -/
theorem isGlobalConstantDelaySol_harmonicLiteral_alt :
    ODE.IsGlobalConstantDelaySol Real.pi
      harmonicLiteralField harmonicAltSolution harmonicAltSolution :=
  isGlobalConstantDelaySol_trigCombo 5 3

/-- Repair B (finite horizon): `harmonicAltSolution` solves the literal field
`harmonicLiteralField` on `[-π, 20]` with history `harmonicAltSolution`. -/
theorem isConstantDelaySolOn_harmonicLiteral_alt :
    ODE.IsConstantDelaySolOn Real.pi 20
      harmonicLiteralField harmonicAltSolution harmonicAltSolution :=
  isGlobalConstantDelaySol_harmonicLiteral_alt.isConstantDelaySolOn 20

/-- Repair B uniqueness on `[-π, 20]`: every solution on `[-π, 20]` of `harmonicLiteralField`
from history `harmonicAltSolution` coincides identically with `5 cos t - 3 sin t`. -/
theorem eqOn_harmonicAlt_of_isConstantDelaySolOn {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20
      harmonicLiteralField harmonicAltSolution u) :
    Set.EqOn u harmonicAltSolution (Set.Icc (-Real.pi) 20) :=
  ODE.eqOn_of_isConstantDelaySolOn Real.pi_pos (by norm_num)
    (isStepLipschitzOn_harmonicLiteralField.mono Set.Icc_subset_Ici_self)
    hu isConstantDelaySolOn_harmonicLiteral_alt

/-- Repair B global uniqueness on `[-π, ∞)`: every global solution of `harmonicLiteralField`
from history `harmonicAltSolution` coincides identically with `5 cos t - 3 sin t`. -/
theorem eqOn_harmonicAlt_of_isGlobalConstantDelaySol {u : ℝ → ℝ}
    (hu : ODE.IsGlobalConstantDelaySol Real.pi
      harmonicLiteralField harmonicAltSolution u) :
    Set.EqOn u harmonicAltSolution (Set.Ici (-Real.pi)) :=
  ODE.eqOn_of_isGlobalConstantDelaySol Real.pi_pos
    isStepLipschitzOn_harmonicLiteralField hu isGlobalConstantDelaySol_harmonicLiteral_alt

end RepairedFormulations

/-! ### 4. Segmented Trial-PINN Instantiation and Evaluation Metrics -/

section SegmentedTrialPINNBenchmark

/-- Uniform `4`-segment partition of `[0, 20]` into `[0, 5], [5, 10], [10, 15], [15, 20]`. -/
noncomputable def harmonicPartition : TimePartition 20 4 :=
  uniformPartition 20 4 (by norm_num) (by norm_num)

/-- Definitional expansion of `harmonicPartition`. -/
lemma harmonicPartition_def :
    harmonicPartition = uniformPartition 20 4 (by norm_num) (by norm_num) := rfl

/-- Every subinterval of `harmonicPartition` has width `5`. -/
theorem segWidth_harmonicPartition (k : Fin 4) : harmonicPartition.segWidth k = 5 :=
  segWidth_benchmark_partitions.1 k

/-- Exact knot locations `0, 5, 10, 15, 20` of `harmonicPartition`. -/
theorem knots_harmonicPartition :
    harmonicPartition.knots 0 = 0 ∧
    harmonicPartition.knots 1 = 5 ∧
    harmonicPartition.knots 2 = 10 ∧
    harmonicPartition.knots 3 = 15 ∧
    harmonicPartition.knots 4 = 20 := by
  refine ⟨harmonicPartition.knots_zero, ?_, ?_, ?_, harmonicPartition.knots_last⟩
  · rw [harmonicPartition_def, knots_uniformPartition]; norm_num
  · rw [harmonicPartition_def, knots_uniformPartition]; norm_num
  · rw [harmonicPartition_def, knots_uniformPartition]; norm_num

/-- Non-segmented `K = 1` partition of `[0, 20]` used for the baseline Trial-PINN comparison. -/
def harmonicNonSegPartition : TimePartition 20 1 :=
  trivialPartition 20 (by norm_num)

/-- Definitional expansion of `harmonicNonSegPartition`. -/
lemma harmonicNonSegPartition_def :
    harmonicNonSegPartition = trivialPartition 20 (by norm_num) := rfl

/-- The single interval of `harmonicNonSegPartition` has width `20`. -/
theorem segWidth_harmonicNonSegPartition (k : Fin 1) :
    harmonicNonSegPartition.segWidth k = 20 := by
  rw [Fin.fin_one_eq_zero k, ← Fin.sum_univ_one (fun j ↦ harmonicNonSegPartition.segWidth j)]
  exact harmonicNonSegPartition.sum_segWidth

/-- Baseline `[1, 10, 10, 10, 10, 1]` `tanh` MLP architecture used in the harmonic DDE
benchmark (`4` hidden layers of `10` neurons, scalar output). -/
noncomputable def harmonicBaselineMLP : NeuralNetwork.ANN := mkBaselineMLP

/-- Definitional expansion of `harmonicBaselineMLP`. -/
lemma harmonicBaselineMLP_def : harmonicBaselineMLP = mkBaselineMLP := rfl

/-- `harmonicBaselineMLP` realizes the `[1, 10, 10, 10, 10, 1]` MLP specification. -/
theorem isMLPArchitecture_harmonicBaselineMLP :
    IsMLPArchitecture 10 4 1 harmonicBaselineMLP :=
  isMLPArchitecture_mkBaselineMLP

/-- Exact trainable parameter count (`361`) of `harmonicBaselineMLP`. -/
theorem paramCount_harmonicBaselineMLP : harmonicBaselineMLP.paramCount = 361 :=
  isMLPArchitecture_harmonicBaselineMLP.paramCount_baseline_scalar

/-- Zero-parameter evaluation of `harmonicBaselineMLP` on any normalized time interval `[a, b]`. -/
theorem evalNormalizedMLP_harmonicBaselineMLP (a b t : ℝ) :
    evalNormalizedMLP a b harmonicBaselineMLP isMLPArchitecture_harmonicBaselineMLP.inDim_eq
      isMLPArchitecture_harmonicBaselineMLP.outDim_eq t = 0 :=
  evalNormalizedMLP_mkBaselineMLP a b _ _ t

/-- Zero-initialized baseline `mlpTrialSolution` reproduces the embedded `harmonicHistory`
everywhere on `ℝ`. -/
theorem mlpTrialSolution_harmonicBaselineMLP (t : ℝ) :
    mlpTrialSolution harmonicHorizon
      (fun s : ℝ ↦ WithLp.toLp 2 (fun _ : Fin 1 ↦ harmonicHistory s))
      harmonicBaselineMLP isMLPArchitecture_harmonicBaselineMLP.inDim_eq
      isMLPArchitecture_harmonicBaselineMLP.outDim_eq t =
      WithLp.toLp 2 (fun _ : Fin 1 ↦ harmonicHistory t) := by
  rw [mlpTrialSolution_apply, evalNormalizedMLP_harmonicBaselineMLP, smul_zero, add_zero]

/-- **Zero segmented physics loss (Repair A)**: with weights `(wDDE, wHist, wBC) = (2.5, 1, 2)`,
`4` segments on `[0, 20]`, `1000` interior collocation points per segment, and `600` history
samples in `[-π, 0]`, the exact solution `harmonicHistory` achieves zero `totalDDEPINNLoss`
for `harmonicRepairedField`. -/
theorem totalDDEPINNLoss_harmonicRepaired_eq_zero
    (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) :
    totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicRepairedField Real.pi
      harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) = 0 :=
  totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn harmonicPartition 2.5 1 2 Real.pi_pos.le
    harmonicRepairedField harmonicHistory harmonicHistory pts harmonicHistory ptsHist
    isConstantDelaySolOn_harmonicRepaired hpts hptsH fun _ ↦ rfl

/-- **Global optimality (Repair A)**: for any `1000` interior collocation points per segment and
`600` history samples in `[-π, 0]`, replicating `harmonicHistory` across the `4` segments is a
global minimizer (`IsMinOn ... Set.univ`) of `totalDDEPINNLoss` with weights `(2.5, 1, 2)`. -/
theorem isMinOn_totalDDEPINNLoss_harmonicRepaired
    (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) :
    IsMinOn
      (totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicRepairedField Real.pi
        harmonicHistory pts harmonicHistory ptsHist)
      Set.univ (fun _ ↦ harmonicHistory) :=
  isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn harmonicPartition
    (by norm_num) (by norm_num) (by norm_num) Real.pi_pos.le
    harmonicRepairedField harmonicHistory harmonicHistory pts harmonicHistory ptsHist
    isConstantDelaySolOn_harmonicRepaired hpts hptsH fun _ ↦ rfl

/-- **Zero segmented physics loss (Repair B)**: under the alternative history/solution
`harmonicAltSolution` (`5 cos t - 3 sin t`) and the literal vector field `harmonicLiteralField`,
`totalDDEPINNLoss` vanishes identically for any `1000` interior points per segment and `600`
history points. -/
theorem totalDDEPINNLoss_harmonicLiteral_alt_eq_zero
    (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) :
    totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicLiteralField Real.pi
      harmonicAltSolution pts harmonicAltSolution ptsHist (fun _ ↦ harmonicAltSolution) = 0 :=
  totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn harmonicPartition 2.5 1 2 Real.pi_pos.le
    harmonicLiteralField harmonicAltSolution harmonicAltSolution pts harmonicAltSolution ptsHist
    isConstantDelaySolOn_harmonicLiteral_alt hpts hptsH fun _ ↦ rfl

/-- **Global optimality (Repair B)**: replicating `harmonicAltSolution` across all `4` segments
is a global minimizer (`IsMinOn ... Set.univ`) of `totalDDEPINNLoss` for the literal field
`harmonicLiteralField` with history `harmonicAltSolution`. -/
theorem isMinOn_totalDDEPINNLoss_harmonicLiteral_alt
    (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) :
    IsMinOn
      (totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicLiteralField Real.pi
        harmonicAltSolution pts harmonicAltSolution ptsHist)
      Set.univ (fun _ ↦ harmonicAltSolution) :=
  isMinOn_totalDDEPINNLoss_of_isConstantDelaySolOn harmonicPartition
    (by norm_num) (by norm_num) (by norm_num) Real.pi_pos.le
    harmonicLiteralField harmonicAltSolution harmonicAltSolution pts harmonicAltSolution ptsHist
    isConstantDelaySolOn_harmonicLiteral_alt hpts hptsH fun _ ↦ rfl

/-- **Non-segmented baseline (`K = 1`)**: on `harmonicNonSegPartition`, `totalDDEPINNLoss`
coincides with `NeuralNetwork.pinnLoss` and vanishes identically on `harmonicHistory` for
`harmonicRepairedField`. -/
theorem totalDDEPINNLoss_harmonicRepaired_nonSegmented_eq_zero
    {ι : Fin 1 → Type*} [∀ k, Fintype (ι k)] {ιH : Type*} [Fintype ιH]
    (pts : ∀ k : Fin 1, ι k → ℝ) (ptsHist : ιH → ℝ)
    (hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20)
    (hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) :
    totalDDEPINNLoss harmonicNonSegPartition 2.5 1 2 harmonicRepairedField Real.pi
        harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) =
      pinnLoss 2.5 1 (ddeDerivOperator harmonicRepairedField Real.pi harmonicHistory) 0 id
        harmonicHistory (pts 0) ptsHist
        (assembledPredictor harmonicNonSegPartition harmonicHistory (fun _ ↦ harmonicHistory)) ∧
    totalDDEPINNLoss harmonicNonSegPartition 2.5 1 2 harmonicRepairedField Real.pi
      harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) = 0 := by
  refine ⟨totalDDEPINNLoss_K_one_eq_pinnLoss harmonicNonSegPartition 2.5 1 2
    harmonicRepairedField Real.pi harmonicHistory pts harmonicHistory ptsHist _, ?_⟩
  exact totalDDEPINNLoss_eq_zero_of_isConstantDelaySolOn harmonicNonSegPartition 2.5 1 2
    Real.pi_pos.le harmonicRepairedField harmonicHistory harmonicHistory pts harmonicHistory
    ptsHist isConstantDelaySolOn_harmonicRepaired hpts hptsH fun _ ↦ rfl

/-- **Positive loss under literal equation**: on any `4`-segment `1000`-point collocation grid
sampling `π / 2`, the claimed curve `harmonicHistory` incurs strictly positive `totalDDEPINNLoss`
for the literal field `harmonicLiteralField`. -/
theorem totalDDEPINNLoss_harmonicLiteral_claimed_pos_of_mem
    (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ)
    {k₀ : Fin 4} {j₀ : Fin 1000} (hmem : pts k₀ j₀ = Real.pi / 2) :
    0 < totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicLiteralField Real.pi
      harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) := by
  have hnn : 0 ≤ totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicLiteralField Real.pi
      harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) :=
    totalDDEPINNLoss_nonneg harmonicPartition (by norm_num) (by norm_num) (by norm_num)
      harmonicLiteralField Real.pi harmonicHistory pts harmonicHistory ptsHist _
  refine lt_of_le_of_ne hnn fun hzero ↦ ?_
  have heq_iff := (totalDDEPINNLoss_eq_zero_iff harmonicPartition
    (by norm_num : (0 : ℝ) < 2.5) (by norm_num : (0 : ℝ) < 1) (by norm_num : (0 : ℝ) < 2)
    harmonicLiteralField Real.pi harmonicHistory pts harmonicHistory ptsHist
    (fun _ ↦ harmonicHistory)).mp hzero.symm
  have hpoint := heq_iff.1 k₀ j₀
  have hasm : assembledPredictor harmonicPartition harmonicHistory (fun _ ↦ harmonicHistory) =
      harmonicHistory := assembledPredictor_eq_const harmonicPartition _ _ fun _ _ ↦ rfl
  have hsw : historySwitch harmonicHistory harmonicHistory Real.pi (Real.pi / 2) =
      harmonicHistory (Real.pi / 2 - Real.pi) :=
    historySwitch_eq_history harmonicHistory harmonicHistory (by linarith [Real.pi_pos])
  rw [hasm, hmem, hsw] at hpoint
  have hres := harmonicLiteral_claimed_residual_at_half_pi.2
  rw [hpoint, sub_self] at hres
  norm_num at hres

/-- Non-vacuity witness: there exist valid interior collocation grids `pts : Fin 4 → Fin 1000 → ℝ`
and history grids `ptsHist : Fin 600 → ℝ` on which `harmonicHistory` incurs strictly positive
`totalDDEPINNLoss` for the literal field `harmonicLiteralField` while achieving zero loss for
`harmonicRepairedField`. -/
theorem exists_pts_totalDDEPINNLoss_harmonicLiteral_claimed_pos :
    ∃ (pts : Fin 4 → Fin 1000 → ℝ) (ptsHist : Fin 600 → ℝ),
      (∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20) ∧
      (∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0) ∧
      0 < totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicLiteralField Real.pi
        harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) ∧
      totalDDEPINNLoss harmonicPartition 2.5 1 2 harmonicRepairedField Real.pi
        harmonicHistory pts harmonicHistory ptsHist (fun _ ↦ harmonicHistory) = 0 := by
  let pts : Fin 4 → Fin 1000 → ℝ := fun _ _ ↦ Real.pi / 2
  let ptsHist : Fin 600 → ℝ := fun _ ↦ 0
  have hpts : ∀ k j, pts k j ∈ Set.Ioo (0 : ℝ) 20 := fun _ _ ↦
    ⟨by positivity, show Real.pi / 2 < 20 by linarith [Real.pi_le_four]⟩
  have hptsH : ∀ i, ptsHist i ∈ Set.Icc (-Real.pi) 0 := fun _ ↦
    ⟨neg_nonpos.mpr Real.pi_pos.le, le_rfl⟩
  refine ⟨pts, ptsHist, hpts, hptsH,
    totalDDEPINNLoss_harmonicLiteral_claimed_pos_of_mem pts ptsHist (k₀ := 0) (j₀ := 0) rfl,
    totalDDEPINNLoss_harmonicRepaired_eq_zero pts ptsHist hpts hptsH⟩

/-- Benchmark evaluation inequality: on any nonempty finite grid `ptsEval : Fin N → ℝ`, any
predictor `yPred` satisfies `ddeMAE ≤ ddeRMSE` against the analytic curve `harmonicHistory`. -/
theorem ddeMAE_le_ddeRMSE_harmonic {N : ℕ} [NeZero N] (yPred : ℝ → ℝ) (ptsEval : Fin N → ℝ) :
    ddeMAE (fun i ↦ yPred (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) ≤
      ddeRMSE (fun i ↦ yPred (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) :=
  ddeMAE_le_ddeRMSE _ _

/-- Any exact solution `u` on `[-π, 20]` of the repaired problem `harmonicRepairedField` attains
zero `ddeMAE` and zero `ddeRMSE` against `harmonicHistory` on every evaluation grid in
`[-π, 20]`. -/
theorem ddeMetrics_harmonicRepaired_eq_zero {N : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20 harmonicRepairedField harmonicHistory u)
    (ptsEval : Fin N → ℝ) (hpts : ∀ i, ptsEval i ∈ Set.Icc (-Real.pi) 20) :
    ddeMAE (fun i ↦ u (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) = 0 ∧
      ddeRMSE (fun i ↦ u (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) = 0 := by
  have heq : (fun i ↦ u (ptsEval i)) = (fun i ↦ harmonicHistory (ptsEval i)) := by
    ext i
    exact eqOn_harmonicHistory_of_isConstantDelaySolOn_repaired hu (hpts i)
  rw [heq, ddeMAE_self, ddeRMSE_self]
  exact ⟨rfl, rfl⟩

/-- Any exact solution `u` on `[-π, 20]` of the literal DDE `harmonicLiteralField` with history
`harmonicHistory` incurs strictly positive `ddeMAE` and `ddeRMSE` against `harmonicHistory` on
any evaluation grid containing `π / 2`. -/
theorem ddeMetrics_harmonicLiteral_pos_of_mem {N : ℕ} {u : ℝ → ℝ}
    (hu : ODE.IsConstantDelaySolOn Real.pi 20 harmonicLiteralField harmonicHistory u)
    {ptsEval : Fin N → ℝ} {i₀ : Fin N} (hi₀ : ptsEval i₀ = Real.pi / 2) :
    0 < ddeMAE (fun i ↦ u (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) ∧
      0 < ddeRMSE (fun i ↦ u (ptsEval i)) (fun i ↦ harmonicHistory (ptsEval i)) := by
  have hne : (fun i ↦ u (ptsEval i)) ≠ (fun i ↦ harmonicHistory (ptsEval i)) := by
    intro hfun
    have hval := congrFun hfun i₀
    rw [hi₀] at hval
    exact (literalSol_half_pi_eq_neg_three hu).2 hval
  refine ⟨lt_of_le_of_ne (ddeMAE_nonneg _ _) ?_, lt_of_le_of_ne (ddeRMSE_nonneg _ _) ?_⟩
  · intro h0
    exact hne ((ddeMAE_eq_zero_iff _ _).mp h0.symm)
  · intro h0
    exact hne ((ddeRMSE_eq_zero_iff _ _).mp h0.symm)

end SegmentedTrialPINNBenchmark

end SegmentedTrialPINN
