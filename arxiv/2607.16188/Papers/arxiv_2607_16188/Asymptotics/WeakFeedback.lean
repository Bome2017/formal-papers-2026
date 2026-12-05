module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pearson W. Miller, "Optimal control of
   symmetry-breaking dynamics near criticality", arXiv:2607.16188,
   https://arxiv.org/abs/2607.16188. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2607_16188.Asymptotics.WeakCenterManifold
public import Papers.arxiv_2607_16188.Asymptotics.WeakRegime
public import Papers.arxiv_2607_16188.Bifurcations
public import Papers.arxiv_2607_16188.Formulation

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Weak-Regime Level-Set Feedback and Freidlin–Wentzell Correspondence

Formalization of Section 3.3 (`\label{sec:weak_regime}`, Part 6: Eqs. 268–288 and Remark
`\label{rem:FW}`, lines 266–317) of Pearson W. Miller, *"Optimal control of symmetry-breaking
dynamics near criticality"* (`arXiv:2607.16188`), under standard Lean axioms.

## Main declarations

- **Reduced Hamiltonian conservation (Eq. 268)**: `hasDerivAt_weakReducedHam_Q`,
  `hasDerivAt_weakReducedHam_A`, `hasDerivAt_weakReducedHam_along_traj`,
  `weakReducedHam_const_on_Icc`.
- **Level-set feedback laws (Eqs. 272, 277–278)**: `weakDiscriminant`, `weakFeedbackPlus`,
  `weakFeedbackMinus`, `weakFeedbackControl`, `weakReducedHam_eq_iff_feedback`,
  `weakFeedbackPlus_add_minus`, `weakFeedbackPlus_mul_minus`, `weak_costate_eq274_expansion`,
  `weak_feedback_control_law_eq278`.
- **Large-`ζ̃` and `E → 0` intermediate-regime recovery (Eqs. 286, 288)**: `weakFeedbackAsymp`,
  `tendsto_weakFeedbackPlus_div_sqrt_atTop`, `tendsto_weakFeedbackMinus_div_sqrt_atTop`,
  `tendsto_weakFeedbackPlus_asymp_ratio_atTop`, `tendsto_weakFeedbackMinus_asymp_ratio_atTop`,
  `tendsto_eq286_energy_zero`, `eq288_intermediate_riccati_root`.
- **Freidlin–Wentzell large-deviation correspondence (`rem:FW`, lines 291–317)**:
  `freidlinWentzellAction`, `freidlinWentzellHam`,
  `weakReducedHam_eq_freidlinWentzellHam_add_tilt`, `weakReducedHam_zero_eq_freidlinWentzellHam`,
  `weakCenterManifoldBolza_zero_eq_freidlinWentzellAction`, `weak_untilted_ode_iff_fw_ham`,
  `weak_tilted_costate_diff_fw`, `freidlinWentzellAction_anti_drift_eq`.

## Source correspondence

- `sec3_asymptotics.tex` Section 3.3 (`\label{sec:weak_regime}`, lines 266–317): Eq. (268),
  Eq. (272), Eqs. (277)–(278), Eqs. (286)–(288), and Remark `\label{rem:FW}`.
-/

public section

open Filter MeasureTheory Set Topology
open scoped ContDiff RealInnerProductSpace

namespace Papers.arxiv_2607_16188

/-! ### 1. Reduced Hamiltonian Conservation Along Extremals (Eq. 268) -/

section ReducedHamiltonianConservation

/-- Partial derivative `∂H_reduced / ∂Q = μ A + ν A³ - β_c Q` gives the state ODE Eq. (231). -/
lemma hasDerivAt_weakReducedHam_Q (μ ν β_c zetaTilde A_star A Q : ℝ) :
    HasDerivAt (fun q ↦ weakReducedHam μ ν β_c zetaTilde A_star A q)
      (μ * A + ν * A ^ 3 - β_c * Q) Q := by
  have hq : HasDerivAt (fun q : ℝ ↦
      (zetaTilde / 2) * (A - A_star) ^ 2 - (β_c / 2) * q ^ 2 + q * (μ * A + ν * A ^ 3))
      (0 - (β_c / 2) * (2 * Q) + 1 * (μ * A + ν * A ^ 3)) Q := by
    refine (((hasDerivAt_const Q _).sub
      (((hasDerivAt_pow 2 Q).const_mul (β_c / 2)))).add
      ((hasDerivAt_id' Q).mul_const (μ * A + ν * A ^ 3))).congr_deriv ?_
    ring
  refine hq.congr_deriv (by ring) |>.congr_of_eventuallyEq (Eventually.of_forall fun q ↦ ?_)
  dsimp only
  rw [weakReducedHam_def]

/-- Negative partial derivative `-∂H_reduced / ∂A = ζ̃ (A* - A) - 3 ν A² Q - μ Q` gives Eq. (232).
-/
lemma hasDerivAt_weakReducedHam_A (μ ν β_c zetaTilde A_star A Q : ℝ) :
    HasDerivAt (fun a ↦ weakReducedHam μ ν β_c zetaTilde A_star a Q)
      (-(zetaTilde * (A_star - A) - 3 * ν * A ^ 2 * Q - μ * Q)) A := by
  have h1 := (((hasDerivAt_id' A).sub_const A_star).fun_pow 2).const_mul (zetaTilde / 2)
  have h2 := (((hasDerivAt_id' A).const_mul μ).add
    (((hasDerivAt_pow 3 A).const_mul ν))).const_mul Q
  have ha := (h1.sub_const ((β_c / 2) * Q ^ 2)).add h2
  refine ha.congr_deriv (by norm_num; ring) |>.congr_of_eventuallyEq
    (Eventually.of_forall fun a ↦ ?_)
  simp only [Pi.add_apply]
  rw [weakReducedHam_def]

/-- Along any solution `(A, Q)` of Eqs. (231)–(232) with constant target `A_star`, the reduced
Hamiltonian `weakReducedHam` has zero derivative (Eq. 268). -/
theorem hasDerivAt_weakReducedHam_along_traj {μ ν β_c zetaTilde A_star : ℝ}
    {A Q : ℝ → ℝ} {tau : ℝ}
    (hA : HasDerivAt A (μ * A tau + ν * A tau ^ 3 - β_c * Q tau) tau)
    (hQ : HasDerivAt Q (zetaTilde * (A_star - A tau) -
      3 * ν * A tau ^ 2 * Q tau - μ * Q tau) tau) :
    HasDerivAt (fun t ↦ weakReducedHam μ ν β_c zetaTilde A_star (A t) (Q t)) 0 tau := by
  have h1 := (((hA.sub_const A_star).fun_pow 2).const_mul (zetaTilde / 2))
  have h2 := ((hQ.fun_pow 2).const_mul (β_c / 2))
  have h3 := hQ.mul ((hA.const_mul μ).add ((hA.fun_pow 3).const_mul ν))
  refine ((h1.sub h2).add h3).congr_deriv ?_ |>.congr_of_eventuallyEq
    (Eventually.of_forall fun t ↦ ?_)
  · norm_num; ring
  · simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply]
    rw [weakReducedHam_def]

/-- Conservation of `weakReducedHam` along any trajectory of Eqs. (231)–(232) on `[a, b]`
with constant target `A_star`. -/
theorem weakReducedHam_const_on_Icc {μ ν β_c zetaTilde A_star a b : ℝ} {A Q : ℝ → ℝ}
    (hode : ∀ tau ∈ Icc a b,
      HasDerivAt A (μ * A tau + ν * A tau ^ 3 - β_c * Q tau) tau ∧
      HasDerivAt Q (zetaTilde * (A_star - A tau) - 3 * ν * A tau ^ 2 * Q tau - μ * Q tau) tau)
    {tau : ℝ} (htau : tau ∈ Icc a b) :
    weakReducedHam μ ν β_c zetaTilde A_star (A tau) (Q tau) =
      weakReducedHam μ ν β_c zetaTilde A_star (A a) (Q a) := by
  obtain rfl | hlt := eq_or_lt_of_le htau.1
  · rfl
  let f : ℝ → ℝ := fun t ↦ weakReducedHam μ ν β_c zetaTilde A_star (A t) (Q t)
  have hder : ∀ t ∈ Icc a tau, HasDerivAt f 0 t := fun t ht ↦
    hasDerivAt_weakReducedHam_along_traj (hode t ⟨ht.1, ht.2.trans htau.2⟩).1
      (hode t ⟨ht.1, ht.2.trans htau.2⟩).2
  obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope f (fun _ ↦ 0) hlt
    (fun t ht ↦ (hder t ht).continuousAt.continuousWithinAt) fun t ht ↦ hder t ⟨ht.1.le, ht.2.le⟩
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr hlt.ne'))

end ReducedHamiltonianConservation

/-! ### 2. Level-Set Feedback Laws `Q_±(A, E)` and `u_±(A, E)` (Eqs. 272–278) -/

section LevelSetFeedback

/-- Discriminant `(μ A + ν A³)² + β_c (ζ̃ (A - A*)² - 2 E)` under the radical in Eq. (272). -/
@[expose] noncomputable def weakDiscriminant (μ ν β_c zetaTilde A_star A E : ℝ) : ℝ :=
  (μ * A + ν * A ^ 3) ^ 2 + β_c * (zetaTilde * (A - A_star) ^ 2 - 2 * E)

lemma weakDiscriminant_def (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakDiscriminant μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3) ^ 2 + β_c * (zetaTilde * (A - A_star) ^ 2 - 2 * E) := rfl

@[simp, grind =]
lemma weakDiscriminant_apply (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakDiscriminant μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3) ^ 2 + β_c * (zetaTilde * (A - A_star) ^ 2 - 2 * E) := rfl

/-- Upper level-set costate branch `Q₊(A, E)` from Eq. (272). -/
@[expose] noncomputable def weakFeedbackPlus (μ ν β_c zetaTilde A_star A E : ℝ) : ℝ :=
  (μ * A + ν * A ^ 3 + Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c

lemma weakFeedbackPlus_def (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakFeedbackPlus μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3 + Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c :=
  rfl

@[simp, grind =]
lemma weakFeedbackPlus_apply (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakFeedbackPlus μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3 + Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c :=
  rfl

/-- Lower level-set costate branch `Q₋(A, E)` from Eq. (272). -/
@[expose] noncomputable def weakFeedbackMinus (μ ν β_c zetaTilde A_star A E : ℝ) : ℝ :=
  (μ * A + ν * A ^ 3 - Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c

lemma weakFeedbackMinus_def (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakFeedbackMinus μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3 - Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c :=
  rfl

@[simp, grind =]
lemma weakFeedbackMinus_apply (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakFeedbackMinus μ ν β_c zetaTilde A_star A E =
      (μ * A + ν * A ^ 3 - Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c :=
  rfl

/-- Leading-order weak-regime feedback control law `u = -ε^{3/2} Q_±(A, E) B₀† w_c`
from Eq. (278). -/
@[expose] noncomputable def weakFeedbackControl {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) (μ ν β_c zetaTilde A_star A E eps : ℝ)
    (plusBranch : Bool) : EuclideanSpace ℝ (Fin m) :=
  -((eps * Real.sqrt eps) *
    (if plusBranch then weakFeedbackPlus μ ν β_c zetaTilde A_star A E
     else weakFeedbackMinus μ ν β_c zetaTilde A_star A E)) • (controlJacobianAtOrigin r).adjoint w_c

lemma weakFeedbackControl_apply {n m : ℕ}
    (r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n))
    (w_c : EuclideanSpace ℝ (Fin n)) (μ ν β_c zetaTilde A_star A E eps : ℝ)
    (plusBranch : Bool) :
    weakFeedbackControl r w_c μ ν β_c zetaTilde A_star A E eps plusBranch =
      -((eps * Real.sqrt eps) *
        (if plusBranch then weakFeedbackPlus μ ν β_c zetaTilde A_star A E
         else weakFeedbackMinus μ ν β_c zetaTilde A_star A E)) •
        (controlJacobianAtOrigin r).adjoint w_c := rfl

private lemma weakReducedHam_sq_sub_disc (μ ν β_c zetaTilde A_star A Q E : ℝ) :
    (β_c * Q - (μ * A + ν * A ^ 3)) ^ 2 - weakDiscriminant μ ν β_c zetaTilde A_star A E =
      -2 * β_c * (weakReducedHam μ ν β_c zetaTilde A_star A Q - E) := by
  rw [weakDiscriminant_apply, weakReducedHam_def]
  ring

/-- **Exact energy-level characterization (Eq. 272)**: for `β_c ≠ 0`, `H_reduced(A, Q) = E` holds
if and only if `weakDiscriminant ≥ 0` and `Q = Q₊(A, E)` or `Q = Q₋(A, E)`. -/
theorem weakReducedHam_eq_iff_feedback {μ ν β_c zetaTilde A_star A Q E : ℝ} (hβ : β_c ≠ 0) :
    weakReducedHam μ ν β_c zetaTilde A_star A Q = E ↔
      0 ≤ weakDiscriminant μ ν β_c zetaTilde A_star A E ∧
        (Q = weakFeedbackPlus μ ν β_c zetaTilde A_star A E ∨
          Q = weakFeedbackMinus μ ν β_c zetaTilde A_star A E) := by
  let D := weakDiscriminant μ ν β_c zetaTilde A_star A E
  have hsq : -2 * β_c * (weakReducedHam μ ν β_c zetaTilde A_star A Q - E) =
      (β_c * Q - (μ * A + ν * A ^ 3)) ^ 2 - D :=
    (weakReducedHam_sq_sub_disc μ ν β_c zetaTilde A_star A Q E).symm
  constructor
  · intro hE
    have hD_eq : (β_c * Q - (μ * A + ν * A ^ 3)) ^ 2 = D := by
      have h0 := hsq
      rw [hE, sub_self, mul_zero] at h0
      linarith
    have hD_nn : 0 ≤ D := hD_eq ▸ sq_nonneg _
    have hsqrt : (β_c * Q - (μ * A + ν * A ^ 3)) ^ 2 = Real.sqrt D ^ 2 := by
      rw [hD_eq, Real.sq_sqrt hD_nn]
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsqrt with hpos | hneg
    · refine ⟨hD_nn, Or.inl ?_⟩
      rw [weakFeedbackPlus_apply]
      field_simp [hβ]
      linarith
    · refine ⟨hD_nn, Or.inr ?_⟩
      rw [weakFeedbackMinus_apply]
      field_simp [hβ]
      linarith
  · rintro ⟨hD_nn, rfl | rfl⟩
    · have h0 : -2 * β_c *
          (weakReducedHam μ ν β_c zetaTilde A_star A
            (weakFeedbackPlus μ ν β_c zetaTilde A_star A E) - E) = 0 := by
        rw [hsq, weakFeedbackPlus_apply]
        have hmul : β_c * ((μ * A + ν * A ^ 3 + Real.sqrt D) / β_c) =
            μ * A + ν * A ^ 3 + Real.sqrt D := mul_div_cancel₀ _ hβ
        rw [hmul, add_sub_cancel_left, Real.sq_sqrt hD_nn, sub_self]
      have hfac : -2 * β_c ≠ 0 := mul_ne_zero (by norm_num) hβ
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac)
    · have h0 : -2 * β_c *
          (weakReducedHam μ ν β_c zetaTilde A_star A
            (weakFeedbackMinus μ ν β_c zetaTilde A_star A E) - E) = 0 := by
        rw [hsq, weakFeedbackMinus_apply]
        have hmul : β_c * ((μ * A + ν * A ^ 3 - Real.sqrt D) / β_c) =
            μ * A + ν * A ^ 3 - Real.sqrt D := mul_div_cancel₀ _ hβ
        rw [hmul, sub_sub_cancel_left, neg_sq, Real.sq_sqrt hD_nn, sub_self]
      have hfac : -2 * β_c ≠ 0 := mul_ne_zero (by norm_num) hβ
      exact sub_eq_zero.mp ((mul_eq_zero.mp h0).resolve_left hfac)

/-- Vieta sum of the two level-set feedback branches `Q₊(A, E) + Q₋(A, E)`. -/
lemma weakFeedbackPlus_add_minus (μ ν β_c zetaTilde A_star A E : ℝ) :
    weakFeedbackPlus μ ν β_c zetaTilde A_star A E +
        weakFeedbackMinus μ ν β_c zetaTilde A_star A E =
      2 * (μ * A + ν * A ^ 3) / β_c := by
  simp only [weakFeedbackPlus_apply, weakFeedbackMinus_apply]
  ring

/-- Vieta product of the two level-set feedback branches `Q₊(A, E) * Q₋(A, E)`. -/
lemma weakFeedbackPlus_mul_minus {μ ν β_c zetaTilde A_star A E : ℝ} (hβ : β_c ≠ 0)
    (hD : 0 ≤ weakDiscriminant μ ν β_c zetaTilde A_star A E) :
    weakFeedbackPlus μ ν β_c zetaTilde A_star A E *
        weakFeedbackMinus μ ν β_c zetaTilde A_star A E =
      (2 * E - zetaTilde * (A - A_star) ^ 2) / β_c := by
  rw [weakFeedbackPlus_apply, weakFeedbackMinus_apply]
  have hsq : Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E) ^ 2 =
      weakDiscriminant μ ν β_c zetaTilde A_star A E := Real.sq_sqrt hD
  have hdiff : ((μ * A + ν * A ^ 3 +
        Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c) *
      ((μ * A + ν * A ^ 3 -
        Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E)) / β_c) =
      ((μ * A + ν * A ^ 3) ^ 2 -
        Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E) ^ 2) / β_c ^ 2 := by
    ring
  rw [hdiff, hsq, weakDiscriminant_apply]
  field_simp [hβ]
  ring

/-- **Physical costate expansion (Eq. 274)**: multiplying `q_ε = ε^{1/2} q₁ + ε q₂ + ε^{3/2} q₃ +
O(ε²)` by `ε` gives `p_ε = ε^{3/2} q₁ + O(ε²)`. -/
theorem weak_costate_eq274_expansion {n : ℕ}
    {q_eps : ℝ → EuclideanSpace ℝ (Fin n)} {q₁ q₂ q₃ : EuclideanSpace ℝ (Fin n)}
    (hq_exp : (fun eps ↦ q_eps eps -
        (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2) :
    (fun eps ↦ eps • q_eps eps - (eps * Real.sqrt eps) • q₁)
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  have hsplit : (fun eps ↦ eps • q_eps eps - (eps * Real.sqrt eps) • q₁) =
      fun eps ↦ eps • (q_eps eps -
          (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃)) +
        (eps ^ 2) • q₂ + (eps ^ 2 * Real.sqrt eps) • q₃ := by
    ext eps : 1
    simp only [smul_sub, smul_add, smul_smul, pow_two, mul_assoc]
    abel
  rw [hsplit]
  have h1 : (fun eps ↦ eps • (q_eps eps -
      (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃)))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    have hmul : (fun eps ↦ eps • (q_eps eps -
        (Real.sqrt eps • q₁ + eps • q₂ + (eps * Real.sqrt eps) • q₃)))
        =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps * eps ^ 2 :=
      (Asymptotics.isBigO_refl (fun eps : ℝ ↦ eps) (𝓝[≥] (0 : ℝ))).smul hq_exp
    have hid : (fun eps : ℝ ↦ eps * eps ^ 2) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
      Asymptotics.IsBigO.of_bound 1 (by
        filter_upwards [Icc_mem_nhdsGE (one_pos : (0 : ℝ) < 1)] with eps heps
        rw [norm_mul, one_mul, Real.norm_of_nonneg heps.1]
        exact mul_le_of_le_one_left (norm_nonneg _) heps.2)
    exact hmul.trans hid
  have h2 : (fun eps : ℝ ↦ (eps ^ 2) • q₂) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
    Asymptotics.IsBigO.of_bound ‖q₂‖ (Eventually.of_forall fun eps ↦ by
      rw [norm_smul, mul_comm])
  have h3 : (fun eps : ℝ ↦ (eps ^ 2 * Real.sqrt eps) • q₃) =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 :=
    Asymptotics.IsBigO.of_bound ‖q₃‖ (by
      filter_upwards [Icc_mem_nhdsGE (one_pos : (0 : ℝ) < 1)] with eps heps
      rw [norm_smul, norm_mul, Real.norm_of_nonneg (sq_nonneg eps),
        Real.norm_of_nonneg (Real.sqrt_nonneg eps)]
      have hsq_le : Real.sqrt eps ≤ 1 := by
        calc Real.sqrt eps ≤ Real.sqrt 1 := Real.sqrt_le_sqrt heps.2
          _ = 1 := Real.sqrt_one
      calc (eps ^ 2 * Real.sqrt eps) * ‖q₃‖
          ≤ (eps ^ 2 * 1) * ‖q₃‖ := mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hsq_le (sq_nonneg eps)) (norm_nonneg q₃)
        _ = ‖q₃‖ * eps ^ 2 := by rw [mul_one, mul_comm])
  exact (h1.add h2).add h3

/-- **Level-set asymptotic feedback law (Eq. 278)**: along any weak-regime asymptotic hierarchy
solution with constant target `A_star`, `(A τ, Q τ)` preserves the energy level
`E = weakReducedHam ... (A 0) (Q 0)`, satisfies `0 ≤ weakDiscriminant`, and yields
`p_ε = ε^{3/2} Q w_c + O(ε²)` and `u_ε = weakFeedbackControl ... + O(ε²)` on the branch
matching `Q τ`. -/
theorem weak_feedback_control_law_eq278 {n m : ℕ} [NeZero n]
    {r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin m) → ℝ → EuclideanSpace ℝ (Fin n)}
    (hr0 : r 0 0 0 = 0)
    (hr4 : ContDiffAt ℝ 4 (fun z : EuclideanSpace ℝ (Fin n) × EuclideanSpace ℝ (Fin m) × ℝ ↦
      r z.1 z.2.1 z.2.2) 0)
    {c_ss : ℝ → EuclideanSpace ℝ (Fin n)} {v_c w_c : EuclideanSpace ℝ (Fin n)}
    (hcrit : IsCriticalJacobian r c_ss v_c w_c)
    (hquad : inner ℝ w_c (secondStateDerivAtOrigin r v_c v_c) = 0)
    (hpe : inner ℝ w_c (paramDerivAtOrigin r) = 0)
    (hctrl : IsCriticalControllable r w_c)
    {zetaTilde T_tau A_star_val : ℝ}
    {c_eps q_eps c_star_eps dc_eps dq_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin n)}
    {u_eps : ℝ → ℝ → EuclideanSpace ℝ (Fin m)}
    {c₁ c₂ c₃ q₁ q₂ q₃ c_star₁ dc₁ dq₁ : ℝ → EuclideanSpace ℝ (Fin n)}
    {u₁ u₂ u₃ : ℝ → EuclideanSpace ℝ (Fin m)}
    (hc_star_const : ∀ tau ∈ Icc 0 T_tau, inner ℝ v_c (c_star₁ tau) = A_star_val)
    (hc1_deriv : ∀ tau ∈ Icc 0 T_tau, HasDerivAt c₁ (dc₁ tau) tau)
    (hq1_deriv : ∀ tau ∈ Icc 0 T_tau, HasDerivAt q₁ (dq₁ tau) tau)
    (hc_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ c_eps eps tau -
        (Real.sqrt eps • c₁ tau + eps • c₂ tau + (eps * Real.sqrt eps) • c₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hq_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ q_eps eps tau -
        (Real.sqrt eps • q₁ tau + eps • q₂ tau + (eps * Real.sqrt eps) • q₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hu_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ u_eps eps tau -
        (Real.sqrt eps • u₁ tau + eps • u₂ tau + (eps * Real.sqrt eps) • u₃ tau))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2)
    (hcs_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ c_star_eps eps tau - Real.sqrt eps • c_star₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (hdc_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ dc_eps eps tau - Real.sqrt eps • dc₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (hdq_exp : ∀ tau ∈ Icc 0 T_tau,
      (fun eps ↦ dq_eps eps tau - Real.sqrt eps • dq₁ tau) =O[𝓝[≥] (0 : ℝ)] id)
    (heq184 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps • dc_eps eps tau = r (c_eps eps tau) (u_eps eps tau) eps)
    (heq185 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      eps • dq_eps eps tau = -(eps * zetaTilde) • (c_eps eps tau - c_star_eps eps tau) -
        (fderiv ℝ (fun x ↦ r x (u_eps eps tau) eps) (c_eps eps tau)).adjoint (q_eps eps tau))
    (heq186 : ∀ tau ∈ Icc 0 T_tau, ∀ᶠ eps in 𝓝[>] (0 : ℝ),
      u_eps eps tau +
        eps • (fderiv ℝ (fun v ↦ r (c_eps eps tau) v eps) (u_eps eps tau)).adjoint (q_eps eps tau)
          = 0) :
    let A : ℝ → ℝ := fun tau ↦ inner ℝ w_c (c₁ tau)
    let Q : ℝ → ℝ := fun tau ↦ inner ℝ v_c (q₁ tau)
    let μ := centerManifoldMu r v_c w_c
    let ν := centerManifoldNu r v_c w_c
    let β_c := criticalControlCoupling r w_c
    let E := weakReducedHam μ ν β_c zetaTilde A_star_val (A 0) (Q 0)
    ∀ tau ∈ Icc 0 T_tau,
      weakReducedHam μ ν β_c zetaTilde A_star_val (A tau) (Q tau) = E ∧
      0 ≤ weakDiscriminant μ ν β_c zetaTilde A_star_val (A tau) E ∧
      (fun eps ↦ eps • q_eps eps tau - (eps * Real.sqrt eps) • (Q tau • w_c))
        =O[𝓝[≥] (0 : ℝ)] (fun eps ↦ eps ^ 2) ∧
      ∃ plusBranch : Bool,
        Q tau = (if plusBranch then weakFeedbackPlus μ ν β_c zetaTilde A_star_val (A tau) E
          else weakFeedbackMinus μ ν β_c zetaTilde A_star_val (A tau) E) ∧
        (fun eps ↦ u_eps eps tau -
          weakFeedbackControl r w_c μ ν β_c zetaTilde A_star_val (A tau) E eps plusBranch)
          =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
  intro A Q μ ν β_c E tau htau
  have hcm := weak_asymptotic_hierarchy_center_manifold hr0 hr4 hcrit hquad hpe hc1_deriv hq1_deriv
    hc_exp hq_exp hu_exp hcs_exp hdc_exp hdq_exp heq184 heq185 heq186
  have hode : ∀ t ∈ Icc 0 T_tau,
      HasDerivAt A (μ * A t + ν * A t ^ 3 - β_c * Q t) t ∧
      HasDerivAt Q (zetaTilde * (A_star_val - A t) - 3 * ν * A t ^ 2 * Q t - μ * Q t) t := by
    intro t ht
    obtain ⟨_, _, _, _, _, hAd, hQd⟩ := hcm t ht
    dsimp only at hAd hQd
    rw [hc_star_const t ht] at hQd
    exact ⟨hAd, hQd⟩
  have hE : weakReducedHam μ ν β_c zetaTilde A_star_val (A tau) (Q tau) = E :=
    weakReducedHam_const_on_Icc hode htau
  have hβ_ne : β_c ≠ 0 := (criticalControlCoupling_pos_of_isCriticalControllable hctrl).ne'
  obtain ⟨hD_nn, hbranch⟩ := (weakReducedHam_eq_iff_feedback hβ_ne).mp hE
  obtain ⟨_, hq1_mode, hu1, hu2, hu3_eq, _, _⟩ := hcm tau htau
  have hp_exp : (fun eps ↦ eps • q_eps eps tau - (eps * Real.sqrt eps) • (Q tau • w_c))
      =O[𝓝[≥] (0 : ℝ)] fun eps ↦ eps ^ 2 := by
    rw [← hq1_mode]
    exact weak_costate_eq274_expansion (hq_exp tau htau)
  refine ⟨hE, hD_nn, hp_exp, ?_⟩
  rcases hbranch with hplus | hminus
  · refine ⟨true, ?_, ?_⟩
    · simp [hplus]
    · have hu_eq : (fun eps ↦ u_eps eps tau -
          weakFeedbackControl r w_c μ ν β_c zetaTilde A_star_val (A tau) E eps true) =
          fun eps ↦ u_eps eps tau -
            (Real.sqrt eps • u₁ tau + eps • u₂ tau + (eps * Real.sqrt eps) • u₃ tau) := by
        ext eps : 1
        rw [weakFeedbackControl_apply]
        simp only [ite_true, ← hplus, hu1, hu2, hu3_eq, Q, smul_zero, zero_add, smul_neg,
          neg_smul, smul_smul]
      rw [hu_eq]
      exact hu_exp tau htau
  · refine ⟨false, ?_, ?_⟩
    · simp [hminus]
    · have hu_eq : (fun eps ↦ u_eps eps tau -
          weakFeedbackControl r w_c μ ν β_c zetaTilde A_star_val (A tau) E eps false) =
          fun eps ↦ u_eps eps tau -
            (Real.sqrt eps • u₁ tau + eps • u₂ tau + (eps * Real.sqrt eps) • u₃ tau) := by
        ext eps : 1
        rw [weakFeedbackControl_apply]
        simp only [Bool.false_eq_true, ite_false, ← hminus, hu1, hu2, hu3_eq, Q, smul_zero,
          zero_add, smul_neg, neg_smul, smul_smul]
      rw [hu_eq]
      exact hu_exp tau htau

end LevelSetFeedback

/-! ### 3. Large-`ζ̃` and `E → 0` Intermediate-Regime Recovery (Eqs. 286, 288) -/

section LargeZetaLimit

/-- Leading large-`ζ̃` asymptotic approximation `± √(1 / β_c) √(ζ̃ (A - A*)² - 2 E)`
from Eq. (286). -/
@[expose] noncomputable def weakFeedbackAsymp (β_c zetaTilde A_star A E : ℝ) (plusBranch : Bool) :
    ℝ :=
  (if plusBranch then 1 else -1) * Real.sqrt (1 / β_c) *
    Real.sqrt (zetaTilde * (A - A_star) ^ 2 - 2 * E)

lemma weakFeedbackAsymp_apply (β_c zetaTilde A_star A E : ℝ) (plusBranch : Bool) :
    weakFeedbackAsymp β_c zetaTilde A_star A E plusBranch =
      (if plusBranch then 1 else -1) * Real.sqrt (1 / β_c) *
        Real.sqrt (zetaTilde * (A - A_star) ^ 2 - 2 * E) := rfl

private lemma tendsto_sqrt_atTop : Tendsto Real.sqrt atTop atTop := by
  rw [tendsto_atTop_atTop]
  intro b
  refine ⟨max b 0 ^ 2, fun x hx ↦ ?_⟩
  exact (le_max_left b 0).trans
    ((Real.sqrt_sq (le_max_right b 0)).symm.le.trans (Real.sqrt_le_sqrt hx))

private lemma tendsto_sqrt_disc_div_sqrt_atTop (μ ν β_c A_star A E : ℝ)
    (hβ : 0 < β_c) :
    Tendsto (fun zetaTilde ↦
        Real.sqrt (weakDiscriminant μ ν β_c zetaTilde A_star A E) / Real.sqrt zetaTilde)
      atTop (𝓝 (Real.sqrt β_c * |A - A_star|)) := by
  let C : ℝ := (μ * A + ν * A ^ 3) ^ 2 - 2 * β_c * E
  let F : ℝ → ℝ := fun z ↦ β_c * (A - A_star) ^ 2 + C / z
  have hF_lim : Tendsto F atTop (𝓝 (β_c * (A - A_star) ^ 2)) := by
    have hdiv : Tendsto (fun z : ℝ ↦ C / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [F, add_zero] using tendsto_const_nhds.add hdiv
  have hsqrtF : Tendsto (fun z ↦ Real.sqrt (F z)) atTop
      (𝓝 (Real.sqrt (β_c * (A - A_star) ^ 2))) :=
    (Real.continuous_sqrt.continuousAt).tendsto.comp hF_lim
  have hval : Real.sqrt (β_c * (A - A_star) ^ 2) = Real.sqrt β_c * |A - A_star| := by
    rw [Real.sqrt_mul hβ.le, Real.sqrt_sq_eq_abs]
  rw [hval] at hsqrtF
  refine hsqrtF.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hdisc : weakDiscriminant μ ν β_c z A_star A E = z * F z := by
    dsimp only [F, C]
    rw [weakDiscriminant_apply]
    field_simp [hz.ne']
    ring
  rw [hdisc, Real.sqrt_mul hz.le, mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr hz).ne']

/-- **Large-`ζ̃` limit for `Q₊` (Eq. 286)**:
`Q₊(A, E) / √ζ̃ → |A - A*| / √β_c` as `ζ̃ → +∞` (`β_c > 0`). -/
theorem tendsto_weakFeedbackPlus_div_sqrt_atTop (μ ν β_c A_star A E : ℝ) (hβ : 0 < β_c) :
    Tendsto (fun zetaTilde ↦
        weakFeedbackPlus μ ν β_c zetaTilde A_star A E / Real.sqrt zetaTilde)
      atTop (𝓝 (|A - A_star| / Real.sqrt β_c)) := by
  have h1 : Tendsto (fun z : ℝ ↦ (μ * A + ν * A ^ 3) / Real.sqrt z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have h2 := tendsto_sqrt_disc_div_sqrt_atTop μ ν β_c A_star A E hβ
  have hsum := (h1.add h2).div_const β_c
  have hlim : (0 + Real.sqrt β_c * |A - A_star|) / β_c = |A - A_star| / Real.sqrt β_c := by
    have hsq : Real.sqrt β_c * Real.sqrt β_c = β_c := Real.mul_self_sqrt hβ.le
    have hsne : Real.sqrt β_c ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    calc (0 + Real.sqrt β_c * |A - A_star|) / β_c
        = (Real.sqrt β_c * |A - A_star|) / (Real.sqrt β_c * Real.sqrt β_c) := by
          rw [zero_add, hsq]
      _ = |A - A_star| / Real.sqrt β_c := by field_simp [hsne]
  rw [hlim] at hsum
  refine hsum.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [weakFeedbackPlus_apply]
  ring

/-- **Large-`ζ̃` limit for `Q₋` (Eq. 286)**:
`Q₋(A, E) / √ζ̃ → -(|A - A*| / √β_c)` as `ζ̃ → +∞` (`β_c > 0`). -/
theorem tendsto_weakFeedbackMinus_div_sqrt_atTop (μ ν β_c A_star A E : ℝ) (hβ : 0 < β_c) :
    Tendsto (fun zetaTilde ↦
        weakFeedbackMinus μ ν β_c zetaTilde A_star A E / Real.sqrt zetaTilde)
      atTop (𝓝 (-(|A - A_star| / Real.sqrt β_c))) := by
  have h1 : Tendsto (fun z : ℝ ↦ (μ * A + ν * A ^ 3) / Real.sqrt z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_sqrt_atTop
  have h2 := tendsto_sqrt_disc_div_sqrt_atTop μ ν β_c A_star A E hβ
  have hsub := (h1.sub h2).div_const β_c
  have hlim : (0 - Real.sqrt β_c * |A - A_star|) / β_c = -(|A - A_star| / Real.sqrt β_c) := by
    have hsq : Real.sqrt β_c * Real.sqrt β_c = β_c := Real.mul_self_sqrt hβ.le
    have hsne : Real.sqrt β_c ≠ 0 := (Real.sqrt_pos.mpr hβ).ne'
    calc (0 - Real.sqrt β_c * |A - A_star|) / β_c
        = -(Real.sqrt β_c * |A - A_star|) / (Real.sqrt β_c * Real.sqrt β_c) := by
          rw [zero_sub, hsq]
      _ = -(|A - A_star| / Real.sqrt β_c) := by field_simp [hsne]
  rw [hlim] at hsub
  refine hsub.congr' (Eventually.of_forall fun z ↦ ?_)
  dsimp only
  rw [weakFeedbackMinus_apply]
  ring

private lemma tendsto_weakFeedbackAsymp_div_sqrt_atTop (β_c A_star A E : ℝ) (hβ : 0 < β_c)
    (plusBranch : Bool) :
    Tendsto (fun zetaTilde ↦
        weakFeedbackAsymp β_c zetaTilde A_star A E plusBranch / Real.sqrt zetaTilde)
      atTop (𝓝 ((if plusBranch then 1 else -1) * (|A - A_star| / Real.sqrt β_c))) := by
  let F : ℝ → ℝ := fun z ↦ (A - A_star) ^ 2 - (2 * E) / z
  have hF_lim : Tendsto F atTop (𝓝 ((A - A_star) ^ 2)) := by
    have hdiv : Tendsto (fun z : ℝ ↦ (2 * E) / z) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop tendsto_id
    simpa only [F, sub_zero] using tendsto_const_nhds.sub hdiv
  have hsqrtF : Tendsto (fun z ↦ Real.sqrt (F z)) atTop (𝓝 |A - A_star|) := by
    have hc : Tendsto (fun z ↦ Real.sqrt (F z)) atTop (𝓝 (Real.sqrt ((A - A_star) ^ 2))) :=
      (Real.continuous_sqrt.continuousAt).tendsto.comp hF_lim
    rwa [Real.sqrt_sq_eq_abs] at hc
  have hmul := (tendsto_const_nhds (x := (if plusBranch then (1 : ℝ) else -1) *
    Real.sqrt (1 / β_c))).mul hsqrtF
  have hlim : (if plusBranch then (1 : ℝ) else -1) * Real.sqrt (1 / β_c) * |A - A_star| =
      (if plusBranch then 1 else -1) * (|A - A_star| / Real.sqrt β_c) := by
    rw [Real.sqrt_div zero_le_one, Real.sqrt_one]
    ring
  rw [hlim] at hmul
  refine hmul.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hz_eq : z * (A - A_star) ^ 2 - 2 * E = z * F z := by
    dsimp only [F]
    field_simp [hz.ne']
  rw [weakFeedbackAsymp_apply, hz_eq, Real.sqrt_mul hz.le]
  have hsne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  field_simp [hsne]

/-- **Asymptotic equivalence `Q₊(A, E) ~ weakFeedbackAsymp ... true` as `ζ̃ → +∞` (Eq. 286)**:
when `A ≠ A_star` and `β_c > 0`, their ratio tends to `1`. -/
theorem tendsto_weakFeedbackPlus_asymp_ratio_atTop (μ ν β_c A_star A E : ℝ)
    (hβ : 0 < β_c) (hA : A ≠ A_star) :
    Tendsto (fun zetaTilde ↦
        weakFeedbackPlus μ ν β_c zetaTilde A_star A E /
          weakFeedbackAsymp β_c zetaTilde A_star A E true)
      atTop (𝓝 1) := by
  have hnum := tendsto_weakFeedbackPlus_div_sqrt_atTop μ ν β_c A_star A E hβ
  have hden := tendsto_weakFeedbackAsymp_div_sqrt_atTop β_c A_star A E hβ true
  simp only [ite_true, one_mul] at hden
  have hL_ne : |A - A_star| / Real.sqrt β_c ≠ 0 :=
    div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hA)) (Real.sqrt_pos.mpr hβ).ne'
  have hdiv := hnum.div hden hL_ne
  rw [div_self hL_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  dsimp only [Pi.div_apply]
  field_simp [hsne]

/-- **Asymptotic equivalence `Q₋(A, E) ~ weakFeedbackAsymp ... false` as `ζ̃ → +∞` (Eq. 286)**:
when `A ≠ A_star` and `β_c > 0`, their ratio tends to `1`. -/
theorem tendsto_weakFeedbackMinus_asymp_ratio_atTop (μ ν β_c A_star A E : ℝ)
    (hβ : 0 < β_c) (hA : A ≠ A_star) :
    Tendsto (fun zetaTilde ↦
        weakFeedbackMinus μ ν β_c zetaTilde A_star A E /
          weakFeedbackAsymp β_c zetaTilde A_star A E false)
      atTop (𝓝 1) := by
  have hnum := tendsto_weakFeedbackMinus_div_sqrt_atTop μ ν β_c A_star A E hβ
  have hden := tendsto_weakFeedbackAsymp_div_sqrt_atTop β_c A_star A E hβ false
  simp only [Bool.false_eq_true, ite_false, neg_mul, one_mul] at hden
  have hL_ne : -(|A - A_star| / Real.sqrt β_c) ≠ 0 :=
    neg_ne_zero.mpr (div_ne_zero (abs_ne_zero.mpr (sub_ne_zero.mpr hA)) (Real.sqrt_pos.mpr hβ).ne')
  have hdiv := hnum.div hden hL_ne
  rw [div_self hL_ne] at hdiv
  refine hdiv.congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with z hz
  have hsne : Real.sqrt z ≠ 0 := (Real.sqrt_pos.mpr hz).ne'
  dsimp only [Pi.div_apply]
  field_simp [hsne]

/-- **Energy-zero limit of Eq. (286)**: for `0 < β_c` and `0 ≤ ζ̃`, as `E → 0`,
`weakFeedbackAsymp` tends to `± √(ζ̃ / β_c) |A - A*|`. -/
theorem tendsto_eq286_energy_zero (β_c zetaTilde A_star A : ℝ) (hβ : 0 < β_c)
    (hzeta : 0 ≤ zetaTilde) (plusBranch : Bool) :
    Tendsto (fun E ↦ weakFeedbackAsymp β_c zetaTilde A_star A E plusBranch)
      (𝓝 0) (𝓝 ((if plusBranch then 1 else -1) * Real.sqrt (zetaTilde / β_c) * |A - A_star|)) := by
  have harg : Tendsto (fun E ↦ zetaTilde * (A - A_star) ^ 2 - 2 * E) (𝓝 0)
      (𝓝 (zetaTilde * (A - A_star) ^ 2)) := by
    have h0 : Tendsto (fun E : ℝ ↦ 2 * E) (𝓝 0) (𝓝 0) := by
      have hc := (tendsto_const_nhds (x := (2 : ℝ))).mul
        (tendsto_id : Tendsto id (𝓝 (0 : ℝ)) (𝓝 0))
      simpa only [id_eq, mul_zero] using hc
    have hsub := (tendsto_const_nhds (x := zetaTilde * (A - A_star) ^ 2)).sub h0
    rwa [sub_zero] at hsub
  have hsqrt := (Real.continuous_sqrt.continuousAt).tendsto.comp harg
  have hmul := (tendsto_const_nhds (x := (if plusBranch then (1 : ℝ) else -1) *
    Real.sqrt (1 / β_c))).mul hsqrt
  have hlim : (if plusBranch then (1 : ℝ) else -1) * Real.sqrt (1 / β_c) *
      Real.sqrt (zetaTilde * (A - A_star) ^ 2) =
      (if plusBranch then 1 else -1) * Real.sqrt (zetaTilde / β_c) * |A - A_star| := by
    rw [Real.sqrt_mul hzeta, Real.sqrt_sq_eq_abs, ← mul_assoc]
    have hsq : Real.sqrt (1 / β_c) * Real.sqrt zetaTilde = Real.sqrt (zetaTilde / β_c) := by
      rw [← Real.sqrt_mul (one_div_nonneg.mpr hβ.le), one_div_mul_eq_div]
    rw [mul_assoc ((if plusBranch then (1 : ℝ) else -1)), hsq]
  rw [hlim] at hmul
  exact hmul

/-- **Intermediate-regime algebraic Riccati recovery (Eq. 288)**: at `E = 0` (`β_c > 0`, `ζ̃ ≥ 0`),
`Π_∞ = √(ζ̃ / β_c)` satisfies the steady-state intermediate Riccati equation `ζ̃ - β_c Π_∞² = 0`,
and `weakFeedbackAsymp` at `E = 0` matches `± Π_∞ (A - A*)` (`+` on `Q₊` for `A ≥ A*` and on
`Q₋` for `A ≤ A*`). -/
theorem eq288_intermediate_riccati_root (β_c zetaTilde A_star A : ℝ) (hβ : 0 < β_c)
    (hzeta : 0 ≤ zetaTilde) :
    let Pi_inf : ℝ := Real.sqrt (zetaTilde / β_c)
    zetaTilde - β_c * Pi_inf ^ 2 = 0 ∧
      (∀ plusBranch : Bool,
        weakFeedbackAsymp β_c zetaTilde A_star A 0 plusBranch =
          (if plusBranch then 1 else -1) * Pi_inf * |A - A_star|) ∧
      (A_star ≤ A → weakFeedbackAsymp β_c zetaTilde A_star A 0 true = Pi_inf * (A - A_star)) ∧
      (A ≤ A_star → weakFeedbackAsymp β_c zetaTilde A_star A 0 false = Pi_inf * (A - A_star)) := by
  intro Pi_inf
  have hric : zetaTilde - β_c * Pi_inf ^ 2 = 0 := by
    dsimp only [Pi_inf]
    rw [Real.sq_sqrt (div_nonneg hzeta hβ.le)]
    field_simp [hβ.ne']
    ring
  have hform : ∀ plusBranch : Bool,
      weakFeedbackAsymp β_c zetaTilde A_star A 0 plusBranch =
        (if plusBranch then 1 else -1) * Pi_inf * |A - A_star| := fun plusBranch ↦ by
    rw [weakFeedbackAsymp_apply, mul_zero, sub_zero, Real.sqrt_mul hzeta, Real.sqrt_sq_eq_abs,
      mul_assoc ((if plusBranch then (1 : ℝ) else -1))]
    have hsq : Real.sqrt (1 / β_c) * (Real.sqrt zetaTilde * |A - A_star|) =
        Pi_inf * |A - A_star| := by
      dsimp only [Pi_inf]
      rw [← mul_assoc, ← Real.sqrt_mul (one_div_nonneg.mpr hβ.le), one_div_mul_eq_div]
    rw [hsq, ← mul_assoc]
  refine ⟨hric, hform, fun hle ↦ ?_, fun hge ↦ ?_⟩
  · simp only [hform true, ite_true, one_mul, abs_of_nonneg (sub_nonneg.mpr hle)]
  · simp only [hform false, Bool.false_eq_true, ite_false, abs_of_nonpos (sub_nonpos.mpr hge)]
    ring

end LargeZetaLimit

/-! ### 4. Freidlin–Wentzell Large-Deviation Correspondence (`rem:FW`, lines 291–317) -/

section FreidlinWentzell

/-- Freidlin–Wentzell rate/action functional
`I_FW[A] = (1 / (2 β_c)) ∫_0^{T_τ} (A'(τ) - (μ A(τ) + ν A(τ)³))² dτ` for the stochastic
center-manifold dynamics `dA = (μ A + ν A³) dτ + √β_c dW` (`rem:FW`). -/
@[expose] noncomputable def freidlinWentzellAction (μ ν β_c T_tau : ℝ) (A dA : ℝ → ℝ) : ℝ :=
  (1 / (2 * β_c)) * ∫ tau in (0 : ℝ)..T_tau, (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2

lemma freidlinWentzellAction_def (μ ν β_c T_tau : ℝ) (A dA : ℝ → ℝ) :
    freidlinWentzellAction μ ν β_c T_tau A dA =
      (1 / (2 * β_c)) * ∫ tau in (0 : ℝ)..T_tau, (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2 :=
  rfl

@[simp, grind =]
lemma freidlinWentzellAction_apply (μ ν β_c T_tau : ℝ) (A dA : ℝ → ℝ) :
    freidlinWentzellAction μ ν β_c T_tau A dA =
      (1 / (2 * β_c)) * ∫ tau in (0 : ℝ)..T_tau, (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2 :=
  rfl

/-- Untilted Freidlin–Wentzell Hamiltonian
`H_FW(A, Q) = -(β_c / 2) Q² + Q (μ A + ν A³)` (`rem:FW`). -/
@[expose] noncomputable def freidlinWentzellHam (μ ν β_c A Q : ℝ) : ℝ :=
  -(β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3)

lemma freidlinWentzellHam_def (μ ν β_c A Q : ℝ) :
    freidlinWentzellHam μ ν β_c A Q = -(β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3) := rfl

@[simp, grind =]
lemma freidlinWentzellHam_apply (μ ν β_c A Q : ℝ) :
    freidlinWentzellHam μ ν β_c A Q = -(β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3) := rfl

/-- Center-manifold drift quasipotential `U_drift(A) = -(μ / 2) A² - (ν / 4) A⁴`, satisfying
`U_drift'(A) = -(μ A + ν A³)`. -/
@[expose] noncomputable def weakDriftQuasipotential (μ ν A : ℝ) : ℝ :=
  -(μ / 2) * A ^ 2 - (ν / 4) * A ^ 4

lemma weakDriftQuasipotential_def (μ ν A : ℝ) :
    weakDriftQuasipotential μ ν A = -(μ / 2) * A ^ 2 - (ν / 4) * A ^ 4 := rfl

lemma hasDerivAt_weakDriftQuasipotential (μ ν A : ℝ) :
    HasDerivAt (weakDriftQuasipotential μ ν) (-(μ * A + ν * A ^ 3)) A := by
  have h1 := ((hasDerivAt_pow 2 A).const_mul (-(μ / 2))).sub
    ((hasDerivAt_pow 4 A).const_mul (ν / 4))
  refine h1.congr_deriv ?_ |>.congr_of_eventuallyEq (Eventually.of_forall fun a ↦ ?_)
  · norm_num; ring
  · dsimp only [Pi.sub_apply]
    rw [weakDriftQuasipotential_def]

/-- **Tilted Hamiltonian decomposition (`rem:FW`, lines 313–316)**:
`H_reduced(A, Q) = H_FW(A, Q) + (ζ̃ / 2) (A - A*)²`. -/
theorem weakReducedHam_eq_freidlinWentzellHam_add_tilt (μ ν β_c zetaTilde A_star A Q : ℝ) :
    weakReducedHam μ ν β_c zetaTilde A_star A Q =
      freidlinWentzellHam μ ν β_c A Q + (zetaTilde / 2) * (A - A_star) ^ 2 := by
  rw [weakReducedHam_def, freidlinWentzellHam_apply]
  ring

/-- **Zero-tracking identity (`rem:FW`, lines 307–309)**: setting `ζ̃ = 0` makes `H_reduced`
identical to `H_FW`. -/
@[simp]
theorem weakReducedHam_zero_eq_freidlinWentzellHam (μ ν β_c A_star A Q : ℝ) :
    weakReducedHam μ ν β_c 0 A_star A Q = freidlinWentzellHam μ ν β_c A Q := by
  simp [weakReducedHam_eq_freidlinWentzellHam_add_tilt]

/-- **Objective identity at zero tracking (`rem:FW`, lines 302–303, 307–310)**: when
`χ̃ = 0`, `ζ̃ = 0`, and `β_c > 0`, `weakCenterManifoldBolza` along `A'(τ) = μ A + ν A³ + √β_c u`
equals the Freidlin–Wentzell action `freidlinWentzellAction` with noise intensity `β_c`. -/
theorem weakCenterManifoldBolza_zero_eq_freidlinWentzellAction
    {μ ν β_c T_tau : ℝ} (hβ : 0 < β_c) (A_star A u dA : ℝ → ℝ)
    (hdA : ∀ tau, dA tau = μ * A tau + ν * A tau ^ 3 + Real.sqrt β_c * u tau) :
    weakCenterManifoldBolza A_star 0 0 T_tau A u =
      freidlinWentzellAction μ ν β_c T_tau A dA := by
  rw [weakCenterManifoldBolza_apply, freidlinWentzellAction_apply]
  simp only [zero_div, zero_mul, zero_add, add_zero]
  have hint : ∀ tau : ℝ,
      (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2 = β_c * u tau ^ 2 := fun tau ↦ by
    rw [hdA tau]
    have heq : μ * A tau + ν * A tau ^ 3 + Real.sqrt β_c * u tau - (μ * A tau + ν * A tau ^ 3) =
        Real.sqrt β_c * u tau := by ring
    rw [heq, mul_pow, Real.sq_sqrt hβ.le]
  simp_rw [hint, intervalIntegral.integral_const_mul]
  field_simp [hβ.ne']

/-- **Untilted Hamiltonian system equivalence (`rem:FW`, lines 307–310)**: at `ζ̃ = 0`, the partial
derivatives of `H_FW` yield `A' = μ A + ν A³ - β_c Q` and `Q' = -3 ν A² Q - μ Q`. -/
theorem weak_untilted_ode_iff_fw_ham (μ ν β_c A_star A Q : ℝ) :
    HasDerivAt (fun q ↦ freidlinWentzellHam μ ν β_c A q) (μ * A + ν * A ^ 3 - β_c * Q) Q ∧
      HasDerivAt (fun a ↦ -(freidlinWentzellHam μ ν β_c a Q))
        (-3 * ν * A ^ 2 * Q - μ * Q) A ∧
      weakReducedHam μ ν β_c 0 A_star A Q = freidlinWentzellHam μ ν β_c A Q := by
  refine ⟨?_, ?_, weakReducedHam_zero_eq_freidlinWentzellHam μ ν β_c A_star A Q⟩
  · exact (hasDerivAt_weakReducedHam_Q μ ν β_c 0 A_star A Q).congr_of_eventuallyEq
      (Eventually.of_forall fun q ↦ (weakReducedHam_zero_eq_freidlinWentzellHam μ ν β_c A_star A
        q).symm)
  · exact ((hasDerivAt_weakReducedHam_A μ ν β_c 0 A_star A Q).neg.congr_deriv
      (by ring)).congr_of_eventuallyEq (Eventually.of_forall fun a ↦ by
      dsimp only [Pi.neg_apply]
      rw [weakReducedHam_zero_eq_freidlinWentzellHam])

/-- **Tilt difference on costate (`rem:FW`, lines 313–316)**: the tracking penalty adds
`ζ̃ (A* - A)` to the costate vector field via `∂/∂A (-(ζ̃/2)(A - A*)²) = ζ̃ (A* - A)`. -/
theorem weak_tilted_costate_diff_fw (μ ν β_c zetaTilde A_star A Q : ℝ) :
    HasDerivAt (fun a ↦ -(weakReducedHam μ ν β_c zetaTilde A_star a Q -
        freidlinWentzellHam μ ν β_c a Q))
      (zetaTilde * (A_star - A)) A := by
  have heq : (fun a ↦ -(weakReducedHam μ ν β_c zetaTilde A_star a Q -
      freidlinWentzellHam μ ν β_c a Q)) = fun a ↦ -(zetaTilde / 2) * (a - A_star) ^ 2 := by
    ext a
    rw [weakReducedHam_eq_freidlinWentzellHam_add_tilt]
    ring
  rw [heq]
  have hd := (((hasDerivAt_id' A).sub_const A_star).fun_pow 2).const_mul (-(zetaTilde / 2))
  exact hd.congr_deriv (by norm_num; ring)

/-- **Zero-energy heteroclinic branches of `H_FW`**: for `β_c ≠ 0`, `H_FW(A, Q) = 0` splits into
the deterministic drift `Q = 0` (`A' = μ A + ν A³`) and the anti-drift instanton branch
`Q = 2 (μ A + ν A³) / β_c` (`A' = -(μ A + ν A³)`). -/
theorem freidlinWentzellHam_zero_level_branches {μ ν β_c A Q : ℝ} (hβ : β_c ≠ 0) :
    freidlinWentzellHam μ ν β_c A Q = 0 ↔ Q = 0 ∨ Q = 2 * (μ * A + ν * A ^ 3) / β_c := by
  rw [freidlinWentzellHam_apply]
  have hfac : -(β_c / 2) * Q ^ 2 + Q * (μ * A + ν * A ^ 3) =
      Q * (-(β_c / 2) * Q + (μ * A + ν * A ^ 3)) := by ring
  rw [hfac, mul_eq_zero]
  constructor
  · rintro (rfl | hq)
    · exact Or.inl rfl
    · right
      field_simp [hβ]
      linarith
  · rintro (rfl | rfl)
    · exact Or.inl rfl
    · right
      field_simp [hβ]
      ring

/-- **Freidlin–Wentzell quasipotential formula along the anti-drift instanton (`rem:FW`)**:
along any trajectory `A` with `A'(τ) = -(μ A(τ) + ν A(τ)³)` on `[0, T_τ]` (`T_τ ≥ 0`, `β_c > 0`),
the Freidlin–Wentzell action evaluates to `(2 / β_c) (U_drift(A(T_τ)) - U_drift(A(0)))`. -/
theorem freidlinWentzellAction_anti_drift_eq {μ ν β_c T_tau : ℝ} (hβ : 0 < β_c) (hT : 0 ≤ T_tau)
    {A dA : ℝ → ℝ}
    (hA : ∀ tau ∈ Icc 0 T_tau, HasDerivAt A (dA tau) tau)
    (hanti : ∀ tau ∈ Icc 0 T_tau, dA tau = -(μ * A tau + ν * A tau ^ 3)) :
    freidlinWentzellAction μ ν β_c T_tau A dA =
      (2 / β_c) * (weakDriftQuasipotential μ ν (A T_tau) - weakDriftQuasipotential μ ν (A 0)) := by
  have hA_cont : ContinuousOn A (Icc 0 T_tau) := fun t ht ↦
    (hA t ht).continuousAt.continuousWithinAt
  have hdA_eq : EqOn dA (fun tau ↦ -(μ * A tau + ν * A tau ^ 3)) (Icc 0 T_tau) := hanti
  have hdA_cont : ContinuousOn dA (Icc 0 T_tau) := by
    refine ContinuousOn.congr ?_ hdA_eq
    exact (((continuousOn_const.mul hA_cont).add
      (continuousOn_const.mul (hA_cont.pow 3))).neg)
  have hderiv : ∀ tau ∈ uIcc 0 T_tau,
      HasDerivAt (fun t ↦ (2 / β_c) * weakDriftQuasipotential μ ν (A t))
        ((1 / (2 * β_c)) * (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2) tau := by
    intro tau htau
    rw [uIcc_of_le hT] at htau
    have hcomp := (hasDerivAt_weakDriftQuasipotential μ ν (A tau)).comp tau (hA tau htau)
    have hmul := hcomp.const_mul (2 / β_c)
    refine hmul.congr_deriv ?_
    rw [hanti tau htau]
    field_simp [hβ.ne']
    ring
  have hint_cont : ContinuousOn
      (fun tau ↦ (1 / (2 * β_c)) * (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2) (Icc 0 T_tau) :=
    continuousOn_const.mul
      ((hdA_cont.sub ((continuousOn_const.mul hA_cont).add
        (continuousOn_const.mul (hA_cont.pow 3)))).pow 2)
  have hint : IntervalIntegrable
      (fun tau ↦ (1 / (2 * β_c)) * (dA tau - (μ * A tau + ν * A tau ^ 3)) ^ 2) volume 0 T_tau :=
    hint_cont.intervalIntegrable_of_Icc hT
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint
  rw [intervalIntegral.integral_const_mul] at hftc
  rw [freidlinWentzellAction_apply, hftc]
  ring

end FreidlinWentzell

end Papers.arxiv_2607_16188
