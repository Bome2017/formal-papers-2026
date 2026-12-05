module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ruby E. Nixson, Helen M. Byrne, Joe M.
   Pitt-Francis, Philip K. Maini, "Parameter Identifiability Under Limited Experimental Data in
   Age-Structured Models of the Cell Cycle", arXiv:2603.06751 (v1),
   https://arxiv.org/abs/2603.06751. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2603_06751.DelayedGamma
public import Papers.arxiv_2603_06751.CaseOneIdentifiability
public import Papers.arxiv_2603_06751.DirichletInference

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Case 2 Identifiability Analysis and Endpoint Counterexample

Formalizes the Case 2 identifiability analysis from Supplementary Information Section A.1.2
(balanced exponential growth proportions together with phase-length coefficients of variation)
and Main Text Section 4.2, verified under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `caseTwoSlope`, `caseTwoQuadratic`, `caseTwoDisc`, `caseTwoRootPlus`, `caseTwoRootMinus`,
  `caseTwoAlphaPlus`, `caseTwoAlphaMinus`, `caseTwoBetaStar`, `caseTwoHatEquation`,
  `caseTwoBetaHat`, `caseTwoFeasible`: quadratic branches `α₁±(β₁)`, uniqueness threshold
  `β̂₁`, right endpoint `β₁*`, and the exact Case 2 feasible region.
* `groupingValue_and_cv_eq_iff`: equivalence between `(groupingValue = η ∧ delayedGammaCV = cv)`
  and `T = √α (1 - cv √α) / (cv β)` together with `caseTwoQuadratic L η cv β (√α) = 0`.
* `caseTwoQuadratic_eval_inv_cv_lt_zero_iff`, `caseTwoDisc_pos_of_le_betaStar`,
  `inv_cv_lt_caseTwoVertex`, `caseTwoAlphaPlus_gt_inv_cv_sq`: discriminant positivity and
  global infeasibility of the upper branch `α₁⁺(β₁)` for all `β₁ > 0` when `1 / 2 < η < 1`
  and `0 < cv < 1`.
* `existsUnique_caseTwoHatEquation`, `caseTwoBetaHat_spec`, `caseTwoBetaHat_eq`,
  `caseTwoBetaHat_lt_caseTwoBetaStar`, `caseTwoAlphaMinus_betaHat_eq_one`: existence,
  uniqueness, and boundary values of `β̂₁`.
* `strictMonoOn_caseTwoRootMinus`, `strictMonoOn_caseTwoAlphaMinus`, `mem_caseTwoFeasible_iff`,
  `caseTwoFeasible_nonempty`, `caseTwoFeasible_subset_caseOneFeasible`,
  `caseTwo_mean_and_var_bounds`: monotonicity of `α₁⁻`, exact open interval `(β̂₁, β₁*)`
  characterization, nonemptiness, and narrowed mean/variance bounds.
* `si_line78_endpoint_delay_zero`, `rko_u2os_caseTwo_endpoint_counterexample`: Erratum 1
  witness showing `T₁ = 0` at `β₁ = β₁* ∈ [β̂₁, β₁*]`.

## Source correspondence

* `si.tex` (`arXiv:2603.06751v1`):
  - Section A.1.2, eqs. (44)–(47) (`\eqref{alpha_PM}` is eq. (45)), and lines 55–78.
* `article_text.tex` (`arXiv:2603.06751v1`):
  - Section 4.2, eq. `\eqref{beta_def}` and lines 389–433.

-/

public section

noncomputable section

open Filter MeasureTheory ProbabilityTheory Set
open scoped Topology

namespace Papers.arxiv_2603_06751

/-! ### Quadratic branches and feasible region definitions -/

/-- Slope coefficient `1 / β + log (β / (β + L)) / L` appearing in Case 2 identifiability. -/
def caseTwoSlope (L β : ℝ) : ℝ :=
  1 / β + Real.log (β / (β + L)) / L

/-- Definitional unfolding of `caseTwoSlope`. -/
theorem caseTwoSlope_def (L β : ℝ) :
    caseTwoSlope L β = 1 / β + Real.log (β / (β + L)) / L := by
  unfold caseTwoSlope; rfl

/-- Positivity of `caseTwoSlope L β` for `0 < L` and `0 < β`. -/
theorem caseTwoSlope_pos {L β : ℝ} (hL : 0 < L) (hβ : 0 < β) : 0 < caseTwoSlope L β := by
  rw [caseTwoSlope_def]; exact meanOfGrouping_alphaSlope_pos hL hβ

/-- Quadratic polynomial in `x = √α` obtained by eliminating `T` between `groupingValue = η` and
`delayedGammaCV = cv`. -/
def caseTwoQuadratic (L η cv β x : ℝ) : ℝ :=
  caseTwoSlope L β * x ^ 2 - (1 / (cv * β)) * x - Real.log η / L

/-- Definitional unfolding of `caseTwoQuadratic`. -/
theorem caseTwoQuadratic_def (L η cv β x : ℝ) :
    caseTwoQuadratic L η cv β x =
      caseTwoSlope L β * x ^ 2 - (1 / (cv * β)) * x - Real.log η / L := by
  unfold caseTwoQuadratic; rfl

/-- Discriminant of `caseTwoQuadratic L η cv β`. -/
def caseTwoDisc (L η cv β : ℝ) : ℝ :=
  1 / (cv * β) ^ 2 + 4 * (Real.log η / L) * caseTwoSlope L β

/-- Definitional unfolding of `caseTwoDisc`. -/
theorem caseTwoDisc_def (L η cv β : ℝ) :
    caseTwoDisc L η cv β = 1 / (cv * β) ^ 2 + 4 * (Real.log η / L) * caseTwoSlope L β := by
  unfold caseTwoDisc; rfl

/-- Larger quadratic root `√(α⁺(β))` (`si.tex` eq. `\eqref{alpha_PM}`). -/
def caseTwoRootPlus (L η cv β : ℝ) : ℝ :=
  (1 / (β * cv) + Real.sqrt (caseTwoDisc L η cv β)) / (2 * caseTwoSlope L β)

/-- Definitional unfolding of `caseTwoRootPlus`. -/
theorem caseTwoRootPlus_def (L η cv β : ℝ) :
    caseTwoRootPlus L η cv β =
      (1 / (β * cv) + Real.sqrt (caseTwoDisc L η cv β)) / (2 * caseTwoSlope L β) := by
  unfold caseTwoRootPlus; rfl

/-- Smaller quadratic root `√(α⁻(β))` (`si.tex` eq. `\eqref{alpha_PM}`). -/
def caseTwoRootMinus (L η cv β : ℝ) : ℝ :=
  (1 / (β * cv) - Real.sqrt (caseTwoDisc L η cv β)) / (2 * caseTwoSlope L β)

/-- Definitional unfolding of `caseTwoRootMinus`. -/
theorem caseTwoRootMinus_def (L η cv β : ℝ) :
    caseTwoRootMinus L η cv β =
      (1 / (β * cv) - Real.sqrt (caseTwoDisc L η cv β)) / (2 * caseTwoSlope L β) := by
  unfold caseTwoRootMinus; rfl

/-- Upper quadratic shape branch `α⁺(β)` (`si.tex` eq. `\eqref{alpha_PM}`). -/
def caseTwoAlphaPlus (L η cv β : ℝ) : ℝ :=
  (caseTwoRootPlus L η cv β) ^ 2

/-- Definitional unfolding of `caseTwoAlphaPlus`. -/
theorem caseTwoAlphaPlus_def (L η cv β : ℝ) :
    caseTwoAlphaPlus L η cv β = (caseTwoRootPlus L η cv β) ^ 2 := by
  unfold caseTwoAlphaPlus; rfl

/-- Lower quadratic shape branch `α⁻(β)` (`si.tex` eq. `\eqref{alpha_PM}`). -/
def caseTwoAlphaMinus (L η cv β : ℝ) : ℝ :=
  (caseTwoRootMinus L η cv β) ^ 2

/-- Definitional unfolding of `caseTwoAlphaMinus`. -/
theorem caseTwoAlphaMinus_def (L η cv β : ℝ) :
    caseTwoAlphaMinus L η cv β = (caseTwoRootMinus L η cv β) ^ 2 := by
  unfold caseTwoAlphaMinus; rfl

/-- Upper rate endpoint `β* = L / (exp (-cv^2 * log η) - 1)` (`si.tex` eq. (47)). -/
def caseTwoBetaStar (L η cv : ℝ) : ℝ :=
  L / (Real.exp (-cv ^ 2 * Real.log η) - 1)

/-- Definitional unfolding of `caseTwoBetaStar`. -/
theorem caseTwoBetaStar_def (L η cv : ℝ) :
    caseTwoBetaStar L η cv = L / (Real.exp (-cv ^ 2 * Real.log η) - 1) := by
  unfold caseTwoBetaStar; rfl

/-- Transcendental equation `1 + L / β = exp (L * (cv - 1) / (β * cv) - log η)` defining the
lower rate endpoint `β̂` (`si.tex` eq. (46)). -/
def caseTwoHatEquation (L η cv β : ℝ) : Prop :=
  1 + L / β = Real.exp (L * (cv - 1) / (β * cv) - Real.log η)

/-- Definitional unfolding of `caseTwoHatEquation`. -/
theorem caseTwoHatEquation_def (L η cv β : ℝ) :
    caseTwoHatEquation L η cv β =
      (1 + L / β = Real.exp (L * (cv - 1) / (β * cv) - Real.log η)) := by
  unfold caseTwoHatEquation; rfl

/-- Exact Case 2 feasible region `{ (α, β, T) | 1 < α ∧ 0 < β ∧ 0 < T ∧ η(α,β,T)=η ∧
CV(α,β,T)=cv }`. -/
def caseTwoFeasible (L η cv : ℝ) : Set (ℝ × ℝ × ℝ) :=
  {p | 1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
    groupingValue L p.1 p.2.1 p.2.2 = η ∧ delayedGammaCV p.1 p.2.1 p.2.2 = cv}

/-- Definitional unfolding of `caseTwoFeasible`. -/
theorem caseTwoFeasible_def (L η cv : ℝ) :
    caseTwoFeasible L η cv =
      {p | 1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        groupingValue L p.1 p.2.1 p.2.2 = η ∧ delayedGammaCV p.1 p.2.1 p.2.2 = cv} := by
  unfold caseTwoFeasible; rfl

/-- Membership characterization of `caseTwoFeasible`. -/
@[simp]
theorem mem_caseTwoFeasible (L η cv : ℝ) (p : ℝ × ℝ × ℝ) :
    p ∈ caseTwoFeasible L η cv ↔
      1 < p.1 ∧ 0 < p.2.1 ∧ 0 < p.2.2 ∧
        groupingValue L p.1 p.2.1 p.2.2 = η ∧ delayedGammaCV p.1 p.2.1 p.2.2 = cv := by
  rw [caseTwoFeasible_def]; rfl

/-! ### Private algebraic and analytic helpers -/

private lemma log_div_add_eq_neg_log_one_add {L β : ℝ} (hβ : 0 < β) (hL : 0 < L) :
    Real.log (β / (β + L)) = -Real.log (1 + L / β) := by
  rw [show β / (β + L) = (1 + L / β)⁻¹ by field_simp [hβ.ne', (add_pos hβ hL).ne'],
    Real.log_inv]

private lemma exp_neg_sq_mul_log_sub_one_pos {η cv : ℝ} (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) :
    0 < Real.exp (-cv ^ 2 * Real.log η) - 1 := by
  have hpos : 0 < -cv ^ 2 * Real.log η :=
    mul_pos_of_neg_of_neg (neg_lt_zero.2 (sq_pos_of_pos hcv)) ((Real.log_neg_iff hη0).2 hη1)
  linarith [Real.one_lt_exp_iff.2 hpos]

/-- Positivity of `caseTwoBetaStar L η cv` for `0 < L`, `0 < η < 1`, and `0 < cv`. -/
theorem caseTwoBetaStar_pos {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) :
    0 < caseTwoBetaStar L η cv := by
  rw [caseTwoBetaStar_def]
  exact div_pos hL (exp_neg_sq_mul_log_sub_one_pos hη0 hη1 hcv)

private lemma four_mul_slope_mul_quadratic (L η cv β x : ℝ) :
    4 * caseTwoSlope L β * caseTwoQuadratic L η cv β x =
      (2 * caseTwoSlope L β * x - 1 / (cv * β)) ^ 2 - caseTwoDisc L η cv β := by
  rw [caseTwoQuadratic_def, caseTwoDisc_def]; ring

private lemma caseTwoQuadratic_eq_factor {L η cv β : ℝ} (hL : 0 < L) (hcv : 0 < cv)
    (hβ : 0 < β) (hdisc : 0 ≤ caseTwoDisc L η cv β) (x : ℝ) :
    caseTwoQuadratic L η cv β x =
      caseTwoSlope L β * (x - caseTwoRootMinus L η cv β) * (x - caseTwoRootPlus L η cv β) := by
  have ha : caseTwoSlope L β ≠ 0 := (caseTwoSlope_pos hL hβ).ne'
  have h4 : 4 * caseTwoSlope L β *
      (caseTwoSlope L β * (x - caseTwoRootMinus L η cv β) * (x - caseTwoRootPlus L η cv β)) =
      (2 * caseTwoSlope L β * x - 1 / (cv * β)) ^ 2 - Real.sqrt (caseTwoDisc L η cv β) ^ 2 := by
    rw [caseTwoRootMinus_def, caseTwoRootPlus_def]
    field_simp [ha, hcv.ne', hβ.ne']
    ring
  rw [Real.sq_sqrt hdisc, ← four_mul_slope_mul_quadratic] at h4
  exact mul_left_cancel₀ (mul_pos (by norm_num) (caseTwoSlope_pos hL hβ)).ne' h4.symm

private lemma caseTwoQuadratic_eq_zero_iff {L η cv β x : ℝ} (hL : 0 < L) (hcv : 0 < cv)
    (hβ : 0 < β) (hdisc : 0 ≤ caseTwoDisc L η cv β) :
    caseTwoQuadratic L η cv β x = 0 ↔
      x = caseTwoRootMinus L η cv β ∨ x = caseTwoRootPlus L η cv β := by
  rw [caseTwoQuadratic_eq_factor hL hcv hβ hdisc x, mul_assoc,
    mul_eq_zero_iff_left (caseTwoSlope_pos hL hβ).ne', mul_eq_zero, sub_eq_zero, sub_eq_zero]

private lemma caseTwoDisc_nonneg_of_quadratic_le_zero {L η cv β x : ℝ} (hL : 0 < L)
    (hβ : 0 < β) (hq : caseTwoQuadratic L η cv β x ≤ 0) :
    0 ≤ caseTwoDisc L η cv β := by
  have hmul : 4 * caseTwoSlope L β * caseTwoQuadratic L η cv β x ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (mul_pos (by norm_num) (caseTwoSlope_pos hL hβ)).le hq
  rw [four_mul_slope_mul_quadratic] at hmul
  linarith [sq_nonneg (2 * caseTwoSlope L β * x - 1 / (cv * β))]

private lemma caseTwoRootMinus_pos {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) (hβ : 0 < β) :
    0 < caseTwoRootMinus L η cv β := by
  have hneg : 4 * (Real.log η / L) * caseTwoSlope L β < 0 :=
    mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by norm_num)
      (div_neg_of_neg_of_pos ((Real.log_neg_iff hη0).2 hη1) hL)) (caseTwoSlope_pos hL hβ)
  have hlt_sq : caseTwoDisc L η cv β < (1 / (β * cv)) ^ 2 := by
    rw [caseTwoDisc_def, show (1 : ℝ) / (cv * β) ^ 2 = (1 / (β * cv)) ^ 2 by ring]
    linarith
  have hlt : Real.sqrt (caseTwoDisc L η cv β) < 1 / (β * cv) :=
    (Real.sqrt_lt' (one_div_pos.2 (mul_pos hβ hcv))).2 hlt_sq
  rw [caseTwoRootMinus_def]
  exact div_pos (sub_pos.2 hlt) (mul_pos zero_lt_two (caseTwoSlope_pos hL hβ))

/-! ### Algebraic equivalence for grouping and CV equations -/

/-- For all `T : ℝ` (with `0 < L`, `0 < η`, `0 < cv`, `0 < α`, `0 < β`), the joint constraint
`groupingValue L α β T = η ∧ delayedGammaCV α β T = cv` is equivalent to
`T = √α * (1 - cv * √α) / (cv * β)` together with `caseTwoQuadratic L η cv β (√α) = 0`. -/
theorem groupingValue_and_cv_eq_iff {L η cv α β T : ℝ} (hL : 0 < L) (hη : 0 < η) (hcv : 0 < cv)
    (hα : 0 < α) (hβ : 0 < β) :
    (groupingValue L α β T = η ∧ delayedGammaCV α β T = cv) ↔
      (T = Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) ∧
        caseTwoQuadratic L η cv β (Real.sqrt α) = 0) := by
  have hsq : Real.sqrt α * Real.sqrt α = α := Real.mul_self_sqrt hα.le
  have hsq2 : Real.sqrt α ^ 2 = α := Real.sq_sqrt hα.le
  have hsub_mul : Real.sqrt α * (1 - cv * Real.sqrt α) = Real.sqrt α - cv * α := by
    rw [mul_sub, mul_one, mul_left_comm, hsq]
  have hquad_diff :
      delayOfGrouping L η α β - Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) =
        caseTwoQuadratic L η cv β (Real.sqrt α) := by
    rw [delayOfGrouping_def, caseTwoQuadratic_def, caseTwoSlope_def, hsq2, hsub_mul]
    field_simp [hL.ne', hcv.ne', hβ.ne']
    ring
  constructor
  · rintro ⟨hgrp, hcv_eq⟩
    have hT_delay : T = delayOfGrouping L η α β := (groupingValue_eq_iff_delay hL hη hβ).1 hgrp
    rw [delayedGammaCV_def] at hcv_eq
    have hden : α + T * β ≠ 0 := by
      intro h0
      rw [h0, div_zero] at hcv_eq
      exact hcv.ne' hcv_eq.symm
    have hmul : Real.sqrt α = cv * (α + T * β) := (div_eq_iff hden).1 hcv_eq
    have hT_cv : T = Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) := by
      rw [hsub_mul, eq_div_iff (mul_pos hcv hβ).ne']
      linarith [hmul]
    exact ⟨hT_cv, by rw [← hquad_diff, ← hT_delay, ← hT_cv, sub_self]⟩
  · rintro ⟨hT, hquad⟩
    have hT_delay : T = delayOfGrouping L η α β := by linarith [hquad_diff]
    refine ⟨(groupingValue_eq_iff_delay hL hη hβ).2 hT_delay, ?_⟩
    have hden_eq : α + T * β = Real.sqrt α / cv := by
      rw [hT, hsub_mul]
      field_simp [hcv.ne', hβ.ne']
      ring
    rw [delayedGammaCV_def, hden_eq, div_div_eq_mul_div,
      mul_div_cancel_left₀ _ (Real.sqrt_pos.2 hα).ne']

/-- Positivity of the CV-determined delay `√α * (1 - cv * √α) / (cv * β)` is equivalent to
`α < 1 / cv ^ 2`. -/
theorem delay_from_cv_pos_iff {cv α β : ℝ} (hcv : 0 < cv) (hα : 0 < α) (hβ : 0 < β) :
    0 < Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) ↔ α < 1 / cv ^ 2 := by
  rw [div_pos_iff_of_pos_right (mul_pos hcv hβ), mul_pos_iff_of_pos_left (Real.sqrt_pos.2 hα),
    sub_pos, show cv * Real.sqrt α < 1 ↔ Real.sqrt α < 1 / cv by rw [lt_div_iff₀ hcv, mul_comm],
    Real.sqrt_lt' (one_div_pos.2 hcv), one_div_pow]

/-! ### Evaluation at `1 / cv`, discriminant positivity, and `α₁⁺` infeasibility -/

/-- Exact evaluation of `caseTwoQuadratic L η cv β` at `x = 1 / cv`. -/
theorem caseTwoQuadratic_eval_inv_cv {L η cv β : ℝ} (hL : 0 < L) (hcv : 0 < cv) (hβ : 0 < β) :
    caseTwoQuadratic L η cv β (1 / cv) =
      (Real.log (β / (β + L)) - cv ^ 2 * Real.log η) / (cv ^ 2 * L) := by
  rw [caseTwoQuadratic_def, caseTwoSlope_def]
  field_simp [hL.ne', hcv.ne', hβ.ne']
  ring

private lemma log_ratio_sub_sq_log_eq {L η cv β : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    Real.log (β / (β + L)) - cv ^ 2 * Real.log η =
      Real.log (1 + (Real.exp (-cv ^ 2 * Real.log η) - 1)) - Real.log (1 + L / β) := by
  rw [log_div_add_eq_neg_log_one_add hβ hL, add_sub_cancel, Real.log_exp]
  ring

/-- `caseTwoQuadratic L η cv β (1 / cv) < 0` iff `β < caseTwoBetaStar L η cv`. -/
theorem caseTwoQuadratic_eval_inv_cv_lt_zero_iff {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hβ : 0 < β) :
    caseTwoQuadratic L η cv β (1 / cv) < 0 ↔ β < caseTwoBetaStar L η cv := by
  have hU : 0 < Real.exp (-cv ^ 2 * Real.log η) - 1 :=
    exp_neg_sq_mul_log_sub_one_pos hη0 hη1 hcv
  rw [caseTwoQuadratic_eval_inv_cv hL hcv hβ, div_lt_iff₀ (mul_pos (sq_pos_of_pos hcv) hL),
    zero_mul, log_ratio_sub_sq_log_eq hL hβ, sub_neg,
    Real.log_lt_log_iff (by linarith) (by positivity), add_lt_add_iff_left,
    caseTwoBetaStar_def, lt_div_iff₀ hβ, mul_comm, ← lt_div_iff₀ hU]

/-- `caseTwoQuadratic L η cv β (1 / cv) = 0` iff `β = caseTwoBetaStar L η cv`. -/
theorem caseTwoQuadratic_eval_inv_cv_eq_zero_iff {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hβ : 0 < β) :
    caseTwoQuadratic L η cv β (1 / cv) = 0 ↔ β = caseTwoBetaStar L η cv := by
  have hU : 0 < Real.exp (-cv ^ 2 * Real.log η) - 1 :=
    exp_neg_sq_mul_log_sub_one_pos hη0 hη1 hcv
  rw [caseTwoQuadratic_eval_inv_cv hL hcv hβ, div_eq_zero_iff,
    or_iff_left (mul_pos (sq_pos_of_pos hcv) hL).ne', log_ratio_sub_sq_log_eq hL hβ, sub_eq_zero,
    Real.log_injOn_pos.eq_iff (by linarith : 0 < 1 + (Real.exp (-cv ^ 2 * Real.log η) - 1))
      (add_pos zero_lt_one (div_pos hL hβ)),
    add_right_inj, caseTwoBetaStar_def, eq_div_iff hβ.ne', mul_comm, ← eq_div_iff hU.ne',
    eq_comm]

/-- `0 < caseTwoQuadratic L η cv β (1 / cv)` iff `caseTwoBetaStar L η cv < β`. -/
theorem caseTwoQuadratic_eval_inv_cv_pos_iff {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hβ : 0 < β) :
    0 < caseTwoQuadratic L η cv β (1 / cv) ↔ caseTwoBetaStar L η cv < β := by
  have hlt := caseTwoQuadratic_eval_inv_cv_lt_zero_iff hL hη0 hη1 hcv hβ
  have heq := caseTwoQuadratic_eval_inv_cv_eq_zero_iff hL hη0 hη1 hcv hβ
  constructor <;> intro h
  · rcases lt_trichotomy β (caseTwoBetaStar L η cv) with h1 | h1 | h1
    · exact absurd (hlt.2 h1) h.not_gt
    · exact absurd (heq.2 h1) h.ne'
    · exact h1
  · rcases lt_trichotomy (caseTwoQuadratic L η cv β (1 / cv)) 0 with h1 | h1 | h1
    · exact absurd (hlt.1 h1) h.not_gt
    · exact absurd (heq.1 h1) h.ne'
    · exact h1

/-- For `0 < β < caseTwoBetaStar L η cv` (assuming `0 < L`, `0 < η < 1`, `0 < cv`), the
discriminant is strictly positive and `0 < caseTwoRootMinus < 1 / cv < caseTwoRootPlus`. -/
theorem caseTwoDisc_pos_of_lt_betaStar {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) (hβ : 0 < β) (hβ_lt : β < caseTwoBetaStar L η cv) :
    0 < caseTwoDisc L η cv β ∧ 0 < caseTwoRootMinus L η cv β ∧
      caseTwoRootMinus L η cv β < 1 / cv ∧ 1 / cv < caseTwoRootPlus L η cv β := by
  have hq : caseTwoQuadratic L η cv β (1 / cv) < 0 :=
    (caseTwoQuadratic_eval_inv_cv_lt_zero_iff hL hη0 hη1 hcv hβ).2 hβ_lt
  have hslope := caseTwoSlope_pos hL hβ
  have hmul : 4 * caseTwoSlope L β * caseTwoQuadratic L η cv β (1 / cv) < 0 :=
    mul_neg_of_pos_of_neg (mul_pos (by norm_num) hslope) hq
  rw [four_mul_slope_mul_quadratic] at hmul
  have hsq_lt : (2 * caseTwoSlope L β * (1 / cv) - 1 / (cv * β)) ^ 2 < caseTwoDisc L η cv β :=
    sub_neg.1 hmul
  have hdisc : 0 < caseTwoDisc L η cv β := lt_of_le_of_lt (sq_nonneg _) hsq_lt
  have habs : |2 * caseTwoSlope L β * (1 / cv) - 1 / (cv * β)| <
      Real.sqrt (caseTwoDisc L η cv β) := by
    rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_lt_sqrt (sq_nonneg _) hsq_lt
  rcases abs_lt.1 habs with ⟨h1, h2⟩
  have hcomm : 1 / (cv * β) = 1 / (β * cv) := by ring
  refine ⟨hdisc, caseTwoRootMinus_pos hL hη0 hη1 hcv hβ, ?_, ?_⟩
  · rw [caseTwoRootMinus_def, div_lt_iff₀ (mul_pos zero_lt_two hslope)]; linarith [hcomm]
  · rw [caseTwoRootPlus_def, lt_div_iff₀ (mul_pos zero_lt_two hslope)]; linarith [hcomm]

/-- For `0 < β ≤ caseTwoBetaStar L η cv` (`0 < L`, `0 < η < 1`, `0 < cv`), the discriminant is
nonnegative and `0 < caseTwoRootMinus ≤ 1 / cv ≤ caseTwoRootPlus`. -/
theorem caseTwoDisc_nonneg_of_le_betaStar {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hβ : 0 < β) (hβ_le : β ≤ caseTwoBetaStar L η cv) :
    0 ≤ caseTwoDisc L η cv β ∧ 0 < caseTwoRootMinus L η cv β ∧
      caseTwoRootMinus L η cv β ≤ 1 / cv ∧ 1 / cv ≤ caseTwoRootPlus L η cv β := by
  rcases lt_or_eq_of_le hβ_le with hlt | rfl
  · obtain ⟨h1, h2, h3, h4⟩ := caseTwoDisc_pos_of_lt_betaStar hL hη0 hη1 hcv hβ hlt
    exact ⟨h1.le, h2, h3.le, h4.le⟩
  · have hq0 := (caseTwoQuadratic_eval_inv_cv_eq_zero_iff hL hη0 hη1 hcv hβ).2 rfl
    have hslope := caseTwoSlope_pos hL hβ
    have hmul := four_mul_slope_mul_quadratic L η cv (caseTwoBetaStar L η cv) (1 / cv)
    rw [hq0, mul_zero] at hmul
    have hsq_eq :
        (2 * caseTwoSlope L (caseTwoBetaStar L η cv) * (1 / cv) -
          1 / (cv * caseTwoBetaStar L η cv)) ^ 2 =
        caseTwoDisc L η cv (caseTwoBetaStar L η cv) := by linarith
    have hdisc : 0 ≤ caseTwoDisc L η cv (caseTwoBetaStar L η cv) := hsq_eq ▸ sq_nonneg _
    have habs :
        |2 * caseTwoSlope L (caseTwoBetaStar L η cv) * (1 / cv) -
          1 / (cv * caseTwoBetaStar L η cv)| =
        Real.sqrt (caseTwoDisc L η cv (caseTwoBetaStar L η cv)) := by
      rw [← hsq_eq, Real.sqrt_sq_eq_abs]
    rcases abs_le.1 habs.le with ⟨h1, h2⟩
    have hcomm : 1 / (cv * caseTwoBetaStar L η cv) = 1 / (caseTwoBetaStar L η cv * cv) := by ring
    refine ⟨hdisc, caseTwoRootMinus_pos hL hη0 hη1 hcv hβ, ?_, ?_⟩
    · rw [caseTwoRootMinus_def, div_le_iff₀ (mul_pos zero_lt_two hslope)]; linarith [hcomm]
    · rw [caseTwoRootPlus_def, le_div_iff₀ (mul_pos zero_lt_two hslope)]; linarith [hcomm]

/-- When `1 / 2 < η < 1` and `0 < cv < 1`, the threshold `u* = exp (-cv^2 * log η) - 1` lies
strictly in `(0, 1)`. -/
theorem exp_neg_sq_mul_log_sub_one_lt_one {η cv : ℝ} (hη : 1 / 2 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    0 < Real.exp (-cv ^ 2 * Real.log η) - 1 ∧ Real.exp (-cv ^ 2 * Real.log η) - 1 < 1 := by
  refine ⟨exp_neg_sq_mul_log_sub_one_pos (by linarith) hη1 hcv0, ?_⟩
  have hlogη : -Real.log η < Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) hη
    rw [one_div, Real.log_inv] at h
    linarith
  have hlogη_pos : 0 < -Real.log η := neg_pos.2 (Real.log_neg (by linarith) hη1)
  have hcv_sq : cv ^ 2 < 1 := by nlinarith
  have hexp_arg : -cv ^ 2 * Real.log η < Real.log 2 := by
    nlinarith [mul_lt_mul_of_pos_right hcv_sq hlogη_pos]
  linarith [Real.exp_lt_exp.2 hexp_arg, Real.exp_log zero_lt_two]

private lemma half_mul_lt_log_one_add {u : ℝ} (hu0 : 0 < u) (hu1 : u < 1) :
    u / 2 < Real.log (1 + u) := by
  let g : ℝ → ℝ := fun x ↦ Real.log (1 + x) - x / 2
  have hd : ∀ x ∈ Ico (0 : ℝ) 1, HasDerivAt g (1 / (1 + x) - 1 / 2) x := fun x hx ↦ by
    have h1x : 0 < 1 + x := by linarith [hx.1]
    have hd_log : HasDerivAt (fun t : ℝ ↦ Real.log (1 + t)) (1 / (1 + x)) x := by
      simpa only [one_div] using ((hasDerivAt_id' x).const_add 1).log h1x.ne'
    exact hd_log.fun_sub ((hasDerivAt_id' x).div_const 2)
  have hmono : StrictMonoOn g (Ico 0 1) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 1)
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hd x ⟨hx.1.le, hx.2⟩).deriv, sub_pos, div_lt_div_iff₀ zero_lt_two (by linarith [hx.1])]
    linarith [hx.2]
  have h0u := hmono (by simp : (0 : ℝ) ∈ Ico 0 1) ⟨hu0.le, hu1⟩ hu0
  dsimp [g] at h0u
  simp only [add_zero, Real.log_one, zero_div, sub_zero] at h0u
  linarith

/-- For `0 < L`, `0 < β`, and `L / β < 1`, one has `2 * β * caseTwoSlope L β < 1`. -/
theorem two_mul_beta_mul_caseTwoSlope_lt_one {L β : ℝ} (hL : 0 < L) (hβ : 0 < β)
    (hLu : L / β < 1) :
    2 * β * caseTwoSlope L β < 1 := by
  have hlog : (L / β) / 2 < Real.log (1 + L / β) := half_mul_lt_log_one_add (div_pos hL hβ) hLu
  rw [caseTwoSlope_def, log_div_add_eq_neg_log_one_add hβ hL,
    show 2 * β * (1 / β + -Real.log (1 + L / β) / L) =
      2 * (1 - Real.log (1 + L / β) / (L / β)) by field_simp [hL.ne', hβ.ne']; ring]
  have hdiv : 1 / 2 < Real.log (1 + L / β) / (L / β) := by
    rw [lt_div_iff₀ (div_pos hL hβ)]; linarith
  linarith

/-- Vertex inequality (`1 / 2 < η < 1`, `0 < cv < 1`): for `β ≥ caseTwoBetaStar L η cv`, the
quadratic vertex exceeds `1 / cv`. -/
theorem inv_cv_lt_caseTwoVertex {L η cv β : ℝ} (hL : 0 < L) (hη : 1 / 2 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) (hβ : caseTwoBetaStar L η cv ≤ β) :
    1 / cv < (1 / (cv * β)) / (2 * caseTwoSlope L β) := by
  have hU := exp_neg_sq_mul_log_sub_one_lt_one hη hη1 hcv0 hcv1
  have hβ_pos : 0 < β :=
    lt_of_lt_of_le (caseTwoBetaStar_pos hL (by linarith) hη1 hcv0) hβ
  have hLu_le : L / β ≤ Real.exp (-cv ^ 2 * Real.log η) - 1 := by
    rw [caseTwoBetaStar_def] at hβ; exact (div_le_comm₀ hβ_pos hU.1).2 hβ
  have htwo := two_mul_beta_mul_caseTwoSlope_lt_one hL hβ_pos (lt_of_le_of_lt hLu_le hU.2)
  have hden : 0 < 2 * caseTwoSlope L β := mul_pos zero_lt_two (caseTwoSlope_pos hL hβ_pos)
  rw [lt_div_iff₀ hden, div_mul_eq_mul_div, div_lt_div_iff₀ hcv0 (mul_pos hcv0 hβ_pos)]
  have hmul : 2 * caseTwoSlope L β * (cv * β) < 1 * cv := by
    calc 2 * caseTwoSlope L β * (cv * β) = (2 * β * caseTwoSlope L β) * cv := by ring
      _ < 1 * cv := mul_lt_mul_of_pos_right htwo hcv0
  linarith

private lemma caseTwoDisc_and_rootMinus_betaStar {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    0 < caseTwoDisc L η cv (caseTwoBetaStar L η cv) ∧
      caseTwoRootMinus L η cv (caseTwoBetaStar L η cv) = 1 / cv := by
  let β := caseTwoBetaStar L η cv
  have hβ : 0 < β := caseTwoBetaStar_pos hL (by linarith) hη1 hcv0
  have hq0 := (caseTwoQuadratic_eval_inv_cv_eq_zero_iff hL (by linarith) hη1 hcv0 hβ).2 rfl
  have hmul := four_mul_slope_mul_quadratic L η cv β (1 / cv)
  rw [hq0, mul_zero] at hmul
  have hv := inv_cv_lt_caseTwoVertex hL hη hη1 hcv0 hcv1 le_rfl
  have hslope := caseTwoSlope_pos hL hβ
  have hpos_diff : 0 < 1 / (cv * β) - 2 * caseTwoSlope L β * (1 / cv) := by
    linarith [(lt_div_iff₀ (mul_pos zero_lt_two hslope)).1 hv]
  have hdisc_eq : caseTwoDisc L η cv β =
      (1 / (cv * β) - 2 * caseTwoSlope L β * (1 / cv)) ^ 2 := by linarith
  have hdisc : 0 < caseTwoDisc L η cv β := hdisc_eq ▸ sq_pos_of_pos hpos_diff
  have hsqrt : Real.sqrt (caseTwoDisc L η cv β) =
      1 / (cv * β) - 2 * caseTwoSlope L β * (1 / cv) := by
    rw [hdisc_eq, Real.sqrt_sq hpos_diff.le]
  have hroot : caseTwoRootMinus L η cv β = 1 / cv := by
    rw [caseTwoRootMinus_def, hsqrt]
    field_simp [hslope.ne', hcv0.ne', hβ.ne']
    ring
  exact ⟨hdisc, hroot⟩

/-- Under `1 / 2 < η < 1` and `0 < cv < 1`, `0 < caseTwoDisc` and `0 < caseTwoRootMinus ≤ 1 / cv`
for all `0 < β ≤ caseTwoBetaStar L η cv`. -/
theorem caseTwoDisc_pos_of_le_betaStar {L η cv β : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) (hβ : 0 < β)
    (hβ_le : β ≤ caseTwoBetaStar L η cv) :
    0 < caseTwoDisc L η cv β ∧ 0 < caseTwoRootMinus L η cv β ∧
      caseTwoRootMinus L η cv β ≤ 1 / cv := by
  rcases lt_or_eq_of_le hβ_le with hlt | rfl
  · obtain ⟨h1, h2, h3, _⟩ := caseTwoDisc_pos_of_lt_betaStar hL (by linarith) hη1 hcv0 hβ hlt
    exact ⟨h1, h2, h3.le⟩
  · obtain ⟨hdisc, hroot⟩ := caseTwoDisc_and_rootMinus_betaStar hL hη hη1 hcv0 hcv1
    exact ⟨hdisc, caseTwoRootMinus_pos hL (by linarith) hη1 hcv0 hβ, hroot.le⟩

/-- At the right endpoint `β = caseTwoBetaStar L η cv` (`1 / 2 < η < 1`, `0 < cv < 1`),
`caseTwoRootMinus = 1 / cv` and `caseTwoAlphaMinus = 1 / cv ^ 2`. -/
theorem caseTwoRootMinus_betaStar_eq {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    caseTwoRootMinus L η cv (caseTwoBetaStar L η cv) = 1 / cv ∧
      caseTwoAlphaMinus L η cv (caseTwoBetaStar L η cv) = 1 / cv ^ 2 := by
  have hroot := (caseTwoDisc_and_rootMinus_betaStar hL hη hη1 hcv0 hcv1).2
  exact ⟨hroot, by rw [caseTwoAlphaMinus_def, hroot, one_div_pow]⟩

/-- Global infeasibility of `α₁⁺(β₁)` (`si.tex` line 67): for all `β > 0` with `0 ≤ caseTwoDisc`
(assuming `0 < L`, `1 / 2 < η < 1`, `0 < cv < 1`), `1 / cv < caseTwoRootPlus L η cv β` and
`1 / cv ^ 2 < caseTwoAlphaPlus L η cv β`. -/
theorem caseTwoAlphaPlus_gt_inv_cv_sq {L η cv β : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) (hβ : 0 < β)
    (hdisc : 0 ≤ caseTwoDisc L η cv β) :
    1 / cv < caseTwoRootPlus L η cv β ∧ 1 / cv ^ 2 < caseTwoAlphaPlus L η cv β := by
  have hroot : 1 / cv < caseTwoRootPlus L η cv β := by
    by_cases hlt : β < caseTwoBetaStar L η cv
    · exact (caseTwoDisc_pos_of_lt_betaStar hL (by linarith) hη1 hcv0 hβ hlt).2.2.2
    · have hv := inv_cv_lt_caseTwoVertex hL hη hη1 hcv0 hcv1 (not_lt.1 hlt)
      have hnum : 1 / (cv * β) = 1 / (β * cv) := by ring
      rw [hnum] at hv
      have hslope := caseTwoSlope_pos hL hβ
      rcases hdisc.lt_or_eq with hdisc_pos | hdisc_zero
      · rw [caseTwoRootPlus_def]
        exact hv.trans (div_lt_div_of_pos_right
          (lt_add_of_pos_right _ (Real.sqrt_pos.2 hdisc_pos)) (mul_pos zero_lt_two hslope))
      · rw [caseTwoRootPlus_def, ← hdisc_zero, Real.sqrt_zero, add_zero]
        exact hv
  refine ⟨hroot, ?_⟩
  rw [caseTwoAlphaPlus_def, ← one_div_pow]
  exact sq_lt_sq' (by linarith [one_div_pos.2 hcv0]) hroot

/-- `caseTwoAlphaPlus L η cv β` fails `0 < T` for every `β > 0` with `0 ≤ caseTwoDisc L η cv β`
(`si.tex` line 67). -/
theorem caseTwoAlphaPlus_infeasible {L η cv β : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) (hβ : 0 < β)
    (hdisc : 0 ≤ caseTwoDisc L η cv β) :
    caseTwoQuadratic L η cv β (Real.sqrt (caseTwoAlphaPlus L η cv β)) = 0 ∧
      delayOfGrouping L η (caseTwoAlphaPlus L η cv β) β < 0 ∧
      ∀ T : ℝ, (caseTwoAlphaPlus L η cv β, β, T) ∉ caseTwoFeasible L η cv := by
  obtain ⟨hroot, _⟩ := caseTwoAlphaPlus_gt_inv_cv_sq hL hη hη1 hcv0 hcv1 hβ hdisc
  have hroot_pos : 0 < caseTwoRootPlus L η cv β := lt_trans (one_div_pos.2 hcv0) hroot
  have halpha_pos : 0 < caseTwoAlphaPlus L η cv β := by
    rw [caseTwoAlphaPlus_def]; exact sq_pos_of_pos hroot_pos
  have hsqrt_eq : Real.sqrt (caseTwoAlphaPlus L η cv β) = caseTwoRootPlus L η cv β := by
    rw [caseTwoAlphaPlus_def, Real.sqrt_sq hroot_pos.le]
  have hq : caseTwoQuadratic L η cv β (Real.sqrt (caseTwoAlphaPlus L η cv β)) = 0 := by
    rw [hsqrt_eq, caseTwoQuadratic_eq_zero_iff hL hcv0 hβ hdisc]
    exact Or.inr rfl
  let T0 : ℝ :=
    Real.sqrt (caseTwoAlphaPlus L η cv β) *
      (1 - cv * Real.sqrt (caseTwoAlphaPlus L η cv β)) / (cv * β)
  have hgrp : groupingValue L (caseTwoAlphaPlus L η cv β) β T0 = η :=
    ((groupingValue_and_cv_eq_iff hL (by linarith) hcv0 halpha_pos hβ).2 ⟨rfl, hq⟩).1
  have hT0_eq : T0 = delayOfGrouping L η (caseTwoAlphaPlus L η cv β) β :=
    (groupingValue_eq_iff_delay hL (by linarith) hβ).1 hgrp
  have hT0_neg : T0 < 0 := by
    have h1 : 1 < cv * caseTwoRootPlus L η cv β := by
      rw [mul_comm]; exact (div_lt_iff₀ hcv0).1 hroot
    have hneg : 1 - cv * Real.sqrt (caseTwoAlphaPlus L η cv β) < 0 := by
      rw [hsqrt_eq]; linarith
    exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (Real.sqrt_pos.2 halpha_pos) hneg)
      (mul_pos hcv0 hβ)
  refine ⟨hq, hT0_eq ▸ hT0_neg, fun T hmem ↦ ?_⟩
  rw [mem_caseTwoFeasible] at hmem
  have hT_eq := (groupingValue_eq_iff_delay hL (by linarith) hβ).1 hmem.2.2.2.1
  linarith [hmem.2.2.1]

/-! ### Existence and uniqueness of `β̂₁` (`caseTwoBetaHat`) -/

private lemma hatEq_iff_phi {L η cv β : ℝ} (hL : 0 < L) (hcv : 0 < cv) (hβ : 0 < β) :
    caseTwoHatEquation L η cv β ↔
      Real.log (1 + L / β) + (1 / cv - 1) * (L / β) = -Real.log η := by
  have h1u : 0 < 1 + L / β := add_pos zero_lt_one (div_pos hL hβ)
  rw [caseTwoHatEquation_def, ← Real.log_injOn_pos.eq_iff h1u (Real.exp_pos _), Real.log_exp,
    show L * (cv - 1) / (β * cv) - Real.log η = -Real.log η - (1 / cv - 1) * (L / β) by
      field_simp [hcv.ne', hβ.ne']; ring]
  constructor <;> intro h <;> linarith

private lemma hatFun_hasDerivAt {cv u : ℝ} (hu : 0 ≤ u) :
    HasDerivAt (fun x : ℝ ↦ Real.log (1 + x) + (1 / cv - 1) * x)
      (1 / (1 + u) + (1 / cv - 1)) u := by
  have h1u : 0 < 1 + u := by linarith
  have hd_log : HasDerivAt (fun x : ℝ ↦ Real.log (1 + x)) (1 / (1 + u)) u := by
    simpa only [one_div] using ((hasDerivAt_id' u).const_add 1).log h1u.ne'
  simpa only [mul_one] using hd_log.fun_add ((hasDerivAt_id' u).const_mul (1 / cv - 1))

private lemma hatFun_strictMonoOn {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    StrictMonoOn (fun x : ℝ ↦ Real.log (1 + x) + (1 / cv - 1) * x) (Ici 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ici 0)
    (fun x hx ↦ (hatFun_hasDerivAt hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
  rw [interior_Ici] at hx
  have hx0 : 0 < x := hx
  rw [(hatFun_hasDerivAt hx0.le).deriv]
  exact add_pos (div_pos zero_lt_one (by linarith)) (sub_pos.2 (one_lt_one_div hcv0 hcv1))

private lemma hatFun_tendsto_atTop {cv : ℝ} (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    Tendsto (fun x : ℝ ↦ Real.log (1 + x) + (1 / cv - 1) * x) atTop atTop := by
  refine tendsto_atTop_mono' atTop ?_
    (Tendsto.const_mul_atTop (sub_pos.2 (one_lt_one_div hcv0 hcv1)) tendsto_id)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with x hx
  dsimp only [id_eq]
  linarith [Real.log_nonneg (by linarith : 1 ≤ 1 + x)]

/-- Existence and uniqueness of the positive solution `β > 0` to `caseTwoHatEquation L η cv β`
(`si.tex` eq. (46)). -/
theorem existsUnique_caseTwoHatEquation {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    ∃! β : ℝ, 0 < β ∧ caseTwoHatEquation L η cv β := by
  let φ : ℝ → ℝ := fun x ↦ Real.log (1 + x) + (1 / cv - 1) * x
  let y : ℝ := -Real.log η
  have hy : 0 < y := neg_pos.2 ((Real.log_neg_iff hη0).2 hη1)
  have hφ0 : φ 0 = 0 := by simp [φ]
  have hev : ∀ᶠ x in atTop, y ≤ φ x ∧ 0 < x :=
    ((hatFun_tendsto_atTop hcv0 hcv1).eventually (eventually_ge_atTop y)).and
      (eventually_gt_atTop 0)
  rcases hev.exists with ⟨M, hMy, hM0⟩
  have hcont : ContinuousOn φ (Icc 0 M) := fun x hx ↦
    (hatFun_hasDerivAt hx.1).continuousAt.continuousWithinAt
  rcases intermediate_value_Icc hM0.le hcont ⟨by linarith [hφ0, hy], hMy⟩ with ⟨u, huIcc, hu_eq⟩
  have hu_pos : 0 < u := by
    rcases lt_or_eq_of_le huIcc.1 with hlt | heq
    · exact hlt
    · rw [← heq, hφ0] at hu_eq; exact absurd hu_eq.symm hy.ne'
  refine ⟨L / u, ⟨div_pos hL hu_pos, ?_⟩, ?_⟩
  · rw [hatEq_iff_phi hL hcv0 (div_pos hL hu_pos),
      show L / (L / u) = u by field_simp [hL.ne', hu_pos.ne']]
    exact hu_eq
  · rintro β ⟨hβ, hβ_eq⟩
    rw [hatEq_iff_phi hL hcv0 hβ] at hβ_eq
    have hinj : L / β = u := (hatFun_strictMonoOn hcv0 hcv1).injOn
      (div_pos hL hβ).le hu_pos.le (by dsimp [φ, y] at hu_eq ⊢; rw [hβ_eq, hu_eq])
    rw [← hinj]; field_simp [hL.ne', hβ.ne']

/-- Unique positive rate endpoint `β̂` solving `caseTwoHatEquation L η cv β` (`si.tex` eq. (46))
for `0 < L`, `0 < η < 1`, `0 < cv < 1`, and `0` outside that domain. -/
def caseTwoBetaHat (L η cv : ℝ) : ℝ :=
  if h : 0 < L ∧ 0 < η ∧ η < 1 ∧ 0 < cv ∧ cv < 1 then
    Classical.choose
      (existsUnique_caseTwoHatEquation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
  else 0

/-- Definitional unfolding of `caseTwoBetaHat`. -/
theorem caseTwoBetaHat_def (L η cv : ℝ) :
    caseTwoBetaHat L η cv =
      if h : 0 < L ∧ 0 < η ∧ η < 1 ∧ 0 < cv ∧ cv < 1 then
        Classical.choose
          (existsUnique_caseTwoHatEquation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists
      else 0 := by
  unfold caseTwoBetaHat; rfl

/-- Specification of `caseTwoBetaHat L η cv`: `0 < β̂` and `caseTwoHatEquation L η cv β̂`. -/
theorem caseTwoBetaHat_spec {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    0 < caseTwoBetaHat L η cv ∧ caseTwoHatEquation L η cv (caseTwoBetaHat L η cv) := by
  have h : 0 < L ∧ 0 < η ∧ η < 1 ∧ 0 < cv ∧ cv < 1 := ⟨hL, hη0, hη1, hcv0, hcv1⟩
  rw [caseTwoBetaHat_def]
  split_ifs
  exact Classical.choose_spec
    (existsUnique_caseTwoHatEquation h.1 h.2.1 h.2.2.1 h.2.2.2.1 h.2.2.2.2).exists

/-- Uniqueness characterization of `caseTwoBetaHat L η cv`. -/
theorem caseTwoBetaHat_eq {L η cv β : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) (hβ : 0 < β) (heq : caseTwoHatEquation L η cv β) :
    β = caseTwoBetaHat L η cv :=
  (existsUnique_caseTwoHatEquation hL hη0 hη1 hcv0 hcv1).unique ⟨hβ, heq⟩
    (caseTwoBetaHat_spec hL hη0 hη1 hcv0 hcv1)

/-- `caseTwoBetaHat L η cv` strictly exceeds the Case 1 lower endpoint
`L / (exp (-log η) - 1)`. -/
theorem caseOneBetaLower_lt_caseTwoBetaHat {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    L / (Real.exp (-Real.log η) - 1) < caseTwoBetaHat L η cv := by
  obtain ⟨hβ, hhat⟩ := caseTwoBetaHat_spec hL hη0 hη1 hcv0 hcv1
  rw [hatEq_iff_phi hL hcv0 hβ] at hhat
  have hpos : 0 < (1 / cv - 1) * (L / caseTwoBetaHat L η cv) :=
    mul_pos (sub_pos.2 (one_lt_one_div hcv0 hcv1)) (div_pos hL hβ)
  have hexp : 1 + L / caseTwoBetaHat L η cv < Real.exp (-Real.log η) := by
    rw [← Real.exp_log (add_pos zero_lt_one (div_pos hL hβ))]
    exact Real.exp_lt_exp.2 (by linarith)
  have hU : 0 < Real.exp (-Real.log η) - 1 := by
    linarith [Real.one_lt_exp_iff.2 (neg_pos.2 ((Real.log_neg_iff hη0).2 hη1))]
  exact (div_lt_comm₀ hβ hU).1 (by linarith)

private lemma exp_sub_one_lt_two_mul {t : ℝ} (ht0 : 0 < t) (ht2 : t < Real.log 2) :
    Real.exp t - 1 < 2 * t := by
  let g : ℝ → ℝ := fun x ↦ 2 * x + 1 - Real.exp x
  have hd : ∀ x ∈ Ico (0 : ℝ) (Real.log 2), HasDerivAt g (2 - Real.exp x) x := fun x _ ↦ by
    simpa only [mul_one] using
      (((hasDerivAt_id' x).const_mul 2).add_const 1).fun_sub (Real.hasDerivAt_exp x)
  have hmono : StrictMonoOn g (Ico 0 (Real.log 2)) := by
    refine strictMonoOn_of_deriv_pos (convex_Ico 0 (Real.log 2))
      (fun x hx ↦ (hd x hx).continuousAt.continuousWithinAt) fun x hx ↦ ?_
    rw [interior_Ico] at hx
    rw [(hd x ⟨hx.1.le, hx.2⟩).deriv]
    linarith [Real.exp_lt_exp.2 hx.2, Real.exp_log zero_lt_two]
  have h0t := hmono ⟨le_rfl, Real.log_pos one_lt_two⟩ ⟨ht0.le, ht2⟩ ht0
  dsimp [g] at h0t
  simp only [mul_zero, zero_add, Real.exp_zero, sub_self] at h0t
  linarith

/-- For `0 < L`, `1 / 2 < η < 1`, and `0 < cv < 1`, `caseTwoBetaHat L η cv < caseTwoBetaStar`. -/
theorem caseTwoBetaHat_lt_caseTwoBetaStar {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    caseTwoBetaHat L η cv < caseTwoBetaStar L η cv := by
  obtain ⟨hβ, hhat⟩ := caseTwoBetaHat_spec hL (by linarith) hη1 hcv0 hcv1
  rw [hatEq_iff_phi hL hcv0 hβ] at hhat
  have hU := exp_neg_sq_mul_log_sub_one_lt_one hη hη1 hcv0 hcv1
  let y : ℝ := -Real.log η
  have hy_pos : 0 < y := neg_pos.2 (Real.log_neg (by linarith) hη1)
  have hy_lt : y < Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) hη
    rw [one_div, Real.log_inv] at h
    linarith
  let t : ℝ := cv ^ 2 * y
  have ht_pos : 0 < t := mul_pos (sq_pos_of_pos hcv0) hy_pos
  have ht_lt : t < Real.log 2 := by
    have hcv_sq : cv ^ 2 < 1 := by nlinarith
    linarith [mul_lt_mul_of_pos_right hcv_sq hy_pos]
  have hu_lt_prod : Real.exp t - 1 < cv * (1 + cv) * y := by
    have h1 := exp_sub_one_lt_two_mul ht_pos ht_lt
    have hcv_mul : cv ^ 2 < cv := by nlinarith
    dsimp [t] at h1 ⊢
    nlinarith [hy_pos]
  let uStar : ℝ := Real.exp (-cv ^ 2 * Real.log η) - 1
  have huStar_eq : uStar = L / caseTwoBetaStar L η cv := by
    rw [caseTwoBetaStar_def]
    dsimp [uStar]
    field_simp [hL.ne', hU.1.ne']
  have ht_eq : t = -cv ^ 2 * Real.log η := by dsimp [t, y]; ring
  have hphi_lt : Real.log (1 + uStar) + (1 / cv - 1) * uStar < y := by
    have h1u : Real.log (1 + uStar) = t := by
      rw [show 1 + uStar = Real.exp t by dsimp [uStar]; rw [ht_eq]; ring, Real.log_exp]
    have hmul := mul_lt_mul_of_pos_left hu_lt_prod (sub_pos.2 (one_lt_one_div hcv0 hcv1))
    have hid : (1 / cv - 1) * (cv * (1 + cv) * y) = (1 - cv ^ 2) * y := by
      field_simp [hcv0.ne']; ring
    rw [hid] at hmul
    rw [h1u, show uStar = Real.exp t - 1 by dsimp [uStar]; rw [ht_eq]]
    dsimp [t] at hmul ⊢
    linarith
  have hu_lt : uStar < L / caseTwoBetaHat L η cv := by
    by_contra hle
    have hmono := (hatFun_strictMonoOn hcv0 hcv1).monotoneOn
      (div_pos hL hβ).le hU.1.le (not_lt.1 hle)
    change Real.log (1 + L / caseTwoBetaHat L η cv) +
        (1 / cv - 1) * (L / caseTwoBetaHat L η cv) ≤
      Real.log (1 + uStar) + (1 / cv - 1) * uStar at hmono
    rw [hhat] at hmono
    exact absurd hphi_lt hmono.not_gt
  rw [huStar_eq] at hu_lt
  exact (div_lt_div_iff_of_pos_left hL (caseTwoBetaStar_pos hL (by linarith) hη1 hcv0) hβ).1 hu_lt

/-- Equivalence `caseTwoQuadratic L η cv β 1 = 0 ↔ caseTwoHatEquation L η cv β` for positive
`L`, `cv`, `β`. -/
theorem caseTwoQuadratic_eval_one_eq_zero_iff {L η cv β : ℝ} (hL : 0 < L) (hcv : 0 < cv)
    (hβ : 0 < β) :
    caseTwoQuadratic L η cv β 1 = 0 ↔ caseTwoHatEquation L η cv β := by
  rw [hatEq_iff_phi hL hcv hβ, caseTwoQuadratic_def, caseTwoSlope_def,
    log_div_add_eq_neg_log_one_add hβ hL,
    show (1 / β + -Real.log (1 + L / β) / L) * (1 : ℝ) ^ 2 - (1 / (cv * β)) * 1 -
        Real.log η / L =
      (-Real.log η - (Real.log (1 + L / β) + (1 / cv - 1) * (L / β))) / L by
      field_simp [hL.ne', hcv.ne', hβ.ne']; ring,
    div_eq_zero_iff, or_iff_left hL.ne', sub_eq_zero, eq_comm]

/-- At the lower endpoint `β = caseTwoBetaHat L η cv`, `caseTwoAlphaMinus L η cv β = 1`. -/
theorem caseTwoAlphaMinus_betaHat_eq_one {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    caseTwoAlphaMinus L η cv (caseTwoBetaHat L η cv) = 1 := by
  let β := caseTwoBetaHat L η cv
  obtain ⟨hβ, hhat⟩ := caseTwoBetaHat_spec hL (by linarith) hη1 hcv0 hcv1
  obtain ⟨hdisc, _, _, hplus⟩ := caseTwoDisc_pos_of_lt_betaStar hL (by linarith) hη1 hcv0 hβ
    (caseTwoBetaHat_lt_caseTwoBetaStar hL hη hη1 hcv0 hcv1)
  have hq1 : caseTwoQuadratic L η cv β 1 = 0 :=
    (caseTwoQuadratic_eval_one_eq_zero_iff hL hcv0 hβ).2 hhat
  rw [caseTwoQuadratic_eq_zero_iff hL hcv0 hβ hdisc.le] at hq1
  have hne : (1 : ℝ) ≠ caseTwoRootPlus L η cv β := by linarith [one_lt_one_div hcv0 hcv1]
  have hminus : caseTwoRootMinus L η cv β = 1 := hq1.elim Eq.symm (fun h ↦ absurd h hne)
  rw [caseTwoAlphaMinus_def, hminus, one_pow]

/-! ### Strict monotonicity of `caseTwoRootMinus` and `caseTwoAlphaMinus` -/

private lemma hasDerivAt_caseTwoQuadratic_beta {L η cv β x : ℝ} (hL : 0 < L) (hβ : 0 < β) :
    HasDerivAt (fun b ↦ caseTwoQuadratic L η cv b x)
      ((x / β ^ 2) * (1 / cv - L * x / (β + L))) β := by
  have heq : (fun b : ℝ ↦ caseTwoQuadratic L η cv b x) =
      fun b ↦ meanOfGrouping L η (x ^ 2) b - (x / cv) * b⁻¹ := by
    ext b; rw [caseTwoQuadratic_def, caseTwoSlope_def, meanOfGrouping_def]; ring
  rw [heq]
  have hd := (hasDerivAt_meanOfGrouping_beta (η := η) (α := x ^ 2) hL hβ).sub
    ((hasDerivAt_inv hβ.ne').const_mul (x / cv))
  convert hd using 1
  field_simp [hβ.ne', (add_pos hβ hL).ne']
  ring

private lemma strictMonoOn_caseTwoQuadratic_beta {L η cv x : ℝ} (hL : 0 < L)
    (hx0 : 0 < x) (hx1 : x ≤ 1 / cv) :
    StrictMonoOn (fun β ↦ caseTwoQuadratic L η cv β x) (Ioi 0) := by
  refine strictMonoOn_of_deriv_pos (convex_Ioi 0)
    (fun β hβ ↦ (hasDerivAt_caseTwoQuadratic_beta hL hβ).continuousAt.continuousWithinAt)
    fun β hβ ↦ ?_
  rw [interior_Ioi] at hβ
  have hβ0 : 0 < β := hβ
  rw [(hasDerivAt_caseTwoQuadratic_beta (η := η) (cv := cv) (x := x) hL hβ0).deriv]
  have hlt : L * x / (β + L) < x := by
    rw [div_lt_iff₀ (add_pos hβ0 hL)]
    nlinarith [hβ0, hx0]
  exact mul_pos (div_pos hx0 (sq_pos_of_pos hβ0)) (by linarith)

/-- `caseTwoRootMinus L η cv` is strictly increasing on `(0, caseTwoBetaStar L η cv]`. -/
theorem strictMonoOn_caseTwoRootMinus {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) :
    StrictMonoOn (caseTwoRootMinus L η cv) (Ioc 0 (caseTwoBetaStar L η cv)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  obtain ⟨hdisc₁, hx₁_pos, hx₁_lt, _⟩ :=
    caseTwoDisc_pos_of_lt_betaStar hL hη0 hη1 hcv hβ₁.1 (lt_of_lt_of_le hlt hβ₂.2)
  obtain ⟨hdisc₂, _, _, hplus₂⟩ :=
    caseTwoDisc_nonneg_of_le_betaStar hL hη0 hη1 hcv hβ₂.1 hβ₂.2
  let x₁ := caseTwoRootMinus L η cv β₁
  let x₂ := caseTwoRootMinus L η cv β₂
  have hq₁ : caseTwoQuadratic L η cv β₁ x₁ = 0 :=
    (caseTwoQuadratic_eq_zero_iff hL hcv hβ₁.1 hdisc₁.le).2 (Or.inl rfl)
  have hq₂_pos : 0 < caseTwoQuadratic L η cv β₂ x₁ := by
    linarith [strictMonoOn_caseTwoQuadratic_beta (η := η) (cv := cv) hL hx₁_pos hx₁_lt.le
      hβ₁.1 hβ₂.1 hlt]
  rw [caseTwoQuadratic_eq_factor hL hcv hβ₂.1 hdisc₂ x₁] at hq₂_pos
  have hneg_fac : x₁ - caseTwoRootPlus L η cv β₂ < 0 := by linarith
  have hpos_slope : 0 < caseTwoSlope L β₂ := caseTwoSlope_pos hL hβ₂.1
  by_contra hge
  have h1 : 0 ≤ caseTwoSlope L β₂ * (x₁ - x₂) :=
    mul_nonneg hpos_slope.le (by linarith [not_lt.1 hge])
  linarith [mul_nonpos_of_nonneg_of_nonpos h1 hneg_fac.le]

/-- `caseTwoAlphaMinus L η cv` is strictly increasing on `(0, caseTwoBetaStar L η cv]`. -/
theorem strictMonoOn_caseTwoAlphaMinus {L η cv : ℝ} (hL : 0 < L) (hη0 : 0 < η) (hη1 : η < 1)
    (hcv : 0 < cv) :
    StrictMonoOn (caseTwoAlphaMinus L η cv) (Ioc 0 (caseTwoBetaStar L η cv)) := by
  intro β₁ hβ₁ β₂ hβ₂ hlt
  have h1 := strictMonoOn_caseTwoRootMinus hL hη0 hη1 hcv hβ₁ hβ₂ hlt
  have hpos := (caseTwoDisc_pos_of_lt_betaStar hL hη0 hη1 hcv hβ₁.1
    (lt_of_lt_of_le hlt hβ₂.2)).2.1
  rw [caseTwoAlphaMinus_def, caseTwoAlphaMinus_def]
  exact sq_lt_sq' (by linarith) h1

/-! ### Exact feasibility characterization, Case 1 inclusion, and narrowed moment bounds -/

/-- Exact characterization of `caseTwoFeasible L η cv` (`0 < L`, `1 / 2 < η < 1`, `0 < cv < 1`):
`β ∈ (β̂, β*)`, `α = caseTwoAlphaMinus L η cv β`, and `T = delayOfGrouping L η α β`. -/
theorem mem_caseTwoFeasible_iff {L η cv α β T : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    (α, β, T) ∈ caseTwoFeasible L η cv ↔
      β ∈ Set.Ioo (caseTwoBetaHat L η cv) (caseTwoBetaStar L η cv) ∧
        α = caseTwoAlphaMinus L η cv β ∧ T = delayOfGrouping L η α β := by
  have hη0 : 0 < η := by linarith
  have hhat_pos : 0 < caseTwoBetaHat L η cv :=
    (caseTwoBetaHat_spec hL hη0 hη1 hcv0 hcv1).1
  have hhat_lt : caseTwoBetaHat L η cv < caseTwoBetaStar L η cv :=
    caseTwoBetaHat_lt_caseTwoBetaStar hL hη hη1 hcv0 hcv1
  have hhat_alpha : caseTwoAlphaMinus L η cv (caseTwoBetaHat L η cv) = 1 :=
    caseTwoAlphaMinus_betaHat_eq_one hL hη hη1 hcv0 hcv1
  constructor
  · intro hp
    rw [mem_caseTwoFeasible] at hp
    rcases hp with ⟨hα1, hβ, hT, hgrp, hcv_eq⟩
    have hα0 : 0 < α := zero_lt_one.trans hα1
    obtain ⟨hT_cv, hquad⟩ :=
      (groupingValue_and_cv_eq_iff hL hη0 hcv0 hα0 hβ).1 ⟨hgrp, hcv_eq⟩
    have hT_delay : T = delayOfGrouping L η α β := (groupingValue_eq_iff_delay hL hη0 hβ).1 hgrp
    have hsqrt_ub : Real.sqrt α < 1 / cv := by
      rw [Real.sqrt_lt' (one_div_pos.2 hcv0), one_div_pow]
      exact (delay_from_cv_pos_iff hcv0 hα0 hβ).1 (hT_cv ▸ hT)
    have hdisc : 0 ≤ caseTwoDisc L η cv β :=
      caseTwoDisc_nonneg_of_quadratic_le_zero hL hβ hquad.le
    have hplus : 1 / cv < caseTwoRootPlus L η cv β :=
      (caseTwoAlphaPlus_gt_inv_cv_sq hL hη hη1 hcv0 hcv1 hβ hdisc).1
    have hroot : Real.sqrt α = caseTwoRootMinus L η cv β :=
      ((caseTwoQuadratic_eq_zero_iff hL hcv0 hβ hdisc).1 hquad).elim id (fun h ↦ by linarith)
    have hα_eq : α = caseTwoAlphaMinus L η cv β := by
      rw [caseTwoAlphaMinus_def, ← hroot, Real.sq_sqrt hα0.le]
    have hβ_lt : β < caseTwoBetaStar L η cv := by
      by_contra hge
      have hge' : caseTwoBetaStar L η cv ≤ β := not_lt.1 hge
      have hq_nonneg : 0 ≤ caseTwoQuadratic L η cv β (1 / cv) := by
        rcases lt_or_eq_of_le hge' with hlt | rfl
        · exact ((caseTwoQuadratic_eval_inv_cv_pos_iff hL hη0 hη1 hcv0 hβ).2 hlt).le
        · exact ((caseTwoQuadratic_eval_inv_cv_eq_zero_iff hL hη0 hη1 hcv0 hβ).2 rfl).ge
      have hslope := caseTwoSlope_pos hL hβ
      have hv := inv_cv_lt_caseTwoVertex hL hη hη1 hcv0 hcv1 hge'
      have hmul : 0 ≤ 4 * caseTwoSlope L β * caseTwoQuadratic L η cv β (1 / cv) :=
        mul_nonneg (mul_pos (by norm_num) hslope).le hq_nonneg
      rw [four_mul_slope_mul_quadratic] at hmul
      have hpos_diff : 0 ≤ 1 / (cv * β) - 2 * caseTwoSlope L β * (1 / cv) := by
        linarith [(lt_div_iff₀ (mul_pos zero_lt_two hslope)).1 hv]
      have hsqrt_le : Real.sqrt (caseTwoDisc L η cv β) ≤
          1 / (cv * β) - 2 * caseTwoSlope L β * (1 / cv) := by
        rw [← Real.sqrt_sq hpos_diff]; exact Real.sqrt_le_sqrt (by linarith)
      have hinv_le : 1 / cv ≤ caseTwoRootMinus L η cv β := by
        rw [caseTwoRootMinus_def, le_div_iff₀ (mul_pos zero_lt_two hslope)]
        have hcomm : 1 / (cv * β) = 1 / (β * cv) := by ring
        linarith [hcomm]
      linarith
    have hβ_gt : caseTwoBetaHat L η cv < β := by
      by_contra hle
      have hmono := (strictMonoOn_caseTwoAlphaMinus hL hη0 hη1 hcv0).monotoneOn
        ⟨hβ, hβ_lt.le⟩ ⟨hhat_pos, hhat_lt.le⟩ (not_lt.1 hle)
      rw [← hα_eq, hhat_alpha] at hmono
      linarith
    exact ⟨⟨hβ_gt, hβ_lt⟩, hα_eq, hT_delay⟩
  · rintro ⟨⟨hβ_gt, hβ_lt⟩, rfl, rfl⟩
    have hβ : 0 < β := hhat_pos.trans hβ_gt
    have hα_gt1 : 1 < caseTwoAlphaMinus L η cv β := by
      have h1 := strictMonoOn_caseTwoAlphaMinus hL hη0 hη1 hcv0
        ⟨hhat_pos, hhat_lt.le⟩ ⟨hβ, hβ_lt.le⟩ hβ_gt
      linarith
    obtain ⟨hdisc, hroot_pos, hroot_lt, _⟩ :=
      caseTwoDisc_pos_of_lt_betaStar hL hη0 hη1 hcv0 hβ hβ_lt
    have hsqrt_eq : Real.sqrt (caseTwoAlphaMinus L η cv β) = caseTwoRootMinus L η cv β := by
      rw [caseTwoAlphaMinus_def, Real.sqrt_sq hroot_pos.le]
    have hquad : caseTwoQuadratic L η cv β (Real.sqrt (caseTwoAlphaMinus L η cv β)) = 0 := by
      rw [hsqrt_eq, caseTwoQuadratic_eq_zero_iff hL hcv0 hβ hdisc.le]
      exact Or.inl rfl
    let T0 : ℝ :=
      Real.sqrt (caseTwoAlphaMinus L η cv β) *
        (1 - cv * Real.sqrt (caseTwoAlphaMinus L η cv β)) / (cv * β)
    have hα0 : 0 < caseTwoAlphaMinus L η cv β := zero_lt_one.trans hα_gt1
    obtain ⟨hgrp, hcv_eq⟩ :=
      (groupingValue_and_cv_eq_iff hL hη0 hcv0 hα0 hβ).2 ⟨rfl, hquad⟩
    have hT0_eq : T0 = delayOfGrouping L η (caseTwoAlphaMinus L η cv β) β :=
      (groupingValue_eq_iff_delay hL hη0 hβ).1 hgrp
    have hT0_pos : 0 < T0 := by
      have h1 : cv * caseTwoRootMinus L η cv β < 1 := by
        rw [mul_comm]; exact (lt_div_iff₀ hcv0).1 hroot_lt
      have hsub : 0 < 1 - cv * Real.sqrt (caseTwoAlphaMinus L η cv β) := by
        rw [hsqrt_eq]; linarith
      exact div_pos (mul_pos (Real.sqrt_pos.2 hα0) hsub) (mul_pos hcv0 hβ)
    rw [mem_caseTwoFeasible]
    refine ⟨hα_gt1, hβ, hT0_eq ▸ hT0_pos, ?_, ?_⟩
    · rwa [← hT0_eq]
    · rwa [← hT0_eq]

/-- For `0 < L`, `1 / 2 < η < 1`, and `0 < cv < 1`, `caseTwoFeasible L η cv` is nonempty,
witnessed by the midpoint `(β̂ + β*) / 2`. -/
theorem caseTwoFeasible_nonempty {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η) (hη1 : η < 1)
    (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    (caseTwoFeasible L η cv).Nonempty := by
  let β := (caseTwoBetaHat L η cv + caseTwoBetaStar L η cv) / 2
  have hlt := caseTwoBetaHat_lt_caseTwoBetaStar hL hη hη1 hcv0 hcv1
  let α := caseTwoAlphaMinus L η cv β
  let T := delayOfGrouping L η α β
  refine ⟨(α, β, T), (mem_caseTwoFeasible_iff hL hη hη1 hcv0 hcv1).2 ⟨⟨?_, ?_⟩, rfl, rfl⟩⟩ <;>
    · dsimp [β]; linarith

/-- Every Case 2 feasible point projects to `caseOneFeasible L η` with `T = delayOfGrouping`. -/
theorem caseTwoFeasible_subset_caseOneFeasible {L η cv α β T : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hp : (α, β, T) ∈ caseTwoFeasible L η cv) :
    (α, β) ∈ caseOneFeasible L η ∧ T = delayOfGrouping L η α β := by
  rw [mem_caseTwoFeasible] at hp
  rcases hp with ⟨hα, hβ, hT, hgrp, _⟩
  have hT_eq : T = delayOfGrouping L η α β := (groupingValue_eq_iff_delay hL hη0 hβ).1 hgrp
  rw [mem_caseOneFeasible]
  exact ⟨⟨hα, hβ, hT_eq ▸ hT⟩, hT_eq⟩

/-- Moment identities and narrowed Case 2 variance bounds (`article_text.tex` Section 4.2):
along `caseTwoFeasible L η cv`, `Mean = √α / (cv * β)`, `Var = cv ^ 2 * Mean ^ 2`, and
`Var ∈ (cv ^ 2 * (-log η / L) ^ 2, cv ^ 2 * ((exp (-log η) - 1) / L) ^ 2)`. -/
theorem caseTwo_mean_and_var_bounds {L η cv α β T : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hp : (α, β, T) ∈ caseTwoFeasible L η cv) :
    meanOfGrouping L η α β = Real.sqrt α / (cv * β) ∧
      varOfGrouping α β = cv ^ 2 * (meanOfGrouping L η α β) ^ 2 ∧
      -(Real.log η) / L < meanOfGrouping L η α β ∧
      meanOfGrouping L η α β < (Real.exp (-Real.log η) - 1) / L ∧
      cv ^ 2 * (-(Real.log η) / L) ^ 2 < varOfGrouping α β ∧
      varOfGrouping α β < cv ^ 2 * ((Real.exp (-Real.log η) - 1) / L) ^ 2 := by
  have hp_mem := (mem_caseTwoFeasible L η cv (α, β, T)).1 hp
  rcases hp_mem with ⟨hα1, hβ, hT, _, hcv_eq⟩
  obtain ⟨hp1, hT_eq⟩ := caseTwoFeasible_subset_caseOneFeasible hL hη0 hp
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hden : α + T * β ≠ 0 := by positivity
  rw [delayedGammaCV_def] at hcv_eq
  have hαT : α + T * β = Real.sqrt α / cv := by
    rw [eq_div_iff hcv.ne', mul_comm, ← eq_div_iff hden]
    exact hcv_eq.symm
  have hmean : meanOfGrouping L η α β = Real.sqrt α / (cv * β) := by
    rw [← meanOfGrouping_eq hT_eq]
    calc α / β + T = (α + T * β) / β := by field_simp [hβ.ne']
      _ = (Real.sqrt α / cv) / β := by rw [hαT]
      _ = Real.sqrt α / (cv * β) := by ring
  have hvar : varOfGrouping α β = cv ^ 2 * (meanOfGrouping L η α β) ^ 2 := by
    rw [varOfGrouping_def, hmean, div_pow, mul_pow, Real.sq_sqrt hα0.le]
    field_simp [hcv.ne', hβ.ne']
  obtain ⟨hm_lb, hm_ub⟩ := meanOfGrouping_bounds hL hη0 hη1 hp1
  have hlb_pos : 0 < -(Real.log η) / L := div_pos (neg_pos.2 (Real.log_neg hη0 hη1)) hL
  refine ⟨hmean, hvar, hm_lb, hm_ub, ?_, ?_⟩ <;> rw [hvar]
  · exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hm_lb) (sq_pos_of_pos hcv)
  · exact mul_lt_mul_of_pos_left (sq_lt_sq' (by linarith) hm_ub) (sq_pos_of_pos hcv)

/-- Measure-theoretic mean and variance formulas along `caseTwoFeasible L η cv`. -/
theorem caseTwo_delayedGamma_mean_and_var {L η cv α β T : ℝ} (hL : 0 < L) (hη0 : 0 < η)
    (hη1 : η < 1) (hcv : 0 < cv) (hp : (α, β, T) ∈ caseTwoFeasible L η cv) :
    ∫ x, x ∂delayedGammaMeasure α β T = Real.sqrt α / (cv * β) ∧
      Var[id; delayedGammaMeasure α β T] =
        cv ^ 2 * (∫ x, x ∂delayedGammaMeasure α β T) ^ 2 := by
  have hp_mem := (mem_caseTwoFeasible L η cv (α, β, T)).1 hp
  have hα0 : 0 < α := zero_lt_one.trans hp_mem.1
  have hβ0 : 0 < β := hp_mem.2.1
  have hT_eq := (caseTwoFeasible_subset_caseOneFeasible hL hη0 hp).2
  obtain ⟨hmean, hvar, _⟩ := caseTwo_mean_and_var_bounds hL hη0 hη1 hcv hp
  rw [integral_id_delayedGammaMeasure_eq_meanOfGrouping hα0 hβ0 hT_eq,
    variance_id_delayedGammaMeasure_eq_varOfGrouping hα0 hβ0 T]
  exact ⟨hmean, hvar⟩

/-! ### Erratum 1 (`si.tex` line 78): endpoint delay `T = 0` at `β = β₁*` -/

/-- Erratum 1 counterexample (`si.tex` line 78): at the right endpoint
`β = caseTwoBetaStar L η cv` of `[β̂, β*]`, `α₁⁻(β*) = 1 / cv ^ 2` and the delay vanishes
(`T = 0`), so `(α, β, T)` is not in `caseTwoFeasible L η cv`, refuting the printed claim that
`T₁ > 0` on all of `[β̂₁, β₁*]`. -/
theorem si_line78_endpoint_delay_zero {L η cv : ℝ} (hL : 0 < L) (hη : 1 / 2 < η)
    (hη1 : η < 1) (hcv0 : 0 < cv) (hcv1 : cv < 1) :
    let β := caseTwoBetaStar L η cv
    let α := caseTwoAlphaMinus L η cv β
    let T := delayOfGrouping L η α β
    β ∈ Set.Icc (caseTwoBetaHat L η cv) (caseTwoBetaStar L η cv) ∧
      1 < α ∧ 0 < β ∧ α = 1 / cv ^ 2 ∧ T = 0 ∧ ¬ (0 < T) ∧
      groupingValue L α β T = η ∧ delayedGammaCV α β T = cv ∧
      (α, β, T) ∉ caseTwoFeasible L η cv := by
  intro β α T
  have hη0 : 0 < η := by linarith
  have hβ : 0 < β := caseTwoBetaStar_pos hL hη0 hη1 hcv0
  have hhat_lt : caseTwoBetaHat L η cv < β :=
    caseTwoBetaHat_lt_caseTwoBetaStar hL hη hη1 hcv0 hcv1
  obtain ⟨_, hα_eq⟩ := caseTwoRootMinus_betaStar_eq hL hη hη1 hcv0 hcv1
  have hα_eq' : α = 1 / cv ^ 2 := hα_eq
  have hα1 : 1 < α := by
    rw [hα_eq']
    exact one_lt_one_div (sq_pos_of_pos hcv0) (by nlinarith)
  have hα0 : 0 < α := zero_lt_one.trans hα1
  have hsqrt : Real.sqrt α = 1 / cv := by
    rw [hα_eq', Real.sqrt_div zero_le_one, Real.sqrt_one, Real.sqrt_sq hcv0.le]
  have hq0 : caseTwoQuadratic L η cv β (Real.sqrt α) = 0 := by
    rw [hsqrt]
    exact (caseTwoQuadratic_eval_inv_cv_eq_zero_iff hL hη0 hη1 hcv0 hβ).2 rfl
  have hT_zero_cv : Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) = 0 := by
    rw [hsqrt, mul_one_div_cancel hcv0.ne', sub_self, mul_zero, zero_div]
  obtain ⟨hgrp, hcv_eq⟩ :=
    (groupingValue_and_cv_eq_iff hL hη0 hcv0 hα0 hβ).2 ⟨rfl, hq0⟩
  have hT_eq : T = Real.sqrt α * (1 - cv * Real.sqrt α) / (cv * β) :=
    ((groupingValue_eq_iff_delay hL hη0 hβ).1 hgrp).symm
  have hT0 : T = 0 := hT_eq.trans hT_zero_cv
  refine ⟨⟨hhat_lt.le, le_rfl⟩, hα1, hβ, hα_eq', hT0, by linarith, ?_, ?_, ?_⟩
  · rwa [← hT_eq] at hgrp
  · rwa [← hT_eq] at hcv_eq
  · intro hmem
    rw [mem_caseTwoFeasible] at hmem
    linarith [hmem.2.2.1]

/-- Concrete RKO/U2OS `G₁` instantiation of Erratum 1 (`si.tex` line 78) together with
nonemptiness of the open Case 2 feasible region. -/
theorem rko_u2os_caseTwo_endpoint_counterexample :
    let L := growthRateOfDoublingTime 22 * (1 + (61 / 1000) / (246 / 1000))
    let η := rkoEta 0
    let cv := u2osCVs 0
    let β := caseTwoBetaStar L η cv
    let α := caseTwoAlphaMinus L η cv β
    let T := delayOfGrouping L η α β
    0 < L ∧ 1 / 2 < η ∧ η < 1 ∧ 0 < cv ∧ cv < 1 ∧
      β ∈ Set.Icc (caseTwoBetaHat L η cv) (caseTwoBetaStar L η cv) ∧
      α = 1 / cv ^ 2 ∧ T = 0 ∧ ¬ (0 < T) ∧
      (caseTwoFeasible L η cv).Nonempty := by
  intro L η cv β α T
  have hL : 0 < L := by
    dsimp [L]
    rw [growthRateOfDoublingTime_def]
    have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
    positivity
  have hη : 1 / 2 < η := by dsimp [η]; rw [rkoEta_def]; norm_num
  have hη1 : η < 1 := by dsimp [η]; rw [rkoEta_def]; norm_num
  have hcv0 : 0 < cv := by dsimp [cv]; rw [u2osCVs_def]; norm_num
  have hcv1 : cv < 1 := by dsimp [cv]; rw [u2osCVs_def]; norm_num
  obtain ⟨hmem, _, _, hα_eq, hT0, hT_not_pos, _⟩ :=
    si_line78_endpoint_delay_zero hL hη hη1 hcv0 hcv1
  exact ⟨hL, hη, hη1, hcv0, hcv1, hmem, hα_eq, hT0, hT_not_pos,
    caseTwoFeasible_nonempty hL hη hη1 hcv0 hcv1⟩

end Papers.arxiv_2603_06751
