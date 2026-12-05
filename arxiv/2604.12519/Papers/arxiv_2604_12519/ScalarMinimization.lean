module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raghav Bongole, Tobias J. Oechtering,
   Mikael Skoglund, "Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
   Problems", arXiv:2604.12519 (v1), https://arxiv.org/abs/2604.12519v1. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Order.Bounds.Defs

import Mathlib.Topology.Order.Basic

/-!
# Scalar Minimization and Risk-Level Optimization

This file formalizes the closed-form scalar minimization function `Psi_alpha` and optimized
risk-level constant `c_alpha` from Section 4 and Appendix A (`lem:scalar-min`) of
`arXiv:2604.12519v1` (*Instantiating Bayesian CVaR lower bounds in Interactive Decision Making
Problems*).

## Main definitions and results

* `Papers.arxiv_2604_12519.scalarMinObj`: the one-dimensional objective `F_{alpha, rho}(x)`
  on `x in [0, 1/2]`.
* `Papers.arxiv_2604_12519.psiAlpha`: the piecewise closed-form minimum value `Psi_alpha(rho)`.
* `Papers.arxiv_2604_12519.cAlpha`: the optimized risk-level constant `c_alpha`.
* `Papers.arxiv_2604_12519.optimalRho`: the explicit maximizer `rho*(alpha) > 0` attaining
  `c_alpha`.
* `Papers.arxiv_2604_12519.isLeast_scalarMinObj`: proves `inf_{x in [0, 1/2]} F_{alpha, rho}(x)`
  is attained and equals `Psi_alpha(rho)`.
* `Papers.arxiv_2604_12519.isGreatest_mul_psiAlpha`: proves
  `sup_{rho >= 0} rho * Psi_alpha(rho)` is attained and equals `c_alpha`.
* `Papers.arxiv_2604_12519.cAlpha_strictMonoOn`: proves `c_alpha` increases strictly on
  `[0, 1)` and equals `2 / 27` at `alpha = 0` (`rem:comparison-with-bayes-risk`).
* `Papers.arxiv_2604_12519.psiAlpha_monoOn_alpha`: proves `alpha ↦ Psi_alpha(rho)` is
  nondecreasing on `[0, 1)` for every `rho >= 0`.

## Source correspondence

* `bare_jrnl.tex:1185-1214`: definitions of `psiAlpha` and `cAlpha`, breakpoint continuity.
* `\label{lem:scalar-min}` (`bare_jrnl.tex:1398-1584`): `isLeast_scalarMinObj`,
  `sInf_scalarMinObj`, `isGreatest_mul_psiAlpha`, `sSup_mul_psiAlpha`,
  `isGreatest_mul_psiAlpha_pos`.
* `\label{rem:comparison-with-bayes-risk}` (`bare_jrnl.tex:1368-1373`):
  `cAlpha_zero`, `cAlpha_strictMonoOn`, `psiAlpha_monoOn_alpha`.

## Formalization Notes

None for these scalar results.
-/

public section

namespace Papers.arxiv_2604_12519

/-- Scalar minimization objective
`F_{alpha, rho}(x) = 1 / 2 - x + (max (sqrt x - rho / sqrt 2) 0) ^ 2 / (1 - alpha)`. -/
noncomputable def scalarMinObj (α ρ x : ℝ) : ℝ :=
  1 / 2 - x + (max (Real.sqrt x - ρ / Real.sqrt 2) 0) ^ 2 / (1 - α)

/-- Closed-form minimum value `Psi_alpha(rho)` for `alpha in [0, 1)` and `rho >= 0`. -/
noncomputable def psiAlpha (α ρ : ℝ) : ℝ :=
  if α = 0 then
    (max (1 - ρ) 0) ^ 2 / 2
  else if ρ ≤ α then
    1 / 2 - ρ ^ 2 / (2 * α)
  else if ρ ≤ 1 then
    (1 - ρ) ^ 2 / (2 * (1 - α))
  else
    0

/-- Optimized risk-level constant `c_alpha = sup_{rho >= 0} rho * Psi_alpha(rho)`. -/
noncomputable def cAlpha (α : ℝ) : ℝ :=
  if α ≤ 1 / 3 then
    2 / (27 * (1 - α))
  else
    Real.sqrt α / (3 * Real.sqrt 3)

/-- Explicit strictly positive maximizer `rho*(alpha) > 0` attaining `c_alpha`. -/
noncomputable def optimalRho (α : ℝ) : ℝ :=
  if α ≤ 1 / 3 then 1 / 3 else Real.sqrt (α / 3)

/-- Definitional unfolding of `scalarMinObj`. -/
lemma scalarMinObj_def (α ρ x : ℝ) :
    scalarMinObj α ρ x =
      1 / 2 - x + (max (Real.sqrt x - ρ / Real.sqrt 2) 0) ^ 2 / (1 - α) := by
  rfl

/-- Pointwise evaluation of `scalarMinObj`. -/
@[simp, grind =]
lemma scalarMinObj_apply (α ρ x : ℝ) :
    scalarMinObj α ρ x =
      1 / 2 - x + (max (Real.sqrt x - ρ / Real.sqrt 2) 0) ^ 2 / (1 - α) := by
  rfl

/-- Definitional unfolding of `optimalRho`. -/
lemma optimalRho_def (α : ℝ) :
    optimalRho α = if α ≤ 1 / 3 then 1 / 3 else Real.sqrt (α / 3) := by
  rfl

/-- Evaluation of `psiAlpha` at `alpha = 0`. -/
lemma psiAlpha_zero (ρ : ℝ) : psiAlpha 0 ρ = (max (1 - ρ) 0) ^ 2 / 2 := by
  simp [psiAlpha]

/-- Evaluation of `psiAlpha` for `alpha != 0` and `rho <= alpha`. -/
lemma psiAlpha_of_le {α ρ : ℝ} (hα : α ≠ 0) (hρ : ρ ≤ α) :
    psiAlpha α ρ = 1 / 2 - ρ ^ 2 / (2 * α) := by
  simp [psiAlpha, hα, hρ]

/-- Evaluation of `psiAlpha` for `alpha != 0` and `alpha < rho <= 1`. -/
lemma psiAlpha_of_lt_of_le {α ρ : ℝ} (hα : α ≠ 0) (hαρ : α < ρ) (hρ : ρ ≤ 1) :
    psiAlpha α ρ = (1 - ρ) ^ 2 / (2 * (1 - α)) := by
  simp [psiAlpha, hα, not_le.mpr hαρ, hρ]

/-- Evaluation of `psiAlpha` for `alpha < 1 < rho`. -/
lemma psiAlpha_of_one_lt {α ρ : ℝ} (hα : α < 1) (hρ : 1 < ρ) : psiAlpha α ρ = 0 := by
  by_cases hα0 : α = 0
  · subst hα0; simp [psiAlpha, max_eq_right (by linarith : 1 - ρ ≤ 0)]
  · have h1 : ¬ ρ ≤ α := not_le.mpr (hα.trans hρ)
    have h2 : ¬ ρ ≤ 1 := not_le.mpr hρ
    simp [psiAlpha, hα0, h1, h2]

/-- Evaluation of `psiAlpha` for `alpha < 1 <= rho`. -/
@[simp]
lemma psiAlpha_of_one_le {α ρ : ℝ} (hα : α < 1) (hρ : 1 ≤ ρ) : psiAlpha α ρ = 0 := by
  rcases hρ.eq_or_lt with rfl | hlt
  · by_cases hα0 : α = 0
    · subst hα0; simp [psiAlpha]
    · simp [psiAlpha, hα0, not_le.mpr hα]
  · exact psiAlpha_of_one_lt hα hlt

/-- Continuity value check at the breakpoint `rho = alpha`: both inner branches equal
`1 / 2 - alpha / 2 = (1 - alpha) / 2`. -/
lemma psiAlpha_eq_at_alpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    psiAlpha α α = (1 - α) / 2 := by
  by_cases hαz : α = 0
  · subst hαz; rw [psiAlpha_zero]; norm_num
  · rw [psiAlpha_of_le hαz le_rfl]
    have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
    field_simp [hαp.ne']

/-- Agreement of the outer piecewise formula with `(1 - rho)^2 / (2 * (1 - alpha))` at
`rho = alpha`. -/
lemma psiAlpha_right_branch_at_alpha {α : ℝ} (hα1 : α < 1) :
    (1 - α) ^ 2 / (2 * (1 - α)) = (1 - α) / 2 := by
  have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
  field_simp [h1α]

/-- Evaluation of `cAlpha` for `alpha <= 1 / 3`. -/
lemma cAlpha_of_le {α : ℝ} (hα : α ≤ 1 / 3) : cAlpha α = 2 / (27 * (1 - α)) := by
  rw [cAlpha, ite_eq_left hα]

/-- Evaluation of `cAlpha` for `1 / 3 < alpha`. -/
lemma cAlpha_of_lt {α : ℝ} (hα : 1 / 3 < α) : cAlpha α = Real.sqrt α / (3 * Real.sqrt 3) := by
  rw [cAlpha, ite_eq_right (not_le.mpr hα)]

/-- Exact value `c_0 = 2 / 27`. -/
@[simp]
lemma cAlpha_zero : cAlpha 0 = 2 / 27 := by
  rw [cAlpha_of_le (by norm_num)]; norm_num

/-- Breakpoint value `c_{1/3} = 1 / 9`. -/
lemma cAlpha_third : cAlpha (1 / 3) = 1 / 9 := by
  rw [cAlpha_of_le le_rfl]; norm_num

/-- Strict positivity of `cAlpha` on `[0, 1)`. -/
lemma cAlpha_pos {α : ℝ} (hα1 : α < 1) : 0 < cAlpha α := by
  rcases le_or_gt α (1 / 3) with h | h
  · rw [cAlpha_of_le h]; exact div_pos (by norm_num) (by linarith)
  · rw [cAlpha_of_lt h]; exact div_pos (Real.sqrt_pos.mpr (by linarith)) (by positivity)

/-- Strict positivity of `optimalRho` for every `alpha : ℝ`. -/
lemma optimalRho_pos {α : ℝ} : 0 < optimalRho α := by
  rw [optimalRho]; split_ifs with h
  · norm_num
  · exact Real.sqrt_pos.mpr (by linarith)

/-- Nonnegativity of `psiAlpha` on `[0, 1) × [0, ∞)`. -/
lemma psiAlpha_nonneg {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    0 ≤ psiAlpha α ρ := by
  by_cases hαz : α = 0
  · subst hαz; rw [psiAlpha_zero]; positivity
  · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
    by_cases h1 : ρ ≤ α
    · rw [psiAlpha_of_le hαz h1]
      have hsq : ρ ^ 2 ≤ α ^ 2 := by nlinarith
      rw [sub_nonneg]
      calc ρ ^ 2 / (2 * α) ≤ α ^ 2 / (2 * α) :=
            div_le_div_of_nonneg_right hsq (by positivity)
        _ = α / 2 := by field_simp [hαp.ne']
        _ ≤ 1 / 2 := by linarith
    · by_cases h2 : ρ ≤ 1
      · rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) h2]
        exact div_nonneg (sq_nonneg _) (by linarith)
      · rw [psiAlpha_of_one_lt hα1 (not_le.mp h2)]

/-- Upper bound `psiAlpha alpha rho <= 1 / 2` for `alpha in [0, 1)` and `rho >= 0`. -/
lemma psiAlpha_le_half {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    psiAlpha α ρ ≤ 1 / 2 := by
  by_cases hαz : α = 0
  · subst hαz; rw [psiAlpha_zero]
    rcases le_total ρ 1 with h | h
    · rw [max_eq_left (by linarith)]
      have : (1 - ρ) ^ 2 ≤ 1 := by nlinarith
      linarith
    · rw [max_eq_right (by linarith)]; norm_num
  · by_cases h1 : ρ ≤ α
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      rw [psiAlpha_of_le hαz h1]
      have : 0 ≤ ρ ^ 2 / (2 * α) := div_nonneg (sq_nonneg _) (by positivity)
      linarith
    · by_cases h2 : ρ ≤ 1
      · rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) h2]
        have hsq : (1 - ρ) ^ 2 ≤ (1 - α) ^ 2 := by nlinarith [not_le.mp h1, sub_nonneg.mpr h2]
        have h1α : 0 < 1 - α := sub_pos.mpr hα1
        calc (1 - ρ) ^ 2 / (2 * (1 - α))
            ≤ (1 - α) ^ 2 / (2 * (1 - α)) :=
              div_le_div_of_nonneg_right hsq (by positivity)
          _ = (1 - α) / 2 := by field_simp [h1α.ne']
          _ ≤ 1 / 2 := by linarith
      · rw [psiAlpha_of_one_lt hα1 (not_le.mp h2)]; norm_num

private lemma max_div_zero {a b : ℝ} (hb : 0 ≤ b) :
    max (a / b) 0 = max a 0 / b := by
  rcases hb.eq_or_lt with rfl | _
  · simp
  · rcases le_total 0 a with ha | ha
    · rw [max_eq_left (div_nonneg ha hb), max_eq_left ha]
    · rw [max_eq_right (div_nonpos_of_nonpos_of_nonneg ha hb), max_eq_right ha, zero_div]

private lemma scalarMinObj_sq {α ρ s : ℝ} (hs : 0 ≤ s) :
    scalarMinObj α ρ (s ^ 2) =
      1 / 2 - s ^ 2 + (max (s - ρ / Real.sqrt 2) 0) ^ 2 / (1 - α) := by
  rw [scalarMinObj_def, Real.sqrt_sq hs]

private lemma psiAlpha_le_scalarMinObj_sq {α ρ s : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1)
    (hρ : 0 ≤ ρ) (hs0 : 0 ≤ s) (hs1 : s ≤ 1 / Real.sqrt 2) :
    psiAlpha α ρ ≤ scalarMinObj α ρ (s ^ 2) := by
  rw [scalarMinObj_sq hs0]
  have h1α : 0 < 1 - α := sub_pos.mpr hα1
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hr2 : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
  have hs_sq : s ^ 2 ≤ 1 / 2 := by
    have h2 : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by rw [div_pow, one_pow, hsq2]
    nlinarith
  rcases le_total s (ρ / Real.sqrt 2) with hs_le | hs_ge
  · rw [max_eq_right (sub_nonpos.mpr hs_le), zero_pow (by norm_num), zero_div, add_zero]
    rcases le_total ρ 1 with hρ1 | hρ1
    · have hs_rho_sq : s ^ 2 ≤ ρ ^ 2 / 2 := by
        have hsq : s ^ 2 ≤ (ρ / Real.sqrt 2) ^ 2 := by
          nlinarith [div_nonneg hρ (Real.sqrt_nonneg 2)]
        have hr : (ρ / Real.sqrt 2) ^ 2 = ρ ^ 2 / 2 := by rw [div_pow, hsq2]
        linarith
      by_cases hαz : α = 0
      · subst hαz; rw [psiAlpha_zero, max_eq_left (by linarith)]
        nlinarith [sq_nonneg ρ]
      · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
        by_cases h1 : ρ ≤ α
        · rw [psiAlpha_of_le hαz h1]
          have hcomp : ρ ^ 2 / 2 ≤ ρ ^ 2 / (2 * α) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            nlinarith [sq_nonneg ρ]
          linarith
        · rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) hρ1]
          have hbound : (1 - ρ) ^ 2 / (2 * (1 - α)) ≤ 1 / 2 - ρ ^ 2 / 2 := by
            rw [div_le_iff₀ (by positivity)]
            nlinarith [not_le.mp h1, sq_nonneg (1 - ρ)]
          linarith
    · rw [psiAlpha_of_one_le hα1 hρ1]; linarith
  · rw [max_eq_left (sub_nonneg.mpr hs_ge)]
    by_cases hαz : α = 0
    · subst hαz
      rw [psiAlpha_zero, sub_zero, div_one]
      have halg : 1 / 2 - s ^ 2 + (s - ρ / Real.sqrt 2) ^ 2 =
          1 / 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by
        calc 1 / 2 - s ^ 2 + (s - ρ / Real.sqrt 2) ^ 2
            = 1 / 2 - s ^ 2 + (s ^ 2 - 2 * s * (ρ / Real.sqrt 2) + (ρ / Real.sqrt 2) ^ 2) := by
              ring
          _ = 1 / 2 - s ^ 2 + (s ^ 2 - 2 * s * (ρ / Real.sqrt 2) + ρ ^ 2 / 2) := by
              rw [div_pow, hsq2]
          _ = 1 / 2 - (2 / Real.sqrt 2) * ρ * s + ρ ^ 2 / 2 := by ring
          _ = 1 / 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by
              have h2r : 2 / Real.sqrt 2 = Real.sqrt 2 := by field_simp [hr2]; exact hsq2.symm
              rw [h2r]
      have hmono : 1 / 2 - Real.sqrt 2 * ρ * (1 / Real.sqrt 2) + ρ ^ 2 / 2 ≤
          1 / 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by
        have : Real.sqrt 2 * ρ * s ≤ Real.sqrt 2 * ρ * (1 / Real.sqrt 2) :=
          mul_le_mul_of_nonneg_left hs1 (mul_nonneg (Real.sqrt_nonneg 2) hρ)
        linarith
      have hsimp : 1 / 2 - Real.sqrt 2 * ρ * (1 / Real.sqrt 2) + ρ ^ 2 / 2 =
          (1 - ρ) ^ 2 / 2 := by
        field_simp [hr2]; ring
      have hle_max : (max (1 - ρ) 0) ^ 2 / 2 ≤ (1 - ρ) ^ 2 / 2 := by
        rcases le_total ρ 1 with h | h
        · rw [max_eq_left (by linarith)]
        · rw [max_eq_right (by linarith), zero_pow (by norm_num), zero_div]; positivity
      linarith
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have h2r : 2 / Real.sqrt 2 = Real.sqrt 2 := by field_simp [hr2]; exact hsq2.symm
      by_cases h1 : ρ ≤ α
      · rw [psiAlpha_of_le hαz h1]
        have hquad : 1 / 2 - s ^ 2 + (s - ρ / Real.sqrt 2) ^ 2 / (1 - α) =
            1 / 2 - ρ ^ 2 / (2 * α) +
              (α / (1 - α)) * (s - ρ / (Real.sqrt 2 * α)) ^ 2 := by
          have hs1_exp : (s - ρ / Real.sqrt 2) ^ 2 =
              s ^ 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by
            calc (s - ρ / Real.sqrt 2) ^ 2
                = s ^ 2 - (2 / Real.sqrt 2) * ρ * s + (ρ / Real.sqrt 2) ^ 2 := by ring
              _ = s ^ 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by rw [h2r, div_pow, hsq2]
          have hs2_exp : (s - ρ / (Real.sqrt 2 * α)) ^ 2 =
              s ^ 2 - Real.sqrt 2 * ρ * s / α + ρ ^ 2 / (2 * α ^ 2) := by
            calc (s - ρ / (Real.sqrt 2 * α)) ^ 2
                = s ^ 2 - (2 / Real.sqrt 2) * ρ * s / α + (ρ / (Real.sqrt 2 * α)) ^ 2 := by ring
              _ = s ^ 2 - Real.sqrt 2 * ρ * s / α + ρ ^ 2 / (2 * α ^ 2) := by
                rw [h2r, div_pow, mul_pow, hsq2]
          rw [hs1_exp, hs2_exp]
          field_simp [h1α.ne', hαp.ne']; ring
        rw [hquad]
        have hsq_term : 0 ≤ (α / (1 - α)) * (s - ρ / (Real.sqrt 2 * α)) ^ 2 := by positivity
        linarith
      · have hρ1 : ρ ≤ 1 := by
          have : ρ / Real.sqrt 2 ≤ 1 / Real.sqrt 2 := hs_ge.trans hs1
          exact (div_le_div_iff_of_pos_right (Real.sqrt_pos.mpr (by norm_num))).mp this
        rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) hρ1]
        have hs1_exp : (s - ρ / Real.sqrt 2) ^ 2 =
            s ^ 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by
          calc (s - ρ / Real.sqrt 2) ^ 2
              = s ^ 2 - (2 / Real.sqrt 2) * ρ * s + (ρ / Real.sqrt 2) ^ 2 := by ring
            _ = s ^ 2 - Real.sqrt 2 * ρ * s + ρ ^ 2 / 2 := by rw [h2r, div_pow, hsq2]
        have hdiff : 1 / 2 - s ^ 2 + (s - ρ / Real.sqrt 2) ^ 2 / (1 - α) -
            (1 - ρ) ^ 2 / (2 * (1 - α)) =
            (1 - Real.sqrt 2 * s) * (2 * ρ - α * (1 + Real.sqrt 2 * s)) / (2 * (1 - α)) := by
          rw [hs1_exp]
          field_simp [h1α.ne']
          linear_combination -α * s ^ 2 * hsq2
        have hfac1 : 0 ≤ 1 - Real.sqrt 2 * s := by
          have hmul : Real.sqrt 2 * s ≤ Real.sqrt 2 * (1 / Real.sqrt 2) :=
            mul_le_mul_of_nonneg_left hs1 (Real.sqrt_nonneg 2)
          rw [mul_one_div_cancel hr2] at hmul
          linarith
        have hfac2 : 0 ≤ 2 * ρ - α * (1 + Real.sqrt 2 * s) := by
          have hαρ := not_le.mp h1
          nlinarith
        have hnonneg : 0 ≤
            (1 - Real.sqrt 2 * s) * (2 * ρ - α * (1 + Real.sqrt 2 * s)) / (2 * (1 - α)) :=
          div_nonneg (mul_nonneg hfac1 hfac2) (by positivity)
        linarith

/-- **Scalar minimization (`lem:scalar-min`, Part 1)**:
`Psi_alpha(rho)` is the minimum (and least value) of `F_{alpha, rho}(x)` over `x in [0, 1/2]`. -/
theorem isLeast_scalarMinObj {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    IsLeast ((scalarMinObj α ρ) '' Set.Icc 0 (1 / 2)) (psiAlpha α ρ) := by
  refine ⟨?_, ?_⟩
  · by_cases hαz : α = 0
    · refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
      subst hαz
      rw [scalarMinObj_def, psiAlpha_zero, sub_zero, div_one]
      have hsq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
        rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
      rw [sub_self, zero_add, hsq, ← sub_div, max_div_zero (Real.sqrt_nonneg 2),
        div_pow, Real.sq_sqrt (by norm_num)]
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      by_cases h1 : ρ ≤ α
      · refine ⟨ρ ^ 2 / (2 * α ^ 2), ⟨by positivity, ?_⟩, ?_⟩
        · rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
        · have hs_eq : Real.sqrt (ρ ^ 2 / (2 * α ^ 2)) = ρ / (Real.sqrt 2 * α) := by
            rw [Real.sqrt_div (sq_nonneg ρ), Real.sqrt_sq hρ, Real.sqrt_mul (by norm_num),
              Real.sqrt_sq hαp.le]
          have hge : ρ / Real.sqrt 2 ≤ ρ / (Real.sqrt 2 * α) := by
            rw [div_le_div_iff₀ (Real.sqrt_pos.mpr (by norm_num))
              (mul_pos (Real.sqrt_pos.mpr (by norm_num)) hαp)]
            have hle1 : ρ * Real.sqrt 2 * α ≤ ρ * Real.sqrt 2 * 1 :=
              mul_le_mul_of_nonneg_left hα1.le (mul_nonneg hρ (Real.sqrt_nonneg 2))
            linarith
          rw [scalarMinObj_def, hs_eq, max_eq_left (sub_nonneg.mpr hge), psiAlpha_of_le hαz h1]
          have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
          have hr2_ne : Real.sqrt 2 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
          have hsub_term : ρ / (Real.sqrt 2 * α) - ρ / Real.sqrt 2 =
              ρ * (1 - α) / (Real.sqrt 2 * α) := by
            field_simp [hr2_ne, hαp.ne']
          have hsq_term : (ρ * (1 - α) / (Real.sqrt 2 * α)) ^ 2 =
              ρ ^ 2 * (1 - α) ^ 2 / (2 * α ^ 2) := by
            rw [div_pow, mul_pow, mul_pow, Real.sq_sqrt (by norm_num)]
          rw [hsub_term, hsq_term]
          field_simp [hαp.ne', h1α]; ring
      · refine ⟨1 / 2, ⟨by norm_num, le_rfl⟩, ?_⟩
        have hsq : Real.sqrt (1 / 2) = 1 / Real.sqrt 2 := by
          rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
        rw [scalarMinObj_def, sub_self, zero_add, hsq, ← sub_div,
          max_div_zero (Real.sqrt_nonneg 2), div_pow, Real.sq_sqrt (by norm_num)]
        rcases le_total ρ 1 with hρ1 | hρ1
        · rw [max_eq_left (sub_nonneg.mpr hρ1), div_div,
            psiAlpha_of_lt_of_le hαz (not_le.mp h1) hρ1]
        · rw [max_eq_right (sub_nonpos.mpr hρ1), zero_pow (by norm_num), zero_div, zero_div,
            psiAlpha_of_one_le hα1 hρ1]
  · rintro _ ⟨x, hx, rfl⟩
    have hs0 : 0 ≤ Real.sqrt x := Real.sqrt_nonneg x
    have hs1 : Real.sqrt x ≤ 1 / Real.sqrt 2 := by
      rw [← Real.sqrt_one, ← Real.sqrt_div (by norm_num)]
      exact Real.sqrt_le_sqrt hx.2
    simpa only [Real.sq_sqrt hx.1] using psiAlpha_le_scalarMinObj_sq hα0 hα1 hρ hs0 hs1

/-- Infimum formulation of `lem:scalar-min`, Part 1:
`sInf (F_{alpha, rho} '' [0, 1/2]) = Psi_alpha(rho)`. -/
theorem sInf_scalarMinObj {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    sInf ((scalarMinObj α ρ) '' Set.Icc 0 (1 / 2)) = psiAlpha α ρ :=
  (isLeast_scalarMinObj hα0 hα1 hρ).csInf_eq

/-- Pointwise lower bound `Psi_alpha(rho) <= F_{alpha, rho}(x)` for `x in [0, 1/2]`. -/
theorem psiAlpha_le_scalarMinObj {α ρ x : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ)
    (hx : x ∈ Set.Icc 0 (1 / 2)) :
    psiAlpha α ρ ≤ scalarMinObj α ρ x :=
  (isLeast_scalarMinObj hα0 hα1 hρ).2 ⟨x, hx, rfl⟩

private lemma mul_one_sub_sq_le_four_div_twenty_seven {ρ : ℝ} (hρ1 : ρ ≤ 1) :
    ρ * (1 - ρ) ^ 2 ≤ 4 / 27 := by
  have hid : 4 / 27 - ρ * (1 - ρ) ^ 2 = (4 - 3 * ρ) * (3 * ρ - 1) ^ 2 / 27 := by ring
  have hnonneg : 0 ≤ (4 - 3 * ρ) * (3 * ρ - 1) ^ 2 / 27 :=
    div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by norm_num)
  linarith

private lemma mul_psiAlpha_le_cAlpha {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    ρ * psiAlpha α ρ ≤ cAlpha α := by
  rcases le_or_gt 1 ρ with hρ1 | hρ1
  · rw [psiAlpha_of_one_le hα1 hρ1, mul_zero]; exact (cAlpha_pos hα1).le
  · by_cases hαz : α = 0
    · subst hαz
      rw [psiAlpha_zero, max_eq_left (by linarith), cAlpha_zero]
      linarith [mul_one_sub_sq_le_four_div_twenty_seven hρ1.le]
    · have hαp : 0 < α := lt_of_le_of_ne hα0 (Ne.symm hαz)
      have h1α : 0 < 1 - α := sub_pos.mpr hα1
      rcases le_or_gt α (1 / 3) with hα3 | hα3
      · rw [cAlpha_of_le hα3]
        by_cases h1 : ρ ≤ α
        · rw [psiAlpha_of_le hαz h1]
          have hbranch1 : ρ * (1 / 2 - ρ ^ 2 / (2 * α)) ≤ α * (1 - α) / 2 := by
            have hdiff : α * (1 - α) / 2 - ρ * (1 / 2 - ρ ^ 2 / (2 * α)) =
                ((α - ρ) * (α * (1 - α) - ρ * (α + ρ))) / (2 * α) := by
              field_simp [hαp.ne']; ring
            have hnum_inner : 0 ≤ α * (1 - α) - ρ * (α + ρ) := by
              have hle_prod : ρ * (α + ρ) ≤ α * (2 * α) := by nlinarith
              nlinarith
            have hq : 0 ≤ ((α - ρ) * (α * (1 - α) - ρ * (α + ρ))) / (2 * α) :=
              div_nonneg (mul_nonneg (by linarith) hnum_inner) (by positivity)
            linarith
          have hbranch2 : α * (1 - α) / 2 ≤ 2 / (27 * (1 - α)) := by
            rw [div_le_div_iff₀ (by norm_num) (by positivity)]
            have hfac : 4 - 27 * α * (1 - α) ^ 2 = (4 - 3 * α) * (1 - 3 * α) ^ 2 := by ring
            nlinarith [sq_nonneg (1 - 3 * α)]
          exact hbranch1.trans hbranch2
        · rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) hρ1.le]
          calc ρ * ((1 - ρ) ^ 2 / (2 * (1 - α)))
              = (ρ * (1 - ρ) ^ 2) / (2 * (1 - α)) := by ring
            _ ≤ (4 / 27) / (2 * (1 - α)) :=
                div_le_div_of_nonneg_right
                  (mul_one_sub_sq_le_four_div_twenty_seven hρ1.le) (by positivity)
            _ = 2 / (27 * (1 - α)) := by field_simp [h1α.ne']; ring
      · rw [cAlpha_of_lt hα3]
        set s := Real.sqrt (α / 3)
        have hs_pos : 0 < s := Real.sqrt_pos.mpr (by positivity)
        have hs_sq : s ^ 2 = α / 3 := Real.sq_sqrt (by positivity)
        have h3s2 : α = 3 * s ^ 2 := by linarith
        have htarget : Real.sqrt α / (3 * Real.sqrt 3) = s / 3 := by
          dsimp [s]; rw [Real.sqrt_div hα0 3]; ring
        rw [htarget]
        by_cases h1 : ρ ≤ α
        · rw [psiAlpha_of_le hαz h1]
          have hdiff : s / 3 - ρ * (1 / 2 - ρ ^ 2 / (2 * α)) =
              (ρ + 2 * s) * (ρ - s) ^ 2 / (2 * α) := by
            field_simp [hαp.ne']
            linear_combination (2 * s - 3 * ρ) * h3s2
          have hnonneg : 0 ≤ (ρ + 2 * s) * (ρ - s) ^ 2 / (2 * α) :=
            div_nonneg (mul_nonneg (by linarith) (sq_nonneg _)) (by positivity)
          linarith
        · rw [psiAlpha_of_lt_of_le hαz (not_le.mp h1) hρ1.le]
          have hmono : ρ * (1 - ρ) ^ 2 ≤ α * (1 - α) ^ 2 := by
            have hkey : α * (1 - α) ^ 2 - ρ * (1 - ρ) ^ 2 =
                (ρ - α) * (α * (ρ - α) + (1 - ρ) * (2 * α + ρ - 1)) := by ring
            have h1_pos : 0 ≤ ρ - α := by linarith [not_le.mp h1]
            have hfac2 : 0 ≤ α * (ρ - α) + (1 - ρ) * (2 * α + ρ - 1) := by nlinarith
            nlinarith
          have h1 : ρ * ((1 - ρ) ^ 2 / (2 * (1 - α))) ≤ α * (1 - α) / 2 := by
            calc ρ * ((1 - ρ) ^ 2 / (2 * (1 - α)))
                = (ρ * (1 - ρ) ^ 2) / (2 * (1 - α)) := by ring
              _ ≤ (α * (1 - α) ^ 2) / (2 * (1 - α)) :=
                  div_le_div_of_nonneg_right hmono (by positivity)
              _ = α * (1 - α) / 2 := by field_simp [h1α.ne']
          have h2 : α * (1 - α) / 2 ≤ s / 3 := by
            have hdiff : s / 3 - α * (1 - α) / 2 =
                s * (3 * s + 2) * (3 * s - 1) ^ 2 / 6 := by
              rw [h3s2]; ring
            have hnonneg : 0 ≤ s * (3 * s + 2) * (3 * s - 1) ^ 2 / 6 :=
              div_nonneg (mul_nonneg (by positivity) (sq_nonneg _)) (by norm_num)
            linarith
          exact h1.trans h2

/-- Attainment of `cAlpha` at the explicit strictly positive maximizer `optimalRho alpha`:
`optimalRho alpha * Psi_alpha(optimalRho alpha) = c_alpha`. -/
theorem optimalRho_mul_psiAlpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    optimalRho α * psiAlpha α (optimalRho α) = cAlpha α := by
  rw [optimalRho_def]
  rcases le_or_gt α (1 / 3) with hα3 | hα3
  · rw [ite_eq_left hα3, cAlpha_of_le hα3]
    by_cases hαz : α = 0
    · subst hαz; rw [psiAlpha_zero]; norm_num
    · rcases hα3.eq_or_lt with rfl | hlt
      · rw [psiAlpha_of_le hαz le_rfl]; norm_num
      · rw [psiAlpha_of_lt_of_le hαz hlt (by norm_num)]
        have h1α : 1 - α ≠ 0 := (sub_pos.mpr hα1).ne'
        field_simp [h1α]; ring
  · rw [ite_eq_right (not_le.mpr hα3), cAlpha_of_lt hα3]
    have hαp : 0 < α := by linarith
    have hs_le : Real.sqrt (α / 3) ≤ α := by
      have hsq : Real.sqrt (α / 3) ^ 2 ≤ α ^ 2 := by
        rw [Real.sq_sqrt (by positivity)]; nlinarith
      nlinarith [Real.sqrt_nonneg (α / 3)]
    rw [psiAlpha_of_le hαp.ne' hs_le, Real.sq_sqrt (by positivity), Real.sqrt_div hα0 3]
    have hr3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hαp.ne', hr3]; ring

/-- **Risk-level optimization (`lem:scalar-min`, Part 2)**:
`c_alpha` is the maximum (and greatest value) of `rho * Psi_alpha(rho)` over `rho >= 0`. -/
theorem isGreatest_mul_psiAlpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsGreatest ((fun ρ ↦ ρ * psiAlpha α ρ) '' Set.Ici 0) (cAlpha α) :=
  ⟨⟨optimalRho α, optimalRho_pos.le, optimalRho_mul_psiAlpha hα0 hα1⟩,
    by rintro _ ⟨ρ, hρ, rfl⟩; exact mul_psiAlpha_le_cAlpha hα0 hα1 hρ⟩

/-- Strict-positivity refinement of `lem:scalar-min`, Part 2:
`c_alpha` is also the greatest value of `rho * Psi_alpha(rho)` over `rho > 0`. -/
theorem isGreatest_mul_psiAlpha_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    IsGreatest ((fun ρ ↦ ρ * psiAlpha α ρ) '' Set.Ioi 0) (cAlpha α) :=
  ⟨⟨optimalRho α, optimalRho_pos, optimalRho_mul_psiAlpha hα0 hα1⟩,
    by rintro _ ⟨ρ, hρ : 0 < ρ, rfl⟩; exact mul_psiAlpha_le_cAlpha hα0 hα1 hρ.le⟩

/-- Supremum formulation of `lem:scalar-min`, Part 2:
`sSup ((fun rho => rho * Psi_alpha(rho)) '' [0, ∞)) = c_alpha`. -/
theorem sSup_mul_psiAlpha {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    sSup ((fun ρ ↦ ρ * psiAlpha α ρ) '' Set.Ici 0) = cAlpha α :=
  (isGreatest_mul_psiAlpha hα0 hα1).csSup_eq

/-- Supremum formulation over `rho > 0`:
`sSup ((fun rho => rho * Psi_alpha(rho)) '' (0, ∞)) = c_alpha`. -/
theorem sSup_mul_psiAlpha_pos {α : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) :
    sSup ((fun ρ ↦ ρ * psiAlpha α ρ) '' Set.Ioi 0) = cAlpha α :=
  (isGreatest_mul_psiAlpha_pos hα0 hα1).csSup_eq

/-- Pointwise upper bound `rho * Psi_alpha(rho) <= c_alpha` for `alpha in [0, 1)` and `rho >= 0`. -/
theorem mul_psiAlpha_le {α ρ : ℝ} (hα0 : 0 ≤ α) (hα1 : α < 1) (hρ : 0 ≤ ρ) :
    ρ * psiAlpha α ρ ≤ cAlpha α :=
  mul_psiAlpha_le_cAlpha hα0 hα1 hρ

/-- Monotonicity of `alpha ↦ Psi_alpha(rho)` on `[0, 1)` for every `rho >= 0`
(`rem:comparison-with-bayes-risk`). -/
theorem psiAlpha_monoOn_alpha {ρ : ℝ} (hρ : 0 ≤ ρ) :
    MonotoneOn (fun α ↦ psiAlpha α ρ) (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hle
  obtain ⟨x, hx, hx_eq⟩ := (isLeast_scalarMinObj hα₂.1 hα₂.2 hρ).1
  calc psiAlpha α₁ ρ ≤ scalarMinObj α₁ ρ x := psiAlpha_le_scalarMinObj hα₁.1 hα₁.2 hρ hx
    _ ≤ scalarMinObj α₂ ρ x := by
        rw [scalarMinObj_def, scalarMinObj_def]
        have h1 : 0 < 1 - α₂ := sub_pos.mpr hα₂.2
        have h2 : 1 - α₂ ≤ 1 - α₁ := by linarith
        gcongr
    _ = psiAlpha α₂ ρ := hx_eq

/-- **Strict monotonicity of `c_alpha` on `[0, 1)` (`rem:comparison-with-bayes-risk`)**:
the risk-level constant `c_alpha` increases strictly with `alpha in [0, 1)`, so for every
`alpha in (0, 1)` one has `c_alpha > c_0 = 2 / 27`. -/
theorem cAlpha_strictMonoOn : StrictMonoOn cAlpha (Set.Ico 0 1) := by
  intro α₁ hα₁ α₂ hα₂ hlt
  have hthird_right : Real.sqrt (1 / 3) / (3 * Real.sqrt 3) = 1 / 9 := by
    rw [Real.sqrt_div (by norm_num), Real.sqrt_one]
    have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hr3 : Real.sqrt 3 ≠ 0 := Real.sqrt_ne_zero'.mpr (by norm_num)
    field_simp [hr3]
    linear_combination -3 * hsq3
  rcases le_or_gt α₂ (1 / 3) with h2 | h2
  · have h1 : α₁ < 1 / 3 := hlt.trans_le h2
    rw [cAlpha_of_le h1.le, cAlpha_of_le h2]
    exact div_lt_div_of_pos_left (by norm_num) (by linarith [hα₂.2]) (by linarith)
  · rcases le_or_gt α₁ (1 / 3) with h1 | h1
    · have hle_third : cAlpha α₁ ≤ 1 / 9 := by
        rw [cAlpha_of_le h1, div_le_div_iff₀ (by linarith [hα₁.2]) (by norm_num)]
        linarith
      have hlt_third : 1 / 9 < cAlpha α₂ := by
        rw [cAlpha_of_lt h2, ← hthird_right]
        exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by norm_num) h2) (by positivity)
      exact hle_third.trans_lt hlt_third
    · rw [cAlpha_of_lt h1, cAlpha_of_lt h2]
      exact div_lt_div_of_pos_right (Real.sqrt_lt_sqrt (by linarith) hlt) (by positivity)

/-- For every positive risk level `alpha in (0, 1)`, the tail-sensitive constant `c_alpha`
strictly exceeds the expected-risk constant `c_0 = 2 / 27` (`rem:comparison-with-bayes-risk`). -/
theorem two_div_twenty_seven_lt_cAlpha {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    2 / 27 < cAlpha α := by
  simpa only [cAlpha_zero] using cAlpha_strictMonoOn ⟨le_rfl, zero_lt_one⟩ ⟨hα0.le, hα1⟩ hα0

end Papers.arxiv_2604_12519
