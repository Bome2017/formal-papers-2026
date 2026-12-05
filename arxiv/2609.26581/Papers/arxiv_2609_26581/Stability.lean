module

/- Source paper attribution (adapted work): Adapted (AI-generated Lean 4 formalization) from:
   TaeHo Yoon, Sayantan Choudhury, Ezra Greenberg, Nicolas Loizou, "Polyak-Type Extragradient
   Methods for Monotone Root-Finding Problems", arXiv:2609.26581,
   https://arxiv.org/abs/2609.26581. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md. -/

public import Papers.arxiv_2609_26581.StochasticBasic

import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-!
# Strong-Monotone Stability of `DecPolyakSEG` and Printed-Bound Counterexample

This module establishes pathwise and almost-sure trajectory boundedness of `DecPolyakSEG` under
samplewise strong monotonicity, deduces uniform boundedness of the extrapolated iterates and
compact convex closed-ball localization in finite-dimensional real inner product spaces, and
provides a compiling counterexample showing that the unsquared component norm in the printed
statement of `\label{proposition:DecPolyakSEG_strong_monotone}` of arXiv:2609.26581 does not hold
without squaring.

## Main declarations

- **Stepwise recursion and critical-condition contraction**:
  `decPolyakSEG_strongMonotone_step_le`, `strongMonotone_extrap_norm_le_of_criticalCond`,
  `strongMonotone_mul_step_le_of_criticalCond`,
  `decPolyakSEG_strongMonotone_contraction_param_le`,
  `decPolyakSEGAlpha_nonneg_of_criticalCond`, `decPolyakSEG_strongMonotone_step_le_max`.
- **Repaired trajectory supremum bounds**:
  `decPolyakSEGIter_strongMonotone_norm_sub_sq_le`,
  `decPolyakSEGIter_strongMonotone_iSup_norm_sub_sq_le`,
  `decPolyakSEGIter_miniBatch_strongMonotone_norm_sub_sq_le`,
  `decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le`,
  `decPolyakSEGIter_miniBatch_strongMonotone_stability_ae`.
- **Extrapolated iterate bounds and compact convex localization**:
  `decPolyakSEG_extrap_norm_sub_le_of_strongMonotone`,
  `decPolyakSEG_miniBatch_extrap_norm_sub_le`, `decPolyakSEGStabilityRadius`,
  `decPolyakSEG_strongMonotone_mem_closedBall`,
  `decPolyakSEG_miniBatch_strongMonotone_mem_closedBall`,
  `decPolyakSEG_miniBatch_strongMonotone_localization_ae`.
- **Counterexample to the printed unsquared stability bound**:
  `stabilityErratumF`, `stabilityErratumGamma`,
  `lipschitzWith_stabilityErratumF`, `isStronglyMonotoneOperator_stabilityErratumF`,
  `finiteSumOp_stabilityErratumF`, `finiteSumOp_stabilityErratumF_zero`,
  `finiteSumOp_stabilityErratumF_eq_zero_iff`, `stabilityErratumGamma_pos`,
  `stabilityErratumGamma_step_ratio`, `antitone_stabilityErratumGamma`,
  `satisfiesCriticalCond_stabilityErratum`,
  `decPolyakSEGIter_stabilityErratum_one_norm_sq`, `stabilityErratum_printedBound_eq`,
  `stabilityErratum_printedBound_lt_iSup`, `stabilityErratum_printedBound_fails_ae`.

## Source correspondence

Anchored to `arxiv_final.tex`:

- `\label{eq:DecPolyakSEG-strong-monotone-first-step}` (lines 2251–2303),
  `\label{eq:DecPolyakSEG-strong-monotone-recursion}` (lines 2304–2364), and
  `\label{eqn:DecPolyakSEG-strong-monotone-and-critical-condition}` (lines 2365–2386):
  `decPolyakSEG_strongMonotone_step_le`, `strongMonotone_extrap_norm_le_of_criticalCond`,
  `strongMonotone_mul_step_le_of_criticalCond`,
  `decPolyakSEG_strongMonotone_contraction_param_le`,
  `decPolyakSEG_strongMonotone_step_le_max`.
- `\label{proposition:DecPolyakSEG_strong_monotone}` and repaired
  `\label{eq:DecPolyakSEG-strong-monotone-stability}` (lines 2227–2245, 2360–2412):
  `decPolyakSEGIter_miniBatch_strongMonotone_norm_sub_sq_le`,
  `decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le`,
  `decPolyakSEGIter_miniBatch_strongMonotone_stability_ae`,
  `decPolyakSEG_miniBatch_extrap_norm_sub_le`,
  `decPolyakSEG_miniBatch_strongMonotone_localization_ae` (discharging
  `\label{assumption:bounded-iterates}`).

## Formalization Notes

In `arxiv_final.tex` (line 2239,
`\label{eq:DecPolyakSEG-strong-monotone-stability}` in
`\label{proposition:DecPolyakSEG_strong_monotone}`), the second argument of the maximum is printed
as $\frac{1}{\mu^2(1-A)} \max_{1 \le i \le n} \|F_i(x_*)\|$ rather than the squared norm
$\frac{1}{\mu^2(1-A)} \max_{1 \le i \le n} \|F_i(x_*)\|^2$ produced by the recursion at line 2360.
The declarations `stabilityErratumF`, `stabilityErratum_printedBound_lt_iSup`, and
`stabilityErratum_printedBound_fails_ae` construct a 1-dimensional 2-component strongly monotone
Lipschitz system where every hypothesis holds yet $\|x_1 - x_*\|^2 = 25 > 20$ on every path.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2609_26581

/-! ### 1. Stepwise Strong-Monotone Recursion for `DecPolyakSEG` -/

section StepwiseRecursion

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma decPolyakSEG_strongMonotone_first_step
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hG : IsStronglyMonotoneOperator μ (G k))
    (hα : 0 ≤ decPolyakSEGAlpha G γ x₀ k) :
    let x := decPolyakSEGIter G γ x₀ k
    let xhat := x - γ k • G k x
    let α := decPolyakSEGAlpha G γ x₀ k
    ‖decPolyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - α * μ * ‖xhat - xStar‖ ^ 2 +
        (α / μ) * ‖G k xStar‖ ^ 2 - α * γ k * ⟪G k xhat, G k x⟫_ℝ := by
  intro x xhat α
  have hnext : decPolyakSEGIter G γ x₀ (k + 1) - xStar = (x - xStar) - α • G k xhat := by
    rw [decPolyakSEGIter_succ]; abel
  have hexp : ‖decPolyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪G k xhat, x - xStar⟫_ℝ + α ^ 2 * ‖G k xhat‖ ^ 2 := by
    rw [hnext, norm_sub_sq_real, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs,
      real_inner_smul_right, real_inner_comm (x - xStar) (G k xhat)]
    ring
  have hquad : α ^ 2 * ‖G k xhat‖ ^ 2 ≤ α * ⟪G k xhat, x - xhat⟫_ℝ := by
    simpa only [sq, mul_assoc] using
      mul_le_mul_of_nonneg_left (decPolyakSEGAlpha_mul_norm_sq_le_inner G γ x₀ k) hα
  have hsplit : ⟪G k xhat, x - xStar⟫_ℝ = ⟪G k xhat, x - xhat⟫_ℝ + ⟪G k xhat, xhat - xStar⟫_ℝ := by
    rw [← inner_add_right, sub_add_sub_cancel]
  rw [hsplit] at hexp
  have hstep1 : ‖decPolyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - α * ⟪G k xhat, x - xhat⟫_ℝ - 2 * α * ⟪G k xhat, xhat - xStar⟫_ℝ := by
    linarith [hexp, hquad]
  have hsm : μ * ‖xhat - xStar‖ ^ 2 ≤ ⟪G k xhat - G k xStar, xhat - xStar⟫_ℝ := hG xhat xStar
  have hyoung : -2 * ⟪G k xStar, xhat - xStar⟫_ℝ ≤
      (1 / μ) * ‖G k xStar‖ ^ 2 + μ * ‖xhat - xStar‖ ^ 2 := by
    have hcs : -⟪G k xStar, xhat - xStar⟫_ℝ ≤ ‖G k xStar‖ * ‖xhat - xStar‖ :=
      (neg_le_abs _).trans (abs_real_inner_le_norm _ _)
    have hsq : 0 ≤ (‖G k xStar‖ - μ * ‖xhat - xStar‖) ^ 2 := sq_nonneg _
    have hmul : 2 * μ * (‖G k xStar‖ * ‖xhat - xStar‖) ≤
        ‖G k xStar‖ ^ 2 + μ ^ 2 * ‖xhat - xStar‖ ^ 2 := by nlinarith
    have hdiv : 2 * (‖G k xStar‖ * ‖xhat - xStar‖) ≤
        (1 / μ) * ‖G k xStar‖ ^ 2 + μ * ‖xhat - xStar‖ ^ 2 := by
      have h1 : μ * (2 * (‖G k xStar‖ * ‖xhat - xStar‖)) ≤
          μ * ((1 / μ) * ‖G k xStar‖ ^ 2 + μ * ‖xhat - xStar‖ ^ 2) := by
        have hident : μ * ((1 / μ) * ‖G k xStar‖ ^ 2 + μ * ‖xhat - xStar‖ ^ 2) =
            ‖G k xStar‖ ^ 2 + μ ^ 2 * ‖xhat - xStar‖ ^ 2 := by field_simp [hμ.ne']
        linarith
      exact le_of_mul_le_mul_left h1 hμ
    linarith
  have hinner_est : -2 * ⟪G k xhat, xhat - xStar⟫_ℝ ≤
      -μ * ‖xhat - xStar‖ ^ 2 + (1 / μ) * ‖G k xStar‖ ^ 2 := by
    have hdecomp : ⟪G k xhat, xhat - xStar⟫_ℝ =
        ⟪G k xhat - G k xStar, xhat - xStar⟫_ℝ + ⟪G k xStar, xhat - xStar⟫_ℝ := by
      rw [inner_sub_left]; ring
    linarith
  have hinner_scaled := mul_le_mul_of_nonneg_left hinner_est hα
  have hinner_diff : ⟪G k xhat, x - xhat⟫_ℝ = γ k * ⟪G k xhat, G k x⟫_ℝ := by
    rw [sub_sub_cancel, real_inner_smul_right]
  rw [hinner_diff] at hstep1
  have hdiv : α * ((1 / μ) * ‖G k xStar‖ ^ 2) = (α / μ) * ‖G k xStar‖ ^ 2 := by ring
  linarith

/-- One-step strong-monotonicity recursion for `DecPolyakSEG`:
if `G k` is `μ`-strongly monotone (`0 < μ`), `0 < A < 1`, `0 ≤ γ k`, `0 ≤ α_k`, and
`SatisfiesCriticalCond (G k) A (γ k) x_k`, then
`‖x_{k+1} - xStar‖ ^ 2 ≤ (1 - (1 - A) * α_k * μ) * ‖x_k - xStar‖ ^ 2
  + (α_k / μ) * ‖G k xStar‖ ^ 2`. -/
theorem decPolyakSEG_strongMonotone_step_le
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hG : IsStronglyMonotoneOperator μ (G k))
    (hγ : 0 ≤ γ k) (hα : 0 ≤ decPolyakSEGAlpha G γ x₀ k)
    (hcrit : SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k)) :
    ‖decPolyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      (1 - (1 - A) * decPolyakSEGAlpha G γ x₀ k * μ) * ‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2 +
        (decPolyakSEGAlpha G γ x₀ k / μ) * ‖G k xStar‖ ^ 2 := by
  set x := decPolyakSEGIter G γ x₀ k
  set xhat := x - γ k • G k x
  set α := decPolyakSEGAlpha G γ x₀ k
  have hfirst := decPolyakSEG_strongMonotone_first_step (x₀ := x₀) (xStar := xStar) hμ hG hα
  have h1mA_pos : 0 < 1 - A := sub_pos.mpr hA1
  have hyoung_xhat : -‖xhat - xStar‖ ^ 2 ≤
      -(1 - A) * ‖x - xStar‖ ^ 2 + ((1 - A) / A) * ‖x - xhat‖ ^ 2 := by
    have htri : ‖x - xStar‖ ≤ ‖xhat - xStar‖ + ‖x - xhat‖ := by
      have hsub : x - xStar = (xhat - xStar) + (x - xhat) := by abel
      rw [hsub]; exact norm_add_le _ _
    have htri_sq : ‖x - xStar‖ ^ 2 ≤ (‖xhat - xStar‖ + ‖x - xhat‖) ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) htri 2
    have hident : A * (‖xhat - xStar‖ ^ 2 + ((1 - A) / A) * ‖x - xhat‖ ^ 2 -
        (1 - A) * (‖xhat - xStar‖ + ‖x - xhat‖) ^ 2) =
        (A * ‖xhat - xStar‖ - (1 - A) * ‖x - xhat‖) ^ 2 := by
      field_simp [hA0.ne']; ring
    have hnonneg : 0 ≤ ‖xhat - xStar‖ ^ 2 + ((1 - A) / A) * ‖x - xhat‖ ^ 2 -
        (1 - A) * (‖xhat - xStar‖ + ‖x - xhat‖) ^ 2 := by
      have hprod : 0 ≤ A * (‖xhat - xStar‖ ^ 2 + ((1 - A) / A) * ‖x - xhat‖ ^ 2 -
          (1 - A) * (‖xhat - xStar‖ + ‖x - xhat‖) ^ 2) := by
        rw [hident]; exact sq_nonneg _
      exact nonneg_of_mul_nonneg_right hprod hA0
    nlinarith [mul_le_mul_of_nonneg_left htri_sq h1mA_pos.le]
  have hsm_diff : μ * ‖x - xhat‖ ^ 2 ≤ γ k * ⟪G k x, G k x - G k xhat⟫_ℝ :=
    calc μ * ‖x - xhat‖ ^ 2 ≤ ⟪G k x - G k xhat, x - xhat⟫_ℝ := hG x xhat
      _ = γ k * ⟪G k x, G k x - G k xhat⟫_ℝ := by
          rw [sub_sub_cancel, real_inner_smul_right, real_inner_comm]
  have hinner_crit : (1 - A) * ‖G k x‖ ^ 2 ≤ ⟪G k xhat, G k x⟫_ℝ :=
    (le_max_left _ _).trans (inner_extrap_ge_max_of_criticalCond hA0.le hA1.le hcrit)
  have hnonpos : (1 - A) * ‖G k x‖ ^ 2 - ⟪G k x, G k xhat⟫_ℝ ≤ 0 := by
    rw [real_inner_comm]; linarith
  have hsub_inner : ⟪G k x, G k x - G k xhat⟫_ℝ = ‖G k x‖ ^ 2 - ⟪G k x, G k xhat⟫_ℝ := by
    rw [inner_sub_right, real_inner_self_eq_norm_sq]
  have hterm1 : α * μ * (-‖xhat - xStar‖ ^ 2) ≤
      α * μ * (-(1 - A) * ‖x - xStar‖ ^ 2 + ((1 - A) / A) * ‖x - xhat‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hyoung_xhat (mul_nonneg hα hμ.le)
  have hterm2 : α * ((1 - A) / A) * (μ * ‖x - xhat‖ ^ 2) ≤
      α * ((1 - A) / A) * (γ k * ⟪G k x, G k x - G k xhat⟫_ℝ) :=
    mul_le_mul_of_nonneg_left hsm_diff (mul_nonneg hα (div_nonneg h1mA_pos.le hA0.le))
  have hterm3 : (α * γ k / A) * ((1 - A) * ‖G k x‖ ^ 2 - ⟪G k x, G k xhat⟫_ℝ) ≤ 0 :=
    mul_nonpos_of_nonneg_of_nonpos (div_nonneg (mul_nonneg hα hγ) hA0.le) hnonpos
  have halg : α * ((1 - A) / A) * (γ k * (‖G k x‖ ^ 2 - ⟪G k x, G k xhat⟫_ℝ)) -
      α * γ k * ⟪G k xhat, G k x⟫_ℝ =
      (α * γ k / A) * ((1 - A) * ‖G k x‖ ^ 2 - ⟪G k x, G k xhat⟫_ℝ) := by
    rw [real_inner_comm (G k xhat) (G k x)]
    field_simp [hA0.ne']; ring
  rw [hsub_inner] at hterm2
  nlinarith

/-- Under `μ`-strong monotonicity of `G` and `SatisfiesCriticalCond G A γ x`, the extrapolated
displacement unconditionally satisfies `μ * ‖x - (x - γ • G x)‖ ≤ A * ‖G x‖`. -/
theorem strongMonotone_extrap_norm_le_of_criticalCond
    {G : E → E} {μ A γ : ℝ} {x : E}
    (hG : IsStronglyMonotoneOperator μ G) (hcrit : SatisfiesCriticalCond G A γ x) :
    μ * ‖x - (x - γ • G x)‖ ≤ A * ‖G x‖ := by
  set xhat := x - γ • G x
  by_cases h0 : ‖x - xhat‖ = 0
  · rw [h0, mul_zero]; exact (norm_nonneg _).trans (satisfiesCriticalCond_iff.mp hcrit)
  · have hpos : 0 < ‖x - xhat‖ := lt_of_le_of_ne (norm_nonneg _) (Ne.symm h0)
    have hsm : μ * ‖x - xhat‖ ^ 2 ≤ ⟪G x - G xhat, x - xhat⟫_ℝ := hG x xhat
    have hcs : ⟪G x - G xhat, x - xhat⟫_ℝ ≤ ‖G x - G xhat‖ * ‖x - xhat‖ := real_inner_le_norm _ _
    have hcr : ‖G x - G xhat‖ ≤ A * ‖G x‖ := by rw [norm_sub_rev]; exact hcrit
    have hmul : μ * ‖x - xhat‖ * ‖x - xhat‖ ≤ A * ‖G x‖ * ‖x - xhat‖ := by
      have := mul_le_mul_of_nonneg_right hcr hpos.le
      nlinarith
    exact le_of_mul_le_mul_right hmul hpos

/-- When `G x ≠ 0` and `0 ≤ γ`, `μ`-strong monotonicity and `SatisfiesCriticalCond G A γ x` imply
`μ * γ ≤ A`. -/
theorem strongMonotone_mul_step_le_of_criticalCond
    {G : E → E} {μ A γ : ℝ} {x : E}
    (hG : IsStronglyMonotoneOperator μ G) (hγ : 0 ≤ γ)
    (hcrit : SatisfiesCriticalCond G A γ x) (hGx : G x ≠ 0) :
    μ * γ ≤ A := by
  have h := strongMonotone_extrap_norm_le_of_criticalCond hG hcrit
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγ] at h
  exact le_of_mul_le_mul_right (by linarith : (μ * γ) * ‖G x‖ ≤ A * ‖G x‖) (norm_pos_iff.mpr hGx)

/-- Contraction parameter bound for `DecPolyakSEG`: when `G k x_k ≠ 0`, `μ`-strong monotonicity of
`G k` (`0 ≤ μ`), `0 ≤ A < 1`, `0 ≤ γ k`, and `SatisfiesCriticalCond (G k) A (γ k) x_k` imply
`(1 - A) * α_k * μ ≤ A` (and hence `(1 - A) * α_k * μ < 1`). -/
theorem decPolyakSEG_strongMonotone_contraction_param_le
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ : E} {μ A : ℝ} {k : ℕ}
    (hμ : 0 ≤ μ) (hA0 : 0 ≤ A) (hA1 : A < 1)
    (hG : IsStronglyMonotoneOperator μ (G k)) (hγ : 0 ≤ γ k)
    (hcrit : SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k))
    (hGx : G k (decPolyakSEGIter G γ x₀ k) ≠ 0) :
    (1 - A) * decPolyakSEGAlpha G γ x₀ k * μ ≤ A := by
  have h1mA_pos : 0 < 1 - A := sub_pos.mpr hA1
  have hα_le : decPolyakSEGAlpha G γ x₀ k ≤ γ k / (1 - A) :=
    (decPolyakSEGAlpha_le_polyakSEGStepSize G γ x₀ k).trans
      (polyakSEGStepSize_bounds_of_criticalCond hA0 hA1 hγ hcrit).2
  have hmul : (1 - A) * decPolyakSEGAlpha G γ x₀ k ≤ γ k := by
    have := mul_le_mul_of_nonneg_left hα_le h1mA_pos.le
    rwa [mul_div_cancel₀ _ h1mA_pos.ne'] at this
  calc (1 - A) * decPolyakSEGAlpha G γ x₀ k * μ ≤ γ k * μ := mul_le_mul_of_nonneg_right hmul hμ
    _ = μ * γ k := mul_comm _ _
    _ ≤ A := strongMonotone_mul_step_le_of_criticalCond hG hγ hcrit hGx

/-- Nonnegativity of `decPolyakSEGAlpha G γ x₀ k` whenever every step `j ≤ k` has `0 ≤ γ j` and
satisfies `SatisfiesCriticalCond (G j) A (γ j) x_j` with `0 ≤ A ≤ 1`. -/
theorem decPolyakSEGAlpha_nonneg_of_criticalCond
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ : E} {A : ℝ}
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) {k : ℕ}
    (hγ : ∀ j ≤ k, 0 ≤ γ j)
    (hcrit : ∀ j ≤ k, SatisfiesCriticalCond (G j) A (γ j) (decPolyakSEGIter G γ x₀ j)) :
    0 ≤ decPolyakSEGAlpha G γ x₀ k := by
  have h1A_pos : 0 < 1 + A := by linarith
  induction k with
  | zero =>
      rw [decPolyakSEGAlpha_zero]
      exact (div_nonneg (hγ 0 le_rfl) h1A_pos.le).trans
        (polyakSEGStepSize_ge_of_criticalCond hA0 hA1 (hγ 0 le_rfl) (hcrit 0 le_rfl))
  | succ k ih =>
      rw [decPolyakSEGAlpha_succ]
      refine le_min ?_ (ih (fun j hj ↦ hγ j (Nat.le_succ_of_le hj))
        (fun j hj ↦ hcrit j (Nat.le_succ_of_le hj)))
      exact (div_nonneg (hγ (k + 1) le_rfl) h1A_pos.le).trans
        (polyakSEGStepSize_ge_of_criticalCond hA0 hA1 (hγ (k + 1) le_rfl) (hcrit (k + 1) le_rfl))

/-- Unconditional one-step maximum bound for `DecPolyakSEG` (covering both `G k x_k ≠ 0` and the
stationary case `G k x_k = 0`): if `0 < μ`, `0 < A < 1`, `G k` is `μ`-strongly monotone,
`‖G k xStar‖ ^ 2 ≤ M`, and every step `j ≤ k` has `0 ≤ γ j` and satisfies the critical condition,
then `‖x_{k+1} - xStar‖ ^ 2 ≤ max (‖x_k - xStar‖ ^ 2) (M / (μ ^ 2 * (1 - A)))`. -/
theorem decPolyakSEG_strongMonotone_step_le_max
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A M : ℝ} {k : ℕ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hG : IsStronglyMonotoneOperator μ (G k))
    (hγ : ∀ j ≤ k, 0 ≤ γ j)
    (hcrit : ∀ j ≤ k, SatisfiesCriticalCond (G j) A (γ j) (decPolyakSEGIter G γ x₀ j))
    (hM : ‖G k xStar‖ ^ 2 ≤ M) :
    ‖decPolyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2 ≤
      max (‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2) (M / (μ ^ 2 * (1 - A))) := by
  by_cases hGx : G k (decPolyakSEGIter G γ x₀ k) = 0
  · have hnext : decPolyakSEGIter G γ x₀ (k + 1) = decPolyakSEGIter G γ x₀ k := by
      rw [decPolyakSEGIter_succ, hGx, smul_zero, sub_zero, hGx, smul_zero, sub_zero]
    rw [hnext]; exact le_max_left _ _
  · have hα_nonneg := decPolyakSEGAlpha_nonneg_of_criticalCond hA0.le hA1.le hγ hcrit
    have hstep := decPolyakSEG_strongMonotone_step_le (xStar := xStar) hμ hA0 hA1 hG
      (hγ k le_rfl) hα_nonneg (hcrit k le_rfl)
    have hθ_le_A := decPolyakSEG_strongMonotone_contraction_param_le hμ.le hA0.le hA1 hG
      (hγ k le_rfl) (hcrit k le_rfl) hGx
    set θ := (1 - A) * decPolyakSEGAlpha G γ x₀ k * μ
    have h1mA_pos : 0 < 1 - A := sub_pos.mpr hA1
    have hθ_nonneg : 0 ≤ θ := mul_nonneg (mul_nonneg h1mA_pos.le hα_nonneg) hμ.le
    have hθ_le_one : θ ≤ 1 := hθ_le_A.trans hA1.le
    have hterm_eq : (decPolyakSEGAlpha G γ x₀ k / μ) * M = θ * (M / (μ ^ 2 * (1 - A))) := by
      dsimp only [θ]; field_simp [hμ.ne', h1mA_pos.ne']
    have hM_mul := mul_le_mul_of_nonneg_left hM (div_nonneg hα_nonneg hμ.le)
    have h1 := mul_le_mul_of_nonneg_left (le_max_left (‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2)
      (M / (μ ^ 2 * (1 - A)))) (sub_nonneg.mpr hθ_le_one)
    have h2 := mul_le_mul_of_nonneg_left (le_max_right (‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2)
      (M / (μ ^ 2 * (1 - A)))) hθ_nonneg
    linarith

end StepwiseRecursion

/-! ### 2. Trajectory Supremum Bounds -/

section TrajectoryBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Pathwise uniform squared-distance bound for `DecPolyakSEG` with general `μ`-strongly monotone
operators `G k` satisfying `‖G k xStar‖ ^ 2 ≤ M`. -/
theorem decPolyakSEGIter_strongMonotone_norm_sub_sq_le
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A M : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hG : ∀ k, IsStronglyMonotoneOperator μ (G k))
    (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k))
    (hM : ∀ k, ‖G k xStar‖ ^ 2 ≤ M) (k : ℕ) :
    ‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2 ≤
      max (‖x₀ - xStar‖ ^ 2) (M / (μ ^ 2 * (1 - A))) := by
  induction k with
  | zero => rw [decPolyakSEGIter_zero]; exact le_max_left _ _
  | succ k ih =>
      exact (decPolyakSEG_strongMonotone_step_le_max (xStar := xStar) hμ hA0 hA1 (hG k)
        (fun j _ ↦ hγ j) (fun j _ ↦ hcrit j) (hM k)).trans (max_le ih (le_max_right _ _))

/-- Pathwise supremum bound and `BddAbove` certificate for `DecPolyakSEG` with general `μ`-strongly
monotone operators `G k`. -/
theorem decPolyakSEGIter_strongMonotone_iSup_norm_sub_sq_le
    {G : ℕ → E → E} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A M : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hG : ∀ k, IsStronglyMonotoneOperator μ (G k))
    (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k))
    (hM : ∀ k, ‖G k xStar‖ ^ 2 ≤ M) :
    BddAbove (Set.range (fun k ↦ ‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2)) ∧
      (⨆ k, ‖decPolyakSEGIter G γ x₀ k - xStar‖ ^ 2) ≤
        max (‖x₀ - xStar‖ ^ 2) (M / (μ ^ 2 * (1 - A))) := by
  have hpt := decPolyakSEGIter_strongMonotone_norm_sub_sq_le hμ hA0 hA1 hG hγ hcrit hM
  refine ⟨⟨max (‖x₀ - xStar‖ ^ 2) (M / (μ ^ 2 * (1 - A))), ?_⟩, ciSup_le hpt⟩
  rintro _ ⟨k, rfl⟩; exact hpt k

/-- Pathwise finite-sum mini-batch uniform squared-distance bound for `DecPolyakSEG` with squared
component norm `max_i ‖F i xStar‖ ^ 2`. -/
theorem decPolyakSEGIter_miniBatch_strongMonotone_norm_sub_sq_le
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Fin B → Fin n} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hF : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (miniBatchOp F (S k)) A (γ k)
      (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k)) (k : ℕ) :
    ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k - xStar‖ ^ 2 ≤
      max (‖x₀ - xStar‖ ^ 2)
        ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2) /
          (μ ^ 2 * (1 - A))) :=
  decPolyakSEGIter_strongMonotone_norm_sub_sq_le hμ hA0 hA1
    (fun j ↦ isStronglyMonotoneOperator_miniBatchOp_of_uniform (S j) hF)
    hγ hcrit (fun j ↦ norm_miniBatchOp_sq_le_sup' F (S j) xStar) k

/-- Pathwise finite-sum mini-batch supremum bound and `BddAbove` certificate for `DecPolyakSEG`
with squared component norm `max_i ‖F i xStar‖ ^ 2`. -/
theorem decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Fin B → Fin n} {γ : ℕ → ℝ} {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hF : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (miniBatchOp F (S k)) A (γ k)
      (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k)) :
    BddAbove (Set.range (fun k ↦
        ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k - xStar‖ ^ 2)) ∧
      (⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k - xStar‖ ^ 2) ≤
        max (‖x₀ - xStar‖ ^ 2)
          ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2) /
            (μ ^ 2 * (1 - A))) :=
  decPolyakSEGIter_strongMonotone_iSup_norm_sub_sq_le hμ hA0 hA1
    (fun j ↦ isStronglyMonotoneOperator_miniBatchOp_of_uniform (S j) hF)
    hγ hcrit (fun j ↦ norm_miniBatchOp_sq_le_sup' F (S j) xStar)

/-- Almost-sure strong-monotonicity stability of `DecPolyakSEG` for a mini-batch sequence
`S : ℕ → Ω → Fin B → Fin n` on a measure space `(Ω, P)` with squared component norm
`max_i ‖F i xStar‖ ^ 2`. -/
theorem decPolyakSEGIter_miniBatch_strongMonotone_stability_ae
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Ω → Fin B → Fin n} {γ : ℕ → Ω → ℝ} {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hF : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hγ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ γ k ω)
    (hcrit : ∀ᵐ ω ∂P, ∀ k,
      SatisfiesCriticalCond (miniBatchOp F (S k ω)) A (γ k ω)
        (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k)) :
    ∀ᵐ ω ∂P,
      (∀ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k - xStar‖ ^ 2 ≤
        max (‖x₀ - xStar‖ ^ 2)
          ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2) /
            (μ ^ 2 * (1 - A)))) ∧
      BddAbove (Set.range (fun k ↦
        ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k - xStar‖ ^ 2)) ∧
      (⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k - xStar‖ ^ 2) ≤
        max (‖x₀ - xStar‖ ^ 2)
          ((Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2) /
            (μ ^ 2 * (1 - A))) := by
  filter_upwards [hγ, hcrit] with ω hγ_ω hcrit_ω
  exact ⟨decPolyakSEGIter_miniBatch_strongMonotone_norm_sub_sq_le hμ hA0 hA1 hF hγ_ω hcrit_ω,
    decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le hμ hA0 hA1 hF hγ_ω hcrit_ω⟩

end TrajectoryBounds

/-! ### 3. Extrapolated Iterate Bounds and Compact Convex Localization -/

section ExtrapolatedLocalization

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Extrapolated-point distance bound under `μ`-strong monotonicity, `L`-Lipschitzness, and the
critical condition:
`‖(x - γ • G x) - xStar‖ ≤ (1 + A * (L : ℝ) / μ) * ‖x - xStar‖ + (A / μ) * ‖G xStar‖`. -/
theorem decPolyakSEG_extrap_norm_sub_le_of_strongMonotone
    {G : E → E} {L : ℝ≥0} {μ A γ : ℝ} {x xStar : E}
    (hμ : 0 < μ) (hA0 : 0 ≤ A)
    (hG_sm : IsStronglyMonotoneOperator μ G) (hG_lip : LipschitzWith L G)
    (hcrit : SatisfiesCriticalCond G A γ x) :
    ‖(x - γ • G x) - xStar‖ ≤
      (1 + A * (L : ℝ) / μ) * ‖x - xStar‖ + (A / μ) * ‖G xStar‖ := by
  set xhat := x - γ • G x
  have htri : ‖xhat - xStar‖ ≤ ‖x - xStar‖ + ‖x - xhat‖ := by
    have hsub : xhat - xStar = (x - xStar) - (x - xhat) := by abel
    rw [hsub]; exact norm_sub_le _ _
  have hdisp : ‖x - xhat‖ ≤ (A / μ) * ‖G x‖ := by
    have hsm := strongMonotone_extrap_norm_le_of_criticalCond hG_sm hcrit
    rw [div_mul_eq_mul_div, le_div_iff₀ hμ]; linarith
  have hGx : ‖G x‖ ≤ (L : ℝ) * ‖x - xStar‖ + ‖G xStar‖ := by
    have htriG : ‖G x‖ ≤ ‖G x - G xStar‖ + ‖G xStar‖ := by
      simpa [sub_add_cancel] using norm_add_le (G x - G xStar) (G xStar)
    have hlip : ‖G x - G xStar‖ ≤ (L : ℝ) * ‖x - xStar‖ := by
      simpa only [dist_eq_norm] using hG_lip.dist_le_mul x xStar
    linarith
  have hscaled := mul_le_mul_of_nonneg_left hGx (div_nonneg hA0 hμ.le)
  have hring : ‖x - xStar‖ + (A / μ) * ((L : ℝ) * ‖x - xStar‖ + ‖G xStar‖) =
      (1 + A * (L : ℝ) / μ) * ‖x - xStar‖ + (A / μ) * ‖G xStar‖ := by
    field_simp [hμ.ne']; ring
  linarith

/-- Finite-sum mini-batch extrapolated-point distance bound:
`‖x̂_k - xStar‖ ≤ (1 + A * (L : ℝ) / μ) * ‖x_k - xStar‖ + (A / μ) * max_i ‖F i xStar‖`. -/
theorem decPolyakSEG_miniBatch_extrap_norm_sub_le
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Fin B → Fin n} {γ : ℕ → ℝ} {L : ℝ≥0}
    {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 ≤ A)
    (hF_sm : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hF_lip : ∀ i, LipschitzWith L (F i)) {k : ℕ}
    (hcrit : SatisfiesCriticalCond (miniBatchOp F (S k)) A (γ k)
      (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k)) :
    let x := decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k
    ‖(x - γ k • miniBatchOp F (S k) x) - xStar‖ ≤
      (1 + A * (L : ℝ) / μ) * ‖x - xStar‖ +
        (A / μ) *
          (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖) := by
  intro x
  have h1 := decPolyakSEG_extrap_norm_sub_le_of_strongMonotone (xStar := xStar) hμ hA0
    (isStronglyMonotoneOperator_miniBatchOp_of_uniform (S k) hF_sm)
    (lipschitzWith_miniBatchOp (S k) hF_lip) hcrit
  have h2 := mul_le_mul_of_nonneg_left (norm_miniBatchOp_le_sup' F (S k) xStar)
    (div_nonneg hA0 hμ.le)
  linarith

/-- Explicit uniform localization radius enclosing both `x_k` and `x̂_k` around `xStar` under
samplewise `μ`-strong monotonicity and `L`-Lipschitzness:
`(1 + A * L / μ) * √(max initSq (M_sq / (μ ^ 2 * (1 - A)))) + (A / μ) * M_norm`. -/
noncomputable def decPolyakSEGStabilityRadius (L : ℝ≥0) (μ A initSq M_sq M_norm : ℝ) : ℝ :=
  (1 + A * (L : ℝ) / μ) * Real.sqrt (max initSq (M_sq / (μ ^ 2 * (1 - A)))) + (A / μ) * M_norm

theorem decPolyakSEGStabilityRadius_def (L : ℝ≥0) (μ A initSq M_sq M_norm : ℝ) :
    decPolyakSEGStabilityRadius L μ A initSq M_sq M_norm =
      (1 + A * (L : ℝ) / μ) * Real.sqrt (max initSq (M_sq / (μ ^ 2 * (1 - A)))) +
        (A / μ) * M_norm := rfl

/-- Nonnegativity of `decPolyakSEGStabilityRadius` when `0 < μ`, `0 ≤ A`, and `0 ≤ M_norm`. -/
theorem decPolyakSEGStabilityRadius_nonneg {L : ℝ≥0} {μ A initSq M_sq M_norm : ℝ}
    (hμ : 0 < μ) (hA0 : 0 ≤ A) (hM_norm : 0 ≤ M_norm) :
    0 ≤ decPolyakSEGStabilityRadius L μ A initSq M_sq M_norm := by
  rw [decPolyakSEGStabilityRadius_def]
  exact add_nonneg (mul_nonneg (by positivity) (Real.sqrt_nonneg _))
    (mul_nonneg (div_nonneg hA0 hμ.le) hM_norm)

/-- Pathwise uniform closed-ball localization of both iterates `x_k` and extrapolated points `x̂_k`
for general `μ`-strongly monotone, `L`-Lipschitz operators `G k`. -/
theorem decPolyakSEG_strongMonotone_mem_closedBall
    {G : ℕ → E → E} {γ : ℕ → ℝ} {L : ℝ≥0} {x₀ xStar : E} {μ A M_sq M_norm : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hG_sm : ∀ k, IsStronglyMonotoneOperator μ (G k))
    (hG_lip : ∀ k, LipschitzWith L (G k)) (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (G k) A (γ k) (decPolyakSEGIter G γ x₀ k))
    (hM_sq : ∀ k, ‖G k xStar‖ ^ 2 ≤ M_sq) (hM_norm : ∀ k, ‖G k xStar‖ ≤ M_norm) :
    let R := decPolyakSEGStabilityRadius L μ A (‖x₀ - xStar‖ ^ 2) M_sq M_norm
    (∀ k, decPolyakSEGIter G γ x₀ k ∈ Metric.closedBall xStar R ∧
      decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k) ∈
        Metric.closedBall xStar R) ∧
      BddAbove (Set.range (fun k ↦
        ‖(decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k)) - xStar‖)) := by
  intro R
  have hM_norm_nonneg : 0 ≤ M_norm := (norm_nonneg (G 0 xStar)).trans (hM_norm 0)
  have hball : ∀ k, decPolyakSEGIter G γ x₀ k ∈ Metric.closedBall xStar R ∧
      decPolyakSEGIter G γ x₀ k - γ k • G k (decPolyakSEGIter G γ x₀ k) ∈
        Metric.closedBall xStar R := by
    intro k
    set x := decPolyakSEGIter G γ x₀ k
    set xhat := x - γ k • G k x
    have hx_norm : ‖x - xStar‖ ≤
        Real.sqrt (max (‖x₀ - xStar‖ ^ 2) (M_sq / (μ ^ 2 * (1 - A)))) := by
      have := Real.sqrt_le_sqrt (decPolyakSEGIter_strongMonotone_norm_sub_sq_le
        (xStar := xStar) hμ hA0 hA1 hG_sm hγ hcrit hM_sq k)
      rwa [Real.sqrt_sq (norm_nonneg _)] at this
    have hcoeff_ge : 1 ≤ 1 + A * (L : ℝ) / μ := by
      have : 0 ≤ A * (L : ℝ) / μ := by positivity
      linarith
    have hx_R : ‖x - xStar‖ ≤ R := by
      dsimp only [R, decPolyakSEGStabilityRadius]
      have h1 := le_mul_of_one_le_left
        (Real.sqrt_nonneg (max (‖x₀ - xStar‖ ^ 2) (M_sq / (μ ^ 2 * (1 - A))))) hcoeff_ge
      have h2 : 0 ≤ (A / μ) * M_norm := mul_nonneg (div_nonneg hA0.le hμ.le) hM_norm_nonneg
      linarith
    have hxhat_le := decPolyakSEG_extrap_norm_sub_le_of_strongMonotone (xStar := xStar) hμ hA0.le
      (hG_sm k) (hG_lip k) (hcrit k)
    have hxhat_R : ‖xhat - xStar‖ ≤ R := by
      dsimp only [R, decPolyakSEGStabilityRadius]
      have h1 := mul_le_mul_of_nonneg_left hx_norm (by positivity : 0 ≤ 1 + A * (L : ℝ) / μ)
      have h2 := mul_le_mul_of_nonneg_left (hM_norm k) (div_nonneg hA0.le hμ.le)
      linarith
    exact ⟨by rwa [Metric.mem_closedBall, dist_eq_norm],
      by rwa [Metric.mem_closedBall, dist_eq_norm]⟩
  refine ⟨hball, ⟨R, ?_⟩⟩
  rintro _ ⟨k, rfl⟩
  simpa only [Metric.mem_closedBall, dist_eq_norm] using (hball k).2

/-- Pathwise finite-sum mini-batch uniform closed-ball localization of both iterates `x_k` and
extrapolated points `x̂_k`. -/
theorem decPolyakSEG_miniBatch_strongMonotone_mem_closedBall
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Fin B → Fin n} {γ : ℕ → ℝ} {L : ℝ≥0}
    {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hF_sm : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hF_lip : ∀ i, LipschitzWith L (F i)) (hγ : ∀ k, 0 ≤ γ k)
    (hcrit : ∀ k, SatisfiesCriticalCond (miniBatchOp F (S k)) A (γ k)
      (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k)) :
    let M_sq := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2)
    let M_norm := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖)
    let R := decPolyakSEGStabilityRadius L μ A (‖x₀ - xStar‖ ^ 2) M_sq M_norm
    (∀ k, decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k ∈ Metric.closedBall xStar R ∧
      decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k -
        γ k • miniBatchOp F (S k) (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k) ∈
          Metric.closedBall xStar R) ∧
      BddAbove (Set.range (fun k ↦
        ‖(decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k -
          γ k • miniBatchOp F (S k) (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j)) γ x₀ k)) -
            xStar‖)) :=
  decPolyakSEG_strongMonotone_mem_closedBall hμ hA0 hA1
    (fun j ↦ isStronglyMonotoneOperator_miniBatchOp_of_uniform (S j) hF_sm)
    (fun j ↦ lipschitzWith_miniBatchOp (S j) hF_lip)
    hγ hcrit
    (fun j ↦ norm_miniBatchOp_sq_le_sup' F (S j) xStar)
    (fun j ↦ norm_miniBatchOp_le_sup' F (S j) xStar)

/-- Almost-sure compact convex localization of `DecPolyakSEG` in any finite-dimensional real inner
product space under samplewise strong monotonicity and Lipschitz continuity: the deterministic
closed ball `Metric.closedBall xStar R` is compact and convex, contains `xStar` (in particular any
zero of `finiteSumOp F`), and almost surely contains all iterates `x_k` and extrapolated points
`x̂_k`. -/
theorem decPolyakSEG_miniBatch_strongMonotone_localization_ae
    [FiniteDimensional ℝ E]
    {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} {S : ℕ → Ω → Fin B → Fin n} {γ : ℕ → Ω → ℝ} {L : ℝ≥0}
    {x₀ xStar : E} {μ A : ℝ}
    (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1)
    (hF_sm : ∀ i, IsStronglyMonotoneOperator μ (F i))
    (hF_lip : ∀ i, LipschitzWith L (F i))
    (hγ : ∀ᵐ ω ∂P, ∀ k, 0 ≤ γ k ω)
    (hcrit : ∀ᵐ ω ∂P, ∀ k,
      SatisfiesCriticalCond (miniBatchOp F (S k ω)) A (γ k ω)
        (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k)) :
    let M_sq := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖ ^ 2)
    let M_norm := (Finset.univ : Finset (Fin n)).sup' Finset.univ_nonempty (fun i ↦ ‖F i xStar‖)
    let R := decPolyakSEGStabilityRadius L μ A (‖x₀ - xStar‖ ^ 2) M_sq M_norm
    let C := Metric.closedBall xStar R
    IsCompact C ∧ Convex ℝ C ∧ xStar ∈ C ∧
      (∀ᵐ ω ∂P,
        (∀ k,
          decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k ∈ C ∧
          decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k -
            γ k ω • miniBatchOp F (S k ω)
              (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k) ∈ C) ∧
        BddAbove (Set.range (fun k ↦
          ‖(decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k -
            γ k ω • miniBatchOp F (S k ω)
              (decPolyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k)) -
              xStar‖))) := by
  intro M_sq M_norm R C
  have hM_norm_nonneg : 0 ≤ M_norm :=
    (norm_nonneg (F 0 xStar)).trans
      (Finset.le_sup' (f := fun i : Fin n ↦ ‖F i xStar‖) (Finset.mem_univ 0))
  have hR_nonneg : 0 ≤ R := decPolyakSEGStabilityRadius_nonneg hμ hA0.le hM_norm_nonneg
  refine ⟨isCompact_closedBall xStar R, convex_closedBall xStar R,
    Metric.mem_closedBall_self hR_nonneg, ?_⟩
  filter_upwards [hγ, hcrit] with ω hγ_ω hcrit_ω
  exact decPolyakSEG_miniBatch_strongMonotone_mem_closedBall hμ hA0 hA1 hF_sm hF_lip hγ_ω hcrit_ω

end ExtrapolatedLocalization

/-! ### 4. Counterexample to the Printed Unsquared Stability Bound -/

section UnsquaredBoundCounterexample

/-- Two-component 1-dimensional strongly monotone Lipschitz finite-sum operator
`F 0 x = x + 10`, `F 1 x = x - 10`, witnessing that the unsquared component norm
`\max_i \|F_i(x_*)\|` in the strong-monotone stability bound does not suffice. -/
def stabilityErratumF : Fin 2 → ℝ → ℝ
  | ⟨0, _⟩, x => x + 10
  | ⟨1, _⟩, x => x - 10

@[simp]
theorem stabilityErratumF_zero (x : ℝ) : stabilityErratumF 0 x = x + 10 := rfl

@[simp]
theorem stabilityErratumF_one (x : ℝ) : stabilityErratumF 1 x = x - 10 := rfl

/-- Decreasing extrapolation step-size schedule `γ k = 1 / (2 * √(k + 1))` satisfying the
`DecPolyakSEG` ratio condition with `c_k = √(k + 1)` and the critical condition with `A = 1 / 2`
for `stabilityErratumF`. -/
noncomputable def stabilityErratumGamma (k : ℕ) : ℝ :=
  1 / (2 * Real.sqrt ((k : ℝ) + 1))

theorem stabilityErratumGamma_def (k : ℕ) :
    stabilityErratumGamma k = 1 / (2 * Real.sqrt ((k : ℝ) + 1)) := rfl

@[simp]
theorem stabilityErratumGamma_zero : stabilityErratumGamma 0 = 1 / 2 := by
  simp [stabilityErratumGamma]

/-- Positivity of `stabilityErratumGamma k`. -/
theorem stabilityErratumGamma_pos (k : ℕ) : 0 < stabilityErratumGamma k := by
  rw [stabilityErratumGamma_def]; positivity

/-- Exact decreasing step-size ratio `γ (k + 1) = (√(k + 1) / √(k + 2)) * γ k`. -/
theorem stabilityErratumGamma_step_ratio (k : ℕ) :
    stabilityErratumGamma (k + 1) =
      (Real.sqrt ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 2)) * stabilityErratumGamma k := by
  rw [stabilityErratumGamma_def, stabilityErratumGamma_def]
  have h1 : 0 < Real.sqrt ((k : ℝ) + 1) := Real.sqrt_pos.mpr (by positivity)
  have h2 : 0 < Real.sqrt ((k : ℝ) + 2) := Real.sqrt_pos.mpr (by positivity)
  push_cast
  rw [show (k : ℝ) + 1 + 1 = (k : ℝ) + 2 by ring]
  field_simp [h1.ne', h2.ne']

/-- Antitonicity of `stabilityErratumGamma`. -/
theorem antitone_stabilityErratumGamma : Antitone stabilityErratumGamma := by
  refine antitone_nat_of_succ_le fun k ↦ ?_
  rw [stabilityErratumGamma_step_ratio]
  have hratio : Real.sqrt ((k : ℝ) + 1) / Real.sqrt ((k : ℝ) + 2) ≤ 1 :=
    (div_le_one (Real.sqrt_pos.mpr (by positivity))).mpr (Real.sqrt_le_sqrt (by linarith))
  nlinarith [stabilityErratumGamma_pos k]

/-- Upper bound `stabilityErratumGamma k ≤ 1 / 2` for all `k`. -/
theorem stabilityErratumGamma_le_half (k : ℕ) : stabilityErratumGamma k ≤ 1 / 2 := by
  simpa only [stabilityErratumGamma_zero] using antitone_stabilityErratumGamma (Nat.zero_le k)

/-- Each component `stabilityErratumF i` is `1`-Lipschitz. -/
theorem lipschitzWith_stabilityErratumF (i : Fin 2) :
    LipschitzWith 1 (stabilityErratumF i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  fin_cases i <;> simp [dist_eq_norm]

/-- Each component `stabilityErratumF i` is `1`-strongly monotone. -/
theorem isStronglyMonotoneOperator_stabilityErratumF (i : Fin 2) :
    IsStronglyMonotoneOperator 1 (stabilityErratumF i) := by
  intro x y
  fin_cases i <;> simp [Real.norm_eq_abs, sq]

/-- The finite-sum mean operator of `stabilityErratumF` is the identity `x ↦ x`. -/
theorem finiteSumOp_stabilityErratumF (x : ℝ) :
    finiteSumOp stabilityErratumF x = x := by
  rw [finiteSumOp_apply, Fin.sum_univ_two]
  simp only [stabilityErratumF_zero, stabilityErratumF_one, smul_eq_mul]
  ring

/-- `0` is a zero of `finiteSumOp stabilityErratumF`. -/
theorem finiteSumOp_stabilityErratumF_zero :
    finiteSumOp stabilityErratumF 0 = 0 := by
  rw [finiteSumOp_stabilityErratumF]

/-- `0` is the unique zero of `finiteSumOp stabilityErratumF`. -/
theorem finiteSumOp_stabilityErratumF_eq_zero_iff (x : ℝ) :
    finiteSumOp stabilityErratumF x = 0 ↔ x = 0 := by
  rw [finiteSumOp_stabilityErratumF]

private lemma miniBatchOp_stabilityErratumF_eq (s : Fin 1 → Fin 2) :
    miniBatchOp stabilityErratumF s = stabilityErratumF (s 0) :=
  funext fun x ↦ by simp [miniBatchOp_apply]

/-- For every sample path `ω : MiniBatchPath 2 1` and every iteration `k : ℕ`,
`stabilityErratumGamma k` satisfies the stochastic critical condition with `A = 1 / 2`. -/
theorem satisfiesCriticalCond_stabilityErratum (ω : MiniBatchPath 2 1) (k : ℕ) :
    SatisfiesCriticalCond (miniBatchOp stabilityErratumF (ω k)) (1 / 2)
      (stabilityErratumGamma k)
      (decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
        stabilityErratumGamma 0 k) := by
  rw [satisfiesCriticalCond_iff]
  set x := decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
    stabilityErratumGamma 0 k
  have hlip := lipschitzWith_miniBatchOp (ω k) lipschitzWith_stabilityErratumF
  have h1 : ‖miniBatchOp stabilityErratumF (ω k)
        (x - stabilityErratumGamma k • miniBatchOp stabilityErratumF (ω k) x) -
      miniBatchOp stabilityErratumF (ω k) x‖ ≤
      1 * ‖(x - stabilityErratumGamma k • miniBatchOp stabilityErratumF (ω k) x) - x‖ := by
    simpa only [dist_eq_norm, NNReal.coe_one] using hlip.dist_le_mul
      (x - stabilityErratumGamma k • miniBatchOp stabilityErratumF (ω k) x) x
  have h2 : ‖(x - stabilityErratumGamma k • miniBatchOp stabilityErratumF (ω k) x) - x‖ =
      stabilityErratumGamma k * ‖miniBatchOp stabilityErratumF (ω k) x‖ := by
    rw [sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg (stabilityErratumGamma_pos k).le]
  rw [one_mul, h2] at h1
  exact h1.trans (mul_le_mul_of_nonneg_right (stabilityErratumGamma_le_half k) (norm_nonneg _))

/-- On every sample path `ω : MiniBatchPath 2 1`, the first `DecPolyakSEG` iterate from `x₀ = 0`
satisfies `‖x_1 - 0‖ ^ 2 = 25` (exact value `x_1 = ∓ 5`). -/
theorem decPolyakSEGIter_stabilityErratum_one_norm_sq (ω : MiniBatchPath 2 1) :
    ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
      stabilityErratumGamma 0 1 - 0‖ ^ 2 = 25 := by
  rw [decPolyakSEGIter_succ, decPolyakSEGIter_zero, decPolyakSEGAlpha_zero,
    stabilityErratumGamma_zero, sub_zero, miniBatchOp_stabilityErratumF_eq]
  rcases (by decide : ∀ i : Fin 2, i = 0 ∨ i = 1) (ω 0 0) with hs | hs
  · rw [hs]
    have hg0 : stabilityErratumF 0 0 = 10 := by simp
    have hghat : stabilityErratumF 0 ((0 : ℝ) - (1 / 2 : ℝ) • stabilityErratumF 0 0) = 5 := by
      norm_num [stabilityErratumF_zero]
    have hne : stabilityErratumF 0 ((0 : ℝ) - (1 / 2 : ℝ) • stabilityErratumF 0 0) ≠ 0 := by
      rw [hghat]; norm_num
    rw [polyakSEGStepSize_of_ne_zero hne, hghat, hg0]
    norm_num [RCLike.inner_apply, conj_trivial]
  · rw [hs]
    have hg0 : stabilityErratumF 1 0 = -10 := by simp
    have hghat : stabilityErratumF 1 ((0 : ℝ) - (1 / 2 : ℝ) • stabilityErratumF 1 0) = -5 := by
      norm_num [stabilityErratumF_one]
    have hne : stabilityErratumF 1 ((0 : ℝ) - (1 / 2 : ℝ) • stabilityErratumF 1 0) ≠ 0 := by
      rw [hghat]; norm_num
    rw [polyakSEGStepSize_of_ne_zero hne, hghat, hg0]
    norm_num [RCLike.inner_apply, conj_trivial]

/-- The unsquared stability bound evaluates to `20` on `stabilityErratumF` with `x₀ = xStar = 0`,
`μ = 1`, `A = 1 / 2`. -/
theorem stabilityErratum_printedBound_eq :
    max (‖(0 : ℝ) - 0‖ ^ 2)
      ((1 / (1 ^ 2 * (1 - (1 / 2 : ℝ)))) *
        (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖)) = 20 := by
  have hsup : (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
      (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖) = 10 := by
    refine le_antisymm ?_ ?_
    · refine Finset.sup'_le _ _ fun i _ ↦ ?_
      fin_cases i <;> norm_num
    · simp [stabilityErratumF_zero]
  rw [hsup]; norm_num

/-- On every sample path `ω : MiniBatchPath 2 1`, the supremum `⨆ k, ‖x_k - 0‖ ^ 2` strictly
exceeds the unsquared stability bound `20` (since `‖x_1 - 0‖ ^ 2 = 25 > 20`). -/
theorem stabilityErratum_printedBound_lt_iSup (ω : MiniBatchPath 2 1) :
    max (‖(0 : ℝ) - 0‖ ^ 2)
      ((1 / (1 ^ 2 * (1 - (1 / 2 : ℝ)))) *
        (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
          (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖)) <
      ⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
        stabilityErratumGamma 0 k - 0‖ ^ 2 := by
  rw [stabilityErratum_printedBound_eq]
  have hbdd : BddAbove (Set.range (fun k ↦
      ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
        stabilityErratumGamma 0 k - 0‖ ^ 2)) :=
    (decPolyakSEGIter_miniBatch_strongMonotone_iSup_norm_sub_sq_le
      (xStar := (0 : ℝ)) (μ := 1) (A := 1 / 2)
      one_pos (by norm_num) (by norm_num)
      isStronglyMonotoneOperator_stabilityErratumF
      (fun k ↦ (stabilityErratumGamma_pos k).le)
      (satisfiesCriticalCond_stabilityErratum ω)).1
  have hle : ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
      stabilityErratumGamma 0 1 - 0‖ ^ 2 ≤
      ⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
        stabilityErratumGamma 0 k - 0‖ ^ 2 :=
    le_ciSup hbdd 1
  rw [decPolyakSEGIter_stabilityErratum_one_norm_sq ω] at hle
  linarith

/-- The unsquared stability inequality fails almost surely (in fact on every path) under the
canonical i.i.d. uniform mini-batch probability measure `miniBatchMeasure 2 1`, and in particular
does not hold almost surely. -/
theorem stabilityErratum_printedBound_fails_ae :
    (∀ᵐ ω ∂(miniBatchMeasure 2 1),
      max (‖(0 : ℝ) - 0‖ ^ 2)
        ((1 / (1 ^ 2 * (1 - (1 / 2 : ℝ)))) *
          (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
            (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖)) <
        ⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
          stabilityErratumGamma 0 k - 0‖ ^ 2) ∧
    ¬ (∀ᵐ ω ∂(miniBatchMeasure 2 1),
      (⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
        stabilityErratumGamma 0 k - 0‖ ^ 2) ≤
        max (‖(0 : ℝ) - 0‖ ^ 2)
          ((1 / (1 ^ 2 * (1 - (1 / 2 : ℝ)))) *
            (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
              (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖))) := by
  have hae : ∀ᵐ ω ∂(miniBatchMeasure 2 1),
      max (‖(0 : ℝ) - 0‖ ^ 2)
        ((1 / (1 ^ 2 * (1 - (1 / 2 : ℝ)))) *
          (Finset.univ : Finset (Fin 2)).sup' Finset.univ_nonempty
            (fun i : Fin 2 ↦ ‖stabilityErratumF i 0‖)) <
        ⨆ k, ‖decPolyakSEGIter (fun j ↦ miniBatchOp stabilityErratumF (ω j))
          stabilityErratumGamma 0 k - 0‖ ^ 2 :=
    Eventually.of_forall stabilityErratum_printedBound_lt_iSup
  refine ⟨hae, fun hle ↦ ?_⟩
  have hcontra : ∀ᵐ _ω ∂(miniBatchMeasure 2 1), False := by
    filter_upwards [hae, hle] with ω hlt hle_ω
    exact not_lt_of_ge hle_ω hlt
  simp [ae_iff] at hcontra

end UnsquaredBoundCounterexample

end Papers.arxiv_2609_26581
