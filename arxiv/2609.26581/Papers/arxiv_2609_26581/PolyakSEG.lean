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

import Mathlib.MeasureTheory.Function.ConditionalExpectation.CondJensen
import Mathlib.Probability.ConditionalExpectation

/-!
# PolyakSEG: Interpolated Convergence and Necessity of Interpolation

This module formalizes the convergence theory of `PolyakSEG` under the interpolation condition
and the necessity-of-interpolation counterexample for arXiv:2609.26581 (Section 4.1):

- **Pathwise interpolated step and trajectory bounds**: one-step descent and contraction
  inequalities for `polyakSEGStep` and trajectory bounds for `polyakSEGIter`.
- **Interpolated convergence of `PolyakSEG`**: almost-sure $\mathcal{O}(1/K)$ sampled
  squared-residual rate and conditional-expectation contraction under heterogeneous sample
  strong-monotonicity moduli $\mu_{\mathcal{S}} \ge 0$, in general and mini-batch settings.
- **Unconditional expectation implications**: $\mathcal{O}(1/K)$ expected squared-residual rate
  of the mean operator under `miniBatchMeasure` via conditional Jensen's inequality, and linear
  convergence in expectation when
  $\mathbb{E}_k[\gamma_k \mu_{\mathcal{S}_k}] \ge \underline{\gamma} \mu$.
- **Necessity of interpolation**: two-component strongly monotone Lipschitz counterexample showing
  `PolyakSEG` with $\gamma_k = A \in (0, 1)$ satisfies the critical condition yet fails to
  converge on every stochastic path.

## Main declarations

- `polyakSEGStep_interpolated_norm_sub_sq_le`,
  `polyakSEGStep_interpolated_strongMonotone_le`,
  `polyakSEGIter_interpolated_norm_sub_sq_le_init`,
  `polyakSEGIter_interpolated_residual_avg_le`.
- `polyakSEG_sampled_residual_rate_ae`,
  `polyakSEG_miniBatch_sampled_residual_rate_ae`,
  `polyakSEG_heterogeneous_condExp_le`,
  `polyakSEG_miniBatch_heterogeneous_condExp_le`.
- `condExp_mul_ge_of_stronglyMeasurable_left`,
  `polyakSEG_interpolated_mean_residual_rate`,
  `polyakSEG_interpolated_expected_linear_rate`,
  `polyakSEG_interpolated_expected_linear_rate_of_adapted`,
  `polyakSEG_miniBatch_expected_linear_rate`.
- `noninterpolatedExampleF`, `finiteSumOp_noninterpolatedExampleF`,
  `miniBatchOp_noninterpolatedExampleF`, `lipschitzWith_noninterpolatedExampleF`,
  `isStronglyMonotoneOperator_noninterpolatedExampleF`,
  `not_exists_forall_noninterpolatedExampleF_eq_zero`,
  `polyakSEGIter_noninterpolatedExample_props`,
  `polyakSEGIter_noninterpolatedExample_not_tendsto`,
  `exists_noninterpolated_polyakSEG_not_tendsto`.

## Source correspondence

Anchored to `arxiv_final.tex`:
- `\label{theorem:PolyakSEG-convergence1}`,
  `\label{eq:PolyakSEG-heterogeneous-expectation}` (lines 1242–1446): step bounds,
  `polyakSEG_sampled_residual_rate_ae`, `polyakSEG_miniBatch_sampled_residual_rate_ae`,
  `polyakSEG_heterogeneous_condExp_le`, `polyakSEG_miniBatch_heterogeneous_condExp_le`.
- Implications (lines 1448–1461): `polyakSEG_interpolated_mean_residual_rate`,
  `condExp_mul_ge_of_stronglyMeasurable_left`, `polyakSEG_interpolated_expected_linear_rate`,
  `polyakSEG_interpolated_expected_linear_rate_of_adapted`,
  `polyakSEG_miniBatch_expected_linear_rate`.
- `\label{prop:PolyakSEG-noninterpolation}` (lines 1472–1492): `noninterpolatedExampleF`,
  `polyakSEGIter_noninterpolatedExample_props`,
  `polyakSEGIter_noninterpolatedExample_not_tendsto`,
  `exists_noninterpolated_polyakSEG_not_tendsto`.

## Formalization Notes

None.
-/

@[expose] public section

open Filter Finset MeasureTheory ProbabilityTheory Set Topology
open scoped ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2609_26581

/-! ### 1. Pathwise Interpolated Step and Trajectory Bounds -/

section PathwiseBounds

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private lemma polyakSEGStep_strongMonotone_first_bound
    {G : E → E} {μS : ℝ} {xStar x : E} {A γ : ℝ}
    (hG : IsStronglyMonotoneOperator μS G) (hxStar : G xStar = 0)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) :
    ‖polyakSEGStep G γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * polyakSEGStepSize G γ x * μS * ‖(x - γ • G x) - xStar‖ ^ 2 -
        polyakSEGStepSize G γ x * γ * (1 - A) * ‖G x‖ ^ 2 := by
  let xhat := x - γ • G x
  let α := polyakSEGStepSize G γ x
  have hα_nonneg : 0 ≤ α :=
    (div_nonneg hγ (by linarith)).trans (polyakSEGStepSize_ge_of_criticalCond hA0 hA1 hγ hcrit)
  have hsub : polyakSEGStep G γ x - xStar = (x - xStar) - α • G xhat := by
    rw [polyakSEGStep_apply]; abel
  have hexp : ‖polyakSEGStep G γ x - xStar‖ ^ 2 =
      ‖x - xStar‖ ^ 2 - 2 * α * ⟪G xhat, x - xStar⟫_ℝ + α ^ 2 * ‖G xhat‖ ^ 2 := by
    rw [hsub, norm_sub_sq_real, real_inner_smul_right, real_inner_comm (x - xStar),
      norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]; ring
  have hsplit : ⟪G xhat, x - xStar⟫_ℝ =
      ⟪G xhat, x - xhat⟫_ℝ + ⟪G xhat - G xStar, xhat - xStar⟫_ℝ := by
    rw [hxStar, sub_zero, ← inner_add_right]; congr 1; abel
  have hmono : μS * ‖xhat - xStar‖ ^ 2 ≤ ⟪G xhat - G xStar, xhat - xStar⟫_ℝ :=
    isStronglyMonotoneOperator_iff.mp hG xhat xStar
  have hsq : α ^ 2 * ‖G xhat‖ ^ 2 = α * ⟪G xhat, x - xhat⟫_ℝ := by
    rw [sq, mul_assoc, polyakSEGStepSize_mul_norm_sq]
  have hinner : (1 - A) * ‖G x‖ ^ 2 ≤ ⟪G xhat, G x⟫_ℝ :=
    (le_max_left _ _).trans (inner_extrap_ge_max_of_criticalCond hA0 hA1 hcrit)
  have hstep1 : ‖polyakSEGStep G γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - 2 * α * μS * ‖xhat - xStar‖ ^ 2 - α * ⟪G xhat, x - xhat⟫_ℝ := by
    have hmul : 2 * α * (μS * ‖xhat - xStar‖ ^ 2) ≤
        2 * α * ⟪G xhat - G xStar, xhat - xStar⟫_ℝ :=
      mul_le_mul_of_nonneg_left hmono (by linarith)
    have h1 : 2 * α * ⟪G xhat, x - xStar⟫_ℝ =
        2 * α * ⟪G xhat, x - xhat⟫_ℝ + 2 * α * ⟪G xhat - G xStar, xhat - xStar⟫_ℝ := by
      rw [hsplit]; ring
    have h2 : 2 * α * μS * ‖xhat - xStar‖ ^ 2 = 2 * α * (μS * ‖xhat - xStar‖ ^ 2) := by ring
    linarith [hexp, hsq, h1, h2, hmul]
  have hstep2 : α * γ * (1 - A) * ‖G x‖ ^ 2 ≤ α * ⟪G xhat, x - xhat⟫_ℝ := by
    have hdiff : x - xhat = γ • G x := sub_sub_cancel x (γ • G x)
    rw [hdiff, real_inner_smul_right]
    have hmul := mul_le_mul_of_nonneg_left hinner (mul_nonneg hα_nonneg hγ)
    linarith
  linarith

/-- One-step interpolated descent bound for `polyakSEGStep` with a monotone operator `G` vanishing
at `xStar` when `0 ≤ A ≤ 1`, `0 ≤ γ`, and `SatisfiesCriticalCond G A γ x`. -/
theorem polyakSEGStep_interpolated_norm_sub_sq_le
    {G : E → E} {xStar x : E} {A γ : ℝ} (hG : IsMonotoneOperator G) (hxStar : G xStar = 0)
    (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) :
    ‖polyakSEGStep G γ x - xStar‖ ^ 2 ≤
      ‖x - xStar‖ ^ 2 - (1 - A) * γ ^ 2 / (1 + A) * ‖G x‖ ^ 2 := by
  have hfirst := polyakSEGStep_strongMonotone_first_bound
    (isStronglyMonotoneOperator_zero.mpr hG) hxStar hA0 hA1 hγ hcrit
  have hmul := mul_le_mul_of_nonneg_right
    (polyakSEGStepSize_ge_of_criticalCond hA0 hA1 hγ hcrit)
    (mul_nonneg (mul_nonneg hγ (sub_nonneg.mpr hA1)) (sq_nonneg ‖G x‖))
  have h1A : (1 - A) * γ ^ 2 / (1 + A) * ‖G x‖ ^ 2 =
      γ / (1 + A) * (γ * (1 - A) * ‖G x‖ ^ 2) := by ring
  linarith

/-- One-step interpolated contraction bound for `polyakSEGStep` with a `μS`-strongly monotone
operator `G` (`0 ≤ μS`) vanishing at `xStar` when `0 < A < 1`, `0 ≤ γ`, and
`SatisfiesCriticalCond G A γ x`. -/
theorem polyakSEGStep_interpolated_strongMonotone_le
    {G : E → E} {μS : ℝ} {xStar x : E} {A γ : ℝ}
    (hG : IsStronglyMonotoneOperator μS G) (hμS : 0 ≤ μS) (hxStar : G xStar = 0)
    (hA0 : 0 < A) (hA1 : A < 1) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) :
    ‖polyakSEGStep G γ x - xStar‖ ^ 2 ≤
      (1 - 2 * (1 - A) / (1 + A) ^ 2 * (γ * μS)) * ‖x - xStar‖ ^ 2 := by
  let xhat := x - γ • G x
  let α := polyakSEGStepSize G γ x
  have hfirst := polyakSEGStep_strongMonotone_first_bound hG hxStar hA0.le hA1.le hγ hcrit
  have hα_ge := polyakSEGStepSize_ge_of_criticalCond hA0.le hA1.le hγ hcrit
  have hα_nonneg : 0 ≤ α := (div_nonneg hγ (by linarith)).trans hα_ge
  have h1A_pos : 0 < 1 + A := by linarith
  have hyoung_vec : 0 ≤ ‖(1 - A) • (x - xhat) - (2 * A) • (xhat - xStar)‖ ^ 2 := sq_nonneg _
  have hnorm_sum :
      ‖x - xStar‖ ^ 2 = ‖x - xhat‖ ^ 2 + 2 * ⟪x - xhat, xhat - xStar⟫_ℝ + ‖xhat - xStar‖ ^ 2 := by
    rw [← show (x - xhat) + (xhat - xStar) = x - xStar by abel, norm_add_sq_real]
  have hnorm_young :
      ‖(1 - A) • (x - xhat) - (2 * A) • (xhat - xStar)‖ ^ 2 =
        (1 - A) ^ 2 * ‖x - xhat‖ ^ 2 - 4 * A * (1 - A) * ⟪x - xhat, xhat - xStar⟫_ℝ +
          4 * A ^ 2 * ‖xhat - xStar‖ ^ 2 := by
    rw [norm_sub_sq_real, norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr hA1.le), abs_of_nonneg (by linarith),
      real_inner_smul_left, real_inner_smul_right]; ring
  have hyoung_poly : 2 * A * (1 - A) * ‖x - xStar‖ ^ 2 ≤
      2 * A * (1 + A) * ‖xhat - xStar‖ ^ 2 + (1 - A ^ 2) * ‖x - xhat‖ ^ 2 := by nlinarith
  have hyoung_scaled : 2 * α * μS * ((1 - A) / (1 + A)) * ‖x - xStar‖ ^ 2 ≤
      2 * α * μS * ‖xhat - xStar‖ ^ 2 + α * μS * ((1 - A) / A) * ‖x - xhat‖ ^ 2 := by
    have hs := mul_le_mul_of_nonneg_left hyoung_poly
      (div_nonneg (mul_nonneg hα_nonneg hμS) (mul_pos hA0 h1A_pos).le)
    have h1 : α * μS / (A * (1 + A)) * (2 * A * (1 - A) * ‖x - xStar‖ ^ 2) =
        2 * α * μS * ((1 - A) / (1 + A)) * ‖x - xStar‖ ^ 2 := by field_simp [hA0.ne', h1A_pos.ne']
    have h2 : α * μS / (A * (1 + A)) *
        (2 * A * (1 + A) * ‖xhat - xStar‖ ^ 2 + (1 - A ^ 2) * ‖x - xhat‖ ^ 2) =
        2 * α * μS * ‖xhat - xStar‖ ^ 2 + α * μS * ((1 - A) / A) * ‖x - xhat‖ ^ 2 := by
      field_simp [hA0.ne', h1A_pos.ne']; ring
    linarith
  have hα_term : 2 * (1 - A) / (1 + A) ^ 2 * (γ * μS) * ‖x - xStar‖ ^ 2 ≤
      2 * α * μS * ((1 - A) / (1 + A)) * ‖x - xStar‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_right hα_ge
      (mul_nonneg (mul_nonneg (by positivity) (div_nonneg (sub_nonneg.mpr hA1.le) h1A_pos.le))
        (sq_nonneg ‖x - xStar‖))
    have hlhs : 2 * (1 - A) / (1 + A) ^ 2 * (γ * μS) * ‖x - xStar‖ ^ 2 =
        γ / (1 + A) * (2 * μS * ((1 - A) / (1 + A)) * ‖x - xStar‖ ^ 2) := by
      field_simp [h1A_pos.ne']
    linarith
  have hcs : μS * ‖x - xhat‖ ^ 2 ≤ γ * A * ‖G x‖ ^ 2 := by
    have hinner := isStronglyMonotoneOperator_iff.mp hG x xhat
    have hcrit' : ‖G x - G xhat‖ ≤ A * ‖G x‖ := by
      rw [norm_sub_rev]; exact satisfiesCriticalCond_iff.mp hcrit
    have hle : ⟪G x - G xhat, G x⟫_ℝ ≤ A * ‖G x‖ ^ 2 := (real_inner_le_norm _ _).trans (by
      have := mul_le_mul_of_nonneg_right hcrit' (norm_nonneg (G x)); linarith)
    rw [show x - xhat = γ • G x from sub_sub_cancel x (γ • G x), real_inner_smul_right] at hinner
    have hmul := mul_le_mul_of_nonneg_left hle hγ
    calc μS * ‖x - xhat‖ ^ 2
        = μS * (γ ^ 2 * ‖G x‖ ^ 2) := by
            rw [show x - xhat = γ • G x from sub_sub_cancel x (γ • G x), norm_smul,
              Real.norm_of_nonneg hγ, mul_pow]
      _ = μS * ‖γ • G x‖ ^ 2 := by rw [norm_smul, Real.norm_of_nonneg hγ, mul_pow]
      _ ≤ γ * ⟪G x - G xhat, G x⟫_ℝ := hinner
      _ ≤ γ * (A * ‖G x‖ ^ 2) := hmul
      _ = γ * A * ‖G x‖ ^ 2 := by ring
  have hrem : α * μS * ((1 - A) / A) * ‖x - xhat‖ ^ 2 ≤ α * γ * (1 - A) * ‖G x‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hcs
      (mul_nonneg hα_nonneg (div_nonneg (sub_nonneg.mpr hA1.le) hA0.le))
    have h1 : α * ((1 - A) / A) * (μS * ‖x - xhat‖ ^ 2) =
        α * μS * ((1 - A) / A) * ‖x - xhat‖ ^ 2 := by ring
    have h2 : α * ((1 - A) / A) * (γ * A * ‖G x‖ ^ 2) = α * γ * (1 - A) * ‖G x‖ ^ 2 := by
      field_simp [hA0.ne']
    linarith
  linarith

private lemma mul_le_of_strongMonotone_criticalCond
    {G : E → E} {μS : ℝ} {xStar x : E} {A γ : ℝ}
    (hG : IsStronglyMonotoneOperator μS G) (hμS : 0 ≤ μS) (hxStar : G xStar = 0)
    (hA0 : 0 ≤ A) (hγ : 0 ≤ γ) (hcrit : SatisfiesCriticalCond G A γ x) (hx : x ≠ xStar) :
    γ * μS ≤ A := by
  by_cases hμ0 : μS = 0
  · simp [hμ0, hA0]
  by_cases hγ0 : γ = 0
  · simp [hγ0, hA0]
  have hnorm_pos : 0 < ‖G x‖ := by
    have hlow := hG.mul_norm_sub_le x xStar
    rw [hxStar, sub_zero] at hlow
    exact lt_of_lt_of_le (mul_pos (lt_of_le_of_ne hμS (Ne.symm hμ0)) (norm_sub_pos_iff.mpr hx)) hlow
  have hsm := isStronglyMonotoneOperator_iff.mp hG x (x - γ • G x)
  rw [sub_sub_cancel, norm_smul, Real.norm_of_nonneg hγ, mul_pow, real_inner_smul_right] at hsm
  have hcrit' : ‖G x - G (x - γ • G x)‖ ≤ A * ‖G x‖ := by
    rw [norm_sub_rev]; exact satisfiesCriticalCond_iff.mp hcrit
  have hcs : ⟪G x - G (x - γ • G x), G x⟫_ℝ ≤ A * ‖G x‖ ^ 2 := (real_inner_le_norm _ _).trans (by
    have := mul_le_mul_of_nonneg_right hcrit' (norm_nonneg (G x)); linarith)
  have hmul : γ * (γ * μS * ‖G x‖ ^ 2) ≤ γ * (A * ‖G x‖ ^ 2) := by
    calc γ * (γ * μS * ‖G x‖ ^ 2) = μS * (γ ^ 2 * ‖G x‖ ^ 2) := by ring
      _ ≤ γ * ⟪G x - G (x - γ • G x), G x⟫_ℝ := hsm
      _ ≤ γ * (A * ‖G x‖ ^ 2) := mul_le_mul_of_nonneg_left hcs hγ
  exact le_of_mul_le_mul_right (by linarith)
    (mul_pos (lt_of_le_of_ne hγ (Ne.symm hγ0)) (sq_pos_of_pos hnorm_pos))

/-- Along `polyakSEGIter`, squared distance to a shared zero `xStar` is bounded by
`‖x₀ - xStar‖ ^ 2` when each step operator is monotone, vanishes at `xStar`, and satisfies the
critical condition with `0 ≤ A ≤ 1` and `0 ≤ γ j`. -/
theorem polyakSEGIter_interpolated_norm_sub_sq_le_init
    {G : ℕ → E → E} {γ : ℕ → ℝ} {xStar x₀ : E} {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (k : ℕ)
    (hG : ∀ j < k, IsMonotoneOperator (G j)) (hxStar : ∀ j < k, G j xStar = 0)
    (hγ : ∀ j < k, 0 ≤ γ j)
    (hcrit : ∀ j < k, SatisfiesCriticalCond (G j) A (γ j) (polyakSEGIter G γ x₀ j)) :
    ‖polyakSEGIter G γ x₀ k - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [polyakSEGIter_succ]
      have hstep := polyakSEGStep_interpolated_norm_sub_sq_le
        (hG k (Nat.lt_succ_self k)) (hxStar k (Nat.lt_succ_self k))
        hA0 hA1 (hγ k (Nat.lt_succ_self k)) (hcrit k (Nat.lt_succ_self k))
      have hdrop : 0 ≤ (1 - A) * (γ k) ^ 2 / (1 + A) * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2 :=
        mul_nonneg (div_nonneg (mul_nonneg (sub_nonneg.mpr hA1) (sq_nonneg _)) (by linarith))
          (sq_nonneg _)
      exact (by linarith : ‖polyakSEGStep (G k) (γ k) (polyakSEGIter G γ x₀ k) - xStar‖ ^ 2 ≤
        ‖polyakSEGIter G γ x₀ k - xStar‖ ^ 2).trans
        (ih (fun j hj ↦ hG j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hxStar j (Nat.lt_succ_of_lt hj))
          (fun j hj ↦ hγ j (Nat.lt_succ_of_lt hj)) (fun j hj ↦ hcrit j (Nat.lt_succ_of_lt hj)))

/-- Pathwise averaged sampled squared-residual rate for `polyakSEGIter` under interpolation,
monotonicity, and the critical condition with `0 ≤ A < 1`. -/
theorem polyakSEGIter_interpolated_residual_avg_le
    {G : ℕ → E → E} {γ : ℕ → ℝ} {xStar x₀ : E} {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A < 1) (K : ℕ)
    (hG : ∀ k ≤ K, IsMonotoneOperator (G k)) (hxStar : ∀ k ≤ K, G k xStar = 0)
    (hγ : ∀ k ≤ K, 0 ≤ γ k)
    (hcrit : ∀ k ≤ K, SatisfiesCriticalCond (G k) A (γ k) (polyakSEGIter G γ x₀ k)) :
    ((K : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2 ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have h1pA : 0 < 1 + A := by linarith
  have hK : (0 : ℝ) < (K : ℝ) + 1 := by positivity
  have hsum : (1 - A) / (1 + A) *
      ∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2 ≤
      ‖x₀ - xStar‖ ^ 2 := by
    rw [Finset.mul_sum]
    calc ∑ k ∈ Finset.range (K + 1),
          (1 - A) / (1 + A) * ((γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2)
        ≤ ∑ k ∈ Finset.range (K + 1), (‖polyakSEGIter G γ x₀ k - xStar‖ ^ 2 -
            ‖polyakSEGIter G γ x₀ (k + 1) - xStar‖ ^ 2) := by
          refine Finset.sum_le_sum fun k hk ↦ ?_
          have hkK := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
          rw [polyakSEGIter_succ]
          have hbd := polyakSEGStep_interpolated_norm_sub_sq_le
            (hG k hkK) (hxStar k hkK) hA0 hA1.le (hγ k hkK) (hcrit k hkK)
          linarith [show (1 - A) / (1 + A) * ((γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2) =
            (1 - A) * (γ k) ^ 2 / (1 + A) * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2 by ring]
      _ = ‖x₀ - xStar‖ ^ 2 - ‖polyakSEGIter G γ x₀ (K + 1) - xStar‖ ^ 2 := by
          rw [Finset.sum_range_sub' (fun k ↦ ‖polyakSEGIter G γ x₀ k - xStar‖ ^ 2) (K + 1),
            polyakSEGIter_zero]
      _ ≤ ‖x₀ - xStar‖ ^ 2 := sub_le_self _ (sq_nonneg _)
  have hdiv : ∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2 ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / (1 - A) := by
    rw [le_div_iff₀ h1mA]
    have hmul := mul_le_mul_of_nonneg_right hsum h1pA.le
    have hlhs : (1 - A) / (1 + A) *
        (∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2) * (1 + A) =
        (∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2) *
          (1 - A) := by field_simp [h1pA.ne']
    linarith
  calc ((K : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), (γ k) ^ 2 * ‖G k (polyakSEGIter G γ x₀ k)‖ ^ 2
      ≤ ((K : ℝ) + 1)⁻¹ * ((1 + A) * ‖x₀ - xStar‖ ^ 2 / (1 - A)) :=
          mul_le_mul_of_nonneg_left hdiv (inv_nonneg.mpr hK.le)
    _ = (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
          field_simp [h1mA.ne', hK.ne']

end PathwiseBounds

/-! ### 2. Interpolated Convergence of `PolyakSEG` -/

section TheoremPolyakSEG

private lemma ae_forall_le_of_le {Ω : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {p : ℕ → Ω → Prop} (K : ℕ) (hp : ∀ k ≤ K, ∀ᵐ ω ∂P, p k ω) :
    ∀ᵐ ω ∂P, ∀ k ≤ K, p k ω := by
  have hfin : ∀ᵐ ω ∂P, ∀ k ∈ Finset.range (K + 1), p k ω :=
    (ae_ball_iff (Finset.countable_toSet _)).mpr fun k hk ↦
      hp k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
  filter_upwards [hfin] with ω hω k hk
  exact hω k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk))

/-- **Almost-sure sampled residual rate for `PolyakSEG`** (general sample-space formulation):
if each sample operator `g s` is monotone and vanishes at `xStar`, and `γ k > 0` satisfies the
critical condition with `0 < A < 1` almost surely up to step `K`, then almost surely the averaged
weighted squared sampled residual is bounded by
`(1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1))`. -/
theorem polyakSEG_sampled_residual_rate_ae
    {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E → E} (hg_mono : ∀ s, IsMonotoneOperator (g s))
    {xStar x₀ : E} (hxStar : ∀ s, g s xStar = 0)
    {S : ℕ → Ω → ι} {γ : ℕ → Ω → ℝ} {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (K : ℕ)
    (hγ_pos : ∀ k ≤ K, ∀ᵐ ω ∂P, 0 < γ k ω)
    (hcrit : ∀ k ≤ K, ∀ᵐ ω ∂P, SatisfiesCriticalCond (g (S k ω)) A (γ k ω)
      (polyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k)) :
    ∀ᵐ ω ∂P,
      ((K : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), (γ k ω) ^ 2 *
            ‖g (S k ω) (polyakSEGIter (fun j ↦ g (S j ω)) (fun j ↦ γ j ω) x₀ k)‖ ^ 2 ≤
        (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
  filter_upwards [ae_forall_le_of_le K hγ_pos, ae_forall_le_of_le K hcrit] with ω hγ hcr
  exact polyakSEGIter_interpolated_residual_avg_le hA0.le hA1 K
    (fun k _ ↦ hg_mono (S k ω)) (fun k _ ↦ hxStar (S k ω)) (fun k hk ↦ (hγ k hk).le) hcr

/-- **Almost-sure sampled residual rate for mini-batch `PolyakSEG`**: specialization to
with-replacement mini-batch operators `miniBatchOp F (S k ω)` when every component `F i` is
monotone and vanishes at `xStar`. -/
theorem polyakSEG_miniBatch_sampled_residual_rate_ae
    {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n B : ℕ} {F : Fin n → E → E} (hF_mono : ∀ i, IsMonotoneOperator (F i))
    {xStar x₀ : E} (hxStar : ∀ i, F i xStar = 0)
    {S : ℕ → Ω → (Fin B → Fin n)} {γ : ℕ → Ω → ℝ} {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (K : ℕ)
    (hγ_pos : ∀ k ≤ K, ∀ᵐ ω ∂P, 0 < γ k ω)
    (hcrit : ∀ k ≤ K, ∀ᵐ ω ∂P, SatisfiesCriticalCond (miniBatchOp F (S k ω)) A (γ k ω)
      (polyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k)) :
    ∀ᵐ ω ∂P,
      ((K : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), (γ k ω) ^ 2 *
            ‖miniBatchOp F (S k ω)
              (polyakSEGIter (fun j ↦ miniBatchOp F (S j ω)) (fun j ↦ γ j ω) x₀ k)‖ ^ 2 ≤
        (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) :=
  polyakSEG_sampled_residual_rate_ae (fun s ↦ isMonotoneOperator_miniBatchOp s hF_mono)
    (fun s ↦ miniBatchOp_eq_zero_of_forall s hxStar) hA0 hA1 K hγ_pos hcrit

private lemma polyakSEGIter_norm_sub_sq_ae_le_init
    {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {g : ι → E → E} (hg_mono : ∀ s, IsMonotoneOperator (g s))
    {xStar x₀ : E} (hxStar : ∀ s, g s xStar = 0)
    {S : ℕ → Ω → ι} {γ : ℕ → Ω → ℝ} {A : ℝ} (hA0 : 0 ≤ A) (hA1 : A ≤ 1) (k : ℕ)
    (hγ_nonneg : ∀ j < k, ∀ᵐ ω ∂P, 0 ≤ γ j ω)
    (hcrit : ∀ j < k, ∀ᵐ ω ∂P, SatisfiesCriticalCond (g (S j ω)) A (γ j ω)
      (polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j)) :
    ∀ᵐ ω ∂P,
      ‖polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2 ≤ ‖x₀ - xStar‖ ^ 2 := by
  cases k with
  | zero => exact Eventually.of_forall fun _ ↦ by simp
  | succ k =>
      filter_upwards [ae_forall_le_of_le k (fun j hj ↦ hγ_nonneg j (Nat.lt_succ_of_le hj)),
        ae_forall_le_of_le k (fun j hj ↦ hcrit j (Nat.lt_succ_of_le hj))] with ω hγ hcr
      exact polyakSEGIter_interpolated_norm_sub_sq_le_init hA0 hA1 (k + 1)
        (fun j _ ↦ hg_mono (S j ω)) (fun j _ ↦ hxStar (S j ω))
        (fun j hj ↦ hγ j (Nat.lt_succ_iff.mp hj)) (fun j hj ↦ hcr j (Nat.lt_succ_iff.mp hj))

private lemma integrable_norm_sub_sq_of_ae_le
    {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    [NormedAddCommGroup E] {X : Ω → E} (hX : StronglyMeasurable[m₀] X) (xStar : E)
    {C : ℝ} (hbd : ∀ᵐ ω ∂P, ‖X ω - xStar‖ ^ 2 ≤ C) :
    Integrable (fun ω ↦ ‖X ω - xStar‖ ^ 2) P :=
  ⟨((hX.sub stronglyMeasurable_const).norm.pow 2).aestronglyMeasurable,
    HasFiniteIntegral.of_bounded (hbd.mono fun ω hω ↦ by
      rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω)⟩

/-- **Conditional expectation contraction for heterogeneous strongly monotone `PolyakSEG`**
(general filtered probability space formulation): under continuity, `μS s`-strong monotonicity
(`0 ≤ μS s`), shared zero `xStar`, `ℱ (j + 1)`-adaptedness, `0 < A < 1`, `0 < γ j`, critical
condition a.s. up to step `k`, and integrability of `γ k * μS (S k)`, `P[‖x_{k+1} - xStar‖^2 | ℱ k]`
is bounded a.s. by `(1 - 2(1 - A)/(1 + A)^2 * P[γ k * μS (S k) | ℱ k]) * ‖x_k - xStar‖^2`. -/
theorem polyakSEG_heterogeneous_condExp_le
    {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → E → E} (hg_cont : ∀ s, Continuous (g s))
    {μS : ι → ℝ} (hμS : ∀ s, 0 ≤ μS s) (hg_strong : ∀ s, IsStronglyMonotoneOperator (μS s) (g s))
    {xStar x₀ : E} (hxStar : ∀ s, g s xStar = 0)
    {S : ℕ → Ω → ι} (hS : ∀ j, Measurable[ℱ (j + 1)] (S j))
    {γ : ℕ → Ω → ℝ} (hγ_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (γ j))
    {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ)
    (hγ_pos : ∀ j ≤ k, ∀ᵐ ω ∂P, 0 < γ j ω)
    (hcrit : ∀ j ≤ k, ∀ᵐ ω ∂P, SatisfiesCriticalCond (g (S j ω)) A (γ j ω)
      (polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j))
    (hγμ_int : Integrable (fun ω ↦ γ k ω * μS (S k ω)) P) :
    P[fun ω ↦ ‖polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ (k + 1) - xStar‖ ^ 2 |
        ℱ k] ≤ᵐ[P]
      fun ω ↦
        (1 - 2 * (1 - A) / (1 + A) ^ 2 * P[fun ω' ↦ γ k ω' * μS (S k ω') | ℱ k] ω) *
          ‖polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2 := by
  let x : ℕ → Ω → E := fun j ω ↦ polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j
  have hx_meas : ∀ j, StronglyMeasurable[ℱ j] (x j) :=
    fun j ↦ stronglyMeasurable_polyakSEGIter ℱ hg_cont hS hγ_meas x₀ j
  have hg_mono : ∀ s, IsMonotoneOperator (g s) := fun s ↦ (hg_strong s).isMonotoneOperator (hμS s)
  have hbd_k := polyakSEGIter_norm_sub_sq_ae_le_init hg_mono hxStar hA0.le hA1.le k
    (fun j hj ↦ (hγ_pos j hj.le).mono fun _ h ↦ h.le) (fun j hj ↦ hcrit j hj.le)
  have hbd_succ := polyakSEGIter_norm_sub_sq_ae_le_init hg_mono hxStar hA0.le hA1.le (k + 1)
    (fun j hj ↦ (hγ_pos j (Nat.lt_succ_iff.mp hj)).mono fun _ h ↦ h.le)
    (fun j hj ↦ hcrit j (Nat.lt_succ_iff.mp hj))
  have hint_succ := integrable_norm_sub_sq_of_ae_le ((hx_meas (k + 1)).mono (ℱ.le (k + 1))) xStar
    hbd_succ
  let c : ℝ := 2 * (1 - A) / (1 + A) ^ 2
  let factor : Ω → ℝ := fun ω ↦ 1 - c * (γ k ω * μS (S k ω))
  let sqk : Ω → ℝ := fun ω ↦ ‖x k ω - xStar‖ ^ 2
  have hfactor_int : Integrable factor P := (integrable_const 1).sub (hγμ_int.const_mul c)
  have hsqk_meas : StronglyMeasurable[ℱ k] sqk :=
    ((hx_meas k).sub stronglyMeasurable_const).norm.pow 2
  have hsqk_bound : ∀ᵐ ω ∂P, ‖sqk ω‖ ≤ ‖x₀ - xStar‖ ^ 2 :=
    hbd_k.mono fun ω hω ↦ by rw [Real.norm_of_nonneg (sq_nonneg _)]; exact hω
  have hpull := condExp_stronglyMeasurable_mul_of_bound (ℱ.le k) hsqk_meas hfactor_int
    (‖x₀ - xStar‖ ^ 2) hsqk_bound
  have hprod_int : Integrable (fun ω ↦ sqk ω * factor ω) P :=
    hfactor_int.bdd_mul ((hsqk_meas.mono (ℱ.le k)).aestronglyMeasurable) hsqk_bound
  have hstep_ae : (fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2) ≤ᵐ[P] fun ω ↦ sqk ω * factor ω := by
    filter_upwards [hγ_pos k le_rfl, hcrit k le_rfl] with ω hγk hcrk
    change ‖polyakSEGStep (g (S k ω)) (γ k ω) (x k ω) - xStar‖ ^ 2 ≤
      ‖x k ω - xStar‖ ^ 2 * (1 - c * (γ k ω * μS (S k ω)))
    rw [mul_comm]
    exact polyakSEGStep_interpolated_strongMonotone_le (hg_strong (S k ω)) (hμS (S k ω))
      (hxStar (S k ω)) hA0 hA1 hγk.le hcrk
  have hce_mono := condExp_mono (m := ℱ k) hint_succ hprod_int hstep_ae
  have hfactor_ce : P[factor | ℱ k] =ᵐ[P]
      fun ω ↦ 1 - c * P[fun ω' ↦ γ k ω' * μS (S k ω') | ℱ k] ω := by
    have hsub := condExp_sub (integrable_const (1 : ℝ)) (hγμ_int.const_mul c) (ℱ k)
    have hsmul := condExp_smul (μ := P) c (fun ω ↦ γ k ω * μS (S k ω)) (ℱ k)
    rw [condExp_const (ℱ.le k) (1 : ℝ)] at hsub
    filter_upwards [hsub, hsmul] with ω hω1 hω2
    have h1 : P[(fun _ ↦ (1 : ℝ)) - fun ω' ↦ c * (γ k ω' * μS (S k ω')) | ℱ k] ω =
        P[factor | ℱ k] ω := rfl
    rw [← h1, hω1, Pi.sub_apply, ← smul_eq_mul c]
    exact congrArg (1 - ·) hω2
  filter_upwards [hce_mono, hpull, hfactor_ce] with ω hω1 hω2 hω3
  calc P[fun ω ↦ ‖x (k + 1) ω - xStar‖ ^ 2 | ℱ k] ω
      ≤ P[sqk * factor | ℱ k] ω := hω1
    _ = sqk ω * P[factor | ℱ k] ω := hω2
    _ = (1 - c * P[fun ω' ↦ γ k ω' * μS (S k ω') | ℱ k] ω) * ‖x k ω - xStar‖ ^ 2 := by
        rw [hω3, mul_comm]

/-- **Conditional expectation contraction for mini-batch `PolyakSEG`**: specialization to
`miniBatchOp F (S k ω)` where each component `F i` is continuous, `μi i`-strongly monotone
(`0 ≤ μi i`), and vanishes at `xStar`, with sample modulus `miniBatchModulus μi (S k ω)`. -/
theorem polyakSEG_miniBatch_heterogeneous_condExp_le
    {Ω E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n B : ℕ} {F : Fin n → E → E} (hF_cont : ∀ i, Continuous (F i))
    {μi : Fin n → ℝ} (hμi : ∀ i, 0 ≤ μi i)
    (hF_strong : ∀ i, IsStronglyMonotoneOperator (μi i) (F i))
    {xStar x₀ : E} (hxStar : ∀ i, F i xStar = 0)
    {S : ℕ → Ω → (Fin B → Fin n)} (hS : ∀ j, Measurable[ℱ (j + 1)] (S j))
    {γ : ℕ → Ω → ℝ} (hγ_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (γ j))
    {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ)
    (hγ_pos : ∀ j ≤ k, ∀ᵐ ω ∂P, 0 < γ j ω)
    (hcrit : ∀ j ≤ k, ∀ᵐ ω ∂P, SatisfiesCriticalCond (miniBatchOp F (S j ω)) A (γ j ω)
      (polyakSEGIter (fun i ↦ miniBatchOp F (S i ω)) (fun i ↦ γ i ω) x₀ j))
    (hγμ_int : Integrable (fun ω ↦ γ k ω * miniBatchModulus μi (S k ω)) P) :
    P[fun ω ↦ ‖polyakSEGIter (fun i ↦ miniBatchOp F (S i ω)) (fun i ↦ γ i ω) x₀ (k + 1) -
        xStar‖ ^ 2 | ℱ k] ≤ᵐ[P]
      fun ω ↦
        (1 - 2 * (1 - A) / (1 + A) ^ 2 *
            P[fun ω' ↦ γ k ω' * miniBatchModulus μi (S k ω') | ℱ k] ω) *
          ‖polyakSEGIter (fun i ↦ miniBatchOp F (S i ω)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2 :=
  polyakSEG_heterogeneous_condExp_le ℱ (fun s ↦ continuous_miniBatchOp s hF_cont)
    (fun s ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
      (Finset.sum_nonneg fun b _ ↦ hμi (s b)))
    (fun s ↦ isStronglyMonotoneOperator_miniBatchOp s hF_strong)
    (fun s ↦ miniBatchOp_eq_zero_of_forall s hxStar) hS hγ_meas hA0 hA1 k hγ_pos hcrit hγμ_int

end TheoremPolyakSEG

/-! ### 3. Unconditional Expectation Implications -/

section Implications

private lemma ae_norm_le_of_indep_finite
    {Ω ι V W : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    [NormedAddCommGroup W] [TopologicalSpace V] [MeasurableSpace ι]
    {S : Ω → ι} {X : Ω → V} {g : ι → V → W} (hg_cont : ∀ s, Continuous (g s))
    (hIndep : Indep (MeasurableSpace.comap S inferInstance) m P) (hX : StronglyMeasurable[m] X)
    {C : ℝ} (hbd : ∀ᵐ ω ∂P, ‖g (S ω) (X ω)‖ ≤ C)
    (s : ι) (hs_meas : MeasurableSet ({s} : Set ι)) (hs_pos : P (S ⁻¹' {s}) ≠ 0) :
    ∀ᵐ ω ∂P, ‖g s (X ω)‖ ≤ C := by
  let Aset : Set Ω := S ⁻¹' {s}
  let Bset : Set Ω := {ω | C < ‖g s (X ω)‖}
  have hA_meas : MeasurableSet[MeasurableSpace.comap S inferInstance] Aset := ⟨{s}, hs_meas, rfl⟩
  have hB_meas : MeasurableSet[m] Bset :=
    ((continuous_norm.comp (hg_cont s)).comp_stronglyMeasurable hX).measurable measurableSet_Ioi
  have hind_mul := (hIndep.indepSet_of_measurableSet hA_meas hB_meas).measure_inter_eq_mul
  have hsub : Aset ∩ Bset ⊆ {ω | C < ‖g (S ω) (X ω)‖} := fun ω ⟨hA, hB⟩ ↦ by
    change C < ‖g (S ω) (X ω)‖; rw [show S ω = s from hA]; exact hB
  have hnull : P {ω | C < ‖g (S ω) (X ω)‖} = 0 := by simpa only [not_le] using ae_iff.mp hbd
  have hinter0 : P (Aset ∩ Bset) = 0 := le_antisymm ((measure_mono hsub).trans hnull.le) zero_le
  rw [hinter0, eq_comm, mul_eq_zero] at hind_mul
  rw [ae_iff]; simpa [Bset, not_le] using hind_mul.resolve_left hs_pos

/-- **Expected squared-residual rate for interpolated `PolyakSEG` under `miniBatchMeasure`**:
when each `F i` is monotone, continuous, and vanishes at `xStar`, `0 < A < 1`, `γ` is
`ℱ_{k+1}`-strongly measurable with `0 < γ_min ≤ γ k` a.s., and the critical condition holds a.s.
up to step `K`, then the averaged expected squared residual norm of `finiteSumOp F` is bounded by
`(1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1))`. -/
theorem polyakSEG_interpolated_mean_residual_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} (hF_mono : ∀ i, IsMonotoneOperator (F i)) (hF_cont : ∀ i, Continuous (F i))
    {xStar x₀ : E} (hxStar : ∀ i, F i xStar = 0)
    {γ : ℕ → MiniBatchPath n B → ℝ}
    (hγ_meas : ∀ k, StronglyMeasurable[miniBatchFiltration n B (k + 1)] (γ k))
    {γ_min A : ℝ} (hγ_min : 0 < γ_min) (hA0 : 0 < A) (hA1 : A < 1) (K : ℕ)
    (hγ_ge : ∀ k ≤ K, ∀ᵐ ω ∂(miniBatchMeasure n B), γ_min ≤ γ k ω)
    (hcrit : ∀ k ≤ K, ∀ᵐ ω ∂(miniBatchMeasure n B), SatisfiesCriticalCond (miniBatchOp F (ω k)) A
      (γ k ω) (polyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k)) :
    ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp F
        (polyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k)‖ ^ 2
        ∂(miniBatchMeasure n B) ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
  let P := miniBatchMeasure n B
  let ℱ := miniBatchFiltration n B
  let x : ℕ → MiniBatchPath n B → E :=
    fun k ω ↦ polyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun j ↦ γ j ω) x₀ k
  have hS := measurable_eval_miniBatchFiltration_succ n B
  have hx_meas : ∀ k, StronglyMeasurable[ℱ k] (x k) := fun k ↦
    stronglyMeasurable_polyakSEGIter ℱ (fun s ↦ continuous_miniBatchOp s hF_cont) hS hγ_meas x₀ k
  have hγ_pos : ∀ k ≤ K, ∀ᵐ ω ∂P, 0 < γ k ω :=
    fun k hk ↦ (hγ_ge k hk).mono fun _ h ↦ hγ_min.trans_le h
  have h1mA : 0 < 1 - A := sub_pos.mpr hA1
  have h1pA : 0 < 1 + A := by linarith
  let C : ℝ := (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * γ_min ^ 2)
  have hC_nonneg : 0 ≤ C := by positivity
  have hsum_ae : ∀ᵐ ω ∂P, ((K : ℝ) + 1)⁻¹ *
      ∑ k ∈ Finset.range (K + 1), ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ≤
      (1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
    filter_upwards [polyakSEG_miniBatch_sampled_residual_rate_ae hF_mono hxStar hA0 hA1 K hγ_pos
      hcrit, ae_forall_le_of_le K hγ_ge] with ω hω hγω
    have hK_pos : (0 : ℝ) < (K : ℝ) + 1 := by positivity
    have h1 : γ_min ^ 2 * (((K : ℝ) + 1)⁻¹ *
        ∑ k ∈ Finset.range (K + 1), ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2) ≤
        (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) := by
      rw [← mul_assoc, mul_comm (γ_min ^ 2), mul_assoc, Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_right
        (pow_le_pow_left₀ hγ_min.le (hγω k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) 2)
        (sq_nonneg _)) (inv_nonneg.mpr hK_pos.le)).trans hω
    calc ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2
        ≤ (1 + A) * ‖x₀ - xStar‖ ^ 2 / ((1 - A) * ((K : ℝ) + 1)) / γ_min ^ 2 :=
            (le_div_iff₀ (sq_pos_of_pos hγ_min)).mpr (by linarith)
      _ = (1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by
            field_simp [h1mA.ne', hK_pos.ne', hγ_min.ne']
  have hpt_bd : ∀ k ≤ K, ∀ᵐ ω ∂P, ‖miniBatchOp F (ω k) (x k ω)‖ ≤ Real.sqrt C := by
    intro k hk
    have hx_init := polyakSEGIter_norm_sub_sq_ae_le_init
      (fun s ↦ isMonotoneOperator_miniBatchOp s hF_mono)
      (fun s ↦ miniBatchOp_eq_zero_of_forall s hxStar) hA0.le hA1.le k
      (fun j hj ↦ (hγ_pos j (hj.le.trans hk)).mono fun _ h ↦ h.le)
      (fun j hj ↦ hcrit j (hj.le.trans hk))
    filter_upwards [hx_init, hγ_ge k hk, hcrit k hk] with ω hωx hωγ hωcr
    refine Real.le_sqrt_of_sq_le ?_
    have hstep := polyakSEGStep_interpolated_norm_sub_sq_le
      (isMonotoneOperator_miniBatchOp (ω k) hF_mono) (miniBatchOp_eq_zero_of_forall (ω k) hxStar)
      hA0.le hA1.le (hγ_min.trans_le hωγ).le hωcr
    have hdrop : (1 - A) * (γ k ω) ^ 2 / (1 + A) * ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ≤
        ‖x₀ - xStar‖ ^ 2 := by
      linarith [sq_nonneg ‖polyakSEGStep (miniBatchOp F (ω k)) (γ k ω) (x k ω) - xStar‖]
    have hγsq : (1 - A) * γ_min ^ 2 / (1 + A) * ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ≤
        (1 - A) * (γ k ω) ^ 2 / (1 + A) * ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 := by gcongr
    rw [le_div_iff₀ (mul_pos h1mA (sq_pos_of_pos hγ_min))]
    have hmul := mul_le_mul_of_nonneg_right (hγsq.trans hdrop) h1pA.le
    have halg : (1 - A) * γ_min ^ 2 / (1 + A) * ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 * (1 + A) =
        ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 * ((1 - A) * γ_min ^ 2) := by field_simp [h1pA.ne']
    linarith
  have hstep_int : ∀ k ≤ K, Integrable (fun ω ↦ ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2) P := by
    intro k hk
    have hcomp_meas : StronglyMeasurable[ℱ (k + 1)] (fun ω ↦ miniBatchOp F (ω k) (x k ω)) := by
      classical
      have hEq : (fun ω ↦ miniBatchOp F (ω k) (x k ω)) = ∑ s : Fin B → Fin n,
          ((fun ω : MiniBatchPath n B ↦ ω k) ⁻¹' ({s} : Set (Fin B → Fin n))).indicator
            (fun ω ↦ miniBatchOp F s (x k ω)) := by
        ext ω; rw [Finset.sum_apply, Finset.sum_eq_single (ω k)]
        · simp
        · intro b _ hb; rw [Set.indicator_of_notMem (by simp [Ne.symm hb])]
        · intro h; exact absurd (Finset.mem_univ _) h
      rw [hEq]
      exact Finset.stronglyMeasurable_sum _ fun s _ ↦
        ((continuous_miniBatchOp s hF_cont).comp_stronglyMeasurable
          ((hx_meas k).mono (ℱ.mono (Nat.le_succ k)))).indicator
          (hS k (MeasurableSet.singleton s))
    exact ⟨((hcomp_meas.mono (ℱ.le (k + 1))).norm.pow 2).aestronglyMeasurable,
      HasFiniteIntegral.of_bounded ((hpt_bd k hk).mono fun ω hω ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]
        exact (pow_le_pow_left₀ (norm_nonneg _) hω 2).trans_eq (Real.sq_sqrt hC_nonneg))⟩
  have hjensen : ∀ k ≤ K,
      ∫ ω, ‖finiteSumOp F (x k ω)‖ ^ 2 ∂P ≤ ∫ ω, ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ∂P := by
    intro k hk
    have hs_pos : ∀ s : Fin B → Fin n,
        P ((fun ω : MiniBatchPath n B ↦ ω k) ⁻¹' {s}) ≠ 0 := fun s ↦ by
      rw [← Measure.map_apply (measurable_pi_apply k) (MeasurableSet.singleton s),
        map_eval_miniBatchMeasure, miniBatchLaw_singleton, ENNReal.inv_ne_zero]
      exact ENNReal.natCast_ne_top _
    have hs_bd : ∀ s, ∀ᵐ ω ∂P, ‖miniBatchOp F s (x k ω)‖ ≤ Real.sqrt C := fun s ↦
      ae_norm_le_of_indep_finite (fun s' ↦ continuous_miniBatchOp s' hF_cont)
        (indep_eval_miniBatchFiltration n B k) (hx_meas k) (hpt_bd k hk)
        s (MeasurableSet.singleton s) (hs_pos s)
    have hs_meas : ∀ s : Fin B → Fin n,
        StronglyMeasurable[ℱ k] (fun ω ↦ miniBatchOp F s (x k ω)) :=
      fun s ↦ (continuous_miniBatchOp s hF_cont).comp_stronglyMeasurable (hx_meas k)
    have hce_eq : P[fun ω ↦ miniBatchOp F (ω k) (x k ω) | ℱ k] =ᵐ[P]
        fun ω ↦ finiteSumOp F (x k ω) := by
      filter_upwards [condExp_comp_indep_finite (ℱ.le k) (measurable_pi_apply k)
        (indep_eval_miniBatchFiltration n B k) hs_meas (fun s ↦
          ⟨((hs_meas s).mono (ℱ.le k)).aestronglyMeasurable,
            HasFiniteIntegral.of_bounded (hs_bd s)⟩)] with ω hω
      rw [hω, map_eval_miniBatchMeasure, integral_miniBatchOp_miniBatchLaw]
    have hrpow := Integrable.norm_condExp_rpow_le (m := ℱ k) (show (1 : ℝ) ≤ 2 by norm_num)
      (by simpa only [Real.rpow_two] using hstep_int k hk)
    have hmono_ae : (fun ω ↦ ‖finiteSumOp F (x k ω)‖ ^ 2) ≤ᵐ[P]
        P[fun ω ↦ ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 | ℱ k] := by
      filter_upwards [hce_eq, hrpow] with ω hω1 hω2
      have h2 : P[fun ω' ↦ ‖miniBatchOp F (ω' k) (x k ω')‖ ^ (2 : ℝ) | ℱ k] =
          P[fun ω' ↦ ‖miniBatchOp F (ω' k) (x k ω')‖ ^ 2 | ℱ k] := by
        congr 1; ext ω'; exact Real.rpow_two _
      rw [← h2, ← Real.rpow_two, ← hω1]; exact hω2
    have hfin_int : Integrable (fun ω ↦ ‖finiteSumOp F (x k ω)‖ ^ 2) P := by
      refine ⟨(((continuous_finiteSumOp hF_cont).comp_stronglyMeasurable
        ((hx_meas k).mono (ℱ.le k))).norm.pow 2).aestronglyMeasurable,
        HasFiniteIntegral.of_bounded (C := C) ?_⟩
      filter_upwards [ae_all_iff.mpr hs_bd] with ω hωs
      rw [Real.norm_of_nonneg (sq_nonneg _),
        ← integral_miniBatchOp_miniBatchLaw (n := n) (B := B) F (x k ω)]
      have hle : ‖∫ s, miniBatchOp F s (x k ω) ∂(miniBatchLaw n B)‖ ≤ Real.sqrt C :=
        (norm_integral_le_integral_norm _).trans (by
          have hle' := integral_mono_of_nonneg (μ := miniBatchLaw n B)
            (Eventually.of_forall fun _ ↦ norm_nonneg _)
            (integrable_const (Real.sqrt C)) (Eventually.of_forall hωs)
          simpa using hle')
      exact (pow_le_pow_left₀ (norm_nonneg _) hle 2).trans_eq (Real.sq_sqrt hC_nonneg)
    exact (integral_mono_ae hfin_int integrable_condExp hmono_ae).trans_eq
      (integral_condExp (ℱ.le k))
  have hsum_int : Integrable (fun ω ↦ ((K : ℝ) + 1)⁻¹ *
      ∑ k ∈ Finset.range (K + 1), ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2) P :=
    (integrable_finsetSum _ fun k hk ↦
      hstep_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))).const_mul _
  calc ((K : ℝ) + 1)⁻¹ * ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖finiteSumOp F (x k ω)‖ ^ 2 ∂P
      ≤ ((K : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), ∫ ω, ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ∂P :=
          mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun k hk ↦
            hjensen k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))) (by positivity)
    _ = ∫ ω, ((K : ℝ) + 1)⁻¹ *
          ∑ k ∈ Finset.range (K + 1), ‖miniBatchOp F (ω k) (x k ω)‖ ^ 2 ∂P := by
          rw [integral_const_mul, integral_finsetSum _ fun k hk ↦
            hstep_int k (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))]
    _ ≤ ∫ _, (1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1)) ∂P :=
          integral_mono_ae hsum_int (integrable_const _) hsum_ae
    _ = (1 + A) * ‖x₀ - xStar‖ ^ 2 / (γ_min ^ 2 * (1 - A) * ((K : ℝ) + 1)) := by simp

/-- Conditional expectation product lower bound: if `f` is `m`-strongly measurable with
`0 ≤ a ≤ f` a.s., `g` is integrable with `0 ≤ b ≤ P[g | m]` a.s., and `f * g` is integrable,
then `a * b ≤ P[f * g | m]` a.s. -/
theorem condExp_mul_ge_of_stronglyMeasurable_left
    {Ω : Type*} {m m₀ : MeasurableSpace Ω} {P : Measure Ω}
    {f g : Ω → ℝ} (hf_meas : StronglyMeasurable[m] f) {a : ℝ} (ha : 0 ≤ a)
    (hf_ge : ∀ᵐ ω ∂P, a ≤ f ω) (hg_int : Integrable g P)
    (hfg_int : Integrable (fun ω ↦ f ω * g ω) P)
    {b : ℝ} (hb : 0 ≤ b) (hg_ce : ∀ᵐ ω ∂P, b ≤ P[g | m] ω) :
    ∀ᵐ ω ∂P, a * b ≤ P[fun ω' ↦ f ω' * g ω' | m] ω := by
  filter_upwards [condExp_mul_of_stronglyMeasurable_left hf_meas hfg_int hg_int, hf_ge,
    hg_ce] with ω hω1 hω2 hω3
  change a * b ≤ P[f * g | m] ω
  rw [hω1, Pi.mul_apply]; exact mul_le_mul hω2 hω3 hb (ha.trans hω2)

/-- **Expected linear convergence for interpolated `PolyakSEG`**: when
`γ_min * μ ≤ P[γ j * μS (S j) | ℱ j]` a.s. for every `j < k` (with `0 < A < 1` and `0 < γ j`
a.s.), the expected squared distance contracts geometrically as
`(1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2) ^ k * ‖x₀ - xStar‖ ^ 2`. -/
theorem polyakSEG_interpolated_expected_linear_rate
    {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → E → E} (hg_cont : ∀ s, Continuous (g s))
    {μS : ι → ℝ} (hμS : ∀ s, 0 ≤ μS s) (hg_strong : ∀ s, IsStronglyMonotoneOperator (μS s) (g s))
    {xStar x₀ : E} (hxStar : ∀ s, g s xStar = 0)
    {S : ℕ → Ω → ι} (hS : ∀ j, Measurable[ℱ (j + 1)] (S j))
    {γ : ℕ → Ω → ℝ} (hγ_meas : ∀ j, StronglyMeasurable[ℱ (j + 1)] (γ j))
    (γ_min μ : ℝ) {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ)
    (hγ_pos : ∀ j < k, ∀ᵐ ω ∂P, 0 < γ j ω)
    (hcrit : ∀ j < k, ∀ᵐ ω ∂P, SatisfiesCriticalCond (g (S j ω)) A (γ j ω)
      (polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j))
    (hγμ_int : ∀ j < k, Integrable (fun ω ↦ γ j ω * μS (S j ω)) P)
    (hce_ge : ∀ j < k, ∀ᵐ ω ∂P, γ_min * μ ≤ P[fun ω' ↦ γ j ω' * μS (S j ω') | ℱ j] ω) :
    ∫ ω, ‖polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      (1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  let x : ℕ → Ω → E := fun j ω ↦ polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j
  have hg_mono : ∀ s, IsMonotoneOperator (g s) := fun s ↦ (hg_strong s).isMonotoneOperator (hμS s)
  have hx_meas : ∀ j, StronglyMeasurable[ℱ j] (x j) :=
    fun j ↦ stronglyMeasurable_polyakSEGIter ℱ hg_cont hS hγ_meas x₀ j
  by_cases hx₀ : x₀ = xStar
  · subst hx₀
    have hzero : ∀ᵐ ω ∂P, ‖x k ω - x₀‖ ^ 2 = 0 := by
      filter_upwards [polyakSEGIter_norm_sub_sq_ae_le_init hg_mono hxStar hA0.le hA1.le k
        (fun j hj ↦ (hγ_pos j hj).mono fun _ h ↦ h.le) hcrit] with ω hω
      simp only [sub_self, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow] at hω
      exact le_antisymm hω (sq_nonneg _)
    rw [integral_congr_ae hzero, integral_zero, sub_self, norm_zero]; simp
  have hρ_nonneg : ∀ hk0 : 0 < k, 0 ≤ 1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2 := by
    intro hk0
    have hce0 : γ_min * μ ≤ A := by
      have h1 := integral_mono_ae (integrable_const _) integrable_condExp (hce_ge 0 hk0)
      have h2 := integral_mono_ae (hγμ_int 0 hk0) (integrable_const _) (by
        filter_upwards [hγ_pos 0 hk0, hcrit 0 hk0] with ω hγ0 hcr0
        exact mul_le_of_strongMonotone_criticalCond (hg_strong (S 0 ω)) (hμS (S 0 ω))
          (hxStar (S 0 ω)) hA0.le hγ0.le hcr0 hx₀)
      rw [integral_condExp (ℱ.le 0)] at h1
      simp only [integral_const, probReal_univ, one_smul] at h1 h2
      exact h1.trans h2
    have h1A_pos : 0 < 1 + A := by linarith
    have h1mA : 0 < 1 - A := sub_pos.mpr hA1
    rw [sub_nonneg, div_le_one (sq_pos_of_pos h1A_pos)]
    exact (show 2 * (1 - A) * γ_min * μ = 2 * (1 - A) * (γ_min * μ) by ring).trans_le
      ((mul_le_mul_of_nonneg_left hce0 (by positivity)).trans (by nlinarith))
  let ρ : ℝ := 1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2
  have hind : ∀ j ≤ k, ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂P ≤ ρ ^ j * ‖x₀ - xStar‖ ^ 2 := by
    intro j
    induction j with
    | zero => intro _; simp [x]
    | succ j ih =>
        intro hj
        have hρ := hρ_nonneg (Nat.lt_of_lt_of_le (Nat.zero_lt_succ j) hj)
        have hce := polyakSEG_heterogeneous_condExp_le ℱ hg_cont hμS hg_strong hxStar
          hS hγ_meas hA0 hA1 j (fun i hi ↦ hγ_pos i (Nat.lt_of_le_of_lt hi hj))
          (fun i hi ↦ hcrit i (Nat.lt_of_le_of_lt hi hj)) (hγμ_int j hj)
        have hint_j := integrable_norm_sub_sq_of_ae_le ((hx_meas j).mono (ℱ.le j)) xStar
          (polyakSEGIter_norm_sub_sq_ae_le_init hg_mono hxStar hA0.le hA1.le j
            (fun i hi ↦ (hγ_pos i (hi.trans hj)).mono fun _ h ↦ h.le)
            (fun i hi ↦ hcrit i (hi.trans hj)))
        have hce_le_ρ : P[fun ω ↦ ‖x (j + 1) ω - xStar‖ ^ 2 | ℱ j] ≤ᵐ[P]
            fun ω ↦ ρ * ‖x j ω - xStar‖ ^ 2 := by
          filter_upwards [hce, hce_ge j hj] with ω hω1 hω2
          have hmul1 := mul_le_mul_of_nonneg_left hω2
            (show 0 ≤ 2 * (1 - A) / (1 + A) ^ 2 by positivity)
          have hmul2 : (1 - 2 * (1 - A) / (1 + A) ^ 2 *
                P[fun ω' ↦ γ j ω' * μS (S j ω') | ℱ j] ω) * ‖x j ω - xStar‖ ^ 2 ≤
              ρ * ‖x j ω - xStar‖ ^ 2 := by
            refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
            have halg : ρ = 1 - 2 * (1 - A) / (1 + A) ^ 2 * (γ_min * μ) := by dsimp only [ρ]; ring
            linarith
          exact hω1.trans hmul2
        have hint_step : ∫ ω, ‖x (j + 1) ω - xStar‖ ^ 2 ∂P ≤ ρ * ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂P := by
          have hmono := integral_mono_ae integrable_condExp (hint_j.const_mul ρ) hce_le_ρ
          rwa [integral_condExp (ℱ.le j), integral_const_mul] at hmono
        calc ∫ ω, ‖x (j + 1) ω - xStar‖ ^ 2 ∂P ≤ ρ * ∫ ω, ‖x j ω - xStar‖ ^ 2 ∂P := hint_step
          _ ≤ ρ * (ρ ^ j * ‖x₀ - xStar‖ ^ 2) :=
              mul_le_mul_of_nonneg_left (ih (Nat.le_of_succ_le hj)) hρ
          _ = ρ ^ (j + 1) * ‖x₀ - xStar‖ ^ 2 := by rw [pow_succ']; ring
  exact hind k le_rfl

/-- **Expected linear convergence for `PolyakSEG` with `ℱ j`-adapted `γ j ≥ γ_min`**:
deduces `γ_min * μ ≤ P[γ j * μS (S j) | ℱ j]` from `γ_min ≤ γ j` (`ℱ j`-strongly measurable,
`0 < γ_min`) and `μ ≤ P[μS (S j) | ℱ j]` (`0 < μ`). -/
theorem polyakSEG_interpolated_expected_linear_rate_of_adapted
    {Ω ι E : Type*} {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P]
    (ℱ : Filtration ℕ m₀) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {g : ι → E → E} (hg_cont : ∀ s, Continuous (g s))
    {μS : ι → ℝ} (hμS : ∀ s, 0 ≤ μS s) (hg_strong : ∀ s, IsStronglyMonotoneOperator (μS s) (g s))
    {xStar x₀ : E} (hxStar : ∀ s, g s xStar = 0)
    {S : ℕ → Ω → ι} (hS : ∀ j, Measurable[ℱ (j + 1)] (S j))
    {γ : ℕ → Ω → ℝ} (hγ_meas : ∀ j, StronglyMeasurable[ℱ j] (γ j))
    {γ_min μ A : ℝ} (hγ_min : 0 < γ_min) (hμ : 0 < μ) (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ)
    (hγ_ge : ∀ j < k, ∀ᵐ ω ∂P, γ_min ≤ γ j ω)
    (hcrit : ∀ j < k, ∀ᵐ ω ∂P, SatisfiesCriticalCond (g (S j ω)) A (γ j ω)
      (polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ j))
    (hγμ_int : ∀ j < k, Integrable (fun ω ↦ γ j ω * μS (S j ω)) P)
    (hμ_ce : ∀ j < k, ∀ᵐ ω ∂P, μ ≤ P[fun ω' ↦ μS (S j ω') | ℱ j] ω) :
    ∫ ω, ‖polyakSEGIter (fun i ↦ g (S i ω)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2 ∂P ≤
      (1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  have hμS_int : ∀ j, Integrable (fun ω ↦ μS (S j ω)) P := by
    intro j
    have : Nonempty Ω := nonempty_of_isProbabilityMeasure P
    let ω₀ : Ω := Classical.arbitrary Ω
    have : Nonempty ι := ⟨S j ω₀⟩
    have : Fintype ι := Fintype.ofFinite ι
    let M : ℝ := (Finset.univ : Finset ι).sup' Finset.univ_nonempty (fun s ↦ ‖μS s‖)
    have hmeas : StronglyMeasurable[m₀] (fun ω ↦ μS (S j ω)) :=
      ((Measurable.of_discrete : Measurable μS).comp
        ((hS j).mono (ℱ.le (j + 1)) le_rfl)).stronglyMeasurable
    exact ⟨hmeas.aestronglyMeasurable, HasFiniteIntegral.of_bounded (C := M)
      (Eventually.of_forall fun ω ↦
        Finset.le_sup' (f := fun s : ι ↦ ‖μS s‖) (Finset.mem_univ (S j ω)))⟩
  exact polyakSEG_interpolated_expected_linear_rate ℱ hg_cont hμS hg_strong hxStar hS
    (fun j ↦ (hγ_meas j).mono (ℱ.mono (Nat.le_succ j))) γ_min μ hA0 hA1 k
    (fun j hj ↦ (hγ_ge j hj).mono fun _ h ↦ hγ_min.trans_le h) hcrit hγμ_int
    (fun j hj ↦ condExp_mul_ge_of_stronglyMeasurable_left (hγ_meas j) hγ_min.le (hγ_ge j hj)
      (hμS_int j) (hγμ_int j hj) hμ.le (hμ_ce j hj))

/-- **Expected linear convergence for mini-batch `PolyakSEG` under `miniBatchMeasure`**:
when each `F i` is continuous, `μi i`-strongly monotone (`0 ≤ μi i`), and vanishes at `xStar`,
with positive average strong monotonicity `μ ≤ (n : ℝ)⁻¹ * ∑ i, μi i` (`0 < μ`),
`γ j` `miniBatchFiltration n B j`-measurable with `0 < γ_min ≤ γ j` a.s., and
`γ j * miniBatchModulus μi (ω j)` integrable, the expected squared distance contracts geometrically
at rate `1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2`. -/
theorem polyakSEG_miniBatch_expected_linear_rate
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    {n B : ℕ} [NeZero n] [NeZero B]
    {F : Fin n → E → E} (hF_cont : ∀ i, Continuous (F i))
    {μi : Fin n → ℝ} (hμi : ∀ i, 0 ≤ μi i)
    (hF_strong : ∀ i, IsStronglyMonotoneOperator (μi i) (F i))
    {xStar x₀ : E} (hxStar : ∀ i, F i xStar = 0)
    {γ : ℕ → MiniBatchPath n B → ℝ}
    (hγ_meas : ∀ j, StronglyMeasurable[miniBatchFiltration n B j] (γ j))
    {γ_min μ A : ℝ} (hγ_min : 0 < γ_min) (hμ : 0 < μ)
    (hμ_avg : μ ≤ (n : ℝ)⁻¹ * ∑ i : Fin n, μi i) (hA0 : 0 < A) (hA1 : A < 1) (k : ℕ)
    (hγ_ge : ∀ j < k, ∀ᵐ ω ∂(miniBatchMeasure n B), γ_min ≤ γ j ω)
    (hcrit : ∀ j < k, ∀ᵐ ω ∂(miniBatchMeasure n B), SatisfiesCriticalCond (miniBatchOp F (ω j)) A
      (γ j ω) (polyakSEGIter (fun i ↦ miniBatchOp F (ω i)) (fun i ↦ γ i ω) x₀ j))
    (hγμ_int : ∀ j < k,
      Integrable (fun ω ↦ γ j ω * miniBatchModulus μi (ω j)) (miniBatchMeasure n B)) :
    ∫ ω, ‖polyakSEGIter (fun i ↦ miniBatchOp F (ω i)) (fun i ↦ γ i ω) x₀ k - xStar‖ ^ 2
        ∂(miniBatchMeasure n B) ≤
      (1 - 2 * (1 - A) * γ_min * μ / (1 + A) ^ 2) ^ k * ‖x₀ - xStar‖ ^ 2 := by
  let P := miniBatchMeasure n B
  let ℱ := miniBatchFiltration n B
  have hμ_ce : ∀ j < k, ∀ᵐ ω ∂P, μ ≤ P[fun ω' ↦ miniBatchModulus μi (ω' j) | ℱ j] ω := by
    intro j _
    have hS_meas : Measurable (fun ω : MiniBatchPath n B ↦ ω j) := measurable_pi_apply j
    have hmod_meas : StronglyMeasurable[MeasurableSpace.comap
        (fun ω : MiniBatchPath n B ↦ ω j) inferInstance] (fun ω ↦ miniBatchModulus μi (ω j)) :=
      ((Measurable.of_discrete : Measurable (miniBatchModulus μi)).comp
        (measurable_iff_comap_le.mpr le_rfl)).stronglyMeasurable
    have hce := condExp_indep_eq hS_meas.comap_le (ℱ.le j) hmod_meas
      (indep_eval_miniBatchFiltration n B j)
    have hint_eq : ∫ ω, miniBatchModulus μi (ω j) ∂P = (n : ℝ)⁻¹ * ∑ i : Fin n, μi i := by
      have hmap : ∫ ω, miniBatchModulus μi (ω j) ∂P =
          ∫ s, miniBatchModulus μi s ∂(P.map (fun ω ↦ ω j)) :=
        (integral_map hS_meas.aemeasurable
          (Measurable.of_discrete : Measurable (miniBatchModulus μi)).aestronglyMeasurable).symm
      rw [hmap, map_eval_miniBatchMeasure]
      simpa only [miniBatchOp_apply, finiteSumOp_apply, smul_eq_mul, miniBatchModulus_apply] using
        integral_miniBatchOp_miniBatchLaw (E := ℝ) (n := n) (B := B) (fun i (_ : ℝ) ↦ μi i) 0
    filter_upwards [hce] with ω hω
    rw [hω, hint_eq]; exact hμ_avg
  exact polyakSEG_interpolated_expected_linear_rate_of_adapted ℱ
    (fun s ↦ continuous_miniBatchOp s hF_cont)
    (fun s ↦ mul_nonneg (inv_nonneg.mpr (Nat.cast_nonneg B))
      (Finset.sum_nonneg fun b _ ↦ hμi (s b)))
    (fun s ↦ isStronglyMonotoneOperator_miniBatchOp s hF_strong)
    (fun s ↦ miniBatchOp_eq_zero_of_forall s hxStar)
    (measurable_eval_miniBatchFiltration_succ n B) hγ_meas hγ_min hμ hA0 hA1 k
    hγ_ge hcrit hγμ_int hμ_ce

end Implications

/-! ### 4. Necessity of Interpolation (Counterexample) -/

section NoninterpolationCounterexample

/-- Two-component non-interpolated operator family on `ℝ`: `F 0 x = x + 1` and `F 1 x = x - 1`. -/
def noninterpolatedExampleF (i : Fin 2) (x : ℝ) : ℝ :=
  if i = 0 then x + 1 else x - 1

theorem noninterpolatedExampleF_def (i : Fin 2) (x : ℝ) :
    noninterpolatedExampleF i x = (if i = 0 then x + 1 else x - 1) := rfl

@[simp]
theorem noninterpolatedExampleF_zero (x : ℝ) : noninterpolatedExampleF 0 x = x + 1 := rfl

@[simp]
theorem noninterpolatedExampleF_one (x : ℝ) : noninterpolatedExampleF 1 x = x - 1 := rfl

/-- The finite-sum mean operator of `noninterpolatedExampleF` is the identity `x ↦ x`. -/
theorem finiteSumOp_noninterpolatedExampleF (x : ℝ) :
    finiteSumOp noninterpolatedExampleF x = x := by
  rw [finiteSumOp_apply, Fin.sum_univ_two]
  simp only [noninterpolatedExampleF_zero, noninterpolatedExampleF_one, smul_eq_mul]; ring

/-- For batch size `B = 1`, `miniBatchOp noninterpolatedExampleF s x` equals `x ± 1`. -/
theorem miniBatchOp_noninterpolatedExampleF (s : Fin 1 → Fin 2) (x : ℝ) :
    miniBatchOp noninterpolatedExampleF s x = x + (if s 0 = 0 then (1 : ℝ) else -1) := by
  rw [miniBatchOp_apply, Fin.sum_univ_one, Nat.cast_one, inv_one, one_smul]
  have h01 : s 0 = 0 ∨ s 0 = 1 := by omega
  rcases h01 with h | h <;> simp [h, sub_eq_add_neg]

/-- Each component `noninterpolatedExampleF i` is `1`-Lipschitz. -/
theorem lipschitzWith_noninterpolatedExampleF (i : Fin 2) :
    LipschitzWith 1 (noninterpolatedExampleF i) := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  fin_cases i <;> simp [Real.dist_eq]

/-- Each component `noninterpolatedExampleF i` is `1`-strongly monotone. -/
theorem isStronglyMonotoneOperator_noninterpolatedExampleF (i : Fin 2) :
    IsStronglyMonotoneOperator 1 (noninterpolatedExampleF i) := by
  rw [isStronglyMonotoneOperator_iff]; intro x y
  fin_cases i <;> simp [Real.norm_eq_abs, sq_abs, mul_comm, sub_sub_sub_cancel_right]

/-- The component operators `noninterpolatedExampleF 0` and `noninterpolatedExampleF 1` have no
common zero. -/
theorem not_exists_forall_noninterpolatedExampleF_eq_zero :
    ¬ ∃ x : ℝ, ∀ i : Fin 2, noninterpolatedExampleF i x = 0 := by
  rintro ⟨x, hx⟩; have h0 := hx 0; have h1 := hx 1
  simp only [noninterpolatedExampleF_zero, noninterpolatedExampleF_one] at h0 h1; linarith

/-- On `noninterpolatedExampleF` with `A ∈ (0, 1)`, constant `γ_k = A`, `x₀ = 0`, and any
sample path `ω : MiniBatchPath 2 1`, every iterate `x_k` satisfies `|x_k| < 1`, the critical
condition holds, the extrapolated sample operator is nonzero,
`x_{k+1} = (1 - A) * x_k - A * ξ_k`, and `A ≤ (1 - A) * |x_k| + |x_{k+1}|`. -/
theorem polyakSEGIter_noninterpolatedExample_props
    {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (ω : MiniBatchPath 2 1) (k : ℕ) :
    let x := fun j ↦ polyakSEGIter
      (fun i ↦ miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 j
    let ξ : ℝ := if ω k 0 = 0 then 1 else -1
    |x k| < 1 ∧ SatisfiesCriticalCond (miniBatchOp noninterpolatedExampleF (ω k)) A A (x k) ∧
      miniBatchOp noninterpolatedExampleF (ω k)
          (x k - A • miniBatchOp noninterpolatedExampleF (ω k) (x k)) ≠ 0 ∧
      x (k + 1) = (1 - A) * x k - A * ξ ∧ A ≤ (1 - A) * |x k| + |x (k + 1)| := by
  dsimp only
  let x : ℕ → ℝ := fun j ↦
    polyakSEGIter (fun i ↦ miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 j
  have hξ_abs : ∀ j, |(if ω j 0 = 0 then (1 : ℝ) else -1)| = 1 := fun j ↦ by
    split_ifs <;> norm_num
  have hcrit_all : ∀ (j : ℕ) (y : ℝ),
      SatisfiesCriticalCond (miniBatchOp noninterpolatedExampleF (ω j)) A A y := by
    intro j y; rw [satisfiesCriticalCond_iff]
    let ξj : ℝ := if ω j 0 = 0 then 1 else -1
    have hdiff : miniBatchOp noninterpolatedExampleF (ω j)
        (y - A • miniBatchOp noninterpolatedExampleF (ω j) y) -
        miniBatchOp noninterpolatedExampleF (ω j) y = -A * (y + ξj) := by
      rw [miniBatchOp_noninterpolatedExampleF, miniBatchOp_noninterpolatedExampleF, smul_eq_mul]
      dsimp only [ξj]; ring
    rw [hdiff, miniBatchOp_noninterpolatedExampleF, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
      abs_neg, abs_of_pos hA0]
  have hstep_all : ∀ j, |x j| < 1 →
      miniBatchOp noninterpolatedExampleF (ω j)
          (x j - A • miniBatchOp noninterpolatedExampleF (ω j) (x j)) ≠ 0 ∧
        x (j + 1) = (1 - A) * x j - A * (if ω j 0 = 0 then (1 : ℝ) else -1) ∧ |x (j + 1)| < 1 := by
    intro j hj
    let ξj : ℝ := if ω j 0 = 0 then 1 else -1
    have hxy_ne : x j + ξj ≠ 0 := fun h0 ↦ by
      have : |x j| = |ξj| := by rw [show x j = -ξj by linarith, abs_neg]
      rw [hξ_abs j] at this; linarith
    have hhat : miniBatchOp noninterpolatedExampleF (ω j)
        (x j - A • miniBatchOp noninterpolatedExampleF (ω j) (x j)) = (1 - A) * (x j + ξj) := by
      rw [miniBatchOp_noninterpolatedExampleF, miniBatchOp_noninterpolatedExampleF, smul_eq_mul]
      dsimp only [ξj]; ring
    have hhat_ne : miniBatchOp noninterpolatedExampleF (ω j)
        (x j - A • miniBatchOp noninterpolatedExampleF (ω j) (x j)) ≠ 0 := by
      rw [hhat]; exact mul_ne_zero (sub_ne_zero.mpr hA1.ne') hxy_ne
    have hα :
        polyakSEGStepSize (miniBatchOp noninterpolatedExampleF (ω j)) A (x j) = A / (1 - A) := by
      rw [polyakSEGStepSize_of_ne_zero hhat_ne, hhat, miniBatchOp_noninterpolatedExampleF]
      have h1mA : 1 - A ≠ 0 := sub_ne_zero.mpr hA1.ne'
      simp only [RCLike.inner_apply, conj_trivial, Real.norm_eq_abs, sq_abs]
      change A * ((x j + ξj) * ((1 - A) * (x j + ξj))) / ((1 - A) * (x j + ξj)) ^ 2 = A / (1 - A)
      field_simp [h1mA, hxy_ne]
    have hxsucc : x (j + 1) = (1 - A) * x j - A * ξj := by
      change polyakSEGStep (miniBatchOp noninterpolatedExampleF (ω j)) A (x j) = _
      rw [polyakSEGStep_apply, hα, hhat, smul_eq_mul]; field_simp [sub_ne_zero.mpr hA1.ne']; ring
    have hxsucc_abs : |x (j + 1)| < 1 := by
      rw [hxsucc]
      calc |(1 - A) * x j - A * ξj| ≤ |(1 - A) * x j| + |A * ξj| := abs_sub _ _
        _ = (1 - A) * |x j| + A * |ξj| := by
            rw [abs_mul, abs_mul, abs_of_pos (sub_pos.mpr hA1), abs_of_pos hA0]
        _ < (1 - A) * 1 + A * 1 := by
            rw [hξ_abs j]; linarith [mul_lt_mul_of_pos_left hj (sub_pos.mpr hA1)]
        _ = 1 := by ring
    exact ⟨hhat_ne, hxsucc, hxsucc_abs⟩
  have hlt1 : ∀ j, |x j| < 1 := fun j ↦ by
    induction j with
    | zero => simp [x]
    | succ j ih => exact (hstep_all j ih).2.2
  obtain ⟨hhat_ne, hxsucc, _⟩ := hstep_all k (hlt1 k)
  refine ⟨hlt1 k, hcrit_all k (x k), hhat_ne, hxsucc, ?_⟩
  let ξ : ℝ := if ω k 0 = 0 then 1 else -1
  calc A = A * |ξ| := by rw [hξ_abs k, mul_one]
    _ = |A * ξ| := by rw [abs_mul, abs_of_pos hA0]
    _ = |(1 - A) * x k - x (k + 1)| := by
        rw [hxsucc]; exact congrArg abs (by dsimp only [ξ]; ring)
    _ ≤ |(1 - A) * x k| + |x (k + 1)| := abs_sub _ _
    _ = (1 - A) * |x k| + |x (k + 1)| := by rw [abs_mul, abs_of_pos (sub_pos.mpr hA1)]

/-- On `noninterpolatedExampleF` with `A ∈ (0, 1)` and constant `γ_k = A`, `PolyakSEG` from
`x₀ = 0` fails to converge to the unique root `0` on every stochastic path `ω`. -/
theorem polyakSEGIter_noninterpolatedExample_not_tendsto
    {A : ℝ} (hA0 : 0 < A) (hA1 : A < 1) (ω : MiniBatchPath 2 1) :
    ¬ Tendsto
      (fun k ↦ polyakSEGIter (fun i ↦ miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 k)
      atTop (𝓝 0) := by
  intro htend
  have hlim : Tendsto (fun k ↦ (1 - A) * |polyakSEGIter (fun i ↦
      miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 k| +
      |polyakSEGIter (fun i ↦ miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 (k + 1)|)
      atTop (𝓝 0) := by
    simpa using (htend.abs.const_mul (1 - A)).add (htend.comp (tendsto_add_atTop_nat 1)).abs
  have hge : ∀ k, A ≤ (1 - A) * |polyakSEGIter (fun i ↦
      miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 k| +
      |polyakSEGIter (fun i ↦ miniBatchOp noninterpolatedExampleF (ω i)) (fun _ ↦ A) 0 (k + 1)| :=
    fun k ↦ (polyakSEGIter_noninterpolatedExample_props hA0 hA1 ω k).2.2.2.2
  linarith [ge_of_tendsto hlim (Eventually.of_forall hge)]

/-- **Necessity of interpolation**: there exists a non-interpolated finite-sum root-finding
problem whose component operators are all Lipschitz and strongly monotone, with a unique root
`xStar`, such that for every `A ∈ (0, 1)` there exist constant step-size `γ > 0` and initial
point `x₀` for which `PolyakSEG` satisfies the critical condition at every iteration yet fails to
converge to `xStar` on every stochastic path. -/
theorem exists_noninterpolated_polyakSEG_not_tendsto :
    ∃ (n B : ℕ) (_ : NeZero n) (_ : NeZero B)
      (F : Fin n → ℝ → ℝ) (L : ℝ≥0) (μ : ℝ) (xStar : ℝ),
      (∀ i, LipschitzWith L (F i)) ∧ 0 < μ ∧ (∀ i, IsStronglyMonotoneOperator μ (F i)) ∧
      (∀ x, finiteSumOp F x = 0 ↔ x = xStar) ∧ (¬ ∃ x, ∀ i, F i x = 0) ∧
      ∀ A ∈ Set.Ioo (0 : ℝ) 1, ∃ γ > 0, ∃ x₀ : ℝ, ∀ ω : MiniBatchPath n B,
        (∀ k, SatisfiesCriticalCond (miniBatchOp F (ω k)) A γ
          (polyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun _ ↦ γ) x₀ k)) ∧
        ¬ Tendsto (fun k ↦ polyakSEGIter (fun j ↦ miniBatchOp F (ω j)) (fun _ ↦ γ) x₀ k)
          atTop (𝓝 xStar) := by
  refine ⟨2, 1, inferInstance, inferInstance, noninterpolatedExampleF, 1, 1, 0,
    lipschitzWith_noninterpolatedExampleF, one_pos,
    isStronglyMonotoneOperator_noninterpolatedExampleF,
    fun x ↦ by rw [finiteSumOp_noninterpolatedExampleF],
    not_exists_forall_noninterpolatedExampleF_eq_zero, ?_⟩
  rintro A ⟨hA0, hA1⟩
  exact ⟨A, hA0, 0, fun ω ↦ ⟨fun k ↦ (polyakSEGIter_noninterpolatedExample_props hA0 hA1 ω k).2.1,
    polyakSEGIter_noninterpolatedExample_not_tendsto hA0 hA1 ω⟩⟩

end NoninterpolationCounterexample

end Papers.arxiv_2609_26581


