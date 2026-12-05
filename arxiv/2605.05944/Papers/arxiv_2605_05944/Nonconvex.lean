module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zimeng Wang, Alp Yurtsever, "Universal
   Adaptive Proximal Gradient Methods via Gradient Mapping Accumulation", arXiv:2605.05944 (v1),
   https://arxiv.org/abs/2605.05944v1. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2605_05944.AdaptiveProxGrad
public import Papers.arxiv_2605_05944.SummationBounds

import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity
import TauCeti.Analysis.SpecialFunctions.Sqrt

/-!
# Nonconvex Convergence Analysis of Adaptive Proximal Gradient

This module formalizes the deterministic and stochastic stationarity analysis of adaptive proximal
gradient for `F(x) = f(x) + h(x)` with `L`-smooth (possibly nonconvex) `f` and proper
lower-semicontinuous convex `h` under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.compositeObj_proxGradStep_descent`,
  `Papers.arxiv_2605_05944.adaProx_smooth_descent`: composite descent inequality.
* `Papers.arxiv_2605_05944.adaProxDetGapBound`, `Papers.arxiv_2605_05944.adaProx_det_gap_le`,
  `Papers.arxiv_2605_05944.adaProx_det_nonconvex_rate`: uniform gap bound and `O(1 / t)` rate.
* `Papers.arxiv_2605_05944.adaProx_stoch_inner_sum_le`,
  `Papers.arxiv_2605_05944.adaProx_stoch_inner_sum_le_of_condExp`: expected inner-product sum
  bound without step-size surrogates.
* `Papers.arxiv_2605_05944.ncScaleConst`, `Papers.arxiv_2605_05944.ncStochConst`,
  `Papers.arxiv_2605_05944.adaProx_stoch_scale_le`,
  `Papers.arxiv_2605_05944.adaProx_stoch_nonconvex_high_prob`,
  `Papers.arxiv_2605_05944.adaProxMinibatch`,
  `Papers.arxiv_2605_05944.adaProx_stoch_nonconvex_high_prob_minibatch`: expected denominator
  bound and high-probability stationarity rates for general and mini-batch stochastic gradients.
* `Papers.arxiv_2605_05944.adaProx_stoch_nonconvex_unit_batch`,
  `Papers.arxiv_2605_05944.inc_batch_variance_sum_le`,
  `Papers.arxiv_2605_05944.adaProx_stoch_nonconvex_inc_batch`: unit-batch and increasing-batch
  convergence regimes.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{lem:F-descent}` (`main.tex:401-425`): `compositeObj_proxGradStep_descent`,
  `adaProx_smooth_descent`.
* `\label{lem:bd-F}` (`main.tex:437-476`): `adaProxDetGapBound`, `adaProx_det_gap_le`.
* `\label{thm:nc-deter}` (`main.tex:478-508`): `adaProx_det_nonconvex_rate`.
* `\label{ass:bd-stoch}` and `\label{eq:var-bd}` (`main.tex:518-538`): `adaProxMinibatch`,
  `adaProx_stoch_nonconvex_high_prob_minibatch`.
* `\label{lem:stoc-ip-sum}` (`main.tex:564-588`): `adaProx_stoch_inner_sum_le`,
  `adaProx_stoch_inner_sum_le_of_condExp`.
* `\label{thm:nc-stoc}` and `\label{eq:stoch-S-final}` (`main.tex:592-689`): `ncScaleConst`,
  `ncStochConst`, `adaProx_stoch_scale_le`, `adaProx_stoch_nonconvex_high_prob`.
* Section 3.2 Remark (`main.tex:691-693`): `adaProx_stoch_nonconvex_unit_batch`,
  `inc_batch_variance_sum_le`, `adaProx_stoch_nonconvex_inc_batch`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Private Algebraic and Trajectory Helpers -/

private lemma integrable_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (t : ℕ) (hf : ∀ k, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ range t, f k ω) μ := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hadd : Integrable (fun ω ↦ (∑ k ∈ range m, f k ω) + f m ω) μ := ih.add (hf m)
    simpa only [sum_range_succ] using hadd

private lemma integral_sum_range {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (t : ℕ) (hf : ∀ k, Integrable (f k) μ) :
    ∫ ω, (∑ k ∈ range t, f k ω) ∂μ = ∑ k ∈ range t, ∫ ω, f k ω ∂μ := by
  induction t with
  | zero => simp
  | succ m ih =>
    simp_rw [sum_range_succ]; rw [integral_add (integrable_sum_range m hf) (hf m), ih]

section TrajectorySums

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma adaProx_sum_div_scale_sq_le {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H}
    (hbd : ∀ k, ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    ∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
        (adaProxScale stepGrad h γ η x₀ k) ^ 2 ≤
      2 * (1 + D ^ 2 / η ^ 2) * Real.log (adaProxScale stepGrad h γ η x₀ t / γ) := by
  have hlem := lemma_summation_log (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k]
    exact norm_adaProxModelGradMap_sq_le hγ hη (hbd k)) t
  simp_rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀] at hlem
  rw [show (adaProxScale stepGrad h γ η x₀ t) ^ 2 / γ ^ 2 =
    (adaProxScale stepGrad h γ η x₀ t / γ) ^ 2 from (div_pow _ _ 2).symm, Real.log_pow] at hlem
  linarith

private lemma adaProx_sum_div_scale_bounds {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H}
    (hbd : ∀ k, ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    2 * (adaProxScale stepGrad h γ η x₀ t - γ) ≤
      ∑ k ∈ range t,
        ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 / adaProxScale stepGrad h γ η x₀ k ∧
    ∑ k ∈ range t,
        ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 / adaProxScale stepGrad h γ η x₀ k ≤
      (1 + Real.sqrt (1 + D ^ 2 / η ^ 2)) * (adaProxScale stepGrad h γ η x₀ t - γ) := by
  have hlem := lemma_summation_sqrt (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _) (fun k ↦ by
    rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k]
    exact norm_adaProxModelGradMap_sq_le hγ hη (hbd k)) t
  simp_rw [← adaProxScale_eq_sqrt stepGrad h hγ hη x₀] at hlem
  rwa [Real.sqrt_sq hγ.le] at hlem

variable [CompleteSpace H]

/-- Composite descent inequality for a proximal-gradient update driven by an arbitrary gradient
approximation `g`. -/
theorem compositeObj_proxGradStep_descent {f : H → ℝ} {gradF : H → H} {h : H → EReal} {L : ℝ}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hsmooth : HasLipschitzGrad L f gradF)
    {x : H} (hx : h x ≠ ⊤) {τ : ℝ≥0} (hτ : 0 < τ) (g : H) :
    let xNext := proxGradStep (fun _ ↦ g) h τ x
    compositeObj f h xNext ≤ compositeObj f h x + ⟪gradF x - g, xNext - x⟫ -
      (τ : ℝ)⁻¹ * ‖xNext - x‖ ^ 2 + L / 2 * ‖xNext - x‖ ^ 2 := by
  intro xNext
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H)
    (gradMapping_sub_mem_subdifferential (fun _ ↦ g) hh hlsc hconv hτ x) hx
  rw [innerₗ_apply_apply, gradMapping_of_pos (fun _ ↦ g) h hτ x, inner_sub_right,
    real_inner_smul_right, real_inner_self_eq_norm_sq] at hsub
  change (h xNext).toReal + ((τ : ℝ)⁻¹ * ‖x - xNext‖ ^ 2 - ⟪x - xNext, g⟫) ≤ (h x).toReal at hsub
  have hg_ip : ⟪x - xNext, g⟫ = -⟪g, xNext - x⟫ := by
    rw [show x - xNext = -(xNext - x) by abel, inner_neg_left, real_inner_comm]
  rw [hg_ip, norm_sub_rev x xNext] at hsub
  have hf_le := hsmooth.apply_le_add_inner_add_div_norm_sq x xNext
  have hip_sub : ⟪gradF x - g, xNext - x⟫ = ⟪gradF x, xNext - x⟫ - ⟪g, xNext - x⟫ :=
    inner_sub_left _ _ _
  simp only [compositeObj_def]; linarith

/-- One-step smooth composite descent along `adaProxIter stepGrad h γ η x₀`. -/
theorem adaProx_smooth_descent {f : H → ℝ} {gradF : H → H} {stepGrad : ℕ → H → H}
    {h : H → EReal} {L : ℝ} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hsmooth : HasLipschitzGrad L f gradF)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} (hx₀ : h x₀ ≠ ⊤) (k : ℕ) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let xNext := adaProxIter stepGrad h γ η x₀ (k + 1)
    let τk := adaProxStepSize stepGrad h γ η x₀ k
    compositeObj f h xNext ≤ compositeObj f h xk + ⟪gradF xk - stepGrad k xk, xNext - xk⟫ -
      (τk : ℝ)⁻¹ * ‖xNext - xk‖ ^ 2 + L / 2 * ‖xNext - xk‖ ^ 2 := by
  intro xk xNext τk
  simpa only [xNext, adaProxIter_succ] using compositeObj_proxGradStep_descent hh hlsc hconv
    hsmooth (apply_adaProxIter_ne_top hh hlsc hconv hγ hη hx₀ k)
    (adaProxStepSize_pos stepGrad h hγ hη x₀ k) (stepGrad k xk)

private lemma adaProx_smooth_descent_gradMap {f : H → ℝ} {gradF : H → H} {stepGrad : ℕ → H → H}
    {h : H → EReal} {L : ℝ} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (hsmooth : HasLipschitzGrad L f gradF)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} (hx₀ : h x₀ ≠ ⊤) (k : ℕ) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let xNext := adaProxIter stepGrad h γ η x₀ (k + 1)
    let Sk := adaProxScale stepGrad h γ η x₀ k
    let Gk := adaProxModelGradMap stepGrad h γ η x₀ k
    compositeObj f h xNext ≤ compositeObj f h xk + ⟪gradF xk - stepGrad k xk, xNext - xk⟫ -
      (η / Sk) * ‖Gk‖ ^ 2 + L / 2 * (η / Sk) ^ 2 * ‖Gk‖ ^ 2 := by
  intro xk xNext Sk Gk
  have hd := adaProx_smooth_descent (stepGrad := stepGrad) hh hlsc hconv hsmooth hγ hη hx₀ k
  have hSk := adaProxScale_pos stepGrad h hγ η x₀ k
  have hcoe : (adaProxStepSize stepGrad h γ η x₀ k : ℝ) = η / Sk :=
    coe_adaProxStepSize stepGrad h hγ hη.le x₀ k
  have hnorm : ‖xNext - xk‖ = (η / Sk) * ‖Gk‖ := norm_adaProxIter_succ_sub stepGrad h hγ hη x₀ k
  have h1 : (adaProxStepSize stepGrad h γ η x₀ k : ℝ)⁻¹ * ‖xNext - xk‖ ^ 2 =
      (η / Sk) * ‖Gk‖ ^ 2 := by rw [hcoe, hnorm]; field_simp [hη.ne', hSk.ne']
  have h2 : L / 2 * ‖xNext - xk‖ ^ 2 = L / 2 * (η / Sk) ^ 2 * ‖Gk‖ ^ 2 := by rw [hnorm]; ring
  linarith

end TrajectorySums

/-! ### Deterministic Nonconvex Convergence -/

section DeterministicNonconvex

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Uniform objective-gap upper bound `M` for full-gradient adaptive proximal gradient in the
smooth nonconvex setting:
`Δ₀ + max 0 (L * (η^2 + D^2) * log (L * η / (2 * γ)) + L * D^2 / 2)`. -/
def adaProxDetGapBound (L γ η D Δ₀ : ℝ) : ℝ :=
  Δ₀ + max 0 (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2)

theorem adaProxDetGapBound_def (L γ η D Δ₀ : ℝ) :
    adaProxDetGapBound L γ η D Δ₀ =
      Δ₀ + max 0 (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2) := by rfl

/-- Uniform objective-gap upper bound for deterministic adaptive proximal gradient: under
`L`-smoothness of `f` and bounded step increments `‖x_{k+1} - x_k‖ ≤ D`, every iterate satisfies
`0 ≤ F(x_t) - F*` and `F(x_t) - F* ≤ adaProxDetGapBound L γ η D (F(x₀) - F*)`. -/
theorem adaProx_det_gap_le {f : H → ℝ} {gradF : H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hstep_bd : ∀ k,
      ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ gradF) h γ η x₀ k‖ ≤ D) (t : ℕ) :
    0 ≤ compositeObj f h (adaProxIter (fun _ ↦ gradF) h γ η x₀ t) - optVal f h ∧
    compositeObj f h (adaProxIter (fun _ ↦ gradF) h γ η x₀ t) - optVal f h ≤
      adaProxDetGapBound L γ η D (compositeObj f h x₀ - optVal f h) := by
  set x := adaProxIter (fun _ ↦ gradF) h γ η x₀
  set S := adaProxScale (fun _ ↦ gradF) h γ η x₀
  set G := adaProxModelGradMap (fun _ ↦ gradF) h γ η x₀
  refine ⟨sub_optVal_nonneg hbdd (apply_adaProxIter_ne_top hh hlsc hconv hγ hη hx₀ t), ?_⟩
  rw [adaProxDetGapBound_def]
  suffices hobj : compositeObj f h (x t) ≤ compositeObj f h x₀ +
      max 0 (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2) by linarith
  cases t with
  | zero =>
    rw [show x 0 = x₀ from adaProxIter_zero _ _ _ _ _]
    linarith [le_max_left (0 : ℝ)
      (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2)]
  | succ m =>
    have hstep_f : ∀ k, compositeObj f h (x (k + 1)) - compositeObj f h (x k) ≤
        (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 := fun k ↦ by
      have hd := adaProx_smooth_descent_gradMap (stepGrad := fun _ ↦ gradF)
        hh hlsc hconv hsmooth hγ hη hx₀ k
      have hSk := adaProxScale_pos (fun _ ↦ gradF) h hγ η x₀ k
      have hip : ⟪gradF (x k) - gradF (x k), x (k + 1) - x k⟫ = 0 := by simp
      linarith [show -(η / S k) * ‖G k‖ ^ 2 + L / 2 * (η / S k) ^ 2 * ‖G k‖ ^ 2 =
        (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 by field_simp [hη.ne', hSk.ne']; ring]
    have htel : compositeObj f h (x (m + 1)) - compositeObj f h x₀ ≤
        ∑ k ∈ range (m + 1), (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 := by
      rw [show x₀ = x 0 from (adaProxIter_zero _ _ _ _ _).symm,
        ← sum_range_sub (fun k ↦ compositeObj f h (x k)) (m + 1)]
      exact sum_le_sum fun k _ ↦ hstep_f k
    by_cases hcase : L * η / 2 < γ
    · have hsum_le : ∑ k ∈ range (m + 1), (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 ≤ 0 :=
        sum_nonpos fun k _ ↦ mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonpos_of_nonneg (by
          have hgt : L / 2 < S k / η :=
            (lt_div_iff₀ hη).2 (by linarith [le_adaProxScale (fun _ ↦ gradF) h hγ η x₀ k])
          linarith) (sq_nonneg _)) (sq_nonneg _)
      linarith [le_max_left (0 : ℝ)
        (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2)]
    · push Not at hcase
      let A := (range (m + 1)).filter (fun k ↦ S k / η ≤ L / 2)
      have h0A : 0 ∈ A := mem_filter.2 ⟨Finset.mem_range.2 (Nat.zero_lt_succ m), by
        rw [show S 0 = γ from adaProxScale_zero _ _ _ _ _, div_le_iff₀ hη]; linarith⟩
      let kStar := A.max' ⟨0, h0A⟩
      have hkStar_mem := max'_mem A ⟨0, h0A⟩
      have hkStar_lt : kStar < m + 1 := Finset.mem_range.1 (mem_filter.1 hkStar_mem).1
      have hkStar_le : S kStar ≤ L * η / 2 := by
        linarith [(div_le_iff₀ hη).1 (mem_filter.1 hkStar_mem).2]
      have htail_nonpos : ∑ k ∈ range (m + 1) \ range (kStar + 1),
          (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 ≤ 0 := by
        refine sum_nonpos fun k hk ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
        have hSk_gt : L / 2 < S k / η := by
          by_contra hle; push Not at hle
          exact (le_max' A k (mem_filter.2 ⟨Finset.mem_range.2 hk.1, hle⟩)).not_gt (by omega)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)) (sq_nonneg _)
      have hsplit := (sum_sdiff (range_mono (Nat.succ_le_of_lt hkStar_lt)) (f := fun k ↦
        (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2)).symm
      have hhead : ∑ k ∈ range (m + 1), (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 ≤
          (L * η ^ 2 / 2) * ∑ k ∈ range (kStar + 1), ‖G k‖ ^ 2 / (S k) ^ 2 := by
        have h1 : ∑ k ∈ range (kStar + 1), (L / 2 - S k / η) * (η / S k) ^ 2 * ‖G k‖ ^ 2 ≤
            ∑ k ∈ range (kStar + 1), (L * η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) :=
          sum_le_sum fun k _ ↦ by
            have hSk := div_nonneg (adaProxScale_pos (fun _ ↦ gradF) h hγ η x₀ k).le hη.le
            exact (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right (sub_le_self _ hSk) (sq_nonneg _)) (sq_nonneg _)).trans_eq
              (by ring)
        rw [← mul_sum] at h1; linarith
      have hsum_log := adaProx_sum_div_scale_sq_le hγ hη hstep_bd kStar
      have hlast_term : ‖G kStar‖ ^ 2 / (S kStar) ^ 2 ≤ D ^ 2 / η ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos (adaProxScale_pos _ h hγ η x₀ kStar))).2
          (norm_adaProxModelGradMap_sq_le hγ hη (hstep_bd kStar))
      have hlog_mono : Real.log (S kStar / γ) ≤ Real.log (L * η / (2 * γ)) :=
        Real.log_le_log (div_pos (adaProxScale_pos _ h hγ η x₀ kStar) hγ)
          (by simpa [div_div, mul_comm (2 : ℝ) γ] using div_le_div_of_nonneg_right hkStar_le hγ.le)
      rw [sum_range_succ _ kStar, mul_add] at hhead
      have hpart1 : (L * η ^ 2 / 2) * ∑ k ∈ range kStar, ‖G k‖ ^ 2 / (S k) ^ 2 ≤
          L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) := by
        have h1 := (mul_le_mul_of_nonneg_left hsum_log (by positivity : 0 ≤ L * η ^ 2 / 2)).trans_eq
          (by field_simp [hη.ne'] :
            L * η ^ 2 / 2 * (2 * (1 + D ^ 2 / η ^ 2) * Real.log (S kStar / γ)) =
              L * (η ^ 2 + D ^ 2) * Real.log (S kStar / γ))
        exact h1.trans (mul_le_mul_of_nonneg_left hlog_mono
          (mul_pos hL (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD))).le)
      have hpart2 : (L * η ^ 2 / 2) * (‖G kStar‖ ^ 2 / (S kStar) ^ 2) ≤ L * D ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_left hlast_term (by positivity : 0 ≤ L * η ^ 2 / 2)).trans_eq
          (by field_simp [hη.ne'])
      linarith [le_max_right (0 : ℝ)
        (L * (η ^ 2 + D ^ 2) * Real.log (L * η / (2 * γ)) + L * D ^ 2 / 2)]

/-- Deterministic `O(1 / t)` squared gradient-mapping stationarity rate for full-gradient adaptive
proximal gradient in the smooth nonconvex setting. -/
theorem adaProx_det_nonconvex_rate {f : H → ℝ} {gradF : H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hstep_bd : ∀ k,
      ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ gradF) h γ η x₀ k‖ ≤ D) {t : ℕ} (ht : 1 ≤ t) :
    let M := adaProxDetGapBound L γ η D (compositeObj f h x₀ - optVal f h)
    (t : ℝ)⁻¹ * ∑ k ∈ range t, ‖adaProxFullGradMap gradF (fun _ ↦ gradF) h γ η x₀ k‖ ^ 2 ≤
      (t : ℝ)⁻¹ * ((M / η + L * η + L * D / 2) ^ 2 + 2 * M * γ / η) := by
  intro M
  set x := adaProxIter (fun _ ↦ gradF) h γ η x₀
  set S := adaProxScale (fun _ ↦ gradF) h γ η x₀
  set G := adaProxModelGradMap (fun _ ↦ gradF) h γ η x₀
  let Δ : ℕ → ℝ := fun k ↦ compositeObj f h (x k) - optVal f h
  have hgap := adaProx_det_gap_le hh hlsc hconv hL hsmooth hbdd hγ hη hD hx₀ hstep_bd
  have hM_nn : 0 ≤ M := (hgap 0).1.trans (hgap 0).2
  have hstep_G : ∀ k, ‖G k‖ ^ 2 ≤
      (S k / η) * (Δ k - Δ (k + 1)) + (L * η / 2) * (‖G k‖ ^ 2 / S k) := fun k ↦ by
    have hd := adaProx_smooth_descent_gradMap (stepGrad := fun _ ↦ gradF)
      hh hlsc hconv hsmooth hγ hη hx₀ k
    have hSk := adaProxScale_pos (fun _ ↦ gradF) h hγ η x₀ k
    have hip : ⟪gradF (x k) - gradF (x k), x (k + 1) - x k⟫ = 0 := by simp
    have h1 : (η / S k) * ‖G k‖ ^ 2 ≤ Δ k - Δ (k + 1) + L / 2 * (η / S k) ^ 2 * ‖G k‖ ^ 2 := by
      simp only [Δ]; linarith
    have hmul := mul_le_mul_of_nonneg_left h1 (div_pos hSk hη).le
    have hSk_ne : S k ≠ 0 := hSk.ne'
    have hlhs : (S k / η) * ((η / S k) * ‖G k‖ ^ 2) = ‖G k‖ ^ 2 := by field_simp [hSk_ne, hη.ne']
    have hrhs : (S k / η) * (Δ k - Δ (k + 1) + L / 2 * (η / S k) ^ 2 * ‖G k‖ ^ 2) =
        (S k / η) * (Δ k - Δ (k + 1)) + (L * η / 2) * (‖G k‖ ^ 2 / S k) := by
      field_simp [hSk_ne, hη.ne']
    linarith
  have hab_le : ∑ k ∈ range t, (S k / η) * (Δ k - Δ (k + 1)) ≤ (M / η) * S t := by
    have h1 := sum_mul_sub_le_of_monotone (w := fun k ↦ S k / η) (d := Δ) (M := M) (t := t)
      (fun k _ ↦ div_nonneg (adaProxScale_pos (fun _ ↦ gradF) h hγ η x₀ k).le hη.le)
      (fun k _ ↦ div_le_div_of_nonneg_right
        (adaProxScale_mono (fun _ ↦ gradF) h hγ η x₀ (Nat.le_succ k)) hη.le)
      (fun k _ ↦ (hgap k).2) (hgap t).1 hM_nn
    linarith [show (S t / η) * M = (M / η) * S t by ring]
  have hsqrt_sum : ∑ k ∈ range t, ‖G k‖ ^ 2 / S k ≤ (2 + D / η) * (S t - γ) := by
    have hrad : Real.sqrt (1 + D ^ 2 / η ^ 2) ≤ 1 + D / η := by
      refine le_of_sq_le_sq ?_ (by positivity)
      rw [Real.sq_sqrt (by positivity), add_sq, div_pow]; linarith [div_pos hD hη]
    exact (adaProx_sum_div_scale_bounds hγ hη hstep_bd t).2.trans
      (mul_le_mul_of_nonneg_right (by linarith)
        (sub_nonneg.2 (le_adaProxScale (fun _ ↦ gradF) h hγ η x₀ t)))
  set U := Real.sqrt (∑ k ∈ range t, ‖G k‖ ^ 2)
  have hSt_le : S t ≤ γ + U := by
    rw [show S t = adaProxScale (fun _ ↦ gradF) h γ η x₀ t from rfl,
      adaProxScale_eq_sqrt (fun _ ↦ gradF) h hγ hη x₀ t]
    exact (Real.sqrt_add_le_add_sqrt (γ ^ 2) _).trans_eq (by rw [Real.sqrt_sq hγ.le])
  have hsum1 : ∑ k ∈ range t, ‖G k‖ ^ 2 ≤
      ∑ k ∈ range t, (S k / η) * (Δ k - Δ (k + 1)) +
        (L * η / 2) * ∑ k ∈ range t, ‖G k‖ ^ 2 / S k := by
    rw [mul_sum, ← sum_add_distrib]; exact sum_le_sum fun k _ ↦ hstep_G k
  have h1 := (mul_le_mul_of_nonneg_left hSt_le (div_nonneg hM_nn hη.le)).trans_eq
    (by ring : (M / η) * (γ + U) = M * γ / η + (M / η) * U)
  have h2 : (L * η / 2) * ∑ k ∈ range t, ‖G k‖ ^ 2 / S k ≤ (L * η + L * D / 2) * U :=
    ((mul_le_mul_of_nonneg_left hsqrt_sum (by positivity : 0 ≤ L * η / 2)).trans
      (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (sub_le_iff_le_add'.2 hSt_le)
        (by positivity : 0 ≤ 2 + D / η)) (by positivity : 0 ≤ L * η / 2))).trans_eq
      (by field_simp [hη.ne'])
  have hquad := lemma_quadratic (a := M / η + L * η + L * D / 2) (b := M * γ / η) (x := U) (by
    rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]; linarith)
  rw [Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)] at hquad
  simp only [adaProxFullGradMap_eq_modelGradMap]
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  exact (mul_le_mul_of_nonneg_left hquad (inv_pos.2 ht_pos).le).trans_eq (by ring)

end DeterministicNonconvex

/-! ### Stochastic Inner-Product Sum Estimate -/

section StochasticInnerProductBound

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma integrable_scale_and_log {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H)
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) (t : ℕ) :
    Integrable (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t) μ ∧
    Integrable (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ) μ ∧
    Integrable (fun ω ↦ Real.log (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ)) μ := by
  have hS_sm : StronglyMeasurable[mΩ] (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t) :=
    ((stronglyAdapted_adaProx_of_seq ℱ hg_meas hh hlsc hconv hγ hη x₀).2.1 t).mono (ℱ.le t)
  set K := (Real.sqrt (1 + D ^ 2 / η ^ 2)) ^ t
  have hS_int : Integrable (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hS_sm.aestronglyMeasurable (γ * K)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (adaProxScale_pos _ h hγ η x₀ t)]
        exact adaProxScale_le_geom hγ hη t fun j _ ↦ hstep_bd ω j))
  have hlog_sm : StronglyMeasurable[mΩ]
      (fun ω ↦ Real.log (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ)) :=
    (Real.measurable_log.comp (hS_sm.div stronglyMeasurable_const).measurable).stronglyMeasurable
  have hlog_int : Integrable
      (fun ω ↦ Real.log (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ)) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hlog_sm.aestronglyMeasurable |Real.log K|
      (Filter.Eventually.of_forall fun ω ↦ by
        have hge1 : 1 ≤ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ :=
          (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)
        have hleK : adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ ≤ K :=
          (div_le_iff₀ hγ).2 (by linarith [adaProxScale_le_geom hγ hη t fun j _ ↦ hstep_bd ω j])
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
        exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hleK).trans (le_abs_self _)))
  exact ⟨hS_int, hS_int.div_const γ, hlog_int⟩

private lemma integrable_stoch_ip {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H) {gradF : H → H}
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) (k : ℕ) :
    Integrable (fun ω ↦
      ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫) μ := by
  obtain ⟨hx_ad, _, _⟩ := stronglyAdapted_adaProx_of_seq ℱ hg_meas hh hlsc hconv hγ hη x₀
  exact integrable_inner_of_memLp_two (hδ_L2 k)
    (MemLp.of_bound (((hx_ad (k + 1)).mono (ℱ.le (k + 1))).sub
      ((hx_ad k).mono (ℱ.le k))).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun ω ↦ hstep_bd ω k))

/-- Expected inner-product sum bound between stochastic gradient errors `∇f(x_k) - g_k` and step
increments `x_{k+1} - x_k` along the adaptive proximal gradient trajectory:
`𝔼[∑_{k<t} ⟪δ_k, x_{k+1} - x_k⟫] ≤ σ * √(2*(η^2 + D^2) * ∑_{k<t} 1/b_k) * √(log 𝔼[S_t/γ])`. -/
theorem adaProx_stoch_inner_sum_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (gradF : H → H) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) (x₀ : H)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k)
    (hvar : ∀ k, ∫ ω,
      ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b k : ℝ))
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) (t : ℕ) :
    ∫ ω, (∑ k ∈ range t,
      ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫) ∂μ ≤
      σ * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
        Real.sqrt (Real.log (∫ ω, adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ ∂μ)) := by
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
  let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ gradF (x k ω) - g k ω
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖Gtilde k ω‖ / S k ω
  obtain ⟨_, hS_ad, hG_ad⟩ := stronglyAdapted_adaProx_of_seq ℱ hg_meas hh hlsc hconv hγ hη x₀
  have hip_int := integrable_stoch_ip (μ := μ) ℱ hh hlsc hconv hg_meas hγ hη x₀ hδ_L2 hstep_bd
  have hY_sm : ∀ k, StronglyMeasurable[mΩ] (Y k) := fun k ↦
    ((hG_ad k).mono (ℱ.le (k + 1))).norm.div ((hS_ad k).mono (ℱ.le k))
  have hY_bd : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ D / η := fun k ω ↦
    ⟨div_nonneg (norm_nonneg _) (adaProxScale_pos _ h hγ η x₀ k).le, (le_div_iff₀' hη).2 <|
      (show η * Y k ω = (η / S k ω) * ‖Gtilde k ω‖ by simp only [Y]; ring).trans_le
        ((norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k) ▸ hstep_bd ω k)⟩
  have hY_L2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦
    MemLp.of_bound (hY_sm k).aestronglyMeasurable (D / η) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_bd k ω).1]; exact (hY_bd k ω).2)
  have hYsq_int : ∀ k, Integrable (fun ω ↦ (Y k ω) ^ 2) μ := fun k ↦
    (hY_L2 k).integrable_norm_pow two_ne_zero |>.congr (Filter.Eventually.of_forall fun ω ↦ by
      simp [Real.norm_eq_abs, sq_abs])
  have hterm_le : ∀ k, ∫ ω, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ∂μ ≤
      σ * η * ((1 / Real.sqrt (b k : ℝ)) * Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) := fun k ↦ by
    have hX_L2 := (hδ_L2 k).norm
    have hXY_int : Integrable (fun ω ↦ η * (‖δ k ω‖ * Y k ω)) μ := by
      refine ((hX_L2.integrable one_le_two).const_mul (η * (D / η))).mono'
        ((hX_L2.aestronglyMeasurable.mul (hY_sm k).aestronglyMeasurable).const_mul η)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hη.le (mul_nonneg (norm_nonneg _) (hY_bd k ω).1))]
      linarith [mul_le_mul_of_nonneg_left (hY_bd k ω).2 (mul_nonneg hη.le (norm_nonneg (δ k ω)))]
    have hint1 := integral_mono (hip_int k) hXY_int fun ω ↦ (real_inner_le_norm _ _).trans_eq (by
      change ‖δ k ω‖ * ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ = η * (‖δ k ω‖ * (‖Gtilde k ω‖ / S k ω))
      rw [norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k]; ring)
    rw [integral_const_mul] at hint1
    have hcs := integral_mul_le_sqrt_mul_sqrt (Filter.Eventually.of_forall fun ω ↦ norm_nonneg _)
      (Filter.Eventually.of_forall fun ω ↦ (hY_bd k ω).1) hX_L2 (hY_L2 k)
    have hsb_pos : 0 < Real.sqrt (b k : ℝ) := Real.sqrt_pos.2 (Nat.cast_pos.2 (hb k))
    have hvar_sqrt : Real.sqrt (∫ ω, ‖δ k ω‖ ^ 2 ∂μ) ≤ σ * (1 / Real.sqrt (b k : ℝ)) :=
      (Real.sqrt_le_sqrt (hvar k)).trans_eq (by
        rw [Real.sqrt_div (sq_nonneg σ), Real.sqrt_sq hσ]; field_simp [hsb_pos.ne'])
    rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)] at hcs
    linarith [mul_le_mul_of_nonneg_left
      (hcs.trans (mul_le_mul_of_nonneg_right hvar_sqrt (Real.sqrt_nonneg _))) hη.le]
  have hsum_step : ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
      σ * η * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
        Real.sqrt (∫ ω, (∑ k ∈ range t, (Y k ω) ^ 2) ∂μ) := by
    rw [integral_sum_range t hip_int]
    have hcs_sum : ∑ k ∈ range t, (1 / Real.sqrt (b k : ℝ)) * Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ) ≤
        Real.sqrt (∑ k ∈ range t, (1 / Real.sqrt (b k : ℝ)) ^ 2) *
          Real.sqrt (∑ k ∈ range t, (Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) ^ 2) := by
      have hsq := sum_mul_sq_le_sq_mul_sq (range t) (fun k ↦ 1 / Real.sqrt (b k : ℝ))
        (fun k ↦ Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ))
      rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
      exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)
    have hb_eq : (∑ k ∈ range t, (1 / Real.sqrt (b k : ℝ)) ^ 2) =
        ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ) := sum_congr rfl fun k _ ↦ by
      rw [div_pow, one_pow, Real.sq_sqrt (Nat.cast_nonneg (b k))]
    have hY_eq : (∑ k ∈ range t, (Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) ^ 2) =
        ∫ ω, (∑ k ∈ range t, (Y k ω) ^ 2) ∂μ := by
      rw [integral_sum_range t hYsq_int]
      exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
    calc ∑ k ∈ range t, ∫ ω, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ∂μ
        ≤ σ * η * ∑ k ∈ range t, (1 / Real.sqrt (b k : ℝ)) *
            Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ) := by
          rw [mul_sum]; exact sum_le_sum fun k _ ↦ hterm_le k
      _ ≤ σ * η * (Real.sqrt (∑ k ∈ range t, (1 / Real.sqrt (b k : ℝ)) ^ 2) *
            Real.sqrt (∑ k ∈ range t, (Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left hcs_sum (mul_nonneg hσ hη.le)
      _ = _ := by rw [hb_eq, hY_eq]; ring
  obtain ⟨_, hSdiv_int, hSlog_int⟩ :=
    integrable_scale_and_log (μ := μ) ℱ hh hlsc hconv hg_meas hγ hη x₀ hstep_bd t
  have hint_Y_le : ∫ ω, (∑ k ∈ range t, (Y k ω) ^ 2) ∂μ ≤
      2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ) := by
    have hY_pt : ∀ ω, ∑ k ∈ range t, (Y k ω) ^ 2 ≤
        2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) := fun ω ↦ by
      simpa only [Y, S, Gtilde, div_pow] using adaProx_sum_div_scale_sq_le hγ hη (hstep_bd ω) t
    calc ∫ ω, (∑ k ∈ range t, (Y k ω) ^ 2) ∂μ
        ≤ ∫ ω, 2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) ∂μ :=
          integral_mono (integrable_sum_range t hYsq_int) (hSlog_int.const_mul _) hY_pt
      _ = 2 * (1 + D ^ 2 / η ^ 2) * ∫ ω, Real.log (S t ω / γ) ∂μ := integral_const_mul _ _
      _ ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ) :=
          mul_le_mul_of_nonneg_left (integral_log_le_log_integral
            (Filter.Eventually.of_forall fun ω ↦
              (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)) hSdiv_int hSlog_int)
            (by positivity)
  have hpos_in : 0 < 2 * (η ^ 2 + D ^ 2) :=
    mul_pos two_pos (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD))
  have hη_sqrt : η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) = Real.sqrt (2 * (η ^ 2 + D ^ 2)) := by
    symm; rw [Real.sqrt_eq_iff_eq_sq hpos_in.le (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]; field_simp [hη.ne']
  calc ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ
      ≤ σ * η * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
          Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ)) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_Y_le) (by positivity))
    _ = σ * ((η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2))) *
          Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ))) *
          Real.sqrt (Real.log (∫ ω, S t ω / γ ∂μ)) := by rw [Real.sqrt_mul (by positivity)]; ring
    _ = _ := by rw [hη_sqrt, ← Real.sqrt_mul hpos_in.le]

/-- Conditional-variance specialization of `adaProx_stoch_inner_sum_le` assuming
`μ[fun ω ↦ ‖∇f(x_k ω) - g_k ω‖^2 | ℱ k] ≤ᵐ[μ] σ^2 / b_k`. -/
theorem adaProx_stoch_inner_sum_le_of_condExp {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) (gradF : H → H) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) (x₀ : H)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k)
    (hcond_var : ∀ k,
      μ[fun ω ↦ ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 | ℱ k] ≤ᵐ[μ]
        fun _ ↦ σ ^ 2 / (b k : ℝ))
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) (t : ℕ) :
    ∫ ω, (∑ k ∈ range t,
      ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫) ∂μ ≤
      σ * Real.sqrt (2 * (η ^ 2 + D ^ 2) * ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
        Real.sqrt (Real.log (∫ ω, adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ ∂μ)) := by
  refine adaProx_stoch_inner_sum_le ℱ hh hlsc hconv gradF hg_meas hγ hη hD x₀ hδ_L2 hσ hb
    (fun k ↦ ?_) hstep_bd t
  rw [← integral_condExp (ℱ.le k)]
  exact (integral_mono_ae integrable_condExp (integrable_const _) (hcond_var k)).trans_eq (by simp)

end StochasticInnerProductBound

/-! ### High-Probability Stochastic Nonconvex Convergence -/

section StochasticNonconvex

/-- Explicit closed-form problem constant governing the expected denominator bound `𝔼[S_t]` in the
stochastic smooth nonconvex setting, depending only on `(L, γ, η, D, Δ₀)`. -/
def ncScaleConst (L γ η D Δ₀ : ℝ) : ℝ :=
  let A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
  let B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
  let K := max (max A₀ B₀) 1
  γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η))

theorem ncScaleConst_def (L γ η D Δ₀ : ℝ) :
    ncScaleConst L γ η D Δ₀ =
      let A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
      let B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
      let K := max (max A₀ B₀) 1
      γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) := by rfl

/-- Positivity of `ncScaleConst L γ η D Δ₀` for `γ > 0`, `η > 0`, and `Δ₀ ≥ 0`. -/
theorem ncScaleConst_pos {L γ η D Δ₀ : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hΔ₀ : 0 ≤ Δ₀) :
    0 < ncScaleConst L γ η D Δ₀ := by
  rw [ncScaleConst_def]; dsimp only
  set K := max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
    (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1
  have hK1 : 1 ≤ K := le_max_right _ _
  have h0 := mul_nonneg (by linarith : 0 ≤ K)
    (add_nonneg zero_le_one (mul_nonneg (Real.exp_pos 1).le (Real.log_nonneg hK1)))
  exact mul_pos hγ (by linarith [div_nonneg hΔ₀ (mul_pos hγ hη).le])

/-- Explicit closed-form problem constant governing the high-probability nonconvex stationarity
bound, depending only on `(L, γ, η, D, Δ₀)`. -/
def ncStochConst (L γ η D Δ₀ : ℝ) : ℝ := 24 * (ncScaleConst L γ η D Δ₀) ^ 2 + 4

theorem ncStochConst_def (L γ η D Δ₀ : ℝ) :
    ncStochConst L γ η D Δ₀ = 24 * (ncScaleConst L γ η D Δ₀) ^ 2 + 4 := by rfl

/-- Strict positivity of `ncStochConst L γ η D Δ₀`. -/
theorem ncStochConst_pos (L γ η D Δ₀ : ℝ) : 0 < ncStochConst L γ η D Δ₀ := by
  rw [ncStochConst_def]; positivity

/-- Mini-batch stochastic gradient average `b_k⁻¹ • ∑_{j < b_k} gSample k j ω` at step `k`. -/
def adaProxMinibatch {Ω H : Type*} [AddCommMonoid H] [Module ℝ H] (b : ℕ → ℕ)
    (gSample : ℕ → ℕ → Ω → H) (k : ℕ) (ω : Ω) : H :=
  (b k : ℝ)⁻¹ • ∑ j ∈ range (b k), gSample k j ω

theorem adaProxMinibatch_def {Ω H : Type*} [AddCommMonoid H] [Module ℝ H] (b : ℕ → ℕ)
    (gSample : ℕ → ℕ → Ω → H) :
    adaProxMinibatch b gSample =
      fun k ω ↦ (b k : ℝ)⁻¹ • ∑ j ∈ range (b k), gSample k j ω := by rfl

@[simp]
theorem adaProxMinibatch_apply {Ω H : Type*} [AddCommMonoid H] [Module ℝ H] (b : ℕ → ℕ)
    (gSample : ℕ → ℕ → Ω → H) (k : ℕ) (ω : Ω) :
    adaProxMinibatch b gSample k ω = (b k : ℝ)⁻¹ • ∑ j ∈ range (b k), gSample k j ω := by rfl

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Expected denominator scale bound `𝔼[S_t] ≤ C_S * (1 + (1 + R) * log (1 + R))` with
`R = σ * √(∑_{k < t} 1 / b_k)` for adaptive proximal gradient in the stochastic smooth nonconvex
setting. -/
theorem adaProx_stoch_scale_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k)
    (hvar : ∀ k, ∫ ω,
      ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b k : ℝ))
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D) (t : ℕ) :
    ∫ ω, adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t ∂μ ≤
      ncScaleConst L γ η D (compositeObj f h x₀ - optVal f h) *
        (1 + (1 + σ * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ))) *
          Real.log (1 + σ * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)))) := by
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
  let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ gradF (x k ω) - g k ω
  set Δ₀ := compositeObj f h x₀ - optVal f h
  set Bt := ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)
  set R := σ * Real.sqrt Bt
  have hR_nn : 0 ≤ R := mul_nonneg hσ (Real.sqrt_nonneg _)
  have hpt : ∀ ω, S t ω / γ ≤
      (1 + Δ₀ / (2 * γ * η) + (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t ω / γ)) +
        (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun ω ↦ by
    have hstep_k : ∀ k, η * (‖Gtilde k ω‖ ^ 2 / S k ω) ≤
        (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) +
          (L * η ^ 2 / 2) * (‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2) +
          ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun k ↦ by
      have hd := adaProx_smooth_descent_gradMap (stepGrad := fun j _ ↦ g j ω)
        hh hlsc hconv hsmooth hγ hη hx₀ k
      linarith [show η * (‖Gtilde k ω‖ ^ 2 / S k ω) = (η / S k ω) * ‖Gtilde k ω‖ ^ 2 by ring,
        show (L * η ^ 2 / 2) * (‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2) =
          L / 2 * (η / S k ω) ^ 2 * ‖Gtilde k ω‖ ^ 2 by ring]
    have htel :
        ∑ k ∈ range t, (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) ≤ Δ₀ := by
      have hxt_ge := optVal_le_compositeObj hbdd
        (apply_adaProxIter_ne_top (stepGrad := fun j _ ↦ g j ω) hh hlsc hconv hγ hη hx₀ t)
      have hneg : ∑ k ∈ range t, (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) =
          -∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - compositeObj f h (x k ω)) := by
        rw [← sum_neg_distrib]; exact sum_congr rfl fun _ _ ↦ by ring
      rw [hneg, sum_range_sub (fun k ↦ compositeObj f h (x k ω)) t,
        show x 0 ω = x₀ from adaProxIter_zero _ _ _ _ _]
      linarith
    have hsqrt_low : 2 * η * (S t ω - γ) ≤ η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω := by
      linarith [mul_le_mul_of_nonneg_left (adaProx_sum_div_scale_bounds hγ hη (hstep_bd ω) t).1
        hη.le]
    have hlog_up : (L * η ^ 2 / 2) * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2 ≤
        L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ) :=
      (mul_le_mul_of_nonneg_left (adaProx_sum_div_scale_sq_le hγ hη (hstep_bd ω) t)
        (by positivity : 0 ≤ L * η ^ 2 / 2)).trans_eq (by
          change L * η ^ 2 / 2 * (2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ)) =
            L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ); field_simp [hη.ne'])
    have hsum_all : η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω ≤
        Δ₀ + L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ) +
          ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
      have h1 : η * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / S k ω ≤
          ∑ k ∈ range t, (compositeObj f h (x k ω) - compositeObj f h (x (k + 1) ω)) +
            (L * η ^ 2 / 2) * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2 +
            ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
        rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
        exact sum_le_sum fun k _ ↦ hstep_k k
      linarith
    have hdiv := div_le_div_of_nonneg_right (hsqrt_low.trans hsum_all)
      (by positivity : 0 ≤ 2 * γ * η)
    rw [show 2 * η * (S t ω - γ) / (2 * γ * η) = S t ω / γ - 1 by field_simp [hγ.ne', hη.ne'],
      show (Δ₀ + L * (η ^ 2 + D ^ 2) * Real.log (S t ω / γ) +
        ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) / (2 * γ * η) =
        Δ₀ / (2 * γ * η) + (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t ω / γ) +
          (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ by
        field_simp [hγ.ne', hη.ne']] at hdiv
    linarith
  obtain ⟨_, hSdiv_int, hSlog_int⟩ :=
    integrable_scale_and_log (μ := μ) ℱ hh hlsc hconv hg_meas hγ hη x₀ hstep_bd t
  have hip_sum_int : Integrable (fun ω ↦ ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) μ :=
    integrable_sum_range t (integrable_stoch_ip (μ := μ) ℱ hh hlsc hconv hg_meas hγ hη x₀
      hδ_L2 hstep_bd)
  set E := ∫ ω, S t ω / γ ∂μ
  have hE_ge1 : 1 ≤ E := (show (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ by simp).trans_le
    (integral_mono (integrable_const _) hSdiv_int fun ω ↦
      (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t))
  set A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
  set B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
  have hA₀_pos : 0 < A₀ :=
    div_pos (mul_pos hL (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD))) (mul_pos hγ hη)
  have hint_E : E ≤ (1 + Δ₀ / (2 * γ * η)) + A₀ / 2 * Real.log E +
      B₀ * R * Real.sqrt (Real.log E) := by
    let f12 : Ω → ℝ := fun ω ↦
      1 + Δ₀ / (2 * γ * η) + (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t ω / γ)
    let f3 : Ω → ℝ := fun ω ↦ (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫
    have hf12 : Integrable f12 μ := (integrable_const _).add (hSlog_int.const_mul _)
    have hf3 : Integrable f3 μ := hip_sum_int.const_mul _
    have h1 : E ≤ ∫ ω, f12 ω ∂μ + ∫ ω, f3 ω ∂μ :=
      (integral_mono hSdiv_int (hf12.add hf3) hpt).trans_eq (integral_add hf12 hf3)
    have hf12_eq : ∫ ω, f12 ω ∂μ = 1 + Δ₀ / (2 * γ * η) +
        (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * ∫ ω, Real.log (S t ω / γ) ∂μ := by
      have hsplit12 : ∫ ω, f12 ω ∂μ = ∫ _ω, (1 + Δ₀ / (2 * γ * η)) ∂μ +
          ∫ ω, (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t ω / γ) ∂μ :=
        integral_add (integrable_const _) (hSlog_int.const_mul _)
      rw [hsplit12, integral_const, probReal_univ, one_smul, integral_const_mul]
    have hf3_eq : ∫ ω, f3 ω ∂μ =
        (1 / (2 * γ * η)) * ∫ ω, ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ∂μ :=
      integral_const_mul _ _
    have hjensen := integral_log_le_log_integral
      (Filter.Eventually.of_forall fun ω ↦ (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t))
      hSdiv_int hSlog_int
    have hip_bd : ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
        σ * (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt Bt) * Real.sqrt (Real.log E) := by
      refine (adaProx_stoch_inner_sum_le ℱ hh hlsc hconv gradF hg_meas hγ hη hD x₀
        hδ_L2 hσ hb hvar hstep_bd t).trans_eq ?_
      rw [Real.sqrt_mul (by positivity)]
    have hm1 := mul_le_mul_of_nonneg_left hjensen
      (by positivity : 0 ≤ L * (η ^ 2 + D ^ 2) / (2 * γ * η))
    have hm2 := mul_le_mul_of_nonneg_left hip_bd (by positivity : 0 ≤ 1 / (2 * γ * η))
    have hA_half : L * (η ^ 2 + D ^ 2) / (2 * γ * η) = A₀ / 2 := by simp only [A₀]; ring
    have hB_eq : (1 / (2 * γ * η)) * (σ * (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * Real.sqrt Bt) *
        Real.sqrt (Real.log E)) = B₀ * R * Real.sqrt (Real.log E) := by simp only [B₀, R]; ring
    rw [hA_half] at hm1 hf12_eq
    rw [hB_eq] at hm2
    linarith
  have hsqrt_amgm : Real.sqrt (Real.log E) ≤ (1 + Real.log E) / 2 := by
    nlinarith [sq_nonneg (Real.sqrt (Real.log E) - 1), Real.sq_sqrt (Real.log_nonneg hE_ge1)]
  set a := (A₀ + B₀ * R) / 2
  set b_const := 1 + Δ₀ / (2 * γ * η) + B₀ * R / 2
  have hE_log_in : E ≤ a * Real.log E + b_const := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_amgm (mul_nonneg (by positivity : 0 ≤ B₀) hR_nn)
    have ha_eq : a * Real.log E + b_const =
        (1 + Δ₀ / (2 * γ * η)) + A₀ / 2 * Real.log E + B₀ * R * ((1 + Real.log E) / 2) := by
      simp only [a, b_const]; ring
    linarith
  have hsolved := lemma_log (by positivity : 0 < a) (lt_of_lt_of_le zero_lt_one hE_ge1) hE_log_in
  have h2a : 2 * a = A₀ + B₀ * R := by simp only [a]; ring
  have h2b : 2 * b_const - 2 * a = 2 + Δ₀ / (γ * η) - A₀ := by
    simp only [a, b_const]; field_simp [hγ.ne', hη.ne']; ring
  have haff := affine_mul_log_le_const_mul hA₀_pos (by positivity : 0 ≤ B₀) hR_nn
  set K := max (max A₀ B₀) 1
  have h1_le_rate : 1 ≤ 1 + (1 + R) * Real.log (1 + R) := by
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + R)]
  have hconst_nn : 0 ≤ 2 + Δ₀ / (γ * η) :=
    add_nonneg (by norm_num) (div_nonneg (sub_optVal_nonneg hbdd hx₀) (mul_pos hγ hη).le)
  have hE_final : E ≤ (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) *
      (1 + (1 + R) * Real.log (1 + R)) := by
    have hconst_le := le_mul_of_one_le_right hconst_nn h1_le_rate
    rw [h2a] at hsolved
    have hstep1 : E ≤ (A₀ + B₀ * R) * Real.log (A₀ + B₀ * R) + (2 + Δ₀ / (γ * η)) := by linarith
    nlinarith [show 0 ≤ A₀ from hA₀_pos.le]
  rw [show E = (∫ ω, S t ω ∂μ) / γ from integral_div γ (S t), div_le_iff₀ hγ] at hE_final
  rw [ncScaleConst_def]; dsimp only
  linarith [show (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) *
      (1 + (1 + R) * Real.log (1 + R)) * γ =
      γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) *
        (1 + (1 + R) * Real.log (1 + R)) by ring]

/-- High-probability nonconvex stationarity convergence rate for adaptive proximal gradient with
stochastic gradients. -/
theorem adaProx_stoch_nonconvex_high_prob {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k)
    (hvar : ∀ k, ∫ ω,
      ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b k : ℝ))
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - ε) ≤
      μ {ω | (t : ℝ)⁻¹ *
          ∑ k ∈ range t, ‖adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k‖ ^ 2 ≤
        ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) * (1 / ((t : ℝ) * ε ^ 2)) *
          ((1 + σ ^ 2 * ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
            (1 + (Real.log (1 + σ * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)))) ^ 2))} := by
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
  let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
  let Gfull : ℕ → Ω → H := fun k ω ↦ adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ gradF (x k ω) - g k ω
  let X : Ω → ℝ := fun ω ↦ Real.sqrt (∑ k ∈ range t, ‖Gfull k ω‖ ^ 2)
  let Z : Ω → ℝ := fun ω ↦ ∑ k ∈ range t, ‖δ k ω‖ ^ 2
  set Δ₀ := compositeObj f h x₀ - optVal f h
  set Bt := ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)
  set R := σ * Real.sqrt Bt
  have hBt_nn : 0 ≤ Bt := sum_nonneg fun _ _ ↦ by positivity
  have hG_diff : ∀ ω k, ‖Gfull k ω - Gtilde k ω‖ ≤ ‖δ k ω‖ := fun ω k ↦ by
    have hτ := adaProxStepSize_pos (fun j _ ↦ g j ω) h hγ hη x₀ k
    have hfull_eq : Gfull k ω = gradMapping (fun _ ↦ gradF (x k ω)) h
        (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k) (x k ω) := by
      simp only [Gfull, adaProxFullGradMap_apply, gradMapping_def, proxGradStep_def, x]
    have htilde_eq : Gtilde k ω = gradMapping (fun _ ↦ g k ω) h
        (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k) (x k ω) :=
      adaProxModelGradMap_apply _ _ _ _ _ _
    rw [hfull_eq, htilde_eq]
    exact norm_gradMapping_sub_gradMapping_le hh hlsc hconv hτ (gradF (x k ω)) (g k ω) (x k ω)
  have hX_pt : ∀ ω, X ω ≤ Real.sqrt 2 * S t ω + Real.sqrt 2 * Real.sqrt (Z ω) := fun ω ↦ by
    have hsum_le : ∑ k ∈ range t, ‖Gfull k ω‖ ^ 2 ≤
        2 * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 + 2 * Z ω := by
      simp only [Z, mul_sum, ← sum_add_distrib]
      refine sum_le_sum fun k _ ↦ ?_
      have htri : ‖Gfull k ω‖ ≤ ‖Gtilde k ω‖ + ‖δ k ω‖ :=
        (norm_le_norm_add_norm_sub' (Gfull k ω) (Gtilde k ω)).trans
          (add_le_add_right (hG_diff ω k) _)
      nlinarith [pow_le_pow_left₀ (norm_nonneg _) htri 2, sq_nonneg (‖Gtilde k ω‖ - ‖δ k ω‖)]
    have hSt_ge : Real.sqrt (∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2) ≤ S t ω := by
      change Real.sqrt (∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2) ≤ adaProxScale _ h γ η x₀ t
      rw [adaProxScale_eq_sqrt _ h hγ hη x₀ t]; exact Real.sqrt_le_sqrt (by linarith [sq_nonneg γ])
    have h1 := (Real.sqrt_le_sqrt hsum_le).trans
      (Real.sqrt_add_le_add_sqrt (2 * ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2) (2 * Z ω))
    rw [Real.sqrt_mul two_pos.le, Real.sqrt_mul two_pos.le] at h1
    exact h1.trans (add_le_add_left (mul_le_mul_of_nonneg_left hSt_ge (Real.sqrt_nonneg _)) _)
  obtain ⟨hSt_int, _, _⟩ :=
    integrable_scale_and_log (μ := μ) ℱ hh hlsc hconv hg_meas hγ hη x₀ hstep_bd t
  have hZ_int : Integrable Z μ :=
    integrable_sum_range t fun k ↦ (hδ_L2 k).integrable_norm_pow two_ne_zero
  have hsqrtZ_int : Integrable (fun ω ↦ Real.sqrt (Z ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hZ_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hZ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    simp only [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    nlinarith [sq_nonneg (Real.sqrt (Z ω) - 1),
      Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _ : 0 ≤ Z ω)]
  have hX_sm : StronglyMeasurable[mΩ] X := by
    refine Real.continuous_sqrt.comp_stronglyMeasurable ?_
    rw [show (fun ω ↦ ∑ k ∈ range t, ‖Gfull k ω‖ ^ 2) =
        ∑ k ∈ range t, fun ω ↦ ‖Gfull k ω‖ ^ 2 by ext ω; simp [Finset.sum_apply]]
    exact Finset.stronglyMeasurable_sum (range t) fun k _ ↦
      (((stronglyAdapted_adaProxFullGradMap ℱ hsmooth.continuous_grad hg_meas
        hh hlsc hconv hγ hη x₀ k).mono (ℱ.le k)).norm.pow 2)
  have hrhs_int : Integrable (fun ω ↦ Real.sqrt 2 * S t ω + Real.sqrt 2 * Real.sqrt (Z ω)) μ :=
    (hSt_int.const_mul _).add (hsqrtZ_int.const_mul _)
  have hX_int : Integrable X μ := hrhs_int.mono' hX_sm.aestronglyMeasurable
    (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]; exact hX_pt ω)
  have hEX_le : ∫ ω, X ω ∂μ ≤ Real.sqrt 2 * (∫ ω, S t ω ∂μ) + Real.sqrt 2 * R := by
    have h1 := integral_mono hX_int hrhs_int hX_pt
    rw [integral_add (hSt_int.const_mul _) (hsqrtZ_int.const_mul _),
      integral_const_mul, integral_const_mul] at h1
    have hjensen := integral_sqrt_le_sqrt_integral
      (Filter.Eventually.of_forall fun _ ↦ sum_nonneg fun _ _ ↦ sq_nonneg _) hZ_int hsqrtZ_int
    have hEZ : ∫ ω, Z ω ∂μ ≤ σ ^ 2 * Bt := by
      simp only [Z, Bt]
      rw [integral_sum_range t fun k ↦ (hδ_L2 k).integrable_norm_pow two_ne_zero, mul_sum]
      exact sum_le_sum fun k _ ↦ by simpa [div_eq_mul_inv] using hvar k
    have hsqrtEZ : Real.sqrt (∫ ω, Z ω ∂μ) ≤ R :=
      (Real.sqrt_le_sqrt hEZ).trans_eq (by rw [Real.sqrt_mul (sq_nonneg σ), Real.sqrt_sq hσ])
    linarith [mul_le_mul_of_nonneg_left (hjensen.trans hsqrtEZ) (Real.sqrt_nonneg 2)]
  have hS_exp_le := adaProx_stoch_scale_le ℱ hh hlsc hconv hL hsmooth hbdd hg_meas hγ hη hD hx₀
    hδ_L2 hσ hb hvar hstep_bd t
  set CS := ncScaleConst L γ η D Δ₀
  have hEX_sq : (∫ ω, X ω ∂μ) ^ 2 ≤
      ncStochConst L γ η D Δ₀ * ((1 + σ ^ 2 * Bt) * (1 + (Real.log (1 + R)) ^ 2)) := by
    have h1 : (∫ ω, X ω ∂μ) ^ 2 ≤ 4 * (∫ ω, S t ω ∂μ) ^ 2 + 4 * R ^ 2 := by
      have hsq := pow_le_pow_left₀ (integral_nonneg fun _ ↦ Real.sqrt_nonneg _) hEX_le 2
      have hs2 : (Real.sqrt 2) ^ 2 = 2 := Real.sq_sqrt two_pos.le
      nlinarith [sq_nonneg (Real.sqrt 2 * (∫ ω, S t ω ∂μ) - Real.sqrt 2 * R)]
    have h2 : (∫ ω, S t ω ∂μ) ^ 2 ≤ CS ^ 2 * (1 + (1 + R) * Real.log (1 + R)) ^ 2 := by
      simpa only [mul_pow, CS] using
        pow_le_pow_left₀ (integral_nonneg fun _ ↦ (adaProxScale_pos _ h hγ η x₀ t).le) hS_exp_le 2
    have hR2 : R ^ 2 = σ ^ 2 * Bt := by simp only [R, mul_pow, Real.sq_sqrt hBt_nn]
    rw [ncStochConst_def, show ncScaleConst L γ η D Δ₀ = CS from rfl, ← hR2]
    nlinarith [mul_le_mul_of_nonneg_left (one_add_mul_log_sq_le R) (sq_nonneg CS),
      sq_nonneg R, sq_nonneg (Real.log (1 + R))]
  have hmarkov := prob_sq_le_div_sq_of_nonneg
    (Filter.Eventually.of_forall fun _ ↦ Real.sqrt_nonneg _) hX_int hε.1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hε_pos : 0 < ε := hε.1
  have hsub_ev : {ω | (X ω) ^ 2 ≤ (∫ ω', X ω' ∂μ) ^ 2 / ε ^ 2} ⊆
      {ω | (t : ℝ)⁻¹ * ∑ k ∈ range t, ‖Gfull k ω‖ ^ 2 ≤
        ncStochConst L γ η D Δ₀ * (1 / ((t : ℝ) * ε ^ 2)) *
          ((1 + σ ^ 2 * Bt) * (1 + (Real.log (1 + R)) ^ 2))} := by
    intro ω hω; simp only [Set.mem_ofPred_eq] at hω ⊢
    rw [← Real.sq_sqrt (sum_nonneg fun _ _ ↦ sq_nonneg _)]
    exact (mul_le_mul_of_nonneg_left (hω.trans (div_le_div_of_nonneg_right hEX_sq (sq_nonneg ε)))
      (inv_pos.2 ht_pos).le).trans_eq (by field_simp [ht_pos.ne', hε_pos.ne'])
  exact (ENNReal.ofReal_le_ofReal (hmarkov.trans
    (ENNReal.toReal_mono (measure_ne_top μ _) (measure_mono hsub_ev)))).trans_eq
    (ENNReal.ofReal_toReal (measure_ne_top μ _))

/-- Mini-batch sample specialization of `adaProx_stoch_nonconvex_high_prob` for per-sample
stochastic gradients `gSample : ℕ → ℕ → Ω → H` forming mini-batch averages
`adaProxMinibatch b gSample`. -/
theorem adaProx_stoch_nonconvex_high_prob_minibatch {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k) {gSample : ℕ → ℕ → Ω → H}
    (hgSample_meas : ∀ k, ∀ j < b k, StronglyMeasurable[ℱ (k + 1)] (gSample k j))
    (hgSample_L2 : ∀ k, ∀ j < b k, MemLp (gSample k j) 2 μ)
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun i _ ↦ adaProxMinibatch b gSample i ω) h γ η x₀ (k + 1) -
      adaProxIter (fun i _ ↦ adaProxMinibatch b gSample i ω) h γ η x₀ k‖ ≤ D)
    (hunbiased : ∀ k, ∀ j < b k, μ[gSample k j | ℱ k] =ᵐ[μ]
      fun ω ↦ gradF (adaProxIter (fun i _ ↦ adaProxMinibatch b gSample i ω) h γ η x₀ k))
    (hSample_var : ∀ k, ∀ j < b k, μ[fun ω ↦ ‖gSample k j ω -
      gradF (adaProxIter (fun i _ ↦ adaProxMinibatch b gSample i ω) h γ η x₀ k)‖ ^ 2 |
        ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hSample_orth : ∀ k, ∀ i < b k, ∀ j < b k, i ≠ j →
      ∫ ω, ⟪gSample k i ω -
          gradF (adaProxIter (fun r _ ↦ adaProxMinibatch b gSample r ω) h γ η x₀ k),
        gSample k j ω -
          gradF (adaProxIter (fun r _ ↦ adaProxMinibatch b gSample r ω) h γ η x₀ k)⟫ ∂μ = 0)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - ε) ≤
      μ {ω | (t : ℝ)⁻¹ * ∑ k ∈ range t,
            ‖adaProxFullGradMap gradF
              (fun j _ ↦ adaProxMinibatch b gSample j ω) h γ η x₀ k‖ ^ 2 ≤
        ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) * (1 / ((t : ℝ) * ε ^ 2)) *
          ((1 + σ ^ 2 * ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)) *
            (1 + (Real.log (1 + σ * Real.sqrt (∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)))) ^ 2))} := by
  have hgBatch_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (adaProxMinibatch b gSample k) := by
    intro k
    rw [show adaProxMinibatch b gSample k =
        (b k : ℝ)⁻¹ • ∑ j ∈ range (b k), gSample k j by ext ω; simp [Finset.sum_apply]]
    exact (Finset.stronglyMeasurable_sum (range (b k)) fun j hj ↦
      hgSample_meas k j (Finset.mem_range.1 hj)).const_smul (b k : ℝ)⁻¹
  obtain ⟨hx_ad, _, _⟩ := stronglyAdapted_adaProx_of_seq ℱ hgBatch_meas hh hlsc hconv hγ hη x₀
  let xk : ℕ → Ω → H :=
    fun k ω ↦ adaProxIter (fun i _ ↦ adaProxMinibatch b gSample i ω) h γ η x₀ k
  have hxk_dist : ∀ k ω, ‖xk k ω - x₀‖ ≤ (k : ℝ) * D := fun k ↦ by
    induction k with
    | zero => intro ω; simp [xk]
    | succ k ih =>
      intro ω
      calc ‖xk (k + 1) ω - x₀‖
          ≤ ‖xk (k + 1) ω - xk k ω‖ + ‖xk k ω - x₀‖ := norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ D + (k : ℝ) * D := add_le_add (hstep_bd ω k) (ih ω)
        _ = ((k + 1 : ℕ) : ℝ) * D := by push_cast; ring
  have hgrad_xk_sm : ∀ k, StronglyMeasurable[ℱ k] (fun ω ↦ gradF (xk k ω)) :=
    fun k ↦ hsmooth.continuous_grad.comp_stronglyMeasurable (hx_ad k)
  have hgrad_xk_L2 : ∀ k, MemLp (fun ω ↦ gradF (xk k ω)) 2 μ := fun k ↦
    MemLp.of_bound ((hgrad_xk_sm k).mono (ℱ.le k)).aestronglyMeasurable
      (‖gradF x₀‖ + L * ((k : ℝ) * D)) (Filter.Eventually.of_forall fun ω ↦
        (norm_le_norm_add_norm_sub' (gradF (xk k ω)) (gradF x₀)).trans
          (add_le_add_right ((hsmooth.lipschitz _ _).trans
            (mul_le_mul_of_nonneg_left (hxk_dist k ω) hL.le)) _))
  have hbatch_props : ∀ k,
      MemLp (fun ω ↦ gradF (xk k ω) - adaProxMinibatch b gSample k ω) 2 μ ∧
      ∫ ω, ‖gradF (xk k ω) - adaProxMinibatch b gSample k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b k : ℝ) := by
    intro k
    let δSample : ℕ → Ω → H := fun j ω ↦ gradF (xk k ω) - gSample k j ω
    have hδ_unb : ∀ j < b k, μ[δSample j | ℱ k] =ᵐ[μ] 0 := fun j hj ↦ by
      have hIntG := (hgrad_xk_L2 k).integrable one_le_two
      have hcondG := condExp_of_stronglyMeasurable (ℱ.le k) (hgrad_xk_sm k) hIntG
      filter_upwards [condExp_sub hIntG ((hgSample_L2 k j hj).integrable one_le_two) (ℱ k),
        hunbiased k j hj] with ω h1 h2
      change μ[(fun ω' ↦ gradF (xk k ω')) - gSample k j | ℱ k] ω = 0
      rw [h1, Pi.sub_apply, hcondG, h2, sub_self]
    have hδ_orth : ∀ i < b k, ∀ j < b k, i ≠ j → ∫ ω, ⟪δSample i ω, δSample j ω⟫ ∂μ = 0 :=
      fun i hi j hj hij ↦ by
        simp_rw [δSample, ← neg_sub (gSample k _ _), inner_neg_left, inner_neg_right, neg_neg]
        exact hSample_orth k i hi j hj hij
    have hδ_var : ∀ j < b k, μ[fun ω ↦ ‖δSample j ω‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2 := by
      intro j hj
      have hnorm_eq : (fun ω ↦ ‖δSample j ω‖ ^ 2) =
          (fun ω ↦ ‖gSample k j ω - gradF (xk k ω)‖ ^ 2) := by
        ext ω; simp only [δSample, norm_sub_rev]
      rw [hnorm_eq]; exact hSample_var k j hj
    have hmb := minibatch_noise_variance_le (ℱ.le k) (hb k)
      (fun j hj ↦ ((hgrad_xk_sm k).mono (ℱ.mono (Nat.le_succ k))).sub (hgSample_meas k j hj))
      (fun j hj ↦ (hgrad_xk_L2 k).sub (hgSample_L2 k j hj)) hδ_unb hδ_var hδ_orth
    have hBatch_eq :
        (fun ω ↦ (b k : ℝ)⁻¹ • ∑ j ∈ range (b k), ((fun ω' ↦ gradF (xk k ω')) - gSample k j) ω) =
        (fun ω ↦ gradF (xk k ω) - adaProxMinibatch b gSample k ω) := by
      ext ω
      have hbk_ne : (b k : ℝ) ≠ 0 := Nat.cast_ne_zero.2 (Nat.ne_of_gt (hb k))
      simp only [Pi.sub_apply, adaProxMinibatch_apply, sum_sub_distrib, sum_const, card_range,
        smul_sub]
      rw [← Nat.cast_smul_eq_nsmul ℝ, smul_smul, inv_mul_cancel₀ hbk_ne, one_smul]
    dsimp only [δSample] at hmb
    refine ⟨?_, ?_⟩
    · have hmem := hmb.2.1
      simpa only [hBatch_eq] using hmem
    · have hvar_bd := hmb.2.2.2.2
      rwa [integral_congr_ae (Filter.Eventually.of_forall fun ω ↦ by
        rw [congrFun hBatch_eq ω])] at hvar_bd
  exact adaProx_stoch_nonconvex_high_prob ℱ hh hlsc hconv hL hsmooth hbdd hgBatch_meas
    hγ hη hD hx₀ (fun k ↦ (hbatch_props k).1) hσ hb (fun k ↦ (hbatch_props k).2) hstep_bd ht hε

end StochasticNonconvex

/-! ### Unit-Batch and Increasing-Batch Complexity Regimes -/

/-- Under increasing batch sizes `b_k ≥ σ * √(k + 1)`, the cumulative inverse-batch noise variance
satisfies `σ^2 * ∑_{k < t} (1 / b_k) ≤ 2 * σ * √t`. -/
theorem inc_batch_variance_sum_le {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ}
    (hb_inc : ∀ k : ℕ, σ * Real.sqrt ((k : ℝ) + 1) ≤ (b k : ℝ)) (t : ℕ) :
    σ ^ 2 * ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ) ≤ 2 * σ * Real.sqrt (t : ℝ) := by
  rcases eq_or_lt_of_le hσ with rfl | hσ_pos
  · simp
  · have hinv_sum : ∑ k ∈ range t, (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) ≤ 2 * Real.sqrt (t : ℝ) := by
      have hterm : ∀ k : ℕ, (1 : ℝ) / Real.sqrt ((k : ℝ) + 1) ≤
          2 * (Real.sqrt (((k + 1 : ℕ) : ℝ)) - Real.sqrt (k : ℝ)) := fun k ↦ by
        have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
        rw [show ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 by push_cast; ring,
          div_le_iff₀ (Real.sqrt_pos.2 hk1_pos)]
        have hid : (Real.sqrt ((k : ℝ) + 1) + Real.sqrt (k : ℝ)) *
            (Real.sqrt ((k : ℝ) + 1) - Real.sqrt (k : ℝ)) = 1 := by
          nlinarith [Real.sq_sqrt hk1_pos.le, Real.sq_sqrt (Nat.cast_nonneg (α := ℝ) k)]
        nlinarith [Real.sqrt_le_sqrt (by linarith : (k : ℝ) ≤ (k : ℝ) + 1)]
      calc ∑ k ∈ range t, (1 : ℝ) / Real.sqrt ((k : ℝ) + 1)
          ≤ ∑ k ∈ range t, 2 * (Real.sqrt (((k + 1 : ℕ) : ℝ)) - Real.sqrt (k : ℝ)) :=
            sum_le_sum fun k _ ↦ hterm k
        _ = 2 * Real.sqrt (t : ℝ) := by
            rw [← mul_sum, sum_range_sub (fun k ↦ Real.sqrt (k : ℝ)) t]; simp
    have hstep : ∀ k : ℕ, σ ^ 2 * ((1 : ℝ) / (b k : ℝ)) ≤
        σ * ((1 : ℝ) / Real.sqrt ((k : ℝ) + 1)) := fun k ↦ by
      have hsk1 := Real.sqrt_pos.2 (by positivity : (0 : ℝ) < (k : ℝ) + 1)
      exact (mul_le_mul_of_nonneg_left
        (one_div_le_one_div_of_le (mul_pos hσ_pos hsk1) (hb_inc k)) (sq_nonneg σ)).trans_eq
        (by field_simp [hσ_pos.ne', hsk1.ne'])
    rw [mul_sum]
    exact (sum_le_sum fun k _ ↦ hstep k).trans (by
      rw [← mul_sum]; linarith [mul_le_mul_of_nonneg_left hinv_sum hσ_pos.le])

section BatchSizeRegimes

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

/-- Under unit batch sizes `b_k = 1`, the high-probability nonconvex bound simplifies to the
`Õ((1 / t + σ^2) / ε^2)` neighborhood rate. -/
theorem adaProx_stoch_nonconvex_unit_batch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, ∫ ω,
      ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤ σ ^ 2)
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - ε) ≤
      μ {ω | (t : ℝ)⁻¹ *
          ∑ k ∈ range t, ‖adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k‖ ^ 2 ≤
        ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) *
          ((1 / (t : ℝ) + σ ^ 2) / ε ^ 2) *
            (1 + (Real.log (1 + σ * Real.sqrt (t : ℝ))) ^ 2)} := by
  have hmain := adaProx_stoch_nonconvex_high_prob ℱ hh hlsc hconv hL hsmooth hbdd hg_meas
    hγ hη hD hx₀ hδ_L2 hσ (b := fun _ ↦ 1) (fun _ ↦ le_rfl)
    (fun k ↦ by simpa using hvar k) hstep_bd ht hε
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hε_pos : 0 < ε := hε.1
  rwa [show ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) * (1 / ((t : ℝ) * ε ^ 2)) *
      ((1 + σ ^ 2 * ∑ _k ∈ range t, (1 : ℝ) / ((1 : ℕ) : ℝ)) *
        (1 + (Real.log (1 + σ * Real.sqrt (∑ _k ∈ range t, (1 : ℝ) / ((1 : ℕ) : ℝ)))) ^ 2)) =
      ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 / (t : ℝ) + σ ^ 2) / ε ^ 2) * (1 + (Real.log (1 + σ * Real.sqrt (t : ℝ))) ^ 2) by
    simp only [Nat.cast_one, div_one, sum_const, card_range, nsmul_eq_mul, mul_one]
    field_simp [ht_pos.ne', hε_pos.ne']] at hmain

/-- Under increasing batch sizes `b_k ≥ σ * √(k + 1)` (with `b_k ≥ 1`), adaptive proximal gradient
attains the `Õ((1 / t + σ / √t) / ε^2)` high-probability stationarity convergence rate. -/
theorem adaProx_stoch_nonconvex_inc_batch {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} {gradF : H → H}
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hconv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2}) {L : ℝ} (hL : 0 < L)
    (hsmooth : HasLipschitzGrad L f gradF)
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤}))
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hδ_L2 : ∀ k, MemLp (fun ω ↦
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    {σ : ℝ} (hσ : 0 ≤ σ) {b : ℕ → ℕ} (hb : ∀ k, 1 ≤ b k)
    (hb_inc : ∀ k : ℕ, σ * Real.sqrt ((k : ℝ) + 1) ≤ (b k : ℝ))
    (hvar : ∀ k, ∫ ω,
      ‖gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω‖ ^ 2 ∂μ ≤ σ ^ 2 / (b k : ℝ))
    (hstep_bd : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) {ε : ℝ} (hε : ε ∈ Set.Ioo 0 1) :
    ENNReal.ofReal (1 - ε) ≤
      μ {ω | (t : ℝ)⁻¹ *
          ∑ k ∈ range t, ‖adaProxFullGradMap gradF (fun j _ ↦ g j ω) h γ η x₀ k‖ ^ 2 ≤
        ncStochConst L γ η D (compositeObj f h x₀ - optVal f h) *
          ((1 / (t : ℝ) + 2 * σ / Real.sqrt (t : ℝ)) / ε ^ 2) *
            (1 + (Real.log (1 + Real.sqrt (2 * σ * Real.sqrt (t : ℝ)))) ^ 2)} := by
  refine (adaProx_stoch_nonconvex_high_prob ℱ hh hlsc hconv hL hsmooth hbdd hg_meas
    hγ hη hD hx₀ hδ_L2 hσ hb hvar hstep_bd ht hε).trans (measure_mono fun ω hω ↦ ?_)
  simp only [Set.mem_ofPred_eq] at hω ⊢
  refine hω.trans ?_
  set Bt := ∑ k ∈ range t, (1 : ℝ) / (b k : ℝ)
  have hvar_sum : σ ^ 2 * Bt ≤ 2 * σ * Real.sqrt (t : ℝ) := inc_batch_variance_sum_le hσ hb_inc t
  have hsqrt_le : σ * Real.sqrt Bt ≤ Real.sqrt (2 * σ * Real.sqrt (t : ℝ)) := by
    rw [← Real.sqrt_sq hσ, ← Real.sqrt_mul (sq_nonneg σ) Bt]
    exact Real.sqrt_le_sqrt (by rw [Real.sqrt_sq hσ]; exact hvar_sum)
  have hlog_sq_le : 1 + (Real.log (1 + σ * Real.sqrt Bt)) ^ 2 ≤
      1 + (Real.log (1 + Real.sqrt (2 * σ * Real.sqrt (t : ℝ)))) ^ 2 :=
    add_le_add_right (pow_le_pow_left₀ (Real.log_nonneg (by nlinarith [Real.sqrt_nonneg Bt]))
      (Real.log_le_log (by nlinarith [Real.sqrt_nonneg Bt]) (by linarith)) 2) 1
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hst_pos := Real.sqrt_pos.2 ht_pos
  have hε_pos := hε.1
  have hfactor1 : (1 / ((t : ℝ) * ε ^ 2)) * (1 + σ ^ 2 * Bt) ≤
      (1 / (t : ℝ) + 2 * σ / Real.sqrt (t : ℝ)) / ε ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left
      (by linarith : 1 + σ ^ 2 * Bt ≤ 1 + 2 * σ * Real.sqrt (t : ℝ))
      (by positivity : 0 ≤ 1 / ((t : ℝ) * ε ^ 2))
    have h2 : (1 / ((t : ℝ) * ε ^ 2)) * (1 + 2 * σ * Real.sqrt (t : ℝ)) =
        (1 / (t : ℝ) + 2 * σ / Real.sqrt (t : ℝ)) / ε ^ 2 := by
      have hsqt := Real.mul_self_sqrt ht_pos.le
      field_simp [ht_pos.ne', hst_pos.ne', hε_pos.ne']; nlinarith
    linarith
  have hmul := mul_le_mul hfactor1 hlog_sq_le (by positivity) (by positivity)
  have hC := mul_le_mul_of_nonneg_left hmul
    (ncStochConst_pos L γ η D (compositeObj f h x₀ - optVal f h)).le
  simpa only [mul_assoc] using hC

end BatchSizeRegimes

end Papers.arxiv_2605_05944
