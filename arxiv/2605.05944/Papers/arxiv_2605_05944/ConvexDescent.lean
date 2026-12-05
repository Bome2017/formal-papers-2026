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

import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Positivity

/-!
# Convex Composite Descent Lemmas and Shared Trajectory Infrastructure

This module formalizes the one-step convex composite descent inequalities (Section 4 of Wang and
Yurtsever, `arXiv:2605.05944v1`) for both `G`-Lipschitz and `L`-smooth convex objectives, together
with the shared Abel-summation, stochastic inner-product, and deterministic trajectory-lifting
lemmas under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.compositeObj_proxGradStep_convex_lipschitz_descent`,
  `Papers.arxiv_2605_05944.compositeObj_proxGradStep_convex_smooth_descent`: one-step convex
  composite descent inequalities for general proximal-gradient updates (`G`-Lipschitz and
  `L`-smooth).
* `Papers.arxiv_2605_05944.adaProx_convex_lipschitz_descent`,
  `Papers.arxiv_2605_05944.adaProx_convex_smooth_descent`: specialization of the one-step convex
  composite descent inequalities to the adaptive proximal gradient trajectory.
* `Papers.arxiv_2605_05944.adaProx_sum_div_scale_sq_le_cvx`,
  `Papers.arxiv_2605_05944.adaProx_sum_div_scale_lower_cvx`,
  `Papers.arxiv_2605_05944.sum_inv_stepSize_norm_sq_diff_le`,
  `Papers.arxiv_2605_05944.adaProx_step_prox_ip_le`,
  `Papers.arxiv_2605_05944.adaProx_stoch_setup_cvx`,
  `Papers.arxiv_2605_05944.adaProx_avg_gap_integral_le`,
  `Papers.arxiv_2605_05944.adaProxIter_const_seq`,
  `Papers.arxiv_2605_05944.adaProxAvgIter_const_seq`: shared trajectory summation, stochastic
  martingale-difference setup, ergodic averaging, and deterministic trajectory equality lemmas.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{lem:F-descent-cvx}`, `\label{eq:descent-smooth}`
  (`main.tex:705-772`): `compositeObj_proxGradStep_convex_lipschitz_descent`,
  `compositeObj_proxGradStep_convex_smooth_descent`, `adaProx_convex_lipschitz_descent`,
  `adaProx_convex_smooth_descent`.
* `\label{eq:bound-x-diff}` (`main.tex:850-857`): `sum_inv_stepSize_norm_sq_diff_le`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

/-! ### Shared Algebraic, Summation, and Stochastic Infrastructure -/

section SharedHelpers

private lemma integrable_sum_range_cvx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (t : ℕ) (hf : ∀ k, Integrable (f k) μ) :
    Integrable (fun ω ↦ ∑ k ∈ range t, f k ω) μ := by
  induction t with
  | zero => simp
  | succ m ih =>
    have hadd : Integrable (fun ω ↦ (∑ k ∈ range m, f k ω) + f m ω) μ := ih.add (hf m)
    simpa only [sum_range_succ] using hadd

private lemma integral_sum_range_cvx {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {f : ℕ → Ω → ℝ} (t : ℕ) (hf : ∀ k, Integrable (f k) μ) :
    ∫ ω, (∑ k ∈ range t, f k ω) ∂μ = ∑ k ∈ range t, ∫ ω, f k ω ∂μ := by
  induction t with
  | zero => simp
  | succ m ih =>
    simp_rw [sum_range_succ]; rw [integral_add (integrable_sum_range_cvx m hf) (hf m), ih]

private lemma sum_mul_le_sqrt_mul_sqrt_cvx (u v : ℕ → ℝ) (t : ℕ) :
    ∑ k ∈ range t, u k * v k ≤
      Real.sqrt (∑ k ∈ range t, (u k) ^ 2) * Real.sqrt (∑ k ∈ range t, (v k) ^ 2) := by
  have hsq := sum_mul_sq_le_sq_mul_sq (range t) u v
  rw [← Real.sqrt_mul (sum_nonneg fun _ _ ↦ sq_nonneg _)]
  exact le_of_sq_le_sq (hsq.trans_eq (Real.sq_sqrt (by positivity)).symm) (Real.sqrt_nonneg _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- Deterministic trajectory equivalence between `adaProxIter (fun _ ↦ vF)` and the open-loop
sequence `adaProxIter (fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j))`. -/
theorem adaProxIter_const_seq (vF : H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (k : ℕ) :
    adaProxIter (fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j)) h γ η x₀ k =
      adaProxIter (fun _ ↦ vF) h γ η x₀ k ∧
    adaProxScale (fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j)) h γ η x₀ k =
      adaProxScale (fun _ ↦ vF) h γ η x₀ k := by
  let g : ℕ → H → H := fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j)
  induction k with
  | zero => simp [adaProxIter_zero, adaProxScale_zero]
  | succ k ih =>
    have hτ : adaProxStepSize g h γ η x₀ k = adaProxStepSize (fun _ ↦ vF) h γ η x₀ k := by
      rw [adaProxStepSize_apply, adaProxStepSize_apply]
      dsimp only [g]
      rw [ih.2]
    have hxNext : adaProxIter g h γ η x₀ (k + 1) = adaProxIter (fun _ ↦ vF) h γ η x₀ (k + 1) := by
      rw [adaProxIter_succ, adaProxIter_succ, hτ]
      dsimp only [g]
      rw [ih.1]
    refine ⟨hxNext, ?_⟩
    rw [adaProxScale_succ, adaProxScale_succ, hxNext, ih.1, ih.2]

/-- Ergodic average equality between `adaProxAvgIter (fun _ ↦ vF)` and the open-loop sequence
`adaProxAvgIter (fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j))`. -/
theorem adaProxAvgIter_const_seq (vF : H → H) (h : H → EReal) (γ η : ℝ) (x₀ : H) (t : ℕ) :
    adaProxAvgIter (fun j _ ↦ vF (adaProxIter (fun _ ↦ vF) h γ η x₀ j)) h γ η x₀ t =
      adaProxAvgIter (fun _ ↦ vF) h γ η x₀ t := by
  rw [adaProxAvgIter_apply, adaProxAvgIter_apply]
  congr 1
  exact sum_congr rfl fun k _ ↦ (adaProxIter_const_seq vF h γ η x₀ (k + 1)).1

/-- Logarithmic upper bound on cumulative normalized gradient mappings `∑ ‖G̃_k‖^2 / S_k^2`. -/
theorem adaProx_sum_div_scale_sq_le_cvx {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H}
    (hbd : ∀ k, ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    ∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
        (adaProxScale stepGrad h γ η x₀ k) ^ 2 ≤
      2 * (1 + D ^ 2 / η ^ 2) * Real.log (adaProxScale stepGrad h γ η x₀ t / γ) := by
  have hG_bd : ∀ k, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 ≤
      (D ^ 2 / η ^ 2) * (γ ^ 2 + ∑ i ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ i‖ ^ 2) :=
    fun k ↦ by
      rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k]
      exact norm_adaProxModelGradMap_sq_le hγ hη (hbd k)
  have hlem := lemma_summation_log (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _) hG_bd t
  have heq : (∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
      (γ ^ 2 + ∑ i ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ i‖ ^ 2)) =
      ∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
        (adaProxScale stepGrad h γ η x₀ k) ^ 2 :=
    sum_congr rfl fun k _ ↦ by rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k]
  rw [heq, ← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ t,
    show (adaProxScale stepGrad h γ η x₀ t) ^ 2 / γ ^ 2 =
      (adaProxScale stepGrad h γ η x₀ t / γ) ^ 2 from (div_pow _ _ 2).symm, Real.log_pow] at hlem
  linarith

/-- Lower bound `2 * (S_t - γ) ≤ ∑ ‖G̃_k‖^2 / S_k` along the adaptive proximal trajectory. -/
theorem adaProx_sum_div_scale_lower_cvx {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H}
    (hbd : ∀ k, ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    2 * (adaProxScale stepGrad h γ η x₀ t - γ) ≤
      ∑ k ∈ range t,
        ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 / adaProxScale stepGrad h γ η x₀ k := by
  have hG_bd : ∀ k, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 ≤
      (D ^ 2 / η ^ 2) * (γ ^ 2 + ∑ i ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ i‖ ^ 2) :=
    fun k ↦ by
      rw [← adaProxScale_sq_eq_add_sum stepGrad h hγ hη x₀ k]
      exact norm_adaProxModelGradMap_sq_le hγ hη (hbd k)
  have hlem := (lemma_summation_sqrt (sq_pos_of_pos hγ) (fun _ ↦ sq_nonneg _) hG_bd t).1
  have heq : (∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
      Real.sqrt (γ ^ 2 + ∑ i ∈ range k, ‖adaProxModelGradMap stepGrad h γ η x₀ i‖ ^ 2)) =
      ∑ k ∈ range t, ‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
        adaProxScale stepGrad h γ η x₀ k :=
    sum_congr rfl fun k _ ↦ by rw [← adaProxScale_eq_sqrt stepGrad h hγ hη x₀ k]
  rwa [heq, ← adaProxScale_eq_sqrt stepGrad h hγ hη x₀ t, Real.sqrt_sq hγ.le] at hlem

/-- Abel-summation bound on `∑ (1 / (2 * η_k)) * (‖x_k - xStar‖^2 - ‖x_{k+1} - xStar‖^2)`. -/
theorem sum_inv_stepSize_norm_sq_diff_le {stepGrad : ℕ → H → H} {h : H → EReal}
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ xStar : H}
    (hx_dist : ∀ k, ‖adaProxIter stepGrad h γ η x₀ k - xStar‖ ≤ D) (t : ℕ) :
    ∑ k ∈ range t,
        (1 / (2 * (adaProxStepSize stepGrad h γ η x₀ k : ℝ))) *
          (‖adaProxIter stepGrad h γ η x₀ k - xStar‖ ^ 2 -
            ‖adaProxIter stepGrad h γ η x₀ (k + 1) - xStar‖ ^ 2) ≤
      (D ^ 2 / (2 * η)) * adaProxScale stepGrad h γ η x₀ t := by
  let S := adaProxScale stepGrad h γ η x₀
  let d : ℕ → ℝ := fun k ↦ ‖adaProxIter stepGrad h γ η x₀ k - xStar‖ ^ 2
  have heq : (∑ k ∈ range t,
      (1 / (2 * (adaProxStepSize stepGrad h γ η x₀ k : ℝ))) * (d k - d (k + 1))) =
      ∑ k ∈ range t, (S k / (2 * η)) * (d k - d (k + 1)) := by
    refine sum_congr rfl fun k _ ↦ ?_
    rw [coe_adaProxStepSize stepGrad h hγ hη.le x₀ k]
    have hSk : 0 < S k := adaProxScale_pos stepGrad h hγ η x₀ k
    field_simp [hη.ne', hSk.ne']
    ring
  rw [heq]
  have hab := sum_mul_sub_le_of_monotone (w := fun k ↦ S k / (2 * η)) (d := d) (M := D ^ 2)
    (t := t) (fun k _ ↦ div_nonneg (adaProxScale_pos stepGrad h hγ η x₀ k).le (by positivity))
    (fun k _ ↦ div_le_div_of_nonneg_right
      (adaProxScale_mono stepGrad h hγ η x₀ (Nat.le_succ k)) (by positivity))
    (fun k _ ↦ pow_le_pow_left₀ (norm_nonneg _) (hx_dist k) 2) (sq_nonneg _) (sq_nonneg D)
  exact hab.trans_eq (by ring)

variable [CompleteSpace H]

/-- Proximal one-step regularizer inequality
`h(x_{k+1}) + η * ‖G̃_k‖^2 / S_k ≤ h(x_k) - ⟪g_k, Δx_k⟫`. -/
theorem adaProx_step_prox_ip_le {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (stepGrad : ℕ → H → H) (k : ℕ) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let xNext := adaProxIter stepGrad h γ η x₀ (k + 1)
    let Sk := adaProxScale stepGrad h γ η x₀ k
    let Gk := adaProxModelGradMap stepGrad h γ η x₀ k
    (h xNext).toReal + η * (‖Gk‖ ^ 2 / Sk) ≤ (h xk).toReal - ⟪stepGrad k xk, xNext - xk⟫ := by
  intro xk xNext Sk Gk
  have hxk_top := apply_adaProxIter_ne_top (stepGrad := stepGrad) hh hlsc hh_conv hγ hη hx₀ k
  have hτ_pos := adaProxStepSize_pos stepGrad h hγ hη x₀ k
  have hmem := gradMapping_sub_mem_subdifferential (fun _ ↦ stepGrad k xk) hh hlsc hh_conv hτ_pos xk
  rw [← adaProxIter_succ stepGrad h γ η x₀ k] at hmem
  have hh_sub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hmem hxk_top
  rw [innerₗ_apply_apply, gradMapping_of_pos (fun _ ↦ stepGrad k xk) h hτ_pos xk,
    ← adaProxIter_succ stepGrad h γ η x₀ k, inner_sub_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq] at hh_sub
  have hcoe : (adaProxStepSize stepGrad h γ η x₀ k : ℝ) = η / Sk :=
    coe_adaProxStepSize stepGrad h hγ hη.le x₀ k
  have hnorm : ‖xNext - xk‖ = (η / Sk) * ‖Gk‖ := norm_adaProxIter_succ_sub stepGrad h hγ hη x₀ k
  have hSk_pos : 0 < Sk := adaProxScale_pos stepGrad h hγ η x₀ k
  have hip : ⟪xk - xNext, stepGrad k xk⟫ = -⟪stepGrad k xk, xNext - xk⟫ := by
    rw [show xk - xNext = -(xNext - xk) by abel, inner_neg_left, real_inner_comm]
  have hsq : (adaProxStepSize stepGrad h γ η x₀ k : ℝ)⁻¹ * ‖xk - xNext‖ ^ 2 =
      η * (‖Gk‖ ^ 2 / Sk) := by
    rw [norm_sub_rev, hnorm, hcoe]; field_simp [hη.ne', hSk_pos.ne']
  change (h xNext).toReal + ((adaProxStepSize stepGrad h γ η x₀ k : ℝ)⁻¹ * ‖xk - xNext‖ ^ 2 -
    ⟪xk - xNext, stepGrad k xk⟫) ≤ (h xk).toReal at hh_sub
  rw [hip, hsq] at hh_sub
  linarith

/-- Shared integrability, martingale-difference representation, and stochastic inner-product sum
bound for Algorithm 1 in the convex regime. -/
theorem adaProx_stoch_setup_cvx {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {vF : H → H} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) (x₀ : H) {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    (hunbiased : ∀ k,
      μ[g k | ℱ k] =ᵐ[μ] fun ω ↦ vF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω - vF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k]
      ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hstep_bd : ∀ ω k,
      ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
    let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
    let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
    let δ : ℕ → Ω → H := fun k ω ↦ vF (x k ω) - g k ω
    let Q : Ω → ℝ := fun ω ↦ ∑ k ∈ range t, ‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2
    Integrable (S t) μ ∧ Integrable (fun ω ↦ S t ω / γ) μ ∧
    Integrable (fun ω ↦ Real.log (S t ω / γ)) μ ∧ Integrable Q μ ∧
    Integrable (fun ω ↦ Real.sqrt (Q ω)) μ ∧
    (∀ k, MemLp (δ k) 2 μ) ∧ (∀ k, ∫ ω, ‖δ k ω‖ ^ 2 ∂μ ≤ σ ^ 2) ∧
    (∃ d' : ℕ → Ω → H, IsMartingaleDifference d' ℱ μ ∧
      (∀ k, MemLp (d' k) 2 μ) ∧ ∀ k, d' k =ᵐ[μ] δ k) ∧
    Integrable (fun ω ↦ ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) μ ∧
    ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
      σ * Real.sqrt (2 * (η ^ 2 + D ^ 2) * (t : ℝ)) *
        Real.sqrt (Real.log (∫ ω, S t ω / γ ∂μ)) := by
  intro x S Gtilde δ Q
  obtain ⟨hx_ad, hS_ad, hG_ad⟩ := stronglyAdapted_adaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη x₀
  have hS_sm : StronglyMeasurable[mΩ] (S t) := (hS_ad t).mono (ℱ.le t)
  set K := (Real.sqrt (1 + D ^ 2 / η ^ 2)) ^ t
  have hS_int : Integrable (S t) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hS_sm.aestronglyMeasurable (γ * K)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_pos (adaProxScale_pos _ h hγ η x₀ t)]
        exact adaProxScale_le_geom hγ hη t fun j _ ↦ hstep_bd ω j))
  have hdiv_sm : StronglyMeasurable[mΩ] (fun ω ↦ S t ω / γ) := hS_sm.div stronglyMeasurable_const
  have hlog_sm : StronglyMeasurable[mΩ] (fun ω ↦ Real.log (S t ω / γ)) :=
    (Real.measurable_log.comp hdiv_sm.measurable).stronglyMeasurable
  have hlog_int : Integrable (fun ω ↦ Real.log (S t ω / γ)) μ :=
    memLp_one_iff_integrable.mp (MemLp.of_bound hlog_sm.aestronglyMeasurable |Real.log K|
      (Filter.Eventually.of_forall fun ω ↦ by
        have hge1 : 1 ≤ S t ω / γ := (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)
        have hleK : S t ω / γ ≤ K :=
          (div_le_iff₀ hγ).2 (by linarith [adaProxScale_le_geom hγ hη t fun j _ ↦ hstep_bd ω j])
        rw [Real.norm_eq_abs, abs_of_nonneg (Real.log_nonneg hge1)]
        exact (Real.log_le_log (lt_of_lt_of_le zero_lt_one hge1) hleK).trans (le_abs_self _)))
  have hQ_int : Integrable Q μ := by
    refine integrable_sum_range_cvx t fun k ↦ ?_
    have hsm : StronglyMeasurable[mΩ] (fun ω ↦ ‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2) :=
      (((hG_ad k).mono (ℱ.le (k + 1))).norm.pow 2).div (((hS_ad k).mono (ℱ.le k)).pow 2)
    refine Integrable.of_bound hsm.aestronglyMeasurable (D ^ 2 / η ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (sq_nonneg _) (sq_nonneg _)),
      div_le_iff₀ (sq_pos_of_pos (adaProxScale_pos _ h hγ η x₀ k))]
    exact norm_adaProxModelGradMap_sq_le hγ hη (hstep_bd ω k)
  have hsqrtQ_int : Integrable (fun ω ↦ Real.sqrt (Q ω)) μ := by
    refine ((integrable_const (1 : ℝ)).add hQ_int).mono'
      (Real.continuous_sqrt.comp_aestronglyMeasurable hQ_int.aestronglyMeasurable)
      (Filter.Eventually.of_forall fun ω ↦ ?_)
    have hQ_nn : 0 ≤ Q ω := sum_nonneg fun _ _ ↦ div_nonneg (sq_nonneg _) (sq_nonneg _)
    rw [Pi.add_apply, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
    have hsq := sq_nonneg (Real.sqrt (Q ω) - 1)
    rw [sub_sq, Real.sq_sqrt hQ_nn] at hsq; linarith
  let d' : ℕ → Ω → H := fun k ω ↦ μ[g k | ℱ k] ω - g k ω
  have hd'_L2 : ∀ k, MemLp (d' k) 2 μ := fun k ↦ ((hg_L2 k).condExp one_le_two).sub (hg_L2 k)
  have hd'_ae : ∀ k, d' k =ᵐ[μ] δ k := fun k ↦ by
    filter_upwards [hunbiased k] with ω hω
    change μ[g k | ℱ k] ω - g k ω = vF (x k ω) - g k ω
    rw [hω]
  have hδ_L2 : ∀ k, MemLp (δ k) 2 μ := fun k ↦ (hd'_L2 k).ae_eq (hd'_ae k)
  have hδ_var : ∀ k, ∫ ω, ‖δ k ω‖ ^ 2 ∂μ ≤ σ ^ 2 := fun k ↦ by
    have hrev : (fun ω ↦ ‖δ k ω‖ ^ 2) = fun ω ↦ ‖g k ω - vF (x k ω)‖ ^ 2 := by
      ext ω; simp [δ, norm_sub_rev]
    rw [hrev, ← integral_condExp (ℱ.le k)]
    calc ∫ ω, μ[fun ω' ↦ ‖g k ω' - vF (x k ω')‖ ^ 2 | ℱ k] ω ∂μ
        ≤ ∫ _ω, σ ^ 2 ∂μ := integral_mono_ae integrable_condExp (integrable_const _) (hvar k)
      _ = σ ^ 2 := by simp
  have hd'_md : IsMartingaleDifference d' ℱ μ := by
    rw [isMartingaleDifference_iff]
    refine ⟨fun k ↦ (stronglyMeasurable_condExp.mono (ℱ.mono (Nat.le_succ k))).sub (hg_meas k),
      fun k ↦ (hd'_L2 k).integrable one_le_two, fun k ↦ ?_⟩
    have hint_c : Integrable (μ[g k | ℱ k]) μ :=
      ((hg_L2 k).condExp one_le_two).integrable one_le_two
    have hce_idem : μ[μ[g k | ℱ k] | ℱ k] = μ[g k | ℱ k] :=
      condExp_of_stronglyMeasurable (ℱ.le k) stronglyMeasurable_condExp hint_c
    filter_upwards [condExp_sub hint_c ((hg_L2 k).integrable one_le_two) (ℱ k)] with ω hω
    change μ[μ[g k | ℱ k] - g k | ℱ k] ω = 0
    rw [hω, Pi.sub_apply, hce_idem, sub_self]
  have hip_int : ∀ k, Integrable (fun ω ↦ ⟪δ k ω, x (k + 1) ω - x k ω⟫) μ := fun k ↦
    integrable_inner_of_memLp_two (hδ_L2 k)
      (MemLp.of_bound (((hx_ad (k + 1)).mono (ℱ.le (k + 1))).sub
        ((hx_ad k).mono (ℱ.le k))).aestronglyMeasurable D
        (Filter.Eventually.of_forall fun ω ↦ hstep_bd ω k))
  let Y : ℕ → Ω → ℝ := fun k ω ↦ ‖Gtilde k ω‖ / S k ω
  have hY_sm : ∀ k, StronglyMeasurable[mΩ] (Y k) := fun k ↦
    ((hG_ad k).mono (ℱ.le (k + 1))).norm.div ((hS_ad k).mono (ℱ.le k))
  have hY_bd : ∀ k ω, 0 ≤ Y k ω ∧ Y k ω ≤ D / η := fun k ω ↦ by
    refine ⟨div_nonneg (norm_nonneg _) (adaProxScale_pos _ h hγ η x₀ k).le, (le_div_iff₀' hη).2 ?_⟩
    have hnorm := norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k
    have h1 : η * Y k ω = (η / S k ω) * ‖Gtilde k ω‖ := by simp only [Y]; ring
    rw [h1, ← hnorm]; exact hstep_bd ω k
  have hY_L2 : ∀ k, MemLp (Y k) 2 μ := fun k ↦
    MemLp.of_bound (hY_sm k).aestronglyMeasurable (D / η) (Filter.Eventually.of_forall fun ω ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (hY_bd k ω).1]; exact (hY_bd k ω).2)
  have hYsq_int : ∀ k, Integrable (fun ω ↦ (Y k ω) ^ 2) μ := fun k ↦
    memLp_one_iff_integrable.mp (MemLp.of_bound ((hY_sm k).pow 2).aestronglyMeasurable ((D / η) ^ 2)
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        exact pow_le_pow_left₀ (hY_bd k ω).1 (hY_bd k ω).2 2))
  have hterm_le : ∀ k, ∫ ω, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ∂μ ≤
      σ * η * Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ) := fun k ↦ by
    have hX_L2 : MemLp (fun ω ↦ ‖δ k ω‖) 2 μ := (hδ_L2 k).norm
    have hXY_int : Integrable (fun ω ↦ η * (‖δ k ω‖ * Y k ω)) μ := by
      refine ((hX_L2.integrable one_le_two).const_mul (η * (D / η))).mono'
        ((hX_L2.aestronglyMeasurable.mul (hY_sm k).aestronglyMeasurable).const_mul η)
        (Filter.Eventually.of_forall fun ω ↦ ?_)
      rw [Real.norm_eq_abs, abs_of_nonneg
        (mul_nonneg hη.le (mul_nonneg (norm_nonneg _) (hY_bd k ω).1))]
      linarith [mul_le_mul_of_nonneg_left (hY_bd k ω).2 (mul_nonneg hη.le (norm_nonneg (δ k ω)))]
    have hpt : ∀ ω, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ≤ η * (‖δ k ω‖ * Y k ω) := fun ω ↦ by
      refine (real_inner_le_norm _ _).trans_eq ?_
      change ‖δ k ω‖ * ‖x (k + 1) ω - x k ω‖ = η * (‖δ k ω‖ * (‖Gtilde k ω‖ / S k ω))
      rw [norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k]; ring
    have hint1 := integral_mono (hip_int k) hXY_int hpt
    rw [integral_const_mul] at hint1
    have hcs_exp := integral_mul_le_sqrt_mul_sqrt
      (Filter.Eventually.of_forall fun ω ↦ norm_nonneg (δ k ω))
      (Filter.Eventually.of_forall fun ω ↦ (hY_bd k ω).1) hX_L2 (hY_L2 k)
    have hvar_sqrt : Real.sqrt (∫ ω, ‖δ k ω‖ ^ 2 ∂μ) ≤ σ :=
      (Real.sqrt_le_sqrt (hδ_var k)).trans_eq (Real.sqrt_sq hσ)
    have hprod_sqrt : Real.sqrt ((∫ ω, ‖δ k ω‖ ^ 2 ∂μ) * (∫ ω, (Y k ω) ^ 2 ∂μ)) ≤
        σ * Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ) := by
      rw [Real.sqrt_mul (integral_nonneg fun _ ↦ sq_nonneg _)]
      exact mul_le_mul_of_nonneg_right hvar_sqrt (Real.sqrt_nonneg _)
    linarith [mul_le_mul_of_nonneg_left (hcs_exp.trans hprod_sqrt) hη.le]
  have hsum_step : ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
      σ * η * Real.sqrt (t : ℝ) * Real.sqrt (∫ ω, Q ω ∂μ) := by
    rw [integral_sum_range_cvx t hip_int]
    calc ∑ k ∈ range t, ∫ ω, ⟪δ k ω, x (k + 1) ω - x k ω⟫ ∂μ
        ≤ σ * η * ∑ k ∈ range t, (1 : ℝ) * Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ) := by
          rw [mul_sum]; refine sum_le_sum fun k _ ↦ ?_; simpa only [one_mul] using hterm_le k
      _ ≤ σ * η * (Real.sqrt (∑ _k ∈ range t, (1 : ℝ) ^ 2) *
            Real.sqrt (∑ k ∈ range t, (Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) ^ 2)) :=
          mul_le_mul_of_nonneg_left
            (sum_mul_le_sqrt_mul_sqrt_cvx (fun _ ↦ 1) (fun k ↦ Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) t)
            (mul_nonneg hσ hη.le)
      _ = σ * η * Real.sqrt (t : ℝ) * Real.sqrt (∫ ω, Q ω ∂μ) := by
          have ht_eq : (∑ _k ∈ range t, (1 : ℝ) ^ 2) = (t : ℝ) := by simp
          have hY_eq : (∑ k ∈ range t, (Real.sqrt (∫ ω, (Y k ω) ^ 2 ∂μ)) ^ 2) =
              ∫ ω, Q ω ∂μ := by
            have hQ_eq : Q = fun ω ↦ ∑ k ∈ range t, (Y k ω) ^ 2 := by
              ext ω; simp only [Q, Y, div_pow]
            rw [hQ_eq, integral_sum_range_cvx t hYsq_int]
            exact sum_congr rfl fun _ _ ↦ Real.sq_sqrt (integral_nonneg fun _ ↦ sq_nonneg _)
          rw [ht_eq, hY_eq]; ring
  have hint_Q : ∫ ω, Q ω ∂μ ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ) := by
    have hpt_Q : ∀ ω, Q ω ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) := fun ω ↦
      adaProx_sum_div_scale_sq_le_cvx hγ hη (hstep_bd ω) t
    calc ∫ ω, Q ω ∂μ
        ≤ ∫ ω, 2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t ω / γ) ∂μ :=
          integral_mono hQ_int (hlog_int.const_mul _) hpt_Q
      _ = 2 * (1 + D ^ 2 / η ^ 2) * ∫ ω, Real.log (S t ω / γ) ∂μ := integral_const_mul _ _
      _ ≤ 2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ) :=
          mul_le_mul_of_nonneg_left (integral_log_le_log_integral
            (Filter.Eventually.of_forall fun ω ↦ (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t))
            (hS_int.div_const γ) hlog_int) (by positivity)
  have hη_sqrt : η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2)) = Real.sqrt (2 * (η ^ 2 + D ^ 2)) := by
    symm; rw [Real.sqrt_eq_iff_eq_sq (by positivity) (by positivity), mul_pow,
      Real.sq_sqrt (by positivity)]
    field_simp [hη.ne']
  refine ⟨hS_int, hS_int.div_const γ, hlog_int, hQ_int, hsqrtQ_int, hδ_L2, hδ_var,
    ⟨d', hd'_md, hd'_L2, hd'_ae⟩, integrable_sum_range_cvx t hip_int, ?_⟩
  calc ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ
      ≤ σ * η * Real.sqrt (t : ℝ) *
          Real.sqrt (2 * (1 + D ^ 2 / η ^ 2) * Real.log (∫ ω, S t ω / γ ∂μ)) :=
        hsum_step.trans (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hint_Q) (by positivity))
    _ = σ * ((η * Real.sqrt (2 * (1 + D ^ 2 / η ^ 2))) * Real.sqrt (t : ℝ)) *
            Real.sqrt (Real.log (∫ ω, S t ω / γ ∂μ)) := by rw [Real.sqrt_mul (by positivity)]; ring
    _ = σ * Real.sqrt (2 * (η ^ 2 + D ^ 2) * (t : ℝ)) *
          Real.sqrt (Real.log (∫ ω, S t ω / γ ∂μ)) := by
        rw [hη_sqrt, ← Real.sqrt_mul (by positivity)]

/-- Expected objective gap of the ergodic average `x̄_t` bounded by `t⁻¹ * 𝔼[rhs]` once the
zero-mean martingale-difference inner product `∑ ⟪δ_k, x_k - xStar⟫` is separated. -/
theorem adaProx_avg_gap_integral_le {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ) {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    (hf_cont : Continuous f) {vF : H → H} {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤})) {γ η D : ℝ} (hγ : 0 < γ)
    (hη : 0 < η) {x₀ xStar : H} {g : ℕ → Ω → H}
    (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k)) (hδ_L2 : ∀ k, MemLp
      (fun ω ↦ vF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω) 2 μ)
    (d' : ℕ → Ω → H) (hd'_md : IsMartingaleDifference d' ℱ μ) (hd'_L2 : ∀ k, MemLp (d' k) 2 μ)
    (hd'_ae : ∀ k, d' k =ᵐ[μ] fun ω ↦ vF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω)
    (hx_dist : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D)
    {rhs : Ω → ℝ} (hrhs_int : Integrable rhs μ) {t : ℕ} (ht : 1 ≤ t)
    (hsum_pt : ∀ ω, ∑ k ∈ range t,
      (compositeObj f h (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1)) - optVal f h) ≤
        rhs ω + ∑ k ∈ range t, ⟪vF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar⟫) :
    ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ t) - optVal f h) ∂μ ≤
      (t : ℝ)⁻¹ * ∫ ω, rhs ω ∂μ := by
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ vF (x k ω) - g k ω
  let xBar : Ω → H := fun ω ↦ adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ t
  obtain ⟨hx_ad, _, _⟩ := stronglyAdapted_adaProx_of_seq ℱ hg_meas hh hlsc hh_conv hγ hη x₀
  have hx_ip_props : ∀ k,
      Integrable (fun ω ↦ ⟪δ k ω, x k ω - xStar⟫) μ ∧ ∫ ω, ⟪δ k ω, x k ω - xStar⟫ ∂μ = 0 := by
    intro k
    have hxk_sm : StronglyMeasurable[ℱ k] (fun ω ↦ x k ω - xStar) :=
      (hx_ad k).sub stronglyMeasurable_const
    have hxk_L2 : MemLp (fun ω ↦ x k ω - xStar) 2 μ := MemLp.of_bound
      (hxk_sm.mono (ℱ.le k)).aestronglyMeasurable D
      (Filter.Eventually.of_forall fun ω ↦ hx_dist ω k)
    refine ⟨integrable_inner_of_memLp_two (hδ_L2 k) hxk_L2, ?_⟩
    have hae : (fun ω ↦ ⟪δ k ω, x k ω - xStar⟫) =ᵐ[μ] fun ω ↦ ⟪d' k ω, x k ω - xStar⟫ := by
      filter_upwards [hd'_ae k] with ω hω
      rw [hω]
    rw [integral_congr_ae hae]
    exact hd'_md.integral_inner_right_eq_zero hxk_sm (hd'_L2 k) hxk_L2
  have hfull_int : Integrable (fun ω ↦ rhs ω + ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫) μ :=
    hrhs_int.add (integrable_sum_range_cvx t fun k ↦ (hx_ip_props k).1)
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have havg_pt : ∀ ω, 0 ≤ compositeObj f h (xBar ω) - optVal f h ∧
      compositeObj f h (xBar ω) - optVal f h ≤
        (t : ℝ)⁻¹ * (rhs ω + ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫) := fun ω ↦ by
    have hjen := compositeObj_adaProxAvgIter_le (stepGrad := fun j _ ↦ g j ω)
      hh hlsc hf_conv hh_conv hγ hη (x₀ := x₀) ht
    have hconst : (t : ℝ)⁻¹ * ∑ _k ∈ range t, optVal f h = optVal f h := by
      rw [sum_const, card_range, nsmul_eq_mul, inv_mul_cancel_left₀ ht_pos.ne']
    have hsub_sum : ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) =
        (∑ k ∈ range t, compositeObj f h (x (k + 1) ω)) - ∑ _k ∈ range t, optVal f h := by
      simp only [sum_sub_distrib]
    have havg_sum : compositeObj f h (xBar ω) - optVal f h ≤
        (t : ℝ)⁻¹ * ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) := by
      rw [hsub_sum, mul_sub, hconst]; linarith [hjen.2]
    exact ⟨sub_optVal_nonneg hbdd hjen.1,
      havg_sum.trans (mul_le_mul_of_nonneg_left (hsum_pt ω) (inv_pos.2 ht_pos).le)⟩
  have hxBar_sm : StronglyMeasurable[mΩ] xBar := by
    rw [show xBar = (t : ℝ)⁻¹ • ∑ k ∈ range t, fun ω ↦ x (k + 1) ω by
      ext ω; simp [xBar, adaProxAvgIter_apply, Finset.sum_apply, x]]
    exact (Finset.stronglyMeasurable_sum (range t) fun k _ ↦
      (hx_ad (k + 1)).mono (ℱ.le (k + 1))).const_smul _
  have hgap_int : Integrable (fun ω ↦ compositeObj f h (xBar ω) - optVal f h) μ :=
    (hfull_int.const_mul (t : ℝ)⁻¹).mono'
      ((stronglyMeasurable_compositeObj_comp hf_cont hlsc hxBar_sm).sub
        stronglyMeasurable_const).aestronglyMeasurable
      (Filter.Eventually.of_forall fun ω ↦ by
        rw [Real.norm_eq_abs, abs_of_nonneg (havg_pt ω).1]; exact (havg_pt ω).2)
  have hint_mono := integral_mono hgap_int (hfull_int.const_mul (t : ℝ)⁻¹) fun ω ↦ (havg_pt ω).2
  rw [integral_const_mul,
    integral_add hrhs_int (integrable_sum_range_cvx t fun k ↦ (hx_ip_props k).1),
    integral_sum_range_cvx t fun k ↦ (hx_ip_props k).1,
    sum_eq_zero (fun k _ ↦ (hx_ip_props k).2), add_zero] at hint_mono
  exact hint_mono

end SharedHelpers

/-! ### Convex Composite One-Step Descent Lemmas -/

section ConvexDescent

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

private lemma compositeObj_proxGradStep_convex_common {f : H → ℝ} {h : H → EReal}
    (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {τ : ℝ≥0} (hτ : 0 < τ) (x g vf : H)
    (hvf : f x + ⟪vf, xStar - x⟫ ≤ f xStar) :
    let xNext := proxGradStep (fun _ ↦ g) h τ x
    let ηk := (τ : ℝ)
    let δ := vf - g
    compositeObj f h xNext - optVal f h ≤
      (1 / (2 * ηk)) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) -
        (1 / (2 * ηk)) * ‖xNext - x‖ ^ 2 +
        (f xNext - f x - ⟪vf, xNext - x⟫) +
        ⟪δ, x - xStar⟫ + ⟪δ, xNext - x⟫ := by
  intro xNext ηk δ
  have hxStar_top : h xStar ≠ ⊤ := ne_top_of_isMinOn_erealCompositeObj hh hmin
  have hopt : optVal f h = compositeObj f h xStar := optVal_eq_of_isMinOn_erealCompositeObj hh hmin
  have hηk_pos : 0 < ηk := NNReal.coe_pos.2 hτ
  have hmem := gradMapping_sub_mem_subdifferential (fun _ ↦ g) hh hlsc hh_conv hτ x
  have hsub := toReal_add_le_toReal_of_mem_subdifferential (innerₗ H) hmem hxStar_top
  rw [innerₗ_apply_apply, gradMapping_of_pos (fun _ ↦ g) h hτ x, inner_sub_right,
    real_inner_smul_right] at hsub
  have hip1 : ⟪xStar - xNext, x - xNext⟫ = -⟪x - xNext, xNext - xStar⟫ := by
    rw [show xStar - xNext = -(xNext - xStar) by abel, inner_neg_left, real_inner_comm]
  have hip2 : ⟪xStar - xNext, g⟫ = -⟪g, xNext - xStar⟫ := by
    rw [show xStar - xNext = -(xNext - xStar) by abel, inner_neg_left, real_inner_comm]
  change (h xNext).toReal + (ηk⁻¹ * ⟪xStar - xNext, x - xNext⟫ - ⟪xStar - xNext, g⟫) ≤
    (h xStar).toReal at hsub
  rw [hip1, hip2] at hsub
  have h3pt : 2 * ⟪x - xNext, xNext - xStar⟫ =
      ‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2 - ‖xNext - x‖ ^ 2 := by
    have hsplit : x - xStar = (x - xNext) + (xNext - xStar) := by abel
    rw [hsplit, norm_add_sq_real, norm_sub_rev xNext x]; ring
  have hquad : ηk⁻¹ * ⟪x - xNext, xNext - xStar⟫ =
      (1 / (2 * ηk)) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) -
        (1 / (2 * ηk)) * ‖xNext - x‖ ^ 2 := by
    calc ηk⁻¹ * ⟪x - xNext, xNext - xStar⟫
        = (1 / (2 * ηk)) * (2 * ⟪x - xNext, xNext - xStar⟫) := by field_simp [hηk_pos.ne']
      _ = (1 / (2 * ηk)) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) -
            (1 / (2 * ηk)) * ‖xNext - x‖ ^ 2 := by rw [h3pt]; ring
  have hdecomp : ⟪vf, x - xStar⟫ =
      ⟪vf, x - xNext⟫ + ⟪g, xNext - xStar⟫ + ⟪δ, x - xStar⟫ + ⟪δ, xNext - x⟫ := by
    have h1 : ⟪g, xNext - xStar⟫ + ⟪δ, xNext - xStar⟫ = ⟪vf, xNext - xStar⟫ := by
      rw [← inner_add_left, show g + δ = vf by simp [δ]]
    have h2 : ⟪δ, x - xStar⟫ + ⟪δ, xNext - x⟫ = ⟪δ, xNext - xStar⟫ := by
      rw [← inner_add_right]; congr 1; abel
    have h3 : ⟪vf, x - xNext⟫ + ⟪vf, xNext - xStar⟫ = ⟪vf, x - xStar⟫ := by
      rw [← inner_add_right]; congr 1; abel
    linarith
  have hneg_vf : -⟪vf, x - xNext⟫ = ⟪vf, xNext - x⟫ := by
    rw [show x - xNext = -(xNext - x) by abel, inner_neg_right, neg_neg]
  have hvf' : f x - f xStar ≤ ⟪vf, x - xStar⟫ := by
    have : ⟪vf, -(x - xStar)⟫ = -⟪vf, x - xStar⟫ := inner_neg_right vf (x - xStar)
    rw [neg_sub] at this
    linarith
  rw [hopt]; simp only [compositeObj_def]; linarith

/-- One-step convex composite descent inequality for a general proximal-gradient step
`proxGradStep (fun _ ↦ g) h τ x` when `f` is convex (with subgradient `v ∈ ∂f(x)`) and
`G`-Lipschitz continuous. -/
theorem compositeObj_proxGradStep_convex_lipschitz_descent {f : H → ℝ}
    {G : ℝ} (hG : 0 ≤ G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {τ : ℝ≥0} (hτ : 0 < τ) {x v : H}
    (hv : v ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x) (g : H) :
    let xNext := proxGradStep (fun _ ↦ g) h τ x
    let δ := v - g
    compositeObj f h xNext - optVal f h ≤
      (1 / (2 * (τ : ℝ))) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) -
        (1 / (2 * (τ : ℝ))) * ‖xNext - x‖ ^ 2 + 2 * G * ‖x - xNext‖ +
        ⟪δ, x - xStar⟫ + ⟪δ, xNext - x⟫ := by
  intro xNext δ
  have hvf : f x + ⟪v, xStar - x⟫ ≤ f xStar := by
    have h1 := (mem_subdifferential_coe_iff (innerₗ H) f).1 hv xStar
    rwa [innerₗ_apply_apply, real_inner_comm] at h1
  have hcomm := compositeObj_proxGradStep_convex_common hh hlsc hh_conv hmin hτ x g v hvf
  have hlip_up := lipschitz_convex_subgrad_upper hG hlip hv xNext
  rw [norm_sub_rev x xNext]; linarith

/-- One-step convex composite descent inequality for a general proximal-gradient step
`proxGradStep (fun _ ↦ g) h τ x` when `f` is convex and `L`-smooth. -/
theorem compositeObj_proxGradStep_convex_smooth_descent {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {τ : ℝ≥0} (hτ : 0 < τ) (x g : H) :
    let xNext := proxGradStep (fun _ ↦ g) h τ x
    let δ := gradF x - g
    compositeObj f h xNext - optVal f h ≤
      (1 / (2 * (τ : ℝ))) * (‖x - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) +
        (1 / 2) * (L - 1 / (τ : ℝ)) * ‖xNext - x‖ ^ 2 +
        ⟪δ, x - xStar⟫ + ⟪δ, xNext - x⟫ := by
  intro xNext δ
  have hvf : f x + ⟪gradF x, xStar - x⟫ ≤ f xStar :=
    hf_conv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt x) xStar
  have hcomm := compositeObj_proxGradStep_convex_common hh hlsc hh_conv hmin hτ x g (gradF x) hvf
  have hquad := hsmooth.apply_le_add_inner_add_div_norm_sq x xNext
  linarith [show (1 / 2 : ℝ) * (L - 1 / (τ : ℝ)) * ‖xNext - x‖ ^ 2 =
    L / 2 * ‖xNext - x‖ ^ 2 - (1 / (2 * (τ : ℝ))) * ‖xNext - x‖ ^ 2 by ring]

/-- One-step convex composite descent inequality for the adaptive proximal gradient method when
`f` is convex (with subgradient selection `subgradF`) and `G`-Lipschitz continuous. -/
theorem adaProx_convex_lipschitz_descent {f : H → ℝ}
    {G : ℝ} (hG : 0 ≤ G) (hlip : ∀ x y : H, |f y - f x| ≤ G * ‖y - x‖)
    {subgradF : H → H}
    (hsub : ∀ x : H, subgradF x ∈ subdifferential (innerₗ H) (fun y ↦ (f y : EReal)) x)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H)
    (stepGrad : ℕ → H → H) (k : ℕ) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let xNext := adaProxIter stepGrad h γ η x₀ (k + 1)
    let ηk := (adaProxStepSize stepGrad h γ η x₀ k : ℝ)
    let δk := subgradF xk - stepGrad k xk
    compositeObj f h xNext - optVal f h ≤
      (1 / (2 * ηk)) * (‖xk - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) -
        (1 / (2 * ηk)) * ‖xNext - xk‖ ^ 2 + 2 * G * ‖xk - xNext‖ +
        ⟪δk, xk - xStar⟫ + ⟪δk, xNext - xk⟫ := by
  intro xk xNext ηk δk
  simpa only [xNext, adaProxIter_succ] using
    compositeObj_proxGradStep_convex_lipschitz_descent hG hlip hh hlsc hh_conv hmin
      (adaProxStepSize_pos stepGrad h hγ hη x₀ k) (hsub xk) (stepGrad k xk)

/-- One-step convex composite descent inequality for the adaptive proximal gradient method when
`f` is convex and `L`-smooth. -/
theorem adaProx_convex_smooth_descent {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η : ℝ} (hγ : 0 < γ) (hη : 0 < η) (x₀ : H)
    (stepGrad : ℕ → H → H) (k : ℕ) :
    let xk := adaProxIter stepGrad h γ η x₀ k
    let xNext := adaProxIter stepGrad h γ η x₀ (k + 1)
    let ηk := (adaProxStepSize stepGrad h γ η x₀ k : ℝ)
    let δk := gradF xk - stepGrad k xk
    compositeObj f h xNext - optVal f h ≤
      (1 / (2 * ηk)) * (‖xk - xStar‖ ^ 2 - ‖xNext - xStar‖ ^ 2) +
        (1 / 2) * (L - 1 / ηk) * ‖xNext - xk‖ ^ 2 +
        ⟪δk, xk - xStar⟫ + ⟪δk, xNext - xk⟫ := by
  intro xk xNext ηk δk
  simpa only [xNext, adaProxIter_succ] using
    compositeObj_proxGradStep_convex_smooth_descent hf_conv hsmooth hh hlsc hh_conv hmin
      (adaProxStepSize_pos stepGrad h hγ hη x₀ k) xk (stepGrad k xk)

end ConvexDescent

end Papers.arxiv_2605_05944
