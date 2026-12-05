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

public import Papers.arxiv_2605_05944.ConvexDescent

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.MeasureTheory.Constructions.BorelSpace.Real
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.Tactic.Positivity

/-!
# Convex Smooth Convergence Analysis of Adaptive Proximal Gradient

This module formalizes the Section 4.2 convergence analysis of the adaptive proximal gradient method
of Wang and Yurtsever (`arXiv:2605.05944v1`) for convex `L`-smooth composite optimization
`F(x) = f(x) + h(x)` under bounded iterate distances in both stochastic and deterministic regimes
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2605_05944.cvxSmoothConst`,
  `Papers.arxiv_2605_05944.cvxSmoothConst_pos`: explicit problem-dependent constant and its
  positivity for the convex `L`-smooth convergence bounds.
* `Papers.arxiv_2605_05944.adaProx_stoch_convex_smooth_rate`: expected averaged-iterate
  `O((1 + log(1 + σ √t)) / t + σ log(1 + σ √t) / √t)` stochastic convergence rate.
* `Papers.arxiv_2605_05944.adaProx_det_convex_smooth_rate`: deterministic `O(1 / t)`
  convergence corollary without probability-space hypotheses.

## Source correspondence

Read against `main.tex` (`arXiv:2605.05944v1`):

* `\label{thm:stoch-convex-smooth}` (`main.tex:895-953`): `cvxSmoothConst`,
  `adaProx_stoch_convex_smooth_rate`.
* `\label{coro:stoch-convex-smooth}` (`main.tex:956-962`): `adaProx_det_convex_smooth_rate`.

## Formalization Notes

None in this module.
-/

public section

noncomputable section

open Filter Finset MeasureTheory Set Topology TauCeti
open scoped ENNReal NNReal RealInnerProductSpace

namespace Papers.arxiv_2605_05944

section ConvexSmooth

private lemma sqrt_add_le_add_sqrt_smooth {u v : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v) :
    Real.sqrt (u + v) ≤ Real.sqrt u + Real.sqrt v := by
  have hsq : (Real.sqrt (u + v)) ^ 2 ≤ (Real.sqrt u + Real.sqrt v) ^ 2 := by
    rw [Real.sq_sqrt (by linarith), add_sq, Real.sq_sqrt hu, Real.sq_sqrt hv]
    nlinarith [Real.sqrt_nonneg u, Real.sqrt_nonneg v]
  exact le_of_sq_le_sq hsq (by positivity)

/-- Closed-form constant governing the stochastic and deterministic convex `L`-smooth convergence
bounds, depending only on `(L, γ, η, D, Δ₀)`. -/
def cvxSmoothConst (L γ η D Δ₀ : ℝ) : ℝ :=
  let A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
  let B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
  let K := max (max A₀ B₀) 1
  let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η))
  let CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
  let R₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1)
  max (D ^ 2 / (2 * η) * CS + CL + R₀)
    (D ^ 2 / (2 * η) * CS + Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
      (2 * Real.sqrt (Real.log (CS / γ)) + 3))

theorem cvxSmoothConst_def (L γ η D Δ₀ : ℝ) :
    cvxSmoothConst L γ η D Δ₀ =
      let A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
      let B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
      let K := max (max A₀ B₀) 1
      let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η))
      let CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
      let R₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1)
      max (D ^ 2 / (2 * η) * CS + CL + R₀)
        (D ^ 2 / (2 * η) * CS + Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
          (2 * Real.sqrt (Real.log (CS / γ)) + 3)) := by rfl

/-- Positivity of `cvxSmoothConst L γ η D Δ₀` for `L > 0, γ > 0, η > 0, D > 0, Δ₀ ≥ 0`. -/
theorem cvxSmoothConst_pos {L γ η D Δ₀ : ℝ} (_hL : 0 < L) (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D)
    (hΔ₀ : 0 ≤ Δ₀) : 0 < cvxSmoothConst L γ η D Δ₀ := by
  rw [cvxSmoothConst_def]; dsimp only
  have hK1 : 1 ≤ max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
      (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1 := le_max_right _ _
  have hlogK : 0 ≤ Real.log (max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
      (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1) := Real.log_nonneg hK1
  have hCS_pos : 0 < γ * (max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
      (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1 *
        (1 + Real.exp 1 * Real.log (max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
          (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1)) +
        2 + Δ₀ / (γ * η)) := by positivity
  exact lt_of_lt_of_le (by positivity) (le_max_right _ _)

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
private lemma sum_smooth_excess_le {stepGrad : ℕ → H → H} {h : H → EReal}
    {L γ η D : ℝ} (hL : 0 < L) (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H}
    (hstep_bd : ∀ k,
      ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    (η ^ 2 / 2) * ∑ k ∈ range t,
        (L - 1 / (adaProxStepSize stepGrad h γ η x₀ k : ℝ)) *
          (‖adaProxModelGradMap stepGrad h γ η x₀ k‖ ^ 2 /
            (adaProxScale stepGrad h γ η x₀ k) ^ 2) ≤
      max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0 := by
  let S := adaProxScale stepGrad h γ η x₀
  let G := adaProxModelGradMap stepGrad h γ η x₀
  have hterm_eq : ∀ k, (η ^ 2 / 2) * ((L - 1 / (adaProxStepSize stepGrad h γ η x₀ k : ℝ)) *
      (‖G k‖ ^ 2 / (S k) ^ 2)) = (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) :=
    fun k ↦ by
      rw [coe_adaProxStepSize stepGrad h hγ hη.le x₀ k, one_div_div]
      ring
  have hsum_eq : (η ^ 2 / 2) * ∑ k ∈ range t,
      (L - 1 / (adaProxStepSize stepGrad h γ η x₀ k : ℝ)) * (‖G k‖ ^ 2 / (S k) ^ 2) =
      ∑ k ∈ range t, (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) := by
    rw [mul_sum]; exact sum_congr rfl fun k _ ↦ hterm_eq k
  rw [hsum_eq]
  cases t with
  | zero => simp
  | succ m =>
    by_cases hcase : L * η < γ
    · refine le_trans (sum_nonpos fun k _ ↦ ?_) (le_max_right _ _)
      have hgt : L < S k / η := by
        rw [lt_div_iff₀ hη]; linarith [le_adaProxScale stepGrad h hγ η x₀ k]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
        (div_nonneg (sq_nonneg _) (sq_nonneg _))
    · push Not at hcase
      let A := (range (m + 1)).filter (fun k ↦ S k / η ≤ L)
      have h0A : 0 ∈ A := by
        rw [mem_filter, Finset.mem_range]
        exact ⟨Nat.zero_lt_succ m, by
          rw [show S 0 = γ from adaProxScale_zero _ _ _ _ _, div_le_iff₀ hη]; linarith⟩
      let kStar := A.max' ⟨0, h0A⟩
      have hkStar_mem : kStar ∈ A := max'_mem A ⟨0, h0A⟩
      have hkStar_lt : kStar < m + 1 := Finset.mem_range.1 (mem_filter.1 hkStar_mem).1
      have hkStar_le : S kStar ≤ L * η := by
        linarith [(div_le_iff₀ hη).1 (mem_filter.1 hkStar_mem).2]
      have hsub_range : range (kStar + 1) ⊆ range (m + 1) :=
        range_mono (Nat.succ_le_of_lt hkStar_lt)
      have htail_nonpos : ∑ k ∈ range (m + 1) \ range (kStar + 1),
          (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) ≤ 0 := by
        refine sum_nonpos fun k hk ↦ ?_
        rw [Finset.mem_sdiff, Finset.mem_range, Finset.mem_range] at hk
        have hk_notA : k ∉ A := fun hkA ↦ (le_max' A k hkA).not_gt (by omega)
        have hSk_gt : L < S k / η := by
          by_contra hle; push Not at hle
          exact hk_notA (mem_filter.2 ⟨Finset.mem_range.2 hk.1, hle⟩)
        exact mul_nonpos_of_nonpos_of_nonneg
          (mul_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
          (div_nonneg (sq_nonneg _) (sq_nonneg _))
      have hsplit := (sum_sdiff hsub_range (f := fun k ↦
        (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2))).symm
      have hhead : ∑ k ∈ range (kStar + 1),
          (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) ≤
          (L * η ^ 2 / 2) * ∑ k ∈ range (kStar + 1), ‖G k‖ ^ 2 / (S k) ^ 2 := by
        rw [mul_sum]
        refine sum_le_sum fun k _ ↦ ?_
        have hSk : 0 ≤ S k / η := div_nonneg (adaProxScale_pos stepGrad h hγ η x₀ k).le hη.le
        calc (L - S k / η) * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2)
            ≤ L * (η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
                (div_nonneg (sq_nonneg _) (sq_nonneg _))
          _ = (L * η ^ 2 / 2) * (‖G k‖ ^ 2 / (S k) ^ 2) := by ring
      have hsum_log := adaProx_sum_div_scale_sq_le_cvx hγ hη hstep_bd kStar
      have hlast_term : ‖G kStar‖ ^ 2 / (S kStar) ^ 2 ≤ D ^ 2 / η ^ 2 :=
        (div_le_iff₀ (sq_pos_of_pos (adaProxScale_pos stepGrad h hγ η x₀ kStar))).2
          (norm_adaProxModelGradMap_sq_le hγ hη (hstep_bd kStar))
      have hlog_mono : Real.log (S kStar / γ) ≤ Real.log (L * η / γ) :=
        Real.log_le_log (div_pos (adaProxScale_pos stepGrad h hγ η x₀ kStar) hγ)
          (div_le_div_of_nonneg_right hkStar_le hγ.le)
      have hcoeff_pos : 0 < L * (η ^ 2 + D ^ 2) :=
        mul_pos hL (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD))
      rw [sum_range_succ (fun k ↦ ‖G k‖ ^ 2 / (S k) ^ 2) kStar, mul_add] at hhead
      have hpart1 : (L * η ^ 2 / 2) * ∑ k ∈ range kStar, ‖G k‖ ^ 2 / (S k) ^ 2 ≤
          L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) := by
        calc (L * η ^ 2 / 2) * ∑ k ∈ range kStar, ‖G k‖ ^ 2 / (S k) ^ 2
            ≤ (L * η ^ 2 / 2) * (2 * (1 + D ^ 2 / η ^ 2) * Real.log (S kStar / γ)) :=
              mul_le_mul_of_nonneg_left hsum_log (by positivity)
          _ = L * (η ^ 2 + D ^ 2) * Real.log (S kStar / γ) := by field_simp [hη.ne']
          _ ≤ L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) :=
              mul_le_mul_of_nonneg_left hlog_mono hcoeff_pos.le
      have hpart2 : (L * η ^ 2 / 2) * (‖G kStar‖ ^ 2 / (S kStar) ^ 2) ≤ L * D ^ 2 / 2 :=
        (mul_le_mul_of_nonneg_left hlast_term (by positivity)).trans_eq (by field_simp [hη.ne'])
      linarith [le_max_left (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0]

private lemma log_two_ge_half_smooth : (1 / 2 : ℝ) ≤ Real.log 2 := by
  have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 1 / 2)
  rw [Real.log_div one_ne_zero two_ne_zero, Real.log_one, zero_sub] at this; linarith

private lemma cvx_smooth_r_bound {rad C R Clog : ℝ} (hrad : 0 ≤ rad) (hC : 0 ≤ C) (hR : 0 ≤ R)
    (hClog_le : Clog ≤ C + Real.log (1 + R) + 1) :
    rad * R * Clog ≤
      (rad * (C + 1)) * (1 + Real.log (1 + R)) + rad * (2 * C + 3) * (R * Real.log (1 + R)) := by
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hmul := mul_le_mul_of_nonneg_left hClog_le (mul_nonneg hrad hR)
  have hR_log : R * (C + Real.log (1 + R) + 1) ≤
      (C + 1) * (1 + Real.log (1 + R)) + (2 * C + 3) * (R * Real.log (1 + R)) := by
    by_cases hR1 : R ≤ 1
    · nlinarith [mul_nonneg hC (mul_nonneg hR hlogR_nn), mul_nonneg hR hlogR_nn]
    · push Not at hR1
      have h1_le_2log : 1 ≤ 2 * Real.log (1 + R) := by
        linarith [log_two_ge_half_smooth,
          Real.log_le_log (by norm_num) (by linarith : (2 : ℝ) ≤ 1 + R)]
      have hR_c : R * (C + 1) ≤ (2 * C + 2) * (R * Real.log (1 + R)) := by
        have := mul_le_mul_of_nonneg_left h1_le_2log (mul_nonneg hR (add_nonneg hC zero_le_one))
        linarith
      nlinarith [mul_nonneg hC hlogR_nn]
  have hmul2 := mul_le_mul_of_nonneg_left hR_log hrad
  linarith [show rad * R * (C + Real.log (1 + R) + 1) =
      rad * (R * (C + Real.log (1 + R) + 1)) by ring,
    show rad * ((C + 1) * (1 + Real.log (1 + R)) + (2 * C + 3) * (R * Real.log (1 + R))) =
      rad * (C + 1) * (1 + Real.log (1 + R)) + rad * (2 * C + 3) * (R * Real.log (1 + R)) by
      ring]

private lemma div_sqrt_nat_eq_inv_sqrt {t : ℕ} (ht : 0 < (t : ℝ)) :
    Real.sqrt (t : ℝ) / (t : ℝ) = (Real.sqrt (t : ℝ))⁻¹ := by
  have hst : 0 < Real.sqrt (t : ℝ) := Real.sqrt_pos.2 ht
  have hsq : Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ) = (t : ℝ) := Real.mul_self_sqrt ht.le
  calc Real.sqrt (t : ℝ) / (t : ℝ)
      = Real.sqrt (t : ℝ) / (Real.sqrt (t : ℝ) * Real.sqrt (t : ℝ)) := by rw [hsq]
    _ = (Real.sqrt (t : ℝ))⁻¹ := by field_simp [hst.ne']

private lemma smooth_scale_pt_bound {f : H → ℝ} {L : ℝ} {gradF : H → H}
    (hsmooth : HasLipschitzGrad L f gradF) {h : H → EReal} (hh : IsProper h)
    (hlsc : LowerSemicontinuous h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤})) {γ η D : ℝ} (hγ : 0 < γ)
    (hη : 0 < η) {x₀ : H} (hx₀ : h x₀ ≠ ⊤) (stepGrad : ℕ → H → H)
    (hstep_bd : ∀ k,
      ‖adaProxIter stepGrad h γ η x₀ (k + 1) - adaProxIter stepGrad h γ η x₀ k‖ ≤ D)
    (t : ℕ) :
    let x := adaProxIter stepGrad h γ η x₀
    let S := adaProxScale stepGrad h γ η x₀
    let Δ₀ := compositeObj f h x₀ - optVal f h
    S t / γ ≤
      (1 + Δ₀ / (2 * γ * η)) + (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t / γ) +
        (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪gradF (x k) - stepGrad k (x k), x (k + 1) - x k⟫ := by
  intro x S Δ₀
  let Gtilde := adaProxModelGradMap stepGrad h γ η x₀
  let δ : ℕ → H := fun k ↦ gradF (x k) - stepGrad k (x k)
  have hstep_k : ∀ k, η * (‖Gtilde k‖ ^ 2 / S k) ≤
      (compositeObj f h (x k) - compositeObj f h (x (k + 1))) +
        (L * η ^ 2 / 2) * (‖Gtilde k‖ ^ 2 / (S k) ^ 2) + ⟪δ k, x (k + 1) - x k⟫ := fun k ↦ by
    have hf_sm := hsmooth.apply_le_add_inner_add_div_norm_sq (x k) (x (k + 1))
    have hpr := adaProx_step_prox_ip_le hh hlsc hh_conv hγ hη hx₀ stepGrad k
    have hnorm := norm_adaProxIter_succ_sub stepGrad h hγ hη x₀ k
    have hip_split : ⟪gradF (x k), x (k + 1) - x k⟫ - ⟪stepGrad k (x k), x (k + 1) - x k⟫ =
        ⟪δ k, x (k + 1) - x k⟫ := (inner_sub_left _ _ _).symm
    have hL_eq : L / 2 * ‖x (k + 1) - x k‖ ^ 2 =
        (L * η ^ 2 / 2) * (‖Gtilde k‖ ^ 2 / (S k) ^ 2) := by rw [hnorm]; ring
    simp only [compositeObj_def]; linarith
  have htel : ∑ k ∈ range t, (compositeObj f h (x k) - compositeObj f h (x (k + 1))) ≤ Δ₀ := by
    have h1 := sum_range_sub' (fun k ↦ compositeObj f h (x k)) t
    have hx0 : x 0 = x₀ := adaProxIter_zero _ _ _ _ _
    have hxt_ge := optVal_le_compositeObj hbdd
      (apply_adaProxIter_ne_top (stepGrad := stepGrad) hh hlsc hh_conv hγ hη hx₀ t)
    rw [h1, hx0]
    exact sub_le_sub_left hxt_ge _
  have hsqrt_low : 2 * η * (S t - γ) ≤ η * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / S k := by
    linarith [mul_le_mul_of_nonneg_left (adaProx_sum_div_scale_lower_cvx hγ hη hstep_bd t) hη.le]
  have hlog_up : (L * η ^ 2 / 2) * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / (S k) ^ 2 ≤
      L * (η ^ 2 + D ^ 2) * Real.log (S t / γ) := by
    calc (L * η ^ 2 / 2) * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / (S k) ^ 2
        ≤ (L * η ^ 2 / 2) * (2 * (1 + D ^ 2 / η ^ 2) * Real.log (S t / γ)) :=
          mul_le_mul_of_nonneg_left (adaProx_sum_div_scale_sq_le_cvx hγ hη hstep_bd t)
            (by positivity [hsmooth.nonneg])
      _ = L * (η ^ 2 + D ^ 2) * Real.log (S t / γ) := by field_simp [hη.ne']
  have hsum_all : η * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / S k ≤
      Δ₀ + L * (η ^ 2 + D ^ 2) * Real.log (S t / γ) + ∑ k ∈ range t, ⟪δ k, x (k + 1) - x k⟫ := by
    have h1 : η * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / S k ≤
        ∑ k ∈ range t, (compositeObj f h (x k) - compositeObj f h (x (k + 1))) +
          (L * η ^ 2 / 2) * ∑ k ∈ range t, ‖Gtilde k‖ ^ 2 / (S k) ^ 2 +
          ∑ k ∈ range t, ⟪δ k, x (k + 1) - x k⟫ := by
      rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ ↦ hstep_k k
    linarith
  have hdiv := div_le_div_of_nonneg_right (hsqrt_low.trans hsum_all) (by positivity : 0 ≤ 2 * γ * η)
  have hlhs : 2 * η * (S t - γ) / (2 * γ * η) = S t / γ - 1 := by field_simp [hγ.ne', hη.ne']
  have hrhs : (Δ₀ + L * (η ^ 2 + D ^ 2) * Real.log (S t / γ) +
      ∑ k ∈ range t, ⟪δ k, x (k + 1) - x k⟫) / (2 * γ * η) =
      Δ₀ / (2 * γ * η) + (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S t / γ) +
        (1 / (2 * γ * η)) * ∑ k ∈ range t, ⟪δ k, x (k + 1) - x k⟫ := by
    field_simp [hγ.ne', hη.ne']
  linarith

private lemma smooth_scale_integral_le {Ω : Type*} {mΩ : MeasurableSpace Ω}
    {μ : Measure Ω} [IsProbabilityMeasure μ] {f : H → ℝ} {L : ℝ} (hL : 0 < L)
    {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hbdd : BddBelow (compositeObj f h '' {x : H | h x ≠ ⊤})) {γ η D σ : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) (hσ : 0 ≤ σ) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    {g : ℕ → Ω → H} (hstep_bd : ∀ ω k,
      ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    {t : ℕ}
    (hSdiv_int : Integrable (fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ) μ)
    (hSlog_int :
      Integrable (fun ω ↦ Real.log (adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ)) μ)
    (hip_int : Integrable (fun ω ↦ ∑ k ∈ range t,
      ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫) μ)
    (hip_bd : ∫ ω, (∑ k ∈ range t,
      ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
          adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫) ∂μ ≤
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (σ * Real.sqrt (t : ℝ)) *
        Real.sqrt (Real.log (∫ ω, adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t / γ ∂μ))) :
    let Δ₀ := compositeObj f h x₀ - optVal f h
    let A₀ := L * (η ^ 2 + D ^ 2) / (γ * η)
    let B₀ := Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η)
    let K := max (max A₀ B₀) 1
    let CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η))
    let R := σ * Real.sqrt (t : ℝ)
    ∫ ω, adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t ∂μ ≤ CS * (1 + (1 + R) * Real.log (1 + R)) := by
  intro Δ₀ A₀ B₀ K CS R
  let S : Ω → ℝ := fun ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ t
  set E := ∫ ω, S ω / γ ∂μ
  have hE_ge1 : 1 ≤ E := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ E := integral_mono (integrable_const _) hSdiv_int fun ω ↦
          (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)
  have hE_pos : 0 < E := lt_of_lt_of_le zero_lt_one hE_ge1
  let f1 : Ω → ℝ := fun _ ↦ 1 + Δ₀ / (2 * γ * η)
  let f2 : Ω → ℝ := fun ω ↦ (L * (η ^ 2 + D ^ 2) / (2 * γ * η)) * Real.log (S ω / γ)
  let f3 : Ω → ℝ := fun ω ↦ (1 / (2 * γ * η)) * ∑ k ∈ range t,
    ⟪gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k) - g k ω,
      adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k⟫
  have hf1 : Integrable f1 μ := integrable_const _
  have hf2 : Integrable f2 μ := hSlog_int.const_mul _
  have hf3 : Integrable f3 μ := hip_int.const_mul _
  have h1 : E ≤ ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ :=
    integral_mono hSdiv_int ((hf1.add hf2).add hf3) fun ω ↦
      smooth_scale_pt_bound hsmooth hh hlsc hh_conv hbdd hγ hη hx₀ (fun j _ ↦ g j ω)
        (hstep_bd ω) t
  have hadd1 : ∫ ω, ((f1 ω + f2 ω) + f3 ω) ∂μ = ∫ ω, (f1 ω + f2 ω) ∂μ + ∫ ω, f3 ω ∂μ :=
    integral_add (hf1.add hf2) hf3
  have hadd2 : ∫ ω, (f1 ω + f2 ω) ∂μ = ∫ ω, f1 ω ∂μ + ∫ ω, f2 ω ∂μ := integral_add hf1 hf2
  rw [hadd1, hadd2] at h1
  simp only [f1, f2, f3, integral_const, probReal_univ, one_smul, integral_const_mul] at h1
  have hjensen := integral_log_le_log_integral
    (Filter.Eventually.of_forall fun ω ↦ (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t))
    hSdiv_int hSlog_int
  have hA_half : L * (η ^ 2 + D ^ 2) / (2 * γ * η) = A₀ / 2 := by simp only [A₀]; ring
  have hB_eq : (1 / (2 * γ * η)) * (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * R * Real.sqrt (Real.log E)) =
      B₀ * R * Real.sqrt (Real.log E) := by simp only [B₀]; ring
  have hint_E : E ≤ (1 + Δ₀ / (2 * γ * η)) + A₀ / 2 * Real.log E +
      B₀ * R * Real.sqrt (Real.log E) := by
    have hm1 := mul_le_mul_of_nonneg_left hjensen
      (by positivity : 0 ≤ L * (η ^ 2 + D ^ 2) / (2 * γ * η))
    have hm2 := mul_le_mul_of_nonneg_left hip_bd (by positivity : 0 ≤ 1 / (2 * γ * η))
    have hA_eq : L * (η ^ 2 + D ^ 2) / (2 * γ * η) * Real.log E = A₀ / 2 * Real.log E := by
      rw [hA_half]
    linarith only [h1, hm1, hm2, hA_eq, hB_eq]
  have hsqrt_amgm : Real.sqrt (Real.log E) ≤ (1 + Real.log E) / 2 := by
    have hsq := sq_nonneg (Real.sqrt (Real.log E) - 1)
    rw [sub_sq, Real.sq_sqrt (Real.log_nonneg hE_ge1)] at hsq; linarith
  have hR_nn : 0 ≤ R := mul_nonneg hσ (Real.sqrt_nonneg _)
  set a := (A₀ + B₀ * R) / 2
  set b_const := 1 + Δ₀ / (2 * γ * η) + B₀ * R / 2
  have hA₀_pos : 0 < A₀ :=
    div_pos (mul_pos hL (add_pos (sq_pos_of_pos hη) (sq_pos_of_pos hD))) (mul_pos hγ hη)
  have ha_pos : 0 < a := by positivity
  have hE_log_in : E ≤ a * Real.log E + b_const := by
    have hmul := mul_le_mul_of_nonneg_left hsqrt_amgm (mul_nonneg (by positivity : 0 ≤ B₀) hR_nn)
    simp only [a, b_const]; linarith
  have hsolved := lemma_log ha_pos hE_pos hE_log_in
  rw [show 2 * a = A₀ + B₀ * R by simp only [a]; ring] at hsolved
  have hcancel : 2 * b_const - (A₀ + B₀ * R) = 2 + Δ₀ / (γ * η) - A₀ := by
    simp only [b_const]; field_simp [hγ.ne', hη.ne']; ring
  have haff := affine_mul_log_le_const_mul hA₀_pos (by positivity : 0 ≤ B₀) hR_nn
  have h1_le_rate : 1 ≤ 1 + (1 + R) * Real.log (1 + R) := by
    nlinarith [Real.log_nonneg (by linarith : 1 ≤ 1 + R)]
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_optVal_nonneg hbdd hx₀
  have hE_final : E ≤ (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) *
      (1 + (1 + R) * Real.log (1 + R)) := by
    have h2_le := le_mul_of_one_le_right
      (by positivity : 0 ≤ (2 : ℝ) + Δ₀ / (γ * η)) h1_le_rate
    have hsubA : -(A₀ : ℝ) ≤ 0 := neg_nonpos.2 hA₀_pos.le
    have hmul_rhs : (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η)) *
        (1 + (1 + R) * Real.log (1 + R)) =
        K * (1 + Real.exp 1 * Real.log K) * (1 + (1 + R) * Real.log (1 + R)) +
          (2 + Δ₀ / (γ * η)) * (1 + (1 + R) * Real.log (1 + R)) := by ring
    linarith only [hsolved, hcancel, haff, h2_le, hsubA, hmul_rhs]
  have hE_eq : E = (∫ ω, S ω ∂μ) / γ := integral_div γ S
  rw [hE_eq, div_le_iff₀ hγ] at hE_final
  exact hE_final.trans_eq (by simp only [CS]; ring)

private lemma smooth_sqrt_log_E_le {γ CS E R intS : ℝ} (hγ : 0 < γ) (hCS_pos : 0 < CS)
    (hCS_ge : γ ≤ CS) (hE_pos : 0 < E) (hR_nn : 0 ≤ R) (hES_eq : E = intS / γ)
    (hS_scale : intS ≤ CS * (1 + (1 + R) * Real.log (1 + R))) :
    Real.sqrt (Real.log E) ≤ Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1 := by
  have hrat_pos : 0 < CS / γ := div_pos hCS_pos hγ
  have h1_le_rate : 1 + (1 + R) * Real.log (1 + R) ≤ (1 + R) ^ 2 := by
    have := Real.log_le_sub_one_of_pos (by linarith : 0 < 1 + R); nlinarith
  have hE_le' : E ≤ (CS / γ) * (1 + R) ^ 2 := by
    rw [hES_eq, div_le_iff₀ hγ]
    exact (hS_scale.trans (mul_le_mul_of_nonneg_left h1_le_rate hCS_pos.le)).trans_eq
      (by field_simp [hγ.ne'])
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have h1R_pos : 0 < 1 + R := by linarith
  have hlog_le : Real.log E ≤ Real.log (CS / γ) + 2 * Real.log (1 + R) := by
    calc Real.log E
        ≤ Real.log ((CS / γ) * (1 + R) ^ 2) := Real.log_le_log hE_pos hE_le'
      _ = Real.log (CS / γ) + 2 * Real.log (1 + R) := by
          rw [Real.log_mul hrat_pos.ne' (pow_ne_zero 2 h1R_pos.ne'), Real.log_pow]; ring
  have hsq1 : Real.sqrt (2 * Real.log (1 + R)) ≤ Real.log (1 + R) + 1 := by
    refine le_of_sq_le_sq ?_ (by linarith)
    rw [Real.sq_sqrt (mul_nonneg two_pos.le hlogR_nn)]
    nlinarith [sq_nonneg (Real.log (1 + R) - 1)]
  calc Real.sqrt (Real.log E)
      ≤ Real.sqrt (Real.log (CS / γ) + 2 * Real.log (1 + R)) := Real.sqrt_le_sqrt hlog_le
    _ ≤ Real.sqrt (Real.log (CS / γ)) + Real.sqrt (2 * Real.log (1 + R)) :=
        sqrt_add_le_add_sqrt_smooth (Real.log_nonneg ((one_le_div hγ).2 hCS_ge))
          (mul_nonneg two_pos.le hlogR_nn)
    _ ≤ Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1 := by linarith

private lemma smooth_rhs_integral_le {L γ η D Δ₀ CS CL E R intS intHip : ℝ}
    (hγ : 0 < γ) (hη : 0 < η) (hR_nn : 0 ≤ R) (hCL_nn : 0 ≤ CL) (hCS_ge : γ ≤ CS)
    (hS_scale : intS ≤ CS * (1 + (1 + R) * Real.log (1 + R)))
    (hip_bd : intHip ≤ Real.sqrt (2 * (η ^ 2 + D ^ 2)) * R * Real.sqrt (Real.log E))
    (hlog_E_le : Real.sqrt (Real.log E) ≤
      Real.sqrt (Real.log (CS / γ)) + Real.log (1 + R) + 1)
    (hM1 : D ^ 2 / (2 * η) * CS + CL +
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1) ≤
      cvxSmoothConst L γ η D Δ₀)
    (hM2 : D ^ 2 / (2 * η) * CS +
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (2 * Real.sqrt (Real.log (CS / γ)) + 3) ≤
      cvxSmoothConst L γ η D Δ₀) :
    (D ^ 2 / (2 * η)) * intS + CL + intHip ≤
      cvxSmoothConst L γ η D Δ₀ * ((1 + Real.log (1 + R)) + R * Real.log (1 + R)) := by
  have hlogR_nn : 0 ≤ Real.log (1 + R) := Real.log_nonneg (by linarith)
  have hterm1 : (D ^ 2 / (2 * η)) * intS + CL ≤
      (D ^ 2 / (2 * η) * CS + CL) * (1 + Real.log (1 + R)) +
        (D ^ 2 / (2 * η) * CS) * (R * Real.log (1 + R)) := by
    have hS1 := mul_le_mul_of_nonneg_left hS_scale (by positivity : 0 ≤ D ^ 2 / (2 * η))
    have hCL_pos := mul_nonneg hCL_nn hlogR_nn
    have hid1 : D ^ 2 / (2 * η) * (CS * (1 + (1 + R) * Real.log (1 + R))) =
        (D ^ 2 / (2 * η) * CS) * (1 + Real.log (1 + R)) +
          (D ^ 2 / (2 * η) * CS) * (R * Real.log (1 + R)) := by ring
    have hid2 : (D ^ 2 / (2 * η) * CS + CL) * (1 + Real.log (1 + R)) =
        (D ^ 2 / (2 * η) * CS) * (1 + Real.log (1 + R)) + CL + CL * Real.log (1 + R) := by ring
    linarith only [hS1, hCL_pos, hid1, hid2]
  have hterm2 : intHip ≤
      (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1)) *
          (1 + Real.log (1 + R)) +
        Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (2 * Real.sqrt (Real.log (CS / γ)) + 3) *
          (R * Real.log (1 + R)) := by
    have hC_nn : 0 ≤ Real.sqrt (Real.log (CS / γ)) := Real.sqrt_nonneg _
    exact hip_bd.trans (cvx_smooth_r_bound (Real.sqrt_nonneg (2 * (η ^ 2 + D ^ 2)))
      hC_nn hR_nn hlog_E_le)
  have h1 := mul_le_mul_of_nonneg_right hM1 (by positivity : 0 ≤ 1 + Real.log (1 + R))
  have h2 := mul_le_mul_of_nonneg_right hM2 (mul_nonneg hR_nn hlogR_nn)
  have hCS_pos : 0 < CS := lt_of_lt_of_le hγ hCS_ge
  have hM1_eq : (D ^ 2 / (2 * η) * CS + CL +
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1)) *
        (1 + Real.log (1 + R)) =
      (D ^ 2 / (2 * η) * CS + CL) * (1 + Real.log (1 + R)) +
        (Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1)) *
          (1 + Real.log (1 + R)) := by ring
  have hM2_eq : (D ^ 2 / (2 * η) * CS + Real.sqrt (2 * (η ^ 2 + D ^ 2)) *
        (2 * Real.sqrt (Real.log (CS / γ)) + 3)) * (R * Real.log (1 + R)) =
      (D ^ 2 / (2 * η) * CS) * (R * Real.log (1 + R)) +
        Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (2 * Real.sqrt (Real.log (CS / γ)) + 3) *
          (R * Real.log (1 + R)) := by ring
  have hC_add := mul_add (cvxSmoothConst L γ η D Δ₀) (1 + Real.log (1 + R)) (R * Real.log (1 + R))
  linarith only [hterm1, hterm2, h1, h2, hM1_eq, hM2_eq, hC_add]

/-- Expected convergence rate of the averaged iterate `x̄_t` for convex `L`-smooth `f` valid for
all `t ≥ 1`. -/
theorem adaProx_stoch_convex_smooth_rate {Ω : Type*} [mΩ : MeasurableSpace Ω]
    {μ : Measure Ω} [IsProbabilityMeasure μ] (ℱ : Filtration ℕ mΩ)
    {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {g : ℕ → Ω → H} (hg_meas : ∀ k, StronglyMeasurable[ℱ (k + 1)] (g k))
    (hg_L2 : ∀ k, MemLp (g k) 2 μ)
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hunbiased : ∀ k, μ[g k | ℱ k] =ᵐ[μ]
      fun ω ↦ gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k))
    {σ : ℝ} (hσ : 0 ≤ σ)
    (hvar : ∀ k, μ[fun ω ↦ ‖g k ω -
      gradF (adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k)‖ ^ 2 | ℱ k] ≤ᵐ[μ] fun _ ↦ σ ^ 2)
    (hstep_bd : ∀ ω k,
      ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ (k + 1) -
        adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ ω k, ‖adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    ∫ ω, (compositeObj f h (adaProxAvgIter (fun j _ ↦ g j ω) h γ η x₀ t) - optVal f h) ∂μ ≤
      cvxSmoothConst L γ η D (compositeObj f h x₀ - optVal f h) *
        ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) / (t : ℝ) +
          σ * Real.log (1 + σ * Real.sqrt (t : ℝ)) / Real.sqrt (t : ℝ)) := by
  have hbdd := bddBelow_of_isMinOn_erealCompositeObj hh hmin
  let x : ℕ → Ω → H := fun k ω ↦ adaProxIter (fun j _ ↦ g j ω) h γ η x₀ k
  let S : ℕ → Ω → ℝ := fun k ω ↦ adaProxScale (fun j _ ↦ g j ω) h γ η x₀ k
  let Gtilde : ℕ → Ω → H := fun k ω ↦ adaProxModelGradMap (fun j _ ↦ g j ω) h γ η x₀ k
  let δ : ℕ → Ω → H := fun k ω ↦ gradF (x k ω) - g k ω
  set Δ₀ := compositeObj f h x₀ - optVal f h
  set K := max (max (L * (η ^ 2 + D ^ 2) / (γ * η))
    (Real.sqrt (2 * (η ^ 2 + D ^ 2)) / (2 * γ * η))) 1
  set CS := γ * (K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η))
  set CL := max (L * (η ^ 2 + D ^ 2) * Real.log (L * η / γ) + L * D ^ 2 / 2) 0
  set R := σ * Real.sqrt (t : ℝ)
  have hR_nn : 0 ≤ R := mul_nonneg hσ (Real.sqrt_nonneg _)
  have hK_ge1 : 1 ≤ K := le_max_right _ _
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_optVal_nonneg hbdd hx₀
  have hCS_pos : 0 < CS := by have := Real.log_nonneg hK_ge1; positivity
  have hCS_ge : γ ≤ CS := by
    have hlogK : 0 ≤ Real.log K := Real.log_nonneg hK_ge1
    have h1_le : 1 ≤ K * (1 + Real.exp 1 * Real.log K) + 2 + Δ₀ / (γ * η) := by
      nlinarith [mul_nonneg (Real.exp_pos 1).le hlogK, div_nonneg hΔ₀_nn (mul_pos hγ hη).le]
    exact le_mul_of_one_le_right hγ.le h1_le
  obtain ⟨hSt_int, hSdiv_int, hSlog_int, _, _, hδ_L2, _,
      ⟨d', hd'_md, hd'_L2, hd'_ae⟩, hip_int, hip_bd⟩ :=
    adaProx_stoch_setup_cvx ℱ hh hlsc hh_conv hγ hη hD x₀ hg_meas hg_L2 hunbiased hσ hvar
      hstep_bd t
  set E := ∫ ω, S t ω / γ ∂μ
  have hE_ge1 : 1 ≤ E := by
    calc (1 : ℝ) = ∫ _ω, (1 : ℝ) ∂μ := by simp
      _ ≤ E := integral_mono (integrable_const _) hSdiv_int fun ω ↦
          (one_le_div hγ).2 (le_adaProxScale _ h hγ η x₀ t)
  have hip_bd' : ∫ ω, (∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫) ∂μ ≤
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * R * Real.sqrt (Real.log E) := by
    refine hip_bd.trans_eq ?_
    simp only [R, E, S]; rw [Real.sqrt_mul (by positivity)]; ring
  have hS_scale : ∫ ω, S t ω ∂μ ≤ CS * (1 + (1 + R) * Real.log (1 + R)) :=
    smooth_scale_integral_le hL hsmooth hh hlsc hh_conv hbdd hγ hη hD hσ hx₀ hstep_bd
      hSdiv_int hSlog_int hip_int hip_bd'
  let rhs : Ω → ℝ := fun ω ↦
    (D ^ 2 / (2 * η)) * S t ω + CL + ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫
  have hrhs_int : Integrable rhs μ :=
    ((hSt_int.const_mul _).add (integrable_const CL)).add hip_int
  have hsum_pt : ∀ ω, ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) ≤
      rhs ω + ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫ := fun ω ↦ by
    have hstep_k : ∀ k, compositeObj f h (x (k + 1) ω) - optVal f h ≤
        (1 / (2 * (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ))) *
          (‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2) +
          (η ^ 2 / 2) * ((L - 1 / (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ)) *
            (‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2)) +
          ⟪δ k ω, x k ω - xStar⟫ + ⟪δ k ω, x (k + 1) ω - x k ω⟫ := fun k ↦ by
      have hd := adaProx_convex_smooth_descent hf_conv hsmooth hh hlsc hh_conv hmin hγ hη
        x₀ (fun j _ ↦ g j ω) k
      have hnorm := norm_adaProxIter_succ_sub (fun j _ ↦ g j ω) h hγ hη x₀ k
      have halg : (1 / 2 : ℝ) * (L - 1 / (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ)) *
          ‖x (k + 1) ω - x k ω‖ ^ 2 = (η ^ 2 / 2) * ((L - 1 / (adaProxStepSize
            (fun j _ ↦ g j ω) h γ η x₀ k : ℝ)) * (‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2)) := by
        rw [hnorm]; ring
      linarith
    have htel := sum_inv_stepSize_norm_sq_diff_le hγ hη (hx_dist ω) t
    have hexcess := sum_smooth_excess_le (stepGrad := fun j _ ↦ g j ω) (h := h)
      hL hγ hη hD (hstep_bd ω) t
    have hsum1 : ∑ k ∈ range t, (compositeObj f h (x (k + 1) ω) - optVal f h) ≤
        (∑ k ∈ range t, (1 / (2 * (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ))) *
          (‖x k ω - xStar‖ ^ 2 - ‖x (k + 1) ω - xStar‖ ^ 2)) +
          (η ^ 2 / 2) * ∑ k ∈ range t,
            (L - 1 / (adaProxStepSize (fun j _ ↦ g j ω) h γ η x₀ k : ℝ)) *
              (‖Gtilde k ω‖ ^ 2 / (S k ω) ^ 2) +
          ∑ k ∈ range t, ⟪δ k ω, x k ω - xStar⟫ +
          ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫ := by
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib, ← sum_add_distrib]
      exact sum_le_sum fun k _ ↦ hstep_k k
    linarith
  have hrate := adaProx_avg_gap_integral_le ℱ hf_conv hsmooth.continuous hh hlsc hh_conv hbdd hγ hη
    hg_meas hδ_L2 d' hd'_md hd'_L2 hd'_ae hx_dist hrhs_int ht hsum_pt
  have hES_eq : E = (∫ ω, S t ω ∂μ) / γ := integral_div γ (S t)
  have hlog_E_le := smooth_sqrt_log_E_le hγ hCS_pos hCS_ge (lt_of_lt_of_le zero_lt_one hE_ge1)
    hR_nn hES_eq hS_scale
  have hM1 : D ^ 2 / (2 * η) * CS + CL +
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (Real.sqrt (Real.log (CS / γ)) + 1) ≤
      cvxSmoothConst L γ η D Δ₀ := by
    rw [cvxSmoothConst_def]; exact le_max_left _ _
  have hM2 : D ^ 2 / (2 * η) * CS +
      Real.sqrt (2 * (η ^ 2 + D ^ 2)) * (2 * Real.sqrt (Real.log (CS / γ)) + 3) ≤
      cvxSmoothConst L γ η D Δ₀ := by
    rw [cvxSmoothConst_def]; exact le_max_right _ _
  have hint_rhs : ∫ ω, rhs ω ∂μ ≤
      cvxSmoothConst L γ η D Δ₀ * ((1 + Real.log (1 + R)) + R * Real.log (1 + R)) := by
    let g1 : Ω → ℝ := fun ω ↦ (D ^ 2 / (2 * η)) * S t ω + CL
    let g2 : Ω → ℝ := fun ω ↦ ∑ k ∈ range t, ⟪δ k ω, x (k + 1) ω - x k ω⟫
    have hrhs_eq : ∫ ω, rhs ω ∂μ = ∫ ω, g1 ω ∂μ + ∫ ω, g2 ω ∂μ :=
      integral_add ((hSt_int.const_mul _).add (integrable_const CL)) hip_int
    have hg1_eq : ∫ ω, g1 ω ∂μ = (D ^ 2 / (2 * η)) * ∫ ω, S t ω ∂μ + CL := by
      have : ∫ ω, ((D ^ 2 / (2 * η)) * S t ω + CL) ∂μ =
          ∫ ω, (D ^ 2 / (2 * η)) * S t ω ∂μ + ∫ _ω, CL ∂μ :=
        integral_add (hSt_int.const_mul _) (integrable_const CL)
      simpa only [g1, integral_const_mul, integral_const, probReal_univ, one_smul] using this
    rw [hrhs_eq, hg1_eq]
    exact smooth_rhs_integral_le hγ hη hR_nn (le_max_right _ _) hCS_ge hS_scale hip_bd'
      hlog_E_le hM1 hM2
  have ht_pos : (0 : ℝ) < t := by exact_mod_cast (Nat.succ_le_iff.1 ht)
  have hdiv := hrate.trans (mul_le_mul_of_nonneg_left hint_rhs (inv_pos.2 ht_pos).le)
  have hrt := div_sqrt_nat_eq_inv_sqrt ht_pos
  have hfinal_eq : (t : ℝ)⁻¹ * (cvxSmoothConst L γ η D Δ₀ *
      ((1 + Real.log (1 + R)) + R * Real.log (1 + R))) =
      cvxSmoothConst L γ η D Δ₀ *
        ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) / (t : ℝ) +
          σ * Real.log (1 + σ * Real.sqrt (t : ℝ)) / Real.sqrt (t : ℝ)) := by
    change (t : ℝ)⁻¹ * (cvxSmoothConst L γ η D Δ₀ *
        ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) +
          σ * Real.sqrt (t : ℝ) * Real.log (1 + σ * Real.sqrt (t : ℝ)))) = _
    calc (t : ℝ)⁻¹ * (cvxSmoothConst L γ η D Δ₀ *
          ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) +
            σ * Real.sqrt (t : ℝ) * Real.log (1 + σ * Real.sqrt (t : ℝ))))
        = cvxSmoothConst L γ η D Δ₀ * ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) / (t : ℝ) +
            σ * Real.log (1 + σ * Real.sqrt (t : ℝ)) * (Real.sqrt (t : ℝ) / (t : ℝ))) := by ring
      _ = cvxSmoothConst L γ η D Δ₀ * ((1 + Real.log (1 + σ * Real.sqrt (t : ℝ))) / (t : ℝ) +
            σ * Real.log (1 + σ * Real.sqrt (t : ℝ)) / Real.sqrt (t : ℝ)) := by
          rw [hrt]; ring
  exact hdiv.trans_eq hfinal_eq

/-- Deterministic convergence rate of the averaged iterate `x̄_t` for convex `L`-smooth `f` valid
for all `t ≥ 1` (no probability-space hypotheses). -/
theorem adaProx_det_convex_smooth_rate {f : H → ℝ} (hf_conv : ConvexOn ℝ univ f)
    {L : ℝ} (hL : 0 < L) {gradF : H → H} (hsmooth : HasLipschitzGrad L f gradF)
    {h : H → EReal} (hh : IsProper h) (hlsc : LowerSemicontinuous h)
    (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    {xStar : H} (hmin : IsMinOn (erealCompositeObj f h) univ xStar)
    {γ η D : ℝ} (hγ : 0 < γ) (hη : 0 < η) (hD : 0 < D) {x₀ : H} (hx₀ : h x₀ ≠ ⊤)
    (hstep_bd : ∀ k,
      ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ (k + 1) -
        adaProxIter (fun _ ↦ gradF) h γ η x₀ k‖ ≤ D)
    (hx_dist : ∀ k, ‖adaProxIter (fun _ ↦ gradF) h γ η x₀ k - xStar‖ ≤ D)
    {t : ℕ} (ht : 1 ≤ t) :
    compositeObj f h (adaProxAvgIter (fun _ ↦ gradF) h γ η x₀ t) - optVal f h ≤
      cvxSmoothConst L γ η D (compositeObj f h x₀ - optVal f h) / (t : ℝ) := by
  have hrate := adaProx_stoch_convex_smooth_rate (μ := Measure.dirac ())
    (Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl) hf_conv hL hsmooth hh hlsc hh_conv
    hmin (g := fun k _ ↦ gradF (adaProxIter (fun _ ↦ gradF) h γ η x₀ k))
    (fun _ ↦ stronglyMeasurable_const) (fun _ ↦ memLp_const _) hγ hη hD hx₀
    (fun k ↦ by
      rw [condExp_const ((Filtration.const ℕ (⊤ : MeasurableSpace Unit) le_rfl).le k) _]
      exact Filter.Eventually.of_forall fun _ ↦ by
        simp [(adaProxIter_const_seq gradF h γ η x₀ k).1])
    le_rfl
    (fun k ↦ by
      have hzero : (fun _ : Unit ↦ ‖gradF (adaProxIter (fun _ ↦ gradF) h γ η x₀ k) -
          gradF (adaProxIter (fun j _ ↦ gradF (adaProxIter (fun _ ↦ gradF) h γ η x₀ j))
            h γ η x₀ k)‖ ^ 2) =ᵐ[Measure.dirac ()] 0 :=
        Filter.Eventually.of_forall fun _ ↦ by
          simp [(adaProxIter_const_seq gradF h γ η x₀ k).1]
      filter_upwards [condExp_congr_ae hzero] with ω hω
      rw [hω, condExp_zero]
      norm_num)
    (fun _ k ↦ by
      rw [(adaProxIter_const_seq gradF h γ η x₀ (k + 1)).1,
        (adaProxIter_const_seq gradF h γ η x₀ k).1]
      exact hstep_bd k)
    (fun _ k ↦ by
      rw [(adaProxIter_const_seq gradF h γ η x₀ k).1]
      exact hx_dist k)
    ht
  simpa [adaProxAvgIter_const_seq, div_eq_mul_inv] using hrate

end ConvexSmooth

end Papers.arxiv_2605_05944
